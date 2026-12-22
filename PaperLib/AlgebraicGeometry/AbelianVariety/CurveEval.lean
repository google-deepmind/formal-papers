/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.CurveDivisor
public import PaperLib.AlgebraicGeometry.Picard.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.CategoryTheory.Thin

/-!
# Evaluation Maps Along a Section, Openness of Bijectivity, and Gluing

This module develops the cohomology-and-base-change evaluation engine used to prove the curve
Theorem of the Cube in `CurveCube.lean`:

1. **Evaluation along a trivialized section (`evalSection`, `evalCohomology`)**: given an
   invertible sheaf `T` on `P`, a section `σ : B ⟶ P`, and a trivialization
   `τ : σ^* T ≅ 𝒪_B`, every affine base change `Spec R ⟶ B` inherits an `R`-linear
   evaluation map `Γ(T_R, ⊤) → R` (and `H⁰(P_R, T_R) →ₗ[R] R`) that is functorial under
   arbitrary ring maps (`evalSection_pullbackSections_comp`, `evalCohomology_cohomologyBaseChange`)
   and detects nonvanishing along the section (`evalSection_notMem_iff_mem_nonvanishingLocus`).
2. **Openness of bijective evaluation (`exists_open_bijective_evalSection`)**: for a smooth proper
   curve family `P ≅ C ×_Ω B` over a locally Noetherian `Ω`-scheme `B`, if `H¹(P_b, T_b) = 0`
   and `evalCohomology` is bijective on the fiber at `b : B`, then there is an open neighborhood
   `U ∋ b` over which `evalSection` is bijective after every affine base change `Spec R' ⟶ U`.
3. **Gluing a section nonvanishing along the section
   (`exists_globalSection_nonvanishing_along_section`)**: over any separated scheme `Y' ⟶ B`
   mapping into a union of such good opens, the unique sections with evaluation `1` glue to a
   global section of `T_{Y'}` nonvanishing everywhere along `σ_{Y'}`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace AlgebraicGeometry
open TensorProduct TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

/-! ### Section 1: Evaluation map along a trivialized section -/

/-- Canonical trivialization `σ_X^* (g^* T) ≅ 𝒪_{Spec R}` induced by `τ : σ^* T ≅ 𝒪_B`
along a commutative square `σ_X ≫ g = f ≫ σ`. -/
def evalIso {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ B) (g : X ⟶ P) (σ_X : Spec R ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ) :
    (Scheme.Modules.pullback σ_X).obj ((Scheme.Modules.pullback g).obj T.obj) ≅
      𝟙_ (Spec R).Modules :=
  (Scheme.Modules.pullbackComp σ_X g).app T.obj ≪≫
    (Scheme.Modules.pullbackCongr hσ).app T.obj ≪≫
    ((Scheme.Modules.pullbackComp f σ).app T.obj).symm ≪≫
    (Scheme.Modules.pullback f).mapIso τ ≪≫
    Scheme.Modules.pullbackObjUnitIso f

lemma top_le_preimage_top {Y X : Scheme.{u}} (g : Y ⟶ X) :
    (⊤ : Y.Opens) ≤ g ⁻¹ᵁ (⊤ : X.Opens) := fun _ _ ↦ trivial

private lemma top_le_ι_preimage {X : Scheme.{u}} (U : X.Opens) :
    (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun x _ ↦ x.property

/-- Evaluate a global section of `g^* T` along `σ_X : Spec R ⟶ X` using
`τ : σ^* T ≅ 𝒪_B`. -/
def evalSection {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ B) (g : X ⟶ P) (σ_X : Spec R ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ)
    (s : Γ((Scheme.Modules.pullback g).obj T.obj, ⊤)) : R :=
  (Scheme.ΓSpecIso R).hom
    ((evalIso τ f g σ_X hσ).hom.app ⊤
      (σ_X.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
        (top_le_preimage_top σ_X) s))

@[simp]
lemma evalSection_zero {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ B) (g : X ⟶ P) (σ_X : Spec R ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ) :
    evalSection τ f g σ_X hσ 0 = 0 := by
  unfold evalSection
  rw [map_zero, map_zero]
  exact map_zero (Scheme.ΓSpecIso R).hom.hom

@[simp]
lemma evalSection_add {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ B) (g : X ⟶ P) (σ_X : Spec R ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ)
    (s₁ s₂ : Γ((Scheme.Modules.pullback g).obj T.obj, ⊤)) :
    evalSection τ f g σ_X hσ (s₁ + s₂) =
      evalSection τ f g σ_X hσ s₁ + evalSection τ f g σ_X hσ s₂ := by
  unfold evalSection
  rw [map_add, map_add]
  exact map_add (Scheme.ΓSpecIso R).hom.hom _ _

lemma evalSection_smul {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : Type u} [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (f : Spec (.of R) ⟶ B) (g : X ⟶ P) (σ_X : Spec (.of R) ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ) (hσπ : σ_X ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (r : R) (s : Γ((Scheme.Modules.pullback g).obj T.obj, ⊤)) :
    evalSection τ f g σ_X hσ (Scheme.Modules.baseRingToGlobalSections R X r • s) =
      r * evalSection τ f g σ_X hσ s := by
  have happ : σ_X.appLE ⊤ ⊤ (top_le_preimage_top σ_X)
      (Scheme.Modules.baseRingToGlobalSections R X r) =
      (Scheme.ΓSpecIso (.of R)).inv r := by
    rw [Scheme.Modules.baseRingToGlobalSections_apply]
    change (σ_X.appTop ((X ↘ Spec (.of R)).appTop ((Scheme.ΓSpecIso (.of R)).inv r))) = _
    rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hσπ, Scheme.Hom.id_appTop]
    rfl
  unfold evalSection
  have h1 := (σ_X.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
      (top_le_preimage_top σ_X)).map_smulₛₗ (Scheme.Modules.baseRingToGlobalSections R X r) s
  rw [h1]
  have h2 : ((evalIso τ f g σ_X hσ).hom.app ⊤)
      ((σ_X.appLE ⊤ ⊤ (top_le_preimage_top σ_X)).hom
          (Scheme.Modules.baseRingToGlobalSections R X r) •
        σ_X.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
          (top_le_preimage_top σ_X) s) =
      (Scheme.ΓSpecIso (.of R)).inv r •
        ((evalIso τ f g σ_X hσ).hom.app ⊤)
          (σ_X.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
            (top_le_preimage_top σ_X) s) := by
    rw [← happ]
    exact Scheme.Modules.Hom.app_smul (evalIso τ f g σ_X hσ).hom _ _
  rw [h2]
  let x0 : Γ(Spec (.of R), ⊤) :=
    ((evalIso τ f g σ_X hσ).hom.app ⊤)
      (σ_X.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
        (top_le_preimage_top σ_X) s)
  change (Scheme.ΓSpecIso (.of R)).hom.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r * x0) =
    r * (Scheme.ΓSpecIso (.of R)).hom.hom x0
  rw [map_mul]
  congr 1
  exact congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of R ↦ φ.hom r)
    (Scheme.ΓSpecIso (.of R)).inv_hom_id

/-- The `R`-linear evaluation map on `H⁰(X, g^* T)` induced by `evalSection`. -/
def evalCohomology {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : Type u} [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (f : Spec (.of R) ⟶ B) (g : X ⟶ P) (σ_X : Spec (.of R) ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ) (hσπ : σ_X ≫ (X ↘ Spec (.of R)) = 𝟙 _) :
    Cohomology ((Scheme.Modules.pullback g).obj T.obj) 0 →ₗ[R] R where
  toFun x := evalSection τ f g σ_X hσ (cohomologyZeroBaseLinearEquiv R X _ x)
  map_add' x y := by rw [map_add, evalSection_add]
  map_smul' r x := by
    simp only [RingHom.id_apply, smul_eq_mul]
    have hsmul :
        cohomologyZeroBaseLinearEquiv R X ((Scheme.Modules.pullback g).obj T.obj) (r • x) =
        Scheme.Modules.baseRingToGlobalSections R X r •
          cohomologyZeroBaseLinearEquiv R X ((Scheme.Modules.pullback g).obj T.obj) x :=
      LinearMap.map_smul _ r x
    rw [hsmul, evalSection_smul τ f g σ_X hσ hσπ]

@[simp]
lemma evalCohomology_apply {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : Type u} [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (f : Spec (.of R) ⟶ B) (g : X ⟶ P) (σ_X : Spec (.of R) ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ) (hσπ : σ_X ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (x : Cohomology ((Scheme.Modules.pullback g).obj T.obj) 0) :
    evalCohomology τ f g σ_X hσ hσπ x =
      evalSection τ f g σ_X hσ (cohomologyZeroBaseLinearEquiv R X _ x) := by
  unfold evalCohomology
  rfl

lemma bijective_evalSection_iff_bijective_evalCohomology
    {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : Type u} [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    (f : Spec (.of R) ⟶ B) (g : X ⟶ P) (σ_X : Spec (.of R) ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ) (hσπ : σ_X ≫ (X ↘ Spec (.of R)) = 𝟙 _) :
    Function.Bijective (evalSection τ f g σ_X hσ) ↔
      Function.Bijective (evalCohomology τ f g σ_X hσ hσπ) := by
  let e := (cohomologyZeroBaseLinearEquiv R X ((Scheme.Modules.pullback g).obj T.obj)).toEquiv
  exact (Function.Bijective.of_comp_iff (evalSection τ f g σ_X hσ) e.bijective).symm

/-- **Property B (nonvanishing criterion).** A global section `s` of `g^* T` does not vanish at
`σ_X q` if and only if its evaluation `evalSection ... s` does not lie in the prime `q`. -/
theorem evalSection_notMem_iff_mem_nonvanishingLocus
    {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : Spec R ⟶ B) (g : X ⟶ P) (σ_X : Spec R ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ)
    (s : Γ((Scheme.Modules.pullback g).obj T.obj, ⊤)) (q : PrimeSpectrum R) :
    evalSection τ f g σ_X hσ s ∉ q.asIdeal ↔
      σ_X q ∈ ((Scheme.Modules.pullback g).obj T.obj).nonvanishingLocus s := by
  let M : X.Modules := (Scheme.Modules.pullback g).obj T.obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M :=
    ((InvertibleSheaf.pullback g).obj T).property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Spec R)
      ((Scheme.Modules.pullback σ_X).obj M) :=
    ((InvertibleSheaf.pullback σ_X).obj ((InvertibleSheaf.pullback g).obj T)).property
  let r0 : Γ(Spec R, ⊤) := (evalIso τ f g σ_X hσ).hom.app ⊤
    (σ_X.pullbackSectionsLE M ⊤ ⊤ (top_le_preimage_top σ_X) s)
  have h1 : σ_X q ∈ M.nonvanishingLocus s ↔
      (q : Spec R) ∈ (⊤ : (Spec R).Opens) ⊓ σ_X ⁻¹ᵁ M.nonvanishingLocus s := by
    rw [top_inf_eq]
    rfl
  rw [h1, ← Scheme.Hom.nonvanishingLocus_pullbackSectionsLE σ_X (top_le_preimage_top σ_X) s,
    ← Scheme.Modules.nonvanishingLocus_hom_app (evalIso τ f g σ_X hσ)]
  have hunit := Scheme.Modules.nonvanishingLocus_unit (X := Spec R) (U := ⊤) r0
  change evalSection τ f g σ_X hσ s ∉ q.asIdeal ↔
    (q : Spec R) ∈ Scheme.Modules.nonvanishingLocus (SheafOfModules.unit (Spec R).ringCatSheaf)
      (show Γ(SheafOfModules.unit (Spec R).ringCatSheaf, ⊤) from r0)
  have hr0 : r0 = (Scheme.ΓSpecIso R).inv (evalSection τ f g σ_X hσ s) := by
    change r0 = ((Scheme.ΓSpecIso R).hom ≫ (Scheme.ΓSpecIso R).inv) r0
    rw [Iso.hom_inv_id]
    rfl
  rw [hunit, hr0]
  have hbo : (Spec R).basicOpen ((Scheme.ΓSpecIso R).inv (evalSection τ f g σ_X hσ s)) =
      PrimeSpectrum.basicOpen (evalSection τ f g σ_X hσ s) :=
    AlgebraicGeometry.basicOpen_eq_of_affine (evalSection τ f g σ_X hσ s)
  exact (PrimeSpectrum.mem_basicOpen (evalSection τ f g σ_X hσ s) q).trans
    (SetLike.ext_iff.mp hbo.symm q)

/-- Helper for `pullbackObjUnitIso` on `pullbackSectionsLE`. -/
private lemma pullbackObjUnitIso_hom_app_pullbackSectionsLE
    {Y X : Scheme.{u}} (g : Y ⟶ X) (U : X.Opens) (V : Y.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    (r : Γ(X, U)) :
    (Scheme.Modules.pullbackObjUnitIso g).hom.app V
        (g.pullbackSectionsLE (𝟙_ X.Modules) U V hV r) =
      g.appLE U V hV r := by
  let r' : Γ(𝟙_ X.Modules, U) := r
  have h1 := g.pullbackSectionsLE_apply (𝟙_ X.Modules) U V hV r'
  have hn := PresheafOfModules.naturality_apply (Scheme.Modules.pullbackObjUnitIso g).hom.val
    (homOfLE hV).op (g.pullbackSections (𝟙_ X.Modules) U r')
  have hε := g.pullbackObjUnitIso_hom_app_pullbackSections_ε U r
  simp only [Scheme.Modules.sectionsFunctor_ε] at hε
  change (Scheme.Modules.pullbackObjUnitIso g).hom.val.app (op V)
      (g.pullbackSectionsLE (𝟙_ X.Modules) U V hV r') =
    Y.presheaf.map (homOfLE hV).op (g.app U r)
  exact (congrArg ((Scheme.Modules.pullbackObjUnitIso g).hom.val.app (op V)) h1).trans
    (hn.trans (congrArg (Y.presheaf.map (homOfLE hV).op) hε))

private lemma pullbackComp_congr_assoc {A B C D : Scheme.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    {fg : A ⟶ C} (hfg : f ≫ g = fg) (hfgh : f ≫ (g ≫ h) = fg ≫ h)
    (M : D.Modules) :
    (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackComp g h).hom.app M) ≫
        (Scheme.Modules.pullbackComp f (g ≫ h)).hom.app M ≫
        (Scheme.Modules.pullbackCongr hfgh).hom.app M =
      (Scheme.Modules.pullbackComp f g).hom.app ((Scheme.Modules.pullback h).obj M) ≫
        (Scheme.Modules.pullbackCongr hfg).hom.app ((Scheme.Modules.pullback h).obj M) ≫
        (Scheme.Modules.pullbackComp fg h).hom.app M := by
  subst hfg
  rw [Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc f g h M]
  simp [Scheme.Modules.pullbackCongr]

/-- **Property A (functoriality of `evalSection` under base change).** Pulling a global section
back along `h : X' ⟶ X` over `φ = Spec(α)` applies `α` to its evaluation. -/
theorem evalSection_pullbackSections_comp
    {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R R' : CommRingCat.{u}} (α : R ⟶ R')
    {X X' : Scheme.{u}}
    (f : Spec R ⟶ B) (g : X ⟶ P) (σ_X : Spec R ⟶ X) (hσ : σ_X ≫ g = f ≫ σ)
    (f' : Spec R' ⟶ B) (g' : X' ⟶ P) (σ_X' : Spec R' ⟶ X') (hσ' : σ_X' ≫ g' = f' ≫ σ)
    (h : X' ⟶ X) (hhg : h ≫ g = g')
    (hφf : Spec.map α ≫ f = f')
    (hσh : σ_X' ≫ h = Spec.map α ≫ σ_X)
    (s : Γ((Scheme.Modules.pullback g).obj T.obj, ⊤)) :
    evalSection τ f' g' σ_X' hσ'
        ((((Scheme.Modules.pullbackComp h g).app T.obj ≪≫
          (Scheme.Modules.pullbackCongr hhg).app T.obj).hom).app ⊤
            (h.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
              (top_le_preimage_top h) s)) =
      α.hom (evalSection τ f g σ_X hσ s) := by
  subst hhg
  subst hφf
  let φ : Spec R' ⟶ Spec R := Spec.map α
  let e_h : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj T.obj) ≅
      (Scheme.Modules.pullback (h ≫ g)).obj T.obj :=
    (Scheme.Modules.pullbackComp h g).app T.obj ≪≫ (Scheme.Modules.pullbackCongr rfl).app T.obj
  let L_hom : (Scheme.Modules.pullback σ_X').obj
      ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj T.obj)) ⟶
      𝟙_ (Spec R').Modules :=
    (Scheme.Modules.pullback σ_X').map e_h.hom ≫ (evalIso τ (φ ≫ f) (h ≫ g) σ_X' hσ').hom
  let R_hom : (Scheme.Modules.pullback σ_X').obj
      ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj T.obj)) ⟶
      𝟙_ (Spec R').Modules :=
    (Scheme.Modules.pullbackComp σ_X' h).hom.app _ ≫
      (Scheme.Modules.pullbackCongr hσh).hom.app _ ≫
      (Scheme.Modules.pullbackComp φ σ_X).inv.app _ ≫
      (Scheme.Modules.pullback φ).map (evalIso τ f g σ_X hσ).hom ≫
      (Scheme.Modules.pullbackObjUnitIso φ).hom
  have hLR : L_hom = R_hom := by
    dsimp only [L_hom, R_hom, e_h, evalIso, φ]
    have hrfl :
        (Scheme.Modules.pullbackCongr (rfl : h ≫ g = h ≫ g)).hom.app T.obj = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc, hrfl, Category.comp_id]
    rw [← Scheme.Modules.pullbackObjUnitIso_comp (Spec.map α) f, ← Functor.comp_map,
      NatTrans.naturality_assoc,
      Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
      Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
    simp [Scheme.Modules.pullbackCongr]
  -- Apply `hLR` to `σ_X'.pullbackSectionsLE _ ⊤ ⊤ _ (h.pullbackSectionsLE _ ⊤ ⊤ _ s)`.
  have hval := congrArg (fun ψ ↦ (Scheme.ΓSpecIso R').hom
      (ψ.app ⊤ (σ_X'.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top σ_X')
        (h.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
          (top_le_preimage_top h) s)))) hLR
  have hL : (Scheme.ΓSpecIso R').hom
        (L_hom.app ⊤ (σ_X'.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top σ_X')
          (h.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
            (top_le_preimage_top h) s))) =
      evalSection τ (φ ≫ f) (h ≫ g) σ_X' hσ'
        (e_h.hom.app ⊤ (h.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top h) s)) := by
    change (Scheme.ΓSpecIso R').hom
        ((evalIso τ (φ ≫ f) (h ≫ g) σ_X' hσ').hom.app ⊤
          (((Scheme.Modules.pullback σ_X').map e_h.hom).app ⊤
            (σ_X'.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top σ_X')
              (h.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top h) s)))) = _
    rw [Scheme.Hom.pullbackSectionsLE_naturality]
    rfl
  have hR : (Scheme.ΓSpecIso R').hom
        (R_hom.app ⊤ (σ_X'.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top σ_X')
          (h.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤
            (top_le_preimage_top h) s))) =
      α.hom (evalSection τ f g σ_X hσ s) := by
    change (Scheme.ΓSpecIso R').hom
        ((Scheme.Modules.pullbackObjUnitIso φ).hom.app ⊤
          (((Scheme.Modules.pullback φ).map (evalIso τ f g σ_X hσ).hom).app ⊤
            (((Scheme.Modules.pullbackComp φ σ_X).inv.app _).app ⊤
              (((Scheme.Modules.pullbackCongr hσh).hom.app _).app ⊤
                (((Scheme.Modules.pullbackComp σ_X' h).hom.app _).app ⊤
                  (σ_X'.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top σ_X')
                    (h.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top h) s))))))) = _
    rw [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr,
      Scheme.Hom.pullbackSectionsLE_comp σ_X ((Scheme.Modules.pullback g).obj T.obj) ⊤
        φ ⊤ (top_le_preimage_top σ_X) (top_le_preimage_top φ),
      Scheme.Hom.pullbackSectionsLE_naturality]
    let x : Γ(Spec R, ⊤) := (evalIso τ f g σ_X hσ).hom.app ⊤
      (σ_X.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top σ_X) s)
    have hunit : (Scheme.Modules.pullbackObjUnitIso φ).hom.app ⊤
          (φ.pullbackSectionsLE (𝟙_ (Spec R).Modules) ⊤ ⊤ (top_le_preimage_top φ) x) =
        φ.appTop x :=
      pullbackObjUnitIso_hom_app_pullbackSectionsLE φ ⊤ ⊤ (top_le_preimage_top φ) x
    have h1 : (Scheme.ΓSpecIso R').hom
          ((Scheme.Modules.pullbackObjUnitIso φ).hom.app ⊤
            (φ.pullbackSectionsLE (𝟙_ (Spec R).Modules) ⊤ ⊤ (top_le_preimage_top φ) x)) =
        (Scheme.ΓSpecIso R').hom (φ.appTop x) :=
      congrArg (Scheme.ΓSpecIso R').hom hunit
    refine h1.trans ?_
    have hSpec : φ.appTop ≫ (Scheme.ΓSpecIso R').hom = (Scheme.ΓSpecIso R).hom ≫ α := by
      dsimp only [φ]
      exact Scheme.ΓSpecIso_naturality α
    exact congrArg (fun ψ : Γ(Spec R, ⊤) ⟶ R' ↦ ψ.hom x) hSpec
  exact hL.symm.trans (hval.trans hR)

/-- Cohomology version of Property A: `evalCohomology` commutes with `cohomologyBaseChange`. -/
theorem evalCohomology_cohomologyBaseChange
    {B P : Scheme.{u}} {σ : B ⟶ P} {T : InvertibleSheaf P}
    (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
    {X X' : Scheme.{u}} [Scheme.Over X (Spec (.of R))] [Scheme.Over X' (Spec (.of R'))]
    (f : Spec (.of R) ⟶ B) (g : X ⟶ P) (σ_X : Spec (.of R) ⟶ X)
    (hσ : σ_X ≫ g = f ≫ σ) (hσπ : σ_X ≫ (X ↘ Spec (.of R)) = 𝟙 _)
    (f' : Spec (.of R') ⟶ B) (g' : X' ⟶ P) (σ_X' : Spec (.of R') ⟶ X')
    (hσ' : σ_X' ≫ g' = f' ≫ σ) (hσπ' : σ_X' ≫ (X' ↘ Spec (.of R')) = 𝟙 _)
    (h : X' ⟶ X) (hhg : h ≫ g = g')
    (hφf : Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ f = f')
    (hσh : σ_X' ≫ h = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ σ_X)
    (H : IsPullback h (X' ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (z : R' ⊗[R] Cohomology ((Scheme.Modules.pullback g).obj T.obj) 0) :
    evalCohomology τ f' g' σ_X' hσ' hσπ'
        (cohomologyMapBaseLinear R' X'
          (((Scheme.Modules.pullbackComp h g).app T.obj ≪≫
            (Scheme.Modules.pullbackCongr hhg).app T.obj).hom) 0
          (cohomologyBaseChange H ((Scheme.Modules.pullback g).obj T.obj) 0 z)) =
      LinearMap.liftBaseChange R'
        ((Algebra.linearMap R R').comp (evalCohomology τ f g σ_X hσ hσπ)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul r' x =>
    rw [cohomologyBaseChange_tmul, LinearMap.map_smul, LinearMap.map_smul,
      LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Algebra.linearMap_apply]
    congr 1
    change evalSection τ f' g' σ_X' hσ'
        (cohomologyZeroBaseLinearEquiv R' X' _
          (cohomologyMapBaseLinear R' X' _ 0 (h.cohomologyPullback _ 0 x))) = _
    rw [cohomologyZeroBaseLinearEquiv_naturality, cohomologyZeroBaseLinearEquiv_apply,
      h.cohomologyZeroEquiv_cohomologyPullback, ← cohomologyZeroBaseLinearEquiv_apply R X]
    have htop : h.pullbackSections ((Scheme.Modules.pullback g).obj T.obj) ⊤
          (cohomologyZeroBaseLinearEquiv R X _ x) =
        h.pullbackSectionsLE ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤ (top_le_preimage_top h)
          (cohomologyZeroBaseLinearEquiv R X _ x) := by
      let Mh : X'.Modules := (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback g).obj T.obj)
      have hmap : Mh.presheaf.map (homOfLE (top_le_preimage_top h)).op = 𝟙 _ :=
        Mh.presheaf.map_id (op ⊤)
      rw [Scheme.Hom.pullbackSectionsLE_apply h ((Scheme.Modules.pullback g).obj T.obj) ⊤ ⊤]
      exact (congrArg
        (fun φ : Mh.presheaf.obj (op (h ⁻¹ᵁ ⊤)) ⟶ Mh.presheaf.obj (op ⊤) ↦
          φ (h.pullbackSections ((Scheme.Modules.pullback g).obj T.obj) ⊤
            (cohomologyZeroBaseLinearEquiv R X _ x))) hmap).symm
    rw [htop]
    exact evalSection_pullbackSections_comp τ (CommRingCat.ofHom (algebraMap R R'))
      f g σ_X hσ f' g' σ_X' hσ' h hhg hφf hσh _
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-! ### Section 2: Finiteness of cohomology on curve families -/

/-- Given a finite morphism `ν : C ⟶ ℙ¹_Ω` and a base change `X = C ×_Ω Spec R`, `X` admits
a two-affine cover `U, V` with affine intersection `U ⊓ V`, and when `R` is Noetherian every
invertible sheaf on `X` has finite cohomology in every degree. -/
theorem two_affine_opens_and_finite_cohomology_of_baseChange
    {Ω R : Type u} [Field Ω] [CommRing R] [Algebra Ω R]
    {C X : Scheme.{u}} [Scheme.Over C (Spec (.of Ω))] [Scheme.Over X (Spec (.of R))]
    (ν : C ⟶ projectiveLine Ω) [IsFinite ν] [Scheme.Hom.IsOver ν (Spec (.of Ω))]
    {gC : X ⟶ C}
    (H : IsPullback gC (X ↘ Spec (.of R)) (C ↘ Spec (.of Ω))
      (Spec.map (CommRingCat.ofHom (algebraMap Ω R)))) :
    (∃ (U V : X.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤) ∧
    (IsNoetherianRing R → ∀ (M : X.Modules)
      [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (n : ℕ),
      Module.Finite R (Cohomology M n)) := by
  have : IsAffineHom gC := MorphismProperty.of_isPullback H.flip inferInstance
  constructor
  · let V₀ : (projectiveLine Ω).Opens := Proj.basicOpen _ (projectiveLine.coord Ω 0)
    let V₁ : (projectiveLine Ω).Opens := Proj.basicOpen _ (projectiveLine.coord Ω 1)
    have hV₀ : IsAffineOpen V₀ := projectiveLine.isAffineOpen_basicOpen_coord Ω 0
    have hV₁ : IsAffineOpen V₁ := projectiveLine.isAffineOpen_basicOpen_coord Ω 1
    have hsepP1 : (projectiveLine Ω).IsSeparated :=
      ⟨by
        rw [← Limits.terminal.comp_from (projectiveLine Ω ↘ Spec (.of Ω))]
        infer_instance⟩
    have hV₀₁ : IsAffineOpen (V₀ ⊓ V₁) := hV₀.inf hV₁
    have hVsup : V₀ ⊔ V₁ = ⊤ := projectiveLine.basicOpen_coord_sup_eq_top Ω
    refine ⟨(gC ≫ ν) ⁻¹ᵁ V₀, (gC ≫ ν) ⁻¹ᵁ V₁,
      hV₀.preimage (gC ≫ ν), hV₁.preimage (gC ≫ ν), ?_, ?_⟩
    · exact hV₀₁.preimage (gC ≫ ν)
    · rw [← Scheme.Hom.preimage_sup, hVsup, Scheme.Hom.preimage_top]
  · intro _ M _ n
    have hν_over : ν ≫ (projectiveLine Ω ↘ Spec (.of Ω)) = C ↘ Spec (.of Ω) :=
      (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp inferInstance
    have HP1 := projectiveLine.isPullback_baseChangeProjection Ω R
    let νR : X ⟶ projectiveLine R :=
      HP1.lift (gC ≫ ν) (X ↘ Spec (.of R)) (by rw [Category.assoc, hν_over, H.w])
    have hνR_fst : νR ≫ projectiveLine.baseChangeProjection Ω R = gC ≫ ν :=
      HP1.lift_fst _ _ _
    have hνR_snd : νR ≫ (projectiveLine R ↘ Spec (.of R)) = X ↘ Spec (.of R) :=
      HP1.lift_snd _ _ _
    have Hsq : IsPullback gC νR ν (projectiveLine.baseChangeProjection Ω R) := by
      refine IsPullback.of_bot ?_ hνR_fst.symm HP1
      simpa only [hνR_snd, hν_over] using H
    have : IsFinite νR := MorphismProperty.of_isPullback Hsq inferInstance
    have : Scheme.Hom.IsOver νR (Spec (.of R)) := ⟨hνR_snd⟩
    have : M.IsQuasicoherent := by
      have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := inferInstance
      let F : _root_.SheafOfModules X.ringCatSheaf := M
      exact inferInstanceAs F.IsQuasicoherent
    have : M.IsFiniteType := by
      have : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) M := inferInstance
      let F : _root_.SheafOfModules X.ringCatSheaf := M
      exact inferInstanceAs F.IsFiniteType
    exact Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine R νR M n

/-! ### Section 3: Openness of bijective evaluation around a good point -/

/-- If `f : Spec R' ⟶ B` has image inside `B.basicOpen g` (for an affine open `W` of `B` and
`g : Γ(B, W)`), then `f` factors through `Spec(Localization.Away g) ⟶ Spec Γ(B, W) ⟶ B`. -/
private lemma exists_ringHom_away_of_range_subset_basicOpen
    {B : Scheme.{u}} {W : B.Opens} (hW : IsAffineOpen W) (g : Γ(B, W))
    {R' : Type u} [CommRing R'] (f : Spec (.of R') ⟶ B)
    (hf : Set.range f ⊆ (B.basicOpen g : Set B)) :
    ∃ α : Localization.Away g →+* R',
      Spec.map (CommRingCat.ofHom α) ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(B, W) (Localization.Away g))) ≫
        hW.fromSpec = f := by
  have hfW : Set.range f ⊆ Set.range W.ι := by
    rw [W.range_ι]
    exact hf.trans (B.basicOpen_le g)
  let u : Spec (.of R') ⟶ W.toScheme := IsOpenImmersion.lift W.ι f hfW
  have hu : u ≫ W.ι = f := IsOpenImmersion.lift_fac W.ι f hfW
  let v : Spec (.of R') ⟶ Spec Γ(B, W) := u ≫ hW.isoSpec.hom
  have hv : v ≫ hW.fromSpec = f := by
    rw [Category.assoc, ← IsAffineOpen.isoSpec_inv_ι, Iso.hom_inv_id_assoc, hu]
  let β : Γ(B, W) →+* R' := (Spec.preimage v).hom
  have hv_eq : Spec.map (CommRingCat.ofHom β) = v := Spec.map_preimage v
  have hβ_unit : IsUnit (β g) := by
    by_contra hnot
    obtain ⟨m, hm, hmem⟩ := Ideal.exists_le_maximal (Ideal.span {β g})
      (mt Ideal.span_singleton_eq_top.mp hnot)
    let q : PrimeSpectrum R' := ⟨m, hm.isPrime⟩
    have hq_mem : f q ∈ B.basicOpen g := hf ⟨q, rfl⟩
    rw [← hv] at hq_mem
    have hq_pre : q ∈ v ⁻¹ᵁ (hW.fromSpec ⁻¹ᵁ B.basicOpen g) := hq_mem
    rw [hW.fromSpec_preimage_basicOpen, ← hv_eq] at hq_pre
    have hq_notMem : β g ∉ m := hq_pre
    exact hq_notMem (hmem (Ideal.subset_span (Set.mem_singleton _)))
  let α : Localization.Away g →+* R' := IsLocalization.Away.lift g hβ_unit
  refine ⟨α, ?_⟩
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have hcomp : α.comp (algebraMap Γ(B, W) (Localization.Away g)) = β := by
    ext x
    exact IsLocalization.Away.lift_eq g hβ_unit x
  rw [hcomp, hv_eq, hv]

/-- An isomorphism of sheaves of modules induces a bijective map on cohomology. -/
private lemma bijective_cohomologyMapBaseLinear_of_iso
    (R : Type u) [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]
    {M N : X.Modules} (e : M ≅ N) (n : ℕ) :
    Function.Bijective (cohomologyMapBaseLinear R X e.hom n) := by
  have heq : (cohomologyMapBaseLinear R X e.hom n : Cohomology M n → Cohomology N n) =
      cohomologyBaseLinearEquivOfIso R e n :=
    funext fun x ↦ (cohomologyBaseLinearEquivOfIso_apply R e n x).symm
  rw [heq]
  exact (cohomologyBaseLinearEquivOfIso R e n).bijective

/-- For a prime `p` of `R` not containing `f₁`, the lift `R[1/f₁] → κ(p)` induces an
isomorphism between the residue field at its kernel `p₁` and `κ(p)`. -/
private lemma exists_residueField_iso_localization_away
    {R : Type u} [CommRing R] (p : PrimeSpectrum R) (f₁ : R)
    (hu : IsUnit (algebraMap R p.asIdeal.ResidueField f₁)) :
    ∃ (p₁ : PrimeSpectrum (Localization.Away f₁))
      (e_γ : p₁.asIdeal.ResidueField ≃+* p.asIdeal.ResidueField),
      p₁.asIdeal = RingHom.ker (IsLocalization.Away.lift f₁ hu) ∧
      ∀ r₁ : Localization.Away f₁,
        e_γ (algebraMap (Localization.Away f₁) _ r₁) =
          IsLocalization.Away.lift f₁ hu r₁ := by
  let R₁ : Type u := Localization.Away f₁
  let κ : Type u := p.asIdeal.ResidueField
  let α₁κ : R₁ →+* κ := IsLocalization.Away.lift f₁ hu
  let : Algebra R₁ κ := α₁κ.toAlgebra
  have : IsScalarTower R R₁ κ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R κ r = α₁κ (algebraMap R R₁ r)
    exact (IsLocalization.Away.lift_eq f₁ hu r).symm
  let p₁ : PrimeSpectrum R₁ := ⟨RingHom.ker α₁κ, RingHom.ker_isPrime α₁κ⟩
  have : p₁.asIdeal.IsPrime := p₁.isPrime
  let κ₁ : Type u := p₁.asIdeal.ResidueField
  have hα₁κ_ker : ∀ r₁ ∈ p₁.asIdeal, α₁κ r₁ = 0 := fun _ hr₁ ↦ hr₁
  let γ_κ : κ₁ →+* κ :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal (Localization.AtPrime p₁.asIdeal))
      (IsLocalization.lift (M := p₁.asIdeal.primeCompl) (g := α₁κ) fun s ↦
        isUnit_iff_ne_zero.mpr s.property)
      (fun a ha ↦ by
        obtain ⟨⟨r₁, s⟩, ha_eq⟩ := IsLocalization.surj p₁.asIdeal.primeCompl a
        have hr₁ : r₁ ∈ p₁.asIdeal := by
          by_contra hnot
          have hu' : IsUnit (algebraMap R₁ (Localization.AtPrime p₁.asIdeal) r₁) :=
            IsLocalization.map_units _ (⟨r₁, hnot⟩ : p₁.asIdeal.primeCompl)
          rw [← ha_eq] at hu'
          exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_of_mul_isUnit_left hu') ha
        have h1 := congrArg (IsLocalization.lift (M := p₁.asIdeal.primeCompl) (g := α₁κ)
          fun t ↦ isUnit_iff_ne_zero.mpr t.property) ha_eq
        rw [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq, hα₁κ_ker r₁ hr₁] at h1
        exact (mul_eq_zero.mp h1).resolve_right s.property)
  have hγ_comp : ∀ r₁ : R₁, γ_κ (algebraMap R₁ κ₁ r₁) = α₁κ r₁ := fun r₁ ↦
    IsLocalization.lift_eq _ r₁
  have hγ_surj : Function.Surjective γ_κ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨⟨r, t⟩, hz⟩ := IsLocalization.surj p.asIdeal.primeCompl z
    have ht_not : algebraMap R R₁ t.val ∉ p₁.asIdeal := by
      intro hmem
      have h0 : algebraMap R κ t.val = 0 := by
        rw [IsScalarTower.algebraMap_apply R R₁ κ]; exact hmem
      exact t.property (Ideal.algebraMap_residueField_eq_zero.mp h0)
    let t₁ : p₁.asIdeal.primeCompl := ⟨algebraMap R R₁ t.val, ht_not⟩
    let x₁ : Localization.AtPrime p₁.asIdeal :=
      IsLocalization.mk' (Localization.AtPrime p₁.asIdeal) (algebraMap R R₁ r) t₁
    refine ⟨IsLocalRing.residue (Localization.AtPrime p₁.asIdeal) x₁, ?_⟩
    have hx₁ : γ_κ (IsLocalRing.residue (Localization.AtPrime p₁.asIdeal) x₁) *
        algebraMap R κ t.val = algebraMap R κ r := by
      have hmul := IsLocalization.mk'_spec (Localization.AtPrime p₁.asIdeal)
        (algebraMap R R₁ r) t₁
      have h1 := congrArg (fun u ↦ γ_κ (IsLocalRing.residue _ u)) hmul
      rw [map_mul, map_mul] at h1
      change γ_κ (IsLocalRing.residue _ x₁) *
          γ_κ (algebraMap R₁ κ₁ (algebraMap R R₁ t.val)) =
        γ_κ (algebraMap R₁ κ₁ (algebraMap R R₁ r)) at h1
      have hlift : ∀ x : R, α₁κ (algebraMap R R₁ x) = algebraMap R κ x :=
        IsLocalization.Away.lift_eq f₁ hu
      rw [hγ_comp, hγ_comp, hlift, hlift] at h1
      exact h1
    have hres_alg : ∀ x : R,
        IsLocalRing.residue (Localization.AtPrime p.asIdeal)
          (algebraMap R (Localization.AtPrime p.asIdeal) x) = algebraMap R κ x := fun x ↦ by
      rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime p.asIdeal) p.asIdeal.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    have hz_κ : IsLocalRing.residue (Localization.AtPrime p.asIdeal) z *
        algebraMap R κ t.val = algebraMap R κ r := by
      have h1 := congrArg (IsLocalRing.residue (Localization.AtPrime p.asIdeal)) hz
      rw [map_mul, hres_alg, hres_alg] at h1
      exact h1
    have ht_ne : algebraMap R κ t.val ≠ 0 :=
      mt Ideal.algebraMap_residueField_eq_zero.mp t.property
    exact mul_right_cancel₀ ht_ne (hx₁.trans hz_κ.symm)
  exact ⟨p₁, RingEquiv.ofBijective γ_κ ⟨γ_κ.injective, hγ_surj⟩, rfl, hγ_comp⟩

/-- Base change of a linear functional along a tower `R₁ → R₂ → R'` preserves bijectivity. -/
private lemma bijective_liftBaseChange_of_bijective_tower
    {R₁ R₂ R' : Type u} [CommRing R₁] [CommRing R₂] [CommRing R']
    [Algebra R₁ R₂] [Algebra R₁ R'] [Algebra R₂ R'] [IsScalarTower R₁ R₂ R']
    {M : Type u} [AddCommGroup M] [Module R₁ M] (φ : M →ₗ[R₁] R₁)
    (hbij : Function.Bijective
      (LinearMap.liftBaseChange R₂ ((Algebra.linearMap R₁ R₂).comp φ))) :
    Function.Bijective
      (LinearMap.liftBaseChange R' ((Algebra.linearMap R₁ R').comp φ)) := by
  let eR₂ : R₂ ⊗[R₁] M ≃ₗ[R₂] R₂ := LinearEquiv.ofBijective _ hbij
  let e_cancel : R' ⊗[R₂] (R₂ ⊗[R₁] M) ≃ₗ[R'] R' ⊗[R₁] M :=
    AlgebraTensorModule.cancelBaseChange R₁ R₂ R' R' M
  let e_rid : R' ⊗[R₂] R₂ ≃ₗ[R'] R' := AlgebraTensorModule.rid R₂ R' R'
  let e_tot : R' ⊗[R₁] M ≃ₗ[R'] R' :=
    e_cancel.symm.trans ((eR₂.baseChange R₂ R' _ _).trans e_rid)
  have hEq : (LinearMap.liftBaseChange R' ((Algebra.linearMap R₁ R').comp φ) :
      R' ⊗[R₁] M → R') = e_tot := by
    ext z
    induction z using TensorProduct.inductionOn with
    | tmul r' x =>
      change (LinearMap.liftBaseChange R' ((Algebra.linearMap R₁ R').comp φ)) (r' ⊗ₜ[R₁] x) =
        e_rid ((eR₂.baseChange R₂ R' _ _) (e_cancel.symm (r' ⊗ₜ[R₁] x)))
      rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
        AlgebraTensorModule.cancelBaseChange_symm_tmul, LinearEquiv.baseChange_tmul]
      change r' • algebraMap R₁ R' (φ x) =
        e_rid (r' ⊗ₜ[R₂]
          (LinearMap.liftBaseChange R₂ ((Algebra.linearMap R₁ R₂).comp φ) (1 ⊗ₜ[R₁] x)))
      rw [LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, Algebra.linearMap_apply,
        one_smul, AlgebraTensorModule.rid_tmul, smul_eq_mul, Algebra.smul_def,
        ← IsScalarTower.algebraMap_apply R₁ R₂ R', mul_comm]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [hEq]
  exact e_tot.bijective

/-- Once `evalCohomology` on `PR₁ ⟶ Spec R₁` becomes bijective after inverting `g₂` with
`g₂ * f₁^k = f₂`, `evalSection` is bijective after every affine base change into
`B.basicOpen (f₁ * f₂)`. -/
private lemma bijective_evalSection_of_range_subset_basicOpen
    {B P : Scheme.{u}} {pB : P ⟶ B}
    (σ : B ⟶ P) (_ : σ ≫ pB = 𝟙 B)
    (T : InvertibleSheaf P) (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {W : B.Opens} (hW : IsAffineOpen W) (f₁ f₂ : Γ(B, W))
    {PR₁ : Scheme.{u}} [Scheme.Over PR₁ (Spec (.of (Localization.Away f₁)))]
    {gR₁ : PR₁ ⟶ P}
    (HR₁ : IsPullback gR₁ (PR₁ ↘ Spec (.of (Localization.Away f₁))) pB
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(B, W) (Localization.Away f₁))) ≫ hW.fromSpec))
    (σR₁ : Spec (.of (Localization.Away f₁)) ⟶ PR₁)
    (hσR₁_g : σR₁ ≫ gR₁ =
      (Spec.map (CommRingCat.ofHom (algebraMap Γ(B, W) (Localization.Away f₁))) ≫
        hW.fromSpec) ≫ σ)
    (hσR₁_π : σR₁ ≫ (PR₁ ↘ Spec (.of (Localization.Away f₁))) = 𝟙 _)
    [Subsingleton (Cohomology ((Scheme.Modules.pullback gR₁).obj T.obj) 1)]
    (UR₁ VR₁ : PR₁.Opens) (hUR₁ : IsAffineOpen UR₁) (hVR₁ : IsAffineOpen VR₁)
    (hInterR₁ : IsAffineOpen (UR₁ ⊓ VR₁)) (hUVR₁ : UR₁ ⊔ VR₁ = ⊤)
    [Module.Flat (Localization.Away f₁)
      (((sectionsBasePresheafFunctor (Localization.Away f₁)).obj
        ((Scheme.Modules.pullback gR₁).obj T.obj)).obj (op (UR₁ ⊓ VR₁)))]
    (g₂ : Localization.Away f₁) (k : ℕ)
    (hf₂_eq : g₂ * algebraMap Γ(B, W) (Localization.Away f₁) (f₁ ^ k) =
      algebraMap Γ(B, W) (Localization.Away f₁) f₂)
    (hbij_R₂ : Function.Bijective (LinearMap.liftBaseChange (Localization.Away g₂)
      ((Algebra.linearMap (Localization.Away f₁) (Localization.Away g₂)).comp
        (evalCohomology τ _ gR₁ σR₁ hσR₁_g hσR₁_π)))) :
    ∀ {R' : Type u} [CommRing R'] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R'))]
      (f : Spec (.of R') ⟶ B) (_ : Set.range f ⊆ (B.basicOpen (f₁ * f₂) : Set B))
      (g : X ⟶ P) (_ : IsPullback g (X ↘ Spec (.of R')) pB f)
      (σ_X : Spec (.of R') ⟶ X) (hσX : σ_X ≫ g = f ≫ σ)
      (_ : σ_X ≫ (X ↘ Spec (.of R')) = 𝟙 _),
      Function.Bijective (evalSection τ f g σ_X hσX) := by
  intro R' _ X _ f hf g HX σ_X hσX hσπ
  let R : Type u := Γ(B, W)
  let R₁ : Type u := Localization.Away f₁
  let R₂ : Type u := Localization.Away g₂
  let φ₁ : Spec (.of R₁) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R₁))
  let fR₁ : Spec (.of R₁) ⟶ B := φ₁ ≫ hW.fromSpec
  let TR₁ : PR₁.Modules := (Scheme.Modules.pullback gR₁).obj T.obj
  have : TR₁.IsQuasicoherent := ((InvertibleSheaf.pullback gR₁).obj T).isQuasicoherent_obj
  let ev₁ : Cohomology TR₁ 0 →ₗ[R₁] R₁ :=
    evalCohomology τ fR₁ gR₁ σR₁ hσR₁_g hσR₁_π
  rw [bijective_evalSection_iff_bijective_evalCohomology τ f g σ_X hσX hσπ]
  -- Factor `f` through `Localization.Away (f₁ * f₂)`, hence through `R₁ → R₂`.
  obtain ⟨α_g, hα_g⟩ := exists_ringHom_away_of_range_subset_basicOpen hW (f₁ * f₂) f hf
  let α_R : R →+* R' := α_g.comp (algebraMap R (Localization.Away (f₁ * f₂)))
  have hu_good : IsUnit (α_R (f₁ * f₂)) :=
    (IsLocalization.Away.algebraMap_isUnit (f₁ * f₂)).map α_g
  have hu_f₁ : IsUnit (α_R f₁) := isUnit_of_mul_isUnit_left (by rwa [← map_mul])
  have hu_f₂ : IsUnit (α_R f₂) := isUnit_of_mul_isUnit_right (by rwa [← map_mul])
  let α₁ : R₁ →+* R' := IsLocalization.Away.lift f₁ hu_f₁
  have hα₁_comp : α₁.comp (algebraMap R R₁) = α_R := by
    ext r; exact IsLocalization.Away.lift_eq f₁ hu_f₁ r
  have hu_g₂ : IsUnit (α₁ g₂) := by
    have hmul : α₁ g₂ * α_R (f₁ ^ k) = α_R f₂ := by
      have h1 := congrArg α₁ hf₂_eq
      rw [map_mul] at h1
      change α₁ g₂ * (α₁.comp (algebraMap R R₁)) (f₁ ^ k) =
        (α₁.comp (algebraMap R R₁)) f₂ at h1
      rwa [hα₁_comp] at h1
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hu_f₂)
  let α₂ : R₂ →+* R' := IsLocalization.Away.lift g₂ hu_g₂
  let : Algebra R₁ R' := α₁.toAlgebra
  let : Algebra R₂ R' := α₂.toAlgebra
  have : IsScalarTower R₁ R₂ R' := IsScalarTower.of_algebraMap_eq fun r₁ ↦ by
    change α₁ r₁ = α₂ (algebraMap R₁ R₂ r₁)
    exact (IsLocalization.Away.lift_eq g₂ hu_g₂ r₁).symm
  -- Check `Spec.map (ofHom α₁) ≫ fR₁ = f`.
  let φ' : Spec (.of R') ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom (algebraMap R₁ R'))
  have hφ'_f : φ' ≫ fR₁ = f := by
    dsimp only [φ', fR₁, φ₁]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have heq : (algebraMap R₁ R').comp (algebraMap R R₁) = α_R := hα₁_comp
    rw [heq]
    simpa only [α_R, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using hα_g
  -- Lift `X ⟶ P` along `HR₁` to `h' : X ⟶ PR₁` forming a pullback square over `φ'`.
  let h' : X ⟶ PR₁ :=
    HR₁.lift g ((X ↘ Spec (.of R')) ≫ φ') (by rw [Category.assoc, hφ'_f, HX.w])
  have hh'_g : h' ≫ gR₁ = g := HR₁.lift_fst _ _ _
  have hh'_π : h' ≫ (PR₁ ↘ Spec (.of R₁)) = (X ↘ Spec (.of R')) ≫ φ' :=
    HR₁.lift_snd _ _ _
  have H' : IsPullback h' (X ↘ Spec (.of R')) (PR₁ ↘ Spec (.of R₁)) φ' := by
    refine IsPullback.of_right ?_ hh'_π HR₁
    have hφ'_f' :
        φ' ≫ (Spec.map (CommRingCat.ofHom (algebraMap Γ(B, W) (Localization.Away f₁))) ≫
          hW.fromSpec) = f := hφ'_f
    simpa only [hh'_g, hφ'_f'] using HX
  have hσX_h' : σ_X ≫ h' = φ' ≫ σR₁ := by
    apply HR₁.hom_ext
    · calc (σ_X ≫ h') ≫ gR₁ = σ_X ≫ h' ≫ gR₁ := Category.assoc _ _ _
        _ = f ≫ σ := by rw [hh'_g, hσX]
        _ = (φ' ≫ fR₁) ≫ σ := by rw [hφ'_f]
        _ = φ' ≫ fR₁ ≫ σ := Category.assoc _ _ _
        _ = (φ' ≫ σR₁) ≫ gR₁ := by rw [← hσR₁_g, Category.assoc]
    · rw [Category.assoc, hh'_π, ← Category.assoc, hσπ, Category.id_comp,
        Category.assoc, hσR₁_π, Category.comp_id]
  have hbc' := bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H' TR₁
    hUR₁ hVR₁ hInterR₁ hUVR₁
  have hlift_R' : Function.Bijective (LinearMap.liftBaseChange R'
      ((Algebra.linearMap R₁ R').comp ev₁)) :=
    bijective_liftBaseChange_of_bijective_tower (R₂ := R₂) ev₁ hbij_R₂
  have hcomp_eq : (fun z ↦ evalCohomology τ f g σ_X hσX hσπ
      (cohomologyMapBaseLinear R' X
        (((Scheme.Modules.pullbackComp h' gR₁).app T.obj ≪≫
          (Scheme.Modules.pullbackCongr hh'_g).app T.obj).hom) 0
        (cohomologyBaseChange H' TR₁ 0 z))) =
      LinearMap.liftBaseChange R' ((Algebra.linearMap R₁ R').comp ev₁) := by
    ext z
    exact evalCohomology_cohomologyBaseChange τ fR₁ gR₁ σR₁ hσR₁_g hσR₁_π
      f g σ_X hσX hσπ h' hh'_g hφ'_f hσX_h' H' z
  have hmap_bij := bijective_cohomologyMapBaseLinear_of_iso R'
    ((Scheme.Modules.pullbackComp h' gR₁).app T.obj ≪≫
      (Scheme.Modules.pullbackCongr hh'_g).app T.obj) 0
  have hbi := hlift_R'
  rw [← hcomp_eq] at hbi
  exact (Function.Bijective.of_comp_iff _ (hmap_bij.comp hbc')).mp hbi

/-- **Openness of bijective evaluation.** For a curve family `P ≅ C ×_Ω B` over a locally
Noetherian `Ω`-scheme `B` with a section `σ : B ⟶ P` and trivialization
`τ : σ^* T ≅ 𝒪_B`, if `H¹(P_b, T_b) = 0` and `evalSection` is bijective on the fiber at
`b : B`, then there exists an open neighborhood `U ∋ b` in `B` such that `evalSection` is
bijective after every affine base change `Spec R' ⟶ B` factoring through `U`. -/
theorem exists_open_bijective_evalSection
    {Ω : Type u} [Field Ω] {C B P : Scheme.{u}}
    [Scheme.Over C (Spec (.of Ω))] [Scheme.Over B (Spec (.of Ω))]
    [IsLocallyNoetherian B]
    (ν : C ⟶ projectiveLine Ω) [IsFinite ν] [Scheme.Hom.IsOver ν (Spec (.of Ω))]
    {pC : P ⟶ C} {pB : P ⟶ B}
    (HCB : IsPullback pC pB (C ↘ Spec (.of Ω)) (B ↘ Spec (.of Ω)))
    (σ : B ⟶ P) (hσB : σ ≫ pB = 𝟙 B)
    (T : InvertibleSheaf P) (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    (b : B) {Pb : Scheme.{u}} {gb : Pb ⟶ P} {πb : Pb ⟶ Spec (B.residueField b)}
    (Hpb0 : IsPullback gb πb pB (B.fromSpecResidueField b))
    (σb : Spec (B.residueField b) ⟶ Pb)
    (hσb_g : σb ≫ gb = B.fromSpecResidueField b ≫ σ)
    (hσb_π : σb ≫ πb = 𝟙 _)
    (hbH1 : Subsingleton (Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 1))
    (hbBij : Function.Bijective (evalSection τ (B.fromSpecResidueField b) gb σb hσb_g)) :
    ∃ U : B.Opens, b ∈ U ∧
      ∀ {R' : Type u} [CommRing R'] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R'))]
        (f : Spec (.of R') ⟶ B) (_ : Set.range f ⊆ (U : Set B))
        (g : X ⟶ P) (_ : IsPullback g (X ↘ Spec (.of R')) pB f)
        (σ_X : Spec (.of R') ⟶ X) (hσX : σ_X ≫ g = f ≫ σ)
        (_ : σ_X ≫ (X ↘ Spec (.of R')) = 𝟙 _),
        Function.Bijective (evalSection τ f g σ_X hσX) := by
  -- Step 1: Choose an affine open neighborhood `W ∋ b` in `B`; `R := Γ(B, W)` is Noetherian.
  obtain ⟨W, hW, hbW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top b)
  let R : Type u := Γ(B, W)
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let fW : Spec (.of R) ⟶ B := hW.fromSpec
  let bW : W.toScheme := ⟨b, hbW⟩
  let p : PrimeSpectrum R := hW.isoSpec.hom bW
  have hfp : fW p = b := by
    have hinv : hW.isoSpec.inv (hW.isoSpec.hom bW) = bW := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    change W.ι (hW.isoSpec.inv (hW.isoSpec.hom bW)) = b
    rw [hinv]
    rfl
  -- Algebra structure `Ω → R` from `fW ≫ (B ↘ Spec Ω)`.
  let αΩR : Ω →+* R := (Spec.preimage (fW ≫ (B ↘ Spec (.of Ω)))).hom
  let : Algebra Ω R := αΩR.toAlgebra
  have hSpecΩR : Spec.map (CommRingCat.ofHom (algebraMap Ω R)) = fW ≫ (B ↘ Spec (.of Ω)) :=
    Spec.map_preimage (fW ≫ (B ↘ Spec (.of Ω)))
  -- Base-change `P → B` along `fW : Spec R ⟶ B`.
  let PR : Scheme.{u} := Limits.pullback pB fW
  let gR : PR ⟶ P := Limits.pullback.fst pB fW
  let πR : PR ⟶ Spec (.of R) := Limits.pullback.snd pB fW
  let : Scheme.Over PR (Spec (.of R)) := ⟨πR⟩
  have HR : IsPullback gR (PR ↘ Spec (.of R)) pB fW := IsPullback.of_hasPullback pB fW
  have HCR : IsPullback (gR ≫ pC) (PR ↘ Spec (.of R)) (C ↘ Spec (.of Ω))
      (Spec.map (CommRingCat.ofHom (algebraMap Ω R))) := by
    rw [hSpecΩR]
    exact HR.paste_horiz HCB
  have : Flat (C ↘ Spec (.of Ω)) := inferInstance
  have : Flat (PR ↘ Spec (.of R)) := MorphismProperty.of_isPullback HCR inferInstance
  let TR : PR.Modules := (Scheme.Modules.pullback gR).obj T.obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible PR TR :=
    ((InvertibleSheaf.pullback gR).obj T).property
  have : TR.IsQuasicoherent := ((InvertibleSheaf.pullback gR).obj T).isQuasicoherent_obj
  obtain ⟨⟨UR, VR, hUR, hVR, hInterR, hUVR⟩, hfinR⟩ :=
    two_affine_opens_and_finite_cohomology_of_baseChange ν HCR
  have hTR_flf : Scheme.Modules.isFiniteLocallyFree PR TR :=
    ((InvertibleSheaf.toFiniteLocallyFree PR).obj ((InvertibleSheaf.pullback gR).obj T)).property
  have := Scheme.Modules.flat_sectionsBase_of_isAffineOpen R TR hTR_flf hUR
  have := Scheme.Modules.flat_sectionsBase_of_isAffineOpen R TR hTR_flf hVR
  have := Scheme.Modules.flat_sectionsBase_of_isAffineOpen R TR hTR_flf hInterR
  have := hfinR inferInstance TR 1
  -- Identify the fiber of `PR` at `p` with the fiber of `P` at `b`.
  let κ : Type u := p.asIdeal.ResidueField
  let φp : Spec (.of κ) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  let Pp : Scheme.{u} := Limits.pullback (PR ↘ Spec (.of R)) φp
  let gp : Pp ⟶ PR := Limits.pullback.fst _ _
  let : Scheme.Over Pp (Spec (.of κ)) := ⟨Limits.pullback.snd _ _⟩
  have Hp : IsPullback gp (Pp ↘ Spec (.of κ)) (PR ↘ Spec (.of R)) φp :=
    IsPullback.of_hasPullback _ _
  -- Construct an isomorphism of fields `B.residueField b ≅ κ` compatible with `φp ≫ fW`.
  let eRing : B.residueField b ≅ CommRingCat.of κ :=
    B.residueFieldCongr hfp.symm ≪≫
      asIso (fW.residueFieldMap p) ≪≫
      Scheme.Spec.residueFieldIso (.of R) p
  let e_κ : Spec (.of κ) ≅ Spec (B.residueField b) :=
    { hom := Spec.map eRing.hom
      inv := Spec.map eRing.inv
      hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }
  have he_κ : e_κ.hom ≫ B.fromSpecResidueField b = φp ≫ fW := by
    have h1 : Spec.map (Scheme.Spec.residueFieldIso (.of R) p).hom ≫
        (Spec (.of R)).fromSpecResidueField p = φp := by
      rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField,
        ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    dsimp only [e_κ, eRing]
    simp only [Iso.trans_hom, asIso_hom, Spec.map_comp, Category.assoc]
    rw [Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc, h1]
  -- Construct the fiber isomorphism `e_Pp : Pp ≅ P_b` over `e_κ`.
  have Hpb : IsPullback (gp ≫ gR) (Pp ↘ Spec (.of κ)) pB (φp ≫ fW) := Hp.paste_horiz HR
  have Hpb' :
      IsPullback (gp ≫ gR) ((Pp ↘ Spec (.of κ)) ≫ e_κ.hom) pB
        (B.fromSpecResidueField b) := by
    refine IsPullback.of_iso Hpb (Iso.refl Pp) (Iso.refl P) e_κ (Iso.refl B) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp [he_κ]
  let e_Pp : Pp ≅ Pb := Hpb'.isoIsPullback _ _ Hpb0
  have he_Pp_fst : e_Pp.hom ≫ gb = gp ≫ gR := Hpb'.isoIsPullback_hom_fst _ _ Hpb0
  have he_Pp_snd : e_Pp.hom ≫ πb = (Pp ↘ Spec (.of κ)) ≫ e_κ.hom :=
    Hpb'.isoIsPullback_hom_snd _ _ Hpb0
  -- View `e_Pp : Pp ≅ Pb` as flat base change along `eRing : B.residueField b ≅ κ`.
  let k_b : Type u := B.residueField b
  let : Algebra k_b κ := eRing.hom.hom.toAlgebra
  have hSpec_eRing : Spec.map (CommRingCat.ofHom (algebraMap k_b κ)) = e_κ.hom := rfl
  let : Scheme.Over Pb (Spec (.of k_b)) := ⟨πb⟩
  have hC_proper : IsProper (C ↘ Spec (.of Ω)) := by
    rw [← (Scheme.Hom.isOver_iff (Spec (.of Ω))).mp ‹ν.IsOver _›]
    infer_instance
  have hπb_proper : IsProper πb :=
    MorphismProperty.of_isPullback (Hpb0.paste_horiz HCB) hC_proper
  have : CompactSpace Pb := QuasiCompact.compactSpace_of_compactSpace πb
  have : QuasiSeparatedSpace Pb := quasiSeparatedSpace_of_quasiSeparated πb
  have : IsSeparated (Limits.terminal.from Pb) := by
    rw [← Limits.terminal.comp_from πb]
    infer_instance
  have : ((Scheme.Modules.pullback gb).obj T.obj).IsQuasicoherent :=
    ((InvertibleSheaf.pullback gb).obj T).isQuasicoherent_obj
  have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k_b κ))) :=
    hSpec_eRing ▸ inferInstance
  have H_e : IsPullback e_Pp.hom (Pp ↘ Spec (.of κ)) (Pb ↘ Spec (.of k_b))
      (Spec.map (CommRingCat.ofHom (algebraMap k_b κ))) :=
    IsPullback.of_horiz_isIso ⟨by rw [hSpec_eRing]; exact he_Pp_snd⟩
  -- Transfer `H¹ = 0` from `Pb` to `Pp`.
  have hPp_H1 : Subsingleton (Cohomology ((Scheme.Modules.pullback gp).obj TR) 1) := by
    let e_sh : (Scheme.Modules.pullback gp).obj TR ≅
        (Scheme.Modules.pullback e_Pp.hom).obj ((Scheme.Modules.pullback gb).obj T.obj) :=
      (Scheme.Modules.pullbackComp gp gR).app T.obj ≪≫
        (Scheme.Modules.pullbackCongr he_Pp_fst.symm).app T.obj ≪≫
        ((Scheme.Modules.pullbackComp e_Pp.hom gb).app T.obj).symm
    let e_coh : Cohomology ((Scheme.Modules.pullback gp).obj TR) 1 ≃ₗ[κ]
        Cohomology ((Scheme.Modules.pullback e_Pp.hom).obj
          ((Scheme.Modules.pullback gb).obj T.obj)) 1 :=
      cohomologyBaseLinearEquivOfIso κ e_sh 1
    let e_bc1 := cohomologyBaseChangeLinearEquiv H_e ((Scheme.Modules.pullback gb).obj T.obj) 1
    have : Subsingleton (κ ⊗[k_b] Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 1) := by
      refine ⟨fun x y ↦ ?_⟩
      have h0 : ∀ z : κ ⊗[k_b] Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 1,
          z = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul c w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      rw [h0 x, h0 y]
    have : Subsingleton (Cohomology ((Scheme.Modules.pullback e_Pp.hom).obj
        ((Scheme.Modules.pullback gb).obj T.obj)) 1) :=
      e_bc1.symm.toEquiv.subsingleton
    exact e_coh.toEquiv.subsingleton
  -- Step 2: Apply `exists_notMem_flat_cohomology_zero_away` to get `f₁ ∉ p` where `H¹ = 0`
  -- and `H⁰` is flat over `R₁ := Localization.Away f₁`.
  obtain ⟨f₁, hf₁, hR₁_H1, -⟩ :=
    exists_notMem_flat_cohomology_zero_away TR hUR hVR hInterR hUVR p Hp hPp_H1
  let R₁ : Type u := Localization.Away f₁
  have : IsNoetherianRing R₁ :=
    IsLocalization.isNoetherianRing (Submonoid.powers f₁) R₁ inferInstance
  let φ₁ : Spec (.of R₁) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R R₁))
  let PR₁ : Scheme.{u} := Limits.pullback (PR ↘ Spec (.of R)) φ₁
  let h₁ : PR₁ ⟶ PR := Limits.pullback.fst _ _
  let : Scheme.Over PR₁ (Spec (.of R₁)) := ⟨Limits.pullback.snd _ _⟩
  have H₁ : IsPullback h₁ (PR₁ ↘ Spec (.of R₁)) (PR ↘ Spec (.of R)) φ₁ :=
    IsPullback.of_hasPullback _ _
  let gR₁ : PR₁ ⟶ P := h₁ ≫ gR
  let fR₁ : Spec (.of R₁) ⟶ B := φ₁ ≫ fW
  have HR₁ : IsPullback gR₁ (PR₁ ↘ Spec (.of R₁)) pB fR₁ := H₁.paste_horiz HR
  let σR₁ : Spec (.of R₁) ⟶ PR₁ :=
    HR₁.lift (fR₁ ≫ σ) (𝟙 _)
      (by rw [Category.assoc, hσB, Category.comp_id, Category.id_comp])
  have hσR₁_g : σR₁ ≫ gR₁ = fR₁ ≫ σ := HR₁.lift_fst _ _ _
  have hσR₁_π : σR₁ ≫ (PR₁ ↘ Spec (.of R₁)) = 𝟙 _ := HR₁.lift_snd _ _ _
  -- Transfer `H¹ = 0`, flatness, and finiteness to `TR₁ := (pullback gR₁).obj T.obj`.
  let e_TR₁ : (Scheme.Modules.pullback h₁).obj TR ≅
      (Scheme.Modules.pullback gR₁).obj T.obj :=
    (Scheme.Modules.pullbackComp h₁ gR).app T.obj
  let TR₁ : PR₁.Modules := (Scheme.Modules.pullback gR₁).obj T.obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible PR₁ TR₁ :=
    ((InvertibleSheaf.pullback gR₁).obj T).property
  have : TR₁.IsQuasicoherent := ((InvertibleSheaf.pullback gR₁).obj T).isQuasicoherent_obj
  have hTR₁_H1 : Subsingleton (Cohomology TR₁ 1) :=
    (cohomologyBaseLinearEquivOfIso R₁ e_TR₁ 1).symm.toEquiv.subsingleton
  have HCR₁ : IsPullback (gR₁ ≫ pC) (PR₁ ↘ Spec (.of R₁)) (C ↘ Spec (.of Ω))
      (Spec.map (CommRingCat.ofHom (algebraMap Ω R₁))) := by
    have : Spec.map (CommRingCat.ofHom (algebraMap Ω R₁)) =
        φ₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap Ω R)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [this, Category.assoc]
    exact H₁.paste_horiz HCR
  have : Flat (PR₁ ↘ Spec (.of R₁)) := MorphismProperty.of_isPullback HCR₁ inferInstance
  obtain ⟨⟨UR₁, VR₁, hUR₁, hVR₁, hInterR₁, hUVR₁⟩, hfinR₁⟩ :=
    two_affine_opens_and_finite_cohomology_of_baseChange ν HCR₁
  have hTR₁_flf : Scheme.Modules.isFiniteLocallyFree PR₁ TR₁ :=
    ((InvertibleSheaf.toFiniteLocallyFree PR₁).obj ((InvertibleSheaf.pullback gR₁).obj T)).property
  have := Scheme.Modules.flat_sectionsBase_of_isAffineOpen R₁ TR₁ hTR₁_flf hUR₁
  have := Scheme.Modules.flat_sectionsBase_of_isAffineOpen R₁ TR₁ hTR₁_flf hVR₁
  have := Scheme.Modules.flat_sectionsBase_of_isAffineOpen R₁ TR₁ hTR₁_flf hInterR₁
  have : Module.Finite R₁ (Cohomology TR₁ 0) := hfinR₁ inferInstance TR₁ 0
  -- Step 3: Lift `R → κ` to `R₁ → κ`, set `p₁ = ker(R₁ → κ)`, show `ev₁` bijective at `κ₁`.
  have hf₁_unit_κ : IsUnit (algebraMap R κ f₁) :=
    isUnit_iff_ne_zero.mpr (mt Ideal.algebraMap_residueField_eq_zero.mp hf₁)
  let α₁κ : R₁ →+* κ := IsLocalization.Away.lift f₁ hf₁_unit_κ
  let : Algebra R₁ κ := α₁κ.toAlgebra
  have : IsScalarTower R R₁ κ := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R κ r = α₁κ (algebraMap R R₁ r)
    exact (IsLocalization.Away.lift_eq f₁ hf₁_unit_κ r).symm
  obtain ⟨p₁, e_γ, hp₁_ker, hγ_comp⟩ :=
    exists_residueField_iso_localization_away p f₁ hf₁_unit_κ
  have : p₁.asIdeal.IsPrime := p₁.isPrime
  let κ₁ : Type u := p₁.asIdeal.ResidueField
  let ev₁ : Cohomology TR₁ 0 →ₗ[R₁] R₁ :=
    evalCohomology τ fR₁ gR₁ σR₁ hσR₁_g hσR₁_π
  have hbij_κ : Function.Bijective (LinearMap.liftBaseChange κ
      ((Algebra.linearMap R₁ κ).comp ev₁)) := by
    let φ₁κ : Spec (.of κ) ⟶ Spec (.of R₁) :=
      Spec.map (CommRingCat.ofHom (algebraMap R₁ κ))
    have hφ₁κ_comp : φ₁κ ≫ φ₁ = φp := by
      dsimp only [φ₁κ, φ₁, φp]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact (IsScalarTower.algebraMap_eq R R₁ κ).symm
    have hφ₁κ_f : φ₁κ ≫ fR₁ = φp ≫ fW := by
      dsimp only [fR₁]; rw [← Category.assoc, hφ₁κ_comp]
    let hp₁ : Pp ⟶ PR₁ := H₁.lift gp ((Pp ↘ Spec (.of κ)) ≫ φ₁κ)
      (by rw [Category.assoc, hφ₁κ_comp, Hp.w])
    have hhp₁_h₁ : hp₁ ≫ h₁ = gp := H₁.lift_fst _ _ _
    have H_p₁ : IsPullback hp₁ (Pp ↘ Spec (.of κ)) (PR₁ ↘ Spec (.of R₁)) φ₁κ := by
      refine IsPullback.of_right ?_ (H₁.lift_snd _ _ _) H₁
      simpa only [hhp₁_h₁, hφ₁κ_comp] using Hp
    have hhp₁_g : hp₁ ≫ gR₁ = gp ≫ gR := by
      dsimp only [gR₁]; rw [← Category.assoc, hhp₁_h₁]
    let σp : Spec (.of κ) ⟶ Pp :=
      Hpb.lift (φp ≫ fW ≫ σ) (𝟙 _)
        (by rw [Category.assoc, Category.assoc, hσB, Category.comp_id, Category.id_comp])
    have hσp_g : σp ≫ (gp ≫ gR) = (φp ≫ fW) ≫ σ := by
      simpa only [Category.assoc] using Hpb.lift_fst _ _ _
    have hσp_π : σp ≫ (Pp ↘ Spec (.of κ)) = 𝟙 _ := Hpb.lift_snd _ _ _
    have hσp_h : σp ≫ hp₁ = φ₁κ ≫ σR₁ := by
      apply HR₁.hom_ext
      · calc (σp ≫ hp₁) ≫ gR₁ = σp ≫ hp₁ ≫ gR₁ := Category.assoc _ _ _
          _ = (φp ≫ fW) ≫ σ := by rw [hhp₁_g, hσp_g]
          _ = (φ₁κ ≫ fR₁) ≫ σ := by rw [hφ₁κ_f]
          _ = φ₁κ ≫ fR₁ ≫ σ := Category.assoc _ _ _
          _ = (φ₁κ ≫ σR₁) ≫ gR₁ := by rw [← hσR₁_g, Category.assoc]
      · rw [Category.assoc, H₁.lift_snd, ← Category.assoc, hσp_π, Category.id_comp,
          Category.assoc, hσR₁_π, Category.comp_id]
    have hbc := bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one H_p₁ TR₁
      hUR₁ hVR₁ hInterR₁ hUVR₁
    have hbij_Pp :
        Function.Bijective (evalCohomology τ (φp ≫ fW) (gp ≫ gR) σp hσp_g hσp_π) := by
      rw [← bijective_evalSection_iff_bijective_evalCohomology]
      let α_b : B.residueField b ⟶ CommRingCat.of κ := eRing.hom
      have hSpec_αb : Spec.map α_b = e_κ.hom := rfl
      have hα_b_bij : Function.Bijective α_b.hom :=
        eRing.commRingCatIsoToRingEquiv.bijective
      have hσp_e : σp ≫ e_Pp.hom = Spec.map α_b ≫ σb := by
        rw [hSpec_αb]
        apply Hpb0.hom_ext
        · calc (σp ≫ e_Pp.hom) ≫ gb = σp ≫ e_Pp.hom ≫ gb := Category.assoc _ _ _
            _ = (φp ≫ fW) ≫ σ := by rw [he_Pp_fst, hσp_g]
            _ = (e_κ.hom ≫ B.fromSpecResidueField b) ≫ σ := by rw [he_κ]
            _ = e_κ.hom ≫ B.fromSpecResidueField b ≫ σ := Category.assoc _ _ _
            _ = (e_κ.hom ≫ σb) ≫ gb := by rw [← hσb_g, Category.assoc]
        · rw [Category.assoc, he_Pp_snd, ← Category.assoc, hσp_π, Category.id_comp,
            Category.assoc, hσb_π, Category.comp_id]
      let e_trans :
          (Scheme.Modules.pullback e_Pp.hom).obj ((Scheme.Modules.pullback gb).obj T.obj) ≅
          (Scheme.Modules.pullback (gp ≫ gR)).obj T.obj :=
        (Scheme.Modules.pullbackComp e_Pp.hom gb).app T.obj ≪≫
          (Scheme.Modules.pullbackCongr he_Pp_fst).app T.obj
      have hpull_bij :
          Function.Bijective (fun s : Γ((Scheme.Modules.pullback gb).obj T.obj, ⊤) ↦
          e_trans.hom.app ⊤
            (e_Pp.hom.pullbackSectionsLE ((Scheme.Modules.pullback gb).obj T.obj) ⊤ ⊤
              (top_le_preimage_top e_Pp.hom) s)) := by
        have h1 : Function.Bijective
            (e_Pp.hom.pullbackSectionsLE ((Scheme.Modules.pullback gb).obj T.obj) ⊤ ⊤
              (top_le_preimage_top e_Pp.hom)) := by
          have hbi : Function.Bijective
              (e_Pp.hom.cohomologyPullback ((Scheme.Modules.pullback gb).obj T.obj) 0) := by
            let e_kb : k_b ≃ₐ[k_b] κ :=
              AlgEquiv.ofCommutes eRing.commRingCatIsoToRingEquiv fun _ ↦ rfl
            let e_ten : Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 0 ≃ₗ[k_b]
                κ ⊗[k_b] Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 0 :=
              (TensorProduct.lid k_b _).symm.trans
                (TensorProduct.congr e_kb.toLinearEquiv (LinearEquiv.refl k_b _))
            let e_bc0 :=
              cohomologyBaseChangeLinearEquiv H_e ((Scheme.Modules.pullback gb).obj T.obj) 0
            have heq : (e_Pp.hom.cohomologyPullback ((Scheme.Modules.pullback gb).obj T.obj) 0 :
                Cohomology ((Scheme.Modules.pullback gb).obj T.obj) 0 → _) = e_bc0 ∘ e_ten := by
              ext x
              change e_Pp.hom.cohomologyPullback _ 0 x = e_bc0 (e_kb 1 ⊗ₜ[k_b] x)
              rw [map_one, cohomologyBaseChangeLinearEquiv_tmul, one_smul]
            rw [heq]
            exact e_bc0.bijective.comp e_ten.bijective
          have hsq : e_Pp.hom.pullbackSectionsLE ((Scheme.Modules.pullback gb).obj T.obj) ⊤ ⊤
                (top_le_preimage_top e_Pp.hom) ∘
              cohomologyZeroEquiv ((Scheme.Modules.pullback gb).obj T.obj) =
              cohomologyZeroEquiv _ ∘
                e_Pp.hom.cohomologyPullback ((Scheme.Modules.pullback gb).obj T.obj) 0 := by
            ext x
            rw [Function.comp_apply, Function.comp_apply, Scheme.Hom.pullbackSectionsLE_apply,
              e_Pp.hom.cohomologyZeroEquiv_cohomologyPullback]
            exact Functor.map_apply_eq_self _ _ _
          have hcomp : Function.Bijective
              (e_Pp.hom.pullbackSectionsLE ((Scheme.Modules.pullback gb).obj T.obj) ⊤ ⊤
                (top_le_preimage_top e_Pp.hom) ∘
                cohomologyZeroEquiv ((Scheme.Modules.pullback gb).obj T.obj)) := by
            rw [hsq]
            exact (cohomologyZeroEquiv _).bijective.comp hbi
          exact (Function.Bijective.of_comp_iff _ (cohomologyZeroEquiv _).bijective).mp hcomp
        exact ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).comp h1
      have hcomm : evalSection τ (φp ≫ fW) (gp ≫ gR) σp hσp_g ∘
          (fun s ↦ e_trans.hom.app ⊤
            (e_Pp.hom.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top e_Pp.hom) s)) =
          α_b.hom ∘ evalSection τ (B.fromSpecResidueField b) gb σb hσb_g := by
        ext s
        exact evalSection_pullbackSections_comp τ α_b (B.fromSpecResidueField b) gb σb hσb_g
          (φp ≫ fW) (gp ≫ gR) σp hσp_g e_Pp.hom he_Pp_fst (by rw [hSpec_αb, he_κ]) hσp_e s
      have hcomp_bij : Function.Bijective
          (α_b.hom ∘ evalSection τ (B.fromSpecResidueField b) gb σb hσb_g) :=
        hα_b_bij.comp hbBij
      rw [← hcomm] at hcomp_bij
      exact (Function.Bijective.of_comp_iff _ hpull_bij).mp hcomp_bij
    have hcomp_eq : (fun z ↦ evalCohomology τ (φp ≫ fW) (gp ≫ gR) σp hσp_g hσp_π
        (cohomologyMapBaseLinear κ Pp
          (((Scheme.Modules.pullbackComp hp₁ gR₁).app T.obj ≪≫
            (Scheme.Modules.pullbackCongr hhp₁_g).app T.obj).hom) 0
          (cohomologyBaseChange H_p₁ TR₁ 0 z))) =
        LinearMap.liftBaseChange κ ((Algebra.linearMap R₁ κ).comp ev₁) := by
      ext z
      exact evalCohomology_cohomologyBaseChange τ fR₁ gR₁ σR₁ hσR₁_g hσR₁_π
        (φp ≫ fW) (gp ≫ gR) σp hσp_g hσp_π hp₁ hhp₁_g hφ₁κ_f hσp_h H_p₁ z
    rw [← hcomp_eq]
    have hmap_bij := bijective_cohomologyMapBaseLinear_of_iso κ
      ((Scheme.Modules.pullbackComp hp₁ gR₁).app T.obj ≪≫
        (Scheme.Modules.pullbackCongr hhp₁_g).app T.obj) 0
    exact hbij_Pp.comp (hmap_bij.comp hbc)
  -- Transport `hbij_κ` along `e_γ : κ₁ ≃+* κ` to `p₁.asIdeal.ResidueField`.
  have hbij_κ₁ : Function.Bijective (LinearMap.liftBaseChange κ₁
      ((Algebra.linearMap R₁ κ₁).comp ev₁)) := by
    let e_alg : κ₁ ≃ₐ[R₁] κ := AlgEquiv.ofCommutes e_γ hγ_comp
    let e_mod : κ₁ ⊗[R₁] Cohomology TR₁ 0 ≃ₗ[R₁] κ ⊗[R₁] Cohomology TR₁ 0 :=
      TensorProduct.congr e_alg.toLinearEquiv (LinearEquiv.refl R₁ _)
    have hsq : ∀ z : κ₁ ⊗[R₁] Cohomology TR₁ 0,
        e_γ (LinearMap.liftBaseChange κ₁ ((Algebra.linearMap R₁ κ₁).comp ev₁) z) =
          LinearMap.liftBaseChange κ ((Algebra.linearMap R₁ κ).comp ev₁) (e_mod z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        change e_γ (c * algebraMap R₁ κ₁ (ev₁ x)) = e_γ c * algebraMap R₁ κ (ev₁ x)
        rw [map_mul, hγ_comp]
        rfl
      | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    have hcomp :
        (e_γ : κ₁ → κ) ∘
          LinearMap.liftBaseChange κ₁ ((Algebra.linearMap R₁ κ₁).comp ev₁) =
        LinearMap.liftBaseChange κ ((Algebra.linearMap R₁ κ).comp ev₁) ∘ e_mod :=
      funext hsq
    have hbi := hbij_κ.comp e_mod.bijective
    rw [← hcomp] at hbi
    exact (Function.Bijective.of_comp_iff' e_γ.bijective _).mp hbi
  -- Step 4: Invert `g₂ ∉ p₁`, clear denominators to `f₂ ∉ p`, conclude on `D(f₁ * f₂)`.
  obtain ⟨g₂, hg₂_notMem, hbij_R₂⟩ :=
    exists_notMem_bijective_baseChange_away ev₁ p₁ hbij_κ₁
  obtain ⟨⟨f₂, ⟨s, ⟨k, hk⟩⟩⟩, hf₂_eq⟩ :=
    IsLocalization.surj (Submonoid.powers f₁) g₂
  dsimp only at hk hf₂_eq
  rw [← hk] at hf₂_eq
  have hf₂_notMem : f₂ ∉ p.asIdeal := by
    intro hmem
    have h0 : α₁κ (algebraMap R R₁ f₂) = 0 := by
      rw [IsLocalization.Away.lift_eq f₁ hf₁_unit_κ f₂]
      exact Ideal.algebraMap_residueField_eq_zero.mpr hmem
    rw [← hf₂_eq, map_mul, IsLocalization.Away.lift_eq f₁ hf₁_unit_κ (f₁ ^ k),
      map_pow] at h0
    rcases mul_eq_zero.mp h0 with hg₂0 | hf₁0
    · exact hg₂_notMem (hp₁_ker.symm ▸ hg₂0)
    · exact pow_ne_zero k hf₁_unit_κ.ne_zero hf₁0
  have hg_notMem : f₁ * f₂ ∉ p.asIdeal := fun hmem ↦
    (p.isPrime.mem_or_mem hmem).elim hf₁ hf₂_notMem
  have hb_good : b ∈ B.basicOpen (f₁ * f₂) := by
    rw [← hfp]
    have h1 : p ∈ fW ⁻¹ᵁ B.basicOpen (f₁ * f₂) := by
      rw [hW.fromSpec_preimage_basicOpen]
      exact hg_notMem
    exact h1
  exact ⟨B.basicOpen (f₁ * f₂), hb_good,
    bijective_evalSection_of_range_subset_basicOpen σ hσB T τ hW f₁ f₂ HR₁ σR₁
      hσR₁_g hσR₁_π UR₁ VR₁ hUR₁ hVR₁ hInterR₁ hUVR₁ g₂ k hf₂_eq hbij_R₂⟩

/-! ### Section 4: Gluing a global section nonvanishing along the section -/

/-- Pullback of an open subscheme `O ⊆ Y'` along `qY : PY ⟶ Y'` is `qY ⁻¹ᵁ O`. -/
private lemma isPullback_preimage_opens {PY Y' : Scheme.{u}} (qY : PY ⟶ Y') (O : Y'.Opens) :
    IsPullback (qY ⁻¹ᵁ O).ι (qY ∣_ O) qY O.ι :=
  (isPullback_morphismRestrict qY O).flip

/-- **Gluing theorem.** Suppose `Y'` is separated and `fY : Y' ⟶ B` maps into an open `U_good`
covered by opens `W` over which `evalSection` is bijective for every affine base change. Then
`gY^* T` on `PY = P ×_B Y'` admits a global section nonvanishing everywhere along
`σY : Y' ⟶ PY`. -/
theorem exists_globalSection_nonvanishing_along_section
    {B P Y' PY : Scheme.{u}}
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from Y'))]
    {pB : P ⟶ B} (σ : B ⟶ P) (_ : σ ≫ pB = 𝟙 B)
    (T : InvertibleSheaf P) (τ : (Scheme.Modules.pullback σ).obj T.obj ≅ 𝟙_ B.Modules)
    {fY : Y' ⟶ B} {gY : PY ⟶ P} {qY : PY ⟶ Y'}
    (HY : IsPullback gY qY pB fY)
    (σY : Y' ⟶ PY) (hσY_g : σY ≫ gY = fY ≫ σ) (hσY_q : σY ≫ qY = 𝟙 Y')
    (hgood : ∀ y : Y', ∃ W : B.Opens, fY y ∈ W ∧
      ∀ {R' : Type u} [CommRing R'] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R'))]
        (f : Spec (.of R') ⟶ B) (_ : Set.range f ⊆ (W : Set B))
        (g : X ⟶ P) (_ : IsPullback g (X ↘ Spec (.of R')) pB f)
        (σ_X : Spec (.of R') ⟶ X) (hσX : σ_X ≫ g = f ≫ σ)
        (_ : σ_X ≫ (X ↘ Spec (.of R')) = 𝟙 _),
        Function.Bijective (evalSection τ f g σ_X hσX)) :
    ∃ t : Γ((Scheme.Modules.pullback gY).obj T.obj, ⊤),
      ∀ y : Y', σY y ∈ ((Scheme.Modules.pullback gY).obj T.obj).nonvanishingLocus t := by
  let TY : PY.Modules := (Scheme.Modules.pullback gY).obj T.obj
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible PY TY :=
    ((InvertibleSheaf.pullback gY).obj T).property
  -- Lift `hO.fromSpec ≫ σY` into the open subscheme `qY ⁻¹ᵁ O`.
  let liftSec (O : Y'.Opens) (hO : IsAffineOpen O) : Spec Γ(Y', O) ⟶ (qY ⁻¹ᵁ O).toScheme :=
    IsOpenImmersion.lift (qY ⁻¹ᵁ O).ι (hO.fromSpec ≫ σY) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      change qY (σY (hO.fromSpec q)) ∈ (O : Set Y')
      have hpt : qY (σY (hO.fromSpec q)) = hO.fromSpec q :=
        congrArg (fun φ : Y' ⟶ Y' ↦ φ (hO.fromSpec q)) hσY_q
      rw [hpt, ← hO.range_fromSpec]
      exact ⟨q, rfl⟩)
  have hliftSec_ι (O : Y'.Opens) (hO : IsAffineOpen O) :
      liftSec O hO ≫ (qY ⁻¹ᵁ O).ι = hO.fromSpec ≫ σY :=
    IsOpenImmersion.lift_fac (qY ⁻¹ᵁ O).ι (hO.fromSpec ≫ σY) _
  have hliftSec_g (O : Y'.Opens) (hO : IsAffineOpen O) :
      liftSec O hO ≫ ((qY ⁻¹ᵁ O).ι ≫ gY) = (hO.fromSpec ≫ fY) ≫ σ := by
    rw [← Category.assoc, hliftSec_ι, Category.assoc, hσY_g, Category.assoc]
  -- Evaluation map `evOpen O hO : Γ(TY, qY ⁻¹ᵁ O) → Γ(Y', O)`.
  let evOpen (O : Y'.Opens) (hO : IsAffineOpen O) (s : Γ(TY, qY ⁻¹ᵁ O)) : Γ(Y', O) :=
    evalSection τ (hO.fromSpec ≫ fY) ((qY ⁻¹ᵁ O).ι ≫ gY) (liftSec O hO) (hliftSec_g O hO)
      (((Scheme.Modules.pullbackComp (qY ⁻¹ᵁ O).ι gY).hom.app T.obj).app ⊤
        ((qY ⁻¹ᵁ O).ι.pullbackSectionsLE TY (qY ⁻¹ᵁ O) ⊤
          (top_le_ι_preimage (qY ⁻¹ᵁ O)) s))
  -- Prove bijectivity of `evOpen O hO` whenever `O ≤ fY ⁻¹ᵁ W` for a good open `W`.
  have hevOpen_bij : ∀ (O : Y'.Opens) (hO : IsAffineOpen O) (W : B.Opens),
      (∀ {R' : Type u} [CommRing R'] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R'))]
        (f : Spec (.of R') ⟶ B) (_ : Set.range f ⊆ (W : Set B))
        (g : X ⟶ P) (_ : IsPullback g (X ↘ Spec (.of R')) pB f)
        (σ_X : Spec (.of R') ⟶ X) (hσX : σ_X ≫ g = f ≫ σ)
        (_ : σ_X ≫ (X ↘ Spec (.of R')) = 𝟙 _),
        Function.Bijective (evalSection τ f g σ_X hσX)) →
      O ≤ fY ⁻¹ᵁ W → Function.Bijective (evOpen O hO) := by
    intro O hO W hW hOW
    let OP : PY.Opens := qY ⁻¹ᵁ O
    let : Scheme.Over OP.toScheme (Spec Γ(Y', O)) := ⟨(qY ∣_ O) ≫ hO.isoSpec.hom⟩
    have Hpre : IsPullback OP.ι ((qY ∣_ O) ≫ hO.isoSpec.hom) qY hO.fromSpec := by
      refine IsPullback.of_iso (isPullback_preimage_opens qY O)
        (Iso.refl _) (Iso.refl _) hO.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
      · simp [OP]
      · simp
      · simp
      · simp
    have HO : IsPullback (OP.ι ≫ gY) (OP.toScheme ↘ Spec Γ(Y', O)) pB (hO.fromSpec ≫ fY) :=
      Hpre.paste_horiz HY
    have hrange : Set.range (hO.fromSpec ≫ fY) ⊆ (W : Set B) := by
      rintro _ ⟨q, rfl⟩
      have hmem : hO.fromSpec q ∈ (O : Set Y') := hO.range_fromSpec ▸ ⟨q, rfl⟩
      exact hOW hmem
    have hσO_π : liftSec O hO ≫ (OP.toScheme ↘ Spec Γ(Y', O)) = 𝟙 _ := by
      change liftSec O hO ≫ (qY ∣_ O) ≫ hO.isoSpec.hom = 𝟙 _
      apply (cancel_mono hO.isoSpec.inv).mp
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
      apply (cancel_mono O.ι).mp
      rw [Category.assoc, (isPullback_morphismRestrict qY O).w, ← Category.assoc,
        hliftSec_ι, Category.assoc, hσY_q, Category.comp_id, IsAffineOpen.isoSpec_inv_ι]
    have hbij1 := hW (hO.fromSpec ≫ fY) hrange (OP.ι ≫ gY) HO
      (liftSec O hO) (hliftSec_g O hO) hσO_π
    have hbij2 : Function.Bijective
        (((Scheme.Modules.pullbackComp OP.ι gY).hom.app T.obj).app ⊤) :=
      (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
    have hbij3 := Scheme.Modules.bijective_pullbackSectionsLE_ι TY OP ⊤ rfl
    exact hbij1.comp (hbij2.comp hbij3)
  -- Compatibility of `evOpen` with restriction along `O' ≤ O`.
  have hevOpen_res : ∀ {O O' : Y'.Opens} (hO : IsAffineOpen O) (hO' : IsAffineOpen O')
      (h : O' ≤ O) (s : Γ(TY, qY ⁻¹ᵁ O)),
      evOpen O' hO' (TY.presheaf.map (homOfLE (Set.preimage_mono h)).op s) =
        Y'.presheaf.map (homOfLE h).op (evOpen O hO s) := by
    intro O O' hO hO' h s
    let OP : PY.Opens := qY ⁻¹ᵁ O
    let OP' : PY.Opens := qY ⁻¹ᵁ O'
    let α : Γ(Y', O) ⟶ Γ(Y', O') := Y'.presheaf.map (homOfLE h).op
    let j : OP'.toScheme ⟶ OP.toScheme := PY.homOfLE (Set.preimage_mono h)
    have hj_ι : j ≫ OP.ι = OP'.ι := PY.homOfLE_ι _
    have hφ_f : Spec.map α ≫ hO.fromSpec = hO'.fromSpec :=
      hO.map_fromSpec hO' (homOfLE h).op
    have hj_g : j ≫ (OP.ι ≫ gY) = OP'.ι ≫ gY := by rw [← Category.assoc, hj_ι]
    have hσj : liftSec O' hO' ≫ j = Spec.map α ≫ liftSec O hO := by
      apply (cancel_mono OP.ι).mp
      rw [Category.assoc, hj_ι, hliftSec_ι, Category.assoc, hliftSec_ι,
        ← Category.assoc, hφ_f]
    -- Compare pulled-back section with restricted section.
    have hsec :
        (((Scheme.Modules.pullbackComp j (OP.ι ≫ gY)).app T.obj ≪≫
          (Scheme.Modules.pullbackCongr hj_g).app T.obj).hom).app ⊤
            (j.pullbackSectionsLE ((Scheme.Modules.pullback (OP.ι ≫ gY)).obj T.obj) ⊤ ⊤
              (top_le_preimage_top j)
              (((Scheme.Modules.pullbackComp OP.ι gY).hom.app T.obj).app ⊤
                (OP.ι.pullbackSectionsLE TY OP ⊤ (top_le_ι_preimage OP) s))) =
        ((Scheme.Modules.pullbackComp OP'.ι gY).hom.app T.obj).app ⊤
          (OP'.ι.pullbackSectionsLE TY OP' ⊤ (top_le_ι_preimage OP')
            (TY.presheaf.map (homOfLE (Set.preimage_mono h)).op s)) := by
      have hnat := j.pullbackSectionsLE_naturality ((Scheme.Modules.pullback OP.ι).obj TY) ⊤ ⊤
        (top_le_preimage_top j) ((Scheme.Modules.pullbackComp OP.ι gY).hom.app T.obj)
        (OP.ι.pullbackSectionsLE TY OP ⊤ (top_le_ι_preimage OP) s)
      rw [← hnat]
      let lhs_m : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback OP.ι).obj TY) ⟶
          (Scheme.Modules.pullback (OP'.ι ≫ gY)).obj T.obj :=
        (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackComp OP.ι gY).hom.app T.obj) ≫
          (Scheme.Modules.pullbackComp j (OP.ι ≫ gY)).hom.app T.obj ≫
          (Scheme.Modules.pullbackCongr hj_g).hom.app T.obj
      let rhs_m : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback OP.ι).obj TY) ⟶
          (Scheme.Modules.pullback (OP'.ι ≫ gY)).obj T.obj :=
        (Scheme.Modules.pullbackComp j OP.ι).hom.app TY ≫
          (Scheme.Modules.pullbackCongr hj_ι).hom.app TY ≫
          (Scheme.Modules.pullbackComp OP'.ι gY).hom.app T.obj
      have hlr : lhs_m = rhs_m :=
        pullbackComp_congr_assoc j OP.ι gY hj_ι hj_g T.obj
      have happ := congrArg
        (fun ψ ↦ ψ.app ⊤ (j.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top j)
          (OP.ι.pullbackSectionsLE TY OP ⊤ (top_le_ι_preimage OP) s))) hlr
      refine happ.trans ?_
      change ((Scheme.Modules.pullbackComp OP'.ι gY).hom.app T.obj).app ⊤
          (((Scheme.Modules.pullbackCongr hj_ι).hom.app TY).app ⊤
            (((Scheme.Modules.pullbackComp j OP.ι).hom.app TY).app ⊤
              (j.pullbackSectionsLE _ ⊤ ⊤ (top_le_preimage_top j)
                (OP.ι.pullbackSectionsLE TY OP ⊤ (top_le_ι_preimage OP) s)))) = _
      rw [Scheme.Hom.pullbackSectionsLE_comp_hom, Scheme.Hom.pullbackSectionsLE_congr]
      congr 1
      exact (Scheme.Hom.pullbackSectionsLE_map OP'.ι TY OP ⊤
        (fun x _ ↦ Set.preimage_mono h x.property) (homOfLE (Set.preimage_mono h))
        (top_le_ι_preimage OP') s).symm
    dsimp only [evOpen]
    rw [← hsec]
    exact evalSection_pullbackSections_comp τ α (hO.fromSpec ≫ fY) (OP.ι ≫ gY)
      (liftSec O hO) (hliftSec_g O hO) (hO'.fromSpec ≫ fY) (OP'.ι ≫ gY)
      (liftSec O' hO') (hliftSec_g O' hO') j hj_g
      (by rw [← Category.assoc, hφ_f]) hσj _
  -- Step 1: For each `y : Y'`, pick an affine open `O y ∋ y` mapping into a good open `W y`.
  have hcover_ex : ∀ y : Y', ∃ (O : Y'.Opens) (hO : IsAffineOpen O) (W : B.Opens),
      y ∈ O ∧ O ≤ fY ⁻¹ᵁ W ∧
      ∀ {R' : Type u} [CommRing R'] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R'))]
        (f : Spec (.of R') ⟶ B) (_ : Set.range f ⊆ (W : Set B))
        (g : X ⟶ P) (_ : IsPullback g (X ↘ Spec (.of R')) pB f)
        (σ_X : Spec (.of R') ⟶ X) (hσX : σ_X ≫ g = f ≫ σ)
        (_ : σ_X ≫ (X ↘ Spec (.of R')) = 𝟙 _),
        Function.Bijective (evalSection τ f g σ_X hσX) := fun y ↦ by
    obtain ⟨W, hyW, hW⟩ := hgood y
    obtain ⟨O, hO, hyO, hOW⟩ := exists_isAffineOpen_mem_and_subset (U := fY ⁻¹ᵁ W) hyW
    exact ⟨O, hO, W, hyO, hOW, hW⟩
  choose O hO W hyO hOW hW using hcover_ex
  -- Step 2: On each `O y`, take the unique section `t_loc y` with `evOpen = 1`.
  have hex_loc : ∀ y : Y', ∃ s : Γ(TY, qY ⁻¹ᵁ O y), evOpen (O y) (hO y) s = 1 := fun y ↦
    (hevOpen_bij (O y) (hO y) (W y) (hW y) (hOW y)).2 1
  choose t_loc ht_loc using hex_loc
  -- Step 3: Check compatibility on overlaps using injectivity of `evOpen`.
  let Ucov : Y' → PY.Opens := fun y ↦ qY ⁻¹ᵁ O y
  have hcov_top : (⊤ : PY.Opens) ≤ ⨆ y : Y', Ucov y := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨qY x, hyO (qY x)⟩
  let F : TopCat.Sheaf AddCommGrpCat PY := ⟨TY.presheaf, TY.isSheaf⟩
  have hcompat : ∀ y₁ y₂ : Y',
      TY.presheaf.map (homOfLE (inf_le_left : Ucov y₁ ⊓ Ucov y₂ ≤ Ucov y₁)).op
          (t_loc y₁) =
      TY.presheaf.map (homOfLE (inf_le_right : Ucov y₁ ⊓ Ucov y₂ ≤ Ucov y₂)).op
          (t_loc y₂) := by
    intro y₁ y₂
    have hO₁₂ : IsAffineOpen (O y₁ ⊓ O y₂) := (hO y₁).inf (hO y₂)
    have hbij₁₂ : Function.Bijective (evOpen (O y₁ ⊓ O y₂) hO₁₂) :=
      hevOpen_bij (O y₁ ⊓ O y₂) hO₁₂ (W y₁) (hW y₁) (inf_le_left.trans (hOW y₁))
    apply hbij₁₂.1
    have h1 := hevOpen_res (hO y₁) hO₁₂ inf_le_left (t_loc y₁)
    have h2 := hevOpen_res (hO y₂) hO₁₂ inf_le_right (t_loc y₂)
    rw [ht_loc y₁, map_one] at h1
    rw [ht_loc y₂, map_one] at h2
    exact h1.trans h2.symm
  -- Step 4: Glue `t_loc` into a global section `t ∈ Γ(TY, ⊤)`.
  obtain ⟨t, ht_spec, -⟩ := F.existsUnique_gluing' (U := Ucov) ⊤ (fun y ↦ homOfLE le_top)
    hcov_top t_loc hcompat
  refine ⟨t, fun y ↦ ?_⟩
  -- Step 5: Verify `σY y ∈ TY.nonvanishingLocus t` via Property B on `O y`.
  let OP := Ucov y
  have ht_res : TY.presheaf.map (homOfLE le_top : OP ⟶ ⊤).op t = t_loc y := ht_spec y
  let yO : (O y).toScheme := ⟨y, hyO y⟩
  let q : PrimeSpectrum Γ(Y', O y) := (hO y).isoSpec.hom yO
  have hfq : (hO y).fromSpec q = y := by
    have hinv : (hO y).isoSpec.inv ((hO y).isoSpec.hom yO) = yO := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    change (O y).ι ((hO y).isoSpec.inv ((hO y).isoSpec.hom yO)) = y
    rw [hinv]
    rfl
  have h1_notMem : evalSection τ ((hO y).fromSpec ≫ fY) (OP.ι ≫ gY)
      (liftSec (O y) (hO y)) (hliftSec_g (O y) (hO y))
      (((Scheme.Modules.pullbackComp OP.ι gY).hom.app T.obj).app ⊤
        (OP.ι.pullbackSectionsLE TY OP ⊤ (top_le_ι_preimage OP) (t_loc y))) ∉ q.asIdeal := by
    have hev : evalSection τ ((hO y).fromSpec ≫ fY) (OP.ι ≫ gY)
        (liftSec (O y) (hO y)) (hliftSec_g (O y) (hO y))
        (((Scheme.Modules.pullbackComp OP.ι gY).hom.app T.obj).app ⊤
          (OP.ι.pullbackSectionsLE TY OP ⊤ (top_le_ι_preimage OP) (t_loc y))) = 1 := ht_loc y
    rw [hev]
    exact q.isPrime.one_notMem
  have hmem1 := (evalSection_notMem_iff_mem_nonvanishingLocus τ ((hO y).fromSpec ≫ fY)
    (OP.ι ≫ gY) (liftSec (O y) (hO y)) (hliftSec_g (O y) (hO y)) _ q).mp h1_notMem
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible OP.toScheme
      ((Scheme.Modules.pullback gY ⋙ Scheme.Modules.pullback OP.ι).obj T.obj) :=
    ((InvertibleSheaf.pullback OP.ι).obj ((InvertibleSheaf.pullback gY).obj T)).property
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible OP.toScheme
      ((Scheme.Modules.pullback (OP.ι ≫ gY)).obj T.obj) :=
    ((InvertibleSheaf.pullback (OP.ι ≫ gY)).obj T).property
  change (liftSec (O y) (hO y)) q ∈
      ((Scheme.Modules.pullback (OP.ι ≫ gY)).obj T.obj).nonvanishingLocus
        (((Scheme.Modules.pullbackComp OP.ι gY).app T.obj).hom.app ⊤ _) at hmem1
  rw [Scheme.Modules.nonvanishingLocus_hom_app ((Scheme.Modules.pullbackComp OP.ι gY).app T.obj)]
    at hmem1
  change (liftSec (O y) (hO y)) q ∈
      ((Scheme.Modules.pullback OP.ι).obj TY).nonvanishingLocus
        (OP.ι.pullbackSectionsLE TY OP ⊤ (top_le_ι_preimage OP) (t_loc y)) at hmem1
  rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, Opens.mem_inf] at hmem1
  have hmem2 : OP.ι (liftSec (O y) (hO y) q) ∈ TY.nonvanishingLocus (t_loc y) := hmem1.2
  have hpt : OP.ι (liftSec (O y) (hO y) q) = σY y := by
    rw [← Scheme.Hom.comp_apply, hliftSec_ι, Scheme.Hom.comp_apply, hfq]
  rw [hpt, ← ht_res, Scheme.Modules.nonvanishingLocus_map, Opens.mem_inf] at hmem2
  exact hmem2.2

end TauCeti.AlgebraicGeometry.AbelianVariety
