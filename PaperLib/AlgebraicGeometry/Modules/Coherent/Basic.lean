module

public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.RingTheory.Coherent.Basic

import PaperLib.RingTheory.Coherent.Descent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-!
# Coherent Sheaves of Modules: Foundations, Zariski Locality, and Affine Characterization

Following Serre and Grothendieck (Stacks Project, Tag 01BV), a sheaf of `𝒪_X`-modules `M` on an
arbitrary scheme `X : Scheme.{u}` is *coherent* (`Scheme.Modules.IsCoherent M`) if `M` is of finite
type and for every open immersion `j : U ⟶ X`, every finite index type `I : Type u`, and every
morphism `φ : 𝒪_U^⊕I ⟶ M.restrict j` of `𝒪_U`-modules, `kernel φ` is of finite type on `U`. A
scheme `X` is *Oka-coherent* (`Scheme.IsOkaCoherent X`) if `𝟙_ X.Modules` is coherent.

Without Noetherian, quasi-compactness, or separation hypotheses on `X`, this module establishes:

- **Definitions and finiteness hierarchy**: `IsCoherent`, `isCoherent`, `CoherentSheaf`, and
  `IsOkaCoherent`; every coherent `𝒪_X`-module is of finite presentation, hence quasi-coherent and
  of finite type.
- **Isomorphism invariance, zero object, and Zariski locality**: coherence is invariant under
  isomorphisms, contains zero objects, restricts along open immersions, and descends along Zariski
  covers (`isCoherent_iff_of_iSup_eq_top`, `isCoherent_iff_of_isOpenCover`).
- **Affine section characterization and tilde equivalence**: coherence coincides with
  quasi-coherence plus affine-open module coherence
  (`isCoherent_iff_isQuasicoherent_and_forall_isAffineOpen`), and matches `Module.IsCoherent` and
  `TauCeti.IsCoherentRing` on `Spec R` (`tilde_isCoherent_iff`, `spec_isOkaCoherent_iff`).

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.IsCoherent`, `AlgebraicGeometry.Scheme.Modules.isCoherent`,
  `TauCeti.AlgebraicGeometry.CoherentSheaf`, `AlgebraicGeometry.Scheme.IsOkaCoherent`.
- `AlgebraicGeometry.Scheme.Modules.IsCoherent.toIsFinitePresentation`,
  `AlgebraicGeometry.Scheme.Modules.IsCoherent.toIsQuasicoherent`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_iff_of_iSup_eq_top`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_iff_of_isOpenCover`.
- `AlgebraicGeometry.Scheme.Modules.isCoherent_sections_of_isAffineOpen`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_of_isCoherent_sections`,
  `AlgebraicGeometry.Scheme.Modules.isCoherent_iff_isQuasicoherent_and_forall_isAffineOpen`,
  `AlgebraicGeometry.Scheme.Modules.tilde_isCoherent_iff`,
  `AlgebraicGeometry.Scheme.spec_isOkaCoherent_iff`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
  TopologicalSpace ZeroObject

universe u

/-! ### Definitions of coherent `𝒪_X`-modules, `Coh(X)`, and Oka-coherent schemes -/

namespace AlgebraicGeometry.Scheme.Modules

section Definitions

variable {X : Scheme.{u}}

/-- A sheaf of `𝒪_X`-modules `M` on a scheme `X` is *coherent* (Stacks Project, Tag 01BV) if `M` is
of finite type and for every open immersion `j : U ⟶ X`, every finite index type `I : Type u`, and
every `𝒪_U`-module morphism `φ : 𝒪_U^⊕I ⟶ M.restrict j`, the kernel `kernel φ` in `U.Modules` is of
finite type. -/
class IsCoherent (M : X.Modules) : Prop extends M.IsFiniteType where
  /-- Every morphism from a finite free `𝒪_U`-module into `M|_U` along an open immersion `j : U ⟶ X`
  has kernel of finite type. -/
  isFiniteType_kernel :
    ∀ {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (I : Type u) [Finite I]
      (φ : (SheafOfModules.free (R := U.ringCatSheaf) I : U.Modules) ⟶ M.restrict j),
      (kernel (C := U.Modules) φ).IsFiniteType

/-- Explicit characterization of `Scheme.Modules.IsCoherent` in terms of finite type and finite-type
relation kernels on all open subschemes. -/
theorem isCoherent_iff (M : X.Modules) :
    M.IsCoherent ↔
      M.IsFiniteType ∧
        ∀ {U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (I : Type u) [Finite I]
          (φ : (SheafOfModules.free (R := U.ringCatSheaf) I : U.Modules) ⟶ M.restrict j),
          (kernel (C := U.Modules) φ).IsFiniteType :=
  ⟨fun h ↦ ⟨h.toIsFiniteType, fun j _ I _ φ ↦ h.isFiniteType_kernel j I φ⟩,
    fun ⟨h₁, h₂⟩ ↦ { toIsFiniteType := h₁, isFiniteType_kernel := fun j _ I _ φ ↦ h₂ j I φ }⟩

variable (X) in
/-- Coherence as an `ObjectProperty` on `X.Modules`. -/
def isCoherent : ObjectProperty X.Modules :=
  fun M ↦ M.IsCoherent

/-- Definitional unfolding of `Scheme.Modules.isCoherent`. -/
theorem isCoherent_def (X : Scheme.{u}) :
    isCoherent X = fun M : X.Modules ↦ M.IsCoherent :=
  rfl

/-- Membership in the `ObjectProperty` `Scheme.Modules.isCoherent X` is equivalent to
`M.IsCoherent`. -/
@[simp, grind =]
theorem isCoherent_apply (M : X.Modules) :
    isCoherent X M ↔ M.IsCoherent :=
  Iff.rfl

end Definitions

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

/-- The full subcategory `Coh(X)` of coherent `𝒪_X`-modules inside `X.Modules`. -/
abbrev CoherentSheaf (X : Scheme.{u}) : Type _ :=
  (Scheme.Modules.isCoherent X).FullSubcategory

namespace CoherentSheaf

/-- Every object of `CoherentSheaf X` has a coherent underlying `𝒪_X`-module. -/
instance instIsCoherentObj {X : Scheme.{u}} (F : CoherentSheaf X) : F.obj.IsCoherent :=
  F.property

end CoherentSheaf

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- A scheme `X` is *Oka-coherent* (or has *coherent structure sheaf*) if its monoidal unit
structure sheaf `𝟙_ X.Modules` is a coherent `𝒪_X`-module. -/
class IsOkaCoherent (X : Scheme.{u}) : Prop where
  /-- The structure sheaf `𝟙_ X.Modules` is coherent. -/
  isCoherent_unit : (𝟙_ X.Modules).IsCoherent

/-- Definitional characterization of `Scheme.IsOkaCoherent` via coherence of `𝟙_ X.Modules`. -/
@[simp, grind =]
theorem isOkaCoherent_iff (X : Scheme.{u}) :
    X.IsOkaCoherent ↔ (𝟙_ X.Modules).IsCoherent :=
  ⟨fun h ↦ h.isCoherent_unit, fun h ↦ ⟨h⟩⟩

/-- On an Oka-coherent scheme `X`, the monoidal unit `𝟙_ X.Modules` is coherent. -/
instance instIsCoherentUnitOfIsOkaCoherent (X : Scheme.{u}) [hX : X.IsOkaCoherent] :
    (𝟙_ X.Modules).IsCoherent :=
  hX.isCoherent_unit

end AlgebraicGeometry.Scheme

/-! ### Finiteness hierarchy, isomorphism invariance, zero object, and Zariski locality -/

namespace AlgebraicGeometry.Scheme.Modules

section FinitenessAndLocality

private lemma exists_cover_epi_free_of_isFiniteType {X : Scheme.{u}} (M : X.Modules)
    (hM : M.IsFiniteType) :
    ∃ (A : Type u) (U : A → X.Opens), ⨆ a, U a = ⊤ ∧
      ∀ a, ∃ (I : Type u) (_ : Finite I)
        (π : (SheafOfModules.free (R := (U a).toScheme.ringCatSheaf) I : (U a).toScheme.Modules) ⟶
          M.restrict (U a).ι), Epi π := by
  obtain ⟨q, hq⟩ := @SheafOfModules.IsFiniteType.exists_localGeneratorsData.{u} _ _ _ _ _ _ M hM
  let U (a : q.I) : X.Opens := q.X a
  refine ⟨q.I, U, by simpa only [U, Opens.coversTop_iff, IsOpenCover] using q.coversTop, fun a ↦ ?_⟩
  let F : SheafOfModules (X.ringCatSheaf.over (U a)) ⥤ SheafOfModules (U a).toScheme.ringCatSheaf :=
    (Scheme.Modules.overEquiv (U a)).functor
  have : PreservesColimitsOfSize.{u, u} F :=
    (Scheme.Modules.overEquiv (U a)).toAdjunction.leftAdjoint_preservesColimits
  have : (q.generators a).IsFiniteType := hq.isFiniteType a
  let G := (q.generators a).mapIso F ((U a).sheafOfModulesEquivOverUnit X.ringCatSheaf).symm
    ((Scheme.Modules.overFunctorEquiv (U a)).app M)
  have : G.IsFiniteType := SheafOfModules.GeneratingSections.isFiniteType_mapIso _ _ _ _
  exact ⟨G.I, SheafOfModules.GeneratingSections.IsFiniteType.finite, G.π, G.epi⟩

private lemma isFinitePresentation_of_epi_free_of_epi_free_kernel
    {X : Scheme.{u}} (M : X.Modules) {I J : Type u} [Finite I] [Finite J]
    (π : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⟶ M) (hπ : Epi π)
    (σ : (SheafOfModules.free (R := X.ringCatSheaf) J : X.Modules) ⟶ kernel (C := X.Modules) π)
    (hσ : Epi σ) : M.IsFinitePresentation := by
  let FI : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  let FJ : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) J
  let πX : FI ⟶ M := π
  have : Epi πX := hπ
  let σX : FJ ⟶ kernel πX := σ
  have : Epi σX := hσ
  let f : FJ ⟶ FI := σX ≫ kernel.ι πX
  have hf : f ≫ πX = 0 := by simp [f]
  have hCok : IsColimit (CokernelCofork.ofπ πX hf) :=
    isCokernelEpiComp (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel πX)) σX rfl
  let Pr := SheafOfModules.presentationOfIsCokernelFree f πX hf hCok
  have : Pr.IsFinite := ⟨⟨inferInstanceAs (Finite I)⟩, ⟨inferInstanceAs (Finite J)⟩⟩
  exact Pr.isFinitePresentation

private lemma isFinitePresentation_of_epi_free_of_isFiniteType_kernel
    {X : Scheme.{u}} (M : X.Modules) {I : Type u} [Finite I]
    (π : (SheafOfModules.free (R := X.ringCatSheaf) I : X.Modules) ⟶ M) (hπ : Epi π)
    (hker : (kernel (C := X.Modules) π).IsFiniteType) : M.IsFinitePresentation := by
  obtain ⟨A, V, hV, hgen⟩ := exists_cover_epi_free_of_isFiniteType (kernel (C := X.Modules) π) hker
  refine isFinitePresentation_of_isFinitePresentation_restrict M V hV fun a ↦ ?_
  obtain ⟨J, hJ, σ₀, hσ₀⟩ := hgen a
  have : Finite J := hJ
  let Rv : X.Modules ⥤ (V a).toScheme.Modules := restrictFunctor (V a).ι
  let FI : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) I
  let FVI : (V a).toScheme.Modules := SheafOfModules.free (R := (V a).toScheme.ringCatSheaf) I
  let FVJ : (V a).toScheme.Modules := SheafOfModules.free (R := (V a).toScheme.ringCatSheaf) J
  let πX : FI ⟶ M := π
  have : Epi πX := hπ
  let σ₀V : FVJ ⟶ Rv.obj (kernel πX) := σ₀
  have : Epi σ₀V := hσ₀
  let eFree : Rv.obj FI ≅ FVI := restrictFreeIso (V a).ι I
  let πV : FVI ⟶ Rv.obj M := eFree.inv ≫ Rv.map πX
  let eK : Rv.obj (kernel πX) ≅ kernel (C := (V a).toScheme.Modules) πV :=
    PreservesKernel.iso Rv πX ≪≫
      kernel.mapIso (Rv.map πX) πV eFree (Iso.refl _) (by simp [πV])
  exact isFinitePresentation_of_epi_free_of_epi_free_kernel (Rv.obj M) πV
    (epi_comp eFree.inv (Rv.map πX)) (σ₀V ≫ eK.hom) (epi_comp σ₀V eK.hom)

namespace IsCoherent

/-- Every coherent `𝒪_X`-module is of finite presentation. -/
instance (priority := 100) toIsFinitePresentation {X : Scheme.{u}} (M : X.Modules)
    [hM : M.IsCoherent] : M.IsFinitePresentation := by
  obtain ⟨A, U, hU, hgen⟩ := exists_cover_epi_free_of_isFiniteType M hM.toIsFiniteType
  refine isFinitePresentation_of_isFinitePresentation_restrict M U hU fun a ↦ ?_
  obtain ⟨I, hI, π, hπ⟩ := hgen a
  have : Finite I := hI
  exact isFinitePresentation_of_epi_free_of_isFiniteType_kernel (M.restrict (U a).ι) π hπ
    (hM.isFiniteType_kernel (U a).ι I π)

/-- Every coherent `𝒪_X`-module is quasi-coherent. -/
instance (priority := 100) toIsQuasicoherent {X : Scheme.{u}} (M : X.Modules)
    [M.IsCoherent] : M.IsQuasicoherent :=
  SheafOfModules.instIsQuasicoherentOfIsFinitePresentation M

end IsCoherent

/-- Coherence of `𝒪_X`-modules is preserved along `𝒪_X`-module isomorphisms. -/
theorem IsCoherent.of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) [hM : M.IsCoherent] :
    N.IsCoherent where
  toIsFiniteType := SheafOfModules.IsFiniteType.of_iso (R := X.ringCatSheaf) e
  isFiniteType_kernel {U} j _ I _ φ := by
    let F : U.Modules := SheafOfModules.free (R := U.ringCatSheaf) I
    let φU : F ⟶ N.restrict j := φ
    let eR : M.restrict j ≅ N.restrict j := (restrictFunctor j).mapIso e
    have : (kernel (C := U.Modules) (φU ≫ eR.inv)).IsFiniteType :=
      hM.isFiniteType_kernel j I (φU ≫ eR.inv)
    exact SheafOfModules.IsFiniteType.of_iso (R := U.ringCatSheaf)
      (M := kernel (C := U.Modules) (φU ≫ eR.inv)) (N := kernel (C := U.Modules) φU)
      (kernelCompMono φU eR.inv)

/-- Isomorphic `𝒪_X`-modules are simultaneously coherent. -/
theorem isCoherent_iff_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    M.IsCoherent ↔ N.IsCoherent :=
  ⟨fun _ ↦ IsCoherent.of_iso e, fun _ ↦ IsCoherent.of_iso e.symm⟩

/-- `Scheme.Modules.isCoherent X` is closed under isomorphisms in `X.Modules`. -/
instance instIsClosedUnderIsomorphismsIsCoherent (X : Scheme.{u}) :
    (isCoherent X).IsClosedUnderIsomorphisms where
  of_iso e hM := @IsCoherent.of_iso X _ _ e hM

/-- Every zero object of `X.Modules` is coherent. -/
theorem IsCoherent.of_isZero {X : Scheme.{u}} {M : X.Modules} (hM : IsZero M) : M.IsCoherent := by
  let F0 : X.Modules := SheafOfModules.free (R := X.ringCatSheaf) PEmpty.{u + 1}
  have hπ0 : Epi (0 : F0 ⟶ M) := ⟨fun g h _ ↦ hM.eq_of_src g h⟩
  let eK0 : F0 ≅ kernel (C := X.Modules) (0 : F0 ⟶ M) := (kernelZeroIsoSource (C := X.Modules)).symm
  have : M.IsFinitePresentation :=
    isFinitePresentation_of_epi_free_of_epi_free_kernel M (0 : F0 ⟶ M) hπ0 eK0.hom
      (inferInstanceAs (Epi (C := X.Modules) eK0.hom))
  refine { toIsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M,
           isFiniteType_kernel := fun {U} j _ I _ φ ↦ ?_ }
  let F : U.Modules := SheafOfModules.free (R := U.ringCatSheaf) I
  let φU : F ⟶ M.restrict j := φ
  have hZeroU : IsZero (M.restrict j) := (restrictFunctor j).map_isZero hM
  have hφ : φU = 0 := hZeroU.eq_of_tgt φU 0
  have hFFP : F.IsFinitePresentation :=
    inferInstanceAs (SheafOfModules.free (R := U.ringCatSheaf) I).IsFinitePresentation
  have : F.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation F
  let eK : kernel (C := U.Modules) φU ≅ F :=
    eqToIso (by rw [hφ]) ≪≫ kernelZeroIsoSource (C := U.Modules)
  exact SheafOfModules.IsFiniteType.of_iso (R := U.ringCatSheaf) (M := F)
    (N := kernel (C := U.Modules) φU) eK.symm

/-- The zero `𝒪_X`-module `0 : X.Modules` is coherent on every scheme `X`. -/
instance instIsCoherentZero (X : Scheme.{u}) : (0 : X.Modules).IsCoherent :=
  IsCoherent.of_isZero (isZero_zero X.Modules)

/-- `Scheme.Modules.isCoherent X` contains a zero object for every scheme `X`. -/
instance instContainsZeroIsCoherent (X : Scheme.{u}) : (isCoherent X).ContainsZero where
  exists_zero := ⟨0, isZero_zero X.Modules, instIsCoherentZero X⟩

/-- Restriction `M.restrict j` along any open immersion `j : U ⟶ X` preserves coherence. -/
instance instIsCoherentRestrict {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) [hM : M.IsCoherent] : (M.restrict j).IsCoherent where
  toIsFiniteType := inferInstance
  isFiniteType_kernel {V} k _ I _ φ := by
    let F : V.Modules := SheafOfModules.free (R := V.ringCatSheaf) I
    let φV : F ⟶ (M.restrict j).restrict k := φ
    let e : (M.restrict j).restrict k ≅ M.restrict (k ≫ j) :=
      ((restrictFunctorComp k j).app M).symm
    have : (kernel (C := V.Modules) (φV ≫ e.hom)).IsFiniteType :=
      hM.isFiniteType_kernel (k ≫ j) I (φV ≫ e.hom)
    exact SheafOfModules.IsFiniteType.of_iso (R := V.ringCatSheaf)
      (M := kernel (C := V.Modules) (φV ≫ e.hom)) (N := kernel (C := V.Modules) φV)
      (kernelCompMono φV e.hom)

/-- Restriction along an isomorphism of schemes preserves and reflects coherence. -/
theorem isCoherent_restrict_iff_of_isIso {X Y : Scheme.{u}} (M : X.Modules) (f : Y ⟶ X)
    [IsIso f] : (M.restrict f).IsCoherent ↔ M.IsCoherent := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  let e : X ≅ Y := (asIso f).symm
  have : ((restrictFunctor e.inv ⋙ restrictFunctor e.hom).obj M).IsCoherent :=
    inferInstanceAs ((M.restrict f).restrict (inv f)).IsCoherent
  exact IsCoherent.of_iso ((restrictFunctorInvCompHomIso e).app M)

/-- **Zariski open-cover descent for coherent `𝒪_X`-modules**: if `{U i}` covers `X`
(`⨆ i, U i = ⊤`) and `M.restrict (U i).ι` is coherent for every `i`, then `M` is coherent on `X`. -/
theorem isCoherent_of_iSup_eq_top {X : Scheme.{u}} {ι : Sort*} (M : X.Modules)
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) (h : ∀ i, (M.restrict (U i).ι).IsCoherent) :
    M.IsCoherent := by
  let V : Set.range U → X.Opens := Subtype.val
  have hVtop : ⨆ v, V v = ⊤ := by
    rw [← hU]
    exact iSup_range' id U
  have hVcoh (v : Set.range U) : (M.restrict (V v).ι).IsCoherent := by
    obtain ⟨_, i, rfl⟩ := v
    exact h i
  have hMft : M.IsFiniteType :=
    TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict M V hVtop
      fun v ↦ (hVcoh v).toIsFiniteType
  refine { toIsFiniteType := hMft, isFiniteType_kernel := fun {W} j _ I _ φ ↦ ?_ }
  let Wv (v : Set.range U) : W.Opens := j ⁻¹ᵁ V v
  have hWvtop : ⨆ v, Wv v = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx : j.base x ∈ ⨆ v, V v := by simp [hVtop]
    obtain ⟨v, hv⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨v, hv⟩
  refine TauCeti.AlgebraicGeometry.isFiniteType_of_isFiniteType_restrict
    (kernel (C := W.Modules) φ) Wv hWvtop fun v ↦ ?_
  let fv : (Wv v).toScheme ⟶ (V v).toScheme := j.resLE (V v) (Wv v) le_rfl
  have : IsOpenImmersion fv := by
    dsimp [fv, Scheme.Hom.resLE]
    infer_instance
  let Rw : W.Modules ⥤ (Wv v).toScheme.Modules := restrictFunctor (Wv v).ι
  let FI : W.Modules := SheafOfModules.free (R := W.ringCatSheaf) I
  let FWI : (Wv v).toScheme.Modules := SheafOfModules.free (R := (Wv v).toScheme.ringCatSheaf) I
  let φW : FI ⟶ M.restrict j := φ
  let eFree : Rw.obj FI ≅ FWI := restrictFreeIso (Wv v).ι I
  let eTarget : Rw.obj (M.restrict j) ≅ (M.restrict (V v).ι).restrict fv :=
    ((restrictFunctorComp (Wv v).ι j).app M).symm ≪≫
      (restrictFunctorCongr (j.resLE_comp_ι le_rfl).symm).app M ≪≫
      (restrictFunctorComp fv (V v).ι).app M
  let ψ : FWI ⟶ (M.restrict (V v).ι).restrict fv :=
    eFree.inv ≫ Rw.map φW ≫ eTarget.hom
  have : (kernel (C := (Wv v).toScheme.Modules) ψ).IsFiniteType :=
    (hVcoh v).isFiniteType_kernel fv I ψ
  let eK : Rw.obj (kernel (C := W.Modules) φ) ≅ kernel (C := (Wv v).toScheme.Modules) ψ :=
    PreservesKernel.iso Rw φW ≪≫
      kernel.mapIso (Rw.map φW) ψ eFree eTarget (by simp [ψ])
  exact SheafOfModules.IsFiniteType.of_iso (R := (Wv v).toScheme.ringCatSheaf) eK.symm

/-- Coherence on `X` is equivalent to coherence on every member of an open cover `⨆ i, U i = ⊤`. -/
theorem isCoherent_iff_of_iSup_eq_top {X : Scheme.{u}} {ι : Sort*} (M : X.Modules)
    (U : ι → X.Opens) (hU : ⨆ i, U i = ⊤) :
    M.IsCoherent ↔ ∀ i, (M.restrict (U i).ι).IsCoherent :=
  ⟨fun _ _ ↦ inferInstance, isCoherent_of_iSup_eq_top M U hU⟩

/-- Coherence on `X` is equivalent to coherence on every member of a topological `IsOpenCover`. -/
theorem isCoherent_iff_of_isOpenCover {X : Scheme.{u}} {ι : Type*} (M : X.Modules)
    {U : ι → X.Opens} (hU : IsOpenCover U) :
    M.IsCoherent ↔ ∀ i, (M.restrict (U i).ι).IsCoherent :=
  isCoherent_iff_of_iSup_eq_top M U hU

end FinitenessAndLocality

end AlgebraicGeometry.Scheme.Modules

/-! ### Affine section characterization, tilde equivalence, and affine Oka-coherence -/

namespace AlgebraicGeometry.Scheme.Modules

section AffineCharacterization

private lemma fg_ker_of_finitePresentation_of_isCoherent {R P Q : Type*} [Ring R]
    [AddCommGroup P] [Module R P] [Module.FinitePresentation R P]
    [AddCommGroup Q] [Module R Q] [Module.IsCoherent R Q] (f : P →ₗ[R] Q) :
    (LinearMap.ker f).FG := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R P
  have hker : (LinearMap.ker (f ∘ₗ p)).FG :=
    (Module.isCoherent_iff_forall_fg_ker.mp ‹_›).2 n (f ∘ₗ p)
  have hmap : (LinearMap.ker (f ∘ₗ p)).map p = LinearMap.ker f := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply]
    exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv, fun hx ↦ by
      obtain ⟨v, rfl⟩ := hp x
      exact ⟨v, hx, rfl⟩⟩
  exact hmap ▸ hker.map p

private lemma isCoherent_moduleSpecΓ {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [hM : M.IsCoherent] : Module.IsCoherent R (moduleSpecΓFunctor.obj M) := by
  rw [Module.isCoherent_iff_forall_fg_ker]
  refine ⟨finite_moduleSpecΓ M,
    fun (n : ℕ) (f : (Fin n → R) →ₗ[R] (moduleSpecΓFunctor.obj M : ModuleCat.{u} R)) ↦ ?_⟩
  classical
  let I : Type u := ULift.{u} (Fin n)
  let eFin : (I →₀ R) ≃ₗ[R] (Fin n → R) :=
    Finsupp.linearEquivFunOnFinite R R I ≪≫ₗ LinearEquiv.funCongrLeft R R Equiv.ulift.symm
  let f₀ : ModuleCat.of R (I →₀ R) ⟶ moduleSpecΓFunctor.obj M :=
    ModuleCat.homEquiv.symm (f ∘ₗ eFin.toLinearMap)
  let F : (Spec R).Modules := SheafOfModules.free (R := (Spec R).ringCatSheaf) I
  let eFree : (tilde (ModuleCat.of R (I →₀ R)) : (Spec R).Modules) ≅ F :=
    tildeFinsupp I
  let eM : (tilde (moduleSpecΓFunctor.obj M) : (Spec R).Modules) ≅ M :=
    @asIso (Spec R).Modules _ _ _ ((tilde.adjunction (R := R)).counit.app M)
      (isIso_fromTildeΓ_of_isQuasicoherent M)
  let φ : F ⟶ M := eFree.inv ≫ tilde.map f₀ ≫ eM.hom
  let eId : M ≅ M.restrict (𝟙 (Spec R)) := (restrictFunctorId.app M).symm
  have : (kernel (C := (Spec R).Modules) (φ ≫ eId.hom)).IsFiniteType :=
    hM.isFiniteType_kernel (𝟙 (Spec R)) I (φ ≫ eId.hom)
  have : (kernel (C := (Spec R).Modules) φ).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso (R := (Spec R).ringCatSheaf)
      (M := kernel (C := (Spec R).Modules) (φ ≫ eId.hom)) (N := kernel (C := (Spec R).Modules) φ)
      (kernelCompMono φ eId.hom)
  let eK : (tilde (kernel f₀) : (Spec R).Modules) ≅ kernel (C := (Spec R).Modules) φ :=
    PreservesKernel.iso (tilde.functor R) f₀ ≪≫
      kernel.mapIso (tilde.map f₀) φ eFree eM (by simp only [φ, Iso.hom_inv_id_assoc])
  have : (tilde (kernel f₀)).IsFiniteType :=
    SheafOfModules.IsFiniteType.of_iso (R := (Spec R).ringCatSheaf) eK.symm
  have : Module.Finite R (kernel f₀ : ModuleCat.{u} R) :=
    (ModuleCat.isFiniteType_tilde_iff (kernel f₀)).mp this
  have hfg₀ : (LinearMap.ker f₀.hom).FG :=
    Module.Finite.iff_fg.mp (Module.Finite.equiv (ModuleCat.kernelIsoKer f₀).toLinearEquiv)
  have hmap : (LinearMap.ker f₀.hom).map eFin.toLinearMap = LinearMap.ker f := by
    ext v
    have hf₀ : f₀.hom = f ∘ₗ eFin.toLinearMap := ModuleCat.homEquiv.apply_symm_apply _
    simp only [Submodule.mem_map, LinearMap.mem_ker, hf₀, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ hwv ▸ hw,
      fun hv ↦ ⟨eFin.symm v, by simpa using hv, eFin.apply_symm_apply v⟩⟩
  exact hmap ▸ hfg₀.map eFin.toLinearMap

/-- Over any affine open `U ⊆ X`, the section module `Γ(M, U)` of a coherent `𝒪_X`-module `M` is a
coherent `Γ(X, U)`-module. -/
theorem isCoherent_sections_of_isAffineOpen {X : Scheme.{u}} (M : X.Modules) [M.IsCoherent]
    (U : X.Opens) (hU : IsAffineOpen U) : Module.IsCoherent Γ(X, U) Γ(M, U) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hSpec : Module.IsCoherent Γ(X, U) (moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)) :=
    isCoherent_moduleSpecΓ (M.restrict hU.fromSpec)
  exact @Module.IsCoherent.of_equiv _ _ _ _ _ _ _ _ hSpec (M.fromSpecSectionsEquiv hU).symm

private lemma isCoherent_restrict_sections {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    (M : X.Modules) (W : U.Opens) [Module.IsCoherent Γ(X, j ''ᵁ W) Γ(M, j ''ᵁ W)] :
    Module.IsCoherent Γ(U, W) Γ(M.restrict j, W) := by
  let eR : Γ(X, j ''ᵁ W) ≃+* Γ(U, W) := (j.appIso W).commRingCatIsoToRingEquiv
  let : Algebra Γ(X, j ''ᵁ W) Γ(U, W) := eR.toRingHom.toAlgebra
  have hsurj : Function.Surjective (algebraMap Γ(X, j ''ᵁ W) Γ(U, W)) := eR.surjective
  have : Module.FinitePresentation Γ(X, j ''ᵁ W) Γ(U, W) :=
    Module.FinitePresentation.of_equiv
      (LinearEquiv.ofBijective (Algebra.linearMap _ _) eR.bijective)
  let : Module Γ(X, j ''ᵁ W) Γ(M.restrict j, W) :=
    Module.compHom Γ(M.restrict j, W) (algebraMap Γ(X, j ''ᵁ W) Γ(U, W))
  have : IsScalarTower Γ(X, j ''ᵁ W) Γ(U, W) Γ(M.restrict j, W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  let eM : Γ(M.restrict j, W) ≃ₗ[Γ(X, j ''ᵁ W)] Γ(M, j ''ᵁ W) :=
    { toFun := (M.restrictAppIso j W).hom
      invFun := (M.restrictAppIso j W).inv
      map_add' := map_add _
      map_smul' := fun r x ↦ by
        have h := M.smul_restrictAppIso_hom_apply j W ((j.appIso W).hom r) x
        simp only [Iso.hom_inv_id_apply] at h
        exact h
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp }
  rw [Module.isCoherent_iff_of_surjective hsurj]
  exact Module.IsCoherent.of_equiv eM.symm

/-- A quasi-coherent `𝒪_X`-module `M` whose sections `Γ(M, U)` are coherent over `Γ(X, U)` for
every affine open `U ⊆ X` is coherent on `X`. -/
theorem isCoherent_of_isCoherent_sections {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    (h : ∀ U : X.Opens, IsAffineOpen U → Module.IsCoherent Γ(X, U) Γ(M, U)) :
    M.IsCoherent := by
  have hMft : M.IsFiniteType :=
    isFiniteType_of_finite_sections M fun U hU ↦ (h U hU).toFinite
  refine { toIsFiniteType := hMft, isFiniteType_kernel := fun {V} j _ I _ φ ↦ ?_ }
  let F : V.Modules := SheafOfModules.free (R := V.ringCatSheaf) I
  let φV : F ⟶ M.restrict j := φ
  have hFFP : F.IsFinitePresentation :=
    inferInstanceAs (SheafOfModules.free (R := V.ringCatSheaf) I).IsFinitePresentation
  have : F.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation F
  refine isFiniteType_of_finite_sections (kernel (C := V.Modules) φV) fun W hW ↦ ?_
  have hjW : IsAffineOpen (j ''ᵁ W) := by rwa [j.isAffineOpen_iff_of_isOpenImmersion]
  have : Module.IsCoherent Γ(X, j ''ᵁ W) Γ(M, j ''ᵁ W) := h (j ''ᵁ W) hjW
  have : Module.IsCoherent Γ(V, W) Γ(M.restrict j, W) := isCoherent_restrict_sections j M W
  have : Module.FinitePresentation Γ(V, W) Γ(F, W) :=
    F.finitePresentation_sections_of_isAffineOpen W hW
  let E := sectionsFunctor W
  have : PreservesFiniteLimits E := inferInstanceAs (PreservesFiniteLimits
    (SheafOfModules.forget V.ringCatSheaf ⋙ PresheafOfModules.evaluation _ (op W)))
  let f : Γ(F, W) →ₗ[Γ(V, W)] Γ(M.restrict j, W) := (E.map φV).hom
  have hfg : (LinearMap.ker f).FG := fg_ker_of_finitePresentation_of_isCoherent f
  have : Module.Finite Γ(V, W) (LinearMap.ker f) := Module.Finite.iff_fg.mpr hfg
  let e : Γ(kernel (C := V.Modules) φV, W) ≃ₗ[Γ(V, W)] LinearMap.ker f :=
    (PreservesKernel.iso E φV ≪≫ ModuleCat.kernelIsoKer (E.map φV)).toLinearEquiv
  exact Module.Finite.equiv e.symm

/-- **Affine section characterization of coherent `𝒪_X`-modules**: an `𝒪_X`-module `M` on an
arbitrary scheme `X` is coherent if and only if `M` is quasi-coherent and for every affine open
`U ⊆ X`, `Γ(M, U)` is a coherent `Γ(X, U)`-module. -/
theorem isCoherent_iff_isQuasicoherent_and_forall_isAffineOpen {X : Scheme.{u}} (M : X.Modules) :
    M.IsCoherent ↔
      M.IsQuasicoherent ∧ ∀ U : X.Opens, IsAffineOpen U → Module.IsCoherent Γ(X, U) Γ(M, U) :=
  ⟨fun h ↦ ⟨@IsCoherent.toIsQuasicoherent X M h,
      fun U hU ↦ @isCoherent_sections_of_isAffineOpen X M h U hU⟩,
    fun ⟨hqc, hsec⟩ ↦ @isCoherent_of_isCoherent_sections X M hqc hsec⟩

private lemma isCoherent_sections_tilde_of_isAffineOpen {R : CommRingCat.{u}}
    (M : ModuleCat.{u} R) [Module.IsCoherent R M] (U : (Spec R).Opens)
    (hU : IsAffineOpen U) : Module.IsCoherent Γ(Spec R, U) Γ(tilde M, U) := by
  let hTop : IsAffineOpen (⊤ : (Spec R).Opens) := isAffineOpen_top (Spec R)
  have hΓTop : Module.IsCoherent Γ(Spec R, ⊤) Γ(tilde M, ⊤) := by
    have hbij : Function.Bijective (Algebra.linearMap R Γ(Spec R, ⊤)) := by
      simpa [Algebra.coe_linearMap, IsAffineOpen.algebraMap_Spec_obj] using
        ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv
    have : Module.FinitePresentation R Γ(Spec R, ⊤) :=
      Module.FinitePresentation.of_equiv (LinearEquiv.ofBijective _ hbij)
    rw [Module.isCoherent_iff_of_surjective hbij.surjective]
    let eM : M ≃ₗ[R] moduleSpecΓFunctor.obj (tilde M) :=
      ((tilde.toTildeΓNatIso (R := R)).app M).toLinearEquiv
    have : Module.IsCoherent R (moduleSpecΓFunctor.obj (tilde M)) :=
      Module.IsCoherent.of_equiv eM
    let eId : (moduleSpecΓFunctor.obj (tilde M) : ModuleCat.{u} R) ≃ₗ[R] Γ(tilde M, ⊤) :=
      { AddEquiv.refl _ with
        map_smul' := fun r x ↦ by
          have h1 : ((Spec R).ringCatSheaf.obj.map
              ((initialOpOfTerminal isTerminalTop).to (.op ⊤))).hom = RingHom.id _ := by
            rw [IsInitial.to_self, CategoryTheory.Functor.map_id]
            rfl
          exact congrArg (fun φ : _ →+* _ ↦ φ ((Scheme.ΓSpecIso R).inv.hom r) •
            (show (tilde M).val.obj (.op ⊤) from x)) h1 }
    exact Module.IsCoherent.of_equiv eId
  let s : Set Γ(Spec R, U) :=
    {g | ∃ f : Γ(Spec R, ⊤), (Spec R).basicOpen f ≤ U ∧
      (Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op f = g}
  have hs : Ideal.span s = ⊤ := hTop.span_restrict_basicOpen_le_eq_top hU le_top
  have loc (g : s) : IsLocalization.Away g.val Γ(Spec R, (Spec R).basicOpen g.val) :=
    hU.isLocalization_basicOpen g.val
  have modloc (g : s) : IsLocalizedModule.Away g.val ((tilde M).basicOpenRestrict g.val) :=
    (tilde M).isLocalizedModule_basicOpenRestrict hU g.val
  refine Module.IsCoherent.of_localizationSpan' s hs
    (Rₚ := fun g ↦ Γ(Spec R, (Spec R).basicOpen g.val))
    (Mₚ := fun g ↦ Γ(tilde M, (Spec R).basicOpen g.val))
    (fun g ↦ (tilde M).basicOpenRestrict g.val) fun g ↦ ?_
  obtain ⟨f, hfU, hfg⟩ := g.property
  have hbo : (Spec R).basicOpen g.val = (Spec R).basicOpen f := by
    rw [← hfg, Scheme.basicOpen_res, inf_eq_right.mpr hfU]
  have locTop : IsLocalization.Away f Γ(Spec R, (Spec R).basicOpen f) :=
    hTop.isLocalization_basicOpen f
  have modlocTop : IsLocalizedModule.Away f ((tilde M).basicOpenRestrict f) :=
    (tilde M).isLocalizedModule_basicOpenRestrict hTop f
  have hcoh_f : Module.IsCoherent Γ(Spec R, (Spec R).basicOpen f)
      Γ(tilde M, (Spec R).basicOpen f) :=
    Module.IsCoherent.of_isLocalizedModule (Submonoid.powers f) ((tilde M).basicOpenRestrict f)
  exact hbo ▸ hcoh_f

/-- The associated sheaf `tilde M` on `Spec R` of a coherent `R`-module `M` is coherent. -/
instance instIsCoherentTilde {R : CommRingCat.{u}} (M : ModuleCat.{u} R) [Module.IsCoherent R M] :
    (tilde M).IsCoherent :=
  isCoherent_of_isCoherent_sections (tilde M) (isCoherent_sections_tilde_of_isAffineOpen M)

/-- **Tilde equivalence for coherent modules**: for `R : CommRingCat.{u}` and `M : ModuleCat.{u} R`,
the associated quasi-coherent sheaf `tilde M` on `Spec R` is coherent if and only if `M` is a
coherent `R`-module. -/
@[simp, grind =]
theorem tilde_isCoherent_iff {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    (tilde M).IsCoherent ↔ Module.IsCoherent R M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hΓ : Module.IsCoherent R (moduleSpecΓFunctor.obj (tilde M)) :=
    @isCoherent_moduleSpecΓ R (tilde M) h
  exact @Module.IsCoherent.of_equiv _ _ _ _ _ _ _ _ hΓ
    ((tilde.toTildeΓNatIso (R := R)).app M).symm.toLinearEquiv

/-- Unbundled form of `tilde_isCoherent_iff` for any commutative ring `R : Type u` and `R`-module
`M : Type u`. -/
theorem tilde_of_isCoherent_iff (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    (tilde (ModuleCat.of (CommRingCat.of R) M)).IsCoherent ↔ Module.IsCoherent R M :=
  tilde_isCoherent_iff (ModuleCat.of (CommRingCat.of R) M)

end AffineCharacterization

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme

/-- An affine spectrum `Spec R` (`R : CommRingCat.{u}`) is Oka-coherent if and only if `R` is a
coherent commutative ring. -/
@[grind =]
theorem spec_isOkaCoherent_iff (R : CommRingCat.{u}) :
    (Spec R).IsOkaCoherent ↔ TauCeti.IsCoherentRing R := by
  let eSelf : (tilde (ModuleCat.of R R) : (Spec R).Modules) ≅ 𝟙_ (Spec R).Modules :=
    tildeSelf (R := R)
  rw [isOkaCoherent_iff, ← Modules.isCoherent_iff_of_iso eSelf,
    Modules.tilde_isCoherent_iff, TauCeti.isCoherentRing_iff]

/-- Unbundled form of `spec_isOkaCoherent_iff` for a commutative ring `R : Type u`. -/
theorem spec_of_isOkaCoherent_iff (R : Type u) [CommRing R] :
    (Spec (CommRingCat.of R)).IsOkaCoherent ↔ TauCeti.IsCoherentRing R :=
  spec_isOkaCoherent_iff (CommRingCat.of R)

end AlgebraicGeometry.Scheme
