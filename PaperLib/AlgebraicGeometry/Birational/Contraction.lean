module

public import PaperLib.AlgebraicGeometry.Birational.Morphism
public import PaperLib.AlgebraicGeometry.Descent.Contraction
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import PaperLib.AlgebraicGeometry.Cover.Refinement
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Coproduct
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.FiniteExtension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Zariski's Birational Pushforward Theorem and Mori Contraction Regimes

This module establishes Zariski's birational pushforward theorem at full non-Noetherian normal
integral scheme generality via Grothendieck's valuative criterion of properness and Krull's
valuation-overring intersection identity, develops proper contraction morphisms (algebraic fiber
spaces) extending `AlgebraicGeometry.Scheme.Hom.IsContraction` and Mori's geometric contraction
regimes (divisorial, small, and fiber contractions), proves the Zariski contraction bridge and
Mori's three-way geometric trichotomy, and provides concrete projective-line fiber contraction and
chart open-immersion separation witnesses.

## Main declarations

* `AlgebraicGeometry.IsBirational.isIso_c_of_isProper`,
  `AlgebraicGeometry.IsBirational.isIso_app_of_isProper`,
  `AlgebraicGeometry.IsBirational.isIso_appTop_of_isProper`,
  `TauCeti.AlgebraicGeometry.IsModification.isIso_c`,
  `TauCeti.AlgebraicGeometry.IsModification.isIso_app`,
  `TauCeti.AlgebraicGeometry.IsModification.isIso_appTop`,
  `TauCeti.AlgebraicGeometry.IsModification.appRingEquiv`: Zariski's birational pushforward
  theorem $\mu^\sharp : \mathcal{O}_X \xrightarrow{\sim} \mu_* \mathcal{O}_Y$ and section ring
  isomorphisms for proper birational morphisms (modifications) onto normal integral schemes.
* `AlgebraicGeometry.IsContraction`,
  `AlgebraicGeometry.isContraction_iff_isProper_and_hom_isContraction`,
  `AlgebraicGeometry.IsContraction.toSurjective`, `AlgebraicGeometry.IsContraction.isIso_c`,
  `AlgebraicGeometry.isContraction_iff`, `AlgebraicGeometry.isContraction_iff_forall_isIso_app`,
  `AlgebraicGeometry.IsContraction.isIso_appTop`, `AlgebraicGeometry.IsContraction.of_isIso`,
  `AlgebraicGeometry.IsContraction.comp`: proper contraction morphisms extending
  `AlgebraicGeometry.Scheme.Hom.IsContraction` and their section and composition properties.
* `AlgebraicGeometry.Scheme.Hom.ContractsExceptionalDivisor`,
  `AlgebraicGeometry.Scheme.Hom.HasSmallExceptionalLocus`,
  `AlgebraicGeometry.Scheme.Hom.HasSmallExceptionalLocus.two_le_coheight`,
  `AlgebraicGeometry.IsDivisorialContraction`, `AlgebraicGeometry.IsSmallContraction`,
  `AlgebraicGeometry.IsFiberContraction`: exceptional-locus codimension predicates and Mori's
  divisorial, small, and fiber contraction classes.
* `AlgebraicGeometry.Surjective.of_isProper_of_isDominant`,
  `TauCeti.AlgebraicGeometry.IsModification.toIsContraction`,
  `AlgebraicGeometry.IsBirational.isContraction_of_isProper`,
  `AlgebraicGeometry.IsDivisorialContraction.not_isSmallContraction`,
  `AlgebraicGeometry.IsDivisorialContraction.not_isFiberContraction`,
  `AlgebraicGeometry.IsSmallContraction.not_isFiberContraction`,
  `AlgebraicGeometry.IsContraction.divisorial_or_small_or_fiber`: Zariski contraction bridge,
  pairwise mutual exclusivity, and Mori geometric trichotomy.
* `TauCeti.AlgebraicGeometry.projectiveLine.instIsContractionOver`,
  `TauCeti.AlgebraicGeometry.projectiveLine.instIsFiberContractionOverField`,
  `TauCeti.AlgebraicGeometry.projectiveLine.instIsBirationalPolynomialChartι`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isContraction_polynomialChartι`,
  `AlgebraicGeometry.exists_isFiberContraction`,
  `AlgebraicGeometry.exists_isBirational_not_isContraction`: projective-line fiber contraction and
  chart immersion witnesses over arbitrary fields and nontrivial schemes over $\mathbb{Q}$.
-/

@[expose] public section

universe u

open CategoryTheory MorphismProperty TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry
open scoped Polynomial

/-! ### 1. Zariski's Birational Pushforward Theorem -/

namespace AlgebraicGeometry

section ZariskiPushforward

private lemma isIntegrallyClosedIn_range_ofId {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R] :
    IsIntegrallyClosedIn (Algebra.ofId R K).range.toSubring K := by
  have : IsIntegrallyClosedIn R K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp ‹_›
  let e : R ≃+* (Algebra.ofId R K).range :=
    AlgEquiv.ofInjective (Algebra.ofId R K) (IsFractionRing.injective R K)
  refine Subring.isIntegrallyClosedIn_iff.mpr fun z ⟨p, hp, hpz⟩ ↦ ?_
  let q : Polynomial R := p.map e.symm.toRingHom
  have hq : q.Monic := hp.map e.symm.toRingHom
  have hqz : Polynomial.aeval z q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    convert hpz using 2
    ext ⟨_, r, rfl⟩
    change algebraMap R K (e.symm (e r)) = algebraMap R K r
    rw [e.symm_apply_apply]
  exact IsIntegrallyClosedIn.algebraMap_eq_of_integral ⟨q, hq, hqz⟩

private lemma isIso_app_of_isAffineOpen_of_isProper {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] [IsNormalScheme X] (μ : Y ⟶ X) [IsProper μ] [IsBirational μ] {U : X.Opens}
    (hU : IsAffineOpen U) : IsIso (μ.app U) := by
  by_cases hηX : genericPoint X ∈ U
  swap
  · have := TauCeti.AlgebraicGeometry.Scheme.subsingleton_of_genericPoint_notMem hηX
    have := TauCeti.AlgebraicGeometry.Scheme.subsingleton_preimage_of_genericPoint_notMem μ hηX
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have : Nonempty U := ⟨⟨genericPoint X, hηX⟩⟩
  have hηY : genericPoint Y ∈ μ ⁻¹ᵁ U := by
    change μ (genericPoint Y) ∈ U
    rwa [μ.genericPoint_eq_of_isDominant]
  have : Nonempty (μ ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hηY⟩⟩
  have hInj : Function.Injective (μ.app U) := by
    have h := μ.appLE_injective_of_isDominant U (μ ⁻¹ᵁ U) le_rfl
    rwa [μ.appLE_eq_app] at h
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hInj, fun b ↦ ?_⟩
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsIntegrallyClosed Γ(X, U) :=
    IsNormalScheme.isIntegrallyClosed_of_isAffineOpen hU
  let A : Subring X.functionField := (Algebra.ofId Γ(X, U) X.functionField).range.toSubring
  have : IsIntegrallyClosedIn A X.functionField := isIntegrallyClosedIn_range_ofId
  let z : X.functionField :=
    (IsBirational.functionFieldRingEquiv μ).symm (Y.germToFunctionField (μ ⁻¹ᵁ U) b)
  suffices hzA : z ∈ A by
    obtain ⟨a, ha⟩ := hzA
    refine ⟨a, Y.germToFunctionField_injective (μ ⁻¹ᵁ U) ?_⟩
    have hcomm := congr($(μ.germToFunctionField_functionFieldMap U) a)
    change μ.functionFieldMap (algebraMap Γ(X, U) X.functionField a) =
      Y.germToFunctionField (μ ⁻¹ᵁ U) (μ.app U a) at hcomm
    rw [← hcomm]
    change μ.functionFieldMap (algebraMap Γ(X, U) X.functionField a) = _
    have ha' : algebraMap Γ(X, U) X.functionField a = z := ha
    rw [ha']
    exact IsBirational.functionFieldMap_functionFieldRingEquiv_symm_apply μ _
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := A)]
  refine Subring.mem_iInf.mpr fun ⟨V, hAV⟩ ↦ ?_
  let vToK : CommRingCat.of V ⟶ X.functionField :=
    CommRingCat.ofHom (algebraMap V X.functionField)
  let i₁ : Spec X.functionField ⟶ Y :=
    Spec.map (inv μ.functionFieldMap) ≫ Y.fromSpecStalk (genericPoint Y)
  let rToU : Γ(X, U) ⟶ CommRingCat.of V :=
    CommRingCat.ofHom ((Algebra.ofId Γ(X, U) X.functionField).toRingHom.codRestrict V.toSubring
      fun r ↦ hAV ⟨r, rfl⟩)
  let i₂ : Spec (.of V) ⟶ X :=
    Spec.map rToU ≫ hU.fromSpec
  have hsq : CommSq i₁ (Spec.map vToK) μ i₂ := by
    refine ⟨?_⟩
    dsimp only [i₁, i₂]
    rw [Category.assoc, ← μ.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp, ← Spec.map_comp_assoc]
    have hhom : rToU ≫ vToK = X.germToFunctionField U := by
      ext r
      rfl
    rw [hhom]
    exact (hU.fromSpecStalk_eq_fromSpecStalk hηX).symm
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (UniversallyClosed.eq_valuativeCriterion.le _ _ μ inferInstance).1
    { R := V, K := X.functionField, i₁ := i₁, i₂ := i₂, commSq := hsq }
  dsimp only at hl₁ hl₂
  have hle : (⊤ : (Spec (.of V)).Opens) ≤ l ⁻¹ᵁ (μ ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hl₂]
    dsimp only [i₂]
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]
  let bV : V := (Scheme.ΓSpecIso (.of V)).hom (l.appLE (μ ⁻¹ᵁ U) ⊤ hle b)
  suffices hzbV : z = bV.val by
    rw [hzbV]
    exact bV.property
  let jVK : Spec X.functionField ⟶ Spec (.of V) := Spec.map vToK
  have hl₁_app : (jVK ≫ l).appLE (μ ⁻¹ᵁ U) ⊤ (le_top.trans (jVK.preimage_mono hle)) b =
      i₁.appLE (μ ⁻¹ᵁ U) ⊤ (by rw [← hl₁]; exact le_top.trans (jVK.preimage_mono hle)) b :=
    congr($(Scheme.Hom.congr_appLE _ hl₁ _ _ _ _) b)
  have hleft : (Scheme.ΓSpecIso X.functionField).hom
      ((jVK ≫ l).appLE (μ ⁻¹ᵁ U) ⊤ (le_top.trans (jVK.preimage_mono hle)) b) = bV.val := by
    have hcomp := Scheme.Hom.appLE_comp_appLE jVK l (μ ⁻¹ᵁ U) ⊤ ⊤ hle le_top
    rw [← hcomp]
    exact congr($(Scheme.ΓSpecIso_naturality vToK) (l.appLE (μ ⁻¹ᵁ U) ⊤ hle b))
  have hright : (Scheme.ΓSpecIso X.functionField).hom
      (i₁.appLE (μ ⁻¹ᵁ U) ⊤ (by rw [← hl₁]; exact le_top.trans (jVK.preimage_mono hle)) b) = z := by
    dsimp only [i₁]
    have hηtop : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ (μ ⁻¹ᵁ U) = ⊤ :=
      TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hηY
    have hcomp := Scheme.Hom.appLE_comp_appLE (Spec.map (inv μ.functionFieldMap))
      (Y.fromSpecStalk (genericPoint Y)) (μ ⁻¹ᵁ U) ⊤ ⊤ hηtop.ge le_top
    rw [← hcomp]
    have hnat := congr($(Scheme.ΓSpecIso_naturality (inv μ.functionFieldMap))
      ((Y.fromSpecStalk (genericPoint Y)).appLE (μ ⁻¹ᵁ U) ⊤ hηtop.ge b))
    have hstalk : (Scheme.ΓSpecIso Y.functionField).hom
        ((Y.fromSpecStalk (genericPoint Y)).appLE (μ ⁻¹ᵁ U) ⊤ hηtop.ge b) =
        Y.germToFunctionField (μ ⁻¹ᵁ U) b := by
      have hres : (homOfLE hηtop.ge : (⊤ : (Spec Y.functionField).Opens) ⟶ _) ≫
          homOfLE (le_top : (Y.fromSpecStalk (genericPoint Y)) ⁻¹ᵁ (μ ⁻¹ᵁ U) ≤ ⊤) = 𝟙 ⊤ :=
        Subsingleton.elim _ _
      have hid := (Spec Y.functionField).presheaf.map_id (op ⊤)
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hηY, Category.assoc, Category.assoc,
        ← Functor.map_comp, ← op_comp, hres, op_id, hid, Category.comp_id,
        CommRingCat.comp_apply, Iso.inv_hom_id_apply]
    refine hnat.trans ?_
    rw [CommRingCat.comp_apply, hstalk]
    rfl
  exact hright.symm.trans
    ((congrArg (Scheme.ΓSpecIso X.functionField).hom hl₁_app.symm).trans hleft)

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNormalScheme X]

/-- **Zariski's Birational Pushforward Theorem** (comorphism form): for any proper birational
morphism `μ : Y ⟶ X` from an integral scheme `Y` onto a normal integral scheme `X`, the canonical
structure-sheaf comorphism `μ.c : 𝒪_X ⟶ μ_* 𝒪_Y` is an isomorphism of presheaves (and sheaves) of
rings on `X`. Neither Noetherianity nor finite-type hypotheses on `X` are required. -/
theorem IsBirational.isIso_c_of_isProper (μ : Y ⟶ X) [IsProper μ] [IsBirational μ] :
    IsIso μ.c := by
  let S₂ : TopCat.Sheaf CommRingCat X :=
    (TopCat.Sheaf.pushforward CommRingCat μ.base).obj Y.sheaf
  let ψ : X.sheaf ⟶ S₂ := ObjectProperty.homMk μ.c
  have hB : TopologicalSpace.Opens.IsBasis (Set.range (Subtype.val : X.affineOpens → X.Opens)) := by
    rw [Subtype.range_coe]
    exact X.isBasis_affineOpens
  have : IsIso ψ := TopCat.Sheaf.isIso_iff_isIso_basis hB fun U ↦
    isIso_app_of_isAffineOpen_of_isProper μ U.property
  exact inferInstanceAs (IsIso ((TopCat.Sheaf.forget CommRingCat X).map ψ))

/-- **Zariski's Birational Pushforward Theorem** (open-section form): for any proper birational
morphism `μ : Y ⟶ X` from an integral scheme `Y` onto a normal integral scheme `X` and every open
`U ⊆ X`, `μ.app U : Γ(X, U) ⟶ Γ(Y, μ ⁻¹ᵁ U)` is an isomorphism. -/
theorem IsBirational.isIso_app_of_isProper (μ : Y ⟶ X) [IsProper μ] [IsBirational μ]
    (U : X.Opens) : IsIso (μ.app U) := by
  have := IsBirational.isIso_c_of_isProper μ
  exact NatIso.isIso_app_of_isIso μ.c (op U)

/-- For a proper birational morphism `μ : Y ⟶ X` from an integral scheme `Y` onto a normal
integral scheme `X`, the global-sections map `μ.appTop : Γ(X, ⊤) ⟶ Γ(Y, ⊤)` is an isomorphism. -/
theorem IsBirational.isIso_appTop_of_isProper (μ : Y ⟶ X) [IsProper μ] [IsBirational μ] :
    IsIso μ.appTop :=
  IsBirational.isIso_app_of_isProper μ ⊤

end ZariskiPushforward

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

section ZariskiModification

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNormalScheme X]

/-- Every modification `μ : Y ⟶ X` from an integral scheme `Y` onto a normal integral scheme `X`
induces an isomorphism `μ.c : 𝒪_X ⟶ μ_* 𝒪_Y` on structure sheaves. -/
instance isIso_c (μ : Y ⟶ X) [IsModification μ] : IsIso μ.c :=
  AlgebraicGeometry.IsBirational.isIso_c_of_isProper μ

/-- Every modification `μ : Y ⟶ X` from an integral scheme `Y` onto a normal integral scheme `X`
induces an isomorphism `μ.app U : Γ(X, U) ⟶ Γ(Y, μ ⁻¹ᵁ U)` over every open `U ⊆ X`. -/
instance isIso_app (μ : Y ⟶ X) [IsModification μ] (U : X.Opens) : IsIso (μ.app U) :=
  AlgebraicGeometry.IsBirational.isIso_app_of_isProper μ U

/-- Every modification `μ : Y ⟶ X` from an integral scheme `Y` onto a normal integral scheme `X`
induces an isomorphism `μ.appTop : Γ(X, ⊤) ⟶ Γ(Y, ⊤)` on global sections. -/
instance isIso_appTop (μ : Y ⟶ X) [IsModification μ] : IsIso μ.appTop :=
  AlgebraicGeometry.IsBirational.isIso_appTop_of_isProper μ

/-- The canonical ring isomorphism `Γ(X, U) ≃+* Γ(Y, μ ⁻¹ᵁ U)` induced by a modification
`μ : Y ⟶ X` from an integral scheme `Y` onto a normal integral scheme `X`. -/
noncomputable def appRingEquiv (μ : Y ⟶ X) [IsModification μ] (U : X.Opens) :
    Γ(X, U) ≃+* Γ(Y, μ ⁻¹ᵁ U) :=
  (asIso (μ.app U)).commRingCatIsoToRingEquiv

/-- The canonical ring isomorphism `appRingEquiv μ U` evaluates to the section map `μ.app U`. -/
@[simp, grind =]
theorem appRingEquiv_apply (μ : Y ⟶ X) [IsModification μ] (U : X.Opens) (s : Γ(X, U)) :
    appRingEquiv μ U s = μ.app U s :=
  rfl

/-- Left inverse identity for `appRingEquiv μ U`: applying `(appRingEquiv μ U).symm` to
`μ.app U s` recovers `s`. -/
@[simp, grind =]
theorem appRingEquiv_symm_apply_app (μ : Y ⟶ X) [IsModification μ] (U : X.Opens) (s : Γ(X, U)) :
    (appRingEquiv μ U).symm (μ.app U s) = s :=
  (appRingEquiv μ U).symm_apply_apply s

/-- Right inverse identity for `appRingEquiv μ U`: applying `μ.app U` to
`(appRingEquiv μ U).symm t` recovers `t`. -/
@[simp, grind =]
theorem app_appRingEquiv_symm_apply (μ : Y ⟶ X) [IsModification μ] (U : X.Opens)
    (t : Γ(Y, μ ⁻¹ᵁ U)) :
    μ.app U ((appRingEquiv μ U).symm t) = t :=
  (appRingEquiv μ U).apply_symm_apply t

end ZariskiModification

end TauCeti.AlgebraicGeometry.IsModification

/-! ### 2. Contraction Morphisms and Mori's Geometric Regimes -/

namespace AlgebraicGeometry

section ContractionDefs

variable {X Y Z : Scheme.{u}}

/-- A morphism of schemes `c : X ⟶ Z` is a *contraction morphism* (or *algebraic fiber space*) if
it is proper and a scheme contraction (`Scheme.Hom.IsContraction c`), i.e., proper, surjective, and
its canonical comorphism `c.c : 𝒪_Z ⟶ c_* 𝒪_X` is an isomorphism of presheaves (equivalently
sheaves) of rings on `Z`. -/
class IsContraction (c : X ⟶ Z) : Prop extends
    IsProper c, toHomIsContraction : Scheme.Hom.IsContraction c

/-- Characterization of `IsContraction c` as a proper morphism that is a scheme contraction
(`Scheme.Hom.IsContraction c`). -/
theorem isContraction_iff_isProper_and_hom_isContraction {c : X ⟶ Z} :
    IsContraction c ↔ IsProper c ∧ Scheme.Hom.IsContraction c :=
  ⟨fun h ↦ ⟨h.toIsProper, h.toHomIsContraction⟩,
    fun ⟨hp, hc⟩ ↦ { toIsProper := hp, toHomIsContraction := hc }⟩

/-- Every contraction morphism `c : X ⟶ Z` is surjective on underlying topological spaces. -/
theorem IsContraction.toSurjective {c : X ⟶ Z} (hc : IsContraction c) : Surjective c := by
  have := hc.toHomIsContraction
  infer_instance

/-- Every contraction morphism `c : X ⟶ Z` has an isomorphism structure-sheaf comorphism
`c.c : 𝒪_Z ⟶ c_* 𝒪_X`. -/
theorem IsContraction.isIso_c {c : X ⟶ Z} (hc : IsContraction c) : IsIso c.c := by
  have := hc.toHomIsContraction
  exact Scheme.Hom.IsContraction.isIso_c c

/-- Explicit conjunction characterization of `IsContraction c`. -/
theorem isContraction_iff {c : X ⟶ Z} :
    IsContraction c ↔ IsProper c ∧ Surjective c ∧ IsIso c.c := by
  refine ⟨fun h ↦ ⟨h.toIsProper, h.toSurjective, h.isIso_c⟩, fun ⟨hp, hs, hc⟩ ↦ ?_⟩
  exact { toIsProper := hp
          toHomIsContraction := Scheme.Hom.IsContraction.of_universallyClosed_of_isIso_c c }

/-- Characterization of `IsContraction c` via openwise section isomorphisms `IsIso (c.app U)`. -/
theorem isContraction_iff_forall_isIso_app {c : X ⟶ Z} :
    IsContraction c ↔ IsProper c ∧ Surjective c ∧ ∀ U : Z.Opens, IsIso (c.app U) := by
  rw [isContraction_iff, Scheme.Hom.forall_isIso_app_iff_isIso_c]

/-- A contraction morphism `c : X ⟶ Z` induces an isomorphism `c.appTop : Γ(Z, ⊤) ⟶ Γ(X, ⊤)` on
global sections. -/
theorem IsContraction.isIso_appTop (c : X ⟶ Z) [IsContraction c] : IsIso c.appTop :=
  inferInstance

namespace IsContraction

/-- Every isomorphism of schemes is a contraction morphism. -/
instance (priority := 100) of_isIso (c : X ⟶ Z) [IsIso c] : IsContraction c :=
  { toIsProper := inferInstance, toHomIsContraction := inferInstance }

/-- Contraction morphisms are closed under composition. -/
instance comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsContraction f] [IsContraction g] :
    IsContraction (f ≫ g) :=
  { toIsProper := inferInstance, toHomIsContraction := inferInstance }

/-- Contraction morphisms form a composition-stable `MorphismProperty`. -/
instance instIsStableUnderComposition :
    IsStableUnderComposition @IsContraction where
  comp_mem _ _ _ _ := inferInstance

/-- Contraction morphisms contain identities and are stable under composition. -/
instance instIsMultiplicative : IsMultiplicative @IsContraction where
  id_mem _ := inferInstance

end IsContraction

end ContractionDefs

namespace Scheme.Hom

section ExceptionalRegimes

variable {X Z : Scheme.{u}} (c : X ⟶ Z)

/-- A scheme morphism `c : X ⟶ Z` *contracts an exceptional divisor* if its exceptional locus
`c.exceptionalLocus` contains a point of specialization coheight `1` in `X`. -/
def ContractsExceptionalDivisor : Prop :=
  ∃ x ∈ c.exceptionalLocus, Order.coheight x = 1

/-- Definitional unfolding of `c.ContractsExceptionalDivisor` as the existence of a point of
specialization coheight `1` in `c.exceptionalLocus`. -/
theorem contractsExceptionalDivisor_def :
    c.ContractsExceptionalDivisor = (∃ x ∈ c.exceptionalLocus, Order.coheight x = 1) :=
  rfl

/-- Equivalence characterization of `c.ContractsExceptionalDivisor` as the existence of a point of
specialization coheight `1` in `c.exceptionalLocus`. -/
@[grind =]
theorem contractsExceptionalDivisor_iff :
    c.ContractsExceptionalDivisor ↔ ∃ x ∈ c.exceptionalLocus, Order.coheight x = 1 :=
  Iff.rfl

/-- A scheme morphism `c : X ⟶ Z` has *small exceptional locus* if `c.exceptionalLocus` is nonempty,
is a proper subset of `X`, and contains no point of specialization coheight `1` in `X`. -/
def HasSmallExceptionalLocus : Prop :=
  c.exceptionalLocus.Nonempty ∧ c.exceptionalLocus ≠ Set.univ ∧
    ∀ x ∈ c.exceptionalLocus, Order.coheight x ≠ 1

/-- Definitional unfolding of `c.HasSmallExceptionalLocus`: `c.exceptionalLocus` is nonempty,
proper in `X`, and contains no point of specialization coheight `1`. -/
theorem hasSmallExceptionalLocus_def :
    c.HasSmallExceptionalLocus =
      (c.exceptionalLocus.Nonempty ∧ c.exceptionalLocus ≠ Set.univ ∧
        ∀ x ∈ c.exceptionalLocus, Order.coheight x ≠ 1) :=
  rfl

/-- Equivalence characterization of `c.HasSmallExceptionalLocus`: `c.exceptionalLocus` is nonempty,
proper in `X`, and contains no point of specialization coheight `1`. -/
@[grind =]
theorem hasSmallExceptionalLocus_iff :
    c.HasSmallExceptionalLocus ↔
      c.exceptionalLocus.Nonempty ∧ c.exceptionalLocus ≠ Set.univ ∧
        ∀ x ∈ c.exceptionalLocus, Order.coheight x ≠ 1 :=
  Iff.rfl

/-- On an irreducible scheme `X`, if `c : X ⟶ Z` has small exceptional locus, then every point
`x ∈ c.exceptionalLocus` has specialization coheight at least `2` (`2 ≤ Order.coheight x`). -/
theorem HasSmallExceptionalLocus.two_le_coheight [IrreducibleSpace X] {c : X ⟶ Z}
    (h : c.HasSmallExceptionalLocus) {x : X} (hx : x ∈ c.exceptionalLocus) :
    2 ≤ Order.coheight x := by
  obtain ⟨_, hne, hno1⟩ := h
  have hxne : x ≠ genericPoint X := by
    rintro rfl
    have hcl : Set.univ ⊆ c.exceptionalLocus := by
      rw [← genericPoint_closure X]
      exact c.isClosed_exceptionalLocus.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hx)
    exact hne (Set.univ_subset_iff.mp hcl)
  have hnotmax : ¬ IsMax x :=
    fun hm ↦ hxne (TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax hm)
  have h1le : 1 ≤ Order.coheight x := Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr hnotmax)
  exact Order.add_one_le_of_lt (lt_of_le_of_ne h1le (hno1 x hx).symm)

end ExceptionalRegimes

end Scheme.Hom

section MoriClasses

variable {X Z : Scheme.{u}}

/-- A *divisorial contraction* is a birational contraction morphism `c : X ⟶ Z` that contracts an
exceptional divisor (`c.ContractsExceptionalDivisor`). -/
class IsDivisorialContraction (c : X ⟶ Z) : Prop extends IsContraction c, IsBirational c where
  /-- Existence of a specialization-coheight-`1` point in `c.exceptionalLocus`. -/
  contractsExceptionalDivisor : c.ContractsExceptionalDivisor

/-- Explicit conjunction characterization of `IsDivisorialContraction c`. -/
theorem isDivisorialContraction_iff (c : X ⟶ Z) :
    IsDivisorialContraction c ↔
      IsContraction c ∧ IsBirational c ∧ c.ContractsExceptionalDivisor :=
  ⟨fun h ↦ ⟨h.toIsContraction, h.toIsBirational, h.contractsExceptionalDivisor⟩,
    fun ⟨hc, hb, hd⟩ ↦
      { toIsContraction := hc, toIsBirational := hb, contractsExceptionalDivisor := hd }⟩

/-- A *small contraction* is a birational contraction morphism `c : X ⟶ Z` whose exceptional locus
is small (`c.HasSmallExceptionalLocus`). -/
class IsSmallContraction (c : X ⟶ Z) : Prop extends IsContraction c, IsBirational c where
  /-- Nonemptiness, properness, and absence of coheight-`1` points in `c.exceptionalLocus`. -/
  hasSmallExceptionalLocus : c.HasSmallExceptionalLocus

/-- Explicit conjunction characterization of `IsSmallContraction c`. -/
theorem isSmallContraction_iff (c : X ⟶ Z) :
    IsSmallContraction c ↔
      IsContraction c ∧ IsBirational c ∧ c.HasSmallExceptionalLocus :=
  ⟨fun h ↦ ⟨h.toIsContraction, h.toIsBirational, h.hasSmallExceptionalLocus⟩,
    fun ⟨hc, hb, hs⟩ ↦
      { toIsContraction := hc, toIsBirational := hb, hasSmallExceptionalLocus := hs }⟩

/-- A *fiber contraction* (or *fiber-type contraction*) is a contraction morphism `c : X ⟶ Z` that
is not birational and strictly lowers topological Krull dimension
(`topologicalKrullDim Z < topologicalKrullDim X`). -/
class IsFiberContraction (c : X ⟶ Z) : Prop extends IsContraction c where
  /-- Non-birationality of `c`. -/
  not_isBirational : ¬ IsBirational c
  /-- Strict drop in topological Krull dimension from `X` to `Z`. -/
  topologicalKrullDim_lt : topologicalKrullDim Z < topologicalKrullDim X

/-- Explicit conjunction characterization of `IsFiberContraction c`. -/
theorem isFiberContraction_iff (c : X ⟶ Z) :
    IsFiberContraction c ↔
      IsContraction c ∧ ¬ IsBirational c ∧ topologicalKrullDim Z < topologicalKrullDim X :=
  ⟨fun h ↦ ⟨h.toIsContraction, h.not_isBirational, h.topologicalKrullDim_lt⟩,
    fun ⟨hc, hnb, hlt⟩ ↦
      { toIsContraction := hc, not_isBirational := hnb, topologicalKrullDim_lt := hlt }⟩

end MoriClasses

/-! ### 3. Zariski Contraction Bridge and Mori Geometric Trichotomy -/

section Trichotomy

variable {X Z : Scheme.{u}}

/-- Every proper dominant morphism of schemes is surjective. -/
theorem Surjective.of_isProper_of_isDominant (f : X ⟶ Z) [IsProper f] [IsDominant f] :
    Surjective f :=
  inferInstance

/-- Every proper birational morphism from an integral scheme `X` onto a normal integral scheme `Z`
is a contraction morphism. -/
theorem IsBirational.isContraction_of_isProper [IsIntegral X] [IsIntegral Z] [IsNormalScheme Z]
    (c : X ⟶ Z) [IsProper c] [IsBirational c] : IsContraction c := by
  have : IsIso c.c := IsBirational.isIso_c_of_isProper c
  exact { toIsProper := inferInstance
          toHomIsContraction := Scheme.Hom.IsContraction.of_universallyClosed_of_isIso_c c }

end Trichotomy

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.IsModification

open _root_.AlgebraicGeometry

section ZariskiContractionBridge

variable {X Z : Scheme.{u}}

/-- **Zariski Contraction Bridge**: every modification `c : X ⟶ Z` from an integral scheme `X`
onto a normal integral scheme `Z` is a contraction morphism. -/
instance (priority := 100) toIsContraction
    [IsIntegral X] [IsIntegral Z] [IsNormalScheme Z] (c : X ⟶ Z) [IsModification c] :
    IsContraction c :=
  IsBirational.isContraction_of_isProper c

end ZariskiContractionBridge

end TauCeti.AlgebraicGeometry.IsModification

namespace AlgebraicGeometry

section Trichotomy

variable {X Z : Scheme.{u}}

/-- A divisorial contraction is never a small contraction. -/
theorem IsDivisorialContraction.not_isSmallContraction {c : X ⟶ Z}
    (hd : IsDivisorialContraction c) : ¬ IsSmallContraction c := by
  intro hs
  obtain ⟨x, hx, h1⟩ := hd.contractsExceptionalDivisor
  exact hs.hasSmallExceptionalLocus.2.2 x hx h1

/-- A divisorial contraction is never a fiber contraction. -/
theorem IsDivisorialContraction.not_isFiberContraction {c : X ⟶ Z}
    (hd : IsDivisorialContraction c) : ¬ IsFiberContraction c :=
  fun hf ↦ hf.not_isBirational hd.toIsBirational

/-- A small contraction is never a fiber contraction. -/
theorem IsSmallContraction.not_isFiberContraction {c : X ⟶ Z}
    (hs : IsSmallContraction c) : ¬ IsFiberContraction c :=
  fun hf ↦ hf.not_isBirational hs.toIsBirational

/-- **Mori Geometric Trichotomy**: every non-isomorphic contraction morphism `c : X ⟶ Z` out of an
irreducible scheme `X` that is either birational or satisfies
`topologicalKrullDim Z < topologicalKrullDim X` is either a divisorial contraction, a small
contraction, or a fiber contraction. -/
theorem IsContraction.divisorial_or_small_or_fiber [IrreducibleSpace X] (c : X ⟶ Z)
    [IsContraction c] (hniso : ¬ IsIso c)
    (hdim : IsBirational c ∨ topologicalKrullDim Z < topologicalKrullDim X) :
    IsDivisorialContraction c ∨ IsSmallContraction c ∨ IsFiberContraction c := by
  by_cases hbir : IsBirational c
  · by_cases hdiv : c.ContractsExceptionalDivisor
    · exact Or.inl { toIsBirational := hbir, contractsExceptionalDivisor := hdiv }
    · refine Or.inr (Or.inl { toIsBirational := hbir, hasSmallExceptionalLocus := ?_ })
      have hne : c.exceptionalLocus.Nonempty :=
        Set.ne_empty_iff_nonempty.mp fun hemp ↦
          hniso (c.exceptionalLocus_eq_empty_iff_isIso.mp hemp)
      exact ⟨hne, c.exceptionalLocus_ne_univ, fun x hx h1 ↦ hdiv ⟨x, hx, h1⟩⟩
  · exact Or.inr (Or.inr
      { not_isBirational := hbir
        topologicalKrullDim_lt := hdim.resolve_left hbir })

end Trichotomy

end AlgebraicGeometry

/-! ### 4. Projective Line Fiber Contraction and Chart Immersion Witnesses -/

namespace TauCeti.AlgebraicGeometry.projectiveLine

open _root_.AlgebraicGeometry

section ProjectiveLineContraction

/-- Over any commutative ring `R`, the projective-line structure morphism
`projectiveLine R ↘ Spec (.of R)` is surjective. -/
instance instSurjectiveOver (R : Type u) [CommRing R] :
    Surjective (projectiveLine R ↘ Spec (.of R)) :=
  inferInstance

/-- Over any commutative ring `R`, the projective-line structure morphism
`projectiveLine R ↘ Spec (.of R)` is a contraction morphism. -/
instance instIsContractionOver (R : Type u) [CommRing R] :
    IsContraction (projectiveLine R ↘ Spec (.of R)) :=
  { toIsProper := inferInstance, toHomIsContraction := inferInstance }

/-- Over any nontrivial commutative ring `R`, the projective-line structure morphism
`projectiveLine R ↘ Spec (.of R)` is not birational because its zero and infinity sections stay
disjoint over every nonempty open of `Spec R`. -/
theorem not_isBirational_over (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsBirational (projectiveLine R ↘ Spec (.of R)) := by
  intro hbir
  let p := (projectiveLine R ↘ Spec (.of R))
  obtain ⟨y, hy⟩ := (IsBirational.dense_maxIsoOpen p).nonempty
  let s₀ : Spec (.of R) ⟶ projectiveLine R :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ≫ polynomialChartι R 0
  have hs₀ : s₀ ≫ p = 𝟙 (Spec (.of R)) := by
    dsimp only [s₀, p]
    rw [Category.assoc, polynomialChartι_over, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    simp
  have hx₀ : s₀ y ∈ p ⁻¹ᵁ p.maxIsoOpen := by
    change (s₀ ≫ p) y ∈ p.maxIsoOpen
    rw [hs₀]
    exact hy
  have hx₁ : infinitySection R y ∈ p ⁻¹ᵁ p.maxIsoOpen := by
    change (infinitySection R ≫ p) y ∈ p.maxIsoOpen
    rw [infinitySection_over]
    exact hy
  have hinj := (p ∣_ p.maxIsoOpen).isOpenEmbedding.injective
  let q₀ : (p ⁻¹ᵁ p.maxIsoOpen).toScheme := ⟨s₀ y, hx₀⟩
  let q₁ : (p ⁻¹ᵁ p.maxIsoOpen).toScheme := ⟨infinitySection R y, hx₁⟩
  have heq : q₀ = q₁ := by
    apply hinj
    apply Subtype.ext
    rw [morphismRestrict_base_coe p p.maxIsoOpen q₀, morphismRestrict_base_coe p p.maxIsoOpen q₁]
    change (s₀ ≫ p) y = (infinitySection R ≫ p) y
    rw [hs₀, infinitySection_over]
  exact infinitySection_notMem_range_polynomialChartι R y
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) y, congrArg Subtype.val heq⟩

/-- Over any field `K`,
`topologicalKrullDim (Spec (.of K)) < topologicalKrullDim (projectiveLine K)` (`0 < 1`). -/
theorem topologicalKrullDim_spec_lt_projectiveLine (K : Type u) [Field K] :
    topologicalKrullDim (Spec (.of K)) < topologicalKrullDim (projectiveLine K) := by
  have h0 : topologicalKrullDim (Spec (.of K)) = 0 :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim K).trans (ringKrullDim_eq_zero_of_field K)
  have h1 : topologicalKrullDim (projectiveLine K) = 1 := by
    have hchart := (topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      (projectiveLine K ↘ Spec (.of K)) (polynomialChartι K 0).isOpenEmbedding).symm
    refine hchart.trans ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim K[X]).trans ?_)
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field K, zero_add]
  rw [h0, h1]
  decide

/-- Over any field `K`, the projective-line structure morphism `projectiveLine K ↘ Spec (.of K)`
is a fiber contraction (`IsFiberContraction`). -/
instance instIsFiberContractionOverField (K : Type u) [Field K] :
    IsFiberContraction (projectiveLine K ↘ Spec (.of K)) where
  not_isBirational := not_isBirational_over K
  topologicalKrullDim_lt := topologicalKrullDim_spec_lt_projectiveLine K

/-- Over any domain `R`, each standard polynomial chart open immersion
`polynomialChartι R i : Spec R[X] ⟶ projectiveLine R` is a birational morphism. -/
instance instIsBirationalPolynomialChartι (R : Type u) [CommRing R] [IsDomain R] (i : Fin 2) :
    IsBirational (polynomialChartι R i) := by
  have : IsDominant (polynomialChartι R i) :=
    ⟨(polynomialChartι R i).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  infer_instance

/-- Over any nontrivial commutative ring `R`, `polynomialChartι R 0` is not surjective onto
`projectiveLine R` because its image misses `infinitySection R`. -/
theorem not_surjective_polynomialChartι (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ Surjective (polynomialChartι R 0) := by
  intro hsurj
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  obtain ⟨q, hq⟩ := hsurj.surj (infinitySection R x)
  exact infinitySection_notMem_range_polynomialChartι R x ⟨q, hq⟩

/-- Over any integral domain `R`, `polynomialChartι R 0` is not a proper morphism. -/
theorem not_isProper_polynomialChartι (R : Type u) [CommRing R] [IsDomain R] :
    ¬ IsProper (polynomialChartι R 0) := by
  intro _
  have : IsDominant (polynomialChartι R 0) := inferInstance
  exact not_surjective_polynomialChartι R
    (AlgebraicGeometry.Surjective.of_isProper_of_isDominant (polynomialChartι R 0))

/-- Over any nontrivial commutative ring `R`, `polynomialChartι R 0` is not a contraction
morphism. -/
theorem not_isContraction_polynomialChartι (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsContraction (polynomialChartι R 0) :=
  fun hc ↦ not_surjective_polynomialChartι R hc.toSurjective

end ProjectiveLineContraction

end TauCeti.AlgebraicGeometry.projectiveLine

namespace AlgebraicGeometry

section RatWitnesses

private lemma nontrivial_projectiveLine_over (R : Type u) [CommRing R] [Nontrivial R] :
    Nontrivial (projectiveLine R) := by
  obtain ⟨x⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  let s₀ : Spec (.of R) ⟶ projectiveLine R :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) ≫
      projectiveLine.polynomialChartι R 0
  refine ⟨⟨s₀ x, projectiveLine.infinitySection R x, fun h ↦ ?_⟩⟩
  exact projectiveLine.infinitySection_notMem_range_polynomialChartι R x
    ⟨Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : R))) x, h⟩

/-- Over `ℚ`, there exist `Nontrivial` `ℚ`-schemes `X` and `Z` and a `ℚ`-morphism `c : X ⟶ Z` that
is a fiber contraction (`IsFiberContraction c`, hence `IsContraction c` and `¬ IsBirational c`),
realized by the trivial projective-line bundle `ℙ¹_{ℚ[X]} ⟶ Spec ℚ[X]`. -/
theorem exists_isFiberContraction :
    ∃ (X Z : Scheme.{0}) (sX : X ⟶ Spec (.of ℚ)) (sZ : Z ⟶ Spec (.of ℚ)) (c : X ⟶ Z),
      Nontrivial X ∧ Nontrivial Z ∧ c ≫ sZ = sX ∧ IsFiberContraction c := by
  let c : projectiveLine ℚ[X] ⟶ Spec (.of ℚ[X]) := (projectiveLine ℚ[X] ↘ Spec (.of ℚ[X]))
  let sZ : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ) := Spec.map (CommRingCat.ofHom Polynomial.C)
  have hdim1 : topologicalKrullDim (Spec (.of ℚ[X])) = 1 := by
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℚ[X]).trans ?_
    rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℚ, zero_add]
  have hdim2 : (2 : WithBot ℕ∞) ≤ topologicalKrullDim (projectiveLine ℚ[X]) := by
    have hle :=
      (projectiveLine.polynomialChartι ℚ[X] 0).isOpenEmbedding.isInducing.topologicalKrullDim_le
    refine le_trans ?_ hle
    have hspec : topologicalKrullDim (Spec (.of ℚ[X][X])) = 2 := by
      refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim ℚ[X][X]).trans ?_
      rw [Polynomial.ringKrullDim_of_isNoetherianRing,
        Polynomial.ringKrullDim_of_isNoetherianRing,
        ringKrullDim_eq_zero_of_field ℚ]
      rfl
    exact hspec.ge
  have : IsContraction c := projectiveLine.instIsContractionOver ℚ[X]
  have hfc : IsFiberContraction c :=
    { not_isBirational := projectiveLine.not_isBirational_over ℚ[X]
      topologicalKrullDim_lt := hdim1 ▸ lt_of_lt_of_le (by decide) hdim2 }
  exact ⟨projectiveLine ℚ[X], Spec (.of ℚ[X]), c ≫ sZ, sZ, c,
    nontrivial_projectiveLine_over ℚ[X], Scheme.nontrivial_spec_polynomial ℚ, rfl, hfc⟩

/-- Over `ℚ`, there exist `Nontrivial` `ℚ`-schemes `X` and `Z` and a `ℚ`-morphism `j : X ⟶ Z`
(namely `polynomialChartι ℚ 0 : Spec ℚ[X] ⟶ ℙ¹_ℚ`) that is birational (`IsBirational j`) yet
satisfies `¬ IsContraction j`, `¬ IsProper j`, and `¬ Surjective j`. -/
theorem exists_isBirational_not_isContraction :
    ∃ (X Z : Scheme.{0}) (sX : X ⟶ Spec (.of ℚ)) (sZ : Z ⟶ Spec (.of ℚ)) (j : X ⟶ Z),
      Nontrivial X ∧ Nontrivial Z ∧ j ≫ sZ = sX ∧
      IsBirational j ∧ ¬ IsContraction j ∧ ¬ IsProper j ∧ ¬ Surjective j :=
  ⟨Spec (.of ℚ[X]), projectiveLine ℚ,
    Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ[X])),
    projectiveLine ℚ ↘ Spec (.of ℚ),
    projectiveLine.polynomialChartι ℚ 0,
    Scheme.nontrivial_spec_polynomial ℚ, nontrivial_projectiveLine_over ℚ,
    projectiveLine.polynomialChartι_over ℚ 0,
    inferInstance,
    projectiveLine.not_isContraction_polynomialChartι ℚ,
    projectiveLine.not_isProper_polynomialChartι ℚ,
    projectiveLine.not_surjective_polynomialChartι ℚ⟩

end RatWitnesses

end AlgebraicGeometry
