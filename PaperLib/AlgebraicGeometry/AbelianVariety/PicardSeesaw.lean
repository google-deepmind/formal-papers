/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Divisor.Pullback.Cartier
public import PaperLib.AlgebraicGeometry.Geometrically.Reduced
public import PaperLib.AlgebraicGeometry.WeilDivisor.RegularPicard
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

import PaperLib.AlgebraicGeometry.WeilDivisor.RamifiedPullback
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.Geometrically.FunctionField
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

/-!
# Picard Injectivity under Field Extensions and Generic-Fiber Seesaw

This module establishes two (under standard Lean axioms) foundational results on Picard groups
(`LineBundleClass`) used
in the proof of the Theorem of the Cube and the Mordell–Weil theorem for abelian varieties:

1. **Picard injectivity under arbitrary field extensions**
   (`lineBundleClass_pullback_injective_of_fieldExtension`): if `X` is a quasi-compact,
   quasi-separated, integral `k`-scheme with `Γ(X, ⊤) ≅ k` (in particular, any proper
   geometrically integral `k`-scheme) and `L / k` is any field extension, then pullback
   `Pic(X) → Pic(X_L)` is injective.
2. **Cohomology-free Generic-Fiber Seesaw**
   (`lineBundleClass_eq_one_of_pullback_genericPoint_and_section`): if `X` is geometrically
   integral over a field `k`, `S` is a regular Noetherian integral `k`-scheme, `P = X ×_k S` is
   regular Noetherian integral, and `σ : S ⟶ P` is a section of `p₂ : P ⟶ S`, then any
   line-bundle class on `P` that is trivial on the generic fiber `P ×_S Spec K(S)` and pulls back
   to `1` along `σ` is trivial in `Pic(P)`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite Order TopologicalSpace AlgebraicGeometry
open TensorProduct TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

/-! ### Section 1: Picard injectivity under field extensions -/

section FieldExtensionInjectivity

/-- If an invertible sheaf `L` on `X` admits a global section `s` whose nonvanishing locus is `⊤`,
then `LineBundleClass.mk L = 1`. -/
theorem lineBundleClass_mk_eq_one_of_nonvanishingLocus_eq_top {X : Scheme.{u}}
    (L : InvertibleSheaf X) {s : Γ(L.obj, ⊤)} (hs : nonvanishingLocus L.obj s = ⊤) :
    LineBundleClass.mk L = 1 :=
  LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus s hs.ge

/-- On an integral scheme `X`, any nonzero global section of an invertible sheaf does not vanish at
the generic point of `X`. -/
theorem genericPoint_mem_nonvanishingLocus_of_ne_zero {X : Scheme.{u}} [IsIntegral X]
    (L : InvertibleSheaf X) {s : Γ(L.obj, ⊤)} (hs : s ≠ 0) :
    genericPoint X ∈ nonvanishingLocus L.obj s := by
  have hne : (nonvanishingLocus L.obj s : Set X).Nonempty :=
    Set.ne_empty_iff_nonempty.mp fun hempty ↦
      hs ((Scheme.Modules.nonvanishingLocus_eq_bot_iff s).mp (Opens.ext hempty))
  obtain ⟨x, hx⟩ := hne
  exact (genericPoint_specializes x).mem_open (nonvanishingLocus L.obj s).isOpen hx

/-- On an integral quasi-compact quasi-separated `k`-scheme `X` with `Γ(X, ⊤) ≅ k`, pullback of
Picard classes along any field extension `k → L` is injective. -/
theorem lineBundleClass_pullback_injective_of_fieldExtension
    {k L : Type u} [Field k] [Field L] [Algebra k L]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of L))]
    [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (hΓ : Function.Bijective (X ↘ Spec (.of k)).appTop)
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of L)) (X ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    Function.Injective (LineBundleClass.pullback g) := by
  have hhom : LineBundleClass.pullback g = LineBundleClass.pullbackHom g :=
    funext fun x ↦ (LineBundleClass.pullbackHom_apply g x).symm
  rw [hhom, injective_iff_map_eq_one]
  intro a ha
  have ha' : LineBundleClass.pullback g a = 1 := by
    rwa [← LineBundleClass.pullbackHom_apply]
  obtain ⟨M, rfl⟩ := LineBundleClass.mk_surjective a
  have hM_triv : Nonempty (((Scheme.Modules.pullback g).obj M.obj) ≅ 𝟙_ Y.Modules) := by
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj M) = 1 := by
      rw [← LineBundleClass.pullback_mk]
      exact ha'
    exact LineBundleClass.mk_eq_one_iff.mp h1
  have hMdual_triv : Nonempty (((Scheme.Modules.pullback g).obj M.dual.obj) ≅ 𝟙_ Y.Modules) := by
    have h1 : LineBundleClass.mk ((InvertibleSheaf.pullback g).obj M.dual) = 1 := by
      rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
        LineBundleClass.pullback_inv, ha', inv_one]
    exact LineBundleClass.mk_eq_one_iff.mp h1
  -- Show `Γ(X, ⊤)` is a field and `Γ(Y, ⊤)` is nontrivial via degree-0 flat base change on `𝒪_X`.
  have hΓX_field : IsField Γ(X, ⊤) := by
    let e : k ≃+* Γ(X, ⊤) :=
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.trans
        (RingEquiv.ofBijective (X ↘ Spec (.of k)).appTop.hom hΓ)
    exact e.symm.toMulEquiv.isField (Field.toIsField k)
  have hY_nontriv : ∃ y : Γ(Y, ⊤), y ≠ 0 := by
    have hbc := bijective_cohomologyBaseChange_zero H (𝟙_ X.Modules)
    have hX_ne : (cohomologyZeroEquiv (𝟙_ X.Modules)).symm (1 : Γ(X, ⊤)) ≠ 0 := by
      intro h0
      have h1 : (1 : Γ(X, ⊤)) = 0 :=
        (cohomologyZeroEquiv (𝟙_ X.Modules)).symm.injective (h0.trans (map_zero _).symm)
      exact one_ne_zero h1
    set x₀ : Cohomology (𝟙_ X.Modules) 0 :=
      (cohomologyZeroEquiv (𝟙_ X.Modules)).symm (1 : Γ(X, ⊤))
    have ht_ne : (1 : L) ⊗ₜ[k] x₀ ≠ 0 := by
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hX_ne
      let ψ : L ⊗[k] Cohomology (𝟙_ X.Modules) 0 →ₗ[k] L :=
        (TensorProduct.rid k L).toLinearMap.comp (LinearMap.lTensor L φ)
      intro h0
      have hψ := congrArg ψ h0
      simp only [ψ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_tmul, map_zero] at hψ
      have hne : φ x₀ • (1 : L) ≠ 0 := by
        rw [Algebra.smul_def, mul_one, ne_eq, map_eq_zero_iff (algebraMap k L)
          (algebraMap k L).injective]
        exact hφ
      exact hne hψ
    have hpb_ne : cohomologyBaseChange H (𝟙_ X.Modules) 0 ((1 : L) ⊗ₜ[k] x₀) ≠ 0 := by
      intro h0
      exact ht_ne (hbc.1 (h0.trans (map_zero _).symm))
    let eU := (cohomologyFunctor Y 0).mapIso (Scheme.Modules.pullbackObjUnitIso g)
    have hU_ne : eU.hom (cohomologyBaseChange H (𝟙_ X.Modules) 0 ((1 : L) ⊗ₜ[k] x₀)) ≠ 0 := by
      intro h0
      apply hpb_ne
      have h1 := congrArg eU.inv h0
      rw [map_zero] at h1
      exact (Iso.hom_inv_id_apply eU _).symm.trans h1
    refine ⟨cohomologyZeroEquiv (𝟙_ Y.Modules)
      (eU.hom (cohomologyBaseChange H (𝟙_ X.Modules) 0 ((1 : L) ⊗ₜ[k] x₀))), fun h0 ↦ hU_ne ?_⟩
    exact (cohomologyZeroEquiv (𝟙_ Y.Modules)).injective (h0.trans (map_zero _).symm)
  -- Helper: any invertible sheaf on `X` whose pullback to `Y` is trivial has a nonzero section.
  have exists_ne_zero : ∀ (N : InvertibleSheaf X),
      Nonempty (((Scheme.Modules.pullback g).obj N.obj) ≅ 𝟙_ Y.Modules) →
      ∃ s : Γ(N.obj, ⊤), s ≠ 0 := by
    intro N ⟨e⟩
    obtain ⟨y₀, hy₀⟩ := hY_nontriv
    have hY0_ne : (cohomologyZeroEquiv (𝟙_ Y.Modules)).symm y₀ ≠ 0 := by
      intro h0
      exact hy₀ ((cohomologyZeroEquiv (𝟙_ Y.Modules)).symm.injective (h0.trans (map_zero _).symm))
    let eH := (cohomologyFunctor Y 0).mapIso e.symm
    have hN_pb_ne : eH.hom ((cohomologyZeroEquiv (𝟙_ Y.Modules)).symm y₀) ≠ 0 := by
      intro h0
      apply hY0_ne
      have h1 := congrArg eH.inv h0
      rw [map_zero] at h1
      exact (Iso.hom_inv_id_apply eH _).symm.trans h1
    have hbc := bijective_cohomologyBaseChange_zero H N.obj
    obtain ⟨z, hz⟩ := hbc.2 (eH.hom ((cohomologyZeroEquiv (𝟙_ Y.Modules)).symm y₀))
    have hz_ne : z ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hz
      exact hN_pb_ne hz.symm
    have hH0_ne : ∃ w : Cohomology N.obj 0, w ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton (Cohomology N.obj 0) :=
        subsingleton_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      exact hz_ne (Subsingleton.elim z 0)
    obtain ⟨w, hw⟩ := hH0_ne
    refine ⟨cohomologyZeroEquiv N.obj w, fun h0 ↦ hw ?_⟩
    exact (cohomologyZeroEquiv N.obj).injective (h0.trans (map_zero _).symm)
  exact (InvertibleSheaf.mk_eq_one_iff_exists_ne_zero_of_isField hΓX_field
    (by rw [← LineBundleClass.inv_mk, mul_inv_cancel])).mpr
    ⟨exists_ne_zero M hM_triv, exists_ne_zero M.dual hMdual_triv⟩

end FieldExtensionInjectivity

/-! ### Section 2: Cohomology-free generic-fiber seesaw -/

section GenericFiberSeesaw

/-- Applying `e.inv` after `e.hom` on a scheme isomorphism returns the original point. -/
private lemma schemeIso_inv_hom_apply {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) :
    e.inv (e.hom x) = x :=
  congrArg (fun φ : X ⟶ X ↦ φ.base x) e.hom_inv_id

/-- Any ring isomorphism between local rings maps the maximal ideal onto the maximal ideal. -/
private lemma map_maximalIdeal_of_isIso {R₁ R₂ : CommRingCat.{u}}
    [IsLocalRing R₁] [IsLocalRing R₂] (f : R₁ ⟶ R₂) [IsIso f] :
    (IsLocalRing.maximalIdeal R₁).map f.hom = IsLocalRing.maximalIdeal R₂ := by
  let e : R₁ ≃+* R₂ := (asIso f).commRingCatIsoToRingEquiv
  have hf_eq : f.hom = e.toRingHom := rfl
  rw [hf_eq]
  ext y
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ hu
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx
    exact hx ((MulEquiv.isUnit_map e.toMulEquiv).mp hu)
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact hy (e.apply_symm_apply y ▸ hu.map e.toRingHom)

/-- Canceling a common monomorphism from the bottom-right arrows preserves a pullback square. -/
private lemma isPullback_cancel_mono {C : Type*} [Category C]
    {P X Y Z Z' : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} {m : Z ⟶ Z'} [Mono m]
    (H : IsPullback fst snd (f ≫ m) (g ≫ m)) : IsPullback fst snd f g := by
  have hw : fst ≫ f = snd ≫ g :=
    (cancel_mono m).mp (by simpa only [Category.assoc] using H.w)
  refine IsPullback.of_isLimit (c := PullbackCone.mk fst snd hw)
    (PullbackCone.isLimitAux' _ fun s ↦ ?_)
  have hs : s.fst ≫ f ≫ m = s.snd ≫ g ≫ m := by
    rw [← Category.assoc, s.condition, Category.assoc]
  refine ⟨H.lift s.fst s.snd hs, H.lift_fst _ _ _, H.lift_snd _ _ _, fun hm₁ hm₂ ↦ ?_⟩
  exact H.hom_ext (hm₁.trans (H.lift_fst _ _ _).symm) (hm₂.trans (H.lift_snd _ _ _).symm)

/-- Base change of `p : P ⟶ S` to the generic point of an integral base `S` induces isomorphisms on
all local stalks. -/
private lemma isIso_stalkMap_of_isPullback_fromSpecResidueField_genericPoint
    {S P Pη : Scheme.{u}} [IsIntegral S]
    {p : P ⟶ S} {gη : Pη ⟶ P} {qη : Pη ⟶ Spec (S.residueField (genericPoint S))}
    (Hη : IsPullback gη qη p (S.fromSpecResidueField (genericPoint S)))
    (z' : Pη) : IsIso (gη.stalkMap z') := by
  let η : S := genericPoint S
  let z : P := gη z'
  have hpz : p z = η := by
    have h1 := congrArg (fun φ : Pη ⟶ S ↦ φ z') Hη.w
    simp only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] at h1
    exact h1
  obtain ⟨_, ⟨U, hU, rfl⟩, hηU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ η) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have hz_pre : z ∈ p ⁻¹ᵁ U := show p z ∈ U from hpz.symm ▸ hηU
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWU⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open hz_pre (p ⁻¹ᵁ U).isOpen
  replace hW : IsAffineOpen W := hW
  have : Nonempty U := ⟨⟨η, hηU⟩⟩
  let B : CommRingCat.{u} := Γ(S, U)
  let C : CommRingCat.{u} := Γ(P, W)
  let K : CommRingCat.{u} := S.residueField η
  let φBC : B ⟶ C := p.appLE U W hWU
  let φBK : B ⟶ K := S.presheaf.germ U η hηU ≫ S.residue η
  let : Algebra B C := φBC.hom.toAlgebra
  let : Algebra B K := φBK.hom.toAlgebra
  have hres_iso : IsIso (S.residue η) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(S.residue η).hom.injective, IsLocalRing.residue_surjective⟩
  have : IsLocalization (nonZeroDivisors (B : Type u)) (K : Type u) := by
    have hfrac : IsFractionRing (B : Type u) S.functionField :=
      functionField_isFractionRing_of_isAffineOpen S U hU
    let eR : S.functionField ≃+* (K : Type u) :=
      (asIso (S.residue η)).commRingCatIsoToRingEquiv
    let eAlg : S.functionField ≃ₐ[B] (K : Type u) :=
      AlgEquiv.ofCommutes eR fun _ ↦ rfl
    exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (B : Type u)) eAlg
  have hfrom : S.fromSpecResidueField η = Spec.map φBK ≫ hU.fromSpec := by
    rw [Scheme.fromSpecResidueField, Spec.map_comp, Category.assoc,
      ← IsAffineOpen.fromSpecStalk, hU.fromSpecStalk_eq_fromSpecStalk hηU]
  have hWp : hW.fromSpec ≫ p = Spec.map φBC ≫ hU.fromSpec :=
    (hU.SpecMap_appLE_fromSpec p hW hWU).symm
  let Wη : Pη.Opens := gη ⁻¹ᵁ W
  have hpb_Wη_S : IsPullback (gη ∣_ W ≫ hW.isoSpec.hom) (Wη.ι ≫ qη)
      (Spec.map φBC ≫ hU.fromSpec) (Spec.map φBK ≫ hU.fromSpec) := by
    have h1 := (isPullback_morphismRestrict gη W).paste_vert Hη
    refine h1.of_iso (Iso.refl _) hW.isoSpec (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · rw [Iso.refl_hom, Category.comp_id, ← hWp, IsAffineOpen.fromSpec, Category.assoc,
        ← Category.assoc hW.isoSpec.hom, Iso.hom_inv_id, Category.id_comp]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      exact hfrom
  have hpb_Wη : IsPullback (gη ∣_ W ≫ hW.isoSpec.hom) (Wη.ι ≫ qη)
      (Spec.map φBC) (Spec.map φBK) :=
    isPullback_cancel_mono hpb_Wη_S
  let eWη : Wη.toScheme ≅ Spec (.of (C ⊗[B] K)) :=
    hpb_Wη.isoPullback ≪≫ pullbackSpecIso B C K
  have heWη_fst : eWη.inv ≫ Wη.ι ≫ gη =
      Spec.map (CommRingCat.ofHom (algebraMap (C : Type u) (C ⊗[B] K))) ≫ hW.fromSpec := by
    have hcomm : Wη.ι ≫ gη = (gη ∣_ W ≫ hW.isoSpec.hom) ≫ hW.fromSpec := by
      rw [Category.assoc, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc, morphismRestrict_ι]
    rw [hcomm, ← Category.assoc]
    congr 1
    dsimp only [eWη]
    rw [Iso.trans_inv, Category.assoc, hpb_Wη.isoPullback_inv_fst]
    exact pullbackSpecIso_inv_fst' B C K
  let M : Submonoid (C : Type u) :=
    Algebra.algebraMapSubmonoid (C : Type u) (nonZeroDivisors (B : Type u))
  have : IsLocalization M (C ⊗[B] K) :=
    IsLocalization.tensor (R := B) (S := C) (A := K) (nonZeroDivisors (B : Type u))
  let eLoc : Localization M ≃ₐ[C] (C ⊗[B] K) :=
    IsLocalization.algEquiv M (Localization M) (C ⊗[B] K)
  have halg : CommRingCat.ofHom (algebraMap (C : Type u) (C ⊗[B] K)) =
      CommRingCat.ofHom (algebraMap (C : Type u) (Localization M)) ≫
        eLoc.toRingEquiv.toCommRingCatIso.hom := by
    ext c
    exact (eLoc.commutes c).symm
  have hz'Wη : z' ∈ Wη := hzW
  let q' : Spec (.of (C ⊗[B] K)) := eWη.hom ⟨z', hz'Wη⟩
  have hιq' : (eWη.inv ≫ Wη.ι) q' = z' := by
    change Wη.ι (eWη.inv (eWη.hom ⟨z', hz'Wη⟩)) = z'
    rw [schemeIso_inv_hom_apply eWη ⟨z', hz'Wη⟩]
    rfl
  have hι_iso : IsIso ((eWη.inv ≫ Wη.ι).stalkMap q') := by
    have : IsOpenImmersion (eWη.inv ≫ Wη.ι) := inferInstance
    infer_instance
  have hloc_iso : IsIso ((Spec.map (CommRingCat.ofHom
      (algebraMap (C : Type u) (C ⊗[B] K)))).stalkMap q') := by
    rw [halg, Spec.map_comp, Scheme.Hom.stalkMap_comp]
    have h1 : IsIso ((Spec.map (CommRingCat.ofHom
        (algebraMap (C : Type u) (Localization M)))).stalkMap
          (Spec.map eLoc.toRingEquiv.toCommRingCatIso.hom q')) :=
      isIso_specMap_stalkMap_localization C M _
    exact IsIso.comp_isIso' h1 inferInstance
  have hRHS_iso : IsIso ((Spec.map (CommRingCat.ofHom
      (algebraMap (C : Type u) (C ⊗[B] K))) ≫ hW.fromSpec).stalkMap q') := by
    rw [Scheme.Hom.stalkMap_comp]
    have h1 : IsIso (hW.fromSpec.stalkMap
        ((Spec.map (CommRingCat.ofHom (algebraMap (C : Type u) (C ⊗[B] K)))) q')) :=
      IsOpenImmersion.instIsIsoCommRingCatStalkMap hW.fromSpec _
    exact IsIso.comp_isIso' h1 hloc_iso
  have hLHS_iso : IsIso (((eWη.inv ≫ Wη.ι) ≫ gη).stalkMap q') := by
    rw [Category.assoc, heWη_fst]
    exact hRHS_iso
  rw [Scheme.Hom.stalkMap_comp] at hLHS_iso
  have hg_iso : IsIso (gη.stalkMap ((eWη.inv ≫ Wη.ι) q')) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _
      (gη.stalkMap ((eWη.inv ≫ Wη.ι) q')) ((eWη.inv ≫ Wη.ι).stalkMap q') hι_iso hLHS_iso
  rwa [hιq'] at hg_iso

/-- For a geometrically integral scheme `X / k`, a `k`-algebra `A` embedding into `k(X)`, a
`k`-algebra `B`, and a prime ideal `𝔮` of `B`, the extended ideal `𝔮 · (A ⊗_k B)` is prime. -/
private lemma isPrime_map_includeRight_of_geometricallyIntegral
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [IsIntegral X] [GeometricallyIntegral (X ↘ Spec (.of k))]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (fA : A →ₐ[k] X.functionField) (hfA_inj : Function.Injective fA) (𝔮 : PrimeSpectrum B) :
    (𝔮.asIdeal.map
      (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom).IsPrime := by
  let incR : B →+* A ⊗[k] B :=
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  let I : Ideal (A ⊗[k] B) := 𝔮.asIdeal.map incR
  change I.IsPrime
  rw [← Ideal.Quotient.isDomain_iff_prime]
  let κ : Type u := 𝔮.asIdeal.ResidueField
  have : IsDomain (X.functionField ⊗[k] κ) :=
    isDomain_functionField_tensorProduct_of_geometricallyIntegral κ
  let fB : (B ⧸ 𝔮.asIdeal) →ₐ[k] κ := IsScalarTower.toAlgHom k (B ⧸ 𝔮.asIdeal) κ
  have hfB_inj : Function.Injective fB := IsFractionRing.injective (B ⧸ 𝔮.asIdeal) κ
  let fAB : A ⊗[k] (B ⧸ 𝔮.asIdeal) →ₐ[k] X.functionField ⊗[k] κ :=
    Algebra.TensorProduct.map fA fB
  have hfAB_inj : Function.Injective fAB := by
    have h1 : Function.Injective (LinearMap.lTensor X.functionField fB.toLinearMap) :=
      Module.Flat.lTensor_preserves_injective_linearMap fB.toLinearMap hfB_inj
    have h2 : Function.Injective (LinearMap.rTensor (B ⧸ 𝔮.asIdeal) fA.toLinearMap) :=
      Module.Flat.rTensor_preserves_injective_linearMap fA.toLinearMap hfA_inj
    have hcomp : (fAB : A ⊗[k] (B ⧸ 𝔮.asIdeal) → X.functionField ⊗[k] κ) =
        (LinearMap.lTensor X.functionField fB.toLinearMap) ∘
          (LinearMap.rTensor (B ⧸ 𝔮.asIdeal) fA.toLinearMap) := by
      have hlin : fAB.toLinearMap =
          (LinearMap.lTensor X.functionField fB.toLinearMap).comp
            (LinearMap.rTensor (B ⧸ 𝔮.asIdeal) fA.toLinearMap) := by
        ext a b
        rfl
      exact congrArg DFunLike.coe hlin
    rw [hcomp]
    exact h1.comp h2
  let qMap : A ⊗[k] B →ₐ[k] A ⊗[k] (B ⧸ 𝔮.asIdeal) :=
    Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k B (B ⧸ 𝔮.asIdeal))
  have hker : RingHom.ker qMap.toRingHom = I := by
    have hI_le : I ≤ RingHom.ker qMap.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      change qMap (1 ⊗ₜ[k] b) = 0
      simp only [qMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have hb0 : Ideal.Quotient.mk 𝔮.asIdeal b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
      change (1 : A) ⊗ₜ[k] Ideal.Quotient.mk 𝔮.asIdeal b = 0
      rw [hb0, TensorProduct.tmul_zero]
    let toQuotA : A →ₐ[k] (A ⊗[k] B) ⧸ I :=
      (Ideal.Quotient.mkₐ k I).comp (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
    let toQuotB : (B ⧸ 𝔮.asIdeal) →ₐ[k] (A ⊗[k] B) ⧸ I :=
      Ideal.Quotient.liftₐ 𝔮.asIdeal
        ((Ideal.Quotient.mkₐ k I).comp
          (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B))
        fun b hb ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem incR hb)
    let invMap : A ⊗[k] (B ⧸ 𝔮.asIdeal) →ₐ[k] (A ⊗[k] B) ⧸ I :=
      Algebra.TensorProduct.lift toQuotA toQuotB fun _ _ ↦ Commute.all _ _
    have hleft : ∀ x : A ⊗[k] B, invMap (qMap x) = Ideal.Quotient.mk I x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [qMap, invMap, toQuotA, toQuotB, Algebra.TensorProduct.map_tmul,
          AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply]
        change (Ideal.Quotient.mk I (a ⊗ₜ[k] 1)) * (Ideal.Quotient.mk I (1 ⊗ₜ[k] b)) =
          Ideal.Quotient.mk I (a ⊗ₜ[k] b)
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      | add x y hx hy => simp [hx, hy]
    refine le_antisymm (fun x hx ↦ ?_) hI_le
    rw [RingHom.mem_ker] at hx
    change qMap x = 0 at hx
    have h0 : Ideal.Quotient.mk I x = 0 := by
      rw [← hleft x, hx, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hq_inj : Function.Injective (Ideal.Quotient.lift I qMap.toRingHom
      (fun x hx ↦ RingHom.mem_ker.mp (hker.symm ▸ hx))) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    rw [← hker, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hxy
  exact Function.Injective.isDomain
    (fAB.toRingHom.comp (Ideal.Quotient.lift I qMap.toRingHom
      (fun x hx ↦ RingHom.mem_ker.mp (hker.symm ▸ hx))))
    (hfAB_inj.comp hq_inj)

/-- If a flat morphism between regular Noetherian integral schemes maps the maximal ideal of the
target codimension-one stalk onto the maximal ideal of the source codimension-one stalk, then its
ramification index at that point is `1`. -/
private lemma ramificationIdxAt_eq_one_of_map_maximalIdeal
    {P S : Scheme.{u}}
    [IsIntegral S] [IsRegular S]
    [IsIntegral P] [IsRegular P]
    (p₂ : P ⟶ S) [Flat p₂]
    (z : CodimensionOnePoint P) (hw : coheight (p₂ z.val) = 1)
    (hmax : (IsLocalRing.maximalIdeal (S.presheaf.stalk (p₂ z.val))).map (p₂.stalkMap z.val).hom =
      IsLocalRing.maximalIdeal (P.presheaf.stalk z.val)) :
    p₂.ramificationIdxAt z.val = 1 := by
  obtain ⟨_, _, _, _, _, hpow, _⟩ :=
    SchemeWeilDivisor.flat_stalkMap_dvr_and_maximalIdeal_pow p₂ z hw
  have hpow1 : IsLocalRing.maximalIdeal (P.presheaf.stalk z.val) ^ p₂.ramificationIdxAt z.val =
      IsLocalRing.maximalIdeal (P.presheaf.stalk z.val) := hpow.symm.trans hmax
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (P.presheaf.stalk z.val)
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow] at hpow1
  have hassoc : Associated (ϖ ^ p₂.ramificationIdxAt z.val) ϖ :=
    Ideal.span_singleton_eq_span_singleton.mp hpow1
  have hval := (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc
  rw [hϖ.addVal_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ] at hval
  exact Nat.cast_injective hval

/-- If a ring map `incR : B →+* C` maps the comap of a prime `𝔓` onto `𝔓`, and a morphism
`p₂ : P ⟶ S` conjugates locally near `z` via open immersions `jP : Spec C ⟶ P` and
`jS : Spec B ⟶ S` to `Spec.map incR`, then `p₂.stalkMap z` maps the maximal ideal of `𝒪_{S, p₂(z)}`
onto the maximal ideal of `𝒪_{P, z}`. -/
private lemma map_maximalIdeal_stalkMap_of_spec_conj
    {P S : Scheme.{u}} {p₂ : P ⟶ S}
    {B C : CommRingCat.{u}} (incR : B ⟶ C)
    (jP : Spec C ⟶ P) [IsOpenImmersion jP]
    (jS : Spec B ⟶ S) [IsOpenImmersion jS]
    (hsq : jP ≫ p₂ = Spec.map incR ≫ jS)
    (𝔓 : Spec C) (z : P) (hjP : jP 𝔓 = z)
    (hI_eq : (𝔓.asIdeal.comap incR.hom).map incR.hom = 𝔓.asIdeal) :
    (IsLocalRing.maximalIdeal (S.presheaf.stalk (p₂ z))).map (p₂.stalkMap z).hom =
      IsLocalRing.maximalIdeal (P.presheaf.stalk z) := by
  let 𝔮' : Spec B := Spec.map incR 𝔓
  have : 𝔮'.asIdeal.IsPrime := 𝔮'.isPrime
  have : 𝔓.asIdeal.IsPrime := 𝔓.isPrime
  have hcomp_loc :
      (Localization.localRingHom 𝔮'.asIdeal 𝔓.asIdeal incR.hom rfl).comp
        (algebraMap (B : Type u) (Localization.AtPrime 𝔮'.asIdeal)) =
      (algebraMap (C : Type u) (Localization.AtPrime 𝔓.asIdeal)).comp incR.hom := by
    ext x
    exact Localization.localRingHom_to_map 𝔮'.asIdeal 𝔓.asIdeal incR.hom rfl x
  have hloc_max : (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔮'.asIdeal)).map
      (Localization.localRingHom 𝔮'.asIdeal 𝔓.asIdeal incR.hom rfl) =
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔓.asIdeal) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp_loc, ← Ideal.map_map]
    change Ideal.map (algebraMap (C : Type u) (Localization.AtPrime 𝔓.asIdeal))
      ((𝔓.asIdeal.comap incR.hom).map incR.hom) = _
    rw [hI_eq, Localization.AtPrime.map_eq_maximalIdeal]
  have : IsLocalRing ((Spec B).presheaf.stalk 𝔮') :=
    (Spec.stalkIso B 𝔮').commRingCatIsoToRingEquiv.symm.isLocalRing
  have : IsLocalRing ((Spec C).presheaf.stalk 𝔓) :=
    (Spec.stalkIso C 𝔓).commRingCatIsoToRingEquiv.symm.isLocalRing
  have hspec_max : (IsLocalRing.maximalIdeal ((Spec B).presheaf.stalk 𝔮')).map
      ((Spec.map incR).stalkMap 𝔓).hom =
      IsLocalRing.maximalIdeal ((Spec C).presheaf.stalk 𝔓) := by
    have hl := Scheme.localRingHom_comp_stalkIso incR 𝔓
    change (Spec.stalkIso B 𝔮').hom ≫
        (CommRingCat.ofHom (Localization.localRingHom 𝔮'.asIdeal 𝔓.asIdeal incR.hom rfl)) ≫
        (Spec.stalkIso C 𝔓).inv = (Spec.map incR).stalkMap 𝔓 at hl
    rw [← hl, CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.map_map,
      map_maximalIdeal_of_isIso (Spec.stalkIso B 𝔮').hom, CommRingCat.hom_ofHom, hloc_max,
      map_maximalIdeal_of_isIso (Spec.stalkIso C 𝔓).inv]
  have hmax_jP : (IsLocalRing.maximalIdeal (S.presheaf.stalk (p₂ (jP 𝔓)))).map
      ((p₂.stalkMap (jP 𝔓)) ≫ (jP.stalkMap 𝔓)).hom =
      IsLocalRing.maximalIdeal ((Spec C).presheaf.stalk 𝔓) := by
    have hpt_eq : p₂ (jP 𝔓) = jS 𝔮' := by
      simpa only [Scheme.Hom.comp_apply, 𝔮'] using congrArg (fun φ : Spec C ⟶ S ↦ φ 𝔓) hsq
    let eC : S.presheaf.stalk (p₂ (jP 𝔓)) ≅ S.presheaf.stalk (jS 𝔮') :=
      S.presheaf.stalkCongr (Inseparable.of_eq hpt_eq)
    have hst : p₂.stalkMap (jP 𝔓) ≫ jP.stalkMap 𝔓 =
        eC.hom ≫ jS.stalkMap 𝔮' ≫ (Spec.map incR).stalkMap 𝔓 := by
      rw [← Scheme.Hom.stalkMap_comp jP p₂ 𝔓,
        Scheme.Hom.stalkMap_congr_hom (jP ≫ p₂) (Spec.map incR ≫ jS) hsq 𝔓,
        Scheme.Hom.stalkMap_comp]
      rfl
    rw [hst, CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.map_map]
    have : IsIso (jS.stalkMap 𝔮') := inferInstance
    rw [map_maximalIdeal_of_isIso eC.hom,
      map_maximalIdeal_of_isIso (jS.stalkMap 𝔮'), hspec_max]
  have : IsIso (jP.stalkMap 𝔓) := inferInstance
  have hstep : ((IsLocalRing.maximalIdeal (S.presheaf.stalk (p₂ (jP 𝔓)))).map
      (p₂.stalkMap (jP 𝔓)).hom).map (jP.stalkMap 𝔓).hom =
      (IsLocalRing.maximalIdeal (P.presheaf.stalk (jP 𝔓))).map (jP.stalkMap 𝔓).hom := by
    rw [Ideal.map_map, ← CommRingCat.hom_comp, hmax_jP, map_maximalIdeal_of_isIso (jP.stalkMap 𝔓)]
  have hinj : Function.Injective (Ideal.map (jP.stalkMap 𝔓).hom) := by
    intro I₁ I₂ h12
    let eJ := (asIso (jP.stalkMap 𝔓)).commRingCatIsoToRingEquiv
    have hcomp : eJ.symm.toRingHom.comp eJ.toRingHom = RingHom.id _ := by
      ext x
      exact eJ.symm_apply_apply x
    have h1 : I₁ = (I₁.map eJ.toRingHom).map eJ.symm.toRingHom := by
      rw [Ideal.map_map, hcomp, Ideal.map_id]
    have h2 : I₂ = (I₂.map eJ.toRingHom).map eJ.symm.toRingHom := by
      rw [Ideal.map_map, hcomp, Ideal.map_id]
    rw [h1, h2]
    exact congrArg (Ideal.map eJ.symm.toRingHom) h12
  have hres := hinj hstep
  rwa [hjP] at hres

/-- On a product `P = X ×_k S` with `X / k` geometrically integral and `S, P` regular Noetherian
integral, every codimension-one point `z ∈ P^{(1)}` lying over `w = p₂(z) ∈ S^{(1)}` is the unique
codimension-one point over `w` and has ramification index `1` along `p₂`. -/
private lemma unique_and_ramificationIdxAt_eq_one_of_coheight_one
    {k : Type u} [Field k]
    {X S P : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over S (Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    [IsIntegral S] [IsRegular S]
    [IsIntegral P] [IsRegular P]
    {p₁ : P ⟶ X} {p₂ : P ⟶ S}
    (HP : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    (z : CodimensionOnePoint P) (hw : coheight (p₂ z.val) = 1) :
    p₂.ramificationIdxAt z.val = 1 ∧
      ∀ z₂ : CodimensionOnePoint P, p₂ z₂.val = p₂ z.val → z₂ = z := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of k))
  have : Flat (X ↘ Spec (.of k)) := inferInstance
  have : Flat (S ↘ Spec (.of k)) := inferInstance
  have : Flat p₂ := MorphismProperty.of_isPullback HP inferInstance
  have : Flat p₁ := MorphismProperty.of_isPullback HP.flip inferInstance
  have : GeometricallyIntegral p₂ := MorphismProperty.of_isPullback HP inferInstance
  let w : S := p₂ z.val
  let Pw : Scheme.{u} := p₂.fiber w
  let ιw : Pw ⟶ P := p₂.fiberι w
  have : IsIntegral Pw := inferInstance
  have hfiber_gen : ∀ z' : CodimensionOnePoint P, p₂ z'.val = w →
      z'.val = ιw (genericPoint Pw) := by
    intro z' hz'
    have hmem : z'.val ∈ Set.range ιw := by
      rw [Scheme.Hom.range_fiberι]
      exact hz'
    obtain ⟨y', hy'⟩ := hmem
    have hspec : ιw (genericPoint Pw) ⤳ z'.val :=
      hy' ▸ (genericPoint_specializes y').map ιw.continuous
    by_contra hne
    have hlt_ord : z'.val < ιw (genericPoint Pw) :=
      ⟨hspec, fun hrev ↦ hne (Specializes.antisymm hspec hrev).eq.symm⟩
    have hfin : coheight (ιw (genericPoint Pw)) < ⊤ :=
      (Order.coheight_anti hlt_ord.le).trans_lt (by rw [z'.property]; exact ENat.one_lt_top)
    have hmax : IsMax (ιw (genericPoint Pw)) :=
      Order.coheight_eq_zero.mp <| Order.lt_one_iff.mp <| by
        have h := Order.coheight_strictAnti hlt_ord hfin
        rwa [z'.property] at h
    have hgenP : ιw (genericPoint Pw) = genericPoint P := Scheme.eq_genericPoint_of_isMax hmax
    have hpw : p₂ (ιw (genericPoint Pw)) = w := by
      have hmem' : ιw (genericPoint Pw) ∈ Set.range ιw := Set.mem_range_self _
      rw [Scheme.Hom.range_fiberι] at hmem'
      exact hmem'
    rw [hgenP, p₂.genericPoint_eq_of_isDominant] at hpw
    have hw' : coheight w = 1 := hw
    rw [← hpw, coheight_eq_zero.mpr Scheme.isMax_genericPoint] at hw'
    exact zero_ne_one hw'
  have hunique : ∀ z₂ : CodimensionOnePoint P, p₂ z₂.val = w → z₂ = z := by
    intro z₂ hz₂
    ext
    exact (hfiber_gen z₂ hz₂).trans (hfiber_gen z rfl).symm
  refine ⟨?_, hunique⟩
  have hp₁z : p₁ z.val = genericPoint X := by
    have : Flat (ιw ≫ p₁) := by
      have hpb : IsPullback (ιw ≫ p₁) (p₂.fiberToSpecResidueField w) (X ↘ Spec (.of k))
          (S.fromSpecResidueField w ≫ S ↘ Spec (.of k)) :=
        (IsPullback.of_hasPullback p₂ (S.fromSpecResidueField w)).paste_horiz HP
      exact MorphismProperty.of_isPullback hpb.flip inferInstance
    rw [hfiber_gen z rfl]
    exact (ιw ≫ p₁).genericPoint_eq_of_isDominant
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hwU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  let U : S.Opens := U0
  have hU : IsAffineOpen U := hU0
  obtain ⟨_, ⟨V0, hV0, rfl⟩, hgenV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint X)) isOpen_univ
  let V : X.Opens := V0
  have hV : IsAffineOpen V := hV0
  have : Nonempty V := ⟨⟨genericPoint X, hgenV⟩⟩
  have : Nonempty U := ⟨⟨w, hwU⟩⟩
  let A : CommRingCat.{u} := Γ(X, V)
  let B : CommRingCat.{u} := Γ(S, U)
  let φkA : CommRingCat.of k ⟶ A :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ V le_top
  let φkB : CommRingCat.of k ⟶ B :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ (S ↘ Spec (.of k)).appLE ⊤ U le_top
  let : Algebra k A := φkA.hom.toAlgebra
  let : Algebra k B := φkB.hom.toAlgebra
  have hVA : hV.fromSpec ≫ (X ↘ Spec (.of k)) = Spec.map φkA := by
    have h := (isAffineOpen_top (Spec (.of k))).SpecMap_appLE_fromSpec (X ↘ Spec (.of k)) hV le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h.symm
  have hUB : hU.fromSpec ≫ (S ↘ Spec (.of k)) = Spec.map φkB := by
    have h := (isAffineOpen_top (Spec (.of k))).SpecMap_appLE_fromSpec (S ↘ Spec (.of k)) hU le_top
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp] at h
    exact h.symm
  let W : P.Opens := p₁ ⁻¹ᵁ V ⊓ p₂ ⁻¹ᵁ U
  have hzW : z.val ∈ W := ⟨show p₁ z.val ∈ V from hp₁z.symm ▸ hgenV, hwU⟩
  have hWV : W ≤ p₁ ⁻¹ᵁ V := inf_le_left
  have hWU : W ≤ p₂ ⁻¹ᵁ U := inf_le_right
  have hpb_W : IsPullback (p₁.resLE V W hWV ≫ hV.isoSpec.hom)
      (p₂.resLE U W hWU ≫ hU.isoSpec.hom) (Spec.map φkA) (Spec.map φkB) := by
    have h1' : p₁.resLE V W hWV ≫ hV.isoSpec.hom ≫ hV.fromSpec = W.ι ≫ p₁ := by
      rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
    have h2' : p₂.resLE U W hWU ≫ hU.isoSpec.hom ≫ hU.fromSpec = W.ι ≫ p₂ := by
      rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]
    have hw_comm : (p₁.resLE V W hWV ≫ hV.isoSpec.hom) ≫ Spec.map φkA =
        (p₂.resLE U W hWU ≫ hU.isoSpec.hom) ≫ Spec.map φkB := by
      calc (p₁.resLE V W hWV ≫ hV.isoSpec.hom) ≫ Spec.map φkA
          = (p₁.resLE V W hWV ≫ hV.isoSpec.hom ≫ hV.fromSpec) ≫ (X ↘ Spec (.of k)) := by
            simp only [← hVA, Category.assoc]
        _ = W.ι ≫ p₁ ≫ (X ↘ Spec (.of k)) := by rw [h1', Category.assoc]
        _ = W.ι ≫ p₂ ≫ (S ↘ Spec (.of k)) := by rw [HP.w]
        _ = (p₂.resLE U W hWU ≫ hU.isoSpec.hom ≫ hU.fromSpec) ≫ (S ↘ Spec (.of k)) := by
            rw [← Category.assoc, h2']
        _ = (p₂.resLE U W hWU ≫ hU.isoSpec.hom) ≫ Spec.map φkB := by
            simp only [← hUB, Category.assoc]
    refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw_comm)
      (PullbackCone.isLimitAux' _ fun s ↦ ?_)
    have hsP : (s.fst ≫ hV.fromSpec) ≫ (X ↘ Spec (.of k)) =
        (s.snd ≫ hU.fromSpec) ≫ (S ↘ Spec (.of k)) := by
      rw [Category.assoc, hVA, Category.assoc, hUB, s.condition]
    let fP : s.pt ⟶ P := HP.lift (s.fst ≫ hV.fromSpec) (s.snd ≫ hU.fromSpec) hsP
    have hfP_range : Set.range fP ⊆ (W : Set P) := by
      rintro _ ⟨t, rfl⟩
      refine ⟨?_, ?_⟩
      · change p₁ (fP t) ∈ V
        have h := congrArg (fun g : s.pt ⟶ X ↦ g t) (HP.lift_fst _ _ hsP)
        simp only [Scheme.Hom.comp_apply] at h
        rw [h]
        change hV.fromSpec (s.fst t) ∈ (V : Set X)
        rw [← hV.range_fromSpec]
        exact Set.mem_range_self _
      · change p₂ (fP t) ∈ U
        have h := congrArg (fun g : s.pt ⟶ S ↦ g t) (HP.lift_snd _ _ hsP)
        simp only [Scheme.Hom.comp_apply] at h
        rw [h]
        change hU.fromSpec (s.snd t) ∈ (U : Set S)
        rw [← hU.range_fromSpec]
        exact Set.mem_range_self _
    let fW : s.pt ⟶ W.toScheme := IsOpenImmersion.lift W.ι fP (by rwa [Scheme.Opens.range_ι])
    have hfW_ι : fW ≫ W.ι = fP := IsOpenImmersion.lift_fac W.ι fP _
    have hfW_fst : fW ≫ p₁.resLE V W hWV ≫ hV.isoSpec.hom = s.fst := by
      rw [← cancel_mono hV.fromSpec, Category.assoc, Category.assoc, h1', ← Category.assoc, hfW_ι]
      exact HP.lift_fst _ _ hsP
    have hfW_snd : fW ≫ p₂.resLE U W hWU ≫ hU.isoSpec.hom = s.snd := by
      rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc, h2', ← Category.assoc, hfW_ι]
      exact HP.lift_snd _ _ hsP
    refine ⟨fW, hfW_fst, hfW_snd, fun hm₁ hm₂ ↦ ?_⟩
    rw [← cancel_mono W.ι, hfW_ι]
    refine HP.hom_ext ?_ ?_
    · rw [HP.lift_fst, ← hm₁]
      simp only [PullbackCone.mk_fst, Category.assoc, h1']
    · rw [HP.lift_snd, ← hm₂]
      simp only [PullbackCone.mk_snd, Category.assoc, h2']
  let eW : W.toScheme ≅ Spec (.of (A ⊗[k] B)) :=
    hpb_W.isoPullback ≪≫ pullbackSpecIso (CommRingCat.of k) A B
  have heW_snd : eW.inv ≫ p₂.resLE U W hWU ≫ hU.isoSpec.hom =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom) := by
    dsimp only [eW]
    rw [Iso.trans_inv, Category.assoc, hpb_W.isoPullback_inv_snd]
    exact pullbackSpecIso_inv_snd (CommRingCat.of k) A B
  let 𝔮 : PrimeSpectrum (B : Type u) := hU.primeIdealOf ⟨w, hwU⟩
  let 𝔓 : PrimeSpectrum (A ⊗[k] B) := eW.hom ⟨z.val, hzW⟩
  let incR : (B : Type u) →+* (A ⊗[k] B) :=
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := B)).toRingHom
  have hcomap : 𝔓.asIdeal.comap incR = 𝔮.asIdeal := by
    have h1 := congrArg (fun g : Spec (.of (A ⊗[k] B)) ⟶ Spec B ↦ g 𝔓) heW_snd
    change hU.isoSpec.hom (p₂.resLE U W hWU (eW.inv (eW.hom ⟨z.val, hzW⟩))) =
      Spec.map (CommRingCat.ofHom incR) 𝔓 at h1
    rw [schemeIso_inv_hom_apply eW ⟨z.val, hzW⟩] at h1
    have hpt : p₂.resLE U W hWU ⟨z.val, hzW⟩ = ⟨w, hwU⟩ := by
      apply Subtype.ext
      exact congrArg (fun φ : W.toScheme ⟶ S ↦ φ ⟨z.val, hzW⟩) (Scheme.Hom.resLE_comp_ι p₂ hWU)
    rw [hpt] at h1
    have h2 : (Spec.map (CommRingCat.ofHom incR) 𝔓).asIdeal = 𝔮.asIdeal := by
      rw [← h1]
      rfl
    exact h2
  let I : Ideal (A ⊗[k] B) := 𝔮.asIdeal.map incR
  let fA : (A : Type u) →ₐ[k] X.functionField :=
    { toRingHom := (X.germToFunctionField V).hom
      commutes' := fun c ↦ (congrArg (fun φ : k →+* X.functionField ↦ φ c)
        (Scheme.baseRingToFunctionField_eq_comp_appLE k X V)).symm }
  have hI_prime : I.IsPrime :=
    isPrime_map_includeRight_of_geometricallyIntegral fA
      (Scheme.germToFunctionField_injective X V) 𝔮
  have : IsDomain (A ⊗[k] B) := by
    have : Nonempty W.toScheme := ⟨⟨z.val, hzW⟩⟩
    have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
    have : Nonempty (Spec (.of (A ⊗[k] B))) := ⟨𝔓⟩
    have : IsIntegral (Spec (.of (A ⊗[k] B))) := isIntegral_of_isOpenImmersion eW.inv
    exact (affine_isIntegral_iff (.of (A ⊗[k] B))).mp inferInstance
  have hI_le : I ≤ 𝔓.asIdeal := Ideal.map_le_iff_le_comap.mpr hcomap.ge
  have hI_ne_bot : I ≠ ⊥ := by
    have hq_ne_bot : 𝔮.asIdeal ≠ ⊥ := by
      intro hbot
      have h0 : coheight w = 0 := by
        let : Algebra (B : Type u) (S.presheaf.stalk w) :=
          (S.presheaf.germ U w hwU).hom.toAlgebra
        have := hU.isLocalization_stalk ⟨w, hwU⟩
        have hdim : ringKrullDim (S.presheaf.stalk w) = 0 := by
          have heq := IsLocalization.AtPrime.ringKrullDim_eq_height 𝔮.asIdeal (S.presheaf.stalk w)
          rw [heq, hbot, Ideal.height_bot]
          rfl
        rw [ringKrullDim_stalk_eq_coheight] at hdim
        exact WithBot.coe_eq_zero.mp hdim
      have hw' : coheight w = 1 := hw
      rw [h0] at hw'
      exact zero_ne_one hw'
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq_ne_bot
    have hinc_inj : Function.Injective incR := by
      have hA_inj : Function.Injective (algebraMap k (A : Type u)) := (algebraMap k A).injective
      have h1 := Module.Flat.rTensor_preserves_injective_linearMap
        (M := (B : Type u)) (Algebra.linearMap k A) hA_inj
      have h2 : (incR : B → A ⊗[k] B) =
          (LinearMap.rTensor (B : Type u) (Algebra.linearMap k A)) ∘
            (TensorProduct.lid k (B : Type u)).symm := by
        ext x
        simp [incR]
      rw [h2]
      exact h1.comp (TensorProduct.lid k (B : Type u)).symm.injective
    intro hIbot
    have hmem : incR b ∈ I := Ideal.mem_map_of_mem incR hb
    rw [hIbot, Ideal.mem_bot] at hmem
    exact hb0 (hinc_inj (hmem.trans (map_zero incR).symm))
  let jP : Spec (.of (A ⊗[k] B)) ⟶ P := eW.inv ≫ W.ι
  have hjP_val : jP 𝔓 = z.val := by
    change W.ι (eW.inv (eW.hom ⟨z.val, hzW⟩)) = z.val
    rw [schemeIso_inv_hom_apply eW ⟨z.val, hzW⟩]
    rfl
  have hP_height : 𝔓.asIdeal.height = 1 := by
    have h1 : (𝔓.asIdeal.height : WithBot ℕ∞) = ringKrullDim (P.presheaf.stalk z.val) := by
      have : IsIso (jP.stalkMap 𝔓) := inferInstance
      have hW_iso : P.presheaf.stalk z.val ≅ (Spec (.of (A ⊗[k] B))).presheaf.stalk 𝔓 :=
        (P.presheaf.stalkCongr (Inseparable.of_eq hjP_val.symm)) ≪≫ asIso (jP.stalkMap 𝔓)
      rw [ringKrullDim_eq_of_ringEquiv hW_iso.commRingCatIsoToRingEquiv,
        ringKrullDim_stalk_eq_coheight, idealHeight_eq_coheight]
    rw [ringKrullDim_stalk_eq_coheight, z.property] at h1
    exact WithBot.coe_eq_one.mp h1
  have hI_eq_P : I = 𝔓.asIdeal := by
    by_contra hne
    let p₀ : PrimeSpectrum (A ⊗[k] B) := ⟨⊥, Ideal.isPrime_bot⟩
    let pI : PrimeSpectrum (A ⊗[k] B) := ⟨I, hI_prime⟩
    have hlt1 : p₀ < pI := lt_of_le_of_ne (show (⊥ : Ideal (A ⊗[k] B)) ≤ I from bot_le)
      (fun h ↦ hI_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm)
    have hlt2 : pI < 𝔓 := lt_of_le_of_ne hI_le
      (fun h ↦ hne (congrArg PrimeSpectrum.asIdeal h))
    have h0_eq : Order.height p₀ = 0 :=
      (PrimeSpectrum.height_eq_orderHeight p₀).symm.trans Ideal.height_bot
    have h1 : (0 : ℕ∞) < Order.height pI := by
      rw [← h0_eq]
      exact Order.height_strictMono hlt1 (by rw [h0_eq]; exact WithTop.coe_lt_top 0)
    have hP_eq : Order.height 𝔓 = 1 :=
      (PrimeSpectrum.height_eq_orderHeight 𝔓).symm.trans hP_height
    have hI_lt_top : Order.height pI < ⊤ :=
      lt_of_le_of_lt (Order.height_mono hlt2.le) (by rw [hP_eq]; exact ENat.one_lt_top)
    have h2 : Order.height pI < 1 := by
      rw [← hP_eq]
      exact Order.height_strictMono hlt2 hI_lt_top
    exact not_lt_of_ge (Order.one_le_iff_pos.mpr h1) h2
  have hsq : jP ≫ p₂ = Spec.map (CommRingCat.ofHom incR) ≫ hU.fromSpec := by
    calc jP ≫ p₂ = eW.inv ≫ W.ι ≫ p₂ := by rw [Category.assoc]
      _ = eW.inv ≫ p₂.resLE U W hWU ≫ U.ι := by rw [Scheme.Hom.resLE_comp_ι p₂ hWU]
      _ = eW.inv ≫ p₂.resLE U W hWU ≫ hU.isoSpec.hom ≫ hU.fromSpec := by
          rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
      _ = (eW.inv ≫ p₂.resLE U W hWU ≫ hU.isoSpec.hom) ≫ hU.fromSpec := by
          simp only [Category.assoc]
      _ = Spec.map (CommRingCat.ofHom incR) ≫ hU.fromSpec := by rw [heW_snd]
  have hmax_eq := map_maximalIdeal_stalkMap_of_spec_conj
    (p₂ := p₂) (CommRingCat.ofHom incR) jP hU.fromSpec hsq 𝔓 z.val hjP_val (by
      change (𝔓.asIdeal.comap incR).map incR = 𝔓.asIdeal
      rw [hcomap]
      exact hI_eq_P)
  exact ramificationIdxAt_eq_one_of_map_maximalIdeal p₂ z hw hmax_eq

/-- **Cohomology-free Generic-Fiber Seesaw**: if `X / k` is geometrically integral, `S` and
`P = X ×_k S` are regular Noetherian integral schemes, `Pη` is the generic fiber of `p₂ : P ⟶ S`,
and `σ : S ⟶ P` is a section of `p₂`, then any line-bundle class on `P` that is trivial on `Pη`
and pulls back to `1` along `σ` is trivial in `Pic(P)`. -/
theorem lineBundleClass_eq_one_of_pullback_genericPoint_and_section
    {k : Type u} [Field k]
    {X S P Pη : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over S (Spec (.of k))]
    [GeometricallyIntegral (X ↘ Spec (.of k))]
    [IsIntegral S] [AlgebraicGeometry.IsNoetherian S] [IsRegular S]
    [IsIntegral P] [AlgebraicGeometry.IsNoetherian P] [IsRegular P]
    {p₁ : P ⟶ X} {p₂ : P ⟶ S}
    (HP : IsPullback p₁ p₂ (X ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    {gη : Pη ⟶ P} {qη : Pη ⟶ Spec (S.residueField (genericPoint S))}
    (Hη : IsPullback gη qη p₂ (S.fromSpecResidueField (genericPoint S)))
    {σ : S ⟶ P} (hσ : σ ≫ p₂ = 𝟙 S)
    {L : LineBundleClass P}
    (hLη : LineBundleClass.pullback gη L = 1)
    (hLσ : LineBundleClass.pullback σ L = 1) :
    L = 1 := by
  have : Flat (X ↘ Spec (.of k)) := inferInstance
  have : Flat p₂ := MorphismProperty.of_isPullback HP inferInstance
  have : GeometricallyIntegral p₂ := MorphismProperty.of_isPullback HP inferInstance
  have : IsIntegral (Limits.pullback p₂ (S.fromSpecResidueField (genericPoint S))) :=
    inferInstanceAs (IsIntegral (p₂.fiber (genericPoint S)))
  have : Nonempty Pη :=
    ⟨Hη.isoPullback.inv (genericPoint (p₂.fiber (genericPoint S)))⟩
  have : IsIntegral Pη := isIntegral_of_isOpenImmersion Hη.isoPullback.hom
  have hrange_gη : ∀ z : P, p₂ z = genericPoint S → ∃ z' : Pη, gη z' = z := by
    intro z hz
    have hmem : z ∈ Set.range (p₂.fiberι (genericPoint S)) := by
      rw [Scheme.Hom.range_fiberι]
      exact hz
    obtain ⟨y, hy⟩ := hmem
    refine ⟨Hη.isoPullback.inv y, ?_⟩
    have h := congrArg (fun φ : p₂.fiber (genericPoint S) ⟶ P ↦ φ y) Hη.isoPullback_inv_fst
    exact h.trans hy
  have : IsDominant gη := by
    rw [isDominant_iff_genericPoint_eq]
    obtain ⟨y, hy⟩ := hrange_gη (genericPoint P) p₂.genericPoint_eq_of_isDominant
    have hspec : gη (genericPoint Pη) ⤳ genericPoint P :=
      hy ▸ (genericPoint_specializes y).map gη.continuous
    exact Scheme.eq_genericPoint_of_isMax (Scheme.isMax_genericPoint.mono hspec)
  have : IsIso gη.functionFieldMap := by
    have : IsIso (gη.stalkMap (genericPoint Pη)) :=
      isIso_stalkMap_of_isPullback_fromSpecResidueField_genericPoint Hη (genericPoint Pη)
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨gη.functionFieldMap.hom.injective, fun b ↦ ?_⟩
    let eSt : P.presheaf.stalk (gη (genericPoint Pη)) ≃+* Pη.presheaf.stalk (genericPoint Pη) :=
      (asIso (gη.stalkMap (genericPoint Pη))).commRingCatIsoToRingEquiv
    refine ⟨algebraMap (P.presheaf.stalk (gη (genericPoint Pη))) P.functionField (eSt.symm b), ?_⟩
    have h1 := gη.functionFieldMap_algebraMap_stalk (genericPoint Pη) (eSt.symm b)
    have h2 : (gη.stalkMap (genericPoint Pη)).hom (eSt.symm b) = b := eSt.apply_symm_apply b
    rw [h2] at h1
    refine h1.trans ?_
    simp [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  obtain ⟨D, rfl⟩ := Scheme.CartierDivisor.toLineBundleClass_surjective L
  have hDη_one : (Scheme.CartierDivisor.pullback gη D).toLineBundleClass = 1 := by
    rw [← Scheme.CartierDivisor.toLineBundleClass_pullback, hLη]
  obtain ⟨fη, hfη⟩ := Scheme.CartierDivisor.toLineBundleClass_eq_one_iff.mp hDη_one
  let eFF : P.functionField ≃+* Pη.functionField :=
    (asIso gη.functionFieldMap).commRingCatIsoToRingEquiv
  let f : P.functionFieldˣ := (Units.mapEquiv eFF.toMulEquiv).symm fη
  have hf_map : Units.map gη.functionFieldMap.hom.toMonoidHom f = fη := by
    ext
    exact congrArg Units.val ((Units.mapEquiv eFF.toMulEquiv).apply_symm_apply fη)
  let D' : Scheme.CartierDivisor P := D - Scheme.principalCartierDivisor P f
  have hD'_L : D'.toLineBundleClass = D.toLineBundleClass := by
    dsimp only [D']
    rw [sub_eq_add_neg, Scheme.CartierDivisor.toLineBundleClass_add,
      Scheme.CartierDivisor.toLineBundleClass_neg,
      Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor, inv_one, mul_one]
  have hD'η : Scheme.CartierDivisor.pullback gη D' = 0 := by
    rw [map_sub, Scheme.CartierDivisor.pullback_principalCartierDivisor, hf_map, hfη, sub_self]
  have hD'_hor : ∀ z : CodimensionOnePoint P,
      p₂ z.val = genericPoint S → D'.toWeilDivisor z = 0 := by
    intro z hz
    obtain ⟨z', hz'⟩ := hrange_gη z.val hz
    obtain ⟨h, hh⟩ := D'.exists_isLocalEquationAt z.val
    have hh_pb : (0 : Scheme.CartierDivisor Pη).IsLocalEquationAt z'
        (Units.map gη.functionFieldMap.hom.toMonoidHom h) := by
      rw [← hD'η]
      rw [← hz'] at hh
      exact hh.pullback gη
    have h0_pb : (0 : Scheme.CartierDivisor Pη).IsLocalEquationAt z' 1 :=
      Scheme.CartierDivisor.isLocalEquationAt_zero z'
    obtain ⟨u', hu'⟩ := hh_pb.exists_unit_mul_eq h0_pb
    simp only [Units.val_one, mul_one] at hu'
    have : IsIso (gη.stalkMap z') :=
      isIso_stalkMap_of_isPullback_fromSpecResidueField_genericPoint Hη z'
    let eSt : P.presheaf.stalk (gη z') ≃+* Pη.presheaf.stalk z' :=
      (asIso (gη.stalkMap z')).commRingCatIsoToRingEquiv
    let u : (P.presheaf.stalk (gη z'))ˣ := (Units.mapEquiv eSt.toMulEquiv).symm u'
    have hu_map : (gη.stalkMap z').hom (u : P.presheaf.stalk (gη z')) =
        (u' : Pη.presheaf.stalk z') :=
      congrArg Units.val ((Units.mapEquiv eSt.toMulEquiv).apply_symm_apply u')
    have hh_eq : algebraMap (P.presheaf.stalk (gη z')) P.functionField
        (u : P.presheaf.stalk (gη z')) = (h : P.functionField) := by
      apply gη.functionFieldMap.hom.injective
      have h1 := gη.functionFieldMap_algebraMap_stalk z' (u : P.presheaf.stalk (gη z'))
      rw [hu_map] at h1
      exact h1.trans hu'
    have hord0 : P.ord (h : P.functionField) z.val = 0 := by
      have hz'2 : coheight (gη z') = 1 := hz'.symm ▸ z.property
      rw [← hz', ← hh_eq]
      refine (Scheme.ord_algebraMap_stalk_eq_zero_iff hz'2 specializes_rfl u.isUnit.ne_zero).mpr ?_
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact u.isUnit.map _
    obtain ⟨V, hzV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hh
    have : Nonempty V := ⟨⟨z.val, hzV⟩⟩
    change WeilDivisor.coeff D'.toWeilDivisor z = 0
    rw [D'.coeff_toWeilDivisor_eq_ord z hzV h hV]
    exact hord0
  let DW : SchemeWeilDivisor P := D'.toWeilDivisor
  let WS : SchemeWeilDivisor S :=
    DW.sum fun z n ↦
      if h : coheight (p₂ z.val) = 1 then
        Finsupp.single (⟨p₂ z.val, h⟩ : CodimensionOnePoint S) n
      else 0
  have hram : SchemeWeilDivisor.ramifiedPullback p₂ WS = DW := by
    ext z
    rcases SchemeWeilDivisor.apply_eq_genericPoint_or_coheight_eq_one_of_flat p₂ z with hgen | hw1
    · have hne1 : coheight (p₂ z.val) ≠ 1 := by
        rw [hgen, coheight_eq_zero.mpr Scheme.isMax_genericPoint]
        exact zero_ne_one
      rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_ne_one p₂ WS hne1]
      exact (hD'_hor z hgen).symm
    · obtain ⟨he1, hunique⟩ := unique_and_ramificationIdxAt_eq_one_of_coheight_one HP z hw1
      rw [SchemeWeilDivisor.coeff_ramifiedPullback_of_coheight_eq_one p₂ WS hw1, he1,
        Nat.cast_one, one_mul]
      change (DW.sum fun z' n ↦
        if h : coheight (p₂ z'.val) = 1 then
          Finsupp.single (⟨p₂ z'.val, h⟩ : CodimensionOnePoint S) n
        else 0) (⟨p₂ z.val, hw1⟩ : CodimensionOnePoint S) = DW z
      classical
      rw [Finsupp.sum_apply, Finsupp.sum]
      by_cases hz_mem : z ∈ DW.support
      · rw [Finset.sum_eq_single z]
        · simp [hw1]
        · intro z' _ hz'ne
          split_ifs with h'
          · rw [Finsupp.single_eq_of_ne]
            intro heq
            exact hz'ne (hunique z' (congrArg Subtype.val heq).symm)
          · rfl
        · intro hnot
          exact False.elim (hnot hz_mem)
      · rw [Finsupp.notMem_support_iff.mp hz_mem]
        apply Finset.sum_eq_zero
        intro z' hz'
        split_ifs with h'
        · rw [Finsupp.single_eq_of_ne]
          intro heq
          have heqz : z' = z := hunique z' (congrArg Subtype.val heq).symm
          exact hz_mem (heqz ▸ hz')
        · rfl
  let E : Scheme.CartierDivisor S := (Scheme.CartierDivisor.equivWeilDivisorOfRegular S).symm WS
  have hE_pull : Scheme.CartierDivisor.pullback p₂ E = D' := by
    apply Scheme.CartierDivisor.toWeilDivisorHom_injective
    rw [SchemeWeilDivisor.toWeilDivisor_pullback_eq_ramifiedPullback p₂ E,
      Scheme.CartierDivisor.toWeilDivisorHom_apply, Scheme.CartierDivisor.toWeilDivisorHom_apply]
    have hE_W : E.toWeilDivisor = WS := by
      simpa only [Scheme.CartierDivisor.equivWeilDivisorOfRegular_apply] using
        (Scheme.CartierDivisor.equivWeilDivisorOfRegular S).apply_symm_apply WS
    rw [hE_W, hram]
  have hL_pull : D.toLineBundleClass = LineBundleClass.pullback p₂ E.toLineBundleClass := by
    rw [← hD'_L, ← hE_pull, Scheme.CartierDivisor.toLineBundleClass_pullback]
  have hE_one : E.toLineBundleClass = 1 := by
    calc E.toLineBundleClass
        = LineBundleClass.pullback (𝟙 S) E.toLineBundleClass := by
          rw [LineBundleClass.pullback_id]
      _ = LineBundleClass.pullback (σ ≫ p₂) E.toLineBundleClass := by rw [hσ]
      _ = LineBundleClass.pullback σ (LineBundleClass.pullback p₂ E.toLineBundleClass) := by
          rw [LineBundleClass.pullback_comp]
      _ = LineBundleClass.pullback σ D.toLineBundleClass := by rw [← hL_pull]
      _ = 1 := hLσ
  rw [hL_pull, hE_one, LineBundleClass.pullback_one]

end GenericFiberSeesaw

end TauCeti.AlgebraicGeometry.AbelianVariety
