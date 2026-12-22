module

public import PaperLib.Topology.Sheaves.SectionSupport.Basic
public import PaperLib.Topology.Sheaves.SectionSupport.Family
public import PaperLib.Topology.Sheaves.SectionSupport.Pullback
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Sheaves.Flasque

import Mathlib.Topology.ShrinkingLemma
import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-!
# Soft and Neighborhood-Soft Sheaves

This module develops soft sheaves (`TopCat.Sheaf.IsSoft`) and neighborhood-soft presheaves and
sheaves (`TopCat.Presheaf.IsNhdsSoft`, `TopCat.Sheaf.IsNhdsSoft`), permanence under
closed-embedding pullback, and the equivalence of softness and neighborhood-softness on
paracompact Hausdorff spaces.

Given a closed subset `S : Closeds X` with canonical closed embedding
`S.closedInclusion : TopCat.of S ⟶ X`, a sheaf `F` on `X` is soft (`F.IsSoft`) when the canonical
global-section restriction `F(X) → (i_S⁻¹ F)(S)` induced by the pullback-pushforward adjunction
unit is surjective for every `S`. A presheaf `F` is neighborhood-soft (`F.IsNhdsSoft`) when every
local section `s ∈ F(U)` over an open neighborhood `U ⊇ S` agrees on some smaller open neighborhood
`S ⊆ V ⊆ U` with a global section `t ∈ F(X)`.

On an arbitrary topological space, every soft abelian sheaf is neighborhood-soft, and every flasque
presheaf is neighborhood-soft. Conversely, on a paracompact Hausdorff space, local germ lifting,
locally finite open refinement, and the shrinking lemma show that any locally represented family of
germs over a closed subset extends to an open neighborhood
(`TopCat.Sheaf.exists_open_extension_of_locally_represented`), whence neighborhood-softness and
softness coincide (`TopCat.Sheaf.isSoft_iff_isNhdsSoft`) and flasque abelian sheaves are soft
(`TopCat.Sheaf.IsFlasque.isSoft`).

## Main declarations

- `TopCat.Sheaf.IsSoft`, `TopCat.Sheaf.isSoft_iff`, `TopCat.Sheaf.IsSoft.of_iso`,
  `TopCat.Sheaf.isSoft_congr`, `TopCat.Sheaf.IsSoft.pullback_of_isClosedEmbedding`,
  `TopCat.Sheaf.isSoft_pullback_closedInclusion`,
  `TopCat.Sheaf.isSoft_iff_surjective_pullbackGlobalSectionsAddHom`: soft sheaves, invariance under
  isomorphism, and permanence under closed-embedding inverse image.
- `TopCat.Presheaf.IsNhdsSoft`, `TopCat.Presheaf.isNhdsSoft_iff`,
  `TopCat.Presheaf.IsNhdsSoft.of_iso`, `TopCat.Presheaf.isNhdsSoft_congr`,
  `TopCat.Sheaf.IsNhdsSoft`, `TopCat.Sheaf.IsNhdsSoft.of_iso`: neighborhood-soft presheaves and
  sheaves.
- `TopCat.Presheaf.IsFlasque.isNhdsSoft`, `TopCat.Sheaf.IsFlasque.isSoft`: flasque implies
  neighborhood-soft unconditionally and soft on paracompact Hausdorff spaces.
- `TopCat.Sheaf.exists_open_extension_of_locally_represented`, `TopCat.Sheaf.IsSoft.isNhdsSoft`,
  `TopCat.Sheaf.IsNhdsSoft.isSoft`, `TopCat.Sheaf.isSoft_iff_isNhdsSoft`: open-neighborhood
  extension of locally represented germs over closed sets and equivalence of softness and
  neighborhood-softness on paracompact Hausdorff spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

/-! ### Closed subspace inclusions and soft / neighborhood-soft sheaves -/

namespace TopCat.Sheaf

section IsSoft

variable {X : TopCat.{u}} {C : Type*} [Category.{u} C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [instCC : ConcreteCategory.{u} C FC]
  [HasColimits C] [HasLimits C]
  [PreservesLimits (CategoryTheory.forget C)]
  [PreservesFilteredColimits (CategoryTheory.forget C)]
  [(CategoryTheory.forget C).ReflectsIsomorphisms]

/-- A sheaf `F : X.Sheaf C` is *soft* if for every closed subset `S : Closeds X`, the canonical
global-section restriction `F(X) → (i_S⁻¹ F)(S)` induced by the pullback-pushforward adjunction
unit is surjective. -/
class IsSoft (F : X.Sheaf C) : Prop where
  /-- Every global section of the inverse image `(i_S⁻¹ F)` over a closed subset `S` lifts to a
  global section of `F` on `X`. -/
  surjective_closedInclusion_unit_app_top :
    ∀ S : Closeds X,
      Function.Surjective
        ((((TopCat.Sheaf.pullbackPushforwardAdjunction C S.closedInclusion).unit.app F).hom).app
          (op (⊤ : Opens X)))

include instCC in
/-- Characterization of `TopCat.Sheaf.IsSoft` in terms of surjectivity of global-section
restrictions onto every closed subset. -/
@[grind =]
theorem isSoft_iff (F : X.Sheaf C) :
    F.IsSoft ↔
      ∀ S : Closeds X,
        Function.Surjective
          ((((TopCat.Sheaf.pullbackPushforwardAdjunction C S.closedInclusion).unit.app F).hom).app
            (op (⊤ : Opens X))) :=
  ⟨fun h ↦ h.surjective_closedInclusion_unit_app_top, fun h ↦ ⟨h⟩⟩

include instCC in
/-- Softness transfers across sheaf isomorphisms `F ≅ G`. -/
theorem IsSoft.of_iso {F G : X.Sheaf C} [hF : F.IsSoft] (e : F ≅ G) : G.IsSoft := by
  refine ⟨fun S τ ↦ ?_⟩
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction C S.closedInclusion
  let eS : ((TopCat.Sheaf.pullback C S.closedInclusion).obj F).obj.obj (op ⊤) ≅
      ((TopCat.Sheaf.pullback C S.closedInclusion).obj G).obj.obj (op ⊤) :=
    (sheafToPresheaf _ C ⋙ (evaluation _ C).obj (op ⊤)).mapIso
      ((TopCat.Sheaf.pullback C S.closedInclusion).mapIso e)
  obtain ⟨s, hs⟩ := hF.surjective_closedInclusion_unit_app_top S (eS.inv τ)
  refine ⟨(e.hom.hom.app (op ⊤)) s, ?_⟩
  have hnat := congrArg (fun φ ↦ φ.hom.app (op (⊤ : Opens X))) (adj.unit.naturality e.hom)
  have heval := ConcreteCategory.congr_hom hnat s
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
    at heval
  have hinv_id : eS.hom (eS.inv τ) = τ :=
    (ConcreteCategory.comp_apply eS.inv eS.hom τ).symm.trans
      ((ConcreteCategory.congr_hom eS.inv_hom_id τ).trans (ConcreteCategory.id_apply τ))
  exact heval.trans ((congrArg (ConcreteCategory.hom eS.hom) hs).trans hinv_id)

include instCC in
/-- Sheaf isomorphisms preserve `TopCat.Sheaf.IsSoft`. -/
theorem isSoft_congr {F G : X.Sheaf C} (e : F ≅ G) : F.IsSoft ↔ G.IsSoft :=
  ⟨fun _ ↦ IsSoft.of_iso e, fun _ ↦ IsSoft.of_iso e.symm⟩

include instCC in
private theorem surjective_pullback_unit_of_comp
    {X' Y Z : TopCat.{u}} (f : X' ⟶ Y) (g : Y ⟶ Z) (F : Z.Sheaf C)
    (hfg : Function.Surjective
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction C (f ≫ g)).unit.app F).hom).app
        (op (⊤ : Opens Z)))) :
    Function.Surjective
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction C f).unit.app
        ((TopCat.Sheaf.pullback C g).obj F)).hom).app (op (⊤ : Opens Y))) := by
  let adj_f := TopCat.Sheaf.pullbackPushforwardAdjunction C f
  let adj_g := TopCat.Sheaf.pullbackPushforwardAdjunction C g
  let eR : TopCat.Sheaf.pushforward C (f ≫ g) ≅
      TopCat.Sheaf.pushforward C f ⋙ TopCat.Sheaf.pushforward C g := Iso.refl _
  let adj_fg := (TopCat.Sheaf.pullbackPushforwardAdjunction C (f ≫ g)).ofNatIsoRight eR
  let adj_comp := adj_g.comp adj_f
  let iso := adj_comp.leftAdjointUniq adj_fg
  have hunit := adj_comp.unit_leftAdjointUniq_hom_app adj_fg F
  let hIso :
      (((TopCat.Sheaf.pullback C f).obj
        ((TopCat.Sheaf.pullback C g).obj F)).obj.obj (op ⊤)) ≅
      (((TopCat.Sheaf.pullback C (f ≫ g)).obj F).obj.obj (op ⊤)) :=
    (sheafToPresheaf _ C ⋙ (evaluation _ C).obj (op ⊤)).mapIso (iso.app F)
  intro τ
  obtain ⟨s, hs⟩ := hfg (hIso.hom τ)
  refine ⟨((adj_g.unit.app F).hom.app (op ⊤)) s, ?_⟩
  apply ((ConcreteCategory.isIso_iff_bijective hIso.hom).mp inferInstance).1
  rw [← hs]
  have happ :
      (adj_comp.unit.app F ≫
        (TopCat.Sheaf.pushforward C f ⋙ TopCat.Sheaf.pushforward C g).map (iso.hom.app F)).hom.app
          (op (⊤ : Opens Z)) =
      (adj_fg.unit.app F).hom.app (op (⊤ : Opens Z)) :=
    congrArg (fun φ ↦ φ.hom.app (op (⊤ : Opens Z))) hunit
  have hmorL :
      (adj_comp.unit.app F ≫
        (TopCat.Sheaf.pushforward C f ⋙ TopCat.Sheaf.pushforward C g).map (iso.hom.app F)).hom.app
          (op (⊤ : Opens Z)) =
      (adj_g.unit.app F).hom.app (op ⊤) ≫
        ((TopCat.Sheaf.pushforward C g).map
          (adj_f.unit.app ((TopCat.Sheaf.pullback C g).obj F))).hom.app (op ⊤) ≫
        ((TopCat.Sheaf.pushforward C f ⋙ TopCat.Sheaf.pushforward C g).map (iso.hom.app F)).hom.app
          (op ⊤) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    have hcu : adj_comp.unit.app F =
        adj_g.unit.app F ≫
          (TopCat.Sheaf.pushforward C g).map
            (adj_f.unit.app ((TopCat.Sheaf.pullback C g).obj F)) := Adjunction.comp_unit_app _ _ _
    rw [hcu, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  have hmorR :
      (adj_fg.unit.app F).hom.app (op (⊤ : Opens Z)) =
      (((TopCat.Sheaf.pullbackPushforwardAdjunction C (f ≫ g)).unit.app F).hom.app (op ⊤)) := by
    dsimp only [adj_fg, eR, Adjunction.ofNatIsoRight]
    rw [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    exact Category.comp_id _
  have hmor := hmorL.symm.trans (happ.trans hmorR)
  have heval := ConcreteCategory.congr_hom hmor s
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at heval

include instCC in
/-- Pulling back a soft sheaf along any closed embedding `f : Y ⟶ X` preserves softness. -/
theorem IsSoft.pullback_of_isClosedEmbedding {Y : TopCat.{u}} {f : Y ⟶ X}
    (hf : IsClosedEmbedding f) (F : X.Sheaf C) [hF : F.IsSoft] :
    ((TopCat.Sheaf.pullback C f).obj F).IsSoft := by
  refine ⟨fun T ↦ ?_⟩
  have hTf : IsClosedEmbedding (T.closedInclusion ≫ f) :=
    hf.comp T.isClosedEmbedding_closedInclusion
  let S : Closeds X := ⟨Set.range (T.closedInclusion ≫ f), hTf.isClosed_range⟩
  let hHomeo : TopCat.of T ≃ₜ TopCat.of S := hTf.toIsEmbedding.toHomeomorph
  let eTop : TopCat.of T ≅ TopCat.of S := TopCat.isoOfHomeo hHomeo
  have hfac : eTop.hom ≫ S.closedInclusion = T.closedInclusion ≫ f := by
    ext y
    rfl
  have hev_S := hF.surjective_closedInclusion_unit_app_top S
  have hev_comp : Function.Surjective
      ((((TopCat.Sheaf.pullbackPushforwardAdjunction C (eTop.hom ≫ S.closedInclusion)).unit.app
        F).hom).app (op (⊤ : Opens X))) := by
    have hev_e : Function.Surjective
        ((((TopCat.Sheaf.pullbackPushforwardAdjunction C eTop.hom).unit.app
          ((TopCat.Sheaf.pullback C S.closedInclusion).obj F)).hom).app
            (op (⊤ : Opens (TopCat.of S)))) := by
      let G₀ := (TopCat.Sheaf.pullback C S.closedInclusion).obj F
      let pAdj := (TopCat.Presheaf.presheafEquivOfIso C eTop.symm).toAdjunction
      let sAdj : TopCat.Sheaf.pushforward C eTop.inv ⊣ TopCat.Sheaf.pushforward C eTop.hom :=
        pAdj.restrictFullyFaithful
          (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of S)) C)
          (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of T)) C)
          (Iso.refl _) (Iso.refl _)
      have : IsIso sAdj.unit := by
        refine (NatTrans.isIso_iff_isIso_app _).mpr fun G ↦ ?_
        let F₁ := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of S)) C ⋙
          (TopCat.Presheaf.presheafEquivOfIso C eTop.symm).functor
        let F₂ := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of T)) C ⋙
          (TopCat.Presheaf.presheafEquivOfIso C eTop.symm).inverse
        have hmap : IsIso ((sheafToPresheaf _ C).map (sAdj.unit.app G)) := by
          have h := Adjunction.map_restrictFullyFaithful_unit_app
            (L := TopCat.Sheaf.pushforward C eTop.inv)
            (R := TopCat.Sheaf.pushforward C eTop.hom)
            pAdj
            (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of S)) C)
            (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology (TopCat.of T)) C)
            (Iso.refl F₁) (Iso.refl F₂) G
          have hi₁ : IsIso (pAdj.unit.app
              ((sheafToPresheaf (Opens.grothendieckTopology (TopCat.of S)) C).obj G)) :=
            ((TopCat.Presheaf.presheafEquivOfIso C eTop.symm).unitIso.app _).isIso_hom
          have hi₂ : IsIso ((TopCat.Presheaf.presheafEquivOfIso C eTop.symm).inverse.map
              ((Iso.refl F₁).hom.app G)) :=
            ((TopCat.Presheaf.presheafEquivOfIso C eTop.symm).inverse.mapIso
              ((Iso.refl F₁).app G)).isIso_hom
          have hi₃ : IsIso ((Iso.refl F₂).hom.app ((TopCat.Sheaf.pushforward C eTop.inv).obj G)) :=
            ((Iso.refl F₂).app _).isIso_hom
          have hi₂₃ : IsIso (((TopCat.Presheaf.presheafEquivOfIso C eTop.symm).inverse.map
              ((Iso.refl F₁).hom.app G)) ≫
              (Iso.refl F₂).hom.app ((TopCat.Sheaf.pushforward C eTop.inv).obj G)) :=
            @IsIso.comp_isIso _ _ _ _ _ _ _ hi₂ hi₃
          rw [h]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi₁ hi₂₃
        exact isIso_of_fully_faithful (sheafToPresheaf _ C) (sAdj.unit.app G)
      let adj_e₀ := TopCat.Sheaf.pullbackPushforwardAdjunction C eTop.hom
      let iso_e := sAdj.leftAdjointUniq adj_e₀
      have hunit_e := sAdj.unit_leftAdjointUniq_hom_app adj_e₀ G₀
      have : IsIso (adj_e₀.unit.app G₀) := by
        rw [← hunit_e]
        exact IsIso.comp_isIso
      let evS := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of S)) C ⋙
        (evaluation (Opens (TopCat.of S))ᵒᵖ C).obj (op ⊤)
      let compIso : G₀.obj.obj (op ⊤) ≅
          ((TopCat.Sheaf.pullback C eTop.hom).obj G₀).obj.obj (op ⊤) :=
        evS.mapIso (asIso (adj_e₀.unit.app G₀))
      intro σ₀
      refine ⟨compIso.inv σ₀, ?_⟩
      have hmor₀ : (adj_e₀.unit.app G₀).hom.app (op ⊤) = compIso.hom := rfl
      rw [hmor₀]
      exact (ConcreteCategory.comp_apply compIso.inv compIso.hom σ₀).symm.trans
        ((ConcreteCategory.congr_hom compIso.inv_hom_id σ₀).trans (ConcreteCategory.id_apply σ₀))
    let adj_e := TopCat.Sheaf.pullbackPushforwardAdjunction C eTop.hom
    let adj_S := TopCat.Sheaf.pullbackPushforwardAdjunction C S.closedInclusion
    let eR : TopCat.Sheaf.pushforward C (eTop.hom ≫ S.closedInclusion) ≅
        TopCat.Sheaf.pushforward C eTop.hom ⋙ TopCat.Sheaf.pushforward C S.closedInclusion :=
      Iso.refl _
    let adj_eS :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction C
        (eTop.hom ≫ S.closedInclusion)).ofNatIsoRight eR
    let adj_comp := adj_S.comp adj_e
    let iso := adj_comp.leftAdjointUniq adj_eS
    have hunit := adj_comp.unit_leftAdjointUniq_hom_app adj_eS F
    let hIso :
        (((TopCat.Sheaf.pullback C eTop.hom).obj
          ((TopCat.Sheaf.pullback C S.closedInclusion).obj F)).obj.obj (op ⊤)) ≅
        (((TopCat.Sheaf.pullback C (eTop.hom ≫ S.closedInclusion)).obj F).obj.obj (op ⊤)) :=
      (sheafToPresheaf _ C ⋙ (evaluation _ C).obj (op ⊤)).mapIso (iso.app F)
    intro τ
    obtain ⟨τ₁, hτ₁⟩ := hev_e (hIso.inv τ)
    obtain ⟨s, hs⟩ := hev_S τ₁
    refine ⟨s, ?_⟩
    have happ := congrArg (fun φ ↦ φ.hom.app (op (⊤ : Opens X))) hunit
    have hmorL :
        (adj_comp.unit.app F ≫
          (TopCat.Sheaf.pushforward C eTop.hom ⋙
            TopCat.Sheaf.pushforward C S.closedInclusion).map (iso.hom.app F)).hom.app
              (op (⊤ : Opens X)) =
        (adj_S.unit.app F).hom.app (op ⊤) ≫
          ((TopCat.Sheaf.pushforward C S.closedInclusion).map
            (adj_e.unit.app ((TopCat.Sheaf.pullback C S.closedInclusion).obj F))).hom.app (op ⊤) ≫
          hIso.hom := by
      rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
      have hcu : adj_comp.unit.app F =
          adj_S.unit.app F ≫
            (TopCat.Sheaf.pushforward C S.closedInclusion).map
              (adj_e.unit.app ((TopCat.Sheaf.pullback C S.closedInclusion).obj F)) :=
        Adjunction.comp_unit_app _ _ _
      rw [hcu, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
      rfl
    have hmorR :
        (adj_eS.unit.app F).hom.app (op (⊤ : Opens X)) =
        (((TopCat.Sheaf.pullbackPushforwardAdjunction C
          (eTop.hom ≫ S.closedInclusion)).unit.app F).hom.app (op ⊤)) := by
      dsimp only [adj_eS, eR, Adjunction.ofNatIsoRight]
      rw [NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
      exact Category.comp_id _
    have heval := ConcreteCategory.congr_hom ((hmorL.symm.trans (happ.trans hmorR)).symm) s
    let g₁ := (adj_S.unit.app F).hom.app (op ⊤)
    let g₂ := ((TopCat.Sheaf.pushforward C S.closedInclusion).map
      (adj_e.unit.app ((TopCat.Sheaf.pullback C S.closedInclusion).obj F))).hom.app (op ⊤)
    let g₃ : (((TopCat.Sheaf.pushforward C S.closedInclusion).obj
        ((TopCat.Sheaf.pullback C eTop.hom ⋙ TopCat.Sheaf.pushforward C eTop.hom).obj
          ((TopCat.Sheaf.pullback C S.closedInclusion).obj F))).obj.obj (op ⊤)) ⟶
        (((TopCat.Sheaf.pullback C (eTop.hom ≫ S.closedInclusion)).obj F).obj.obj (op ⊤)) :=
      hIso.hom
    have hcomp_s : (g₁ ≫ g₂ ≫ g₃) s = g₃ (g₂ (g₁ s)) :=
      (ConcreteCategory.comp_apply g₁ (g₂ ≫ g₃) s).trans
        (ConcreteCategory.comp_apply g₂ g₃ (g₁ s))
    have hs' : g₂ (g₁ s) = hIso.inv τ := (congrArg (ConcreteCategory.hom g₂) hs).trans hτ₁
    have hinv_id : hIso.hom (hIso.inv τ) = τ :=
      (ConcreteCategory.comp_apply hIso.inv hIso.hom τ).symm.trans
        ((ConcreteCategory.congr_hom hIso.inv_hom_id τ).trans (ConcreteCategory.id_apply τ))
    exact (heval.trans hcomp_s).trans ((congrArg (ConcreteCategory.hom hIso.hom) hs').trans hinv_id)
  rw [hfac] at hev_comp
  exact surjective_pullback_unit_of_comp T.closedInclusion f F hev_comp

include instCC in
/-- Restriction to a closed subspace `S : Closeds X` preserves softness. -/
instance isSoft_pullback_closedInclusion (F : X.Sheaf C) [F.IsSoft] (S : Closeds X) :
    ((TopCat.Sheaf.pullback C S.closedInclusion).obj F).IsSoft :=
  IsSoft.pullback_of_isClosedEmbedding S.isClosedEmbedding_closedInclusion F

end IsSoft

section IsSoftAbelian

variable {X : TopCat.{u}}

/-- For an abelian sheaf `F : X.Sheaf AddCommGrpCat.{u}`, softness is surjectivity of
`TopCat.Sheaf.pullbackGlobalSectionsAddHom S.closedInclusion F` for every `S : Closeds X`. -/
theorem isSoft_iff_surjective_pullbackGlobalSectionsAddHom (F : X.Sheaf AddCommGrpCat.{u}) :
    F.IsSoft ↔
      ∀ S : Closeds X,
        Function.Surjective (pullbackGlobalSectionsAddHom S.closedInclusion F) := by
  rw [isSoft_iff]
  refine forall_congr' fun S ↦ ?_
  rw [pullbackGlobalSectionsAddHom_def]
  rfl

end IsSoftAbelian

end TopCat.Sheaf

namespace TopCat.Presheaf

section IsNhdsSoft

variable {X : TopCat.{u}} {C : Type*} [Category.{u} C]
  {FC : C → C → Type*} {CC : C → Type u}
  [∀ A B, FunLike (FC A B) (CC A) (CC B)] [instCC : ConcreteCategory.{u} C FC]

/-- A concrete presheaf `F : X.Presheaf C` is *neighborhood-soft* if for every closed subset
`S : Closeds X`, every open neighborhood `U : Opens X` with `S ⊆ U`, and every section
`s ∈ F(U)`, there exist an open neighborhood `V` of `S` with `V ≤ U` and a global section
`t ∈ F(⊤)` whose restriction to `V` agrees with that of `s`. -/
class IsNhdsSoft (F : X.Presheaf C) : Prop where
  /-- Every section over an open neighborhood `U` of a closed set `S` agrees on some smaller open
  neighborhood `S ⊆ V ≤ U` with a global section on `X`. -/
  exists_nhds_eq :
    ∀ (S : Closeds X) (U : Opens X), (S : Set X) ⊆ (U : Set X) →
      ∀ s : ToType (F.obj (op U)),
        ∃ (V : Opens X) (_ : (S : Set X) ⊆ (V : Set X)) (hVU : V ≤ U)
          (t : ToType (F.obj (op ⊤))),
          F.map (homOfLE (le_top : V ≤ ⊤)).op t = F.map (homOfLE hVU).op s

include instCC in
/-- Characterization of `TopCat.Presheaf.IsNhdsSoft` in terms of extending sections on open
neighborhoods of closed subsets to global sections after shrinking the neighborhood. -/
@[grind =]
theorem isNhdsSoft_iff (F : X.Presheaf C) :
    F.IsNhdsSoft ↔
      ∀ (S : Closeds X) (U : Opens X), (S : Set X) ⊆ (U : Set X) →
        ∀ s : ToType (F.obj (op U)),
          ∃ (V : Opens X) (_ : (S : Set X) ⊆ (V : Set X)) (hVU : V ≤ U)
            (t : ToType (F.obj (op ⊤))),
            F.map (homOfLE (le_top : V ≤ ⊤)).op t = F.map (homOfLE hVU).op s :=
  ⟨fun h ↦ h.exists_nhds_eq, fun h ↦ ⟨h⟩⟩

include instCC in
/-- Neighborhood-softness transfers across presheaf isomorphisms `F ≅ G`. -/
theorem IsNhdsSoft.of_iso {F G : X.Presheaf C} [hF : F.IsNhdsSoft] (e : F ≅ G) : G.IsNhdsSoft := by
  refine ⟨fun S U hSU s ↦ ?_⟩
  obtain ⟨V, hSV, hVU, t, ht⟩ := hF.exists_nhds_eq S U hSU (e.inv.app (op U) s)
  refine ⟨V, hSV, hVU, e.hom.app (op ⊤) t, ?_⟩
  have h1 := ConcreteCategory.congr_hom (e.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
  rw [← h1, ht]
  have h2 := ConcreteCategory.congr_hom (e.inv.naturality (homOfLE hVU).op) s
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h2
  rw [← h2]
  have h3 := ConcreteCategory.congr_hom (e.inv_hom_id_app (op V)) (G.map (homOfLE hVU).op s)
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h3

include instCC in
/-- Presheaf isomorphisms preserve `TopCat.Presheaf.IsNhdsSoft`. -/
theorem isNhdsSoft_congr {F G : X.Presheaf C} (e : F ≅ G) : F.IsNhdsSoft ↔ G.IsNhdsSoft :=
  ⟨fun _ ↦ IsNhdsSoft.of_iso e, fun _ ↦ IsNhdsSoft.of_iso e.symm⟩

include instCC in
/-- Every flasque concrete presheaf (in a concrete category where epimorphisms are surjective) is
neighborhood-soft, taking `V = U`. -/
theorem IsFlasque.isNhdsSoft (F : X.Presheaf C) [F.IsFlasque]
    (hsurj : ∀ {A B : C} (f : A ⟶ B) [Epi f], Function.Surjective f) :
    F.IsNhdsSoft := by
  refine ⟨fun S U hSU s ↦ ?_⟩
  obtain ⟨t, ht⟩ := hsurj (F.map (homOfLE (le_top : U ≤ ⊤)).op) s
  refine ⟨U, hSU, le_rfl, t, ht.trans ?_⟩
  have hid : homOfLE (le_rfl : U ≤ U) = 𝟙 U := Subsingleton.elim _ _
  rw [hid, op_id, F.map_id, ConcreteCategory.id_apply]

/-- Every flasque presheaf of abelian groups is neighborhood-soft. -/
instance instIsNhdsSoftOfIsFlasqueAddCommGrp (F : X.Presheaf AddCommGrpCat.{u}) [F.IsFlasque] :
    F.IsNhdsSoft :=
  IsFlasque.isNhdsSoft F fun f _ ↦ (AddCommGrpCat.epi_iff_surjective f).mp inferInstance

/-- Every flasque presheaf of `R`-modules is neighborhood-soft. -/
instance instIsNhdsSoftOfIsFlasqueModuleCat {R : Type u} [Ring R]
    (F : X.Presheaf (ModuleCat.{u} R)) [F.IsFlasque] : F.IsNhdsSoft :=
  IsFlasque.isNhdsSoft F fun f _ ↦ (ModuleCat.epi_iff_surjective f).mp inferInstance

/-- Every flasque presheaf of types is neighborhood-soft. -/
instance instIsNhdsSoftOfIsFlasqueType (F : X.Presheaf (Type u)) [F.IsFlasque] :
    F.IsNhdsSoft :=
  IsFlasque.isNhdsSoft F fun {A B} f hf ↦
    (@CategoryTheory.epi_iff_surjective A B f).mp hf

end IsNhdsSoft

end TopCat.Presheaf

namespace TopCat.Sheaf

section IsNhdsSoft

variable {X : TopCat.{u}}

/-- A sheaf `F : X.Sheaf C` is *neighborhood-soft* if its underlying presheaf is
neighborhood-soft. -/
abbrev IsNhdsSoft {C : Type*} [Category.{u} C]
    {FC : C → C → Type*} {CC : C → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC]
    (F : X.Sheaf C) : Prop :=
  F.presheaf.IsNhdsSoft

/-- Transfer of `TopCat.Sheaf.IsNhdsSoft` across sheaf isomorphisms. -/
theorem IsNhdsSoft.of_iso {C : Type*} [Category.{u} C]
    {FC : C → C → Type*} {CC : C → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} C FC]
    {F G : X.Sheaf C} [hF : F.IsNhdsSoft] (e : F ≅ G) : G.IsNhdsSoft :=
  @TopCat.Presheaf.IsNhdsSoft.of_iso _ _ _ _ _ _ _ F.presheaf G.presheaf hF
    ((sheafToPresheaf _ C).mapIso e)

end IsNhdsSoft

/-! ### Equivalence of softness and neighborhood-softness on paracompact Hausdorff spaces -/

section SoftNhdsEquiv

private theorem presheaf_map_comp_apply {X : TopCat.{u}} (F : X.Presheaf AddCommGrpCat.{u})
    {U V W : Opens X} (i : W ⟶ V) (j : V ⟶ U) (s : F.obj (op U)) :
    F.map i.op (F.map j.op s) = F.map (i ≫ j).op s := by
  rw [op_comp, F.map_comp, ConcreteCategory.comp_apply]

private theorem presheaf_map_le_comp_apply {X : TopCat.{u}} (F : X.Presheaf AddCommGrpCat.{u})
    {U V W : Opens X} (h₁ : W ≤ V) (h₂ : V ≤ U) (s : F.obj (op U)) :
    F.map (homOfLE h₁).op (F.map (homOfLE h₂).op s) = F.map (homOfLE (h₁.trans h₂)).op s :=
  presheaf_map_comp_apply F (homOfLE h₁) (homOfLE h₂) s

private theorem germ_pullback_unit_app {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : Y.Sheaf AddCommGrpCat.{u}) (x : X) (W : Opens Y)
    (hxW : x ∈ (Opens.map f).obj W) (s : F.obj.obj (op W)) :
    ((TopCat.Sheaf.pullback AddCommGrpCat.{u} f).obj F).presheaf.germ
        ((Opens.map f).obj W) x hxW
        ((((TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f).unit.app F).hom).app
          (op W) s) =
      (stalkPullbackIso f F x).hom (F.presheaf.germ W (f x) hxW s) :=
  (ConcreteCategory.congr_hom (germ_stalkPullbackIso_hom f F x W hxW) s).symm

/-- Unconditionally on any topological space `X`, every soft sheaf of abelian groups is
neighborhood-soft. -/
theorem IsSoft.isNhdsSoft {X : TopCat.{u}} (F : X.Sheaf AddCommGrpCat.{u}) [F.IsSoft] :
    F.IsNhdsSoft := by
  refine ⟨fun S U hSU s ↦ ?_⟩
  let G := (TopCat.Sheaf.pullback AddCommGrpCat.{u} S.closedInclusion).obj F
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} S.closedInclusion
  have htop_le : (⊤ : Opens (TopCat.of S)) ≤ (Opens.map S.closedInclusion).obj U :=
    fun y _ ↦ hSU y.property
  let s_S : G.obj.obj (op ⊤) :=
    G.obj.map (homOfLE htop_le).op (((adj.unit.app F).hom).app (op U) s)
  obtain ⟨t, ht⟩ :=
    (isSoft_iff_surjective_pullbackGlobalSectionsAddHom F).mp inferInstance S s_S
  let diff : F.presheaf.obj (op U) :=
    F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op t - s
  let V : Opens X :=
    ⟨(U : Set X) \ F.presheaf.sectionSupport diff,
      F.presheaf.isOpen_diff_sectionSupport diff⟩
  have hVU : V ≤ U := Set.sdiff_subset
  have hSV : (S : Set X) ⊆ (V : Set X) := by
    intro x hxS
    have hxU : x ∈ U := hSU hxS
    refine ⟨hxU, fun hxsupp ↦ ?_⟩
    apply (F.presheaf.mem_sectionSupport_iff_of_mem hxU).mp hxsupp
    let y : TopCat.of S := ⟨x, hxS⟩
    have hyU : y ∈ (Opens.map S.closedInclusion).obj U := hxU
    suffices F.presheaf.germ U (S.closedInclusion y) hyU diff = 0 by exact this
    apply ((ConcreteCategory.isIso_iff_bijective
      (stalkPullbackIso S.closedInclusion F y).hom).mp inferInstance).1
    have hz : (stalkPullbackIso S.closedInclusion F y).hom 0 = 0 :=
      map_zero (stalkPullbackIso S.closedInclusion F y).hom.hom
    rw [hz]
    dsimp only [diff]
    rw [map_sub, map_sub,
      F.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤)) (S.closedInclusion y) hyU t]
    have hgt := (germ_pullbackGlobalSectionsAddHom S.closedInclusion F y t).symm
    rw [hgt, ht]
    have hs_res := G.presheaf.germ_res_apply (homOfLE htop_le) y (Opens.mem_top y)
      (((adj.unit.app F).hom).app (op U) s)
    exact sub_eq_zero.mpr (hs_res.trans (germ_pullback_unit_app S.closedInclusion F y U hyU s))
  refine ⟨V, hSV, hVU, t, ?_⟩
  rw [← sub_eq_zero]
  have hsub_eq : F.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op t -
      F.presheaf.map (homOfLE hVU).op s = F.presheaf.map (homOfLE hVU).op diff := by
    dsimp only [diff]
    rw [map_sub, presheaf_map_le_comp_apply]
  rw [hsub_eq, ← TopCat.Presheaf.sectionSupport_eq_empty_iff F,
    F.presheaf.sectionSupport_map (homOfLE hVU)]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hxV hxs ↦ hxV.2 hxs

/-- On a paracompact Hausdorff space, any family of germs over a closed subset `S` that is locally
represented by sections of `F` on open subsets of `X` is the restriction of a single section of `F`
over an open neighborhood `U ⊇ S`. -/
theorem exists_open_extension_of_locally_represented
    {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (F : X.Sheaf AddCommGrpCat.{u}) (S : Closeds X)
    (τ : (x : X) → x ∈ S → F.presheaf.stalk x)
    (hloc : ∀ (x : X), x ∈ S → ∃ (O : Opens X) (_ : x ∈ O) (s : F.presheaf.obj (op O)),
      ∀ (y : X) (hyS : y ∈ S) (hyO : y ∈ O), τ y hyS = F.presheaf.germ O y hyO s) :
    ∃ (U : Opens X) (hSU : (S : Set X) ⊆ (U : Set X)) (s : F.presheaf.obj (op U)),
      ∀ (x : X) (hxS : x ∈ S), F.presheaf.germ U x (hSU hxS) s = τ x hxS := by
  choose O hyO s₀ hs₀ using fun y : S ↦ hloc y.val y.property
  obtain ⟨u, hu_open, hSu, hu_lf, huO⟩ :=
    precise_refinement_set S.isClosed (fun y : S ↦ (O y : Set X)) (fun y ↦ (O y).isOpen)
      (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hyO ⟨x, hx⟩⟩)
  let U_a : S → Opens X := fun a ↦ ⟨u a, hu_open a⟩
  have hUaO : ∀ a : S, U_a a ≤ O a := huO
  let u_sec : ∀ a : S, F.presheaf.obj (op (U_a a)) :=
    fun a ↦ F.presheaf.map (homOfLE (hUaO a)).op (s₀ a)
  obtain ⟨v, hSv, hv_open, hv_cl⟩ :=
    exists_subset_iUnion_closure_subset S.isClosed hu_open
      (fun x _ ↦ hu_lf.point_finite x) hSu
  have hv_sub_u : ∀ a : S, v a ⊆ u a := fun a ↦ subset_closure.trans (hv_cl a)
  have hv_cl_lf : LocallyFinite (fun a : S ↦ closure (v a)) :=
    (hu_lf.subset hv_sub_u).closure
  let G_pair : S × S → Set X := fun p ↦
    (closure (v p.1) ∩ closure (v p.2)) ∩
      F.presheaf.sectionSupport
        (F.presheaf.map (homOfLE inf_le_left).op (u_sec p.1) -
          F.presheaf.map (homOfLE inf_le_right).op (u_sec p.2))
  have hG_closed : ∀ p : S × S, IsClosed (G_pair p) := by
    intro p
    let Wp : Opens X := U_a p.1 ⊓ U_a p.2
    let sp := F.presheaf.map (homOfLE inf_le_left).op (u_sec p.1) -
      F.presheaf.map (homOfLE inf_le_right).op (u_sec p.2)
    have hK : IsClosed (closure (v p.1) ∩ closure (v p.2)) :=
      isClosed_closure.inter isClosed_closure
    have hKW : closure (v p.1) ∩ closure (v p.2) ⊆ (Wp : Set X) :=
      fun x hx ↦ ⟨hv_cl p.1 hx.1, hv_cl p.2 hx.2⟩
    rw [← isOpen_compl_iff]
    have hcompl : (G_pair p)ᶜ =
        (closure (v p.1) ∩ closure (v p.2))ᶜ ∪
          ((Wp : Set X) \ F.presheaf.sectionSupport sp) := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx hxG ↦ ?_⟩
      · by_cases hxK : x ∈ closure (v p.1) ∩ closure (v p.2)
        · exact Or.inr ⟨hKW hxK, fun hs ↦ hx ⟨hxK, hs⟩⟩
        · exact Or.inl hxK
      · rcases hx with hxK | ⟨_, hns⟩
        · exact hxK hxG.1
        · exact hns hxG.2
    rw [hcompl]
    exact hK.isOpen_compl.union (F.presheaf.isOpen_diff_sectionSupport sp)
  have hG_lf : LocallyFinite G_pair := by
    intro x
    obtain ⟨N₀, hN₀, hfin⟩ := hv_cl_lf x
    refine ⟨N₀, hN₀, (hfin.prod hfin).subset ?_⟩
    rintro ⟨a, b⟩ ⟨z, ⟨⟨hza, hzb⟩, _⟩, hzN⟩
    exact ⟨⟨z, hza, hzN⟩, ⟨z, hzb, hzN⟩⟩
  have hG_union_closed : IsClosed (⋃ p : S × S, G_pair p) :=
    hG_lf.isClosed_iUnion hG_closed
  have hG_disj_S : ∀ x ∈ (S : Set X), x ∉ ⋃ p : S × S, G_pair p := by
    rintro x hxS hmem
    obtain ⟨⟨a, b⟩, ⟨⟨hxa, hxb⟩, hxsupp⟩⟩ := Set.mem_iUnion.mp hmem
    have hx_ab : x ∈ (U_a a ⊓ U_a b : Opens X) := ⟨hv_cl a hxa, hv_cl b hxb⟩
    apply (F.presheaf.mem_sectionSupport_iff_of_mem hx_ab).mp hxsupp
    dsimp only [u_sec] at hxsupp ⊢
    simp only [map_sub, F.presheaf.germ_res_apply]
    rw [← hs₀ a x hxS (hUaO a hx_ab.1), ← hs₀ b x hxS (hUaO b hx_ab.2), sub_self]
  let V' : S → Opens X := fun a ↦
    ⟨v a \ (⋃ p : S × S, G_pair p), (hv_open a).sdiff hG_union_closed⟩
  have hV'U : ∀ a : S, V' a ≤ U_a a := fun a _ hx ↦ hv_sub_u a hx.1
  let sf : ∀ a : S, F.presheaf.obj (op (V' a)) :=
    fun a ↦ F.presheaf.map (homOfLE (hV'U a)).op (u_sec a)
  have hcompat : F.presheaf.IsCompatible V' sf := by
    intro a b
    rw [← sub_eq_zero]
    refine (TopCat.Presheaf.sectionSupport_eq_empty_iff F).mp ?_
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x hxsupp
    have hxV' : x ∈ (V' a ⊓ V' b : Opens X) := F.presheaf.sectionSupport_subset _ hxsupp
    have hV'ab : V' a ⊓ V' b ≤ U_a a ⊓ U_a b := fun z hz ↦ ⟨hV'U a hz.1, hV'U b hz.2⟩
    have hres_eq : F.presheaf.map ((V' a).infLELeft (V' b)).op (sf a) -
        F.presheaf.map ((V' a).infLERight (V' b)).op (sf b) =
        F.presheaf.map (homOfLE hV'ab).op
          (F.presheaf.map (homOfLE inf_le_left).op (u_sec a) -
            F.presheaf.map (homOfLE inf_le_right).op (u_sec b)) := by
      refine TopCat.Presheaf.section_ext F (V' a ⊓ V' b) _ _ fun z hz ↦ ?_
      dsimp only [sf, u_sec]
      simp only [map_sub, F.presheaf.germ_res_apply]
    rw [hres_eq, F.presheaf.sectionSupport_map] at hxsupp
    exact hxV'.1.2 (Set.mem_iUnion.mpr ⟨(a, b),
      ⟨subset_closure hxV'.1.1, subset_closure hxV'.2.1⟩, hxsupp.2⟩)
  obtain ⟨s_glue, hs_glue, _⟩ := F.existsUnique_gluing V' sf hcompat
  have hSV' : (S : Set X) ⊆ (iSup V' : Opens X) := by
    intro x hxS
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (hSv hxS)
    exact Opens.mem_iSup.mpr ⟨a, hxa, hG_disj_S x hxS⟩
  refine ⟨iSup V', hSV', s_glue, fun x hxS ↦ ?_⟩
  obtain ⟨a, hxa⟩ := Opens.mem_iSup.mp (hSV' hxS)
  rw [← F.presheaf.germ_res_apply (Opens.leISup V' a) x hxa s_glue, hs_glue a]
  dsimp only [sf, u_sec]
  simp only [F.presheaf.germ_res_apply]
  exact (hs₀ a x hxS (hUaO a (hV'U a hxa))).symm

/-- On a paracompact Hausdorff space, every neighborhood-soft sheaf of abelian groups is soft. -/
theorem IsNhdsSoft.isSoft {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (F : X.Sheaf AddCommGrpCat.{u}) [hF_nhds : F.IsNhdsSoft] : F.IsSoft := by
  rw [isSoft_iff_surjective_pullbackGlobalSectionsAddHom]
  intro S σ
  let G := (TopCat.Sheaf.pullback AddCommGrpCat.{u} S.closedInclusion).obj F
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} S.closedInclusion
  let τ : (x : X) → x ∈ S → F.presheaf.stalk x := fun x hxS ↦
    (stalkPullbackIso S.closedInclusion F ⟨x, hxS⟩).inv
      (G.presheaf.germ ⊤ ⟨x, hxS⟩ (Opens.mem_top _) σ)
  have hloc : ∀ (x : X), x ∈ S → ∃ (O : Opens X) (_ : x ∈ O) (s : F.presheaf.obj (op O)),
      ∀ (y : X) (hyS : y ∈ S) (hyO : y ∈ O), τ y hyS = F.presheaf.germ O y hyO s := by
    intro x hxS
    let y₀ : TopCat.of S := ⟨x, hxS⟩
    obtain ⟨W, hy₀W, s, hs⟩ := F.presheaf.exists_germ_eq (τ x hxS)
    have hg : G.presheaf.germ ⊤ y₀ (Opens.mem_top y₀) σ =
        G.presheaf.germ ((Opens.map S.closedInclusion).obj W) y₀ hy₀W
          ((((adj.unit.app F).hom).app (op W)) s) := by
      rw [germ_pullback_unit_app S.closedInclusion F y₀ W hy₀W s]
      exact (ConcreteCategory.congr_hom
        (stalkPullbackIso S.closedInclusion F y₀).inv_hom_id _).symm.trans
        (congrArg (stalkPullbackIso S.closedInclusion F y₀).hom hs.symm)
    obtain ⟨N, hy₀N, _, i₂, heq⟩ := G.presheaf.germ_eq y₀ (Opens.mem_top y₀) hy₀W _ _ hg
    obtain ⟨N', hN'_open, hN'_eq⟩ := isOpen_induced_iff.mp N.isOpen
    let O : Opens X := ⟨(W : Set X) ∩ N', W.isOpen.inter hN'_open⟩
    have hxO : x ∈ O := ⟨hy₀W, by
      have hmem : y₀ ∈ Subtype.val ⁻¹' N' := hN'_eq.symm ▸ (hy₀N : y₀ ∈ (N : Set (TopCat.of S)))
      exact hmem⟩
    have hOW : O ≤ W := Set.inter_subset_left
    refine ⟨O, hxO, F.presheaf.map (homOfLE hOW).op s, fun z hzS hzO ↦ ?_⟩
    let z₀ : TopCat.of S := ⟨z, hzS⟩
    have hz₀N : z₀ ∈ N := by
      change z₀ ∈ (N : Set (TopCat.of S))
      rw [← hN'_eq]
      exact hzO.2
    have hz₀W : z₀ ∈ (Opens.map S.closedInclusion).obj W := hzO.1
    apply ((ConcreteCategory.isIso_iff_bijective
      (stalkPullbackIso S.closedInclusion F z₀).hom).mp inferInstance).1
    have hinv : (stalkPullbackIso S.closedInclusion F z₀).hom (τ z hzS) =
        G.presheaf.germ ⊤ z₀ (Opens.mem_top z₀) σ :=
      ConcreteCategory.congr_hom (stalkPullbackIso S.closedInclusion F z₀).inv_hom_id _
    have hres_z : F.presheaf.germ O z hzO (F.presheaf.map (homOfLE hOW).op s) =
        F.presheaf.germ W (S.closedInclusion z₀) hz₀W s :=
      F.presheaf.germ_res_apply (homOfLE hOW) z hzO s
    rw [hinv, hres_z, ← germ_pullback_unit_app S.closedInclusion F z₀ W hz₀W s]
    have hσN := G.presheaf.germ_res_apply (homOfLE (le_top : N ≤ ⊤)) z₀ hz₀N σ
    have hsN := G.presheaf.germ_res_apply i₂ z₀ hz₀N (((adj.unit.app F).hom).app (op W) s)
    exact hσN.symm.trans ((congrArg (G.presheaf.germ N z₀ hz₀N) heq).trans hsN)
  obtain ⟨U, hSU, s_U, hs_U⟩ := exists_open_extension_of_locally_represented F S τ hloc
  obtain ⟨V, hSV, hVU, t, ht⟩ := hF_nhds.exists_nhds_eq S U hSU s_U
  refine ⟨t, TopCat.Presheaf.section_ext G ⊤ _ _ fun y _ ↦ ?_⟩
  rw [germ_pullbackGlobalSectionsAddHom S.closedInclusion F y t]
  have hyV : y.val ∈ V := hSV y.property
  have hgt : F.presheaf.germ ⊤ y.val True.intro t =
      F.presheaf.germ U y.val (hSU y.property) s_U := by
    rw [← F.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) y.val hyV t, ht,
      F.presheaf.germ_res_apply (homOfLE hVU) y.val hyV s_U]
  change (stalkPullbackIso S.closedInclusion F y).hom (F.presheaf.germ ⊤ y.val True.intro t) = _
  rw [hgt, hs_U y.val y.property]
  exact ConcreteCategory.congr_hom (stalkPullbackIso S.closedInclusion F y).inv_hom_id _

/-- On a paracompact Hausdorff space, an abelian sheaf is soft if and only if it is
neighborhood-soft. -/
theorem isSoft_iff_isNhdsSoft {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (F : X.Sheaf AddCommGrpCat.{u}) : F.IsSoft ↔ F.IsNhdsSoft :=
  ⟨fun _ ↦ IsSoft.isNhdsSoft F, fun _ ↦ IsNhdsSoft.isSoft F⟩

/-- On a paracompact Hausdorff space, every flasque sheaf of abelian groups is soft. -/
instance IsFlasque.isSoft {X : TopCat.{u}} [ParacompactSpace X] [T2Space X]
    (F : X.Sheaf AddCommGrpCat.{u}) [F.IsFlasque] : F.IsSoft :=
  IsNhdsSoft.isSoft F

end SoftNhdsEquiv

end TopCat.Sheaf
