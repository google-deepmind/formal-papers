module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.ConnectedComponents
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

import Mathlib.CategoryTheory.Limits.ConeCategory

/-!
# Frobenius Functors and Frobenius Diagram Shapes

A functor `F : C ⥤ D` is a *Frobenius functor* (`CategoryTheory.Functor.IsFrobenius`) if it admits
a single functor `G : D ⥤ C` that is simultaneously left and right adjoint to `F` (`G ⊣ F` and
`F ⊣ G`), or equivalently if its left and right adjoints exist and are naturally isomorphic.
Specializing to `Functor.const I : C ⥤ (I ⥤ C)` defines *Frobenius diagram shapes*
(`CategoryTheory.IsFrobeniusCategory C I`), characterized under `(co)limit` existence by
`Nonempty ((lim : (I ⥤ C) ⥤ C) ≅ colim)` and decomposed across connected components when `C` is
complete, cocomplete, and pointed.

## Main declarations

- `CategoryTheory.Functor.IsFrobenius`, `CategoryTheory.Functor.isFrobenius_iff`,
  `CategoryTheory.Functor.isFrobenius_iff_nonempty_iso`,
  `CategoryTheory.Functor.isFrobenius_iff_nonempty_iso'`, `CategoryTheory.Functor.isFrobenius_id`,
  `CategoryTheory.Functor.IsFrobenius.comp`, `CategoryTheory.Functor.isFrobenius_comp`,
  `CategoryTheory.Functor.isFrobenius_of_isEquivalence`,
  `CategoryTheory.Functor.isFrobenius_of_iso`, `CategoryTheory.NatIso.isFrobenius_iff`,
  `CategoryTheory.Equivalence.isFrobenius_comp_left_iff`,
  `CategoryTheory.Equivalence.isFrobenius_comp_right_iff`:
  Frobenius functors, adjoint instances, uniqueness criterion, and closure properties.
- `CategoryTheory.IsFrobeniusCategory`, `CategoryTheory.isFrobeniusCategory_iff`,
  `CategoryTheory.instIsFrobeniusConst`, `CategoryTheory.IsFrobeniusCategory.hasLimitsOfShape`,
  `CategoryTheory.IsFrobeniusCategory.hasColimitsOfShape`,
  `CategoryTheory.isFrobeniusCategory_iff_nonempty_lim_iso_colim`,
  `CategoryTheory.isFrobeniusCategory_iff_nonempty_colim_iso_lim`,
  `CategoryTheory.Equivalence.isFrobeniusCategory_congr_right`,
  `CategoryTheory.Equivalence.isFrobeniusCategory_congr_left`,
  `CategoryTheory.isFrobeniusCategory_of_isEmpty_iff_hasZeroObject`:
  Frobenius diagram shapes, `lim ≅ colim` criterion, equivalence invariance, and empty shapes.
- `CategoryTheory.ConnectedComponents.extendByZeroAt`,
  `CategoryTheory.ConnectedComponents.extendByZeroObj`,
  `CategoryTheory.ConnectedComponents.extendByZero`,
  `CategoryTheory.IsFrobeniusCategory.of_connectedComponents`,
  `CategoryTheory.IsFrobeniusCategory.discrete_connectedComponents`,
  `CategoryTheory.IsFrobeniusCategory.component_of_hasZeroObject`,
  `CategoryTheory.isFrobeniusCategory_iff_connectedComponents`:
  connected-component decomposition of Frobenius diagram shapes.

## References

* Alexandru Chirvasitu, *When is the diagonal functor Frobenius?*, arXiv:0902.4012 (2009)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace CategoryTheory

open Category _root_.CategoryTheory.Functor Limits

/-! ### 1. Frobenius functors -/

section FrobeniusFunctors
universe v₁ v₂ v₃ u₁ u₂ u₃
namespace Functor

/-- A functor `F : C ⥤ D` is a *Frobenius functor* if there exists `G : D ⥤ C` that is
simultaneously left adjoint and right adjoint to `F`. -/
class IsFrobenius {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : Prop where
  /-- Existence of a simultaneous left and right adjoint `G : D ⥤ C` to `F`. -/
  exists_adjoint : ∃ G : D ⥤ C, Nonempty (G ⊣ F) ∧ Nonempty (F ⊣ G)

@[simp, grind =]
theorem isFrobenius_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) : F.IsFrobenius ↔ ∃ G : D ⥤ C, Nonempty (G ⊣ F) ∧ Nonempty (F ⊣ G) :=
  ⟨fun h ↦ h.exists_adjoint, fun h ↦ ⟨h⟩⟩

/-- Every Frobenius functor is a right adjoint, and therefore preserves all limits. -/
instance (priority := 100) isRightAdjoint_of_isFrobenius {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsFrobenius] : F.IsRightAdjoint :=
  let ⟨G, ⟨adjGF⟩, _⟩ := IsFrobenius.exists_adjoint (F := F); ⟨G, ⟨adjGF⟩⟩

/-- Every Frobenius functor is a left adjoint, and therefore preserves all colimits. -/
instance (priority := 100) isLeftAdjoint_of_isFrobenius {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsFrobenius] : F.IsLeftAdjoint :=
  let ⟨G, _, ⟨adjFG⟩⟩ := IsFrobenius.exists_adjoint (F := F); ⟨G, ⟨adjFG⟩⟩

/-- Given `adjL : L ⊣ F` and `adjR : F ⊣ R`, `F` is Frobenius iff `Nonempty (L ≅ R)`. -/
theorem isFrobenius_iff_nonempty_iso {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F : C ⥤ D} {L R : D ⥤ C} (adjL : L ⊣ F) (adjR : F ⊣ R) :
    F.IsFrobenius ↔ Nonempty (L ≅ R) := by
  refine ⟨fun h ↦ ?_, fun ⟨e⟩ ↦ ⟨⟨R, ⟨adjL.ofNatIsoLeft e⟩, ⟨adjR⟩⟩⟩⟩
  obtain ⟨G, ⟨adjGF⟩, ⟨adjFG⟩⟩ := h.exists_adjoint
  exact ⟨adjL.leftAdjointUniq adjGF ≪≫ adjFG.rightAdjointUniq adjR⟩

/-- Symmetric form of `CategoryTheory.Functor.isFrobenius_iff_nonempty_iso` testing `R ≅ L`. -/
theorem isFrobenius_iff_nonempty_iso' {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {F : C ⥤ D} {L R : D ⥤ C} (adjL : L ⊣ F) (adjR : F ⊣ R) :
    F.IsFrobenius ↔ Nonempty (R ≅ L) :=
  (isFrobenius_iff_nonempty_iso adjL adjR).trans ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- The identity functor on any category is Frobenius. -/
instance isFrobenius_id (C : Type u₁) [Category.{v₁} C] : (𝟭 C).IsFrobenius :=
  ⟨⟨𝟭 C, ⟨Adjunction.id⟩, ⟨Adjunction.id⟩⟩⟩

/-- Frobenius functors are closed under composition. -/
theorem IsFrobenius.comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.IsFrobenius) (hG : G.IsFrobenius) : (F ⋙ G).IsFrobenius := by
  obtain ⟨F', ⟨adjF'F⟩, ⟨adjFF'⟩⟩ := hF.exists_adjoint
  obtain ⟨G', ⟨adjG'G⟩, ⟨adjGG'⟩⟩ := hG.exists_adjoint
  exact ⟨⟨G' ⋙ F', ⟨adjG'G.comp adjF'F⟩, ⟨adjFF'.comp adjGG'⟩⟩⟩

/-- Typeclass instance witnessing composition closure of Frobenius functors. -/
instance isFrobenius_comp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (G : D ⥤ E)
    [hF : F.IsFrobenius] [hG : G.IsFrobenius] : (F ⋙ G).IsFrobenius :=
  hF.comp hG

/-- Every categorical equivalence is a Frobenius functor. -/
instance (priority := 100) isFrobenius_of_isEquivalence {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) [F.IsEquivalence] : F.IsFrobenius :=
  ⟨⟨F.inv, ⟨F.asEquivalence.symm.toAdjunction⟩, ⟨F.asEquivalence.toAdjunction⟩⟩⟩

/-- Transport `CategoryTheory.Functor.IsFrobenius` along a natural isomorphism of functors. -/
theorem isFrobenius_of_iso {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F F' : C ⥤ D} (e : F ≅ F') [hF : F.IsFrobenius] : F'.IsFrobenius := by
  obtain ⟨G, ⟨adjGF⟩, ⟨adjFG⟩⟩ := hF.exists_adjoint
  exact ⟨⟨G, ⟨adjGF.ofNatIsoRight e⟩, ⟨adjFG.ofNatIsoLeft e⟩⟩⟩

end Functor

/-- Naturally isomorphic functors are simultaneously Frobenius or non-Frobenius. -/
theorem NatIso.isFrobenius_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F F' : C ⥤ D} (e : F ≅ F') : F.IsFrobenius ↔ F'.IsFrobenius :=
  ⟨fun _ ↦ Functor.isFrobenius_of_iso e, fun _ ↦ Functor.isFrobenius_of_iso e.symm⟩

namespace Equivalence

/-- Precomposing with an equivalence of categories preserves and reflects `Functor.IsFrobenius`. -/
theorem isFrobenius_comp_left_iff {C' : Type u₃} [Category.{v₃} C'] {C : Type u₁}
    [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (e : C' ≌ C) (F : C ⥤ D) :
    (e.functor ⋙ F).IsFrobenius ↔ F.IsFrobenius :=
  ⟨fun h ↦ (NatIso.isFrobenius_iff ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso F ≪≫ Functor.leftUnitor F)).mp
      ((inferInstance : e.inverse.IsFrobenius).comp h),
   fun _ ↦ inferInstance⟩

/-- Postcomposing with an equivalence of categories preserves and reflects `Functor.IsFrobenius`. -/
theorem isFrobenius_comp_right_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] {D' : Type u₃} [Category.{v₃} D'] (F : C ⥤ D) (e : D ≌ D') :
    (F ⋙ e.functor).IsFrobenius ↔ F.IsFrobenius :=
  ⟨fun h ↦ (NatIso.isFrobenius_iff (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F e.unitIso.symm ≪≫ Functor.rightUnitor F)).mp
      (h.comp (inferInstance : e.inverse.IsFrobenius)),
   fun _ ↦ inferInstance⟩

end Equivalence
end FrobeniusFunctors

/-! ### 2. Frobenius diagram shapes -/

section FrobeniusDiagramShapes
universe v v' v₁ v₂ u u' u₁ u₂

/-- An index category `I` is a *Frobenius diagram shape* in `C` (`IsFrobeniusCategory C I`) if the
constant-diagram functor `Functor.const I : C ⥤ I ⥤ C` is a Frobenius functor. -/
class IsFrobeniusCategory (C : Type u) [Category.{v} C] (I : Type u₁) [Category.{v₁} I] :
    Prop where
  /-- The diagonal functor `Functor.const I : C ⥤ I ⥤ C` is Frobenius. -/
  isFrobenius_const : (Functor.const I : C ⥤ I ⥤ C).IsFrobenius

@[simp, grind =]
theorem isFrobeniusCategory_iff (C : Type u) [Category.{v} C] (I : Type u₁) [Category.{v₁} I] :
    IsFrobeniusCategory C I ↔ (Functor.const I : C ⥤ I ⥤ C).IsFrobenius :=
  ⟨fun h ↦ h.isFrobenius_const, fun h ↦ ⟨h⟩⟩

/-- When `IsFrobeniusCategory C I` holds, `Functor.const I : C ⥤ I ⥤ C` is a Frobenius functor. -/
instance instIsFrobeniusConst (C : Type u) [Category.{v} C] (I : Type u₁) [Category.{v₁} I]
    [IsFrobeniusCategory C I] : (Functor.const I : C ⥤ I ⥤ C).IsFrobenius :=
  IsFrobeniusCategory.isFrobenius_const

/-- Every Frobenius diagram shape `I` in `C` admits `I`-shaped limits in `C`. -/
theorem IsFrobeniusCategory.hasLimitsOfShape {C : Type u} [Category.{v} C] {I : Type u₁}
    [Category.{v₁} I] [IsFrobeniusCategory C I] : HasLimitsOfShape I C :=
  hasLimitsOfShape_iff_isLeftAdjoint_const.mpr inferInstance

/-- Every Frobenius diagram shape `I` in `C` admits `I`-shaped colimits in `C`. -/
theorem IsFrobeniusCategory.hasColimitsOfShape {C : Type u} [Category.{v} C] {I : Type u₁}
    [Category.{v₁} I] [IsFrobeniusCategory C I] : HasColimitsOfShape I C :=
  hasColimitsOfShape_iff_isRightAdjoint_const.mpr inferInstance

/-- Under `(co)limit` existence, `IsFrobeniusCategory C I` holds iff `Nonempty (lim ≅ colim)`. -/
theorem isFrobeniusCategory_iff_nonempty_lim_iso_colim {C : Type u} [Category.{v} C]
    {I : Type u₁} [Category.{v₁} I] [HasLimitsOfShape I C] [HasColimitsOfShape I C] :
    IsFrobeniusCategory C I ↔ Nonempty ((lim : (I ⥤ C) ⥤ C) ≅ colim) :=
  (isFrobeniusCategory_iff C I).trans
    (Functor.isFrobenius_iff_nonempty_iso' colimConstAdj constLimAdj)

/-- Symmetric form of `CategoryTheory.isFrobeniusCategory_iff_nonempty_lim_iso_colim`. -/
theorem isFrobeniusCategory_iff_nonempty_colim_iso_lim {C : Type u} [Category.{v} C]
    {I : Type u₁} [Category.{v₁} I] [HasLimitsOfShape I C] [HasColimitsOfShape I C] :
    IsFrobeniusCategory C I ↔ Nonempty ((colim : (I ⥤ C) ⥤ C) ≅ lim) :=
  (isFrobeniusCategory_iff C I).trans
    (Functor.isFrobenius_iff_nonempty_iso colimConstAdj constLimAdj)

namespace Equivalence

/-- Equivalence of diagram categories preserves and reflects `IsFrobeniusCategory`. -/
theorem isFrobeniusCategory_congr_right {C : Type u} [Category.{v} C] {I : Type u₁}
    [Category.{v₁} I] {I' : Type u₂} [Category.{v₂} I'] (e : I ≌ I') :
    IsFrobeniusCategory C I ↔ IsFrobeniusCategory C I' := by
  rw [isFrobeniusCategory_iff, isFrobeniusCategory_iff]
  have iso : (Functor.const I : C ⥤ I ⥤ C) ⋙ e.congrLeft.functor ≅ Functor.const I' :=
    NatIso.ofComponents (fun X ↦ NatIso.ofComponents fun _ ↦ Iso.refl X)
  rw [← NatIso.isFrobenius_iff iso]
  exact (e.congrLeft.isFrobenius_comp_right_iff (Functor.const I)).symm

/-- Equivalence of target categories preserves and reflects `IsFrobeniusCategory`. -/
theorem isFrobeniusCategory_congr_left {C : Type u} [Category.{v} C] {C' : Type u'}
    [Category.{v'} C'] {I : Type u₁} [Category.{v₁} I] (e : C ≌ C') :
    IsFrobeniusCategory C I ↔ IsFrobeniusCategory C' I := by
  rw [isFrobeniusCategory_iff, isFrobeniusCategory_iff]
  have iso : (Functor.const I : C ⥤ I ⥤ C) ⋙ e.congrRight.functor ≅
      e.functor ⋙ Functor.const I :=
    NatIso.ofComponents (fun X ↦ NatIso.ofComponents fun _ ↦ Iso.refl (e.functor.obj X))
  rw [← e.isFrobenius_comp_left_iff (Functor.const I), ← NatIso.isFrobenius_iff iso]
  exact (e.congrRight.isFrobenius_comp_right_iff (Functor.const I)).symm

end Equivalence

private noncomputable def isTerminalLimitOfIsEmpty {C : Type u} [Category.{v} C] {I : Type u₁}
    [Category.{v₁} I] [IsEmpty I] (F : I ⥤ C) [HasLimit F] : IsTerminal (limit F) :=
  IsTerminal.ofUniqueHom (fun X ↦ limit.lift F ⟨X, ⟨isEmptyElim, isEmptyElim⟩⟩)
    (fun _ _ ↦ limit.hom_ext isEmptyElim)

private noncomputable def isInitialColimitOfIsEmpty {C : Type u} [Category.{v} C] {I : Type u₁}
    [Category.{v₁} I] [IsEmpty I] (F : I ⥤ C) [HasColimit F] : IsInitial (colimit F) :=
  IsInitial.ofUniqueHom (fun X ↦ colimit.desc F ⟨X, ⟨isEmptyElim, isEmptyElim⟩⟩)
    (fun _ _ ↦ colimit.hom_ext isEmptyElim)

/-- For an empty index category `I` whose limits and colimits exist in `C`, `I` is a Frobenius
diagram shape in `C` if and only if `C` admits a zero object. -/
theorem isFrobeniusCategory_of_isEmpty_iff_hasZeroObject {C : Type u} [Category.{v} C]
    {I : Type u₁} [Category.{v₁} I] [IsEmpty I] [HasLimitsOfShape I C]
    [HasColimitsOfShape I C] : IsFrobeniusCategory C I ↔ HasZeroObject C := by
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hZ ↦ ?_⟩
  · let F₀ : I ⥤ C :=
      { obj := isEmptyElim, map := fun {X} ↦ isEmptyElim X
        map_id := isEmptyElim, map_comp := fun {X} ↦ isEmptyElim X }
    have hTerm : IsTerminal (limit F₀) := isTerminalLimitOfIsEmpty F₀
    have hInit : IsInitial (limit F₀) := (isInitialColimitOfIsEmpty F₀).ofIso (e.app F₀).symm
    exact ⟨⟨limit F₀, ⟨fun Y ↦ ⟨⟨⟨hInit.to Y⟩, fun f ↦ hInit.hom_ext f _⟩⟩,
      fun Y ↦ ⟨⟨⟨hTerm.from Y⟩, fun f ↦ hTerm.hom_ext f _⟩⟩⟩⟩⟩
  · have hZero : IsZero hZ.zero.choose := hZ.zero.choose_spec
    have hZeroLim (F : I ⥤ C) : IsZero (limit F) :=
      hZero.of_iso ((isTerminalLimitOfIsEmpty F).uniqueUpToIso hZero.isTerminal)
    have hIso (F : I ⥤ C) : limit F ≅ colimit F :=
      (isTerminalLimitOfIsEmpty F).uniqueUpToIso hZero.isTerminal ≪≫
        hZero.isInitial.uniqueUpToIso (isInitialColimitOfIsEmpty F)
    exact ⟨NatIso.ofComponents hIso fun {F _} _ ↦ (hZeroLim F).eq_of_src _ _⟩

end FrobeniusDiagramShapes

/-! ### 3. Connected-component decomposition -/

section ConnectedComponentDecomposition
universe v u

section SigmaDecomposition
variable {C : Type u} [Category.{v} C] [HasLimits C] [HasColimits C]
  {J : Type v} {K : J → Type v} [∀ j, SmallCategory (K j)]

@[simps, implicit_reducible]
private noncomputable def sigmaFiberLimFunctor : ((Σ j : J, K j) ⥤ C) ⥤ (Discrete J ⥤ C) where
  obj F :=
    { obj := fun p ↦ limit (Sigma.incl p.as ⋙ F)
      map := fun {_ _} f ↦
        eqToHom (congrArg (fun j ↦ limit (Sigma.incl j ⋙ F)) (Discrete.eq_of_hom f)) }
  map α := Discrete.natTrans fun p ↦ limMap (Functor.whiskerLeft (Sigma.incl p.as) α)
  map_id F := by
    ext ⟨j⟩ x; dsimp [-Sigma.incl_obj]
    rw [id_comp, limMap_π]; dsimp [-Sigma.incl_obj]; exact comp_id _
  map_comp α β := by
    ext ⟨j⟩ x; dsimp [-Sigma.incl_obj]
    rw [limMap_π, assoc, limMap_π, ← assoc (limMap _), limMap_π]
    dsimp [-Sigma.incl_obj]; exact (assoc _ _ _).symm

@[simps, implicit_reducible]
private noncomputable def sigmaFiberColimFunctor : ((Σ j : J, K j) ⥤ C) ⥤ (Discrete J ⥤ C) where
  obj F :=
    { obj := fun p ↦ colimit (Sigma.incl p.as ⋙ F)
      map := fun {_ _} f ↦
        eqToHom (congrArg (fun j ↦ colimit (Sigma.incl j ⋙ F)) (Discrete.eq_of_hom f)) }
  map α := Discrete.natTrans fun p ↦ colimMap (Functor.whiskerLeft (Sigma.incl p.as) α)
  map_id F := by
    ext ⟨j⟩ x; dsimp [-Sigma.incl_obj]
    rw [comp_id, ι_colimMap]; dsimp [-Sigma.incl_obj]; exact id_comp _
  map_comp α β := by
    ext ⟨j⟩ x; dsimp [-Sigma.incl_obj]
    rw [ι_colimMap, ι_colimMap_assoc, ι_colimMap]; dsimp [-Sigma.incl_obj]; exact assoc _ _ _

@[simps, implicit_reducible]
private noncomputable def sigmaLimCone (F : (Σ j : J, K j) ⥤ C) : Cone F where
  pt := limit (sigmaFiberLimFunctor.obj F)
  π :=
    { app := fun p ↦
        limit.π (sigmaFiberLimFunctor.obj F) ⟨p.1⟩ ≫
          limit.π (Sigma.incl p.1 ⋙ F) p.2 ≫
          eqToHom (congrArg F.obj (Sigma.incl_obj p.2))
      naturality := fun {_ _} h ↦ by
        rcases h with @⟨j, x, w, f⟩
        have hmap : F.map (Sigma.SigmaHom.mk f) =
            eqToHom (congrArg F.obj (Sigma.incl_obj x)).symm ≫
              (Sigma.incl j ⋙ F).map f ≫
              eqToHom (congrArg F.obj (Sigma.incl_obj w)) := by
          erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]; rfl
        dsimp [-Sigma.incl_obj]
        rw [id_comp, hmap]
        simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
        rw [← assoc (limit.π (Sigma.incl j ⋙ F) x), limit.w (Sigma.incl j ⋙ F) f] }

private noncomputable def sigmaLimIso :
    (lim : ((Σ j : J, K j) ⥤ C) ⥤ C) ≅ sigmaFiberLimFunctor ⋙ lim :=
  NatIso.ofComponents
    (fun F ↦
      let cF : Cone (sigmaFiberLimFunctor.obj F) :=
        { pt := limit F
          π := Discrete.natTrans fun p ↦
            limit.lift (Sigma.incl p.as ⋙ F) ((limit.cone F).whisker (Sigma.incl p.as)) }
      { hom := limit.lift (sigmaFiberLimFunctor.obj F) cF
        inv := limit.lift F (sigmaLimCone F)
        hom_inv_id := by
          apply limit.hom_ext; rintro ⟨j, x⟩
          dsimp [-Sigma.incl_obj]
          rw [id_comp, assoc, limit.lift_π, sigmaLimCone_π_app, ← assoc, limit.lift_π cF ⟨j⟩]
          dsimp [-Sigma.incl_obj, cF]
          rw [← assoc, limit.lift_π ((limit.cone F).whisker (Sigma.incl j)) x]
          erw [eqToHom_refl, comp_id]; rfl
        inv_hom_id := by
          dsimp [-Sigma.incl_obj]
          apply limit.hom_ext; rintro ⟨j⟩; dsimp [-Sigma.incl_obj]; apply limit.hom_ext; intro x
          rw [id_comp]; simp only [assoc]
          rw [← assoc (limit.lift _ cF) (limit.π _ ⟨j⟩), limit.lift_π cF ⟨j⟩]
          dsimp [-Sigma.incl_obj, cF]
          rw [limit.lift_π]; dsimp [-Sigma.incl_obj]
          rw [limit.lift_π (sigmaLimCone F) ((Sigma.incl j).obj x)]
          dsimp [-Sigma.incl_obj, sigmaLimCone]
          erw [eqToHom_refl, comp_id]; rfl })
    (fun {F₁ F₂} α ↦ by
      dsimp [-Sigma.incl_obj]
      apply limit.hom_ext; rintro ⟨j⟩; dsimp [-Sigma.incl_obj]; apply limit.hom_ext; intro x
      simp only [assoc]
      rw [limit.lift_π_assoc, limMap_π_assoc]
      dsimp [-Sigma.incl_obj]
      rw [limit.lift_π, limMap_π, limit.lift_π_assoc]
      dsimp [-Sigma.incl_obj]
      rw [limit.lift_π_assoc]
      dsimp [-Sigma.incl_obj]
      rw [limMap_π])

@[simps, implicit_reducible]
private noncomputable def sigmaColimCocone (F : (Σ j : J, K j) ⥤ C) : Cocone F where
  pt := colimit (sigmaFiberColimFunctor.obj F)
  ι :=
    { app := fun p ↦
        eqToHom (congrArg F.obj (Sigma.incl_obj p.2)).symm ≫
          colimit.ι (Sigma.incl p.1 ⋙ F) p.2 ≫
          colimit.ι (sigmaFiberColimFunctor.obj F) ⟨p.1⟩
      naturality := fun {_ _} h ↦ by
        rcases h with @⟨j, x, w, f⟩
        have hmap : F.map (Sigma.SigmaHom.mk f) =
            eqToHom (congrArg F.obj (Sigma.incl_obj x)).symm ≫
              (Sigma.incl j ⋙ F).map f ≫
              eqToHom (congrArg F.obj (Sigma.incl_obj w)) := by
          erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]; rfl
        dsimp [-Sigma.incl_obj]
        rw [comp_id, hmap]
        simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
        rw [colimit.w_assoc (Sigma.incl j ⋙ F) f] }

private noncomputable def sigmaColimIso :
    (colim : ((Σ j : J, K j) ⥤ C) ⥤ C) ≅ sigmaFiberColimFunctor ⋙ colim :=
  NatIso.ofComponents
    (fun F ↦
      let cF : Cocone (sigmaFiberColimFunctor.obj F) :=
        { pt := colimit F
          ι := Discrete.natTrans fun p ↦
            colimit.desc (Sigma.incl p.as ⋙ F) ((colimit.cocone F).whisker (Sigma.incl p.as)) }
      { hom := colimit.desc F (sigmaColimCocone F)
        inv := colimit.desc (sigmaFiberColimFunctor.obj F) cF
        hom_inv_id := by
          apply colimit.hom_ext; rintro ⟨j, x⟩
          dsimp [-Sigma.incl_obj]
          rw [comp_id, colimit.ι_desc_assoc, sigmaColimCocone_ι_app, assoc, assoc,
            colimit.ι_desc cF ⟨j⟩]
          dsimp [-Sigma.incl_obj, cF]
          rw [colimit.ι_desc ((colimit.cocone F).whisker (Sigma.incl j)) x]
          erw [eqToHom_refl, id_comp]; rfl
        inv_hom_id := by
          dsimp [-Sigma.incl_obj]
          apply colimit.hom_ext; rintro ⟨j⟩; dsimp [-Sigma.incl_obj]; apply colimit.hom_ext; intro x
          rw [comp_id, colimit.ι_desc_assoc cF ⟨j⟩]
          dsimp [-Sigma.incl_obj, cF]
          rw [colimit.ι_desc_assoc]
          dsimp [-Sigma.incl_obj]
          rw [colimit.ι_desc (sigmaColimCocone F) ((Sigma.incl j).obj x)]
          dsimp [-Sigma.incl_obj, sigmaColimCocone]
          erw [eqToHom_refl, id_comp]; rfl })
    (fun {F₁ F₂} α ↦ by
      apply colimit.hom_ext; rintro ⟨j, x⟩
      have happ : α.app ⟨j, x⟩ =
          eqToHom (congrArg F₁.obj (Sigma.incl_obj x)).symm ≫
            (Functor.whiskerLeft (Sigma.incl j) α).app x ≫
            eqToHom (congrArg F₂.obj (Sigma.incl_obj x)) := by
        erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]; rfl
      dsimp [-Sigma.incl_obj]
      rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc, sigmaColimCocone_ι_app,
        sigmaColimCocone_ι_app, happ]
      simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
      rw [ι_colimMap]
      dsimp [-Sigma.incl_obj]
      rw [ι_colimMap_assoc]; rfl)

end SigmaDecomposition

namespace ConnectedComponents
open scoped ZeroObject
variable {C : Type u} [Category.{v} C] [HasZeroObject C] {I : Type v} [SmallCategory I]

@[simp]
private lemma homMk_hom {P : ObjectProperty I} {x y : P.FullSubcategory} (g : x ⟶ y) :
    ObjectProperty.homMk (X := x) (Y := y) g.hom = g :=
  rfl

/-- Value of the extension-by-zero diagram on `Decomposed I` at an object `x`. -/
noncomputable def extendByZeroAt (k : ConnectedComponents I) (H : k.Component ⥤ C)
    (x : Decomposed I) : C :=
  @dite _ (x.1 = k) (Classical.propDecidable _)
    (fun h ↦ H.obj ⟨x.2.obj, h ▸ x.2.property⟩) (fun _ ↦ (0 : C))

/-- On component `k`, `extendByZeroAt k H x` evaluates to `H.obj`. -/
lemma extendByZeroAt_eq_of_eq (k : ConnectedComponents I) (H : k.Component ⥤ C)
    (x : Decomposed I) (h : x.1 = k) :
    extendByZeroAt k H x = H.obj ⟨x.2.obj, h ▸ x.2.property⟩ :=
  dite_eq_left h

/-- Off component `k`, `extendByZeroAt k H x` evaluates to `0 : C`. -/
lemma extendByZeroAt_eq_of_ne (k : ConnectedComponents I) (H : k.Component ⥤ C)
    (x : Decomposed I) (h : x.1 ≠ k) : extendByZeroAt k H x = 0 :=
  dite_eq_right h

@[simp, grind =]
lemma extendByZeroAt_same (k : ConnectedComponents I) (H : k.Component ⥤ C) (x : k.Component) :
    extendByZeroAt k H ⟨k, x⟩ = H.obj x :=
  dite_eq_left rfl

/-- Extension-by-zero diagram on `Decomposed I` placing `H : k.Component ⥤ C` on component `k`
and `0 : C` on every other component `j ≠ k`. -/
@[implicit_reducible]
noncomputable def extendByZeroObj (k : ConnectedComponents I) (H : k.Component ⥤ C) :
    Decomposed I ⥤ C where
  obj := extendByZeroAt k H
  map {_ _} f :=
    match f with
    | @Sigma.SigmaHom.mk _ _ _ j a b g =>
      @dite _ (j = k) (Classical.propDecidable _)
        (fun h ↦ eqToHom (extendByZeroAt_eq_of_eq k H ⟨j, a⟩ h) ≫
          H.map (ObjectProperty.homMk (X := ⟨a.obj, h ▸ a.property⟩)
            (Y := ⟨b.obj, h ▸ b.property⟩) g.hom) ≫
          eqToHom (extendByZeroAt_eq_of_eq k H ⟨j, b⟩ h).symm)
        (fun h ↦ eqToHom (extendByZeroAt_eq_of_ne k H ⟨j, a⟩ h) ≫ 𝟙 (0 : C) ≫
          eqToHom (extendByZeroAt_eq_of_ne k H ⟨j, b⟩ h).symm)
  map_id := fun ⟨j, a⟩ ↦ by
    classical
    change dite (j = k) _ _ = 𝟙 _
    by_cases h : j = k
    · subst h; rw [dite_eq_left (rfl : j = j), homMk_hom, H.map_id, id_comp, eqToHom_trans,
        eqToHom_refl]
    · rw [dite_eq_right h, id_comp, eqToHom_trans, eqToHom_refl]
  map_comp := fun {x y z} f g ↦ by
    classical
    rcases f with @⟨j, a, b, f₁⟩; rcases g with @⟨_, _, c, g₁⟩
    change dite (j = k) _ _ = dite (j = k) _ _ ≫ dite (j = k) _ _
    by_cases h : j = k
    · subst h
      rw [dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j),
        homMk_hom (f₁ ≫ g₁), homMk_hom f₁, homMk_hom g₁, H.map_comp]
      simp
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]; simp

@[simp, grind =]
lemma extendByZeroObj_obj (k : ConnectedComponents I) (H : k.Component ⥤ C) (x : Decomposed I) :
    (extendByZeroObj k H).obj x = extendByZeroAt k H x :=
  rfl

/-- Extension-by-zero functor `(k.Component ⥤ C) ⥤ (Decomposed I ⥤ C)` extending diagrams on
`k.Component` by `0 : C` outside `k`. -/
@[implicit_reducible]
noncomputable def extendByZero (k : ConnectedComponents I) :
    (k.Component ⥤ C) ⥤ (Decomposed I ⥤ C) where
  obj H := extendByZeroObj k H
  map {H₁ H₂} α :=
    { app := fun x ↦ @dite _ (x.1 = k) (Classical.propDecidable _)
        (fun h ↦ eqToHom (extendByZeroAt_eq_of_eq k H₁ x h) ≫
          α.app ⟨x.2.obj, h ▸ x.2.property⟩ ≫
          eqToHom (extendByZeroAt_eq_of_eq k H₂ x h).symm)
        (fun h ↦ eqToHom (extendByZeroAt_eq_of_ne k H₁ x h) ≫ 𝟙 (0 : C) ≫
          eqToHom (extendByZeroAt_eq_of_ne k H₂ x h).symm)
      naturality := fun {_ _} f ↦ by
        rcases f with @⟨j, a, b, g⟩
        dsimp [extendByZeroObj]
        by_cases h : j = k
        · subst h
          rw [dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j),
            dite_eq_left (rfl : j = j), homMk_hom]
          simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp]
          rw [← assoc (H₁.map g), α.naturality g, assoc]
        · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, dite_eq_right h]; simp }
  map_id _ := by
    ext ⟨j, a⟩; dsimp
    by_cases h : j = k
    · subst h; rw [dite_eq_left (rfl : j = j)]; simp
    · rw [dite_eq_right h]; simp
  map_comp _ _ := by
    ext ⟨j, a⟩; dsimp
    by_cases h : j = k
    · subst h
      rw [dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j)]; simp
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h]; simp

/-- Definitional formula for `CategoryTheory.ConnectedComponents.extendByZero` on objects. -/
lemma extendByZero_def (k : ConnectedComponents I) (H : k.Component ⥤ C) :
    (extendByZero k).obj H = extendByZeroObj k H :=
  rfl

@[simp, grind =]
lemma extendByZero_obj_obj (k : ConnectedComponents I) (H : k.Component ⥤ C) (x : Decomposed I) :
    ((extendByZero k).obj H).obj x = extendByZeroAt k H x :=
  rfl

private lemma isZero_extendByZero_of_ne (k : ConnectedComponents I) (H : k.Component ⥤ C)
    {j : ConnectedComponents I} (h : j ≠ k) (x : j.Component) :
    IsZero (((extendByZero k).obj H).obj ⟨j, x⟩) :=
  (isZero_zero C).of_iso (eqToIso (extendByZeroAt_eq_of_ne k H ⟨j, x⟩ h))

@[simps!, implicit_reducible]
private noncomputable def inclExtendByZeroIso (k : ConnectedComponents I) (H : k.Component ⥤ C) :
    Sigma.incl k ⋙ (extendByZero k).obj H ≅ H :=
  NatIso.ofComponents
    (fun x ↦ eqToIso (congrArg ((extendByZero k).obj H).obj (Sigma.incl_obj x)) ≪≫
      eqToIso (extendByZeroAt_same k H x))
    (fun {x y} f ↦ by
      rw [Functor.comp_map, Sigma.incl_map]
      dsimp [-Sigma.incl_obj, extendByZero, extendByZeroObj]
      rw [dite_eq_left (rfl : k = k)]
      erw [assoc, assoc, eqToHom_refl, id_comp, eqToHom_trans, eqToHom_refl, comp_id,
        eqToHom_refl, id_comp])

@[simps, implicit_reducible]
private noncomputable def extendByZeroLimCone [HasLimits C] (k : ConnectedComponents I)
    (H : k.Component ⥤ C) : Cone ((extendByZero k).obj H) where
  pt := limit H
  π :=
    { app := fun p ↦ @dite _ (p.1 = k) (Classical.propDecidable _)
        (fun h ↦ limit.π H ⟨p.2.obj, h ▸ p.2.property⟩ ≫
          eqToHom (extendByZeroAt_eq_of_eq k H p h).symm)
        (fun h ↦ (isZero_extendByZero_of_ne k H h p.2).from_ (limit H))
      naturality := fun {_ _} f ↦ by
        rcases f with @⟨j, x, w, g⟩
        dsimp [extendByZero, extendByZeroObj]
        by_cases h : j = k
        · subst h
          rw [id_comp, dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j),
            dite_eq_left (rfl : j = j), homMk_hom, assoc, eqToHom_trans_assoc,
            eqToHom_refl, id_comp, ← assoc, limit.w H g]
        · exact (isZero_extendByZero_of_ne k H h w).eq_of_tgt _ _ }

private noncomputable def extendByZeroCompLimIso [HasLimits C] (k : ConnectedComponents I) :
    extendByZero (C := C) k ⋙ lim ≅ lim :=
  NatIso.ofComponents
    (fun H ↦
      let cH : Cone H :=
        { pt := limit ((extendByZero k).obj H)
          π := ((limit.cone ((extendByZero k).obj H)).whisker (Sigma.incl k)).π ≫
            (inclExtendByZeroIso k H).hom }
      { hom := limit.lift H cH
        inv := limit.lift ((extendByZero k).obj H) (extendByZeroLimCone k H)
        hom_inv_id := by
          apply limit.hom_ext; rintro ⟨j, x⟩
          dsimp [-Sigma.incl_obj]
          by_cases h : j = k
          · subst h
            rw [id_comp, assoc, limit.lift_π, extendByZeroLimCone_π_app]
            dsimp [-Sigma.incl_obj]
            rw [dite_eq_left (rfl : j = j), ← assoc, limit.lift_π]
            dsimp [-Sigma.incl_obj, cH]
            rw [inclExtendByZeroIso_hom_app]
            erw [eqToIso.hom, eqToHom_refl, id_comp, assoc, eqToHom_trans, eqToHom_refl, comp_id]
            rfl
          · exact (isZero_extendByZero_of_ne k H h x).eq_of_tgt _ _
        inv_hom_id := by
          apply limit.hom_ext; intro x; dsimp [-Sigma.incl_obj]
          rw [id_comp, assoc, limit.lift_π]; dsimp [-Sigma.incl_obj, cH]
          rw [← assoc, limit.lift_π (extendByZeroLimCone k H) ((Sigma.incl k).obj x),
            inclExtendByZeroIso_hom_app, extendByZeroLimCone_π_app]
          erw [dite_eq_left (rfl : k = k), eqToIso.hom, eqToHom_refl, id_comp, assoc,
            eqToHom_trans, eqToHom_refl, comp_id]
          rfl })
    (fun {H₁ H₂} α ↦ by
      apply limit.hom_ext; intro x; dsimp [-Sigma.incl_obj]
      rw [assoc, limit.lift_π, assoc, limMap_π, limit.lift_π_assoc]
      dsimp [-Sigma.incl_obj]
      rw [← assoc, limMap_π _ ((Sigma.incl k).obj x), inclExtendByZeroIso_hom_app,
        inclExtendByZeroIso_hom_app]
      dsimp [-Sigma.incl_obj, extendByZero]
      erw [dite_eq_left (rfl : k = k), eqToIso.hom, eqToIso.hom, assoc, assoc, assoc, assoc,
        eqToHom_refl, id_comp, eqToHom_trans, eqToHom_refl, comp_id, eqToHom_refl, id_comp]
      rfl)

@[simps, implicit_reducible]
private noncomputable def extendByZeroColimCocone [HasColimits C] (k : ConnectedComponents I)
    (H : k.Component ⥤ C) : Cocone ((extendByZero k).obj H) where
  pt := colimit H
  ι :=
    { app := fun p ↦ @dite _ (p.1 = k) (Classical.propDecidable _)
        (fun h ↦ eqToHom (extendByZeroAt_eq_of_eq k H p h) ≫
          colimit.ι H ⟨p.2.obj, h ▸ p.2.property⟩)
        (fun h ↦ (isZero_extendByZero_of_ne k H h p.2).to_ (colimit H))
      naturality := fun {_ _} f ↦ by
        rcases f with @⟨j, x, w, g⟩
        dsimp [extendByZero, extendByZeroObj]
        by_cases h : j = k
        · subst h
          rw [comp_id, dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j),
            dite_eq_left (rfl : j = j), homMk_hom, assoc, assoc, eqToHom_trans_assoc,
            eqToHom_refl, id_comp, colimit.w H g]
        · exact (isZero_extendByZero_of_ne k H h x).eq_of_src _ _ }

private noncomputable def extendByZeroCompColimIso [HasColimits C] (k : ConnectedComponents I) :
    extendByZero (C := C) k ⋙ colim ≅ colim :=
  NatIso.ofComponents
    (fun H ↦
      let cH : Cocone H :=
        { pt := colimit ((extendByZero k).obj H)
          ι := (inclExtendByZeroIso k H).inv ≫
            ((colimit.cocone ((extendByZero k).obj H)).whisker (Sigma.incl k)).ι }
      { hom := colimit.desc ((extendByZero k).obj H) (extendByZeroColimCocone k H)
        inv := colimit.desc H cH
        hom_inv_id := by
          apply colimit.hom_ext; rintro ⟨j, x⟩
          dsimp [-Sigma.incl_obj]
          by_cases h : j = k
          · subst h
            rw [comp_id, colimit.ι_desc_assoc, extendByZeroColimCocone_ι_app]
            dsimp [-Sigma.incl_obj]
            rw [dite_eq_left (rfl : j = j), assoc, colimit.ι_desc]
            dsimp [-Sigma.incl_obj, cH]
            rw [inclExtendByZeroIso_inv_app]
            erw [eqToIso.inv, eqToHom_refl, comp_id, ← assoc, eqToHom_trans, eqToHom_refl, id_comp]
            rfl
          · exact (isZero_extendByZero_of_ne k H h x).eq_of_src _ _
        inv_hom_id := by
          apply colimit.hom_ext; intro x; dsimp [-Sigma.incl_obj]
          rw [comp_id, colimit.ι_desc_assoc]; dsimp [-Sigma.incl_obj, cH]
          rw [assoc, colimit.ι_desc (extendByZeroColimCocone k H) ((Sigma.incl k).obj x),
            inclExtendByZeroIso_inv_app, extendByZeroColimCocone_ι_app]
          erw [dite_eq_left (rfl : k = k), eqToIso.inv, eqToHom_refl, comp_id, ← assoc,
            eqToHom_trans, eqToHom_refl, id_comp]
          rfl })
    (fun {H₁ H₂} α ↦ by
      apply colimit.hom_ext; rintro ⟨j, x⟩; dsimp [-Sigma.incl_obj]
      by_cases h : j = k
      · subst h
        rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc,
          extendByZeroColimCocone_ι_app, extendByZeroColimCocone_ι_app]
        dsimp [extendByZero]
        rw [dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j), dite_eq_left (rfl : j = j)]
        simp [ι_colimMap]
      · exact (isZero_extendByZero_of_ne k _ h x).eq_of_src _ _)

end ConnectedComponents

@[simps, implicit_reducible]
private def discreteToDecomposed (I : Type v) [SmallCategory I] (C : Type u) [Category.{v} C] :
    (Discrete (ConnectedComponents I) ⥤ C) ⥤ (Decomposed I ⥤ C) where
  obj G :=
    { obj := fun p ↦ G.obj ⟨p.1⟩
      map := fun {_ _} f ↦
        match f with
        | @Sigma.SigmaHom.mk _ _ _ j _ _ _ => 𝟙 (G.obj ⟨j⟩)
      map_id := fun ⟨_, _⟩ ↦ rfl
      map_comp := fun {_ _ _} f g ↦ by
        rcases f with @⟨j, _, _, _⟩; rcases g with @⟨_, _, _, _⟩
        exact (id_comp (𝟙 (G.obj ⟨j⟩))).symm }
  map α :=
    { app := fun p ↦ α.app ⟨p.1⟩
      naturality := fun {_ _} f ↦ by
        rcases f with @⟨j, _, _, _⟩; dsimp; rw [id_comp, comp_id] }

private lemma constSigmaIncl_obj {I : Type v} [SmallCategory I] {C : Type u} [Category.{v} C]
    (G : Discrete (ConnectedComponents I) ⥤ C) (j : ConnectedComponents I) (x : j.Component) :
    (Sigma.incl j ⋙ (discreteToDecomposed I C).obj G).obj x = G.obj ⟨j⟩ :=
  rfl

private lemma constSigmaIncl_map {I : Type v} [SmallCategory I] {C : Type u} [Category.{v} C]
    (G : Discrete (ConnectedComponents I) ⥤ C) (j : ConnectedComponents I)
    {u w : j.Component} (f : u ⟶ w) :
    (Sigma.incl j ⋙ (discreteToDecomposed I C).obj G).map f =
      eqToHom (constSigmaIncl_obj G j u) ≫ eqToHom (constSigmaIncl_obj G j w).symm := by
  rw [eqToHom_trans]; erw [eqToHom_refl]; rfl

section DecompositionTheorems
variable {C : Type u} [Category.{v} C] [HasLimits C] [HasColimits C]
  {I : Type v} [SmallCategory I]

/-- If `Discrete (ConnectedComponents I)` and every connected component `j.Component` are Frobenius
diagram shapes in `C`, then `I` is a Frobenius diagram shape in `C`. -/
theorem IsFrobeniusCategory.of_connectedComponents
    (hJ : IsFrobeniusCategory C (Discrete (ConnectedComponents I)))
    (hComp : ∀ j : ConnectedComponents I, IsFrobeniusCategory C j.Component) :
    IsFrobeniusCategory C I := by
  rw [← (decomposedEquiv (J := I)).isFrobeniusCategory_congr_right,
    isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  obtain ⟨eJ⟩ := isFrobeniusCategory_iff_nonempty_lim_iso_colim.mp hJ
  let eComp (j : ConnectedComponents I) : (lim : (j.Component ⥤ C) ⥤ C) ≅ colim :=
    (isFrobeniusCategory_iff_nonempty_lim_iso_colim.mp (hComp j)).some
  have eFib : sigmaFiberLimFunctor (C := C) (K := ConnectedComponents.Component (J := I)) ≅
      sigmaFiberColimFunctor :=
    NatIso.ofComponents (fun F ↦ Discrete.natIso fun p ↦ (eComp p.as).app (Sigma.incl p.as ⋙ F))
      (fun α ↦ by ext ⟨j⟩; exact (eComp j).hom.naturality (Functor.whiskerLeft (Sigma.incl j) α))
  exact ⟨sigmaLimIso ≪≫ Functor.isoWhiskerRight eFib lim ≪≫
    Functor.isoWhiskerLeft sigmaFiberColimFunctor eJ ≪≫ sigmaColimIso.symm⟩

@[simps]
private noncomputable def constSigmaInclLimIso (G : Discrete (ConnectedComponents I) ⥤ C)
    (j : ConnectedComponents I) :
    G.obj ⟨j⟩ ≅ limit (Sigma.incl j ⋙ (discreteToDecomposed I C).obj G) :=
  let F := Sigma.incl j ⋙ (discreteToDecomposed I C).obj G
  let x₀ : j.Component := Classical.arbitrary j.Component
  { hom := limit.lift F
      { pt := G.obj ⟨j⟩
        π := { app := fun x ↦ eqToHom (constSigmaIncl_obj G j x).symm
               naturality := fun u w f ↦ by
                 dsimp [-Sigma.incl_obj]
                 rw [id_comp, constSigmaIncl_map G j f, eqToHom_trans_assoc, eqToHom_refl,
                   id_comp] } }
    inv := limit.π F x₀ ≫ eqToHom (constSigmaIncl_obj G j x₀)
    hom_inv_id := by
      rw [← assoc, limit.lift_π]; dsimp [-Sigma.incl_obj]; rw [eqToHom_trans, eqToHom_refl]
    inv_hom_id := by
      apply limit.hom_ext; intro x
      rw [assoc, assoc, limit.lift_π, id_comp]; dsimp [-Sigma.incl_obj]
      have hconst := constant_of_preserves_morphisms
        (fun y ↦ limit.π F y ≫ eqToHom (constSigmaIncl_obj G j y))
        (fun u w f ↦ by
          have hw := limit.w F f
          rw [constSigmaIncl_map G j f] at hw
          have h1 := congrArg (· ≫ eqToHom (constSigmaIncl_obj G j w)) hw
          simpa only [assoc, eqToHom_trans, eqToHom_refl, comp_id] using h1) x₀ x
      rw [← assoc, hconst, assoc, eqToHom_trans, eqToHom_refl, comp_id] }

@[simps]
private noncomputable def constSigmaInclColimIso (G : Discrete (ConnectedComponents I) ⥤ C)
    (j : ConnectedComponents I) :
    colimit (Sigma.incl j ⋙ (discreteToDecomposed I C).obj G) ≅ G.obj ⟨j⟩ :=
  let F := Sigma.incl j ⋙ (discreteToDecomposed I C).obj G
  let x₀ : j.Component := Classical.arbitrary j.Component
  { hom := colimit.desc F
      { pt := G.obj ⟨j⟩
        ι := { app := fun x ↦ eqToHom (constSigmaIncl_obj G j x)
               naturality := fun u w f ↦ by
                 dsimp [-Sigma.incl_obj]
                 rw [comp_id, constSigmaIncl_map G j f, assoc, eqToHom_trans, eqToHom_refl,
                   comp_id] } }
    inv := eqToHom (constSigmaIncl_obj G j x₀).symm ≫ colimit.ι F x₀
    hom_inv_id := by
      apply colimit.hom_ext; intro x
      rw [colimit.ι_desc_assoc, comp_id]; dsimp [-Sigma.incl_obj]
      have hconst := constant_of_preserves_morphisms
        (fun y ↦ eqToHom (constSigmaIncl_obj G j y).symm ≫ colimit.ι F y)
        (fun u w f ↦ by
          have hw := (colimit.w F f).symm
          rw [constSigmaIncl_map G j f] at hw
          have h1 := congrArg (eqToHom (constSigmaIncl_obj G j u).symm ≫ ·) hw
          simpa only [← assoc, eqToHom_trans, eqToHom_refl, id_comp] using h1) x₀ x
      rw [hconst, ← assoc, eqToHom_trans, eqToHom_refl, id_comp]
    inv_hom_id := by
      rw [assoc, colimit.ι_desc]; dsimp [-Sigma.incl_obj]; rw [eqToHom_trans, eqToHom_refl] }

/-- If `I` is a Frobenius diagram shape in a complete and cocomplete category `C`, then
`Discrete (ConnectedComponents I)` is also Frobenius in `C`. -/
theorem IsFrobeniusCategory.discrete_connectedComponents [IsFrobeniusCategory C I] :
    IsFrobeniusCategory C (Discrete (ConnectedComponents I)) := by
  have hDecomp : IsFrobeniusCategory C (Decomposed I) :=
    (decomposedEquiv (J := I)).isFrobeniusCategory_congr_right.mpr inferInstance
  obtain ⟨eDecomp⟩ := isFrobeniusCategory_iff_nonempty_lim_iso_colim.mp hDecomp
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  let P := discreteToDecomposed I C
  have ePLim : 𝟭 (Discrete (ConnectedComponents I) ⥤ C) ≅
      P ⋙ sigmaFiberLimFunctor (C := C) (K := ConnectedComponents.Component (J := I)) :=
    NatIso.ofComponents
      (fun G ↦
        { hom := Discrete.natTrans fun p ↦ (constSigmaInclLimIso G p.as).hom
          inv := Discrete.natTrans fun p ↦ (constSigmaInclLimIso G p.as).inv
          hom_inv_id := by ext p; exact (constSigmaInclLimIso G p.as).hom_inv_id
          inv_hom_id := by ext p; exact (constSigmaInclLimIso G p.as).inv_hom_id })
      (fun {G₁ G₂} α ↦ by
        ext ⟨j⟩; dsimp [-Sigma.incl_obj]; apply limit.hom_ext; intro x
        rw [constSigmaInclLimIso_hom, constSigmaInclLimIso_hom, assoc, limit.lift_π, assoc,
          limMap_π, limit.lift_π_assoc]
        dsimp [-Sigma.incl_obj]
        erw [eqToHom_refl, eqToHom_refl, comp_id, id_comp]; rfl)
  have ePColim : P ⋙ sigmaFiberColimFunctor (C := C)
      (K := ConnectedComponents.Component (J := I)) ≅
      𝟭 (Discrete (ConnectedComponents I) ⥤ C) :=
    NatIso.ofComponents
      (fun G ↦
        { hom := Discrete.natTrans fun p ↦ (constSigmaInclColimIso G p.as).hom
          inv := Discrete.natTrans fun p ↦ (constSigmaInclColimIso G p.as).inv
          hom_inv_id := by ext p; exact (constSigmaInclColimIso G p.as).hom_inv_id
          inv_hom_id := by ext p; exact (constSigmaInclColimIso G p.as).inv_hom_id })
      (fun {G₁ G₂} α ↦ by
        ext ⟨j⟩; dsimp [-Sigma.incl_obj]; apply colimit.hom_ext; intro x
        rw [constSigmaInclColimIso_hom, constSigmaInclColimIso_hom, ι_colimMap_assoc,
          colimit.ι_desc, colimit.ι_desc_assoc]
        dsimp [-Sigma.incl_obj]
        erw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]; rfl)
  exact ⟨(Functor.leftUnitor lim).symm ≪≫ Functor.isoWhiskerRight ePLim lim ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P sigmaLimIso.symm ≪≫
    Functor.isoWhiskerLeft P eDecomp ≪≫ Functor.isoWhiskerLeft P sigmaColimIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ePColim colim ≪≫
    Functor.leftUnitor colim⟩

/-- In a complete and cocomplete category `C` with a zero object, if `I` is a Frobenius diagram
shape in `C`, then every connected component `k.Component` is also Frobenius in `C`. -/
theorem IsFrobeniusCategory.component_of_hasZeroObject [HasZeroObject C] [IsFrobeniusCategory C I]
    (k : ConnectedComponents I) : IsFrobeniusCategory C k.Component := by
  have hDecomp : IsFrobeniusCategory C (Decomposed I) :=
    (decomposedEquiv (J := I)).isFrobeniusCategory_congr_right.mpr inferInstance
  obtain ⟨eDecomp⟩ := isFrobeniusCategory_iff_nonempty_lim_iso_colim.mp hDecomp
  rw [isFrobeniusCategory_iff_nonempty_lim_iso_colim]
  exact ⟨(ConnectedComponents.extendByZeroCompLimIso k).symm ≪≫
    Functor.isoWhiskerLeft (ConnectedComponents.extendByZero k) eDecomp ≪≫
    ConnectedComponents.extendByZeroCompColimIso k⟩

/-- In a complete and cocomplete category `C` with a zero object, a small category `I` is Frobenius
in `C` iff both `Discrete (ConnectedComponents I)` and all `j.Component` are Frobenius in `C`. -/
theorem isFrobeniusCategory_iff_connectedComponents [HasZeroObject C] :
    IsFrobeniusCategory C I ↔
      IsFrobeniusCategory C (Discrete (ConnectedComponents I)) ∧
        ∀ j : ConnectedComponents I, IsFrobeniusCategory C j.Component :=
  ⟨fun _ ↦ ⟨IsFrobeniusCategory.discrete_connectedComponents,
      IsFrobeniusCategory.component_of_hasZeroObject⟩,
    fun ⟨hJ, hComp⟩ ↦ IsFrobeniusCategory.of_connectedComponents hJ hComp⟩

end DecompositionTheorems
end ConnectedComponentDecomposition
end CategoryTheory
