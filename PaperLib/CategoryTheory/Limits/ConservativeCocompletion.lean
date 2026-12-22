/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Presentable.OrthogonalReflection

import PaperLib.CategoryTheory.Functor.Dense
import PaperLib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Free Conservative Cocompletions, Continuous Presheaves, and Kelly's Theorem 6.23

This module develops the general theory of free conservative cocompletions and continuous
presheaves:

1. **Free conservative cocompletions**: `CategoryTheory.Limits.IsFreeConservativeCocompletionFor`
   formalizes the universal property of a fully faithful, cocontinuous functor `I : C ⥤ D` into a
   cocomplete category `D` such that every cocontinuous functor `F : C ⥤ E` into a cocomplete
   category `E` extends essentially uniquely to a cocontinuous functor `D ⥤ E`. Any two free
   conservative cocompletions of `C` are canonically equivalent under `C`
   (`CategoryTheory.Limits.Equivalence.ofFreeConservativeCocompletion`).
2. **Continuous presheaves and the continuous Yoneda adjunction**: for a small category
   `C : Type u`, `CategoryTheory.Presheaf.IsContinuous C` is the object property on `Cᵒᵖ ⥤ Type u`
   of presheaves sending small colimit cocones in `C` to limit cones in `Type u`. Representables
   are continuous (`CategoryTheory.Presheaf.isContinuousOfSize_yonedaObj`), yielding the fully
   faithful, dense, cocontinuous functor `CategoryTheory.Presheaf.continuousYoneda C`. For every
   cocomplete category `E` (`Category.{u} E`) and cocontinuous `F : C ⥤ E`, the left Kan extension
   `(CategoryTheory.Presheaf.continuousYoneda C).leftKanExtension F` is unconditionally left
   adjoint to `CategoryTheory.Presheaf.continuousNerve F`
   (`CategoryTheory.Presheaf.continuousYonedaLeftKanAdjunction`).
3. **Kelly's Theorem 6.23 via orthogonal reflection**: for any `u`-small family `Φ` of colimit
   cocones in `C` (`CategoryTheory.Presheaf.ColimitCoconeFamily C`), the full subcategory
   `Φ.ContinuousPresheaf` of `Φ`-continuous presheaves coincides with the orthogonality class of
   `Φ.localMorphisms`
   (`CategoryTheory.Presheaf.ColimitCoconeFamily.localMorphisms_isLocal_eq_isContinuous`), so
   orthogonal reflection establishes reflectivity
   (`CategoryTheory.Presheaf.ColimitCoconeFamily.isRightAdjoint_inclusion`), cocompleteness
   (`CategoryTheory.Presheaf.ColimitCoconeFamily.hasColimits`), and the universal `Φ`-cocontinuous
   extension property (`CategoryTheory.Presheaf.ColimitCoconeFamily.leftKanExtensionAdjunction`).
   When a `u`-small family generates `CategoryTheory.Presheaf.IsContinuous C`,
   `CategoryTheory.Presheaf.ContinuousPresheaf C` is reflective, cocomplete, and the free
   conservative cocompletion of `C`.
4. **Concrete witnesses on `Fin 3`**: the constant `PUnit` presheaf is continuous with respect to
   `0 ⊔ 1 = 1` in `Fin 3`, whereas the constant `Bool` presheaf fails continuity.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `CategoryTheory.Functor.IsCocontinuousExtension`: predicate expressing that `G : D ⥤ E`
  preserves small colimits and satisfies `I ⋙ G ≅ F`.
- `CategoryTheory.Limits.IsFreeConservativeCocompletionFor`,
  `CategoryTheory.Limits.Equivalence.ofCompIso`: free conservative cocompletion predicate and
  equivalence constructor from mutually inverse functor compositions.
- `CategoryTheory.Presheaf.IsContinuousOfSize`, `CategoryTheory.Presheaf.IsContinuous`,
  `CategoryTheory.Presheaf.ContinuousPresheaf`, `CategoryTheory.Presheaf.continuousYoneda`,
  `CategoryTheory.Presheaf.continuousNerve`,
  `CategoryTheory.Presheaf.continuousYonedaLeftKanHomEquiv`,
  `CategoryTheory.Presheaf.continuousYonedaLeftKanAdjunction`: continuous presheaves,
  continuous Yoneda embedding, and continuous restricted Yoneda nerve.
- `CategoryTheory.Presheaf.ColimitCoconeFamily`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.IsContinuous`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.ContinuousPresheaf`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.comparisonMorphism`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.localMorphisms`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.yoneda`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.nerve`: `u`-small colimit cocone families,
  associated comparison morphisms, and restricted Yoneda embeddings and nerves.

## Main results

- `CategoryTheory.Limits.Equivalence.ofFreeConservativeCocompletion`: essential uniqueness of free
  conservative cocompletions up to canonical equivalence under `C`.
- `CategoryTheory.Presheaf.isContinuousOfSize_yonedaObj`,
  `CategoryTheory.Presheaf.isContinuousOfSize_uliftYonedaObj`,
  `CategoryTheory.Presheaf.continuousYonedaLeftKanAdjunction`,
  `CategoryTheory.Presheaf.isFreeConservativeCocompletionFor_continuousYoneda`: continuity of
  representables, unconditional left Kan extension adjunction, and free conservative cocompletion
  under cocompleteness.
- `CategoryTheory.Presheaf.ColimitCoconeFamily.localMorphisms_isLocal_iff`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.localMorphisms_isLocal_eq_isContinuous`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.isRightAdjoint_inclusion`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.hasColimits`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.preservesColimit_yoneda`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.leftKanExtensionAdjunction`,
  `CategoryTheory.Presheaf.ColimitCoconeFamily.isFreeConservativeCocompletionFor_of_eq_isContinuous`
  (Kelly's Theorem 6.23 via orthogonal reflection).
- `CategoryTheory.Presheaf.isContinuous_const_punit_finThreeMax`,
  `CategoryTheory.Presheaf.not_isContinuous_const_bool_finThreeMax`: positive and negative
  continuity witnesses on `Fin 3`.

## References

* G. M. Kelly, *Basic concepts of enriched category theory*, London Mathematical Society Lecture
  Note Series 64, Cambridge University Press, 1982.
* J. Velebil and A. Kurz, *Equational presentations of functors and monads*, Mathematical
  Structures in Computer Science 21 (2011), 363–381.
* J. Adámek and J. Rosický, *Locally Presentable and Accessible Categories*, London Mathematical
  Society Lecture Note Series 189, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511600579.
* Calin Tataru, *Partial orders are the free conservative cocompletion of total orders*,
  arXiv:2404.12924 (2024) (source licensed under CC BY 4.0).

## Tags

category theory, limits, cocompletion, continuous presheaf, orthogonal reflection, Kan extension
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

section EquivalenceHelper

namespace CategoryTheory.Limits

/-- Construct an equivalence of categories `C ≌ D` with functor `F` from a pair of functors
`F : C ⥤ D` and `G : D ⥤ C` satisfying `F ⋙ G ≅ 𝟭 C` and `G ⋙ F ≅ 𝟭 D` (without requiring the
triangle identity beforehand). -/
@[expose] noncomputable def Equivalence.ofCompIso {C : Type*} [Category* C]
    {D : Type*} [Category* D] (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G ≅ 𝟭 C) (hGF : G ⋙ F ≅ 𝟭 D) : C ≌ D :=
  let _ : F.IsEquivalence := Functor.IsEquivalence.mk' G hFG.symm hGF
  F.asEquivalence

/-- The functor of `Equivalence.ofCompIso F G hFG hGF` is definitionally `F`. -/
@[simp]
theorem Equivalence.ofCompIso_functor {C : Type*} [Category* C]
    {D : Type*} [Category* D] (F : C ⥤ D) (G : D ⥤ C)
    (hFG : F ⋙ G ≅ 𝟭 C) (hGF : G ⋙ F ≅ 𝟭 D) :
    (Equivalence.ofCompIso F G hFG hGF).functor = F :=
  (rfl)

end CategoryTheory.Limits

end EquivalenceHelper

section FreeConservativeCocompletion

namespace CategoryTheory

namespace Functor

/-- A functor `G : D ⥤ E` is a `{w', w}`-cocontinuous extension of `F : C ⥤ E` along `I : C ⥤ D`
if `G` preserves colimits of size `{w', w}` and `I ⋙ G` is naturally isomorphic to `F`. -/
def IsCocontinuousExtension.{w', w, v₁, v₂, v₃, u₁, u₂, u₃}
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    (I : C ⥤ D) (F : C ⥤ E) (G : D ⥤ E) : Prop :=
  PreservesColimitsOfSize.{w', w} G ∧ Nonempty (I ⋙ G ≅ F)

/-- Definitional unfolding of `CategoryTheory.Functor.IsCocontinuousExtension`. -/
theorem isCocontinuousExtension_def.{w', w, v₁, v₂, v₃, u₁, u₂, u₃}
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    (I : C ⥤ D) (F : C ⥤ E) (G : D ⥤ E) :
    IsCocontinuousExtension.{w', w} I F G =
      (PreservesColimitsOfSize.{w', w} G ∧ Nonempty (I ⋙ G ≅ F)) :=
  (rfl)

/-- Characterization of `CategoryTheory.Functor.IsCocontinuousExtension`. -/
@[simp, grind =]
theorem isCocontinuousExtension_iff.{w', w, v₁, v₂, v₃, u₁, u₂, u₃}
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E]
    (I : C ⥤ D) (F : C ⥤ E) (G : D ⥤ E) :
    IsCocontinuousExtension.{w', w} I F G ↔
      (PreservesColimitsOfSize.{w', w} G ∧ Nonempty (I ⋙ G ≅ F)) :=
  Iff.rfl

end Functor

namespace Limits

/-- A functor `I : C ⥤ D` exhibits `D` as a free conservative `{w', w}`-cocompletion of `C` with
respect to target cocomplete categories in `Type u₃` (`[Category.{v₃} E]`) if:
1. `I` is fully faithful and preserves `{w', w}`-colimits;
2. `D` has `{w', w}`-colimits;
3. for every `{w', w}`-cocomplete `E : Type u₃` and `{w', w}`-cocontinuous `F : C ⥤ E`, there
   exists a `{w', w}`-cocontinuous extension `G : D ⥤ E` with `I ⋙ G ≅ F`, and any two such
   cocontinuous extensions are naturally isomorphic. -/
def IsFreeConservativeCocompletionFor.{w', w, v₃, u₃, v₁, v₂, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (I : C ⥤ D) : Prop :=
  I.Full ∧ I.Faithful ∧ PreservesColimitsOfSize.{w', w} I ∧ HasColimitsOfSize.{w', w} D ∧
    ∀ (E : Type u₃) [Category.{v₃} E] [HasColimitsOfSize.{w', w} E]
      (F : C ⥤ E) [PreservesColimitsOfSize.{w', w} F],
      (∃ G : D ⥤ E, Functor.IsCocontinuousExtension.{w', w} I F G) ∧
      ∀ (G₁ G₂ : D ⥤ E),
        Functor.IsCocontinuousExtension.{w', w} I F G₁ →
        Functor.IsCocontinuousExtension.{w', w} I F G₂ →
        Nonempty (G₁ ≅ G₂)

/-- Definitional unfolding of `CategoryTheory.Limits.IsFreeConservativeCocompletionFor`. -/
theorem isFreeConservativeCocompletionFor_def.{w', w, v₃, u₃, v₁, v₂, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (I : C ⥤ D) :
    IsFreeConservativeCocompletionFor.{w', w, v₃, u₃} I =
      (I.Full ∧ I.Faithful ∧ PreservesColimitsOfSize.{w', w} I ∧ HasColimitsOfSize.{w', w} D ∧
        ∀ (E : Type u₃) [Category.{v₃} E] [HasColimitsOfSize.{w', w} E]
          (F : C ⥤ E) [PreservesColimitsOfSize.{w', w} F],
          (∃ G : D ⥤ E, Functor.IsCocontinuousExtension.{w', w} I F G) ∧
          ∀ (G₁ G₂ : D ⥤ E),
            Functor.IsCocontinuousExtension.{w', w} I F G₁ →
            Functor.IsCocontinuousExtension.{w', w} I F G₂ →
            Nonempty (G₁ ≅ G₂)) :=
  (rfl)

/-- Characterization of `CategoryTheory.Limits.IsFreeConservativeCocompletionFor`. -/
@[simp, grind =]
theorem isFreeConservativeCocompletionFor_iff.{w', w, v₃, u₃, v₁, v₂, u₁, u₂}
    {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] (I : C ⥤ D) :
    IsFreeConservativeCocompletionFor.{w', w, v₃, u₃} I ↔
      (I.Full ∧ I.Faithful ∧ PreservesColimitsOfSize.{w', w} I ∧ HasColimitsOfSize.{w', w} D ∧
        ∀ (E : Type u₃) [Category.{v₃} E] [HasColimitsOfSize.{w', w} E]
          (F : C ⥤ E) [PreservesColimitsOfSize.{w', w} F],
          (∃ G : D ⥤ E, Functor.IsCocontinuousExtension.{w', w} I F G) ∧
          ∀ (G₁ G₂ : D ⥤ E),
            Functor.IsCocontinuousExtension.{w', w} I F G₁ →
            Functor.IsCocontinuousExtension.{w', w} I F G₂ →
            Nonempty (G₁ ≅ G₂)) :=
  Iff.rfl

/-- Any two free conservative `{w', w}`-cocompletions `(D₁, I₁)` and `(D₂, I₂)` of `C` are
equivalent via an equivalence `e : D₁ ≌ D₂` satisfying `I₁ ⋙ e.functor ≅ I₂`. -/
theorem Equivalence.ofFreeConservativeCocompletion.{w', w, v₁, v₂, v₃, u₁, u₂, u₃}
    {C : Type u₁} [Category.{v₁} C]
    {D₁ : Type u₂} [Category.{v₂} D₁] {D₂ : Type u₃} [Category.{v₃} D₂]
    (I₁ : C ⥤ D₁) (I₂ : C ⥤ D₂)
    (h₁₁ : IsFreeConservativeCocompletionFor.{w', w, v₂, u₂} I₁)
    (h₁₂ : IsFreeConservativeCocompletionFor.{w', w, v₃, u₃} I₁)
    (h₂₁ : IsFreeConservativeCocompletionFor.{w', w, v₂, u₂} I₂)
    (h₂₂ : IsFreeConservativeCocompletionFor.{w', w, v₃, u₃} I₂) :
    ∃ e : D₁ ≌ D₂, Nonempty (I₁ ⋙ e.functor ≅ I₂) := by
  obtain ⟨_, _, hpres₁, hcol₁, huniv₁₂⟩ := h₁₂
  obtain ⟨_, _, _, _, huniv₁₁⟩ := h₁₁
  obtain ⟨_, _, hpres₂, hcol₂, huniv₂₁⟩ := h₂₁
  obtain ⟨_, _, _, _, huniv₂₂⟩ := h₂₂
  let _ := hcol₁
  let _ := hcol₂
  let _ := hpres₁
  let _ := hpres₂
  obtain ⟨⟨L, hLpres, ⟨hLI⟩⟩, _⟩ := huniv₁₂ D₂ I₂
  obtain ⟨⟨R, hRpres, ⟨hRI⟩⟩, _⟩ := huniv₂₁ D₁ I₁
  have hLRpres : PreservesColimitsOfSize.{w', w} (L ⋙ R) := by
    let _ := hLpres
    let _ := hRpres
    infer_instance
  have hRLpres : PreservesColimitsOfSize.{w', w} (R ⋙ L) := by
    let _ := hLpres
    let _ := hRpres
    infer_instance
  have hLRI : I₁ ⋙ (L ⋙ R) ≅ I₁ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight hLI R ≪≫ hRI
  have hRLI : I₂ ⋙ (R ⋙ L) ≅ I₂ :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight hRI L ≪≫ hLI
  obtain ⟨eLR⟩ := (huniv₁₁ D₁ I₁).2 (L ⋙ R) (𝟭 D₁)
    ⟨hLRpres, ⟨hLRI⟩⟩ ⟨inferInstance, ⟨Functor.rightUnitor I₁⟩⟩
  obtain ⟨eRL⟩ := (huniv₂₂ D₂ I₂).2 (R ⋙ L) (𝟭 D₂)
    ⟨hRLpres, ⟨hRLI⟩⟩ ⟨inferInstance, ⟨Functor.rightUnitor I₂⟩⟩
  exact ⟨Equivalence.ofCompIso L R eLR eRL, ⟨hLI⟩⟩

end Limits

end CategoryTheory

end FreeConservativeCocompletion

section ContinuousPresheaves

namespace CategoryTheory.Presheaf

section Predicate

/-- A presheaf `P : Cᵒᵖ ⥤ Type w` is `{w', w''}`-continuous if it takes every colimit cocone
`c : Cocone D` in `C` indexed by `J : Type w''` (`[Category.{w'} J]`) to a limit cone
`P.mapCone c.op` in `Type w`. -/
def IsContinuousOfSize.{w', w'', w, v, u} (C : Type u) [Category.{v} C] :
    ObjectProperty (Cᵒᵖ ⥤ Type w) :=
  fun P ↦ ∀ (J : Type w'') [Category.{w'} J] (D : J ⥤ C) (c : Cocone D),
    IsColimit c → Nonempty (IsLimit (P.mapCone c.op))

/-- Definitional unfolding of `CategoryTheory.Presheaf.IsContinuousOfSize`. -/
theorem isContinuousOfSize_def.{w', w'', w, v, u} {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ Type w) :
    IsContinuousOfSize.{w', w'', w} C P =
      ∀ (J : Type w'') [Category.{w'} J] (D : J ⥤ C) (c : Cocone D),
        IsColimit c → Nonempty (IsLimit (P.mapCone c.op)) :=
  (rfl)

/-- Characterization of `CategoryTheory.Presheaf.IsContinuousOfSize`. -/
@[simp, grind =]
theorem isContinuousOfSize_iff.{w', w'', w, v, u} {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ Type w) :
    IsContinuousOfSize.{w', w'', w} C P ↔
      ∀ (J : Type w'') [Category.{w'} J] (D : J ⥤ C) (c : Cocone D),
        IsColimit c → Nonempty (IsLimit (P.mapCone c.op)) :=
  Iff.rfl

private noncomputable def isLimit_mapCone_of_iso.{w', w'', w, v, u}
    {C : Type u} [Category.{v} C] {J : Type w''} [Category.{w'} J] {D : J ⥤ C}
    {c : Cocone D} {P Q : Cᵒᵖ ⥤ Type w} (e : P ≅ Q) (hl : IsLimit (P.mapCone c.op)) :
    IsLimit (Q.mapCone c.op) :=
  IsLimit.ofIsoLimit ((IsLimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft D.op e) (P.mapCone c.op)
    ((Cone.postcompose (Functor.isoWhiskerLeft D.op e).hom).obj (P.mapCone c.op))
    (Cone.ext (Iso.refl _) fun _ ↦ by simp)).toFun hl)
    (Cone.ext (e.app (op c.pt)) fun _ ↦ by simp)

/-- Isomorphism invariance of `CategoryTheory.Presheaf.IsContinuousOfSize`. -/
instance instIsClosedUnderIsomorphismsIsContinuousOfSize.{w', w'', w, v, u}
    (C : Type u) [Category.{v} C] :
    (IsContinuousOfSize.{w', w'', w} C).IsClosedUnderIsomorphisms where
  of_iso e hP J _ D c hc := ⟨isLimit_mapCone_of_iso e (hP J D c hc).some⟩

/-- Every representable presheaf `yoneda.obj X : Cᵒᵖ ⥤ Type v` sends all colimit cocones of
arbitrary size in `C` to limit cones in `Type v`. -/
theorem isContinuousOfSize_yonedaObj.{w', w'', v, u} {C : Type u} [Category.{v} C] (X : C) :
    IsContinuousOfSize.{w', w'', v} C (yoneda.obj X) := by
  intro J _ D c hc
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  refine ⟨fun f₁ f₂ hf ↦ hc.hom_ext fun j ↦ ?_, fun s ↦ ?_⟩
  · exact congrFun (congrArg Subtype.val hf) (op j)
  · let c' : Cocone D :=
      { pt := X
        ι :=
          { app j := s.val (op j)
            naturality {j₁ j₂} α := by
              have h := s.property α.op
              simpa [yoneda] using h } }
    refine ⟨hc.desc c', Subtype.ext (funext fun ⟨j⟩ ↦ hc.fac c' j)⟩

/-- Every ulifted representable presheaf `uliftYoneda.{w}.obj X : Cᵒᵖ ⥤ Type max w v` sends all
colimit cocones in `C` to limit cones in `Type max w v`. -/
theorem isContinuousOfSize_uliftYonedaObj.{w', w'', w, v, u} {C : Type u} [Category.{v} C]
    (X : C) :
    IsContinuousOfSize.{w', w'', max w v} C (uliftYoneda.{w}.obj X) := by
  intro J _ D c hc
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  refine ⟨fun f₁ f₂ hf ↦ ULift.ext (hc.hom_ext fun j ↦ ?_), fun s ↦ ?_⟩
  · exact congrArg ULift.down (congrFun (congrArg Subtype.val hf) (op j))
  · let c' : Cocone D :=
      { pt := X
        ι :=
          { app j := (s.val (op j)).down
            naturality {j₁ j₂} α := by
              have h := congrArg ULift.down (s.property α.op)
              simpa [uliftYoneda] using h } }
    refine ⟨ULift.up (hc.desc c'), Subtype.ext (funext fun ⟨j⟩ ↦ ?_)⟩
    exact ULift.ext (hc.fac c' j)

/-- For a small category `C : Type u`, a presheaf `P : Cᵒᵖ ⥤ Type u` is continuous if it takes
every `u`-small colimit cocone in `C` to a limit cone in `Type u`. -/
abbrev IsContinuous.{u} (C : Type u) [SmallCategory C] : ObjectProperty (Cᵒᵖ ⥤ Type u) :=
  IsContinuousOfSize.{u, u, u} C

/-- The full subcategory of `(Cᵒᵖ ⥤ Type u)` on continuous presheaves. -/
abbrev ContinuousPresheaf.{u} (C : Type u) [SmallCategory C] : Type (u + 1) :=
  (IsContinuous C).FullSubcategory

end Predicate

section LiftHelpers

private noncomputable def homColimitYonedaEquivSections.{u} {C : Type u} [SmallCategory C]
    {J : Type u} [SmallCategory J] (D : J ⥤ C) (P : Cᵒᵖ ⥤ Type u) :
    (colimit (D ⋙ CategoryTheory.yoneda) ⟶ P) ≃ (D.op ⋙ P).sections where
  toFun f :=
    { val := fun j ↦
        yonedaEquiv (X := D.obj j.unop) (F := P) (colimit.ι (D ⋙ CategoryTheory.yoneda) j.unop ≫ f)
      property := fun {j₁ j₂} g ↦ by
        have hw : CategoryTheory.yoneda.map (D.map g.unop) ≫
            colimit.ι (D ⋙ CategoryTheory.yoneda) j₁.unop ≫ f =
            colimit.ι (D ⋙ CategoryTheory.yoneda) j₂.unop ≫ f :=
          colimit.w_assoc (D ⋙ CategoryTheory.yoneda) g.unop f
        dsimp
        rw [yonedaEquiv_naturality (colimit.ι (D ⋙ CategoryTheory.yoneda) j₁.unop ≫ f)
          (D.map g.unop), hw] }
  invFun s := colimit.desc (D ⋙ CategoryTheory.yoneda)
    { pt := P
      ι :=
        { app := fun j ↦ yonedaEquiv.symm (s.val (op j))
          naturality := fun {j₁ j₂} g ↦ by
            dsimp
            rw [Category.comp_id]
            apply yonedaEquiv.injective
            rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact s.property g.op } }
  left_inv f := by
    refine colimit.hom_ext fun j ↦ ?_
    rw [colimit.ι_desc]
    exact Equiv.symm_apply_apply _ _
  right_inv s := by
    ext ⟨j⟩
    dsimp
    rw [colimit.ι_desc]
    exact Equiv.apply_symm_apply _ _

private lemma homColimitYonedaEquivSections_desc_comp.{u} {C : Type u} [SmallCategory C]
    {J : Type u} [SmallCategory J] {D : J ⥤ C} (c : Cocone D) (P : Cᵒᵖ ⥤ Type u)
    (g : CategoryTheory.yoneda.obj c.pt ⟶ P) :
    homColimitYonedaEquivSections D P
        (colimit.desc (D ⋙ CategoryTheory.yoneda)
          (CategoryTheory.yoneda.mapCocone c) ≫ g) =
      Types.sectionOfCone (P.mapCone c.op) (yonedaEquiv g) := by
  ext ⟨j⟩
  dsimp [homColimitYonedaEquivSections, Types.sectionOfCone]
  have hdesc : colimit.ι (D ⋙ CategoryTheory.yoneda) j ≫
      colimit.desc (D ⋙ CategoryTheory.yoneda)
        (CategoryTheory.yoneda.mapCocone c) ≫ g =
      CategoryTheory.yoneda.map (c.ι.app j) ≫ g := by
    rw [← Category.assoc, colimit.ι_desc]
    rfl
  rw [hdesc, ← yonedaEquiv_naturality]

private def restrictedYonedaLiftIso.{u} {C : Type u} [SmallCategory C]
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) (hY : ∀ X : C, Q (CategoryTheory.yoneda.obj X)) :
    restrictedYoneda (Q.lift CategoryTheory.yoneda hY) ≅ Q.ι :=
  NatIso.ofComponents
    (fun P ↦ NatIso.ofComponents
      (fun X ↦ Equiv.toIso
        (((ObjectProperty.fullyFaithfulι Q).homEquiv).trans yonedaEquiv))
      fun {X Y} f ↦ by
        ext η
        dsimp
        exact (yonedaEquiv_naturality' η.hom f).symm)
    fun {P Q'} α ↦ by
      ext X η
      dsimp
      exact yonedaEquiv_comp η.hom α.hom

private noncomputable def isColimitLiftYonedaMapCocone.{u} {C : Type u} [SmallCategory C]
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) (hY : ∀ X : C, Q (CategoryTheory.yoneda.obj X))
    {J : Type u} [SmallCategory J] {D : J ⥤ C} {c : Cocone D}
    (hc : ∀ P : Q.FullSubcategory, Nonempty (IsLimit (P.obj.mapCone c.op))) :
    IsColimit ((Q.lift CategoryTheory.yoneda hY).mapCocone c) where
  desc s :=
    ObjectProperty.homMk (yonedaEquiv.symm ((Types.isLimitEquivSections (hc s.pt).some).symm
      { val := fun j ↦ yonedaEquiv (X := D.obj j.unop) (F := s.pt.obj) (s.ι.app j.unop).hom
        property := fun {j₁ j₂} f ↦ by
          have hw := congrArg (fun k ↦ yonedaEquiv (X := D.obj j₂.unop) (F := s.pt.obj) k.hom)
            (s.w f.unop)
          dsimp at hw ⊢
          rw [← hw, ← yonedaEquiv_naturality] }))
  fac s j := by
    apply ObjectProperty.hom_ext
    apply yonedaEquiv.injective
    have hfac := Types.isLimitEquivSections_symm_apply (hc s.pt).some
      { val := fun j ↦ yonedaEquiv (X := D.obj j.unop) (F := s.pt.obj) (s.ι.app j.unop).hom
        property := fun {j₁ j₂} f ↦ by
          have hw := congrArg (fun k ↦ yonedaEquiv (X := D.obj j₂.unop) (F := s.pt.obj) k.hom)
            (s.w f.unop)
          dsimp at hw ⊢
          rw [← hw, ← yonedaEquiv_naturality] } (op j)
    simpa [yonedaEquiv] using hfac
  uniq s m hm := by
    apply ObjectProperty.hom_ext
    apply yonedaEquiv.injective
    apply (Types.isLimitEquivSections (hc s.pt).some).injective
    simp only [ObjectProperty.homMk_hom, Equiv.apply_symm_apply]
    ext ⟨j⟩
    have hhm := congrArg (fun k ↦ yonedaEquiv (X := D.obj j) (F := s.pt.obj) k.hom) (hm j)
    dsimp [Types.isLimitEquivSections, Types.sectionOfCone]
    rw [yonedaEquiv_naturality m.hom (c.ι.app j)]
    exact hhm

private noncomputable def liftYonedaLeftKanTransEquiv.{u, u₃} {C : Type u} [SmallCategory C]
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) (hY : ∀ X : C, Q (CategoryTheory.yoneda.obj X))
    {E : Type u₃} [Category.{u} E] (F : C ⥤ E) (P : Q.FullSubcategory) (e : E) :
    (CostructuredArrow.proj (Q.lift CategoryTheory.yoneda hY) P ⋙ F ⟶ (Functor.const _).obj e) ≃
      (CostructuredArrow.proj CategoryTheory.yoneda P.obj ⋙ CategoryTheory.yoneda ⟶
        (Functor.const _).obj ((restrictedYoneda F).obj e)) where
  toFun α :=
    { app := fun j ↦ yonedaEquiv.symm (α.app (CostructuredArrow.mk
        (ObjectProperty.homMk (X := (Q.lift CategoryTheory.yoneda hY).obj j.left) (Y := P) j.hom)))
      naturality := fun {j₁ j₂} f ↦ by
        let yQ := Q.lift CategoryTheory.yoneda hY
        let j₁' : CostructuredArrow yQ P :=
          CostructuredArrow.mk (ObjectProperty.homMk (X := yQ.obj j₁.left) (Y := P) j₁.hom)
        let j₂' : CostructuredArrow yQ P :=
          CostructuredArrow.mk (ObjectProperty.homMk (X := yQ.obj j₂.left) (Y := P) j₂.hom)
        let f' : j₁' ⟶ j₂' :=
          CostructuredArrow.homMk f.left (by
            apply ObjectProperty.hom_ext
            exact CostructuredArrow.w f)
        have hnat := α.naturality f'
        dsimp [j₁', j₂', f'] at hnat ⊢
        rw [Category.comp_id] at hnat ⊢
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        simpa [yonedaEquiv, f'] using hnat }
  invFun β :=
    { app := fun j ↦ yonedaEquiv (β.app (CostructuredArrow.mk
        (S := CategoryTheory.yoneda) (T := P.obj) (Y := j.left) j.hom.hom))
      naturality := fun {j₁ j₂} f ↦ by
        let j₁' : CostructuredArrow CategoryTheory.yoneda P.obj :=
          CostructuredArrow.mk (S := CategoryTheory.yoneda) (T := P.obj) (Y := j₁.left) j₁.hom.hom
        let j₂' : CostructuredArrow CategoryTheory.yoneda P.obj :=
          CostructuredArrow.mk (S := CategoryTheory.yoneda) (T := P.obj) (Y := j₂.left) j₂.hom.hom
        let f' : j₁' ⟶ j₂' :=
          CostructuredArrow.homMk f.left (by
            have hw := congrArg InducedCategory.Hom.hom (CostructuredArrow.w f)
            dsimp [j₁', j₂'] at hw ⊢
            exact hw)
        have hnat := β.naturality f'
        dsimp [j₁', j₂', f'] at hnat ⊢
        rw [Category.comp_id] at hnat ⊢
        simpa [restrictedYoneda] using
          (yonedaEquiv_naturality (β.app j₂') f.left).trans (congrArg yonedaEquiv hnat) }
  left_inv α := by
    ext j
    cases j with | mk l r h =>
    dsimp
    exact Equiv.apply_symm_apply yonedaEquiv _
  right_inv β := by
    refine NatTrans.ext (funext fun j ↦ ?_)
    cases j with | mk l r h =>
    dsimp
    exact Equiv.symm_apply_apply yonedaEquiv _

private noncomputable def liftYonedaLeftKanDenseEquiv.{u, u₃} {C : Type u} [SmallCategory C]
    {E : Type u₃} [Category.{u} E] (F : C ⥤ E) (P : Cᵒᵖ ⥤ Type u) (e : E) :
    (CostructuredArrow.proj CategoryTheory.yoneda P ⋙ CategoryTheory.yoneda ⟶
        (Functor.const _).obj ((restrictedYoneda F).obj e)) ≃
      (P ⟶ (restrictedYoneda F).obj e) where
  toFun β := (denseAtYoneda P).desc ⟨(restrictedYoneda F).obj e, β⟩
  invFun g :=
    { app := fun j ↦ j.hom ≫ g
      naturality := fun _ _ f ↦ by
        dsimp
        rw [Category.comp_id, CostructuredArrow.w_assoc] }
  left_inv β :=
    NatTrans.ext (funext fun j ↦ (denseAtYoneda P).fac ⟨(restrictedYoneda F).obj e, β⟩ j)
  right_inv g := (denseAtYoneda P).hom_ext fun j ↦ (denseAtYoneda P).fac _ j

private noncomputable def liftYonedaLeftKanHomEquiv.{u, u₃} {C : Type u} [SmallCategory C]
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) (hY : ∀ X : C, Q (CategoryTheory.yoneda.obj X))
    {E : Type u₃} [Category.{u} E] [HasColimits E] (F : C ⥤ E)
    (hRF : ∀ e : E, Q ((restrictedYoneda F).obj e))
    (P : Q.FullSubcategory) (e : E) :
    (((Q.lift CategoryTheory.yoneda hY).leftKanExtension F).obj P ⟶ e) ≃
      (P ⟶ (Q.lift (restrictedYoneda F) hRF).obj e) :=
  let yQ := Q.lift CategoryTheory.yoneda hY
  let _ : yQ.HasPointwiseLeftKanExtension F := fun _ ↦ HasColimitsOfShape.has_colimit _
  let isoCol := Functor.leftKanExtensionObjIsoColimit yQ F P
  let eIso : ((yQ.leftKanExtension F).obj P ⟶ e) ≃
      (colimit (CostructuredArrow.proj yQ P ⋙ F) ⟶ e) :=
    { toFun := fun f ↦ isoCol.inv ≫ f
      invFun := fun g ↦ isoCol.hom ≫ g
      left_inv := fun f ↦ by simp
      right_inv := fun g ↦ by simp }
  let eColTrans : (colimit (CostructuredArrow.proj yQ P ⋙ F) ⟶ e) ≃
      (CostructuredArrow.proj yQ P ⋙ F ⟶ (Functor.const _).obj e) :=
    { toFun := fun g ↦
        { app := fun j ↦ colimit.ι _ j ≫ g
          naturality := fun _ _ f ↦ by
            simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
            exact colimit.w_assoc (CostructuredArrow.proj yQ P ⋙ F) f g }
      invFun := fun α ↦ colimit.desc _ ⟨e, α⟩
      left_inv := fun g ↦ colimit.hom_ext fun j ↦ by simp
      right_inv := fun α ↦ by
        ext j
        simp }
  eIso.trans <| eColTrans.trans <| (liftYonedaLeftKanTransEquiv Q hY F P e).trans <|
    (liftYonedaLeftKanDenseEquiv F P.obj e).trans
      (Q.fullyFaithfulι.homEquiv (X := P) (Y := (Q.lift (restrictedYoneda F) hRF).obj e)).symm

private lemma comp_liftYonedaLeftKanHomEquiv_symm.{u, u₃} {C : Type u} [SmallCategory C]
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) (hY : ∀ X : C, Q (CategoryTheory.yoneda.obj X))
    {E : Type u₃} [Category.{u} E] [HasColimits E] (F : C ⥤ E)
    (hRF : ∀ e : E, Q ((restrictedYoneda F).obj e))
    {P : Q.FullSubcategory} {e : E} (f : P ⟶ (Q.lift (restrictedYoneda F) hRF).obj e)
    (j : CostructuredArrow (Q.lift CategoryTheory.yoneda hY) P) :
    ((Q.lift CategoryTheory.yoneda hY).leftKanExtensionUnit F).app j.left ≫
        ((Q.lift CategoryTheory.yoneda hY).leftKanExtension F).map j.hom ≫
          (liftYonedaLeftKanHomEquiv Q hY F hRF P e).symm f =
      yonedaEquiv (j.hom.hom ≫ f.hom) := by
  let _ : (Q.lift CategoryTheory.yoneda hY).HasPointwiseLeftKanExtension F :=
    fun _ ↦ HasColimitsOfShape.has_colimit _
  have hunit :
      ((Q.lift CategoryTheory.yoneda hY).leftKanExtensionUnit F).app j.left ≫
          ((Q.lift CategoryTheory.yoneda hY).leftKanExtension F).map j.hom =
        colimit.ι (CostructuredArrow.proj (Q.lift CategoryTheory.yoneda hY) P ⋙ F) j ≫
          (Functor.leftKanExtensionObjIsoColimit
            (Q.lift CategoryTheory.yoneda hY) F P).inv :=
    (Functor.ι_leftKanExtensionObjIsoColimit_inv
      (Q.lift CategoryTheory.yoneda hY) F P j).symm
  rw [← Category.assoc, hunit, Category.assoc]
  dsimp [liftYonedaLeftKanHomEquiv, liftYonedaLeftKanTransEquiv, liftYonedaLeftKanDenseEquiv]
  rw [Iso.inv_hom_id_assoc, colimit.ι_desc]
  cases j with | mk l r h =>
  rfl

private noncomputable def liftYonedaLeftKanAdjunction.{u, u₃} {C : Type u} [SmallCategory C]
    (Q : ObjectProperty (Cᵒᵖ ⥤ Type u)) (hY : ∀ X : C, Q (CategoryTheory.yoneda.obj X))
    {E : Type u₃} [Category.{u} E] [HasColimits E] (F : C ⥤ E)
    (hRF : ∀ e : E, Q ((restrictedYoneda F).obj e)) :
    (Q.lift CategoryTheory.yoneda hY).leftKanExtension F ⊣ Q.lift (restrictedYoneda F) hRF :=
  let _ : (Q.lift CategoryTheory.yoneda hY).HasPointwiseLeftKanExtension F :=
    fun _ ↦ HasColimitsOfShape.has_colimit _
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P e ↦ liftYonedaLeftKanHomEquiv Q hY F hRF P e
      homEquiv_naturality_left_symm := fun {P P' e} f g ↦ by
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
          (Q.lift CategoryTheory.yoneda hY) F P).hom_ext
        intro j
        dsimp [Functor.LeftExtension.coconeAt]
        have hlhs := comp_liftYonedaLeftKanHomEquiv_symm Q hY F hRF (f ≫ g) j
        let jf : CostructuredArrow (Q.lift CategoryTheory.yoneda hY) P' :=
          CostructuredArrow.mk (j.hom ≫ f)
        have hrhs := comp_liftYonedaLeftKanHomEquiv_symm Q hY F hRF g jf
        dsimp [jf] at hrhs
        rw [Functor.map_comp] at hrhs
        simp only [Category.assoc] at hlhs hrhs ⊢
        rw [hlhs, hrhs]
        rfl
      homEquiv_naturality_right := fun {P e₁ e₂} α g ↦ by
        apply (liftYonedaLeftKanHomEquiv Q hY F hRF P e₂).symm.injective
        rw [Equiv.symm_apply_apply]
        apply (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
          (Q.lift CategoryTheory.yoneda hY) F P).hom_ext
        intro j
        dsimp [Functor.LeftExtension.coconeAt]
        have hlhs := comp_liftYonedaLeftKanHomEquiv_symm Q hY F hRF
          (liftYonedaLeftKanHomEquiv Q hY F hRF P e₁ α ≫
            (Q.lift (restrictedYoneda F) hRF).map g) j
        have hcomp :
            ((liftYonedaLeftKanHomEquiv Q hY F hRF P e₁ α ≫
                (Q.lift (restrictedYoneda F) hRF).map g) :
                P ⟶ (Q.lift (restrictedYoneda F) hRF).obj e₂).hom =
              (liftYonedaLeftKanHomEquiv Q hY F hRF P e₁ α).hom ≫
                (restrictedYoneda F).map g :=
          rfl
        have hrhs := comp_liftYonedaLeftKanHomEquiv_symm Q hY F hRF
          (liftYonedaLeftKanHomEquiv Q hY F hRF P e₁ α) j
        rw [Equiv.symm_apply_apply] at hrhs
        dsimp only [ObjectProperty.lift_map] at hlhs hcomp
        simp only [Category.assoc] at hlhs ⊢
        rw [hlhs, hcomp, ← Category.assoc, yonedaEquiv_comp]
        simp only [← Category.assoc] at hrhs ⊢
        rw [hrhs]
        rw [yonedaEquiv_comp j.hom.hom]
        simp [restrictedYoneda] }

end LiftHelpers

section ContinuousYoneda

/-- The continuous Yoneda embedding `C ⥤ ContinuousPresheaf C`, factoring `yoneda` through the
full subcategory of continuous presheaves. -/
def continuousYoneda.{u} (C : Type u) [SmallCategory C] : C ⥤ ContinuousPresheaf C :=
  (IsContinuous C).lift yoneda (fun X ↦ isContinuousOfSize_yonedaObj X)

/-- `Presheaf.continuousYoneda C` composed with the full-subcategory inclusion equals `yoneda`. -/
@[simp]
theorem continuousYoneda_comp_inclusion.{u} (C : Type u) [SmallCategory C] :
    continuousYoneda C ⋙ (IsContinuous C).ι = yoneda :=
  (rfl)

/-- `Presheaf.continuousYoneda C` is full. -/
instance instFullContinuousYoneda.{u} (C : Type u) [SmallCategory C] :
    (continuousYoneda C).Full :=
  inferInstanceAs ((IsContinuous C).lift yoneda _).Full

/-- `Presheaf.continuousYoneda C` is faithful. -/
instance instFaithfulContinuousYoneda.{u} (C : Type u) [SmallCategory C] :
    (continuousYoneda C).Faithful :=
  inferInstanceAs ((IsContinuous C).lift yoneda _).Faithful

/-- `Presheaf.restrictedYoneda (continuousYoneda C)` is naturally isomorphic to
`(IsContinuous C).ι`. -/
def restrictedYonedaContinuousYonedaIso.{u} (C : Type u) [SmallCategory C] :
    restrictedYoneda (continuousYoneda C) ≅ (IsContinuous C).ι :=
  restrictedYonedaLiftIso (IsContinuous C) (fun X ↦ isContinuousOfSize_yonedaObj X)

/-- `Presheaf.continuousYoneda C` is unconditionally dense. -/
instance instIsDenseContinuousYoneda.{u} (C : Type u) [SmallCategory C] :
    (continuousYoneda C).IsDense :=
  Functor.IsDense.of_fullyFaithful_restrictedYoneda'
    (((IsContinuous C).fullyFaithfulι).ofIso (restrictedYonedaContinuousYonedaIso C).symm)

/-- `Presheaf.continuousYoneda C` preserves all `u`-small colimits unconditionally. -/
instance instPreservesColimitsContinuousYoneda.{u} (C : Type u) [SmallCategory C] :
    PreservesColimits (continuousYoneda C) where
  preservesColimitsOfShape {J _} :=
    { preservesColimit := fun {_} ↦
        { preserves := fun {_} hc ↦
            ⟨isColimitLiftYonedaMapCocone (IsContinuous C)
              (fun X ↦ isContinuousOfSize_yonedaObj X)
              (fun P ↦ (isContinuousOfSize_iff _).mp P.property J _ _ hc)⟩ } }

private lemma nonempty_isLimit_restrictedYoneda_mapCone.{u, u₃}
    {C : Type u} [SmallCategory C] {E : Type u₃} [Category.{u} E]
    (F : C ⥤ E) {J : Type u} [SmallCategory J] {D : J ⥤ C}
    [PreservesColimit D F] {c : Cocone D} (hc : IsColimit c) (e : E) :
    Nonempty (IsLimit (((restrictedYoneda F).obj e).mapCone c.op)) := by
  have hpres : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  refine ⟨fun f₁ f₂ hf ↦ hpres.hom_ext fun j ↦ ?_, fun s ↦ ?_⟩
  · exact congrFun (congrArg Subtype.val hf) (op j)
  · let c' : Cocone (D ⋙ F) :=
      { pt := e
        ι :=
          { app j := s.val (op j)
            naturality {j₁ j₂} α := by
              have h := s.property α.op
              simpa using h } }
    exact ⟨hpres.desc c', Subtype.ext (funext fun ⟨j⟩ ↦ hpres.fac c' j)⟩

/-- If `F : C ⥤ E` preserves small colimits into `E : Type u₃` (`[Category.{u} E]`), then the
restricted Yoneda nerve `Presheaf.restrictedYoneda F : E ⥤ Cᵒᵖ ⥤ Type u` takes values in
continuous presheaves. -/
theorem isContinuous_restrictedYoneda_obj.{u, u₃} {C : Type u} [SmallCategory C]
    {E : Type u₃} [Category.{u} E] (F : C ⥤ E) [PreservesColimits F] (e : E) :
    IsContinuous C ((restrictedYoneda F).obj e) :=
  fun _ _ _ _ hc ↦ nonempty_isLimit_restrictedYoneda_mapCone F hc e

/-- Continuous restricted Yoneda nerve `E ⥤ ContinuousPresheaf C` associated to any cocontinuous
functor `F : C ⥤ E` with `[Category.{u} E]`. -/
def continuousNerve.{u, u₃} {C : Type u} [SmallCategory C] {E : Type u₃} [Category.{u} E]
    (F : C ⥤ E) [PreservesColimits F] : E ⥤ ContinuousPresheaf C :=
  (IsContinuous C).lift (restrictedYoneda F) (isContinuous_restrictedYoneda_obj F)

/-- Auxiliary bijection
`(((continuousYoneda C).leftKanExtension F).obj P ⟶ e) ≃ (P ⟶ (continuousNerve F).obj e)`
proving the unconditional adjunction
`(continuousYoneda C).leftKanExtension F ⊣ continuousNerve F`. -/
noncomputable def continuousYonedaLeftKanHomEquiv.{u, u₃} {C : Type u} [SmallCategory C]
    {E : Type u₃} [Category.{u} E] [HasColimits E] (F : C ⥤ E) [PreservesColimits F]
    (P : ContinuousPresheaf C) (e : E) :
    (((continuousYoneda C).leftKanExtension F).obj P ⟶ e) ≃ (P ⟶ (continuousNerve F).obj e) :=
  liftYonedaLeftKanHomEquiv (IsContinuous C) (fun X ↦ isContinuousOfSize_yonedaObj X)
    F (isContinuous_restrictedYoneda_obj F) P e

/-- **Unconditional Left Kan Extension Adjunction**: for any small category `C : Type u`, any
cocomplete `E : Type u₃` (`[Category.{u} E]`), and any cocontinuous `F : C ⥤ E`, the left Kan
extension `(continuousYoneda C).leftKanExtension F` is left adjoint to `continuousNerve F`. -/
noncomputable def continuousYonedaLeftKanAdjunction.{u, u₃} {C : Type u} [SmallCategory C]
    {E : Type u₃} [Category.{u} E] [HasColimits E] (F : C ⥤ E) [PreservesColimits F] :
    (continuousYoneda C).leftKanExtension F ⊣ continuousNerve F :=
  liftYonedaLeftKanAdjunction (IsContinuous C) (fun X ↦ isContinuousOfSize_yonedaObj X)
    F (isContinuous_restrictedYoneda_obj F)

/-- Whenever `ContinuousPresheaf C` has small colimits,
`(ContinuousPresheaf C, continuousYoneda C)` is the free conservative cocompletion of `C`. -/
theorem isFreeConservativeCocompletionFor_continuousYoneda.{u, u₃}
    (C : Type u) [SmallCategory C] [HasColimits (ContinuousPresheaf C)] :
    IsFreeConservativeCocompletionFor.{u, u, u, u₃} (continuousYoneda C) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun E _ _ F _ ↦ ?_⟩
  let _ : (continuousYoneda C).HasPointwiseLeftKanExtension F :=
    fun _ ↦ HasColimitsOfShape.has_colimit _
  have : ((continuousYoneda C).leftKanExtension F).IsLeftAdjoint :=
    (continuousYonedaLeftKanAdjunction F).isLeftAdjoint
  have : IsIso ((continuousYoneda C).leftKanExtensionUnit F) :=
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit (continuousYoneda C) F).isIso_hom
  refine ⟨⟨(continuousYoneda C).leftKanExtension F,
      inferInstance, ⟨(asIso ((continuousYoneda C).leftKanExtensionUnit F)).symm⟩⟩, ?_⟩
  rintro G₁ G₂ ⟨hG₁pres, ⟨e₁⟩⟩ ⟨hG₂pres, ⟨e₂⟩⟩
  let _ := hG₁pres
  let _ := hG₂pres
  exact ⟨Functor.IsDense.natIsoOfCompIsoOfPreservesColimit
    (continuousYoneda C) (e₁ ≪≫ e₂.symm)⟩

end ContinuousYoneda

end CategoryTheory.Presheaf

end ContinuousPresheaves

section KellyOrthogonalReflection

namespace CategoryTheory.Presheaf

/-- A `u`-small family of colimit cocones in a small category `C : Type u`. -/
structure ColimitCoconeFamily.{u} (C : Type u) [SmallCategory C] where
  /-- Indexing type of colimit cocones in the family. -/
  ι : Type u
  /-- Shape category of the `i`-th colimit cocone. -/
  J : ι → Type u
  /-- Category structure on each shape `J i`. -/
  [catJ : ∀ i, SmallCategory (J i)]
  /-- Diagram `J i ⥤ C` for each `i : ι`. -/
  diag : (i : ι) → J i ⥤ C
  /-- Cocone over `diag i` for each `i : ι`. -/
  cocone : (i : ι) → Cocone (diag i)
  /-- Witness that `cocone i` is a colimit cocone in `C`. -/
  isColimit : ∀ i, IsColimit (cocone i)

attribute [instance] ColimitCoconeFamily.catJ

namespace ColimitCoconeFamily

/-- A presheaf `P : Cᵒᵖ ⥤ Type u` is `Φ`-continuous if it sends every colimit cocone `Φ.cocone i`
in `Φ` to a limit cone in `Type u`. -/
def IsContinuous.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    ObjectProperty (Cᵒᵖ ⥤ Type u) :=
  fun P ↦ ∀ i : Φ.ι, Nonempty (IsLimit (P.mapCone (Φ.cocone i).op))

/-- Definitional unfolding of `ColimitCoconeFamily.IsContinuous`. -/
theorem isContinuous_def.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C)
    (P : Cᵒᵖ ⥤ Type u) :
    Φ.IsContinuous P = ∀ i : Φ.ι, Nonempty (IsLimit (P.mapCone (Φ.cocone i).op)) :=
  (rfl)

/-- Characterization of `ColimitCoconeFamily.IsContinuous`. -/
@[simp, grind =]
theorem isContinuous_iff.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C)
    (P : Cᵒᵖ ⥤ Type u) :
    Φ.IsContinuous P ↔ ∀ i : Φ.ι, Nonempty (IsLimit (P.mapCone (Φ.cocone i).op)) :=
  Iff.rfl

/-- Isomorphism invariance of `ColimitCoconeFamily.IsContinuous`. -/
instance instIsClosedUnderIsomorphismsIsContinuous.{u} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) : Φ.IsContinuous.IsClosedUnderIsomorphisms where
  of_iso e hP i := ⟨isLimit_mapCone_of_iso e (hP i).some⟩

/-- Full subcategory of `Cᵒᵖ ⥤ Type u` on `Φ`-continuous presheaves. -/
abbrev ContinuousPresheaf.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    Type (u + 1) :=
  Φ.IsContinuous.FullSubcategory

/-- Canonical comparison morphism `colimit (Φ.diag i ⋙ yoneda) ⟶ yoneda.obj (Φ.cocone i).pt`
in `Cᵒᵖ ⥤ Type u` associated to the `i`-th colimit cocone in `Φ`. -/
noncomputable def comparisonMorphism.{u} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) (i : Φ.ι) :
    colimit (Φ.diag i ⋙ CategoryTheory.yoneda) ⟶ CategoryTheory.yoneda.obj (Φ.cocone i).pt :=
  colimit.desc (Φ.diag i ⋙ CategoryTheory.yoneda) (CategoryTheory.yoneda.mapCocone (Φ.cocone i))

/-- The `u`-small `MorphismProperty` on `Cᵒᵖ ⥤ Type u` consisting of the canonical comparison
morphisms `Φ.comparisonMorphism i` for `i : Φ.ι`. -/
def localMorphisms.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    MorphismProperty (Cᵒᵖ ⥤ Type u) :=
  MorphismProperty.ofHoms Φ.comparisonMorphism

/-- `Φ.localMorphisms` is `u`-small in `Cᵒᵖ ⥤ Type u`. -/
instance instIsSmallLocalMorphisms.{u} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) :
    MorphismProperty.IsSmall.{u} Φ.localMorphisms :=
  MorphismProperty.isSmall_ofHoms.{u} Φ.comparisonMorphism

/-- Equivalently characterizing `Φ`-continuity via Bousfield locality: `P : Cᵒᵖ ⥤ Type u` is
`Φ.localMorphisms`-local if and only if `P` is `Φ`-continuous. -/
theorem localMorphisms_isLocal_iff.{u} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) (P : Cᵒᵖ ⥤ Type u) :
    Φ.localMorphisms.isLocal P ↔ Φ.IsContinuous P := by
  have hbi (i : Φ.ι) :
      Function.Bijective
          (fun g : CategoryTheory.yoneda.obj (Φ.cocone i).pt ⟶ P ↦
            Φ.comparisonMorphism i ≫ g) ↔
        Nonempty (IsLimit (P.mapCone (Φ.cocone i).op)) := by
    rw [Types.isLimit_iff_bijective_sectionOfCone]
    have hdiag :
        (homColimitYonedaEquivSections (Φ.diag i) P) ∘
            (fun g : CategoryTheory.yoneda.obj (Φ.cocone i).pt ⟶ P ↦
              Φ.comparisonMorphism i ≫ g) =
          Types.sectionOfCone (P.mapCone (Φ.cocone i).op) ∘ yonedaEquiv := by
      ext g ⟨j⟩
      exact congrFun (congrArg Subtype.val
        (homColimitYonedaEquivSections_desc_comp (Φ.cocone i) P g)) (op j)
    have hbij_comp :
        Function.Bijective
            (fun g : CategoryTheory.yoneda.obj (Φ.cocone i).pt ⟶ P ↦
              Φ.comparisonMorphism i ≫ g) ↔
          Function.Bijective
            (Types.sectionOfCone (P.mapCone (Φ.cocone i).op) ∘ yonedaEquiv) := by
      rw [← hdiag]
      exact ((homColimitYonedaEquivSections (Φ.diag i) P).bijective.of_comp_iff' _).symm
    rw [hbij_comp]
    exact Equiv.bijective_comp yonedaEquiv (Types.sectionOfCone (P.mapCone (Φ.cocone i).op))
  constructor
  · intro h i
    exact (hbi i).mp (h (Φ.comparisonMorphism i) ⟨i⟩)
  · rintro h X Y f ⟨i⟩
    exact (hbi i).mpr (h i)

/-- Equality of `ObjectProperty` between `Φ.localMorphisms.isLocal` and `Φ.IsContinuous`. -/
theorem localMorphisms_isLocal_eq_isContinuous.{u} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) :
    Φ.localMorphisms.isLocal = Φ.IsContinuous := by
  ext P
  exact Φ.localMorphisms_isLocal_iff P

/-- **Kelly Theorem 6.23 (Reflectivity)**: for any `u`-small family `Φ` of colimit cocones in `C`,
the full subcategory inclusion `Φ.IsContinuous.ι : Φ.ContinuousPresheaf ⥤ Cᵒᵖ ⥤ Type u` admits a
left adjoint. -/
theorem isRightAdjoint_inclusion.{u} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) :
    Φ.IsContinuous.ι.IsRightAdjoint := by
  obtain ⟨κ, hκreg, hκlt⟩ :=
    HasCardinalLT.exists_regular_cardinal_forall (fun i : Φ.ι ↦ Arrow (Φ.J i))
  have : Fact κ.IsRegular := ⟨hκreg⟩
  have hW : ∀ ⦃X Y : Cᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y), Φ.localMorphisms f →
      IsCardinalPresentable X κ ∧ IsCardinalPresentable Y κ := by
    rintro X Y f ⟨i⟩
    refine ⟨?_, inferInstance⟩
    have _ (k : Φ.J i) : IsCardinalPresentable ((Φ.diag i ⋙ CategoryTheory.yoneda).obj k) κ := by
      dsimp
      infer_instance
    exact isCardinalPresentable_of_isColimit (colimit.cocone (Φ.diag i ⋙ CategoryTheory.yoneda))
      (colimit.isColimit _) κ (hκlt i)
  have _ : Φ.localMorphisms.isLocal.ι.IsRightAdjoint :=
    MorphismProperty.isRightAdjoint_ι_isLocal Φ.localMorphisms κ hW
  let e : Φ.ContinuousPresheaf ≌ Φ.localMorphisms.isLocal.FullSubcategory :=
    ObjectProperty.fullSubcategoryCongr Φ.localMorphisms_isLocal_eq_isContinuous.symm
  have hfac : e.functor ⋙ Φ.localMorphisms.isLocal.ι ≅ Φ.IsContinuous.ι := Iso.refl _
  exact Functor.isRightAdjoint_of_iso hfac

/-- **Kelly Theorem 6.23 (Local presentability and cocompleteness)**: `Φ.ContinuousPresheaf` has
all small colimits. -/
theorem hasColimits.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    HasColimits Φ.ContinuousPresheaf := by
  have : Φ.IsContinuous.ι.IsRightAdjoint := Φ.isRightAdjoint_inclusion
  let _ : Reflective Φ.IsContinuous.ι := ⟨_, Adjunction.ofIsRightAdjoint Φ.IsContinuous.ι⟩
  exact hasColimits_of_reflective Φ.IsContinuous.ι

/-- Embedding `C ⥤ Φ.ContinuousPresheaf` factoring `yoneda` through `Φ`-continuous presheaves. -/
def yoneda.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    C ⥤ Φ.ContinuousPresheaf :=
  Φ.IsContinuous.lift CategoryTheory.yoneda fun X i ↦
    isContinuousOfSize_yonedaObj X (Φ.J i) (Φ.diag i) (Φ.cocone i) (Φ.isColimit i)

/-- `Φ.yoneda` is full. -/
instance instFullYoneda.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    Φ.yoneda.Full :=
  Functor.Full.of_comp_faithful_iso (Φ.IsContinuous.liftCompιIso CategoryTheory.yoneda _)

/-- `Φ.yoneda` is faithful. -/
instance instFaithfulYoneda.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    Φ.yoneda.Faithful :=
  Functor.Faithful.of_comp_iso (Φ.IsContinuous.liftCompιIso CategoryTheory.yoneda _)

/-- `Φ.yoneda` is dense. -/
instance instIsDenseYoneda.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C) :
    Φ.yoneda.IsDense :=
  Functor.IsDense.of_fullyFaithful_restrictedYoneda'
    ((Φ.IsContinuous.fullyFaithfulι).ofIso (restrictedYonedaLiftIso Φ.IsContinuous _).symm)

/-- `Φ.yoneda` maps every cocone `Φ.cocone i` in `Φ` to a colimit cocone in
`Φ.ContinuousPresheaf`. -/
noncomputable def isColimitYonedaMapCocone.{u} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) (i : Φ.ι) :
    IsColimit (Φ.yoneda.mapCocone (Φ.cocone i)) :=
  isColimitLiftYonedaMapCocone Φ.IsContinuous _ fun P ↦ (Φ.isContinuous_iff _).mp P.property i

/-- `Φ.yoneda` preserves the colimit of `Φ.diag i` for every `i : Φ.ι`. -/
theorem preservesColimit_yoneda.{u} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C)
    (i : Φ.ι) : PreservesColimit (Φ.diag i) Φ.yoneda :=
  preservesColimit_of_preserves_colimit_cocone (Φ.isColimit i) (Φ.isColimitYonedaMapCocone i)

/-- If `F : C ⥤ E` preserves every colimit in `Φ`, then `(restrictedYoneda F).obj e` is
`Φ`-continuous for every `e : E`. -/
theorem isContinuous_restrictedYoneda_obj.{u, u₃} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) {E : Type u₃} [Category.{u} E] (F : C ⥤ E)
    (hF : ∀ i : Φ.ι, PreservesColimit (Φ.diag i) F) (e : E) :
    Φ.IsContinuous ((restrictedYoneda F).obj e) := fun i ↦
  let _ := hF i
  nonempty_isLimit_restrictedYoneda_mapCone F (Φ.isColimit i) e

/-- Restricted Yoneda nerve into `Φ.ContinuousPresheaf` for any functor `F : C ⥤ E` preserving
all colimits in `Φ`. -/
def nerve.{u, u₃} {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C)
    {E : Type u₃} [Category.{u} E] (F : C ⥤ E)
    (hF : ∀ i : Φ.ι, PreservesColimit (Φ.diag i) F) :
    E ⥤ Φ.ContinuousPresheaf :=
  Φ.IsContinuous.lift (restrictedYoneda F) (Φ.isContinuous_restrictedYoneda_obj F hF)

/-- Universal adjunction `Φ.yoneda.leftKanExtension F ⊣ Φ.nerve F` for any cocomplete `E`
(`Category.{u} E`) and any `F : C ⥤ E` preserving the colimits in `Φ`. -/
noncomputable def leftKanExtensionAdjunction.{u, u₃} {C : Type u} [SmallCategory C]
    (Φ : ColimitCoconeFamily C) {E : Type u₃} [Category.{u} E] [HasColimits E]
    (F : C ⥤ E) (hF : ∀ i : Φ.ι, PreservesColimit (Φ.diag i) F) :
    Φ.yoneda.leftKanExtension F ⊣ Φ.nerve F hF :=
  liftYonedaLeftKanAdjunction Φ.IsContinuous _ F (Φ.isContinuous_restrictedYoneda_obj F hF)

/-- **Kelly Theorem 6.23 (Free `Φ`-cocompletion)**: whenever `Φ : ColimitCoconeFamily C` generates
all continuous presheaves (`Φ.IsContinuous = Presheaf.IsContinuous C`),
`(Presheaf.ContinuousPresheaf C, Presheaf.continuousYoneda C)` is reflective in `Cᵒᵖ ⥤ Type u`,
cocomplete, and is a free conservative cocompletion of `C`. -/
theorem isFreeConservativeCocompletionFor_of_eq_isContinuous.{u, u₃}
    {C : Type u} [SmallCategory C] (Φ : ColimitCoconeFamily C)
    (hgen : Φ.IsContinuous = Presheaf.IsContinuous C) :
    IsFreeConservativeCocompletionFor.{u, u, u, u₃} (continuousYoneda C) := by
  have : HasColimits Φ.ContinuousPresheaf := Φ.hasColimits
  let e : Φ.ContinuousPresheaf ≌ Presheaf.ContinuousPresheaf C :=
    ObjectProperty.fullSubcategoryCongr hgen
  have : HasColimits (Presheaf.ContinuousPresheaf C) :=
    { has_colimits_of_shape := fun _ _ ↦ Adjunction.hasColimitsOfShape_of_equivalence e.inverse }
  exact isFreeConservativeCocompletionFor_continuousYoneda C

end ColimitCoconeFamily

end CategoryTheory.Presheaf

end KellyOrthogonalReflection

section Witnesses

namespace CategoryTheory.Presheaf

private def finThreeMaxDiag : Discrete (ULift.{0} Bool) ⥤ Fin 3 :=
  Discrete.functor (fun b ↦ if b.down then (0 : Fin 3) else 1)

private def finThreeMaxCocone : Cocone finThreeMaxDiag where
  pt := (1 : Fin 3)
  ι := Discrete.natTrans fun b ↦ homOfLE (by
    rcases b with ⟨_ | _⟩ <;> decide)

private def isColimitFinThreeMaxCocone : IsColimit finThreeMaxCocone where
  desc s := homOfLE (leOfHom (s.ι.app ⟨ULift.up false⟩))
  fac _ b := by
    rcases b with ⟨_ | _⟩ <;> exact Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private def finThreeMaxFamily : ColimitCoconeFamily.{0} (Fin 3) where
  ι := PUnit
  J _ := Discrete (ULift.{0} Bool)
  diag _ := finThreeMaxDiag
  cocone _ := finThreeMaxCocone
  isColimit _ := isColimitFinThreeMaxCocone

/-- Positive witness: the constant `PUnit` presheaf on `Fin 3` sends the coproduct `0 ⊔ 1 = 1`
in `Fin 3` to a limit cone (product `PUnit × PUnit ≃ PUnit`). -/
theorem isContinuous_const_punit_finThreeMax :
    ∃ F : ColimitCoconeFamily.{0} (Fin 3),
      F.IsContinuous ((Functor.const (Fin 3)ᵒᵖ).obj PUnit) := by
  refine ⟨finThreeMaxFamily, fun _ ↦ ?_⟩
  rw [Types.isLimit_iff_bijective_sectionOfCone]
  refine ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨PUnit.unit, rfl⟩⟩

/-- Negative witness: the constant `Bool` presheaf on `Fin 3` does not send the coproduct
`0 ⊔ 1 = 1` to a limit cone (`Bool` is not in bijection with `Bool × Bool`). -/
theorem not_isContinuous_const_bool_finThreeMax :
    ∃ F : ColimitCoconeFamily.{0} (Fin 3),
      ¬ F.IsContinuous ((Functor.const (Fin 3)ᵒᵖ).obj Bool) := by
  refine ⟨finThreeMaxFamily, fun h ↦ ?_⟩
  obtain ⟨hl⟩ := h PUnit.unit
  have hbij := (Types.isLimit_iff_bijective_sectionOfCone
    (((Functor.const (Fin 3)ᵒᵖ).obj Bool).mapCone finThreeMaxCocone.op)).mp ⟨hl⟩
  let s : (finThreeMaxDiag.op ⋙ (Functor.const (Fin 3)ᵒᵖ).obj Bool).sections :=
    { val := fun b ↦ b.unop.as.down
      property := fun {x y} f ↦ by
        rcases x with ⟨⟨x⟩⟩
        rcases y with ⟨⟨y⟩⟩
        have hxy : x = y := ULift.ext (by simpa using (Discrete.eq_of_hom f.unop).symm)
        subst hxy
        rfl }
  obtain ⟨x, hx⟩ := hbij.2 s
  have h0 : x = true := by
    simpa [Types.sectionOfCone, s] using congrFun (congrArg Subtype.val hx) (op ⟨ULift.up true⟩)
  have h1 : x = false := by
    simpa [Types.sectionOfCone, s] using congrFun (congrArg Subtype.val hx) (op ⟨ULift.up false⟩)
  exact Bool.false_ne_true (h1.symm.trans h0)

end CategoryTheory.Presheaf

end Witnesses
