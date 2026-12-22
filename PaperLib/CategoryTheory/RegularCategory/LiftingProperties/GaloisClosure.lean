module

public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Ordinary Diagonal Lifting Galois Closure and Saturated Morphism Properties

This module develops the antitone Galois calculus of ordinary left and right lifting classes
(`CategoryTheory.MorphismProperty.llp` and `CategoryTheory.MorphismProperty.rlp`), self-lifting
rigidity, transfer of lifting classes along adjunctions and equivalences of categories, and the
theory of left and right saturated morphism properties
(`PaperLib.CategoryTheory.MorphismProperty.IsLeftSaturated` and
`PaperLib.CategoryTheory.MorphismProperty.IsRightSaturated`).

## Main declarations
- `PaperLib.CategoryTheory.hasLiftingProperty_self_iff`: a morphism has the diagonal lifting
  property against itself if and only if it is an isomorphism.
- `PaperLib.CategoryTheory.MorphismProperty.le_rlp_llp`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_inf_rlp_llp`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_llp_inf_rlp`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_bot`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_bot`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_top`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_top`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_isomorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_isomorphisms`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_iSup`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_sup`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_sup`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_op`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_op`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_unop`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_unop`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_isoClosure`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_isoClosure`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_retracts`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_pullbacks`: Galois boundary, join, opposite, and
  generator closure identities for ordinary lifting classes.
- `PaperLib.CategoryTheory.Adjunction.llp_strictMap`,
  `PaperLib.CategoryTheory.Adjunction.rlp_map`,
  `PaperLib.CategoryTheory.Adjunction.llp_map`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_map_of_isEquivalence`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_map_of_isEquivalence`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_inverseImage_of_isEquivalence`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_inverseImage_of_isEquivalence`: transfer of `llp`
  and `rlp` along adjunctions and equivalences of categories.
- `PaperLib.CategoryTheory.MorphismProperty.IsLeftSaturated`,
  `PaperLib.CategoryTheory.MorphismProperty.IsRightSaturated`,
  `PaperLib.CategoryTheory.MorphismProperty.saturatedOrderIso`: left and right saturated morphism
  properties, their characterizations, categorical stability properties, intersection and duality
  closure, and their order-reversing bijection.
- `PaperLib.CategoryTheory.hasLiftingProperty_of_mono_of_epi_type`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_epimorphisms_type`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_monomorphisms_type`,
  `PaperLib.CategoryTheory.MorphismProperty.llp_monomorphisms_type`,
  `PaperLib.CategoryTheory.MorphismProperty.rlp_epimorphisms_type`,
  `PaperLib.CategoryTheory.MorphismProperty.exists_nontrivial_isLeftSaturated`,
  `PaperLib.CategoryTheory.MorphismProperty.exists_not_isLeftSaturated`,
  `PaperLib.CategoryTheory.MorphismProperty.exists_nontrivial_isRightSaturated`,
  `PaperLib.CategoryTheory.MorphismProperty.exists_not_isRightSaturated`: lifting of monomorphisms
  against epimorphisms in `Type u`, saturation of `monomorphisms (Type u)` and
  `epimorphisms (Type u)`, and non-vacuity and non-tautology witnesses.

## Source correspondence (inside `namespace PaperLib.CategoryTheory`)
- module overview and scope.
- `MorphismProperty.llp_def`,
  `MorphismProperty.rlp_def`, `MorphismProperty.mem_llp_iff`, `MorphismProperty.mem_rlp_iff`,
  `MorphismProperty.IsLeftSaturated`, `MorphismProperty.isLeftSaturated_iff`,
  `MorphismProperty.isLeftSaturated_def`, `MorphismProperty.IsRightSaturated`,
  `MorphismProperty.isRightSaturated_iff`, `MorphismProperty.isRightSaturated_def`.
- `hasLiftingProperty_self_iff`,
  `MorphismProperty.isomorphisms_le_llp`, `MorphismProperty.isomorphisms_le_rlp`,
  `MorphismProperty.inf_rlp_le_isomorphisms`, `MorphismProperty.llp_inf_le_isomorphisms`,
  `MorphismProperty.llp_inf_rlp_llp`, `MorphismProperty.rlp_llp_inf_rlp`,
  `MorphismProperty.llp_bot`, `MorphismProperty.rlp_bot`, `MorphismProperty.llp_top`,
  `MorphismProperty.rlp_top`, `MorphismProperty.llp_isomorphisms`,
  `MorphismProperty.rlp_isomorphisms`, `MorphismProperty.le_rlp_llp`, `MorphismProperty.llp_iSup`,
  `MorphismProperty.llp_sup`, `MorphismProperty.rlp_sup`, `MorphismProperty.llp_op`,
  `MorphismProperty.rlp_op`, `MorphismProperty.llp_unop`, `MorphismProperty.rlp_unop`,
  `MorphismProperty.llp_isoClosure`, `MorphismProperty.rlp_isoClosure`,
  `MorphismProperty.llp_retracts`, `MorphismProperty.llp_pullbacks`,
  `Adjunction.llp_strictMap`, `Adjunction.rlp_map`, `Adjunction.llp_map`,
  `MorphismProperty.llp_map_of_isEquivalence`, `MorphismProperty.rlp_map_of_isEquivalence`,
  `MorphismProperty.llp_inverseImage_of_isEquivalence`,
  `MorphismProperty.rlp_inverseImage_of_isEquivalence`.
- `MorphismProperty.IsLeftSaturated.llp_rlp`,
  `MorphismProperty.isLeftSaturated_iff_llp_rlp_le`,
  `MorphismProperty.isLeftSaturated_iff_exists_eq_llp`, `MorphismProperty.IsRightSaturated.rlp_llp`,
  `MorphismProperty.isRightSaturated_iff_rlp_llp_le`,
  `MorphismProperty.isRightSaturated_iff_exists_eq_rlp`, `MorphismProperty.instIsLeftSaturatedLlp`,
  `MorphismProperty.instIsRightSaturatedRlp`, `MorphismProperty.instIsLeftSaturatedIsomorphisms`,
  `MorphismProperty.instIsRightSaturatedIsomorphisms`, `MorphismProperty.instIsLeftSaturatedTop`,
  `MorphismProperty.instIsRightSaturatedTop`, `MorphismProperty.IsLeftSaturated.isomorphisms_le`,
  `MorphismProperty.IsLeftSaturated.isStableUnderRetracts`,
  `MorphismProperty.IsLeftSaturated.respectsIso`,
  `MorphismProperty.IsLeftSaturated.isMultiplicative`,
  `MorphismProperty.IsLeftSaturated.isStableUnderCobaseChange`,
  `MorphismProperty.IsLeftSaturated.isStableUnderCoproductsOfShape`,
  `MorphismProperty.IsLeftSaturated.isStableUnderCoproducts`,
  `MorphismProperty.IsLeftSaturated.isStableUnderTransfiniteCompositionOfShape`,
  `MorphismProperty.IsLeftSaturated.isStableUnderTransfiniteComposition`,
  `MorphismProperty.IsRightSaturated.isomorphisms_le`,
  `MorphismProperty.IsRightSaturated.isStableUnderRetracts`,
  `MorphismProperty.IsRightSaturated.respectsIso`,
  `MorphismProperty.IsRightSaturated.isMultiplicative`,
  `MorphismProperty.IsRightSaturated.isStableUnderBaseChange`,
  `MorphismProperty.IsRightSaturated.isStableUnderProductsOfShape`,
  `MorphismProperty.IsLeftSaturated.iInf`, `MorphismProperty.IsLeftSaturated.inf`,
  `MorphismProperty.IsRightSaturated.iInf`, `MorphismProperty.IsRightSaturated.inf`,
  `MorphismProperty.IsLeftSaturated.op`, `MorphismProperty.IsRightSaturated.op`,
  `MorphismProperty.IsLeftSaturated.unop`, `MorphismProperty.IsRightSaturated.unop`,
  `MorphismProperty.isLeftSaturated_op_iff`, `MorphismProperty.isRightSaturated_op_iff`,
  `MorphismProperty.saturatedOrderIso`, `hasLiftingProperty_of_mono_of_epi_type`,
  `MorphismProperty.llp_epimorphisms_type`, `MorphismProperty.rlp_monomorphisms_type`,
  `MorphismProperty.llp_monomorphisms_type`, `MorphismProperty.rlp_epimorphisms_type`,
  `MorphismProperty.instIsLeftSaturatedMonomorphismsType`,
  `MorphismProperty.instIsRightSaturatedMonomorphismsType`,
  `MorphismProperty.instIsLeftSaturatedEpimorphismsType`,
  `MorphismProperty.instIsRightSaturatedEpimorphismsType`,
  `MorphismProperty.not_isLeftSaturated_bot`, `MorphismProperty.not_isRightSaturated_bot`,
  `MorphismProperty.not_isLeftSaturated_single_of_nontrivial`,
  `MorphismProperty.not_isRightSaturated_single_of_nontrivial`,
  `MorphismProperty.not_isLeftSaturated_single_type`,
  `MorphismProperty.not_isRightSaturated_single_type`,
  `MorphismProperty.not_isLeftSaturated_single_ulift_bool`,
  `MorphismProperty.not_isRightSaturated_single_ulift_bool`,
  `MorphismProperty.exists_nontrivial_isLeftSaturated`,
  `MorphismProperty.exists_not_isLeftSaturated`,
  `MorphismProperty.exists_nontrivial_isRightSaturated`,
  `MorphismProperty.exists_not_isRightSaturated`.
-/

public section

universe w v v' u u'

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace PaperLib.CategoryTheory

section SelfLifting

variable {C : Type*} [Category* C]

/-- A morphism has the diagonal lifting property against itself if and only if it is an
isomorphism. -/
@[grind =]
theorem hasLiftingProperty_self_iff {X Y : C} (f : X ⟶ Y) :
    HasLiftingProperty f f ↔ IsIso f := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have sq : CommSq (𝟙 X) f f (𝟙 Y) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

end SelfLifting

section GaloisCalculus

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

/-- Definitional unfolding of `MorphismProperty.llp`. -/
lemma llp_def (T : MorphismProperty C) :
    T.llp = fun _ _ f ↦ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasLiftingProperty f g := rfl

/-- Definitional unfolding of `MorphismProperty.rlp`. -/
lemma rlp_def (T : MorphismProperty C) :
    T.rlp = fun _ _ f ↦ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasLiftingProperty g f := rfl

/-- Pointwise membership characterization of `T.llp`. -/
@[grind =]
lemma mem_llp_iff {T : MorphismProperty C} {A B : C} {f : A ⟶ B} :
    T.llp f ↔ ∀ ⦃X Y : C⦄ (g : X ⟶ Y), T g → HasLiftingProperty f g := Iff.rfl

/-- Pointwise membership characterization of `T.rlp`. -/
@[grind =]
lemma mem_rlp_iff {T : MorphismProperty C} {X Y : C} {f : X ⟶ Y} :
    T.rlp f ↔ ∀ ⦃A B : C⦄ (g : A ⟶ B), T g → HasLiftingProperty g f := Iff.rfl

/-- Dual unit inequality `S ≤ S.llp.rlp` of the ordinary lifting Galois connection. -/
lemma le_rlp_llp (S : MorphismProperty C) : S ≤ S.llp.rlp :=
  (S.llp.le_llp_iff_le_rlp S).mp le_rfl

/-- Every left lifting class `T.llp` contains all isomorphisms in `C`. -/
lemma isomorphisms_le_llp (T : MorphismProperty C) : isomorphisms C ≤ T.llp :=
  fun _ _ i (_ : IsIso i) ↦ T.llp_of_isIso i

/-- Every right lifting class `T.rlp` contains all isomorphisms in `C`. -/
lemma isomorphisms_le_rlp (T : MorphismProperty C) : isomorphisms C ≤ T.rlp :=
  fun _ _ p (_ : IsIso p) ↦ T.rlp_of_isIso p

/-- Any morphism belonging to both `S` and `S.rlp` is an isomorphism. -/
lemma inf_rlp_le_isomorphisms (S : MorphismProperty C) : S ⊓ S.rlp ≤ isomorphisms C :=
  fun _ _ f ⟨hf₁, hf₂⟩ ↦ (hasLiftingProperty_self_iff f).mp (hf₂ f hf₁)

/-- Any morphism belonging to both `T.llp` and `T` is an isomorphism. -/
lemma llp_inf_le_isomorphisms (T : MorphismProperty C) : T.llp ⊓ T ≤ isomorphisms C :=
  fun _ _ f ⟨hf₁, hf₂⟩ ↦ (hasLiftingProperty_self_iff f).mp (hf₁ f hf₂)

/-- The intersection of `T.llp` with `T.llp.rlp` is `isomorphisms C`. -/
@[simp, grind =]
lemma llp_inf_rlp_llp (T : MorphismProperty C) : T.llp ⊓ T.llp.rlp = isomorphisms C :=
  le_antisymm (inf_rlp_le_isomorphisms T.llp)
    (le_inf (isomorphisms_le_llp T) (isomorphisms_le_rlp T.llp))

/-- The intersection of `S.rlp.llp` with `S.rlp` is `isomorphisms C`. -/
@[simp, grind =]
lemma rlp_llp_inf_rlp (S : MorphismProperty C) : S.rlp.llp ⊓ S.rlp = isomorphisms C :=
  le_antisymm (llp_inf_le_isomorphisms S.rlp)
    (le_inf (isomorphisms_le_llp S.rlp) (isomorphisms_le_rlp S))

/-- The left lifting class of `⊥` is `⊤`. -/
@[simp, grind =]
lemma llp_bot : (⊥ : MorphismProperty C).llp = ⊤ :=
  (gc_llp_rlp (C := C)).l_bot

/-- The right lifting class of `⊥` is `⊤`. -/
@[simp, grind =]
lemma rlp_bot : (⊥ : MorphismProperty C).rlp = ⊤ :=
  (gc_llp_rlp (C := C)).u_top

/-- The left lifting class of `⊤` is `isomorphisms C`. -/
@[simp, grind =]
lemma llp_top : (⊤ : MorphismProperty C).llp = isomorphisms C :=
  le_antisymm (fun _ _ f hf ↦ (hasLiftingProperty_self_iff f).mp (hf f trivial))
    (isomorphisms_le_llp ⊤)

/-- The right lifting class of `⊤` is `isomorphisms C`. -/
@[simp, grind =]
lemma rlp_top : (⊤ : MorphismProperty C).rlp = isomorphisms C :=
  le_antisymm (fun _ _ f hf ↦ (hasLiftingProperty_self_iff f).mp (hf f trivial))
    (isomorphisms_le_rlp ⊤)

/-- The left lifting class of `isomorphisms C` is `⊤`. -/
@[simp, grind =]
lemma llp_isomorphisms : (isomorphisms C).llp = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ _ _ (_ : IsIso _) ↦ inferInstance

/-- The right lifting class of `isomorphisms C` is `⊤`. -/
@[simp, grind =]
lemma rlp_isomorphisms : (isomorphisms C).rlp = ⊤ :=
  eq_top_iff.mpr fun _ _ _ _ _ _ _ (_ : IsIso _) ↦ inferInstance

/-- `llp` converts indexed suprema into indexed infima. -/
@[simp, grind =]
lemma llp_iSup {ι : Sort*} (T : ι → MorphismProperty C) : (⨆ i, T i).llp = ⨅ i, (T i).llp :=
  gc_llp_rlp.l_iSup

/-- `llp` converts binary suprema into binary infima. -/
@[simp, grind =]
lemma llp_sup (S T : MorphismProperty C) : (S ⊔ T).llp = S.llp ⊓ T.llp :=
  gc_llp_rlp.l_sup

/-- `rlp` converts binary suprema into binary infima. -/
@[simp, grind =]
lemma rlp_sup (S T : MorphismProperty C) : (S ⊔ T).rlp = S.rlp ⊓ T.rlp :=
  gc_llp_rlp.u_inf

/-- The left lifting class of `T.op` in `Cᵒᵖ` is `T.rlp.op`. -/
@[simp, grind =]
lemma llp_op (T : MorphismProperty C) : T.op.llp = T.rlp.op := by
  ext A B f
  exact ⟨fun h X Y g hg ↦ (h g.op hg).unop, fun h X Y g hg ↦ (h g.unop hg).op⟩

/-- The right lifting class of `S.op` in `Cᵒᵖ` is `S.llp.op`. -/
@[simp, grind =]
lemma rlp_op (S : MorphismProperty C) : S.op.rlp = S.llp.op := by
  ext A B f
  exact ⟨fun h X Y g hg ↦ (h g.op hg).unop, fun h X Y g hg ↦ (h g.unop hg).op⟩

/-- The left lifting class of `T.unop` in `C` is `T.rlp.unop`. -/
@[simp, grind =]
lemma llp_unop (T : MorphismProperty Cᵒᵖ) : T.unop.llp = T.rlp.unop := by
  ext A B f
  exact ⟨fun h X Y g hg ↦ (h g.unop hg).op, fun h X Y g hg ↦ (h g.op hg).unop⟩

/-- The right lifting class of `S.unop` in `C` is `S.llp.unop`. -/
@[simp, grind =]
lemma rlp_unop (S : MorphismProperty Cᵒᵖ) : S.unop.rlp = S.llp.unop := by
  ext A B f
  exact ⟨fun h X Y g hg ↦ (h g.unop hg).op, fun h X Y g hg ↦ (h g.op hg).unop⟩

/-- Closing `T` under arrow isomorphisms leaves `T.llp` unchanged. -/
@[simp, grind =]
lemma llp_isoClosure (T : MorphismProperty C) : T.isoClosure.llp = T.llp :=
  le_antisymm (antitone_llp (le_isoClosure T))
    ((le_llp_iff_le_rlp _ _).mpr ((isoClosure_le_iff T T.llp.rlp).mpr (le_rlp_llp T)))

/-- Closing `S` under arrow isomorphisms leaves `S.rlp` unchanged. -/
@[simp, grind =]
lemma rlp_isoClosure (S : MorphismProperty C) : S.isoClosure.rlp = S.rlp :=
  le_antisymm (antitone_rlp (le_isoClosure S))
    ((le_llp_iff_le_rlp _ _).mp ((isoClosure_le_iff S S.rlp.llp).mpr S.le_llp_rlp))

/-- Closing `T` under arrow retracts leaves `T.llp` unchanged. -/
@[simp, grind =]
lemma llp_retracts (T : MorphismProperty C) : T.retracts.llp = T.llp :=
  le_antisymm (antitone_llp T.le_retracts)
    ((le_llp_iff_le_rlp _ _).mpr (retracts_le_iff.mpr (le_rlp_llp T)))

/-- Closing `T` under pullbacks leaves `T.llp` unchanged. -/
@[simp, grind =]
lemma llp_pullbacks (T : MorphismProperty C) : T.pullbacks.llp = T.llp :=
  le_antisymm (antitone_llp T.le_pullbacks)
    ((le_llp_iff_le_rlp _ _).mpr ((pullbacks_monotone (le_rlp_llp T)).trans T.llp.rlp.pullbacks_le))

end MorphismProperty

namespace Adjunction

open _root_.CategoryTheory.MorphismProperty MorphismProperty

variable {F : C ⥤ D} {G : D ⥤ C}

/-- Under an adjunction `F ⊣ G`, a morphism has the left lifting property against `T.strictMap G`
if and only if its image under `F` has the left lifting property against `T`. -/
theorem llp_strictMap (adj : F ⊣ G) (T : MorphismProperty D) :
    (T.strictMap G).llp = T.llp.inverseImage F := by
  ext A B i
  exact ⟨fun hi X Y p hp ↦ (adj.hasLiftingProperty_iff i p).mpr (hi _ ⟨hp⟩),
    fun hi _ _ _ ⟨hp⟩ ↦ (adj.hasLiftingProperty_iff i _).mp (hi _ hp)⟩

/-- Under an adjunction `F ⊣ G`, the right lifting class against the essential arrow image
`S.map F` coincides with `S.rlp.inverseImage G`. -/
theorem rlp_map (adj : F ⊣ G) (S : MorphismProperty C) :
    (S.map F).rlp = S.rlp.inverseImage G := by
  rw [map_eq_isoClosure, rlp_isoClosure, adj.rlp_strictMap]

/-- Under an adjunction `F ⊣ G`, the left lifting class against the essential arrow image
`T.map G` coincides with `T.llp.inverseImage F`. -/
theorem llp_map (adj : F ⊣ G) (T : MorphismProperty D) :
    (T.map G).llp = T.llp.inverseImage F := by
  rw [map_eq_isoClosure, llp_isoClosure, llp_strictMap adj]

end Adjunction

/-- Pushing forward along an equivalence of categories commutes with `llp`. -/
theorem MorphismProperty.llp_map_of_isEquivalence (E : C ⥤ D) [E.IsEquivalence]
    (T : MorphismProperty C) : (T.map E).llp = T.llp.map E := by
  change (T.map E.asEquivalence.symm.inverse).llp = T.llp.map E.asEquivalence.functor
  rw [Adjunction.llp_map E.asEquivalence.symm.toAdjunction]
  exact T.llp.inverseImage_equivalence_functor_eq_map_inverse E.asEquivalence

/-- Pushing forward along an equivalence of categories commutes with `rlp`. -/
theorem MorphismProperty.rlp_map_of_isEquivalence (E : C ⥤ D) [E.IsEquivalence]
    (S : MorphismProperty C) : (S.map E).rlp = S.rlp.map E := by
  change (S.map E.asEquivalence.functor).rlp = S.rlp.map E.asEquivalence.functor
  rw [Adjunction.rlp_map E.asEquivalence.toAdjunction,
    S.rlp.inverseImage_equivalence_functor_eq_map_inverse E.asEquivalence]

/-- Pulling back an isomorphism-invariant morphism property along an equivalence of categories
commutes with `llp`. -/
theorem MorphismProperty.llp_inverseImage_of_isEquivalence (E : C ⥤ D) [E.IsEquivalence]
    (W : MorphismProperty D) [W.RespectsIso] :
    (W.inverseImage E).llp = W.llp.inverseImage E := by
  change (W.inverseImage E.asEquivalence.functor).llp =
    W.llp.inverseImage E.asEquivalence.functor
  rw [W.inverseImage_equivalence_inverse_eq_map_functor E.asEquivalence, llp_map_of_isEquivalence,
    ← W.llp.inverseImage_equivalence_inverse_eq_map_functor E.asEquivalence]

/-- Pulling back an isomorphism-invariant morphism property along an equivalence of categories
commutes with `rlp`. -/
theorem MorphismProperty.rlp_inverseImage_of_isEquivalence (E : C ⥤ D) [E.IsEquivalence]
    (W : MorphismProperty D) [W.RespectsIso] :
    (W.inverseImage E).rlp = W.rlp.inverseImage E := by
  change (W.inverseImage E.asEquivalence.functor).rlp =
    W.rlp.inverseImage E.asEquivalence.functor
  rw [W.inverseImage_equivalence_inverse_eq_map_functor E.asEquivalence, rlp_map_of_isEquivalence,
    ← W.rlp.inverseImage_equivalence_inverse_eq_map_functor E.asEquivalence]

end GaloisCalculus

section SaturatedClasses

variable {C : Type u} [Category.{v} C]

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

/-- A morphism property `S` on `C` is left saturated if it is fixed by the lifting closure
operator `S ↦ S.rlp.llp`. -/
class IsLeftSaturated (S : MorphismProperty C) : Prop where
  /-- A left saturated morphism property equals the left lifting class of its right lifting
  class. -/
  llp_rlp_eq : S.rlp.llp = S

/-- Equivalence unfolding `PaperLib.CategoryTheory.MorphismProperty.IsLeftSaturated`. -/
@[grind =]
lemma isLeftSaturated_iff (S : MorphismProperty C) :
    IsLeftSaturated S ↔ S.rlp.llp = S :=
  ⟨fun h ↦ h.llp_rlp_eq, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `PaperLib.CategoryTheory.MorphismProperty.IsLeftSaturated`. -/
lemma isLeftSaturated_def (S : MorphismProperty C) :
    IsLeftSaturated S = (S.rlp.llp = S) :=
  propext (isLeftSaturated_iff S)

/-- For a left saturated morphism property `S`, `S.rlp.llp = S`. -/
@[simp, grind =]
theorem IsLeftSaturated.llp_rlp (S : MorphismProperty C) [h : IsLeftSaturated S] :
    S.rlp.llp = S :=
  h.llp_rlp_eq

/-- `S` is left saturated if and only if `S.rlp.llp ≤ S`. -/
theorem isLeftSaturated_iff_llp_rlp_le (S : MorphismProperty C) :
    IsLeftSaturated S ↔ S.rlp.llp ≤ S :=
  ⟨fun h ↦ h.llp_rlp.le, fun h ↦ ⟨le_antisymm h S.le_llp_rlp⟩⟩

/-- `S` is left saturated if and only if `S = T.llp` for some morphism property `T`. -/
theorem isLeftSaturated_iff_exists_eq_llp (S : MorphismProperty C) :
    IsLeftSaturated S ↔ ∃ T : MorphismProperty C, S = T.llp :=
  ⟨fun h ↦ ⟨S.rlp, h.llp_rlp.symm⟩, fun ⟨T, hT⟩ ↦ ⟨by rw [hT, llp_rlp_llp]⟩⟩

/-- A morphism property `T` on `C` is right saturated if it is fixed by the lifting closure
operator `T ↦ T.llp.rlp`. -/
class IsRightSaturated (T : MorphismProperty C) : Prop where
  /-- A right saturated morphism property equals the right lifting class of its left lifting
  class. -/
  rlp_llp_eq : T.llp.rlp = T

/-- Equivalence unfolding `PaperLib.CategoryTheory.MorphismProperty.IsRightSaturated`. -/
@[grind =]
lemma isRightSaturated_iff (T : MorphismProperty C) :
    IsRightSaturated T ↔ T.llp.rlp = T :=
  ⟨fun h ↦ h.rlp_llp_eq, fun h ↦ ⟨h⟩⟩

/-- Propositional equality unfolding `PaperLib.CategoryTheory.MorphismProperty.IsRightSaturated`. -/
lemma isRightSaturated_def (T : MorphismProperty C) :
    IsRightSaturated T = (T.llp.rlp = T) :=
  propext (isRightSaturated_iff T)

/-- For a right saturated morphism property `T`, `T.llp.rlp = T`. -/
@[simp, grind =]
theorem IsRightSaturated.rlp_llp (T : MorphismProperty C) [h : IsRightSaturated T] :
    T.llp.rlp = T :=
  h.rlp_llp_eq

/-- `T` is right saturated if and only if `T.llp.rlp ≤ T`. -/
theorem isRightSaturated_iff_rlp_llp_le (T : MorphismProperty C) :
    IsRightSaturated T ↔ T.llp.rlp ≤ T :=
  ⟨fun h ↦ h.rlp_llp.le, fun h ↦ ⟨le_antisymm h (le_rlp_llp T)⟩⟩

/-- `T` is right saturated if and only if `T = S.rlp` for some morphism property `S`. -/
theorem isRightSaturated_iff_exists_eq_rlp (T : MorphismProperty C) :
    IsRightSaturated T ↔ ∃ S : MorphismProperty C, T = S.rlp :=
  ⟨fun h ↦ ⟨T.llp, h.rlp_llp.symm⟩, fun ⟨S, hS⟩ ↦ ⟨by rw [hS, rlp_llp_rlp]⟩⟩

/-- Every left lifting class `W.llp` is left saturated. -/
instance instIsLeftSaturatedLlp (W : MorphismProperty C) : IsLeftSaturated W.llp where
  llp_rlp_eq := W.llp_rlp_llp

/-- Every right lifting class `W.rlp` is right saturated. -/
instance instIsRightSaturatedRlp (W : MorphismProperty C) : IsRightSaturated W.rlp where
  rlp_llp_eq := W.rlp_llp_rlp

/-- The class `isomorphisms C` of all isomorphisms in `C` is left saturated. -/
instance instIsLeftSaturatedIsomorphisms : IsLeftSaturated (isomorphisms C) where
  llp_rlp_eq := by rw [rlp_isomorphisms, llp_top]

/-- The class `isomorphisms C` of all isomorphisms in `C` is right saturated. -/
instance instIsRightSaturatedIsomorphisms : IsRightSaturated (isomorphisms C) where
  rlp_llp_eq := by rw [llp_isomorphisms, rlp_top]

/-- The top morphism property `⊤` of all morphisms in `C` is left saturated. -/
instance instIsLeftSaturatedTop : IsLeftSaturated (⊤ : MorphismProperty C) where
  llp_rlp_eq := by rw [rlp_top, llp_isomorphisms]

/-- The top morphism property `⊤` of all morphisms in `C` is right saturated. -/
instance instIsRightSaturatedTop : IsRightSaturated (⊤ : MorphismProperty C) where
  rlp_llp_eq := by rw [llp_top, rlp_isomorphisms]

/-- Every left saturated morphism property contains all isomorphisms. -/
theorem IsLeftSaturated.isomorphisms_le (S : MorphismProperty C) [IsLeftSaturated S] :
    isomorphisms C ≤ S := by
  rw [← IsLeftSaturated.llp_rlp S]
  exact isomorphisms_le_llp S.rlp

/-- Every left saturated morphism property is closed under retracts in the arrow category. -/
theorem IsLeftSaturated.isStableUnderRetracts (S : MorphismProperty C) [IsLeftSaturated S] :
    S.IsStableUnderRetracts := by
  rw [← IsLeftSaturated.llp_rlp S]
  infer_instance

/-- Every left saturated morphism property respects isomorphisms. -/
theorem IsLeftSaturated.respectsIso (S : MorphismProperty C) [IsLeftSaturated S] :
    S.RespectsIso := by
  have := IsLeftSaturated.isStableUnderRetracts S
  infer_instance

/-- Every left saturated morphism property contains identities and is closed under composition. -/
theorem IsLeftSaturated.isMultiplicative (S : MorphismProperty C) [IsLeftSaturated S] :
    S.IsMultiplicative := by
  rw [← IsLeftSaturated.llp_rlp S]
  infer_instance

/-- Every left saturated morphism property is stable under cobase change along pushouts. -/
theorem IsLeftSaturated.isStableUnderCobaseChange (S : MorphismProperty C) [IsLeftSaturated S] :
    S.IsStableUnderCobaseChange := by
  rw [← IsLeftSaturated.llp_rlp S]
  infer_instance

/-- Every left saturated morphism property is stable under coproducts indexed by `J`. -/
theorem IsLeftSaturated.isStableUnderCoproductsOfShape (S : MorphismProperty C)
    [IsLeftSaturated S] (J : Type*) : S.IsStableUnderCoproductsOfShape J := by
  rw [← IsLeftSaturated.llp_rlp S]
  infer_instance

/-- Every left saturated morphism property is stable under arbitrary coproducts in universe `w`. -/
theorem IsLeftSaturated.isStableUnderCoproducts (S : MorphismProperty C) [IsLeftSaturated S] :
    IsStableUnderCoproducts.{w} S := by
  rw [← IsLeftSaturated.llp_rlp S]
  infer_instance

/-- Every left saturated morphism property is stable under transfinite compositions of shape `J`. -/
theorem IsLeftSaturated.isStableUnderTransfiniteCompositionOfShape (S : MorphismProperty C)
    [IsLeftSaturated S] (J : Type w) [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] :
    S.IsStableUnderTransfiniteCompositionOfShape J := by
  rw [← IsLeftSaturated.llp_rlp S]
  infer_instance

/-- Every left saturated morphism property is stable under transfinite compositions in universe
`w`. -/
theorem IsLeftSaturated.isStableUnderTransfiniteComposition (S : MorphismProperty C)
    [IsLeftSaturated S] : IsStableUnderTransfiniteComposition.{w} S := by
  rw [← IsLeftSaturated.llp_rlp S]
  infer_instance

/-- Every right saturated morphism property contains all isomorphisms. -/
theorem IsRightSaturated.isomorphisms_le (T : MorphismProperty C) [IsRightSaturated T] :
    isomorphisms C ≤ T := by
  rw [← IsRightSaturated.rlp_llp T]
  exact isomorphisms_le_rlp T.llp

/-- Every right saturated morphism property is closed under retracts in the arrow category. -/
theorem IsRightSaturated.isStableUnderRetracts (T : MorphismProperty C) [IsRightSaturated T] :
    T.IsStableUnderRetracts := by
  rw [← IsRightSaturated.rlp_llp T]
  infer_instance

/-- Every right saturated morphism property respects isomorphisms. -/
theorem IsRightSaturated.respectsIso (T : MorphismProperty C) [IsRightSaturated T] :
    T.RespectsIso := by
  have := IsRightSaturated.isStableUnderRetracts T
  infer_instance

/-- Every right saturated morphism property contains identities and is closed under
composition. -/
theorem IsRightSaturated.isMultiplicative (T : MorphismProperty C) [IsRightSaturated T] :
    T.IsMultiplicative := by
  rw [← IsRightSaturated.rlp_llp T]
  infer_instance

/-- Every right saturated morphism property is stable under base change along pullbacks. -/
theorem IsRightSaturated.isStableUnderBaseChange (T : MorphismProperty C) [IsRightSaturated T] :
    T.IsStableUnderBaseChange := by
  rw [← IsRightSaturated.rlp_llp T]
  infer_instance

/-- Every right saturated morphism property is stable under products indexed by `J`. -/
theorem IsRightSaturated.isStableUnderProductsOfShape (T : MorphismProperty C)
    [IsRightSaturated T] (J : Type*) : T.IsStableUnderProductsOfShape J := by
  rw [← IsRightSaturated.rlp_llp T]
  infer_instance

/-- Arbitrary indexed intersections of left saturated morphism properties are left saturated. -/
theorem IsLeftSaturated.iInf {ι : Sort*} (S : ι → MorphismProperty C)
    [∀ i, IsLeftSaturated (S i)] : IsLeftSaturated (⨅ i, S i) where
  llp_rlp_eq := by
    have h : (⨅ i, S i) = (⨆ i, (S i).rlp).llp := by
      rw [llp_iSup]
      exact iInf_congr fun i ↦ (IsLeftSaturated.llp_rlp (S i)).symm
    rw [h, llp_rlp_llp]

/-- Binary intersections of left saturated morphism properties are left saturated. -/
theorem IsLeftSaturated.inf (S₁ S₂ : MorphismProperty C)
    [IsLeftSaturated S₁] [IsLeftSaturated S₂] : IsLeftSaturated (S₁ ⊓ S₂) where
  llp_rlp_eq := by
    have h : S₁ ⊓ S₂ = (S₁.rlp ⊔ S₂.rlp).llp := by
      rw [llp_sup, IsLeftSaturated.llp_rlp S₁, IsLeftSaturated.llp_rlp S₂]
    rw [h, llp_rlp_llp]

/-- Arbitrary indexed intersections of right saturated morphism properties are right saturated. -/
theorem IsRightSaturated.iInf {ι : Sort*} (T : ι → MorphismProperty C)
    [∀ i, IsRightSaturated (T i)] : IsRightSaturated (⨅ i, T i) where
  rlp_llp_eq := by
    have h : (⨅ i, T i) = (⨆ i, (T i).llp).rlp := by
      rw [rlp_iSup]
      exact iInf_congr fun i ↦ (IsRightSaturated.rlp_llp (T i)).symm
    rw [h, rlp_llp_rlp]

/-- Binary intersections of right saturated morphism properties are right saturated. -/
theorem IsRightSaturated.inf (T₁ T₂ : MorphismProperty C)
    [IsRightSaturated T₁] [IsRightSaturated T₂] : IsRightSaturated (T₁ ⊓ T₂) where
  rlp_llp_eq := by
    have h : T₁ ⊓ T₂ = (T₁.llp ⊔ T₂.llp).rlp := by
      rw [rlp_sup, IsRightSaturated.rlp_llp T₁, IsRightSaturated.rlp_llp T₂]
    rw [h, rlp_llp_rlp]

/-- If `S` is left saturated on `C`, then `S.op` is right saturated on `Cᵒᵖ`. -/
theorem IsLeftSaturated.op (S : MorphismProperty C) [IsLeftSaturated S] :
    IsRightSaturated S.op where
  rlp_llp_eq := by rw [llp_op, rlp_op, IsLeftSaturated.llp_rlp S]

/-- If `T` is right saturated on `C`, then `T.op` is left saturated on `Cᵒᵖ`. -/
theorem IsRightSaturated.op (T : MorphismProperty C) [IsRightSaturated T] :
    IsLeftSaturated T.op where
  llp_rlp_eq := by rw [rlp_op, llp_op, IsRightSaturated.rlp_llp T]

/-- If `S` is left saturated on `Cᵒᵖ`, then `S.unop` is right saturated on `C`. -/
theorem IsLeftSaturated.unop (S : MorphismProperty Cᵒᵖ) [IsLeftSaturated S] :
    IsRightSaturated S.unop where
  rlp_llp_eq := by rw [llp_unop, rlp_unop, IsLeftSaturated.llp_rlp S]

/-- If `T` is right saturated on `Cᵒᵖ`, then `T.unop` is left saturated on `C`. -/
theorem IsRightSaturated.unop (T : MorphismProperty Cᵒᵖ) [IsRightSaturated T] :
    IsLeftSaturated T.unop where
  llp_rlp_eq := by rw [rlp_unop, llp_unop, IsRightSaturated.rlp_llp T]

/-- `T.op` is left saturated on `Cᵒᵖ` if and only if `T` is right saturated on `C`. -/
@[grind =]
theorem isLeftSaturated_op_iff (T : MorphismProperty C) :
    IsLeftSaturated T.op ↔ IsRightSaturated T :=
  ⟨fun _ ↦ IsLeftSaturated.unop T.op, fun _ ↦ IsRightSaturated.op T⟩

/-- `S.op` is right saturated on `Cᵒᵖ` if and only if `S` is left saturated on `C`. -/
@[grind =]
theorem isRightSaturated_op_iff (S : MorphismProperty C) :
    IsRightSaturated S.op ↔ IsLeftSaturated S :=
  ⟨fun _ ↦ IsRightSaturated.unop S.op, fun _ ↦ IsLeftSaturated.op S⟩

/-- Mutually inverse order-reversing bijection (`OrderIso` to the order dual) between left
saturated morphism properties and right saturated morphism properties on `C`, given by
`S ↦ S.rlp` and `T ↦ T.llp`. -/
@[expose]
def saturatedOrderIso (C : Type u) [Category.{v} C] :
    {S : MorphismProperty C // IsLeftSaturated S} ≃o
      ({T : MorphismProperty C // IsRightSaturated T})ᵒᵈ where
  toFun S := OrderDual.toDual ⟨S.val.rlp, inferInstance⟩
  invFun T := ⟨(OrderDual.ofDual T).val.llp, inferInstance⟩
  left_inv S := Subtype.ext S.property.llp_rlp_eq
  right_inv T := OrderDual.toDual.injective (Subtype.ext (OrderDual.ofDual T).property.rlp_llp_eq)
  map_rel_iff' {S₁ S₂} :=
    ⟨fun (h : S₂.val.rlp ≤ S₁.val.rlp) ↦
      S₁.property.llp_rlp_eq.symm.le.trans ((antitone_llp h).trans S₂.property.llp_rlp_eq.le),
      fun h ↦ antitone_rlp h⟩

/-- Definitional unfolding of `saturatedOrderIso`. -/
lemma saturatedOrderIso_def (C : Type u) [Category.{v} C] :
    saturatedOrderIso C =
      { toFun := fun S ↦ OrderDual.toDual ⟨S.val.rlp, inferInstance⟩
        invFun := fun T ↦ ⟨(OrderDual.ofDual T).val.llp, inferInstance⟩
        left_inv := fun S ↦ Subtype.ext S.property.llp_rlp_eq
        right_inv := fun T ↦
          OrderDual.toDual.injective (Subtype.ext (OrderDual.ofDual T).property.rlp_llp_eq)
        map_rel_iff' := fun {S₁ S₂} ↦
          ⟨fun (h : S₂.val.rlp ≤ S₁.val.rlp) ↦
            S₁.property.llp_rlp_eq.symm.le.trans ((antitone_llp h).trans S₂.property.llp_rlp_eq.le),
            fun h ↦ antitone_rlp h⟩ } := rfl

/-- Forward evaluation of `saturatedOrderIso`. -/
@[simp, grind =]
lemma saturatedOrderIso_apply (S : {S : MorphismProperty C // IsLeftSaturated S}) :
    saturatedOrderIso C S = OrderDual.toDual ⟨S.val.rlp, inferInstance⟩ := rfl

/-- Inverse evaluation of `saturatedOrderIso`. -/
@[simp, grind =]
lemma saturatedOrderIso_symm_apply (T : ({T : MorphismProperty C // IsRightSaturated T})ᵒᵈ) :
    (saturatedOrderIso C).symm T = ⟨(OrderDual.ofDual T).val.llp, inferInstance⟩ := rfl

/-- On any nonempty category `C`, the empty morphism property `⊥` is not left saturated. -/
theorem not_isLeftSaturated_bot [Nonempty C] :
    ¬ IsLeftSaturated (⊥ : MorphismProperty C) := by
  obtain ⟨X⟩ := ‹Nonempty C›
  exact fun _ ↦ IsLeftSaturated.isomorphisms_le (⊥ : MorphismProperty C) (𝟙 X) inferInstance

/-- On any nonempty category `C`, the empty morphism property `⊥` is not right saturated. -/
theorem not_isRightSaturated_bot [Nonempty C] :
    ¬ IsRightSaturated (⊥ : MorphismProperty C) := by
  obtain ⟨X⟩ := ‹Nonempty C›
  exact fun _ ↦ IsRightSaturated.isomorphisms_le (⊥ : MorphismProperty C) (𝟙 X) inferInstance

/-- On any category `C` with at least two distinct objects (`[Nontrivial C]`), no singleton
morphism property `single g` is left saturated. -/
theorem not_isLeftSaturated_single_of_nontrivial [Nontrivial C] {A B : C} (g : A ⟶ B) :
    ¬ IsLeftSaturated (single g) := fun _ ↦ by
  obtain ⟨X, hX⟩ := exists_ne A
  obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ g) (𝟙 X)).mp
    (IsLeftSaturated.isomorphisms_le (single g) (𝟙 X) inferInstance)
  exact hX (congrArg Arrow.left hmk)

/-- On any category `C` with at least two distinct objects (`[Nontrivial C]`), no singleton
morphism property `single g` is right saturated. -/
theorem not_isRightSaturated_single_of_nontrivial [Nontrivial C] {A B : C} (g : A ⟶ B) :
    ¬ IsRightSaturated (single g) := fun _ ↦ by
  obtain ⟨X, hX⟩ := exists_ne A
  obtain ⟨⟨⟩, hmk⟩ := (ofHoms_iff (fun (_ : Unit) ↦ g) (𝟙 X)).mp
    (IsRightSaturated.isomorphisms_le (single g) (𝟙 X) inferInstance)
  exact hX (congrArg Arrow.left hmk)

end MorphismProperty

end SaturatedClasses

section TypeLiftingAndWitnesses

/-- In `Type u`, every monomorphism (injective map) has the left lifting property against every
epimorphism (surjective map). -/
theorem hasLiftingProperty_of_mono_of_epi_type {A B X Y : Type u}
    (i : A ⟶ B) (p : X ⟶ Y) [Mono i] [Epi p] :
    HasLiftingProperty i p where
  sq_hasLift {u v} sq := by
    classical
    have hi : Function.Injective i := injective_of_mono i
    have hp : Function.Surjective p := surjective_of_epi p
    have hw : ∀ a : A, p (u a) = v (i a) := fun a ↦ ConcreteCategory.congr_hom sq.w a
    refine ⟨⟨{ l := TypeCat.ofHom fun b ↦
                 if h : ∃ a : A, i a = b then u h.choose else (hp (v b)).choose
               fac_left := ?_
               fac_right := ?_ }⟩⟩
    · ext a
      change (if h : ∃ a' : A, i a' = i a then u h.choose else (hp (v (i a))).choose) = u a
      split_ifs with hex
      · exact congrArg u (hi hex.choose_spec)
      · exact False.elim (hex ⟨a, rfl⟩)
    · ext b
      change p (if h : ∃ a : A, i a = b then u h.choose else (hp (v b)).choose) = v b
      split_ifs with hex
      · rw [hw hex.choose, hex.choose_spec]
      · exact (hp (v b)).choose_spec

private lemma hasLiftingProperty_of_epi_of_mono_type {A B X Y : Type u}
    (i : A ⟶ B) (p : X ⟶ Y) [Epi i] [Mono p] :
    HasLiftingProperty i p where
  sq_hasLift {u v} sq := by
    have hi : Function.Surjective i := surjective_of_epi i
    have hp : Function.Injective p := injective_of_mono p
    have hw : ∀ a : A, p (u a) = v (i a) := fun a ↦ ConcreteCategory.congr_hom sq.w a
    have hex : ∀ b : B, ∃ x : X, p x = v b := fun b ↦ by
      obtain ⟨a, rfl⟩ := hi b
      exact ⟨u a, hw a⟩
    refine ⟨⟨{ l := TypeCat.ofHom fun b ↦ (hex b).choose
               fac_left := by ext a; exact hp (((hex (i a)).choose_spec).trans (hw a).symm)
               fac_right := by ext b; exact (hex b).choose_spec }⟩⟩

private lemma hasFactorization_monomorphisms_epimorphisms_type :
    MorphismProperty.HasFactorization (MorphismProperty.monomorphisms (Type u))
      (MorphismProperty.epimorphisms (Type u)) where
  nonempty_mapFactorizationData {X Y} f :=
    ⟨{ Z := X ⊕ Y, i := TypeCat.ofHom Sum.inl, p := TypeCat.ofHom (Sum.elim f id)
       fac := by ext x; rfl
       hi := (mono_iff_injective _).mpr Sum.inl_injective
       hp := (epi_iff_surjective _).mpr fun y ↦ ⟨Sum.inr y, rfl⟩ }⟩

private lemma hasFactorization_epimorphisms_monomorphisms_type :
    MorphismProperty.HasFactorization (MorphismProperty.epimorphisms (Type u))
      (MorphismProperty.monomorphisms (Type u)) where
  nonempty_mapFactorizationData {_ _} f :=
    ⟨{ Z := Set.range f, i := TypeCat.ofHom (Set.rangeFactorization f)
       p := TypeCat.ofHom Subtype.val, fac := by ext x; rfl
       hi := (epi_iff_surjective _).mpr Set.rangeFactorization_surjective
       hp := (mono_iff_injective _).mpr Subtype.val_injective }⟩

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

/-- In `Type u`, the left lifting class against `epimorphisms (Type u)` is
`monomorphisms (Type u)`. -/
@[simp, grind =]
theorem llp_epimorphisms_type : (epimorphisms (Type u)).llp = monomorphisms (Type u) := by
  have := hasFactorization_monomorphisms_epimorphisms_type.{u}
  exact llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
    fun _ _ i (_ : Mono i) _ _ p (_ : Epi p) ↦ hasLiftingProperty_of_mono_of_epi_type i p

/-- In `Type u`, the right lifting class against `monomorphisms (Type u)` is
`epimorphisms (Type u)`. -/
@[simp, grind =]
theorem rlp_monomorphisms_type : (monomorphisms (Type u)).rlp = epimorphisms (Type u) := by
  have := hasFactorization_monomorphisms_epimorphisms_type.{u}
  exact rlp_eq_of_le_rlp_of_hasFactorization_of_isStableUnderRetracts
    fun _ _ p (_ : Epi p) _ _ i (_ : Mono i) ↦ hasLiftingProperty_of_mono_of_epi_type i p

/-- In `Type u`, the left lifting class against `monomorphisms (Type u)` is
`epimorphisms (Type u)`. -/
@[simp, grind =]
theorem llp_monomorphisms_type : (monomorphisms (Type u)).llp = epimorphisms (Type u) := by
  have := hasFactorization_epimorphisms_monomorphisms_type.{u}
  exact llp_eq_of_le_llp_of_hasFactorization_of_isStableUnderRetracts
    fun _ _ i (_ : Epi i) _ _ p (_ : Mono p) ↦ hasLiftingProperty_of_epi_of_mono_type i p

/-- In `Type u`, the right lifting class against `epimorphisms (Type u)` is
`monomorphisms (Type u)`. -/
@[simp, grind =]
theorem rlp_epimorphisms_type : (epimorphisms (Type u)).rlp = monomorphisms (Type u) := by
  have := hasFactorization_epimorphisms_monomorphisms_type.{u}
  exact rlp_eq_of_le_rlp_of_hasFactorization_of_isStableUnderRetracts
    fun _ _ p (_ : Mono p) _ _ i (_ : Epi i) ↦ hasLiftingProperty_of_epi_of_mono_type i p

/-- `monomorphisms (Type u)` is left saturated. -/
instance instIsLeftSaturatedMonomorphismsType : IsLeftSaturated (monomorphisms (Type u)) where
  llp_rlp_eq := by rw [rlp_monomorphisms_type, llp_epimorphisms_type]

/-- `monomorphisms (Type u)` is right saturated. -/
instance instIsRightSaturatedMonomorphismsType : IsRightSaturated (monomorphisms (Type u)) where
  rlp_llp_eq := by rw [llp_monomorphisms_type, rlp_epimorphisms_type]

/-- `epimorphisms (Type u)` is left saturated. -/
instance instIsLeftSaturatedEpimorphismsType : IsLeftSaturated (epimorphisms (Type u)) where
  llp_rlp_eq := by rw [rlp_epimorphisms_type, llp_monomorphisms_type]

/-- `epimorphisms (Type u)` is right saturated. -/
instance instIsRightSaturatedEpimorphismsType : IsRightSaturated (epimorphisms (Type u)) where
  rlp_llp_eq := by rw [llp_epimorphisms_type, rlp_monomorphisms_type]


private def galSurj : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private def galInj : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)

private lemma mem_epimorphisms_galSurj : epimorphisms (Type u) galSurj.{u} :=
  (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by cases b; exacts [⟨ULift.up 1, rfl⟩, ⟨ULift.up 0, rfl⟩]

private lemma mem_monomorphisms_galInj : monomorphisms (Type u) galInj.{u} :=
  (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
    have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
    cases x₁ <;> cases x₂ <;> first | rfl | exact absurd (congrArg Fin.val hval) (by decide)

private lemma not_mono_galSurj : ¬ Mono galSurj.{u} := fun h ↦ by
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 := (mono_iff_injective _).mp h rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

private lemma not_epi_galInj : ¬ Epi galInj.{u} := fun h ↦ by
  obtain ⟨⟨x⟩, hx⟩ := (epi_iff_surjective _).mp h (ULift.up 2)
  have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
  cases x <;> exact absurd (congrArg Fin.val hval) (by decide)

private lemma not_isIso_galInj : ¬ IsIso galInj.{u} := fun _ ↦
  not_epi_galInj inferInstance

private lemma not_isIso_galSurj : ¬ IsIso galSurj.{u} := fun _ ↦
  not_mono_galSurj inferInstance

private lemma monomorphisms_type_ne_isomorphisms_aux :
    monomorphisms (Type u) ≠ isomorphisms (Type u) := fun h ↦ by
  have hiso : isomorphisms (Type u) galInj.{u} := h ▸ mem_monomorphisms_galInj
  exact not_isIso_galInj hiso

private lemma monomorphisms_type_ne_top_aux :
    monomorphisms (Type u) ≠ (⊤ : MorphismProperty (Type u)) := fun h ↦
  not_mono_galSurj (of_eq_top h galSurj.{u})

private lemma epimorphisms_type_ne_isomorphisms_aux :
    epimorphisms (Type u) ≠ isomorphisms (Type u) := fun h ↦ by
  have hiso : isomorphisms (Type u) galSurj.{u} := h ▸ mem_epimorphisms_galSurj
  exact not_isIso_galSurj hiso

private lemma epimorphisms_type_ne_top_aux :
    epimorphisms (Type u) ≠ (⊤ : MorphismProperty (Type u)) := fun h ↦
  not_epi_galInj (of_eq_top h galInj.{u})

private lemma ulift_bool_ne_ulift_fin3 : ULift.{u} Bool ≠ ULift.{u} (Fin 3) := by
  intro h
  let eqv : Bool ≃ Fin 3 := Equiv.ulift.symm.trans ((Equiv.cast h).trans Equiv.ulift)
  obtain ⟨b₀, hb₀⟩ := eqv.surjective 0
  obtain ⟨b₁, hb₁⟩ := eqv.surjective 1
  obtain ⟨b₂, hb₂⟩ := eqv.surjective 2
  cases b₀ <;> cases b₁ <;> cases b₂
  all_goals
    first
    | exact absurd (hb₀.symm.trans hb₁) (by decide)
    | exact absurd (hb₀.symm.trans hb₂) (by decide)
    | exact absurd (hb₁.symm.trans hb₂) (by decide)

/-- On `Type u`, no singleton morphism property `single g` of any morphism `g : A ⟶ B` between
sets is left saturated. -/
theorem not_isLeftSaturated_single_type {A B : Type u} (g : A ⟶ B) :
    ¬ IsLeftSaturated (single g) :=
  have : Nontrivial (Type u) := ⟨⟨ULift.{u} Bool, ULift.{u} (Fin 3), ulift_bool_ne_ulift_fin3⟩⟩
  not_isLeftSaturated_single_of_nontrivial g

/-- On `Type u`, no singleton morphism property `single g` of any morphism `g : A ⟶ B` between
sets is right saturated. -/
theorem not_isRightSaturated_single_type {A B : Type u} (g : A ⟶ B) :
    ¬ IsRightSaturated (single g) :=
  have : Nontrivial (Type u) := ⟨⟨ULift.{u} Bool, ULift.{u} (Fin 3), ulift_bool_ne_ulift_fin3⟩⟩
  not_isRightSaturated_single_of_nontrivial g

/-- On `Type u`, any singleton arrow class `{g}` of an endomorphism on the nontrivial carrier
`ULift.{u} Bool` is not left saturated. -/
theorem not_isLeftSaturated_single_ulift_bool (g : ULift.{u} Bool ⟶ ULift.{u} Bool) :
    ¬ IsLeftSaturated (single g) :=
  not_isLeftSaturated_single_type g

/-- On `Type u`, any singleton arrow class `{g}` of an endomorphism on the nontrivial carrier
`ULift.{u} Bool` is not right saturated. -/
theorem not_isRightSaturated_single_ulift_bool (g : ULift.{u} Bool ⟶ ULift.{u} Bool) :
    ¬ IsRightSaturated (single g) :=
  not_isRightSaturated_single_type g

/-- Non-vacuity `[Nontrivial]` positive witness for
`PaperLib.CategoryTheory.MorphismProperty.IsLeftSaturated` in `Type u`: `monomorphisms (Type u)` is
left saturated, strictly between `isomorphisms (Type u)` and `⊤`, and contains a non-isomorphism
between `[Nontrivial]` types. -/
theorem exists_nontrivial_isLeftSaturated :
    ∃ (S : MorphismProperty (Type u)) (A B : Type u) (i : A ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ ¬ IsIso i ∧ S i ∧
        S ≠ isomorphisms (Type u) ∧ S ≠ ⊤ ∧ IsLeftSaturated S :=
  ⟨monomorphisms (Type u), ULift.{u} Bool, ULift.{u} (Fin 3), galInj,
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩,
    not_isIso_galInj,
    mem_monomorphisms_galInj, monomorphisms_type_ne_isomorphisms_aux,
    monomorphisms_type_ne_top_aux, inferInstance⟩

/-- Non-tautology `[Nontrivial]` negative witness for
`PaperLib.CategoryTheory.MorphismProperty.IsLeftSaturated` in `Type u`: a singleton arrow class on
`ULift.{u} Bool` is nonempty on a `[Nontrivial]` carrier yet is neither left nor right saturated. -/
theorem exists_not_isLeftSaturated :
    ∃ (S : MorphismProperty (Type u)) (A : Type u) (g : A ⟶ A),
      Nontrivial A ∧ S g ∧ ¬ IsLeftSaturated S ∧ ¬ IsRightSaturated S :=
  ⟨single (𝟙 (ULift.{u} Bool)), ULift.{u} Bool, 𝟙 (ULift.{u} Bool),
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    prop_single _, not_isLeftSaturated_single_ulift_bool _,
    not_isRightSaturated_single_ulift_bool _⟩

/-- Non-vacuity `[Nontrivial]` positive witness for
`PaperLib.CategoryTheory.MorphismProperty.IsRightSaturated` in `Type u`: `epimorphisms (Type u)` is
right saturated, strictly between `isomorphisms (Type u)` and `⊤`, and contains a non-isomorphism
between `[Nontrivial]` types. -/
theorem exists_nontrivial_isRightSaturated :
    ∃ (T : MorphismProperty (Type u)) (X Y : Type u) (p : X ⟶ Y),
      Nontrivial X ∧ Nontrivial Y ∧ ¬ IsIso p ∧ T p ∧
        T ≠ isomorphisms (Type u) ∧ T ≠ ⊤ ∧ IsRightSaturated T :=
  ⟨epimorphisms (Type u), ULift.{u} (Fin 3), ULift.{u} Bool, galSurj,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩,
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    not_isIso_galSurj,
    mem_epimorphisms_galSurj, epimorphisms_type_ne_isomorphisms_aux,
    epimorphisms_type_ne_top_aux, inferInstance⟩

/-- Non-tautology `[Nontrivial]` negative witness for
`PaperLib.CategoryTheory.MorphismProperty.IsRightSaturated` in `Type u`: a singleton arrow class on
`ULift.{u} Bool` is nonempty on a `[Nontrivial]` carrier yet is neither right nor left saturated. -/
theorem exists_not_isRightSaturated :
    ∃ (T : MorphismProperty (Type u)) (A : Type u) (g : A ⟶ A),
      Nontrivial A ∧ T g ∧ ¬ IsRightSaturated T ∧ ¬ IsLeftSaturated T :=
  ⟨single (𝟙 (ULift.{u} Bool)), ULift.{u} Bool, 𝟙 (ULift.{u} Bool),
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    prop_single _, not_isRightSaturated_single_ulift_bool _,
    not_isLeftSaturated_single_ulift_bool _⟩

end MorphismProperty

end TypeLiftingAndWitnesses

end PaperLib.CategoryTheory
