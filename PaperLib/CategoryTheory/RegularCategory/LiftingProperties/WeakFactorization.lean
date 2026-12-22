module

public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.GaloisClosure
public import PaperLib.CategoryTheory.MorphismProperty.Functorial
public import Mathlib.CategoryTheory.SmallObject.Basic

import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# Weak Factorization Systems, Categorical Transfers, and Crans–Kan Right-Induced Transfer

This module develops the general theory of weak factorization systems
(`CategoryTheory.MorphismProperty.IsWeakFactorizationSystem`) on arbitrary categories: their
Galois fixed-point and retract-argument characterizations, left and right saturation and
categorical stability properties, mutual determination and poset anti-isomorphism, opposite-category
duality, transfers to slice, coslice, equivalent, and discrete diagram categories, Crans–Kan
right-induced transfer along adjunctions (including Quillen's small-object specialization), and the
functorial non-orthogonal `(monomorphisms (Type u), epimorphisms (Type u))` weak factorization
system on sets.

## Main declarations (inside `namespace PaperLib.CategoryTheory`)
- `MorphismProperty.IsWeakFactorizationSystem.mk_of_llp_rlp`,
  `MorphismProperty.isWeakFactorizationSystem_iff_llp_rlp`,
  `MorphismProperty.isWeakFactorizationSystem_def`,
  `MorphismProperty.isWeakFactorizationSystem_iff`,
  `MorphismProperty.isWeakFactorizationSystem_iff_le_llp`,
  `MorphismProperty.llp_eq_retracts_of_le_llp_of_hasFactorization`,
  `MorphismProperty.rlp_eq_retracts_of_le_rlp_of_hasFactorization`,
  `MorphismProperty.retractArgument_weakFactorization`,
  `MorphismProperty.retractArgument_weakFactorization_dual`:
  Galois fixed-point and retract-argument characterizations of weak factorization systems.
- `MorphismProperty.IsWeakFactorizationSystem.isLeftSaturated_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isRightSaturated_right`,
  `MorphismProperty.inf_eq_isomorphisms_of_isWeakFactorizationSystem`,
  `MorphismProperty.IsWeakFactorizationSystem.isIso_of_mem_left_of_mem_right`,
  `MorphismProperty.IsWeakFactorizationSystem.mem_left_iff_forall`,
  `MorphismProperty.IsWeakFactorizationSystem.mem_right_iff_forall`:
  saturation, diagonal intersection `W₁ ⊓ W₂ = isomorphisms C`, and categorical stability of left
  and right classes under retracts, composition, pushouts/pullbacks, (co)products, and transfinite
  compositions.
- `MorphismProperty.IsWeakFactorizationSystem.left_le_iff_right_le`,
  `MorphismProperty.IsWeakFactorizationSystem.left_eq_iff_right_eq`,
  `MorphismProperty.wfsOrderIso`, `MorphismProperty.IsWeakFactorizationSystem.op`,
  `MorphismProperty.IsWeakFactorizationSystem.unop`,
  `MorphismProperty.isWeakFactorizationSystem_op_iff`,
  `MorphismProperty.isWeakFactorizationSystem_unop_iff`:
  mutual determination, order-reversing bijection between left and right classes of weak
  factorization systems, and opposite-category duality.
- `MorphismProperty.IsWeakFactorizationSystem.over`,
  `MorphismProperty.IsWeakFactorizationSystem.under`,
  `MorphismProperty.IsWeakFactorizationSystem.inverseImage`,
  `MorphismProperty.IsWeakFactorizationSystem.map`,
  `HasLiftingProperty.functorCategory_of_isDiscrete`,
  `MorphismProperty.HasFactorization.functorCategory_of_isDiscrete`,
  `MorphismProperty.IsWeakFactorizationSystem.functorCategory_of_isDiscrete`,
  `MorphismProperty.IsWeakFactorizationSystem.discreteFunctorCategory`:
  categorical transfers to `Over S`, `Under S`, equivalent categories, and discrete diagram
  categories `K ⥤ C` (`[IsDiscrete K]`) and `Discrete J ⥤ C`.
- `Adjunction.map_llp_le_llp`, `Adjunction.map_llp_le_llp_inverseImage`,
  `Adjunction.map_llp_rlp_le_llp_inverseImage_rlp`, `Adjunction.isRightSaturated_inverseImage`,
  `Adjunction.inverseImage_rlp_eq`, `Adjunction.isWeakFactorizationSystem_rightInduced`,
  `Adjunction.isWeakFactorizationSystem_rightInduced_of_wfs`,
  `Adjunction.isWeakFactorizationSystem_rightInduced_of_hasSmallObjectArgument`:
  Crans–Kan right-induced transfer of weak factorization systems along adjunctions `F ⊣ G`.
- `MorphismProperty.monoEpiFunctorialFactorizationType`,
  `MorphismProperty.instHasFunctorialFactorizationMonomorphismsEpimorphismsType`,
  `MorphismProperty.instIsWeakFactorizationSystemMonomorphismsEpimorphismsType`,
  `MorphismProperty.exists_nontrivial_nonorthogonal_isWeakFactorizationSystem`,
  `MorphismProperty.exists_not_isWeakFactorizationSystem`:
  the explicit disjoint-union functorial `(monomorphisms (Type u), epimorphisms (Type u))` weak
  factorization system on `Type u`, proof of non-orthogonality, and `[Nontrivial]` witnesses.

## Source correspondence (inside `namespace PaperLib.CategoryTheory`)
- module overview and scope.
-
  `MorphismProperty.IsWeakFactorizationSystem.mk_of_llp_rlp`,
  `MorphismProperty.isWeakFactorizationSystem_iff_llp_rlp`,
  `MorphismProperty.isWeakFactorizationSystem_def`.
-
  `MorphismProperty.isWeakFactorizationSystem_iff`,
  `MorphismProperty.isWeakFactorizationSystem_iff_le_llp`,
  `MorphismProperty.llp_eq_retracts_of_le_llp_of_hasFactorization`,
  `MorphismProperty.rlp_eq_retracts_of_le_rlp_of_hasFactorization`,
  `MorphismProperty.retractArgument_weakFactorization`,
  `MorphismProperty.retractArgument_weakFactorization_dual`,
  `MorphismProperty.IsWeakFactorizationSystem.isLeftSaturated_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isRightSaturated_right`,
  `MorphismProperty.inf_eq_isomorphisms_of_isWeakFactorizationSystem`,
  `MorphismProperty.IsWeakFactorizationSystem.isIso_of_mem_left_of_mem_right`,
  `MorphismProperty.IsWeakFactorizationSystem.mem_left_iff_forall`,
  `MorphismProperty.IsWeakFactorizationSystem.mem_right_iff_forall`,
  `MorphismProperty.IsWeakFactorizationSystem.isomorphisms_le_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isomorphisms_le_right`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderRetracts_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderRetracts_right`,
  `MorphismProperty.IsWeakFactorizationSystem.respectsIso_left`,
  `MorphismProperty.IsWeakFactorizationSystem.respectsIso_right`,
  `MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isMultiplicative_right`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderCobaseChange_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderBaseChange_right`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderCoproductsOfShape_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderCoproducts_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderProductsOfShape_right`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderTransfiniteCompositionOfShape_left`,
  `MorphismProperty.IsWeakFactorizationSystem.isStableUnderTransfiniteComposition_left`,
  `MorphismProperty.IsWeakFactorizationSystem.left_le_iff_right_le`,
  `MorphismProperty.IsWeakFactorizationSystem.left_eq_iff_right_eq`,
  `MorphismProperty.wfsOrderIso`, `MorphismProperty.wfsOrderIso_def`,
  `MorphismProperty.wfsOrderIso_apply`, `MorphismProperty.wfsOrderIso_symm_apply`,
  `MorphismProperty.IsWeakFactorizationSystem.op`,
  `MorphismProperty.IsWeakFactorizationSystem.unop`,
  `MorphismProperty.isWeakFactorizationSystem_op_iff`,
  `MorphismProperty.isWeakFactorizationSystem_unop_iff`,
  `MorphismProperty.isWeakFactorizationSystem_isomorphisms_top`,
  `MorphismProperty.isWeakFactorizationSystem_top_isomorphisms`,
  `MorphismProperty.IsWeakFactorizationSystem.over`,
  `MorphismProperty.IsWeakFactorizationSystem.under`,
  `MorphismProperty.llp_over_of_wfs`, `MorphismProperty.rlp_over_of_wfs`,
  `MorphismProperty.llp_under_of_wfs`, `MorphismProperty.rlp_under_of_wfs`,
  `MorphismProperty.IsWeakFactorizationSystem.inverseImage`,
  `MorphismProperty.IsWeakFactorizationSystem.map`,
  `MorphismProperty.isWeakFactorizationSystem_inverseImage_iff`,
  `MorphismProperty.isWeakFactorizationSystem_map_iff`,
  `MorphismProperty.IsWeakFactorizationSystem.inverseImage_left_eq_iff_inverseImage_right_eq`,
  `MorphismProperty.IsWeakFactorizationSystem.map_left_eq_iff_map_right_eq`,
  `HasLiftingProperty.functorCategory_of_isDiscrete`,
  `HasLiftingProperty.discreteFunctorCategory`,
  `MorphismProperty.HasFactorization.functorCategory_of_isDiscrete`,
  `MorphismProperty.HasFactorization.discreteFunctorCategory`,
  `MorphismProperty.IsWeakFactorizationSystem.functorCategory_of_isDiscrete`,
  `MorphismProperty.IsWeakFactorizationSystem.discreteFunctorCategory`,
  `MorphismProperty.llp_functorCategory_of_wfs_of_isDiscrete`,
  `MorphismProperty.rlp_functorCategory_of_wfs_of_isDiscrete`,
  `MorphismProperty.llp_discreteFunctorCategory_of_wfs`,
  `MorphismProperty.rlp_discreteFunctorCategory_of_wfs`, `Adjunction.map_llp_le_llp`,
  `Adjunction.map_llp_le_llp_inverseImage`, `Adjunction.map_llp_rlp_le_llp_inverseImage_rlp`,
  `Adjunction.isRightSaturated_inverseImage`, `Adjunction.inverseImage_rlp_eq`,
  `Adjunction.isWeakFactorizationSystem_rightInduced`,
  `Adjunction.map_left_le_rightInduced_of_rlp_eq`,
  `Adjunction.isWeakFactorizationSystem_rightInduced_of_wfs`,
  `Adjunction.isWeakFactorizationSystem_rightInduced_of_hasSmallObjectArgument`.
-
  `MorphismProperty.monoEpiFunctorialFactorizationType`,
  `MorphismProperty.monoEpiFunctorialFactorizationType_def`,
  `MorphismProperty.monoEpiFunctorialFactorizationType_Z_obj`,
  `MorphismProperty.monoEpiFunctorialFactorizationType_Z_map`,
  `MorphismProperty.monoEpiFunctorialFactorizationType_i_app`,
  `MorphismProperty.monoEpiFunctorialFactorizationType_p_app`,
  `MorphismProperty.instHasFunctorialFactorizationMonomorphismsEpimorphismsType`,
  `MorphismProperty.instHasFactorizationMonomorphismsEpimorphismsType`,
  `MorphismProperty.instIsWeakFactorizationSystemMonomorphismsEpimorphismsType`,
  `MorphismProperty.isWeakFactorizationSystem_not_orthogonal_monomorphisms_epimorphisms_type`,
  `MorphismProperty.not_isWeakFactorizationSystem_isomorphisms_self_type`,
  `MorphismProperty.not_isWeakFactorizationSystem_top_self_type`,
  `MorphismProperty.exists_nontrivial_nonorthogonal_isWeakFactorizationSystem`,
  `MorphismProperty.exists_not_isWeakFactorizationSystem`.
-/

public section

universe w v v' u u'

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace PaperLib.CategoryTheory

/-! ### Part 1: Characterization, Saturation, and Closure Properties -/
namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

section CharacterizationAndClosure

variable {C : Type u} [Category.{v} C]

/-- Constructs a weak factorization system from `HasFactorization W₁ W₂` and the Galois fixed-point
identities `W₂.llp = W₁` and `W₁.rlp = W₂`. -/
theorem IsWeakFactorizationSystem.mk_of_llp_rlp (W₁ W₂ : MorphismProperty C)
    [HasFactorization W₁ W₂] (h₁ : W₂.llp = W₁) (h₂ : W₁.rlp = W₂) :
    IsWeakFactorizationSystem W₁ W₂ where
  llp := h₁
  rlp := h₂

/-- Galois fixed-point characterization of `IsWeakFactorizationSystem W₁ W₂`: `(W₁, W₂)` is a weak
factorization system on `C` if and only if `W₂.llp = W₁`, `W₁.rlp = W₂`, and
`HasFactorization W₁ W₂`. -/
@[grind =]
theorem isWeakFactorizationSystem_iff_llp_rlp (W₁ W₂ : MorphismProperty C) :
    IsWeakFactorizationSystem W₁ W₂ ↔
      W₂.llp = W₁ ∧ W₁.rlp = W₂ ∧ HasFactorization W₁ W₂ :=
  ⟨fun h ↦ ⟨h.llp, h.rlp, h.hasFactorization⟩,
   fun ⟨h₁, h₂, hfac⟩ ↦ @IsWeakFactorizationSystem.mk_of_llp_rlp _ _ W₁ W₂ hfac h₁ h₂⟩

/-- Propositional equality characterization of `IsWeakFactorizationSystem W₁ W₂`. -/
theorem isWeakFactorizationSystem_def (W₁ W₂ : MorphismProperty C) :
    IsWeakFactorizationSystem W₁ W₂ =
      (W₂.llp = W₁ ∧ W₁.rlp = W₂ ∧ HasFactorization W₁ W₂) :=
  propext (isWeakFactorizationSystem_iff_llp_rlp W₁ W₂)

namespace IsWeakFactorizationSystem

/-- The left class `W₁` of a weak factorization system `(W₁, W₂)` is left saturated. -/
theorem isLeftSaturated_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : IsLeftSaturated W₁ :=
  llp_eq_of_wfs W₁ W₂ ▸ inferInstance

/-- The right class `W₂` of a weak factorization system `(W₁, W₂)` is right saturated. -/
theorem isRightSaturated_right (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : IsRightSaturated W₂ :=
  rlp_eq_of_wfs W₁ W₂ ▸ inferInstance

/-- The left class `W₁` of a weak factorization system contains all isomorphisms in `C`. -/
theorem isomorphisms_le_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : isomorphisms C ≤ W₁ := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.isomorphisms_le W₁

/-- The right class `W₂` of a weak factorization system contains all isomorphisms in `C`. -/
theorem isomorphisms_le_right (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : isomorphisms C ≤ W₂ := by
  have := isRightSaturated_right W₁ W₂; exact IsRightSaturated.isomorphisms_le W₂

/-- The left class `W₁` of a weak factorization system is closed under arrow retracts. -/
theorem isStableUnderRetracts_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₁.IsStableUnderRetracts := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.isStableUnderRetracts W₁

/-- The right class `W₂` of a weak factorization system is closed under arrow retracts. -/
theorem isStableUnderRetracts_right (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₂.IsStableUnderRetracts := by
  have := isRightSaturated_right W₁ W₂; exact IsRightSaturated.isStableUnderRetracts W₂

/-- The left class `W₁` of a weak factorization system is invariant under arrow isomorphisms. -/
theorem respectsIso_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₁.RespectsIso := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.respectsIso W₁

/-- The right class `W₂` of a weak factorization system is invariant under arrow isomorphisms. -/
theorem respectsIso_right (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₂.RespectsIso := by
  have := isRightSaturated_right W₁ W₂; exact IsRightSaturated.respectsIso W₂

/-- The left class `W₁` of a weak factorization system contains identities and is closed under
composition. -/
theorem isMultiplicative_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₁.IsMultiplicative := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.isMultiplicative W₁

/-- The right class `W₂` of a weak factorization system contains identities and is closed under
composition. -/
theorem isMultiplicative_right (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₂.IsMultiplicative := by
  have := isRightSaturated_right W₁ W₂; exact IsRightSaturated.isMultiplicative W₂

/-- The left class `W₁` of a weak factorization system is stable under cobase change along
pushouts. -/
theorem isStableUnderCobaseChange_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₁.IsStableUnderCobaseChange := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.isStableUnderCobaseChange W₁

/-- The right class `W₂` of a weak factorization system is stable under base change along
pullbacks. -/
theorem isStableUnderBaseChange_right (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₂.IsStableUnderBaseChange := by
  have := isRightSaturated_right W₁ W₂; exact IsRightSaturated.isStableUnderBaseChange W₂

/-- The left class `W₁` of a weak factorization system is stable under coproducts indexed by `J`. -/
theorem isStableUnderCoproductsOfShape_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (J : Type*) : W₁.IsStableUnderCoproductsOfShape J := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.isStableUnderCoproductsOfShape W₁ J

/-- The left class `W₁` of a weak factorization system is stable under arbitrary coproducts in
universe `w`. -/
theorem isStableUnderCoproducts_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : IsStableUnderCoproducts.{w} W₁ := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.isStableUnderCoproducts W₁

/-- The right class `W₂` of a weak factorization system is stable under products indexed by `J`. -/
theorem isStableUnderProductsOfShape_right (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (J : Type*) : W₂.IsStableUnderProductsOfShape J := by
  have := isRightSaturated_right W₁ W₂; exact IsRightSaturated.isStableUnderProductsOfShape W₂ J

/-- The left class `W₁` of a weak factorization system is stable under transfinite compositions of
shape `J`. -/
theorem isStableUnderTransfiniteCompositionOfShape_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (J : Type w)
    [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J] :
    W₁.IsStableUnderTransfiniteCompositionOfShape J := by
  have := isLeftSaturated_left W₁ W₂
  exact IsLeftSaturated.isStableUnderTransfiniteCompositionOfShape W₁ J

/-- The left class `W₁` of a weak factorization system is stable under transfinite compositions in
universe `w`. -/
theorem isStableUnderTransfiniteComposition_left (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : IsStableUnderTransfiniteComposition.{w} W₁ := by
  have := isLeftSaturated_left W₁ W₂; exact IsLeftSaturated.isStableUnderTransfiniteComposition W₁

end IsWeakFactorizationSystem

/-- In any weak factorization system `(W₁, W₂)` on `C`, the intersection `W₁ ⊓ W₂` equals
`isomorphisms C`. -/
theorem inf_eq_isomorphisms_of_isWeakFactorizationSystem (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] : W₁ ⊓ W₂ = isomorphisms C := by
  have h₁ := llp_eq_of_wfs W₁ W₂
  have h₂ := rlp_eq_of_wfs W₁ W₂
  rw [← h₂, ← h₁, llp_inf_rlp_llp]

namespace IsWeakFactorizationSystem

/-- Any morphism belonging simultaneously to `W₁` and `W₂` in a weak factorization system is an
isomorphism. -/
theorem isIso_of_mem_left_of_mem_right {W₁ W₂ : MorphismProperty C}
    [IsWeakFactorizationSystem W₁ W₂] {X Y : C} {f : X ⟶ Y} (h₁ : W₁ f) (h₂ : W₂ f) :
    IsIso f := by
  have hmem : (W₁ ⊓ W₂) f := ⟨h₁, h₂⟩
  rwa [inf_eq_isomorphisms_of_isWeakFactorizationSystem W₁ W₂] at hmem

/-- Pointwise lifting criterion for membership in `W₁`: a morphism `i` lies in `W₁` if and only if
`HasLiftingProperty i p` holds for all `p ∈ W₂`. -/
theorem mem_left_iff_forall {W₁ W₂ : MorphismProperty C} [IsWeakFactorizationSystem W₁ W₂]
    {A B : C} (i : A ⟶ B) :
    W₁ i ↔ ∀ ⦃X Y : C⦄ (p : X ⟶ Y), W₂ p → HasLiftingProperty i p := by
  rw [← llp_eq_of_wfs W₁ W₂, mem_llp_iff]

/-- Pointwise lifting criterion for membership in `W₂`: a morphism `p` lies in `W₂` if and only if
`HasLiftingProperty i p` holds for all `i ∈ W₁`. -/
theorem mem_right_iff_forall {W₁ W₂ : MorphismProperty C} [IsWeakFactorizationSystem W₁ W₂]
    {X Y : C} (p : X ⟶ Y) :
    W₂ p ↔ ∀ ⦃A B : C⦄ (i : A ⟶ B), W₁ i → HasLiftingProperty i p := by
  rw [← rlp_eq_of_wfs W₁ W₂, mem_rlp_iff]

end IsWeakFactorizationSystem

/-- Retract-argument characterization of `IsWeakFactorizationSystem W₁ W₂` in terms of arrow
retract closure of `W₁` and `W₂`, diagonal lifting of `W₁` against `W₂`, and
`HasFactorization W₁ W₂`. -/
theorem isWeakFactorizationSystem_iff (W₁ W₂ : MorphismProperty C) :
    IsWeakFactorizationSystem W₁ W₂ ↔
      W₁.IsStableUnderRetracts ∧ W₂.IsStableUnderRetracts ∧
        (∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y), W₁ i → W₂ p → HasLiftingProperty i p) ∧
        HasFactorization W₁ W₂ :=
  ⟨fun h ↦ ⟨@IsWeakFactorizationSystem.isStableUnderRetracts_left _ _ W₁ W₂ h,
    @IsWeakFactorizationSystem.isStableUnderRetracts_right _ _ W₁ W₂ h,
    fun _ _ _ _ i p hi hp ↦ mem_llp_iff.mp (h.llp.ge i hi) p hp,
    h.hasFactorization⟩,
   fun ⟨h₁, h₂, hlift, hfac⟩ ↦
    @IsWeakFactorizationSystem.mk' _ _ W₁ W₂ hfac h₁ h₂
      fun i p hi hp ↦ hlift i p hi hp⟩

/-- Order-theoretic retract-argument characterization of `IsWeakFactorizationSystem W₁ W₂` via
`W₁ ≤ W₂.llp`. -/
theorem isWeakFactorizationSystem_iff_le_llp (W₁ W₂ : MorphismProperty C) :
    IsWeakFactorizationSystem W₁ W₂ ↔
      W₁.IsStableUnderRetracts ∧ W₂.IsStableUnderRetracts ∧
        W₁ ≤ W₂.llp ∧ HasFactorization W₁ W₂ := by
  rw [isWeakFactorizationSystem_iff]
  have hle :
      (∀ ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y), W₁ i → W₂ p → HasLiftingProperty i p) ↔
        W₁ ≤ W₂.llp :=
    ⟨fun h _ _ i hi _ _ p hp ↦ h i p hi hp,
      fun h _ _ _ _ i p hi hp ↦ mem_llp_iff.mp (h i hi) p hp⟩
  rw [hle]

/-- Class-level left Retract Argument: if `J ≤ R.llp` and every morphism admits a `(J, R)`
factorization, then `R.llp` coincides with the arrow-retract closure `J.retracts`. -/
theorem llp_eq_retracts_of_le_llp_of_hasFactorization (J R : MorphismProperty C)
    (hJ : J ≤ R.llp) [HasFactorization J R] :
    R.llp = J.retracts := by
  refine le_antisymm ?_ (retracts_le_iff.mpr hJ)
  intro X Z f hf
  let d := factorizationData J R f
  have hlift : HasLiftingProperty f d.p := hf d.p d.hp
  exact ⟨X, d.Z, d.i, RetractArrow.ofLeftLiftingProperty d.fac, d.hi⟩

/-- Class-level right Retract Argument: if `K ≤ L.rlp` and every morphism admits an `(L, K)`
factorization, then `L.rlp` coincides with the arrow-retract closure `K.retracts`. -/
theorem rlp_eq_retracts_of_le_rlp_of_hasFactorization (L K : MorphismProperty C)
    (hK : K ≤ L.rlp) [HasFactorization L K] :
    L.rlp = K.retracts := by
  refine le_antisymm ?_ (retracts_le_iff.mpr hK)
  intro X Z f hf
  let d := factorizationData L K f
  have hlift : HasLiftingProperty d.i f := hf d.i d.hi
  exact ⟨d.Z, Z, d.p, RetractArrow.ofRightLiftingProperty d.fac, d.hp⟩

/-- The Retract Argument for weak factorization systems: given a generating class `I` and an
intermediate class `J` satisfying `I ≤ J ≤ I.rlp.llp` such that every morphism factors as a
morphism in `J` followed by a morphism in `I.rlp`, we obtain `I.rlp.llp = J.retracts` and
`IsWeakFactorizationSystem J.retracts I.rlp`. -/
theorem retractArgument_weakFactorization (I J : MorphismProperty C)
    (hIJ : I ≤ J) (hJ : J ≤ I.rlp.llp) [HasFactorization J I.rlp] :
    I.rlp.llp = J.retracts ∧ IsWeakFactorizationSystem J.retracts I.rlp := by
  have hllp : I.rlp.llp = J.retracts :=
    llp_eq_retracts_of_le_llp_of_hasFactorization J I.rlp hJ
  have hrlp : J.retracts.rlp = I.rlp :=
    le_antisymm (antitone_rlp (hIJ.trans J.le_retracts))
      ((le_llp_iff_le_rlp J.retracts I.rlp).mp (retracts_le_iff.mpr hJ))
  have hfac : HasFactorization J.retracts I.rlp :=
    ⟨fun f ↦
      let d := factorizationData J I.rlp f
      ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := J.le_retracts d.i d.hi, hp := d.hp }⟩⟩
  exact ⟨hllp, @IsWeakFactorizationSystem.mk_of_llp_rlp _ _ J.retracts I.rlp hfac hllp hrlp⟩

/-- Dual Retract Argument for weak factorization systems: given `I` and `K` with
`I ≤ K ≤ I.llp.rlp` such that every morphism admits an `(I.llp, K)` factorization, we obtain
`I.llp.rlp = K.retracts` and `IsWeakFactorizationSystem I.llp K.retracts`. -/
theorem retractArgument_weakFactorization_dual (I K : MorphismProperty C)
    (hIK : I ≤ K) (hK : K ≤ I.llp.rlp) [HasFactorization I.llp K] :
    I.llp.rlp = K.retracts ∧ IsWeakFactorizationSystem I.llp K.retracts := by
  have hrlp : I.llp.rlp = K.retracts :=
    rlp_eq_retracts_of_le_rlp_of_hasFactorization I.llp K hK
  have hllp : K.retracts.llp = I.llp :=
    le_antisymm (antitone_llp (hIK.trans K.le_retracts))
      ((le_llp_iff_le_rlp I.llp K.retracts).mpr (retracts_le_iff.mpr hK))
  have hfac : HasFactorization I.llp K.retracts :=
    ⟨fun f ↦
      let d := factorizationData I.llp K f
      ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac, hi := d.hi, hp := K.le_retracts d.p d.hp }⟩⟩
  exact ⟨hrlp, @IsWeakFactorizationSystem.mk_of_llp_rlp _ _ I.llp K.retracts hfac hllp hrlp⟩

end CharacterizationAndClosure

/-! ### Part 2: Mutual Determination, Poset Anti-Isomorphism, Duality, and Extremal WFS -/
section MutualDetermination

variable {C : Type u} [Category.{v} C]

namespace IsWeakFactorizationSystem

/-- Order reversal between the left and right classes of two weak factorization systems on `C`:
`W₁ ≤ W₁'` holds if and only if `W₂' ≤ W₂`. -/
theorem left_le_iff_right_le {W₁ W₂ W₁' W₂' : MorphismProperty C}
    [IsWeakFactorizationSystem W₁ W₂] [IsWeakFactorizationSystem W₁' W₂'] :
    W₁ ≤ W₁' ↔ W₂' ≤ W₂ := by
  rw [← llp_eq_of_wfs W₁' W₂', le_llp_iff_le_rlp, rlp_eq_of_wfs W₁ W₂]

/-- Mutual determination of the two classes in a weak factorization system on `C`: `W₁ = W₁'` holds
if and only if `W₂ = W₂'`. -/
theorem left_eq_iff_right_eq {W₁ W₂ W₁' W₂' : MorphismProperty C}
    [IsWeakFactorizationSystem W₁ W₂] [IsWeakFactorizationSystem W₁' W₂'] :
    W₁ = W₁' ↔ W₂ = W₂' :=
  ⟨fun h ↦ le_antisymm
    ((left_le_iff_right_le (W₂ := W₂') (W₂' := W₂)).mp h.ge)
    ((left_le_iff_right_le (W₂ := W₂) (W₂' := W₂')).mp h.le),
   fun h ↦ le_antisymm
    ((left_le_iff_right_le (W₁ := W₁) (W₁' := W₁')).mpr h.ge)
    ((left_le_iff_right_le (W₁ := W₁') (W₁' := W₁)).mpr h.le)⟩

end IsWeakFactorizationSystem

end MutualDetermination

/-- Mutually inverse order-reversing isomorphism (`OrderIso` to the order dual) between left
classes of weak factorization systems on `C` and right classes of weak factorization systems on
`C`, given explicitly by `W₁ ↦ W₁.rlp` and `W₂ ↦ W₂.llp`. -/
@[expose]
def wfsOrderIso (C : Type u) [Category.{v} C] :
    {W₁ : MorphismProperty C // ∃ W₂, IsWeakFactorizationSystem W₁ W₂} ≃o
      ({W₂ : MorphismProperty C // ∃ W₁, IsWeakFactorizationSystem W₁ W₂})ᵒᵈ where
  toFun S := OrderDual.toDual
    ⟨S.val.rlp, let ⟨_, hwfs⟩ := S.property; ⟨S.val, hwfs.rlp.symm ▸ hwfs⟩⟩
  invFun T :=
    ⟨(OrderDual.ofDual T).val.llp,
      let ⟨_, hwfs⟩ :=
          (OrderDual.ofDual T).property; ⟨(OrderDual.ofDual T).val, hwfs.llp.symm ▸ hwfs⟩⟩
  left_inv S := Subtype.ext (by
    change S.val.rlp.llp = S.val; obtain ⟨_, hwfs⟩ := S.property; rw [hwfs.rlp, hwfs.llp])
  right_inv T := OrderDual.ofDual.injective <| Subtype.ext (by
    change (OrderDual.ofDual T).val.llp.rlp = _; obtain ⟨_, h⟩ := (OrderDual.ofDual T).property
    rw [h.llp, h.rlp])
  map_rel_iff' {S₁ S₂} := ⟨fun (h : S₂.val.rlp ≤ S₁.val.rlp) ↦ by
    change S₁.val ≤ S₂.val; obtain ⟨_, h₁⟩ := S₁.property; obtain ⟨_, h₂⟩ := S₂.property
    rw [← h₁.llp, ← h₁.rlp, ← h₂.llp, ← h₂.rlp]; exact antitone_llp h,
    fun (h : S₁.val ≤ S₂.val) ↦ antitone_rlp h⟩

/-- Definitional unfolding of `wfsOrderIso`. -/
lemma wfsOrderIso_def (C : Type u) [Category.{v} C] : wfsOrderIso C =
      { toFun := fun S ↦ OrderDual.toDual
          ⟨S.val.rlp, let ⟨_, hwfs⟩ := S.property; ⟨S.val, hwfs.rlp.symm ▸ hwfs⟩⟩
        invFun := fun T ↦
          ⟨(OrderDual.ofDual T).val.llp,
            let ⟨_, hwfs⟩ := (OrderDual.ofDual T).property
            ⟨(OrderDual.ofDual T).val, hwfs.llp.symm ▸ hwfs⟩⟩
        left_inv := fun S ↦ Subtype.ext (by
          change S.val.rlp.llp = S.val; obtain ⟨_, hwfs⟩ := S.property; rw [hwfs.rlp, hwfs.llp])
        right_inv := fun T ↦ OrderDual.ofDual.injective <| Subtype.ext (by
          change (OrderDual.ofDual T).val.llp.rlp = _; obtain ⟨_, h⟩ :=
              (OrderDual.ofDual T).property
          rw [h.llp, h.rlp])
        map_rel_iff' := fun {S₁ S₂} ↦ ⟨fun (h : S₂.val.rlp ≤ S₁.val.rlp) ↦ by
          change S₁.val ≤ S₂.val; obtain ⟨_, h₁⟩ := S₁.property; obtain ⟨_, h₂⟩ := S₂.property
          rw [← h₁.llp, ← h₁.rlp, ← h₂.llp, ← h₂.rlp]; exact antitone_llp h,
          fun (h : S₁.val ≤ S₂.val) ↦ antitone_rlp h⟩ } := rfl

section Duality

variable {C : Type u} [Category.{v} C]

/-- Forward evaluation of `wfsOrderIso`. -/
@[simp, grind =]
lemma wfsOrderIso_apply (S : {W₁ : MorphismProperty C // ∃ W₂, IsWeakFactorizationSystem W₁ W₂}) :
    wfsOrderIso C S =
      OrderDual.toDual ⟨S.val.rlp, let ⟨_, hwfs⟩ :=
          S.property; ⟨S.val, hwfs.rlp.symm ▸ hwfs⟩⟩ := rfl

/-- Inverse evaluation of `wfsOrderIso`. -/
@[simp, grind =]
lemma wfsOrderIso_symm_apply
    (T : ({W₂ : MorphismProperty C // ∃ W₁, IsWeakFactorizationSystem W₁ W₂})ᵒᵈ) :
    (wfsOrderIso C).symm T =
      ⟨(OrderDual.ofDual T).val.llp,
        let ⟨_, hwfs⟩ := (OrderDual.ofDual T).property
        ⟨(OrderDual.ofDual T).val, hwfs.llp.symm ▸ hwfs⟩⟩ := rfl

namespace IsWeakFactorizationSystem

/-- Dualizes a weak factorization system `(W₁, W₂)` on `C` to `(W₂.op, W₁.op)` on `Cᵒᵖ`. -/
scoped instance op {W₁ W₂ : MorphismProperty C} [IsWeakFactorizationSystem W₁ W₂] :
    IsWeakFactorizationSystem W₂.op W₁.op :=
  mk_of_llp_rlp W₂.op W₁.op
    (by rw [llp_op, rlp_eq_of_wfs W₁ W₂])
    (by rw [rlp_op, llp_eq_of_wfs W₁ W₂])

/-- Dualizes a weak factorization system `(W₁, W₂)` on `Cᵒᵖ` to `(W₂.unop, W₁.unop)` on `C`. -/
scoped instance unop {W₁ W₂ : MorphismProperty Cᵒᵖ} [IsWeakFactorizationSystem W₁ W₂] :
    IsWeakFactorizationSystem W₂.unop W₁.unop :=
  mk_of_llp_rlp W₂.unop W₁.unop
    (by rw [llp_unop, rlp_eq_of_wfs W₁ W₂])
    (by rw [rlp_unop, llp_eq_of_wfs W₁ W₂])

end IsWeakFactorizationSystem

/-- `(W₂.op, W₁.op)` is a weak factorization system on `Cᵒᵖ` if and only if `(W₁, W₂)` is a weak
factorization system on `C`. -/
@[grind =]
theorem isWeakFactorizationSystem_op_iff {W₁ W₂ : MorphismProperty C} :
    IsWeakFactorizationSystem W₂.op W₁.op ↔ IsWeakFactorizationSystem W₁ W₂ :=
  ⟨fun h ↦ @IsWeakFactorizationSystem.unop _ _ W₂.op W₁.op h,
   fun h ↦ @IsWeakFactorizationSystem.op _ _ W₁ W₂ h⟩

/-- `(W₂.unop, W₁.unop)` is a weak factorization system on `C` if and only if `(W₁, W₂)` is a weak
factorization system on `Cᵒᵖ`. -/
@[grind =]
theorem isWeakFactorizationSystem_unop_iff {W₁ W₂ : MorphismProperty Cᵒᵖ} :
    IsWeakFactorizationSystem W₂.unop W₁.unop ↔ IsWeakFactorizationSystem W₁ W₂ :=
  ⟨fun h ↦ @IsWeakFactorizationSystem.op _ _ W₂.unop W₁.unop h,
   fun h ↦ @IsWeakFactorizationSystem.unop _ _ W₁ W₂ h⟩

end Duality

/-- On any category `C`, `(isomorphisms C, ⊤)` forms a weak factorization system. -/
theorem isWeakFactorizationSystem_isomorphisms_top (C : Type u) [Category.{v} C] :
    IsWeakFactorizationSystem (isomorphisms C) (⊤ : MorphismProperty C) := inferInstance

/-- On any category `C`, `(⊤, isomorphisms C)` forms a weak factorization system. -/
theorem isWeakFactorizationSystem_top_isomorphisms (C : Type u) [Category.{v} C] :
    IsWeakFactorizationSystem (⊤ : MorphismProperty C) (isomorphisms C) := inferInstance

end MorphismProperty

/-! ### Part 3: Slice, Coslice, Equivalence, and Discrete Diagram Transfers -/
namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

section OverUnderTransfer

variable {C : Type u} [Category.{v} C]

/-- Every weak factorization system `(W₁, W₂)` on `C` induces a weak factorization system
`(W₁.over, W₂.over)` on the slice category `Over S` over any object `S : C`. -/
scoped instance IsWeakFactorizationSystem.over (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (S : C) :
    IsWeakFactorizationSystem (W₁.over (X := S)) (W₂.over (X := S)) := by
  have := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  have := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  exact IsWeakFactorizationSystem.mk' (W₁.over (X := S)) (W₂.over (X := S))
    fun i p hi hp ↦ by
      have := hasLiftingProperty_of_wfs i.left p.left hi hp
      exact HasLiftingProperty.over i p

/-- Every weak factorization system `(W₁, W₂)` on `C` induces a weak factorization system
`(W₁.under, W₂.under)` on the coslice category `Under S` under any object `S : C`. -/
scoped instance IsWeakFactorizationSystem.under (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (S : C) :
    IsWeakFactorizationSystem (W₁.under (X := S)) (W₂.under (X := S)) := by
  have := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  have := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  exact IsWeakFactorizationSystem.mk' (W₁.under (X := S)) (W₂.under (X := S))
    fun i p hi hp ↦ by
      have := hasLiftingProperty_of_wfs i.right p.right hi hp
      exact HasLiftingProperty.under i p

open scoped IsWeakFactorizationSystem in
/-- In `Over S`, the left lifting class `(W₂.over).llp` coincides with `W₁.over` whenever
`(W₁, W₂)` is a weak factorization system on `C`. -/
theorem llp_over_of_wfs (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂] (S : C) :
    (W₂.over (X := S)).llp = W₁.over (X := S) :=
  llp_eq_of_wfs (W₁.over (X := S)) (W₂.over (X := S))

open scoped IsWeakFactorizationSystem in
/-- In `Over S`, the right lifting class `(W₁.over).rlp` coincides with `W₂.over` whenever
`(W₁, W₂)` is a weak factorization system on `C`. -/
theorem rlp_over_of_wfs (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂] (S : C) :
    (W₁.over (X := S)).rlp = W₂.over (X := S) :=
  rlp_eq_of_wfs (W₁.over (X := S)) (W₂.over (X := S))

open scoped IsWeakFactorizationSystem in
/-- In `Under S`, the left lifting class `(W₂.under).llp` coincides with `W₁.under` whenever
`(W₁, W₂)` is a weak factorization system on `C`. -/
theorem llp_under_of_wfs (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂] (S : C) :
    (W₂.under (X := S)).llp = W₁.under (X := S) :=
  llp_eq_of_wfs (W₁.under (X := S)) (W₂.under (X := S))

open scoped IsWeakFactorizationSystem in
/-- In `Under S`, the right lifting class `(W₁.under).rlp` coincides with `W₂.under` whenever
`(W₁, W₂)` is a weak factorization system on `C`. -/
theorem rlp_under_of_wfs (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂] (S : C) :
    (W₁.under (X := S)).rlp = W₂.under (X := S) :=
  rlp_eq_of_wfs (W₁.under (X := S)) (W₂.under (X := S))

end OverUnderTransfer

section EquivalenceTransfer

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Pulling back a weak factorization system `(W₁, W₂)` on `C` along an equivalence of categories
`F : D ⥤ C` produces a weak factorization system `(W₁.inverseImage F, W₂.inverseImage F)` on `D`. -/
scoped instance IsWeakFactorizationSystem.inverseImage (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (F : D ⥤ C) [F.IsEquivalence] :
    IsWeakFactorizationSystem (W₁.inverseImage F) (W₂.inverseImage F) := by
  have := IsWeakFactorizationSystem.respectsIso_left W₁ W₂
  have := IsWeakFactorizationSystem.respectsIso_right W₁ W₂
  exact IsWeakFactorizationSystem.mk_of_llp_rlp (W₁.inverseImage F) (W₂.inverseImage F)
    (by rw [llp_inverseImage_of_isEquivalence F W₂, llp_eq_of_wfs W₁ W₂])
    (by rw [rlp_inverseImage_of_isEquivalence F W₁, rlp_eq_of_wfs W₁ W₂])

/-- Pushing forward a weak factorization system `(W₁, W₂)` on `C` along an equivalence of
categories `E : C ⥤ D` via `MorphismProperty.map` produces a weak factorization system
`(W₁.map E, W₂.map E)` on `D`. -/
scoped instance IsWeakFactorizationSystem.map (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (E : C ⥤ D) [E.IsEquivalence] :
    IsWeakFactorizationSystem (W₁.map E) (W₂.map E) := by
  have := IsWeakFactorizationSystem.respectsIso_left W₁ W₂
  have := IsWeakFactorizationSystem.respectsIso_right W₁ W₂
  change IsWeakFactorizationSystem
    (W₁.map E.asEquivalence.functor) (W₂.map E.asEquivalence.functor)
  rw [← W₁.inverseImage_equivalence_functor_eq_map_inverse E.asEquivalence,
    ← W₂.inverseImage_equivalence_functor_eq_map_inverse E.asEquivalence]
  infer_instance

/-- For isomorphism-invariant morphism properties `W₁, W₂` on `C` and an equivalence `F : D ⥤ C`,
`(W₁.inverseImage F, W₂.inverseImage F)` is a weak factorization system on `D` if and only if
`(W₁, W₂)` is a weak factorization system on `C`. -/
theorem isWeakFactorizationSystem_inverseImage_iff (W₁ W₂ : MorphismProperty C)
    [W₁.RespectsIso] [W₂.RespectsIso] (F : D ⥤ C) [F.IsEquivalence] :
    IsWeakFactorizationSystem (W₁.inverseImage F) (W₂.inverseImage F) ↔
      IsWeakFactorizationSystem W₁ W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ @IsWeakFactorizationSystem.inverseImage _ _ _ _ W₁ W₂ h F _⟩
  have hmap :
      IsWeakFactorizationSystem ((W₁.inverseImage F).map F) ((W₂.inverseImage F).map F) :=
    @IsWeakFactorizationSystem.map _ _ _ _ (W₁.inverseImage F) (W₂.inverseImage F) h F _
  rwa [W₁.map_inverseImage_eq_of_isEquivalence F,
    W₂.map_inverseImage_eq_of_isEquivalence F] at hmap

/-- For isomorphism-invariant morphism properties `W₁, W₂` on `C` and an equivalence `E : C ⥤ D`,
`(W₁.map E, W₂.map E)` is a weak factorization system on `D` if and only if `(W₁, W₂)` is a weak
factorization system on `C`. -/
theorem isWeakFactorizationSystem_map_iff (W₁ W₂ : MorphismProperty C)
    [W₁.RespectsIso] [W₂.RespectsIso] (E : C ⥤ D) [E.IsEquivalence] :
    IsWeakFactorizationSystem (W₁.map E) (W₂.map E) ↔
      IsWeakFactorizationSystem W₁ W₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ @IsWeakFactorizationSystem.map _ _ _ _ W₁ W₂ h E _⟩
  have hinv :
      IsWeakFactorizationSystem ((W₁.map E).inverseImage E) ((W₂.map E).inverseImage E) :=
    @IsWeakFactorizationSystem.inverseImage _ _ _ _ (W₁.map E) (W₂.map E) h E _
  rwa [W₁.inverseImage_map_eq_of_isEquivalence E,
    W₂.inverseImage_map_eq_of_isEquivalence E] at hinv

/-- Given weak factorization systems `(W₁, W₂)` on `C` and `(W₁', W₂')` on `D`, an equivalence
`F : C ⥤ D` identifies the left classes (`W₁'.inverseImage F = W₁`) if and only if it identifies
the right classes (`W₂'.inverseImage F = W₂`). -/
theorem IsWeakFactorizationSystem.inverseImage_left_eq_iff_inverseImage_right_eq
    (W₁ W₂ : MorphismProperty C) (W₁' W₂' : MorphismProperty D)
    [IsWeakFactorizationSystem W₁ W₂] [IsWeakFactorizationSystem W₁' W₂']
    (F : C ⥤ D) [F.IsEquivalence] :
    W₁'.inverseImage F = W₁ ↔ W₂'.inverseImage F = W₂ :=
  IsWeakFactorizationSystem.left_eq_iff_right_eq
    (W₁ := W₁'.inverseImage F) (W₂ := W₂'.inverseImage F) (W₁' := W₁) (W₂' := W₂)

/-- Given weak factorization systems `(W₁, W₂)` on `C` and `(W₁', W₂')` on `D`, an equivalence
`F : C ⥤ D` maps `W₁` to `W₁'` (`W₁.map F = W₁'`) if and only if it maps `W₂` to `W₂'`
(`W₂.map F = W₂'`). -/
theorem IsWeakFactorizationSystem.map_left_eq_iff_map_right_eq
    (W₁ W₂ : MorphismProperty C) (W₁' W₂' : MorphismProperty D)
    [IsWeakFactorizationSystem W₁ W₂] [IsWeakFactorizationSystem W₁' W₂']
    (F : C ⥤ D) [F.IsEquivalence] :
    W₁.map F = W₁' ↔ W₂.map F = W₂' :=
  IsWeakFactorizationSystem.left_eq_iff_right_eq
    (W₁ := W₁.map F) (W₂ := W₂.map F) (W₁' := W₁') (W₂' := W₂')

end EquivalenceTransfer

end MorphismProperty

section DiscreteDiagramLifting

variable {C : Type u} [Category.{v} C]

/-- In a functor category `K ⥤ C` indexed by a discrete category `K` (`[IsDiscrete K]`), if
`i.app k` has the left lifting property against `p.app k` at every object `k : K`, then the
natural transformation `i` has the left lifting property against `p`. -/
theorem HasLiftingProperty.functorCategory_of_isDiscrete {K : Type u'} [Category.{v'} K]
    [IsDiscrete K] {F G X Y : K ⥤ C} (i : F ⟶ G) (p : X ⟶ Y)
    (h : ∀ k : K, HasLiftingProperty (i.app k) (p.app k)) :
    HasLiftingProperty i p where
  sq_hasLift {u v} sq := by
    have := h
    let sqApp (k : K) : CommSq (u.app k) (i.app k) (p.app k) (v.app k) := ⟨congr_app sq.w k⟩
    refine ⟨⟨{
      l :=
        { app := fun k ↦ (sqApp k).lift
          naturality := fun k₁ k₂ φ ↦ by
            obtain rfl : k₁ = k₂ := IsDiscrete.eq_of_hom φ
            rw [Subsingleton.elim φ (𝟙 k₁), G.map_id, X.map_id, id_comp, comp_id] }
      fac_left := by ext k; exact (sqApp k).fac_left
      fac_right := by ext k; exact (sqApp k).fac_right }⟩⟩

/-- In a discrete diagram category `Discrete J ⥤ C`, objectwise left lifting at every
`j : Discrete J` implies `HasLiftingProperty i p`. -/
theorem HasLiftingProperty.discreteFunctorCategory {J : Type u'}
    {F G X Y : Discrete J ⥤ C} (i : F ⟶ G) (p : X ⟶ Y)
    (h : ∀ j : Discrete J, HasLiftingProperty (i.app j) (p.app j)) :
    HasLiftingProperty i p :=
  HasLiftingProperty.functorCategory_of_isDiscrete i p h

end DiscreteDiagramLifting

namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

section DiscreteDiagramWFS

variable {C : Type u} [Category.{v} C]

/-- If `(W₁, W₂)` admits factorizations in `C` and `K` is a discrete category (`[IsDiscrete K]`),
then `(W₁.functorCategory K, W₂.functorCategory K)` admits objectwise factorizations in `K ⥤ C`. -/
scoped instance HasFactorization.functorCategory_of_isDiscrete (W₁ W₂ : MorphismProperty C)
    [HasFactorization W₁ W₂] (K : Type u') [Category.{v'} K] [IsDiscrete K] :
    HasFactorization (W₁.functorCategory K) (W₂.functorCategory K) where
  nonempty_mapFactorizationData {F G} f := by
    let df (k : K) := factorizationData W₁ W₂ (f.app k)
    let Z : K ⥤ C :=
      { obj := fun k ↦ (df k).Z
        map := fun φ ↦ eqToHom (congrArg (fun k ↦ (df k).Z) (IsDiscrete.eq_of_hom φ))
        map_id := fun k ↦ eqToHom_refl ((df k).Z) _
        map_comp := fun φ ψ ↦
          (eqToHom_trans
            (congrArg (fun k ↦ (df k).Z) (IsDiscrete.eq_of_hom φ))
            (congrArg (fun k ↦ (df k).Z) (IsDiscrete.eq_of_hom ψ))).symm }
    refine ⟨{ Z := Z
              i := { app := fun k ↦ (df k).i
                     naturality := fun k₁ k₂ φ ↦ by
                       obtain rfl : k₁ = k₂ := IsDiscrete.eq_of_hom φ
                       rw [Subsingleton.elim φ (𝟙 k₁), F.map_id, Z.map_id, id_comp, comp_id] }
              p := { app := fun k ↦ (df k).p
                     naturality := fun k₁ k₂ φ ↦ by
                       obtain rfl : k₁ = k₂ := IsDiscrete.eq_of_hom φ
                       rw [Subsingleton.elim φ (𝟙 k₁), Z.map_id, G.map_id, id_comp, comp_id] }
              fac := by ext k; exact (df k).fac
              hi := fun k ↦ (df k).hi, hp := fun k ↦ (df k).hp }⟩

/-- If `(W₁, W₂)` admits factorizations in `C`, then
`(W₁.functorCategory (Discrete J), W₂.functorCategory (Discrete J))` admits factorizations in
`Discrete J ⥤ C` for any type `J`. -/
theorem HasFactorization.discreteFunctorCategory (W₁ W₂ : MorphismProperty C)
    [HasFactorization W₁ W₂] (J : Type u') :
    HasFactorization (W₁.functorCategory (Discrete J)) (W₂.functorCategory (Discrete J)) :=
  inferInstance

open scoped HasFactorization in
/-- Given a weak factorization system `(W₁, W₂)` on `C` and any discrete category `K`
(`[IsDiscrete K]`), the objectwise morphism properties
`(W₁.functorCategory K, W₂.functorCategory K)` form a weak factorization system on `K ⥤ C`. -/
scoped instance IsWeakFactorizationSystem.functorCategory_of_isDiscrete
    (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂]
    (K : Type u') [Category.{v'} K] [IsDiscrete K] :
    IsWeakFactorizationSystem (W₁.functorCategory K) (W₂.functorCategory K) := by
  have := IsWeakFactorizationSystem.isStableUnderRetracts_left W₁ W₂
  have := IsWeakFactorizationSystem.isStableUnderRetracts_right W₁ W₂
  exact IsWeakFactorizationSystem.mk' (W₁.functorCategory K) (W₂.functorCategory K)
    fun i p hi hp ↦ HasLiftingProperty.functorCategory_of_isDiscrete i p
      fun k ↦ hasLiftingProperty_of_wfs (i.app k) (p.app k) (hi k) (hp k)

/-- Given a weak factorization system `(W₁, W₂)` on `C` and any index type `J`, the objectwise
morphism properties `(W₁.functorCategory (Discrete J), W₂.functorCategory (Discrete J))` form a
weak factorization system on `Discrete J ⥤ C`. -/
theorem IsWeakFactorizationSystem.discreteFunctorCategory (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (J : Type u') :
    IsWeakFactorizationSystem
      (W₁.functorCategory (Discrete J)) (W₂.functorCategory (Discrete J)) := inferInstance

open scoped IsWeakFactorizationSystem in
/-- On `K ⥤ C` for discrete `K` (`[IsDiscrete K]`), `(W₂.functorCategory K).llp` coincides with
`W₁.functorCategory K` whenever `(W₁, W₂)` is a weak factorization system on `C`. -/
theorem llp_functorCategory_of_wfs_of_isDiscrete (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (K : Type u') [Category.{v'} K] [IsDiscrete K] :
    (W₂.functorCategory K).llp = W₁.functorCategory K :=
  llp_eq_of_wfs (W₁.functorCategory K) (W₂.functorCategory K)

open scoped IsWeakFactorizationSystem in
/-- On `K ⥤ C` for discrete `K` (`[IsDiscrete K]`), `(W₁.functorCategory K).rlp` coincides with
`W₂.functorCategory K` whenever `(W₁, W₂)` is a weak factorization system on `C`. -/
theorem rlp_functorCategory_of_wfs_of_isDiscrete (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (K : Type u') [Category.{v'} K] [IsDiscrete K] :
    (W₁.functorCategory K).rlp = W₂.functorCategory K :=
  rlp_eq_of_wfs (W₁.functorCategory K) (W₂.functorCategory K)

/-- On `Discrete J ⥤ C`, `(W₂.functorCategory (Discrete J)).llp` coincides with
`W₁.functorCategory (Discrete J)` whenever `(W₁, W₂)` is a weak factorization system on `C`. -/
theorem llp_discreteFunctorCategory_of_wfs (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (J : Type u') :
    (W₂.functorCategory (Discrete J)).llp = W₁.functorCategory (Discrete J) :=
  llp_functorCategory_of_wfs_of_isDiscrete W₁ W₂ (Discrete J)

/-- On `Discrete J ⥤ C`, `(W₁.functorCategory (Discrete J)).rlp` coincides with
`W₂.functorCategory (Discrete J)` whenever `(W₁, W₂)` is a weak factorization system on `C`. -/
theorem rlp_discreteFunctorCategory_of_wfs (W₁ W₂ : MorphismProperty C)
    [IsWeakFactorizationSystem W₁ W₂] (J : Type u') :
    (W₁.functorCategory (Discrete J)).rlp = W₂.functorCategory (Discrete J) :=
  rlp_functorCategory_of_wfs_of_isDiscrete W₁ W₂ (Discrete J)

end DiscreteDiagramWFS

end MorphismProperty

/-! ### Part 4: Crans–Kan Right-Induced Transfer Along an Adjunction -/
namespace Adjunction

open _root_.CategoryTheory.MorphismProperty MorphismProperty

section CransKanTransfer

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C}

/-- Under an adjunction `F ⊣ G`, the essential arrow image `(P.llp).map F` has the left lifting
property against every morphism property `W` on `D` satisfying `W ≤ P.inverseImage G`. -/
theorem map_llp_le_llp (adj : F ⊣ G) {P : MorphismProperty C} {W : MorphismProperty D}
    (h : W ≤ P.inverseImage G) :
    P.llp.map F ≤ W.llp := by
  rw [map_eq_isoClosure, isoClosure_le_iff]; exact adj.strictMap_llp_le_llp h

/-- Under an adjunction `F ⊣ G`, `(P.llp).map F ≤ (P.inverseImage G).llp` for every morphism
property `P` on `C`. -/
theorem map_llp_le_llp_inverseImage (adj : F ⊣ G) (P : MorphismProperty C) :
    P.llp.map F ≤ (P.inverseImage G).llp :=
  map_llp_le_llp adj le_rfl

/-- Under an adjunction `F ⊣ G`, `F` carries the left saturation `I.rlp.llp` of any generating
class `I` on `C` into `(I.rlp.inverseImage G).llp` on `D`. -/
theorem map_llp_rlp_le_llp_inverseImage_rlp (adj : F ⊣ G) (I : MorphismProperty C) :
    I.rlp.llp.map F ≤ (I.rlp.inverseImage G).llp :=
  map_llp_le_llp_inverseImage adj I.rlp

/-- Right adjoints preserve right saturation: under `F ⊣ G`, if `T` is right saturated on `C`,
then `T.inverseImage G` is right saturated on `D`. -/
theorem isRightSaturated_inverseImage (adj : F ⊣ G) (T : MorphismProperty C) [IsRightSaturated T] :
    IsRightSaturated (T.inverseImage G) := by
  rw [← IsRightSaturated.rlp_llp T, ← adj.rlp_strictMap T.llp]; infer_instance

/-- Under an adjunction `F ⊣ G`, the right-transferred class `I.rlp.inverseImage G` coincides with
both `(I.strictMap F).rlp` and `(I.map F).rlp`, and is right saturated on `D`. -/
theorem inverseImage_rlp_eq (adj : F ⊣ G) (I : MorphismProperty C) :
    I.rlp.inverseImage G = (I.strictMap F).rlp ∧ I.rlp.inverseImage G = (I.map F).rlp ∧
      IsRightSaturated (I.rlp.inverseImage G) :=
  ⟨(adj.rlp_strictMap I).symm, (rlp_map adj I).symm, isRightSaturated_inverseImage adj I.rlp⟩

/-- Crans–Kan right-induced weak factorization system along an adjunction `F ⊣ G`: for any
generating class `I` on `C` such that `((I.rlp.inverseImage G).llp, I.rlp.inverseImage G)` admits
factorizations in `D`, this pair forms a weak factorization system on `D`. -/
theorem isWeakFactorizationSystem_rightInduced (adj : F ⊣ G) (I : MorphismProperty C)
    [HasFactorization (I.rlp.inverseImage G).llp (I.rlp.inverseImage G)] :
    IsWeakFactorizationSystem (I.rlp.inverseImage G).llp (I.rlp.inverseImage G) :=
  IsWeakFactorizationSystem.mk_of_llp_rlp
    (I.rlp.inverseImage G).llp (I.rlp.inverseImage G) rfl
    (isRightSaturated_inverseImage adj I.rlp).rlp_llp

/-- Under `F ⊣ G`, if `(W₁, W₂)` is a weak factorization system on `C` generated by `I`
(`I.rlp = W₂`), then `F` maps the left class `W₁` into the right-induced left class
`(I.rlp.inverseImage G).llp` on `D`. -/
theorem map_left_le_rightInduced_of_rlp_eq (adj : F ⊣ G) {W₁ W₂ I : MorphismProperty C}
    [IsWeakFactorizationSystem W₁ W₂] (hI : I.rlp = W₂) :
    W₁.map F ≤ (I.rlp.inverseImage G).llp := by
  rw [hI, ← llp_eq_of_wfs W₁ W₂]; exact map_llp_le_llp_inverseImage adj W₂

/-- Generator-free Crans–Kan right-induced transfer along `F ⊣ G`: for any weak factorization
system `(W₁, W₂)` on `C` such that `((W₂.inverseImage G).llp, W₂.inverseImage G)` admits
factorizations in `D`, that pair forms a weak factorization system on `D` whose left class contains
`W₁.map F`. -/
theorem isWeakFactorizationSystem_rightInduced_of_wfs (adj : F ⊣ G)
    (W₁ W₂ : MorphismProperty C) [IsWeakFactorizationSystem W₁ W₂]
    [HasFactorization (W₂.inverseImage G).llp (W₂.inverseImage G)] :
    IsWeakFactorizationSystem (W₂.inverseImage G).llp (W₂.inverseImage G) ∧
      W₁.map F ≤ (W₂.inverseImage G).llp := by
  have := IsWeakFactorizationSystem.isRightSaturated_right W₁ W₂
  refine ⟨IsWeakFactorizationSystem.mk_of_llp_rlp
    (W₂.inverseImage G).llp (W₂.inverseImage G) rfl
    (isRightSaturated_inverseImage adj W₂).rlp_llp, ?_⟩
  rw [← llp_eq_of_wfs W₁ W₂]
  exact map_llp_le_llp_inverseImage adj W₂

/-- Crans–Kan transfer via Quillen's small object argument: under `F ⊣ G`, if `I.strictMap F`
permits the small object argument (`HasSmallObjectArgument.{w}`), then
`((I.rlp.inverseImage G).llp, I.rlp.inverseImage G)` admits a functorial factorization and forms a
weak factorization system on `D`. -/
theorem isWeakFactorizationSystem_rightInduced_of_hasSmallObjectArgument (adj : F ⊣ G)
    (I : MorphismProperty C) [HasSmallObjectArgument.{w} (I.strictMap F)] :
    HasFunctorialFactorization (I.rlp.inverseImage G).llp (I.rlp.inverseImage G) ∧
      IsWeakFactorizationSystem (I.rlp.inverseImage G).llp (I.rlp.inverseImage G) := by
  have hfun : HasFunctorialFactorization (I.rlp.inverseImage G).llp (I.rlp.inverseImage G) := by
    rw [← adj.rlp_strictMap I]
    infer_instance
  exact ⟨hfun, isWeakFactorizationSystem_rightInduced adj I⟩

end CransKanTransfer

end Adjunction

/-! ### Part 5: Non-Orthogonal `(monomorphisms (Type u), epimorphisms (Type u))` WFS & Witnesses -/
namespace MorphismProperty

open _root_.CategoryTheory.MorphismProperty

section SetMonoEpiNonOrthogonalWFS

/-- Explicit disjoint-union functorial `(monomorphisms (Type u), epimorphisms (Type u))`
factorization on `Type u`, factoring each arrow `f : X ⟶ Y` through `X ⊕ Y` via `Sum.inl` followed
by `Sum.elim f id` and acting on arrow morphisms `φ` via `Sum.map φ.left φ.right`. -/
@[expose]
def monoEpiFunctorialFactorizationType :
    FunctorialFactorizationData (monomorphisms (Type u)) (epimorphisms (Type u)) where
  Z := { obj := fun f ↦ f.left ⊕ f.right
         map := fun φ ↦ TypeCat.ofHom (Sum.map φ.left φ.right)
         map_id := fun _ ↦ by ext x; cases x <;> rfl
         map_comp := fun _ _ ↦ by ext x; cases x <;> rfl }
  i := { app := fun _ ↦ TypeCat.ofHom Sum.inl, naturality := fun _ _ _ ↦ by ext x; rfl }
  p := { app := fun f ↦ TypeCat.ofHom (Sum.elim f.hom id)
         naturality := fun _ _ φ ↦ by
           ext (a | b); exacts [ConcreteCategory.congr_hom φ.w a, rfl] }
  fac := by ext f x; rfl
  hi := fun _ ↦ (mono_iff_injective _).mpr Sum.inl_injective
  hp := fun _ ↦ (epi_iff_surjective _).mpr fun y ↦ ⟨Sum.inr y, rfl⟩

/-- Definitional characterization of `monoEpiFunctorialFactorizationType`. -/
lemma monoEpiFunctorialFactorizationType_def : monoEpiFunctorialFactorizationType.{u} =
      { Z :=
          { obj := fun f ↦ f.left ⊕ f.right
            map := fun φ ↦ TypeCat.ofHom (Sum.map φ.left φ.right)
            map_id := fun _ ↦ by ext x; cases x <;> rfl
            map_comp := fun _ _ ↦ by ext x; cases x <;> rfl }
        i :=
          { app := fun _ ↦ TypeCat.ofHom Sum.inl
            naturality := fun _ _ _ ↦ by ext x; rfl }
        p :=
          { app := fun f ↦ TypeCat.ofHom (Sum.elim f.hom id)
            naturality := fun _ _ φ ↦ by
              ext (a | b); exacts [ConcreteCategory.congr_hom φ.w a, rfl] }
        fac := by ext f x; rfl
        hi := fun _ ↦ (mono_iff_injective _).mpr Sum.inl_injective
        hp := fun _ ↦ (epi_iff_surjective _).mpr fun y ↦ ⟨Sum.inr y, rfl⟩ } := rfl

/-- Intermediate object of `monoEpiFunctorialFactorizationType` on `f` is `f.left ⊕ f.right`. -/
@[simp, grind =]
lemma monoEpiFunctorialFactorizationType_Z_obj (f : CategoryTheory.Arrow (Type u)) :
    monoEpiFunctorialFactorizationType.Z.obj f = (f.left ⊕ f.right) := rfl

/-- Action of `monoEpiFunctorialFactorizationType.Z` on an arrow morphism `φ`. -/
@[simp, grind =]
lemma monoEpiFunctorialFactorizationType_Z_map {f g : CategoryTheory.Arrow (Type u)} (φ : f ⟶ g) :
    monoEpiFunctorialFactorizationType.Z.map φ = TypeCat.ofHom (Sum.map φ.left φ.right) := rfl

/-- Left factor of `monoEpiFunctorialFactorizationType` on `f` is `Sum.inl`. -/
@[simp, grind =]
lemma monoEpiFunctorialFactorizationType_i_app (f : CategoryTheory.Arrow (Type u)) :
    monoEpiFunctorialFactorizationType.i.app f = TypeCat.ofHom Sum.inl := rfl

/-- Right factor of `monoEpiFunctorialFactorizationType` on `f` is `Sum.elim f.hom id`. -/
@[simp, grind =]
lemma monoEpiFunctorialFactorizationType_p_app (f : CategoryTheory.Arrow (Type u)) :
    monoEpiFunctorialFactorizationType.p.app f = TypeCat.ofHom (Sum.elim f.hom id) := rfl

/-- `(monomorphisms (Type u), epimorphisms (Type u))` admits a functorial factorization on
`Type u`. -/
scoped instance instHasFunctorialFactorizationMonomorphismsEpimorphismsType :
    HasFunctorialFactorization (monomorphisms (Type u)) (epimorphisms (Type u)) :=
  ⟨⟨monoEpiFunctorialFactorizationType⟩⟩

/-- `(monomorphisms (Type u), epimorphisms (Type u))` admits factorizations on `Type u`. -/
scoped instance instHasFactorizationMonomorphismsEpimorphismsType :
    HasFactorization (monomorphisms (Type u)) (epimorphisms (Type u)) := inferInstance

/-- Monomorphisms (injective maps) and epimorphisms (surjective maps) form a weak factorization
system on `Type u`. -/
scoped instance instIsWeakFactorizationSystemMonomorphismsEpimorphismsType :
    IsWeakFactorizationSystem (monomorphisms (Type u)) (epimorphisms (Type u)) :=
  IsWeakFactorizationSystem.mk_of_llp_rlp
    (monomorphisms (Type u)) (epimorphisms (Type u))
    llp_epimorphisms_type rlp_monomorphisms_type

/-- In `Type u`, `(monomorphisms (Type u), epimorphisms (Type u))` is a functorial weak
factorization system with `(epimorphisms (Type u)).llp = monomorphisms (Type u)` and
`(monomorphisms (Type u)).rlp = epimorphisms (Type u)`, which is not an orthogonal factorization
system. -/
theorem isWeakFactorizationSystem_not_orthogonal_monomorphisms_epimorphisms_type :
    IsWeakFactorizationSystem (monomorphisms (Type u)) (epimorphisms (Type u)) ∧
      HasFunctorialFactorization (monomorphisms (Type u)) (epimorphisms (Type u)) ∧
      (epimorphisms (Type u)).llp = monomorphisms (Type u) ∧
      (monomorphisms (Type u)).rlp = epimorphisms (Type u) ∧
      ¬ IsOrthogonalFactorization (monomorphisms (Type u)) (epimorphisms (Type u)) :=
  ⟨inferInstance, inferInstance, llp_epimorphisms_type, rlp_monomorphisms_type,
    not_isOrthogonalFactorization_monomorphisms_epimorphisms_type⟩

private def wfsInjBoolToFin3 : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)

private def wfsSurjFin3ToBool : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private lemma not_isIso_wfsSurjFin3ToBool : ¬ IsIso wfsSurjFin3ToBool.{u} := fun h ↦ by
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
    ((isIso_iff_bijective _).mp h).1 rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

/-- The pair `(isomorphisms (Type u), isomorphisms (Type u))` is not a weak factorization system on
`Type u`. -/
theorem not_isWeakFactorizationSystem_isomorphisms_self_type :
    ¬ IsWeakFactorizationSystem (isomorphisms (Type u)) (isomorphisms (Type u)) := fun h ↦
  not_isIso_wfsSurjFin3ToBool
    (of_eq_top ((rlp_isomorphisms (C := Type u)).symm.trans h.rlp).symm wfsSurjFin3ToBool.{u})

/-- The pair `(⊤, ⊤)` is not a weak factorization system on `Type u`. -/
theorem not_isWeakFactorizationSystem_top_self_type :
    ¬ IsWeakFactorizationSystem (⊤ : MorphismProperty (Type u)) ⊤ := fun h ↦
  not_isIso_wfsSurjFin3ToBool
    (of_eq_top ((llp_top (C := Type u)).symm.trans h.llp) wfsSurjFin3ToBool.{u})

/-- Non-vacuity `[Nontrivial]` witness for genuinely weak (non-orthogonal) functorial weak
factorization systems in `Type u`: `(monomorphisms (Type u), epimorphisms (Type u))` is a
functorial weak factorization system that is not orthogonal, strictly distinct from
`isomorphisms (Type u)` and `⊤`, and contains non-isomorphic arrows between `[Nontrivial]`
carriers in both classes. -/
theorem exists_nontrivial_nonorthogonal_isWeakFactorizationSystem :
    ∃ (W₁ W₂ : MorphismProperty (Type u)) (A B : Type u) (i : A ⟶ B) (p : B ⟶ A),
      Nontrivial A ∧ Nontrivial B ∧ ¬ IsIso i ∧ ¬ IsIso p ∧ W₁ i ∧ W₂ p ∧
        W₁ ≠ isomorphisms (Type u) ∧ W₂ ≠ isomorphisms (Type u) ∧ W₁ ≠ ⊤ ∧ W₂ ≠ ⊤ ∧
        HasFunctorialFactorization W₁ W₂ ∧ IsWeakFactorizationSystem W₁ W₂ ∧
        ¬ IsOrthogonalFactorization W₁ W₂ := by
  have hnb : Nontrivial (ULift.{u} Bool) :=
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩
  have hnf : Nontrivial (ULift.{u} (Fin 3)) :=
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩
  have hmono : monomorphisms (Type u) wfsInjBoolToFin3.{u} :=
    (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
      have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
      cases x₁ <;> cases x₂ <;> first | rfl | exact absurd (congrArg Fin.val hval) (by decide)
  have hepi : epimorphisms (Type u) wfsSurjFin3ToBool.{u} :=
    (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by cases b; exacts [⟨ULift.up 1, rfl⟩, ⟨ULift.up 0, rfl⟩]
  have hniso_i : ¬ IsIso wfsInjBoolToFin3.{u} := fun h ↦ by
    obtain ⟨⟨x⟩, hx⟩ := ((isIso_iff_bijective _).mp h).2 (ULift.up 2)
    have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
    cases x <;> exact absurd (congrArg Fin.val hval) (by decide)
  exact ⟨monomorphisms (Type u), epimorphisms (Type u), ULift.{u} Bool, ULift.{u} (Fin 3),
    wfsInjBoolToFin3, wfsSurjFin3ToBool, hnb, hnf, hniso_i, not_isIso_wfsSurjFin3ToBool,
    hmono, hepi, monomorphisms_type_ne_isomorphisms, epimorphisms_type_ne_isomorphisms,
    monomorphisms_type_ne_top, epimorphisms_type_ne_top, inferInstance, inferInstance,
    not_isOrthogonalFactorization_monomorphisms_epimorphisms_type⟩

/-- Non-tautology `[Nontrivial]` negative witness for `IsWeakFactorizationSystem` in `Type u`:
`(isomorphisms (Type u), isomorphisms (Type u))` is inhabited on `[Nontrivial]` carriers yet fails
to form a weak factorization system. -/
theorem exists_not_isWeakFactorizationSystem :
    ∃ (W₁ W₂ : MorphismProperty (Type u)) (A B : Type u) (f : A ⟶ A) (g : B ⟶ B),
      Nontrivial A ∧ Nontrivial B ∧ W₁ f ∧ W₂ g ∧ ¬ IsWeakFactorizationSystem W₁ W₂ :=
  ⟨isomorphisms (Type u), isomorphisms (Type u), ULift.{u} Bool, ULift.{u} (Fin 3),
    𝟙 (ULift.{u} Bool), 𝟙 (ULift.{u} (Fin 3)),
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩,
    isomorphisms.infer_property _, isomorphisms.infer_property _,
    not_isWeakFactorizationSystem_isomorphisms_self_type⟩

end SetMonoEpiNonOrthogonalWFS

end MorphismProperty

end PaperLib.CategoryTheory
