module

public import PaperLib.CategoryTheory.RegularCategory.LiftingProperties.GaloisClosure
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.SmallObject.Basic

import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Relative Cell Complexes, Cellular Closure, and Quillen's Small Object Argument

This module develops the cofibrant hull operators associated to a generating morphism property `I`
on a category `C` in an index universe `w`—namely the class of relative `I`-cell complexes
(`PaperLib.CategoryTheory.MorphismProperty.relativeCellComplexes`) and its retract-cellular hull
(`PaperLib.CategoryTheory.MorphismProperty.cellularClosure`)—together with their universal
least-hull properties, right-lifting invariance, and the weak factorization systems produced by
Quillen's small object argument (`CategoryTheory.MorphismProperty.HasSmallObjectArgument`).

## Main declarations (inside `namespace PaperLib.CategoryTheory`)
- `MorphismProperty.relativeCellComplexes`, `MorphismProperty.cellularClosure`: the class of
  `w`-indexed transfinite compositions of pushouts of `w`-coproducts of morphisms in `I`, and its
  arrow-retract closure.
- `MorphismProperty.mem_relativeCellComplexes_of_transfiniteCompositionOfShape`,
  `MorphismProperty.mem_relativeCellComplexes_of_relativeCellComplex`: bridges from
  `MorphismProperty.TransfiniteCompositionOfShape` and `HomotopicalAlgebra.RelativeCellComplex`.
- `MorphismProperty.le_pushouts_coproducts`,
  `MorphismProperty.pushouts_coproducts_le_relativeCellComplexes`,
  `MorphismProperty.le_relativeCellComplexes`,
  `MorphismProperty.relativeCellComplexes_le_cellularClosure`,
  `MorphismProperty.le_cellularClosure`,
  `MorphismProperty.relativeCellComplexes_le_llp_rlp`,
  `MorphismProperty.cellularClosure_le_llp_rlp`,
  `MorphismProperty.relativeCellComplexes_monotone`,
  `MorphismProperty.cellularClosure_monotone`,
  `MorphismProperty.rlp_relativeCellComplexes`,
  `MorphismProperty.rlp_cellularClosure`: soundness inclusion chain, monotonicity, and invariance
  of right lifting classes.
- `MorphismProperty.relativeCellComplexes_le_of_isStable`,
  `MorphismProperty.relativeCellComplexes_le_iff`,
  `MorphismProperty.cellularClosure_le_of_isStable`,
  `MorphismProperty.cellularClosure_le_iff`,
  `MorphismProperty.cellularClosure_le_of_isLeftSaturated`,
  `MorphismProperty.cellularClosure_le_iff_of_isLeftSaturated`: universal least-hull
  characterizations and boundary laws (`⊥`, `isomorphisms C`, `⊤`, `isoClosure`).
- `MorphismProperty.llp_rlp_eq_cellularClosure_of_hasFactorization`,
  `MorphismProperty.isWeakFactorizationSystem_cellularClosure_of_hasFactorization`,
  `MorphismProperty.instIsWeakFactorizationSystemLlpRlpOfHasSmallObjectArgument`,
  `MorphismProperty.llp_rlp_eq_cellularClosure`,
  `MorphismProperty.smallObjectCellFunctorialFactorization`,
  `MorphismProperty.instHasFunctorialFactorizationRelativeCellComplexes`,
  `MorphismProperty.instHasFunctorialFactorizationCellularClosure`,
  `MorphismProperty.instIsWeakFactorizationSystemCellularClosure`,
  `MorphismProperty.instIsLeftSaturatedCellularClosure`,
  `MorphismProperty.exists_factorization_relativeCellComplexes`,
  `MorphismProperty.mem_llp_rlp_iff_exists_retract_relativeCellComplexes`: Quillen's small object
  argument weak factorization system, genuine relative `I`-cell functorial factorization, and
  retract characterization of `I.rlp.llp`.
- `MorphismProperty.instIsSmallSingle`,
  `MorphismProperty.hasSmallObjectArgument_of_isCardinalPresentable`,
  `MorphismProperty.hasSmallObjectArgument_of_isFinitelyPresentable`,
  `MorphismProperty.hasSmallObjectArgument_of_finite_type`,
  `MorphismProperty.hasSmallObjectArgument_single_of_finite_type`: singleton smallness,
  presentability, and finite-domain criteria for `HasSmallObjectArgument`, together with concrete
  `[Nontrivial]` positive and negative witnesses on `Type u`.

## Source correspondence (inside `namespace PaperLib.CategoryTheory`)
- module overview and scope.
-
  `MorphismProperty.relativeCellComplexes`, `MorphismProperty.relativeCellComplexes_def`,
  `MorphismProperty.mem_relativeCellComplexes_iff`,
  `MorphismProperty.mem_relativeCellComplexes_of_transfiniteCompositionOfShape`,
  `MorphismProperty.mem_relativeCellComplexes_of_relativeCellComplex`,
  `MorphismProperty.cellularClosure`, `MorphismProperty.cellularClosure_def`,
  `MorphismProperty.cellularClosure_eq_retracts_transfiniteCompositions`,
  `MorphismProperty.mem_cellularClosure_iff`.
-
  `MorphismProperty.le_pushouts_coproducts`,
  `MorphismProperty.pushouts_coproducts_le_relativeCellComplexes`,
  `MorphismProperty.le_relativeCellComplexes`,
  `MorphismProperty.relativeCellComplexes_le_cellularClosure`,
  `MorphismProperty.le_cellularClosure`, `MorphismProperty.relativeCellComplexes_le_llp_rlp`,
  `MorphismProperty.cellularClosure_le_llp_rlp`, `MorphismProperty.relativeCellComplexes_monotone`,
  `MorphismProperty.cellularClosure_monotone`, `MorphismProperty.rlp_relativeCellComplexes`,
  `MorphismProperty.rlp_cellularClosure`, `MorphismProperty.llp_rlp_relativeCellComplexes`,
  `MorphismProperty.llp_rlp_cellularClosure`, `MorphismProperty.relativeCellComplexes_le_iff`,
  `MorphismProperty.relativeCellComplexes_le_of_isStable`,
  `MorphismProperty.cellularClosure_le_iff`, `MorphismProperty.cellularClosure_le_of_isStable`,
  `MorphismProperty.cellularClosure_le_of_isLeftSaturated`,
  `MorphismProperty.cellularClosure_le_iff_of_isLeftSaturated`,
  `MorphismProperty.instRespectsIsoRelativeCellComplexes`,
  `MorphismProperty.instContainsIdentitiesRelativeCellComplexes`,
  `MorphismProperty.isomorphisms_le_relativeCellComplexes`,
  `MorphismProperty.isomorphisms_le_cellularClosure`,
  `MorphismProperty.instIsStableUnderRetractsCellularClosure`,
  `MorphismProperty.instRespectsIsoCellularClosure`,
  `MorphismProperty.instContainsIdentitiesCellularClosure`,
  `MorphismProperty.retracts_cellularClosure`, `MorphismProperty.relativeCellComplexes_bot`,
  `MorphismProperty.cellularClosure_bot`, `MorphismProperty.relativeCellComplexes_isomorphisms`,
  `MorphismProperty.cellularClosure_isomorphisms`, `MorphismProperty.relativeCellComplexes_top`,
  `MorphismProperty.cellularClosure_top`, `MorphismProperty.relativeCellComplexes_isoClosure`,
  `MorphismProperty.cellularClosure_isoClosure`,
  `MorphismProperty.llp_rlp_eq_cellularClosure_of_hasFactorization`,
  `MorphismProperty.isWeakFactorizationSystem_cellularClosure_of_hasFactorization`,
  `MorphismProperty.instIsWeakFactorizationSystemLlpRlpOfHasSmallObjectArgument`,
  `MorphismProperty.isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument`,
  `MorphismProperty.llp_rlp_eq_cellularClosure`,
  `MorphismProperty.smallObjectCellFunctorialFactorization`,
  `MorphismProperty.instHasFunctorialFactorizationRelativeCellComplexes`,
  `MorphismProperty.instHasFactorizationRelativeCellComplexes`,
  `MorphismProperty.instHasFunctorialFactorizationCellularClosure`,
  `MorphismProperty.instHasFactorizationCellularClosure`,
  `MorphismProperty.instIsWeakFactorizationSystemCellularClosure`,
  `MorphismProperty.instIsLeftSaturatedCellularClosure`,
  `MorphismProperty.cellularClosure_cellularClosure_of_hasSmallObjectArgument`,
  `MorphismProperty.exists_factorization_relativeCellComplexes`,
  `MorphismProperty.mem_llp_rlp_iff_exists_retract_relativeCellComplexes`,
  `MorphismProperty.instIsSmallSingle`,
  `MorphismProperty.hasSmallObjectArgument_of_isCardinalPresentable`,
  `MorphismProperty.hasSmallObjectArgument_of_isFinitelyPresentable`,
  `MorphismProperty.hasSmallObjectArgument_of_finite_type`,
  `MorphismProperty.hasSmallObjectArgument_single_of_finite_type`,
  `MorphismProperty.exists_nontrivial_mem_relativeCellComplexes`,
  `MorphismProperty.exists_nontrivial_not_mem_cellularClosure`,
  `MorphismProperty.exists_nontrivial_hasSmallObjectArgument`,
  `MorphismProperty.not_isSmall_top_type`, `MorphismProperty.not_hasSmallObjectArgument_top_type`.

## References

* Axel Osmond, *On Diers theory of Spectrum I : Stable functors and right multi-adjoints*,
  arXiv:2012.00853 (2020) (source licensed under CC BY 4.0).
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits

namespace PaperLib.CategoryTheory.MorphismProperty

open _root_.CategoryTheory.MorphismProperty

section CellularClosure

variable {C : Type u} [Category.{v} C]

/-- The class of relative `I`-cell complexes in universe `w`, consisting of all `w`-indexed
transfinite compositions of pushouts of `w`-small coproducts of morphisms in `I`. -/
@[expose, pp_with_univ]
def relativeCellComplexes (I : MorphismProperty C) : MorphismProperty C :=
  transfiniteCompositions.{w} (coproducts.{w} I).pushouts

/-- Definitional unfolding of `relativeCellComplexes`. -/
lemma relativeCellComplexes_def (I : MorphismProperty C) :
    relativeCellComplexes.{w} I = transfiniteCompositions.{w} (coproducts.{w} I).pushouts := rfl

/-- Membership characterization of `relativeCellComplexes.{w} I`. -/
@[grind =]
lemma mem_relativeCellComplexes_iff {I : MorphismProperty C} {X Y : C} {f : X ⟶ Y} :
    relativeCellComplexes.{w} I f ↔
      ∃ (J : Type w) (_ : LinearOrder J) (_ : SuccOrder J) (_ : OrderBot J)
        (_ : WellFoundedLT J), (coproducts.{w} I).pushouts.transfiniteCompositionsOfShape J f :=
  ((coproducts.{w} I).pushouts).transfiniteCompositions_iff f

/-- Every `J`-indexed transfinite composition (`J : Type w`) of pushouts of `w`-coproducts of
morphisms in `I` belongs to `relativeCellComplexes.{w} I`. -/
theorem mem_relativeCellComplexes_of_transfiniteCompositionOfShape {I : MorphismProperty C}
    {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
    {X Y : C} {f : X ⟶ Y}
    (hf : (coproducts.{w} I).pushouts.TransfiniteCompositionOfShape J f) :
    relativeCellComplexes.{w} I f :=
  transfiniteCompositionsOfShape_le_transfiniteCompositions
    (coproducts.{w} I).pushouts J f hf.mem

/-- Every `HomotopicalAlgebra.RelativeCellComplex.{w}` indexed by a well-ordered type `J : Type w`
whose attached basic cells belong to `I` lies in `relativeCellComplexes.{w} I`. -/
theorem mem_relativeCellComplexes_of_relativeCellComplex {I : MorphismProperty C}
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {α : J → Type*} {A B : (j : J) → α j → C}
    {basicCell : (j : J) → (i : α j) → A j i ⟶ B j i} {X Y : C} {f : X ⟶ Y}
    (c : HomotopicalAlgebra.RelativeCellComplex.{w} basicCell f)
    (hc : ∀ s : c.Cells, I (basicCell s.j s.i)) :
    relativeCellComplexes.{w} I f :=
  mem_relativeCellComplexes_of_transfiniteCompositionOfShape (c.transfiniteCompositionOfShape' hc)

/-- The cellular closure (retract-cellular hull) of `I` in universe `w`, consisting of all arrow
retracts of relative `I`-cell complexes in `relativeCellComplexes.{w} I`. -/
@[expose, pp_with_univ]
def cellularClosure (I : MorphismProperty C) : MorphismProperty C :=
  (relativeCellComplexes.{w} I).retracts

/-- Definitional unfolding of `cellularClosure`. -/
lemma cellularClosure_def (I : MorphismProperty C) :
    cellularClosure.{w} I = (relativeCellComplexes.{w} I).retracts := rfl

/-- Explicit expansion of `cellularClosure.{w} I` as the arrow-retract closure of `w`-transfinite
compositions of pushouts of `w`-coproducts of morphisms in `I`. -/
lemma cellularClosure_eq_retracts_transfiniteCompositions (I : MorphismProperty C) :
    cellularClosure.{w} I =
      (transfiniteCompositions.{w} (coproducts.{w} I).pushouts).retracts := rfl

/-- Membership characterization of `cellularClosure.{w} I` as arrow retracts of relative `I`-cell
complexes. -/
@[grind =]
lemma mem_cellularClosure_iff {I : MorphismProperty C} {X Y : C} {f : X ⟶ Y} :
    cellularClosure.{w} I f ↔
      ∃ (X' Y' : C) (g : X' ⟶ Y'),
        Nonempty (RetractArrow f g) ∧ relativeCellComplexes.{w} I g :=
  ⟨fun ⟨X', Y', g, h, hg⟩ ↦ ⟨X', Y', g, ⟨h⟩, hg⟩,
    fun ⟨X', Y', g, ⟨h⟩, hg⟩ ↦ ⟨X', Y', g, h, hg⟩⟩

/-! ### Monotonicity, Soundness Chain, and Right-Lifting Invariance -/

/-- Every generating morphism in `I` belongs to `(coproducts.{w} I).pushouts`. -/
theorem le_pushouts_coproducts (I : MorphismProperty C) :
    I ≤ (coproducts.{w} I).pushouts :=
  (le_coproducts.{w} I).trans (coproducts.{w} I).le_pushouts

/-- Every pushout of a `w`-coproduct of morphisms in `I` is a relative `I`-cell complex. -/
theorem pushouts_coproducts_le_relativeCellComplexes (I : MorphismProperty C) :
    (coproducts.{w} I).pushouts ≤ relativeCellComplexes.{w} I :=
  le_transfiniteCompositions.{w} (coproducts.{w} I).pushouts

/-- Every generating morphism in `I` is a relative `I`-cell complex. -/
theorem le_relativeCellComplexes (I : MorphismProperty C) :
    I ≤ relativeCellComplexes.{w} I :=
  (le_pushouts_coproducts.{w} I).trans (pushouts_coproducts_le_relativeCellComplexes.{w} I)

/-- Every relative `I`-cell complex belongs to the cellular closure of `I`. -/
theorem relativeCellComplexes_le_cellularClosure (I : MorphismProperty C) :
    relativeCellComplexes.{w} I ≤ cellularClosure.{w} I :=
  (relativeCellComplexes.{w} I).le_retracts

/-- Every generating morphism in `I` belongs to the cellular closure of `I`. -/
theorem le_cellularClosure (I : MorphismProperty C) :
    I ≤ cellularClosure.{w} I :=
  (le_relativeCellComplexes.{w} I).trans (relativeCellComplexes_le_cellularClosure.{w} I)

/-- Every relative `I`-cell complex has the left lifting property against `I.rlp`. -/
theorem relativeCellComplexes_le_llp_rlp (I : MorphismProperty C) :
    relativeCellComplexes.{w} I ≤ I.rlp.llp :=
  transfiniteCompositions_pushouts_coproducts_le_llp_rlp I

/-- Every morphism in the cellular closure of `I` has the left lifting property against `I.rlp`. -/
theorem cellularClosure_le_llp_rlp (I : MorphismProperty C) :
    cellularClosure.{w} I ≤ I.rlp.llp :=
  retracts_transfiniteComposition_pushouts_coproducts_le_llp_rlp I

/-- The relative cell complex operator `relativeCellComplexes.{w}` is monotone. -/
theorem relativeCellComplexes_monotone :
    Monotone (relativeCellComplexes.{w} (C := C)) :=
  fun _ _ h ↦ transfiniteCompositions_monotone.{w} (pushouts_monotone (coproducts_monotone.{w} h))

/-- The cellular closure operator `cellularClosure.{w}` is monotone. -/
theorem cellularClosure_monotone :
    Monotone (cellularClosure.{w} (C := C)) :=
  fun _ _ h ↦ retracts_monotone (relativeCellComplexes_monotone.{w} h)

/-- Passing to relative `I`-cell complexes preserves the right lifting class `I.rlp`. -/
@[simp, grind =]
theorem rlp_relativeCellComplexes (I : MorphismProperty C) :
    (relativeCellComplexes.{w} I).rlp = I.rlp :=
  le_antisymm (antitone_rlp (le_relativeCellComplexes.{w} I))
    ((le_llp_iff_le_rlp _ _).mp (relativeCellComplexes_le_llp_rlp.{w} I))

/-- Passing to the cellular closure of `I` preserves the right lifting class `I.rlp`. -/
@[simp, grind =]
theorem rlp_cellularClosure (I : MorphismProperty C) :
    (cellularClosure.{w} I).rlp = I.rlp :=
  le_antisymm (antitone_rlp (le_cellularClosure.{w} I))
    ((le_llp_iff_le_rlp _ _).mp (cellularClosure_le_llp_rlp.{w} I))

/-- Passing to relative `I`-cell complexes preserves the left lifting closure `I.rlp.llp`. -/
@[grind =]
theorem llp_rlp_relativeCellComplexes (I : MorphismProperty C) :
    (relativeCellComplexes.{w} I).rlp.llp = I.rlp.llp := by
  rw [rlp_relativeCellComplexes]

/-- Passing to the cellular closure of `I` preserves the left lifting closure `I.rlp.llp`. -/
@[grind =]
theorem llp_rlp_cellularClosure (I : MorphismProperty C) :
    (cellularClosure.{w} I).rlp.llp = I.rlp.llp := by
  rw [rlp_cellularClosure]

/-! ### Least-Hull Universal Property, Structural Instances, and Boundary Laws -/

/-- If `W` is stable under `w`-coproducts, pushouts, and `w`-transfinite compositions, then
`relativeCellComplexes.{w} I ≤ W` if and only if `I ≤ W`. -/
@[simp, grind =]
theorem relativeCellComplexes_le_iff {I W : MorphismProperty C}
    [IsStableUnderCoproducts.{w} W] [W.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} W] :
    relativeCellComplexes.{w} I ≤ W ↔ I ≤ W := by
  rw [relativeCellComplexes_def, transfiniteCompositions_le_iff, pushouts_le_iff, coproducts_le_iff]

/-- Least-hull property of `relativeCellComplexes.{w} I` among morphism properties stable under
`w`-coproducts, pushouts, and `w`-transfinite compositions. -/
theorem relativeCellComplexes_le_of_isStable {I W : MorphismProperty C}
    [IsStableUnderCoproducts.{w} W] [W.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} W] (h : I ≤ W) :
    relativeCellComplexes.{w} I ≤ W :=
  (relativeCellComplexes_le_iff.{w}).mpr h

/-- If `W` is stable under `w`-coproducts, pushouts, `w`-transfinite compositions, and arrow
retracts, then `cellularClosure.{w} I ≤ W` if and only if `I ≤ W`. -/
@[simp, grind =]
theorem cellularClosure_le_iff {I W : MorphismProperty C}
    [IsStableUnderCoproducts.{w} W] [W.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} W] [W.IsStableUnderRetracts] :
    cellularClosure.{w} I ≤ W ↔ I ≤ W := by
  rw [cellularClosure_def, retracts_le_iff, relativeCellComplexes_le_iff]

/-- Least-hull property of `cellularClosure.{w} I` among morphism properties stable under
`w`-coproducts, pushouts, `w`-transfinite compositions, and arrow retracts. -/
theorem cellularClosure_le_of_isStable {I W : MorphismProperty C}
    [IsStableUnderCoproducts.{w} W] [W.IsStableUnderCobaseChange]
    [IsStableUnderTransfiniteComposition.{w} W] [W.IsStableUnderRetracts] (h : I ≤ W) :
    cellularClosure.{w} I ≤ W :=
  (cellularClosure_le_iff.{w}).mpr h

/-- Every left saturated morphism property `W` containing `I` contains `cellularClosure.{w} I`. -/
theorem cellularClosure_le_of_isLeftSaturated {I W : MorphismProperty C}
    [IsLeftSaturated W] (h : I ≤ W) :
    cellularClosure.{w} I ≤ W := by
  have := IsLeftSaturated.isStableUnderCoproducts.{w} W
  have := IsLeftSaturated.isStableUnderCobaseChange W
  have := IsLeftSaturated.isStableUnderTransfiniteComposition.{w} W
  have := IsLeftSaturated.isStableUnderRetracts W
  exact cellularClosure_le_of_isStable.{w} h

/-- For a left saturated morphism property `W`, `cellularClosure.{w} I ≤ W` holds if and only if
`I ≤ W`. -/
theorem cellularClosure_le_iff_of_isLeftSaturated {I W : MorphismProperty C}
    [IsLeftSaturated W] :
    cellularClosure.{w} I ≤ W ↔ I ≤ W :=
  ⟨(le_cellularClosure.{w} I).trans, cellularClosure_le_of_isLeftSaturated.{w}⟩

/-- The class `relativeCellComplexes.{w} I` respects arrow isomorphisms. -/
instance instRespectsIsoRelativeCellComplexes (I : MorphismProperty C) :
    (relativeCellComplexes.{w} I).RespectsIso :=
  RespectsIso.of_respects_arrow_iso _ fun f g e hf ↦ by
    rw [mem_relativeCellComplexes_iff] at hf ⊢
    obtain ⟨J, _, _, _, _, hf⟩ := hf
    exact ⟨J, inferInstance, inferInstance, inferInstance, inferInstance,
      (((coproducts.{w} I).pushouts.transfiniteCompositionsOfShape J).arrow_iso_iff e).mp hf⟩

/-- The class `relativeCellComplexes.{w} I` contains all identity morphisms. -/
instance instContainsIdentitiesRelativeCellComplexes (I : MorphismProperty C) :
    (relativeCellComplexes.{w} I).ContainsIdentities where
  id_mem X :=
    mem_relativeCellComplexes_of_transfiniteCompositionOfShape
      ((TransfiniteCompositionOfShape.id (coproducts.{w} I).pushouts X).ofOrderIso
        (orderIsoShrink.{w} (Fin 1)).symm)

/-- Every isomorphism in `C` is a relative `I`-cell complex for any `I`. -/
theorem isomorphisms_le_relativeCellComplexes (I : MorphismProperty C) :
    isomorphisms C ≤ relativeCellComplexes.{w} I :=
  isomorphisms_le_of_containsIdentities (relativeCellComplexes.{w} I)

/-- Every isomorphism in `C` belongs to `cellularClosure.{w} I` for any `I`. -/
theorem isomorphisms_le_cellularClosure (I : MorphismProperty C) :
    isomorphisms C ≤ cellularClosure.{w} I :=
  (isomorphisms_le_relativeCellComplexes.{w} I).trans
    (relativeCellComplexes_le_cellularClosure.{w} I)

/-- The cellular closure `cellularClosure.{w} I` is closed under retracts in `Arrow C`. -/
instance instIsStableUnderRetractsCellularClosure (I : MorphismProperty C) :
    (cellularClosure.{w} I).IsStableUnderRetracts where
  of_retract h₁ := fun ⟨Z, W, k, h₂, hk⟩ ↦ ⟨Z, W, k, h₁.trans h₂, hk⟩

/-- The cellular closure `cellularClosure.{w} I` respects arrow isomorphisms. -/
instance instRespectsIsoCellularClosure (I : MorphismProperty C) :
    (cellularClosure.{w} I).RespectsIso :=
  inferInstance

/-- The cellular closure `cellularClosure.{w} I` contains all identity morphisms. -/
instance instContainsIdentitiesCellularClosure (I : MorphismProperty C) :
    (cellularClosure.{w} I).ContainsIdentities where
  id_mem X :=
    relativeCellComplexes_le_cellularClosure.{w} I (𝟙 X) ((relativeCellComplexes.{w} I).id_mem X)

/-- `cellularClosure.{w} I` is fixed by taking arrow retracts. -/
@[simp, grind =]
lemma retracts_cellularClosure (I : MorphismProperty C) :
    (cellularClosure.{w} I).retracts = cellularClosure.{w} I :=
  le_antisymm (cellularClosure.{w} I).retracts_le (cellularClosure.{w} I).le_retracts

/-- The cellular closure of `⊥` is `isomorphisms C`. -/
@[simp, grind =]
lemma cellularClosure_bot :
    cellularClosure.{w} (⊥ : MorphismProperty C) = isomorphisms C :=
  le_antisymm (cellularClosure_le_of_isLeftSaturated.{w} bot_le)
    (isomorphisms_le_cellularClosure.{w} ⊥)

/-- The relative cell complexes generated by `⊥` are precisely `isomorphisms C`. -/
@[simp, grind =]
lemma relativeCellComplexes_bot :
    relativeCellComplexes.{w} (⊥ : MorphismProperty C) = isomorphisms C :=
  le_antisymm
    ((relativeCellComplexes_le_cellularClosure.{w} ⊥).trans (cellularClosure_bot.{w}).le)
    (isomorphisms_le_relativeCellComplexes.{w} ⊥)

/-- The cellular closure of `isomorphisms C` is `isomorphisms C`. -/
@[simp, grind =]
lemma cellularClosure_isomorphisms :
    cellularClosure.{w} (isomorphisms C) = isomorphisms C :=
  le_antisymm (cellularClosure_le_of_isLeftSaturated.{w} le_rfl)
    (isomorphisms_le_cellularClosure.{w} (isomorphisms C))

/-- The relative cell complexes generated by `isomorphisms C` are precisely `isomorphisms C`. -/
@[simp, grind =]
lemma relativeCellComplexes_isomorphisms :
    relativeCellComplexes.{w} (isomorphisms C) = isomorphisms C :=
  le_antisymm
    ((relativeCellComplexes_le_cellularClosure.{w} (isomorphisms C)).trans
      (cellularClosure_isomorphisms.{w}).le)
    (isomorphisms_le_relativeCellComplexes.{w} (isomorphisms C))

/-- The relative cell complexes generated by `⊤` are all morphisms `⊤`. -/
@[simp, grind =]
lemma relativeCellComplexes_top :
    relativeCellComplexes.{w} (⊤ : MorphismProperty C) = ⊤ :=
  eq_top_iff.mpr (le_relativeCellComplexes.{w} ⊤)

/-- The cellular closure of `⊤` is `⊤`. -/
@[simp, grind =]
lemma cellularClosure_top :
    cellularClosure.{w} (⊤ : MorphismProperty C) = ⊤ :=
  eq_top_iff.mpr (le_cellularClosure.{w} ⊤)

private lemma colimitsOfShape_discrete_isoClosure (I : MorphismProperty C) (J : Type w) :
    I.isoClosure.colimitsOfShape (Discrete J) = I.colimitsOfShape (Discrete J) := by
  refine le_antisymm ?_ (colimitsOfShape_monotone I.le_isoClosure (Discrete J))
  rintro _ _ _ ⟨X₁, X₂, c₁, c₂, h₁, h₂, f, hf⟩
  choose Y₁ Y₂ g hg e using fun j : J ↦ hf ⟨j⟩
  let iso (j : J) : Arrow.mk (g j) ≅ Arrow.mk (f.app ⟨j⟩) := (e j).some
  let e₁ : Discrete.functor Y₁ ≅ X₁ := Discrete.natIso fun ⟨j⟩ ↦ Arrow.leftFunc.mapIso (iso j)
  let e₂ : Discrete.functor Y₂ ≅ X₂ := Discrete.natIso fun ⟨j⟩ ↦ Arrow.rightFunc.mapIso (iso j)
  exact colimitsOfShape.mk' (Discrete.functor Y₁) (Discrete.functor Y₂)
    ((Cocone.precompose e₁.hom).obj c₁) ((Cocone.precompose e₂.hom).obj c₂)
    ((IsColimit.precomposeHomEquiv e₁ c₁).symm h₁)
    ((IsColimit.precomposeHomEquiv e₂ c₂).symm h₂)
    (Discrete.natTrans fun ⟨j⟩ ↦ g j) (fun ⟨j⟩ ↦ hg j) _ fun ⟨j⟩ ↦ by
      dsimp [e₁, e₂]
      rw [assoc, h₁.fac]
      simp

private lemma coproducts_isoClosure_eq (I : MorphismProperty C) :
    coproducts.{w} I.isoClosure = coproducts.{w} I := by
  simp only [coproducts, colimitsOfShape_discrete_isoClosure]

/-- Closing `I` under arrow isomorphisms leaves `relativeCellComplexes.{w} I` unchanged. -/
@[simp, grind =]
lemma relativeCellComplexes_isoClosure (I : MorphismProperty C) :
    relativeCellComplexes.{w} I.isoClosure = relativeCellComplexes.{w} I := by
  rw [relativeCellComplexes_def, coproducts_isoClosure_eq, ← relativeCellComplexes_def]

/-- Closing `I` under arrow isomorphisms leaves `cellularClosure.{w} I` unchanged. -/
@[simp, grind =]
lemma cellularClosure_isoClosure (I : MorphismProperty C) :
    cellularClosure.{w} I.isoClosure = cellularClosure.{w} I := by
  rw [cellularClosure_def, relativeCellComplexes_isoClosure, ← cellularClosure_def]

/-- Retract argument specialization to relative cell complexes: whenever every morphism factors as
a relative `I`-cell complex followed by a morphism in `I.rlp`, `I.rlp.llp` equals
`cellularClosure.{w} I`. -/
theorem llp_rlp_eq_cellularClosure_of_hasFactorization (I : MorphismProperty C)
    [HasFactorization (relativeCellComplexes.{w} I) I.rlp] :
    I.rlp.llp = cellularClosure.{w} I := by
  refine le_antisymm ?_ (cellularClosure_le_llp_rlp.{w} I)
  intro X Z f hf
  let d := factorizationData (relativeCellComplexes.{w} I) I.rlp f
  have hlift : HasLiftingProperty f d.p := hf d.p d.hp
  exact ⟨X, d.Z, d.i, RetractArrow.ofLeftLiftingProperty d.fac, d.hi⟩

/-- Retract argument specialization to relative cell complexes: existence of
`(relativeCellComplexes.{w} I, I.rlp)` factorizations makes `(cellularClosure.{w} I, I.rlp)` a
weak factorization system on `C`. -/
theorem isWeakFactorizationSystem_cellularClosure_of_hasFactorization (I : MorphismProperty C)
    [HasFactorization (relativeCellComplexes.{w} I) I.rlp] :
    IsWeakFactorizationSystem (cellularClosure.{w} I) I.rlp := by
  have hfac : HasFactorization (cellularClosure.{w} I) I.rlp := ⟨fun f ↦
    let d := factorizationData (relativeCellComplexes.{w} I) I.rlp f
    ⟨{ Z := d.Z, i := d.i, p := d.p, fac := d.fac
       hi := relativeCellComplexes_le_cellularClosure.{w} I _ d.hi, hp := d.hp }⟩⟩
  exact { rlp := rlp_cellularClosure.{w} I
          llp := llp_rlp_eq_cellularClosure_of_hasFactorization.{w} I }

end CellularClosure

/-! ### Quillen's Small Object Argument and Genuine Cell Factorizations -/

section SmallObjectArgument

variable {C : Type u} [Category.{v} C]

attribute [local instance] smallObjectκ_isRegular

/-- When `I` permits the small object argument in universe `w`, `(I.rlp.llp, I.rlp)` is a weak
factorization system on `C`. -/
scoped instance instIsWeakFactorizationSystemLlpRlpOfHasSmallObjectArgument
    (I : MorphismProperty C) [HasSmallObjectArgument.{w} I] :
    IsWeakFactorizationSystem I.rlp.llp I.rlp where
  rlp := I.rlp_llp_rlp
  llp := rfl

/-- Theorem form of `instIsWeakFactorizationSystemLlpRlpOfHasSmallObjectArgument`: if `I` permits
the small object argument in universe `w`, `(I.rlp.llp, I.rlp)` is a weak factorization system. -/
theorem isWeakFactorizationSystem_llp_rlp_of_hasSmallObjectArgument (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    IsWeakFactorizationSystem I.rlp.llp I.rlp :=
  inferInstance

/-- Quillen's small object argument identification: when `I` permits the small object argument in
universe `w`, the left lifting closure `I.rlp.llp` equals the cellular closure
`cellularClosure.{w} I`. -/
theorem llp_rlp_eq_cellularClosure (I : MorphismProperty C) [HasSmallObjectArgument.{w} I] :
    I.rlp.llp = cellularClosure.{w} I :=
  llp_rlp_of_hasSmallObjectArgument.{w} I

/-- Functorial factorization of every morphism in `C` as a genuine relative `I`-cell complex in
`relativeCellComplexes.{w} I` followed by a morphism in `I.rlp`, constructed by transfinite
iteration at `I.smallObjectκ`. -/
@[expose]
noncomputable def smallObjectCellFunctorialFactorization (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    FunctorialFactorizationData (relativeCellComplexes.{w} I) I.rlp where
  Z :=
    { obj f := SmallObject.obj I I.smallObjectκ f.hom
      map φ := SmallObject.objMap I I.smallObjectκ φ
      map_id f := SmallObject.objMap_id I I.smallObjectκ f
      map_comp φ ψ := SmallObject.objMap_comp I I.smallObjectκ φ ψ }
  i :=
    { app f := SmallObject.ιObj I I.smallObjectκ f.hom
      naturality _ _ φ := (SmallObject.ιObj_naturality I I.smallObjectκ φ).symm }
  p :=
    { app f := SmallObject.πObj I I.smallObjectκ f.hom
      naturality _ _ φ := SmallObject.πObj_naturality I I.smallObjectκ φ }
  fac := by
    ext f
    exact SmallObject.ιObj_πObj I I.smallObjectκ f.hom
  hi f :=
    transfiniteCompositionsOfShape_le_transfiniteCompositions
      (coproducts.{w} I).pushouts I.smallObjectκ.ord.ToType _
      (SmallObject.transfiniteCompositionsOfShape_ιObj I I.smallObjectκ f.hom)
  hp f := SmallObject.rlp_πObj I I.smallObjectκ f.hom

/-- Definitional unfolding of `smallObjectCellFunctorialFactorization`. -/
lemma smallObjectCellFunctorialFactorization_def (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    smallObjectCellFunctorialFactorization.{w} I =
      { Z :=
          { obj := fun f ↦ SmallObject.obj I I.smallObjectκ f.hom
            map := fun φ ↦ SmallObject.objMap I I.smallObjectκ φ
            map_id := fun f ↦ SmallObject.objMap_id I I.smallObjectκ f
            map_comp := fun φ ψ ↦ SmallObject.objMap_comp I I.smallObjectκ φ ψ }
        i :=
          { app := fun f ↦ SmallObject.ιObj I I.smallObjectκ f.hom
            naturality := fun _ _ φ ↦ (SmallObject.ιObj_naturality I I.smallObjectκ φ).symm }
        p :=
          { app := fun f ↦ SmallObject.πObj I I.smallObjectκ f.hom
            naturality := fun _ _ φ ↦ SmallObject.πObj_naturality I I.smallObjectκ φ }
        fac := by ext f; exact SmallObject.ιObj_πObj I I.smallObjectκ f.hom
        hi := fun f ↦
          transfiniteCompositionsOfShape_le_transfiniteCompositions
            (coproducts.{w} I).pushouts I.smallObjectκ.ord.ToType _
            (SmallObject.transfiniteCompositionsOfShape_ιObj I I.smallObjectκ f.hom)
        hp := fun f ↦ SmallObject.rlp_πObj I I.smallObjectκ f.hom } := rfl

/-- Intermediate object of `smallObjectCellFunctorialFactorization` on `f`. -/
@[simp, grind =]
lemma smallObjectCellFunctorialFactorization_Z_obj (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] (f : Arrow C) :
    (smallObjectCellFunctorialFactorization.{w} I).Z.obj f =
      SmallObject.obj I I.smallObjectκ f.hom := rfl

/-- Functorial action of `(smallObjectCellFunctorialFactorization.{w} I).Z` on arrow morphisms. -/
@[simp, grind =]
lemma smallObjectCellFunctorialFactorization_Z_map (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] {f g : Arrow C} (φ : f ⟶ g) :
    (smallObjectCellFunctorialFactorization.{w} I).Z.map φ =
      SmallObject.objMap I I.smallObjectκ φ := rfl

/-- Left factor of `smallObjectCellFunctorialFactorization` on `f`. -/
@[simp, grind =]
lemma smallObjectCellFunctorialFactorization_i_app (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] (f : Arrow C) :
    (smallObjectCellFunctorialFactorization.{w} I).i.app f =
      SmallObject.ιObj I I.smallObjectκ f.hom := rfl

/-- Right factor of `smallObjectCellFunctorialFactorization` on `f`. -/
@[simp, grind =]
lemma smallObjectCellFunctorialFactorization_p_app (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] (f : Arrow C) :
    (smallObjectCellFunctorialFactorization.{w} I).p.app f =
      SmallObject.πObj I I.smallObjectκ f.hom := rfl

/-- When `I` permits the small object argument in universe `w`,
`(relativeCellComplexes.{w} I, I.rlp)` admits a functorial factorization. -/
instance instHasFunctorialFactorizationRelativeCellComplexes (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    HasFunctorialFactorization (relativeCellComplexes.{w} I) I.rlp :=
  ⟨⟨smallObjectCellFunctorialFactorization.{w} I⟩⟩

/-- When `I` permits the small object argument in universe `w`, every morphism factors as a
relative `I`-cell complex followed by a morphism in `I.rlp`. -/
instance instHasFactorizationRelativeCellComplexes (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    HasFactorization (relativeCellComplexes.{w} I) I.rlp :=
  inferInstance

/-- When `I` permits the small object argument in universe `w`, `(cellularClosure.{w} I, I.rlp)`
admits a functorial factorization. -/
instance instHasFunctorialFactorizationCellularClosure (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    HasFunctorialFactorization (cellularClosure.{w} I) I.rlp :=
  ⟨⟨(smallObjectCellFunctorialFactorization.{w} I).ofLE
    (relativeCellComplexes_le_cellularClosure.{w} I) le_rfl⟩⟩

/-- When `I` permits the small object argument in universe `w`, every morphism factors as a
morphism in `cellularClosure.{w} I` followed by a morphism in `I.rlp`. -/
instance instHasFactorizationCellularClosure (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    HasFactorization (cellularClosure.{w} I) I.rlp :=
  inferInstance

/-- When `I` permits the small object argument in universe `w`, `(cellularClosure.{w} I, I.rlp)` is
a weak factorization system on `C`. -/
instance instIsWeakFactorizationSystemCellularClosure (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    IsWeakFactorizationSystem (cellularClosure.{w} I) I.rlp where
  rlp := rlp_cellularClosure.{w} I
  llp := llp_rlp_eq_cellularClosure.{w} I

/-- When `I` permits the small object argument in universe `w`, `cellularClosure.{w} I` is left
saturated. -/
instance instIsLeftSaturatedCellularClosure (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    IsLeftSaturated (cellularClosure.{w} I) where
  llp_rlp_eq := by rw [rlp_cellularClosure, llp_rlp_eq_cellularClosure]

/-- Idempotence of `cellularClosure.{w}` when `I` permits the small object argument in universe
`w`. -/
@[simp, grind =]
theorem cellularClosure_cellularClosure_of_hasSmallObjectArgument (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] :
    cellularClosure.{w} (cellularClosure.{w} I) = cellularClosure.{w} I :=
  le_antisymm (cellularClosure_le_of_isLeftSaturated.{w} le_rfl)
    (le_cellularClosure.{w} (cellularClosure.{w} I))

/-- When `I` permits the small object argument in universe `w`, every morphism `f : X ⟶ Y` in `C`
factors as `i ≫ p = f` where `i` is a genuine relative `I`-cell complex in
`relativeCellComplexes.{w} I` and `p` belongs to `I.rlp`. -/
theorem exists_factorization_relativeCellComplexes (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (i : X ⟶ Z) (p : Z ⟶ Y),
      i ≫ p = f ∧ relativeCellComplexes.{w} I i ∧ I.rlp p := by
  let d := (smallObjectCellFunctorialFactorization.{w} I).factorizationData f
  exact ⟨d.Z, d.i, d.p, d.fac, d.hi, d.hp⟩

/-- Retract characterization under the small object argument: a morphism `f` belongs to
`I.rlp.llp` if and only if `f` is an arrow retract of a relative `I`-cell complex in
`relativeCellComplexes.{w} I`. -/
theorem mem_llp_rlp_iff_exists_retract_relativeCellComplexes (I : MorphismProperty C)
    [HasSmallObjectArgument.{w} I] {X Y : C} {f : X ⟶ Y} :
    I.rlp.llp f ↔
      ∃ (X' Y' : C) (g : X' ⟶ Y'),
        Nonempty (RetractArrow f g) ∧ relativeCellComplexes.{w} I g := by
  rw [llp_rlp_eq_cellularClosure.{w} I, mem_cellularClosure_iff]

/-! ### Presentability and Finite-Domain Criteria for the Small Object Argument -/

/-- If `I` is `w`-small on a locally `w`-small category `C` admitting pushouts, `w`-coproducts,
and transfinite iterations of shape `κ.ord.ToType` for a regular cardinal `κ : Cardinal.{w}` whose
initial ordinal has a bottom element, and every morphism in `I` has `κ`-presentable domain, then
`I` permits the small object argument in universe `w`. -/
theorem hasSmallObjectArgument_of_isCardinalPresentable (I : MorphismProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [IsSmall.{w} I] [LocallySmall.{w} C] [HasPushouts C] [HasCoproducts.{w} C]
    [HasIterationOfShape κ.ord.ToType C]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsCardinalPresentable A κ) :
    HasSmallObjectArgument.{w} I where
  exists_cardinal :=
    ⟨κ, inferInstance, inferInstance,
      { preservesColimit {A B _ _} i hi _ _ := by
          have := hI i hi
          have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
          infer_instance }⟩

/-- If `I` is `w`-small on a locally `w`-small category `C` admitting pushouts, `w`-coproducts,
and transfinite iterations of shape `Cardinal.aleph0.{w}.ord.ToType`, and every morphism in `I`
has finitely presentable (`ℵ₀`-presentable) domain, then `I` permits the small object argument in
universe `w`. -/
theorem hasSmallObjectArgument_of_isFinitelyPresentable (I : MorphismProperty C)
    [IsSmall.{w} I] [LocallySmall.{w} C] [HasPushouts C] [HasCoproducts.{w} C]
    [HasIterationOfShape Cardinal.aleph0.{w}.ord.ToType C]
    (hI : ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → IsFinitelyPresentable.{w} A) :
    HasSmallObjectArgument.{w} I := by
  have : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : OrderBot Cardinal.aleph0.{w}.ord.ToType := Cardinal.orderBotAleph0OrdToType
  exact hasSmallObjectArgument_of_isCardinalPresentable.{w} I Cardinal.aleph0.{w} hI

end SmallObjectArgument

/-- Every singleton morphism property `single g` is `w`-small in any universe `w`. -/
scoped instance instIsSmallSingle {C : Type u} [Category.{v} C] {A B : C} (g : A ⟶ B) :
    IsSmall.{w} (single g) := by
  have : Small.{w} Unit :=
    ⟨⟨PUnit.{w + 1}, ⟨{ toFun := fun _ ↦ .unit, invFun := fun _ ↦ ()
                        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }⟩⟩⟩
  exact inferInstanceAs (IsSmall.{w} (ofHoms fun (_ : Unit) ↦ g))

/-! ### Concrete Criteria and `[Nontrivial]` Witnesses on `Type u` -/

section TypeWitnesses

/-- In `Type u`, any `u`-small morphism property `I` whose morphisms all have finite domains
permits the small object argument in universe `u`. -/
theorem hasSmallObjectArgument_of_finite_type (I : MorphismProperty (Type u))
    [IsSmall.{u} I] (hI : ∀ ⦃A B : Type u⦄ (i : A ⟶ B), I i → Finite A) :
    HasSmallObjectArgument.{u} I := by
  refine hasSmallObjectArgument_of_isFinitelyPresentable.{u} I fun A B i hi ↦ ?_
  have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : Finite A := hI i hi
  exact (hasCardinalLT_of_finite A Cardinal.aleph0.{u} le_rfl).isCardinalPresentable

/-- In `Type u`, the singleton morphism property `single g` generated by any morphism `g : A ⟶ B`
with finite domain `A` permits the small object argument in universe `u`. -/
theorem hasSmallObjectArgument_single_of_finite_type {A B : Type u} [Finite A] (g : A ⟶ B) :
    HasSmallObjectArgument.{u} (single g) :=
  hasSmallObjectArgument_of_finite_type (single g) fun _ _ _ ⟨⟨⟩⟩ ↦ ‹Finite A›


private theorem finite_ulift_bool_cell : Finite (ULift.{u} Bool) :=
  Finite.of_equiv Bool Equiv.ulift.symm

private def cellGenInj : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
  TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)

private def cellTestNonMono : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool :=
  TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)

private lemma mono_cellGenInj : Mono cellGenInj.{u} :=
  (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
    have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
    cases x₁ <;> cases x₂ <;> first | rfl | exact absurd (congrArg Fin.val hval) (by decide)

private lemma not_epi_cellGenInj : ¬ Epi cellGenInj.{u} := fun h ↦ by
  obtain ⟨⟨x⟩, hx⟩ := (epi_iff_surjective _).mp h (ULift.up 2)
  have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
  cases x <;> exact absurd (congrArg Fin.val hval) (by decide)

private lemma not_isIso_cellGenInj : ¬ IsIso cellGenInj.{u} := fun _ ↦
  not_epi_cellGenInj inferInstance

private lemma not_mono_cellTestNonMono : ¬ Mono cellTestNonMono.{u} := fun h ↦ by
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 := (mono_iff_injective _).mp h rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

private lemma cellularClosure_single_cellGenInj_le_monomorphisms :
    cellularClosure.{u} (single cellGenInj.{u}) ≤ monomorphisms (Type u) :=
  cellularClosure_le_of_isLeftSaturated.{u} ((single_le_iff _ _).mpr mono_cellGenInj)

/-- Non-vacuity witness on `[Nontrivial]` carriers in `Type u`: there exists an injective
non-isomorphism `g : A ⟶ B` between `[Nontrivial]` types such that `single g` permits the small
object argument, `g` belongs to `relativeCellComplexes.{u} (single g)` and
`cellularClosure.{u} (single g)`, and `(cellularClosure.{u} (single g), (single g).rlp)` is a
functorial weak factorization system. -/
theorem exists_nontrivial_mem_relativeCellComplexes :
    ∃ (A B : Type u) (_ : Nontrivial A) (_ : Nontrivial B) (g : A ⟶ B),
      ¬ IsIso g ∧ HasSmallObjectArgument.{u} (single g) ∧
        relativeCellComplexes.{u} (single g) g ∧
        cellularClosure.{u} (single g) g ∧
        HasFunctorialFactorization (cellularClosure.{u} (single g)) (single g).rlp ∧
        IsWeakFactorizationSystem (cellularClosure.{u} (single g)) (single g).rlp := by
  have : Finite (ULift.{u} Bool) := finite_ulift_bool_cell
  have : HasSmallObjectArgument.{u} (single cellGenInj.{u}) :=
    hasSmallObjectArgument_single_of_finite_type cellGenInj.{u}
  exact ⟨ULift.{u} Bool, ULift.{u} (Fin 3),
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩,
    cellGenInj.{u}, not_isIso_cellGenInj, this,
    le_relativeCellComplexes.{u} (single cellGenInj.{u}) _ (prop_single cellGenInj.{u}),
    le_cellularClosure.{u} (single cellGenInj.{u}) _ (prop_single cellGenInj.{u}),
    inferInstance, inferInstance⟩

/-- Non-tautology witness on `[Nontrivial]` carriers in `Type u`: there exist morphisms between
`[Nontrivial]` types `A` and `B` where `single g` permits the small object argument, yet `h` lies
outside both `relativeCellComplexes.{u} (single g)` and `cellularClosure.{u} (single g)` (so
neither hull equals `⊤`). -/
theorem exists_nontrivial_not_mem_cellularClosure :
    ∃ (A B : Type u) (_ : Nontrivial A) (_ : Nontrivial B) (g : A ⟶ B) (h : B ⟶ A),
      HasSmallObjectArgument.{u} (single g) ∧
        ¬ relativeCellComplexes.{u} (single g) h ∧
        ¬ cellularClosure.{u} (single g) h ∧
        relativeCellComplexes.{u} (single g) ≠ ⊤ ∧
        cellularClosure.{u} (single g) ≠ ⊤ := by
  have : Finite (ULift.{u} Bool) := finite_ulift_bool_cell
  have hsoa : HasSmallObjectArgument.{u} (single cellGenInj.{u}) :=
    hasSmallObjectArgument_single_of_finite_type cellGenInj.{u}
  have hnot_cell : ¬ cellularClosure.{u} (single cellGenInj.{u}) cellTestNonMono.{u} :=
    fun hm ↦ not_mono_cellTestNonMono (cellularClosure_single_cellGenInj_le_monomorphisms _ hm)
  have hnot_rel : ¬ relativeCellComplexes.{u} (single cellGenInj.{u}) cellTestNonMono.{u} :=
    fun hm ↦ hnot_cell (relativeCellComplexes_le_cellularClosure.{u} _ _ hm)
  refine ⟨ULift.{u} Bool, ULift.{u} (Fin 3),
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩,
    ⟨⟨ULift.up 0, ULift.up 1, fun h ↦ absurd (congrArg Fin.val (ULift.up.inj h)) (by decide)⟩⟩,
    cellGenInj.{u}, cellTestNonMono.{u},
    hsoa, hnot_rel, hnot_cell, ?_, ?_⟩
  · exact fun htop ↦ hnot_rel (of_eq_top htop cellTestNonMono.{u})
  · exact fun htop ↦ hnot_cell (of_eq_top htop cellTestNonMono.{u})

/-- Positive witness for `HasSmallObjectArgument.{u}` on `Type u` strictly between `isomorphisms`
and `⊤` on `[Nontrivial]` carriers. -/
theorem exists_nontrivial_hasSmallObjectArgument :
    ∃ I : MorphismProperty (Type u),
      HasSmallObjectArgument.{u} I ∧
        cellularClosure.{u} I ≠ isomorphisms (Type u) ∧
        cellularClosure.{u} I ≠ ⊤ := by
  have : Finite (ULift.{u} Bool) := finite_ulift_bool_cell
  refine ⟨single cellGenInj.{u}, hasSmallObjectArgument_single_of_finite_type cellGenInj.{u},
    fun heq ↦ not_isIso_cellGenInj ?_, fun htop ↦ not_mono_cellTestNonMono ?_⟩
  · have hiso : isomorphisms (Type u) cellGenInj.{u} :=
      heq ▸ le_cellularClosure.{u} (single cellGenInj.{u}) _ (prop_single cellGenInj.{u})
    exact hiso
  · exact cellularClosure_single_cellGenInj_le_monomorphisms _ (of_eq_top htop cellTestNonMono.{u})

/-- On `Type u`, the top morphism property `⊤` is not `u`-small (since its arrow domains surject
onto `Type u`, contradicting Cantor's theorem `not_small_type`). -/
theorem not_isSmall_top_type :
    ¬ IsSmall.{u} (⊤ : MorphismProperty (Type u)) := fun h ↦ by
  have hsurj : Function.Surjective (fun a : (⊤ : MorphismProperty (Type u)).toSet ↦ a.val.left) :=
    fun X ↦ ⟨⟨Arrow.mk (𝟙 X), trivial⟩, rfl⟩
  have : Small.{u} (Type u) := small_of_surjective hsurj
  exact not_small_type.{u, u} this

/-- Negative witness for `HasSmallObjectArgument.{u}`: the top morphism property `⊤` on `Type u`
does not permit the small object argument in universe `u`. -/
theorem not_hasSmallObjectArgument_top_type :
    ¬ HasSmallObjectArgument.{u} (⊤ : MorphismProperty (Type u)) := fun h ↦ by
  obtain ⟨κ, _, _, hκ⟩ := h.exists_cardinal
  have : IsSmall.{u} (⊤ : MorphismProperty (Type u)) := hκ.isSmall
  exact not_isSmall_top_type this

end TypeWitnesses

end PaperLib.CategoryTheory.MorphismProperty
