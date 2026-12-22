module

public import PaperLib.AlgebraicTopology.ModelCategory.Basic.Constructions
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Transport

/-!
# Left and Right Proper Model Categories: Definitions, Criteria, and Permanence

This module defines left proper, right proper, and proper closed model categories
(`HomotopicalAlgebra.IsLeftProper`, `HomotopicalAlgebra.IsRightProper`, and
`HomotopicalAlgebra.IsProper`) and establishes their fundamental criteria and permanence
properties:

- **Properness and cobase/base change APIs**: preservation of weak equivalences under cobase change
  along cofibrations (`IsLeftProper`) and base change along fibrations (`IsRightProper`), canonical
  `pushout`/`pullback` characterizations, and instances on `pushout.inl`, `pushout.inr`,
  `pullback.fst`, and `pullback.snd`.
- **Criteria and permanence**: trivial-fibration and trivial-cofibration criteria, opposite duality
  `Cᵒᵖ`, slice (`Over S`) and coslice (`Under S`) permanence, invariance under categorical
  equivalences and `ModelCategory.transport`, and product equivalences on `C × D`.

## Main declarations

- `HomotopicalAlgebra.IsLeftProper`, `HomotopicalAlgebra.IsRightProper`,
  `HomotopicalAlgebra.IsProper`, `HomotopicalAlgebra.isLeftProper_iff_pushout`,
  `HomotopicalAlgebra.isRightProper_iff_pullback`.
- `HomotopicalAlgebra.isLeftProper_iff_cobaseChange_trivialFibration`,
  `HomotopicalAlgebra.isRightProper_iff_baseChange_trivialCofibration`,
  `HomotopicalAlgebra.isLeftProper_op_iff`, `HomotopicalAlgebra.isRightProper_op_iff`,
  `HomotopicalAlgebra.isProper_op_iff`, `HomotopicalAlgebra.instIsLeftProperOver`,
  `HomotopicalAlgebra.instIsRightProperOver`, `HomotopicalAlgebra.instIsLeftProperUnder`,
  `HomotopicalAlgebra.instIsRightProperUnder`,
  `HomotopicalAlgebra.ModelCategory.isLeftProper_transport_iff`,
  `HomotopicalAlgebra.ModelCategory.isRightProper_transport_iff`,
  `HomotopicalAlgebra.ModelCategory.isProper_transport_iff`,
  `HomotopicalAlgebra.isLeftProper_prod_iff`, `HomotopicalAlgebra.isRightProper_prod_iff`,
  `HomotopicalAlgebra.isProper_prod_iff`.

## References

* Reid Barton, *A short proof of the Frobenius property for generic fibrations*,
  arXiv:2402.04227 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Category Limits MorphismProperty

namespace HomotopicalAlgebra

/-! ### Part 1: Left Proper, Right Proper, and Proper Model Categories -/

section PropernessDefs

/-- A model category `C` is *left proper* if weak equivalences are preserved under cobase change
along cofibrations (`IsPushout i w w' i'`). -/
class IsLeftProper (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  /-- Weak equivalences are stable under cobase change along cofibrations. -/
  weakEquivalence_of_isPushout :
    ∀ ⦃A B X Y : C⦄ {i : A ⟶ B} {w : A ⟶ X} {w' : B ⟶ Y} {i' : X ⟶ Y},
      Cofibration i → WeakEquivalence w → IsPushout i w w' i' → WeakEquivalence w'

/-- A model category `C` is *right proper* if weak equivalences are preserved under base change
along fibrations (`IsPullback w' p' p w`). -/
class IsRightProper (C : Type u) [Category.{v} C] [ModelCategory C] : Prop where
  /-- Weak equivalences are stable under base change along fibrations. -/
  weakEquivalence_of_isPullback :
    ∀ ⦃P X Y Z : C⦄ {w' : P ⟶ Y} {p' : P ⟶ X} {p : Y ⟶ Z} {w : X ⟶ Z},
      Fibration p → WeakEquivalence w → IsPullback w' p' p w → WeakEquivalence w'

/-- A model category `C` is *proper* if it is both left proper and right proper. -/
class IsProper (C : Type u) [Category.{v} C] [ModelCategory C] : Prop extends
  IsLeftProper C, IsRightProper C

variable (C : Type u) [Category.{v} C] [ModelCategory C]

/-- Unfolding equivalence for `IsLeftProper C`. -/
@[grind =]
theorem isLeftProper_iff :
    IsLeftProper C ↔
      ∀ ⦃A B X Y : C⦄ {i : A ⟶ B} {w : A ⟶ X} {w' : B ⟶ Y} {i' : X ⟶ Y},
        Cofibration i → WeakEquivalence w → IsPushout i w w' i' → WeakEquivalence w' :=
  ⟨fun h ↦ h.weakEquivalence_of_isPushout, fun h ↦ ⟨h⟩⟩

/-- Propositional equality characterizing `IsLeftProper C`. -/
theorem isLeftProper_def :
    IsLeftProper C =
      (∀ ⦃A B X Y : C⦄ {i : A ⟶ B} {w : A ⟶ X} {w' : B ⟶ Y} {i' : X ⟶ Y},
        Cofibration i → WeakEquivalence w → IsPushout i w w' i' → WeakEquivalence w') :=
  propext (isLeftProper_iff C)

/-- Unfolding equivalence for `IsRightProper C`. -/
@[grind =]
theorem isRightProper_iff :
    IsRightProper C ↔
      ∀ ⦃P X Y Z : C⦄ {w' : P ⟶ Y} {p' : P ⟶ X} {p : Y ⟶ Z} {w : X ⟶ Z},
        Fibration p → WeakEquivalence w → IsPullback w' p' p w → WeakEquivalence w' :=
  ⟨fun h ↦ h.weakEquivalence_of_isPullback, fun h ↦ ⟨h⟩⟩

/-- Propositional equality characterizing `IsRightProper C`. -/
theorem isRightProper_def :
    IsRightProper C =
      (∀ ⦃P X Y Z : C⦄ {w' : P ⟶ Y} {p' : P ⟶ X} {p : Y ⟶ Z} {w : X ⟶ Z},
        Fibration p → WeakEquivalence w → IsPullback w' p' p w → WeakEquivalence w') :=
  propext (isRightProper_iff C)

/-- Unfolding equivalence for `IsProper C`. -/
@[simp, grind =]
theorem isProper_iff : IsProper C ↔ IsLeftProper C ∧ IsRightProper C :=
  ⟨fun h ↦ ⟨h.toIsLeftProper, h.toIsRightProper⟩, fun ⟨hl, hr⟩ ↦ @IsProper.mk C _ _ hl hr⟩

/-- Propositional equality characterizing `IsProper C`. -/
theorem isProper_def : IsProper C = (IsLeftProper C ∧ IsRightProper C) := propext (isProper_iff C)

variable {C}

/-- Cobase change of a weak equivalence along a cofibration in a left proper model category. -/
theorem weakEquivalence_of_isPushout [IsLeftProper C]
    {A B X Y : C} {i : A ⟶ B} {w : A ⟶ X} {w' : B ⟶ Y} {i' : X ⟶ Y}
    [hi : Cofibration i] [hw : WeakEquivalence w] (sq : IsPushout i w w' i') :
    WeakEquivalence w' :=
  IsLeftProper.weakEquivalence_of_isPushout hi hw sq

/-- Flipped `IsPushout` form of left properness (`IsPushout w i i' w'`). -/
theorem weakEquivalence_of_isPushout_flip [IsLeftProper C]
    {A B X Y : C} {w : A ⟶ X} {i : A ⟶ B} {i' : X ⟶ Y} {w' : B ⟶ Y}
    [Cofibration i] [WeakEquivalence w] (sq : IsPushout w i i' w') :
    WeakEquivalence w' :=
  weakEquivalence_of_isPushout sq.flip

/-- Base change of a weak equivalence along a fibration in a right proper model category. -/
theorem weakEquivalence_of_isPullback [IsRightProper C]
    {P X Y Z : C} {w' : P ⟶ Y} {p' : P ⟶ X} {p : Y ⟶ Z} {w : X ⟶ Z}
    [hp : Fibration p] [hw : WeakEquivalence w] (sq : IsPullback w' p' p w) :
    WeakEquivalence w' :=
  IsRightProper.weakEquivalence_of_isPullback hp hw sq

/-- Flipped `IsPullback` form of right properness (`IsPullback p' w' w p`). -/
theorem weakEquivalence_of_isPullback_flip [IsRightProper C]
    {P X Y Z : C} {p' : P ⟶ X} {w' : P ⟶ Y} {w : X ⟶ Z} {p : Y ⟶ Z}
    [Fibration p] [WeakEquivalence w] (sq : IsPullback p' w' w p) :
    WeakEquivalence w' :=
  weakEquivalence_of_isPullback sq.flip

/-- `pushout.inl i w` is a weak equivalence when `[IsLeftProper C]`, `[Cofibration i]`, and
`[WeakEquivalence w]`. -/
instance instWeakEquivalencePushoutInl [IsLeftProper C] {A B X : C} (i : A ⟶ B) (w : A ⟶ X)
    [HasPushout i w] [Cofibration i] [WeakEquivalence w] : WeakEquivalence (pushout.inl i w) :=
  weakEquivalence_of_isPushout (IsPushout.of_hasPushout i w)

/-- `pushout.inr w i` is a weak equivalence when `[IsLeftProper C]`, `[Cofibration i]`, and
`[WeakEquivalence w]`. -/
instance instWeakEquivalencePushoutInr [IsLeftProper C] {A B X : C} (w : A ⟶ X) (i : A ⟶ B)
    [HasPushout w i] [Cofibration i] [WeakEquivalence w] : WeakEquivalence (pushout.inr w i) :=
  weakEquivalence_of_isPushout_flip (IsPushout.of_hasPushout w i)

/-- `pullback.fst p w` is a weak equivalence when `[IsRightProper C]`, `[Fibration p]`, and
`[WeakEquivalence w]`. -/
instance instWeakEquivalencePullbackFst [IsRightProper C] {X Y Z : C} (p : Y ⟶ Z) (w : X ⟶ Z)
    [HasPullback p w] [Fibration p] [WeakEquivalence w] : WeakEquivalence (pullback.fst p w) :=
  weakEquivalence_of_isPullback (IsPullback.of_hasPullback p w)

/-- `pullback.snd w p` is a weak equivalence when `[IsRightProper C]`, `[Fibration p]`, and
`[WeakEquivalence w]`. -/
instance instWeakEquivalencePullbackSnd [IsRightProper C] {X Y Z : C} (w : X ⟶ Z) (p : Y ⟶ Z)
    [HasPullback w p] [Fibration p] [WeakEquivalence w] : WeakEquivalence (pullback.snd w p) :=
  weakEquivalence_of_isPullback_flip (IsPullback.of_hasPullback w p)

variable (C)

/-- Characterization of `IsLeftProper C` via canonical `pushout.inl i w` morphisms. -/
theorem isLeftProper_iff_pushout :
    IsLeftProper C ↔
      ∀ ⦃A B X : C⦄ (i : A ⟶ B) (w : A ⟶ X) [Cofibration i] [WeakEquivalence w],
        WeakEquivalence (pushout.inl i w) := by
  refine ⟨fun _ _ _ _ i w _ _ ↦ inferInstance, fun h ↦ ⟨fun _ _ _ _ i w w' i' hi hw sq ↦ ?_⟩⟩
  have : WeakEquivalence (pushout.inl i w) := @h _ _ _ i w hi hw
  rw [← sq.inl_isoPushout_inv]; infer_instance

/-- Characterization of `IsRightProper C` via canonical `pullback.fst p w` morphisms. -/
theorem isRightProper_iff_pullback :
    IsRightProper C ↔
      ∀ ⦃X Y Z : C⦄ (p : Y ⟶ Z) (w : X ⟶ Z) [Fibration p] [WeakEquivalence w],
        WeakEquivalence (pullback.fst p w) := by
  refine ⟨fun _ _ _ _ p w _ _ ↦ inferInstance, fun h ↦ ⟨fun _ _ _ _ w' p' p w hp hw sq ↦ ?_⟩⟩
  have : WeakEquivalence (pullback.fst p w) := @h _ _ _ p w hp hw
  rw [← sq.isoPullback_hom_fst]; infer_instance

end PropernessDefs

/-! ### Part 2: Criteria and Permanence Properties for Properness -/

section CriteriaAndPermanence

section CriteriaAndDuality

variable {C : Type u} [Category.{v} C] [ModelCategory C]

variable (C) in
/-- Trivial-fibration criterion for left properness: `C` is left proper iff cobase changes of
trivial fibrations along cofibrations are weak equivalences. -/
theorem isLeftProper_iff_cobaseChange_trivialFibration :
    IsLeftProper C ↔
      ∀ ⦃A B X Y : C⦄ {i : A ⟶ B} {p : A ⟶ X} {w' : B ⟶ Y} {i' : X ⟶ Y},
        Cofibration i → Fibration p → WeakEquivalence p → IsPushout i p w' i' →
          WeakEquivalence w' := by
  refine ⟨fun h _ _ _ _ _ _ _ _ hi _ hw sq ↦
      @weakEquivalence_of_isPushout _ _ _ h _ _ _ _ _ _ _ _ hi hw sq,
    fun h ↦ ⟨fun A B X Y i w w' i' hi hw sq ↦ ?_⟩⟩
  have : Cofibration i := hi; have : WeakEquivalence w := hw
  let d := factorizationData (trivialCofibrations C) (fibrations C) w
  have : WeakEquivalence d.p := weakEquivalence_of_precomp_of_fac d.fac
  let j' : B ⟶ pushout i d.i := pushout.inl i d.i
  let k : d.Z ⟶ pushout i d.i := pushout.inr i d.i
  let q' : pushout i d.i ⟶ Y :=
    pushout.desc w' (d.p ≫ i') (sq.w.trans (by rw [← assoc, d.fac]))
  have hj'q' : j' ≫ q' = w' := pushout.inl_desc _ _ _
  have hkq' : k ≫ q' = d.p ≫ i' := pushout.inr_desc _ _ _
  have sq_tot : IsPushout i (d.i ≫ d.p) (j' ≫ q') i' := by rwa [d.fac, hj'q']
  have sq_bot : IsPushout k d.p q' i' :=
    IsPushout.of_top sq_tot hkq' (IsPushout.of_hasPushout i d.i)
  have : WeakEquivalence q' := h inferInstance inferInstance inferInstance sq_bot
  rw [← hj'q']; infer_instance

variable (C) in
/-- `Cᵒᵖ` is left proper if and only if `C` is right proper. -/
@[simp (high), grind =]
theorem isLeftProper_op_iff : IsLeftProper Cᵒᵖ ↔ IsRightProper C := by
  refine ⟨fun h ↦ ⟨fun P X Y Z w' p' p w hp hw sq ↦ ?_⟩,
    fun h ↦ ⟨fun A B X Y i w w' i' hi hw sq ↦ ?_⟩⟩
  · have : Cofibration p.op := (cofibration_op_iff p).mpr hp
    have : WeakEquivalence w.op := (weakEquivalences_op_iff w).mpr hw
    exact (weakEquivalences_op_iff w').mp (weakEquivalence_of_isPushout sq.op.flip)
  · have : Fibration i.unop := (fibration_unop_iff i).mpr hi
    have : WeakEquivalence w.unop := (weakEquivalences_unop_iff w).mpr hw
    exact (weakEquivalences_unop_iff w').mp (weakEquivalence_of_isPullback sq.unop.flip)

/-- Right properness of `C` induces left properness of `Cᵒᵖ`. -/
instance instIsLeftProperOp [IsRightProper C] : IsLeftProper Cᵒᵖ :=
  (isLeftProper_op_iff C).mpr inferInstance

variable (C) in
/-- `Cᵒᵖ` is right proper if and only if `C` is left proper. -/
@[simp (high), grind =]
theorem isRightProper_op_iff : IsRightProper Cᵒᵖ ↔ IsLeftProper C := by
  refine ⟨fun h ↦ ⟨fun A B X Y i w w' i' hi hw sq ↦ ?_⟩,
    fun h ↦ ⟨fun P X Y Z w' p' p w hp hw sq ↦ ?_⟩⟩
  · have : Fibration i.op := (fibration_op_iff i).mpr hi
    have : WeakEquivalence w.op := (weakEquivalences_op_iff w).mpr hw
    exact (weakEquivalences_op_iff w').mp (weakEquivalence_of_isPullback sq.op.flip)
  · have : Cofibration p.unop := (cofibration_unop_iff p).mpr hp
    have : WeakEquivalence w.unop := (weakEquivalences_unop_iff w).mpr hw
    exact (weakEquivalences_unop_iff w').mp (weakEquivalence_of_isPushout sq.unop.flip)

/-- Left properness of `C` induces right properness of `Cᵒᵖ`. -/
instance instIsRightProperOp [IsLeftProper C] : IsRightProper Cᵒᵖ :=
  (isRightProper_op_iff C).mpr inferInstance

variable (C) in
/-- `Cᵒᵖ` is proper if and only if `C` is proper. -/
@[simp (high), grind =]
theorem isProper_op_iff : IsProper Cᵒᵖ ↔ IsProper C := by
  rw [isProper_iff, isProper_iff, isLeftProper_op_iff, isRightProper_op_iff, and_comm]

/-- Properness of `C` induces properness of `Cᵒᵖ`. -/
instance instIsProperOp [IsProper C] : IsProper Cᵒᵖ := (isProper_op_iff C).mpr inferInstance

variable (C) in
/-- Trivial-cofibration criterion for right properness: `C` is right proper iff base changes of
trivial cofibrations along fibrations are weak equivalences. -/
theorem isRightProper_iff_baseChange_trivialCofibration :
    IsRightProper C ↔
      ∀ ⦃P X Y Z : C⦄ {w' : P ⟶ Y} {p' : P ⟶ X} {p : Y ⟶ Z} {w : X ⟶ Z},
        Fibration p → Cofibration w → WeakEquivalence w → IsPullback w' p' p w →
          WeakEquivalence w' := by
  rw [← isLeftProper_op_iff C, isLeftProper_iff_cobaseChange_trivialFibration Cᵒᵖ]
  exact ⟨fun h _ _ _ _ w' _ p w hp hc hw sq ↦ (weakEquivalences_op_iff w').mp
      (h ((cofibration_op_iff p).mpr hp) ((fibration_op_iff w).mpr hc)
        ((weakEquivalences_op_iff w).mpr hw) sq.op.flip),
    fun h _ _ _ _ i p w' _ hi hf hw sq ↦ (weakEquivalences_unop_iff w').mp
      (h ((fibration_unop_iff i).mpr hi) ((cofibration_unop_iff p).mpr hf)
        ((weakEquivalences_unop_iff p).mpr hw) sq.unop.flip)⟩

end CriteriaAndDuality

section OverAndUnderPermanence

variable {C : Type u} [Category.{v} C] [ModelCategory C] (S : C)

/-- If `C` is left proper, then `Over S` is left proper. -/
instance instIsLeftProperOver [IsLeftProper C] : IsLeftProper (Over S) :=
  ⟨fun {_ _ _ _ i w w' _} hi hw sq ↦ by
    have : Cofibration ((Over.forget S).map i) := (cofibrations_over_iff S i).mp hi
    have : WeakEquivalence ((Over.forget S).map w) := (weakEquivalences_over_iff S w).mp hw
    exact (weakEquivalences_over_iff S w').mpr
      (weakEquivalence_of_isPushout (sq.map (Over.forget S)))⟩

/-- If `C` is right proper, then `Over S` is right proper. -/
instance instIsRightProperOver [IsRightProper C] : IsRightProper (Over S) :=
  ⟨fun {_ _ _ _ w' _ p w} hp hw sq ↦ by
    have : Fibration ((Over.forget S).map p) := (fibrations_over_iff S p).mp hp
    have : WeakEquivalence ((Over.forget S).map w) := (weakEquivalences_over_iff S w).mp hw
    exact (weakEquivalences_over_iff S w').mpr
      (weakEquivalence_of_isPullback (sq.map (Over.forget S)))⟩

/-- If `C` is proper, then `Over S` is proper. -/
instance instIsProperOver [IsProper C] : IsProper (Over S) where

/-- If `C` is left proper, then `Under S` is left proper. -/
instance instIsLeftProperUnder [IsLeftProper C] : IsLeftProper (Under S) :=
  ⟨fun {_ _ _ _ i w w' _} hi hw sq ↦ by
    have : Cofibration ((Under.forget S).map i) := (cofibrations_under_iff S i).mp hi
    have : WeakEquivalence ((Under.forget S).map w) := (weakEquivalences_under_iff S w).mp hw
    exact (weakEquivalences_under_iff S w').mpr
      (weakEquivalence_of_isPushout (sq.map (Under.forget S)))⟩

/-- If `C` is right proper, then `Under S` is right proper. -/
instance instIsRightProperUnder [IsRightProper C] : IsRightProper (Under S) :=
  ⟨fun {_ _ _ _ w' _ p w} hp hw sq ↦ by
    have : Fibration ((Under.forget S).map p) := (fibrations_under_iff S p).mp hp
    have : WeakEquivalence ((Under.forget S).map w) := (weakEquivalences_under_iff S w).mp hw
    exact (weakEquivalences_under_iff S w').mpr
      (weakEquivalence_of_isPullback (sq.map (Under.forget S)))⟩

/-- If `C` is proper, then `Under S` is proper. -/
instance instIsProperUnder [IsProper C] : IsProper (Under S) where

end OverAndUnderPermanence

section EquivalenceTransport

private lemma inverseImage_inverse_eq_of_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {W_C : MorphismProperty C} {W_D : MorphismProperty D} [W_D.RespectsIso]
    (F : C ⥤ D) [F.IsEquivalence] (hW : W_C = W_D.inverseImage F) :
    W_D = W_C.inverseImage F.inv := by
  ext X Y g; rw [hW]
  exact (W_D.arrow_mk_iso_iff
    (CategoryTheory.Arrow.isoMk (F.asEquivalence.counitIso.app X)
      (F.asEquivalence.counitIso.app Y))).symm

private lemma isLeftProper_of_inverseImage_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] [IsLeftProper D] (F : C ⥤ D) [F.IsEquivalence]
    (hcof : cofibrations C = (cofibrations D).inverseImage F)
    (hweq : weakEquivalences C = (weakEquivalences D).inverseImage F) :
    IsLeftProper C :=
  ⟨fun {_ _ _ _ i w w' _} hi hw sq ↦ by
    have : Cofibration (F.map i) := by rw [cofibration_iff] at hi ⊢; rwa [hcof] at hi
    have : WeakEquivalence (F.map w) := by rw [weakEquivalence_iff] at hw ⊢; rwa [hweq] at hw
    have hw' : WeakEquivalence (F.map w') := weakEquivalence_of_isPushout (sq.map F)
    rw [weakEquivalence_iff] at hw' ⊢; rwa [hweq]⟩

/-- Left properness is invariant under any equivalence `F : C ⥤ D` identifying cofibrations and
weak equivalences via inverse image. -/
theorem isLeftProper_iff_of_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D) [F.IsEquivalence]
    (hcof : cofibrations C = (cofibrations D).inverseImage F)
    (hweq : weakEquivalences C = (weakEquivalences D).inverseImage F) :
    IsLeftProper C ↔ IsLeftProper D :=
  ⟨fun _ ↦ isLeftProper_of_inverseImage_isEquivalence F.inv
      (inverseImage_inverse_eq_of_isEquivalence F hcof)
      (inverseImage_inverse_eq_of_isEquivalence F hweq),
    fun _ ↦ isLeftProper_of_inverseImage_isEquivalence F hcof hweq⟩

/-- Right properness is invariant under any equivalence `F : C ⥤ D` identifying fibrations and weak
equivalences via inverse image. -/
theorem isRightProper_iff_of_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D) [F.IsEquivalence]
    (hfib : fibrations C = (fibrations D).inverseImage F)
    (hweq : weakEquivalences C = (weakEquivalences D).inverseImage F) :
    IsRightProper C ↔ IsRightProper D := by
  rw [← isLeftProper_op_iff C, ← isLeftProper_op_iff D]
  exact isLeftProper_iff_of_isEquivalence F.op
    (by ext _ _ f; change fibrations C f.unop ↔ fibrations D (F.map f.unop); rw [hfib]; rfl)
    (by ext _ _ f; change weakEquivalences C f.unop ↔ weakEquivalences D (F.map f.unop)
        rw [hweq]; rfl)

/-- Properness is invariant under any equivalence `F : C ⥤ D` identifying cofibrations, fibrations,
and weak equivalences via inverse image. -/
theorem isProper_iff_of_isEquivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D) [F.IsEquivalence]
    (hcof : cofibrations C = (cofibrations D).inverseImage F)
    (hfib : fibrations C = (fibrations D).inverseImage F)
    (hweq : weakEquivalences C = (weakEquivalences D).inverseImage F) :
    IsProper C ↔ IsProper D := by
  rw [isProper_iff, isProper_iff,
    isLeftProper_iff_of_isEquivalence F hcof hweq,
    isRightProper_iff_of_isEquivalence F hfib hweq]

namespace ModelCategory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
  [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]

/-- `ModelCategory.transport` along `e : C ≌ D` is left proper iff `D` is left proper. -/
theorem isLeftProper_transport_iff (e : C ≌ D)
    (h₁ : cofibrations C = (cofibrations D).inverseImage e.functor)
    (h₂ : fibrations C = (fibrations D).inverseImage e.functor)
    (h₃ : weakEquivalences C = (weakEquivalences D).inverseImage e.functor) :
    @IsLeftProper C _ (ModelCategory.transport e h₁ h₂ h₃) ↔ IsLeftProper D :=
  let _ : ModelCategory C := ModelCategory.transport e h₁ h₂ h₃
  isLeftProper_iff_of_isEquivalence e.functor h₁ h₃

/-- `ModelCategory.transport` preserves `IsLeftProper`. -/
theorem isLeftProper_transport [IsLeftProper D] (e : C ≌ D)
    (h₁ : cofibrations C = (cofibrations D).inverseImage e.functor)
    (h₂ : fibrations C = (fibrations D).inverseImage e.functor)
    (h₃ : weakEquivalences C = (weakEquivalences D).inverseImage e.functor) :
    @IsLeftProper C _ (ModelCategory.transport e h₁ h₂ h₃) :=
  (isLeftProper_transport_iff e h₁ h₂ h₃).mpr inferInstance

/-- `ModelCategory.transport` along `e : C ≌ D` is right proper iff `D` is right proper. -/
theorem isRightProper_transport_iff (e : C ≌ D)
    (h₁ : cofibrations C = (cofibrations D).inverseImage e.functor)
    (h₂ : fibrations C = (fibrations D).inverseImage e.functor)
    (h₃ : weakEquivalences C = (weakEquivalences D).inverseImage e.functor) :
    @IsRightProper C _ (ModelCategory.transport e h₁ h₂ h₃) ↔ IsRightProper D :=
  let _ : ModelCategory C := ModelCategory.transport e h₁ h₂ h₃
  isRightProper_iff_of_isEquivalence e.functor h₂ h₃

/-- `ModelCategory.transport` preserves `IsRightProper`. -/
theorem isRightProper_transport [IsRightProper D] (e : C ≌ D)
    (h₁ : cofibrations C = (cofibrations D).inverseImage e.functor)
    (h₂ : fibrations C = (fibrations D).inverseImage e.functor)
    (h₃ : weakEquivalences C = (weakEquivalences D).inverseImage e.functor) :
    @IsRightProper C _ (ModelCategory.transport e h₁ h₂ h₃) :=
  (isRightProper_transport_iff e h₁ h₂ h₃).mpr inferInstance

/-- `ModelCategory.transport` along `e : C ≌ D` is proper iff `D` is proper. -/
theorem isProper_transport_iff (e : C ≌ D)
    (h₁ : cofibrations C = (cofibrations D).inverseImage e.functor)
    (h₂ : fibrations C = (fibrations D).inverseImage e.functor)
    (h₃ : weakEquivalences C = (weakEquivalences D).inverseImage e.functor) :
    @IsProper C _ (ModelCategory.transport e h₁ h₂ h₃) ↔ IsProper D :=
  let _ : ModelCategory C := ModelCategory.transport e h₁ h₂ h₃
  isProper_iff_of_isEquivalence e.functor h₁ h₂ h₃

/-- `ModelCategory.transport` preserves `IsProper`. -/
theorem isProper_transport [IsProper D] (e : C ≌ D)
    (h₁ : cofibrations C = (cofibrations D).inverseImage e.functor)
    (h₂ : fibrations C = (fibrations D).inverseImage e.functor)
    (h₃ : weakEquivalences C = (weakEquivalences D).inverseImage e.functor) :
    @IsProper C _ (ModelCategory.transport e h₁ h₂ h₃) :=
  (isProper_transport_iff e h₁ h₂ h₃).mpr inferInstance

end ModelCategory

end EquivalenceTransport

section ProductPermanence

private lemma isPushout_prod_iff {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {Z X Y P : C × D} {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P} :
    IsPushout f g inl inr ↔
      IsPushout f.1 g.1 inl.1 inr.1 ∧ IsPushout f.2 g.2 inl.2 inr.2 := by
  refine ⟨fun h ↦ ⟨IsPushout.mk' (congrArg _root_.Prod.fst h.w)
        (fun T φ φ' h₁ h₂ ↦ congrArg _root_.Prod.fst <|
          h.hom_ext (W := (T, P.2)) (k := (φ, 𝟙 P.2)) (l := (φ', 𝟙 P.2))
            (Prod.ext h₁ rfl) (Prod.ext h₂ rfl))
        fun T a b hab ↦ ?_,
      IsPushout.mk' (congrArg _root_.Prod.snd h.w)
        (fun T φ φ' h₁ h₂ ↦ congrArg _root_.Prod.snd <|
          h.hom_ext (W := (P.1, T)) (k := (𝟙 P.1, φ)) (l := (𝟙 P.1, φ'))
            (Prod.ext rfl h₁) (Prod.ext rfl h₂))
        fun T a b hab ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ ↦ IsPushout.mk' (Prod.ext h₁.w h₂.w)
      (fun _ _ _ ha hb ↦ Prod.ext
        (h₁.hom_ext (congrArg _root_.Prod.fst ha) (congrArg _root_.Prod.fst hb))
        (h₂.hom_ext (congrArg _root_.Prod.snd ha) (congrArg _root_.Prod.snd hb)))
      fun _ a b hab ↦ ⟨(h₁.desc a.1 b.1 (congrArg _root_.Prod.fst hab),
          h₂.desc a.2 b.2 (congrArg _root_.Prod.snd hab)),
        Prod.ext (h₁.inl_desc ..) (h₂.inl_desc ..), Prod.ext (h₁.inr_desc ..) (h₂.inr_desc ..)⟩⟩
  · let u : X ⟶ (T, P.2) := (a, inl.2)
    let v : Y ⟶ (T, P.2) := (b, inr.2)
    have hw₂ : f.2 ≫ inl.2 = g.2 ≫ inr.2 := congrArg _root_.Prod.snd h.w
    have huv : f ≫ u = g ≫ v := Prod.ext hab hw₂
    exact ⟨(h.desc u v huv).1,
      congrArg _root_.Prod.fst (h.inl_desc u v huv), congrArg _root_.Prod.fst (h.inr_desc u v huv)⟩
  · let u : X ⟶ (P.1, T) := (inl.1, a)
    let v : Y ⟶ (P.1, T) := (inr.1, b)
    have hw₁ : f.1 ≫ inl.1 = g.1 ≫ inr.1 := congrArg _root_.Prod.fst h.w
    have huv : f ≫ u = g ≫ v := Prod.ext hw₁ hab
    exact ⟨(h.desc u v huv).2,
      congrArg _root_.Prod.snd (h.inl_desc u v huv), congrArg _root_.Prod.snd (h.inr_desc u v huv)⟩

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D]

private lemma isLeftProper_fst_of_prod [h : IsLeftProper (C × D)] : IsLeftProper C :=
  ⟨fun {A B X Y i w w' i'} hi hw sq ↦ by
    have hcof : Cofibration ((i, 𝟙 (⊥_ D)) : (A, ⊥_ D) ⟶ (B, ⊥_ D)) :=
      (cofibration_prod_iff _).mpr ⟨hi, inferInstance⟩
    have hweq : WeakEquivalence ((w, 𝟙 (⊥_ D)) : (A, ⊥_ D) ⟶ (X, ⊥_ D)) :=
      (weakEquivalence_prod_iff _).mpr ⟨hw, inferInstance⟩
    have sq_prod : IsPushout ((i, 𝟙 (⊥_ D)) : (A, ⊥_ D) ⟶ (B, ⊥_ D))
        ((w, 𝟙 (⊥_ D)) : (A, ⊥_ D) ⟶ (X, ⊥_ D)) ((w', 𝟙 (⊥_ D)) : (B, ⊥_ D) ⟶ (Y, ⊥_ D))
        ((i', 𝟙 (⊥_ D)) : (X, ⊥_ D) ⟶ (Y, ⊥_ D)) :=
      isPushout_prod_iff.mpr ⟨sq, IsPushout.id_horiz (𝟙 (⊥_ D))⟩
    exact ((weakEquivalence_prod_iff _).mp
      (@weakEquivalence_of_isPushout _ _ _ h _ _ _ _ _ _ _ _ hcof hweq sq_prod)).1⟩

variable (C D) in
/-- The product model category `C × D` is left proper iff both `C` and `D` are left proper. -/
@[simp (high), grind =]
theorem isLeftProper_prod_iff : IsLeftProper (C × D) ↔ IsLeftProper C ∧ IsLeftProper D := by
  refine ⟨fun h ↦ ?_, fun ⟨hC, hD⟩ ↦ ⟨fun A B X Y i w w' i' hi hw sq ↦ ?_⟩⟩
  · have hswap : IsLeftProper (D × C) :=
      (isLeftProper_iff_of_isEquivalence (CategoryTheory.Prod.braiding D C).functor
        (by ext _ _ f; exact and_comm) (by ext _ _ f; exact and_comm)).mpr h
    exact ⟨@isLeftProper_fst_of_prod C _ _ D _ _ h, @isLeftProper_fst_of_prod D _ _ C _ _ hswap⟩
  · obtain ⟨hi₁, hi₂⟩ := (cofibration_prod_iff i).mp hi
    obtain ⟨hw₁, hw₂⟩ := (weakEquivalence_prod_iff w).mp hw
    obtain ⟨sq₁, sq₂⟩ := isPushout_prod_iff.mp sq
    exact (weakEquivalence_prod_iff w').mpr
      ⟨@weakEquivalence_of_isPushout _ _ _ hC _ _ _ _ _ _ _ _ hi₁ hw₁ sq₁,
        @weakEquivalence_of_isPushout _ _ _ hD _ _ _ _ _ _ _ _ hi₂ hw₂ sq₂⟩

/-- If `C` and `D` are left proper, then `C × D` is left proper. -/
instance instIsLeftProperProd [IsLeftProper C] [IsLeftProper D] : IsLeftProper (C × D) :=
  (isLeftProper_prod_iff C D).mpr ⟨inferInstance, inferInstance⟩

variable (C D) in
/-- The product model category `C × D` is right proper iff both `C` and `D` are right proper. -/
@[simp (high), grind =]
theorem isRightProper_prod_iff : IsRightProper (C × D) ↔ IsRightProper C ∧ IsRightProper D := by
  rw [← isLeftProper_op_iff (C × D),
    isLeftProper_iff_of_isEquivalence (@CategoryTheory.prodOpEquiv C _ D _).functor rfl rfl,
    isLeftProper_prod_iff Cᵒᵖ Dᵒᵖ, isLeftProper_op_iff, isLeftProper_op_iff]

/-- If `C` and `D` are right proper, then `C × D` is right proper. -/
instance instIsRightProperProd [IsRightProper C] [IsRightProper D] : IsRightProper (C × D) :=
  (isRightProper_prod_iff C D).mpr ⟨inferInstance, inferInstance⟩

variable (C D) in
/-- The product model category `C × D` is proper iff both `C` and `D` are proper. -/
@[simp (high), grind =]
theorem isProper_prod_iff : IsProper (C × D) ↔ IsProper C ∧ IsProper D := by
  rw [isProper_iff, isProper_iff, isProper_iff, isLeftProper_prod_iff, isRightProper_prod_iff]
  exact and_and_and_comm

/-- If `C` and `D` are proper, then `C × D` is proper. -/
instance instIsProperProd [IsProper C] [IsProper D] : IsProper (C × D) :=
  (isProper_prod_iff C D).mpr ⟨inferInstance, inferInstance⟩

end ProductPermanence

end CriteriaAndPermanence

end HomotopicalAlgebra
