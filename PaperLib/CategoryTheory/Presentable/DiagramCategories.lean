module

public import PaperLib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable

import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

/-!
# Completeness, Adjoint Criteria, and Finite Diagram Categories for Presentable Categories

We develop the global limit, colimit, adjoint, and diagram-category theory of accessible and
locally presentable categories following Gabriel–Ulmer and Adámek–Rosický:

1. **Restricted Yoneda embedding**: for `[IsCardinalAccessibleCategory.{w} C κ]`, the `w`-small
   dense model `PresentableSmallModel C κ` with inclusion `presentableSmallInclusion C κ` yields a
   fully faithful, limit-preserving, `κ`-accessible functor `presentableRestrictedYoneda C κ`.
2. **Testing `κ`-filtered colimits**: a cocone over an essentially `w`-small `κ`-filtered diagram
   in `C` is colimiting iff `coyoneda.obj (op K)` maps it to a colimit cocone for every
   `κ`-presentable `K : C` (with `ℵ₀` specialization).
3. **Adjoint criterion**: for `adj : F ⊣ G` out of a `κ`-accessible category `C`,
   `F.PreservesCardinalPresentable κ ↔ G.IsCardinalAccessible κ`.
4. **Completeness, cocompleteness, and adjoint functor theorem**: locally `κ`-presentable
   categories have `{w, w}`-limits, finite limits, and pullbacks; `{w, w}`-complete `κ`-accessible
   categories are locally `κ`-presentable; and `{w, w}`-limit-preserving accessible functors from
   locally presentable categories to accessible categories admit left adjoints.
5. **Functor, arrow, and finite diagram categories**: unconditional local presentability of
   `J ⥤ B`, `Jᵒᵖ ⥤ B`, `Arrow B`, and `D ⥤ B`, plus objectwise presentability criteria and
   categorical equivalences `(D ⥤ B)_κ ≌ (D ⥤ B_κ)`, `(D ⥤ B)_{ℵ₀} ≌ (D ⥤ B_{ℵ₀})`,
   `(Arrow B)_κ ≌ Arrow (B_κ)`, and `(Arrow B)_{ℵ₀} ≌ Arrow (B_{ℵ₀})`.
6. **Concrete witnesses**: `[Nontrivial (Arrow (Type 0))]`, `Arrow.mk ↾Bool.not`, and
   `Arrow.mk ↾Nat.succ`.

## Main declarations

- `CategoryTheory.PresentableSmallModel`, `CategoryTheory.presentableSmallInclusion`,
  `CategoryTheory.presentableRestrictedYoneda`: `w`-small dense subcategory of `κ`-presentable
  representatives and fully faithful `κ`-accessible limit-preserving restricted Yoneda functor.
- `CategoryTheory.isColimit_iff_forall_isCardinalPresentable`,
  `CategoryTheory.isColimit_iff_forall_isFinitelyPresentable`,
  `CategoryTheory.isColimit_iff_forall_isFinitelyPresentable_of_small`: testing `κ`-filtered and
  filtered colimits via `coyoneda.obj (op K)`.
- `CategoryTheory.Functor.PreservesFinitelyPresentable`,
  `CategoryTheory.Adjunction.preservesCardinalPresentable_iff_isCardinalAccessible`,
  `CategoryTheory.Adjunction.preservesFinitelyPresentable_iff_isFinitelyAccessible`,
  `CategoryTheory.Adjunction.preservesFinitelyPresentable_iff_preservesFilteredColimitsOfSize`:
  adjoint criterion for `κ`-accessible and finitely accessible functors.
- `CategoryTheory.IsCardinalLocallyPresentable.hasLimitsOfSize`,
  `CategoryTheory.IsLocallyPresentable.hasLimitsOfSize`,
  `CategoryTheory.hasLimitsOfSize_of_isLocallyFinitelyPresentable`,
  `CategoryTheory.hasFiniteLimits_of_isCardinalLocallyPresentable`,
  `CategoryTheory.hasFiniteLimits_of_isLocallyPresentable`,
  `CategoryTheory.hasFiniteLimits_of_isLocallyFinitelyPresentable`,
  `CategoryTheory.hasPullbacks_of_isCardinalLocallyPresentable`,
  `CategoryTheory.hasPullbacks_of_isLocallyPresentable`,
  `CategoryTheory.hasPullbacks_of_isLocallyFinitelyPresentable`,
  `CategoryTheory.hasLimits_of_isLocallyFinitelyPresentable`: completeness of locally presentable
  categories.
- `CategoryTheory.isRightAdjoint_of_hasLimitsOfSize_of_isAccessible`,
  `CategoryTheory.hasColimitsOfSize_of_isCardinalAccessibleCategory_of_hasLimitsOfSize`,
  `CategoryTheory.isCardinalLocallyPresentable_of_hasLimitsOfSize`,
  `CategoryTheory.isLocallyFinitelyPresentable_of_hasLimitsOfSize`,
  `CategoryTheory.isLocallyPresentable_of_hasLimitsOfSize`,
  `CategoryTheory.isRightAdjoint_of_isCardinalAccessible`,
  `CategoryTheory.isRightAdjoint_of_isAccessible`,
  `CategoryTheory.isRightAdjoint_of_isFinitelyAccessible`,
  `CategoryTheory.preservesCardinalPresentable_leftAdjoint_of_isCardinalAccessible`: cocompleteness
  of complete accessible categories and accessible adjoint functor theorems.
- `CategoryTheory.isCardinalLocallyPresentable_presheaf_of_small`,
  `CategoryTheory.isCardinalLocallyPresentable_functor_of_small`,
  `CategoryTheory.isLocallyPresentable_functor_of_small`,
  `CategoryTheory.isLocallyFinitelyPresentable_functor_of_small`,
  `CategoryTheory.isCardinalLocallyPresentable_functor_of_essentiallySmall`,
  `CategoryTheory.isLocallyFinitelyPresentable_functor_of_essentiallySmall`,
  `CategoryTheory.isCardinalLocallyPresentable_arrow`,
  `CategoryTheory.isLocallyFinitelyPresentable_arrow`,
  `CategoryTheory.isLocallyPresentable_arrow`,
  `CategoryTheory.isLocallyFinitelyPresentable_functor_of_finCategory`: unconditional local
  presentability of functor, presheaf, arrow, and finite-diagram categories.
- `CategoryTheory.Arrow.isCardinalPresentable_iff`,
  `CategoryTheory.Arrow.isFinitelyPresentable_iff`,
  `CategoryTheory.isCardinalPresentableArrowEquiv`,
  `CategoryTheory.isFinitelyPresentableArrowEquiv`,
  `CategoryTheory.isCardinalPresentable_functor_iff_of_hasCardinalLT_arrow`,
  `CategoryTheory.isFinitelyPresentable_functor_iff`,
  `CategoryTheory.isCardinalPresentableFunctorEquiv`,
  `CategoryTheory.isFinitelyPresentableFunctorEquiv`: objectwise presentability and equivalences.
- `CategoryTheory.nontrivial_arrow_type`, `CategoryTheory.isFinitelyPresentable_arrow_bool_not`,
  `CategoryTheory.not_isFinitelyPresentable_arrow_nat_succ`,
  `CategoryTheory.exists_isFinitelyPresentable_and_not_isFinitelyPresentable_arrow_type`: concrete
  witnesses on `Arrow (Type 0)`, proved under standard Lean axioms.

## References

* Axel Osmond, *On coslices and commas of locally finitely presentable categories*,
  arXiv:2104.06537 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Limits Opposite

universe t w' w v' u' v u

section RestrictedYoneda

variable (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalAccessibleCategory.{w} C κ]

/-- A `w`-small category equivalent to the full subcategory
`(isCardinalPresentable C κ).FullSubcategory` of `κ`-presentable objects in a `κ`-accessible
category `C`. -/
abbrev PresentableSmallModel : Type w :=
  SmallModel.{w} (isCardinalPresentable C κ).FullSubcategory

/-- Canonical dense full and faithful inclusion functor from `PresentableSmallModel C κ` into `C`,
sending every representative to a `κ`-presentable object of `C`. -/
@[expose]
noncomputable def presentableSmallInclusion : PresentableSmallModel C κ ⥤ C :=
  (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι

lemma presentableSmallInclusion_def :
    presentableSmallInclusion C κ =
      (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
        (isCardinalPresentable C κ).ι :=
  rfl

/-- Every object in the image of `presentableSmallInclusion C κ` is `κ`-presentable in `C`. -/
instance instIsCardinalPresentablePresentableSmallInclusionObj (g : PresentableSmallModel C κ) :
    IsCardinalPresentable.{w} ((presentableSmallInclusion C κ).obj g) κ := by
  dsimp [presentableSmallInclusion]; infer_instance

/-- `presentableSmallInclusion C κ` is full. -/
noncomputable instance instFullPresentableSmallInclusion :
    (presentableSmallInclusion C κ).Full := by
  dsimp [presentableSmallInclusion]; infer_instance

/-- `presentableSmallInclusion C κ` is faithful. -/
instance instFaithfulPresentableSmallInclusion : (presentableSmallInclusion C κ).Faithful := by
  dsimp [presentableSmallInclusion]; infer_instance

/-- `presentableSmallInclusion C κ` is dense in `C`. -/
instance instIsDensePresentableSmallInclusion : (presentableSmallInclusion C κ).IsDense := by
  dsimp [presentableSmallInclusion]; infer_instance

/-- Canonical restricted Yoneda embedding `C ⥤ (PresentableSmallModel C κ)ᵒᵖ ⥤ Type w` associated
to a `κ`-accessible category `C`. -/
@[expose]
noncomputable def presentableRestrictedYoneda : C ⥤ (PresentableSmallModel C κ)ᵒᵖ ⥤ Type w :=
  Presheaf.restrictedShrinkYoneda.{w} (presentableSmallInclusion C κ)

lemma presentableRestrictedYoneda_def :
    presentableRestrictedYoneda C κ =
      Presheaf.restrictedShrinkYoneda.{w} (presentableSmallInclusion C κ) := rfl

/-- `presentableRestrictedYoneda C κ` is full because `presentableSmallInclusion C κ` is dense. -/
noncomputable instance instFullPresentableRestrictedYoneda :
    (presentableRestrictedYoneda C κ).Full := by
  dsimp [presentableRestrictedYoneda]; infer_instance

/-- `presentableRestrictedYoneda C κ` is faithful because `presentableSmallInclusion C κ` is
dense. -/
instance instFaithfulPresentableRestrictedYoneda :
    (presentableRestrictedYoneda C κ).Faithful := by
  dsimp [presentableRestrictedYoneda]; infer_instance

private noncomputable def presentableRestrictedYonedaEvalUliftIso
    (g : (PresentableSmallModel C κ)ᵒᵖ) :
    (presentableRestrictedYoneda C κ ⋙
        (evaluation (PresentableSmallModel C κ)ᵒᵖ (Type w)).obj g) ⋙ uliftFunctor.{v, w} ≅
      coyoneda.obj (op ((presentableSmallInclusion C κ).obj g.unop)) ⋙ uliftFunctor.{w, v} :=
  Functor.associator _ _ _ ≪≫
    shrinkCoyonedaObjCompUliftFunctorIso.{w}
      (op ((presentableSmallInclusion C κ).obj g.unop))

/-- `presentableRestrictedYoneda C κ` preserves limits of arbitrary size. -/
noncomputable instance instPreservesLimitsOfSizePresentableRestrictedYoneda :
    PreservesLimitsOfSize.{t, w'} (presentableRestrictedYoneda C κ) :=
  preservesLimits_of_evaluation _ fun g ↦ ⟨fun {J _} ↦ by
    have _ : PreservesLimitsOfShape J
        ((presentableRestrictedYoneda C κ ⋙
            (evaluation (PresentableSmallModel C κ)ᵒᵖ (Type w)).obj g) ⋙
          uliftFunctor.{v, w}) :=
      preservesLimitsOfShape_of_natIso (presentableRestrictedYonedaEvalUliftIso C κ g).symm
    exact preservesLimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}⟩

/-- `presentableRestrictedYoneda C κ` is `κ`-accessible because evaluation at each representative
`g` identifies with `coyoneda.obj (op ((presentableSmallInclusion C κ).obj g.unop))`. -/
instance instIsCardinalAccessiblePresentableRestrictedYoneda :
    (presentableRestrictedYoneda C κ).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ :=
    preservesColimitsOfShape_of_evaluation _ J fun g ↦ by
      have _ := preservesColimitsOfShape_of_isCardinalPresentable
        ((presentableSmallInclusion C κ).obj g.unop) κ J
      have _ : PreservesColimitsOfShape J
          ((presentableRestrictedYoneda C κ ⋙
              (evaluation (PresentableSmallModel C κ)ᵒᵖ (Type w)).obj g) ⋙
            uliftFunctor.{v, w}) :=
        preservesColimitsOfShape_of_natIso (presentableRestrictedYonedaEvalUliftIso C κ g).symm
      exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w}

/-- `presentableRestrictedYoneda C κ` is a `w`-accessible functor. -/
instance instIsAccessiblePresentableRestrictedYoneda :
    (presentableRestrictedYoneda C κ).IsAccessible.{w} :=
  Functor.isAccessible_of_isCardinalAccessible _ κ

end RestrictedYoneda

section TestingFilteredColimits

/-- In a `κ`-accessible category `C`, a cocone `c` on a diagram `D : J ⥤ C` indexed by an
essentially `w`-small `κ`-filtered category `J` is a colimit cocone if and only if
`coyoneda.obj (op K)` maps `c` to a colimit cocone in `Type v` for every `κ`-presentable object
`K : C`. -/
theorem isColimit_iff_forall_isCardinalPresentable {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ]
    {J : Type u'} [Category.{v'} J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ]
    {D : J ⥤ C} (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ (K : C) [IsCardinalPresentable.{w} K κ],
        Nonempty (IsColimit ((coyoneda.obj (op K)).mapCocone c)) := by
  refine ⟨fun ⟨hc⟩ K _ ↦ ?_, fun h ↦ ?_⟩
  · have _ := preservesColimitsOfShape_of_isCardinalPresentable_of_essentiallySmall K κ J
    exact ⟨isColimitOfPreserves (coyoneda.obj (op K)) hc⟩
  · refine ⟨isColimitOfReflects (presentableRestrictedYoneda C κ) ?_⟩
    refine evaluationJointlyReflectsColimits _ fun g ↦ ?_
    let Fg :=
      presentableRestrictedYoneda C κ ⋙
        (evaluation (PresentableSmallModel C κ)ᵒᵖ (Type w)).obj g
    change IsColimit (Fg.mapCocone c)
    refine isColimitOfReflects uliftFunctor.{v, w} ?_
    change IsColimit ((Fg ⋙ uliftFunctor.{v, w}).mapCocone c)
    let K : C := (presentableSmallInclusion C κ).obj g.unop
    let hcK := (h K).some
    let G₁ : C ⥤ Type (max w v) := coyoneda.obj (op K) ⋙ uliftFunctor.{w, v}
    let G₂ : C ⥤ Type (max w v) := Fg ⋙ uliftFunctor.{v, w}
    have hcK' : IsColimit (G₁.mapCocone c) := isColimitOfPreserves uliftFunctor.{w, v} hcK
    let e : G₁ ≅ G₂ := (presentableRestrictedYonedaEvalUliftIso C κ g).symm
    exact (IsColimit.equivOfNatIsoOfIso (Functor.isoWhiskerLeft D e)
      (G₁.mapCocone c) (G₂.mapCocone c)
      (Cocone.ext (e.app c.pt) fun j ↦ by
        have hnat := e.hom.naturality (c.ι.app j)
        dsimp at hnat ⊢
        rw [Category.assoc, hnat, Iso.inv_hom_id_app_assoc])) hcK'

/-- Finitary specialization of `isColimit_iff_forall_isCardinalPresentable`: in a finitely
accessible category `C`, a cocone `c` over an essentially `w`-small filtered diagram `D : J ⥤ C` is
a colimit cocone if and only if `coyoneda.obj (op K)` maps `c` to a colimit cocone for every
finitely presentable object `K : C`. -/
theorem isColimit_iff_forall_isFinitelyPresentable {C : Type u} [Category.{v} C]
    [IsFinitelyAccessibleCategory.{w} C]
    {J : Type u'} [Category.{v'} J] [EssentiallySmall.{w} J] [IsFiltered J]
    {D : J ⥤ C} (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ (K : C) [IsFinitelyPresentable.{w} K],
        Nonempty (IsColimit ((coyoneda.obj (op K)).mapCocone c)) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have _ : IsCardinalFiltered J Cardinal.aleph0.{w} :=
    (isCardinalFiltered_aleph0_iff J).2 inferInstance
  exact isColimit_iff_forall_isCardinalPresentable Cardinal.aleph0.{w} c

/-- Small-index convenience specialization of `isColimit_iff_forall_isFinitelyPresentable` for
filtered diagrams indexed by `J : Type w` `[SmallCategory J]`. -/
theorem isColimit_iff_forall_isFinitelyPresentable_of_small {C : Type u} [Category.{v} C]
    [IsFinitelyAccessibleCategory.{w} C]
    {J : Type w} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ C} (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ (K : C) [IsFinitelyPresentable.{w} K],
        Nonempty (IsColimit ((coyoneda.obj (op K)).mapCocone c)) :=
  isColimit_iff_forall_isFinitelyPresentable c

end TestingFilteredColimits

section AdjointCriterion

/-- A functor `F : C ⥤ D` preserves finitely presentable objects relative to universe `w` if it
preserves `ℵ₀`-presentable objects, i.e., `F.obj X` is finitely presentable whenever `X` is. -/
@[pp_with_univ]
abbrev Functor.PreservesFinitelyPresentable {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) : Prop :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  F.PreservesCardinalPresentable Cardinal.aleph0.{w}

/-- Objectwise characterization of `Functor.PreservesCardinalPresentable`. -/
theorem Functor.preservesCardinalPresentable_iff {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    F.PreservesCardinalPresentable κ ↔
      ∀ (X : C) [IsCardinalPresentable.{w} X κ], IsCardinalPresentable.{w} (F.obj X) κ :=
  ⟨fun _ _ _ ↦ inferInstance, fun h ↦
    { le_inverseImage_isCardinalPresentable X hX := by
        rw [ObjectProperty.prop_inverseImage_iff, isCardinalPresentable_iff]
        rw [isCardinalPresentable_iff] at hX
        exact h X }⟩

/-- Objectwise characterization of `Functor.PreservesFinitelyPresentable`. -/
theorem Functor.preservesFinitelyPresentable_iff {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] (F : C ⥤ D) :
    F.PreservesFinitelyPresentable.{w} ↔
      ∀ (X : C) [IsFinitelyPresentable.{w} X], IsFinitelyPresentable.{w} (F.obj X) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact F.preservesCardinalPresentable_iff Cardinal.aleph0.{w}

namespace Adjunction

/-- If `adj : F ⊣ G` and the right adjoint `G` is `κ`-accessible, then the left adjoint `F`
preserves `κ`-presentable objects (with no accessibility assumption on `C`). -/
theorem preservesCardinalPresentable {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [G.IsCardinalAccessible κ] :
    F.PreservesCardinalPresentable κ :=
  (F.preservesCardinalPresentable_iff κ).2 fun X _ ↦
    adj.isCardinalPresentable_leftAdjoint_obj κ X

/-- **Adjoint Characterization of `κ`-Accessible Functors**: for an adjunction `adj : F ⊣ G`
(`F : C ⥤ D`, `G : D ⥤ C`) with `C` `κ`-accessible, `F` preserves `κ`-presentable objects if and
only if `G` is `κ`-accessible. -/
theorem preservesCardinalPresentable_iff_isCardinalAccessible
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ] :
    F.PreservesCardinalPresentable κ ↔ G.IsCardinalAccessible κ := by
  refine ⟨fun _ ↦ { preservesColimitOfShape := fun J _ _ ↦ ⟨fun {H} ↦ ⟨fun {c} hc ↦ ?_⟩⟩ },
    fun _ ↦ adj.preservesCardinalPresentable κ⟩
  rw [isColimit_iff_forall_isCardinalPresentable κ (G.mapCocone c)]
  intro K _
  change Nonempty (IsColimit ((G ⋙ coyoneda.obj (op K)).mapCocone c))
  refine ⟨isColimitOfReflects uliftFunctor.{v', v} ?_⟩
  change IsColimit ((G ⋙ uliftCoyoneda.{v'}.obj (op K)).mapCocone c)
  have _ : PreservesColimitsOfShape J (uliftCoyoneda.{v}.obj (op (F.obj K))) :=
    Functor.preservesColimitsOfShape_of_isCardinalAccessible
      (uliftCoyoneda.{v}.obj (op (F.obj K))) κ J
  let e : uliftCoyoneda.{v}.obj (op (F.obj K)) ≅ G ⋙ uliftCoyoneda.{v'}.obj (op K) :=
    (Adjunction.compUliftCoyonedaIso.{0} adj).app (op K)
  have _ : PreservesColimitsOfShape J (G ⋙ uliftCoyoneda.{v'}.obj (op K)) :=
    preservesColimitsOfShape_of_natIso e
  exact isColimitOfPreserves (G ⋙ uliftCoyoneda.{v'}.obj (op K)) hc

/-- Finitary specialization of `preservesCardinalPresentable_iff_isCardinalAccessible`: when `C`
is finitely accessible (`IsFinitelyAccessibleCategory.{w} C`) and `adj : F ⊣ G`, `F` preserves
finitely presentable objects if and only if `G` is finitely accessible. -/
theorem preservesFinitelyPresentable_iff_isFinitelyAccessible
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [IsFinitelyAccessibleCategory.{w} C] :
    F.PreservesFinitelyPresentable.{w} ↔ G.IsFinitelyAccessible.{w} := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact adj.preservesCardinalPresentable_iff_isCardinalAccessible Cardinal.aleph0.{w}

/-- Filtered-colimit formulation of `preservesFinitelyPresentable_iff_isFinitelyAccessible`: when
`C` is finitely accessible and `adj : F ⊣ G`, `F` preserves finitely presentable objects if and
only if `G` preserves `{w, w}`-sized filtered colimits. -/
theorem preservesFinitelyPresentable_iff_preservesFilteredColimitsOfSize
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [IsFinitelyAccessibleCategory.{w} C] :
    F.PreservesFinitelyPresentable.{w} ↔ PreservesFilteredColimitsOfSize.{w, w} G :=
  adj.preservesFinitelyPresentable_iff_isFinitelyAccessible.trans
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize

end Adjunction

end AdjointCriterion

section CompletenessAndAdjoint

/-- **Completeness of Locally `κ`-Presentable Categories**: every locally `κ`-presentable category
`C` (`κ : Cardinal.{w}` regular) admits all limits of size `{w, w}`. -/
theorem IsCardinalLocallyPresentable.hasLimitsOfSize
    (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} C κ] :
    HasLimitsOfSize.{w, w} C := by
  let ι := presentableSmallInclusion C κ
  have _ : shrinkYoneda.{w}.HasPointwiseLeftKanExtension ι := fun P ↦
    hasColimit_of_equivalence_comp (equivSmallModel.{w} (CostructuredArrow shrinkYoneda.{w} P)).symm
  let adj := Presheaf.restrictedShrinkYonedaAdjunction (shrinkYoneda.{w}.leftKanExtensionUnit ι)
  let _ : Reflective (presentableRestrictedYoneda C κ) :=
    { L := shrinkYoneda.{w}.leftKanExtension ι
      adj := adj }
  exact hasLimits_of_reflective (presentableRestrictedYoneda C κ)

/-- Every locally presentable category `C` (relative to `w`) admits all `{w, w}`-limits. -/
theorem IsLocallyPresentable.hasLimitsOfSize (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] : HasLimitsOfSize.{w, w} C := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  exact IsCardinalLocallyPresentable.hasLimitsOfSize C κ

/-- Every locally finitely presentable category `C` (relative to `w`) admits all `{w, w}`-limits. -/
theorem hasLimitsOfSize_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : HasLimitsOfSize.{w, w} C :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  IsCardinalLocallyPresentable.hasLimitsOfSize C Cardinal.aleph0.{w}

/-- Every locally `κ`-presentable category admits all finite limits. -/
theorem hasFiniteLimits_of_isCardinalLocallyPresentable (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} C κ] :
    HasFiniteLimits C :=
  let _ := IsCardinalLocallyPresentable.hasLimitsOfSize C κ; hasFiniteLimits_of_hasLimitsOfSize C

/-- Every locally presentable category admits all finite limits. -/
theorem hasFiniteLimits_of_isLocallyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] : HasFiniteLimits C :=
  let _ := IsLocallyPresentable.hasLimitsOfSize.{w} C; hasFiniteLimits_of_hasLimitsOfSize C

/-- Every locally finitely presentable category admits all finite limits. -/
theorem hasFiniteLimits_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : HasFiniteLimits C :=
  let _ := hasLimitsOfSize_of_isLocallyFinitelyPresentable.{w} C
  hasFiniteLimits_of_hasLimitsOfSize C

/-- Every locally `κ`-presentable category admits all pullbacks. -/
theorem hasPullbacks_of_isCardinalLocallyPresentable (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} C κ] :
    HasPullbacks C :=
  let _ := hasFiniteLimits_of_isCardinalLocallyPresentable C κ; inferInstance

/-- Every locally presentable category admits all pullbacks. -/
theorem hasPullbacks_of_isLocallyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyPresentable.{w} C] : HasPullbacks C :=
  let _ := hasFiniteLimits_of_isLocallyPresentable.{w} C; inferInstance

/-- Every locally finitely presentable category admits all pullbacks. -/
theorem hasPullbacks_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{w} C] : HasPullbacks C :=
  let _ := hasFiniteLimits_of_isLocallyFinitelyPresentable.{w} C; inferInstance

/-- When `C : Type u` with `[Category.{v} C]` is locally finitely presentable relative to `v`, `C`
is complete (`HasLimits C`). -/
theorem hasLimits_of_isLocallyFinitelyPresentable (C : Type u) [Category.{v} C]
    [IsLocallyFinitelyPresentable.{v} C] : HasLimits C :=
  hasLimitsOfSize_of_isLocallyFinitelyPresentable C

/-- Any `{w, w}`-limit-preserving `w`-accessible functor from a `{w, w}`-complete `w`-accessible
category `D` to a `w`-accessible category `C` admits a left adjoint. -/
theorem isRightAdjoint_of_hasLimitsOfSize_of_isAccessible
    {D : Type u'} [Category.{v'} D] {C : Type u} [Category.{v} C]
    [IsAccessibleCategory.{w} D] [HasLimitsOfSize.{w, w} D] [IsAccessibleCategory.{w} C]
    (G : D ⥤ C) [PreservesLimitsOfSize.{w, w} G] [G.IsAccessible.{w}] : G.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition G
    (SolutionSetCondition.of_isCardinalAccessible G)

/-- **Cocompleteness of Complete Accessible Categories**: if `C` is `κ`-accessible (`κ :
Cardinal.{w}` regular) and admits all `{w, w}`-limits, then `C` admits all `{w, w}`-colimits. -/
theorem hasColimitsOfSize_of_isCardinalAccessibleCategory_of_hasLimitsOfSize
    (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} C κ] [HasLimitsOfSize.{w, w} C] :
    HasColimitsOfSize.{w, w} C := by
  have _ : IsAccessibleCategory.{w} C := ⟨κ, inferInstance, inferInstance⟩
  have _ : (presentableRestrictedYoneda C κ).IsRightAdjoint :=
    isRightAdjoint_of_hasLimitsOfSize_of_isAccessible (presentableRestrictedYoneda C κ)
  let _ : Reflective (presentableRestrictedYoneda C κ) :=
    { L := (presentableRestrictedYoneda C κ).leftAdjoint
      adj := Adjunction.ofIsRightAdjoint (presentableRestrictedYoneda C κ) }
  exact hasColimits_of_reflective (presentableRestrictedYoneda C κ)

/-- Every `{w, w}`-complete `κ`-accessible category `C` (`κ : Cardinal.{w}` regular) is locally
`κ`-presentable. -/
theorem isCardinalLocallyPresentable_of_hasLimitsOfSize (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} C κ]
    [HasLimitsOfSize.{w, w} C] : IsCardinalLocallyPresentable.{w} C κ where
  toHasColimitsOfSize := hasColimitsOfSize_of_isCardinalAccessibleCategory_of_hasLimitsOfSize C κ

/-- Every `{w, w}`-complete finitely accessible category `C` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_of_hasLimitsOfSize (C : Type u) [Category.{v} C]
    [IsFinitelyAccessibleCategory.{w} C] [HasLimitsOfSize.{w, w} C] :
    IsLocallyFinitelyPresentable.{w} C :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  isCardinalLocallyPresentable_of_hasLimitsOfSize C Cardinal.aleph0.{w}

/-- Every `{w, w}`-complete `w`-accessible category `C` is locally presentable relative to `w`. -/
theorem isLocallyPresentable_of_hasLimitsOfSize (C : Type u) [Category.{v} C]
    [IsAccessibleCategory.{w} C] [HasLimitsOfSize.{w, w} C] : IsLocallyPresentable.{w} C := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} C
  exact ⟨κ, inferInstance, isCardinalLocallyPresentable_of_hasLimitsOfSize C κ⟩

/-- **Adámek–Rosický Adjoint Functor Theorem (`κ`-Accessible Form)**: every
`{w, w}`-limit-preserving `κ`-accessible functor `G : D ⥤ C` from a locally `κ`-presentable
category `D` to a `w`-accessible category `C` admits a left adjoint. -/
theorem isRightAdjoint_of_isCardinalAccessible {D : Type u'} [Category.{v'} D]
    {C : Type u} [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} D κ] [IsAccessibleCategory.{w} C]
    (G : D ⥤ C) [PreservesLimitsOfSize.{w, w} G] [G.IsCardinalAccessible κ] : G.IsRightAdjoint := by
  have _ : IsAccessibleCategory.{w} D := ⟨κ, inferInstance, inferInstance⟩
  have _ : HasLimitsOfSize.{w, w} D := IsCardinalLocallyPresentable.hasLimitsOfSize D κ
  have _ : G.IsAccessible.{w} := Functor.isAccessible_of_isCardinalAccessible G κ
  exact isRightAdjoint_of_hasLimitsOfSize_of_isAccessible G

/-- **Adámek–Rosický Adjoint Functor Theorem (General Accessible Form)**: every
`{w, w}`-limit-preserving `w`-accessible functor `G : D ⥤ C` from a locally `w`-presentable
category `D` to a `w`-accessible category `C` admits a left adjoint. -/
theorem isRightAdjoint_of_isAccessible {D : Type u'} [Category.{v'} D] {C : Type u} [Category.{v} C]
    [IsLocallyPresentable.{w} D] [IsAccessibleCategory.{w} C]
    (G : D ⥤ C) [PreservesLimitsOfSize.{w, w} G] [G.IsAccessible.{w}] : G.IsRightAdjoint :=
  let _ := IsLocallyPresentable.hasLimitsOfSize.{w} D
  isRightAdjoint_of_hasLimitsOfSize_of_isAccessible G

/-- **Adámek–Rosický Adjoint Functor Theorem (Finitary Form)**: every `{w, w}`-limit-preserving
finitely accessible functor `G : D ⥤ C` from a locally finitely presentable category `D` to a
`w`-accessible category `C` admits a left adjoint. -/
theorem isRightAdjoint_of_isFinitelyAccessible {D : Type u'} [Category.{v'} D]
    {C : Type u} [Category.{v} C] [IsLocallyFinitelyPresentable.{w} D] [IsAccessibleCategory.{w} C]
    (G : D ⥤ C) [PreservesLimitsOfSize.{w, w} G] [G.IsFinitelyAccessible.{w}] : G.IsRightAdjoint :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  isRightAdjoint_of_isCardinalAccessible Cardinal.aleph0.{w} G

/-- Whenever `G : D ⥤ C` is a `κ`-accessible right adjoint, its chosen left adjoint `G.leftAdjoint`
preserves `κ`-presentable objects. -/
theorem preservesCardinalPresentable_leftAdjoint_of_isCardinalAccessible
    {D : Type u'} [Category.{v'} D] {C : Type u} [Category.{v} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (G : D ⥤ C) [G.IsRightAdjoint]
    [G.IsCardinalAccessible κ] : G.leftAdjoint.PreservesCardinalPresentable κ :=
  (Adjunction.ofIsRightAdjoint G).preservesCardinalPresentable κ

end CompletenessAndAdjoint

section FunctorAndFiniteDiagramCategories

/-- Unconditional local `κ`-presentability of `Jᵒᵖ ⥤ B` for `w`-small `J` and locally
`κ`-presentable `B` (requiring no pullback assumption on `B`). -/
theorem isCardinalLocallyPresentable_presheaf_of_small {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} B κ]
    (J : Type w) [SmallCategory J] : IsCardinalLocallyPresentable.{w} (Jᵒᵖ ⥤ B) κ :=
  let _ := hasPullbacks_of_isCardinalLocallyPresentable B κ; inferInstance

/-- Unconditional local `κ`-presentability of `J ⥤ B` for `w`-small `J` and locally
`κ`-presentable `B` (requiring no pullback assumption on `B`). -/
theorem isCardinalLocallyPresentable_functor_of_small {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} B κ]
    (J : Type w) [SmallCategory J] : IsCardinalLocallyPresentable.{w} (J ⥤ B) κ :=
  let _ := hasPullbacks_of_isCardinalLocallyPresentable B κ
  Presheaf.instIsCardinalLocallyPresentableFunctorOfHasPullbacksOfEssentiallySmall κ J

/-- Unconditional local presentability of `J ⥤ B` for `w`-small `J` and locally `w`-presentable
`B`. -/
theorem isLocallyPresentable_functor_of_small {B : Type u} [Category.{v} B]
    [IsLocallyPresentable.{w} B] (J : Type w) [SmallCategory J] :
    IsLocallyPresentable.{w} (J ⥤ B) :=
  let _ := hasPullbacks_of_isLocallyPresentable.{w} B
  Presheaf.instIsLocallyPresentableFunctorOfHasPullbacksOfEssentiallySmall J

/-- Unconditional local finite presentability of `J ⥤ B` for `w`-small `J` and locally finitely
presentable `B`. -/
theorem isLocallyFinitelyPresentable_functor_of_small {B : Type u} [Category.{v} B]
    [IsLocallyFinitelyPresentable.{w} B] (J : Type w) [SmallCategory J] :
    IsLocallyFinitelyPresentable.{w} (J ⥤ B) :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  isCardinalLocallyPresentable_functor_of_small Cardinal.aleph0.{w} J

/-- Unconditional local `κ`-presentability of `J ⥤ B` for essentially `w`-small `J` and locally
`κ`-presentable `B`. -/
theorem isCardinalLocallyPresentable_functor_of_essentiallySmall {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} B κ]
    (J : Type u') [Category.{v'} J] [EssentiallySmall.{w} J] :
    IsCardinalLocallyPresentable.{w} (J ⥤ B) κ := by
  have _ := isCardinalLocallyPresentable_functor_of_small (B := B) κ (SmallModel.{w} J)
  exact ((equivSmallModel.{w} J).symm.congrLeft (E := B)).isCardinalLocallyPresentable κ

/-- Unconditional local finite presentability of `J ⥤ B` for essentially `w`-small `J` and locally
finitely presentable `B`. -/
theorem isLocallyFinitelyPresentable_functor_of_essentiallySmall {B : Type u} [Category.{v} B]
    [IsLocallyFinitelyPresentable.{w} B] (J : Type u') [Category.{v'} J] [EssentiallySmall.{w} J] :
    IsLocallyFinitelyPresentable.{w} (J ⥤ B) :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  isCardinalLocallyPresentable_functor_of_essentiallySmall Cardinal.aleph0.{w} J

/-- For any locally `κ`-presentable category `B`, `Arrow B` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable_arrow {B : Type u} [Category.{v} B] (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} B κ] :
    IsCardinalLocallyPresentable.{w} (Arrow B) κ where
  toHasColimitsOfSize := ⟨fun _ _ ↦ inferInstance⟩

/-- For any locally finitely presentable category `B`, `Arrow B` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_arrow {B : Type u} [Category.{v} B]
    [IsLocallyFinitelyPresentable.{w} B] : IsLocallyFinitelyPresentable.{w} (Arrow B) :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  isCardinalLocallyPresentable_arrow Cardinal.aleph0.{w}

/-- For any locally `w`-presentable category `B`, `Arrow B` is locally `w`-presentable. -/
theorem isLocallyPresentable_arrow {B : Type u} [Category.{v} B] [IsLocallyPresentable.{w} B] :
    IsLocallyPresentable.{w} (Arrow B) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} B
  exact ⟨κ, inferInstance, isCardinalLocallyPresentable_arrow κ⟩

/-- In any `κ`-accessible category `B`, an arrow `f : Arrow B` is `κ`-presentable in `Arrow B` if
and only if both `f.left` and `f.right` are `κ`-presentable in `B`. -/
theorem Arrow.isCardinalPresentable_iff {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory.{w} B κ]
    (f : Arrow B) :
    IsCardinalPresentable.{w} f κ ↔
      IsCardinalPresentable.{w} f.left κ ∧ IsCardinalPresentable.{w} f.right κ :=
  Comma.isCardinalPresentable_iff κ f

/-- In any finitely accessible category `B`, an arrow `f : Arrow B` is finitely presentable in
`Arrow B` if and only if both `f.left` and `f.right` are finitely presentable in `B`. -/
theorem Arrow.isFinitelyPresentable_iff {B : Type u} [Category.{v} B]
    [IsFinitelyAccessibleCategory.{w} B] (f : Arrow B) :
    IsFinitelyPresentable.{w} f ↔
      IsFinitelyPresentable.{w} f.left ∧ IsFinitelyPresentable.{w} f.right := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact Arrow.isCardinalPresentable_iff Cardinal.aleph0.{w} f

/-- Canonical equivalence of categories between
`(isCardinalPresentable (Arrow B) κ).FullSubcategory` and
`Arrow (isCardinalPresentable B κ).FullSubcategory` for any `κ`-accessible category `B`. -/
@[expose, simps!]
noncomputable def isCardinalPresentableArrowEquiv
    (B : Type u) [Category.{v} B] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalAccessibleCategory.{w} B κ] :
    (isCardinalPresentable (Arrow B) κ).FullSubcategory ≌
      Arrow (isCardinalPresentable B κ).FullSubcategory where
  functor :=
    { obj f :=
        Arrow.mk
          (X := ⟨f.obj.left, ((Arrow.isCardinalPresentable_iff κ f.obj).1 f.property).1⟩)
          (Y := ⟨f.obj.right, ((Arrow.isCardinalPresentable_iff κ f.obj).1 f.property).2⟩)
          (ObjectProperty.homMk f.obj.hom)
      map φ :=
        Arrow.homMk
          (ObjectProperty.homMk φ.hom.left)
          (ObjectProperty.homMk φ.hom.right)
          (by ext; exact Arrow.w φ.hom)
      map_id _ := by ext <;> rfl
      map_comp _ _ := by ext <;> rfl }
  inverse :=
    { obj g :=
        ⟨Arrow.mk g.hom.hom,
          (Arrow.isCardinalPresentable_iff κ _).2 ⟨g.left.property, g.right.property⟩⟩
      map ψ :=
        ObjectProperty.homMk
          (Arrow.homMk ψ.left.hom ψ.right.hom (congrArg InducedCategory.Hom.hom (Arrow.w ψ)))
      map_id _ := by ext <;> rfl
      map_comp _ _ := by ext <;> rfl }
  unitIso :=
    NatIso.ofComponents
      (fun f ↦
        (isCardinalPresentable (Arrow B) κ).isoMk
          (Arrow.isoMk (Iso.refl f.obj.left) (Iso.refl f.obj.right) (by simp)))
      (fun _ ↦ by ext <;> simp)
  counitIso :=
    NatIso.ofComponents
      (fun g ↦ Arrow.isoMk ((isCardinalPresentable B κ).isoMk (Iso.refl g.left.obj))
        ((isCardinalPresentable B κ).isoMk (Iso.refl g.right.obj)) (by ext; simp))
      (fun _ ↦ by ext <;> simp)
  functor_unitIso_comp f := by
    ext <;> simp

/-- Canonical equivalence of categories between `(ObjectProperty.isFinitelyPresentable.{w}
(Arrow B)).FullSubcategory` and `Arrow (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory`
for any finitely accessible (in particular, any locally finitely presentable) category `B`. -/
@[expose, simps!]
noncomputable def isFinitelyPresentableArrowEquiv
    (B : Type u) [Category.{v} B] [IsFinitelyAccessibleCategory.{w} B] :
    (ObjectProperty.isFinitelyPresentable.{w} (Arrow B)).FullSubcategory ≌
      Arrow (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  isCardinalPresentableArrowEquiv B Cardinal.aleph0.{w}

/-- If `D` satisfies `HasCardinalLT (Arrow D) κ` and `B` is locally `κ`-presentable, then the
functor category `D ⥤ B` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable_functor_of_hasCardinalLT_arrow
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} B κ]
    (hArr : HasCardinalLT (Arrow D) κ) :
    IsCardinalLocallyPresentable.{w} (D ⥤ B) κ := by
  have _ : Small.{w} (Arrow D) := hArr.small
  have _ : Small.{w} D := small_of_small_arrow D
  have _ : LocallySmall.{w} D := locallySmall_of_small_arrow D
  have _ : EssentiallySmall.{w} D := essentiallySmall_of_small_of_locallySmall D
  exact isCardinalLocallyPresentable_functor_of_essentiallySmall κ D

/-- For any finite category `D` (`[SmallCategory D] [FinCategory D]`) and locally finitely
presentable category `B`, the functor category `D ⥤ B` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_functor_of_finCategory
    (D : Type u') [SmallCategory D] [FinCategory D]
    (B : Type u) [Category.{v} B] [IsLocallyFinitelyPresentable.{w} B] :
    IsLocallyFinitelyPresentable.{w} (D ⥤ B) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hArr : HasCardinalLT (Arrow D) Cardinal.aleph0.{w} :=
    (hasCardinalLT_aleph0_iff (Arrow D)).2 inferInstance
  exact isCardinalLocallyPresentable_functor_of_hasCardinalLT_arrow Cardinal.aleph0.{w} hArr

section RightKanEvalAux

private noncomputable abbrev rightKanEvalFunctor
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B]
    (d₀ : D) [∀ d : D, HasProductsOfShape (d ⟶ d₀) B] : B ⥤ (D ⥤ B) where
  obj Y :=
    { obj d := ∏ᶜ fun _ : d ⟶ d₀ ↦ Y
      map {_ _} α := Pi.lift fun g ↦ Pi.π (fun _ ↦ Y) (α ≫ g)
      map_id _ := by ext; simp
      map_comp _ _ := by ext; simp }
  map u :=
    { app d := Limits.Pi.map fun _ ↦ u
      naturality _ _ _ := by ext; simp }
  map_id _ := by ext d g; simp
  map_comp _ _ := by ext d g; simp

private noncomputable def evalRightKanEquiv
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B]
    (d₀ : D) [∀ d : D, HasProductsOfShape (d ⟶ d₀) B]
    (E : D ⥤ B) (Y : B) :
    (E.obj d₀ ⟶ Y) ≃ (E ⟶ (rightKanEvalFunctor d₀).obj Y) where
  toFun f :=
    { app d := Pi.lift fun g : d ⟶ d₀ ↦ E.map g ≫ f
      naturality _ _ _ := by dsimp [rightKanEvalFunctor]; ext; simp }
  invFun η := η.app d₀ ≫ Pi.π (fun _ : d₀ ⟶ d₀ ↦ Y) (𝟙 d₀)
  left_inv f := by simp
  right_inv η := by ext d g; dsimp [rightKanEvalFunctor]; simp

private noncomputable def evalRightKanAdjunction
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B]
    (d₀ : D) [∀ d : D, HasProductsOfShape (d ⟶ d₀) B] :
    (evaluation D B).obj d₀ ⊣ rightKanEvalFunctor d₀ :=
  Adjunction.mkOfHomEquiv
    { homEquiv E Y := evalRightKanEquiv d₀ E Y
      homEquiv_naturality_left_symm _ _ := by dsimp [evalRightKanEquiv]; simp
      homEquiv_naturality_right _ _ := by ext d g; dsimp [evalRightKanEquiv]; simp }

private noncomputable def powerShrinkCoyonedaCone
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B] [LocallySmall.{w} B]
    (d₀ d : D) [∀ x : D, HasProductsOfShape (x ⟶ d₀) B] (K : B) :
    Cone ((Functor.const (Discrete (d ⟶ d₀))).obj (shrinkCoyoneda.{w}.obj (op K))) where
  pt := (rightKanEvalFunctor d₀ ⋙ (evaluation D B).obj d) ⋙ shrinkCoyoneda.{w}.obj (op K)
  π :=
    { app g :=
        { app Y := (shrinkCoyoneda.{w}.obj (op K)).map (Pi.π (fun _ : d ⟶ d₀ ↦ Y) g.as)
          naturality X₁ X₂ u := by
            change (shrinkCoyoneda.{w}.obj (op K)).map (Limits.Pi.map fun _ ↦ u) ≫
                (shrinkCoyoneda.{w}.obj (op K)).map (Pi.π (fun _ : d ⟶ d₀ ↦ X₂) g.as) =
              (shrinkCoyoneda.{w}.obj (op K)).map (Pi.π (fun _ : d ⟶ d₀ ↦ X₁) g.as) ≫
                (shrinkCoyoneda.{w}.obj (op K)).map u
            rw [← Functor.map_comp, ← Functor.map_comp, Limits.Pi.map_π] }
      naturality g₁ g₂ h := by
        cases g₁
        cases g₂
        obtain rfl : _ = _ := Discrete.eq_of_hom h
        dsimp
        rw [Category.id_comp, Category.comp_id] }

private noncomputable def isLimitPowerShrinkCoyonedaCone
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B] [LocallySmall.{w} B]
    (d₀ d : D) [∀ x : D, HasProductsOfShape (x ⟶ d₀) B] (K : B) :
    IsLimit (powerShrinkCoyonedaCone.{w} d₀ d K) := by
  refine evaluationJointlyReflectsLimits _ fun Y ↦ ?_
  have _ : PreservesLimitsOfSize.{0, v'} (shrinkCoyoneda.{w}.obj (op K)) := by
    have _ : PreservesLimitsOfSize
        (shrinkCoyoneda.{w}.obj (op K) ⋙ uliftFunctor.{v, w}) :=
      preservesLimits_of_natIso
        (shrinkCoyonedaObjCompUliftFunctorIso.{w} (op K)).symm
    exact preservesLimits_of_reflects_of_preserves _ uliftFunctor.{v, w}
  let hcY :=
    isLimitOfPreserves (shrinkCoyoneda.{w}.obj (op K))
      (limit.isLimit (Discrete.functor fun _ : d ⟶ d₀ ↦ Y))
  let c₂ := ((evaluation B (Type w)).obj Y).mapCone (powerShrinkCoyonedaCone.{w} d₀ d K)
  let eDiag :
      Discrete.functor (fun _ : d ⟶ d₀ ↦ Y) ⋙ shrinkCoyoneda.{w}.obj (op K) ≅
        (Functor.const (Discrete (d ⟶ d₀))).obj (shrinkCoyoneda.{w}.obj (op K)) ⋙
          (evaluation B (Type w)).obj Y :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {g₁ g₂} h ↦ by
      cases g₁
      cases g₂
      obtain rfl : _ = _ := Discrete.eq_of_hom h
      simp
  exact (IsLimit.equivOfNatIsoOfIso eDiag _ c₂
    (Cone.ext (Iso.refl _) fun g ↦ by
      dsimp [c₂, eDiag, powerShrinkCoyonedaCone, rightKanEvalFunctor]
      simp)) hcY

private lemma isCardinalAccessible_rightKanEvalFunctor
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} B κ]
    (hArr : HasCardinalLT (Arrow D) κ) (d₀ : D)
    [∀ d : D, HasProductsOfShape (d ⟶ d₀) B] :
    (rightKanEvalFunctor d₀ : B ⥤ D ⥤ B).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ :=
    preservesColimitsOfShape_of_evaluation _ J fun d ↦
      ⟨fun {H} ↦ ⟨fun {c} hc ↦ by
        rw [isColimit_iff_forall_isCardinalPresentable κ]
        intro K _
        have hHom : HasCardinalLT (d ⟶ d₀) κ :=
          hArr.of_injective (fun f ↦ Arrow.mk f) fun f₁ f₂ hf ↦ by
            change (Arrow.mk f₁).hom = (Arrow.mk f₂).hom
            congr
        have _ : Small.{w} (d ⟶ d₀) := hHom.small
        have _ : HasLimitsOfShape (Discrete (d ⟶ d₀)) (Type w) :=
          hasLimitsOfShape_of_equivalence
            (Discrete.equivalence (equivShrink.{w} (d ⟶ d₀)).symm)
        have hArrDisc : HasCardinalLT (Arrow (Discrete (d ⟶ d₀))) κ :=
          (hasCardinalLT_arrow_discrete_iff κ).2 hHom
        have hShrAcc : (shrinkCoyoneda.{w}.obj (op K)).IsCardinalAccessible κ :=
          { preservesColimitOfShape := fun L _ _ ↦ by
              have _ : PreservesColimitsOfShape L (coyoneda.obj (op K)) :=
                preservesColimitsOfShape_of_isCardinalPresentable K κ L
              have _ : PreservesColimitsOfShape L
                  (shrinkCoyoneda.{w}.obj (op K) ⋙ uliftFunctor.{v, w}) :=
                preservesColimitsOfShape_of_natIso
                  (shrinkCoyonedaObjCompUliftFunctorIso.{w} (op K)).symm
              exact preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{v, w} }
        have hConstAcc (k : Discrete (d ⟶ d₀)) :
            (((Functor.const (Discrete (d ⟶ d₀))).obj
              (shrinkCoyoneda.{w}.obj (op K))).obj k).IsCardinalAccessible κ := hShrAcc
        let Pd : B ⥤ B := rightKanEvalFunctor d₀ ⋙ (evaluation D B).obj d
        have hPdShr : (Pd ⋙ shrinkCoyoneda.{w}.obj (op K)).IsCardinalAccessible κ :=
          Functor.isCardinalAccessible_of_isLimit
            (powerShrinkCoyonedaCone.{w} d₀ d K)
            (isLimitPowerShrinkCoyonedaCone.{w} d₀ d K) κ hArrDisc
        have _ : PreservesColimitsOfShape J (Pd ⋙ shrinkCoyoneda.{w}.obj (op K)) :=
          Functor.preservesColimitsOfShape_of_isCardinalAccessible
            (Pd ⋙ shrinkCoyoneda.{w}.obj (op K)) κ J
        have _ : PreservesColimitsOfShape J
            (Pd ⋙ coyoneda.obj (op K) ⋙ uliftFunctor.{w, v}) :=
          preservesColimitsOfShape_of_natIso
            (Functor.associator Pd (shrinkCoyoneda.{w}.obj (op K)) uliftFunctor.{v, w} ≪≫
              Functor.isoWhiskerLeft Pd
                (shrinkCoyonedaObjCompUliftFunctorIso.{w} (op K)))
        have _ : PreservesColimitsOfShape J ((Pd ⋙ coyoneda.obj (op K)) ⋙ uliftFunctor.{w, v}) :=
          preservesColimitsOfShape_of_natIso (Functor.associator _ _ _).symm
        have _ : PreservesColimitsOfShape J (Pd ⋙ coyoneda.obj (op K)) :=
          preservesColimitsOfShape_of_reflects_of_preserves _ uliftFunctor.{w, v}
        exact ⟨isColimitOfPreserves (Pd ⋙ coyoneda.obj (op K)) hc⟩⟩⟩

private lemma isCardinalPresentable_functor_of_forall
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredColimits.{w} B κ]
    (hArr : HasCardinalLT (Arrow D) κ) (F : D ⥤ B)
    (hF : ∀ d : D, IsCardinalPresentable.{w} (F.obj d) κ) :
    IsCardinalPresentable.{w} F κ := by
  have hD : HasCardinalLT D κ := hasCardinalLT_of_hasCardinalLT_arrow hArr
  refine IsCardinalPresentable.mk fun J _ _ G c hc ↦ ?_
  have _ : HasColimitsOfShape J B := HasCardinalFilteredColimits.hasColimitsOfShape B κ J
  have hc_eval (d : D) : IsColimit (((evaluation D B).obj d).mapCocone c) :=
    isColimitOfPreserves ((evaluation D B).obj d) hc
  refine ⟨fun g ↦ ?_, fun j f₁ f₂ hf ↦ ?_⟩
  · have h₀ (d : D) :
        ∃ (j : J) (p : F.obj d ⟶ (G.obj j).obj d), p ≫ (c.ι.app j).app d = g.app d := by
      have _ := hF d
      exact IsCardinalPresentable.exists_hom_of_isColimit κ (hc_eval d) (g.app d)
    choose j₀ p₀ hp₀ using h₀
    let j₁ : J := IsCardinalFiltered.max j₀ hD
    let p₁ (d : D) : F.obj d ⟶ (G.obj j₁).obj d :=
      p₀ d ≫ (G.map (IsCardinalFiltered.toMax j₀ hD d)).app d
    have hp₁ (d : D) : p₁ d ≫ (c.ι.app j₁).app d = g.app d := by
      dsimp [p₁]
      rw [Category.assoc, ← NatTrans.comp_app, c.w, hp₀]
    have hEq (a : Arrow D) :
        ∃ (j₂ : J) (u : j₁ ⟶ j₂),
          (F.map a.hom ≫ p₁ a.right) ≫ (G.map u).app a.right =
            (p₁ a.left ≫ (G.obj j₁).map a.hom) ≫ (G.map u).app a.right := by
      have _ := hF a.left
      exact IsCardinalPresentable.exists_eq_of_isColimit' κ (hc_eval a.right)
        (F.map a.hom ≫ p₁ a.right) (p₁ a.left ≫ (G.obj j₁).map a.hom) (by
          have hnat := (c.ι.app j₁).naturality a.hom
          dsimp at hnat ⊢
          rw [Category.assoc, hp₁, g.naturality, Category.assoc, hnat, ← Category.assoc, hp₁])
    choose j₂ u hu using hEq
    obtain ⟨j₃, v, w, hvw⟩ := IsCardinalFiltered.wideSpan u hArr
    refine ⟨j₃,
      { app d := p₁ d ≫ (G.map w).app d
        naturality d d' φ := by
          have hw : w = u (Arrow.mk φ) ≫ v (Arrow.mk φ) := (hvw (Arrow.mk φ)).symm
          rw [hw, G.map_comp]
          dsimp
          have hua := hu (Arrow.mk φ)
          dsimp at hua
          rw [← Category.assoc, ← Category.assoc, hua]
          simp only [Category.assoc, NatTrans.naturality] }, ?_⟩
    ext d
    dsimp
    rw [Category.assoc, ← NatTrans.comp_app, c.w, hp₁]
  · have hEq (d : D) :
        ∃ (k : J) (u : j ⟶ k),
          f₁.app d ≫ (G.map u).app d = f₂.app d ≫ (G.map u).app d := by
      have _ := hF d
      exact IsCardinalPresentable.exists_eq_of_isColimit' κ (hc_eval d) (f₁.app d) (f₂.app d)
        (congr_app hf d)
    choose k u hu using hEq
    obtain ⟨j', v, a, hva⟩ := IsCardinalFiltered.wideSpan u hD
    refine ⟨j', a, ?_⟩
    ext d
    have ha : a = u d ≫ v d := (hva d).symm
    dsimp
    rw [ha, G.map_comp, NatTrans.comp_app, ← Category.assoc, ← Category.assoc, hu d]

end RightKanEvalAux

/-- **Objectwise `κ`-Presentability on Small Diagrams**: if `D` satisfies
`HasCardinalLT (Arrow D) κ` and `B` is locally `κ`-presentable, then a functor `F : D ⥤ B` is
`κ`-presentable in `D ⥤ B` if and only if `F.obj d` is `κ`-presentable in `B` for every `d : D`. -/
theorem isCardinalPresentable_functor_iff_of_hasCardinalLT_arrow
    {D : Type u'} [Category.{v'} D] {B : Type u} [Category.{v} B]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable.{w} B κ]
    (hArr : HasCardinalLT (Arrow D) κ) (F : D ⥤ B) :
    IsCardinalPresentable.{w} F κ ↔ ∀ d : D, IsCardinalPresentable.{w} (F.obj d) κ := by
  refine ⟨fun _ d₀ ↦ ?_, isCardinalPresentable_functor_of_forall κ hArr F⟩
  have _ : HasLimitsOfSize.{w, w} B := IsCardinalLocallyPresentable.hasLimitsOfSize B κ
  have hProd (d : D) : HasProductsOfShape (d ⟶ d₀) B := by
    have hHom : HasCardinalLT (d ⟶ d₀) κ :=
      hArr.of_injective (fun f ↦ Arrow.mk f) fun f₁ f₂ hf ↦ by
        change (Arrow.mk f₁).hom = (Arrow.mk f₂).hom
        congr
    have _ : Small.{w} (d ⟶ d₀) := hHom.small
    exact hasLimitsOfShape_of_equivalence
      (Discrete.equivalence (equivShrink.{w} (d ⟶ d₀)).symm)
  have _ : (rightKanEvalFunctor d₀ : B ⥤ D ⥤ B).IsCardinalAccessible κ :=
    isCardinalAccessible_rightKanEvalFunctor κ hArr d₀
  exact (evalRightKanAdjunction (B := B) d₀).isCardinalPresentable_leftAdjoint_obj κ F

/-- **Objectwise Finite Presentability on Finite Diagram Categories**: for any finite category `D`
(`[SmallCategory D] [FinCategory D]`) and locally finitely presentable category `B`, a functor
`F : D ⥤ B` is finitely presentable in `D ⥤ B` if and only if `F.obj d` is finitely presentable in
`B` for every `d : D`. -/
theorem isFinitelyPresentable_functor_iff
    {D : Type u'} [SmallCategory D] [FinCategory D]
    {B : Type u} [Category.{v} B] [IsLocallyFinitelyPresentable.{w} B]
    (F : D ⥤ B) :
    IsFinitelyPresentable.{w} F ↔ ∀ d : D, IsFinitelyPresentable.{w} (F.obj d) := by
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have hArr : HasCardinalLT (Arrow D) Cardinal.aleph0.{w} :=
    (hasCardinalLT_aleph0_iff (Arrow D)).2 inferInstance
  exact isCardinalPresentable_functor_iff_of_hasCardinalLT_arrow Cardinal.aleph0.{w} hArr F

/-- Canonical equivalence of categories between
`(isCardinalPresentable (D ⥤ B) κ).FullSubcategory` and
`D ⥤ (isCardinalPresentable B κ).FullSubcategory` whenever `HasCardinalLT (Arrow D) κ` and `B` is
locally `κ`-presentable. -/
@[expose, simps!]
noncomputable def isCardinalPresentableFunctorEquiv
    (D : Type u') [Category.{v'} D]
    (B : Type u) [Category.{v} B] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable.{w} B κ] (hArr : HasCardinalLT (Arrow D) κ) :
    (isCardinalPresentable (D ⥤ B) κ).FullSubcategory ≌
      (D ⥤ (isCardinalPresentable B κ).FullSubcategory) where
  functor :=
    { obj F :=
        (isCardinalPresentable B κ).lift F.obj
          fun d ↦ (isCardinalPresentable_functor_iff_of_hasCardinalLT_arrow κ hArr F.obj).1
            F.property d
      map η :=
        { app d := ObjectProperty.homMk (η.hom.app d)
          naturality _ _ f := by ext; exact η.hom.naturality f }
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  inverse :=
    { obj G :=
        ⟨G ⋙ (isCardinalPresentable B κ).ι,
          (isCardinalPresentable_functor_iff_of_hasCardinalLT_arrow κ hArr _).2
            fun d ↦ (G.obj d).property⟩
      map θ := ObjectProperty.homMk (Functor.whiskerRight θ (isCardinalPresentable B κ).ι)
      map_id _ := by ext; rfl
      map_comp _ _ := by ext; rfl }
  unitIso :=
    NatIso.ofComponents
      (fun F ↦ (isCardinalPresentable (D ⥤ B) κ).isoMk (Iso.refl F.obj))
      (fun _ ↦ by ext; dsimp; simp)
  counitIso :=
    NatIso.ofComponents
      (fun G ↦
        NatIso.ofComponents
          (fun d ↦ (isCardinalPresentable B κ).isoMk (Iso.refl (G.obj d).obj))
          (fun _ ↦ by ext; dsimp; simp))
      (fun _ ↦ by ext; dsimp; simp)
  functor_unitIso_comp _ := by
    ext
    exact Category.id_comp _

/-- Canonical equivalence of categories between
`(ObjectProperty.isFinitelyPresentable.{w} (D ⥤ B)).FullSubcategory` and
`D ⥤ (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory` for any finite category `D` and
locally finitely presentable category `B`. -/
@[expose, simps!]
noncomputable def isFinitelyPresentableFunctorEquiv
    (D : Type u') [SmallCategory D] [FinCategory D]
    (B : Type u) [Category.{v} B] [IsLocallyFinitelyPresentable.{w} B] :
    (ObjectProperty.isFinitelyPresentable.{w} (D ⥤ B)).FullSubcategory ≌
      (D ⥤ (ObjectProperty.isFinitelyPresentable.{w} B).FullSubcategory) :=
  let _ : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  isCardinalPresentableFunctorEquiv D B Cardinal.aleph0.{w}
    ((hasCardinalLT_aleph0_iff (Arrow D)).2 inferInstance)

end FunctorAndFiniteDiagramCategories

section Witnesses

/-- Nontriviality witness for the arrow category `Arrow (Type u)` (in particular
`Arrow (Type 0)`). -/
theorem nontrivial_arrow_type : Nontrivial (Arrow (Type u)) :=
  ⟨Arrow.mk (𝟙 PEmpty.{u + 1}), Arrow.mk (𝟙 PUnit.{u + 1}), fun h ↦ by
    have hL : PEmpty.{u + 1} = PUnit.{u + 1} := congrArg Comma.left h
    exact PEmpty.elim (hL.symm ▸ PUnit.unit)⟩

/-- Positive witness: Boolean negation `Arrow.mk (↾Bool.not : Bool ⟶ Bool)` is finitely presentable
in `Arrow (Type 0)`. -/
theorem isFinitelyPresentable_arrow_bool_not :
    IsFinitelyPresentable.{0} (Arrow.mk (↾Bool.not : Bool ⟶ Bool)) := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  rw [Arrow.isFinitelyPresentable_iff]
  have hBool : IsFinitelyPresentable.{0} Bool :=
    (Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).2
      ((hasCardinalLT_aleph0_iff Bool).2 inferInstance)
  exact ⟨hBool, hBool⟩

/-- Negative witness: the successor arrow `Arrow.mk (↾Nat.succ : ℕ ⟶ ℕ)` is not finitely
presentable in `Arrow (Type 0)`. -/
theorem not_isFinitelyPresentable_arrow_nat_succ :
    ¬ IsFinitelyPresentable.{0} (Arrow.mk (↾Nat.succ : ℕ ⟶ ℕ)) := by
  let _ : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  rw [Arrow.isFinitelyPresentable_iff]
  rintro ⟨hLeft, _⟩
  have hNat : Finite ℕ :=
    (hasCardinalLT_aleph0_iff ℕ).1 ((Types.isCardinalPresentable_iff Cardinal.aleph0.{0}).1 hLeft)
  exact Infinite.not_finite hNat

/-- Non-vacuity and non-tautology witness on `[Nontrivial (Arrow (Type 0))]`: both finitely
presentable and non-finitely-presentable arrows exist in `Arrow (Type 0)`. -/
theorem exists_isFinitelyPresentable_and_not_isFinitelyPresentable_arrow_type :
    (∃ f : Arrow (Type 0), IsFinitelyPresentable.{0} f) ∧
      (∃ f : Arrow (Type 0), ¬ IsFinitelyPresentable.{0} f) :=
  ⟨⟨_, isFinitelyPresentable_arrow_bool_not⟩,
    ⟨_, not_isFinitelyPresentable_arrow_nat_succ⟩⟩

end Witnesses

end CategoryTheory
