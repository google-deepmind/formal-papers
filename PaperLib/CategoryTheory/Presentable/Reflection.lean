module

public import PaperLib.CategoryTheory.Presentable.CardinalPure
public import Mathlib.CategoryTheory.Functor.KanExtension.DenseIff
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.IsClosedUnderCardinalFilteredColimits

import PaperLib.CategoryTheory.Presentable.Completeness
import PaperLib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.SolutionSetCondition
import Mathlib.CategoryTheory.Sums.Basic

/-!
# Presheaf Reflection, Completeness, and Reflection Principles for Locally Presentable Categories

We establish the Gabriel–Ulmer reflective presheaf embedding and small completeness of locally
presentable categories, characterize `κ`-accessibility of right adjoints via preservation of
`κ`-presentable objects by their left adjoints, develop small-limit closure and `κ`-pure subobject
closure for object properties, prove accessibility and reflectivity of pure-subobject-closed full
subcategories, formulate Vopěnka's Principle and Weak Vopěnka's Principle, prove `VP → WVP` and
reflectivity of arbitrary small-limit-closed full subcategories under `WVP`, and give concrete
separation and sharpness benchmarks on `Type u`.

## Main declarations

All declarations below lie in `namespace CategoryTheory`:
- `presentableSmallModel`, `gabrielUlmerEmbedding`, `instReflectiveGabrielUlmerEmbedding`,
  `exists_reflective_isCardinalAccessible_presheaf_embedding`
  (with small completeness proved in `PaperLib.CategoryTheory.Presentable.Completeness`).
- `Adjunction.preservesCardinalPresentable_leftAdjoint`,
  `Adjunction.isCardinalAccessible_rightAdjoint_of_preservesCardinalPresentable`,
  `Adjunction.isCardinalAccessible_rightAdjoint_iff_preservesCardinalPresentable`.
- `IsCardinalPure.of_le`, `ObjectProperty.IsClosedUnderLimitsOfSize`,
  `ObjectProperty.IsClosedUnderLimits`, `ObjectProperty.IsClosedUnderCardinalPure`,
  `ObjectProperty.isAccessibleCategory_of_isClosedUnderCardinalPure`,
  `Functor.isRightAdjoint_of_preservesLimits_of_isAccessible`.
- `ObjectProperty.reflectiveOfIsClosedUnderLimitsOfIsAccessibleCategory`,
  `ObjectProperty.isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isAccessibleCategory`,
  `ObjectProperty.reflectiveOfIsClosedUnderLimitsOfIsClosedUnderCardinalPure`,
  `ObjectProperty.isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderCardinalPure`,
  `ObjectProperty.reflectiveOfIsClosedUnderLimitsOfIsClosedUnderSubobjects`,
  `ObjectProperty.isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderSubobjects`,
  `ObjectProperty.reflectiveOfIsClosedUnderLimitsOfMono`,
  `ObjectProperty.isCardinalLocallyPresentable_of_isClosedUnderLimits_of_mono`.
- `VopenkaPrinciple`, `WeakVopenkaPrinciple`, `WeakVopenkaPrinciple.of_vopenkaPrinciple`,
  `ObjectProperty.reflectiveOfWeakVopenkaPrinciple`,
  `ObjectProperty.isCardinalLocallyPresentable_of_weakVopenkaPrinciple`,
  `ObjectProperty.reflectiveOfVopenkaPrinciple`,
  `ObjectProperty.isCardinalLocallyPresentable_of_vopenkaPrinciple`.
- `subsingletonObjectProperty`, `nonemptyObjectProperty`, `reflectiveSubsingletonObjectProperty`,
  `isLocallyFinitelyPresentable_subsingletonObjectProperty`,
  `isAccessibleCategory_nonemptyObjectProperty`,
  `not_isClosedUnderSubobjects_nonemptyObjectProperty`,
  `not_isClosedUnderEqualizers_nonemptyObjectProperty`,
  `not_isClosedUnderLimits_nonemptyObjectProperty`,
  `not_isRightAdjoint_nonemptyObjectProperty_ι`.

## References

* Chase Ford, Stefan Milius, Lutz Schröder, *Monads on Categories of Relational Structures*,
  arXiv:2107.03880 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory

open Limits Opposite

universe v₁ u₁ w v u v' u'

/-! ### Part 1: Gabriel–Ulmer Presheaf Reflection and Completeness -/

section GabrielUlmer

section Generator
variable (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [HasCardinalFilteredGenerator C κ]

/-- Chosen `w`-small model of `(isCardinalPresentable C κ).FullSubcategory`. -/
abbrev presentableSmallModel : Type w := SmallModel.{w} (isCardinalPresentable C κ).FullSubcategory

/-- Canonical fully faithful functor from `presentableSmallModel C κ` into `C`. -/
noncomputable abbrev presentableSmallModelInclusion : presentableSmallModel C κ ⥤ C :=
  (equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse ⋙
    (isCardinalPresentable C κ).ι

private instance instFullPresentableSmallModelInclusion :
    (presentableSmallModelInclusion C κ).Full :=
  ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).fullyFaithfulInverse.comp
    (isCardinalPresentable C κ).fullyFaithfulι).full

private instance instFaithfulPresentableSmallModelInclusion :
    (presentableSmallModelInclusion C κ).Faithful :=
  ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).fullyFaithfulInverse.comp
    (isCardinalPresentable C κ).fullyFaithfulι).faithful

variable {C} in
private instance instIsCardinalPresentablePresentableSmallModelInclusionObj
    (a : presentableSmallModel C κ) :
    IsCardinalPresentable ((presentableSmallModelInclusion C κ).obj a) κ :=
  ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse.obj a).property

/-- Gabriel–Ulmer restricted Yoneda functor `C ⥤ (presentableSmallModel C κ)ᵒᵖ ⥤ Type w`. -/
noncomputable abbrev gabrielUlmerEmbedding : C ⥤ (presentableSmallModel C κ)ᵒᵖ ⥤ Type w :=
  Presheaf.restrictedShrinkYoneda.{w} (presentableSmallModelInclusion C κ)

/-- `gabrielUlmerEmbedding C κ` is `κ`-accessible. -/
instance instIsCardinalAccessibleGabrielUlmerEmbedding :
    (gabrielUlmerEmbedding C κ).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ⟨evaluationJointlyReflectsColimits _ fun ⟨a⟩ ↦ ?_⟩⟩⟩
    let E : C ⥤ Type w :=
      gabrielUlmerEmbedding C κ ⋙ (evaluation (presentableSmallModel C κ)ᵒᵖ (Type w)).obj (op a)
    let eqv (Y : C) : (E ⋙ uliftFunctor.{v, w}).obj Y ≃
        (uliftCoyoneda.{w}.obj (op ((presentableSmallModelInclusion C κ).obj a))).obj Y :=
      Equiv.ulift.trans (shrinkYonedaObjObjEquiv.trans Equiv.ulift.symm)
    let iso : E ⋙ uliftFunctor.{v, w} ≅
        uliftCoyoneda.{w}.obj (op ((presentableSmallModelInclusion C κ).obj a)) :=
      NatIso.ofComponents (fun Y ↦ Equiv.toIso (eqv Y)) fun f ↦ by
        ext x; apply ULift.down_injective; obtain ⟨x⟩ := x
        dsimp [E, eqv]; exact shrinkYonedaObjObjEquiv_map_app x f
    have _ := Functor.preservesColimitsOfShape_of_isCardinalAccessible
      (uliftCoyoneda.{w}.obj (op ((presentableSmallModelInclusion C κ).obj a))) κ J
    have _ : PreservesColimitsOfShape J (E ⋙ uliftFunctor.{v, w}) :=
      preservesColimitsOfShape_of_natIso iso.symm
    have _ : PreservesColimitsOfShape J E :=
      preservesColimitsOfShape_of_reflects_of_preserves E uliftFunctor.{v, w}
    exact isColimitOfPreserves E hc
end Generator

private instance instHasPointwiseLeftKanExtensionShrinkYonedaSmall
    {A : Type w} [SmallCategory A] {C : Type u} [Category.{v} C] [HasColimitsOfSize.{w, w} C]
    (F : A ⥤ C) : (shrinkYoneda.{w} (C := A)).HasPointwiseLeftKanExtension F := fun P ↦ by
  have _ : HasColimit
      ((Functor.Elements.costructuredArrowShrinkYonedaEquivalence.{w} P).functor ⋙
        CostructuredArrow.proj shrinkYoneda.{w} P ⋙ F) :=
    inferInstanceAs (HasColimit ((Functor.Elements.π P).leftOp ⋙ F))
  exact hasColimit_of_equivalence_comp
    (Functor.Elements.costructuredArrowShrinkYonedaEquivalence.{w} P)

section FixedCardinal
variable (C : Type u) [Category.{v} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ]

/-- For any locally `κ`-presentable category `C`, `gabrielUlmerEmbedding C κ` is reflective. -/
noncomputable instance instReflectiveGabrielUlmerEmbedding :
    Reflective (gabrielUlmerEmbedding C κ) where
  L := shrinkYoneda.{w}.leftKanExtension (presentableSmallModelInclusion C κ)
  adj := Presheaf.restrictedShrinkYonedaAdjunction.{w}
    (shrinkYoneda.{w}.leftKanExtensionUnit (presentableSmallModelInclusion C κ))

/-- **Gabriel–Ulmer Presheaf Reflection Theorem**: every locally `κ`-presentable category `C`
(`κ : Cardinal.{w}` regular) embeds reflectively and `κ`-accessibly into `Aᵒᵖ ⥤ Type w`. -/
theorem exists_reflective_isCardinalAccessible_presheaf_embedding :
    ∃ (A : Type w) (_ : SmallCategory A) (R : C ⥤ Aᵒᵖ ⥤ Type w),
      Nonempty (Reflective R) ∧ R.IsCardinalAccessible κ :=
  ⟨presentableSmallModel C κ, inferInstance, gabrielUlmerEmbedding C κ, ⟨inferInstance⟩,
    inferInstance⟩

end FixedCardinal
end GabrielUlmer

/-! ### Part 2: Adjoint Presentability Criterion -/

namespace Adjunction
section PresentabilityCriterion
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (κ : Cardinal.{w}) [Fact κ.IsRegular]
include adj

/-- If `adj : F ⊣ G` has `κ`-accessible right adjoint `G`, then `F` preserves `κ`-presentable
objects. -/
theorem preservesCardinalPresentable_leftAdjoint [G.IsCardinalAccessible κ] :
    F.PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX := by
    rw [ObjectProperty.prop_inverseImage_iff, isCardinalPresentable_iff]
    rw [isCardinalPresentable_iff] at hX; exact adj.isCardinalPresentable_leftAdjoint_obj κ X

/-- **Adjoint Presentability Criterion (Reverse Direction)**: for `adj : F ⊣ G` out of a
`κ`-accessible category `C`, if `F` preserves `κ`-presentable objects, then `G` is
`κ`-accessible. -/
theorem isCardinalAccessible_rightAdjoint_of_preservesCardinalPresentable
    [IsCardinalAccessibleCategory C κ] [F.PreservesCardinalPresentable κ] :
    G.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have _ : HasColimitsOfShape J C := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    refine ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩
    let φ : colimit (K ⋙ G) ⟶ G.obj c.pt := colimit.desc (K ⋙ G) (G.mapCocone c)
    have hmono : Mono φ := by
      rw [IsCardinalAccessibleCategory.mono_iff κ]; intro X _ u₁ u₂ hu
      obtain ⟨j, h₁, h₂, rfl, rfl⟩ :=
        IsCardinalPresentable.exists_hom₂_of_isColimit κ (colimit.isColimit (K ⋙ G)) u₁ u₂
      have heqF : (adj.homEquiv X (K.obj j)).symm h₁ ≫ c.ι.app j =
          (adj.homEquiv X (K.obj j)).symm h₂ ≫ c.ι.app j :=
        (adj.homEquiv X c.pt).injective (by
          simpa [φ, Category.assoc, Adjunction.homEquiv_naturality_right] using hu)
      obtain ⟨j', α, hα⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hc _ _ heqF
      have hαG : h₁ ≫ G.map (K.map α) = h₂ ≫ G.map (K.map α) := by
        simpa [Adjunction.homEquiv_naturality_right] using congrArg (adj.homEquiv X (K.obj j')) hα
      calc
        h₁ ≫ colimit.ι (K ⋙ G) j = (h₁ ≫ G.map (K.map α)) ≫ colimit.ι (K ⋙ G) j' := by
          rw [Category.assoc]; exact congrArg (h₁ ≫ ·) (colimit.w (K ⋙ G) α).symm
        _ = (h₂ ≫ G.map (K.map α)) ≫ colimit.ι (K ⋙ G) j' := by rw [hαG]
        _ = h₂ ≫ colimit.ι (K ⋙ G) j := by
          rw [Category.assoc]; exact congrArg (h₂ ≫ ·) (colimit.w (K ⋙ G) α)
    have hiso : IsIso φ := by
      refine (isCardinalFilteredGenerator_isCardinalPresentable C κ).isStrongGenerator.isIso_of_mono
        φ fun X hX g ↦ ?_
      rw [isCardinalPresentable_iff] at hX
      obtain ⟨j, h', hh'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc
        ((adj.homEquiv X c.pt).symm g)
      refine ⟨adj.homEquiv X (K.obj j) h' ≫ colimit.ι (K ⋙ G) j, ?_⟩
      have hhG : adj.homEquiv X (K.obj j) h' ≫ G.map (c.ι.app j) = g := by
        simpa [Adjunction.homEquiv_naturality_right] using congrArg (adj.homEquiv X c.pt) hh'
      simpa [φ, Category.assoc] using hhG
    exact ⟨IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ G))
      (Cocone.ext (asIso φ) fun j ↦ colimit.ι_desc (G.mapCocone c) j)⟩

/-- **Adjoint Presentability Criterion**: for `adj : F ⊣ G` out of a `κ`-accessible category `C`,
`G.IsCardinalAccessible κ ↔ F.PreservesCardinalPresentable κ`. -/
theorem isCardinalAccessible_rightAdjoint_iff_preservesCardinalPresentable
    [IsCardinalAccessibleCategory C κ] :
    G.IsCardinalAccessible κ ↔ F.PreservesCardinalPresentable κ :=
  ⟨fun _ ↦ adj.preservesCardinalPresentable_leftAdjoint κ,
    fun _ ↦ adj.isCardinalAccessible_rightAdjoint_of_preservesCardinalPresentable κ⟩
end PresentabilityCriterion
end Adjunction

/-! ### Part 3: Small-Limit Closure, Pure-Subobject Closure, and Reflection Theorems -/

/-- Monotonicity of cardinal purity: if `κ ≤ μ`, every `μ`-pure morphism is `κ`-pure. -/
theorem IsCardinalPure.of_le {C : Type u} [Category.{v} C] {κ μ : Cardinal.{w}}
    [Fact κ.IsRegular] [Fact μ.IsRegular] (hκμ : κ ≤ μ) {X Y : C} (f : X ⟶ Y)
    [IsCardinalPure μ f] : IsCardinalPure κ f where
  exists_of_commSq {X' Y' _ _ _ _ _} sq :=
    have _ := isCardinalPresentable_of_le X' hκμ
    have _ := isCardinalPresentable_of_le Y' hκμ
    IsCardinalPure.exists_of_commSq μ sq

namespace ObjectProperty

section LimitsAndPureClosure
variable {C : Type u} [Category.{v} C]

/-- `P : ObjectProperty C` satisfies `P.IsClosedUnderLimitsOfSize.{v₁, u₁}` if it is closed under
limits of every shape `J : Type u₁` with `[Category.{v₁} J]`. -/
@[univ_out_params, pp_with_univ]
class IsClosedUnderLimitsOfSize (P : ObjectProperty C) : Prop where
  /-- Closure of `P` under limits of every `{v₁, u₁}`-sized shape `J`. -/
  isClosedUnderLimitsOfShape (J : Type u₁) [Category.{v₁} J] :
    P.IsClosedUnderLimitsOfShape J := by intros; infer_instance

theorem isClosedUnderLimitsOfSize_iff (P : ObjectProperty C) :
    P.IsClosedUnderLimitsOfSize.{v₁, u₁} ↔
      ∀ (J : Type u₁) [Category.{v₁} J], P.IsClosedUnderLimitsOfShape J :=
  ⟨fun h ↦ h.isClosedUnderLimitsOfShape, fun h ↦ ⟨h⟩⟩

/-- Closure of `P : ObjectProperty C` under all small limits relative to the hom universe `v`. -/
abbrev IsClosedUnderLimits (P : ObjectProperty C) : Prop := P.IsClosedUnderLimitsOfSize.{v, v}

/-- `P.IsClosedUnderLimitsOfSize.{v₁, u₁}` supplies `P.IsClosedUnderLimitsOfShape J`. -/
instance instIsClosedUnderLimitsOfShapeOfSize (P : ObjectProperty C)
    [P.IsClosedUnderLimitsOfSize.{v₁, u₁}] (J : Type u₁) [Category.{v₁} J] :
    P.IsClosedUnderLimitsOfShape J := IsClosedUnderLimitsOfSize.isClosedUnderLimitsOfShape J

/-- `P.FullSubcategory` inherits `{v₁, u₁}`-limits when `P` is closed under `{v₁, u₁}`-limits. -/
instance instHasLimitsOfSizeFullSubcategory (P : ObjectProperty C)
    [P.IsClosedUnderLimitsOfSize.{v₁, u₁}] [HasLimitsOfSize.{v₁, u₁} C] :
    HasLimitsOfSize.{v₁, u₁} P.FullSubcategory where has_limits_of_shape _ _ := inferInstance

/-- `P.ι` creates `{v₁, u₁}`-limits when `P` is closed under `{v₁, u₁}`-limits. -/
noncomputable instance instCreatesLimitsOfSizeFullSubcategoryInclusion (P : ObjectProperty C)
    [P.IsClosedUnderLimitsOfSize.{v₁, u₁}] [HasLimitsOfSize.{v₁, u₁} C] :
    CreatesLimitsOfSize.{v₁, u₁} P.ι where CreatesLimitsOfShape := inferInstance

/-- `P.ι` preserves `{v₁, u₁}`-limits when `P` is closed under `{v₁, u₁}`-limits. -/
instance instPreservesLimitsOfSizeFullSubcategoryInclusion (P : ObjectProperty C)
    [P.IsClosedUnderLimitsOfSize.{v₁, u₁}] [HasLimitsOfSize.{v₁, u₁} C] :
    PreservesLimitsOfSize.{v₁, u₁} P.ι where preservesLimitsOfShape := inferInstance

/-- Preimage stability of `IsClosedUnderLimitsOfSize` along a limit-preserving functor. -/
instance instIsClosedUnderLimitsOfSizeInverseImage {D : Type u'} [Category.{v'} D]
    (P : ObjectProperty D) (F : C ⥤ D) [P.IsClosedUnderLimitsOfSize.{v₁, u₁}]
    [PreservesLimitsOfSize.{v₁, u₁} F] : (P.inverseImage F).IsClosedUnderLimitsOfSize.{v₁, u₁} where
  isClosedUnderLimitsOfShape _ _ := inferInstance

/-- Essential image closure under `{v₁, u₁}`-limits for fully faithful limit-preserving functors. -/
instance instIsClosedUnderLimitsOfSizeEssImage {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [HasLimitsOfSize.{v₁, u₁} C] [PreservesLimitsOfSize.{v₁, u₁} F] [F.Full] [F.Faithful] :
    F.essImage.IsClosedUnderLimitsOfSize.{v₁, u₁} where
  isClosedUnderLimitsOfShape _ _ := inferInstance

/-- Monotonicity of `IsClosedUnderCardinalFilteredColimits` in the regular cardinal `κ`. -/
theorem IsClosedUnderCardinalFilteredColimits.of_le {P : ObjectProperty C}
    {κ μ : Cardinal.{w}} [Fact κ.IsRegular] [Fact μ.IsRegular]
    [P.IsClosedUnderCardinalFilteredColimits κ] (hκμ : κ ≤ μ) :
    P.IsClosedUnderCardinalFilteredColimits μ where
  isCardinalClosedUnderColimitsOfShape' J _ _ :=
    have _ := IsCardinalFiltered.of_le J hκμ
    IsClosedUnderCardinalFilteredColimits.isCardinalClosedUnderColimitsOfShape' P κ J

/-- `P : ObjectProperty C` satisfies `P.IsClosedUnderCardinalPure κ` if for every `κ`-pure morphism
`f : X ⟶ Y` in `C`, `P Y` implies `P X`. -/
class IsClosedUnderCardinalPure (P : ObjectProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop where
  /-- Backward transport of `P` along any `κ`-pure morphism `f : X ⟶ Y`. -/
  prop_of_isCardinalPure (P κ) : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsCardinalPure κ f], P Y → P X

theorem isClosedUnderCardinalPure_iff (P : ObjectProperty C) (κ : Cardinal.{w})
    [Fact κ.IsRegular] : P.IsClosedUnderCardinalPure κ ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [IsCardinalPure κ f], P Y → P X :=
  ⟨fun h ↦ h.prop_of_isCardinalPure, fun h ↦ ⟨h⟩⟩

/-- Backward transport of `P` along a `κ`-pure morphism `f : X ⟶ Y`. -/
theorem prop_of_isCardinalPure (P : ObjectProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [P.IsClosedUnderCardinalPure κ] {X Y : C} (f : X ⟶ Y) [IsCardinalPure κ f] (hY : P Y) : P X :=
  IsClosedUnderCardinalPure.prop_of_isCardinalPure P κ f hY

/-- Monotonicity of `IsClosedUnderCardinalPure`: if `κ ≤ μ`, closure under `κ`-pure subobjects
implies closure under `μ`-pure subobjects. -/
theorem IsClosedUnderCardinalPure.of_le {P : ObjectProperty C} {κ μ : Cardinal.{w}}
    [Fact κ.IsRegular] [Fact μ.IsRegular] [P.IsClosedUnderCardinalPure κ] (hκμ : κ ≤ μ) :
    P.IsClosedUnderCardinalPure μ where
  prop_of_isCardinalPure _ _ f _ hY :=
    have _ := IsCardinalPure.of_le hκμ f; P.prop_of_isCardinalPure κ f hY

/-- In a `κ`-accessible category `C`, closure of `P` under monomorphisms implies closure under
`κ`-pure subobjects. -/
theorem IsClosedUnderCardinalPure.of_mono {P : ObjectProperty C} (κ : Cardinal.{w})
    [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    (hMono : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f], P Y → P X) : P.IsClosedUnderCardinalPure κ where
  prop_of_isCardinalPure _ _ f _ hY := have _ : Mono f := IsCardinalPure.mono κ f; hMono f hY

/-- In a `κ`-accessible category `C`, `[P.IsClosedUnderSubobjects]` implies
`P.IsClosedUnderCardinalPure κ`. -/
instance instIsClosedUnderCardinalPureOfIsClosedUnderSubobjects (P : ObjectProperty C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    [P.IsClosedUnderSubobjects] : P.IsClosedUnderCardinalPure κ :=
  IsClosedUnderCardinalPure.of_mono κ fun _ _ f _ hY ↦ P.prop_of_mono f hY
end LimitsAndPureClosure

section PureAccessibility
private lemma essentiallySmall_inverseImage_ι {C : Type u} [Category.{v} C]
    (P S : ObjectProperty C) [ObjectProperty.EssentiallySmall.{w} S] :
    ObjectProperty.EssentiallySmall.{w} (S.inverseImage P.ι) := by
  obtain ⟨S₀, _, _, hS⟩ := ObjectProperty.EssentiallySmall.exists_small_le.{w} S
  let T₀ : Set (Subtype S₀) := { s | ∃ X : P.FullSubcategory, Nonempty (X.obj ≅ s.val) }
  have _ : _root_.Small.{w} T₀ := small_of_injective Subtype.val_injective
  choose rep hrep using fun t : T₀ ↦ t.property
  refine ⟨ObjectProperty.ofObj rep, inferInstance, fun X hX ↦ ?_⟩
  obtain ⟨s, hs, ⟨e⟩⟩ := hS X.obj hX
  let t : T₀ := ⟨⟨s, hs⟩, ⟨X, ⟨e⟩⟩⟩
  exact ⟨rep t, ⟨t⟩, ⟨P.isoMk (e ≪≫ (hrep t).some.symm)⟩⟩

/-- **Adámek–Rosický Pure-Subobject Accessibility Theorem**: if `C` is `κ`-accessible and `P` is
closed under `κ`-filtered colimits and `μ`-pure subobjects, `P.FullSubcategory` is accessible. -/
theorem isAccessibleCategory_of_isClosedUnderCardinalPure {C : Type u} [Category.{v} C]
    (P : ObjectProperty C) (κ μ : Cardinal.{w}) [Fact κ.IsRegular] [Fact μ.IsRegular]
    [IsCardinalAccessibleCategory C κ] [P.IsClosedUnderCardinalFilteredColimits κ]
    [P.IsClosedUnderCardinalPure μ] : IsAccessibleCategory.{w} P.FullSubcategory := by
  obtain ⟨ν, _, hκν, hμν⟩ := Cardinal.SharplyLT.exists_of_pair κ μ
  have _ := hκν.isCardinalAccessibleCategory C
  have _ : IsAccessibleCategory.{w} C := ⟨ν, inferInstance, inferInstance⟩
  have _ := IsClosedUnderCardinalFilteredColimits.of_le (P := P) hκν.le
  have _ := IsClosedUnderCardinalPure.of_le (P := P) hμν.le
  obtain ⟨τ₀, _, _, _, _, _⟩ :=
    IsCardinalAccessibleCategory.uniformization.{w} (cardinalPureInclusion C ν)
  obtain ⟨τ, _, hντ, hτ₀τ⟩ := Cardinal.SharplyLT.exists_of_pair ν τ₀
  have _ := hτ₀τ.isCardinalAccessibleCategory (CardinalPureSubcategory C ν)
  have _ := hντ.isCardinalAccessibleCategory C
  have _ := Functor.isCardinalAccessible_of_le (cardinalPureInclusion C ν) hτ₀τ.le
  have _ : (cardinalPureInclusion C ν).PreservesCardinalPresentable τ :=
    IsCardinalAccessibleCategory.uniformization_aux (cardinalPureInclusion C ν) hτ₀τ fun X hX ↦ by
      rw [isCardinalPresentable_iff] at hX
      exact isCardinalPresentable_of_le ((cardinalPureInclusion C ν).obj X) hτ₀τ.le
  have _ := IsClosedUnderCardinalFilteredColimits.of_le (P := P) hντ.le
  have _ : LocallySmall.{w} P.FullSubcategory := locallySmall_of_faithful P.ι
  let G : ObjectProperty P.FullSubcategory := (isCardinalPresentable C τ).inverseImage P.ι
  have _ := essentiallySmall_inverseImage_ι.{w} P (isCardinalPresentable C τ)
  have hG_le : G ≤ isCardinalPresentable P.FullSubcategory τ := fun X hX ↦ by
    have _ : IsCardinalPresentable X.obj τ := hX
    let iso : coyoneda.obj (op X) ≅ P.ι ⋙ coyoneda.obj (op X.obj) :=
      NatIso.ofComponents (fun Y ↦ Equiv.toIso (P.fullyFaithfulι.homEquiv (X := X) (Y := Y)))
        fun _ ↦ rfl
    exact Functor.isCardinalAccessible_of_natIso iso.symm τ
  refine ⟨τ, inferInstance,
    { toHasCardinalFilteredColimits := inferInstance
      exists_generator := ⟨G, inferInstance,
        { le_isCardinalPresentable := hG_le, exists_colimitsOfShape W := ?_ }⟩ }⟩
  obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable
    (CardinalPureSubcategory C ν) τ).exists_colimitsOfShape
      ({ obj := W.obj } : CardinalPureSubcategory C ν)
  have _ := Functor.preservesColimitsOfShape_of_isCardinalAccessible (cardinalPureInclusion C ν) τ J
  have hc_C := isColimitOfPreserves (cardinalPureInclusion C ν) p.isColimit
  have hPj (j : J) : P (p.diag.obj j).obj :=
    have _ : IsCardinalPure ν (p.ι.app j).hom := (p.ι.app j).property
    P.prop_of_isCardinalPure ν (p.ι.app j).hom W.property
  let diagP : J ⥤ P.FullSubcategory := P.lift (p.diag ⋙ cardinalPureInclusion C ν) hPj
  let coconeP : Cocone diagP :=
    { pt := W
      ι := { app j := P.homMk (p.ι.app j).hom
             naturality _ _ u := P.hom_ext (by
               dsimp [diagP]; rw [Category.comp_id]; exact congrArg (·.hom) (p.w u)) } }
  exact ⟨J, inferInstance, inferInstance,
    ⟨{ diag := diagP, ι := coconeP.ι, isColimit := isColimitOfReflects P.ι hc_C
       prop_diag_obj j := by
         have _ : IsCardinalPresentable (p.diag.obj j) τ := p.prop_diag_obj j
         change IsCardinalPresentable ((cardinalPureInclusion C ν).obj (p.diag.obj j)) τ
         infer_instance }⟩⟩
end PureAccessibility
end ObjectProperty

/-- **Adjoint Functor Theorem for Accessible Functors**: every accessible `{w, w}`-limit-preserving
functor `G : D ⥤ C` between accessible categories with `HasLimitsOfSize.{w, w} D` is a right
adjoint. -/
theorem Functor.isRightAdjoint_of_preservesLimits_of_isAccessible
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    [IsAccessibleCategory.{w} D] [HasLimitsOfSize.{w, w} D] [IsAccessibleCategory.{w} C]
    (G : D ⥤ C) [PreservesLimitsOfSize.{w, w} G] [G.IsAccessible.{w}] : G.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition G
    (SolutionSetCondition.of_isCardinalAccessible G)

namespace ObjectProperty
section ReflectionTheoremsZFC
variable {C : Type u} [Category.{v} C] (P : ObjectProperty C) (κ : Cardinal.{w})
  [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
  [P.IsClosedUnderLimitsOfSize.{w, w}] [P.IsClosedUnderCardinalFilteredColimits κ]
include κ

/-- If `C` is locally `κ`-presentable and `P` is closed under `{w, w}`-limits and `κ`-filtered
colimits with `P.FullSubcategory` accessible, then `P.ι` is reflective. -/
@[instance_reducible]
noncomputable def reflectiveOfIsClosedUnderLimitsOfIsAccessibleCategory
    [IsAccessibleCategory.{w} P.FullSubcategory] : Reflective P.ι :=
  have _ := hasLimitsOfSize_of_isCardinalLocallyPresentable C κ
  have _ : IsAccessibleCategory.{w} C := ⟨κ, inferInstance, inferInstance⟩
  have _ := Functor.isAccessible_of_isCardinalAccessible P.ι κ
  have _ := Functor.isRightAdjoint_of_preservesLimits_of_isAccessible P.ι
  { L := P.ι.leftAdjoint, adj := Adjunction.ofIsRightAdjoint P.ι }

/-- If `C` is locally `κ`-presentable and `P` is closed under `{w, w}`-limits and `κ`-filtered
colimits with `P.FullSubcategory` accessible, `P.FullSubcategory` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isAccessibleCategory
    [IsAccessibleCategory.{w} P.FullSubcategory] :
    IsCardinalLocallyPresentable P.FullSubcategory κ :=
  let _ := reflectiveOfIsClosedUnderLimitsOfIsAccessibleCategory P κ
  (reflectorAdjunction P.ι).isCardinalLocallyPresentable κ

/-- **Adámek–Rosický Pure-Subobject Reflection Theorem**: if `P` is closed under `{w, w}`-limits,
`κ`-filtered colimits, and `μ`-pure subobjects, then `P.ι` is reflective. -/
@[instance_reducible]
noncomputable def reflectiveOfIsClosedUnderLimitsOfIsClosedUnderCardinalPure
    (μ : Cardinal.{w}) [Fact μ.IsRegular] [P.IsClosedUnderCardinalPure μ] : Reflective P.ι :=
  have _ := isAccessibleCategory_of_isClosedUnderCardinalPure P κ μ
  reflectiveOfIsClosedUnderLimitsOfIsAccessibleCategory P κ

/-- **Adámek–Rosický Pure-Subobject Local Presentability Theorem**: if `P` is closed under
`{w, w}`-limits, `κ`-filtered colimits, and `μ`-pure subobjects, `P.FullSubcategory` is locally
`κ`-presentable. -/
theorem isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderCardinalPure
    (μ : Cardinal.{w}) [Fact μ.IsRegular] [P.IsClosedUnderCardinalPure μ] :
    IsCardinalLocallyPresentable P.FullSubcategory κ :=
  have _ := isAccessibleCategory_of_isClosedUnderCardinalPure P κ μ
  isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isAccessibleCategory P κ

/-- Subobject-closed specialization yielding `Reflective P.ι`. -/
@[instance_reducible]
noncomputable def reflectiveOfIsClosedUnderLimitsOfIsClosedUnderSubobjects
    [P.IsClosedUnderSubobjects] : Reflective P.ι :=
  reflectiveOfIsClosedUnderLimitsOfIsClosedUnderCardinalPure P κ κ

/-- Subobject-closed specialization yielding `IsCardinalLocallyPresentable P.FullSubcategory κ`. -/
theorem isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderSubobjects
    [P.IsClosedUnderSubobjects] : IsCardinalLocallyPresentable P.FullSubcategory κ :=
  isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderCardinalPure P κ κ

/-- Monomorphism-closure specialization yielding `Reflective P.ι`. -/
@[instance_reducible]
noncomputable def reflectiveOfIsClosedUnderLimitsOfMono
    (hMono : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f], P Y → P X) : Reflective P.ι :=
  have _ := IsClosedUnderCardinalPure.of_mono κ hMono
  reflectiveOfIsClosedUnderLimitsOfIsClosedUnderCardinalPure P κ κ

/-- Monomorphism-closure specialization yielding local `κ`-presentability of `P.FullSubcategory`. -/
theorem isCardinalLocallyPresentable_of_isClosedUnderLimits_of_mono
    (hMono : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f], P Y → P X) :
    IsCardinalLocallyPresentable P.FullSubcategory κ :=
  have _ := IsClosedUnderCardinalPure.of_mono κ hMono
  isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderCardinalPure P κ κ
end ReflectionTheoremsZFC
end ObjectProperty

/-! ### Part 4: Vopěnka's Principle and Weak Vopěnka Reflection Principle -/

section VopenkaReflection

/-- **Vopěnka's Principle** in universe `w`: every `Ordinal.{w}`-indexed family `G` in a locally
`w`-presentable category `C : Type (w + 1)` (`Category.{w} C`) admits `G i ⟶ G j` for `i ≠ j`. -/
@[expose, pp_with_univ]
def VopenkaPrinciple : Prop :=
  ∀ (C : Type (w + 1)) [Category.{w} C] [IsLocallyPresentable.{w} C] (G : Ordinal.{w} → C),
    ∃ i j : Ordinal.{w}, i ≠ j ∧ Nonempty (G i ⟶ G j)

theorem vopenkaPrinciple_def : VopenkaPrinciple.{w} =
    ∀ (C : Type (w + 1)) [Category.{w} C] [IsLocallyPresentable.{w} C] (G : Ordinal.{w} → C),
      ∃ i j : Ordinal.{w}, i ≠ j ∧ Nonempty (G i ⟶ G j) := rfl

theorem vopenkaPrinciple_iff : VopenkaPrinciple.{w} ↔
    ∀ (C : Type (w + 1)) [Category.{w} C] [IsLocallyPresentable.{w} C] (G : Ordinal.{w} → C),
      ∃ i j : Ordinal.{w}, i ≠ j ∧ Nonempty (G i ⟶ G j) := Iff.rfl

/-- **Weak Vopěnka's Principle** in universe `w`: no locally `w`-presentable category
`C : Type (w + 1)` (`Category.{w} C`) admits `F : (Ordinal.{w})ᵒᵖ ⥤ C` with
`∀ α < β, IsEmpty (F.obj (op α) ⟶ F.obj (op β))`. -/
@[expose, pp_with_univ]
def WeakVopenkaPrinciple : Prop :=
  ¬ ∃ (C : Type (w + 1)) (_ : Category.{w} C) (_ : IsLocallyPresentable.{w} C)
      (F : (Ordinal.{w})ᵒᵖ ⥤ C),
      ∀ ⦃α β : Ordinal.{w}⦄, α < β → IsEmpty (F.obj (op α) ⟶ F.obj (op β))

theorem weakVopenkaPrinciple_def : WeakVopenkaPrinciple.{w} =
    ¬ ∃ (C : Type (w + 1)) (_ : Category.{w} C) (_ : IsLocallyPresentable.{w} C)
        (F : (Ordinal.{w})ᵒᵖ ⥤ C),
        ∀ ⦃α β : Ordinal.{w}⦄, α < β → IsEmpty (F.obj (op α) ⟶ F.obj (op β)) := rfl

theorem weakVopenkaPrinciple_iff : WeakVopenkaPrinciple.{w} ↔
    ¬ ∃ (C : Type (w + 1)) (_ : Category.{w} C) (_ : IsLocallyPresentable.{w} C)
        (F : (Ordinal.{w})ᵒᵖ ⥤ C),
        ∀ ⦃α β : Ordinal.{w}⦄, α < β → IsEmpty (F.obj (op α) ⟶ F.obj (op β)) := Iff.rfl

private def strictOrderQuiverFunctor (α : Ordinal.{w}) :
    AsSmall.{w} WalkingParallelPair ⥤ Type w where
  obj x := match ULift.down x with
    | .zero => { pq : α.ToType × α.ToType // pq.1 < pq.2 } | .one => α.ToType
  map {x y} f := match ULift.down x, ULift.down y, ULift.down f with
    | .zero, .zero, .id _ => 𝟙 _ | .one, .one, .id _ => 𝟙 _
    | .zero, .one, .left => TypeCat.ofHom fun pq ↦ pq.val.1
    | .zero, .one, .right => TypeCat.ofHom fun pq ↦ pq.val.2
  map_id x := by rcases x with ⟨_ | _⟩ <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩ <;>
      rcases f with ⟨_ | _ | _⟩ <;> rcases g with ⟨_ | _ | _⟩ <;> rfl

private lemma le_of_strictOrderQuiverFunctor_hom {α β : Ordinal.{w}}
    (η : strictOrderQuiverFunctor α ⟶ strictOrderQuiverFunctor β) : α ≤ β := by
  let vZ : AsSmall.{w} WalkingParallelPair := AsSmall.up.obj .zero
  let vO : AsSmall.{w} WalkingParallelPair := AsSmall.up.obj .one
  let vMap : α.ToType → β.ToType := fun a ↦ η.app vO a
  let eMap : { pq : α.ToType × α.ToType // pq.1 < pq.2 } →
      { pq : β.ToType × β.ToType // pq.1 < pq.2 } := fun pq ↦ η.app vZ pq
  have hstrict : StrictMono vMap := fun x y hxy ↦ by
    have hL := ConcreteCategory.congr_hom (η.naturality (AsSmall.up.map .left)) ⟨(x, y), hxy⟩
    have hR := ConcreteCategory.congr_hom (η.naturality (AsSmall.up.map .right)) ⟨(x, y), hxy⟩
    dsimp [strictOrderQuiverFunctor, vZ, vO] at hL hR
    change vMap x = (eMap ⟨(x, y), hxy⟩).val.1 at hL; change vMap y =
        (eMap ⟨(x, y), hxy⟩).val.2 at hR
    rw [hL, hR]; exact (eMap ⟨(x, y), hxy⟩).property
  simpa using (RelEmbedding.ofMonotone vMap hstrict).ordinal_type_le

/-- **Vopěnka's Principle implies Weak Vopěnka's Principle** (`VP → WVP`). -/
theorem WeakVopenkaPrinciple.of_vopenkaPrinciple (hVP : VopenkaPrinciple.{w}) :
    WeakVopenkaPrinciple.{w} := by
  rintro ⟨C, _, _, F, hF⟩; obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C
  let B := (presentableSmallModel C κ)ᵒᵖ ⊕ AsSmall.{w} WalkingParallelPair
  let G (α : Ordinal.{w}) : B ⥤ Type w :=
    ((gabrielUlmerEmbedding C κ).obj (F.obj (op α))).sum' (strictOrderQuiverFunctor α)
  obtain ⟨i, j, hij, ⟨η⟩⟩ := hVP (B ⥤ Type w) G
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · exact (hF hij_lt).false ((Functor.FullyFaithful.ofFullyFaithful
      (gabrielUlmerEmbedding C κ)).preimage (Functor.whiskerLeft (Sum.inl_ _ _) η))
  · exact hij rfl
  · exact not_le_of_gt hji_lt
      (le_of_strictOrderQuiverFunctor_hom (Functor.whiskerLeft (Sum.inr_ _ _) η))

private instance instIsLocallyPresentableUnder {C₀ : Type (w + 1)} [Category.{w} C₀]
    [IsLocallyPresentable.{w} C₀] (X : C₀) : IsLocallyPresentable.{w} (Under X) :=
  have _ : HasColimitsOfSize.{w, w} C₀ :=
    let ⟨_, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} C₀; inferInstance
  let ⟨μ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} (Under X); ⟨μ, inferInstance, {}⟩

section TransfiniteChain
variable {E : Type (w + 1)} [Category.{w} E] [HasLimitsOfSize.{w, w} E]
private abbrev OrdIio (α : Ordinal.{w}) : Type (w + 1) := { ξ : Ordinal.{w} // ξ < α }

private instance instSmallOrdIio (α : Ordinal.{w}) : Small.{w} (OrdIio α) := Ordinal.small_Iio α

private instance instHasLimitsOfShapeOrdIioOp (α : Ordinal.{w}) :
    HasLimitsOfShape (OrdIio α)ᵒᵖ E :=
  have _ : Small.{w} (OrdIio α)ᵒᵖ := Opposite.small
  have _ := essentiallySmall_of_small_of_locallySmall.{w} (OrdIio α)ᵒᵖ
  hasLimitsOfShape_of_equivalence (equivSmallModel.{w} (OrdIio α)ᵒᵖ).symm

private abbrev iioIncl {β α : Ordinal.{w}} (h : β ≤ α) : (OrdIio β)ᵒᵖ ⥤ (OrdIio α)ᵒᵖ where
  obj x := op ⟨x.unop.val, x.unop.property.trans_le h⟩; map f := (homOfLE (leOfHom f.unop)).op

private noncomputable abbrev stepObj (kill : E → E) (α : Ordinal.{w}) (F : (OrdIio α)ᵒᵖ ⥤ E) : E :=
  limit F ⨯ kill (limit F)

private noncomputable abbrev stepLeg (kill : E → E) (α : Ordinal.{w})
    (F : (OrdIio α)ᵒᵖ ⥤ E) (ξ : OrdIio α) : stepObj kill α F ⟶ F.obj (op ξ) :=
  prod.fst ≫ limit.π F (op ξ)

private lemma stepLeg_congr (kill : E → E) {α : Ordinal.{w}} {F₁ F₂ : (OrdIio α)ᵒᵖ ⥤ E}
    (h : F₁ = F₂) (ξ : OrdIio α) :
    stepLeg kill α F₁ ξ = eqToHom (by rw [h]) ≫ stepLeg kill α F₂ ξ ≫ eqToHom (by rw [h]) := by
  subst h; simp

omit [HasLimitsOfSize.{w, w} E] in
private noncomputable abbrev mkOpLinearFunctor {P : Type*} [LinearOrder P] (fObj : P → E)
    (fMap : ∀ {x y : P}, x < y → (fObj y ⟶ fObj x))
    (hcomp : ∀ {x y z : P} (h₁ : x < y) (h₂ : y < z), fMap h₂ ≫ fMap h₁ = fMap (h₁.trans h₂)) :
    Pᵒᵖ ⥤ E :=
  let _ := Classical.decRel (· < · : P → P → Prop)
  { obj x := fObj x.unop
    map {x y} u := if h : y.unop < x.unop then fMap h
      else eqToHom (congrArg fObj (le_antisymm (not_lt.1 h) (leOfHom u.unop)))
    map_id _ := by simp
    map_comp {x y z} f g := by
      rcases x with ⟨ζ⟩; rcases y with ⟨η⟩; rcases z with ⟨ξ⟩; dsimp only [unop_op]
      rcases eq_or_lt_of_le (leOfHom f.unop : η ≤ ζ) with rfl | h₁
      · simp
      · rcases eq_or_lt_of_le (leOfHom g.unop : ξ ≤ η) with rfl | h₂
        · simp
        · have h₃ : ξ < ζ := h₂.trans h₁; simp [h₁, h₂, h₃, hcomp h₂ h₁] }

private structure IsGoodPrefix (kill : E → E) (α : Ordinal.{w}) (F : (OrdIio α)ᵒᵖ ⥤ E) : Prop where
  obj_eq (β : OrdIio α) : F.obj (op β) = stepObj kill β.val (iioIncl β.property.le ⋙ F)
  map_eq {ξ η : OrdIio α} (h : ξ.val < η.val) :
    F.map (homOfLE h.le).op =
      eqToHom (obj_eq η) ≫ stepLeg kill η.val (iioIncl η.property.le ⋙ F) ⟨ξ.val, h⟩

private lemma IsGoodPrefix.restrict {kill : E → E} {α β : Ordinal.{w}} (hβα : β ≤ α)
    {F : (OrdIio α)ᵒᵖ ⥤ E} (hF : IsGoodPrefix kill α F) : IsGoodPrefix kill β (iioIncl hβα ⋙ F) :=
  ⟨fun γ ↦ hF.obj_eq ⟨γ.val, γ.property.trans_le hβα⟩,
    fun {ξ η} h ↦ hF.map_eq (ξ := ⟨ξ.val, ξ.property.trans_le hβα⟩) (η :=
        ⟨η.val, η.property.trans_le hβα⟩) h⟩

private lemma isGoodPrefix_unique (kill : E → E) (α : Ordinal.{w}) :
    ∀ {F₁ F₂ : (OrdIio α)ᵒᵖ ⥤ E}, IsGoodPrefix kill α F₁ → IsGoodPrefix kill α F₂ → F₁ = F₂ := by
  refine (wellFounded_lt (α := Ordinal.{w})).induction
    (C := fun α ↦ ∀ {F₁ F₂ : (OrdIio α)ᵒᵖ ⥤ E},
      IsGoodPrefix kill α F₁ → IsGoodPrefix kill α F₂ → F₁ = F₂) α fun α ih {F₁ F₂} h₁ h₂ ↦ ?_
  have hres (β : OrdIio α) : iioIncl β.property.le ⋙ F₁ = iioIncl β.property.le ⋙ F₂ :=
    ih β.val β.property (h₁.restrict β.property.le) (h₂.restrict β.property.le)
  refine Functor.ext (fun ⟨β⟩ ↦ by rw [h₁.obj_eq β, h₂.obj_eq β, hres β]) fun {x y} f ↦ ?_
  rcases x with ⟨η⟩; rcases y with ⟨ξ⟩
  rcases eq_or_lt_of_le (leOfHom f.unop : ξ.val ≤ η.val) with heq | hlt
  · cases Subtype.ext heq.symm; rw [Subsingleton.elim f (𝟙 _)]; simp
  · rw [Subsingleton.elim f (homOfLE hlt.le).op, h₁.map_eq hlt, h₂.map_eq hlt,
      stepLeg_congr kill (hres η) ⟨ξ.val, hlt⟩]; simp [Category.assoc]

private lemma stepLeg_comp_eq {kill : E → E} {ζ η ξ : Ordinal.{w}}
    {Gζ : (OrdIio ζ)ᵒᵖ ⥤ E} {Gη : (OrdIio η)ᵒᵖ ⥤ E} {Gξ : (OrdIio ξ)ᵒᵖ ⥤ E}
    (hGζ : IsGoodPrefix kill ζ Gζ) (hGη : IsGoodPrefix kill η Gη) (h₂ : ξ < η) (h₁ : η < ζ)
    (hobj_η : Gζ.obj (op ⟨η, h₁⟩) = stepObj kill η Gη)
    (hobj_ξ : Gη.obj (op ⟨ξ, h₂⟩) = stepObj kill ξ Gξ)
    (hobj_ξζ : Gζ.obj (op ⟨ξ, h₂.trans h₁⟩) = stepObj kill ξ Gξ) :
    (stepLeg kill ζ Gζ ⟨η, h₁⟩ ≫ eqToHom hobj_η) ≫ (stepLeg kill η Gη ⟨ξ, h₂⟩ ≫ eqToHom hobj_ξ) =
      stepLeg kill ζ Gζ ⟨ξ, h₂.trans h₁⟩ ≫ eqToHom hobj_ξζ := by
  have hu := isGoodPrefix_unique kill η (hGζ.restrict h₁.le) hGη
  let u_op : op (⟨η, h₁⟩ : OrdIio ζ) ⟶ op ⟨ξ, h₂.trans h₁⟩ := (homOfLE h₂.le).op
  have hm : Gζ.map u_op = _ := hGζ.map_eq (ξ := ⟨ξ, h₂.trans h₁⟩) (η := ⟨η, h₁⟩) h₂
  have hlw := limit.w Gζ u_op
  rw [hm, stepLeg_congr kill hu ⟨ξ, h₂⟩] at hlw
  simp only [stepLeg, Category.assoc, eqToHom_trans_assoc] at hlw ⊢
  rw [← reassoc_of% hlw]; simp

private lemma exists_isGoodPrefix (kill : E → E) (α : Ordinal.{w}) :
    ∃ F : (OrdIio α)ᵒᵖ ⥤ E, IsGoodPrefix kill α F := by
  refine (wellFounded_lt (α := Ordinal.{w})).induction
    (C := fun α ↦ ∃ F : (OrdIio α)ᵒᵖ ⥤ E, IsGoodPrefix kill α F) α fun α ih ↦ ?_
  let G (β : OrdIio α) : (OrdIio β.val)ᵒᵖ ⥤ E := (ih β.val β.property).choose
  have hG (β : OrdIio α) : IsGoodPrefix kill β.val (G β) := (ih β.val β.property).choose_spec
  have hG_obj {ξ η : OrdIio α} (h : ξ.val < η.val) :
      (G η).obj (op ⟨ξ.val, h⟩) = stepObj kill ξ.val (G ξ) := by
    have hu := isGoodPrefix_unique kill ξ.val ((hG η).restrict h.le) (hG ξ)
    simpa [hu] using (hG η).obj_eq ⟨ξ.val, h⟩
  let F : (OrdIio α)ᵒᵖ ⥤ E := mkOpLinearFunctor (fun β ↦ stepObj kill β.val (G β))
    (fun {ξ η} (h : ξ < η) ↦ stepLeg kill η.val (G η) ⟨ξ.val, h⟩ ≫ eqToHom (hG_obj h))
    (fun {ξ η ζ} h₂ h₁ ↦ stepLeg_comp_eq (hG ζ) (hG η) h₂ h₁
      (hG_obj h₁) (hG_obj h₂) (hG_obj (h₂.trans h₁)))
  have hF_res (β : OrdIio α) : iioIncl β.property.le ⋙ F = G β := by
    refine Functor.ext
      (fun ⟨ξ⟩ ↦ (hG_obj (ξ := ⟨ξ.val, ξ.property.trans β.property⟩) (η :=
          β) ξ.property).symm) fun {x y} f ↦ ?_
    rcases x with ⟨η⟩; rcases y with ⟨ξ⟩
    rcases eq_or_lt_of_le (leOfHom f.unop : ξ.val ≤ η.val) with heq | hlt
    · cases Subtype.ext heq.symm; rw [Subsingleton.elim f (𝟙 _)]; dsimp [F]; simp
    · rw [Subsingleton.elim f (homOfLE hlt.le).op]
      have hu := isGoodPrefix_unique kill η.val ((hG β).restrict η.property.le)
          (hG ⟨η.val, η.property.trans β.property⟩)
      change F.map (homOfLE (show (⟨ξ.val, ξ.property.trans β.property⟩ : OrdIio α) ≤
          ⟨η.val, η.property.trans β.property⟩
        from hlt.le)).op = _
      dsimp only [F]
      simp only [show (⟨ξ.val, ξ.property.trans β.property⟩ : OrdIio α) < ⟨η.val, η.property.trans
          β.property⟩ from hlt,
        ↓reduceDIte]
      rw [(hG β).map_eq hlt, stepLeg_congr kill hu ⟨ξ.val, hlt⟩]; simp [Category.assoc]
  refine ⟨F, fun β ↦ by change stepObj _ _ (G β) = _; rw [hF_res β], fun {ξ η} h ↦ ?_⟩
  have hEq := (hF_res η).symm
  dsimp only [F]; simp only [show ξ < η from h, ↓reduceDIte]
  rw [stepLeg_congr kill hEq ⟨ξ.val, h⟩]; simp [Category.assoc]; rfl

private noncomputable def semiRigidChain (kill : E → E) : (Ordinal.{w})ᵒᵖ ⥤ E :=
  let pref (α : Ordinal.{w}) : (OrdIio α)ᵒᵖ ⥤ E := (exists_isGoodPrefix kill α).choose
  have hpref (α : Ordinal.{w}) : IsGoodPrefix kill α (pref α) :=
    (exists_isGoodPrefix kill α).choose_spec
  have hpref_obj {α γ : Ordinal.{w}} (h : α < γ) :
      (pref γ).obj (op ⟨α, h⟩) = stepObj kill α (pref α) := by
    have hu := isGoodPrefix_unique kill α ((hpref γ).restrict h.le) (hpref α)
    simpa [hu] using (hpref γ).obj_eq ⟨α, h⟩
  mkOpLinearFunctor (fun α ↦ stepObj kill α (pref α))
    (fun {α β} h ↦ stepLeg kill β (pref β) ⟨α, h⟩ ≫ eqToHom (hpref_obj h))
    (fun {ξ η ζ} h₂ h₁ ↦ stepLeg_comp_eq (hpref ζ) (hpref η) h₂ h₁
      (hpref_obj h₁) (hpref_obj h₂) (hpref_obj (h₂.trans h₁)))

private lemma isEmpty_semiRigidChain_hom (kill : E → E)
    (hkill : ∀ W : E, IsEmpty (W ⟶ kill W)) {α β : Ordinal.{w}} (hαβ : α < β) :
    IsEmpty ((semiRigidChain kill).obj (op α) ⟶ (semiRigidChain kill).obj (op β)) := by
  refine ⟨fun φ ↦ ?_⟩
  let pref (γ : Ordinal.{w}) : (OrdIio γ)ᵒᵖ ⥤ E := (exists_isGoodPrefix kill γ).choose
  have hpref (γ : Ordinal.{w}) : IsGoodPrefix kill γ (pref γ) :=
    (exists_isGoodPrefix kill γ).choose_spec
  have hobj : (pref β).obj (op ⟨α, hαβ⟩) = (semiRigidChain kill).obj (op α) := by
    have hu := isGoodPrefix_unique kill α ((hpref β).restrict hαβ.le) (hpref α)
    simpa [semiRigidChain, mkOpLinearFunctor, pref, hu] using (hpref β).obj_eq ⟨α, hαβ⟩
  exact (hkill (limit (pref β))).false
    (limit.π (pref β) (op ⟨α, hαβ⟩) ≫ eqToHom hobj ≫ φ ≫ prod.snd)
end TransfiniteChain

private lemma isRightAdjoint_small_of_weakVopenka (hWVP : WeakVopenkaPrinciple.{w})
    {C₀ : Type (w + 1)} [Category.{w} C₀] [IsLocallyPresentable.{w} C₀]
    (P₀ : ObjectProperty C₀) [P₀.IsClosedUnderLimitsOfSize.{w, w}] : P₀.ι.IsRightAdjoint := by
  have _ : HasLimitsOfSize.{w, w} C₀ := hasLimitsOfSize_of_isLocallyPresentable C₀
  by_contra hnotRA
  have hnotSol : ¬ SolutionSetCondition.{w} P₀.ι := fun hSol ↦
    hnotRA (isRightAdjoint_of_preservesLimits_of_solutionSetCondition P₀.ι hSol)
  unfold SolutionSetCondition at hnotSol; push Not at hnotSol
  obtain ⟨X, hX⟩ := hnotSol
  let Q : ObjectProperty (Under X) := P₀.inverseImage (Under.forget X)
  have hEmpty (W : Q.FullSubcategory) : ∃ Z : Q.FullSubcategory, IsEmpty (W ⟶ Z) := by
    obtain ⟨Y, h, hno⟩ := hX PUnit.{w + 1} (fun _ ↦ ⟨W.obj.right, W.property⟩) (fun _ ↦ W.obj.hom)
    exact ⟨⟨Under.mk h, Y.property⟩,
      ⟨fun φ ↦ hno PUnit.unit (P₀.homMk φ.hom.right) (Under.w φ.hom)⟩⟩
  choose kill hkill using hEmpty
  refine hWVP ⟨Under X, inferInstance, inferInstance, semiRigidChain kill ⋙ Q.ι,
    fun _ _ hαβ ↦ ⟨fun f ↦ (isEmpty_semiRigidChain_hom kill hkill hαβ).false (Q.homMk f)⟩⟩

namespace ObjectProperty
section WeakVopenkaConsequences
variable {C : Type u} [Category.{v} C] (P : ObjectProperty C) (κ : Cardinal.{w})
  [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ] [P.IsClosedUnderLimitsOfSize.{w, w}]
include κ

/-- **Adámek–Rosický Weak Vopěnka Reflection Theorem**: assuming `WeakVopenkaPrinciple.{w}`, every
`{w, w}`-limit-closed full subcategory of a locally `κ`-presentable category is reflective. -/
@[instance_reducible]
noncomputable def reflectiveOfWeakVopenkaPrinciple (hWVP : WeakVopenkaPrinciple.{w}) :
    Reflective P.ι := by
  have _ : HasLimitsOfSize.{w, w} C := hasLimitsOfSize_of_isCardinalLocallyPresentable C κ
  let R := gabrielUlmerEmbedding C κ
  let ffR := Functor.FullyFaithful.ofFullyFaithful R
  let G : P.FullSubcategory ⥤ (presentableSmallModel C κ)ᵒᵖ ⥤ Type w := P.ι ⋙ R
  have _ : G.essImage.ι.IsRightAdjoint := isRightAdjoint_small_of_weakVopenka hWVP G.essImage
  have _ : G.toEssImage.IsEquivalence := inferInstance
  let adjG : G.essImage.ι.leftAdjoint ⋙ G.toEssImage.asEquivalence.inverse ⊣ G :=
    (Adjunction.ofIsRightAdjoint G.essImage.ι).comp G.toEssImage.asEquivalence.symm.toAdjunction
  let L_P : C ⥤ P.FullSubcategory :=
    R ⋙ G.essImage.ι.leftAdjoint ⋙ G.toEssImage.asEquivalence.inverse
  exact
    { L := L_P
      adj := Adjunction.mkOfHomEquiv
        { homEquiv X Y := (adjG.homEquiv (R.obj X) Y).trans ffR.homEquiv.symm
          homEquiv_naturality_left_symm {X' X Y} f g := by
            dsimp [L_P]; change (adjG.homEquiv (R.obj X') Y).symm (R.map (f ≫ g)) =
              _ ≫ (adjG.homEquiv (R.obj X) Y).symm (R.map g)
            rw [R.map_comp]; exact adjG.homEquiv_naturality_left_symm (R.map f) (R.map g)
          homEquiv_naturality_right {X Y Y'} f g := by
            apply ffR.homEquiv.injective; dsimp [G]
            change ffR.homEquiv (ffR.homEquiv.symm (adjG.homEquiv (R.obj X) Y' (f ≫ g))) =
              R.map (ffR.homEquiv.symm (adjG.homEquiv (R.obj X) Y f) ≫ P.ι.map g)
            rw [R.map_comp]
            change ffR.homEquiv (ffR.homEquiv.symm (adjG.homEquiv (R.obj X) Y' (f ≫ g))) =
              ffR.homEquiv (ffR.homEquiv.symm (adjG.homEquiv (R.obj X) Y f)) ≫ G.map g
            simp [adjG.homEquiv_naturality_right] } }

/-- **Adámek–Rosický Weak Vopěnka Local Presentability Corollary**: assuming
`WeakVopenkaPrinciple.{w}`, if `P` is closed under `{w, w}`-limits and `κ`-filtered colimits, then
`P.FullSubcategory` is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable_of_weakVopenkaPrinciple
    [P.IsClosedUnderCardinalFilteredColimits κ] (hWVP : WeakVopenkaPrinciple.{w}) :
    IsCardinalLocallyPresentable P.FullSubcategory κ :=
  let _ := reflectiveOfWeakVopenkaPrinciple P κ hWVP
  (reflectorAdjunction P.ι).isCardinalLocallyPresentable κ

/-- Under `VopenkaPrinciple.{w}`, every `{w, w}`-limit-closed full subcategory of a locally
`κ`-presentable category is reflective. -/
@[instance_reducible]
noncomputable def reflectiveOfVopenkaPrinciple (hVP : VopenkaPrinciple.{w}) : Reflective P.ι :=
  reflectiveOfWeakVopenkaPrinciple P κ (.of_vopenkaPrinciple hVP)

/-- Under `VopenkaPrinciple.{w}`, every full subcategory of a locally `κ`-presentable category
closed under `{w, w}`-limits and `κ`-filtered colimits is locally `κ`-presentable. -/
theorem isCardinalLocallyPresentable_of_vopenkaPrinciple
    [P.IsClosedUnderCardinalFilteredColimits κ] (hVP : VopenkaPrinciple.{w}) :
    IsCardinalLocallyPresentable P.FullSubcategory κ :=
  isCardinalLocallyPresentable_of_weakVopenkaPrinciple P κ (.of_vopenkaPrinciple hVP)
end WeakVopenkaConsequences
end ObjectProperty
end VopenkaReflection

/-! ### Part 5: Concrete `[Nontrivial]` Benchmarks and Separation Witnesses on `Type u` -/

section Benchmarks
/-- The object property `fun X : Type u ↦ Subsingleton X` cutting out subsingleton types. -/
abbrev subsingletonObjectProperty : ObjectProperty (Type u) := fun X : Type u ↦ Subsingleton X

/-- The object property `fun X : Type u ↦ Nonempty X` cutting out nonempty types. -/
abbrev nonemptyObjectProperty : ObjectProperty (Type u) := fun X : Type u ↦ Nonempty X

/-- `subsingletonObjectProperty.FullSubcategory` is nontrivial (`PEmpty` vs. `PUnit`). -/
instance instNontrivialSubsingletonObjectPropertyFullSubcategory :
    Nontrivial subsingletonObjectProperty.{u}.FullSubcategory :=
  ⟨⟨PEmpty.{u + 1}, inferInstance⟩, ⟨PUnit.{u + 1}, inferInstance⟩, fun h ↦
    PEmpty.elim ((congrArg (·.obj) h : PEmpty.{u + 1} = PUnit.{u + 1}).symm ▸ PUnit.unit)⟩

/-- `nonemptyObjectProperty.FullSubcategory` is nontrivial (`PUnit` vs. `ULift Bool`). -/
instance instNontrivialNonemptyObjectPropertyFullSubcategory :
    Nontrivial nonemptyObjectProperty.{u}.FullSubcategory :=
  ⟨⟨PUnit.{u + 1}, ⟨PUnit.unit⟩⟩, ⟨ULift.{u} Bool, ⟨ULift.up true⟩⟩, fun h ↦ by
    have hSub : Subsingleton (ULift.{u} Bool) :=
      (congrArg (·.obj) h : PUnit.{u + 1} = ULift.{u} Bool) ▸ inferInstance
    exact Bool.noConfusion (congrArg ULift.down (hSub.elim (ULift.up true) (ULift.up false)))⟩

/-- `(fun X : Type u ↦ Subsingleton X)` is closed under limits of any size `{v₁, u₁}`. -/
instance instIsClosedUnderLimitsOfSizeSubsingletonObjectProperty :
    subsingletonObjectProperty.{u}.IsClosedUnderLimitsOfSize.{v₁, u₁} where
  isClosedUnderLimitsOfShape _ _ := ⟨fun _ ⟨p⟩ ↦ ⟨fun x y ↦ by
    have heq : (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ x) = TypeCat.ofHom fun _ ↦ y :=
      p.isLimit.hom_ext fun j ↦ by
        have _ : Subsingleton (p.diag.obj j) := p.prop_diag_obj j; ext; exact Subsingleton.elim _ _
    exact ConcreteCategory.congr_hom heq PUnit.unit⟩⟩

/-- `(fun X : Type u ↦ Subsingleton X)` is closed under `ℵ₀`-filtered colimits in `Type u`. -/
instance instIsClosedUnderCardinalFilteredColimitsSubsingletonObjectProperty :
    subsingletonObjectProperty.{u}.IsClosedUnderCardinalFilteredColimits Cardinal.aleph0.{u} where
  isCardinalClosedUnderColimitsOfShape' J _ _ := ⟨fun _ ⟨p⟩ ↦ by
    have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨j₁, x₁, rfl⟩ := Types.jointly_surjective_of_isColimit p.isColimit x
    obtain ⟨j₂, y₂, rfl⟩ := Types.jointly_surjective_of_isColimit p.isColimit y
    have _ : Subsingleton (p.diag.obj (IsFiltered.max j₁ j₂)) := p.prop_diag_obj _
    have hk : p.diag.map (IsFiltered.leftToMax j₁ j₂) x₁ =
        p.diag.map (IsFiltered.rightToMax j₁ j₂) y₂ := Subsingleton.elim _ _
    have hx := ConcreteCategory.congr_hom (p.w (IsFiltered.leftToMax j₁ j₂)) x₁
    have hy := ConcreteCategory.congr_hom (p.w (IsFiltered.rightToMax j₁ j₂)) y₂
    dsimp at hx hy; rw [← hx, ← hy, hk]⟩

/-- `(fun X : Type u ↦ Subsingleton X)` is closed under subobjects (monomorphisms) in `Type u`. -/
instance instIsClosedUnderSubobjectsSubsingletonObjectProperty :
    subsingletonObjectProperty.{u}.IsClosedUnderSubobjects where
  prop_of_mono f _ hY :=
    have _ : Subsingleton _ := hY; ((mono_iff_injective f).1 inferInstance).subsingleton

/-- On `Type u`, the full subcategory `(fun X : Type u ↦ Subsingleton X)` is reflective. -/
@[instance_reducible]
noncomputable def reflectiveSubsingletonObjectProperty :
    Reflective (ObjectProperty.ι (fun X : Type u ↦ Subsingleton X)) :=
  ObjectProperty.reflectiveOfIsClosedUnderLimitsOfIsClosedUnderCardinalPure
    subsingletonObjectProperty.{u} Cardinal.aleph0.{u} Cardinal.aleph0.{u}

/-- On `Type u`, `(fun X : Type u ↦ Subsingleton X)` is locally finitely presentable. -/
theorem isLocallyFinitelyPresentable_subsingletonObjectProperty :
    IsLocallyFinitelyPresentable.{u}
      (ObjectProperty.FullSubcategory (fun X : Type u ↦ Subsingleton X)) :=
  ObjectProperty.isCardinalLocallyPresentable_of_isClosedUnderLimits_of_isClosedUnderCardinalPure
    subsingletonObjectProperty.{u} Cardinal.aleph0.{u} Cardinal.aleph0.{u}

/-- `(fun X : Type u ↦ Nonempty X)` is closed under `ℵ₀`-filtered colimits in `Type u`. -/
instance instIsClosedUnderCardinalFilteredColimitsNonemptyObjectProperty :
    nonemptyObjectProperty.{u}.IsClosedUnderCardinalFilteredColimits Cardinal.aleph0.{u} where
  isCardinalClosedUnderColimitsOfShape' J _ _ := ⟨fun _ ⟨p⟩ ↦ by
    have _ : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
    obtain ⟨x₀⟩ : Nonempty (p.diag.obj IsFiltered.nonempty.some) := p.prop_diag_obj _
    exact ⟨p.ι.app _ x₀⟩⟩

/-- `(fun X : Type u ↦ Nonempty X)` is closed under arbitrary products in `Type u`. -/
instance instIsClosedUnderProductsNonemptyObjectProperty (I : Type u₁) :
    nonemptyObjectProperty.{u}.IsClosedUnderLimitsOfShape (Discrete I) where
  limitsOfShape_le _ := by
    rintro ⟨p⟩; have hchoose (i : I) : Nonempty (p.diag.obj ⟨i⟩) := p.prop_diag_obj ⟨i⟩
    exact ⟨p.isLimit.lift
      { pt := PUnit.{u + 1}
        π := Discrete.natTrans fun ⟨i⟩ ↦ TypeCat.ofHom fun _ ↦ (hchoose i).some } PUnit.unit⟩

/-- `(fun X : Type u ↦ Nonempty X)` is closed under `ℵ₀`-pure subobjects in `Type u`. -/
instance instIsClosedUnderCardinalPureNonemptyObjectProperty :
    nonemptyObjectProperty.{u}.IsClosedUnderCardinalPure Cardinal.aleph0.{u} where
  prop_of_isCardinalPure X Y f _ hY := by
    obtain ⟨y₀⟩ := hY
    have _ :=
      (hasCardinalLT_of_finite PEmpty.{u + 1} Cardinal.aleph0.{u} le_rfl).isCardinalPresentable
    have _ :=
      (hasCardinalLT_of_finite PUnit.{u + 1} Cardinal.aleph0.{u} le_rfl).isCardinalPresentable
    obtain ⟨ρ, _⟩ := IsCardinalPure.exists_of_commSq Cardinal.aleph0.{u}
      (show CommSq (TypeCat.ofHom PEmpty.elim : (PEmpty.{u + 1} : Type u) ⟶ PUnit.{u + 1})
        (TypeCat.ofHom PEmpty.elim : (PEmpty.{u + 1} : Type u) ⟶ X)
        (TypeCat.ofHom fun _ ↦ y₀ : (PUnit.{u + 1} : Type u) ⟶ Y) f from ⟨by ext x; exact x.elim⟩)
    exact ⟨ρ PUnit.unit⟩

/-- `nonemptyObjectProperty.FullSubcategory` is an accessible category. -/
theorem isAccessibleCategory_nonemptyObjectProperty :
    IsAccessibleCategory.{u} nonemptyObjectProperty.{u}.FullSubcategory :=
  ObjectProperty.isAccessibleCategory_of_isClosedUnderCardinalPure
    nonemptyObjectProperty.{u} Cardinal.aleph0.{u} Cardinal.aleph0.{u}

/-- `(fun X : Type u ↦ Nonempty X)` is not closed under subobjects (monomorphisms) in `Type u`. -/
theorem not_isClosedUnderSubobjects_nonemptyObjectProperty :
    ¬ nonemptyObjectProperty.{u}.IsClosedUnderSubobjects := fun h ↦ by
  have _ : Mono (TypeCat.ofHom PEmpty.elim : (PEmpty.{u + 1} : Type u) ⟶ PUnit.{u + 1}) :=
    mono_pempty_elim
  exact (h.prop_of_mono (TypeCat.ofHom PEmpty.elim : (PEmpty.{u + 1} : Type u) ⟶ PUnit.{u + 1})
    ⟨PUnit.unit⟩).some.elim

/-- `(fun X : Type u ↦ Nonempty X)` fails equalizer closure in `Type u`. -/
theorem not_isClosedUnderEqualizers_nonemptyObjectProperty :
    ¬ nonemptyObjectProperty.{u}.IsClosedUnderLimitsOfShape WalkingParallelPair := fun _ ↦ by
  let f : (PUnit.{u + 1} : Type u) ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
  let g : (PUnit.{u + 1} : Type u) ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up false
  obtain ⟨x⟩ : nonemptyObjectProperty.{u} (equalizer f g) :=
    nonemptyObjectProperty.{u}.prop_limit (parallelPair f g)
      fun | .zero => ⟨PUnit.unit⟩ | .one => ⟨ULift.up true⟩
  have hcond := ConcreteCategory.congr_hom (equalizer.condition f g) x
  change ULift.up true = ULift.up false at hcond
  exact Bool.noConfusion (congrArg ULift.down hcond)

/-- `(fun X : Type u ↦ Nonempty X)` fails `{u, u}`-limit closure in `Type u`. -/
theorem not_isClosedUnderLimits_nonemptyObjectProperty :
    ¬ nonemptyObjectProperty.{u}.IsClosedUnderLimits := fun h ↦
  have _ := h.isClosedUnderLimitsOfShape (AsSmall.{u} WalkingParallelPair)
  not_isClosedUnderEqualizers_nonemptyObjectProperty (.of_equivalence
    (AsSmall.equiv : WalkingParallelPair ≌ AsSmall.{u} WalkingParallelPair).symm)

/-- On `Type u`, `(ObjectProperty.ι (fun X : Type u ↦ Nonempty X))` has no left adjoint. -/
theorem not_isRightAdjoint_nonemptyObjectProperty_ι :
    ¬ (ObjectProperty.ι (fun X : Type u ↦ Nonempty X)).IsRightAdjoint := fun _ ↦ by
  let adj := Adjunction.ofIsRightAdjoint nonemptyObjectProperty.{u}.ι
  let L0 := nonemptyObjectProperty.{u}.ι.leftAdjoint.obj PEmpty.{u + 1}
  obtain ⟨x₀⟩ : Nonempty L0.obj := L0.property
  let B : nonemptyObjectProperty.{u}.FullSubcategory := ⟨ULift.{u} Bool, ⟨ULift.up true⟩⟩
  have hsub : Subsingleton (PEmpty.{u + 1} ⟶ ULift.{u} Bool) := ⟨fun _ _ ↦ by ext z; exact z.elim⟩
  have heq : nonemptyObjectProperty.{u}.homMk (X := L0) (Y := B)
        (TypeCat.ofHom fun _ ↦ ULift.up true) =
      nonemptyObjectProperty.{u}.homMk (TypeCat.ofHom fun _ ↦ ULift.up false) :=
    (adj.homEquiv PEmpty.{u + 1} B).injective (hsub.elim _ _)
  exact Bool.noConfusion (congrArg ULift.down
    (ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom heq) x₀))
end Benchmarks
end CategoryTheory
