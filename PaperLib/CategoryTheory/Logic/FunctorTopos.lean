module

public import PaperLib.CategoryTheory.Logic.ElementaryTopos
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.FinCategory.Basic
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Limits.FintypeCat
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Complete
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

import PaperLib.CategoryTheory.Logic.ClassifierAlgebra
import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Opposites

/-!
# Functor Topoi, Finite Sets, and Finite-Diagram Categories into an Elementary Topos

This module establishes the functor-category and finitary constructions of Lawvere–Tierney
elementary topoi:

1. **Covariant functor categories into sets**: `CategoryTheory.Functor.subobjectClassifierToType`,
   `CategoryTheory.Functor.monoidalClosedToType`, `CategoryTheory.Functor.isElementaryTopos_toType`,
   and `CategoryTheory.Functor.isHeytingCategory_toType` for every essentially small domain `C`.
2. **The category of finite sets**: `CategoryTheory.FintypeCat.subobjectClassifier`,
   `CategoryTheory.FintypeCat.monoidalClosedOfCartesian`,
   `CategoryTheory.FintypeCat.monoidalClosed`, and `CategoryTheory.FintypeCat.isElementaryTopos`,
   realizing `FintypeCat.{u}` as an elementary topos with two-element truth-value object
   `ULift.{u} Bool`.
3. **Finite-diagram functor categories into an elementary topos**:
   `CategoryTheory.Functor.hasRightKanExtension_discrete_of_finCategory`,
   `CategoryTheory.Functor.monoidalClosedOfFinCategory`,
   `CategoryTheory.Functor.subobjectClassifierOfFinCategory`,
   `CategoryTheory.Functor.isElementaryTopos_of_finCategory`, and
   `CategoryTheory.Functor.isElementaryTopos_finCategory_fintypeCat`, constructing the internal hom
   via pointwise discrete right Kan extensions and the subobject classifier in `C ⥤ S` via finite
   products and equalizers of the internal conjunction order relation from `ClassifierAlgebra`.
4. **Non-Boolean separation witness**: `CategoryTheory.subobjectTerminalFin2FintypeCatOrderIsoFin3`
   and `CategoryTheory.exists_dense_nontrivial_subobject_fin2_fintypeCat`, showing that the
   subobject lattice of the terminal object in `Fin 2 ⥤ FintypeCat.{0}` is isomorphic to the
   three-element chain `Fin 3` and possesses a proper dense subobject.

## Main declarations

- `CategoryTheory.Functor.subobjectClassifierToType`,
  `CategoryTheory.Functor.hasSubobjectClassifier_toType`,
  `CategoryTheory.Functor.monoidalClosedToType`,
  `CategoryTheory.Functor.isElementaryTopos_toType`,
  `CategoryTheory.Functor.instIsElementaryToposToType`,
  `CategoryTheory.Functor.isHeytingCategory_toType`.
- `CategoryTheory.FintypeCat.subobjectClassifier`,
  `CategoryTheory.FintypeCat.hasSubobjectClassifier`,
  `CategoryTheory.FintypeCat.monoidalClosedOfCartesian`,
  `CategoryTheory.FintypeCat.monoidalClosed`,
  `CategoryTheory.FintypeCat.isElementaryTopos`,
  `CategoryTheory.FintypeCat.instIsElementaryTopos`.
- `CategoryTheory.Functor.hasRightKanExtension_discrete_of_finCategory`,
  `CategoryTheory.Functor.monoidalClosedOfFinCategory`,
  `CategoryTheory.Functor.subobjectClassifierOfFinCategory`,
  `CategoryTheory.Functor.hasSubobjectClassifier_of_finCategory`,
  `CategoryTheory.Functor.isElementaryTopos_of_finCategory`,
  `CategoryTheory.Functor.isElementaryTopos_finCategory_fintypeCat`.
- `CategoryTheory.subobjectTerminalFin2FintypeCatOrderIsoFin3`,
  `CategoryTheory.exists_dense_nontrivial_subobject_fin2_fintypeCat`.

## References

* David I. Spivak, *Functorial Data Migration*, arXiv:1009.1166 (2010) (source licensed under CC
  BY 3.0).
-/

public section

universe w v u v' u'

namespace CategoryTheory

open Category Limits MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Functor Categories into Sets -/

namespace Functor

section ToType

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]

/-- Subobject classifier on the covariant functor category `C ⥤ Type w` for an essentially small
category `C`, transported from the presheaf classifier on `(Cᵒᵖ)ᵒᵖ ⥤ Type w` along the double
opposite equivalence `opOpEquivalence C`. -/
noncomputable def subobjectClassifierToType : Subobject.Classifier (C ⥤ Type w) :=
  Subobject.Classifier.ofEquivalence
    (HasSubobjectClassifier.exists_classifier.some : Subobject.Classifier (Cᵒᵖᵒᵖ ⥤ Type w))
    (Equivalence.congrLeft (opOpEquivalence C))

/-- Every covariant functor category `C ⥤ Type w` on an essentially small category `C` has a
subobject classifier. -/
theorem hasSubobjectClassifier_toType : HasSubobjectClassifier (C ⥤ Type w) :=
  ⟨⟨subobjectClassifierToType⟩⟩

section LocalToTypeClosed

private noncomputable local instance instMonoidalClosedSmallModelToType :
    MonoidalClosed (SmallModel.{w} C ⥤ Type w) :=
  FunctorToTypes.monoidalClosed.{0, w, w}

/-- Cartesian closed (`MonoidalClosed`) structure on `C ⥤ Type w` for an essentially small
category `C`, transported from `SmallModel.{w} C ⥤ Type w` via `equivSmallModel.{w} C`. -/
@[instance_reducible]
noncomputable def monoidalClosedToType : MonoidalClosed (C ⥤ Type w) :=
  cartesianClosedOfEquiv (Equivalence.congrLeft (equivSmallModel.{w} C).symm)

end LocalToTypeClosed

section LocalToTypeTopos

private local instance instHasSubobjectClassifierToType : HasSubobjectClassifier (C ⥤ Type w) :=
  hasSubobjectClassifier_toType

private noncomputable local instance instMonoidalClosedToType : MonoidalClosed (C ⥤ Type w) :=
  monoidalClosedToType

/-- Every covariant functor category `C ⥤ Type w` on an essentially small category `C` is an
elementary topos. -/
theorem isElementaryTopos_toType : IsElementaryTopos (C ⥤ Type w) :=
  IsElementaryTopos.ofCartesianClosed

/-- Elementary topos instance for covariant functor categories `C ⥤ Type w` on an essentially
small category `C`. -/
instance instIsElementaryToposToType : IsElementaryTopos (C ⥤ Type w) :=
  isElementaryTopos_toType

/-- Every covariant functor category `C ⥤ Type w` on an essentially small category `C` is a
Heyting category. -/
theorem isHeytingCategory_toType : IsHeytingCategory (C ⥤ Type w) :=
  { }

end LocalToTypeTopos

end ToType

end Functor

/-! ### 2. The Category of Finite Sets as an Elementary Topos -/

namespace FintypeCat

/-- Explicit subobject classifier on `FintypeCat.{u}` with terminal domain
`FintypeCat.of (ULift.{u} PUnit.{1})`, truth-value object `FintypeCat.of (ULift.{u} Bool)`, truth
arrow `true`, and indicator characteristic maps. -/
@[expose, simps! Ω₀ Ω truth χ₀]
noncomputable def subobjectClassifier : Subobject.Classifier FintypeCat.{u} :=
  Subobject.Classifier.mkOfTerminalΩ₀
    (FintypeCat.of (ULift.{u} PUnit.{1}))
    (IsTerminal.ofUniqueHom
      (fun _ ↦ FintypeCat.homMk (Y := FintypeCat.of (ULift.{u} PUnit.{1}))
        fun _ ↦ ULift.up PUnit.unit)
      fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl)
    (FintypeCat.of (ULift.{u} Bool))
    (FintypeCat.homMk (X := FintypeCat.of (ULift.{u} PUnit.{1}))
      (Y := FintypeCat.of (ULift.{u} Bool)) fun _ ↦ ULift.up true)
    (fun {U X} m _ ↦ by
      classical
      exact FintypeCat.homMk (X := X) (Y := FintypeCat.of (ULift.{u} Bool))
        fun x ↦ ULift.up (decide (∃ a : U, m a = x)))
    (fun {U X} m hm ↦ by
      classical
      have hinj : Function.Injective m := fun a₁ a₂ h ↦ by
        have heq :
            FintypeCat.homMk (X := FintypeCat.of (ULift.{u} PUnit.{1})) (Y := U)
              (fun _ ↦ a₁) =
            FintypeCat.homMk (X := FintypeCat.of (ULift.{u} PUnit.{1})) (Y := U)
              (fun _ ↦ a₂) :=
          (cancel_mono m).mp (FintypeCat.hom_ext _ _ fun _ ↦ h)
        exact congrArg
          (fun f : FintypeCat.of (ULift.{u} PUnit.{1}) ⟶ U ↦ f ⟨PUnit.unit⟩) heq
      let tPUnit : IsTerminal (FintypeCat.of (ULift.{u} PUnit.{1})) :=
        IsTerminal.ofUniqueHom
          (fun _ ↦ FintypeCat.homMk (Y := FintypeCat.of (ULift.{u} PUnit.{1}))
            fun _ ↦ ULift.up PUnit.unit)
          fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl
      let χm : X ⟶ FintypeCat.of (ULift.{u} Bool) :=
        FintypeCat.homMk fun x ↦ ULift.up (decide (∃ a : U, m a = x))
      let t : FintypeCat.of (ULift.{u} PUnit.{1}) ⟶ FintypeCat.of (ULift.{u} Bool) :=
        FintypeCat.homMk fun _ ↦ ULift.up true
      have hw : m ≫ χm = tPUnit.from U ≫ t := by
        refine FintypeCat.hom_ext _ _ fun u ↦ ULift.ext ?_
        change decide (∃ a : U, m a = m u) = true
        exact decide_eq_true ⟨u, rfl⟩
      have hex (s : PullbackCone χm t) (w : s.pt) : ∃ a : U, m a = s.fst w := by
        have hs : (s.fst ≫ χm) w = (s.snd ≫ t) w := ConcreteCategory.congr_hom s.condition w
        have hd : decide (∃ a : U, m a = s.fst w) = true := congrArg ULift.down hs
        exact of_decide_eq_true hd
      refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ FintypeCat.homMk fun w ↦ Classical.choose (hex s w))
        (fun s ↦ FintypeCat.hom_ext _ _ fun w ↦ Classical.choose_spec (hex s w))
        (fun _ ↦ tPUnit.hom_ext _ _)
        (fun s k hk _ ↦ FintypeCat.hom_ext _ _ fun w ↦ hinj <|
          (ConcreteCategory.congr_hom hk w).trans (Classical.choose_spec (hex s w)).symm)⟩⟩)
    (fun {U X} m _ χ' hχ' ↦ by
      classical
      refine FintypeCat.hom_ext _ _ fun x ↦ ULift.ext ?_
      change (χ' x).down = decide (∃ a : U, m a = x)
      rw [eq_comm, Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨a, rfl⟩
        exact congrArg ULift.down (ConcreteCategory.congr_hom hχ'.w a)
      · intro hx
        let fx : FintypeCat.of (ULift.{u} PUnit.{1}) ⟶ X := FintypeCat.homMk fun _ ↦ x
        let fy : FintypeCat.of (ULift.{u} PUnit.{1}) ⟶ FintypeCat.of (ULift.{u} PUnit.{1}) :=
          FintypeCat.homMk fun _ ↦ ULift.up PUnit.unit
        have hcond : fx ≫ χ' = fy ≫
            FintypeCat.homMk (X := FintypeCat.of (ULift.{u} PUnit.{1}))
              (Y := FintypeCat.of (ULift.{u} Bool)) fun _ ↦ ULift.up true :=
          FintypeCat.hom_ext _ _ fun _ ↦ ULift.ext hx
        exact ⟨hχ'.lift fx fy hcond ⟨PUnit.unit⟩,
          ConcreteCategory.congr_hom (hχ'.lift_fst fx fy hcond) ⟨PUnit.unit⟩⟩)

/-- Characteristic map evaluation in `FintypeCat.subobjectClassifier`: `(χ m x).down = true` if
and only if `x` lies in the image of `m`. -/
@[simp, grind =]
theorem subobjectClassifier_χ_apply_down_eq_true_iff {U X : FintypeCat.{u}} (m : U ⟶ X)
    [Mono m] (x : X) :
    (subobjectClassifier.χ m x).down = true ↔ ∃ a : U, m a = x := by
  classical
  change (decide (∃ a : U, m a = x)) = true ↔ ∃ a : U, m a = x
  rw [decide_eq_true_eq]

/-- `FintypeCat.{u}` admits a subobject classifier. -/
theorem hasSubobjectClassifier : HasSubobjectClassifier FintypeCat.{u} :=
  ⟨⟨subobjectClassifier⟩⟩

private noncomputable def fintypeExpFunctor (A : FintypeCat.{u}) :
    FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj B := FintypeCat.of (A → B)
  map {B₁ B₂} g := FintypeCat.homMk (X := FintypeCat.of (A → B₁))
    (Y := FintypeCat.of (A → B₂)) fun φ a ↦ g (φ a)

private noncomputable def fintypePairMap [CartesianMonoidalCategory FintypeCat.{u}]
    {A X : FintypeCat.{u}} (a : A) (x : X) :
    FintypeCat.of (ULift.{u} PUnit.{1}) ⟶ (A ⊗ X : FintypeCat.{u}) :=
  lift
    (FintypeCat.homMk (X := FintypeCat.of (ULift.{u} PUnit.{1})) (Y := A) fun _ ↦ a)
    (FintypeCat.homMk (X := FintypeCat.of (ULift.{u} PUnit.{1})) (Y := X) fun _ ↦ x)

private noncomputable def fintypePair [CartesianMonoidalCategory FintypeCat.{u}]
    {A X : FintypeCat.{u}} (a : A) (x : X) : ↥(A ⊗ X : FintypeCat.{u}) :=
  fintypePairMap a x ⟨PUnit.unit⟩

private lemma fst_fintypePair [CartesianMonoidalCategory FintypeCat.{u}]
    {A X : FintypeCat.{u}} (a : A) (x : X) :
    (fst A X) (fintypePair a x) = a := by
  change (fintypePairMap a x ≫ fst A X) ⟨PUnit.unit⟩ = a
  rw [fintypePairMap, lift_fst]
  rfl

private lemma snd_fintypePair [CartesianMonoidalCategory FintypeCat.{u}]
    {A X : FintypeCat.{u}} (a : A) (x : X) :
    (snd A X) (fintypePair a x) = x := by
  change (fintypePairMap a x ≫ snd A X) ⟨PUnit.unit⟩ = x
  rw [fintypePairMap, lift_snd]
  rfl

private lemma fintypePair_fst_snd [CartesianMonoidalCategory FintypeCat.{u}]
    {A X : FintypeCat.{u}} (p : ↥(A ⊗ X : FintypeCat.{u})) :
    fintypePair ((fst A X) p) ((snd A X) p) = p := by
  have heq : fintypePairMap ((fst A X) p) ((snd A X) p) =
      FintypeCat.homMk (X := FintypeCat.of (ULift.{u} PUnit.{1}))
        (Y := (A ⊗ X : FintypeCat.{u})) (fun _ ↦ p) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [fintypePairMap, lift_fst]
      exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
    · rw [fintypePairMap, lift_snd]
      exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
  exact congrArg
    (fun f : FintypeCat.of (ULift.{u} PUnit.{1}) ⟶ (A ⊗ X : FintypeCat.{u}) ↦
      f ⟨PUnit.unit⟩) heq

private lemma tensorHom_fintypePair [CartesianMonoidalCategory FintypeCat.{u}]
    {A A' X X' : FintypeCat.{u}} (f : A ⟶ A') (g : X ⟶ X') (a : A) (x : X) :
    (f ⊗ₘ g) (fintypePair a x) = fintypePair (f a) (g x) := by
  have heq : fintypePairMap a x ≫ (f ⊗ₘ g) = fintypePairMap (f a) (g x) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, fintypePairMap, fintypePairMap, lift_fst_assoc, lift_fst]
      exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
    · rw [Category.assoc, tensorHom_snd, fintypePairMap, fintypePairMap, lift_snd_assoc, lift_snd]
      exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
  exact congrArg
    (fun h : FintypeCat.of (ULift.{u} PUnit.{1}) ⟶ (A' ⊗ X' : FintypeCat.{u}) ↦
      h ⟨PUnit.unit⟩) heq

private noncomputable def fintypeTensorAdj [CartesianMonoidalCategory FintypeCat.{u}]
    (A : FintypeCat.{u}) :
    tensorLeft A ⊣ fintypeExpFunctor A where
  unit :=
    { app X := FintypeCat.homMk (X := X) (Y := FintypeCat.of (A → ↥(A ⊗ X : FintypeCat.{u})))
        fun x a ↦ fintypePair a x
      naturality {X Y} f := FintypeCat.hom_ext _ _ fun x ↦ funext fun a ↦ by
        change fintypePair a (f x) = (A ◁ f) (fintypePair a x)
        rw [← id_tensorHom, tensorHom_fintypePair]
        rfl }
  counit :=
    { app Y := FintypeCat.homMk (X := (A ⊗ FintypeCat.of (A → Y) : FintypeCat.{u})) (Y := Y)
        fun p ↦ (snd A (FintypeCat.of (A → Y)) p) (fst A (FintypeCat.of (A → Y)) p)
      naturality {Y₁ Y₂} g := FintypeCat.hom_ext _ _ fun p ↦ by
        let q : ↥(A ⊗ (fintypeExpFunctor A).obj Y₂ : FintypeCat.{u}) :=
          (A ◁ (fintypeExpFunctor A).map g) p
        have hfst : (fst A ((fintypeExpFunctor A).obj Y₂)) q =
            (fst A ((fintypeExpFunctor A).obj Y₁)) p := by
          change ((A ◁ (fintypeExpFunctor A).map g) ≫
              fst A ((fintypeExpFunctor A).obj Y₂)) p =
            (fst A ((fintypeExpFunctor A).obj Y₁)) p
          rw [whiskerLeft_fst]
        have hsnd : (snd A ((fintypeExpFunctor A).obj Y₂)) q =
            (fintypeExpFunctor A).map g ((snd A ((fintypeExpFunctor A).obj Y₁)) p) := by
          change ((A ◁ (fintypeExpFunctor A).map g) ≫
              snd A ((fintypeExpFunctor A).obj Y₂)) p =
            (snd A ((fintypeExpFunctor A).obj Y₁) ≫ (fintypeExpFunctor A).map g) p
          rw [whiskerLeft_snd]
        change (snd A ((fintypeExpFunctor A).obj Y₂)) q
            ((fst A ((fintypeExpFunctor A).obj Y₂)) q) =
          g ((snd A ((fintypeExpFunctor A).obj Y₁)) p
            ((fst A ((fintypeExpFunctor A).obj Y₁)) p))
        rw [hfst, hsnd]
        rfl }
  left_triangle_components X := FintypeCat.hom_ext _ _ fun p ↦ by
    let uX : X ⟶ FintypeCat.of (A → ↥(A ⊗ X : FintypeCat.{u})) :=
      FintypeCat.homMk fun x a ↦ fintypePair a x
    let q : ↥(A ⊗ FintypeCat.of (A → ↥(A ⊗ X : FintypeCat.{u})) : FintypeCat.{u}) :=
      (A ◁ uX) p
    have hfst : (fst A (FintypeCat.of (A → ↥(A ⊗ X : FintypeCat.{u})))) q = (fst A X) p := by
      change ((A ◁ uX) ≫ fst _ _) p = (fst A X) p
      rw [whiskerLeft_fst]
    have hsnd : (snd A (FintypeCat.of (A → ↥(A ⊗ X : FintypeCat.{u})))) q =
        uX ((snd A X) p) := by
      change ((A ◁ uX) ≫ snd _ _) p = (snd A X ≫ uX) p
      rw [whiskerLeft_snd]
    change (snd A (FintypeCat.of (A → ↥(A ⊗ X : FintypeCat.{u})))) q
      ((fst A (FintypeCat.of (A → ↥(A ⊗ X : FintypeCat.{u})))) q) = p
    rw [hfst, hsnd]
    exact fintypePair_fst_snd p
  right_triangle_components Y := FintypeCat.hom_ext _ _ fun φ ↦ funext fun a ↦ by
    dsimp [fintypeExpFunctor] at φ ⊢
    change (snd A (FintypeCat.of (A → Y))) (fintypePair a φ)
      ((fst A (FintypeCat.of (A → Y))) (fintypePair a φ)) = φ a
    rw [fst_fintypePair, snd_fintypePair]

/-- Any `CartesianMonoidalCategory` structure on `FintypeCat.{u}` is `MonoidalClosed`, with
internal hom `FintypeCat.of (A → B)`. -/
@[instance_reducible]
noncomputable def monoidalClosedOfCartesian [CartesianMonoidalCategory FintypeCat.{u}] :
    MonoidalClosed FintypeCat.{u} where
  closed A := Closed.mk (fintypeExpFunctor A) (fintypeTensorAdj A)

section LocalFintypeClosed

private noncomputable local instance instCartesianFintypeCatLocal :
    CartesianMonoidalCategory FintypeCat.{u} :=
  CartesianMonoidalCategory.ofHasFiniteProducts

/-- `FintypeCat.{u}` is Cartesian closed with respect to
`CartesianMonoidalCategory.ofHasFiniteProducts`. -/
@[instance_reducible]
noncomputable def monoidalClosed :
    @MonoidalClosed FintypeCat.{u} _
      (CartesianMonoidalCategory.ofHasFiniteProducts (C := FintypeCat.{u})
        ).toSemiCartesianMonoidalCategory.toMonoidalCategory :=
  monoidalClosedOfCartesian

private noncomputable local instance instMonoidalClosedFintypeCatLocal :
    MonoidalClosed FintypeCat.{u} :=
  monoidalClosedOfCartesian

private local instance instHasSubobjectClassifierFintypeCatLocal :
    HasSubobjectClassifier FintypeCat.{u} :=
  hasSubobjectClassifier

/-- `FintypeCat.{u}` is an elementary topos. -/
theorem isElementaryTopos : IsElementaryTopos FintypeCat.{u} :=
  IsElementaryTopos.ofCartesianClosed

/-- Elementary topos instance for `FintypeCat.{u}`. -/
instance instIsElementaryTopos : IsElementaryTopos FintypeCat.{u} :=
  isElementaryTopos

end LocalFintypeClosed

end FintypeCat

/-! ### 3. Finite-Diagram Functor Categories into an Elementary Topos -/

namespace Functor

section FinCategoryClosed

variable {C : Type u} [SmallCategory C] [FinCategory C]
variable {S : Type u'} [Category.{v'} S]

private def structuredArrowDiscreteEquiv (c : C) :
    StructuredArrow c (Discrete.functor id) ≌ Discrete (Σ d : C, c ⟶ d) where
  functor :=
    { obj s := ⟨⟨s.right.as, s.hom⟩⟩
      map {s₁ s₂} φ := Discrete.eqToHom <| by
        cases s₁ with
        | mk l₁ r₁ h₁ =>
          cases s₂ with
          | mk l₂ r₂ h₂ =>
            cases l₁; cases l₂; cases r₁; cases r₂
            have hd := Discrete.eq_of_hom φ.right
            subst hd
            have hw := φ.w
            simp only [Discrete.functor_map_id, Category.comp_id] at hw
            subst hw
            rfl }
  inverse :=
    { obj x := StructuredArrow.mk (Y := (⟨x.as.1⟩ : Discrete C)) x.as.2
      map {x₁ x₂} φ := eqToHom <| by
        obtain ⟨⟨d₁, f₁⟩⟩ := x₁
        obtain ⟨⟨d₂, f₂⟩⟩ := x₂
        cases Discrete.eq_of_hom φ
        rfl }
  unitIso := NatIso.ofComponents
    (fun s ↦ eqToIso <| by
      cases s with
      | mk l r h =>
        cases l; cases r
        rfl)
    (fun {s₁ s₂} φ ↦ by
      cases s₁ with
      | mk l₁ r₁ h₁ =>
        cases s₂ with
        | mk l₂ r₂ h₂ =>
          cases l₁; cases l₂; cases r₁; cases r₂
          have hd := Discrete.eq_of_hom φ.right
          subst hd
          have hw := φ.w
          simp only [Discrete.functor_map_id, Category.comp_id] at hw
          subst hw
          ext
          exact Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun x ↦ eqToIso <| by obtain ⟨⟨d, f⟩⟩ := x; rfl)
    (fun {x₁ x₂} φ ↦ by
      obtain ⟨⟨d₁, f₁⟩⟩ := x₁
      obtain ⟨⟨d₂, f₂⟩⟩ := x₂
      cases Discrete.eq_of_hom φ
      simp)
  functor_unitIso_comp s := by
    cases s with
    | mk l r h =>
      cases l; cases r
      simp

private lemma hasLimit_structuredArrow_discrete [HasFiniteProducts S]
    (F : Discrete C ⥤ S) (c : C) :
    HasLimit (StructuredArrow.proj c (Discrete.functor id) ⋙ F) := by
  have _ : Finite (Σ d : C, c ⟶ d) := inferInstance
  have _ : HasLimitsOfShape (Discrete (Σ d : C, c ⟶ d)) S :=
    Limits.hasLimitsOfShape_discrete S (Σ d : C, c ⟶ d)
  have _ : HasLimitsOfShape (StructuredArrow c (Discrete.functor id)) S :=
    hasLimitsOfShape_of_equivalence (structuredArrowDiscreteEquiv c).symm
  infer_instance

section LocalPointwiseRan

private local instance instHasPointwiseRanDiscrete [HasFiniteProducts S] (F : Discrete C ⥤ S) :
    HasPointwiseRightKanExtension (Discrete.functor id) F :=
  fun c ↦ hasLimit_structuredArrow_discrete F c

/-- Every functor `F : Discrete C ⥤ S` from a finite category `C` into a category `S` with finite
products admits a pointwise right Kan extension along `Discrete.functor id`. -/
theorem hasRightKanExtension_discrete_of_finCategory [HasFiniteProducts S] (F : Discrete C ⥤ S) :
    (Discrete.functor id).HasRightKanExtension F :=
  RightExtension.IsPointwiseRightKanExtension.hasRightKanExtension
    (pointwiseRightKanExtensionIsPointwiseRightKanExtension (Discrete.functor id) F)

end LocalPointwiseRan

section LocalFinCategoryClosed

private noncomputable local instance instCartesianSLocal [IsElementaryTopos S] :
    CartesianMonoidalCategory S :=
  CartesianMonoidalCategory.ofHasFiniteProducts

private noncomputable local instance instMonoidalClosedSLocal [IsElementaryTopos S] :
    MonoidalClosed S where
  closed X :=
    have _ : (Limits.prod.functor.obj X).IsLeftAdjoint :=
      IsElementaryTopos.isLeftAdjoint_prod X
    have _ : (tensorLeft X).IsLeftAdjoint :=
      Functor.isLeftAdjoint_of_iso (CartesianMonoidalCategory.tensorLeftIsoProd X).symm
    { rightAdj := (tensorLeft X).rightAdjoint
      adj := Adjunction.ofIsLeftAdjoint (tensorLeft X) }

private local instance instRanDiscreteLocal [IsElementaryTopos S] :
    ∀ F : Discrete C ⥤ S, (Discrete.functor id).HasRightKanExtension F :=
  fun F ↦ hasRightKanExtension_discrete_of_finCategory F

private noncomputable local instance instFunctorClosedLocal [IsElementaryTopos S] :
    @MonoidalClosed (C ⥤ S) _
      (Functor.cartesianMonoidalCategory (J := C) (C := S)
        ).toSemiCartesianMonoidalCategory.toMonoidalCategory :=
  Functor.functorCategoryMonoidalClosed C S

/-- For any finite category `C` and elementary topos `S`, the functor category `C ⥤ S` is
Cartesian closed (`MonoidalClosed`) with respect to
`CartesianMonoidalCategory.ofHasFiniteProducts`. -/
@[instance_reducible]
noncomputable def monoidalClosedOfFinCategory [IsElementaryTopos S] :
    @MonoidalClosed (C ⥤ S) _
      (CartesianMonoidalCategory.ofHasFiniteProducts (C := C ⥤ S)
        ).toSemiCartesianMonoidalCategory.toMonoidalCategory :=
  @cartesianClosedOfEquiv (C ⥤ S) _
    (Functor.cartesianMonoidalCategory (J := C) (C := S))
    (C ⥤ S) _
    (CartesianMonoidalCategory.ofHasFiniteProducts (C := C ⥤ S))
    Equivalence.refl instFunctorClosedLocal

end LocalFinCategoryClosed

end FinCategoryClosed

section FinCategoryClassifier

variable {C : Type u} [SmallCategory C] [FinCategory C]
variable {S : Type u'} [Category.{v'} S] [IsElementaryTopos S]

private abbrev Idx₁ (c : C) : Type u := Σ d : C, c ⟶ d

private abbrev Idx₂ (c : C) : Type u := Σ d e : C, (c ⟶ d) × (d ⟶ e)

private noncomputable abbrev finProdObj (𝒞 : Subobject.Classifier S) (c : C) : S :=
  ∏ᶜ (fun _ : Idx₁ c ↦ 𝒞.Ω)

private noncomputable abbrev finRelObj (𝒞 : Subobject.Classifier S) (c : C) : S :=
  ∏ᶜ (fun _ : Idx₂ c ↦ 𝒞.Ω)

private noncomputable def finLhs (𝒞 : Subobject.Classifier S) (c : C) :
    finProdObj 𝒞 c ⟶ finRelObj 𝒞 c :=
  Pi.lift fun p ↦ Pi.π (fun _ : Idx₁ c ↦ 𝒞.Ω) ⟨p.1, p.2.2.1⟩

private noncomputable def finRhs (𝒞 : Subobject.Classifier S) (c : C) :
    finProdObj 𝒞 c ⟶ finRelObj 𝒞 c :=
  Pi.lift fun p ↦
    Limits.prod.lift
      (Pi.π (fun _ : Idx₁ c ↦ 𝒞.Ω) ⟨p.1, p.2.2.1⟩)
      (Pi.π (fun _ : Idx₁ c ↦ 𝒞.Ω) ⟨p.2.1, p.2.2.1 ≫ p.2.2.2⟩) ≫ 𝒞.conjHom

private noncomputable abbrev finOmegaObj (𝒞 : Subobject.Classifier S) (c : C) : S :=
  equalizer (finLhs 𝒞 c) (finRhs 𝒞 c)

private noncomputable abbrev finOmegaIota (𝒞 : Subobject.Classifier S) (c : C) :
    finOmegaObj 𝒞 c ⟶ finProdObj 𝒞 c :=
  equalizer.ι (finLhs 𝒞 c) (finRhs 𝒞 c)

private noncomputable def finReindex (𝒞 : Subobject.Classifier S) {c₁ c₂ : C} (h : c₁ ⟶ c₂) :
    finProdObj 𝒞 c₁ ⟶ finProdObj 𝒞 c₂ :=
  Pi.lift fun p ↦ Pi.π (fun _ : Idx₁ c₁ ↦ 𝒞.Ω) ⟨p.1, h ≫ p.2⟩

private lemma finOmegaIota_reindex_condition (𝒞 : Subobject.Classifier S)
    {c₁ c₂ : C} (h : c₁ ⟶ c₂) :
    (finOmegaIota 𝒞 c₁ ≫ finReindex 𝒞 h) ≫ finLhs 𝒞 c₂ =
      (finOmegaIota 𝒞 c₁ ≫ finReindex 𝒞 h) ≫ finRhs 𝒞 c₂ := by
  refine Pi.hom_ext _ _ fun ⟨d, e, f, g⟩ ↦ ?_
  have hcond := equalizer.condition (finLhs 𝒞 c₁) (finRhs 𝒞 c₁) =≫
    Pi.π (fun _ : Idx₂ c₁ ↦ 𝒞.Ω) ⟨d, e, h ≫ f, g⟩
  simp only [Category.assoc, finLhs, finReindex, finRhs, Pi.lift_comp_π,
    Limits.prod.comp_lift_assoc] at hcond ⊢
  exact hcond

private noncomputable def finOmegaMap (𝒞 : Subobject.Classifier S) {c₁ c₂ : C} (h : c₁ ⟶ c₂) :
    finOmegaObj 𝒞 c₁ ⟶ finOmegaObj 𝒞 c₂ :=
  equalizer.lift (finOmegaIota 𝒞 c₁ ≫ finReindex 𝒞 h) (finOmegaIota_reindex_condition 𝒞 h)

private lemma finOmegaMap_ι_π (𝒞 : Subobject.Classifier S) {c₁ c₂ : C} (h : c₁ ⟶ c₂)
    (d : C) (f : c₂ ⟶ d) :
    finOmegaMap 𝒞 h ≫ finOmegaIota 𝒞 c₂ ≫ Pi.π (fun _ : Idx₁ c₂ ↦ 𝒞.Ω) ⟨d, f⟩ =
      finOmegaIota 𝒞 c₁ ≫ Pi.π (fun _ : Idx₁ c₁ ↦ 𝒞.Ω) ⟨d, h ≫ f⟩ := by
  rw [← Category.assoc, finOmegaMap, equalizer.lift_ι, Category.assoc, finReindex, Pi.lift_comp_π]

private noncomputable abbrev finOmegaFunctor (𝒞 : Subobject.Classifier S) : C ⥤ S where
  obj c := finOmegaObj 𝒞 c
  map h := finOmegaMap 𝒞 h
  map_id c := by
    rw [← cancel_mono (finOmegaIota 𝒞 c), Category.id_comp]
    refine Pi.hom_ext _ _ fun ⟨d, f⟩ ↦ ?_
    rw [Category.assoc, finOmegaMap_ι_π, Category.id_comp]
  map_comp {c₁ c₂ c₃} h₁ h₂ := by
    rw [← cancel_mono (finOmegaIota 𝒞 c₃)]
    refine Pi.hom_ext _ _ fun ⟨d, f⟩ ↦ ?_
    simp only [Category.assoc, finOmegaMap_ι_π]

private lemma cancel_finOmegaIota (𝒞 : Subobject.Classifier S) {X : S} {c : C}
    {a b : X ⟶ (finOmegaFunctor 𝒞).obj c}
    (h : a ≫ finOmegaIota 𝒞 c = b ≫ finOmegaIota 𝒞 c) : a = b :=
  (cancel_mono (finOmegaIota 𝒞 c)).mp h

private lemma finOmegaFunctor_map_ι_π (𝒞 : Subobject.Classifier S) {c₁ c₂ : C} (h : c₁ ⟶ c₂)
    (d : C) (f : c₂ ⟶ d) :
    (finOmegaFunctor 𝒞).map h ≫ finOmegaIota 𝒞 c₂ ≫ Pi.π (fun _ : Idx₁ c₂ ↦ 𝒞.Ω) ⟨d, f⟩ =
      finOmegaIota 𝒞 c₁ ≫ Pi.π (fun _ : Idx₁ c₁ ↦ 𝒞.Ω) ⟨d, h ≫ f⟩ :=
  finOmegaMap_ι_π 𝒞 h d f

private lemma finTruth_condition (𝒞 : Subobject.Classifier S) (c : C) :
    Pi.lift (fun _ : Idx₁ c ↦ 𝒞.truth) ≫ finLhs 𝒞 c =
      Pi.lift (fun _ : Idx₁ c ↦ 𝒞.truth) ≫ finRhs 𝒞 c := by
  refine Pi.hom_ext _ _ fun ⟨d, e, f, g⟩ ↦ ?_
  simp only [Category.assoc]
  rw [finLhs, Pi.lift_comp_π, finRhs, Pi.lift_comp_π, Pi.lift_comp_π, ← Category.assoc,
    Limits.prod.comp_lift, Pi.lift_comp_π, Pi.lift_comp_π, 𝒞.conjHom_idem]

private noncomputable def finTruth (𝒞 : Subobject.Classifier S) :
    (Functor.const C).obj 𝒞.Ω₀ ⟶ finOmegaFunctor 𝒞 where
  app c := equalizer.lift (Pi.lift fun _ : Idx₁ c ↦ 𝒞.truth) (finTruth_condition 𝒞 c)
  naturality {c₁ c₂} h :=
    cancel_finOmegaIota 𝒞 <| Pi.hom_ext _ _ fun ⟨d, f⟩ ↦ by
      simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc]
      rw [finOmegaFunctor_map_ι_π, equalizer.lift_ι_assoc, Pi.lift_comp_π,
        equalizer.lift_ι_assoc, Pi.lift_comp_π]

private lemma finTruth_app_ι_π (𝒞 : Subobject.Classifier S) (c d : C) (f : c ⟶ d) :
    (finTruth 𝒞).app c ≫ finOmegaIota 𝒞 c ≫ Pi.π (fun _ : Idx₁ c ↦ 𝒞.Ω) ⟨d, f⟩ = 𝒞.truth := by
  change equalizer.lift _ _ ≫ finOmegaIota 𝒞 c ≫ Pi.π _ ⟨d, f⟩ = 𝒞.truth
  rw [equalizer.lift_ι_assoc, Pi.lift_comp_π]

private lemma finChi_condition (𝒞 : Subobject.Classifier S) {F G : C ⥤ S} (m : F ⟶ G) [Mono m]
    (c : C) :
    Pi.lift (fun p : Idx₁ c ↦ G.map p.2 ≫ 𝒞.χ (m.app p.1)) ≫ finLhs 𝒞 c =
      Pi.lift (fun p : Idx₁ c ↦ G.map p.2 ≫ 𝒞.χ (m.app p.1)) ≫ finRhs 𝒞 c := by
  refine Pi.hom_ext _ _ fun ⟨d, e, f, g⟩ ↦ ?_
  simp only [Category.assoc]
  rw [finLhs, Pi.lift_comp_π, finRhs, Pi.lift_comp_π, Pi.lift_comp_π, ← Category.assoc,
    Limits.prod.comp_lift, Pi.lift_comp_π, Pi.lift_comp_π]
  symm
  rw [← 𝒞.predEquiv_le_iff_conjHom, 𝒞.predEquiv_comp, 𝒞.predEquiv_comp,
    𝒞.predEquiv_χ, G.map_comp, Subobject.pullback_comp, ← 𝒞.predEquiv_comp]
  refine (Subobject.pullback (G.map f)).monotone ?_
  rw [𝒞.mk_le_predEquiv_iff, ← m.naturality_assoc, (𝒞.isPullback (m.app e)).w,
    ← 𝒞.trueConst_def, 𝒞.comp_trueConst]

private noncomputable def finChi (𝒞 : Subobject.Classifier S) {F G : C ⥤ S} (m : F ⟶ G) [Mono m] :
    G ⟶ finOmegaFunctor 𝒞 where
  app c := equalizer.lift (Pi.lift fun p : Idx₁ c ↦ G.map p.2 ≫ 𝒞.χ (m.app p.1))
    (finChi_condition 𝒞 m c)
  naturality {c₁ c₂} h :=
    cancel_finOmegaIota 𝒞 <| Pi.hom_ext _ _ fun ⟨d, f⟩ ↦ by
      simp only [Category.assoc]
      rw [finOmegaFunctor_map_ι_π, equalizer.lift_ι_assoc, Pi.lift_comp_π,
        equalizer.lift_ι_assoc, Pi.lift_comp_π, ← G.map_comp_assoc]

private lemma finChi_app_ι_π (𝒞 : Subobject.Classifier S) {F G : C ⥤ S} (m : F ⟶ G) [Mono m]
    (c d : C) (f : c ⟶ d) :
    (finChi 𝒞 m).app c ≫ finOmegaIota 𝒞 c ≫ Pi.π (fun _ : Idx₁ c ↦ 𝒞.Ω) ⟨d, f⟩ =
      G.map f ≫ 𝒞.χ (m.app d) := by
  change equalizer.lift _ _ ≫ finOmegaIota 𝒞 c ≫ Pi.π _ ⟨d, f⟩ = G.map f ≫ 𝒞.χ (m.app d)
  rw [equalizer.lift_ι_assoc, Pi.lift_comp_π]

private lemma finChi_isPullback (𝒞 : Subobject.Classifier S) {F G : C ⥤ S} (m : F ⟶ G) [Mono m] :
    IsPullback m ((Functor.isTerminalConst C 𝒞.isTerminalΩ₀).from F)
      (finChi 𝒞 m) (finTruth 𝒞) := by
  refine IsPullback.of_forall_isPullback_app fun c ↦ ?_
  have hw : m.app c ≫ (finChi 𝒞 m).app c =
      ((Functor.isTerminalConst C 𝒞.isTerminalΩ₀).from F).app c ≫ (finTruth 𝒞).app c := by
    refine cancel_finOmegaIota 𝒞 <| Pi.hom_ext _ _ fun ⟨d, f⟩ ↦ ?_
    simp only [Category.assoc]
    rw [finChi_app_ι_π, finTruth_app_ι_π, ← m.naturality_assoc, (𝒞.isPullback (m.app d)).w,
      ← Category.assoc, 𝒞.isTerminalΩ₀.hom_ext (F.map f ≫ 𝒞.χ₀ (F.obj d)) (𝒞.χ₀ (F.obj c)),
      𝒞.isTerminalΩ₀.hom_ext (((Functor.isTerminalConst C 𝒞.isTerminalΩ₀).from F).app c)
        (𝒞.χ₀ (F.obj c))]
  have hlim : IsLimit (PullbackCone.mk (m.app c)
      (((Functor.isTerminalConst C 𝒞.isTerminalΩ₀).from F).app c) hw) := by
    refine PullbackCone.IsLimit.mk hw
      (fun s ↦ (𝒞.isPullback (m.app c)).lift s.fst s.snd <| by
        have hs := s.condition =≫ (finOmegaIota 𝒞 c ≫ Pi.π (fun _ : Idx₁ c ↦ 𝒞.Ω) ⟨c, 𝟙 c⟩)
        simp only [Category.assoc] at hs
        rw [finChi_app_ι_π, finTruth_app_ι_π, G.map_id, Category.id_comp] at hs
        exact hs)
      (fun s ↦ (𝒞.isPullback (m.app c)).lift_fst _ _ _)
      (fun s ↦ 𝒞.isTerminalΩ₀.hom_ext _ _)
      (fun s k hk _ ↦ by
        rw [← cancel_mono (m.app c), hk, (𝒞.isPullback (m.app c)).lift_fst])
  exact ⟨⟨hw⟩, ⟨hlim⟩⟩

private lemma finChi_uniq (𝒞 : Subobject.Classifier S) {F G : C ⥤ S} (m : F ⟶ G) [Mono m]
    (χ' : G ⟶ finOmegaFunctor 𝒞)
    (hχ' : IsPullback m ((Functor.isTerminalConst C 𝒞.isTerminalΩ₀).from F) χ' (finTruth 𝒞)) :
    χ' = finChi 𝒞 m := by
  refine NatTrans.ext (funext fun c ↦ ?_)
  refine cancel_finOmegaIota 𝒞 <| Pi.hom_ext _ _ fun ⟨d, f⟩ ↦ ?_
  have hnat : χ'.app c ≫ finOmegaIota 𝒞 c ≫ Pi.π (fun _ : Idx₁ c ↦ 𝒞.Ω) ⟨d, f⟩ =
      G.map f ≫ χ'.app d ≫ finOmegaIota 𝒞 d ≫ Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨d, 𝟙 d⟩ := by
    have h1 := χ'.naturality f =≫ (finOmegaIota 𝒞 d ≫ Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨d, 𝟙 d⟩)
    simp only [Category.assoc, finOmegaMap_ι_π, Category.comp_id] at h1
    exact h1.symm
  simp only [Category.assoc]
  rw [finChi_app_ι_π, hnat]
  congr 1
  let φ : G.obj d ⟶ 𝒞.Ω := χ'.app d ≫ finOmegaIota 𝒞 d ≫ Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨d, 𝟙 d⟩
  refine 𝒞.uniq (m.app d) (χ₀' := 𝒞.χ₀ (F.obj d)) ?_
  have hsqd := hχ'.map ((evaluation C S).obj d)
  have hw : m.app d ≫ φ = 𝒞.χ₀ (F.obj d) ≫ 𝒞.truth := by
    have hwd := hsqd.w =≫ (finOmegaIota 𝒞 d ≫ Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨d, 𝟙 d⟩)
    dsimp [evaluation] at hwd
    simp only [Category.assoc] at hwd
    rw [finTruth_app_ι_π] at hwd
    exact hwd
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw ?_ ?_ (fun _ ↦ 𝒞.isTerminalΩ₀.hom_ext _ _) ?_⟩⟩
  · intro s
    have hs_all : s.fst ≫ χ'.app d = s.snd ≫ (finTruth 𝒞).app d := by
      refine cancel_finOmegaIota 𝒞 <| Pi.hom_ext _ _ fun ⟨e, g⟩ ↦ ?_
      have heq := equalizer.condition (finLhs 𝒞 d) (finRhs 𝒞 d) =≫
        Pi.π (fun _ : Idx₂ d ↦ 𝒞.Ω) ⟨d, e, 𝟙 d, g⟩
      have hL : finLhs 𝒞 d ≫ Pi.π (fun _ : Idx₂ d ↦ 𝒞.Ω) ⟨d, e, 𝟙 d, g⟩ =
          Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨d, 𝟙 d⟩ := by
        rw [finLhs, Pi.lift_comp_π]
      have hR : finRhs 𝒞 d ≫ Pi.π (fun _ : Idx₂ d ↦ 𝒞.Ω) ⟨d, e, 𝟙 d, g⟩ =
          Limits.prod.lift (Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨d, 𝟙 d⟩)
            (Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨e, g⟩) ≫ 𝒞.conjHom := by
        rw [finRhs, Pi.lift_comp_π, Category.id_comp]
      simp only [Category.assoc] at heq
      rw [hL, hR] at heq
      have hα := (s.fst ≫ χ'.app d) ≫= heq
      simp only [← Category.assoc] at hα
      rw [Limits.prod.comp_lift] at hα
      have hs0 : s.fst ≫ χ'.app d ≫ finOmegaIota 𝒞 d ≫
          Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨d, 𝟙 d⟩ = 𝒞.trueConst s.pt := by
        have hcond := s.condition
        dsimp [φ] at hcond
        rw [hcond, 𝒞.isTerminalΩ₀.hom_ext s.snd (𝒞.χ₀ s.pt), 𝒞.trueConst_def]
      have hα' : 𝒞.trueConst s.pt = Limits.prod.lift (𝒞.trueConst s.pt)
          (s.fst ≫ χ'.app d ≫ finOmegaIota 𝒞 d ≫ Pi.π (fun _ : Idx₁ d ↦ 𝒞.Ω) ⟨e, g⟩) ≫
          𝒞.conjHom := by
        simpa only [Category.assoc, hs0] using hα
      rw [𝒞.trueConst_conjHom] at hα'
      simp only [Category.assoc]
      rw [finTruth_app_ι_π, ← hα', 𝒞.isTerminalΩ₀.hom_ext s.snd (𝒞.χ₀ s.pt), 𝒞.trueConst_def]
    exact hsqd.lift s.fst s.snd hs_all
  · intro s
    exact hsqd.lift_fst _ _ _
  · intro s k hk _
    rw [← cancel_mono (m.app d), hk]
    exact (hsqd.lift_fst s.fst s.snd _).symm

/-- Explicit subobject classifier on the functor category `C ⥤ S` for any finite category `C`
and elementary topos `S`, constructed componentwise as equalizers inside finite products of
`𝒞.Ω` indexed by morphisms out of `c : C`. -/
noncomputable def subobjectClassifierOfFinCategory : Subobject.Classifier (C ⥤ S) :=
  let 𝒞 : Subobject.Classifier S := Classical.choice HasSubobjectClassifier.exists_classifier
  Subobject.Classifier.mkOfTerminalΩ₀
    ((Functor.const C).obj 𝒞.Ω₀)
    (Functor.isTerminalConst C 𝒞.isTerminalΩ₀)
    (finOmegaFunctor 𝒞)
    (finTruth 𝒞)
    (fun {_ _} m _ ↦ finChi 𝒞 m)
    (fun {_ _} m _ ↦ finChi_isPullback 𝒞 m)
    (fun {_ _} m _ χ' hχ' ↦ finChi_uniq 𝒞 m χ' hχ')

/-- For any finite category `C` and elementary topos `S`, the functor category `C ⥤ S` has a
subobject classifier. -/
theorem hasSubobjectClassifier_of_finCategory : HasSubobjectClassifier (C ⥤ S) :=
  ⟨⟨subobjectClassifierOfFinCategory⟩⟩

section LocalFinCategoryTopos

private noncomputable local instance instCartesianFinCatLocal :
    CartesianMonoidalCategory (C ⥤ S) :=
  CartesianMonoidalCategory.ofHasFiniteProducts

private noncomputable local instance instMonoidalClosedFinCatLocal :
    MonoidalClosed (C ⥤ S) :=
  monoidalClosedOfFinCategory

private local instance instHasSubobjectClassifierFinCatLocal :
    HasSubobjectClassifier (C ⥤ S) :=
  hasSubobjectClassifier_of_finCategory

/-- Every finite-diagram functor category `C ⥤ S` into an elementary topos `S` is an elementary
topos. -/
theorem isElementaryTopos_of_finCategory : IsElementaryTopos (C ⥤ S) :=
  IsElementaryTopos.ofCartesianClosed

/-- Every functor category `C ⥤ FintypeCat.{w}` on a finite category `C` is an elementary
topos. -/
theorem isElementaryTopos_finCategory_fintypeCat :
    IsElementaryTopos (C ⥤ FintypeCat.{w}) :=
  isElementaryTopos_of_finCategory

end LocalFinCategoryTopos

end FinCategoryClassifier

end Functor

/-! ### 4. Non-Boolean Separation Witness on Finite-Diagram Functors -/

section Fin2Witness

private noncomputable def fintypeTerminalPUnit0 :
    IsTerminal (FintypeCat.of PUnit.{1}) :=
  IsTerminal.ofUniqueHom (fun _ ↦ FintypeCat.homMk fun _ ↦ PUnit.unit)
    fun _ _ ↦ FintypeCat.hom_ext _ _ fun _ ↦ rfl

private def fin2SubobjectDiag (k : Fin 3) : Fin 2 ⥤ FintypeCat.{0} where
  obj i := FintypeCat.of { _u : PUnit.{1} // 2 ≤ i.val + k.val }
  map {i j} h := FintypeCat.homMk fun x ↦
    ⟨x.val, x.property.trans (Nat.add_le_add_right (Fin.le_def.mp (leOfHom h)) k.val)⟩

private def fin2SubobjectArrow (k : Fin 3) :
    fin2SubobjectDiag k ⟶ (Functor.const (Fin 2)).obj (FintypeCat.of PUnit.{1}) where
  app _ := FintypeCat.homMk fun x ↦ x.val

private lemma fin2SubobjectArrow_mono (k : Fin 3) : Mono (fin2SubobjectArrow k) := by
  rw [NatTrans.mono_iff_mono_app]
  intro i
  exact ⟨fun f g h ↦ FintypeCat.hom_ext _ _ fun x ↦
    Subtype.ext (ConcreteCategory.congr_hom h x)⟩

private lemma fin2Subobject_le_of_nonempty_imp
    {P : Fin 2 ⥤ FintypeCat.{0}} (hP : ∀ i : Fin 2, Subsingleton (P.obj i))
    {S₁ S₂ : Subobject P}
    (h : ∀ i : Fin 2,
      Nonempty ((S₁ : Fin 2 ⥤ FintypeCat.{0}).obj i) →
        Nonempty ((S₂ : Fin 2 ⥤ FintypeCat.{0}).obj i)) :
    S₁ ≤ S₂ := by
  classical
  have hsub : ∀ i : Fin 2, Subsingleton ((S₂ : Fin 2 ⥤ FintypeCat.{0}).obj i) := fun i ↦
    ⟨fun a b ↦ by
      have _ : Mono (S₂.arrow.app i) := inferInstance
      have hinj : Function.Injective (S₂.arrow.app i) := by
        intro x y hxy
        have heq :
            FintypeCat.homMk (X := FintypeCat.of PUnit.{1})
              (Y := (S₂ : Fin 2 ⥤ FintypeCat.{0}).obj i) (fun _ ↦ x) =
            FintypeCat.homMk (X := FintypeCat.of PUnit.{1})
              (Y := (S₂ : Fin 2 ⥤ FintypeCat.{0}).obj i) (fun _ ↦ y) :=
          (cancel_mono (S₂.arrow.app i)).mp (FintypeCat.hom_ext _ _ fun _ ↦ hxy)
        exact congrArg
          (fun f : FintypeCat.of PUnit.{1} ⟶ (S₂ : Fin 2 ⥤ FintypeCat.{0}).obj i ↦
            f PUnit.unit) heq
      exact hinj ((hP i).elim _ _)⟩
  let f : (S₁ : Fin 2 ⥤ FintypeCat.{0}) ⟶ (S₂ : Fin 2 ⥤ FintypeCat.{0}) :=
    { app i := FintypeCat.homMk fun x ↦ Classical.choice (h i ⟨x⟩)
      naturality {i j} u := FintypeCat.hom_ext _ _ fun _ ↦ (hsub j).elim _ _ }
  exact Subobject.le_of_comm f (NatTrans.ext (funext fun i ↦
    FintypeCat.hom_ext _ _ fun _ ↦ (hP i).elim _ _))

/-- Order isomorphism `Subobject (⊤_ (Fin 2 ⥤ FintypeCat.{0})) ≃o Fin 3` identifying the
subobject lattice of the terminal object in `Fin 2 ⥤ FintypeCat.{0}` with the three-element
chain `Fin 3` (`⊥ < M < ⊤`). -/
noncomputable def subobjectTerminalFin2FintypeCatOrderIsoFin3 :
    Subobject (⊤_ (Fin 2 ⥤ FintypeCat.{0})) ≃o Fin 3 := by
  classical
  let P : Fin 2 ⥤ FintypeCat.{0} := (Functor.const (Fin 2)).obj (FintypeCat.of PUnit.{1})
  let eT : ⊤_ (Fin 2 ⥤ FintypeCat.{0}) ≅ P :=
    terminalIsTerminal.uniqueUpToIso (Functor.isTerminalConst _ fintypeTerminalPUnit0)
  have eSub : Subobject (⊤_ (Fin 2 ⥤ FintypeCat.{0})) ≃o Subobject P :=
    OrderIso.ofHomInv ⟨(Subobject.pullback eT.inv).obj, (Subobject.pullback eT.inv).monotone⟩
      ⟨(Subobject.pullback eT.hom).obj, (Subobject.pullback eT.hom).monotone⟩
      (OrderHom.ext _ _ <| funext fun S ↦ by
        change (Subobject.pullback eT.inv).obj ((Subobject.pullback eT.hom).obj S) = S
        rw [← Subobject.pullback_comp, eT.inv_hom_id, Subobject.pullback_id])
      (OrderHom.ext _ _ <| funext fun S ↦ by
        change (Subobject.pullback eT.hom).obj ((Subobject.pullback eT.inv).obj S) = S
        rw [← Subobject.pullback_comp, eT.hom_inv_id, Subobject.pullback_id])
  let toFin : Subobject P → Fin 3 := fun S ↦
    if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 0) then 2
    else if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 1) then 1 else 0
  let ofFin : Fin 3 → Subobject P := fun k ↦
    have _ : Mono (fin2SubobjectArrow k) := fin2SubobjectArrow_mono k
    Subobject.mk (fin2SubobjectArrow k)
  have hmono : ∀ S : Subobject P,
      Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 0) →
        Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 1) := fun S ⟨x⟩ ↦
    ⟨(S : Fin 2 ⥤ FintypeCat.{0}).map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) x⟩
  have hmon_toFin : Monotone toFin := fun S₁ S₂ hle ↦ by
    let f : (S₁ : Fin 2 ⥤ FintypeCat.{0}) ⟶ (S₂ : Fin 2 ⥤ FintypeCat.{0}) :=
      Subobject.ofLE S₁ S₂ hle
    have map_ne : ∀ i,
        Nonempty ((S₁ : Fin 2 ⥤ FintypeCat.{0}).obj i) →
          Nonempty ((S₂ : Fin 2 ⥤ FintypeCat.{0}).obj i) :=
      fun i ⟨x⟩ ↦ ⟨f.app i x⟩
    dsimp [toFin]
    split_ifs with h10 h20 h21 h11 h20' h21'
    · decide
    · exact absurd (map_ne 0 h10) h20
    · exact absurd (map_ne 0 h10) h20
    · decide
    · decide
    · exact absurd (map_ne 1 h11) h21'
    all_goals decide
  have hmon_ofFin : Monotone ofFin := fun k₁ k₂ hk ↦ by
    have _ : Mono (fin2SubobjectArrow k₁) := fin2SubobjectArrow_mono k₁
    have _ : Mono (fin2SubobjectArrow k₂) := fin2SubobjectArrow_mono k₂
    let f : fin2SubobjectDiag k₁ ⟶ fin2SubobjectDiag k₂ :=
      { app i := FintypeCat.homMk fun x ↦
          ⟨x.val, x.property.trans (Nat.add_le_add_left (Fin.le_def.mp hk) i.val)⟩
        naturality _ _ _ := FintypeCat.hom_ext _ _ fun _ ↦ rfl }
    exact Subobject.mk_le_mk_of_comm f rfl
  have hleft : ∀ S : Subobject P, ofFin (toFin S) = S := fun S ↦ by
    have iff_ne (k : Fin 3) (i : Fin 2) :
        Nonempty ((ofFin k : Fin 2 ⥤ FintypeCat.{0}).obj i) ↔ 2 ≤ i.val + k.val := by
      have _ : Mono (fin2SubobjectArrow k) := fin2SubobjectArrow_mono k
      let iso := (Subobject.underlyingIso (fin2SubobjectArrow k)).app i
      exact ⟨fun ⟨x⟩ ↦ (iso.hom x).property, fun h ↦ ⟨iso.inv ⟨PUnit.unit, h⟩⟩⟩
    refine le_antisymm ?_ ?_ <;>
      refine fin2Subobject_le_of_nonempty_imp (fun _ ↦ ⟨fun _ _ ↦ rfl⟩) fun i ↦ ?_
    · rw [iff_ne]
      intro hle
      by_cases h0 : Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 0)
      · have hval : toFin S = 2 := ite_eq_left_iff.mpr fun hne ↦ absurd h0 hne
        fin_cases i
        · exact h0
        · exact hmono S h0
      · by_cases h1 : Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 1)
        · have hval : toFin S = 1 := by
            change (if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 0) then (2 : Fin 3)
              else if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 1) then 1 else 0) = 1
            rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h0),
              ite_eq_left_iff.mpr (fun ha ↦ absurd h1 ha)]
          rw [hval] at hle
          fin_cases i
          · exact absurd hle (by decide)
          · exact h1
        · have hval : toFin S = 0 := by
            change (if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 0) then (2 : Fin 3)
              else if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 1) then 1 else 0) = 0
            rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h0),
              ite_eq_right_iff.mpr (fun ha ↦ absurd ha h1)]
          rw [hval] at hle
          fin_cases i <;> exact absurd hle (by decide)
    · rw [iff_ne]
      intro hne
      by_cases h0 : Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 0)
      · have hval : toFin S = 2 := ite_eq_left_iff.mpr fun ha ↦ absurd h0 ha
        rw [hval]
        fin_cases i <;> decide
      · by_cases h1 : Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 1)
        · have hval : toFin S = 1 := by
            change (if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 0) then (2 : Fin 3)
              else if Nonempty ((S : Fin 2 ⥤ FintypeCat.{0}).obj 1) then 1 else 0) = 1
            rw [ite_eq_right_iff.mpr (fun ha ↦ absurd ha h0),
              ite_eq_left_iff.mpr (fun ha ↦ absurd h1 ha)]
          rw [hval]
          fin_cases i
          · exact absurd hne h0
          · decide
        · fin_cases i
          · exact absurd hne h0
          · exact absurd hne h1
  have hright : ∀ k : Fin 3, toFin (ofFin k) = k := fun k ↦ by
    have _ : Mono (fin2SubobjectArrow k) := fin2SubobjectArrow_mono k
    have iff_ne (i : Fin 2) :
        Nonempty ((ofFin k : Fin 2 ⥤ FintypeCat.{0}).obj i) ↔ 2 ≤ i.val + k.val := by
      let iso := (Subobject.underlyingIso (fin2SubobjectArrow k)).app i
      exact ⟨fun ⟨x⟩ ↦ (iso.hom x).property, fun h ↦ ⟨iso.inv ⟨PUnit.unit, h⟩⟩⟩
    change (if Nonempty ((ofFin k : Fin 2 ⥤ FintypeCat.{0}).obj 0) then (2 : Fin 3)
      else if Nonempty ((ofFin k : Fin 2 ⥤ FintypeCat.{0}).obj 1) then 1 else 0) = k
    fin_cases k
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((iff_ne 0).mp h) (by decide)),
        ite_eq_right_iff.mpr (fun h ↦ absurd ((iff_ne 1).mp h) (by decide))]
      rfl
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((iff_ne 0).mp h) (by decide)),
        ite_eq_left_iff.mpr (fun h ↦ absurd ((iff_ne 1).mpr (by decide)) h)]
      rfl
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((iff_ne 0).mpr (by decide)) h)]
      rfl
  exact eSub.trans (OrderIso.ofHomInv ⟨toFin, hmon_toFin⟩ ⟨ofFin, hmon_ofFin⟩
    (OrderHom.ext _ _ <| funext hright) (OrderHom.ext _ _ <| funext hleft))

/-- **Non-Boolean Finite-Diagram Separation Witness**: in the elementary topos
`Fin 2 ⥤ FintypeCat.{0}`, the terminal object admits a bottom subobject `B` and a nontrivial
proper dense subobject `M` (`B < M < ⊤`), showing that the subobject lattice is strictly
intuitionistic rather than Boolean. -/
theorem exists_dense_nontrivial_subobject_fin2_fintypeCat :
    ∃ B M : Subobject (⊤_ (Fin 2 ⥤ FintypeCat.{0})),
      (∀ K : Subobject (⊤_ (Fin 2 ⥤ FintypeCat.{0})), B ≤ K) ∧
        B < M ∧ M < ⊤ ∧
        ∀ K : Subobject (⊤_ (Fin 2 ⥤ FintypeCat.{0})), M ⊓ K = B → K = B := by
  let e := subobjectTerminalFin2FintypeCatOrderIsoFin3
  refine ⟨e.symm 0, e.symm 1, ?_, ?_, ?_, ?_⟩
  · intro K
    rw [← e.map_rel_iff, e.apply_symm_apply]
    exact Fin.zero_le _
  · rw [← e.lt_iff_lt, e.apply_symm_apply, e.apply_symm_apply]
    decide
  · rw [← e.lt_iff_lt, e.apply_symm_apply, map_top]
    decide
  · intro K hinf
    have h := congrArg e hinf
    rw [map_inf, e.apply_symm_apply, e.apply_symm_apply] at h
    have heK : e K = 0 := by
      have hk : e K = 0 ∨ e K = 1 ∨ e K = 2 := by omega
      rcases hk with hk | hk | hk
      · exact hk
      · rw [hk] at h; exact absurd h (by decide)
      · rw [hk] at h; exact absurd h (by decide)
    exact e.injective (heK.trans (e.apply_symm_apply 0).symm)

end Fin2Witness

end CategoryTheory
