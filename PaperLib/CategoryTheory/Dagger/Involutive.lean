module

public import PaperLib.CategoryTheory.Dagger.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import TauCeti.CategoryTheory.InvolutiveDual

/-!
# Achiral Involutive Categories and Bridge to Dagger Categories

This module develops achiral involutive categories (`CategoryTheory.InvolutiveCategory`),
consisting of a category `C` equipped with a contravariant endofunctor `dagger : Cᵒᵖ ⥤ C`, a natural
isomorphism `involutor : 𝟭 C ≅ dagger.rightOp ⋙ dagger`, and the coherence triangle
`Functor.IsInvolutiveDual dagger involutor`.

We establish:
- Basic involutive calculus (`daggerObj`, `daggerMap`, `involutorIso`, `daggerMap_involutive`,
  `daggerMap_involutorIso_inv`, `daggerMap_involutorIso_hom`), isomorphism/epimorphism/monomorphism
  duality (`daggerMapEquiv`, `daggerMapIso`, `isIso_daggerMap_iff`, `epi_daggerMap_iff`,
  `mono_daggerMap_iff`).
- The self-dual adjoint equivalence (`InvolutiveCategory.dualityEquivalence : Cᵒᵖ ≌ C`,
  `InvolutiveCategory.dualityEquivalenceSymm : C ≌ Cᵒᵖ`, and
  `InvolutiveCategory.rightOpAdjunction : dagger.rightOp ⊣ dagger`) together with
  equivalence/full/faithful instances on `dagger`.
- Opposite involutive categories (`InvolutiveCategory.instOpposite`).
- Strict involutive categories (`CategoryTheory.IsStrictInvolutive`) and the canonical equivalence
  between `DaggerCategory` structures (fixing the underlying category) and strict
  `InvolutiveCategory` structures (`DaggerCategory.toInvolutiveCategory`,
  `DaggerCategory.instIsStrictInvolutive`, `IsStrictInvolutive.toDaggerCategory`,
  `DaggerCategory.equivStrictInvolutive`).

## Main declarations

- `CategoryTheory.InvolutiveCategory`, `CategoryTheory.daggerObj`, `CategoryTheory.daggerMap`,
  `CategoryTheory.involutorIso`, `CategoryTheory.InvolutiveCategory.ext`.
- `CategoryTheory.InvolutiveCategory.isInvolutiveDual`,
  `CategoryTheory.InvolutiveCategory.dualityEquivalence`,
  `CategoryTheory.InvolutiveCategory.dualityEquivalenceSymm`,
  `CategoryTheory.InvolutiveCategory.rightOpAdjunction`.
- `CategoryTheory.daggerMapEquiv`, `CategoryTheory.daggerMapIso`,
  `CategoryTheory.InvolutiveCategory.instOpposite`.
- `CategoryTheory.IsStrictInvolutive`, `CategoryTheory.DaggerCategory.toInvolutiveCategory`,
  `CategoryTheory.DaggerCategory.instIsStrictInvolutive`,
  `CategoryTheory.IsStrictInvolutive.toDaggerCategory`,
  `CategoryTheory.DaggerCategory.equivStrictInvolutive`.

## References

* Robin Cockett, Durgesh Kumar, Priyaa Varshinee Srinivasan, *Unitary, Inner product, and Dagger
  categories*, arXiv:2603.27614 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open _root_.Opposite
open scoped DaggerCategory

universe v u

/-! ### Achiral involutive categories -/

/-- An achiral involutive category is a category `C` equipped with a contravariant endofunctor
`dagger : Cᵒᵖ ⥤ C` and a natural isomorphism `involutor : 𝟭 C ≅ dagger.rightOp ⋙ dagger`
satisfying the coherence triangle identity `Functor.IsInvolutiveDual dagger involutor`. -/
class InvolutiveCategory (C : Type u) [Category.{v} C] where
  /-- The contravariant involution functor `Cᵒᵖ ⥤ C`. -/
  dagger : Cᵒᵖ ⥤ C
  /-- The double-dual natural isomorphism `𝟭 C ≅ dagger.rightOp ⋙ dagger`. -/
  involutor : 𝟭 C ≅ dagger.rightOp ⋙ dagger
  /-- The coherence triangle identity `dagger.map (involutor.inv.app X).op ≫ ... = 𝟙 _`. -/
  triangle : Functor.IsInvolutiveDual dagger involutor := by cat_disch

namespace InvolutiveCategory

/-- Two `InvolutiveCategory` structures on `C` coincide whenever their `dagger` functors agree
and their forward `involutor` components agree up to `eqToHom`. -/
theorem ext {C : Type u} [Category.{v} C] {inst₁ inst₂ : InvolutiveCategory C}
    (hF : @InvolutiveCategory.dagger C _ inst₁ = @InvolutiveCategory.dagger C _ inst₂)
    (hη : ∀ X : C, (@InvolutiveCategory.involutor C _ inst₁).hom.app X =
      (@InvolutiveCategory.involutor C _ inst₂).hom.app X ≫ eqToHom (by rw [hF])) :
    inst₁ = inst₂ := by
  rcases inst₁ with ⟨F₁, η₁, t₁⟩
  rcases inst₂ with ⟨F₂, η₂, t₂⟩
  dsimp at hF hη
  subst hF
  congr 1
  ext X
  simpa using hη X

end InvolutiveCategory

section BasicAPI

variable {C : Type u} [Category.{v} C] [InvolutiveCategory C]

/-- Object-level involution `X ↦ X†` in an involutive category. -/
def daggerObj (X : C) : C :=
  (InvolutiveCategory.dagger (C := C)).obj (op X)

/-- Morphism-level contravariant involution `f† : Y† ⟶ X†` in an involutive category. -/
def daggerMap {X Y : C} (f : X ⟶ Y) : daggerObj Y ⟶ daggerObj X :=
  (InvolutiveCategory.dagger (C := C)).map f.op

/-- Component `η_X : X ≅ (X†)†` of the involutor natural isomorphism at `X`. -/
def involutorIso (X : C) : X ≅ daggerObj (daggerObj X) :=
  (InvolutiveCategory.involutor (C := C)).app X

/-- Definitional formula for `daggerObj`. -/
lemma daggerObj_def (X : C) : daggerObj X = (InvolutiveCategory.dagger (C := C)).obj (op X) :=
  rfl

/-- Definitional formula for `daggerMap`. -/
lemma daggerMap_def {X Y : C} (f : X ⟶ Y) :
    daggerMap f = (InvolutiveCategory.dagger (C := C)).map f.op :=
  rfl

/-- Definitional formula for `involutorIso`. -/
lemma involutorIso_def (X : C) :
    involutorIso X = (InvolutiveCategory.involutor (C := C)).app X :=
  rfl

/-- Applying `daggerMap` to an identity morphism yields the identity on `daggerObj`. -/
@[simp, grind =]
theorem daggerMap_id (X : C) : daggerMap (𝟙 X) = 𝟙 (daggerObj X) := by
  simp [daggerMap_def, daggerObj_def]

/-- `daggerMap` reverses composition of morphisms. -/
@[simp, grind =]
theorem daggerMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    daggerMap (f ≫ g) = daggerMap g ≫ daggerMap f :=
  (InvolutiveCategory.dagger (C := C)).map_comp g.op f.op

/-- Applying `daggerMap` to `eqToHom` yields the corresponding reversed `eqToHom`. -/
@[simp, grind =]
theorem daggerMap_eqToHom {X Y : C} (h : X = Y) :
    daggerMap (eqToHom h) = eqToHom (by rw [h]) := by
  subst h
  simp

/-- Naturality of `(involutorIso _).hom` with respect to double application of `daggerMap`. -/
@[reassoc]
theorem involutorIso_hom_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ (involutorIso Y).hom = (involutorIso X).hom ≫ daggerMap (daggerMap f) :=
  (InvolutiveCategory.involutor (C := C)).hom.naturality f

/-- Naturality of `(involutorIso _).inv` with respect to double application of `daggerMap`. -/
@[reassoc]
theorem involutorIso_inv_naturality {X Y : C} (f : X ⟶ Y) :
    daggerMap (daggerMap f) ≫ (involutorIso Y).inv = (involutorIso X).inv ≫ f :=
  (InvolutiveCategory.involutor (C := C)).inv.naturality f

/-- Double application of `daggerMap` is conjugation by `involutorIso`. -/
@[simp, grind =]
theorem daggerMap_involutive {X Y : C} (f : X ⟶ Y) :
    daggerMap (daggerMap f) = (involutorIso X).inv ≫ f ≫ (involutorIso Y).hom := by
  rw [← Category.id_comp (daggerMap (daggerMap f)), ← Iso.inv_hom_id (involutorIso X),
    Category.assoc, ← involutorIso_hom_naturality]

/-- The coherence triangle identity `daggerMap η_X⁻¹ ≫ η_{X†}⁻¹ = 𝟙 (X†)`. -/
@[reassoc]
theorem daggerMap_inv_comp_involutorIso_dagger_inv (X : C) :
    daggerMap (involutorIso X).inv ≫ (involutorIso (daggerObj X)).inv = 𝟙 (daggerObj X) :=
  InvolutiveCategory.triangle X

/-- Applying `daggerMap` to `(involutorIso X).inv` yields `(involutorIso (daggerObj X)).hom`. -/
@[simp, grind =]
theorem daggerMap_involutorIso_inv (X : C) :
    daggerMap (involutorIso X).inv = (involutorIso (daggerObj X)).hom := by
  rw [← Category.comp_id (daggerMap (involutorIso X).inv),
    ← Iso.inv_hom_id (involutorIso (daggerObj X)),
    ← Category.assoc, daggerMap_inv_comp_involutorIso_dagger_inv, Category.id_comp]

/-- Applying `daggerMap` to `(involutorIso X).hom` yields `(involutorIso (daggerObj X)).inv`. -/
@[simp, grind =]
theorem daggerMap_involutorIso_hom (X : C) :
    daggerMap (involutorIso X).hom = (involutorIso (daggerObj X)).inv := by
  rw [← Category.id_comp (daggerMap (involutorIso X).hom),
    ← Iso.inv_hom_id (involutorIso (daggerObj X)), Category.assoc]
  have h : (involutorIso (daggerObj X)).hom ≫ daggerMap (involutorIso X).hom =
      𝟙 (daggerObj X) := by
    rw [← daggerMap_involutorIso_inv, ← daggerMap_comp, Iso.hom_inv_id, daggerMap_id]
  rw [h, Category.comp_id]

/-- Composition `(involutorIso (daggerObj X)).inv ≫ daggerMap (involutorIso X).inv` is `𝟙 _`. -/
@[reassoc]
theorem involutorIso_dagger_inv_comp_daggerMap_inv (X : C) :
    (involutorIso (daggerObj X)).inv ≫ daggerMap (involutorIso X).inv =
      𝟙 (daggerObj (daggerObj (daggerObj X))) := by
  simp

/-- Composition `(involutorIso (daggerObj X)).hom ≫ daggerMap (involutorIso X).hom` is `𝟙 _`. -/
@[reassoc]
theorem involutorIso_dagger_hom_comp_daggerMap_hom (X : C) :
    (involutorIso (daggerObj X)).hom ≫ daggerMap (involutorIso X).hom = 𝟙 (daggerObj X) := by
  simp

/-- Composition `daggerMap (involutorIso X).hom ≫ (involutorIso (daggerObj X)).hom` is `𝟙 _`. -/
@[reassoc]
theorem daggerMap_hom_comp_involutorIso_dagger_hom (X : C) :
    daggerMap (involutorIso X).hom ≫ (involutorIso (daggerObj X)).hom =
      𝟙 (daggerObj (daggerObj (daggerObj X))) := by
  simp

namespace InvolutiveCategory

variable (C) in
/-- Projection of the `Functor.IsInvolutiveDual` condition for an involutive category `C`. -/
theorem isInvolutiveDual :
    Functor.IsInvolutiveDual (InvolutiveCategory.dagger (C := C))
      (InvolutiveCategory.involutor (C := C)) :=
  InvolutiveCategory.triangle

variable (C) in
/-- The canonical anti-equivalence `Cᵒᵖ ≌ C` induced by an involutive category structure. -/
def dualityEquivalence : Cᵒᵖ ≌ C :=
  Functor.dualityEquivalence (InvolutiveCategory.dagger (C := C))
    (InvolutiveCategory.involutor (C := C)) InvolutiveCategory.triangle

variable (C) in
/-- Definitional characterization of `InvolutiveCategory.dualityEquivalence`. -/
lemma dualityEquivalence_def :
    dualityEquivalence C =
      Functor.dualityEquivalence (InvolutiveCategory.dagger (C := C))
        (InvolutiveCategory.involutor (C := C)) InvolutiveCategory.triangle :=
  rfl

/-- Functor part of `InvolutiveCategory.dualityEquivalence C` is `InvolutiveCategory.dagger`. -/
@[simp, grind =]
theorem dualityEquivalence_functor :
    (dualityEquivalence C).functor = InvolutiveCategory.dagger (C := C) :=
  rfl

/-- Inverse part of `InvolutiveCategory.dualityEquivalence C` is `dagger.rightOp`. -/
@[simp, grind =]
theorem dualityEquivalence_inverse :
    (dualityEquivalence C).inverse =
      (InvolutiveCategory.dagger (C := C)).rightOp :=
  rfl

/-- Unit component of `InvolutiveCategory.dualityEquivalence C`. -/
@[simp, grind =]
theorem dualityEquivalence_unitIso_hom_app (X : Cᵒᵖ) :
    (dualityEquivalence C).unitIso.hom.app X =
      ((involutorIso X.unop).inv).op :=
  rfl

/-- Inverse unit component of `InvolutiveCategory.dualityEquivalence C`. -/
@[simp, grind =]
theorem dualityEquivalence_unitIso_inv_app (X : Cᵒᵖ) :
    (dualityEquivalence C).unitIso.inv.app X =
      ((involutorIso X.unop).hom).op :=
  rfl

/-- Counit component of `InvolutiveCategory.dualityEquivalence C`. -/
@[simp, grind =]
theorem dualityEquivalence_counitIso_hom_app (X : C) :
    (dualityEquivalence C).counitIso.hom.app X = (involutorIso X).inv :=
  rfl

/-- Inverse counit component of `InvolutiveCategory.dualityEquivalence C`. -/
@[simp, grind =]
theorem dualityEquivalence_counitIso_inv_app (X : C) :
    (dualityEquivalence C).counitIso.inv.app X = (involutorIso X).hom :=
  rfl

variable (C) in
/-- Symmetric orientation `C ≌ Cᵒᵖ` of `InvolutiveCategory.dualityEquivalence`, with unit and
counit components `(involutorIso _).hom`. -/
def dualityEquivalenceSymm : C ≌ Cᵒᵖ :=
  (dualityEquivalence C).symm

/-- Functor part of `InvolutiveCategory.dualityEquivalenceSymm C` is `dagger.rightOp`. -/
@[simp, grind =]
theorem dualityEquivalenceSymm_functor :
    (dualityEquivalenceSymm C).functor =
      (InvolutiveCategory.dagger (C := C)).rightOp :=
  rfl

/-- Inverse part of `InvolutiveCategory.dualityEquivalenceSymm C` is `dagger`. -/
@[simp, grind =]
theorem dualityEquivalenceSymm_inverse :
    (dualityEquivalenceSymm C).inverse =
      InvolutiveCategory.dagger (C := C) :=
  rfl

/-- Forward unit component of `InvolutiveCategory.dualityEquivalenceSymm C` is `ι_X`. -/
@[simp, grind =]
theorem dualityEquivalenceSymm_unitIso_hom_app (X : C) :
    (dualityEquivalenceSymm C).unitIso.hom.app X = (involutorIso X).hom :=
  rfl

/-- Forward counit component of `InvolutiveCategory.dualityEquivalenceSymm C` is
`((involutorIso X.unop).hom).op`. -/
@[simp, grind =]
theorem dualityEquivalenceSymm_counitIso_hom_app (X : Cᵒᵖ) :
    (dualityEquivalenceSymm C).counitIso.hom.app X =
      ((involutorIso X.unop).hom).op :=
  rfl

variable (C) in
/-- The adjunction `(dagger).rightOp ⊣ dagger` induced by an involutive category structure, whose
unit at `X` is `(involutorIso X).hom` and whose counit at `op X` is `((involutorIso X).hom).op`. -/
def rightOpAdjunction :
    (InvolutiveCategory.dagger (C := C)).rightOp ⊣ (InvolutiveCategory.dagger (C := C)) :=
  (dualityEquivalenceSymm C).toAdjunction

/-- Unit component of `InvolutiveCategory.rightOpAdjunction C`. -/
@[simp, grind =]
theorem rightOpAdjunction_unit_app (X : C) :
    (rightOpAdjunction C).unit.app X = (involutorIso X).hom :=
  rfl

/-- Counit component of `InvolutiveCategory.rightOpAdjunction C`. -/
@[simp, grind =]
theorem rightOpAdjunction_counit_app (X : Cᵒᵖ) :
    (rightOpAdjunction C).counit.app X = ((involutorIso X.unop).hom).op :=
  rfl

/-- In an involutive category, `dagger : Cᵒᵖ ⥤ C` is an equivalence of categories. -/
instance instIsEquivalenceDagger :
    (InvolutiveCategory.dagger (C := C)).IsEquivalence :=
  (dualityEquivalence C).isEquivalence_functor

/-- In an involutive category, `dagger : Cᵒᵖ ⥤ C` is faithful. -/
instance instFaithfulDagger :
    (InvolutiveCategory.dagger (C := C)).Faithful :=
  inferInstance

/-- In an involutive category, `dagger : Cᵒᵖ ⥤ C` is full. -/
instance instFullDagger : (InvolutiveCategory.dagger (C := C)).Full :=
  inferInstance

/-- In an involutive category, `dagger : Cᵒᵖ ⥤ C` is essentially surjective. -/
instance instEssSurjDagger :
    (InvolutiveCategory.dagger (C := C)).EssSurj :=
  inferInstance

end InvolutiveCategory

/-- The canonical bijection `(X ⟶ Y) ≃ (daggerObj Y ⟶ daggerObj X)` given by `daggerMap`. -/
@[simps]
def daggerMapEquiv (X Y : C) : (X ⟶ Y) ≃ (daggerObj Y ⟶ daggerObj X) where
  toFun := daggerMap
  invFun g := (involutorIso X).hom ≫ daggerMap g ≫ (involutorIso Y).inv
  left_inv f := by simp
  right_inv g := by simp

/-- `daggerMap` is injective on hom-sets. -/
theorem daggerMap_injective {X Y : C} :
    Function.Injective (daggerMap (C := C) (X := X) (Y := Y)) :=
  (daggerMapEquiv X Y).injective

/-- `daggerMap` is surjective onto `(daggerObj Y ⟶ daggerObj X)`. -/
theorem daggerMap_surjective {X Y : C} :
    Function.Surjective (daggerMap (C := C) (X := X) (Y := Y)) :=
  (daggerMapEquiv X Y).surjective

/-- `daggerMap` is bijective onto `(daggerObj Y ⟶ daggerObj X)`. -/
theorem daggerMap_bijective {X Y : C} :
    Function.Bijective (daggerMap (C := C) (X := X) (Y := Y)) :=
  (daggerMapEquiv X Y).bijective

/-- Injectivity equivalence for `daggerMap`: `daggerMap f = daggerMap g ↔ f = g`. -/
@[simp, grind =]
theorem daggerMap_inj {X Y : C} {f g : X ⟶ Y} : daggerMap f = daggerMap g ↔ f = g :=
  (daggerMapEquiv X Y).apply_eq_iff_eq

/-- `daggerMap` preserves isomorphisms. -/
instance daggerMap_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso (daggerMap f) :=
  inferInstanceAs (IsIso ((InvolutiveCategory.dagger (C := C)).map f.op))

/-- `daggerMap f` is an isomorphism if and only if `f` is an isomorphism. -/
@[simp, grind =]
theorem isIso_daggerMap_iff {X Y : C} (f : X ⟶ Y) : IsIso (daggerMap f) ↔ IsIso f := by
  constructor
  · intro _
    have h₂ : IsIso (daggerMap (daggerMap f)) := inferInstance
    rw [daggerMap_involutive] at h₂
    have h₃ : IsIso ((involutorIso X).hom ≫
        ((involutorIso X).inv ≫ f ≫ (involutorIso Y).hom) ≫ (involutorIso Y).inv) :=
      inferInstance
    simpa using h₃
  · intro _
    infer_instance

/-- The inverse of `daggerMap f` is `daggerMap (inv f)`. -/
@[simp, grind =]
theorem daggerMap_inv {X Y : C} (f : X ⟶ Y) [IsIso f] :
    daggerMap (inv f) = inv (daggerMap f) := by
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← daggerMap_comp, IsIso.inv_hom_id, daggerMap_id]

/-- An isomorphism `X ≅ Y` induces an isomorphism `daggerObj Y ≅ daggerObj X`. -/
@[simps]
def daggerMapIso {X Y : C} (e : X ≅ Y) : daggerObj Y ≅ daggerObj X where
  hom := daggerMap e.hom
  inv := daggerMap e.inv
  hom_inv_id := by rw [← daggerMap_comp, e.inv_hom_id, daggerMap_id]
  inv_hom_id := by rw [← daggerMap_comp, e.hom_inv_id, daggerMap_id]

/-- `daggerMap` sends monomorphisms to epimorphisms. -/
instance instEpiDaggerMap {X Y : C} (f : X ⟶ Y) [Mono f] : Epi (daggerMap f) where
  left_cancellation g h hgh := by
    apply daggerMap_injective
    have hgh' : (daggerMap g ≫ (involutorIso X).inv ≫ f) ≫ (involutorIso Y).hom =
        (daggerMap h ≫ (involutorIso X).inv ≫ f) ≫ (involutorIso Y).hom := by
      simpa only [daggerMap_comp, daggerMap_involutive, Category.assoc] using
        congrArg daggerMap hgh
    have hgh'' : (daggerMap g ≫ (involutorIso X).inv) ≫ f =
        (daggerMap h ≫ (involutorIso X).inv) ≫ f := by
      simpa only [Category.assoc] using (cancel_mono (involutorIso Y).hom).mp hgh'
    exact (cancel_mono (involutorIso X).inv).mp ((cancel_mono f).mp hgh'')

/-- `daggerMap` sends epimorphisms to monomorphisms. -/
instance instMonoDaggerMap {X Y : C} (f : X ⟶ Y) [Epi f] : Mono (daggerMap f) where
  right_cancellation g h hgh := by
    apply daggerMap_injective
    have hgh' : (involutorIso X).inv ≫ f ≫ (involutorIso Y).hom ≫ daggerMap g =
        (involutorIso X).inv ≫ f ≫ (involutorIso Y).hom ≫ daggerMap h := by
      simpa only [daggerMap_comp, daggerMap_involutive, Category.assoc] using
        congrArg daggerMap hgh
    exact (cancel_epi (involutorIso Y).hom).mp
      ((cancel_epi f).mp ((cancel_epi (involutorIso X).inv).mp hgh'))

/-- `daggerMap f` is an epimorphism if and only if `f` is a monomorphism. -/
@[simp, grind =]
theorem epi_daggerMap_iff {X Y : C} (f : X ⟶ Y) : Epi (daggerMap f) ↔ Mono f := by
  constructor
  · intro _
    have hmono : Mono (daggerMap (daggerMap f)) := inferInstance
    rw [daggerMap_involutive] at hmono
    have hcomp : Mono ((involutorIso X).hom ≫
        ((involutorIso X).inv ≫ f ≫ (involutorIso Y).hom) ≫ (involutorIso Y).inv) :=
      mono_comp _ _
    simpa using hcomp
  · intro _
    infer_instance

/-- `daggerMap f` is a monomorphism if and only if `f` is an epimorphism. -/
@[simp, grind =]
theorem mono_daggerMap_iff {X Y : C} (f : X ⟶ Y) : Mono (daggerMap f) ↔ Epi f := by
  constructor
  · intro _
    have hepi : Epi (daggerMap (daggerMap f)) := inferInstance
    rw [daggerMap_involutive] at hepi
    have hcomp : Epi ((involutorIso X).hom ≫
        ((involutorIso X).inv ≫ f ≫ (involutorIso Y).hom) ≫ (involutorIso Y).inv) :=
      epi_comp _ _
    simpa using hcomp
  · intro _
    infer_instance

/-! ### Opposite involutive category -/

namespace InvolutiveCategory

/-- The opposite category `Cᵒᵖ` of an involutive category `C` inherits a canonical involutive
category structure with `dagger := (InvolutiveCategory.dagger (C := C)).op` and
`involutor := NatIso.op (InvolutiveCategory.involutor (C := C)).symm`. -/
instance instOpposite : InvolutiveCategory Cᵒᵖ where
  dagger := (InvolutiveCategory.dagger (C := C)).op
  involutor := NatIso.op (InvolutiveCategory.involutor (C := C)).symm
  triangle X := Quiver.Hom.unop_inj (by
    change (involutorIso (daggerObj X.unop)).hom ≫ daggerMap (involutorIso X.unop).hom =
      𝟙 (daggerObj X.unop)
    exact involutorIso_dagger_hom_comp_daggerMap_hom X.unop)

end InvolutiveCategory

/-- Object-level involution in `Cᵒᵖ` commutes with `op`. -/
@[simp, grind =]
theorem daggerObj_op (X : C) : daggerObj (op X) = op (daggerObj X) :=
  rfl

/-- Unwrapping `daggerObj` in `Cᵒᵖ` commutes with `unop`. -/
@[simp, grind =]
theorem unop_daggerObj (X : Cᵒᵖ) : (daggerObj X).unop = daggerObj X.unop :=
  rfl

/-- Morphism-level involution in `Cᵒᵖ` commutes with `op`. -/
@[simp, grind =]
theorem daggerMap_op {X Y : C} (f : X ⟶ Y) : daggerMap f.op = (daggerMap f).op :=
  rfl

/-- Unwrapping `daggerMap` in `Cᵒᵖ` commutes with `unop`. -/
@[simp, grind =]
theorem unop_daggerMap {X Y : Cᵒᵖ} (f : X ⟶ Y) : (daggerMap f).unop = daggerMap f.unop :=
  rfl

/-- Forward component of `involutorIso` at `op X` equals `((involutorIso X).inv).op`. -/
@[simp, grind =]
theorem involutorIso_op_hom (X : C) : (involutorIso (op X)).hom = ((involutorIso X).inv).op :=
  rfl

/-- Inverse component of `involutorIso` at `op X` equals `((involutorIso X).hom).op`. -/
@[simp, grind =]
theorem involutorIso_op_inv (X : C) : (involutorIso (op X)).inv = ((involutorIso X).hom).op :=
  rfl

/-- Unwrapping `(involutorIso X).hom` in `Cᵒᵖ` gives `(involutorIso X.unop).inv`. -/
@[simp, grind =]
theorem unop_involutorIso_hom (X : Cᵒᵖ) :
    ((involutorIso X).hom).unop = (involutorIso X.unop).inv :=
  rfl

/-- Unwrapping `(involutorIso X).inv` in `Cᵒᵖ` gives `(involutorIso X.unop).hom`. -/
@[simp, grind =]
theorem unop_involutorIso_inv (X : Cᵒᵖ) :
    ((involutorIso X).inv).unop = (involutorIso X.unop).hom :=
  rfl

end BasicAPI

/-! ### Strict involutive categories and bridge to `DaggerCategory` -/

/-- An involutive category `C` is strict if `daggerObj` is strictly the identity on objects
and the forward components of `involutorIso` are given by `eqToHom`. -/
class IsStrictInvolutive (C : Type u) [Category.{v} C] [InvolutiveCategory C] : Prop where
  /-- Every object is strictly equal to its `daggerObj`. -/
  daggerObj_eq (X : C) : daggerObj X = X
  /-- Each forward component `(involutorIso X).hom` is the canonical `eqToHom`. -/
  involutorIso_hom_eq (X : C) :
    (involutorIso X).hom = eqToHom (by rw [daggerObj_eq, daggerObj_eq])

namespace IsStrictInvolutive

variable {C : Type u} [Category.{v} C] [InvolutiveCategory C]

/-- In a strict involutive category, `(involutorIso X).inv` is also the canonical `eqToHom`. -/
theorem involutorIso_inv_eq [IsStrictInvolutive C] (X : C) :
    (involutorIso X).inv = eqToHom (by rw [daggerObj_eq, daggerObj_eq]) := by
  rw [← Category.id_comp (eqToHom _), ← Iso.inv_hom_id (involutorIso X), Category.assoc,
    IsStrictInvolutive.involutorIso_hom_eq, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Double application of `daggerMap` conjugated by `eqToHom` is the identity on morphisms in a
strict involutive category. -/
theorem eqToHom_daggerMap_daggerMap_eqToHom [IsStrictInvolutive C] {X Y : C} (f : X ⟶ Y) :
    eqToHom (by rw [IsStrictInvolutive.daggerObj_eq, IsStrictInvolutive.daggerObj_eq]) ≫
      daggerMap (daggerMap f) ≫
      eqToHom (by rw [IsStrictInvolutive.daggerObj_eq, IsStrictInvolutive.daggerObj_eq]) = f := by
  rw [daggerMap_involutive, IsStrictInvolutive.involutorIso_inv_eq,
    IsStrictInvolutive.involutorIso_hom_eq]
  simp

/-- Iterating the `eqToHom`-conjugated `daggerMap` operation in a strict involutive category
returns the original morphism `f`. -/
theorem eqToHom_daggerMap_eqToHom [IsStrictInvolutive C] {X Y : C} (f : X ⟶ Y) :
    eqToHom (IsStrictInvolutive.daggerObj_eq X).symm ≫
      daggerMap (eqToHom (IsStrictInvolutive.daggerObj_eq Y).symm ≫
        daggerMap f ≫ eqToHom (IsStrictInvolutive.daggerObj_eq X)) ≫
      eqToHom (IsStrictInvolutive.daggerObj_eq Y) = f := by
  simp [IsStrictInvolutive.involutorIso_inv_eq, IsStrictInvolutive.involutorIso_hom_eq]

/-- The opposite category of a strict involutive category is strict involutive. -/
instance instOpposite [IsStrictInvolutive C] : IsStrictInvolutive Cᵒᵖ where
  daggerObj_eq X := by
    rw [← op_unop X, daggerObj_op, IsStrictInvolutive.daggerObj_eq]
  involutorIso_hom_eq X := Quiver.Hom.unop_inj (by
    have unop_eqToHom_aux {A B : Cᵒᵖ} (h : A = B) :
        (eqToHom h).unop = eqToHom (congrArg unop h.symm) := by
      subst h
      rfl
    rw [unop_involutorIso_hom, IsStrictInvolutive.involutorIso_inv_eq, unop_eqToHom_aux]
    rfl)

end IsStrictInvolutive

namespace DaggerCategory

/-- Every `DaggerCategory` is canonically an involutive category with `dagger.obj (op X) := X`
definitionally, `dagger.map f := f.unop†`, and `involutor` given componentwise by `Iso.refl`. -/
@[instance_reducible, instance 100]
def toInvolutiveCategory (D : Type u) [DaggerCategory.{v} D] : InvolutiveCategory D where
  dagger :=
    { obj := fun X ↦ X.unop
      map := fun f ↦ f.unop†
      map_id := fun X ↦ DaggerCategory.dagger_id X.unop
      map_comp := fun f g ↦ DaggerCategory.dagger_comp g.unop f.unop }
  involutor := NatIso.ofComponents (fun X ↦ Iso.refl X) (by simp)
  triangle X := by simp

/-- In a `DaggerCategory`, `dagger.obj X` equals `X.unop`. -/
@[simp, grind =]
theorem dagger_obj {D : Type u} [DaggerCategory.{v} D] (X : Dᵒᵖ) :
    (InvolutiveCategory.dagger (C := D)).obj X = X.unop :=
  rfl

/-- In a `DaggerCategory`, `dagger.map f` equals `f.unop†`. -/
@[simp, grind =]
theorem dagger_map {D : Type u} [DaggerCategory.{v} D] {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (InvolutiveCategory.dagger (C := D)).map f = f.unop† :=
  rfl

/-- In a `DaggerCategory`, `daggerObj X` equals `X`. -/
@[simp, grind =]
theorem daggerObj_eq {D : Type u} [DaggerCategory.{v} D] (X : D) : daggerObj X = X :=
  rfl

/-- In a `DaggerCategory`, `daggerMap f` equals `f†`. -/
@[simp, grind =]
theorem daggerMap_eq {D : Type u} [DaggerCategory.{v} D] {X Y : D} (f : X ⟶ Y) :
    daggerMap f = f† :=
  rfl

/-- In a `DaggerCategory`, `involutorIso X` equals `Iso.refl X`. -/
@[simp, grind =]
theorem involutorIso_eq {D : Type u} [DaggerCategory.{v} D] (X : D) :
    involutorIso X = Iso.refl X :=
  rfl

/-- Forward component of `involutorIso X` in a `DaggerCategory` is `𝟙 X`. -/
@[simp, grind =]
lemma involutorIso_hom {D : Type u} [DaggerCategory.{v} D] (X : D) :
    (involutorIso X).hom = 𝟙 X :=
  rfl

/-- Inverse component of `involutorIso X` in a `DaggerCategory` is `𝟙 X`. -/
@[simp, grind =]
lemma involutorIso_inv {D : Type u} [DaggerCategory.{v} D] (X : D) :
    (involutorIso X).inv = 𝟙 X :=
  rfl

/-- Every `DaggerCategory` is strictly involutive. -/
instance instIsStrictInvolutive (D : Type u) [DaggerCategory.{v} D] : IsStrictInvolutive D where
  daggerObj_eq _ := rfl
  involutorIso_hom_eq _ := rfl

end DaggerCategory

namespace IsStrictInvolutive

/-- Construct a `DaggerCategory` structure from a strict `InvolutiveCategory` structure by
conjugating `daggerMap` along `IsStrictInvolutive.daggerObj_eq`. -/
@[instance_reducible]
def toDaggerCategory (D : Type u) [Category.{v} D]
    [InvolutiveCategory D] [IsStrictInvolutive D] : DaggerCategory.{v} D where
  dagger {X Y} f :=
    eqToHom (IsStrictInvolutive.daggerObj_eq Y).symm ≫
      daggerMap f ≫ eqToHom (IsStrictInvolutive.daggerObj_eq X)
  dagger_id X := by simp
  dagger_comp f g := by simp
  dagger_dagger f := IsStrictInvolutive.eqToHom_daggerMap_eqToHom f

/-- Definitional formula for `dagger` in `IsStrictInvolutive.toDaggerCategory`. -/
lemma toDaggerCategory_dagger {D : Type u} [Category.{v} D]
    [InvolutiveCategory D] [IsStrictInvolutive D] {X Y : D} (f : X ⟶ Y) :
    @DaggerCategory.dagger D (IsStrictInvolutive.toDaggerCategory D) X Y f =
      eqToHom (IsStrictInvolutive.daggerObj_eq Y).symm ≫
        daggerMap f ≫ eqToHom (IsStrictInvolutive.daggerObj_eq X) :=
  rfl

end IsStrictInvolutive

namespace DaggerCategory

/-- Round-trip identity: converting a `DaggerCategory` to a strict `InvolutiveCategory` and back
via `IsStrictInvolutive.toDaggerCategory` recovers the original `DaggerCategory` structure. -/
@[simp, grind =]
theorem toDaggerCategory_eq (D : Type u) [inst : DaggerCategory.{v} D] :
    @IsStrictInvolutive.toDaggerCategory D inst.toCategory
      (DaggerCategory.toInvolutiveCategory D) (DaggerCategory.instIsStrictInvolutive D) = inst := by
  cases inst with
  | mk dag hid hcomp hdd =>
    dsimp only [IsStrictInvolutive.toDaggerCategory]
    congr 1
    funext X Y f
    change eqToHom rfl ≫ dag f ≫ eqToHom rfl = dag f
    simp

end DaggerCategory

namespace IsStrictInvolutive

/-- Round-trip identity: converting a strict `InvolutiveCategory` to a `DaggerCategory` via
`IsStrictInvolutive.toDaggerCategory` and back via `DaggerCategory.toInvolutiveCategory`
recovers the original `InvolutiveCategory` structure. -/
@[simp, grind =]
theorem toInvolutiveCategory_toDaggerCategory (D : Type u) [Category.{v} D]
    [inst : InvolutiveCategory D] [IsStrictInvolutive D] :
    @DaggerCategory.toInvolutiveCategory D (IsStrictInvolutive.toDaggerCategory D) = inst := by
  have hobj (X : Dᵒᵖ) :
      (@InvolutiveCategory.dagger D _
        (@DaggerCategory.toInvolutiveCategory D (IsStrictInvolutive.toDaggerCategory D))).obj X =
        (InvolutiveCategory.dagger (C := D)).obj X :=
    (IsStrictInvolutive.daggerObj_eq X.unop).symm
  have hF : @InvolutiveCategory.dagger D _
      (@DaggerCategory.toInvolutiveCategory D (IsStrictInvolutive.toDaggerCategory D)) =
      InvolutiveCategory.dagger (C := D) :=
    Functor.ext hobj (fun _ _ _ ↦ rfl)
  refine InvolutiveCategory.ext hF (fun X ↦ ?_)
  have hp : (𝟭 D).obj X =
      ((InvolutiveCategory.dagger (C := D)).rightOp ⋙
        InvolutiveCategory.dagger (C := D)).obj X := by
    change X = daggerObj (daggerObj X)
    rw [IsStrictInvolutive.daggerObj_eq, IsStrictInvolutive.daggerObj_eq]
  have h₂ : (@InvolutiveCategory.involutor D _ inst).hom.app X = eqToHom hp :=
    IsStrictInvolutive.involutorIso_hom_eq X
  change 𝟙 X = (@InvolutiveCategory.involutor D _ inst).hom.app X ≫ eqToHom _
  rw [h₂, eqToHom_trans, eqToHom_refl]
  rfl

end IsStrictInvolutive

namespace DaggerCategory

/-- Bijection between `DaggerCategory` structures on `D` (extending a given `Category D`) and
strict `InvolutiveCategory` structures on `D`. -/
@[simps]
def equivStrictInvolutive (D : Type u) [instCat : Category.{v} D] :
    { d : DaggerCategory.{v} D // d.toCategory = instCat } ≃
      { inst : InvolutiveCategory D // @IsStrictInvolutive D _ inst } where
  toFun
    | ⟨{ toCategory := _, dagger := dag, dagger_id := hid, dagger_comp := hcomp,
          dagger_dagger := hdd }, rfl⟩ =>
      let d' : DaggerCategory.{v} D :=
        { toCategory := instCat, dagger := dag, dagger_id := hid, dagger_comp := hcomp,
          dagger_dagger := hdd }
      ⟨@DaggerCategory.toInvolutiveCategory D d',
        @DaggerCategory.instIsStrictInvolutive D d'⟩
  invFun s := ⟨@IsStrictInvolutive.toDaggerCategory D instCat s.val s.property, rfl⟩
  left_inv
    | ⟨{ toCategory := _, dagger := dag, dagger_id := hid, dagger_comp := hcomp,
          dagger_dagger := hdd }, rfl⟩ =>
      Subtype.ext (@DaggerCategory.toDaggerCategory_eq D
        { toCategory := instCat, dagger := dag, dagger_id := hid, dagger_comp := hcomp,
          dagger_dagger := hdd })
  right_inv s :=
    Subtype.ext (@IsStrictInvolutive.toInvolutiveCategory_toDaggerCategory D _ s.val s.property)

/-- The involutive category structures on `Dᵒᵖ` obtained via `InvolutiveCategory.instOpposite`
and via `Opposite.instDaggerCategory` coincide. -/
theorem toInvolutiveCategory_opposite
    (D : Type u) [DaggerCategory.{v} D] :
    InvolutiveCategory.instOpposite (C := D) =
      @DaggerCategory.toInvolutiveCategory Dᵒᵖ CategoryTheory.Opposite.instDaggerCategory :=
  rfl

end DaggerCategory

end CategoryTheory
