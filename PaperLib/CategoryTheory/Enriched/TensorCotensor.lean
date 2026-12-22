module

public import PaperLib.CategoryTheory.Enriched.ConicalLimit
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying
public import Mathlib.CategoryTheory.MorphismProperty.Composition

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Enriched Tensors, Cotensors, and Closure Properties of Enriched Monos and Epis

Building on `PaperLib.CategoryTheory.Enriched.ConicalLimit`, this module develops enriched
cotensors (powers) and enriched tensors (copowers) over a monoidal closed base category `V`,
together with categorical closure properties of `V`-monomorphisms and `V`-epimorphisms:

1. **Enriched cotensors and enriched tensors** (`CategoryTheory.Enriched.EnrichedCotensor`,
   `CategoryTheory.Enriched.EnrichedTensor`, `CategoryTheory.Enriched.IsNaturalEnrichedCotensor`,
   `CategoryTheory.Enriched.IsNaturalEnrichedTensor`, `CategoryTheory.Enriched.IsCotensorMap`,
   `CategoryTheory.Enriched.IsTensorMap`, `CategoryTheory.Enriched.ClosedUnderTensors`,
   `CategoryTheory.Enriched.ClosedUnderCotensors`): universal hom-equivalences, functoriality, and
   uniqueness of induced cotensor and tensor maps.
2. **Internal currying naturality and self-enrichment models**
   (`CategoryTheory.Enriched.ihomPreIso`, `CategoryTheory.Enriched.selfEnrichedTensor`,
   `CategoryTheory.Enriched.selfEnrichedCotensor`): natural enriched tensor `W ⊗ A` and natural
   enriched cotensor `(ihom W).obj A` when a braided monoidal closed category `V` is enriched over
   itself.
3. **Closure of `enrichedMono` and `enrichedEpi` and concrete `Fin 3` witnesses**: closure of
   `IsEnrichedMono` and `enrichedMono` under identities, isomorphisms, composition, cancellation,
   conical pullbacks, and cotensors (`CategoryTheory.Enriched.closedUnderCotensors_enrichedMono`);
   closure of `IsEnrichedEpi` and `enrichedEpi` under identities, isomorphisms, composition,
   cancellation, and tensors (`CategoryTheory.Enriched.closedUnderTensors_enrichedEpi`); and
   concrete non-vacuity and non-tautology witnesses on `Fin 3` over `Type 0`.

## Main declarations

- `CategoryTheory.Enriched.EnrichedCotensor`, `CategoryTheory.Enriched.IsNaturalEnrichedCotensor`,
  `CategoryTheory.Enriched.EnrichedCotensor.homEquiv`, `CategoryTheory.Enriched.IsCotensorMap`
- `CategoryTheory.Enriched.EnrichedTensor`, `CategoryTheory.Enriched.IsNaturalEnrichedTensor`,
  `CategoryTheory.Enriched.EnrichedTensor.homEquiv`, `CategoryTheory.Enriched.IsTensorMap`
- `CategoryTheory.Enriched.ClosedUnderTensors`, `CategoryTheory.Enriched.ClosedUnderCotensors`
- `CategoryTheory.Enriched.selfEnrichedTensor`, `CategoryTheory.Enriched.selfEnrichedCotensor`
- `CategoryTheory.Enriched.closedUnderCotensors_enrichedMono`,
  `CategoryTheory.Enriched.closedUnderTensors_enrichedEpi`

## References

* Robert R. Bruner, Daniel C. Isaksen, *Jeff Smith's Theory of Ideals*, arXiv:2208.07941 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.Enriched

open CategoryTheory MonoidalCategory BraidedCategory
open scoped MonoidalClosed

section TensorsAndCotensors

universe v' v u u'

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V] [MonoidalClosed V]
variable {B : Type u} [Category.{v} B] [EnrichedOrdinaryCategory V B]

/-- An *enriched cotensor* (or *power*) of `X : B` by `W : V` consists of an object `pt : B` and
representation isomorphisms `(A ⟶[V] pt) ≅ (ihom W).obj (A ⟶[V] X)` in `V` for all `A : B`. -/
@[ext]
structure EnrichedCotensor (W : V) (X : B) where
  /-- The cotensor object `W ⋔ X` in `B`. -/
  pt : B
  /-- The representation isomorphism `(A ⟶[V] pt) ≅ (ihom W).obj (A ⟶[V] X)` for each `A : B`. -/
  homIso (A : B) : (A ⟶[V] pt) ≅ (ihom W).obj (A ⟶[V] X)

/-- An enriched cotensor `P` is *natural* if `P.homIso` commutes with pre-composition along every
`f : A₁ ⟶ A₂` in `B`. -/
def IsNaturalEnrichedCotensor {W : V} {X : B} (P : EnrichedCotensor V W X) : Prop :=
  ∀ {A₁ A₂ : B} (f : A₁ ⟶ A₂),
    eHomWhiskerRight V f P.pt ≫ (P.homIso A₁).hom =
      (P.homIso A₂).hom ≫ (ihom W).map (eHomWhiskerRight V f X)

/-- Definitional characterization of `IsNaturalEnrichedCotensor V P`. -/
@[grind =] lemma isNaturalEnrichedCotensor_iff {W : V} {X : B}
    (P : EnrichedCotensor V W X) :
    IsNaturalEnrichedCotensor V P ↔
      ∀ {A₁ A₂ : B} (f : A₁ ⟶ A₂),
        eHomWhiskerRight V f P.pt ≫ (P.homIso A₁).hom =
          (P.homIso A₂).hom ≫ (ihom W).map (eHomWhiskerRight V f X) := Iff.rfl

/-- Universal underlying hom-equivalence `(A ⟶ P.pt) ≃ (W ⟶ (A ⟶[V] X))` of an enriched
cotensor `P`. -/
noncomputable def EnrichedCotensor.homEquiv {W : V} {X : B} (P : EnrichedCotensor V W X)
    (A : B) : (A ⟶ P.pt) ≃ (W ⟶ (A ⟶[V] X)) :=
  (eHomEquiv V).trans
    ((Iso.homCongr (Iso.refl (𝟙_ V)) (P.homIso A)).trans MonoidalClosed.curryHomEquiv'.symm)

/-- Forward evaluation of `P.homEquiv V A` on `f : A ⟶ P.pt`. -/
@[simp, grind =] lemma EnrichedCotensor.homEquiv_apply {W : V} {X : B}
    (P : EnrichedCotensor V W X) (A : B) (f : A ⟶ P.pt) :
    P.homEquiv V A f = MonoidalClosed.uncurry' (eHomEquiv V f ≫ (P.homIso A).hom) := by
  simp [EnrichedCotensor.homEquiv]

/-- Inverse evaluation of `P.homEquiv V A` on `g : W ⟶ (A ⟶[V] X)`. -/
@[simp, grind =] lemma EnrichedCotensor.homEquiv_symm_apply {W : V} {X : B}
    (P : EnrichedCotensor V W X) (A : B) (g : W ⟶ (A ⟶[V] X)) :
    (P.homEquiv V A).symm g =
      (eHomEquiv V).symm (MonoidalClosed.curry' g ≫ (P.homIso A).inv) := by
  simp [EnrichedCotensor.homEquiv]

/-- Relation asserting that `h : P₁.pt ⟶ P₂.pt` is the *induced cotensor morphism* associated to
`m : X₁ ⟶ X₂`. -/
def IsCotensorMap {W : V} {X₁ X₂ : B} (P₁ : EnrichedCotensor V W X₁)
    (P₂ : EnrichedCotensor V W X₂) (m : X₁ ⟶ X₂) (h : P₁.pt ⟶ P₂.pt) : Prop :=
  ∀ A : B, eHomWhiskerLeft V A h ≫ (P₂.homIso A).hom =
    (P₁.homIso A).hom ≫ (ihom W).map (eHomWhiskerLeft V A m)

/-- Definitional characterization of `IsCotensorMap V P₁ P₂ m h`. -/
@[grind =] lemma isCotensorMap_iff {W : V} {X₁ X₂ : B} (P₁ : EnrichedCotensor V W X₁)
    (P₂ : EnrichedCotensor V W X₂) (m : X₁ ⟶ X₂) (h : P₁.pt ⟶ P₂.pt) :
    IsCotensorMap V P₁ P₂ m h ↔
      ∀ A : B, eHomWhiskerLeft V A h ≫ (P₂.homIso A).hom =
        (P₁.homIso A).hom ≫ (ihom W).map (eHomWhiskerLeft V A m) := Iff.rfl

/-- `𝟙 P.pt` is the induced cotensor morphism for `𝟙 X`. -/
lemma IsCotensorMap.id {W : V} {X : B} (P : EnrichedCotensor V W X) :
    IsCotensorMap V P P (𝟙 X) (𝟙 P.pt) := by intro A; simp

variable {V} in
/-- Induced cotensor morphisms compose compatibly with composition in `B`. -/
lemma IsCotensorMap.comp {W : V} {X₁ X₂ X₃ : B} {P₁ : EnrichedCotensor V W X₁}
    {P₂ : EnrichedCotensor V W X₂} {P₃ : EnrichedCotensor V W X₃} {m₁ : X₁ ⟶ X₂} {m₂ : X₂ ⟶ X₃}
    {h₁ : P₁.pt ⟶ P₂.pt} {h₂ : P₂.pt ⟶ P₃.pt}
    (hh₁ : IsCotensorMap V P₁ P₂ m₁ h₁) (hh₂ : IsCotensorMap V P₂ P₃ m₂ h₂) :
    IsCotensorMap V P₁ P₃ (m₁ ≫ m₂) (h₁ ≫ h₂) := by
  intro A
  rw [eHomWhiskerLeft_comp, Category.assoc, hh₂ A, ← Category.assoc, hh₁ A,
    Category.assoc, ← Functor.map_comp, ← eHomWhiskerLeft_comp]

variable {V} in
/-- The induced cotensor morphism `h : P₁.pt ⟶ P₂.pt` for `m : X₁ ⟶ X₂` is unique. -/
lemma IsCotensorMap.unique {W : V} {X₁ X₂ : B} {P₁ : EnrichedCotensor V W X₁}
    {P₂ : EnrichedCotensor V W X₂} {m : X₁ ⟶ X₂} {h₁ h₂ : P₁.pt ⟶ P₂.pt}
    (hh₁ : IsCotensorMap V P₁ P₂ m h₁) (hh₂ : IsCotensorMap V P₁ P₂ m h₂) : h₁ = h₂ := by
  apply (eHomEquiv V).injective
  rw [← cancel_mono (P₂.homIso P₁.pt).hom]
  have e₁ := congrArg (eHomEquiv V (𝟙 P₁.pt) ≫ ·) (hh₁ P₁.pt)
  have e₂ := congrArg (eHomEquiv V (𝟙 P₁.pt) ≫ ·) (hh₂ P₁.pt)
  rw [eHomEquiv_comp_eHomWhiskerLeft_assoc, Category.id_comp] at e₁ e₂
  exact e₁.trans e₂.symm

/-- An *enriched tensor* (or *copower*) of `A : B` by `W : V` consists of an object `pt : B` and
representation isomorphisms `(pt ⟶[V] X) ≅ (ihom W).obj (A ⟶[V] X)` in `V` for all `X : B`. -/
@[ext]
structure EnrichedTensor (W : V) (A : B) where
  /-- The tensor (copower) object `W ⊙ A` in `B`. -/
  pt : B
  /-- The representation isomorphism `(pt ⟶[V] X) ≅ (ihom W).obj (A ⟶[V] X)` for each `X : B`. -/
  homIso (X : B) : (pt ⟶[V] X) ≅ (ihom W).obj (A ⟶[V] X)

/-- An enriched tensor `Q` is *natural* if `Q.homIso` commutes with post-composition along every
`g : X₁ ⟶ X₂` in `B`. -/
def IsNaturalEnrichedTensor {W : V} {A : B} (Q : EnrichedTensor V W A) : Prop :=
  ∀ {X₁ X₂ : B} (g : X₁ ⟶ X₂),
    eHomWhiskerLeft V Q.pt g ≫ (Q.homIso X₂).hom =
      (Q.homIso X₁).hom ≫ (ihom W).map (eHomWhiskerLeft V A g)

/-- Definitional characterization of `IsNaturalEnrichedTensor V Q`. -/
@[grind =] lemma isNaturalEnrichedTensor_iff {W : V} {A : B}
    (Q : EnrichedTensor V W A) :
    IsNaturalEnrichedTensor V Q ↔
      ∀ {X₁ X₂ : B} (g : X₁ ⟶ X₂),
        eHomWhiskerLeft V Q.pt g ≫ (Q.homIso X₂).hom =
          (Q.homIso X₁).hom ≫ (ihom W).map (eHomWhiskerLeft V A g) := Iff.rfl

/-- Universal underlying hom-equivalence `(Q.pt ⟶ X) ≃ (W ⟶ (A ⟶[V] X))` of an enriched tensor
`Q`. -/
noncomputable def EnrichedTensor.homEquiv {W : V} {A : B} (Q : EnrichedTensor V W A) (X : B) :
    (Q.pt ⟶ X) ≃ (W ⟶ (A ⟶[V] X)) :=
  (eHomEquiv V).trans
    ((Iso.homCongr (Iso.refl (𝟙_ V)) (Q.homIso X)).trans MonoidalClosed.curryHomEquiv'.symm)

/-- Forward evaluation of `Q.homEquiv V X` on `f : Q.pt ⟶ X`. -/
@[simp, grind =] lemma EnrichedTensor.homEquiv_apply {W : V} {A : B}
    (Q : EnrichedTensor V W A) (X : B) (f : Q.pt ⟶ X) :
    Q.homEquiv V X f = MonoidalClosed.uncurry' (eHomEquiv V f ≫ (Q.homIso X).hom) := by
  simp [EnrichedTensor.homEquiv]

/-- Inverse evaluation of `Q.homEquiv V X` on `g : W ⟶ (A ⟶[V] X)`. -/
@[simp, grind =] lemma EnrichedTensor.homEquiv_symm_apply {W : V} {A : B}
    (Q : EnrichedTensor V W A) (X : B) (g : W ⟶ (A ⟶[V] X)) :
    (Q.homEquiv V X).symm g =
      (eHomEquiv V).symm (MonoidalClosed.curry' g ≫ (Q.homIso X).inv) := by
  simp [EnrichedTensor.homEquiv]

/-- Relation asserting that `h : Q₁.pt ⟶ Q₂.pt` is the *induced tensor morphism* associated to
`e : A₁ ⟶ A₂`. -/
def IsTensorMap {W : V} {A₁ A₂ : B} (Q₁ : EnrichedTensor V W A₁) (Q₂ : EnrichedTensor V W A₂)
    (e : A₁ ⟶ A₂) (h : Q₁.pt ⟶ Q₂.pt) : Prop :=
  ∀ X : B, eHomWhiskerRight V h X ≫ (Q₁.homIso X).hom =
    (Q₂.homIso X).hom ≫ (ihom W).map (eHomWhiskerRight V e X)

/-- Definitional characterization of `IsTensorMap V Q₁ Q₂ e h`. -/
@[grind =] lemma isTensorMap_iff {W : V} {A₁ A₂ : B} (Q₁ : EnrichedTensor V W A₁)
    (Q₂ : EnrichedTensor V W A₂) (e : A₁ ⟶ A₂) (h : Q₁.pt ⟶ Q₂.pt) :
    IsTensorMap V Q₁ Q₂ e h ↔
      ∀ X : B, eHomWhiskerRight V h X ≫ (Q₁.homIso X).hom =
        (Q₂.homIso X).hom ≫ (ihom W).map (eHomWhiskerRight V e X) := Iff.rfl

/-- `𝟙 Q.pt` is the induced tensor morphism for `𝟙 A`. -/
lemma IsTensorMap.id {W : V} {A : B} (Q : EnrichedTensor V W A) :
    IsTensorMap V Q Q (𝟙 A) (𝟙 Q.pt) := by intro X; simp

variable {V} in
/-- Induced tensor morphisms compose compatibly with composition in `B`. -/
lemma IsTensorMap.comp {W : V} {A₁ A₂ A₃ : B} {Q₁ : EnrichedTensor V W A₁}
    {Q₂ : EnrichedTensor V W A₂} {Q₃ : EnrichedTensor V W A₃} {e₁ : A₁ ⟶ A₂} {e₂ : A₂ ⟶ A₃}
    {h₁ : Q₁.pt ⟶ Q₂.pt} {h₂ : Q₂.pt ⟶ Q₃.pt}
    (hh₁ : IsTensorMap V Q₁ Q₂ e₁ h₁) (hh₂ : IsTensorMap V Q₂ Q₃ e₂ h₂) :
    IsTensorMap V Q₁ Q₃ (e₁ ≫ e₂) (h₁ ≫ h₂) := by
  intro X
  rw [eHomWhiskerRight_comp, Category.assoc, hh₁ X, ← Category.assoc, hh₂ X,
    Category.assoc, ← Functor.map_comp, ← eHomWhiskerRight_comp]

variable {V} in
/-- The induced tensor morphism `h : Q₁.pt ⟶ Q₂.pt` for `e : A₁ ⟶ A₂` is unique. -/
lemma IsTensorMap.unique {W : V} {A₁ A₂ : B} {Q₁ : EnrichedTensor V W A₁}
    {Q₂ : EnrichedTensor V W A₂} {e : A₁ ⟶ A₂} {h₁ h₂ : Q₁.pt ⟶ Q₂.pt}
    (hh₁ : IsTensorMap V Q₁ Q₂ e h₁) (hh₂ : IsTensorMap V Q₁ Q₂ e h₂) : h₁ = h₂ := by
  apply (eHomEquiv V).injective
  rw [← cancel_mono (Q₁.homIso Q₂.pt).hom]
  have e₁ := congrArg (eHomEquiv V (𝟙 Q₂.pt) ≫ ·) (hh₁ Q₂.pt)
  have e₂ := congrArg (eHomEquiv V (𝟙 Q₂.pt) ≫ ·) (hh₂ Q₂.pt)
  rw [eHomEquiv_comp_eHomWhiskerRight_assoc, Category.comp_id] at e₁ e₂
  exact e₁.trans e₂.symm

private lemma uncurry_uncurry_injective {X Y Z W : V} {f g : X ⟶ (ihom Y).obj ((ihom Z).obj W)}
    (h : MonoidalClosed.uncurry (MonoidalClosed.uncurry f) =
      MonoidalClosed.uncurry (MonoidalClosed.uncurry g)) : f = g :=
  MonoidalClosed.uncurry_injective (MonoidalClosed.uncurry_injective h)

/-- Covariant naturality of `MonoidalClosed.ihomCurry` in the target object `z`. -/
@[reassoc]
lemma ihomCurry_naturality_right (x y : V) {z₁ z₂ : V} (g : z₁ ⟶ z₂) :
    (ihom (x ⊗ y)).map g ≫ MonoidalClosed.ihomCurry x y z₂ =
      MonoidalClosed.ihomCurry x y z₁ ≫ (ihom y).map ((ihom x).map g) := by
  apply uncurry_uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_ihomCurry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_right_assoc, ihom.ev_naturality,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_uncurry_ihomCurry, Category.assoc]

/-- Contravariant naturality of `MonoidalClosed.ihomCurry` in the first tensor factor `x`. -/
@[reassoc]
lemma ihomCurry_naturality_left {x₁ x₂ : V} (f : x₁ ⟶ x₂) (y z : V) :
    (MonoidalClosed.pre (f ▷ y)).app z ≫ MonoidalClosed.ihomCurry x₁ y z =
      MonoidalClosed.ihomCurry x₂ y z ≫ (ihom y).map ((MonoidalClosed.pre f).app z) := by
  apply uncurry_uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_ihomCurry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_right_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app,
    MonoidalClosed.uncurry_uncurry_ihomCurry, associator_inv_naturality_left_assoc]

/-- Contravariant naturality of `MonoidalClosed.ihomCurry` in the second tensor factor `y`. -/
@[reassoc]
lemma pre_ihomCurry (x : V) {y₁ y₂ : V} (f : y₁ ⟶ y₂) (z : V) :
    (MonoidalClosed.pre (x ◁ f)).app z ≫ MonoidalClosed.ihomCurry x y₁ z =
      MonoidalClosed.ihomCurry x y₂ z ≫ (MonoidalClosed.pre f).app ((ihom x).obj z) := by
  apply uncurry_uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_ihomCurry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_right_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev,
    MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_uncurry_ihomCurry, associator_inv_naturality_middle_assoc]

/-- Contravariant naturality of `MonoidalClosed.ihomUncurry` in the second tensor factor `y`. -/
@[reassoc]
lemma pre_ihomUncurry (x : V) {y₁ y₂ : V} (f : y₁ ⟶ y₂) (z : V) :
    (MonoidalClosed.pre f).app ((ihom x).obj z) ≫ MonoidalClosed.ihomUncurry x y₁ z =
      MonoidalClosed.ihomUncurry x y₂ z ≫ (MonoidalClosed.pre (x ◁ f)).app z := by
  have : IsIso (MonoidalClosed.ihomCurry x y₁ z) :=
    (MonoidalClosed.ihomCurryIso x y₁ z).isIso_hom
  rw [← cancel_mono (MonoidalClosed.ihomCurry x y₁ z), Category.assoc,
    MonoidalClosed.ihomUncurry_ihomCurry, Category.comp_id, Category.assoc,
    pre_ihomCurry, MonoidalClosed.ihomUncurry_ihomCurry_assoc]

/-- Contravariant isomorphism `(ihom A₂).obj X ≅ (ihom A₁).obj X` induced by `e : A₁ ≅ A₂`. -/
def ihomPreIso {A₁ A₂ : V} (e : A₁ ≅ A₂) (X : V) : (ihom A₂).obj X ≅ (ihom A₁).obj X where
  hom := (MonoidalClosed.pre e.hom).app X
  inv := (MonoidalClosed.pre e.inv).app X
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id, MonoidalClosed.pre_id,
      NatTrans.id_app]

/-- Forward morphism of `ihomPreIso V e X` is `(MonoidalClosed.pre e.hom).app X`. -/
@[simp, grind =] lemma ihomPreIso_hom {A₁ A₂ : V} (e : A₁ ≅ A₂) (X : V) :
    (ihomPreIso V e X).hom = (MonoidalClosed.pre e.hom).app X := rfl

/-- Inverse morphism of `ihomPreIso V e X` is `(MonoidalClosed.pre e.inv).app X`. -/
@[simp, grind =] lemma ihomPreIso_inv {A₁ A₂ : V} (e : A₁ ≅ A₂) (X : V) :
    (ihomPreIso V e X).inv = (MonoidalClosed.pre e.inv).app X := rfl

/-- Viewing a braided monoidal closed category `V` as enriched over itself, `W ⊗ A` is an enriched
tensor of `A` by `W`. -/
def selfEnrichedTensor [BraidedCategory V] (W A : V) : EnrichedTensor V W A where
  pt := W ⊗ A
  homIso X := ihomPreIso V (β_ A W) X ≪≫ MonoidalClosed.ihomCurryIso A W X

/-- The underlying object of `selfEnrichedTensor V W A` is `W ⊗ A`. -/
@[simp, grind =] lemma selfEnrichedTensor_pt [BraidedCategory V] (W A : V) :
    (selfEnrichedTensor V W A).pt = W ⊗ A := rfl

/-- The representation isomorphism of `selfEnrichedTensor V W A` at `X`. -/
@[simp, grind =] lemma selfEnrichedTensor_homIso [BraidedCategory V] (W A : V) (X : V) :
    (selfEnrichedTensor V W A).homIso X =
      ihomPreIso V (β_ A W) X ≪≫ MonoidalClosed.ihomCurryIso A W X := rfl

/-- `selfEnrichedTensor V W A` is a natural enriched tensor. -/
lemma isNaturalEnrichedTensor_selfEnrichedTensor [BraidedCategory V] (W A : V) :
    IsNaturalEnrichedTensor V (selfEnrichedTensor V W A) := by
  intro X₁ X₂ g
  dsimp [selfEnrichedTensor, ihomPreIso, MonoidalClosed.ihomCurryIso]
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    NatTrans.naturality_assoc, Category.assoc, ihomCurry_naturality_right]

/-- In a braided monoidal closed category `V`, `W ◁ e : W ⊗ A₁ ⟶ W ⊗ A₂` is the induced tensor
morphism for `selfEnrichedTensor`. -/
lemma isTensorMap_selfEnrichedTensor [BraidedCategory V] (W : V) {A₁ A₂ : V} (e : A₁ ⟶ A₂) :
    IsTensorMap V (selfEnrichedTensor V W A₁) (selfEnrichedTensor V W A₂) e (W ◁ e) := by
  intro X
  dsimp [selfEnrichedTensor, ihomPreIso, MonoidalClosed.ihomCurryIso]
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    Category.assoc, ← ihomCurry_naturality_left]
  have hbr : (MonoidalClosed.pre (W ◁ e)).app X ≫ (MonoidalClosed.pre (β_ A₁ W).hom).app X =
      (MonoidalClosed.pre (β_ A₂ W).hom).app X ≫ (MonoidalClosed.pre (e ▷ W)).app X := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← braiding_naturality_left,
      MonoidalClosed.pre_map, NatTrans.comp_app]
  rw [reassoc_of% hbr]

/-- Viewing a braided monoidal closed category `V` as enriched over itself, `(ihom W).obj A` is an
enriched cotensor of `A` by `W`. -/
def selfEnrichedCotensor [BraidedCategory V] (W A : V) : EnrichedCotensor V W A where
  pt := (ihom W).obj A
  homIso X :=
    (MonoidalClosed.ihomCurryIso W X A).symm ≪≫
      ihomPreIso V (β_ X W) A ≪≫ MonoidalClosed.ihomCurryIso X W A

/-- The underlying object of `selfEnrichedCotensor V W A` is `(ihom W).obj A`. -/
@[simp, grind =] lemma selfEnrichedCotensor_pt [BraidedCategory V] (W A : V) :
    (selfEnrichedCotensor V W A).pt = (ihom W).obj A := rfl

/-- The representation isomorphism of `selfEnrichedCotensor V W A` at `X`. -/
@[simp, grind =] lemma selfEnrichedCotensor_homIso [BraidedCategory V] (W A : V) (X : V) :
    (selfEnrichedCotensor V W A).homIso X =
      (MonoidalClosed.ihomCurryIso W X A).symm ≪≫
        ihomPreIso V (β_ X W) A ≪≫ MonoidalClosed.ihomCurryIso X W A := rfl

/-- `selfEnrichedCotensor V W A` is a natural enriched cotensor. -/
lemma isNaturalEnrichedCotensor_selfEnrichedCotensor [BraidedCategory V] (W A : V) :
    IsNaturalEnrichedCotensor V (selfEnrichedCotensor V W A) := by
  intro X₁ X₂ f
  dsimp [selfEnrichedCotensor, ihomPreIso, MonoidalClosed.ihomCurryIso]
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    pre_ihomUncurry_assoc, Category.assoc, Category.assoc, ← ihomCurry_naturality_left]
  have hbr : (MonoidalClosed.pre (W ◁ f)).app A ≫ (MonoidalClosed.pre (β_ X₁ W).hom).app A =
      (MonoidalClosed.pre (β_ X₂ W).hom).app A ≫ (MonoidalClosed.pre (f ▷ W)).app A := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, ← braiding_naturality_left,
      MonoidalClosed.pre_map, NatTrans.comp_app]
  rw [reassoc_of% hbr]

/-- In a braided monoidal closed category `V`, `(ihom W).map m` is the induced cotensor morphism
for `selfEnrichedCotensor`. -/
lemma isCotensorMap_selfEnrichedCotensor [BraidedCategory V] (W : V) {B₁ B₂ : V} (m : B₁ ⟶ B₂) :
    IsCotensorMap V (selfEnrichedCotensor V W B₁) (selfEnrichedCotensor V W B₂) m
      ((ihom W).map m) := by
  intro A
  dsimp [selfEnrichedCotensor, ihomPreIso, MonoidalClosed.ihomCurryIso]
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  have h₁ : (ihom A).map ((ihom W).map m) ≫ MonoidalClosed.ihomUncurry W A B₂ =
      MonoidalClosed.ihomUncurry W A B₁ ≫ (ihom (W ⊗ A)).map m := by
    have : IsIso (MonoidalClosed.ihomCurry W A B₁) :=
      (MonoidalClosed.ihomCurryIso W A B₁).isIso_hom
    rw [← cancel_epi (MonoidalClosed.ihomCurry W A B₁),
      MonoidalClosed.ihomCurry_ihomUncurry_assoc, ← ihomCurry_naturality_right_assoc,
      MonoidalClosed.ihomCurry_ihomUncurry, Category.comp_id]
  rw [reassoc_of% h₁, NatTrans.naturality_assoc, ihomCurry_naturality_right]
  simp only [Category.assoc]

/-- A `MorphismProperty` `E` on `B` is *closed under tensors* if `E e` and `IsTensorMap V Q₁ Q₂ e h`
imply `E h`. -/
def ClosedUnderTensors (E : MorphismProperty B) : Prop :=
  ∀ {A₁ A₂ : B} {e : A₁ ⟶ A₂}, E e → ∀ (W : V) (Q₁ : EnrichedTensor V W A₁)
    (Q₂ : EnrichedTensor V W A₂) {h : Q₁.pt ⟶ Q₂.pt}, IsTensorMap V Q₁ Q₂ e h → E h

/-- Definitional characterization of `ClosedUnderTensors V E`. -/
@[grind =] lemma closedUnderTensors_iff (E : MorphismProperty B) :
    ClosedUnderTensors V E ↔
      ∀ {A₁ A₂ : B} {e : A₁ ⟶ A₂}, E e → ∀ (W : V) (Q₁ : EnrichedTensor V W A₁)
        (Q₂ : EnrichedTensor V W A₂) {h : Q₁.pt ⟶ Q₂.pt}, IsTensorMap V Q₁ Q₂ e h → E h := Iff.rfl

/-- A `MorphismProperty` `M` on `B` is *closed under cotensors* if `M m` and
`IsCotensorMap V P₁ P₂ m h` imply `M h`. -/
def ClosedUnderCotensors (M : MorphismProperty B) : Prop :=
  ∀ {B₁ B₂ : B} {m : B₁ ⟶ B₂}, M m → ∀ (W : V) (P₁ : EnrichedCotensor V W B₁)
    (P₂ : EnrichedCotensor V W B₂) {h : P₁.pt ⟶ P₂.pt}, IsCotensorMap V P₁ P₂ m h → M h

/-- Definitional characterization of `ClosedUnderCotensors V M`. -/
@[grind =] lemma closedUnderCotensors_iff (M : MorphismProperty B) :
    ClosedUnderCotensors V M ↔
      ∀ {B₁ B₂ : B} {m : B₁ ⟶ B₂}, M m → ∀ (W : V) (P₁ : EnrichedCotensor V W B₁)
        (P₂ : EnrichedCotensor V W B₂) {h : P₁.pt ⟶ P₂.pt},
          IsCotensorMap V P₁ P₂ m h → M h := Iff.rfl

end TensorsAndCotensors

section ClosureProperties

universe v' v u u'

variable (V : Type u') [Category.{v'} V] [MonoidalCategory V]
variable {B : Type u} [Category.{v} B] [EnrichedOrdinaryCategory V B]

/-- Every identity morphism in `B` is a `V`-monomorphism. -/
lemma IsEnrichedMono.id (X : B) : IsEnrichedMono V (𝟙 X) := by
  intro A; rw [eHomWhiskerLeft_id]; infer_instance

/-- Every isomorphism in `B` is a `V`-monomorphism. -/
lemma IsEnrichedMono.of_iso {B₁ B₂ : B} (f : B₁ ⟶ B₂) [IsIso f] : IsEnrichedMono V f := by
  intro A
  rw [← eCoyoneda_map]
  have : IsIso ((eCoyoneda V A).map f) := Functor.map_isIso (eCoyoneda V A) f
  exact IsIso.mono_of_iso ((eCoyoneda V A).map f)

/-- Every identity morphism in `B` is a `V`-epimorphism. -/
lemma IsEnrichedEpi.id (X : B) : IsEnrichedEpi V (𝟙 X) := by
  intro C; rw [eHomWhiskerRight_id]; infer_instance

/-- Every isomorphism in `B` is a `V`-epimorphism. -/
lemma IsEnrichedEpi.of_iso {A₁ A₂ : B} (f : A₁ ⟶ A₂) [IsIso f] : IsEnrichedEpi V f := by
  intro C
  rw [← eYoneda_map]
  have : IsIso ((eYoneda V C).map f.op) := Functor.map_isIso (eYoneda V C) f.op
  exact IsIso.mono_of_iso ((eYoneda V C).map f.op)

variable {V}

/-- Left-cancellation of `V`-monomorphisms: if `f ≫ g` is a `V`-monomorphism, so is `f`. -/
lemma IsEnrichedMono.of_comp {B₁ B₂ B₃ : B} {f : B₁ ⟶ B₂} {g : B₂ ⟶ B₃}
    (h : IsEnrichedMono V (f ≫ g)) : IsEnrichedMono V f := by
  intro A
  have : Mono (eHomWhiskerLeft V A f ≫ eHomWhiskerLeft V A g) := by
    rw [← eHomWhiskerLeft_comp]; exact h A
  exact mono_of_mono (eHomWhiskerLeft V A f) (eHomWhiskerLeft V A g)

/-- `V`-monomorphisms are closed under composition. -/
lemma IsEnrichedMono.comp {B₁ B₂ B₃ : B} {f : B₁ ⟶ B₂} {g : B₂ ⟶ B₃}
    (hf : IsEnrichedMono V f) (hg : IsEnrichedMono V g) : IsEnrichedMono V (f ≫ g) := by
  intro A
  have : Mono (eHomWhiskerLeft V A f) := hf A
  have : Mono (eHomWhiskerLeft V A g) := hg A
  rw [eHomWhiskerLeft_comp]
  exact mono_comp (eHomWhiskerLeft V A f) (eHomWhiskerLeft V A g)

variable (V B) in
/-- `enrichedMono V B` contains all identity morphisms. -/
instance instContainsIdentitiesEnrichedMono : (enrichedMono V B).ContainsIdentities where
  id_mem := IsEnrichedMono.id V

variable (V B) in
/-- `enrichedMono V B` is closed under composition. -/
instance instIsStableUnderCompositionEnrichedMono :
    (enrichedMono V B).IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

variable (V B) in
/-- `enrichedMono V B` is multiplicative. -/
instance instIsMultiplicativeEnrichedMono : (enrichedMono V B).IsMultiplicative where

variable (V B) in
/-- `enrichedMono V B` respects isomorphisms on both sides. -/
instance instRespectsIsoEnrichedMono : (enrichedMono V B).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf ↦ (IsEnrichedMono.of_iso V e.hom).comp hf)
    (fun e _ hf ↦ hf.comp (IsEnrichedMono.of_iso V e.hom))

variable (V B) in
/-- `enrichedMono V B` satisfies cancellation under postcomposition. -/
instance instHasOfPostcompPropertyEnrichedMono (W : MorphismProperty B) :
    (enrichedMono V B).HasOfPostcompProperty W where
  of_postcomp _ _ _ hfg := hfg.of_comp

/-- First-projection pullback stability of `V`-monomorphisms along a conical pullback. -/
lemma IsEnrichedMono.of_isConicalPullback_fst {P X Y Z : B} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsConicalPullback V fst snd f g) (hg : IsEnrichedMono V g) :
    IsEnrichedMono V fst := by
  intro A
  have : Mono (eHomWhiskerLeft V A g) := hg A
  exact (hpb A).mono_fst_of_mono

/-- Second-projection pullback stability of `V`-monomorphisms along a conical pullback. -/
lemma IsEnrichedMono.of_isConicalPullback_snd {P X Y Z : B} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (hpb : IsConicalPullback V fst snd f g) (hf : IsEnrichedMono V f) :
    IsEnrichedMono V snd := by
  intro A
  have : Mono (eHomWhiskerLeft V A f) := hf A
  exact (hpb A).mono_snd_of_mono

/-- `V`-monomorphisms are closed under cotensors. -/
lemma IsEnrichedMono.of_isCotensorMap [MonoidalClosed V] {W : V} {B₁ B₂ : B}
    {P₁ : EnrichedCotensor V W B₁} {P₂ : EnrichedCotensor V W B₂} {m : B₁ ⟶ B₂}
    {h : P₁.pt ⟶ P₂.pt} (hm : IsEnrichedMono V m) (hh : IsCotensorMap V P₁ P₂ m h) :
    IsEnrichedMono V h := by
  intro A
  have : Mono (eHomWhiskerLeft V A m) := hm A
  have : Mono ((ihom W).map (eHomWhiskerLeft V A m)) := inferInstance
  have : Mono ((P₁.homIso A).hom ≫ (ihom W).map (eHomWhiskerLeft V A m)) :=
    mono_comp (P₁.homIso A).hom ((ihom W).map (eHomWhiskerLeft V A m))
  have : Mono (eHomWhiskerLeft V A h ≫ (P₂.homIso A).hom) := by rw [hh A]; infer_instance
  exact mono_of_mono (eHomWhiskerLeft V A h) (P₂.homIso A).hom

variable (V B) in
/-- `enrichedMono V B` is closed under cotensors. -/
lemma closedUnderCotensors_enrichedMono [MonoidalClosed V] :
    ClosedUnderCotensors V (enrichedMono V B) :=
  fun hm _ _ _ _ hh ↦ hm.of_isCotensorMap hh

/-- Right-cancellation of `V`-epimorphisms: if `f ≫ g` is a `V`-epimorphism, so is `g`. -/
lemma IsEnrichedEpi.of_comp {A₁ A₂ A₃ : B} {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃}
    (h : IsEnrichedEpi V (f ≫ g)) : IsEnrichedEpi V g := by
  intro C
  have : Mono (eHomWhiskerRight V g C ≫ eHomWhiskerRight V f C) := by
    rw [← eHomWhiskerRight_comp]; exact h C
  exact mono_of_mono (eHomWhiskerRight V g C) (eHomWhiskerRight V f C)

/-- `V`-epimorphisms are closed under composition. -/
lemma IsEnrichedEpi.comp {A₁ A₂ A₃ : B} {f : A₁ ⟶ A₂} {g : A₂ ⟶ A₃}
    (hf : IsEnrichedEpi V f) (hg : IsEnrichedEpi V g) : IsEnrichedEpi V (f ≫ g) := by
  intro C
  have : Mono (eHomWhiskerRight V f C) := hf C
  have : Mono (eHomWhiskerRight V g C) := hg C
  rw [eHomWhiskerRight_comp]
  exact mono_comp (eHomWhiskerRight V g C) (eHomWhiskerRight V f C)

variable (V B) in
/-- `enrichedEpi V B` contains all identity morphisms. -/
instance instContainsIdentitiesEnrichedEpi : (enrichedEpi V B).ContainsIdentities where
  id_mem := IsEnrichedEpi.id V

variable (V B) in
/-- `enrichedEpi V B` is closed under composition. -/
instance instIsStableUnderCompositionEnrichedEpi :
    (enrichedEpi V B).IsStableUnderComposition where
  comp_mem _ _ hf hg := hf.comp hg

variable (V B) in
/-- `enrichedEpi V B` is multiplicative. -/
instance instIsMultiplicativeEnrichedEpi : (enrichedEpi V B).IsMultiplicative where

variable (V B) in
/-- `enrichedEpi V B` respects isomorphisms on both sides. -/
instance instRespectsIsoEnrichedEpi : (enrichedEpi V B).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf ↦ (IsEnrichedEpi.of_iso V e.hom).comp hf)
    (fun e _ hf ↦ hf.comp (IsEnrichedEpi.of_iso V e.hom))

variable (V B) in
/-- `enrichedEpi V B` satisfies cancellation under precomposition. -/
instance instHasOfPrecompPropertyEnrichedEpi (W : MorphismProperty B) :
    (enrichedEpi V B).HasOfPrecompProperty W where
  of_precomp _ _ _ hfg := hfg.of_comp

/-- `V`-epimorphisms are closed under tensors. -/
lemma IsEnrichedEpi.of_isTensorMap [MonoidalClosed V] {W : V} {A₁ A₂ : B}
    {Q₁ : EnrichedTensor V W A₁} {Q₂ : EnrichedTensor V W A₂} {e : A₁ ⟶ A₂} {h : Q₁.pt ⟶ Q₂.pt}
    (he : IsEnrichedEpi V e) (hh : IsTensorMap V Q₁ Q₂ e h) : IsEnrichedEpi V h := by
  intro C
  have : Mono (eHomWhiskerRight V e C) := he C
  have : Mono ((ihom W).map (eHomWhiskerRight V e C)) := inferInstance
  have : Mono ((Q₂.homIso C).hom ≫ (ihom W).map (eHomWhiskerRight V e C)) :=
    mono_comp (Q₂.homIso C).hom ((ihom W).map (eHomWhiskerRight V e C))
  have : Mono (eHomWhiskerRight V h C ≫ (Q₁.homIso C).hom) := by rw [hh C]; infer_instance
  exact mono_of_mono (eHomWhiskerRight V h C) (Q₁.homIso C).hom

variable (V B) in
/-- `enrichedEpi V B` is closed under tensors. -/
lemma closedUnderTensors_enrichedEpi [MonoidalClosed V] :
    ClosedUnderTensors V (enrichedEpi V B) :=
  fun he _ _ _ _ hh ↦ he.of_isTensorMap hh

end ClosureProperties

section TypeWitnesses

private lemma fin_three_four_ne {a b c d : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  omega

/-- Four-element pigeonhole lemma showing `Fin 3 × Fin 3` is not equivalent to `Fin 3`. -/
lemma not_nonempty_prod_fin_three_equiv_fin_three :
    ¬ Nonempty ((Fin 3 × Fin 3) ≃ Fin 3) := by
  rintro ⟨e⟩
  exact fin_three_four_ne (a := e (0, 0)) (b := e (0, 1)) (c := e (0, 2)) (d := e (1, 0))
    (fun h ↦ by simpa using e.injective h) (fun h ↦ by simpa using e.injective h)
    (fun h ↦ by simpa using e.injective h) (fun h ↦ by simpa using e.injective h)
    (fun h ↦ by simpa using e.injective h) (fun h ↦ by simpa using e.injective h)

/-- Four-element pigeonhole lemma showing `(ihom (Fin 3)).obj (Fin 3)` is not equivalent to
`Fin 3`. -/
lemma not_nonempty_ihom_fin_three_equiv_fin_three :
    ¬ Nonempty (((ihom (Fin 3)).obj (Fin 3)) ≃ Fin 3) := by
  rintro ⟨e⟩
  let f₀ : (ihom (Fin 3)).obj (Fin 3) := ↾fun _ ↦ 0
  let f₁ : (ihom (Fin 3)).obj (Fin 3) := ↾fun _ ↦ 1
  let f₂ : (ihom (Fin 3)).obj (Fin 3) := ↾fun _ ↦ 2
  let f₃ : (ihom (Fin 3)).obj (Fin 3) := ↾id
  have hne : ∀ {g₁ g₂ : Fin 3 ⟶ Fin 3} (i : Fin 3), g₁ i ≠ g₂ i → e g₁ ≠ e g₂ :=
    fun i h heq ↦ h (ConcreteCategory.congr_hom (e.injective heq) i)
  exact fin_three_four_ne (a := e f₀) (b := e f₁) (c := e f₂) (d := e f₃)
    (hne 0 (by decide)) (hne 0 (by decide)) (hne 1 (by decide))
    (hne 0 (by decide)) (hne 0 (by decide)) (hne 0 (by decide))

/-- Non-vacuity of `IsNaturalEnrichedCotensor`: `selfEnrichedCotensor` on `Fin 3` is natural. -/
lemma exists_isNaturalEnrichedCotensor_type :
    ∃ P : EnrichedCotensor (Type 0) (Fin 3) (Fin 3), IsNaturalEnrichedCotensor (Type 0) P :=
  ⟨selfEnrichedCotensor (Type 0) (Fin 3) (Fin 3),
   isNaturalEnrichedCotensor_selfEnrichedCotensor (Type 0) (Fin 3) (Fin 3)⟩

/-- Non-tautology of `IsNaturalEnrichedCotensor`: twisting `selfEnrichedCotensor` on `Fin 3` by
`Equiv.swap 0 1` exclusively on types equivalent to `Fin 3` violates naturality. -/
lemma exists_not_isNaturalEnrichedCotensor_type :
    ∃ P : EnrichedCotensor (Type 0) (Fin 3) (Fin 3), ¬ IsNaturalEnrichedCotensor (Type 0) P := by
  classical
  let P₀ := selfEnrichedCotensor (Type 0) (Fin 3) (Fin 3)
  let twist (A : Type 0) :
      (ihom (Fin 3)).obj (EnrichedCategory.Hom (V := Type 0) A (Fin 3)) ≅
        (ihom (Fin 3)).obj (EnrichedCategory.Hom (V := Type 0) A (Fin 3)) :=
    (ihom (Fin 3)).mapIso ((eCoyoneda (Type 0) A).mapIso (Equiv.swap (0 : Fin 3) 1).toIso)
  let P : EnrichedCotensor (Type 0) (Fin 3) (Fin 3) :=
    { pt := P₀.pt
      homIso A := P₀.homIso A ≪≫ if Nonempty (A ≃ Fin 3) then twist A else Iso.refl _ }
  refine ⟨P, fun hNat ↦ ?_⟩
  let f : Fin 3 ⟶ P₀.pt := ↾fun i ↦ ↾fun _ ↦ i
  have hFin : Nonempty (Fin 3 ≃ Fin 3) := ⟨Equiv.refl (Fin 3)⟩
  have hIhom : ¬ Nonempty (P₀.pt ≃ Fin 3) := not_nonempty_ihom_fin_three_equiv_fin_three
  have h₁ := hNat f
  have h₀ : eHomWhiskerRight (Type 0) f P₀.pt ≫ (P₀.homIso (Fin 3)).hom =
      (P₀.homIso P₀.pt).hom ≫ (ihom (Fin 3)).map (eHomWhiskerRight (Type 0) f (Fin 3)) :=
    isNaturalEnrichedCotensor_selfEnrichedCotensor (Type 0) (Fin 3) (Fin 3) f
  dsimp only [P] at h₁
  simp only [Iso.trans_hom, hFin, hIhom, ↓reduceIte, Iso.refl_hom, Category.comp_id] at h₁
  rw [← Category.assoc, h₀, Category.assoc, cancel_epi (P₀.homIso P₀.pt).hom] at h₁
  have h₂ := congrArg (fun k ↦ k (↾fun _ : Fin 3 ↦ ↾fun _ : P₀.pt ↦ (0 : Fin 3))) h₁
  have h₃ := congrArg (fun (g : Fin 3 ⟶ (Fin 3 ⟶ Fin 3)) ↦ (g 0 : Fin 3 ⟶ Fin 3) 0) h₂
  exact absurd h₃ (by decide)

/-- Non-vacuity of `IsCotensorMap`: `Equiv.swap 0 1` on `Fin 3` induces a non-identity cotensor map
on `selfEnrichedCotensor`. -/
lemma exists_isCotensorMap_type :
    ∃ (P : EnrichedCotensor (Type 0) (Fin 3) (Fin 3)) (m : Fin 3 ⟶ Fin 3) (h : P.pt ⟶ P.pt),
      h ≠ 𝟙 P.pt ∧ IsCotensorMap (Type 0) P P m h := by
  let P := selfEnrichedCotensor (Type 0) (Fin 3) (Fin 3)
  let m : Fin 3 ⟶ Fin 3 := ↾Equiv.swap (0 : Fin 3) 1
  refine ⟨P, m, (ihom (Fin 3)).map m, fun hEq ↦ ?_,
    isCotensorMap_selfEnrichedCotensor (Type 0) (Fin 3) m⟩
  have h1 := congrArg (fun k ↦ k (↾id : Fin 3 ⟶ Fin 3)) hEq
  have h2 := congrArg (fun (g : Fin 3 ⟶ Fin 3) ↦ g 0) h1
  exact absurd h2 (by decide)

/-- Non-tautology of `IsCotensorMap`: post-composition by `Equiv.swap 0 1` on `[Fin 3, Fin 3]` is
not the cotensor map induced by `𝟙 (Fin 3)`. -/
lemma exists_not_isCotensorMap_type :
    ∃ (P : EnrichedCotensor (Type 0) (Fin 3) (Fin 3)) (m : Fin 3 ⟶ Fin 3) (h : P.pt ⟶ P.pt),
      ¬ IsCotensorMap (Type 0) P P m h := by
  let P := selfEnrichedCotensor (Type 0) (Fin 3) (Fin 3)
  let h : P.pt ⟶ P.pt := (ihom (Fin 3)).map (↾Equiv.swap (0 : Fin 3) 1)
  refine ⟨P, 𝟙 (Fin 3), h, fun hh ↦ ?_⟩
  have hEq : h = 𝟙 P.pt := hh.unique (IsCotensorMap.id (Type 0) P)
  have h1 := congrArg (fun k ↦ k (↾id : Fin 3 ⟶ Fin 3)) hEq
  have h2 := congrArg (fun (g : Fin 3 ⟶ Fin 3) ↦ g 0) h1
  exact absurd h2 (by decide)

/-- Non-vacuity of `IsNaturalEnrichedTensor`: `selfEnrichedTensor` on `Fin 3` is natural. -/
lemma exists_isNaturalEnrichedTensor_type :
    ∃ Q : EnrichedTensor (Type 0) (Fin 3) (Fin 3), IsNaturalEnrichedTensor (Type 0) Q :=
  ⟨selfEnrichedTensor (Type 0) (Fin 3) (Fin 3),
   isNaturalEnrichedTensor_selfEnrichedTensor (Type 0) (Fin 3) (Fin 3)⟩

/-- Non-tautology of `IsNaturalEnrichedTensor`: twisting `selfEnrichedTensor` on `Fin 3` by
`Equiv.swap 0 1` exclusively on targets equivalent to `Fin 3` violates naturality. -/
lemma exists_not_isNaturalEnrichedTensor_type :
    ∃ Q : EnrichedTensor (Type 0) (Fin 3) (Fin 3), ¬ IsNaturalEnrichedTensor (Type 0) Q := by
  classical
  let Q₀ := selfEnrichedTensor (Type 0) (Fin 3) (Fin 3)
  let twist (X : Type 0) :
      (ihom (Fin 3)).obj (EnrichedCategory.Hom (V := Type 0) (Fin 3) X) ≅
        (ihom (Fin 3)).obj (EnrichedCategory.Hom (V := Type 0) (Fin 3) X) :=
    (MonoidalClosed.internalHom.mapIso (Equiv.swap (0 : Fin 3) 1).toIso.op).app
      (EnrichedCategory.Hom (V := Type 0) (Fin 3) X)
  let Q : EnrichedTensor (Type 0) (Fin 3) (Fin 3) :=
    { pt := Q₀.pt
      homIso X := Q₀.homIso X ≪≫ if Nonempty (X ≃ Fin 3) then twist X else Iso.refl _ }
  refine ⟨Q, fun hNat ↦ ?_⟩
  let g : Fin 3 × Fin 3 ⟶ Fin 3 := ↾fun p ↦ p.1
  have hFin : Nonempty (Fin 3 ≃ Fin 3) := ⟨Equiv.refl (Fin 3)⟩
  have hProd : ¬ Nonempty ((Fin 3 × Fin 3) ≃ Fin 3) :=
    not_nonempty_prod_fin_three_equiv_fin_three
  have h₁ := hNat g
  have h₀ : eHomWhiskerLeft (Type 0) Q₀.pt g ≫ (Q₀.homIso (Fin 3)).hom =
      (Q₀.homIso (Fin 3 × Fin 3)).hom ≫
        (ihom (Fin 3)).map (eHomWhiskerLeft (Type 0) (Fin 3) g) :=
    isNaturalEnrichedTensor_selfEnrichedTensor (Type 0) (Fin 3) (Fin 3) g
  dsimp only [Q] at h₁
  simp only [Iso.trans_hom, hFin, hProd, ↓reduceIte, Iso.refl_hom, Category.comp_id] at h₁
  rw [← Category.assoc, h₀, Category.assoc, cancel_epi (Q₀.homIso (Fin 3 × Fin 3)).hom] at h₁
  have h₂ := congrArg (fun k ↦ k (↾fun w : Fin 3 ↦ ↾fun _ : Fin 3 ↦ (w, w))) h₁
  have h₃ := congrArg (fun (m : Fin 3 ⟶ (Fin 3 ⟶ Fin 3)) ↦ (m 0 : Fin 3 ⟶ Fin 3) 0) h₂
  exact absurd h₃ (by decide)

/-- Non-vacuity of `IsTensorMap`: `Equiv.swap 0 1` on `Fin 3` induces a non-identity tensor map on
`selfEnrichedTensor`. -/
lemma exists_isTensorMap_type :
    ∃ (Q : EnrichedTensor (Type 0) (Fin 3) (Fin 3)) (e : Fin 3 ⟶ Fin 3) (h : Q.pt ⟶ Q.pt),
      h ≠ 𝟙 Q.pt ∧ IsTensorMap (Type 0) Q Q e h := by
  let Q := selfEnrichedTensor (Type 0) (Fin 3) (Fin 3)
  let e : Fin 3 ⟶ Fin 3 := ↾Equiv.swap (0 : Fin 3) 1
  refine ⟨Q, e, (Fin 3) ◁ e, fun hEq ↦ ?_, isTensorMap_selfEnrichedTensor (Type 0) (Fin 3) e⟩
  have h1 := congrArg (fun (k : Fin 3 × Fin 3 ⟶ Fin 3 × Fin 3) ↦ _root_.Prod.snd (k (0, 0))) hEq
  exact absurd h1 (by decide)

/-- Non-tautology of `IsTensorMap`: whiskering by `Equiv.swap 0 1` on `Fin 3 × Fin 3` is not the
tensor map induced by `𝟙 (Fin 3)`. -/
lemma exists_not_isTensorMap_type :
    ∃ (Q : EnrichedTensor (Type 0) (Fin 3) (Fin 3)) (e : Fin 3 ⟶ Fin 3) (h : Q.pt ⟶ Q.pt),
      ¬ IsTensorMap (Type 0) Q Q e h := by
  let Q := selfEnrichedTensor (Type 0) (Fin 3) (Fin 3)
  let h : Q.pt ⟶ Q.pt := (Fin 3) ◁ (↾Equiv.swap (0 : Fin 3) 1)
  refine ⟨Q, 𝟙 (Fin 3), h, fun hh ↦ ?_⟩
  have hEq : h = 𝟙 Q.pt := hh.unique (IsTensorMap.id (Type 0) Q)
  have h1 := congrArg (fun (k : Fin 3 × Fin 3 ⟶ Fin 3 × Fin 3) ↦ _root_.Prod.snd (k (0, 0))) hEq
  exact absurd h1 (by decide)

/-- Non-vacuity of `ClosedUnderTensors`: `enrichedEpi (Type 0) (Type 0)` is closed under tensors. -/
lemma exists_closedUnderTensors_type :
    ∃ E : MorphismProperty (Type 0), ClosedUnderTensors (Type 0) E :=
  ⟨enrichedEpi (Type 0) (Type 0), closedUnderTensors_enrichedEpi (Type 0) (Type 0)⟩

/-- Non-tautology of `ClosedUnderTensors`: restricting domain and codomain to types equivalent to
`Fin 3` is not closed under tensors. -/
lemma exists_not_closedUnderTensors_type :
    ∃ E : MorphismProperty (Type 0), ¬ ClosedUnderTensors (Type 0) E := by
  let E : MorphismProperty (Type 0) := fun X Y _ ↦ Nonempty (X ≃ Fin 3) ∧ Nonempty (Y ≃ Fin 3)
  refine ⟨E, fun hE ↦ ?_⟩
  let Q := selfEnrichedTensor (Type 0) (Fin 3) (Fin 3)
  have hId : E (𝟙 (Fin 3)) := ⟨⟨Equiv.refl (Fin 3)⟩, ⟨Equiv.refl (Fin 3)⟩⟩
  have hQ : E (𝟙 Q.pt) := hE hId (Fin 3) Q Q (IsTensorMap.id (Type 0) Q)
  exact not_nonempty_prod_fin_three_equiv_fin_three hQ.1

/-- Non-vacuity of `ClosedUnderCotensors`: `enrichedMono (Type 0) (Type 0)` is closed under
cotensors. -/
lemma exists_closedUnderCotensors_type :
    ∃ M : MorphismProperty (Type 0), ClosedUnderCotensors (Type 0) M :=
  ⟨enrichedMono (Type 0) (Type 0), closedUnderCotensors_enrichedMono (Type 0) (Type 0)⟩

/-- Non-tautology of `ClosedUnderCotensors`: restricting domain and codomain to types equivalent to
`Fin 3` is not closed under cotensors. -/
lemma exists_not_closedUnderCotensors_type :
    ∃ M : MorphismProperty (Type 0), ¬ ClosedUnderCotensors (Type 0) M := by
  let M : MorphismProperty (Type 0) := fun X Y _ ↦ Nonempty (X ≃ Fin 3) ∧ Nonempty (Y ≃ Fin 3)
  refine ⟨M, fun hM ↦ ?_⟩
  let P := selfEnrichedCotensor (Type 0) (Fin 3) (Fin 3)
  have hId : M (𝟙 (Fin 3)) := ⟨⟨Equiv.refl (Fin 3)⟩, ⟨Equiv.refl (Fin 3)⟩⟩
  have hP : M (𝟙 P.pt) := hM hId (Fin 3) P P (IsCotensorMap.id (Type 0) P)
  exact not_nonempty_ihom_fin_three_equiv_fin_three hP.1

end TypeWitnesses

end CategoryTheory.Enriched
