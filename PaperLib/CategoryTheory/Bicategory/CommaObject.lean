/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Comma Cones and Universal Comma Objects in Bicategories

We develop the theory of comma cones and universal comma objects in an arbitrary bicategory
(following Street 1974 and Lack 2010), together with their canonical construction in the strict
bicategory `CategoryTheory.Cat` via `CategoryTheory.Comma`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Comma cones and fixed-apex cone categories**:
   For a cospan of `1`-morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` in a bicategory `B`, a comma cone
   `CommaCone f g` consists of an apex `pt : B`, projections `fst : pt ⟶ X` and `snd : pt ⟶ Y`,
   and a structural `2`-morphism `cell : fst ≫ f ⟶ snd ≫ g`. Fixing the apex `W : B` yields the
   category `CommaConeAt W f g` whose morphisms are pairs of `2`-morphisms compatible with the
   cone `2`-cells after right whiskering by `f` and `g`.
2. **Whiskered comparison functors and universal comma objects**:
   Precomposing a comma cone `c : CommaCone f g` on the left with `u : W ⟶ c.pt` via associators
   and left whiskering defines `c.whiskerLeftObj u : CommaConeAt W f g`, assembling into the
   functor `c.whiskerLeftFunctor W : (W ⟶ c.pt) ⥤ CommaConeAt W f g`. The typeclass
   `IsCommaObject c` asserts that `c.whiskerLeftFunctor W` is an equivalence of categories for
   every `W : B`, yielding universal `1`-cell lifting `IsCommaObject.lift`, projection
   `2`-isomorphisms `IsCommaObject.liftFstIso` and `IsCommaObject.liftSndIso` with coherence
   `IsCommaObject.lift_cell`, and `2`-cell bijection `IsCommaObject.homEquiv`.
3. **Realization in `Cat` and concrete witnesses**:
   For `F : X ⟶ Z` and `G : Y ⟶ Z` in `Cat.{v, max v u}`, `Cat.commaCone F G` with apex
   `Cat.of (Comma F.toFunctor G.toFunctor)` induces an explicit equivalence
   `Cat.commaConeEquiv F G W : (W ⟶ (Cat.commaCone F G).pt) ≌ Bicategory.CommaConeAt W F G`,
   establishing `Bicategory.IsCommaObject (Cat.commaCone F G)`. Concrete positive, nontriviality,
   and sharpness witnesses are proved on `Cat.of (Type 0)` in `Cat.{0, 1}`.

## Main definitions

* `CategoryTheory.Bicategory.CommaCone`, `CategoryTheory.Bicategory.CommaConeAt`,
  `CategoryTheory.Bicategory.CommaConeAt.Hom`,
  `CategoryTheory.Bicategory.instCategoryCommaConeAt`: comma cones and fixed-apex cone
  categories.
* `CategoryTheory.Bicategory.CommaCone.atPt`,
  `CategoryTheory.Bicategory.CommaCone.whiskerLeftObj`,
  `CategoryTheory.Bicategory.CommaCone.whiskerLeftFunctor`: tautological cone and left
  whiskering comparison functor.
* `CategoryTheory.Bicategory.IsCommaObject`,
  `CategoryTheory.Bicategory.IsCommaObject.equiv`,
  `CategoryTheory.Bicategory.IsCommaObject.lift`,
  `CategoryTheory.Bicategory.IsCommaObject.liftConeIso`,
  `CategoryTheory.Bicategory.IsCommaObject.liftFstIso`,
  `CategoryTheory.Bicategory.IsCommaObject.liftSndIso`,
  `CategoryTheory.Bicategory.IsCommaObject.homEquiv`: universal comma objects and their `1`- and
  `2`-dimensional universal constructions.
* `CategoryTheory.Cat.commaCone`, `CategoryTheory.Cat.commaConeLiftObj`,
  `CategoryTheory.Cat.commaConeInverse`, `CategoryTheory.Cat.Hom.ofNatIso`,
  `CategoryTheory.Cat.commaConeEquiv`: realization of comma objects in `Cat` via `Comma`.
* `CategoryTheory.Cat.constPUnitTypeCommaCone`: degenerate constant `PUnit` comma cone in
  `Cat.{0, 1}`.

## Main results

* `CategoryTheory.Bicategory.CommaConeAt.hom_ext`,
  `CategoryTheory.Bicategory.CommaConeAt.fstIso`,
  `CategoryTheory.Bicategory.CommaConeAt.sndIso`,
  `CategoryTheory.Bicategory.CommaConeAt.isoMk`: extensionality and isomorphism characterization
  in `CommaConeAt W f g`.
* `CategoryTheory.Bicategory.isCommaObject_iff`,
  `CategoryTheory.Bicategory.IsCommaObject.ofEquivalence`,
  `CategoryTheory.Bicategory.IsCommaObject.lift_cell`,
  `CategoryTheory.Bicategory.IsCommaObject.whiskerLeftFunctor_map_homEquiv_symm`,
  `CategoryTheory.Bicategory.IsCommaObject.homEquiv_symm_whiskerRight_fst`,
  `CategoryTheory.Bicategory.IsCommaObject.homEquiv_symm_whiskerRight_snd`: equivalence
  characterization, transfer criterion, and `1`- and `2`-cell coherence for comma objects.
* `CategoryTheory.Cat.instIsCommaObjectCommaCone`: universality of `Cat.commaCone F G` in `Cat`.
* `CategoryTheory.Cat.instNontrivialCommaConeAtPUnitTypeId`,
  `CategoryTheory.Cat.nontrivial_commaConeAt_punit_typeId`,
  `CategoryTheory.Cat.isCommaObject_commaCone_typeId`,
  `CategoryTheory.Cat.not_isCommaObject_constPUnitTypeCommaCone`,
  `CategoryTheory.Cat.exists_not_isCommaObject_typeId`: nontriviality, positive, and sharpness
  witnesses on `Cat.of (Type 0)` in `Cat.{0, 1}`.

## References

* John W. Gray, *Formal Category Theory: Adjointness for 2-Categories*, Lecture Notes in
  Mathematics **391**, Springer-Verlag, Berlin, 1974, `doi:10.1007/bfb0061280`.
* Niles Johnson and Donald Yau, *2-Dimensional Categories*, Oxford University Press, 2021,
  `doi:10.1093/oso/9780198871378.001.0001`, `ISBN 978-0-19-887137-8`.
* Stephen Lack, *A 2-categories companion*, in *Towards Higher Categories*, IMA Vol. Math. Appl.
  **152**, Springer, New York, 2010, pp. 105–191, `doi:10.1007/978-1-4419-1524-5_4`.
* Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York, 1971, `doi:10.1007/978-1-4612-9839-7`.
* Ross Street, *Fibrations and Yoneda's lemma in a 2-category*, in *Category Seminar*, Lecture
  Notes in Mathematics **420**, Springer-Verlag, Berlin, 1974, pp. 104–133,
  `doi:10.1007/bfb0063102`.
* Axel Osmond, *On coslices and commas of locally finitely presentable categories*,
  arXiv:2104.06537 (2021) (source licensed under CC BY 4.0).

## Tags

category theory, bicategory, comma object, comma category, 2-category
-/

public section

universe w v u

namespace CategoryTheory

namespace Bicategory

section CommaCone

variable {B : Type u} [Bicategory.{w, v} B] {X Y Z : B}

/-- A comma cone over a cospan of `1`-morphisms `f : X ⟶ Z` and `g : Y ⟶ Z` in a bicategory `B`
consists of an apex `pt : B`, projection `1`-morphisms `fst : pt ⟶ X` and `snd : pt ⟶ Y`, and a
structural `2`-morphism `cell : fst ≫ f ⟶ snd ≫ g`. -/
structure CommaCone (f : X ⟶ Z) (g : Y ⟶ Z) where
  /-- The apex object of the comma cone. -/
  pt : B
  /-- The first projection `1`-morphism `pt ⟶ X`. -/
  fst : pt ⟶ X
  /-- The second projection `1`-morphism `pt ⟶ Y`. -/
  snd : pt ⟶ Y
  /-- The structural `2`-morphism `fst ≫ f ⟶ snd ≫ g`. -/
  cell : fst ≫ f ⟶ snd ≫ g

/-- A comma cone over `f : X ⟶ Z` and `g : Y ⟶ Z` with fixed apex `W : B`. -/
structure CommaConeAt (W : B) (f : X ⟶ Z) (g : Y ⟶ Z) where
  /-- The first projection `1`-morphism `W ⟶ X`. -/
  fst : W ⟶ X
  /-- The second projection `1`-morphism `W ⟶ Y`. -/
  snd : W ⟶ Y
  /-- The structural `2`-morphism `fst ≫ f ⟶ snd ≫ g`. -/
  cell : fst ≫ f ⟶ snd ≫ g

/-- A morphism of comma cones at apex `W` over `f : X ⟶ Z` and `g : Y ⟶ Z` consists of
`2`-morphisms `fst₂ : c₁.fst ⟶ c₂.fst` and `snd₂ : c₁.snd ⟶ c₂.snd` satisfying the pasting
square `(fst₂ ▷ f) ≫ c₂.cell = c₁.cell ≫ (snd₂ ▷ g)`. -/
@[ext]
structure CommaConeAt.Hom {W : B} {f : X ⟶ Z} {g : Y ⟶ Z} (c₁ c₂ : CommaConeAt W f g) where
  /-- The `2`-morphism between first projections. -/
  fst₂ : c₁.fst ⟶ c₂.fst
  /-- The `2`-morphism between second projections. -/
  snd₂ : c₁.snd ⟶ c₂.snd
  /-- Pasting coherence between `fst₂ ▷ f`, `snd₂ ▷ g`, and the cone `2`-cells. -/
  w : (fst₂ ▷ f) ≫ c₂.cell = c₁.cell ≫ (snd₂ ▷ g) := by cat_disch

attribute [reassoc (attr := simp)] CommaConeAt.Hom.w

/-- Comma cones with fixed apex `W` over `f` and `g` form a category under vertical composition
of component `2`-morphisms. -/
instance instCategoryCommaConeAt (W : B) (f : X ⟶ Z) (g : Y ⟶ Z) :
    Category (CommaConeAt W f g) where
  Hom := CommaConeAt.Hom
  id c :=
    { fst₂ := 𝟙 c.fst
      snd₂ := 𝟙 c.snd }
  comp α β :=
    { fst₂ := α.fst₂ ≫ β.fst₂
      snd₂ := α.snd₂ ≫ β.snd₂ }

namespace CommaConeAt

section

variable {W : B} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Morphisms in `CommaConeAt W f g` are determined by their two projection `2`-morphisms. -/
@[ext]
theorem hom_ext {c₁ c₂ : CommaConeAt W f g} {α β : c₁ ⟶ c₂}
    (h₁ : α.fst₂ = β.fst₂) (h₂ : α.snd₂ = β.snd₂) : α = β :=
  Hom.ext h₁ h₂

/-- First projection of the identity morphism in `CommaConeAt W f g`. -/
@[simp, grind =]
theorem id_fst₂ (c : CommaConeAt W f g) : (𝟙 c : c ⟶ c).fst₂ = 𝟙 c.fst := rfl

/-- Second projection of the identity morphism in `CommaConeAt W f g`. -/
@[simp, grind =]
theorem id_snd₂ (c : CommaConeAt W f g) : (𝟙 c : c ⟶ c).snd₂ = 𝟙 c.snd := rfl

/-- First projection of a composite morphism in `CommaConeAt W f g`. -/
@[simp, grind =]
theorem comp_fst₂ {c₁ c₂ c₃ : CommaConeAt W f g} (α : c₁ ⟶ c₂) (β : c₂ ⟶ c₃) :
    (α ≫ β).fst₂ = α.fst₂ ≫ β.fst₂ := rfl

/-- Second projection of a composite morphism in `CommaConeAt W f g`. -/
@[simp, grind =]
theorem comp_snd₂ {c₁ c₂ c₃ : CommaConeAt W f g} (α : c₁ ⟶ c₂) (β : c₂ ⟶ c₃) :
    (α ≫ β).snd₂ = α.snd₂ ≫ β.snd₂ := rfl

/-- Project an isomorphism in `CommaConeAt W f g` onto its first-projection `2`-isomorphism. -/
@[expose, simps]
def fstIso {c₁ c₂ : CommaConeAt W f g} (e : c₁ ≅ c₂) : c₁.fst ≅ c₂.fst where
  hom := e.hom.fst₂
  inv := e.inv.fst₂
  hom_inv_id := by rw [← comp_fst₂, e.hom_inv_id, id_fst₂]
  inv_hom_id := by rw [← comp_fst₂, e.inv_hom_id, id_fst₂]

/-- Project an isomorphism in `CommaConeAt W f g` onto its second-projection `2`-isomorphism. -/
@[expose, simps]
def sndIso {c₁ c₂ : CommaConeAt W f g} (e : c₁ ≅ c₂) : c₁.snd ≅ c₂.snd where
  hom := e.hom.snd₂
  inv := e.inv.snd₂
  hom_inv_id := by rw [← comp_snd₂, e.hom_inv_id, id_snd₂]
  inv_hom_id := by rw [← comp_snd₂, e.inv_hom_id, id_snd₂]

/-- Construct an isomorphism in `CommaConeAt W f g` from `2`-isomorphisms on the two projections
satisfying the forward pasting coherence square. -/
@[expose, simps]
def isoMk {c₁ c₂ : CommaConeAt W f g} (e₁ : c₁.fst ≅ c₂.fst) (e₂ : c₁.snd ≅ c₂.snd)
    (h : (e₁.hom ▷ f) ≫ c₂.cell = c₁.cell ≫ (e₂.hom ▷ g) := by cat_disch) : c₁ ≅ c₂ where
  hom :=
    { fst₂ := e₁.hom
      snd₂ := e₂.hom
      w := h }
  inv :=
    { fst₂ := e₁.inv
      snd₂ := e₂.inv
      w := by
        calc
          (e₁.inv ▷ f) ≫ c₁.cell
              = (e₁.inv ▷ f) ≫ (c₁.cell ≫ (e₂.hom ▷ g)) ≫ (e₂.inv ▷ g) := by
                simp only [Category.assoc, hom_inv_whiskerRight, Category.comp_id]
          _ = (e₁.inv ▷ f) ≫ ((e₁.hom ▷ f) ≫ c₂.cell) ≫ (e₂.inv ▷ g) := by rw [h]
          _ = ((e₁.inv ▷ f) ≫ (e₁.hom ▷ f)) ≫ c₂.cell ≫ (e₂.inv ▷ g) := by
            simp only [Category.assoc]
          _ = c₂.cell ≫ (e₂.inv ▷ g) := by
            simp only [inv_hom_whiskerRight, Category.id_comp] }

end

end CommaConeAt

namespace CommaCone

section

variable {f : X ⟶ Z} {g : Y ⟶ Z}

/-- View a `CommaCone f g` as a `CommaConeAt c.pt f g` over its own apex. -/
@[expose, simps]
def atPt (c : CommaCone f g) : CommaConeAt c.pt f g :=
  ⟨c.fst, c.snd, c.cell⟩

/-- Definitional expansion of `CommaCone.atPt`. -/
theorem atPt_def (c : CommaCone f g) : c.atPt = ⟨c.fst, c.snd, c.cell⟩ := rfl

attribute [grind =] atPt_fst atPt_snd atPt_cell

/-- Precompose a comma cone `c : CommaCone f g` on the left with a `1`-morphism `u : W ⟶ c.pt`,
forming a comma cone at `W` via associators and left whiskering. -/
@[expose, simps, implicit_reducible]
def whiskerLeftObj (c : CommaCone f g) {W : B} (u : W ⟶ c.pt) : CommaConeAt W f g where
  fst := u ≫ c.fst
  snd := u ≫ c.snd
  cell := (α_ u c.fst f).hom ≫ (u ◁ c.cell) ≫ (α_ u c.snd g).inv

/-- Definitional expansion of `CommaCone.whiskerLeftObj`. -/
theorem whiskerLeftObj_def (c : CommaCone f g) {W : B} (u : W ⟶ c.pt) :
    c.whiskerLeftObj u =
      { fst := u ≫ c.fst
        snd := u ≫ c.snd
        cell := (α_ u c.fst f).hom ≫ (u ◁ c.cell) ≫ (α_ u c.snd g).inv } := rfl

attribute [grind =] whiskerLeftObj_fst whiskerLeftObj_snd whiskerLeftObj_cell

/-- The canonical comparison functor `(W ⟶ c.pt) ⥤ CommaConeAt W f g` sending a `1`-morphism
`u : W ⟶ c.pt` to `c.whiskerLeftObj u` and a `2`-morphism `θ : u ⟶ u'` to `(θ ▷ c.fst, θ ▷ c.snd)`.
-/
@[expose, simps obj map_fst₂ map_snd₂, implicit_reducible]
def whiskerLeftFunctor (c : CommaCone f g) (W : B) : (W ⟶ c.pt) ⥤ CommaConeAt W f g where
  obj u := c.whiskerLeftObj u
  map θ :=
    { fst₂ := θ ▷ c.fst
      snd₂ := θ ▷ c.snd
      w := by
        dsimp only [whiskerLeftObj]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left]
        simp only [Category.assoc] }

/-- Definitional expansion of `CommaCone.whiskerLeftFunctor`. -/
theorem whiskerLeftFunctor_def (c : CommaCone f g) (W : B) :
    c.whiskerLeftFunctor W =
      { obj := fun u ↦ c.whiskerLeftObj u
        map := fun θ ↦
          { fst₂ := θ ▷ c.fst
            snd₂ := θ ▷ c.snd
            w := by
              dsimp only [whiskerLeftObj]
              rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
                associator_inv_naturality_left]
              simp only [Category.assoc] } } := rfl

attribute [grind =] whiskerLeftFunctor_obj whiskerLeftFunctor_map_fst₂ whiskerLeftFunctor_map_snd₂

end

end CommaCone

/-- A comma cone `c : CommaCone f g` in a bicategory `B` exhibits `c.pt` as a universal comma
object over `f` and `g` when left precomposition
`c.whiskerLeftFunctor W : (W ⟶ c.pt) ⥤ CommaConeAt W f g` is an equivalence of categories for
every test object `W : B`. -/
class IsCommaObject {f : X ⟶ Z} {g : Y ⟶ Z} (c : CommaCone f g) : Prop where
  /-- Left precomposition with `c` is an equivalence of categories at every test object `W`. -/
  isEquivalence_whiskerLeftFunctor (W : B) : (c.whiskerLeftFunctor W).IsEquivalence

/-- For any comma object `c`, `c.whiskerLeftFunctor W` is an equivalence of categories. -/
instance instIsEquivalenceWhiskerLeftFunctor {f : X ⟶ Z} {g : Y ⟶ Z} (c : CommaCone f g)
    [IsCommaObject c] (W : B) : (c.whiskerLeftFunctor W).IsEquivalence :=
  IsCommaObject.isEquivalence_whiskerLeftFunctor W

/-- Characterization of `IsCommaObject c` via objectwise categorical equivalence of
`c.whiskerLeftFunctor W`. -/
theorem isCommaObject_iff {f : X ⟶ Z} {g : Y ⟶ Z} (c : CommaCone f g) :
    IsCommaObject c ↔ ∀ W : B, (c.whiskerLeftFunctor W).IsEquivalence :=
  ⟨fun h ↦ h.isEquivalence_whiskerLeftFunctor, fun h ↦ ⟨h⟩⟩

namespace IsCommaObject

section

variable {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Construct `IsCommaObject c` from equivalences `(W ⟶ c.pt) ≌ CommaConeAt W f g` whose forward
functors are naturally isomorphic to `c.whiskerLeftFunctor W`. -/
theorem ofEquivalence (c : CommaCone f g)
    (e : ∀ W : B, (W ⟶ c.pt) ≌ CommaConeAt W f g)
    (he : ∀ W : B, Nonempty ((e W).functor ≅ c.whiskerLeftFunctor W)) :
    IsCommaObject c :=
  ⟨fun W ↦ Functor.isEquivalence_of_iso (he W).some⟩

/-- The universal equivalence `(W ⟶ c.pt) ≌ CommaConeAt W f g` induced by a comma object `c`. -/
@[expose]
noncomputable def equiv (c : CommaCone f g) [IsCommaObject c] (W : B) :
    (W ⟶ c.pt) ≌ CommaConeAt W f g :=
  (c.whiskerLeftFunctor W).asEquivalence

/-- Definitional expansion of `IsCommaObject.equiv`. -/
theorem equiv_def (c : CommaCone f g) [IsCommaObject c] (W : B) :
    equiv c W = (c.whiskerLeftFunctor W).asEquivalence := rfl

/-- The forward functor of `IsCommaObject.equiv c W` is `c.whiskerLeftFunctor W`. -/
@[simp, grind =]
theorem equiv_functor (c : CommaCone f g) [IsCommaObject c] (W : B) :
    (equiv c W).functor = c.whiskerLeftFunctor W := rfl

/-- The universal `1`-morphism `W ⟶ c.pt` induced by a comma cone `s : CommaConeAt W f g`. -/
@[expose]
noncomputable def lift (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) : W ⟶ c.pt :=
  (equiv c W).inverse.obj s

/-- Definitional expansion of `IsCommaObject.lift`. -/
theorem lift_def (c : CommaCone f g) [IsCommaObject c] {W : B} (s : CommaConeAt W f g) :
    lift c s = (equiv c W).inverse.obj s := rfl

/-- The universal isomorphism of comma cones `c.whiskerLeftObj (lift c s) ≅ s` in
`CommaConeAt W f g`. -/
@[expose]
noncomputable def liftConeIso (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) : c.whiskerLeftObj (lift c s) ≅ s :=
  (equiv c W).counitIso.app s

/-- Definitional expansion of `IsCommaObject.liftConeIso`. -/
theorem liftConeIso_def (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) :
    liftConeIso c s = (equiv c W).counitIso.app s := rfl

/-- The `2`-isomorphism `lift c s ≫ c.fst ≅ s.fst` on first projections for a lifted `1`-morphism
into a comma object. -/
@[expose]
noncomputable def liftFstIso (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) : lift c s ≫ c.fst ≅ s.fst :=
  CommaConeAt.fstIso (liftConeIso c s)

/-- Definitional expansion of `IsCommaObject.liftFstIso`. -/
theorem liftFstIso_def (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) :
    liftFstIso c s = CommaConeAt.fstIso (liftConeIso c s) := rfl

/-- Forward `2`-morphism of `IsCommaObject.liftFstIso c s`. -/
@[simp, grind =]
theorem liftFstIso_hom (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) :
    (liftFstIso c s).hom = (liftConeIso c s).hom.fst₂ := rfl

/-- Inverse `2`-morphism of `IsCommaObject.liftFstIso c s`. -/
@[simp, grind =]
theorem liftFstIso_inv (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) :
    (liftFstIso c s).inv = (liftConeIso c s).inv.fst₂ := rfl

/-- The `2`-isomorphism `lift c s ≫ c.snd ≅ s.snd` on second projections for a lifted `1`-morphism
into a comma object. -/
@[expose]
noncomputable def liftSndIso (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) : lift c s ≫ c.snd ≅ s.snd :=
  CommaConeAt.sndIso (liftConeIso c s)

/-- Definitional expansion of `IsCommaObject.liftSndIso`. -/
theorem liftSndIso_def (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) :
    liftSndIso c s = CommaConeAt.sndIso (liftConeIso c s) := rfl

/-- Forward `2`-morphism of `IsCommaObject.liftSndIso c s`. -/
@[simp, grind =]
theorem liftSndIso_hom (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) :
    (liftSndIso c s).hom = (liftConeIso c s).hom.snd₂ := rfl

/-- Inverse `2`-morphism of `IsCommaObject.liftSndIso c s`. -/
@[simp, grind =]
theorem liftSndIso_inv (c : CommaCone f g) [IsCommaObject c] {W : B}
    (s : CommaConeAt W f g) :
    (liftSndIso c s).inv = (liftConeIso c s).inv.snd₂ := rfl

/-- Pasting coherence relating `liftFstIso c s`, `liftSndIso c s`, and the structural `2`-cells of
`c.whiskerLeftObj (lift c s)` and `s`. -/
theorem lift_cell (c : CommaCone f g) [IsCommaObject c] {W : B} (s : CommaConeAt W f g) :
    ((liftFstIso c s).hom ▷ f) ≫ s.cell =
      (c.whiskerLeftObj (lift c s)).cell ≫ ((liftSndIso c s).hom ▷ g) :=
  (liftConeIso c s).hom.w

/-- Bijection between `2`-morphisms `u₁ ⟶ u₂` into a comma object `c.pt` and morphisms of
whiskered comma cones `c.whiskerLeftObj u₁ ⟶ c.whiskerLeftObj u₂`. -/
@[expose]
noncomputable def homEquiv (c : CommaCone f g) [IsCommaObject c] {W : B}
    (u₁ u₂ : W ⟶ c.pt) : (u₁ ⟶ u₂) ≃ (c.whiskerLeftObj u₁ ⟶ c.whiskerLeftObj u₂) :=
  (equiv c W).fullyFaithfulFunctor.homEquiv

/-- Definitional expansion of `IsCommaObject.homEquiv`. -/
theorem homEquiv_def (c : CommaCone f g) [IsCommaObject c] {W : B} (u₁ u₂ : W ⟶ c.pt) :
    homEquiv c u₁ u₂ = (equiv c W).fullyFaithfulFunctor.homEquiv := rfl

/-- Action of `IsCommaObject.homEquiv c u₁ u₂` on a `2`-morphism `θ : u₁ ⟶ u₂`. -/
@[simp, grind =]
theorem homEquiv_apply (c : CommaCone f g) [IsCommaObject c] {W : B}
    {u₁ u₂ : W ⟶ c.pt} (θ : u₁ ⟶ u₂) :
    homEquiv c u₁ u₂ θ = (c.whiskerLeftFunctor W).map θ := rfl

/-- Applying `c.whiskerLeftFunctor W` to `(homEquiv c u₁ u₂).symm α` recovers `α`. -/
@[simp, grind =]
theorem whiskerLeftFunctor_map_homEquiv_symm (c : CommaCone f g) [IsCommaObject c] {W : B}
    {u₁ u₂ : W ⟶ c.pt} (α : c.whiskerLeftObj u₁ ⟶ c.whiskerLeftObj u₂) :
    (c.whiskerLeftFunctor W).map ((homEquiv c u₁ u₂).symm α) = α :=
  (homEquiv c u₁ u₂).apply_symm_apply α

/-- First-projection whiskering of the inverse `2`-cell equivalence `(homEquiv c u₁ u₂).symm α`. -/
@[simp, grind =]
theorem homEquiv_symm_whiskerRight_fst (c : CommaCone f g) [IsCommaObject c] {W : B}
    {u₁ u₂ : W ⟶ c.pt} (α : c.whiskerLeftObj u₁ ⟶ c.whiskerLeftObj u₂) :
    (homEquiv c u₁ u₂).symm α ▷ c.fst = α.fst₂ := by
  rw [← CommaCone.whiskerLeftFunctor_map_fst₂ c W, whiskerLeftFunctor_map_homEquiv_symm]

/-- Second-projection whiskering of the inverse `2`-cell equivalence `(homEquiv c u₁ u₂).symm α`.
-/
@[simp, grind =]
theorem homEquiv_symm_whiskerRight_snd (c : CommaCone f g) [IsCommaObject c] {W : B}
    {u₁ u₂ : W ⟶ c.pt} (α : c.whiskerLeftObj u₁ ⟶ c.whiskerLeftObj u₂) :
    (homEquiv c u₁ u₂).symm α ▷ c.snd = α.snd₂ := by
  rw [← CommaCone.whiskerLeftFunctor_map_snd₂ c W, whiskerLeftFunctor_map_homEquiv_symm]

end

end IsCommaObject

end CommaCone

end Bicategory

namespace Cat

open Bicategory

section CommaObject

variable {X Y Z : Cat.{v, max v u}}

/-- The canonical comma cone in `Cat` over `F : X ⟶ Z` and `G : Y ⟶ Z`, with apex
`Cat.of (Comma F.toFunctor G.toFunctor)`, projections `Comma.fst` and `Comma.snd`, and structural
`2`-morphism `Comma.natTrans`. -/
@[expose, simps, implicit_reducible]
def commaCone (F : X ⟶ Z) (G : Y ⟶ Z) : Bicategory.CommaCone F G where
  pt := Cat.of (Comma F.toFunctor G.toFunctor)
  fst := (Comma.fst F.toFunctor G.toFunctor).toCatHom
  snd := (Comma.snd F.toFunctor G.toFunctor).toCatHom
  cell := (Comma.natTrans F.toFunctor G.toFunctor).toCatHom₂

/-- Definitional expansion of `Cat.commaCone`. -/
theorem commaCone_def (F : X ⟶ Z) (G : Y ⟶ Z) :
    commaCone F G =
      { pt := Cat.of (Comma F.toFunctor G.toFunctor)
        fst := (Comma.fst F.toFunctor G.toFunctor).toCatHom
        snd := (Comma.snd F.toFunctor G.toFunctor).toCatHom
        cell := (Comma.natTrans F.toFunctor G.toFunctor).toCatHom₂ } := rfl

/-- The functor `W ⥤ Comma F.toFunctor G.toFunctor` assembled from a comma cone
`s : Bicategory.CommaConeAt W F G` in `Cat`. -/
@[expose, simps, implicit_reducible]
def commaConeLiftObj (F : X ⟶ Z) (G : Y ⟶ Z) {W : Cat.{v, max v u}}
    (s : Bicategory.CommaConeAt W F G) : W ⥤ Comma F.toFunctor G.toFunctor where
  obj w :=
    { left := s.fst.toFunctor.obj w
      right := s.snd.toFunctor.obj w
      hom := s.cell.toNatTrans.app w }
  map φ :=
    { left := s.fst.toFunctor.map φ
      right := s.snd.toFunctor.map φ
      w := s.cell.toNatTrans.naturality φ }

/-- Definitional expansion of `Cat.commaConeLiftObj`. -/
theorem commaConeLiftObj_def (F : X ⟶ Z) (G : Y ⟶ Z) {W : Cat.{v, max v u}}
    (s : Bicategory.CommaConeAt W F G) :
    commaConeLiftObj F G s =
      { obj := fun w ↦
          { left := s.fst.toFunctor.obj w
            right := s.snd.toFunctor.obj w
            hom := s.cell.toNatTrans.app w }
        map := fun φ ↦
          { left := s.fst.toFunctor.map φ
            right := s.snd.toFunctor.map φ
            w := s.cell.toNatTrans.naturality φ }
        map_id := fun _ ↦ Comma.hom_ext _ _ (Functor.map_id _ _) (Functor.map_id _ _)
        map_comp := fun _ _ ↦
          Comma.hom_ext _ _ (Functor.map_comp _ _ _) (Functor.map_comp _ _ _) } := rfl

/-- The explicit inverse functor `Bicategory.CommaConeAt W F G ⥤ (W ⟶ (commaCone F G).pt)`
assembling a comma cone `s` at `W` in `Cat` into a functor `W ⥤ Comma F.toFunctor G.toFunctor`. -/
@[expose, simps!, implicit_reducible]
def commaConeInverse (F : X ⟶ Z) (G : Y ⟶ Z) (W : Cat.{v, max v u}) :
    Bicategory.CommaConeAt W F G ⥤ (W ⟶ (commaCone F G).pt) where
  obj s := (commaConeLiftObj F G s).toCatHom
  map {s₁ s₂} α :=
    ({ app := fun w ↦
         { left := α.fst₂.toNatTrans.app w
           right := α.snd₂.toNatTrans.app w
           w := congrArg (fun θ ↦ θ.toNatTrans.app w) α.w }
       naturality := fun _ _ φ ↦ by
         ext
         · exact α.fst₂.toNatTrans.naturality φ
         · exact α.snd₂.toNatTrans.naturality φ } :
      commaConeLiftObj F G s₁ ⟶ commaConeLiftObj F G s₂).toCatHom₂

/-- Definitional expansion of `Cat.commaConeInverse`. -/
theorem commaConeInverse_def (F : X ⟶ Z) (G : Y ⟶ Z) (W : Cat.{v, max v u}) :
    commaConeInverse F G W =
      { obj := fun s ↦ (commaConeLiftObj F G s).toCatHom
        map := fun {s₁ s₂} α ↦
          ({ app := fun w ↦
               { left := α.fst₂.toNatTrans.app w
                 right := α.snd₂.toNatTrans.app w
                 w := congrArg (fun θ ↦ θ.toNatTrans.app w) α.w }
             naturality := fun _ _ φ ↦ by
               ext
               · exact α.fst₂.toNatTrans.naturality φ
               · exact α.snd₂.toNatTrans.naturality φ } :
            commaConeLiftObj F G s₁ ⟶ commaConeLiftObj F G s₂).toCatHom₂ } := rfl

/-- Construct a `2`-isomorphism `H₁ ≅ H₂` in `Cat` from a natural isomorphism
`H₁.toFunctor ≅ H₂.toFunctor`. -/
@[expose, simps]
def Hom.ofNatIso {C D : Cat.{v, u}} {H₁ H₂ : C ⟶ D} (e : H₁.toFunctor ≅ H₂.toFunctor) :
    H₁ ≅ H₂ where
  hom := e.hom.toCatHom₂
  inv := e.inv.toCatHom₂
  hom_inv_id := Cat.Hom₂.ext e.hom_inv_id
  inv_hom_id := Cat.Hom₂.ext e.inv_hom_id

/-- The explicit equivalence `(W ⟶ (commaCone F G).pt) ≌ Bicategory.CommaConeAt W F G` exhibiting
`Comma F.toFunctor G.toFunctor` as the universal comma object of `F` and `G` in `Cat`. -/
@[expose, simps!]
def commaConeEquiv (F : X ⟶ Z) (G : Y ⟶ Z) (W : Cat.{v, max v u}) :
    (W ⟶ (commaCone F G).pt) ≌ Bicategory.CommaConeAt W F G where
  functor := (commaCone F G).whiskerLeftFunctor W
  inverse := commaConeInverse F G W
  unitIso :=
    NatIso.ofComponents
      (fun u ↦
        Hom.ofNatIso
          (NatIso.ofComponents
            (fun w ↦
              Comma.isoMk (Iso.refl (u.toFunctor.obj w).left)
                (Iso.refl (u.toFunctor.obj w).right) (by simp))
            (fun φ ↦ Comma.hom_ext _ _ (by simp) (by simp))))
      (fun θ ↦ by
        ext w
        exact Comma.hom_ext _ _ (by simp) (by simp))
  counitIso :=
    NatIso.ofComponents
      (fun s ↦
        Bicategory.CommaConeAt.isoMk
          (Hom.ofNatIso (NatIso.ofComponents (fun w ↦ Iso.refl (s.fst.toFunctor.obj w))
            (fun _ ↦ by simp)))
          (Hom.ofNatIso (NatIso.ofComponents (fun w ↦ Iso.refl (s.snd.toFunctor.obj w))
            (fun _ ↦ by simp)))
          (by ext w; simp))
      (fun α ↦ by ext w <;> simp)
  functor_unitIso_comp u := by
    ext w <;> simp

/-- Every cospan `F : X ⟶ Z`, `G : Y ⟶ Z` in `Cat.{v, max v u}` has `Cat.commaCone F G` as a
universal comma object. -/
instance instIsCommaObjectCommaCone (F : X ⟶ Z) (G : Y ⟶ Z) :
    Bicategory.IsCommaObject (commaCone F G) :=
  ⟨fun W ↦ (commaConeEquiv F G W).isEquivalence_functor⟩

end CommaObject

section Witnesses

/-- Comma cones over `(𝟙 (Cat.of (Type 0)), 𝟙 (Cat.of (Type 0)))` with apex
`(Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})` form a nontrivial type, witnessed by the
constant `PEmpty` and constant `PUnit` cones. -/
instance instNontrivialCommaConeAtPUnitTypeId :
    Nontrivial
      (Bicategory.CommaConeAt (Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})
        (𝟙 (Cat.of (Type 0))) (𝟙 (Cat.of (Type 0)))) where
  exists_pair_ne := by
    refine
      ⟨{ fst := ((Functor.const _).obj PEmpty.{1}).toCatHom
         snd := ((Functor.const _).obj PEmpty.{1}).toCatHom
         cell := 𝟙 _ },
       { fst := ((Functor.const _).obj PUnit.{1}).toCatHom
         snd := ((Functor.const _).obj PUnit.{1}).toCatHom
         cell := 𝟙 _ }, ?_⟩
    intro h
    have hobj : PEmpty.{1} = PUnit.{1} :=
      congrArg (fun c ↦ c.fst.toFunctor.obj (ShrinkHoms.toShrinkHoms ⟨PUnit.unit⟩)) h
    exact PEmpty.elim (hobj ▸ PUnit.unit)

/-- Nontriviality of `Bicategory.CommaConeAt` at
`(Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})` over the identity cospan on
`Cat.of (Type 0)`. -/
theorem nontrivial_commaConeAt_punit_typeId :
    Nontrivial
      (Bicategory.CommaConeAt (Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})
        (𝟙 (Cat.of (Type 0))) (𝟙 (Cat.of (Type 0)))) :=
  inferInstance

/-- Positive witness: `Cat.commaCone (𝟙 (Cat.of (Type 0))) (𝟙 (Cat.of (Type 0)))` is a universal
comma object in `Cat.{0, 1}`. -/
theorem isCommaObject_commaCone_typeId :
    Bicategory.IsCommaObject (commaCone (𝟙 (Cat.of (Type 0))) (𝟙 (Cat.of (Type 0)))) :=
  inferInstance

/-- Degenerate comma cone over `(𝟙 (Cat.of (Type 0)), 𝟙 (Cat.of (Type 0)))` with one-object apex
`(Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})` and constant `PUnit` projections. -/
@[expose, simps]
noncomputable def constPUnitTypeCommaCone :
    Bicategory.CommaCone (𝟙 (Cat.of (Type 0))) (𝟙 (Cat.of (Type 0))) where
  pt := (Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})
  fst := ((Functor.const _).obj PUnit.{1}).toCatHom
  snd := ((Functor.const _).obj PUnit.{1}).toCatHom
  cell := 𝟙 _

/-- Definitional expansion of `Cat.constPUnitTypeCommaCone`. -/
theorem constPUnitTypeCommaCone_def :
    constPUnitTypeCommaCone =
      { pt := (Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})
        fst := ((Functor.const _).obj PUnit.{1}).toCatHom
        snd := ((Functor.const _).obj PUnit.{1}).toCatHom
        cell := 𝟙 _ } := rfl

/-- Sharpness witness: replacing `Comma (𝟭 (Type 0)) (𝟭 (Type 0))` by the one-object category
`(Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})` with constant `PUnit` projections fails
`Bicategory.IsCommaObject`, since the constant `PEmpty` cone admits no `2`-isomorphic lift. -/
theorem not_isCommaObject_constPUnitTypeCommaCone :
    ¬ Bicategory.IsCommaObject constPUnitTypeCommaCone := by
  intro h
  let emptyCone :
      Bicategory.CommaConeAt (Cat.of (ShrinkHoms (Discrete PUnit.{2})) : Cat.{0, 1})
        (𝟙 (Cat.of (Type 0))) (𝟙 (Cat.of (Type 0))) :=
    { fst := ((Functor.const _).obj PEmpty.{1}).toCatHom
      snd := ((Functor.const _).obj PEmpty.{1}).toCatHom
      cell := 𝟙 _ }
  let e := Bicategory.IsCommaObject.liftFstIso constPUnitTypeCommaCone emptyCone
  have f : PUnit.{1} ⟶ PEmpty.{1} :=
    e.hom.toNatTrans.app (ShrinkHoms.toShrinkHoms ⟨PUnit.unit⟩)
  exact PEmpty.elim (f PUnit.unit)

/-- Not every comma cone over `(𝟙 (Cat.of (Type 0)), 𝟙 (Cat.of (Type 0)))` in `Cat.{0, 1}` is a
universal comma object. -/
theorem exists_not_isCommaObject_typeId :
    ∃ c : Bicategory.CommaCone (𝟙 (Cat.of (Type 0))) (𝟙 (Cat.of (Type 0))),
      ¬ Bicategory.IsCommaObject c :=
  ⟨constPUnitTypeCommaCone, not_isCommaObject_constPUnitTypeCommaCone⟩

end Witnesses

end Cat

end CategoryTheory
