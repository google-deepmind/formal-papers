module

public import PaperLib.CategoryTheory.MorphismProperty.OrthogonalFactorization
public import Mathlib.CategoryTheory.MorphismProperty.Comma

import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory

/-!
# Functoriality and Categorical Transfer of Orthogonal Factorization Systems

This module establishes automatic functoriality of orthogonal factorization systems on arbitrary
categories (`CategoryTheory.MorphismProperty.FactorizationData.toFunctorial` and
`CategoryTheory.MorphismProperty.IsOrthogonalFactorization.instHasFunctorialFactorization`) and
transfers unique diagonal lifting and orthogonal factorization systems to functor categories,
equivalent categories, slice categories (`Over S`), and coslice categories (`Under S`).

## Main declarations
- `CategoryTheory.MorphismProperty.FactorizationData.mapArrow`,
  `CategoryTheory.MorphismProperty.FactorizationData.toFunctorial`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.instHasFunctorialFactorization`,
  `CategoryTheory.MorphismProperty.FunctorialFactorizationData.mapZ_eq_mapArrow`:
  unique extension of any pointwise `(W₁, W₂)`-factorization choice on an orthogonal factorization
  system to a functorial factorization on `Arrow C`, showing that every orthogonal factorization
  system automatically satisfies `HasFunctorialFactorization W₁ W₂`.
- `CategoryTheory.HasUniqueLiftingProperty.functorCategory`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.functorCategory`,
  `CategoryTheory.MorphismProperty.ullp_functorCategory_of_isOrthogonalFactorization`,
  `CategoryTheory.MorphismProperty.urlp_functorCategory_of_isOrthogonalFactorization`:
  cross-index pointwise criterion for unique diagonal lifting in functor categories `J ⥤ C` and
  the induced objectwise orthogonal factorization system
  `(W₁.functorCategory J, W₂.functorCategory J)`.
- `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.inverseImage`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.map`,
  `CategoryTheory.MorphismProperty.isOrthogonalFactorization_inverseImage_iff`,
  `CategoryTheory.MorphismProperty.isOrthogonalFactorization_map_iff`,
  `IsOrthogonalFactorization.inverseImage_left_eq_iff_inverseImage_right_eq`,
  `IsOrthogonalFactorization.forall_map_left_iff_forall_map_right`,
  `IsOrthogonalFactorization.map_left_iff_of_map_right_iff`,
  `IsOrthogonalFactorization.map_right_iff_of_map_left_iff`:
  transfer of orthogonal factorization systems along equivalences of categories via inverse image
  and essential arrow image, and equivalence between preserving/reflecting left classes and
  preserving/reflecting right classes.
- `CategoryTheory.HasUniqueLiftingProperty.over`, `CategoryTheory.HasUniqueLiftingProperty.under`,
  `CategoryTheory.MorphismProperty.IsStableUnderRetracts.over`,
  `CategoryTheory.MorphismProperty.IsStableUnderRetracts.under`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.over`,
  `CategoryTheory.MorphismProperty.IsOrthogonalFactorization.under`:
  lifting properties and induced orthogonal factorization systems on slice categories `Over S` and
  coslice categories `Under S`.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

open Category

/-! ### Part 1: Canonical Functoriality of Orthogonal Factorization Systems -/

namespace MorphismProperty

section AutomaticFunctoriality

variable {C : Type u} [Category.{v} C]

namespace FactorizationData

/-- Given an orthogonal factorization system `(W₁, W₂)` on `C` and any pointwise factorization
choice `d : FactorizationData W₁ W₂`, every morphism `φ : f ⟶ g` in `Arrow C` induces a unique
diagonal morphism `(d f.hom).Z ⟶ (d g.hom).Z` between the intermediate objects making both the
left-factor and right-factor squares commute. -/
noncomputable def mapArrow {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) :
    (d f.hom).Z ⟶ (d g.hom).Z :=
  have : HasUniqueLiftingProperty (d f.hom).i (d g.hom).p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem _ _ (d f.hom).hi (d g.hom).hp
  (⟨by rw [assoc, (d g.hom).fac, φ.w, ← (d f.hom).fac_assoc]⟩ :
    CommSq (φ.left ≫ (d g.hom).i) (d f.hom).i (d g.hom).p ((d f.hom).p ≫ φ.right)).lift

/-- Definitional characterization of `FactorizationData.mapArrow` as the diagonal lift of the
associated square from `(d f.hom).i` to `(d g.hom).p`. -/
lemma mapArrow_def {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) :
    mapArrow d φ =
      (have : HasUniqueLiftingProperty (d f.hom).i (d g.hom).p :=
        IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem _ _ (d f.hom).hi (d g.hom).hp
       (⟨by rw [assoc, (d g.hom).fac, φ.w, ← (d f.hom).fac_assoc]⟩ :
        CommSq (φ.left ≫ (d g.hom).i) (d f.hom).i (d g.hom).p
          ((d f.hom).p ≫ φ.right)).lift) :=
  rfl

/-- Naturality of the left factorization map with respect to `FactorizationData.mapArrow`. -/
@[reassoc (attr := simp), grind =]
theorem comp_mapArrow {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) :
    (d f.hom).i ≫ mapArrow d φ = φ.left ≫ (d g.hom).i := by
  have : HasUniqueLiftingProperty (d f.hom).i (d g.hom).p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem _ _ (d f.hom).hi (d g.hom).hp
  exact CommSq.fac_left
    (⟨by rw [assoc, (d g.hom).fac, φ.w, ← (d f.hom).fac_assoc]⟩ :
      CommSq (φ.left ≫ (d g.hom).i) (d f.hom).i (d g.hom).p ((d f.hom).p ≫ φ.right))

/-- Naturality of the right factorization map with respect to `FactorizationData.mapArrow`. -/
@[reassoc, simp, grind =]
theorem mapArrow_comp_p {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) :
    mapArrow d φ ≫ (d g.hom).p = (d f.hom).p ≫ φ.right := by
  have : HasUniqueLiftingProperty (d f.hom).i (d g.hom).p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem _ _ (d f.hom).hi (d g.hom).hp
  exact CommSq.fac_right
    (⟨by rw [assoc, (d g.hom).fac, φ.w, ← (d f.hom).fac_assoc]⟩ :
      CommSq (φ.left ≫ (d g.hom).i) (d f.hom).i (d g.hom).p ((d f.hom).p ≫ φ.right))

/-- Uniqueness of the intermediate morphism `mapArrow d φ` induced by an arrow morphism `φ`. -/
theorem mapArrow_uniq {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g)
    (m : (d f.hom).Z ⟶ (d g.hom).Z)
    (hm₁ : (d f.hom).i ≫ m = φ.left ≫ (d g.hom).i)
    (hm₂ : m ≫ (d g.hom).p = (d f.hom).p ≫ φ.right) :
    m = mapArrow d φ := by
  have : HasUniqueLiftingProperty (d f.hom).i (d g.hom).p :=
    IsOrthogonalFactorization.hasUniqueLiftingProperty_of_mem _ _ (d f.hom).hi (d g.hom).hp
  exact HasUniqueLiftingProperty.lift_eq_of_fac
    (⟨by rw [assoc, (d g.hom).fac, φ.w, ← (d f.hom).fac_assoc]⟩ :
      CommSq (φ.left ≫ (d g.hom).i) (d f.hom).i (d g.hom).p ((d f.hom).p ≫ φ.right))
    m (mapArrow d φ) hm₁ hm₂ (comp_mapArrow d φ) (mapArrow_comp_p d φ)

/-- Existence and uniqueness of the intermediate factorization morphism for any arrow morphism
`φ : f ⟶ g` in an orthogonal factorization system. -/
theorem existsUnique_arrow_lift {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) :
    ∃! m : (d f.hom).Z ⟶ (d g.hom).Z,
      (d f.hom).i ≫ m = φ.left ≫ (d g.hom).i ∧ m ≫ (d g.hom).p = (d f.hom).p ≫ φ.right :=
  ⟨mapArrow d φ, ⟨comp_mapArrow d φ, mapArrow_comp_p d φ⟩,
    fun m ⟨hm₁, hm₂⟩ ↦ mapArrow_uniq d φ m hm₁ hm₂⟩

/-- `FactorizationData.mapArrow` preserves identity morphisms in `Arrow C`. -/
@[simp, grind =]
theorem mapArrow_id {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) (f : CategoryTheory.Arrow C) :
    mapArrow d (𝟙 f) = 𝟙 (d f.hom).Z :=
  (mapArrow_uniq d (𝟙 f) (𝟙 (d f.hom).Z) (by simp) (by simp)).symm

/-- `FactorizationData.mapArrow` preserves composition of morphisms in `Arrow C`. -/
@[reassoc, simp, grind =]
theorem mapArrow_comp {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g h : CategoryTheory.Arrow C} (φ : f ⟶ g) (ψ : g ⟶ h) :
    mapArrow d (φ ≫ ψ) = mapArrow d φ ≫ mapArrow d ψ :=
  (mapArrow_uniq d (φ ≫ ψ) (mapArrow d φ ≫ mapArrow d ψ)
    (by rw [comp_mapArrow_assoc, comp_mapArrow, CategoryTheory.Arrow.comp_left, assoc])
    (by rw [assoc, mapArrow_comp_p, mapArrow_comp_p_assoc, CategoryTheory.Arrow.comp_right])).symm

/-- Canonical upgrade of any pointwise `(W₁, W₂)`-factorization `d : FactorizationData W₁ W₂` in an
orthogonal factorization system to a `FunctorialFactorizationData W₁ W₂`. -/
noncomputable def toFunctorial {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) : FunctorialFactorizationData W₁ W₂ where
  Z :=
    { obj := fun f ↦ (d f.hom).Z
      map := fun φ ↦ mapArrow d φ
      map_id := fun f ↦ mapArrow_id d f
      map_comp := fun φ ψ ↦ mapArrow_comp d φ ψ }
  i :=
    { app := fun f ↦ (d f.hom).i
      naturality := fun _ _ φ ↦ (comp_mapArrow d φ).symm }
  p :=
    { app := fun f ↦ (d f.hom).p
      naturality := fun _ _ φ ↦ mapArrow_comp_p d φ }
  fac := by
    ext f
    exact (d f.hom).fac
  hi := fun f ↦ (d f.hom).hi
  hp := fun f ↦ (d f.hom).hp

/-- Definitional unfolding of `FactorizationData.toFunctorial`. -/
lemma toFunctorial_def {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) :
    toFunctorial d =
      { Z :=
          { obj := fun f ↦ (d f.hom).Z
            map := fun φ ↦ mapArrow d φ
            map_id := fun f ↦ mapArrow_id d f
            map_comp := fun φ ψ ↦ mapArrow_comp d φ ψ }
        i :=
          { app := fun f ↦ (d f.hom).i
            naturality := fun _ _ φ ↦ (comp_mapArrow d φ).symm }
        p :=
          { app := fun f ↦ (d f.hom).p
            naturality := fun _ _ φ ↦ mapArrow_comp_p d φ }
        fac := by ext f; exact (d f.hom).fac
        hi := fun f ↦ (d f.hom).hi
        hp := fun f ↦ (d f.hom).hp } :=
  rfl

/-- On objects, the intermediate-object functor `(toFunctorial d).Z` evaluates to `(d f.hom).Z`. -/
@[simp, grind =]
lemma toFunctorial_Z_obj {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) (f : CategoryTheory.Arrow C) :
    (toFunctorial d).Z.obj f = (d f.hom).Z :=
  rfl

/-- On morphisms, the intermediate-object functor `(toFunctorial d).Z` acts by `mapArrow d`. -/
@[simp, grind =]
lemma toFunctorial_Z_map {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) :
    (toFunctorial d).Z.map φ = mapArrow d φ :=
  rfl

/-- The `f`-component of the left natural transformation `(toFunctorial d).i` is `(d f.hom).i`. -/
@[simp, grind =]
lemma toFunctorial_i_app {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) (f : CategoryTheory.Arrow C) :
    (toFunctorial d).i.app f = (d f.hom).i :=
  rfl

/-- The `f`-component of the right natural transformation `(toFunctorial d).p` is `(d f.hom).p`. -/
@[simp, grind =]
lemma toFunctorial_p_app {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) (f : CategoryTheory.Arrow C) :
    (toFunctorial d).p.app f = (d f.hom).p :=
  rfl

/-- Passing from `toFunctorial d` back to pointwise `factorizationData` recovers `d`. -/
@[simp, grind =]
lemma toFunctorial_factorizationData {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] (d : FactorizationData W₁ W₂) {X Y : C} (f : X ⟶ Y) :
    (toFunctorial d).factorizationData f = d f :=
  rfl

/-- `FactorizationData.mapArrow` sends isomorphisms in `Arrow C` to isomorphisms in `C`. -/
instance isIso_mapArrow {W₁ W₂ : MorphismProperty C} [IsOrthogonalFactorization W₁ W₂]
    (d : FactorizationData W₁ W₂) {f g : CategoryTheory.Arrow C} (φ : f ⟶ g) [IsIso φ] :
    IsIso (mapArrow d φ) := by
  rw [← toFunctorial_Z_map d φ]
  exact (toFunctorial d).Z.map_isIso φ

end FactorizationData

/-- Uniqueness of functorial action on intermediate objects: for any functorial
`(W₁, W₂)`-factorization `F` in an orthogonal factorization system, its arrow action `F.mapZ φ`
coincides with `FactorizationData.mapArrow F.factorizationData φ`. -/
theorem FunctorialFactorizationData.mapZ_eq_mapArrow {W₁ W₂ : MorphismProperty C}
    [IsOrthogonalFactorization W₁ W₂] (F : FunctorialFactorizationData W₁ W₂)
    {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) :
    F.mapZ φ = FactorizationData.mapArrow F.factorizationData φ :=
  FactorizationData.mapArrow_uniq F.factorizationData φ (F.mapZ φ) (F.i_mapZ φ) (F.mapZ_p φ)

namespace IsOrthogonalFactorization

/-- Every orthogonal factorization system `(W₁, W₂)` automatically admits a functorial
factorization (`HasFunctorialFactorization W₁ W₂`). -/
instance instHasFunctorialFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] : HasFunctorialFactorization W₁ W₂ :=
  ⟨⟨FactorizationData.toFunctorial (factorizationData W₁ W₂)⟩⟩

end IsOrthogonalFactorization

end AutomaticFunctoriality

end MorphismProperty

/-! ### Part 2: Functor Categories -/

section FunctorCategoryLifting

variable {C : Type u} [Category.{v} C] {J : Type u'} [Category.{v'} J]

/-- Cross-index pointwise criterion for unique diagonal lifting in the functor category `J ⥤ C`:
if `i.app j₁` has the unique left lifting property against `p.app j₂` for every pair of objects
`j₁, j₂ : J`, then the natural transformation `i` has the unique left lifting property against
`p` in `J ⥤ C`. -/
theorem HasUniqueLiftingProperty.functorCategory {F G X Y : J ⥤ C} (i : F ⟶ G) (p : X ⟶ Y)
    (h : ∀ (j₁ j₂ : J), HasUniqueLiftingProperty (i.app j₁) (p.app j₂)) :
    HasUniqueLiftingProperty i p := by
  have := h
  refine
    { toHasLiftingProperty := ⟨fun {f g} sq ↦ ?_⟩
      subsingleton_liftStruct := fun {f g} sq ↦ ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext ?_⟩ }
  · let sqApp (j : J) : CommSq (f.app j) (i.app j) (p.app j) (g.app j) := ⟨congr_app sq.w j⟩
    refine ⟨⟨{
      l :=
        { app := fun j ↦ (sqApp j).lift
          naturality := fun j₁ j₂ u ↦ by
            have sqNat :
                CommSq (f.app j₁ ≫ X.map u) (i.app j₁) (p.app j₂) (g.app j₁ ≫ Y.map u) :=
              ⟨by rw [assoc, p.naturality, ← assoc, (sqApp j₁).w, assoc]⟩
            refine HasUniqueLiftingProperty.lift_eq_of_fac sqNat
              (G.map u ≫ (sqApp j₂).lift) ((sqApp j₁).lift ≫ X.map u) ?_ ?_ ?_ ?_
            · rw [← assoc, ← i.naturality, assoc, (sqApp j₂).fac_left, f.naturality]
            · rw [assoc, (sqApp j₂).fac_right, g.naturality]
            · rw [← assoc, (sqApp j₁).fac_left]
            · rw [assoc, p.naturality, ← assoc, (sqApp j₁).fac_right] }
      fac_left := by ext j; exact (sqApp j).fac_left
      fac_right := by ext j; exact (sqApp j).fac_right }⟩⟩
  · ext j
    exact HasUniqueLiftingProperty.lift_eq_of_fac ⟨congr_app sq.w j⟩
      (l₁.l.app j) (l₂.l.app j)
      (congr_app l₁.fac_left j) (congr_app l₁.fac_right j)
      (congr_app l₂.fac_left j) (congr_app l₂.fac_right j)

end FunctorCategoryLifting

namespace MorphismProperty

section FunctorCategoryOFS

variable {C : Type u} [Category.{v} C]

/-- Componentwise characterization of `MorphismProperty.functorCategory`: a morphism `f : F ⟶ G`
lies in `W.functorCategory J` iff every component `f.app j` lies in `W`. -/
@[simp, grind =]
lemma functorCategory_iff (W : MorphismProperty C) {J : Type u'} [Category.{v'} J]
    {F G : J ⥤ C} (f : F ⟶ G) :
    W.functorCategory J f ↔ ∀ j : J, W (f.app j) :=
  Iff.rfl

namespace IsOrthogonalFactorization

/-- Given an orthogonal factorization system `(W₁, W₂)` on `C` and any index category `J`, the
objectwise morphism properties `(W₁.functorCategory J, W₂.functorCategory J)` form an orthogonal
factorization system on `J ⥤ C`. -/
instance functorCategory (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type u') [Category.{v'} J] :
    IsOrthogonalFactorization (W₁.functorCategory J) (W₂.functorCategory J) := by
  have := isStableUnderRetracts_left W₁ W₂
  have := isStableUnderRetracts_right W₁ W₂
  exact mk' (W₁.functorCategory J) (W₂.functorCategory J)
    fun i p hi hp ↦ HasUniqueLiftingProperty.functorCategory i p fun j₁ j₂ ↦
      hasUniqueLiftingProperty_of_mem (i.app j₁) (p.app j₂)
        (hi j₁) (hp j₂)

end IsOrthogonalFactorization

/-- For an orthogonal factorization system `(W₁, W₂)` on `C`, the unique left lifting class
`(W₂.functorCategory J).ullp` on `J ⥤ C` coincides with `W₁.functorCategory J`. -/
theorem ullp_functorCategory_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type u') [Category.{v'} J] :
    (W₂.functorCategory J).ullp = W₁.functorCategory J :=
  ullp_eq_of_isOrthogonalFactorization (W₁.functorCategory J) (W₂.functorCategory J)

/-- For an orthogonal factorization system `(W₁, W₂)` on `C`, the unique right lifting class
`(W₁.functorCategory J).urlp` on `J ⥤ C` coincides with `W₂.functorCategory J`. -/
theorem urlp_functorCategory_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (J : Type u') [Category.{v'} J] :
    (W₁.functorCategory J).urlp = W₂.functorCategory J :=
  urlp_eq_of_isOrthogonalFactorization (W₁.functorCategory J) (W₂.functorCategory J)

end FunctorCategoryOFS

/-! ### Part 3: Transfer Along Equivalences of Categories -/

section EquivalenceTransfer

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Preimage along an equivalence of categories commutes with `ullp` for isomorphism-invariant
morphism properties. -/
theorem ullp_inverseImage_of_isEquivalence (F : D ⥤ C) [F.IsEquivalence]
    (T : MorphismProperty C) [T.RespectsIso] :
    (T.inverseImage F).ullp = T.ullp.inverseImage F := by
  change (T.inverseImage F.asEquivalence.functor).ullp =
    T.ullp.inverseImage F.asEquivalence.functor
  rw [T.inverseImage_equivalence_inverse_eq_map_functor F.asEquivalence,
    ullp_map_of_isEquivalence,
    ← T.ullp.inverseImage_equivalence_inverse_eq_map_functor F.asEquivalence]

/-- Preimage along an equivalence of categories commutes with `urlp` for isomorphism-invariant
morphism properties. -/
theorem urlp_inverseImage_of_isEquivalence (F : D ⥤ C) [F.IsEquivalence]
    (T : MorphismProperty C) [T.RespectsIso] :
    (T.inverseImage F).urlp = T.urlp.inverseImage F := by
  change (T.inverseImage F.asEquivalence.functor).urlp =
    T.urlp.inverseImage F.asEquivalence.functor
  rw [T.inverseImage_equivalence_inverse_eq_map_functor F.asEquivalence,
    urlp_map_of_isEquivalence,
    ← T.urlp.inverseImage_equivalence_inverse_eq_map_functor F.asEquivalence]

namespace IsOrthogonalFactorization

/-- Pulling back an orthogonal factorization system `(W₁, W₂)` on `C` along an equivalence of
categories `F : D ⥤ C` produces an orthogonal factorization system
`(W₁.inverseImage F, W₂.inverseImage F)` on `D`. -/
instance inverseImage (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (F : D ⥤ C) [F.IsEquivalence] :
    IsOrthogonalFactorization (W₁.inverseImage F) (W₂.inverseImage F) := by
  have := isStableUnderRetracts_left W₁ W₂
  have := isStableUnderRetracts_right W₁ W₂
  exact mk' (W₁.inverseImage F) (W₂.inverseImage F)
    fun i p hi hp ↦ (F.hasUniqueLiftingProperty_iff_of_isEquivalence i p).mp
      (hasUniqueLiftingProperty_of_mem (F.map i) (F.map p) hi hp)

/-- Pushing forward an orthogonal factorization system `(W₁, W₂)` on `C` along an equivalence of
categories `E : C ⥤ D` via `MorphismProperty.map` produces an orthogonal factorization system
`(W₁.map E, W₂.map E)` on `D`. -/
instance map (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (E : C ⥤ D) [E.IsEquivalence] :
    IsOrthogonalFactorization (W₁.map E) (W₂.map E) := by
  have := respectsIso_left W₁ W₂
  have := respectsIso_right W₁ W₂
  change IsOrthogonalFactorization
    (W₁.map E.asEquivalence.functor) (W₂.map E.asEquivalence.functor)
  rw [← W₁.inverseImage_equivalence_functor_eq_map_inverse E.asEquivalence,
    ← W₂.inverseImage_equivalence_functor_eq_map_inverse E.asEquivalence]
  infer_instance

end IsOrthogonalFactorization

/-- For isomorphism-invariant morphism properties `W₁, W₂` on `C` and an equivalence `F : D ⥤ C`,
`(W₁.inverseImage F, W₂.inverseImage F)` is an orthogonal factorization system on `D` if and only
if `(W₁, W₂)` is an orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_inverseImage_iff (W₁ W₂ : MorphismProperty C)
    [W₁.RespectsIso] [W₂.RespectsIso] (F : D ⥤ C) [F.IsEquivalence] :
    IsOrthogonalFactorization (W₁.inverseImage F) (W₂.inverseImage F) ↔
      IsOrthogonalFactorization W₁ W₂ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hmap : IsOrthogonalFactorization ((W₁.inverseImage F).map F) ((W₂.inverseImage F).map F) :=
    @IsOrthogonalFactorization.map _ _ _ _ (W₁.inverseImage F) (W₂.inverseImage F) h F _
  rwa [W₁.map_inverseImage_eq_of_isEquivalence F, W₂.map_inverseImage_eq_of_isEquivalence F]
    at hmap

/-- For isomorphism-invariant morphism properties `W₁, W₂` on `C` and an equivalence `E : C ⥤ D`,
`(W₁.map E, W₂.map E)` is an orthogonal factorization system on `D` if and only if `(W₁, W₂)` is
an orthogonal factorization system on `C`. -/
theorem isOrthogonalFactorization_map_iff (W₁ W₂ : MorphismProperty C)
    [W₁.RespectsIso] [W₂.RespectsIso] (E : C ⥤ D) [E.IsEquivalence] :
    IsOrthogonalFactorization (W₁.map E) (W₂.map E) ↔
      IsOrthogonalFactorization W₁ W₂ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hinv : IsOrthogonalFactorization ((W₁.map E).inverseImage E) ((W₂.map E).inverseImage E) :=
    @IsOrthogonalFactorization.inverseImage _ _ _ _ (W₁.map E) (W₂.map E) h E _
  rwa [W₁.inverseImage_map_eq_of_isEquivalence E, W₂.inverseImage_map_eq_of_isEquivalence E]
    at hinv

namespace IsOrthogonalFactorization

/-- Given orthogonal factorization systems `(W₁, W₂)` on `C` and `(W₁', W₂')` on `D`, an
equivalence `F : C ⥤ D` identifies the left classes (`W₁'.inverseImage F = W₁`) if and only if it
identifies the right classes (`W₂'.inverseImage F = W₂`). -/
theorem inverseImage_left_eq_iff_inverseImage_right_eq
    (W₁ W₂ : MorphismProperty C) (W₁' W₂' : MorphismProperty D)
    [IsOrthogonalFactorization W₁ W₂] [IsOrthogonalFactorization W₁' W₂']
    (F : C ⥤ D) [F.IsEquivalence] :
    W₁'.inverseImage F = W₁ ↔ W₂'.inverseImage F = W₂ :=
  left_eq_iff_right_eq (W₁ := W₁'.inverseImage F) (W₂ := W₂'.inverseImage F)
    (W₁' := W₁) (W₂' := W₂)

/-- Given orthogonal factorization systems `(W₁, W₂)` on `C` and `(W₁', W₂')` on `D`, an
equivalence `F : C ⥤ D` maps `W₁` to `W₁'` (`W₁.map F = W₁'`) if and only if it maps `W₂` to `W₂'`
(`W₂.map F = W₂'`). -/
theorem map_left_eq_iff_map_right_eq
    (W₁ W₂ : MorphismProperty C) (W₁' W₂' : MorphismProperty D)
    [IsOrthogonalFactorization W₁ W₂] [IsOrthogonalFactorization W₁' W₂']
    (F : C ⥤ D) [F.IsEquivalence] :
    W₁.map F = W₁' ↔ W₂.map F = W₂' :=
  left_eq_iff_right_eq (W₁ := W₁.map F) (W₂ := W₂.map F) (W₁' := W₁') (W₂' := W₂')

/-- Pointwise equivalence criterion: for orthogonal factorization systems `(W₁, W₂)` on `C` and
`(W₁', W₂')` on `D` and an equivalence `F : C ⥤ D`, `F` preserves and reflects the left class if
and only if `F` preserves and reflects the right class. -/
theorem forall_map_left_iff_forall_map_right
    (W₁ W₂ : MorphismProperty C) (W₁' W₂' : MorphismProperty D)
    [IsOrthogonalFactorization W₁ W₂] [IsOrthogonalFactorization W₁' W₂']
    (F : C ⥤ D) [F.IsEquivalence] :
    (∀ ⦃A B : C⦄ (i : A ⟶ B), W₁' (F.map i) ↔ W₁ i) ↔
      (∀ ⦃X Y : C⦄ (p : X ⟶ Y), W₂' (F.map p) ↔ W₂ p) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : W₂'.inverseImage F = W₂ :=
      (inverseImage_left_eq_iff_inverseImage_right_eq W₁ W₂ W₁' W₂' F).mp
        (MorphismProperty.ext _ _ h)
    intro X Y p
    change W₂'.inverseImage F p ↔ W₂ p
    rw [heq]
  · have heq : W₁'.inverseImage F = W₁ :=
      (inverseImage_left_eq_iff_inverseImage_right_eq W₁ W₂ W₁' W₂' F).mpr
        (MorphismProperty.ext _ _ h)
    intro A B i
    change W₁'.inverseImage F i ↔ W₁ i
    rw [heq]

/-- If an equivalence `F : C ⥤ D` preserves and reflects the right class of orthogonal
factorization systems `(W₁, W₂)` and `(W₁', W₂')`, then `F` also preserves and reflects
the left class on every morphism `i`. -/
theorem map_left_iff_of_map_right_iff
    {W₁ W₂ : MorphismProperty C} {W₁' W₂' : MorphismProperty D}
    [IsOrthogonalFactorization W₁ W₂] [IsOrthogonalFactorization W₁' W₂']
    (F : C ⥤ D) [F.IsEquivalence]
    (h : ∀ ⦃X Y : C⦄ (p : X ⟶ Y), W₂' (F.map p) ↔ W₂ p)
    {A B : C} (i : A ⟶ B) :
    W₁' (F.map i) ↔ W₁ i :=
  (forall_map_left_iff_forall_map_right W₁ W₂ W₁' W₂' F).mpr h i

/-- If an equivalence `F : C ⥤ D` preserves and reflects the left class of orthogonal
factorization systems `(W₁, W₂)` and `(W₁', W₂')`, then `F` also preserves and reflects
the right class on every morphism `p`. -/
theorem map_right_iff_of_map_left_iff
    {W₁ W₂ : MorphismProperty C} {W₁' W₂' : MorphismProperty D}
    [IsOrthogonalFactorization W₁ W₂] [IsOrthogonalFactorization W₁' W₂']
    (F : C ⥤ D) [F.IsEquivalence]
    (h : ∀ ⦃A B : C⦄ (i : A ⟶ B), W₁' (F.map i) ↔ W₁ i)
    {X Y : C} (p : X ⟶ Y) :
    W₂' (F.map p) ↔ W₂ p :=
  (forall_map_left_iff_forall_map_right W₁ W₂ W₁' W₂' F).mp h p

end IsOrthogonalFactorization

end EquivalenceTransfer

end MorphismProperty

/-! ### Part 4: Slice (`Over S`) and Coslice (`Under S`) Categories -/

section OverUnderLifting

variable {C : Type u} [Category.{v} C] {S : C}

/-- If `i.left` has the unique left lifting property against `p.left` in `C`, then `i` has the
unique left lifting property against `p` in the slice category `Over S`. -/
theorem HasUniqueLiftingProperty.over {A B X Y : Over S}
    (i : A ⟶ B) (p : X ⟶ Y) [HasUniqueLiftingProperty i.left p.left] :
    HasUniqueLiftingProperty i p where
  toHasLiftingProperty := HasLiftingProperty.over i p
  subsingleton_liftStruct sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| Over.OverMorphism.ext <|
    HasUniqueLiftingProperty.lift_eq_of_fac ⟨congrArg CommaMorphism.left sq.w⟩
      l₁.l.left l₂.l.left
      (congrArg CommaMorphism.left l₁.fac_left) (congrArg CommaMorphism.left l₁.fac_right)
      (congrArg CommaMorphism.left l₂.fac_left) (congrArg CommaMorphism.left l₂.fac_right)⟩

/-- If `i.right` has the unique left lifting property against `p.right` in `C`, then `i` has the
unique left lifting property against `p` in the coslice category `Under S`. -/
theorem HasUniqueLiftingProperty.under {A B X Y : Under S}
    (i : A ⟶ B) (p : X ⟶ Y) [HasUniqueLiftingProperty i.right p.right] :
    HasUniqueLiftingProperty i p where
  toHasLiftingProperty := HasLiftingProperty.under i p
  subsingleton_liftStruct sq := ⟨fun l₁ l₂ ↦ CommSq.LiftStruct.ext <| Under.UnderMorphism.ext <|
    HasUniqueLiftingProperty.lift_eq_of_fac ⟨congrArg CommaMorphism.right sq.w⟩
      l₁.l.right l₂.l.right
      (congrArg CommaMorphism.right l₁.fac_left) (congrArg CommaMorphism.right l₁.fac_right)
      (congrArg CommaMorphism.right l₂.fac_left) (congrArg CommaMorphism.right l₂.fac_right)⟩

end OverUnderLifting

namespace MorphismProperty

section OverUnderOFS

variable {C : Type u} [Category.{v} C]

namespace IsStableUnderRetracts

/-- Stability under arrow retracts transfers from `W` on `C` to `W.over` on `Over S`. -/
instance over (W : MorphismProperty C) [W.IsStableUnderRetracts] (S : C) :
    (W.over (X := S)).IsStableUnderRetracts := by
  rw [over_eq_inverseImage]
  infer_instance

/-- Stability under arrow retracts transfers from `W` on `C` to `W.under` on `Under S`. -/
instance under (W : MorphismProperty C) [W.IsStableUnderRetracts] (S : C) :
    (W.under (X := S)).IsStableUnderRetracts := by
  rw [under_eq_inverseImage]
  infer_instance

end IsStableUnderRetracts

namespace IsOrthogonalFactorization

/-- Every orthogonal factorization system `(W₁, W₂)` on `C` induces an orthogonal factorization
system `(W₁.over, W₂.over)` on the slice category `Over S` over any object `S : C`. -/
instance over (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (S : C) :
    IsOrthogonalFactorization (W₁.over (X := S)) (W₂.over (X := S)) := by
  have := isStableUnderRetracts_left W₁ W₂
  have := isStableUnderRetracts_right W₁ W₂
  exact mk' (W₁.over (X := S)) (W₂.over (X := S))
    fun i p hi hp ↦ by
      have := hasUniqueLiftingProperty_of_mem i.left p.left hi hp
      exact HasUniqueLiftingProperty.over i p

/-- Every orthogonal factorization system `(W₁, W₂)` on `C` induces an orthogonal factorization
system `(W₁.under, W₂.under)` on the coslice category `Under S` under any object `S : C`. -/
instance under (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (S : C) :
    IsOrthogonalFactorization (W₁.under (X := S)) (W₂.under (X := S)) := by
  have := isStableUnderRetracts_left W₁ W₂
  have := isStableUnderRetracts_right W₁ W₂
  exact mk' (W₁.under (X := S)) (W₂.under (X := S))
    fun i p hi hp ↦ by
      have := hasUniqueLiftingProperty_of_mem i.right p.right hi hp
      exact HasUniqueLiftingProperty.under i p

end IsOrthogonalFactorization

/-- In `Over S`, the unique left lifting class `(W₂.over).ullp` coincides with `W₁.over` whenever
`(W₁, W₂)` is an orthogonal factorization system on `C`. -/
theorem ullp_over_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (S : C) :
    (W₂.over (X := S)).ullp = W₁.over (X := S) :=
  ullp_eq_of_isOrthogonalFactorization (W₁.over (X := S)) (W₂.over (X := S))

/-- In `Over S`, the unique right lifting class `(W₁.over).urlp` coincides with `W₂.over` whenever
`(W₁, W₂)` is an orthogonal factorization system on `C`. -/
theorem urlp_over_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (S : C) :
    (W₁.over (X := S)).urlp = W₂.over (X := S) :=
  urlp_eq_of_isOrthogonalFactorization (W₁.over (X := S)) (W₂.over (X := S))

/-- In `Under S`, the unique left lifting class `(W₂.under).ullp` coincides with `W₁.under`
whenever `(W₁, W₂)` is an orthogonal factorization system on `C`. -/
theorem ullp_under_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (S : C) :
    (W₂.under (X := S)).ullp = W₁.under (X := S) :=
  ullp_eq_of_isOrthogonalFactorization (W₁.under (X := S)) (W₂.under (X := S))

/-- In `Under S`, the unique right lifting class `(W₁.under).urlp` coincides with `W₂.under`
whenever `(W₁, W₂)` is an orthogonal factorization system on `C`. -/
theorem urlp_under_of_isOrthogonalFactorization (W₁ W₂ : MorphismProperty C)
    [IsOrthogonalFactorization W₁ W₂] (S : C) :
    (W₁.under (X := S)).urlp = W₂.under (X := S) :=
  urlp_eq_of_isOrthogonalFactorization (W₁.under (X := S)) (W₂.under (X := S))

end OverUnderOFS

/-! ### Non-Vacuity Witnesses -/

section Witnesses

private instance : Nontrivial (ULift.{u} Bool) :=
  ⟨⟨ULift.up false, ULift.up true, fun h ↦ by cases ULift.up.inj h⟩⟩

/-- Non-trivial satisfiability witness for automatic functorial factorization on `Type u`:
`(epimorphisms (Type u), monomorphisms (Type u))` admits a functorial factorization with both
classes strictly distinct from `isomorphisms (Type u)`. -/
theorem exists_nontrivial_hasFunctorialFactorization :
    ∃ W₁ W₂ : MorphismProperty (Type u),
      IsOrthogonalFactorization W₁ W₂ ∧ HasFunctorialFactorization W₁ W₂ ∧
        W₁ ≠ isomorphisms (Type u) ∧ W₂ ≠ isomorphisms (Type u) :=
  ⟨epimorphisms (Type u), monomorphisms (Type u), inferInstance, inferInstance,
    epimorphisms_type_ne_isomorphisms, monomorphisms_type_ne_isomorphisms⟩

/-- Non-trivial satisfiability witness for `IsOrthogonalFactorization.functorCategory` over a
`[Nontrivial]` index type `ULift Bool`. -/
theorem exists_nontrivial_isOrthogonalFactorization_functorCategory :
    ∃ (J : Type u) (_ : Nontrivial J)
      (W₁ W₂ : MorphismProperty (Discrete J ⥤ Type u)),
      IsOrthogonalFactorization W₁ W₂ ∧
        W₁ ≠ isomorphisms (Discrete J ⥤ Type u) ∧
        W₂ ≠ isomorphisms (Discrete J ⥤ Type u) := by
  refine ⟨ULift.{u} Bool, inferInstance,
    (epimorphisms (Type u)).functorCategory (Discrete (ULift.{u} Bool)),
    (monomorphisms (Type u)).functorCategory (Discrete (ULift.{u} Bool)),
    inferInstance, ?_, ?_⟩
  · intro h
    apply epimorphisms_type_ne_isomorphisms.{u}
    ext X Y f
    have hmem :
        (epimorphisms (Type u)).functorCategory (Discrete (ULift.{u} Bool))
          ((Functor.const _).map f) ↔
        isomorphisms (Discrete (ULift.{u} Bool) ⥤ Type u) ((Functor.const _).map f) := by
      rw [h]
    rw [← functorCategory_isomorphisms] at hmem
    exact ⟨fun hf ↦ (hmem.mp fun _ ↦ hf) ⟨ULift.up false⟩,
      fun hf ↦ hmem.mpr (fun _ ↦ hf) ⟨ULift.up false⟩⟩
  · intro h
    apply monomorphisms_type_ne_isomorphisms.{u}
    ext X Y f
    have hmem :
        (monomorphisms (Type u)).functorCategory (Discrete (ULift.{u} Bool))
          ((Functor.const _).map f) ↔
        isomorphisms (Discrete (ULift.{u} Bool) ⥤ Type u) ((Functor.const _).map f) := by
      rw [h]
    rw [← functorCategory_isomorphisms] at hmem
    exact ⟨fun hf ↦ (hmem.mp fun _ ↦ hf) ⟨ULift.up false⟩,
      fun hf ↦ hmem.mpr (fun _ ↦ hf) ⟨ULift.up false⟩⟩

/-- Non-trivial satisfiability witness for `IsOrthogonalFactorization.over` over the `[Nontrivial]`
base `ULift Bool` in `Type u`. -/
theorem exists_nontrivial_isOrthogonalFactorization_over :
    ∃ (S : Type u) (_ : Nontrivial S) (W₁ W₂ : MorphismProperty (CategoryTheory.Over S)),
      IsOrthogonalFactorization W₁ W₂ ∧
        W₁ ≠ isomorphisms (CategoryTheory.Over S) := by
  refine ⟨ULift.{u} Bool, inferInstance,
    (epimorphisms (Type u)).over, (monomorphisms (Type u)).over, inferInstance, fun h ↦ ?_⟩
  let f : ULift.{u} (Fin 3) ⟶ ULift.{u} Bool := TypeCat.ofHom fun x ↦ ULift.up (x.down.val == 0)
  have hf_epi : Epi f :=
    (epi_iff_surjective _).mpr fun ⟨b⟩ ↦ by
      cases b
      · exact ⟨ULift.up 1, rfl⟩
      · exact ⟨ULift.up 0, rfl⟩
  let u : CategoryTheory.Over.mk f ⟶ CategoryTheory.Over.mk (𝟙 (ULift.{u} Bool)) :=
    CategoryTheory.Over.homMk f (comp_id f)
  have hu_epi : (epimorphisms (Type u)).over u := hf_epi
  rw [h] at hu_epi
  have hiso_f : IsIso f := (CategoryTheory.Over.forget _).map_isIso u
  have hneq : (ULift.up 1 : ULift.{u} (Fin 3)) = ULift.up 2 :=
    ((isIso_iff_bijective f).mp hiso_f).1 rfl
  exact absurd (congrArg Fin.val (ULift.up.inj hneq)) (by decide)

/-- Non-trivial satisfiability witness for `IsOrthogonalFactorization.under` under the
`[Nontrivial]` base `ULift Bool` in `Type u`. -/
theorem exists_nontrivial_isOrthogonalFactorization_under :
    ∃ (S : Type u) (_ : Nontrivial S) (W₁ W₂ : MorphismProperty (CategoryTheory.Under S)),
      IsOrthogonalFactorization W₁ W₂ ∧
        W₂ ≠ isomorphisms (CategoryTheory.Under S) := by
  refine ⟨ULift.{u} Bool, inferInstance,
    (epimorphisms (Type u)).under, (monomorphisms (Type u)).under, inferInstance, fun h ↦ ?_⟩
  let m : ULift.{u} Bool ⟶ ULift.{u} (Fin 3) :=
    TypeCat.ofHom fun x ↦ ULift.up (if x.down then 0 else 1)
  have hm_mono : Mono m :=
    (mono_iff_injective _).mpr fun ⟨x₁⟩ ⟨x₂⟩ hx ↦ by
      have hval : (if x₁ then (0 : Fin 3) else 1) = if x₂ then 0 else 1 := ULift.up.inj hx
      cases x₁ <;> cases x₂
      · rfl
      · exact absurd (congrArg Fin.val hval) (by decide)
      · exact absurd (congrArg Fin.val hval) (by decide)
      · rfl
  let v : CategoryTheory.Under.mk (𝟙 (ULift.{u} Bool)) ⟶ CategoryTheory.Under.mk m :=
    CategoryTheory.Under.homMk m (id_comp m)
  have hv_mono : (monomorphisms (Type u)).under v := hm_mono
  rw [h] at hv_mono
  have hiso_m : IsIso m := (CategoryTheory.Under.forget _).map_isIso v
  obtain ⟨⟨x⟩, hx⟩ := ((isIso_iff_bijective m).mp hiso_m).2 (ULift.up 2)
  have hval : (if x then (0 : Fin 3) else 1) = 2 := ULift.up.inj hx
  cases x <;> exact absurd (congrArg Fin.val hval) (by decide)

end Witnesses

end MorphismProperty

end CategoryTheory
