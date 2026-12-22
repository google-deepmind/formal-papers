module

public import PaperLib.RepresentationTheory.SiltingMutation.Defs
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Localization

import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Lift
import TauCeti.Algebra.Homology.DerivedCategory.SingleTriangle.Splitting
import TauCeti.CategoryTheory.Functor.MapBijective
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Beilinson's Lemma on Shifted Morphism Bijectivity and Triangulated Equivalences

This module formalizes Beilinson's full-faithfulness and triangulated equivalence criterion for
triangulated functors between triangulated categories. Given a functor `F : C ⥤ D` commuting with
`ℤ`-shifts, we study pairs `(X, Y)` of objects in `C` for which the canonical shifted morphism maps
`F.shiftedHomMap X Y n : (X ⟶ Y⟦n⟧) → (F.obj X ⟶ (F.obj Y)⟦n⟧)` are bijective for every `n : ℤ`.

When `F` is a triangulated functor between triangulated categories, both the left locus
`F.leftShiftedHomBijectiveLocus Y` and the right locus `F.rightShiftedHomBijectiveLocus X` contain
zero objects and are closed under isomorphisms, `ℤ`-shifts, retracts, binary products, and
distinguished triangles (via the five lemma on homological `Hom` exact sequences). Consequently,
shifted bijectivity propagates from any nonempty generating classes `(G, H)` to
`(G.triangEnvelope, H.triangEnvelope)`.

Specializing `H = G`, `F` is fully faithful on `G.triangEnvelope.FullSubcategory` and globally fully
faithful when `G` is a classical triangulated generator of `C`. When `C` is idempotent complete,
`F.essImage` is a retract-stable triangulated subcategory equal to `(G.map F).triangEnvelope`,
yielding a triangulated equivalence `C ≌ (G.map F).triangEnvelope.FullSubcategory` and, when
`G.map F` generates `D`, a global (and `R`-linear) triangulated equivalence `C ≌ D` via
`F.asEquivalence`. We also prove the degree-`0` criterion for pretilting objects and give
nontrivial positive and negative sharpness witnesses on `K^b(Mod-ℤ)` and `D^b(Mod-ℤ)`.

## Main declarations

* `CategoryTheory.ObjectProperty.IsClassicalTriangulatedGenerator.nonempty`: every classical
  triangulated generator of a pretriangulated category is nonempty.
* `CategoryTheory.Functor.shiftedHomMap`, `CategoryTheory.Functor.shiftedHomAddMonoidHom`:
  canonical shifted morphism map and its bundled additive-group homomorphism.
* `CategoryTheory.Functor.IsShiftedHomBijective`,
  `CategoryTheory.Functor.IsShiftedHomBijective.map_bijective`: shifted morphism bijectivity across
  all `n : ℤ` and degree-`0` bijectivity on `X ⟶ Y`.
* `CategoryTheory.Functor.leftShiftedHomBijectiveLocus`,
  `CategoryTheory.Functor.rightShiftedHomBijectiveLocus`,
  `CategoryTheory.Functor.isShiftedHomBijective_of_triangEnvelope`: left/right Beilinson loci, their
  triangulated and retract closure instances, and two-variable propagation to `triangEnvelope`.
* `CategoryTheory.Functor.beilinsonFullyFaithfulOnTriangEnvelope`,
  `CategoryTheory.Functor.beilinsonFullyFaithful`,
  `CategoryTheory.Functor.essImage_eq_triangEnvelope_map`,
  `CategoryTheory.Functor.beilinsonEquivalenceTriangEnvelope`,
  `CategoryTheory.Functor.beilinsonEquivalence`,
  `CategoryTheory.Functor.beilinsonEquivalenceOfGenerator`: Beilinson full faithfulness, essential
  image equality, and triangulated (and `R`-linear) equivalences.
* `CategoryTheory.Functor.isShiftedHomBijective_iff_map_bijective_of_isPretilting`: degree-`0`
  reduction for pretilting objects.
* `CategoryTheory.Functor.isShiftedHomBijective_id_single_int_bounded`,
  `CategoryTheory.Functor.map_bijective_Qh_bounded_single_zmod_two`,
  `CategoryTheory.Functor.not_isShiftedHomBijective_Qh_bounded_single_zmod_two`,
  `CategoryTheory.Functor.exists_nontrivial_isShiftedHomBijective`,
  `CategoryTheory.Functor.exists_nontrivial_not_isShiftedHomBijective`: positive nontriviality and
  negative sharpness witnesses on `K^b(Mod-ℤ)` and `D^b(Mod-ℤ)`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated ZeroObject

/-- Every classical triangulated generator of a pretriangulated category is nonempty. -/
theorem IsClassicalTriangulatedGenerator.nonempty
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {G : ObjectProperty C} (hGen : G.IsClassicalTriangulatedGenerator) : G.Nonempty := by
  by_contra hEmpty
  have hBot : G = ⊥ := eq_bot_iff.mpr fun X hX ↦ hEmpty ⟨X, hX⟩
  have hEnvBot : (⊥ : ObjectProperty C).triangEnvelope = ⊥ := by
    rw [triangEnvelope, iSup_eq_bot]; intro n; simp [triangEnvelopeIter]
  have h0 : G.triangEnvelope (0 : C) := by rw [hGen]; trivial
  rwa [hBot, hEnvBot] at h0

end CategoryTheory.ObjectProperty

namespace CategoryTheory.Functor

open Category Limits Pretriangulated Preadditive ZeroObject Triangulated

/-! ### Shifted morphism maps, shifted bijectivity, and Beilinson loci -/

section ShiftedHomDefs

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

/-- Canonical map on `n`-shifted morphisms `(X ⟶ Y⟦n⟧) → (F.obj X ⟶ (F.obj Y)⟦n⟧)` sending
`f ↦ F.map f ≫ (F.commShiftIso n).hom.app Y`. -/
def shiftedHomMap (F : C ⥤ D) [F.CommShift ℤ] (X Y : C) (n : ℤ) :
    (X ⟶ Y⟦n⟧) → (F.obj X ⟶ (F.obj Y)⟦n⟧) :=
  fun f ↦ F.map f ≫ (F.commShiftIso n).hom.app Y

lemma shiftedHomMap_def (F : C ⥤ D) [F.CommShift ℤ] (X Y : C) (n : ℤ) :
    F.shiftedHomMap X Y n = fun f ↦ F.map f ≫ (F.commShiftIso n).hom.app Y := by rfl

@[simp, grind =]
lemma shiftedHomMap_apply (F : C ⥤ D) [F.CommShift ℤ] {X Y : C} (n : ℤ) (f : X ⟶ Y⟦n⟧) :
    F.shiftedHomMap X Y n f = F.map f ≫ (F.commShiftIso n).hom.app Y := by rfl

/-- On the identity functor `𝟭 C`, `shiftedHomMap` is the identity on `X ⟶ Y⟦n⟧`. -/
@[grind =]
lemma shiftedHomMap_id {X Y : C} (n : ℤ) (f : X ⟶ Y⟦n⟧) :
    (𝟭 C).shiftedHomMap X Y n f = f := by
  simp [shiftedHomMap]

/-- Composition compatibility of `shiftedHomMap` for functors commuting with `ℤ`-shifts. -/
theorem shiftedHomMap_comp {E : Type*} [Category* E] [HasShift E ℤ]
    (F : C ⥤ D) [CommShift F ℤ] (G : D ⥤ E) [CommShift G ℤ] {X Y : C} (n : ℤ) (f : X ⟶ Y⟦n⟧) :
    (F ⋙ G).shiftedHomMap X Y n f =
      G.shiftedHomMap (F.obj X) (F.obj Y) n (F.shiftedHomMap X Y n f) := by
  simp [shiftedHomMap, commShiftIso_comp_hom_app]

/-- Bundled additive-group homomorphism `(X ⟶ Y⟦n⟧) →+ (F.obj X ⟶ (F.obj Y)⟦n⟧)` induced by an
additive functor commuting with `ℤ`-shifts. -/
def shiftedHomAddMonoidHom [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.CommShift ℤ]
    [F.Additive] (X Y : C) (n : ℤ) :
    (X ⟶ Y⟦n⟧) →+ (F.obj X ⟶ (F.obj Y)⟦n⟧) where
  toFun := F.shiftedHomMap X Y n
  map_zero' := by simp [shiftedHomMap]
  map_add' f g := by simp [shiftedHomMap, Preadditive.add_comp]

lemma shiftedHomAddMonoidHom_def [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.CommShift ℤ]
    [F.Additive] (X Y : C) (n : ℤ) :
    F.shiftedHomAddMonoidHom X Y n =
      { toFun := F.shiftedHomMap X Y n
        map_zero' := by simp
        map_add' := fun f g ↦ by simp [Preadditive.add_comp] } := by rfl

@[simp, grind =]
lemma shiftedHomAddMonoidHom_apply [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.CommShift ℤ]
    [F.Additive] {X Y : C} (n : ℤ) (f : X ⟶ Y⟦n⟧) :
    F.shiftedHomAddMonoidHom X Y n f = F.shiftedHomMap X Y n f := by rfl

/-- The underlying function of `F.shiftedHomAddMonoidHom X Y n` is `F.shiftedHomMap X Y n`. -/
lemma coe_shiftedHomAddMonoidHom [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.CommShift ℤ]
    [F.Additive] (X Y : C) (n : ℤ) :
    ⇑(F.shiftedHomAddMonoidHom X Y n) = F.shiftedHomMap X Y n := by rfl

/-- A pair `(X, Y)` of objects in `C` is shifted `F`-bijective if `F.shiftedHomMap X Y n` is
bijective in every integer shift degree `n : ℤ`. -/
def IsShiftedHomBijective (F : C ⥤ D) [F.CommShift ℤ] (X Y : C) : Prop :=
  ∀ n : ℤ, Function.Bijective (F.shiftedHomMap X Y n)

lemma isShiftedHomBijective_def (F : C ⥤ D) [F.CommShift ℤ] (X Y : C) :
    F.IsShiftedHomBijective X Y = ∀ n : ℤ, Function.Bijective (F.shiftedHomMap X Y n) := by rfl

@[simp, grind =]
lemma isShiftedHomBijective_iff (F : C ⥤ D) [F.CommShift ℤ] (X Y : C) :
    F.IsShiftedHomBijective X Y ↔ ∀ n : ℤ, Function.Bijective (F.shiftedHomMap X Y n) := by rfl

/-- Characterization of `IsShiftedHomBijective` in terms of `F.map` on morphisms `X ⟶ Y⟦n⟧`. -/
theorem isShiftedHomBijective_iff_forall_map_bijective (F : C ⥤ D) [F.CommShift ℤ] (X Y : C) :
    F.IsShiftedHomBijective X Y ↔
      ∀ n : ℤ, Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → (F.obj X ⟶ F.obj (Y⟦n⟧))) := by
  refine forall_congr' fun n ↦ ?_
  let e : (F.obj X ⟶ F.obj (Y⟦n⟧)) ≃ (F.obj X ⟶ (F.obj Y)⟦n⟧) :=
    { toFun := fun g ↦ g ≫ (F.commShiftIso n).hom.app Y
      invFun := fun h ↦ h ≫ (F.commShiftIso n).inv.app Y
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  change Function.Bijective (e ∘ (F.map : (X ⟶ Y⟦n⟧) → (F.obj X ⟶ F.obj (Y⟦n⟧)))) ↔
    Function.Bijective (F.map : (X ⟶ Y⟦n⟧) → (F.obj X ⟶ F.obj (Y⟦n⟧)))
  exact Function.Bijective.of_comp_iff' e.bijective _

/-- Degree-`0` extraction: if `(X, Y)` is shifted `F`-bijective, then `F.map` is bijective on
unshifted morphisms `(X ⟶ Y) → (F.obj X ⟶ F.obj Y)`. -/
theorem IsShiftedHomBijective.map_bijective {F : C ⥤ D} [F.CommShift ℤ] {X Y : C}
    (h : F.IsShiftedHomBijective X Y) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  let eC : (X ⟶ Y) ≃ (X ⟶ Y⟦(0 : ℤ)⟧) :=
    { toFun := fun f ↦ f ≫ (shiftFunctorZero C ℤ).inv.app Y
      invFun := fun g ↦ g ≫ (shiftFunctorZero C ℤ).hom.app Y
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  let eD : (F.obj X ⟶ (F.obj Y)⟦(0 : ℤ)⟧) ≃ (F.obj X ⟶ F.obj Y) :=
    { toFun := fun g ↦ g ≫ (shiftFunctorZero D ℤ).hom.app (F.obj Y)
      invFun := fun f ↦ f ≫ (shiftFunctorZero D ℤ).inv.app (F.obj Y)
      left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  have hcomm : eD ∘ F.shiftedHomMap X Y 0 ∘ eC = (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
    funext f; dsimp [eC, eD, shiftedHomMap]; simp [F.commShiftIso_zero ℤ, ← F.map_comp_assoc]
  rw [← hcomm]
  exact eD.bijective.comp ((h 0).comp eC.bijective)

/-- The identity functor `𝟭 C` satisfies `IsShiftedHomBijective` for every pair `(X, Y)`. -/
theorem isShiftedHomBijective_id (X Y : C) : (𝟭 C).IsShiftedHomBijective X Y :=
  fun _ ↦ ⟨fun _ _ h ↦ by simpa using h, fun f ↦ ⟨f, by simp⟩⟩

/-- The left shifted-bijectivity locus `L_F(Y) = {X : C | F.IsShiftedHomBijective X Y}` for a fixed
target `Y : C`. -/
def leftShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ] (Y : C) : ObjectProperty C :=
  fun X ↦ F.IsShiftedHomBijective X Y

lemma leftShiftedHomBijectiveLocus_def (F : C ⥤ D) [F.CommShift ℤ] (Y : C) :
    F.leftShiftedHomBijectiveLocus Y = fun X ↦ F.IsShiftedHomBijective X Y := by rfl

@[simp, grind =]
lemma prop_leftShiftedHomBijectiveLocus_iff (F : C ⥤ D) [F.CommShift ℤ] (Y X : C) :
    F.leftShiftedHomBijectiveLocus Y X ↔ F.IsShiftedHomBijective X Y := by rfl

/-- The right shifted-bijectivity locus `R_F(X) = {Y : C | F.IsShiftedHomBijective X Y}` for a
fixed source `X : C`. -/
def rightShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ] (X : C) : ObjectProperty C :=
  fun Y ↦ F.IsShiftedHomBijective X Y

lemma rightShiftedHomBijectiveLocus_def (F : C ⥤ D) [F.CommShift ℤ] (X : C) :
    F.rightShiftedHomBijectiveLocus X = fun Y ↦ F.IsShiftedHomBijective X Y := by rfl

@[simp, grind =]
lemma prop_rightShiftedHomBijectiveLocus_iff (F : C ⥤ D) [F.CommShift ℤ] (X Y : C) :
    F.rightShiftedHomBijectiveLocus X Y ↔ F.IsShiftedHomBijective X Y := by rfl

/-- Criterion reducing `IsShiftedHomBijective G G` to unshifted endomorphism bijectivity whenever
both `G` and `F.obj G` are pretilting objects. -/
theorem isShiftedHomBijective_iff_map_bijective_of_isPretilting
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.CommShift ℤ]
    [F.PreservesZeroMorphisms] {G : C} (hG : IsPretilting G) (hFG : IsPretilting (F.obj G)) :
    F.IsShiftedHomBijective G G ↔
      Function.Bijective (F.map : (G ⟶ G) → (F.obj G ⟶ F.obj G)) := by
  refine ⟨IsShiftedHomBijective.map_bijective, fun h0 n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    let eC : (G ⟶ G⟦(0 : ℤ)⟧) ≃ (G ⟶ G) :=
      { toFun := fun g ↦ g ≫ (shiftFunctorZero C ℤ).hom.app G
        invFun := fun f ↦ f ≫ (shiftFunctorZero C ℤ).inv.app G
        left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
    let eD : (F.obj G ⟶ F.obj G) ≃ (F.obj G ⟶ (F.obj G)⟦(0 : ℤ)⟧) :=
      { toFun := fun f ↦ f ≫ (shiftFunctorZero D ℤ).inv.app (F.obj G)
        invFun := fun g ↦ g ≫ (shiftFunctorZero D ℤ).hom.app (F.obj G)
        left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
    have hcomm : eD ∘ (F.map : (G ⟶ G) → (F.obj G ⟶ F.obj G)) ∘ eC = F.shiftedHomMap G G 0 := by
      funext f; dsimp [eC, eD, shiftedHomMap]
      rw [F.commShiftIso_zero ℤ, CommShift.isoZero_hom_app, F.map_comp, Category.assoc]
    rw [← hcomm]
    exact eD.bijective.comp (h0.comp eC.bijective)
  · refine ⟨fun f₁ f₂ _ ↦ (hG n hn f₁).trans (hG n hn f₂).symm, fun g ↦ ⟨0, ?_⟩⟩
    rw [shiftedHomMap_apply, F.map_zero, zero_comp, hFG n hn g]

end ShiftedHomDefs

/-! ### Closure properties of Beilinson loci and thick-closure propagation -/

section LocusClosure

private lemma map_bijective_of_retract_right {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {X Y' Y : C} (r : Retract Y' Y)
    (hY : Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) :
    Function.Bijective (F.map : (X ⟶ Y') → (F.obj X ⟶ F.obj Y')) := by
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun ψ ↦ ?_⟩
  · have hcomp : g₁ ≫ r.i = g₂ ≫ r.i := hY.1 (by rw [F.map_comp, F.map_comp, hg])
    simpa [r.retract] using hcomp =≫ r.r
  · obtain ⟨k, hk⟩ := hY.2 (ψ ≫ F.map r.i)
    exact ⟨k ≫ r.r, by rw [F.map_comp, hk, Category.assoc, ← F.map_comp, r.retract, F.map_id,
      Category.comp_id]⟩

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]

private lemma map_shift_bijective_of_map_bijective {F : C ⥤ D} [F.CommShift ℤ] {A B : C}
    (hAB : Function.Bijective (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B))) (m : ℤ) :
    Function.Bijective (F.map : (A⟦m⟧ ⟶ B⟦m⟧) → (F.obj (A⟦m⟧) ⟶ F.obj (B⟦m⟧))) := by
  have hSC : (shiftFunctor C m).FullyFaithful := FullyFaithful.ofFullyFaithful (shiftFunctor C m)
  have hSD : (shiftFunctor D m).FullyFaithful := FullyFaithful.ofFullyFaithful (shiftFunctor D m)
  let eD : (F.obj A ⟶ F.obj B) ≃ (F.obj (A⟦m⟧) ⟶ F.obj (B⟦m⟧)) :=
    hSD.homEquiv.trans
      { toFun := fun g ↦ (F.commShiftIso m).hom.app A ≫ g ≫ (F.commShiftIso m).inv.app B
        invFun := fun g ↦ (F.commShiftIso m).inv.app A ≫ g ≫ (F.commShiftIso m).hom.app B
        left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp }
  have hcomm :
      (F.map : (A⟦m⟧ ⟶ B⟦m⟧) → (F.obj (A⟦m⟧) ⟶ F.obj (B⟦m⟧))) ∘ hSC.homEquiv =
        eD ∘ (F.map : (A ⟶ B) → (F.obj A ⟶ F.obj B)) := by
    funext f
    change F.map (f⟦m⟧') =
      (F.commShiftIso m).hom.app A ≫ (F.map f)⟦m⟧' ≫ (F.commShiftIso m).inv.app B
    rw [← F.commShiftIso_hom_naturality_assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have hbij : Function.Bijective
      ((F.map : (A⟦m⟧ ⟶ B⟦m⟧) → (F.obj (A⟦m⟧) ⟶ F.obj (B⟦m⟧))) ∘ hSC.homEquiv) := by
    rw [hcomm]
    exact eD.bijective.comp hAB
  exact (Function.Bijective.of_comp_iff _ hSC.homEquiv.bijective).mp hbij

/-- Retract stability in the first variable for `IsShiftedHomBijective`. -/
theorem IsShiftedHomBijective.of_retract_left {F : C ⥤ D} [F.CommShift ℤ] {X' X Y : C}
    (r : Retract X' X) (h : F.IsShiftedHomBijective X Y) :
    F.IsShiftedHomBijective X' Y := by
  rw [F.isShiftedHomBijective_iff_forall_map_bijective] at h ⊢
  exact fun n ↦ F.map_bijective_of_retract r (h n)

/-- Retract stability in the second variable for `IsShiftedHomBijective`. -/
theorem IsShiftedHomBijective.of_retract_right {F : C ⥤ D} [F.CommShift ℤ] {X Y' Y : C}
    (r : Retract Y' Y) (h : F.IsShiftedHomBijective X Y) :
    F.IsShiftedHomBijective X Y' := by
  rw [F.isShiftedHomBijective_iff_forall_map_bijective] at h ⊢
  exact fun n ↦ map_bijective_of_retract_right (r.map (shiftFunctor C n)) (h n)

/-- Isomorphism invariance in the first variable for `IsShiftedHomBijective`. -/
theorem IsShiftedHomBijective.of_iso_left {F : C ⥤ D} [F.CommShift ℤ] {X X' Y : C}
    (e : X ≅ X') (h : F.IsShiftedHomBijective X Y) :
    F.IsShiftedHomBijective X' Y :=
  h.of_retract_left e.symm.retract

/-- Isomorphism invariance in the second variable for `IsShiftedHomBijective`. -/
theorem IsShiftedHomBijective.of_iso_right {F : C ⥤ D} [F.CommShift ℤ] {X Y Y' : C}
    (e : Y ≅ Y') (h : F.IsShiftedHomBijective X Y) :
    F.IsShiftedHomBijective X Y' :=
  h.of_retract_right e.symm.retract

/-- Shift stability in the second variable for `IsShiftedHomBijective`. -/
theorem IsShiftedHomBijective.shift_right {F : C ⥤ D} [F.CommShift ℤ] {X Y : C}
    (h : F.IsShiftedHomBijective X Y) (m : ℤ) :
    F.IsShiftedHomBijective X (Y⟦m⟧) := by
  rw [F.isShiftedHomBijective_iff_forall_map_bijective] at h ⊢
  exact fun n ↦ map_bijective_of_retract_right
    ((shiftFunctorAdd C m n).symm.app Y).retract (h (m + n))

/-- Shift stability in the first variable for `IsShiftedHomBijective`. -/
theorem IsShiftedHomBijective.shift_left {F : C ⥤ D} [F.CommShift ℤ] {X Y : C}
    (h : F.IsShiftedHomBijective X Y) (m : ℤ) :
    F.IsShiftedHomBijective (X⟦m⟧) Y := by
  rw [F.isShiftedHomBijective_iff_forall_map_bijective] at h ⊢
  intro n
  exact map_bijective_of_retract_right
    ((shiftFunctorAdd' C (n - m) m n (by omega)).app Y).retract
    (map_shift_bijective_of_map_bijective (h (n - m)) m)

/-- `leftShiftedHomBijectiveLocus` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsLeftShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ]
    (Y : C) : (F.leftShiftedHomBijectiveLocus Y).IsClosedUnderIsomorphisms :=
  ⟨fun e hX ↦ hX.of_iso_left e⟩

/-- `rightShiftedHomBijectiveLocus` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsRightShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ]
    (X : C) : (F.rightShiftedHomBijectiveLocus X).IsClosedUnderIsomorphisms :=
  ⟨fun e hY ↦ hY.of_iso_right e⟩

/-- `leftShiftedHomBijectiveLocus` is stable under retracts. -/
instance instIsStableUnderRetractsLeftShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ]
    (Y : C) : (F.leftShiftedHomBijectiveLocus Y).IsStableUnderRetracts :=
  ⟨fun r hX ↦ hX.of_retract_left r⟩

/-- `rightShiftedHomBijectiveLocus` is stable under retracts. -/
instance instIsStableUnderRetractsRightShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ]
    (X : C) : (F.rightShiftedHomBijectiveLocus X).IsStableUnderRetracts :=
  ⟨fun r hY ↦ hY.of_retract_right r⟩

/-- `leftShiftedHomBijectiveLocus` is stable under `ℤ`-shifts. -/
instance instIsStableUnderShiftLeftShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ]
    (Y : C) : (F.leftShiftedHomBijectiveLocus Y).IsStableUnderShift ℤ :=
  ⟨fun m ↦ ⟨fun _ hX ↦ hX.shift_left m⟩⟩

/-- `rightShiftedHomBijectiveLocus` is stable under `ℤ`-shifts. -/
instance instIsStableUnderShiftRightShiftedHomBijectiveLocus (F : C ⥤ D) [F.CommShift ℤ]
    (X : C) : (F.rightShiftedHomBijectiveLocus X).IsStableUnderShift ℤ :=
  ⟨fun m ↦ ⟨fun _ hY ↦ hY.shift_right m⟩⟩

end LocusClosure

section TriangulatedPropagation

private lemma exact_postcomp_of_distTriang {E : Type*} [Category* E] [HasZeroObject E]
    [HasShift E ℤ] [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (X : E) (T : Triangle E) (hT : T ∈ distTriang E) :
    Function.Exact (rightComp X T.mor₁) (rightComp X T.mor₂) := by
  intro f
  change (f ≫ T.mor₂ = 0) ↔ ∃ g : X ⟶ T.obj₁, g ≫ T.mor₁ = f
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ by
    rw [← hg, Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]⟩
  obtain ⟨g, rfl⟩ := T.coyoneda_exact₂ hT f hf
  exact ⟨g, rfl⟩

private lemma exact_precomp_of_distTriang {E : Type*} [Category* E] [HasZeroObject E]
    [HasShift E ℤ] [Preadditive E] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (Y : E) (T : Triangle E) (hT : T ∈ distTriang E) :
    Function.Exact (leftComp Y T.mor₂) (leftComp Y T.mor₁) := by
  intro f
  change (T.mor₁ ≫ f = 0) ↔ ∃ g : T.obj₃ ⟶ Y, T.mor₂ ≫ g = f
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ by
    rw [← hg, ← Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, zero_comp]⟩
  obtain ⟨g, rfl⟩ := T.yoneda_exact₂ hT f hf
  exact ⟨g, rfl⟩

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- `leftShiftedHomBijectiveLocus` contains zero objects. -/
instance instContainsZeroLeftShiftedHomBijectiveLocus (Y : C) :
    (F.leftShiftedHomBijectiveLocus Y).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun _ ↦
    ⟨fun f₁ f₂ _ ↦ (isZero_zero C).eq_of_src f₁ f₂,
      fun g ↦ ⟨0, (F.map_isZero (isZero_zero C)).eq_of_src _ g⟩⟩⟩

/-- `rightShiftedHomBijectiveLocus` contains zero objects. -/
instance instContainsZeroRightShiftedHomBijectiveLocus (X : C) :
    (F.rightShiftedHomBijectiveLocus X).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun n ↦
    ⟨fun f₁ f₂ _ ↦ ((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt f₁ f₂,
      fun g ↦ ⟨0, ((shiftFunctor D n).map_isZero
        (F.map_isZero (isZero_zero C))).eq_of_tgt _ g⟩⟩⟩

/-- Extension closure (`IsTriangulatedClosed₂`) for `leftShiftedHomBijectiveLocus` via the five
lemma on contravariant `Hom` exact sequences. -/
instance instIsTriangulatedClosed₂LeftShiftedHomBijectiveLocus (Y : C) :
    (F.leftShiftedHomBijectiveLocus Y).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ n ↦ by
    have hTRC : T.rotate ∈ distTriang C := rot_of_distTriang T hT
    have hTIC : T.invRotate ∈ distTriang C := inv_rot_of_distTriang T hT
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
      (leftComp (Y⟦n⟧) T.mor₃) (leftComp (Y⟦n⟧) T.mor₂)
      (leftComp (Y⟦n⟧) T.mor₁) (leftComp (Y⟦n⟧) T.invRotate.mor₁)
      (leftComp ((F.obj Y)⟦n⟧) (F.map T.mor₃))
      (leftComp ((F.obj Y)⟦n⟧) (F.map T.mor₂))
      (leftComp ((F.obj Y)⟦n⟧) (F.map T.mor₁))
      (leftComp ((F.obj Y)⟦n⟧) (F.map T.invRotate.mor₁))
      (F.shiftedHomAddMonoidHom (T.obj₁⟦(1 : ℤ)⟧) Y n) (F.shiftedHomAddMonoidHom T.obj₃ Y n)
      (F.shiftedHomAddMonoidHom T.obj₂ Y n) (F.shiftedHomAddMonoidHom T.obj₁ Y n)
      (F.shiftedHomAddMonoidHom (T.obj₃⟦(-1 : ℤ)⟧) Y n)
      (by ext f; exact (F.map_comp_assoc T.mor₃ f _).symm)
      (by ext f; exact (F.map_comp_assoc T.mor₂ f _).symm)
      (by ext f; exact (F.map_comp_assoc T.mor₁ f _).symm)
      (by ext f; exact (F.map_comp_assoc T.invRotate.mor₁ f _).symm)
      (exact_precomp_of_distTriang (Y⟦n⟧) T.rotate hTRC)
      (exact_precomp_of_distTriang (Y⟦n⟧) T hT)
      (exact_precomp_of_distTriang (Y⟦n⟧) T.invRotate hTIC)
      (exact_precomp_of_distTriang ((F.obj Y)⟦n⟧) _ (F.map_distinguished T.rotate hTRC))
      (exact_precomp_of_distTriang ((F.obj Y)⟦n⟧) _ (F.map_distinguished T hT))
      (exact_precomp_of_distTriang ((F.obj Y)⟦n⟧) _ (F.map_distinguished T.invRotate hTIC))
      ((h₁.shift_left 1) n).surjective (h₃ n) (h₁ n) ((h₃.shift_left (-1)) n).injective

/-- `leftShiftedHomBijectiveLocus` is a triangulated subcategory of `C` (and hence closed under
binary and finite products as well as two-out-of-three on distinguished triangles). -/
instance instIsTriangulatedLeftShiftedHomBijectiveLocus (Y : C) :
    (F.leftShiftedHomBijectiveLocus Y).IsTriangulated where

private lemma right_ext₂_map_bijective (X : C) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : F.IsShiftedHomBijective X T.obj₁) (h₃ : F.IsShiftedHomBijective X T.obj₃) :
    Function.Bijective (F.map : (X ⟶ T.obj₂) → (F.obj X ⟶ F.obj T.obj₂)) := by
  have hTIC : T.invRotate ∈ distTriang C := inv_rot_of_distTriang T hT
  have hTRC : T.rotate ∈ distTriang C := rot_of_distTriang T hT
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (rightComp X T.invRotate.mor₁) (rightComp X T.mor₁)
    (rightComp X T.mor₂) (rightComp X T.mor₃)
    (rightComp (F.obj X) (F.map T.invRotate.mor₁))
    (rightComp (F.obj X) (F.map T.mor₁))
    (rightComp (F.obj X) (F.map T.mor₂))
    (rightComp (F.obj X) (F.map T.mor₃))
    (F.mapAddHom : (X ⟶ T.obj₃⟦(-1 : ℤ)⟧) →+ _) (F.mapAddHom : (X ⟶ T.obj₁) →+ _)
    (F.mapAddHom : (X ⟶ T.obj₂) →+ _) (F.mapAddHom : (X ⟶ T.obj₃) →+ _)
    (F.mapAddHom : (X ⟶ T.obj₁⟦(1 : ℤ)⟧) →+ _)
    (by ext f; exact (F.map_comp f T.invRotate.mor₁).symm)
    (by ext f; exact (F.map_comp f T.mor₁).symm)
    (by ext f; exact (F.map_comp f T.mor₂).symm)
    (by ext f; exact (F.map_comp f T.mor₃).symm)
    (exact_postcomp_of_distTriang X T.invRotate hTIC)
    (exact_postcomp_of_distTriang X T hT)
    (exact_postcomp_of_distTriang X T.rotate hTRC)
    (exact_postcomp_of_distTriang (F.obj X) _ (F.map_distinguished T.invRotate hTIC))
    (exact_postcomp_of_distTriang (F.obj X) _ (F.map_distinguished T hT))
    (exact_postcomp_of_distTriang (F.obj X) _ (F.map_distinguished T.rotate hTRC))
    (h₃.shift_right (-1)).map_bijective.surjective h₁.map_bijective h₃.map_bijective
    (h₁.shift_right 1).map_bijective.injective

/-- Extension closure (`IsTriangulatedClosed₂`) for `rightShiftedHomBijectiveLocus` via the five
lemma on covariant `Hom` exact sequences applied to shifted distinguished triangles. -/
instance instIsTriangulatedClosed₂RightShiftedHomBijectiveLocus (X : C) :
    (F.rightShiftedHomBijectiveLocus X).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ ↦ by
    rw [prop_rightShiftedHomBijectiveLocus_iff, F.isShiftedHomBijective_iff_forall_map_bijective]
    exact fun n ↦ right_ext₂_map_bijective F X ((Triangle.shiftFunctor C n).obj T)
      (Triangle.shift_distinguished T hT n) (h₁.shift_right n) (h₃.shift_right n)

/-- `rightShiftedHomBijectiveLocus` is a triangulated subcategory of `C` (and hence closed under
binary and finite products as well as two-out-of-three on distinguished triangles). -/
instance instIsTriangulatedRightShiftedHomBijectiveLocus (X : C) :
    (F.rightShiftedHomBijectiveLocus X).IsTriangulated where

/-- Binary-product closure of `leftShiftedHomBijectiveLocus`. -/
theorem isClosedUnderBinaryProducts_leftShiftedHomBijectiveLocus (Y : C) :
    (F.leftShiftedHomBijectiveLocus Y).IsClosedUnderBinaryProducts :=
  inferInstance

/-- Binary-product closure of `rightShiftedHomBijectiveLocus`. -/
theorem isClosedUnderBinaryProducts_rightShiftedHomBijectiveLocus (X : C) :
    (F.rightShiftedHomBijectiveLocus X).IsClosedUnderBinaryProducts :=
  inferInstance

/-- Two-variable thick-closure propagation of shifted morphism bijectivity: if `G` and `H` are
classes of objects in a pretriangulated category `C` such that `(X, Y)` is shifted `F`-bijective
for all `X ∈ G` and `Y ∈ H`, then `(X, Y)` is shifted `F`-bijective for all `X ∈ G.triangEnvelope`
and `Y ∈ H.triangEnvelope`. -/
theorem isShiftedHomBijective_of_triangEnvelope
    {G H : ObjectProperty C}
    (hGH : ∀ X Y : C, G X → H Y → F.IsShiftedHomBijective X Y)
    {X Y : C} (hX : G.triangEnvelope X) (hY : H.triangEnvelope Y) :
    F.IsShiftedHomBijective X Y := by
  have hStep₁ : ∀ Y₀ : C, H Y₀ → G.triangEnvelope ≤ F.leftShiftedHomBijectiveLocus Y₀ :=
    fun Y₀ hY₀ ↦ (G.triangEnvelope_le_iff).mpr fun X₀ hX₀ ↦ hGH X₀ Y₀ hX₀ hY₀
  have hStep₂ : H ≤ F.rightShiftedHomBijectiveLocus X :=
    fun Y₀ hY₀ ↦ hStep₁ Y₀ hY₀ X hX
  exact ((H.triangEnvelope_le_iff).mpr hStep₂) Y hY

end TriangulatedPropagation

/-! ### Triangulated and linear instances on `asEquivalence` and Beilinson's theorem -/

section AsEquivalenceTriangulated

/-- Canonical `CommShift ℤ` instance on `(F.asEquivalence).functor` (`= F`). -/
noncomputable instance instCommShiftFunctorAsEquivalence {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] [F.IsEquivalence] :
    F.asEquivalence.functor.CommShift ℤ :=
  Functor.CommShift.ofIso (eqToIso F.asEquivalence_functor.symm) ℤ

/-- Canonical `CommShift ℤ` instance on `(F.asEquivalence).inverse`. -/
noncomputable instance instCommShiftInverseAsEquivalence {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] [F.IsEquivalence] :
    F.asEquivalence.inverse.CommShift ℤ :=
  F.asEquivalence.commShiftInverse ℤ

/-- Shift-compatibility (`Equivalence.CommShift ℤ`) on `F.asEquivalence`. -/
instance instCommShiftAsEquivalence {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ] [F.IsEquivalence] :
    F.asEquivalence.CommShift ℤ :=
  F.asEquivalence.commShift_of_functor ℤ

/-- Triangulated-equivalence instance (`Equivalence.IsTriangulated`) on `F.asEquivalence` for any
triangulated functor `F` that is an equivalence of categories. -/
instance instIsTriangulatedAsEquivalence {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C]
    [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] [F.IsEquivalence] :
    F.asEquivalence.IsTriangulated := by
  have := Functor.CommShift.ofIso_compatibility (eqToIso F.asEquivalence_functor.symm) ℤ
  exact Equivalence.IsTriangulated.mk' _
    (Functor.isTriangulated_of_iso (eqToIso F.asEquivalence_functor.symm))

/-- Scalar `R`-linearity of `(F.asEquivalence).functor` when `F` is `R`-linear. -/
instance instLinearFunctorAsEquivalence (R : Type*) [Semiring R]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    (F : C ⥤ D) [F.Linear R] [F.IsEquivalence] :
    F.asEquivalence.functor.Linear R := by
  rw [F.asEquivalence_functor]; infer_instance

/-- Scalar `R`-linearity of `(F.asEquivalence).inverse` when `F` is `R`-linear. -/
instance instLinearInverseAsEquivalence (R : Type*) [Semiring R]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
    (F : C ⥤ D) [F.Additive] [F.Linear R] [F.IsEquivalence] :
    F.asEquivalence.inverse.Linear R := by
  have : F.asEquivalence.functor.Additive := by rw [F.asEquivalence_functor]; infer_instance
  infer_instance

end AsEquivalenceTriangulated

section BeilinsonEquivalence

private lemma map_singleton_triangEnvelope_eq {A B : Type*} [Category* A] [Category* B]
    [HasZeroObject B] [HasShift B ℤ] [Preadditive B] [∀ n : ℤ, (shiftFunctor B n).Additive]
    [Pretriangulated B] [_root_.CategoryTheory.IsTriangulated B] (L : A ⥤ B) (G : A) :
    ((ObjectProperty.singleton G).map L).triangEnvelope =
      (ObjectProperty.singleton (L.obj G)).triangEnvelope := by
  have : ((ObjectProperty.singleton G).map L).Nonempty :=
    ⟨L.obj G, G, (ObjectProperty.singleton_iff G G).mpr rfl, ⟨Iso.refl _⟩⟩
  have : (ObjectProperty.singleton (L.obj G)).Nonempty :=
    ⟨L.obj G, (ObjectProperty.singleton_iff _ _).mpr rfl⟩
  apply le_antisymm
  · rw [ObjectProperty.triangEnvelope_le_iff]
    rintro Y ⟨Z, hZ, ⟨e⟩⟩
    obtain rfl := (ObjectProperty.singleton_iff G Z).mp hZ
    exact (ObjectProperty.singleton (L.obj G)).triangEnvelope.prop_of_iso e
      ((ObjectProperty.singleton (L.obj G)).le_triangEnvelope _
        ((ObjectProperty.singleton_iff _ _).mpr rfl))
  · rw [ObjectProperty.triangEnvelope_le_iff]
    intro Y hY
    obtain rfl := (ObjectProperty.singleton_iff _ _).mp hY
    exact ((ObjectProperty.singleton G).map L).le_triangEnvelope _
      ⟨G, (ObjectProperty.singleton_iff G G).mpr rfl, ⟨Iso.refl _⟩⟩

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- Beilinson's full-faithfulness theorem on the thick hull `G.triangEnvelope.FullSubcategory`: if
every pair in `G` is shifted `F`-bijective, then `G.triangEnvelope.ι ⋙ F` is fully faithful. -/
noncomputable def beilinsonFullyFaithfulOnTriangEnvelope {G : ObjectProperty C}
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    (G.triangEnvelope.ι ⋙ F).FullyFaithful :=
  ((Functor.FullyFaithful.nonempty_iff_map_bijective (G.triangEnvelope.ι ⋙ F)).mpr fun X Y ↦
    (F.isShiftedHomBijective_of_triangEnvelope hG X.property Y.property).map_bijective.comp
      G.triangEnvelope.fullyFaithfulι.homEquiv.bijective).some

/-- Under the hypotheses of `beilinsonFullyFaithfulOnTriangEnvelope`, `G.triangEnvelope.ι ⋙ F` is
full. -/
theorem beilinsonFullOnTriangEnvelope {G : ObjectProperty C}
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    (G.triangEnvelope.ι ⋙ F).Full :=
  (F.beilinsonFullyFaithfulOnTriangEnvelope hG).full

/-- Under the hypotheses of `beilinsonFullyFaithfulOnTriangEnvelope`, `G.triangEnvelope.ι ⋙ F` is
faithful. -/
theorem beilinsonFaithfulOnTriangEnvelope {G : ObjectProperty C}
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    (G.triangEnvelope.ι ⋙ F).Faithful :=
  (F.beilinsonFullyFaithfulOnTriangEnvelope hG).faithful

/-- Global Beilinson full-faithfulness theorem: if `G` is a classical triangulated generator of
`C` and every pair in `G` is shifted `F`-bijective, then `F` is fully faithful. -/
noncomputable def beilinsonFullyFaithful {G : ObjectProperty C}
    (hGen : G.IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) : F.FullyFaithful :=
  ((Functor.FullyFaithful.nonempty_iff_map_bijective F).mpr fun X Y ↦
    (F.isShiftedHomBijective_of_triangEnvelope hG
      (by rw [hGen]; trivial) (by rw [hGen]; trivial)).map_bijective).some

/-- Under the hypotheses of `beilinsonFullyFaithful`, `F` is full. -/
theorem beilinsonFull {G : ObjectProperty C} (hGen : G.IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) : F.Full :=
  (F.beilinsonFullyFaithful hGen hG).full

/-- Under the hypotheses of `beilinsonFullyFaithful`, `F` is faithful. -/
theorem beilinsonFaithful {G : ObjectProperty C} (hGen : G.IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) : F.Faithful :=
  (F.beilinsonFullyFaithful hGen hG).faithful

/-- Under Beilinson's full-faithfulness hypotheses, `F.essImage` is a triangulated subcategory of
`D` (containing zero objects and closed under shifts, binary products, and distinguished
triangles). -/
theorem isTriangulated_essImage_of_beilinson
    {G : ObjectProperty C} (hGen : G.IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    F.essImage.IsTriangulated := by
  have : F.Full := F.beilinsonFull hGen hG
  infer_instance

/-- Under Beilinson's full-faithfulness hypotheses on an idempotent-complete source `C`,
`F.essImage` is stable under retracts in `D`. -/
theorem isStableUnderRetracts_essImage_of_beilinson [IsIdempotentComplete C]
    {G : ObjectProperty C} (hGen : G.IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    F.essImage.IsStableUnderRetracts := by
  have : F.Full := F.beilinsonFull hGen hG
  have : F.Faithful := F.beilinsonFaithful hGen hG
  infer_instance

/-- Essential image characterization in Beilinson's theorem: when `C` is idempotent complete, `D`
is triangulated, `G` generates `C`, and every pair in `G` is shifted `F`-bijective, `F.essImage`
equals `(G.map F).triangEnvelope`. -/
theorem essImage_eq_triangEnvelope_map [IsIdempotentComplete C]
    [_root_.CategoryTheory.IsTriangulated D]
    {G : ObjectProperty C} (hGen : G.IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    F.essImage = (G.map F).triangEnvelope := by
  have : G.Nonempty := hGen.nonempty
  have : F.essImage.IsTriangulated := F.isTriangulated_essImage_of_beilinson hGen hG
  have : F.essImage.IsStableUnderRetracts := F.isStableUnderRetracts_essImage_of_beilinson hGen hG
  apply le_antisymm
  · let P : ObjectProperty C := (G.map F).triangEnvelope.inverseImage F
    have hTop : (⊤ : ObjectProperty C) ≤ P := by
      rw [← hGen, ObjectProperty.triangEnvelope_le_iff]
      exact fun X hX ↦ (G.map F).le_triangEnvelope (F.obj X) (G.prop_map_obj F hX)
    rintro Y ⟨X, ⟨e⟩⟩
    exact (G.map F).triangEnvelope.prop_of_iso e (hTop X trivial)
  · rw [ObjectProperty.triangEnvelope_le_iff]
    rintro Y ⟨X, -, ⟨e⟩⟩
    exact ⟨X, ⟨e⟩⟩

/-- Beilinson's triangulated equivalence `C ≌ (G.map F).triangEnvelope.FullSubcategory` onto the
thick hull of `G.map F` in `D` when `C` is idempotent complete and `G` generates `C` (carrying
`CommShift ℤ` and `IsTriangulated` instances via `asEquivalence`). -/
noncomputable abbrev beilinsonEquivalenceTriangEnvelope [IsIdempotentComplete C]
    [_root_.CategoryTheory.IsTriangulated D]
    {G : ObjectProperty C} (hGen : G.IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    C ≌ (G.map F).triangEnvelope.FullSubcategory :=
  let L : C ⥤ (G.map F).triangEnvelope.FullSubcategory :=
    (G.map F).triangEnvelope.lift F fun X ↦ by
      rw [← F.essImage_eq_triangEnvelope_map hGen hG]
      exact F.obj_mem_essImage X
  have : L.EssSurj := by
    rw [ObjectProperty.essSurj_lift_iff, F.essImage_eq_triangEnvelope_map hGen hG]
  have hL_ff : L.FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (G := (G.map F).triangEnvelope.ι)
      (F.beilinsonFullyFaithful hGen hG)
  have : L.Full := hL_ff.full
  have : L.Faithful := hL_ff.faithful
  have : L.IsEquivalence := {}
  L.asEquivalence

/-- Global Beilinson equivalence criterion (`IsEquivalence`): if `C` is idempotent complete, `D` is
triangulated, `G` generates `C`, `G.map F` generates `D`, and every pair in `G` is shifted
`F`-bijective, then `F` is an equivalence of categories. -/
theorem isEquivalence_of_beilinson [IsIdempotentComplete C]
    [_root_.CategoryTheory.IsTriangulated D]
    {G : ObjectProperty C} (hGenC : G.IsClassicalTriangulatedGenerator)
    (hGenD : (G.map F).IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    F.IsEquivalence := by
  have : F.Full := F.beilinsonFull hGenC hG
  have : F.Faithful := F.beilinsonFaithful hGenC hG
  have : F.EssSurj := ⟨fun Y ↦ by rw [F.essImage_eq_triangEnvelope_map hGenC hG, hGenD]; trivial⟩
  exact {}

/-- Global Beilinson triangulated equivalence `C ≌ D` with forward functor `F` (inheriting
`CommShift ℤ`, `Equivalence.IsTriangulated`, and `R`-linearity of `.inverse` via
`F.asEquivalence`). -/
noncomputable abbrev beilinsonEquivalence [IsIdempotentComplete C]
    [_root_.CategoryTheory.IsTriangulated D]
    {G : ObjectProperty C} (hGenC : G.IsClassicalTriangulatedGenerator)
    (hGenD : (G.map F).IsClassicalTriangulatedGenerator)
    (hG : ∀ X Y : C, G X → G Y → F.IsShiftedHomBijective X Y) :
    C ≌ D :=
  let _ : F.IsEquivalence := F.isEquivalence_of_beilinson hGenC hGenD hG
  F.asEquivalence

/-- Single-generator Beilinson equivalence criterion (`IsEquivalence`): if `C` is idempotent
complete, `D` is triangulated, `{G}` generates `C`, `{F.obj G}` generates `D`, and `(G, G)` is
shifted `F`-bijective, then `F` is an equivalence of categories. -/
theorem isEquivalence_of_beilinson_generator [IsIdempotentComplete C]
    [_root_.CategoryTheory.IsTriangulated D]
    {G : C} (hGenC : (ObjectProperty.singleton G).IsClassicalTriangulatedGenerator)
    (hGenD : (ObjectProperty.singleton (F.obj G)).IsClassicalTriangulatedGenerator)
    (hGG : F.IsShiftedHomBijective G G) :
    F.IsEquivalence := by
  refine F.isEquivalence_of_beilinson hGenC ?_ ?_
  · rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, map_singleton_triangEnvelope_eq F G]
    exact hGenD
  · intro X Y hX hY
    obtain rfl := (ObjectProperty.singleton_iff G X).mp hX
    obtain rfl := (ObjectProperty.singleton_iff G Y).mp hY
    exact hGG

/-- Single-generator Beilinson triangulated equivalence `C ≌ D` with forward functor `F`
(inheriting `CommShift ℤ`, `Equivalence.IsTriangulated`, and `R`-linearity of `.inverse` via
`F.asEquivalence`). -/
noncomputable abbrev beilinsonEquivalenceOfGenerator [IsIdempotentComplete C]
    [_root_.CategoryTheory.IsTriangulated D]
    {G : C} (hGenC : (ObjectProperty.singleton G).IsClassicalTriangulatedGenerator)
    (hGenD : (ObjectProperty.singleton (F.obj G)).IsClassicalTriangulatedGenerator)
    (hGG : F.IsShiftedHomBijective G G) :
    C ≌ D :=
  let _ : F.IsEquivalence := F.isEquivalence_of_beilinson_generator hGenC hGenD hGG
  F.asEquivalence

end BeilinsonEquivalence

/-! ### Nontriviality and sharpness witnesses on `K^b(Mod-ℤ)` and `D^b(Mod-ℤ)` -/

section Witnesses

universe w

private lemma not_isZero_bounded_single_of_id_ne_zero {M₀ : ModuleCat.{0} ℤ}
    (hId : (𝟙 M₀ : M₀ ⟶ M₀) ≠ 0) :
    ¬ IsZero ((TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj M₀) :=
  fun hz ↦ by
    let ι_K := TauCeti.HomotopyCategory.Bounded.ι (ModuleCat.{0} ℤ)
    let e0 := (TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso (ModuleCat.{0} ℤ) 0).app M₀
    have hid := ((ι_K.map_isZero hz).of_iso e0.symm).eq_of_src (𝟙 _) 0
    rw [← (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_id,
      ← (HomotopyCategory.singleFunctor (ModuleCat.{0} ℤ) 0).map_zero] at hid
    exact hId (HomotopyCategory.singleFunctor_map_injective 0 hid)

private lemma not_isZero_single_int_bounded :
    ¬ IsZero ((TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)) :=
  not_isZero_bounded_single_of_id_ne_zero fun h ↦
    one_ne_zero (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) 1)

private lemma not_isZero_single_zmod_two_bounded :
    ¬ IsZero ((TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ZMod 2))) :=
  not_isZero_bounded_single_of_id_ne_zero fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) 1)

private lemma nontrivial_bounded_homotopy_int :
    Nontrivial (TauCeti.HomotopyCategory.Bounded (ModuleCat.{0} ℤ)) :=
  ⟨⟨0, (TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ),
    fun h ↦ not_isZero_single_int_bounded (h ▸ isZero_zero _)⟩⟩

/-- Positive nontriviality witness on `K^b(Mod-ℤ)`: `ℤ[0]` is nonzero, `K^b(Mod-ℤ)` is nontrivial,
and `(𝟭 _, ℤ[0], ℤ[0])` satisfies `IsShiftedHomBijective`. -/
theorem isShiftedHomBijective_id_single_int_bounded :
    let R0 := (TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ ℤ)
    Nontrivial (TauCeti.HomotopyCategory.Bounded (ModuleCat.{0} ℤ)) ∧
      ¬ IsZero R0 ∧
      (𝟭 (TauCeti.HomotopyCategory.Bounded (ModuleCat.{0} ℤ))).IsShiftedHomBijective R0 R0 :=
  ⟨nontrivial_bounded_homotopy_int, not_isZero_single_int_bounded, isShiftedHomBijective_id _ _⟩

/-- On `M = (ℤ/2ℤ)[0]` in `K^b(Mod-ℤ)`, the bounded localization functor
`Q_h^b : K^b(Mod-ℤ) ⥤ D^b(Mod-ℤ)` is bijective in degree `0` (`M ⟶ M`). -/
theorem map_bijective_Qh_bounded_single_zmod_two [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    let Q_b := TauCeti.DerivedCategory.Bounded.Qh (ModuleCat.{0} ℤ)
    let M := (TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ZMod 2))
    Function.Bijective (Q_b.map : (M ⟶ M) → (Q_b.obj M ⟶ Q_b.obj M)) := by
  intro Q_b M
  let Z2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  let S_K := TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0
  have hSK : S_K.FullyFaithful := Functor.FullyFaithful.ofCompFaithful
    (Functor.FullyFaithful.ofIso
      (HomotopyCategory.singleFunctorFullyFaithful (ModuleCat.{0} ℤ) 0)
      (TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso (ModuleCat.{0} ℤ) 0).symm)
  have hSD : (TauCeti.DerivedCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).FullyFaithful :=
    Functor.FullyFaithful.ofCompFaithful (Functor.FullyFaithful.ofIso
      (Functor.FullyFaithful.ofFullyFaithful (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0))
      ((DerivedCategory.TStructure.t (C := ModuleCat.{0} ℤ)).bounded.liftCompιIso _ _).symm)
  have hSQ : (S_K ⋙ Q_b).FullyFaithful := Functor.FullyFaithful.ofIso hSD
    (TauCeti.DerivedCategory.Bounded.singleFunctorCompQhIso (ModuleCat.{0} ℤ) 0).symm
  exact (Function.Bijective.of_comp_iff (Q_b.map : (M ⟶ M) → (Q_b.obj M ⟶ Q_b.obj M))
    (hSK.homEquiv (X := Z2) (Y := Z2)).bijective).mp (hSQ.homEquiv (X := Z2) (Y := Z2)).bijective

/-- Sharpness witness for Beilinson's shifted-bijectivity hypothesis: for the bounded localization
functor `Q_h^b : K^b(Mod-ℤ) ⥤ D^b(Mod-ℤ)` and `M = (ℤ/2ℤ)[0]`, every morphism `M ⟶ M⟦1⟧` in
`K^b(Mod-ℤ)` is zero while `Q_h^b.obj M ⟶ (Q_h^b.obj M)⟦1⟧` contains the nonzero connecting
morphism of `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0`; hence `¬ Q_h^b.IsShiftedHomBijective M M` even though
`Q_h^b` is bijective in degree `0` on `M`. -/
theorem not_isShiftedHomBijective_Qh_bounded_single_zmod_two
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    let Q_b := TauCeti.DerivedCategory.Bounded.Qh (ModuleCat.{0} ℤ)
    let M := (TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      (ModuleCat.of ℤ (ZMod 2))
    (∀ f : M ⟶ M⟦(1 : ℤ)⟧, f = 0) ∧
      (∃ g : Q_b.obj M ⟶ (Q_b.obj M)⟦(1 : ℤ)⟧, g ≠ 0) ∧
      ¬ Q_b.IsShiftedHomBijective M M := by
  intro Q_b M
  let Z2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  have hzero_K : ∀ f : M ⟶ M⟦(1 : ℤ)⟧, f = 0 := fun f ↦ by
    let ι_K := TauCeti.HomotopyCategory.Bounded.ι (ModuleCat.{0} ℤ)
    let e0 := (TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso (ModuleCat.{0} ℤ) 0).app Z2
    exact (isPretilting_map_iff ι_K M).mp
      ((isPretilting_iff_of_iso e0).mpr (HomotopyCategory.isPretilting_singleFunctor_obj Z2 0))
      1 (by omega) f
  have hnonzero_D : ∃ g : Q_b.obj M ⟶ (Q_b.obj M)⟦(1 : ℤ)⟧, g ≠ 0 := by
    let i_lin : ZMod 2 →ₗ[ℤ] ZMod 4 := AddMonoidHom.toIntLinearMap
      { toFun := fun x ↦ (2 : ZMod 4) * (x.val : ZMod 4), map_zero' := by decide,
        map_add' := by decide }
    let p_lin : ZMod 4 →ₗ[ℤ] ZMod 2 :=
      AddMonoidHom.toIntLinearMap (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom
    let S : ShortComplex (ModuleCat.{0} ℤ) :=
      ShortComplex.mk (ModuleCat.ofHom i_lin) (ModuleCat.ofHom p_lin)
        (by ext x; change p_lin (i_lin x) = 0; revert x; decide)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff S).mpr
          (by intro (x : ZMod 4) hx; change p_lin x = 0 at hx; revert x hx; decide)
        mono_f := (ModuleCat.mono_iff_injective S.f).mpr
          (by intro (x : ZMod 2) (y : ZMod 2) h; change i_lin x = _ at h; revert x y h; decide)
        epi_g := (ModuleCat.epi_iff_surjective S.g).mpr fun (y : ZMod 2) ↦
          ⟨(y.val : ZMod 4), by change p_lin (y.val : ZMod 4) = y; revert y; decide⟩ }
    have hδ_ne : hS.singleδ ≠ 0 := by
      rw [Ne, hS.singleδ_eq_zero_iff]
      rintro ⟨⟨s, hs⟩⟩
      have h1 : (2 : ℤ) • s.hom (1 : ZMod 2) = 0 := by
        rw [← s.hom.map_smul, (by decide : (2 : ℤ) • (1 : ZMod 2) = 0), map_zero]
      have h2 : p_lin (s.hom (1 : ZMod 2)) = 1 :=
        DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hs) (1 : ZMod 2)
      revert h1 h2; generalize s.hom (1 : ZMod 2) = z; revert z; decide
    let ι_D := DerivedCategory.Bounded.ι (C := ModuleCat.{0} ℤ)
    let eM : ι_D.obj (Q_b.obj M) ≅ (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj Z2 :=
      ι_D.mapIso
        ((TauCeti.DerivedCategory.Bounded.singleFunctorCompQhIso (ModuleCat.{0} ℤ) 0).app Z2)
    let δ_D : ι_D.obj (Q_b.obj M) ⟶ ι_D.obj ((Q_b.obj M)⟦(1 : ℤ)⟧) :=
      eM.hom ≫ hS.singleδ ≫ eM.inv⟦(1 : ℤ)⟧' ≫ (ι_D.commShiftIso (1 : ℤ)).inv.app (Q_b.obj M)
    refine ⟨ι_D.preimage δ_D, fun h0 ↦ hδ_ne ?_⟩
    have hδ0 : δ_D = 0 := by rw [← ι_D.map_preimage δ_D, h0, ι_D.map_zero]
    have h1 :=
      eM.inv ≫= hδ0 =≫ ((ι_D.commShiftIso (1 : ℤ)).hom.app (Q_b.obj M) ≫ eM.hom⟦(1 : ℤ)⟧')
    simpa [δ_D, Category.assoc, ← Functor.map_comp] using h1
  refine ⟨hzero_K, hnonzero_D, fun hbij ↦ ?_⟩
  obtain ⟨g, hg⟩ := hnonzero_D
  obtain ⟨f, hf⟩ := (hbij 1).2 g
  rw [hzero_K f, shiftedHomMap_apply, Q_b.map_zero, zero_comp] at hf
  exact hg hf.symm

/-- Nontrivial positive witness for `IsShiftedHomBijective` between nontrivial triangulated
categories. -/
theorem exists_nontrivial_isShiftedHomBijective :
    ∃ (C : Type 1) (_ : LargeCategory C) (_ : HasZeroObject C) (_ : HasShift C ℤ)
      (_ : Preadditive C) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : _root_.CategoryTheory.IsTriangulated C) (_ : Nontrivial C)
      (F : C ⥤ C) (_ : F.CommShift ℤ) (_ : F.IsTriangulated) (X : C),
      ¬ IsZero X ∧ F.IsShiftedHomBijective X X := by
  obtain ⟨hNt, hNZ, hBij⟩ := isShiftedHomBijective_id_single_int_bounded
  exact ⟨TauCeti.HomotopyCategory.Bounded (ModuleCat.{0} ℤ), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hNt,
    𝟭 _, inferInstance, inferInstance, _, hNZ, hBij⟩

/-- Nontrivial negative witness for `IsShiftedHomBijective` between nontrivial triangulated
categories where the triangulated functor is bijective on unshifted endomorphisms (`n = 0`) yet
fails shifted bijectivity. -/
theorem exists_nontrivial_not_isShiftedHomBijective :
    ∃ (C D : Type 1) (_ : LargeCategory C) (_ : Category.{1} D)
      (_ : HasZeroObject C) (_ : HasShift C ℤ) (_ : Preadditive C)
      (_ : ∀ n : ℤ, (shiftFunctor C n).Additive) (_ : Pretriangulated C)
      (_ : _root_.CategoryTheory.IsTriangulated C) (_ : Nontrivial C)
      (_ : HasZeroObject D) (_ : HasShift D ℤ) (_ : Preadditive D)
      (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D)
      (_ : _root_.CategoryTheory.IsTriangulated D) (_ : Nontrivial D)
      (F : C ⥤ D) (_ : F.CommShift ℤ) (_ : F.IsTriangulated) (M : C),
      ¬ IsZero M ∧
      Function.Bijective (F.map : (M ⟶ M) → (F.obj M ⟶ F.obj M)) ∧
      ¬ F.IsShiftedHomBijective M M := by
  let _ : HasDerivedCategory.{1} (ModuleCat.{0} ℤ) := HasDerivedCategory.standard (ModuleCat.{0} ℤ)
  let Q_b := TauCeti.DerivedCategory.Bounded.Qh (ModuleCat.{0} ℤ)
  let Z2 : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2)
  let M := (TauCeti.HomotopyCategory.Bounded.singleFunctor (ModuleCat.{0} ℤ) 0).obj Z2
  have hBij0 := map_bijective_Qh_bounded_single_zmod_two.{1}
  obtain ⟨-, ⟨g, hg⟩, hNotBij⟩ := not_isShiftedHomBijective_Qh_bounded_single_zmod_two.{1}
  have hNtD : Nontrivial (DerivedCategory.Bounded (ModuleCat.{0} ℤ)) :=
    ⟨⟨0, Q_b.obj M,
      fun h0 ↦ hg ((IsZero.of_iso (isZero_zero _) (eqToIso h0.symm)).eq_of_src g 0)⟩⟩
  exact ⟨TauCeti.HomotopyCategory.Bounded (ModuleCat.{0} ℤ),
    DerivedCategory.Bounded (ModuleCat.{0} ℤ),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, nontrivial_bounded_homotopy_int,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hNtD, Q_b, inferInstance, inferInstance, M, not_isZero_single_zmod_two_bounded, hBij0,
    hNotBij⟩

end Witnesses

end CategoryTheory.Functor
