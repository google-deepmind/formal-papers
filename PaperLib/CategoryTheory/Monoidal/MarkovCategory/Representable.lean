module

public import PaperLib.CategoryTheory.Monoidal.MarkovCategory.Conditional
public import Mathlib.CategoryTheory.CopyDiscardCategory.Widesubcategory
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Kleisli

/-!
# Representable and Strongly Representable Markov Categories

This module develops distribution objects, representable Markov categories, the adjunction between
a representable Markov category `C` and its wide subcategory `DeterministicSubcategory C` of
deterministic morphisms, the induced distribution monad and Kleisli equivalence, and strongly
representable Markov categories, following Fritz–Gonda–Perrone–Rischel (2023) under standard Lean
axioms.

## Main definitions

* `PaperLib.CategoryTheory.MarkovCategory.DistributionObject`,
  `PaperLib.CategoryTheory.MarkovCategory.RepresentableMarkovCategory`,
  `PaperLib.CategoryTheory.MarkovCategory.distributionObject`: distribution objects `(PX, samp_X)`
  and representable Markov categories.
* `PaperLib.CategoryTheory.MarkovCategory.dirac`,
  `PaperLib.CategoryTheory.MarkovCategory.distMap`: Dirac point-mass morphisms `δ_X : X ⟶ PX` and
  deterministic pushforward `Pf : PX ⟶ PY`.
* `PaperLib.CategoryTheory.MarkovCategory.deterministicMorphismProperty`,
  `PaperLib.CategoryTheory.MarkovCategory.cartesianMonoidalCategoryDeterministicSubcategory`,
  `PaperLib.CategoryTheory.MarkovCategory.DeterministicSubcategory`,
  `PaperLib.CategoryTheory.MarkovCategory.detInclusion`,
  `PaperLib.CategoryTheory.MarkovCategory.distFunctor`,
  `PaperLib.CategoryTheory.MarkovCategory.detInclAdjunction`,
  `PaperLib.CategoryTheory.MarkovCategory.distMonad`,
  `PaperLib.CategoryTheory.MarkovCategory.kleisliDistEquiv`: the Cartesian monoidal wide
  subcategory `C_det`, the adjunction `J ⊣ P` between `C_det` and `C`, the induced distribution
  monad `P_det` on `C_det`, and the equivalence `Kleisli P_det ≌ C`.
* `PaperLib.CategoryTheory.MarkovCategory.StronglyRepresentableMarkovCategory`: strongly
  representable Markov categories with universal conditional distribution morphisms
  `condDist f : A ⟶ X ⊗ PY`.
* `PaperLib.CategoryTheory.MarkovCategory.representableMarkovCategoryOfCartesian`,
  `PaperLib.CategoryTheory.MarkovCategory.stronglyRepresentableMarkovCategoryOfCartesian`:
  Cartesian instances.

## Main results

* `PaperLib.CategoryTheory.MarkovCategory.dirac_samp`,
  `PaperLib.CategoryTheory.MarkovCategory.distMap_samp`,
  `PaperLib.CategoryTheory.MarkovCategory.distMonad_eq_toMonad`: sampling and monad
  identities for the distribution functor on `DeterministicSubcategory C`.
* `PaperLib.CategoryTheory.MarkovCategory.hasConditionals_of_stronglyRepresentable`,
  `PaperLib.CategoryTheory.MarkovCategory.eq_of_isDeterministicGiven_comp_samp`: conditionals and
  sampling cancellation from strong representability.

## References

* Tobias Fritz, Tomáš Gonda, Paolo Perrone, and Eigil Fjeldgren Rischel, *Representable Markov
  categories and comparison of statistical experiments in categorical probability*, Theoretical
  Computer Science **961** (2023), 113896, doi:10.1016/j.tcs.2023.113896.
* Tobias Fritz, *A synthetic approach to Markov kernels, conditional independence and theorems on
  sufficient statistics*, Advances in Mathematics **370** (2020), 107239,
  doi:10.1016/j.aim.2020.107239.
* Saunders Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics
  **5**, Springer-Verlag, New York, 1971, doi:10.1007/978-1-4612-9839-7.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  doi:10.1007/978-3-030-61871-1.
* Nathaniel Virgo, *Unifilar Machines and the Adjoint Structure of Bayesian Filtering*,
  arXiv:2305.02826 (2023) (source licensed under CC BY 4.0).
-/

public section

universe v u

namespace PaperLib.CategoryTheory.MarkovCategory

open _root_.CategoryTheory _root_.CategoryTheory.MarkovCategory
open MonoidalCategory CopyDiscardCategory ComonObj BraidedCategory

/-! ### 1. Distribution objects and representable Markov categories -/

section Representable

/-- A distribution object for an object `X` in a Markov category `C`: an object `dist` equipped
with a sampling morphism `samp : dist ⟶ X` classifying morphisms `A ⟶ X` by deterministic morphisms
`A ⟶ dist`. -/
structure DistributionObject (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] (X : C) where
  /-- The object `PX` of distributions on `X`. -/
  dist : C
  /-- The sampling morphism `samp_X : PX ⟶ X`. -/
  samp : dist ⟶ X
  /-- The deterministic lift `f^□ : A ⟶ PX` of a morphism `f : A ⟶ X`. -/
  detLift {A : C} (f : A ⟶ X) : A ⟶ dist
  /-- Determinism of `detLift f`. -/
  [det_detLift {A : C} (f : A ⟶ X) : Deterministic (detLift f)]
  /-- Sampling after `detLift f` recovers `f`. -/
  detLift_samp {A : C} (f : A ⟶ X) : detLift f ≫ samp = f
  /-- Uniqueness of `detLift f` among deterministic morphisms into `dist`. -/
  detLift_unique {A : C} {f : A ⟶ X} (g : A ⟶ dist) [Deterministic g]
    (hg : g ≫ samp = f) : g = detLift f

attribute [instance] DistributionObject.det_detLift

/-- A Markov category `C` is **representable** if every object `X : C` has a chosen distribution
object `(distObj X, samp X)`. -/
class RepresentableMarkovCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] where
  /-- The distribution object `PX` of `X`. -/
  distObj (X : C) : C
  /-- The sampling morphism `samp_X : PX ⟶ X`. -/
  samp (X : C) : distObj X ⟶ X
  /-- The unique deterministic lift `f^□ : A ⟶ PX` of `f : A ⟶ X`. -/
  detLift {A X : C} (f : A ⟶ X) : A ⟶ distObj X
  /-- Determinism of `detLift f`. -/
  [det_detLift {A X : C} (f : A ⟶ X) : Deterministic (detLift f)]
  /-- Sampling after `detLift f` recovers `f`. -/
  detLift_samp {A X : C} (f : A ⟶ X) : detLift f ≫ samp X = f
  /-- Uniqueness of `detLift f` among deterministic morphisms `A ⟶ PX`. -/
  detLift_unique {A X : C} {f : A ⟶ X} (g : A ⟶ distObj X) [Deterministic g]
    (hg : g ≫ samp X = f) : g = detLift f

attribute [instance] RepresentableMarkovCategory.det_detLift
attribute [reassoc (attr := simp)] RepresentableMarkovCategory.detLift_samp

export RepresentableMarkovCategory (distObj samp detLift detLift_samp detLift_unique)

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [RepresentableMarkovCategory C]

/-- Bundled `DistributionObject` for `X` in a representable Markov category. -/
@[expose] def distributionObject (X : C) : DistributionObject C X where
  dist := distObj X
  samp := samp X
  detLift := detLift
  detLift_samp := detLift_samp
  detLift_unique := detLift_unique

/-- A deterministic morphism `g : A ⟶ distObj X` equals `detLift f` iff `g ≫ samp X = f`. -/
theorem eq_detLift_iff {A X : C} {f : A ⟶ X} {g : A ⟶ distObj X} [Deterministic g] :
    g = detLift f ↔ g ≫ samp X = f :=
  ⟨fun h ↦ h ▸ detLift_samp f, detLift_unique g⟩

/-- Two deterministic morphisms into `distObj X` are equal iff their postcompositions with
`samp X` are equal. -/
theorem det_hom_ext {A X : C} {g₁ g₂ : A ⟶ distObj X} [Deterministic g₁] [Deterministic g₂]
    (h : g₁ ≫ samp X = g₂ ≫ samp X) : g₁ = g₂ :=
  (detLift_unique g₁ h).trans (detLift_unique g₂ rfl).symm

@[simp]
theorem detLift_inj {A X : C} {f₁ f₂ : A ⟶ X} : detLift f₁ = detLift f₂ ↔ f₁ = f₂ :=
  ⟨fun h ↦ by rw [← detLift_samp f₁, h, detLift_samp], fun h ↦ h ▸ rfl⟩

@[simp]
theorem detLift_samp_self (X : C) : detLift (samp X) = 𝟙 (distObj X) :=
  (detLift_unique (𝟙 (distObj X)) (Category.id_comp (samp X))).symm

@[simp]
theorem detLift_comp_of_deterministic {B A X : C} (k : B ⟶ A) [Deterministic k] (f : A ⟶ X) :
    detLift (k ≫ f) = k ≫ detLift f :=
  (detLift_unique (k ≫ detLift f) (by rw [Category.assoc, detLift_samp])).symm

/-- The Dirac point-mass morphism `δ_X = (𝟙 X)^□ : X ⟶ PX`. -/
def dirac (X : C) : X ⟶ distObj X :=
  detLift (𝟙 X)

/-- Definitional formula for `dirac`. -/
theorem dirac_def (X : C) : dirac X = detLift (𝟙 X) := by with_unfolding_all rfl

/-- `dirac X` is deterministic. -/
instance instDeterministicDirac (X : C) : Deterministic (dirac X) := by
  rw [dirac_def]; infer_instance

@[reassoc (attr := simp)]
theorem dirac_samp (X : C) : dirac X ≫ samp X = 𝟙 X := by
  rw [dirac_def, detLift_samp]

@[simp]
theorem comp_dirac_of_deterministic {A X : C} (f : A ⟶ X) [Deterministic f] :
    f ≫ dirac X = detLift f := by
  rw [dirac_def, ← detLift_comp_of_deterministic, Category.comp_id]

/-- Pushforward of distributions `Pf = (samp_X ≫ f)^□ : PX ⟶ PY` along `f : X ⟶ Y`. -/
def distMap {X Y : C} (f : X ⟶ Y) : distObj X ⟶ distObj Y :=
  detLift (samp X ≫ f)

/-- Definitional formula for `distMap`. -/
theorem distMap_def {X Y : C} (f : X ⟶ Y) : distMap f = detLift (samp X ≫ f) := by
  with_unfolding_all rfl

/-- `distMap f` is always deterministic. -/
instance instDeterministicDistMap {X Y : C} (f : X ⟶ Y) : Deterministic (distMap f) := by
  rw [distMap_def]; infer_instance

@[reassoc (attr := simp)]
theorem distMap_samp {X Y : C} (f : X ⟶ Y) : distMap f ≫ samp Y = samp X ≫ f := by
  rw [distMap_def, detLift_samp]

@[simp]
theorem distMap_id (X : C) : distMap (𝟙 X) = 𝟙 (distObj X) := by
  rw [distMap_def, Category.comp_id, detLift_samp_self]

@[reassoc (attr := simp)]
theorem detLift_comp_distMap {A X Y : C} (f : A ⟶ X) (g : X ⟶ Y) :
    detLift f ≫ distMap g = detLift (f ≫ g) := by
  apply det_hom_ext
  rw [Category.assoc, distMap_samp, ← Category.assoc, detLift_samp, detLift_samp]

@[simp]
theorem distMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    distMap (f ≫ g) = distMap f ≫ distMap g := by
  rw [distMap_def, ← Category.assoc, ← detLift_comp_distMap, ← distMap_def]

@[reassoc (attr := simp)]
theorem dirac_distMap {X Y : C} (f : X ⟶ Y) : dirac X ≫ distMap f = detLift f := by
  rw [dirac_def, detLift_comp_distMap, Category.id_comp]

end Representable

/-! ### 2. The deterministic wide subcategory, adjunction, monad, and Kleisli equivalence -/

section AdjunctionAndKleisli

section MorphismProperty

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [CopyDiscardCategory.{v} C]

/-- The morphism property on a copy-discard category `C` selecting deterministic morphisms. -/
def deterministicMorphismProperty : MorphismProperty C :=
  fun _ _ f ↦ Deterministic f

/-- Definitional formula for `deterministicMorphismProperty`. -/
theorem deterministicMorphismProperty_def :
    deterministicMorphismProperty C = fun _ _ f ↦ Deterministic f := by
  with_unfolding_all rfl

@[simp, grind =]
theorem deterministicMorphismProperty_iff {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] {X Y : C} (f : X ⟶ Y) :
    deterministicMorphismProperty C f ↔ Deterministic f := by
  rw [deterministicMorphismProperty_def]

private lemma deterministic_mk {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] {X Y : C} (f : X ⟶ Y)
    (hε : f ≫ @ComonObj.counit C _ _ Y (CopyDiscardCategory.comonObj Y) =
      @ComonObj.counit C _ _ X (CopyDiscardCategory.comonObj X))
    (hΔ : f ≫ @ComonObj.comul C _ _ Y (CopyDiscardCategory.comonObj Y) =
      @ComonObj.comul C _ _ X (CopyDiscardCategory.comonObj X) ≫ (f ⊗ₘ f)) :
    Deterministic f :=
  @IsComonHom.mk C _ _ X Y (CopyDiscardCategory.comonObj X) (CopyDiscardCategory.comonObj Y)
    f hε hΔ

private lemma deterministic_iso_inv {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] {A B : C} (e : A ≅ B) [Deterministic e.hom] :
    Deterministic e.inv :=
  deterministic_mk e.inv
    (by rw [← Deterministic.discard_natural e.hom, Iso.inv_hom_id_assoc])
    (by
      have h := (congr_arg (fun m ↦ e.inv ≫ m ≫ (e.inv ⊗ₘ e.inv))
        (Deterministic.copy_natural e.hom)).symm
      rw [Category.assoc, Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id,
        id_tensorHom_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
      exact h)

instance instIsMultiplicativeDeterministicMorphismProperty :
    (deterministicMorphismProperty C).IsMultiplicative where
  id_mem X := (deterministicMorphismProperty_iff (𝟙 X)).mpr inferInstance
  comp_mem f g hf hg := by
    rw [deterministicMorphismProperty_iff] at hf hg ⊢
    let _ : Deterministic f := hf
    let _ : Deterministic g := hg
    exact inferInstanceAs (Deterministic (f ≫ g))

instance instIsMonoidalDeterministicMorphismProperty :
    (deterministicMorphismProperty C).IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' (W := deterministicMorphismProperty C)
    fun {X₁ X₂ Y₁ Y₂} f g hf hg ↦ by
      rw [deterministicMorphismProperty_iff] at hf hg ⊢
      let _ : Deterministic f := hf
      let _ : Deterministic g := hg
      refine deterministic_mk (f ⊗ₘ g) ?_ ?_
      · rw [discard_tensor, discard_tensor, ← Category.assoc, tensorHom_comp_tensorHom,
          Deterministic.discard_natural f, Deterministic.discard_natural g]
      · rw [copy_tensor, copy_tensor, ← Category.assoc,
          show (f ⊗ₘ g) ≫ (Δ[X₂] ⊗ₘ Δ[Y₂]) = (Δ[X₁] ⊗ₘ Δ[Y₁]) ≫ ((f ⊗ₘ f) ⊗ₘ (g ⊗ₘ g)) by
            rw [tensorHom_comp_tensorHom, Deterministic.copy_natural f,
              Deterministic.copy_natural g, ← tensorHom_comp_tensorHom],
          Category.assoc, tensorμ_natural, Category.assoc]

private lemma associator_deterministic {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] (X Y Z : C) : Deterministic (α_ X Y Z).hom := by
  refine deterministic_mk (α_ X Y Z).hom ?_ ?_
  · rw [discard_tensor, discard_tensor, discard_tensor, discard_tensor]
    have hL : (ε[X] ⊗ₘ ((ε[Y] ⊗ₘ ε[Z]) ≫ (λ_ (𝟙_ C)).hom)) =
        (ε[X] ⊗ₘ (ε[Y] ⊗ₘ ε[Z])) ≫ (𝟙 (𝟙_ C) ⊗ₘ (λ_ (𝟙_ C)).hom) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    have hR : (((ε[X] ⊗ₘ ε[Y]) ≫ (λ_ (𝟙_ C)).hom) ⊗ₘ ε[Z]) =
        ((ε[X] ⊗ₘ ε[Y]) ⊗ₘ ε[Z]) ≫ ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (𝟙_ C)) := by
      rw [tensorHom_comp_tensorHom, Category.comp_id]
    rw [hL, hR, ← Category.assoc, ← associator_naturality_assoc]
    simp only [Category.assoc]; congr 1; monoidal
  · rw [copy_tensor, copy_tensor, copy_tensor, copy_tensor]
    have hL : (Δ[X] ⊗ₘ ((Δ[Y] ⊗ₘ Δ[Z]) ≫ tensorμ Y Y Z Z)) =
        (Δ[X] ⊗ₘ (Δ[Y] ⊗ₘ Δ[Z])) ≫ ((X ⊗ X) ◁ tensorμ Y Y Z Z) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    have hR : (((Δ[X] ⊗ₘ Δ[Y]) ≫ tensorμ X X Y Y) ⊗ₘ Δ[Z]) =
        ((Δ[X] ⊗ₘ Δ[Y]) ⊗ₘ Δ[Z]) ≫ (tensorμ X X Y Y ▷ (Z ⊗ Z)) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hL, hR, ← Category.assoc, ← associator_naturality_assoc]
    simp only [Category.assoc]; congr 1
    exact (tensor_associativity X X Y Y Z Z).symm

instance instIsStableUnderAssociatorDeterministicMorphismProperty :
    (deterministicMorphismProperty C).IsStableUnderAssociator where
  associator_hom_mem X Y Z :=
    (deterministicMorphismProperty_iff (α_ X Y Z).hom).mpr (associator_deterministic X Y Z)
  associator_inv_mem X Y Z := by
    rw [deterministicMorphismProperty_iff]
    have _ : Deterministic (α_ X Y Z).hom := associator_deterministic X Y Z
    exact deterministic_iso_inv (α_ X Y Z)

private lemma leftUnitor_deterministic {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] (X : C) : Deterministic (λ_ X).hom := by
  refine deterministic_mk (λ_ X).hom ?_ ?_
  · rw [discard_tensor, discard_unit, id_tensorHom, leftUnitor_naturality]
  · rw [copy_tensor, copy_unit]
    have h1 : ((λ_ (𝟙_ C)).inv ⊗ₘ Δ[X]) ≫ tensorμ (𝟙_ C) (𝟙_ C) X X ≫
        ((λ_ X).hom ⊗ₘ (λ_ X).hom) = (𝟙_ C ◁ Δ[X]) ≫ (λ_ (X ⊗ X)).hom := by
      rw [show tensorμ (𝟙_ C) (𝟙_ C) X X ≫ ((λ_ X).hom ⊗ₘ (λ_ X).hom) =
          ((λ_ (𝟙_ C)).hom ⊗ₘ 𝟙 (X ⊗ X)) ≫ (λ_ (X ⊗ X)).hom by
        rw [tensorμ, braiding_tensorUnit_left, tensorHom_def, tensorHom_id]; monoidal]
      slice_lhs 1 2 => rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id, id_tensorHom]
    rw [Category.assoc, h1, leftUnitor_naturality]

private lemma rightUnitor_deterministic {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] (X : C) : Deterministic (ρ_ X).hom := by
  refine deterministic_mk (ρ_ X).hom ?_ ?_
  · rw [discard_tensor, discard_unit, tensorHom_id, unitors_equal, rightUnitor_naturality]
  · rw [copy_tensor, copy_unit]
    have h1 : (Δ[X] ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ X X (𝟙_ C) (𝟙_ C) ≫
        ((ρ_ X).hom ⊗ₘ (ρ_ X).hom) = (Δ[X] ▷ 𝟙_ C) ≫ (ρ_ (X ⊗ X)).hom := by
      rw [show tensorμ X X (𝟙_ C) (𝟙_ C) ≫ ((ρ_ X).hom ⊗ₘ (ρ_ X).hom) =
          (𝟙 (X ⊗ X) ⊗ₘ (λ_ (𝟙_ C)).hom) ≫ (ρ_ (X ⊗ X)).hom by
        rw [tensorμ, braiding_tensorUnit_right, tensorHom_def, id_tensorHom]; monoidal]
      slice_lhs 1 2 => rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, Category.comp_id, tensorHom_id]
    rw [Category.assoc, h1, rightUnitor_naturality]

instance instIsStableUnderUnitorDeterministicMorphismProperty :
    (deterministicMorphismProperty C).IsStableUnderUnitor where
  leftUnitor_hom_mem X :=
    (deterministicMorphismProperty_iff (λ_ X).hom).mpr (leftUnitor_deterministic X)
  leftUnitor_inv_mem X := by
    rw [deterministicMorphismProperty_iff]
    have _ : Deterministic (λ_ X).hom := leftUnitor_deterministic X
    exact deterministic_iso_inv (λ_ X)
  rightUnitor_hom_mem X :=
    (deterministicMorphismProperty_iff (ρ_ X).hom).mpr (rightUnitor_deterministic X)
  rightUnitor_inv_mem X := by
    rw [deterministicMorphismProperty_iff]
    have _ : Deterministic (ρ_ X).hom := rightUnitor_deterministic X
    exact deterministic_iso_inv (ρ_ X)

instance instIsMonoidalStableDeterministicMorphismProperty :
    (deterministicMorphismProperty C).IsMonoidalStable where

private lemma braiding_deterministic {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] (X Y : C) : Deterministic (β_ X Y).hom := by
  refine deterministic_mk (β_ X Y).hom ?_ ?_
  · rw [discard_tensor, discard_tensor, ← Category.assoc, ← braiding_naturality, Category.assoc]
    simp [← unitors_equal]
  · rw [copy_tensor, copy_tensor, Category.assoc, ← Category.assoc (β_ X Y).hom,
      ← braiding_naturality, Category.assoc]
    congr 1
    simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding Y X, tensorHom_def]

instance instIsStableUnderBraidingDeterministicMorphismProperty :
    (deterministicMorphismProperty C).IsStableUnderBraiding where
  braiding_hom_mem X Y :=
    (deterministicMorphismProperty_iff (β_ X Y).hom).mpr (braiding_deterministic X Y)
  braiding_inv_mem X Y := by
    rw [deterministicMorphismProperty_iff]
    have _ : Deterministic (β_ X Y).hom := braiding_deterministic X Y
    exact deterministic_iso_inv (β_ X Y)

instance instIsStableUnderComonoidDeterministicMorphismProperty (X : C) :
    (deterministicMorphismProperty C).IsStableUnderComonoid X where
  counit_mem := (deterministicMorphismProperty_iff ε[X]).mpr <| deterministic_mk ε[X]
    (by rw [discard_unit, Category.comp_id])
    (by rw [copy_unit, counit_comul_hom])
  comul_mem := (deterministicMorphismProperty_iff Δ[X]).mpr <| deterministic_mk Δ[X]
    (by rw [discard_tensor, ← Category.assoc, counit_comul_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id])
    (by
      rw [copy_tensor]
      have h1 : Δ[X] ≫ (Δ[X] ⊗ₘ Δ[X]) ≫ (α_ X X (X ⊗ X)).hom =
          Δ[X] ≫ (X ◁ (Δ[X] ≫ (X ◁ Δ[X]))) := by
        rw [tensorHom_def]
        slice_lhs 3 4 => rw [associator_naturality_right]
        slice_lhs 1 3 => rw [← comul_assoc]
        rw [whiskerLeft_comp, Category.assoc]
      dsimp only [tensorμ]
      slice_lhs 1 3 => rw [h1]
      slice_lhs 2 5 => rw [← whiskerLeft_comp, ← whiskerLeft_comp, ← whiskerLeft_comp,
        show (Δ[X] ≫ (X ◁ Δ[X])) ≫ (α_ X X X).inv ≫ ((β_ X X).hom ▷ X) ≫ (α_ X X X).hom =
            Δ[X] ≫ (X ◁ Δ[X]) by
          rw [Category.assoc]
          slice_lhs 1 3 => rw [← comul_assoc_flip]
          slice_lhs 2 3 => rw [← comp_whiskerRight, IsCommComonObj.comul_comm]
          exact (comul_assoc X).symm]
      slice_lhs 1 2 => rw [← h1]
      simp)

private lemma copy_tensor_proj_id {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
    [CopyDiscardCategory.{v} C] (X Y : C) :
    @ComonObj.comul C _ _ (X ⊗ Y) (CopyDiscardCategory.comonObj (X ⊗ Y)) ≫
      ((X ◁ ε[Y] ≫ (ρ_ X).hom) ⊗ₘ (ε[X] ▷ Y ≫ (λ_ Y).hom)) = 𝟙 (X ⊗ Y) := by
  rw [copy_tensor, Category.assoc,
    show ((X ◁ ε[Y] ≫ (ρ_ X).hom) ⊗ₘ (ε[X] ▷ Y ≫ (λ_ Y).hom)) =
      ((𝟙 X ⊗ₘ ε[Y]) ⊗ₘ (ε[X] ⊗ₘ 𝟙 Y)) ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) by
      rw [tensorHom_comp_tensorHom, id_tensorHom, tensorHom_id]]
  slice_lhs 2 3 => rw [← tensorμ_natural]
  slice_lhs 1 2 => rw [tensorHom_comp_tensorHom, comul_counit_hom, counit_comul_hom,
    Category.id_comp, Category.id_comp]
  dsimp only [tensorμ]
  rw [braiding_tensorUnit_left, tensorHom_def]
  monoidal

/-- The wide subcategory of deterministic morphisms in any copy-discard category is a Cartesian
monoidal category, with terminal unit `𝟙_ C`, projections induced by discarding, and pairing induced
by copying. -/
@[expose, instance_reducible]
noncomputable def cartesianMonoidalCategoryDeterministicSubcategory :
    CartesianMonoidalCategory (WideSubcategory (deterministicMorphismProperty C)) :=
  let P := deterministicMorphismProperty C
  let hTerm : Limits.IsTerminal (𝟙_ (WideSubcategory P)) :=
    Limits.IsTerminal.ofUniqueHom (fun X ↦ ε[X]) fun X f ↦
      WideSubcategory.hom_ext P
        (by
          have hf : Deterministic f.hom := (deterministicMorphismProperty_iff f.hom).mp f.property
          simpa [discard_unit] using hf.hom_counit)
  { isTerminalTensorUnit := hTerm
    fst := fun X Y ↦ X ◁ hTerm.from Y ≫ (ρ_ X).hom
    snd := fun X Y ↦ hTerm.from X ▷ Y ≫ (λ_ Y).hom
    fst_def := fun _ _ ↦ rfl
    snd_def := fun _ _ ↦ rfl
    tensorProductIsBinaryProduct := fun X Y ↦
      Limits.BinaryFan.IsLimit.mk _ (fun {T} f g ↦ Δ[T] ≫ (f ⊗ₘ g))
        (fun {T} f g ↦ WideSubcategory.hom_ext P <| by
          have hg : g.hom ≫ ε[Y.obj] = ε[T.obj] :=
            ((deterministicMorphismProperty_iff g.hom).mp g.property).hom_counit
          have hL : ((Δ[T] ≫ (f ⊗ₘ g)) ≫ (Limits.BinaryFan.mk
              (X ◁ hTerm.from Y ≫ (ρ_ X).hom) (hTerm.from X ▷ Y ≫ (λ_ Y).hom)).fst).hom =
              (Δ[T.obj] ≫ (f.hom ⊗ₘ g.hom)) ≫ (X.obj ◁ ε[Y.obj] ≫ (ρ_ X.obj).hom) := rfl
          rw [hL, Category.assoc, ← Category.assoc (f.hom ⊗ₘ g.hom), ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.comp_id, hg, ← Category.assoc, comul_counit_hom,
            Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (fun {T} f g ↦ WideSubcategory.hom_ext P <| by
          have hf : f.hom ≫ ε[X.obj] = ε[T.obj] :=
            ((deterministicMorphismProperty_iff f.hom).mp f.property).hom_counit
          have hL : ((Δ[T] ≫ (f ⊗ₘ g)) ≫ (Limits.BinaryFan.mk
              (X ◁ hTerm.from Y ≫ (ρ_ X).hom) (hTerm.from X ▷ Y ≫ (λ_ Y).hom)).snd).hom =
              (Δ[T.obj] ≫ (f.hom ⊗ₘ g.hom)) ≫ (ε[X.obj] ▷ Y.obj ≫ (λ_ Y.obj).hom) := rfl
          rw [hL, Category.assoc, ← Category.assoc (f.hom ⊗ₘ g.hom), ← tensorHom_id,
            tensorHom_comp_tensorHom, Category.comp_id, hf, ← Category.assoc, counit_comul_hom,
            Category.assoc, Iso.inv_hom_id, Category.comp_id])
        (fun {T} f g m h₁ h₂ ↦ WideSubcategory.hom_ext P <| by
          let m0 : T.obj ⟶ X.obj ⊗ Y.obj := m.hom
          let f0 : T.obj ⟶ X.obj := f.hom
          let g0 : T.obj ⟶ Y.obj := g.hom
          have hm₁ : m0 ≫ (X.obj ◁ ε[Y.obj] ≫ (ρ_ X.obj).hom) = f0 := congr_arg (·.hom) h₁
          have hm₂ : m0 ≫ (ε[X.obj] ▷ Y.obj ≫ (λ_ Y.obj).hom) = g0 := congr_arg (·.hom) h₂
          have hcomul : m0 ≫ @ComonObj.comul C _ _ (X.obj ⊗ Y.obj)
              (CopyDiscardCategory.comonObj (X.obj ⊗ Y.obj)) = Δ[T.obj] ≫ (m0 ⊗ₘ m0) :=
            ((deterministicMorphismProperty_iff m0).mp m.property).hom_comul
          change m0 = Δ[T.obj] ≫ (f0 ⊗ₘ g0)
          calc m0
            _ = m0 ≫ 𝟙 (X.obj ⊗ Y.obj) := (Category.comp_id m0).symm
            _ = m0 ≫ (@ComonObj.comul C _ _ (X.obj ⊗ Y.obj)
                  (CopyDiscardCategory.comonObj (X.obj ⊗ Y.obj)) ≫
                ((X.obj ◁ ε[Y.obj] ≫ (ρ_ X.obj).hom) ⊗ₘ
                  (ε[X.obj] ▷ Y.obj ≫ (λ_ Y.obj).hom))) := by
              rw [copy_tensor_proj_id]
            _ = (Δ[T.obj] ≫ (m0 ⊗ₘ m0)) ≫
                ((X.obj ◁ ε[Y.obj] ≫ (ρ_ X.obj).hom) ⊗ₘ
                  (ε[X.obj] ▷ Y.obj ≫ (λ_ Y.obj).hom)) := by
              rw [← Category.assoc, hcomul]
            _ = Δ[T.obj] ≫ (f0 ⊗ₘ g0) := by
              rw [Category.assoc, tensorHom_comp_tensorHom, hm₁, hm₂]) }

end MorphismProperty

variable (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]

/-- The wide subcategory `C_det` of deterministic morphisms in a Markov category `C`. -/
abbrev DeterministicSubcategory :=
  WideSubcategory (deterministicMorphismProperty C)

/-- The faithful inclusion functor `J : C_det ⥤ C`. -/
abbrev detInclusion : DeterministicSubcategory C ⥤ C :=
  wideSubcategoryInclusion (deterministicMorphismProperty C)

variable [RepresentableMarkovCategory C]

/-- The distribution functor `P : C ⥤ C_det` sending `X ↦ PX` and `f ↦ Pf`. -/
@[expose, simps, implicit_reducible]
def distFunctor : C ⥤ DeterministicSubcategory C where
  obj X := ⟨distObj X⟩
  map f := ⟨distMap f, (deterministicMorphismProperty_iff (distMap f)).mpr inferInstance⟩
  map_id X := by ext; exact distMap_id X
  map_comp f g := by ext; exact distMap_comp f g

/-- The adjunction `detInclusion C ⊣ distFunctor C` (`J : C_det ⥤ C ⊣ P : C ⥤ C_det`) with unit
`dirac` and counit `samp`. -/
@[expose, simps! unit_app counit_app]
def detInclAdjunction : detInclusion C ⊣ distFunctor C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A X ↦
        { toFun := fun f ↦
            ⟨detLift (A := A.obj) f,
              (deterministicMorphismProperty_iff _).mpr (RepresentableMarkovCategory.det_detLift f)⟩
          invFun := fun g ↦ (detInclusion C).map g ≫ samp X
          left_inv := fun f ↦ detLift_samp f
          right_inv := fun g ↦ (detInclusion C).map_injective <| by
            let _ : Deterministic g.hom := (deterministicMorphismProperty_iff g.hom).mp g.property
            change detLift (g.hom ≫ samp X) = g.hom
            exact (detLift_unique g.hom rfl).symm }
      homEquiv_naturality_left_symm := fun k g ↦
        Category.assoc ((detInclusion C).map k) ((detInclusion C).map g) (samp _)
      homEquiv_naturality_right := fun f h ↦
        (detInclusion C).map_injective (detLift_comp_distMap f h).symm }

/-- The distribution monad `P_det = J ⋙ P` on `DeterministicSubcategory C` induced by
`detInclAdjunction C`, with unit `dirac` and multiplication `P(samp_X)`. -/
@[expose, implicit_reducible]
def distMonad : Monad (DeterministicSubcategory C) where
  toFunctor := detInclusion C ⋙ distFunctor C
  η := (detInclAdjunction C).unit
  μ := Functor.whiskerRight (Functor.whiskerLeft (detInclusion C) (detInclAdjunction C).counit)
    (distFunctor C)
  assoc := ((detInclAdjunction C).toMonad).assoc
  left_unit := ((detInclAdjunction C).toMonad).left_unit
  right_unit := ((detInclAdjunction C).toMonad).right_unit

/-- `distMonad C` is definitionally equal to `(detInclAdjunction C).toMonad`. -/
theorem distMonad_eq_toMonad : distMonad C = (detInclAdjunction C).toMonad := rfl

variable {C}

@[simp]
theorem distMonad_obj (X : DeterministicSubcategory C) :
    (distMonad C).obj X = ⟨distObj ((detInclusion C).obj X)⟩ := rfl

@[simp]
theorem distMonad_map_map {X Y : DeterministicSubcategory C} (f : X ⟶ Y) :
    (detInclusion C).map ((distMonad C).map f) = distMap ((detInclusion C).map f) := rfl

@[simp]
theorem distMonad_η_app_map (X : DeterministicSubcategory C) :
    (detInclusion C).map ((distMonad C).η.app X) = dirac X.obj := by
  change (detInclusion C).map ((detInclAdjunction C).unit.app X) = dirac X.obj
  rw [detInclAdjunction_unit_app]
  change detLift (𝟙 ((detInclusion C).obj X)) = dirac X.obj
  exact (dirac_def X.obj).symm

@[simp]
theorem distMonad_μ_app_map (X : DeterministicSubcategory C) :
    (detInclusion C).map ((distMonad C).μ.app X) = distMap (samp X.obj) := by
  change (detInclusion C).map ((distFunctor C).map ((detInclAdjunction C).counit.app
    ((detInclusion C).obj X))) = distMap (samp X.obj)
  rw [detInclAdjunction_counit_app]
  change distMap (𝟙 (distObj X.obj) ≫ samp X.obj) = distMap (samp X.obj)
  rw [Category.id_comp]

variable (C)

/-- Canonical equivalence `Kleisli (distMonad C) ≌ C` identifying a representable Markov category
with the Kleisli category of its distribution monad on `C_det`. -/
@[expose, simps!]
def kleisliDistEquiv : Kleisli (distMonad C) ≌ C where
  functor :=
    { obj := fun X ↦ X.of.obj
      map := fun {_} {Y} f ↦ f.of.hom ≫ samp Y.of.obj
      map_id := fun X ↦ by
        have hη : (detInclusion C).map (𝟙 X : X ⟶ X).of = dirac X.of.obj :=
          distMonad_η_app_map X.of
        exact (congr_arg (· ≫ samp X.of.obj) hη).trans (dirac_samp X.of.obj)
      map_comp := fun {X} {Y} {Z} f g ↦ by
        have hm : (f ≫ g).of.hom = f.of.hom ≫ distMap g.of.hom ≫ distMap (samp Z.of.obj) := by
          change (detInclusion C).map (f.of ≫ (distMonad C).map g.of ≫ (distMonad C).μ.app Z.of) = _
          rw [Functor.map_comp, Functor.map_comp, distMonad_map_map, distMonad_μ_app_map]
          rfl
        change (f ≫ g).of.hom ≫ samp Z.of.obj =
          (f.of.hom ≫ samp Y.of.obj) ≫ g.of.hom ≫ samp Z.of.obj
        rw [hm]
        let f0 : X.of.obj ⟶ distObj Y.of.obj := f.of.hom
        let g0 : Y.of.obj ⟶ distObj Z.of.obj := g.of.hom
        change (f0 ≫ distMap g0 ≫ distMap (samp Z.of.obj)) ≫ samp Z.of.obj =
          (f0 ≫ samp Y.of.obj) ≫ g0 ≫ samp Z.of.obj
        rw [Category.assoc, Category.assoc, distMap_samp, ← Category.assoc (distMap g0),
          distMap_samp, Category.assoc, Category.assoc] }
  inverse :=
    { obj := fun X ↦ Kleisli.mk (distMonad C) ⟨X⟩
      map := fun {X} {Y} f ↦
        ⟨⟨detLift (A := X) (X := Y) f,
          (deterministicMorphismProperty_iff _).mpr (RepresentableMarkovCategory.det_detLift f)⟩⟩
      map_id := fun X ↦
        Kleisli.Hom.ext <| WideSubcategory.hom_ext (deterministicMorphismProperty C) <|
          (dirac_def X).symm.trans (distMonad_η_app_map (C := C) ⟨X⟩).symm
      map_comp := fun {X} {Y} {Z} f g ↦
        Kleisli.Hom.ext <| WideSubcategory.hom_ext (deterministicMorphismProperty C) <| by
          let df : (⟨X⟩ : DeterministicSubcategory C) ⟶ (distMonad C).obj ⟨Y⟩ :=
            ⟨detLift f,
              (deterministicMorphismProperty_iff _).mpr (RepresentableMarkovCategory.det_detLift f)⟩
          let dg : (⟨Y⟩ : DeterministicSubcategory C) ⟶ (distMonad C).obj ⟨Z⟩ :=
            ⟨detLift g,
              (deterministicMorphismProperty_iff _).mpr (RepresentableMarkovCategory.det_detLift g)⟩
          have hm : (df ≫ (distMonad C).map dg ≫ (distMonad C).μ.app ⟨Z⟩).hom =
              detLift f ≫ distMap (detLift g) ≫ distMap (samp Z) := by
            change (detInclusion C).map (df ≫ (distMonad C).map dg ≫ (distMonad C).μ.app ⟨Z⟩) = _
            rw [Functor.map_comp, Functor.map_comp, distMonad_map_map, distMonad_μ_app_map]
            rfl
          change detLift (f ≫ g) = (df ≫ (distMonad C).map dg ≫ (distMonad C).μ.app ⟨Z⟩).hom
          rw [hm, ← distMap_comp, detLift_samp, detLift_comp_distMap] }
  unitIso := NatIso.ofComponents
    (fun X ↦
      let dX : X.of ⟶ (distMonad C).obj X.of :=
        ⟨dirac X.of.obj, (deterministicMorphismProperty_iff _).mpr (instDeterministicDirac _)⟩
      have hdX : (dX ≫ (distMonad C).map dX ≫ (distMonad C).μ.app X.of).hom =
          ((distMonad C).η.app X.of).hom := by
        change (detInclusion C).map (dX ≫ (distMonad C).map dX ≫ (distMonad C).μ.app X.of) =
          (detInclusion C).map ((distMonad C).η.app X.of)
        rw [Functor.map_comp, Functor.map_comp, distMonad_map_map, distMonad_η_app_map,
          distMonad_μ_app_map]
        change dirac X.of.obj ≫ distMap (dirac X.of.obj) ≫ distMap (samp X.of.obj) = dirac X.of.obj
        rw [← distMap_comp, dirac_samp, distMap_id, Category.comp_id]
      { hom := ⟨dX⟩
        inv := ⟨dX⟩
        hom_inv_id :=
          Kleisli.Hom.ext (WideSubcategory.hom_ext (deterministicMorphismProperty C) hdX)
        inv_hom_id :=
          Kleisli.Hom.ext (WideSubcategory.hom_ext (deterministicMorphismProperty C) hdX) })
    (fun {X} {Y} f ↦
      Kleisli.Hom.ext <| WideSubcategory.hom_ext (deterministicMorphismProperty C) <| by
        let f0 : X.of.obj ⟶ distObj Y.of.obj := f.of.hom
        let _ : Deterministic f0 := (deterministicMorphismProperty_iff f0).mp f.of.property
        let dX : X.of ⟶ (distMonad C).obj ⟨X.of.obj⟩ :=
          ⟨dirac X.of.obj, (deterministicMorphismProperty_iff _).mpr (instDeterministicDirac _)⟩
        let dY : Y.of ⟶ (distMonad C).obj ⟨Y.of.obj⟩ :=
          ⟨dirac Y.of.obj, (deterministicMorphismProperty_iff _).mpr (instDeterministicDirac _)⟩
        let lf : (⟨X.of.obj⟩ : DeterministicSubcategory C) ⟶ (distMonad C).obj ⟨Y.of.obj⟩ :=
          ⟨detLift (f0 ≫ samp Y.of.obj),
            (deterministicMorphismProperty_iff _).mpr
              (RepresentableMarkovCategory.det_detLift _)⟩
        have hL : (f.of ≫ (distMonad C).map dY ≫ (distMonad C).μ.app ⟨Y.of.obj⟩).hom =
            f0 ≫ distMap (dirac Y.of.obj) ≫ distMap (samp Y.of.obj) := by
          change (detInclusion C).map (f.of ≫ (distMonad C).map dY ≫
            (distMonad C).μ.app ⟨Y.of.obj⟩) = _
          rw [Functor.map_comp, Functor.map_comp, distMonad_map_map, distMonad_μ_app_map]
          rfl
        have hR : (dX ≫ (distMonad C).map lf ≫ (distMonad C).μ.app ⟨Y.of.obj⟩).hom =
            dirac X.of.obj ≫ distMap (detLift (f0 ≫ samp Y.of.obj)) ≫ distMap (samp Y.of.obj) := by
          change (detInclusion C).map (dX ≫ (distMonad C).map lf ≫
            (distMonad C).μ.app ⟨Y.of.obj⟩) = _
          rw [Functor.map_comp, Functor.map_comp, distMonad_map_map, distMonad_μ_app_map]
          rfl
        change (f.of ≫ (distMonad C).map dY ≫ (distMonad C).μ.app ⟨Y.of.obj⟩).hom =
          (dX ≫ (distMonad C).map lf ≫ (distMonad C).μ.app ⟨Y.of.obj⟩).hom
        rw [hL, hR, ← distMap_comp, dirac_samp, distMap_id, Category.comp_id, ← distMap_comp,
          detLift_samp, dirac_distMap]
        exact detLift_unique f0 rfl)
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) (fun {X} {Y} f ↦ by
    change (detLift f ≫ samp Y) ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp, detLift_samp])
  functor_unitIso_comp := fun X ↦ by
    change (dirac X.of.obj ≫ samp X.of.obj) ≫ 𝟙 X.of.obj = 𝟙 X.of.obj
    rw [dirac_samp, Category.id_comp]

end AdjunctionAndKleisli

/-! ### 3. Strongly representable Markov categories -/

section StronglyRepresentable

/-- A representable Markov category `C` is **strongly representable** if every morphism
`f : A ⟶ X ⊗ Y` admits a unique morphism `condDist f : A ⟶ X ⊗ distObj Y` (`f^⋄`) that is
deterministic given `X` and composes with `𝟙 X ⊗ₘ samp Y` to `f`. -/
class StronglyRepresentableMarkovCategory (C : Type u) [Category.{v} C] [MonoidalCategory.{v} C]
    [MarkovCategory.{v} C] extends RepresentableMarkovCategory C where
  /-- The universal conditional-distribution morphism `f^⋄ : A ⟶ X ⊗ PY`. -/
  condDist {A X Y : C} (f : A ⟶ X ⊗ Y) : A ⟶ X ⊗ distObj Y
  /-- `condDist f` is deterministic given `X`. -/
  isDeterministicGiven_condDist {A X Y : C} (f : A ⟶ X ⊗ Y) :
    IsDeterministicGiven (condDist f)
  /-- Sampling the `PY` output of `condDist f` recovers `f`. -/
  condDist_comp_samp {A X Y : C} (f : A ⟶ X ⊗ Y) :
    condDist f ≫ (𝟙 X ⊗ₘ samp Y) = f
  /-- Uniqueness of `condDist f` among morphisms `A ⟶ X ⊗ PY` deterministic given `X`. -/
  condDist_unique {A X Y : C} {f : A ⟶ X ⊗ Y} (g : A ⟶ X ⊗ distObj Y)
    (hg_det : IsDeterministicGiven g) (hg_samp : g ≫ (𝟙 X ⊗ₘ samp Y) = f) :
    g = condDist f

attribute [reassoc] StronglyRepresentableMarkovCategory.condDist_comp_samp

export StronglyRepresentableMarkovCategory
  (condDist isDeterministicGiven_condDist condDist_comp_samp condDist_unique)

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C] [MarkovCategory.{v} C]
  [StronglyRepresentableMarkovCategory C]

@[reassoc (attr := simp)]
theorem condDist_comp_whiskerLeft_samp {A X Y : C} (f : A ⟶ X ⊗ Y) :
    condDist f ≫ (X ◁ samp Y) = f := by
  rw [← id_tensorHom, condDist_comp_samp]

@[simp]
theorem marginalFst_condDist {A X Y : C} (f : A ⟶ X ⊗ Y) :
    marginalFst (condDist f) = marginalFst f := by
  have h := congr_arg marginalFst (condDist_comp_samp f)
  rwa [marginalFst_comp_tensorHom, Category.comp_id] at h

/-- Every strongly representable Markov category has conditionals: if `c : X ⊗ A ⟶ PY` is a
conditional of `condDist f`, then `c ≫ samp Y : X ⊗ A ⟶ Y` is a conditional of `f`. -/
theorem hasConditionals_of_stronglyRepresentable : HasConditionals C where
  exists_isConditional {A X Y} f := by
    obtain ⟨c, hc, -⟩ := isDeterministicGiven_condDist f
    refine ⟨c ≫ samp Y, ?_⟩
    rw [isConditional_iff, ← marginalFst_condDist f, whiskerLeft_comp, ← Category.assoc,
      (isConditional_iff (condDist f) c).mp hc, ← id_tensorHom, condDist_comp_samp]

instance (priority := 100) instHasConditionalsOfStronglyRepresentable : HasConditionals C :=
  hasConditionals_of_stronglyRepresentable

/-- **Sampling cancellation**: in a strongly representable Markov category, two morphisms
`g₁, g₂ : A ⟶ X ⊗ distObj Y` that are both deterministic given `X` and agree after `𝟙 X ⊗ₘ samp Y`
are equal. -/
theorem eq_of_isDeterministicGiven_comp_samp {A X Y : C} {g₁ g₂ : A ⟶ X ⊗ distObj Y}
    (hg₁ : IsDeterministicGiven g₁) (hg₂ : IsDeterministicGiven g₂)
    (h : g₁ ≫ (𝟙 X ⊗ₘ samp Y) = g₂ ≫ (𝟙 X ⊗ₘ samp Y)) : g₁ = g₂ :=
  (condDist_unique g₁ hg₁ rfl).trans (condDist_unique g₂ hg₂ h.symm).symm

end StronglyRepresentable

/-! ### 4. Cartesian representability witness -/

section Cartesian

/-- Every braided Cartesian monoidal category, equipped with its canonical Cartesian Markov
category structure, is a representable Markov category with `distObj X = X` and `samp X = 𝟙 X`. -/
@[expose, instance_reducible]
def representableMarkovCategoryOfCartesian (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] :
    let _ := markovCategoryOfCartesian C
    RepresentableMarkovCategory C :=
  let _ := markovCategoryOfCartesian C
  { distObj := fun X ↦ X
    samp := fun X ↦ 𝟙 X
    detLift := fun f ↦ f
    det_detLift := fun f ↦ CartesianCopyDiscard.instDeterministic f
    detLift_samp := fun f ↦ Category.comp_id f
    detLift_unique := fun g _ hg ↦ by simpa using hg }

/-- Every braided Cartesian monoidal category, equipped with its canonical Cartesian Markov
category structure, is a strongly representable Markov category with `condDist f = f`. -/
@[expose, instance_reducible]
def stronglyRepresentableMarkovCategoryOfCartesian (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory.{v} C] [BraidedCategory C] :
    let _ := markovCategoryOfCartesian C
    StronglyRepresentableMarkovCategory C :=
  let _ := markovCategoryOfCartesian C
  let _ := representableMarkovCategoryOfCartesian C
  { condDist := fun f ↦ f
    isDeterministicGiven_condDist := fun f ↦ isDeterministicGiven_of_cartesian C f
    condDist_comp_samp := fun f ↦ by
      change f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = f
      simp
    condDist_unique := fun g _ hg_samp ↦ by
      change g ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _ at hg_samp
      simpa using hg_samp }

end Cartesian

end PaperLib.CategoryTheory.MarkovCategory
