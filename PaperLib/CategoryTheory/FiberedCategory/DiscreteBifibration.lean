module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Profunctor.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.ULift

import Mathlib.CategoryTheory.Types.Basic

/-!
# Two-Sided Discrete Fibrations and Profunctors

Bénabou's theory of two-sided discrete fibrations and the equivalence of categories between
profunctors `Profunctor.{max u₁ u₂ w} C D` and two-sided discrete fibrations
`TwoSidedDiscreteFibration.{w} C D` (Bénabou 2000; Loregian--Riehl 2020):

1. **Two-sided discrete fibration spans (`CategoryTheory.IsTwoSidedDiscreteFibration`)**: unique
   `right`-vertical left-lifts, unique `left`-vertical right-lifts, and canonical factorization,
   yielding chosen lifts, joint faithfulness, discrete fibers (`Fiber`), covariant/contravariant
   transport (`pushLeft`, `pullRight`), interchange, and the induced profunctor `toProfunctor`.
2. **Category of sections (`CategoryTheory.Profunctor.Sections`)**: elements `(c, d, x ∈ P(c, d))`,
   projections `leftProj`/`rightProj`, `IsTwoSidedDiscreteFibration` instance, `map`, `liftSpan`,
   and `functor_ext`.
3. **Equivalence of categories (`CategoryTheory.TwoSidedDiscreteFibration`)**: bundled category
   with strict projection-commuting functors, `ofProfunctor`, `toProfunctor`, `unitIso`,
   `counitIso`, and `equivProfunctor`.
4. **Examples and independence results**: arrow-category realization `ofId`, nontriviality over
   `ULift (Fin 2)`, non-uniqueness on `Type u`, and a five-object poset showing independence of
   the factorization axiom from both unique-lifting axioms.

## Main declarations

* `CategoryTheory.IsTwoSidedDiscreteFibration`, `isTwoSidedDiscreteFibration_iff`,
  `IsTwoSidedDiscreteFibration.of_exists_unique`, `leftLiftObj`, `leftLiftHom`, `rightLiftObj`,
  `rightLiftHom`, `leftLiftObj_map_eq_rightLiftObj_map`, `leftLiftHom_comp_rightLiftHom`,
  `hom_ext_of_map_eq`, `Fiber`, `pushLeft`, `pullRight`, `pushLeft_pullRight`, `toProfunctor`.
* `CategoryTheory.Profunctor.Sections`, `leftProj`, `rightProj`,
  `instIsTwoSidedDiscreteFibration`, `map`, `liftSpan`, `functor_ext`.
* `CategoryTheory.TwoSidedDiscreteFibration`, `Hom`, `Hom.ext_obj`, `ofProfunctor`,
  `toProfunctor`, `unitIso`, `counitIso`, `equivProfunctor`, `ofId`, `exists_nontrivial_ofId`.
* `CategoryTheory.IsTwoSidedDiscreteFibration.not_of_const_type`,
  `CategoryTheory.IsTwoSidedDiscreteFibration.exists_uniqueLifts_not_isTwoSidedDiscreteFibration`.

## References

* James Hefford, Aleks Kissinger, *On the Pre- and Promonoidal Structure of Spacetime*,
  arXiv:2206.09678 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

open Opposite TypeCat

universe w v₁ v₂ vₑ u₁ u₂ uₑ

section Predicate

variable {E : Type uₑ} [Category.{vₑ} E]
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- A span `C ⟵[left] E ⟶[right] D` is a *two-sided discrete fibration* if every `C`-arrow out of
`left.obj e` has a unique `right`-vertical lift out of `e`, every `D`-arrow into `right.obj e'`
has a unique `left`-vertical lift into `e'`, and every `φ : e ⟶ e'` factors as a `right`-vertical
lift of `left.map φ` followed by a `left`-vertical lift of `right.map φ`. -/
class IsTwoSidedDiscreteFibration (left : E ⥤ C) (right : E ⥤ D) : Prop where
  /-- Unique `right`-vertical lift of every arrow `left.obj e ⟶ c'`. -/
  existsUnique_leftLift :
    ∀ ⦃e : E⦄ ⦃c' : C⦄ (f : left.obj e ⟶ c'),
      ∃! l : Σ e' : E, (e ⟶ e'),
        left.IsHomLift f l.2 ∧ right.IsHomLift (𝟙 (right.obj e)) l.2
  /-- Unique `left`-vertical lift of every arrow `d ⟶ right.obj e'`. -/
  existsUnique_rightLift :
    ∀ ⦃e' : E⦄ ⦃d : D⦄ (g : d ⟶ right.obj e'),
      ∃! l : Σ e : E, (e ⟶ e'),
        right.IsHomLift g l.2 ∧ left.IsHomLift (𝟙 (left.obj e')) l.2
  /-- Factorization of every arrow `φ : e ⟶ e'` through a left-lift and a right-lift. -/
  exists_factorization :
    ∀ ⦃e e' : E⦄ (φ : e ⟶ e'),
      ∃ (m : E) (φL : e ⟶ m) (φR : m ⟶ e'),
        left.IsHomLift (left.map φ) φL ∧ right.IsHomLift (𝟙 (right.obj e)) φL ∧
        right.IsHomLift (right.map φ) φR ∧ left.IsHomLift (𝟙 (left.obj e')) φR ∧
        φL ≫ φR = φ

/-- Unfolded characterization of `IsTwoSidedDiscreteFibration`. -/
lemma isTwoSidedDiscreteFibration_iff (left : E ⥤ C) (right : E ⥤ D) :
    IsTwoSidedDiscreteFibration left right ↔
      (∀ ⦃e : E⦄ ⦃c' : C⦄ (f : left.obj e ⟶ c'),
        ∃! l : Σ e' : E, (e ⟶ e'),
          left.IsHomLift f l.2 ∧ right.IsHomLift (𝟙 (right.obj e)) l.2) ∧
      (∀ ⦃e' : E⦄ ⦃d : D⦄ (g : d ⟶ right.obj e'),
        ∃! l : Σ e : E, (e ⟶ e'),
          right.IsHomLift g l.2 ∧ left.IsHomLift (𝟙 (left.obj e')) l.2) ∧
      (∀ ⦃e e' : E⦄ (φ : e ⟶ e'),
        ∃ (m : E) (φL : e ⟶ m) (φR : m ⟶ e'),
          left.IsHomLift (left.map φ) φL ∧ right.IsHomLift (𝟙 (right.obj e)) φL ∧
          right.IsHomLift (right.map φ) φR ∧ left.IsHomLift (𝟙 (left.obj e')) φR ∧
          φL ≫ φR = φ) where
  mp h := ⟨h.existsUnique_leftLift, h.existsUnique_rightLift, h.exists_factorization⟩
  mpr h := ⟨h.1, h.2.1, h.2.2⟩

private lemma sigma_out_eq_iff {e e₁ e₂ : E} {φ₁ : e ⟶ e₁} {φ₂ : e ⟶ e₂} :
    (⟨e₁, φ₁⟩ : Σ z : E, (e ⟶ z)) = ⟨e₂, φ₂⟩ ↔ ∃ he : e₁ = e₂, φ₁ ≫ eqToHom he = φ₂ where
  mp := by rintro ⟨⟩; exact ⟨rfl, Category.comp_id _⟩
  mpr := by rintro ⟨rfl, hφ⟩; simp only [eqToHom_refl, Category.comp_id] at hφ; subst hφ; rfl

private lemma sigma_in_eq_iff {e' e₁ e₂ : E} {ψ₁ : e₁ ⟶ e'} {ψ₂ : e₂ ⟶ e'} :
    (⟨e₁, ψ₁⟩ : Σ z : E, (z ⟶ e')) = ⟨e₂, ψ₂⟩ ↔ ∃ he : e₁ = e₂, ψ₁ = eqToHom he ≫ ψ₂ where
  mp := by rintro ⟨⟩; exact ⟨rfl, (Category.id_comp _).symm⟩
  mpr := by rintro ⟨rfl, hψ⟩; simp only [eqToHom_refl, Category.id_comp] at hψ; subst hψ; rfl

private lemma isHomLift_comp_codomain_eq (p : E ⥤ C) {x y z : E} {R S T : C}
    (u : R ⟶ S) (v : S ⟶ T) (hy : p.obj y = S) (φ : x ⟶ y) (ψ : y ⟶ z)
    [p.IsHomLift u φ] [p.IsHomLift (eqToHom hy ≫ v) ψ] : p.IsHomLift (u ≫ v) (φ ≫ ψ) := by
  subst hy; rw [eqToHom_refl, Category.id_comp] at *; exact IsHomLift.comp p u v φ ψ

private lemma isHomLift_comp_domain_eq (p : E ⥤ D) {x y z : E} {R S T : D}
    (u : R ⟶ S) (v : S ⟶ T) (hy : p.obj y = S) (φ : x ⟶ y) (ψ : y ⟶ z)
    [p.IsHomLift (u ≫ eqToHom hy.symm) φ] [p.IsHomLift v ψ] : p.IsHomLift (u ≫ v) (φ ≫ ψ) := by
  subst hy; rw [eqToHom_refl, Category.comp_id] at *; exact IsHomLift.comp p u v φ ψ

private lemma isHomLift_id_comp_of_codomain_eq (p : E ⥤ D) {x y z : E} {S : D}
    (hy : p.obj y = S) (φ : x ⟶ y) (ψ : y ⟶ z)
    [p.IsHomLift (𝟙 S) φ] [p.IsHomLift (𝟙 (p.obj y)) ψ] : p.IsHomLift (𝟙 S) (φ ≫ ψ) := by
  subst hy; exact IsHomLift.comp_of_lift_id p (p.obj y) φ ψ

private lemma isHomLift_id_comp_of_domain_eq (p : E ⥤ C) {x y z : E} {S : C}
    (hy : p.obj y = S) (φ : x ⟶ y) (ψ : y ⟶ z)
    [p.IsHomLift (𝟙 (p.obj y)) φ] [p.IsHomLift (𝟙 S) ψ] : p.IsHomLift (𝟙 S) (φ ≫ ψ) := by
  subst hy; exact IsHomLift.comp_of_lift_id p (p.obj y) φ ψ

namespace IsTwoSidedDiscreteFibration

/-- Construct `IsTwoSidedDiscreteFibration` from existence, uniqueness up to `eqToHom`, and
factorization. -/
theorem of_exists_unique {left : E ⥤ C} {right : E ⥤ D}
    (h_left_ex : ∀ ⦃e : E⦄ ⦃c' : C⦄ (f : left.obj e ⟶ c'),
      ∃ (e' : E) (φ : e ⟶ e'), left.IsHomLift f φ ∧ right.IsHomLift (𝟙 (right.obj e)) φ)
    (h_left_uniq : ∀ ⦃e e₁ e₂ : E⦄ ⦃c' : C⦄ (f : left.obj e ⟶ c') (φ₁ : e ⟶ e₁) (φ₂ : e ⟶ e₂),
      left.IsHomLift f φ₁ → right.IsHomLift (𝟙 (right.obj e)) φ₁ →
      left.IsHomLift f φ₂ → right.IsHomLift (𝟙 (right.obj e)) φ₂ →
      ∃ he : e₁ = e₂, φ₁ ≫ eqToHom he = φ₂)
    (h_right_ex : ∀ ⦃e' : E⦄ ⦃d : D⦄ (g : d ⟶ right.obj e'),
      ∃ (e : E) (ψ : e ⟶ e'), right.IsHomLift g ψ ∧ left.IsHomLift (𝟙 (left.obj e')) ψ)
    (h_right_uniq : ∀ ⦃e' e₁ e₂ : E⦄ ⦃d : D⦄ (g : d ⟶ right.obj e') (ψ₁ : e₁ ⟶ e') (ψ₂ : e₂ ⟶ e'),
      right.IsHomLift g ψ₁ → left.IsHomLift (𝟙 (left.obj e')) ψ₁ →
      right.IsHomLift g ψ₂ → left.IsHomLift (𝟙 (left.obj e')) ψ₂ →
      ∃ he : e₁ = e₂, ψ₁ = eqToHom he ≫ ψ₂)
    (h_fac : ∀ ⦃e e' : E⦄ (φ : e ⟶ e'),
      ∃ (m : E) (φL : e ⟶ m) (φR : m ⟶ e'),
        left.IsHomLift (left.map φ) φL ∧ right.IsHomLift (𝟙 (right.obj e)) φL ∧
        right.IsHomLift (right.map φ) φR ∧ left.IsHomLift (𝟙 (left.obj e')) φR ∧
        φL ≫ φR = φ) :
    IsTwoSidedDiscreteFibration left right where
  existsUnique_leftLift _ _ f := by
    obtain ⟨e', φ, hL, hR⟩ := h_left_ex f
    exact ⟨⟨e', φ⟩, ⟨hL, hR⟩, fun ⟨_, _⟩ ⟨hL₁, hR₁⟩ ↦
      sigma_out_eq_iff.mpr (h_left_uniq f _ φ hL₁ hR₁ hL hR)⟩
  existsUnique_rightLift _ _ g := by
    obtain ⟨e, ψ, hR, hL⟩ := h_right_ex g
    exact ⟨⟨e, ψ⟩, ⟨hR, hL⟩, fun ⟨_, _⟩ ⟨hR₁, hL₁⟩ ↦
      sigma_in_eq_iff.mpr (h_right_uniq g _ ψ hR₁ hL₁ hR hL)⟩
  exists_factorization := h_fac

section ChosenLifts

variable (left : E ⥤ C) (right : E ⥤ D) [IsTwoSidedDiscreteFibration left right]

/-- Chosen codomain of the unique `right`-vertical lift of `f : left.obj e ⟶ c'` out of `e`. -/
noncomputable def leftLiftObj {c' : C} (e : E) (f : left.obj e ⟶ c') : E :=
  (Classical.choose (existsUnique_leftLift (left := left) (right := right) f)).1

/-- Definitional expansion of `leftLiftObj`. -/
lemma leftLiftObj_def {c' : C} (e : E) (f : left.obj e ⟶ c') :
    leftLiftObj left right e f =
      (Classical.choose (existsUnique_leftLift (left := left) (right := right) f)).1 := rfl

/-- Chosen `right`-vertical lift `e ⟶ leftLiftObj left right e f` of `f : left.obj e ⟶ c'`. -/
noncomputable def leftLiftHom {c' : C} (e : E) (f : left.obj e ⟶ c') :
    e ⟶ leftLiftObj left right e f :=
  (Classical.choose (existsUnique_leftLift (left := left) (right := right) f)).2

/-- Definitional expansion of `leftLiftHom`. -/
lemma leftLiftHom_def {c' : C} (e : E) (f : left.obj e ⟶ c') :
    leftLiftHom left right e f =
      (Classical.choose (existsUnique_leftLift (left := left) (right := right) f)).2 := rfl

/-- The chosen left-lift morphism lifts `f` along `left`. -/
instance instIsHomLiftLeftLiftHomLeft {c' : C} (e : E) (f : left.obj e ⟶ c') :
    left.IsHomLift f (leftLiftHom left right e f) :=
  (Classical.choose_spec (existsUnique_leftLift (left := left) (right := right) f)).1.1

/-- The chosen left-lift morphism is `right`-vertical. -/
instance instIsHomLiftLeftLiftHomRight {c' : C} (e : E) (f : left.obj e ⟶ c') :
    right.IsHomLift (𝟙 (right.obj e)) (leftLiftHom left right e f) :=
  (Classical.choose_spec (existsUnique_leftLift (left := left) (right := right) f)).1.2

@[simp, grind =] lemma leftLiftObj_left {c' : C} (e : E) (f : left.obj e ⟶ c') :
    left.obj (leftLiftObj left right e f) = c' :=
  IsHomLift.codomain_eq left f (leftLiftHom left right e f)

@[simp, grind =] lemma leftLiftObj_right {c' : C} (e : E) (f : left.obj e ⟶ c') :
    right.obj (leftLiftObj left right e f) = right.obj e :=
  IsHomLift.codomain_eq right (𝟙 (right.obj e)) (leftLiftHom left right e f)

/-- Any `right`-vertical lift `(e', φ)` of `f` agrees in `Σ z, e ⟶ z` with the chosen lift. -/
lemma sigma_eq_leftLift {e e' : E} {c' : C} (f : left.obj e ⟶ c') (φ : e ⟶ e')
    [left.IsHomLift f φ] [right.IsHomLift (𝟙 (right.obj e)) φ] :
    (⟨e', φ⟩ : Σ z : E, (e ⟶ z)) = ⟨leftLiftObj left right e f, leftLiftHom left right e f⟩ :=
  (Classical.choose_spec (existsUnique_leftLift (left := left) (right := right) f)).2
    ⟨e', φ⟩ ⟨inferInstance, inferInstance⟩

/-- Any `right`-vertical lift `φ : e ⟶ e'` of `f` has codomain `leftLiftObj left right e f`. -/
lemma eq_leftLiftObj_of_isHomLift {e e' : E} {c' : C} (f : left.obj e ⟶ c') (φ : e ⟶ e')
    [left.IsHomLift f φ] [right.IsHomLift (𝟙 (right.obj e)) φ] : e' = leftLiftObj left right e f :=
  congrArg Sigma.fst (sigma_eq_leftLift left right f φ)

/-- Any `right`-vertical lift `φ : e ⟶ e'` of `f` agrees with `leftLiftHom` up to `eqToHom`. -/
lemma eq_leftLiftHom_of_isHomLift {e e' : E} {c' : C} (f : left.obj e ⟶ c') (φ : e ⟶ e')
    [left.IsHomLift f φ] [right.IsHomLift (𝟙 (right.obj e)) φ] :
    φ ≫ eqToHom (eq_leftLiftObj_of_isHomLift left right f φ) = leftLiftHom left right e f :=
  (sigma_out_eq_iff.mp (sigma_eq_leftLift left right f φ)).2

@[simp, grind =] lemma leftLiftObj_id (e : E) : leftLiftObj left right e (𝟙 (left.obj e)) = e :=
  (eq_leftLiftObj_of_isHomLift left right (𝟙 (left.obj e)) (𝟙 e)).symm

/-- Lifting `𝟙 (left.obj e)` yields `eqToHom (leftLiftObj_id ...).symm`. -/
lemma leftLiftHom_id (e : E) :
    leftLiftHom left right e (𝟙 (left.obj e)) = eqToHom (leftLiftObj_id left right e).symm := by
  simpa using (eq_leftLiftHom_of_isHomLift left right (𝟙 (left.obj e)) (𝟙 e)).symm

/-- Covariant functoriality of `leftLiftObj` on a composite `f ≫ f'`. -/
lemma leftLiftObj_comp {c' c'' : C} (e : E) (f : left.obj e ⟶ c') (f' : c' ⟶ c'') :
    leftLiftObj left right e (f ≫ f') =
      leftLiftObj left right (leftLiftObj left right e f)
        (eqToHom (leftLiftObj_left left right e f) ≫ f') := by
  let φ₁ := leftLiftHom left right e f
  let φ₂ := leftLiftHom left right _ (eqToHom (leftLiftObj_left left right e f) ≫ f')
  have := isHomLift_comp_codomain_eq left f f' (leftLiftObj_left left right e f) φ₁ φ₂
  have := isHomLift_id_comp_of_codomain_eq right (leftLiftObj_right left right e f) φ₁ φ₂
  exact (eq_leftLiftObj_of_isHomLift left right (f ≫ f') (φ₁ ≫ φ₂)).symm

private lemma leftLiftObj_congr {e₁ e₂ : E} {c' : C} (he : e₁ = e₂)
    {f₁ : left.obj e₁ ⟶ c'} {f₂ : left.obj e₂ ⟶ c'}
    (hf : f₁ = eqToHom (congrArg left.obj he) ≫ f₂) :
    leftLiftObj left right e₁ f₁ = leftLiftObj left right e₂ f₂ := by
  subst he; simp only [eqToHom_refl, Category.id_comp] at hf; subst hf; rfl

/-- Chosen domain of the unique `left`-vertical lift of `g : d ⟶ right.obj e'` into `e'`. -/
noncomputable def rightLiftObj {d : D} (e' : E) (g : d ⟶ right.obj e') : E :=
  (Classical.choose (existsUnique_rightLift (left := left) (right := right) g)).1

/-- Definitional expansion of `rightLiftObj`. -/
lemma rightLiftObj_def {d : D} (e' : E) (g : d ⟶ right.obj e') :
    rightLiftObj left right e' g =
      (Classical.choose (existsUnique_rightLift (left := left) (right := right) g)).1 := rfl

/-- Chosen `left`-vertical lift `rightLiftObj left right e' g ⟶ e'` of `g : d ⟶ right.obj e'`. -/
noncomputable def rightLiftHom {d : D} (e' : E) (g : d ⟶ right.obj e') :
    rightLiftObj left right e' g ⟶ e' :=
  (Classical.choose (existsUnique_rightLift (left := left) (right := right) g)).2

/-- Definitional expansion of `rightLiftHom`. -/
lemma rightLiftHom_def {d : D} (e' : E) (g : d ⟶ right.obj e') :
    rightLiftHom left right e' g =
      (Classical.choose (existsUnique_rightLift (left := left) (right := right) g)).2 := rfl

/-- The chosen right-lift morphism lifts `g` along `right`. -/
instance instIsHomLiftRightLiftHomRight {d : D} (e' : E) (g : d ⟶ right.obj e') :
    right.IsHomLift g (rightLiftHom left right e' g) :=
  (Classical.choose_spec (existsUnique_rightLift (left := left) (right := right) g)).1.1

/-- The chosen right-lift morphism is `left`-vertical. -/
instance instIsHomLiftRightLiftHomLeft {d : D} (e' : E) (g : d ⟶ right.obj e') :
    left.IsHomLift (𝟙 (left.obj e')) (rightLiftHom left right e' g) :=
  (Classical.choose_spec (existsUnique_rightLift (left := left) (right := right) g)).1.2

@[simp, grind =] lemma rightLiftObj_right {d : D} (e' : E) (g : d ⟶ right.obj e') :
    right.obj (rightLiftObj left right e' g) = d :=
  IsHomLift.domain_eq right g (rightLiftHom left right e' g)

@[simp, grind =] lemma rightLiftObj_left {d : D} (e' : E) (g : d ⟶ right.obj e') :
    left.obj (rightLiftObj left right e' g) = left.obj e' :=
  IsHomLift.domain_eq left (𝟙 (left.obj e')) (rightLiftHom left right e' g)

/-- Any `left`-vertical lift `(e, ψ)` of `g` agrees in `Σ z, z ⟶ e'` with the chosen lift. -/
lemma sigma_eq_rightLift {e e' : E} {d : D} (g : d ⟶ right.obj e') (ψ : e ⟶ e')
    [right.IsHomLift g ψ] [left.IsHomLift (𝟙 (left.obj e')) ψ] :
    (⟨e, ψ⟩ : Σ z : E, (z ⟶ e')) = ⟨rightLiftObj left right e' g, rightLiftHom left right e' g⟩ :=
  (Classical.choose_spec (existsUnique_rightLift (left := left) (right := right) g)).2
    ⟨e, ψ⟩ ⟨inferInstance, inferInstance⟩

/-- Any `left`-vertical lift `ψ : e ⟶ e'` of `g` has domain `rightLiftObj left right e' g`. -/
lemma eq_rightLiftObj_of_isHomLift {e e' : E} {d : D} (g : d ⟶ right.obj e') (ψ : e ⟶ e')
    [right.IsHomLift g ψ] [left.IsHomLift (𝟙 (left.obj e')) ψ] : e = rightLiftObj left right e' g :=
  congrArg Sigma.fst (sigma_eq_rightLift left right g ψ)

/-- Any `left`-vertical lift `ψ : e ⟶ e'` of `g` agrees with `rightLiftHom` up to `eqToHom`. -/
lemma eq_rightLiftHom_of_isHomLift {e e' : E} {d : D} (g : d ⟶ right.obj e') (ψ : e ⟶ e')
    [right.IsHomLift g ψ] [left.IsHomLift (𝟙 (left.obj e')) ψ] :
    ψ = eqToHom (eq_rightLiftObj_of_isHomLift left right g ψ) ≫ rightLiftHom left right e' g :=
  (sigma_in_eq_iff.mp (sigma_eq_rightLift left right g ψ)).2

@[simp, grind =] lemma rightLiftObj_id (e' : E) :
    rightLiftObj left right e' (𝟙 (right.obj e')) = e' :=
  (eq_rightLiftObj_of_isHomLift left right (𝟙 (right.obj e')) (𝟙 e')).symm

/-- Lifting `𝟙 (right.obj e')` yields `eqToHom (rightLiftObj_id ...)`. -/
lemma rightLiftHom_id (e' : E) :
    rightLiftHom left right e' (𝟙 (right.obj e')) = eqToHom (rightLiftObj_id left right e') := by
  have h := eq_rightLiftHom_of_isHomLift left right (𝟙 (right.obj e')) (𝟙 e')
  rw [← cancel_epi (eqToHom (rightLiftObj_id left right e').symm)]; simpa using h.symm

/-- Contravariant functoriality of `rightLiftObj` on a composite `g ≫ g'`. -/
lemma rightLiftObj_comp {d d' : D} (e' : E) (g : d ⟶ d') (g' : d' ⟶ right.obj e') :
    rightLiftObj left right e' (g ≫ g') =
      rightLiftObj left right (rightLiftObj left right e' g')
        (g ≫ eqToHom (rightLiftObj_right left right e' g').symm) := by
  let ψ₂ := rightLiftHom left right e' g'
  let ψ₁ := rightLiftHom left right _ (g ≫ eqToHom (rightLiftObj_right left right e' g').symm)
  have := isHomLift_comp_domain_eq right g g' (rightLiftObj_right left right e' g') ψ₁ ψ₂
  have := isHomLift_id_comp_of_domain_eq left (rightLiftObj_left left right e' g') ψ₁ ψ₂
  exact (eq_rightLiftObj_of_isHomLift left right (g ≫ g') (ψ₁ ≫ ψ₂)).symm

private lemma rightLiftObj_congr {e₁ e₂ : E} {d : D} (he : e₁ = e₂)
    {g₁ : d ⟶ right.obj e₁} {g₂ : d ⟶ right.obj e₂}
    (hg : g₁ = g₂ ≫ eqToHom (congrArg right.obj he).symm) :
    rightLiftObj left right e₁ g₁ = rightLiftObj left right e₂ g₂ := by
  subst he; simp only [eqToHom_refl, Category.comp_id] at hg; subst hg; rfl

/-- For every `φ : e ⟶ e'`, the codomain of the unique left-lift of `left.map φ` equals the
domain of the unique right-lift of `right.map φ`. -/
theorem leftLiftObj_map_eq_rightLiftObj_map {e e' : E} (φ : e ⟶ e') :
    leftLiftObj left right e (left.map φ) = rightLiftObj left right e' (right.map φ) := by
  obtain ⟨_, φL, φR, hLL, hLR, hRR, hRL, _⟩ :=
    exists_factorization (left := left) (right := right) φ
  exact (eq_leftLiftObj_of_isHomLift left right (left.map φ) φL).symm.trans
    (eq_rightLiftObj_of_isHomLift left right (right.map φ) φR)

/-- Canonical factorization of `φ : e ⟶ e'` as the chosen left-lift of `left.map φ` followed by
the chosen right-lift of `right.map φ`. -/
theorem leftLiftHom_comp_rightLiftHom {e e' : E} (φ : e ⟶ e') :
    leftLiftHom left right e (left.map φ) ≫
      eqToHom (leftLiftObj_map_eq_rightLiftObj_map left right φ) ≫
      rightLiftHom left right e' (right.map φ) = φ := by
  obtain ⟨_, φL, φR, hLL, hLR, hRR, hRL, hcomp⟩ :=
    exists_factorization (left := left) (right := right) φ
  rw [← eq_leftLiftHom_of_isHomLift left right (left.map φ) φL, Category.assoc, eqToHom_trans_assoc,
    ← eq_rightLiftHom_of_isHomLift left right (right.map φ) φR, hcomp]

/-- The projections `(left, right)` of a two-sided discrete fibration are jointly faithful. -/
theorem hom_ext_of_map_eq {e e' : E} {φ₁ φ₂ : e ⟶ e'}
    (hL : left.map φ₁ = left.map φ₂) (hR : right.map φ₁ = right.map φ₂) : φ₁ = φ₂ := by
  have hcongr : ∀ {f₁ f₂ : left.obj e ⟶ left.obj e'} {g₁ g₂ : right.obj e ⟶ right.obj e'}
      (_ : f₁ = f₂) (_ : g₁ = g₂)
      (hm₁ : leftLiftObj left right e f₁ = rightLiftObj left right e' g₁)
      (hm₂ : leftLiftObj left right e f₂ = rightLiftObj left right e' g₂),
      leftLiftHom left right e f₁ ≫ eqToHom hm₁ ≫ rightLiftHom left right e' g₁ =
      leftLiftHom left right e f₂ ≫ eqToHom hm₂ ≫ rightLiftHom left right e' g₂ := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  exact (leftLiftHom_comp_rightLiftHom left right φ₁).symm.trans
    ((hcongr hL hR _ _).trans (leftLiftHom_comp_rightLiftHom left right φ₂))

/-- Two parallel morphisms lifting the same left and right base morphisms are equal. -/
theorem hom_ext_of_isHomLift {e e' : E} {c c' : C} {d d' : D}
    (f : c ⟶ c') (g : d ⟶ d') (φ₁ φ₂ : e ⟶ e')
    [left.IsHomLift f φ₁] [left.IsHomLift f φ₂]
    [right.IsHomLift g φ₁] [right.IsHomLift g φ₂] : φ₁ = φ₂ :=
  hom_ext_of_map_eq left right
    ((IsHomLift.fac' left f φ₁).trans (IsHomLift.fac' left f φ₂).symm)
    ((IsHomLift.fac' right g φ₁).trans (IsHomLift.fac' right g φ₂).symm)

end ChosenLifts

section FiberProfunctor

/-- The fiber of a span `C ⟵[left] E ⟶[right] D` over `(c, d)`. -/
@[ext] structure Fiber (left : E ⥤ C) (right : E ⥤ D) (c : C) (d : D) : Type uₑ where
  /-- Underlying object in `E`. -/
  obj : E
  /-- Strict projection to `c` along `left`. -/
  left_eq : left.obj obj = c
  /-- Strict projection to `d` along `right`. -/
  right_eq : right.obj obj = d

variable (left : E ⥤ C) (right : E ⥤ D) [IsTwoSidedDiscreteFibration left right]

/-- Covariant left transport on fibers via unique `right`-vertical left-lifting. -/
noncomputable def pushLeft {c c' : C} {d : D} (f : c ⟶ c') (x : Fiber left right c d) :
    Fiber left right c' d where
  obj := leftLiftObj left right x.obj (eqToHom x.left_eq ≫ f)
  left_eq := leftLiftObj_left left right x.obj (eqToHom x.left_eq ≫ f)
  right_eq := (leftLiftObj_right left right x.obj (eqToHom x.left_eq ≫ f)).trans x.right_eq

@[simp] lemma pushLeft_obj {c c' : C} {d : D} (f : c ⟶ c') (x : Fiber left right c d) :
    (pushLeft left right f x).obj = leftLiftObj left right x.obj (eqToHom x.left_eq ≫ f) := rfl

@[simp] lemma pushLeft_id {c : C} {d : D} (x : Fiber left right c d) :
    pushLeft left right (𝟙 c) x = x := by rcases x with ⟨e, rfl, rfl⟩; ext; simp

/-- Covariant functoriality of `pushLeft` under composition in `C`. -/
lemma pushLeft_comp {c c' c'' : C} {d : D} (f : c ⟶ c') (f' : c' ⟶ c'')
    (x : Fiber left right c d) :
    pushLeft left right (f ≫ f') x = pushLeft left right f' (pushLeft left right f x) := by
  rcases x with ⟨e, rfl, rfl⟩; ext; dsimp only [pushLeft]
  have h0 : eqToHom (rfl : left.obj e = left.obj e) ≫ (f ≫ f') = f ≫ f' := by simp
  rw [h0, leftLiftObj_comp left right e f f']
  exact leftLiftObj_congr left right (by simp) (eqToHom_trans_assoc _ _ f').symm

/-- Contravariant right transport on fibers via unique `left`-vertical right-lifting. -/
noncomputable def pullRight {c : C} {d d' : D} (g : d ⟶ d') (x : Fiber left right c d') :
    Fiber left right c d where
  obj := rightLiftObj left right x.obj (g ≫ eqToHom x.right_eq.symm)
  left_eq := (rightLiftObj_left left right x.obj (g ≫ eqToHom x.right_eq.symm)).trans x.left_eq
  right_eq := rightLiftObj_right left right x.obj (g ≫ eqToHom x.right_eq.symm)

@[simp] lemma pullRight_obj {c : C} {d d' : D} (g : d ⟶ d') (x : Fiber left right c d') :
    (pullRight left right g x).obj =
      rightLiftObj left right x.obj (g ≫ eqToHom x.right_eq.symm) := rfl

@[simp] lemma pullRight_id {c : C} {d : D} (x : Fiber left right c d) :
    pullRight left right (𝟙 d) x = x := by rcases x with ⟨e, rfl, rfl⟩; ext; simp

/-- Contravariant functoriality of `pullRight` under composition in `D`. -/
lemma pullRight_comp {c : C} {d d' d'' : D} (g : d ⟶ d') (g' : d' ⟶ d'')
    (x : Fiber left right c d'') :
    pullRight left right (g ≫ g') x = pullRight left right g (pullRight left right g' x) := by
  rcases x with ⟨e', rfl, rfl⟩; ext; dsimp only [pullRight]
  have h0 : (g ≫ g') ≫ eqToHom (rfl : right.obj e' = right.obj e').symm = g ≫ g' := by simp
  rw [h0, rightLiftObj_comp left right e' g g']
  exact rightLiftObj_congr left right (by simp)
    (by rw [Category.assoc]; exact congrArg (g ≫ ·) (eqToHom_trans _ _).symm)

/-- Interchange law between `pushLeft` and `pullRight` in a two-sided discrete fibration. -/
theorem pushLeft_pullRight {c c' : C} {d d' : D} (f : c ⟶ c') (g : d ⟶ d')
    (x : Fiber left right c d') :
    pushLeft left right f (pullRight left right g x) =
      pullRight left right g (pushLeft left right f x) := by
  rcases x with ⟨e', rfl, rfl⟩; ext; dsimp only [pushLeft, pullRight]
  let e₁ := rightLiftObj left right e' g; let ψ₁ : e₁ ⟶ e' := rightLiftHom left right e' g
  let e₃ := leftLiftObj left right e' f; let φ₃ : e' ⟶ e₃ := leftLiftHom left right e' f
  let θ : e₁ ⟶ e₃ := ψ₁ ≫ φ₃
  have hθL : left.IsHomLift f θ := IsHomLift.comp_lift_id_left left f φ₃ ψ₁
  have hθR : right.IsHomLift g θ := IsHomLift.comp_lift_id_right right g ψ₁ φ₃
  obtain ⟨m, φL, φR, hLL, hLR, hRR, hRL, _⟩ :=
    exists_factorization (left := left) (right := right) θ
  have h1L := rightLiftObj_left left right e' g; have h3L := leftLiftObj_left left right e' f
  have h1R := rightLiftObj_right left right e' g; have h3R := leftLiftObj_right left right e' f
  have : left.IsHomLift (eqToHom h1L ≫ f) φL := by
    rw [IsHomLift.fac' left f θ, ← Category.assoc] at hLL
    exact (IsHomLift.lift_comp_eqToHom_iff left (eqToHom h1L ≫ f) φL h3L.symm).mp hLL
  have : right.IsHomLift (g ≫ eqToHom h3R.symm) φR := by
    rw [IsHomLift.fac' right g θ] at hRR
    exact (IsHomLift.lift_eqToHom_comp_iff right (g ≫ eqToHom h3R.symm) φR h1R).mp hRR
  have hmid : leftLiftObj left right e₁ (eqToHom h1L ≫ f) =
      rightLiftObj left right e₃ (g ≫ eqToHom h3R.symm) :=
    (eq_leftLiftObj_of_isHomLift left right (eqToHom h1L ≫ f) φL).symm.trans
      (eq_rightLiftObj_of_isHomLift left right (g ≫ eqToHom h3R.symm) φR)
  exact (leftLiftObj_congr left right (by simp [e₁]) (eqToHom_trans_assoc _ _ f).symm).trans
    (hmid.trans (rightLiftObj_congr left right (by simp [e₃])
      (by rw [Category.assoc]; exact congrArg (g ≫ ·) (eqToHom_trans _ _).symm)))

/-- The profunctor `C ⥤ Dᵒᵖ ⥤ Type uₑ` associated to a two-sided discrete fibration
`C ⟵[left] E ⟶[right] D`. -/
noncomputable def toProfunctor : Profunctor.{uₑ} C D where
  obj c :=
    { obj := fun d ↦ Fiber left right c d.unop
      map := fun g ↦ ↾pullRight left right g.unop
      map_id := fun _ ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ pullRight_id left right x))
      map_comp := fun g g' ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
        pullRight_comp left right g'.unop g.unop x)) }
  map f :=
    { app := fun _ ↦ ↾pushLeft left right f
      naturality := fun _ _ g ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
        pushLeft_pullRight left right f g.unop x)) }
  map_id _ := NatTrans.ext (funext fun _ ↦
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ pushLeft_id left right x)))
  map_comp f f' := NatTrans.ext (funext fun _ ↦
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ pushLeft_comp left right f f' x)))

@[simp] lemma toProfunctor_obj_obj (c : C) (d : Dᵒᵖ) :
    ((toProfunctor left right).obj c).obj d = Fiber left right c d.unop := rfl

lemma toProfunctor_obj_map {c : C} {d d' : Dᵒᵖ} (g : d ⟶ d')
    (x : Fiber left right c d.unop) :
    ((toProfunctor left right).obj c).map g x = pullRight left right g.unop x := rfl

lemma toProfunctor_map_app {c c' : C} (f : c ⟶ c') (d : Dᵒᵖ)
    (x : Fiber left right c d.unop) :
    ((toProfunctor left right).map f).app d x = pushLeft left right f x := rfl

end FiberProfunctor

end IsTwoSidedDiscreteFibration

end Predicate

section SectionsCategory

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

namespace Profunctor

/-- Category of sections (elements) of `P : Profunctor.{w} C D`, with objects `(c, d, x)` where
`x : (P.obj c).obj (op d)`. -/
structure Sections (P : Profunctor.{w} C D) : Type (max u₁ u₂ w) where
  /-- Left base object in `C`. -/
  left : C
  /-- Right base object in `D`. -/
  right : D
  /-- Element of the fiber `P(left, right)`. -/
  elem : (P.obj left).obj (op right)

namespace Sections

/-- A morphism `(c, d, x) ⟶ (c', d', x')` in `Sections P` consists of arrows `f : c ⟶ c'` and
`g : d ⟶ d'` satisfying `P(f, 1)(x) = P(1, g)(x')`. -/
structure Hom {P : Profunctor.{w} C D} (x y : Sections P) : Type (max v₁ v₂) where
  /-- Morphism component in `C`. -/
  left : x.left ⟶ y.left
  /-- Morphism component in `D`. -/
  right : x.right ⟶ y.right
  /-- Compatibility `P(left, 1)(x.elem) = P(1, right)(y.elem)`. -/
  comm : ((P.map left).app (op x.right)) x.elem = ((P.obj y.left).map right.op) y.elem

/-- Extensionality for `Sections.Hom`. -/
lemma Hom.ext {P : Profunctor.{w} C D} {x y : Sections P} {φ ψ : Hom x y}
    (hL : φ.left = ψ.left) (hR : φ.right = ψ.right) : φ = ψ := by
  cases φ; cases ψ; cases hL; cases hR; rfl

/-- Category structure on `Profunctor.Sections P`. -/
instance instCategory (P : Profunctor.{w} C D) : Category.{max v₁ v₂} (Sections P) where
  Hom := Hom
  id x := ⟨𝟙 x.left, 𝟙 x.right, by simp⟩
  comp {x y z} φ ψ :=
    { left := φ.left ≫ ψ.left
      right := φ.right ≫ ψ.right
      comm := by
        have hnat := ConcreteCategory.congr_hom ((P.map ψ.left).naturality φ.right.op) y.elem
        dsimp at hnat
        simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, op_comp]
        rw [φ.comm, hnat, ψ.comm] }
  id_comp φ := Hom.ext (Category.id_comp φ.left) (Category.id_comp φ.right)
  comp_id φ := Hom.ext (Category.comp_id φ.left) (Category.comp_id φ.right)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Extensionality for morphisms `φ ψ : x ⟶ y` in `Sections P`. -/
@[ext] lemma hom_ext {P : Profunctor.{w} C D} {x y : Sections P} {φ ψ : x ⟶ y}
    (hL : φ.left = ψ.left) (hR : φ.right = ψ.right) : φ = ψ := Hom.ext hL hR

@[simp] lemma id_left {P : Profunctor.{w} C D} (x : Sections P) :
    (𝟙 x : x ⟶ x).left = 𝟙 x.left := rfl

@[simp] lemma id_right {P : Profunctor.{w} C D} (x : Sections P) :
    (𝟙 x : x ⟶ x).right = 𝟙 x.right := rfl

@[simp] lemma comp_left {P : Profunctor.{w} C D} {x y z : Sections P} (φ : x ⟶ y) (ψ : y ⟶ z) :
    (φ ≫ ψ).left = φ.left ≫ ψ.left := rfl

@[simp] lemma comp_right {P : Profunctor.{w} C D} {x y z : Sections P} (φ : x ⟶ y) (ψ : y ⟶ z) :
    (φ ≫ ψ).right = φ.right ≫ ψ.right := rfl

/-- Left projection functor `Sections P ⥤ C`. -/
@[simps] def leftProj (P : Profunctor.{w} C D) : Sections P ⥤ C where
  obj x := x.left; map φ := φ.left

/-- Right projection functor `Sections P ⥤ D`. -/
@[simps] def rightProj (P : Profunctor.{w} C D) : Sections P ⥤ D where
  obj x := x.right; map φ := φ.right

/-- The span `(leftProj P, rightProj P)` of `Sections P` is a two-sided discrete fibration. -/
instance instIsTwoSidedDiscreteFibration (P : Profunctor.{w} C D) :
    IsTwoSidedDiscreteFibration (leftProj P) (rightProj P) := by
  apply IsTwoSidedDiscreteFibration.of_exists_unique
  · intro x c' f
    let φ : x ⟶ ⟨c', x.right, ((P.map f).app (op x.right)) x.elem⟩ := ⟨f, 𝟙 x.right, by simp; rfl⟩
    exact ⟨_, φ, Functor.IsHomLift.map φ, Functor.IsHomLift.map φ⟩
  · intro ⟨c, d, a⟩ ⟨c₁, d₁, a₁⟩ ⟨c₂, d₂, a₂⟩ c' f φ₁ φ₂ hL₁ hR₁ hL₂ hR₂
    rcases (@IsHomLift.codomain_eq _ _ _ _ (leftProj P) _ _ _ _ f φ₁ hL₁).symm with rfl
    rcases (@IsHomLift.codomain_eq _ _ _ _ (rightProj P) _ _ _ _ (𝟙 d) φ₁ hR₁).symm with rfl
    rcases (@IsHomLift.codomain_eq _ _ _ _ (leftProj P) _ _ _ _ f φ₂ hL₂).symm with rfl
    rcases (@IsHomLift.codomain_eq _ _ _ _ (rightProj P) _ _ _ _ (𝟙 d) φ₂ hR₂).symm with rfl
    have hφ₁L : φ₁.left = f := (@IsHomLift.eq_of_isHomLift _ _ _ _ (leftProj P) _ _ _ _ hL₁).symm
    have hφ₁R : φ₁.right = 𝟙 _ :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (rightProj P) _ _ _ _ hR₁).symm
    have hφ₂L : φ₂.left = f := (@IsHomLift.eq_of_isHomLift _ _ _ _ (leftProj P) _ _ _ _ hL₂).symm
    have hφ₂R : φ₂.right = 𝟙 _ :=
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (rightProj P) _ _ _ _ hR₂).symm
    have ha₁ := φ₁.comm.symm; rw [hφ₁L, hφ₁R] at ha₁; simp at ha₁
    have ha₂ := φ₂.comm.symm; rw [hφ₂L, hφ₂R] at ha₂; simp at ha₂
    rcases ha₁.trans ha₂.symm with rfl
    refine ⟨rfl, ?_⟩; rw [eqToHom_refl, Category.comp_id]
    exact hom_ext (hφ₁L.trans hφ₂L.symm) (hφ₁R.trans hφ₂R.symm)
  · intro y d g
    let ψ : ⟨y.left, d, ((P.obj y.left).map g.op) y.elem⟩ ⟶ y := ⟨𝟙 y.left, g, by simp; rfl⟩
    exact ⟨_, ψ, Functor.IsHomLift.map ψ, Functor.IsHomLift.map ψ⟩
  · intro ⟨c', d', b⟩ ⟨c₁, d₁, a₁⟩ ⟨c₂, d₂, a₂⟩ d g ψ₁ ψ₂ hR₁ hL₁ hR₂ hL₂
    rcases (@IsHomLift.domain_eq _ _ _ _ (rightProj P) _ _ _ _ g ψ₁ hR₁).symm with rfl
    rcases (@IsHomLift.domain_eq _ _ _ _ (leftProj P) _ _ _ _ (𝟙 c') ψ₁ hL₁).symm with rfl
    rcases (@IsHomLift.domain_eq _ _ _ _ (rightProj P) _ _ _ _ g ψ₂ hR₂).symm with rfl
    rcases (@IsHomLift.domain_eq _ _ _ _ (leftProj P) _ _ _ _ (𝟙 c') ψ₂ hL₂).symm with rfl
    have hψ₁R : ψ₁.right = g := (@IsHomLift.eq_of_isHomLift _ _ _ _ (rightProj P) _ _ _ _ hR₁).symm
    have hψ₁L : ψ₁.left = 𝟙 _ := (@IsHomLift.eq_of_isHomLift _ _ _ _ (leftProj P) _ _ _ _ hL₁).symm
    have hψ₂R : ψ₂.right = g := (@IsHomLift.eq_of_isHomLift _ _ _ _ (rightProj P) _ _ _ _ hR₂).symm
    have hψ₂L : ψ₂.left = 𝟙 _ := (@IsHomLift.eq_of_isHomLift _ _ _ _ (leftProj P) _ _ _ _ hL₂).symm
    have ha₁ := ψ₁.comm; rw [hψ₁L, hψ₁R] at ha₁; simp at ha₁
    have ha₂ := ψ₂.comm; rw [hψ₂L, hψ₂R] at ha₂; simp at ha₂
    rcases ha₁.trans ha₂.symm with rfl
    refine ⟨rfl, ?_⟩; rw [eqToHom_refl, Category.id_comp]
    exact hom_ext (hψ₁L.trans hψ₂L.symm) (hψ₁R.trans hψ₂R.symm)
  · intro x y φ
    let m : Sections P := ⟨y.left, x.right, ((P.map φ.left).app (op x.right)) x.elem⟩
    let φL : x ⟶ m := ⟨φ.left, 𝟙 x.right, by simp [m]⟩
    let φR : m ⟶ y := ⟨𝟙 y.left, φ.right, by simpa [m] using φ.comm⟩
    exact ⟨m, φL, φR, Functor.IsHomLift.map φL, Functor.IsHomLift.map φL,
      Functor.IsHomLift.map φR, Functor.IsHomLift.map φR,
      hom_ext (Category.comp_id φ.left) (Category.id_comp φ.right)⟩

@[simp] lemma leftLiftObj_eq (P : Profunctor.{w} C D) {c' : C} (x : Sections P)
    (f : (leftProj P).obj x ⟶ c') :
    IsTwoSidedDiscreteFibration.leftLiftObj (leftProj P) (rightProj P) x f =
      ⟨c', x.right, ((P.map f).app (op x.right)) x.elem⟩ := by
  let φ : x ⟶ ⟨c', x.right, ((P.map f).app (op x.right)) x.elem⟩ := ⟨f, 𝟙 x.right, by simp; rfl⟩
  have : (leftProj P).IsHomLift f φ := Functor.IsHomLift.map φ
  have : (rightProj P).IsHomLift (𝟙 ((rightProj P).obj x)) φ := Functor.IsHomLift.map φ
  exact (IsTwoSidedDiscreteFibration.eq_leftLiftObj_of_isHomLift
    (leftProj P) (rightProj P) f φ).symm

@[simp] lemma rightLiftObj_eq (P : Profunctor.{w} C D) {d : D} (y : Sections P)
    (g : d ⟶ (rightProj P).obj y) :
    IsTwoSidedDiscreteFibration.rightLiftObj (leftProj P) (rightProj P) y g =
      ⟨y.left, d, ((P.obj y.left).map g.op) y.elem⟩ := by
  let ψ : ⟨y.left, d, ((P.obj y.left).map g.op) y.elem⟩ ⟶ y := ⟨𝟙 y.left, g, by simp; rfl⟩
  have : (rightProj P).IsHomLift g ψ := Functor.IsHomLift.map ψ
  have : (leftProj P).IsHomLift (𝟙 ((leftProj P).obj y)) ψ := Functor.IsHomLift.map ψ
  exact (IsTwoSidedDiscreteFibration.eq_rightLiftObj_of_isHomLift
    (leftProj P) (rightProj P) g ψ).symm

@[simp] lemma pushLeft_sections (P : Profunctor.{w} C D) {c c' : C} {d : D} (f : c ⟶ c')
    (x : (P.obj c).obj (op d)) :
    IsTwoSidedDiscreteFibration.pushLeft (leftProj P) (rightProj P) f ⟨⟨c, d, x⟩, rfl, rfl⟩ =
      ⟨⟨c', d, ((P.map f).app (op d)) x⟩, rfl, rfl⟩ := by
  apply IsTwoSidedDiscreteFibration.Fiber.ext
  rw [IsTwoSidedDiscreteFibration.pushLeft_obj, leftLiftObj_eq]
  change (⟨c', d, ((P.map (eqToHom rfl ≫ f)).app (op d)) x⟩ : Sections P) = _
  rw [eqToHom_refl, Category.id_comp]

@[simp] lemma pullRight_sections (P : Profunctor.{w} C D) {c : C} {d d' : D} (g : d ⟶ d')
    (x : (P.obj c).obj (op d')) :
    IsTwoSidedDiscreteFibration.pullRight (leftProj P) (rightProj P) g ⟨⟨c, d', x⟩, rfl, rfl⟩ =
      ⟨⟨c, d, ((P.obj c).map g.op) x⟩, rfl, rfl⟩ := by
  apply IsTwoSidedDiscreteFibration.Fiber.ext
  rw [IsTwoSidedDiscreteFibration.pullRight_obj, rightLiftObj_eq]
  change (⟨c, d, ((P.obj c).map (g ≫ eqToHom rfl).op) x⟩ : Sections P) = _
  rw [eqToHom_refl, Category.comp_id]

/-- Two functors into `Sections P` commuting with both projections and agreeing on objects are
equal. -/
theorem functor_ext {A : Type*} [Category* A] {P : Profunctor.{w} C D}
    {H₁ H₂ : A ⥤ Sections P} (hL : H₁ ⋙ leftProj P = H₂ ⋙ leftProj P)
    (hR : H₁ ⋙ rightProj P = H₂ ⋙ rightProj P) (hobj : ∀ a : A, H₁.obj a = H₂.obj a) :
    H₁ = H₂ := by
  refine Functor.ext hobj (fun a a' h ↦ ?_)
  have : (leftProj P).IsHomLift ((H₁ ⋙ leftProj P).map h) (H₁.map h) := Functor.IsHomLift.map _
  have : (leftProj P).IsHomLift ((H₁ ⋙ leftProj P).map h) (H₂.map h) := by
    rw [hL]; exact Functor.IsHomLift.map _
  have : (rightProj P).IsHomLift ((H₁ ⋙ rightProj P).map h) (H₁.map h) := Functor.IsHomLift.map _
  have : (rightProj P).IsHomLift ((H₁ ⋙ rightProj P).map h) (H₂.map h) := by
    rw [hR]; exact Functor.IsHomLift.map _
  exact IsTwoSidedDiscreteFibration.hom_ext_of_isHomLift (leftProj P) (rightProj P)
    ((H₁ ⋙ leftProj P).map h) ((H₁ ⋙ rightProj P).map h) (H₁.map h)
    (eqToHom (hobj a) ≫ H₂.map h ≫ eqToHom (hobj a').symm)

/-- Functor `Sections P ⥤ Sections Q` induced by a natural transformation `α : P ⟶ Q`. -/
@[simps] def map {P Q : Profunctor.{w} C D} (α : P ⟶ Q) : Sections P ⥤ Sections Q where
  obj x := ⟨x.left, x.right, ((α.app x.left).app (op x.right)) x.elem⟩
  map {x y} φ := ⟨φ.left, φ.right, by
    have h1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (α.naturality φ.left) (op x.right)) x.elem
    have h2 := ConcreteCategory.congr_hom ((α.app y.left).naturality φ.right.op) y.elem
    dsimp at h1 h2; rw [← h1, φ.comm, h2]⟩
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> rfl

@[simp] lemma map_comp_leftProj {P Q : Profunctor.{w} C D} (α : P ⟶ Q) :
    map α ⋙ leftProj Q = leftProj P := rfl

@[simp] lemma map_comp_rightProj {P Q : Profunctor.{w} C D} (α : P ⟶ Q) :
    map α ⋙ rightProj Q = rightProj P := rfl

@[simp] lemma map_id (P : Profunctor.{w} C D) : map (𝟙 P) = 𝟭 (Sections P) :=
  functor_ext rfl rfl (fun _ ↦ rfl)

@[simp] lemma map_comp {P Q R : Profunctor.{w} C D} (α : P ⟶ Q) (β : Q ⟶ R) :
    map (α ≫ β) = map α ⋙ map β := functor_ext rfl rfl (fun _ ↦ rfl)

section LiftSpan

variable {A : Type*} [Category* A] (P : Profunctor.{w} C D) (F : A ⥤ C) (G : A ⥤ D)
variable (s : ∀ a : A, (P.obj (F.obj a)).obj (op (G.obj a)))
variable (hs : ∀ ⦃a a' : A⦄ (h : a ⟶ a'),
  ((P.map (F.map h)).app (op (G.obj a))) (s a) = ((P.obj (F.obj a')).map (G.map h).op) (s a'))

/-- Universal span-lifting constructor into `Sections P`: given a span `C ⟵[F] A ⟶[G] D` and a
compatible family `s a ∈ P(F a, G a)`, builds the induced functor `A ⥤ Sections P` commuting
strictly with `leftProj P` and `rightProj P`. -/
@[simps]
def liftSpan : A ⥤ Sections P where
  obj a := ⟨F.obj a, G.obj a, s a⟩
  map h := ⟨F.map h, G.map h, hs h⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

@[simp] lemma liftSpan_comp_leftProj : liftSpan P F G s hs ⋙ leftProj P = F := rfl

@[simp] lemma liftSpan_comp_rightProj : liftSpan P F G s hs ⋙ rightProj P = G := rfl

end LiftSpan
end Sections
end Profunctor
end SectionsCategory

section BundledEquivalence

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D]

/-- A bundled two-sided discrete fibration over `(C, D)` with total category in
`Type (max u₁ u₂ w)` and morphisms in `Type (max v₁ v₂)`. -/
@[pp_with_univ] structure TwoSidedDiscreteFibration where
  /-- Underlying total category. -/
  Carrier : Type (max u₁ u₂ w)
  /-- Category structure on `Carrier`. -/
  [instCategory : Category.{max v₁ v₂} Carrier]
  /-- Left projection functor into `C`. -/
  left : Carrier ⥤ C
  /-- Right projection functor into `D`. -/
  right : Carrier ⥤ D
  /-- Two-sided discrete fibration axioms for `(left, right)`. -/
  [isTwoSided : IsTwoSidedDiscreteFibration left right]

variable {C D}

namespace TwoSidedDiscreteFibration

attribute [instance] instCategory isTwoSided
open IsTwoSidedDiscreteFibration hiding toProfunctor

/-- Pointwise extensionality for morphisms of profunctors `P ⟶ Q`. -/
lemma profunctor_hom_ext {P Q : Profunctor.{max u₁ u₂ w} C D} {α β : P ⟶ Q}
    (h : ∀ c d x, ((α.app c).app d) x = ((β.app c).app d) x) : α = β :=
  NatTrans.ext (funext fun c ↦ NatTrans.ext (funext fun d ↦
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext (h c d)))))

/-- A morphism of two-sided discrete fibrations over `(C, D)` is a functor strictly commuting with
both projections. -/
structure Hom (E₁ E₂ : TwoSidedDiscreteFibration.{w} C D) : Type (max u₁ u₂ w v₁ v₂) where
  /-- Underlying functor between total categories. -/
  functor : E₁.Carrier ⥤ E₂.Carrier
  /-- Strict commutation with left projections. -/
  comp_left : functor ⋙ E₂.left = E₁.left
  /-- Strict commutation with right projections. -/
  comp_right : functor ⋙ E₂.right = E₁.right

/-- Extensionality for `TwoSidedDiscreteFibration.Hom`. -/
lemma Hom.ext {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} {H₁ H₂ : Hom E₁ E₂}
    (h : H₁.functor = H₂.functor) : H₁ = H₂ := by cases H₁; cases H₂; cases h; rfl

/-- Category structure on `TwoSidedDiscreteFibration.{w} C D`. -/
instance instCategoryDFib :
    Category.{max u₁ u₂ w v₁ v₂} (TwoSidedDiscreteFibration.{w} C D) where
  Hom := Hom
  id E := ⟨𝟭 E.Carrier, Functor.id_comp E.left, Functor.id_comp E.right⟩
  comp H₁ H₂ := ⟨H₁.functor ⋙ H₂.functor,
    by rw [Functor.assoc, H₂.comp_left, H₁.comp_left],
    by rw [Functor.assoc, H₂.comp_right, H₁.comp_right]⟩
  id_comp H := Hom.ext (Functor.id_comp H.functor)
  comp_id H := Hom.ext (Functor.comp_id H.functor)
  assoc H₁ H₂ H₃ := Hom.ext (Functor.assoc H₁.functor H₂.functor H₃.functor)

/-- Extensionality for morphisms `H₁ H₂ : E₁ ⟶ E₂` in `TwoSidedDiscreteFibration C D`. -/
@[ext] lemma hom_ext {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} {H₁ H₂ : E₁ ⟶ E₂}
    (h : H₁.functor = H₂.functor) : H₁ = H₂ := Hom.ext h

@[simp] lemma id_functor (E : TwoSidedDiscreteFibration.{w} C D) :
    (𝟙 E : E ⟶ E).functor = 𝟭 E.Carrier := rfl

@[simp] lemma comp_functor {E₁ E₂ E₃ : TwoSidedDiscreteFibration.{w} C D}
    (H₁ : E₁ ⟶ E₂) (H₂ : E₂ ⟶ E₃) : (H₁ ≫ H₂).functor = H₁.functor ⋙ H₂.functor := rfl

@[simp] lemma Hom.left_obj {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} (H : E₁ ⟶ E₂)
    (e : E₁.Carrier) : E₂.left.obj (H.functor.obj e) = E₁.left.obj e :=
  Functor.congr_obj H.comp_left e

@[simp] lemma Hom.right_obj {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} (H : E₁ ⟶ E₂)
    (e : E₁.Carrier) : E₂.right.obj (H.functor.obj e) = E₁.right.obj e :=
  Functor.congr_obj H.comp_right e

private lemma hom_isHomLift_left {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} (H : E₁ ⟶ E₂)
    {e e' : E₁.Carrier} {c c' : C} (f : c ⟶ c') (φ : e ⟶ e') [hφ : E₁.left.IsHomLift f φ] :
    E₂.left.IsHomLift f (H.functor.map φ) := by
  have : (H.functor ⋙ E₂.left).IsHomLift f φ := by rw [H.comp_left]; exact hφ
  subst_hom_lift (H.functor ⋙ E₂.left) f φ
  exact Functor.IsHomLift.map (p := E₂.left) (H.functor.map φ)

private lemma hom_isHomLift_right {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} (H : E₁ ⟶ E₂)
    {e e' : E₁.Carrier} {d d' : D} (g : d ⟶ d') (φ : e ⟶ e') [hφ : E₁.right.IsHomLift g φ] :
    E₂.right.IsHomLift g (H.functor.map φ) := by
  have : (H.functor ⋙ E₂.right).IsHomLift g φ := by rw [H.comp_right]; exact hφ
  subst_hom_lift (H.functor ⋙ E₂.right) g φ
  exact Functor.IsHomLift.map (p := E₂.right) (H.functor.map φ)

/-- Two morphisms `H₁ H₂ : E₁ ⟶ E₂` of two-sided discrete fibrations are equal as soon as their
underlying functors agree on objects. -/
theorem Hom.ext_obj {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} {H₁ H₂ : E₁ ⟶ E₂}
    (hobj : ∀ e : E₁.Carrier, H₁.functor.obj e = H₂.functor.obj e) : H₁ = H₂ := by
  ext; refine Functor.ext hobj (fun e e' φ ↦ ?_)
  have := hom_isHomLift_left H₁ (E₁.left.map φ) φ; have := hom_isHomLift_left H₂ (E₁.left.map φ) φ
  have := hom_isHomLift_right H₁ (E₁.right.map φ) φ
  have := hom_isHomLift_right H₂ (E₁.right.map φ) φ
  exact hom_ext_of_isHomLift E₂.left E₂.right (E₁.left.map φ) (E₁.right.map φ)
    (H₁.functor.map φ) (eqToHom (hobj e) ≫ H₂.functor.map φ ≫ eqToHom (hobj e').symm)

/-- Construct a bundled two-sided discrete fibration from any `P : Profunctor.{w} C D`. -/
def ofProfunctorObj (P : Profunctor.{w} C D) : TwoSidedDiscreteFibration.{w} C D :=
  ⟨Profunctor.Sections P, Profunctor.Sections.leftProj P, Profunctor.Sections.rightProj P⟩

/-- Functor `Profunctor.{max u₁ u₂ w} C D ⥤ TwoSidedDiscreteFibration.{w} C D` sending `P` to
`Sections P`. -/
def ofProfunctor : Profunctor.{max u₁ u₂ w} C D ⥤ TwoSidedDiscreteFibration.{w} C D where
  obj P := ⟨Profunctor.Sections P, Profunctor.Sections.leftProj P, Profunctor.Sections.rightProj P⟩
  map α := ⟨Profunctor.Sections.map α, Profunctor.Sections.map_comp_leftProj α,
    Profunctor.Sections.map_comp_rightProj α⟩
  map_id P := hom_ext (Profunctor.Sections.map_id P)
  map_comp α β := hom_ext (Profunctor.Sections.map_comp α β)

lemma ofProfunctor_obj_carrier (P : Profunctor.{max u₁ u₂ w} C D) :
    (ofProfunctor.obj P).Carrier = Profunctor.Sections P := rfl

lemma ofProfunctor_obj_left (P : Profunctor.{max u₁ u₂ w} C D) :
    (ofProfunctor.obj P).left = Profunctor.Sections.leftProj P := rfl

lemma ofProfunctor_obj_right (P : Profunctor.{max u₁ u₂ w} C D) :
    (ofProfunctor.obj P).right = Profunctor.Sections.rightProj P := rfl

@[simp] lemma ofProfunctor_map_functor {P Q : Profunctor.{max u₁ u₂ w} C D} (α : P ⟶ Q) :
    (ofProfunctor.map α).functor = Profunctor.Sections.map α := rfl

/-- Any morphism of two-sided discrete fibrations preserves covariant left fiber transport. -/
lemma Hom.map_pushLeft {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} (H : E₁ ⟶ E₂)
    {c c' : C} {d : D} (f : c ⟶ c') (x : Fiber E₁.left E₁.right c d) :
    H.functor.obj (pushLeft E₁.left E₁.right f x).obj =
      (pushLeft E₂.left E₂.right f ⟨H.functor.obj x.obj, (H.left_obj x.obj).trans x.left_eq,
        (H.right_obj x.obj).trans x.right_eq⟩).obj := by
  rcases x with ⟨e, rfl, rfl⟩; dsimp only [pushLeft]
  let φ := leftLiftHom E₁.left E₁.right e (eqToHom rfl ≫ f)
  have hL1 : E₂.left.IsHomLift (eqToHom rfl ≫ f) (H.functor.map φ) := hom_isHomLift_left H _ φ
  have : E₂.left.IsHomLift (eqToHom (H.left_obj e) ≫ f) (H.functor.map φ) := by
    have : E₂.left.IsHomLift f (H.functor.map φ) := by simpa using hL1
    infer_instance
  have : E₂.right.IsHomLift (𝟙 (E₂.right.obj (H.functor.obj e))) (H.functor.map φ) := by
    rw [H.right_obj e]; exact hom_isHomLift_right H (𝟙 (E₁.right.obj e)) φ
  exact eq_leftLiftObj_of_isHomLift E₂.left E₂.right (eqToHom (H.left_obj e) ≫ f) (H.functor.map φ)

/-- Any morphism of two-sided discrete fibrations preserves contravariant right fiber transport. -/
lemma Hom.map_pullRight {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} (H : E₁ ⟶ E₂)
    {c : C} {d d' : D} (g : d ⟶ d') (x : Fiber E₁.left E₁.right c d') :
    H.functor.obj (pullRight E₁.left E₁.right g x).obj =
      (pullRight E₂.left E₂.right g ⟨H.functor.obj x.obj, (H.left_obj x.obj).trans x.left_eq,
        (H.right_obj x.obj).trans x.right_eq⟩).obj := by
  rcases x with ⟨e, rfl, rfl⟩; dsimp only [pullRight]
  let ψ := rightLiftHom E₁.left E₁.right e (g ≫ eqToHom rfl)
  have hR1 : E₂.right.IsHomLift (g ≫ eqToHom rfl) (H.functor.map ψ) := hom_isHomLift_right H _ ψ
  have : E₂.right.IsHomLift (g ≫ eqToHom (H.right_obj e).symm) (H.functor.map ψ) := by
    have : E₂.right.IsHomLift g (H.functor.map ψ) := by simpa using hR1
    infer_instance
  have : E₂.left.IsHomLift (𝟙 (E₂.left.obj (H.functor.obj e))) (H.functor.map ψ) := by
    rw [H.left_obj e]; exact hom_isHomLift_left H (𝟙 (E₁.left.obj e)) ψ
  exact eq_rightLiftObj_of_isHomLift E₂.left E₂.right
    (g ≫ eqToHom (H.right_obj e).symm) (H.functor.map ψ)

/-- Functor `TwoSidedDiscreteFibration.{w} C D ⥤ Profunctor.{max u₁ u₂ w} C D` sending a
two-sided discrete fibration to its fiber profunctor. -/
noncomputable def toProfunctor :
    TwoSidedDiscreteFibration.{w} C D ⥤ Profunctor.{max u₁ u₂ w} C D where
  obj E := IsTwoSidedDiscreteFibration.toProfunctor E.left E.right
  map H :=
    { app := fun _ ↦
        { app := fun _ ↦ ↾fun x ↦ ⟨H.functor.obj x.obj, (H.left_obj x.obj).trans x.left_eq,
            (H.right_obj x.obj).trans x.right_eq⟩
          naturality := fun _ _ g ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
            Fiber.ext (H.map_pullRight g.unop x))) }
      naturality := fun _ _ f ↦ NatTrans.ext (funext fun _ ↦
        TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦ Fiber.ext (H.map_pushLeft f x)))) }
  map_id _ := profunctor_hom_ext fun _ _ _ ↦ rfl
  map_comp _ _ := profunctor_hom_ext fun _ _ _ ↦ rfl

@[simp] lemma toProfunctor_obj (E : TwoSidedDiscreteFibration.{w} C D) :
    toProfunctor.obj E = IsTwoSidedDiscreteFibration.toProfunctor E.left E.right := rfl

lemma toProfunctor_map_app_app {E₁ E₂ : TwoSidedDiscreteFibration.{w} C D} (H : E₁ ⟶ E₂)
    (c : C) (d : Dᵒᵖ) (x : Fiber E₁.left E₁.right c d.unop) :
    (((toProfunctor.map H).app c).app d x).obj = H.functor.obj x.obj := rfl

/-- Extract the underlying profunctor element from a fiber object of `Profunctor.Sections P`. -/
def sectionFiberElem {P : Profunctor.{max u₁ u₂ w} C D} {c : C} {d : D} :
    Fiber (Profunctor.Sections.leftProj P) (Profunctor.Sections.rightProj P) c d →
      (P.obj c).obj (op d)
  | ⟨⟨_, _, x⟩, rfl, rfl⟩ => x

@[simp] lemma sectionFiberElem_mk {P : Profunctor.{max u₁ u₂ w} C D} {c : C} {d : D}
    (x : (P.obj c).obj (op d)) : sectionFiberElem (P := P) ⟨⟨c, d, x⟩, rfl, rfl⟩ = x := rfl

/-- Canonical unit natural isomorphism `𝟭 (Profunctor C D) ≅ ofProfunctor ⋙ toProfunctor`. -/
noncomputable def unitIso :
    𝟭 (Profunctor.{max u₁ u₂ w} C D) ≅ ofProfunctor ⋙ toProfunctor :=
  NatIso.ofComponents
    (fun P ↦
      { hom :=
          { app := fun c ↦
              { app := fun d ↦ ↾fun x ↦ ⟨⟨c, d.unop, x⟩, rfl, rfl⟩
                naturality := fun _ _ g ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
                  (Profunctor.Sections.pullRight_sections P g.unop x).symm)) }
            naturality := fun _ _ f ↦ NatTrans.ext (funext fun _ ↦
              TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun x ↦
                (Profunctor.Sections.pushLeft_sections P f x).symm))) }
        inv :=
          { app := fun _ ↦
              { app := fun _ ↦ ↾sectionFiberElem
                naturality := fun _ _ g ↦ TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun
                  | ⟨⟨_, _, x⟩, rfl, rfl⟩ =>
                    congrArg sectionFiberElem
                      (Profunctor.Sections.pullRight_sections P g.unop x))) }
            naturality := fun _ _ f ↦ NatTrans.ext (funext fun _ ↦
              TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun
                | ⟨⟨_, _, x⟩, rfl, rfl⟩ =>
                  congrArg sectionFiberElem (Profunctor.Sections.pushLeft_sections P f x)))) }
        hom_inv_id := profunctor_hom_ext fun _ _ _ ↦ rfl
        inv_hom_id := profunctor_hom_ext fun _ _ ↦ fun | ⟨⟨_, _, _⟩, rfl, rfl⟩ => rfl })
    (fun _ ↦ profunctor_hom_ext fun _ _ _ ↦ rfl)

lemma unitIso_hom_app_app_app (P : Profunctor.{max u₁ u₂ w} C D) (c : C) (d : Dᵒᵖ)
    (x : (P.obj c).obj d) :
    (((unitIso.hom.app P).app c).app d x) = ⟨⟨c, d.unop, x⟩, rfl, rfl⟩ := rfl

lemma unitIso_inv_app_app_app (P : Profunctor.{max u₁ u₂ w} C D) (c : C) (d : Dᵒᵖ)
    (x : (P.obj c).obj d) :
    (((unitIso.inv.app P).app c).app d ⟨⟨c, d.unop, x⟩, rfl, rfl⟩) = x := rfl

/-- Underlying morphism reconstruction on `Sections (toProfunctor.obj E) → E.Carrier`. -/
noncomputable def counitMap (E : TwoSidedDiscreteFibration.{w} C D)
    {x y : Profunctor.Sections (toProfunctor.obj E)} (α : x ⟶ y) : x.elem.obj ⟶ y.elem.obj :=
  leftLiftHom E.left E.right x.elem.obj (eqToHom x.elem.left_eq ≫ α.left) ≫
    eqToHom (congrArg Fiber.obj α.comm) ≫
    rightLiftHom E.left E.right y.elem.obj (α.right ≫ eqToHom y.elem.right_eq.symm)

/-- The reconstructed morphism `counitMap E α` lifts `α.left` along `E.left`. -/
lemma counitMap_isHomLift_left (E : TwoSidedDiscreteFibration.{w} C D)
    {x y : Profunctor.Sections (toProfunctor.obj E)} (α : x ⟶ y) :
    E.left.IsHomLift α.left (counitMap E α) := by
  revert α; rcases x with ⟨cx, dx, ⟨ex, hxL, hxR⟩⟩; rcases y with ⟨cy, dy, ⟨ey, hyL, hyR⟩⟩
  dsimp at hxL hxR hyL hyR; subst hxL; subst hxR; subst hyL; subst hyR; intro α
  have hmid : leftLiftObj E.left E.right ex (eqToHom rfl ≫ α.left) =
      rightLiftObj E.left E.right ey (α.right ≫ eqToHom rfl) := congrArg Fiber.obj α.comm
  let φ₁ := leftLiftHom E.left E.right ex (eqToHom rfl ≫ α.left); let φ₂ := eqToHom hmid
  let φ₃ := rightLiftHom E.left E.right ey (α.right ≫ eqToHom rfl)
  change E.left.IsHomLift α.left (φ₁ ≫ φ₂ ≫ φ₃)
  have : E.left.IsHomLift α.left φ₁ :=
    (IsHomLift.lift_eqToHom_comp_iff E.left α.left φ₁ rfl).mp inferInstance
  have : E.left.IsHomLift (𝟙 (E.left.obj ey)) φ₂ :=
    IsHomLift.eqToHom_domain_lift_id hmid (leftLiftObj_left E.left E.right ex _)
  have : E.left.IsHomLift (𝟙 (E.left.obj ey)) φ₃ := instIsHomLiftRightLiftHomLeft _ _ ey _
  have : E.left.IsHomLift (𝟙 (E.left.obj ey)) (φ₂ ≫ φ₃) :=
    IsHomLift.comp_of_lift_id E.left (E.left.obj ey) φ₂ φ₃
  exact IsHomLift.comp_lift_id_right' E.left α.left φ₁ (E.left.obj ey) (φ₂ ≫ φ₃)

/-- The reconstructed morphism `counitMap E α` lifts `α.right` along `E.right`. -/
lemma counitMap_isHomLift_right (E : TwoSidedDiscreteFibration.{w} C D)
    {x y : Profunctor.Sections (toProfunctor.obj E)} (α : x ⟶ y) :
    E.right.IsHomLift α.right (counitMap E α) := by
  revert α; rcases x with ⟨cx, dx, ⟨ex, hxL, hxR⟩⟩; rcases y with ⟨cy, dy, ⟨ey, hyL, hyR⟩⟩
  dsimp at hxL hxR hyL hyR; subst hxL; subst hxR; subst hyL; subst hyR; intro α
  have hmid : leftLiftObj E.left E.right ex (eqToHom rfl ≫ α.left) =
      rightLiftObj E.left E.right ey (α.right ≫ eqToHom rfl) := congrArg Fiber.obj α.comm
  let φ₁ := leftLiftHom E.left E.right ex (eqToHom rfl ≫ α.left); let φ₂ := eqToHom hmid
  let φ₃ := rightLiftHom E.left E.right ey (α.right ≫ eqToHom rfl)
  change E.right.IsHomLift α.right (φ₁ ≫ φ₂ ≫ φ₃)
  have : E.right.IsHomLift (𝟙 (E.right.obj ex)) φ₁ := instIsHomLiftLeftLiftHomRight _ _ ex _
  have : E.right.IsHomLift (𝟙 (E.right.obj ex)) φ₂ :=
    IsHomLift.eqToHom_domain_lift_id hmid (leftLiftObj_right E.left E.right ex _)
  have : E.right.IsHomLift α.right φ₃ :=
    (IsHomLift.lift_comp_eqToHom_iff E.right α.right φ₃ rfl).mp inferInstance
  have : E.right.IsHomLift α.right (φ₂ ≫ φ₃) :=
    IsHomLift.comp_lift_id_left' E.right (E.right.obj ex) φ₂ α.right φ₃
  exact IsHomLift.comp_lift_id_left' E.right (E.right.obj ex) φ₁ α.right (φ₂ ≫ φ₃)

/-- Canonical counit natural isomorphism `toProfunctor ⋙ ofProfunctor ≅ 𝟭`. -/
noncomputable def counitIso :
    toProfunctor ⋙ ofProfunctor ≅ 𝟭 (TwoSidedDiscreteFibration.{w} C D) :=
  NatIso.ofComponents
    (fun E ↦
      { hom :=
          { functor :=
              { obj := fun x ↦ x.elem.obj
                map := fun α ↦ counitMap E α
                map_id := fun x ↦ by
                  have : E.left.IsHomLift (𝟙 x.left) (counitMap E (𝟙 x)) :=
                    counitMap_isHomLift_left E (𝟙 x)
                  have : E.right.IsHomLift (𝟙 x.right) (counitMap E (𝟙 x)) :=
                    counitMap_isHomLift_right E (𝟙 x)
                  have := IsHomLift.id x.elem.left_eq; have := IsHomLift.id x.elem.right_eq
                  exact hom_ext_of_isHomLift E.left E.right (𝟙 x.left) (𝟙 x.right)
                    (counitMap E (𝟙 x)) (𝟙 x.elem.obj)
                map_comp := fun α β ↦ by
                  have := counitMap_isHomLift_left E α; have := counitMap_isHomLift_left E β
                  have : E.left.IsHomLift (α.left ≫ β.left) (counitMap E (α ≫ β)) :=
                    counitMap_isHomLift_left E (α ≫ β)
                  have := counitMap_isHomLift_right E α; have := counitMap_isHomLift_right E β
                  have : E.right.IsHomLift (α.right ≫ β.right) (counitMap E (α ≫ β)) :=
                    counitMap_isHomLift_right E (α ≫ β)
                  exact hom_ext_of_isHomLift E.left E.right (α.left ≫ β.left) (α.right ≫ β.right)
                    (counitMap E (α ≫ β)) (counitMap E α ≫ counitMap E β) }
            comp_left := Functor.ext (fun x ↦ x.elem.left_eq) (fun _ _ α ↦ by
              have := counitMap_isHomLift_left E α; exact IsHomLift.fac' E.left α.left _)
            comp_right := Functor.ext (fun x ↦ x.elem.right_eq) (fun _ _ α ↦ by
              have := counitMap_isHomLift_right E α; exact IsHomLift.fac' E.right α.right _) }
        inv :=
          { functor := Profunctor.Sections.liftSpan (toProfunctor.obj E) E.left E.right
              (fun e ↦ ⟨e, rfl, rfl⟩)
              (fun {e e'} φ ↦ by
                change pushLeft E.left E.right (E.left.map φ) ⟨e, rfl, rfl⟩ =
                  pullRight E.left E.right (E.right.map φ) ⟨e', rfl, rfl⟩
                ext; dsimp only [pushLeft, pullRight]
                simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                exact leftLiftObj_map_eq_rightLiftObj_map E.left E.right φ)
            comp_left := Profunctor.Sections.liftSpan_comp_leftProj _ _ _ _ _
            comp_right := Profunctor.Sections.liftSpan_comp_rightProj _ _ _ _ _ }
        hom_inv_id := by
          apply Hom.ext_obj; rintro ⟨_, _, ⟨_, hL, hR⟩⟩
          dsimp at hL hR; subst hL; subst hR; rfl
        inv_hom_id := by apply Hom.ext_obj; intro _; rfl })
    (fun _ ↦ by apply Hom.ext_obj; intro _; rfl)

@[simp] lemma counitIso_hom_app_functor_obj (E : TwoSidedDiscreteFibration.{w} C D)
    (x : Profunctor.Sections (toProfunctor.obj E)) :
    (counitIso.hom.app E).functor.obj x = x.elem.obj := rfl

@[simp] lemma counitIso_inv_app_functor_obj (E : TwoSidedDiscreteFibration.{w} C D)
    (e : E.Carrier) :
    (counitIso.inv.app E).functor.obj e = ⟨E.left.obj e, E.right.obj e, ⟨e, rfl, rfl⟩⟩ := rfl

/-- Bénabou's equivalence of categories between profunctors `Profunctor.{max u₁ u₂ w} C D` and
two-sided discrete fibrations `TwoSidedDiscreteFibration.{w} C D`. -/
noncomputable def equivProfunctor :
    Profunctor.{max u₁ u₂ w} C D ≌ TwoSidedDiscreteFibration.{w} C D where
  functor := ofProfunctor; inverse := toProfunctor; unitIso := unitIso; counitIso := counitIso
  functor_unitIso_comp _ := by apply Hom.ext_obj; rintro ⟨_, _, _⟩; rfl

@[simp] lemma equivProfunctor_functor :
    (equivProfunctor (C := C) (D := D)).functor = ofProfunctor := rfl

@[simp] lemma equivProfunctor_inverse :
    (equivProfunctor (C := C) (D := D)).inverse = toProfunctor := rfl

@[simp] lemma equivProfunctor_unitIso :
    (equivProfunctor (C := C) (D := D)).unitIso = unitIso := rfl

@[simp] lemma equivProfunctor_counitIso :
    (equivProfunctor (C := C) (D := D)).counitIso = counitIso := rfl

end TwoSidedDiscreteFibration
end BundledEquivalence

section Witnesses

/-- Canonical two-sided discrete fibration corresponding to `Profunctor.id` on a small category
`C` (realizing the arrow category of `C`). -/
def TwoSidedDiscreteFibration.ofId (C : Type u₁) [SmallCategory C] :
    TwoSidedDiscreteFibration.{u₁} C C :=
  TwoSidedDiscreteFibration.ofProfunctor.obj (Profunctor.id (C := C))

/-- The base-case two-sided discrete fibration `ofId (Discrete PUnit)` is inhabited. -/
theorem TwoSidedDiscreteFibration.nonempty_ofId_punit :
    Nonempty (TwoSidedDiscreteFibration.ofId (Discrete PUnit.{u₁ + 1})).Carrier :=
  ⟨Profunctor.Sections.mk ⟨PUnit.unit⟩ ⟨PUnit.unit⟩ (𝟙 (Discrete.mk PUnit.unit))⟩

/-- Concrete nontrivial witness: `TwoSidedDiscreteFibration.ofId (ULift (Fin 2))` has a nontrivial
carrier (distinct objects over `(0, 0)` and `(1, 0)` witnessing `0 ≤ 1`). -/
theorem TwoSidedDiscreteFibration.exists_nontrivial_ofId :
    Nontrivial (TwoSidedDiscreteFibration.ofId (ULift.{u₁} (Fin 2))).Carrier := by
  let x₀ : (TwoSidedDiscreteFibration.ofId (ULift.{u₁} (Fin 2))).Carrier :=
    ⟨ULift.up 0, ULift.up 0, 𝟙 (ULift.up 0)⟩
  let x₁ : (TwoSidedDiscreteFibration.ofId (ULift.{u₁} (Fin 2))).Carrier :=
    ⟨ULift.up 1, ULift.up 0, homOfLE (by decide : (0 : Fin 2) ≤ 1)⟩
  exact ⟨⟨x₀, x₁, fun h ↦ Fin.zero_ne_one (congrArg ULift.down
    (congrArg Profunctor.Sections.left h))⟩⟩

/-- Sharpness witness for uniqueness: the constant span from `Type u` to
`(Discrete PUnit, Discrete PUnit)` fails `IsTwoSidedDiscreteFibration` because distinct parallel
endomorphisms (identity and Boolean negation on `ULift Bool`) violate uniqueness. -/
theorem IsTwoSidedDiscreteFibration.not_of_const_type :
    ¬ IsTwoSidedDiscreteFibration
      ((Functor.const (Type uₑ)).obj (Discrete.mk PUnit.unit : Discrete PUnit.{u₁ + 1}))
      ((Functor.const (Type uₑ)).obj (Discrete.mk PUnit.unit : Discrete PUnit.{u₂ + 1})) := by
  intro h
  let left := (Functor.const (Type uₑ)).obj (Discrete.mk PUnit.unit : Discrete PUnit.{u₁ + 1})
  let right := (Functor.const (Type uₑ)).obj (Discrete.mk PUnit.unit : Discrete PUnit.{u₂ + 1})
  let φ₁ : ULift.{uₑ} Bool ⟶ ULift.{uₑ} Bool := 𝟙 (ULift.{uₑ} Bool)
  let φ₂ : ULift.{uₑ} Bool ⟶ ULift.{uₑ} Bool := ↾fun b ↦ ULift.up (!b.down)
  have heq : φ₁ = φ₂ := IsTwoSidedDiscreteFibration.hom_ext_of_map_eq left right
    (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have hbool : (φ₁ (ULift.up true)).down = (φ₂ (ULift.up true)).down := by rw [heq]
  simp [φ₁, φ₂] at hbool

private inductive FactorCounterObj : Type | x00 | x10 | y10 | x01 | x11 deriving DecidableEq

private def FactorCounterObj.leBool : FactorCounterObj → FactorCounterObj → Bool
  | .x00, .x00 | .x00, .x10 | .x00, .x01 | .x00, .x11 => true
  | .x10, .x10 | .y10, .y10 | .y10, .x11 | .x01, .x01 | .x01, .x11 | .x11, .x11 => true
  | _, _ => false

private instance instPartialOrderFactorCounterObj : PartialOrder FactorCounterObj where
  le a b := FactorCounterObj.leBool a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c _ _ := by cases a <;> cases b <;> cases c <;> simp_all [FactorCounterObj.leBool]
  le_antisymm a b _ _ := by cases a <;> cases b <;> simp_all [FactorCounterObj.leBool]

private def factorCounterLeftFun : FactorCounterObj → Fin 2
  | .x00 | .x01 => 0 | .x10 | .y10 | .x11 => 1

private def factorCounterRightFun : FactorCounterObj → Fin 2
  | .x00 | .x10 | .y10 => 0 | .x01 | .x11 => 1

private def factorCounterLiftL : FactorCounterObj → Fin 2 → FactorCounterObj
  | .x00, 1 => .x10 | .x01, 1 => .x11 | a, _ => a

private def factorCounterLiftR : FactorCounterObj → Fin 2 → FactorCounterObj
  | .x01, 0 => .x00 | .x11, 0 => .y10 | a, _ => a

private def factorCounterLeftULift : ULift.{uₑ} FactorCounterObj ⥤ ULift.{u₁} (Fin 2) :=
  Monotone.functor (f := fun x : ULift.{uₑ} FactorCounterObj ↦
    ULift.up (factorCounterLeftFun x.down)) (fun ⟨a⟩ ⟨b⟩ h ↦ by
      change FactorCounterObj.leBool a b = true at h
      cases a <;> cases b <;> simp_all [FactorCounterObj.leBool, factorCounterLeftFun])

private def factorCounterRightULift : ULift.{uₑ} FactorCounterObj ⥤ ULift.{u₂} (Fin 2) :=
  Monotone.functor (f := fun x : ULift.{uₑ} FactorCounterObj ↦
    ULift.up (factorCounterRightFun x.down)) (fun ⟨a⟩ ⟨b⟩ h ↦ by
      change FactorCounterObj.leBool a b = true at h
      cases a <;> cases b <;> simp_all [FactorCounterObj.leBool, factorCounterRightFun])

private lemma factorCounter_left_spec (a : FactorCounterObj) (c : Fin 2)
    (h : factorCounterLeftFun a ≤ c) : a ≤ factorCounterLiftL a c ∧
      factorCounterLeftFun (factorCounterLiftL a c) = c ∧
      factorCounterRightFun (factorCounterLiftL a c) = factorCounterRightFun a := by
  match c with
  | 0 => cases a <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h (by decide)
  | 1 => cases a <;> exact ⟨rfl, rfl, rfl⟩

private lemma factorCounter_right_spec (a : FactorCounterObj) (d : Fin 2)
    (h : d ≤ factorCounterRightFun a) : factorCounterLiftR a d ≤ a ∧
      factorCounterRightFun (factorCounterLiftR a d) = d ∧
      factorCounterLeftFun (factorCounterLiftR a d) = factorCounterLeftFun a := by
  match d with
  | 0 => cases a <;> exact ⟨rfl, rfl, rfl⟩
  | 1 => cases a <;> first | exact ⟨rfl, rfl, rfl⟩ | exact absurd h (by decide)

private lemma factorCounter_left_inj {a b₁ b₂ : FactorCounterObj} (h1 : a ≤ b₁) (h2 : a ≤ b₂)
    (hc : factorCounterLeftFun b₁ = factorCounterLeftFun b₂)
    (hd₁ : factorCounterRightFun b₁ = factorCounterRightFun a)
    (hd₂ : factorCounterRightFun b₂ = factorCounterRightFun a) : b₁ = b₂ := by
  change FactorCounterObj.leBool a b₁ = true at h1; change FactorCounterObj.leBool a b₂ = true at h2
  cases a <;> cases b₁ <;> cases b₂ <;>
    simp_all [FactorCounterObj.leBool, factorCounterLeftFun, factorCounterRightFun]

private lemma factorCounter_right_inj {a b₁ b₂ : FactorCounterObj} (h1 : b₁ ≤ a) (h2 : b₂ ≤ a)
    (hd : factorCounterRightFun b₁ = factorCounterRightFun b₂)
    (hc₁ : factorCounterLeftFun b₁ = factorCounterLeftFun a)
    (hc₂ : factorCounterLeftFun b₂ = factorCounterLeftFun a) : b₁ = b₂ := by
  change FactorCounterObj.leBool b₁ a = true at h1; change FactorCounterObj.leBool b₂ a = true at h2
  cases a <;> cases b₁ <;> cases b₂ <;>
    simp_all [FactorCounterObj.leBool, factorCounterLeftFun, factorCounterRightFun]

/-- Sharpness witness for the factorization axiom: there exists a finite poset span over
`ULift (Fin 2)` satisfying both unique `right`-vertical left-lifts and unique `left`-vertical
right-lifts, yet failing factorization (and hence `IsTwoSidedDiscreteFibration`). -/
theorem IsTwoSidedDiscreteFibration.exists_uniqueLifts_not_isTwoSidedDiscreteFibration :
    ∃ (E : Type uₑ) (_ : Category.{uₑ} E)
      (left : E ⥤ ULift.{u₁} (Fin 2)) (right : E ⥤ ULift.{u₂} (Fin 2)),
      (∀ ⦃e : E⦄ ⦃c' : ULift.{u₁} (Fin 2)⦄ (f : left.obj e ⟶ c'),
        ∃! l : Σ e' : E, (e ⟶ e'),
          left.IsHomLift f l.2 ∧ right.IsHomLift (𝟙 (right.obj e)) l.2) ∧
      (∀ ⦃e' : E⦄ ⦃d : ULift.{u₂} (Fin 2)⦄ (g : d ⟶ right.obj e'),
        ∃! l : Σ e : E, (e ⟶ e'),
          right.IsHomLift g l.2 ∧ left.IsHomLift (𝟙 (left.obj e')) l.2) ∧
      ¬ IsTwoSidedDiscreteFibration left right := by
  let L : ULift.{uₑ} FactorCounterObj ⥤ ULift.{u₁} (Fin 2) := factorCounterLeftULift
  let R : ULift.{uₑ} FactorCounterObj ⥤ ULift.{u₂} (Fin 2) := factorCounterRightULift
  refine ⟨ULift.{uₑ} FactorCounterObj, inferInstance, L, R, ?_, ?_, ?_⟩
  · intro ⟨a⟩ ⟨c⟩ f
    obtain ⟨hab, hc, hd⟩ := factorCounter_left_spec a c (leOfHom f : ULift.up _ ≤ ULift.up c)
    let φ : ULift.up.{uₑ} a ⟶ ULift.up.{uₑ} (factorCounterLiftL a c) :=
      homOfLE (show ULift.up.{uₑ} a ≤ ULift.up.{uₑ} _ from hab)
    refine ⟨⟨_, φ⟩, ⟨IsHomLift.of_fac' _ _ _ rfl (congrArg ULift.up hc) (Subsingleton.elim _ _),
      IsHomLift.of_fac' _ _ _ rfl (congrArg ULift.up hd) (Subsingleton.elim _ _)⟩,
      fun ⟨e₁, φ₁⟩ ⟨hL₁, hR₁⟩ ↦ ?_⟩
    have heq : e₁ = ULift.up.{uₑ} (factorCounterLiftL a c) := ULift.ext (factorCounter_left_inj
      (leOfHom φ₁ : ULift.up a ≤ e₁) (leOfHom φ : ULift.up a ≤ ULift.up _)
      ((congrArg ULift.down (@IsHomLift.codomain_eq _ _ _ _ L _ _ _ _ f φ₁ hL₁)).trans hc.symm)
      (congrArg ULift.down (@IsHomLift.codomain_eq _ _ _ _ R _ _ _ _ (𝟙 _) φ₁ hR₁)) hd)
    rcases heq with rfl; exact congrArg (Sigma.mk _) (Subsingleton.elim φ₁ φ)
  · intro ⟨a⟩ ⟨d'⟩ g
    obtain ⟨hba, hd, hc⟩ := factorCounter_right_spec a d' (leOfHom g : ULift.up d' ≤ ULift.up _)
    let ψ : ULift.up.{uₑ} (factorCounterLiftR a d') ⟶ ULift.up.{uₑ} a :=
      homOfLE (show ULift.up.{uₑ} _ ≤ ULift.up.{uₑ} a from hba)
    refine ⟨⟨_, ψ⟩, ⟨IsHomLift.of_fac' _ _ _ (congrArg ULift.up hd) rfl (Subsingleton.elim _ _),
      IsHomLift.of_fac' _ _ _ (congrArg ULift.up hc) rfl (Subsingleton.elim _ _)⟩,
      fun ⟨e₁, ψ₁⟩ ⟨hR₁, hL₁⟩ ↦ ?_⟩
    have heq : e₁ = ULift.up.{uₑ} (factorCounterLiftR a d') := ULift.ext (factorCounter_right_inj
      (leOfHom ψ₁ : e₁ ≤ ULift.up a) (leOfHom ψ : ULift.up _ ≤ ULift.up a)
      ((congrArg ULift.down (@IsHomLift.domain_eq _ _ _ _ R _ _ _ _ g ψ₁ hR₁)).trans hd.symm)
      (congrArg ULift.down (@IsHomLift.domain_eq _ _ _ _ L _ _ _ _ (𝟙 _) ψ₁ hL₁)) hc)
    rcases heq with rfl; exact congrArg (Sigma.mk _) (Subsingleton.elim ψ₁ ψ)
  · intro hts
    let φ : ULift.up.{uₑ} FactorCounterObj.x00 ⟶ ULift.up.{uₑ} FactorCounterObj.x11 :=
      homOfLE (show ULift.up.{uₑ} FactorCounterObj.x00 ≤ ULift.up.{uₑ} .x11 from rfl)
    obtain ⟨⟨m⟩, φL, φR, hLL, hLR, _, _, _⟩ := hts.exists_factorization φ
    have h1 : FactorCounterObj.leBool .x00 m = true :=
      (leOfHom φL : ULift.up.{uₑ} FactorCounterObj.x00 ≤ ULift.up.{uₑ} m)
    have h2 : FactorCounterObj.leBool m .x11 = true :=
      (leOfHom φR : ULift.up.{uₑ} m ≤ ULift.up.{uₑ} FactorCounterObj.x11)
    have hc : factorCounterLeftFun m = 1 :=
      congrArg ULift.down (@IsHomLift.codomain_eq _ _ _ _ L _ _ _ _ _ φL hLL)
    have hd : factorCounterRightFun m = 0 :=
      congrArg ULift.down (@IsHomLift.codomain_eq _ _ _ _ R _ _ _ _ _ φL hLR)
    cases m <;> simp_all [FactorCounterObj.leBool, factorCounterLeftFun, factorCounterRightFun]

end Witnesses

end CategoryTheory
