module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Shift

import TauCeti.CategoryTheory.ObjectProperty.Equivalence
import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.ObjectProperty.Small

/-!
# Left and Right Approximations and Functorially Finite Object Properties

This module develops Auslander–Smalø's theory of right and left $\mathcal{P}$-approximations (also
known as $\mathcal{P}$-precovers and $\mathcal{P}$-preenvelopes) and contravariantly finite,
covariantly finite, and functorially finite object properties in an arbitrary category.

## Main declarations

- `PaperLib.CategoryTheory.ObjectProperty.IsRightApproximation`, `IsRightApproximation.lift`: right
  $\mathcal{P}$-approximation predicate on $f : A \to X$ and chosen factorization morphism.
- `PaperLib.CategoryTheory.ObjectProperty.IsLeftApproximation`, `IsLeftApproximation.desc`: left
  $\mathcal{P}$-approximation predicate on $f : X \to B$ and chosen factorization morphism.
- `PaperLib.CategoryTheory.ObjectProperty.IsContravariantlyFinite`, `rightApproximationObj`,
  `rightApproximationMor`: contravariant finiteness typeclass and chosen right approximations.
- `PaperLib.CategoryTheory.ObjectProperty.IsCovariantlyFinite`, `leftApproximationObj`,
  `leftApproximationMor`: covariant finiteness typeclass and chosen left approximations.
- `PaperLib.CategoryTheory.ObjectProperty.IsFunctoriallyFinite`: functorial finiteness typeclass
  combining contravariant and covariant finiteness.
-/

public section

namespace PaperLib.CategoryTheory.ObjectProperty

universe v v' u u'

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
  _root_.CategoryTheory.ObjectProperty ZeroObject Opposite

section RightAndLeftApproximations
variable {C : Type u} [Category.{v} C]

/-- Given an object property `P` on a category `C`, a morphism `f : A ⟶ X` is a right
`P`-approximation of `X` if `P A` holds and every morphism `g : A' ⟶ X` from an object `A'`
satisfying `P A'` factors as `h ≫ f = g` for some `h : A' ⟶ A`. -/
@[expose] def IsRightApproximation (P : ObjectProperty C) {A X : C} (f : A ⟶ X) : Prop :=
  P A ∧ ∀ ⦃A' : C⦄, P A' → ∀ (g : A' ⟶ X), ∃ h : A' ⟶ A, h ≫ f = g

/-- Propositional equality unfolding `IsRightApproximation P f` for `f : A ⟶ X` into `P A` and
factorization of every `g : A' ⟶ X` with `P A'` through `f`. -/
lemma isRightApproximation_def (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    IsRightApproximation P f = (P A ∧ ∀ ⦃A' : C⦄, P A' → ∀ g : A' ⟶ X, ∃ h, h ≫ f = g) := rfl

/-- A morphism `f : A ⟶ X` is a right `P`-approximation if and only if `P A` holds and every
`g : A' ⟶ X` with `P A'` factors as `h ≫ f = g`. -/
@[grind =] lemma isRightApproximation_iff (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    IsRightApproximation P f ↔ P A ∧ ∀ ⦃A' : C⦄, P A' → ∀ g : A' ⟶ X, ∃ h, h ≫ f = g := Iff.rfl

/-- The source of a right `P`-approximation satisfies `P`. -/
lemma IsRightApproximation.prop {P : ObjectProperty C} {A X : C} {f : A ⟶ X}
    (hf : IsRightApproximation P f) : P A := hf.1

/-- Every morphism `g : A' ⟶ X` with `P A'` factors through a right `P`-approximation `f`. -/
lemma IsRightApproximation.exists_comp_eq {P : ObjectProperty C} {A X : C} {f : A ⟶ X}
    (hf : IsRightApproximation P f) {A' : C} (hA' : P A') (g : A' ⟶ X) :
    ∃ h : A' ⟶ A, h ≫ f = g := hf.2 hA' g

/-- Chosen lift of `g : A' ⟶ X` (`P A'`) along a right `P`-approximation `f : A ⟶ X`. -/
noncomputable def IsRightApproximation.lift {P : ObjectProperty C} {A X : C} {f : A ⟶ X}
    (hf : IsRightApproximation P f) {A' : C} (hA' : P A') (g : A' ⟶ X) : A' ⟶ A :=
  (hf.exists_comp_eq hA' g).choose

/-- Definitional characterization of `hf.lift hA' g` as the chosen factorization witness from
`hf.exists_comp_eq hA' g`. -/
lemma IsRightApproximation.lift_def {P : ObjectProperty C} {A X : C} {f : A ⟶ X}
    (hf : IsRightApproximation P f) {A' : C} (hA' : P A') (g : A' ⟶ X) :
    hf.lift hA' g = (hf.exists_comp_eq hA' g).choose := by rfl

/-- Composing the chosen lift `hf.lift hA' g` with a right `P`-approximation `f : A ⟶ X`
recovers `g : A' ⟶ X`. -/
@[reassoc (attr := simp), simp, grind =]
lemma IsRightApproximation.lift_comp {P : ObjectProperty C} {A X : C} {f : A ⟶ X}
    (hf : IsRightApproximation P f) {A' : C} (hA' : P A') (g : A' ⟶ X) :
    hf.lift hA' g ≫ f = g := (hf.exists_comp_eq hA' g).choose_spec

/-- Given an object property `P` on a category `C`, a morphism `f : X ⟶ B` is a left
`P`-approximation of `X` if `P B` holds and every morphism `g : X ⟶ B'` into an object `B'`
satisfying `P B'` factors as `f ≫ h = g` for some `h : B ⟶ B'`. -/
@[expose] def IsLeftApproximation (P : ObjectProperty C) {X B : C} (f : X ⟶ B) : Prop :=
  P B ∧ ∀ ⦃B' : C⦄, P B' → ∀ (g : X ⟶ B'), ∃ h : B ⟶ B', f ≫ h = g

/-- Propositional equality unfolding `IsLeftApproximation P f` for `f : X ⟶ B` into `P B` and
factorization of every `g : X ⟶ B'` with `P B'` through `f`. -/
lemma isLeftApproximation_def (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    IsLeftApproximation P f = (P B ∧ ∀ ⦃B' : C⦄, P B' → ∀ g : X ⟶ B', ∃ h, f ≫ h = g) := rfl

/-- A morphism `f : X ⟶ B` is a left `P`-approximation if and only if `P B` holds and every
`g : X ⟶ B'` with `P B'` factors as `f ≫ h = g`. -/
@[grind =] lemma isLeftApproximation_iff (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    IsLeftApproximation P f ↔ P B ∧ ∀ ⦃B' : C⦄, P B' → ∀ g : X ⟶ B', ∃ h, f ≫ h = g := Iff.rfl

/-- The target of a left `P`-approximation satisfies `P`. -/
lemma IsLeftApproximation.prop {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsLeftApproximation P f) : P B := hf.1

/-- Every morphism `g : X ⟶ B'` with `P B'` factors through a left `P`-approximation `f`. -/
lemma IsLeftApproximation.exists_comp_eq {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsLeftApproximation P f) {B' : C} (hB' : P B') (g : X ⟶ B') :
    ∃ h : B ⟶ B', f ≫ h = g := hf.2 hB' g

/-- Chosen descent of `g : X ⟶ B'` (`P B'`) along a left `P`-approximation `f : X ⟶ B`. -/
noncomputable def IsLeftApproximation.desc {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsLeftApproximation P f) {B' : C} (hB' : P B') (g : X ⟶ B') : B ⟶ B' :=
  (hf.exists_comp_eq hB' g).choose

/-- Definitional characterization of `hf.desc hB' g` as the chosen factorization witness from
`hf.exists_comp_eq hB' g`. -/
lemma IsLeftApproximation.desc_def {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsLeftApproximation P f) {B' : C} (hB' : P B') (g : X ⟶ B') :
    hf.desc hB' g = (hf.exists_comp_eq hB' g).choose := by rfl

/-- Precomposing the chosen descent `hf.desc hB' g` with a left `P`-approximation `f : X ⟶ B`
recovers `g : X ⟶ B'`. -/
@[reassoc (attr := simp), simp, grind =]
lemma IsLeftApproximation.comp_desc {P : ObjectProperty C} {X B : C} {f : X ⟶ B}
    (hf : IsLeftApproximation P f) {B' : C} (hB' : P B') (g : X ⟶ B') :
    f ≫ hf.desc hB' g = g := (hf.exists_comp_eq hB' g).choose_spec

/-- For any `X` satisfying `P X`, `𝟙 X` is a right `P`-approximation of `X`. -/
lemma isRightApproximation_id {P : ObjectProperty C} {X : C} (hX : P X) :
    IsRightApproximation P (𝟙 X) := ⟨hX, fun _ _ g ↦ ⟨g, comp_id g⟩⟩

/-- For any `X` satisfying `P X`, `𝟙 X` is a left `P`-approximation of `X`. -/
lemma isLeftApproximation_id {P : ObjectProperty C} {X : C} (hX : P X) :
    IsLeftApproximation P (𝟙 X) := ⟨hX, fun _ _ g ↦ ⟨g, id_comp g⟩⟩

/-- `f.op` in `Cᵒᵖ` is a left `P.op`-approximation iff `f` is a right `P`-approximation in `C`. -/
@[simp high, grind =]
lemma isLeftApproximation_op_iff (P : ObjectProperty C) {A X : C} (f : A ⟶ X) :
    IsLeftApproximation P.op f.op ↔ IsRightApproximation P f := by
  refine ⟨fun ⟨hA, hf⟩ ↦ ⟨hA, fun A' hA' g ↦ ?_⟩, fun ⟨hA, hf⟩ ↦ ⟨hA, fun B' hB' g ↦ ?_⟩⟩
  · obtain ⟨h, hh⟩ := hf (B' := op A') hA' g.op; exact ⟨h.unop, Quiver.Hom.op_inj hh⟩
  · obtain ⟨h, hh⟩ := hf hB' g.unop; exact ⟨h.op, Quiver.Hom.unop_inj hh⟩

/-- `f.op` in `Cᵒᵖ` is a right `P.op`-approximation iff `f` is a left `P`-approximation in `C`. -/
@[simp high, grind =]
lemma isRightApproximation_op_iff (P : ObjectProperty C) {X B : C} (f : X ⟶ B) :
    IsRightApproximation P.op f.op ↔ IsLeftApproximation P f := by
  refine ⟨fun ⟨hB, hf⟩ ↦ ⟨hB, fun B' hB' g ↦ ?_⟩, fun ⟨hB, hf⟩ ↦ ⟨hB, fun A' hA' g ↦ ?_⟩⟩
  · obtain ⟨h, hh⟩ := hf (A' := op B') hB' g.op; exact ⟨h.unop, Quiver.Hom.op_inj hh⟩
  · obtain ⟨h, hh⟩ := hf hA' g.unop; exact ⟨h.op, Quiver.Hom.unop_inj hh⟩

/-- `f.unop` in `C` is a left `P.unop`-approximation iff `f` is a right `P`-approximation
in `Cᵒᵖ`. -/
@[simp high, grind =]
lemma isLeftApproximation_unop_iff (P : ObjectProperty Cᵒᵖ) {X B : Cᵒᵖ} (f : X ⟶ B) :
    IsLeftApproximation P.unop f.unop ↔ IsRightApproximation P f := by
  rw [← isRightApproximation_op_iff, _root_.CategoryTheory.ObjectProperty.op_unop,
    Quiver.Hom.op_unop]

/-- `f.unop` in `C` is a right `P.unop`-approximation iff `f` is a left `P`-approximation
in `Cᵒᵖ`. -/
@[simp high, grind =]
lemma isRightApproximation_unop_iff (P : ObjectProperty Cᵒᵖ) {A X : Cᵒᵖ} (f : A ⟶ X) :
    IsRightApproximation P.unop f.unop ↔ IsLeftApproximation P f := by
  rw [← isLeftApproximation_op_iff, _root_.CategoryTheory.ObjectProperty.op_unop,
    Quiver.Hom.op_unop]

/-- Stability of right `P`-approximations along isomorphisms when `P` is isomorphism-closed. -/
lemma IsRightApproximation.of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A₁ X₁ A₂ X₂ : C} {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂} (hf₁ : IsRightApproximation P f₁)
    (eA : A₁ ≅ A₂) (eX : X₁ ≅ X₂) (comm : eA.hom ≫ f₂ = f₁ ≫ eX.hom) :
    IsRightApproximation P f₂ := by
  refine ⟨P.prop_of_iso eA hf₁.prop, fun A' hA' g ↦ ⟨hf₁.lift hA' (g ≫ eX.inv) ≫ eA.hom, ?_⟩⟩
  rw [assoc, comm, ← assoc, hf₁.lift_comp, assoc, eX.inv_hom_id, comp_id]

/-- Isomorphism invariance of `IsRightApproximation` when `P` is closed under isomorphisms. -/
lemma isRightApproximation_iff_of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {A₁ X₁ A₂ X₂ : C} {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂}
    (eA : A₁ ≅ A₂) (eX : X₁ ≅ X₂) (comm : eA.hom ≫ f₂ = f₁ ≫ eX.hom) :
    IsRightApproximation P f₁ ↔ IsRightApproximation P f₂ := by
  refine ⟨fun hf₁ ↦ hf₁.of_iso eA eX comm, fun hf₂ ↦ hf₂.of_iso eA.symm eX.symm ?_⟩
  simp only [Iso.symm_hom]
  rw [← cancel_epi eA.hom, ← assoc, eA.hom_inv_id, id_comp, ← cancel_mono eX.hom, assoc, assoc,
    eX.inv_hom_id, comp_id, comm]

/-- Stability of left `P`-approximations along isomorphisms when `P` is isomorphism-closed. -/
lemma IsLeftApproximation.of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X₁ B₁ X₂ B₂ : C} {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂} (hf₁ : IsLeftApproximation P f₁)
    (eX : X₁ ≅ X₂) (eB : B₁ ≅ B₂) (comm : eX.hom ≫ f₂ = f₁ ≫ eB.hom) :
    IsLeftApproximation P f₂ := by
  refine ⟨P.prop_of_iso eB hf₁.prop, fun B' hB' g ↦ ⟨eB.inv ≫ hf₁.desc hB' (eX.hom ≫ g), ?_⟩⟩
  have hcomm : f₂ ≫ eB.inv = eX.inv ≫ f₁ := by
    rw [← cancel_epi eX.hom, ← assoc, comm, assoc, eB.hom_inv_id, comp_id, ← assoc,
      eX.hom_inv_id, id_comp]
  rw [← assoc, hcomm, assoc, hf₁.comp_desc, ← assoc, eX.inv_hom_id, id_comp]

/-- Isomorphism invariance of `IsLeftApproximation` when `P` is closed under isomorphisms. -/
lemma isLeftApproximation_iff_of_iso {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms]
    {X₁ B₁ X₂ B₂ : C} {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
    (eX : X₁ ≅ X₂) (eB : B₁ ≅ B₂) (comm : eX.hom ≫ f₂ = f₁ ≫ eB.hom) :
    IsLeftApproximation P f₁ ↔ IsLeftApproximation P f₂ := by
  refine ⟨fun hf₁ ↦ hf₁.of_iso eX eB comm, fun hf₂ ↦ hf₂.of_iso eX.symm eB.symm ?_⟩
  simp only [Iso.symm_hom]
  rw [← cancel_epi eX.hom, ← assoc, eX.hom_inv_id, id_comp, ← cancel_mono eB.hom, assoc, assoc,
    eB.inv_hom_id, comp_id, comm]

/-- If `X` is a retract of `Y` and `f : A ⟶ Y` is a right `P`-approximation of `Y`, then
`f ≫ r.r : A ⟶ X` is a right `P`-approximation of `X`. -/
lemma IsRightApproximation.of_retract {P : ObjectProperty C} {A X Y : C} {f : A ⟶ Y}
    (hf : IsRightApproximation P f) (r : Retract X Y) : IsRightApproximation P (f ≫ r.r) := by
  refine ⟨hf.prop, fun A' hA' g ↦ ⟨hf.lift hA' (g ≫ r.i), ?_⟩⟩
  rw [← assoc, hf.lift_comp, assoc, r.retract, comp_id]

/-- If `X` is a retract of `Y` and `f : Y ⟶ B` is a left `P`-approximation of `Y`, then
`r.i ≫ f : X ⟶ B` is a left `P`-approximation of `X`. -/
lemma IsLeftApproximation.of_retract {P : ObjectProperty C} {X Y B : C} {f : Y ⟶ B}
    (hf : IsLeftApproximation P f) (r : Retract X Y) : IsLeftApproximation P (r.i ≫ f) := by
  refine ⟨hf.prop, fun B' hB' g ↦ ⟨hf.desc hB' (r.r ≫ g), ?_⟩⟩
  rw [assoc, hf.comp_desc, ← assoc, r.retract, id_comp]

/-- If `Y` admits a right `P`-approximation and `X` is a retract of `Y`, then `X` admits one. -/
lemma exists_isRightApproximation_of_retract {P : ObjectProperty C} {X Y : C}
    (hY : ∃ A : C, ∃ f : A ⟶ Y, IsRightApproximation P f) (r : Retract X Y) :
    ∃ A : C, ∃ f : A ⟶ X, IsRightApproximation P f :=
  let ⟨A, f, hf⟩ := hY; ⟨A, f ≫ r.r, hf.of_retract r⟩

/-- If `Y` admits a left `P`-approximation and `X` is a retract of `Y`, then `X` admits one. -/
lemma exists_isLeftApproximation_of_retract {P : ObjectProperty C} {X Y : C}
    (hY : ∃ B : C, ∃ f : Y ⟶ B, IsLeftApproximation P f) (r : Retract X Y) :
    ∃ B : C, ∃ f : X ⟶ B, IsLeftApproximation P f :=
  let ⟨B, f, hf⟩ := hY; ⟨B, r.i ≫ f, hf.of_retract r⟩

end RightAndLeftApproximations

section ZeroAndBiproductApproximations
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a category with zero morphisms, `0 : A ⟶ X` with `P A` and `IsZero X` is a right
`P`-approximation of `X`. -/
lemma isRightApproximation_zero_of_isZero_target {P : ObjectProperty C} {A X : C}
    (hA : P A) (hX : IsZero X) : IsRightApproximation P (0 : A ⟶ X) :=
  ⟨hA, fun _ _ g ↦ ⟨0, hX.eq_of_tgt _ g⟩⟩

/-- In a category with zero morphisms, `0 : X ⟶ B` with `IsZero X` and `P B` is a left
`P`-approximation of `X`. -/
lemma isLeftApproximation_zero_of_isZero_source {P : ObjectProperty C} {X B : C}
    (hX : IsZero X) (hB : P B) : IsLeftApproximation P (0 : X ⟶ B) :=
  ⟨hB, fun _ _ g ↦ ⟨0, hX.eq_of_src _ g⟩⟩

/-- In a category with a zero object and zero morphisms, when `P` contains zero and is
isomorphism-closed, `0 : (0 : C) ⟶ X` is a right `P`-approximation of any zero object `X`. -/
lemma isRightApproximation_zero_of_isZero (P : ObjectProperty C) [HasZeroObject C]
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] {X : C} (hX : IsZero X) :
    IsRightApproximation P (0 : (0 : C) ⟶ X) :=
  isRightApproximation_zero_of_isZero_target P.prop_zero hX

/-- In a category with a zero object and zero morphisms, when `P` contains zero and is
isomorphism-closed, `0 : X ⟶ (0 : C)` is a left `P`-approximation of any zero object `X`. -/
lemma isLeftApproximation_zero_of_isZero (P : ObjectProperty C) [HasZeroObject C]
    [P.ContainsZero] [P.IsClosedUnderIsomorphisms] {X : C} (hX : IsZero X) :
    IsLeftApproximation P (0 : X ⟶ (0 : C)) :=
  isLeftApproximation_zero_of_isZero_source hX P.prop_zero

/-- In a category with zero morphisms and binary biproducts `A₁ ⊞ A₂` and `X₁ ⊞ X₂`,
`biprod.map f₁ f₂` of right `P`-approximations is a right `P`-approximation if `P (A₁ ⊞ A₂)`. -/
lemma IsRightApproximation.biprodMap_of_prop {P : ObjectProperty C}
    {A₁ X₁ A₂ X₂ : C} [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct X₁ X₂]
    {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂}
    (hf₁ : IsRightApproximation P f₁) (hf₂ : IsRightApproximation P f₂) (hA : P (A₁ ⊞ A₂)) :
    IsRightApproximation P (biprod.map f₁ f₂) := by
  refine ⟨hA, fun A' hA' g ↦
    ⟨biprod.lift (hf₁.lift hA' (g ≫ biprod.fst)) (hf₂.lift hA' (g ≫ biprod.snd)), ?_⟩⟩
  apply biprod.hom_ext
  · rw [assoc, biprod.map_fst, biprod.lift_fst_assoc, hf₁.lift_comp]
  · rw [assoc, biprod.map_snd, biprod.lift_snd_assoc, hf₂.lift_comp]

/-- In a category with zero morphisms and binary biproducts `A₁ ⊞ A₂` and `X₁ ⊞ X₂`, if `P` is
closed under binary products, `biprod.map f₁ f₂` of right `P`-approximations is a right
`P`-approximation. -/
lemma IsRightApproximation.biprodMap {P : ObjectProperty C} [P.IsClosedUnderBinaryProducts]
    {A₁ X₁ A₂ X₂ : C} [HasBinaryBiproduct A₁ A₂] [HasBinaryBiproduct X₁ X₂]
    {f₁ : A₁ ⟶ X₁} {f₂ : A₂ ⟶ X₂}
    (hf₁ : IsRightApproximation P f₁) (hf₂ : IsRightApproximation P f₂) :
    IsRightApproximation P (biprod.map f₁ f₂) :=
  hf₁.biprodMap_of_prop hf₂ (P.prop_biprod_of_isClosedUnderBinaryProducts hf₁.prop hf₂.prop)

/-- In a category with zero morphisms and binary biproducts `X₁ ⊞ X₂` and `B₁ ⊞ B₂`,
`biprod.map f₁ f₂` of left `P`-approximations is a left `P`-approximation if `P (B₁ ⊞ B₂)`. -/
lemma IsLeftApproximation.biprodMap_of_prop {P : ObjectProperty C}
    {X₁ B₁ X₂ B₂ : C} [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct B₁ B₂]
    {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
    (hf₁ : IsLeftApproximation P f₁) (hf₂ : IsLeftApproximation P f₂) (hB : P (B₁ ⊞ B₂)) :
    IsLeftApproximation P (biprod.map f₁ f₂) := by
  refine ⟨hB, fun B' hB' g ↦
    ⟨biprod.desc (hf₁.desc hB' (biprod.inl ≫ g)) (hf₂.desc hB' (biprod.inr ≫ g)), ?_⟩⟩
  apply biprod.hom_ext'
  · rw [biprod.inl_map_assoc, biprod.inl_desc, hf₁.comp_desc]
  · rw [biprod.inr_map_assoc, biprod.inr_desc, hf₂.comp_desc]

/-- In a category with zero morphisms and binary biproducts `X₁ ⊞ X₂` and `B₁ ⊞ B₂`, if `P` is
closed under binary products, `biprod.map f₁ f₂` of left `P`-approximations is a left
`P`-approximation. -/
lemma IsLeftApproximation.biprodMap {P : ObjectProperty C} [P.IsClosedUnderBinaryProducts]
    {X₁ B₁ X₂ B₂ : C} [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct B₁ B₂]
    {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
    (hf₁ : IsLeftApproximation P f₁) (hf₂ : IsLeftApproximation P f₂) :
    IsLeftApproximation P (biprod.map f₁ f₂) :=
  hf₁.biprodMap_of_prop hf₂ (P.prop_biprod_of_isClosedUnderBinaryProducts hf₁.prop hf₂.prop)

/-- In a category with zero morphisms and binary biproducts `X₁ ⊞ X₂` and `B₁ ⊞ B₂`, if `P` is
closed under binary coproducts, `biprod.map f₁ f₂` of left `P`-approximations is a left
`P`-approximation. -/
lemma IsLeftApproximation.biprodMap_of_isClosedUnderBinaryCoproducts {P : ObjectProperty C}
    [P.IsClosedUnderBinaryCoproducts] {X₁ B₁ X₂ B₂ : C} [HasBinaryBiproduct X₁ X₂]
    [HasBinaryBiproduct B₁ B₂] {f₁ : X₁ ⟶ B₁} {f₂ : X₂ ⟶ B₂}
    (hf₁ : IsLeftApproximation P f₁) (hf₂ : IsLeftApproximation P f₂) :
    IsLeftApproximation P (biprod.map f₁ f₂) :=
  hf₁.biprodMap_of_prop hf₂
    (P.prop_of_isColimit_binaryCofan (BinaryBiproduct.isColimit B₁ B₂) hf₁.prop hf₂.prop)

end ZeroAndBiproductApproximations

section FunctoriallyFinite
variable {C : Type u} [Category.{v} C]

/-- An object property `P` on `C` is contravariantly finite if every object `X : C` admits a right
`P`-approximation `f : A ⟶ X`. -/
class IsContravariantlyFinite (P : ObjectProperty C) : Prop where
  /-- Every object of `C` admits a right `P`-approximation. -/
  exists_rightApproximation (X : C) : ∃ A : C, ∃ f : A ⟶ X, IsRightApproximation P f

/-- An object property `P` on `C` is contravariantly finite if and only if every object `X : C`
admits a right `P`-approximation `f : A ⟶ X`. -/
lemma isContravariantlyFinite_iff (P : ObjectProperty C) :
    IsContravariantlyFinite P ↔ ∀ X : C, ∃ A : C, ∃ f : A ⟶ X, IsRightApproximation P f :=
  ⟨fun h ↦ h.exists_rightApproximation, fun h ↦ ⟨h⟩⟩

/-- Every object `X : C` admits a right `P`-approximation when `P` is contravariantly finite. -/
lemma exists_isRightApproximation (P : ObjectProperty C) [IsContravariantlyFinite P] (X : C) :
    ∃ A : C, ∃ f : A ⟶ X, IsRightApproximation P f :=
  IsContravariantlyFinite.exists_rightApproximation X

/-- Chosen right `P`-approximating object of `X` for a contravariantly finite property `P`. -/
@[expose] noncomputable def rightApproximationObj (P : ObjectProperty C)
    [IsContravariantlyFinite P] (X : C) : C := (exists_isRightApproximation P X).choose

/-- Definitional characterization of `rightApproximationObj P X` as the chosen approximating
object from `exists_isRightApproximation P X`. -/
lemma rightApproximationObj_def (P : ObjectProperty C) [IsContravariantlyFinite P] (X : C) :
    rightApproximationObj P X = (exists_isRightApproximation P X).choose := by rfl

/-- Chosen right `P`-approximation morphism `rightApproximationObj P X ⟶ X`. -/
noncomputable def rightApproximationMor (P : ObjectProperty C) [IsContravariantlyFinite P]
    (X : C) : rightApproximationObj P X ⟶ X :=
  (exists_isRightApproximation P X).choose_spec.choose

/-- Definitional characterization of `rightApproximationMor P X` as the chosen right
`P`-approximation morphism from `exists_isRightApproximation P X`. -/
lemma rightApproximationMor_def (P : ObjectProperty C) [IsContravariantlyFinite P] (X : C) :
    rightApproximationMor P X = (exists_isRightApproximation P X).choose_spec.choose := by rfl

/-- The chosen morphism `rightApproximationMor P X` is a right `P`-approximation of `X`. -/
lemma isRightApproximation_rightApproximationMor (P : ObjectProperty C)
    [IsContravariantlyFinite P] (X : C) :
    IsRightApproximation P (rightApproximationMor P X) :=
  (exists_isRightApproximation P X).choose_spec.choose_spec

/-- The chosen right `P`-approximating object `rightApproximationObj P X` satisfies `P`. -/
lemma prop_rightApproximationObj (P : ObjectProperty C) [IsContravariantlyFinite P] (X : C) :
    P (rightApproximationObj P X) := (isRightApproximation_rightApproximationMor P X).prop

/-- An object property `P` on `C` is covariantly finite if every object `X : C` admits a left
`P`-approximation `f : X ⟶ B`. -/
class IsCovariantlyFinite (P : ObjectProperty C) : Prop where
  /-- Every object of `C` admits a left `P`-approximation. -/
  exists_leftApproximation (X : C) : ∃ B : C, ∃ f : X ⟶ B, IsLeftApproximation P f

/-- An object property `P` on `C` is covariantly finite if and only if every object `X : C`
admits a left `P`-approximation `f : X ⟶ B`. -/
lemma isCovariantlyFinite_iff (P : ObjectProperty C) :
    IsCovariantlyFinite P ↔ ∀ X : C, ∃ B : C, ∃ f : X ⟶ B, IsLeftApproximation P f :=
  ⟨fun h ↦ h.exists_leftApproximation, fun h ↦ ⟨h⟩⟩

/-- Every object `X : C` admits a left `P`-approximation when `P` is covariantly finite. -/
lemma exists_isLeftApproximation (P : ObjectProperty C) [IsCovariantlyFinite P] (X : C) :
    ∃ B : C, ∃ f : X ⟶ B, IsLeftApproximation P f :=
  IsCovariantlyFinite.exists_leftApproximation X

/-- Chosen left `P`-approximating object of `X` for a covariantly finite property `P`. -/
@[expose] noncomputable def leftApproximationObj (P : ObjectProperty C) [IsCovariantlyFinite P]
    (X : C) : C := (exists_isLeftApproximation P X).choose

/-- Definitional characterization of `leftApproximationObj P X` as the chosen approximating
object from `exists_isLeftApproximation P X`. -/
lemma leftApproximationObj_def (P : ObjectProperty C) [IsCovariantlyFinite P] (X : C) :
    leftApproximationObj P X = (exists_isLeftApproximation P X).choose := by rfl

/-- Chosen left `P`-approximation morphism `X ⟶ leftApproximationObj P X`. -/
noncomputable def leftApproximationMor (P : ObjectProperty C) [IsCovariantlyFinite P]
    (X : C) : X ⟶ leftApproximationObj P X :=
  (exists_isLeftApproximation P X).choose_spec.choose

/-- Definitional characterization of `leftApproximationMor P X` as the chosen left
`P`-approximation morphism from `exists_isLeftApproximation P X`. -/
lemma leftApproximationMor_def (P : ObjectProperty C) [IsCovariantlyFinite P] (X : C) :
    leftApproximationMor P X = (exists_isLeftApproximation P X).choose_spec.choose := by rfl

/-- The chosen morphism `leftApproximationMor P X` is a left `P`-approximation of `X`. -/
lemma isLeftApproximation_leftApproximationMor (P : ObjectProperty C)
    [IsCovariantlyFinite P] (X : C) : IsLeftApproximation P (leftApproximationMor P X) :=
  (exists_isLeftApproximation P X).choose_spec.choose_spec

/-- The chosen left `P`-approximating object `leftApproximationObj P X` satisfies `P`. -/
lemma prop_leftApproximationObj (P : ObjectProperty C) [IsCovariantlyFinite P] (X : C) :
    P (leftApproximationObj P X) := (isLeftApproximation_leftApproximationMor P X).prop

/-- An object property `P` on `C` is functorially finite if it is both contravariantly finite and
covariantly finite. -/
class IsFunctoriallyFinite (P : ObjectProperty C) : Prop
    extends IsContravariantlyFinite P, IsCovariantlyFinite P

/-- An object property `P` on `C` is functorially finite if and only if it is both contravariantly
finite and covariantly finite. -/
lemma isFunctoriallyFinite_iff (P : ObjectProperty C) :
    IsFunctoriallyFinite P ↔ IsContravariantlyFinite P ∧ IsCovariantlyFinite P :=
  ⟨fun h ↦ ⟨h.toIsContravariantlyFinite, h.toIsCovariantlyFinite⟩, fun ⟨_, _⟩ ↦ {}⟩

/-- If `P` is covariantly finite on `C`, then `P.op` is contravariantly finite on `Cᵒᵖ`. -/
instance instIsContravariantlyFiniteOp (P : ObjectProperty C) [IsCovariantlyFinite P] :
    IsContravariantlyFinite P.op where
  exists_rightApproximation X :=
    ⟨op (leftApproximationObj P X.unop), (leftApproximationMor P X.unop).op,
      (isRightApproximation_op_iff P _).mpr (isLeftApproximation_leftApproximationMor P X.unop)⟩

/-- If `P` is contravariantly finite on `C`, then `P.op` is covariantly finite on `Cᵒᵖ`. -/
instance instIsCovariantlyFiniteOp (P : ObjectProperty C) [IsContravariantlyFinite P] :
    IsCovariantlyFinite P.op where
  exists_leftApproximation X :=
    ⟨op (rightApproximationObj P X.unop), (rightApproximationMor P X.unop).op,
      (isLeftApproximation_op_iff P _).mpr (isRightApproximation_rightApproximationMor P X.unop)⟩

/-- If `P` is functorially finite on `C`, then `P.op` is functorially finite on `Cᵒᵖ`. -/
instance instIsFunctoriallyFiniteOp (P : ObjectProperty C) [IsFunctoriallyFinite P] :
    IsFunctoriallyFinite P.op where

/-- If `P` is covariantly finite on `Cᵒᵖ`, then `P.unop` is contravariantly finite on `C`. -/
instance instIsContravariantlyFiniteUnop (P : ObjectProperty Cᵒᵖ) [IsCovariantlyFinite P] :
    IsContravariantlyFinite P.unop where
  exists_rightApproximation X :=
    ⟨(leftApproximationObj P (op X)).unop, (leftApproximationMor P (op X)).unop,
      (isRightApproximation_unop_iff P _).mpr (isLeftApproximation_leftApproximationMor P (op X))⟩

/-- If `P` is contravariantly finite on `Cᵒᵖ`, then `P.unop` is covariantly finite on `C`. -/
instance instIsCovariantlyFiniteUnop (P : ObjectProperty Cᵒᵖ) [IsContravariantlyFinite P] :
    IsCovariantlyFinite P.unop where
  exists_leftApproximation X :=
    ⟨(rightApproximationObj P (op X)).unop, (rightApproximationMor P (op X)).unop,
      (isLeftApproximation_unop_iff P _).mpr (isRightApproximation_rightApproximationMor P (op X))⟩

/-- If `P` is functorially finite on `Cᵒᵖ`, then `P.unop` is functorially finite on `C`. -/
instance instIsFunctoriallyFiniteUnop (P : ObjectProperty Cᵒᵖ) [IsFunctoriallyFinite P] :
    IsFunctoriallyFinite P.unop where

/-- Opposite duality between contravariant finiteness of `P.op` and covariant finiteness of `P`. -/
@[grind =] theorem isContravariantlyFinite_op_iff (P : ObjectProperty C) :
    IsContravariantlyFinite P.op ↔ IsCovariantlyFinite P :=
  ⟨fun _ ↦ (inferInstance : IsCovariantlyFinite P.op.unop), fun _ ↦ inferInstance⟩

/-- Opposite duality between covariant finiteness of `P.op` and contravariant finiteness of `P`. -/
@[grind =] theorem isCovariantlyFinite_op_iff (P : ObjectProperty C) :
    IsCovariantlyFinite P.op ↔ IsContravariantlyFinite P :=
  ⟨fun _ ↦ (inferInstance : IsContravariantlyFinite P.op.unop), fun _ ↦ inferInstance⟩

/-- Opposite invariance of functorial finiteness for `P.op`. -/
@[grind =] theorem isFunctoriallyFinite_op_iff (P : ObjectProperty C) :
    IsFunctoriallyFinite P.op ↔ IsFunctoriallyFinite P :=
  ⟨fun _ ↦ (inferInstance : IsFunctoriallyFinite P.op.unop), fun _ ↦ inferInstance⟩

/-- Opposite duality between contravariant finiteness of `P.unop` and covariant finiteness. -/
@[grind =] theorem isContravariantlyFinite_unop_iff (P : ObjectProperty Cᵒᵖ) :
    IsContravariantlyFinite P.unop ↔ IsCovariantlyFinite P :=
  ⟨fun _ ↦ (inferInstance : IsCovariantlyFinite P.unop.op), fun _ ↦ inferInstance⟩

/-- Opposite duality between covariant finiteness of `P.unop` and contravariant finiteness. -/
@[grind =] theorem isCovariantlyFinite_unop_iff (P : ObjectProperty Cᵒᵖ) :
    IsCovariantlyFinite P.unop ↔ IsContravariantlyFinite P :=
  ⟨fun _ ↦ (inferInstance : IsContravariantlyFinite P.unop.op), fun _ ↦ inferInstance⟩

/-- Opposite invariance of functorial finiteness for `P.unop`. -/
@[grind =] theorem isFunctoriallyFinite_unop_iff (P : ObjectProperty Cᵒᵖ) :
    IsFunctoriallyFinite P.unop ↔ IsFunctoriallyFinite P :=
  ⟨fun _ ↦ (inferInstance : IsFunctoriallyFinite P.unop.op), fun _ ↦ inferInstance⟩

/-- Contravariant finiteness is invariant under isomorphism closure. -/
@[grind =] theorem isContravariantlyFinite_isoClosure_iff (P : ObjectProperty C) :
    IsContravariantlyFinite P.isoClosure ↔ IsContravariantlyFinite P := by
  simp only [isContravariantlyFinite_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · obtain ⟨A, f, ⟨⟨A₀, hA₀, ⟨e⟩⟩, hf⟩⟩ := h X
    refine ⟨A₀, e.inv ≫ f, hA₀, fun A' hA' g ↦ ?_⟩
    obtain ⟨k, hk⟩ := hf (P.le_isoClosure A' hA') g
    exact ⟨k ≫ e.hom, by rw [assoc, Iso.hom_inv_id_assoc, hk]⟩
  · obtain ⟨A, f, hf⟩ := h X
    refine ⟨A, f, P.le_isoClosure A hf.prop, fun A' ⟨A₀, hA₀, ⟨e⟩⟩ g ↦ ?_⟩
    exact ⟨e.hom ≫ hf.lift hA₀ (e.inv ≫ g), by rw [assoc, hf.lift_comp, Iso.hom_inv_id_assoc]⟩

/-- The isomorphism closure of a contravariantly finite property is contravariantly finite. -/
instance instIsContravariantlyFiniteIsoClosure (P : ObjectProperty C)
    [IsContravariantlyFinite P] : IsContravariantlyFinite P.isoClosure :=
  (isContravariantlyFinite_isoClosure_iff P).mpr inferInstance

/-- Covariant finiteness is invariant under isomorphism closure. -/
@[grind =] theorem isCovariantlyFinite_isoClosure_iff (P : ObjectProperty C) :
    IsCovariantlyFinite P.isoClosure ↔ IsCovariantlyFinite P := by
  rw [← isContravariantlyFinite_op_iff, op_isoClosure, isContravariantlyFinite_isoClosure_iff,
    isContravariantlyFinite_op_iff]

/-- The isomorphism closure of a covariantly finite property is covariantly finite. -/
instance instIsCovariantlyFiniteIsoClosure (P : ObjectProperty C) [IsCovariantlyFinite P] :
    IsCovariantlyFinite P.isoClosure :=
  (isCovariantlyFinite_isoClosure_iff P).mpr inferInstance

/-- Functorial finiteness is invariant under isomorphism closure. -/
@[grind =] theorem isFunctoriallyFinite_isoClosure_iff (P : ObjectProperty C) :
    IsFunctoriallyFinite P.isoClosure ↔ IsFunctoriallyFinite P := by
  rw [isFunctoriallyFinite_iff, isFunctoriallyFinite_iff,
    isContravariantlyFinite_isoClosure_iff, isCovariantlyFinite_isoClosure_iff]

/-- The isomorphism closure of a functorially finite property is functorially finite. -/
instance instIsFunctoriallyFiniteIsoClosure (P : ObjectProperty C) [IsFunctoriallyFinite P] :
    IsFunctoriallyFinite P.isoClosure where

/-- Contravariant finiteness is invariant under retract closure. -/
@[grind =] theorem isContravariantlyFinite_retractClosure_iff (P : ObjectProperty C) :
    IsContravariantlyFinite P.retractClosure ↔ IsContravariantlyFinite P := by
  simp only [isContravariantlyFinite_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · obtain ⟨A, f, ⟨⟨A₀, hA₀, ⟨r⟩⟩, hf⟩⟩ := h X
    refine ⟨A₀, r.r ≫ f, hA₀, fun A' hA' g ↦ ?_⟩
    obtain ⟨k, hk⟩ := hf (P.le_retractClosure A' hA') g
    exact ⟨k ≫ r.i, by rw [assoc, ← assoc r.i, r.retract, id_comp, hk]⟩
  · obtain ⟨A, f, hf⟩ := h X
    refine ⟨A, f, P.le_retractClosure A hf.prop, fun A' ⟨A₀, hA₀, ⟨r⟩⟩ g ↦ ?_⟩
    exact ⟨r.i ≫ hf.lift hA₀ (r.r ≫ g), by rw [assoc, hf.lift_comp, ← assoc, r.retract, id_comp]⟩

/-- The retract closure of a contravariantly finite property is contravariantly finite. -/
instance instIsContravariantlyFiniteRetractClosure (P : ObjectProperty C)
    [IsContravariantlyFinite P] : IsContravariantlyFinite P.retractClosure :=
  (isContravariantlyFinite_retractClosure_iff P).mpr inferInstance

/-- Covariant finiteness is invariant under retract closure. -/
@[grind =] theorem isCovariantlyFinite_retractClosure_iff (P : ObjectProperty C) :
    IsCovariantlyFinite P.retractClosure ↔ IsCovariantlyFinite P := by
  simp only [isCovariantlyFinite_iff]
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · obtain ⟨B, f, ⟨⟨B₀, hB₀, ⟨r⟩⟩, hf⟩⟩ := h X
    refine ⟨B₀, f ≫ r.i, hB₀, fun B' hB' g ↦ ?_⟩
    obtain ⟨k, hk⟩ := hf (P.le_retractClosure B' hB') g
    exact ⟨r.r ≫ k, by rw [assoc, ← assoc r.i, r.retract, id_comp, hk]⟩
  · obtain ⟨B, f, hf⟩ := h X
    refine ⟨B, f, P.le_retractClosure B hf.prop, fun B' ⟨B₀, hB₀, ⟨r⟩⟩ g ↦ ?_⟩
    exact ⟨hf.desc hB₀ (g ≫ r.i) ≫ r.r, by rw [← assoc, hf.comp_desc, assoc, r.retract, comp_id]⟩

/-- The retract closure of a covariantly finite property is covariantly finite. -/
instance instIsCovariantlyFiniteRetractClosure (P : ObjectProperty C) [IsCovariantlyFinite P] :
    IsCovariantlyFinite P.retractClosure :=
  (isCovariantlyFinite_retractClosure_iff P).mpr inferInstance

/-- Functorial finiteness is invariant under retract closure. -/
@[grind =] theorem isFunctoriallyFinite_retractClosure_iff (P : ObjectProperty C) :
    IsFunctoriallyFinite P.retractClosure ↔ IsFunctoriallyFinite P := by
  rw [isFunctoriallyFinite_iff, isFunctoriallyFinite_iff,
    isContravariantlyFinite_retractClosure_iff, isCovariantlyFinite_retractClosure_iff]

/-- The retract closure of a functorially finite property is functorially finite. -/
instance instIsFunctoriallyFiniteRetractClosure (P : ObjectProperty C) [IsFunctoriallyFinite P] :
    IsFunctoriallyFinite P.retractClosure where

end FunctoriallyFinite

section EquivalenceInvariance
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Pulling an isomorphism-closed contravariantly finite property back along an equivalence yields
a contravariantly finite property. -/
lemma IsContravariantlyFinite.inverseImage_of_equivalence (Q : ObjectProperty D)
    [Q.IsClosedUnderIsomorphisms] [IsContravariantlyFinite Q] (e : C ≌ D) :
    IsContravariantlyFinite (Q.inverseImage e.functor) where
  exists_rightApproximation X := by
    let B : D := rightApproximationObj Q (e.functor.obj X)
    let f : B ⟶ e.functor.obj X := rightApproximationMor Q (e.functor.obj X)
    have hf : IsRightApproximation Q f := isRightApproximation_rightApproximationMor Q _
    let A : C := e.inverse.obj B
    have hQA : (Q.inverseImage e.functor) A := Q.prop_of_iso (e.counitIso.app B).symm hf.prop
    refine ⟨A, e.functor.preimage ((e.counitIso.app B).hom ≫ f), hQA, fun A' hA' g ↦ ?_⟩
    have hQA' : Q (e.functor.obj A') := (prop_inverseImage_iff Q e.functor A').mp hA'
    refine ⟨e.functor.preimage (hf.lift hQA' (e.functor.map g) ≫ (e.counitIso.app B).inv), ?_⟩
    apply e.functor.map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, assoc,
      Iso.inv_hom_id_assoc, hf.lift_comp]

/-- Equivalence invariance of `IsContravariantlyFinite` under `inverseImage` for an
isomorphism-closed object property. -/
theorem isContravariantlyFinite_inverseImage_iff_of_equivalence (Q : ObjectProperty D)
    [Q.IsClosedUnderIsomorphisms] (e : C ≌ D) :
    IsContravariantlyFinite (Q.inverseImage e.functor) ↔ IsContravariantlyFinite Q := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ IsContravariantlyFinite.inverseImage_of_equivalence Q e⟩
  rw [← Q.inverseImage_functor_inverseImage_inverse e.symm]
  exact IsContravariantlyFinite.inverseImage_of_equivalence (Q.inverseImage e.functor) e.symm

/-- Pulling an isomorphism-closed covariantly finite property back along an equivalence yields a
covariantly finite property. -/
lemma IsCovariantlyFinite.inverseImage_of_equivalence (Q : ObjectProperty D)
    [Q.IsClosedUnderIsomorphisms] [IsCovariantlyFinite Q] (e : C ≌ D) :
    IsCovariantlyFinite (Q.inverseImage e.functor) :=
  (isContravariantlyFinite_op_iff (Q.inverseImage e.functor)).mp
    (IsContravariantlyFinite.inverseImage_of_equivalence Q.op e.op)

/-- Equivalence invariance of `IsCovariantlyFinite` under `inverseImage` for an
isomorphism-closed object property. -/
theorem isCovariantlyFinite_inverseImage_iff_of_equivalence (Q : ObjectProperty D)
    [Q.IsClosedUnderIsomorphisms] (e : C ≌ D) :
    IsCovariantlyFinite (Q.inverseImage e.functor) ↔ IsCovariantlyFinite Q := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ IsCovariantlyFinite.inverseImage_of_equivalence Q e⟩
  rw [← Q.inverseImage_functor_inverseImage_inverse e.symm]
  exact IsCovariantlyFinite.inverseImage_of_equivalence (Q.inverseImage e.functor) e.symm

/-- Equivalence invariance of `IsFunctoriallyFinite` under `inverseImage` for an
isomorphism-closed object property. -/
theorem isFunctoriallyFinite_inverseImage_iff_of_equivalence (Q : ObjectProperty D)
    [Q.IsClosedUnderIsomorphisms] (e : C ≌ D) :
    IsFunctoriallyFinite (Q.inverseImage e.functor) ↔ IsFunctoriallyFinite Q := by
  rw [isFunctoriallyFinite_iff, isFunctoriallyFinite_iff,
    isContravariantlyFinite_inverseImage_iff_of_equivalence Q e,
    isCovariantlyFinite_inverseImage_iff_of_equivalence Q e]

private lemma inverseImage_map_eq_isoClosure_of_full_faithful (P : ObjectProperty C)
    (F : C ⥤ D) [F.Full] [F.Faithful] : (P.map F).inverseImage F = P.isoClosure := by
  ext X
  exact ⟨fun ⟨A, hA, ⟨iso⟩⟩ ↦ ⟨A, hA, ⟨F.preimageIso iso.symm⟩⟩,
    fun ⟨A, hA, ⟨iso⟩⟩ ↦ ⟨A, hA, ⟨F.mapIso iso.symm⟩⟩⟩

/-- Equivalence invariance of `IsContravariantlyFinite` along essential image `P.map e.functor`. -/
theorem isContravariantlyFinite_map_iff_of_equivalence (P : ObjectProperty C) (e : C ≌ D) :
    IsContravariantlyFinite (P.map e.functor) ↔ IsContravariantlyFinite P := by
  rw [← isContravariantlyFinite_inverseImage_iff_of_equivalence (P.map e.functor) e,
    inverseImage_map_eq_isoClosure_of_full_faithful, isContravariantlyFinite_isoClosure_iff]

/-- Equivalence invariance of `IsCovariantlyFinite` along essential image `P.map e.functor`. -/
theorem isCovariantlyFinite_map_iff_of_equivalence (P : ObjectProperty C) (e : C ≌ D) :
    IsCovariantlyFinite (P.map e.functor) ↔ IsCovariantlyFinite P := by
  rw [← isCovariantlyFinite_inverseImage_iff_of_equivalence (P.map e.functor) e,
    inverseImage_map_eq_isoClosure_of_full_faithful, isCovariantlyFinite_isoClosure_iff]

/-- Equivalence invariance of `IsFunctoriallyFinite` along essential image `P.map e.functor`. -/
theorem isFunctoriallyFinite_map_iff_of_equivalence (P : ObjectProperty C) (e : C ≌ D) :
    IsFunctoriallyFinite (P.map e.functor) ↔ IsFunctoriallyFinite P := by
  rw [isFunctoriallyFinite_iff, isFunctoriallyFinite_iff,
    isContravariantlyFinite_map_iff_of_equivalence P e,
    isCovariantlyFinite_map_iff_of_equivalence P e]

end EquivalenceInvariance

section SpecialObjectPropertyFiniteness
variable {C : Type u} [Category.{v} C]

/-- The top object property `⊤` on `C` is contravariantly finite. -/
instance instIsContravariantlyFiniteTop :
    IsContravariantlyFinite (⊤ : ObjectProperty C) where
  exists_rightApproximation X := ⟨X, 𝟙 X, isRightApproximation_id trivial⟩

/-- The top object property `⊤` on `C` is covariantly finite. -/
instance instIsCovariantlyFiniteTop : IsCovariantlyFinite (⊤ : ObjectProperty C) where
  exists_leftApproximation X := ⟨X, 𝟙 X, isLeftApproximation_id trivial⟩

/-- The top object property `⊤` on `C` is functorially finite. -/
instance instIsFunctoriallyFiniteTop : IsFunctoriallyFinite (⊤ : ObjectProperty C) where

/-- The top object property `⊤` on `C` is contravariantly finite. -/
theorem isContravariantlyFinite_top : IsContravariantlyFinite (⊤ : ObjectProperty C) :=
  inferInstance

/-- The top object property `⊤` on `C` is covariantly finite. -/
theorem isCovariantlyFinite_top : IsCovariantlyFinite (⊤ : ObjectProperty C) := inferInstance

/-- The top object property `⊤` on `C` is functorially finite. -/
theorem isFunctoriallyFinite_top : IsFunctoriallyFinite (⊤ : ObjectProperty C) := inferInstance

/-- In a category with a zero object and zero morphisms, `IsZero` is contravariantly finite. -/
instance instIsContravariantlyFiniteIsZero [HasZeroObject C] [HasZeroMorphisms C] :
    IsContravariantlyFinite (IsZero (C := C)) where
  exists_rightApproximation _ := ⟨0, 0, isZero_zero C, fun _ hA' g ↦ ⟨0, hA'.eq_of_src _ g⟩⟩

/-- In a category with a zero object and zero morphisms, `IsZero` is covariantly finite. -/
instance instIsCovariantlyFiniteIsZero [HasZeroObject C] [HasZeroMorphisms C] :
    IsCovariantlyFinite (IsZero (C := C)) where
  exists_leftApproximation _ := ⟨0, 0, isZero_zero C, fun _ hB' g ↦ ⟨0, hB'.eq_of_tgt _ g⟩⟩

/-- In a category with a zero object and zero morphisms, `IsZero` is functorially finite. -/
instance instIsFunctoriallyFiniteIsZero [HasZeroObject C] [HasZeroMorphisms C] :
    IsFunctoriallyFinite (IsZero (C := C)) where

/-- In a category with a zero object and zero morphisms, `IsZero` is contravariantly finite. -/
theorem isContravariantlyFinite_isZero [HasZeroObject C] [HasZeroMorphisms C] :
    IsContravariantlyFinite (IsZero (C := C)) := inferInstance

/-- In a category with a zero object and zero morphisms, `IsZero` is covariantly finite. -/
theorem isCovariantlyFinite_isZero [HasZeroObject C] [HasZeroMorphisms C] :
    IsCovariantlyFinite (IsZero (C := C)) := inferInstance

/-- In a category with a zero object and zero morphisms, `IsZero` is functorially finite. -/
theorem isFunctoriallyFinite_isZero [HasZeroObject C] [HasZeroMorphisms C] :
    IsFunctoriallyFinite (IsZero (C := C)) := inferInstance

/-- Shift invariance of contravariant finiteness for an isomorphism-closed object property on a
category equipped with a shift by an additive group `A`. -/
@[grind =] theorem isContravariantlyFinite_shift_iff {A : Type*} [AddGroup A] [HasShift C A]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] (a : A) :
    IsContravariantlyFinite (P.shift a) ↔ IsContravariantlyFinite P :=
  isContravariantlyFinite_inverseImage_iff_of_equivalence P (shiftEquiv C a)

/-- Shifting an isomorphism-closed contravariantly finite property by `a : A` in a category with a
shift by an additive group `A` preserves contravariant finiteness. -/
instance instIsContravariantlyFiniteShift {A : Type*} [AddGroup A] [HasShift C A]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [IsContravariantlyFinite P] (a : A) :
    IsContravariantlyFinite (P.shift a) :=
  (isContravariantlyFinite_shift_iff P a).mpr inferInstance

/-- Shift invariance of covariant finiteness for an isomorphism-closed object property on a
category equipped with a shift by an additive group `A`. -/
@[grind =] theorem isCovariantlyFinite_shift_iff {A : Type*} [AddGroup A] [HasShift C A]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] (a : A) :
    IsCovariantlyFinite (P.shift a) ↔ IsCovariantlyFinite P :=
  isCovariantlyFinite_inverseImage_iff_of_equivalence P (shiftEquiv C a)

/-- Shifting an isomorphism-closed covariantly finite property by `a : A` in a category with a
shift by an additive group `A` preserves covariant finiteness. -/
instance instIsCovariantlyFiniteShift {A : Type*} [AddGroup A] [HasShift C A]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [IsCovariantlyFinite P] (a : A) :
    IsCovariantlyFinite (P.shift a) :=
  (isCovariantlyFinite_shift_iff P a).mpr inferInstance

/-- Shift invariance of functorial finiteness for an isomorphism-closed object property on a
category equipped with a shift by an additive group `A`. -/
@[grind =] theorem isFunctoriallyFinite_shift_iff {A : Type*} [AddGroup A] [HasShift C A]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] (a : A) :
    IsFunctoriallyFinite (P.shift a) ↔ IsFunctoriallyFinite P :=
  isFunctoriallyFinite_inverseImage_iff_of_equivalence P (shiftEquiv C a)

/-- Shifting an isomorphism-closed functorially finite property by `a : A` in a category with a
shift by an additive group `A` preserves functorial finiteness. -/
instance instIsFunctoriallyFiniteShift {A : Type*} [AddGroup A] [HasShift C A]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [IsFunctoriallyFinite P] (a : A) :
    IsFunctoriallyFinite (P.shift a) where

end SpecialObjectPropertyFiniteness
end PaperLib.CategoryTheory.ObjectProperty
