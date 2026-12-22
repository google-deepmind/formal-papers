/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Homology.FunctorHomology
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

import Mathlib.CategoryTheory.Abelian.LeftDerived
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# Exact Category Factorizations and the Słomińska--Zimmermann Base-Change Theorem

This module develops exact category factorizations `C = A ∘ B` (Słomińska, Zimmermann) and proves
the base-change theorem reducing functor homology `Tor_n^C(G_B, M)` with coefficients in the
canonical factorization right module `G_B` to `Tor_n^A(k*, M ∘ i)`, together with its groupoid and
subfactorization corollaries.

## Main declarations

* `CategoryTheory.FunctorHomology.CategoryFactorization`: exact factorization `C = A ∘ B` via
  object-bijective functors `i : A ⥤ C` and `j : B ⥤ C` and unique morphism decompositions
  `jLift b ≫ iLift a`.
* `CategoryTheory.FunctorHomology.CategoryFactorization.faithful_i`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.faithful_j`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.factor_jLift_comp`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.factor_comp_iLift`: faithfulness and
  multiplicative compatibility of unique factorizations.
* `CategoryTheory.FunctorHomology.restrictLeft`,
  `CategoryTheory.FunctorHomology.preservesFiniteLimits_restrictLeft`,
  `CategoryTheory.FunctorHomology.preservesFiniteColimits_restrictLeft`,
  `CategoryTheory.FunctorHomology.preservesHomology_restrictLeft`,
  `CategoryTheory.FunctorHomology.restrictLeftFreeRepIso`,
  `CategoryTheory.FunctorHomology.preservesProjectiveObjects_restrictLeft`: exactness and
  projective preservation for restriction along `i`.
* `CategoryTheory.FunctorHomology.CategoryFactorization.rightModule`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.tensorNatIso`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.torIso`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.torIso_naturality`: canonical right
  module `G_B`, coend tensor natural isomorphism, and Słomińska--Zimmermann `Tor` base-change
  isomorphism.
* `CategoryTheory.FunctorHomology.CategoryFactorization.groupoidRightModule`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.rightModuleIsoGroupoid`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.torGroupoidIso`,
  `CategoryTheory.FunctorHomology.CategoryFactorization.subfactorizationRightModuleIso`: groupoid
  dualization `B_B` and restriction along subfactorizations.

## References

* Daniel Graves, *Pirashvili--Richter-type theorems for the reflexive and dihedral homology
  theories*, arXiv:2401.12884 (2024) (source licensed under CC BY 4.0).
-/

public section

universe r uA vA uB vB uC vC w uA' vA' uC' vC'

namespace CategoryTheory.FunctorHomology

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

section CategoryFactorizationDef

/-- An exact category factorization `C = A ∘ B` via object-bijective functors `i : A ⥤ C` and
`j : B ⥤ C`: every morphism `f : X ⟶ Y` in `C` factors uniquely as `jLift b ≫ iLift a`
through an intermediate object `Z : C`, with `b : toB X ⟶ toB Z` and `a : toA Z ⟶ toA Y`. -/
structure CategoryFactorization
    {A : Type uA} [Category.{vA} A]
    {B : Type uB} [Category.{vB} B]
    {C : Type uC} [Category.{vC} C]
    (i : A ⥤ C) (j : B ⥤ C) : Type max uA uB uC vA vB vC where
  /-- Object bijection `C ≃ A` inverse to `i.obj`. -/
  toA : C ≃ A
  /-- Object bijection `C ≃ B` inverse to `j.obj`. -/
  toB : C ≃ B
  /-- Compatibility of `toA` with `i.obj`. -/
  i_obj_toA : ∀ X : C, i.obj (toA X) = X
  /-- Compatibility of `toB` with `j.obj`. -/
  j_obj_toB : ∀ X : C, j.obj (toB X) = X
  /-- Unique factorization equivalence `(X ⟶ Y) ≃ Σ Z, Hom_B(X_B, Z_B) × Hom_A(Z_A, Y_A)`. -/
  homEquiv : ∀ X Y : C, (X ⟶ Y) ≃ Σ Z : C, (toB X ⟶ toB Z) × (toA Z ⟶ toA Y)
  /-- Inverse of `homEquiv` realizes `(Z, (b, a))` as the composite `jLift b ≫ iLift a`. -/
  homEquiv_symm_eq : ∀ {X Y : C} (p : Σ Z : C, (toB X ⟶ toB Z) × (toA Z ⟶ toA Y)),
    (homEquiv X Y).symm p =
      (eqToHom (j_obj_toB X).symm ≫ j.map p.2.1 ≫ eqToHom (j_obj_toB p.1)) ≫
        (eqToHom (i_obj_toA p.1).symm ≫ i.map p.2.2 ≫ eqToHom (i_obj_toA Y))

namespace CategoryFactorization

section Basic

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {i : A ⥤ C} {j : B ⥤ C} (F : CategoryFactorization i j)

/-- Transport a morphism `a : F.toA Z ⟶ F.toA Y` in `A` to `Z ⟶ Y` in `C`. -/
@[expose]
def iLift {Z Y : C} (a : F.toA Z ⟶ F.toA Y) : Z ⟶ Y :=
  eqToHom (F.i_obj_toA Z).symm ≫ i.map a ≫ eqToHom (F.i_obj_toA Y)

/-- Transport a morphism `b : F.toB X ⟶ F.toB Z` in `B` to `X ⟶ Z` in `C`. -/
@[expose]
def jLift {X Z : C} (b : F.toB X ⟶ F.toB Z) : X ⟶ Z :=
  eqToHom (F.j_obj_toB X).symm ≫ j.map b ≫ eqToHom (F.j_obj_toB Z)

/-- The intermediate object `Z : C` in the unique factorization of `f : X ⟶ Y`. -/
@[expose]
def midObj {X Y : C} (f : X ⟶ Y) : C := (F.homEquiv X Y f).1

/-- The `B`-component `F.toB X ⟶ F.toB (F.midObj f)` in the unique factorization of `f`. -/
@[expose]
def bPart {X Y : C} (f : X ⟶ Y) : F.toB X ⟶ F.toB (F.midObj f) := (F.homEquiv X Y f).2.1

/-- The `A`-component `F.toA (F.midObj f) ⟶ F.toA Y` in the unique factorization of `f`. -/
@[expose]
def aPart {X Y : C} (f : X ⟶ Y) : F.toA (F.midObj f) ⟶ F.toA Y := (F.homEquiv X Y f).2.2

theorem iLift_def {Z Y : C} (a : F.toA Z ⟶ F.toA Y) :
    F.iLift a = eqToHom (F.i_obj_toA Z).symm ≫ i.map a ≫ eqToHom (F.i_obj_toA Y) := rfl

theorem jLift_def {X Z : C} (b : F.toB X ⟶ F.toB Z) :
    F.jLift b = eqToHom (F.j_obj_toB X).symm ≫ j.map b ≫ eqToHom (F.j_obj_toB Z) := rfl

@[simp] theorem iLift_id (Z : C) : F.iLift (𝟙 (F.toA Z)) = 𝟙 Z := by simp [iLift_def]

@[simp] theorem jLift_id (X : C) : F.jLift (𝟙 (F.toB X)) = 𝟙 X := by simp [jLift_def]

@[simp, reassoc]
theorem iLift_comp {X Y Z : C} (a₁ : F.toA X ⟶ F.toA Y) (a₂ : F.toA Y ⟶ F.toA Z) :
    F.iLift (a₁ ≫ a₂) = F.iLift a₁ ≫ F.iLift a₂ := by simp [iLift_def]

@[simp, reassoc]
theorem jLift_comp {X Y Z : C} (b₁ : F.toB X ⟶ F.toB Y) (b₂ : F.toB Y ⟶ F.toB Z) :
    F.jLift (b₁ ≫ b₂) = F.jLift b₁ ≫ F.jLift b₂ := by simp [jLift_def]

theorem homEquiv_symm_apply {X Y : C}
    (p : Σ Z : C, (F.toB X ⟶ F.toB Z) × (F.toA Z ⟶ F.toA Y)) :
    (F.homEquiv X Y).symm p = F.jLift p.2.1 ≫ F.iLift p.2.2 := F.homEquiv_symm_eq p

theorem eq_jLift_comp_iLift {X Y : C} (f : X ⟶ Y) :
    f = F.jLift (F.bPart f) ≫ F.iLift (F.aPart f) := by
  change f = F.jLift (F.homEquiv X Y f).2.1 ≫ F.iLift (F.homEquiv X Y f).2.2
  rw [← F.homEquiv_symm_apply]; exact ((F.homEquiv X Y).symm_apply_apply f).symm

@[simp]
theorem homEquiv_jLift_comp_iLift {X Z Y : C}
    (b : F.toB X ⟶ F.toB Z) (a : F.toA Z ⟶ F.toA Y) :
    F.homEquiv X Y (F.jLift b ≫ F.iLift a) = ⟨Z, (b, a)⟩ := by
  rw [← F.homEquiv_symm_apply ⟨Z, (b, a)⟩, (F.homEquiv X Y).apply_symm_apply]

@[simp]
theorem homEquiv_iLift {Z Y : C} (a : F.toA Z ⟶ F.toA Y) :
    F.homEquiv Z Y (F.iLift a) = ⟨Z, (𝟙 (F.toB Z), a)⟩ := by
  simpa using F.homEquiv_jLift_comp_iLift (𝟙 (F.toB Z)) a

@[simp]
theorem homEquiv_jLift {X Z : C} (b : F.toB X ⟶ F.toB Z) :
    F.homEquiv X Z (F.jLift b) = ⟨Z, (b, 𝟙 (F.toA Z))⟩ := by
  simpa using F.homEquiv_jLift_comp_iLift b (𝟙 (F.toA Z))

@[simp] theorem midObj_iLift {Z Y : C} (a : F.toA Z ⟶ F.toA Y) : F.midObj (F.iLift a) = Z := by
  simp [midObj]

@[simp] theorem midObj_jLift {X Z : C} (b : F.toB X ⟶ F.toB Z) : F.midObj (F.jLift b) = Z := by
  simp [midObj]

private lemma bPart_aux {F : CategoryFactorization i j} {X Z Y : C}
    {b : F.toB X ⟶ F.toB Z} {a : F.toA Z ⟶ F.toA Y}
    (q : Σ Z' : C, (F.toB X ⟶ F.toB Z') × (F.toA Z' ⟶ F.toA Y))
    (hq : q = ⟨Z, (b, a)⟩) (hZ : q.1 = Z) :
    q.2.1 ≫ eqToHom (congrArg F.toB hZ) = b := by cases hq; simp

private lemma aPart_aux {F : CategoryFactorization i j} {X Z Y : C}
    {b : F.toB X ⟶ F.toB Z} {a : F.toA Z ⟶ F.toA Y}
    (q : Σ Z' : C, (F.toB X ⟶ F.toB Z') × (F.toA Z' ⟶ F.toA Y))
    (hq : q = ⟨Z, (b, a)⟩) (hZ : q.1 = Z) :
    eqToHom (congrArg F.toA hZ.symm) ≫ q.2.2 = a := by cases hq; simp

theorem bPart_iLift {Z Y : C} (a : F.toA Z ⟶ F.toA Y) :
    F.bPart (F.iLift a) ≫ eqToHom (congrArg F.toB (F.midObj_iLift a)) = 𝟙 (F.toB Z) :=
  bPart_aux (F.homEquiv Z Y (F.iLift a)) (F.homEquiv_iLift a) (F.midObj_iLift a)

theorem aPart_jLift {X Z : C} (b : F.toB X ⟶ F.toB Z) :
    eqToHom (congrArg F.toA (F.midObj_jLift b).symm) ≫ F.aPart (F.jLift b) = 𝟙 (F.toA Z) :=
  aPart_aux (F.homEquiv X Z (F.jLift b)) (F.homEquiv_jLift b) (F.midObj_jLift b)

private lemma bPart_jLift {X Z : C} (b : F.toB X ⟶ F.toB Z) :
    F.bPart (F.jLift b) ≫ eqToHom (congrArg F.toB (F.midObj_jLift b)) = b :=
  bPart_aux (F.homEquiv X Z (F.jLift b)) (F.homEquiv_jLift b) (F.midObj_jLift b)

private lemma bPart_jLift_comp_iLift {F : CategoryFactorization i j} {X Z Y : C}
    (b : F.toB X ⟶ F.toB Z) (a : F.toA Z ⟶ F.toA Y) :
    F.bPart (F.jLift b ≫ F.iLift a) ≫
      eqToHom (congrArg F.toB (congrArg Sigma.fst (F.homEquiv_jLift_comp_iLift b a))) = b :=
  bPart_aux (F.homEquiv X Y (F.jLift b ≫ F.iLift a)) (F.homEquiv_jLift_comp_iLift b a)
    (congrArg Sigma.fst (F.homEquiv_jLift_comp_iLift b a))

private lemma bPart_eq_of_eq_jLift_comp_iLift {F : CategoryFactorization i j} {X Z Y : C}
    {f : X ⟶ Y} {b : F.toB X ⟶ F.toB Z} {a : F.toA Z ⟶ F.toA Y}
    (hf : f = F.jLift b ≫ F.iLift a) (hmid : F.midObj f = Z) :
    F.bPart f ≫ eqToHom (congrArg F.toB hmid) = b := by subst hf; exact bPart_jLift_comp_iLift b a

theorem iLift_injective {Z Y : C} : Function.Injective (F.iLift (Z := Z) (Y := Y)) := by
  intro a₁ a₂ h; have h1 := F.homEquiv_iLift a₁; have h2 := F.homEquiv_iLift a₂
  rw [← h, h1] at h2; cases h2; rfl

theorem jLift_injective {X Z : C} : Function.Injective (F.jLift (X := X) (Z := Z)) := by
  intro b₁ b₂ h; have h1 := F.homEquiv_jLift b₁; have h2 := F.homEquiv_jLift b₂
  rw [← h, h1] at h2; cases h2; rfl

/-- Compatibility of `F.toA` with `i.obj`. -/
theorem toA_i_obj_eq (a : A) : F.toA (i.obj a) = a := by
  let X := (F.toA).symm a
  have h1 : i.obj a = X := by rw [← (F.toA).apply_symm_apply a, F.i_obj_toA]
  rw [h1]; exact (F.toA).apply_symm_apply a

/-- Compatibility of `F.toB` with `j.obj`. -/
theorem toB_j_obj_eq (b : B) : F.toB (j.obj b) = b := by
  let X := (F.toB).symm b
  have h1 : j.obj b = X := by rw [← (F.toB).apply_symm_apply b, F.j_obj_toB]
  rw [h1]; exact (F.toB).apply_symm_apply b

/-- Any functor `i : A ⥤ C` in a category factorization is faithful. -/
theorem faithful_i (F : CategoryFactorization i j) : i.Faithful where
  map_injective {a₁ a₂} f₁ f₂ h := by
    let X := (F.toA).symm a₁; let Y := (F.toA).symm a₂
    have ha₁ : F.toA X = a₁ := (F.toA).apply_symm_apply a₁
    have ha₂ : F.toA Y = a₂ := (F.toA).apply_symm_apply a₂
    have hLift : F.iLift (eqToHom ha₁ ≫ f₁ ≫ eqToHom ha₂.symm) =
        F.iLift (eqToHom ha₁ ≫ f₂ ≫ eqToHom ha₂.symm) := by
      simp only [iLift_def, Functor.map_comp, Category.assoc]; rw [h]
    exact (cancel_mono (eqToHom ha₂.symm)).mp
      ((cancel_epi (eqToHom ha₁)).mp (F.iLift_injective hLift))

/-- Any functor `j : B ⥤ C` in a category factorization is faithful. -/
theorem faithful_j (F : CategoryFactorization i j) : j.Faithful where
  map_injective {b₁ b₂} g₁ g₂ h := by
    let X := (F.toB).symm b₁; let Y := (F.toB).symm b₂
    have hb₁ : F.toB X = b₁ := (F.toB).apply_symm_apply b₁
    have hb₂ : F.toB Y = b₂ := (F.toB).apply_symm_apply b₂
    have hLift : F.jLift (eqToHom hb₁ ≫ g₁ ≫ eqToHom hb₂.symm) =
        F.jLift (eqToHom hb₁ ≫ g₂ ≫ eqToHom hb₂.symm) := by
      simp only [jLift_def, Functor.map_comp, Category.assoc]; rw [h]
    exact (cancel_mono (eqToHom hb₂.symm)).mp
      ((cancel_epi (eqToHom hb₁)).mp (F.jLift_injective hLift))

theorem factor_jLift_comp {X₀ X Y : C} (b : F.toB X₀ ⟶ F.toB X) (f : X ⟶ Y) :
    F.homEquiv X₀ Y (F.jLift b ≫ f) = ⟨F.midObj f, (b ≫ F.bPart f, F.aPart f)⟩ := by
  conv_lhs => rw [F.eq_jLift_comp_iLift f, ← Category.assoc, ← F.jLift_comp]
  exact F.homEquiv_jLift_comp_iLift (b ≫ F.bPart f) (F.aPart f)

theorem factor_comp_iLift {X Y Y₁ : C} (f : X ⟶ Y) (a : F.toA Y ⟶ F.toA Y₁) :
    F.homEquiv X Y₁ (f ≫ F.iLift a) = ⟨F.midObj f, (F.bPart f, F.aPart f ≫ a)⟩ := by
  conv_lhs => rw [F.eq_jLift_comp_iLift f, Category.assoc, ← F.iLift_comp]
  exact F.homEquiv_jLift_comp_iLift (F.bPart f) (F.aPart f ≫ a)

/-- Objects of `A` are `Small.{r}` whenever `C` is `Small.{r}`. -/
theorem smallObjA (F : CategoryFactorization i j) [Small.{r} C] : Small.{r} A :=
  small_of_injective (f := (F.toA).symm) (F.toA).symm.injective

/-- Morphism spaces in `A` are `Small.{r}` whenever those of `C` are `Small.{r}`. -/
theorem smallHomA (F : CategoryFactorization i j) [∀ X Y : C, Small.{r} (X ⟶ Y)]
    (a₁ a₂ : A) : Small.{r} (a₁ ⟶ a₂) :=
  let _ := F.faithful_i; small_of_injective (f := i.map) (fun _ _ h => i.map_injective h)

/-- The index type `Σ Z : C, F.toB X ⟶ F.toB Z` is `Small.{r}` whenever `C` is small and locally
`Small.{r}`. -/
theorem smallSigmaB [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] (X : C) :
    Small.{r} (Σ Z : C, F.toB X ⟶ F.toB Z) := by
  refine small_of_injective
    (f := fun p : Σ Z : C, F.toB X ⟶ F.toB Z => (⟨p.1, F.jLift p.2⟩ : Σ Z : C, X ⟶ Z))
    fun p q h => ?_
  cases p with | mk Z₁ b₁ => cases q with | mk Z₂ b₂ =>
  have hZ : Z₁ = Z₂ := congrArg Sigma.fst h; subst hZ
  exact congrArg (Sigma.mk Z₁) (F.jLift_injective (eq_of_heq (Sigma.ext_iff.mp h).2))

end Basic

section GroupoidSmall
variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Groupoid.{vB} B]
variable {C : Type uC} [Category.{vC} C] {i : A ⥤ C} {j : B ⥤ C} (F : CategoryFactorization i j)

/-- When `B` is a groupoid, `Σ Z : C, F.toB Z ⟶ F.toB X` is `Small.{r}`. -/
theorem smallSigmaBGroupoid [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)]
    (X : C) : Small.{r} (Σ Z : C, F.toB Z ⟶ F.toB X) := by
  let _ := F.smallSigmaB.{r} X
  refine small_of_injective (f := fun p : Σ Z : C, F.toB Z ⟶ F.toB X =>
    (⟨p.1, CategoryTheory.inv p.2⟩ : Σ Z : C, F.toB X ⟶ F.toB Z)) fun p q h => ?_
  cases p with | mk Z₁ h₁ => cases q with | mk Z₂ h₂ =>
  have hZ : Z₁ = Z₂ := congrArg Sigma.fst h; subst hZ
  have hi : CategoryTheory.inv h₁ = CategoryTheory.inv h₂ := eq_of_heq (Sigma.ext_iff.mp h).2
  exact congrArg (Sigma.mk Z₁) ((IsIso.inv_inv (f := h₁)).symm.trans
    ((congrArg (fun x : F.toB X ⟶ F.toB Z₁ => CategoryTheory.inv x) hi).trans
      (IsIso.inv_inv (f := h₂))))

end GroupoidSmall
end CategoryFactorization
end CategoryFactorizationDef

section Restriction

/-- Restriction functor `i* : CMod C k ⥤ CMod A k` given by precomposition with `i : A ⥤ C`. -/
@[expose] noncomputable def restrictLeft (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C) :
    CMod.{r} C k ⥤ CMod.{r} A k := (Functor.whiskeringLeft A C (ModuleCat.{r} k)).obj i

@[simp] theorem restrictLeft_obj (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C)
    (F : CMod.{r} C k) : (restrictLeft.{r} k i).obj F = i ⋙ F := rfl

@[simp] theorem restrictLeft_map (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C)
    {F₁ F₂ : CMod.{r} C k} (α : F₁ ⟶ F₂) :
    (restrictLeft.{r} k i).map α = Functor.whiskerLeft i α := rfl

/-- Restriction `restrictLeft k i` is an additive functor. -/
instance additive_restrictLeft (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C) :
    (restrictLeft.{r} k i).Additive where map_add := by intro F G α β; ext x; rfl

/-- Restriction `restrictLeft k i` preserves limits of any shape `J` existing in
`ModuleCat.{r} k`. -/
noncomputable instance preservesLimitsOfShape_restrictLeft (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C)
    {J : Type uA'} [Category.{vA'} J] [HasLimitsOfShape J (ModuleCat.{r} k)] :
    PreservesLimitsOfShape J (restrictLeft.{r} k i) :=
  inferInstanceAs (PreservesLimitsOfShape J ((Functor.whiskeringLeft A C (ModuleCat.{r} k)).obj i))

/-- Restriction `restrictLeft k i` preserves colimits of any shape `J` existing in
`ModuleCat.{r} k`. -/
noncomputable instance preservesColimitsOfShape_restrictLeft (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C)
    {J : Type uA'} [Category.{vA'} J] [HasColimitsOfShape J (ModuleCat.{r} k)] :
    PreservesColimitsOfShape J (restrictLeft.{r} k i) :=
  inferInstanceAs
    (PreservesColimitsOfShape J ((Functor.whiskeringLeft A C (ModuleCat.{r} k)).obj i))

/-- Restriction `restrictLeft k i` preserves finite limits. -/
noncomputable instance preservesFiniteLimits_restrictLeft (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C) :
    PreservesFiniteLimits (restrictLeft.{r} k i) :=
  inferInstanceAs (PreservesFiniteLimits ((Functor.whiskeringLeft A C (ModuleCat.{r} k)).obj i))

/-- Restriction `restrictLeft k i` preserves finite colimits. -/
noncomputable instance preservesFiniteColimits_restrictLeft (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C) :
    PreservesFiniteColimits (restrictLeft.{r} k i) :=
  inferInstanceAs (PreservesFiniteColimits ((Functor.whiskeringLeft A C (ModuleCat.{r} k)).obj i))

/-- Restriction `restrictLeft k i` is exact and preserves homology of short complexes. -/
noncomputable instance preservesHomology_restrictLeft (k : Type w) [CommRing k]
    {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C] (i : A ⥤ C) :
    (restrictLeft.{r} k i).PreservesHomology :=
  Functor.preservesHomologyOfExact (restrictLeft.{r} k i)

section FreeRepDecomposition

variable (k : Type w) [CommRing k] [Small.{r} k]
variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {i : A ⥤ C} {j : B ⥤ C} (F : CategoryFactorization i j)
variable [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)]
variable [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]

private def homFactorEquiv (c : C) (x : A) :
    (c ⟶ i.obj x) ≃ Σ p : (Σ Z : C, F.toB c ⟶ F.toB Z), F.toA p.1 ⟶ x where
  toFun f :=
    let p := F.homEquiv c (i.obj x) f
    ⟨⟨p.1, p.2.1⟩, p.2.2 ≫ eqToHom (F.toA_i_obj_eq x)⟩
  invFun q :=
    (F.homEquiv c (i.obj x)).symm
      ⟨q.1.1, (q.1.2, q.2 ≫ eqToHom (F.toA_i_obj_eq x).symm)⟩
  left_inv f := by
    dsimp only
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact (F.homEquiv c (i.obj x)).symm_apply_apply f
  right_inv q := by
    cases q with | mk p a => cases p with | mk Z b =>
    dsimp only
    rw [(F.homEquiv c (i.obj x)).apply_symm_apply]
    simp

omit [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)] in
private lemma homFactorEquiv_comp_map (c : C) {x₁ x₂ : A} (g : x₁ ⟶ x₂) (f : c ⟶ i.obj x₁) :
    homFactorEquiv F c x₂ (f ≫ i.map g) =
      ⟨(homFactorEquiv F c x₁ f).1, (homFactorEquiv F c x₁ f).2 ≫ g⟩ := by
  have himap : i.map g = F.iLift (eqToHom (F.toA_i_obj_eq x₁) ≫ g ≫
      eqToHom (F.toA_i_obj_eq x₂).symm) := by
    simp only [CategoryFactorization.iLift_def, Functor.map_comp, Category.assoc]
    have hx₁ : eqToHom (F.i_obj_toA (i.obj x₁)).symm ≫
        i.map (eqToHom (F.toA_i_obj_eq x₁)) = 𝟙 (i.obj x₁) := by
      rw [eqToHom_map, eqToHom_trans, eqToHom_refl]
    have hx₂ : i.map (eqToHom (F.toA_i_obj_eq x₂).symm) ≫
        eqToHom (F.i_obj_toA (i.obj x₂)) = 𝟙 (i.obj x₂) := by
      rw [eqToHom_map, eqToHom_trans, eqToHom_refl]
    rw [← Category.assoc, ← Category.assoc, hx₁, Category.id_comp, hx₂, Category.comp_id]
  have h1 : F.homEquiv c (i.obj x₂) (f ≫ i.map g) =
      ⟨F.midObj f, (F.bPart f, F.aPart f ≫
        eqToHom (F.toA_i_obj_eq x₁) ≫ g ≫ eqToHom (F.toA_i_obj_eq x₂).symm)⟩ := by
    rw [himap, F.factor_comp_iLift]
  dsimp only [homFactorEquiv, Equiv.coe_fn_mk]
  rw [h1]
  refine Sigma.ext rfl ?_
  simp only [CategoryFactorization.midObj, CategoryFactorization.bPart,
    CategoryFactorization.aPart, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

private noncomputable def sigmaFreeRepObjEquiv (c : C) (x : A) :
    Shrink.{r} (c ⟶ i.obj x) ≃
      Σ p : @Shrink.{r} _ (F.smallSigmaB.{r} c),
        Shrink.{r} (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x) :=
  let hsb := F.smallSigmaB.{r} c
  ((equivShrink (c ⟶ i.obj x)).symm.trans (homFactorEquiv F c x)).trans
    (Equiv.sigmaCongr (@equivShrink _ hsb) fun p =>
      (equivShrink (F.toA p.1 ⟶ x)).trans
        (Equiv.cast (congrArg (fun Z => Shrink.{r} (F.toA Z ⟶ x))
          (congrArg Sigma.fst ((@equivShrink _ hsb).symm_apply_apply p).symm))))

private lemma sigmaFreeRepObjEquiv_eq_mk (c : C) (x : A) (f : c ⟶ i.obj x) :
    sigmaFreeRepObjEquiv.{r} F c x (equivShrink.{r} (c ⟶ i.obj x) f) =
      ⟨(@equivShrink _ (F.smallSigmaB.{r} c)) (homFactorEquiv F c x f).1,
        cast (congrArg (fun Z => Shrink.{r} (F.toA Z ⟶ x))
          (congrArg Sigma.fst ((@equivShrink _ (F.smallSigmaB.{r} c)).symm_apply_apply
            (homFactorEquiv F c x f).1).symm))
          (equivShrink.{r} _ (homFactorEquiv F c x f).2)⟩ := by
  dsimp only [sigmaFreeRepObjEquiv, Equiv.trans_apply, Equiv.sigmaCongr, Equiv.coe_fn_mk]
  rw [Equiv.symm_apply_apply]
  rfl

private lemma sigmaFreeRepObjEquiv_snd_aux (c : C) (x₁ x₂ : A) (g : x₁ ⟶ x₂)
    (q : Σ p : (Σ Z : C, F.toB c ⟶ F.toB Z), F.toA p.1 ⟶ x₁)
    (r₁ : Σ p : (Σ Z : C, F.toB c ⟶ F.toB Z), F.toA p.1 ⟶ x₂)
    (hr : r₁ = ⟨q.1, q.2 ≫ g⟩) :
    let hsb := F.smallSigmaB.{r} c
    cast (congrArg (fun Z => Shrink.{r} (F.toA Z ⟶ x₂))
      (congrArg Sigma.fst ((@equivShrink _ hsb).symm_apply_apply r₁.1).symm))
      (equivShrink.{r} _ r₁.2) ≍
    equivShrink.{r}
      (F.toA ((@equivShrink _ hsb).symm ((@equivShrink _ hsb) q.1)).1 ⟶ x₂)
      ((equivShrink.{r} _).symm
        (cast (congrArg (fun Z => Shrink.{r} (F.toA Z ⟶ x₁))
          (congrArg Sigma.fst ((@equivShrink _ hsb).symm_apply_apply q.1).symm))
          (equivShrink.{r} _ q.2)) ≫ g) := by
  subst hr
  intro hsb
  have hZ : ((@equivShrink _ hsb).symm ((@equivShrink _ hsb) q.1)).1 = q.1.1 :=
    congrArg Sigma.fst ((@equivShrink _ hsb).symm_apply_apply q.1)
  have hcast : ∀ {u v : A} (hu : u = v) (h : v ⟶ x₁),
      ((equivShrink.{r} (u ⟶ x₁)).symm
        (cast (congrArg (fun w => Shrink.{r} (w ⟶ x₁)) hu.symm)
          ((equivShrink.{r} (v ⟶ x₁)) h))) ≫ g = eqToHom hu ≫ h ≫ g := by
    intro u v hu h; subst hu; simp
  have hcomp : ∀ (a : F.toA q.1.1 ⟶ x₁),
      equivShrink.{r} (F.toA ((@equivShrink _ hsb).symm ((@equivShrink _ hsb) q.1)).1 ⟶ x₂)
        (eqToHom (congrArg F.toA hZ) ≫ a ≫ g) =
      cast (congrArg (fun Z => Shrink.{r} (F.toA Z ⟶ x₂)) hZ.symm)
        (equivShrink.{r} (F.toA q.1.1 ⟶ x₂) (a ≫ g)) := by
    intro a
    generalize ((@equivShrink _ hsb).symm ((@equivShrink _ hsb) q.1)).1 = Z' at hZ ⊢
    subst hZ; simp
  rw [hcast (congrArg F.toA hZ) q.2, hcomp q.2]

private lemma sigmaFreeRepObjEquiv_apply (c : C) {x₁ x₂ : A} (g : x₁ ⟶ x₂)
    (s : Shrink.{r} (c ⟶ i.obj x₁)) :
    sigmaFreeRepObjEquiv.{r} F c x₂ (equivShrink.{r} (c ⟶ i.obj x₂)
        ((equivShrink.{r} (c ⟶ i.obj x₁)).symm s ≫ i.map g)) =
      let p := (sigmaFreeRepObjEquiv.{r} F c x₁ s).1
      ⟨p, equivShrink.{r} _ ((equivShrink.{r} _).symm
        (sigmaFreeRepObjEquiv.{r} F c x₁ s).2 ≫ g)⟩ := by
  let f := (equivShrink.{r} (c ⟶ i.obj x₁)).symm s
  have hs : s = equivShrink.{r} (c ⟶ i.obj x₁) f := ((equivShrink _).apply_symm_apply s).symm
  rw [sigmaFreeRepObjEquiv_eq_mk]
  conv_rhs => rw [hs, sigmaFreeRepObjEquiv_eq_mk]
  have hf_eq := homFactorEquiv_comp_map F c g f
  refine Sigma.ext (congrArg (@equivShrink _ (F.smallSigmaB.{r} c))
    (congrArg Sigma.fst hf_eq)) ?_
  exact sigmaFreeRepObjEquiv_snd_aux F c x₁ x₂ g (homFactorEquiv F c x₁ f)
    (homFactorEquiv F c x₂ (f ≫ i.map g)) hf_eq

private noncomputable def sigmaFreeRepObjLinearEquiv (c : C) (x : A) :
    (Shrink.{r} (c ⟶ i.obj x) →₀ Shrink.{r} k) ≃ₗ[k]
      ((Σ p : @Shrink.{r} _ (F.smallSigmaB.{r} c),
        Shrink.{r}
          (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x)) →₀ Shrink.{r} k) :=
  Finsupp.domLCongr (sigmaFreeRepObjEquiv.{r} F c x)

private lemma sigmaFreeRepObjLinearEquiv_symm_single (c : C) (x : A)
    (p : @Shrink.{r} _ (F.smallSigmaB.{r} c))
    (q : Shrink.{r} (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x))
    (a : Shrink.{r} k) :
    (sigmaFreeRepObjLinearEquiv.{r} k F c x).symm (Finsupp.single ⟨p, q⟩ a) =
      Finsupp.single ((sigmaFreeRepObjEquiv.{r} F c x).symm ⟨p, q⟩) a := by
  apply (sigmaFreeRepObjLinearEquiv.{r} k F c x).injective
  rw [LinearEquiv.apply_symm_apply, sigmaFreeRepObjLinearEquiv, Finsupp.domLCongr_single,
    Equiv.apply_symm_apply]

private noncomputable def restrictLeftFreeRepι (c : C)
    (p : @Shrink.{r} _ (F.smallSigmaB.{r} c)) :
    freeRep.{r} A k (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1) ⟶
      i ⋙ freeRep.{r} C k c where
  app x :=
    ModuleCat.ofHom
      ((sigmaFreeRepObjLinearEquiv.{r} k F c x).symm.toLinearMap.comp
        (Finsupp.lsum k fun q => Finsupp.lsingle ⟨p, q⟩))
  naturality {x₁ x₂} g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun q => LinearMap.ext fun a => ?_
    change (sigmaFreeRepObjLinearEquiv.{r} k F c x₂).symm
        (Finsupp.lsum k
          (fun q : Shrink.{r}
              (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x₂) =>
            Finsupp.lsingle (M := Shrink.{r} k) ⟨p, q⟩)
          ((freeRep.{r} A k
            (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1)).map g
            (Finsupp.single q a))) =
      (freeRep.{r} C k c).map (i.map g)
        ((sigmaFreeRepObjLinearEquiv.{r} k F c x₁).symm
          (Finsupp.lsum k
            (fun q : Shrink.{r}
                (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x₁) =>
              Finsupp.lsingle (M := Shrink.{r} k) ⟨p, q⟩)
            (Finsupp.single q a)))
    rw [freeRep_map_single, Finsupp.lsum_single, Finsupp.lsum_single,
      Finsupp.lsingle_apply, Finsupp.lsingle_apply,
      sigmaFreeRepObjLinearEquiv_symm_single, sigmaFreeRepObjLinearEquiv_symm_single,
      freeRep_map_single]
    apply congrArg (Finsupp.single · a)
    rw [Equiv.symm_apply_eq, sigmaFreeRepObjEquiv_apply]
    have hPair (z : Σ p' : @Shrink.{r} _ (F.smallSigmaB.{r} c),
        Shrink.{r} (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p').1 ⟶ x₁))
        (hz : z = ⟨p, q⟩) :
        (⟨p, equivShrink.{r} _ ((equivShrink.{r} _).symm q ≫ g)⟩ :
          Σ p' : @Shrink.{r} _ (F.smallSigmaB.{r} c),
            Shrink.{r} (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p').1 ⟶ x₂)) =
          ⟨z.1, equivShrink.{r} _ ((equivShrink.{r} _).symm z.2 ≫ g)⟩ := by subst hz; rfl
    exact hPair _ (Equiv.apply_symm_apply (sigmaFreeRepObjEquiv.{r} F c x₁) ⟨p, q⟩)

private lemma restrictLeftFreeRepι_app_single (c : C)
    (p : @Shrink.{r} _ (F.smallSigmaB.{r} c)) (x : A)
    (q : Shrink.{r} (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x))
    (a : Shrink.{r} k) :
    ((restrictLeftFreeRepι.{r} k F c p).app x) (Finsupp.single q a) =
      (sigmaFreeRepObjLinearEquiv.{r} k F c x).symm (Finsupp.single ⟨p, q⟩ a) := by
  change (sigmaFreeRepObjLinearEquiv.{r} k F c x).symm
      (Finsupp.lsum k (fun q => Finsupp.lsingle (M := Shrink.{r} k) ⟨p, q⟩)
        (Finsupp.single q a)) = _
  rw [Finsupp.lsum_single]; rfl

private noncomputable def restrictLeftFreeRepColimit (c : C) :
    Cocone (Discrete.functor fun p : @Shrink.{r} _ (F.smallSigmaB.{r} c) =>
      freeRep.{r} A k (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1)) where
  pt := (restrictLeft.{r} k i).obj (freeRep.{r} C k c)
  ι :=
    { app := fun ⟨p⟩ => restrictLeftFreeRepι.{r} k F c p
      naturality := fun {p₁ p₂} h => by
        cases p₁; cases p₂; obtain ⟨rfl⟩ : _ = _ := Discrete.eq_of_hom h; simp }

private noncomputable def restrictLeftFreeRepDescApp (c : C)
    (s : Cocone (Discrete.functor fun p : @Shrink.{r} _ (F.smallSigmaB.{r} c) =>
      freeRep.{r} A k (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1))) (x : A) :
    ((restrictLeft.{r} k i).obj (freeRep.{r} C k c)).obj x ⟶ s.pt.obj x :=
  ModuleCat.ofHom
    ((Finsupp.lsum k fun pq : Σ p : @Shrink.{r} _ (F.smallSigmaB.{r} c),
        Shrink.{r} (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x) =>
      (LinearMap.toSpanSingleton k (s.pt.obj x)
        (((s.ι.app ⟨pq.1⟩).app x)
          (Finsupp.single pq.2 ((Shrink.linearEquiv k k).symm 1)))).comp
        (Shrink.linearEquiv k k).toLinearMap).comp
      (sigmaFreeRepObjLinearEquiv.{r} k F c x).toLinearMap)

private lemma restrictLeftFreeRepDescApp_single (c : C)
    (s : Cocone (Discrete.functor fun p : @Shrink.{r} _ (F.smallSigmaB.{r} c) =>
      freeRep.{r} A k (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1)))
    (x : A) (u : Shrink.{r} (c ⟶ i.obj x)) (a : Shrink.{r} k) :
    restrictLeftFreeRepDescApp.{r} k F c s x (Finsupp.single u a) =
      (Shrink.linearEquiv k k a) •
        ((s.ι.app ⟨(sigmaFreeRepObjEquiv.{r} F c x u).1⟩).app x)
          (Finsupp.single (sigmaFreeRepObjEquiv.{r} F c x u).2
            ((Shrink.linearEquiv k k).symm 1)) := by
  dsimp only [restrictLeftFreeRepDescApp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  change (Finsupp.lsum k _) ((sigmaFreeRepObjLinearEquiv.{r} k F c x) (Finsupp.single u a)) = _
  rw [sigmaFreeRepObjLinearEquiv, Finsupp.domLCongr_single, Finsupp.lsum_single]; rfl

private lemma cone_ι_naturality_single (c : C)
    (s : Cocone (Discrete.functor fun p : @Shrink.{r} _ (F.smallSigmaB.{r} c) =>
      freeRep.{r} A k (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1)))
    (p : @Shrink.{r} _ (F.smallSigmaB.{r} c)) {x₁ x₂ : A} (g : x₁ ⟶ x₂)
    (q : Shrink.{r} (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1 ⟶ x₁))
    (a : Shrink.{r} k) :
    s.pt.map g (((s.ι.app ⟨p⟩).app x₁) (Finsupp.single q a)) =
      ((s.ι.app ⟨p⟩).app x₂)
        (Finsupp.single (equivShrink.{r} _ ((equivShrink.{r} _).symm q ≫ g)) a) := by
  have hnat := NatTrans.naturality_apply (s.ι.app ⟨p⟩) g (Finsupp.single q a)
  change ((s.ι.app ⟨p⟩).app x₂)
      ((freeRep.{r} A k (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1)).map g
        (Finsupp.single q a)) =
    s.pt.map g (((s.ι.app ⟨p⟩).app x₁) (Finsupp.single q a)) at hnat
  rw [freeRep_map_single] at hnat; exact hnat.symm

omit [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)] in
private lemma shrink_smul_single_one {α : Type*} (q : α) (a : Shrink.{r} k) :
    ((Shrink.linearEquiv k k) a) • Finsupp.single q ((Shrink.linearEquiv k k).symm (1 : k)) =
      Finsupp.single q a := by
  rw [Finsupp.smul_single]; congr 1
  apply (Shrink.linearEquiv k k).injective
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

private noncomputable def isColimitRestrictLeftFreeRep (c : C) :
    IsColimit (restrictLeftFreeRepColimit.{r} k F c) :=
  { desc := fun s =>
      { app := fun x => restrictLeftFreeRepDescApp.{r} k F c s x
        naturality := fun {x₁ x₂} g => by
          apply ModuleCat.hom_ext
          refine Finsupp.lhom_ext' fun u => LinearMap.ext fun a => ?_
          change restrictLeftFreeRepDescApp.{r} k F c s x₂
              ((freeRep.{r} C k c).map (i.map g) (Finsupp.single u a)) =
            s.pt.map g (restrictLeftFreeRepDescApp.{r} k F c s x₁ (Finsupp.single u a))
          have hL : restrictLeftFreeRepDescApp.{r} k F c s x₂
              ((freeRep.{r} C k c).map (i.map g) (Finsupp.single u a)) =
            (Shrink.linearEquiv k k a) •
              ((s.ι.app ⟨(sigmaFreeRepObjEquiv.{r} F c x₁ u).1⟩).app x₂)
                (Finsupp.single (equivShrink.{r} _
                  ((equivShrink.{r} _).symm (sigmaFreeRepObjEquiv.{r} F c x₁ u).2 ≫ g))
                  ((Shrink.linearEquiv k k).symm 1)) := by
            rw [freeRep_map_single, restrictLeftFreeRepDescApp_single, sigmaFreeRepObjEquiv_apply]
          rw [hL, restrictLeftFreeRepDescApp_single, LinearMap.map_smul (s.pt.map g).hom,
            cone_ι_naturality_single] }
    fac := fun s ⟨p⟩ => by
      apply NatTrans.ext; funext x; apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun q => LinearMap.ext fun a => ?_
      change restrictLeftFreeRepDescApp.{r} k F c s x
          (((restrictLeftFreeRepι.{r} k F c p).app x) (Finsupp.single q a)) =
        ((s.ι.app ⟨p⟩).app x) (Finsupp.single q a)
      rw [restrictLeftFreeRepι_app_single, sigmaFreeRepObjLinearEquiv_symm_single,
        restrictLeftFreeRepDescApp_single, Equiv.apply_symm_apply]
      exact (LinearMap.map_smul ((s.ι.app ⟨p⟩).app x).hom _ _).symm.trans
        (congrArg ((s.ι.app ⟨p⟩).app x).hom (shrink_smul_single_one k q a))
    uniq := fun s m hm => by
      apply NatTrans.ext; funext x; apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun u => LinearMap.ext fun a => ?_
      let p := (sigmaFreeRepObjEquiv.{r} F c x u).1
      let q := (sigmaFreeRepObjEquiv.{r} F c x u).2
      have hm_p := congrArg (fun α => (α.app x) (Finsupp.single q a)) (hm ⟨p⟩)
      change (m.app x) (((restrictLeftFreeRepι.{r} k F c p).app x) (Finsupp.single q a)) =
        ((s.ι.app ⟨p⟩).app x) (Finsupp.single q a) at hm_p
      rw [restrictLeftFreeRepι_app_single, sigmaFreeRepObjLinearEquiv_symm_single,
        (sigmaFreeRepObjEquiv.{r} F c x).symm_apply_apply u] at hm_p
      change (m.app x) (Finsupp.single u a) = restrictLeftFreeRepDescApp.{r} k F c s x
        (Finsupp.single u a)
      rw [hm_p, restrictLeftFreeRepDescApp_single]
      exact (congrArg ((s.ι.app ⟨p⟩).app x).hom (shrink_smul_single_one k q a).symm).trans
        (LinearMap.map_smul ((s.ι.app ⟨p⟩).app x).hom _ _) }

/-- Restriction of a free representable `C`-module `k[Hom_C(c, -)]` along `i` decomposes as a
coproduct of free representable `A`-modules `k[Hom_A(Z_A, -)]`. -/
noncomputable def restrictLeftFreeRepIso (c : C) :
    (restrictLeft.{r} k i).obj (freeRep.{r} C k c) ≅
      ∐ fun p : @Shrink.{r} _ (F.smallSigmaB.{r} c) =>
        freeRep.{r} A k (F.toA ((@equivShrink _ (F.smallSigmaB.{r} c)).symm p).1) :=
  (isColimitRestrictLeftFreeRep.{r} k F c).coconePointUniqueUpToIso (colimit.isColimit _)

end FreeRepDecomposition

/-- Restriction along `i : A ⥤ C` preserves projective objects in `CMod`. -/
theorem preservesProjectiveObjects_restrictLeft (k : Type w) [CommRing k] [Small.{r} k]
    {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
    {C : Type uC} [Category.{vC} C]
    {i : A ⥤ C} {j : B ⥤ C} (F : CategoryFactorization i j)
    [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)]
    [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)] :
    (restrictLeft.{r} k i).PreservesProjectiveObjects where
  projective_obj {P} hP := by
    let ret := retractSigmaFreeRepOfProjective.{r} C k P
    let ret' : Retract ((restrictLeft.{r} k i).obj P)
        ((restrictLeft.{r} k i).obj (∐ fun p : Σ c : Shrink.{r} C,
          P.obj ((equivShrink.{r} C).symm c) => freeRep.{r} C k ((equivShrink.{r} C).symm p.1))) :=
      { i := (restrictLeft.{r} k i).map ret.i
        r := (restrictLeft.{r} k i).map ret.r
        retract := by rw [← Functor.map_comp, ret.retract, Functor.map_id] }
    have : ∀ p : Σ c : Shrink.{r} C, P.obj ((equivShrink.{r} C).symm c),
        Projective ((restrictLeft.{r} k i).obj (freeRep.{r} C k ((equivShrink.{r} C).symm p.1))) :=
      fun p => Projective.of_iso (restrictLeftFreeRepIso.{r} k F _).symm
        (projective_sigma.{r} A k _)
    have hCoprod : Projective ((restrictLeft.{r} k i).obj (∐ fun p : Σ c : Shrink.{r} C,
        P.obj ((equivShrink.{r} C).symm c) => freeRep.{r} C k ((equivShrink.{r} C).symm p.1))) :=
      Projective.of_iso (Limits.PreservesCoproduct.iso (restrictLeft.{r} k i) _).symm
        (projective_sigma.{r} A k _)
    exact
      { factors := fun {E F'} f e _ =>
          ⟨ret'.i ≫ Projective.factorThru (ret'.r ≫ f) e, by
            rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc, ret'.retract,
              Category.id_comp]⟩ }

end Restriction

namespace CategoryFactorization

section RightModuleAndBaseChange

variable (k : Type w) [CommRing k] [Small.{r} k]
variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {i : A ⥤ C} {j : B ⥤ C} (F : CategoryFactorization i j)
variable [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)]

private lemma heq_eqToHom_comp_eq {β : Type*} [Category β] {γ : Type*} (f : γ → β)
    {Z₁ Z₂ : γ} {Y : β} (hZ : Z₁ = Z₂) (hp : f Z₁ = f Z₂)
    {h₁ : f Z₁ ⟶ Y} {h₂ : f Z₂ ⟶ Y} (hh : h₁ = eqToHom hp ≫ h₂) : h₁ ≍ h₂ := by
  subst hZ; simpa using hh

private lemma heq_comp_eqToHom_eq {β : Type*} [Category β] {γ : Type*} (f : γ → β)
    {Y : β} {Z₁ Z₂ : γ} (hZ : Z₁ = Z₂) (hp : f Z₁ = f Z₂)
    {h₁ : Y ⟶ f Z₁} {h₂ : Y ⟶ f Z₂} (hh : h₁ ≫ eqToHom hp = h₂) : h₁ ≍ h₂ := by
  subst hZ; simpa using hh

omit [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] in
private lemma sigmaB_comp_eq {X Y Z : C} {f : Y ⟶ X} {g : Z ⟶ Y} {W : C}
    (b : F.toB X ⟶ F.toB W) :
    let q₁ := f ≫ F.jLift b; let q₂ := g ≫ F.jLift (F.bPart q₁)
    (⟨F.midObj ((g ≫ f) ≫ F.jLift b), F.bPart ((g ≫ f) ≫ F.jLift b)⟩ :
        Σ T : C, F.toB Z ⟶ F.toB T) = ⟨F.midObj q₂, F.bPart q₂⟩ := by
  intro q₁ q₂
  have hcomp : (g ≫ f) ≫ F.jLift b =
      F.jLift (F.bPart q₂) ≫ F.iLift (F.aPart q₂ ≫ F.aPart q₁) := by
    calc (g ≫ f) ≫ F.jLift b = g ≫ q₁ := Category.assoc _ _ _
      _ = g ≫ (F.jLift (F.bPart q₁) ≫ F.iLift (F.aPart q₁)) := by rw [← F.eq_jLift_comp_iLift q₁]
      _ = q₂ ≫ F.iLift (F.aPart q₁) := (Category.assoc _ _ _).symm
      _ = F.jLift (F.bPart q₂) ≫ F.iLift (F.aPart q₂ ≫ F.aPart q₁) := by
          conv_lhs => rw [F.eq_jLift_comp_iLift q₂, Category.assoc, ← F.iLift_comp]
  have hmid : F.midObj ((g ≫ f) ≫ F.jLift b) = F.midObj q₂ := by
    dsimp only [midObj]; rw [hcomp, homEquiv_jLift_comp_iLift]; rfl
  refine Sigma.ext hmid ?_
  exact heq_comp_eqToHom_eq F.toB hmid (congrArg F.toB hmid)
    (bPart_eq_of_eq_jLift_comp_iLift hcomp hmid)

/-- The canonical right `C`-module `G_B : Cᵒᵖ ⥤ ModuleCat.{r} k` associated to a category
factorization `C = A ∘ B`, sending `X` to `k[Σ Z, Hom_B(X_B, Z_B)]` with action by `f : X' ⟶ X`
sending `(Z, b)` to the `B`-component of `f ≫ jLift b`. -/
@[expose] noncomputable def rightModule : ModC.{r} C k where
  obj X := ModuleCat.of k
    (@Shrink.{r} (Σ Z : C, F.toB X.unop ⟶ F.toB Z) (F.smallSigmaB.{r} X.unop) →₀ Shrink.{r} k)
  map {X Y} f := ModuleCat.ofHom (Finsupp.lmapDomain (Shrink.{r} k) k fun s =>
    let p := (@equivShrink _ (F.smallSigmaB.{r} X.unop)).symm s
    let q := f.unop ≫ F.jLift p.2
    @equivShrink _ (F.smallSigmaB.{r} Y.unop) ⟨F.midObj q, F.bPart q⟩)
  map_id X := by
    apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
    change Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a) = Finsupp.single s a
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; congr 1
    apply (@equivShrink _ (F.smallSigmaB.{r} X.unop)).symm.injective; rw [Equiv.symm_apply_apply]
    set p := (@equivShrink _ (F.smallSigmaB.{r} X.unop)).symm s
    change (⟨F.midObj (𝟙 X.unop ≫ F.jLift p.2), F.bPart (𝟙 X.unop ≫ F.jLift p.2)⟩ :
        Σ Z : C, F.toB X.unop ⟶ F.toB Z) = p
    rw [Category.id_comp]
    exact Sigma.ext (F.midObj_jLift p.2)
      (heq_comp_eqToHom_eq F.toB (F.midObj_jLift p.2) (congrArg F.toB (F.midObj_jLift p.2))
        (bPart_jLift F p.2))
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext; refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
    change Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a) =
      Finsupp.lmapDomain (Shrink.{r} k) k _
        (Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a))
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; congr 1
    apply (@equivShrink _ (F.smallSigmaB.{r} Z.unop)).symm.injective
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact F.sigmaB_comp_eq ((@equivShrink _ (F.smallSigmaB.{r} X.unop)).symm s).2

/-- Object evaluation formula for the canonical factorization right module `rightModule`. -/
theorem rightModule_obj (X : Cᵒᵖ) :
    (F.rightModule.{r} k).obj X = ModuleCat.of k
      (@Shrink.{r} (Σ Z : C, F.toB X.unop ⟶ F.toB Z) (F.smallSigmaB.{r} X.unop) →₀ Shrink.{r} k) :=
  rfl

/-- Morphism action formula on basis elements for `rightModule`. -/
@[simp]
theorem rightModule_map_single {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (s : @Shrink.{r} (Σ Z : C, F.toB X.unop ⟶ F.toB Z) (F.smallSigmaB.{r} X.unop))
    (a : Shrink.{r} k) :
    (F.rightModule.{r} k).map f (Finsupp.single s a) =
      Finsupp.single (@equivShrink _ (F.smallSigmaB.{r} Y.unop)
        ⟨F.midObj (f.unop ≫ F.jLift ((@equivShrink _ (F.smallSigmaB.{r} X.unop)).symm s).2),
         F.bPart (f.unop ≫ F.jLift ((@equivShrink _ (F.smallSigmaB.{r} X.unop)).symm s).2)⟩) a := by
  change Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private noncomputable def basisElement (X Z : C) (b : F.toB X ⟶ F.toB Z) (a : Shrink.{r} k) :
    (F.rightModule.{r} k).obj (op X) :=
  Finsupp.single (@equivShrink _ (F.smallSigmaB.{r} X) ⟨Z, b⟩) a

private lemma single_eq_basisElement {X : C}
    (s : @Shrink.{r} (Σ Z : C, F.toB X ⟶ F.toB Z) (F.smallSigmaB.{r} X)) (r : Shrink.{r} k) :
    Finsupp.single s r = basisElement.{r} k F X ((@equivShrink _ (F.smallSigmaB.{r} X)).symm s).1
      ((@equivShrink _ (F.smallSigmaB.{r} X)).symm s).2 r := by
  dsimp [basisElement]; rw [Equiv.apply_symm_apply]

private lemma basisElement_add (X Z : C) (b : F.toB X ⟶ F.toB Z) (r₁ r₂ : Shrink.{r} k) :
    basisElement.{r} k F X Z b (r₁ + r₂) =
      basisElement.{r} k F X Z b r₁ + basisElement.{r} k F X Z b r₂ := Finsupp.single_add _ r₁ r₂

private lemma basisElement_smul (X Z : C) (b : F.toB X ⟶ F.toB Z) (c : k) (r : Shrink.{r} k) :
    basisElement.{r} k F X Z b (c • r) = c • basisElement.{r} k F X Z b r :=
  (Finsupp.smul_single c _ r).symm

private lemma basisElement_congr {X Z₁ Z₂ : C} (hZ : Z₁ = Z₂)
    {b₁ : F.toB X ⟶ F.toB Z₁} {b₂ : F.toB X ⟶ F.toB Z₂}
    (hb : b₁ ≫ eqToHom (congrArg F.toB hZ) = b₂) (r : Shrink.{r} k) :
    basisElement.{r} k F X Z₁ b₁ r = basisElement.{r} k F X Z₂ b₂ r := by
  subst hZ; simp only [eqToHom_refl, Category.comp_id] at hb; rw [hb]

omit [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] in
private lemma sigmaB_midObj_bPart_congr {X Y : C} (f : Y ⟶ X)
    {p q : Σ Z : C, F.toB X ⟶ F.toB Z} (h : p = q) :
    (⟨F.midObj (f ≫ F.jLift p.2), F.bPart (f ≫ F.jLift p.2)⟩ : Σ Z : C, F.toB Y ⟶ F.toB Z) =
      ⟨F.midObj (f ≫ F.jLift q.2), F.bPart (f ≫ F.jLift q.2)⟩ := by subst h; rfl

private lemma rightModule_map_basisElement {X Y : C} (f : Y ⟶ X) (Z : C)
    (b : F.toB X ⟶ F.toB Z) (a : Shrink.{r} k) :
    (F.rightModule.{r} k).map f.op (basisElement.{r} k F X Z b a) =
      basisElement.{r} k F Y (F.midObj (f ≫ F.jLift b)) (F.bPart (f ≫ F.jLift b)) a := by
  dsimp [basisElement]; rw [rightModule_map_single]; simp only [Quiver.Hom.unop_op]; congr 2
  exact sigmaB_midObj_bPart_congr F f (Equiv.symm_apply_apply _ ⟨Z, b⟩)

private noncomputable def constToShrink (a : A) :
    (constFunctor.{r} A k).obj (op a) ≃ₗ[k] Shrink.{r} k :=
  (constFunctorLinearEquiv.{r} A k (op a)).trans (Shrink.linearEquiv k k).symm

private noncomputable def tensorToStep [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (M : CMod.{r} C k) (X : C)
    (s : @Shrink.{r} (Σ Z : C, F.toB X ⟶ F.toB Z) (F.smallSigmaB.{r} X)) :
    Shrink.{r} k →ₗ[k]
      M.obj X →ₗ[k] functorTensorObj.{r} A k (constFunctor.{r} A k) (i ⋙ M) :=
  let p := (@equivShrink _ (F.smallSigmaB.{r} X)).symm s
  { toFun := fun r =>
      { toFun := fun m =>
          functorTensor.ι.{r} A k (constFunctor.{r} A k) (i ⋙ M)
            (F.toA p.1) ((constToShrink.{r} k (F.toA p.1)).symm r ⊗ₜ[k]
              M.map (F.jLift p.2 ≫ eqToHom (F.i_obj_toA p.1).symm) m)
        map_add' := fun m₁ m₂ => by rw [map_add, TensorProduct.tmul_add, map_add]
        map_smul' := fun c m => by rw [map_smul, TensorProduct.tmul_smul, map_smul]; rfl }
    map_add' := fun r₁ r₂ => by
      ext m; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      rw [map_add, TensorProduct.add_tmul, map_add]
    map_smul' := fun c r => by
      ext m; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
      rw [map_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul] }

private noncomputable def tensorToBilin [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (M : CMod.{r} C k) (X : C) :
    (F.rightModule.{r} k).obj (op X) →ₗ[k]
      M.obj X →ₗ[k] functorTensorObj.{r} A k (constFunctor.{r} A k) (i ⋙ M) :=
  Finsupp.lsum k (tensorToStep.{r} k F M X)

private lemma tensorToBilin_basis [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (M : CMod.{r} C k) (X Z : C) (b : F.toB X ⟶ F.toB Z) (r : Shrink.{r} k) (m : M.obj X) :
    tensorToBilin.{r} k F M X (basisElement.{r} k F X Z b r) m =
      functorTensor.ι.{r} A k (constFunctor.{r} A k) (i ⋙ M) (F.toA Z)
        ((constToShrink.{r} k (F.toA Z)).symm r ⊗ₜ[k]
          M.map (F.jLift b ≫ eqToHom (F.i_obj_toA Z).symm) m) := by
  change (Finsupp.lsum k (tensorToStep.{r} k F M X))
    (Finsupp.single (@equivShrink _ (F.smallSigmaB.{r} X) ⟨Z, b⟩) r) m = _
  rw [Finsupp.lsum_single]
  have h : ∀ p : Σ Z' : C, F.toB X ⟶ F.toB Z', p = ⟨Z, b⟩ →
      functorTensor.ι.{r} A k (constFunctor.{r} A k) (i ⋙ M) (F.toA p.1)
          ((constToShrink.{r} k (F.toA p.1)).symm r ⊗ₜ[k]
            M.map (F.jLift p.2 ≫ eqToHom (F.i_obj_toA p.1).symm) m) =
        functorTensor.ι.{r} A k (constFunctor.{r} A k) (i ⋙ M) (F.toA Z)
          ((constToShrink.{r} k (F.toA Z)).symm r ⊗ₜ[k]
            M.map (F.jLift b ≫ eqToHom (F.i_obj_toA Z).symm) m) := by intro p hp; subst hp; rfl
  exact h _ (Equiv.symm_apply_apply (@equivShrink _ (F.smallSigmaB.{r} X)) ⟨Z, b⟩)

private lemma tensorTo_naturality [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (M : CMod.{r} C k) (X Y : C) (h : X ⟶ Y)
    (g : (F.rightModule.{r} k).obj (op Y)) (m : M.obj X) :
    tensorToBilin.{r} k F M X ((F.rightModule.{r} k).map h.op g) m =
      tensorToBilin.{r} k F M Y g (M.map h m) := by
  suffices hlin :
      ((tensorToBilin.{r} k F M X).flip m).comp ((F.rightModule.{r} k).map h.op).hom =
        (tensorToBilin.{r} k F M Y).flip (M.map h m) from DFunLike.congr_fun hlin g
  refine Finsupp.lhom_ext' fun s => LinearMap.ext fun r => ?_
  change tensorToBilin.{r} k F M X ((F.rightModule.{r} k).map h.op (Finsupp.single s r)) m =
    tensorToBilin.{r} k F M Y (Finsupp.single s r) (M.map h m)
  rw [single_eq_basisElement.{r} k F s r, rightModule_map_basisElement]
  set p := (@equivShrink _ (F.smallSigmaB.{r} Y)).symm s
  set q := h ≫ F.jLift p.2
  rw [tensorToBilin_basis, tensorToBilin_basis]
  have hcond := functorTensor.condition_tmul.{r} A k (constFunctor.{r} A k)
    (i ⋙ M) (F.aPart q) ((constToShrink.{r} k (F.toA p.1)).symm r)
    (M.map (F.jLift (F.bPart q) ≫ eqToHom (F.i_obj_toA (F.midObj q)).symm) m)
  have hmap : (constFunctor.{r} A k).map (F.aPart q).op
      ((constToShrink.{r} k (F.toA p.1)).symm r) =
      (constToShrink.{r} k (F.toA (F.midObj q))).symm r := by
    apply (constToShrink.{r} k (F.toA (F.midObj q))).injective
    rw [LinearEquiv.apply_symm_apply]; dsimp only [constToShrink, LinearEquiv.trans_apply]
    rw [constFunctorLinearEquiv_map]
    change (Shrink.linearEquiv k k).symm ((constFunctorLinearEquiv.{r} A k (op (F.toA p.1)))
      ((constFunctorLinearEquiv.{r} A k (op (F.toA p.1))).symm
        ((Shrink.linearEquiv k k) r))) = r
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  rw [hmap] at hcond; rw [hcond]; congr 2
  change (M.map (F.jLift (F.bPart q) ≫ eqToHom (F.i_obj_toA (F.midObj q)).symm) ≫
      M.map (i.map (F.aPart q))) m =
    (M.map h ≫ M.map (F.jLift p.2 ≫ eqToHom (F.i_obj_toA p.1).symm)) m
  rw [← M.map_comp, ← M.map_comp]; congr 1
  apply congrArg (fun φ : M.obj X ⟶ M.obj (i.obj (F.toA p.1)) => ConcreteCategory.hom φ)
  apply congrArg M.map
  have hfac : F.jLift (F.bPart q) ≫ F.iLift (F.aPart q) = h ≫ F.jLift p.2 :=
    (F.eq_jLift_comp_iLift q).symm
  calc (F.jLift (F.bPart q) ≫ eqToHom (F.i_obj_toA (F.midObj q)).symm) ≫ i.map (F.aPart q)
      = F.jLift (F.bPart q) ≫ eqToHom (F.i_obj_toA (F.midObj q)).symm ≫ i.map (F.aPart q) :=
          Category.assoc _ _ _
    _ = F.jLift (F.bPart q) ≫ F.iLift (F.aPart q) ≫ eqToHom (F.i_obj_toA p.1).symm := by
          simp [CategoryFactorization.iLift_def, Category.assoc]
    _ = (h ≫ F.jLift p.2) ≫ eqToHom (F.i_obj_toA p.1).symm := by rw [← Category.assoc, hfac]
    _ = h ≫ F.jLift p.2 ≫ eqToHom (F.i_obj_toA p.1).symm := Category.assoc _ _ _

private noncomputable def tensorTo [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (M : CMod.{r} C k) :
    functorTensorObj.{r} C k (F.rightModule.{r} k) M ⟶
      functorTensorObj.{r} A k (constFunctor.{r} A k) (i ⋙ M) :=
  functorTensor.descBilin.{r} C k (F.rightModule.{r} k) M
    (tensorToBilin.{r} k F M)
    (fun X Y h g m => tensorTo_naturality k F M X Y h g m)

private lemma tensorTo_ι_basis [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    {M : CMod.{r} C k} (X Z : C)
    (b : F.toB X ⟶ F.toB Z) (r : Shrink.{r} k) (m : M.obj X) :
    tensorTo.{r} k F M (functorTensor.ι.{r} C k (F.rightModule.{r} k) M X
        (basisElement.{r} k F X Z b r ⊗ₜ[k] m)) =
      functorTensor.ι.{r} A k (constFunctor.{r} A k) (i ⋙ M) (F.toA Z)
        ((constToShrink.{r} k (F.toA Z)).symm r ⊗ₜ[k]
          M.map (F.jLift b ≫ eqToHom (F.i_obj_toA Z).symm) m) :=
  (functorTensor.ι_descBilin_tmul.{r} C k (F.rightModule.{r} k) M
    (tensorToBilin.{r} k F M) (fun X Y h g m => tensorTo_naturality k F M X Y h g m)
    X (basisElement.{r} k F X Z b r) m).trans (tensorToBilin_basis k F M X Z b r m)

private noncomputable def tensorInv [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (M : CMod.{r} C k) :
    functorTensorObj.{r} A k (constFunctor.{r} A k) (i ⋙ M) ⟶
      functorTensorObj.{r} C k (F.rightModule.{r} k) M :=
  functorTensor.descBilin.{r} A k (constFunctor.{r} A k) (i ⋙ M)
    (fun a =>
      { toFun := fun r =>
          { toFun := fun v =>
              functorTensor.ι.{r} C k (F.rightModule.{r} k) M (i.obj a)
                (basisElement.{r} k F (i.obj a) (i.obj a) (𝟙 (F.toB (i.obj a)))
                  (constToShrink.{r} k a r) ⊗ₜ[k] v)
            map_add' := fun v₁ v₂ => by rw [TensorProduct.tmul_add, map_add]
            map_smul' := fun c v => by rw [TensorProduct.tmul_smul, map_smul]; rfl }
        map_add' := fun r₁ r₂ => by
          ext v; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [map_add, basisElement_add, TensorProduct.add_tmul, map_add]
        map_smul' := fun c r => by
          ext v
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [map_smul, basisElement_smul, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
            map_smul] })
    (fun a₁ a₂ α r v => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Functor.comp_map]
      have hconst : constToShrink.{r} k a₁ ((constFunctor.{r} A k).map α.op r) =
          constToShrink.{r} k a₂ r := by
        dsimp only [constToShrink, LinearEquiv.trans_apply]; rw [constFunctorLinearEquiv_map]
      rw [hconst]
      have hcond := functorTensor.condition_tmul.{r} C k (F.rightModule.{r} k) M (i.map α)
        (basisElement.{r} k F (i.obj a₂) (i.obj a₂) (𝟙 (F.toB (i.obj a₂)))
          (constToShrink.{r} k a₂ r)) v
      rw [← hcond, rightModule_map_basisElement]; congr 2
      let α' : F.toA (i.obj a₁) ⟶ F.toA (i.obj a₂) :=
        eqToHom (F.toA_i_obj_eq a₁) ≫ α ≫ eqToHom (F.toA_i_obj_eq a₂).symm
      have hiLift : i.map α ≫ F.jLift (𝟙 (F.toB (i.obj a₂))) = F.iLift α' := by
        rw [F.jLift_id, Category.comp_id, CategoryFactorization.iLift_def]
        simp only [α', Functor.map_comp, Category.assoc]
        have h1 : eqToHom (F.i_obj_toA (i.obj a₁)).symm ≫
            i.map (eqToHom (F.toA_i_obj_eq a₁)) = 𝟙 (i.obj a₁) := by
          rw [eqToHom_map, eqToHom_trans, eqToHom_refl]
        have h2 : i.map (eqToHom (F.toA_i_obj_eq a₂).symm) ≫
            eqToHom (F.i_obj_toA (i.obj a₂)) = 𝟙 (i.obj a₂) := by
          rw [eqToHom_map, eqToHom_trans, eqToHom_refl]
        rw [← Category.assoc, ← Category.assoc, h1, Category.id_comp, h2, Category.comp_id]
      rw [hiLift]
      exact (basisElement_congr k F (F.midObj_iLift α') (F.bPart_iLift α')
        (constToShrink.{r} k a₂ r)).symm)

private lemma tensorInv_ι [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    {M : CMod.{r} C k} (a : A) (r : (constFunctor.{r} A k).obj (op a)) (v : M.obj (i.obj a)) :
    tensorInv.{r} k F M (functorTensor.ι.{r} A k (constFunctor.{r} A k)
        (i ⋙ M) a (r ⊗ₜ[k] v)) =
      functorTensor.ι.{r} C k (F.rightModule.{r} k) M (i.obj a)
        (basisElement.{r} k F (i.obj a) (i.obj a) (𝟙 (F.toB (i.obj a)))
          (constToShrink.{r} k a r) ⊗ₜ[k] v) :=
  functorTensor.ι_descBilin_tmul.{r} A k (constFunctor.{r} A k) (i ⋙ M) _ _ a r v

/-- Canonical natural isomorphism `G_B ⊗_C (-) ≅ k*_A ⊗_A i^*(-)` of functors
`CMod C k ⥤ ModuleCat k`. -/
noncomputable def tensorNatIso [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)] :
    functorTensorRight.{r} C k (F.rightModule.{r} k) ≅
      restrictLeft.{r} k i ⋙ functorTensorRight.{r} A k (constFunctor.{r} A k) :=
  NatIso.ofComponents
    (fun M =>
      { hom := tensorTo.{r} k F M
        inv := tensorInv.{r} k F M
        hom_inv_id := by
          apply functorTensor.hom_ext_tmul.{r} C k
          intro X g m
          suffices hlin :
              ((tensorInv.{r} k F M).hom.comp ((tensorTo.{r} k F M).hom.comp
                ((functorTensor.ι.{r} C k (F.rightModule.{r} k) M X).hom.comp
                  ((TensorProduct.mk k ((F.rightModule.{r} k).obj (op X))
                    (M.obj X)).flip m)))) =
              ((functorTensor.ι.{r} C k (F.rightModule.{r} k) M X).hom.comp
                ((TensorProduct.mk k ((F.rightModule.{r} k).obj (op X))
                  (M.obj X)).flip m)) from DFunLike.congr_fun hlin g
          refine Finsupp.lhom_ext' fun s => LinearMap.ext fun r => ?_
          change (tensorInv.{r} k F M) ((tensorTo.{r} k F M)
              (functorTensor.ι.{r} C k (F.rightModule.{r} k) M X
                (Finsupp.single s r ⊗ₜ[k] m))) =
            functorTensor.ι.{r} C k (F.rightModule.{r} k) M X (Finsupp.single s r ⊗ₜ[k] m)
          rw [single_eq_basisElement.{r} k F s r, tensorTo_ι_basis,
            tensorInv_ι, LinearEquiv.apply_symm_apply]
          set p := (@equivShrink _ (F.smallSigmaB.{r} X)).symm s
          set h := F.jLift p.2 ≫ eqToHom (F.i_obj_toA p.1).symm
          have hcond := functorTensor.condition_tmul.{r} C k (F.rightModule.{r} k) M h
            (basisElement.{r} k F (i.obj (F.toA p.1)) (i.obj (F.toA p.1))
              (𝟙 (F.toB (i.obj (F.toA p.1)))) r) m
          rw [← hcond, rightModule_map_basisElement]; congr 2
          let aEq : F.toA (i.obj (F.toA p.1)) = F.toA p.1 := F.toA_i_obj_eq (F.toA p.1)
          have hh : h ≫ F.jLift (𝟙 (F.toB (i.obj (F.toA p.1)))) =
              F.jLift p.2 ≫ F.iLift (eqToHom aEq.symm) := by
            rw [F.jLift_id, Category.comp_id, CategoryFactorization.iLift_def]
            have hcomp : i.map (eqToHom aEq.symm) ≫ eqToHom (F.i_obj_toA (i.obj (F.toA p.1))) =
                𝟙 (i.obj (F.toA p.1)) := by
              rw [eqToHom_map, eqToHom_trans, eqToHom_refl]
            dsimp only [h]; rw [hcomp, Category.comp_id]
          rw [hh]
          have hmid : F.midObj (F.jLift p.2 ≫ F.iLift (eqToHom aEq.symm)) = p.1 :=
            congrArg Sigma.fst (F.homEquiv_jLift_comp_iLift p.2 (eqToHom aEq.symm))
          exact basisElement_congr k F hmid (bPart_jLift_comp_iLift p.2 (eqToHom aEq.symm)) r
        inv_hom_id := by
          apply functorTensor.hom_ext_tmul.{r} A k
          intro a r v
          let v' : M.obj (i.obj a) := v
          change (tensorTo.{r} k F M) ((tensorInv.{r} k F M)
              (functorTensor.ι.{r} A k (constFunctor.{r} A k) (i ⋙ M) a (r ⊗ₜ[k] v'))) =
            functorTensor.ι.{r} A k (constFunctor.{r} A k) (i ⋙ M) a (r ⊗ₜ[k] v')
          rw [tensorInv_ι, tensorTo_ι_basis]
          have hcond := functorTensor.condition_tmul.{r} A k (constFunctor.{r} A k)
            (i ⋙ M) (eqToHom (F.toA_i_obj_eq a)) r
            (M.map (F.jLift (𝟙 (F.toB (i.obj a))) ≫
              eqToHom (F.i_obj_toA (i.obj a)).symm) v')
          have hmap : (constFunctor.{r} A k).map (eqToHom (F.toA_i_obj_eq a)).op r =
              (constToShrink.{r} k (F.toA (i.obj a))).symm (constToShrink.{r} k a r) := by
            apply (constToShrink.{r} k (F.toA (i.obj a))).injective
            rw [LinearEquiv.apply_symm_apply]; dsimp only [constToShrink, LinearEquiv.trans_apply]
            rw [constFunctorLinearEquiv_map]
          rw [hmap] at hcond; rw [hcond]; congr 2
          change (M.map (F.jLift (𝟙 _) ≫ eqToHom (F.i_obj_toA (i.obj a)).symm) ≫
              M.map (i.map (eqToHom (F.toA_i_obj_eq a)))) v' = v'
          rw [← M.map_comp, F.jLift_id, Category.id_comp, eqToHom_map, eqToHom_trans,
            eqToHom_refl, M.map_id]; rfl })
    (fun {M₁ M₂} α => by
      apply functorTensor.hom_ext_tmul.{r} C k
      intro X g m
      suffices hlin :
          ((tensorTo.{r} k F M₂).hom.comp
            (((functorTensorRight.{r} C k (F.rightModule.{r} k)).map α).hom.comp
              ((functorTensor.ι.{r} C k (F.rightModule.{r} k) M₁ X).hom.comp
                ((TensorProduct.mk k ((F.rightModule.{r} k).obj (op X))
                  (M₁.obj X)).flip m)))) =
          ((((functorTensorRight.{r} A k (constFunctor.{r} A k)).map
              (Functor.whiskerLeft i α)).hom.comp (tensorTo.{r} k F M₁).hom).comp
            ((functorTensor.ι.{r} C k (F.rightModule.{r} k) M₁ X).hom.comp
              ((TensorProduct.mk k ((F.rightModule.{r} k).obj (op X))
                (M₁.obj X)).flip m))) from DFunLike.congr_fun hlin g
      refine Finsupp.lhom_ext' fun s => LinearMap.ext fun r => ?_
      change (tensorTo.{r} k F M₂)
          (((functorTensorRight.{r} C k (F.rightModule.{r} k)).map α)
            ((functorTensor.ι.{r} C k (F.rightModule.{r} k) M₁ X)
              (Finsupp.single s r ⊗ₜ[k] m))) =
        ((functorTensorRight.{r} A k (constFunctor.{r} A k)).map (Functor.whiskerLeft i α))
          ((tensorTo.{r} k F M₁)
            ((functorTensor.ι.{r} C k (F.rightModule.{r} k) M₁ X)
              (Finsupp.single s r ⊗ₜ[k] m)))
      rw [single_eq_basisElement.{r} k F s r, functorTensor.mapRight_ι_tmul,
        tensorTo_ι_basis, tensorTo_ι_basis, functorTensor.mapRight_ι_tmul]; congr 2
      exact (NatTrans.naturality_apply α
        (F.jLift ((@equivShrink _ (F.smallSigmaB.{r} X)).symm s).2 ≫
          eqToHom (F.i_obj_toA _).symm) m).symm)

omit [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] in
private lemma heq_comp_cancel {D : Type*} [Category D]
    {X Y Z X' Y' Z' : D} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {g₁ : X' ⟶ Y'} {g₂ : Y' ⟶ Z'}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (h1 : f₁ ≍ g₁) (h2 : f₂ ≍ g₂) :
    f₁ ≫ f₂ ≍ g₁ ≫ g₂ := by
  subst hX; subst hY; subst hZ; cases h1; cases h2; rfl

open scoped CategoryTheory.FunctorHomology in
private noncomputable def mappedResolution [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    {M : CMod.{r} C k} (P : ProjectiveResolution M) :
    ProjectiveResolution ((restrictLeft.{r} k i).obj M) :=
  have := preservesProjectiveObjects_restrictLeft.{r} k F
  (restrictLeft.{r} k i).mapProjectiveResolution P

open scoped CategoryTheory.FunctorHomology in
/-- **Słomińska--Zimmermann Base-Change Theorem**: for every degree `n : ℕ` and left `C`-module
`M`, `Tor_n^C(G_B, M) ≅ Tor_n^A(k*_A, M ∘ i)`. -/
noncomputable def torIso [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (n : ℕ) (M : CMod.{r} C k) :
    (functorTor.{r} C k n (F.rightModule.{r} k)).obj M ≅
      (functorTor.{r} A k n (constFunctor.{r} A k)).obj ((restrictLeft.{r} k i).obj M) :=
  let P : ProjectiveResolution M := projectiveResolution M
  let P' : ProjectiveResolution ((restrictLeft.{r} k i).obj M) := mappedResolution.{r} k F P
  let hIso := (HomologicalComplex.homologyFunctor (ModuleCat.{r} k) (ComplexShape.down ℕ) n).mapIso
    ((Functor.mapHomologicalComplexCompIso (tensorNatIso.{r} k F).symm
      (ComplexShape.down ℕ)).symm.app P.complex)
  let hP' :
      ((functorTensorRight.{r} A k (constFunctor.{r} A k)).leftDerived n).obj
          ((restrictLeft.{r} k i).obj M) ≅
        (HomologicalComplex.homologyFunctor (ModuleCat.{r} k) (ComplexShape.down ℕ) n).obj
          (((restrictLeft.{r} k i).mapHomologicalComplex (ComplexShape.down ℕ) ⋙
            (functorTensorRight.{r} A k (constFunctor.{r} A k)).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj P.complex) :=
    P'.isoLeftDerivedObj (functorTensorRight.{r} A k (constFunctor.{r} A k)) n
  (P.isoLeftDerivedObj (functorTensorRight.{r} C k (F.rightModule.{r} k)) n) ≪≫
    hIso ≪≫ hP'.symm

open scoped CategoryTheory.FunctorHomology in
/-- Naturality of the Słomińska--Zimmermann isomorphism `torIso` in `M : CMod C k`. -/
theorem torIso_naturality [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (n : ℕ) {M₁ M₂ : CMod.{r} C k} (α : M₁ ⟶ M₂) :
    (functorTor.{r} C k n (F.rightModule.{r} k)).map α ≫ (torIso.{r} k F n M₂).hom =
      (torIso.{r} k F n M₁).hom ≫
        (functorTor.{r} A k n (constFunctor.{r} A k)).map ((restrictLeft.{r} k i).map α) := by
  have : (restrictLeft.{r} k i).PreservesProjectiveObjects :=
    preservesProjectiveObjects_restrictLeft.{r} k F
  let P₁ : ProjectiveResolution M₁ := projectiveResolution M₁
  let P₂ : ProjectiveResolution M₂ := projectiveResolution M₂
  let fC := ProjectiveResolution.lift α P₁ P₂
  let P₁' := mappedResolution.{r} k F P₁
  let P₂' := mappedResolution.{r} k F P₂
  let fA : P₁'.complex ⟶ P₂'.complex := ((restrictLeft.{r} k i).mapHomologicalComplex _).map fC
  have hfA : fA ≫ P₂'.π =
      P₁'.π ≫ (ChainComplex.single₀ _).map ((restrictLeft.{r} k i).map α) := by
    let S := (HomologicalComplex.singleMapHomologicalComplex (restrictLeft.{r} k i)
      (ComplexShape.down ℕ) 0).hom
    have hnat := S.naturality α; dsimp only [Functor.comp_map] at hnat
    have h12 : ((restrictLeft.{r} k i).mapHomologicalComplex (ComplexShape.down ℕ)).map fC ≫
        (((restrictLeft.{r} k i).mapHomologicalComplex _).map P₂.π ≫ S.app M₂) =
        (((restrictLeft.{r} k i).mapHomologicalComplex _).map P₁.π ≫ S.app M₁) ≫
          (HomologicalComplex.single (CMod.{r} A k) (ComplexShape.down ℕ) 0).map
            ((restrictLeft.{r} k i).map α) := by
      rw [← Category.assoc, ← Functor.map_comp, ProjectiveResolution.lift_commutes,
        Functor.map_comp, Category.assoc]
      exact congrArg (_ ≫ ·) hnat
    exact eq_of_heq ((heq_comp_cancel rfl rfl rfl HEq.rfl
        (heq_of_eq (Functor.mapProjectiveResolution_π _ P₂))).trans ((heq_of_eq h12).trans
        (heq_comp_cancel rfl rfl rfl (heq_of_eq (Functor.mapProjectiveResolution_π _ P₁))
          HEq.rfl).symm))
  have h1 := Functor.leftDerived_map_eq (functorTensorRight.{r} C k (F.rightModule.{r} k))
    n α fC (ProjectiveResolution.lift_commutes α P₁ P₂)
  have h2 := Functor.leftDerived_map_eq (functorTensorRight.{r} A k (constFunctor.{r} A k))
    n ((restrictLeft.{r} k i).map α) fA hfA
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{r} k) (ComplexShape.down ℕ) n
  let FC := (functorTensorRight.{r} C k (F.rightModule.{r} k)).mapHomologicalComplex
    (ComplexShape.down ℕ)
  let FA := (functorTensorRight.{r} A k (constFunctor.{r} A k)).mapHomologicalComplex
    (ComplexShape.down ℕ)
  let ηNat := (Functor.mapHomologicalComplexCompIso (tensorNatIso.{r} k F).symm
    (ComplexShape.down ℕ)).symm.hom
  let η₁ := H.map (ηNat.app P₁.complex); let η₂ := H.map (ηNat.app P₂.complex)
  have hnatH : H.map (FC.map fC) ≫ η₂ = η₁ ≫ H.map (FA.map fA) := by
    have h := congrArg H.map (ηNat.naturality fC); rwa [Functor.map_comp, Functor.map_comp] at h
  have hL : (functorTor.{r} C k n (F.rightModule.{r} k)).map α ≫ (torIso.{r} k F n M₂).hom =
      (P₁.isoLeftDerivedObj _ n).hom ≫ (H.map (FC.map fC) ≫ η₂) ≫
        (P₂'.isoLeftDerivedObj _ n).inv := by
    change ((functorTensorRight.{r} C k (F.rightModule.{r} k)).leftDerived n).map α ≫
        (P₂.isoLeftDerivedObj _ n).hom ≫ η₂ ≫ (P₂'.isoLeftDerivedObj _ n).inv = _
    rw [h1]; simp only [Category.assoc, Iso.inv_hom_id_assoc]; rfl
  have hR : (torIso.{r} k F n M₁).hom ≫
        (functorTor.{r} A k n (constFunctor.{r} A k)).map ((restrictLeft.{r} k i).map α) =
      (P₁.isoLeftDerivedObj _ n).hom ≫ (η₁ ≫ H.map (FA.map fA)) ≫
        (P₂'.isoLeftDerivedObj _ n).inv := by
    have hca : ∀ {a b c d e f : ModuleCat.{r} k} (x₁ : a ⟶ b) (x₂ : b ⟶ c)
        (x₃ : c ⟶ d) (x₄ : d ⟶ c) (x₅ : c ⟶ e) (x₆ : e ⟶ f), x₃ ≫ x₄ = 𝟙 c →
        (x₁ ≫ x₂ ≫ x₃) ≫ (x₄ ≫ x₅ ≫ x₆) = x₁ ≫ (x₂ ≫ x₅) ≫ x₆ := by
      intro a b c d e f x₁ x₂ x₃ x₄ x₅ x₆ h
      simp only [Category.assoc]; rw [← Category.assoc x₃, h, Category.id_comp]
    let iso₁ := P₁'.isoLeftDerivedObj (functorTensorRight.{r} A k (constFunctor.{r} A k)) n
    exact (congrArg (((P₁.isoLeftDerivedObj _ n).hom ≫ η₁ ≫ iso₁.inv) ≫ ·) h2).trans
      (hca (P₁.isoLeftDerivedObj _ n).hom η₁ iso₁.inv iso₁.hom ((FA ⋙ H).map fA)
        (P₂'.isoLeftDerivedObj _ n).inv (Iso.inv_hom_id iso₁))
  exact hL.trans ((congrArg (fun φ =>
    (P₁.isoLeftDerivedObj _ n).hom ≫ φ ≫ (P₂'.isoLeftDerivedObj _ n).inv) hnatH).trans hR.symm)
end RightModuleAndBaseChange

section GroupoidForm

variable (k : Type w) [CommRing k] [Small.{r} k]
variable {A : Type uA} [Category.{vA} A] {B : Type uB} [Groupoid.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {i : A ⥤ C} {j : B ⥤ C} (F : CategoryFactorization i j)
variable [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)]

/-- When `B` is a groupoid, the dualized right `C`-module `B_B` sending `X` to
`k[Σ Z, Hom_B(Z_B, X_B)]` with action by `f : Y ⟶ X` sending `(Z, h)` to `(Z', (b')⁻¹)`. -/
@[expose]
noncomputable def groupoidRightModule : ModC.{r} C k where
  obj X :=
    ModuleCat.of k
      (@Shrink.{r} (Σ Z : C, F.toB Z ⟶ F.toB X.unop) (F.smallSigmaBGroupoid.{r} X.unop) →₀
        Shrink.{r} k)
  map {X Y} f :=
    ModuleCat.ofHom
      (Finsupp.lmapDomain (Shrink.{r} k) k fun s =>
        let p := (@equivShrink _ (F.smallSigmaBGroupoid.{r} X.unop)).symm s
        let q := f.unop ≫ F.jLift (CategoryTheory.inv p.2)
        @equivShrink _ (F.smallSigmaBGroupoid.{r} Y.unop)
          ⟨F.midObj q, CategoryTheory.inv (F.bPart q)⟩)
  map_id X := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
    change Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a) = Finsupp.single s a
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    apply (@equivShrink _ (F.smallSigmaBGroupoid.{r} X.unop)).symm.injective
    rw [Equiv.symm_apply_apply]
    set p := (@equivShrink _ (F.smallSigmaBGroupoid.{r} X.unop)).symm s
    change (⟨F.midObj (𝟙 X.unop ≫ F.jLift (CategoryTheory.inv p.2)),
        CategoryTheory.inv (F.bPart (𝟙 X.unop ≫ F.jLift (CategoryTheory.inv p.2)))⟩ :
        Σ Z : C, F.toB Z ⟶ F.toB X.unop) = p
    rw [Category.id_comp]
    have hmid := F.midObj_jLift (CategoryTheory.inv p.2)
    refine Sigma.ext hmid ?_
    have hb := bPart_jLift F (CategoryTheory.inv p.2)
    have hb' := congrArg (· ≫ eqToHom (congrArg F.toB hmid).symm) hb
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hb'
    have hinv : CategoryTheory.inv (F.bPart (F.jLift (CategoryTheory.inv p.2))) =
        eqToHom (congrArg F.toB hmid) ≫ p.2 := by
      rw [hb', IsIso.inv_comp, inv_eqToHom, IsIso.inv_inv]
    exact heq_eqToHom_comp_eq F.toB hmid (congrArg F.toB hmid) hinv
  map_comp {X Y Z} f g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
    change Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a) =
      Finsupp.lmapDomain (Shrink.{r} k) k _
        (Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a))
    simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    apply (@equivShrink _ (F.smallSigmaBGroupoid.{r} Z.unop)).symm.injective
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    set p := (@equivShrink _ (F.smallSigmaBGroupoid.{r} X.unop)).symm s
    dsimp only; rw [IsIso.inv_inv]
    set q₁ := f.unop ≫ F.jLift (CategoryTheory.inv p.2)
    set q₂ := g.unop ≫ F.jLift (F.bPart q₁)
    have hσ := F.sigmaB_comp_eq (f := f.unop) (g := g.unop) (CategoryTheory.inv p.2)
    have hmid : F.midObj ((f ≫ g).unop ≫ F.jLift (CategoryTheory.inv p.2)) = F.midObj q₂ :=
      congrArg Sigma.fst hσ
    refine Sigma.ext hmid ?_
    have hb_raw : F.bPart ((f ≫ g).unop ≫ F.jLift (CategoryTheory.inv p.2)) ≫
        eqToHom (congrArg F.toB hmid) = F.bPart q₂ := by
      have h2 : F.bPart ((f ≫ g).unop ≫ F.jLift (CategoryTheory.inv p.2)) ≍ F.bPart q₂ :=
        (Sigma.ext_iff.mp hσ).2
      clear * - h2 hmid
      have heq_m : ∀ {Z₁ Z₂ : C} (hZ : Z₁ = Z₂)
          {b₁ : F.toB Z.unop ⟶ F.toB Z₁} {b₂ : F.toB Z.unop ⟶ F.toB Z₂},
          b₁ ≍ b₂ → b₁ ≫ eqToHom (congrArg F.toB hZ) = b₂ := by
        intro Z₁ Z₂ hZ b₁ b₂ hh; subst hZ; cases hh; simp
      exact heq_m hmid h2
    have hinv_eq : CategoryTheory.inv (F.bPart ((f ≫ g).unop ≫ F.jLift (CategoryTheory.inv p.2))) =
        eqToHom (congrArg F.toB hmid) ≫ CategoryTheory.inv (F.bPart q₂) := by
      have hb' := congrArg (· ≫ eqToHom (congrArg F.toB hmid).symm) hb_raw
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hb'
      rw [hb', IsIso.inv_comp, inv_eqToHom]
    exact heq_eqToHom_comp_eq F.toB hmid (congrArg F.toB hmid) hinv_eq

/-- Morphism action formula on basis elements for `groupoidRightModule`. -/
@[simp]
theorem groupoidRightModule_map_single {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (s : @Shrink.{r} (Σ Z : C, F.toB Z ⟶ F.toB X.unop) (F.smallSigmaBGroupoid.{r} X.unop))
    (a : Shrink.{r} k) :
    (F.groupoidRightModule.{r} k).map f (Finsupp.single s a) =
      Finsupp.single
        (@equivShrink _ (F.smallSigmaBGroupoid.{r} Y.unop)
          ⟨F.midObj (f.unop ≫ F.jLift (CategoryTheory.inv
            ((@equivShrink _ (F.smallSigmaBGroupoid.{r} X.unop)).symm s).2)),
           CategoryTheory.inv (F.bPart (f.unop ≫ F.jLift (CategoryTheory.inv
            ((@equivShrink _ (F.smallSigmaBGroupoid.{r} X.unop)).symm s).2)))⟩)
        a := by
  change Finsupp.lmapDomain (Shrink.{r} k) k _ (Finsupp.single s a) = _
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private noncomputable def invSigmaEquiv (X : C) :
    (Σ Z : C, F.toB X ⟶ F.toB Z) ≃ (Σ Z : C, F.toB Z ⟶ F.toB X) where
  toFun p := ⟨p.1, CategoryTheory.inv p.2⟩
  invFun p := ⟨p.1, CategoryTheory.inv p.2⟩
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

private noncomputable def rightToGroupoidEquiv (X : C) :
    @Shrink.{r} (Σ Z : C, F.toB X ⟶ F.toB Z) (F.smallSigmaB.{r} X) ≃
      @Shrink.{r} (Σ Z : C, F.toB Z ⟶ F.toB X) (F.smallSigmaBGroupoid.{r} X) :=
  ((@equivShrink _ (F.smallSigmaB.{r} X)).symm.trans (invSigmaEquiv F X)).trans
    (@equivShrink _ (F.smallSigmaBGroupoid.{r} X))

/-- Inversion in the groupoid `B` induces an isomorphism of right `C`-modules
`rightModule ≅ groupoidRightModule`. -/
noncomputable def rightModuleIsoGroupoid :
    F.rightModule.{r} k ≅ F.groupoidRightModule.{r} k :=
  NatIso.ofComponents
    (fun X => LinearEquiv.toModuleIso (Finsupp.domLCongr (rightToGroupoidEquiv.{r} F X.unop)))
    (fun {X Y} f => by
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
      change (Finsupp.domLCongr (R := k) (M := Shrink.{r} k) (rightToGroupoidEquiv.{r} F Y.unop))
          ((F.rightModule.{r} k).map f (Finsupp.single s a)) =
        (F.groupoidRightModule.{r} k).map f
          ((Finsupp.domLCongr (R := k) (M := Shrink.{r} k) (rightToGroupoidEquiv.{r} F X.unop))
            (Finsupp.single s a))
      rw [rightModule_map_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
        groupoidRightModule_map_single]
      dsimp only [rightToGroupoidEquiv, Equiv.trans_apply]
      set p := (@equivShrink _ (F.smallSigmaB.{r} X.unop)).symm s
      rw [Equiv.symm_apply_apply]
      dsimp only [invSigmaEquiv, Equiv.coe_fn_mk]
      have hStep (q : Σ Z : C, F.toB Z ⟶ F.toB X.unop) (hq : q = ⟨p.1, CategoryTheory.inv p.2⟩) :
          @equivShrink _ (F.smallSigmaBGroupoid.{r} Y.unop)
              ⟨F.midObj (f.unop ≫ F.jLift p.2),
               CategoryTheory.inv (F.bPart (f.unop ≫ F.jLift p.2))⟩ =
            @equivShrink _ (F.smallSigmaBGroupoid.{r} Y.unop)
              ⟨F.midObj (f.unop ≫ F.jLift (CategoryTheory.inv q.2)),
               CategoryTheory.inv (F.bPart (f.unop ≫ F.jLift (CategoryTheory.inv q.2)))⟩ := by
        subst hq; rw [IsIso.inv_inv]
      exact congrArg (Finsupp.single · a)
        (hStep _ (Equiv.symm_apply_apply (@equivShrink _ (F.smallSigmaBGroupoid.{r} X.unop))
          ⟨p.1, CategoryTheory.inv p.2⟩)))

/-- Groupoid form of the Słomińska--Zimmermann base-change theorem:
`Tor_n^C(B_B, M) ≅ Tor_n^A(k*_A, M ∘ i)`. -/
noncomputable def torGroupoidIso [Small.{r} A] [∀ a₁ a₂ : A, Small.{r} (a₁ ⟶ a₂)]
    (n : ℕ) (M : CMod.{r} C k) :
    (functorTor.{r} C k n (F.groupoidRightModule.{r} k)).obj M ≅
      (functorTor.{r} A k n (constFunctor.{r} A k)).obj ((restrictLeft.{r} k i).obj M) :=
  (natIsoFunctorTor.{r} C k n (F.rightModuleIsoGroupoid.{r} k).symm).app M ≪≫ F.torIso.{r} k n M

omit [Small.{r} C] [∀ X Y : C, Small.{r} (X ⟶ Y)] in
private noncomputable def subfactorizationSigmaEquiv
    {A' : Type uA'} [Category.{vA'} A'] {C' : Type uC'} [Category.{vC'} C']
    {i' : A' ⥤ C'} {j' : B ⥤ C'} (F' : CategoryFactorization i' j')
    (κ : C' ⥤ C) (hobj : ∀ X : C', F.toB (κ.obj X) = F'.toB X) (X : C') :
    (Σ Z : C, F.toB Z ⟶ F.toB (κ.obj X)) ≃ (Σ Z' : C', F'.toB Z' ⟶ F'.toB X) where
  toFun p := ⟨(F'.toB).symm (F.toB p.1),
    eqToHom ((F'.toB).apply_symm_apply (F.toB p.1)) ≫ p.2 ≫ eqToHom (hobj X)⟩
  invFun q := ⟨κ.obj q.1, eqToHom (hobj q.1) ≫ q.2 ≫ eqToHom (hobj X).symm⟩
  left_inv p := by
    cases p with | mk Z h =>
    have hZ : κ.obj ((F'.toB).symm (F.toB Z)) = Z := by
      apply F.toB.injective; rw [hobj, (F'.toB).apply_symm_apply]
    refine Sigma.ext hZ (heq_eqToHom_comp_eq F.toB hZ (congrArg F.toB hZ) ?_)
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    simp only [← Category.assoc, eqToHom_trans]
  right_inv q := by
    cases q with | mk Z' h =>
    have hZ' : (F'.toB).symm (F.toB (κ.obj Z')) = Z' := by
      rw [hobj]; exact (F'.toB).symm_apply_apply Z'
    refine Sigma.ext hZ' (heq_eqToHom_comp_eq F'.toB hZ' (congrArg F'.toB hZ') ?_)
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    simp only [← Category.assoc, eqToHom_trans]

private noncomputable def subfactorizationRightEquiv
    {A' : Type uA'} [Category.{vA'} A'] {C' : Type uC'} [Category.{vC'} C']
    {i' : A' ⥤ C'} {j' : B ⥤ C'} (F' : CategoryFactorization i' j')
    [Small.{r} C'] [∀ X Y : C', Small.{r} (X ⟶ Y)]
    (κ : C' ⥤ C) (hobj : ∀ X : C', F.toB (κ.obj X) = F'.toB X) (X : C') :
    @Shrink.{r} (Σ Z : C, F.toB Z ⟶ F.toB (κ.obj X)) (F.smallSigmaBGroupoid.{r} (κ.obj X)) ≃
      @Shrink.{r} (Σ Z' : C', F'.toB Z' ⟶ F'.toB X) (F'.smallSigmaBGroupoid.{r} X) :=
  ((@equivShrink _ (F.smallSigmaBGroupoid.{r} (κ.obj X))).symm.trans
    (subfactorizationSigmaEquiv F F' κ hobj X)).trans
    (@equivShrink _ (F'.smallSigmaBGroupoid.{r} X))

/-- When a subcategory `κ : C' ⥤ C` carries a subfactorization `F' : C' = A' ∘ B` with the same
groupoid component `B`, restricting `B_B` along `κ` yields `B'_B`. -/
noncomputable def subfactorizationRightModuleIso
    {A' : Type uA'} [Category.{vA'} A'] {C' : Type uC'} [Category.{vC'} C']
    {i' : A' ⥤ C'} {j' : B ⥤ C'} (F' : CategoryFactorization i' j')
    [Small.{r} C'] [∀ X Y : C', Small.{r} (X ⟶ Y)] (κ : C' ⥤ C)
    (hobj : ∀ X : C', F.toB (κ.obj X) = F'.toB X)
    (hj : ∀ {X Y : C'} (b : F'.toB X ⟶ F'.toB Y),
      κ.map (F'.jLift b) = F.jLift (eqToHom (hobj X) ≫ b ≫ eqToHom (hobj Y).symm))
    (hmid : ∀ {X Y : C'} (f' : X ⟶ Y), F.midObj (κ.map f') = κ.obj (F'.midObj f'))
    (hb : ∀ {X Y : C'} (f' : X ⟶ Y),
      F.bPart (κ.map f') ≫ eqToHom (by rw [hmid f', hobj]) = eqToHom (hobj X) ≫ F'.bPart f') :
    κ.op ⋙ F.groupoidRightModule.{r} k ≅ F'.groupoidRightModule.{r} k :=
  NatIso.ofComponents
    (fun X => LinearEquiv.toModuleIso
      (Finsupp.domLCongr (subfactorizationRightEquiv.{r} F F' κ hobj X.unop)))
    (fun {X Y} f' => by
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun s => LinearMap.ext fun a => ?_
      change (Finsupp.domLCongr (R := k) (M := Shrink.{r} k)
            (subfactorizationRightEquiv.{r} F F' κ hobj Y.unop))
          ((F.groupoidRightModule.{r} k).map (κ.map f'.unop).op (Finsupp.single s a)) =
        (F'.groupoidRightModule.{r} k).map f'
          ((Finsupp.domLCongr (R := k) (M := Shrink.{r} k)
              (subfactorizationRightEquiv.{r} F F' κ hobj X.unop))
            (Finsupp.single s a))
      rw [groupoidRightModule_map_single, Finsupp.domLCongr_single, Finsupp.domLCongr_single,
        groupoidRightModule_map_single]
      dsimp only [subfactorizationRightEquiv, Equiv.trans_apply, Quiver.Hom.unop_op]
      rw [Equiv.symm_apply_apply]
      set p := (@equivShrink _ (F.smallSigmaBGroupoid.{r} (κ.obj X.unop))).symm s
      set p' := (subfactorizationSigmaEquiv F F' κ hobj X.unop) p
      have hStep (q' : Σ Z' : C', F'.toB Z' ⟶ F'.toB X.unop) (hq' : q' = p') :
          (@equivShrink _ (F'.smallSigmaBGroupoid.{r} Y.unop))
              ((subfactorizationSigmaEquiv F F' κ hobj Y.unop)
                ⟨F.midObj (κ.map f'.unop ≫ F.jLift (CategoryTheory.inv p.2)),
                 CategoryTheory.inv
                   (F.bPart (κ.map f'.unop ≫ F.jLift (CategoryTheory.inv p.2)))⟩) =
            (@equivShrink _ (F'.smallSigmaBGroupoid.{r} Y.unop))
              ⟨F'.midObj (f'.unop ≫ F'.jLift (CategoryTheory.inv q'.2)),
               CategoryTheory.inv (F'.bPart (f'.unop ≫ F'.jLift (CategoryTheory.inv q'.2)))⟩ := by
        subst hq'
        refine congrArg (@equivShrink _ (F'.smallSigmaBGroupoid.{r} Y.unop)) ?_
        dsimp only [subfactorizationSigmaEquiv, Equiv.coe_fn_mk]
        let invH : F'.toB X.unop ⟶ F'.toB p'.1 := CategoryTheory.inv p'.2
        let invH' : F'.toB X.unop ⟶ F'.toB p'.1 :=
          eqToHom (hobj X.unop).symm ≫ CategoryTheory.inv p.2 ≫
            eqToHom ((F'.toB).apply_symm_apply (F.toB p.1)).symm
        have hinvEq : invH = invH' := by
          apply IsIso.inv_eq_of_hom_inv_id
          dsimp only [invH', p', subfactorizationSigmaEquiv, Equiv.coe_fn_mk]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            IsIso.hom_inv_id_assoc, eqToHom_trans]
        have hk : κ.obj p'.1 = p.1 := by
          apply F.toB.injective; dsimp only [p', subfactorizationSigmaEquiv, Equiv.coe_fn_mk]
          rw [hobj, (F'.toB).apply_symm_apply]
        have hj' : κ.map (F'.jLift invH) = F.jLift (CategoryTheory.inv p.2) ≫ eqToHom hk.symm := by
          rw [hinvEq, hj]
          have hlift : ∀ {Z₁ : C} (hZ : Z₁ = p.1) {b₂ : F.toB (κ.obj X.unop) ⟶ F.toB Z₁}
              (_hb₂ : b₂ = CategoryTheory.inv p.2 ≫ eqToHom (congrArg F.toB hZ.symm)),
              F.jLift b₂ = F.jLift (CategoryTheory.inv p.2) ≫ eqToHom hZ.symm := by
            intro Z₁ hZ b₂ hb₂; subst hZ; simp [hb₂]
          exact hlift hk (by
            dsimp only [invH']
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            congr 1; exact eqToHom_trans _ _)
        let gC := κ.map f'.unop ≫ F.jLift (CategoryTheory.inv p.2)
        let f₁ := κ.map (f'.unop ≫ F'.jLift invH)
        have hq : f₁ ≫ eqToHom hk = gC := by
          simp only [f₁, gC, Functor.map_comp, hj', Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.comp_id]
        have heqLift : eqToHom hk = F.iLift (eqToHom (congrArg F.toA hk)) := by
          rw [CategoryFactorization.iLift_def, eqToHom_map, eqToHom_trans, eqToHom_trans]
        have hhe : F.homEquiv (κ.obj Y.unop) p.1 gC =
            ⟨F.midObj f₁, (F.bPart f₁, F.aPart f₁ ≫ eqToHom (congrArg F.toA hk))⟩ := by
          rw [← hq, heqLift, F.factor_comp_iLift]
        have hmid₁ : F.midObj gC = F.midObj f₁ := congrArg Sigma.fst hhe
        have hmidC : F.midObj gC = κ.obj (F'.midObj (f'.unop ≫ F'.jLift invH)) :=
          hmid₁.trans (hmid (f'.unop ≫ F'.jLift invH))
        have hb₁ : F.bPart gC ≫ eqToHom (congrArg F.toB hmid₁) = F.bPart f₁ :=
          bPart_aux _ hhe hmid₁
        have hbC : F.bPart gC ≫ eqToHom ((congrArg F.toB hmidC).trans (hobj _)) =
            eqToHom (hobj Y.unop) ≫ F'.bPart (f'.unop ≫ F'.jLift invH) := by
          rw [← hb (f'.unop ≫ F'.jLift invH), ← hb₁, Category.assoc, eqToHom_trans]
        have hZ_eq : (F'.toB).symm (F.toB (F.midObj gC)) =
            F'.midObj (f'.unop ≫ F'.jLift invH) := by
          rw [hmidC, hobj, (F'.toB).symm_apply_apply]
        refine Sigma.ext hZ_eq (heq_eqToHom_comp_eq F'.toB hZ_eq (congrArg F'.toB hZ_eq) ?_)
        have hb_inv : F.bPart gC = eqToHom (hobj Y.unop) ≫
            F'.bPart (f'.unop ≫ F'.jLift invH) ≫
              eqToHom ((hobj _).symm.trans (congrArg F.toB hmidC.symm)) := by
          have h := congrArg (· ≫ eqToHom ((hobj _).symm.trans (congrArg F.toB hmidC.symm))) hbC
          simpa [Category.assoc] using h
        dsimp only
        change eqToHom _ ≫ CategoryTheory.inv (F.bPart gC) ≫ eqToHom _ =
          eqToHom _ ≫ CategoryTheory.inv (F'.bPart (f'.unop ≫ F'.jLift invH))
        rw [hb_inv]
        simp only [IsIso.inv_comp, inv_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
        simp only [← Category.assoc, eqToHom_trans]
      exact congrArg (Finsupp.single · a)
        (hStep _ (Equiv.symm_apply_apply (@equivShrink _ (F'.smallSigmaBGroupoid.{r} X.unop)) p')))
end GroupoidForm
end CategoryFactorization
end CategoryTheory.FunctorHomology
