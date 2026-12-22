module

public import TauCeti.CategoryTheory.FiberedCategory.HomLift

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Covariant Discrete Opfibrations, Internal Categories, and Internal Discrete Opfibrations

This module develops covariant discrete opfibrations of functors and their characterization via
cocartesian lifts and discrete fibers, internal categories and internal functors in an arbitrary
ambient category, internal discrete opfibrations via source-pullback squares, the exact bridge
between small-category functors and internal functors in `Type u`, and concrete non-tautology
witnesses.

## Main declarations

- `CategoryTheory.Functor.IsDiscreteOpfibration`,
  `CategoryTheory.Functor.isDiscreteOpfibration_iff`,
  `CategoryTheory.Functor.IsDiscreteOpfibration.liftObj`,
  `CategoryTheory.Functor.IsDiscreteOpfibration.liftHom`: covariant discrete opfibrations on
  functors and their canonical chosen lifting operations.
- `CategoryTheory.Functor.IsDiscreteOpfibration.faithful`,
  `CategoryTheory.Functor.IsDiscreteOpfibration.vertical_eq_eqToHom`,
  `CategoryTheory.Functor.IsDiscreteOpfibration.isStronglyCocartesian`,
  `CategoryTheory.Functor.isDiscreteOpfibration_iff_cocartesian_and_vertical_eq`: faithfulness,
  discrete vertical fibers, strong cocartesianness of lifts, and cocartesian characterization.
- `CategoryTheory.InternalCategory`, `CategoryTheory.InternalCategory.compGeneralized`,
  `CategoryTheory.InternalCategory.discrete`, `CategoryTheory.InternalFunctor`,
  `CategoryTheory.InternalFunctor.IsDiscreteOpfibration`: internal categories, internal functors,
  and pullback-defined internal discrete opfibrations in an arbitrary category.
- `CategoryTheory.InternalCategory.ofSmallCategory`, `CategoryTheory.InternalFunctor.ofFunctor`,
  `CategoryTheory.InternalFunctor.isDiscreteOpfibration_ofFunctor_iff`: small-category realization
  in `Type u` and exact equivalence between internal and functorial discrete opfibrations.
-/

@[expose] public section

namespace CategoryTheory

open Category ConcreteCategory Limits
open scoped CategoryTheory.Prod

section FunctorDiscreteOpfibration

namespace Functor

variable {𝒳 𝒮 𝒴 : Type*} [Category* 𝒳] [Category* 𝒮] [Category* 𝒴]

/-- A functor `p : 𝒳 ⥤ 𝒮` between categories is a *discrete opfibration* if for every object
`x : 𝒳` and every morphism `u : p.obj x ⟶ S` in `𝒮`, there exists a unique pair `(y, φ)` of an
object `y : 𝒳` and a morphism `φ : x ⟶ y` in `𝒳` lifting `u` along `p`. -/
class IsDiscreteOpfibration (p : 𝒳 ⥤ 𝒮) : Prop where
  /-- Unique existence of a lifted target and morphism over each base arrow from `p.obj x`. -/
  existsUnique_lift : ∀ ⦃x : 𝒳⦄ ⦃S : 𝒮⦄ (u : p.obj x ⟶ S),
    ∃! l : Σ y : 𝒳, (x ⟶ y), p.IsHomLift u l.2

/-- Explicit characterization of `Functor.IsDiscreteOpfibration`. -/
@[grind =]
lemma isDiscreteOpfibration_iff (p : 𝒳 ⥤ 𝒮) :
    p.IsDiscreteOpfibration ↔
      ∀ ⦃x : 𝒳⦄ ⦃S : 𝒮⦄ (u : p.obj x ⟶ S), ∃! l : Σ y : 𝒳, (x ⟶ y), p.IsHomLift u l.2 :=
  ⟨fun h ↦ h.existsUnique_lift, fun h ↦ ⟨h⟩⟩

private lemma sigma_codomain_eq_iff {x y₁ y₂ : 𝒳} {φ₁ : x ⟶ y₁} {φ₂ : x ⟶ y₂} :
    (⟨y₁, φ₁⟩ : Σ z : 𝒳, (x ⟶ z)) = ⟨y₂, φ₂⟩ ↔
      ∃ hy : y₁ = y₂, φ₁ ≫ eqToHom hy = φ₂ where
  mp := by rintro ⟨⟩; exact ⟨rfl, Category.comp_id _⟩
  mpr := by rintro ⟨rfl, hφ⟩; rw [eqToHom_refl, Category.comp_id] at hφ; subst hφ; rfl

private lemma isHomLift_comp_of_codomain_eq (p : 𝒳 ⥤ 𝒮) {x y z : 𝒳} {R S T : 𝒮}
    (u : R ⟶ S) (v : S ⟶ T) (hy : p.obj y = S) (φ : x ⟶ y) (ψ : y ⟶ z)
    [p.IsHomLift u φ] [p.IsHomLift (eqToHom hy ≫ v) ψ] :
    p.IsHomLift (u ≫ v) (φ ≫ ψ) := by
  subst hy; rw [eqToHom_refl, Category.id_comp] at *; exact IsHomLift.comp p u v φ ψ

private lemma isHomLift_of_comp_eqToHom (p : 𝒳 ⥤ 𝒮) {x y : 𝒳} {S₁ S₂ : 𝒮}
    (u₁ : p.obj x ⟶ S₁) (u₂ : p.obj x ⟶ S₂) (hS : S₁ = S₂)
    (hu : u₁ ≫ eqToHom hS = u₂) (φ : x ⟶ y) [p.IsHomLift u₁ φ] :
    p.IsHomLift u₂ φ := by
  subst hS; rw [eqToHom_refl, Category.comp_id] at hu; subst hu; infer_instance

private lemma isHomLift_comp_eqToHom (q : 𝒮 ⥤ 𝒴) {a b₁ b₂ : 𝒮} {R T : 𝒴}
    (w : R ⟶ T) (u : a ⟶ b₁) (hb : b₁ = b₂) [q.IsHomLift w u] :
    q.IsHomLift w (u ≫ eqToHom hb) := by
  subst hb; rw [eqToHom_refl, Category.comp_id]; infer_instance

namespace IsDiscreteOpfibration

/-- Construct `p.IsDiscreteOpfibration` from existence of hom-lifts and uniqueness up to
`eqToHom` on targets. -/
theorem of_exists_unique {p : 𝒳 ⥤ 𝒮}
    (h_ex : ∀ ⦃x : 𝒳⦄ ⦃S : 𝒮⦄ (u : p.obj x ⟶ S), ∃ (y : 𝒳) (φ : x ⟶ y), p.IsHomLift u φ)
    (h_uniq : ∀ ⦃x y₁ y₂ : 𝒳⦄ ⦃S : 𝒮⦄ (u : p.obj x ⟶ S) (φ₁ : x ⟶ y₁) (φ₂ : x ⟶ y₂),
      p.IsHomLift u φ₁ → p.IsHomLift u φ₂ → ∃ hy : y₁ = y₂, φ₁ ≫ eqToHom hy = φ₂) :
    p.IsDiscreteOpfibration where
  existsUnique_lift x S u := by
    obtain ⟨y, φ, hφ⟩ := h_ex u
    exact ⟨⟨y, φ⟩, hφ, fun ⟨y', φ'⟩ hφ' ↦ sigma_codomain_eq_iff.mpr (h_uniq u φ' φ hφ' hφ)⟩

/-- Canonical chosen lifted target object over `S` along `u : p.obj x ⟶ S` for a discrete
opfibration `p`. -/
noncomputable def liftObj (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {S : 𝒮}
    (x : 𝒳) (u : p.obj x ⟶ S) : 𝒳 :=
  (Classical.choose (existsUnique_lift (p := p) u)).1

/-- Explicit unfolding of `liftObj`. -/
lemma liftObj_def (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {S : 𝒮} (x : 𝒳) (u : p.obj x ⟶ S) :
    liftObj p x u = (Classical.choose (existsUnique_lift (p := p) u)).1 := rfl

/-- Canonical chosen lifted morphism `x ⟶ liftObj p x u` lying over `u : p.obj x ⟶ S`. -/
noncomputable def liftHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {S : 𝒮}
    (x : 𝒳) (u : p.obj x ⟶ S) : x ⟶ liftObj p x u :=
  (Classical.choose (existsUnique_lift (p := p) u)).2

/-- Explicit unfolding of `liftHom`. -/
lemma liftHom_def (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {S : 𝒮} (x : 𝒳) (u : p.obj x ⟶ S) :
    liftHom p x u = (Classical.choose (existsUnique_lift (p := p) u)).2 := rfl

/-- The chosen lifted arrow `liftHom p x u` is a functorial hom-lift of `u`. -/
instance instIsHomLiftLiftHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {S : 𝒮}
    (x : 𝒳) (u : p.obj x ⟶ S) : p.IsHomLift u (liftHom p x u) :=
  (Classical.choose_spec (existsUnique_lift (p := p) u)).1

/-- The chosen lifted target `liftObj p x u` lies strictly over `S`. -/
@[simp, grind =]
lemma liftObj_proj (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {S : 𝒮} (x : 𝒳) (u : p.obj x ⟶ S) :
    p.obj (liftObj p x u) = S :=
  IsHomLift.codomain_eq p u (liftHom p x u)

/-- Any hom-lift `(y, φ)` of `u : p.obj x ⟶ S` coincides in `Σ z : 𝒳, (x ⟶ z)` with
`(liftObj p x u, liftHom p x u)`. -/
lemma sigma_eq_lift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {x y : 𝒳} {S : 𝒮}
    (u : p.obj x ⟶ S) (φ : x ⟶ y) [p.IsHomLift u φ] :
    (⟨y, φ⟩ : Σ z : 𝒳, (x ⟶ z)) = ⟨liftObj p x u, liftHom p x u⟩ :=
  (Classical.choose_spec (existsUnique_lift (p := p) u)).2 ⟨y, φ⟩ inferInstance

/-- Uniqueness of the lifted target object for any hom-lift of `u : p.obj x ⟶ S`. -/
lemma eq_liftObj_of_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {x y : 𝒳} {S : 𝒮}
    (u : p.obj x ⟶ S) (φ : x ⟶ y) [p.IsHomLift u φ] : y = liftObj p x u :=
  congrArg Sigma.fst (sigma_eq_lift p u φ)

/-- Any two hom-lifts `φ₁ : x ⟶ y₁` and `φ₂ : x ⟶ y₂` of the same base arrow `u : p.obj x ⟶ S`
have equal targets and agree via `eqToHom`. -/
lemma eq_of_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {x y₁ y₂ : 𝒳} {S : 𝒮}
    (u : p.obj x ⟶ S) (φ₁ : x ⟶ y₁) (φ₂ : x ⟶ y₂) [p.IsHomLift u φ₁] [p.IsHomLift u φ₂] :
    ∃ hy : y₁ = y₂, φ₁ ≫ eqToHom hy = φ₂ :=
  sigma_codomain_eq_iff.mp ((sigma_eq_lift p u φ₁).trans (sigma_eq_lift p u φ₂).symm)

/-- Lifting the identity arrow `𝟙 (p.obj x)` at `x` recovers `x`. -/
@[simp, grind =]
lemma liftObj_id (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] (x : 𝒳) :
    liftObj p x (𝟙 (p.obj x)) = x :=
  (eq_liftObj_of_isHomLift p (𝟙 (p.obj x)) (𝟙 x)).symm

/-- Lifting `𝟙 (p.obj x)` at `x` yields `eqToHom (liftObj_id p x).symm`. -/
lemma liftHom_id (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] (x : 𝒳) :
    liftHom p x (𝟙 (p.obj x)) = eqToHom (liftObj_id p x).symm := by
  obtain ⟨hy, hφ⟩ := eq_of_isHomLift p (𝟙 (p.obj x)) (liftHom p x (𝟙 (p.obj x))) (𝟙 x)
  cases Subsingleton.elim hy (liftObj_id p x)
  simpa [Iso.comp_inv_eq] using congrArg (· ≫ eqToHom (liftObj_id p x).symm) hφ

/-- Functoriality of `liftObj` on composite base morphisms `u ≫ v`. -/
lemma liftObj_comp (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {S T : 𝒮}
    (x : 𝒳) (u : p.obj x ⟶ S) (v : S ⟶ T) :
    liftObj p x (u ≫ v) =
      liftObj p (liftObj p x u) (eqToHom (liftObj_proj p x u) ≫ v) := by
  have : p.IsHomLift (u ≫ v)
      (liftHom p x u ≫ liftHom p (liftObj p x u) (eqToHom (liftObj_proj p x u) ≫ v)) :=
    isHomLift_comp_of_codomain_eq p u v (liftObj_proj p x u)
      (liftHom p x u) (liftHom p (liftObj p x u) (eqToHom (liftObj_proj p x u) ≫ v))
  exact (eq_liftObj_of_isHomLift p (u ≫ v)
    (liftHom p x u ≫ liftHom p (liftObj p x u) (eqToHom (liftObj_proj p x u) ≫ v))).symm

/-- Every discrete opfibration is a faithful functor. -/
theorem faithful (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] : p.Faithful where
  map_injective {x y} φ₁ φ₂ h := by
    have : p.IsHomLift (p.map φ₁) φ₂ := by rw [h]; infer_instance
    obtain ⟨hy, hφ⟩ := eq_of_isHomLift p (p.map φ₁) φ₁ φ₂
    cases Subsingleton.elim hy rfl
    simpa using hφ

/-- Every vertical morphism over `𝟙 (p.obj x)` in a discrete opfibration is an `eqToHom`. -/
theorem vertical_eq_eqToHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {x y : 𝒳}
    (φ : x ⟶ y) [p.IsHomLift (𝟙 (p.obj x)) φ] : ∃ h : x = y, φ = eqToHom h := by
  obtain ⟨h, hφ⟩ := eq_of_isHomLift p (𝟙 (p.obj x)) (𝟙 x) φ
  exact ⟨h, by simpa using hφ.symm⟩

/-- Every hom-lift in a discrete opfibration is strongly cocartesian. -/
instance isStronglyCocartesian (p : 𝒳 ⥤ 𝒮) [hp : p.IsDiscreteOpfibration] {R S : 𝒮} {a b : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] : p.IsStronglyCocartesian f φ where
  universal_property' {b'} g φ' hφ' := by
    rcases (inferInstance : p.IsHomLift f φ) with ⟨φ⟩
    obtain ⟨⟨y, ψ⟩, hψ, huniq⟩ := hp.existsUnique_lift g
    have : p.IsHomLift (p.map φ ≫ g) (φ ≫ ψ) := @IsHomLift.comp _ _ _ _ p _ _ _ _ _ _ _ _ φ ψ
      (IsHomLift.map (p := p) φ) hψ
    obtain ⟨hy, hcomp⟩ :=
      @eq_of_isHomLift _ _ _ _ p hp _ _ _ _ (p.map φ ≫ g) (φ ≫ ψ) φ' inferInstance hφ'
    subst hy; rw [eqToHom_refl, Category.comp_id] at hcomp
    refine ⟨ψ, ⟨hψ, hcomp⟩, fun χ ⟨hχ, _⟩ ↦ ?_⟩
    obtain ⟨hrfl, hχψ⟩ := sigma_codomain_eq_iff.mp (huniq ⟨y, χ⟩ hχ)
    cases Subsingleton.elim hrfl rfl
    simpa using hχψ

/-- Every hom-lift in a discrete opfibration is cocartesian. -/
theorem isCocartesian (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteOpfibration] {R S : 𝒮} {a b : 𝒳}
    (f : R ⟶ S) (φ : a ⟶ b) [p.IsHomLift f φ] : p.IsCocartesian f φ :=
  inferInstance

end IsDiscreteOpfibration

/-- A functor `p : 𝒳 ⥤ 𝒮` is a discrete opfibration if and only if every base arrow from `p.obj x`
admits a cocartesian lift and every vertical arrow over `𝟙 (p.obj x)` is an `eqToHom`. -/
theorem isDiscreteOpfibration_iff_cocartesian_and_vertical_eq (p : 𝒳 ⥤ 𝒮) :
    p.IsDiscreteOpfibration ↔
      (∀ ⦃x : 𝒳⦄ ⦃S : 𝒮⦄ (u : p.obj x ⟶ S), ∃ (y : 𝒳) (φ : x ⟶ y), p.IsCocartesian u φ) ∧
        (∀ ⦃x y : 𝒳⦄ (φ : x ⟶ y), p.IsHomLift (𝟙 (p.obj x)) φ → ∃ h : x = y, φ = eqToHom h) where
  mp hp :=
    ⟨fun x S u ↦ ⟨IsDiscreteOpfibration.liftObj p x u,
      IsDiscreteOpfibration.liftHom p x u, inferInstance⟩,
     fun _ _ φ hφ ↦ @IsDiscreteOpfibration.vertical_eq_eqToHom _ _ _ _ p hp _ _ φ hφ⟩
  mpr := by
    rintro ⟨h_cocart, h_vert⟩
    refine IsDiscreteOpfibration.of_exists_unique
      (fun x S u ↦ let ⟨y, φ, hφ⟩ := h_cocart u; ⟨y, φ, hφ.toIsHomLift⟩)
      (fun x y₁ y₂ S u φ₁ φ₂ h₁ h₂ ↦ ?_)
    obtain ⟨y, φ, hφ⟩ := h_cocart u
    have hy : p.obj y = S := @IsHomLift.codomain_eq _ _ _ _ p _ _ _ _ u φ hφ.toIsHomLift
    let χ₁ : y ⟶ y₁ := @IsCocartesian.map _ _ _ _ p _ _ _ _ u φ hφ _ φ₁ h₁
    have hχ₁ : p.IsHomLift (𝟙 (p.obj y)) χ₁ := by
      rw [hy]; exact @IsCocartesian.map_isHomLift _ _ _ _ p _ _ _ _ u φ hφ _ φ₁ h₁
    obtain ⟨hy₁, hχ₁_eq⟩ := h_vert χ₁ hχ₁
    have hfac₁ : φ ≫ eqToHom hy₁ = φ₁ :=
      hχ₁_eq ▸ @IsCocartesian.fac _ _ _ _ p _ _ _ _ u φ hφ _ φ₁ h₁
    let χ₂ : y ⟶ y₂ := @IsCocartesian.map _ _ _ _ p _ _ _ _ u φ hφ _ φ₂ h₂
    have hχ₂ : p.IsHomLift (𝟙 (p.obj y)) χ₂ := by
      rw [hy]; exact @IsCocartesian.map_isHomLift _ _ _ _ p _ _ _ _ u φ hφ _ φ₂ h₂
    obtain ⟨hy₂, hχ₂_eq⟩ := h_vert χ₂ hχ₂
    have hfac₂ : φ ≫ eqToHom hy₂ = φ₂ :=
      hχ₂_eq ▸ @IsCocartesian.fac _ _ _ _ p _ _ _ _ u φ hφ _ φ₂ h₂
    exact ⟨hy₁.symm.trans hy₂, by rw [← hfac₁, Category.assoc, eqToHom_trans, hfac₂]⟩

variable (𝒮) in
/-- The identity functor `𝟭 𝒮` is a discrete opfibration. -/
instance instIsDiscreteOpfibrationId : (𝟭 𝒮).IsDiscreteOpfibration where
  existsUnique_lift x S u := by
    refine ⟨⟨S, u⟩, IsHomLift.map (p := 𝟭 𝒮) u, fun ⟨y, φ⟩ hφ ↦ ?_⟩
    subst_hom_lift (𝟭 𝒮) u φ; rfl

/-- Discrete opfibrations are closed under composition of functors. -/
instance instIsDiscreteOpfibrationComp (p : 𝒳 ⥤ 𝒮) (q : 𝒮 ⥤ 𝒴)
    [hp : p.IsDiscreteOpfibration] [hq : q.IsDiscreteOpfibration] :
    (p ⋙ q).IsDiscreteOpfibration := by
  refine IsDiscreteOpfibration.of_exists_unique ?_ ?_
  · intro x T w
    obtain ⟨⟨S, u⟩, hu, _⟩ := hq.existsUnique_lift w
    obtain ⟨⟨y, φ⟩, hφ, _⟩ := hp.existsUnique_lift u
    refine ⟨y, φ, (isHomLift_precomp_iff q p w φ).mpr ?_⟩
    have : q.IsHomLift w u := hu
    have : p.IsHomLift u φ := hφ
    have hcod : p.obj y = S := IsHomLift.codomain_eq p u φ
    have hmap : p.map φ = u ≫ eqToHom hcod.symm := by simpa using IsHomLift.fac' p u φ
    rw [hmap]
    exact isHomLift_comp_eqToHom q w u hcod.symm
  · intro x y₁ y₂ T w φ₁ φ₂ h₁ h₂
    have hq₁ : q.IsHomLift w (p.map φ₁) := (isHomLift_precomp_iff q p w φ₁).mp h₁
    have hq₂ : q.IsHomLift w (p.map φ₂) := (isHomLift_precomp_iff q p w φ₂).mp h₂
    obtain ⟨hS, hmap⟩ :=
      @IsDiscreteOpfibration.eq_of_isHomLift _ _ _ _ q hq _ _ _ _ w (p.map φ₁) (p.map φ₂) hq₁ hq₂
    have hp₁ : p.IsHomLift (p.map φ₂) φ₁ :=
      isHomLift_of_comp_eqToHom p (p.map φ₁) (p.map φ₂) hS hmap φ₁
    exact @IsDiscreteOpfibration.eq_of_isHomLift _ _ _ _ p hp _ _ _ _ (p.map φ₂) φ₁ φ₂
      hp₁ (IsHomLift.map (p := p) φ₂)

variable (𝒮) in
/-- First projection `Prod.fst 𝒮 (Discrete X) : 𝒮 × Discrete X ⥤ 𝒮` from the product with a
discrete category is a discrete opfibration. -/
instance instIsDiscreteOpfibrationProdFstDiscrete (X : Type*) :
    (CategoryTheory.Prod.fst 𝒮 (Discrete X)).IsDiscreteOpfibration where
  existsUnique_lift bx S u := by
    rcases bx with ⟨b, ⟨x⟩⟩
    let φ₀ : (b, Discrete.mk x) ⟶ (S, Discrete.mk x) := u ×ₘ 𝟙 (Discrete.mk x)
    refine ⟨⟨(S, Discrete.mk x), φ₀⟩,
      IsHomLift.map (p := CategoryTheory.Prod.fst 𝒮 (Discrete X)) φ₀, ?_⟩
    rintro ⟨⟨S', ⟨x'⟩⟩, ⟨v, ψ⟩⟩ hv
    cases Discrete.eq_of_hom ψ
    cases Subsingleton.elim ψ (𝟙 (Discrete.mk x))
    have : (CategoryTheory.Prod.fst 𝒮 (Discrete X)).IsHomLift u (v ×ₘ 𝟙 (Discrete.mk x)) := hv
    cases IsHomLift.codomain_eq (CategoryTheory.Prod.fst 𝒮 (Discrete X)) u (v ×ₘ 𝟙 (Discrete.mk x))
    have hv_eq : v = u := by
      simpa using
        IsHomLift.fac' (CategoryTheory.Prod.fst 𝒮 (Discrete X)) u (v ×ₘ 𝟙 (Discrete.mk x))
    subst hv_eq; rfl

end Functor

end FunctorDiscreteOpfibration

section InternalObjects

universe v u

/-- An *internal category* in an ambient category `C` consists of an object of objects `obj`, an
object of morphisms `mor`, source, target, and identity morphisms, a chosen pullback object
`compDom` of composable pairs (`fst ≫ tgt = snd ≫ src`), and an internal composition morphism
`compMor : compDom ⟶ mor` satisfying source, target, left/right unit, and generalized
associativity laws. -/
structure InternalCategory (C : Type u) [Category.{v} C] where
  /-- Object of objects $C_0$. -/
  obj : C
  /-- Object of morphisms $C_1$. -/
  mor : C
  /-- Object of composable morphism pairs $C_1 \times_{t, C_0, s} C_1$. -/
  compDom : C
  /-- Source morphism $s : C_1 \to C_0$. -/
  src : mor ⟶ obj
  /-- Target morphism $t : C_1 \to C_0$. -/
  tgt : mor ⟶ obj
  /-- Identity-assigning morphism $e : C_0 \to C_1$. -/
  idMor : obj ⟶ mor
  /-- First (left/source-side) morphism projection $\pi_1 : C_2 \to C_1$. -/
  fst : compDom ⟶ mor
  /-- Second (right/target-side) morphism projection $\pi_2 : C_2 \to C_1$. -/
  snd : compDom ⟶ mor
  /-- Pullback witness exhibiting `compDom` as $C_1 \times_{t, C_0, s} C_1$. -/
  isPullback : IsPullback fst snd tgt src
  /-- Internal composition morphism $m : C_2 \to C_1$. -/
  compMor : compDom ⟶ mor
  /-- Source of an identity morphism is the underlying object. -/
  id_src : idMor ≫ src = 𝟙 obj
  /-- Target of an identity morphism is the underlying object. -/
  id_tgt : idMor ≫ tgt = 𝟙 obj
  /-- Source of a composite pair is the source of its first morphism. -/
  comp_src : compMor ≫ src = fst ≫ src
  /-- Target of a composite pair is the target of its second morphism. -/
  comp_tgt : compMor ≫ tgt = snd ≫ tgt
  /-- Left unit law $e(s(f)) \mathbin{;} f = f$. -/
  id_comp_mor :
    isPullback.lift (src ≫ idMor) (𝟙 mor)
      (by rw [Category.assoc, id_tgt, Category.comp_id, Category.id_comp]) ≫ compMor = 𝟙 mor
  /-- Right unit law $f \mathbin{;} e(t(f)) = f$. -/
  comp_id_mor :
    isPullback.lift (𝟙 mor) (tgt ≫ idMor)
      (by rw [Category.id_comp, Category.assoc, id_src, Category.comp_id]) ≫ compMor = 𝟙 mor
  /-- Associativity on generalized composable triples $(f, g, h)$ from any test object $W$. -/
  assoc_mor :
    ∀ ⦃W : C⦄ (f g h : W ⟶ mor) (hfg : f ≫ tgt = g ≫ src) (hgh : g ≫ tgt = h ≫ src),
      isPullback.lift (isPullback.lift f g hfg ≫ compMor) h
        (by rw [Category.assoc, comp_tgt, ← Category.assoc, isPullback.lift_snd, hgh]) ≫
          compMor =
      isPullback.lift f (isPullback.lift g h hgh ≫ compMor)
        (by rw [Category.assoc, comp_src, ← Category.assoc, isPullback.lift_fst, hfg]) ≫
          compMor

attribute [reassoc (attr := simp)]
  InternalCategory.id_src InternalCategory.id_tgt
  InternalCategory.comp_src InternalCategory.comp_tgt

namespace InternalCategory

variable {C : Type u} [Category.{v} C]

/-- Internal composition of two composable generalized morphisms `f, g : W ⟶ E.mor` satisfying
`f ≫ E.tgt = g ≫ E.src`. -/
noncomputable def compGeneralized (E : InternalCategory C) {W : C}
    (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) : W ⟶ E.mor :=
  E.isPullback.lift f g hfg ≫ E.compMor

/-- Explicit unfolding of `compGeneralized`. -/
lemma compGeneralized_def (E : InternalCategory C) {W : C}
    (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) :
    E.compGeneralized f g hfg = E.isPullback.lift f g hfg ≫ E.compMor := rfl

/-- Source of `E.compGeneralized f g hfg` equals `f ≫ E.src`. -/
@[reassoc (attr := simp)]
lemma compGeneralized_src (E : InternalCategory C) {W : C}
    (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) :
    E.compGeneralized f g hfg ≫ E.src = f ≫ E.src := by
  rw [compGeneralized_def, Category.assoc, E.comp_src, ← Category.assoc, E.isPullback.lift_fst]

/-- Target of `E.compGeneralized f g hfg` equals `g ≫ E.tgt`. -/
@[reassoc (attr := simp)]
lemma compGeneralized_tgt (E : InternalCategory C) {W : C}
    (f g : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) :
    E.compGeneralized f g hfg ≫ E.tgt = g ≫ E.tgt := by
  rw [compGeneralized_def, Category.assoc, E.comp_tgt, ← Category.assoc, E.isPullback.lift_snd]

/-- Generalized left unit law for `compGeneralized`. -/
@[simp]
lemma id_compGeneralized (E : InternalCategory C) {W : C} (f : W ⟶ E.mor) :
    E.compGeneralized (f ≫ E.src ≫ E.idMor) f (by simp) = f := by
  rw [compGeneralized_def]
  have hlift : E.isPullback.lift (f ≫ E.src ≫ E.idMor) f (by simp) =
      f ≫ E.isPullback.lift (E.src ≫ E.idMor) (𝟙 E.mor) (by simp) :=
    E.isPullback.hom_ext (by simp) (by simp)
  rw [hlift, Category.assoc, E.id_comp_mor, Category.comp_id]

/-- Generalized right unit law for `compGeneralized`. -/
@[simp]
lemma compGeneralized_id (E : InternalCategory C) {W : C} (f : W ⟶ E.mor) :
    E.compGeneralized f (f ≫ E.tgt ≫ E.idMor) (by simp) = f := by
  rw [compGeneralized_def]
  have hlift : E.isPullback.lift f (f ≫ E.tgt ≫ E.idMor) (by simp) =
      f ≫ E.isPullback.lift (𝟙 E.mor) (E.tgt ≫ E.idMor) (by simp) :=
    E.isPullback.hom_ext (by simp) (by simp)
  rw [hlift, Category.assoc, E.comp_id_mor, Category.comp_id]

/-- Generalized associativity law for `compGeneralized`. -/
lemma compGeneralized_assoc (E : InternalCategory C) {W : C}
    (f g h : W ⟶ E.mor) (hfg : f ≫ E.tgt = g ≫ E.src) (hgh : g ≫ tgt E = h ≫ E.src) :
    E.compGeneralized (E.compGeneralized f g hfg) h (by rw [compGeneralized_tgt, hgh]) =
    E.compGeneralized f (E.compGeneralized g h hgh) (by rw [compGeneralized_src, hfg]) :=
  E.assoc_mor f g h hfg hgh

/-- The *discrete internal category* on any object `X : C`, with `obj = mor = compDom = X` and
identity structure morphisms. -/
@[simps]
def discrete (X : C) : InternalCategory C where
  obj := X
  mor := X
  compDom := X
  src := 𝟙 X
  tgt := 𝟙 X
  idMor := 𝟙 X
  fst := 𝟙 X
  snd := 𝟙 X
  isPullback := IsPullback.id_horiz (𝟙 X)
  compMor := 𝟙 X
  id_src := Category.comp_id _
  id_tgt := Category.comp_id _
  comp_src := rfl
  comp_tgt := rfl
  id_comp_mor := by
    simpa using (IsPullback.id_horiz (𝟙 X)).lift_snd (𝟙 X ≫ 𝟙 X) (𝟙 X) (by simp)
  comp_id_mor := by
    simpa using (IsPullback.id_horiz (𝟙 X)).lift_fst (𝟙 X) (𝟙 X ≫ 𝟙 X) (by simp)
  assoc_mor := fun {W} f g h hfg hgh ↦ by
    have hf1 := (IsPullback.id_horiz (𝟙 X)).lift_fst f g hfg
    have hg1 := (IsPullback.id_horiz (𝟙 X)).lift_fst g h hgh
    have hlhs := (IsPullback.id_horiz (𝟙 X)).lift_fst
      ((IsPullback.id_horiz (𝟙 X)).lift f g hfg ≫ 𝟙 X) h (by rw [hf1, hfg, hgh])
    have hrhs := (IsPullback.id_horiz (𝟙 X)).lift_fst f
      ((IsPullback.id_horiz (𝟙 X)).lift g h hgh ≫ 𝟙 X) (by rw [hg1, hfg])
    simp only [Category.comp_id] at hf1 hlhs hrhs ⊢
    exact hlhs.trans (hf1.trans hrhs.symm)

/-- Explicit unfolding of `InternalCategory.discrete`. -/
lemma discrete_def (X : C) :
    discrete X =
      { obj := X, mor := X, compDom := X, src := 𝟙 X, tgt := 𝟙 X, idMor := 𝟙 X,
        fst := 𝟙 X, snd := 𝟙 X, isPullback := IsPullback.id_horiz (𝟙 X), compMor := 𝟙 X,
        id_src := Category.comp_id _, id_tgt := Category.comp_id _, comp_src := rfl,
        comp_tgt := rfl, id_comp_mor := (discrete X).id_comp_mor,
        comp_id_mor := (discrete X).comp_id_mor, assoc_mor := (discrete X).assoc_mor } := rfl

end InternalCategory

/-- An *internal functor* `p : InternalFunctor E B` between internal categories in `C` consists of
an object morphism `obj : E.obj ⟶ B.obj` and a morphism arrow `map : E.mor ⟶ B.mor` commuting with
sources, targets, identities, and internal composition. -/
@[ext]
structure InternalFunctor {C : Type u} [Category.{v} C] (E B : InternalCategory C) where
  /-- Action on the object of objects $p_0 : E_0 \to B_0$. -/
  obj : E.obj ⟶ B.obj
  /-- Action on the object of morphisms $p_1 : E_1 \to B_1$. -/
  map : E.mor ⟶ B.mor
  /-- Compatibility with source morphisms. -/
  map_src : map ≫ B.src = E.src ≫ obj
  /-- Compatibility with target morphisms. -/
  map_tgt : map ≫ B.tgt = E.tgt ≫ obj
  /-- Compatibility with identity morphisms. -/
  idMor_map : E.idMor ≫ map = obj ≫ B.idMor
  /-- Compatibility with internal composition via the induced pullback lift. -/
  compMor_map :
    E.compMor ≫ map =
      B.isPullback.lift (E.fst ≫ map) (E.snd ≫ map)
        (by rw [Category.assoc, map_tgt, ← Category.assoc, E.isPullback.w,
          Category.assoc, ← map_src, ← Category.assoc]) ≫ B.compMor

attribute [reassoc (attr := simp)]
  InternalFunctor.map_src InternalFunctor.map_tgt InternalFunctor.idMor_map

namespace InternalFunctor

variable {C : Type u} [Category.{v} C]

/-- Identity internal functor on an internal category `E`. -/
@[simps]
def id (E : InternalCategory C) : InternalFunctor E E where
  obj := 𝟙 E.obj
  map := 𝟙 E.mor
  map_src := by simp
  map_tgt := by simp
  idMor_map := by simp
  compMor_map := by
    have hlift : E.isPullback.lift (E.fst ≫ 𝟙 E.mor) (E.snd ≫ 𝟙 E.mor) (by simp [E.isPullback.w]) =
        𝟙 E.compDom := E.isPullback.hom_ext (by simp) (by simp)
    rw [hlift, Category.id_comp, Category.comp_id]

/-- Explicit unfolding of `InternalFunctor.id`. -/
lemma id_def (E : InternalCategory C) :
    InternalFunctor.id E =
      { obj := 𝟙 E.obj, map := 𝟙 E.mor, map_src := by simp, map_tgt := by simp,
        idMor_map := by simp, compMor_map := (InternalFunctor.id E).compMor_map } := rfl

/-- Composition of internal functors `p : InternalFunctor E B` and `q : InternalFunctor B D`. -/
@[simps]
def comp {E B D : InternalCategory C}
    (p : InternalFunctor E B) (q : InternalFunctor B D) : InternalFunctor E D where
  obj := p.obj ≫ q.obj
  map := p.map ≫ q.map
  map_src := by rw [Category.assoc, q.map_src, ← Category.assoc, p.map_src, Category.assoc]
  map_tgt := by rw [Category.assoc, q.map_tgt, ← Category.assoc, p.map_tgt, Category.assoc]
  idMor_map := by rw [← Category.assoc, p.idMor_map, Category.assoc, q.idMor_map, Category.assoc]
  compMor_map := by
    rw [← Category.assoc, p.compMor_map, Category.assoc, q.compMor_map, ← Category.assoc]
    congr 1
    exact D.isPullback.hom_ext (by simp) (by simp)

/-- Explicit unfolding of `InternalFunctor.comp`. -/
lemma comp_def {E B D : InternalCategory C}
    (p : InternalFunctor E B) (q : InternalFunctor B D) :
    p.comp q =
      { obj := p.obj ≫ q.obj, map := p.map ≫ q.map, map_src := (p.comp q).map_src,
        map_tgt := (p.comp q).map_tgt, idMor_map := (p.comp q).idMor_map,
        compMor_map := (p.comp q).compMor_map } := rfl

/-- Left unit law for composition of internal functors. -/
@[simp]
lemma id_comp {E B : InternalCategory C} (p : InternalFunctor E B) :
    (InternalFunctor.id E).comp p = p := by ext <;> simp

/-- Right unit law for composition of internal functors. -/
@[simp]
lemma comp_id {E B : InternalCategory C} (p : InternalFunctor E B) :
    p.comp (InternalFunctor.id B) = p := by ext <;> simp

/-- Associativity of composition of internal functors. -/
lemma comp_assoc {E B D G : InternalCategory C}
    (p : InternalFunctor E B) (q : InternalFunctor B D) (r : InternalFunctor D G) :
    (p.comp q).comp r = p.comp (q.comp r) := by ext <;> simp

/-- An internal functor `p : InternalFunctor E B` is an *internal discrete opfibration* if its
source commutative square (`p.map ≫ B.src = E.src ≫ p.obj`) is a pullback square in `C`,
expressing internal unique lifting of base arrows with prescribed source object. -/
class IsDiscreteOpfibration {E B : InternalCategory C} (p : InternalFunctor E B) : Prop where
  /-- Pullback property of the source square `(p.map, E.src, B.src, p.obj)`. -/
  isPullback_src : IsPullback p.map E.src B.src p.obj

/-- Explicit characterization of `InternalFunctor.IsDiscreteOpfibration`. -/
@[grind =]
lemma isDiscreteOpfibration_iff {E B : InternalCategory C} (p : InternalFunctor E B) :
    p.IsDiscreteOpfibration ↔ IsPullback p.map E.src B.src p.obj :=
  ⟨fun h ↦ h.isPullback_src, fun h ↦ ⟨h⟩⟩

/-- The identity internal functor is an internal discrete opfibration. -/
instance instIsDiscreteOpfibrationId (E : InternalCategory C) :
    (InternalFunctor.id E).IsDiscreteOpfibration where
  isPullback_src := IsPullback.id_horiz E.src

/-- Internal discrete opfibrations are closed under composition by horizontal pullback pasting. -/
instance instIsDiscreteOpfibrationComp {E B D : InternalCategory C}
    (p : InternalFunctor E B) (q : InternalFunctor B D)
    [p.IsDiscreteOpfibration] [q.IsDiscreteOpfibration] :
    (p.comp q).IsDiscreteOpfibration where
  isPullback_src :=
    IsDiscreteOpfibration.isPullback_src.paste_horiz IsDiscreteOpfibration.isPullback_src

end InternalFunctor

end InternalObjects

section TypeBridgeAndWitnesses

universe u

private lemma composePair_eq {D : Type u} [SmallCategory D]
    {q : Types.PullbackObj (↾Arrow.right : Arrow D ⟶ D) (↾Arrow.left : Arrow D ⟶ D)}
    {a b : Arrow D} (ha : q.val.1 = a) (hb : q.val.2 = b) :
    Arrow.mk (q.val.1.hom ≫ eqToHom q.property ≫ q.val.2.hom) =
      Arrow.mk (a.hom ≫ eqToHom ((ha ▸ hb ▸ q.property) : a.right = b.left) ≫ b.hom) := by
  rcases q with ⟨⟨p₁, p₂⟩, hp⟩
  dsimp at ha hb hp ⊢; subst ha hb; rfl

private lemma typesPullbackObjIsPullback {X Y Z : Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (↾fun q : Types.PullbackObj f g ↦ q.val.1) (↾fun q ↦ q.val.2) f g where
  w := (Types.pullbackCone f g).condition
  isLimit' := ⟨(Types.pullbackLimitCone f g).isLimit⟩

private lemma pullbackLift_fst_apply {W X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback (↾fun q : Types.PullbackObj f g ↦ q.val.1) (↾fun q ↦ q.val.2) f g)
    (a : W ⟶ X) (b : W ⟶ Y) (hab : a ≫ f = b ≫ g) (w : W) :
    (pb.lift a b hab w).val.1 = a w := by
  have h := congr_hom (pb.lift_fst a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private lemma pullbackLift_snd_apply {W X Y Z : Type u} {f : X ⟶ Z} {g : Y ⟶ Z}
    (pb : IsPullback (↾fun q : Types.PullbackObj f g ↦ q.val.1) (↾fun q ↦ q.val.2) f g)
    (a : W ⟶ X) (b : W ⟶ Y) (hab : a ≫ f = b ≫ g) (w : W) :
    (pb.lift a b hab w).val.2 = b w := by
  have h := congr_hom (pb.lift_snd a b hab) w
  rwa [types_comp_apply, TypeCat.ofHom_apply] at h

private lemma composePair_lift_eq {D W : Type u} [SmallCategory D]
    (pb : IsPullback
      (↾fun q : Types.PullbackObj (↾Arrow.right : Arrow D ⟶ D) (↾Arrow.left) ↦ q.val.1)
      (↾fun q ↦ q.val.2) (↾Arrow.right) (↾Arrow.left))
    (u v : W ⟶ Arrow D) (huv : u ≫ ↾Arrow.right = v ≫ ↾Arrow.left) (w : W)
    {a b : Arrow D} (ha : u w = a) (hb : v w = b) :
    Arrow.mk ((pb.lift u v huv w).val.1.hom ≫
      eqToHom (pb.lift u v huv w).property ≫ (pb.lift u v huv w).val.2.hom) =
    Arrow.mk (a.hom ≫ eqToHom (by
      have h := congr_hom huv w
      simp only [types_comp_apply, TypeCat.ofHom_apply, ha, hb] at h
      exact h) ≫ b.hom) :=
  composePair_eq ((pullbackLift_fst_apply pb u v huv w).trans ha)
    ((pullbackLift_snd_apply pb u v huv w).trans hb)

/-- Canonical realization of a `SmallCategory D` as an `InternalCategory (Type u)` with object type
`D`, morphism type `Arrow D`, and explicit composable-pair pullback `Types.PullbackObj`. -/
@[simps, implicit_reducible]
def InternalCategory.ofSmallCategory (D : Type u) [SmallCategory D] :
    InternalCategory (Type u) where
  obj := D
  mor := Arrow D
  compDom := Types.PullbackObj (↾Arrow.right : Arrow D ⟶ D) (↾Arrow.left : Arrow D ⟶ D)
  src := ↾Arrow.left
  tgt := ↾Arrow.right
  idMor := ↾fun x : D ↦ Arrow.mk (𝟙 x)
  fst := ↾fun q ↦ q.val.1
  snd := ↾fun q ↦ q.val.2
  isPullback := by exact typesPullbackObjIsPullback _ _
  compMor := ↾fun q ↦ Arrow.mk (q.val.1.hom ≫ eqToHom q.property ≫ q.val.2.hom)
  id_src := rfl
  id_tgt := rfl
  comp_src := rfl
  comp_tgt := rfl
  id_comp_mor := by
    ext m
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, types_id_apply, TypeCat.ofHom_apply]
    rw [composePair_lift_eq _ _ _ _ _ (a := Arrow.mk (𝟙 m.left)) (b := m) (by simp) (by simp)]
    simp
  comp_id_mor := by
    ext m
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, types_id_apply, TypeCat.ofHom_apply]
    rw [composePair_lift_eq _ _ _ _ _ (a := m) (b := Arrow.mk (𝟙 m.right)) (by simp) (by simp)]
    simp
  assoc_mor := fun {W} f g h hfg hgh ↦ by
    let pb : IsPullback
        (↾fun q : Types.PullbackObj (↾Arrow.right : Arrow D ⟶ D) (↾Arrow.left) ↦ q.val.1)
        (↾fun q ↦ q.val.2) (↾Arrow.right) (↾Arrow.left) :=
      typesPullbackObjIsPullback _ _
    let mMor : Types.PullbackObj (↾Arrow.right : Arrow D ⟶ D) (↾Arrow.left : Arrow D ⟶ D) ⟶
        Arrow D := ↾fun q ↦ Arrow.mk (q.val.1.hom ≫ eqToHom q.property ≫ q.val.2.hom)
    ext w
    have hfg_w := congr_hom hfg w
    simp only [types_comp_apply, TypeCat.ofHom_apply] at hfg_w
    have hgh_w := congr_hom hgh w
    simp only [types_comp_apply, TypeCat.ofHom_apply] at hgh_w
    obtain ⟨x₁, y₁, φ, hf⟩ := Arrow.mk_surjective (f w)
    obtain ⟨x₂, y₂, ψ, hg⟩ := Arrow.mk_surjective (g w)
    obtain ⟨x₃, y₃, χ, hh⟩ := Arrow.mk_surjective (h w)
    rw [hf, hg] at hfg_w; rw [hg, hh] at hgh_w
    change y₁ = x₂ at hfg_w; change y₂ = x₃ at hgh_w
    subst hfg_w hgh_w
    have h1comp : (pb.lift f g hfg ≫ mMor) w = Arrow.mk (φ ≫ ψ) := by
      rw [types_comp_apply, TypeCat.ofHom_apply, composePair_lift_eq pb f g hfg w hf hg]; simp
    have h2comp : (pb.lift g h hgh ≫ mMor) w = Arrow.mk (ψ ≫ χ) := by
      rw [types_comp_apply, TypeCat.ofHom_apply, composePair_lift_eq pb g h hgh w hg hh]; simp
    simp only [TypeCat.Fun.toFun_apply, types_comp_apply, TypeCat.ofHom_apply]
    rw [composePair_lift_eq _ _ _ _ _ h1comp hh, composePair_lift_eq _ _ _ _ _ hf h2comp]
    simp

/-- Explicit unfolding of `InternalCategory.ofSmallCategory`. -/
lemma InternalCategory.ofSmallCategory_def (D : Type u) [SmallCategory D] :
    InternalCategory.ofSmallCategory D =
      { obj := D
        mor := Arrow D
        compDom := Types.PullbackObj (↾Arrow.right : Arrow D ⟶ D) (↾Arrow.left : Arrow D ⟶ D)
        src := ↾Arrow.left
        tgt := ↾Arrow.right
        idMor := ↾fun x : D ↦ Arrow.mk (𝟙 x)
        fst := ↾fun q ↦ q.val.1
        snd := ↾fun q ↦ q.val.2
        isPullback := (InternalCategory.ofSmallCategory D).isPullback
        compMor := ↾fun q ↦ Arrow.mk (q.val.1.hom ≫ eqToHom q.property ≫ q.val.2.hom)
        id_src := rfl, id_tgt := rfl, comp_src := rfl, comp_tgt := rfl
        id_comp_mor := (InternalCategory.ofSmallCategory D).id_comp_mor
        comp_id_mor := (InternalCategory.ofSmallCategory D).comp_id_mor
        assoc_mor := (InternalCategory.ofSmallCategory D).assoc_mor } := rfl

/-- Canonical realization of a functor `p : E ⥤ B` between small categories as an
`InternalFunctor` between their associated internal categories in `Type u`. -/
@[simps, implicit_reducible]
def InternalFunctor.ofFunctor {E B : Type u} [SmallCategory E] [SmallCategory B] (p : E ⥤ B) :
    InternalFunctor (InternalCategory.ofSmallCategory E) (InternalCategory.ofSmallCategory B) where
  obj := ↾p.obj
  map := ↾fun a : Arrow E ↦ Arrow.mk (p.map a.hom)
  map_src := rfl
  map_tgt := rfl
  idMor_map := by ext (x : E); simp
  compMor_map := by
    ext (q : Types.PullbackObj (↾Arrow.right : Arrow E ⟶ E) (↾Arrow.left : Arrow E ⟶ E))
    rcases q with ⟨⟨a, b⟩, hq⟩
    obtain ⟨x₁, y₁, φ, rfl⟩ := Arrow.mk_surjective a
    obtain ⟨x₂, y₂, ψ, rfl⟩ := Arrow.mk_surjective b
    have hq' : y₁ = x₂ := hq; subst hq'
    simp only [InternalCategory.ofSmallCategory_compMor, TypeCat.Fun.toFun_apply,
      types_comp_apply, TypeCat.ofHom_apply]
    exact (by simp :
      Arrow.mk (p.map (Arrow.mk ((Arrow.mk φ).hom ≫ eqToHom _ ≫ (Arrow.mk ψ).hom)).hom) =
        Arrow.mk (p.map φ ≫ p.map ψ)).trans
      ((composePair_lift_eq (D := B) (typesPullbackObjIsPullback _ _)
        ((InternalCategory.ofSmallCategory E).fst ≫ ↾fun a ↦ Arrow.mk (p.map a.hom))
        ((InternalCategory.ofSmallCategory E).snd ≫ ↾fun a ↦ Arrow.mk (p.map a.hom))
        _ ⟨(Arrow.mk φ, Arrow.mk ψ), hq⟩
        (a := Arrow.mk (p.map φ)) (b := Arrow.mk (p.map ψ)) (by simp) (by simp)).trans
        (by simp)).symm

/-- Explicit unfolding of `InternalFunctor.ofFunctor`. -/
lemma InternalFunctor.ofFunctor_def {E B : Type u} [SmallCategory E] [SmallCategory B] (p : E ⥤ B) :
    InternalFunctor.ofFunctor p =
      { obj := ↾p.obj, map := ↾fun a : Arrow E ↦ Arrow.mk (p.map a.hom),
        map_src := rfl, map_tgt := rfl,
        idMor_map := (InternalFunctor.ofFunctor p).idMor_map,
        compMor_map := (InternalFunctor.ofFunctor p).compMor_map } := rfl

/-- `InternalFunctor.ofFunctor` preserves identity functors. -/
@[simp]
lemma InternalFunctor.ofFunctor_id (E : Type u) [SmallCategory E] :
    InternalFunctor.ofFunctor (𝟭 E) = InternalFunctor.id (InternalCategory.ofSmallCategory E) := by
  ext m
  · rfl
  · obtain ⟨x, y, φ, rfl⟩ := Arrow.mk_surjective m; rfl

/-- `InternalFunctor.ofFunctor` preserves functor composition. -/
@[simp]
lemma InternalFunctor.ofFunctor_comp {E B D : Type u}
    [SmallCategory E] [SmallCategory B] [SmallCategory D] (p : E ⥤ B) (q : B ⥤ D) :
    InternalFunctor.ofFunctor (p ⋙ q) =
      (InternalFunctor.ofFunctor p).comp (InternalFunctor.ofFunctor q) := by
  ext <;> rfl

/-- A functor `p : E ⥤ B` between small categories is a covariant discrete opfibration
(`p.IsDiscreteOpfibration`) if and only if its realization `InternalFunctor.ofFunctor p` is an
internal discrete opfibration in `Type u` (meaning its source square is a pullback square). -/
theorem InternalFunctor.isDiscreteOpfibration_ofFunctor_iff {E B : Type u}
    [SmallCategory E] [SmallCategory B] (p : E ⥤ B) :
    (InternalFunctor.ofFunctor p).IsDiscreteOpfibration ↔ p.IsDiscreteOpfibration := by
  let P := InternalFunctor.ofFunctor p
  let c : PullbackCone (InternalCategory.ofSmallCategory B).src P.obj :=
    PullbackCone.mk P.map (InternalCategory.ofSmallCategory E).src P.map_src
  constructor
  · intro hInt
    have hbij : Function.Bijective c.toPullbackObj :=
      PullbackCone.isLimitEquivBijective c hInt.isPullback_src.isLimit
    refine ⟨fun x S u ↦ ?_⟩
    obtain ⟨a, ha⟩ := hbij.surjective ⟨(Arrow.mk u, x), rfl⟩
    obtain ⟨x', y, φ, rfl⟩ := Arrow.mk_surjective a
    cases congrArg (fun z ↦ z.val.2) ha
    have hu : Arrow.mk (p.map φ) = Arrow.mk u := congrArg (fun z ↦ z.val.1) ha
    refine ⟨⟨y, φ⟩, (Functor.isHomLift_iff_arrow_mk_eq (p := p)).mpr hu, ?_⟩
    rintro ⟨y', φ'⟩ hlift'
    have hu' : Arrow.mk (p.map φ') = Arrow.mk u :=
      (Functor.isHomLift_iff_arrow_mk_eq (p := p)).mp hlift'
    have hpull : c.toPullbackObj (Arrow.mk φ') = c.toPullbackObj (Arrow.mk φ) := by
      ext
      · exact hu'.trans hu.symm
      · rfl
    cases hbij.injective hpull
    rfl
  · intro hp
    refine ⟨{ w := P.map_src, isLimit' := ⟨(PullbackCone.isLimitEquivBijective c).symm ⟨?_, ?_⟩⟩ }⟩
    · intro a₁ a₂ h
      obtain ⟨x₁, y₁, φ₁, rfl⟩ := Arrow.mk_surjective a₁
      obtain ⟨x₂, y₂, φ₂, rfl⟩ := Arrow.mk_surjective a₂
      cases congrArg (fun z ↦ z.val.2) h
      have hmap : Arrow.mk (p.map φ₁) = Arrow.mk (p.map φ₂) := congrArg (fun z ↦ z.val.1) h
      have : p.IsHomLift (p.map φ₂) φ₁ :=
        (Functor.isHomLift_iff_arrow_mk_eq (p := p)).mpr hmap
      cases (Functor.IsDiscreteOpfibration.sigma_eq_lift p (p.map φ₂) φ₁).trans
        (Functor.IsDiscreteOpfibration.sigma_eq_lift p (p.map φ₂) φ₂).symm
      rfl
    · rintro ⟨⟨b, (x : E)⟩, hu⟩
      obtain ⟨R, S, u, rfl⟩ := Arrow.mk_surjective b
      change R = p.obj x at hu; subst hu
      let φ : x ⟶ Functor.IsDiscreteOpfibration.liftObj p x u :=
        Functor.IsDiscreteOpfibration.liftHom p x u
      refine ⟨Arrow.mk φ, ?_⟩
      ext
      · exact (Functor.isHomLift_iff_arrow_mk_eq (p := p)).mp
          (inferInstance : p.IsHomLift u φ)
      · rfl

/-- Positive non-tautology witness for `Functor.IsDiscreteOpfibration`: the projection
`ℤ × Discrete ℤ ⥤ ℤ` is a non-injective discrete opfibration between nontrivial categories with
non-identity strongly cocartesian and cocartesian morphisms. -/
lemma exists_nontrivial_functor_isDiscreteOpfibration :
    ∃ (E B : Type) (_ : SmallCategory E) (_ : SmallCategory B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : E ⥤ B),
      ¬ Function.Injective p.obj ∧ p.IsDiscreteOpfibration ∧
      ∃ (x y : E) (φ : x ⟶ y), x ≠ y ∧
        p.IsStronglyCocartesian (p.map φ) φ ∧ p.IsCocartesian (p.map φ) φ := by
  let p : ℤ × Discrete ℤ ⥤ ℤ := CategoryTheory.Prod.fst ℤ (Discrete ℤ)
  refine ⟨ℤ × Discrete ℤ, ℤ, inferInstance, inferInstance,
    ⟨((0 : ℤ), Discrete.mk (0 : ℤ)), ((1 : ℤ), Discrete.mk (0 : ℤ)), fun h ↦ by cases h⟩,
    inferInstance, p, ?_, inferInstance, ?_⟩
  · intro hinj
    cases @hinj ((0 : ℤ), Discrete.mk (0 : ℤ)) ((0 : ℤ), Discrete.mk (1 : ℤ)) rfl
  · let φ : ((0 : ℤ), Discrete.mk (1 : ℤ)) ⟶ ((1 : ℤ), Discrete.mk (1 : ℤ)) :=
      homOfLE (by omega : (0 : ℤ) ≤ 1) ×ₘ 𝟙 (Discrete.mk (1 : ℤ))
    have hxy : ((0 : ℤ), Discrete.mk (1 : ℤ)) ≠ ((1 : ℤ), Discrete.mk (1 : ℤ)) :=
      fun h ↦ Int.zero_ne_one (congrArg _root_.Prod.fst h)
    have : p.IsHomLift (p.map φ) φ := IsHomLift.map (p := p) φ
    exact ⟨_, _, φ, hxy, inferInstance, inferInstance⟩

/-- Negative non-tautology witness for `Functor.IsDiscreteOpfibration`: the constant functor
`ℤ ⥤ ℤ` at `0` between nontrivial categories fails unique covariant lifting. -/
lemma exists_nontrivial_not_functor_isDiscreteOpfibration :
    ∃ (E B : Type) (_ : SmallCategory E) (_ : SmallCategory B)
      (_ : Nontrivial E) (_ : Nontrivial B) (p : E ⥤ B),
      ¬ p.IsDiscreteOpfibration := by
  let p : ℤ ⥤ ℤ := (Functor.const ℤ).obj (0 : ℤ)
  refine ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, p, fun hp ↦ ?_⟩
  have h01 : (0 : ℤ) ≤ 1 := by omega
  have h₁ : p.IsHomLift (𝟙 (p.obj (0 : ℤ))) (𝟙 (0 : ℤ)) := inferInstance
  have h₂ : p.IsHomLift (𝟙 (p.obj (0 : ℤ))) (homOfLE h01) := IsHomLift.map (p := p) (homOfLE h01)
  have heq :=
    (@Functor.IsDiscreteOpfibration.sigma_eq_lift _ _ _ _ p hp _ _ _
      (𝟙 (p.obj (0 : ℤ))) (𝟙 (0 : ℤ)) h₁).trans
    (@Functor.IsDiscreteOpfibration.sigma_eq_lift _ _ _ _ p hp _ _ _
      (𝟙 (p.obj (0 : ℤ))) (homOfLE h01) h₂).symm
  have : (0 : ℤ) = 1 := congrArg Sigma.fst heq
  omega

/-- Positive non-tautology witness for `InternalFunctor.IsDiscreteOpfibration` in `Type`: the
internalized projection `ℤ × Discrete ℤ ⥤ ℤ` has nontrivial object and morphism types, is
non-injective on objects, and satisfies `InternalFunctor.IsDiscreteOpfibration`. -/
lemma exists_nontrivial_internalFunctor_isDiscreteOpfibration :
    ∃ (E B : InternalCategory Type) (_ : Nontrivial E.obj) (_ : Nontrivial B.obj)
      (_ : Nontrivial E.mor) (p : InternalFunctor E B),
      ¬ Function.Injective p.obj ∧ p.IsDiscreteOpfibration := by
  let q : ℤ × Discrete ℤ ⥤ ℤ := CategoryTheory.Prod.fst ℤ (Discrete ℤ)
  refine ⟨InternalCategory.ofSmallCategory (ℤ × Discrete ℤ), InternalCategory.ofSmallCategory ℤ,
    ⟨((0 : ℤ), Discrete.mk (0 : ℤ)), ((1 : ℤ), Discrete.mk (0 : ℤ)), fun h ↦ by cases h⟩,
    ⟨(0 : ℤ), (1 : ℤ), Int.zero_ne_one⟩,
    ⟨Arrow.mk (𝟙 ((0 : ℤ), Discrete.mk (0 : ℤ))),
     Arrow.mk (𝟙 ((1 : ℤ), Discrete.mk (0 : ℤ))), fun h ↦ by cases h⟩,
    InternalFunctor.ofFunctor q, ?_,
    (InternalFunctor.isDiscreteOpfibration_ofFunctor_iff q).mpr inferInstance⟩
  intro hinj
  cases @hinj ((0 : ℤ), Discrete.mk (0 : ℤ)) ((0 : ℤ), Discrete.mk (1 : ℤ)) rfl

/-- Negative non-tautology witness for `InternalFunctor.IsDiscreteOpfibration` in `Type`: the
internalized constant functor `ℤ ⥤ ℤ` at `0` fails `InternalFunctor.IsDiscreteOpfibration`. -/
lemma exists_nontrivial_not_internalFunctor_isDiscreteOpfibration :
    ∃ (E B : InternalCategory Type) (_ : Nontrivial E.obj) (_ : Nontrivial B.obj)
      (p : InternalFunctor E B), ¬ p.IsDiscreteOpfibration := by
  let q : ℤ ⥤ ℤ := (Functor.const ℤ).obj (0 : ℤ)
  refine ⟨InternalCategory.ofSmallCategory ℤ, InternalCategory.ofSmallCategory ℤ,
    ⟨(0 : ℤ), (1 : ℤ), Int.zero_ne_one⟩, ⟨(0 : ℤ), (1 : ℤ), Int.zero_ne_one⟩,
    InternalFunctor.ofFunctor q, fun hInt ↦ ?_⟩
  have hp : q.IsDiscreteOpfibration :=
    (InternalFunctor.isDiscreteOpfibration_ofFunctor_iff q).mp hInt
  have h01 : (0 : ℤ) ≤ 1 := by omega
  have h₁ : q.IsHomLift (𝟙 (q.obj (0 : ℤ))) (𝟙 (0 : ℤ)) := inferInstance
  have h₂ : q.IsHomLift (𝟙 (q.obj (0 : ℤ))) (homOfLE h01) := IsHomLift.map (p := q) (homOfLE h01)
  have heq :=
    (@Functor.IsDiscreteOpfibration.sigma_eq_lift _ _ _ _ q hp _ _ _
      (𝟙 (q.obj (0 : ℤ))) (𝟙 (0 : ℤ)) h₁).trans
    (@Functor.IsDiscreteOpfibration.sigma_eq_lift _ _ _ _ q hp _ _ _
      (𝟙 (q.obj (0 : ℤ))) (homOfLE h01) h₂).symm
  have : (0 : ℤ) = 1 := congrArg Sigma.fst heq
  omega

/-- Negative non-tautology witness for `Functor.IsCocartesian` and
`Functor.IsStronglyCocartesian`: along the constant functor `ℤ ⥤ Discrete PUnit`, the non-identity
order arrow `0 ⟶ 1` fails to factor `𝟙 0` and is neither cocartesian nor strongly cocartesian. -/
lemma exists_nontrivial_not_isCocartesian :
    ∃ (E B : Type) (_ : SmallCategory E) (_ : SmallCategory B) (_ : Nontrivial E)
      (p : E ⥤ B) (x y : E) (φ : x ⟶ y),
      x ≠ y ∧ ¬ p.IsCocartesian (p.map φ) φ ∧ ¬ p.IsStronglyCocartesian (p.map φ) φ := by
  let p : ℤ ⥤ Discrete PUnit := (Functor.const ℤ).obj (Discrete.mk PUnit.unit)
  let φ : (0 : ℤ) ⟶ (1 : ℤ) := homOfLE (by omega : (0 : ℤ) ≤ 1)
  have hnot : ¬ p.IsCocartesian (p.map φ) φ := by
    intro hcocart
    have : p.IsHomLift (p.map φ) (𝟙 (0 : ℤ)) := IsHomLift.map (p := p) (𝟙 (0 : ℤ))
    have hle : (1 : ℤ) ≤ 0 := leOfHom (Functor.IsCocartesian.map p (p.map φ) φ (𝟙 (0 : ℤ)))
    omega
  exact ⟨ℤ, Discrete PUnit, inferInstance, inferInstance, inferInstance,
    p, 0, 1, φ, Int.zero_ne_one, hnot, fun hstrong ↦ hnot inferInstance⟩

end TypeBridgeAndWitnesses

end CategoryTheory
