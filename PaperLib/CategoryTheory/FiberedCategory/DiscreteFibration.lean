module

public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Widesubcategory
public import TauCeti.CategoryTheory.FiberedCategory.Fiber

import Mathlib.CategoryTheory.Types.Basic

/-!
# Discrete Fibrations, Strict Functor Pullbacks, and Cartesian Subcategories

This module develops functor-level discrete fibrations
(`CategoryTheory.Functor.IsDiscreteFibration`) in the contravariant Grothendieck fibration
convention where lifts have prescribed codomain, strict categorical pullbacks of functors
(`CategoryTheory.Functor.PullbackCat`), cartesian functors
(`CategoryTheory.Functor.IsCartesianFunctor`), and wide subcategories of strongly cartesian
morphisms (`CategoryTheory.Functor.CartesianSubcat`), with `[Nontrivial]` witnesses.

## Main declarations

- `CategoryTheory.Functor.IsDiscreteFibration`: functor-level discrete fibrations (`∃!` lifted
  domain object and morphism over any base morphism with prescribed codomain), with chosen lifts
  `IsDiscreteFibration.liftObj` and `IsDiscreteFibration.liftHom`.
- `CategoryTheory.Functor.IsDiscreteFibration.instFaithful`,
  `CategoryTheory.Functor.IsDiscreteFibration.fiber_isIso`,
  `CategoryTheory.Functor.IsDiscreteFibration.fiber_hom_eq_eqToHom`,
  `CategoryTheory.Functor.IsDiscreteFibration.instIsStronglyCartesian`,
  `CategoryTheory.Functor.IsDiscreteFibration.instReflectsIsomorphisms`,
  `CategoryTheory.Functor.IsDiscreteFibration.instIsFibered`,
  `CategoryTheory.Functor.isDiscreteFibration_iff_isFibered_and_vertical_eq`,
  `CategoryTheory.Functor.isDiscreteFibration_iff_isPreFibered_and_fiber_hom_eq`: faithfulness,
  fiber discreteness, strong cartesianness, isomorphism reflection, and Grothendieck and
  prefibered-discrete characterizations.
- `CategoryTheory.Functor.PullbackCat`: strict categorical pullback of `p : 𝒳 ⥤ 𝒮` along
  `F : 𝒯 ⥤ 𝒮`, projections, universal lift, functor equivalence `PullbackCat.functorEquiv`,
  functoriality, and pullback stability of `CategoryTheory.Functor.IsDiscreteFibration`.
- `CategoryTheory.Functor.IsCartesianFunctor`, `CategoryTheory.Functor.CartesianSubcat`: cartesian
  functors and the wide subcategory of strongly `p`-cartesian morphisms, with functoriality.
-/

@[expose] public section

namespace CategoryTheory.Functor

section DiscreteFibration

variable {𝒮 𝒳 𝒴 : Type*} [Category* 𝒮] [Category* 𝒳] [Category* 𝒴]

/-- A functor `p : 𝒳 ⥤ 𝒮` between categories is a discrete fibration if for every object `x : 𝒳`
and every morphism `f : R ⟶ p.obj x` in `𝒮`, there exists a unique pair `(y, φ)` of an object
`y : 𝒳` and a morphism `φ : y ⟶ x` in `𝒳` lifting `f` along `p`. -/
class IsDiscreteFibration (p : 𝒳 ⥤ 𝒮) : Prop where
  /-- Every base morphism into `p.obj x` admits a unique lifted pair `(y, φ)` with codomain `x`. -/
  existsUnique_lift :
    ∀ ⦃x : 𝒳⦄ ⦃R : 𝒮⦄ (f : R ⟶ p.obj x), ∃! l : Σ y : 𝒳, (y ⟶ x), p.IsHomLift f l.2

/-- Unfolded characterization of `p.IsDiscreteFibration` in terms of unique hom-lifts with
prescribed codomain. -/
@[grind =]
lemma isDiscreteFibration_iff (p : 𝒳 ⥤ 𝒮) :
    p.IsDiscreteFibration ↔
      ∀ ⦃x : 𝒳⦄ ⦃R : 𝒮⦄ (f : R ⟶ p.obj x), ∃! l : Σ y : 𝒳, (y ⟶ x), p.IsHomLift f l.2 :=
  ⟨fun h ↦ h.existsUnique_lift, fun h ↦ ⟨h⟩⟩

private lemma sigma_hom_eq_iff {x y₁ y₂ : 𝒳} {φ₁ : y₁ ⟶ x} {φ₂ : y₂ ⟶ x} :
    (⟨y₁, φ₁⟩ : Σ z : 𝒳, (z ⟶ x)) = ⟨y₂, φ₂⟩ ↔
      ∃ hy : y₁ = y₂, φ₁ = eqToHom hy ≫ φ₂ where
  mp h := by
    injection h with hy hφ
    subst hy
    rw [heq_eq_eq] at hφ
    exact ⟨rfl, by simp [hφ]⟩
  mpr := by
    rintro ⟨rfl, hφ⟩
    simp only [eqToHom_refl, Category.id_comp] at hφ
    subst hφ
    rfl

namespace IsDiscreteFibration

/-- Construct `p.IsDiscreteFibration` from existence and uniqueness up to `eqToHom` of lifts. -/
theorem of_exists_unique {p : 𝒳 ⥤ 𝒮}
    (h_ex : ∀ ⦃x : 𝒳⦄ ⦃R : 𝒮⦄ (f : R ⟶ p.obj x), ∃ (y : 𝒳) (φ : y ⟶ x), p.IsHomLift f φ)
    (h_uniq : ∀ ⦃x y₁ y₂ : 𝒳⦄ ⦃R : 𝒮⦄ (f : R ⟶ p.obj x) (φ₁ : y₁ ⟶ x) (φ₂ : y₂ ⟶ x),
      p.IsHomLift f φ₁ → p.IsHomLift f φ₂ → ∃ hy : y₁ = y₂, φ₁ = eqToHom hy ≫ φ₂) :
    p.IsDiscreteFibration where
  existsUnique_lift _ _ f := by
    obtain ⟨y, φ, hφ⟩ := h_ex f
    exact ⟨⟨y, φ⟩, hφ, fun ⟨y', φ'⟩ hφ' ↦ sigma_hom_eq_iff.mpr (h_uniq f φ' φ hφ' hφ)⟩

/-- Chosen lifted domain object over `R` along `f : R ⟶ p.obj x` for a discrete fibration `p`. -/
noncomputable def liftObj (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳)
    (f : R ⟶ p.obj x) : 𝒳 :=
  (Classical.choose (existsUnique_lift (p := p) f)).1

/-- Definitional expansion of `IsDiscreteFibration.liftObj`. -/
lemma liftObj_def (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳) (f : R ⟶ p.obj x) :
    liftObj p x f = (Classical.choose (existsUnique_lift (p := p) f)).1 := rfl

/-- Chosen lifted morphism `liftObj p x f ⟶ x` lying over `f : R ⟶ p.obj x`. -/
noncomputable def liftHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳)
    (f : R ⟶ p.obj x) : liftObj p x f ⟶ x :=
  (Classical.choose (existsUnique_lift (p := p) f)).2

/-- Definitional expansion of `IsDiscreteFibration.liftHom`. -/
lemma liftHom_def (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳) (f : R ⟶ p.obj x) :
    liftHom p x f = (Classical.choose (existsUnique_lift (p := p) f)).2 := rfl

/-- The chosen lifted morphism `liftHom p x f` lifts `f` along `p`. -/
instance instIsHomLiftLiftHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳)
    (f : R ⟶ p.obj x) : p.IsHomLift f (liftHom p x f) :=
  (Classical.choose_spec (existsUnique_lift (p := p) f)).1

/-- Lemma form of `instIsHomLiftLiftHom`: `liftHom p x f` lifts `f` along `p`. -/
lemma isHomLift_liftHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳)
    (f : R ⟶ p.obj x) : p.IsHomLift f (liftHom p x f) := inferInstance

/-- The chosen lifted domain object `liftObj p x f` lies strictly over `R`. -/
@[simp, grind =]
lemma liftObj_proj (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳) (f : R ⟶ p.obj x) :
    p.obj (liftObj p x f) = R :=
  IsHomLift.domain_eq p f (liftHom p x f)

/-- Image of the chosen lifted morphism `liftHom p x f` under `p`. -/
@[simp, grind =]
lemma map_liftHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} (x : 𝒳) (f : R ⟶ p.obj x) :
    p.map (liftHom p x f) = eqToHom (liftObj_proj p x f) ≫ f := by
  simpa using IsHomLift.fac' p f (liftHom p x f)

/-- Any morphism `φ : y ⟶ x` lifting `f : R ⟶ p.obj x` has domain equal to `liftObj p x f`. -/
lemma eq_liftObj_of_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} {y x : 𝒳}
    (f : R ⟶ p.obj x) (φ : y ⟶ x) [hφ : p.IsHomLift f φ] : y = liftObj p x f :=
  congrArg Sigma.fst ((Classical.choose_spec (existsUnique_lift (p := p) f)).2 ⟨y, φ⟩ hφ)

/-- Any morphism `φ : y ⟶ x` lifting `f : R ⟶ p.obj x` equals `liftHom p x f` up to `eqToHom`. -/
lemma eq_liftHom_of_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} {y x : 𝒳}
    (f : R ⟶ p.obj x) (φ : y ⟶ x) [hφ : p.IsHomLift f φ] :
    φ = eqToHom (eq_liftObj_of_isHomLift p f φ) ≫ liftHom p x f :=
  (sigma_hom_eq_iff.mp ((Classical.choose_spec (existsUnique_lift (p := p) f)).2 ⟨y, φ⟩ hφ)).2

/-- Two morphisms into `x` lifting the same base morphism `f : R ⟶ S` have equal domains. -/
lemma domain_eq_of_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R S : 𝒮} {y₁ y₂ x : 𝒳}
    (f : R ⟶ S) (φ₁ : y₁ ⟶ x) (φ₂ : y₂ ⟶ x) [p.IsHomLift f φ₁] [p.IsHomLift f φ₂] :
    y₁ = y₂ := by
  have hx : p.obj x = S := IsHomLift.codomain_eq p f φ₁
  subst hx
  exact (eq_liftObj_of_isHomLift p f φ₁).trans (eq_liftObj_of_isHomLift p f φ₂).symm

/-- Two morphisms into `x` lifting the same base morphism `f : R ⟶ S` agree up to `eqToHom`. -/
lemma hom_eq_of_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R S : 𝒮} {y₁ y₂ x : 𝒳}
    (f : R ⟶ S) (φ₁ : y₁ ⟶ x) (φ₂ : y₂ ⟶ x) [p.IsHomLift f φ₁] [p.IsHomLift f φ₂] :
    φ₁ = eqToHom (domain_eq_of_isHomLift p f φ₁ φ₂) ≫ φ₂ := by
  have hx : p.obj x = S := IsHomLift.codomain_eq p f φ₁
  subst hx
  have h1 := eq_liftHom_of_isHomLift p f φ₁
  have h2 := eq_liftHom_of_isHomLift p f φ₂
  have hy := domain_eq_of_isHomLift p f φ₁ φ₂
  subst hy
  simp only [eqToHom_refl, Category.id_comp]
  exact h1.trans h2.symm

/-- Two parallel morphisms `φ₁ φ₂ : y ⟶ x` lifting the same base morphism `f` are equal. -/
lemma hom_ext_of_isHomLift (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R S : 𝒮} {y x : 𝒳}
    (f : R ⟶ S) (φ₁ φ₂ : y ⟶ x) [p.IsHomLift f φ₁] [p.IsHomLift f φ₂] : φ₁ = φ₂ := by
  simpa using hom_eq_of_isHomLift p f φ₁ φ₂

/-- Lifting the identity morphism `𝟙 (p.obj x)` along a discrete fibration returns `x`. -/
@[simp, grind =]
lemma liftObj_id (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] (x : 𝒳) :
    liftObj p x (𝟙 (p.obj x)) = x :=
  (eq_liftObj_of_isHomLift p (𝟙 (p.obj x)) (𝟙 x)).symm

/-- Lifting the identity morphism `𝟙 (p.obj x)` yields `eqToHom (liftObj_id p x)`. -/
lemma liftHom_id (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] (x : 𝒳) :
    liftHom p x (𝟙 (p.obj x)) = eqToHom (liftObj_id p x) := by
  have h := eq_liftHom_of_isHomLift p (𝟙 (p.obj x)) (𝟙 x)
  rw [← cancel_epi (eqToHom (liftObj_id p x).symm)]
  simpa using h.symm

/-- Contravariant functoriality of `liftObj`: lifting a composite `f ≫ g` agrees with lifting `f`
into `liftObj p x g` along `liftObj_proj p x g`. -/
theorem liftObj_comp (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R S : 𝒮} (x : 𝒳)
    (f : R ⟶ S) (g : S ⟶ p.obj x) :
    liftObj p x (f ≫ g) =
      liftObj p (liftObj p x g) (f ≫ eqToHom (liftObj_proj p x g).symm) := by
  let f' : R ⟶ p.obj (liftObj p x g) := f ≫ eqToHom (liftObj_proj p x g).symm
  have : p.IsHomLift f (liftHom p (liftObj p x g) f') := by
    have : p.IsHomLift (f' ≫ eqToHom (liftObj_proj p x g)) (liftHom p (liftObj p x g) f') :=
      inferInstance
    simpa [f'] using this
  exact (eq_liftObj_of_isHomLift p (f ≫ g)
    (liftHom p (liftObj p x g) f' ≫ liftHom p x g)).symm

/-- Every discrete fibration is a faithful functor. -/
theorem faithful (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] : p.Faithful where
  map_injective {_ _} φ₁ φ₂ h := by
    have : p.IsHomLift (p.map φ₁) φ₂ := by rw [h]; infer_instance
    exact hom_ext_of_isHomLift p (p.map φ₁) φ₁ φ₂

/-- Faithfulness instance for a discrete fibration. -/
instance instFaithful (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] : p.Faithful := faithful p

/-- In a discrete fibration, every vertical morphism (lifting an identity in the base) has equal
domain and codomain and equals `eqToHom`. -/
theorem vertical_eq_eqToHom (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R : 𝒮} {x y : 𝒳} (φ : x ⟶ y)
    [p.IsHomLift (𝟙 R) φ] : ∃ h : x = y, φ = eqToHom h := by
  have hy : p.obj y = R := IsHomLift.codomain_eq p (𝟙 R) φ
  have : p.IsHomLift (𝟙 R) (𝟙 y) := IsHomLift.id hy
  refine ⟨domain_eq_of_isHomLift p (𝟙 R) φ (𝟙 y), ?_⟩
  simpa using hom_eq_of_isHomLift p (𝟙 R) φ (𝟙 y)

/-- Every morphism in a fiber `Fiber p S` of a discrete fibration is an isomorphism. -/
theorem fiber_isIso {p : 𝒳 ⥤ 𝒮} [p.IsDiscreteFibration] {S : 𝒮} {a b : Fiber p S}
    (φ : a ⟶ b) : IsIso φ := by
  obtain ⟨h, hφ⟩ := vertical_eq_eqToHom p (R := S) (Fiber.fiberInclusion.map φ)
  have : IsIso (Fiber.fiberInclusion.map φ) := by rw [hφ]; infer_instance
  exact isIso_of_reflects_iso _ (Fiber.fiberInclusion : Fiber p S ⥤ 𝒳)

/-- Every morphism in a fiber `Fiber p S` of a discrete fibration has equal endpoints and equals
`eqToHom`. -/
theorem fiber_hom_eq_eqToHom {p : 𝒳 ⥤ 𝒮} [p.IsDiscreteFibration] {S : 𝒮} {a b : Fiber p S}
    (φ : a ⟶ b) : ∃ h : a = b, φ = eqToHom h := by
  obtain ⟨h₁, hφ⟩ := vertical_eq_eqToHom p (R := S) (Fiber.fiberInclusion.map φ)
  have hab : a = b := Fiber.fiberInclusion_obj_inj h₁
  subst hab
  exact ⟨rfl, Fiber.hom_ext (by simpa using hφ)⟩

/-- Every morphism in the total category of a discrete fibration is strongly cartesian. -/
theorem isStronglyCartesian (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R S : 𝒮} (f : R ⟶ S)
    {a b : 𝒳} (φ : a ⟶ b) [p.IsHomLift f φ] : p.IsStronglyCartesian f φ where
  universal_property' {a'} g φ' _ := by
    have ha : p.obj a = R := IsHomLift.domain_eq p f φ
    let g' : p.obj a' ⟶ p.obj a := g ≫ eqToHom ha.symm
    let ψ : liftObj p a g' ⟶ a := liftHom p a g'
    have : p.IsHomLift g ψ := by
      have : p.IsHomLift (g' ≫ eqToHom ha) ψ := inferInstance
      simpa [g'] using this
    have hy : a' = liftObj p a g' := domain_eq_of_isHomLift p (g ≫ f) φ' (ψ ≫ φ)
    refine ⟨eqToHom hy ≫ ψ, ⟨inferInstance, ?_⟩, fun χ ⟨_, _⟩ ↦ ?_⟩
    · rw [Category.assoc]
      exact (hom_eq_of_isHomLift p (g ≫ f) φ' (ψ ≫ φ)).symm
    · exact hom_ext_of_isHomLift p g χ (eqToHom hy ≫ ψ)

/-- Strong cartesianness instance for any lifted morphism along a discrete fibration. -/
instance instIsStronglyCartesian (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R S : 𝒮} (f : R ⟶ S)
    {a b : 𝒳} (φ : a ⟶ b) [p.IsHomLift f φ] : p.IsStronglyCartesian f φ :=
  isStronglyCartesian p f φ

/-- Every morphism in the total category of a discrete fibration is cartesian. -/
theorem isCartesian (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {R S : 𝒮} (f : R ⟶ S)
    {a b : 𝒳} (φ : a ⟶ b) [p.IsHomLift f φ] : p.IsCartesian f φ := inferInstance

/-- Every discrete fibration reflects isomorphisms. -/
theorem isIso_of_map_isIso (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] {a b : 𝒳} (φ : a ⟶ b)
    [IsIso (p.map φ)] : IsIso φ :=
  IsStronglyCartesian.isIso_of_base_isIso p (p.map φ) φ

/-- Isomorphism-reflection instance for a discrete fibration. -/
instance instReflectsIsomorphisms (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] :
    p.ReflectsIsomorphisms where
  reflects φ _ := isIso_of_map_isIso p φ

/-- Every discrete fibration is a Grothendieck fibration (`Functor.IsFibered`). -/
theorem isFibered (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] : p.IsFibered :=
  IsFibered.of_exists_isStronglyCartesian fun a _ f ↦
    ⟨liftObj p a f, liftHom p a f, inferInstance⟩

/-- Grothendieck fibration instance for a discrete fibration. -/
instance instIsFibered (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] : p.IsFibered := isFibered p

/-- Every discrete fibration is a prefibered functor (`Functor.IsPreFibered`). -/
theorem isPreFibered (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] : p.IsPreFibered := inferInstance

end IsDiscreteFibration

/-- A prefibered functor whose vertical morphisms are all `eqToHom` is a discrete fibration. -/
theorem isDiscreteFibration_of_isPreFibered_of_vertical_eq {p : 𝒳 ⥤ 𝒮} [p.IsPreFibered]
    (hvert : ∀ ⦃R : 𝒮⦄ ⦃x y : 𝒳⦄ (φ : x ⟶ y), p.IsHomLift (𝟙 R) φ → ∃ h : x = y, φ = eqToHom h) :
    p.IsDiscreteFibration := by
  refine IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro x R f
    obtain ⟨y, φ, hφ⟩ := IsPreFibered.exists_isCartesian p rfl f
    exact ⟨y, φ, hφ.toIsHomLift⟩
  · intro x y₁ y₂ R f φ₁ φ₂ hφ₁ hφ₂
    obtain ⟨y, φ, hφ⟩ := IsPreFibered.exists_isCartesian p rfl f
    obtain ⟨hy₁, hχ₁⟩ := @hvert R _ _ (IsCartesian.map p f φ φ₁) inferInstance
    obtain ⟨hy₂, hχ₂⟩ := @hvert R _ _ (IsCartesian.map p f φ φ₂) inferInstance
    refine ⟨hy₁.trans hy₂.symm, ?_⟩
    have hf₁ : φ₁ = eqToHom hy₁ ≫ φ := by
      rw [← IsCartesian.fac p f φ φ₁]
      exact congrArg (· ≫ φ) hχ₁
    have hf₂ : φ₂ = eqToHom hy₂ ≫ φ := by
      rw [← IsCartesian.fac p f φ φ₂]
      exact congrArg (· ≫ φ) hχ₂
    subst hy₁ hy₂
    simpa using hf₁.trans hf₂.symm

/-- A functor `p : 𝒳 ⥤ 𝒮` is a discrete fibration if and only if it is a Grothendieck fibration
(`p.IsFibered`) and every vertical morphism in `𝒳` equals `eqToHom`. -/
theorem isDiscreteFibration_iff_isFibered_and_vertical_eq (p : 𝒳 ⥤ 𝒮) :
    p.IsDiscreteFibration ↔
      p.IsFibered ∧
        ∀ ⦃R : 𝒮⦄ ⦃x y : 𝒳⦄ (φ : x ⟶ y), p.IsHomLift (𝟙 R) φ → ∃ h : x = y, φ = eqToHom h where
  mp _ := ⟨inferInstance, fun R _ _ φ _ ↦ IsDiscreteFibration.vertical_eq_eqToHom p (R := R) φ⟩
  mpr := fun ⟨_, hvert⟩ ↦ isDiscreteFibration_of_isPreFibered_of_vertical_eq hvert

/-- A prefibered functor `p : 𝒳 ⥤ 𝒮` whose fiber categories `Fiber p S` are discrete (every
morphism in `Fiber p S` has equal endpoints and equals `eqToHom`) is a discrete fibration. -/
theorem isDiscreteFibration_of_isPreFibered_of_fiber_hom_eq {p : 𝒳 ⥤ 𝒮} [p.IsPreFibered]
    (hfib : ∀ (S : 𝒮) ⦃a b : Fiber p S⦄ (φ : a ⟶ b), ∃ h : a = b, φ = eqToHom h) :
    p.IsDiscreteFibration := by
  refine isDiscreteFibration_of_isPreFibered_of_vertical_eq fun {R _ _} φ _ ↦ ?_
  obtain ⟨h, hψ⟩ := hfib R (Fiber.homMk p R φ)
  refine ⟨congrArg Fiber.fiberInclusion.obj h, ?_⟩
  simpa [eqToHom_map] using congrArg Fiber.fiberInclusion.map hψ

/-- A functor `p : 𝒳 ⥤ 𝒮` is a discrete fibration if and only if it is prefibered
(`p.IsPreFibered`) and every fiber category `Fiber p S` is discrete (`∀ φ : a ⟶ b, ∃ h, φ =
eqToHom h`). -/
theorem isDiscreteFibration_iff_isPreFibered_and_fiber_hom_eq (p : 𝒳 ⥤ 𝒮) :
    p.IsDiscreteFibration ↔
      p.IsPreFibered ∧
        ∀ (S : 𝒮) ⦃a b : Fiber p S⦄ (φ : a ⟶ b), ∃ h : a = b, φ = eqToHom h where
  mp _ := ⟨inferInstance, fun _ _ _ φ ↦ IsDiscreteFibration.fiber_hom_eq_eqToHom φ⟩
  mpr := fun ⟨_, hfib⟩ ↦ isDiscreteFibration_of_isPreFibered_of_fiber_hom_eq hfib

variable (𝒮) in
/-- The identity functor on any category is a discrete fibration. -/
theorem IsDiscreteFibration.id : (𝟭 𝒮).IsDiscreteFibration := by
  refine IsDiscreteFibration.of_exists_unique (fun _ R f ↦ ⟨R, f, IsHomLift.of_fac _ f f rfl rfl
    (by simp)⟩) ?_
  intro x y₁ y₂ R f φ₁ φ₂ _ _
  have hy₁ : y₁ = R := IsHomLift.domain_eq (𝟭 𝒮) f φ₁
  have hy₂ : y₂ = R := IsHomLift.domain_eq (𝟭 𝒮) f φ₂
  subst hy₁ hy₂
  have e₁ : f = φ₁ := IsHomLift.eq_of_isHomLift (𝟭 𝒮) f φ₁
  have e₂ : f = φ₂ := IsHomLift.eq_of_isHomLift (𝟭 𝒮) f φ₂
  exact ⟨rfl, by simp [← e₁, ← e₂]⟩

variable (𝒮) in
/-- Discrete fibration instance for the identity functor `𝟭 𝒮`. -/
instance instIsDiscreteFibrationId : (𝟭 𝒮).IsDiscreteFibration := IsDiscreteFibration.id 𝒮

/-- Discrete fibrations are closed under composition of functors. -/
theorem IsDiscreteFibration.comp (p : 𝒳 ⥤ 𝒴) (q : 𝒴 ⥤ 𝒮)
    [p.IsDiscreteFibration] [q.IsDiscreteFibration] :
    (p ⋙ q).IsDiscreteFibration := by
  refine IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro x R f
    let ψ₀ : IsDiscreteFibration.liftObj q (p.obj x) f ⟶ p.obj x :=
      IsDiscreteFibration.liftHom q (p.obj x) f
    let φ₀ : IsDiscreteFibration.liftObj p x ψ₀ ⟶ x := IsDiscreteFibration.liftHom p x ψ₀
    have hz : (p ⋙ q).obj (IsDiscreteFibration.liftObj p x ψ₀) = R := by simp [ψ₀]
    refine ⟨IsDiscreteFibration.liftObj p x ψ₀, φ₀, IsHomLift.of_fac' (p ⋙ q) f φ₀ hz rfl ?_⟩
    simp [φ₀, ψ₀, eqToHom_map]
  · intro x z₁ z₂ R f φ₁ φ₂ _ _
    have hq₁ : q.IsHomLift f (p.map φ₁) :=
      IsHomLift.of_fac' q f (p.map φ₁) (IsHomLift.domain_eq (p ⋙ q) f φ₁)
        (IsHomLift.codomain_eq (p ⋙ q) f φ₁) (IsHomLift.fac' (p ⋙ q) f φ₁)
    have hq₂ : q.IsHomLift f (p.map φ₂) :=
      IsHomLift.of_fac' q f (p.map φ₂) (IsHomLift.domain_eq (p ⋙ q) f φ₂)
        (IsHomLift.codomain_eq (p ⋙ q) f φ₂) (IsHomLift.fac' (p ⋙ q) f φ₂)
    have hpz : p.obj z₁ = p.obj z₂ :=
      IsDiscreteFibration.domain_eq_of_isHomLift q f (p.map φ₁) (p.map φ₂)
    have hpmap : p.map φ₁ = eqToHom hpz ≫ p.map φ₂ :=
      IsDiscreteFibration.hom_eq_of_isHomLift q f (p.map φ₁) (p.map φ₂)
    have : p.IsHomLift (p.map φ₂) φ₁ :=
      IsHomLift.of_fac' p (p.map φ₂) φ₁ hpz rfl (by simpa using hpmap)
    exact ⟨IsDiscreteFibration.domain_eq_of_isHomLift p (p.map φ₂) φ₁ φ₂,
      IsDiscreteFibration.hom_eq_of_isHomLift p (p.map φ₂) φ₁ φ₂⟩

/-- Discrete fibration instance for a composite of discrete fibrations `p ⋙ q`. -/
instance instIsDiscreteFibrationComp (p : 𝒳 ⥤ 𝒴) (q : 𝒴 ⥤ 𝒮)
    [p.IsDiscreteFibration] [q.IsDiscreteFibration] :
    (p ⋙ q).IsDiscreteFibration :=
  IsDiscreteFibration.comp p q

end DiscreteFibration

section PullbackCat

variable {𝒮 𝒳 𝒴 𝒵 𝒯 𝒲 : Type*}
  [Category* 𝒮] [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒯] [Category* 𝒲]

/-- Strict categorical pullback of a functor `p : 𝒳 ⥤ 𝒮` along `F : 𝒯 ⥤ 𝒮`, whose objects are
triples `(fst, snd, eq)` with `p.obj fst = F.obj snd`. -/
@[ext]
structure PullbackCat (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮) where
  /-- First object component in `𝒳`. -/
  fst : 𝒳
  /-- Second object component in `𝒯`. -/
  snd : 𝒯
  /-- Strict equality `p.obj fst = F.obj snd` in `𝒮`. -/
  eq : p.obj fst = F.obj snd

namespace PullbackCat

variable {p : 𝒳 ⥤ 𝒮} {F : 𝒯 ⥤ 𝒮}

/-- Morphisms in `PullbackCat p F`: pairs `(fst, snd)` where `fst` lifts `F.map snd` along `p`. -/
@[ext]
structure Hom (a b : PullbackCat p F) where
  /-- First morphism component in `𝒳`. -/
  fst : a.fst ⟶ b.fst
  /-- Second morphism component in `𝒯`. -/
  snd : a.snd ⟶ b.snd
  /-- Hom-lift compatibility `p.IsHomLift (F.map snd) fst`. -/
  lift : p.IsHomLift (F.map snd) fst := by infer_instance

attribute [instance] Hom.lift

/-- Category structure on `PullbackCat p F`. -/
@[simps! id_fst id_snd comp_fst comp_snd]
instance instCategory : Category (PullbackCat p F) where
  Hom := Hom
  id a := ⟨𝟙 a.fst, 𝟙 a.snd, by rw [F.map_id]; exact IsHomLift.id a.eq⟩
  comp φ ψ := ⟨φ.fst ≫ ψ.fst, φ.snd ≫ ψ.snd, by rw [F.map_comp]; infer_instance⟩

/-- Extensionality for morphisms in `PullbackCat p F` via their two components. -/
@[ext]
lemma hom_ext {a b : PullbackCat p F} {φ ψ : a ⟶ b}
    (h₁ : φ.fst = ψ.fst) (h₂ : φ.snd = ψ.snd) : φ = ψ := Hom.ext h₁ h₂

/-- First component of `eqToHom` in `PullbackCat p F`. -/
lemma eqToHom_fst {a b : PullbackCat p F} (h : a = b) :
    (eqToHom h).fst = eqToHom (congrArg PullbackCat.fst h) := by subst h; rfl

/-- Second component of `eqToHom` in `PullbackCat p F`. -/
lemma eqToHom_snd {a b : PullbackCat p F} (h : a = b) :
    (eqToHom h).snd = eqToHom (congrArg PullbackCat.snd h) := by subst h; rfl

variable (p F) in
/-- First projection functor `PullbackCat p F ⥤ 𝒳`. -/
@[simps]
def fstFunctor : PullbackCat p F ⥤ 𝒳 where
  obj a := a.fst
  map φ := φ.fst

variable (p F) in
/-- Definitional expansion of `PullbackCat.fstFunctor`. -/
lemma fstFunctor_def : fstFunctor p F = { obj := fun a ↦ a.fst, map := fun φ ↦ φ.fst } := rfl

variable (p F) in
/-- Second projection functor `PullbackCat p F ⥤ 𝒯`. -/
@[simps]
def sndFunctor : PullbackCat p F ⥤ 𝒯 where
  obj a := a.snd
  map φ := φ.snd

variable (p F) in
/-- Definitional expansion of `PullbackCat.sndFunctor`. -/
lemma sndFunctor_def : sndFunctor p F = { obj := fun a ↦ a.snd, map := fun φ ↦ φ.snd } := rfl

variable (p F) in
/-- Strict commutativity `fstFunctor p F ⋙ p = sndFunctor p F ⋙ F` of the pullback square. -/
theorem fstFunctor_comp_eq_sndFunctor_comp :
    fstFunctor p F ⋙ p = sndFunctor p F ⋙ F :=
  Functor.ext (fun a ↦ a.eq) (fun _ _ φ ↦ IsHomLift.fac' p (F.map φ.snd) φ.fst)

/-- Universal lift of functors `G : 𝒲 ⥤ 𝒳` and `H : 𝒲 ⥤ 𝒯` satisfying `G ⋙ p = H ⋙ F`
into `PullbackCat p F`. -/
@[simps]
def lift {G : 𝒲 ⥤ 𝒳} {H : 𝒲 ⥤ 𝒯} (h : G ⋙ p = H ⋙ F) : 𝒲 ⥤ PullbackCat p F where
  obj w := ⟨G.obj w, H.obj w, Functor.congr_obj h w⟩
  map φ := ⟨G.map φ, H.map φ, IsHomLift.of_commsq _ _ _
    (Functor.congr_obj h _) (Functor.congr_obj h _)
    (by simpa using (eqToIso h).hom.naturality φ)⟩

/-- Definitional expansion of `PullbackCat.lift`. -/
lemma lift_def {G : 𝒲 ⥤ 𝒳} {H : 𝒲 ⥤ 𝒯} (h : G ⋙ p = H ⋙ F) :
    lift h =
      { obj := fun w ↦ ⟨G.obj w, H.obj w, Functor.congr_obj h w⟩
        map := fun φ ↦ ⟨G.map φ, H.map φ, IsHomLift.of_commsq _ _ _
          (Functor.congr_obj h _) (Functor.congr_obj h _)
          (by simpa using (eqToIso h).hom.naturality φ)⟩ } := rfl

/-- Composing `PullbackCat.lift h` with `fstFunctor p F` recovers `G`. -/
@[simp, grind =]
lemma lift_comp_fstFunctor {G : 𝒲 ⥤ 𝒳} {H : 𝒲 ⥤ 𝒯} (h : G ⋙ p = H ⋙ F) :
    lift h ⋙ fstFunctor p F = G := rfl

/-- Composing `PullbackCat.lift h` with `sndFunctor p F` recovers `H`. -/
@[simp, grind =]
lemma lift_comp_sndFunctor {G : 𝒲 ⥤ 𝒳} {H : 𝒲 ⥤ 𝒯} (h : G ⋙ p = H ⋙ F) :
    lift h ⋙ sndFunctor p F = H := rfl

/-- Two functors into `PullbackCat p F` are equal if their compositions with `fstFunctor p F` and
`sndFunctor p F` are equal. -/
theorem functor_ext {L₁ L₂ : 𝒲 ⥤ PullbackCat p F}
    (h₁ : L₁ ⋙ fstFunctor p F = L₂ ⋙ fstFunctor p F)
    (h₂ : L₁ ⋙ sndFunctor p F = L₂ ⋙ sndFunctor p F) : L₁ = L₂ := by
  have hobj : ∀ w, L₁.obj w = L₂.obj w := fun w ↦
    PullbackCat.ext (Functor.congr_obj h₁ w) (Functor.congr_obj h₂ w)
  refine Functor.ext hobj (fun w₁ w₂ u ↦ ?_)
  have e₁ : (L₁.map u).fst =
      eqToHom (congrArg PullbackCat.fst (hobj w₁)) ≫ (L₂.map u).fst ≫
        eqToHom (congrArg PullbackCat.fst (hobj w₂).symm) := Functor.congr_hom h₁ u
  have e₂ : (L₁.map u).snd =
      eqToHom (congrArg PullbackCat.snd (hobj w₁)) ≫ (L₂.map u).snd ≫
        eqToHom (congrArg PullbackCat.snd (hobj w₂).symm) := Functor.congr_hom h₂ u
  exact hom_ext (by simpa [eqToHom_fst] using e₁) (by simpa [eqToHom_snd] using e₂)

variable (p F 𝒲) in
/-- Equivalence between functors `𝒲 ⥤ PullbackCat p F` and pairs `(G, H)` of functors `G : 𝒲 ⥤ 𝒳`
and `H : 𝒲 ⥤ 𝒯` satisfying `G ⋙ p = H ⋙ F`. -/
@[simps]
def functorEquiv :
    (𝒲 ⥤ PullbackCat p F) ≃ { GH : (𝒲 ⥤ 𝒳) × (𝒲 ⥤ 𝒯) // GH.1 ⋙ p = GH.2 ⋙ F } where
  toFun L := ⟨(L ⋙ fstFunctor p F, L ⋙ sndFunctor p F), by
    rw [Functor.assoc, fstFunctor_comp_eq_sndFunctor_comp, ← Functor.assoc]⟩
  invFun GH := lift GH.property
  left_inv L := functor_ext rfl rfl
  right_inv GH := Subtype.ext (Prod.ext rfl rfl)

variable (p F 𝒲) in
/-- Definitional expansion of `PullbackCat.functorEquiv`. -/
lemma functorEquiv_def :
    functorEquiv 𝒲 p F =
      { toFun := fun L ↦ ⟨(L ⋙ fstFunctor p F, L ⋙ sndFunctor p F), by
          rw [Functor.assoc, fstFunctor_comp_eq_sndFunctor_comp, ← Functor.assoc]⟩
        invFun := fun GH ↦ lift GH.property
        left_inv := fun _ ↦ functor_ext rfl rfl
        right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl rfl) } := rfl

/-- Functoriality of `PullbackCat` along strict commuting squares over `𝒮`. -/
@[simps!]
def map {p' : 𝒴 ⥤ 𝒮} {F' : 𝒲 ⥤ 𝒮} (K : 𝒳 ⥤ 𝒴) (L : 𝒯 ⥤ 𝒲)
    (hK : K ⋙ p' = p) (hL : L ⋙ F' = F) : PullbackCat p F ⥤ PullbackCat p' F' :=
  lift (G := fstFunctor p F ⋙ K) (H := sndFunctor p F ⋙ L) (by
    rw [Functor.assoc, hK, Functor.assoc, hL, fstFunctor_comp_eq_sndFunctor_comp])

/-- Definitional expansion of `PullbackCat.map`. -/
lemma map_def {p' : 𝒴 ⥤ 𝒮} {F' : 𝒲 ⥤ 𝒮} (K : 𝒳 ⥤ 𝒴) (L : 𝒯 ⥤ 𝒲)
    (hK : K ⋙ p' = p) (hL : L ⋙ F' = F) :
    map K L hK hL =
      lift (G := fstFunctor p F ⋙ K) (H := sndFunctor p F ⋙ L) (by
        rw [Functor.assoc, hK, Functor.assoc, hL, fstFunctor_comp_eq_sndFunctor_comp]) := rfl

end PullbackCat

/-- Discrete fibrations are stable under strict pullback: if `p : 𝒳 ⥤ 𝒮` is a discrete fibration,
then `PullbackCat.sndFunctor p F : PullbackCat p F ⥤ 𝒯` is a discrete fibration for any
`F : 𝒯 ⥤ 𝒮`. -/
theorem IsDiscreteFibration.pullback_snd (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsDiscreteFibration := by
  refine IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro a T u
    let f : F.obj T ⟶ p.obj a.fst := F.map u ≫ eqToHom a.eq.symm
    let φ : IsDiscreteFibration.liftObj p a.fst f ⟶ a.fst :=
      IsDiscreteFibration.liftHom p a.fst f
    have hy : p.obj (IsDiscreteFibration.liftObj p a.fst f) = F.obj T :=
      IsDiscreteFibration.liftObj_proj p a.fst f
    have hφ : p.IsHomLift (F.map u) φ :=
      IsHomLift.of_fac' p (F.map u) φ hy a.eq (by simp [φ, f])
    let ψ : (⟨IsDiscreteFibration.liftObj p a.fst f, T, hy⟩ : PullbackCat p F) ⟶ a := ⟨φ, u, hφ⟩
    exact ⟨_, ψ, IsHomLift.map (p := PullbackCat.sndFunctor p F) ψ⟩
  · intro ⟨xa, ta, ha⟩ ⟨y₁, t₁, hy₁⟩ ⟨y₂, t₂, hy₂⟩ T u ψ₁ ψ₂ _ _
    have ht₁ : t₁ = T := IsHomLift.domain_eq (PullbackCat.sndFunctor p F) u ψ₁
    have ht₂ : t₂ = T := IsHomLift.domain_eq (PullbackCat.sndFunctor p F) u ψ₂
    subst ht₁ ht₂
    have hu₁ : ψ₁.snd = u := by
      have h : ψ₁.snd = eqToHom rfl ≫ u ≫ eqToHom rfl :=
        IsHomLift.fac' (PullbackCat.sndFunctor p F) u ψ₁
      simpa using h
    have hu₂ : ψ₂.snd = u := by
      have h : ψ₂.snd = eqToHom rfl ≫ u ≫ eqToHom rfl :=
        IsHomLift.fac' (PullbackCat.sndFunctor p F) u ψ₂
      simpa using h
    have h_eq_snd : ψ₂.snd = ψ₁.snd := hu₂.trans hu₁.symm
    have : p.IsHomLift (F.map ψ₁.snd) ψ₂.fst := by
      have h := ψ₂.lift
      rwa [h_eq_snd] at h
    have hy_eq : y₁ = y₂ :=
      IsDiscreteFibration.domain_eq_of_isHomLift p (F.map ψ₁.snd) ψ₁.fst ψ₂.fst
    have hφ_eq : ψ₁.fst = eqToHom hy_eq ≫ ψ₂.fst :=
      IsDiscreteFibration.hom_eq_of_isHomLift p (F.map ψ₁.snd) ψ₁.fst ψ₂.fst
    subst hy_eq
    exact ⟨rfl, PullbackCat.hom_ext (by simpa using hφ_eq) (by simpa using h_eq_snd.symm)⟩

/-- Discrete fibration instance for `PullbackCat.sndFunctor p F` when `p` is a discrete
fibration. -/
instance instIsDiscreteFibrationPullbackSnd (p : 𝒳 ⥤ 𝒮) [p.IsDiscreteFibration] (F : 𝒯 ⥤ 𝒮) :
    (PullbackCat.sndFunctor p F).IsDiscreteFibration :=
  IsDiscreteFibration.pullback_snd p F

/-- Symmetric pullback stability: if `F : 𝒯 ⥤ 𝒮` is a discrete fibration, then
`PullbackCat.fstFunctor p F : PullbackCat p F ⥤ 𝒳` is a discrete fibration for any `p : 𝒳 ⥤ 𝒮`. -/
theorem IsDiscreteFibration.pullback_fst (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮) [F.IsDiscreteFibration] :
    (PullbackCat.fstFunctor p F).IsDiscreteFibration := by
  refine IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro a X (φ : X ⟶ a.fst)
    let f : p.obj X ⟶ F.obj a.snd := p.map φ ≫ eqToHom a.eq
    let u : IsDiscreteFibration.liftObj F a.snd f ⟶ a.snd :=
      IsDiscreteFibration.liftHom F a.snd f
    have ht : p.obj X = F.obj (IsDiscreteFibration.liftObj F a.snd f) :=
      (IsDiscreteFibration.liftObj_proj F a.snd f).symm
    have hφ_lift : p.IsHomLift (F.map u) φ :=
      IsHomLift.of_fac' p (F.map u) φ ht a.eq (by
        rw [IsHomLift.fac' F f u]
        simp [f])
    let ψ : (⟨X, IsDiscreteFibration.liftObj F a.snd f, ht⟩ : PullbackCat p F) ⟶ a :=
      ⟨φ, u, hφ_lift⟩
    exact ⟨_, ψ, IsHomLift.map (p := PullbackCat.fstFunctor p F) ψ⟩
  · intro ⟨xa, ta, ha⟩ ⟨x₁, t₁, hx_eq₁⟩ ⟨x₂, t₂, hx_eq₂⟩ X φ ψ₁ ψ₂ _ _
    have hx₁ : x₁ = X := IsHomLift.domain_eq (PullbackCat.fstFunctor p F) φ ψ₁
    have hx₂ : x₂ = X := IsHomLift.domain_eq (PullbackCat.fstFunctor p F) φ ψ₂
    subst hx₁ hx₂
    have hφ₁ : ψ₁.fst = φ := by
      have h : ψ₁.fst = eqToHom rfl ≫ φ ≫ eqToHom rfl :=
        IsHomLift.fac' (PullbackCat.fstFunctor p F) φ ψ₁
      simpa using h
    have hφ₂ : ψ₂.fst = φ := by
      have h : ψ₂.fst = eqToHom rfl ≫ φ ≫ eqToHom rfl :=
        IsHomLift.fac' (PullbackCat.fstFunctor p F) φ ψ₂
      simpa using h
    have h_eq_fst : ψ₂.fst = ψ₁.fst := hφ₂.trans hφ₁.symm
    let f : _ ⟶ F.obj ta := p.map ψ₁.fst ≫ eqToHom ha
    have : F.IsHomLift f ψ₁.snd :=
      IsHomLift.of_fac F f ψ₁.snd hx_eq₁.symm rfl (by
        dsimp only [f]
        rw [IsHomLift.fac' p (F.map ψ₁.snd) ψ₁.fst]
        simp [Category.assoc])
    have : F.IsHomLift f ψ₂.snd :=
      IsHomLift.of_fac F f ψ₂.snd hx_eq₂.symm rfl (by
        dsimp only [f]
        rw [← congrArg p.map h_eq_fst, IsHomLift.fac' p (F.map ψ₂.snd) ψ₂.fst]
        simp [Category.assoc])
    have ht_eq : t₁ = t₂ := IsDiscreteFibration.domain_eq_of_isHomLift F f ψ₁.snd ψ₂.snd
    have hu_eq : ψ₁.snd = eqToHom ht_eq ≫ ψ₂.snd :=
      IsDiscreteFibration.hom_eq_of_isHomLift F f ψ₁.snd ψ₂.snd
    subst ht_eq
    exact ⟨rfl, PullbackCat.hom_ext (by simpa using h_eq_fst.symm) (by simpa using hu_eq)⟩

/-- Discrete fibration instance for `PullbackCat.fstFunctor p F` when `F` is a discrete
fibration. -/
instance instIsDiscreteFibrationPullbackFst (p : 𝒳 ⥤ 𝒮) (F : 𝒯 ⥤ 𝒮) [F.IsDiscreteFibration] :
    (PullbackCat.fstFunctor p F).IsDiscreteFibration :=
  IsDiscreteFibration.pullback_fst p F

/-- Given projections `p : 𝒳 ⥤ 𝒮` and `q : 𝒴 ⥤ 𝒯`, a functor `F : 𝒳 ⥤ 𝒴` is cartesian (with
respect to `p` and `q`) if it maps every `p`-cartesian morphism in `𝒳` to a `q`-cartesian morphism
in `𝒴`. -/
def IsCartesianFunctor (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴) : Prop :=
  ∀ ⦃a b : 𝒳⦄ (φ : a ⟶ b), p.IsCartesian (p.map φ) φ → q.IsCartesian (q.map (F.map φ)) (F.map φ)

/-- Unfolded characterization of `IsCartesianFunctor p q F`. -/
@[grind =]
lemma isCartesianFunctor_iff (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴) :
    IsCartesianFunctor p q F ↔
      ∀ ⦃a b : 𝒳⦄ (φ : a ⟶ b),
        p.IsCartesian (p.map φ) φ → q.IsCartesian (q.map (F.map φ)) (F.map φ) := Iff.rfl

/-- The identity functor on `𝒳` is cartesian with respect to any functor `p : 𝒳 ⥤ 𝒮`. -/
theorem IsCartesianFunctor.id (p : 𝒳 ⥤ 𝒮) : IsCartesianFunctor p p (𝟭 𝒳) := fun _ _ _ hφ ↦ hφ

/-- Cartesian functors are closed under composition. -/
theorem IsCartesianFunctor.comp {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} {r : 𝒵 ⥤ 𝒲}
    {F : 𝒳 ⥤ 𝒴} {G : 𝒴 ⥤ 𝒵} (hF : IsCartesianFunctor p q F) (hG : IsCartesianFunctor q r G) :
    IsCartesianFunctor p r (F ⋙ G) :=
  fun _ _ φ hφ ↦ hG (F.map φ) (hF φ hφ)

/-- Any functor into the total category of a discrete fibration is automatically cartesian. -/
theorem IsCartesianFunctor.of_isDiscreteFibration (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯)
    [q.IsDiscreteFibration] (F : 𝒳 ⥤ 𝒴) : IsCartesianFunctor p q F :=
  fun _ _ φ _ ↦ IsDiscreteFibration.isCartesian q (q.map (F.map φ)) (F.map φ)

/-- The morphism property of strongly `p`-cartesian morphisms on `𝒳` for `p : 𝒳 ⥤ 𝒮`. -/
def stronglyCartesianMorphismProperty (p : 𝒳 ⥤ 𝒮) : MorphismProperty 𝒳 :=
  fun _ _ φ ↦ p.IsStronglyCartesian (p.map φ) φ

/-- Definitional expansion of `stronglyCartesianMorphismProperty`. -/
lemma stronglyCartesianMorphismProperty_def (p : 𝒳 ⥤ 𝒮) :
    stronglyCartesianMorphismProperty p = fun _ _ φ ↦ p.IsStronglyCartesian (p.map φ) φ := rfl

/-- Characterization of `stronglyCartesianMorphismProperty p φ` as strong `p`-cartesianness. -/
@[simp, grind =]
lemma stronglyCartesianMorphismProperty_iff (p : 𝒳 ⥤ 𝒮) {a b : 𝒳} (φ : a ⟶ b) :
    stronglyCartesianMorphismProperty p φ ↔ p.IsStronglyCartesian (p.map φ) φ := Iff.rfl

/-- When `p` is a Grothendieck fibration (`p.IsFibered`), `stronglyCartesianMorphismProperty p`
coincides with `p.IsCartesian`. -/
lemma stronglyCartesianMorphismProperty_iff_isCartesian (p : 𝒳 ⥤ 𝒮) [p.IsFibered]
    {a b : 𝒳} (φ : a ⟶ b) :
    stronglyCartesianMorphismProperty p φ ↔ p.IsCartesian (p.map φ) φ :=
  ⟨fun h ↦ @IsStronglyCartesian.isCartesian_of_isStronglyCartesian _ _ _ _ p _ _ _ _ _ φ h,
    fun h ↦ @IsFibered.isStronglyCartesian_of_isCartesian _ _ _ _ p _ _ _ _ _ _ φ h⟩

/-- Strongly `p`-cartesian morphisms contain identities and are closed under composition. -/
instance instIsMultiplicativeStronglyCartesianMorphismProperty (p : 𝒳 ⥤ 𝒮) :
    (stronglyCartesianMorphismProperty p).IsMultiplicative where
  id_mem _ := by rw [stronglyCartesianMorphismProperty_iff, p.map_id]; infer_instance
  comp_mem φ ψ hφ hψ := by
    rw [stronglyCartesianMorphismProperty_iff] at hφ hψ ⊢
    rw [p.map_comp]
    infer_instance

/-- The wide subcategory `𝒳_cart` of strongly `p`-cartesian morphisms in `𝒳` for `p : 𝒳 ⥤ 𝒮`. -/
abbrev CartesianSubcat (p : 𝒳 ⥤ 𝒮) := WideSubcategory (stronglyCartesianMorphismProperty p)

namespace CartesianSubcat

/-- Every morphism in `CartesianSubcat p` is strongly `p`-cartesian. -/
instance instIsStronglyCartesianHom {p : 𝒳 ⥤ 𝒮} {x y : CartesianSubcat p} (φ : x ⟶ y) :
    p.IsStronglyCartesian (p.map φ.hom) φ.hom := φ.property

/-- Extensionality for morphisms in `CartesianSubcat p` via their underlying morphisms in `𝒳`. -/
@[ext]
lemma hom_ext {p : 𝒳 ⥤ 𝒮} {x y : CartesianSubcat p} {φ ψ : x ⟶ y} (h : φ.hom = ψ.hom) :
    φ = ψ := WideSubcategory.hom_ext _ h

/-- Constructor for morphisms of `CartesianSubcat p`. -/
@[simps]
def homMk {p : 𝒳 ⥤ 𝒮} {x y : CartesianSubcat p} (φ : x.obj ⟶ y.obj)
    [hφ : p.IsStronglyCartesian (p.map φ) φ] : x ⟶ y := ⟨φ, hφ⟩

/-- Definitional expansion of `CartesianSubcat.homMk`. -/
lemma homMk_def {p : 𝒳 ⥤ 𝒮} {x y : CartesianSubcat p} (φ : x.obj ⟶ y.obj)
    [hφ : p.IsStronglyCartesian (p.map φ) φ] : homMk φ = (⟨φ, hφ⟩ : x ⟶ y) := rfl

/-- Underlying morphism of `eqToHom` in `CartesianSubcat p`. -/
lemma eqToHom_hom {p : 𝒳 ⥤ 𝒮} {x y : CartesianSubcat p} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by subst h; rfl

/-- Faithful inclusion functor `CartesianSubcat p ⥤ 𝒳`. -/
abbrev inclusion (p : 𝒳 ⥤ 𝒮) : CartesianSubcat p ⥤ 𝒳 :=
  wideSubcategoryInclusion (stronglyCartesianMorphismProperty p)

/-- Restricted projection functor `CartesianSubcat p ⥤ 𝒮`. -/
@[simps!]
def proj (p : 𝒳 ⥤ 𝒮) : CartesianSubcat p ⥤ 𝒮 := inclusion p ⋙ p

/-- Definitional expansion of `CartesianSubcat.proj`. -/
lemma proj_def (p : 𝒳 ⥤ 𝒮) : proj p = inclusion p ⋙ p := rfl

/-- Functorial action on `CartesianSubcat` induced by a cartesian functor between fibered
categories. -/
@[simps]
def map {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} [p.IsFibered] [q.IsFibered]
    (F : 𝒳 ⥤ 𝒴) (hF : IsCartesianFunctor p q F) : CartesianSubcat p ⥤ CartesianSubcat q where
  obj x := ⟨F.obj x.obj⟩
  map φ := ⟨F.map φ.hom, (stronglyCartesianMorphismProperty_iff_isCartesian q (F.map φ.hom)).mpr
    (hF φ.hom ((stronglyCartesianMorphismProperty_iff_isCartesian p φ.hom).mp φ.property))⟩
  map_id x := hom_ext (F.map_id x.obj)
  map_comp φ ψ := hom_ext (F.map_comp φ.hom ψ.hom)

/-- Definitional expansion of `CartesianSubcat.map`. -/
lemma map_def {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} [p.IsFibered] [q.IsFibered]
    (F : 𝒳 ⥤ 𝒴) (hF : IsCartesianFunctor p q F) :
    map F hF =
      { obj := fun x ↦ ⟨F.obj x.obj⟩
        map := fun φ ↦ ⟨F.map φ.hom,
          (stronglyCartesianMorphismProperty_iff_isCartesian q (F.map φ.hom)).mpr
            (hF φ.hom ((stronglyCartesianMorphismProperty_iff_isCartesian p φ.hom).mp
              φ.property))⟩
        map_id := fun x ↦ hom_ext (F.map_id x.obj)
        map_comp := fun φ ψ ↦ hom_ext (F.map_comp φ.hom ψ.hom) } := rfl

/-- The restricted functor `CartesianSubcat.map F hF` commutes strictly with the subcategory
inclusions into `𝒳` and `𝒴`. -/
@[grind =]
lemma map_comp_inclusion {p : 𝒳 ⥤ 𝒮} {q : 𝒴 ⥤ 𝒯} [p.IsFibered] [q.IsFibered]
    (F : 𝒳 ⥤ 𝒴) (hF : IsCartesianFunctor p q F) :
    map F hF ⋙ inclusion q = inclusion p ⋙ F :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ φ ↦ by
    change F.map φ.hom = eqToHom rfl ≫ F.map φ.hom ≫ eqToHom rfl
    simp)

end CartesianSubcat

end PullbackCat

section DiscreteFibrationWitnesses

private lemma nontrivial_type0 : Nontrivial (Type 0) :=
  ⟨Bool, Empty, fun h ↦ by
    have hb : Nonempty Bool := ⟨true⟩
    rw [h] at hb
    exact hb.elim Empty.elim⟩

private lemma nontrivial_arrow_type0 : Nontrivial (Arrow (Type 0)) :=
  ⟨Arrow.mk (TypeCat.ofHom (id : Bool → Bool)),
    Arrow.mk (TypeCat.ofHom (id : Empty → Empty)), fun h ↦ by
      have hb : Nonempty Bool := ⟨true⟩
      have hl : Bool = Empty := congrArg Comma.left h
      rw [hl] at hb
      exact hb.elim Empty.elim⟩

private lemma isDiscreteFibration_discrete {α β : Type*} (q : Discrete α ⥤ Discrete β) :
    q.IsDiscreteFibration := by
  refine IsDiscreteFibration.of_exists_unique ?_ ?_
  · intro x R f
    obtain rfl : R = q.obj x := Discrete.ext (Discrete.eq_of_hom f)
    obtain rfl : f = 𝟙 (q.obj x) := Subsingleton.elim _ _
    exact ⟨x, 𝟙 x, IsHomLift.id rfl⟩
  · intro x y₁ y₂ _ _ φ₁ φ₂ _ _
    obtain rfl : y₁ = x := Discrete.ext (Discrete.eq_of_hom φ₁)
    obtain rfl : y₂ = y₁ := Discrete.ext (Discrete.eq_of_hom φ₂)
    exact ⟨rfl, by simp [Subsingleton.elim φ₁ φ₂]⟩

/-- Positive witness for `IsDiscreteFibration` on nontrivial categories with a genuinely
non-injective object map: pulling back `Discrete Bool ⥤ Discrete Unit` along the constant functor
`Type 0 ⥤ Discrete Unit` yields a discrete fibration `PullbackCat q F ⥤ Type 0` whose object map
identifies `⟨⟨true⟩, Bool, rfl⟩` and `⟨⟨false⟩, Bool, rfl⟩` over `Bool`. -/
theorem exists_nontrivial_isDiscreteFibration :
    ∃ (𝒮 𝒳 : Type 1) (_ : Nontrivial 𝒮) (_ : Nontrivial 𝒳) (_ : LargeCategory 𝒮)
      (_ : LargeCategory 𝒳) (p : 𝒳 ⥤ 𝒮),
      ¬ Function.Injective p.obj ∧ p.IsDiscreteFibration := by
  let q : Discrete Bool ⥤ Discrete Unit := (Functor.const (Discrete Bool)).obj ⟨()⟩
  have _ : q.IsDiscreteFibration := isDiscreteFibration_discrete q
  let F : Type 0 ⥤ Discrete Unit := (Functor.const (Type 0)).obj ⟨()⟩
  let x₁ : PullbackCat q F := ⟨⟨true⟩, Bool, rfl⟩
  let x₂ : PullbackCat q F := ⟨⟨false⟩, Bool, rfl⟩
  have hne : x₁ ≠ x₂ := fun h ↦ Bool.noConfusion (congrArg (Discrete.as ∘ PullbackCat.fst) h)
  have hX : Nontrivial (PullbackCat q F) := ⟨x₁, x₂, hne⟩
  exact ⟨Type 0, PullbackCat q F, nontrivial_type0, hX, inferInstance, inferInstance,
    PullbackCat.sndFunctor q F, ⟨fun hinj ↦ hne (hinj rfl), inferInstance⟩⟩

/-- Negative non-tautology witness for `IsDiscreteFibration`: the constant functor
`(Functor.const (Type 0)).obj Bool : Type 0 ⥤ Type 0` identifies `Bool.not` and `𝟙 Bool` and
hence is not a discrete fibration. -/
theorem exists_nontrivial_not_isDiscreteFibration :
    ∃ (𝒮 𝒳 : Type 1) (_ : Nontrivial 𝒮) (_ : Nontrivial 𝒳) (_ : LargeCategory 𝒮)
      (_ : LargeCategory 𝒳) (p : 𝒳 ⥤ 𝒮), ¬ p.IsDiscreteFibration := by
  let c : Type 0 ⥤ Type 0 := (Functor.const (Type 0)).obj Bool
  refine ⟨Type 0, Type 0, nontrivial_type0, nontrivial_type0, inferInstance, inferInstance, c,
    fun hc ↦ ?_⟩
  have hf := IsDiscreteFibration.faithful c
  let f₁ : Bool ⟶ Bool := TypeCat.ofHom Bool.not
  let f₂ : Bool ⟶ Bool := 𝟙 Bool
  have heq : f₁ = f₂ := hf.map_injective (rfl : c.map f₁ = c.map f₂)
  exact Bool.false_ne_true (congrArg (fun g : Bool ⟶ Bool ↦ g true) heq)

/-- Positive witness for `IsCartesianFunctor` on nontrivial categories: the codomain functor
`Arrow.rightFunc : Arrow (Type 0) ⥤ Type 0` into the discrete fibration `𝟭 (Type 0)` is a
cartesian functor. -/
theorem exists_nontrivial_isCartesianFunctor :
    ∃ (𝒳 𝒴 𝒮 𝒯 : Type 1) (_ : Nontrivial 𝒳) (_ : Nontrivial 𝒴) (_ : LargeCategory 𝒳)
      (_ : LargeCategory 𝒴) (_ : LargeCategory 𝒮) (_ : LargeCategory 𝒯)
      (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴), IsCartesianFunctor p q F := by
  let q : Arrow (Type 0) ⥤ Type 0 := Arrow.rightFunc
  exact ⟨Arrow (Type 0), Type 0, Type 0, Type 0, nontrivial_arrow_type0, nontrivial_type0,
    inferInstance, inferInstance, inferInstance, inferInstance, q, 𝟭 (Type 0), q,
    IsCartesianFunctor.of_isDiscreteFibration q (𝟭 (Type 0)) q⟩

/-- Negative non-tautology witness for `IsCartesianFunctor`: sending `X : Type 0` to the constant
map `fun _ : X ↦ true` (`X ⟶ Bool`) carries `Empty.elim : Empty ⟶ Bool` (which is cartesian for
`𝟭 (Type 0)`) to a morphism in `Arrow (Type 0)` over `𝟙 Bool` that is not
`Arrow.rightFunc`-cartesian. -/
theorem exists_nontrivial_not_isCartesianFunctor :
    ∃ (𝒳 𝒴 𝒮 𝒯 : Type 1) (_ : Nontrivial 𝒳) (_ : Nontrivial 𝒴) (_ : LargeCategory 𝒳)
      (_ : LargeCategory 𝒴) (_ : LargeCategory 𝒮) (_ : LargeCategory 𝒯)
      (p : 𝒳 ⥤ 𝒮) (q : 𝒴 ⥤ 𝒯) (F : 𝒳 ⥤ 𝒴), ¬ IsCartesianFunctor p q F := by
  let q : Arrow (Type 0) ⥤ Type 0 := Arrow.rightFunc
  let F : Type 0 ⥤ Arrow (Type 0) :=
    { obj := fun X ↦ Arrow.mk (TypeCat.ofHom (fun _ : X ↦ true))
      map := fun f ↦ Arrow.homMk f (𝟙 Bool) rfl
      map_id := fun _ ↦ by ext <;> rfl
      map_comp := fun _ _ ↦ by ext <;> simp }
  refine ⟨Type 0, Arrow (Type 0), Type 0, Type 0, nontrivial_type0, nontrivial_arrow_type0,
    inferInstance, inferInstance, inferInstance, inferInstance, 𝟭 (Type 0), q, F, fun hF ↦ ?_⟩
  let g : Empty ⟶ Bool := TypeCat.ofHom Empty.elim
  have hg_cart : (𝟭 (Type 0)).IsCartesian ((𝟭 (Type 0)).map g) g :=
    IsDiscreteFibration.isCartesian (𝟭 (Type 0)) ((𝟭 (Type 0)).map g) g
  have hFg_id : q.IsCartesian (𝟙 Bool) (F.map g) := hF g hg_cart
  have : q.IsHomLift (𝟙 Bool) (𝟙 (F.obj Bool)) := IsHomLift.id rfl
  let π : F.obj Bool ⟶ F.obj Empty := IsCartesian.map q (𝟙 Bool) (F.map g) (𝟙 (F.obj Bool))
  exact Empty.elim (π.left true)

end DiscreteFibrationWitnesses

end CategoryTheory.Functor
