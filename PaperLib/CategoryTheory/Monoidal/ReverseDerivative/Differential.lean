module

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.LeftAdditive

/-!
# Cartesian Differential Categories and Differential-Linear Morphisms

This module formalizes Cartesian differential categories following Blute, Cockett, and Seely (2009)
and Cockett et al. (2019), expressed in diagrammatic composition order `≫` over
`CategoryTheory.CartesianLeftAdditiveCategory`.

A `CartesianDifferentialCategory` equips each morphism `f : A ⟶ B` with a forward directional
derivative combinator `cartDeriv f : A ⊗ A ⟶ B` (intuitively `(x, v) ↦ D[f](x) · v`, linear in the
second argument `v`) satisfying axioms **CDC.1**–**CDC.7**: additivity in the differentiated map,
additivity in the direction argument, derivatives of identities and projections, compatibility with
pairing, the forward chain rule, linearity of the second derivative in the direction slot, and
symmetry of second derivatives.

We then define differential-linear morphisms `IsDiffLinear f` (`cartDeriv f = snd A A ≫ f`) and
establish their closure under identities, projections, zero, terminal maps, Cartesian injections,
addition, negation, subtraction, pairing, composition, Cartesian products, iterated powers, and
isomorphism inversion, as well as right-additivity `(g₁ + g₂) ≫ f = g₁ ≫ f + g₂ ≫ f` and
`0 ≫ f = 0`.

## Main declarations

* `CategoryTheory.CartesianDifferentialCategory`, `CategoryTheory.cartDeriv`: Cartesian differential
  category typeclass encoding **CDC.1**–**CDC.7** in diagrammatic order `≫`.
* `CategoryTheory.cartDeriv_toUnit`, `CategoryTheory.inlCart_cartDeriv`,
  `CategoryTheory.cartDeriv_neg`, `CategoryTheory.lift_neg_cartDeriv`,
  `CategoryTheory.cartDeriv_sub`, `CategoryTheory.lift_sub_cartDeriv`,
  `CategoryTheory.cartDeriv_const_zero`: consequences of **CDC.1**–**CDC.5** for terminal maps,
  constant maps, Cartesian injections, and additive inverses.
* `CategoryTheory.IsDiffLinear`: differential-linear morphisms `f : A ⟶ B` characterized by
  `cartDeriv f = snd A A ≫ f`.
* `CategoryTheory.IsDiffLinear.id`, `CategoryTheory.IsDiffLinear.fst`,
  `CategoryTheory.IsDiffLinear.snd`, `CategoryTheory.IsDiffLinear.zero`,
  `CategoryTheory.IsDiffLinear.toUnit`, `CategoryTheory.IsDiffLinear.inlCart`,
  `CategoryTheory.IsDiffLinear.inrCart`, `CategoryTheory.IsDiffLinear.add`,
  `CategoryTheory.IsDiffLinear.neg`, `CategoryTheory.IsDiffLinear.sub`,
  `CategoryTheory.IsDiffLinear.lift`, `CategoryTheory.IsDiffLinear.comp`,
  `CategoryTheory.IsDiffLinear.tensorHom`, `CategoryTheory.IsDiffLinear.homPow`,
  `CategoryTheory.IsDiffLinear.inv`: closure of differential-linear morphisms under categorical,
  Cartesian, additive, and inverse operations.
* `CategoryTheory.IsDiffLinear.zero_comp`, `CategoryTheory.IsDiffLinear.add_comp`,
  `CategoryTheory.IsDiffLinear.neg_comp`, `CategoryTheory.IsDiffLinear.sub_comp`: right-additivity
  of differential-linear morphisms.

## References

* Dan Shiebler, *Generalized Optimization: A First Step Towards Category Theoretic Learning
  Theory*, arXiv:2109.10262 (2021) (source licensed under CC BY 4.0).
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Cartesian differential categories (CDC.1--CDC.7) -/

/-- A *Cartesian differential category* is a Cartesian left-additive category `C` equipped with a
forward derivative combinator `cartDeriv : (A ⟶ B) → (A ⊗ A ⟶ B)` satisfying **CDC.1**–**CDC.7**
in diagrammatic composition order `≫` (with basepoint in the first slot and tangent direction in
the second slot). -/
class CartesianDifferentialCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [CartesianLeftAdditiveCategory C] where
  /-- The Cartesian forward derivative combinator `D[f] : A ⊗ A ⟶ B` of `f : A ⟶ B`. -/
  cartDeriv {A B : C} (f : A ⟶ B) : A ⊗ A ⟶ B
  /-- **CDC.1a**: Differentiation preserves morphism addition. -/
  cartDeriv_add : ∀ {A B : C} (f g : A ⟶ B),
    cartDeriv (f + g) = cartDeriv f + cartDeriv g
  /-- **CDC.1b**: The derivative of a zero morphism is zero. -/
  cartDeriv_zero : ∀ {A B : C}, cartDeriv (0 : A ⟶ B) = 0
  /-- **CDC.2a**: `cartDeriv f` is additive in its second (direction) argument. -/
  lift_add_cartDeriv : ∀ {X A B : C} (a b c : X ⟶ A) (f : A ⟶ B),
    lift a (b + c) ≫ cartDeriv f = lift a b ≫ cartDeriv f + lift a c ≫ cartDeriv f
  /-- **CDC.2b**: `cartDeriv f` vanishes when its second (direction) argument is zero. -/
  lift_zero_cartDeriv : ∀ {X A B : C} (a : X ⟶ A) (f : A ⟶ B),
    lift a 0 ≫ cartDeriv f = 0
  /-- **CDC.3a**: The derivative of the identity morphism is the second projection. -/
  cartDeriv_id : ∀ (A : C), cartDeriv (𝟙 A) = snd A A
  /-- **CDC.3b**: The derivative of the first projection selects the first direction component. -/
  cartDeriv_fst : ∀ (A B : C),
    cartDeriv (fst A B) = snd (A ⊗ B) (A ⊗ B) ≫ fst A B
  /-- **CDC.3c**: The derivative of the second projection selects the second direction component. -/
  cartDeriv_snd : ∀ (A B : C),
    cartDeriv (snd A B) = snd (A ⊗ B) (A ⊗ B) ≫ snd A B
  /-- **CDC.4**: Differentiation commutes with Cartesian pairing `lift`. -/
  cartDeriv_lift : ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D),
    cartDeriv (lift f g) = lift (cartDeriv f) (cartDeriv g)
  /-- **CDC.5**: Forward chain rule for composition `f ≫ g`. -/
  cartDeriv_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    cartDeriv (f ≫ g) = lift (fst A A ≫ f) (cartDeriv f) ≫ cartDeriv g
  /-- **CDC.6**: Linearity of `cartDeriv (cartDeriv f)` along pure second-order tangent vectors. -/
  cartDeriv_cartDeriv_zero : ∀ {X A B : C} (a b c : X ⟶ A) (f : A ⟶ B),
    lift (lift a b) (lift 0 c) ≫ cartDeriv (cartDeriv f) = lift a c ≫ cartDeriv f
  /-- **CDC.7**: Symmetry of second derivatives in the two tangent directions. -/
  cartDeriv_cartDeriv_symm : ∀ {X A B : C} (a b c d : X ⟶ A) (f : A ⟶ B),
    lift (lift a b) (lift c d) ≫ cartDeriv (cartDeriv f) =
      lift (lift a c) (lift b d) ≫ cartDeriv (cartDeriv f)

attribute [simp] CartesianDifferentialCategory.cartDeriv_add
attribute [simp] CartesianDifferentialCategory.cartDeriv_zero
attribute [reassoc, simp] CartesianDifferentialCategory.lift_add_cartDeriv
attribute [reassoc (attr := simp)] CartesianDifferentialCategory.lift_zero_cartDeriv
attribute [simp] CartesianDifferentialCategory.cartDeriv_id
attribute [simp] CartesianDifferentialCategory.cartDeriv_fst
attribute [simp] CartesianDifferentialCategory.cartDeriv_snd
attribute [simp] CartesianDifferentialCategory.cartDeriv_lift
attribute [reassoc (attr := simp)] CartesianDifferentialCategory.cartDeriv_cartDeriv_zero
attribute [reassoc] CartesianDifferentialCategory.cartDeriv_cartDeriv_symm

export CartesianDifferentialCategory (cartDeriv cartDeriv_add cartDeriv_zero
  lift_add_cartDeriv lift_add_cartDeriv_assoc lift_zero_cartDeriv lift_zero_cartDeriv_assoc
  cartDeriv_id cartDeriv_fst cartDeriv_snd cartDeriv_lift cartDeriv_comp
  cartDeriv_cartDeriv_zero cartDeriv_cartDeriv_zero_assoc
  cartDeriv_cartDeriv_symm cartDeriv_cartDeriv_symm_assoc)

section CartDerivBasic

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C]

/-- The derivative of the unique morphism `toUnit A : A ⟶ 𝟙_ C` vanishes. -/
@[simp]
theorem cartDeriv_toUnit (A : C) : cartDeriv (toUnit A) = 0 :=
  eq_zero_of_toUnit _

/-- Evaluating `cartDeriv f` along `inlCart A A = ⟨𝟙 A, 0⟩` vanishes. -/
@[reassoc (attr := simp)]
theorem inlCart_cartDeriv {A B : C} (f : A ⟶ B) :
    inlCart A A ≫ cartDeriv f = 0 := by
  rw [inlCart_def, lift_zero_cartDeriv]

/-- The derivative of any constant morphism `toUnit A ≫ c` factoring through `𝟙_ C` vanishes. -/
@[simp]
theorem cartDeriv_const_zero {A B : C} (c : 𝟙_ C ⟶ B) :
    cartDeriv (toUnit A ≫ c) = 0 := by
  rw [cartDeriv_comp, cartDeriv_toUnit, lift_zero_cartDeriv]

end CartDerivBasic

section CartDerivGroup

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianLeftAdditiveGroupCategory C]
  [CartesianDifferentialCategory C]

/-- Differentiation commutes with morphism negation. -/
@[simp]
theorem cartDeriv_neg {A B : C} (f : A ⟶ B) : cartDeriv (-f) = -cartDeriv f :=
  eq_neg_of_add_eq_zero_left (by rw [← cartDeriv_add, neg_add_cancel, cartDeriv_zero])

/-- `cartDeriv f` commutes with negation in its second (direction) argument. -/
@[reassoc, simp]
theorem lift_neg_cartDeriv {X A B : C} (a b : X ⟶ A) (f : A ⟶ B) :
    lift a (-b) ≫ cartDeriv f = -(lift a b ≫ cartDeriv f) :=
  eq_neg_of_add_eq_zero_left (by rw [← lift_add_cartDeriv, neg_add_cancel, lift_zero_cartDeriv])

/-- Differentiation distributes over morphism subtraction. -/
@[simp]
theorem cartDeriv_sub {A B : C} (f g : A ⟶ B) :
    cartDeriv (f - g) = cartDeriv f - cartDeriv g := by
  rw [sub_eq_add_neg, cartDeriv_add, cartDeriv_neg, ← sub_eq_add_neg]

/-- `cartDeriv f` distributes over subtraction in its second (direction) argument. -/
@[reassoc, simp]
theorem lift_sub_cartDeriv {X A B : C} (a b c : X ⟶ A) (f : A ⟶ B) :
    lift a (b - c) ≫ cartDeriv f = lift a b ≫ cartDeriv f - lift a c ≫ cartDeriv f := by
  rw [sub_eq_add_neg, lift_add_cartDeriv, lift_neg_cartDeriv, ← sub_eq_add_neg]

end CartDerivGroup

/-! ### 2. Differential-linear morphisms and closure properties -/

section IsDiffLinear

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianDifferentialCategory C]

/-- A morphism `f : A ⟶ B` in a Cartesian differential category is *differential-linear* if its
forward derivative ignores the basepoint and equals `snd A A ≫ f`. -/
@[expose]
def IsDiffLinear {A B : C} (f : A ⟶ B) : Prop :=
  cartDeriv f = snd A A ≫ f

/-- Definitional unfolding of `IsDiffLinear`. -/
theorem isDiffLinear_def {A B : C} (f : A ⟶ B) :
    IsDiffLinear f ↔ cartDeriv f = snd A A ≫ f := Iff.rfl

/-- Characterization of `IsDiffLinear f` via `cartDeriv f = snd A A ≫ f`. -/
@[grind =]
theorem isDiffLinear_iff {A B : C} (f : A ⟶ B) :
    IsDiffLinear f ↔ cartDeriv f = snd A A ≫ f := Iff.rfl

/-- Rewriting `cartDeriv f` for a differential-linear morphism `f`. -/
theorem cartDeriv_eq_of_isDiffLinear {A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    cartDeriv f = snd A A ≫ f := hf

namespace IsDiffLinear

/-- Dot-notation projection extracting `cartDeriv f = snd A A ≫ f` from `hf : IsDiffLinear f`. -/
theorem cartDeriv_eq {A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    cartDeriv f = snd A A ≫ f := hf

/-- Identity morphisms are differential-linear. -/
@[simp]
theorem id (A : C) : IsDiffLinear (𝟙 A) := by
  simp [isDiffLinear_iff]

/-- First Cartesian projections are differential-linear. -/
@[simp]
theorem fst (A B : C) : IsDiffLinear (CartesianMonoidalCategory.fst A B) := by
  simp [isDiffLinear_iff]

/-- Second Cartesian projections are differential-linear. -/
@[simp]
theorem snd (A B : C) : IsDiffLinear (CartesianMonoidalCategory.snd A B) := by
  simp [isDiffLinear_iff]

/-- Zero morphisms are differential-linear. -/
@[simp]
theorem zero (A B : C) : IsDiffLinear (0 : A ⟶ B) := by
  simp [isDiffLinear_iff]

/-- Terminal projections `toUnit A` are differential-linear. -/
@[simp]
theorem toUnit (A : C) : IsDiffLinear (CartesianMonoidalCategory.toUnit A) := by
  rw [isDiffLinear_iff, cartDeriv_toUnit, eq_zero_of_toUnit (CartesianMonoidalCategory.snd A A ≫ _)]

/-- First Cartesian injections `inlCart A B` are differential-linear. -/
@[simp]
theorem inlCart (A B : C) : IsDiffLinear (CategoryTheory.inlCart A B) := by
  rw [isDiffLinear_iff, inlCart_def, cartDeriv_lift, cartDeriv_id, cartDeriv_zero, comp_lift,
    Category.comp_id, comp_zero]

/-- Second Cartesian injections `inrCart A B` are differential-linear. -/
@[simp]
theorem inrCart (A B : C) : IsDiffLinear (CategoryTheory.inrCart A B) := by
  rw [isDiffLinear_iff, inrCart_def, cartDeriv_lift, cartDeriv_id, cartDeriv_zero, comp_lift,
    Category.comp_id, comp_zero]

/-- Differential-linear morphisms are closed under addition. -/
theorem add {A B : C} {f g : A ⟶ B} (hf : IsDiffLinear f) (hg : IsDiffLinear g) :
    IsDiffLinear (f + g) := by
  rw [isDiffLinear_iff, cartDeriv_add, hf.cartDeriv_eq, hg.cartDeriv_eq, comp_add]

/-- Differential-linear morphisms are closed under Cartesian pairing `lift`. -/
theorem lift {A B D : C} {f : A ⟶ B} {g : A ⟶ D}
    (hf : IsDiffLinear f) (hg : IsDiffLinear g) :
    IsDiffLinear (CartesianMonoidalCategory.lift f g) := by
  rw [isDiffLinear_iff, cartDeriv_lift, hf.cartDeriv_eq, hg.cartDeriv_eq, comp_lift]

/-- Precomposing `cartDeriv` with a differential-linear morphism `f` acts diagonally by `f ⊗ₘ f`. -/
theorem cartDeriv_comp_left {A B D : C} {f : A ⟶ B} (hf : IsDiffLinear f) (g : B ⟶ D) :
    cartDeriv (f ≫ g) = (f ⊗ₘ f) ≫ cartDeriv g := by
  rw [cartDeriv_comp, hf.cartDeriv_eq, lift_fst_comp_snd_comp]

/-- Postcomposing with a differential-linear morphism `g` commutes directly with `cartDeriv`. -/
theorem cartDeriv_comp_right {A B D : C} (f : A ⟶ B) {g : B ⟶ D} (hg : IsDiffLinear g) :
    cartDeriv (f ≫ g) = cartDeriv f ≫ g := by
  rw [cartDeriv_comp, hg.cartDeriv_eq, lift_snd_assoc]

/-- Differential-linear morphisms are closed under composition. -/
theorem comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsDiffLinear f) (hg : IsDiffLinear g) :
    IsDiffLinear (f ≫ g) := by
  rw [isDiffLinear_iff, cartDeriv_comp_right f hg, hf.cartDeriv_eq, Category.assoc]

/-- Differential-linear morphisms are closed under Cartesian product `⊗ₘ`. -/
theorem tensorHom {A₁ B₁ A₂ B₂ : C} {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂}
    (hf : IsDiffLinear f) (hg : IsDiffLinear g) :
    IsDiffLinear (f ⊗ₘ g) := by
  rw [← lift_fst_comp_snd_comp]
  exact ((fst A₁ A₂).comp hf).lift ((snd A₁ A₂).comp hg)

/-- Natural scalar multiples of differential-linear morphisms are differential-linear. -/
theorem nsmul {A B : C} (n : ℕ) {f : A ⟶ B} (hf : IsDiffLinear f) :
    IsDiffLinear (n • f) :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [succ_nsmul]; exact ih.add hf) n

/-- Left whiskerings `A ◁ g` of differential-linear morphisms are differential-linear. -/
theorem whiskerLeft (A : C) {B₁ B₂ : C} {g : B₁ ⟶ B₂} (hg : IsDiffLinear g) :
    IsDiffLinear (A ◁ g) := by
  have h : A ◁ g =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst A B₁)
        (CartesianMonoidalCategory.snd A B₁ ≫ g) := by
    ext <;> simp
  rw [h]
  exact (fst A B₁).lift ((snd A B₁).comp hg)

/-- Right whiskerings `f ▷ B` of differential-linear morphisms are differential-linear. -/
theorem whiskerRight {A₁ A₂ : C} {f : A₁ ⟶ A₂} (hf : IsDiffLinear f) (B : C) :
    IsDiffLinear (f ▷ B) := by
  have h : f ▷ B =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst A₁ B ≫ f)
        (CartesianMonoidalCategory.snd A₁ B) := by
    ext <;> simp
  rw [h]
  exact ((fst A₁ B).comp hf).lift (snd A₁ B)

/-- Forward associators `(α_ A B D).hom` are differential-linear. -/
@[simp]
theorem associator_hom (A B D : C) : IsDiffLinear (α_ A B D).hom := by
  have h : (α_ A B D).hom =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.fst (A ⊗ B) D ≫ CartesianMonoidalCategory.fst A B)
        (CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.fst (A ⊗ B) D ≫ CartesianMonoidalCategory.snd A B)
          (CartesianMonoidalCategory.snd (A ⊗ B) D)) := by
    ext <;> simp
  rw [h]
  exact ((fst (A ⊗ B) D).comp (fst A B)).lift
    (((fst (A ⊗ B) D).comp (snd A B)).lift (snd (A ⊗ B) D))

/-- Inverse associators `(α_ A B D).inv` are differential-linear. -/
@[simp]
theorem associator_inv (A B D : C) : IsDiffLinear (α_ A B D).inv := by
  have h : (α_ A B D).inv =
      CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst A (B ⊗ D))
          (CartesianMonoidalCategory.snd A (B ⊗ D) ≫ CartesianMonoidalCategory.fst B D))
        (CartesianMonoidalCategory.snd A (B ⊗ D) ≫ CartesianMonoidalCategory.snd B D) := by
    ext <;> simp
  rw [h]
  exact ((fst A (B ⊗ D)).lift ((snd A (B ⊗ D)).comp (fst B D))).lift
    ((snd A (B ⊗ D)).comp (snd B D))

/-- Forward left unitors `(λ_ A).hom` are differential-linear. -/
@[simp]
theorem leftUnitor_hom (A : C) : IsDiffLinear (λ_ A).hom := by
  rw [CartesianMonoidalCategory.leftUnitor_hom]
  exact snd (𝟙_ C) A

/-- Inverse left unitors `(λ_ A).inv` are differential-linear. -/
@[simp]
theorem leftUnitor_inv (A : C) : IsDiffLinear (λ_ A).inv := by
  have h : (λ_ A).inv = CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit A) (𝟙 A) :=
    by ext; simp
  rw [h]
  exact (toUnit A).lift (id A)

/-- Forward right unitors `(ρ_ A).hom` are differential-linear. -/
@[simp]
theorem rightUnitor_hom (A : C) : IsDiffLinear (ρ_ A).hom := by
  rw [CartesianMonoidalCategory.rightUnitor_hom]
  exact fst A (𝟙_ C)

/-- Inverse right unitors `(ρ_ A).inv` are differential-linear. -/
@[simp]
theorem rightUnitor_inv (A : C) : IsDiffLinear (ρ_ A).inv := by
  have h : (ρ_ A).inv = CartesianMonoidalCategory.lift (𝟙 A) (CartesianMonoidalCategory.toUnit A) :=
    by ext; simp
  rw [h]
  exact (id A).lift (toUnit A)

/-- Forward braidings `(β_ A B).hom` in a braided CDC are differential-linear. -/
@[simp]
theorem braiding_hom [BraidedCategory C] (A B : C) : IsDiffLinear (β_ A B).hom := by
  rw [← CartesianMonoidalCategory.lift_snd_fst]
  exact (snd A B).lift (fst A B)

/-- Inverse braidings `(β_ A B).inv` in a braided CDC are differential-linear. -/
@[simp]
theorem braiding_inv [BraidedCategory C] (A B : C) : IsDiffLinear (β_ A B).inv := by
  have h : (β_ A B).inv =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.snd B A)
        (CartesianMonoidalCategory.fst B A) := by
    ext <;> simp
  rw [h]
  exact (snd B A).lift (fst B A)

/-- Differential-linear morphisms are closed under iterated Cartesian powers `homPow`. -/
theorem homPow {A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    ∀ k : ℕ, IsDiffLinear (CategoryTheory.homPow f k)
  | 0 => id (𝟙_ C)
  | 1 => hf
  | k + 2 => hf.tensorHom (hf.homPow (k + 1))

/-- Iterated Cartesian head projections `powProj A k` are differential-linear. -/
@[simp]
theorem powProj (A : C) : ∀ k : ℕ, IsDiffLinear (CategoryTheory.powProj A k)
  | 0 => id A
  | k + 1 => fst A (objPow A (k + 1))

/-- Postcomposition with a differential-linear morphism preserves zero (`0 ≫ f = 0`). -/
@[reassoc]
theorem zero_comp {X A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    (0 : X ⟶ A) ≫ f = 0 := by
  calc
    (0 : X ⟶ A) ≫ f = CartesianMonoidalCategory.lift (0 : X ⟶ A) 0 ≫
        CartesianMonoidalCategory.snd A A ≫ f := by simp
    _ = CartesianMonoidalCategory.lift (0 : X ⟶ A) 0 ≫ cartDeriv f := by rw [hf.cartDeriv_eq]
    _ = 0 := lift_zero_cartDeriv 0 f

/-- Postcomposition with a differential-linear morphism distributes over addition
(`(g₁ + g₂) ≫ f = g₁ ≫ f + g₂ ≫ f`). -/
@[reassoc]
theorem add_comp {X A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) (g₁ g₂ : X ⟶ A) :
    (g₁ + g₂) ≫ f = g₁ ≫ f + g₂ ≫ f := by
  calc
    (g₁ + g₂) ≫ f = CartesianMonoidalCategory.lift (0 : X ⟶ A) (g₁ + g₂) ≫
        CartesianMonoidalCategory.snd A A ≫ f := by simp
    _ = CartesianMonoidalCategory.lift (0 : X ⟶ A) (g₁ + g₂) ≫ cartDeriv f := by
        rw [hf.cartDeriv_eq]
    _ = CartesianMonoidalCategory.lift (0 : X ⟶ A) g₁ ≫ cartDeriv f +
        CartesianMonoidalCategory.lift (0 : X ⟶ A) g₂ ≫ cartDeriv f :=
        lift_add_cartDeriv 0 g₁ g₂ f
    _ = g₁ ≫ f + g₂ ≫ f := by simp [hf.cartDeriv_eq]

/-- The inverse of a differential-linear isomorphism is differential-linear. -/
theorem inv {A B : C} {f : A ⟶ B} [IsIso f] (hf : IsDiffLinear f) :
    IsDiffLinear (CategoryTheory.inv f) := by
  rw [isDiffLinear_iff]
  have hcomp : cartDeriv (CategoryTheory.inv f ≫ f) = cartDeriv (CategoryTheory.inv f) ≫ f :=
    cartDeriv_comp_right (CategoryTheory.inv f) hf
  rw [IsIso.inv_hom_id, cartDeriv_id] at hcomp
  simpa using (congrArg (· ≫ CategoryTheory.inv f) hcomp).symm

end IsDiffLinear

end IsDiffLinear

section IsDiffLinearGroup

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianLeftAdditiveGroupCategory C]
  [CartesianDifferentialCategory C]

namespace IsDiffLinear

/-- Differential-linear morphisms are closed under negation. -/
theorem neg {A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    IsDiffLinear (-f) := by
  rw [isDiffLinear_iff, cartDeriv_neg, hf.cartDeriv_eq, comp_neg]

/-- Differential-linear morphisms are closed under subtraction. -/
theorem sub {A B : C} {f g : A ⟶ B} (hf : IsDiffLinear f) (hg : IsDiffLinear g) :
    IsDiffLinear (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Postcomposition with a differential-linear morphism commutes with negation
(`(-g) ≫ f = -(g ≫ f)`). -/
@[reassoc]
theorem neg_comp {X A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) (g : X ⟶ A) :
    (-g) ≫ f = -(g ≫ f) :=
  eq_neg_of_add_eq_zero_left (by rw [← hf.add_comp, neg_add_cancel, hf.zero_comp])

/-- Postcomposition with a differential-linear morphism distributes over subtraction
(`(g₁ - g₂) ≫ f = g₁ ≫ f - g₂ ≫ f`). -/
@[reassoc]
theorem sub_comp {X A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) (g₁ g₂ : X ⟶ A) :
    (g₁ - g₂) ≫ f = g₁ ≫ f - g₂ ≫ f := by
  rw [sub_eq_add_neg, hf.add_comp, hf.neg_comp, ← sub_eq_add_neg]

end IsDiffLinear

end IsDiffLinearGroup

end CategoryTheory
