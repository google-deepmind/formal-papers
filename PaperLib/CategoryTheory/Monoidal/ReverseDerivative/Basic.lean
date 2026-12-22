module

public import PaperLib.CategoryTheory.Monoidal.ReverseDerivative.Differential

/-!
# Cartesian Reverse Derivative Categories, Induced Forward Derivatives, and the Linear Dagger

This module formalizes Cartesian reverse derivative categories following Cockett et al. (2019),
expressed in diagrammatic composition order `≫` over `CategoryTheory.CartesianLeftAdditiveCategory`.

A `CartesianReverseDerivativeCategory` equips each morphism `f : A ⟶ B` with a reverse derivative
combinator `revDeriv f : A ⊗ B ⟶ A` (modeling reverse-mode automatic differentiation, i.e., the
transpose Jacobian action `(x, y) ↦ J_f(x)^T · y` at primal basepoint `x` and output cotangent `y`)
satisfying axioms **RD.1**–**RD.7**.

We prove Cockett et al.'s fundamental embedding theorem (**Theorem 16**): every Cartesian reverse
derivative category canonically carries a `CartesianDifferentialCategory` structure with forward
derivative combinator
`cartDeriv f = (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B`,
together with the Blute–Cockett–Seely second-slot linearity identity
`lift (lift a y₀) (lift 0 y₁) ≫ cartDeriv (revDeriv f) = lift a y₁ ≫ revDeriv f`.

Finally, we construct the stationary-on-objects linear transpose involution
`linearDagger f = inrCart A B ≫ revDeriv f : B ⟶ A` on differential-linear morphisms, proving
`revDeriv f = snd A B ≫ linearDagger f`, `IsDiffLinear (linearDagger f)`,
`linearDagger (linearDagger f) = f`, contravariant functoriality
`linearDagger (f ≫ g) = linearDagger g ≫ linearDagger f`, and compatibility with isomorphisms
`inv (linearDagger f) = linearDagger (inv f)`.

## Main declarations

* `CategoryTheory.prodInterchange`: middle-four Cartesian product interchange isomorphism
  `(A ⊗ B) ⊗ (D ⊗ E) ⟶ (A ⊗ D) ⊗ (B ⊗ E)`.
* `CategoryTheory.CartesianReverseDerivativeCategory`, `CategoryTheory.revDeriv`: Cartesian reverse
  derivative category typeclass encoding **RD.1**–**RD.7** in diagrammatic order `≫`.
* `CategoryTheory.revDeriv_tensorHom`, `CategoryTheory.revDeriv_neg`,
  `CategoryTheory.lift_neg_revDeriv`, `CategoryTheory.revDeriv_sub`,
  `CategoryTheory.lift_sub_revDeriv`, `CategoryTheory.revDeriv_const_zero`: product, negation,
  subtraction, and constant-map rules for `revDeriv`.
* `CategoryTheory.inlCart_tensorHom_revDeriv_revDeriv_fst`,
  `CategoryTheory.revDeriv_cartDeriv_snd`,
  `CategoryTheory.instCartesianDifferentialCategoryOfReverseDerivative`,
  `CategoryTheory.cartDeriv_eq_revDeriv`, `CategoryTheory.lift_lift_zero_cartDeriv_revDeriv`:
  induced forward Cartesian differential structure (**Theorem 16** of Cockett et al., 2019) and
  cotangent-slot linearity of `cartDeriv (revDeriv f)`.
* `CategoryTheory.linearDagger`, `CategoryTheory.revDeriv_eq_snd_linearDagger`,
  `CategoryTheory.isDiffLinear_linearDagger`, `CategoryTheory.IsDiffLinear.linearDagger`,
  `CategoryTheory.linearDagger_linearDagger`, `CategoryTheory.linearDagger_comp`,
  `CategoryTheory.IsDiffLinear.isIso_linearDagger`, `CategoryTheory.inv_linearDagger`: linear
  dagger transpose and its stationary-on-objects contravariant involution on differential-linear
  morphisms.

## References

* Dan Shiebler, *Generalized Optimization: A First Step Towards Category Theoretic Learning
  Theory*, arXiv:2109.10262 (2021) (source licensed under CC BY 4.0).
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Middle-four Cartesian product interchange -/

section ProdInterchange

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Middle-four Cartesian product interchange `(A ⊗ B) ⊗ (D ⊗ E) ⟶ (A ⊗ D) ⊗ (B ⊗ E)` swapping the
two inner factors. -/
@[expose]
def prodInterchange (A B D E : C) : (A ⊗ B) ⊗ (D ⊗ E) ⟶ (A ⊗ D) ⊗ (B ⊗ E) :=
  lift (fst A B ⊗ₘ fst D E) (snd A B ⊗ₘ snd D E)

/-- Definitional unfolding of `prodInterchange`. -/
theorem prodInterchange_def (A B D E : C) :
    prodInterchange A B D E = lift (fst A B ⊗ₘ fst D E) (snd A B ⊗ₘ snd D E) := rfl

@[reassoc (attr := simp)]
theorem prodInterchange_fst (A B D E : C) :
    prodInterchange A B D E ≫ fst (A ⊗ D) (B ⊗ E) = fst A B ⊗ₘ fst D E := by
  simp [prodInterchange_def]

@[reassoc (attr := simp)]
theorem prodInterchange_snd (A B D E : C) :
    prodInterchange A B D E ≫ snd (A ⊗ D) (B ⊗ E) = snd A B ⊗ₘ snd D E := by
  simp [prodInterchange_def]

/-- Action of `prodInterchange` on nested pairings `lift (lift a b) (lift c d)`. -/
@[reassoc (attr := simp)]
theorem lift_lift_prodInterchange {X A B D E : C}
    (a : X ⟶ A) (b : X ⟶ B) (c : X ⟶ D) (d : X ⟶ E) :
    lift (lift a b) (lift c d) ≫ prodInterchange A B D E = lift (lift a c) (lift b d) := by
  ext <;> simp

/-- `prodInterchange` is involutive: composing with the transposed interchange yields the
identity. -/
@[reassoc (attr := simp)]
theorem prodInterchange_idem (A B D E : C) :
    prodInterchange A B D E ≫ prodInterchange A D B E = 𝟙 ((A ⊗ B) ⊗ (D ⊗ E)) := by
  ext <;> simp

/-- `prodInterchange` is an isomorphism with inverse `prodInterchange A D B E`. -/
instance instIsIsoProdInterchange (A B D E : C) : IsIso (prodInterchange A B D E) :=
  ⟨⟨prodInterchange A D B E, prodInterchange_idem A B D E, prodInterchange_idem A D B E⟩⟩

end ProdInterchange

/-! ### 2. Cartesian reverse derivative categories (RD.1--RD.7) -/

/-- A *Cartesian reverse derivative category* is a Cartesian left-additive category `C` equipped
with a reverse derivative combinator `revDeriv : (A ⟶ B) → (A ⊗ B ⟶ A)` satisfying **RD.1**–**RD.7**
in diagrammatic composition order `≫` (with primal input in `A` and output cotangent in `B`). -/
class CartesianReverseDerivativeCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [CartesianLeftAdditiveCategory C] where
  /-- The Cartesian reverse derivative combinator `R[f] : A ⊗ B ⟶ A` of `f : A ⟶ B`. -/
  revDeriv {A B : C} (f : A ⟶ B) : A ⊗ B ⟶ A
  /-- **RD.1a**: Reverse differentiation preserves morphism addition. -/
  revDeriv_add : ∀ {A B : C} (f g : A ⟶ B),
    revDeriv (f + g) = revDeriv f + revDeriv g
  /-- **RD.1b**: The reverse derivative of a zero morphism is zero. -/
  revDeriv_zero : ∀ {A B : C}, revDeriv (0 : A ⟶ B) = 0
  /-- **RD.2a**: `revDeriv f` is additive in its second (cotangent) argument. -/
  lift_add_revDeriv : ∀ {X A B : C} (a : X ⟶ A) (b c : X ⟶ B) (f : A ⟶ B),
    lift a (b + c) ≫ revDeriv f = lift a b ≫ revDeriv f + lift a c ≫ revDeriv f
  /-- **RD.2b**: `revDeriv f` vanishes when its second (cotangent) argument is zero. -/
  lift_zero_revDeriv : ∀ {X A B : C} (a : X ⟶ A) (f : A ⟶ B),
    lift a 0 ≫ revDeriv f = 0
  /-- **RD.3a**: The reverse derivative of the identity morphism is the second projection. -/
  revDeriv_id : ∀ (A : C), revDeriv (𝟙 A) = snd A A
  /-- **RD.3b**: The reverse derivative of `fst A B` injects the cotangent into the first factor. -/
  revDeriv_fst : ∀ (A B : C),
    revDeriv (fst A B) = snd (A ⊗ B) A ≫ inlCart A B
  /-- **RD.3c**: The reverse derivative of `snd A B` injects the cotangent into the second
  factor. -/
  revDeriv_snd : ∀ (A B : C),
    revDeriv (snd A B) = snd (A ⊗ B) B ≫ inrCart A B
  /-- **RD.4a**: Reverse derivative of a paired morphism `lift f g` sums the two cotangent
  pullbacks. -/
  revDeriv_lift : ∀ {A B D : C} (f : A ⟶ B) (g : A ⟶ D),
    revDeriv (lift f g) = (𝟙 A ⊗ₘ fst B D) ≫ revDeriv f + (𝟙 A ⊗ₘ snd B D) ≫ revDeriv g
  /-- **RD.4b**: The reverse derivative of the terminal map `toUnit A` vanishes. -/
  revDeriv_toUnit : ∀ (A : C), revDeriv (toUnit A) = 0
  /-- **RD.5**: Reverse-mode chain rule for composition `f ≫ g`. -/
  revDeriv_comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D),
    revDeriv (f ≫ g) =
      lift (fst A D) (lift (fst A D ≫ f) (snd A D)) ≫ (𝟙 A ⊗ₘ revDeriv g) ≫ revDeriv f
  /-- **RD.6**: Linearity of the third reverse derivative in the cotangent slot recovers
  `revDeriv f`. -/
  revDeriv_linear_snd : ∀ {A B : C} (f : A ⟶ B),
    lift (𝟙 A ⊗ₘ fst A B) ((0 : A ⟶ A) ⊗ₘ snd A B) ≫
      ((inlCart A B ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (A ⊗ B)) ≫
        revDeriv (revDeriv (revDeriv f)) ≫ snd (A ⊗ B) A =
      (𝟙 A ⊗ₘ snd A B) ≫ revDeriv f
  /-- **RD.7**: Symmetry of the induced second forward derivative under `prodInterchange`. -/
  revDeriv_symm : ∀ {A B : C} (f : A ⟶ B),
    (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫
      revDeriv (revDeriv ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B)) ≫
        snd (A ⊗ A) B =
    prodInterchange A A A A ≫
      (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫
        revDeriv (revDeriv ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B)) ≫
          snd (A ⊗ A) B

attribute [simp] CartesianReverseDerivativeCategory.revDeriv_add
attribute [simp] CartesianReverseDerivativeCategory.revDeriv_zero
attribute [reassoc, simp] CartesianReverseDerivativeCategory.lift_add_revDeriv
attribute [reassoc (attr := simp)] CartesianReverseDerivativeCategory.lift_zero_revDeriv
attribute [simp] CartesianReverseDerivativeCategory.revDeriv_id
attribute [simp] CartesianReverseDerivativeCategory.revDeriv_fst
attribute [simp] CartesianReverseDerivativeCategory.revDeriv_snd
attribute [simp] CartesianReverseDerivativeCategory.revDeriv_lift
attribute [simp] CartesianReverseDerivativeCategory.revDeriv_toUnit
attribute [reassoc] CartesianReverseDerivativeCategory.revDeriv_linear_snd
attribute [reassoc] CartesianReverseDerivativeCategory.revDeriv_symm

export CartesianReverseDerivativeCategory (revDeriv revDeriv_add revDeriv_zero
  lift_add_revDeriv lift_add_revDeriv_assoc lift_zero_revDeriv lift_zero_revDeriv_assoc
  revDeriv_id revDeriv_fst revDeriv_snd revDeriv_lift revDeriv_toUnit revDeriv_comp
  revDeriv_linear_snd revDeriv_linear_snd_assoc revDeriv_symm revDeriv_symm_assoc)

section RevDerivBasic

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianReverseDerivativeCategory C]

/-- Evaluating `revDeriv f` at zero cotangent via `inlCart A B` vanishes. -/
@[reassoc (attr := simp)]
theorem inlCart_revDeriv {A B : C} (f : A ⟶ B) :
    inlCart A B ≫ revDeriv f = 0 := by
  rw [inlCart_def, lift_zero_revDeriv]

/-- Reverse derivative of the first Cartesian injection `inlCart A B`. -/
@[simp]
theorem revDeriv_inlCart (A B : C) :
    revDeriv (inlCart A B) = snd A (A ⊗ B) ≫ fst A B := by
  rw [inlCart_def, revDeriv_lift, revDeriv_id, revDeriv_zero, comp_zero, add_zero, tensorHom_snd]

/-- Reverse derivative of the second Cartesian injection `inrCart A B`. -/
@[simp]
theorem revDeriv_inrCart (A B : C) :
    revDeriv (inrCart A B) = snd B (A ⊗ B) ≫ snd A B := by
  rw [inrCart_def, revDeriv_lift, revDeriv_id, revDeriv_zero, comp_zero, zero_add, tensorHom_snd]

/-- The reverse derivative of any constant morphism `toUnit A ≫ c` vanishes. -/
@[simp]
theorem revDeriv_const_zero {A B : C} (c : 𝟙_ C ⟶ B) :
    revDeriv (toUnit A ≫ c) = 0 := by
  rw [revDeriv_comp, revDeriv_toUnit, comp_zero, comp_zero]

/-- Postcomposing `g : U ⟶ A ⊗ B` with `fst A B` pulls cotangents back along `inlCart A B`. -/
theorem revDeriv_comp_fst {U A B : C} (g : U ⟶ A ⊗ B) :
    revDeriv (g ≫ fst A B) = (𝟙 U ⊗ₘ inlCart A B) ≫ revDeriv g := by
  rw [revDeriv_comp, revDeriv_fst]
  simp only [← Category.assoc, lift_map, Category.comp_id, lift_snd]
  have hl : lift (fst U A) (snd U A ≫ inlCart A B) = 𝟙 U ⊗ₘ inlCart A B := by ext <;> simp
  rw [hl]

/-- Postcomposing `g : U ⟶ A ⊗ B` with `snd A B` pulls cotangents back along `inrCart A B`. -/
theorem revDeriv_comp_snd {U A B : C} (g : U ⟶ A ⊗ B) :
    revDeriv (g ≫ snd A B) = (𝟙 U ⊗ₘ inrCart A B) ≫ revDeriv g := by
  rw [revDeriv_comp, revDeriv_snd]
  simp only [← Category.assoc, lift_map, Category.comp_id, lift_snd]
  have hl : lift (fst U B) (snd U B ≫ inrCart A B) = 𝟙 U ⊗ₘ inrCart A B := by ext <;> simp
  rw [hl]

/-- Precomposing `g : A ⟶ D` with `fst A B` projects primal inputs and injects cotangents via
`inlCart A B`. -/
theorem revDeriv_fst_comp {A B D : C} (g : A ⟶ D) :
    revDeriv (fst A B ≫ g) = (fst A B ⊗ₘ 𝟙 D) ≫ revDeriv g ≫ inlCart A B := by
  rw [revDeriv_comp, revDeriv_fst]
  simp only [← Category.assoc, lift_map, Category.comp_id, lift_snd]
  have hl : lift (fst (A ⊗ B) D ≫ fst A B) (snd (A ⊗ B) D) = fst A B ⊗ₘ 𝟙 D := by ext <;> simp
  rw [hl, Category.assoc]

/-- Precomposing `g : B ⟶ D` with `snd A B` projects primal inputs and injects cotangents via
`inrCart A B`. -/
theorem revDeriv_snd_comp {A B D : C} (g : B ⟶ D) :
    revDeriv (snd A B ≫ g) = (snd A B ⊗ₘ 𝟙 D) ≫ revDeriv g ≫ inrCart A B := by
  rw [revDeriv_comp, revDeriv_snd]
  simp only [← Category.assoc, lift_map, Category.comp_id, lift_snd]
  have hl : lift (fst (A ⊗ B) D ≫ snd A B) (snd (A ⊗ B) D) = snd A B ⊗ₘ 𝟙 D := by ext <;> simp
  rw [hl, Category.assoc]

/-- Reverse derivative of a Cartesian product morphism `f ⊗ₘ g` factors through
`prodInterchange`. -/
@[simp]
theorem revDeriv_tensorHom {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    revDeriv (f ⊗ₘ g) = prodInterchange A₁ A₂ B₁ B₂ ≫ (revDeriv f ⊗ₘ revDeriv g) := by
  rw [← lift_fst_comp_snd_comp, revDeriv_lift, revDeriv_fst_comp, revDeriv_snd_comp]
  simp only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  ext <;> simp

end RevDerivBasic

section RevDerivGroup

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianLeftAdditiveGroupCategory C]
  [CartesianReverseDerivativeCategory C]

/-- Reverse differentiation commutes with morphism negation. -/
@[simp]
theorem revDeriv_neg {A B : C} (f : A ⟶ B) : revDeriv (-f) = -revDeriv f :=
  eq_neg_of_add_eq_zero_left (by rw [← revDeriv_add, neg_add_cancel, revDeriv_zero])

/-- `revDeriv f` commutes with negation in its second (cotangent) argument. -/
@[reassoc, simp]
theorem lift_neg_revDeriv {X A B : C} (a : X ⟶ A) (b : X ⟶ B) (f : A ⟶ B) :
    lift a (-b) ≫ revDeriv f = -(lift a b ≫ revDeriv f) :=
  eq_neg_of_add_eq_zero_left (by rw [← lift_add_revDeriv, neg_add_cancel, lift_zero_revDeriv])

/-- Reverse differentiation distributes over morphism subtraction. -/
@[simp]
theorem revDeriv_sub {A B : C} (f g : A ⟶ B) :
    revDeriv (f - g) = revDeriv f - revDeriv g := by
  rw [sub_eq_add_neg, revDeriv_add, revDeriv_neg, ← sub_eq_add_neg]

/-- `revDeriv f` distributes over subtraction in its second (cotangent) argument. -/
@[reassoc, simp]
theorem lift_sub_revDeriv {X A B : C} (a : X ⟶ A) (b c : X ⟶ B) (f : A ⟶ B) :
    lift a (b - c) ≫ revDeriv f = lift a b ≫ revDeriv f - lift a c ≫ revDeriv f := by
  rw [sub_eq_add_neg, lift_add_revDeriv, lift_neg_revDeriv, ← sub_eq_add_neg]

end RevDerivGroup

/-! ### 3. Induced forward differential combinator (Theorem 16 of Cockett et al., 2019) -/

section InducedDifferential

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianReverseDerivativeCategory C]

/-- Differentiating `inlCart A B ≫ revDeriv f = 0` shows that the primal `A`-component of
`(inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f)` vanishes identically. -/
@[reassoc]
theorem inlCart_tensorHom_revDeriv_revDeriv_fst {A B : C} (f : A ⟶ B) :
    (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ fst A B = 0 := by
  have hzero : revDeriv (inlCart A B ≫ revDeriv f) = 0 := by
    rw [inlCart_revDeriv, revDeriv_zero]
  rw [revDeriv_comp, revDeriv_inlCart] at hzero
  have hl : lift (fst A A ≫ inlCart A B) (snd A A) = inlCart A B ⊗ₘ 𝟙 A := by ext <;> simp
  rw [hl] at hzero
  simpa [← Category.assoc] using hzero

/-- Decomposition of `(inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f)` as `lift 0 D[f]`. -/
theorem inlCart_tensorHom_revDeriv_revDeriv_eq_lift {A B : C} (f : A ⟶ B) :
    (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) =
      lift 0 ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B) := by
  apply CartesianMonoidalCategory.hom_ext
  · simpa using inlCart_tensorHom_revDeriv_revDeriv_fst f
  · simp

/-- Reversing the induced forward derivative `df = (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫
snd A B` in its tangent direction slot recovers `(fst A A ⊗ₘ 𝟙 B) ≫ revDeriv f`. -/
@[reassoc]
theorem revDeriv_cartDeriv_snd {A B : C} (f : A ⟶ B) :
    revDeriv ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B) ≫ snd A A =
      (fst A A ⊗ₘ 𝟙 B) ≫ revDeriv f := by
  rw [revDeriv_comp (inlCart A B ⊗ₘ 𝟙 A) (revDeriv (revDeriv f) ≫ snd A B),
    revDeriv_comp_snd (revDeriv (revDeriv f)), revDeriv_tensorHom, revDeriv_inlCart, revDeriv_id]
  simp only [Category.assoc, prodInterchange_snd_assoc, tensorHom_snd, lift_map_assoc,
    Category.comp_id, lift_snd_assoc]
  have hpref :
      lift (fst (A ⊗ A) B ≫ (inlCart A B ⊗ₘ 𝟙 A)) (snd (A ⊗ A) B ≫ inrCart A B) =
        (α_ A A B).hom ≫
          lift (𝟙 A ⊗ₘ fst A B) ((0 : A ⟶ A) ⊗ₘ snd A B) ≫
            ((inlCart A B ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (A ⊗ B)) := by
    ext <;> simp [inlCart_def, inrCart_def]
  have hpref' := congrArg (· ≫ (revDeriv (revDeriv (revDeriv f)) ≫ snd (A ⊗ B) A)) hpref
  simp only [Category.assoc] at hpref' ⊢
  rw [hpref', revDeriv_linear_snd]
  have h2 : (α_ A A B).hom ≫ (𝟙 A ⊗ₘ snd A B) = fst A A ⊗ₘ 𝟙 B := by ext <;> simp
  rw [← Category.assoc, h2]

/-- **Theorem 16 of Cockett et al. (2019)**: every Cartesian reverse derivative category canonically
induces a Cartesian differential category with forward derivative
`cartDeriv f = (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B`. -/
@[instance_reducible]
instance instCartesianDifferentialCategoryOfReverseDerivative :
    CartesianDifferentialCategory C where
  cartDeriv {A B} f := (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B
  cartDeriv_add f g := by simp
  cartDeriv_zero := by simp
  lift_add_cartDeriv a b c f := by
    rw [← Category.assoc, lift_map, Category.comp_id, lift_add_revDeriv_assoc, add_snd]
    simp
  lift_zero_cartDeriv a f := by
    rw [← Category.assoc, lift_map, Category.comp_id, lift_zero_revDeriv_assoc, zero_snd]
  cartDeriv_id A := by simp
  cartDeriv_fst A B := by
    rw [revDeriv_fst, revDeriv_comp, revDeriv_inlCart, revDeriv_snd]
    simp
  cartDeriv_snd A B := by
    rw [revDeriv_snd, revDeriv_comp, revDeriv_inrCart, revDeriv_snd]
    simp
  cartDeriv_lift {A B D} f g := by
    rw [revDeriv_lift, revDeriv_add, add_snd, comp_add]
    rw [revDeriv_comp (𝟙 A ⊗ₘ fst B D) (revDeriv f),
      revDeriv_comp (𝟙 A ⊗ₘ snd B D) (revDeriv g),
      revDeriv_tensorHom, revDeriv_tensorHom, revDeriv_id, revDeriv_fst, revDeriv_snd]
    have hfst :
        (inlCart A (B ⊗ D) ⊗ₘ 𝟙 A) ≫
          lift (fst (A ⊗ (B ⊗ D)) A)
            (lift (fst (A ⊗ (B ⊗ D)) A ≫ (𝟙 A ⊗ₘ fst B D)) (snd (A ⊗ (B ⊗ D)) A)) ≫
          (𝟙 (A ⊗ (B ⊗ D)) ⊗ₘ revDeriv (revDeriv f)) ≫
            (prodInterchange A (B ⊗ D) A B ≫ (snd A A ⊗ₘ (snd (B ⊗ D) B ≫ inlCart B D))) ≫
              snd A (B ⊗ D) =
        ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B) ≫ inlCart B D := by
      simp only [Category.assoc, prodInterchange_snd_assoc, tensorHom_snd, lift_map_assoc,
        Category.comp_id, lift_snd_assoc]
      have hl :
          (inlCart A (B ⊗ D) ⊗ₘ 𝟙 A) ≫
            lift (fst (A ⊗ (B ⊗ D)) A ≫ (𝟙 A ⊗ₘ fst B D)) (snd (A ⊗ (B ⊗ D)) A) =
          inlCart A B ⊗ₘ 𝟙 A := by
        ext <;> simp [inlCart_def]
      rw [← Category.assoc (inlCart A (B ⊗ D) ⊗ₘ 𝟙 A), hl]
    have hsnd :
        (inlCart A (B ⊗ D) ⊗ₘ 𝟙 A) ≫
          lift (fst (A ⊗ (B ⊗ D)) A)
            (lift (fst (A ⊗ (B ⊗ D)) A ≫ (𝟙 A ⊗ₘ snd B D)) (snd (A ⊗ (B ⊗ D)) A)) ≫
          (𝟙 (A ⊗ (B ⊗ D)) ⊗ₘ revDeriv (revDeriv g)) ≫
            (prodInterchange A (B ⊗ D) A D ≫ (snd A A ⊗ₘ (snd (B ⊗ D) D ≫ inrCart B D))) ≫
              snd A (B ⊗ D) =
        ((inlCart A D ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv g) ≫ snd A D) ≫ inrCart B D := by
      simp only [Category.assoc, prodInterchange_snd_assoc, tensorHom_snd, lift_map_assoc,
        Category.comp_id, lift_snd_assoc]
      have hl :
          (inlCart A (B ⊗ D) ⊗ₘ 𝟙 A) ≫
            lift (fst (A ⊗ (B ⊗ D)) A ≫ (𝟙 A ⊗ₘ snd B D)) (snd (A ⊗ (B ⊗ D)) A) =
          inlCart A D ⊗ₘ 𝟙 A := by
        ext <;> simp [inlCart_def]
      rw [← Category.assoc (inlCart A (B ⊗ D) ⊗ₘ 𝟙 A), hl]
    simp only [Category.assoc] at hfst hsnd ⊢
    rw [hfst, hsnd]
    ext <;> simp
  cartDeriv_comp {A B D} f g := by
    set M₁ : A ⊗ D ⟶ A ⊗ (B ⊗ D) := lift (fst A D) (lift (fst A D ≫ f) (snd A D))
    set M₂ : A ⊗ (B ⊗ D) ⟶ A ⊗ B := 𝟙 A ⊗ₘ revDeriv g
    set df : A ⊗ A ⟶ B := (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B
    set dg : B ⊗ B ⟶ D := (inlCart B D ⊗ₘ 𝟙 B) ≫ revDeriv (revDeriv g) ≫ snd B D
    have hM₁ : inlCart A D ≫ M₁ = lift (𝟙 A) (f ≫ inlCart B D) := by
      ext <;> simp [M₁, inlCart_def]
    have hM₁₂ : inlCart A D ≫ (M₁ ≫ M₂) = inlCart A B := by
      rw [← Category.assoc, hM₁]
      simp [M₂, inlCart_def]
    rw [revDeriv_comp f g, ← Category.assoc M₁ M₂ (revDeriv f),
      revDeriv_comp (M₁ ≫ M₂) (revDeriv f)]
    have hstep1 :
        (inlCart A D ⊗ₘ 𝟙 A) ≫
          lift (fst (A ⊗ D) A) (lift (fst (A ⊗ D) A ≫ (M₁ ≫ M₂)) (snd (A ⊗ D) A)) ≫
            (𝟙 (A ⊗ D) ⊗ₘ revDeriv (revDeriv f)) =
        lift (fst A A ≫ inlCart A D) (lift 0 df) := by
      have hinner1 :
          (inlCart A D ⊗ₘ 𝟙 A) ≫ lift (fst (A ⊗ D) A ≫ (M₁ ≫ M₂)) (snd (A ⊗ D) A) =
            inlCart A B ⊗ₘ 𝟙 A := by
        rw [comp_lift, tensorHom_fst_assoc, hM₁₂, tensorHom_snd, Category.comp_id]
        ext <;> simp
      rw [comp_lift_assoc, tensorHom_fst, hinner1, lift_map, Category.comp_id,
        inlCart_tensorHom_revDeriv_revDeriv_eq_lift]
    have hstep1_assoc := congrArg (· ≫ (revDeriv (M₁ ≫ M₂) ≫ snd A D)) hstep1
    simp only [Category.assoc] at hstep1_assoc ⊢
    rw [hstep1_assoc, revDeriv_comp M₁ M₂]
    have hstep2 :
        lift (fst A A ≫ inlCart A D) (lift 0 df) ≫
          (lift (fst (A ⊗ D) (A ⊗ B)) (lift (fst (A ⊗ D) (A ⊗ B) ≫ M₁) (snd (A ⊗ D) (A ⊗ B))) ≫
            (𝟙 (A ⊗ D) ⊗ₘ revDeriv M₂)) =
        lift (fst A A ≫ inlCart A D)
          (lift 0 (lift 0 (lift (fst A A ≫ f) df ≫ dg))) := by
      rw [← Category.assoc, comp_lift, lift_fst, comp_lift, lift_fst_assoc, Category.assoc, hM₁,
        lift_snd, lift_map, Category.comp_id]
      simp only [M₂, revDeriv_tensorHom, revDeriv_id]
      congr 1
      rw [comp_lift, Category.comp_id, lift_lift_prodInterchange_assoc, lift_map, lift_snd]
      congr 1
      have harg :
          lift (fst A A ≫ (f ≫ inlCart B D)) df =
            lift (fst A A ≫ f) df ≫ (inlCart B D ⊗ₘ 𝟙 B) := by
        ext <;> simp
      calc
        lift (fst A A ≫ (f ≫ inlCart B D)) df ≫ revDeriv (revDeriv g)
          = lift (fst A A ≫ f) df ≫ (inlCart B D ⊗ₘ 𝟙 B) ≫ revDeriv (revDeriv g) := by
              rw [harg, Category.assoc]
        _ = lift 0 (lift (fst A A ≫ f) df ≫ dg) := by
              rw [inlCart_tensorHom_revDeriv_revDeriv_eq_lift, comp_lift, comp_zero]
    have hstep2_assoc := congrArg (· ≫ (revDeriv M₁ ≫ snd A D)) hstep2
    simp only [Category.assoc] at hstep2_assoc ⊢
    rw [hstep2_assoc]
    dsimp only [M₁]
    rw [revDeriv_lift, add_snd, comp_add]
    simp only [Category.assoc]
    rw [lift_map_assoc, Category.comp_id, lift_fst, lift_zero_revDeriv_assoc, zero_snd, zero_add,
      lift_map_assoc, Category.comp_id, lift_snd, revDeriv_lift, add_snd, comp_add]
    simp only [Category.assoc]
    rw [lift_map_assoc, Category.comp_id, lift_fst, lift_zero_revDeriv_assoc, zero_snd, zero_add,
      lift_map_assoc, Category.comp_id, lift_snd, revDeriv_snd, Category.assoc, inrCart_snd,
      Category.comp_id, lift_snd]
  cartDeriv_cartDeriv_zero {_ A B} a b c f := by
    set df : A ⊗ A ⟶ B := (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B
    have hdiff := congrArg (fun h ↦ revDeriv h ≫ snd (A ⊗ A) B) (revDeriv_cartDeriv_snd f)
    rw [revDeriv_comp_snd (revDeriv df), revDeriv_comp (fst A A ⊗ₘ 𝟙 B) (revDeriv f),
      revDeriv_tensorHom, revDeriv_fst, revDeriv_id] at hdiff
    have hlhs := congrArg (lift (lift a b ≫ inlCart (A ⊗ A) B) c ≫ ·) hdiff
    have h1 :
        lift (lift a b ≫ inlCart (A ⊗ A) B) c ≫
          ((𝟙 ((A ⊗ A) ⊗ B) ⊗ₘ inrCart A A) ≫ revDeriv (revDeriv df)) ≫ snd (A ⊗ A) B =
        lift (lift a b) (lift 0 c) ≫
          (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫ revDeriv (revDeriv df) ≫ snd (A ⊗ A) B := by
      simp only [← Category.assoc, lift_map, Category.comp_id]
      congr 2
      ext <;> simp [inlCart_def, inrCart_def]
    have h2 :
        lift (lift a b ≫ inlCart (A ⊗ A) B) c ≫
          (lift (fst ((A ⊗ A) ⊗ B) A)
            (lift (fst ((A ⊗ A) ⊗ B) A ≫ (fst A A ⊗ₘ 𝟙 B)) (snd ((A ⊗ A) ⊗ B) A)) ≫
            (𝟙 ((A ⊗ A) ⊗ B) ⊗ₘ revDeriv (revDeriv f)) ≫
              prodInterchange (A ⊗ A) B A B ≫
                ((snd (A ⊗ A) A ≫ inlCart A A) ⊗ₘ snd B B)) ≫
            snd (A ⊗ A) B =
        lift a c ≫ df := by
      simp only [Category.assoc, prodInterchange_snd_assoc, tensorHom_snd, lift_map_assoc,
        Category.comp_id, lift_snd_assoc]
      have hk :
          lift (lift a b ≫ inlCart (A ⊗ A) B) c ≫
            lift (fst ((A ⊗ A) ⊗ B) A ≫ (fst A A ⊗ₘ 𝟙 B)) (snd ((A ⊗ A) ⊗ B) A) =
          lift a c ≫ (inlCart A B ⊗ₘ 𝟙 A) := by
        ext <;> simp [inlCart_def]
      rw [← Category.assoc (lift (lift a b ≫ inlCart (A ⊗ A) B) c), hk]
      simp [df]
    rw [h1, h2] at hlhs
    exact hlhs
  cartDeriv_cartDeriv_symm {_ A B} a b c d f := by
    calc
      lift (lift a b) (lift c d) ≫
          (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫
            revDeriv (revDeriv ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B)) ≫
              snd (A ⊗ A) B
        = lift (lift a b) (lift c d) ≫ prodInterchange A A A A ≫
            (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫
              revDeriv (revDeriv ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B)) ≫
                snd (A ⊗ A) B := by
            rw [← revDeriv_symm f]
      _ = lift (lift a c) (lift b d) ≫
            (inlCart (A ⊗ A) B ⊗ₘ 𝟙 (A ⊗ A)) ≫
              revDeriv (revDeriv ((inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B)) ≫
                snd (A ⊗ A) B := by
            rw [lift_lift_prodInterchange_assoc]

/-- Explicit formula expressing the induced forward derivative `cartDeriv f` in terms of
`revDeriv (revDeriv f)`. -/
theorem cartDeriv_eq_revDeriv {A B : C} (f : A ⟶ B) :
    cartDeriv f = (inlCart A B ⊗ₘ 𝟙 A) ≫ revDeriv (revDeriv f) ≫ snd A B := rfl

/-- Second-component formula for the reverse derivative of `(A ◁ h) ≫ k`. -/
theorem revDeriv_whiskerLeft_comp_snd {A W B D : C} (h : W ⟶ B) (k : A ⊗ B ⟶ D) :
    revDeriv ((A ◁ h) ≫ k) ≫ snd A W =
      lift (fst (A ⊗ W) D ≫ snd A W) (((A ◁ h) ⊗ₘ 𝟙 D) ≫ revDeriv k ≫ snd A B) ≫
        revDeriv h := by
  have hwh : A ◁ h = lift (fst A W) (snd A W ≫ h) := by ext <;> simp
  have hrev_wh :
      revDeriv (A ◁ h) ≫ snd A W = (snd A W ⊗ₘ snd A B) ≫ revDeriv h := by
    rw [hwh, revDeriv_lift, add_snd, revDeriv_fst, revDeriv_comp, revDeriv_snd]
    simp only [Category.assoc, inlCart_snd, comp_zero, zero_add, inrCart_snd, Category.comp_id,
      tensorHom_snd, lift_snd_assoc]
    rw [← Category.assoc, comp_lift, tensorHom_fst_assoc, Category.id_comp, tensorHom_snd,
      lift_fst_comp_snd_comp]
  have hpre :
      lift (fst (A ⊗ W) D) (lift (fst (A ⊗ W) D ≫ (A ◁ h)) (snd (A ⊗ W) D) ≫ revDeriv k) ≫
          (snd A W ⊗ₘ snd A B) =
        lift (fst (A ⊗ W) D ≫ snd A W) (((A ◁ h) ⊗ₘ 𝟙 D) ≫ revDeriv k ≫ snd A B) := by
    rw [lift_map, Category.assoc, ← Category.comp_id (snd (A ⊗ W) D), lift_fst_comp_snd_comp]
  rw [revDeriv_comp, Category.assoc, Category.assoc, hrev_wh]
  simp only [← Category.assoc]
  rw [lift_map, Category.comp_id, hpre]; simp only [Category.assoc]

/-- Lemma 15 of Cockett et al. (2019): the second component `revDeriv (revDeriv f) ≫ snd A B` is
independent of the cotangent coordinate `B` and factors through `cartDeriv f`. -/
theorem revDeriv_revDeriv_snd {A B : C} (f : A ⟶ B) :
    revDeriv (revDeriv f) ≫ snd A B = (fst A B ⊗ₘ 𝟙 A) ≫ cartDeriv f := by
  let μ : B ⊗ B ⟶ B := fst B B + snd B B
  have hμ_rev : revDeriv μ ≫ fst B B = snd (B ⊗ B) B := by simp [μ]
  have h_add :
      (A ◁ μ) ≫ revDeriv f = (A ◁ fst B B) ≫ revDeriv f + (A ◁ snd B B) ≫ revDeriv f := by
    have h₁ : A ◁ μ = lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B + snd A (B ⊗ B) ≫ snd B B) := by
      ext <;> simp [μ]
    have h₂ : A ◁ fst B B = lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B) := by ext <;> simp
    have h₃ : A ◁ snd B B = lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ snd B B) := by ext <;> simp
    rw [h₁, h₂, h₃, lift_add_revDeriv]
  have h_diff := congrArg (fun m ↦ revDeriv m ≫ snd A (B ⊗ B) ≫ fst B B) h_add
  rw [revDeriv_add, add_snd_assoc, add_fst,
    ← Category.assoc (revDeriv ((A ◁ μ) ≫ revDeriv f)), revDeriv_whiskerLeft_comp_snd,
    Category.assoc, hμ_rev, lift_snd,
    revDeriv_whiskerLeft_comp_snd, revDeriv_whiskerLeft_comp_snd] at h_diff
  simp only [revDeriv_fst, revDeriv_snd, Category.assoc, inlCart_fst, Category.comp_id,
    inrCart_fst, comp_zero, add_zero, lift_snd] at h_diff
  have h_eval := congrArg (fun m ↦ ((A ◁ inrCart B B) ⊗ₘ 𝟙 A) ≫ m) h_diff
  have hinr_μ : (A ◁ inrCart B B) ≫ (A ◁ μ) = 𝟙 (A ⊗ B) := by ext <;> simp [μ, inrCart_def]
  have hinr_fst : (A ◁ inrCart B B) ≫ (A ◁ fst B B) = fst A B ≫ inlCart A B := by
    ext <;> simp [inlCart_def, inrCart_def]
  rw [tensorHom_comp_tensorHom_assoc, hinr_μ, Category.comp_id, id_tensorHom_id, Category.id_comp,
    tensorHom_comp_tensorHom_assoc, hinr_fst, Category.comp_id,
    show (fst A B ≫ inlCart A B) ⊗ₘ 𝟙 A = (fst A B ⊗ₘ 𝟙 A) ≫ (inlCart A B ⊗ₘ 𝟙 A) by ext <;> simp,
    Category.assoc, ← cartDeriv_eq_revDeriv] at h_eval
  exact h_eval

private theorem lift_lift_zero_zero_cartDeriv_revDeriv {X A B : C}
    (a : X ⟶ A) (y₁ : X ⟶ B) (f : A ⟶ B) :
    lift (lift a 0) (lift 0 y₁) ≫ cartDeriv (revDeriv f) = lift a y₁ ≫ revDeriv f := by
  have hrd := congrArg (lift a (lift (0 : X ⟶ A) y₁) ≫ ·) (revDeriv_linear_snd f)
  have hl :
      lift a (lift (0 : X ⟶ A) y₁) ≫
        lift (𝟙 A ⊗ₘ fst A B) ((0 : A ⟶ A) ⊗ₘ snd A B) ≫
          ((inlCart A B ⊗ₘ 𝟙 A) ⊗ₘ 𝟙 (A ⊗ B)) =
      lift (lift a 0) (lift 0 y₁) ≫ (inlCart (A ⊗ B) A ⊗ₘ 𝟙 (A ⊗ B)) := by
    ext <;> simp [inlCart_def]
  rw [← Category.assoc _ _ (revDeriv (revDeriv (revDeriv f)) ≫ snd (A ⊗ B) A),
    ← Category.assoc (lift a (lift (0 : X ⟶ A) y₁)), hl, Category.assoc, ← cartDeriv_eq_revDeriv,
    ← Category.assoc (lift a (lift (0 : X ⟶ A) y₁)), lift_map, Category.comp_id, lift_snd] at hrd
  exact hrd

/-- Consequence of Blute–Cockett–Seely Lemma 2.2.2 and **RD.6**: `cartDeriv (revDeriv f)` is
partial-linear in the cotangent slot, ignoring the base cotangent `y₀` whenever the primal tangent
direction is `0`. -/
@[reassoc (attr := simp)]
theorem lift_lift_zero_cartDeriv_revDeriv {X A B : C}
    (a : X ⟶ A) (y₀ y₁ : X ⟶ B) (f : A ⟶ B) :
    lift (lift a y₀) (lift 0 y₁) ≫ cartDeriv (revDeriv f) = lift a y₁ ≫ revDeriv f := by
  have hlin :
      (𝟙 A ⊗ₘ (fst B B + snd B B)) ≫ revDeriv f =
        (𝟙 A ⊗ₘ fst B B) ≫ revDeriv f + (𝟙 A ⊗ₘ snd B B) ≫ revDeriv f := by
    have hsum :
        (𝟙 A ⊗ₘ (fst B B + snd B B)) =
          lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B + snd A (B ⊗ B) ≫ snd B B) := by
      ext <;> simp
    have hs1 : lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ fst B B) = 𝟙 A ⊗ₘ fst B B := by ext <;> simp
    have hs2 : lift (fst A (B ⊗ B)) (snd A (B ⊗ B) ≫ snd B B) = 𝟙 A ⊗ₘ snd B B := by ext <;> simp
    rw [hsum, lift_add_revDeriv, hs1, hs2]
  have hdiff :=
    congrArg (lift (lift a (lift y₀ 0)) (lift 0 (lift 0 y₁)) ≫ cartDeriv ·) hlin
  have hl0 : IsDiffLinear (𝟙 A ⊗ₘ (fst B B + snd B B)) :=
    (IsDiffLinear.id A).tensorHom ((IsDiffLinear.fst B B).add (IsDiffLinear.snd B B))
  have hl1 : IsDiffLinear (𝟙 A ⊗ₘ fst B B) :=
    (IsDiffLinear.id A).tensorHom (IsDiffLinear.fst B B)
  have hl2 : IsDiffLinear (𝟙 A ⊗ₘ snd B B) :=
    (IsDiffLinear.id A).tensorHom (IsDiffLinear.snd B B)
  rw [cartDeriv_add, comp_add, hl0.cartDeriv_comp_left, hl1.cartDeriv_comp_left,
    hl2.cartDeriv_comp_left] at hdiff
  simp only [← Category.assoc, lift_map, Category.comp_id, comp_add, lift_fst, lift_snd,
    add_zero, zero_add] at hdiff
  rw [lift_zero, lift_zero_cartDeriv, zero_add, lift_lift_zero_zero_cartDeriv_revDeriv] at hdiff
  exact hdiff

end InducedDifferential

/-! ### 4. Linear dagger involution on differential-linear morphisms -/

section LinearDagger

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianReverseDerivativeCategory C]

/-- The *linear dagger* (transpose) `f^† : B ⟶ A` of `f : A ⟶ B`, defined by evaluating
`revDeriv f` at zero primal basepoint via `inrCart A B = ⟨0, 𝟙 B⟩`. -/
@[expose]
def linearDagger {A B : C} (f : A ⟶ B) : B ⟶ A :=
  inrCart A B ≫ revDeriv f

/-- Definitional unfolding of `linearDagger`. -/
theorem linearDagger_def {A B : C} (f : A ⟶ B) :
    linearDagger f = inrCart A B ≫ revDeriv f := rfl

/-- When `f : A ⟶ B` is differential-linear, its reverse derivative ignores the primal basepoint
and equals `snd A B ≫ linearDagger f`. -/
theorem revDeriv_eq_snd_linearDagger {A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    revDeriv f = snd A B ≫ linearDagger f := by
  have h := (revDeriv_cartDeriv_snd f).symm
  rw [← cartDeriv_eq_revDeriv, hf.cartDeriv_eq, revDeriv_snd_comp] at h
  simp only [Category.assoc, inrCart_snd, Category.comp_id] at h
  have h' := congrArg (lift (lift (fst A B) 0) (snd A B) ≫ ·) h
  simp only [← Category.assoc, lift_map, Category.comp_id, lift_fst, lift_snd, lift_fst_snd,
    Category.id_comp] at h'
  have hr : lift 0 (snd A B) = snd A B ≫ inrCart A B := by ext <;> simp [inrCart_def]
  rw [hr, Category.assoc, ← linearDagger_def] at h'
  exact h'

/-- Every morphism `f : A ⟶ B` has a differential-linear transpose `linearDagger f : B ⟶ A`. -/
@[simp]
theorem isDiffLinear_linearDagger {A B : C} (f : A ⟶ B) :
    IsDiffLinear (linearDagger f) := by
  rw [isDiffLinear_iff, linearDagger_def, (IsDiffLinear.inrCart A B).cartDeriv_comp_left]
  have hl : (inrCart A B ⊗ₘ inrCart A B) = lift (lift 0 (fst B B)) (lift 0 (snd B B)) := by
    ext <;> simp [inrCart_def]
  rw [hl, lift_lift_zero_cartDeriv_revDeriv]
  have hr : lift 0 (snd B B) = snd B B ≫ inrCart A B := by ext <;> simp [inrCart_def]
  rw [hr, Category.assoc]

/-- Dot-notation lemma showing that `linearDagger f` is differential-linear whenever `f` is
differential-linear. -/
theorem IsDiffLinear.linearDagger {A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    IsDiffLinear (CategoryTheory.linearDagger f) := by
  rw [isDiffLinear_iff]
  have h :=
    congrArg (fun k ↦ (CategoryTheory.inrCart A B ⊗ₘ CategoryTheory.inrCart A B) ≫ cartDeriv k)
      (revDeriv_eq_snd_linearDagger hf)
  rw [(IsDiffLinear.snd A B).cartDeriv_comp_left, ← Category.assoc, tensorHom_comp_tensorHom,
    inrCart_snd, id_tensorHom_id, Category.id_comp] at h
  have hl :
      (CategoryTheory.inrCart A B ⊗ₘ CategoryTheory.inrCart A B) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift 0 (CartesianMonoidalCategory.fst B B))
          (CartesianMonoidalCategory.lift 0 (CartesianMonoidalCategory.snd B B)) := by
    ext <;> simp [inrCart_def]
  have hr :
      CartesianMonoidalCategory.lift 0 (CartesianMonoidalCategory.snd B B) =
        CartesianMonoidalCategory.snd B B ≫ CategoryTheory.inrCart A B := by
    ext <;> simp [inrCart_def]
  rw [hl, lift_lift_zero_cartDeriv_revDeriv, hr, Category.assoc, ← linearDagger_def] at h
  exact h.symm

/-- Stationary-on-objects involution of `linearDagger` on differential-linear morphisms:
`linearDagger (linearDagger f) = f`. -/
theorem linearDagger_linearDagger {A B : C} {f : A ⟶ B} (hf : IsDiffLinear f) :
    linearDagger (linearDagger f) = f := by
  have hrev1 : revDeriv f = snd A B ≫ linearDagger f := revDeriv_eq_snd_linearDagger hf
  have hrev2 : revDeriv (linearDagger f) = snd B A ≫ linearDagger (linearDagger f) :=
    revDeriv_eq_snd_linearDagger (isDiffLinear_linearDagger f)
  have hrr : revDeriv (revDeriv f) =
      snd (A ⊗ B) A ≫ linearDagger (linearDagger f) ≫ inrCart A B := by
    rw [hrev1, revDeriv_snd_comp, hrev2]
    simp
  have hcd : cartDeriv f = snd A A ≫ linearDagger (linearDagger f) := by
    rw [cartDeriv_eq_revDeriv, hrr]
    simp
  rw [hf.cartDeriv_eq] at hcd
  simpa using (congrArg (inrCart A A ≫ ·) hcd).symm

/-- Characterization of differential-linearity via the reverse derivative and linear dagger:
`IsDiffLinear f` holds if and only if `revDeriv f = snd A B ≫ linearDagger f` and
`linearDagger (linearDagger f) = f`. -/
theorem isDiffLinear_iff_revDeriv_and_linearDagger {A B : C} (f : A ⟶ B) :
    IsDiffLinear f ↔
      revDeriv f = snd A B ≫ linearDagger f ∧ linearDagger (linearDagger f) = f := by
  constructor
  · intro hf
    exact ⟨revDeriv_eq_snd_linearDagger hf, linearDagger_linearDagger hf⟩
  · rintro ⟨hrev, hdag⟩
    rw [isDiffLinear_iff, cartDeriv_eq_revDeriv, hrev, revDeriv_snd_comp]
    have hl : (inlCart A B ⊗ₘ 𝟙 A) ≫ (snd A B ⊗ₘ 𝟙 A) = snd A A ≫ inrCart B A := by
      ext <;> simp [inlCart_def, inrCart_def]
    simp only [Category.assoc, inrCart_snd, Category.comp_id]
    rw [← Category.assoc (inlCart A B ⊗ₘ 𝟙 A), hl, Category.assoc, ← linearDagger_def, hdag]

/-- The linear dagger of the identity morphism is the identity morphism. -/
@[simp]
theorem linearDagger_id (A : C) : linearDagger (𝟙 A) = 𝟙 A := by
  simp [linearDagger_def]

/-- The linear dagger of a zero morphism is zero. -/
@[simp]
theorem linearDagger_zero {A B : C} : linearDagger (0 : A ⟶ B) = 0 := by
  simp [linearDagger_def]

/-- `linearDagger` distributes over morphism addition. -/
@[simp]
theorem linearDagger_add {A B : C} (f g : A ⟶ B) :
    linearDagger (f + g) = linearDagger f + linearDagger g := by
  simp [linearDagger_def]

/-- Contravariant functoriality of `linearDagger` on composable differential-linear morphisms. -/
theorem linearDagger_comp {A B D : C} {f : A ⟶ B} {g : B ⟶ D}
    (hf : IsDiffLinear f) (hg : IsDiffLinear g) :
    linearDagger (f ≫ g) = linearDagger g ≫ linearDagger f := by
  rw [linearDagger_def, revDeriv_comp, revDeriv_eq_snd_linearDagger hg,
    revDeriv_eq_snd_linearDagger hf]
  simp [inrCart_def]

/-- The linear dagger of the first projection `fst A B` is the first injection `inlCart A B`. -/
@[simp]
theorem linearDagger_fst (A B : C) : linearDagger (fst A B) = inlCart A B := by
  simp [linearDagger_def]

/-- The linear dagger of the second projection `snd A B` is the second injection `inrCart A B`. -/
@[simp]
theorem linearDagger_snd (A B : C) : linearDagger (snd A B) = inrCart A B := by
  simp [linearDagger_def]

/-- The linear dagger of the first injection `inlCart A B` is the first projection `fst A B`. -/
@[simp]
theorem linearDagger_inlCart (A B : C) : linearDagger (inlCart A B) = fst A B := by
  simp [linearDagger_def]

/-- The linear dagger of the second injection `inrCart A B` is the second projection `snd A B`. -/
@[simp]
theorem linearDagger_inrCart (A B : C) : linearDagger (inrCart A B) = snd A B := by
  simp [linearDagger_def]

/-- The linear dagger of `toUnit A` is zero. -/
@[simp]
theorem linearDagger_toUnit (A : C) : linearDagger (toUnit A) = 0 := by
  simp [linearDagger_def]

/-- Linear dagger of a binary product pairing `lift f g` of differential-linear morphisms. -/
theorem linearDagger_lift {X A B : C} {f : X ⟶ A} {g : X ⟶ B}
    (hf : IsDiffLinear f) (hg : IsDiffLinear g) :
    linearDagger (lift f g) = fst A B ≫ linearDagger f + snd A B ≫ linearDagger g := by
  rw [← comp_inlCart_add_comp_inrCart f g, linearDagger_add,
    linearDagger_comp hf (IsDiffLinear.inlCart A B),
    linearDagger_comp hg (IsDiffLinear.inrCart A B),
    linearDagger_inlCart, linearDagger_inrCart]

/-- Postcomposing `revDeriv` with a differential-linear morphism `g` pulls cotangents back along
`linearDagger g`. -/
theorem revDeriv_comp_of_isDiffLinear_right {A B D : C} (f : A ⟶ B) {g : B ⟶ D}
    (hg : IsDiffLinear g) :
    revDeriv (f ≫ g) = (𝟙 A ⊗ₘ linearDagger g) ≫ revDeriv f := by
  rw [revDeriv_comp, revDeriv_eq_snd_linearDagger hg]
  have hl :
      lift (fst A D) (lift (fst A D ≫ f) (snd A D)) ≫ (𝟙 A ⊗ₘ (snd B D ≫ linearDagger g)) =
        𝟙 A ⊗ₘ linearDagger g := by
    ext <;> simp
  rw [← Category.assoc, hl]

/-- Precomposing `revDeriv` with a differential-linear morphism `f` pushes primal inputs forward by
`f` and postcomposes cotangents with `linearDagger f`. -/
theorem revDeriv_comp_of_isDiffLinear_left {A B D : C} {f : A ⟶ B} (hf : IsDiffLinear f)
    (g : B ⟶ D) :
    revDeriv (f ≫ g) = (f ⊗ₘ 𝟙 D) ≫ revDeriv g ≫ linearDagger f := by
  rw [revDeriv_comp, revDeriv_eq_snd_linearDagger hf]
  simp only [← Category.assoc, lift_map, Category.comp_id, lift_snd]
  have hl : lift (fst A D ≫ f) (snd A D) = f ⊗ₘ 𝟙 D := by ext <;> simp
  rw [hl, Category.assoc]

/-- `linearDagger` commutes with Cartesian product `⊗ₘ`. -/
@[simp]
theorem linearDagger_tensorHom {A₁ B₁ A₂ B₂ : C} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    linearDagger (f ⊗ₘ g) = linearDagger f ⊗ₘ linearDagger g := by
  rw [linearDagger_def, revDeriv_tensorHom]
  have hl :
      inrCart (A₁ ⊗ A₂) (B₁ ⊗ B₂) ≫ prodInterchange A₁ A₂ B₁ B₂ =
        inrCart A₁ B₁ ⊗ₘ inrCart A₂ B₂ := by
    ext <;> simp [inrCart_def]
  rw [← Category.assoc, hl, tensorHom_comp_tensorHom, ← linearDagger_def, ← linearDagger_def]

/-- `linearDagger` commutes with iterated Cartesian powers `homPow`. -/
@[simp]
theorem linearDagger_homPow {A B : C} (f : A ⟶ B) :
    ∀ k : ℕ, linearDagger (homPow f k) = homPow (linearDagger f) k
  | 0 => by simp
  | 1 => rfl
  | k + 2 => by simp [homPow_succ_succ, linearDagger_homPow f (k + 1)]

/-- Unitarity of the left unitor: `linearDagger (λ_ A).hom = (λ_ A).inv`. -/
@[simp]
theorem linearDagger_leftUnitor_hom (A : C) : linearDagger (λ_ A).hom = (λ_ A).inv := by
  rw [CartesianMonoidalCategory.leftUnitor_hom, linearDagger_snd, inrCart_def, ← toUnit_eq_zero]
  ext; simp

/-- Unitarity of the right unitor: `linearDagger (ρ_ A).hom = (ρ_ A).inv`. -/
@[simp]
theorem linearDagger_rightUnitor_hom (A : C) : linearDagger (ρ_ A).hom = (ρ_ A).inv := by
  rw [CartesianMonoidalCategory.rightUnitor_hom, linearDagger_fst, inlCart_def, ← toUnit_eq_zero]
  ext; simp

/-- Unitarity of the Cartesian braiding: `linearDagger (β_ A B).hom = (β_ A B).inv`. -/
@[simp]
theorem linearDagger_braiding_hom [BraidedCategory C] (A B : C) :
    linearDagger (β_ A B).hom = (β_ A B).inv := by
  rw [← CartesianMonoidalCategory.lift_snd_fst,
    linearDagger_lift (IsDiffLinear.snd A B) (IsDiffLinear.fst A B),
    linearDagger_snd, linearDagger_fst]
  ext <;> simp

/-- Unitarity of the Cartesian associator: `linearDagger (α_ A B D).hom = (α_ A B D).inv`. -/
@[simp]
theorem linearDagger_associator_hom (A B D : C) :
    linearDagger (α_ A B D).hom = (α_ A B D).inv := by
  have h : (α_ A B D).hom =
      lift (fst (A ⊗ B) D ≫ fst A B) (lift (fst (A ⊗ B) D ≫ snd A B) (snd (A ⊗ B) D)) := by
    ext <;> simp
  rw [h,
    linearDagger_lift ((IsDiffLinear.fst (A ⊗ B) D).comp (IsDiffLinear.fst A B))
      (((IsDiffLinear.fst (A ⊗ B) D).comp (IsDiffLinear.snd A B)).lift
        (IsDiffLinear.snd (A ⊗ B) D)),
    linearDagger_comp (IsDiffLinear.fst (A ⊗ B) D) (IsDiffLinear.fst A B),
    linearDagger_lift ((IsDiffLinear.fst (A ⊗ B) D).comp (IsDiffLinear.snd A B))
      (IsDiffLinear.snd (A ⊗ B) D),
    linearDagger_comp (IsDiffLinear.fst (A ⊗ B) D) (IsDiffLinear.snd A B)]
  ext <;> simp

/-- The linear dagger of the diagonal morphism `lift (𝟙 A) (𝟙 A)` is `fst A A + snd A A`. -/
theorem linearDagger_diag (A : C) :
    linearDagger (lift (𝟙 A) (𝟙 A)) = fst A A + snd A A := by
  rw [linearDagger_lift (IsDiffLinear.id A) (IsDiffLinear.id A), linearDagger_id,
    Category.comp_id, Category.comp_id]

/-- If `f : A ⟶ B` is a differential-linear isomorphism, then `linearDagger f : B ⟶ A` is also an
isomorphism with inverse `linearDagger (inv f)`. -/
theorem IsDiffLinear.isIso_linearDagger {A B : C} {f : A ⟶ B} [IsIso f] (hf : IsDiffLinear f) :
    IsIso (CategoryTheory.linearDagger f) :=
  ⟨⟨CategoryTheory.linearDagger (CategoryTheory.inv f),
    by rw [← linearDagger_comp hf.inv hf, IsIso.inv_hom_id, linearDagger_id],
    by rw [← linearDagger_comp hf hf.inv, IsIso.hom_inv_id, linearDagger_id]⟩⟩

/-- Bundled isomorphism `B ≅ A` induced by `linearDagger` on a differential-linear isomorphism
`f : A ⟶ B`. -/
@[expose]
noncomputable def IsDiffLinear.linearDaggerIso {A B : C} {f : A ⟶ B} [IsIso f]
    (hf : IsDiffLinear f) : B ≅ A where
  hom := CategoryTheory.linearDagger f
  inv := CategoryTheory.linearDagger (CategoryTheory.inv f)
  hom_inv_id := by rw [← linearDagger_comp hf.inv hf, IsIso.inv_hom_id, linearDagger_id]
  inv_hom_id := by rw [← linearDagger_comp hf hf.inv, IsIso.hom_inv_id, linearDagger_id]

/-- For a differential-linear isomorphism `f : A ⟶ B`, the categorical inverse of `linearDagger f`
equals `linearDagger (inv f)`. -/
theorem inv_linearDagger {A B : C} {f : A ⟶ B} [IsIso f] [IsIso (linearDagger f)]
    (hf : IsDiffLinear f) :
    inv (linearDagger f) = linearDagger (inv f) :=
  IsIso.inv_eq_of_hom_inv_id
    (by rw [← linearDagger_comp hf.inv hf, IsIso.inv_hom_id, linearDagger_id])

end LinearDagger

section LinearDaggerGroup

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianLeftAdditiveGroupCategory C]
  [CartesianReverseDerivativeCategory C]

/-- `linearDagger` commutes with morphism negation. -/
@[simp]
theorem linearDagger_neg {A B : C} (f : A ⟶ B) :
    linearDagger (-f) = -linearDagger f := by
  simp [linearDagger_def]

/-- `linearDagger` distributes over morphism subtraction. -/
@[simp]
theorem linearDagger_sub {A B : C} (f g : A ⟶ B) :
    linearDagger (f - g) = linearDagger f - linearDagger g := by
  simp [linearDagger_def]

end LinearDaggerGroup

end CategoryTheory
