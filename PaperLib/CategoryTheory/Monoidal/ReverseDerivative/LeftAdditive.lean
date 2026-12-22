module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Cartesian Left-Additive Categories, Additive Group Structure, and Iterated Cartesian Powers

This module develops the foundational algebra of Cartesian left-additive categories following
Blute, Cockett, and Seely (2009) and Cockett et al. (2019), formulated in diagrammatic composition
order `≫` over `CategoryTheory.CartesianMonoidalCategory`.

In a Cartesian left-additive category `C`, every morphism space `P ⟶ Q` carries a commutative
additive monoid structure such that precomposition `f ≫ -` and postcomposition with product
projections `- ≫ fst Q R`, `- ≫ snd Q R` are additive monoid homomorphisms, without requiring full
preadditivity (`(f + g) ≫ h = f ≫ h + g ≫ h` need not hold when `h` is nonlinear). We also provide
a diamond-free additive inverse extension `CartesianLeftAdditiveGroupCategory` whose induced
`AddCommGroup (P ⟶ Q)` instance has `.toAddCommMonoid` definitionally equal to
`CartesianLeftAdditiveCategory.homMonoid P Q`, together with `ofPreadditive`, Cartesian injection
maps `inlCart`, `inrCart`, and right-associated iterated Cartesian powers `objPow`, `homPow`, and
`powProj`.

## Main declarations

* `CategoryTheory.CartesianLeftAdditiveCategory`: Cartesian monoidal categories whose hom-sets carry
  `AddCommMonoid` structures compatible with precomposition (`comp_add`, `comp_zero`) and product
  projections (`add_fst`, `zero_fst`, `add_snd`, `zero_snd`).
* `CategoryTheory.CartesianLeftAdditiveCategory.ofPreadditive`: canonical
  `CartesianLeftAdditiveCategory` structure on any preadditive Cartesian monoidal category.
* `CategoryTheory.lift_add`, `CategoryTheory.lift_zero`, `CategoryTheory.tensorHom_add`,
  `CategoryTheory.tensorHom_zero`, `CategoryTheory.eq_zero_of_toUnit`: additivity of pairing and
  Cartesian product maps, and vanishing of morphisms into the terminal unit `𝟙_ C`.
* `CategoryTheory.inlCart`, `CategoryTheory.inrCart`,
  `CategoryTheory.fst_inlCart_add_snd_inrCart`: Cartesian injection morphisms
  `A ⟶ A ⊗ B` and `B ⟶ A ⊗ B` and their projection-injection decomposition of `𝟙 (A ⊗ B)`.
* `CategoryTheory.CartesianLeftAdditiveGroupCategory`,
  `CategoryTheory.CartesianLeftAdditiveGroupCategory.ofHomAddCommGroup`,
  `CategoryTheory.CartesianLeftAdditiveGroupCategory.ofNeg`: diamond-free abelian group structure on
  morphism spaces extending `CartesianLeftAdditiveCategory.homMonoid`, with precomposition,
  projection, pairing, and tensor negation/subtraction lemmas.
* `CategoryTheory.objPow`, `CategoryTheory.homPow`, `CategoryTheory.powProj`: iterated Cartesian
  object and morphism powers normalized so `objPow A 1 = A` and `objPow A 2 = A ⊗ A` definitionally,
  together with functoriality and head-projection naturality (`homPow_id`, `homPow_comp`,
  `homPow_powProj`).

## References

* Dan Shiebler, *Generalized Optimization: A First Step Towards Category Theoretic Learning
  Theory*, arXiv:2109.10262 (2021) (source licensed under CC BY 4.0).
-/

public section

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Cartesian left-additive categories -/

/-- A Cartesian monoidal category `C` is *Cartesian left-additive* if every morphism space `P ⟶ Q`
is an additive commutative monoid such that precomposition `f ≫ -` (left composition in
diagrammatic order) and postcomposition with Cartesian projections `- ≫ fst Q R` and
`- ≫ snd Q R` preserve addition and zero. -/
class CartesianLeftAdditiveCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] where
  /-- Each morphism space carries a commutative additive monoid structure. -/
  homMonoid : ∀ P Q : C, AddCommMonoid (P ⟶ Q) := by infer_instance
  /-- Precomposition distributes over morphism addition. -/
  comp_add : ∀ {P Q R : C} (f : P ⟶ Q) (g g' : Q ⟶ R),
    f ≫ (g + g') = f ≫ g + f ≫ g' := by cat_disch
  /-- Precomposition with a zero morphism vanishes. -/
  comp_zero : ∀ {P Q R : C} (f : P ⟶ Q), f ≫ (0 : Q ⟶ R) = 0 := by cat_disch
  /-- Postcomposition with the first Cartesian projection distributes over addition. -/
  add_fst : ∀ {P Q R : C} (f g : P ⟶ Q ⊗ R),
    (f + g) ≫ fst Q R = f ≫ fst Q R + g ≫ fst Q R := by cat_disch
  /-- Postcomposition of zero with the first Cartesian projection vanishes. -/
  zero_fst : ∀ {P Q R : C}, (0 : P ⟶ Q ⊗ R) ≫ fst Q R = 0 := by cat_disch
  /-- Postcomposition with the second Cartesian projection distributes over addition. -/
  add_snd : ∀ {P Q R : C} (f g : P ⟶ Q ⊗ R),
    (f + g) ≫ snd Q R = f ≫ snd Q R + g ≫ snd Q R := by cat_disch
  /-- Postcomposition of zero with the second Cartesian projection vanishes. -/
  zero_snd : ∀ {P Q R : C}, (0 : P ⟶ Q ⊗ R) ≫ snd Q R = 0 := by cat_disch

attribute [instance_reducible, instance] CartesianLeftAdditiveCategory.homMonoid
attribute [reassoc, simp] CartesianLeftAdditiveCategory.comp_add
attribute [reassoc, simp] CartesianLeftAdditiveCategory.comp_zero
attribute [reassoc, simp] CartesianLeftAdditiveCategory.add_fst
attribute [reassoc (attr := simp)] CartesianLeftAdditiveCategory.zero_fst
attribute [reassoc, simp] CartesianLeftAdditiveCategory.add_snd
attribute [reassoc (attr := simp)] CartesianLeftAdditiveCategory.zero_snd

export CartesianLeftAdditiveCategory (comp_add comp_add_assoc comp_zero comp_zero_assoc
  add_fst add_fst_assoc zero_fst zero_fst_assoc add_snd add_snd_assoc zero_snd zero_snd_assoc)

/-- Every preadditive Cartesian monoidal category is canonically Cartesian left-additive. -/
@[expose, instance_reducible]
def CartesianLeftAdditiveCategory.ofPreadditive
    (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [Preadditive C] :
    CartesianLeftAdditiveCategory C where
  homMonoid _ _ := inferInstance
  comp_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  comp_zero _ := Limits.comp_zero
  add_fst _ _ := Preadditive.add_comp _ _ _ _ _ _
  zero_fst := Limits.zero_comp
  add_snd _ _ := Preadditive.add_comp _ _ _ _ _ _
  zero_snd := Limits.zero_comp

section LeftAdditive

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C]

/-- Pairing distributes componentwise over morphism addition. -/
@[simp]
theorem lift_add {P Q R : C} (f₁ f₂ : P ⟶ Q) (g₁ g₂ : P ⟶ R) :
    lift (f₁ + f₂) (g₁ + g₂) = lift f₁ g₁ + lift f₂ g₂ := by
  ext <;> simp

/-- Pairing two zero morphisms produces the zero morphism into the Cartesian product. -/
@[simp]
theorem lift_zero {P Q R : C} : lift (0 : P ⟶ Q) (0 : P ⟶ R) = 0 := by
  ext <;> simp

/-- The Cartesian product of morphisms distributes componentwise over addition. -/
@[simp]
theorem tensorHom_add {P₁ Q₁ P₂ Q₂ : C} (f₁ f₂ : P₁ ⟶ Q₁) (g₁ g₂ : P₂ ⟶ Q₂) :
    (f₁ + f₂) ⊗ₘ (g₁ + g₂) = (f₁ ⊗ₘ g₁) + (f₂ ⊗ₘ g₂) := by
  ext <;> simp

/-- Left-component addition formula for `⊗ₘ` in a Cartesian left-additive category. -/
theorem tensorHom_add_left {P₁ Q₁ P₂ Q₂ : C} (f₁ f₂ : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    (f₁ + f₂) ⊗ₘ g = (f₁ ⊗ₘ g) + (f₂ ⊗ₘ 0) := by
  simpa using tensorHom_add f₁ f₂ g 0

/-- Right-component addition formula for `⊗ₘ` in a Cartesian left-additive category. -/
theorem tensorHom_add_right {P₁ Q₁ P₂ Q₂ : C} (f : P₁ ⟶ Q₁) (g₁ g₂ : P₂ ⟶ Q₂) :
    f ⊗ₘ (g₁ + g₂) = (f ⊗ₘ g₁) + (0 ⊗ₘ g₂) := by
  simpa using tensorHom_add f 0 g₁ g₂

/-- The Cartesian product of two zero morphisms is the zero morphism. -/
@[simp]
theorem tensorHom_zero {P₁ Q₁ P₂ Q₂ : C} : (0 : P₁ ⟶ Q₁) ⊗ₘ (0 : P₂ ⟶ Q₂) = 0 := by
  ext <;> simp

/-- Every morphism into the terminal unit `𝟙_ C` equals `0` by terminal uniqueness. -/
theorem eq_zero_of_toUnit {P : C} (f : P ⟶ 𝟙_ C) : f = 0 :=
  toUnit_unique f 0

/-- The canonical terminal projection `toUnit P : P ⟶ 𝟙_ C` equals `0`. -/
theorem toUnit_eq_zero (P : C) : toUnit P = 0 :=
  eq_zero_of_toUnit (toUnit P)

/-! ### 2. Cartesian injection morphisms -/

/-- The first Cartesian injection `⟨𝟙 A, 0⟩ : A ⟶ A ⊗ B`. -/
@[expose]
def inlCart (A B : C) : A ⟶ A ⊗ B :=
  lift (𝟙 A) 0

/-- The second Cartesian injection `⟨0, 𝟙 B⟩ : B ⟶ A ⊗ B`. -/
@[expose]
def inrCart (A B : C) : B ⟶ A ⊗ B :=
  lift 0 (𝟙 B)

/-- Definitional unfolding of `inlCart`. -/
theorem inlCart_def (A B : C) : inlCart A B = lift (𝟙 A) 0 := rfl

/-- Definitional unfolding of `inrCart`. -/
theorem inrCart_def (A B : C) : inrCart A B = lift 0 (𝟙 B) := rfl

@[reassoc (attr := simp)]
theorem inlCart_fst (A B : C) : inlCart A B ≫ fst A B = 𝟙 A := by
  simp [inlCart_def]

@[reassoc (attr := simp)]
theorem inlCart_snd (A B : C) : inlCart A B ≫ snd A B = 0 := by
  simp [inlCart_def]

@[reassoc (attr := simp)]
theorem inrCart_fst (A B : C) : inrCart A B ≫ fst A B = 0 := by
  simp [inrCart_def]

@[reassoc (attr := simp)]
theorem inrCart_snd (A B : C) : inrCart A B ≫ snd A B = 𝟙 B := by
  simp [inrCart_def]

/-- Postcomposing a morphism `f : X ⟶ A` with `inlCart A B` gives `lift f 0`. -/
@[reassoc]
theorem comp_inlCart {X A : C} (f : X ⟶ A) (B : C) : f ≫ inlCart A B = lift f 0 := by
  rw [inlCart_def, comp_lift, Category.comp_id, comp_zero]

/-- Postcomposing a morphism `g : X ⟶ B` with `inrCart A B` gives `lift 0 g`. -/
@[reassoc]
theorem comp_inrCart (A : C) {X B : C} (g : X ⟶ B) : g ≫ inrCart A B = lift 0 g := by
  rw [inrCart_def, comp_lift, comp_zero, Category.comp_id]

/-- First injection `inlCart` preserves addition under postcomposition. -/
@[reassoc, simp]
theorem add_inlCart {X A B : C} (f₁ f₂ : X ⟶ A) :
    (f₁ + f₂) ≫ inlCart A B = f₁ ≫ inlCart A B + f₂ ≫ inlCart A B := by
  ext <;> simp

/-- First injection `inlCart` preserves zero under postcomposition. -/
@[reassoc, simp]
theorem zero_inlCart (X A B : C) : (0 : X ⟶ A) ≫ inlCart A B = 0 := by
  ext <;> simp

/-- Second injection `inrCart` preserves addition under postcomposition. -/
@[reassoc, simp]
theorem add_inrCart {X A B : C} (g₁ g₂ : X ⟶ B) :
    (g₁ + g₂) ≫ inrCart A B = g₁ ≫ inrCart A B + g₂ ≫ inrCart A B := by
  ext <;> simp

/-- Second injection `inrCart` preserves zero under postcomposition. -/
@[reassoc, simp]
theorem zero_inrCart (X A B : C) : (0 : X ⟶ B) ≫ inrCart A B = 0 := by
  ext <;> simp

/-- The projections and Cartesian injections resolve the identity on `A ⊗ B`. -/
@[reassoc, simp]
theorem fst_inlCart_add_snd_inrCart (A B : C) :
    fst A B ≫ inlCart A B + snd A B ≫ inrCart A B = 𝟙 (A ⊗ B) := by
  ext <;> simp

/-- Decomposing a paired morphism `lift f g` via the Cartesian injections `inlCart` and
`inrCart`. -/
theorem comp_inlCart_add_comp_inrCart {X A B : C} (f : X ⟶ A) (g : X ⟶ B) :
    f ≫ inlCart A B + g ≫ inrCart A B = lift f g := by
  ext <;> simp

/-- Every morphism `f : X ⟶ A ⊗ B` decomposes as
`(f ≫ fst A B) ≫ inlCart A B + (f ≫ snd A B) ≫ inrCart A B`. -/
theorem comp_fst_inlCart_add_comp_snd_inrCart {X A B : C} (f : X ⟶ A ⊗ B) :
    (f ≫ fst A B) ≫ inlCart A B + (f ≫ snd A B) ≫ inrCart A B = f := by
  rw [comp_inlCart_add_comp_inrCart, lift_comp_fst_snd]

end LeftAdditive

/-! ### 3. Diamond-free Cartesian left-additive group categories -/

/-- Extension of a `CartesianLeftAdditiveCategory` equipping every morphism space `P ⟶ Q` with
additive inverses, subtraction, and `ℤ`-scalar multiplication so that the induced
`AddCommGroup (P ⟶ Q)` instance extends `CartesianLeftAdditiveCategory.homMonoid P Q` with
definitional equality on `.toAddCommMonoid`. -/
class CartesianLeftAdditiveGroupCategory (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] [CartesianLeftAdditiveCategory C] where
  /-- Negation on morphism spaces. -/
  homNeg : ∀ P Q : C, Neg (P ⟶ Q) := by infer_instance
  /-- Subtraction on morphism spaces. -/
  homSub : ∀ P Q : C, Sub (P ⟶ Q) := by infer_instance
  /-- Integer scalar multiplication on morphism spaces. -/
  homZSMul : ∀ P Q : C, SMul ℤ (P ⟶ Q) := by infer_instance
  /-- Subtraction equals addition of the additive inverse. -/
  sub_eq_add_neg : ∀ {P Q : C} (f g : P ⟶ Q),
    @Sub.sub (P ⟶ Q) (homSub P Q) f g =
      f + @Neg.neg (P ⟶ Q) (homNeg P Q) g := by intros; rfl
  /-- Left additive inverse cancellation `-f + f = 0`. -/
  neg_add_cancel : ∀ {P Q : C} (f : P ⟶ Q),
    @Neg.neg (P ⟶ Q) (homNeg P Q) f + f = 0 := by cat_disch
  /-- Zero integer scalar multiple vanishes. -/
  zsmul_zero' : ∀ {P Q : C} (f : P ⟶ Q),
    @SMul.smul ℤ (P ⟶ Q) (homZSMul P Q) 0 f = 0 := by intros; rfl
  /-- Successor integer scalar multiple unfolds additively. -/
  zsmul_succ' : ∀ {P Q : C} (n : ℕ) (f : P ⟶ Q),
    @SMul.smul ℤ (P ⟶ Q) (homZSMul P Q) (Int.ofNat n.succ) f =
      @SMul.smul ℤ (P ⟶ Q) (homZSMul P Q) (Int.ofNat n) f + f := by intros; rfl
  /-- Negative integer scalar multiple unfolds via negation. -/
  zsmul_neg' : ∀ {P Q : C} (n : ℕ) (f : P ⟶ Q),
    @SMul.smul ℤ (P ⟶ Q) (homZSMul P Q) (Int.negSucc n) f =
      @Neg.neg (P ⟶ Q) (homNeg P Q)
        (@SMul.smul ℤ (P ⟶ Q) (homZSMul P Q) (Int.ofNat n.succ) f) := by intros; rfl

/-- The induced abelian group structure on `P ⟶ Q`, whose underlying `AddCommMonoid` is
definitionally `CartesianLeftAdditiveCategory.homMonoid P Q`. -/
@[instance_reducible]
instance CartesianLeftAdditiveGroupCategory.homAddCommGroup
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C] [CartesianLeftAdditiveGroupCategory C]
    (P Q : C) : AddCommGroup (P ⟶ Q) :=
  { CartesianLeftAdditiveCategory.homMonoid P Q with
    neg := (CartesianLeftAdditiveGroupCategory.homNeg P Q).neg
    sub := (CartesianLeftAdditiveGroupCategory.homSub P Q).sub
    zsmul := (CartesianLeftAdditiveGroupCategory.homZSMul P Q).smul
    sub_eq_add_neg := CartesianLeftAdditiveGroupCategory.sub_eq_add_neg
    neg_add_cancel := CartesianLeftAdditiveGroupCategory.neg_add_cancel
    zsmul_zero' := CartesianLeftAdditiveGroupCategory.zsmul_zero'
    zsmul_succ' := CartesianLeftAdditiveGroupCategory.zsmul_succ'
    zsmul_neg' := CartesianLeftAdditiveGroupCategory.zsmul_neg' }

/-- Construct `CartesianLeftAdditiveGroupCategory C` on a concrete category whose morphism spaces
already carry `AddCommGroup` instances compatible with
`CartesianLeftAdditiveCategory.homMonoid`. -/
@[expose, instance_reducible]
def CartesianLeftAdditiveGroupCategory.ofHomAddCommGroup
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C]
    (G : ∀ P Q : C, AddCommGroup (P ⟶ Q) := by infer_instance)
    (hG : ∀ P Q : C, (G P Q).toAddCommMonoid =
      CartesianLeftAdditiveCategory.homMonoid P Q := by intros; rfl) :
    CartesianLeftAdditiveGroupCategory C where
  homNeg P Q := (G P Q).toNeg
  homSub P Q := (G P Q).toSub
  homZSMul P Q := (G P Q).toZSMul.toSMul
  sub_eq_add_neg {P Q} f g :=
    (@SubNegMonoid.sub_eq_add_neg (P ⟶ Q) (G P Q).toSubNegMonoid f g).trans <|
      congrArg (fun M : AddCommMonoid (P ⟶ Q) ↦
        @HAdd.hAdd _ _ _ (@instHAdd _ M.toAdd) f ((G P Q).neg g)) (hG P Q)
  neg_add_cancel {P Q} f :=
    (congrArg (fun M : AddCommMonoid (P ⟶ Q) ↦
        @HAdd.hAdd _ _ _ (@instHAdd _ M.toAdd) ((G P Q).neg f) f) (hG P Q)).symm.trans <|
      (@AddGroup.neg_add_cancel (P ⟶ Q) (G P Q).toAddGroup f).trans <|
        congrArg (fun M : AddCommMonoid (P ⟶ Q) ↦
          @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ M.toZero)) (hG P Q)
  zsmul_zero' {P Q} f :=
    (@SubNegMonoid.zsmul_zero' (P ⟶ Q) (G P Q).toSubNegMonoid f).trans <|
      congrArg (fun M : AddCommMonoid (P ⟶ Q) ↦
        @OfNat.ofNat _ 0 (@Zero.toOfNat0 _ M.toZero)) (hG P Q)
  zsmul_succ' {P Q} n f :=
    (@SubNegMonoid.zsmul_succ' (P ⟶ Q) (G P Q).toSubNegMonoid n f).trans <|
      congrArg (fun M : AddCommMonoid (P ⟶ Q) ↦
        @HAdd.hAdd _ _ _ (@instHAdd _ M.toAdd) ((G P Q).zsmul (Int.ofNat n) f) f) (hG P Q)
  zsmul_neg' {P Q} n f :=
    @SubNegMonoid.zsmul_neg' (P ⟶ Q) (G P Q).toSubNegMonoid n f

/-- Construct `CartesianLeftAdditiveGroupCategory C` solely from a negation operation satisfying
`neg f + f = 0`, defining subtraction by `f + neg g` and `ℤ`-action via `zsmulRec`. -/
@[expose, instance_reducible]
def CartesianLeftAdditiveGroupCategory.ofNeg
    {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [CartesianLeftAdditiveCategory C]
    (neg : ∀ {P Q : C}, (P ⟶ Q) → (P ⟶ Q))
    (neg_add_cancel : ∀ {P Q : C} (f : P ⟶ Q), neg f + f = 0) :
    CartesianLeftAdditiveGroupCategory C where
  homNeg _ _ := ⟨neg⟩
  homSub _ _ := ⟨fun f g ↦ f + neg g⟩
  homZSMul P Q := ⟨@zsmulRec (P ⟶ Q) inferInstance inferInstance ⟨neg⟩ (fun n f ↦ n • f)⟩
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel := neg_add_cancel
  zsmul_zero' f := by simp [zsmulRec]
  zsmul_succ' n f := by simp [zsmulRec, succ_nsmul]
  zsmul_neg' _ _ := rfl

section LeftAdditiveGroup

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditiveCategory C] [CartesianLeftAdditiveGroupCategory C]

/-- Precomposition commutes with morphism negation. -/
@[reassoc, simp]
theorem comp_neg {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R) : f ≫ (-g) = -(f ≫ g) :=
  eq_neg_of_add_eq_zero_left (by rw [← comp_add, neg_add_cancel, comp_zero])

/-- Precomposition distributes over morphism subtraction. -/
@[reassoc, simp]
theorem comp_sub {P Q R : C} (f : P ⟶ Q) (g g' : Q ⟶ R) :
    f ≫ (g - g') = f ≫ g - f ≫ g' := by
  rw [sub_eq_add_neg, comp_add, comp_neg, ← sub_eq_add_neg]

/-- Postcomposition with the first Cartesian projection commutes with negation. -/
@[reassoc, simp]
theorem neg_fst {P Q R : C} (f : P ⟶ Q ⊗ R) : (-f) ≫ fst Q R = -(f ≫ fst Q R) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_fst, neg_add_cancel, zero_fst])

/-- Postcomposition with the second Cartesian projection commutes with negation. -/
@[reassoc, simp]
theorem neg_snd {P Q R : C} (f : P ⟶ Q ⊗ R) : (-f) ≫ snd Q R = -(f ≫ snd Q R) :=
  eq_neg_of_add_eq_zero_left (by rw [← add_snd, neg_add_cancel, zero_snd])

/-- Postcomposition with the first Cartesian projection distributes over subtraction. -/
@[reassoc, simp]
theorem sub_fst {P Q R : C} (f g : P ⟶ Q ⊗ R) :
    (f - g) ≫ fst Q R = f ≫ fst Q R - g ≫ fst Q R := by
  rw [sub_eq_add_neg, add_fst, neg_fst, ← sub_eq_add_neg]

/-- Postcomposition with the second Cartesian projection distributes over subtraction. -/
@[reassoc, simp]
theorem sub_snd {P Q R : C} (f g : P ⟶ Q ⊗ R) :
    (f - g) ≫ snd Q R = f ≫ snd Q R - g ≫ snd Q R := by
  rw [sub_eq_add_neg, add_snd, neg_snd, ← sub_eq_add_neg]

/-- Pairing commutes componentwise with morphism negation. -/
@[simp]
theorem lift_neg {P Q R : C} (f : P ⟶ Q) (g : P ⟶ R) :
    lift (-f) (-g) = -lift f g := by
  ext <;> simp

/-- Pairing distributes componentwise over morphism subtraction. -/
@[simp]
theorem lift_sub {P Q R : C} (f₁ f₂ : P ⟶ Q) (g₁ g₂ : P ⟶ R) :
    lift (f₁ - f₂) (g₁ - g₂) = lift f₁ g₁ - lift f₂ g₂ := by
  ext <;> simp

/-- The Cartesian product of negated morphisms is the negation of their Cartesian product. -/
@[simp]
theorem tensorHom_neg {P₁ Q₁ P₂ Q₂ : C} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂) :
    (-f) ⊗ₘ (-g) = -(f ⊗ₘ g) := by
  ext <;> simp

/-- The Cartesian product of morphisms distributes componentwise over subtraction. -/
@[simp]
theorem tensorHom_sub {P₁ Q₁ P₂ Q₂ : C} (f₁ f₂ : P₁ ⟶ Q₁) (g₁ g₂ : P₂ ⟶ Q₂) :
    (f₁ - f₂) ⊗ₘ (g₁ - g₂) = (f₁ ⊗ₘ g₁) - (f₂ ⊗ₘ g₂) := by
  ext <;> simp

end LeftAdditiveGroup

/-! ### 4. Iterated Cartesian powers -/

section CartesianPowers

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Right-associated `k`-fold Cartesian power `A^k` of an object `A`, normalized so that
`objPow A 0 = 𝟙_ C`, `objPow A 1 = A`, and `objPow A 2 = A ⊗ A` definitionally. -/
@[expose]
def objPow (A : C) : ℕ → C
  | 0 => 𝟙_ C
  | 1 => A
  | k + 2 => A ⊗ objPow A (k + 1)

/-- Definitional recursion formula for `objPow`. -/
theorem objPow_def (A : C) (k : ℕ) :
    objPow A k = match k with
      | 0 => 𝟙_ C
      | 1 => A
      | k + 2 => A ⊗ objPow A (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem objPow_zero (A : C) : objPow A 0 = 𝟙_ C := rfl

@[simp, grind =]
theorem objPow_one (A : C) : objPow A 1 = A := rfl

@[simp high, grind =]
theorem objPow_two (A : C) : objPow A 2 = A ⊗ A := rfl

@[simp, grind =]
theorem objPow_succ_succ (A : C) (k : ℕ) : objPow A (k + 2) = A ⊗ objPow A (k + 1) := rfl

/-- Right-associated `k`-fold Cartesian power `f^k : objPow A k ⟶ objPow B k` of a morphism
`f : A ⟶ B`. -/
@[expose]
def homPow {A B : C} (f : A ⟶ B) : (k : ℕ) → (objPow A k ⟶ objPow B k)
  | 0 => 𝟙 (𝟙_ C)
  | 1 => f
  | k + 2 => f ⊗ₘ homPow f (k + 1)

/-- Definitional recursion formula for `homPow`. -/
theorem homPow_def {A B : C} (f : A ⟶ B) (k : ℕ) :
    homPow f k = match k with
      | 0 => 𝟙 (𝟙_ C)
      | 1 => f
      | k + 2 => f ⊗ₘ homPow f (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =]
theorem homPow_zero {A B : C} (f : A ⟶ B) : homPow f 0 = 𝟙 (𝟙_ C) := rfl

@[simp, grind =]
theorem homPow_one {A B : C} (f : A ⟶ B) : homPow f 1 = f := rfl

@[simp high, grind =]
theorem homPow_two {A B : C} (f : A ⟶ B) : homPow f 2 = f ⊗ₘ f := rfl

@[simp, grind =]
theorem homPow_succ_succ {A B : C} (f : A ⟶ B) (k : ℕ) :
    homPow f (k + 2) = f ⊗ₘ homPow f (k + 1) := rfl

/-- The `k`-fold Cartesian power of an identity morphism is the identity on `objPow A k`. -/
@[simp]
theorem homPow_id (A : C) : ∀ k : ℕ, homPow (𝟙 A) k = 𝟙 (objPow A k)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp [homPow_succ_succ, homPow_id A (k + 1)]

/-- The `k`-fold Cartesian power of a composite morphism factors as the composite of `k`-fold
Cartesian powers. -/
@[reassoc, simp]
theorem homPow_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    ∀ k : ℕ, homPow (f ≫ g) k = homPow f k ≫ homPow g k
  | 0 => by simp
  | 1 => rfl
  | k + 2 => by simp [homPow_succ_succ, homPow_comp f g (k + 1)]

/-- Iterated Cartesian powers preserve isomorphisms. -/
instance instIsIsoHomPow {A B : C} (f : A ⟶ B) [IsIso f] : ∀ k : ℕ, IsIso (homPow f k)
  | 0 => inferInstanceAs (IsIso (𝟙 (𝟙_ C)))
  | 1 => ‹IsIso f›
  | k + 2 =>
    have : IsIso (homPow f (k + 1)) := instIsIsoHomPow f (k + 1)
    inferInstanceAs (IsIso (f ⊗ₘ homPow f (k + 1)))

/-- The inverse of `homPow f k` for an isomorphism `f` is `homPow (inv f) k`. -/
@[simp]
theorem inv_homPow {A B : C} (f : A ⟶ B) [IsIso f] (k : ℕ) :
    inv (homPow f k) = homPow (inv f) k :=
  IsIso.inv_eq_of_hom_inv_id (by rw [← homPow_comp, IsIso.hom_inv_id, homPow_id])

/-- Canonical head projection `objPow A (k + 1) ⟶ A`, equal to `𝟙 A` at `k = 0` and
`fst A (objPow A (k + 1))` at `k + 1`. -/
@[expose]
def powProj (A : C) : (k : ℕ) → (objPow A (k + 1) ⟶ A)
  | 0 => 𝟙 A
  | k + 1 => fst A (objPow A (k + 1))

/-- Definitional recursion formula for `powProj`. -/
theorem powProj_def (A : C) (k : ℕ) :
    powProj A k = match k with
      | 0 => 𝟙 A
      | k + 1 => fst A (objPow A (k + 1)) := by
  cases k <;> rfl

@[simp, grind =]
theorem powProj_zero (A : C) : powProj A 0 = 𝟙 A := rfl

@[simp, grind =]
theorem powProj_succ (A : C) (k : ℕ) : powProj A (k + 1) = fst A (objPow A (k + 1)) := rfl

/-- Naturality of the head projection `powProj` with respect to `homPow`. -/
@[reassoc (attr := simp)]
theorem homPow_powProj {A B : C} (f : A ⟶ B) :
    ∀ k : ℕ, homPow f (k + 1) ≫ powProj B k = powProj A k ≫ f
  | 0 => by simp
  | k + 1 => by simp

end CartesianPowers

end CategoryTheory
