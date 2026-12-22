module

public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Semiadditive Symmetric Monoidal Categories, Endofunctor Interchange, and Permutation Braidings

In differential category theory and categorical linear logic (Blute, Cockett, and Seely 2006;
Blute, Cockett, Lemay, and Seely 2020), an *additive symmetric monoidal category* is a symmetric
monoidal category enriched over commutative monoids rather than abelian groups, accommodating
additively idempotent models such as the category `RelCat` of sets and binary relations alongside
preadditive module categories.

This module develops:
1. **Semiadditive (`CommMon`-enriched) categories (`CategoryTheory.SemiadditiveCategory`)**:
   morphism `AddCommMonoid` enrichment with bilinear composition, finite-sum bilinearity, a
   diamond-free `Limits.HasZeroMorphisms` instance, an automatic low-priority bridge from
   `CategoryTheory.Preadditive`, opposite and functor category instances, and the concrete
   idempotent union enrichment on `CategoryTheory.RelCat` (which fails additive cancellation).
2. **Semiadditive monoidal categories (`CategoryTheory.MonoidalSemiadditive`)**:
   bilinearity of whiskering and tensor products of morphisms over `0`, `+`, and finite sums, an
   automatic bridge from `CategoryTheory.MonoidalPreadditive`, opposite preservation, and the
   Cartesian-set-product symmetric monoidal semiadditive structure on `RelCat`.
3. **Pointwise monoidal and horizontal composition on endofunctors**:
   pointwise tensor product `CategoryTheory.functorTensorObj`, `CategoryTheory.natTensor`,
   left-application horizontal composition `CategoryTheory.natBullet` (`α • β`), their middle-four
   distributive interchange `(α ⊗ β) • δ = (α • δ) ⊗ (β • δ)`, and monoidal square-whiskering
   transfer lemmas.
4. **Iterated tensor tuples, object powers, and permutation braidings**:
   left-associated `n`-fold tensor products `CategoryTheory.tensorTuple` and
   `CategoryTheory.tensorPowObj`, associativity isomorphisms `CategoryTheory.tensorPowAddIso`, and
   recursive symmetric-monoidal permutation braidings `CategoryTheory.permBraiding` with identity
   normalization and naturality.

## Main declarations

- `CategoryTheory.SemiadditiveCategory` (`instHasZeroMorphisms`, `comp_sum`, `sum_comp`,
  `instOpposite`, `instFunctor`), `CategoryTheory.Preadditive.instSemiadditiveCategory`,
  `CategoryTheory.RelCat.instSemiadditiveCategory`,
  `CategoryTheory.RelCat.exists_not_add_left_cancel`: semiadditive categories and `RelCat`.
- `CategoryTheory.MonoidalSemiadditive` (`tensor_zero`, `zero_tensor`, `tensor_add`, `add_tensor`,
  `whiskerLeft_sum`, `sum_whiskerRight`, `tensor_sum`, `sum_tensor`, `instOpposite`),
  `CategoryTheory.MonoidalPreadditive.instMonoidalSemiadditive`,
  `CategoryTheory.RelCat.prodMonoidalCategory`, `CategoryTheory.RelCat.prodSymmetricCategory`,
  `CategoryTheory.RelCat.prodMonoidalSemiadditive`: monoidal semiadditivity and `RelCat` tensor.
- `CategoryTheory.functorTensorObj`, `CategoryTheory.natTensor`, `CategoryTheory.functorTensorUnit`,
  `CategoryTheory.natBullet`, `CategoryTheory.natTensor_natBullet`,
  `CategoryTheory.MonoidalCategory.whiskerRight_comm_sq`,
  `CategoryTheory.MonoidalCategory.whiskerLeft_comm_sq`,
  `CategoryTheory.natBullet_whiskerRight_comm_sq`, `CategoryTheory.natBullet_whiskerLeft_comm_sq`:
  pointwise tensor and horizontal composition calculus for natural transformations.
- `CategoryTheory.tensorTuple`, `CategoryTheory.tensorTupleMap`, `CategoryTheory.tensorPowObj`,
  `CategoryTheory.tensorPowMap`, `CategoryTheory.tensorPowAddIso`, `CategoryTheory.permBraiding`,
  `CategoryTheory.permBraidingPow`: iterated tensor tuples, powers, and permutation braidings.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

namespace CategoryTheory

open Category MonoidalCategory Opposite

/-! ### 1. Semiadditive (`CommMon`-enriched) categories -/

/-- A category `C` is *semiadditive* (or enriched over commutative monoids) if every morphism space
`P ⟶ Q` carries a commutative additive monoid structure such that composition distributes over
addition and preserves zero on both sides. -/
class SemiadditiveCategory (C : Type u) [Category.{v} C] where
  /-- Each morphism space carries an additive commutative monoid structure. -/
  homAddCommMonoid : ∀ P Q : C, AddCommMonoid (P ⟶ Q) := by infer_instance
  /-- Postcomposition of a zero morphism vanishes. -/
  zero_comp : ∀ {P Q R : C} (f : Q ⟶ R), (0 : P ⟶ Q) ≫ f = 0 := by cat_disch
  /-- Precomposition with a zero morphism vanishes. -/
  comp_zero : ∀ {P Q R : C} (f : P ⟶ Q), f ≫ (0 : Q ⟶ R) = 0 := by cat_disch
  /-- Composition distributes over addition on the left. -/
  add_comp : ∀ {P Q R : C} (f f' : P ⟶ Q) (g : Q ⟶ R),
    (f + f') ≫ g = f ≫ g + f' ≫ g := by cat_disch
  /-- Composition distributes over addition on the right. -/
  comp_add : ∀ {P Q R : C} (f : P ⟶ Q) (g g' : Q ⟶ R),
    f ≫ (g + g') = f ≫ g + f ≫ g' := by cat_disch

attribute [instance_reducible, instance] SemiadditiveCategory.homAddCommMonoid
attribute [reassoc, simp] SemiadditiveCategory.add_comp
attribute [reassoc, simp] SemiadditiveCategory.comp_add

/-- Every semiadditive category has zero morphisms compatible with its additive monoid structure. -/
instance (priority := 100) SemiadditiveCategory.instHasZeroMorphisms
    {C : Type u} [Category.{v} C] [SemiadditiveCategory C] : Limits.HasZeroMorphisms C where
  zero P Q := (SemiadditiveCategory.homAddCommMonoid P Q).toZero
  comp_zero f _ := SemiadditiveCategory.comp_zero f
  zero_comp _ _ _ f := SemiadditiveCategory.zero_comp f

/-- Every preadditive category is semiadditive with definitionally matching `AddCommMonoid` and
`Zero` instances on morphism spaces. -/
instance (priority := 100) Preadditive.instSemiadditiveCategory
    {C : Type u} [Category.{v} C] [Preadditive C] : SemiadditiveCategory C where
  homAddCommMonoid P Q := (Preadditive.homGroup P Q).toAddCommMonoid
  zero_comp f := Limits.zero_comp (f := f)
  comp_zero f := Limits.comp_zero (f := f)
  add_comp f f' g := Preadditive.add_comp _ _ _ f f' g
  comp_add f g g' := Preadditive.comp_add _ _ _ f g g'

namespace SemiadditiveCategory

section Basic

variable {C : Type u} [Category.{v} C] [SemiadditiveCategory C]

/-- Precomposition `g ↦ f ≫ g` as an `AddMonoidHom`. -/
def leftCompAddHom {P Q : C} (R : C) (f : P ⟶ Q) : (Q ⟶ R) →+ (P ⟶ R) where
  toFun g := f ≫ g
  map_zero' := comp_zero f
  map_add' g g' := comp_add f g g'

/-- Postcomposition `f ↦ f ≫ g` as an `AddMonoidHom`. -/
def rightCompAddHom (P : C) {Q R : C} (g : Q ⟶ R) : (P ⟶ Q) →+ (P ⟶ R) where
  toFun f := f ≫ g
  map_zero' := zero_comp g
  map_add' f f' := add_comp f f' g

/-- Precomposition distributes over finite sums in a semiadditive category. -/
@[reassoc]
theorem comp_sum {P Q R : C} {J : Type*} (s : Finset J) (f : P ⟶ Q) (g : J → (Q ⟶ R)) :
    (f ≫ ∑ j ∈ s, g j) = ∑ j ∈ s, f ≫ g j :=
  map_sum (leftCompAddHom R f) g s

/-- Postcomposition distributes over finite sums in a semiadditive category. -/
@[reassoc]
theorem sum_comp {P Q R : C} {J : Type*} (s : Finset J) (f : J → (P ⟶ Q)) (g : Q ⟶ R) :
    (∑ j ∈ s, f j) ≫ g = ∑ j ∈ s, f j ≫ g :=
  map_sum (rightCompAddHom P g) f s

/-- The opposite of a semiadditive category is semiadditive. -/
instance instOpposite : SemiadditiveCategory Cᵒᵖ where
  homAddCommMonoid P Q :=
    { zero := (0 : unop Q ⟶ unop P).op
      add := fun f g ↦ (f.unop + g.unop).op
      nsmul := fun n f ↦ (n • f.unop).op
      add_assoc := fun f g h ↦ Quiver.Hom.unop_inj (add_assoc f.unop g.unop h.unop)
      zero_add := fun f ↦ Quiver.Hom.unop_inj (zero_add f.unop)
      add_zero := fun f ↦ Quiver.Hom.unop_inj (add_zero f.unop)
      nsmul_zero := fun f ↦ Quiver.Hom.unop_inj (zero_nsmul f.unop)
      nsmul_succ := fun n f ↦ Quiver.Hom.unop_inj (succ_nsmul f.unop n)
      add_comm := fun f g ↦ Quiver.Hom.unop_inj (add_comm f.unop g.unop) }
  zero_comp f := Quiver.Hom.unop_inj (comp_zero f.unop)
  comp_zero f := Quiver.Hom.unop_inj (zero_comp f.unop)
  add_comp f f' g := Quiver.Hom.unop_inj (comp_add g.unop f.unop f'.unop)
  comp_add f g g' := Quiver.Hom.unop_inj (add_comp g.unop g'.unop f.unop)

/-- Functor categories into a semiadditive target category are pointwise semiadditive. -/
instance instFunctor {D : Type u₂} [Category.{v₂} D] : SemiadditiveCategory (D ⥤ C) where
  homAddCommMonoid F G :=
    { zero :=
        { app := fun _ ↦ 0
          naturality := fun _ _ _ ↦ by simp }
      add := fun α β ↦
        { app := fun X ↦ α.app X + β.app X
          naturality := fun _ _ f ↦ by simp [comp_add, add_comp, α.naturality, β.naturality] }
      nsmul := fun n α ↦
        { app := fun X ↦ n • α.app X
          naturality := fun X Y f ↦ by
            induction n with
            | zero => simp
            | succ n ih => simp [succ_nsmul, comp_add, add_comp, ih, α.naturality] }
      add_assoc := fun α β γ ↦ by ext X; exact add_assoc (α.app X) (β.app X) (γ.app X)
      zero_add := fun α ↦ by ext X; exact zero_add (α.app X)
      add_zero := fun α ↦ by ext X; exact add_zero (α.app X)
      nsmul_zero := fun α ↦ by ext X; exact zero_nsmul (α.app X)
      nsmul_succ := fun n α ↦ by ext X; exact succ_nsmul (α.app X) n
      add_comm := fun α β ↦ by ext X; exact add_comm (α.app X) (β.app X) }
  zero_comp _ := by ext X; exact zero_comp _
  comp_zero _ := by ext X; exact comp_zero _
  add_comp _ _ _ := by ext X; exact add_comp _ _ _
  comp_add _ _ _ := by ext X; exact comp_add _ _ _

end Basic

end SemiadditiveCategory

/-! ### 2. Semiadditive monoidal categories -/

/-- A monoidal category with `SemiadditiveCategory C` is *monoidal semiadditive* if left and right
whiskering preserve zero and distribute over morphism addition. -/
class MonoidalSemiadditive (C : Type u) [Category.{v} C] [SemiadditiveCategory C]
    [MonoidalCategory C] : Prop where
  /-- Left whiskering preserves zero morphisms. -/
  whiskerLeft_zero : ∀ {X Y Z : C}, X ◁ (0 : Y ⟶ Z) = 0 := by cat_disch
  /-- Right whiskering preserves zero morphisms. -/
  zero_whiskerRight : ∀ {X Y Z : C}, (0 : Y ⟶ Z) ▷ X = 0 := by cat_disch
  /-- Left whiskering distributes over morphism addition. -/
  whiskerLeft_add : ∀ {X Y Z : C} (f g : Y ⟶ Z), X ◁ (f + g) = X ◁ f + X ◁ g := by cat_disch
  /-- Right whiskering distributes over morphism addition. -/
  add_whiskerRight : ∀ {X Y Z : C} (f g : Y ⟶ Z), (f + g) ▷ X = f ▷ X + g ▷ X := by cat_disch

attribute [simp] MonoidalSemiadditive.whiskerLeft_zero MonoidalSemiadditive.zero_whiskerRight
attribute [simp] MonoidalSemiadditive.whiskerLeft_add MonoidalSemiadditive.add_whiskerRight

/-- Every preadditive monoidal category (`MonoidalPreadditive`) is `MonoidalSemiadditive`. -/
instance (priority := 100) MonoidalPreadditive.instMonoidalSemiadditive
    {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] :
    MonoidalSemiadditive C where
  whiskerLeft_zero := MonoidalPreadditive.whiskerLeft_zero
  zero_whiskerRight := MonoidalPreadditive.zero_whiskerRight
  whiskerLeft_add := MonoidalPreadditive.whiskerLeft_add
  add_whiskerRight := MonoidalPreadditive.add_whiskerRight

namespace MonoidalSemiadditive

section TensorLaws

variable {C : Type u} [Category.{v} C] [SemiadditiveCategory C] [MonoidalCategory C]
  [MonoidalSemiadditive C]

/-- Tensoring a morphism on the right with zero vanishes. -/
@[simp (low)]
theorem tensor_zero {W X Y Z : C} (f : W ⟶ X) : f ⊗ₘ (0 : Y ⟶ Z) = 0 := by
  simp [tensorHom_def]

/-- Tensoring a morphism on the left with zero vanishes. -/
@[simp (low)]
theorem zero_tensor {W X Y Z : C} (f : Y ⟶ Z) : (0 : W ⟶ X) ⊗ₘ f = 0 := by
  simp [tensorHom_def]

/-- Tensor product of morphisms distributes over addition in the right factor. -/
theorem tensor_add {W X Y Z : C} (f : W ⟶ X) (g h : Y ⟶ Z) :
    f ⊗ₘ (g + h) = f ⊗ₘ g + f ⊗ₘ h := by
  simp [tensorHom_def]

/-- Tensor product of morphisms distributes over addition in the left factor. -/
theorem add_tensor {W X Y Z : C} (f g : W ⟶ X) (h : Y ⟶ Z) :
    (f + g) ⊗ₘ h = f ⊗ₘ h + g ⊗ₘ h := by
  simp [tensorHom_def]

private def whiskerLeftAddHom (P : C) (Q R : C) : (Q ⟶ R) →+ (P ⊗ Q ⟶ P ⊗ R) where
  toFun g := P ◁ g
  map_zero' := whiskerLeft_zero
  map_add' := whiskerLeft_add

private def whiskerRightAddHom (Q R : C) (P : C) : (Q ⟶ R) →+ (Q ⊗ P ⟶ R ⊗ P) where
  toFun g := g ▷ P
  map_zero' := zero_whiskerRight
  map_add' := add_whiskerRight

/-- Left whiskering distributes over finite sums. -/
theorem whiskerLeft_sum (P : C) {Q R : C} {J : Type*} (s : Finset J) (g : J → (Q ⟶ R)) :
    (P ◁ ∑ j ∈ s, g j) = ∑ j ∈ s, P ◁ g j :=
  map_sum (whiskerLeftAddHom P Q R) g s

/-- Right whiskering distributes over finite sums. -/
theorem sum_whiskerRight {Q R : C} {J : Type*} (s : Finset J) (g : J → (Q ⟶ R)) (P : C) :
    (∑ j ∈ s, g j) ▷ P = ∑ j ∈ s, g j ▷ P :=
  map_sum (whiskerRightAddHom Q R P) g s

/-- Tensor product of morphisms distributes over finite sums in the right factor. -/
theorem tensor_sum {P Q R S : C} {J : Type*} (s : Finset J) (f : P ⟶ Q) (g : J → (R ⟶ S)) :
    (f ⊗ₘ ∑ j ∈ s, g j) = ∑ j ∈ s, f ⊗ₘ g j := by
  simp only [tensorHom_def, whiskerLeft_sum, SemiadditiveCategory.comp_sum]

/-- Tensor product of morphisms distributes over finite sums in the left factor. -/
theorem sum_tensor {P Q R S : C} {J : Type*} (s : Finset J) (f : J → (P ⟶ Q)) (g : R ⟶ S) :
    ((∑ j ∈ s, f j) ⊗ₘ g) = ∑ j ∈ s, f j ⊗ₘ g := by
  simp only [tensorHom_def', sum_whiskerRight, SemiadditiveCategory.comp_sum]

/-- The opposite of a semiadditive monoidal category is semiadditive monoidal. -/
instance instOpposite : MonoidalSemiadditive Cᵒᵖ where
  whiskerLeft_zero := Quiver.Hom.unop_inj whiskerLeft_zero
  zero_whiskerRight := Quiver.Hom.unop_inj zero_whiskerRight
  whiskerLeft_add f g := Quiver.Hom.unop_inj (whiskerLeft_add f.unop g.unop)
  add_whiskerRight f g := Quiver.Hom.unop_inj (add_whiskerRight f.unop g.unop)

end TensorLaws

end MonoidalSemiadditive

/-! ### 3. Concrete idempotent symmetric monoidal semiadditive model on `RelCat` -/

namespace RelCat

/-- Union-based idempotent `SemiadditiveCategory` structure on `RelCat.{u}`, with empty relation as
zero and set union of binary relations as addition. -/
instance instSemiadditiveCategory : SemiadditiveCategory RelCat.{u} where
  homAddCommMonoid X Y :=
    { zero := .ofRel ∅
      add := fun f g ↦ .ofRel (f.rel ∪ g.rel)
      nsmul := @nsmulRec (X ⟶ Y) ⟨.ofRel ∅⟩ ⟨fun f g ↦ .ofRel (f.rel ∪ g.rel)⟩
      add_assoc := fun f g h ↦ Hom.ext _ _ (Set.union_assoc f.rel g.rel h.rel)
      zero_add := fun f ↦ Hom.ext _ _ (Set.empty_union f.rel)
      add_zero := fun f ↦ Hom.ext _ _ (Set.union_empty f.rel)
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl
      add_comm := fun f g ↦ Hom.ext _ _ (Set.union_comm f.rel g.rel) }
  zero_comp f := Hom.ext _ _ <| Set.ext fun ⟨x, z⟩ ↦ by
    change (∃ y, (x, y) ∈ (∅ : Set _) ∧ (y, z) ∈ f.rel) ↔ (x, z) ∈ (∅ : Set _)
    exact ⟨fun ⟨_, h, _⟩ ↦ h, False.elim⟩
  comp_zero f := Hom.ext _ _ <| Set.ext fun ⟨x, z⟩ ↦ by
    change (∃ y, (x, y) ∈ f.rel ∧ (y, z) ∈ (∅ : Set _)) ↔ (x, z) ∈ (∅ : Set _)
    exact ⟨fun ⟨_, _, h⟩ ↦ h, False.elim⟩
  add_comp f f' g := Hom.ext _ _ <| Set.ext fun ⟨x, z⟩ ↦ by
    change (∃ y, ((x, y) ∈ f.rel ∨ (x, y) ∈ f'.rel) ∧ (y, z) ∈ g.rel) ↔
      (∃ y, (x, y) ∈ f.rel ∧ (y, z) ∈ g.rel) ∨ (∃ y, (x, y) ∈ f'.rel ∧ (y, z) ∈ g.rel)
    aesop
  comp_add f g g' := Hom.ext _ _ <| Set.ext fun ⟨x, z⟩ ↦ by
    change (∃ y, (x, y) ∈ f.rel ∧ ((y, z) ∈ g.rel ∨ (y, z) ∈ g'.rel)) ↔
      (∃ y, (x, y) ∈ f.rel ∧ (y, z) ∈ g.rel) ∨ (∃ y, (x, y) ∈ f.rel ∧ (y, z) ∈ g'.rel)
    aesop

/-- Underlying relation of the zero morphism in `RelCat`. -/
@[simp]
theorem zero_rel (X Y : RelCat.{u}) : (0 : X ⟶ Y).rel = ∅ :=
  rfl

/-- Underlying relation of a sum of morphisms in `RelCat`. -/
@[simp]
theorem add_rel {X Y : RelCat.{u}} (f g : X ⟶ Y) : (f + g).rel = f.rel ∪ g.rel :=
  rfl

/-- `RelCat` is a semiadditive category whose morphism addition is not cancellative, separating
`SemiadditiveCategory` from `Preadditive`. -/
theorem exists_not_add_left_cancel :
    ∃ (X : RelCat.{u}) (f : X ⟶ X), f + f = f + 0 ∧ f ≠ 0 := by
  let X₀ : RelCat.{u} := ULift.{u, 0} PUnit
  refine ⟨X₀, 𝟙 X₀, ?_, ?_⟩
  · apply Hom.ext
    ext ⟨x, y⟩
    simp only [add_rel, zero_rel, Hom.rel_id, Set.mem_union, Set.mem_empty_iff_false, or_false,
      or_self]
  · intro h
    have hmem : (ULift.up PUnit.unit, ULift.up PUnit.unit) ∈ Hom.rel (𝟙 X₀) := rfl
    rw [h, zero_rel] at hmem
    exact hmem

/-- Monoidal category data on `RelCat.{u}` given by Cartesian product of underlying types and
`ULift.{u} PUnit` as monoidal unit. -/
@[instance_reducible]
def prodMonoidalCategoryStruct : MonoidalCategoryStruct RelCat.{u} where
  tensorObj X Y := @id (Type u) X × @id (Type u) Y
  whiskerLeft _ _ _ g :=
    .ofRel { p | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ g.rel }
  whiskerRight f _ :=
    .ofRel { p | (p.1.1, p.2.1) ∈ f.rel ∧ p.1.2 = p.2.2 }
  tensorHom f g :=
    .ofRel { p | (p.1.1, p.2.1) ∈ f.rel ∧ (p.1.2, p.2.2) ∈ g.rel }
  tensorUnit := ULift.{u, 0} PUnit
  associator _ _ _ :=
    { hom := .ofRel { p | (p.1.1.1, (p.1.1.2, p.1.2)) = p.2 }
      inv := .ofRel { p | p.1 = (p.2.1.1, (p.2.1.2, p.2.2)) }
      hom_inv_id := Hom.ext _ _ <| Set.ext fun ⟨⟨⟨x₁, y₁⟩, z₁⟩, ⟨⟨x₂, y₂⟩, z₂⟩⟩ ↦ by
        change (∃ m : _ × (_ × _), (x₁, (y₁, z₁)) = m ∧ m = (x₂, (y₂, z₂))) ↔
          ((x₁, y₁), z₁) = ((x₂, y₂), z₂)
        exact ⟨fun ⟨_, h₁, h₂⟩ ↦ by cases h₁.trans h₂; rfl,
          fun h ↦ by cases h; exact ⟨(x₁, (y₁, z₁)), rfl, rfl⟩⟩
      inv_hom_id := Hom.ext _ _ <| Set.ext fun ⟨a, b⟩ ↦ by
        change (∃ m : (_ × _) × _, a = (m.1.1, (m.1.2, m.2)) ∧ (m.1.1, (m.1.2, m.2)) = b) ↔ a = b
        exact ⟨fun ⟨_, h₁, h₂⟩ ↦ h₁.trans h₂, fun h ↦ ⟨((a.1, a.2.1), a.2.2), rfl, h⟩⟩ }
  leftUnitor _ :=
    { hom := .ofRel { p | p.1.2 = p.2 }
      inv := .ofRel { p | (ULift.up PUnit.unit, p.1) = p.2 }
      hom_inv_id := Hom.ext _ _ <| Set.ext fun ⟨⟨⟨⟨⟩⟩, x⟩, ⟨⟨⟨⟩⟩, y⟩⟩ ↦ by
        change (∃ m, x = m ∧ (ULift.up PUnit.unit, m) = (ULift.up PUnit.unit, y)) ↔
          (ULift.up PUnit.unit, x) = (ULift.up PUnit.unit, y)
        simp
      inv_hom_id := Hom.ext _ _ <| Set.ext fun ⟨x, y⟩ ↦ by
        change (∃ m : ULift.{u, 0} PUnit × _, (ULift.up PUnit.unit, x) = m ∧ m.2 = y) ↔ x = y
        exact ⟨fun ⟨⟨_, _⟩, h₁, h₂⟩ ↦ by cases h₁; exact h₂,
          fun h ↦ ⟨(ULift.up PUnit.unit, x), rfl, h⟩⟩ }
  rightUnitor _ :=
    { hom := .ofRel { p | p.1.1 = p.2 }
      inv := .ofRel { p | (p.1, ULift.up PUnit.unit) = p.2 }
      hom_inv_id := Hom.ext _ _ <| Set.ext fun ⟨⟨x, ⟨⟨⟩⟩⟩, ⟨y, ⟨⟨⟩⟩⟩⟩ ↦ by
        change (∃ m, x = m ∧ (m, ULift.up PUnit.unit) = (y, ULift.up PUnit.unit)) ↔
          (x, ULift.up PUnit.unit) = (y, ULift.up PUnit.unit)
        simp
      inv_hom_id := Hom.ext _ _ <| Set.ext fun ⟨x, y⟩ ↦ by
        change (∃ m : _ × ULift.{u, 0} PUnit, (x, ULift.up PUnit.unit) = m ∧ m.1 = y) ↔ x = y
        exact ⟨fun ⟨⟨_, _⟩, h₁, h₂⟩ ↦ by cases h₁; exact h₂,
          fun h ↦ ⟨(x, ULift.up PUnit.unit), rfl, h⟩⟩ }

scoped[RelCatProdMonoidal] attribute [instance] CategoryTheory.RelCat.prodMonoidalCategoryStruct

open scoped RelCatProdMonoidal in
/-- Cartesian-set-product monoidal category structure on `RelCat.{u}`. -/
@[instance_reducible]
def prodMonoidalCategory : MonoidalCategory RelCat.{u} where
  tensorHom_def f g := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change ((x₁, x₂) ∈ f.rel ∧ (y₁, y₂) ∈ g.rel) ↔
      ∃ z : _ × _, ((x₁, z.1) ∈ f.rel ∧ y₁ = z.2) ∧ (z.1 = x₂ ∧ (z.2, y₂) ∈ g.rel)
    exact ⟨fun ⟨hf, hg⟩ ↦ ⟨(x₂, y₁), ⟨hf, rfl⟩, ⟨rfl, hg⟩⟩,
      fun ⟨⟨_, _⟩, ⟨hf, rfl⟩, ⟨rfl, hg⟩⟩ ↦ ⟨hf, hg⟩⟩
  id_tensorHom_id _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change (x₁ = x₂ ∧ y₁ = y₂) ↔ (x₁, y₁) = (x₂, y₂)
    simp
  tensorHom_comp_tensorHom f₁ g₁ f₂ g₂ := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₃, y₃⟩⟩ ↦ by
    change (∃ z : _ × _, ((x₁, z.1) ∈ f₁.rel ∧ (y₁, z.2) ∈ g₁.rel) ∧
        ((z.1, x₃) ∈ f₂.rel ∧ (z.2, y₃) ∈ g₂.rel)) ↔
      ((∃ x₂, (x₁, x₂) ∈ f₁.rel ∧ (x₂, x₃) ∈ f₂.rel) ∧
        (∃ y₂, (y₁, y₂) ∈ g₁.rel ∧ (y₂, y₃) ∈ g₂.rel))
    exact ⟨fun ⟨⟨x₂, y₂⟩, ⟨hf₁, hg₁⟩, ⟨hf₂, hg₂⟩⟩ ↦ ⟨⟨x₂, hf₁, hf₂⟩, ⟨y₂, hg₁, hg₂⟩⟩,
      fun ⟨⟨x₂, hf₁, hf₂⟩, ⟨y₂, hg₁, hg₂⟩⟩ ↦ ⟨(x₂, y₂), ⟨hf₁, hg₁⟩, ⟨hf₂, hg₂⟩⟩⟩
  whiskerLeft_id _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change (x₁ = x₂ ∧ y₁ = y₂) ↔ (x₁, y₁) = (x₂, y₂)
    simp
  id_whiskerRight _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change (x₁ = x₂ ∧ y₁ = y₂) ↔ (x₁, y₁) = (x₂, y₂)
    simp
  associator_naturality f₁ f₂ f₃ := Hom.ext _ _ <| Set.ext fun ⟨⟨⟨x₁, y₁⟩, z₁⟩, ⟨x₂, ⟨y₂, z₂⟩⟩⟩ ↦ by
    change (∃ m : (_ × _) × _,
        (((x₁, m.1.1) ∈ f₁.rel ∧ (y₁, m.1.2) ∈ f₂.rel) ∧ (z₁, m.2) ∈ f₃.rel) ∧
        (m.1.1, (m.1.2, m.2)) = (x₂, (y₂, z₂))) ↔
      ∃ m' : _ × (_ × _), (x₁, (y₁, z₁)) = m' ∧
        ((m'.1, x₂) ∈ f₁.rel ∧ ((m'.2.1, y₂) ∈ f₂.rel ∧ (m'.2.2, z₂) ∈ f₃.rel))
    refine ⟨fun ⟨⟨⟨mx, my⟩, mz⟩, ⟨⟨h₁, h₂⟩, h₃⟩, heq⟩ ↦ ?_,
      fun ⟨_, rfl, h₁, h₂, h₃⟩ ↦ ⟨((x₂, y₂), z₂), ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩⟩
    cases heq
    exact ⟨(x₁, (y₁, z₁)), rfl, h₁, h₂, h₃⟩
  leftUnitor_naturality f := Hom.ext _ _ <| Set.ext fun ⟨⟨u₁, x₁⟩, x₂⟩ ↦ by
    change (∃ m : ULift.{u, 0} PUnit × _, (u₁ = m.1 ∧ (x₁, m.2) ∈ f.rel) ∧ m.2 = x₂) ↔
      ∃ m' : _, x₁ = m' ∧ (m', x₂) ∈ f.rel
    exact ⟨fun ⟨⟨_, _⟩, ⟨_, hf⟩, rfl⟩ ↦ ⟨x₁, rfl, hf⟩,
      fun ⟨_, rfl, hf⟩ ↦ ⟨(u₁, x₂), ⟨rfl, hf⟩, rfl⟩⟩
  rightUnitor_naturality f := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, u₁⟩, x₂⟩ ↦ by
    change (∃ m : _ × ULift.{u, 0} PUnit, ((x₁, m.1) ∈ f.rel ∧ u₁ = m.2) ∧ m.1 = x₂) ↔
      ∃ m' : _, x₁ = m' ∧ (m', x₂) ∈ f.rel
    exact ⟨fun ⟨⟨_, _⟩, ⟨hf, _⟩, rfl⟩ ↦ ⟨x₁, rfl, hf⟩,
      fun ⟨_, rfl, hf⟩ ↦ ⟨(x₂, u₁), ⟨hf, rfl⟩, rfl⟩⟩
  pentagon _ _ _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨⟨⟨w₁, x₁⟩, y₁⟩, z₁⟩, ⟨w₂, ⟨x₂, ⟨y₂, z₂⟩⟩⟩⟩ ↦ by
    change (∃ a : (_ × (_ × _)) × _, ((w₁, (x₁, y₁)) = a.1 ∧ z₁ = a.2) ∧
        ∃ b : _ × ((_ × _) × _), (a.1.1, (a.1.2, a.2)) = b ∧
          (b.1 = w₂ ∧ (b.2.1.1, (b.2.1.2, b.2.2)) = (x₂, (y₂, z₂)))) ↔
      ∃ c : (_ × _) × (_ × _), ((w₁, x₁), (y₁, z₁)) = c ∧
        (c.1.1, (c.1.2, c.2)) = (w₂, (x₂, (y₂, z₂)))
    refine ⟨fun ⟨⟨⟨aw, ax, ay⟩, az⟩, ⟨ha₁, ha₂⟩, ⟨bw, ⟨bx, by'⟩, bz⟩, hb₁, hb₂, hb₃⟩ ↦ ?_,
      fun ⟨⟨⟨cw, cx⟩, cy, cz⟩, hc₁, hc₂⟩ ↦ ?_⟩
    · cases ha₁; cases ha₂; cases hb₁; cases hb₂; cases hb₃
      exact ⟨((w₁, x₁), (y₁, az)), rfl, rfl⟩
    · cases hc₁; cases hc₂
      exact ⟨((w₁, (x₁, y₁)), z₁), ⟨rfl, rfl⟩, (w₁, ((x₁, y₁), z₁)), rfl, rfl, rfl⟩
  triangle _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨⟨x₁, u₁⟩, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change (∃ m : _ × (ULift.{u, 0} PUnit × _),
        (x₁, (u₁, y₁)) = m ∧ (m.1 = x₂ ∧ m.2.2 = y₂)) ↔
      (x₁ = x₂ ∧ y₁ = y₂)
    exact ⟨fun ⟨⟨_, _, _⟩, hm, hx, hy⟩ ↦ by cases hm; exact ⟨hx, hy⟩,
      fun ⟨rfl, rfl⟩ ↦ ⟨(x₁, (u₁, y₁)), rfl, rfl, rfl⟩⟩

scoped[RelCatProdMonoidal] attribute [instance] CategoryTheory.RelCat.prodMonoidalCategory

open scoped RelCatProdMonoidal in
/-- Symmetry braiding on `RelCat.{u}` swapping Cartesian pair coordinates. -/
@[instance_reducible]
def prodBraidedCategory : BraidedCategory RelCat.{u} where
  braiding _ _ :=
    { hom := .ofRel { p | (p.1.2, p.1.1) = p.2 }
      inv := .ofRel { p | (p.1.2, p.1.1) = p.2 }
      hom_inv_id := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
        change (∃ m : _ × _, (y₁, x₁) = m ∧ (m.2, m.1) = (x₂, y₂)) ↔ (x₁, y₁) = (x₂, y₂)
        exact ⟨fun ⟨⟨_, _⟩, h₁, h₂⟩ ↦ by cases h₁; exact h₂,
          fun h ↦ by cases h; exact ⟨(y₁, x₁), rfl, rfl⟩⟩
      inv_hom_id := Hom.ext _ _ <| Set.ext fun ⟨⟨y₁, x₁⟩, ⟨y₂, x₂⟩⟩ ↦ by
        change (∃ m : _ × _, (x₁, y₁) = m ∧ (m.2, m.1) = (y₂, x₂)) ↔ (y₁, x₁) = (y₂, x₂)
        exact ⟨fun ⟨⟨_, _⟩, h₁, h₂⟩ ↦ by cases h₁; exact h₂,
          fun h ↦ by cases h; exact ⟨(x₁, y₁), rfl, rfl⟩⟩ }
  braiding_naturality_right _ _ _ f := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨y₂, x₂⟩⟩ ↦ by
    change (∃ m : _ × _, (x₁ = m.1 ∧ (y₁, m.2) ∈ f.rel) ∧ (m.2, m.1) = (y₂, x₂)) ↔
      ∃ m' : _ × _, (y₁, x₁) = m' ∧ ((m'.1, y₂) ∈ f.rel ∧ m'.2 = x₂)
    exact ⟨fun ⟨⟨_, _⟩, ⟨rfl, hf⟩, heq⟩ ↦ by cases heq; exact ⟨(y₁, x₁), rfl, hf, rfl⟩,
      fun ⟨⟨_, _⟩, h₁, hf, h₂⟩ ↦ by cases h₁; cases h₂; exact ⟨(x₁, y₂), ⟨rfl, hf⟩, rfl⟩⟩
  braiding_naturality_left f _ := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨y₂, x₂⟩⟩ ↦ by
    change (∃ m : _ × _, ((x₁, m.1) ∈ f.rel ∧ y₁ = m.2) ∧ (m.2, m.1) = (y₂, x₂)) ↔
      ∃ m' : _ × _, (y₁, x₁) = m' ∧ (m'.1 = y₂ ∧ (m'.2, x₂) ∈ f.rel)
    exact ⟨fun ⟨⟨_, _⟩, ⟨hf, rfl⟩, heq⟩ ↦ by cases heq; exact ⟨(y₁, x₁), rfl, rfl, hf⟩,
      fun ⟨⟨_, _⟩, h₁, h₂, hf⟩ ↦ by cases h₁; cases h₂; exact ⟨(x₂, y₁), ⟨hf, rfl⟩, rfl⟩⟩
  hexagon_forward _ _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨⟨x₁, y₁⟩, z₁⟩, ⟨y₂, ⟨z₂, x₂⟩⟩⟩ ↦ by
    change (∃ a : _ × (_ × _), (x₁, (y₁, z₁)) = a ∧
        ∃ b : (_ × _) × _, (a.2, a.1) = b ∧ (b.1.1, (b.1.2, b.2)) = (y₂, (z₂, x₂))) ↔
      ∃ c : (_ × _) × _, ((y₁, x₁) = c.1 ∧ z₁ = c.2) ∧
        ∃ d : _ × (_ × _), (c.1.1, (c.1.2, c.2)) = d ∧ (d.1 = y₂ ∧ (d.2.2, d.2.1) = (z₂, x₂))
    refine ⟨fun ⟨⟨ax, ay, az⟩, ha, ⟨⟨bx, by'⟩, bz⟩, hb₁, hb₂⟩ ↦ ?_,
      fun ⟨⟨⟨cy, cx⟩, cz⟩, ⟨hc₁, hc₂⟩, ⟨dy, dx, dz⟩, hd₁, hd₂, hd₃⟩ ↦ ?_⟩
    · cases ha; cases hb₁; cases hb₂
      exact ⟨((y₁, x₁), z₁), ⟨rfl, rfl⟩, (y₁, (x₁, z₁)), rfl, rfl, rfl⟩
    · cases hc₁; cases hc₂; cases hd₁; cases hd₂; cases hd₃
      exact ⟨(x₁, (y₁, cz)), rfl, ((y₁, cz), x₁), rfl, rfl⟩
  hexagon_reverse _ _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, ⟨y₁, z₁⟩⟩, ⟨⟨z₂, x₂⟩, y₂⟩⟩ ↦ by
    change (∃ a : (_ × _) × _, (x₁, (y₁, z₁)) = (a.1.1, (a.1.2, a.2)) ∧
        ∃ b : _ × (_ × _), (a.2, a.1) = b ∧ b = (z₂, (x₂, y₂))) ↔
      ∃ c : _ × (_ × _), (x₁ = c.1 ∧ (z₁, y₁) = c.2) ∧
        ∃ d : (_ × _) × _, c = (d.1.1, (d.1.2, d.2)) ∧ ((d.1.2, d.1.1) = (z₂, x₂) ∧ d.2 = y₂)
    refine ⟨fun ⟨⟨⟨ax, ay⟩, az⟩, ha, ⟨bx, by', bz⟩, hb₁, hb₂⟩ ↦ ?_,
      fun ⟨⟨cx, cy, cz⟩, ⟨hc₁, hc₂⟩, ⟨⟨dx, dy⟩, dz⟩, hd₁, hd₂, hd₃⟩ ↦ ?_⟩
    · simp only [Prod.mk.injEq] at ha hb₁ hb₂
      rcases ha with ⟨rfl, rfl, rfl⟩
      rcases hb₁ with ⟨rfl, rfl, rfl⟩
      rcases hb₂ with ⟨rfl, rfl, rfl⟩
      exact ⟨(x₁, z₁, y₁), ⟨rfl, rfl⟩, ((x₁, z₁), y₁), rfl, rfl, rfl⟩
    · simp only [Prod.mk.injEq] at hc₁ hc₂ hd₁ hd₂ hd₃
      exact ⟨((x₁, y₁), z₁), rfl, (z₁, (x₁, y₁)), rfl, Prod.ext
        (hc₂.1.trans (hd₁.2.1.trans hd₂.1))
        (Prod.ext (hc₁.trans (hd₁.1.trans hd₂.2)) (hc₂.2.trans (hd₁.2.2.trans hd₃)))⟩

scoped[RelCatProdMonoidal] attribute [instance] CategoryTheory.RelCat.prodBraidedCategory

open scoped RelCatProdMonoidal in
/-- `RelCat.{u}` with Cartesian-set-product tensor is a symmetric monoidal category. -/
@[instance_reducible]
def prodSymmetricCategory : SymmetricCategory RelCat.{u} where
  symmetry _ _ := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change (∃ m : _ × _, (y₁, x₁) = m ∧ (m.2, m.1) = (x₂, y₂)) ↔ (x₁, y₁) = (x₂, y₂)
    exact ⟨fun ⟨⟨_, _⟩, h₁, h₂⟩ ↦ by cases h₁; exact h₂,
      fun h ↦ by cases h; exact ⟨(y₁, x₁), rfl, rfl⟩⟩

scoped[RelCatProdMonoidal] attribute [instance] CategoryTheory.RelCat.prodSymmetricCategory

open scoped RelCatProdMonoidal in
/-- `RelCat.{u}` with union addition and Cartesian-set-product tensor is `MonoidalSemiadditive`. -/
theorem prodMonoidalSemiadditive : MonoidalSemiadditive RelCat.{u} where
  whiskerLeft_zero := fun {X Y Z} ↦ Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change (x₁ = x₂ ∧ (y₁, y₂) ∈ (0 : Y ⟶ Z).rel) ↔ ((x₁, y₁), (x₂, y₂)) ∈ (0 : X ⊗ Y ⟶ X ⊗ Z).rel
    rw [zero_rel, zero_rel]
    simp
  zero_whiskerRight := fun {X Y Z} ↦ Hom.ext _ _ <| Set.ext fun ⟨⟨y₁, x₁⟩, ⟨z₁, x₂⟩⟩ ↦ by
    change ((y₁, z₁) ∈ (0 : Y ⟶ Z).rel ∧ x₁ = x₂) ↔ ((y₁, x₁), (z₁, x₂)) ∈ (0 : Y ⊗ X ⟶ Z ⊗ X).rel
    rw [zero_rel, zero_rel]
    simp
  whiskerLeft_add f g := Hom.ext _ _ <| Set.ext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    change (x₁ = x₂ ∧ (y₁, y₂) ∈ f.rel ∪ g.rel) ↔
      ((x₁ = x₂ ∧ (y₁, y₂) ∈ f.rel) ∨ (x₁ = x₂ ∧ (y₁, y₂) ∈ g.rel))
    exact and_or_left
  add_whiskerRight f g := Hom.ext _ _ <| Set.ext fun ⟨⟨y₁, x₁⟩, ⟨z₁, x₂⟩⟩ ↦ by
    change ((y₁, z₁) ∈ f.rel ∪ g.rel ∧ x₁ = x₂) ↔
      (((y₁, z₁) ∈ f.rel ∧ x₁ = x₂) ∨ ((y₁, z₁) ∈ g.rel ∧ x₁ = x₂))
    exact or_and_right

scoped[RelCatProdMonoidal] attribute [instance] CategoryTheory.RelCat.prodMonoidalSemiadditive

end RelCat

/-! ### 4. Pointwise tensor product and horizontal composition on functors -/

section NatBulletOnly

variable {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C]

/-- Left-application horizontal composition `α • β : H ⋙ F ⟶ K ⋙ G` of `α : F ⟶ G` and
`β : H ⟶ K`, sending `X` to `F.map (β.app X) ≫ α.app (K.obj X)`. -/
def natBullet {F G : B ⥤ C} {H K : A ⥤ B} (α : F ⟶ G) (β : H ⟶ K) : H ⋙ F ⟶ K ⋙ G :=
  β ◫ α

/-- Definitional unfolding of `natBullet` in terms of `NatTrans.hcomp`. -/
theorem natBullet_def {F G : B ⥤ C} {H K : A ⥤ B} (α : F ⟶ G) (β : H ⟶ K) :
    natBullet α β = β ◫ α :=
  rfl

/-- First evaluation formula `(α • β)_X = F(β_X) ≫ α_{K(X)}` for horizontal composition. -/
theorem natBullet_app {F G : B ⥤ C} {H K : A ⥤ B} (α : F ⟶ G) (β : H ⟶ K) (X : A) :
    (natBullet α β).app X = F.map (β.app X) ≫ α.app (K.obj X) := by
  rw [natBullet_def, NatTrans.hcomp_app, α.naturality]

/-- Equivalent evaluation formula `(α • β)_X = α_{H(X)} ≫ G(β_X)` by naturality. -/
theorem natBullet_app_alt {F G : B ⥤ C} {H K : A ⥤ B} (α : F ⟶ G) (β : H ⟶ K) (X : A) :
    (natBullet α β).app X = α.app (H.obj X) ≫ G.map (β.app X) :=
  NatTrans.hcomp_app β α X

@[simp]
theorem natBullet_id_left_app (J : B ⥤ C) {H K : A ⥤ B} (β : H ⟶ K) (X : A) :
    (natBullet (𝟙 J) β).app X = J.map (β.app X) := by
  simp [natBullet_app_alt]

@[simp]
theorem natBullet_id_right_app {F G : B ⥤ C} (α : F ⟶ G) (J : A ⥤ B) (X : A) :
    (natBullet α (𝟙 J)).app X = α.app (J.obj X) := by
  simp [natBullet_app_alt]

/-- Associativity of `natBullet` on composable endofunctors. -/
theorem natBullet_assoc {F₁ G₁ H₁ K₁ L₁ M₁ : C ⥤ C}
    (α : F₁ ⟶ G₁) (β : H₁ ⟶ K₁) (γ : L₁ ⟶ M₁) :
    natBullet (natBullet α β) γ = natBullet α (natBullet β γ) := by
  ext X
  simp [natBullet_app_alt]

end NatBulletOnly

section FunctorTensor

variable {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B]
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]

/-- Pointwise tensor product `(F ⊗ H) X = F X ⊗ H X` of two functors into a monoidal category. -/
@[reducible] def functorTensorObj (F H : B ⥤ C) : B ⥤ C where
  obj X := F.obj X ⊗ H.obj X
  map f := F.map f ⊗ₘ H.map f

@[simp]
theorem functorTensorObj_obj (F H : B ⥤ C) (X : B) :
    (functorTensorObj F H).obj X = F.obj X ⊗ H.obj X :=
  rfl

@[simp]
theorem functorTensorObj_map (F H : B ⥤ C) {X Y : B} (f : X ⟶ Y) :
    (functorTensorObj F H).map f = F.map f ⊗ₘ H.map f :=
  rfl

/-- Pointwise tensor product `α ⊗ β` of two natural transformations into a monoidal category. -/
def natTensor {F G H K : B ⥤ C} (α : F ⟶ G) (β : H ⟶ K) :
    functorTensorObj F H ⟶ functorTensorObj G K where
  app X := α.app X ⊗ₘ β.app X
  naturality _ _ f := by
    dsimp only [functorTensorObj_obj, functorTensorObj_map]
    rw [tensorHom_comp_tensorHom, α.naturality, β.naturality, ← tensorHom_comp_tensorHom]

@[simp]
theorem natTensor_app {F G H K : B ⥤ C} (α : F ⟶ G) (β : H ⟶ K) (X : B) :
    (natTensor α β).app X = α.app X ⊗ₘ β.app X :=
  rfl

@[simp]
theorem natTensor_id (F H : B ⥤ C) :
    natTensor (𝟙 F) (𝟙 H) = 𝟙 (functorTensorObj F H) := by
  ext X
  simp

@[simp]
theorem natTensor_comp {F₁ F₂ F₃ H₁ H₂ H₃ : B ⥤ C}
    (α₁ : F₁ ⟶ F₂) (α₂ : F₂ ⟶ F₃) (β₁ : H₁ ⟶ H₂) (β₂ : H₂ ⟶ H₃) :
    natTensor (α₁ ≫ α₂) (β₁ ≫ β₂) = natTensor α₁ β₁ ≫ natTensor α₂ β₂ := by
  ext X
  simp

variable (B C) in
/-- Constant functor at `𝟙_ C`, serving as the pointwise tensor unit on `B ⥤ C`. -/
@[reducible] def functorTensorUnit : B ⥤ C :=
  (Functor.const B).obj (𝟙_ C)

@[simp]
theorem functorTensorUnit_obj (X : B) : (functorTensorUnit B C).obj X = 𝟙_ C :=
  rfl

@[simp]
theorem functorTensorUnit_map {X Y : B} (f : X ⟶ Y) :
    (functorTensorUnit B C).map f = 𝟙 (𝟙_ C) :=
  rfl

/-- Right distributivity of `natBullet` over `natTensor`:
`((α ⊗ β) • δ)_X = ((α • δ) ⊗ (β • δ))_X`. -/
theorem natTensor_natBullet {F G H K : B ⥤ C} {J L : A ⥤ B}
    (α : F ⟶ G) (β : H ⟶ K) (δ : J ⟶ L) :
    natBullet (natTensor α β) δ = natTensor (natBullet α δ) (natBullet β δ) := by
  ext X
  simp [natBullet_app]

end FunctorTensor

/-! ### 5. Monoidal square-whiskering transfer lemmas -/

namespace MonoidalCategory

/-- Right-tensoring transfer of a commutative comultiplication square in a monoidal category. -/
theorem whiskerRight_comm_sq {X : Type u} [Category.{v} X] [MonoidalCategory X]
    {A B C D E : X} (f : A ⟶ B ⊗ C) (g₁ : A ⟶ E) (g₂ : D ⟶ E) (g₃ : B ⟶ E) (g₄ : C ⟶ E)
    (h : E ⟶ E ⊗ E) (hcomm : g₁ ≫ h = f ≫ (g₃ ⊗ₘ g₄)) :
    (g₁ ⊗ₘ g₂) ≫ (h ▷ E) = (f ▷ D) ≫ ((g₃ ⊗ₘ g₄) ⊗ₘ g₂) := by
  calc (g₁ ⊗ₘ g₂) ≫ (h ▷ E)
      = (g₁ ≫ h) ⊗ₘ (g₂ ≫ 𝟙 E) := by rw [← tensorHom_id, tensorHom_comp_tensorHom]
    _ = (f ≫ (g₃ ⊗ₘ g₄)) ⊗ₘ (𝟙 D ≫ g₂) := by rw [comp_id, id_comp, hcomm]
    _ = (f ▷ D) ≫ ((g₃ ⊗ₘ g₄) ⊗ₘ g₂) := by rw [← tensorHom_comp_tensorHom, tensorHom_id]

/-- Left-tensoring transfer of a commutative comultiplication square in a monoidal category. -/
theorem whiskerLeft_comm_sq {X : Type u} [Category.{v} X] [MonoidalCategory X]
    {A B C D E : X} (f : B ⟶ C ⊗ D) (g₁ : E ⟶ A) (g₂ : E ⟶ C) (g₃ : E ⟶ D) (g₄ : E ⟶ B)
    (h : E ⟶ E ⊗ E) (hcomm : h ≫ (g₂ ⊗ₘ g₃) = g₄ ≫ f) :
    (E ◁ h) ≫ (g₁ ⊗ₘ (g₂ ⊗ₘ g₃)) = (g₁ ⊗ₘ g₄) ≫ (A ◁ f) := by
  calc (E ◁ h) ≫ (g₁ ⊗ₘ (g₂ ⊗ₘ g₃))
      = (𝟙 E ≫ g₁) ⊗ₘ (h ≫ (g₂ ⊗ₘ g₃)) := by rw [← id_tensorHom, tensorHom_comp_tensorHom]
    _ = (g₁ ≫ 𝟙 A) ⊗ₘ (g₄ ≫ f) := by rw [id_comp, comp_id, hcomm]
    _ = (g₁ ⊗ₘ g₄) ≫ (A ◁ f) := by rw [← tensorHom_comp_tensorHom, id_tensorHom]

end MonoidalCategory

section EndofunctorSquareTransfer

variable {C : Type u} [Category.{v} C]

/-- Right horizontal-composition transfer of a commutative square in `C ⥤ C`. -/
theorem natBullet_whiskerRight_comm_sq {F G H I J : C ⥤ C}
    (α : F ⟶ H ⋙ G) (β₁ : F ⟶ J) (β₂ : I ⟶ J) (β₃ : G ⟶ J) (β₄ : H ⟶ J) (δ : J ⟶ J ⋙ J)
    (hcomm : β₁ ≫ δ = α ≫ natBullet β₃ β₄) :
    natBullet β₁ β₂ ≫ natBullet δ (𝟙 J) =
      natBullet α (𝟙 I) ≫ natBullet (natBullet β₃ β₄) β₂ := by
  ext X
  have hX : β₁.app (I.obj X) ≫ δ.app (I.obj X) =
      α.app (I.obj X) ≫ (natBullet β₃ β₄).app (I.obj X) :=
    congrArg (fun τ ↦ τ.app (I.obj X)) hcomm
  change (natBullet β₁ β₂).app X ≫ (natBullet δ (𝟙 J)).app X =
    (natBullet α (𝟙 I)).app X ≫ (natBullet (natBullet β₃ β₄) β₂).app X
  rw [natBullet_app_alt β₁, natBullet_id_right_app, natBullet_id_right_app,
    natBullet_app_alt (natBullet β₃ β₄)]
  rw [assoc, δ.naturality (β₂.app X)]
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map]
  rw [reassoc_of% hX]

/-- Left horizontal-composition transfer of a commutative square in `C ⥤ C`. -/
theorem natBullet_whiskerLeft_comm_sq {F G H I J : C ⥤ C}
    (α : G ⟶ I ⋙ H) (β₁ : J ⟶ F) (β₂ : J ⟶ H) (β₃ : J ⟶ I) (β₄ : J ⟶ G) (δ : J ⟶ J ⋙ J)
    (hcomm : δ ≫ natBullet β₂ β₃ = β₄ ≫ α) :
    natBullet (𝟙 J) δ ≫ natBullet β₁ (natBullet β₂ β₃) =
      natBullet β₁ β₄ ≫ natBullet (𝟙 F) α := by
  ext X
  have hX : F.map (δ.app X) ≫ F.map ((natBullet β₂ β₃).app X) =
      F.map (β₄.app X) ≫ F.map (α.app X) := by
    simpa only [NatTrans.comp_app, Functor.map_comp] using
      congrArg (fun τ ↦ F.map (τ.app X)) hcomm
  change (natBullet (𝟙 J) δ).app X ≫ (natBullet β₁ (natBullet β₂ β₃)).app X =
    (natBullet β₁ β₄).app X ≫ (natBullet (𝟙 F) α).app X
  rw [natBullet_id_left_app, natBullet_app_alt β₁, natBullet_app_alt β₁, natBullet_id_left_app]
  rw [← assoc, β₁.naturality (δ.app X), assoc, hX, assoc]

end EndofunctorSquareTransfer

/-! ### 6. Iterated tensor tuples, object powers, and permutation braidings -/

section TensorTupleAndPermBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Left-associated iterated tensor product `((𝟙_ C ⊗ X 0) ⊗ ⋯) ⊗ X (n - 1)` of an `n`-tuple of
objects `X : Fin n → C`. -/
def tensorTuple : ∀ {n : ℕ}, (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n + 1, X => tensorTuple (fun i : Fin n ↦ X i.castSucc) ⊗ X (Fin.last n)

@[simp, grind =]
theorem tensorTuple_zero (X : Fin 0 → C) : tensorTuple X = 𝟙_ C :=
  rfl

@[simp, grind =]
theorem tensorTuple_succ {n : ℕ} (X : Fin (n + 1) → C) :
    tensorTuple X = tensorTuple (fun i : Fin n ↦ X i.castSucc) ⊗ X (Fin.last n) :=
  rfl

/-- Functorial action of `tensorTuple` on componentwise morphisms `f : ∀ i, X i ⟶ Y i`. -/
def tensorTupleMap : ∀ {n : ℕ} {X Y : Fin n → C}, (∀ i : Fin n, X i ⟶ Y i) →
    (tensorTuple X ⟶ tensorTuple Y)
  | 0, _, _, _ => 𝟙 (𝟙_ C)
  | n + 1, _, _, f => tensorTupleMap (fun i : Fin n ↦ f i.castSucc) ⊗ₘ f (Fin.last n)

@[simp, grind =]
theorem tensorTupleMap_zero {X Y : Fin 0 → C} (f : ∀ i : Fin 0, X i ⟶ Y i) :
    tensorTupleMap f = 𝟙 (𝟙_ C) :=
  rfl

@[simp, grind =]
theorem tensorTupleMap_succ {n : ℕ} {X Y : Fin (n + 1) → C} (f : ∀ i : Fin (n + 1), X i ⟶ Y i) :
    tensorTupleMap f = tensorTupleMap (fun i : Fin n ↦ f i.castSucc) ⊗ₘ f (Fin.last n) :=
  rfl

/-- `tensorTupleMap` sends componentwise identity morphisms to the identity morphism. -/
@[simp]
theorem tensorTupleMap_id : ∀ {n : ℕ} (X : Fin n → C),
    tensorTupleMap (fun i ↦ 𝟙 (X i)) = 𝟙 (tensorTuple X)
  | 0, _ => rfl
  | n + 1, X => by
    simp only [tensorTupleMap_succ, tensorTupleMap_id, id_tensorHom_id, ← tensorTuple_succ]

/-- `tensorTupleMap` preserves componentwise composition. -/
@[reassoc, simp]
theorem tensorTupleMap_comp : ∀ {n : ℕ} {X Y Z : Fin n → C}
    (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i),
    tensorTupleMap (fun i ↦ f i ≫ g i) = tensorTupleMap f ≫ tensorTupleMap g
  | 0, _, _, _, _, _ => by simp
  | n + 1, _, _, _, _, _ => by
    simp only [tensorTupleMap_succ, tensorTupleMap_comp]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- Left-associated `n`-fold tensor power `A^{\otimes n}`, definitionally `tensorTuple (fun _ ↦ A)`
with `tensorPowObj A 0 = 𝟙_ C` and `tensorPowObj A (n + 1) = tensorPowObj A n ⊗ A`. -/
@[reducible] def tensorPowObj (A : C) (n : ℕ) : C :=
  tensorTuple (fun _ : Fin n ↦ A)

/-- Definitional unfolding of `tensorPowObj` via `tensorTuple`. -/
theorem tensorPowObj_def (A : C) (n : ℕ) :
    tensorPowObj A n = tensorTuple (fun _ : Fin n ↦ A) :=
  rfl

@[simp]
theorem tensorPowObj_zero (A : C) : tensorPowObj A 0 = 𝟙_ C :=
  rfl

@[simp]
theorem tensorPowObj_succ (A : C) (n : ℕ) :
    tensorPowObj A (n + 1) = tensorPowObj A n ⊗ A :=
  rfl

/-- Functorial `n`-fold tensor power `f^{\otimes n} : tensorPowObj A n ⟶ tensorPowObj B n`. -/
@[reducible] def tensorPowMap {A B : C} (f : A ⟶ B) (n : ℕ) : tensorPowObj A n ⟶ tensorPowObj B n :=
  tensorTupleMap (fun _ : Fin n ↦ f)

/-- Definitional unfolding of `tensorPowMap` via `tensorTupleMap`. -/
theorem tensorPowMap_def {A B : C} (f : A ⟶ B) (n : ℕ) :
    tensorPowMap f n = tensorTupleMap (fun _ : Fin n ↦ f) :=
  rfl

@[simp]
theorem tensorPowMap_zero {A B : C} (f : A ⟶ B) : tensorPowMap f 0 = 𝟙 (𝟙_ C) :=
  rfl

@[simp]
theorem tensorPowMap_succ {A B : C} (f : A ⟶ B) (n : ℕ) :
    tensorPowMap f (n + 1) = tensorPowMap f n ⊗ₘ f :=
  rfl

theorem tensorPowMap_id (A : C) (n : ℕ) : tensorPowMap (𝟙 A) n = 𝟙 (tensorPowObj A n) :=
  tensorTupleMap_id _

@[reassoc]
theorem tensorPowMap_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (n : ℕ) :
    tensorPowMap (f ≫ g) n = tensorPowMap f n ≫ tensorPowMap g n :=
  tensorTupleMap_comp _ _

/-- Canonical associativity isomorphism
`tensorPowObj A (k + l) ≅ tensorPowObj A k ⊗ tensorPowObj A l`, constructed by right recursion on
`l` without `eqToHom`. -/
def tensorPowAddIso (A : C) (k : ℕ) :
    ∀ l : ℕ, tensorPowObj A (k + l) ≅ tensorPowObj A k ⊗ tensorPowObj A l
  | 0 => (ρ_ (tensorPowObj A k)).symm
  | l + 1 =>
    tensorIso (tensorPowAddIso A k l) (Iso.refl A) ≪≫
      α_ (tensorPowObj A k) (tensorPowObj A l) A

@[simp]
theorem tensorPowAddIso_zero (A : C) (k : ℕ) :
    tensorPowAddIso A k 0 = (ρ_ (tensorPowObj A k)).symm :=
  rfl

@[simp]
theorem tensorPowAddIso_succ (A : C) (k l : ℕ) :
    tensorPowAddIso A k (l + 1) =
      tensorIso (tensorPowAddIso A k l) (Iso.refl A) ≪≫
        α_ (tensorPowObj A k) (tensorPowObj A l) A :=
  rfl

private lemma tensorTupleMap_congr_idx {m : ℕ} {α : Type*} {X Y : α → C}
    (f : ∀ a, X a ⟶ Y a) {u v : Fin m → α} (h : u = v) :
    tensorTupleMap (fun k ↦ f (u k)) ≫
        eqToHom (congrArg (fun w : Fin m → α ↦ tensorTuple (fun k ↦ Y (w k))) h) =
      eqToHom (congrArg (fun w : Fin m → α ↦ tensorTuple (fun k ↦ X (w k))) h) ≫
        tensorTupleMap (fun k ↦ f (v k)) := by
  subst h
  simp

private lemma eqToHom_tensorHom {A₁ A₂ B₁ B₂ : C} (p : A₁ = A₂) (q : B₁ = B₂) :
    eqToHom p ⊗ₘ eqToHom q = eqToHom (congrArg₂ tensorObj p q) := by
  subst p; subst q; simp

omit [MonoidalCategory C] in
private lemma hom_eqToHom_naturality {α : Type*} {X Y : α → C}
    (f : ∀ a, X a ⟶ Y a) {a b : α} (hab : a = b) :
    f a ≫ eqToHom (congrArg Y hab) = eqToHom (congrArg X hab) ≫ f b := by
  subst hab; simp

omit [MonoidalCategory C] in
private lemma eqToHom_comp_three_id {A B D : C} (p₁ : A = B) (p₂ : B = D) (p₃ : D = A) :
    eqToHom p₁ ≫ eqToHom p₂ ≫ eqToHom p₃ = 𝟙 A := by
  subst p₁; subst p₂; simp

private lemma tensorTupleMap_congr_succ {m : ℕ} {α : Type*} {X Y : α → C}
    (f : ∀ a, X a ⟶ Y a) {u : Fin m → α} {v : Fin (m + 1) → α}
    (h : u = fun j ↦ v j.castSucc) :
    (tensorTupleMap (fun k ↦ f (u k)) ⊗ₘ f (v (Fin.last m))) ≫
        eqToHom (by
          rw [tensorTuple_succ (fun i ↦ Y (v i))]
          exact congrArg
            (fun w : Fin m → α ↦ tensorTuple (fun j ↦ Y (w j)) ⊗ Y (v (Fin.last m))) h) =
      eqToHom (by
          rw [tensorTuple_succ (fun i ↦ X (v i))]
          exact congrArg
            (fun w : Fin m → α ↦ tensorTuple (fun j ↦ X (w j)) ⊗ X (v (Fin.last m))) h) ≫
        tensorTupleMap (fun i ↦ f (v i)) := by
  subst h
  let L := tensorTupleMap (fun k ↦ f (v k.castSucc)) ⊗ₘ f (v (Fin.last m))
  let R := tensorTupleMap (fun i ↦ f (v i))
  exact (congrArg₂ CategoryStruct.comp (rfl : L = L) (eqToHom_refl _ _)).trans
    ((comp_id L).trans ((id_comp R).symm.trans
      (congrArg₂ CategoryStruct.comp (eqToHom_refl _ _).symm (rfl : R = R))))

private lemma tensorTupleMap_congr_succ_symm {m : ℕ} {α : Type*} {X Y : α → C}
    (f : ∀ a, X a ⟶ Y a) {v : Fin (m + 1) → α} {u : Fin m → α}
    (h : (fun j ↦ v j.castSucc) = u) :
    tensorTupleMap (fun i ↦ f (v i)) ≫
        eqToHom (by
          rw [tensorTuple_succ (fun i ↦ Y (v i))]
          exact congrArg
            (fun w : Fin m → α ↦ tensorTuple (fun j ↦ Y (w j)) ⊗ Y (v (Fin.last m))) h) =
      eqToHom (by
          rw [tensorTuple_succ (fun i ↦ X (v i))]
          exact congrArg
            (fun w : Fin m → α ↦ tensorTuple (fun j ↦ X (w j)) ⊗ X (v (Fin.last m))) h) ≫
        (tensorTupleMap (fun k ↦ f (u k)) ⊗ₘ f (v (Fin.last m))) := by
  subst h
  let L := tensorTupleMap (fun i ↦ f (v i))
  let R := tensorTupleMap (fun k ↦ f (v k.castSucc)) ⊗ₘ f (v (Fin.last m))
  exact (congrArg₂ CategoryStruct.comp (rfl : L = L) (eqToHom_refl _ _)).trans
    ((comp_id L).trans ((id_comp R).symm.trans
      (congrArg₂ CategoryStruct.comp (eqToHom_refl _ _).symm (rfl : R = R))))

end TensorTupleAndPermBraiding

section PermRestrictHelper

private lemma succAbove_eraseIdx {n : ℕ} (p x : Fin (n + 1)) (hx : x ≠ p) :
    p.succAbove
      (if h : x.val < p.val then
        ⟨x.val, by omega⟩
      else
        ⟨x.val - 1, by
          have hne : x.val ≠ p.val := fun he ↦ hx (Fin.ext he)
          omega⟩) = x := by
  have hne : x.val ≠ p.val := fun he ↦ hx (Fin.ext he)
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs with h₁ h₂
  · rfl
  · change x.val - 1 < p.val at h₂
    omega
  · change x.val - 1 + 1 = x.val
    omega

/-- Restriction of a permutation `σ : Equiv.Perm (Fin (n + 1))` to `Equiv.Perm (Fin n)` obtained by
removing the pair `σ.symm (Fin.last n) ↦ Fin.last n`. -/
noncomputable def permRestrictLast {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin n) :=
  (Equiv.ofBijective
    (fun j : Fin n ↦
      if h : (σ.symm j.castSucc).val < (σ.symm (Fin.last n)).val then
        ⟨(σ.symm j.castSucc).val, by omega⟩
      else
        ⟨(σ.symm j.castSucc).val - 1, by
          have hne : (σ.symm j.castSucc).val ≠ (σ.symm (Fin.last n)).val :=
            fun he ↦ Fin.castSucc_ne_last j (σ.symm.injective (Fin.ext he))
          omega⟩)
    (by
      rw [Nat.bijective_iff_injective_and_card]
      refine ⟨fun j₁ j₂ h ↦ ?_, rfl⟩
      have hsucc := congrArg (σ.symm (Fin.last n)).succAbove h
      rw [succAbove_eraseIdx (σ.symm (Fin.last n)) (σ.symm j₁.castSucc)
          (fun heq ↦ Fin.castSucc_ne_last j₁ (σ.symm.injective heq)),
        succAbove_eraseIdx (σ.symm (Fin.last n)) (σ.symm j₂.castSucc)
          (fun heq ↦ Fin.castSucc_ne_last j₂ (σ.symm.injective heq))] at hsucc
      exact Fin.castSucc_injective n (σ.symm.injective hsucc))).symm

/-- `permRestrictLast σ` intertwines `σ.symm` on `Fin.castSucc` via
`(σ.symm (Fin.last n)).succAbove`. -/
theorem succAbove_permRestrictLast_symm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (σ.symm (Fin.last n)).succAbove ((permRestrictLast σ).symm j) = σ.symm j.castSucc :=
  succAbove_eraseIdx (σ.symm (Fin.last n)) (σ.symm j.castSucc)
    (fun heq ↦ Fin.castSucc_ne_last j (σ.symm.injective heq))

/-- Restricting the identity permutation on `Fin (n + 1)` yields the identity on `Fin n`. -/
@[simp]
theorem permRestrictLast_one (n : ℕ) :
    permRestrictLast (1 : Equiv.Perm (Fin (n + 1))) = 1 := by
  apply Equiv.symm_bijective.injective
  ext j
  have h := succAbove_permRestrictLast_symm (1 : Equiv.Perm (Fin (n + 1))) j
  have hlast : (1 : Equiv.Perm (Fin (n + 1))).symm (Fin.last n) = Fin.last n := rfl
  rw [hlast] at h
  have hcast : (Fin.last n).succAbove j = j.castSucc := by simp
  have hinj : (Fin.last n).succAbove ((permRestrictLast 1).symm j) = (Fin.last n).succAbove j :=
    h.trans hcast.symm
  exact congrArg Fin.val ((Fin.last n).succAbove_right_injective hinj)

end PermRestrictHelper

section BraidedPermutation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

private lemma succAbove_castSucc_apply {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    (j.succAbove k).castSucc = j.castSucc.succAbove k.castSucc := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma succAbove_castSucc_last {n : ℕ} (j : Fin (n + 1)) :
    j.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
  have hj := j.isLt
  split_ifs with h
  · exact absurd h (by omega)
  · rfl

/-- Recursive braided-monoidal isomorphism extracting the `i`-th factor of `tensorTuple X` into
the rightmost slot: `tensorTuple X ≅ tensorTuple (fun k ↦ X (i.succAbove k)) ⊗ X i`. -/
def tensorExtractLast : ∀ {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 1) → C),
    tensorTuple X ≅ tensorTuple (fun k ↦ X (i.succAbove k)) ⊗ X i
  | 0, i, X =>
    eqToIso (by
      obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
      rw [tensorTuple_succ X]
      exact congrArg (fun w : Fin 0 → Fin 1 ↦ tensorTuple (fun k ↦ X (w k)) ⊗ X (Fin.last 0))
        (Fin.succAbove_last (n := 0)).symm)
  | n + 1, i, X =>
    i.lastCases
      (eqToIso (by
        rw [tensorTuple_succ X]
        exact congrArg
          (fun w : Fin (n + 1) → Fin (n + 2) ↦
            tensorTuple (fun k ↦ X (w k)) ⊗ X (Fin.last (n + 1)))
          (Fin.succAbove_last (n := n + 1)).symm))
      (fun j ↦
        tensorIso (tensorExtractLast j (fun r : Fin (n + 1) ↦ X r.castSucc))
            (Iso.refl (X (Fin.last (n + 1)))) ≪≫
          α_ (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc)) (X j.castSucc)
            (X (Fin.last (n + 1))) ≪≫
          whiskerLeftIso (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc))
            (β_ (X j.castSucc) (X (Fin.last (n + 1)))) ≪≫
          (α_ (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc)) (X (Fin.last (n + 1)))
            (X j.castSucc)).symm ≪≫
          tensorIso
            (eqToIso (by
              rw [tensorTuple_succ (fun k ↦ X (j.castSucc.succAbove k))]
              exact congrArg₂ tensorObj
                (congrArg tensorTuple (funext fun k : Fin n ↦
                  congrArg X (succAbove_castSucc_apply j k)))
                (congrArg X (succAbove_castSucc_last j).symm)))
            (Iso.refl (X j.castSucc)))

/-- Extracting the final index `Fin.last n` is the identity up to tuple reindexing. -/
theorem tensorExtractLast_last {n : ℕ} (X : Fin (n + 1) → C) :
    (tensorExtractLast (Fin.last n) X).hom =
      eqToHom (by
        rw [tensorTuple_succ X]
        exact congrArg (fun w : Fin n → Fin (n + 1) ↦
          tensorTuple (fun k ↦ X (w k)) ⊗ X (Fin.last n))
          (Fin.succAbove_last (n := n)).symm) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [tensorExtractLast, Fin.lastCases_last]
    rfl

/-- Naturality of `tensorExtractLast` with respect to componentwise morphisms. -/
@[reassoc]
theorem tensorTupleMap_tensorExtractLast : ∀ {n : ℕ} (i : Fin (n + 1)) {X Y : Fin (n + 1) → C}
    (f : ∀ k, X k ⟶ Y k),
    tensorTupleMap f ≫ (tensorExtractLast i Y).hom =
      (tensorExtractLast i X).hom ≫
        (tensorTupleMap (fun k ↦ f (i.succAbove k)) ⊗ₘ f i)
  | 0, i, X, Y, f => by
    obtain rfl : i = Fin.last 0 := Fin.ext (by omega)
    change tensorTupleMap (fun r : Fin 1 ↦ f r) ≫ _ = _
    exact tensorTupleMap_congr_succ_symm f (v := id) (Fin.succAbove_last (n := 0)).symm
  | n + 1, i, X, Y, f => by
    refine i.lastCases ?_ (fun j ↦ ?_)
    · simp only [tensorExtractLast, Fin.lastCases_last, eqToIso.hom]
      exact tensorTupleMap_congr_succ_symm f (v := id) (Fin.succAbove_last (n := n + 1)).symm
    · rw [tensorTupleMap_succ, tensorExtractLast, Fin.lastCases_castSucc,
        tensorExtractLast, Fin.lastCases_castSucc]
      change (tensorTupleMap (fun k : Fin (n + 1) ↦ f k.castSucc) ⊗ₘ f (Fin.last (n + 1))) ≫
          ((tensorExtractLast j (fun r : Fin (n + 1) ↦ Y r.castSucc)).hom ⊗ₘ
            𝟙 (Y (Fin.last (n + 1)))) ≫
          (α_ (tensorTuple (fun k : Fin n ↦ Y (j.succAbove k).castSucc)) (Y j.castSucc)
            (Y (Fin.last (n + 1)))).hom ≫
          (tensorTuple (fun k : Fin n ↦ Y (j.succAbove k).castSucc) ◁
            (β_ (Y j.castSucc) (Y (Fin.last (n + 1)))).hom) ≫
          (α_ (tensorTuple (fun k : Fin n ↦ Y (j.succAbove k).castSucc)) (Y (Fin.last (n + 1)))
            (Y j.castSucc)).inv ≫
          (eqToHom (by
            rw [tensorTuple_succ (fun k ↦ Y (j.castSucc.succAbove k))]
            exact congrArg₂ tensorObj
              (congrArg tensorTuple (funext fun k : Fin n ↦
                congrArg Y (succAbove_castSucc_apply j k)))
              (congrArg Y (succAbove_castSucc_last j).symm)) ⊗ₘ 𝟙 (Y j.castSucc)) =
        (((tensorExtractLast j (fun r : Fin (n + 1) ↦ X r.castSucc)).hom ⊗ₘ
            𝟙 (X (Fin.last (n + 1)))) ≫
          (α_ (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc)) (X j.castSucc)
            (X (Fin.last (n + 1)))).hom ≫
          (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc) ◁
            (β_ (X j.castSucc) (X (Fin.last (n + 1)))).hom) ≫
          (α_ (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc)) (X (Fin.last (n + 1)))
            (X j.castSucc)).inv ≫
          (eqToHom (by
            rw [tensorTuple_succ (fun k ↦ X (j.castSucc.succAbove k))]
            exact congrArg₂ tensorObj
              (congrArg tensorTuple (funext fun k : Fin n ↦
                congrArg X (succAbove_castSucc_apply j k)))
              (congrArg X (succAbove_castSucc_last j).symm)) ⊗ₘ 𝟙 (X j.castSucc))) ≫
        (tensorTupleMap (fun k : Fin (n + 1) ↦ f (j.castSucc.succAbove k)) ⊗ₘ f j.castSucc)
      have ih := tensorTupleMap_tensorExtractLast j
        (X := fun r : Fin (n + 1) ↦ X r.castSucc)
        (Y := fun r : Fin (n + 1) ↦ Y r.castSucc)
        (fun r ↦ f r.castSucc)
      have hmid :
          (tensorTupleMap (fun k : Fin (n + 1) ↦ f k.castSucc) ⊗ₘ f (Fin.last (n + 1))) ≫
            ((tensorExtractLast j (fun r : Fin (n + 1) ↦ Y r.castSucc)).hom ⊗ₘ
              𝟙 (Y (Fin.last (n + 1)))) =
          ((tensorExtractLast j (fun r : Fin (n + 1) ↦ X r.castSucc)).hom ⊗ₘ
            𝟙 (X (Fin.last (n + 1)))) ≫
            ((tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ f j.castSucc) ⊗ₘ
              f (Fin.last (n + 1))) := by
        calc (tensorTupleMap (fun k : Fin (n + 1) ↦ f k.castSucc) ⊗ₘ f (Fin.last (n + 1))) ≫
              ((tensorExtractLast j (fun r : Fin (n + 1) ↦ Y r.castSucc)).hom ⊗ₘ
                𝟙 (Y (Fin.last (n + 1))))
            = (tensorTupleMap (fun k : Fin (n + 1) ↦ f k.castSucc) ≫
                (tensorExtractLast j (fun r : Fin (n + 1) ↦ Y r.castSucc)).hom) ⊗ₘ
              (f (Fin.last (n + 1)) ≫ 𝟙 (Y (Fin.last (n + 1)))) := by
                rw [tensorHom_comp_tensorHom]
          _ = ((tensorExtractLast j (fun r : Fin (n + 1) ↦ X r.castSucc)).hom ≫
                (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ f j.castSucc)) ⊗ₘ
              (𝟙 (X (Fin.last (n + 1))) ≫ f (Fin.last (n + 1))) := by
                rw [ih, comp_id, id_comp]
          _ = ((tensorExtractLast j (fun r : Fin (n + 1) ↦ X r.castSucc)).hom ⊗ₘ
                𝟙 (X (Fin.last (n + 1)))) ≫
              ((tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ f j.castSucc) ⊗ₘ
                f (Fin.last (n + 1))) := by
                rw [← tensorHom_comp_tensorHom]
      rw [reassoc_of% hmid]
      simp only [Category.assoc]
      congr 1
      rw [associator_naturality_assoc]
      congr 1
      have hstep :
          (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
              (f j.castSucc ⊗ₘ f (Fin.last (n + 1)))) ≫
            (tensorTuple (fun k : Fin n ↦ Y (j.succAbove k).castSucc) ◁
              (β_ (Y j.castSucc) (Y (Fin.last (n + 1)))).hom) =
          (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc) ◁
              (β_ (X j.castSucc) (X (Fin.last (n + 1)))).hom) ≫
            (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
              (f (Fin.last (n + 1)) ⊗ₘ f j.castSucc)) := by
        calc (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
                (f j.castSucc ⊗ₘ f (Fin.last (n + 1)))) ≫
              (tensorTuple (fun k : Fin n ↦ Y (j.succAbove k).castSucc) ◁
                (β_ (Y j.castSucc) (Y (Fin.last (n + 1)))).hom)
            = (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ≫ 𝟙 _) ⊗ₘ
              ((f j.castSucc ⊗ₘ f (Fin.last (n + 1))) ≫
                (β_ (Y j.castSucc) (Y (Fin.last (n + 1)))).hom) := by
                rw [← id_tensorHom, tensorHom_comp_tensorHom]
          _ = (𝟙 _ ≫ tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc)) ⊗ₘ
              ((β_ (X j.castSucc) (X (Fin.last (n + 1)))).hom ≫
                (f (Fin.last (n + 1)) ⊗ₘ f j.castSucc)) := by
                rw [comp_id, id_comp, BraidedCategory.braiding_naturality]
          _ = (tensorTuple (fun k : Fin n ↦ X (j.succAbove k).castSucc) ◁
                (β_ (X j.castSucc) (X (Fin.last (n + 1)))).hom) ≫
              (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
                (f (Fin.last (n + 1)) ⊗ₘ f j.castSucc)) := by
                rw [← tensorHom_comp_tensorHom, id_tensorHom]
      rw [reassoc_of% hstep]
      congr 1
      rw [associator_inv_naturality_assoc]
      congr 1
      have hc :
          tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ≫
            eqToHom (congrArg tensorTuple (funext fun k : Fin n ↦
              congrArg Y (succAbove_castSucc_apply j k))) =
          eqToHom (congrArg tensorTuple (funext fun k : Fin n ↦
              congrArg X (succAbove_castSucc_apply j k))) ≫
            tensorTupleMap (fun k : Fin n ↦ f (j.castSucc.succAbove k.castSucc)) :=
        tensorTupleMap_congr_idx f (funext fun k ↦ succAbove_castSucc_apply j k)
      have hl : ∀ (Z : Fin (n + 2) → C),
          Z (Fin.last (n + 1)) = Z (j.castSucc.succAbove (Fin.last n)) :=
        fun Z ↦ congrArg Z (succAbove_castSucc_last j).symm
      have hlast_nat :
          f (Fin.last (n + 1)) ≫ eqToHom (hl Y) =
            eqToHom (hl X) ≫ f (j.castSucc.succAbove (Fin.last n)) :=
        hom_eqToHom_naturality f (succAbove_castSucc_last j).symm
      have heq_left :
          (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
              f (Fin.last (n + 1))) ≫
            eqToHom (by
              rw [tensorTuple_succ (fun k ↦ Y (j.castSucc.succAbove k))]
              exact congrArg₂ tensorObj
                (congrArg tensorTuple (funext fun k : Fin n ↦
                  congrArg Y (succAbove_castSucc_apply j k)))
                (congrArg Y (succAbove_castSucc_last j).symm)) =
          eqToHom (by
              rw [tensorTuple_succ (fun k ↦ X (j.castSucc.succAbove k))]
              exact congrArg₂ tensorObj
                (congrArg tensorTuple (funext fun k : Fin n ↦
                  congrArg X (succAbove_castSucc_apply j k)))
                (congrArg X (succAbove_castSucc_last j).symm)) ≫
            tensorTupleMap (fun k : Fin (n + 1) ↦ f (j.castSucc.succAbove k)) := by
        have h1 :
            (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
                f (Fin.last (n + 1))) ≫
              eqToHom (congrArg₂ tensorObj
                (congrArg tensorTuple (funext fun k : Fin n ↦
                  congrArg Y (succAbove_castSucc_apply j k))) (hl Y)) =
            eqToHom (congrArg₂ tensorObj
                (congrArg tensorTuple (funext fun k : Fin n ↦
                  congrArg X (succAbove_castSucc_apply j k))) (hl X)) ≫
              (tensorTupleMap (fun k : Fin n ↦ f (j.castSucc.succAbove k.castSucc)) ⊗ₘ
                f (j.castSucc.succAbove (Fin.last n))) := by
          rw [← eqToHom_tensorHom
              (congrArg tensorTuple (funext fun k : Fin n ↦
                congrArg Y (succAbove_castSucc_apply j k))) (hl Y),
            ← eqToHom_tensorHom
              (congrArg tensorTuple (funext fun k : Fin n ↦
                congrArg X (succAbove_castSucc_apply j k))) (hl X),
            tensorHom_comp_tensorHom, hc, hlast_nat, ← tensorHom_comp_tensorHom]
        have h2 :
            (tensorTupleMap (fun k : Fin n ↦ f (j.castSucc.succAbove k.castSucc)) ⊗ₘ
                f (j.castSucc.succAbove (Fin.last n))) ≫
              eqToHom (tensorTuple_succ (fun k ↦ Y (j.castSucc.succAbove k))).symm =
            eqToHom (tensorTuple_succ (fun k ↦ X (j.castSucc.succAbove k))).symm ≫
              tensorTupleMap (fun k : Fin (n + 1) ↦ f (j.castSucc.succAbove k)) := by
          simpa using (tensorTupleMap_congr_succ f (v := j.castSucc.succAbove) rfl)
        calc (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
                f (Fin.last (n + 1))) ≫ eqToHom _
            = (tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
                f (Fin.last (n + 1))) ≫
              (eqToHom (congrArg₂ tensorObj
                  (congrArg tensorTuple (funext fun k : Fin n ↦
                    congrArg Y (succAbove_castSucc_apply j k))) (hl Y)) ≫
                eqToHom (tensorTuple_succ (fun k ↦ Y (j.castSucc.succAbove k))).symm) := by
              rw [eqToHom_trans]
          _ = eqToHom (congrArg₂ tensorObj
                (congrArg tensorTuple (funext fun k : Fin n ↦
                  congrArg X (succAbove_castSucc_apply j k))) (hl X)) ≫
              eqToHom (tensorTuple_succ (fun k ↦ X (j.castSucc.succAbove k))).symm ≫
              tensorTupleMap (fun k : Fin (n + 1) ↦ f (j.castSucc.succAbove k)) := by
              rw [← assoc, h1, assoc, h2]
          _ = eqToHom _ ≫ tensorTupleMap (fun k : Fin (n + 1) ↦ f (j.castSucc.succAbove k)) := by
              rw [eqToHom_trans_assoc]
      calc ((tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
              f (Fin.last (n + 1))) ⊗ₘ f j.castSucc) ≫
            (eqToHom _ ⊗ₘ 𝟙 (Y j.castSucc))
          = ((tensorTupleMap (fun k : Fin n ↦ f (j.succAbove k).castSucc) ⊗ₘ
                f (Fin.last (n + 1))) ≫ eqToHom _) ⊗ₘ
              (f j.castSucc ≫ 𝟙 (Y j.castSucc)) := by rw [tensorHom_comp_tensorHom]
        _ = (eqToHom _ ≫ tensorTupleMap (fun k : Fin (n + 1) ↦ f (j.castSucc.succAbove k))) ⊗ₘ
              (𝟙 (X j.castSucc) ≫ f j.castSucc) := by rw [heq_left, comp_id, id_comp]
        _ = (eqToHom _ ⊗ₘ 𝟙 (X j.castSucc)) ≫
              (tensorTupleMap (fun k : Fin (n + 1) ↦ f (j.castSucc.succAbove k)) ⊗ₘ
                f j.castSucc) := by rw [← tensorHom_comp_tensorHom]

/-- Canonical braided-monoidal permutation isomorphism
`permBraiding σ X : tensorTuple X ≅ tensorTuple (fun i ↦ X (σ.symm i))` for
`σ : Equiv.Perm (Fin n)`. -/
noncomputable def permBraiding : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : Fin n → C),
    tensorTuple X ≅ tensorTuple (fun i ↦ X (σ.symm i))
  | 0, _, _ => Iso.refl (𝟙_ C)
  | n + 1, σ, X =>
    tensorExtractLast (σ.symm (Fin.last n)) X ≪≫
      tensorIso
        (permBraiding (permRestrictLast σ)
          (fun k ↦ X ((σ.symm (Fin.last n)).succAbove k)))
        (Iso.refl (X (σ.symm (Fin.last n)))) ≪≫
      eqToIso (by
        rw [tensorTuple_succ (fun i ↦ X (σ.symm i))]
        exact congrArg
          (fun w : Fin n → Fin (n + 1) ↦
            tensorTuple (fun j ↦ X (w j)) ⊗ X (σ.symm (Fin.last n)))
          (funext fun j ↦ succAbove_permRestrictLast_symm σ j))

@[simp]
theorem permBraiding_zero (σ : Equiv.Perm (Fin 0)) (X : Fin 0 → C) :
    permBraiding σ X = Iso.refl (𝟙_ C) :=
  rfl

private lemma permBraiding_eq_one {m : ℕ} {σ : Equiv.Perm (Fin m)} (hσ : σ = 1)
    (Z : Fin m → C) (ih : (permBraiding (1 : Equiv.Perm (Fin m)) Z).hom = 𝟙 (tensorTuple Z)) :
    (permBraiding σ Z).hom =
      eqToHom (show tensorTuple Z = tensorTuple (fun i ↦ Z (σ.symm i)) by
        subst hσ; rfl) := by
  subst hσ
  exact ih.trans (eqToHom_refl _ _).symm

/-- The identity permutation acts on `tensorTuple X` as the identity morphism. -/
@[simp]
theorem permBraiding_one : ∀ {n : ℕ} (X : Fin n → C),
    (permBraiding (1 : Equiv.Perm (Fin n)) X).hom = 𝟙 (tensorTuple X)
  | 0, _ => rfl
  | n + 1, X => by
    have hpb := permBraiding_eq_one (permRestrictLast_one n)
      (fun k ↦ X ((Fin.last n).succAbove k)) (permBraiding_one _)
    have hmid :
        ((permBraiding (permRestrictLast (1 : Equiv.Perm (Fin (n + 1))))
          (fun k ↦ X ((Fin.last n).succAbove k))).hom ⊗ₘ 𝟙 (X (Fin.last n))) =
        eqToHom (congrArg₂ tensorObj
          (show tensorTuple (fun k ↦ X ((Fin.last n).succAbove k)) =
              tensorTuple (fun i ↦ X ((Fin.last n).succAbove ((permRestrictLast 1).symm i))) by
            rw [permRestrictLast_one]; rfl)
          rfl) := by
      rw [hpb, ← eqToHom_refl (X (Fin.last n)) rfl, eqToHom_tensorHom]
    have hp₃ :
        tensorTuple (fun i ↦ X ((Fin.last n).succAbove ((permRestrictLast 1).symm i))) ⊗
          X (Fin.last n) = tensorTuple X := by
      rw [permRestrictLast_one, tensorTuple_succ X]
      exact congrArg (fun w : Fin n → Fin (n + 1) ↦
        tensorTuple (fun i ↦ X (w i)) ⊗ X (Fin.last n)) (Fin.succAbove_last (n := n))
    exact (congrArg₂ (fun a b ↦ a ≫ b) (tensorExtractLast_last X)
      (congrArg₂ (fun a b ↦ a ≫ b) hmid
        (rfl : _ = eqToHom hp₃))).trans
      (eqToHom_comp_three_id _ _ hp₃)

/-- Naturality of `permBraiding` with respect to componentwise morphisms `f : ∀ i, X i ⟶ Y i`. -/
@[reassoc]
theorem tensorTupleMap_permBraiding : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) {X Y : Fin n → C}
    (f : ∀ i, X i ⟶ Y i),
    tensorTupleMap f ≫ (permBraiding σ Y).hom =
      (permBraiding σ X).hom ≫ tensorTupleMap (fun i ↦ f (σ.symm i))
  | 0, _, _, _, _ => rfl
  | n + 1, σ, X, Y, f => by
    simp only [permBraiding, Iso.trans_hom, tensorIso_hom, Iso.refl_hom, eqToIso.hom]
    rw [tensorTupleMap_tensorExtractLast_assoc]
    simp only [Category.assoc]
    congr 1
    have ih := tensorTupleMap_permBraiding (permRestrictLast σ)
      (X := fun k ↦ X ((σ.symm (Fin.last n)).succAbove k))
      (Y := fun k ↦ Y ((σ.symm (Fin.last n)).succAbove k))
      (fun k ↦ f ((σ.symm (Fin.last n)).succAbove k))
    have hmid :
        (tensorTupleMap (fun k ↦ f ((σ.symm (Fin.last n)).succAbove k)) ⊗ₘ
            f (σ.symm (Fin.last n))) ≫
          ((permBraiding (permRestrictLast σ)
              (fun k ↦ Y ((σ.symm (Fin.last n)).succAbove k))).hom ⊗ₘ
            𝟙 (Y (σ.symm (Fin.last n)))) =
        ((permBraiding (permRestrictLast σ)
              (fun k ↦ X ((σ.symm (Fin.last n)).succAbove k))).hom ⊗ₘ
            𝟙 (X (σ.symm (Fin.last n)))) ≫
          (tensorTupleMap (fun k ↦
              f ((σ.symm (Fin.last n)).succAbove ((permRestrictLast σ).symm k))) ⊗ₘ
            f (σ.symm (Fin.last n))) := by
      calc (tensorTupleMap (fun k ↦ f ((σ.symm (Fin.last n)).succAbove k)) ⊗ₘ
              f (σ.symm (Fin.last n))) ≫
            ((permBraiding (permRestrictLast σ)
                (fun k ↦ Y ((σ.symm (Fin.last n)).succAbove k))).hom ⊗ₘ
              𝟙 (Y (σ.symm (Fin.last n))))
          = (tensorTupleMap (fun k ↦ f ((σ.symm (Fin.last n)).succAbove k)) ≫
              (permBraiding (permRestrictLast σ)
                (fun k ↦ Y ((σ.symm (Fin.last n)).succAbove k))).hom) ⊗ₘ
            (f (σ.symm (Fin.last n)) ≫ 𝟙 (Y (σ.symm (Fin.last n)))) := by
              rw [tensorHom_comp_tensorHom]
        _ = ((permBraiding (permRestrictLast σ)
                (fun k ↦ X ((σ.symm (Fin.last n)).succAbove k))).hom ≫
              tensorTupleMap (fun k ↦
                f ((σ.symm (Fin.last n)).succAbove ((permRestrictLast σ).symm k)))) ⊗ₘ
            (𝟙 (X (σ.symm (Fin.last n))) ≫ f (σ.symm (Fin.last n))) := by
              rw [ih, comp_id, id_comp]
        _ = ((permBraiding (permRestrictLast σ)
                (fun k ↦ X ((σ.symm (Fin.last n)).succAbove k))).hom ⊗ₘ
              𝟙 (X (σ.symm (Fin.last n)))) ≫
            (tensorTupleMap (fun k ↦
                f ((σ.symm (Fin.last n)).succAbove ((permRestrictLast σ).symm k))) ⊗ₘ
              f (σ.symm (Fin.last n))) := by
              rw [← tensorHom_comp_tensorHom]
    rw [reassoc_of% hmid]
    congr 1
    exact tensorTupleMap_congr_succ f (v := σ.symm)
      (funext fun j ↦ succAbove_permRestrictLast_symm σ j)

/-- Homogeneous permutation braiding endomorphism on `tensorPowObj A n`. -/
@[reducible] noncomputable def permBraidingPow {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : C) :
    tensorPowObj A n ⟶ tensorPowObj A n :=
  (permBraiding σ (fun _ : Fin n ↦ A)).hom

/-- Definitional unfolding of `permBraidingPow`. -/
theorem permBraidingPow_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : C) :
    permBraidingPow σ A = (permBraiding σ (fun _ : Fin n ↦ A)).hom :=
  rfl

theorem permBraidingPow_one {n : ℕ} (A : C) :
    permBraidingPow (1 : Equiv.Perm (Fin n)) A = 𝟙 (tensorPowObj A n) :=
  permBraiding_one _

/-- Naturality of `permBraidingPow` with respect to any morphism `f : A ⟶ B`. -/
@[reassoc, simp]
theorem tensorPowMap_permBraidingPow {n : ℕ} (σ : Equiv.Perm (Fin n)) {A B : C} (f : A ⟶ B) :
    tensorPowMap f n ≫ permBraidingPow σ B = permBraidingPow σ A ≫ tensorPowMap f n :=
  tensorTupleMap_permBraiding σ (fun _ ↦ f)

end BraidedPermutation

end CategoryTheory
