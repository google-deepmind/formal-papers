module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Data.ZMod.Defs

/-!
# Delooping Symmetric Monoidal Categories and Functors into Single-Object Categories

For a commutative monoid `M`, the delooping single-object category `SingleObj M` carries a
canonical strict-up-to-identity symmetric monoidal structure whose tensor product on morphisms is
multiplication in `M`. By the Eckmann-Hilton interchange law, functoriality of the tensor product
`(f₁ ⊗ₘ f₂) ≫ (g₁ ⊗ₘ g₂) = (f₁ ≫ g₁) ⊗ₘ (f₂ ≫ g₂)` holds because `M` is commutative.

For an additive commutative monoid `A`, functors `C ⥤ SingleObj (Multiplicative A)` correspond to
functions assigning an element `valAdd F f : A` to each morphism `f` in `C` sending identities to
`0` and compositions `f ≫ g` to `valAdd F f + valAdd F g`. They form an additive commutative
monoid under pointwise addition and admit locally finite sums via `finsum`.

When `M` is reduced (`[Subsingleton Mˣ]`, in particular `M = Multiplicative ℕ`), every isomorphism
in `C` maps to `1` in `SingleObj M`, every strong monoidal structure `F.Monoidal` on
`F : C ⥤ SingleObj M` has trivial unit and tensorator (`ε F = 1` and `μ F X Y = 1`), `F.Monoidal`
is a subsingleton, `F` admits a strong monoidal structure if and only if
`F.map (f ⊗ₘ g) = F.map f * F.map g` for all morphisms `f` and `g`, and every strong monoidal
functor out of a braided monoidal category into `SingleObj M` is automatically braided. Over
`Multiplicative (ZMod 2)`, where `(Multiplicative (ZMod 2))ˣ` is nontrivial, uniqueness of strong
monoidal structures fails already on `Discrete Unit ⥤ SingleObj (Multiplicative (ZMod 2))`.

## Main declarations

* `PaperLib.CategoryTheory.SingleObj.instMonoidalCategoryStruct`,
  `PaperLib.CategoryTheory.SingleObj.instMonoidalCategory`,
  `PaperLib.CategoryTheory.SingleObj.instBraidedCategory`,
  `PaperLib.CategoryTheory.SingleObj.instSymmetricCategory`,
  `PaperLib.CategoryTheory.SingleObj.tensorUnit_eq_star`,
  `PaperLib.CategoryTheory.SingleObj.tensorObj_eq_star`,
  `PaperLib.CategoryTheory.SingleObj.tensorHom_def`,
  `PaperLib.CategoryTheory.SingleObj.whiskerLeft_def`,
  `PaperLib.CategoryTheory.SingleObj.whiskerRight_def`,
  `PaperLib.CategoryTheory.SingleObj.associator_hom`,
  `PaperLib.CategoryTheory.SingleObj.associator_inv`,
  `PaperLib.CategoryTheory.SingleObj.leftUnitor_hom`,
  `PaperLib.CategoryTheory.SingleObj.leftUnitor_inv`,
  `PaperLib.CategoryTheory.SingleObj.rightUnitor_hom`,
  `PaperLib.CategoryTheory.SingleObj.rightUnitor_inv`,
  `PaperLib.CategoryTheory.SingleObj.braiding_hom`,
  `PaperLib.CategoryTheory.SingleObj.braiding_inv`: delooping symmetric monoidal structure on
  `SingleObj M` for `[CommMonoid M]` (scoped under `PaperLib.CategoryTheory.SingleObjMonoidal`)
  and its `simp` evaluation lemmas.
* `PaperLib.CategoryTheory.Functor.valAdd`, `PaperLib.CategoryTheory.Functor.ofValAdd`,
  `PaperLib.CategoryTheory.Functor.ofValAdd_def`,
  `PaperLib.CategoryTheory.Functor.singleObj_mul_ext`,
  `PaperLib.CategoryTheory.Functor.singleObj_ext`: additive morphism evaluation, constructor,
  and extensionality for functors into `SingleObj`.
* `PaperLib.CategoryTheory.Functor.instZeroSingleObjMultiplicative`,
  `PaperLib.CategoryTheory.Functor.instAddSingleObjMultiplicative`,
  `PaperLib.CategoryTheory.Functor.instSMulNatSingleObjMultiplicative`,
  `PaperLib.CategoryTheory.Functor.instAddCommMonoidSingleObjMultiplicative`,
  `PaperLib.CategoryTheory.Functor.locallyFiniteSum`: pointwise additive commutative monoid
  structure (scoped under `PaperLib.CategoryTheory.SingleObjMonoidal`) and locally finite sums on
  `C ⥤ SingleObj (Multiplicative A)`.
* `PaperLib.CategoryTheory.SingleObj.eq_one_of_isIso`,
  `PaperLib.CategoryTheory.Functor.map_eq_one_of_isIso`,
  `PaperLib.CategoryTheory.Functor.valAdd_eq_zero_of_isIso`,
  `PaperLib.CategoryTheory.Functor.valAdd_conj_iso`: isomorphism triviality and conjugation
  invariance for functors into `SingleObj M` when `[Subsingleton Mˣ]`.
* `PaperLib.CategoryTheory.Functor.laxMonoidal_ε_eq_one`,
  `PaperLib.CategoryTheory.Functor.laxMonoidal_μ_eq_one`,
  `PaperLib.CategoryTheory.Functor.oplaxMonoidal_η_eq_one`,
  `PaperLib.CategoryTheory.Functor.oplaxMonoidal_δ_eq_one`,
  `PaperLib.CategoryTheory.Functor.instSubsingletonMonoidalSingleObj`,
  `PaperLib.CategoryTheory.Functor.monoidalOfMapTensor`,
  `PaperLib.CategoryTheory.Functor.monoidalOfMapTensor_ε`,
  `PaperLib.CategoryTheory.Functor.monoidalOfMapTensor_μ`,
  `PaperLib.CategoryTheory.Functor.map_tensor_eq_mul`,
  `PaperLib.CategoryTheory.Functor.nonempty_monoidal_singleObj_iff`,
  `PaperLib.CategoryTheory.Functor.monoidalOfValAddTensor`,
  `PaperLib.CategoryTheory.Functor.monoidalOfValAddTensor_ε`,
  `PaperLib.CategoryTheory.Functor.monoidalOfValAddTensor_μ`,
  `PaperLib.CategoryTheory.Functor.valAdd_tensor`,
  `PaperLib.CategoryTheory.Functor.nonempty_monoidal_multiplicative_iff`,
  `PaperLib.CategoryTheory.Functor.instBraidedSingleObj`,
  `PaperLib.CategoryTheory.Functor.monoidalLocallyFiniteSum`,
  `PaperLib.CategoryTheory.Functor.monoidalLocallyFiniteSum_ε`,
  `PaperLib.CategoryTheory.Functor.monoidalLocallyFiniteSum_μ`,
  `PaperLib.CategoryTheory.Functor.instMonoidalLocallyFiniteSum`: strong monoidal rigidity,
  existence criterion, automatic braiding, and closure under locally finite sums for reduced
  target monoids.
* `PaperLib.CategoryTheory.subsingleton_units_multiplicative_nat`,
  `PaperLib.CategoryTheory.instSubsingletonUnitsMultiplicativeNat`,
  `PaperLib.CategoryTheory.nontrivial_units_multiplicative_zmod_two`,
  `PaperLib.CategoryTheory.not_subsingleton_monoidal_singleObj_zmod_two`: reducedness of
  `Multiplicative ℕ` and non-uniqueness of strong monoidal structures into
  `SingleObj (Multiplicative (ZMod 2))`.

## References

* Benjamin Merlin Bumpus, Sophie Libkind, Jordy Lopez Garcia, Layla Sorkatti, Samuel Tenka,
  *Additive Invariants of Open Petri Nets*, arXiv:2303.01643 (2023) (source licensed under CC BY
  4.0).
-/

public section

universe v₁ u u₁ u₂

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor (CoreMonoidal LaxMonoidal Monoidal OplaxMonoidal)

namespace PaperLib.CategoryTheory

/-! ### Section 1: Delooping Symmetric Monoidal Category `SingleObj M` -/

namespace SingleObj

section CommMonoidInstances

variable (M : Type u) [CommMonoid M]

/-- Monoidal structure data on the single-object category `SingleObj M` of a commutative monoid
`M`, with `SingleObj.star M` as tensor product and unit, multiplication in `M` as `tensorHom`,
trivial whiskerings, and identity associators and unitors. -/
@[expose, instance_reducible]
def instMonoidalCategoryStruct : MonoidalCategoryStruct (SingleObj M) where
  tensorObj _ _ := SingleObj.star M
  whiskerLeft _ _ _ g := g
  whiskerRight f _ := f
  tensorHom f g := f * g
  tensorUnit := SingleObj.star M
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.SingleObj.instMonoidalCategoryStruct

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

/-- Delooping monoidal category structure on `SingleObj M` for a commutative monoid `M`. The
interchange law `tensorHom_comp_tensorHom` holds by commutativity of multiplication in `M`. -/
@[expose, instance_reducible]
def instMonoidalCategory : MonoidalCategory (SingleObj M) where
  tensorHom_def f g := mul_comm f g
  id_tensorHom_id _ _ := mul_one (1 : M)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm g₁ g₂ f₁ f₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change (1 : M) * ((f₁ * f₂) * f₃) = (f₁ * (f₂ * f₃)) * 1
    rw [one_mul, mul_one, mul_assoc]
  leftUnitor_naturality f := by
    change (1 : M) * f = f * 1
    rw [one_mul, mul_one]
  rightUnitor_naturality f := by
    change (1 : M) * f = f * 1
    rw [one_mul, mul_one]
  pentagon _ _ _ _ := by
    change ((1 : M) * 1) * 1 = 1 * 1
    simp
  triangle _ _ := by
    change (1 : M) * 1 = 1
    exact mul_one (1 : M)

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.SingleObj.instMonoidalCategory

/-- Canonical braided monoidal structure on `SingleObj M` for a commutative monoid `M`, with
identity braiding isomorphisms. -/
@[expose, instance_reducible]
def instBraidedCategory : BraidedCategory (SingleObj M) where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f := by
    change (1 : M) * f = f * 1
    rw [one_mul, mul_one]
  braiding_naturality_left f _ := by
    change (1 : M) * f = f * 1
    rw [one_mul, mul_one]
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.SingleObj.instBraidedCategory

/-- Canonical symmetric monoidal structure on `SingleObj M` for a commutative monoid `M`. -/
@[expose, instance_reducible]
def instSymmetricCategory : SymmetricCategory (SingleObj M) where
  symmetry _ _ := mul_one (1 : M)

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.SingleObj.instSymmetricCategory

/-- The monoidal unit of `SingleObj M` is `SingleObj.star M`. -/
theorem tensorUnit_eq_star : 𝟙_ (SingleObj M) = SingleObj.star M := by rfl

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [simp]
  PaperLib.CategoryTheory.SingleObj.tensorUnit_eq_star

end CommMonoidInstances

section CommMonoidSimp

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

variable {M : Type u} [CommMonoid M]

/-- Every tensor product of objects in `SingleObj M` equals `SingleObj.star M`. -/
theorem tensorObj_eq_star (X Y : SingleObj M) : X ⊗ Y = SingleObj.star M := by rfl

/-- Tensoring morphisms in `SingleObj M` is multiplication in `M`. -/
theorem tensorHom_def {W X Y Z : SingleObj M} (f : W ⟶ X) (g : Y ⟶ Z) : f ⊗ₘ g = f * g := by rfl

/-- Left whiskering in `SingleObj M` acts as the identity on `M`. -/
theorem whiskerLeft_def (X : SingleObj M) {Y Z : SingleObj M} (g : Y ⟶ Z) : X ◁ g = g := by rfl

/-- Right whiskering in `SingleObj M` acts as the identity on `M`. -/
theorem whiskerRight_def {X Y : SingleObj M} (f : X ⟶ Y) (Z : SingleObj M) : f ▷ Z = f := by rfl

/-- Forward morphism of the associator in `SingleObj M` is `1`. -/
theorem associator_hom (X Y Z : SingleObj M) : (α_ X Y Z).hom = 1 := by rfl

/-- Inverse morphism of the associator in `SingleObj M` is `1`. -/
theorem associator_inv (X Y Z : SingleObj M) : (α_ X Y Z).inv = 1 := by rfl

/-- Forward morphism of the left unitor in `SingleObj M` is `1`. -/
theorem leftUnitor_hom (X : SingleObj M) : (λ_ X).hom = 1 := by rfl

/-- Inverse morphism of the left unitor in `SingleObj M` is `1`. -/
theorem leftUnitor_inv (X : SingleObj M) : (λ_ X).inv = 1 := by rfl

/-- Forward morphism of the right unitor in `SingleObj M` is `1`. -/
theorem rightUnitor_hom (X : SingleObj M) : (ρ_ X).hom = 1 := by rfl

/-- Inverse morphism of the right unitor in `SingleObj M` is `1`. -/
theorem rightUnitor_inv (X : SingleObj M) : (ρ_ X).inv = 1 := by rfl

/-- Forward morphism of the braiding in `SingleObj M` is `1`. -/
theorem braiding_hom (X Y : SingleObj M) : (β_ X Y).hom = 1 := by rfl

/-- Inverse morphism of the braiding in `SingleObj M` is `1`. -/
theorem braiding_inv (X Y : SingleObj M) : (β_ X Y).inv = 1 := by rfl

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [simp, grind =]
  PaperLib.CategoryTheory.SingleObj.tensorObj_eq_star
  PaperLib.CategoryTheory.SingleObj.tensorHom_def
  PaperLib.CategoryTheory.SingleObj.whiskerLeft_def
  PaperLib.CategoryTheory.SingleObj.whiskerRight_def
  PaperLib.CategoryTheory.SingleObj.associator_hom
  PaperLib.CategoryTheory.SingleObj.associator_inv
  PaperLib.CategoryTheory.SingleObj.leftUnitor_hom
  PaperLib.CategoryTheory.SingleObj.leftUnitor_inv
  PaperLib.CategoryTheory.SingleObj.rightUnitor_hom
  PaperLib.CategoryTheory.SingleObj.rightUnitor_inv
  PaperLib.CategoryTheory.SingleObj.braiding_hom
  PaperLib.CategoryTheory.SingleObj.braiding_inv

end CommMonoidSimp

section ReducedMonoid

variable {M : Type u} [Monoid M] [Subsingleton Mˣ]

/-- In `SingleObj M` for a reduced monoid `M` (`[Subsingleton Mˣ]`), every isomorphism equals `1`.
-/
theorem eq_one_of_isIso {X Y : SingleObj M} (f : X ⟶ Y) [IsIso f] : f = 1 := by
  let u : Mˣ :=
    { val := f
      inv := inv f
      val_inv := IsIso.inv_hom_id f
      inv_val := IsIso.hom_inv_id f }
  exact congrArg Units.val (Subsingleton.elim u 1)

end ReducedMonoid

end SingleObj

/-! ### Section 2: Pointwise Additive Algebra and Locally Finite Sums of Functors -/

namespace Functor

section MulExt

variable {C : Type u₁} [Category.{v₁} C] {M : Type u₂} [Monoid M]

/-- Two functors from `C` into `SingleObj M` are equal whenever they agree on every morphism of `C`.
-/
theorem singleObj_mul_ext {F G : C ⥤ SingleObj M}
    (h : ∀ {X Y : C} (f : X ⟶ Y), F.map f = G.map f) : F = G := by
  obtain ⟨obj, map, _, _⟩ := F
  obtain ⟨obj', map', _, _⟩ := G
  obtain rfl : obj = obj' := Subsingleton.elim obj obj'
  obtain rfl : @map = @map' := funext fun _ ↦ funext fun _ ↦ funext fun f ↦ h f
  rfl

end MulExt

section ValAdd

variable {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [AddCommMonoid A]

/-- Additive value `valAdd F f : A` assigned by a functor `F : C ⥤ SingleObj (Multiplicative A)`
to a morphism `f : X ⟶ Y`, defined as `Multiplicative.toAdd (F.map f)`. -/
def valAdd (F : C ⥤ SingleObj (Multiplicative A)) {X Y : C} (f : X ⟶ Y) : A :=
  Multiplicative.toAdd (F.map f)

/-- Unfolding lemma for `PaperLib.CategoryTheory.Functor.valAdd`. -/
theorem valAdd_def (F : C ⥤ SingleObj (Multiplicative A)) {X Y : C} (f : X ⟶ Y) :
    valAdd F f = Multiplicative.toAdd (F.map f) := by rfl

/-- A functor into `SingleObj (Multiplicative A)` assigns `0` to every identity morphism. -/
@[simp, grind =]
theorem valAdd_id (F : C ⥤ SingleObj (Multiplicative A)) (X : C) : valAdd F (𝟙 X) = 0 := by
  simp [valAdd_def, SingleObj.id_as_one]

/-- A functor into `SingleObj (Multiplicative A)` sends a composite `f ≫ g` to the sum
`valAdd F f + valAdd F g`. -/
@[simp, grind =]
theorem valAdd_comp (F : C ⥤ SingleObj (Multiplicative A)) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    valAdd F (f ≫ g) = valAdd F f + valAdd F g := by
  rw [valAdd_def, F.map_comp, SingleObj.comp_as_mul, toAdd_mul, add_comm]
  rfl

/-- Construct a functor `C ⥤ SingleObj (Multiplicative A)` from an additive valuation `val` on
morphisms of `C` sending identities to `0` and compositions to sums. -/
def ofValAdd (val : ∀ {X Y : C}, (X ⟶ Y) → A)
    (map_id : ∀ (X : C), val (𝟙 X) = 0)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), val (f ≫ g) = val f + val g) :
    C ⥤ SingleObj (Multiplicative A) where
  obj _ := SingleObj.star (Multiplicative A)
  map f := Multiplicative.ofAdd (val f)
  map_id X := by simp [map_id X, SingleObj.id_as_one]
  map_comp f g := by
    rw [map_comp f g, SingleObj.comp_as_mul, ← ofAdd_add, add_comm]

/-- Unfolding lemma for `PaperLib.CategoryTheory.Functor.ofValAdd`. -/
theorem ofValAdd_def (val : ∀ {X Y : C}, (X ⟶ Y) → A)
    (map_id : ∀ (X : C), val (𝟙 X) = 0)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), val (f ≫ g) = val f + val g) :
    ofValAdd val map_id map_comp =
      { obj := fun _ ↦ SingleObj.star (Multiplicative A)
        map := fun f ↦ Multiplicative.ofAdd (val f)
        map_id := fun X ↦ by simp [map_id X, SingleObj.id_as_one]
        map_comp := fun f g ↦ by
          rw [map_comp f g, SingleObj.comp_as_mul, ← ofAdd_add, add_comm] } := by rfl

/-- `ofValAdd` sends every object to `SingleObj.star (Multiplicative A)`. -/
@[simp, grind =]
theorem ofValAdd_obj (val : ∀ {X Y : C}, (X ⟶ Y) → A)
    (map_id : ∀ (X : C), val (𝟙 X) = 0)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), val (f ≫ g) = val f + val g) (X : C) :
    (ofValAdd val map_id map_comp).obj X = SingleObj.star (Multiplicative A) := by rfl

/-- `ofValAdd` sends a morphism `f` to `Multiplicative.ofAdd (val f)`. -/
@[simp, grind =]
theorem ofValAdd_map (val : ∀ {X Y : C}, (X ⟶ Y) → A)
    (map_id : ∀ (X : C), val (𝟙 X) = 0)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), val (f ≫ g) = val f + val g)
    {X Y : C} (f : X ⟶ Y) :
    (ofValAdd val map_id map_comp).map f = Multiplicative.ofAdd (val f) := by rfl

/-- Evaluating `valAdd` on `ofValAdd val map_id map_comp` recovers `val`. -/
@[simp, grind =]
theorem valAdd_ofValAdd (val : ∀ {X Y : C}, (X ⟶ Y) → A)
    (map_id : ∀ (X : C), val (𝟙 X) = 0)
    (map_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), val (f ≫ g) = val f + val g)
    {X Y : C} (f : X ⟶ Y) :
    valAdd (ofValAdd val map_id map_comp) f = val f := by rfl

/-- Two functors `F G : C ⥤ SingleObj (Multiplicative A)` are equal whenever their additive values
`valAdd` agree on every morphism. -/
theorem singleObj_ext {F G : C ⥤ SingleObj (Multiplicative A)}
    (h : ∀ {X Y : C} (f : X ⟶ Y), valAdd F f = valAdd G f) : F = G :=
  singleObj_mul_ext fun f ↦ Multiplicative.toAdd.injective (h f)

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [ext]
  PaperLib.CategoryTheory.Functor.singleObj_ext

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

/-- Rebuilding a functor `F : C ⥤ SingleObj (Multiplicative A)` from `valAdd F` via `ofValAdd`
recovers `F`. -/
@[simp]
theorem ofValAdd_valAdd (F : C ⥤ SingleObj (Multiplicative A)) :
    ofValAdd (valAdd F) (valAdd_id F) (fun f g ↦ valAdd_comp F f g) = F := by
  ext f
  rfl

/-- Zero functor `C ⥤ SingleObj (Multiplicative A)` sending every morphism to `0 : A`. -/
@[expose, instance_reducible]
def instZeroSingleObjMultiplicative : Zero (C ⥤ SingleObj (Multiplicative A)) where
  zero := ofValAdd (fun _ ↦ 0) (fun _ ↦ rfl) (fun _ _ ↦ (zero_add 0).symm)

/-- Pointwise sum of functors `C ⥤ SingleObj (Multiplicative A)`. -/
@[expose, instance_reducible]
def instAddSingleObjMultiplicative : Add (C ⥤ SingleObj (Multiplicative A)) where
  add F G := ofValAdd (fun f ↦ valAdd F f + valAdd G f) (fun X ↦ by simp)
    (fun f g ↦ by simp [add_add_add_comm])

/-- Pointwise natural-number scalar multiple of a functor `C ⥤ SingleObj (Multiplicative A)`. -/
@[expose, instance_reducible]
def instSMulNatSingleObjMultiplicative : SMul ℕ (C ⥤ SingleObj (Multiplicative A)) where
  smul n F := ofValAdd (fun f ↦ n • valAdd F f) (fun X ↦ by simp)
    (fun f g ↦ by simp [smul_add])

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.Functor.instZeroSingleObjMultiplicative
  PaperLib.CategoryTheory.Functor.instAddSingleObjMultiplicative
  PaperLib.CategoryTheory.Functor.instSMulNatSingleObjMultiplicative

/-- Evaluating the zero functor on any morphism yields `0`. -/
@[simp, grind =]
theorem valAdd_zero {X Y : C} (f : X ⟶ Y) :
    valAdd (0 : C ⥤ SingleObj (Multiplicative A)) f = 0 := by rfl

/-- Evaluating a sum of functors `F + G` on a morphism adds their values. -/
@[simp, grind =]
theorem valAdd_add (F G : C ⥤ SingleObj (Multiplicative A)) {X Y : C} (f : X ⟶ Y) :
    valAdd (F + G) f = valAdd F f + valAdd G f := by rfl

/-- Evaluating a natural-number multiple `n • F` on a morphism scales `valAdd F f` by `n`. -/
@[simp, grind =]
theorem valAdd_nsmul (n : ℕ) (F : C ⥤ SingleObj (Multiplicative A)) {X Y : C} (f : X ⟶ Y) :
    valAdd (n • F) f = n • valAdd F f := by rfl

/-- Pointwise additive commutative monoid structure on `C ⥤ SingleObj (Multiplicative A)`. -/
@[expose, instance_reducible]
def instAddCommMonoidSingleObjMultiplicative :
    AddCommMonoid (C ⥤ SingleObj (Multiplicative A)) where
  add_assoc F G H := by ext f; exact add_assoc _ _ _
  zero_add F := by ext f; exact zero_add _
  add_zero F := by ext f; exact add_zero _
  nsmul n F := n • F
  nsmul_zero F := by ext f; exact zero_nsmul _
  nsmul_succ n F := by ext f; exact succ_nsmul _ n
  add_comm F G := by ext f; exact add_comm _ _

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.Functor.instAddCommMonoidSingleObjMultiplicative

/-- Evaluating a finite sum of functors `∑ i ∈ s, F i` on a morphism sums `valAdd (F i) f`. -/
@[simp, grind =]
theorem valAdd_sum {ι : Type*} (s : Finset ι) (F : ι → C ⥤ SingleObj (Multiplicative A))
    {X Y : C} (f : X ⟶ Y) :
    valAdd (∑ i ∈ s, F i) f = ∑ i ∈ s, valAdd (F i) f :=
  let evalHom : (C ⥤ SingleObj (Multiplicative A)) →+ A :=
    { toFun := fun G ↦ valAdd G f
      map_zero' := valAdd_zero f
      map_add' := fun G H ↦ valAdd_add G H f }
  map_sum evalHom F s

/-- Locally finite sum of a family of functors `F : ι → C ⥤ SingleObj (Multiplicative A)` whose
evaluations `i ↦ valAdd (F i) f` have finite support on every morphism `f` of `C`, sending `f` to
`Multiplicative.ofAdd (∑ᶠ i, valAdd (F i) f)`. -/
noncomputable def locallyFiniteSum {ι : Type*} (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite) :
    C ⥤ SingleObj (Multiplicative A) :=
  ofValAdd (fun f ↦ ∑ᶠ i, valAdd (F i) f) (fun X ↦ by simp) (fun f g ↦ by
    simp_rw [valAdd_comp]
    exact finsum_add_distrib (hfin f) (hfin g))

/-- Unfolding lemma for `PaperLib.CategoryTheory.Functor.locallyFiniteSum` in terms of
`ofValAdd`. -/
theorem locallyFiniteSum_def {ι : Type*} (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite) :
    locallyFiniteSum F hfin =
      ofValAdd (fun f ↦ ∑ᶠ i, valAdd (F i) f) (fun X ↦ by simp) (fun f g ↦ by
        simp_rw [valAdd_comp]
        exact finsum_add_distrib (hfin f) (hfin g)) := by rfl

/-- Action of `locallyFiniteSum F hfin` on a morphism `f`. -/
@[simp, grind =]
theorem locallyFiniteSum_map {ι : Type*} (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite)
    {X Y : C} (f : X ⟶ Y) :
    (locallyFiniteSum F hfin).map f = Multiplicative.ofAdd (∑ᶠ i, valAdd (F i) f) := by rfl

/-- Evaluating `valAdd` on `locallyFiniteSum F hfin` yields `∑ᶠ i, valAdd (F i) f`. -/
@[simp, grind =]
theorem valAdd_locallyFiniteSum {ι : Type*} (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite)
    {X Y : C} (f : X ⟶ Y) :
    valAdd (locallyFiniteSum F hfin) f = ∑ᶠ i, valAdd (F i) f := by rfl

end ValAdd

/-! ### Section 3: Reduced Monoid Rigidity and Strong Monoidal Criterion -/

section ReducedIso

variable {C : Type u₁} [Category.{v₁} C]

/-- Any functor from `C` into `SingleObj M` for a reduced monoid `M` (`[Subsingleton Mˣ]`) maps
every isomorphism in `C` to `1`. -/
theorem map_eq_one_of_isIso {M : Type u₂} [Monoid M] [Subsingleton Mˣ]
    (F : C ⥤ SingleObj M) {X Y : C} (f : X ⟶ Y) [IsIso f] : F.map f = 1 :=
  SingleObj.eq_one_of_isIso (F.map f)

/-- Any functor from `C` into `SingleObj (Multiplicative A)` with
`[Subsingleton (Multiplicative A)ˣ]` assigns additive value `0` to every isomorphism in `C`. -/
theorem valAdd_eq_zero_of_isIso {A : Type u₂} [AddCommMonoid A]
    [Subsingleton (Multiplicative A)ˣ] (F : C ⥤ SingleObj (Multiplicative A))
    {X Y : C} (f : X ⟶ Y) [IsIso f] : valAdd F f = 0 := by
  rw [valAdd_def, map_eq_one_of_isIso F f, toAdd_one]

/-- Pre- and post-composing with isomorphisms in `C` leaves `valAdd F` invariant whenever
`[Subsingleton (Multiplicative A)ˣ]`. -/
theorem valAdd_conj_iso {A : Type u₂} [AddCommMonoid A] [Subsingleton (Multiplicative A)ˣ]
    (F : C ⥤ SingleObj (Multiplicative A)) {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (f : X' ⟶ Y') : valAdd F (e.hom ≫ f ≫ e'.inv) = valAdd F f := by
  rw [valAdd_comp, valAdd_comp, valAdd_eq_zero_of_isIso F e.hom,
    valAdd_eq_zero_of_isIso F e'.inv, zero_add, add_zero]

end ReducedIso

section ReducedMonoidal

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
variable {M : Type u₂} [CommMonoid M] [Subsingleton Mˣ]

/-- For a strong monoidal functor `F : C ⥤ SingleObj M` into the delooping of a reduced commutative
monoid `M`, the lax unit morphism `LaxMonoidal.ε F` equals `1`. -/
theorem laxMonoidal_ε_eq_one (F : C ⥤ SingleObj M) [F.Monoidal] : LaxMonoidal.ε F = 1 :=
  SingleObj.eq_one_of_isIso (LaxMonoidal.ε F)

/-- For a strong monoidal functor `F : C ⥤ SingleObj M` into the delooping of a reduced commutative
monoid `M`, every lax tensorator component `LaxMonoidal.μ F X Y` equals `1`. -/
theorem laxMonoidal_μ_eq_one (F : C ⥤ SingleObj M) [F.Monoidal] (X Y : C) :
    LaxMonoidal.μ F X Y = 1 := SingleObj.eq_one_of_isIso (LaxMonoidal.μ F X Y)

/-- For a strong monoidal functor `F : C ⥤ SingleObj M` into the delooping of a reduced commutative
monoid `M`, the oplax counit morphism `OplaxMonoidal.η F` equals `1`. -/
theorem oplaxMonoidal_η_eq_one (F : C ⥤ SingleObj M) [F.Monoidal] : OplaxMonoidal.η F = 1 :=
  SingleObj.eq_one_of_isIso (OplaxMonoidal.η F)

/-- For a strong monoidal functor `F : C ⥤ SingleObj M` into the delooping of a reduced commutative
monoid `M`, every oplax cotensorator component `OplaxMonoidal.δ F X Y` equals `1`. -/
theorem oplaxMonoidal_δ_eq_one (F : C ⥤ SingleObj M) [F.Monoidal] (X Y : C) :
    OplaxMonoidal.δ F X Y = 1 := SingleObj.eq_one_of_isIso (OplaxMonoidal.δ F X Y)

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [simp, grind =]
  PaperLib.CategoryTheory.Functor.laxMonoidal_ε_eq_one
  PaperLib.CategoryTheory.Functor.laxMonoidal_μ_eq_one
  PaperLib.CategoryTheory.Functor.oplaxMonoidal_η_eq_one
  PaperLib.CategoryTheory.Functor.oplaxMonoidal_δ_eq_one

/-- When `M` is a reduced commutative monoid (`[Subsingleton Mˣ]`), any functor
`F : C ⥤ SingleObj M` admits at most one strong monoidal structure `F.Monoidal`. -/
theorem instSubsingletonMonoidalSingleObj (F : C ⥤ SingleObj M) :
    Subsingleton F.Monoidal where
  allEq m₁ m₂ := by
    apply Monoidal.toLaxMonoidal_injective F
    ext
    · rw [@laxMonoidal_ε_eq_one _ _ _ _ _ _ F m₁, @laxMonoidal_ε_eq_one _ _ _ _ _ _ F m₂]
    · rw [@laxMonoidal_μ_eq_one _ _ _ _ _ _ F m₁, @laxMonoidal_μ_eq_one _ _ _ _ _ _ F m₂]

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.Functor.instSubsingletonMonoidalSingleObj

/-- Construct the unique strong monoidal structure on `F : C ⥤ SingleObj M` (for reduced `M`) from
multiplicativity on tensor products of morphisms `F.map (f ⊗ₘ g) = F.map f * F.map g`. -/
@[instance_reducible]
def monoidalOfMapTensor (F : C ⥤ SingleObj M)
    (h : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), F.map (f ⊗ₘ g) = F.map f * F.map g) :
    F.Monoidal :=
  CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := fun {X Y} f X' ↦ by
        rw [← tensorHom_id f X', h, F.map_id, SingleObj.id_as_one, mul_one]
        change (1 : M) * F.map f = F.map f * 1
        rw [one_mul, mul_one]
      μIso_hom_natural_right := fun {X Y} X' f ↦ by
        rw [← id_tensorHom X' f, h, F.map_id, SingleObj.id_as_one, one_mul]
        change (1 : M) * F.map f = F.map f * 1
        rw [one_mul, mul_one]
      associativity := fun X Y Z ↦ by
        rw [map_eq_one_of_isIso F (α_ X Y Z).hom, SingleObj.associator_hom]
        rfl
      left_unitality := fun X ↦ by
        rw [map_eq_one_of_isIso F (λ_ X).hom, SingleObj.leftUnitor_hom]
        change (1 : M) = (1 * 1) * 1
        simp
      right_unitality := fun X ↦ by
        rw [map_eq_one_of_isIso F (ρ_ X).hom, SingleObj.rightUnitor_hom]
        change (1 : M) = (1 * 1) * 1
        simp }

/-- The lax unit morphism of `monoidalOfMapTensor F h` equals `1`. -/
theorem monoidalOfMapTensor_ε (F : C ⥤ SingleObj M)
    (h : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), F.map (f ⊗ₘ g) = F.map f * F.map g) :
    @LaxMonoidal.ε _ _ _ _ _ _ F (monoidalOfMapTensor F h).toLaxMonoidal = 1 := by rfl

/-- Every lax tensorator component of `monoidalOfMapTensor F h` equals `1`. -/
theorem monoidalOfMapTensor_μ (F : C ⥤ SingleObj M)
    (h : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), F.map (f ⊗ₘ g) = F.map f * F.map g)
    (X Y : C) :
    @LaxMonoidal.μ _ _ _ _ _ _ F (monoidalOfMapTensor F h).toLaxMonoidal X Y = 1 := by rfl

/-- A strong monoidal functor `F : C ⥤ SingleObj M` into the delooping of a reduced commutative
monoid sends every tensor product of morphisms `f ⊗ₘ g` to `F.map f * F.map g`. -/
theorem map_tensor_eq_mul (F : C ⥤ SingleObj M) [F.Monoidal] {W X Y Z : C}
    (f : W ⟶ X) (g : Y ⟶ Z) : F.map (f ⊗ₘ g) = F.map f * F.map g := by
  rw [Monoidal.map_tensor, oplaxMonoidal_δ_eq_one F, laxMonoidal_μ_eq_one F,
    SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.tensorHom_def, one_mul, mul_one]

/-- When `M` is a reduced commutative monoid, `F : C ⥤ SingleObj M` admits a strong monoidal
structure if and only if `F.map (f ⊗ₘ g) = F.map f * F.map g` for all morphisms `f` and `g`. -/
theorem nonempty_monoidal_singleObj_iff (F : C ⥤ SingleObj M) :
    Nonempty F.Monoidal ↔
      ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), F.map (f ⊗ₘ g) = F.map f * F.map g :=
  ⟨fun ⟨m⟩ _ _ _ _ f g ↦ @map_tensor_eq_mul _ _ _ _ _ _ F m _ _ _ _ f g,
    fun h ↦ ⟨monoidalOfMapTensor F h⟩⟩

end ReducedMonoidal

section ReducedBraided

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C] [BraidedCategory.{v₁} C]
variable {M : Type u₂} [CommMonoid M] [Subsingleton Mˣ]

/-- When `C` is braided monoidal and `M` is a reduced commutative monoid, every strong monoidal
functor `F : C ⥤ SingleObj M` is automatically braided. -/
@[instance_reducible]
def instBraidedSingleObj (F : C ⥤ SingleObj M) [F.Monoidal] :
    F.Braided where
  braided X Y := by
    rw [laxMonoidal_μ_eq_one F X Y, laxMonoidal_μ_eq_one F Y X,
      map_eq_one_of_isIso F (β_ X Y).hom, SingleObj.braiding_hom]

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.Functor.instBraidedSingleObj

end ReducedBraided

section ReducedMultiplicativeMonoidal

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory.{v₁} C]
variable {A : Type u₂} [AddCommMonoid A] [Subsingleton (Multiplicative A)ˣ]

/-- Construct the unique strong monoidal structure on `F : C ⥤ SingleObj (Multiplicative A)`
(when `[Subsingleton (Multiplicative A)ˣ]`) from additivity on tensor products of morphisms
`valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g`. -/
@[instance_reducible]
def monoidalOfValAddTensor (F : C ⥤ SingleObj (Multiplicative A))
    (h : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g) :
    F.Monoidal :=
  monoidalOfMapTensor F fun f g ↦ Multiplicative.toAdd.injective (by
    rw [toAdd_mul]
    exact h f g)

/-- The lax unit morphism of `monoidalOfValAddTensor F h` equals `1`. -/
theorem monoidalOfValAddTensor_ε (F : C ⥤ SingleObj (Multiplicative A))
    (h : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g) :
    @LaxMonoidal.ε _ _ _ _ _ _ F (monoidalOfValAddTensor F h).toLaxMonoidal =
      (1 : Multiplicative A) := by rfl

/-- Every lax tensorator component of `monoidalOfValAddTensor F h` equals `1`. -/
theorem monoidalOfValAddTensor_μ (F : C ⥤ SingleObj (Multiplicative A))
    (h : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g)
    (X Y : C) :
    @LaxMonoidal.μ _ _ _ _ _ _ F (monoidalOfValAddTensor F h).toLaxMonoidal X Y =
      (1 : Multiplicative A) := by rfl

/-- A strong monoidal functor `F : C ⥤ SingleObj (Multiplicative A)` (with
`[Subsingleton (Multiplicative A)ˣ]`) satisfies
`valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g`. -/
@[simp, grind =]
theorem valAdd_tensor (F : C ⥤ SingleObj (Multiplicative A)) [F.Monoidal]
    {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g := by
  rw [valAdd_def, map_tensor_eq_mul F, toAdd_mul]
  rfl

/-- When `[Subsingleton (Multiplicative A)ˣ]`, a functor `F : C ⥤ SingleObj (Multiplicative A)`
admits a strong monoidal structure if and only if `valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g`
for all morphisms `f` and `g`. -/
theorem nonempty_monoidal_multiplicative_iff (F : C ⥤ SingleObj (Multiplicative A)) :
    Nonempty F.Monoidal ↔
      ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
        valAdd F (f ⊗ₘ g) = valAdd F f + valAdd F g :=
  ⟨fun ⟨m⟩ _ _ _ _ f g ↦ @valAdd_tensor _ _ _ _ _ _ F m _ _ _ _ f g,
    fun h ↦ ⟨monoidalOfValAddTensor F h⟩⟩

/-- Strong monoidal structure on the zero functor `0 : C ⥤ SingleObj (Multiplicative A)` when
`[Subsingleton (Multiplicative A)ˣ]`. -/
@[instance_reducible]
def instMonoidalZeroSingleObjMultiplicative :
    (0 : C ⥤ SingleObj (Multiplicative A)).Monoidal :=
  monoidalOfValAddTensor 0 fun _ _ ↦ (add_zero 0).symm

/-- Pointwise sum `F + G` of strong monoidal functors into `SingleObj (Multiplicative A)` is strong
monoidal when `[Subsingleton (Multiplicative A)ˣ]`. -/
@[instance_reducible]
def instMonoidalAddSingleObjMultiplicative
    (F G : C ⥤ SingleObj (Multiplicative A)) [F.Monoidal] [G.Monoidal] :
    (F + G).Monoidal :=
  monoidalOfValAddTensor (F + G) fun f g ↦ by
    simp [add_add_add_comm]

/-- Scalar multiple `n • F` of a strong monoidal functor into `SingleObj (Multiplicative A)` is
strong monoidal when `[Subsingleton (Multiplicative A)ˣ]`. -/
@[instance_reducible]
def instMonoidalNSMulSingleObjMultiplicative
    (n : ℕ) (F : C ⥤ SingleObj (Multiplicative A)) [F.Monoidal] :
    (n • F).Monoidal :=
  monoidalOfValAddTensor (n • F) fun f g ↦ by
    simp [smul_add]

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.Functor.instMonoidalZeroSingleObjMultiplicative
  PaperLib.CategoryTheory.Functor.instMonoidalAddSingleObjMultiplicative
  PaperLib.CategoryTheory.Functor.instMonoidalNSMulSingleObjMultiplicative

/-- Strong monoidal structure on `locallyFiniteSum F hfin` when each `F i` is additive on tensor
products of morphisms and `[Subsingleton (Multiplicative A)ˣ]`. -/
@[instance_reducible]
noncomputable def monoidalLocallyFiniteSum {ι : Type*} (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite)
    (htensor : ∀ (i : ι) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      valAdd (F i) (f ⊗ₘ g) = valAdd (F i) f + valAdd (F i) g) :
    (locallyFiniteSum F hfin).Monoidal :=
  monoidalOfValAddTensor (locallyFiniteSum F hfin) fun f g ↦ by
    simp_rw [valAdd_locallyFiniteSum, htensor _ f g]
    exact finsum_add_distrib (hfin f) (hfin g)

/-- The lax unit morphism of `monoidalLocallyFiniteSum F hfin htensor` equals `1`. -/
theorem monoidalLocallyFiniteSum_ε {ι : Type*} (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite)
    (htensor : ∀ (i : ι) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      valAdd (F i) (f ⊗ₘ g) = valAdd (F i) f + valAdd (F i) g) :
    @LaxMonoidal.ε _ _ _ _ _ _ (locallyFiniteSum F hfin)
      (monoidalLocallyFiniteSum F hfin htensor).toLaxMonoidal = (1 : Multiplicative A) := by rfl

/-- Every lax tensorator component of `monoidalLocallyFiniteSum F hfin htensor` equals `1`. -/
theorem monoidalLocallyFiniteSum_μ {ι : Type*} (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite)
    (htensor : ∀ (i : ι) {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z),
      valAdd (F i) (f ⊗ₘ g) = valAdd (F i) f + valAdd (F i) g)
    (X Y : C) :
    @LaxMonoidal.μ _ _ _ _ _ _ (locallyFiniteSum F hfin)
      (monoidalLocallyFiniteSum F hfin htensor).toLaxMonoidal X Y = (1 : Multiplicative A) := by
  rfl

/-- Typeclass synthesis of `(locallyFiniteSum F hfin).Monoidal` from a family of strong monoidal
functors `F i` when `[Subsingleton (Multiplicative A)ˣ]`. -/
@[instance_reducible]
noncomputable def instMonoidalLocallyFiniteSum {ι : Type*}
    (F : ι → C ⥤ SingleObj (Multiplicative A))
    (hfin : ∀ {X Y : C} (f : X ⟶ Y), (Function.support fun i ↦ valAdd (F i) f).Finite)
    [∀ i, (F i).Monoidal] :
    (locallyFiniteSum F hfin).Monoidal :=
  monoidalLocallyFiniteSum F hfin fun i _ _ _ _ f g ↦ valAdd_tensor (F i) f g

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.Functor.instMonoidalLocallyFiniteSum

end ReducedMultiplicativeMonoidal

end Functor

/-! ### Section 4: Reducedness of `Multiplicative ℕ` and Sharpness on `Multiplicative (ZMod 2)` -/

/-- The multiplicative monoid `Multiplicative ℕ` is reduced: its group of units is a subsingleton,
because `0` is the only invertible element of `(ℕ, +)`. -/
theorem subsingleton_units_multiplicative_nat : Subsingleton (Multiplicative ℕ)ˣ where
  allEq u v := by
    have hunit (x : (Multiplicative ℕ)ˣ) : x = 1 := by
      ext
      apply Multiplicative.toAdd.injective
      have h0 : (x : Multiplicative ℕ).toAdd + (↑x⁻¹ : Multiplicative ℕ).toAdd = 0 := by
        rw [← toAdd_mul, Units.mul_inv, toAdd_one]
      exact Nat.eq_zero_of_add_eq_zero_right h0
    exact (hunit u).trans (hunit v).symm

/-- Scoped `Subsingleton` instance for `(Multiplicative ℕ)ˣ`. -/
theorem instSubsingletonUnitsMultiplicativeNat : Subsingleton (Multiplicative ℕ)ˣ :=
  subsingleton_units_multiplicative_nat

scoped[PaperLib.CategoryTheory.SingleObjMonoidal] attribute [instance]
  PaperLib.CategoryTheory.instSubsingletonUnitsMultiplicativeNat

/-- The group of units of `Multiplicative (ZMod 2)` is nontrivial (`ofAdd 0 ≠ ofAdd 1`). -/
theorem nontrivial_units_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2))ˣ := by
  refine ⟨toUnits (Multiplicative.ofAdd (0 : ZMod 2)),
    toUnits (Multiplicative.ofAdd (1 : ZMod 2)), ?_⟩
  intro h
  have hval : (0 : ZMod 2) = 1 :=
    Multiplicative.ofAdd.injective (congrArg Units.val h)
  exact (by decide : (0 : ZMod 2) ≠ 1) hval

section Sharpness

open scoped PaperLib.CategoryTheory.SingleObjMonoidal

/-- Sharpness of the reduced-monoid hypothesis `[Subsingleton Mˣ]`: when
`M = Multiplicative (ZMod 2)` (so `Nontrivial Mˣ`), any functor
`F : Discrete Unit ⥤ SingleObj (Multiplicative (ZMod 2))` admits at least two distinct
`Functor.Monoidal` structures, namely `ε = ofAdd 0, μ = ofAdd 0` and `ε = ofAdd 1, μ = ofAdd 1`. -/
theorem not_subsingleton_monoidal_singleObj_zmod_two
    (F : Discrete Unit ⥤ SingleObj (Multiplicative (ZMod 2))) :
    ¬ Subsingleton F.Monoidal := by
  have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    rw [← ofAdd_add]
    decide
  let mkMonoidal (c : Multiplicative (ZMod 2)) (hc : c * c = 1) : F.Monoidal :=
    CoreMonoidal.toMonoidal
      { εIso := ⟨c, c, hc, hc⟩
        μIso := fun _ _ ↦ ⟨c, c, hc, hc⟩
        μIso_hom_natural_left := fun {X Y} f ⟨⟨⟩⟩ ↦ by
          obtain ⟨⟨⟩⟩ := X; obtain ⟨⟨⟩⟩ := Y
          obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
          have hw : (𝟙 (Discrete.mk ()) ▷ Discrete.mk ()) = 𝟙 _ := Subsingleton.elim _ _
          rw [hw, F.map_id, SingleObj.id_as_one]
          change c * 1 = 1 * c
          rw [mul_one, one_mul]
        μIso_hom_natural_right := fun {X Y} ⟨⟨⟩⟩ f ↦ by
          obtain ⟨⟨⟩⟩ := X; obtain ⟨⟨⟩⟩ := Y
          obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
          have hw : (Discrete.mk () ◁ 𝟙 (Discrete.mk ())) = 𝟙 _ := Subsingleton.elim _ _
          rw [hw, F.map_id, SingleObj.id_as_one]
          change c * 1 = 1 * c
          rw [mul_one, one_mul]
        associativity := fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ ⟨⟨⟩⟩ ↦ by
          have ha : (α_ (Discrete.mk ()) (Discrete.mk ()) (Discrete.mk ())).hom = 𝟙 _ :=
            Subsingleton.elim _ _
          rw [ha, F.map_id, SingleObj.id_as_one, SingleObj.associator_hom]
          change (1 * c) * c = (c * c) * 1
          rw [one_mul, mul_one]
        left_unitality := fun ⟨⟨⟩⟩ ↦ by
          have hl : (λ_ (Discrete.mk ())).hom = 𝟙 _ := Subsingleton.elim _ _
          rw [hl, F.map_id, SingleObj.id_as_one, SingleObj.leftUnitor_hom]
          change (1 : Multiplicative (ZMod 2)) = (1 * c) * c
          rw [one_mul, hc]
        right_unitality := fun ⟨⟨⟩⟩ ↦ by
          have hr : (ρ_ (Discrete.mk ())).hom = 𝟙 _ := Subsingleton.elim _ _
          rw [hr, F.map_id, SingleObj.id_as_one, SingleObj.rightUnitor_hom]
          change (1 : Multiplicative (ZMod 2)) = (1 * c) * c
          rw [one_mul, hc] }
  let m₀ : F.Monoidal := mkMonoidal (Multiplicative.ofAdd 0) (mul_one _)
  let m₁ : F.Monoidal := mkMonoidal (Multiplicative.ofAdd 1) h11
  intro hsub
  have heq : m₀ = m₁ := @Subsingleton.elim _ hsub m₀ m₁
  have hε : @LaxMonoidal.ε _ _ _ _ _ _ F m₀.toLaxMonoidal =
      @LaxMonoidal.ε _ _ _ _ _ _ F m₁.toLaxMonoidal :=
    congrArg (fun m : F.Monoidal ↦ @LaxMonoidal.ε _ _ _ _ _ _ F m.toLaxMonoidal) heq
  have h01 : (0 : ZMod 2) = 1 := Multiplicative.ofAdd.injective hε
  exact (by decide : (0 : ZMod 2) ≠ 1) h01

end Sharpness

end PaperLib.CategoryTheory
