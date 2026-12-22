module

public import PaperLib.Algebra.Order.DimensionGroup
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.ULift
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Order.ULift

/-!
# Pointed and Unital Partially Ordered Abelian Groups and Internal Homs

This module develops the category-theoretic foundations of pointed partially ordered abelian
groups (`Order.PointedPOGroup`, `Order.POGPointedCat`), unital partially ordered abelian groups
(`Order.UnitalPOGroup`, `Order.POGUnitCat`), their adjunction via the maximal order-unit subgroup
(`Order.PointedPOGroup.boundedSubgroup`, `Order.POGUnitCat.inclusionAdjunction`), and internal hom
constructions (`Order.POGHom`, `Order.UnitalPOGHomInterval`), proved under standard Lean axioms.

## Main declarations

- `Order.PointedPOGroup`, `Order.UnitalPOGroup`, `Order.uliftIntUnitalPOGroup`,
  `Order.intUnitalPOGroup`, `Order.ratUnitalPOGroup`, `Order.intZeroPointedPOGroup`: pointed and
  unital partially ordered abelian groups, universe-polymorphic unit `(ULift.{u} ℤ, up 1)`,
  canonical instances `(ℤ, 1)` and `(ℚ, 1)`, and the separation witness `(ℤ, 0)`.
- `Order.PointedPOGroupHom`, `Order.UnitalPOGroupHom`, `Order.POGPointedCat`, `Order.POGUnitCat`,
  `Order.POGUnitCat.uliftIntInitial`, `Order.POGUnitCat.intInitial`,
  `Order.POGUnitCat.intIsoULiftInt`: morphisms, concrete categories, initiality of
  `Order.uliftIntUnitalPOGroup.{u}` in arbitrary universe `u` and `Order.intUnitalPOGroup` in
  universe `0`, and their canonical isomorphism.
- `Order.PointedPOGroup.boundedSubgroup`, `Order.PointedPOGroup.isGreatest_boundedSubgroup`,
  `Order.PointedPOGroup.maxUnitSubgroup`, `Order.POGUnitCat.inclusion`,
  `Order.POGUnitCat.maxUnitSubgroup`, `Order.POGUnitCat.inclusionAdjunction`: maximal subgroup in
  which the distinguished point is an order unit, its greatest-subgroup characterization, and the
  adjunction between inclusion and the maximal order-unit subgroup functor.
- `Order.POGHom`, `Order.UnitalPOGroupHom.toPOGHom`, `Order.UnitalPOGHomInterval`,
  `Order.UnitalPOGHomInterval.isGreatest_boundedSubgroup`: the ordered group `[A, B]` of additive
  homomorphisms and the unital interval group `[A, B]_h` relative to `h : A → B`.

## References

* Dominik Lachman, *Tensor Product in the Category of Effect Algebras*, arXiv:2503.01365 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Order

open CategoryTheory

universe u v

/-! ### Pointed and unital partially ordered abelian groups -/

section Objects

/-- `ULift.{u} ℤ` forms an ordered additive commutative monoid under its lifted group and order
structures. -/
theorem isOrderedAddMonoid_ulift_int : IsOrderedAddMonoid (ULift.{u} ℤ) where
  add_le_add_left _ _ hab c := ULift.down_le.mp (add_le_add_left (ULift.down_le.mpr hab) c.down)
  add_le_add_right _ _ hab c := ULift.down_le.mp (add_le_add_right (ULift.down_le.mpr hab) c.down)

/-- `ULift.up (1 : ℤ)` is an order unit in `ULift.{u} ℤ`. -/
theorem isOrderUnit_ulift_int_one : Order.IsOrderUnit (ULift.up (1 : ℤ) : ULift.{u} ℤ) := by
  refine ⟨ULift.up_le.mpr zero_le_one, fun k ↦ ⟨k.down.natAbs, ?_, ?_⟩⟩
  · rw [← ULift.down_le, ULift.neg_down, ULift.smul_down, nsmul_one]
    omega
  · rw [← ULift.down_le, ULift.smul_down, nsmul_one]
    omega

/-- A *pointed partially ordered abelian group* `(A, x)` consists of an additive commutative
group equipped with a translation-invariant partial order and a distinguished nonnegative element
`point : A` (`0 ≤ point`). -/
structure PointedPOGroup : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [partialOrder : PartialOrder carrier]
  [isOrderedAddMonoid : IsOrderedAddMonoid carrier]
  /-- The distinguished nonnegative element of `carrier`. -/
  point : carrier
  /-- Nonnegativity `0 ≤ point` of the distinguished element. -/
  point_nonneg : 0 ≤ point

attribute [instance] PointedPOGroup.addCommGroup PointedPOGroup.partialOrder
  PointedPOGroup.isOrderedAddMonoid

namespace PointedPOGroup

/-- Coercion of a `PointedPOGroup` to its underlying carrier type. -/
instance instCoeSort : CoeSort PointedPOGroup.{u} (Type u) := ⟨PointedPOGroup.carrier⟩

attribute [coe] PointedPOGroup.carrier

/-- Bundle a type equipped with `[AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]` and
a nonnegative element `x : A` as a `PointedPOGroup`. -/
abbrev of (A : Type u) [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    (x : A) (hx : 0 ≤ x) : PointedPOGroup.{u} := ⟨A, x, hx⟩

/-- Underlying carrier of `PointedPOGroup.of`. -/
theorem of_def (A : Type u) [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    (x : A) (hx : 0 ≤ x) : (of A x hx : Type u) = A := rfl

/-- Inhabitation of `PointedPOGroup.{u}` witnessed by `(ULift.{u} ℤ, up 0)`. -/
instance instInhabited : Inhabited PointedPOGroup.{u} :=
  ⟨@PointedPOGroup.mk (ULift.{u} ℤ) inferInstance inferInstance
    isOrderedAddMonoid_ulift_int (ULift.up 0) le_rfl⟩

end PointedPOGroup

/-- A *unital partially ordered abelian group* `(A, u)` consists of an additive commutative
group equipped with a translation-invariant partial order and a distinguished order unit
`unit : A` (`Order.IsOrderUnit unit`). -/
structure UnitalPOGroup : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [partialOrder : PartialOrder carrier]
  [isOrderedAddMonoid : IsOrderedAddMonoid carrier]
  /-- The distinguished order unit of `carrier`. -/
  unit : carrier
  /-- Proof that `unit` is an order unit in `carrier`. -/
  isOrderUnit_unit : Order.IsOrderUnit unit

attribute [instance] UnitalPOGroup.addCommGroup UnitalPOGroup.partialOrder
  UnitalPOGroup.isOrderedAddMonoid

namespace UnitalPOGroup

/-- Coercion of a `UnitalPOGroup` to its underlying carrier type. -/
instance instCoeSort : CoeSort UnitalPOGroup.{u} (Type u) := ⟨UnitalPOGroup.carrier⟩

attribute [coe] UnitalPOGroup.carrier

/-- Bundle a type equipped with `[AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]` and
an order unit `u : A` as a `UnitalPOGroup`. -/
abbrev of (A : Type u) [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    (u : A) (hu : Order.IsOrderUnit u) : UnitalPOGroup.{u} := ⟨A, u, hu⟩

/-- Underlying carrier of `UnitalPOGroup.of`. -/
theorem of_def (A : Type u) [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    (u : A) (hu : Order.IsOrderUnit u) : (of A u hu : Type u) = A := rfl

/-- Forget the order-unit property of `(A, u)` to obtain a `PointedPOGroup` with point `u`. -/
abbrev toPointedPOGroup (A : UnitalPOGroup.{u}) : PointedPOGroup.{u} :=
  ⟨A.carrier, A.unit, A.isOrderUnit_unit.nonneg⟩

theorem coe_toPointedPOGroup (A : UnitalPOGroup.{u}) :
    (A.toPointedPOGroup : Type u) = A := rfl

theorem point_toPointedPOGroup (A : UnitalPOGroup.{u}) :
    A.toPointedPOGroup.point = A.unit := rfl

/-- Every unital partially ordered abelian group is directed. -/
theorem isDirectedOrder (A : UnitalPOGroup.{u}) : IsDirectedOrder A :=
  A.isOrderUnit_unit.isDirectedOrder

/-- Inhabitation of `UnitalPOGroup.{u}` witnessed by `(ULift.{u} ℤ, up 1)`. -/
instance instInhabited : Inhabited UnitalPOGroup.{u} :=
  ⟨@UnitalPOGroup.mk (ULift.{u} ℤ) inferInstance inferInstance
    isOrderedAddMonoid_ulift_int (ULift.up 1) isOrderUnit_ulift_int_one⟩

end UnitalPOGroup

/-- The universe-lifted canonical unital partially ordered abelian group `(ULift.{u} ℤ, up 1)`
in arbitrary universe `u`. -/
@[expose] def uliftIntUnitalPOGroup : UnitalPOGroup.{u} :=
  @UnitalPOGroup.mk (ULift.{u} ℤ) inferInstance inferInstance
    isOrderedAddMonoid_ulift_int (ULift.up 1) isOrderUnit_ulift_int_one

/-- Underlying carrier of `Order.uliftIntUnitalPOGroup`. -/
theorem uliftIntUnitalPOGroup_carrier_def :
    (uliftIntUnitalPOGroup.{u} : Type u) = ULift.{u} ℤ := rfl

@[simp, grind =] theorem uliftIntUnitalPOGroup_unit :
    uliftIntUnitalPOGroup.{u}.unit = ULift.up 1 := (rfl)

@[grind =] theorem uliftIntUnitalPOGroup_unit_down :
    ULift.down uliftIntUnitalPOGroup.{u}.unit = 1 := (rfl)

/-- The canonical unital partially ordered abelian group `(ℤ, 1)` in universe `0`. -/
@[expose] def intUnitalPOGroup : UnitalPOGroup.{0} :=
  ⟨ℤ, 1, Order.isArchimedeanOrderUnit_int_one.isOrderUnit⟩

/-- Underlying carrier of `Order.intUnitalPOGroup`. -/
theorem intUnitalPOGroup_carrier_def : (intUnitalPOGroup : Type 0) = ℤ := rfl

@[simp, grind =] theorem intUnitalPOGroup_unit : intUnitalPOGroup.unit = (1 : ℤ) := (rfl)

/-- Proof that `(1 : ℚ)` is an order unit in `ℚ`. -/
theorem isOrderUnit_rat_one : Order.IsOrderUnit (1 : ℚ) := by
  refine Order.IsOrderUnit.of_forall_exists_le_nsmul zero_le_one fun q ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge q
  exact ⟨n, by simpa using hn⟩

/-- The canonical unital partially ordered abelian group `(ℚ, 1)` in universe `0`. -/
@[expose] def ratUnitalPOGroup : UnitalPOGroup.{0} := ⟨ℚ, 1, isOrderUnit_rat_one⟩

/-- Underlying carrier of `Order.ratUnitalPOGroup`. -/
theorem ratUnitalPOGroup_carrier_def : (ratUnitalPOGroup : Type 0) = ℚ := rfl

@[simp, grind =] theorem ratUnitalPOGroup_unit : ratUnitalPOGroup.unit = (1 : ℚ) := (rfl)

/-- `(ℤ, 0)` is a pointed partially ordered abelian group whose distinguished point `0` is not
an order unit, separating `PointedPOGroup` from `UnitalPOGroup`. -/
@[expose] def intZeroPointedPOGroup : PointedPOGroup.{0} := PointedPOGroup.of ℤ 0 le_rfl

/-- `(0 : ℤ)` is not an order unit in `ℤ`. -/
theorem not_isOrderUnit_zero_int : ¬ Order.IsOrderUnit (0 : ℤ) :=
  Order.not_isOrderUnit_int_zero

end Objects

/-! ### Morphisms, categories `POGPointedCat` and `POGUnitCat`, initiality, and adjunction -/

section MorphismsAndCategories

/-- A morphism of pointed partially ordered abelian groups `(A, x) → (B, y)` is a monotone
additive group homomorphism `f : A →+o B` satisfying `f x = y`. -/
structure PointedPOGroupHom (A B : PointedPOGroup.{u}) : Type u where
  /-- The underlying monotone additive group homomorphism. -/
  toOrderAddMonoidHom : A →+o B
  /-- Preservation of the distinguished nonnegative point. -/
  map_point' : toOrderAddMonoidHom A.point = B.point

namespace PointedPOGroupHom

/-- Coercion of `PointedPOGroupHom A B` to functions `A → B`. -/
instance instFunLike {A B : PointedPOGroup.{u}} :
    FunLike (PointedPOGroupHom A B) A B where
  coe f := f.toOrderAddMonoidHom
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- Additive monoid homomorphism class instance on `PointedPOGroupHom A B`. -/
instance instAddMonoidHomClass {A B : PointedPOGroup.{u}} :
    AddMonoidHomClass (PointedPOGroupHom A B) A B where
  map_add f := map_add f.toOrderAddMonoidHom
  map_zero f := map_zero f.toOrderAddMonoidHom

/-- Order-preserving homomorphism class instance on `PointedPOGroupHom A B`. -/
instance instOrderHomClass {A B : PointedPOGroup.{u}} :
    OrderHomClass (PointedPOGroupHom A B) A B where
  map_rel f _ _ h := f.toOrderAddMonoidHom.monotone' h

@[ext] theorem ext {A B : PointedPOGroup.{u}} {f g : PointedPOGroupHom A B}
    (h : ∀ a : A, f a = g a) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem mk_apply {A B : PointedPOGroup.{u}} (f : A →+o B)
    (hf : f A.point = B.point) (a : A) : (PointedPOGroupHom.mk f hf) a = f a := (rfl)

@[simp, grind =] theorem toOrderAddMonoidHom_apply {A B : PointedPOGroup.{u}}
    (f : PointedPOGroupHom A B) (a : A) : f.toOrderAddMonoidHom a = f a := (rfl)

@[simp, grind =] theorem map_point {A B : PointedPOGroup.{u}} (f : PointedPOGroupHom A B) :
    f A.point = B.point := f.map_point'

/-- The identity morphism on a `PointedPOGroup`. -/
@[expose] def id (A : PointedPOGroup.{u}) : PointedPOGroupHom A A := ⟨OrderAddMonoidHom.id A, rfl⟩

@[simp, grind =] theorem id_apply (A : PointedPOGroup.{u}) (a : A) :
    PointedPOGroupHom.id A a = a := (rfl)

/-- Composition of morphisms `g ∘ f` of pointed partially ordered abelian groups. -/
@[expose] def comp {A B C : PointedPOGroup.{u}} (g : PointedPOGroupHom B C)
    (f : PointedPOGroupHom A B) : PointedPOGroupHom A C :=
  ⟨g.toOrderAddMonoidHom.comp f.toOrderAddMonoidHom, by simp⟩

@[simp, grind =] theorem comp_apply {A B C : PointedPOGroup.{u}} (g : PointedPOGroupHom B C)
    (f : PointedPOGroupHom A B) (a : A) : g.comp f a = g (f a) := (rfl)

@[simp] theorem comp_id {A B : PointedPOGroup.{u}} (f : PointedPOGroupHom A B) :
    f.comp (PointedPOGroupHom.id A) = f := by ext; rfl

@[simp] theorem id_comp {A B : PointedPOGroup.{u}} (f : PointedPOGroupHom A B) :
    (PointedPOGroupHom.id B).comp f = f := by ext; rfl

@[simp] theorem comp_assoc {A B C D : PointedPOGroup.{u}} (h : PointedPOGroupHom C D)
    (g : PointedPOGroupHom B C) (f : PointedPOGroupHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

end PointedPOGroupHom

/-- A morphism of unital partially ordered abelian groups `(A, u) → (B, v)` is a monotone
additive group homomorphism `f : A →+o B` satisfying `f u = v`. -/
structure UnitalPOGroupHom (A B : UnitalPOGroup.{u}) : Type u where
  /-- The underlying monotone additive group homomorphism. -/
  toOrderAddMonoidHom : A →+o B
  /-- Preservation of the distinguished order unit. -/
  map_unit' : toOrderAddMonoidHom A.unit = B.unit

namespace UnitalPOGroupHom

/-- Coercion of `UnitalPOGroupHom A B` to functions `A → B`. -/
instance instFunLike {A B : UnitalPOGroup.{u}} :
    FunLike (UnitalPOGroupHom A B) A B where
  coe f := f.toOrderAddMonoidHom
  coe_injective f g h := by cases f; cases g; congr 1; exact DFunLike.coe_injective h

/-- Additive monoid homomorphism class instance on `UnitalPOGroupHom A B`. -/
instance instAddMonoidHomClass {A B : UnitalPOGroup.{u}} :
    AddMonoidHomClass (UnitalPOGroupHom A B) A B where
  map_add f := map_add f.toOrderAddMonoidHom
  map_zero f := map_zero f.toOrderAddMonoidHom

/-- Order-preserving homomorphism class instance on `UnitalPOGroupHom A B`. -/
instance instOrderHomClass {A B : UnitalPOGroup.{u}} :
    OrderHomClass (UnitalPOGroupHom A B) A B where
  map_rel f _ _ h := f.toOrderAddMonoidHom.monotone' h

@[ext] theorem ext {A B : UnitalPOGroup.{u}} {f g : UnitalPOGroupHom A B}
    (h : ∀ a : A, f a = g a) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem mk_apply {A B : UnitalPOGroup.{u}} (f : A →+o B)
    (hf : f A.unit = B.unit) (a : A) : (UnitalPOGroupHom.mk f hf) a = f a := (rfl)

@[simp, grind =] theorem toOrderAddMonoidHom_apply {A B : UnitalPOGroup.{u}}
    (f : UnitalPOGroupHom A B) (a : A) : f.toOrderAddMonoidHom a = f a := (rfl)

@[simp, grind =] theorem map_unit {A B : UnitalPOGroup.{u}} (f : UnitalPOGroupHom A B) :
    f A.unit = B.unit := f.map_unit'

/-- View a morphism of unital partially ordered abelian groups as a morphism of pointed partially
ordered abelian groups. -/
@[expose] def toPointedPOGroupHom {A B : UnitalPOGroup.{u}} (f : UnitalPOGroupHom A B) :
    PointedPOGroupHom A.toPointedPOGroup B.toPointedPOGroup :=
  ⟨f.toOrderAddMonoidHom, f.map_unit'⟩

@[simp, grind =] theorem toPointedPOGroupHom_apply {A B : UnitalPOGroup.{u}}
    (f : UnitalPOGroupHom A B) (a : A) : f.toPointedPOGroupHom a = f a := (rfl)

/-- The identity morphism on a `UnitalPOGroup`. -/
@[expose] def id (A : UnitalPOGroup.{u}) : UnitalPOGroupHom A A := ⟨OrderAddMonoidHom.id A, rfl⟩

@[simp, grind =] theorem id_apply (A : UnitalPOGroup.{u}) (a : A) :
    UnitalPOGroupHom.id A a = a := (rfl)

/-- Composition of morphisms `g ∘ f` of unital partially ordered abelian groups. -/
@[expose] def comp {A B C : UnitalPOGroup.{u}} (g : UnitalPOGroupHom B C)
    (f : UnitalPOGroupHom A B) : UnitalPOGroupHom A C :=
  ⟨g.toOrderAddMonoidHom.comp f.toOrderAddMonoidHom, by simp⟩

@[simp, grind =] theorem comp_apply {A B C : UnitalPOGroup.{u}} (g : UnitalPOGroupHom B C)
    (f : UnitalPOGroupHom A B) (a : A) : g.comp f a = g (f a) := (rfl)

@[simp] theorem comp_id {A B : UnitalPOGroup.{u}} (f : UnitalPOGroupHom A B) :
    f.comp (UnitalPOGroupHom.id A) = f := by ext; rfl

@[simp] theorem id_comp {A B : UnitalPOGroup.{u}} (f : UnitalPOGroupHom A B) :
    (UnitalPOGroupHom.id B).comp f = f := by ext; rfl

@[simp] theorem comp_assoc {A B C D : UnitalPOGroup.{u}} (h : UnitalPOGroupHom C D)
    (g : UnitalPOGroupHom B C) (f : UnitalPOGroupHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

private lemma zsmul_mono_unit {A : UnitalPOGroup.{u}} {m n : ℤ} (hmn : m ≤ n) :
    m • A.unit ≤ n • A.unit := by
  have heq : n = m + ((n - m).toNat : ℤ) := by omega
  rw [heq, add_zsmul, natCast_zsmul]
  exact le_add_of_nonneg_right (nsmul_nonneg A.isOrderUnit_unit.nonneg _)

/-- The unique unital homomorphism `(ULift.{u} ℤ, up 1) → (A, u)` in arbitrary universe `u`
sending `k ↦ k.down • u`. -/
def uliftIntHom (A : UnitalPOGroup.{u}) : UnitalPOGroupHom uliftIntUnitalPOGroup.{u} A where
  toOrderAddMonoidHom :=
    { toFun := fun (k : ULift.{u} ℤ) ↦ k.down • A.unit
      map_zero' := zero_zsmul A.unit
      map_add' := fun (k₁ k₂ : ULift.{u} ℤ) ↦ add_zsmul A.unit k₁.down k₂.down
      monotone' := fun (_ _ : ULift.{u} ℤ) hk ↦ zsmul_mono_unit (ULift.down_le.mpr hk) }
  map_unit' := one_zsmul A.unit

@[simp, grind =] theorem uliftIntHom_apply (A : UnitalPOGroup.{u}) (k : ULift.{u} ℤ) :
    uliftIntHom A k = k.down • A.unit := (rfl)

/-- Uniqueness of morphisms `(ULift.{u} ℤ, up 1) → (A, u)` in `UnitalPOGroupHom`. -/
theorem uliftIntHom_unique (A : UnitalPOGroup.{u})
    (f : UnitalPOGroupHom uliftIntUnitalPOGroup.{u} A) : f = uliftIntHom A := by
  ext (k : ULift.{u} ℤ)
  have hk : (k : uliftIntUnitalPOGroup.{u}) = k.down • uliftIntUnitalPOGroup.{u}.unit := by
    apply ULift.ext
    change k.down = k.down • (1 : ℤ)
    simp
  calc f k = f (k.down • uliftIntUnitalPOGroup.{u}.unit) := congrArg f hk
    _ = k.down • f uliftIntUnitalPOGroup.{u}.unit :=
        map_zsmul f k.down uliftIntUnitalPOGroup.{u}.unit
    _ = k.down • A.unit := by rw [f.map_unit]

/-- The unique unital homomorphism `(ℤ, 1) → (A, u)` in universe `0` sending `k ↦ k • u`. -/
def intHom (A : UnitalPOGroup.{0}) : UnitalPOGroupHom intUnitalPOGroup A where
  toOrderAddMonoidHom :=
    { toFun := fun (k : ℤ) ↦ k • A.unit
      map_zero' := zero_zsmul A.unit
      map_add' := fun (k₁ k₂ : ℤ) ↦ add_zsmul A.unit k₁ k₂
      monotone' := fun (_ _ : ℤ) hk ↦ zsmul_mono_unit hk }
  map_unit' := one_zsmul A.unit

@[simp, grind =] theorem intHom_apply (A : UnitalPOGroup.{0}) (k : ℤ) :
    intHom A k = k • A.unit := (rfl)

/-- Uniqueness of morphisms `(ℤ, 1) → (A, u)` in `UnitalPOGroupHom`. -/
theorem intHom_unique (A : UnitalPOGroup.{0}) (f : UnitalPOGroupHom intUnitalPOGroup A) :
    f = intHom A := by
  ext (k : ℤ)
  have hk : (k : intUnitalPOGroup) = k • intUnitalPOGroup.unit := by
    change k = k • (1 : ℤ)
    simp
  calc f k = f (k • intUnitalPOGroup.unit) := congrArg f hk
    _ = k • f intUnitalPOGroup.unit := map_zsmul f k intUnitalPOGroup.unit
    _ = k • A.unit := by rw [f.map_unit]

end UnitalPOGroupHom

/-- The concrete category of pointed partially ordered abelian groups and point-preserving
monotone additive homomorphisms. -/
abbrev POGPointedCat : Type (u + 1) := PointedPOGroup.{u}

namespace POGPointedCat

/-- Bundled morphisms in `POGPointedCat`. -/
@[ext] structure Hom (A B : POGPointedCat.{u}) : Type u where
  /-- Internal constructor wrapping a `PointedPOGroupHom`. -/
  _mkInternal ::
  /-- The underlying `PointedPOGroupHom`. -/
  hom' : PointedPOGroupHom A B

/-- Category structure on `POGPointedCat.{u}`. -/
instance instCategory : Category POGPointedCat.{u} where
  Hom A B := Hom A B
  id A := ⟨PointedPOGroupHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp f := Hom.ext (PointedPOGroupHom.comp_id f.hom')
  comp_id f := Hom.ext (PointedPOGroupHom.id_comp f.hom')
  assoc f g h := Hom.ext (PointedPOGroupHom.comp_assoc h.hom' g.hom' f.hom').symm

/-- Concrete category structure on `POGPointedCat.{u}`. -/
instance instConcreteCategory : ConcreteCategory POGPointedCat.{u} PointedPOGroupHom where
  hom := Hom.hom'
  ofHom := Hom._mkInternal
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Extract the underlying `PointedPOGroupHom` from a categorical morphism in `POGPointedCat`. -/
abbrev Hom.hom {A B : POGPointedCat.{u}} (f : Hom A B) : PointedPOGroupHom A B :=
  ConcreteCategory.hom (C := POGPointedCat) f

/-- Turn a `PointedPOGroupHom` into a categorical morphism in `POGPointedCat`. -/
abbrev ofHom {A B : PointedPOGroup.{u}} (f : PointedPOGroupHom A B) :
    (A : POGPointedCat.{u}) ⟶ B := ConcreteCategory.ofHom (C := POGPointedCat) f

@[ext] theorem ext {A B : POGPointedCat.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ h

@[simp, grind =] theorem hom_id (A : POGPointedCat.{u}) :
    (𝟙 A : A ⟶ A).hom = PointedPOGroupHom.id A := (rfl)

@[simp, grind =] theorem hom_comp {A B C : POGPointedCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := (rfl)

@[grind =] theorem id_apply (A : POGPointedCat.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := (rfl)

@[grind =] theorem comp_apply {A B C : POGPointedCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := (rfl)

end POGPointedCat

/-- The concrete category of unital partially ordered abelian groups and unit-preserving
monotone additive homomorphisms. -/
abbrev POGUnitCat : Type (u + 1) := UnitalPOGroup.{u}

namespace POGUnitCat

/-- Bundled morphisms in `POGUnitCat`. -/
@[ext] structure Hom (A B : POGUnitCat.{u}) : Type u where
  /-- Internal constructor wrapping a `UnitalPOGroupHom`. -/
  _mkInternal ::
  /-- The underlying `UnitalPOGroupHom`. -/
  hom' : UnitalPOGroupHom A B

/-- Category structure on `POGUnitCat.{u}`. -/
instance instCategory : Category POGUnitCat.{u} where
  Hom A B := Hom A B
  id A := ⟨UnitalPOGroupHom.id A⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp f := Hom.ext (UnitalPOGroupHom.comp_id f.hom')
  comp_id f := Hom.ext (UnitalPOGroupHom.id_comp f.hom')
  assoc f g h := Hom.ext (UnitalPOGroupHom.comp_assoc h.hom' g.hom' f.hom').symm

/-- Concrete category structure on `POGUnitCat.{u}`. -/
instance instConcreteCategory : ConcreteCategory POGUnitCat.{u} UnitalPOGroupHom where
  hom := Hom.hom'
  ofHom := Hom._mkInternal
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- Extract the underlying `UnitalPOGroupHom` from a categorical morphism in `POGUnitCat`. -/
abbrev Hom.hom {A B : POGUnitCat.{u}} (f : Hom A B) : UnitalPOGroupHom A B :=
  ConcreteCategory.hom (C := POGUnitCat) f

/-- Turn a `UnitalPOGroupHom` into a categorical morphism in `POGUnitCat`. -/
abbrev ofHom {A B : UnitalPOGroup.{u}} (f : UnitalPOGroupHom A B) :
    (A : POGUnitCat.{u}) ⟶ B := ConcreteCategory.ofHom (C := POGUnitCat) f

@[ext] theorem ext {A B : POGUnitCat.{u}} {f g : A ⟶ B} (h : ∀ a : A, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ h

@[simp, grind =] theorem hom_id (A : POGUnitCat.{u}) :
    (𝟙 A : A ⟶ A).hom = UnitalPOGroupHom.id A := (rfl)

@[simp, grind =] theorem hom_comp {A B C : POGUnitCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := (rfl)

@[grind =] theorem id_apply (A : POGUnitCat.{u}) (a : A) : (𝟙 A : A ⟶ A) a = a := (rfl)

@[grind =] theorem comp_apply {A B C : POGUnitCat.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := (rfl)

/-- `(ULift.{u} ℤ, up 1)` (`uliftIntUnitalPOGroup`) is an initial object in `POGUnitCat.{u}`
for every universe `u`. -/
def uliftIntInitial : Limits.IsInitial (uliftIntUnitalPOGroup.{u} : POGUnitCat.{u}) :=
  Limits.IsInitial.ofUniqueHom (fun A ↦ ofHom (UnitalPOGroupHom.uliftIntHom A)) fun A f ↦ by
    ext k
    exact DFunLike.congr_fun (UnitalPOGroupHom.uliftIntHom_unique A f.hom) k

/-- `(ℤ, 1)` (`intUnitalPOGroup`) is an initial object in `POGUnitCat.{0}`. -/
def intInitial : Limits.IsInitial (intUnitalPOGroup : POGUnitCat.{0}) :=
  Limits.IsInitial.ofUniqueHom (fun A ↦ ofHom (UnitalPOGroupHom.intHom A)) fun A f ↦ by
    ext k
    exact DFunLike.congr_fun (UnitalPOGroupHom.intHom_unique A f.hom) k

/-- Canonical isomorphism between `intUnitalPOGroup` and `uliftIntUnitalPOGroup.{0}` in
`POGUnitCat.{0}`. -/
def intIsoULiftInt : (intUnitalPOGroup : POGUnitCat.{0}) ≅ uliftIntUnitalPOGroup.{0} where
  hom := ofHom (UnitalPOGroupHom.intHom uliftIntUnitalPOGroup.{0})
  inv := ofHom (UnitalPOGroupHom.uliftIntHom intUnitalPOGroup)
  hom_inv_id := by
    ext (k : ℤ)
    change (k • (1 : ℤ)) • (1 : ℤ) = k
    simp
  inv_hom_id := by
    ext (k : ULift.{0} ℤ)
    apply ULift.ext
    change (k.down • (1 : ℤ)) • (1 : ℤ) = k.down
    simp

@[simp, grind =] theorem intIsoULiftInt_hom_apply (k : ℤ) :
    intIsoULiftInt.hom k = ULift.up k := by
  apply ULift.ext
  change k • (1 : ℤ) = k
  simp

@[simp, grind =] theorem intIsoULiftInt_inv_apply (k : ULift.{0} ℤ) :
    intIsoULiftInt.inv k = k.down := by
  change k.down • (1 : ℤ) = k.down
  simp

end POGUnitCat

namespace PointedPOGroup

/-- The maximal subgroup `{ a : A | ∃ n : ℕ, -(n • x) ≤ a ∧ a ≤ n • x }` of a pointed partially
ordered abelian group `(A, x)` in which `x` is an order unit. -/
def boundedSubgroup (P : PointedPOGroup.{u}) : AddSubgroup P where
  carrier := { a : P | ∃ n : ℕ, -(n • P.point) ≤ a ∧ a ≤ n • P.point }
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨n₁, hlo₁, hhi₁⟩ ⟨n₂, hlo₂, hhi₂⟩
    exact ⟨n₁ + n₂, by rw [add_nsmul, neg_add]; exact add_le_add hlo₁ hlo₂,
      by rw [add_nsmul]; exact add_le_add hhi₁ hhi₂⟩
  neg_mem' := by
    rintro a ⟨n, hlo, hhi⟩
    exact ⟨n, neg_le_neg hhi, neg_le.mp (by simpa using hlo)⟩

@[simp, grind =] theorem mem_boundedSubgroup_iff (P : PointedPOGroup.{u}) {a : P} :
    a ∈ P.boundedSubgroup ↔ ∃ n : ℕ, -(n • P.point) ≤ a ∧ a ≤ n • P.point := Iff.rfl

/-- The distinguished element `P.point` viewed inside `P.boundedSubgroup`. -/
def boundedUnit (P : PointedPOGroup.{u}) : P.boundedSubgroup :=
  ⟨P.point, 1, by simpa using neg_le_self P.point_nonneg, by simp⟩

@[simp, grind =] theorem coe_boundedUnit (P : PointedPOGroup.{u}) :
    (P.boundedUnit : P) = P.point := (rfl)

/-- `P.boundedUnit` is an order unit in `P.boundedSubgroup`. -/
theorem isOrderUnit_boundedUnit (P : PointedPOGroup.{u}) : Order.IsOrderUnit P.boundedUnit :=
  ⟨P.point_nonneg, fun ⟨_, n, hlo, hhi⟩ ↦ ⟨n, hlo, hhi⟩⟩

/-- `P.boundedSubgroup` is the greatest additive subgroup of `P` containing `P.point` as an
order unit. -/
theorem isGreatest_boundedSubgroup (P : PointedPOGroup.{u}) :
    IsGreatest { H : AddSubgroup P | ∃ hP : P.point ∈ H, Order.IsOrderUnit (⟨P.point, hP⟩ : H) }
      P.boundedSubgroup := by
  refine ⟨⟨P.boundedUnit.property, P.isOrderUnit_boundedUnit⟩, ?_⟩
  rintro H ⟨hP, hUnit⟩ a ha
  obtain ⟨n, hlo, hhi⟩ := hUnit.2 ⟨a, ha⟩
  exact ⟨n, hlo, hhi⟩

/-- The maximal unital subgroup `(A_x, x)` associated to a pointed partially ordered abelian
group `(A, x)`. -/
abbrev maxUnitSubgroup (P : PointedPOGroup.{u}) : UnitalPOGroup.{u} :=
  ⟨P.boundedSubgroup, P.boundedUnit, P.isOrderUnit_boundedUnit⟩

theorem coe_maxUnitSubgroup_unit (P : PointedPOGroup.{u}) :
    (P.maxUnitSubgroup.unit.val : P) = P.point := (rfl)

end PointedPOGroup

/-- Restriction of a morphism `f : PointedPOGroupHom P Q` to the maximal unital subgroups
`P.maxUnitSubgroup → Q.maxUnitSubgroup`. -/
def PointedPOGroupHom.maxUnitSubgroupMap {P Q : PointedPOGroup.{u}} (f : PointedPOGroupHom P Q) :
    UnitalPOGroupHom P.maxUnitSubgroup Q.maxUnitSubgroup where
  toOrderAddMonoidHom :=
    { toFun := fun a ↦ ⟨f a.val, by
        obtain ⟨n, hlo, hhi⟩ := a.property
        exact ⟨n,
          (by calc -(n • Q.point) = f (-(n • P.point)) := by simp [map_neg, map_nsmul]
              _ ≤ f a.val := OrderHomClass.mono f hlo),
          (by calc f a.val ≤ f (n • P.point) := OrderHomClass.mono f hhi
              _ = n • Q.point := by simp [map_nsmul])⟩⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b ↦ Subtype.ext (map_add f a.val b.val)
      monotone' := fun _ _ hab ↦ OrderHomClass.mono f hab }
  map_unit' := Subtype.ext f.map_point

@[simp, grind =] theorem PointedPOGroupHom.coe_maxUnitSubgroupMap_apply
    {P Q : PointedPOGroup.{u}} (f : PointedPOGroupHom P Q) (a : P.maxUnitSubgroup) :
    ((f.maxUnitSubgroupMap a).val : Q) = f a.val := (rfl)

@[simp] theorem PointedPOGroupHom.maxUnitSubgroupMap_id (P : PointedPOGroup.{u}) :
    (PointedPOGroupHom.id P).maxUnitSubgroupMap = UnitalPOGroupHom.id P.maxUnitSubgroup := by
  ext a
  rfl

@[simp] theorem PointedPOGroupHom.maxUnitSubgroupMap_comp {P Q R : PointedPOGroup.{u}}
    (g : PointedPOGroupHom Q R) (f : PointedPOGroupHom P Q) :
    (g.comp f).maxUnitSubgroupMap = g.maxUnitSubgroupMap.comp f.maxUnitSubgroupMap := by
  ext a
  rfl

namespace POGUnitCat

/-- The canonical inclusion functor `POGUnitCat ⥤ POGPointedCat` forgetting that the distinguished
element is an order unit. -/
@[expose] def inclusion : POGUnitCat.{u} ⥤ POGPointedCat.{u} where
  obj A := A.toPointedPOGroup
  map f := POGPointedCat.ofHom f.hom.toPointedPOGroupHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp] theorem inclusion_obj (A : POGUnitCat.{u}) : inclusion.obj A = A.toPointedPOGroup := (rfl)

@[simp] theorem inclusion_map {A B : POGUnitCat.{u}} (f : A ⟶ B) :
    inclusion.map f = POGPointedCat.ofHom f.hom.toPointedPOGroupHom := (rfl)

/-- The right adjoint functor `POGPointedCat ⥤ POGUnitCat` sending `(A, x)` to the maximal
subgroup `{ a : A | ∃ n : ℕ, -(n • x) ≤ a ∧ a ≤ n • x }` with order unit `x`. -/
@[expose] def maxUnitSubgroup : POGPointedCat.{u} ⥤ POGUnitCat.{u} where
  obj P := P.maxUnitSubgroup
  map f := ofHom f.hom.maxUnitSubgroupMap
  map_id _ := by ext a; simp
  map_comp _ _ := by ext a; simp

@[simp] theorem maxUnitSubgroup_obj (P : POGPointedCat.{u}) :
    maxUnitSubgroup.obj P = P.maxUnitSubgroup := (rfl)

@[simp, grind =] theorem maxUnitSubgroup_map_apply {P Q : POGPointedCat.{u}} (f : P ⟶ Q)
    (a : P.maxUnitSubgroup) :
    ((maxUnitSubgroup.map f : P.maxUnitSubgroup ⟶ Q.maxUnitSubgroup) a).val = f a.val := (rfl)

private def inclusionHomEquiv (U : POGUnitCat.{u}) (P : POGPointedCat.{u}) :
    (inclusion.obj U ⟶ P) ≃ (U ⟶ maxUnitSubgroup.obj P) where
  toFun (f : U.toPointedPOGroup ⟶ P) := (ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun a ↦ ⟨f a, by
            obtain ⟨n, hlo, hhi⟩ := U.isOrderUnit_unit.2 a
            have hpt : f U.unit = P.point := f.hom.map_point
            exact ⟨n,
              (by calc -(n • P.point)
                    = f (-(n • U.unit)) := by simp [map_neg, map_nsmul, hpt]
                  _ ≤ f a := OrderHomClass.mono f.hom hlo),
              (by calc f a ≤ f (n • U.unit) := OrderHomClass.mono f.hom hhi
                  _ = n • P.point := by simp [map_nsmul, hpt])⟩⟩
          map_zero' := Subtype.ext (map_zero f.hom)
          map_add' := fun a b ↦ Subtype.ext (map_add f.hom a b)
          monotone' := fun _ _ hab ↦ OrderHomClass.mono f.hom hab }
      map_unit' := Subtype.ext f.hom.map_point } : U ⟶ P.maxUnitSubgroup)
  invFun (g : U ⟶ P.maxUnitSubgroup) := (POGPointedCat.ofHom
    { toOrderAddMonoidHom :=
        { toFun := fun (a : U) ↦ (g a).val
          map_zero' := congrArg Subtype.val (map_zero g.hom)
          map_add' := fun a b ↦ congrArg Subtype.val (map_add g.hom a b)
          monotone' := fun _ _ hab ↦ OrderHomClass.mono g.hom hab }
      map_point' := congrArg Subtype.val g.hom.map_unit } : U.toPointedPOGroup ⟶ P)
  left_inv _ := POGPointedCat.ext fun _ ↦ rfl
  right_inv _ := POGUnitCat.ext fun _ ↦ Subtype.ext rfl

/-- The inclusion functor `POGUnitCat ⥤ POGPointedCat` is left adjoint to
`POGUnitCat.maxUnitSubgroup`. -/
def inclusionAdjunction : inclusion.{u} ⊣ maxUnitSubgroup.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := inclusionHomEquiv
      homEquiv_naturality_left_symm := fun _ _ ↦ POGPointedCat.ext fun _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ POGUnitCat.ext fun _ ↦ Subtype.ext rfl }

end POGUnitCat

end MorphismsAndCategories

/-! ### Internal homs `[A, B]` and `[A, B]_h` -/

section InternalHoms

/-- The positive cone `{ f : A →+ B | ∀ a, 0 ≤ a → 0 ≤ f a }` of monotone additive maps. -/
def POGHom.cone (A B : Type*) [AddCommGroup A] [PartialOrder A] [AddCommGroup B] [PartialOrder B]
    [IsOrderedAddMonoid B] : AddSubmonoid (A →+ B) where
  carrier := { f : A →+ B | ∀ a : A, 0 ≤ a → 0 ≤ f a }
  zero_mem' _ _ := le_rfl
  add_mem' hf hg a ha := add_nonneg (hf a ha) (hg a ha)

@[simp, grind =] theorem POGHom.mem_cone_iff {A B : Type*} [AddCommGroup A] [PartialOrder A]
    [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] {f : A →+ B} :
    f ∈ POGHom.cone A B ↔ ∀ a : A, 0 ≤ a → 0 ≤ f a := Iff.rfl

/-- When `A` is directed (`IsDirectedOrder A`), `POGHom.cone A B` is pointed because every
element of `A` is a difference of two nonnegative elements. -/
theorem POGHom.isPointed_cone (A B : Type*) [AddCommGroup A] [PartialOrder A]
    [IsOrderedAddMonoid A] [IsDirectedOrder A] [AddCommGroup B] [PartialOrder B]
    [IsOrderedAddMonoid B] : (POGHom.cone A B).IsPointed := by
  intro f hf hnf
  ext a
  obtain ⟨a₁, ha₁, ha₀⟩ := exists_ge_ge a 0
  have ha₂ : 0 ≤ a₁ - a := sub_nonneg.mpr ha₁
  have hf₁ : f a₁ = 0 := le_antisymm (neg_nonneg.mp (hnf a₁ ha₀)) (hf a₁ ha₀)
  have hf₂ : f (a₁ - a) = 0 := le_antisymm (neg_nonneg.mp (hnf _ ha₂)) (hf _ ha₂)
  calc f a = f (a₁ - (a₁ - a)) := by rw [sub_sub_cancel]
    _ = f a₁ - f (a₁ - a) := map_sub f a₁ (a₁ - a)
    _ = 0 := by rw [hf₁, hf₂, sub_zero]

/-- The ordered abelian group `[A, B]` of additive homomorphisms `A →+ B` equipped with the
pointed cone `{ f | ∀ a, 0 ≤ a → 0 ≤ f a }`. -/
@[expose] def POGHom (A B : UnitalPOGroup.{u}) : Type u := Order.WithCone (POGHom.cone A B)

namespace POGHom

/-- Pointedness `Fact` instance for `POGHom.cone A B`. -/
instance instFactIsPointedCone (A B : UnitalPOGroup.{u}) :
    Fact (POGHom.cone A B).IsPointed :=
  have _ : IsDirectedOrder A := A.isDirectedOrder
  ⟨POGHom.isPointed_cone A B⟩

/-- Additive commutative group structure on `POGHom A B`. -/
instance instAddCommGroup (A B : UnitalPOGroup.{u}) : AddCommGroup (POGHom A B) :=
  Order.WithCone.instAddCommGroup (POGHom.cone A B)

/-- Translation-invariant partial order on `POGHom A B`. -/
instance instPartialOrder (A B : UnitalPOGroup.{u}) : PartialOrder (POGHom A B) :=
  Order.WithCone.instPartialOrder

/-- Ordered additive monoid structure on `POGHom A B`. -/
instance instIsOrderedAddMonoid (A B : UnitalPOGroup.{u}) : IsOrderedAddMonoid (POGHom A B) :=
  Order.WithCone.instIsOrderedAddMonoid

/-- Coercion of `POGHom A B` to functions `A → B`. -/
instance instFunLike (A B : UnitalPOGroup.{u}) : FunLike (POGHom A B) A B where
  coe f := (Order.WithCone.ofCone (POGHom.cone A B) f : A →+ B)
  coe_injective _ _ h :=
    (Order.WithCone.ofCone (POGHom.cone A B)).injective (DFunLike.coe_injective h)

/-- Additive monoid homomorphism class instance on `POGHom A B`. -/
instance instAddMonoidHomClass (A B : UnitalPOGroup.{u}) :
    AddMonoidHomClass (POGHom A B) A B where
  map_add f := map_add (Order.WithCone.ofCone (POGHom.cone A B) f)
  map_zero f := map_zero (Order.WithCone.ofCone (POGHom.cone A B) f)

@[ext] theorem ext {A B : UnitalPOGroup.{u}} {f g : POGHom A B} (h : ∀ a : A, f a = g a) :
    f = g := DFunLike.ext f g h

/-- View an additive group homomorphism `A →+ B` as an element of `POGHom A B`. -/
def ofAddMonoidHom {A B : UnitalPOGroup.{u}} (f : A →+ B) : POGHom A B :=
  Order.WithCone.toCone (POGHom.cone A B) f

@[simp, grind =] theorem ofAddMonoidHom_apply {A B : UnitalPOGroup.{u}} (f : A →+ B) (a : A) :
    ofAddMonoidHom f a = f a := (rfl)

/-- Extract the underlying `AddMonoidHom` `A →+ B` from `f : POGHom A B`. -/
def toAddMonoidHom {A B : UnitalPOGroup.{u}} (f : POGHom A B) : A →+ B :=
  Order.WithCone.ofCone (POGHom.cone A B) f

@[simp, grind =] theorem toAddMonoidHom_apply {A B : UnitalPOGroup.{u}} (f : POGHom A B) (a : A) :
    toAddMonoidHom f a = f a := (rfl)

@[simp] theorem zero_apply (A B : UnitalPOGroup.{u}) (a : A) :
    (0 : POGHom A B) a = 0 := (rfl)

@[simp, grind =] theorem add_apply {A B : UnitalPOGroup.{u}} (f g : POGHom A B) (a : A) :
    (f + g) a = f a + g a := (rfl)

@[simp, grind =] theorem neg_apply {A B : UnitalPOGroup.{u}} (f : POGHom A B) (a : A) :
    (-f) a = -f a := (rfl)

@[simp, grind =] theorem sub_apply {A B : UnitalPOGroup.{u}} (f g : POGHom A B) (a : A) :
    (f - g) a = f a - g a := (rfl)

@[simp, grind =] theorem nsmul_apply {A B : UnitalPOGroup.{u}} (n : ℕ) (f : POGHom A B) (a : A) :
    (n • f) a = n • f a := (rfl)

@[simp, grind =] theorem zsmul_apply {A B : UnitalPOGroup.{u}} (k : ℤ) (f : POGHom A B) (a : A) :
    (k • f) a = k • f a := (rfl)

@[simp, grind =] theorem nonneg_iff {A B : UnitalPOGroup.{u}} {f : POGHom A B} :
    0 ≤ f ↔ ∀ a : A, 0 ≤ a → 0 ≤ f a :=
  @Order.WithCone.nonneg_iff_mem (A →+ B) _ (POGHom.cone A B) _ f

/-- Pointwise characterization on `A⁺` of the order `f ≤ g` in `POGHom A B`. -/
theorem le_iff {A B : UnitalPOGroup.{u}} {f g : POGHom A B} :
    f ≤ g ↔ ∀ a : A, 0 ≤ a → f a ≤ g a := by
  rw [← sub_nonneg, nonneg_iff]
  simp only [sub_apply, sub_nonneg]

end POGHom

/-- View a unital homomorphism `h : UnitalPOGroupHom A B` as an element of `POGHom A B`. -/
def UnitalPOGroupHom.toPOGHom {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    POGHom A B := POGHom.ofAddMonoidHom h.toOrderAddMonoidHom.toAddMonoidHom

@[simp, grind =] theorem UnitalPOGroupHom.toPOGHom_apply {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) (a : A) : h.toPOGHom a = h a := (rfl)

/-- Positivity `0 ≤ h.toPOGHom` in `POGHom A B`. -/
theorem UnitalPOGroupHom.toPOGHom_nonneg {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    0 ≤ h.toPOGHom := by
  rw [POGHom.nonneg_iff]
  intro a ha
  simpa using OrderHomClass.mono h ha

/-- The pointed partially ordered abelian group `(POGHom A B, h.toPOGHom)` determined by a unital
homomorphism `h : UnitalPOGroupHom A B`. -/
abbrev UnitalPOGroupHom.toPointedPOGHom {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) : PointedPOGroup.{u} :=
  ⟨POGHom A B, h.toPOGHom, h.toPOGHom_nonneg⟩

theorem UnitalPOGroupHom.coe_toPointedPOGHom {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) : (h.toPointedPOGHom : Type u) = POGHom A B := rfl

theorem UnitalPOGroupHom.point_toPointedPOGHom {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) : h.toPointedPOGHom.point = h.toPOGHom := rfl

/-- The unital interval group `[A, B]_h` relative to `h : UnitalPOGroupHom A B`, defined as the
maximal subgroup `{ f : POGHom A B | ∃ n : ℕ, -(n • h.toPOGHom) ≤ f ∧ f ≤ n • h.toPOGHom }`
with order unit `h.toPOGHom`. -/
@[expose] def UnitalPOGHomInterval {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    UnitalPOGroup.{u} := h.toPointedPOGHom.maxUnitSubgroup

namespace UnitalPOGHomInterval

@[simp, grind =] theorem mem_boundedSubgroup_iff {A B : UnitalPOGroup.{u}}
    (h : UnitalPOGroupHom A B) {f : POGHom A B} :
    f ∈ h.toPointedPOGHom.boundedSubgroup ↔
      ∃ n : ℕ, -(n • h.toPOGHom) ≤ f ∧ f ≤ n • h.toPOGHom := Iff.rfl

/-- `h.toPointedPOGHom.boundedSubgroup` (the underlying subgroup of `UnitalPOGHomInterval h`) is
the greatest additive subgroup of `POGHom A B` admitting `h.toPOGHom` as an order unit. -/
theorem isGreatest_boundedSubgroup {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    IsGreatest
      { H : AddSubgroup (POGHom A B) |
        ∃ hh : h.toPOGHom ∈ H, Order.IsOrderUnit (⟨h.toPOGHom, hh⟩ : H) }
      h.toPointedPOGHom.boundedSubgroup :=
  h.toPointedPOGHom.isGreatest_boundedSubgroup

/-- Coercion of `UnitalPOGHomInterval h` to functions `A → B`. -/
instance instFunLike {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    FunLike (UnitalPOGHomInterval h) A B where
  coe f := (f.val : POGHom A B)
  coe_injective _ _ hfg := Subtype.ext (DFunLike.coe_injective hfg)

/-- Additive monoid homomorphism class instance on `UnitalPOGHomInterval h`. -/
instance instAddMonoidHomClass {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) :
    AddMonoidHomClass (UnitalPOGHomInterval h) A B where
  map_add f := map_add (f.val : POGHom A B)
  map_zero f := map_zero (f.val : POGHom A B)

@[ext] theorem ext {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    {f g : UnitalPOGHomInterval h} (hfg : ∀ a : A, f a = g a) : f = g := DFunLike.ext f g hfg

/-- Forget the interval bound to view `f : UnitalPOGHomInterval h` as an element of `POGHom A B`. -/
def toPOGHom {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    (f : UnitalPOGHomInterval h) : POGHom A B := f.val

@[simp, grind =] theorem toPOGHom_apply {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    (f : UnitalPOGHomInterval h) (a : A) : toPOGHom f a = f a := (rfl)

/-- Construct an element of `UnitalPOGHomInterval h` from `f : POGHom A B` and a bound by a
natural multiple of `h.toPOGHom`. -/
def mkOfBound {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) (f : POGHom A B)
    (hf : ∃ n : ℕ, -(n • h.toPOGHom) ≤ f ∧ f ≤ n • h.toPOGHom) : UnitalPOGHomInterval h :=
  ⟨f, hf⟩

@[simp, grind =] theorem mkOfBound_apply {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B)
    (f : POGHom A B) (hf : ∃ n : ℕ, -(n • h.toPOGHom) ≤ f ∧ f ≤ n • h.toPOGHom) (a : A) :
    mkOfBound h f hf a = f a := (rfl)

@[simp, grind =] theorem unit_apply {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) (a : A) :
    (UnitalPOGHomInterval h).unit a = h a := (rfl)

@[simp] theorem zero_apply {A B : UnitalPOGroup.{u}} (h : UnitalPOGroupHom A B) (a : A) :
    (0 : UnitalPOGHomInterval h) a = 0 := (rfl)

@[simp, grind =] theorem add_apply {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    (f g : UnitalPOGHomInterval h) (a : A) : (f + g) a = f a + g a := (rfl)

@[simp, grind =] theorem neg_apply {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    (f : UnitalPOGHomInterval h) (a : A) : (-f) a = -f a := (rfl)

@[simp, grind =] theorem sub_apply {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    (f g : UnitalPOGHomInterval h) (a : A) : (f - g) a = f a - g a := (rfl)

@[simp, grind =] theorem nsmul_apply {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    (n : ℕ) (f : UnitalPOGHomInterval h) (a : A) : (n • f) a = n • f a := (rfl)

@[simp, grind =] theorem zsmul_apply {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    (k : ℤ) (f : UnitalPOGHomInterval h) (a : A) : (k • f) a = k • f a := (rfl)

@[simp, grind =] theorem nonneg_iff {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    {f : UnitalPOGHomInterval h} : 0 ≤ f ↔ ∀ a : A, 0 ≤ a → 0 ≤ f a :=
  @POGHom.nonneg_iff A B f.val

/-- Pointwise characterization on `A⁺` of the order `f ≤ g` in `UnitalPOGHomInterval h`. -/
theorem le_iff {A B : UnitalPOGroup.{u}} {h : UnitalPOGroupHom A B}
    {f g : UnitalPOGHomInterval h} : f ≤ g ↔ ∀ a : A, 0 ≤ a → f a ≤ g a :=
  @POGHom.le_iff A B f.val g.val

end UnitalPOGHomInterval

end InternalHoms

end Order
