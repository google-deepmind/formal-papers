module

public import PaperLib.Algebra.Hyperstructure.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Equiv

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Matrix.Basic

/-!
# Krasner Hyperrings, Krasner Hyperfields, and Their Morphisms

This module develops Krasner's multivalued ring and field hierarchy on top of the canonical
hypergroup infrastructure in `PaperLib.Algebra.Hyperstructure.Basic`:

1. **Algebraic hierarchy**: `NonUnitalKrasnerHyperring`, `KrasnerHyperring`,
   `CommKrasnerHyperring`, and `KrasnerHyperfield`, combining an additive `AddCanonicalHypergroup`
   with single-valued associative multiplication absorbing `0` and distributing bilaterally over
   hyperaddition.
2. **Sign laws and setwise distributivity**: single-valued negation-multiplication identities
   (`neg_mul`, `mul_neg`, `neg_mul_neg`, `neg_one_mul`, `mul_neg_one`), automatic `HasDistribNeg`
   instances, and lifted distributivity over `haddSet`, `haddLeft`, `haddRight`, and `haddList`.
3. **Discrete embeddings**: canonical `DiscreteHyper` instances lifting `NonUnitalRing`, `Ring`,
   `CommRing`, and `Field` into the Krasner hierarchy, together with functorial lifts of
   `NonUnitalRingHom`, `RingHom`, and `RingEquiv`.
4. **Morphisms, automatic identity preservation, and bijection transport**: `KrasnerInclHom`,
   `KrasnerHom`, and `KrasnerEquiv` (with automatic `e 1 = 1` on unital hyperrings and
   `e x⁻¹ = (e x)⁻¹` on hyperfields), structure transport along `Equiv`, and nontrivial witnesses
   separating the levels of the hierarchy.

## Main declarations
- `NonUnitalKrasnerHyperring`, `KrasnerHyperring`, `CommKrasnerHyperring`, `KrasnerHyperfield`:
  the Krasner hyperring and hyperfield typeclass hierarchy.
- `NonUnitalKrasnerHyperring.neg_mul`, `NonUnitalKrasnerHyperring.mul_neg`,
  `NonUnitalKrasnerHyperring.neg_mul_neg`, `KrasnerHyperring.neg_one_mul`,
  `KrasnerHyperring.mul_neg_one`: sign rules in Krasner hyperrings.
- `KrasnerInclHom`, `KrasnerHom`, `KrasnerEquiv`, `KrasnerEquiv.map_one`,
  `KrasnerEquiv.map_inv`: bundled morphisms and isomorphisms of Krasner hyperrings.
- `Equiv.nonUnitalKrasnerHyperring`, `Equiv.krasnerHyperring`, `Equiv.commKrasnerHyperring`,
  `Equiv.krasnerHyperfield`, `Equiv.krasnerEquiv`: bijection transport of Krasner structures.
- `NonUnitalRingHom.toKrasnerHom`, `RingHom.toKrasnerHom`, `RingEquiv.toKrasnerEquiv`:
  functoriality of `DiscreteHyper` on ring homomorphisms and ring equivalences.
- `exists_krasnerHyperring_not_comm`, `exists_commKrasnerHyperring_not_hyperfield`,
  `exists_krasnerHyperfield`: nontrivial witnesses across unital, commutative, and hyperfield
  layers.

## References

* Ziqi Liu, *Examples on the sharpness of an inequality about multiplicities over hyperfields*,
  arXiv:2010.09492 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Krasner Hyperring and Hyperfield Typeclasses -/

/-- A non-unital Krasner hyperring: an additive canonical hypergroup `(R, hadd, 0, -)` equipped
with an associative multiplication absorbing `0` bilaterally (`SemigroupWithZero R`) that
distributes bilaterally over hyperaddition. -/
class NonUnitalKrasnerHyperring (R : Type*) extends AddCanonicalHypergroup R, SemigroupWithZero R
    where
  /-- Left distributivity `x * (y + z) = x * y + x * z` over hyperaddition. -/
  mul_hadd : ∀ x y z : R, (x * ·) '' hadd y z = hadd (x * y) (x * z)
  /-- Right distributivity `(x + y) * z = x * z + y * z` over hyperaddition. -/
  hadd_mul : ∀ x y z : R, (· * z) '' hadd x y = hadd (x * z) (y * z)

/-- A unital Krasner hyperring: a non-unital Krasner hyperring whose multiplication forms a
`MonoidWithZero`. -/
class KrasnerHyperring (R : Type*) extends NonUnitalKrasnerHyperring R, MonoidWithZero R

/-- A commutative Krasner hyperring: a unital Krasner hyperring with commutative multiplication. -/
class CommKrasnerHyperring (R : Type*) extends KrasnerHyperring R, CommMonoidWithZero R

/-- A Krasner hyperfield: a commutative Krasner hyperring whose nonzero elements form a
multiplicative abelian group (`CommGroupWithZero`). -/
class KrasnerHyperfield (K : Type*) extends CommKrasnerHyperring K, CommGroupWithZero K

/-! ### Section 2: Sign Rules and Lifted Distributivity Calculus -/

namespace NonUnitalKrasnerHyperring
variable {R : Type*} [NonUnitalKrasnerHyperring R]

/-- Multiplication in a `NonUnitalKrasnerHyperring` satisfies `Hyperop.IsDistributive` over
`HyperAdd.hadd`. -/
theorem isDistributive : Hyperop.IsDistributive (HyperAdd.hadd (H := R)) (· * ·) :=
  Hyperop.isDistributive_iff.mpr
    ⟨NonUnitalKrasnerHyperring.mul_hadd, NonUnitalKrasnerHyperring.hadd_mul⟩

/-- Left multiplication distributes over setwise hyperaddition `haddSet`. -/
theorem image_mul_left_haddSet (x : R) (A B : Set R) :
    (x * ·) '' haddSet A B = haddSet ((x * ·) '' A) ((x * ·) '' B) := by
  rw [haddSet_def, haddSet_def]; exact isDistributive.image_mul_left_hopSet x A B

/-- Right multiplication distributes over setwise hyperaddition `haddSet`. -/
theorem image_mul_right_haddSet (A B : Set R) (z : R) :
    (· * z) '' haddSet A B = haddSet ((· * z) '' A) ((· * z) '' B) := by
  rw [haddSet_def, haddSet_def]; exact isDistributive.image_mul_right_hopSet A B z

/-- Left multiplication distributes over left element-set hyperaddition `haddLeft`. -/
theorem image_mul_left_haddLeft (x y : R) (B : Set R) :
    (x * ·) '' haddLeft y B = haddLeft (x * y) ((x * ·) '' B) := by
  rw [haddLeft_def, haddLeft_def]; exact isDistributive.image_mul_left_hopLeft x y B

/-- Right multiplication distributes over right set-element hyperaddition `haddRight`. -/
theorem image_mul_right_haddRight (A : Set R) (y z : R) :
    (· * z) '' haddRight A y = haddRight ((· * z) '' A) (y * z) := by
  rw [haddRight_def, haddRight_def]; exact isDistributive.image_mul_right_hopRight A y z

/-- Left multiplication distributes over finite-list hypersums `haddList`. -/
theorem image_mul_left_haddList (x : R) (l : List R) :
    (x * ·) '' haddList l = haddList (l.map (x * ·)) := by
  rw [haddList_def, haddList_def]; exact isDistributive.image_mul_left_hopList mul_zero x l

/-- Right multiplication distributes over finite-list hypersums `haddList`. -/
theorem image_mul_right_haddList (l : List R) (z : R) :
    (· * z) '' haddList l = haddList (l.map (· * z)) := by
  rw [haddList_def, haddList_def]; exact isDistributive.image_mul_right_hopList zero_mul l z

/-- Left sign law `(-x) * y = -(x * y)` in a non-unital Krasner hyperring. -/
theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  have h0 : (0 : R) ∈ (· * y) '' HyperAdd.hadd x (-x) :=
    ⟨0, Polygroup.zero_mem_hadd_neg x, zero_mul y⟩
  rwa [NonUnitalKrasnerHyperring.hadd_mul, Polygroup.zero_mem_hadd_iff] at h0

/-- Right sign law `x * (-y) = -(x * y)` in a non-unital Krasner hyperring. -/
theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by
  have h0 : (0 : R) ∈ (x * ·) '' HyperAdd.hadd y (-y) :=
    ⟨0, Polygroup.zero_mem_hadd_neg y, mul_zero x⟩
  rwa [NonUnitalKrasnerHyperring.mul_hadd, Polygroup.zero_mem_hadd_iff] at h0

/-- Every non-unital Krasner hyperring carries a `HasDistribNeg` structure. -/
instance instHasDistribNeg : HasDistribNeg R where
  neg_mul := neg_mul
  mul_neg := mul_neg

/-- Double-negation product law `(-x) * (-y) = x * y` in a non-unital Krasner hyperring. -/
theorem neg_mul_neg (x y : R) : (-x) * (-y) = x * y := _root_.neg_mul_neg x y

end NonUnitalKrasnerHyperring

namespace KrasnerHyperring
variable {R : Type*} [KrasnerHyperring R]

/-- Left multiplication by `-1` negates elements in a unital Krasner hyperring. -/
theorem neg_one_mul (x : R) : (-1 : R) * x = -x := _root_.neg_one_mul x

/-- Right multiplication by `-1` negates elements in a unital Krasner hyperring. -/
theorem mul_neg_one (x : R) : x * (-1 : R) = -x := _root_.mul_neg_one x

end KrasnerHyperring

/-! ### Section 3: Discrete Krasner Hyperrings and Hyperfields -/

namespace DiscreteHyper

/-- Every `NonUnitalRing` induces a `NonUnitalKrasnerHyperring` on `DiscreteHyper R`. -/
instance instNonUnitalKrasnerHyperring {R : Type*} [NonUnitalRing R] :
    NonUnitalKrasnerHyperring (DiscreteHyper R) where
  mul_hadd x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    rw [hadd_mk, Set.image_singleton, ← mk_mul, ← mk_mul, ← mk_mul, hadd_mk, left_distrib]
  hadd_mul x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    rw [hadd_mk, Set.image_singleton, ← mk_mul, ← mk_mul, ← mk_mul, hadd_mk, right_distrib]

/-- Every `Ring` induces a unital `KrasnerHyperring` on `DiscreteHyper R`. -/
instance instKrasnerHyperring {R : Type*} [Ring R] : KrasnerHyperring (DiscreteHyper R) :=
  { instNonUnitalKrasnerHyperring, instMonoidWithZero with }

/-- Every `CommRing` induces a `CommKrasnerHyperring` on `DiscreteHyper R`. -/
instance instCommKrasnerHyperring {R : Type*} [CommRing R] :
    CommKrasnerHyperring (DiscreteHyper R) :=
  { instKrasnerHyperring, instCommMonoidWithZero with }

/-- Every `Field` induces a `KrasnerHyperfield` on `DiscreteHyper K`. -/
instance instKrasnerHyperfield {K : Type*} [Field K] : KrasnerHyperfield (DiscreteHyper K) :=
  { instCommKrasnerHyperring, instCommGroupWithZero with }

end DiscreteHyper

/-! ### Section 4: Bundled Morphisms, Isomorphisms, Transport, and Functoriality -/

/-- Bundled inclusion homomorphism of Krasner hyperrings: preserves `0`, satisfies
`f '' (x + y) ⊆ f x + f y`, and preserves multiplication `f (x * y) = f x * f y`. -/
@[ext] structure KrasnerInclHom (R S : Type*) [HyperAdd R] [Zero R] [Mul R]
    [HyperAdd S] [Zero S] [Mul S] extends HypergroupInclHom R S where
  /-- Multiplicative compatibility `f (x * y) = f x * f y`. -/
  map_mul' : ∀ x y : R, toFun (x * y) = toFun x * toFun y

namespace KrasnerInclHom

/-- Identity Krasner inclusion homomorphism on `R`. -/
protected def id (R : Type*) [HyperAdd R] [Zero R] [Mul R] : KrasnerInclHom R R :=
  ⟨HypergroupInclHom.id R, fun _ _ ↦ rfl⟩

section Basic
variable {R S T : Type*} [HyperAdd R] [Zero R] [Mul R] [HyperAdd S] [Zero S] [Mul S]
  [HyperAdd T] [Zero T] [Mul T]

/-- `FunLike` coercion for `KrasnerInclHom`. -/
instance instFunLike : FunLike (KrasnerInclHom R S) R S where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

/-- Coercion of `toHypergroupInclHom` agrees with the underlying function. -/
@[simp] theorem coe_toHypergroupInclHom (f : KrasnerInclHom R S) :
    ⇑f.toHypergroupInclHom = f := rfl

/-- A Krasner inclusion homomorphism preserves the scalar zero element. -/
@[simp, grind =] theorem map_zero (f : KrasnerInclHom R S) : f 0 = 0 := f.map_zero'

/-- Evaluation of the identity Krasner inclusion homomorphism. -/
@[simp, grind =] theorem id_apply (x : R) : KrasnerInclHom.id R x = x := rfl

/-- A Krasner inclusion homomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (f : KrasnerInclHom R S) (x y : R) : f (x * y) = f x * f y :=
  f.map_mul' x y

/-- Setwise inclusion compatibility `f '' (x + y) ⊆ f x + f y`. -/
theorem image_hadd_subset (f : KrasnerInclHom R S) (x y : R) :
    f '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (f x) (f y) :=
  f.toHypergroupInclHom.image_hadd_subset x y

/-- Elementwise inclusion compatibility `z ∈ x + y → f z ∈ f x + f y`. -/
theorem mem_hadd_map (f : KrasnerInclHom R S) {x y z : R} (hz : z ∈ HyperAdd.hadd x y) :
    f z ∈ HyperAdd.hadd (f x) (f y) := f.toHypergroupInclHom.mem_hadd_map hz

/-- Composition of Krasner inclusion homomorphisms. -/
protected def comp (g : KrasnerInclHom S T) (f : KrasnerInclHom R S) : KrasnerInclHom R T where
  toHypergroupInclHom := g.toHypergroupInclHom.comp f.toHypergroupInclHom
  map_mul' x y := by change g (f (x * y)) = g (f x) * g (f y); simp

/-- Evaluation of a composite Krasner inclusion homomorphism. -/
@[simp, grind =] theorem comp_apply (g : KrasnerInclHom S T) (f : KrasnerInclHom R S) (x : R) :
    g.comp f x = g (f x) := rfl

end Basic

section Polygroup
variable {R S : Type*} [Polygroup R] [Mul R] [Polygroup S] [Mul S]

/-- Every Krasner inclusion homomorphism between polygroup carriers preserves negation. -/
@[simp, grind =] theorem map_neg (f : KrasnerInclHom R S) (x : R) : f (-x) = -f x :=
  f.toHypergroupInclHom.map_neg x

end Polygroup
end KrasnerInclHom

/-- Bundled good homomorphism of Krasner hyperrings: preserves `0`, satisfies
`f '' (x + y) = f x + f y`, and preserves multiplication `f (x * y) = f x * f y`. -/
@[ext] structure KrasnerHom (R S : Type*) [HyperAdd R] [Zero R] [Mul R]
    [HyperAdd S] [Zero S] [Mul S] extends HypergroupHom R S where
  /-- Multiplicative compatibility `f (x * y) = f x * f y`. -/
  map_mul' : ∀ x y : R, toFun (x * y) = toFun x * toFun y

namespace KrasnerHom

/-- Identity good Krasner homomorphism on `R`. -/
protected def id (R : Type*) [HyperAdd R] [Zero R] [Mul R] : KrasnerHom R R :=
  ⟨HypergroupHom.id R, fun _ _ ↦ rfl⟩

section Basic
variable {R S T : Type*} [HyperAdd R] [Zero R] [Mul R] [HyperAdd S] [Zero S] [Mul S]
  [HyperAdd T] [Zero T] [Mul T]

/-- `FunLike` coercion for `KrasnerHom`. -/
instance instFunLike : FunLike (KrasnerHom R S) R S where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

/-- Forgetful coercion from `KrasnerHom` to `KrasnerInclHom`. -/
def toInclHom (f : KrasnerHom R S) : KrasnerInclHom R S :=
  ⟨f.toHypergroupHom.toInclHom, f.map_mul'⟩

/-- Coercion of `toHypergroupHom` agrees with the underlying function. -/
@[simp] theorem coe_toHypergroupHom (f : KrasnerHom R S) : ⇑f.toHypergroupHom = f := rfl

/-- Coercion of `toInclHom` agrees with the underlying function. -/
@[simp] theorem coe_toInclHom (f : KrasnerHom R S) : ⇑f.toInclHom = f := rfl

/-- A good Krasner homomorphism preserves the scalar zero element. -/
@[simp, grind =] theorem map_zero (f : KrasnerHom R S) : f 0 = 0 := f.map_zero'

/-- Evaluation of the identity good Krasner homomorphism. -/
@[simp, grind =] theorem id_apply (x : R) : KrasnerHom.id R x = x := rfl

/-- Exact setwise preservation `f '' (x + y) = f x + f y` for `KrasnerHom`. -/
@[simp, grind =] theorem image_hadd (f : KrasnerHom R S) (x y : R) :
    f '' HyperAdd.hadd x y = HyperAdd.hadd (f x) (f y) := f.toHypergroupHom.image_hadd x y

/-- A good Krasner homomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (f : KrasnerHom R S) (x y : R) : f (x * y) = f x * f y :=
  f.map_mul' x y

/-- A good Krasner homomorphism commutes with setwise hyperaddition `haddSet`. -/
theorem image_haddSet (f : KrasnerHom R S) (A B : Set R) :
    f '' haddSet A B = haddSet (f '' A) (f '' B) := f.toHypergroupHom.image_haddSet A B

/-- A good Krasner homomorphism commutes with finite-list hypersums `haddList`. -/
theorem image_haddList (f : KrasnerHom R S) (l : List R) :
    f '' haddList l = haddList (l.map f) := f.toHypergroupHom.image_haddList l

/-- Composition of good Krasner homomorphisms. -/
protected def comp (g : KrasnerHom S T) (f : KrasnerHom R S) : KrasnerHom R T where
  toHypergroupHom := g.toHypergroupHom.comp f.toHypergroupHom
  map_mul' x y := by change g (f (x * y)) = g (f x) * g (f y); simp

/-- Evaluation of a composite good Krasner homomorphism. -/
@[simp, grind =] theorem comp_apply (g : KrasnerHom S T) (f : KrasnerHom R S) (x : R) :
    g.comp f x = g (f x) := rfl

end Basic

section Polygroup
variable {R S : Type*} [Polygroup R] [Mul R] [Polygroup S] [Mul S]

/-- Every good Krasner homomorphism between polygroup carriers preserves negation. -/
@[simp, grind =] theorem map_neg (f : KrasnerHom R S) (x : R) : f (-x) = -f x :=
  f.toHypergroupHom.map_neg x

end Polygroup
end KrasnerHom

/-- Bundled isomorphism of Krasner hyperrings: a `HypergroupEquiv` that also preserves
multiplication (`e (x * y) = e x * e y`). -/
@[ext] structure KrasnerEquiv (R S : Type*) [HyperAdd R] [Zero R] [Mul R]
    [HyperAdd S] [Zero S] [Mul S] extends HypergroupEquiv R S where
  /-- Multiplicative compatibility `e (x * y) = e x * e y`. -/
  map_mul' : ∀ x y : R, toFun (x * y) = toFun x * toFun y

namespace KrasnerEquiv

/-- Identity Krasner hyperring isomorphism on `R`. -/
protected def refl (R : Type*) [HyperAdd R] [Zero R] [Mul R] : KrasnerEquiv R R :=
  ⟨HypergroupEquiv.refl R, fun _ _ ↦ rfl⟩

section Basic
variable {R S T : Type*} [HyperAdd R] [Zero R] [Mul R] [HyperAdd S] [Zero S] [Mul S]
  [HyperAdd T] [Zero T] [Mul T]

/-- `EquivLike` instance on `KrasnerEquiv`. -/
instance instEquivLike : EquivLike (KrasnerEquiv R S) R S where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁ with | mk e₁ _ =>
    cases e₂ with | mk e₂ _ =>
    congr; exact DFunLike.coe_injective h₁

/-- Underlying good Krasner homomorphism of a `KrasnerEquiv`. -/
def toKrasnerHom (e : KrasnerEquiv R S) : KrasnerHom R S :=
  ⟨e.toHypergroupEquiv.toHypergroupHom, e.map_mul'⟩

/-- Underlying Krasner inclusion homomorphism of a `KrasnerEquiv`. -/
def toInclHom (e : KrasnerEquiv R S) : KrasnerInclHom R S := e.toKrasnerHom.toInclHom

/-- Coercion of `toHypergroupEquiv` agrees with the underlying function. -/
@[simp] theorem coe_toHypergroupEquiv (e : KrasnerEquiv R S) : ⇑e.toHypergroupEquiv = e := rfl

/-- Coercion of `toKrasnerHom` agrees with the underlying function. -/
@[simp] theorem coe_toKrasnerHom (e : KrasnerEquiv R S) : ⇑e.toKrasnerHom = e := rfl

/-- Coercion of `toInclHom` agrees with the underlying function. -/
@[simp] theorem coe_toInclHom (e : KrasnerEquiv R S) : ⇑e.toInclHom = e := rfl

/-- A Krasner hyperring isomorphism preserves the scalar zero element. -/
@[simp, grind =] theorem map_zero (e : KrasnerEquiv R S) : e 0 = 0 := e.map_zero'

/-- Evaluation of the identity Krasner hyperring isomorphism. -/
@[simp, grind =] theorem refl_apply (x : R) : KrasnerEquiv.refl R x = x := rfl

/-- Exact setwise preservation `e '' (x + y) = e x + e y` for `KrasnerEquiv`. -/
@[simp, grind =] theorem image_hadd (e : KrasnerEquiv R S) (x y : R) :
    e '' HyperAdd.hadd x y = HyperAdd.hadd (e x) (e y) := e.toHypergroupEquiv.image_hadd x y

/-- A Krasner hyperring isomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (e : KrasnerEquiv R S) (x y : R) : e (x * y) = e x * e y :=
  e.map_mul' x y

/-- Inverse Krasner hyperring isomorphism `S ≃ R`. -/
protected def symm (e : KrasnerEquiv R S) : KrasnerEquiv S R where
  toHypergroupEquiv := e.toHypergroupEquiv.symm
  map_mul' x' y' := by
    apply EquivLike.injective e
    change e (e.toHypergroupEquiv.symm (x' * y')) =
      e (e.toHypergroupEquiv.symm x' * e.toHypergroupEquiv.symm y')
    rw [e.map_mul, ← coe_toHypergroupEquiv, e.toHypergroupEquiv.apply_symm_apply,
      e.toHypergroupEquiv.apply_symm_apply, e.toHypergroupEquiv.apply_symm_apply]

/-- Left-inverse cancellation `e.symm (e x) = x` for `KrasnerEquiv`. -/
@[simp, grind =] theorem symm_apply_apply (e : KrasnerEquiv R S) (x : R) : e.symm (e x) = x :=
  e.toHypergroupEquiv.symm_apply_apply x

/-- Right-inverse cancellation `e (e.symm y) = y` for `KrasnerEquiv`. -/
@[simp, grind =] theorem apply_symm_apply (e : KrasnerEquiv R S) (y : S) : e (e.symm y) = y :=
  e.toHypergroupEquiv.apply_symm_apply y

/-- Transitive composition of Krasner hyperring isomorphisms. -/
protected def trans (e₁ : KrasnerEquiv R S) (e₂ : KrasnerEquiv S T) : KrasnerEquiv R T where
  toHypergroupEquiv := e₁.toHypergroupEquiv.trans e₂.toHypergroupEquiv
  map_mul' x y := by change e₂ (e₁ (x * y)) = e₂ (e₁ x) * e₂ (e₁ y); simp

/-- Evaluation of a transitive composition of Krasner hyperring isomorphisms. -/
@[simp, grind =] theorem trans_apply (e₁ : KrasnerEquiv R S) (e₂ : KrasnerEquiv S T) (x : R) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

end Basic

section Polygroup
variable {R S : Type*} [Polygroup R] [Mul R] [Polygroup S] [Mul S]

/-- Every Krasner hyperring isomorphism between polygroup carriers preserves negation. -/
@[simp, grind =] theorem map_neg (e : KrasnerEquiv R S) (x : R) : e (-x) = -e x :=
  e.toHypergroupEquiv.map_neg x

end Polygroup

section Unital
variable {R S : Type*} [HyperAdd R] [MonoidWithZero R] [HyperAdd S] [MonoidWithZero S]

/-- Every `KrasnerEquiv` between unital hyperstructures automatically preserves `1`, via
surjectivity and multiplicativity. -/
@[simp, grind =] theorem map_one (e : KrasnerEquiv R S) : e 1 = 1 :=
  calc e 1 = e 1 * 1 := (mul_one (e 1)).symm
    _ = e 1 * e (e.symm 1) := by rw [e.apply_symm_apply]
    _ = e (1 * e.symm 1) := (e.map_mul 1 (e.symm 1)).symm
    _ = e (e.symm 1) := by rw [one_mul]
    _ = 1 := e.apply_symm_apply 1

end Unital

section Hyperfield
variable {K L : Type*} [HyperAdd K] [GroupWithZero K] [HyperAdd L] [GroupWithZero L]

/-- Every `KrasnerEquiv` between `GroupWithZero` hyperstructures automatically preserves
multiplicative inversion `x⁻¹` (including `0⁻¹ = 0`). -/
@[simp, grind =] theorem map_inv (e : KrasnerEquiv K L) (x : K) : e x⁻¹ = (e x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hex : e x ≠ 0 := fun h ↦ hx (EquivLike.injective e (h.trans e.map_zero.symm))
    have h1 : e x * e x⁻¹ = 1 := by rw [← e.map_mul, mul_inv_cancel₀ hx, e.map_one]
    calc e x⁻¹ = (e x)⁻¹ * (e x * e x⁻¹) := by rw [inv_mul_cancel_left₀ hex]
      _ = (e x)⁻¹ := by rw [h1, mul_one]

end Hyperfield
end KrasnerEquiv

/-! #### Structure Transport Along `Equiv` -/

section EquivTransport

/-- Pushforward of a `NonUnitalKrasnerHyperring` structure along a bijection `e : R ≃ S`. -/
@[reducible] def Equiv.nonUnitalKrasnerHyperring {R S : Type*} [NonUnitalKrasnerHyperring R]
    (e : R ≃ S) : NonUnitalKrasnerHyperring S :=
  { e.canonicalHypergroup with
    mul := fun x' y' ↦ e (e.symm x' * e.symm y')
    mul_assoc := fun a' b' c' ↦ by
      change e (e.symm (e (e.symm a' * e.symm b')) * e.symm c') =
        e (e.symm a' * e.symm (e (e.symm b' * e.symm c')))
      simp [mul_assoc]
    zero_mul := fun a' ↦ by change e (e.symm (e 0) * e.symm a') = e 0; simp
    mul_zero := fun a' ↦ by change e (e.symm a' * e.symm (e 0)) = e 0; simp
    mul_hadd := fun x' y' z' ↦ by
      change (fun u' ↦ e (e.symm x' * e.symm u')) ''
          (e '' HyperAdd.hadd (e.symm y') (e.symm z')) =
        e '' HyperAdd.hadd (e.symm (e (e.symm x' * e.symm y')))
          (e.symm (e (e.symm x' * e.symm z')))
      rw [Set.image_image]
      simp only [Equiv.symm_apply_apply, ← NonUnitalKrasnerHyperring.mul_hadd, Set.image_image]
    hadd_mul := fun x' y' z' ↦ by
      change (fun u' ↦ e (e.symm u' * e.symm z')) ''
          (e '' HyperAdd.hadd (e.symm x') (e.symm y')) =
        e '' HyperAdd.hadd (e.symm (e (e.symm x' * e.symm z')))
          (e.symm (e (e.symm y' * e.symm z')))
      rw [Set.image_image]
      simp only [Equiv.symm_apply_apply, ← NonUnitalKrasnerHyperring.hadd_mul, Set.image_image] }

/-- Pushforward of a unital `KrasnerHyperring` structure along a bijection `e : R ≃ S`. -/
@[reducible] def Equiv.krasnerHyperring {R S : Type*} [KrasnerHyperring R] (e : R ≃ S) :
    KrasnerHyperring S :=
  { e.nonUnitalKrasnerHyperring with
    one := e 1
    one_mul := fun a' ↦ by change e (e.symm (e 1) * e.symm a') = a'; simp
    mul_one := fun a' ↦ by change e (e.symm a' * e.symm (e 1)) = a'; simp
    npow := fun n a' ↦ e (e.symm a' ^ n)
    npow_zero := fun a' ↦ by change e (e.symm a' ^ 0) = e 1; simp
    npow_succ := fun n a' ↦ by
      change e (e.symm a' ^ (n + 1)) = e (e.symm (e (e.symm a' ^ n)) * e.symm a')
      simp [pow_succ] }

/-- Pushforward of a `CommKrasnerHyperring` structure along a bijection `e : R ≃ S`. -/
@[reducible] def Equiv.commKrasnerHyperring {R S : Type*} [CommKrasnerHyperring R] (e : R ≃ S) :
    CommKrasnerHyperring S :=
  { e.krasnerHyperring with
    mul_comm := fun a' b' ↦ by
      change e (e.symm a' * e.symm b') = e (e.symm b' * e.symm a'); rw [mul_comm] }

/-- Pushforward of a `KrasnerHyperfield` structure along a bijection `e : K ≃ L`. -/
@[reducible] def Equiv.krasnerHyperfield {K L : Type*} [KrasnerHyperfield K] (e : K ≃ L) :
    KrasnerHyperfield L :=
  { e.commKrasnerHyperring with
    inv := fun a' ↦ e (e.symm a')⁻¹
    div := fun a' b' ↦ e (e.symm a' / e.symm b')
    div_eq_mul_inv := fun a' b' ↦ by
      change e (e.symm a' / e.symm b') = e (e.symm a' * e.symm (e (e.symm b')⁻¹))
      simp [div_eq_mul_inv]
    zpow := fun n a' ↦ e (e.symm a' ^ n)
    zpow_zero' := fun a' ↦ congrArg e (DivInvMonoid.zpow_zero' (e.symm a'))
    zpow_succ' := fun n a' ↦ by
      change e (e.symm a' ^ (↑n.succ : ℤ)) =
        e (e.symm (e (e.symm a' ^ (n : ℤ))) * e.symm a')
      rw [e.symm_apply_apply, DivInvMonoid.zpow_succ']
    zpow_neg' := fun n a' ↦ by
      change e (e.symm a' ^ Int.negSucc n) = e (e.symm (e (e.symm a' ^ (↑n.succ : ℤ))))⁻¹
      rw [e.symm_apply_apply, DivInvMonoid.zpow_neg']
    exists_pair_ne := by
      obtain ⟨x, y, hxy⟩ := exists_pair_ne K
      exact ⟨e x, e y, fun h ↦ hxy (e.injective h)⟩
    inv_zero := by change e (e.symm (e 0))⁻¹ = e 0; simp
    mul_inv_cancel := fun a' ha' ↦ by
      change e (e.symm a' * e.symm (e (e.symm a')⁻¹)) = e 1
      have h0 : e.symm a' ≠ 0 := fun h ↦ ha' (by rw [← e.apply_symm_apply a', h]; rfl)
      simp [mul_inv_cancel₀ h0] }

/-- A bijection `e : R ≃ S` forms a `KrasnerEquiv` against `e.nonUnitalKrasnerHyperring` on `S`. -/
def Equiv.krasnerEquiv {R S : Type*} [NonUnitalKrasnerHyperring R] (e : R ≃ S) :
    @KrasnerEquiv R S _ _ _ e.nonUnitalKrasnerHyperring.toHyperAdd
      e.nonUnitalKrasnerHyperring.toZero e.nonUnitalKrasnerHyperring.toMul :=
  @KrasnerEquiv.mk R S _ _ _ e.nonUnitalKrasnerHyperring.toHyperAdd
    e.nonUnitalKrasnerHyperring.toZero e.nonUnitalKrasnerHyperring.toMul
    e.hypergroupEquiv fun x y ↦ by
      change e (x * y) = e (e.symm (e x) * e.symm (e y))
      simp only [Equiv.symm_apply_apply]

/-- Forward evaluation of the transported isomorphism `e.krasnerEquiv`. -/
@[simp, grind =] theorem Equiv.krasnerEquiv_apply {R S : Type*} [NonUnitalKrasnerHyperring R]
    (e : R ≃ S) (x : R) : e.krasnerEquiv x = e x := rfl

/-- Inverse evaluation of the transported isomorphism `e.krasnerEquiv`. -/
@[simp, grind =] theorem Equiv.krasnerEquiv_symm_apply {R S : Type*} [NonUnitalKrasnerHyperring R]
    (e : R ≃ S) (x' : S) :
    @KrasnerEquiv.symm R S _ _ _ e.nonUnitalKrasnerHyperring.toHyperAdd
      e.nonUnitalKrasnerHyperring.toZero e.nonUnitalKrasnerHyperring.toMul
      e.krasnerEquiv x' = e.symm x' := rfl

end EquivTransport

/-! #### Functoriality on Classical Ring Homomorphisms and Equivalences -/

/-- Every `NonUnitalRingHom` induces a good `KrasnerHom` between discrete Krasner hyperrings. -/
def NonUnitalRingHom.toKrasnerHom {R S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (φ : R →ₙ+* S) : KrasnerHom (DiscreteHyper R) (DiscreteHyper S) where
  toHypergroupHom := φ.toAddMonoidHom.toHypergroupHom
  map_mul' x y := DiscreteHyper.ext (map_mul φ x.val y.val)

/-- Definitional unfolding of `NonUnitalRingHom.toKrasnerHom`. -/
lemma NonUnitalRingHom.toKrasnerHom_def {R S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]
    (φ : R →ₙ+* S) :
    φ.toKrasnerHom = ⟨φ.toAddMonoidHom.toHypergroupHom,
      fun x y ↦ DiscreteHyper.ext (map_mul φ x.val y.val)⟩ := rfl

/-- Evaluation of `NonUnitalRingHom.toKrasnerHom` on a wrapped element. -/
@[simp, grind =] theorem NonUnitalRingHom.toKrasnerHom_apply {R S : Type*} [NonUnitalSemiring R]
    [NonUnitalSemiring S] (φ : R →ₙ+* S) (x : DiscreteHyper R) :
    φ.toKrasnerHom x = ⟨φ x.val⟩ := rfl

/-- Every unital `RingHom` induces a good `KrasnerHom` preserving `1` between discrete Krasner
hyperrings. -/
def RingHom.toKrasnerHom {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    KrasnerHom (DiscreteHyper R) (DiscreteHyper S) :=
  φ.toNonUnitalRingHom.toKrasnerHom

/-- Definitional unfolding of `RingHom.toKrasnerHom`. -/
lemma RingHom.toKrasnerHom_def {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    φ.toKrasnerHom = φ.toNonUnitalRingHom.toKrasnerHom := rfl

/-- Evaluation of `RingHom.toKrasnerHom` on a wrapped element. -/
@[simp, grind =] theorem RingHom.toKrasnerHom_apply {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (x : DiscreteHyper R) : φ.toKrasnerHom x = ⟨φ x.val⟩ := rfl

/-- `RingHom.toKrasnerHom` preserves the multiplicative identity `1`. -/
theorem RingHom.toKrasnerHom_one {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) : φ.toKrasnerHom 1 = 1 := DiscreteHyper.ext φ.map_one

/-- Every `RingEquiv` induces a `KrasnerEquiv` between discrete Krasner hyperrings. -/
def RingEquiv.toKrasnerEquiv {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    KrasnerEquiv (DiscreteHyper R) (DiscreteHyper S) where
  toEquiv := DiscreteHyper.equiv.symm.trans (e.toEquiv.trans DiscreteHyper.equiv)
  map_zero' := DiscreteHyper.ext e.map_zero
  image_hadd' x y := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    change (fun z : DiscreteHyper R ↦ (⟨e z.val⟩ : DiscreteHyper S)) '' {⟨x + y⟩} =
      HyperAdd.hadd (⟨e x⟩ : DiscreteHyper S) ⟨e y⟩
    simp [map_add]
  map_mul' x y := DiscreteHyper.ext (e.map_mul x.val y.val)

/-- Underlying function of `RingEquiv.toKrasnerEquiv`. -/
lemma RingEquiv.toKrasnerEquiv_def {R S : Type*} [Semiring R] [Semiring S] (e : R ≃+* S) :
    (e.toKrasnerEquiv : DiscreteHyper R → DiscreteHyper S) = fun x ↦ ⟨e x.val⟩ := rfl

/-- Forward evaluation of `RingEquiv.toKrasnerEquiv` on a wrapped element. -/
@[simp, grind =] theorem RingEquiv.toKrasnerEquiv_apply {R S : Type*} [Semiring R] [Semiring S]
    (e : R ≃+* S) (x : DiscreteHyper R) : e.toKrasnerEquiv x = ⟨e x.val⟩ := rfl

/-- Inverse evaluation of `RingEquiv.toKrasnerEquiv` on a wrapped element. -/
@[simp, grind =] theorem RingEquiv.toKrasnerEquiv_symm_apply {R S : Type*} [Semiring R]
    [Semiring S] (e : R ≃+* S) (y : DiscreteHyper S) :
    e.toKrasnerEquiv.symm y = ⟨e.symm y.val⟩ := rfl

/-! ### Section 5: Nontrivial Hierarchy Separation Witnesses -/

/-- Nontrivial unital Krasner hyperring with non-commutative multiplication, separating
`KrasnerHyperring` from `CommKrasnerHyperring` via `2 × 2` integer matrices. -/
theorem exists_krasnerHyperring_not_comm :
    ∃ R : Type, Nontrivial R ∧ ∃ hR : KrasnerHyperring R, ∃ x y : R, hR.mul x y ≠ hR.mul y x := by
  let M := Matrix (Fin 2) (Fin 2) ℤ
  let e₀₁ : M := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e₁₀ : M := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have hne : e₀₁ * e₁₀ ≠ e₁₀ * e₀₁ := fun h ↦
    absurd (congrFun (congrFun h 0) 0) (by decide)
  exact ⟨DiscreteHyper M,
    ⟨0, 1, fun h ↦ zero_ne_one (α := M) (congrArg DiscreteHyper.val h)⟩,
    inferInstance, ⟨e₀₁⟩, ⟨e₁₀⟩, fun h ↦ hne (congrArg DiscreteHyper.val h)⟩

/-- Nontrivial commutative Krasner hyperring with a nonzero non-invertible element, separating
`CommKrasnerHyperring` from `KrasnerHyperfield` via `DiscreteHyper ℤ`. -/
theorem exists_commKrasnerHyperring_not_hyperfield :
    ∃ R : Type, Nontrivial R ∧ ∃ hR : CommKrasnerHyperring R,
      ∃ x : R, x ≠ hR.zero ∧ ¬∃ y : R, hR.mul x y = hR.one := by
  refine ⟨DiscreteHyper ℤ,
    ⟨⟨0⟩, ⟨1⟩, fun h ↦ absurd (congrArg DiscreteHyper.val h) (by decide)⟩,
    inferInstance, ⟨2⟩, fun h ↦ absurd (congrArg DiscreteHyper.val h) (by decide), ?_⟩
  rintro ⟨⟨y⟩, hy⟩
  have h2y : (2 : ℤ) * y = 1 := congrArg DiscreteHyper.val hy
  omega

/-- Nontrivial Krasner hyperfield witness via `DiscreteHyper ℚ`. -/
theorem exists_krasnerHyperfield :
    ∃ K : Type, Nontrivial K ∧ Nonempty (KrasnerHyperfield K) :=
  ⟨DiscreteHyper ℚ, inferInstance, ⟨inferInstance⟩⟩

end
