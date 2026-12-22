module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
public import PaperLib.Algebra.MonoidFactorization.Hierarchy
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Finitary Power Monoids, Finite-Set Bridges, Extremal Homomorphisms, and Bounded Factorization

This module equips the finitary power carriers `FinPowerSemigroup` and `FinAddPowerSemigroup` of
finite non-empty subsets with monoid structures, singleton and reduced-power embeddings, functorial
pushforwards, singleton cancellation on cancellative semigroups, mutual bridges (`toFinset`,
`ofFinset`) to non-empty `Finset`s, elementary pair sets (`pair`) with their exact $n$-fold
power/sumset formula, extremal additive homomorphisms (`minAddHom`, `maxAddHom`) on linearly
ordered additive commutative monoids, canonical translation normalization (`shiftZero`) on
`FinAddPowerSemigroup ℕ`, pointedness (`Subsingleton` unit groups), bounded factorization and
atomicity of `FinAddPowerSemigroup ℕ` and all its additive submonoids (with finite factorization on
finitely generated submonoids), and concrete non-cancellative and non-torsion-free benchmark
witnesses.

## Main declarations

- `FinPowerSemigroup.instOne`, `FinAddPowerSemigroup.instZero`, `FinPowerSemigroup.instMonoid`,
  `FinAddPowerSemigroup.instAddMonoid`, `FinPowerSemigroup.instCommMonoid`,
  `FinAddPowerSemigroup.instAddCommMonoid`, `FinPowerSemigroup.singletonMonoidHom`,
  `FinAddPowerSemigroup.singletonAddMonoidHom`, `ReducedFinPowerMonoid.toFinPowerMonoidHom`,
  `ReducedFinAddPowerMonoid.toFinAddPowerMonoidHom`, `FinPowerSemigroup.map`,
  `FinAddPowerSemigroup.map`: monoid structures, canonical embeddings, and functorial pushforwards.
- `FinPowerSemigroup.singleton_mul_inj`, `FinPowerSemigroup.mul_singleton_inj`,
  `FinAddPowerSemigroup.singleton_add_inj`, `FinAddPowerSemigroup.add_singleton_inj`: singleton
  cancellation on cancellative semigroups.
- `FinPowerSemigroup.toFinset`, `FinAddPowerSemigroup.toFinset`, `FinPowerSemigroup.ofFinset`,
  `FinAddPowerSemigroup.ofFinset`, `FinPowerSemigroup.pair`, `FinAddPowerSemigroup.pair`,
  `FinPowerSemigroup.coe_pow_pair`, `FinAddPowerSemigroup.coe_nsmul_pair`: finite-set bridges and
  elementary pair powers/sumsets.
- `FinAddPowerSemigroup.minAddHom`, `FinAddPowerSemigroup.maxAddHom`,
  `FinAddPowerSemigroup.shiftZero`, `FinAddPowerSemigroup.eq_singleton_minAddHom_add_shiftZero`:
  extremal additive homomorphisms and canonical shift decomposition on `FinAddPowerSemigroup ℕ`.
- `FinPowerSemigroup.instSubsingletonUnits`, `FinAddPowerSemigroup.instSubsingletonAddUnits`,
  `FinAddPowerSemigroup.instHasPositiveGradingNat`,
  `FinAddPowerSemigroup.instIsBoundedFactorizationAddMonoidNat`,
  `FinAddPowerSemigroup.isAtomicAddMonoid_nat`,
  `FinAddPowerSemigroup.instIsBoundedFactorizationAddMonoidSubmonoidNat`,
  `FinAddPowerSemigroup.instIsFiniteFactorizationAddMonoidSubmonoidNat`,
  `FinAddPowerSemigroup.not_isCancelAdd_nat`, `FinAddPowerSemigroup.not_hasUniqueDiv_nat`:
  pointedness, bounded/finite factorization, and non-cancellative / non-torsion-free witnesses.

## References

* J. I. García-García, D. Marín-Aragón, A. Vigneron-Tenorio, *On the ideals of some sumset
  semigroups*, arXiv:2102.04100 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Monoid Structure, Canonical Embeddings, and Singleton Cancellation -/

section MonoidStructure

namespace FinPowerSemigroup

/-- The singleton map `FinPowerSemigroup.singleton` is injective. -/
@[to_additive /-- The singleton map `FinAddPowerSemigroup.singleton` is injective. -/]
lemma singleton_injective {S : Type*} :
    Function.Injective (singleton : S → FinPowerSemigroup S) :=
  fun _ _ ↦ singleton_inj.mp

/-- The multiplicative identity `{1}` on `FinPowerSemigroup M`. -/
@[to_additive /-- The additive identity `{0}` on `FinAddPowerSemigroup M`. -/]
instance instOne {M : Type*} [One M] : One (FinPowerSemigroup M) :=
  ⟨singleton 1⟩

/-- Definitional unfolding of `1 : FinPowerSemigroup M` as `singleton 1`. -/
@[to_additive /-- Definitional unfolding of `0 : FinAddPowerSemigroup M` as `singleton 0`. -/]
lemma one_def {M : Type*} [One M] : (1 : FinPowerSemigroup M) = singleton 1 := rfl

/-- The underlying set of `1 : FinPowerSemigroup M` is `{1}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `0 : FinAddPowerSemigroup M` is `{0}`. -/]
lemma coe_one {M : Type*} [One M] : ((1 : FinPowerSemigroup M) : Set M) = {1} := rfl

/-- Membership in `1 : FinPowerSemigroup M` holds if and only if the element equals `1`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `0 : FinAddPowerSemigroup M` holds if and only if the element equals `0`. -/]
lemma mem_one_iff {M : Type*} [One M] {x : M} :
    x ∈ (1 : FinPowerSemigroup M) ↔ x = 1 :=
  Set.mem_singleton_iff

/-- The singleton of `1 : M` in `FinPowerSemigroup M` is the identity `1`. -/
@[to_additive (attr := simp, grind =)
/-- The singleton of `0 : M` in `FinAddPowerSemigroup M` is `0`. -/]
lemma singleton_one {M : Type*} [One M] : singleton (1 : M) = 1 := rfl

/-- A singleton in `FinPowerSemigroup M` equals `1` if and only if its element equals `1`. -/
@[to_additive (attr := simp, grind =)
/-- A singleton in `FinAddPowerSemigroup M` equals `0` if and only if its element equals `0`. -/]
lemma singleton_eq_one_iff {M : Type*} [One M] {a : M} :
    singleton a = 1 ↔ a = 1 :=
  singleton_inj

/-- `FinPowerSemigroup M` is inhabited by `1` whenever `M` carries `One`. -/
@[to_additive /-- `FinAddPowerSemigroup M` is inhabited by `0` whenever `M` carries `Zero`. -/]
instance instInhabited {M : Type*} [One M] : Inhabited (FinPowerSemigroup M) :=
  ⟨1⟩

/-- `FinPowerSemigroup M` is a `MulOneClass` when `M` is a `MulOneClass`. -/
@[to_additive
/-- `FinAddPowerSemigroup M` is an `AddZeroClass` when `M` is an `AddZeroClass`. -/]
instance instMulOneClass {M : Type*} [MulOneClass M] : MulOneClass (FinPowerSemigroup M) where
  one_mul X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, mul_one])

/-- `FinPowerSemigroup M` is a monoid when `M` is a monoid. -/
@[to_additive /-- `FinAddPowerSemigroup M` is an additive monoid when `M` is one. -/]
instance instMonoid {M : Type*} [Monoid M] : Monoid (FinPowerSemigroup M) where
  one_mul := one_mul
  mul_one := mul_one

/-- `FinPowerSemigroup M` is a commutative monoid when `M` is a commutative monoid. -/
@[to_additive
/-- `FinAddPowerSemigroup M` is a commutative additive monoid when `M` is one. -/]
instance instCommMonoid {M : Type*} [CommMonoid M] : CommMonoid (FinPowerSemigroup M) where
  mul_comm := mul_comm

/-- The underlying set of `X ^ n` in `FinPowerSemigroup M` coincides with the $n$-fold pointwise
power `(X : Set M) ^ n`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `n • X` in `FinAddPowerSemigroup M` coincides with the $n$-fold
pointwise sum `n • (X : Set M)`. -/]
lemma coe_pow {M : Type*} [Monoid M] (X : FinPowerSemigroup M) (n : ℕ) :
    ((X ^ n : FinPowerSemigroup M) : Set M) = (X : Set M) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, coe_one, Set.singleton_one]
  | succ n ih => rw [pow_succ, pow_succ, coe_mul, ih]

/-- Raising a singleton to the $n$-th power in `FinPowerSemigroup M` yields the singleton of the
$n$-th power. -/
@[to_additive (attr := simp, grind =)
/-- Taking the $n$-fold multiple of a singleton in `FinAddPowerSemigroup M` yields the singleton
of the $n$-fold multiple. -/]
lemma singleton_pow {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    (singleton a) ^ n = singleton (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, singleton_one]
  | succ n ih => rw [pow_succ, pow_succ, ih, singleton_mul_singleton]

/-- Canonical injective monoid homomorphism embedding `M` into `FinPowerSemigroup M` via
singletons. -/
@[to_additive
/-- Canonical injective additive monoid homomorphism embedding `M` into `FinAddPowerSemigroup M`
via singletons. -/]
def singletonMonoidHom {M : Type*} [MulOneClass M] : M →* FinPowerSemigroup M where
  toFun := singleton
  map_one' := singleton_one
  map_mul' a b := (singleton_mul_singleton a b).symm

/-- Definitional unfolding of `FinPowerSemigroup.singletonMonoidHom`. -/
@[to_additive /-- Definitional unfolding of `FinAddPowerSemigroup.singletonAddMonoidHom`. -/]
lemma singletonMonoidHom_def {M : Type*} [MulOneClass M] :
    (singletonMonoidHom : M →* FinPowerSemigroup M) =
      { toFun := singleton, map_one' := singleton_one,
        map_mul' := fun a b ↦ (singleton_mul_singleton a b).symm } := rfl

/-- Evaluating `singletonMonoidHom` at `a` yields `singleton a`. -/
@[to_additive (attr := simp, grind =)
/-- Evaluating `singletonAddMonoidHom` at `a` yields `singleton a`. -/]
lemma singletonMonoidHom_apply {M : Type*} [MulOneClass M] (a : M) :
    singletonMonoidHom a = singleton a := rfl

/-- The singleton monoid homomorphism `singletonMonoidHom` is injective. -/
@[to_additive /-- The singleton additive monoid homomorphism `singletonAddMonoidHom` is
injective. -/]
lemma singletonMonoidHom_injective {M : Type*} [MulOneClass M] :
    Function.Injective (singletonMonoidHom (M := M)) :=
  singleton_injective

/-- Functorial pushforward monoid homomorphism `FinPowerSemigroup M →* FinPowerSemigroup N` along
`φ : M →* N`. -/
@[to_additive
/-- Functorial pushforward additive monoid homomorphism
`FinAddPowerSemigroup M →+ FinAddPowerSemigroup N` along `φ : M →+ N`. -/]
def map {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N) :
    FinPowerSemigroup M →* FinPowerSemigroup N where
  toFun X := ⟨φ '' (X : Set M), X.coe_finite.image φ, X.coe_nonempty.image φ⟩
  map_one' := Subtype.ext (Set.image_singleton.trans (congrArg Set.singleton (map_one φ)))
  map_mul' _ _ := Subtype.ext (Set.image_mul φ)

/-- Definitional unfolding of `FinPowerSemigroup.map`. -/
@[to_additive /-- Definitional unfolding of `FinAddPowerSemigroup.map`. -/]
lemma map_def {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N)
    (X : FinPowerSemigroup M) :
    map φ X = ⟨φ '' (X : Set M), X.coe_finite.image φ, X.coe_nonempty.image φ⟩ := rfl

/-- The underlying set of `FinPowerSemigroup.map φ X` is `φ '' X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `FinAddPowerSemigroup.map φ X` is `φ '' X`. -/]
lemma coe_map {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N)
    (X : FinPowerSemigroup M) :
    (map φ X : Set N) = φ '' (X : Set M) := rfl

/-- Membership in `FinPowerSemigroup.map φ X` holds if and only if the element is in the image of
`X` under `φ`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `FinAddPowerSemigroup.map φ X` holds if and only if the element is in the image
of `X` under `φ`. -/]
lemma mem_map {M N : Type*} [MulOneClass M] [MulOneClass N] {φ : M →* N}
    {X : FinPowerSemigroup M} {y : N} :
    y ∈ map φ X ↔ ∃ x ∈ X, φ x = y :=
  Set.mem_image φ X y

/-- Pushing forward a singleton along `φ` yields the singleton of `φ a`. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward a singleton along `φ` yields the singleton of `φ a`. -/]
lemma map_singleton {M N : Type*} [MulOneClass M] [MulOneClass N] (φ : M →* N) (a : M) :
    map φ (singleton a) = singleton (φ a) :=
  SetLike.coe_injective Set.image_singleton

/-- Pushforward along `MonoidHom.id M` is the identity on `FinPowerSemigroup M`. -/
@[to_additive (attr := simp, grind =)
/-- Pushforward along `AddMonoidHom.id M` is the identity on `FinAddPowerSemigroup M`. -/]
lemma map_id {M : Type*} [MulOneClass M] :
    map (MonoidHom.id M) = MonoidHom.id (FinPowerSemigroup M) :=
  MonoidHom.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)

/-- Pushforward on `FinPowerSemigroup` preserves composition of monoid homomorphisms. -/
@[to_additive (attr := simp, grind =)
/-- Pushforward on `FinAddPowerSemigroup` preserves composition of additive monoid
homomorphisms. -/]
lemma map_comp {M N P : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass P]
    (ψ : N →* P) (φ : M →* N) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  MonoidHom.ext fun _ ↦ SetLike.coe_injective (Set.image_image ψ φ _).symm

/-- Left cancellation of singletons in `FinPowerSemigroup S` over a cancellative magma `S`
(in particular, any cancellative semigroup). -/
@[to_additive (attr := simp, grind =)
/-- Left cancellation of singletons in `FinAddPowerSemigroup S` over a cancellative additive
magma `S` (in particular, any cancellative additive semigroup). -/]
lemma singleton_mul_inj {S : Type*} [Mul S] [IsCancelMul S] {a : S}
    {X Y : FinPowerSemigroup S} :
    singleton a * X = singleton a * Y ↔ X = Y := by
  refine ⟨fun h ↦ ext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem := SetLike.ext_iff.mp h (a * x)
  simpa only [mem_mul, mem_singleton_iff, exists_eq_left, mul_right_inj, exists_eq_right]
    using hmem

/-- Right cancellation of singletons in `FinPowerSemigroup S` over a cancellative magma `S`
(in particular, any cancellative semigroup). -/
@[to_additive (attr := simp, grind =)
/-- Right cancellation of singletons in `FinAddPowerSemigroup S` over a cancellative additive
magma `S` (in particular, any cancellative additive semigroup). -/]
lemma mul_singleton_inj {S : Type*} [Mul S] [IsCancelMul S] {a : S}
    {X Y : FinPowerSemigroup S} :
    X * singleton a = Y * singleton a ↔ X = Y := by
  refine ⟨fun h ↦ ext fun x ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem := SetLike.ext_iff.mp h (x * a)
  simpa only [mem_mul, mem_singleton_iff, exists_eq_left, mul_left_inj, exists_eq_right]
    using hmem

end FinPowerSemigroup

namespace ReducedFinPowerMonoid

/-- Canonical injective monoid homomorphism embedding `ReducedFinPowerMonoid M` into
`FinPowerSemigroup M`, extending `toFinPowerSemigroup`. -/
@[to_additive toFinAddPowerMonoidHom
/-- Canonical injective additive monoid homomorphism embedding `ReducedFinAddPowerMonoid M` into
`FinAddPowerSemigroup M`, extending `toFinAddPowerSemigroup`. -/]
def toFinPowerMonoidHom {M : Type*} [MulOneClass M] :
    ReducedFinPowerMonoid M →* FinPowerSemigroup M where
  toFun := toFinPowerSemigroup
  map_one' := SetLike.coe_injective rfl
  map_mul' := map_mul toFinPowerSemigroup

/-- Definitional unfolding of `ReducedFinPowerMonoid.toFinPowerMonoidHom`. -/
@[to_additive toFinAddPowerMonoidHom_def
/-- Definitional unfolding of `ReducedFinAddPowerMonoid.toFinAddPowerMonoidHom`. -/]
lemma toFinPowerMonoidHom_def {M : Type*} [MulOneClass M] (X : ReducedFinPowerMonoid M) :
    toFinPowerMonoidHom X = ⟨X.val, X.coe_finite, X.coe_nonempty⟩ := rfl

/-- Evaluating `toFinPowerMonoidHom` agrees with `toFinPowerSemigroup`. -/
@[to_additive (attr := simp, grind =) toFinAddPowerMonoidHom_apply
/-- Evaluating `toFinAddPowerMonoidHom` agrees with `toFinAddPowerSemigroup`. -/]
lemma toFinPowerMonoidHom_apply {M : Type*} [MulOneClass M] (X : ReducedFinPowerMonoid M) :
    toFinPowerMonoidHom X = toFinPowerSemigroup X := rfl

/-- The canonical embedding `toFinPowerSemigroup` is injective. -/
@[to_additive toFinAddPowerSemigroup_injective
/-- The canonical embedding `toFinAddPowerSemigroup` is injective. -/]
lemma toFinPowerSemigroup_injective {M : Type*} [MulOneClass M] :
    Function.Injective (toFinPowerSemigroup (M := M)) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using SetLike.ext_iff.mp h x

/-- The canonical monoid embedding `toFinPowerMonoidHom` is injective. -/
@[to_additive toFinAddPowerMonoidHom_injective
/-- The canonical additive monoid embedding `toFinAddPowerMonoidHom` is injective. -/]
lemma toFinPowerMonoidHom_injective {M : Type*} [MulOneClass M] :
    Function.Injective (toFinPowerMonoidHom (M := M)) :=
  toFinPowerSemigroup_injective

end ReducedFinPowerMonoid

end MonoidStructure

/-! ### Finite-Set (`Finset`) Bridge and Elementary Pairs -/

section FinsetBridgeAndPairs

namespace FinPowerSemigroup

/-- The underlying `Finset S` of an element `X : FinPowerSemigroup S`. -/
@[to_additive /-- The underlying `Finset S` of an element `X : FinAddPowerSemigroup S`. -/]
noncomputable def toFinset {S : Type*} (X : FinPowerSemigroup S) : Finset S :=
  X.coe_finite.toFinset

/-- Definitional unfolding of `FinPowerSemigroup.toFinset`. -/
@[to_additive /-- Definitional unfolding of `FinAddPowerSemigroup.toFinset`. -/]
lemma toFinset_def {S : Type*} (X : FinPowerSemigroup S) :
    X.toFinset = X.coe_finite.toFinset := rfl

/-- Coercing `X.toFinset` back to `Set S` recovers `(X : Set S)`. -/
@[to_additive (attr := simp, grind =)
/-- Coercing `X.toFinset` back to `Set S` recovers `(X : Set S)`. -/]
lemma coe_toFinset {S : Type*} (X : FinPowerSemigroup S) :
    (X.toFinset : Set S) = (X : Set S) :=
  X.coe_finite.coe_toFinset

/-- Membership in `X.toFinset` coincides with membership in `X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `X.toFinset` coincides with membership in `X`. -/]
lemma mem_toFinset {S : Type*} {X : FinPowerSemigroup S} {x : S} :
    x ∈ X.toFinset ↔ x ∈ X :=
  X.coe_finite.mem_toFinset

/-- For every `X : FinPowerSemigroup S`, the finite set `X.toFinset` is non-empty. -/
@[to_additive
/-- For every `X : FinAddPowerSemigroup S`, the finite set `X.toFinset` is non-empty. -/]
lemma toFinset_nonempty {S : Type*} (X : FinPowerSemigroup S) : X.toFinset.Nonempty :=
  Finset.coe_nonempty.mp (by rw [coe_toFinset]; exact X.coe_nonempty)

/-- `FinPowerSemigroup.toFinset` is injective. -/
@[to_additive /-- `FinAddPowerSemigroup.toFinset` is injective. -/]
lemma toFinset_injective {S : Type*} :
    Function.Injective (toFinset (S := S)) :=
  fun X Y h ↦ SetLike.coe_injective (by rw [← coe_toFinset, ← coe_toFinset, h])

/-- Two elements of `FinPowerSemigroup S` have equal `toFinset` if and only if they coincide. -/
@[to_additive (attr := simp, grind =)
/-- Two elements of `FinAddPowerSemigroup S` have equal `toFinset` if and only if they
coincide. -/]
lemma toFinset_inj {S : Type*} {X Y : FinPowerSemigroup S} :
    X.toFinset = Y.toFinset ↔ X = Y :=
  toFinset_injective.eq_iff

/-- `toFinset` maps `singleton a` to `{a}`. -/
@[to_additive (attr := simp, grind =)
/-- `toFinset` maps `singleton a` to `{a}`. -/]
lemma toFinset_singleton {S : Type*} (a : S) :
    (singleton a).toFinset = {a} := by
  rw [← Finset.coe_inj, coe_toFinset, coe_singleton, Finset.coe_singleton]

/-- `toFinset` maps `1 : FinPowerSemigroup M` to `{1}`. -/
@[to_additive (attr := simp, grind =)
/-- `toFinset` maps `0 : FinAddPowerSemigroup M` to `{0}`. -/]
lemma toFinset_one {M : Type*} [One M] :
    (1 : FinPowerSemigroup M).toFinset = {1} :=
  toFinset_singleton 1

/-- `toFinset` intertwines multiplication in `FinPowerSemigroup S` with pointwise `Finset`
multiplication. -/
@[to_additive
/-- `toFinset` intertwines addition in `FinAddPowerSemigroup S` with pointwise `Finset`
addition. -/]
lemma toFinset_mul {S : Type*} [Mul S] [DecidableEq S] (X Y : FinPowerSemigroup S) :
    (X * Y).toFinset = X.toFinset * Y.toFinset := by
  rw [← Finset.coe_inj, coe_toFinset, Finset.coe_mul, coe_toFinset, coe_toFinset, coe_mul]

/-- `toFinset` intertwines powers in `FinPowerSemigroup M` with pointwise `Finset` powers. -/
@[to_additive
/-- `toFinset` intertwines natural multiples in `FinAddPowerSemigroup M` with pointwise `Finset`
multiples. -/]
lemma toFinset_pow {M : Type*} [Monoid M] [DecidableEq M] (X : FinPowerSemigroup M) (n : ℕ) :
    (X ^ n).toFinset = X.toFinset ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, toFinset_one, Finset.singleton_one]
  | succ n ih => rw [pow_succ, pow_succ, toFinset_mul, ih]

/-- Construct an element of `FinPowerSemigroup S` from a non-empty `Finset S`. -/
@[to_additive /-- Construct an element of `FinAddPowerSemigroup S` from a non-empty `Finset S`. -/]
def ofFinset {S : Type*} (s : Finset S) (hs : s.Nonempty) : FinPowerSemigroup S :=
  ⟨(s : Set S), s.finite_toSet, Finset.coe_nonempty.mpr hs⟩

/-- Definitional unfolding of `FinPowerSemigroup.ofFinset`. -/
@[to_additive /-- Definitional unfolding of `FinAddPowerSemigroup.ofFinset`. -/]
lemma ofFinset_def {S : Type*} (s : Finset S) (hs : s.Nonempty) :
    ofFinset s hs = ⟨(s : Set S), s.finite_toSet, Finset.coe_nonempty.mpr hs⟩ := rfl

/-- The underlying set of `ofFinset s hs` is `(s : Set S)`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ofFinset s hs` is `(s : Set S)`. -/]
lemma coe_ofFinset {S : Type*} (s : Finset S) (hs : s.Nonempty) :
    (ofFinset s hs : Set S) = (s : Set S) := rfl

/-- Membership in `ofFinset s hs` coincides with membership in `s`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ofFinset s hs` coincides with membership in `s`. -/]
lemma mem_ofFinset {S : Type*} {s : Finset S} {hs : s.Nonempty} {x : S} :
    x ∈ ofFinset s hs ↔ x ∈ s :=
  Finset.mem_coe

/-- Two non-empty `Finset`s yield equal elements under `ofFinset` if and only if they are equal. -/
@[to_additive (attr := simp, grind =)
/-- Two non-empty `Finset`s yield equal elements under `ofFinset` if and only if they are
equal. -/]
lemma ofFinset_inj {S : Type*} {s t : Finset S} {hs : s.Nonempty} {ht : t.Nonempty} :
    ofFinset s hs = ofFinset t ht ↔ s = t := by
  rw [← SetLike.coe_set_eq, coe_ofFinset, coe_ofFinset, Finset.coe_inj]

/-- `toFinset` is a left inverse to `ofFinset`. -/
@[to_additive (attr := simp, grind =)
/-- `toFinset` is a left inverse to `ofFinset`. -/]
lemma toFinset_ofFinset {S : Type*} (s : Finset S) (hs : s.Nonempty) :
    (ofFinset s hs).toFinset = s := by
  rw [← Finset.coe_inj, coe_toFinset, coe_ofFinset]

/-- `ofFinset` is a left inverse to `toFinset`. -/
@[to_additive (attr := simp, grind =)
/-- `ofFinset` is a left inverse to `toFinset`. -/]
lemma ofFinset_toFinset {S : Type*} (X : FinPowerSemigroup S)
    (h : X.toFinset.Nonempty := X.toFinset_nonempty) :
    ofFinset X.toFinset h = X :=
  SetLike.coe_injective (coe_toFinset X)

/-- `ofFinset` sends `{a}` to `singleton a`. -/
@[to_additive (attr := simp, grind =)
/-- `ofFinset` sends `{a}` to `singleton a`. -/]
lemma ofFinset_singleton {S : Type*} (a : S) (ha : ({a} : Finset S).Nonempty) :
    ofFinset {a} ha = singleton a :=
  SetLike.coe_injective (Finset.coe_singleton a)

/-- `ofFinset` intertwines pointwise `Finset` multiplication with multiplication in
`FinPowerSemigroup S`. -/
@[to_additive
/-- `ofFinset` intertwines pointwise `Finset` addition with addition in
`FinAddPowerSemigroup S`. -/]
lemma ofFinset_mul {S : Type*} [Mul S] [DecidableEq S] {s t : Finset S}
    (hs : s.Nonempty) (ht : t.Nonempty) :
    ofFinset (s * t) (hs.mul ht) = ofFinset s hs * ofFinset t ht :=
  SetLike.coe_injective (Finset.coe_mul s t)

/-- The elementary two-element subset `{1, a}` in `FinPowerSemigroup M`. -/
@[to_additive /-- The elementary two-element subset `{0, a}` in `FinAddPowerSemigroup M`. -/]
def pair {M : Type*} [One M] (a : M) : FinPowerSemigroup M :=
  ⟨{1, a}, (Set.finite_singleton a).insert 1, Set.insert_nonempty 1 {a}⟩

/-- Definitional unfolding of `FinPowerSemigroup.pair`. -/
@[to_additive /-- Definitional unfolding of `FinAddPowerSemigroup.pair`. -/]
lemma pair_def {M : Type*} [One M] (a : M) :
    pair a = ⟨{1, a}, (Set.finite_singleton a).insert 1, Set.insert_nonempty 1 {a}⟩ := rfl

/-- The underlying set of `FinPowerSemigroup.pair a` is `{1, a}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `FinAddPowerSemigroup.pair a` is `{0, a}`. -/]
lemma coe_pair {M : Type*} [One M] (a : M) :
    (pair a : Set M) = {1, a} := rfl

/-- Membership in `FinPowerSemigroup.pair a` holds if and only if the element is `1` or `a`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `FinAddPowerSemigroup.pair a` holds if and only if the element is `0` or `a`. -/]
lemma mem_pair_iff {M : Type*} [One M] {a x : M} :
    x ∈ pair a ↔ x = 1 ∨ x = a :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- The elementary pair `{1, 1}` in `FinPowerSemigroup M` equals `1`. -/
@[to_additive (attr := simp, grind =)
/-- The elementary pair `{0, 0}` in `FinAddPowerSemigroup M` equals `0`. -/]
lemma pair_one {M : Type*} [One M] : pair (1 : M) = 1 :=
  SetLike.coe_injective (Set.pair_eq_singleton 1)

/-- The elementary pair `{1, a}` in `FinPowerSemigroup M` equals `1` if and only if `a = 1`. -/
@[to_additive (attr := simp, grind =)
/-- The elementary pair `{0, a}` in `FinAddPowerSemigroup M` equals `0` if and only if `a = 0`. -/]
lemma pair_eq_one_iff {M : Type*} [One M] {a : M} :
    pair a = 1 ↔ a = 1 := by
  simpa only [← SetLike.coe_set_eq, coe_pair, coe_one, ReducedFinPowerMonoid.coe_pair,
    ReducedFinPowerMonoid.coe_one] using (ReducedFinPowerMonoid.pair_eq_one_iff (a := a))

/-- Two elementary pairs `{1, a}` and `{1, b}` in `FinPowerSemigroup M` coincide if and only if
`a = b`. -/
@[to_additive (attr := simp, grind =)
/-- Two elementary pairs `{0, a}` and `{0, b}` in `FinAddPowerSemigroup M` coincide if and only if
`a = b`. -/]
lemma pair_inj {M : Type*} [One M] {a b : M} :
    pair a = pair b ↔ a = b := by
  simpa only [← SetLike.coe_set_eq, coe_pair, ReducedFinPowerMonoid.coe_pair] using
    (ReducedFinPowerMonoid.pair_inj (a := a) (b := b))

/-- `FinPowerSemigroup.pair` is injective. -/
@[to_additive /-- `FinAddPowerSemigroup.pair` is injective. -/]
lemma pair_injective {M : Type*} [One M] :
    Function.Injective (pair : M → FinPowerSemigroup M) :=
  fun _ _ ↦ pair_inj.mp

/-- `toFinset` sends `pair a` to `{1, a}`. -/
@[to_additive
/-- `toFinset` sends `pair a` to `{0, a}`. -/]
lemma toFinset_pair {M : Type*} [One M] [DecidableEq M] (a : M) :
    (pair a).toFinset = {1, a} := by
  rw [← Finset.coe_inj, coe_toFinset, coe_pair, Finset.coe_pair]

/-- Exact $n$-fold power formula for the elementary pair `{1, c}` in `FinPowerSemigroup M`:
`((pair c ^ n : FinPowerSemigroup M) : Set M) = {x : M | ∃ i ≤ n, x = c ^ i}`. -/
@[to_additive
/-- Exact $n$-fold sumset formula for the elementary pair `{0, c}` in `FinAddPowerSemigroup M`:
`((n • pair c : FinAddPowerSemigroup M) : Set M) = {x : M | ∃ i ≤ n, x = i • c}`. -/]
theorem coe_pow_pair {M : Type*} [Monoid M] (c : M) (n : ℕ) :
    ((pair c ^ n : FinPowerSemigroup M) : Set M) = {x : M | ∃ i ≤ n, x = c ^ i} := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    ext x
    rw [pow_succ, coe_mul, ih, coe_pair, Set.mem_mul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨i, hi, rfl⟩, z, hz, rfl⟩
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact ⟨i, Nat.le_succ_of_le hi, mul_one (c ^ i)⟩
      · rw [Set.mem_singleton_iff.mp hz', ← pow_succ]
        exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.of_le_succ hi with hin | rfl
      · exact ⟨c ^ i, ⟨i, hin, rfl⟩, 1, Set.mem_insert 1 {c}, mul_one (c ^ i)⟩
      · exact ⟨c ^ n, ⟨n, le_rfl, rfl⟩, c, Set.mem_insert_of_mem 1 (Set.mem_singleton c),
          (pow_succ c n).symm⟩

/-- Membership criterion for `pair c ^ n` in `FinPowerSemigroup M`. -/
@[to_additive (attr := simp, grind =)
/-- Membership criterion for `n • pair c` in `FinAddPowerSemigroup M`. -/]
lemma mem_pow_pair_iff {M : Type*} [Monoid M] {c x : M} {n : ℕ} :
    x ∈ pair c ^ n ↔ ∃ i ≤ n, x = c ^ i := by
  change x ∈ ((pair c ^ n : FinPowerSemigroup M) : Set M) ↔ _
  rw [coe_pow_pair, Set.mem_ofPred_eq]

end FinPowerSemigroup

end FinsetBridgeAndPairs

/-! ### Extremal Homomorphisms (`minAddHom`, `maxAddHom`) and Shift Decomposition -/

section ExtremalHomAndShift

namespace FinAddPowerSemigroup

section OrderedAddCommMonoid

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]

/-- The minimum-element additive monoid homomorphism `FinAddPowerSemigroup M →+ M` sending each
finite non-empty subset `X` to `min X`. -/
noncomputable def minAddHom : FinAddPowerSemigroup M →+ M where
  toFun X := X.toFinset.min' X.toFinset_nonempty
  map_zero' := by simp [toFinset_zero]
  map_add' X Y := by
    apply le_antisymm
    · refine Finset.min'_le _ _ (mem_toFinset.mpr (mem_add.mpr ?_))
      exact ⟨X.toFinset.min' X.toFinset_nonempty,
        mem_toFinset.mp (Finset.min'_mem _ _),
        Y.toFinset.min' Y.toFinset_nonempty,
        mem_toFinset.mp (Finset.min'_mem _ _), rfl⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp
        (mem_toFinset.mp (Finset.min'_mem (X + Y).toFinset (X + Y).toFinset_nonempty))
      rw [← hxy]
      exact add_le_add (Finset.min'_le _ x (mem_toFinset.mpr hx))
        (Finset.min'_le _ y (mem_toFinset.mpr hy))

/-- The maximum-element additive monoid homomorphism `FinAddPowerSemigroup M →+ M` sending each
finite non-empty subset `X` to `max X`. -/
noncomputable def maxAddHom : FinAddPowerSemigroup M →+ M where
  toFun X := X.toFinset.max' X.toFinset_nonempty
  map_zero' := by simp [toFinset_zero]
  map_add' X Y := by
    apply le_antisymm
    · obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp
        (mem_toFinset.mp (Finset.max'_mem (X + Y).toFinset (X + Y).toFinset_nonempty))
      rw [← hxy]
      exact add_le_add (Finset.le_max' _ x (mem_toFinset.mpr hx))
        (Finset.le_max' _ y (mem_toFinset.mpr hy))
    · refine Finset.le_max' _ _ (mem_toFinset.mpr (mem_add.mpr ?_))
      exact ⟨X.toFinset.max' X.toFinset_nonempty,
        mem_toFinset.mp (Finset.max'_mem _ _),
        Y.toFinset.max' Y.toFinset_nonempty,
        mem_toFinset.mp (Finset.max'_mem _ _), rfl⟩

/-- Definitional evaluation of `minAddHom` via `Finset.min'`. -/
lemma minAddHom_def (X : FinAddPowerSemigroup M) :
    minAddHom X = X.toFinset.min' X.toFinset_nonempty := rfl

/-- Definitional evaluation of `maxAddHom` via `Finset.max'`. -/
lemma maxAddHom_def (X : FinAddPowerSemigroup M) :
    maxAddHom X = X.toFinset.max' X.toFinset_nonempty := rfl

/-- For every `X : FinAddPowerSemigroup M`, `minAddHom X` belongs to `X`. -/
lemma minAddHom_mem (X : FinAddPowerSemigroup M) : minAddHom X ∈ X :=
  mem_toFinset.mp (Finset.min'_mem X.toFinset X.toFinset_nonempty)

/-- For every `X : FinAddPowerSemigroup M`, `maxAddHom X` belongs to `X`. -/
lemma maxAddHom_mem (X : FinAddPowerSemigroup M) : maxAddHom X ∈ X :=
  mem_toFinset.mp (Finset.max'_mem X.toFinset X.toFinset_nonempty)

/-- `minAddHom X` is a lower bound for every element of `X`. -/
lemma minAddHom_le {X : FinAddPowerSemigroup M} {x : M} (hx : x ∈ X) :
    minAddHom X ≤ x :=
  Finset.min'_le X.toFinset x (mem_toFinset.mpr hx)

/-- `maxAddHom X` is an upper bound for every element of `X`. -/
lemma le_maxAddHom {X : FinAddPowerSemigroup M} {x : M} (hx : x ∈ X) :
    x ≤ maxAddHom X :=
  Finset.le_max' X.toFinset x (mem_toFinset.mpr hx)

/-- For every `X : FinAddPowerSemigroup M`, `minAddHom X ≤ maxAddHom X`. -/
lemma minAddHom_le_maxAddHom (X : FinAddPowerSemigroup M) :
    minAddHom X ≤ maxAddHom X :=
  minAddHom_le (maxAddHom_mem X)

/-- `minAddHom` evaluates to `a` on `singleton a`. -/
@[simp, grind =]
lemma minAddHom_singleton (a : M) : minAddHom (singleton a) = a := by
  simp [minAddHom_def, toFinset_singleton]

/-- `maxAddHom` evaluates to `a` on `singleton a`. -/
@[simp, grind =]
lemma maxAddHom_singleton (a : M) : maxAddHom (singleton a) = a := by
  simp [maxAddHom_def, toFinset_singleton]

/-- For `0 ≤ c`, `minAddHom` of the elementary pair `{0, c}` equals `0`. -/
@[simp]
lemma minAddHom_pair_of_nonneg {c : M} (hc : 0 ≤ c) : minAddHom (pair c) = 0 := by
  apply le_antisymm (minAddHom_le (mem_pair_iff.mpr (Or.inl rfl)))
  rcases mem_pair_iff.mp (minAddHom_mem (pair c)) with h0 | hc'
  · exact h0.symm.le
  · rw [hc']; exact hc

/-- For `0 ≤ c`, `maxAddHom` of the elementary pair `{0, c}` equals `c`. -/
@[simp]
lemma maxAddHom_pair_of_nonneg {c : M} (hc : 0 ≤ c) : maxAddHom (pair c) = c := by
  refine le_antisymm ?_ (le_maxAddHom (mem_pair_iff.mpr (Or.inr rfl)))
  rcases mem_pair_iff.mp (maxAddHom_mem (pair c)) with h0 | hc'
  · rw [h0]; exact hc
  · exact hc'.le

/-- An element `X : FinAddPowerSemigroup M` has `minAddHom X = maxAddHom X` if and only if
`X = singleton (minAddHom X)`. -/
lemma minAddHom_eq_maxAddHom_iff {X : FinAddPowerSemigroup M} :
    minAddHom X = maxAddHom X ↔ X = singleton (minAddHom X) := by
  constructor
  · intro h
    ext x
    rw [mem_singleton_iff]
    exact ⟨fun hx ↦ le_antisymm (h ▸ le_maxAddHom hx) (minAddHom_le hx),
      fun hx ↦ hx ▸ minAddHom_mem X⟩
  · intro h
    conv_rhs => rw [h, maxAddHom_singleton]

end OrderedAddCommMonoid

section NatShift

/-- Canonical shift normalization on `FinAddPowerSemigroup ℕ`, translating `X` left by `minAddHom X`
to `{x - minAddHom X | x ∈ X}`. -/
noncomputable def shiftZero (X : FinAddPowerSemigroup ℕ) : FinAddPowerSemigroup ℕ :=
  ⟨(· - minAddHom X) '' (X : Set ℕ), X.coe_finite.image _, X.coe_nonempty.image _⟩

/-- Definitional unfolding of `FinAddPowerSemigroup.shiftZero`. -/
lemma shiftZero_def (X : FinAddPowerSemigroup ℕ) :
    shiftZero X =
      ⟨(· - minAddHom X) '' (X : Set ℕ), X.coe_finite.image _, X.coe_nonempty.image _⟩ := rfl

/-- The underlying set of `shiftZero X` is `(· - minAddHom X) '' (X : Set ℕ)`. -/
@[simp, grind =]
lemma coe_shiftZero (X : FinAddPowerSemigroup ℕ) :
    (shiftZero X : Set ℕ) = (· - minAddHom X) '' (X : Set ℕ) := rfl

/-- Membership in `shiftZero X` as an image under `(· - minAddHom X)`. -/
@[simp, grind =]
lemma mem_shiftZero {X : FinAddPowerSemigroup ℕ} {y : ℕ} :
    y ∈ shiftZero X ↔ ∃ x ∈ X, x - minAddHom X = y :=
  Set.mem_image _ _ _

/-- An element `y : ℕ` belongs to `shiftZero X` if and only if `y + minAddHom X ∈ X`. -/
lemma mem_shiftZero_iff_add_mem {X : FinAddPowerSemigroup ℕ} {y : ℕ} :
    y ∈ shiftZero X ↔ y + minAddHom X ∈ X := by
  rw [mem_shiftZero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Nat.sub_add_cancel (minAddHom_le hx)]
  · intro hy
    exact ⟨y + minAddHom X, hy, Nat.add_sub_cancel y (minAddHom X)⟩

/-- `0` belongs to `shiftZero X` for every `X : FinAddPowerSemigroup ℕ`. -/
lemma zero_mem_shiftZero (X : FinAddPowerSemigroup ℕ) : (0 : ℕ) ∈ shiftZero X := by
  rw [mem_shiftZero_iff_add_mem, zero_add]
  exact minAddHom_mem X

/-- Every shift normalization `shiftZero X` has minimum `0`. -/
@[simp, grind =]
lemma minAddHom_shiftZero (X : FinAddPowerSemigroup ℕ) :
    minAddHom (shiftZero X) = 0 :=
  Nat.eq_zero_of_le_zero (minAddHom_le (zero_mem_shiftZero X))

/-- Canonical translation decomposition `X = singleton (minAddHom X) + shiftZero X` in
`FinAddPowerSemigroup ℕ`. -/
theorem eq_singleton_minAddHom_add_shiftZero (X : FinAddPowerSemigroup ℕ) :
    X = singleton (minAddHom X) + shiftZero X := by
  ext z
  simp only [mem_add, mem_singleton_iff, exists_eq_left, mem_shiftZero_iff_add_mem]
  constructor
  · intro hz
    have hle := minAddHom_le hz
    refine ⟨z - minAddHom X, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel hle]
    · omega
  · rintro ⟨y, hy, rfl⟩
    rwa [add_comm]

/-- `maxAddHom` of `shiftZero X` equals `maxAddHom X - minAddHom X`. -/
@[simp]
lemma maxAddHom_shiftZero (X : FinAddPowerSemigroup ℕ) :
    maxAddHom (shiftZero X) = maxAddHom X - minAddHom X := by
  have h := congrArg maxAddHom (eq_singleton_minAddHom_add_shiftZero X)
  rw [map_add, maxAddHom_singleton] at h
  omega

/-- Shift normalization sends every singleton `{a}` in `FinAddPowerSemigroup ℕ` to `{0}`. -/
@[simp, grind =]
lemma shiftZero_singleton (a : ℕ) : shiftZero (singleton a) = 0 := by
  ext y
  rw [mem_shiftZero_iff_add_mem, minAddHom_singleton, mem_singleton_iff, mem_zero_iff]
  omega

/-- On `FinAddPowerSemigroup ℕ`, `maxAddHom X = 0` if and only if `X = 0`. -/
@[simp, grind =]
lemma maxAddHom_eq_zero_iff {X : FinAddPowerSemigroup ℕ} :
    maxAddHom X = 0 ↔ X = 0 := by
  refine ⟨fun h0 ↦ ext fun x ↦ ?_, fun h ↦ h ▸ map_zero maxAddHom⟩
  rw [mem_zero_iff]
  exact ⟨fun hx ↦ Nat.eq_zero_of_le_zero (h0 ▸ le_maxAddHom hx),
    fun hx ↦ hx.symm ▸ h0 ▸ maxAddHom_mem X⟩

/-- On `FinAddPowerSemigroup ℕ`, `1 ≤ maxAddHom X` if and only if `X ≠ 0`. -/
lemma one_le_maxAddHom_iff_ne_zero {X : FinAddPowerSemigroup ℕ} :
    1 ≤ maxAddHom X ↔ X ≠ 0 := by
  rw [ne_eq, ← maxAddHom_eq_zero_iff]
  omega

end NatShift

end FinAddPowerSemigroup

end ExtremalHomAndShift

/-! ### Pointedness, Bounded Factorization, Atomicity, and Benchmark Witnesses -/

section FactorizationAndWitnesses

namespace FinPowerSemigroup

/-- If `M` is a monoid with trivial unit group `Mˣ`, then `FinPowerSemigroup M` also has trivial
unit group `(FinPowerSemigroup M)ˣ`. -/
@[to_additive
/-- If `M` is an additive monoid with trivial additive unit group `AddUnits M`, then
`FinAddPowerSemigroup M` is pointed (`Subsingleton (AddUnits (FinAddPowerSemigroup M))`). -/]
instance instSubsingletonUnits {M : Type*} [Monoid M] [Subsingleton Mˣ] :
    Subsingleton (FinPowerSemigroup M)ˣ := by
  refine ⟨fun U V ↦ ?_⟩
  suffices hU : ∀ W : (FinPowerSemigroup M)ˣ, (W : FinPowerSemigroup M) = 1 by
    exact Units.ext ((hU U).trans (hU V).symm)
  intro W
  obtain ⟨y, hy⟩ := (↑W⁻¹ : FinPowerSemigroup M).coe_nonempty
  ext x
  rw [mem_one_iff]
  constructor
  · intro hx
    have hxy : x * y = 1 := by
      have hmem : x * y ∈ (W : FinPowerSemigroup M) * (↑W⁻¹ : FinPowerSemigroup M) :=
        mem_mul.mpr ⟨x, hx, y, hy, rfl⟩
      rw [Units.mul_inv, mem_one_iff] at hmem
      exact hmem
    have hyx : y * x = 1 := by
      have hmem : y * x ∈ (↑W⁻¹ : FinPowerSemigroup M) * (W : FinPowerSemigroup M) :=
        mem_mul.mpr ⟨y, hy, x, hx, rfl⟩
      rw [Units.inv_mul, mem_one_iff] at hmem
      exact hmem
    let u : Mˣ := ⟨x, y, hxy, hyx⟩
    exact congrArg Units.val (Subsingleton.elim u 1)
  · rintro rfl
    obtain ⟨x₀, hx₀⟩ := (W : FinPowerSemigroup M).coe_nonempty
    have hx₀y : x₀ * y = 1 := by
      have hmem : x₀ * y ∈ (W : FinPowerSemigroup M) * (↑W⁻¹ : FinPowerSemigroup M) :=
        mem_mul.mpr ⟨x₀, hx₀, y, hy, rfl⟩
      rw [Units.mul_inv, mem_one_iff] at hmem
      exact hmem
    have hyx₀ : y * x₀ = 1 := by
      have hmem : y * x₀ ∈ (↑W⁻¹ : FinPowerSemigroup M) * (W : FinPowerSemigroup M) :=
        mem_mul.mpr ⟨y, hy, x₀, hx₀, rfl⟩
      rw [Units.inv_mul, mem_one_iff] at hmem
      exact hmem
    let u₀ : Mˣ := ⟨x₀, y, hx₀y, hyx₀⟩
    have hx₀_eq : x₀ = 1 := congrArg Units.val (Subsingleton.elim u₀ 1)
    exact hx₀_eq ▸ hx₀

end FinPowerSemigroup

namespace FinAddPowerSemigroup

private noncomputable def maxRealWeight : FinAddPowerSemigroup ℕ →+ ℝ :=
  (Nat.castAddMonoidHom ℝ).comp maxAddHom

private lemma maxRealWeight_apply (X : FinAddPowerSemigroup ℕ) :
    maxRealWeight X = ((maxAddHom X : ℕ) : ℝ) := rfl

private lemma one_le_maxRealWeight {X : FinAddPowerSemigroup ℕ} (hX : X ≠ 0) :
    (1 : ℝ) ≤ maxRealWeight X := by
  rw [maxRealWeight_apply]
  exact Nat.one_le_cast.mpr (one_le_maxAddHom_iff_ne_zero.mpr hX)

/-- `FinAddPowerSemigroup ℕ` admits a strictly positive integral grading via `maxAddHom`. -/
instance instHasPositiveGradingNat :
    AddCommMonoid.HasPositiveGrading (FinAddPowerSemigroup ℕ) :=
  ⟨⟨(Nat.castAddMonoidHom ℤ).comp maxAddHom, fun _ hX ↦
    Nat.cast_pos.mpr (one_le_maxAddHom_iff_ne_zero.mpr hX)⟩⟩

/-- Every formal atomic factorization of `X : FinAddPowerSemigroup ℕ` has length at most
`maxAddHom X`. -/
theorem addFactorizationLength_le_maxAddHom {X : FinAddPowerSemigroup ℕ}
    {z : PaperLib.AddCommMonoid.AddFactorization (FinAddPowerSemigroup ℕ)}
    (hz : z ∈ PaperLib.AddCommMonoid.addFactorizationsOf X) :
    PaperLib.AddCommMonoid.addFactorizationLength (FinAddPowerSemigroup ℕ) z ≤ maxAddHom X := by
  have h := AddCommMonoid.addFactorizationLength_mul_le_of_weight maxRealWeight
    (fun _ hY ↦ one_le_maxRealWeight hY) hz
  rw [mul_one, maxRealWeight_apply] at h
  exact Nat.cast_le.mp h

/-- `FinAddPowerSemigroup ℕ` is a bounded factorization additive monoid. -/
instance instIsBoundedFactorizationAddMonoidNat :
    PaperLib.IsBoundedFactorizationAddMonoid (FinAddPowerSemigroup ℕ) :=
  AddCommMonoid.isBoundedFactorizationAddMonoid_of_weight maxRealWeight zero_lt_one
    fun _ hX ↦ one_le_maxRealWeight hX

/-- `FinAddPowerSemigroup ℕ` satisfies the ascending chain condition on principal ideals. -/
theorem isACCPAddMonoid_nat : PaperLib.IsACCPAddMonoid (FinAddPowerSemigroup ℕ) :=
  inferInstance

/-- `FinAddPowerSemigroup ℕ` is an atomic additive monoid. -/
theorem isAtomicAddMonoid_nat : PaperLib.IsAtomicAddMonoid (FinAddPowerSemigroup ℕ) :=
  inferInstance

/-- Every additive submonoid `S` of `FinAddPowerSemigroup ℕ` is a bounded factorization monoid
(and hence satisfies `PaperLib.IsACCPAddMonoid S` and `PaperLib.IsAtomicAddMonoid S`). -/
instance instIsBoundedFactorizationAddMonoidSubmonoidNat
    (S : AddSubmonoid (FinAddPowerSemigroup ℕ)) :
    PaperLib.IsBoundedFactorizationAddMonoid S :=
  AddCommMonoid.isBoundedFactorizationAddMonoid_of_weight (maxRealWeight.comp S.subtype)
    zero_lt_one fun _ hx ↦ one_le_maxRealWeight (Subtype.coe_ne_coe.mpr hx)

private lemma finite_addIrreducible_of_fg {M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] [AddMonoid.FG M] :
    {a : M | AddIrreducible a}.Finite := by
  obtain ⟨G, hG⟩ := AddMonoid.exists_of_isAddFG M
  refine G.finite_toSet.subset fun a ha ↦ ?_
  have hmem : a ∈ AddSubmonoid.closure (G : Set M) := hG ▸ AddSubmonoid.mem_top a
  induction hmem using AddSubmonoid.closure_induction with
  | mem g hg => exact hg
  | zero => exact False.elim (not_addIrreducible_zero ha)
  | add u v _ _ ihu ihv =>
    rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp ha).2 u v rfl
      with rfl | rfl
    · rw [zero_add] at ha ⊢
      exact ihv ha
    · rw [add_zero] at ha ⊢
      exact ihu ha

/-- Every finitely generated additive submonoid `S` of `FinAddPowerSemigroup ℕ` is a finite
factorization monoid. -/
instance instIsFiniteFactorizationAddMonoidSubmonoidNat
    (S : AddSubmonoid (FinAddPowerSemigroup ℕ)) [AddMonoid.FG S] :
    PaperLib.IsFiniteFactorizationAddMonoid S :=
  AddCommMonoid.isFiniteFactorizationAddMonoid_of_weight (maxRealWeight.comp S.subtype)
    zero_lt_one (fun _ hx ↦ one_le_maxRealWeight (Subtype.coe_ne_coe.mpr hx))
    fun _ ↦ finite_addIrreducible_of_fg.subset fun _ h ↦ h.1

/-- Explicit witness refuting additive cancellation in `FinAddPowerSemigroup ℕ`:
`{1, 3} + {1, 2, 3} = {1, 2, 3} + {1, 2, 3}` while `{1, 3} ≠ {1, 2, 3}`. -/
theorem ofFinset_one_three_add_one_two_three :
    ofFinset ({1, 3} : Finset ℕ) (by simp) +
        ofFinset ({1, 2, 3} : Finset ℕ) (by simp) =
      ofFinset ({1, 2, 3} : Finset ℕ) (by simp) +
        ofFinset ({1, 2, 3} : Finset ℕ) (by simp) ∧
    ofFinset ({1, 3} : Finset ℕ) (by simp) ≠
      ofFinset ({1, 2, 3} : Finset ℕ) (by simp) := by
  refine ⟨toFinset_injective ?_, by rw [ne_eq, ofFinset_inj]; decide⟩
  rw [toFinset_add, toFinset_add, toFinset_ofFinset, toFinset_ofFinset]; decide

/-- `FinAddPowerSemigroup ℕ` is not additively cancellative. -/
theorem not_isCancelAdd_nat : ¬ IsCancelAdd (FinAddPowerSemigroup ℕ) := fun h ↦ by
  let _ := h
  obtain ⟨heq, hne⟩ := ofFinset_one_three_add_one_two_three
  exact hne (add_right_cancel heq)

/-- Explicit witness refuting torsion-free scalar division in `FinAddPowerSemigroup ℕ`:
`2 • {1, 2, 4, 5} = 2 • {1, 2, 3, 4, 5}` while `{1, 2, 4, 5} ≠ {1, 2, 3, 4, 5}`. -/
theorem two_nsmul_ofFinset_one_two_four_five :
    (2 : ℕ) • ofFinset ({1, 2, 4, 5} : Finset ℕ) (by simp) =
      (2 : ℕ) • ofFinset ({1, 2, 3, 4, 5} : Finset ℕ) (by simp) ∧
    ofFinset ({1, 2, 4, 5} : Finset ℕ) (by simp) ≠
      ofFinset ({1, 2, 3, 4, 5} : Finset ℕ) (by simp) := by
  refine ⟨toFinset_injective ?_, by rw [ne_eq, ofFinset_inj]; decide⟩
  rw [two_nsmul, two_nsmul, toFinset_add, toFinset_add, toFinset_ofFinset, toFinset_ofFinset]
  decide

/-- `FinAddPowerSemigroup ℕ` fails `HasUniqueDiv` (`2`-torsion in natural multiples). -/
theorem not_hasUniqueDiv_nat : ¬ HasUniqueDiv (FinAddPowerSemigroup ℕ) := fun h ↦ by
  let _ := h
  obtain ⟨heq, hne⟩ := two_nsmul_ofFinset_one_two_four_five
  exact hne (nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) heq)

/-- `FinAddPowerSemigroup ℕ` is not an affine additive monoid. -/
theorem not_isAffineAddMonoid_nat : ¬ IsAffineAddMonoid (FinAddPowerSemigroup ℕ) := fun h ↦ by
  let _ := h; exact not_isCancelAdd_nat inferInstance

end FinAddPowerSemigroup

end FactorizationAndWitnesses
