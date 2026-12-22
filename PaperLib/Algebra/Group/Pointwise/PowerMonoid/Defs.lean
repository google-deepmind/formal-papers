module

public import Mathlib.Algebra.Group.Pointwise.Set.Finite

import Mathlib.Data.Fintype.Powerset

/-!
# Large and Finitary Power Semigroups and Reduced Power Monoid Carriers

This module defines the large multiplicative and additive power semigroups (`PowerSemigroup`,
`AddPowerSemigroup`) of non-empty subsets of a carrier, their finitary counterparts
(`FinPowerSemigroup`, `FinAddPowerSemigroup`) of finite non-empty subsets, the reduced power
monoid carriers (`ReducedPowerMonoid`, `ReducedAddPowerMonoid`) of subsets containing the
identity element, and the reduced finitary power monoid carriers (`ReducedFinPowerMonoid`,
`ReducedFinAddPowerMonoid`) of finite subsets containing the identity element, together with
their order, finiteness, and basic algebraic instances.

## Main declarations

- `PowerSemigroup`, `AddPowerSemigroup`: the large multiplicative and additive power semigroups
  of non-empty subsets under pointwise operations.
- `FinPowerSemigroup`, `FinAddPowerSemigroup`: the finitary multiplicative and additive power
  semigroups of finite non-empty subsets under pointwise operations, with canonical equivalences
  `FinPowerSemigroup.equivPowerSemigroup` and `FinAddPowerSemigroup.equivAddPowerSemigroup` on
  finite carriers.
- `ReducedPowerMonoid`, `ReducedAddPowerMonoid`: the reduced multiplicative and additive power
  monoids of subsets containing the identity element under pointwise operations.
- `ReducedFinPowerMonoid`, `ReducedFinAddPowerMonoid`: the reduced finitary multiplicative and
  additive power monoids of finite subsets containing the identity element, with injective
  homomorphisms `ReducedFinPowerMonoid.toReducedPowerMonoid` and
  `ReducedFinAddPowerMonoid.toReducedAddPowerMonoid`, and canonical equivalences
  `ReducedFinPowerMonoid.equivReducedPowerMonoid` and
  `ReducedFinAddPowerMonoid.equivReducedAddPowerMonoid` on finite carriers.

## References

* Laura Cossu, *Some applications of a new approach to factorization*, arXiv:2312.08145 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section PowerSemigroup

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- The large multiplicative power magma $\mathcal{P}(S)$ of a type $S$, consisting of all
non-empty subsets of $S$ (forming a semigroup under pointwise multiplication when $S$ is a
semigroup). -/
@[to_additive AddPowerSemigroup
/-- The large additive power magma $\mathcal{P}(S)$ of a type $S$, consisting of all non-empty
subsets of $S$ (forming an additive semigroup under pointwise addition when $S$ is an additive
semigroup). -/]
def PowerSemigroup (S : Type*) : Type _ :=
  {X : Set S // X.Nonempty}

namespace PowerSemigroup

/-- Definitional unfolding of `PowerSemigroup`. -/
@[to_additive addPowerSemigroup_def /-- Definitional unfolding of `AddPowerSemigroup`. -/]
lemma powerSemigroup_def (S : Type*) : PowerSemigroup S = {X : Set S // X.Nonempty} := rfl

variable {S : Type*}

/-- `SetLike` instance identifying each element of `PowerSemigroup` with its underlying
non-empty subset of $S$. -/
@[to_additive
/-- `SetLike` instance identifying each element of `AddPowerSemigroup` with its underlying
non-empty subset of $S$. -/]
instance instSetLike : SetLike (PowerSemigroup S) S :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Partial order on `PowerSemigroup` by subset inclusion. -/
@[to_additive /-- Partial order on `AddPowerSemigroup` by subset inclusion. -/]
instance instPartialOrder : PartialOrder (PowerSemigroup S) :=
  .ofSetLike (PowerSemigroup S)

/-- Two elements of `PowerSemigroup S` are equal if they have the same members. -/
@[to_additive (attr := ext)
/-- Two elements of `AddPowerSemigroup S` are equal if they have the same members. -/]
lemma ext {X Y : PowerSemigroup S} (h : ∀ x : S, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

/-- The underlying subset of any element of `PowerSemigroup S` is non-empty. -/
@[to_additive /-- The underlying subset of any element of `AddPowerSemigroup S` is non-empty. -/]
lemma coe_nonempty (X : PowerSemigroup S) : (X : Set S).Nonempty :=
  X.property

/-- The singleton subset $\{a\}$ as an element of `PowerSemigroup`. -/
@[to_additive /-- The singleton subset $\{a\}$ as an element of `AddPowerSemigroup`. -/]
def singleton (a : S) : PowerSemigroup S :=
  ⟨{a}, Set.singleton_nonempty a⟩

/-- Definitional unfolding of `PowerSemigroup.singleton`. -/
@[to_additive /-- Definitional unfolding of `AddPowerSemigroup.singleton`. -/]
lemma singleton_def (a : S) : singleton a = ⟨({a} : Set S), Set.singleton_nonempty a⟩ := rfl

/-- The underlying set of `PowerSemigroup.singleton a` is `{a}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `AddPowerSemigroup.singleton a` is `{a}`. -/]
lemma coe_singleton (a : S) : (singleton a : Set S) = {a} := rfl

/-- Membership in `PowerSemigroup.singleton a` holds if and only if the element equals `a`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `AddPowerSemigroup.singleton a` holds if and only if the element equals `a`. -/]
lemma mem_singleton_iff {a x : S} : x ∈ singleton a ↔ x = a :=
  Set.mem_singleton_iff

/-- Two singletons in `PowerSemigroup S` coincide if and only if their elements coincide. -/
@[to_additive (attr := simp, grind =)
/-- Two singletons in `AddPowerSemigroup S` coincide if and only if their elements coincide. -/]
lemma singleton_inj {a b : S} : singleton a = singleton b ↔ a = b := by
  simp only [← SetLike.coe_set_eq, coe_singleton, Set.singleton_eq_singleton_iff]

/-- The singleton map `PowerSemigroup.singleton` is injective. -/
@[to_additive /-- The singleton map `AddPowerSemigroup.singleton` is injective. -/]
lemma singleton_injective : Function.Injective (singleton : S → PowerSemigroup S) :=
  fun _ _ ↦ singleton_inj.mp

/-- If $S$ is non-empty, then `PowerSemigroup` is non-empty. -/
@[to_additive /-- If $S$ is non-empty, then `AddPowerSemigroup` is non-empty. -/]
instance instNonempty [Nonempty S] : Nonempty (PowerSemigroup S) :=
  Nonempty.map singleton ‹Nonempty S›

/-- If $S$ is finite, then `PowerSemigroup` is finite. -/
@[to_additive /-- If $S$ is finite, then `AddPowerSemigroup` is finite. -/]
instance instFinite [Finite S] : Finite (PowerSemigroup S) :=
  Subtype.finite

/-- Classical decidable equality on `PowerSemigroup`. -/
@[to_additive /-- Classical decidable equality on `AddPowerSemigroup`. -/]
noncomputable instance instDecidableEq : DecidableEq (PowerSemigroup S) :=
  Classical.decEq _

/-- `Fintype` structure on `PowerSemigroup` when $S$ is a `Fintype`. -/
@[to_additive /-- `Fintype` structure on `AddPowerSemigroup` when $S$ is a `Fintype`. -/]
noncomputable instance instFintype [Fintype S] : Fintype (PowerSemigroup S) :=
  Fintype.ofFinite (PowerSemigroup S)

/-- If $S$ has at least two distinct elements, then `PowerSemigroup` is nontrivial. -/
@[to_additive
/-- If $S$ has at least two distinct elements, then `AddPowerSemigroup` is nontrivial. -/]
instance instNontrivial [Nontrivial S] : Nontrivial (PowerSemigroup S) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  exact ⟨⟨singleton a, singleton b, fun h ↦ hab (singleton_inj.mp h)⟩⟩

end PowerSemigroup

end PowerSemigroup

section PowerSemigroupAlgebra

open scoped Pointwise

namespace PowerSemigroup

/-- Pointwise set multiplication on `PowerSemigroup` when $S$ carries a multiplication. -/
@[to_additive
/-- Pointwise set addition on `AddPowerSemigroup` when $S$ carries an addition. -/]
instance instMul {S : Type*} [Mul S] : Mul (PowerSemigroup S) where
  mul X Y := ⟨(X : Set S) * (Y : Set S), X.coe_nonempty.mul Y.coe_nonempty⟩

/-- The underlying set of a product in `PowerSemigroup S` is the pointwise product of sets. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of a sum in `AddPowerSemigroup S` is the pointwise sum of sets. -/]
lemma coe_mul {S : Type*} [Mul S] (X Y : PowerSemigroup S) :
    ((X * Y : PowerSemigroup S) : Set S) = (X : Set S) * (Y : Set S) := rfl

/-- Membership in a pointwise product `X * Y` in `PowerSemigroup S`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in a pointwise sum `X + Y` in `AddPowerSemigroup S`. -/]
lemma mem_mul {S : Type*} [Mul S] {X Y : PowerSemigroup S} {z : S} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z :=
  Set.mem_mul

/-- Multiplying two singletons in `PowerSemigroup S` yields the singleton of their product. -/
@[to_additive (attr := simp, grind =)
/-- Adding two singletons in `AddPowerSemigroup S` yields the singleton of their sum. -/]
lemma singleton_mul_singleton {S : Type*} [Mul S] (a b : S) :
    singleton a * singleton b = singleton (a * b) :=
  SetLike.coe_injective Set.singleton_mul_singleton

/-- `PowerSemigroup` is a semigroup when $S$ is a semigroup. -/
@[to_additive /-- `AddPowerSemigroup` is an additive semigroup when $S$ is one. -/]
instance instSemigroup {S : Type*} [Semigroup S] : Semigroup (PowerSemigroup S) where
  mul_assoc X Y Z := SetLike.coe_injective (mul_assoc (X : Set S) Y Z)

/-- `PowerSemigroup` is a commutative semigroup when $S$ is a commutative semigroup. -/
@[to_additive
/-- `AddPowerSemigroup` is a commutative additive semigroup when $S$ is one. -/]
instance instCommSemigroup {S : Type*} [CommSemigroup S] : CommSemigroup (PowerSemigroup S) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set S) Y)

end PowerSemigroup

end PowerSemigroupAlgebra

section FinPowerSemigroup

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- The finitary multiplicative power magma $\mathcal{P}_{\mathrm{fin}}(S)$ of a type $S$,
consisting of all finite non-empty subsets of $S$. -/
@[to_additive FinAddPowerSemigroup
/-- The finitary additive power magma $\mathcal{P}_{\mathrm{fin}}(S)$ of a type $S$, consisting of
all finite non-empty subsets of $S$. -/]
def FinPowerSemigroup (S : Type*) : Type _ :=
  {X : Set S // X.Finite ∧ X.Nonempty}

namespace FinPowerSemigroup

/-- Definitional unfolding of `FinPowerSemigroup`. -/
@[to_additive finAddPowerSemigroup_def /-- Definitional unfolding of `FinAddPowerSemigroup`. -/]
lemma finPowerSemigroup_def (S : Type*) :
    FinPowerSemigroup S = {X : Set S // X.Finite ∧ X.Nonempty} := rfl

variable {S : Type*}

/-- `SetLike` instance identifying each element of `FinPowerSemigroup` with its underlying
finite non-empty subset of $S$. -/
@[to_additive
/-- `SetLike` instance identifying each element of `FinAddPowerSemigroup` with its underlying
finite non-empty subset of $S$. -/]
instance instSetLike : SetLike (FinPowerSemigroup S) S :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Partial order on `FinPowerSemigroup` by subset inclusion. -/
@[to_additive /-- Partial order on `FinAddPowerSemigroup` by subset inclusion. -/]
instance instPartialOrder : PartialOrder (FinPowerSemigroup S) :=
  .ofSetLike (FinPowerSemigroup S)

/-- Two elements of `FinPowerSemigroup S` are equal if they have the same members. -/
@[to_additive (attr := ext)
/-- Two elements of `FinAddPowerSemigroup S` are equal if they have the same members. -/]
lemma ext {X Y : FinPowerSemigroup S} (h : ∀ x : S, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

/-- The underlying subset of any element of `FinPowerSemigroup S` is finite. -/
@[to_additive /-- The underlying subset of any element of `FinAddPowerSemigroup S` is finite. -/]
lemma coe_finite (X : FinPowerSemigroup S) : (X : Set S).Finite :=
  X.property.1

/-- The underlying subset of any element of `FinPowerSemigroup S` is non-empty. -/
@[to_additive
/-- The underlying subset of any element of `FinAddPowerSemigroup S` is non-empty. -/]
lemma coe_nonempty (X : FinPowerSemigroup S) : (X : Set S).Nonempty :=
  X.property.2

/-- The singleton subset $\{a\}$ as an element of `FinPowerSemigroup`. -/
@[to_additive /-- The singleton subset $\{a\}$ as an element of `FinAddPowerSemigroup`. -/]
def singleton (a : S) : FinPowerSemigroup S :=
  ⟨{a}, Set.finite_singleton a, Set.singleton_nonempty a⟩

/-- Definitional unfolding of `FinPowerSemigroup.singleton`. -/
@[to_additive /-- Definitional unfolding of `FinAddPowerSemigroup.singleton`. -/]
lemma singleton_def (a : S) :
    singleton a = ⟨({a} : Set S), Set.finite_singleton a, Set.singleton_nonempty a⟩ := rfl

/-- The underlying set of `FinPowerSemigroup.singleton a` is `{a}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `FinAddPowerSemigroup.singleton a` is `{a}`. -/]
lemma coe_singleton (a : S) : (singleton a : Set S) = {a} := rfl

/-- Membership in `FinPowerSemigroup.singleton a` holds if and only if the element equals `a`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `FinAddPowerSemigroup.singleton a` holds if and only if the element equals
`a`. -/]
lemma mem_singleton_iff {a x : S} : x ∈ singleton a ↔ x = a :=
  Set.mem_singleton_iff

/-- Two singletons in `FinPowerSemigroup S` coincide if and only if their elements coincide. -/
@[to_additive (attr := simp, grind =)
/-- Two singletons in `FinAddPowerSemigroup S` coincide if and only if their elements
coincide. -/]
lemma singleton_inj {a b : S} : singleton a = singleton b ↔ a = b := by
  simp only [← SetLike.coe_set_eq, coe_singleton, Set.singleton_eq_singleton_iff]

/-- If $S$ is non-empty, then `FinPowerSemigroup` is non-empty. -/
@[to_additive /-- If $S$ is non-empty, then `FinAddPowerSemigroup` is non-empty. -/]
instance instNonempty [Nonempty S] : Nonempty (FinPowerSemigroup S) :=
  Nonempty.map singleton ‹Nonempty S›

/-- If $S$ is finite, then `FinPowerSemigroup` is finite. -/
@[to_additive /-- If $S$ is finite, then `FinAddPowerSemigroup` is finite. -/]
instance instFinite [Finite S] : Finite (FinPowerSemigroup S) :=
  Subtype.finite

/-- Classical decidable equality on `FinPowerSemigroup`. -/
@[to_additive /-- Classical decidable equality on `FinAddPowerSemigroup`. -/]
noncomputable instance instDecidableEq : DecidableEq (FinPowerSemigroup S) :=
  Classical.decEq _

/-- `Fintype` structure on `FinPowerSemigroup` when $S$ is a `Fintype`. -/
@[to_additive /-- `Fintype` structure on `FinAddPowerSemigroup` when $S$ is a `Fintype`. -/]
noncomputable instance instFintype [Fintype S] : Fintype (FinPowerSemigroup S) :=
  Fintype.ofFinite (FinPowerSemigroup S)

/-- If $S$ has at least two distinct elements, then `FinPowerSemigroup` is nontrivial. -/
@[to_additive
/-- If $S$ has at least two distinct elements, then `FinAddPowerSemigroup` is nontrivial. -/]
instance instNontrivial [Nontrivial S] : Nontrivial (FinPowerSemigroup S) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  exact ⟨⟨singleton a, singleton b, fun h ↦ hab (singleton_inj.mp h)⟩⟩

end FinPowerSemigroup

end FinPowerSemigroup

section FinPowerSemigroupAlgebra

open scoped Pointwise

namespace FinPowerSemigroup

/-- Pointwise set multiplication on `FinPowerSemigroup` when $S$ carries a multiplication. -/
@[to_additive
/-- Pointwise set addition on `FinAddPowerSemigroup` when $S$ carries an addition. -/]
instance instMul {S : Type*} [Mul S] : Mul (FinPowerSemigroup S) where
  mul X Y := ⟨(X : Set S) * (Y : Set S), X.coe_finite.mul Y.coe_finite,
    X.coe_nonempty.mul Y.coe_nonempty⟩

/-- The underlying set of a product in `FinPowerSemigroup S` is the pointwise product of sets. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of a sum in `FinAddPowerSemigroup S` is the pointwise sum of sets. -/]
lemma coe_mul {S : Type*} [Mul S] (X Y : FinPowerSemigroup S) :
    ((X * Y : FinPowerSemigroup S) : Set S) = (X : Set S) * (Y : Set S) := rfl

/-- Membership in a pointwise product `X * Y` in `FinPowerSemigroup S`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in a pointwise sum `X + Y` in `FinAddPowerSemigroup S`. -/]
lemma mem_mul {S : Type*} [Mul S] {X Y : FinPowerSemigroup S} {z : S} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z :=
  Set.mem_mul

/-- Multiplying two singletons in `FinPowerSemigroup S` yields the singleton of their product. -/
@[to_additive (attr := simp, grind =)
/-- Adding two singletons in `FinAddPowerSemigroup S` yields the singleton of their sum. -/]
lemma singleton_mul_singleton {S : Type*} [Mul S] (a b : S) :
    singleton a * singleton b = singleton (a * b) :=
  SetLike.coe_injective Set.singleton_mul_singleton

/-- `FinPowerSemigroup` is a semigroup when $S$ is a semigroup. -/
@[to_additive /-- `FinAddPowerSemigroup` is an additive semigroup when $S$ is one. -/]
instance instSemigroup {S : Type*} [Semigroup S] : Semigroup (FinPowerSemigroup S) where
  mul_assoc X Y Z := SetLike.coe_injective (mul_assoc (X : Set S) Y Z)

/-- `FinPowerSemigroup` is a commutative semigroup when $S$ is a commutative semigroup. -/
@[to_additive
/-- `FinAddPowerSemigroup` is a commutative additive semigroup when $S$ is one. -/]
instance instCommSemigroup {S : Type*} [CommSemigroup S] :
    CommSemigroup (FinPowerSemigroup S) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set S) Y)

/-- Canonical multiplicative homomorphism from `FinPowerSemigroup` into `PowerSemigroup`
forgetting finiteness. -/
@[to_additive toAddPowerSemigroup
/-- Canonical additive homomorphism from `FinAddPowerSemigroup` into `AddPowerSemigroup`
forgetting finiteness. -/]
def toPowerSemigroup {S : Type*} [Mul S] : FinPowerSemigroup S →ₙ* PowerSemigroup S where
  toFun X := ⟨X.val, X.property.2⟩
  map_mul' _ _ := rfl

/-- Definitional unfolding of `FinPowerSemigroup.toPowerSemigroup`. -/
@[to_additive toAddPowerSemigroup_def
/-- Definitional unfolding of `FinAddPowerSemigroup.toAddPowerSemigroup`. -/]
lemma toPowerSemigroup_def {S : Type*} [Mul S] (X : FinPowerSemigroup S) :
    toPowerSemigroup X = ⟨X.val, X.property.2⟩ := rfl

/-- The underlying set of `toPowerSemigroup X` equals the underlying set of `X`. -/
@[to_additive (attr := simp, grind =) coe_toAddPowerSemigroup
/-- The underlying set of `toAddPowerSemigroup X` equals the underlying set of `X`. -/]
lemma coe_toPowerSemigroup {S : Type*} [Mul S] (X : FinPowerSemigroup S) :
    (toPowerSemigroup X : Set S) = X := rfl

/-- Membership in `toPowerSemigroup X` coincides with membership in `X`. -/
@[to_additive (attr := simp, grind =) mem_toAddPowerSemigroup
/-- Membership in `toAddPowerSemigroup X` coincides with membership in `X`. -/]
lemma mem_toPowerSemigroup {S : Type*} [Mul S] {X : FinPowerSemigroup S} {x : S} :
    x ∈ toPowerSemigroup X ↔ x ∈ X := Iff.rfl

/-- Forgetting finiteness via `FinPowerSemigroup.toPowerSemigroup` is injective. -/
@[to_additive toAddPowerSemigroup_injective
/-- Forgetting finiteness via `FinAddPowerSemigroup.toAddPowerSemigroup` is injective. -/]
lemma toPowerSemigroup_injective {S : Type*} [Mul S] :
    Function.Injective (toPowerSemigroup (S := S)) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using SetLike.ext_iff.mp h x

/-- When $S$ is finite, `FinPowerSemigroup` is canonically isomorphic to `PowerSemigroup`. -/
@[to_additive equivAddPowerSemigroup
/-- When $S$ is finite, `FinAddPowerSemigroup` is canonically additively isomorphic to
`AddPowerSemigroup`. -/]
def equivPowerSemigroup {S : Type*} [Mul S] [Finite S] :
    FinPowerSemigroup S ≃* PowerSemigroup S where
  toFun := toPowerSemigroup
  invFun X := ⟨X.val, Set.toFinite X.val, X.property⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := SetLike.coe_injective rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `FinPowerSemigroup.equivPowerSemigroup`. -/
@[to_additive equivAddPowerSemigroup_def
/-- Definitional unfolding of `FinAddPowerSemigroup.equivAddPowerSemigroup`. -/]
lemma equivPowerSemigroup_def {S : Type*} [Mul S] [Finite S] (X : FinPowerSemigroup S) :
    equivPowerSemigroup X = ⟨X.val, X.property.2⟩ := rfl

/-- Applying `FinPowerSemigroup.equivPowerSemigroup` agrees with `toPowerSemigroup`. -/
@[to_additive (attr := simp, grind =) equivAddPowerSemigroup_apply
/-- Applying `FinAddPowerSemigroup.equivAddPowerSemigroup` agrees with `toAddPowerSemigroup`. -/]
lemma equivPowerSemigroup_apply {S : Type*} [Mul S] [Finite S] (X : FinPowerSemigroup S) :
    equivPowerSemigroup X = toPowerSemigroup X := rfl

/-- The underlying set of `equivPowerSemigroup.symm X` equals `(X : Set S)`. -/
@[to_additive (attr := simp, grind =) coe_equivAddPowerSemigroup_symm_apply
/-- The underlying set of `equivAddPowerSemigroup.symm X` equals `(X : Set S)`. -/]
lemma coe_equivPowerSemigroup_symm_apply {S : Type*} [Mul S] [Finite S] (X : PowerSemigroup S) :
    ((equivPowerSemigroup.symm X : FinPowerSemigroup S) : Set S) = X := rfl

/-- Membership in `equivPowerSemigroup.symm X` coincides with membership in `X`. -/
@[to_additive (attr := simp, grind =) mem_equivAddPowerSemigroup_symm_apply
/-- Membership in `equivAddPowerSemigroup.symm X` coincides with membership in `X`. -/]
lemma mem_equivPowerSemigroup_symm_apply {S : Type*} [Mul S] [Finite S]
    {X : PowerSemigroup S} {x : S} :
    x ∈ equivPowerSemigroup.symm X ↔ x ∈ X := Iff.rfl

end FinPowerSemigroup

end FinPowerSemigroupAlgebra

section ReducedPowerMonoidCarrier

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- The reduced multiplicative power carrier $\mathcal{P}_1(M)$ of a type $M$ with a distinguished
identity element $1 \in M$, consisting of all subsets $X \subseteq M$ such that $1 \in X$. -/
@[to_additive ReducedAddPowerMonoid
/-- The reduced additive power carrier $\mathcal{P}_0(M)$ of a type $M$ with a distinguished zero
element $0 \in M$, consisting of all subsets $X \subseteq M$ such that $0 \in X$. -/]
def ReducedPowerMonoid (M : Type*) [One M] : Type _ :=
  {X : Set M // (1 : M) ∈ X}

namespace ReducedPowerMonoid

variable {M : Type*} [One M]

/-- Definitional unfolding of `ReducedPowerMonoid`. -/
@[to_additive reducedAddPowerMonoid_def /-- Definitional unfolding of `ReducedAddPowerMonoid`. -/]
lemma reducedPowerMonoid_def :
    ReducedPowerMonoid M = {X : Set M // (1 : M) ∈ X} := rfl

/-- `SetLike` instance identifying each element of `ReducedPowerMonoid` with its underlying
subset of $M$ containing $1$. -/
@[to_additive
/-- `SetLike` instance identifying each element of `ReducedAddPowerMonoid` with its underlying
subset of $M$ containing $0$. -/]
instance instSetLike : SetLike (ReducedPowerMonoid M) M :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Partial order on `ReducedPowerMonoid` by subset inclusion. -/
@[to_additive /-- Partial order on `ReducedAddPowerMonoid` by subset inclusion. -/]
instance instPartialOrder : PartialOrder (ReducedPowerMonoid M) :=
  .ofSetLike (ReducedPowerMonoid M)

/-- Two elements of `ReducedPowerMonoid M` are equal if they have the same members. -/
@[to_additive (attr := ext)
/-- Two elements of `ReducedAddPowerMonoid M` are equal if they have the same members. -/]
lemma ext {X Y : ReducedPowerMonoid M} (h : ∀ x : M, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

/-- The distinguished element `1` belongs to every element of `ReducedPowerMonoid M`. -/
@[to_additive (attr := simp)
/-- The distinguished element `0` belongs to every element of `ReducedAddPowerMonoid M`. -/]
lemma one_mem (X : ReducedPowerMonoid M) : (1 : M) ∈ X :=
  X.property

/-- The underlying subset of any element of `ReducedPowerMonoid M` is non-empty. -/
@[to_additive
/-- The underlying subset of any element of `ReducedAddPowerMonoid M` is non-empty. -/]
lemma coe_nonempty (X : ReducedPowerMonoid M) : (X : Set M).Nonempty :=
  ⟨1, X.one_mem⟩

/-- The identity element $\{1\} \in \mathcal{P}_1(M)$. -/
@[to_additive /-- The zero element $\{0\} \in \mathcal{P}_0(M)$. -/]
instance instOne : One (ReducedPowerMonoid M) :=
  ⟨⟨{1}, Set.mem_singleton 1⟩⟩

/-- The underlying set of `1 : ReducedPowerMonoid M` is `{1}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `0 : ReducedAddPowerMonoid M` is `{0}`. -/]
lemma coe_one : ((1 : ReducedPowerMonoid M) : Set M) = {1} := rfl

/-- Membership in `1 : ReducedPowerMonoid M` holds if and only if the element equals `1`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `0 : ReducedAddPowerMonoid M` holds if and only if the element equals `0`. -/]
lemma mem_one_iff {x : M} : x ∈ (1 : ReducedPowerMonoid M) ↔ x = 1 :=
  Set.mem_singleton_iff

/-- `ReducedPowerMonoid` is inhabited by $\{1\}$. -/
@[to_additive /-- `ReducedAddPowerMonoid` is inhabited by $\{0\}$. -/]
instance instInhabited : Inhabited (ReducedPowerMonoid M) :=
  ⟨1⟩

/-- If $M$ is finite, then `ReducedPowerMonoid` is finite. -/
@[to_additive /-- If $M$ is finite, then `ReducedAddPowerMonoid` is finite. -/]
instance instFinite [Finite M] : Finite (ReducedPowerMonoid M) :=
  Subtype.finite

/-- Classical decidable equality on `ReducedPowerMonoid`. -/
@[to_additive /-- Classical decidable equality on `ReducedAddPowerMonoid`. -/]
noncomputable instance instDecidableEq : DecidableEq (ReducedPowerMonoid M) :=
  Classical.decEq _

/-- `Fintype` structure on `ReducedPowerMonoid` when $M$ is a `Fintype`. -/
@[to_additive /-- `Fintype` structure on `ReducedAddPowerMonoid` when $M$ is a `Fintype`. -/]
noncomputable instance instFintype [Fintype M] : Fintype (ReducedPowerMonoid M) :=
  Fintype.ofFinite (ReducedPowerMonoid M)

/-- The universal subset `Set.univ` as an element of `ReducedPowerMonoid`. -/
@[to_additive /-- The universal subset `Set.univ` as an element of `ReducedAddPowerMonoid`. -/]
def univ : ReducedPowerMonoid M :=
  ⟨Set.univ, Set.mem_univ 1⟩

/-- Definitional unfolding of `ReducedPowerMonoid.univ`. -/
@[to_additive /-- Definitional unfolding of `ReducedAddPowerMonoid.univ`. -/]
lemma univ_def : (univ : ReducedPowerMonoid M) = ⟨Set.univ, Set.mem_univ 1⟩ := rfl

/-- The underlying set of `ReducedPowerMonoid.univ` is `Set.univ`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedAddPowerMonoid.univ` is `Set.univ`. -/]
lemma coe_univ : ((univ : ReducedPowerMonoid M) : Set M) = Set.univ := rfl

/-- Every element of $M$ belongs to `ReducedPowerMonoid.univ`. -/
@[to_additive (attr := simp) /-- Every element of $M$ belongs to `ReducedAddPowerMonoid.univ`. -/]
lemma mem_univ (x : M) : x ∈ (univ : ReducedPowerMonoid M) :=
  Set.mem_univ x

/-- Every element of `ReducedPowerMonoid M` is bounded above by `ReducedPowerMonoid.univ`. -/
@[to_additive
/-- Every element of `ReducedAddPowerMonoid M` is bounded above by
`ReducedAddPowerMonoid.univ`. -/]
lemma le_univ (X : ReducedPowerMonoid M) : X ≤ univ :=
  Set.subset_univ _

/-- If $M$ is nontrivial, then `ReducedPowerMonoid` is nontrivial. -/
@[to_additive /-- If $M$ is nontrivial, then `ReducedAddPowerMonoid` is nontrivial. -/]
instance instNontrivial [Nontrivial M] : Nontrivial (ReducedPowerMonoid M) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : M)
  refine ⟨⟨1, univ, fun h ↦ ha ?_⟩⟩
  have hmem : a ∈ (1 : ReducedPowerMonoid M) := h.symm ▸ mem_univ a
  exact mem_one_iff.mp hmem

end ReducedPowerMonoid

end ReducedPowerMonoidCarrier

section ReducedPowerMonoidAlgebra

open scoped Pointwise

namespace ReducedPowerMonoid

/-- Pointwise set multiplication on `ReducedPowerMonoid` when $M$ is a `MulOneClass`. -/
@[to_additive
/-- Pointwise set addition on `ReducedAddPowerMonoid` when $M$ is an `AddZeroClass`. -/]
instance instMul {M : Type*} [MulOneClass M] : Mul (ReducedPowerMonoid M) where
  mul X Y := ⟨(X : Set M) * (Y : Set M), ⟨1, X.one_mem, 1, Y.one_mem, mul_one 1⟩⟩

/-- The underlying set of a product in `ReducedPowerMonoid M` is the pointwise product of sets. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of a sum in `ReducedAddPowerMonoid M` is the pointwise sum of sets. -/]
lemma coe_mul {M : Type*} [MulOneClass M] (X Y : ReducedPowerMonoid M) :
    ((X * Y : ReducedPowerMonoid M) : Set M) = (X : Set M) * (Y : Set M) := rfl

/-- Membership in a pointwise product `X * Y` in `ReducedPowerMonoid M`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in a pointwise sum `X + Y` in `ReducedAddPowerMonoid M`. -/]
lemma mem_mul {M : Type*} [MulOneClass M] {X Y : ReducedPowerMonoid M} {z : M} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z :=
  Set.mem_mul

/-- `ReducedPowerMonoid` is a `MulOneClass` when $M$ is a `MulOneClass`. -/
@[to_additive
/-- `ReducedAddPowerMonoid` is an `AddZeroClass` when $M$ is an `AddZeroClass`. -/]
instance instMulOneClass {M : Type*} [MulOneClass M] : MulOneClass (ReducedPowerMonoid M) where
  one_mul X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, mul_one])

/-- `ReducedPowerMonoid` is a monoid when $M$ is a monoid. -/
@[to_additive /-- `ReducedAddPowerMonoid` is an additive monoid when $M$ is one. -/]
instance instMonoid {M : Type*} [Monoid M] : Monoid (ReducedPowerMonoid M) where
  mul_assoc X Y Z := SetLike.coe_injective (mul_assoc (X : Set M) Y Z)
  one_mul := one_mul
  mul_one := mul_one

/-- `ReducedPowerMonoid` is a commutative monoid when $M$ is a commutative monoid. -/
@[to_additive /-- `ReducedAddPowerMonoid` is a commutative additive monoid when $M$ is one. -/]
instance instCommMonoid {M : Type*} [CommMonoid M] : CommMonoid (ReducedPowerMonoid M) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set M) Y)

/-- For a monoid $M$, every $n \in \mathbb{N}$, and $X \in \mathcal{P}_1(M)$, the underlying set of
$X^n$ in `ReducedPowerMonoid` coincides with the $n$-fold pointwise power of $X$ in the power set
of $M$. -/
@[to_additive (attr := simp, grind =)
/-- For an additive monoid $M$, every $n \in \mathbb{N}$, and $X \in \mathcal{P}_0(M)$, the
underlying set of $n \cdot X$ in `ReducedAddPowerMonoid` coincides with the $n$-fold pointwise sum
of $X$ in the power set of $M$. -/]
lemma coe_pow {M : Type*} [Monoid M] (X : ReducedPowerMonoid M) (n : ℕ) :
    ((X ^ n : ReducedPowerMonoid M) : Set M) = (X : Set M) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, coe_one, Set.singleton_one]
  | succ n ih => rw [pow_succ, pow_succ, coe_mul, ih]

/-- Canonical multiplicative homomorphism from `ReducedPowerMonoid` into `PowerSemigroup`. -/
@[to_additive toAddPowerSemigroup
/-- Canonical additive homomorphism from `ReducedAddPowerMonoid` into `AddPowerSemigroup`. -/]
def toPowerSemigroup {M : Type*} [MulOneClass M] : ReducedPowerMonoid M →ₙ* PowerSemigroup M where
  toFun X := ⟨X.val, X.coe_nonempty⟩
  map_mul' _ _ := rfl

/-- Definitional unfolding of `ReducedPowerMonoid.toPowerSemigroup`. -/
@[to_additive toAddPowerSemigroup_def
/-- Definitional unfolding of `ReducedAddPowerMonoid.toAddPowerSemigroup`. -/]
lemma toPowerSemigroup_def {M : Type*} [MulOneClass M] (X : ReducedPowerMonoid M) :
    toPowerSemigroup X = ⟨X.val, X.coe_nonempty⟩ := rfl

/-- The underlying set of `toPowerSemigroup X` equals `(X : Set M)`. -/
@[to_additive (attr := simp, grind =) coe_toAddPowerSemigroup
/-- The underlying set of `toAddPowerSemigroup X` equals `(X : Set M)`. -/]
lemma coe_toPowerSemigroup {M : Type*} [MulOneClass M] (X : ReducedPowerMonoid M) :
    (toPowerSemigroup X : Set M) = X := rfl

/-- Membership in `toPowerSemigroup X` coincides with membership in `X`. -/
@[to_additive (attr := simp, grind =) mem_toAddPowerSemigroup
/-- Membership in `toAddPowerSemigroup X` coincides with membership in `X`. -/]
lemma mem_toPowerSemigroup {M : Type*} [MulOneClass M] {X : ReducedPowerMonoid M} {x : M} :
    x ∈ toPowerSemigroup X ↔ x ∈ X := Iff.rfl

/-- The canonical embedding `ReducedPowerMonoid.toPowerSemigroup` is injective. -/
@[to_additive toAddPowerSemigroup_injective
/-- The canonical embedding `ReducedAddPowerMonoid.toAddPowerSemigroup` is injective. -/]
lemma toPowerSemigroup_injective {M : Type*} [MulOneClass M] :
    Function.Injective (toPowerSemigroup (M := M)) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using SetLike.ext_iff.mp h x

end ReducedPowerMonoid

end ReducedPowerMonoidAlgebra

section ReducedFinPowerMonoid

/- Defined as a `Subtype` rather than a `structure` because `linter.structurePropField` forbids
`Prop`-valued structure fields. -/
/-- The reduced finitary multiplicative power carrier $\mathcal{P}_{\mathrm{fin}, 1}(M)$ of a type
$M$ with $1 \in M$, consisting of all finite subsets $X \subseteq M$ such that $1 \in X$. -/
@[to_additive ReducedFinAddPowerMonoid
/-- The reduced finitary additive power carrier $\mathcal{P}_{\mathrm{fin}, 0}(M)$ of a type $M$
with $0 \in M$, consisting of all finite subsets $X \subseteq M$ such that $0 \in X$. -/]
def ReducedFinPowerMonoid (M : Type*) [One M] : Type _ :=
  {X : Set M // X.Finite ∧ (1 : M) ∈ X}

namespace ReducedFinPowerMonoid

variable {M : Type*} [One M]

/-- Definitional unfolding of `ReducedFinPowerMonoid`. -/
@[to_additive reducedFinAddPowerMonoid_def
/-- Definitional unfolding of `ReducedFinAddPowerMonoid`. -/]
lemma reducedFinPowerMonoid_def :
    ReducedFinPowerMonoid M = {X : Set M // X.Finite ∧ (1 : M) ∈ X} := rfl

/-- `SetLike` instance identifying each element of `ReducedFinPowerMonoid` with its underlying
finite subset of $M$ containing $1$. -/
@[to_additive
/-- `SetLike` instance identifying each element of `ReducedFinAddPowerMonoid` with its underlying
finite subset of $M$ containing $0$. -/]
instance instSetLike : SetLike (ReducedFinPowerMonoid M) M :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Partial order on `ReducedFinPowerMonoid` by subset inclusion. -/
@[to_additive /-- Partial order on `ReducedFinAddPowerMonoid` by subset inclusion. -/]
instance instPartialOrder : PartialOrder (ReducedFinPowerMonoid M) :=
  .ofSetLike (ReducedFinPowerMonoid M)

/-- Two elements of `ReducedFinPowerMonoid M` are equal if they have the same members. -/
@[to_additive (attr := ext)
/-- Two elements of `ReducedFinAddPowerMonoid M` are equal if they have the same members. -/]
lemma ext {X Y : ReducedFinPowerMonoid M} (h : ∀ x : M, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

/-- The underlying subset of any element of `ReducedFinPowerMonoid M` is finite. -/
@[to_additive
/-- The underlying subset of any element of `ReducedFinAddPowerMonoid M` is finite. -/]
lemma coe_finite (X : ReducedFinPowerMonoid M) : (X : Set M).Finite :=
  X.property.1

/-- The distinguished element `1` belongs to every element of `ReducedFinPowerMonoid M`. -/
@[to_additive (attr := simp)
/-- The distinguished element `0` belongs to every element of `ReducedFinAddPowerMonoid M`. -/]
lemma one_mem (X : ReducedFinPowerMonoid M) : (1 : M) ∈ X :=
  X.property.2

/-- The underlying subset of any element of `ReducedFinPowerMonoid M` is non-empty. -/
@[to_additive
/-- The underlying subset of any element of `ReducedFinAddPowerMonoid M` is non-empty. -/]
lemma coe_nonempty (X : ReducedFinPowerMonoid M) : (X : Set M).Nonempty :=
  ⟨1, X.one_mem⟩

/-- The identity element $\{1\} \in \mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
@[to_additive /-- The zero element $\{0\} \in \mathcal{P}_{\mathrm{fin}, 0}(M)$. -/]
instance instOne : One (ReducedFinPowerMonoid M) :=
  ⟨⟨{1}, Set.finite_singleton 1, Set.mem_singleton 1⟩⟩

/-- The underlying set of `1 : ReducedFinPowerMonoid M` is `{1}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `0 : ReducedFinAddPowerMonoid M` is `{0}`. -/]
lemma coe_one : ((1 : ReducedFinPowerMonoid M) : Set M) = {1} := rfl

/-- Membership in `1 : ReducedFinPowerMonoid M` holds if and only if the element equals `1`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `0 : ReducedFinAddPowerMonoid M` holds if and only if the element equals `0`. -/]
lemma mem_one_iff {x : M} : x ∈ (1 : ReducedFinPowerMonoid M) ↔ x = 1 :=
  Set.mem_singleton_iff

/-- `ReducedFinPowerMonoid` is inhabited by $\{1\}$. -/
@[to_additive /-- `ReducedFinAddPowerMonoid` is inhabited by $\{0\}$. -/]
instance instInhabited : Inhabited (ReducedFinPowerMonoid M) :=
  ⟨1⟩

/-- If $M$ is finite, then `ReducedFinPowerMonoid` is finite. -/
@[to_additive /-- If $M$ is finite, then `ReducedFinAddPowerMonoid` is finite. -/]
instance instFinite [Finite M] : Finite (ReducedFinPowerMonoid M) :=
  Subtype.finite

/-- Classical decidable equality on `ReducedFinPowerMonoid`. -/
@[to_additive /-- Classical decidable equality on `ReducedFinAddPowerMonoid`. -/]
noncomputable instance instDecidableEq : DecidableEq (ReducedFinPowerMonoid M) :=
  Classical.decEq _

/-- `Fintype` structure on `ReducedFinPowerMonoid` when $M$ is a `Fintype`. -/
@[to_additive /-- `Fintype` structure on `ReducedFinAddPowerMonoid` when $M$ is a `Fintype`. -/]
noncomputable instance instFintype [Fintype M] : Fintype (ReducedFinPowerMonoid M) :=
  Fintype.ofFinite (ReducedFinPowerMonoid M)

/-- The elementary pair subset $\{1, a\} \in \mathcal{P}_{\mathrm{fin}, 1}(M)$. -/
@[to_additive /-- The elementary pair subset $\{0, a\} \in \mathcal{P}_{\mathrm{fin}, 0}(M)$. -/]
def pair (a : M) : ReducedFinPowerMonoid M :=
  ⟨{1, a}, (Set.finite_singleton a).insert 1, Set.mem_insert 1 {a}⟩

/-- Definitional unfolding of `ReducedFinPowerMonoid.pair`. -/
@[to_additive /-- Definitional unfolding of `ReducedFinAddPowerMonoid.pair`. -/]
lemma pair_def (a : M) :
    pair a = ⟨{1, a}, (Set.finite_singleton a).insert 1, Set.mem_insert 1 {a}⟩ := rfl

/-- The underlying set of `ReducedFinPowerMonoid.pair a` is `{1, a}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `ReducedFinAddPowerMonoid.pair a` is `{0, a}`. -/]
lemma coe_pair (a : M) : ((pair a : ReducedFinPowerMonoid M) : Set M) = {1, a} := rfl

/-- Membership in `ReducedFinPowerMonoid.pair a` holds if and only if the element is `1` or
`a`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `ReducedFinAddPowerMonoid.pair a` holds if and only if the element is `0` or
`a`. -/]
lemma mem_pair_iff {a x : M} : x ∈ (pair a : ReducedFinPowerMonoid M) ↔ x = 1 ∨ x = a :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- The finitary pair $\{1, 1\}$ equals the identity element $\{1\}$. -/
@[to_additive (attr := simp, grind =)
/-- The finitary pair $\{0, 0\}$ equals the zero element $\{0\}$. -/]
lemma pair_one : pair (1 : M) = 1 :=
  SetLike.coe_injective (Set.pair_eq_singleton 1)

/-- The finitary pair $\{1, a\}$ equals $\{1\}$ if and only if $a = 1$. -/
@[to_additive (attr := simp, grind =)
/-- The finitary pair $\{0, a\}$ equals $\{0\}$ if and only if $a = 0$. -/]
lemma pair_eq_one_iff {a : M} : (pair a : ReducedFinPowerMonoid M) = 1 ↔ a = 1 := by
  constructor
  · intro h
    have hmem : a ∈ (1 : ReducedFinPowerMonoid M) := h ▸ mem_pair_iff.mpr (Or.inr rfl)
    exact mem_one_iff.mp hmem
  · rintro rfl
    exact pair_one

/-- Two finitary pairs $\{1, a\}$ and $\{1, b\}$ coincide if and only if $a = b$. -/
@[to_additive (attr := simp, grind =)
/-- Two finitary pairs $\{0, a\}$ and $\{0, b\}$ coincide if and only if $a = b$. -/]
lemma pair_inj {a b : M} : (pair a : ReducedFinPowerMonoid M) = pair b ↔ a = b := by
  constructor
  · intro h
    by_cases ha : a = 1
    · subst ha
      rw [pair_one, eq_comm, pair_eq_one_iff] at h
      exact h.symm
    · have hmem : a ∈ pair b := h ▸ mem_pair_iff.mpr (Or.inr rfl)
      rcases mem_pair_iff.mp hmem with rfl | rfl
      · exact False.elim (ha rfl)
      · rfl
  · rintro rfl
    rfl

/-- If $M$ is nontrivial, then `ReducedFinPowerMonoid` is nontrivial. -/
@[to_additive /-- If $M$ is nontrivial, then `ReducedFinAddPowerMonoid` is nontrivial. -/]
instance instNontrivial [Nontrivial M] : Nontrivial (ReducedFinPowerMonoid M) := by
  obtain ⟨a, ha⟩ := exists_ne (1 : M)
  exact ⟨⟨1, pair a, fun h ↦ ha (pair_eq_one_iff.mp h.symm)⟩⟩

end ReducedFinPowerMonoid

end ReducedFinPowerMonoid

section ReducedFinPowerMonoidAlgebra

open scoped Pointwise

namespace ReducedFinPowerMonoid

/-- Pointwise set multiplication on `ReducedFinPowerMonoid` when $M$ is a `MulOneClass`. -/
@[to_additive
/-- Pointwise set addition on `ReducedFinAddPowerMonoid` when $M$ is an `AddZeroClass`. -/]
instance instMul {M : Type*} [MulOneClass M] : Mul (ReducedFinPowerMonoid M) where
  mul X Y := ⟨(X : Set M) * (Y : Set M), X.coe_finite.mul Y.coe_finite,
    ⟨1, X.one_mem, 1, Y.one_mem, mul_one 1⟩⟩

/-- The underlying set of a product in `ReducedFinPowerMonoid M` is the pointwise product of
sets. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of a sum in `ReducedFinAddPowerMonoid M` is the pointwise sum of sets. -/]
lemma coe_mul {M : Type*} [MulOneClass M] (X Y : ReducedFinPowerMonoid M) :
    ((X * Y : ReducedFinPowerMonoid M) : Set M) = (X : Set M) * (Y : Set M) := rfl

/-- Membership in a pointwise product `X * Y` in `ReducedFinPowerMonoid M`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in a pointwise sum `X + Y` in `ReducedFinAddPowerMonoid M`. -/]
lemma mem_mul {M : Type*} [MulOneClass M] {X Y : ReducedFinPowerMonoid M} {z : M} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z :=
  Set.mem_mul

/-- `ReducedFinPowerMonoid` is a `MulOneClass` when $M$ is a `MulOneClass`. -/
@[to_additive
/-- `ReducedFinAddPowerMonoid` is an `AddZeroClass` when $M$ is an `AddZeroClass`. -/]
instance instMulOneClass {M : Type*} [MulOneClass M] :
    MulOneClass (ReducedFinPowerMonoid M) where
  one_mul X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, mul_one])

/-- `ReducedFinPowerMonoid` is a monoid when $M$ is a monoid. -/
@[to_additive /-- `ReducedFinAddPowerMonoid` is an additive monoid when $M$ is one. -/]
instance instMonoid {M : Type*} [Monoid M] : Monoid (ReducedFinPowerMonoid M) where
  mul_assoc X Y Z := SetLike.coe_injective (mul_assoc (X : Set M) Y Z)
  one_mul := one_mul
  mul_one := mul_one

/-- `ReducedFinPowerMonoid` is a commutative monoid when $M$ is a commutative monoid. -/
@[to_additive
/-- `ReducedFinAddPowerMonoid` is a commutative additive monoid when $M$ is one. -/]
instance instCommMonoid {M : Type*} [CommMonoid M] : CommMonoid (ReducedFinPowerMonoid M) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set M) Y)

/-- For a monoid $M$, every $n \in \mathbb{N}$, and $X \in \mathcal{P}_{\mathrm{fin}, 1}(M)$,
the underlying set of $X^n$ coincides with the $n$-fold pointwise power of $X$. -/
@[to_additive (attr := simp, grind =)
/-- For an additive monoid $M$, every $n \in \mathbb{N}$, and
$X \in \mathcal{P}_{\mathrm{fin}, 0}(M)$, the underlying set of $n \cdot X$ coincides with the
$n$-fold pointwise sum of $X$. -/]
lemma coe_pow {M : Type*} [Monoid M] (X : ReducedFinPowerMonoid M) (n : ℕ) :
    ((X ^ n : ReducedFinPowerMonoid M) : Set M) = (X : Set M) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, coe_one, Set.singleton_one]
  | succ n ih => rw [pow_succ, pow_succ, coe_mul, ih]

/-- Canonical monoid homomorphism from `ReducedFinPowerMonoid` into `ReducedPowerMonoid`
forgetting finiteness. -/
@[to_additive toReducedAddPowerMonoid
/-- Canonical additive monoid homomorphism from `ReducedFinAddPowerMonoid` into
`ReducedAddPowerMonoid` forgetting finiteness. -/]
def toReducedPowerMonoid {M : Type*} [MulOneClass M] :
    ReducedFinPowerMonoid M →* ReducedPowerMonoid M where
  toFun X := ⟨X.val, X.property.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `ReducedFinPowerMonoid.toReducedPowerMonoid`. -/
@[to_additive toReducedAddPowerMonoid_def
/-- Definitional unfolding of `ReducedFinAddPowerMonoid.toReducedAddPowerMonoid`. -/]
lemma toReducedPowerMonoid_def {M : Type*} [MulOneClass M] (X : ReducedFinPowerMonoid M) :
    toReducedPowerMonoid X = ⟨X.val, X.property.2⟩ := rfl

/-- The underlying set of `toReducedPowerMonoid X` equals `(X : Set M)`. -/
@[to_additive (attr := simp, grind =) coe_toReducedAddPowerMonoid
/-- The underlying set of `toReducedAddPowerMonoid X` equals `(X : Set M)`. -/]
lemma coe_toReducedPowerMonoid {M : Type*} [MulOneClass M] (X : ReducedFinPowerMonoid M) :
    (toReducedPowerMonoid X : Set M) = X := rfl

/-- Membership in `toReducedPowerMonoid X` coincides with membership in `X`. -/
@[to_additive (attr := simp, grind =) mem_toReducedAddPowerMonoid
/-- Membership in `toReducedAddPowerMonoid X` coincides with membership in `X`. -/]
lemma mem_toReducedPowerMonoid {M : Type*} [MulOneClass M] {X : ReducedFinPowerMonoid M} {x : M} :
    x ∈ toReducedPowerMonoid X ↔ x ∈ X := Iff.rfl

/-- Forgetting finiteness via `ReducedFinPowerMonoid.toReducedPowerMonoid` is injective. -/
@[to_additive toReducedAddPowerMonoid_injective
/-- Forgetting finiteness via `ReducedFinAddPowerMonoid.toReducedAddPowerMonoid` is injective. -/]
lemma toReducedPowerMonoid_injective {M : Type*} [MulOneClass M] :
    Function.Injective (toReducedPowerMonoid (M := M)) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using SetLike.ext_iff.mp h x

/-- Two elements of `ReducedFinPowerMonoid M` have the same image under `toReducedPowerMonoid`
if and only if they are equal. -/
@[to_additive (attr := simp, grind =) toReducedAddPowerMonoid_inj
/-- Two elements of `ReducedFinAddPowerMonoid M` have the same image under
`toReducedAddPowerMonoid` if and only if they are equal. -/]
lemma toReducedPowerMonoid_inj {M : Type*} [MulOneClass M] {X Y : ReducedFinPowerMonoid M} :
    toReducedPowerMonoid X = toReducedPowerMonoid Y ↔ X = Y :=
  toReducedPowerMonoid_injective.eq_iff

/-- When $M$ is finite, `ReducedFinPowerMonoid` is canonically isomorphic to
`ReducedPowerMonoid`. -/
@[to_additive equivReducedAddPowerMonoid
/-- When $M$ is finite, `ReducedFinAddPowerMonoid` is canonically additively isomorphic to
`ReducedAddPowerMonoid`. -/]
def equivReducedPowerMonoid {M : Type*} [MulOneClass M] [Finite M] :
    ReducedFinPowerMonoid M ≃* ReducedPowerMonoid M where
  toFun := toReducedPowerMonoid
  invFun X := ⟨X.val, Set.toFinite X.val, X.property⟩
  left_inv _ := SetLike.coe_injective rfl
  right_inv _ := SetLike.coe_injective rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `ReducedFinPowerMonoid.equivReducedPowerMonoid`. -/
@[to_additive equivReducedAddPowerMonoid_def
/-- Definitional unfolding of `ReducedFinAddPowerMonoid.equivReducedAddPowerMonoid`. -/]
lemma equivReducedPowerMonoid_def {M : Type*} [MulOneClass M] [Finite M]
    (X : ReducedFinPowerMonoid M) :
    equivReducedPowerMonoid X = ⟨X.val, X.property.2⟩ := rfl

/-- Applying `ReducedFinPowerMonoid.equivReducedPowerMonoid` agrees with
`toReducedPowerMonoid`. -/
@[to_additive (attr := simp, grind =) equivReducedAddPowerMonoid_apply
/-- Applying `ReducedFinAddPowerMonoid.equivReducedAddPowerMonoid` agrees with
`toReducedAddPowerMonoid`. -/]
lemma equivReducedPowerMonoid_apply {M : Type*} [MulOneClass M] [Finite M]
    (X : ReducedFinPowerMonoid M) :
    equivReducedPowerMonoid X = toReducedPowerMonoid X := rfl

/-- The underlying set of `equivReducedPowerMonoid.symm X` equals `(X : Set M)`. -/
@[to_additive (attr := simp, grind =) coe_equivReducedAddPowerMonoid_symm_apply
/-- The underlying set of `equivReducedAddPowerMonoid.symm X` equals `(X : Set M)`. -/]
lemma coe_equivReducedPowerMonoid_symm_apply {M : Type*} [MulOneClass M] [Finite M]
    (X : ReducedPowerMonoid M) :
    ((equivReducedPowerMonoid.symm X : ReducedFinPowerMonoid M) : Set M) = X := rfl

/-- Membership in `equivReducedPowerMonoid.symm X` coincides with membership in `X`. -/
@[to_additive (attr := simp, grind =) mem_equivReducedAddPowerMonoid_symm_apply
/-- Membership in `equivReducedAddPowerMonoid.symm X` coincides with membership in `X`. -/]
lemma mem_equivReducedPowerMonoid_symm_apply {M : Type*} [MulOneClass M] [Finite M]
    {X : ReducedPowerMonoid M} {x : M} :
    x ∈ equivReducedPowerMonoid.symm X ↔ x ∈ X := Iff.rfl

/-- Canonical multiplicative homomorphism from `ReducedFinPowerMonoid` into
`FinPowerSemigroup`. -/
@[to_additive toFinAddPowerSemigroup
/-- Canonical additive homomorphism from `ReducedFinAddPowerMonoid` into
`FinAddPowerSemigroup`. -/]
def toFinPowerSemigroup {M : Type*} [MulOneClass M] :
    ReducedFinPowerMonoid M →ₙ* FinPowerSemigroup M where
  toFun X := ⟨X.val, X.coe_finite, X.coe_nonempty⟩
  map_mul' _ _ := rfl

/-- Definitional unfolding of `ReducedFinPowerMonoid.toFinPowerSemigroup`. -/
@[to_additive toFinAddPowerSemigroup_def
/-- Definitional unfolding of `ReducedFinAddPowerMonoid.toFinAddPowerSemigroup`. -/]
lemma toFinPowerSemigroup_def {M : Type*} [MulOneClass M] (X : ReducedFinPowerMonoid M) :
    toFinPowerSemigroup X = ⟨X.val, X.coe_finite, X.coe_nonempty⟩ := rfl

/-- The underlying set of `toFinPowerSemigroup X` equals `(X : Set M)`. -/
@[to_additive (attr := simp, grind =) coe_toFinAddPowerSemigroup
/-- The underlying set of `toFinAddPowerSemigroup X` equals `(X : Set M)`. -/]
lemma coe_toFinPowerSemigroup {M : Type*} [MulOneClass M] (X : ReducedFinPowerMonoid M) :
    (toFinPowerSemigroup X : Set M) = X := rfl

/-- Membership in `toFinPowerSemigroup X` coincides with membership in `X`. -/
@[to_additive (attr := simp, grind =) mem_toFinAddPowerSemigroup
/-- Membership in `toFinAddPowerSemigroup X` coincides with membership in `X`. -/]
lemma mem_toFinPowerSemigroup {M : Type*} [MulOneClass M] {X : ReducedFinPowerMonoid M} {x : M} :
    x ∈ toFinPowerSemigroup X ↔ x ∈ X := Iff.rfl

end ReducedFinPowerMonoid

end ReducedFinPowerMonoidAlgebra
