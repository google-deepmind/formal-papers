module

public import PaperLib.Algebra.Tropical.Semiring
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Lattice

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Provenance Semirings: Idempotence, Absorption, Distributive Lattices, Boolean, and Viterbi

Foundational algebraic structures for provenance semirings, spanning additively/multiplicatively
idempotent and absorptive commutative semirings, the distributive lattice semiring bridge, the
initial two-element Boolean semiring, the unit-interval Viterbi semiring and its logarithmic
ring isomorphism with `MinTropical (WithTop NNReal)`, and nontrivial class-separation witnesses.

## Main declarations

* `ProvenanceSemiring.IsAddIdempotent`, `ProvenanceSemiring.IsMulIdempotent`,
  `ProvenanceSemiring.IsFullyIdempotent`, `ProvenanceSemiring.IsAbsorptive`,
  `ProvenanceSemiring.IsAbsorptive.toIsAddIdempotent`,
  `ProvenanceSemiring.IsAddIdempotent.finsetSum_union`,
  `ProvenanceSemiring.IsAddIdempotent.pow_add_self`: idempotence and absorption classes and
  arithmetic laws on semirings.
* `ProvenanceSemiring.LatticeSemiring`, `ProvenanceSemiring.LatticeSemiring.equivLattice`,
  `ProvenanceSemiring.toDistribLattice`, `ProvenanceSemiring.toBoundedOrder`,
  `ProvenanceSemiring.ringEquivLatticeSemiring`: correspondence between bounded distributive
  lattices and absorptive fully idempotent commutative semirings.
* `ProvenanceSemiring.BoolSemiring`, `ProvenanceSemiring.BoolSemiring.eq_zero_or_eq_one`,
  `ProvenanceSemiring.BoolSemiring.toIdempotentHom`,
  `ProvenanceSemiring.BoolSemiring.ringHom_ext`: two-element Boolean semiring and its universal
  property among additively idempotent commutative semirings.
* `ProvenanceSemiring.Viterbi`, `ProvenanceSemiring.Viterbi.mul_left_cancel`,
  `ProvenanceSemiring.Viterbi.mul_right_cancel`, `ProvenanceSemiring.Viterbi.finsetSum_le_iff`,
  `ProvenanceSemiring.Viterbi.exists_eq_finsetSum`, `ProvenanceSemiring.TropicalReal`,
  `ProvenanceSemiring.TropicalReal.finsetSum_ge_iff`,
  `ProvenanceSemiring.TropicalReal.exists_eq_finsetSum`,
  `ProvenanceSemiring.Viterbi.ringEquivTropical`: unit-interval Viterbi semiring and its
  base-`b` negative-logarithm ring isomorphism with `MinTropical (WithTop NNReal)`.
* `ProvenanceSemiring.exists_nontrivial_isAddIdempotent_not_isMulIdempotent`,
  `ProvenanceSemiring.exists_nontrivial_isFullyIdempotent_not_isAbsorptive`,
  `ProvenanceSemiring.exists_nontrivial_isAbsorptive_not_isMulIdempotent`: nontrivial
  separation witnesses among idempotence and absorption classes.

## References

* Erich Grädel, Lovro Mrkonjić, *Elementary equivalence versus isomorphism in semiring
  semantics*, arXiv:2102.05473 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProvenanceSemiring

section IdempotentAndAbsorptive

/-- Typeclass asserting additive idempotence `a + a = a`. -/
class IsAddIdempotent (K : Type*) [Add K] : Prop where
  /-- Addition is idempotent: `a + a = a`. -/
  add_idem : ∀ a : K, a + a = a

/-- Typeclass asserting multiplicative idempotence `a * a = a`. -/
class IsMulIdempotent (K : Type*) [Mul K] : Prop where
  /-- Multiplication is idempotent: `a * a = a`. -/
  mul_idem : ∀ a : K, a * a = a

/-- Typeclass asserting both additive and multiplicative idempotence. -/
class IsFullyIdempotent (K : Type*) [Add K] [Mul K] : Prop extends
  IsAddIdempotent K, IsMulIdempotent K

/-- Typeclass asserting multiplicative absorption into addition: `a + a * b = a`. -/
class IsAbsorptive (K : Type*) [Add K] [Mul K] : Prop where
  /-- Absorption law: `a + a * b = a`. -/
  add_mul_self : ∀ a b : K, a + a * b = a

/-- Simplification rule `a + a = a` in an additively idempotent structure. -/
@[simp]
theorem add_self_eq {K : Type*} [Add K] [IsAddIdempotent K] (a : K) : a + a = a :=
  IsAddIdempotent.add_idem a

/-- Simplification rule `a * a = a` in a multiplicatively idempotent structure. -/
@[simp]
theorem mul_self_eq {K : Type*} [Mul K] [IsMulIdempotent K] (a : K) : a * a = a :=
  IsMulIdempotent.mul_idem a

/-- Simplification rule `a + a * b = a` in an absorptive structure. -/
@[simp]
theorem add_mul_eq {K : Type*} [Add K] [Mul K] [IsAbsorptive K] (a b : K) :
    a + a * b = a :=
  IsAbsorptive.add_mul_self a b

/-- Simplification rule `a * b + a = a` in an absorptive commutative semiring. -/
@[simp]
theorem mul_add_eq {K : Type*} [CommSemiring K] [IsAbsorptive K] (a b : K) :
    a * b + a = a := by
  rw [add_comm, add_mul_eq]

/-- Simplification rule `a + b * a = a` in an absorptive commutative semiring. -/
@[simp]
theorem add_mul_left_eq {K : Type*} [CommSemiring K] [IsAbsorptive K] (a b : K) :
    a + b * a = a := by
  rw [mul_comm, add_mul_eq]

/-- Simplification rule `b * a + a = a` in an absorptive commutative semiring. -/
@[simp]
theorem mul_left_add_eq {K : Type*} [CommSemiring K] [IsAbsorptive K] (a b : K) :
    b * a + a = a := by
  rw [mul_comm, mul_add_eq]

/-- Positive natural scalar multiples collapse by additive idempotence: `(n + 1) • a = a`. -/
@[simp]
theorem succ_nsmul_eq_self {K : Type*} [AddCommMonoid K] [IsAddIdempotent K]
    (a : K) (n : ℕ) : (n + 1) • a = a := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, add_self_eq]

/-- Positive natural powers collapse by multiplicative idempotence: `a ^ (n + 1) = a`. -/
@[simp]
theorem pow_succ_eq_self {K : Type*} [Monoid K] [IsMulIdempotent K]
    (a : K) (n : ℕ) : a ^ (n + 1) = a := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, mul_self_eq]

/-- Every absorptive semiring is additively idempotent via `a + a = a + a * 1 = a`. -/
instance IsAbsorptive.toIsAddIdempotent {K : Type*} [Semiring K]
    [IsAbsorptive K] : IsAddIdempotent K where
  add_idem a := by simpa using add_mul_eq a (1 : K)

namespace IsAddIdempotent

/-- Inserting an index into a finite sum in an additively idempotent commutative monoid
unconditionally prepends the term without requiring disjointness. -/
theorem finsetSum_insert {ι K : Type*} [DecidableEq ι] [AddCommMonoid K] [IsAddIdempotent K]
    (i : ι) (s : Finset ι) (f : ι → K) :
    ∑ j ∈ insert i s, f j = f i + ∑ j ∈ s, f j := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi, ← Finset.add_sum_erase s f hi, ← add_assoc, add_self_eq]
  · exact Finset.sum_insert hi

/-- Finite sums over unions split as sums of partial sums in an additively idempotent
commutative monoid: `∑ i ∈ s₁ ∪ s₂, f i = (∑ i ∈ s₁, f i) + ∑ i ∈ s₂, f i`. -/
theorem finsetSum_union {ι K : Type*} [DecidableEq ι] [AddCommMonoid K] [IsAddIdempotent K]
    (s₁ s₂ : Finset ι) (f : ι → K) :
    ∑ i ∈ s₁ ∪ s₂, f i = (∑ i ∈ s₁, f i) + ∑ i ∈ s₂, f i := by
  induction s₁ using Finset.induction_on with
  | empty => simp
  | insert a s₁ _ ih =>
    rw [Finset.insert_union, finsetSum_insert, finsetSum_insert, ih, add_assoc]

/-- Positive powers preserve the absorption relation `a + b = a` in an additively idempotent
commutative semiring: `a ^ (n + 1) + b ^ (n + 1) = a ^ (n + 1)`. -/
theorem pow_add_self {K : Type*} [CommSemiring K]
    {a b : K} (h : a + b = a) (n : ℕ) :
    a ^ (n + 1) + b ^ (n + 1) = a ^ (n + 1) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have ha : a ^ (n + 2) + a ^ (n + 1) * b = a ^ (n + 2) := by
      calc a ^ (n + 2) + a ^ (n + 1) * b
          = a ^ (n + 1) * (a + b) := by ring
        _ = a ^ (n + 1) * a := by rw [h]
        _ = a ^ (n + 2) := by ring
    have hb : a ^ (n + 1) * b + b ^ (n + 2) = a ^ (n + 1) * b := by
      calc a ^ (n + 1) * b + b ^ (n + 2)
          = (a ^ (n + 1) + b ^ (n + 1)) * b := by ring
        _ = a ^ (n + 1) * b := by rw [ih]
    calc a ^ (n + 2) + b ^ (n + 2)
        = (a ^ (n + 2) + a ^ (n + 1) * b) + b ^ (n + 2) := by rw [ha]
      _ = a ^ (n + 2) + (a ^ (n + 1) * b + b ^ (n + 2)) := add_assoc _ _ _
      _ = a ^ (n + 2) + a ^ (n + 1) * b := by rw [hb]
      _ = a ^ (n + 2) := ha

end IsAddIdempotent

end IdempotentAndAbsorptive

section LatticeBridge

/-- Type wrapper viewing a bounded distributive lattice `(L, ⊔, ⊓, ⊥, ⊤)` as an absorptive,
fully idempotent commutative semiring with `+ = ⊔`, `* = ⊓`, `0 = ⊥`, and `1 = ⊤`. -/
@[ext]
structure LatticeSemiring (L : Type*) : Type _ where
  /-- Embed an element of `L` into `LatticeSemiring L`. -/
  ofLattice ::
  /-- Extract the underlying element of `L`. -/
  val : L

namespace LatticeSemiring

/-- Definitional projection of `ofLattice x` back to `L`. -/
@[simp]
theorem val_ofLattice {L : Type*} (x : L) : (ofLattice x).val = x :=
  rfl

/-- Definitional reconstruction of `x : LatticeSemiring L` from `x.val`. -/
@[simp]
theorem ofLattice_val {L : Type*} (x : LatticeSemiring L) : ofLattice x.val = x :=
  rfl

/-- Canonical equivalence `LatticeSemiring L ≃ L`. -/
def equivLattice {L : Type*} : LatticeSemiring L ≃ L where
  toFun := val
  invFun := ofLattice
  left_inv := ofLattice_val
  right_inv := val_ofLattice

/-- Forward evaluation of `LatticeSemiring.equivLattice`. -/
@[simp]
theorem equivLattice_apply {L : Type*} (x : LatticeSemiring L) : equivLattice x = x.val :=
  rfl

/-- Inverse evaluation of `LatticeSemiring.equivLattice`. -/
@[simp]
theorem equivLattice_symm_apply {L : Type*} (x : L) :
    equivLattice.symm x = ofLattice x :=
  rfl

instance instZero {L : Type*} [Bot L] : Zero (LatticeSemiring L) :=
  ⟨ofLattice ⊥⟩

instance instOne {L : Type*} [Top L] : One (LatticeSemiring L) :=
  ⟨ofLattice ⊤⟩

instance instAdd {L : Type*} [Max L] : Add (LatticeSemiring L) :=
  ⟨fun a b ↦ ofLattice (a.val ⊔ b.val)⟩

instance instMul {L : Type*} [Min L] : Mul (LatticeSemiring L) :=
  ⟨fun a b ↦ ofLattice (a.val ⊓ b.val)⟩

/-- Underlying lattice element of `0 : LatticeSemiring L` is `⊥`. -/
@[simp]
theorem zero_val {L : Type*} [Bot L] : (0 : LatticeSemiring L).val = ⊥ :=
  rfl

/-- Underlying lattice element of `1 : LatticeSemiring L` is `⊤`. -/
@[simp]
theorem one_val {L : Type*} [Top L] : (1 : LatticeSemiring L).val = ⊤ :=
  rfl

/-- Underlying lattice element of `a + b` in `LatticeSemiring L` is `a.val ⊔ b.val`. -/
@[simp]
theorem add_val {L : Type*} [Max L] (a b : LatticeSemiring L) :
    (a + b).val = a.val ⊔ b.val :=
  rfl

/-- Underlying lattice element of `a * b` in `LatticeSemiring L` is `a.val ⊓ b.val`. -/
@[simp]
theorem mul_val {L : Type*} [Min L] (a b : LatticeSemiring L) :
    (a * b).val = a.val ⊓ b.val :=
  rfl

/-- Commutative semiring structure on `LatticeSemiring L` for a bounded distributive lattice `L`. -/
instance instCommSemiring {L : Type*} [DistribLattice L] [BoundedOrder L] :
    CommSemiring (LatticeSemiring L) where
  add := (· + ·)
  add_assoc a b c := LatticeSemiring.ext (sup_assoc a.val b.val c.val)
  zero := 0
  zero_add a := LatticeSemiring.ext (bot_sup_eq a.val)
  add_zero a := LatticeSemiring.ext (sup_bot_eq a.val)
  nsmul := nsmulRec
  add_comm a b := LatticeSemiring.ext (sup_comm a.val b.val)
  mul := (· * ·)
  left_distrib a b c := LatticeSemiring.ext (inf_sup_left a.val b.val c.val)
  right_distrib a b c := LatticeSemiring.ext (inf_sup_right a.val b.val c.val)
  zero_mul a := LatticeSemiring.ext (bot_inf_eq a.val)
  mul_zero a := LatticeSemiring.ext (inf_bot_eq a.val)
  mul_assoc a b c := LatticeSemiring.ext (inf_assoc a.val b.val c.val)
  one := 1
  one_mul a := LatticeSemiring.ext (top_inf_eq a.val)
  mul_one a := LatticeSemiring.ext (inf_top_eq a.val)
  mul_comm a b := LatticeSemiring.ext (inf_comm a.val b.val)

/-- `LatticeSemiring L` satisfies absorption `a + a * b = a`. -/
instance instIsAbsorptive {L : Type*} [DistribLattice L] :
    IsAbsorptive (LatticeSemiring L) where
  add_mul_self a b := LatticeSemiring.ext (by simp)

/-- `LatticeSemiring L` is both additively and multiplicatively idempotent. -/
instance instIsFullyIdempotent {L : Type*} [DistribLattice L] :
    IsFullyIdempotent (LatticeSemiring L) where
  add_idem a := LatticeSemiring.ext (sup_idem a.val)
  mul_idem a := LatticeSemiring.ext (inf_idem a.val)

end LatticeSemiring

private theorem absorptive_distrib_add_mul {K : Type*} [CommSemiring K] [IsAbsorptive K]
    [IsFullyIdempotent K] (a b c : K) :
    (a + b) * (a + c) = a + b * c := by
  rw [add_mul, mul_add, mul_add, mul_self_eq, mul_comm b a, ← add_assoc, add_mul_eq, add_mul_eq]

/-- Every absorptive, fully idempotent commutative semiring `K` carries a canonical distributive
lattice structure with `a ≤ b ↔ a + b = b`, `a ⊔ b = a + b`, and `a ⊓ b = a * b`. -/
@[instance_reducible]
def toDistribLattice (K : Type*) [CommSemiring K] [IsAbsorptive K] [IsFullyIdempotent K] :
    DistribLattice K where
  le a b := a + b = b
  le_refl a := add_self_eq a
  le_trans a b c hab hbc := by
    calc a + c = a + (b + c) := by rw [hbc]
      _ = (a + b) + c := (add_assoc a b c).symm
      _ = b + c := by rw [hab]
      _ = c := hbc
  le_antisymm a b hab hba := by
    calc a = b + a := hba.symm
      _ = a + b := add_comm b a
      _ = b := hab
  sup a b := a + b
  le_sup_left a b := by
    calc a + (a + b) = (a + a) + b := (add_assoc a a b).symm
      _ = a + b := by rw [add_self_eq]
  le_sup_right a b := by
    calc b + (a + b) = a + (b + b) := add_left_comm b a b
      _ = a + b := by rw [add_self_eq]
  sup_le a b c hac hbc := by
    calc (a + b) + c = a + (b + c) := add_assoc a b c
      _ = a + c := by rw [hbc]
      _ = c := hac
  inf a b := a * b
  inf_le_left a b := mul_add_eq a b
  inf_le_right a b := mul_left_add_eq b a
  le_inf a b c hab hac := by
    calc a + b * c = (a + b) * (a + c) := (absorptive_distrib_add_mul a b c).symm
      _ = b * c := by rw [hab, hac]
  le_sup_inf a b c := by
    change (a + b) * (a + c) + (a + b * c) = a + b * c
    rw [absorptive_distrib_add_mul, add_self_eq]

/-- Order characterization `a ≤ b ↔ a + b = b` for `toDistribLattice K`. -/
theorem toDistribLattice_le_iff (K : Type*) [CommSemiring K] [IsAbsorptive K]
    [IsFullyIdempotent K] (a b : K) :
    (toDistribLattice K).le a b ↔ a + b = b :=
  Iff.rfl

/-- Every absorptive, fully idempotent commutative semiring `K` forms a bounded order with bottom
`0` and top `1` under `toDistribLattice K`. -/
@[instance_reducible]
def toBoundedOrder (K : Type*) [CommSemiring K] [IsAbsorptive K] [IsFullyIdempotent K] :
    @BoundedOrder K (toDistribLattice K).toLE :=
  let _ := toDistribLattice K
  { top := 1
    le_top := fun a ↦ by
      change a + 1 = 1
      rw [add_comm]
      simpa using add_mul_eq (1 : K) a
    bot := 0
    bot_le := fun a ↦ zero_add a }

/-- Canonical semiring isomorphism `K ≃+* LatticeSemiring K` for any absorptive, fully
idempotent commutative semiring `K`. -/
def ringEquivLatticeSemiring (K : Type*) [CommSemiring K] [IsAbsorptive K]
    [IsFullyIdempotent K] :
    @RingEquiv K (LatticeSemiring K) inferInstance
      (@LatticeSemiring.instMul K (toDistribLattice K).toMin)
      inferInstance
      (@LatticeSemiring.instAdd K (toDistribLattice K).toMax) :=
  @RingEquiv.mk K (LatticeSemiring K) inferInstance
    (@LatticeSemiring.instMul K (toDistribLattice K).toMin)
    inferInstance
    (@LatticeSemiring.instAdd K (toDistribLattice K).toMax)
    ⟨LatticeSemiring.ofLattice, LatticeSemiring.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)

/-- Forward evaluation of `ringEquivLatticeSemiring K`. -/
@[simp]
theorem ringEquivLatticeSemiring_apply (K : Type*) [CommSemiring K] [IsAbsorptive K]
    [IsFullyIdempotent K] (a : K) :
    (ringEquivLatticeSemiring K a).val = a :=
  rfl

/-- Inverse evaluation of `ringEquivLatticeSemiring K`. -/
@[simp]
theorem ringEquivLatticeSemiring_symm_apply (K : Type*) [CommSemiring K] [IsAbsorptive K]
    [IsFullyIdempotent K] (a : LatticeSemiring K) :
    (@RingEquiv.symm K (LatticeSemiring K) inferInstance
      (@LatticeSemiring.instMul K (toDistribLattice K).toMin) inferInstance
      (@LatticeSemiring.instAdd K (toDistribLattice K).toMax)
      (ringEquivLatticeSemiring K)) a = a.val :=
  rfl

end LatticeBridge

section BooleanSemiring

/-- The two-element Boolean semiring `𝔹 = ({false, true}, ||, &&, false, true)`. -/
@[ext]
structure BoolSemiring : Type where
  /-- Underlying Boolean value. -/
  toBool : Bool
  deriving DecidableEq

namespace BoolSemiring

/-- Eta simplification for `BoolSemiring`. -/
@[simp]
theorem mk_toBool (b : BoolSemiring) : ⟨b.toBool⟩ = b :=
  rfl

/-- Projection simplification for `BoolSemiring.mk`. -/
@[simp]
theorem toBool_mk (b : Bool) : (⟨b⟩ : BoolSemiring).toBool = b :=
  rfl

instance instZero : Zero BoolSemiring :=
  ⟨⟨false⟩⟩

instance instOne : One BoolSemiring :=
  ⟨⟨true⟩⟩

instance instAdd : Add BoolSemiring :=
  ⟨fun a b ↦ ⟨a.toBool || b.toBool⟩⟩

instance instMul : Mul BoolSemiring :=
  ⟨fun a b ↦ ⟨a.toBool && b.toBool⟩⟩

/-- Underlying Boolean value of `0 : BoolSemiring` is `false`. -/
@[simp]
theorem zero_toBool : (0 : BoolSemiring).toBool = false :=
  rfl

/-- Underlying Boolean value of `1 : BoolSemiring` is `true`. -/
@[simp]
theorem one_toBool : (1 : BoolSemiring).toBool = true :=
  rfl

/-- Underlying Boolean value of `a + b` in `BoolSemiring` is `a.toBool || b.toBool`. -/
@[simp]
theorem add_toBool (a b : BoolSemiring) : (a + b).toBool = (a.toBool || b.toBool) :=
  rfl

/-- Underlying Boolean value of `a * b` in `BoolSemiring` is `a.toBool && b.toBool`. -/
@[simp]
theorem mul_toBool (a b : BoolSemiring) : (a * b).toBool = (a.toBool && b.toBool) :=
  rfl

/-- `⟨false⟩` is `0` in `BoolSemiring`. -/
@[simp]
theorem mk_false : (⟨false⟩ : BoolSemiring) = 0 :=
  rfl

/-- `⟨true⟩` is `1` in `BoolSemiring`. -/
@[simp]
theorem mk_true : (⟨true⟩ : BoolSemiring) = 1 :=
  rfl

instance instFintype : Fintype BoolSemiring :=
  Fintype.ofEquiv Bool ⟨BoolSemiring.mk, BoolSemiring.toBool, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- `BoolSemiring` has cardinality `2`. -/
@[simp]
theorem card_eq : Fintype.card BoolSemiring = 2 :=
  rfl

instance instCommSemiring : CommSemiring BoolSemiring where
  add := (· + ·)
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  zero := 0
  zero_add := by rintro ⟨a⟩; cases a <;> rfl
  add_zero := by rintro ⟨a⟩; cases a <;> rfl
  nsmul := nsmulRec
  add_comm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl
  mul := (· * ·)
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  zero_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_zero := by rintro ⟨a⟩; cases a <;> rfl
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one := 1
  one_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_one := by rintro ⟨a⟩; cases a <;> rfl
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

instance instLinearOrder : LinearOrder BoolSemiring :=
  LinearOrder.lift' BoolSemiring.toBool (fun _ _ h ↦ BoolSemiring.ext h)

/-- Order characterization `a ≤ b ↔ a.toBool ≤ b.toBool` on `BoolSemiring`. -/
@[simp]
theorem le_iff (a b : BoolSemiring) : a ≤ b ↔ a.toBool ≤ b.toBool :=
  Iff.rfl

/-- Strict order characterization `a < b ↔ a.toBool < b.toBool` on `BoolSemiring`. -/
@[simp]
theorem lt_iff (a b : BoolSemiring) : a < b ↔ a.toBool < b.toBool :=
  Iff.rfl

instance instBoundedOrder : BoundedOrder BoolSemiring where
  top := 1
  le_top := by rintro ⟨a⟩; cases a <;> decide
  bot := 0
  bot_le := by rintro ⟨a⟩; cases a <;> decide

instance instIsAbsorptive : IsAbsorptive BoolSemiring where
  add_mul_self := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

instance instIsFullyIdempotent : IsFullyIdempotent BoolSemiring where
  add_idem := by rintro ⟨a⟩; cases a <;> rfl
  mul_idem := by rintro ⟨a⟩; cases a <;> rfl

instance instNontrivial : Nontrivial BoolSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

/-- Dichotomy: every element of `BoolSemiring` is either `0` or `1`. -/
theorem eq_zero_or_eq_one (b : BoolSemiring) : b = 0 ∨ b = 1 := by
  cases b with
  | mk b => cases b <;> simp

/-- Initiality of `BoolSemiring`: for any additively idempotent commutative semiring `K`, there
is a canonical semiring homomorphism `BoolSemiring →+* K` sending `0 ↦ 0` and `1 ↦ 1`. -/
def toIdempotentHom (K : Type*) [CommSemiring K] [IsAddIdempotent K] :
    BoolSemiring →+* K where
  toFun b := if b.toBool then 1 else 0
  map_one' := by simp
  map_mul' a b := by
    cases a with
    | mk a =>
      cases b with
      | mk b => cases a <;> cases b <;> simp
  map_zero' := by simp
  map_add' a b := by
    cases a with
    | mk a =>
      cases b with
      | mk b => cases a <;> cases b <;> simp

/-- `BoolSemiring.toIdempotentHom K` maps `0` to `0`. -/
@[simp]
theorem toIdempotentHom_apply_zero (K : Type*) [CommSemiring K] [IsAddIdempotent K] :
    toIdempotentHom K 0 = 0 :=
  rfl

/-- `BoolSemiring.toIdempotentHom K` maps `1` to `1`. -/
@[simp]
theorem toIdempotentHom_apply_one (K : Type*) [CommSemiring K] [IsAddIdempotent K] :
    toIdempotentHom K 1 = 1 :=
  rfl

/-- `BoolSemiring.toIdempotentHom K` maps `⟨false⟩` to `0`. -/
@[simp]
theorem toIdempotentHom_apply_false (K : Type*) [CommSemiring K] [IsAddIdempotent K] :
    toIdempotentHom K ⟨false⟩ = 0 :=
  rfl

/-- `BoolSemiring.toIdempotentHom K` maps `⟨true⟩` to `1`. -/
@[simp]
theorem toIdempotentHom_apply_true (K : Type*) [CommSemiring K] [IsAddIdempotent K] :
    toIdempotentHom K ⟨true⟩ = 1 :=
  rfl

/-- Uniqueness of semiring homomorphisms out of `BoolSemiring`. -/
@[ext]
theorem ringHom_ext {K : Type*} [NonAssocSemiring K] {f g : BoolSemiring →+* K} :
    f = g := by
  ext b
  rcases eq_zero_or_eq_one b with rfl | rfl <;> simp

end BoolSemiring

end BooleanSemiring

section ViterbiAndTropical

/-- The unit-interval Viterbi provenance semiring `([0, 1], max, *, 0, 1)`. -/
@[ext]
structure Viterbi : Type where
  /-- Underlying real probability/score in `[0, 1]`. -/
  val : ℝ
  /-- Lower bound `0 ≤ val`. -/
  nonneg : 0 ≤ val
  /-- Upper bound `val ≤ 1`. -/
  le_one : val ≤ 1

namespace Viterbi

noncomputable instance instZero : Zero Viterbi :=
  ⟨⟨0, le_rfl, zero_le_one⟩⟩

noncomputable instance instOne : One Viterbi :=
  ⟨⟨1, zero_le_one, le_rfl⟩⟩

noncomputable instance instAdd : Add Viterbi :=
  ⟨fun a b ↦ ⟨max a.val b.val, le_max_of_le_left a.nonneg, max_le a.le_one b.le_one⟩⟩

noncomputable instance instMul : Mul Viterbi :=
  ⟨fun a b ↦ ⟨a.val * b.val, mul_nonneg a.nonneg b.nonneg, by
    calc a.val * b.val ≤ a.val * 1 := mul_le_mul_of_nonneg_left b.le_one a.nonneg
      _ = a.val := mul_one a.val
      _ ≤ 1 := a.le_one⟩⟩

/-- Underlying real value of `0 : Viterbi` is `0`. -/
@[simp]
theorem zero_val : (0 : Viterbi).val = 0 :=
  rfl

/-- Underlying real value of `1 : Viterbi` is `1`. -/
@[simp]
theorem one_val : (1 : Viterbi).val = 1 :=
  rfl

/-- Underlying real value of `a + b` in `Viterbi` is `max a.val b.val`. -/
@[simp]
theorem add_val (a b : Viterbi) : (a + b).val = max a.val b.val :=
  rfl

/-- Underlying real value of `a * b` in `Viterbi` is `a.val * b.val`. -/
@[simp]
theorem mul_val (a b : Viterbi) : (a * b).val = a.val * b.val :=
  rfl

/-- Equality with `0` for `Viterbi.mk`. -/
@[simp]
theorem mk_eq_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (⟨x, hx0, hx1⟩ : Viterbi) = 0 ↔ x = 0 :=
  Viterbi.ext_iff

/-- Equality with `1` for `Viterbi.mk`. -/
@[simp]
theorem mk_eq_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (⟨x, hx0, hx1⟩ : Viterbi) = 1 ↔ x = 1 :=
  Viterbi.ext_iff

noncomputable instance instCommSemiring : CommSemiring Viterbi where
  add := (· + ·)
  add_assoc a b c := Viterbi.ext (max_assoc a.val b.val c.val)
  zero := 0
  zero_add a := Viterbi.ext (max_eq_right a.nonneg)
  add_zero a := Viterbi.ext (max_eq_left a.nonneg)
  nsmul := nsmulRec
  add_comm a b := Viterbi.ext (max_comm a.val b.val)
  mul := (· * ·)
  left_distrib a b c := Viterbi.ext (mul_max_of_nonneg b.val c.val a.nonneg)
  right_distrib a b c := Viterbi.ext (max_mul_of_nonneg a.val b.val c.nonneg)
  zero_mul a := Viterbi.ext (zero_mul a.val)
  mul_zero a := Viterbi.ext (mul_zero a.val)
  mul_assoc a b c := Viterbi.ext (mul_assoc a.val b.val c.val)
  one := 1
  one_mul a := Viterbi.ext (one_mul a.val)
  mul_one a := Viterbi.ext (mul_one a.val)
  mul_comm a b := Viterbi.ext (mul_comm a.val b.val)

/-- Underlying real value of `a ^ n` in `Viterbi` is `a.val ^ n`. -/
@[simp]
theorem pow_val (a : Viterbi) (n : ℕ) : (a ^ n).val = a.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

noncomputable instance instLinearOrder : LinearOrder Viterbi :=
  LinearOrder.lift' Viterbi.val (fun _ _ h ↦ Viterbi.ext h)

/-- Order characterization `a ≤ b ↔ a.val ≤ b.val` on `Viterbi`. -/
@[simp]
theorem le_iff (a b : Viterbi) : a ≤ b ↔ a.val ≤ b.val :=
  Iff.rfl

/-- Strict order characterization `a < b ↔ a.val < b.val` on `Viterbi`. -/
@[simp]
theorem lt_iff (a b : Viterbi) : a < b ↔ a.val < b.val :=
  Iff.rfl

noncomputable instance instBoundedOrder : BoundedOrder Viterbi where
  top := 1
  le_top a := a.le_one
  bot := 0
  bot_le a := a.nonneg

instance instIsAddIdempotent : IsAddIdempotent Viterbi where
  add_idem a := Viterbi.ext (max_self a.val)

instance instIsAbsorptive : IsAbsorptive Viterbi where
  add_mul_self a b := Viterbi.ext (max_eq_left (mul_le_of_le_one_right a.nonneg b.le_one))

instance instNontrivial : Nontrivial Viterbi :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg Viterbi.val h)⟩⟩

/-- Positivity of `a.val` in `Viterbi` is equivalent to `a ≠ 0`. -/
@[simp]
theorem val_pos_iff {a : Viterbi} : 0 < a.val ↔ a ≠ 0 := by
  rw [lt_iff_le_and_ne]
  simp [a.nonneg, ne_comm, Viterbi.ext_iff]

/-- Left cancellation by nonzero elements in `Viterbi`. -/
theorem mul_left_cancel {a b c : Viterbi} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have ha' : a.val ≠ 0 := fun h0 ↦ ha (Viterbi.ext h0)
  exact Viterbi.ext (_root_.mul_left_cancel₀ ha' (congrArg val h))

/-- Right cancellation by nonzero elements in `Viterbi`. -/
theorem mul_right_cancel {a b c : Viterbi} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  rw [mul_comm a c, mul_comm b c] at h
  exact mul_left_cancel hc h

/-- Universal upper bound characterization for finite sums in `Viterbi`:
`∑ i ∈ s, f i ≤ c ↔ ∀ i ∈ s, f i ≤ c`. -/
theorem finsetSum_le_iff {ι : Type*} {s : Finset ι} {f : ι → Viterbi} {c : Viterbi} :
    ∑ i ∈ s, f i ≤ c ↔ ∀ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [c.nonneg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.forall_mem_insert, ← ih]
    simp [max_le_iff]

/-- Every nonempty finite sum in `Viterbi` attains its value at some summand. -/
theorem exists_eq_finsetSum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → Viterbi) :
    ∃ i ∈ s, ∑ j ∈ s, f j = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, Finset.mem_singleton_self a, by simp⟩
    · obtain ⟨i, his, hi⟩ := ih hs'
      rw [Finset.sum_insert ha, hi]
      rcases le_total (f a) (f i) with h | h
      · exact ⟨i, Finset.mem_insert_of_mem his, Viterbi.ext (max_eq_right h)⟩
      · exact ⟨a, Finset.mem_insert_self a s, Viterbi.ext (max_eq_left h)⟩

end Viterbi

/-- Extended min-tropical semiring over `NNReal`. -/
abbrev TropicalReal : Type :=
  MinTropical (WithTop NNReal)

namespace TropicalReal

/-- Universal lower bound characterization for finite sums in `TropicalReal`:
`c ≤ ∑ i ∈ s, f i ↔ ∀ i ∈ s, c ≤ f i`. -/
theorem finsetSum_ge_iff {ι : Type*} {s : Finset ι} {f : ι → TropicalReal} {c : TropicalReal} :
    c ≤ ∑ i ∈ s, f i ↔ ∀ i ∈ s, c ≤ f i :=
  IdempotentSemiring.le_tsum_iff

/-- Every nonempty finite sum in `TropicalReal` attains its value at some summand. -/
theorem exists_eq_finsetSum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → TropicalReal) :
    ∃ i ∈ s, ∑ j ∈ s, f j = f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨a, Finset.mem_singleton_self a, by simp⟩
    · obtain ⟨i, his, hi⟩ := ih hs'
      rw [Finset.sum_insert ha, hi]
      rcases le_total (f a) (f i) with h | h
      · exact ⟨a, Finset.mem_insert_self a s, IdempotentSemiring.add_eq_left h⟩
      · exact ⟨i, Finset.mem_insert_of_mem his, IdempotentSemiring.add_eq_right h⟩

end TropicalReal

namespace Viterbi

private theorem toTropicalFun_antitone (b : ℝ) (hb : 1 < b) :
    Antitone (fun x : Viterbi ↦
      if x = 0 then (0 : MinTropical (WithTop NNReal))
      else MinTropical.trop ((NNReal.mk (-Real.log x.val / Real.log b)
        (div_nonneg (neg_nonneg.mpr (Real.log_nonpos x.nonneg x.le_one))
          (Real.log_nonneg hb.le))) : WithTop NNReal)) := by
  intro x y hxy
  by_cases hy : y = 0
  · subst hy
    have hx : x = 0 := le_antisymm hxy x.nonneg
    subst hx
    exact le_rfl
  · by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte, hy, ← MinTropical.trop_top]
      exact le_top
    · simp only [hx, ↓reduceIte, hy]
      rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, MinTropical.untrop_trop,
        WithTop.coe_le_coe, ← NNReal.coe_le_coe]
      have hx_pos : 0 < x.val := val_pos_iff.mpr hx
      have hlog_pos : 0 < Real.log b := Real.log_pos hb
      exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hx_pos hxy)) hlog_pos.le

/-- Base-`b` negative-logarithm ring isomorphism `Viterbi ≃+* MinTropical (WithTop NNReal)`
for any base `b > 1`, mapping `0 ↦ trop ⊤` and positive `x ↦ trop (-log x / log b)`. -/
noncomputable def ringEquivTropical (b : ℝ) (hb : 1 < b) :
    Viterbi ≃+* MinTropical (WithTop NNReal) where
  toFun x :=
    if x = 0 then MinTropical.trop ⊤
    else MinTropical.trop ((NNReal.mk (-Real.log x.val / Real.log b)
      (div_nonneg (neg_nonneg.mpr (Real.log_nonpos x.nonneg x.le_one))
        (Real.log_nonneg hb.le))) : WithTop NNReal)
  invFun y :=
    WithTop.recTopCoe 0 (fun r : NNReal ↦
      ⟨b ^ (-(r : ℝ)), Real.rpow_nonneg (by linarith) _,
        Real.rpow_le_one_of_one_le_of_nonpos hb.le (neg_nonpos.mpr r.coe_nonneg)⟩)
      (MinTropical.untrop y)
  left_inv x := by
    by_cases hx : x = 0
    · subst hx
      simp
    · have hx_pos : 0 < x.val := val_pos_iff.mpr hx
      apply Viterbi.ext
      simp only [hx, ↓reduceIte, MinTropical.untrop_trop, WithTop.recTopCoe_coe]
      change b ^ (-(-Real.log x.val / Real.log b)) = x.val
      rw [neg_div, neg_neg]
      exact Real.rpow_logb (by linarith) hb.ne' hx_pos
  right_inv y := by
    apply MinTropical.untrop_injective
    cases hy : MinTropical.untrop y with
    | top =>
      dsimp only
      rw [hy, WithTop.recTopCoe_top]
      simp
    | coe r =>
      have hpos : 0 < b ^ (-(r : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
      have hne : (⟨b ^ (-(r : ℝ)), Real.rpow_nonneg (by linarith) _,
          Real.rpow_le_one_of_one_le_of_nonpos hb.le (neg_nonpos.mpr r.coe_nonneg)⟩ :
          Viterbi) ≠ 0 :=
        val_pos_iff.mp hpos
      dsimp only
      rw [hy, WithTop.recTopCoe_coe]
      simp only [hne, ↓reduceIte, MinTropical.untrop_trop]
      congr 1
      ext
      have hlog : Real.log b ≠ 0 := (Real.log_pos hb).ne'
      change -Real.log (b ^ (-(r : ℝ))) / Real.log b = (r : ℝ)
      rw [Real.log_rpow (by linarith)]
      field_simp
  map_mul' x y := by
    apply MinTropical.untrop_injective
    by_cases hx : x = 0
    · subst hx
      simp
    · by_cases hy : y = 0
      · subst hy
        simp
      · have hx_pos : 0 < x.val := val_pos_iff.mpr hx
        have hy_pos : 0 < y.val := val_pos_iff.mpr hy
        have hxy : x * y ≠ 0 := val_pos_iff.mp (mul_pos hx_pos hy_pos)
        simp only [hxy, ↓reduceIte, hx, hy, MinTropical.untrop_mul, MinTropical.untrop_trop,
          ← WithTop.coe_add, WithTop.coe_inj]
        apply NNReal.coe_injective
        simp only [NNReal.coe_add]
        change -Real.log (x.val * y.val) / Real.log b =
          -Real.log x.val / Real.log b + -Real.log y.val / Real.log b
        rw [Real.log_mul hx_pos.ne' hy_pos.ne']
        ring
  map_add' x y := by
    rcases le_total x y with hxy | hyx
    · have hadd : x + y = y := Viterbi.ext (max_eq_right hxy)
      have htrop := IdempotentSemiring.add_eq_right (toTropicalFun_antitone b hb hxy)
      rw [hadd]
      exact htrop.symm
    · have hadd : x + y = x := Viterbi.ext (max_eq_left hyx)
      have htrop := IdempotentSemiring.add_eq_left (toTropicalFun_antitone b hb hyx)
      rw [hadd]
      exact htrop.symm

/-- Forward evaluation of `Viterbi.ringEquivTropical`. -/
@[simp]
theorem ringEquivTropical_apply (b : ℝ) (hb : 1 < b) (x : Viterbi) :
    ringEquivTropical b hb x =
      if x = 0 then 0
      else MinTropical.trop ((NNReal.mk (-Real.log x.val / Real.log b)
        (div_nonneg (neg_nonneg.mpr (Real.log_nonpos x.nonneg x.le_one))
          (Real.log_nonneg hb.le))) : WithTop NNReal) := by
  by_cases hx : x = 0
  · subst hx
    rfl
  · simp [ringEquivTropical, hx]

/-- Forward evaluation of `Viterbi.ringEquivTropical` at `0`. -/
theorem ringEquivTropical_apply_zero (b : ℝ) (hb : 1 < b) :
    ringEquivTropical b hb 0 = MinTropical.trop ⊤ := by
  simp

/-- Forward evaluation of `Viterbi.ringEquivTropical` at a nonzero element `x : Viterbi`. -/
theorem ringEquivTropical_apply_of_ne_zero (b : ℝ) (hb : 1 < b) {x : Viterbi} (hx : x ≠ 0) :
    ringEquivTropical b hb x =
      MinTropical.trop ((NNReal.mk (-Real.log x.val / Real.log b)
        (div_nonneg (neg_nonneg.mpr (Real.log_nonpos x.nonneg x.le_one))
          (Real.log_nonneg hb.le))) : WithTop NNReal) := by
  simp [hx]

/-- Inverse evaluation of `Viterbi.ringEquivTropical` on finite elements `MinTropical.trop r`. -/
theorem ringEquivTropical_symm_apply_coe (b : ℝ) (hb : 1 < b) (r : NNReal) :
    (ringEquivTropical b hb).symm (MinTropical.trop (r : WithTop NNReal)) =
      ⟨b ^ (-(r : ℝ)), Real.rpow_nonneg (by linarith) _,
        Real.rpow_le_one_of_one_le_of_nonpos hb.le (neg_nonpos.mpr r.coe_nonneg)⟩ :=
  rfl

/-- Inverse evaluation of `Viterbi.ringEquivTropical` at `MinTropical.trop ⊤`. -/
theorem ringEquivTropical_symm_apply_top (b : ℝ) (hb : 1 < b) :
    (ringEquivTropical b hb).symm (MinTropical.trop (⊤ : WithTop NNReal)) = 0 :=
  rfl

/-- General inverse evaluation formula for `Viterbi.ringEquivTropical`. -/
theorem ringEquivTropical_symm_apply (b : ℝ) (hb : 1 < b) (y : MinTropical (WithTop NNReal)) :
    (ringEquivTropical b hb).symm y =
      WithTop.recTopCoe 0 (fun r : NNReal ↦
        ⟨b ^ (-(r : ℝ)), Real.rpow_nonneg (by linarith) _,
          Real.rpow_le_one_of_one_le_of_nonpos hb.le (neg_nonpos.mpr r.coe_nonneg)⟩)
        (MinTropical.untrop y) :=
  rfl

end Viterbi

end ViterbiAndTropical

section ClassSeparations

private theorem viterbi_not_isMulIdempotent : ¬ IsMulIdempotent Viterbi := by
  intro h
  have hhalf : ((⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : Viterbi) *
      ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩) =
      ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ :=
    h.mul_idem _
  have hval := congrArg Viterbi.val hhalf
  simp only [Viterbi.mul_val] at hval
  norm_num at hval

private structure ThreeIdemSemiring : Type where
  val : Fin 3
  deriving DecidableEq

private instance : Zero ThreeIdemSemiring :=
  ⟨⟨0⟩⟩

private instance : One ThreeIdemSemiring :=
  ⟨⟨1⟩⟩

private instance : Add ThreeIdemSemiring :=
  ⟨fun a b ↦ ⟨max a.val b.val⟩⟩

private instance : Mul ThreeIdemSemiring :=
  ⟨fun a b ↦ ⟨if a.val = 0 ∨ b.val = 0 then 0 else max a.val b.val⟩⟩

private instance : CommSemiring ThreeIdemSemiring where
  add := (· + ·)
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  zero := 0
  zero_add := by rintro ⟨a⟩; fin_cases a <;> rfl
  add_zero := by rintro ⟨a⟩; fin_cases a <;> rfl
  nsmul := nsmulRec
  add_comm := by rintro ⟨a⟩ ⟨b⟩; fin_cases a <;> fin_cases b <;> rfl
  mul := (· * ·)
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  zero_mul := by rintro ⟨a⟩; fin_cases a <;> rfl
  mul_zero := by rintro ⟨a⟩; fin_cases a <;> rfl
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl
  one := 1
  one_mul := by rintro ⟨a⟩; fin_cases a <;> rfl
  mul_one := by rintro ⟨a⟩; fin_cases a <;> rfl
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; fin_cases a <;> fin_cases b <;> rfl

private instance : Nontrivial ThreeIdemSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

private instance : IsFullyIdempotent ThreeIdemSemiring where
  add_idem := by rintro ⟨a⟩; fin_cases a <;> rfl
  mul_idem := by rintro ⟨a⟩; fin_cases a <;> rfl

/-- Nontrivial separation witness: there exists a nontrivial commutative semiring (`Viterbi`)
that is additively idempotent but not multiplicatively idempotent. -/
theorem exists_nontrivial_isAddIdempotent_not_isMulIdempotent :
    ∃ (K : Type) (_ : CommSemiring K) (_ : Nontrivial K) (_ : IsAddIdempotent K),
      ¬ IsMulIdempotent K :=
  ⟨Viterbi, inferInstance, inferInstance, inferInstance, viterbi_not_isMulIdempotent⟩

/-- Nontrivial separation witness: there exists a nontrivial commutative semiring (the 3-element
semiring on `Fin 3` with `+ = max`, `0 * _ = 0`, `1 * x = x`, and `2 * 2 = 2`) that is both
additively and multiplicatively idempotent (`IsFullyIdempotent`), yet not absorptive. -/
theorem exists_nontrivial_isFullyIdempotent_not_isAbsorptive :
    ∃ (K : Type) (_ : CommSemiring K) (_ : Nontrivial K) (_ : IsFullyIdempotent K),
      ¬ IsAbsorptive K := by
  refine ⟨ThreeIdemSemiring, inferInstance, inferInstance, inferInstance, fun h ↦ ?_⟩
  have habs := h.add_mul_self ⟨1⟩ ⟨2⟩
  revert habs
  decide

/-- Nontrivial separation witness: there exists a nontrivial commutative semiring (`Viterbi`)
that is absorptive (hence additively idempotent) but not multiplicatively idempotent. -/
theorem exists_nontrivial_isAbsorptive_not_isMulIdempotent :
    ∃ (K : Type) (_ : CommSemiring K) (_ : Nontrivial K) (_ : IsAbsorptive K),
      ¬ IsMulIdempotent K :=
  ⟨Viterbi, inferInstance, inferInstance, inferInstance, viterbi_not_isMulIdempotent⟩

end ClassSeparations

end ProvenanceSemiring
