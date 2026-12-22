module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Defs
public import PaperLib.Algebra.Semiring.AdditivelyIdempotent

import Mathlib.Data.Fintype.Powerset

/-!
# Full and Nonempty Power Semirings

This module defines the *full power semiring* `PowerSemiring S` (subsets of `S` under set union `+`
and pointwise set multiplication `*`) and the *nonempty power semiring* `NonemptyPowerSemiring S`
(nonempty subsets of `S` under set union `+` and pointwise set multiplication `*`) for semigroups
`S`, together with their `SetLike` and `PartialOrder` structure, cardinality formulas, natural
order characterization, canonical `addIdempSemiring`-embedding
`NonemptyPowerSemiring S ↪[addIdempSemiring] PowerSemiring S`, induced variety inclusion, and the
multiplicative semigroup isomorphism `NonemptyPowerSemiring S ≃* PowerSemigroup S`.

Wrapping `toSet : Set S` in `PowerSemiring S` isolates union-based addition `X + Y = X ∪ Y` from
Mathlib's scoped pointwise `Set.add` (`X + Y = {x + y | x ∈ X, y ∈ Y}`), preventing instance
clashes whenever `S` itself carries an `Add` instance.

## Main declarations

- `PowerSemiring`, `PowerSemiring.singleton`, `PowerSemiring.empty`, `PowerSemiring.univ`,
  `PowerSemiring.equivSet`, `PowerSemiring.card_eq`, `PowerSemiring.instAddIdempSemiring`,
  `PowerSemiring.natLE_iff_le`, `PowerSemiring.instCommSemigroup`: full power semiring carrier,
  special subsets, equivalence with `Set S`, cardinality `2 ^ Fintype.card S`, and
  `AddIdempSemiring` structure.
- `NonemptyPowerSemiring`, `NonemptyPowerSemiring.mk`, `NonemptyPowerSemiring.singleton`,
  `NonemptyPowerSemiring.univ`, `NonemptyPowerSemiring.card_eq`,
  `NonemptyPowerSemiring.instAddIdempSemiring`, `NonemptyPowerSemiring.natLE_iff_le`,
  `NonemptyPowerSemiring.instCommSemigroup`: nonempty power semiring carrier (`Subtype` of
  `PowerSemiring S`), special subsets, cardinality `2 ^ Fintype.card S - 1`, and
  `AddIdempSemiring` structure.
- `NonemptyPowerSemiring.toPowerSemiringEmb`,
  `NonemptyPowerSemiring.finEqTheory_powerSemiring_subset`,
  `NonemptyPowerSemiring.bundled_mem_variety_powerSemiring`,
  `NonemptyPowerSemiring.variety_subset_variety_powerSemiring`,
  `NonemptyPowerSemiring.mulEquivPowerSemigroup`: canonical `addIdempSemiring`-embedding into
  `PowerSemiring S`, generated variety inclusion, and multiplicative isomorphism with
  `PowerSemigroup S`.

## References

* Lili Wang, Qingrui Yin, Aifa Wang, *The strong nonfinite basis property of $S_7$*,
  arXiv:2610.13980 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u
open FirstOrder FirstOrder.Language

/-! ### Full Power Semiring Carrier and Operations -/

/-- The full power carrier `𝒫(S)` of subsets of `S`, wrapped as a single-field structure so that
addition as set union `X ∪ Y` never clashes with Mathlib's scoped pointwise `Set.add` when `S`
carries an addition. -/
structure PowerSemiring (S : Type u) : Type u where
  /-- Underlying subset of `S`. -/
  toSet : Set S

namespace PowerSemiring

section Carrier
variable {S : Type u}

/-- `SetLike` instance identifying each element of `PowerSemiring S` with its underlying subset
`toSet : Set S`. -/
instance instSetLike : SetLike (PowerSemiring S) S where
  coe := PowerSemiring.toSet
  coe_injective := fun ⟨_⟩ ⟨_⟩ h ↦ congrArg PowerSemiring.mk h

/-- Partial order on `PowerSemiring S` given by subset inclusion. -/
instance instPartialOrder : PartialOrder (PowerSemiring S) := .ofSetLike (PowerSemiring S)

/-- Two elements of `PowerSemiring S` are equal iff they contain the same elements of `S`. -/
@[ext] theorem ext {X Y : PowerSemiring S} (h : ∀ x : S, x ∈ X ↔ x ∈ Y) : X = Y := SetLike.ext h

@[simp, grind =] theorem coe_mk (s : Set S) : ((⟨s⟩ : PowerSemiring S) : Set S) = s := rfl

@[simp, grind =] theorem toSet_eq_coe (X : PowerSemiring S) : X.toSet = (X : Set S) := rfl

@[simp, grind =] theorem mem_mk {s : Set S} {x : S} : x ∈ (⟨s⟩ : PowerSemiring S) ↔ x ∈ s := Iff.rfl

@[simp] theorem mk_coe (X : PowerSemiring S) : (⟨(X : Set S)⟩ : PowerSemiring S) = X := rfl

theorem le_iff_subset {X Y : PowerSemiring S} : X ≤ Y ↔ (X : Set S) ⊆ (Y : Set S) := Iff.rfl

/-- Canonical equivalence between `PowerSemiring S` and `Set S`. -/
def equivSet (S : Type u) : PowerSemiring S ≃ Set S :=
  ⟨fun X ↦ X, fun s ↦ ⟨s⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem equivSet_def (S : Type u) :
    (equivSet S).toFun = (SetLike.coe : PowerSemiring S → Set S) := rfl

@[simp, grind =] theorem equivSet_apply (X : PowerSemiring S) : equivSet S X = (X : Set S) := rfl

@[simp, grind =] theorem equivSet_symm_apply (s : Set S) : (equivSet S).symm s = ⟨s⟩ := rfl

/-- The empty subset `∅` as an element of `PowerSemiring S`. -/
def empty : PowerSemiring S := ⟨∅⟩

theorem empty_def : (empty : PowerSemiring S) = ⟨∅⟩ := rfl

@[simp, grind =] theorem coe_empty : ((empty : PowerSemiring S) : Set S) = ∅ := rfl

@[simp] theorem notMem_empty (x : S) : x ∉ (empty : PowerSemiring S) := Set.notMem_empty x

/-- `PowerSemiring.empty` is the least element under subset inclusion. -/
theorem empty_le (X : PowerSemiring S) : empty ≤ X := Set.empty_subset _

/-- `PowerSemiring S` is inhabited by `empty`. -/
instance instInhabited : Inhabited (PowerSemiring S) := ⟨empty⟩

/-- The universal subset `Set.univ` as an element of `PowerSemiring S`. -/
def univ : PowerSemiring S := ⟨Set.univ⟩

theorem univ_def : (univ : PowerSemiring S) = ⟨Set.univ⟩ := rfl

@[simp, grind =] theorem coe_univ : ((univ : PowerSemiring S) : Set S) = Set.univ := rfl

@[simp] theorem mem_univ (x : S) : x ∈ (univ : PowerSemiring S) := Set.mem_univ x

/-- `PowerSemiring.univ` is the greatest element under subset inclusion. -/
theorem le_univ (X : PowerSemiring S) : X ≤ univ := Set.subset_univ _

/-- The singleton subset `{a}` as an element of `PowerSemiring S`. -/
def singleton (a : S) : PowerSemiring S := ⟨{a}⟩

theorem singleton_def (a : S) : singleton a = ⟨{a}⟩ := rfl

@[simp, grind =] theorem coe_singleton (a : S) : (singleton a : Set S) = {a} := rfl

@[simp, grind =] theorem mem_singleton_iff {a x : S} : x ∈ singleton a ↔ x = a :=
  Set.mem_singleton_iff

@[simp, grind =] theorem singleton_inj {a b : S} : singleton a = singleton b ↔ a = b := by
  simp only [← SetLike.coe_set_eq, coe_singleton, Set.singleton_eq_singleton_iff]

/-- Singleton formation `a ↦ singleton a` into `PowerSemiring S` is injective. -/
theorem singleton_injective : Function.Injective (singleton : S → PowerSemiring S) :=
  fun _ _ ↦ singleton_inj.mp

@[simp] theorem singleton_ne_empty (a : S) : singleton a ≠ empty :=
  fun h ↦ notMem_empty a (h ▸ mem_singleton_iff.mpr rfl)

/-- `PowerSemiring S` is finite whenever `S` is finite. -/
instance instFinite [Finite S] : Finite (PowerSemiring S) :=
  Finite.of_equiv (Set S) (equivSet S).symm

/-- Classical decidable equality on `PowerSemiring S`. -/
noncomputable instance instDecidableEq : DecidableEq (PowerSemiring S) := Classical.decEq _

/-- `Fintype` structure on `PowerSemiring S` when `S` is a `Fintype`. -/
noncomputable instance instFintype [Fintype S] : Fintype (PowerSemiring S) :=
  Fintype.ofFinite (PowerSemiring S)

/-- Exact cardinality formula `|𝒫(S)| = 2 ^ |S|` for finite `S`. -/
theorem card_eq [Fintype S] : Fintype.card (PowerSemiring S) = 2 ^ Fintype.card S := by
  classical exact (Fintype.card_congr (equivSet S)).trans Fintype.card_set

/-- Whenever `S` is nonempty, `PowerSemiring S` is nontrivial (witnessed by `empty ≠ univ`). -/
instance instNontrivial [Nonempty S] : Nontrivial (PowerSemiring S) :=
  let ⟨a⟩ := ‹Nonempty S›
  ⟨⟨empty, univ, fun h ↦ notMem_empty a (h.symm ▸ mem_univ a)⟩⟩

/-- When `S` is empty, `PowerSemiring S` has a unique element `empty`. -/
instance instUniqueOfIsEmpty [IsEmpty S] : Unique (PowerSemiring S) :=
  ⟨⟨empty⟩, fun _ ↦ ext fun x ↦ isEmptyElim x⟩

/-- Addition on `PowerSemiring S` is set union `X ∪ Y`. -/
instance instAdd : Add (PowerSemiring S) := ⟨fun X Y ↦ ⟨(X : Set S) ∪ (Y : Set S)⟩⟩

theorem add_def (X Y : PowerSemiring S) : X + Y = ⟨(X : Set S) ∪ (Y : Set S)⟩ := rfl

@[simp, grind =] theorem coe_add (X Y : PowerSemiring S) :
    ((X + Y : PowerSemiring S) : Set S) = (X : Set S) ∪ (Y : Set S) := rfl

@[simp, grind =] theorem mem_add {X Y : PowerSemiring S} {x : S} :
    x ∈ X + Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl

/-- `empty` is a left additive identity on `PowerSemiring S`. -/
@[simp, grind =] theorem empty_add (X : PowerSemiring S) : empty + X = X :=
  SetLike.coe_injective (Set.empty_union _)

/-- `empty` is a right additive identity on `PowerSemiring S`. -/
@[simp, grind =] theorem add_empty (X : PowerSemiring S) : X + empty = X :=
  SetLike.coe_injective (Set.union_empty _)

/-- `univ` is left-absorbing for addition on `PowerSemiring S`. -/
@[simp, grind =] theorem univ_add (X : PowerSemiring S) : univ + X = univ :=
  SetLike.coe_injective (Set.univ_union _)

/-- `univ` is right-absorbing for addition on `PowerSemiring S`. -/
@[simp, grind =] theorem add_univ (X : PowerSemiring S) : X + univ = univ :=
  SetLike.coe_injective (Set.union_univ _)

/-- Addition on `PowerSemiring S` is monotone in both arguments under subset inclusion. -/
theorem add_le_add {X₁ X₂ Y₁ Y₂ : PowerSemiring S} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    X₁ + Y₁ ≤ X₂ + Y₂ := Set.union_subset_union hX hY

/-- `PowerSemiring S` is a commutative additive semigroup under union. -/
instance instAddCommSemigroup : AddCommSemigroup (PowerSemiring S) where
  add_assoc X Y Z := SetLike.coe_injective (Set.union_assoc (X : Set S) Y Z)
  add_comm X Y := SetLike.coe_injective (Set.union_comm (X : Set S) Y)

end Carrier

section Mul
open scoped Pointwise
variable {S : Type u} [Mul S]

/-- Multiplication on `PowerSemiring S` is pointwise set multiplication. -/
instance instMul : Mul (PowerSemiring S) := ⟨fun X Y ↦ ⟨(X : Set S) * (Y : Set S)⟩⟩

theorem mul_def (X Y : PowerSemiring S) : X * Y = ⟨(X : Set S) * (Y : Set S)⟩ := rfl

@[simp, grind =] theorem coe_mul (X Y : PowerSemiring S) :
    ((X * Y : PowerSemiring S) : Set S) = (X : Set S) * (Y : Set S) := rfl

@[simp, grind =] theorem mem_mul {X Y : PowerSemiring S} {z : S} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z := Set.mem_mul

/-- Multiplying two singletons in `PowerSemiring S` yields the singleton of their product. -/
@[simp, grind =] theorem singleton_mul_singleton (a b : S) :
    singleton a * singleton b = singleton (a * b) :=
  SetLike.coe_injective Set.singleton_mul_singleton

/-- `empty` is left multiplicatively absorbing on `PowerSemiring S`. -/
@[simp, grind =] theorem empty_mul (X : PowerSemiring S) : empty * X = empty :=
  SetLike.coe_injective Set.empty_mul

/-- `empty` is right multiplicatively absorbing on `PowerSemiring S`. -/
@[simp, grind =] theorem mul_empty (X : PowerSemiring S) : X * empty = empty :=
  SetLike.coe_injective Set.mul_empty

/-- Multiplication on `PowerSemiring S` is monotone in both arguments under subset inclusion. -/
theorem mul_le_mul {X₁ X₂ Y₁ Y₂ : PowerSemiring S} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    X₁ * Y₁ ≤ X₂ * Y₂ := Set.mul_subset_mul hX hY

/-- Distributivity of pointwise multiplication over union on `PowerSemiring S`. -/
instance instDistrib : Distrib (PowerSemiring S) where
  left_distrib _ _ _ := SetLike.coe_injective Set.mul_union
  right_distrib _ _ _ := SetLike.coe_injective Set.union_mul

end Mul

section Semigroup
open scoped Pointwise
variable {S : Type u} [Semigroup S]

/-- `PowerSemiring S` is a constant-free additively idempotent semiring when `S` is a semigroup. -/
instance instAddIdempSemiring : AddIdempSemiring (PowerSemiring S) where
  add_self X := SetLike.coe_injective (Set.union_self (X : Set S))
  mul_assoc X Y Z := SetLike.coe_injective (mul_assoc (X : Set S) Y Z)

/-- The natural ai-semiring order `AddIdempSemiring.natLE` on `PowerSemiring S` coincides with
subset inclusion `≤`. -/
@[grind =] theorem natLE_iff_le {X Y : PowerSemiring S} :
    AddIdempSemiring.natLE X Y ↔ X ≤ Y := by
  rw [AddIdempSemiring.natLE_iff, ← SetLike.coe_set_eq, coe_add, Set.union_eq_right]; rfl

end Semigroup

section CommSemigroup
open scoped Pointwise
variable {S : Type u} [CommSemigroup S]

/-- `PowerSemiring S` is a commutative semigroup multiplicatively when `S` is a commutative
semigroup. -/
instance instCommSemigroup : CommSemigroup (PowerSemiring S) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set S) Y)

end CommSemigroup
end PowerSemiring

/-! ### Nonempty Power Semiring Carrier and Operations -/

/-- The nonempty power carrier `𝒫⁺(S)` of nonempty subsets of `S`, defined as a `Subtype` of
`PowerSemiring S` (avoiding bundled `Prop` fields in a `structure`). -/
def NonemptyPowerSemiring (S : Type u) : Type u :=
  {X : PowerSemiring S // (X : Set S).Nonempty}

namespace NonemptyPowerSemiring

section Carrier
theorem nonemptyPowerSemiring_def (S : Type u) :
    NonemptyPowerSemiring S = {X : PowerSemiring S // (X : Set S).Nonempty} := rfl

variable {S : Type u}

/-- `SetLike` instance identifying each element of `NonemptyPowerSemiring S` with its underlying
nonempty subset of `S`. -/
instance instSetLike : SetLike (NonemptyPowerSemiring S) S :=
  ⟨fun X ↦ (X.val : Set S), fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h)⟩

/-- Partial order on `NonemptyPowerSemiring S` given by subset inclusion. -/
instance instPartialOrder : PartialOrder (NonemptyPowerSemiring S) :=
  .ofSetLike (NonemptyPowerSemiring S)

/-- Two elements of `NonemptyPowerSemiring S` are equal iff they have the same members. -/
@[ext] theorem ext {X Y : NonemptyPowerSemiring S} (h : ∀ x : S, x ∈ X ↔ x ∈ Y) : X = Y :=
  SetLike.ext h

/-- The underlying subset of any element of `NonemptyPowerSemiring S` is nonempty. -/
theorem coe_nonempty (X : NonemptyPowerSemiring S) : (X : Set S).Nonempty := X.property

@[simp, grind =] theorem coe_val (X : NonemptyPowerSemiring S) :
    ((X.val : PowerSemiring S) : Set S) = (X : Set S) := rfl

@[simp, grind =] theorem mem_val {X : NonemptyPowerSemiring S} {x : S} : x ∈ X.val ↔ x ∈ X :=
    Iff.rfl

/-- Construct an element of `NonemptyPowerSemiring S` from `X : PowerSemiring S` and nonemptiness
of `(X : Set S)`. -/
def mk (X : PowerSemiring S) (hX : (X : Set S).Nonempty) : NonemptyPowerSemiring S := ⟨X, hX⟩

theorem mk_def (X : PowerSemiring S) (hX : (X : Set S).Nonempty) : mk X hX = ⟨X, hX⟩ := rfl

@[simp, grind =] theorem val_mk (X : PowerSemiring S) (hX : (X : Set S).Nonempty) :
    (mk X hX).val = X := rfl

@[simp, grind =] theorem coe_mk (X : PowerSemiring S) (hX : (X : Set S).Nonempty) :
    ((mk X hX : NonemptyPowerSemiring S) : Set S) = (X : Set S) := rfl

@[simp, grind =] theorem mem_mk {X : PowerSemiring S} {hX : (X : Set S).Nonempty} {x : S} :
    x ∈ mk X hX ↔ x ∈ X := Iff.rfl

theorem le_iff_subset {X Y : NonemptyPowerSemiring S} : X ≤ Y ↔ (X : Set S) ⊆ (Y : Set S) :=
  Iff.rfl

@[simp, grind =] theorem val_le_val_iff {X Y : NonemptyPowerSemiring S} : X.val ≤ Y.val ↔ X ≤ Y :=
  Iff.rfl

@[simp] theorem val_ne_empty (X : NonemptyPowerSemiring S) : X.val ≠ PowerSemiring.empty := by
  obtain ⟨a, ha⟩ := X.coe_nonempty; exact fun h ↦ PowerSemiring.notMem_empty a (h ▸ ha)

/-- The singleton subset `{a}` as an element of `NonemptyPowerSemiring S`. -/
def singleton (a : S) : NonemptyPowerSemiring S :=
  ⟨PowerSemiring.singleton a, Set.singleton_nonempty a⟩

theorem singleton_def (a : S) :
    singleton a = ⟨PowerSemiring.singleton a, Set.singleton_nonempty a⟩ := rfl

@[simp, grind =] theorem val_singleton (a : S) : (singleton a).val =
    PowerSemiring.singleton a := rfl

@[simp, grind =] theorem coe_singleton (a : S) : (singleton a : Set S) = {a} := rfl

@[simp, grind =] theorem mem_singleton_iff {a x : S} : x ∈ singleton a ↔ x = a :=
  Set.mem_singleton_iff

@[simp, grind =] theorem singleton_inj {a b : S} : singleton a = singleton b ↔ a = b := by
  simp only [← SetLike.coe_set_eq, coe_singleton, Set.singleton_eq_singleton_iff]

/-- Singleton formation `a ↦ singleton a` into `NonemptyPowerSemiring S` is injective. -/
theorem singleton_injective : Function.Injective (singleton : S → NonemptyPowerSemiring S) :=
  fun _ _ ↦ singleton_inj.mp

/-- The universal subset `Set.univ` as an element of `NonemptyPowerSemiring S` when `S` is
nonempty. -/
def univ [Nonempty S] : NonemptyPowerSemiring S := ⟨PowerSemiring.univ, Set.univ_nonempty⟩

theorem univ_def [Nonempty S] :
    (univ : NonemptyPowerSemiring S) = ⟨PowerSemiring.univ, Set.univ_nonempty⟩ := rfl

@[simp, grind =] theorem val_univ [Nonempty S] :
    (univ : NonemptyPowerSemiring S).val = PowerSemiring.univ := rfl

@[simp, grind =] theorem coe_univ [Nonempty S] :
    ((univ : NonemptyPowerSemiring S) : Set S) = Set.univ := rfl

@[simp] theorem mem_univ [Nonempty S] (x : S) :
    x ∈ (univ : NonemptyPowerSemiring S) := Set.mem_univ x

/-- `NonemptyPowerSemiring.univ` is the greatest element under subset inclusion. -/
theorem le_univ [Nonempty S] (X : NonemptyPowerSemiring S) : X ≤ univ := Set.subset_univ _

/-- `NonemptyPowerSemiring S` is nonempty whenever `S` is nonempty. -/
instance instNonempty [Nonempty S] : Nonempty (NonemptyPowerSemiring S) :=
  Nonempty.map singleton ‹Nonempty S›

/-- When `S` is empty, `NonemptyPowerSemiring S` is empty. -/
instance instIsEmpty [IsEmpty S] : IsEmpty (NonemptyPowerSemiring S) :=
  ⟨fun X ↦ let ⟨x, _⟩ := X.coe_nonempty; isEmptyElim x⟩

/-- `NonemptyPowerSemiring S` is finite whenever `S` is finite. -/
instance instFinite [Finite S] : Finite (NonemptyPowerSemiring S) := Subtype.finite

/-- Classical decidable equality on `NonemptyPowerSemiring S`. -/
noncomputable instance instDecidableEq : DecidableEq (NonemptyPowerSemiring S) := Classical.decEq _

/-- `Fintype` structure on `NonemptyPowerSemiring S` when `S` is a `Fintype`. -/
noncomputable instance instFintype [Fintype S] : Fintype (NonemptyPowerSemiring S) :=
  Fintype.ofFinite (NonemptyPowerSemiring S)

/-- Exact cardinality formula `|𝒫⁺(S)| = 2 ^ |S| - 1` for finite `S`. -/
theorem card_eq [Fintype S] :
    Fintype.card (NonemptyPowerSemiring S) = 2 ^ Fintype.card S - 1 := by
  classical
  have hcomp : Option (NonemptyPowerSemiring S) ≃ PowerSemiring S :=
    { toFun := fun | none => PowerSemiring.empty | some X => X.val
      invFun := fun X ↦ if h : (X : Set S).Nonempty then some (mk X h) else none
      left_inv := fun
        | none => by simp
        | some X => by
          have h : (X.val : Set S).Nonempty := X.coe_nonempty
          simp only [h, ↓reduceDIte]; exact congrArg some (Subtype.ext rfl)
      right_inv := fun X ↦ by
        by_cases h : (X : Set S).Nonempty
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact SetLike.coe_injective (Set.not_nonempty_iff_eq_empty.mp h).symm }
  have hcard := Fintype.card_congr hcomp
  rw [Fintype.card_option, PowerSemiring.card_eq] at hcard; omega

/-- If `S` has at least two distinct elements, then `NonemptyPowerSemiring S` is nontrivial. -/
instance instNontrivial [Nontrivial S] : Nontrivial (NonemptyPowerSemiring S) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  exact ⟨⟨singleton a, singleton b, fun h ↦ hab (singleton_inj.mp h)⟩⟩

/-- Addition on `NonemptyPowerSemiring S` is set union `X ∪ Y`. -/
instance instAdd : Add (NonemptyPowerSemiring S) :=
  ⟨fun X Y ↦ ⟨X.val + Y.val, X.coe_nonempty.mono Set.subset_union_left⟩⟩

theorem add_def (X Y : NonemptyPowerSemiring S) :
    X + Y = ⟨X.val + Y.val, X.coe_nonempty.mono Set.subset_union_left⟩ := rfl

@[simp, grind =] theorem val_add (X Y : NonemptyPowerSemiring S) : (X + Y).val =
    X.val + Y.val := rfl

@[simp, grind =] theorem coe_add (X Y : NonemptyPowerSemiring S) :
    ((X + Y : NonemptyPowerSemiring S) : Set S) = (X : Set S) ∪ (Y : Set S) := rfl

@[simp, grind =] theorem mem_add {X Y : NonemptyPowerSemiring S} {x : S} :
    x ∈ X + Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl

/-- `univ` is left-absorbing for addition on `NonemptyPowerSemiring S`. -/
@[simp, grind =] theorem univ_add [Nonempty S] (X : NonemptyPowerSemiring S) : univ + X = univ :=
  SetLike.coe_injective (Set.univ_union _)

/-- `univ` is right-absorbing for addition on `NonemptyPowerSemiring S`. -/
@[simp, grind =] theorem add_univ [Nonempty S] (X : NonemptyPowerSemiring S) : X + univ = univ :=
  SetLike.coe_injective (Set.union_univ _)

/-- Addition on `NonemptyPowerSemiring S` is monotone in both arguments under subset inclusion. -/
theorem add_le_add {X₁ X₂ Y₁ Y₂ : NonemptyPowerSemiring S} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    X₁ + Y₁ ≤ X₂ + Y₂ := Set.union_subset_union hX hY

/-- `NonemptyPowerSemiring S` is a commutative additive semigroup under union. -/
instance instAddCommSemigroup : AddCommSemigroup (NonemptyPowerSemiring S) where
  add_assoc X Y Z := Subtype.ext (add_assoc X.val Y.val Z.val)
  add_comm X Y := Subtype.ext (add_comm X.val Y.val)

end Carrier

section Mul
open scoped Pointwise
variable {S : Type u} [Mul S]

/-- Multiplication on `NonemptyPowerSemiring S` is pointwise set multiplication. -/
instance instMul : Mul (NonemptyPowerSemiring S) :=
  ⟨fun X Y ↦ ⟨X.val * Y.val, X.coe_nonempty.mul Y.coe_nonempty⟩⟩

theorem mul_def (X Y : NonemptyPowerSemiring S) :
    X * Y = ⟨X.val * Y.val, X.coe_nonempty.mul Y.coe_nonempty⟩ := rfl

@[simp, grind =] theorem val_mul (X Y : NonemptyPowerSemiring S) : (X * Y).val =
    X.val * Y.val := rfl

@[simp, grind =] theorem coe_mul (X Y : NonemptyPowerSemiring S) :
    ((X * Y : NonemptyPowerSemiring S) : Set S) = (X : Set S) * (Y : Set S) := rfl

@[simp, grind =] theorem mem_mul {X Y : NonemptyPowerSemiring S} {z : S} :
    z ∈ X * Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x * y = z := PowerSemiring.mem_mul

/-- Multiplying two singletons in `NonemptyPowerSemiring S` yields the singleton of their
product. -/
@[simp, grind =] theorem singleton_mul_singleton (a b : S) :
    singleton a * singleton b = singleton (a * b) :=
  Subtype.ext (PowerSemiring.singleton_mul_singleton a b)

/-- Multiplication on `NonemptyPowerSemiring S` is monotone in both arguments under subset
inclusion. -/
theorem mul_le_mul {X₁ X₂ Y₁ Y₂ : NonemptyPowerSemiring S} (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    X₁ * Y₁ ≤ X₂ * Y₂ := PowerSemiring.mul_le_mul hX hY

/-- Distributivity of pointwise multiplication over union on `NonemptyPowerSemiring S`. -/
instance instDistrib : Distrib (NonemptyPowerSemiring S) where
  left_distrib X Y Z := Subtype.ext (left_distrib X.val Y.val Z.val)
  right_distrib X Y Z := Subtype.ext (right_distrib X.val Y.val Z.val)

end Mul

section Semigroup
variable {S : Type u} [Semigroup S]

/-- `NonemptyPowerSemiring S` is a constant-free additively idempotent semiring when `S` is a
semigroup. -/
instance instAddIdempSemiring : AddIdempSemiring (NonemptyPowerSemiring S) where
  add_self X := Subtype.ext (AddIdempSemiring.add_self X.val)
  mul_assoc X Y Z := Subtype.ext (mul_assoc X.val Y.val Z.val)

/-- The natural ai-semiring order `AddIdempSemiring.natLE` on `NonemptyPowerSemiring S` coincides
with subset inclusion `≤`. -/
@[grind =] theorem natLE_iff_le {X Y : NonemptyPowerSemiring S} :
    AddIdempSemiring.natLE X Y ↔ X ≤ Y := by
  rw [AddIdempSemiring.natLE_iff, ← SetLike.coe_set_eq, coe_add, Set.union_eq_right]; rfl

variable (S) in
/-- Canonical `addIdempSemiring`-embedding `NonemptyPowerSemiring S ↪[addIdempSemiring]
PowerSemiring S` forgetting nonemptiness. -/
def toPowerSemiringEmb : NonemptyPowerSemiring S ↪[addIdempSemiring] PowerSemiring S :=
  ⟨⟨Subtype.val, Subtype.val_injective⟩, fun {_} f _ ↦ by cases f <;> rfl,
    fun {_} r _ ↦ Empty.elim r⟩

variable (S) in
theorem toPowerSemiringEmb_def : (toPowerSemiringEmb S).toFun = Subtype.val := rfl

@[simp, grind =] theorem toPowerSemiringEmb_apply (X : NonemptyPowerSemiring S) :
    toPowerSemiringEmb S X = X.val := rfl

@[simp, grind =] theorem coe_toPowerSemiringEmb (X : NonemptyPowerSemiring S) :
    ((toPowerSemiringEmb S X : PowerSemiring S) : Set S) = (X : Set S) := rfl

@[simp, grind =] theorem toPowerSemiringEmb_singleton (a : S) :
    toPowerSemiringEmb S (singleton a) = PowerSemiring.singleton a := rfl

theorem toPowerSemiringEmb_le_iff {X Y : NonemptyPowerSemiring S} :
    toPowerSemiringEmb S X ≤ toPowerSemiringEmb S Y ↔ X ≤ Y := Iff.rfl

variable (S) in
/-- Every finitary identity of `PowerSemiring S` holds in `NonemptyPowerSemiring S`. -/
theorem finEqTheory_powerSemiring_subset :
    finEqTheory addIdempSemiring (PowerSemiring S) ⊆
      finEqTheory addIdempSemiring (NonemptyPowerSemiring S) :=
  finEqTheory_subset_of_embedding (toPowerSemiringEmb S)

variable (S) in
/-- `AddIdempSemiring.bundled (NonemptyPowerSemiring S)` belongs to the variety generated by
`PowerSemiring S`. -/
theorem bundled_mem_variety_powerSemiring :
    AddIdempSemiring.bundled (NonemptyPowerSemiring S) ∈
      AddIdempSemiring.variety (PowerSemiring S) :=
  AddIdempSemiring.mem_variety_iff.mpr fun _ he ↦ (toPowerSemiringEmb S).satisfiesEquation he

variable (S) in
/-- **Variety inclusion**: for any semigroup `S`, `V(𝒫⁺(S)) ⊆ V(𝒫(S))`. -/
theorem variety_subset_variety_powerSemiring :
    AddIdempSemiring.variety (NonemptyPowerSemiring S) ⊆
      AddIdempSemiring.variety (PowerSemiring S) := by
  have hcl := isEquationalVariety_iff_closed.mp
    (AddIdempSemiring.isEquationalVariety_variety (PowerSemiring S))
  rw [AddIdempSemiring.variety_def, classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2,
    Set.singleton_subset_iff]
  exact bundled_mem_variety_powerSemiring S

variable (S) in
/-- Canonical multiplicative isomorphism between `NonemptyPowerSemiring S` and
`PowerSemigroup S` of nonempty subsets under pointwise multiplication. -/
def mulEquivPowerSemigroup : NonemptyPowerSemiring S ≃* PowerSemigroup S where
  toFun X := ⟨(X : Set S), X.coe_nonempty⟩
  invFun Y := ⟨⟨(Y : Set S)⟩, Y.coe_nonempty⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (S) in
theorem mulEquivPowerSemigroup_def (X : NonemptyPowerSemiring S) :
    mulEquivPowerSemigroup S X = ⟨(X : Set S), X.coe_nonempty⟩ := rfl

@[simp, grind =] theorem coe_mulEquivPowerSemigroup_apply (X : NonemptyPowerSemiring S) :
    ((mulEquivPowerSemigroup S X : PowerSemigroup S) : Set S) = (X : Set S) := rfl

@[simp, grind =] theorem coe_mulEquivPowerSemigroup_symm_apply (Y : PowerSemigroup S) :
    (((mulEquivPowerSemigroup S).symm Y : NonemptyPowerSemiring S) : Set S) = (Y : Set S) := rfl

@[simp, grind =] theorem mem_mulEquivPowerSemigroup_apply {X : NonemptyPowerSemiring S} {x : S} :
    x ∈ mulEquivPowerSemigroup S X ↔ x ∈ X := Iff.rfl

@[simp, grind =] theorem mem_mulEquivPowerSemigroup_symm_apply {Y : PowerSemigroup S} {x : S} :
    x ∈ (mulEquivPowerSemigroup S).symm Y ↔ x ∈ Y := Iff.rfl

@[simp, grind =] theorem mulEquivPowerSemigroup_singleton (a : S) :
    mulEquivPowerSemigroup S (singleton a) = PowerSemigroup.singleton a := rfl

@[simp, grind =] theorem mulEquivPowerSemigroup_symm_singleton (a : S) :
    (mulEquivPowerSemigroup S).symm (PowerSemigroup.singleton a) = singleton a := rfl

end Semigroup

section CommSemigroup
variable {S : Type u} [CommSemigroup S]

/-- `NonemptyPowerSemiring S` is a commutative semigroup multiplicatively when `S` is a commutative
semigroup. -/
instance instCommSemigroup : CommSemigroup (NonemptyPowerSemiring S) where
  mul_comm X Y := Subtype.ext (mul_comm X.val Y.val)

end CommSemigroup
end NonemptyPowerSemiring
