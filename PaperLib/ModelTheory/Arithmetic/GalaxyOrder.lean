module

public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.SuccPred
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.Hom.Lex

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Ring

/-!
# Archimedean Galaxies and Henkin's Countable Order-Type Theorem

This module analyzes the global order structure of discrete canonically ordered commutative
semirings (`[CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M] [CanonicallyOrderedAdd M]`
`[SuccAddOrder M]`), isolating parity division (`HasParityDivision`) as the exact algebraic
hypothesis governing density and the absence of a minimum nonstandard galaxy in Henkin's
`ℕ ⊕ₗ (ℚ ×ₗ ℤ)` order-type theorem.

## Main declarations

- `FirstOrder.Arithmetic.ArchimedeanEquiv`, `FirstOrder.Arithmetic.archimedeanSetoid`:
  archimedean equivalence `∃ n : ℕ, a ≤ b + n ∧ b ≤ a + n` and its setoid on a preordered semiring.
- `FirstOrder.Arithmetic.IsNonstandardElem`, `FirstOrder.Arithmetic.NonstandardElem`,
  `FirstOrder.Arithmetic.nonstandardSetoid`, `FirstOrder.Arithmetic.NonstandardGalaxy`,
  `FirstOrder.Arithmetic.galaxyMk`: nonstandard elements outside `Set.range (Nat.cast : ℕ → M)`,
  the restricted archimedean setoid, and the nonstandard galaxy quotient with projection `galaxyMk`.
- `FirstOrder.Arithmetic.mem_range_natCast_of_le_natCast`,
  `FirstOrder.Arithmetic.natCast_lt_of_notMem_range`,
  `FirstOrder.Arithmetic.natCast_lt_nonstandard`: downward closure of standard numerals and strict
  domination by nonstandard elements.
- `FirstOrder.Arithmetic.ominusNat`, `FirstOrder.Arithmetic.galaxyShift`,
  `FirstOrder.Arithmetic.galaxyOrderIsoInt`: unique truncated subtraction of standard naturals on
  `NonstandardElem M`, the integer-shift map, and the `ℤ`-block order isomorphism
  `ℤ ≃o {x : M // ArchimedeanEquiv x a.val}`.
- `FirstOrder.Arithmetic.finite_Iic_iff_mem_range_natCast`,
  `FirstOrder.Arithmetic.finite_Icc_iff_archimedeanEquiv`: purely order-theoretic characterizations
  of standard elements via finite principal ideals and archimedean equivalence via finite closed
  intervals.
- `FirstOrder.Arithmetic.instLinearOrderNonstandardGalaxy`,
  `FirstOrder.Arithmetic.instNoMaxOrderNonstandardGalaxy`,
  `FirstOrder.Arithmetic.HasParityDivision`,
  `FirstOrder.Arithmetic.instNoMinOrderNonstandardGalaxy`,
  `FirstOrder.Arithmetic.instDenselyOrderedNonstandardGalaxy`: linear order without maximum on
  `NonstandardGalaxy M`, parity division, and induced `NoMinOrder` and `DenselyOrdered` instances.
- `FirstOrder.Arithmetic.nonstandardGalaxy_orderIso_rat`,
  `FirstOrder.Arithmetic.orderIso_nat_sumLex_prodLex_int_of_galaxyOrderIso`,
  `FirstOrder.Arithmetic.henkin_orderIso`: Cantor back-and-forth identification
  `NonstandardGalaxy M ≃o ℚ` and Henkin's countable order-type isomorphism
  `M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)`.
- `FirstOrder.Arithmetic.finite_Iic_henkinModel_iff`,
  `FirstOrder.Arithmetic.finite_Icc_henkinModel_inr_iff`,
  `FirstOrder.Arithmetic.nonempty_nonstandardGalaxy_orderIso_rat_of_henkin`,
  `FirstOrder.Arithmetic.noMinOrder_nonstandardGalaxy_of_henkin`,
  `FirstOrder.Arithmetic.isEmpty_henkin_orderIso_of_exists_isLeast_galaxy`: order-isomorphism
  descent from `M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)` to `NonstandardGalaxy M ≃o ℚ` and impossibility of Henkin's
  order type whenever `NonstandardGalaxy M` possesses a least element.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

/-! ### 1. Archimedean equivalence, nonstandard elements, and galaxy quotient -/

section ArchimedeanEquiv

/-- Two elements `a, b` of an ordered semiring `M` are *archimedean equivalent* (or belong to the
same *galaxy*) if they bound one another up to a standard natural-number shift `(n : M)`. -/
def ArchimedeanEquiv {M : Type*} [Semiring M] [LE M] (a b : M) : Prop :=
  ∃ n : ℕ, a ≤ b + (n : M) ∧ b ≤ a + (n : M)

/-- Definitional equation unfolding `ArchimedeanEquiv`. -/
theorem archimedeanEquiv_def {M : Type*} [Semiring M] [LE M] (a b : M) :
    ArchimedeanEquiv a b = (∃ n : ℕ, a ≤ b + (n : M) ∧ b ≤ a + (n : M)) := rfl

/-- Characterization of `ArchimedeanEquiv a b` via a mutual standard natural-number bound. -/
@[simp, grind =] theorem archimedeanEquiv_iff {M : Type*} [Semiring M] [LE M] {a b : M} :
    ArchimedeanEquiv a b ↔ ∃ n : ℕ, a ≤ b + (n : M) ∧ b ≤ a + (n : M) := Iff.rfl

/-- `ArchimedeanEquiv` is reflexive over any preordered semiring. -/
theorem ArchimedeanEquiv.refl {M : Type*} [Semiring M] [Preorder M] (a : M) :
    ArchimedeanEquiv a a := ⟨0, by simp, by simp⟩

/-- `ArchimedeanEquiv` is symmetric. -/
theorem ArchimedeanEquiv.symm {M : Type*} [Semiring M] [LE M] {a b : M}
    (h : ArchimedeanEquiv a b) : ArchimedeanEquiv b a :=
  let ⟨n, h₁, h₂⟩ := h; ⟨n, h₂, h₁⟩

/-- Symmetry of `ArchimedeanEquiv` as a logical equivalence. -/
theorem archimedeanEquiv_comm {M : Type*} [Semiring M] [LE M] {a b : M} :
    ArchimedeanEquiv a b ↔ ArchimedeanEquiv b a :=
  ⟨ArchimedeanEquiv.symm, ArchimedeanEquiv.symm⟩

/-- `ArchimedeanEquiv` is transitive when right-addition is monotone. -/
theorem ArchimedeanEquiv.trans {M : Type*} [Semiring M] [Preorder M] [AddRightMono M]
    {a b c : M} (hab : ArchimedeanEquiv a b) (hbc : ArchimedeanEquiv b c) :
    ArchimedeanEquiv a c := by
  obtain ⟨m, hab₁, hab₂⟩ := hab; obtain ⟨n, hbc₁, hbc₂⟩ := hbc
  refine ⟨m + n, ?_, ?_⟩
  · calc a ≤ b + (m : M) := hab₁
      _ ≤ (c + (n : M)) + (m : M) := add_le_add_left hbc₁ _
      _ = c + ((m + n : ℕ) : M) := by rw [Nat.cast_add, add_assoc, add_comm (n : M)]
  · calc c ≤ b + (n : M) := hbc₂
      _ ≤ (a + (m : M)) + (n : M) := add_le_add_left hab₂ _
      _ = a + ((m + n : ℕ) : M) := by rw [Nat.cast_add, add_assoc]

/-- The `Setoid` of `ArchimedeanEquiv` on a preordered semiring with right-monotone addition. -/
def archimedeanSetoid (M : Type*) [Semiring M] [Preorder M] [AddRightMono M] : Setoid M where
  r := ArchimedeanEquiv
  iseqv := ⟨ArchimedeanEquiv.refl, ArchimedeanEquiv.symm, ArchimedeanEquiv.trans⟩

/-- Definitional equation unfolding `archimedeanSetoid`. -/
theorem archimedeanSetoid_def (M : Type*) [Semiring M] [Preorder M] [AddRightMono M] :
    archimedeanSetoid M =
      ⟨ArchimedeanEquiv, ⟨ArchimedeanEquiv.refl, ArchimedeanEquiv.symm, ArchimedeanEquiv.trans⟩⟩ :=
  rfl

/-- The relation of `archimedeanSetoid M` is `ArchimedeanEquiv`. -/
@[simp, grind =] theorem archimedeanSetoid_rel {M : Type*} [Semiring M] [Preorder M]
    [AddRightMono M] {a b : M} :
    (archimedeanSetoid M).r a b ↔ ArchimedeanEquiv a b := Iff.rfl

/-- Convexity of `ArchimedeanEquiv`: if `a ≤ c ≤ b` and `ArchimedeanEquiv a b`, then
`ArchimedeanEquiv a c`. -/
theorem ArchimedeanEquiv.convex {M : Type*} [Semiring M] [Preorder M] [CanonicallyOrderedAdd M]
    {a b c : M} (hac : a ≤ c) (hcb : c ≤ b) (hab : ArchimedeanEquiv a b) :
    ArchimedeanEquiv a c :=
  let ⟨n, _, hba⟩ := hab; ⟨n, hac.trans le_self_add, hcb.trans hba⟩

/-- Adding a standard natural cast `(n : M)` stays within the same archimedean galaxy. -/
theorem archimedeanEquiv_add_natCast {M : Type*} [Semiring M] [Preorder M] [CanonicallyOrderedAdd M]
    (a : M) (n : ℕ) : ArchimedeanEquiv a (a + (n : M)) :=
  ⟨n, le_self_add.trans le_self_add, le_rfl⟩

/-- An element `a : M` is *nonstandard* if it does not lie in `Set.range (Nat.cast : ℕ → M)`. -/
def IsNonstandardElem {M : Type*} [NatCast M] (a : M) : Prop :=
  a ∉ Set.range (Nat.cast : ℕ → M)

/-- Definitional equation unfolding `IsNonstandardElem`. -/
theorem isNonstandardElem_def {M : Type*} [NatCast M] (a : M) :
    IsNonstandardElem a = (a ∉ Set.range (Nat.cast : ℕ → M)) := rfl

/-- Characterization of `IsNonstandardElem a` as non-membership in `Set.range Nat.cast`. -/
@[simp, grind =] theorem isNonstandardElem_iff {M : Type*} [NatCast M] {a : M} :
    IsNonstandardElem a ↔ a ∉ Set.range (Nat.cast : ℕ → M) := Iff.rfl

/-- Standard natural casts `(n : M)` are never nonstandard. -/
theorem not_isNonstandardElem_natCast {M : Type*} [NatCast M] (n : ℕ) :
    ¬ IsNonstandardElem (n : M) := fun h ↦ h ⟨n, rfl⟩

/-- The subtype `{a : M // IsNonstandardElem a}` of nonstandard elements of `M`. -/
abbrev NonstandardElem (M : Type*) [NatCast M] : Type _ :=
  {a : M // IsNonstandardElem a}

/-- `NonstandardElem M` is nonempty if and only if `Nat.cast : ℕ → M` is not surjective. -/
theorem nonstandardElem_nonempty_iff {M : Type*} [NatCast M] :
    Nonempty (NonstandardElem M) ↔ ¬ Function.Surjective (Nat.cast : ℕ → M) := by
  simp [NonstandardElem, IsNonstandardElem, Function.Surjective, Set.mem_range]

end ArchimedeanEquiv

/-! ### 2. Convexity, standard galaxy, truncated shifts, and Z-block isomorphism -/

section NonstandardGalaxyDefs

/-- The restriction of `ArchimedeanEquiv` to `NonstandardElem M` as a `Setoid`. -/
def nonstandardSetoid (M : Type*) [Semiring M] [Preorder M] [AddRightMono M] :
    Setoid (NonstandardElem M) where
  r a b := ArchimedeanEquiv a.val b.val
  iseqv := ⟨fun a ↦ ArchimedeanEquiv.refl a.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Definitional equation unfolding the relation of `nonstandardSetoid M`. -/
theorem nonstandardSetoid_def (M : Type*) [Semiring M] [Preorder M] [AddRightMono M] :
    (nonstandardSetoid M).r = fun a b ↦ ArchimedeanEquiv a.val b.val := rfl

/-- The relation of `nonstandardSetoid M` is `ArchimedeanEquiv` on underlying elements. -/
@[simp, grind =] theorem nonstandardSetoid_rel {M : Type*} [Semiring M] [Preorder M]
    [AddRightMono M] {a b : NonstandardElem M} :
    (nonstandardSetoid M).r a b ↔ ArchimedeanEquiv a.val b.val := Iff.rfl

/-- The quotient of nonstandard elements `NonstandardElem M` modulo `ArchimedeanEquiv`. -/
def NonstandardGalaxy (M : Type*) [Semiring M] [Preorder M] [AddRightMono M] : Type _ :=
  Quotient (nonstandardSetoid M)

/-- Canonical quotient projection `NonstandardElem M → NonstandardGalaxy M`. -/
def galaxyMk {M : Type*} [Semiring M] [Preorder M] [AddRightMono M]
    (a : NonstandardElem M) : NonstandardGalaxy M :=
  Quotient.mk (nonstandardSetoid M) a

/-- Definitional equation unfolding `galaxyMk`. -/
theorem galaxyMk_def {M : Type*} [Semiring M] [Preorder M] [AddRightMono M]
    (a : NonstandardElem M) :
    galaxyMk a = Quotient.mk (nonstandardSetoid M) a := rfl

/-- Two nonstandard elements have the same galaxy iff they are archimedean equivalent. -/
@[simp, grind =] theorem galaxyMk_eq_galaxyMk_iff {M : Type*} [Semiring M] [Preorder M]
    [AddRightMono M] {a b : NonstandardElem M} :
    galaxyMk a = galaxyMk b ↔ ArchimedeanEquiv a.val b.val := Quotient.eq

/-- Surjectivity of the quotient map `galaxyMk`. -/
theorem galaxyMk_surjective {M : Type*} [Semiring M] [Preorder M] [AddRightMono M] :
    Function.Surjective (galaxyMk (M := M)) :=
  Quotient.mk_surjective

end NonstandardGalaxyDefs

section DiscreteOrderedSemiring
variable {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M]

/-- In a nontrivial strictly ordered, canonically ordered commutative semiring `M` with successor
`x ↦ x + 1`, the standard numerals `Set.range (Nat.cast : ℕ → M)` form a downward-closed initial
segment of `M`. -/
theorem mem_range_natCast_of_le_natCast {b : M} {n : ℕ} (hb : b ≤ (n : M)) :
    b ∈ Set.range (Nat.cast : ℕ → M) := by
  induction n with
  | zero => rw [Nat.cast_zero] at hb; exact ⟨0, by simp [le_antisymm hb zero_le]⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hb
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exact ⟨n + 1, by simp⟩
    · exact ih (Order.lt_add_one_iff.mp hlt)

/-- Every nonstandard element `c ∉ Set.range (Nat.cast : ℕ → M)` strictly dominates all standard
numerals `(n : M)`. -/
theorem natCast_lt_of_notMem_range {c : M} (hc : c ∉ Set.range (Nat.cast : ℕ → M)) (n : ℕ) :
    (n : M) < c :=
  lt_of_not_ge fun hle ↦ hc (mem_range_natCast_of_le_natCast hle)

/-- The archimedean galaxy of `0` is `Set.range (Nat.cast : ℕ → M)`. -/
theorem archimedeanEquiv_zero_right_iff {x : M} :
    ArchimedeanEquiv x 0 ↔ x ∈ Set.range (Nat.cast : ℕ → M) :=
  ⟨fun ⟨_, hx, _⟩ ↦ mem_range_natCast_of_le_natCast (by simpa using hx),
   fun ⟨n, h⟩ ↦ h ▸ ⟨n, by simp, by simp⟩⟩

/-- Symmetric form of `archimedeanEquiv_zero_right_iff`. -/
theorem archimedeanEquiv_zero_left_iff {x : M} :
    ArchimedeanEquiv 0 x ↔ x ∈ Set.range (Nat.cast : ℕ → M) := by
  rw [archimedeanEquiv_comm, archimedeanEquiv_zero_right_iff]

/-- Every nonstandard element strictly dominates every standard natural numeral `(n : M)`. -/
theorem natCast_lt_nonstandard (a : NonstandardElem M) (n : ℕ) : (n : M) < a.val :=
  natCast_lt_of_notMem_range a.property n

/-- `IsNonstandardElem` is invariant under `ArchimedeanEquiv`. -/
theorem isNonstandardElem_iff_of_archimedeanEquiv {a b : M} (h : ArchimedeanEquiv a b) :
    IsNonstandardElem a ↔ IsNonstandardElem b := by
  have aux : ∀ {u v : M}, ArchimedeanEquiv u v → IsNonstandardElem u → IsNonstandardElem v := by
    intro u v ⟨n, huv, _⟩ hu ⟨m, hm⟩
    have hu' : u ≤ ((m + n : ℕ) : M) := by simpa [← hm, Nat.cast_add] using huv
    exact hu (mem_range_natCast_of_le_natCast hu')
  exact ⟨aux h, aux h.symm⟩

/-- For every `a : NonstandardElem M` and `m : ℕ`, there exists a unique `d : M` with
`d + (m : M) = a.val`. -/
theorem existsUnique_add_natCast_eq (a : NonstandardElem M) (m : ℕ) :
    ∃! d : M, d + (m : M) = a.val := by
  obtain ⟨d, hd⟩ := exists_add_of_le (natCast_lt_nonstandard a m).le
  refine ⟨d, (add_comm d (m : M)).trans hd.symm, fun d' hd' ↦ add_right_cancel (b := (m : M)) ?_⟩
  rw [hd', add_comm, hd]

/-- Unique subtraction `a ⊖ m` of a standard natural `m : ℕ` from `a : NonstandardElem M`. -/
noncomputable def ominusNat (a : NonstandardElem M) (m : ℕ) : NonstandardElem M :=
  ⟨(existsUnique_add_natCast_eq a m).choose, fun ⟨k, hk⟩ ↦ by
    have h := (existsUnique_add_natCast_eq a m).choose_spec.1
    rw [← hk, ← Nat.cast_add] at h
    exact a.property ⟨k + m, h⟩⟩

/-- Definitional equation for the underlying element of `ominusNat a m`. -/
theorem ominusNat_def (a : NonstandardElem M) (m : ℕ) :
    (ominusNat a m : M) = (existsUnique_add_natCast_eq a m).choose := rfl

/-- Defining right-addition cancellation `(ominusNat a m : M) + (m : M) = a.val`. -/
@[simp, grind =] theorem ominusNat_add_natCast (a : NonstandardElem M) (m : ℕ) :
    (ominusNat a m : M) + (m : M) = a.val :=
  (existsUnique_add_natCast_eq a m).choose_spec.1

/-- Defining left-addition cancellation `(m : M) + (ominusNat a m : M) = a.val`. -/
@[simp, grind =] theorem natCast_add_ominusNat (a : NonstandardElem M) (m : ℕ) :
    (m : M) + (ominusNat a m : M) = a.val := by
  rw [add_comm, ominusNat_add_natCast]

/-- Uniqueness characterization of `(ominusNat a m : M)`. -/
theorem eq_ominusNat_iff {a : NonstandardElem M} {m : ℕ} {d : M} :
    d = (ominusNat a m : M) ↔ d + (m : M) = a.val :=
  ⟨fun h ↦ h ▸ ominusNat_add_natCast a m, (existsUnique_add_natCast_eq a m).choose_spec.2 d⟩

/-- Subtracting `0` via `ominusNat` fixes `a`. -/
@[simp, grind =] theorem ominusNat_zero (a : NonstandardElem M) : ominusNat a 0 = a := by
  ext; exact (eq_ominusNat_iff.mpr (by simp)).symm

/-- `ominusNat a m` lies in the same archimedean galaxy as `a`. -/
theorem archimedeanEquiv_ominusNat (a : NonstandardElem M) (m : ℕ) :
    ArchimedeanEquiv (ominusNat a m : M) a.val := by
  refine ⟨m, ?_, (ominusNat_add_natCast a m).symm.le⟩
  calc (ominusNat a m : M) ≤ (ominusNat a m : M) + (m : M) := le_self_add
    _ = a.val := ominusNat_add_natCast a m
    _ ≤ a.val + (m : M) := le_self_add

/-- Integer shift `k ↦ a + k` (`k ≥ 0`) and `k ↦ a ⊖ (-k)` (`k < 0`) into the galaxy of `a`,
defined by matching on `Int.ofNat` and `Int.negSucc` without clamping ambiguity. -/
noncomputable def galaxyShift (a : NonstandardElem M) : ℤ → {x : M // ArchimedeanEquiv x a.val}
  | Int.ofNat n => ⟨a.val + (n : M), (archimedeanEquiv_add_natCast a.val n).symm⟩
  | Int.negSucc n => ⟨(ominusNat a (n + 1) : M), archimedeanEquiv_ominusNat a (n + 1)⟩

/-- Definitional equation unfolding `galaxyShift a k` by cases on `k : ℤ`. -/
theorem galaxyShift_def (a : NonstandardElem M) (k : ℤ) :
    galaxyShift a k = match k with
      | Int.ofNat n => ⟨a.val + (n : M), (archimedeanEquiv_add_natCast a.val n).symm⟩
      | Int.negSucc n => ⟨(ominusNat a (n + 1) : M), archimedeanEquiv_ominusNat a (n + 1)⟩ := by
  cases k <;> rfl

/-- Shifting by `0` in `galaxyShift a` yields `a.val`. -/
@[simp, grind =] theorem coe_galaxyShift_zero (a : NonstandardElem M) :
    (galaxyShift a 0 : M) = a.val := by change a.val + ((0 : ℕ) : M) = a.val; simp

/-- Shifting by a nonnegative integer `(n : ℤ)` in `galaxyShift a` yields `a.val + (n : M)`. -/
@[simp, grind =] theorem coe_galaxyShift_natCast (a : NonstandardElem M) (n : ℕ) :
    (galaxyShift a (n : ℤ) : M) = a.val + (n : M) := rfl

/-- Shifting by `-(n : ℤ)` in `galaxyShift a` yields `(ominusNat a n : M)`. -/
@[simp, grind =] theorem coe_galaxyShift_neg_natCast (a : NonstandardElem M) (n : ℕ) :
    (galaxyShift a (-(n : ℤ)) : M) = (ominusNat a n : M) := by
  cases n with | zero => simp | succ _ => rfl

/-- `galaxyShift a` reflects and preserves the order `≤`. -/
theorem galaxyShift_le_iff (a : NonstandardElem M) {k₁ k₂ : ℤ} :
    galaxyShift a k₁ ≤ galaxyShift a k₂ ↔ k₁ ≤ k₂ := by
  change (galaxyShift a k₁ : M) ≤ (galaxyShift a k₂ : M) ↔ k₁ ≤ k₂
  cases k₁ with
  | ofNat m =>
    cases k₂ with
    | ofNat n => change a.val + (m : M) ≤ a.val + (n : M) ↔ (m : ℤ) ≤ (n : ℤ); simp
    | negSucc n =>
      change a.val + (m : M) ≤ (ominusNat a (n + 1) : M) ↔ (m : ℤ) ≤ Int.negSucc n
      refine ⟨fun h ↦ ?_, fun h ↦ by omega⟩
      have h' : a.val + (m : M) + ((n + 1 : ℕ) : M) ≤ a.val + (0 : M) := by
        calc a.val + (m : M) + ((n + 1 : ℕ) : M)
            ≤ (ominusNat a (n + 1) : M) + ((n + 1 : ℕ) : M) := add_le_add_left h _
          _ = a.val + 0 := by rw [ominusNat_add_natCast, add_zero]
      rw [add_assoc, add_le_add_iff_left, ← Nat.cast_add, ← Nat.cast_zero, Nat.cast_le] at h'
      omega
  | negSucc m =>
    cases k₂ with
    | ofNat n =>
      change (ominusNat a (m + 1) : M) ≤ a.val + (n : M) ↔ Int.negSucc m ≤ (n : ℤ)
      refine ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩
      calc (ominusNat a (m + 1) : M)
          ≤ (ominusNat a (m + 1) : M) + ((m + 1 : ℕ) : M) := le_self_add
        _ = a.val := ominusNat_add_natCast a (m + 1)
        _ ≤ a.val + (n : M) := le_self_add
    | negSucc n =>
      have hm := ominusNat_add_natCast a (m + 1); have hn := ominusNat_add_natCast a (n + 1)
      change (ominusNat a (m + 1) : M) ≤ (ominusNat a (n + 1) : M) ↔
        Int.negSucc m ≤ Int.negSucc n
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h' : a.val + ((n + 1 : ℕ) : M) ≤ a.val + ((m + 1 : ℕ) : M) := by
          calc a.val + ((n + 1 : ℕ) : M)
              = (ominusNat a (m + 1) : M) + ((m + 1 : ℕ) : M) + ((n + 1 : ℕ) : M) := by rw [hm]
            _ ≤ (ominusNat a (n + 1) : M) + ((m + 1 : ℕ) : M) + ((n + 1 : ℕ) : M) :=
                add_le_add_left (add_le_add_left h _) _
            _ = (ominusNat a (n + 1) : M) + ((n + 1 : ℕ) : M) + ((m + 1 : ℕ) : M) := by ac_rfl
            _ = a.val + ((m + 1 : ℕ) : M) := by rw [hn]
        rw [add_le_add_iff_left, Nat.cast_le] at h'; omega
      · have hmn : n + 1 ≤ m + 1 := by omega
        refine le_of_add_le_add_right (a := ((m + 1 : ℕ) : M)) ?_
        rw [hm, ← hn]; exact add_le_add_right (Nat.cast_le.mpr hmn) _

/-- Every element in the archimedean galaxy of `a : NonstandardElem M` is an integer shift of
`a`. -/
theorem galaxyShift_surjective (a : NonstandardElem M) :
    Function.Surjective (galaxyShift a) := by
  rintro ⟨x, n, hxa, hax⟩
  rcases le_total a.val x with hle | hle
  · obtain ⟨c, rfl⟩ := exists_add_of_le hle
    obtain ⟨k, rfl⟩ := mem_range_natCast_of_le_natCast (le_of_add_le_add_left hxa)
    exact ⟨(k : ℤ), Subtype.ext rfl⟩
  · obtain ⟨c, hc⟩ := exists_add_of_le hle
    obtain ⟨k, rfl⟩ := mem_range_natCast_of_le_natCast (le_of_add_le_add_left (hc ▸ hax))
    refine ⟨-(k : ℤ), Subtype.ext ?_⟩
    rw [coe_galaxyShift_neg_natCast]
    exact add_right_cancel (b := (k : M)) ((ominusNat_add_natCast a k).trans hc)

/-- Canonical `ℤ`-block order isomorphism `ℤ ≃o {x : M // ArchimedeanEquiv x a.val}` centered at a
nonstandard element `a : NonstandardElem M`. -/
noncomputable def galaxyOrderIsoInt (a : NonstandardElem M) :
    ℤ ≃o {x : M // ArchimedeanEquiv x a.val} where
  toEquiv := Equiv.ofBijective (galaxyShift a)
    ⟨fun _ _ h ↦ le_antisymm ((galaxyShift_le_iff a).mp h.le) ((galaxyShift_le_iff a).mp h.ge),
     galaxyShift_surjective a⟩
  map_rel_iff' := galaxyShift_le_iff a

/-- Evaluation of `galaxyOrderIsoInt a` agrees with `galaxyShift a`. -/
theorem galaxyOrderIsoInt_apply (a : NonstandardElem M) (k : ℤ) :
    galaxyOrderIsoInt a k = galaxyShift a k := rfl

/-- `galaxyOrderIsoInt a` maps `0 : ℤ` to `a.val`. -/
@[simp, grind =] theorem coe_galaxyOrderIsoInt_zero (a : NonstandardElem M) :
    (galaxyOrderIsoInt a 0 : M) = a.val := coe_galaxyShift_zero a

/-- `galaxyOrderIsoInt a` maps `(n : ℤ)` to `a.val + (n : M)`. -/
@[simp, grind =] theorem coe_galaxyOrderIsoInt_natCast (a : NonstandardElem M) (n : ℕ) :
    (galaxyOrderIsoInt a (n : ℤ) : M) = a.val + (n : M) := rfl

/-- `galaxyOrderIsoInt a` maps `-(n : ℤ)` to `(ominusNat a n : M)`. -/
@[simp, grind =] theorem coe_galaxyOrderIsoInt_neg_natCast (a : NonstandardElem M) (n : ℕ) :
    (galaxyOrderIsoInt a (-(n : ℤ)) : M) = (ominusNat a n : M) :=
  coe_galaxyShift_neg_natCast a n

/-- The inverse of `galaxyOrderIsoInt a` sends `a` itself to `0 : ℤ`. -/
@[simp, grind =] theorem galaxyOrderIsoInt_symm_self (a : NonstandardElem M) :
    (galaxyOrderIsoInt a).symm ⟨a.val, ArchimedeanEquiv.refl a.val⟩ = 0 := by
  apply (galaxyOrderIsoInt a).injective; ext; simp

/-- Purely order-theoretic characterization of standard elements: `(Set.Iic x).Finite` holds if and
only if `x ∈ Set.range (Nat.cast : ℕ → M)`. -/
theorem finite_Iic_iff_mem_range_natCast {x : M} :
    (Set.Iic x).Finite ↔ x ∈ Set.range (Nat.cast : ℕ → M) := by
  refine ⟨fun hfin ↦ ?_, ?_⟩
  · by_contra hx
    have hinf : Set.Infinite ((Nat.cast : ℕ → M) '' Set.univ) :=
      Set.infinite_univ.image fun _ _ _ _ h ↦ Nat.cast_injective h
    refine hinf (hfin.subset ?_)
    rintro _ ⟨n, -, rfl⟩
    exact (natCast_lt_nonstandard ⟨x, hx⟩ n).le
  · rintro ⟨n, rfl⟩
    refine ((Set.finite_Iic n).image (Nat.cast : ℕ → M)).subset fun y hy ↦ ?_
    obtain ⟨m, rfl⟩ := mem_range_natCast_of_le_natCast hy
    exact ⟨m, Nat.cast_le.mp hy, rfl⟩

/-- Purely order-theoretic characterization of `ArchimedeanEquiv`: the closed interval
`Set.Icc (min x y) (max x y)` is finite if and only if `ArchimedeanEquiv x y`. -/
theorem finite_Icc_iff_archimedeanEquiv {x y : M} :
    (Set.Icc (min x y) (max x y)).Finite ↔ ArchimedeanEquiv x y := by
  have aux : ∀ {a b : M}, a ≤ b → ((Set.Icc a b).Finite ↔ ArchimedeanEquiv a b) := by
    intro a b hab
    refine ⟨fun hfin ↦ ?_, ?_⟩
    · by_contra hne
      have hlt : ∀ n : ℕ, a + (n : M) < b := fun n ↦
        lt_of_not_ge fun hge ↦ hne ⟨n, hab.trans le_self_add, hge⟩
      have hinf : Set.Infinite ((fun n : ℕ ↦ a + (n : M)) '' Set.univ) :=
        Set.infinite_univ.image fun _ _ _ _ h ↦ Nat.cast_injective (add_left_cancel h)
      refine hinf (hfin.subset ?_)
      rintro _ ⟨n, -, rfl⟩
      exact ⟨le_self_add, (hlt n).le⟩
    · rintro ⟨n, _, hba⟩
      refine ((Set.finite_Iic n).image (fun m : ℕ ↦ a + (m : M))).subset fun z ⟨haz, hzb⟩ ↦ ?_
      obtain ⟨c, rfl⟩ := exists_add_of_le haz
      have hc : c ≤ (n : M) := le_of_add_le_add_left (hzb.trans hba)
      obtain ⟨m, rfl⟩ := mem_range_natCast_of_le_natCast hc
      exact ⟨m, Nat.cast_le.mp hc, rfl⟩
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy]; exact aux hxy
  · rw [min_eq_right hyx, max_eq_left hyx, archimedeanEquiv_comm]; exact aux hyx

end DiscreteOrderedSemiring

/-! ### 3. Linear order and absence of maximum galaxies -/

section GalaxyLinearOrder
variable {M : Type*} [CommSemiring M] [LinearOrder M] [CanonicallyOrderedAdd M]

/-- Canonical linear order on `NonstandardGalaxy M` induced by the ambient order on `M` modulo
`ArchimedeanEquiv`. -/
noncomputable instance instLinearOrderNonstandardGalaxy : LinearOrder (NonstandardGalaxy M) where
  le := Quotient.lift₂ (fun a b : NonstandardElem M ↦ a.val ≤ b.val ∨ ArchimedeanEquiv a.val b.val)
    (by
      have aux : ∀ {u₁ u₂ v₁ v₂ : NonstandardElem M},
          ArchimedeanEquiv u₁.val u₂.val → ArchimedeanEquiv v₁.val v₂.val →
            u₁.val ≤ v₁.val ∨ ArchimedeanEquiv u₁.val v₁.val →
              u₂.val ≤ v₂.val ∨ ArchimedeanEquiv u₂.val v₂.val := by
        intro u₁ u₂ v₁ v₂ hu hv h
        rcases h with hle | heq
        · rcases le_total u₂.val v₂.val with hle' | hge'
          · exact Or.inl hle'
          · obtain ⟨m, hm₁, _⟩ := hu.symm; obtain ⟨n, hn₁, _⟩ := hv
            refine Or.inr ⟨m + n, ?_, hge'.trans le_self_add⟩
            calc u₂.val ≤ u₁.val + (m : M) := hm₁
              _ ≤ v₁.val + (m : M) := add_le_add_left hle _
              _ ≤ (v₂.val + (n : M)) + (m : M) := add_le_add_left hn₁ _
              _ = v₂.val + ((m + n : ℕ) : M) := by rw [Nat.cast_add, add_assoc, add_comm (n : M)]
        · exact Or.inr (hu.symm.trans (heq.trans hv))
      exact fun _ _ _ _ ha hb ↦ propext ⟨aux ha hb, aux ha.symm hb.symm⟩)
  le_refl g := Quotient.inductionOn g fun a ↦
    (Or.inl le_rfl : a.val ≤ a.val ∨ ArchimedeanEquiv a.val a.val)
  le_trans g₁ g₂ g₃ := Quotient.inductionOn₃ g₁ g₂ g₃ fun a b c
      (h₁ : a.val ≤ b.val ∨ ArchimedeanEquiv a.val b.val)
      (h₂ : b.val ≤ c.val ∨ ArchimedeanEquiv b.val c.val) ↦ by
    change a.val ≤ c.val ∨ ArchimedeanEquiv a.val c.val
    rcases h₁ with hab | hab <;> rcases h₂ with hbc | hbc
    · exact Or.inl (hab.trans hbc)
    · exact (le_total a.val c.val).imp id fun hca ↦ (ArchimedeanEquiv.convex hca hab hbc.symm).symm
    · exact (le_total a.val c.val).imp id fun hca ↦
        hab.trans (ArchimedeanEquiv.convex hbc hca hab.symm)
    · exact Or.inr (hab.trans hbc)
  le_antisymm g₁ g₂ := Quotient.inductionOn₂ g₁ g₂ fun a b
      (h₁ : a.val ≤ b.val ∨ ArchimedeanEquiv a.val b.val)
      (h₂ : b.val ≤ a.val ∨ ArchimedeanEquiv b.val a.val) ↦ Quotient.sound <| by
    change ArchimedeanEquiv a.val b.val
    rcases h₁ with hab | hab
    · rcases h₂ with hba | hba
      · rw [le_antisymm hab hba]; exact ArchimedeanEquiv.refl _
      · exact hba.symm
    · exact hab
  le_total g₁ g₂ := Quotient.inductionOn₂ g₁ g₂ fun a b ↦
    (le_total a.val b.val).imp
      (fun h ↦ (Or.inl h : a.val ≤ b.val ∨ ArchimedeanEquiv a.val b.val))
      (fun h ↦ (Or.inl h : b.val ≤ a.val ∨ ArchimedeanEquiv b.val a.val))
  toDecidableLE := Classical.decRel _

/-- Characterization of `≤` on `NonstandardGalaxy M` on quotient representatives. -/
@[simp, grind =] theorem galaxyMk_le_galaxyMk_iff {a b : NonstandardElem M} :
    galaxyMk a ≤ galaxyMk b ↔ a.val ≤ b.val ∨ ArchimedeanEquiv a.val b.val := Iff.rfl

/-- Characterization of `<` on `NonstandardGalaxy M`: `galaxyMk a < galaxyMk b` iff
`a.val + (n : M) < b.val` for all `n : ℕ`. -/
@[simp, grind =] theorem galaxyMk_lt_galaxyMk_iff {a b : NonstandardElem M} :
    galaxyMk a < galaxyMk b ↔ ∀ n : ℕ, a.val + (n : M) < b.val := by
  rw [lt_iff_le_not_ge, galaxyMk_le_galaxyMk_iff, galaxyMk_le_galaxyMk_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨hab | hab, hnot⟩ n
    · exact lt_of_not_ge fun hbn ↦ hnot (Or.inr ⟨n, hbn, hab.trans le_self_add⟩)
    · exact absurd (Or.inr hab.symm) hnot
  · have hab : a.val < b.val := by simpa using h 0
    exact ⟨Or.inl hab.le, fun | Or.inl hba => not_lt_of_ge hba hab
                              | Or.inr ⟨n, hbn, _⟩ => not_lt_of_ge hbn (h n)⟩

end GalaxyLinearOrder

section NoMaxGalaxy
variable {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M]

/-- Doubling preserves nonstandardness: if `a : NonstandardElem M`, then `2 * a.val` is
nonstandard. -/
theorem isNonstandardElem_two_mul (a : NonstandardElem M) :
    IsNonstandardElem (2 * a.val) := by
  intro ⟨n, hn⟩
  have hlt : a.val < 2 * a.val := by
    rw [two_mul]
    exact lt_add_of_pos_right a.val (zero_lt_one.trans (by simpa using natCast_lt_nonstandard a 1))
  exact a.property (mem_range_natCast_of_le_natCast (hlt.le.trans hn.symm.le))

/-- For every nonstandard element `a`, the galaxy of `2 * a.val` strictly exceeds that of `a`. -/
theorem galaxyMk_lt_two_mul (a : NonstandardElem M) :
    galaxyMk a < galaxyMk ⟨2 * a.val, isNonstandardElem_two_mul a⟩ := by
  rw [galaxyMk_lt_galaxyMk_iff]; intro n
  change a.val + (n : M) < 2 * a.val; rw [two_mul]
  exact add_lt_add_right (natCast_lt_nonstandard a n) a.val

/-- `NonstandardGalaxy M` has no maximum element, witnessed by `a ↦ 2 * a`. -/
instance instNoMaxOrderNonstandardGalaxy : NoMaxOrder (NonstandardGalaxy M) where
  exists_gt g := Quotient.inductionOn g fun a ↦
    ⟨galaxyMk ⟨2 * a.val, isNonstandardElem_two_mul a⟩, galaxyMk_lt_two_mul a⟩

end NoMaxGalaxy

/-! ### 4. Parity division, density, NoMinOrder, and Henkin's countable order-type theorem -/

/-- A semiring `M` satisfies *parity division* if every element `x : M` is even (`2 * q`) or odd
(`2 * q + 1`). -/
class HasParityDivision (M : Type*) [Semiring M] : Prop where
  /-- Every element of `M` can be written as `2 * q` or `2 * q + 1`. -/
  exists_even_or_odd : ∀ x : M, ∃ q : M, x = 2 * q ∨ x = 2 * q + 1

/-- Elementwise characterization of `HasParityDivision M`. -/
@[simp, grind =] theorem hasParityDivision_iff {M : Type*} [Semiring M] :
    HasParityDivision M ↔ ∀ x : M, ∃ q : M, x = 2 * q ∨ x = 2 * q + 1 :=
  ⟨fun h ↦ h.exists_even_or_odd, fun h ↦ ⟨h⟩⟩

/-- Standard natural numbers `ℕ` satisfy `HasParityDivision` via division by `2`. -/
instance instHasParityDivisionNat : HasParityDivision ℕ where
  exists_even_or_odd n := ⟨n / 2, by omega⟩

section ParityGalaxy
variable {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M] [HasParityDivision M]

/-- Under `HasParityDivision M`, `NonstandardGalaxy M` has no minimum element (`a ↦ ⌊a / 2⌋`). -/
instance instNoMinOrderNonstandardGalaxy : NoMinOrder (NonstandardGalaxy M) where
  exists_lt g := Quotient.inductionOn g fun a ↦ by
    obtain ⟨q, hq⟩ := HasParityDivision.exists_even_or_odd a.val
    have hq_ns : IsNonstandardElem q := by
      rintro ⟨k, rfl⟩
      have ha_le : a.val ≤ ((2 * k + 1 : ℕ) : M) := by
        rcases hq with h | h
        · rw [h]; push_cast; exact le_self_add
        · rw [h]; push_cast; exact le_rfl
      exact a.property (mem_range_natCast_of_le_natCast ha_le)
    refine ⟨galaxyMk ⟨q, hq_ns⟩, galaxyMk_lt_galaxyMk_iff.mpr fun n ↦ ?_⟩
    have hlt : q + (n : M) < 2 * q := by
      rw [two_mul]; exact add_lt_add_right (natCast_lt_nonstandard ⟨q, hq_ns⟩ n) q
    rcases hq with h | h
    · rw [h]; exact hlt
    · rw [h]; exact hlt.trans_le le_self_add

/-- Under `HasParityDivision M`, `NonstandardGalaxy M` is densely ordered via midpoint parity
division `a + b = 2 * m + r`. -/
instance instDenselyOrderedNonstandardGalaxy : DenselyOrdered (NonstandardGalaxy M) where
  dense g₁ g₂ := Quotient.inductionOn₂ g₁ g₂ fun a b hab ↦ by
    have hab' := galaxyMk_lt_galaxyMk_iff.mp hab
    obtain ⟨m, hm⟩ := HasParityDivision.exists_even_or_odd (a.val + b.val)
    have h2m1 : 2 * a.val < 2 * m + 1 := by
      have hab0 : a.val < b.val := by simpa using hab' 0
      calc 2 * a.val = a.val + a.val := two_mul a.val
        _ < a.val + b.val := add_lt_add_right hab0 a.val
        _ ≤ 2 * m + 1 := by
          rcases hm with h | h
          · rw [h]; exact le_self_add
          · rw [h]
    have ham : a.val ≤ m := by
      by_contra hgt
      have hma1 : m + 1 ≤ a.val := Order.add_one_le_iff.mpr (lt_of_not_ge hgt)
      have hle : 2 * m + 2 ≤ 2 * a.val := by
        simpa [mul_add] using mul_le_mul_of_nonneg_left hma1 (zero_le : 0 ≤ (2 : M))
      have hlt2 : 2 * m + 1 < 2 * m + 2 := by
        rw [show (2 : M) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
        exact lt_add_of_pos_right _ zero_lt_one
      exact not_lt_of_ge hle (h2m1.trans hlt2)
    have hm_ns : IsNonstandardElem m := fun ⟨k, hk⟩ ↦
      a.property (mem_range_natCast_of_le_natCast (ham.trans hk.symm.le))
    refine ⟨galaxyMk ⟨m, hm_ns⟩, galaxyMk_lt_galaxyMk_iff.mpr fun n ↦ ?_,
      galaxyMk_lt_galaxyMk_iff.mpr fun n ↦ ?_⟩
    · by_contra hge
      have h2m : 2 * m ≤ 2 * a.val + 2 * (n : M) := by
        simpa [mul_add] using mul_le_mul_of_nonneg_left (le_of_not_gt hge) (zero_le : 0 ≤ (2 : M))
      have hab_le : a.val + b.val ≤ a.val + (a.val + ((2 * n + 1 : ℕ) : M)) := by
        rcases hm with h | h
        · rw [h]
          calc 2 * m ≤ 2 * a.val + 2 * (n : M) := h2m
            _ ≤ 2 * a.val + 2 * (n : M) + 1 := le_self_add
            _ = a.val + (a.val + ((2 * n + 1 : ℕ) : M)) := by push_cast; ring
        · rw [h]
          calc 2 * m + 1 ≤ 2 * a.val + 2 * (n : M) + 1 := add_le_add_left h2m 1
            _ = a.val + (a.val + ((2 * n + 1 : ℕ) : M)) := by push_cast; ring
      exact not_lt_of_ge (le_of_add_le_add_left hab_le) (hab' (2 * n + 1))
    · by_contra hge
      have h2bm : 2 * b.val ≤ 2 * m + 2 * (n : M) := by
        simpa [mul_add] using mul_le_mul_of_nonneg_left (le_of_not_gt hge) (zero_le : 0 ≤ (2 : M))
      have h2mab : 2 * m ≤ a.val + b.val := by
        rcases hm with h | h
        · rw [h]
        · rw [h]; exact le_self_add
      have h2b : b.val + b.val ≤ b.val + (a.val + ((2 * n : ℕ) : M)) := by
        calc b.val + b.val = 2 * b.val := (two_mul b.val).symm
          _ ≤ 2 * m + 2 * (n : M) := h2bm
          _ ≤ (a.val + b.val) + 2 * (n : M) := add_le_add_left h2mab _
          _ = b.val + (a.val + ((2 * n : ℕ) : M)) := by push_cast; ring
      exact not_lt_of_ge (le_of_add_le_add_left h2b) (hab' (2 * n))

end ParityGalaxy

section Henkin
variable {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M]

/-- For any countable nonstandard discrete canonically ordered commutative semiring `M` with parity
division, `NonstandardGalaxy M` is order-isomorphic to `ℚ`. -/
theorem nonstandardGalaxy_orderIso_rat [Countable M] [HasParityDivision M]
    (hns : Nonempty (NonstandardElem M)) :
    Nonempty (NonstandardGalaxy M ≃o ℚ) := by
  have : Nonempty (NonstandardGalaxy M) := hns.map galaxyMk
  have : Countable (NonstandardGalaxy M) := Quotient.countable
  exact Order.iso_of_countable_dense (NonstandardGalaxy M) ℚ

/-- Global galaxy-block assembly: any order isomorphism `NonstandardGalaxy M ≃o Q` lifts to a
global order isomorphism `M ≃o ℕ ⊕ₗ (Q ×ₗ ℤ)`. -/
theorem orderIso_nat_sumLex_prodLex_int_of_galaxyOrderIso {Q : Type*} [LinearOrder Q]
    (e : NonstandardGalaxy M ≃o Q) :
    Nonempty (M ≃o ℕ ⊕ₗ (Q ×ₗ ℤ)) := by
  classical
  let sec : Q → NonstandardElem M := fun q ↦ (galaxyMk_surjective (e.symm q)).choose
  have hsec : ∀ q : Q, galaxyMk (sec q) = e.symm q :=
    fun q ↦ (galaxyMk_surjective (e.symm q)).choose_spec
  let toM : ℕ ⊕ₗ (Q ×ₗ ℤ) → M := fun u ↦
    match ofLex u with
    | Sum.inl n => (n : M)
    | Sum.inr qk => (galaxyOrderIsoInt (sec (ofLex qk).1) (ofLex qk).2 : M)
  have hstrict : StrictMono toM := by
    intro u₁ u₂ hlt
    rcases u₁ with n₁ | qk₁ <;> rcases u₂ with n₂ | qk₂
    · exact Nat.cast_lt.mpr (Sum.Lex.inl_lt_inl_iff.mp hlt)
    · have ha := (galaxyOrderIsoInt (sec (ofLex qk₂).1) (ofLex qk₂).2).property
      exact natCast_lt_nonstandard
        ⟨_, (isNonstandardElem_iff_of_archimedeanEquiv ha).mpr (sec (ofLex qk₂).1).property⟩ n₁
    · exact absurd hlt Sum.Lex.not_inr_lt_inl
    · rcases qk₁ with ⟨q₁, k₁⟩; rcases qk₂ with ⟨q₂, k₂⟩
      change (galaxyOrderIsoInt (sec q₁) k₁ : M) < (galaxyOrderIsoInt (sec q₂) k₂ : M)
      rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp hlt) with hq | ⟨rfl, hk⟩
      · have hx₁ := (galaxyOrderIsoInt (sec q₁) k₁).property
        have hx₂ := (galaxyOrderIsoInt (sec q₂) k₂).property
        have hns₁ : IsNonstandardElem (galaxyOrderIsoInt (sec q₁) k₁ : M) :=
          (isNonstandardElem_iff_of_archimedeanEquiv hx₁).mpr (sec q₁).property
        have hns₂ : IsNonstandardElem (galaxyOrderIsoInt (sec q₂) k₂ : M) :=
          (isNonstandardElem_iff_of_archimedeanEquiv hx₂).mpr (sec q₂).property
        have hmk₁ : galaxyMk ⟨_, hns₁⟩ = galaxyMk (sec q₁) := galaxyMk_eq_galaxyMk_iff.mpr hx₁
        have hmk₂ : galaxyMk ⟨_, hns₂⟩ = galaxyMk (sec q₂) := galaxyMk_eq_galaxyMk_iff.mpr hx₂
        have hlt_gal : galaxyMk ⟨_, hns₁⟩ < galaxyMk ⟨_, hns₂⟩ := by
          rw [hmk₁, hmk₂, hsec q₁, hsec q₂]
          exact e.symm.strictMono hq
        simpa using (galaxyMk_lt_galaxyMk_iff.mp hlt_gal) 0
      · exact (galaxyOrderIsoInt (sec q₁)).strictMono hk
  have hsurj : Function.Surjective toM := by
    intro x
    by_cases hx : x ∈ Set.range (Nat.cast : ℕ → M)
    · obtain ⟨n, rfl⟩ := hx; exact ⟨toLex (Sum.inl n), rfl⟩
    · let a : NonstandardElem M := ⟨x, hx⟩
      let q : Q := e (galaxyMk a)
      have heq : ArchimedeanEquiv x (sec q).val := by
        have hmk : galaxyMk a = galaxyMk (sec q) := by
          rw [hsec q, OrderIso.symm_apply_apply]
        exact galaxyMk_eq_galaxyMk_iff.mp hmk
      let k : ℤ := (galaxyOrderIsoInt (sec q)).symm ⟨x, heq⟩
      refine ⟨toLex (Sum.inr (toLex (q, k))), ?_⟩
      exact congr_arg Subtype.val ((galaxyOrderIsoInt (sec q)).apply_symm_apply ⟨x, heq⟩)
  exact ⟨(hstrict.orderIsoOfSurjective toM hsurj).symm⟩

/-- **Henkin's Countable Order-Type Theorem**: every countable nonstandard discrete canonically
ordered commutative semiring `M` satisfying `HasParityDivision` has order type
`ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem henkin_orderIso [Countable M] [HasParityDivision M]
    (hns : Nonempty (NonstandardElem M)) :
    Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :=
  let ⟨e⟩ := nonstandardGalaxy_orderIso_rat hns
  orderIso_nat_sumLex_prodLex_int_of_galaxyOrderIso e

end Henkin

/-! ### 5. Order-isomorphism descent and sharpness bridge -/

section SharpnessBridge

/-- In Henkin's canonical order `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`, the principal ideal `Set.Iic u` is finite if and
only if `u` lies in the standard left summand `toLex (Sum.inl n)`. -/
theorem finite_Iic_henkinModel_iff (u : ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :
    (Set.Iic u).Finite ↔ ∃ n : ℕ, u = toLex (Sum.inl n) := by
  rcases h : ofLex u with n | qk
  · have hu : u = toLex (Sum.inl n) := by rw [← h, toLex_ofLex]
    rw [hu]; refine ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ ?_⟩
    refine ((Set.finite_Iic n).image
        (fun m : ℕ ↦ (toLex (Sum.inl m) : ℕ ⊕ₗ (ℚ ×ₗ ℤ)))).subset fun v hv ↦ ?_
    rcases hv_eq : ofLex v with m | rk
    · have hv' : v = toLex (Sum.inl m) := by rw [← hv_eq, toLex_ofLex]
      rw [hv'] at hv; exact ⟨m, Sum.Lex.inl_le_inl_iff.mp hv, hv'.symm⟩
    · have hv' : v = toLex (Sum.inr rk) := by rw [← hv_eq, toLex_ofLex]
      rw [hv'] at hv; exact absurd hv Sum.Lex.not_inr_le_inl
  · have hu : u = toLex (Sum.inr qk) := by rw [← h, toLex_ofLex]
    rw [hu]
    refine ⟨fun hfin ↦ False.elim ?_,
      fun ⟨_, hn⟩ ↦ False.elim (Sum.inr_ne_inl (ofLex.injective hn))⟩
    have hinf : Set.Infinite
        ((fun m : ℕ ↦ (toLex (Sum.inl m) : ℕ ⊕ₗ (ℚ ×ₗ ℤ))) '' Set.univ) :=
      Set.infinite_univ.image fun _ _ _ _ hm ↦ Sum.inl.inj (ofLex.injective hm)
    refine hinf (hfin.subset ?_)
    rintro _ ⟨m, -, rfl⟩
    exact Sum.Lex.inl_le_inr m qk

private lemma inr_toLex_mono (q : ℚ) :
    Monotone (fun k : ℤ ↦ (toLex (Sum.inr (toLex (q, k))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ))) :=
  fun _ _ hk ↦ Sum.Lex.inr_le_inr_iff.mpr (Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, hk⟩))

/-- In `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`, the closed interval between two right-summand elements
`toLex (Sum.inr (toLex (q₁, k₁)))` and `toLex (Sum.inr (toLex (q₂, k₂)))` is finite if and only if
they share the same rational galaxy coordinate `q₁ = q₂`. -/
theorem finite_Icc_henkinModel_inr_iff (q₁ q₂ : ℚ) (k₁ k₂ : ℤ) :
    (Set.Icc
      (min (toLex (Sum.inr (toLex (q₁, k₁))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ))
        (toLex (Sum.inr (toLex (q₂, k₂)))))
      (max (toLex (Sum.inr (toLex (q₁, k₁))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ))
        (toLex (Sum.inr (toLex (q₂, k₂)))))).Finite ↔ q₁ = q₂ := by
  refine ⟨fun hfin ↦ ?_, ?_⟩
  · by_contra hne
    have aux : ∀ {r₁ r₂ : ℚ} {j₁ j₂ : ℤ}, r₁ < r₂ →
        (Set.Icc (toLex (Sum.inr (toLex (r₁, j₁))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ))
          (toLex (Sum.inr (toLex (r₂, j₂))))).Infinite := by
      intro r₁ r₂ j₁ j₂ hr
      have hinj : Set.InjOn
          (fun q : ℚ ↦ (toLex (Sum.inr (toLex (q, (0 : ℤ)))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ)))
          (Set.Ioo r₁ r₂) := fun a _ b _ h ↦
        (Prod.ext_iff.mp (ofLex.injective (Sum.inr.inj (ofLex.injective h)))).1
      refine ((Set.Ioo_infinite hr).image hinj).mono ?_
      rintro _ ⟨q, ⟨hq₁, hq₂⟩, rfl⟩
      exact ⟨Sum.Lex.inr_le_inr_iff.mpr (Prod.Lex.toLex_le_toLex.mpr (Or.inl hq₁)),
        Sum.Lex.inr_le_inr_iff.mpr (Prod.Lex.toLex_le_toLex.mpr (Or.inl hq₂))⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (toLex (Sum.inr (toLex (q₁, k₁))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ≤
          toLex (Sum.inr (toLex (q₂, k₂))) :=
        Sum.Lex.inr_le_inr_iff.mpr (Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt))
      rw [min_eq_left hle, max_eq_right hle] at hfin; exact aux hlt hfin
    · have hle : (toLex (Sum.inr (toLex (q₂, k₂))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ)) ≤
          toLex (Sum.inr (toLex (q₁, k₁))) :=
        Sum.Lex.inr_le_inr_iff.mpr (Prod.Lex.toLex_le_toLex.mpr (Or.inl hgt))
      rw [min_eq_right hle, max_eq_left hle] at hfin; exact aux hgt hfin
  · rintro rfl
    rw [← (inr_toLex_mono q₁).map_min, ← (inr_toLex_mono q₁).map_max]
    refine ((Set.finite_Icc (min k₁ k₂) (max k₁ k₂)).image
        (fun k : ℤ ↦ (toLex (Sum.inr (toLex (q₁, k))) : ℕ ⊕ₗ (ℚ ×ₗ ℤ)))).subset ?_
    intro u ⟨hu₁, hu₂⟩
    rcases hu_eq : ofLex u with n | rk
    · have hu' : u = toLex (Sum.inl n) := by rw [← hu_eq, toLex_ofLex]
      rw [hu'] at hu₁; exact absurd hu₁ Sum.Lex.not_inr_le_inl
    · rcases hrk_eq : ofLex rk with ⟨r, k⟩
      have hu' : u = toLex (Sum.inr (toLex (r, k))) := by
        rw [← hrk_eq, toLex_ofLex, ← hu_eq, toLex_ofLex]
      rw [hu'] at hu₁ hu₂
      have h₁ := Prod.Lex.toLex_le_toLex.mp (Sum.Lex.inr_le_inr_iff.mp hu₁)
      have h₂ := Prod.Lex.toLex_le_toLex.mp (Sum.Lex.inr_le_inr_iff.mp hu₂)
      have hr : r = q₁ := by
        rcases h₁ with hr₁ | ⟨hr₁, _⟩
        · rcases h₂ with hr₂ | ⟨hr₂, _⟩
          · exact absurd (hr₁.trans hr₂) (lt_irrefl _)
          · exact hr₂
        · exact hr₁.symm
      subst hr
      exact ⟨k, ⟨(h₁.resolve_left (lt_irrefl _)).2, (h₂.resolve_left (lt_irrefl _)).2⟩, hu'.symm⟩

private lemma finite_Iic_map_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (x : α) : (Set.Iic (e x)).Finite ↔ (Set.Iic x).Finite := by
  rw [← e.image_Iic, Set.finite_image_iff e.injective.injOn]

private lemma finite_Icc_min_max_map_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (x y : α) :
    (Set.Icc (min (e x) (e y)) (max (e x) (e y))).Finite ↔
      (Set.Icc (min x y) (max x y)).Finite := by
  rw [← e.monotone.map_min, ← e.monotone.map_max, ← e.image_Icc,
    Set.finite_image_iff e.injective.injOn]

section Descent
variable {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M]

/-- Order-isomorphism descent: for *any* discrete canonically ordered commutative semiring `M`, an
order isomorphism `M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)` descends to an order isomorphism
`NonstandardGalaxy M ≃o ℚ`. -/
theorem nonempty_nonstandardGalaxy_orderIso_rat_of_henkin
    (h : Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ))) :
    Nonempty (NonstandardGalaxy M ≃o ℚ) := by
  obtain ⟨e⟩ := h
  have hns_inr : ∀ (q : ℚ) (k : ℤ),
      IsNonstandardElem (e.symm (toLex (Sum.inr (toLex (q, k))))) := by
    intro q k hmem
    rw [← finite_Iic_iff_mem_range_natCast, ← finite_Iic_map_orderIso e,
      e.apply_symm_apply, finite_Iic_henkinModel_iff] at hmem
    obtain ⟨n, hn⟩ := hmem; exact Sum.inr_ne_inl (ofLex.injective hn)
  let φ : ℚ → NonstandardGalaxy M := fun q ↦
    galaxyMk ⟨e.symm (toLex (Sum.inr (toLex (q, 0)))), hns_inr q 0⟩
  have hφ_le : ∀ {q₁ q₂ : ℚ}, φ q₁ ≤ φ q₂ ↔ q₁ ≤ q₂ := by
    intro q₁ q₂; dsimp [φ]; rw [galaxyMk_le_galaxyMk_iff]
    have harch : ArchimedeanEquiv
        (e.symm (toLex (Sum.inr (toLex (q₁, (0 : ℤ))))))
        (e.symm (toLex (Sum.inr (toLex (q₂, (0 : ℤ)))))) ↔ q₁ = q₂ := by
      rw [← finite_Icc_iff_archimedeanEquiv, ← finite_Icc_min_max_map_orderIso e,
        e.apply_symm_apply, e.apply_symm_apply, finite_Icc_henkinModel_inr_iff]
    have hle_elem : e.symm (toLex (Sum.inr (toLex (q₁, (0 : ℤ))))) ≤
        e.symm (toLex (Sum.inr (toLex (q₂, (0 : ℤ))))) ↔ q₁ ≤ q₂ := by
      rw [e.symm.le_iff_le, Sum.Lex.inr_le_inr_iff, Prod.Lex.toLex_le_toLex]
      exact ⟨fun | Or.inl hlt => hlt.le | Or.inr ⟨heq, _⟩ => heq.le,
        fun hle ↦ (eq_or_lt_of_le hle).elim (fun heq ↦ Or.inr ⟨heq, le_rfl⟩) Or.inl⟩
    rw [hle_elem, harch]
    exact ⟨fun | Or.inl hle => hle | Or.inr heq => heq.le, Or.inl⟩
  have hφ_surj : Function.Surjective φ := by
    intro g; obtain ⟨a, rfl⟩ := galaxyMk_surjective g
    have hnot_fin : ¬ (Set.Iic (e a.val)).Finite := by
      rw [finite_Iic_map_orderIso e, finite_Iic_iff_mem_range_natCast]; exact a.property
    rcases he : ofLex (e a.val) with n | qk
    · exfalso; have he' : e a.val = toLex (Sum.inl n) := by rw [← he, toLex_ofLex]
      exact hnot_fin ((finite_Iic_henkinModel_iff _).mpr ⟨n, he'⟩)
    · rcases hqk : ofLex qk with ⟨q, k⟩
      have he' : e a.val = toLex (Sum.inr (toLex (q, k))) := by
        rw [← hqk, toLex_ofLex, ← he, toLex_ofLex]
      refine ⟨q, ?_⟩; dsimp [φ]
      rw [galaxyMk_eq_galaxyMk_iff, ← finite_Icc_iff_archimedeanEquiv,
        ← finite_Icc_min_max_map_orderIso e, e.apply_symm_apply, he',
        finite_Icc_henkinModel_inr_iff]
  have hφ_strict : StrictMono φ :=
    fun _ _ h ↦ lt_of_le_not_ge (hφ_le.mpr h.le) (mt hφ_le.mp h.not_ge)
  exact ⟨(hφ_strict.orderIsoOfSurjective φ hφ_surj).symm⟩

/-- If `M` has Henkin's order type `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`, then `NonstandardGalaxy M` has no minimum
element. -/
theorem noMinOrder_nonstandardGalaxy_of_henkin
    (h : Nonempty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ))) :
    NoMinOrder (NonstandardGalaxy M) := by
  obtain ⟨e⟩ := nonempty_nonstandardGalaxy_orderIso_rat_of_henkin h
  exact ⟨fun g ↦ let ⟨q, hq⟩ := exists_lt (e g); ⟨e.symm q, e.symm_apply_lt.mpr hq⟩⟩

/-- Contrapositive sharpness obstruction: if `NonstandardGalaxy M` possesses a least element, then
`M` is not order-isomorphic to `ℕ ⊕ₗ (ℚ ×ₗ ℤ)`. -/
theorem isEmpty_henkin_orderIso_of_exists_isLeast_galaxy
    (hleast : ∃ g : NonstandardGalaxy M, IsLeast Set.univ g) :
    IsEmpty (M ≃o ℕ ⊕ₗ (ℚ ×ₗ ℤ)) :=
  ⟨fun e ↦ by
    have hnm := noMinOrder_nonstandardGalaxy_of_henkin ⟨e⟩
    obtain ⟨g, _, hmin⟩ := hleast
    obtain ⟨g', hg'⟩ := hnm.exists_lt g
    exact not_lt_of_ge (hmin trivial) hg'⟩

end Descent
end SharpnessBridge

/-! ### 6. Nontrivial positive and negative witnesses -/

section Witnesses

/-- Distinct elements `(0 : ℕ)` and `(1 : ℕ)` in the nontrivial ordered semiring `ℕ` are
archimedean equivalent. -/
theorem exists_nontrivial_archimedeanEquiv_nat :
    Nontrivial ℕ ∧ ∃ a b : ℕ, a ≠ b ∧ ArchimedeanEquiv a b :=
  ⟨inferInstance, 0, 1, zero_ne_one, 1, by omega, by omega⟩

/-- In the nontrivial preordered function semiring `ℕ → ℕ`, `id` and `0` are not archimedean
equivalent. -/
theorem exists_nontrivial_not_archimedeanEquiv_natFun :
    Nontrivial (ℕ → ℕ) ∧ ∃ a b : ℕ → ℕ, ¬ ArchimedeanEquiv a b := by
  refine ⟨inferInstance, id, 0, fun ⟨n, hn, _⟩ ↦ ?_⟩
  have h : n + 1 ≤ n := by simpa using hn (n + 1)
  omega

/-- In `ℤ`, `-1` is a nonstandard element (`IsNonstandardElem (-1 : ℤ)`). -/
theorem exists_nontrivial_isNonstandardElem_int :
    Nontrivial ℤ ∧ ∃ a : ℤ, IsNonstandardElem a := by
  refine ⟨inferInstance, -1, fun ⟨n, hn⟩ ↦ ?_⟩
  change (n : ℤ) = -1 at hn; omega

/-- In `ℤ`, `(0 : ℤ)` is standard (`¬ IsNonstandardElem (0 : ℤ)`). -/
theorem exists_nontrivial_not_isNonstandardElem_int :
    Nontrivial ℤ ∧ ∃ a : ℤ, ¬ IsNonstandardElem a :=
  ⟨inferInstance, 0, by simp⟩

/-- The nontrivial commutative polynomial semiring `Polynomial ℕ` fails `HasParityDivision`: the
indeterminate `Polynomial.X` is neither `2 * q` nor `2 * q + 1`. -/
theorem not_hasParityDivision_polynomial_nat :
    Nontrivial (Polynomial ℕ) ∧ ¬ HasParityDivision (Polynomial ℕ) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  obtain ⟨q, hq | hq⟩ := h.exists_even_or_odd Polynomial.X
  · have h1 := congr_arg (Polynomial.eval 1) hq; simp at h1; omega
  · have h0 := congr_arg (Polynomial.eval 0) hq; simp at h0

end Witnesses

end FirstOrder.Arithmetic
