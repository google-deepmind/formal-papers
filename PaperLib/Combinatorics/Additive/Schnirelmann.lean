module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.Schnirelmann
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.Rify

/-!
# Identity-Augmented Product Sets, Generalized Density, and Mann's Theorem

This module develops reusable additive-combinatorial infrastructure extending Mathlib's
`schnirelmannDensity`:

1. **Identity-augmented product sets and sumsets** (`Set.mulWithOne`, `Set.addWithZero`,
   `List.prodWithOne`, `List.sumWithZero`, `Set.powWithOne`, `Set.nsmulWithZero`): product and
   sumset operations obtained after adjoining the identity element to each factor, preserving
   factor inclusion, noncommutative monoid ordering, and associativity.
2. **Generalized finite-family density** (`Set.familyDensity`): normalized infimal density over
   an arbitrary family `𝒥 : Set (Set X)` of subsets, establishing monotonicity, bounds,
   disjoint-witness vanishing, and unit-density characterizations for nonempty families of
   nonempty finite sets, together with the bridge `Set.schnirelmannFamily` to
   `schnirelmannDensity`.
3. **Mann's addition theorem and Shnirel'man's basis theorem**: via `Finset.addDysonETransform` on
   finite intervals, we prove Mann's sharp lower bound `min 1 (σ(A) + σ(B)) ≤ σ(A +₀ B)`,
   deduce Shnirel'man's product inequality and $h$-fold inductive bound, derive Shnirel'man's
   basis theorem (`0 < σ(A) → ∃ h ≥ 1, h •₀ A = Set.univ`), and record classical witnesses.

## Main declarations

- `Set.mulWithOne`, `Set.addWithZero`, `Set.mulWithOne_def`, `Set.addWithZero_def`,
  `Set.mem_mulWithOne`, `Set.mem_addWithZero`, `Set.one_mem_mulWithOne`, `Set.zero_mem_addWithZero`,
  `Set.subset_mulWithOne_left`, `Set.subset_addWithZero_left`, `Set.subset_mulWithOne_right`,
  `Set.subset_addWithZero_right`, `Set.mulWithOne_mono`, `Set.addWithZero_mono`,
  `Set.insert_one_mulWithOne`, `Set.insert_zero_addWithZero`, `Set.mulWithOne_comm`,
  `Set.addWithZero_comm`, `Set.mulWithOne_assoc`, `Set.addWithZero_assoc`,
  `List.prodWithOne`, `List.sumWithZero`, `List.prodWithOne_def`, `List.sumWithZero_def`,
  `List.prodWithOne_singleton`, `List.sumWithZero_singleton`,
  `List.prodWithOne_two`, `List.sumWithZero_two`,
  `List.prodWithOne_cons_eq_mulWithOne`, `List.sumWithZero_cons_eq_addWithZero`,
  `List.prodWithOne_concat`, `List.sumWithZero_concat`,
  `List.subset_prodWithOne_of_mem`, `List.subset_sumWithZero_of_mem`,
  `Set.powWithOne`, `Set.nsmulWithZero`,
  `Set.powWithOne_def`, `Set.nsmulWithZero_def`, `Set.powWithOne_add`, `Set.nsmulWithZero_add`.
- `Set.familyDensity`, `Set.familyDensity_def`, `Set.familyDensity_nonneg`,
  `Set.familyDensity_le_one`, `Set.familyDensity_mono`, `Set.familyDensity_le_div`,
  `Set.familyDensity_mul_le_ncard`, `Set.le_familyDensity_iff`,
  `Set.familyDensity_eq_zero_of_disjoint`, `Set.mem_of_singleton_mem_of_familyDensity_pos`,
  `Set.familyDensity_eq_one_iff`, `Set.familyDensity_eq_one_iff_eq_univ`.
- `Set.schnirelmannFamily`, `Set.schnirelmannFamily_def`, `Set.schnirelmannFamily_nonempty`,
  `Set.finite_nonempty_of_mem_schnirelmannFamily`, `Set.sUnion_schnirelmannFamily`,
  `Set.familyDensity_schnirelmannFamily`, `Set.familyDensity_schnirelmannFamily_insert_zero`,
  `Set.familyDensity_schnirelmannFamily_eq_zero_of_one_notMem`,
  `Set.one_mem_of_familyDensity_schnirelmannFamily_pos`.
- `Set.addWithZero_eq_univ_of_one_le_schnirelmannDensity_add`,
  `Set.le_familyDensity_schnirelmannFamily_addWithZero`, `Set.le_schnirelmannDensity_addWithZero`,
  `Set.shnirelmann_inequality_family`, `Set.shnirelmann_inequality`,
  `Set.one_sub_familyDensity_sumWithZero_le`, `Set.one_sub_familyDensity_nsmulWithZero_le`,
  `Set.one_sub_schnirelmannDensity_nsmulWithZero_le`,
  `Set.exists_nsmulWithZero_eq_univ_of_schnirelmannDensity_pos`,
  `Set.exists_nsmulWithZero_eq_univ_of_familyDensity_pos`,
  `Set.schnirelmannDensity_setOfPred_even_witness`,
  `Set.schnirelmannDensity_setOfPred_odd_witness`, `Set.nsmulWithZero_odd_eq_univ`.

## References

* Melvyn B. Nathanson, *Addition theorems in partially ordered groups*, arXiv:2409.16233 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Set

/-! ### 1. Identity-augmented product sets and sumsets -/

section MulWithOne

variable {M : Type*} [MulOneClass M]

/-- Identity-augmented product set `insert 1 A * insert 1 B`. -/
@[to_additive /-- Zero-augmented sumset `insert 0 A + insert 0 B`. -/]
def mulWithOne (A B : Set M) : Set M :=
  insert 1 A * insert 1 B

/-- Definitional unfolding of `Set.mulWithOne`. -/
@[to_additive /-- Definitional unfolding of `Set.addWithZero`. -/]
theorem mulWithOne_def (A B : Set M) : mulWithOne A B = insert 1 A * insert 1 B := rfl

/-- Membership in `Set.mulWithOne A B`. -/
@[to_additive (attr := simp, grind =) /-- Membership in `Set.addWithZero A B`. -/]
theorem mem_mulWithOne {A B : Set M} {x : M} :
    x ∈ mulWithOne A B ↔ ∃ a ∈ insert 1 A, ∃ b ∈ insert 1 B, a * b = x :=
  Set.mem_mul

/-- The identity `1` always belongs to `Set.mulWithOne A B`. -/
@[to_additive /-- Zero always belongs to `Set.addWithZero A B`. -/]
theorem one_mem_mulWithOne (A B : Set M) : (1 : M) ∈ mulWithOne A B :=
  ⟨1, Set.mem_insert 1 A, 1, Set.mem_insert 1 B, mul_one 1⟩

/-- The left factor `A` is contained in `Set.mulWithOne A B`. -/
@[to_additive /-- The left summand `A` is contained in `Set.addWithZero A B`. -/]
theorem subset_mulWithOne_left (A B : Set M) : A ⊆ mulWithOne A B := by
  intro a ha
  exact ⟨a, Set.mem_insert_of_mem 1 ha, 1, Set.mem_insert 1 B, mul_one a⟩

/-- The right factor `B` is contained in `Set.mulWithOne A B`. -/
@[to_additive /-- The right summand `B` is contained in `Set.addWithZero A B`. -/]
theorem subset_mulWithOne_right (A B : Set M) : B ⊆ mulWithOne A B := by
  intro b hb
  exact ⟨1, Set.mem_insert 1 A, b, Set.mem_insert_of_mem 1 hb, one_mul b⟩

/-- The union `A ∪ B` is contained in `Set.mulWithOne A B`. -/
@[to_additive /-- The union `A ∪ B` is contained in `Set.addWithZero A B`. -/]
theorem union_subset_mulWithOne (A B : Set M) : A ∪ B ⊆ mulWithOne A B :=
  Set.union_subset (subset_mulWithOne_left A B) (subset_mulWithOne_right A B)

/-- Monotonicity of `Set.mulWithOne` in both arguments. -/
@[to_additive /-- Monotonicity of `Set.addWithZero` in both arguments. -/]
theorem mulWithOne_mono {A A' B B' : Set M} (hA : A ⊆ A') (hB : B ⊆ B') :
    mulWithOne A B ⊆ mulWithOne A' B' :=
  Set.mul_subset_mul (Set.insert_subset_insert hA) (Set.insert_subset_insert hB)

/-- Inserting `1` into `Set.mulWithOne A B` does not change it. -/
@[to_additive /-- Inserting `0` into `Set.addWithZero A B` does not change it. -/]
theorem insert_one_mulWithOne (A B : Set M) : insert 1 (mulWithOne A B) = mulWithOne A B :=
  Set.insert_eq_of_mem (one_mem_mulWithOne A B)

/-- `Set.mulWithOne` with the empty set on the left is `insert 1 B`. -/
@[to_additive (attr := simp)
  /-- `Set.addWithZero` with the empty set on the left is `insert 0 B`. -/]
theorem mulWithOne_empty_left (B : Set M) : mulWithOne (∅ : Set M) B = insert 1 B := by
  ext x
  simp [eq_comm]

/-- `Set.mulWithOne` with the empty set on the right is `insert 1 A`. -/
@[to_additive (attr := simp)
  /-- `Set.addWithZero` with the empty set on the right is `insert 0 A`. -/]
theorem mulWithOne_empty_right (A : Set M) : mulWithOne A (∅ : Set M) = insert 1 A := by
  ext x
  simp

/-- `Set.mulWithOne` with `{1}` on the left is `insert 1 B`. -/
@[to_additive (attr := simp) /-- `Set.addWithZero` with `{0}` on the left is `insert 0 B`. -/]
theorem mulWithOne_singleton_one_left (B : Set M) : mulWithOne ({1} : Set M) B = insert 1 B := by
  rw [mulWithOne_def, Set.insert_eq_of_mem (Set.mem_singleton 1)]
  ext x
  simp

/-- `Set.mulWithOne` with `{1}` on the right is `insert 1 A`. -/
@[to_additive (attr := simp) /-- `Set.addWithZero` with `{0}` on the right is `insert 0 A`. -/]
theorem mulWithOne_singleton_one_right (A : Set M) : mulWithOne A ({1} : Set M) = insert 1 A := by
  rw [mulWithOne_def, Set.insert_eq_of_mem (Set.mem_singleton 1)]
  ext x
  simp

/-- `Set.mulWithOne` does not depend on whether `1` is in the left factor. -/
@[to_additive (attr := simp)
  /-- `Set.addWithZero` does not depend on whether `0` is in the left summand. -/]
theorem mulWithOne_insert_one_left (A B : Set M) :
    mulWithOne (insert 1 A) B = mulWithOne A B := by
  simp [mulWithOne_def]

/-- `Set.mulWithOne` does not depend on whether `1` is in the right factor. -/
@[to_additive (attr := simp)
  /-- `Set.addWithZero` does not depend on whether `0` is in the right summand. -/]
theorem mulWithOne_insert_one_right (A B : Set M) :
    mulWithOne A (insert 1 B) = mulWithOne A B := by
  simp [mulWithOne_def]

end MulWithOne

section CommMonoidWithOne

/-- Commutativity of `Set.mulWithOne` in a commutative monoid. -/
@[to_additive /-- Commutativity of `Set.addWithZero` in a commutative additive monoid. -/]
theorem mulWithOne_comm {M : Type*} [CommMonoid M] (A B : Set M) :
    mulWithOne A B = mulWithOne B A :=
  mul_comm (insert 1 A) (insert 1 B)

end CommMonoidWithOne

section MonoidWithOne

variable {M : Type*} [Monoid M]

/-- Associativity of `Set.mulWithOne` in a monoid. -/
@[to_additive /-- Associativity of `Set.addWithZero` in an additive monoid. -/]
theorem mulWithOne_assoc (A B C : Set M) :
    mulWithOne (mulWithOne A B) C = mulWithOne A (mulWithOne B C) := by
  rw [mulWithOne_def, insert_one_mulWithOne, mulWithOne_def,
    mulWithOne_def A (mulWithOne B C), insert_one_mulWithOne, mulWithOne_def, mul_assoc]

/-- Iterated identity-augmented $h$-fold product set `(insert 1 A) ^ h`. -/
@[to_additive /-- Iterated zero-augmented $h$-fold sumset `h • (insert 0 A)`. -/]
def powWithOne (A : Set M) (h : ℕ) : Set M :=
  insert 1 A ^ h

/-- Definitional unfolding of `Set.powWithOne`. -/
@[to_additive /-- Definitional unfolding of `Set.nsmulWithZero`. -/]
theorem powWithOne_def (A : Set M) (h : ℕ) : powWithOne A h = insert 1 A ^ h := rfl

/-- The `0`-fold identity-augmented power is `{1}`. -/
@[to_additive (attr := simp) /-- The `0`-fold zero-augmented multiple is `{0}`. -/]
theorem powWithOne_zero (A : Set M) : powWithOne A 0 = {1} := by
  rw [powWithOne_def, pow_zero]
  rfl

/-- The `1`-fold identity-augmented power is `insert 1 A`. -/
@[to_additive (attr := simp) nsmulWithZero_one
  /-- The `1`-fold zero-augmented multiple is `insert 0 A`. -/]
theorem powWithOne_one (A : Set M) : powWithOne A 1 = insert 1 A := by
  rw [powWithOne_def, pow_one]

/-- The `2`-fold identity-augmented power equals `Set.mulWithOne A A`. -/
@[to_additive /-- The `2`-fold zero-augmented multiple equals `Set.addWithZero A A`. -/]
theorem powWithOne_two (A : Set M) : powWithOne A 2 = mulWithOne A A := by
  rw [powWithOne_def, pow_two, mulWithOne_def]

/-- The identity `1` belongs to `Set.powWithOne A h` for every `h : ℕ`. -/
@[to_additive (attr := simp) /-- Zero belongs to `Set.nsmulWithZero A h` for every `h : ℕ`. -/]
theorem one_mem_powWithOne (A : Set M) : ∀ h : ℕ, (1 : M) ∈ powWithOne A h
  | 0 => by simp
  | h + 1 => by
    rw [powWithOne_def, pow_succ]
    exact ⟨1, one_mem_powWithOne A h, 1, Set.mem_insert 1 A, mul_one 1⟩

/-- Inserting `1` into `Set.powWithOne A h` leaves it unchanged. -/
@[to_additive /-- Inserting `0` into `Set.nsmulWithZero A h` leaves it unchanged. -/]
theorem insert_one_powWithOne (A : Set M) (h : ℕ) : insert 1 (powWithOne A h) = powWithOne A h :=
  Set.insert_eq_of_mem (one_mem_powWithOne A h)

/-- Recurrence `powWithOne A (h + 1) = mulWithOne (powWithOne A h) A`. -/
@[to_additive /-- Recurrence `nsmulWithZero A (h + 1) = addWithZero (nsmulWithZero A h) A`. -/]
theorem powWithOne_succ (A : Set M) (h : ℕ) :
    powWithOne A (h + 1) = mulWithOne (powWithOne A h) A := by
  rw [powWithOne_def, pow_succ, mulWithOne_def, ← powWithOne_def, insert_one_powWithOne]

/-- Additivity `powWithOne A (h₁ + h₂) = mulWithOne (powWithOne A h₁) (powWithOne A h₂)`. -/
@[to_additive
  /-- Additivity `nsmulWithZero A (h₁ + h₂) = addWithZero (nsmulWithZero A h₁) ...`. -/]
theorem powWithOne_add (A : Set M) (h₁ h₂ : ℕ) :
    powWithOne A (h₁ + h₂) = mulWithOne (powWithOne A h₁) (powWithOne A h₂) := by
  rw [powWithOne_def, pow_add, mulWithOne_def, ← powWithOne_def, ← powWithOne_def,
    insert_one_powWithOne, insert_one_powWithOne]

/-- For every `h ≥ 1`, `A ⊆ powWithOne A h`. -/
@[to_additive /-- For every `h ≥ 1`, `A ⊆ nsmulWithZero A h`. -/]
theorem subset_powWithOne {A : Set M} {h : ℕ} (hh : 0 < h) : A ⊆ powWithOne A h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  rw [powWithOne_succ]
  exact subset_mulWithOne_right _ _

/-- Monotonicity of `Set.powWithOne A` in the exponent. -/
@[to_additive /-- Monotonicity of `Set.nsmulWithZero A` in the multiplicity. -/]
theorem powWithOne_mono_nat (A : Set M) {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂) :
    powWithOne A h₁ ⊆ powWithOne A h₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [powWithOne_add]
  exact subset_mulWithOne_left _ _

/-- Monotonicity of `Set.powWithOne · h` in the set. -/
@[to_additive /-- Monotonicity of `Set.nsmulWithZero · h` in the set. -/]
theorem powWithOne_mono_set {A B : Set M} (hAB : A ⊆ B) : ∀ h : ℕ, powWithOne A h ⊆ powWithOne B h
  | 0 => by simp
  | h + 1 => by
    rw [powWithOne_succ, powWithOne_succ]
    exact mulWithOne_mono (powWithOne_mono_set hAB h) hAB

/-- `Set.powWithOne` does not depend on whether `1` is in `A`. -/
@[to_additive (attr := simp) /-- `Set.nsmulWithZero` does not depend on whether `0` is in `A`. -/]
theorem powWithOne_insert_one (A : Set M) (h : ℕ) :
    powWithOne (insert 1 A) h = powWithOne A h := by
  simp [powWithOne_def]

end MonoidWithOne

end Set

namespace List

section ProdWithOne

variable {M : Type*} [Monoid M]

/-- Ordered identity-augmented product `(As.map (insert 1)).prod` of a list of subsets. -/
@[to_additive /-- Ordered zero-augmented sum `(As.map (insert 0)).sum` of a list of subsets. -/]
def prodWithOne (As : List (Set M)) : Set M :=
  (As.map (insert 1)).prod

/-- Definitional unfolding of `List.prodWithOne`. -/
@[to_additive /-- Definitional unfolding of `List.sumWithZero`. -/]
theorem prodWithOne_def (As : List (Set M)) : prodWithOne As = (As.map (insert 1)).prod := rfl

/-- The empty product with one is `{1}`. -/
@[to_additive (attr := simp) /-- The empty sum with zero is `{0}`. -/]
theorem prodWithOne_nil : prodWithOne ([] : List (Set M)) = {1} := by
  rw [prodWithOne_def, map_nil, prod_nil]
  rfl

/-- Cons formula for `List.prodWithOne`. -/
@[to_additive (attr := simp) /-- Cons formula for `List.sumWithZero`. -/]
theorem prodWithOne_cons (A : Set M) (As : List (Set M)) :
    prodWithOne (A :: As) = insert 1 A * prodWithOne As := by
  rw [prodWithOne_def, map_cons, prod_cons, ← prodWithOne_def]

/-- The singleton product with one is `insert 1 A`. -/
theorem prodWithOne_singleton (A : Set M) : prodWithOne [A] = insert 1 A := by
  rw [prodWithOne_def, map_singleton, prod_singleton]

/-- Two-element product with one equals `Set.mulWithOne A B`. -/
theorem prodWithOne_two (A B : Set M) : prodWithOne [A, B] = Set.mulWithOne A B := by
  rw [prodWithOne_cons, prodWithOne_singleton, Set.mulWithOne_def]

/-- The identity `1` belongs to `List.prodWithOne As` for every list `As`. -/
@[to_additive (attr := simp) /-- Zero belongs to `List.sumWithZero As` for every list `As`. -/]
theorem one_mem_prodWithOne : ∀ As : List (Set M), (1 : M) ∈ prodWithOne As
  | [] => by simp
  | A :: As => by
    rw [prodWithOne_cons]
    exact ⟨1, Set.mem_insert 1 A, 1, one_mem_prodWithOne As, mul_one 1⟩

/-- Inserting `1` into `List.prodWithOne As` leaves it unchanged. -/
@[to_additive /-- Inserting `0` into `List.sumWithZero As` leaves it unchanged. -/]
theorem insert_one_prodWithOne (As : List (Set M)) :
    insert 1 (prodWithOne As) = prodWithOne As :=
  Set.insert_eq_of_mem (one_mem_prodWithOne As)

/-- Append formula `prodWithOne (As ++ Bs) = mulWithOne (prodWithOne As) (prodWithOne Bs)`. -/
@[to_additive
  /-- Append formula `sumWithZero (As ++ Bs) = addWithZero (sumWithZero As) (sumWithZero Bs)`. -/]
theorem prodWithOne_append (As Bs : List (Set M)) :
    prodWithOne (As ++ Bs) = Set.mulWithOne (prodWithOne As) (prodWithOne Bs) := by
  rw [prodWithOne_def, map_append, prod_append, Set.mulWithOne_def, ← prodWithOne_def,
    ← prodWithOne_def, insert_one_prodWithOne, insert_one_prodWithOne]

/-- Snoc formula `prodWithOne (As ++ [B]) = mulWithOne (prodWithOne As) B`. -/
theorem prodWithOne_concat (As : List (Set M)) (B : Set M) :
    prodWithOne (As ++ [B]) = Set.mulWithOne (prodWithOne As) B := by
  rw [prodWithOne_append, prodWithOne_singleton, Set.mulWithOne_insert_one_right]

/-- Cons formula expressed via `Set.mulWithOne`. -/
@[to_additive /-- Cons formula expressed via `Set.addWithZero`. -/]
theorem prodWithOne_cons_eq_mulWithOne (A : Set M) (As : List (Set M)) :
    prodWithOne (A :: As) = Set.mulWithOne A (prodWithOne As) := by
  rw [prodWithOne_cons, Set.mulWithOne_def, insert_one_prodWithOne]

/-- Every member of `As` is contained in `List.prodWithOne As`. -/
@[to_additive /-- Every member of `As` is contained in `List.sumWithZero As`. -/]
theorem subset_prodWithOne_of_mem {A : Set M} {As : List (Set M)} (hA : A ∈ As) :
    A ⊆ prodWithOne As := by
  induction As with
  | nil => cases hA
  | cons B Bs ih =>
    rw [prodWithOne_cons_eq_mulWithOne]
    rcases List.mem_cons.mp hA with rfl | hmem
    · exact Set.subset_mulWithOne_left A (prodWithOne Bs)
    · exact (ih hmem).trans (Set.subset_mulWithOne_right B (prodWithOne Bs))

end ProdWithOne

section SumWithZero

variable {M : Type*} [AddMonoid M]

/-- The singleton sum with zero is `insert 0 A`. -/
theorem sumWithZero_singleton (A : Set M) : sumWithZero [A] = insert 0 A := by
  rw [sumWithZero_def, map_singleton, sum_singleton]

/-- Two-element sum with zero equals `Set.addWithZero A B`. -/
theorem sumWithZero_two (A B : Set M) : sumWithZero [A, B] = Set.addWithZero A B := by
  rw [sumWithZero_cons, sumWithZero_singleton, Set.addWithZero_def]

/-- Snoc formula `sumWithZero (As ++ [B]) = addWithZero (sumWithZero As) B`. -/
theorem sumWithZero_concat (As : List (Set M)) (B : Set M) :
    sumWithZero (As ++ [B]) = Set.addWithZero (sumWithZero As) B := by
  rw [sumWithZero_append, sumWithZero_singleton, Set.addWithZero_insert_zero_right]

end SumWithZero

end List

namespace Set

/-- `Set.powWithOne A h` coincides with `List.prodWithOne (List.replicate h A)`. -/
theorem powWithOne_eq_prodWithOne {M : Type*} [Monoid M] (A : Set M) :
    ∀ h : ℕ, powWithOne A h = (List.replicate h A).prodWithOne
  | 0 => by simp
  | h + 1 => by
    rw [powWithOne_succ, List.replicate_succ', List.prodWithOne_concat,
      powWithOne_eq_prodWithOne A h]

/-- `Set.nsmulWithZero A h` coincides with `List.sumWithZero (List.replicate h A)`. -/
theorem nsmulWithZero_eq_sumWithZero {M : Type*} [AddMonoid M] (A : Set M) :
    ∀ h : ℕ, nsmulWithZero A h = (List.replicate h A).sumWithZero
  | 0 => by simp
  | h + 1 => by
    rw [nsmulWithZero_succ, List.replicate_succ', List.sumWithZero_concat,
      nsmulWithZero_eq_sumWithZero A h]

/-! ### 2. Generalized density over a family of subsets -/

section FamilyDensity

variable {X : Type*}

/-- Generalized density of `A : Set X` relative to a family `𝒥 : Set (Set X)` of subsets:
`σ_𝒥(A) = sInf ((fun J ↦ |(A ∩ J)| / |J|) '' 𝒥)`. -/
noncomputable def familyDensity (𝒥 : Set (Set X)) (A : Set X) : ℝ :=
  sInf ((fun J : Set X ↦ ((A ∩ J).ncard : ℝ) / (J.ncard : ℝ)) '' 𝒥)

/-- Definitional unfolding of `Set.familyDensity`. -/
theorem familyDensity_def (𝒥 : Set (Set X)) (A : Set X) :
    familyDensity 𝒥 A = sInf ((fun J : Set X ↦ ((A ∩ J).ncard : ℝ) / (J.ncard : ℝ)) '' 𝒥) :=
  rfl

private lemma familyDensity_image_bddBelow (𝒥 : Set (Set X)) (A : Set X) :
    BddBelow ((fun J : Set X ↦ ((A ∩ J).ncard : ℝ) / (J.ncard : ℝ)) '' 𝒥) :=
  ⟨0, by rintro _ ⟨J, _, rfl⟩; positivity⟩

/-- Generalized density is always nonnegative. -/
theorem familyDensity_nonneg (𝒥 : Set (Set X)) (A : Set X) : 0 ≤ familyDensity 𝒥 A :=
  Real.sInf_nonneg fun _ ⟨_, _, hEq⟩ ↦ hEq ▸ by positivity

/-- Each member `J ∈ 𝒥` gives an upper bound `|A ∩ J| / |J|` on `familyDensity 𝒥 A`. -/
theorem familyDensity_le_div {𝒥 : Set (Set X)} {A J : Set X} (hJ : J ∈ 𝒥) :
    familyDensity 𝒥 A ≤ ((A ∩ J).ncard : ℝ) / (J.ncard : ℝ) :=
  csInf_le (familyDensity_image_bddBelow 𝒥 A) ⟨J, hJ, rfl⟩

/-- Product form `familyDensity 𝒥 A * J.ncard ≤ (A ∩ J).ncard` for every `J ∈ 𝒥`. -/
theorem familyDensity_mul_le_ncard {𝒥 : Set (Set X)} {A J : Set X} (hJ : J ∈ 𝒥) :
    familyDensity 𝒥 A * (J.ncard : ℝ) ≤ ((A ∩ J).ncard : ℝ) := by
  by_cases hcard : J.ncard = 0
  · simp [hcard]
  · exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))).mp (familyDensity_le_div hJ)

/-- Generalized density is always at most `1`. -/
theorem familyDensity_le_one (𝒥 : Set (Set X)) (A : Set X) : familyDensity 𝒥 A ≤ 1 := by
  rcases 𝒥.eq_empty_or_nonempty with rfl | ⟨J, hJ⟩
  · simp [familyDensity_def]
  · refine (familyDensity_le_div hJ).trans ?_
    by_cases hJfin : J.Finite
    · exact div_le_one_of_le₀
        (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_right hJfin)) (by positivity)
    · simp [Set.Infinite.ncard hJfin]

/-- Generalized density of the empty family is `0`. -/
@[simp]
theorem familyDensity_empty_family (A : Set X) : familyDensity (∅ : Set (Set X)) A = 0 := by
  simp [familyDensity_def]

/-- Generalized density of the empty set is `0`. -/
@[simp]
theorem familyDensity_empty_set (𝒥 : Set (Set X)) : familyDensity 𝒥 (∅ : Set X) = 0 := by
  apply le_antisymm _ (familyDensity_nonneg 𝒥 ∅)
  rcases 𝒥.eq_empty_or_nonempty with rfl | ⟨J, hJ⟩
  · simp
  · exact (familyDensity_le_div hJ).trans_eq (by simp)

/-- Lower bound characterization of `familyDensity 𝒥 A` for nonempty families `𝒥`. -/
theorem le_familyDensity_iff {𝒥 : Set (Set X)} (hJne : 𝒥.Nonempty) {A : Set X} {x : ℝ} :
    x ≤ familyDensity 𝒥 A ↔ ∀ J ∈ 𝒥, x ≤ ((A ∩ J).ncard : ℝ) / (J.ncard : ℝ) := by
  constructor
  · intro hx J hJ
    exact hx.trans (familyDensity_le_div hJ)
  · intro hx
    refine le_csInf ?_ ?_
    · obtain ⟨J, hJ⟩ := hJne
      exact ⟨_, J, hJ, rfl⟩
    · rintro _ ⟨J, hJ, rfl⟩
      exact hx J hJ

/-- Monotonicity of `Set.familyDensity` for families of finite sets. -/
theorem familyDensity_mono {𝒥 : Set (Set X)} {A A' : Set X} (hAA' : A ⊆ A')
    (hJfin : ∀ J ∈ 𝒥, J.Finite) : familyDensity 𝒥 A ≤ familyDensity 𝒥 A' := by
  rcases 𝒥.eq_empty_or_nonempty with rfl | hJne
  · simp
  · rw [le_familyDensity_iff hJne]
    intro J hJ
    refine (familyDensity_le_div hJ).trans ?_
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left J hAA')
        ((hJfin J hJ).inter_of_right A')))
      (Nat.cast_nonneg _)

/-- Generalized density vanishes if `A` is disjoint from some `J ∈ 𝒥`. -/
theorem familyDensity_eq_zero_of_disjoint {𝒥 : Set (Set X)} {A : Set X}
    (hdisj : ∃ J ∈ 𝒥, Disjoint A J) : familyDensity 𝒥 A = 0 := by
  rcases hdisj with ⟨J, hJ, hAJ⟩
  refine le_antisymm ?_ (familyDensity_nonneg 𝒥 A)
  refine (familyDensity_le_div hJ).trans_eq ?_
  rw [hAJ.inter_eq]
  simp

/-- If `{x} ∈ 𝒥` and `0 < familyDensity 𝒥 A`, then `x ∈ A`. -/
theorem mem_of_singleton_mem_of_familyDensity_pos {𝒥 : Set (Set X)} {A : Set X} {x : X}
    (hxJ : ({x} : Set X) ∈ 𝒥) (hpos : 0 < familyDensity 𝒥 A) : x ∈ A := by
  by_contra hxA
  have hdisj : Disjoint A ({x} : Set X) := Set.disjoint_singleton_right.mpr hxA
  have hzero := familyDensity_eq_zero_of_disjoint ⟨{x}, hxJ, hdisj⟩
  linarith

/-- If `𝒥` is a nonempty family of nonempty finite subsets, then `familyDensity 𝒥 A = 1`
if and only if `⋃₀ 𝒥 ⊆ A`. -/
theorem familyDensity_eq_one_iff {𝒥 : Set (Set X)} (hJne : 𝒥.Nonempty)
    (hJ : ∀ J ∈ 𝒥, J.Finite ∧ J.Nonempty) {A : Set X} :
    familyDensity 𝒥 A = 1 ↔ ⋃₀ 𝒥 ⊆ A := by
  constructor
  · intro hOne x hx
    rw [Set.mem_sUnion] at hx
    rcases hx with ⟨J, hJmem, hxJ⟩
    have hle : (1 : ℝ) ≤ ((A ∩ J).ncard : ℝ) / (J.ncard : ℝ) :=
      hOne ▸ familyDensity_le_div hJmem
    have ⟨hJfin, hJnon⟩ := hJ J hJmem
    have hJpos : (0 : ℝ) < (J.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos hJfin).mpr hJnon)
    rw [one_le_div hJpos, Nat.cast_le] at hle
    have hsub : J ⊆ A := by
      have heq := Set.eq_of_subset_of_ncard_le Set.inter_subset_right hle hJfin
      exact heq ▸ Set.inter_subset_left
    exact hsub hxJ
  · intro hSub
    apply le_antisymm (familyDensity_le_one 𝒥 A)
    rw [le_familyDensity_iff hJne]
    intro J hJmem
    have ⟨hJfin, hJnon⟩ := hJ J hJmem
    have hJpos : (0 : ℝ) < (J.ncard : ℝ) :=
      Nat.cast_pos.mpr ((Set.ncard_pos hJfin).mpr hJnon)
    have hJA : J ⊆ A := Set.Subset.trans (Set.subset_sUnion_of_mem hJmem) hSub
    rw [Set.inter_eq_self_of_subset_right hJA, div_self hJpos.ne']

/-- If `𝒥` is a nonempty covering family of nonempty finite subsets (`⋃₀ 𝒥 = Set.univ`),
then `familyDensity 𝒥 A = 1` if and only if `A = Set.univ`. -/
theorem familyDensity_eq_one_iff_eq_univ {𝒥 : Set (Set X)} (hJne : 𝒥.Nonempty)
    (hJ : ∀ J ∈ 𝒥, J.Finite ∧ J.Nonempty) (hcov : ⋃₀ 𝒥 = Set.univ) {A : Set X} :
    familyDensity 𝒥 A = 1 ↔ A = Set.univ := by
  rw [familyDensity_eq_one_iff hJne hJ, hcov, Set.univ_subset_iff]

/-- Generalized density of `Set.univ` equals `1` for any nonempty family of nonempty finite
subsets. -/
theorem familyDensity_univ {𝒥 : Set (Set X)} (hJne : 𝒥.Nonempty)
    (hJ : ∀ J ∈ 𝒥, J.Finite ∧ J.Nonempty) : familyDensity 𝒥 Set.univ = 1 :=
  (familyDensity_eq_one_iff hJne hJ).mpr (Set.subset_univ _)

/-- Congruence for `Set.familyDensity` when `A` and `B` agree on every `J ∈ 𝒥`. -/
theorem familyDensity_congr {𝒥 : Set (Set X)} {A B : Set X}
    (h : ∀ J ∈ 𝒥, A ∩ J = B ∩ J) : familyDensity 𝒥 A = familyDensity 𝒥 B := by
  rcases 𝒥.eq_empty_or_nonempty with rfl | hJne
  · simp
  · refine le_antisymm ?_ ?_ <;> rw [le_familyDensity_iff hJne] <;> intro J hJ
    · rw [← h J hJ]
      exact familyDensity_le_div hJ
    · rw [h J hJ]
      exact familyDensity_le_div hJ

end FamilyDensity

/-! ### 3. Bridge between `familyDensity` and Mathlib's `schnirelmannDensity` -/

section SchnirelmannBridge

open Finset

/-- The family of nonempty initial intervals `{1, ..., n}` (`Set.Ioc 0 n` for `0 < n`) on `ℕ`. -/
def schnirelmannFamily : Set (Set ℕ) :=
  {J : Set ℕ | ∃ n : ℕ, 0 < n ∧ J = Set.Ioc 0 n}

/-- Definitional unfolding of `Set.schnirelmannFamily`. -/
theorem schnirelmannFamily_def :
    schnirelmannFamily = {J : Set ℕ | ∃ n : ℕ, 0 < n ∧ J = Set.Ioc 0 n} := rfl

/-- Membership in `Set.schnirelmannFamily`. -/
@[simp, grind =]
theorem mem_schnirelmannFamily {J : Set ℕ} :
    J ∈ schnirelmannFamily ↔ ∃ n : ℕ, 0 < n ∧ J = Set.Ioc 0 n := Iff.rfl

/-- `Set.Ioc 0 n` belongs to `Set.schnirelmannFamily` whenever `0 < n`. -/
theorem Ioc_mem_schnirelmannFamily {n : ℕ} (hn : 0 < n) :
    Set.Ioc 0 n ∈ schnirelmannFamily :=
  ⟨n, hn, rfl⟩

/-- `Set.schnirelmannFamily` is nonempty (contains `{1}`). -/
theorem schnirelmannFamily_nonempty : schnirelmannFamily.Nonempty :=
  ⟨Set.Ioc 0 1, Ioc_mem_schnirelmannFamily Nat.one_pos⟩

/-- Every member of `Set.schnirelmannFamily` is finite and nonempty. -/
theorem finite_nonempty_of_mem_schnirelmannFamily {J : Set ℕ} (hJ : J ∈ schnirelmannFamily) :
    J.Finite ∧ J.Nonempty := by
  rcases hJ with ⟨n, hn, rfl⟩
  exact ⟨Set.finite_Ioc 0 n, ⟨1, Set.mem_Ioc.mpr ⟨Nat.one_pos, hn⟩⟩⟩

/-- The union of `Set.schnirelmannFamily` is the set of positive natural numbers. -/
@[simp]
theorem sUnion_schnirelmannFamily : ⋃₀ schnirelmannFamily = Set.Ioi (0 : ℕ) := by
  ext n
  simp only [Set.mem_sUnion, mem_schnirelmannFamily, Set.mem_Ioi]
  constructor
  · rintro ⟨J, ⟨m, _, rfl⟩, hn⟩
    exact (Set.mem_Ioc.mp hn).1
  · intro hn
    exact ⟨Set.Ioc 0 n, ⟨n, hn, rfl⟩, Set.mem_Ioc.mpr ⟨hn, le_rfl⟩⟩

private lemma ncard_Ioc_zero (n : ℕ) : (Set.Ioc 0 n).ncard = n := by
  rw [← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]

private lemma ncard_inter_Ioc_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    (A ∩ Set.Ioc 0 n).ncard = #{a ∈ Finset.Ioc 0 n | a ∈ A} := by
  rw [← Set.ncard_coe_finset {a ∈ Finset.Ioc 0 n | a ∈ A}]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Ioc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨hxA, h0, hn⟩ ↦ ⟨⟨h0, hn⟩, hxA⟩, fun ⟨⟨h0, hn⟩, hxA⟩ ↦ ⟨hxA, h0, hn⟩⟩

/-- `Set.familyDensity schnirelmannFamily A` agrees with `schnirelmannDensity A`. -/
@[simp]
theorem familyDensity_schnirelmannFamily (A : Set ℕ) [DecidablePred (· ∈ A)] :
    familyDensity schnirelmannFamily A = schnirelmannDensity A := by
  classical
  have hbdd : BddBelow (Set.range fun n : {n : ℕ // 0 < n} ↦
      (#{a ∈ Finset.Ioc 0 n.val | a ∈ A} : ℝ) / n.val) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; positivity⟩
  apply le_antisymm
  · rw [schnirelmannDensity]
    refine le_ciInf fun ⟨n, hn⟩ ↦ ?_
    have hdiv := familyDensity_le_div (A := A) (Ioc_mem_schnirelmannFamily hn)
    rwa [ncard_inter_Ioc_eq_card_filter, ncard_Ioc_zero] at hdiv
  · rw [le_familyDensity_iff schnirelmannFamily_nonempty]
    rintro J ⟨n, hn, rfl⟩
    rw [ncard_inter_Ioc_eq_card_filter, ncard_Ioc_zero]
    exact ciInf_le hbdd ⟨n, hn⟩

/-- `Set.familyDensity schnirelmannFamily` is unaffected by inserting `0`. -/
@[simp]
theorem familyDensity_schnirelmannFamily_insert_zero (A : Set ℕ) :
    familyDensity schnirelmannFamily (insert 0 A) = familyDensity schnirelmannFamily A := by
  apply familyDensity_congr
  rintro J ⟨n, _, rfl⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_Ioc]
  aesop

/-- If `1 ∉ A`, then `familyDensity schnirelmannFamily A = 0`. -/
theorem familyDensity_schnirelmannFamily_eq_zero_of_one_notMem {A : Set ℕ} (h1 : 1 ∉ A) :
    familyDensity schnirelmannFamily A = 0 := by
  classical
  simpa [familyDensity_schnirelmannFamily] using schnirelmannDensity_eq_zero_of_one_notMem h1

/-- If `0 < familyDensity schnirelmannFamily A`, then `1 ∈ A`. -/
theorem one_mem_of_familyDensity_schnirelmannFamily_pos {A : Set ℕ}
    (hpos : 0 < familyDensity schnirelmannFamily A) : 1 ∈ A := by
  by_contra h1
  rw [familyDensity_schnirelmannFamily_eq_zero_of_one_notMem h1] at hpos
  exact lt_irrefl 0 hpos

/-- `addWithZero A B` covers `ℕ` whenever `1 ≤ schnirelmannDensity A + schnirelmannDensity B`. -/
theorem addWithZero_eq_univ_of_one_le_schnirelmannDensity_add (A B : Set ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (h : 1 ≤ schnirelmannDensity A + schnirelmannDensity B) :
    addWithZero A B = Set.univ := by
  classical
  rw [addWithZero_def]
  apply add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity
    (Set.mem_insert 0 A) (Set.mem_insert 0 B)
  simpa using h

end SchnirelmannBridge

/-! ### 4. Mann's addition theorem via Dyson's e-transform -/

section MannTheorem

open Finset

private noncomputable def natCount (S : Finset ℕ) (k : ℕ) : ℕ :=
  (S ∩ Finset.Ioc 0 k).card

private lemma countIoc_cast_eq (S : Finset ℕ) (k : ℕ) :
    #{x ∈ S.image (Nat.cast : ℕ → ℤ) | (1 : ℤ) ≤ x ∧ x ≤ (k : ℤ)} = natCount S k := by
  rw [natCount]
  refine Finset.card_bij (fun x _ ↦ x.toNat) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_inter, Finset.mem_Ioc] at hx ⊢
    rcases hx with ⟨⟨a, ha, rfl⟩, h1, hk⟩
    exact ⟨ha, Int.ofNat_lt.mp h1, Int.ofNat_le.mp hk⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_filter, Finset.mem_image] at hx hy
    rcases hx with ⟨⟨a, _, rfl⟩, _⟩
    rcases hy with ⟨⟨b, _, rfl⟩, _⟩
    simpa using hxy
  · intro a ha
    simp only [Finset.mem_inter, Finset.mem_Ioc] at ha
    refine ⟨(a : ℤ), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨a, ha.1, rfl⟩, Int.ofNat_le.mpr ha.2.1, Int.ofNat_le.mpr ha.2.2⟩

private lemma natCount_zero (S : Finset ℕ) : natCount S 0 = 0 := by
  simp [natCount]

private lemma natCount_mono (S : Finset ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    natCount S k₁ ≤ natCount S k₂ :=
  Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl (Finset.Ioc_subset_Ioc_right hk))

private lemma natCount_union_add_inter (S T : Finset ℕ) (k : ℕ) :
    natCount (S ∪ T) k + natCount (S ∩ T) k = natCount S k + natCount T k := by
  rw [natCount, natCount, natCount, natCount, Finset.union_inter_distrib_right,
    Finset.inter_inter_distrib_right]
  exact Finset.card_union_add_card_inter _ _

private lemma natCount_succ_of_mem {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) (hkpos : 0 < k) :
    natCount S k = natCount S (k - 1) + 1 := by
  have hdisj : Disjoint (S ∩ Finset.Ioc 0 (k - 1)) {k} := by
    simp only [Finset.disjoint_singleton_right, Finset.mem_inter, Finset.mem_Ioc, not_and]
    intro _ hle
    omega
  have heq : S ∩ Finset.Ioc 0 k = insert k (S ∩ Finset.Ioc 0 (k - 1)) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Ioc, Finset.mem_insert]
    constructor
    · rintro ⟨hxS, hx0, hxk⟩
      rcases eq_or_lt_of_le hxk with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨hxS, hx0, Nat.le_sub_one_of_lt hlt⟩
    · rintro (rfl | ⟨hxS, hx0, hxk⟩)
      · exact ⟨hk, hkpos, le_rfl⟩
      · exact ⟨hxS, hx0, hxk.trans (Nat.sub_le k 1)⟩
  rw [natCount, heq, Finset.card_insert_of_notMem (Finset.disjoint_singleton_right.mp hdisj),
    natCount]

private lemma card_sdiff_Ioc_eq (S : Finset ℕ) (k : ℕ) :
    (Finset.Ioc 0 k \ S).card + natCount S k = k := by
  rw [natCount, Finset.inter_comm, Finset.card_sdiff_add_card_inter]
  simp [Nat.card_Ioc]

private lemma natCount_dyson_e_transform {A B : Finset ℕ} {e : ℕ} (he : e ∈ A) (hepos : 0 < e)
    (k : ℕ) :
    let A' : Finset ℕ := A ∪ B.image (e + ·)
    let B' : Finset ℕ := B.filter (fun b ↦ e + b ∈ A)
    natCount A' k + natCount B' (k - e) = natCount A k + natCount B (k - e) := by
  classical
  intro A' B'
  let AZ : Finset ℤ := A.image Nat.cast
  let BZ : Finset ℤ := B.image Nat.cast
  let Tr := Finset.addDysonETransform (e : ℤ) (AZ, BZ)
  have hTr1eq : A'.image (Nat.cast : ℕ → ℤ) = Tr.1 := by
    ext x
    simp only [A', Tr, AZ, BZ, Finset.addDysonETransform_fst, Finset.mem_image,
      Finset.mem_union, Finset.mem_vadd_finset]
    constructor
    · rintro ⟨a, ha | ⟨b, hb, rfl⟩, rfl⟩
      · exact Or.inl ⟨a, ha, rfl⟩
      · refine Or.inr ⟨(b : ℤ), ⟨b, hb, rfl⟩, ?_⟩
        rw [vadd_eq_add, Nat.cast_add]
    · rintro (⟨a, ha, rfl⟩ | ⟨y, ⟨b, hb, rfl⟩, rfl⟩)
      · exact ⟨a, Or.inl ha, rfl⟩
      · refine ⟨e + b, Or.inr ⟨b, hb, rfl⟩, ?_⟩
        rw [vadd_eq_add, Nat.cast_add]
  have hTr2eq : B'.image (Nat.cast : ℕ → ℤ) = Tr.2 := by
    ext x
    simp only [B', Tr, AZ, BZ, Finset.addDysonETransform_snd, Finset.mem_image,
      Finset.mem_filter, Finset.mem_inter, Finset.mem_vadd_finset]
    constructor
    · rintro ⟨b, ⟨hb, hab⟩, rfl⟩
      refine ⟨⟨b, hb, rfl⟩, (e + b : ℤ), ⟨e + b, hab, ?_⟩, ?_⟩
      · rw [Nat.cast_add]
      · rw [vadd_eq_add]
        ring
    · rintro ⟨⟨b, hb, rfl⟩, y, ⟨a, ha, rfl⟩, hy⟩
      rw [vadd_eq_add] at hy
      have hab : e + b = a := by
        exact_mod_cast (by linarith : (e : ℤ) + (b : ℤ) = a)
      exact ⟨b, ⟨hb, hab ▸ ha⟩, rfl⟩
  rw [← countIoc_cast_eq A' k, ← countIoc_cast_eq B' (k - e),
    ← countIoc_cast_eq A k, ← countIoc_cast_eq B (k - e), hTr1eq, hTr2eq]
  have hTr1 : {x ∈ Tr.1 | (1 : ℤ) ≤ x ∧ x ≤ (k : ℤ)} =
      {x ∈ AZ | (1 : ℤ) ≤ x ∧ x ≤ (k : ℤ)} ∪
        ((e : ℤ) +ᵥ {y ∈ BZ | (1 : ℤ) ≤ y ∧ y ≤ ((k - e : ℕ) : ℤ)}) := by
    ext x
    simp only [Tr, Finset.addDysonETransform_fst, Finset.mem_filter, Finset.mem_union,
      Finset.mem_vadd_finset]
    constructor
    · rintro ⟨hx | ⟨y, hy, rfl⟩, h1, hm⟩
      · exact Or.inl ⟨hx, h1, hm⟩
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
        rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · simp only [Nat.cast_zero, vadd_eq_add, add_zero] at hm ⊢
          exact Or.inl ⟨Finset.mem_image_of_mem _ he, Int.ofNat_le.mpr hepos, hm⟩
        · refine Or.inr ⟨(b : ℤ), ⟨hy, Int.ofNat_le.mpr hbpos, ?_⟩, rfl⟩
          rw [vadd_eq_add] at hm
          have hleb : e + b ≤ k := Int.ofNat_le.mp (by omega)
          exact Int.ofNat_le.mpr (Nat.le_sub_of_add_le' hleb)
    · rintro (⟨hx, h1, hm⟩ | ⟨y, ⟨hy, h1y, hmy⟩, rfl⟩)
      · exact ⟨Or.inl hx, h1, hm⟩
      · refine ⟨Or.inr ⟨y, hy, rfl⟩, ?_, ?_⟩
        · rw [vadd_eq_add]
          linarith
        · rw [vadd_eq_add]
          have hke : e ≤ k := by
            by_cases hle : e ≤ k
            · exact hle
            · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle)] at hmy
              omega
          have hyz : y ≤ ((k - e : ℕ) : ℤ) := hmy
          omega
  have hTr2 : (e : ℤ) +ᵥ {y ∈ Tr.2 | (1 : ℤ) ≤ y ∧ y ≤ ((k - e : ℕ) : ℤ)} =
      {x ∈ AZ | (1 : ℤ) ≤ x ∧ x ≤ (k : ℤ)} ∩
        ((e : ℤ) +ᵥ {y ∈ BZ | (1 : ℤ) ≤ y ∧ y ≤ ((k - e : ℕ) : ℤ)}) := by
    ext x
    simp only [Tr, Finset.addDysonETransform_snd, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_vadd_finset]
    constructor
    · rintro ⟨y, ⟨⟨hyB, hyA⟩, hy1, hym⟩, rfl⟩
      rw [vadd_eq_add]
      obtain ⟨a, ha, haeq⟩ := hyA
      have hxa : (e : ℤ) + y = a := by
        rw [vadd_eq_add] at haeq
        linarith
      refine ⟨⟨hxa ▸ ha, by linarith, ?_⟩, ⟨y, ⟨hyB, hy1, hym⟩, rfl⟩⟩
      have hek : e ≤ k := by
        by_cases hle : e ≤ k
        · exact hle
        · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle)] at hym
          omega
      omega
    · rintro ⟨⟨hxA, _, _⟩, y, ⟨hyB, hy1, hym⟩, rfl⟩
      refine ⟨y, ⟨⟨hyB, (e : ℤ) + y, hxA, ?_⟩, hy1, hym⟩, rfl⟩
      rw [vadd_eq_add]
      ring
  have hU := Finset.card_union_add_card_inter
    {x ∈ AZ | (1 : ℤ) ≤ x ∧ x ≤ (k : ℤ)}
    ((e : ℤ) +ᵥ {y ∈ BZ | (1 : ℤ) ≤ y ∧ y ≤ ((k - e : ℕ) : ℤ)})
  rw [← hTr1, ← hTr2, Finset.card_vadd_finset, Finset.card_vadd_finset] at hU
  exact hU

private lemma finset_Ioc_sdiff_split {k m : ℕ} (hm : m ≤ k) (A : Finset ℕ) :
    Finset.Ioc 0 k \ A = (Finset.Ioc 0 m \ A) ∪ (Finset.Ioc m k \ A) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_Ioc, Finset.mem_union]
  rcases le_or_gt x m with hx | hx
  · exact ⟨fun ⟨⟨h0, _⟩, ha⟩ ↦ Or.inl ⟨⟨h0, hx⟩, ha⟩,
      fun h ↦ h.elim (fun ⟨⟨h0, hxm⟩, ha⟩ ↦ ⟨⟨h0, hxm.trans hm⟩, ha⟩)
        (fun ⟨⟨hmx, _⟩, _⟩ ↦ absurd hmx (not_lt.mpr hx))⟩
  · exact ⟨fun ⟨⟨_, hxk⟩, ha⟩ ↦ Or.inr ⟨⟨hx, hxk⟩, ha⟩,
      fun h ↦ h.elim (fun ⟨⟨_, hxm⟩, _⟩ ↦ absurd hxm (not_le.mpr hx))
        (fun ⟨⟨hmx, hxk⟩, ha⟩ ↦ ⟨⟨(Nat.zero_le _).trans_lt hmx, hxk⟩, ha⟩)⟩

private lemma nat_closure_gap_step {A B : Finset ℕ} {e n : ℕ} (hBsub : B ⊆ A)
    (hclosed : ∀ a ∈ A, a < e → ∀ b ∈ B, a + b ∈ A)
    {θ : ℝ} (hθ1 : θ ≤ 1)
    (hbound : ∀ m : ℕ, 1 ≤ m → m ≤ n → θ * m ≤ (natCount A m : ℝ) + natCount B m)
    (hbne : ∃ b ∈ B, 0 < b ∧ b ≤ n) :
    ∀ k : ℕ, k ≤ n → k < e → ((Finset.Ioc 0 k \ A).card : ℝ) ≤ (1 - θ) * k := by
  classical
  rcases hbne with ⟨b0, hb0B, hb0pos, hb0n⟩
  have hbmin_nonempty : (B.filter (fun x ↦ 0 < x)).Nonempty :=
    ⟨b0, Finset.mem_filter.mpr ⟨hb0B, hb0pos⟩⟩
  let b1 : ℕ := (B.filter (fun x ↦ 0 < x)).min' hbmin_nonempty
  have hb1mem := Finset.min'_mem _ hbmin_nonempty
  have hb1B : b1 ∈ B := (Finset.mem_filter.mp hb1mem).1
  have hb1pos : 0 < b1 := (Finset.mem_filter.mp hb1mem).2
  have hb1A : b1 ∈ A := hBsub hb1B
  have hb1_le_n : b1 ≤ n :=
    (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hb0B, hb0pos⟩)).trans hb0n
  have hB_lt_b1_zero : ∀ m : ℕ, m < b1 → natCount B m = 0 := by
    intro m hm
    rw [natCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_Ioc] at hx
    have hle : b1 ≤ x := Finset.min'_le (B.filter (fun y ↦ 0 < y)) x
      (Finset.mem_filter.mpr ⟨hx.1, hx.2.1⟩)
    omega
  have hb1_gap_bound : ((Finset.Ioc 0 b1 \ A).card : ℝ) ≤ (1 - θ) * b1 := by
    have hA_b1_ge : θ * b1 ≤ natCount A b1 := by
      rw [natCount_succ_of_mem hb1A hb1pos, Nat.cast_add, Nat.cast_one]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb1pos) with hb1_eq | hb1_gt
      · rw [← hb1_eq]
        simp only [Nat.sub_self, natCount_zero, Nat.cast_zero, zero_add, Nat.cast_one, mul_one]
        exact hθ1
      · have hm1 : 1 ≤ b1 - 1 := Nat.le_sub_one_of_lt hb1_gt
        have hbd := hbound (b1 - 1) hm1 (Nat.le_trans (Nat.sub_le b1 1) hb1_le_n)
        rw [hB_lt_b1_zero (b1 - 1) (Nat.sub_lt hb1pos Nat.one_pos), Nat.cast_zero, add_zero]
          at hbd
        have hcast : ((b1 - 1 : ℕ) : ℝ) = (b1 : ℝ) - 1 := by
          rw [Nat.cast_sub hb1pos, Nat.cast_one]
        rw [hcast] at hbd
        nlinarith
    have hsum := congrArg (Nat.cast (R := ℝ)) (card_sdiff_Ioc_eq A b1)
    rw [Nat.cast_add] at hsum
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkn hke
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
    · simp
    · by_cases hkb : k < b1
      · have hbd := hbound k hkpos hkn
        rw [hB_lt_b1_zero k hkb, Nat.cast_zero, add_zero] at hbd
        have hsum := congrArg (Nat.cast (R := ℝ)) (card_sdiff_Ioc_eq A k)
        rw [Nat.cast_add] at hsum
        linarith
      · have hkb1 : b1 ≤ k := Nat.le_of_not_gt hkb
        have hsplit := finset_Ioc_sdiff_split (Nat.sub_le k b1) A
        have hih := ih (k - b1) (Nat.sub_lt hkpos hb1pos)
          (Nat.le_trans (Nat.sub_le k b1) hkn) (lt_of_le_of_lt (Nat.sub_le k b1) hke)
        have hinj : (Finset.Ioc (k - b1) k \ A).card ≤ (Finset.Ioc 0 b1 \ A).card := by
          refine Finset.card_le_card_of_injOn (fun y ↦ (y - 1) % b1 + 1) ?_ ?_
          · intro y hy
            simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ioc] at hy ⊢
            rcases hy with ⟨⟨hy1, hy2⟩, hyA⟩
            refine ⟨⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt _ hb1pos)⟩, ?_⟩
            intro hrA
            have hy_pos : 0 < y := (Nat.zero_le _).trans_lt hy1
            let r : ℕ := (y - 1) % b1 + 1
            let q : ℕ := (y - 1) / b1
            have hy_eq : r + q * b1 = y := by
              have hdiv := Nat.div_add_mod (y - 1) b1
              dsimp [r, q]
              linarith [Nat.sub_add_cancel hy_pos, mul_comm q b1]
            have hreach : ∀ t : ℕ, t ≤ q → r + t * b1 ∈ A := by
              intro t
              induction t with
              | zero =>
                intro _
                simpa using hrA
              | succ t iht =>
                intro htq
                have hmem := iht (Nat.le_of_succ_le htq)
                have hlt_y : r + t * b1 < y := by
                  have hmod : (y - 1) % b1 + 1 ≤ b1 := Nat.succ_le_of_lt (Nat.mod_lt _ hb1pos)
                  have hmul : (t + 1) * b1 ≤ q * b1 := Nat.mul_le_mul_right b1 htq
                  have hadd : r + t * b1 ≤ q * b1 := by
                    dsimp [r]
                    linarith [show (t + 1) * b1 = b1 + t * b1 from by ring]
                  have hqle : q * b1 ≤ y - 1 := by
                    have hdiv := Nat.div_add_mod (y - 1) b1
                    dsimp [q]
                    linarith [Nat.zero_le ((y - 1) % b1), mul_comm b1 q]
                  have hlt1 : y - 1 < y := Nat.sub_lt hy_pos Nat.one_pos
                  exact (hadd.trans hqle).trans_lt hlt1
                have hlt_e : r + t * b1 < e := lt_trans hlt_y (lt_of_le_of_lt hy2 hke)
                have hstep := hclosed (r + t * b1) hmem hlt_e b1 hb1B
                rwa [Nat.succ_mul, ← add_assoc]
            exact hyA (hy_eq ▸ hreach q le_rfl)
          · intro y₁ hy₁ y₂ hy₂ heq
            simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ioc] at hy₁ hy₂
            have hy₁_pos : 0 < y₁ := (Nat.zero_le _).trans_lt hy₁.1.1
            have hy₂_pos : 0 < y₂ := (Nat.zero_le _).trans_lt hy₂.1.1
            have hmod : (y₁ - 1) % b1 = (y₂ - 1) % b1 := Nat.succ.inj heq
            have hdiv1 := Nat.div_add_mod (y₁ - 1) b1
            have hdiv2 := Nat.div_add_mod (y₂ - 1) b1
            have h1_low : k < y₁ + b1 := (Nat.sub_lt_iff_lt_add hkb1).mp hy₁.1.1
            have h2_low : k < y₂ + b1 := (Nat.sub_lt_iff_lt_add hkb1).mp hy₂.1.1
            have hq_eq : (y₁ - 1) / b1 = (y₂ - 1) / b1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have hstep : b1 * ((y₁ - 1) / b1 + 1) ≤ b1 * ((y₂ - 1) / b1) :=
                  Nat.mul_le_mul_left b1 hlt
                linarith [Nat.mul_add b1 ((y₁ - 1) / b1) 1,
                  Nat.sub_add_cancel hy₁_pos, Nat.sub_add_cancel hy₂_pos, hy₁.1.2]
              · have hstep : b1 * ((y₂ - 1) / b1 + 1) ≤ b1 * ((y₁ - 1) / b1) :=
                  Nat.mul_le_mul_left b1 hgt
                linarith [Nat.mul_add b1 ((y₂ - 1) / b1) 1,
                  Nat.sub_add_cancel hy₁_pos, Nat.sub_add_cancel hy₂_pos, hy₂.1.2]
            rw [← Nat.sub_add_cancel hy₁_pos, ← Nat.sub_add_cancel hy₂_pos,
              ← hdiv1, ← hdiv2, hq_eq, hmod]
        have hcard_le : (Finset.Ioc 0 k \ A).card ≤
            (Finset.Ioc 0 (k - b1) \ A).card + (Finset.Ioc (k - b1) k \ A).card := by
          rw [hsplit]
          exact Finset.card_union_le _ _
        have hreal : ((Finset.Ioc 0 k \ A).card : ℝ) ≤
            ((Finset.Ioc 0 (k - b1) \ A).card : ℝ) + ((Finset.Ioc 0 b1 \ A).card : ℝ) := by
          have : (Finset.Ioc 0 k \ A).card ≤
              (Finset.Ioc 0 (k - b1) \ A).card + (Finset.Ioc 0 b1 \ A).card :=
            hcard_le.trans (Nat.add_le_add_left hinj _)
          exact_mod_cast this
        have hcast : ((k - b1 : ℕ) : ℝ) = (k : ℝ) - b1 := Nat.cast_sub hkb1
        rw [hcast] at hih
        linarith

private lemma nat_dyson_step_ineq {A B : Finset ℕ} {e n : ℕ} (hBsub : B ⊆ A)
    (hclosed : ∀ a ∈ A, a < e → ∀ b ∈ B, a + b ∈ A)
    {θ : ℝ} (hθ1 : θ ≤ 1)
    (hbound : ∀ m : ℕ, 1 ≤ m → m ≤ n → θ * m ≤ (natCount A m : ℝ) + natCount B m)
    (hbne : ∃ b ∈ B, 0 < b ∧ b ≤ n) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → θ * k ≤ (natCount A k : ℝ) + natCount B (k - e) := by
  classical
  have hgap := nat_closure_gap_step hBsub hclosed hθ1 hbound hbne
  intro k hk1 hkn
  by_cases hke : k < e
  · have hsum := congrArg (Nat.cast (R := ℝ)) (card_sdiff_Ioc_eq A k)
    rw [Nat.cast_add] at hsum
    have hA_ge : θ * k ≤ natCount A k := by
      have hk_gap := hgap k hkn hke
      linarith
    have hB0 : natCount B (k - e) = 0 := by
      rw [Nat.sub_eq_zero_of_le hke.le, natCount_zero]
    rw [hB0, Nat.cast_zero, add_zero]
    exact hA_ge
  · have hek : e ≤ k := Nat.le_of_not_gt hke
    by_cases hB_empty : (B ∩ Finset.Ioc (k - e) k) = ∅
    · have hBeq : natCount B (k - e) = natCount B k := by
        simp only [natCount]
        congr 1
        ext x
        simp only [Finset.mem_inter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hxB, hx0, hxk⟩
          exact ⟨hxB, hx0, hxk.trans (Nat.sub_le k e)⟩
        · rintro ⟨hxB, hx0, hxk⟩
          refine ⟨hxB, hx0, ?_⟩
          by_contra hxgt
          have hmem : x ∈ B ∩ Finset.Ioc (k - e) k :=
            Finset.mem_inter.mpr ⟨hxB, Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hxgt, hxk⟩⟩
          rw [hB_empty] at hmem
          exact Finset.notMem_empty x hmem
      rw [hBeq]
      exact hbound k hk1 hkn
    · have hB_nonempty : (B ∩ Finset.Ioc (k - e) k).Nonempty :=
        Finset.ne_empty_iff_nonempty.mp hB_empty
      let b : ℕ := (B ∩ Finset.Ioc (k - e) k).min' hB_nonempty
      have hbmem := Finset.min'_mem _ hB_nonempty
      have hbB : b ∈ B := (Finset.mem_inter.mp hbmem).1
      have hbioc := Finset.mem_Ioc.mp (Finset.mem_inter.mp hbmem).2
      have hb_gt : k - e < b := hbioc.1
      have hb_le : b ≤ k := hbioc.2
      have hbpos : 0 < b := lt_of_le_of_lt (Nat.zero_le (k - e)) hb_gt
      have hB_mono : natCount B (b - 1) ≤ natCount B (k - e) := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_inter, Finset.mem_Ioc] at hx ⊢
        refine ⟨hx.1, hx.2.1, ?_⟩
        by_contra hlt
        have hle_b : b ≤ x := Finset.min'_le (B ∩ Finset.Ioc (k - e) k) x
          (Finset.mem_inter.mpr ⟨hx.1, Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge hlt,
            (hx.2.2.trans (Nat.sub_le b 1)).trans hb_le⟩⟩)
        have hlt_x : x < b := hx.2.2.trans_lt (Nat.sub_lt hbpos Nat.one_pos)
        exact absurd hle_b (not_le.mpr hlt_x)
      have hkb_lt_e : k - b < e :=
        (Nat.sub_lt_iff_lt_add hb_le).mpr (by
          rw [add_comm]
          exact (Nat.sub_lt_iff_lt_add hek).mp hb_gt)
      have hsplit := finset_Ioc_sdiff_split ((Nat.sub_le b 1).trans hb_le) A
      have hinj : (Finset.Ioc (b - 1) k \ A).card ≤ (Finset.Ioc 0 (k - b) \ A).card := by
        refine Finset.card_le_card_of_injOn (fun y ↦ y - b) ?_ ?_
        · intro y hy
          simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ioc] at hy ⊢
          rcases hy with ⟨⟨hy1, hy2⟩, hyA⟩
          have hby : b ≤ y := by
            rw [← Nat.sub_add_cancel hbpos]
            exact Nat.succ_le_of_lt hy1
          have hne_b : y ≠ b := fun heq ↦ hyA (heq ▸ hBsub hbB)
          have hy_gt_b : b < y := lt_of_le_of_ne hby hne_b.symm
          refine ⟨⟨Nat.sub_pos_of_lt hy_gt_b, Nat.sub_le_sub_right hy2 b⟩, ?_⟩
          intro hybA
          have hyb_lt_e : y - b < e := lt_of_le_of_lt (Nat.sub_le_sub_right hy2 b) hkb_lt_e
          have hsumA := hclosed (y - b) hybA hyb_lt_e b hbB
          rw [Nat.sub_add_cancel hby] at hsumA
          exact hyA hsumA
        · intro y₁ hy₁ y₂ hy₂ heq
          simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Ioc] at hy₁ hy₂
          have hby₁ : b ≤ y₁ := by
            rw [← Nat.sub_add_cancel hbpos]
            exact Nat.succ_le_of_lt hy₁.1.1
          have hby₂ : b ≤ y₂ := by
            rw [← Nat.sub_add_cancel hbpos]
            exact Nat.succ_le_of_lt hy₂.1.1
          dsimp only at heq
          calc y₁ = y₁ - b + b := (Nat.sub_add_cancel hby₁).symm
            _ = y₂ - b + b := by rw [heq]
            _ = y₂ := Nat.sub_add_cancel hby₂
      have hlow_gap : ((Finset.Ioc 0 (b - 1) \ A).card : ℝ) ≤
          (1 - θ) * ((b - 1 : ℕ) : ℝ) + natCount B (b - 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hbpos) with hb_eq | hb_gt1
        · rw [← hb_eq]
          simp [natCount_zero]
        · have hbd := hbound (b - 1) (Nat.le_sub_one_of_lt hb_gt1)
            (Nat.le_trans (Nat.sub_le b 1) (hb_le.trans hkn))
          have hsum := congrArg (Nat.cast (R := ℝ)) (card_sdiff_Ioc_eq A (b - 1))
          rw [Nat.cast_add] at hsum
          linarith
      have hhi_gap : ((Finset.Ioc (b - 1) k \ A).card : ℝ) ≤ (1 - θ) * ((k - b : ℕ) : ℝ) :=
        (Nat.cast_le.mpr hinj).trans (hgap (k - b) ((Nat.sub_le k b).trans hkn) hkb_lt_e)
      have htot_gap : ((Finset.Ioc 0 k \ A).card : ℝ) ≤ (1 - θ) * k + natCount B (k - e) := by
        have hle1 : (Finset.Ioc 0 k \ A).card ≤
            (Finset.Ioc 0 (b - 1) \ A).card + (Finset.Ioc (b - 1) k \ A).card := by
          rw [hsplit]
          exact Finset.card_union_le _ _
        have hle2 : ((Finset.Ioc 0 k \ A).card : ℝ) ≤
            ((Finset.Ioc 0 (b - 1) \ A).card : ℝ) + ((Finset.Ioc (b - 1) k \ A).card : ℝ) := by
          exact_mod_cast hle1
        have hB_real : (natCount B (b - 1) : ℝ) ≤ natCount B (k - e) :=
          Nat.cast_le.mpr hB_mono
        have hcast_b : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
          rw [Nat.cast_sub hbpos, Nat.cast_one]
        have hcast_kb : ((k - b : ℕ) : ℝ) = (k : ℝ) - b := Nat.cast_sub hb_le
        rw [hcast_b] at hlow_gap
        rw [hcast_kb] at hhi_gap
        nlinarith
      have hsum := congrArg (Nat.cast (R := ℝ)) (card_sdiff_Ioc_eq A k)
      rw [Nat.cast_add] at hsum
      linarith

private lemma mann_dyson_aux (n : ℕ) {θ : ℝ} (hθ1 : θ ≤ 1) :
    ∀ (m : ℕ) (A B : Finset ℕ),
      B.card ≤ m → 0 ∈ A → 0 ∈ B → B ⊆ A → B ⊆ Finset.Icc 0 n →
      (∀ k : ℕ, 1 ≤ k → k ≤ n → θ * k ≤ (natCount A k : ℝ) + natCount B k) →
      θ * n ≤ (natCount (A + B) n : ℝ) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B hBm hA0 hB0 hBsub hBicc hbound
    by_cases hBonly : ∀ b ∈ B, b = 0
    · have hsub : A ⊆ A + B := by
        intro a ha
        exact Finset.mem_add.mpr ⟨a, ha, 0, hB0, add_zero a⟩
      have hBn : natCount B n = 0 := by
        rw [natCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro b hb
        simp only [Finset.mem_inter, Finset.mem_Ioc] at hb
        have hb0 : b = 0 := hBonly b hb.1
        omega
      have hn0 : ∀ hk : 1 ≤ n, θ * n ≤ natCount A n := by
        intro hn1
        have hbd := hbound n hn1 le_rfl
        rwa [hBn, Nat.cast_zero, add_zero] at hbd
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp [natCount_zero]
      · have hAn_le : natCount A n ≤ natCount (A + B) n :=
          Finset.card_le_card (Finset.inter_subset_inter hsub Finset.Subset.rfl)
        exact (hn0 hnpos).trans (Nat.cast_le.mpr hAn_le)
    · push Not at hBonly
      rcases hBonly with ⟨b0, hb0B, hb0ne⟩
      have hb0pos : 0 < b0 := Nat.pos_of_ne_zero hb0ne
      have hb0n : b0 ≤ n := (Finset.mem_Icc.mp (hBicc hb0B)).2
      let cands : Finset ℕ := A.filter (fun a ↦ ∃ b ∈ B, a + b ∉ A)
      have hcands : cands.Nonempty := by
        let aMax := A.max' ⟨0, hA0⟩
        have haMax : aMax ∈ A := Finset.max'_mem A ⟨0, hA0⟩
        refine ⟨aMax, Finset.mem_filter.mpr ⟨haMax, b0, hb0B, fun hmem ↦ ?_⟩⟩
        have hle := Finset.le_max' A (aMax + b0) hmem
        omega
      let e : ℕ := cands.min' hcands
      have he_mem := Finset.min'_mem cands hcands
      have heA : e ∈ A := (Finset.mem_filter.mp he_mem).1
      obtain ⟨b_miss, hb_missB, hb_missA⟩ := (Finset.mem_filter.mp he_mem).2
      have hepos : 0 < e := by
        rcases Nat.eq_zero_or_pos e with he0 | hpos
        · exact absurd (hBsub hb_missB) (by simpa [e, he0] using hb_missA)
        · exact hpos
      have hclosed : ∀ a ∈ A, a < e → ∀ b ∈ B, a + b ∈ A := by
        intro a ha hae b hb
        by_contra hnot
        have hle : e ≤ a := Finset.min'_le cands a (Finset.mem_filter.mpr ⟨ha, b, hb, hnot⟩)
        omega
      let A' : Finset ℕ := A ∪ B.image (e + ·)
      let B' : Finset ℕ := B.filter (fun b ↦ e + b ∈ A)
      have hA'0 : 0 ∈ A' := Finset.mem_union_left _ hA0
      have hB'0 : 0 ∈ B' := Finset.mem_filter.mpr ⟨hB0, by simpa using heA⟩
      have hB'subA' : B' ⊆ A' :=
        (Finset.filter_subset _ _).trans (hBsub.trans Finset.subset_union_left)
      have hB'icc : B' ⊆ Finset.Icc 0 n := (Finset.filter_subset _ _).trans hBicc
      have hB'_lt : B'.card < B.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩)
        have hmem : b_miss ∈ B' := heq ▸ hb_missB
        exact hb_missA (Finset.mem_filter.mp hmem).2
      have hbound' : ∀ k : ℕ, 1 ≤ k → k ≤ n → θ * k ≤ (natCount A' k : ℝ) + natCount B' k := by
        intro k hk1 hkn
        have hstep := nat_dyson_step_ineq hBsub hclosed hθ1 hbound
          ⟨b0, hb0B, hb0pos, hb0n⟩ k hk1 hkn
        have hid := natCount_dyson_e_transform (B := B) heA hepos k
        have hB'mono : natCount B' (k - e) ≤ natCount B' k :=
          natCount_mono B' (Nat.sub_le k e)
        have hstep' : θ * k ≤ (natCount A' k : ℝ) + natCount B' (k - e) := by
          have hidr : (natCount A' k : ℝ) + natCount B' (k - e) =
              (natCount A k : ℝ) + natCount B (k - e) := by exact_mod_cast hid
          linarith
        exact hstep'.trans (by gcongr)
      have hsub_sum : A' + B' ⊆ A + B := by
        intro z hz
        rw [Finset.mem_add] at hz
        rcases hz with ⟨a', ha', b', hb', rfl⟩
        rw [Finset.mem_filter] at hb'
        rcases Finset.mem_union.mp ha' with ha | ha_img
        · exact Finset.mem_add.mpr ⟨a', ha, b', hb'.1, rfl⟩
        · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp ha_img
          rw [add_right_comm]
          exact Finset.mem_add.mpr ⟨e + b', hb'.2, b, hbB, rfl⟩
      have hih := ih B'.card (lt_of_lt_of_le hB'_lt hBm) A' B' le_rfl hA'0 hB'0 hB'subA' hB'icc
        hbound'
      have hcard_le : natCount (A' + B') n ≤ natCount (A + B) n :=
        Finset.card_le_card (Finset.inter_subset_inter hsub_sum Finset.Subset.rfl)
      exact hih.trans (Nat.cast_le.mpr hcard_le)

private theorem mann_dyson_finite {n : ℕ} {A B : Finset ℕ} (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hBicc : B ⊆ Finset.Icc 0 n) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hbound : ∀ k : ℕ, 1 ≤ k → k ≤ n → θ * k ≤ (natCount A k : ℝ) + natCount B k) :
    θ * n ≤ (natCount (A + B) n : ℝ) := by
  let A₁ : Finset ℕ := A ∪ B
  let B₁ : Finset ℕ := A ∩ B
  have hA₁0 : 0 ∈ A₁ := Finset.mem_union_left _ hA0
  have hB₁0 : 0 ∈ B₁ := Finset.mem_inter.mpr ⟨hA0, hB0⟩
  have hB₁subA₁ : B₁ ⊆ A₁ := Finset.inter_subset_left.trans Finset.subset_union_left
  have hB₁icc : B₁ ⊆ Finset.Icc 0 n := Finset.inter_subset_right.trans hBicc
  have hbound₁ : ∀ k : ℕ, 1 ≤ k → k ≤ n → θ * k ≤ (natCount A₁ k : ℝ) + natCount B₁ k := by
    intro k hk1 hkn
    have hu := natCount_union_add_inter A B k
    have hur : (natCount A₁ k : ℝ) + natCount B₁ k = (natCount A k : ℝ) + natCount B k := by
      exact_mod_cast hu
    rw [hur]
    exact hbound k hk1 hkn
  have hsub : A₁ + B₁ ⊆ A + B := by
    intro z hz
    rw [Finset.mem_add] at hz
    rcases hz with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rw [Finset.mem_inter] at hb₁
    rcases Finset.mem_union.mp ha₁ with ha | hb
    · exact Finset.mem_add.mpr ⟨a₁, ha, b₁, hb₁.2, rfl⟩
    · exact Finset.mem_add.mpr ⟨b₁, hb₁.1, a₁, hb, add_comm b₁ a₁⟩
  have hres := mann_dyson_aux n hθ1 B₁.card A₁ B₁ le_rfl hA₁0 hB₁0 hB₁subA₁ hB₁icc hbound₁
  have hcard : natCount (A₁ + B₁) n ≤ natCount (A + B) n :=
    Finset.card_le_card (Finset.inter_subset_inter hsub Finset.Subset.rfl)
  exact hres.trans (Nat.cast_le.mpr hcard)

/-- **Mann's theorem** for `Set.familyDensity schnirelmannFamily`:
`min 1 (σ(A) + σ(B)) ≤ σ(A +₀ B)`. -/
theorem le_familyDensity_schnirelmannFamily_addWithZero (A B : Set ℕ) :
    min 1 (familyDensity schnirelmannFamily A + familyDensity schnirelmannFamily B) ≤
      familyDensity schnirelmannFamily (addWithZero A B) := by
  classical
  let α : ℝ := familyDensity schnirelmannFamily A
  let β : ℝ := familyDensity schnirelmannFamily B
  let θ : ℝ := min 1 (α + β)
  have hθ1 : θ ≤ 1 := min_le_left 1 (α + β)
  rw [le_familyDensity_iff schnirelmannFamily_nonempty]
  rintro J ⟨n, hn, rfl⟩
  rw [ncard_Ioc_zero, le_div_iff₀ (Nat.cast_pos.mpr hn)]
  let Af : Finset ℕ := insert 0 {a ∈ Finset.Ioc 0 n | a ∈ A}
  let Bf : Finset ℕ := insert 0 {b ∈ Finset.Ioc 0 n | b ∈ B}
  have hA0 : 0 ∈ Af := Finset.mem_insert_self 0 _
  have hB0 : 0 ∈ Bf := Finset.mem_insert_self 0 _
  have hBicc : Bf ⊆ Finset.Icc 0 n := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · simp
    · have hbi := (Finset.mem_filter.mp hb').1
      have hmem := Finset.mem_Ioc.mp hbi
      exact Finset.mem_Icc.mpr ⟨hmem.1.le, hmem.2⟩
  have hbound : ∀ k : ℕ, 1 ≤ k → k ≤ n → θ * k ≤ (natCount Af k : ℝ) + natCount Bf k := by
    intro k hk1 hkn
    have hk_mem := Ioc_mem_schnirelmannFamily hk1
    have hA_mul := familyDensity_mul_le_ncard (A := A) hk_mem
    have hB_mul := familyDensity_mul_le_ncard (A := B) hk_mem
    rw [ncard_Ioc_zero, ncard_inter_Ioc_eq_card_filter] at hA_mul hB_mul
    have hA_eq : #{a ∈ Finset.Ioc 0 k | a ∈ A} = natCount Af k := by
      rw [natCount]
      congr 1
      ext x
      simp only [Af, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hx0, hxk⟩, hxA⟩
        exact ⟨Or.inr ⟨⟨hx0, hxk.trans hkn⟩, hxA⟩, hx0, hxk⟩
      · rintro ⟨(rfl | ⟨_, hxA⟩), hx0, hxk⟩
        · omega
        · exact ⟨⟨hx0, hxk⟩, hxA⟩
    have hB_eq : #{b ∈ Finset.Ioc 0 k | b ∈ B} = natCount Bf k := by
      rw [natCount]
      congr 1
      ext x
      simp only [Bf, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hx0, hxk⟩, hxB⟩
        exact ⟨Or.inr ⟨⟨hx0, hxk.trans hkn⟩, hxB⟩, hx0, hxk⟩
      · rintro ⟨(rfl | ⟨_, hxB⟩), hx0, hxk⟩
        · omega
        · exact ⟨⟨hx0, hxk⟩, hxB⟩
    have hmin : θ * k ≤ α * k + β * k := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (min_le_right 1 (α + β)) (Nat.cast_nonneg k)
    have hA_real : α * k ≤ natCount Af k := by
      rwa [← hA_eq]
    have hB_real : β * k ≤ natCount Bf k := by
      rwa [← hB_eq]
    linarith
  have hmann := mann_dyson_finite hA0 hB0 hBicc hθ1 hbound
  have hsub : ↑((Af + Bf) ∩ Finset.Ioc 0 n) ⊆ addWithZero A B ∩ Set.Ioc 0 n := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_Ioc] at hz
    rcases hz with ⟨hz_add, hz0, hzn⟩
    rw [Finset.mem_add] at hz_add
    rcases hz_add with ⟨a, ha, b, hb, rfl⟩
    refine ⟨?_, Set.mem_Ioc.mpr ⟨hz0, hzn⟩⟩
    rw [mem_addWithZero]
    have ha' : a ∈ insert 0 A := by
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact Set.mem_insert 0 A
      · exact Set.mem_insert_of_mem 0 (Finset.mem_filter.mp ha').2
    have hb' : b ∈ insert 0 B := by
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Set.mem_insert 0 B
      · exact Set.mem_insert_of_mem 0 (Finset.mem_filter.mp hb').2
    exact ⟨a, ha', b, hb', rfl⟩
  have hcard_le : natCount (Af + Bf) n ≤ (addWithZero A B ∩ Set.Ioc 0 n).ncard := by
    rw [natCount, ← Set.ncard_coe_finset ((Af + Bf) ∩ Finset.Ioc 0 n)]
    exact Set.ncard_le_ncard hsub ((Set.finite_Ioc 0 n).inter_of_right (addWithZero A B))
  exact hmann.trans (Nat.cast_le.mpr hcard_le)

/-- **Mann's theorem** for Mathlib's `schnirelmannDensity`:
`min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤ schnirelmannDensity (addWithZero A B)`. -/
theorem le_schnirelmannDensity_addWithZero (A B : Set ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ addWithZero A B)] :
    min 1 (schnirelmannDensity A + schnirelmannDensity B) ≤
      schnirelmannDensity (addWithZero A B) := by
  simpa [familyDensity_schnirelmannFamily] using
    le_familyDensity_schnirelmannFamily_addWithZero A B

end MannTheorem

/-! ### 5. Shnirel'man's inequality, inductive product bound, basis theorem, and witnesses -/

section ShnirelmannClassical

/-- **Shnirel'man's inequality** via `familyDensity schnirelmannFamily`:
`σ(A) + σ(B) - σ(A) σ(B) ≤ σ(A +₀ B)`. -/
theorem shnirelmann_inequality_family (A B : Set ℕ) :
    familyDensity schnirelmannFamily A + familyDensity schnirelmannFamily B -
        familyDensity schnirelmannFamily A * familyDensity schnirelmannFamily B ≤
      familyDensity schnirelmannFamily (addWithZero A B) := by
  have hα0 : 0 ≤ familyDensity schnirelmannFamily A := familyDensity_nonneg _ _
  have hα1 : familyDensity schnirelmannFamily A ≤ 1 := familyDensity_le_one _ _
  have hβ0 : 0 ≤ familyDensity schnirelmannFamily B := familyDensity_nonneg _ _
  have hβ1 : familyDensity schnirelmannFamily B ≤ 1 := familyDensity_le_one _ _
  have hle : familyDensity schnirelmannFamily A + familyDensity schnirelmannFamily B -
      familyDensity schnirelmannFamily A * familyDensity schnirelmannFamily B ≤
      min 1 (familyDensity schnirelmannFamily A + familyDensity schnirelmannFamily B) := by
    refine le_min ?_ ?_
    · nlinarith
    · nlinarith
  exact hle.trans (le_familyDensity_schnirelmannFamily_addWithZero A B)

/-- **Shnirel'man's inequality** for Mathlib's `schnirelmannDensity`:
`σ(A) + σ(B) - σ(A) σ(B) ≤ σ(A +₀ B)`. -/
theorem shnirelmann_inequality (A B : Set ℕ)
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ addWithZero A B)] :
    schnirelmannDensity A + schnirelmannDensity B -
        schnirelmannDensity A * schnirelmannDensity B ≤
      schnirelmannDensity (addWithZero A B) := by
  simpa [familyDensity_schnirelmannFamily] using shnirelmann_inequality_family A B

/-- Multiplicative complement form of Shnirel'man's inequality for `List.sumWithZero`. -/
theorem one_sub_familyDensity_sumWithZero_le :
    ∀ As : List (Set ℕ),
      1 - familyDensity schnirelmannFamily (List.sumWithZero As) ≤
        (As.map fun A ↦ 1 - familyDensity schnirelmannFamily A).prod
  | [] => by
    simp only [List.sumWithZero_nil, List.map_nil, List.prod_nil]
    linarith [familyDensity_nonneg schnirelmannFamily ({0} : Set ℕ)]
  | A :: As => by
    rw [List.sumWithZero_cons, List.map_cons, List.prod_cons]
    have hih := one_sub_familyDensity_sumWithZero_le As
    have hineq : 1 - familyDensity schnirelmannFamily (addWithZero A (List.sumWithZero As)) ≤
        (1 - familyDensity schnirelmannFamily A) *
          (1 - familyDensity schnirelmannFamily (List.sumWithZero As)) := by
      have hsh := shnirelmann_inequality_family A (List.sumWithZero As)
      linarith
    have hsum_eq : insert 0 A + List.sumWithZero As = addWithZero A (List.sumWithZero As) := by
      rw [addWithZero_def, List.insert_zero_sumWithZero]
    rw [hsum_eq]
    have hA1 : 0 ≤ 1 - familyDensity schnirelmannFamily A :=
      sub_nonneg.mpr (familyDensity_le_one _ _)
    exact hineq.trans (mul_le_mul_of_nonneg_left hih hA1)

/-- $h$-fold Shnirel'man inequality for `familyDensity schnirelmannFamily`:
`1 - σ(h •₀ A) ≤ (1 - σ(A)) ^ h`. -/
theorem one_sub_familyDensity_nsmulWithZero_le (A : Set ℕ) (h : ℕ) :
    1 - familyDensity schnirelmannFamily (nsmulWithZero A h) ≤
      (1 - familyDensity schnirelmannFamily A) ^ h := by
  rw [nsmulWithZero_eq_sumWithZero]
  have hlist := one_sub_familyDensity_sumWithZero_le (List.replicate h A)
  simpa [List.map_replicate] using hlist

/-- $h$-fold Shnirel'man inequality for Mathlib's `schnirelmannDensity`:
`1 - σ(h •₀ A) ≤ (1 - σ(A)) ^ h`. -/
theorem one_sub_schnirelmannDensity_nsmulWithZero_le (A : Set ℕ) [DecidablePred (· ∈ A)] (h : ℕ)
    [DecidablePred (· ∈ nsmulWithZero A h)] :
    1 - schnirelmannDensity (nsmulWithZero A h) ≤ (1 - schnirelmannDensity A) ^ h := by
  simpa [familyDensity_schnirelmannFamily] using one_sub_familyDensity_nsmulWithZero_le A h

/-- **Shnirel'man's basis theorem** (for `familyDensity schnirelmannFamily`): if
`0 < familyDensity schnirelmannFamily A`, then `nsmulWithZero A h = Set.univ` for some `h ≥ 1`. -/
theorem exists_nsmulWithZero_eq_univ_of_familyDensity_pos {A : Set ℕ}
    (hpos : 0 < familyDensity schnirelmannFamily A) :
    ∃ h : ℕ, 1 ≤ h ∧ nsmulWithZero A h = Set.univ := by
  classical
  let α := familyDensity schnirelmannFamily A
  have h1α : 1 - α < 1 := sub_lt_self 1 hpos
  obtain ⟨m, hm_lt⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / 2) h1α
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, pow_zero] at hm_lt
    norm_num at hm_lt
  have hdens_gt : 1 / 2 < familyDensity schnirelmannFamily (nsmulWithZero A m) := by
    have hbd := one_sub_familyDensity_nsmulWithZero_le A m
    linarith
  refine ⟨2 * m, by omega, ?_⟩
  rw [two_mul, nsmulWithZero_add]
  apply addWithZero_eq_univ_of_one_le_schnirelmannDensity_add
  rw [← familyDensity_schnirelmannFamily]
  linarith

/-- **Shnirel'man's basis theorem**: every subset `A ⊆ ℕ` with `0 < schnirelmannDensity A` is a
finite-order additive basis for `ℕ` (`∃ h ≥ 1, nsmulWithZero A h = Set.univ`). -/
theorem exists_nsmulWithZero_eq_univ_of_schnirelmannDensity_pos {A : Set ℕ}
    [DecidablePred (· ∈ A)] (hpos : 0 < schnirelmannDensity A) :
    ∃ h : ℕ, 1 ≤ h ∧ nsmulWithZero A h = Set.univ := by
  rw [← familyDensity_schnirelmannFamily] at hpos
  exact exists_nsmulWithZero_eq_univ_of_familyDensity_pos hpos

/-- Classical negative witness: the set of even natural numbers has Shnirel'man density `0`. -/
theorem schnirelmannDensity_setOfPred_even_witness :
    schnirelmannDensity (Set.ofPred (Even : ℕ → Prop)) = 0 :=
  schnirelmannDensity_setOfPred_even

/-- Classical positive witness: the set of odd natural numbers has Shnirel'man density `1 / 2`. -/
theorem schnirelmannDensity_setOfPred_odd_witness :
    schnirelmannDensity (Set.ofPred (Odd : ℕ → Prop)) = 2⁻¹ :=
  schnirelmannDensity_setOfPred_Odd

/-- Every natural number is a sum of at most two elements of `Set.ofPred Odd ∪ {0}`. -/
theorem nsmulWithZero_odd_eq_univ :
    nsmulWithZero (Set.ofPred (Odd : ℕ → Prop)) 2 = Set.univ := by
  rw [nsmulWithZero_two]
  apply addWithZero_eq_univ_of_one_le_schnirelmannDensity_add
  rw [schnirelmannDensity_setOfPred_Odd]
  norm_num

end ShnirelmannClassical

end Set
