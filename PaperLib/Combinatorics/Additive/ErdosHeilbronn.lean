/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.LasonNullstellensatz
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Restricted Sumsets and the Erdős–Heilbronn Theorem

This module develops finite and set-level restricted sumsets
`A.restrictedAdd B = {a + b | a ∈ A, b ∈ B, a ≠ b}` (together with multiplicative restricted
product sets via `@[to_additive]`) and proves the Alon–Nathanson–Ruzsa two-set Erdős–Heilbronn
theorem and the Dias da Silva–Hamidoune self-sumset theorem over prime fields `ZMod p` under
standard Lean axioms.

The polynomial nonvanishing step reduces directly to Alon's Combinatorial Nullstellensatz
(`MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq`) applied to
`(X 0 - X 1) * ∏ c ∈ C, (X 0 + X 1 - C c)` over `ZMod p`. When `#A ≠ #B` with `a = #A - 1` and
`b = #B - 1`, the top homogeneous slice `(X 0 - X 1) * (X 0 + X 1) ^ (a + b - 1)` has coefficient
`Nat.choose (a + b - 1) (a - 1) - Nat.choose (a + b - 1) a` at `X 0 ^ a * X 1 ^ b`, which
satisfies the integer Catalan-difference identity
`a * (choose (a + b - 1) (a - 1) - choose (a + b - 1) a) = (a - b) * choose (a + b - 1) (a - 1)`
and is therefore nonzero modulo `p` whenever `a ≠ b` and `a + b ≤ p`. When `p + 2 < #A + #B`, a
combinatorial subset selection preserves `#A' ≠ #B'` at `#A' + #B' = p + 2`, and the
equal-cardinality bound follows immediately by deleting a single element from one factor.

## Main declarations

- `Set.restrictedMul`, `Set.restrictedAdd`, `Set.restrictedMul_def`, `Set.restrictedAdd_def`,
  `Set.mem_restrictedMul`, `Set.mem_restrictedAdd`: set-level restricted product sets and sumsets,
  together with subset, commutativity, monotonicity, singleton/subsingleton, translation, and
  injective-map / unit-scaling equivariance lemmas (`Set.image_restrictedAdd_of_injective`,
  `Set.units_smul_restrictedAdd`, `Set.smul_restrictedAdd`, `Set.smul_restrictedAdd_of_ne_zero`,
  `Set.mul_restrictedAdd_of_ne_zero`).
- `Finset.restrictedMul`, `Finset.restrictedAdd`, `Finset.restrictedMul_def`,
  `Finset.restrictedAdd_def`, `Finset.mem_restrictedMul`, `Finset.mem_restrictedAdd`,
  `Finset.coe_restrictedMul`, `Finset.coe_restrictedAdd`: finite restricted product sets and
  sumsets, `offDiag` self-sumset representation, cardinality/emptiness characterizations, and
  translation/scaling equivariance (`Finset.units_smul_restrictedAdd`, `Finset.smul_restrictedAdd`,
  `Finset.smul_restrictedAdd_of_ne_zero`).
- `ZMod.catalan_diff_mul_eq`, `ZMod.catalan_diff_ne_zero_mod_prime`: integer identity and
  prime-field nonvanishing of the top-degree coefficient of `(X - Y) * (X + Y) ^ (a + b - 1)`.
- `ZMod.erdos_heilbronn_ne_card`: Alon–Nathanson–Ruzsa unequal-cardinality bound
  `min p (#A + #B - 2) ≤ #(A.restrictedAdd B)` for nonempty `A, B : Finset (ZMod p)` with
  `#A ≠ #B` and `p` prime (plus `ZMod.restrictedAdd_eq_univ_or_card_ge_of_ne_card`).
- `ZMod.erdos_heilbronn_two`: Alon–Nathanson–Ruzsa general two-set bound
  `min p (#A + #B - 3) ≤ #(A.restrictedAdd B)` for `A, B : Finset (ZMod p)` with `A.Nonempty`,
  `B.Nonempty`, and `p` prime (plus `ZMod.coe_restrictedAdd_eq_univ_or_card_ge`,
  `ZMod.restrictedAdd_eq_univ_or_card_ge`, `ZMod.restrictedAdd_set_eq_univ_or_ncard_ge`).
- `ZMod.erdos_heilbronn`, `ZMod.coe_restrictedAdd_self_eq_univ_or_card_ge`,
  `ZMod.restrictedAdd_self_eq_univ_or_card_ge`,
  `ZMod.restrictedAdd_self_set_eq_univ_or_ncard_ge`: the Dias da Silva–Hamidoune theorem
  `min p (2 * #A - 3) ≤ #(A.restrictedAdd A)` and full-coverage disjunctions for `Finset (ZMod p)`
  and `Set (ZMod p)`.
- `ZMod.card_restrictedAdd_ap_three_mod_seven`,
  `ZMod.card_restrictedAdd_singleton_mod_seven`,
  `ZMod.card_restrictedAdd_unequal_mod_seven`,
  `ZMod.card_restrictedAdd_even_mod_eight`: concrete non-vacuity and sharpness witnesses for
  arithmetic progressions, singletons, unequal-size pairs, and composite moduli (`ZMod 8`).

## References

* Krishnendu Paul, Shameek Paul, *$Q_p$-weighted zero-sum constants*, arXiv:2601.14122 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset Pointwise

/-! ### 1. Set-Level Restricted Product Sets and Sumsets -/

namespace Set

section Mul

variable {α β : Type*} [Mul α]

/-- The restricted pointwise product `Set.restrictedMul A B` of two subsets `A, B : Set α` is the
set `{a * b | a ∈ A, b ∈ B, a ≠ b}` of products of distinct elements. -/
@[to_additive existing]
def restrictedMul (A B : Set α) : Set α :=
  {z | ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a * b = z}

/-- Definitional unfolding of `Set.restrictedMul`. -/
@[to_additive existing]
lemma restrictedMul_def (A B : Set α) :
    A.restrictedMul B = {z | ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a * b = z} :=
  rfl

/-- Membership characterization for `Set.restrictedMul`. -/
@[to_additive /-- Membership characterization for `Set.restrictedAdd`. -/, simp, grind =]
lemma mem_restrictedMul {A B : Set α} {z : α} :
    z ∈ A.restrictedMul B ↔ ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a * b = z :=
  Iff.rfl

/-- If `a ∈ A`, `b ∈ B`, and `a ≠ b`, then `a * b ∈ A.restrictedMul B`. -/
@[to_additive /-- If `a ∈ A`, `b ∈ B`, and `a ≠ b`, then `a + b ∈ A.restrictedAdd B`. -/]
lemma mul_mem_restrictedMul {A B : Set α} {a b : α} (ha : a ∈ A) (hb : b ∈ B) (hne : a ≠ b) :
    a * b ∈ A.restrictedMul B :=
  ⟨a, ha, b, hb, hne, rfl⟩

/-- Every restricted product lies in the ordinary pointwise product `A * B`. -/
@[to_additive existing]
lemma restrictedMul_subset_mul (A B : Set α) : A.restrictedMul B ⊆ A * B := by
  rintro _ ⟨a, ha, b, hb, _, rfl⟩
  exact mul_mem_mul ha hb

/-- Monotonicity of `Set.restrictedMul` in both arguments. -/
@[to_additive existing]
lemma restrictedMul_mono {A₁ A₂ B₁ B₂ : Set α} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    A₁.restrictedMul B₁ ⊆ A₂.restrictedMul B₂ := by
  rintro _ ⟨a, ha, b, hb, hne, rfl⟩
  exact ⟨a, hA ha, b, hB hb, hne, rfl⟩

/-- Monotonicity of `Set.restrictedMul` in the left argument. -/
@[to_additive /-- Monotonicity of `Set.restrictedAdd` in the left argument. -/]
lemma restrictedMul_subset_restrictedMul_right {A₁ A₂ : Set α} (B : Set α) (hA : A₁ ⊆ A₂) :
    A₁.restrictedMul B ⊆ A₂.restrictedMul B :=
  restrictedMul_mono hA Subset.rfl

/-- Monotonicity of `Set.restrictedMul` in the right argument. -/
@[to_additive /-- Monotonicity of `Set.restrictedAdd` in the right argument. -/]
lemma restrictedMul_subset_restrictedMul_left (A : Set α) {B₁ B₂ : Set α} (hB : B₁ ⊆ B₂) :
    A.restrictedMul B₁ ⊆ A.restrictedMul B₂ :=
  restrictedMul_mono Subset.rfl hB

/-- Left empty-set absorbing law for `Set.restrictedMul`. -/
@[to_additive /-- Left empty-set absorbing law for `Set.restrictedAdd`. -/, simp]
lemma empty_restrictedMul (B : Set α) : (∅ : Set α).restrictedMul B = ∅ := by
  ext z
  simp

/-- Right empty-set absorbing law for `Set.restrictedMul`. -/
@[to_additive /-- Right empty-set absorbing law for `Set.restrictedAdd`. -/, simp]
lemma restrictedMul_empty (A : Set α) : A.restrictedMul ∅ = ∅ := by
  ext z
  simp

/-- The restricted self-product of a singleton is empty. -/
@[to_additive /-- The restricted self-sumset of a singleton is empty. -/, simp]
lemma singleton_restrictedMul_singleton (x : α) : ({x} : Set α).restrictedMul {x} = ∅ := by
  ext z
  simp

/-- The restricted self-product of any subsingleton set is empty. -/
@[to_additive /-- The restricted self-sumset of any subsingleton set is empty. -/]
lemma Subsingleton.restrictedMul_self {A : Set α} (hA : A.Subsingleton) :
    A.restrictedMul A = ∅ := by
  ext z
  simp only [mem_restrictedMul, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro a ha b hb hne _
  exact hne (hA ha hb)

/-- The restricted self-product `A.restrictedMul A` is nonempty if and only if `A` is nontrivial. -/
@[to_additive /-- The restricted self-sumset `A.restrictedAdd A` is nonempty if and only if `A` is
nontrivial. -/]
lemma restrictedMul_self_nonempty {A : Set α} :
    (A.restrictedMul A).Nonempty ↔ A.Nontrivial := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_, a, ha, b, hb, hne, rfl⟩
    exact ⟨a, ha, b, hb, hne⟩
  · rintro ⟨a, ha, b, hb, hne⟩
    exact ⟨a * b, a, ha, b, hb, hne, rfl⟩

/-- Injective multiplicative homomorphisms commute with `Set.restrictedMul`. -/
@[to_additive /-- Injective additive homomorphisms commute with `Set.restrictedAdd`. -/]
lemma image_restrictedMul_of_injective [Mul β] {F : Type*} [FunLike F α β] [MulHomClass F α β]
    (f : F) (hf : Function.Injective f) (A B : Set α) :
    f '' A.restrictedMul B = (f '' A).restrictedMul (f '' B) := by
  ext w
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, hne, rfl⟩, rfl⟩
    exact ⟨f a, mem_image_of_mem f ha, f b, mem_image_of_mem f hb, hf.ne hne, (map_mul f a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, rfl⟩
    refine ⟨a * b, ⟨a, ha, b, hb, fun hab ↦ hne (congrArg f hab), rfl⟩, map_mul f a b⟩

end Mul

section CommMagma

variable {α : Type*} [CommMagma α]

/-- Commutativity of `Set.restrictedMul` in a commutative magma. -/
@[to_additive existing]
lemma restrictedMul_comm (A B : Set α) : A.restrictedMul B = B.restrictedMul A := by
  ext z
  constructor <;>
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    exact ⟨b, hb, a, ha, hne.symm, mul_comm b a⟩

end CommMagma

section CancelCommMonoid

variable {G : Type*} [CancelCommMonoid G]

/-- Simultaneous translation equivariance for `Set.restrictedMul` in a cancellative commutative
monoid: `(x • A).restrictedMul (x • B) = (x * x) • A.restrictedMul B`. -/
@[to_additive /-- Simultaneous translation equivariance for `Set.restrictedAdd` in an additive
cancellative commutative monoid:
`(x +ᵥ A).restrictedAdd (x +ᵥ B) = (x + x) +ᵥ A.restrictedAdd B`. -/]
lemma smul_restrictedMul_smul (x : G) (A B : Set G) :
    (x • A).restrictedMul (x • B) = (x * x) • A.restrictedMul B := by
  ext z
  simp only [mem_restrictedMul, mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hne, rfl⟩
    refine ⟨a * b, ⟨a, ha, b, hb, fun hab ↦ hne (congrArg (x * ·) hab), rfl⟩, ?_⟩
    calc
      (x * x) * (a * b) = x * (x * (a * b)) := mul_assoc x x (a * b)
      _ = x * (a * (x * b)) := by rw [← mul_assoc x a b, mul_comm x a, mul_assoc a x b]
      _ = (x * a) * (x * b) := (mul_assoc x a (x * b)).symm
  · rintro ⟨_, ⟨a, ha, b, hb, hne, rfl⟩, rfl⟩
    refine ⟨x * a, ⟨a, ha, rfl⟩, x * b, ⟨b, hb, rfl⟩, fun h ↦ hne (mul_left_cancel h), ?_⟩
    calc
      (x * a) * (x * b) = x * (a * (x * b)) := mul_assoc x a (x * b)
      _ = x * (x * (a * b)) := by rw [← mul_assoc a x b, mul_comm a x, mul_assoc x a b]
      _ = (x * x) * (a * b) := (mul_assoc x x (a * b)).symm

end CancelCommMonoid

section Scaling

/-- Group-action scaling equivariance for `Set.restrictedAdd` by a group element. -/
lemma smul_restrictedAdd {G M : Type*} [Group G] [AddMonoid M] [DistribMulAction G M]
    (g : G) (A B : Set M) :
    g • A.restrictedAdd B = (g • A).restrictedAdd (g • B) := by
  have hinj : Function.Injective (fun m : M ↦ g • m) := fun x y h ↦ by
    simpa using congrArg (fun m : M ↦ g⁻¹ • m) h
  let φ : M →+ M :=
    { toFun := fun m ↦ g • m
      map_zero' := smul_zero g
      map_add' := smul_add g }
  exact image_restrictedAdd_of_injective φ hinj A B

/-- Unit-action scaling equivariance for `Set.restrictedAdd` on any `DistribMulAction` of a
monoid `R`: for a unit `u : Rˣ`, `u • A.restrictedAdd B = (u • A).restrictedAdd (u • B)`. -/
lemma units_smul_restrictedAdd {R M : Type*} [Monoid R] [AddMonoid M] [DistribMulAction R M]
    (u : Rˣ) (A B : Set M) :
    u • A.restrictedAdd B = (u • A).restrictedAdd (u • B) :=
  smul_restrictedAdd u A B

/-- Group-action scaling equivariance for `Set.restrictedAdd` by a nonzero scalar in a
`GroupWithZero` (such as a field `ZMod p`). -/
lemma smul_restrictedAdd_of_ne_zero {G₀ M : Type*} [GroupWithZero G₀] [AddMonoid M]
    [DistribMulAction G₀ M] {c : G₀} (hc : c ≠ 0) (A B : Set M) :
    c • A.restrictedAdd B = (c • A).restrictedAdd (c • B) := by
  have h := units_smul_restrictedAdd (Units.mk0 c hc) A B
  rwa [Units.smul_def, Units.smul_def, Units.smul_def, Units.val_mk0] at h

/-- Left-multiplication scaling equivariance for `Set.restrictedAdd` in a left-cancellative
semiring with zero (such as an integral domain or field). -/
lemma mul_restrictedAdd_of_ne_zero {R : Type*} [Semiring R] [IsCancelMulZero R] {c : R}
    (hc : c ≠ 0) (A B : Set R) :
    (c * ·) '' A.restrictedAdd B = ((c * ·) '' A).restrictedAdd ((c * ·) '' B) :=
  image_restrictedAdd_of_injective (AddMonoidHom.mulLeft c) (mul_right_injective₀ hc) A B

end Scaling

end Set

/-! ### 2. Finite Restricted Product Sets and Sumsets -/

namespace Finset

section Mul

variable {α β : Type*} [DecidableEq α] [Mul α]

/-- The finite restricted pointwise product `Finset.restrictedMul A B` of `A, B : Finset α` is
`{a * b | a ∈ A, b ∈ B, a ≠ b}`. -/
@[to_additive
/-- The finite restricted sumset `Finset.restrictedAdd A B` of `A, B : Finset α` is
`{a + b | a ∈ A, b ∈ B, a ≠ b}`. -/]
def restrictedMul (A B : Finset α) : Finset α :=
  ((A ×ˢ B).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ p.1 * p.2

/-- Definitional unfolding of `Finset.restrictedMul`. -/
@[to_additive /-- Definitional unfolding of `Finset.restrictedAdd`. -/]
lemma restrictedMul_def (A B : Finset α) :
    A.restrictedMul B = ((A ×ˢ B).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ p.1 * p.2 :=
  rfl

/-- Membership characterization for `Finset.restrictedMul`. -/
@[to_additive (attr := simp, grind =)
/-- Membership characterization for `Finset.restrictedAdd`. -/]
lemma mem_restrictedMul {A B : Finset α} {z : α} :
    z ∈ A.restrictedMul B ↔ ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a * b = z := by
  simp only [restrictedMul, mem_image, mem_filter, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, rfl⟩
    exact ⟨a, ha, b, hb, hne, rfl⟩
  · rintro ⟨a, ha, b, hb, hne, rfl⟩
    exact ⟨a, b, ⟨⟨ha, hb⟩, hne⟩, rfl⟩

/-- If `a ∈ A`, `b ∈ B`, and `a ≠ b`, then `a * b ∈ A.restrictedMul B`. -/
@[to_additive /-- If `a ∈ A`, `b ∈ B`, and `a ≠ b`, then `a + b ∈ A.restrictedAdd B`. -/]
lemma mul_mem_restrictedMul {A B : Finset α} {a b : α} (ha : a ∈ A) (hb : b ∈ B) (hne : a ≠ b) :
    a * b ∈ A.restrictedMul B :=
  mem_restrictedMul.mpr ⟨a, ha, b, hb, hne, rfl⟩

/-- Coercion of `Finset.restrictedMul` to `Set α` agrees with `Set.restrictedMul`. -/
@[to_additive (attr := simp, norm_cast)
/-- Coercion of `Finset.restrictedAdd` to `Set α` agrees with `Set.restrictedAdd`. -/]
lemma coe_restrictedMul (A B : Finset α) :
    ((A.restrictedMul B : Finset α) : Set α) = (A : Set α).restrictedMul (B : Set α) := by
  ext z
  simp

/-- The restricted self-product `A.restrictedMul A` equals the product image of `A.offDiag`. -/
@[to_additive /-- The restricted self-sumset `A.restrictedAdd A` equals the sum image of
`A.offDiag`. -/]
lemma restrictedMul_self_eq_image_offDiag (A : Finset α) :
    A.restrictedMul A = A.offDiag.image fun p ↦ p.1 * p.2 := by
  ext z
  simp [mem_offDiag, and_assoc]

/-- Every finite restricted product is a subset of the ordinary pointwise product `A * B`. -/
@[to_additive /-- Every finite restricted sumset is a subset of the ordinary sumset `A + B`. -/]
lemma restrictedMul_subset_mul (A B : Finset α) : A.restrictedMul B ⊆ A * B := by
  rw [← coe_subset, coe_restrictedMul, coe_mul]
  exact Set.restrictedMul_subset_mul _ _

/-- Monotonicity of `Finset.restrictedMul` in both arguments. -/
@[to_additive /-- Monotonicity of `Finset.restrictedAdd` in both arguments. -/]
lemma restrictedMul_mono {A₁ A₂ B₁ B₂ : Finset α} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    A₁.restrictedMul B₁ ⊆ A₂.restrictedMul B₂ := by
  rw [← coe_subset, coe_restrictedMul, coe_restrictedMul]
  exact Set.restrictedMul_mono (coe_subset.mpr hA) (coe_subset.mpr hB)

/-- Monotonicity of `Finset.restrictedMul` in the left argument. -/
@[to_additive /-- Monotonicity of `Finset.restrictedAdd` in the left argument. -/]
lemma restrictedMul_subset_restrictedMul_right {A₁ A₂ : Finset α} (B : Finset α) (hA : A₁ ⊆ A₂) :
    A₁.restrictedMul B ⊆ A₂.restrictedMul B :=
  restrictedMul_mono hA Subset.rfl

/-- Monotonicity of `Finset.restrictedMul` in the right argument. -/
@[to_additive /-- Monotonicity of `Finset.restrictedAdd` in the right argument. -/]
lemma restrictedMul_subset_restrictedMul_left (A : Finset α) {B₁ B₂ : Finset α} (hB : B₁ ⊆ B₂) :
    A.restrictedMul B₁ ⊆ A.restrictedMul B₂ :=
  restrictedMul_mono Subset.rfl hB

/-- Left empty-finset absorbing law for `Finset.restrictedMul`. -/
@[to_additive (attr := simp) /-- Left empty-finset absorbing law for `Finset.restrictedAdd`. -/]
lemma empty_restrictedMul (B : Finset α) : (∅ : Finset α).restrictedMul B = ∅ := by
  ext z
  simp

/-- Right empty-finset absorbing law for `Finset.restrictedMul`. -/
@[to_additive (attr := simp) /-- Right empty-finset absorbing law for `Finset.restrictedAdd`. -/]
lemma restrictedMul_empty (A : Finset α) : A.restrictedMul ∅ = ∅ := by
  ext z
  simp

/-- The restricted self-product of a singleton finset is empty. -/
@[to_additive (attr := simp) /-- The restricted self-sumset of a singleton finset is empty. -/]
lemma singleton_restrictedMul_singleton (x : α) : ({x} : Finset α).restrictedMul {x} = ∅ := by
  ext z
  simp

/-- `A.restrictedMul A` is nonempty if and only if `2 ≤ #A`. -/
@[to_additive /-- `A.restrictedAdd A` is nonempty if and only if `2 ≤ #A`. -/]
lemma restrictedMul_self_nonempty_iff {A : Finset α} :
    (A.restrictedMul A).Nonempty ↔ 2 ≤ #A := by
  rw [restrictedMul_self_eq_image_offDiag, image_nonempty, ← card_pos, offDiag_card]
  constructor
  · intro h
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #A ≤ 1) with h0 | h1 <;> simp_all
  · intro h
    have hgt : #A < #A * #A := by
      calc
        #A = #A * 1 := (Nat.mul_one #A).symm
        _ < #A * #A := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

/-- `A.restrictedMul A = ∅` if and only if `#A ≤ 1`. -/
@[to_additive /-- `A.restrictedAdd A = ∅` if and only if `#A ≤ 1`. -/]
lemma restrictedMul_self_eq_empty_iff {A : Finset α} :
    A.restrictedMul A = ∅ ↔ #A ≤ 1 := by
  rw [← not_nonempty_iff_eq_empty, restrictedMul_self_nonempty_iff]
  omega

/-- Trivial upper bound `#(A.restrictedMul A) ≤ #A * (#A - 1)` from `offDiag`. -/
@[to_additive /-- Trivial upper bound `#(A.restrictedAdd A) ≤ #A * (#A - 1)` from `offDiag`. -/]
lemma card_restrictedMul_self_le (A : Finset α) :
    #(A.restrictedMul A) ≤ #A * (#A - 1) := by
  rw [restrictedMul_self_eq_image_offDiag]
  exact card_image_le.trans_eq (by rw [offDiag_card, mul_tsub, mul_one])

/-- Injective multiplicative homomorphisms commute with `Finset.restrictedMul`. -/
@[to_additive /-- Injective additive homomorphisms commute with `Finset.restrictedAdd`. -/]
lemma image_restrictedMul_of_injective [DecidableEq β] [Mul β] {F : Type*} [FunLike F α β]
    [MulHomClass F α β] (f : F) (hf : Function.Injective f) (A B : Finset α) :
    (A.restrictedMul B).image f = (A.image f).restrictedMul (B.image f) := by
  apply coe_injective
  rw [coe_image, coe_restrictedMul, coe_restrictedMul, coe_image, coe_image]
  exact Set.image_restrictedMul_of_injective f hf _ _

end Mul

section CommMagma

variable {α : Type*} [DecidableEq α] [CommMagma α]

/-- Commutativity of `Finset.restrictedMul` in a commutative magma. -/
@[to_additive /-- Commutativity of `Finset.restrictedAdd` in an additive commutative magma. -/]
lemma restrictedMul_comm (A B : Finset α) : A.restrictedMul B = B.restrictedMul A := by
  apply coe_injective
  simp [Set.restrictedMul_comm]

end CommMagma

section CancelCommMonoid

variable {G : Type*} [DecidableEq G] [CancelCommMonoid G]

/-- Simultaneous translation equivariance for `Finset.restrictedMul`:
`(x • A).restrictedMul (x • B) = (x * x) • A.restrictedMul B`. -/
@[to_additive /-- Simultaneous translation equivariance for `Finset.restrictedAdd`:
`(x +ᵥ A).restrictedAdd (x +ᵥ B) = (x + x) +ᵥ A.restrictedAdd B`. -/]
lemma smul_restrictedMul_smul (x : G) (A B : Finset G) :
    (x • A).restrictedMul (x • B) = (x * x) • A.restrictedMul B := by
  apply coe_injective
  simp [Set.smul_restrictedMul_smul]

end CancelCommMonoid

section Scaling

/-- Group-action scaling equivariance for `Finset.restrictedAdd` by a group element. -/
lemma smul_restrictedAdd {G M : Type*} [Group G] [DecidableEq M] [AddMonoid M]
    [DistribMulAction G M] (g : G) (A B : Finset M) :
    g • A.restrictedAdd B = (g • A).restrictedAdd (g • B) := by
  apply coe_injective
  simp [Set.smul_restrictedAdd]

/-- Unit-action scaling equivariance for `Finset.restrictedAdd`. -/
lemma units_smul_restrictedAdd {R M : Type*} [Monoid R] [DecidableEq M] [AddMonoid M]
    [DistribMulAction R M] (u : Rˣ) (A B : Finset M) :
    u • A.restrictedAdd B = (u • A).restrictedAdd (u • B) :=
  smul_restrictedAdd u A B

/-- Group-action scaling equivariance for `Finset.restrictedAdd` by a nonzero scalar in a
`GroupWithZero`. -/
lemma smul_restrictedAdd_of_ne_zero {G₀ M : Type*} [GroupWithZero G₀] [DecidableEq M] [AddMonoid M]
    [DistribMulAction G₀ M] {c : G₀} (hc : c ≠ 0) (A B : Finset M) :
    c • A.restrictedAdd B = (c • A).restrictedAdd (c • B) := by
  apply coe_injective
  simp [Set.smul_restrictedAdd_of_ne_zero hc]

end Scaling

end Finset

/-! ### 3. Polynomial Identity and the Erdős–Heilbronn Theorem in `ZMod p` -/

namespace ZMod

section PolynomialHelpers

/-- **Integer Catalan-difference identity**: for integers `0 ≤ b < a`,
`Nat.choose (a + b - 1) a ≤ Nat.choose (a + b - 1) (a - 1)` and
`a * (Nat.choose (a + b - 1) (a - 1) - Nat.choose (a + b - 1) a) =
  (a - b) * Nat.choose (a + b - 1) (a - 1)`. -/
lemma catalan_diff_mul_eq {a b : ℕ} (hab : b < a) :
    Nat.choose (a + b - 1) a ≤ Nat.choose (a + b - 1) (a - 1) ∧
      a * (Nat.choose (a + b - 1) (a - 1) - Nat.choose (a + b - 1) a) =
        (a - b) * Nat.choose (a + b - 1) (a - 1) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  have hm : a' + 1 + b - 1 = a' + b := by omega
  have ha1 : a' + 1 - 1 = a' := by omega
  rw [hm, ha1]
  have hrel : Nat.choose (a' + b) (a' + 1) * (a' + 1) = Nat.choose (a' + b) a' * b := by
    have h := Nat.choose_succ_right_eq (a' + b) a'
    rwa [Nat.add_sub_cancel_left] at h
  have hle : Nat.choose (a' + b) (a' + 1) ≤ Nat.choose (a' + b) a' := by
    have hmul : Nat.choose (a' + b) (a' + 1) * (a' + 1) ≤
        Nat.choose (a' + b) a' * (a' + 1) := by
      rw [hrel]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  refine ⟨hle, ?_⟩
  calc
    (a' + 1) * (Nat.choose (a' + b) a' - Nat.choose (a' + b) (a' + 1))
      = (a' + 1) * Nat.choose (a' + b) a' -
          Nat.choose (a' + b) (a' + 1) * (a' + 1) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_comm (a' + 1) (Nat.choose (a' + b) (a' + 1))]
    _ = (a' + 1) * Nat.choose (a' + b) a' - b * Nat.choose (a' + b) a' := by
          rw [hrel, Nat.mul_comm (Nat.choose (a' + b) a') b]
    _ = (a' + 1 - b) * Nat.choose (a' + b) a' := (Nat.sub_mul _ _ _).symm

/-- For a prime `p` and `0 ≤ b < a < p` with `a + b ≤ p`, the top-degree coefficient
`Nat.choose (a + b - 1) (a - 1) - Nat.choose (a + b - 1) a` of
`(X - Y) * (X + Y) ^ (a + b - 1)` at `X ^ a * Y ^ b` is nonzero in `ZMod p`. -/
lemma catalan_diff_ne_zero_mod_prime {p a b : ℕ} (hp : p.Prime) (hab : b < a)
    (hap : a < p) (habp : a + b ≤ p) :
    ((Nat.choose (a + b - 1) (a - 1) : ZMod p) -
      (Nat.choose (a + b - 1) a : ZMod p)) ≠ 0 := by
  obtain ⟨hle, hid⟩ := catalan_diff_mul_eq hab
  intro hzero
  have hcast : ((Nat.choose (a + b - 1) (a - 1) - Nat.choose (a + b - 1) a : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hle, hzero]
  have hdvd_diff : p ∣ Nat.choose (a + b - 1) (a - 1) - Nat.choose (a + b - 1) a :=
    (ZMod.natCast_eq_zero_iff _ p).mp hcast
  have hdvd_rhs : p ∣ (a - b) * Nat.choose (a + b - 1) (a - 1) := by
    rw [← hid]
    exact dvd_mul_of_dvd_right hdvd_diff a
  rcases hp.dvd_mul.mp hdvd_rhs with hdvd_ab | hdvd_ch
  · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd_ab
  · have hcop : p.Coprime (Nat.choose (a + b - 1) (a - 1)) :=
      hp.coprime_choose_of_lt (by omega) (by omega)
    exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_ch))

private noncomputable abbrev pairExp (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

private lemma pairExp_apply_zero (i j : ℕ) : pairExp i j 0 = i := by
  simp [pairExp]

private lemma pairExp_apply_one (i j : ℕ) : pairExp i j 1 = j := by
  simp [pairExp]

private lemma pairExp_degree (i j : ℕ) : (pairExp i j).degree = i + j := by
  simp [pairExp]

private lemma X_zero_pow_mul_X_one_pow {R : Type*} [CommSemiring R] (i j : ℕ) :
    (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (pairExp i j) 1 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul]

private lemma coeff_X_add_X_pow {R : Type*} [CommSemiring R] (m a b : ℕ)
    (hab : a + b = m + 1) (ha : 1 ≤ a) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ m).coeff
        (pairExp (a - 1) b) = (Nat.choose m (a - 1) : R) := by
  rw [add_pow, MvPolynomial.coeff_sum]
  have hmem : a - 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (a - 1)]
  · have hsub : m - (a - 1) = b := by omega
    rw [hsub, ← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.coeff_C_mul, X_zero_pow_mul_X_one_pow, MvPolynomial.coeff_monomial,
      ite_eq_left rfl, mul_one]
  · intro j _ hjne
    rw [← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.coeff_C_mul, X_zero_pow_mul_X_one_pow, MvPolynomial.coeff_monomial,
      ite_eq_right, mul_zero]
    intro heq
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    simp only [pairExp_apply_zero] at h0
    exact hjne h0.symm
  · intro hnot
    exact (hnot hmem).elim

private lemma coeff_X_add_X_pow_right {R : Type*} [CommSemiring R] (m a b : ℕ)
    (hab : a + b = m + 1) :
    ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ m).coeff
        (pairExp a (b - 1)) =
      if 1 ≤ b then (Nat.choose m a : R) else 0 := by
  split_ifs with hb
  · rw [add_pow, MvPolynomial.coeff_sum]
    have hmem : a ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single a]
    · have hsub : m - a = b - 1 := by omega
      rw [hsub, ← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul, X_zero_pow_mul_X_one_pow, MvPolynomial.coeff_monomial,
        ite_eq_left rfl, mul_one]
    · intro j _ hjne
      rw [← MvPolynomial.C_eq_natCast, mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul, X_zero_pow_mul_X_one_pow, MvPolynomial.coeff_monomial,
        ite_eq_right, mul_zero]
      intro heq
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
      simp only [pairExp_apply_zero] at h0
      exact hjne h0.symm
    · intro hnot
      exact (hnot hmem).elim
  · have hb0 : b = 0 := by omega
    subst hb0
    have ha : a = m + 1 := by omega
    subst ha
    have hdeg_le :
        ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ m).totalDegree ≤ m := by
      refine (MvPolynomial.totalDegree_pow _ m).trans ?_
      have h1 : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left m h1).trans (by simp)
    refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt (hdeg_le.trans_lt ?_)
    change m < (pairExp (m + 1) 0).degree
    rw [pairExp_degree]
    omega

private lemma coeff_X_sub_X_mul_add_pow {R : Type*} [CommRing R] {a b : ℕ} (ha : 1 ≤ a) :
    (((MvPolynomial.X 0 - MvPolynomial.X 1) *
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (a + b - 1) :
          MvPolynomial (Fin 2) R)).coeff (pairExp a b) =
      (Nat.choose (a + b - 1) (a - 1) : R) - (Nat.choose (a + b - 1) a : R) := by
  let P : MvPolynomial (Fin 2) R := (MvPolynomial.X 0 + MvPolynomial.X 1) ^ (a + b - 1)
  have hlin :
      (((MvPolynomial.X 0 - MvPolynomial.X 1) * P).coeff (pairExp a b)) =
        (P * MvPolynomial.X 0).coeff (pairExp a b) -
          (P * MvPolynomial.X 1).coeff (pairExp a b) := by
    rw [sub_mul, mul_comm (MvPolynomial.X 0) P, mul_comm (MvPolynomial.X 1) P]
    rfl
  rw [hlin, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  have h0 : 0 ∈ (pairExp a b).support := by
    rw [Finsupp.mem_support_iff, pairExp_apply_zero]
    omega
  rw [ite_eq_left h0]
  have hsub0 : pairExp a b - Finsupp.single 0 1 = pairExp (a - 1) b := by
    ext i
    fin_cases i <;> simp [pairExp]
  rw [hsub0, coeff_X_add_X_pow (a + b - 1) a b (by omega) ha]
  by_cases hb : 1 ≤ b
  · have h1 : 1 ∈ (pairExp a b).support := by
      rw [Finsupp.mem_support_iff, pairExp_apply_one]
      omega
    have hsub1 : pairExp a b - Finsupp.single 1 1 = pairExp a (b - 1) := by
      ext i
      fin_cases i <;> simp [pairExp]
    rw [ite_eq_left h1, hsub1, coeff_X_add_X_pow_right (a + b - 1) a b (by omega),
      ite_eq_left hb]
  · have hb0 : b = 0 := by omega
    subst hb0
    have h1 : 1 ∉ (pairExp a 0).support := by
      simp [pairExp]
    rw [ite_eq_right h1, Nat.add_zero,
      Nat.choose_eq_zero_of_lt (n := a - 1) (k := a) (by omega), Nat.cast_zero]

private lemma totalDegree_X_sub_X_le {R : Type*} [CommRing R] :
    (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
  have hneg : (-MvPolynomial.X 1 : MvPolynomial (Fin 2) R) =
      MvPolynomial.monomial (Finsupp.single 1 1) (-1) := by
    rw [MvPolynomial.X, ← map_neg]
  rw [sub_eq_add_neg, hneg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

private lemma prod_X_add_X_sub_C_decomp {R : Type*} [CommRing R] (C : Finset R) :
    ∃ R_rem : MvPolynomial (Fin 2) R,
      (∏ c ∈ C, (MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.C c)) =
        (MvPolynomial.X 0 + MvPolynomial.X 1) ^ #C + R_rem ∧
      (#C = 0 → R_rem = 0) ∧
      (1 ≤ #C → R_rem.totalDegree ≤ #C - 1) := by
  classical
  induction C using Finset.induction with
  | empty =>
    refine ⟨0, by simp, fun _ ↦ rfl, fun h ↦ by simp at h⟩
  | @insert c₀ S hc₀ ih =>
    obtain ⟨R_S, hprod, hzero, hdeg⟩ := ih
    let L : MvPolynomial (Fin 2) R := MvPolynomial.X 0 + MvPolynomial.X 1
    have hL_deg : L.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
        exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    let R_new : MvPolynomial (Fin 2) R :=
      L * R_S + MvPolynomial.C (-c₀) * (L ^ #S + R_S)
    refine ⟨R_new, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert hc₀, Finset.card_insert_of_notMem hc₀, hprod]
      change (L - MvPolynomial.C c₀) * (L ^ #S + R_S) = L ^ (#S + 1) + R_new
      dsimp [R_new]
      rw [map_neg]
      ring
    · intro hcard
      rw [Finset.card_insert_of_notMem hc₀] at hcard
      omega
    · intro _
      rw [Finset.card_insert_of_notMem hc₀, Nat.add_sub_cancel]
      have hterm2 : (MvPolynomial.C (-c₀) * (L ^ #S + R_S)).totalDegree ≤ #S := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (MvPolynomial.totalDegree_pow L #S).trans
            ((Nat.mul_le_mul_left #S hL_deg).trans (by simp))
        · rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
          · rw [hzero hS0, MvPolynomial.totalDegree_zero]
            omega
          · exact (hdeg hSpos).trans (by omega)
      have hterm1 : (L * R_S).totalDegree ≤ #S := by
        rcases Nat.eq_zero_or_pos #S with hS0 | hSpos
        · rw [hzero hS0, mul_zero, MvPolynomial.totalDegree_zero]
          omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          have h1 := hdeg hSpos
          omega
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le hterm1 hterm2)

private lemma erdos_heilbronn_ne_card_le_prime {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hB : B.Nonempty) (hlt : #B < #A) (hsum : #A + #B - 2 ≤ p) :
    #A + #B - 2 ≤ #(A.restrictedAdd B) := by
  have : Fact p.Prime := ⟨hp⟩
  by_contra! hcontra
  let a : ℕ := #A - 1
  let b : ℕ := #B - 1
  have hB_pos : 1 ≤ #B := hB.card_pos
  have hA_ge : 2 ≤ #A := by omega
  have hab : b < a := by omega
  have ha_pos : 1 ≤ a := by omega
  have hcard_univ : #(Finset.univ : Finset (ZMod p)) = p := by simp [ZMod.card]
  have hA_le_p : #A ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
  have hap : a < p := by omega
  have habp : a + b ≤ p := by omega
  have hex_C : ∃ C : Finset (ZMod p), A.restrictedAdd B ⊆ C ∧ #C = a + b - 1 := by
    have hcompl : a + b - 1 - #(A.restrictedAdd B) ≤ #(Finset.univ \ A.restrictedAdd B) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_univ]
      omega
    obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq hcompl
    refine ⟨A.restrictedAdd B ∪ D, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint (A.restrictedAdd B) D :=
      Disjoint.mono_right hD_sub disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdisj, hD_card]
    omega
  obtain ⟨C, hC_sub, hC_card⟩ := hex_C
  let D_poly : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0 - MvPolynomial.X 1
  let L_poly : MvPolynomial (Fin 2) (ZMod p) := MvPolynomial.X 0 + MvPolynomial.X 1
  let f : MvPolynomial (Fin 2) (ZMod p) :=
    D_poly * ∏ c ∈ C, (L_poly - MvPolynomial.C c)
  obtain ⟨R_rem, hprod, hR_zero, hR_deg⟩ := prod_X_add_X_sub_C_decomp C
  have hf_eq : f = D_poly * L_poly ^ (a + b - 1) + D_poly * R_rem := by
    dsimp [f]
    rw [hprod, hC_card, mul_add]
  have hrem_deg_lt : (D_poly * R_rem).totalDegree < a + b := by
    rcases Nat.eq_zero_or_pos #C with hC0 | hCpos
    · rw [hR_zero hC0, mul_zero, MvPolynomial.totalDegree_zero]
      omega
    · refine lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _) ?_
      have hD : D_poly.totalDegree ≤ 1 := totalDegree_X_sub_X_le
      have hR : R_rem.totalDegree ≤ #C - 1 := hR_deg hCpos
      omega
  have hcoeff_rem : (D_poly * R_rem).coeff (pairExp a b) = 0 := by
    apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
    change (D_poly * R_rem).totalDegree < (pairExp a b).degree
    rwa [pairExp_degree]
  have hcoeff_top : (D_poly * L_poly ^ (a + b - 1)).coeff (pairExp a b) ≠ 0 := by
    rw [coeff_X_sub_X_mul_add_pow ha_pos]
    exact catalan_diff_ne_zero_mod_prime hp hab hap habp
  have hcoeff_f : f.coeff (pairExp a b) ≠ 0 := by
    have hadd : f.coeff (pairExp a b) =
        (D_poly * L_poly ^ (a + b - 1)).coeff (pairExp a b) +
          (D_poly * R_rem).coeff (pairExp a b) := by
      rw [hf_eq]
      rfl
    rw [hadd, hcoeff_rem, add_zero]
    exact hcoeff_top
  have hdeg_le : f.totalDegree ≤ a + b := by
    rw [hf_eq]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ hrem_deg_lt.le)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hD : D_poly.totalDegree ≤ 1 := totalDegree_X_sub_X_le
    have hL : (L_poly ^ (a + b - 1)).totalDegree ≤ a + b - 1 := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hL1 : L_poly.totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_) <;>
          exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left _ hL1).trans (by simp)
    omega
  have hdeg_ge : a + b ≤ f.totalDegree := by
    rw [← pairExp_degree a b]
    exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_f)
  have hdeg_eq : f.totalDegree = (pairExp a b).degree := by
    rw [pairExp_degree]
    omega
  let S : Fin 2 → Finset (ZMod p) := ![A, B]
  have htS : ∀ i : Fin 2, pairExp a b i < #(S i) := by
    intro i
    fin_cases i
    · change pairExp a b 0 < #A
      rw [pairExp_apply_zero]
      omega
    · change pairExp a b 1 < #B
      rw [pairExp_apply_one]
      omega
  obtain ⟨x, hx, hfx⟩ :=
    MvPolynomial.exists_eval_ne_zero_of_totalDegree_eq hcoeff_f hdeg_eq S htS
  apply hfx
  have hx0 : x 0 ∈ A := by simpa [S] using hx 0
  have hx1 : x 1 ∈ B := by simpa [S] using hx 1
  dsimp [f, D_poly, L_poly]
  simp only [map_mul, map_sub, map_add, map_prod, MvPolynomial.eval_X, MvPolynomial.eval_C]
  by_cases hxeq : x 0 = x 1
  · simp [hxeq]
  · have hmem_C : x 0 + x 1 ∈ C := hC_sub (Finset.add_mem_restrictedAdd hx0 hx1 hxeq)
    rw [Finset.prod_eq_zero hmem_C (by simp), mul_zero]

end PolynomialHelpers

/-! ### 4. Alon–Nathanson–Ruzsa and Dias da Silva–Hamidoune Theorems -/

/-- **Alon–Nathanson–Ruzsa unequal-cardinality Erdős–Heilbronn theorem (1995)**:
for a prime `p` and nonempty subsets `A, B : Finset (ZMod p)` with `#A ≠ #B`,
`min p (#A + #B - 2) ≤ #(A.restrictedAdd B)`. -/
theorem erdos_heilbronn_ne_card {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hne : #A ≠ #B) :
    min p (#A + #B - 2) ≤ #(A.restrictedAdd B) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  wlog hlt : #B < #A generalizing A B
  · have hAB : #A < #B := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hne
    rw [Finset.restrictedAdd_comm, Nat.add_comm #A #B]
    exact this hB hA hne.symm hAB
  rcases le_or_gt (#A + #B - 2) p with hle | hgt
  · rw [min_eq_right hle]
    exact erdos_heilbronn_ne_card_le_prime hp hB hlt hle
  · rw [min_eq_left hgt.le]
    have hA_le_p : #A ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
    by_cases hAp : #A = p
    · obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq (s := B) (n := 2) (by omega)
      have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
      have hstep := erdos_heilbronn_ne_card_le_prime hp hB'_ne (A := A) (by omega) (by omega)
      have hmono : #(A.restrictedAdd B') ≤ #(A.restrictedAdd B) :=
        Finset.card_le_card (Finset.restrictedAdd_subset_restrictedAdd_left A hB'_sub)
      omega
    · let b' : ℕ := p + 2 - #A
      have hb'_le : b' ≤ #B := by omega
      by_cases heq : b' = #A
      · rcases hp.eq_two_or_odd' with rfl | hodd
        · omega
        · exfalso
          have h2 : p % 2 = 1 := Nat.odd_iff.mp hodd
          omega
      · obtain ⟨B', hB'_sub, hB'_card⟩ := Finset.exists_subset_card_eq hb'_le
        have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
        have hmono : #(A.restrictedAdd B') ≤ #(A.restrictedAdd B) :=
          Finset.card_le_card (Finset.restrictedAdd_subset_restrictedAdd_left A hB'_sub)
        rcases lt_trichotomy #B' #A with hlt' | heq' | hgt'
        · have hstep := erdos_heilbronn_ne_card_le_prime hp hB'_ne hlt' (by omega)
          omega
        · exact (heq (hB'_card.symm.trans heq')).elim
        · have hstep := erdos_heilbronn_ne_card_le_prime hp hA hgt' (by omega)
          rw [Finset.restrictedAdd_comm] at hstep
          omega

/-- Disjunctive full-coverage form of `ZMod.erdos_heilbronn_ne_card`. -/
theorem restrictedAdd_eq_univ_or_card_ge_of_ne_card {p : ℕ} [NeZero p] (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) (hne : #A ≠ #B) :
    A.restrictedAdd B = Finset.univ ∨ #A + #B - 2 ≤ #(A.restrictedAdd B) := by
  have h := erdos_heilbronn_ne_card hp hA hB hne
  rcases le_or_gt p (#A + #B - 2) with hp_le | hp_gt
  · left
    have hle : #(A.restrictedAdd B) ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    rw [min_eq_left hp_le] at h
    exact Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  · right
    rwa [min_eq_right hp_gt.le] at h

/-- **Alon–Nathanson–Ruzsa two-set Erdős–Heilbronn theorem (1995)**:
for a prime `p` and nonempty subsets `A, B : Finset (ZMod p)`,
`min p (#A + #B - 3) ≤ #(A.restrictedAdd B)`. -/
theorem erdos_heilbronn_two {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (#A + #B - 3) ≤ #(A.restrictedAdd B) := by
  by_cases hne : #A ≠ #B
  · exact (min_le_min_left p (by omega : #A + #B - 3 ≤ #A + #B - 2)).trans
      (erdos_heilbronn_ne_card hp hA hB hne)
  · push Not at hne
    rcases lt_or_ge #A 2 with hA1 | hA2
    · have hsub : #A + #B - 3 = 0 := by omega
      simp [hsub]
    · obtain ⟨x, hx⟩ := hA
      let A' : Finset (ZMod p) := A.erase x
      have hA'_card : #A' = #A - 1 := Finset.card_erase_of_mem hx
      have hA'_ne : A'.Nonempty := Finset.card_pos.mp (by omega)
      have hne' : #A' ≠ #B := by omega
      have hstep := erdos_heilbronn_ne_card hp hA'_ne hB hne'
      have hmono : #(A'.restrictedAdd B) ≤ #(A.restrictedAdd B) :=
        Finset.card_le_card
          (Finset.restrictedAdd_subset_restrictedAdd_right B (Finset.erase_subset x A))
      have hsum_eq : #A' + #B - 2 = #A + #B - 3 := by omega
      rw [← hsum_eq]
      exact hstep.trans hmono

/-- Disjunctive full-coverage form of `ZMod.erdos_heilbronn_two` on `Set (ZMod p)` coercions
(avoiding any explicit `[NeZero p]` binder since `hp : p.Prime` supplies `p ≠ 0`). -/
theorem coe_restrictedAdd_eq_univ_or_card_ge {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ((A.restrictedAdd B : Finset (ZMod p)) : Set (ZMod p)) = Set.univ ∨
      #A + #B - 3 ≤ #(A.restrictedAdd B) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := erdos_heilbronn_two hp hA hB
  rcases le_or_gt p (#A + #B - 3) with hp_le | hp_gt
  · left
    have hle : #(A.restrictedAdd B) ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    rw [min_eq_left hp_le] at h
    exact Finset.coe_eq_univ.mpr (Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega))
  · right
    rwa [min_eq_right hp_gt.le] at h

/-- Disjunctive full-coverage form of `ZMod.erdos_heilbronn_two` on `Finset (ZMod p)`. -/
theorem restrictedAdd_eq_univ_or_card_ge {p : ℕ} [NeZero p] (hp : p.Prime)
    {A B : Finset (ZMod p)} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.restrictedAdd B = Finset.univ ∨ #A + #B - 3 ≤ #(A.restrictedAdd B) := by
  simpa only [Finset.coe_eq_univ] using coe_restrictedAdd_eq_univ_or_card_ge hp hA hB

/-- Set-level two-set Erdős–Heilbronn theorem in `ZMod p`. -/
theorem restrictedAdd_set_eq_univ_or_ncard_ge {p : ℕ} (hp : p.Prime) {A B : Set (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    A.restrictedAdd B = Set.univ ∨ A.ncard + B.ncard - 3 ≤ (A.restrictedAdd B).ncard := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let Af : Finset (ZMod p) := A.toFinset
  let Bf : Finset (ZMod p) := B.toFinset
  have hAf : Af.Nonempty := Set.toFinset_nonempty.mpr hA
  have hBf : Bf.Nonempty := Set.toFinset_nonempty.mpr hB
  have hcoe : ((Af.restrictedAdd Bf : Finset (ZMod p)) : Set (ZMod p)) = A.restrictedAdd B := by
    simp [Af, Bf]
  rcases restrictedAdd_eq_univ_or_card_ge hp hAf hBf with huniv | hcard
  · left
    rw [← hcoe, huniv, Finset.coe_univ]
  · right
    rw [← hcoe, Set.ncard_coe_finset]
    simpa [Af, Bf, Set.ncard_eq_toFinset_card'] using hcard

/-- **Dias da Silva–Hamidoune theorem (1994)** (the Erdős–Heilbronn conjecture for prime fields):
for any prime `p` and any `A : Finset (ZMod p)`,
`min p (2 * #A - 3) ≤ #(A.restrictedAdd A)`. -/
theorem erdos_heilbronn {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) :
    min p (2 * #A - 3) ≤ #(A.restrictedAdd A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · simpa [two_mul] using erdos_heilbronn_two hp hA hA

/-- Disjunctive Set-coercion form of the Dias da Silva–Hamidoune theorem. -/
theorem coe_restrictedAdd_self_eq_univ_or_card_ge {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) :
    ((A.restrictedAdd A : Finset (ZMod p)) : Set (ZMod p)) = Set.univ ∨
      2 * #A - 3 ≤ #(A.restrictedAdd A) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := erdos_heilbronn hp A
  rcases le_or_gt p (2 * #A - 3) with hp_le | hp_gt
  · left
    have hle : #(A.restrictedAdd A) ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    rw [min_eq_left hp_le] at h
    exact Finset.coe_eq_univ.mpr (Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega))
  · right
    rwa [min_eq_right hp_gt.le] at h

/-- Disjunctive Finset form of the Dias da Silva–Hamidoune theorem: for prime `p` and
`A : Finset (ZMod p)`, either `A.restrictedAdd A = Finset.univ` or
`2 * #A - 3 ≤ #(A.restrictedAdd A)`. -/
theorem restrictedAdd_self_eq_univ_or_card_ge {p : ℕ} [NeZero p] (hp : p.Prime)
    (A : Finset (ZMod p)) :
    A.restrictedAdd A = Finset.univ ∨ 2 * #A - 3 ≤ #(A.restrictedAdd A) := by
  simpa only [Finset.coe_eq_univ] using coe_restrictedAdd_self_eq_univ_or_card_ge hp A

/-- Disjunctive Set form of the Dias da Silva–Hamidoune theorem: for prime `p` and any subset
`A : Set (ZMod p)`, either `A.restrictedAdd A = Set.univ` or
`2 * A.ncard - 3 ≤ (A.restrictedAdd A).ncard`. -/
theorem restrictedAdd_self_set_eq_univ_or_ncard_ge {p : ℕ} (hp : p.Prime) (A : Set (ZMod p)) :
    A.restrictedAdd A = Set.univ ∨ 2 * A.ncard - 3 ≤ (A.restrictedAdd A).ncard := by
  have : NeZero p := ⟨hp.ne_zero⟩
  classical
  let Af : Finset (ZMod p) := A.toFinset
  have hcoe : ((Af.restrictedAdd Af : Finset (ZMod p)) : Set (ZMod p)) = A.restrictedAdd A := by
    simp [Af]
  rcases restrictedAdd_self_eq_univ_or_card_ge hp Af with huniv | hcard
  · left
    rw [← hcoe, huniv, Finset.coe_univ]
  · right
    rw [← hcoe, Set.ncard_coe_finset]
    simpa [Af, Set.ncard_eq_toFinset_card'] using hcard

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

/-- **Arithmetic-progression sharpness witness in `ZMod 7`**:
for `A = {0, 1, 2} ⊆ ZMod 7`, `#A = 3` and `A.restrictedAdd A = {1, 2, 3}` has cardinality
`3 = 2 * #A - 3` (strictly smaller than `#(A + A) = 5 = 2 * #A - 1`). -/
theorem card_restrictedAdd_ap_three_mod_seven :
    (({0, 1, 2} : Finset (ZMod 7)).restrictedAdd {0, 1, 2}) = {1, 2, 3} ∧
      #(({0, 1, 2} : Finset (ZMod 7)).restrictedAdd {0, 1, 2}) = 3 ∧
      #( ({0, 1, 2} : Finset (ZMod 7)) + {0, 1, 2} ) = 5 := by
  decide

/-- **Singleton boundary witness in `ZMod 7`**:
a singleton `A = {2} ⊆ ZMod 7` satisfies `A.restrictedAdd A = ∅` (`#(A.restrictedAdd A) = 0`),
demonstrating why `2 * #A - 3` vanishes at `#A = 1`. -/
theorem card_restrictedAdd_singleton_mod_seven :
    (({2} : Finset (ZMod 7)).restrictedAdd {2}) = ∅ ∧
      #(({2} : Finset (ZMod 7)).restrictedAdd {2}) = 0 := by
  decide

/-- **Unequal-cardinality sharpness witness in `ZMod 7`**:
for `A = {0, 1, 2}` and `B = {0, 1}` in `ZMod 7`, `#A = 3 ≠ 2 = #B` and
`A.restrictedAdd B = {1, 2, 3}` has cardinality `3 = #A + #B - 2`, matching
`ZMod.erdos_heilbronn_ne_card` with equality. -/
theorem card_restrictedAdd_unequal_mod_seven :
    (({0, 1, 2} : Finset (ZMod 7)).restrictedAdd {0, 1}) = {1, 2, 3} ∧
      #(({0, 1, 2} : Finset (ZMod 7)).restrictedAdd {0, 1}) = 3 := by
  decide

/-- **Composite-modulus counterexample in `ZMod 8`**:
for the subgroup `A = {0, 2, 4, 6} ⊆ ZMod 8` (`#A = 4`), `A.restrictedAdd A = {0, 2, 4, 6}` has
cardinality `4 < 5 = min 8 (2 * #A - 3)`, showing that `p.Prime` is essential in
`ZMod.erdos_heilbronn`. -/
theorem card_restrictedAdd_even_mod_eight :
    #({0, 2, 4, 6} : Finset (ZMod 8)) = 4 ∧
      #(({0, 2, 4, 6} : Finset (ZMod 8)).restrictedAdd {0, 2, 4, 6}) = 4 ∧
      #(({0, 2, 4, 6} : Finset (ZMod 8)).restrictedAdd {0, 2, 4, 6}) <
        min 8 (2 * #({0, 2, 4, 6} : Finset (ZMod 8)) - 3) := by
  decide

end ZMod
