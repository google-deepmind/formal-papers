module

public import PaperLib.Combinatorics.Additive.PerfectComplement
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Int.Interval
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Disjoint Difference Sets, Extremal Counting Bounds, and Mixed-Radix Density

This module develops the theory of disjoint difference sets (in the sense of Erdős and Freud),
interval and block-packing counting bounds on `Set ℕ`, the Erdős–Freud asymptotic functionals
`Set.erdosFreudSP` and `Set.erdosFreudIN`, and shifted prefix counting estimates for mixed-radix
Cantor complements:

1. **Disjoint difference sets (`Set.AreDisjointDiffSets`)**: pairs `(A, B)` of subsets of an
   additive magma/monoid/group satisfying `a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂`, equivalence with
   injectivity of addition and subtraction on `A ×ˢ B`, `(A - A) ∩ (B - B) = {0}` for nonempty
   subsets of an abelian group, translation invariance under `+ᵥ`, representation characterization
   `sumRepCount A B n ≤ 1` on `Set ℕ`, and embedding of `Set.IsPerfectAdditiveComplement`.
2. **Interval counting and block-packing bounds**: half-open real interval difference formula for
   `Set.realCount`, single-block sum and difference bounds, disjoint-union product-block bounds,
   and the global bounds `A.natCount n * B.natCount n ≤ 2 * n + 1` and
   `A.realCount x * B.realCount x ≤ 2 * x + 1`.
3. **Erdős–Freud functionals (`Set.erdosFreudSP`, `Set.erdosFreudIN`)**: symmetry, boundedness and
   coboundedness guards for `Filter.limsup` and `Filter.liminf`, the inequalities
   `0 ≤ erdosFreudIN A B ≤ √2`, `(erdosFreudIN A B) ^ 2 ≤ erdosFreudSP A B ≤ 2`, and sequential
   limit transfer lemmas.
4. **Mixed-radix shifted prefix counting**: the bound `mixedRadixEvenPrefixMax m k < mixedRadixProd`
   at `2 * k - 1`, exact counts of `Set.mixedRadixEvenSet` and `Set.mixedRadixOddSet` at
   `y_k = mixedRadixEvenPrefixMax m k + mixedRadixProd m (2 * k)` and `2 * y_k`, and the
   Fang–Sándor interval lower bound on `[y_k, 2 * P_{2k-1} + P_{2k}]`.

## Main declarations

- `Set.AreDisjointDiffSets`, `Set.areDisjointDiffSets_def`, `Set.areDisjointDiffSets_iff`,
  `Set.AreDisjointDiffSets.symm`, `Set.areDisjointDiffSets_comm`, `Set.AreDisjointDiffSets.mono`,
  `Set.areDisjointDiffSets_empty_left`, `Set.areDisjointDiffSets_empty_right`,
  `Set.areDisjointDiffSets_singleton_left`, `Set.areDisjointDiffSets_singleton_right`,
  `Set.areDisjointDiffSets_iff_injOn_add`, `Set.areDisjointDiffSets_iff_injOn_sub`,
  `Set.areDisjointDiffSets_iff_sub_inter_eq_singleton`, `Set.areDisjointDiffSets_vadd`,
  `Set.areDisjointDiffSets_iff_forall_sumRepCount_le_one`,
  `Set.areDisjointDiffSets_iff_injOn_int_sub`,
  `Set.areDisjointDiffSets_iff_int_sub_inter_eq_singleton`,
  `Set.IsPerfectAdditiveComplement.areDisjointDiffSets`,
  `Set.areDisjointDiffSets_mixedRadixEvenSet_oddSet`: disjoint difference sets and basic
  characterizations.
- `Set.areDisjointDiffSets_pair_zero_two_zero_one`, `Set.not_areDisjointDiffSets_triple_pair`:
  concrete positive and negative witnesses on `Set ℕ`.
- `Set.realCount_sub_realCount_eq_ncard_Ioc`,
  `Set.AreDisjointDiffSets.ncard_mul_ncard_le_of_sum_Icc`,
  `Set.AreDisjointDiffSets.ncard_mul_ncard_le_of_diff_Icc`,
  `Set.AreDisjointDiffSets.sum_ncard_mul_ncard_le_of_sum_mem_Icc`,
  `Set.AreDisjointDiffSets.sum_ncard_mul_ncard_le_of_diff_mem_Icc`,
  `Set.AreDisjointDiffSets.natCount_mul_natCount_le`,
  `Set.AreDisjointDiffSets.realCount_mul_realCount_le`: counting and block-packing bounds.
- `Set.erdosFreudSP`, `Set.erdosFreudSP_def`, `Set.erdosFreudIN`, `Set.erdosFreudIN_def`,
  `Set.erdosFreudSP_comm`, `Set.erdosFreudIN_comm`,
  `Set.AreDisjointDiffSets.isBoundedUnder_prod_div`,
  `Set.AreDisjointDiffSets.isCoboundedUnder_prod_div`,
  `Set.AreDisjointDiffSets.isBoundedUnder_min_div_sqrt`,
  `Set.AreDisjointDiffSets.isCoboundedUnder_min_div_sqrt`,
  `Set.AreDisjointDiffSets.erdosFreudSP_nonneg`, `Set.AreDisjointDiffSets.erdosFreudSP_le_two`,
  `Set.AreDisjointDiffSets.erdosFreudIN_nonneg`,
  `Set.AreDisjointDiffSets.erdosFreudIN_le_sqrt_two`,
  `Set.AreDisjointDiffSets.erdosFreudIN_sq_le_erdosFreudSP`,
  `Set.AreDisjointDiffSets.le_erdosFreudSP_of_tendsto`,
  `Set.AreDisjointDiffSets.erdosFreudSP_eq_two_of_tendsto`: Erdős–Freud functionals and bounds.
- `Nat.mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred`,
  `Set.natCount_mixedRadixEvenSet_prefixMax_add_prod`,
  `Set.natCount_mixedRadixOddSet_prefixMax_add_prod`,
  `Set.natCount_mixedRadixEvenSet_two_mul_prefixMax_add_prod`,
  `Set.natCount_mixedRadixOddSet_two_mul_prefixMax_add_prod`,
  `Set.mixedRadix_prod_div_ge_of_mem_Icc`: shifted prefix counting and Fang–Sándor interval bound.

## References

* Jin-Hui Fang, Csaba Sándor, *On disjoint sets*, arXiv:2208.11357 (2022) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Set

/-! ### 1. Disjoint difference sets and injectivity characterizations -/

section DisjointDiffSets

/-- `A.AreDisjointDiffSets B` holds when every sum `a + b` with `a ∈ A` and `b ∈ B` arises from
at most one pair `(a, b) ∈ A ×ˢ B`. -/
@[expose]
def AreDisjointDiffSets {α : Type*} [Add α] (A B : Set α) : Prop :=
  ∀ ⦃a₁⦄, a₁ ∈ A → ∀ ⦃a₂⦄, a₂ ∈ A → ∀ ⦃b₁⦄, b₁ ∈ B → ∀ ⦃b₂⦄, b₂ ∈ B →
    a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Definitional unfolding of `Set.AreDisjointDiffSets`. -/
theorem areDisjointDiffSets_def {α : Type*} [Add α] (A B : Set α) :
    A.AreDisjointDiffSets B =
      (∀ ⦃a₁⦄, a₁ ∈ A → ∀ ⦃a₂⦄, a₂ ∈ A → ∀ ⦃b₁⦄, b₁ ∈ B → ∀ ⦃b₂⦄, b₂ ∈ B →
        a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂) := rfl

/-- Explicit pair-uniqueness characterization of `Set.AreDisjointDiffSets`. -/
theorem areDisjointDiffSets_iff {α : Type*} [Add α] {A B : Set α} :
    A.AreDisjointDiffSets B ↔
      ∀ ⦃a₁⦄, a₁ ∈ A → ∀ ⦃a₂⦄, a₂ ∈ A → ∀ ⦃b₁⦄, b₁ ∈ B → ∀ ⦃b₂⦄, b₂ ∈ B →
        a₁ + b₁ = a₂ + b₂ → a₁ = a₂ ∧ b₁ = b₂ := Iff.rfl

/-- Symmetry of `Set.AreDisjointDiffSets` in a commutative additive magma. -/
theorem AreDisjointDiffSets.symm {α : Type*} [AddCommMagma α] {A B : Set α}
    (h : A.AreDisjointDiffSets B) : B.AreDisjointDiffSets A := by
  intro b₁ hb₁ b₂ hb₂ a₁ ha₁ a₂ ha₂ heq
  have h' := h ha₁ ha₂ hb₁ hb₂ (by rw [add_comm a₁ b₁, add_comm a₂ b₂]; exact heq)
  exact ⟨h'.2, h'.1⟩

/-- Commutativity equivalence for `Set.AreDisjointDiffSets` in a commutative additive magma. -/
theorem areDisjointDiffSets_comm {α : Type*} [AddCommMagma α] (A B : Set α) :
    A.AreDisjointDiffSets B ↔ B.AreDisjointDiffSets A :=
  ⟨AreDisjointDiffSets.symm, AreDisjointDiffSets.symm⟩

/-- Downward monotonicity of `Set.AreDisjointDiffSets` in both set arguments. -/
theorem AreDisjointDiffSets.mono {α : Type*} [Add α] {A A' B B' : Set α}
    (h : A.AreDisjointDiffSets B) (hA : A' ⊆ A) (hB : B' ⊆ B) :
    A'.AreDisjointDiffSets B' :=
  fun _ ha₁ _ ha₂ _ hb₁ _ hb₂ heq ↦ h (hA ha₁) (hA ha₂) (hB hb₁) (hB hb₂) heq

/-- The empty set has disjoint differences with every set on the right. -/
@[simp]
theorem areDisjointDiffSets_empty_left {α : Type*} [Add α] (B : Set α) :
    (∅ : Set α).AreDisjointDiffSets B :=
  fun _ ha ↦ ha.elim

/-- Every set has disjoint differences with the empty set on the right. -/
@[simp]
theorem areDisjointDiffSets_empty_right {α : Type*} [Add α] (A : Set α) :
    A.AreDisjointDiffSets (∅ : Set α) :=
  fun _ _ _ _ _ hb ↦ hb.elim

/-- Any singleton has disjoint differences with every set on the right under left cancellation. -/
@[simp]
theorem areDisjointDiffSets_singleton_left {α : Type*} [Add α] [IsLeftCancelAdd α]
    (a : α) (B : Set α) :
    ({a} : Set α).AreDisjointDiffSets B := by
  rintro _ rfl _ rfl _ _ _ _ heq
  exact ⟨rfl, add_left_cancel heq⟩

/-- Every set has disjoint differences with any singleton on the right under right cancellation. -/
@[simp]
theorem areDisjointDiffSets_singleton_right {α : Type*} [Add α] [IsRightCancelAdd α]
    (A : Set α) (b : α) :
    A.AreDisjointDiffSets {b} := by
  rintro _ _ _ _ _ rfl _ rfl heq
  exact ⟨add_right_cancel heq, rfl⟩

/-- `A.AreDisjointDiffSets B` holds if and only if addition is injective on `A ×ˢ B`. -/
theorem areDisjointDiffSets_iff_injOn_add {α : Type*} [Add α] {A B : Set α} :
    A.AreDisjointDiffSets B ↔ Set.InjOn (fun p : α × α ↦ p.1 + p.2) (A ×ˢ B) := by
  refine ⟨fun h p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  · have h12 := h hp₁.1 hp₂.1 hp₁.2 hp₂.2 heq
    exact Prod.ext h12.1 h12.2
  · exact Prod.ext_iff.mp (h (x₁ := (a₁, b₁)) (x₂ := (a₂, b₂)) ⟨ha₁, hb₁⟩ ⟨ha₂, hb₂⟩ heq)

/-- In an abelian group, `A.AreDisjointDiffSets B` holds if and only if subtraction is injective on
`A ×ˢ B`. -/
theorem areDisjointDiffSets_iff_injOn_sub {G : Type*} [AddCommGroup G] {A B : Set G} :
    A.AreDisjointDiffSets B ↔ Set.InjOn (fun p : G × G ↦ p.1 - p.2) (A ×ˢ B) := by
  refine ⟨fun h p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  · have hadd : p₁.1 + p₂.2 = p₂.1 + p₁.2 := sub_eq_sub_iff_add_eq_add.mp heq
    obtain ⟨h1, h2⟩ := h hp₁.1 hp₂.1 hp₂.2 hp₁.2 hadd
    exact Prod.ext h1 h2.symm
  · have hsub : a₁ - b₂ = a₂ - b₁ := sub_eq_sub_iff_add_eq_add.mpr heq
    have hp := Prod.ext_iff.mp (h (x₁ := (a₁, b₂)) (x₂ := (a₂, b₁)) ⟨ha₁, hb₂⟩ ⟨ha₂, hb₁⟩ hsub)
    exact ⟨hp.1, hp.2.symm⟩

/-- For nonempty subsets `A, B` of an abelian group, `A.AreDisjointDiffSets B` is equivalent to
`(A - A) ∩ (B - B) = {0}`. -/
theorem areDisjointDiffSets_iff_sub_inter_eq_singleton {G : Type*} [AddCommGroup G]
    {A B : Set G} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.AreDisjointDiffSets B ↔ (A - A) ∩ (B - B) = {0} := by
  constructor
  · intro h
    ext d
    simp only [Set.mem_inter_iff, Set.mem_sub, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₁, hb₁, b₂, hb₂, hb⟩⟩
      have hadd : a₁ + b₂ = a₂ + b₁ := by
        calc a₁ + b₂ = (a₁ - a₂ + a₂) + b₂ := by abel
          _ = (b₁ - b₂ + a₂) + b₂ := by rw [hb]
          _ = a₂ + b₁ := by abel
      obtain ⟨rfl, _⟩ := h ha₁ ha₂ hb₂ hb₁ hadd
      exact sub_self a₁
    · rintro rfl
      obtain ⟨a, ha⟩ := hA
      obtain ⟨b, hb⟩ := hB
      exact ⟨⟨a, ha, a, ha, sub_self a⟩, ⟨b, hb, b, hb, sub_self b⟩⟩
  · intro hinter a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    have hsub : a₁ - a₂ = b₂ - b₁ := eq_sub_of_add_eq (by
      calc a₁ - a₂ + b₁ = a₁ + b₁ - a₂ := sub_add_eq_add_sub a₁ a₂ b₁
        _ = a₂ + b₂ - a₂ := by rw [heq]
        _ = b₂ := add_sub_cancel_left a₂ b₂)
    have hd : a₁ - a₂ ∈ (A - A) ∩ (B - B) :=
      ⟨⟨a₁, ha₁, a₂, ha₂, rfl⟩, ⟨b₂, hb₂, b₁, hb₁, hsub.symm⟩⟩
    rw [hinter, Set.mem_singleton_iff] at hd
    have ha : a₁ = a₂ := sub_eq_zero.mp hd
    subst ha
    exact ⟨rfl, add_left_cancel heq⟩

/-- Translation invariance of `Set.AreDisjointDiffSets` in an abelian group. -/
@[simp]
theorem areDisjointDiffSets_vadd {G : Type*} [AddCommGroup G] (g h : G) (A B : Set G) :
    (g +ᵥ A).AreDisjointDiffSets (h +ᵥ B) ↔ A.AreDisjointDiffSets B := by
  constructor
  · intro htr a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    have h1 := htr (Set.vadd_mem_vadd_set ha₁) (Set.vadd_mem_vadd_set ha₂)
      (Set.vadd_mem_vadd_set hb₁) (Set.vadd_mem_vadd_set hb₂) (by
        simp only [vadd_eq_add]
        calc g + a₁ + (h + b₁) = (g + h) + (a₁ + b₁) := by abel
          _ = (g + h) + (a₂ + b₂) := by rw [heq]
          _ = g + a₂ + (h + b₂) := by abel)
    simp only [vadd_eq_add, add_right_inj] at h1
    exact h1
  · rintro hAB _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ heq
    have hadd : a₁ + b₁ = a₂ + b₂ := by
      apply add_left_cancel (a := g + h)
      simpa only [vadd_eq_add, add_add_add_comm] using heq
    obtain ⟨rfl, rfl⟩ := hAB ha₁ ha₂ hb₁ hb₂ hadd
    exact ⟨rfl, rfl⟩

/-- On `Set ℕ`, `A.AreDisjointDiffSets B` holds if and only if `sumRepCount A B n ≤ 1` for every
`n : ℕ`. -/
theorem areDisjointDiffSets_iff_forall_sumRepCount_le_one {A B : Set ℕ} :
    A.AreDisjointDiffSets B ↔ ∀ n : ℕ, sumRepCount A B n ≤ 1 := by
  have hfin : ∀ n : ℕ, {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}.Finite := fun n ↦
    ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset fun ⟨_, _⟩ ⟨_, _, hab⟩ ↦
      ⟨by simp only [Set.mem_Iic]; omega, by simp only [Set.mem_Iic]; omega⟩
  constructor
  · intro h n
    rw [sumRepCount_def, Set.ncard_le_one_iff (hfin n)]
    intro p₁ p₂ hp₁ hp₂
    have h12 := h hp₁.1 hp₂.1 hp₁.2.1 hp₂.2.1 (hp₁.2.2.trans hp₂.2.2.symm)
    exact Prod.ext h12.1 h12.2
  · intro h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    have hcard := h (a₁ + b₁)
    rw [sumRepCount_def, Set.ncard_le_one_iff (hfin (a₁ + b₁))] at hcard
    exact Prod.ext_iff.mp
      (hcard (a := (a₁, b₁)) (b := (a₂, b₂)) ⟨ha₁, hb₁, rfl⟩ ⟨ha₂, hb₂, heq.symm⟩)

/-- On `Set ℕ`, `A.AreDisjointDiffSets B` holds if and only if the integer difference map
`(a, b) ↦ (a : ℤ) - (b : ℤ)` is injective on `A ×ˢ B`. -/
theorem areDisjointDiffSets_iff_injOn_int_sub {A B : Set ℕ} :
    A.AreDisjointDiffSets B ↔
      Set.InjOn (fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) (A ×ˢ B) := by
  refine ⟨fun h p₁ hp₁ p₂ hp₂ heq ↦ ?_, fun h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq ↦ ?_⟩
  · dsimp only at heq
    obtain ⟨h1, h2⟩ := h hp₁.1 hp₂.1 hp₂.2 hp₁.2 (by omega)
    exact Prod.ext h1 h2.symm
  · have hp := Prod.ext_iff.mp
      (h (x₁ := (a₁, b₂)) (x₂ := (a₂, b₁)) ⟨ha₁, hb₂⟩ ⟨ha₂, hb₁⟩ (by dsimp only; omega))
    exact ⟨hp.1, hp.2.symm⟩

private lemma areDisjointDiffSets_natCast_iff {A B : Set ℕ} :
    (((↑) : ℕ → ℤ) '' A).AreDisjointDiffSets (((↑) : ℕ → ℤ) '' B) ↔
      A.AreDisjointDiffSets B := by
  constructor
  · intro h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
    have hcast := h (Set.mem_image_of_mem _ ha₁) (Set.mem_image_of_mem _ ha₂)
      (Set.mem_image_of_mem _ hb₁) (Set.mem_image_of_mem _ hb₂) (by exact_mod_cast heq)
    exact ⟨Nat.cast_injective hcast.1, Nat.cast_injective hcast.2⟩
  · rintro h _ ⟨a₁, ha₁, rfl⟩ _ ⟨a₂, ha₂, rfl⟩ _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ heq
    obtain ⟨rfl, rfl⟩ := h ha₁ ha₂ hb₁ hb₂ (by exact_mod_cast heq)
    exact ⟨rfl, rfl⟩

/-- For nonempty subsets `A, B ⊆ ℕ`, `A.AreDisjointDiffSets B` is equivalent to the `ℤ`-difference
intersection `((↑) '' A - (↑) '' A) ∩ ((↑) '' B - (↑) '' B) = {0}`. -/
theorem areDisjointDiffSets_iff_int_sub_inter_eq_singleton {A B : Set ℕ}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    A.AreDisjointDiffSets B ↔
      ((((↑) : ℕ → ℤ) '' A) - (((↑) : ℕ → ℤ) '' A)) ∩
        ((((↑) : ℕ → ℤ) '' B) - (((↑) : ℕ → ℤ) '' B)) = {0} := by
  rw [← areDisjointDiffSets_natCast_iff]
  exact areDisjointDiffSets_iff_sub_inter_eq_singleton (hA.image _) (hB.image _)

/-- Every perfect additive complement pair on `Set ℕ` has disjoint differences. -/
theorem IsPerfectAdditiveComplement.areDisjointDiffSets {A B : Set ℕ}
    (h : A.IsPerfectAdditiveComplement B) : A.AreDisjointDiffSets B := by
  rw [areDisjointDiffSets_iff_forall_sumRepCount_le_one]
  intro n
  rw [isPerfectAdditiveComplement_def] at h
  rw [h n]

/-- The even and odd mixed-radix Cantor sets `mixedRadixEvenSet m` and `mixedRadixOddSet m` have
disjoint differences whenever `∀ i, 2 ≤ m i`. -/
theorem areDisjointDiffSets_mixedRadixEvenSet_oddSet {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (mixedRadixEvenSet m).AreDisjointDiffSets (mixedRadixOddSet m) :=
  (isPerfectAdditiveComplement_mixedRadixEvenSet_oddSet hm).areDisjointDiffSets

/-- Positive witness: `{0, 2}` and `{0, 1}` have disjoint differences in `ℕ`. -/
theorem areDisjointDiffSets_pair_zero_two_zero_one :
    ({0, 2} : Set ℕ).AreDisjointDiffSets {0, 1} := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ heq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₁ ha₂ hb₁ hb₂
  omega

/-- Negative witness: `{0, 1, 2}` and `{0, 2}` do not have disjoint differences since
`0 + 2 = 2 + 0`. -/
theorem not_areDisjointDiffSets_triple_pair :
    ¬ ({0, 1, 2} : Set ℕ).AreDisjointDiffSets {0, 2} := by
  intro h
  have h02 := h (by simp) (by simp) (by simp) (by simp) (show (0 : ℕ) + 2 = 2 + 0 by rfl)
  omega

end DisjointDiffSets

/-! ### 2. Interval counting and block-packing bounds on `Set ℕ` -/

section CountingBounds

private lemma finite_realCount_le (A : Set ℕ) (y : ℝ) :
    {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ y}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt y
  refine (Set.finite_Iic N).subset fun a ⟨_, hay⟩ ↦ ?_
  exact_mod_cast (lt_of_le_of_lt hay hN).le

/-- Half-open interval counting difference formula
`A.realCount y - A.realCount x = #{a ∈ A | x < a ≤ y}` for `x ≤ y`. -/
theorem realCount_sub_realCount_eq_ncard_Ioc (A : Set ℕ) {x y : ℝ} (hxy : x ≤ y) :
    A.realCount y - A.realCount x = {a : ℕ | a ∈ A ∧ x < (a : ℝ) ∧ (a : ℝ) ≤ y}.ncard := by
  have hpart : {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ y} =
      {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x} ∪ {a : ℕ | a ∈ A ∧ x < (a : ℝ) ∧ (a : ℝ) ≤ y} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · rintro ⟨haA, hay⟩
      rcases le_or_gt (a : ℝ) x with hax | hxa
      · exact Or.inl ⟨haA, hax⟩
      · exact Or.inr ⟨haA, hxa, hay⟩
    · rintro (⟨haA, hax⟩ | ⟨haA, _, hay⟩)
      · exact ⟨haA, hax.trans hxy⟩
      · exact ⟨haA, hay⟩
  have hdisj : Disjoint {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}
      {a : ℕ | a ∈ A ∧ x < (a : ℝ) ∧ (a : ℝ) ≤ y} :=
    Set.disjoint_left.mpr fun _ ⟨_, hax⟩ ⟨_, hxa, _⟩ ↦ (not_le_of_gt hxa) hax
  have hfin1 : {a : ℕ | a ∈ A ∧ (a : ℝ) ≤ x}.Finite := finite_realCount_le A x
  have hfin2 : {a : ℕ | a ∈ A ∧ x < (a : ℝ) ∧ (a : ℝ) ≤ y}.Finite :=
    (finite_realCount_le A y).subset fun _ ⟨haA, _, hay⟩ ↦ ⟨haA, hay⟩
  rw [realCount_def, realCount_def, hpart, Set.ncard_union_eq hdisj hfin1 hfin2]
  omega

private lemma card_biUnion_prod_le_of_injOn {ι α : Type*}
    {s : Finset ι} {S_A S_B : ι → Set ℕ}
    (hSA_fin : ∀ i ∈ s, (S_A i).Finite) (hSB_fin : ∀ i ∈ s, (S_B i).Finite)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ S_A i ×ˢ S_B i)
    {f : ℕ × ℕ → α} {T : Finset α}
    (hmaps : ∀ i ∈ s, ∀ a ∈ S_A i, ∀ b ∈ S_B i, f (a, b) ∈ T)
    (hinj : ∀ i₁ ∈ s, ∀ i₂ ∈ s, ∀ a₁ ∈ S_A i₁, ∀ b₁ ∈ S_B i₁,
      ∀ a₂ ∈ S_A i₂, ∀ b₂ ∈ S_B i₂, f (a₁, b₁) = f (a₂, b₂) → (a₁, b₁) = (a₂, b₂)) :
    ∑ i ∈ s, (S_A i).ncard * (S_B i).ncard ≤ T.card := by
  classical
  let P : ι → Finset (ℕ × ℕ) := fun i ↦
    if hi : i ∈ s then (hSA_fin i hi).toFinset ×ˢ (hSB_fin i hi).toFinset else ∅
  have hP_eq : ∀ i (hi : i ∈ s), P i = (hSA_fin i hi).toFinset ×ˢ (hSB_fin i hi).toFinset :=
    fun i hi ↦ by dsimp only [P]; rw [dite_eq_left_of_eq_true (eq_true hi)]
  have hP_card : ∀ i ∈ s, (P i).card = (S_A i).ncard * (S_B i).ncard := fun i hi ↦ by
    rw [hP_eq i hi, Finset.card_product, ← Set.ncard_eq_toFinset_card _ (hSA_fin i hi),
      ← Set.ncard_eq_toFinset_card _ (hSB_fin i hi)]
  have hP_disj : (s : Set ι).PairwiseDisjoint P := fun i hi j hj hij ↦ by
    change Disjoint (P i) (P j)
    rw [hP_eq i hi, hP_eq j hj, ← Finset.disjoint_coe]
    have hcoe : (((hSA_fin i hi).toFinset ×ˢ (hSB_fin i hi).toFinset : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) = S_A i ×ˢ S_B i := by ext ⟨a, b⟩; simp
    have hcoe' : (((hSA_fin j hj).toFinset ×ˢ (hSB_fin j hj).toFinset : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ)) = S_A j ×ˢ S_B j := by ext ⟨a, b⟩; simp
    rw [hcoe, hcoe']
    exact hdisj hi hj hij
  have hcard_eq : (s.biUnion P).card = ∑ i ∈ s, (S_A i).ncard * (S_B i).ncard := by
    rw [Finset.card_biUnion hP_disj]
    exact Finset.sum_congr rfl hP_card
  rw [← hcard_eq]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp
    obtain ⟨i, his, hip⟩ := hp
    rw [hP_eq i his, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset] at hip
    exact hmaps i his p.1 hip.1 p.2 hip.2
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe, Finset.mem_biUnion] at hp₁ hp₂
    obtain ⟨i₁, hi₁, hp₁⟩ := hp₁
    obtain ⟨i₂, hi₂, hp₂⟩ := hp₂
    rw [hP_eq i₁ hi₁, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset] at hp₁
    rw [hP_eq i₂ hi₂, Finset.mem_product, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset] at hp₂
    exact hinj i₁ hi₁ i₂ hi₂ p₁.1 hp₁.1 p₁.2 hp₁.2 p₂.1 hp₂.1 p₂.2 hp₂.2 heq

/-- Disjoint-union block-packing bound for sums in `[L, R]`: if `S_A i ×ˢ S_B i` are pairwise
disjoint finite subsets of `A ×ˢ B` whose sums all lie in `[L, R]` (`L ≤ R`), then
`∑ i ∈ s, (S_A i).ncard * (S_B i).ncard ≤ R - L + 1`. -/
theorem AreDisjointDiffSets.sum_ncard_mul_ncard_le_of_sum_mem_Icc {ι : Type*}
    {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) {s : Finset ι} {S_A S_B : ι → Set ℕ}
    (hSA : ∀ i ∈ s, S_A i ⊆ A) (hSB : ∀ i ∈ s, S_B i ⊆ B)
    (hSA_fin : ∀ i ∈ s, (S_A i).Finite) (hSB_fin : ∀ i ∈ s, (S_B i).Finite)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ S_A i ×ˢ S_B i)
    {L R : ℕ} (hLR : L ≤ R) (hIcc : ∀ i ∈ s, ∀ a ∈ S_A i, ∀ b ∈ S_B i, a + b ∈ Set.Icc L R) :
    ∑ i ∈ s, (S_A i).ncard * (S_B i).ncard ≤ R - L + 1 := by
  have hle := card_biUnion_prod_le_of_injOn hSA_fin hSB_fin hdisj
    (f := fun p : ℕ × ℕ ↦ p.1 + p.2) (T := Finset.Icc L R)
    (fun i hi a ha b hb ↦ by simpa using hIcc i hi a ha b hb)
    fun i₁ hi₁ i₂ hi₂ a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦
      (areDisjointDiffSets_iff_injOn_add.mp hAB)
        (x₁ := (a₁, b₁)) (x₂ := (a₂, b₂)) ⟨hSA i₁ hi₁ ha₁, hSB i₁ hi₁ hb₁⟩
        ⟨hSA i₂ hi₂ ha₂, hSB i₂ hi₂ hb₂⟩ heq
  rw [Nat.card_Icc, Nat.sub_add_comm hLR] at hle
  exact hle

/-- Disjoint-union block-packing bound for integer differences in `[L, R]`: if `S_A i ×ˢ S_B i`
are pairwise disjoint finite subsets of `A ×ˢ B` whose differences `(a : ℤ) - (b : ℤ)` all lie
in `[L, R]` (`L ≤ R`), then `∑ i ∈ s, ((S_A i).ncard * (S_B i).ncard : ℤ) ≤ R - L + 1`. -/
theorem AreDisjointDiffSets.sum_ncard_mul_ncard_le_of_diff_mem_Icc {ι : Type*}
    {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) {s : Finset ι} {S_A S_B : ι → Set ℕ}
    (hSA : ∀ i ∈ s, S_A i ⊆ A) (hSB : ∀ i ∈ s, S_B i ⊆ B)
    (hSA_fin : ∀ i ∈ s, (S_A i).Finite) (hSB_fin : ∀ i ∈ s, (S_B i).Finite)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ S_A i ×ˢ S_B i)
    {L R : ℤ} (hLR : L ≤ R)
    (hIcc : ∀ i ∈ s, ∀ a ∈ S_A i, ∀ b ∈ S_B i, (a : ℤ) - (b : ℤ) ∈ Set.Icc L R) :
    ∑ i ∈ s, ((S_A i).ncard * (S_B i).ncard : ℤ) ≤ R - L + 1 := by
  have hle := card_biUnion_prod_le_of_injOn hSA_fin hSB_fin hdisj
    (f := fun p : ℕ × ℕ ↦ (p.1 : ℤ) - (p.2 : ℤ)) (T := Finset.Icc L R)
    (fun i hi a ha b hb ↦ by simpa using hIcc i hi a ha b hb)
    fun i₁ hi₁ i₂ hi₂ a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦
      (areDisjointDiffSets_iff_injOn_int_sub.mp hAB)
        (x₁ := (a₁, b₁)) (x₂ := (a₂, b₂)) ⟨hSA i₁ hi₁ ha₁, hSB i₁ hi₁ hb₁⟩
        ⟨hSA i₂ hi₂ ha₂, hSB i₂ hi₂ hb₂⟩ heq
  have hleZ : ((∑ i ∈ s, (S_A i).ncard * (S_B i).ncard : ℕ) : ℤ) ≤
      ((Finset.Icc L R).card : ℤ) := by exact_mod_cast hle
  have hcardZ : ((Finset.Icc L R).card : ℤ) = R + 1 - L := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  rw [hcardZ, Nat.cast_sum] at hleZ
  push_cast at hleZ
  omega

/-- Single-interval sum-packing bound: for `S_A ⊆ A ∩ [u₁, v₁]` and `S_B ⊆ B ∩ [u₂, v₂]` with
`u₁ ≤ v₁` and `u₂ ≤ v₂`, `S_A.ncard * S_B.ncard ≤ (v₁ + v₂) - (u₁ + u₂) + 1`. -/
theorem AreDisjointDiffSets.ncard_mul_ncard_le_of_sum_Icc {A B S_A S_B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {u₁ v₁ u₂ v₂ : ℕ}
    (hSA : S_A ⊆ A ∩ Set.Icc u₁ v₁) (hSB : S_B ⊆ B ∩ Set.Icc u₂ v₂)
    (hu₁ : u₁ ≤ v₁) (hu₂ : u₂ ≤ v₂) :
    S_A.ncard * S_B.ncard ≤ (v₁ + v₂) - (u₁ + u₂) + 1 := by
  have h := hAB.sum_ncard_mul_ncard_le_of_sum_mem_Icc (s := ({()} : Finset Unit))
    (S_A := fun _ ↦ S_A) (S_B := fun _ ↦ S_B)
    (fun _ _ ↦ hSA.trans Set.inter_subset_left) (fun _ _ ↦ hSB.trans Set.inter_subset_left)
    (fun _ _ ↦ (Set.finite_Icc u₁ v₁).subset (hSA.trans Set.inter_subset_right))
    (fun _ _ ↦ (Set.finite_Icc u₂ v₂).subset (hSB.trans Set.inter_subset_right))
    (by simp) (Nat.add_le_add hu₁ hu₂) fun _ _ a ha b hb ↦ by
      have haI := (hSA ha).2
      have hbI := (hSB hb).2
      simp only [Set.mem_Icc] at haI hbI ⊢
      omega
  simpa using h

/-- Single-interval difference-packing bound: for `S_A ⊆ A ∩ [u₁, v₁]` and `S_B ⊆ B ∩ [u₂, v₂]`
with `u₁ ≤ v₁` and `u₂ ≤ v₂`, `S_A.ncard * S_B.ncard ≤ (v₁ - u₁) + (v₂ - u₂) + 1`. -/
theorem AreDisjointDiffSets.ncard_mul_ncard_le_of_diff_Icc {A B S_A S_B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {u₁ v₁ u₂ v₂ : ℕ}
    (hSA : S_A ⊆ A ∩ Set.Icc u₁ v₁) (hSB : S_B ⊆ B ∩ Set.Icc u₂ v₂)
    (hu₁ : u₁ ≤ v₁) (hu₂ : u₂ ≤ v₂) :
    S_A.ncard * S_B.ncard ≤ (v₁ - u₁) + (v₂ - u₂) + 1 := by
  have h := hAB.sum_ncard_mul_ncard_le_of_diff_mem_Icc (s := ({()} : Finset Unit))
    (S_A := fun _ ↦ S_A) (S_B := fun _ ↦ S_B)
    (fun _ _ ↦ hSA.trans Set.inter_subset_left) (fun _ _ ↦ hSB.trans Set.inter_subset_left)
    (fun _ _ ↦ (Set.finite_Icc u₁ v₁).subset (hSA.trans Set.inter_subset_right))
    (fun _ _ ↦ (Set.finite_Icc u₂ v₂).subset (hSB.trans Set.inter_subset_right))
    (by simp) (by omega : (u₁ : ℤ) - (v₂ : ℤ) ≤ (v₁ : ℤ) - (u₂ : ℤ))
    fun _ _ a ha b hb ↦ by
      have haI := (hSA ha).2
      have hbI := (hSB hb).2
      simp only [Set.mem_Icc] at haI hbI ⊢
      omega
  simp only [Finset.sum_singleton] at h
  exact_mod_cast (show ((S_A.ncard * S_B.ncard : ℕ) : ℤ) ≤
    (((v₁ - u₁) + (v₂ - u₂) + 1 : ℕ) : ℤ) by omega)

/-- Global discrete product bound `A.natCount n * B.natCount n ≤ 2 * n + 1` for disjoint
difference sets. -/
theorem AreDisjointDiffSets.natCount_mul_natCount_le {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) (n : ℕ) :
    A.natCount n * B.natCount n ≤ 2 * n + 1 := by
  rw [natCount_def, natCount_def]
  have hsubA : A ∩ Set.Iic n ⊆ A ∩ Set.Icc 0 n := fun a ⟨ha, han⟩ ↦ ⟨ha, Nat.zero_le a, han⟩
  have hsubB : B ∩ Set.Iic n ⊆ B ∩ Set.Icc 0 n := fun b ⟨hb, hbn⟩ ↦ ⟨hb, Nat.zero_le b, hbn⟩
  have hle := hAB.ncard_mul_ncard_le_of_sum_Icc hsubA hsubB (Nat.zero_le n) (Nat.zero_le n)
  omega

/-- Global real-threshold product bound `(A.realCount x * B.realCount x : ℝ) ≤ 2 * x + 1` for
`0 ≤ x`. -/
theorem AreDisjointDiffSets.realCount_mul_realCount_le {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {x : ℝ} (hx : 0 ≤ x) :
    (A.realCount x * B.realCount x : ℝ) ≤ 2 * x + 1 := by
  rw [realCount_eq_natCount_floor A hx, realCount_eq_natCount_floor B hx]
  have hnat : ((A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ : ℕ) : ℝ) ≤ ((2 * ⌊x⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hAB.natCount_mul_natCount_le ⌊x⌋₊
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  push_cast at hnat
  linarith

end CountingBounds

/-! ### 3. The Erdős–Freud asymptotic functionals `erdosFreudSP` and `erdosFreudIN` -/

section ErdosFreudFunctionals

/-- Erdős–Freud upper product growth functional
`SP(A, B) = limsup_{x → ∞} (A.realCount x * B.realCount x) / x`. -/
@[expose]
noncomputable def erdosFreudSP (A B : Set ℕ) : ℝ :=
  Filter.limsup (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) Filter.atTop

/-- Definitional unfolding of `Set.erdosFreudSP`. -/
theorem erdosFreudSP_def (A B : Set ℕ) :
    erdosFreudSP A B =
      Filter.limsup (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) Filter.atTop := rfl

/-- Erdős–Freud lower balanced growth functional
`IN(A, B) = liminf_{x → ∞} min (A.realCount x) (B.realCount x) / √x`. -/
@[expose]
noncomputable def erdosFreudIN (A B : Set ℕ) : ℝ :=
  Filter.liminf (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
    Filter.atTop

/-- Definitional unfolding of `Set.erdosFreudIN`. -/
theorem erdosFreudIN_def (A B : Set ℕ) :
    erdosFreudIN A B =
      Filter.liminf (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x)
        Filter.atTop := rfl

/-- Symmetry of `Set.erdosFreudSP` in `A` and `B`. -/
theorem erdosFreudSP_comm (A B : Set ℕ) : erdosFreudSP A B = erdosFreudSP B A := by
  simp only [erdosFreudSP_def, mul_comm]

/-- Symmetry of `Set.erdosFreudIN` in `A` and `B`. -/
theorem erdosFreudIN_comm (A B : Set ℕ) : erdosFreudIN A B = erdosFreudIN B A := by
  simp only [erdosFreudIN_def, min_comm]

private lemma prod_div_nonneg (A B : Set ℕ) (x : ℝ) :
    0 ≤ (A.realCount x * B.realCount x : ℝ) / x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [A.realCount_of_neg hx, B.realCount_of_neg hx]
    simp
  · simp
  · positivity

private lemma prod_div_le_two_add_inv {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℝ} (hx : 0 < x) :
    (A.realCount x * B.realCount x : ℝ) / x ≤ 2 + 1 / x := by
  have hle := hAB.realCount_mul_realCount_le hx.le
  rw [div_le_iff₀ hx]
  calc (A.realCount x * B.realCount x : ℝ) ≤ 2 * x + 1 := hle
    _ = (2 + 1 / x) * x := by field_simp

private lemma min_div_sqrt_sq_le {A B : Set ℕ} {x : ℝ} (hx : 0 ≤ x) :
    ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ^ 2 ≤
      (A.realCount x * B.realCount x : ℝ) / x := by
  rw [div_pow, Real.sq_sqrt hx]
  refine div_le_div_of_nonneg_right ?_ hx
  have hA : (min (A.realCount x) (B.realCount x) : ℝ) ≤ (A.realCount x : ℝ) := by
    exact_mod_cast min_le_left _ _
  have hB : (min (A.realCount x) (B.realCount x) : ℝ) ≤ (B.realCount x : ℝ) := by
    exact_mod_cast min_le_right _ _
  have hprod : (min (A.realCount x) (B.realCount x) : ℝ) *
      (min (A.realCount x) (B.realCount x) : ℝ) ≤ (A.realCount x : ℝ) * (B.realCount x : ℝ) :=
    mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)
  simpa [sq] using hprod

/-- Filter boundedness guard (above and below) for `(A.realCount x * B.realCount x) / x`. -/
theorem AreDisjointDiffSets.isBoundedUnder_prod_div {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) := by
  refine ⟨Filter.isBoundedUnder_of_eventually_le (a := 3) ?_,
    Filter.isBoundedUnder_of ⟨0, prod_div_nonneg A B⟩⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have h1 := prod_div_le_two_add_inv hAB (lt_of_lt_of_le zero_lt_one hx)
  have hinv : 1 / x ≤ 1 := div_le_one_of_le₀ hx (by positivity)
  linarith

/-- Filter coboundedness guard (above and below) for `(A.realCount x * B.realCount x) / x`. -/
theorem AreDisjointDiffSets.isCoboundedUnder_prod_div {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) / x) := by
  obtain ⟨hle, hge⟩ := hAB.isBoundedUnder_prod_div
  exact ⟨hge.isCobounded_le, hle.isCobounded_ge⟩

/-- Filter boundedness guard (above and below) for
`min (A.realCount x) (B.realCount x) / √x`. -/
theorem AreDisjointDiffSets.isBoundedUnder_min_div_sqrt {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
        (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
        (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) := by
  refine ⟨Filter.isBoundedUnder_of_eventually_le (a := 2) ?_,
    Filter.isBoundedUnder_of ⟨0, fun x ↦ by positivity⟩⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  have h1 := prod_div_le_two_add_inv hAB (lt_of_lt_of_le zero_lt_one hx)
  have hinv : 1 / x ≤ 1 := div_le_one_of_le₀ hx (by positivity)
  have hsq : ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ^ 2 ≤ 2 ^ 2 := by
    calc ((min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ^ 2
        ≤ (A.realCount x * B.realCount x : ℝ) / x := min_div_sqrt_sq_le (zero_le_one.trans hx)
      _ ≤ 2 + 1 / x := h1
      _ ≤ 2 ^ 2 := by linarith
  nlinarith [show (0 : ℝ) ≤ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x by
    positivity]

/-- Filter coboundedness guard (above and below) for
`min (A.realCount x) (B.realCount x) / √x`. -/
theorem AreDisjointDiffSets.isCoboundedUnder_min_div_sqrt {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) ∧
      Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
        (fun x : ℝ ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x) := by
  obtain ⟨hle, hge⟩ := hAB.isBoundedUnder_min_div_sqrt
  exact ⟨hge.isCobounded_le, hle.isCobounded_ge⟩

/-- Nonnegativity `0 ≤ erdosFreudSP A B` for disjoint difference sets. -/
theorem AreDisjointDiffSets.erdosFreudSP_nonneg {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) : 0 ≤ erdosFreudSP A B :=
  Filter.le_limsup_of_frequently_le
    (Filter.Frequently.of_forall (prod_div_nonneg A B))
    hAB.isBoundedUnder_prod_div.1

/-- Universal upper bound `erdosFreudSP A B ≤ 2` for disjoint difference sets. -/
theorem AreDisjointDiffSets.erdosFreudSP_le_two {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) : erdosFreudSP A B ≤ 2 := by
  rw [erdosFreudSP_def,
    Filter.limsup_le_iff' hAB.isCoboundedUnder_prod_div.1 hAB.isBoundedUnder_prod_div.1]
  intro y hy
  have hy2 : 0 < y - 2 := sub_pos.mpr hy
  filter_upwards [Filter.eventually_ge_atTop (max 1 (1 / (y - 2)))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxy : 1 / (y - 2) ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have h1 := prod_div_le_two_add_inv hAB hxpos
  have hinv : 1 / x ≤ y - 2 := by
    rw [div_le_iff₀ hxpos, mul_comm]
    exact (div_le_iff₀ hy2).mp hxy
  linarith

/-- Nonnegativity `0 ≤ erdosFreudIN A B` for disjoint difference sets. -/
theorem AreDisjointDiffSets.erdosFreudIN_nonneg {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) : 0 ≤ erdosFreudIN A B :=
  Filter.le_liminf_of_le hAB.isCoboundedUnder_min_div_sqrt.2
    (Filter.Eventually.of_forall fun _ ↦ by positivity)

/-- Relation `(erdosFreudIN A B) ^ 2 ≤ erdosFreudSP A B` for disjoint difference sets. -/
theorem AreDisjointDiffSets.erdosFreudIN_sq_le_erdosFreudSP {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) :
    (erdosFreudIN A B) ^ 2 ≤ erdosFreudSP A B := by
  let v : ℝ → ℝ := fun x ↦ (min (A.realCount x) (B.realCount x) : ℝ) / Real.sqrt x
  let u : ℝ → ℝ := fun x ↦ (A.realCount x * B.realCount x : ℝ) / x
  have hv_nonneg : 0 ≤ᶠ[Filter.atTop] v := Filter.Eventually.of_forall fun _ ↦ by positivity
  have hmul : Filter.liminf v Filter.atTop * Filter.liminf v Filter.atTop ≤
      Filter.liminf (v * v) Filter.atTop :=
    le_liminf_mul hv_nonneg hAB.isBoundedUnder_min_div_sqrt.1 hv_nonneg
      hAB.isCoboundedUnder_min_div_sqrt.2
  have hvv_le : ∀ᶠ x in Filter.atTop, (v * v) x ≤ u x := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    simpa only [Pi.mul_apply, sq] using min_div_sqrt_sq_le (A := A) (B := B) hx
  have hvv_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (v * v) :=
    Filter.isBoundedUnder_of ⟨0, fun x ↦ by dsimp only [Pi.mul_apply]; positivity⟩
  have hlim_le : Filter.liminf (v * v) Filter.atTop ≤ Filter.liminf u Filter.atTop :=
    Filter.liminf_le_liminf hvv_le hvv_ge hAB.isCoboundedUnder_prod_div.2
  have hinf_sup : Filter.liminf u Filter.atTop ≤ Filter.limsup u Filter.atTop :=
    Filter.liminf_le_limsup hAB.isBoundedUnder_prod_div.1 hAB.isBoundedUnder_prod_div.2
  rw [erdosFreudIN_def, erdosFreudSP_def, sq]
  exact hmul.trans (hlim_le.trans hinf_sup)

/-- Universal upper bound `erdosFreudIN A B ≤ Real.sqrt 2` for disjoint difference sets. -/
theorem AreDisjointDiffSets.erdosFreudIN_le_sqrt_two {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) : erdosFreudIN A B ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (hAB.erdosFreudIN_sq_le_erdosFreudSP.trans hAB.erdosFreudSP_le_two)

/-- Sequential lower-bound transfer: if `x n → +∞` and
`(A.realCount (x n) * B.realCount (x n) : ℝ) / x n → L`, then `L ≤ erdosFreudSP A B`. -/
theorem AreDisjointDiffSets.le_erdosFreudSP_of_tendsto {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {x : ℕ → ℝ} {L : ℝ}
    (hx : Filter.Tendsto x Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / x n)
      Filter.atTop (nhds L)) :
    L ≤ erdosFreudSP A B := by
  rw [← hlim.limsup_eq, erdosFreudSP_def]
  exact hx.limsup_comp_le_limsup hlim.isCoboundedUnder_le hAB.isBoundedUnder_prod_div.1

/-- Sequential equality transfer: if `x n → +∞` and
`(A.realCount (x n) * B.realCount (x n) : ℝ) / x n → 2`, then `erdosFreudSP A B = 2`. -/
theorem AreDisjointDiffSets.erdosFreudSP_eq_two_of_tendsto {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) {x : ℕ → ℝ}
    (hx : Filter.Tendsto x Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / x n)
      Filter.atTop (nhds 2)) :
    erdosFreudSP A B = 2 :=
  le_antisymm hAB.erdosFreudSP_le_two (hAB.le_erdosFreudSP_of_tendsto hx hlim)

end ErdosFreudFunctionals

end Set

/-! ### 4. Mixed-radix Cantor shifted-prefix counting and interval density -/

namespace Nat

section MixedRadixPrefix

/-- Strict prefix bound `mixedRadixEvenPrefixMax m k < mixedRadixProd m (2 * k - 1)` for `1 ≤ k`
when `∀ i, 2 ≤ m i`. -/
theorem mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {k : ℕ} (hk : 1 ≤ k) :
    mixedRadixEvenPrefixMax m k < mixedRadixProd m (2 * k - 1) := by
  let f : ℕ → ℕ := fun j ↦ (m j - 1) * mixedRadixProd m j
  have hsum : mixedRadixEvenPrefixMax m k =
      ∑ j ∈ (Finset.range k).image (2 * ·), f j := by
    rw [mixedRadixEvenPrefixMax_def, Finset.sum_image]
    intro i₁ _ i₂ _ h
    dsimp only at h
    omega
  have hsub : (Finset.range k).image (2 * ·) ⊆ Finset.range (2 * k - 1) := by
    intro j hj
    rw [Finset.mem_image] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    rw [Finset.mem_range] at hi ⊢
    have hi2 : 2 * i + 1 + 1 ≤ (2 * k - 1) + 1 := by
      rw [Nat.sub_add_cancel (hk.trans (Nat.le_mul_of_pos_left k zero_lt_two))]
      exact Nat.mul_le_mul_left 2 hi
    exact Nat.lt_of_succ_le (Nat.le_of_add_le_add_right hi2)
  have hle : mixedRadixEvenPrefixMax m k ≤ ∑ j ∈ Finset.range (2 * k - 1), f j := by
    rw [hsum]
    exact Finset.sum_le_sum_of_subset hsub
  have htel := one_add_sum_pred_mul_mixedRadixProd (m := m) (k := 2 * k - 1) fun i _ ↦
    by have := hm i; omega
  dsimp only [f] at hle
  omega

private lemma mixedRadixEval_add (m : ℕ → ℕ) (d₁ d₂ : ℕ →₀ ℕ) :
    mixedRadixEval m (d₁ + d₂) = mixedRadixEval m d₁ + mixedRadixEval m d₂ := by
  rw [mixedRadixEval_def, mixedRadixEval_def, mixedRadixEval_def]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

private lemma mixedRadixEval_mono_of_le {m : ℕ → ℕ} {d₁ d₂ : ℕ →₀ ℕ} (h : ∀ i, d₁ i ≤ d₂ i) :
    mixedRadixEval m d₁ ≤ mixedRadixEval m d₂ := by
  rw [mixedRadixEval_def, mixedRadixEval_def,
    Finsupp.sum_of_support_subset d₁ Finset.subset_union_left
      (fun i c ↦ c * mixedRadixProd m i) (fun _ _ ↦ zero_mul _),
    Finsupp.sum_of_support_subset d₂ Finset.subset_union_right
      (fun i c ↦ c * mixedRadixProd m i) (fun _ _ ↦ zero_mul _)]
  exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (h i)

private lemma two_mul_mixedRadixEvenPrefixMax_lt_prod {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (k : ℕ) :
    2 * mixedRadixEvenPrefixMax m k < mixedRadixProd m (2 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hlt := mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred hm hk
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    have hsucc : mixedRadixProd m (2 * k) =
        mixedRadixProd m (2 * k - 1) * m (2 * k - 1) := by
      conv_lhs => rw [h2k, mixedRadixProd_succ]
    have hm_le : 2 * mixedRadixProd m (2 * k - 1) ≤
        mixedRadixProd m (2 * k - 1) * m (2 * k - 1) := by
      calc 2 * mixedRadixProd m (2 * k - 1)
          = mixedRadixProd m (2 * k - 1) * 2 := mul_comm _ _
        _ ≤ mixedRadixProd m (2 * k - 1) * m (2 * k - 1) :=
            Nat.mul_le_mul_left _ (hm (2 * k - 1))
    omega

end MixedRadixPrefix

end Nat

namespace Set

section MixedRadixShiftedCounting

private noncomputable def evenPrefixMaxVec (m : ℕ → ℕ) (k : ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ Finset.range k, Finsupp.single (2 * i) (m (2 * i) - 1)

private lemma evenPrefixMaxVec_apply (m : ℕ → ℕ) (k j : ℕ) :
    evenPrefixMaxVec m k j = if j % 2 = 0 ∧ j / 2 < k then m j - 1 else 0 := by
  induction k with
  | zero => simp [evenPrefixMaxVec]
  | succ k ih =>
    rw [evenPrefixMaxVec, Finset.sum_range_succ, add_apply]
    change evenPrefixMaxVec m k j + Finsupp.single (2 * k) (m (2 * k) - 1) j = _
    rw [ih, Finsupp.single_apply]
    by_cases hjk : 2 * k = j
    · subst hjk
      simp
    · split_ifs <;> omega

private lemma mixedRadixEval_evenPrefixMaxVec (m : ℕ → ℕ) (k : ℕ) :
    Nat.mixedRadixEval m (evenPrefixMaxVec m k) = Nat.mixedRadixEvenPrefixMax m k := by
  induction k with
  | zero => simp [evenPrefixMaxVec]
  | succ k ih =>
    rw [evenPrefixMaxVec, Finset.sum_range_succ]
    change Nat.mixedRadixEval m (evenPrefixMaxVec m k +
      Finsupp.single (2 * k) (m (2 * k) - 1)) = _
    rw [Nat.mixedRadixEval_add, Nat.mixedRadixEval_single, ih,
      Nat.mixedRadixEvenPrefixMax_def, Nat.mixedRadixEvenPrefixMax_def, Finset.sum_range_succ]

private lemma evenPrefixMaxVec_lt {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (k i : ℕ) :
    evenPrefixMaxVec m k i < m i := by
  rw [evenPrefixMaxVec_apply]
  split_ifs <;> have := hm i <;> omega

private lemma evenPrefixMaxVec_odd {m : ℕ → ℕ} (k i : ℕ) :
    evenPrefixMaxVec m k (2 * i + 1) = 0 := by
  rw [evenPrefixMaxVec_apply]
  simp

private lemma evenPrefixMaxVec_prefix {m : ℕ → ℕ} (k : ℕ) {i : ℕ} (hi : i < k) :
    evenPrefixMaxVec m k (2 * i) = m (2 * i) - 1 := by
  rw [evenPrefixMaxVec_apply]
  simp [hi]

/-- Exact discrete count of `Set.mixedRadixEvenSet m` at the shifted prefix threshold
`Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k)`. -/
theorem natCount_mixedRadixEvenSet_prefixMax_add_prod {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (k : ℕ) :
    (mixedRadixEvenSet m).natCount
        (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k)) =
      2 * ∏ i ∈ Finset.range k, m (2 * i) := by
  rw [← mixedRadixEval_evenPrefixMaxVec m k]
  have hk_zero : evenPrefixMaxVec m k (2 * k) < m (2 * k) - 1 := by
    rw [evenPrefixMaxVec_apply]
    have hmk2 : 2 ≤ m (2 * k) := hm (2 * k)
    split_ifs <;> omega
  rw [natCount_mixedRadixEvenSet_add_step hm (evenPrefixMaxVec_lt hm k)
    (evenPrefixMaxVec_odd k) (fun _ hi ↦ evenPrefixMaxVec_prefix k hi) hk_zero,
    mixedRadixEval_evenPrefixMaxVec, natCount_mixedRadixEvenSet_prefixMax hm k]
  ring

/-- Exact discrete count of `Set.mixedRadixEvenSet m` at
`2 * (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k))` when `3 ≤ m (2 * k)`. -/
theorem natCount_mixedRadixEvenSet_two_mul_prefixMax_add_prod {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {k : ℕ} (hmk : 3 ≤ m (2 * k)) :
    (mixedRadixEvenSet m).natCount
        (2 * (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k))) =
      3 * ∏ i ∈ Finset.range k, m (2 * i) := by
  set N : ℕ := Nat.mixedRadixEvenPrefixMax m k
  set P : ℕ := Nat.mixedRadixProd m (2 * k)
  let d₁ : ℕ →₀ ℕ := evenPrefixMaxVec m k + Finsupp.single (2 * k) 1
  let d₂ : ℕ →₀ ℕ := evenPrefixMaxVec m k + Finsupp.single (2 * k) 2
  have hd₁_eval : Nat.mixedRadixEval m d₁ = N + P := by
    dsimp only [d₁, N, P]
    rw [Nat.mixedRadixEval_add, Nat.mixedRadixEval_single, one_mul,
      mixedRadixEval_evenPrefixMaxVec]
  have hd₂_eval : Nat.mixedRadixEval m d₂ = N + 2 * P := by
    dsimp only [d₂, N, P]
    rw [Nat.mixedRadixEval_add, Nat.mixedRadixEval_single, mixedRadixEval_evenPrefixMaxVec]
  have hd₁_lt : ∀ i, d₁ i < m i := fun i ↦ by
    dsimp only [d₁]
    rw [add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [evenPrefixMaxVec_apply]
      split_ifs <;> omega
    · rw [add_zero]
      exact evenPrefixMaxVec_lt hm k i
  have hd₁_odd : ∀ i, d₁ (2 * i + 1) = 0 := fun i ↦ by
    dsimp only [d₁]
    rw [add_apply, Finsupp.single_apply, evenPrefixMaxVec_odd, ite_eq_right (by omega), add_zero]
  have hd₁_prefix : ∀ i < k, d₁ (2 * i) = m (2 * i) - 1 := fun i hi ↦ by
    dsimp only [d₁]
    rw [add_apply, Finsupp.single_apply, evenPrefixMaxVec_prefix k hi,
      ite_eq_right (by omega), add_zero]
  have hd₁_top : d₁ (2 * k) < m (2 * k) - 1 := by
    dsimp only [d₁]
    rw [add_apply, Finsupp.single_apply, evenPrefixMaxVec_apply]
    split_ifs <;> omega
  have hcount_step : (mixedRadixEvenSet m).natCount (N + 2 * P) =
      3 * ∏ i ∈ Finset.range k, m (2 * i) := by
    rw [show N + 2 * P = Nat.mixedRadixEval m d₁ + P by rw [hd₁_eval]; ring,
      natCount_mixedRadixEvenSet_add_step hm hd₁_lt hd₁_odd hd₁_prefix hd₁_top, hd₁_eval,
      natCount_mixedRadixEvenSet_prefixMax_add_prod hm k]
    ring
  rw [← hcount_step]
  apply le_antisymm
  · rw [natCount_def, natCount_def]
    refine Set.ncard_le_ncard ?_ ((Set.finite_Iic (N + 2 * P)).subset Set.inter_subset_right)
    rintro x ⟨hx, hle⟩
    rw [Set.mem_Iic] at hle
    obtain ⟨e, he_lt, he_odd, rfl⟩ := mem_mixedRadixEvenSet_iff.mp hx
    have h2N : 2 * N < P := Nat.two_mul_mixedRadixEvenPrefixMax_lt_prod hm k
    have hx_lt : Nat.mixedRadixEval m e < 3 * P := by omega
    have hm1 : ∀ i, 1 ≤ m i := fun i ↦ by have := hm i; omega
    have he_gt : ∀ i > k, e (2 * i) = 0 := fun i hi ↦ by
      have hprod_ge : 6 * P ≤ Nat.mixedRadixProd m (2 * i) := by
        have h6 : 6 * P ≤ Nat.mixedRadixProd m (2 * k + 2) := by
          dsimp only [P]
          rw [Nat.mixedRadixProd_succ, Nat.mixedRadixProd_succ]
          have hmul : 3 * 2 ≤ m (2 * k) * m (2 * k + 1) := Nat.mul_le_mul hmk (hm (2 * k + 1))
          calc 6 * Nat.mixedRadixProd m (2 * k)
              = Nat.mixedRadixProd m (2 * k) * (3 * 2) := by ring
            _ ≤ Nat.mixedRadixProd m (2 * k) * (m (2 * k) * m (2 * k + 1)) :=
                Nat.mul_le_mul_left _ hmul
            _ = Nat.mixedRadixProd m (2 * k) * m (2 * k) * m (2 * k + 1) := by ring
        exact h6.trans (Nat.mixedRadixProd_mono hm1 (by omega))
      have hge := Nat.mixedRadixEval_even_ge m e i
      by_contra hne
      have hpos : 1 ≤ e (2 * i) := Nat.pos_of_ne_zero hne
      have hmul : 6 * P ≤ e (2 * i) * Nat.mixedRadixProd m (2 * i) :=
        hprod_ge.trans (Nat.le_mul_of_pos_left _ hpos)
      omega
    have hek : e (2 * k) ≤ 2 := by
      have hge := Nat.mixedRadixEval_even_ge m e k
      change e (2 * k) * P ≤ Nat.mixedRadixEval m e at hge
      by_contra hgt
      have h3 : 3 ≤ e (2 * k) := Nat.not_le.mp hgt
      have hmul : 3 * P ≤ e (2 * k) * P := Nat.mul_le_mul_right P h3
      omega
    have he_le : ∀ j, e j ≤ d₂ j := fun j ↦ by
      rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [show i + i = 2 * i by omega]
        dsimp only [d₂]
        rw [add_apply, Finsupp.single_apply]
        rcases lt_trichotomy i k with hik | rfl | hik
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero,
            evenPrefixMaxVec_prefix k hik]
          exact Nat.le_pred_of_lt (he_lt (2 * i))
        · rw [evenPrefixMaxVec_apply]
          split_ifs <;> omega
        · rw [he_gt i hik]
          exact Nat.zero_le _
      · rw [he_odd i]
        exact Nat.zero_le _
    exact ⟨hx, Set.mem_Iic.mpr (hd₂_eval ▸ Nat.mixedRadixEval_mono_of_le he_le)⟩
  · exact natCount_mono (mixedRadixEvenSet m) (by omega)

private lemma natCount_mixedRadixOddSet_eq_of_Icc {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {k T : ℕ} (hlo : Nat.mixedRadixOddPrefixMax m k ≤ T)
    (hhi : T < Nat.mixedRadixProd m (2 * k + 1)) :
    (mixedRadixOddSet m).natCount T = ∏ i ∈ Finset.range k, m (2 * i + 1) := by
  rw [← natCount_mixedRadixOddSet_prefixMax hm k]
  apply le_antisymm
  · rw [natCount_def, natCount_def]
    refine Set.ncard_le_ncard ?_
      ((Set.finite_Iic (Nat.mixedRadixOddPrefixMax m k)).subset Set.inter_subset_right)
    rintro x ⟨hx, hxT⟩
    rw [Set.mem_Iic] at hxT
    obtain ⟨e, he_lt, he_even, rfl⟩ := mem_mixedRadixOddSet_iff.mp hx
    have hm1 : ∀ i, 1 ≤ m i := fun i ↦ by have := hm i; omega
    have he_top : ∀ i ≥ k, e (2 * i + 1) = 0 := fun i hi ↦ by
      have hprod_ge : Nat.mixedRadixProd m (2 * k + 1) ≤ Nat.mixedRadixProd m (2 * i + 1) :=
        Nat.mixedRadixProd_mono hm1 (by omega)
      have hge := Nat.mixedRadixEval_odd_ge m e i
      by_contra hne
      have hmul : Nat.mixedRadixProd m (2 * k + 1) ≤
          e (2 * i + 1) * Nat.mixedRadixProd m (2 * i + 1) :=
        hprod_ge.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne))
      omega
    have hsub : e.support ⊆ Finset.range (2 * k) := fun j hj ↦ by
      rw [Finset.mem_range]
      by_contra hge
      have hj_ge : 2 * k ≤ j := Nat.not_lt.mp hge
      rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (Finsupp.mem_support_iff.mp hj) (by rw [show i + i = 2 * i by omega]; exact he_even i)
      · exact (Finsupp.mem_support_iff.mp hj) (he_top i (by omega))
    have he_le : Nat.mixedRadixEval m e ≤ Nat.mixedRadixOddPrefixMax m k := by
      rw [Nat.mixedRadixEval_def,
        Finsupp.sum_of_support_subset e hsub (fun i c ↦ c * Nat.mixedRadixProd m i)
          (fun _ _ ↦ zero_mul _),
        Nat.mixedRadixOddPrefixMax_def]
      have himg : ∑ i ∈ Finset.range k, (m (2 * i + 1) - 1) * Nat.mixedRadixProd m (2 * i + 1) =
          ∑ j ∈ (Finset.range k).image (fun i ↦ 2 * i + 1),
            (m j - 1) * Nat.mixedRadixProd m j := by
        rw [Finset.sum_image]
        intro i₁ _ i₂ _ h
        dsimp only at h
        omega
      rw [himg]
      have hsplit : ∑ j ∈ Finset.range (2 * k), e j * Nat.mixedRadixProd m j =
          ∑ j ∈ (Finset.range k).image (fun i ↦ 2 * i + 1), e j * Nat.mixedRadixProd m j := by
        refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hnot ↦ ?_).symm
        · rw [Finset.mem_image] at hj
          obtain ⟨i, hi, rfl⟩ := hj
          rw [Finset.mem_range] at hi ⊢
          omega
        · rw [Finset.mem_range] at hj
          rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [show i + i = 2 * i by omega, he_even i, zero_mul]
          · exfalso
            apply hnot
            rw [Finset.mem_image]
            exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
      rw [hsplit]
      exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (he_lt j))
    exact ⟨hx, Set.mem_Iic.mpr he_le⟩
  · exact natCount_mono (mixedRadixOddSet m) hlo

private lemma mixedRadixOddPrefixMax_lt_prod_even {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (k : ℕ) :
    Nat.mixedRadixOddPrefixMax m k < Nat.mixedRadixProd m (2 * k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hm1 : ∀ i, 1 ≤ m i := fun i ↦ by have := hm i; omega
    let f : ℕ → ℕ := fun j ↦ (m j - 1) * Nat.mixedRadixProd m j
    have hsum : Nat.mixedRadixOddPrefixMax m k =
        ∑ j ∈ (Finset.range k).image (fun i ↦ 2 * i + 1), f j := by
      rw [Nat.mixedRadixOddPrefixMax_def, Finset.sum_image]
      intro i₁ _ i₂ _ h
      dsimp only at h
      omega
    have hsub : (Finset.range k).image (fun i ↦ 2 * i + 1) ⊆ Finset.range (2 * k) := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [Finset.mem_range] at hi ⊢
      omega
    have hle : Nat.mixedRadixOddPrefixMax m k ≤ ∑ j ∈ Finset.range (2 * k), f j := by
      rw [hsum]
      exact Finset.sum_le_sum_of_subset hsub
    have htel := Nat.one_add_sum_pred_mul_mixedRadixProd (m := m) (k := 2 * k) fun i _ ↦ hm1 i
    dsimp only [f] at hle
    omega

/-- Exact discrete count of `Set.mixedRadixOddSet m` at the shifted prefix threshold
`Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k)`. -/
theorem natCount_mixedRadixOddSet_prefixMax_add_prod {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (k : ℕ) :
    (mixedRadixOddSet m).natCount
        (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k)) =
      ∏ i ∈ Finset.range k, m (2 * i + 1) := by
  have hlo : Nat.mixedRadixOddPrefixMax m k ≤
      Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k) :=
    (mixedRadixOddPrefixMax_lt_prod_even hm k).le.trans (Nat.le_add_left _ _)
  have h2N : 2 * Nat.mixedRadixEvenPrefixMax m k < Nat.mixedRadixProd m (2 * k) :=
    Nat.two_mul_mixedRadixEvenPrefixMax_lt_prod hm k
  have hprod : 2 * Nat.mixedRadixProd m (2 * k) ≤ Nat.mixedRadixProd m (2 * k + 1) := by
    rw [Nat.mixedRadixProd_succ]
    calc 2 * Nat.mixedRadixProd m (2 * k)
        = Nat.mixedRadixProd m (2 * k) * 2 := mul_comm _ _
      _ ≤ Nat.mixedRadixProd m (2 * k) * m (2 * k) := Nat.mul_le_mul_left _ (hm (2 * k))
  exact natCount_mixedRadixOddSet_eq_of_Icc hm hlo (by omega)

/-- Exact discrete count of `Set.mixedRadixOddSet m` at
`2 * (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k))` when `3 ≤ m (2 * k)`. -/
theorem natCount_mixedRadixOddSet_two_mul_prefixMax_add_prod {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    {k : ℕ} (hmk : 3 ≤ m (2 * k)) :
    (mixedRadixOddSet m).natCount
        (2 * (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k))) =
      ∏ i ∈ Finset.range k, m (2 * i + 1) := by
  have hlo : Nat.mixedRadixOddPrefixMax m k ≤
      2 * (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k)) :=
    (mixedRadixOddPrefixMax_lt_prod_even hm k).le.trans (by omega)
  have h2N : 2 * Nat.mixedRadixEvenPrefixMax m k < Nat.mixedRadixProd m (2 * k) :=
    Nat.two_mul_mixedRadixEvenPrefixMax_lt_prod hm k
  have hprod : 3 * Nat.mixedRadixProd m (2 * k) ≤ Nat.mixedRadixProd m (2 * k + 1) := by
    rw [Nat.mixedRadixProd_succ]
    calc 3 * Nat.mixedRadixProd m (2 * k)
        = Nat.mixedRadixProd m (2 * k) * 3 := mul_comm _ _
      _ ≤ Nat.mixedRadixProd m (2 * k) * m (2 * k) := Nat.mul_le_mul_left _ hmk
  exact natCount_mixedRadixOddSet_eq_of_Icc hm hlo (by omega)

private lemma prod_even_mul_prod_odd (m : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ Finset.range k, m (2 * i)) * (∏ i ∈ Finset.range k, m (2 * i + 1)) =
      Nat.mixedRadixProd m (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.mixedRadixProd_succ, Nat.mixedRadixProd_succ, ← ih]
    ring

/-- **Fang–Sándor interval lower bound** for mixed-radix Cantor sets: for `1 ≤ k` and every
real `x` in `[mixedRadixEvenPrefixMax m k + mixedRadixProd m (2 * k),
2 * mixedRadixProd m (2 * k - 1) + mixedRadixProd m (2 * k)]`,
`2 / (1 + 2 / m (2 * k - 1)) ≤ ((mixedRadixEvenSet m).realCount x *
(mixedRadixOddSet m).realCount x) / x`. -/
theorem mixedRadix_prod_div_ge_of_mem_Icc {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {k : ℕ} (hk : 1 ≤ k)
    {x : ℝ}
    (hx_lo : (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k) : ℝ) ≤ x)
    (hx_hi : x ≤ (2 * Nat.mixedRadixProd m (2 * k - 1) + Nat.mixedRadixProd m (2 * k) : ℝ)) :
    2 / (1 + 2 / (m (2 * k - 1) : ℝ)) ≤
      ((mixedRadixEvenSet m).realCount x * (mixedRadixOddSet m).realCount x : ℝ) / x := by
  let y : ℕ := Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k)
  have hm_pos : ∀ i, 0 < m i := fun i ↦ Nat.zero_lt_of_lt (hm i)
  have hP2k_pos : (0 : ℝ) < (Nat.mixedRadixProd m (2 * k) : ℝ) := by
    exact_mod_cast Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i
  have hy_pos : (0 : ℝ) < (y : ℝ) := by
    have hP_le_y : Nat.mixedRadixProd m (2 * k) ≤ y := Nat.le_add_left _ _
    have : (Nat.mixedRadixProd m (2 * k) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hP_le_y
    linarith
  have hy_le_x : (y : ℝ) ≤ x := by
    dsimp only [y]
    push_cast
    exact hx_lo
  have hx_pos : 0 < x := lt_of_lt_of_le hy_pos hy_le_x
  have hA_ge : (mixedRadixEvenSet m).natCount y ≤ (mixedRadixEvenSet m).realCount x := by
    rw [← realCount_natCast]
    exact realCount_mono _ hy_le_x
  have hB_ge : (mixedRadixOddSet m).natCount y ≤ (mixedRadixOddSet m).realCount x := by
    rw [← realCount_natCast]
    exact realCount_mono _ hy_le_x
  have hprod_nat : 2 * Nat.mixedRadixProd m (2 * k) ≤
      (mixedRadixEvenSet m).realCount x * (mixedRadixOddSet m).realCount x := by
    have hy_prod : (mixedRadixEvenSet m).natCount y * (mixedRadixOddSet m).natCount y =
        2 * Nat.mixedRadixProd m (2 * k) := by
      dsimp only [y]
      rw [natCount_mixedRadixEvenSet_prefixMax_add_prod hm k,
        natCount_mixedRadixOddSet_prefixMax_add_prod hm k, mul_assoc, prod_even_mul_prod_odd]
    exact hy_prod ▸ Nat.mul_le_mul hA_ge hB_ge
  have hprod_real : 2 * (Nat.mixedRadixProd m (2 * k) : ℝ) ≤
      ((mixedRadixEvenSet m).realCount x * (mixedRadixOddSet m).realCount x : ℝ) := by
    exact_mod_cast hprod_nat
  have hm_pred_pos : (0 : ℝ) < (m (2 * k - 1) : ℝ) := by
    exact_mod_cast hm_pos (2 * k - 1)
  have hP_succ : (Nat.mixedRadixProd m (2 * k) : ℝ) =
      (Nat.mixedRadixProd m (2 * k - 1) : ℝ) * (m (2 * k - 1) : ℝ) := by
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    have hnat : Nat.mixedRadixProd m (2 * k) =
        Nat.mixedRadixProd m (2 * k - 1) * m (2 * k - 1) := by
      conv_lhs => rw [h2k, Nat.mixedRadixProd_succ]
    exact_mod_cast hnat
  have hx_le_fac : x ≤ (Nat.mixedRadixProd m (2 * k) : ℝ) * (1 + 2 / (m (2 * k - 1) : ℝ)) := by
    have hrhs : (2 * Nat.mixedRadixProd m (2 * k - 1) + Nat.mixedRadixProd m (2 * k) : ℝ) =
        (Nat.mixedRadixProd m (2 * k) : ℝ) * (1 + 2 / (m (2 * k - 1) : ℝ)) := by
      rw [hP_succ]
      field_simp
      ring
    exact hrhs ▸ hx_hi
  have hden_pos : 0 < 1 + 2 / (m (2 * k - 1) : ℝ) := by positivity
  calc 2 / (1 + 2 / (m (2 * k - 1) : ℝ))
      = (2 * (Nat.mixedRadixProd m (2 * k) : ℝ)) /
          ((Nat.mixedRadixProd m (2 * k) : ℝ) * (1 + 2 / (m (2 * k - 1) : ℝ))) := by
        field_simp
    _ ≤ (2 * (Nat.mixedRadixProd m (2 * k) : ℝ)) / x :=
        div_le_div_of_nonneg_left (by positivity) hx_pos hx_le_fac
    _ ≤ ((mixedRadixEvenSet m).realCount x * (mixedRadixOddSet m).realCount x : ℝ) / x :=
        div_le_div_of_nonneg_right hprod_real hx_pos.le

end MixedRadixShiftedCounting

end Set
