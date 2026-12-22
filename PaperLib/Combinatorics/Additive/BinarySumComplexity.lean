module

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators

/-!
# Almost-Sidon Sets and Binary-Sum Complexity

This module develops almost-Sidon sets and binary-sum complexity for finite subsets of `ℝ` and
general additive commutative monoids and linearly ordered rings:

1. **Almost-Sidon sets (`Set.IsAlmostMulSidon`, `Set.IsAlmostAddSidon`)**: subsets whose pairs of
   distinct elements have distinct products or sums, with permanence, ordered-pair equivalence,
   and separating witnesses `{0, 1, 2}` and `{0, 1, 3}`.
2. **Binary pair sumsets and binary-sum complexity (`Finset.binaryPairSumset`,
   `Finset.HasBinarySumDecomp`, `Finset.binarySumComplexity`)**: coordinate-choice sumsets, the
   iterated Minkowski sumset identity `∑ i, ({x i, y i} : Finset α)`, cardinality bound `≤ 2 ^ θ`,
   extension and zero-padding lemmas, length `max 1 (#A - 1)` existence, and minimal positive
   length `A.binarySumComplexity`.
3. **Equivalent formulations (`Finset.HasPosBinarySumDecomp`, `Finset.sortedVec`,
   `Finset.HasBinaryMatrixRep`, `Finset.HasBinaryMatrixRepAlong`)**: equivalence for all `1 ≤ θ`
   between binary-sum decompositions, positive-shift decompositions, and `{0, 1}`-matrix
   representations (sorted or along any bijection `e : ι ≃ A`).
4. **Bounds, invariances, vector decomposition, small sets, APs, and highest complexity**:
   `Nat.clog 2 #A ≤ A.binarySumComplexity ≤ #A - 1`, base cases, translation/scaling invariance,
   two-valued vector decomposition on `Fin k → ℝ` (`#A ≤ k`), size-3 and size-4 classifications
   with witnesses `{1, 2, 3, 4}` and `{1, 2, 3, 5}`, `Nat.clog 2 M` for arithmetic progressions,
   and `A.binarySumComplexity = #A - 1 → Set.IsAlmostAddSidon (A : Set ℝ)`.

## Main declarations

* `Set.IsAlmostMulSidon`, `Set.IsAlmostAddSidon`, `Set.isAlmostMulSidon_iff_lt`,
  `Set.IsMulSidon.isAlmostMulSidon`, `Set.IsAlmostAddSidon.smul_set`,
  `Set.isAlmostAddSidon_zero_one_two_int`, `Set.not_isAddSidon_zero_one_two_int`,
  `Set.isAddSidon_zero_one_three_int`: almost-Sidon sets, permanence APIs, and `{0, 1, 2}` vs.
  `{0, 1, 3}` separation witnesses.
* `Finset.binaryPairSumset`, `Finset.binaryPairSumset_eq_sum`, `Finset.card_binaryPairSumset_le`,
  `Finset.HasBinarySumDecomp`, `Finset.binarySumComplexity`, `Finset.binarySumComplexity_le_iff`:
  binary pair sumsets, decompositions, and binary-sum complexity.
* `Finset.HasPosBinarySumDecomp`, `Finset.sortedVec`, `Finset.HasBinaryMatrixRep`,
  `Finset.HasBinaryMatrixRepAlong`, `Finset.hasBinarySumDecomp_iff_hasPosBinarySumDecomp`,
  `Finset.hasPosBinarySumDecomp_iff_hasBinaryMatrixRep`,
  `Finset.hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong`: three-way equivalence and row-order
  independence.
* `Finset.clog_le_binarySumComplexity`, `Finset.binarySumComplexity_le_card_sub_one`,
  `Finset.binarySumComplexity_vadd`, `Finset.binarySumComplexity_smul`,
  `Finset.binarySumComplexity_le_iff_exists_twoValued_decomp`,
  `Finset.binarySumComplexity_le_iff_forall_twoValued`: cardinality bounds, affine invariance,
  and two-valued vector decomposition.
* `Finset.binarySumComplexity_eq_two_of_card_eq_three`,
  `Finset.binarySumComplexity_four_eq_two_iff`,
  `Finset.binarySumComplexity_eq_two_iff_of_card_eq_four`,
  `Finset.binarySumComplexity_eq_two_iff_min_max_of_card_eq_four`,
  `Finset.binarySumComplexity_arithProg`,
  `Finset.isAlmostAddSidon_of_binarySumComplexity_eq_card_sub_one`: small sets, arithmetic
  progressions, and almost-Sidon rigidity at maximal complexity.

## References

* Vinayak Ramkumar, Netanel Raviv, Itzhak Tamo, *Access-Redundancy Tradeoffs in Quantized Linear
  Computations*, arXiv:2305.06101 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix Pointwise

/-! ### 1. Almost-Sidon sets -/

namespace Set

section CommMonoid

variable {α : Type*} [CommMonoid α]

/-- A subset `S` of a commutative monoid `α` is a *multiplicative almost-Sidon set* if whenever
`a, b, c, d ∈ S` satisfy `a ≠ b`, `c ≠ d`, and `a * b = c * d`, either `a = c ∧ b = d` or
`a = d ∧ b = c`. -/
@[to_additive
/-- A subset `S` of an additive commutative monoid `α` is an *additive almost-Sidon set* if
whenever `a, b, c, d ∈ S` satisfy `a ≠ b`, `c ≠ d`, and `a + b = c + d`, either `a = c ∧ b = d`
or `a = d ∧ b = c`. -/]
def IsAlmostMulSidon (S : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b →
    ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S → c ≠ d →
      a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Definitional equality unfolding `Set.IsAlmostMulSidon`. -/
@[to_additive /-- Definitional equality unfolding `Set.IsAlmostAddSidon`. -/]
theorem isAlmostMulSidon_def (S : Set α) :
    IsAlmostMulSidon S =
      (∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b →
        ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S → c ≠ d →
          a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :=
  rfl

/-- Logical characterization of `Set.IsAlmostMulSidon`. -/
@[to_additive (attr := grind =) /-- Logical characterization of `Set.IsAlmostAddSidon`. -/]
theorem isAlmostMulSidon_iff {S : Set α} :
    IsAlmostMulSidon S ↔
      ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a ≠ b →
        ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S → c ≠ d →
          a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  Iff.rfl

/-- Decidability of `Set.IsAlmostMulSidon` on finite subsets with decidable equality. -/
@[to_additive
/-- Decidability of `Set.IsAlmostAddSidon` on finite subsets with decidable equality. -/]
instance IsAlmostMulSidon.instDecidable [DecidableEq α] {A : Finset α} :
    Decidable (IsAlmostMulSidon (A : Set α)) :=
  decidable_of_iff
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c ∈ A, ∀ d ∈ A, c ≠ d →
      a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    Iff.rfl

/-- Subsets of multiplicative almost-Sidon sets are multiplicative almost-Sidon sets. -/
@[to_additive /-- Subsets of additive almost-Sidon sets are additive almost-Sidon sets. -/]
theorem IsAlmostMulSidon.mono {S T : Set α} (hST : S ⊆ T) (hT : IsAlmostMulSidon T) :
    IsAlmostMulSidon S :=
  fun _ ha _ hb hab _ hc _ hd hcd heq ↦
    hT (hST ha) (hST hb) hab (hST hc) (hST hd) hcd heq

/-- The empty subset of a commutative monoid is a multiplicative almost-Sidon set. -/
@[to_additive (attr := simp)
/-- The empty subset of an additive commutative monoid is an additive almost-Sidon set. -/]
theorem isAlmostMulSidon_empty : IsAlmostMulSidon (∅ : Set α) :=
  fun _ ha ↦ ha.elim

/-- Every subsingleton subset of a commutative monoid is a multiplicative almost-Sidon set. -/
@[to_additive
/-- Every subsingleton subset of an additive commutative monoid is an additive almost-Sidon
set. -/]
theorem Subsingleton.isAlmostMulSidon {S : Set α} (hS : S.Subsingleton) : IsAlmostMulSidon S :=
  fun _ ha _ hb hab ↦ (hab (hS ha hb)).elim

/-- Every singleton subset of a commutative monoid is a multiplicative almost-Sidon set. -/
@[to_additive (attr := simp)
/-- Every singleton subset of an additive commutative monoid is an additive almost-Sidon set. -/]
theorem isAlmostMulSidon_singleton (a : α) : IsAlmostMulSidon ({a} : Set α) :=
  subsingleton_singleton.isAlmostMulSidon

/-- Every pair `{a, b}` in a commutative monoid is a multiplicative almost-Sidon set. -/
@[to_additive (attr := simp)
/-- Every pair `{a, b}` in an additive commutative monoid is an additive almost-Sidon set. -/]
theorem isAlmostMulSidon_pair (a b : α) : IsAlmostMulSidon ({a, b} : Set α) := by
  intro x hx y hy hxy z hz w hw hzw _
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy hz hw
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> simp_all

/-- Every multiplicative Sidon set is a multiplicative almost-Sidon set. -/
@[to_additive /-- Every additive Sidon set is an additive almost-Sidon set. -/]
theorem IsMulSidon.isAlmostMulSidon {S : Set α} (hS : IsMulSidon S) : IsAlmostMulSidon S :=
  fun _ ha _ hb _ _ hc _ hd _ heq ↦ isMulSidon_iff.mp hS ha hb hc hd heq

/-- In a linearly ordered commutative monoid, `S` is multiplicative almost-Sidon if and only if
all products of strictly ordered pairs `a < b` in `S` are distinct. -/
@[to_additive
/-- In a linearly ordered additive commutative monoid, `S` is additive almost-Sidon if and only if
all sums of strictly ordered pairs `a < b` in `S` are distinct. -/]
theorem isAlmostMulSidon_iff_lt [LinearOrder α] {S : Set α} :
    IsAlmostMulSidon S ↔
      ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a < b →
        ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, d ∈ S → c < d → a * b = c * d → a = c ∧ b = d := by
  refine ⟨fun hS a ha b hb hab c hc d hd hcd heq ↦ ?_, fun h a ha b hb hab c hc d hd hcd heq ↦ ?_⟩
  · rcases hS ha hb hab.ne hc hd hcd.ne heq with h1 | ⟨rfl, rfl⟩
    · exact h1
    · exact (lt_asymm hab hcd).elim
  · rcases lt_or_gt_of_ne hab with hab' | hba' <;> rcases lt_or_gt_of_ne hcd with hcd' | hdc'
    · exact Or.inl (h ha hb hab' hc hd hcd' heq)
    · have h' := h ha hb hab' hd hc hdc' (heq.trans (mul_comm c d))
      exact Or.inr ⟨h'.1, h'.2⟩
    · have h' := h hb ha hba' hc hd hcd' ((mul_comm b a).trans heq)
      exact Or.inr ⟨h'.2, h'.1⟩
    · have h' := h hb ha hba' hd hc hdc' ((mul_comm b a).trans (heq.trans (mul_comm c d)))
      exact Or.inl ⟨h'.2, h'.1⟩

/-- An injective monoid homomorphism preserves and reflects `Set.IsAlmostMulSidon`. -/
@[to_additive
/-- An injective additive monoid homomorphism preserves and reflects `Set.IsAlmostAddSidon`. -/]
theorem isAlmostMulSidon_image_of_injective {β : Type*} [CommMonoid β]
    (f : α →* β) (hf : Function.Injective f) (S : Set α) :
    IsAlmostMulSidon (f '' S) ↔ IsAlmostMulSidon S := by
  refine ⟨fun h a ha b hb hab c hc d hd hcd heq ↦ ?_, fun h ↦ ?_⟩
  · have hmul : f a * f b = f c * f d := by rw [← map_mul, ← map_mul, heq]
    rcases h (mem_image_of_mem f ha) (mem_image_of_mem f hb) (hf.ne hab)
        (mem_image_of_mem f hc) (mem_image_of_mem f hd) (hf.ne hcd) hmul with
      ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · exact Or.inl ⟨hf hac, hf hbd⟩
    · exact Or.inr ⟨hf had, hf hbc⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd heq
    have hmul : a * b = c * d := hf (by rw [map_mul, map_mul, heq])
    rcases h ha hb (fun he ↦ hab (congrArg f he))
        hc hd (fun he ↦ hcd (congrArg f he)) hmul with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

end CommMonoid

section CommGroup

variable {G : Type*} [CommGroup G] {S : Set G}

/-- Multiplicative almost-Sidon sets in a commutative group are invariant under translation. -/
@[to_additive
/-- Additive almost-Sidon sets in an additive commutative group are invariant under
translation. -/]
theorem IsAlmostMulSidon.smul_set (hS : IsAlmostMulSidon S) (g : G) :
    IsAlmostMulSidon (g • S) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd heq
  have habcd : a * b = c * d := by
    apply mul_left_cancel (a := g * g)
    calc
      g * g * (a * b) = g • a * (g • b) := by simp [smul_eq_mul, mul_mul_mul_comm]
      _ = g • c * (g • d) := heq
      _ = g * g * (c * d) := by simp [smul_eq_mul, mul_mul_mul_comm]
  rcases hS ha hb (fun h ↦ hab (congrArg (g • ·) h))
      hc hd (fun h ↦ hcd (congrArg (g • ·) h)) habcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- A translate `g • S` is multiplicative almost-Sidon if and only if `S` is. -/
@[to_additive (attr := simp)
/-- A translate `g +ᵥ S` is additive almost-Sidon if and only if `S` is. -/]
theorem isAlmostMulSidon_smul_set {g : G} : IsAlmostMulSidon (g • S) ↔ IsAlmostMulSidon S :=
  ⟨fun h ↦ by simpa using h.smul_set g⁻¹, fun h ↦ h.smul_set g⟩

/-- Multiplicative almost-Sidon sets in a commutative group are invariant under inversion. -/
@[to_additive
/-- Additive almost-Sidon sets in an additive commutative group are invariant under negation. -/]
theorem IsAlmostMulSidon.inv (hS : IsAlmostMulSidon S) : IsAlmostMulSidon S⁻¹ := by
  intro a ha b hb hab c hc d hd hcd heq
  have habcd : a⁻¹ * b⁻¹ = c⁻¹ * d⁻¹ := by rw [← mul_inv, ← mul_inv, heq]
  rcases hS (mem_inv.mp ha) (mem_inv.mp hb) (inv_injective.ne hab)
      (mem_inv.mp hc) (mem_inv.mp hd) (inv_injective.ne hcd) habcd with
    ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact Or.inl ⟨inv_injective hac, inv_injective hbd⟩
  · exact Or.inr ⟨inv_injective had, inv_injective hbc⟩

/-- `S⁻¹` is multiplicative almost-Sidon if and only if `S` is. -/
@[to_additive (attr := simp)
/-- `-S` is additive almost-Sidon if and only if `S` is. -/]
theorem isAlmostMulSidon_inv : IsAlmostMulSidon S⁻¹ ↔ IsAlmostMulSidon S :=
  ⟨fun h ↦ by simpa using h.inv, fun h ↦ h.inv⟩

end CommGroup

section Module

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {S : Set V}

/-- Scaling an additive almost-Sidon subset of a `K`-module (in particular `ℝ`) by any scalar
yields an additive almost-Sidon set. -/
theorem IsAlmostAddSidon.smul_set (hS : IsAlmostAddSidon S) (s : K) :
    IsAlmostAddSidon (s • S) := by
  by_cases hs : s = 0
  · subst hs
    have hsub : ((0 : K) • S).Subsingleton := by rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩; simp
    exact hsub.isAlmostAddSidon
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd heq
    have habcd : a + b = c + d := smul_right_inj hs |>.mp (by simpa [smul_add] using heq)
    rcases hS ha hb (fun h ↦ hab (congrArg (s • ·) h))
        hc hd (fun h ↦ hcd (congrArg (s • ·) h)) habcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Scaling by a nonzero scalar preserves and reflects `Set.IsAlmostAddSidon`. -/
@[simp]
theorem isAlmostAddSidon_smul_set_iff {s : K} (hs : s ≠ 0) :
    IsAlmostAddSidon (s • S) ↔ IsAlmostAddSidon S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_set s⟩
  have hback : s⁻¹ • (s • S) = S := by ext x; simp [inv_smul_smul₀ hs]
  rw [← hback]
  exact h.smul_set s⁻¹

end Module

section Witnesses

/-- In `ℤ`, `{0, 1, 2}` is an additive almost-Sidon set. -/
theorem isAlmostAddSidon_zero_one_two_int : IsAlmostAddSidon ({0, 1, 2} : Set ℤ) := by
  simpa using (by decide : IsAlmostAddSidon (({0, 1, 2} : Finset ℤ) : Set ℤ))

/-- In `ℤ`, `{0, 1, 2}` is not an additive Sidon set. -/
theorem not_isAddSidon_zero_one_two_int : ¬ IsAddSidon ({0, 1, 2} : Set ℤ) := by
  simpa using (by decide : ¬ IsAddSidon (({0, 1, 2} : Finset ℤ) : Set ℤ))

/-- In `ℤ`, `{0, 1, 3}` is an additive Sidon set. -/
theorem isAddSidon_zero_one_three_int : IsAddSidon ({0, 1, 3} : Set ℤ) := by
  simpa using (by decide : IsAddSidon (({0, 1, 3} : Finset ℤ) : Set ℤ))

/-- In `ℝ`, `{0, 1, 2}` is an additive almost-Sidon set. -/
theorem isAlmostAddSidon_zero_one_two_real : IsAlmostAddSidon ({0, 1, 2} : Set ℝ) := by
  have himg : Int.castAddHom ℝ '' ({0, 1, 2} : Set ℤ) = ({0, 1, 2} : Set ℝ) := by
    ext x; simp
  rw [← himg, isAlmostAddSidon_image_of_injective _ Int.cast_injective]
  exact isAlmostAddSidon_zero_one_two_int

/-- In `ℝ`, `{0, 1, 2}` is not an additive Sidon set (since `0 + 2 = 1 + 1`). -/
theorem not_isAddSidon_zero_one_two_real : ¬ IsAddSidon ({0, 1, 2} : Set ℝ) := by
  intro h
  have h12 : (0 : ℝ) = 1 := by
    rcases isAddSidon_iff.mp h (by simp : (0 : ℝ) ∈ ({0, 1, 2} : Set ℝ))
        (by simp) (by simp) (by simp) (by norm_num : (0 : ℝ) + 2 = 1 + 1) with
      ⟨h01, _⟩ | ⟨h01, _⟩ <;> exact h01
  norm_num at h12

/-- In `ℝ`, `{0, 1, 3}` is an additive Sidon set (hence also almost-Sidon). -/
theorem isAddSidon_zero_one_three_real : IsAddSidon ({0, 1, 3} : Set ℝ) := by
  intro a ha b hb c hc d hd habcd
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;>
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩
    | (exfalso; norm_num at habcd)

end Witnesses

end Set

/-! ### 2. Binary pair sumsets and binary-sum complexity -/

namespace Finset

private lemma sum_ite_val_zero_const {α : Type*} [AddCommMonoid α] {θ : ℕ} (hθ : 1 ≤ θ)
    (a : α) : (∑ i : Fin θ, if i.val = 0 then a else 0) = a := by
  rw [Finset.sum_eq_single ⟨0, hθ⟩]
  · simp
  · intro i _ hi
    exact ite_eq_right_iff.mpr fun h0 ↦ absurd (Fin.ext h0) hi
  · simp

private lemma sum_ite_mem_eq_sum {α ι : Type*} [AddCommMonoid α] [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (f : ι → α) :
    (∑ i : ι, if i ∈ I then f i else 0) = ∑ i ∈ I, f i := by
  rw [← Finset.sum_filter]
  simp

section BinaryPairSumset

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- The binary pair sumset of two `θ`-tuples `x, y : Fin θ → α`, consisting of all sums
`∑ i, if i ∈ I then x i else y i` over subsets `I : Finset (Fin θ)`. -/
def binaryPairSumset {θ : ℕ} (x y : Fin θ → α) : Finset α :=
  (Finset.univ : Finset (Fin θ)).powerset.image fun I ↦ ∑ i, if i ∈ I then x i else y i

/-- Definitional equality unfolding `Finset.binaryPairSumset`. -/
theorem binaryPairSumset_def {θ : ℕ} (x y : Fin θ → α) :
    binaryPairSumset x y =
      (Finset.univ : Finset (Fin θ)).powerset.image fun I ↦ ∑ i, if i ∈ I then x i else y i :=
  rfl

/-- Membership characterization for `Finset.binaryPairSumset`. -/
@[simp, grind =]
theorem mem_binaryPairSumset_iff {θ : ℕ} {x y : Fin θ → α} {a : α} :
    a ∈ binaryPairSumset x y ↔ ∃ I : Finset (Fin θ), (∑ i, if i ∈ I then x i else y i) = a := by
  simp [binaryPairSumset]

/-- Every subset-selection sum `∑ i, if i ∈ I then x i else y i` lies in
`Finset.binaryPairSumset x y`. -/
theorem sum_ite_mem_binaryPairSumset {θ : ℕ} (x y : Fin θ → α) (I : Finset (Fin θ)) :
    (∑ i, if i ∈ I then x i else y i) ∈ binaryPairSumset x y :=
  mem_binaryPairSumset_iff.mpr ⟨I, rfl⟩

private lemma sum_mem_sum_finset {ι β : Type*} [AddCommMonoid β] [DecidableEq β]
    (s : Finset ι) (F : ι → Finset β) {f : ι → β} (hf : ∀ i ∈ s, f i ∈ F i) :
    ∑ i ∈ s, f i ∈ ∑ i ∈ s, F i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact Finset.add_mem_add (hf a (mem_insert_self a s))
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma mem_sum_finset {ι β : Type*} [AddCommMonoid β] [DecidableEq β]
    (s : Finset ι) (F : ι → Finset β) {w : β} (hw : w ∈ ∑ i ∈ s, F i) :
    ∃ f : ι → β, (∀ i ∈ s, f i ∈ F i) ∧ ∑ i ∈ s, f i = w := by
  classical
  induction s using Finset.induction generalizing w with
  | empty =>
    rw [Finset.sum_empty] at hw
    obtain rfl := mem_singleton.mp hw
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (notMem_empty _), Finset.sum_empty⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨f, hf, hsum⟩ := ih hy
    refine ⟨fun i ↦ if i = a then x else f i, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | his
      · simp [hx]
      · simp [ne_of_mem_of_not_mem his ha, hf i his]
    · rw [Finset.sum_insert ha, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hcongr : (∑ i ∈ s, if i = a then x else f i) = ∑ i ∈ s, f i :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hi) ha
      rw [hcongr, hsum]

/-- `Finset.binaryPairSumset x y` coincides with the iterated Minkowski sumset
`∑ i : Fin θ, ({x i, y i} : Finset α)`. -/
theorem binaryPairSumset_eq_sum {θ : ℕ} (x y : Fin θ → α) :
    binaryPairSumset x y = ∑ i : Fin θ, ({x i, y i} : Finset α) := by
  ext z
  rw [mem_binaryPairSumset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨I, rfl⟩
    refine sum_mem_sum_finset Finset.univ (fun i ↦ ({x i, y i} : Finset α)) fun i _ ↦ ?_
    split_ifs <;> simp
  · intro hz
    obtain ⟨f, hf, hsum⟩ := mem_sum_finset Finset.univ (fun i ↦ ({x i, y i} : Finset α)) hz
    refine ⟨Finset.univ.filter fun i ↦ f i = x i, ?_⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases mem_insert.mp (hf i (mem_univ i)) with hfx | hfy
    · simp [hfx]
    · have hfy' : f i = y i := mem_singleton.mp hfy
      by_cases hxy : x i = y i <;> simp [hfy', hxy, Ne.symm]

/-- A binary pair sumset of length `θ` has cardinality at most `2 ^ θ`. -/
theorem card_binaryPairSumset_le {θ : ℕ} (x y : Fin θ → α) :
    #(binaryPairSumset x y) ≤ 2 ^ θ :=
  card_image_le.trans_eq (by rw [card_powerset, card_univ, Fintype.card_fin])

/-- At length `0`, every binary pair sumset is `{0}`. -/
@[simp]
theorem binaryPairSumset_zero (x y : Fin 0 → α) : binaryPairSumset x y = {0} := by
  ext z; simp [eq_comm]

/-- Appending `(a, b)` via `Fin.snoc` adds `{a, b}` pointwise to the binary pair sumset. -/
theorem binaryPairSumset_snoc {θ : ℕ} (x y : Fin θ → α) (a b : α) :
    binaryPairSumset (Fin.snoc x a) (Fin.snoc y b) =
      binaryPairSumset x y + ({a, b} : Finset α) := by
  rw [binaryPairSumset_eq_sum, binaryPairSumset_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

omit [DecidableEq α] in
private lemma sum_castLE_zero {θ θ' : ℕ} (hθ : θ ≤ θ') (g : Fin θ' → α)
    (hg : ∀ i : Fin θ', ¬ i.val < θ → g i = 0) :
    (∑ i : Fin θ', g i) = ∑ i : Fin θ, g (Fin.castLE hθ i) := by
  have hsplit : (∑ i : Fin θ', g i) =
      ∑ i ∈ (Finset.univ : Finset (Fin θ)).map (Fin.castLEEmb hθ), g i := by
    refine (Finset.sum_subset (subset_univ _) fun i _ hi ↦ hg i ?_).symm
    exact fun hlt ↦ hi (mem_map.mpr ⟨⟨i.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
  rw [hsplit, Finset.sum_map]
  rfl

/-- Zero-padding `x, y : Fin θ → α` to length `θ' ≥ θ` leaves `binaryPairSumset` unchanged. -/
theorem binaryPairSumset_castLE {θ θ' : ℕ} (hθ : θ ≤ θ') (x y : Fin θ → α) :
    binaryPairSumset x y =
      binaryPairSumset
        (fun i : Fin θ' ↦ if hi : i.val < θ then x ⟨i.val, hi⟩ else 0)
        (fun i : Fin θ' ↦ if hi : i.val < θ then y ⟨i.val, hi⟩ else 0) := by
  rw [binaryPairSumset_eq_sum, binaryPairSumset_eq_sum]
  let g : Fin θ' → Finset α := fun i ↦
    if hi : i.val < θ then ({x ⟨i.val, hi⟩, y ⟨i.val, hi⟩} : Finset α) else 0
  have h0 : ({0, 0} : Finset α) = 0 := by ext; simp
  have hg : (fun i : Fin θ' ↦ ({if hi : i.val < θ then x ⟨i.val, hi⟩ else 0,
      if hi : i.val < θ then y ⟨i.val, hi⟩ else 0} : Finset α)) = g := by
    ext i z
    by_cases hi : i.val < θ <;> simp [g, hi, h0]
  rw [hg, sum_castLE_zero hθ g (fun i hi ↦ dite_eq_right_iff.mpr fun h ↦ (hi h).elim)]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  simp [g]

omit [DecidableEq α] in
private lemma sum_ite_vadd_first {θ : ℕ} (hθ : 1 ≤ θ) (s : α) (x y : Fin θ → α)
    (I : Finset (Fin θ)) :
    (∑ i : Fin θ, if i ∈ I then (if i.val = 0 then s + x i else x i)
        else (if i.val = 0 then s + y i else y i)) =
      s + ∑ i : Fin θ, if i ∈ I then x i else y i := by
  have hsplit : (∑ i : Fin θ, if i ∈ I then (if i.val = 0 then s + x i else x i)
      else (if i.val = 0 then s + y i else y i)) =
      (∑ i : Fin θ, if i.val = 0 then s else 0) + ∑ i : Fin θ, if i ∈ I then x i else y i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> abel
  rw [hsplit, sum_ite_val_zero_const hθ s]

/-- Translation of a nonempty-length binary pair sumset shifts its first coordinate pair. -/
theorem vadd_binaryPairSumset {θ : ℕ} (hθ : 1 ≤ θ) (s : α) (x y : Fin θ → α) :
    s +ᵥ binaryPairSumset x y =
      binaryPairSumset (fun i ↦ if i.val = 0 then s + x i else x i)
        (fun i ↦ if i.val = 0 then s + y i else y i) := by
  ext z
  simp only [mem_vadd_finset, mem_binaryPairSumset_iff, vadd_eq_add]
  exact ⟨by rintro ⟨_, ⟨I, rfl⟩, rfl⟩; exact ⟨I, sum_ite_vadd_first hθ s x y I⟩,
    by rintro ⟨I, rfl⟩; exact ⟨_, ⟨I, rfl⟩, (sum_ite_vadd_first hθ s x y I).symm⟩⟩

/-- Scaling a binary pair sumset scales both coordinate tuples. -/
theorem smul_binaryPairSumset {R : Type*} [Monoid R] [DistribMulAction R α]
    {θ : ℕ} (s : R) (x y : Fin θ → α) :
    s • binaryPairSumset x y = binaryPairSumset (fun i ↦ s • x i) (fun i ↦ s • y i) := by
  ext z
  simp only [mem_smul_finset, mem_binaryPairSumset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨I, rfl⟩, rfl⟩
    refine ⟨I, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl
  · rintro ⟨I, rfl⟩
    refine ⟨_, ⟨I, rfl⟩, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> rfl

end BinaryPairSumset

section HasBinarySumDecomp

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

/-- A finite subset `A` of an additive commutative monoid admits a *binary-sum decomposition* of
length `θ` if `A ⊆ binaryPairSumset x y` for some `x, y : Fin θ → α`. -/
def HasBinarySumDecomp (A : Finset α) (θ : ℕ) : Prop :=
  ∃ x y : Fin θ → α, A ⊆ binaryPairSumset x y

/-- Definitional equality unfolding `Finset.HasBinarySumDecomp`. -/
theorem hasBinarySumDecomp_def (A : Finset α) (θ : ℕ) :
    A.HasBinarySumDecomp θ = (∃ x y : Fin θ → α, A ⊆ binaryPairSumset x y) :=
  rfl

/-- Logical characterization of `Finset.HasBinarySumDecomp`. -/
@[grind =]
theorem hasBinarySumDecomp_iff {A : Finset α} {θ : ℕ} :
    A.HasBinarySumDecomp θ ↔ ∃ x y : Fin θ → α, A ⊆ binaryPairSumset x y :=
  Iff.rfl

/-- Subsets inherit binary-sum decompositions of the same length. -/
theorem HasBinarySumDecomp.mono {A B : Finset α} (hAB : A ⊆ B) {θ : ℕ}
    (hB : B.HasBinarySumDecomp θ) : A.HasBinarySumDecomp θ :=
  let ⟨x, y, hxy⟩ := hB
  ⟨x, y, hAB.trans hxy⟩

/-- Binary-sum decomposability is monotone in the length parameter `θ`. -/
theorem HasBinarySumDecomp.mono_length {A : Finset α} {θ θ' : ℕ} (hθ : θ ≤ θ')
    (hA : A.HasBinarySumDecomp θ) : A.HasBinarySumDecomp θ' :=
  let ⟨x, y, hxy⟩ := hA
  ⟨_, _, hxy.trans_eq (binaryPairSumset_castLE hθ x y)⟩

/-- If `A` admits a binary-sum decomposition of length `θ`, then `#A ≤ 2 ^ θ`. -/
theorem HasBinarySumDecomp.card_le_two_pow {A : Finset α} {θ : ℕ}
    (hA : A.HasBinarySumDecomp θ) : #A ≤ 2 ^ θ :=
  let ⟨x, y, hxy⟩ := hA
  (card_le_card hxy).trans (card_binaryPairSumset_le x y)

/-- If `A` admits a binary-sum decomposition of length `θ`, then `Nat.clog 2 #A ≤ θ`. -/
theorem HasBinarySumDecomp.clog_le {A : Finset α} {θ : ℕ}
    (hA : A.HasBinarySumDecomp θ) : Nat.clog 2 #A ≤ θ :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr hA.card_le_two_pow

/-- The empty finset admits a binary-sum decomposition of every length `θ`. -/
@[simp]
theorem hasBinarySumDecomp_empty (θ : ℕ) : (∅ : Finset α).HasBinarySumDecomp θ :=
  ⟨0, 0, empty_subset _⟩

/-- Every pair `{a, b}` admits a binary-sum decomposition of any length `θ ≥ 1`. -/
theorem hasBinarySumDecomp_pair (a b : α) {θ : ℕ} (hθ : 1 ≤ θ) :
    ({a, b} : Finset α).HasBinarySumDecomp θ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hθ
  refine ⟨Fin.cons a 0, Fin.cons b 0, fun z hz ↦ ?_⟩
  rw [mem_binaryPairSumset_iff]
  rcases mem_insert.mp hz with rfl | hb
  · exact ⟨{0}, by simp [Fin.sum_univ_succ]⟩
  · rw [mem_singleton.mp hb]
    exact ⟨∅, by simp [Fin.sum_univ_succ]⟩

/-- Every singleton `{a}` admits a binary-sum decomposition of any length `θ ≥ 1`. -/
theorem hasBinarySumDecomp_singleton (a : α) {θ : ℕ} (hθ : 1 ≤ θ) :
    ({a} : Finset α).HasBinarySumDecomp θ :=
  pair_eq_singleton a ▸ hasBinarySumDecomp_pair a a hθ

/-- Translating a binary-sum decomposition of length `θ ≥ 1` gives one of the same length. -/
theorem HasBinarySumDecomp.vadd {A : Finset α} {θ : ℕ} (hθ : 1 ≤ θ)
    (hA : A.HasBinarySumDecomp θ) (s : α) : (s +ᵥ A).HasBinarySumDecomp θ :=
  let ⟨x, y, hxy⟩ := hA
  ⟨_, _, (vadd_finset_subset_vadd_finset hxy).trans_eq (vadd_binaryPairSumset hθ s x y)⟩

end HasBinarySumDecomp

section HasBinarySumDecompGroup

variable {α : Type*} [AddCommGroup α] [DecidableEq α]

/-- Inserting an element into a nonempty finset with a length-`θ` decomposition yields a
length-`(θ + 1)` decomposition. -/
theorem HasBinarySumDecomp.insert_of_nonempty {A : Finset α} {θ : ℕ}
    (hA : A.HasBinarySumDecomp θ) (hne : A.Nonempty) (a : α) :
    (insert a A).HasBinarySumDecomp (θ + 1) := by
  obtain ⟨x, y, hxy⟩ := hA
  obtain ⟨b, hb⟩ := hne
  refine ⟨Fin.snoc x (a - b), Fin.snoc y 0, ?_⟩
  rw [binaryPairSumset_snoc]
  intro u hu
  rcases mem_insert.mp hu with rfl | huA
  · exact mem_add.mpr ⟨b, hxy hb, u - b, by simp, by abel⟩
  · exact mem_add.mpr ⟨u, hxy huA, 0, by simp, add_zero u⟩

/-- Every finite subset `A` of an additive commutative group with `#A ≥ 2` admits a binary-sum
decomposition of length `#A - 1`. -/
theorem hasBinarySumDecomp_card_sub_one {A : Finset α} (hA : 2 ≤ #A) :
    A.HasBinarySumDecomp (#A - 1) := by
  induction A using Finset.induction with
  | empty => simp at hA
  | @insert a s ha ih =>
    by_cases hs1 : #s ≤ 1
    · have hs_eq : #s = 1 := by rw [card_insert_of_notMem ha] at hA; omega
      obtain ⟨b, rfl⟩ := card_eq_one.mp hs_eq
      rw [show #(insert a ({b} : Finset α)) - 1 = 1 by
        rw [card_insert_of_notMem ha, card_singleton]]
      exact hasBinarySumDecomp_pair a b le_rfl
    · have hcard : #(insert a s) - 1 = (#s - 1) + 1 := by rw [card_insert_of_notMem ha]; omega
      rw [hcard]
      exact (ih (by omega)).insert_of_nonempty (card_pos.mp (by omega)) a

/-- Every finite subset `A` of an additive commutative group admits a binary-sum decomposition of
length `max 1 (#A - 1)`. -/
theorem hasBinarySumDecomp_max_one_card_sub_one (A : Finset α) :
    A.HasBinarySumDecomp (max 1 (#A - 1)) := by
  by_cases hA2 : 2 ≤ #A
  · rw [max_eq_right (by omega)]
    exact hasBinarySumDecomp_card_sub_one hA2
  · rw [max_eq_left (by omega)]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #A ≤ 1) with h0 | h1
    · rw [card_eq_zero.mp h0]
      exact hasBinarySumDecomp_empty 1
    · obtain ⟨a, rfl⟩ := card_eq_one.mp h1
      exact hasBinarySumDecomp_singleton a le_rfl

/-- Translation invariance of binary-sum decompositions of length `θ ≥ 1`. -/
theorem hasBinarySumDecomp_vadd {A : Finset α} {θ : ℕ} (hθ : 1 ≤ θ) (s : α) :
    (s +ᵥ A).HasBinarySumDecomp θ ↔ A.HasBinarySumDecomp θ :=
  ⟨fun h ↦ by simpa using h.vadd hθ (-s), fun h ↦ h.vadd hθ s⟩

/-- Nonzero scalar invariance of binary-sum decompositions over a division ring. -/
theorem hasBinarySumDecomp_smul {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [DecidableEq V] {A : Finset V} {θ : ℕ} {s : K} (hs : s ≠ 0) :
    (s • A).HasBinarySumDecomp θ ↔ A.HasBinarySumDecomp θ := by
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ?_, fun ⟨x, y, hxy⟩ ↦ ?_⟩
  · refine ⟨fun i ↦ s⁻¹ • x i, fun i ↦ s⁻¹ • y i, ?_⟩
    rw [← smul_binaryPairSumset]
    have hback : s⁻¹ • (s • A) = A := by ext v; simp [inv_smul_smul₀ hs]
    rw [← hback]
    exact smul_finset_subset_smul_finset hxy
  · refine ⟨fun i ↦ s • x i, fun i ↦ s • y i, ?_⟩
    rw [← smul_binaryPairSumset]
    exact smul_finset_subset_smul_finset hxy

end HasBinarySumDecompGroup

section BinarySumComplexity

/-- The *binary-sum complexity* of a finite subset `A : Finset ℝ` is the smallest positive
integer `θ` for which `A` admits a binary-sum decomposition of length `θ`. -/
noncomputable def binarySumComplexity (A : Finset ℝ) : ℕ :=
  sInf {θ : ℕ | 0 < θ ∧ A.HasBinarySumDecomp θ}

/-- Definitional equality unfolding `Finset.binarySumComplexity`. -/
theorem binarySumComplexity_def (A : Finset ℝ) :
    A.binarySumComplexity = sInf {θ : ℕ | 0 < θ ∧ A.HasBinarySumDecomp θ} :=
  rfl

/-- The set of admissible positive lengths `{θ : ℕ | 0 < θ ∧ A.HasBinarySumDecomp θ}` is
nonempty for every `A : Finset ℝ`. -/
theorem nonempty_binarySumComplexity_set (A : Finset ℝ) :
    {θ : ℕ | 0 < θ ∧ A.HasBinarySumDecomp θ}.Nonempty :=
  ⟨max 1 (#A - 1), lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _),
    hasBinarySumDecomp_max_one_card_sub_one A⟩

/-- Every finite subset of `ℝ` has binary-sum complexity at least `1`. -/
theorem one_le_binarySumComplexity (A : Finset ℝ) : 1 ≤ A.binarySumComplexity :=
  (Nat.sInf_mem (nonempty_binarySumComplexity_set A)).1

/-- Every finite subset of `ℝ` has strictly positive binary-sum complexity. -/
theorem binarySumComplexity_pos (A : Finset ℝ) : 0 < A.binarySumComplexity :=
  one_le_binarySumComplexity A

/-- Every finite subset `A : Finset ℝ` admits a binary-sum decomposition of length
`A.binarySumComplexity`. -/
theorem hasBinarySumDecomp_binarySumComplexity (A : Finset ℝ) :
    A.HasBinarySumDecomp A.binarySumComplexity :=
  (Nat.sInf_mem (nonempty_binarySumComplexity_set A)).2

/-- For `1 ≤ θ`, `A.binarySumComplexity ≤ θ` holds if and only if `A.HasBinarySumDecomp θ`. -/
theorem binarySumComplexity_le_iff {A : Finset ℝ} {θ : ℕ} (hθ : 1 ≤ θ) :
    A.binarySumComplexity ≤ θ ↔ A.HasBinarySumDecomp θ :=
  ⟨fun hle ↦ (hasBinarySumDecomp_binarySumComplexity A).mono_length hle,
    fun h ↦ Nat.sInf_le ⟨hθ, h⟩⟩

/-- Binary-sum complexity is monotone under finset inclusion. -/
theorem binarySumComplexity_mono {A B : Finset ℝ} (hAB : A ⊆ B) :
    A.binarySumComplexity ≤ B.binarySumComplexity :=
  (binarySumComplexity_le_iff (one_le_binarySumComplexity B)).mpr
    ((hasBinarySumDecomp_binarySumComplexity B).mono hAB)

end BinarySumComplexity

/-! ### 3. Equivalent formulations: positive-shift and binary-matrix representations -/

section AltDefs

/-- Positive-shift binary decomposition of length `θ`: `z i > 0` for all `i` and every `a ∈ A`
equals `s + ∑ i ∈ I, z i` for some `I : Finset (Fin θ)`. -/
def HasPosBinarySumDecomp {α : Type*} [AddCommMonoid α] [PartialOrder α]
    (A : Finset α) (θ : ℕ) : Prop :=
  ∃ (z : Fin θ → α) (s : α), (∀ i, 0 < z i) ∧ ∀ a ∈ A, ∃ I : Finset (Fin θ), a = s + ∑ i ∈ I, z i

/-- Definitional equality unfolding `Finset.HasPosBinarySumDecomp`. -/
theorem hasPosBinarySumDecomp_def {α : Type*} [AddCommMonoid α] [PartialOrder α]
    (A : Finset α) (θ : ℕ) :
    A.HasPosBinarySumDecomp θ =
      (∃ (z : Fin θ → α) (s : α), (∀ i, 0 < z i) ∧
        ∀ a ∈ A, ∃ I : Finset (Fin θ), a = s + ∑ i ∈ I, z i) :=
  rfl

/-- Logical characterization of `Finset.HasPosBinarySumDecomp`. -/
@[grind =]
theorem hasPosBinarySumDecomp_iff {α : Type*} [AddCommMonoid α] [PartialOrder α]
    {A : Finset α} {θ : ℕ} :
    A.HasPosBinarySumDecomp θ ↔
      ∃ (z : Fin θ → α) (s : α), (∀ i, 0 < z i) ∧
        ∀ a ∈ A, ∃ I : Finset (Fin θ), a = s + ∑ i ∈ I, z i :=
  Iff.rfl

/-- The strictly increasing enumeration vector `Fin #A → α` of a finite subset `A` of a linear
order `α`. -/
def sortedVec {α : Type*} [LinearOrder α] (A : Finset α) : Fin #A → α :=
  fun r ↦ (A.orderIsoOfFin rfl r : α)

/-- Definitional equality unfolding `Finset.sortedVec`. -/
theorem sortedVec_def {α : Type*} [LinearOrder α] (A : Finset α) :
    A.sortedVec = fun r ↦ (A.orderIsoOfFin rfl r : α) :=
  rfl

/-- `Finset.sortedVec` coincides with `Finset.orderEmbOfFin A rfl`. -/
theorem sortedVec_eq_orderEmbOfFin {α : Type*} [LinearOrder α] (A : Finset α) :
    A.sortedVec = A.orderEmbOfFin rfl :=
  rfl

/-- Every coordinate of `Finset.sortedVec A` belongs to `A`. -/
@[simp]
theorem sortedVec_mem {α : Type*} [LinearOrder α] (A : Finset α) (r : Fin #A) :
    A.sortedVec r ∈ A :=
  orderEmbOfFin_mem A rfl r

/-- `Finset.sortedVec A` is strictly increasing. -/
theorem sortedVec_strictMono {α : Type*} [LinearOrder α] (A : Finset α) :
    StrictMono A.sortedVec :=
  (A.orderEmbOfFin rfl).strictMono

/-- The range of `Finset.sortedVec A` equals `(A : Set α)`. -/
@[simp]
theorem range_sortedVec {α : Type*} [LinearOrder α] (A : Finset α) :
    Set.range A.sortedVec = (A : Set α) :=
  range_orderEmbOfFin A rfl

/-- Every element of `A` appears at some index of `Finset.sortedVec A`. -/
theorem exists_sortedVec_eq {α : Type*} [LinearOrder α] {A : Finset α} {a : α} (ha : a ∈ A) :
    ∃ r : Fin #A, A.sortedVec r = a := by
  have hmem : a ∈ Set.range A.sortedVec := by simpa [range_sortedVec] using ha
  exact hmem

/-- Binary-matrix representation of length `θ`: `B *ᵥ c = A.sortedVec` for a `{0, 1}`-matrix
`B` of size `#A × (θ + 1)` having an all-ones column. -/
def HasBinaryMatrixRep {α : Type*} [Ring α] [LinearOrder α] (A : Finset α) (θ : ℕ) : Prop :=
  ∃ B : Matrix (Fin #A) (Fin (θ + 1)) α,
    (∀ r j, B r j = 0 ∨ B r j = 1) ∧
    (∃ j₀, ∀ r, B r j₀ = 1) ∧
    ∃ c : Fin (θ + 1) → α, B *ᵥ c = A.sortedVec

/-- Definitional equality unfolding `Finset.HasBinaryMatrixRep`. -/
theorem hasBinaryMatrixRep_def {α : Type*} [Ring α] [LinearOrder α] (A : Finset α) (θ : ℕ) :
    A.HasBinaryMatrixRep θ =
      (∃ B : Matrix (Fin #A) (Fin (θ + 1)) α,
        (∀ r j, B r j = 0 ∨ B r j = 1) ∧
        (∃ j₀, ∀ r, B r j₀ = 1) ∧
        ∃ c : Fin (θ + 1) → α, B *ᵥ c = A.sortedVec) :=
  rfl

/-- Logical characterization of `Finset.HasBinaryMatrixRep`. -/
@[grind =]
theorem hasBinaryMatrixRep_iff {α : Type*} [Ring α] [LinearOrder α]
    {A : Finset α} {θ : ℕ} :
    A.HasBinaryMatrixRep θ ↔
      ∃ B : Matrix (Fin #A) (Fin (θ + 1)) α,
        (∀ r j, B r j = 0 ∨ B r j = 1) ∧
        (∃ j₀, ∀ r, B r j₀ = 1) ∧
        ∃ c : Fin (θ + 1) → α, B *ᵥ c = A.sortedVec :=
  Iff.rfl

/-- Row-permuted binary-matrix representation of `A` along an arbitrary bijection `e : ι ≃ A`. -/
def HasBinaryMatrixRepAlong {α ι : Type*} [Ring α]
    (A : Finset α) (e : ι ≃ A) (θ : ℕ) : Prop :=
  ∃ B : Matrix ι (Fin (θ + 1)) α,
    (∀ r j, B r j = 0 ∨ B r j = 1) ∧
    (∃ j₀, ∀ r, B r j₀ = 1) ∧
    ∃ c : Fin (θ + 1) → α, B *ᵥ c = fun r ↦ (e r : α)

/-- Definitional equality unfolding `Finset.HasBinaryMatrixRepAlong`. -/
theorem hasBinaryMatrixRepAlong_def {α ι : Type*} [Ring α]
    (A : Finset α) (e : ι ≃ A) (θ : ℕ) :
    A.HasBinaryMatrixRepAlong e θ =
      (∃ B : Matrix ι (Fin (θ + 1)) α,
        (∀ r j, B r j = 0 ∨ B r j = 1) ∧
        (∃ j₀, ∀ r, B r j₀ = 1) ∧
        ∃ c : Fin (θ + 1) → α, B *ᵥ c = fun r ↦ (e r : α)) :=
  rfl

/-- Logical characterization of `Finset.HasBinaryMatrixRepAlong`. -/
@[grind =]
theorem hasBinaryMatrixRepAlong_iff {α ι : Type*} [Ring α]
    {A : Finset α} {e : ι ≃ A} {θ : ℕ} :
    A.HasBinaryMatrixRepAlong e θ ↔
      ∃ B : Matrix ι (Fin (θ + 1)) α,
        (∀ r j, B r j = 0 ∨ B r j = 1) ∧
        (∃ j₀, ∀ r, B r j₀ = 1) ∧
        ∃ c : Fin (θ + 1) → α, B *ᵥ c = fun r ↦ (e r : α) :=
  Iff.rfl

end AltDefs

section Equivalences

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over any linearly ordered ring `R`, positive-shift binary decompositions and binary-matrix
representations are equivalent for all `θ : ℕ`. -/
theorem hasPosBinarySumDecomp_iff_hasBinaryMatrixRep {A : Finset R} {θ : ℕ} :
    A.HasPosBinarySumDecomp θ ↔ A.HasBinaryMatrixRep θ := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨z, s, hz, hA⟩
    have hI : ∀ r : Fin #A, ∃ I : Finset (Fin θ), A.sortedVec r = s + ∑ i ∈ I, z i :=
      fun r ↦ hA (A.sortedVec r) (sortedVec_mem A r)
    choose I hIr using hI
    let B : Matrix (Fin #A) (Fin (θ + 1)) R :=
      Matrix.of fun r j ↦ Fin.cases 1 (fun i ↦ if i ∈ I r then 1 else 0) j
    refine ⟨B, ?_, ⟨0, fun r ↦ by simp [B]⟩, Fin.cases s z, ?_⟩
    · intro r j
      cases j using Fin.cases with
      | zero => simp [B]
      | succ i => dsimp [B]; split_ifs <;> simp
    · ext r
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]
      simp only [B, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, one_mul]
      rw [hIr r, ← sum_ite_mem_eq_sum (I r) z]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
  · rintro ⟨B, hB01, ⟨j₀, hj₀⟩, c, hBc⟩
    let d : Fin θ → R := fun i ↦ c (j₀.succAbove i)
    let z : Fin θ → R := fun i ↦ if 0 < d i then d i else if d i < 0 then -d i else 1
    let s : R := c j₀ + ∑ i : Fin θ, if d i < 0 then d i else 0
    refine ⟨z, s, ?_, ?_⟩
    · intro i
      dsimp [z]
      split_ifs with hpos hneg
      · exact hpos
      · exact neg_pos.mpr hneg
      · exact zero_lt_one
    · intro a ha
      obtain ⟨r, rfl⟩ := exists_sortedVec_eq ha
      let P : Fin θ → Prop := fun i ↦
        (0 < d i ∧ B r (j₀.succAbove i) = 1) ∨ (d i < 0 ∧ B r (j₀.succAbove i) = 0)
      refine ⟨Finset.univ.filter P, ?_⟩
      have hrow : A.sortedVec r = c j₀ + ∑ i : Fin θ, B r (j₀.succAbove i) * d i := by
        have h1 : A.sortedVec r = (B *ᵥ c) r := congrFun hBc.symm r
        rw [h1, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succAbove _ j₀, hj₀ r, one_mul]
      rw [hrow, show s + ∑ i ∈ Finset.univ.filter P, z i =
          c j₀ + ∑ i : Fin θ, ((if d i < 0 then d i else 0) + if P i then z i else 0) by
        dsimp [s]
        rw [add_assoc, Finset.sum_filter, ← Finset.sum_add_distrib]]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hB01 r (j₀.succAbove i) with h0 | h1 <;>
        rcases lt_trichotomy (d i) 0 with hdneg | hd0 | hdpos
      · simp [P, z, h0, hdneg, hdneg.not_gt]
      · simp [P, z, h0, hd0]
      · simp [P, z, h0, hdpos, hdpos.not_gt]
      · simp [P, z, h1, hdneg, hdneg.not_gt]
      · simp [P, z, h1, hd0]
      · simp [P, z, h1, hdpos, hdpos.not_gt]

/-- Over any linearly ordered ring `R`, binary-sum decompositions and positive-shift binary
decompositions are equivalent for every `1 ≤ θ`. -/
theorem hasBinarySumDecomp_iff_hasPosBinarySumDecomp {A : Finset R} {θ : ℕ} (hθ : 1 ≤ θ) :
    A.HasBinarySumDecomp θ ↔ A.HasPosBinarySumDecomp θ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy⟩
    let z : Fin θ → R := fun i ↦ if x i = y i then 1 else max (x i) (y i) - min (x i) (y i)
    refine ⟨z, ∑ i : Fin θ, min (x i) (y i), fun i ↦ ?_, fun a ha ↦ ?_⟩
    · dsimp [z]
      split_ifs with heq
      · exact zero_lt_one
      · exact sub_pos.mpr (min_lt_max.mpr heq)
    · obtain ⟨J, rfl⟩ := mem_binaryPairSumset_iff.mp (hxy ha)
      let t : Fin θ → R := fun i ↦ if i ∈ J then x i else y i
      let I : Finset (Fin θ) := Finset.univ.filter fun i ↦ t i ≠ min (x i) (y i)
      refine ⟨I, ?_⟩
      rw [← sum_ite_mem_eq_sum I z, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change t i = min (x i) (y i) + if i ∈ I then z i else 0
      by_cases heq : x i = y i
      · have ht : t i = min (x i) (y i) := by simp [t, heq]
        simp [I, ht]
      · by_cases htm : t i = min (x i) (y i)
        · simp [I, htm]
        · by_cases hiJ : i ∈ J <;> rcases le_total (x i) (y i) with hle | hle <;>
            simp_all [t, z, I]
  · rintro ⟨z, s, _, hA⟩
    refine ⟨fun i ↦ if i.val = 0 then z i + s else z i,
      fun i ↦ if i.val = 0 then s else 0, fun a ha ↦ ?_⟩
    obtain ⟨I, rfl⟩ := hA a ha
    rw [mem_binaryPairSumset_iff]
    refine ⟨I, ?_⟩
    have hsplit : (∑ i : Fin θ, if i ∈ I then (if i.val = 0 then z i + s else z i)
        else (if i.val = 0 then s else 0)) =
        (∑ i : Fin θ, if i.val = 0 then s else 0) + ∑ i : Fin θ, if i ∈ I then z i else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> abel
    rw [hsplit, sum_ite_val_zero_const hθ s, sum_ite_mem_eq_sum I z]

/-- Over any linearly ordered ring `R`, binary-sum decompositions and binary-matrix representations
are equivalent for every `1 ≤ θ`. -/
theorem hasBinarySumDecomp_iff_hasBinaryMatrixRep {A : Finset R} {θ : ℕ} (hθ : 1 ≤ θ) :
    A.HasBinarySumDecomp θ ↔ A.HasBinaryMatrixRep θ :=
  (hasBinarySumDecomp_iff_hasPosBinarySumDecomp hθ).trans
    hasPosBinarySumDecomp_iff_hasBinaryMatrixRep

omit [IsStrictOrderedRing R] in
/-- Row-order independence of binary-matrix representations along any bijection `e : ι ≃ A`. -/
theorem hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong {ι : Type*}
    {A : Finset R} (e : ι ≃ A) {θ : ℕ} :
    A.HasBinaryMatrixRep θ ↔ A.HasBinaryMatrixRepAlong e θ := by
  let σ : ι ≃ Fin #A := e.trans (A.orderIsoOfFin rfl).toEquiv.symm
  refine ⟨?_, ?_⟩
  · rintro ⟨B, hB01, ⟨j₀, hj₀⟩, c, hBc⟩
    refine ⟨Matrix.of fun r j ↦ B (σ r) j, fun r j ↦ hB01 (σ r) j, ⟨j₀, fun r ↦ hj₀ (σ r)⟩,
      c, ?_⟩
    ext r
    change (B *ᵥ c) (σ r) = (e r : R)
    rw [hBc]
    simp [sortedVec, σ]
  · rintro ⟨B, hB01, ⟨j₀, hj₀⟩, c, hBc⟩
    refine ⟨Matrix.of fun r j ↦ B (σ.symm r) j, fun r j ↦ hB01 (σ.symm r) j,
      ⟨j₀, fun r ↦ hj₀ (σ.symm r)⟩, c, ?_⟩
    ext r
    change (B *ᵥ c) (σ.symm r) = A.sortedVec r
    rw [hBc]
    simp [sortedVec, σ]

/-- `A.binarySumComplexity` equals the minimal positive `θ` under positive-shift binary
decompositions. -/
theorem binarySumComplexity_eq_sInf_hasPosBinarySumDecomp (A : Finset ℝ) :
    A.binarySumComplexity = sInf {θ : ℕ | 0 < θ ∧ A.HasPosBinarySumDecomp θ} := by
  rw [binarySumComplexity_def]
  congr 1; ext θ
  exact and_congr_right fun hθ ↦ hasBinarySumDecomp_iff_hasPosBinarySumDecomp hθ

/-- `A.binarySumComplexity` equals the minimal positive `θ` under binary-matrix representations. -/
theorem binarySumComplexity_eq_sInf_hasBinaryMatrixRep (A : Finset ℝ) :
    A.binarySumComplexity = sInf {θ : ℕ | 0 < θ ∧ A.HasBinaryMatrixRep θ} := by
  rw [binarySumComplexity_def]
  congr 1; ext θ
  exact and_congr_right fun hθ ↦ hasBinarySumDecomp_iff_hasBinaryMatrixRep hθ

/-- `A.binarySumComplexity` equals the minimal positive `θ` under binary-matrix representations
along any bijection `e : ι ≃ A`. -/
theorem binarySumComplexity_eq_sInf_hasBinaryMatrixRepAlong {ι : Type*}
    {A : Finset ℝ} (e : ι ≃ A) :
    A.binarySumComplexity = sInf {θ : ℕ | 0 < θ ∧ A.HasBinaryMatrixRepAlong e θ} := by
  rw [binarySumComplexity_eq_sInf_hasBinaryMatrixRep]
  congr 1; ext θ
  exact and_congr_right fun _ ↦ hasBinaryMatrixRep_iff_hasBinaryMatrixRepAlong e

end Equivalences

/-! ### 4. Cardinality bounds, affine invariance, and vector decomposition -/

section BoundsAndInvariance

/-- Logarithmic lower bound on binary-sum complexity: `Nat.clog 2 #A ≤ A.binarySumComplexity`. -/
theorem clog_le_binarySumComplexity (A : Finset ℝ) :
    Nat.clog 2 #A ≤ A.binarySumComplexity :=
  (hasBinarySumDecomp_binarySumComplexity A).clog_le

/-- Linear upper bound on binary-sum complexity for sets of cardinality at least `2`:
`A.binarySumComplexity ≤ #A - 1`. -/
theorem binarySumComplexity_le_card_sub_one {A : Finset ℝ} (hA : 2 ≤ #A) :
    A.binarySumComplexity ≤ #A - 1 :=
  (binarySumComplexity_le_iff (by omega)).mpr (hasBinarySumDecomp_card_sub_one hA)

/-- The empty finset in `ℝ` has binary-sum complexity `1`. -/
@[simp]
theorem binarySumComplexity_empty : (∅ : Finset ℝ).binarySumComplexity = 1 :=
  le_antisymm ((binarySumComplexity_le_iff le_rfl).mpr (hasBinarySumDecomp_empty 1))
    (one_le_binarySumComplexity ∅)

/-- Every singleton finset `{a}` in `ℝ` has binary-sum complexity `1`. -/
@[simp]
theorem binarySumComplexity_singleton (a : ℝ) : ({a} : Finset ℝ).binarySumComplexity = 1 :=
  le_antisymm ((binarySumComplexity_le_iff le_rfl).mpr (hasBinarySumDecomp_singleton a le_rfl))
    (one_le_binarySumComplexity {a})

/-- Every pair `{a, b}` in `ℝ` has binary-sum complexity `1`. -/
@[simp]
theorem binarySumComplexity_pair (a b : ℝ) : ({a, b} : Finset ℝ).binarySumComplexity = 1 :=
  le_antisymm ((binarySumComplexity_le_iff le_rfl).mpr (hasBinarySumDecomp_pair a b le_rfl))
    (one_le_binarySumComplexity {a, b})

/-- Translation invariance of `Finset.binarySumComplexity`. -/
@[simp]
theorem binarySumComplexity_vadd (s : ℝ) (A : Finset ℝ) :
    (s +ᵥ A).binarySumComplexity = A.binarySumComplexity := by
  rw [binarySumComplexity_def, binarySumComplexity_def]
  congr 1; ext θ
  exact and_congr_right fun hθ ↦ hasBinarySumDecomp_vadd hθ s

/-- Nonzero scaling invariance of `Finset.binarySumComplexity`. -/
@[simp]
theorem binarySumComplexity_smul {s : ℝ} (hs : s ≠ 0) (A : Finset ℝ) :
    (s • A).binarySumComplexity = A.binarySumComplexity := by
  rw [binarySumComplexity_def, binarySumComplexity_def]
  congr 1; ext θ
  exact and_congr_right fun _ ↦ hasBinarySumDecomp_smul hs

/-- Negation invariance of `Finset.binarySumComplexity`. -/
@[simp]
theorem binarySumComplexity_neg (A : Finset ℝ) :
    (-A).binarySumComplexity = A.binarySumComplexity := by
  have hneg : -A = (-1 : ℝ) • A := by
    ext x
    simp only [mem_neg, mem_smul_finset, smul_eq_mul, neg_one_mul]
  rw [hneg]
  exact binarySumComplexity_smul (by norm_num) A

/-- Two-valued vector decomposition lemma: for `1 ≤ θ` and `#A ≤ k`, `A.binarySumComplexity ≤ θ`
if and only if every vector `w : Fin k → ℝ` with entries in `A` decomposes as `w j = ∑ i, u i j`
with `u i j ∈ {x i, y i}` for some `x, y : Fin θ → ℝ`. -/
theorem binarySumComplexity_le_iff_exists_twoValued_decomp {A : Finset ℝ} {θ k : ℕ}
    (hθ : 1 ≤ θ) (hk : #A ≤ k) :
    A.binarySumComplexity ≤ θ ↔
      ∀ w : Fin k → ℝ, (∀ j, w j ∈ A) →
        ∃ x y : Fin θ → ℝ, ∃ u : Fin θ → Fin k → ℝ,
          (∀ i j, u i j = x i ∨ u i j = y i) ∧ ∀ j, w j = ∑ i, u i j := by
  rw [binarySumComplexity_le_iff hθ]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, hxy⟩ w hw
    have hI : ∀ j : Fin k, ∃ I : Finset (Fin θ), (∑ i, if i ∈ I then x i else y i) = w j :=
      fun j ↦ mem_binaryPairSumset_iff.mp (hxy (hw j))
    choose I hIj using hI
    refine ⟨x, y, fun i j ↦ if i ∈ I j then x i else y i, fun i j ↦ ?_, fun j ↦ (hIj j).symm⟩
    dsimp only
    split_ifs <;> simp
  · intro h
    rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact hasBinarySumDecomp_empty θ
    · let w : Fin k → ℝ := fun j ↦ if hj : j.val < #A then A.sortedVec ⟨j.val, hj⟩ else a₀
      have hw : ∀ j : Fin k, w j ∈ A := fun j ↦ by
        dsimp [w]
        split_ifs with hj
        · exact sortedVec_mem A ⟨j.val, hj⟩
        · exact ha₀
      obtain ⟨x, y, u, huv, hwsum⟩ := h w hw
      refine ⟨x, y, fun a ha ↦ ?_⟩
      obtain ⟨r, rfl⟩ := exists_sortedVec_eq ha
      let j : Fin k := ⟨r.val, r.isLt.trans_le hk⟩
      have hj : w j = A.sortedVec r := by simp [w, j, r.isLt]
      rw [mem_binaryPairSumset_iff]
      refine ⟨Finset.univ.filter fun i : Fin θ ↦ u i j = x i, ?_⟩
      rw [← hj, hwsum j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases huv i j with hux | huy
      · simp [hux]
      · by_cases hxy : x i = y i <;> simp [huy, hxy, Ne.symm]

/-- Equivalent form of the two-valued vector decomposition lemma stated without exposing `x, y`:
each summand vector `u i : Fin k → ℝ` takes at most two values. -/
theorem binarySumComplexity_le_iff_forall_twoValued {A : Finset ℝ} {θ k : ℕ}
    (hθ : 1 ≤ θ) (hk : #A ≤ k) :
    A.binarySumComplexity ≤ θ ↔
      ∀ w : Fin k → ℝ, (∀ j, w j ∈ A) →
        ∃ u : Fin θ → Fin k → ℝ,
          (∀ i, (Set.range (u i)).Subsingleton ∨ ∃ a b : ℝ, ∀ j, u i j = a ∨ u i j = b) ∧
          ∀ j, w j = ∑ i, u i j := by
  rw [binarySumComplexity_le_iff_exists_twoValued_decomp hθ hk]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨x, y, u, huv, hsum⟩ := h w hw
    exact ⟨u, fun i ↦ Or.inr ⟨x i, y i, huv i⟩, hsum⟩
  · obtain ⟨u, hu, hsum⟩ := h w hw
    have hex : ∀ i : Fin θ, ∃ a b : ℝ, ∀ j : Fin k, u i j = a ∨ u i j = b := fun i ↦ by
      rcases hu i with hsub | hab
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact ⟨0, 0, fun j ↦ Fin.elim0 j⟩
        · exact ⟨u i ⟨0, hkpos⟩, u i ⟨0, hkpos⟩,
            fun j ↦ Or.inl (hsub (Set.mem_range_self j) (Set.mem_range_self _))⟩
      · exact hab
    choose x y hxy using hex
    exact ⟨x, y, u, hxy, hsum⟩

end BoundsAndInvariance

/-! ### 5. Small sets, arithmetic progressions, and highest complexity -/

section SmallSetsAndExtremals

/-- Every finite subset of `ℝ` of cardinality `3` has binary-sum complexity `2`. -/
theorem binarySumComplexity_eq_two_of_card_eq_three {A : Finset ℝ} (hA : #A = 3) :
    A.binarySumComplexity = 2 := by
  have hlo : 2 ≤ A.binarySumComplexity := by
    have hc := clog_le_binarySumComplexity A
    rw [hA] at hc
    exact le_trans (by decide : 2 ≤ Nat.clog 2 3) hc
  have hhi : A.binarySumComplexity ≤ 2 := by
    have hb := binarySumComplexity_le_card_sub_one (by omega : 2 ≤ #A)
    omega
  omega

/-- Every three-element set `{a, b, c}` of pairwise distinct real numbers has complexity `2`. -/
theorem binarySumComplexity_triple {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℝ).binarySumComplexity = 2 := by
  apply binarySumComplexity_eq_two_of_card_eq_three
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]

private lemma card_four_of_lt {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    #({a, b, c, d} : Finset ℝ) = 4 := by
  rw [card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne]),
    card_insert_of_notMem (by simp [hbc.ne, (hbc.trans hcd).ne]), card_pair hcd.ne]

private lemma four_bounds_of_lt {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    2 ≤ ({a, b, c, d} : Finset ℝ).binarySumComplexity ∧
      ({a, b, c, d} : Finset ℝ).binarySumComplexity ≤ 3 := by
  have hcard := card_four_of_lt hab hbc hcd
  have hlo : 2 ≤ ({a, b, c, d} : Finset ℝ).binarySumComplexity := by
    have hc := clog_le_binarySumComplexity ({a, b, c, d} : Finset ℝ)
    rw [hcard] at hc
    exact le_trans (by decide : 2 ≤ Nat.clog 2 4) hc
  have hhi : ({a, b, c, d} : Finset ℝ).binarySumComplexity ≤ 3 := by
    have hb := binarySumComplexity_le_card_sub_one (by omega : 2 ≤ #({a, b, c, d} : Finset ℝ))
    omega
  exact ⟨hlo, hhi⟩

/-- Ordered size-4 classification: for `a < b < c < d` in `ℝ`,
`({a, b, c, d} : Finset ℝ).binarySumComplexity = 2 ↔ a + d = b + c`. -/
theorem binarySumComplexity_four_eq_two_iff {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℝ).binarySumComplexity = 2 ↔ a + d = b + c := by
  let A : Finset ℝ := {a, b, c, d}
  obtain ⟨hlo, _⟩ := four_bounds_of_lt hab hbc hcd
  refine ⟨fun h2 ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨z, s, hz, hA⟩ :=
      (hasBinarySumDecomp_iff_hasPosBinarySumDecomp (by decide : 1 ≤ 2)).mp
        ((binarySumComplexity_le_iff (by decide : 1 ≤ 2)).mp h2.le)
    obtain ⟨Ia, ha⟩ := hA a (by simp)
    obtain ⟨Ib, hb⟩ := hA b (by simp)
    obtain ⟨Ic, hc⟩ := hA c (by simp)
    obtain ⟨Id, hd⟩ := hA d (by simp)
    have hinj : ∀ I J : Finset (Fin 2), ∀ u v : ℝ, u ≠ v →
        u = s + ∑ i ∈ I, z i → v = s + ∑ i ∈ J, z i → I ≠ J := by
      rintro I J u v huv rfl rfl hIJ; exact huv (by rw [hIJ])
    have hIab : Ia ≠ Ib := hinj Ia Ib a b hab.ne ha hb
    have hIac : Ia ≠ Ic := hinj Ia Ic a c (hab.trans hbc).ne ha hc
    have hIad : Ia ≠ Id := hinj Ia Id a d (hab.trans (hbc.trans hcd)).ne ha hd
    have hIbc : Ib ≠ Ic := hinj Ib Ic b c hbc.ne hb hc
    have hIbd : Ib ≠ Id := hinj Ib Id b d (hbc.trans hcd).ne hb hd
    have hIcd : Ic ≠ Id := hinj Ic Id c d hcd.ne hc hd
    have h4 : #({Ia, Ib, Ic, Id} : Finset (Finset (Fin 2))) = 4 := by
      rw [card_insert_of_notMem (by simp [hIab, hIac, hIad]),
        card_insert_of_notMem (by simp [hIbc, hIbd]), card_pair hIcd]
    have h_eq_of_miss : ∀ {K : Finset (Fin 2)} {X : Finset (Finset (Fin 2))},
        (∀ I ∈ ({Ia, Ib, Ic, Id} : Finset (Finset (Fin 2))), I = K ∨ I ∈ X) →
        #X ≤ 3 → K ∈ ({Ia, Ib, Ic, Id} : Finset (Finset (Fin 2))) := by
      intro K X hmem hX
      by_contra hK
      have hsub : ({Ia, Ib, Ic, Id} : Finset (Finset (Fin 2))) ⊆ X := fun I hI ↦
        (hmem I hI).resolve_left fun heq ↦ hK (heq ▸ hI)
      have := (card_le_card hsub).trans hX
      omega
    have hIa0 : Ia = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hne
      have hs_lt : s < a := by
        have hpos : 0 < ∑ j ∈ Ia, z j := Finset.sum_pos' (fun j _ ↦ (hz j).le) ⟨i, hi, hz i⟩
        linarith
      have hK := h_eq_of_miss (K := ∅) (X := Finset.univ.erase ∅) (fun I _ ↦
        if h0 : I = ∅ then Or.inl h0 else Or.inr (mem_erase.mpr ⟨h0, mem_univ I⟩)) (by decide)
      rcases mem_insert.mp hK with rfl | hK
      · exact hne rfl
      · rcases mem_insert.mp hK with rfl | hK
        · simp at hb; linarith
        · rcases mem_insert.mp hK with rfl | hK
          · simp at hc; linarith
          · rw [← mem_singleton.mp hK] at hd; simp at hd; linarith
    have hId1 : Id = Finset.univ := by
      by_contra hne
      obtain ⟨k, _, hk⟩ := exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨subset_univ Id, hne⟩)
      have hsum_lt : ∑ i ∈ Id, z i < z 0 + z 1 := by
        rw [← Fin.sum_univ_two z]
        exact Finset.sum_lt_sum_of_subset (subset_univ Id) (mem_univ k) hk (hz k)
          fun j _ _ ↦ (hz j).le
      have hK := h_eq_of_miss (K := Finset.univ) (X := Finset.univ.erase Finset.univ) (fun I _ ↦
        if hU : I = Finset.univ then Or.inl hU else Or.inr (mem_erase.mpr ⟨hU, mem_univ I⟩))
        (by decide)
      rcases mem_insert.mp hK with rfl | hK
      · exact absurd hIa0 (by decide)
      · rcases mem_insert.mp hK with rfl | hK
        · rw [Fin.sum_univ_two] at hb; linarith
        · rcases mem_insert.mp hK with rfl | hK
          · rw [Fin.sum_univ_two] at hc; linarith
          · exact hne (mem_singleton.mp hK).symm
    have h_cases : ∀ I : Finset (Fin 2), I ≠ ∅ → I ≠ Finset.univ → I = {0} ∨ I = {1} := by
      decide
    have ha_val : a = s := by simp [ha, hIa0]
    have hd_val : d = s + z 0 + z 1 := by rw [hd, hId1, Fin.sum_univ_two]; ring
    rcases h_cases Ib (by rw [← hIa0]; exact hIab.symm) (by rw [← hId1]; exact hIbd) with
      rfl | rfl <;>
      rcases h_cases Ic (by rw [← hIa0]; exact hIac.symm) (by rw [← hId1]; exact hIcd) with
      rfl | rfl
    · exact (hIbc rfl).elim
    · simp only [Finset.sum_singleton] at hb hc; linarith
    · simp only [Finset.sum_singleton] at hb hc; linarith
    · exact (hIbc rfl).elim
  · refine le_antisymm ?_ hlo
    rw [binarySumComplexity_le_iff (by decide : 1 ≤ 2)]
    refine ⟨![a, 0], ![b, c - a], fun u hu ↦ ?_⟩
    rw [mem_binaryPairSumset_iff]
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨Finset.univ, by simp [Fin.sum_univ_two]⟩
    · exact ⟨{1}, by simp [Fin.sum_univ_two]⟩
    · exact ⟨{0}, by simp [Fin.sum_univ_two]⟩
    · exact ⟨∅, by simp [Fin.sum_univ_two]; linarith⟩

/-- Ordered size-4 classification: for `a < b < c < d` in `ℝ`,
`({a, b, c, d} : Finset ℝ).binarySumComplexity = 3 ↔ a + d ≠ b + c`. -/
theorem binarySumComplexity_four_eq_three_iff {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℝ).binarySumComplexity = 3 ↔ a + d ≠ b + c := by
  obtain ⟨hlo, hhi⟩ := four_bounds_of_lt hab hbc hcd
  have h2 := (binarySumComplexity_four_eq_two_iff hab hbc hcd).not
  exact ⟨fun h3 ↦ h2.mp (by omega), fun hne ↦ by have := h2.mpr hne; omega⟩

private lemma finset_eq_four_orderEmbOfFin {A : Finset ℝ} (hA : #A = 4) :
    A = {A.orderEmbOfFin hA 0, A.orderEmbOfFin hA 1,
      A.orderEmbOfFin hA 2, A.orderEmbOfFin hA 3} := by
  have himg := image_orderEmbOfFin_univ A hA
  ext x
  conv_lhs => rw [← himg]
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · fin_cases i <;> simp [← hi]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Size-4 classification via `Finset.orderEmbOfFin`: `A.binarySumComplexity = 2` iff the sum
of extreme sorted elements equals the sum of the middle two. -/
theorem binarySumComplexity_eq_two_iff_of_card_eq_four {A : Finset ℝ} (hA : #A = 4) :
    A.binarySumComplexity = 2 ↔
      A.orderEmbOfFin hA 0 + A.orderEmbOfFin hA 3 =
        A.orderEmbOfFin hA 1 + A.orderEmbOfFin hA 2 := by
  let e := A.orderEmbOfFin hA
  rw [congrArg binarySumComplexity (finset_eq_four_orderEmbOfFin hA)]
  exact binarySumComplexity_four_eq_two_iff
    (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))

/-- Size-4 classification via `Finset.orderEmbOfFin`: `A.binarySumComplexity = 3` iff the sum
of extreme sorted elements differs from the sum of the middle two. -/
theorem binarySumComplexity_eq_three_iff_of_card_eq_four {A : Finset ℝ} (hA : #A = 4) :
    A.binarySumComplexity = 3 ↔
      A.orderEmbOfFin hA 0 + A.orderEmbOfFin hA 3 ≠
        A.orderEmbOfFin hA 1 + A.orderEmbOfFin hA 2 := by
  let e := A.orderEmbOfFin hA
  rw [congrArg binarySumComplexity (finset_eq_four_orderEmbOfFin hA)]
  exact binarySumComplexity_four_eq_three_iff
    (e.strictMono (by decide)) (e.strictMono (by decide)) (e.strictMono (by decide))

private lemma sum_eq_four_orderEmbOfFin {A : Finset ℝ} (hA : #A = 4) :
    ∑ x ∈ A, x = A.orderEmbOfFin hA 0 + A.orderEmbOfFin hA 1 +
      A.orderEmbOfFin hA 2 + A.orderEmbOfFin hA 3 := by
  conv_lhs => rw [← image_orderEmbOfFin_univ A hA]
  rw [Finset.sum_image fun i _ j _ h ↦ (A.orderEmbOfFin hA).injective h, Fin.sum_univ_four]

/-- Size-4 classification via `min'`, `max'`, and `∑ x ∈ A, x`. -/
theorem binarySumComplexity_eq_two_iff_min_max_of_card_eq_four {A : Finset ℝ} (hA : #A = 4) :
    A.binarySumComplexity = 2 ↔
      2 * (A.min' (card_pos.mp (by omega)) + A.max' (card_pos.mp (by omega))) = ∑ x ∈ A, x := by
  rw [binarySumComplexity_eq_two_iff_of_card_eq_four hA,
    ← orderEmbOfFin_zero (s := A) hA (by decide),
    ← orderEmbOfFin_last (s := A) hA (by decide), sum_eq_four_orderEmbOfFin hA]
  change A.orderEmbOfFin hA 0 + A.orderEmbOfFin hA 3 = _ ↔
    2 * (A.orderEmbOfFin hA 0 + A.orderEmbOfFin hA 3) = _
  constructor <;> intro h <;> linarith

/-- Size-4 classification (`= 3`) via `min'`, `max'`, and `∑ x ∈ A, x`. -/
theorem binarySumComplexity_eq_three_iff_min_max_of_card_eq_four {A : Finset ℝ} (hA : #A = 4) :
    A.binarySumComplexity = 3 ↔
      2 * (A.min' (card_pos.mp (by omega)) + A.max' (card_pos.mp (by omega))) ≠ ∑ x ∈ A, x := by
  rw [binarySumComplexity_eq_three_iff_of_card_eq_four hA,
    ← orderEmbOfFin_zero (s := A) hA (by decide),
    ← orderEmbOfFin_last (s := A) hA (by decide), sum_eq_four_orderEmbOfFin hA]
  change A.orderEmbOfFin hA 0 + A.orderEmbOfFin hA 3 ≠ _ ↔
    2 * (A.orderEmbOfFin hA 0 + A.orderEmbOfFin hA 3) ≠ _
  constructor <;> intro h heq <;> exact h (by linarith)

/-- Concrete size-4 witness: `{1, 2, 3, 4}` has binary-sum complexity `2`. -/
theorem binarySumComplexity_one_two_three_four :
    ({1, 2, 3, 4} : Finset ℝ).binarySumComplexity = 2 :=
  (binarySumComplexity_four_eq_two_iff (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

/-- Concrete size-4 witness: `{1, 2, 3, 5}` has binary-sum complexity `3`. -/
theorem binarySumComplexity_one_two_three_five :
    ({1, 2, 3, 5} : Finset ℝ).binarySumComplexity = 3 := by
  exact (binarySumComplexity_four_eq_three_iff
    (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

private lemma exists_subset_sum_pow_two_eq {θ k : ℕ} (hk : k < 2 ^ θ) :
    ∃ I : Finset (Fin θ), ∑ j ∈ I, 2 ^ j.val = k := by
  induction θ generalizing k with
  | zero =>
    have hk0 : k = 0 := Nat.lt_one_iff.mp hk
    subst hk0; exact ⟨∅, rfl⟩
  | succ θ ih =>
    obtain ⟨I₀, hI₀⟩ := ih (by rw [pow_succ'] at hk; omega : k / 2 < 2 ^ θ)
    let f : Fin θ ↪ Fin (θ + 1) := ⟨Fin.succ, Fin.succ_injective θ⟩
    have hsum : (∑ x ∈ I₀.map f, 2 ^ x.val) = 2 * ∑ x ∈ I₀, 2 ^ x.val := by
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp [f, pow_succ']
    by_cases hmod : k % 2 = 0
    · exact ⟨I₀.map f, by rw [hsum, hI₀]; omega⟩
    · have h0_notMem : (0 : Fin (θ + 1)) ∉ I₀.map f := by
        simp [f, Fin.ext_iff]
      refine ⟨insert 0 (I₀.map f), ?_⟩
      rw [Finset.sum_insert h0_notMem, hsum, hI₀]
      simp only [Fin.val_zero, pow_zero]
      omega

/-- Cardinality of an `M`-term real arithmetic progression `{a + i * d | 0 ≤ i < M}` with
`d ≠ 0`. -/
theorem card_arithProg_real {M : ℕ} (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    #((Finset.range M).image fun i : ℕ ↦ a + (i : ℝ) * d) = M := by
  rw [card_image_of_injOn, card_range]
  intro i _ j _ hij
  exact Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel hij))

/-- Arithmetic progressions achieve the logarithmic lower bound: for `M ≥ 2` and `d ≠ 0`,
`((Finset.range M).image fun i ↦ a + (i : ℝ) * d).binarySumComplexity = Nat.clog 2 M`. -/
theorem binarySumComplexity_arithProg {M : ℕ} (hM : 2 ≤ M) (a : ℝ) {d : ℝ} (hd : d ≠ 0) :
    ((Finset.range M).image fun i : ℕ ↦ a + (i : ℝ) * d).binarySumComplexity = Nat.clog 2 M := by
  let A : Finset ℝ := (Finset.range M).image fun i : ℕ ↦ a + (i : ℝ) * d
  have hcard : #A = M := card_arithProg_real a hd
  have hlo : Nat.clog 2 M ≤ A.binarySumComplexity := by
    simpa [hcard] using clog_le_binarySumComplexity A
  have hθ : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by decide) (by omega)
  let A₀ : Finset ℝ := (Finset.range M).image (Nat.cast : ℕ → ℝ)
  have hA_eq : A = a +ᵥ (d • A₀) := by
    ext x
    simp only [A, A₀, mem_vadd_finset, mem_smul_finset, mem_image, mem_range,
      vadd_eq_add, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨d * (i : ℝ), ⟨(i : ℝ), ⟨i, hi, rfl⟩, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
      exact ⟨i, hi, by ring⟩
  have hhi : A.binarySumComplexity ≤ Nat.clog 2 M := by
    rw [hA_eq, binarySumComplexity_vadd, binarySumComplexity_smul hd,
      binarySumComplexity_le_iff hθ]
    refine ⟨fun j ↦ (2 : ℝ) ^ j.val, fun _ ↦ 0, fun x hx ↦ ?_⟩
    rw [mem_image] at hx
    rcases hx with ⟨k, hk, rfl⟩
    rw [mem_range] at hk
    obtain ⟨I, hI⟩ := exists_subset_sum_pow_two_eq (hk.trans_le (Nat.le_pow_clog (by decide) M))
    rw [mem_binaryPairSumset_iff]
    refine ⟨I, ?_⟩
    have hsum_cast : (∑ j ∈ I, (2 : ℝ) ^ j.val) = (k : ℝ) := by exact_mod_cast hI
    rw [← hsum_cast, ← sum_ite_mem_eq_sum I (fun j ↦ (2 : ℝ) ^ j.val)]
  exact le_antisymm hhi hlo

/-- Any finite subset `A : Finset ℝ` with `#A ≥ 2` achieving the maximal binary-sum complexity
`A.binarySumComplexity = #A - 1` is an additive almost-Sidon set. -/
theorem isAlmostAddSidon_of_binarySumComplexity_eq_card_sub_one {A : Finset ℝ}
    (hA : 2 ≤ #A) (hcomp : A.binarySumComplexity = #A - 1) :
    Set.IsAlmostAddSidon (A : Set ℝ) := by
  by_contra hnot
  rw [Set.isAlmostAddSidon_iff] at hnot
  push Not at hnot
  obtain ⟨a₁, ha₁, b₁, hb₁, hab₁, a₂, ha₂, b₂, hb₂, hab₂, hsum, hne⟩ := hnot
  rw [mem_coe] at ha₁ hb₁ ha₂ hb₂
  have ha₁a₂ : a₁ ≠ a₂ := fun h ↦ hne.1 h (by linarith)
  have ha₁b₂ : a₁ ≠ b₂ := fun h ↦ hne.2 h (by linarith)
  have hb₁a₂ : b₁ ≠ a₂ := fun h ↦ hne.2 (by linarith) h
  have hb₁b₂ : b₁ ≠ b₂ := fun h ↦ hne.1 (by linarith) h
  let A' : Finset ℝ := (A.erase b₁).erase b₂
  have hcard' : #A' = #A - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hb₁b₂.symm, hb₂⟩), card_erase_of_mem hb₁]
    omega
  have ha₁' : a₁ ∈ A' := mem_erase.mpr ⟨ha₁b₂, mem_erase.mpr ⟨hab₁, ha₁⟩⟩
  have ha₂' : a₂ ∈ A' := mem_erase.mpr ⟨hab₂, mem_erase.mpr ⟨hb₁a₂.symm, ha₂⟩⟩
  have hcard2' : 2 ≤ #A' := by
    have hsub : ({a₁, a₂} : Finset ℝ) ⊆ A' := fun u hu ↦ by
      rcases mem_insert.mp hu with rfl | hu2
      · exact ha₁'
      · rw [mem_singleton.mp hu2]; exact ha₂'
    simpa [card_pair ha₁a₂] using card_le_card hsub
  have hcomp' : A'.binarySumComplexity ≤ #A' - 1 := binarySumComplexity_le_card_sub_one hcard2'
  let θ := A'.binarySumComplexity
  have hθ_pos : 1 ≤ θ := one_le_binarySumComplexity A'
  obtain ⟨x, y, hxy⟩ := hasBinarySumDecomp_binarySumComplexity A'
  let d : ℝ := b₁ - a₂
  have hdecomp : A.HasBinarySumDecomp (θ + 1) := by
    refine ⟨Fin.snoc x d, Fin.snoc y 0, fun u hu ↦ ?_⟩
    rw [binaryPairSumset_snoc]
    by_cases hub₁ : u = b₁
    · subst hub₁
      exact mem_add.mpr ⟨a₂, hxy ha₂', d, by simp, by simp [d]⟩
    · by_cases hub₂ : u = b₂
      · subst hub₂
        exact mem_add.mpr ⟨a₁, hxy ha₁', d, by simp, by dsimp [d]; linarith⟩
      · exact mem_add.mpr ⟨u, hxy (mem_erase.mpr ⟨hub₂, mem_erase.mpr ⟨hub₁, hu⟩⟩), 0, by simp,
          add_zero u⟩
  have hle : A.binarySumComplexity ≤ θ + 1 :=
    (binarySumComplexity_le_iff (by omega : 1 ≤ θ + 1)).mpr hdecomp
  omega

end SmallSetsAndExtremals

end Finset
