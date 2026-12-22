module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Rat.Cast.Lemmas

/-!
# Sum-Free Sets, Index-Two Rigidity, Erdős's One-Third Theorem, and Schur's Theorem

This module develops the extremal, algebraic, number-theoretic, and Ramsey-theoretic foundations of
product-free and sum-free subsets across magmas, finite groups, cyclic prime fields, integers,
rationals, and integer intervals:

1. **Product-free and sum-free sets, and recursive Schur--Ramsey bounds**: Over any multiplicative
   or additive magma, we define `Set.IsMulFree` and `Set.IsSumFree`, characterize them via pointwise
   set disjointness `Disjoint (S * S) S` and `Disjoint (S + S) S`, provide finite decidability and
   identity-avoidance rules (`Set.IsMulFree.one_notMem`, `Set.IsSumFree.zero_notMem`), exhibit
   nontrivial positive and negative witnesses on `ℤ` and `ℕ`, and define the recursive
   Schur--Ramsey threshold sequence `Nat.schurBound`.
2. **Hereditary and homomorphism closure, finite-group coset rigidity, and interval extremals**:
   We establish subset monotonicity (`Set.IsMulFree.mono`, `Set.IsSumFree.mono`), pullback closure
   along magma homomorphisms (`Set.IsMulFree.preimage`, `Set.IsSumFree.preimage`), and equivalence
   invariance (`MulEquiv.isMulFree_preimage_iff`, `MulEquiv.isMulFree_image_iff`). Over an
   arbitrary (not necessarily commutative) finite group `G`, we prove the sharp half-cardinality
   bound `2 * #A ≤ Fintype.card G` (`Finset.two_mul_card_le_card_of_isMulFree`,
   `Finset.two_mul_card_le_card_of_isSumFree`) and characterize equality `2 * #A = Fintype.card G`
   by `A` being the complement of an index-two subgroup
   (`Finset.isMulFree_and_two_mul_card_eq_card_iff`,
   `Finset.isSumFree_and_two_mul_card_eq_card_iff`). On `{1, ..., n} ⊆ ℕ`, we prove the sharp bound
   `#A ≤ (n + 1) / 2` (`Finset.card_le_half_of_subset_Icc_isSumFree`) together with attainment by
   both the odd subset and the upper-half interval.
3. **Erdős's one-third theorem and torsion sharpness in `ZMod 7`**: Using middle-third residue
   intervals and unit-dilation averaging, we prove that every nonempty subset of
   `(ZMod p) \ {0}` for a prime `p ≡ 2 (mod 3)` contains a sum-free subset `B ⊆ A` with
   `#A < 3 * #B` (`ZMod.exists_isSumFree_card_gt_third`). Combining this with Euclid's theorem on
   infinitely many primes congruent to `2` modulo `3` (`Nat.exists_prime_gt_mod_three_eq_two`),
   modular projection, and denominator clearing yields Erdős's strict one-third theorem over both
   `ℤ` (`Int.exists_isSumFree_card_gt_third`) and `ℚ` (`Rat.exists_isSumFree_card_gt_third`). By
   contrast, via the Cauchy--Davenport theorem we prove that every sum-free subset of `ZMod 7` has
   size at most `2` (`ZMod.card_le_two_of_isSumFree_seven`), obstructing `#A < 3 * #B` on
   `(ZMod 7) \ {0}` (`ZMod.not_exists_isSumFree_card_gt_third_seven`).
4. **Schur's monochromatic sum theorem and small-color tightness**: By an inductive multicolor
   ordered-triangle Ramsey argument, we prove `Nat.exists_monochromatic_add_le_schurBound` and the
   equivalent sum-free covering impossibility `Nat.not_subset_iUnion_isSumFree_schurBound`, matched
   at `r = 1` and `r = 2` by explicit sum-free partitions of `{1, ..., Nat.schurBound r - 1}`
   (`Nat.isSumFree_Icc_schurBound_one_sub_one`,
   `Nat.exists_isSumFree_union_Icc_schurBound_two_sub_one`).

## Main declarations

- `Set.IsMulFree`, `Set.IsSumFree`, `Set.isMulFree_iff_disjoint_mul`,
  `Set.isSumFree_iff_disjoint_add`, `Set.IsMulFree.one_notMem`, `Set.IsSumFree.zero_notMem`,
  `Nat.schurBound`, `Nat.schurBound_pos`, `Nat.schurBound_strictMono`: product-free and sum-free
  predicates, pointwise disjointness characterizations, identity-avoidance, and recursive
  Schur--Ramsey bounds.
- `Set.IsMulFree.mono`, `Set.IsSumFree.mono`, `Set.IsMulFree.preimage`, `Set.IsSumFree.preimage`,
  `MulEquiv.isMulFree_preimage_iff`, `AddEquiv.isSumFree_preimage_iff`,
  `MulEquiv.isMulFree_image_iff`, `AddEquiv.isSumFree_image_iff`: subset and homomorphism closure
  properties.
- `Finset.two_mul_card_le_card_of_isMulFree`, `Finset.two_mul_card_le_card_of_isSumFree`,
  `Finset.isMulFree_and_two_mul_card_eq_card_iff`,
  `Finset.isSumFree_and_two_mul_card_eq_card_iff`,
  `Finset.card_le_half_of_subset_Icc_isSumFree`, `Finset.isSumFree_filter_odd_Icc`,
  `Finset.card_filter_odd_Icc`, `Finset.isSumFree_Icc_div_two_add_one`,
  `Finset.card_Icc_div_two_add_one`: finite-group half-density bound, index-two coset rigidity, and
  sharp integer-interval extremals.
- `ZMod.exists_isSumFree_card_gt_third`, `Nat.exists_prime_gt_mod_three_eq_two`,
  `Int.exists_isSumFree_card_gt_third`, `Rat.exists_isSumFree_card_gt_third`,
  `ZMod.card_le_two_of_isSumFree_seven`, `ZMod.not_exists_isSumFree_card_gt_third_seven`: Erdős's
  strict one-third sum-free theorem in `ZMod p` (`p ≡ 2 (mod 3)`), `ℤ`, and `ℚ`, and torsion
  sharpness in `ZMod 7`.
- `Nat.exists_monochromatic_add_le_schurBound`, `Nat.not_subset_iUnion_isSumFree_schurBound`,
  `Nat.isSumFree_Icc_schurBound_one_sub_one`,
  `Nat.exists_isSumFree_union_Icc_schurBound_two_sub_one`: Schur's monochromatic sum theorem,
  sum-free covering impossibility, and tightness at `r = 1` and `r = 2`.

## References

* Zhi-Xiong Wen, Wen Wu, Jie-Meng Zhang, *On the regular sum-free sets*, arXiv:1405.6493 (2014)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Finset Pointwise

/-! ### 1. Product-free and sum-free sets, and recursive Schur--Ramsey bounds -/

namespace Set

section Magma

variable {M : Type*} [Mul M]

/-- A subset `S` of a multiplicative magma `M` is *product-free* (`Set.IsMulFree`) if `a * b ∉ S`
for all `a, b ∈ S`. -/
@[to_additive IsSumFree
/-- A subset `S` of an additive magma `M` is *sum-free* (`Set.IsSumFree`) if `a + b ∉ S` for all
`a, b ∈ S`. -/]
def IsMulFree (S : Set M) : Prop :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a * b ∉ S

/-- Definitional equality for `Set.IsMulFree`. -/
@[to_additive isSumFree_def /-- Definitional equality for `Set.IsSumFree`. -/]
theorem isMulFree_def (S : Set M) :
    IsMulFree S = ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a * b ∉ S := rfl

/-- Logical characterization of `Set.IsMulFree`. -/
@[to_additive (attr := grind =) isSumFree_iff /-- Logical characterization of `Set.IsSumFree`. -/]
theorem isMulFree_iff {S : Set M} :
    IsMulFree S ↔ ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → a * b ∉ S := Iff.rfl

/-- A subset fails to be product-free if and only if it contains two elements whose product also
belongs to the subset. -/
@[to_additive not_isSumFree_iff
/-- A subset fails to be sum-free if and only if it contains two elements whose sum also belongs to
the subset. -/]
theorem not_isMulFree_iff {S : Set M} :
    ¬ IsMulFree S ↔ ∃ a ∈ S, ∃ b ∈ S, a * b ∈ S := by
  simp only [isMulFree_iff]; push Not; rfl

/-- A subset `S` of a multiplicative magma is product-free if and only if its pointwise product set
`S * S` is disjoint from `S`. -/
@[to_additive isSumFree_iff_disjoint_add
/-- A subset `S` of an additive magma is sum-free if and only if its pointwise sumset `S + S` is
disjoint from `S`. -/]
theorem isMulFree_iff_disjoint_mul {S : Set M} :
    IsMulFree S ↔ Disjoint (S * S) S := by
  rw [Set.disjoint_left]
  refine ⟨fun h x hx hxS ↦ ?_, fun h a ha b hb hab ↦ h (Set.mul_mem_mul ha hb) hab⟩
  rcases Set.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact h ha hb hxS

/-- The empty subset of a multiplicative magma is product-free. -/
@[to_additive (attr := simp) isSumFree_empty
/-- The empty subset of an additive magma is sum-free. -/]
theorem isMulFree_empty : IsMulFree (∅ : Set M) :=
  fun _ ha ↦ False.elim ha

/-- A singleton `{a}` in a multiplicative magma is product-free if and only if `a * a ≠ a`. -/
@[to_additive (attr := simp) isSumFree_singleton_iff
/-- A singleton `{a}` in an additive magma is sum-free if and only if `a + a ≠ a`. -/]
theorem isMulFree_singleton_iff {a : M} : IsMulFree ({a} : Set M) ↔ a * a ≠ a := by
  simp [isMulFree_iff]

/-- Finite decidability of `Set.IsMulFree` on the coercion of a `Finset` in a magma with decidable
equality. -/
@[to_additive instDecidableCoeFinsetIsSumFree
/-- Finite decidability of `Set.IsSumFree` on the coercion of a `Finset` in an additive magma with
decidable equality. -/]
instance instDecidableCoeFinsetIsMulFree [DecidableEq M] (A : Finset M) :
    Decidable (IsMulFree (A : Set M)) :=
  decidable_of_iff (∀ a ∈ A, ∀ b ∈ A, a * b ∉ A) (by simp [isMulFree_iff])

/-- Product-freeness is hereditary under taking subsets. -/
@[to_additive /-- Sum-freeness is hereditary under taking subsets. -/]
theorem IsMulFree.mono {S T : Set M} (hTS : T ⊆ S) (hS : IsMulFree S) : IsMulFree T :=
  fun _ ha _ hb hab ↦ hS (hTS ha) (hTS hb) (hTS hab)

end Magma

section HomPullback

variable {M N F : Type*} [Mul M] [Mul N] [FunLike F M N] [MulHomClass F M N]

/-- Pulling back a product-free subset along a multiplicative magma homomorphism yields a
product-free subset. -/
@[to_additive
/-- Pulling back a sum-free subset along an additive magma homomorphism yields a sum-free
subset. -/]
theorem IsMulFree.preimage (f : F) {S : Set N} (hS : IsMulFree S) : IsMulFree (f ⁻¹' S) :=
  fun _ ha _ hb hab ↦ hS ha hb (by simpa only [Set.mem_preimage, map_mul] using hab)

end HomPullback

section MulOneClass

variable {M : Type*} [MulOneClass M]

/-- Every nonempty product-free subset of a unital magma avoids the multiplicative identity `1`. -/
@[to_additive
/-- Every nonempty sum-free subset of an additive magma with zero avoids `0`. -/]
theorem IsMulFree.one_notMem {S : Set M} (hS : S.Nonempty) (h : IsMulFree S) : (1 : M) ∉ S := by
  rintro h1
  obtain ⟨a, ha⟩ := hS
  exact h h1 ha (by simpa using ha)

end MulOneClass

section Witnesses

/-- Positive nontrivial witness on `ℤ`: `{1, 4}` is sum-free. -/
theorem isSumFree_pair_one_four_int :
    Nontrivial ℤ ∧ IsSumFree (({1, 4} : Finset ℤ) : Set ℤ) :=
  ⟨inferInstance, by decide⟩

/-- Negative nontrivial witness on `ℤ`: `{1, 2, 3}` is not sum-free since `1 + 2 = 3`. -/
theorem not_isSumFree_triple_one_two_three_int :
    Nontrivial ℤ ∧ ¬ IsSumFree (({1, 2, 3} : Finset ℤ) : Set ℤ) :=
  ⟨inferInstance, by decide⟩

/-- Positive nontrivial multiplicative witness on `ℕ`: `{2, 3}` is product-free. -/
theorem isMulFree_pair_two_three_nat :
    Nontrivial ℕ ∧ IsMulFree (({2, 3} : Finset ℕ) : Set ℕ) :=
  ⟨inferInstance, by decide⟩

/-- Negative nontrivial multiplicative witness on `ℕ`: `{2, 4}` is not product-free since
`2 * 2 = 4`. -/
theorem not_isMulFree_pair_two_four_nat :
    Nontrivial ℕ ∧ ¬ IsMulFree (({2, 4} : Finset ℕ) : Set ℕ) :=
  ⟨inferInstance, by decide⟩

end Witnesses

end Set

namespace MulEquiv

section Magma

variable {M N : Type*} [Mul M] [Mul N]

/-- The preimage of a subset under a multiplicative equivalence is product-free if and only if the
subset itself is product-free. -/
@[to_additive (attr := simp) isSumFree_preimage_iff
/-- The preimage of a subset under an additive equivalence is sum-free if and only if the subset
itself is sum-free. -/]
theorem isMulFree_preimage_iff (e : M ≃* N) {S : Set N} :
    Set.IsMulFree (e ⁻¹' S) ↔ Set.IsMulFree S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage e⟩
  have hpre : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  exact hpre ▸ h.preimage e.symm

/-- The image of a subset under a multiplicative equivalence is product-free if and only if the
subset itself is product-free. -/
@[to_additive (attr := simp) isSumFree_image_iff
/-- The image of a subset under an additive equivalence is sum-free if and only if the subset
itself is sum-free. -/]
theorem isMulFree_image_iff (e : M ≃* N) {S : Set M} :
    Set.IsMulFree (e '' S) ↔ Set.IsMulFree S := by
  have himg : e '' S = e.symm ⁻¹' S := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [himg, isMulFree_preimage_iff]

end Magma

end MulEquiv

namespace Nat

/-- The recursive Schur--Ramsey sequence `B(0) = 1`, `B(r + 1) = (r + 1) * B(r) + 1`, giving an
explicit upper threshold such that every `r`-coloring of `{1, ..., B(r)}` admits a monochromatic
solution to `x + y = z`. -/
def schurBound : ℕ → ℕ
  | 0 => 1
  | r + 1 => (r + 1) * schurBound r + 1

/-- Definitional unfolding of `Nat.schurBound`. -/
theorem schurBound_def (r : ℕ) :
    schurBound r = match r with | 0 => 1 | r + 1 => (r + 1) * schurBound r + 1 := by
  cases r <;> rfl

/-- Base case `Nat.schurBound 0 = 1`. -/
@[simp, grind =] theorem schurBound_zero : schurBound 0 = 1 := rfl

/-- Recursion step `Nat.schurBound (r + 1) = (r + 1) * Nat.schurBound r + 1`. -/
@[simp, grind =]
theorem schurBound_succ (r : ℕ) : schurBound (r + 1) = (r + 1) * schurBound r + 1 := rfl

/-- Evaluation `Nat.schurBound 1 = 2`. -/
theorem schurBound_one : schurBound 1 = 2 := rfl

/-- Evaluation `Nat.schurBound 2 = 5`. -/
theorem schurBound_two : schurBound 2 = 5 := rfl

/-- Evaluation `Nat.schurBound 3 = 16`. -/
theorem schurBound_three : schurBound 3 = 16 := rfl

/-- Every term of the recursive Schur--Ramsey sequence satisfies `1 ≤ Nat.schurBound r`. -/
theorem schurBound_pos (r : ℕ) : 1 ≤ schurBound r := by cases r <;> simp

/-- The recursive Schur--Ramsey sequence `Nat.schurBound` is strictly increasing. -/
theorem schurBound_strictMono : StrictMono schurBound := by
  refine strictMono_nat_of_lt_succ fun r ↦ ?_
  have hpos := schurBound_pos r
  simp only [schurBound_succ]
  have hle : schurBound r ≤ (r + 1) * schurBound r := Nat.le_mul_of_pos_left _ (by omega)
  omega

end Nat

/-! ### 2. Finite-group half-density bound, index-two coset rigidity, and interval extremals -/

namespace Finset

@[to_additive]
private lemma isMulFree_compl_subgroup_of_index_two {G : Type*} [Group G]
    (H : Subgroup G) (hH : H.index = 2) :
    Set.IsMulFree ((H : Set G)ᶜ) := by
  classical
  have _ : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero (by rw [← H.index_eq_card, hH]; decide)
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  intro a ha b hb hab
  simp only [Set.mem_compl_iff, SetLike.mem_coe] at ha hb hab
  apply hab
  have hcard : Fintype.card (G ⧸ H) = 2 := by
    rw [← Nat.card_eq_fintype_card, ← H.index_eq_card, hH]
  let z : G ⧸ H := QuotientGroup.mk 1
  let x : G ⧸ H := QuotientGroup.mk a⁻¹
  let y : G ⧸ H := QuotientGroup.mk b
  have hxz : x ≠ z := fun h ↦
    ha (inv_mem_iff.mp (by simpa using QuotientGroup.eq.mp h.symm))
  have hyz : y ≠ z := fun h ↦
    hb (by simpa using QuotientGroup.eq.mp h.symm)
  have hxy : x = y := by
    by_contra hne
    have hsub : ({x, y, z} : Finset (G ⧸ H)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hle : ({x, y, z} : Finset (G ⧸ H)).card ≤ Fintype.card (G ⧸ H) := Finset.card_le_univ _
    omega
  simpa using QuotientGroup.eq.mp hxy

section GroupRigidity

variable {G : Type*} [Group G] [Fintype G] {A : Finset G}

/-- In any finite group `G` (not necessarily commutative), every product-free finite subset
`A ⊆ G` has cardinality at most half the order of `G`: `2 * #A ≤ Fintype.card G`. -/
@[to_additive two_mul_card_le_card_of_isSumFree
/-- In any finite additive group `G` (not necessarily commutative), every sum-free finite subset
`A ⊆ G` has cardinality at most half the order of `G`: `2 * #A ≤ Fintype.card G`. -/]
theorem two_mul_card_le_card_of_isMulFree (hA : Set.IsMulFree (A : Set G)) :
    2 * #A ≤ Fintype.card G := by
  classical
  by_cases hne : A.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    let B : Finset G := A.map ⟨(a₀ * ·), mul_right_injective a₀⟩
    have hdisj : Disjoint A B := Finset.disjoint_right.mpr fun x hxB hxA ↦ by
      rcases Finset.mem_map.mp hxB with ⟨b, hb, rfl⟩; exact hA ha₀ hb hxA
    have hcard : #(A ∪ B) ≤ Fintype.card G := Finset.card_le_univ (A ∪ B)
    rwa [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← two_mul] at hcard
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- **Index-two coset rigidity for product-free subsets of finite groups**: a finite subset `A` of
a finite group `G` (not necessarily commutative) is product-free of maximum possible size
`2 * #A = Fintype.card G` if and only if `A` is the complement `G \ H` of an index-two subgroup
`H ≤ G`. -/
@[to_additive isSumFree_and_two_mul_card_eq_card_iff
/-- **Index-two coset rigidity for sum-free subsets of finite additive groups**: a finite subset
`A` of a finite additive group `G` (not necessarily commutative) is sum-free of maximum possible
size `2 * #A = Fintype.card G` if and only if `A` is the complement `G \ H` of an index-two
additive subgroup `H ≤ G`. -/]
theorem isMulFree_and_two_mul_card_eq_card_iff :
    Set.IsMulFree (A : Set G) ∧ 2 * #A = Fintype.card G ↔
      ∃ H : Subgroup G, H.index = 2 ∧ (A : Set G) = (H : Set G)ᶜ := by
  classical
  constructor
  · rintro ⟨hA, hcard⟩
    have hG_pos : 0 < Fintype.card G := Fintype.card_pos
    have hA_pos : 0 < #A := by omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hA_pos
    have h_compl : ∀ (f : G ↪ G), (∀ b ∈ A, f b ∉ A) → ∀ x : G, x ∉ A ↔ ∃ b ∈ A, f b = x := by
      intro f hf x
      have hdisj : Disjoint A (A.map f) := Finset.disjoint_right.mpr fun y hyB hyA ↦ by
        rcases Finset.mem_map.mp hyB with ⟨b, hb, rfl⟩; exact hf b hb hyA
      have huniv : A ∪ A.map f = Finset.univ := Finset.eq_univ_of_card _ <| by
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← two_mul, hcard]
      refine ⟨fun hxA ↦ ?_, fun ⟨b, hb, hbx⟩ ↦ hbx ▸ hf b hb⟩
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with hx | hxB
      · exact (hxA hx).elim
      · exact Finset.mem_map.mp hxB
    have hL : ∀ a ∈ A, ∀ x : G, x ∉ A ↔ ∃ b ∈ A, a * b = x := fun a ha ↦
      h_compl ⟨(a * ·), mul_right_injective a⟩ fun b hb ↦ hA ha hb
    have hR : ∀ a ∈ A, ∀ x : G, x ∉ A ↔ ∃ b ∈ A, b * a = x := fun a ha ↦
      h_compl ⟨(· * a), mul_left_injective a⟩ fun b hb ↦ hA hb ha
    have h1 : (1 : G) ∉ A := hA.one_notMem ⟨a₀, ha₀⟩
    let H : Subgroup G :=
      { carrier := (A : Set G)ᶜ
        one_mem' := h1
        inv_mem' := fun {x} hx hinv ↦ by
          simp only [Set.mem_compl_iff, mem_coe] at hx hinv
          obtain ⟨b, hb, hmul⟩ := (hL x⁻¹ hinv 1).mp h1
          have hbx : b = x := mul_left_cancel (hmul.trans (inv_mul_cancel x).symm)
          exact hx (hbx ▸ hb)
        mul_mem' := fun {x y} hx hy ↦ by
          simp only [Set.mem_compl_iff, mem_coe] at hx hy ⊢
          obtain ⟨a₁, ha₁, rfl⟩ := (hR a₀ ha₀ x).mp hx
          have ha₀y : a₀ * y ∈ A := by
            by_contra hnot
            obtain ⟨b, hb, hmul⟩ := (hL a₀ ha₀ (a₀ * y)).mp hnot
            exact hy (mul_left_cancel hmul ▸ hb)
          rw [mul_assoc]
          exact hA ha₁ ha₀y }
    refine ⟨H, ?_, by simp [H]⟩
    have hH_card : Fintype.card H = #A := by
      rw [Fintype.card_of_subtype Aᶜ (fun x ↦ by simp [H]), Finset.card_compl]; omega
    have hidx := H.card_mul_index
    simp only [Nat.card_eq_fintype_card, hH_card, ← hcard] at hidx
    exact Nat.eq_of_mul_eq_mul_left hA_pos (hidx.trans (mul_comm 2 #A))
  · rintro ⟨H, hidx, hcompl⟩
    refine ⟨hcompl ▸ isMulFree_compl_subgroup_of_index_two H hidx, ?_⟩
    have hfin : A = (Finset.univ.filter (· ∈ H))ᶜ := by
      ext x; simpa using Set.ext_iff.mp hcompl x
    have hH_card : #(Finset.univ.filter (· ∈ H)) = Fintype.card H :=
      (Fintype.card_of_subtype (Finset.univ.filter (· ∈ H)) (by simp)).symm
    have hidx_mul := H.card_mul_index
    simp only [Nat.card_eq_fintype_card, hidx] at hidx_mul
    have hA_card : #A = Fintype.card G - Fintype.card H := by
      rw [hfin, Finset.card_compl, hH_card]
    omega

end GroupRigidity

section IntervalExtremal

/-- Every sum-free subset `A ⊆ {1, ..., n}` of the first `n` positive integers has cardinality at
most `(n + 1) / 2`. -/
theorem card_le_half_of_subset_Icc_isSumFree {n : ℕ} {A : Finset ℕ}
    (hAn : A ⊆ Finset.Icc 1 n) (hA : Set.IsSumFree (A : Set ℕ)) :
    #A ≤ (n + 1) / 2 := by
  by_cases hne : A.Nonempty
  · let m := A.max' hne
    have hmA : m ∈ A := A.max'_mem hne
    obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp (hAn hmA)
    let A' := A.erase m
    have hcardA : #A = #A' + 1 := (Finset.card_erase_add_one hmA).symm
    let B := A'.image (fun a ↦ m - a)
    have hinj : Set.InjOn (fun a ↦ m - a) (A' : Set ℕ) := fun a ha b hb hab ↦ by
      have := A.le_max' a (Finset.mem_of_mem_erase ha)
      have := A.le_max' b (Finset.mem_of_mem_erase hb)
      dsimp only at hab; omega
    have hcardB : #B = #A' := Finset.card_image_of_injOn hinj
    have hdisj : Disjoint A' B := Finset.disjoint_right.mpr fun x hxB hxA' ↦ by
      rcases Finset.mem_image.mp hxB with ⟨a, haA', rfl⟩
      have haA : a ∈ A := Finset.mem_of_mem_erase haA'
      have hxA : m - a ∈ A := Finset.mem_of_mem_erase hxA'
      have ha_le : a ≤ m := A.le_max' a haA
      have hsum : a + (m - a) = m := by omega
      exact hA haA hxA (by simpa only [hsum, mem_coe] using hmA)
    have hsub : A' ∪ B ⊆ Finset.Icc 1 (m - 1) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxA' | hxB
      · have hxA : x ∈ A := Finset.mem_of_mem_erase hxA'
        have := Finset.ne_of_mem_erase hxA'; have := A.le_max' x hxA
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hAn hxA)).1, by omega⟩
      · rcases Finset.mem_image.mp hxB with ⟨a, haA', rfl⟩
        have haA : a ∈ A := Finset.mem_of_mem_erase haA'
        have := Finset.ne_of_mem_erase haA'; have := A.le_max' a haA
        have := (Finset.mem_Icc.mp (hAn haA)).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hbound : #(A' ∪ B) ≤ #(Finset.Icc 1 (m - 1)) := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcardB, Nat.card_Icc] at hbound
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- The subset of odd integers in `{1, ..., n}` is sum-free in `ℕ`. -/
theorem isSumFree_filter_odd_Icc (n : ℕ) :
    Set.IsSumFree (((Finset.Icc 1 n).filter Odd : Finset ℕ) : Set ℕ) := by
  intro a ha b hb hab
  simp only [mem_coe, mem_filter] at ha hb hab
  exact Nat.not_odd_iff_even.mpr (ha.2.add_odd hb.2) hab.2

/-- The subset of odd integers in `{1, ..., n}` has exact extremal cardinality `(n + 1) / 2`. -/
theorem card_filter_odd_Icc (n : ℕ) :
    #((Finset.Icc 1 n).filter Odd) = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (by simp), ih]; rcases hodd with ⟨k, hk⟩; omega
    · rw [ih]; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega

/-- The upper-half interval `{n / 2 + 1, ..., n}` is sum-free in `ℕ`. -/
theorem isSumFree_Icc_div_two_add_one (n : ℕ) :
    Set.IsSumFree (Finset.Icc (n / 2 + 1) n : Set ℕ) := by
  intro a ha b hb hab; simp only [mem_coe, mem_Icc] at ha hb hab; omega

/-- The upper-half interval `{n / 2 + 1, ..., n}` has exact extremal cardinality `(n + 1) / 2`. -/
theorem card_Icc_div_two_add_one (n : ℕ) :
    #(Finset.Icc (n / 2 + 1) n) = (n + 1) / 2 := by rw [Nat.card_Icc]; omega

end IntervalExtremal

end Finset

/-! ### 3. Erdős's one-third sum-free theorem and torsion sharpness in `ZMod 7` -/

private lemma card_filter_mem_of_injOn {α β : Type*} [DecidableEq β] {A : Finset α} {f : α → β}
    (hinj : Set.InjOn f (A : Set α)) {B' : Finset β} (hB' : B' ⊆ by classical exact A.image f) :
    #(A.filter (fun a ↦ f a ∈ B')) = #B' := by
  classical
  have himg : (A.filter (fun a ↦ f a ∈ B')).image f = B' := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    refine ⟨fun ⟨a, ⟨_, haB'⟩, hy⟩ ↦ hy ▸ haB', fun hyB' ↦ ?_⟩
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp (hB' hyB')
    exact ⟨a, ⟨haA, hyB'⟩, rfl⟩
  calc
    #(A.filter (fun a ↦ f a ∈ B')) = #((A.filter (fun a ↦ f a ∈ B')).image f) :=
      (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ A))).symm
    _ = #B' := congrArg Finset.card himg

namespace ZMod

/-- **Erdős's one-third sum-free theorem in `ZMod p` for primes `p ≡ 2 (mod 3)`**: every nonempty
subset `A ⊆ ZMod p` avoiding `0` contains a sum-free subset `B ⊆ A` satisfying `#A < 3 * #B`. -/
theorem exists_isSumFree_card_gt_third {p : ℕ} [Fact p.Prime] (hp : p % 3 = 2)
    {A : Finset (ZMod p)} (hA : A.Nonempty) (h0 : (0 : ZMod p) ∉ A) :
    ∃ B ⊆ A, Set.IsSumFree (B : Set (ZMod p)) ∧ #A < 3 * #B := by
  let k : ℕ := p / 3
  have hp_eq : p = 3 * k + 2 := by omega
  let M : Finset (ZMod p) := (Finset.Icc (k + 1) (2 * k + 1)).image Nat.cast
  have hM_mem : ∀ x : ZMod p, x ∈ M ↔ k + 1 ≤ x.val ∧ x.val ≤ 2 * k + 1 := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      obtain ⟨hu1, hu2⟩ := Finset.mem_Icc.mp hu
      rw [ZMod.val_natCast_of_lt (by omega)]
      exact ⟨hu1, hu2⟩
    · rintro ⟨hx1, hx2⟩
      exact Finset.mem_image.mpr ⟨x.val, Finset.mem_Icc.mpr ⟨hx1, hx2⟩, ZMod.natCast_zmod_val x⟩
  have hM_card : #M = k + 1 := by
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc (k + 1) (2 * k + 1) : Set ℕ) := by
      intro u hu v hv huv
      obtain ⟨_, hu2⟩ := Finset.mem_Icc.mp hu
      obtain ⟨_, hv2⟩ := Finset.mem_Icc.mp hv
      have hval := congrArg ZMod.val huv
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hM_sf : Set.IsSumFree (M : Set (ZMod p)) := by
    intro x hx y hy hxy
    obtain ⟨hx1, hx2⟩ := (hM_mem x).mp hx
    obtain ⟨hy1, hy2⟩ := (hM_mem y).mp hy
    obtain ⟨hxy1, hxy2⟩ := (hM_mem (x + y)).mp hxy
    rw [ZMod.val_add] at hxy1 hxy2
    by_cases hlt : x.val + y.val < p
    · rw [Nat.mod_eq_of_lt hlt] at hxy2; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hxy1; omega
  have h0M : (0 : ZMod p) ∉ M := by rw [hM_mem]; simp
  let U : Finset (ZMod p) := Finset.univ.erase 0
  have hU_card : #U = 3 * k + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]; omega
  let B : ZMod p → Finset (ZMod p) := fun t ↦ A.filter (fun a ↦ t * a ∈ M)
  have hsum : ∑ t ∈ U, #(B t) = #A * (k + 1) := by
    simp only [B, Finset.card_filter]
    rw [Finset.sum_comm]
    have hfiber : ∀ a ∈ A, (∑ x ∈ U, if x * a ∈ M then 1 else 0) = k + 1 := by
      intro a ha
      have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
      rw [← Finset.card_filter, ← hM_card]
      refine Finset.card_bij (fun t _ ↦ t * a) (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ h ↦ mul_right_cancel₀ ha0 h) fun m hm ↦ ?_
      have hm0 : m ≠ 0 := fun h ↦ h0M (h ▸ hm)
      refine ⟨m * a⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨mul_ne_zero hm0 (inv_ne_zero ha0), Finset.mem_univ _⟩, ?_⟩, ?_⟩
      · rwa [inv_mul_cancel_right₀ ha0]
      · exact inv_mul_cancel_right₀ ha0 m
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hA_pos : 0 < #A := Finset.card_pos.mpr hA
  have hsum_lt : ∑ _t ∈ U, #A < ∑ t ∈ U, 3 * #(B t) := by
    have h3sum : ∑ t ∈ U, 3 * #(B t) = 3 * ∑ t ∈ U, #(B t) := by
      simp_rw [show ∀ n : ℕ, 3 * n = n + n + n by omega, Finset.sum_add_distrib]
    rw [Finset.sum_const, smul_eq_mul, hU_card, h3sum, hsum]
    calc (3 * k + 1) * #A < (3 * (k + 1)) * #A := Nat.mul_lt_mul_of_pos_right (by omega) hA_pos
      _ = 3 * (#A * (k + 1)) := by rw [Nat.mul_assoc, Nat.mul_comm (k + 1) #A]
  obtain ⟨t, _, ht_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  refine ⟨B t, Finset.filter_subset _ A, ?_, ht_lt⟩
  have hsub : (B t : Set (ZMod p)) ⊆ AddMonoidHom.mulLeft t ⁻¹' (M : Set (ZMod p)) :=
    fun a ha ↦ by simpa [B] using (Finset.mem_filter.mp ha).2
  exact (hM_sf.preimage (AddMonoidHom.mulLeft t)).mono hsub

/-- Every sum-free subset of `ZMod 7` has cardinality at most `2`. -/
theorem card_le_two_of_isSumFree_seven {S : Finset (ZMod 7)}
    (hS : Set.IsSumFree (S : Set (ZMod 7))) : #S ≤ 2 := by
  by_contra hgt
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 7) hne hne
  have hdisj : Disjoint (S + S) S := Finset.disjoint_left.mpr fun x hx ↦ by
    rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact hS ha hb
  have huniv : #((S + S) ∪ S) ≤ Fintype.card (ZMod 7) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, ZMod.card] at huniv
  omega

/-- Torsion obstruction in `ZMod 7`: the six-element nonzero subset `A = (ZMod 7) \ {0}` satisfies
`#A = 6` and `0 ∉ A`, yet admits no sum-free subset `B ⊆ A` with `#A < 3 * #B`. -/
theorem not_exists_isSumFree_card_gt_third_seven :
    let A : Finset (ZMod 7) := Finset.univ.erase 0
    #A = 6 ∧ (0 : ZMod 7) ∉ A ∧
      ¬ ∃ B ⊆ A, Set.IsSumFree (B : Set (ZMod 7)) ∧ #A < 3 * #B := by
  intro A
  have hcard : #A = 6 := by decide
  refine ⟨hcard, Finset.notMem_erase 0 Finset.univ, ?_⟩
  rintro ⟨B, _, hB_sf, hlt⟩
  have hle := card_le_two_of_isSumFree_seven hB_sf
  omega

end ZMod

namespace Nat

private lemma exists_prime_dvd_mod_three_eq_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm1 : m ≠ 1 := by omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1
    obtain ⟨q, hmq⟩ := Nat.minFac_dvd m
    have hp_two : 2 ≤ p := hp.two_le
    have hmod_mul : (p * q) % 3 = 2 := hmq ▸ hm
    have hmod_p : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := fun hp0 ↦ by
        rw [Nat.mul_mod, hp0, zero_mul, Nat.zero_mod] at hmod_mul; omega
      omega
    rcases hmod_p with hp1 | hp2
    · have hq_mod : q % 3 = 2 := by rwa [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmod_mul
      have hq_lt : q < m := hmq ▸ lt_mul_of_one_lt_left (by omega : 0 < q) (by omega)
      obtain ⟨p', hp'_prime, hp'_dvd, hp'_mod⟩ := ih q hq_lt hq_mod
      exact ⟨p', hp'_prime, hmq ▸ dvd_mul_of_dvd_right hp'_dvd p, hp'_mod⟩
    · exact ⟨p, hp, Nat.minFac_dvd m, hp2⟩

/-- **Euclid's theorem for primes congruent to `2` modulo `3`**: for every natural number `N`,
there exists a prime `p > N` satisfying `p % 3 = 2`. -/
theorem exists_prime_gt_mod_three_eq_two (N : ℕ) : ∃ p > N, p.Prime ∧ p % 3 = 2 := by
  let f := (N + 1).factorial
  have hf_pos : 1 ≤ f := Nat.factorial_pos (N + 1)
  let Q := 6 * f - 1
  have hQ_mod : Q % 3 = 2 := by omega
  obtain ⟨p, hp_prime, hp_dvd, hp_mod⟩ := exists_prime_dvd_mod_three_eq_two Q hQ_mod
  refine ⟨p, ?_, hp_prime, hp_mod⟩
  by_contra hle
  have hp_dvd_f : p ∣ f := Nat.dvd_factorial hp_prime.pos (by omega)
  have hp_dvd_six_f : p ∣ 6 * f := dvd_mul_of_dvd_right hp_dvd_f 6
  have hQ_add : Q + 1 = 6 * f := by omega
  rw [← hQ_add] at hp_dvd_six_f
  exact hp_prime.not_dvd_one ((Nat.dvd_add_right hp_dvd).mp hp_dvd_six_f)

end Nat

namespace Int

/-- **Erdős's one-third sum-free theorem over `ℤ`**: every nonempty finite subset `A ⊆ ℤ`
satisfying `0 ∉ A` contains a sum-free subset `B ⊆ A` such that `#A < 3 * #B`. -/
theorem exists_isSumFree_card_gt_third {A : Finset ℤ} (hA : A.Nonempty) (h0 : (0 : ℤ) ∉ A) :
    ∃ B ⊆ A, Set.IsSumFree (B : Set ℤ) ∧ #A < 3 * #B := by
  let N : ℕ := 2 * A.sup Int.natAbs
  obtain ⟨p, hpN, hp_prime, hp_mod⟩ := Nat.exists_prime_gt_mod_three_eq_two N
  have : Fact p.Prime := ⟨hp_prime⟩
  let π : ℤ →+ ZMod p := Int.castAddHom (ZMod p)
  have hinj : Set.InjOn π (A : Set ℤ) := by
    intro a ha b hb hab
    by_contra hne
    have hzero : ((a - b : ℤ) : ZMod p) = 0 := by
      simpa [π, sub_eq_zero] using sub_eq_zero.mpr hab
    have hdvd_int : (p : ℤ) ∣ a - b := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mp hzero
    have hdvd_nat : p ∣ (a - b).natAbs := Int.natCast_dvd.mp hdvd_int
    have hpos : 0 < (a - b).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
    have hle_p : p ≤ (a - b).natAbs := Nat.le_of_dvd hpos hdvd_nat
    have ha_le : a.natAbs ≤ A.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) ha
    have hb_le : b.natAbs ≤ A.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hb
    have hsub_le : (a - b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_sub_le a b
    omega
  have h0_img : (0 : ZMod p) ∉ A.image π := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a, ha, ha0⟩
    have hdvd_int : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    have hdvd_nat : p ∣ a.natAbs := Int.natCast_dvd.mp hdvd_int
    have ha_ne : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
    have hle_p : p ≤ a.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha_ne) hdvd_nat
    have ha_le : a.natAbs ≤ A.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) ha
    omega
  obtain ⟨B', hB'_sub, hB'_sf, hB'_lt⟩ :=
    ZMod.exists_isSumFree_card_gt_third hp_mod (hA.image π) h0_img
  let B : Finset ℤ := A.filter (fun a ↦ π a ∈ B')
  have hB_card : #B = #B' := card_filter_mem_of_injOn hinj hB'_sub
  have hA_card : #(A.image π) = #A := Finset.card_image_of_injOn hinj
  refine ⟨B, Finset.filter_subset _ A, ?_, by omega⟩
  have hsub : (B : Set ℤ) ⊆ π ⁻¹' (B' : Set (ZMod p)) :=
    fun a ha ↦ by simpa [B] using (Finset.mem_filter.mp ha).2
  exact (hB'_sf.preimage π).mono hsub

end Int

namespace Rat

/-- **Erdős's one-third sum-free theorem over `ℚ`**: every nonempty finite subset `A ⊆ ℚ`
satisfying `0 ∉ A` contains a sum-free subset `B ⊆ A` such that `#A < 3 * #B`. -/
theorem exists_isSumFree_card_gt_third {A : Finset ℚ} (hA : A.Nonempty) (h0 : (0 : ℚ) ∉ A) :
    ∃ B ⊆ A, Set.IsSumFree (B : Set ℚ) ∧ #A < 3 * #B := by
  let D : ℕ := ∏ a ∈ A, a.den
  have hD_pos : 0 < D :=
    Finset.prod_induction _ (0 < ·) (fun _ _ ↦ Nat.mul_pos) Nat.zero_lt_one (fun a _ ↦ a.den_pos)
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let g : ℚ → ℤ := fun a ↦ a.num * ((D / a.den : ℕ) : ℤ)
  have hg_eq : ∀ a ∈ A, (g a : ℚ) = (D : ℚ) * a := by
    intro a ha
    have hdvd : a.den ∣ D := Finset.dvd_prod_of_mem (fun x : ℚ ↦ x.den) ha
    have hden_ne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_pos.ne'
    have hdiv : ((D / a.den : ℕ) : ℚ) * (a.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hnum : (a.num : ℚ) = a * (a.den : ℚ) := (div_eq_iff hden_ne).mp (Rat.num_div_den a)
    calc
      (g a : ℚ) = (a.num : ℚ) * ((D / a.den : ℕ) : ℚ) := by
        dsimp only [g]; rw [Int.cast_mul, Int.cast_natCast]
      _ = a * (((D / a.den : ℕ) : ℚ) * (a.den : ℚ)) := by
        rw [hnum, mul_assoc, mul_comm (a.den : ℚ)]
      _ = (D : ℚ) * a := by rw [hdiv, mul_comm]
  have hinj : Set.InjOn g (A : Set ℚ) := by
    intro a ha b hb hab
    have hcast : (g a : ℚ) = (g b : ℚ) := congrArg Int.cast hab
    rw [hg_eq a ha, hg_eq b hb] at hcast
    exact mul_left_cancel₀ hD_ne hcast
  have h0_img : (0 : ℤ) ∉ A.image g := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨a, ha, ha0⟩
    have hcast : (g a : ℚ) = 0 := by simp [ha0]
    rw [hg_eq a ha] at hcast
    exact h0 ((mul_eq_zero.mp hcast).resolve_left hD_ne ▸ ha)
  obtain ⟨B', hB'_sub, hB'_sf, hB'_lt⟩ :=
    Int.exists_isSumFree_card_gt_third (hA.image g) h0_img
  let B : Finset ℚ := A.filter (fun a ↦ g a ∈ B')
  have hB_card : #B = #B' := card_filter_mem_of_injOn hinj hB'_sub
  have hA_card : #(A.image g) = #A := Finset.card_image_of_injOn hinj
  refine ⟨B, Finset.filter_subset _ A, ?_, by omega⟩
  intro x hx y hy hxy
  obtain ⟨hxA, hxB'⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyA, hyB'⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxyA, hxyB'⟩ := Finset.mem_filter.mp hxy
  have hadd_cast : ((g x + g y : ℤ) : ℚ) = (g (x + y) : ℚ) := by
    push_cast
    rw [hg_eq x hxA, hg_eq y hyA, hg_eq (x + y) hxyA, mul_add]
  have hadd : g x + g y = g (x + y) := Int.cast_injective hadd_cast
  exact hB'_sf hxB' hyB' (hadd ▸ hxyB')

end Rat

/-! ### 4. Schur's monochromatic sum theorem and small Schur tightness -/

namespace Nat

private lemma exists_ordered_monochromatic_triangle :
    ∀ (r : ℕ) (V : Finset ℕ), #V = schurBound r + 1 → ∀ χ : ℕ → ℕ → Fin r,
      ∃ u ∈ V, ∃ v ∈ V, ∃ w ∈ V, u < v ∧ v < w ∧ χ u v = χ v w ∧ χ v w = χ u w := by
  intro r
  induction r with
  | zero =>
    intro V hV χ
    have hne : V.Nonempty := Finset.card_pos.mp (by omega)
    exact (χ (V.min' hne) (V.min' hne)).elim0
  | succ r ih =>
    intro V hV χ
    have hne : V.Nonempty := Finset.card_pos.mp (by omega)
    let v₀ := V.min' hne
    have hv₀ : v₀ ∈ V := V.min'_mem hne
    let W := V.erase v₀
    have hW_card : #W = (r + 1) * schurBound r + 1 := by
      have := Finset.card_erase_add_one hv₀; simp only [schurBound_succ] at hV
      dsimp only [W]; omega
    have hsum_W : ∑ i : Fin (r + 1), #(W.filter (fun u ↦ χ v₀ u = i)) = #W := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := fun u ↦ χ v₀ u) (t := Finset.univ) (fun u _ ↦ Finset.mem_univ _)).symm
    have hsum_lt : ∑ _i : Fin (r + 1), schurBound r <
        ∑ i : Fin (r + 1), #(W.filter (fun u ↦ χ v₀ u = i)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum_W, hW_card]
      omega
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_lt_of_sum_lt hsum_lt
    obtain ⟨W', hW'_sub, hW'_card⟩ := Finset.exists_subset_card_eq (n := schurBound r + 1) hi₀
    have hW'_mem : ∀ u ∈ W', u ∈ V ∧ v₀ < u ∧ χ v₀ u = i₀ := by
      intro u hu
      obtain ⟨huW, hcol⟩ := Finset.mem_filter.mp (hW'_sub hu)
      have huV : u ∈ V := Finset.mem_of_mem_erase huW
      have hne_u : u ≠ v₀ := Finset.ne_of_mem_erase huW
      have hle_u : v₀ ≤ u := V.min'_le u huV
      exact ⟨huV, Nat.lt_of_le_of_ne hle_u hne_u.symm, hcol⟩
    by_cases hedge : ∃ u ∈ W', ∃ v ∈ W', u < v ∧ χ u v = i₀
    · obtain ⟨u, hu, v, hv, huv, hcol⟩ := hedge
      obtain ⟨huV, hv₀u, hcol_u⟩ := hW'_mem u hu
      obtain ⟨hvV, _, hcol_v⟩ := hW'_mem v hv
      exact ⟨v₀, hv₀, u, huV, v, hvV, hv₀u, huv, hcol_u.trans hcol.symm, hcol.trans hcol_v.symm⟩
    · rcases r with _ | m
      · have htwo : 1 < #W' := by simp [hW'_card]
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp htwo
        have hi₀_lt := i₀.isLt
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · have hχ_lt := (χ a b).isLt
          exact (hedge ⟨a, ha, b, hb, hlt, Fin.ext (by omega)⟩).elim
        · exact (hab rfl).elim
        · have hχ_lt := (χ b a).isLt
          exact (hedge ⟨b, hb, a, ha, hgt, Fin.ext (by omega)⟩).elim
      · let compress : Fin (m + 2) → Fin (m + 1) := fun c ↦
          if hc : c.val < i₀.val then
            ⟨c.val, by have := i₀.isLt; omega⟩
          else
            ⟨c.val - 1, by have := c.isLt; have := i₀.isLt; omega⟩
        have hcomp_inj : ∀ {c₁ c₂ : Fin (m + 2)}, c₁ ≠ i₀ → c₂ ≠ i₀ →
            compress c₁ = compress c₂ → c₁ = c₂ := by
          intro c₁ c₂ h1 h2 heq
          have h1v : c₁.val ≠ i₀.val := Fin.val_ne_of_ne h1
          have h2v : c₂.val ≠ i₀.val := Fin.val_ne_of_ne h2
          have := c₁.isLt; have := c₂.isLt; have := i₀.isLt
          have hv := congrArg Fin.val heq
          simp only [compress] at hv
          split_ifs at hv <;> simp only at hv <;> exact Fin.ext (by omega)
        obtain ⟨u, hu, v, hv, w, hw, huv, hvw, hc1, hc2⟩ :=
          ih W' hW'_card (fun x y ↦ compress (χ x y))
        have hne_uv : χ u v ≠ i₀ := fun h ↦ hedge ⟨u, hu, v, hv, huv, h⟩
        have hne_vw : χ v w ≠ i₀ := fun h ↦ hedge ⟨v, hv, w, hw, hvw, h⟩
        have hne_uw : χ u w ≠ i₀ := fun h ↦ hedge ⟨u, hu, w, hw, huv.trans hvw, h⟩
        exact ⟨u, (hW'_mem u hu).1, v, (hW'_mem v hv).1, w, (hW'_mem w hw).1,
          huv, hvw, hcomp_inj hne_uv hne_vw hc1, hcomp_inj hne_vw hne_uw hc2⟩

/-- **Schur's monochromatic sum theorem**: for every number of colors `r : ℕ` and every coloring
`c : ℕ → Fin r`, there exist `x, y, z ∈ {1, ..., Nat.schurBound r}` such that `x + y = z` and
`c x = c y = c z`. -/
theorem exists_monochromatic_add_le_schurBound (r : ℕ) (c : ℕ → Fin r) :
    ∃ x ∈ Finset.Icc 1 (schurBound r), ∃ y ∈ Finset.Icc 1 (schurBound r),
      ∃ z ∈ Finset.Icc 1 (schurBound r), x + y = z ∧ c x = c y ∧ c y = c z := by
  let V := Finset.Icc 0 (schurBound r)
  have hV : #V = schurBound r + 1 := by simp [V]
  obtain ⟨u, hu, v, hv, w, hw, huv, hvw, hc1, hc2⟩ :=
    exists_ordered_monochromatic_triangle r V hV (fun a b ↦ c (b - a))
  have := Finset.mem_Icc.mp hu; have := Finset.mem_Icc.mp hv; have := Finset.mem_Icc.mp hw
  refine ⟨v - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    w - v, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
    w - u, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hc1, hc2⟩

/-- **Sum-free covering formulation of Schur's theorem**: for every `r : ℕ`, the initial integer
interval `{1, ..., Nat.schurBound r}` cannot be covered by `r` sum-free subsets of `ℕ`. -/
theorem not_subset_iUnion_isSumFree_schurBound (r : ℕ) {S : Fin r → Set ℕ}
    (hS : ∀ i, Set.IsSumFree (S i)) :
    ¬ ((Finset.Icc 1 (schurBound r) : Set ℕ) ⊆ ⋃ i, S i) := by
  classical
  intro hcov
  have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 (schurBound r) : Set ℕ) := by
    simp [schurBound_pos r]
  obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hcov h1_mem)
  let c : ℕ → Fin r := fun n ↦
    if hn : n ∈ (Finset.Icc 1 (schurBound r) : Set ℕ) then
      (Set.mem_iUnion.mp (hcov hn)).choose
    else i₀
  have hc_mem : ∀ {n : ℕ}, n ∈ Finset.Icc 1 (schurBound r) → n ∈ S (c n) := by
    intro n hn
    have hn' : n ∈ (Finset.Icc 1 (schurBound r) : Set ℕ) := hn
    simpa only [c, hn', ↓reduceDIte] using (Set.mem_iUnion.mp (hcov hn')).choose_spec
  obtain ⟨x, hx, y, hy, z, hz, hxyz, hcxy, hcyz⟩ := exists_monochromatic_add_le_schurBound r c
  have hxS : x ∈ S (c x) := hc_mem hx
  have hyS : y ∈ S (c x) := hcxy ▸ hc_mem hy
  have hzS : z ∈ S (c x) := (hcxy.trans hcyz) ▸ hc_mem hz
  exact hS (c x) hxS hyS (hxyz ▸ hzS)

/-- Tightness of `Nat.schurBound` at `r = 1`: the initial interval
`{1, ..., Nat.schurBound 1 - 1} = {1}` is sum-free in `ℕ`. -/
theorem isSumFree_Icc_schurBound_one_sub_one :
    Set.IsSumFree (Finset.Icc 1 (schurBound 1 - 1) : Set ℕ) := by
  rw [show Finset.Icc 1 (schurBound 1 - 1) = {1} from rfl]; decide

/-- Tightness of `Nat.schurBound` at `r = 2`: the initial interval
`{1, ..., Nat.schurBound 2 - 1} = {1, 2, 3, 4}` is covered by the two sum-free subsets `{1, 4}` and
`{2, 3}` of `ℕ`. -/
theorem exists_isSumFree_union_Icc_schurBound_two_sub_one :
    ∃ S₀ S₁ : Finset ℕ, Set.IsSumFree (S₀ : Set ℕ) ∧ Set.IsSumFree (S₁ : Set ℕ) ∧
      Finset.Icc 1 (schurBound 2 - 1) = S₀ ∪ S₁ :=
  ⟨{1, 4}, {2, 3}, by decide, by decide, by decide⟩

end Nat
