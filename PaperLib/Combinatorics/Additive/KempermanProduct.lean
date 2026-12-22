/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Kemperman's Unique-Representation Product Bound and Sublist Products

This module proves Kemperman's (1956) unique-representation cardinality lower bound for finite
subsets of an arbitrary (not necessarily abelian) group, develops the API for nonempty sublist
products `List.sublistProd` (and additively `List.sublistSum`) of lists of finite subsets of a
monoid, establishes the subsequence-product cardinality lower bound when the identity is omitted,
and provides non-abelian tightness and sharpness witnesses in `DihedralGroup 3`, all verified
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `List.sublistProd`, `List.sublistSum`: finset of all elements appearing in `S.prod` (additively
  `S.sum`) for some nonempty sublist `S` of a list of finsets `L`.

## Main results

- `Finset.kemperman_card_add_card_sub_one_le_card_mul_of_unique_one`,
  `Finset.kemperman_card_add_card_sub_one_le_card_add_of_unique_zero`: Kemperman's bound
  `#A + #B - 1 ≤ #(A * B)` (additively `#A + #B - 1 ≤ #(A + B)`) when `1 ∈ A`, `1 ∈ B`
  (additively `0 ∈ A`, `0 ∈ B`) and the identity has a unique representation as a product
  (sum) from `A` and `B`.
- `Finset.card_add_card_sub_one_le_card_mul_of_unique_rep`,
  `Finset.card_add_card_sub_one_le_card_add_of_unique_rep`: general unique-representation form
  `#A + #B - 1 ≤ #(A * B)` (additively `#A + #B - 1 ≤ #(A + B)`) for an arbitrary uniquely
  represented product `a₀ * b₀` (sum `a₀ + b₀`) in a group.
- `List.sublistProd_nil`, `List.sublistSum_nil`, `List.sublistProd_cons`, `List.sublistSum_cons`,
  `List.sublistProd_singleton`, `List.sublistSum_singleton`, `List.sublistProd_pair`,
  `List.sublistSum_pair`, `List.mem_sublistProd_iff`, `List.mem_sublistSum_iff`,
  `List.subset_sublistProd_of_mem`, `List.subset_sublistSum_of_mem`,
  `List.sublistProd_mono_sublist`, `List.sublistSum_mono_sublist`,
  `List.sublistProd_append`, `List.sublistSum_append`,
  `List.sublistProd_mono_forall₂`, `List.sublistSum_mono_forall₂`,
  `List.sublistProd_map_image`, `List.sublistSum_map_image`: complete API for `List.sublistProd`
  and `List.sublistSum`.
- `List.sum_card_le_card_sublistProd_of_one_notMem`,
  `List.sum_card_le_card_sublistSum_of_zero_notMem`: cardinality lower bound
  `(L.map Finset.card).sum ≤ L.sublistProd.card` whenever `1 ∉ L.sublistProd` (additively
  `0 ∉ L.sublistSum`).
- `List.exists_sublistProd_tight_dihedral_three`,
  `List.exists_sublistProd_lt_sum_card_dihedral_three`: non-abelian tightness and sharpness
  witnesses in `DihedralGroup 3`.

## References

- J. H. B. Kemperman, *On Complexes in a Semigroup*, Indagationes Mathematicae (Proceedings),
  1956, doi:10.1016/s1385-7258(56)50032-7.
- J. H. B. Kemperman, *On small sumsets in an abelian group*, Acta Mathematica, 1960,
  doi:10.1007/bf02546525.
- T. Tao, *Product set estimates for non-commutative groups*, Combinatorica, 2008,
  doi:10.1007/s00493-008-2271-7.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511755149.
- D. J. Grynkiewicz, *Structural Additive Theory*, Springer, 2013,
  doi:10.1007/978-3-319-00416-7.
* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  arXiv:2502.13409 (2025) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, Kemperman, product set, sumset, unique representation, sublist product
-/

public section

open scoped Pointwise

namespace Finset

section Kemperman

variable {G : Type*} [Group G] [DecidableEq G]

@[to_additive]
private lemma image_mul_left_sdiff_eq {B : Finset G} (x : G) :
    (B \ B.image (x⁻¹ * ·)).image (x * ·) = B.image (x * ·) \ B := by
  ext y
  simp only [mem_image, mem_sdiff]
  constructor
  · rintro ⟨b, ⟨hb, hnot⟩, rfl⟩
    refine ⟨⟨b, hb, rfl⟩, fun hxb ↦ hnot ?_⟩
    exact ⟨x * b, hxb, inv_mul_cancel_left x b⟩
  · rintro ⟨⟨b, hb, rfl⟩, hnot⟩
    refine ⟨b, ⟨hb, fun hmem ↦ ?_⟩, rfl⟩
    rcases hmem with ⟨b', hb', hbb'⟩
    have hxb : x * b = b' := by
      rw [← hbb', mul_inv_cancel_left]
    exact hnot (hxb ▸ hb')

@[to_additive]
private lemma image_mul_right_sdiff_eq {A : Finset G} (x : G) :
    (A \ A.image (· * x⁻¹)).image (· * x) = A.image (· * x) \ A := by
  ext y
  simp only [mem_image, mem_sdiff]
  constructor
  · rintro ⟨a, ⟨ha, hnot⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, fun hax ↦ hnot ?_⟩
    exact ⟨a * x, hax, mul_inv_cancel_right a x⟩
  · rintro ⟨⟨a, ha, rfl⟩, hnot⟩
    refine ⟨a, ⟨ha, fun hmem ↦ ?_⟩, rfl⟩
    rcases hmem with ⟨a', ha', haa'⟩
    have hax : a * x = a' := by
      rw [← haa', inv_mul_cancel_right]
    exact hnot (hax ▸ ha')

@[to_additive]
private lemma kemperman_mul_step_right {A B : Finset G} {x : G}
    (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1)
    (hxA : x ∈ A) (hxB : x ∈ B) (hx1 : x ≠ 1) :
    (1 : G) ∈ A ∩ A.image (· * x⁻¹) ∧
      (1 : G) ∈ B ∪ B.image (x * ·) ∧
      (A ∩ A.image (· * x⁻¹)) * (B ∪ B.image (x * ·)) ⊆ A * B ∧
      (∀ u ∈ A ∩ A.image (· * x⁻¹), ∀ v ∈ B ∪ B.image (x * ·), u * v = 1 → u = 1 ∧ v = 1) ∧
      #(A ∩ A.image (· * x⁻¹)) < #A ∧
      #(A ∩ A.image (· * x⁻¹)) + #(A \ A.image (· * x⁻¹)) = #A ∧
      #(B ∪ B.image (x * ·)) = #B + #(B \ B.image (x⁻¹ * ·)) := by
  let A₁ := A ∩ A.image (· * x⁻¹)
  let B₁ := B ∪ B.image (x * ·)
  have hxinvA : x⁻¹ ∉ A := fun h ↦ hx1 (huniq x⁻¹ h x hxB (inv_mul_cancel x)).2
  have h1A₁ : (1 : G) ∈ A₁ :=
    mem_inter.mpr ⟨h1A, mem_image.mpr ⟨x, hxA, mul_inv_cancel x⟩⟩
  have h1B₁ : (1 : G) ∈ B₁ := mem_union_left _ h1B
  have hsub : A₁ * B₁ ⊆ A * B := by
    intro g hg
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hg
    obtain ⟨huA, huAx⟩ := mem_inter.mp hu
    rcases mem_union.mp hv with hvB | hvxB
    · exact mul_mem_mul huA hvB
    · obtain ⟨a, haA, rfl⟩ := mem_image.mp huAx
      obtain ⟨b, hbB, rfl⟩ := mem_image.mp hvxB
      have heq : a * x⁻¹ * (x * b) = a * b := by
        rw [mul_assoc, inv_mul_cancel_left]
      rw [heq]
      exact mul_mem_mul haA hbB
  have huniq₁ : ∀ u ∈ A₁, ∀ v ∈ B₁, u * v = 1 → u = 1 ∧ v = 1 := by
    intro u hu v hv huv
    obtain ⟨huA, huAx⟩ := mem_inter.mp hu
    rcases mem_union.mp hv with hvB | hvxB
    · exact huniq u huA v hvB huv
    · obtain ⟨a, haA, hau⟩ := mem_image.mp huAx
      obtain ⟨b, hbB, hbv⟩ := mem_image.mp hvxB
      have hab : a * b = 1 := by
        rw [← hau, ← hbv, mul_assoc, inv_mul_cancel_left] at huv
        exact huv
      obtain ⟨rfl, _⟩ := huniq a haA b hbB hab
      rw [one_mul] at hau
      exact absurd (hau ▸ huA) hxinvA
  have hcard_lt : #A₁ < #A := by
    have hss : A₁ ⊂ A.image (· * x⁻¹) := by
      refine ssubset_iff_subset_ne.mpr ⟨inter_subset_right, fun heq ↦ hxinvA ?_⟩
      have hmem : x⁻¹ ∈ A.image (· * x⁻¹) := mem_image.mpr ⟨1, h1A, one_mul x⁻¹⟩
      exact (mem_inter.mp (heq ▸ hmem)).1
    calc
      #A₁ < #(A.image (· * x⁻¹)) := card_lt_card hss
      _ = #A := card_image_of_injective A (mul_left_injective x⁻¹)
  have hA₁_card : #A₁ + #(A \ A.image (· * x⁻¹)) = #A := by
    rw [add_comm]
    exact card_sdiff_add_card_inter A (A.image (· * x⁻¹))
  have hB₁_card : #B₁ = #B + #(B \ B.image (x⁻¹ * ·)) := by
    have hsdiff : #(B.image (x * ·) \ B) = #(B \ B.image (x⁻¹ * ·)) := by
      rw [← image_mul_left_sdiff_eq x, card_image_of_injective _ (mul_right_injective x)]
    have hunion := card_sdiff_add_card (B.image (x * ·)) B
    rw [union_comm, hsdiff, add_comm] at hunion
    exact hunion.symm
  exact ⟨h1A₁, h1B₁, hsub, huniq₁, hcard_lt, hA₁_card, hB₁_card⟩

@[to_additive]
private lemma kemperman_mul_step_left {A B : Finset G} {x : G}
    (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1)
    (hxA : x ∈ A) (hxB : x ∈ B) (hx1 : x ≠ 1) :
    (1 : G) ∈ A ∪ A.image (· * x) ∧
      (1 : G) ∈ B ∩ B.image (x⁻¹ * ·) ∧
      (A ∪ A.image (· * x)) * (B ∩ B.image (x⁻¹ * ·)) ⊆ A * B ∧
      (∀ u ∈ A ∪ A.image (· * x), ∀ v ∈ B ∩ B.image (x⁻¹ * ·), u * v = 1 → u = 1 ∧ v = 1) ∧
      #(A ∪ A.image (· * x)) = #A + #(A \ A.image (· * x⁻¹)) ∧
      #(B ∩ B.image (x⁻¹ * ·)) + #(B \ B.image (x⁻¹ * ·)) = #B := by
  let A₂ := A ∪ A.image (· * x)
  let B₂ := B ∩ B.image (x⁻¹ * ·)
  have hxinvB : x⁻¹ ∉ B := fun h ↦ hx1 (huniq x hxA x⁻¹ h (mul_inv_cancel x)).1
  have h1A₂ : (1 : G) ∈ A₂ := mem_union_left _ h1A
  have h1B₂ : (1 : G) ∈ B₂ :=
    mem_inter.mpr ⟨h1B, mem_image.mpr ⟨x, hxB, inv_mul_cancel x⟩⟩
  have hsub : A₂ * B₂ ⊆ A * B := by
    intro g hg
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp hg
    obtain ⟨hvB, hvxB⟩ := mem_inter.mp hv
    rcases mem_union.mp hu with huA | huAx
    · exact mul_mem_mul huA hvB
    · obtain ⟨a, haA, rfl⟩ := mem_image.mp huAx
      obtain ⟨b, hbB, rfl⟩ := mem_image.mp hvxB
      have heq : a * x * (x⁻¹ * b) = a * b := by
        rw [mul_assoc, mul_inv_cancel_left]
      rw [heq]
      exact mul_mem_mul haA hbB
  have huniq₂ : ∀ u ∈ A₂, ∀ v ∈ B₂, u * v = 1 → u = 1 ∧ v = 1 := by
    intro u hu v hv huv
    obtain ⟨hvB, hvxB⟩ := mem_inter.mp hv
    rcases mem_union.mp hu with huA | huAx
    · exact huniq u huA v hvB huv
    · obtain ⟨a, haA, hau⟩ := mem_image.mp huAx
      obtain ⟨b, hbB, hbv⟩ := mem_image.mp hvxB
      have hab : a * b = 1 := by
        rw [← hau, ← hbv, mul_assoc, mul_inv_cancel_left] at huv
        exact huv
      obtain ⟨_, rfl⟩ := huniq a haA b hbB hab
      rw [mul_one] at hbv
      exact absurd (hbv ▸ hvB) hxinvB
  have hA₂_card : #A₂ = #A + #(A \ A.image (· * x⁻¹)) := by
    have hsdiff : #(A.image (· * x) \ A) = #(A \ A.image (· * x⁻¹)) := by
      rw [← image_mul_right_sdiff_eq x, card_image_of_injective _ (mul_left_injective x)]
    have hunion := card_sdiff_add_card (A.image (· * x)) A
    rw [union_comm, hsdiff, add_comm] at hunion
    exact hunion.symm
  have hB₂_card : #B₂ + #(B \ B.image (x⁻¹ * ·)) = #B := by
    rw [add_comm]
    exact card_sdiff_add_card_inter B (B.image (x⁻¹ * ·))
  exact ⟨h1A₂, h1B₂, hsub, huniq₂, hA₂_card, hB₂_card⟩

/-- Kemperman's unique-representation product bound at the identity: if `A` and `B` are finite
subsets of an arbitrary group `G` containing `1` such that `1` has a unique representation as
`a * b` with `a ∈ A` and `b ∈ B`, then `#A + #B - 1 ≤ #(A * B)`. -/
@[to_additive kemperman_card_add_card_sub_one_le_card_add_of_unique_zero
/-- Kemperman's unique-representation sum bound at zero: if `A` and `B` are finite subsets of an
arbitrary additive group `G` containing `0` such that `0` has a unique representation as `a + b`
with `a ∈ A` and `b ∈ B`, then `#A + #B - 1 ≤ #(A + B)`. -/]
theorem kemperman_card_add_card_sub_one_le_card_mul_of_unique_one {A B : Finset G}
    (h1A : (1 : G) ∈ A) (h1B : (1 : G) ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) :
    #A + #B - 1 ≤ #(A * B) := by
  suffices hmain : ∀ d m : ℕ, ∀ A B : Finset G,
      (1 : G) ∈ A → (1 : G) ∈ B →
      (∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1 ∧ b = 1) →
      2 * #(A * B) - (#A + #B) = d → #A = m → #A + #B - 1 ≤ #(A * B) from
    hmain (2 * #(A * B) - (#A + #B)) #A A B h1A h1B huniq rfl rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih_d =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro A B h1A h1B huniq hd hm
      have hA_le : #A ≤ #(A * B) := card_le_card (subset_mul_left A h1B)
      have hB_le : #B ≤ #(A * B) := card_le_card (subset_mul_right B h1A)
      by_cases hinter : ∀ x ∈ A ∩ B, x = 1
      · -- Base case: `A ∩ B = {1}`, so `A ∪ B ⊆ A * B` directly yields the bound.
        have hAB_inter : A ∩ B = {1} := by
          ext y
          simp only [mem_singleton]
          exact ⟨hinter y, fun hy ↦ hy ▸ mem_inter.mpr ⟨h1A, h1B⟩⟩
        have hunion_sub : A ∪ B ⊆ A * B :=
          union_subset (subset_mul_left A h1B) (subset_mul_right B h1A)
        have hcard_u : #(A ∪ B) ≤ #(A * B) := card_le_card hunion_sub
        have hcard_ui := card_union_add_card_inter A B
        rw [hAB_inter, card_singleton] at hcard_ui
        omega
      · push Not at hinter
        obtain ⟨x, hxAB, hx1⟩ := hinter
        obtain ⟨hxA, hxB⟩ := mem_inter.mp hxAB
        by_cases hcmp : #(A \ A.image (· * x⁻¹)) ≤ #(B \ B.image (x⁻¹ * ·))
        · -- Step: right transform `(A ∩ A x⁻¹, B ∪ x B)` does not increase `d` and shrinks `#A`.
          obtain ⟨h1A₁, h1B₁, hsub₁, huniq₁, hA₁_lt, hA₁_card, hB₁_card⟩ :=
            kemperman_mul_step_right h1A h1B huniq hxA hxB hx1
          set A₁ := A ∩ A.image (· * x⁻¹)
          set B₁ := B ∪ B.image (x * ·)
          have hprod₁ : #(A₁ * B₁) ≤ #(A * B) := card_le_card hsub₁
          have hB₁_le : #B₁ ≤ #(A₁ * B₁) := card_le_card (subset_mul_right _ h1A₁)
          set d₁ := 2 * #(A₁ * B₁) - (#A₁ + #B₁)
          have hbound₁ : #A₁ + #B₁ - 1 ≤ #(A₁ * B₁) := by
            by_cases hd₁ : d₁ < d
            · exact ih_d d₁ hd₁ _ _ _ h1A₁ h1B₁ huniq₁ rfl rfl
            · have hd₁_eq : d₁ = d := by omega
              exact ih_m _ (hm ▸ hA₁_lt) _ _ h1A₁ h1B₁ huniq₁ hd₁_eq rfl
          omega
        · -- Step: left transform `(A ∪ A x, B ∩ x⁻¹ B)` strictly decreases `d`.
          obtain ⟨h1A₂, h1B₂, hsub₂, huniq₂, hA₂_card, hB₂_card⟩ :=
            kemperman_mul_step_left h1A h1B huniq hxA hxB hx1
          set A₂ := A ∪ A.image (· * x)
          set B₂ := B ∩ B.image (x⁻¹ * ·)
          have hprod₂ : #(A₂ * B₂) ≤ #(A * B) := card_le_card hsub₂
          have hA₂_le : #A₂ ≤ #(A₂ * B₂) := card_le_card (subset_mul_left _ h1B₂)
          have hB₂_le : #B₂ ≤ #(A₂ * B₂) := card_le_card (subset_mul_right _ h1A₂)
          set d₂ := 2 * #(A₂ * B₂) - (#A₂ + #B₂)
          have hd₂ : d₂ < d := by omega
          have hbound₂ : #A₂ + #B₂ - 1 ≤ #(A₂ * B₂) :=
            ih_d d₂ hd₂ _ _ _ h1A₂ h1B₂ huniq₂ rfl rfl
          omega

/-- Kemperman's unique-representation product bound: if `A` and `B` are finite subsets of an
arbitrary group `G` and `a₀ ∈ A`, `b₀ ∈ B` satisfy that `a₀ * b₀` has a unique representation as
`a * b` with `a ∈ A` and `b ∈ B`, then `#A + #B - 1 ≤ #(A * B)`. -/
@[to_additive card_add_card_sub_one_le_card_add_of_unique_rep
/-- Kemperman's unique-representation sum bound: if `A` and `B` are finite subsets of an arbitrary
additive group `G` and `a₀ ∈ A`, `b₀ ∈ B` satisfy that `a₀ + b₀` has a unique representation as
`a + b` with `a ∈ A` and `b ∈ B`, then `#A + #B - 1 ≤ #(A + B)`. -/]
theorem card_add_card_sub_one_le_card_mul_of_unique_rep {A B : Finset G} {a₀ b₀ : G}
    (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a * b = a₀ * b₀ → a = a₀ ∧ b = b₀) :
    #A + #B - 1 ≤ #(A * B) := by
  set A' := A.image (a₀⁻¹ * ·)
  set B' := B.image (· * b₀⁻¹)
  have h1A' : (1 : G) ∈ A' := mem_image.mpr ⟨a₀, ha₀, inv_mul_cancel a₀⟩
  have h1B' : (1 : G) ∈ B' := mem_image.mpr ⟨b₀, hb₀, mul_inv_cancel b₀⟩
  have huniq' : ∀ u ∈ A', ∀ v ∈ B', u * v = 1 → u = 1 ∧ v = 1 := by
    intro u hu v hv huv
    obtain ⟨a, haA, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hbB, rfl⟩ := mem_image.mp hv
    have hab : a * b = a₀ * b₀ := by
      calc
        a * b = a₀ * (a₀⁻¹ * a * (b * b₀⁻¹)) * b₀ := by
          simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
        _ = a₀ * 1 * b₀ := by rw [huv]
        _ = a₀ * b₀ := by rw [mul_one]
    obtain ⟨ha_eq, hb_eq⟩ := huniq a haA b hbB hab
    rw [ha_eq, hb_eq]
    exact ⟨inv_mul_cancel a₀, mul_inv_cancel b₀⟩
  have hbound := kemperman_card_add_card_sub_one_le_card_mul_of_unique_one h1A' h1B' huniq'
  have hcardA' : #A' = #A := card_image_of_injective A (mul_right_injective a₀⁻¹)
  have hcardB' : #B' = #B := card_image_of_injective B (mul_left_injective b₀⁻¹)
  have hprod_eq : A' * B' = (A * B).image fun g ↦ a₀⁻¹ * g * b₀⁻¹ := by
    ext x
    simp only [A', B', mem_mul, mem_image]
    constructor
    · rintro ⟨_, ⟨a, haA, rfl⟩, _, ⟨b, hbB, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, haA, b, hbB, rfl⟩, by simp only [mul_assoc]⟩
    · rintro ⟨_, ⟨a, haA, b, hbB, rfl⟩, rfl⟩
      exact ⟨a₀⁻¹ * a, ⟨a, haA, rfl⟩, b * b₀⁻¹, ⟨b, hbB, rfl⟩, by simp only [mul_assoc]⟩
  have hinj : Function.Injective (fun g : G ↦ a₀⁻¹ * g * b₀⁻¹) :=
    (mul_left_injective b₀⁻¹).comp (mul_right_injective a₀⁻¹)
  have hcardAB' : #(A' * B') = #(A * B) := by
    rw [hprod_eq, card_image_of_injective _ hinj]
  rw [hcardA', hcardB', hcardAB'] at hbound
  exact hbound

end Kemperman

end Finset

namespace List

section SublistProd

variable {G : Type*} [Monoid G] [DecidableEq G]

/-- The finite set of all nonempty sublist products of a list of finsets `L : List (Finset G)`,
consisting of all elements belonging to `S.prod` for some nonempty sublist `S` of `L`. -/
@[expose, to_additive
/-- The finite set of all nonempty sublist sums of a list of finsets `L : List (Finset G)`,
consisting of all elements belonging to `S.sum` for some nonempty sublist `S` of `L`. -/]
def sublistProd (L : List (Finset G)) : Finset G :=
  L.foldr (fun A P ↦ A ∪ P ∪ A * P) ∅

@[to_additive (attr := simp, grind =)]
lemma sublistProd_nil : ([] : List (Finset G)).sublistProd = ∅ :=
  rfl

@[to_additive (attr := simp, grind =)]
lemma sublistProd_cons (A : Finset G) (L : List (Finset G)) :
    (A :: L).sublistProd = A ∪ L.sublistProd ∪ A * L.sublistProd :=
  rfl

-- Higher simp priority than `sublistProd_cons` so `[A].sublistProd` simplifies directly to `A`.
@[to_additive (attr := simp high)]
lemma sublistProd_singleton (A : Finset G) :
    ([A] : List (Finset G)).sublistProd = A := by
  simp only [sublistProd_cons, sublistProd_nil, Finset.union_empty, Finset.mul_empty]

/-- The nonempty sublist product of a two-element list `[A, B]` is `A ∪ B ∪ A * B`. -/
@[to_additive
/-- The nonempty sublist sum of a two-element list `[A, B]` is `A ∪ B ∪ A + B`. -/]
lemma sublistProd_pair (A B : Finset G) :
    ([A, B] : List (Finset G)).sublistProd = A ∪ B ∪ A * B := by
  rw [sublistProd_cons, sublistProd_singleton]

/-- An element `g` belongs to `L.sublistProd` if and only if `g ∈ S.prod` for some nonempty
sublist `S` of `L`. -/
@[to_additive (attr := grind =)
/-- An element `g` belongs to `L.sublistSum` if and only if `g ∈ S.sum` for some nonempty
sublist `S` of `L`. -/]
lemma mem_sublistProd_iff {L : List (Finset G)} {g : G} :
    g ∈ L.sublistProd ↔ ∃ S : List (Finset G), S.Sublist L ∧ S ≠ [] ∧ g ∈ S.prod := by
  induction L generalizing g with
  | nil =>
    simp only [sublistProd_nil, Finset.notMem_empty, List.sublist_nil, false_iff]
    rintro ⟨S, rfl, hne, _⟩
    exact hne rfl
  | cons A L ih =>
    simp only [sublistProd_cons, Finset.mem_union, Finset.mem_mul]
    constructor
    · rintro ((hgA | hgL) | ⟨a, haA, b, hbL, rfl⟩)
      · refine ⟨[A], (List.nil_sublist L).cons_cons A, List.cons_ne_nil _ _, ?_⟩
        simpa only [List.prod_cons, List.prod_nil, mul_one] using hgA
      · obtain ⟨S, hSL, hne, hgS⟩ := ih.mp hgL
        exact ⟨S, hSL.cons A, hne, hgS⟩
      · obtain ⟨S, hSL, _, hbS⟩ := ih.mp hbL
        refine ⟨A :: S, hSL.cons_cons A, List.cons_ne_nil _ _, ?_⟩
        rw [List.prod_cons]
        exact Finset.mul_mem_mul haA hbS
    · rintro ⟨S, hS, hne, hgS⟩
      cases hS with
      | cons _ hSL =>
        exact Or.inl (Or.inr (ih.mpr ⟨S, hSL, hne, hgS⟩))
      | cons_cons _ hSL =>
        rename_i S'
        by_cases hS' : S' = []
        · subst hS'
          rw [List.prod_cons, List.prod_nil, mul_one] at hgS
          exact Or.inl (Or.inl hgS)
        · rw [List.prod_cons] at hgS
          obtain ⟨a, haA, b, hbS', rfl⟩ := Finset.mem_mul.mp hgS
          exact Or.inr ⟨a, haA, b, ih.mpr ⟨S', hSL, hS', hbS'⟩, rfl⟩

/-- Every finset occurring in `L` is a subset of `L.sublistProd`. -/
@[to_additive /-- Every finset occurring in `L` is a subset of `L.sublistSum`. -/]
lemma subset_sublistProd_of_mem {L : List (Finset G)} {A : Finset G} (hA : A ∈ L) :
    A ⊆ L.sublistProd := by
  intro g hg
  refine mem_sublistProd_iff.mpr ⟨[A], List.singleton_sublist.mpr hA, List.cons_ne_nil _ _, ?_⟩
  simpa only [List.prod_cons, List.prod_nil, mul_one] using hg

/-- `List.sublistProd` is monotone with respect to `List.Sublist`. -/
@[to_additive /-- `List.sublistSum` is monotone with respect to `List.Sublist`. -/]
lemma sublistProd_mono_sublist {L₁ L₂ : List (Finset G)} (h : L₁.Sublist L₂) :
    L₁.sublistProd ⊆ L₂.sublistProd := by
  intro g hg
  obtain ⟨S, hSL₁, hne, hgS⟩ := mem_sublistProd_iff.mp hg
  exact mem_sublistProd_iff.mpr ⟨S, hSL₁.trans h, hne, hgS⟩

/-- The nonempty sublist product of a concatenation `L₁ ++ L₂` decomposes as
`L₁.sublistProd ∪ L₂.sublistProd ∪ L₁.sublistProd * L₂.sublistProd`. -/
@[to_additive
/-- The nonempty sublist sum of a concatenation `L₁ ++ L₂` decomposes as
`L₁.sublistSum ∪ L₂.sublistSum ∪ L₁.sublistSum + L₂.sublistSum`. -/]
lemma sublistProd_append (L₁ L₂ : List (Finset G)) :
    (L₁ ++ L₂).sublistProd =
      L₁.sublistProd ∪ L₂.sublistProd ∪ L₁.sublistProd * L₂.sublistProd := by
  induction L₁ with
  | nil =>
    simp only [List.nil_append, sublistProd_nil, Finset.empty_union, Finset.empty_mul,
      Finset.union_empty]
  | cons A L₁ ih =>
    simp only [List.cons_append, sublistProd_cons, ih, Finset.mul_union, Finset.union_mul,
      mul_assoc]
    ext x
    simp only [Finset.mem_union]
    tauto

/-- `List.sublistProd` is monotone under pointwise inclusion of lists of finsets. -/
@[to_additive
/-- `List.sublistSum` is monotone under pointwise inclusion of lists of finsets. -/]
lemma sublistProd_mono_forall₂ {L₁ L₂ : List (Finset G)} (h : List.Forall₂ (· ⊆ ·) L₁ L₂) :
    L₁.sublistProd ⊆ L₂.sublistProd := by
  induction h with
  | nil => exact Finset.Subset.rfl
  | cons hAB _ ih =>
    simp only [sublistProd_cons]
    exact Finset.union_subset_union (Finset.union_subset_union hAB ih)
      (Finset.mul_subset_mul hAB ih)

/-- Applying a monoid homomorphism pointwise commutes with `List.sublistProd`. -/
@[to_additive
/-- Applying an additive monoid homomorphism pointwise commutes with `List.sublistSum`. -/]
lemma sublistProd_map_image {H F : Type*} [Monoid H] [DecidableEq H]
    [FunLike F G H] [MonoidHomClass F G H] (f : F) (L : List (Finset G)) :
    (L.map (Finset.image f)).sublistProd = L.sublistProd.image f := by
  induction L with
  | nil =>
    simp only [List.map_nil, sublistProd_nil, Finset.image_empty]
  | cons A L ih =>
    simp only [List.map_cons, sublistProd_cons, ih, Finset.image_union, Finset.image_mul]

end SublistProd

section SublistProdBound

variable {G : Type*} [Group G] [DecidableEq G]

/-- If the identity element `1` does not lie in `L.sublistProd` for a list `L` of finite subsets
of an arbitrary group `G`, then `(L.map Finset.card).sum ≤ L.sublistProd.card`. -/
@[to_additive
/-- If `0` does not lie in `L.sublistSum` for a list `L` of finite subsets of an arbitrary
additive group `G`, then `(L.map Finset.card).sum ≤ L.sublistSum.card`. -/]
theorem sum_card_le_card_sublistProd_of_one_notMem {L : List (Finset G)}
    (h1 : (1 : G) ∉ L.sublistProd) :
    (L.map Finset.card).sum ≤ L.sublistProd.card := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.zero_le]
  | cons A L ih =>
    have h1' := h1
    simp only [sublistProd_cons, Finset.mem_union, not_or] at h1'
    obtain ⟨⟨h1A, h1L⟩, h1AL⟩ := h1'
    have ihL := ih h1L
    have huniq : ∀ a ∈ insert (1 : G) A, ∀ b ∈ insert (1 : G) L.sublistProd,
        a * b = 1 → a = 1 ∧ b = 1 := by
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haA
      · rw [one_mul] at hab
        exact ⟨rfl, hab⟩
      · rcases Finset.mem_insert.mp hb with rfl | hbP
        · rw [mul_one] at hab
          exact ⟨hab, rfl⟩
        · exact absurd (hab ▸ Finset.mul_mem_mul haA hbP) h1AL
    have hkem := Finset.kemperman_card_add_card_sub_one_le_card_mul_of_unique_one
      (Finset.mem_insert_self (1 : G) A) (Finset.mem_insert_self (1 : G) L.sublistProd) huniq
    have hprod_eq : insert (1 : G) A * insert (1 : G) L.sublistProd =
        insert (1 : G) (A :: L).sublistProd := by
      ext x
      simp only [sublistProd_cons, Finset.mem_mul, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨a, rfl | haA, b, rfl | hbP, rfl⟩
        · exact Or.inl (mul_one 1)
        · exact Or.inr (Or.inl (Or.inr (by simpa only [one_mul] using hbP)))
        · exact Or.inr (Or.inl (Or.inl (by simpa only [mul_one] using haA)))
        · exact Or.inr (Or.inr ⟨a, haA, b, hbP, rfl⟩)
      · rintro (rfl | ((hxA | hxP) | ⟨a, haA, b, hbP, rfl⟩))
        · exact ⟨1, Or.inl rfl, 1, Or.inl rfl, mul_one 1⟩
        · exact ⟨x, Or.inr hxA, 1, Or.inl rfl, mul_one x⟩
        · exact ⟨1, Or.inl rfl, x, Or.inr hxP, one_mul x⟩
        · exact ⟨a, Or.inr haA, b, Or.inr hbP, rfl⟩
    have hcardA' : (insert (1 : G) A).card = A.card + 1 := Finset.card_insert_of_notMem h1A
    have hcardP' : (insert (1 : G) L.sublistProd).card = L.sublistProd.card + 1 :=
      Finset.card_insert_of_notMem h1L
    have hcard_prod : (insert (1 : G) A * insert (1 : G) L.sublistProd).card =
        (A :: L).sublistProd.card + 1 := by
      rw [hprod_eq, Finset.card_insert_of_notMem h1]
    simp only [List.map_cons, List.sum_cons]
    omega

end SublistProdBound

/-! ### Non-abelian tightness and sharpness witnesses in `DihedralGroup 3` -/

section Witnesses

open scoped Finset

/-- Tightness and non-commutativity witness for `List.sum_card_le_card_sublistProd_of_one_notMem`
in the non-abelian group `DihedralGroup 3`: the nonempty subsets `A = {r 1, sr 0}` and
`B = {r 1, sr 1}` satisfy `A * B ≠ B * A`, `1 ∉ [A, B].sublistProd`, and exact equality
`#([A, B].sublistProd) = #A + #B = 4`. -/
theorem exists_sublistProd_tight_dihedral_three :
    ∃ A B : Finset (DihedralGroup 3),
      A.Nonempty ∧ B.Nonempty ∧
      A * B ≠ B * A ∧
      (1 : DihedralGroup 3) ∉ [A, B].sublistProd ∧
      #([A, B].sublistProd) = #A + #B := by
  refine ⟨{DihedralGroup.r 1, DihedralGroup.sr 0}, {DihedralGroup.r 1, DihedralGroup.sr 1}, ?_⟩
  decide

/-- Sharpness counterexample for `List.sum_card_le_card_sublistProd_of_one_notMem` in the
non-abelian group `DihedralGroup 3`: the nonempty subsets `A = {r 1, r 2, sr 0, sr 1}` and
`B = {r 1, r 2, sr 0}` both omit `1`, yet satisfy `1 ∈ [A, B].sublistProd` and violate the
cardinality bound with `#([A, B].sublistProd) = 6 < 7 = #A + #B`. -/
theorem exists_sublistProd_lt_sum_card_dihedral_three :
    ∃ A B : Finset (DihedralGroup 3),
      A.Nonempty ∧ B.Nonempty ∧
      (1 : DihedralGroup 3) ∉ A ∧ (1 : DihedralGroup 3) ∉ B ∧
      (1 : DihedralGroup 3) ∈ [A, B].sublistProd ∧
      #([A, B].sublistProd) < #A + #B := by
  refine ⟨{DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.sr 0, DihedralGroup.sr 1},
    {DihedralGroup.r 1, DihedralGroup.r 2, DihedralGroup.sr 0}, ?_⟩
  decide

end Witnesses

end List
