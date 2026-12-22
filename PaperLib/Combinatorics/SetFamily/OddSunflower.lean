module

public import PaperLib.Combinatorics.SetFamily.Sunflower
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Data.Finset.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.IntervalCases

/-!
# Even-Sunflowers, Odd-Sunflowers, and Exponential Lower Bounds

This module develops `r`-sunflowers, even-degree sunflowers (`IsEvenSunflower`), and odd-degree
sunflowers (`IsOddSunflower`) on finite set families, together with the binary linear algebra upper
bound for even-sunflower-free families, product and recursive lower-bound constructions, exact
small-`n` bounds, and `[Nontrivial]` separation and sharpness witnesses:

1. **`r`-Sunflowers, even-sunflowers, and odd-sunflowers**: `Finset.IsRSunflowerOf`,
   `Finset.IsRSunflower`, `Finset.IsEvenSunflower`, `Finset.IsOddSunflower`,
   `Finset.IsEvenSunflowerFree`, and `Finset.IsOddSunflowerFree`, with `_def` / `@[grind =] _iff`
   characterizations, `@[simp]` empty/singleton evaluations, downward monotonicity, and invariance
   under embeddings and equivalences.
2. **Bridges to sunflowers and intersecting families**: every odd-sized sunflower of nonempty sets
   (in particular every `3`-sunflower of nonempty sets) is an odd-sunflower; every `r`-sunflower
   (`r ≥ 3`) contains a `3`-sunflower, so every odd-sunflower-free family (even permitting `∅`) is
   `IsRSunflower`-free, and every odd-sunflower-free family of nonempty sets is `Set.Intersecting`.
   Concrete `[Nontrivial]` witnesses on `Fin 2`, `Fin 3`, and `Fin 4` show that empty-set exclusion
   is essential for the `3`-sunflower and intersectingness bridges and that neither an
   even-sunflower nor an odd-sunflower need be a classical sunflower.
3. **Even-sunflower extremal theorem**: over `ZMod 2`, indicator vectors of members of an
   even-sunflower-free family of nonempty sets are linearly independent, giving
   `#ℱ ≤ Fintype.card α` (attained by singleton sets), while adjoining `∅` yields
   `#ℱ = Fintype.card α + 1`.
4. **Product closure, lower bounds, and small-`n` exact bounds**: taking disjoint sums
   `A.disjSum B` of an odd-sunflower-free antichain `ℬ` of nonempty sets with an odd-sunflower-free
   family `𝒢` (including `∅ ∈ 𝒢`) yields an odd-sunflower-free family of cardinality `#ℬ * #𝒢`.
   Iterating the triangle `K_3` gives odd-sunflower-free families of nonempty sets of cardinality
   at least `3 ^ (n / 3)` for every `1 ≤ n`, a `6`-set family on `Fin 4` beats `1.502 ^ 4`, and
   exact upper bounds `#ℱ ≤ n` for `n = 0, 1, 2, 3` refute strict `f_odd(n) > 1.502 ^ n` at small
   `n`.

## Main declarations

- `Finset.IsRSunflowerOf`, `Finset.IsRSunflower`, `Finset.IsEvenSunflower`,
  `Finset.IsOddSunflower`, `Finset.IsEvenSunflowerFree`, `Finset.IsOddSunflowerFree`: sunflower,
  even-sunflower, odd-sunflower, and freeness predicates with `_def`, `_iff`, `@[simp]`
  empty/singleton lemmas, monotonicity, and embedding/equivalence invariance.
- `Finset.isOddSunflower_of_isSunflower_odd`, `Finset.isOddSunflower_of_isRSunflowerOf_three`,
  `Finset.exists_isRSunflowerOf_three_of_isRSunflower`,
  `Finset.not_isRSunflower_of_isOddSunflowerFree`, `Finset.isOddSunflower_pair_of_disjoint`,
  `Finset.intersecting_of_isOddSunflowerFree`: bridges to classical sunflowers and
  `Set.Intersecting`.
- `Finset.isRSunflowerOf_three_empty_witness_fin_two`,
  `Finset.isOddSunflowerFree_not_intersecting_witness_fin_two`,
  `Finset.isOddSunflower_not_isSunflower_witness_fin_three`,
  `Finset.isEvenSunflower_not_isSunflower_witness_fin_four`: `[Nontrivial]` separation and
  emptiness-sharpness witnesses.
- `Finset.zmodIndicator`, `Finset.linearIndependent_zmodIndicator_of_isEvenSunflowerFree`,
  `Finset.card_le_card_of_isEvenSunflowerFree`, `Finset.isEvenSunflowerFree_singletons`,
  `Finset.isEvenSunflowerFree_insert_empty_singletons`: `ZMod 2` linear independence,
  `f_even(n) = n` for nonempty sets, attainment, and `n + 1` sharpness with `∅`.
- `Finset.sumProdFamily`, `Finset.isOddSunflowerFree_sumProdFamily`,
  `Finset.exists_isOddSunflowerFree_pow_div_three_le`, `Finset.oddSfWitnessFour`,
  `Finset.card_le_of_isOddSunflowerFree_fin_zero`, `Finset.card_le_of_isOddSunflowerFree_fin_one`,
  `Finset.card_le_of_isOddSunflowerFree_fin_two`, `Finset.card_le_of_isOddSunflowerFree_fin_three`,
  `Finset.card_lt_fpp_const_of_isOddSunflowerFree_le_three`: product closure, `3 ^ (n / 3)` lower
  bound, `Fin 4` `6`-set witness, and `n ≤ 3` exact bounds.

## References

* Jan Petr, Pavel Turek, *Towards odd-sunflowers: temperate families and lightnings*,
  arXiv:2406.18437 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib

namespace Finset

section Definitions

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A finite set family `𝒮` is an `r`-sunflower if `#𝒮 = r`, `3 ≤ r`, and `𝒮` is a sunflower in
the meet-semilattice `Finset α`. -/
def IsRSunflowerOf (r : ℕ) (𝒮 : Finset (Finset α)) : Prop :=
  #𝒮 = r ∧ 3 ≤ r ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α))

/-- Definitional unfolding of `Finset.IsRSunflowerOf`. -/
theorem isRSunflowerOf_def (r : ℕ) (𝒮 : Finset (Finset α)) :
    IsRSunflowerOf r 𝒮 = (#𝒮 = r ∧ 3 ≤ r ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α))) := rfl

/-- Characterization of `Finset.IsRSunflowerOf`. -/
@[grind =]
theorem isRSunflowerOf_iff (r : ℕ) (𝒮 : Finset (Finset α)) :
    IsRSunflowerOf r 𝒮 ↔ #𝒮 = r ∧ 3 ≤ r ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := Iff.rfl

/-- A finite set family `𝒮` is a classical `r`-sunflower (for some `r ≥ 3`) if `3 ≤ #𝒮` and `𝒮`
is a sunflower in `Finset α`. -/
def IsRSunflower (𝒮 : Finset (Finset α)) : Prop :=
  3 ≤ #𝒮 ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α))

/-- Definitional unfolding of `Finset.IsRSunflower`. -/
theorem isRSunflower_def (𝒮 : Finset (Finset α)) :
    IsRSunflower 𝒮 = (3 ≤ #𝒮 ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α))) := rfl

/-- Characterization of `Finset.IsRSunflower`. -/
@[grind =]
theorem isRSunflower_iff (𝒮 : Finset (Finset α)) :
    IsRSunflower 𝒮 ↔ 3 ≤ #𝒮 ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := Iff.rfl

/-- Every `r`-sunflower is a classical sunflower of size at least `3`. -/
theorem IsRSunflowerOf.isRSunflower {r : ℕ} {𝒮 : Finset (Finset α)}
    (h𝒮 : IsRSunflowerOf r 𝒮) : IsRSunflower 𝒮 :=
  ⟨h𝒮.1.symm ▸ h𝒮.2.1, h𝒮.2.2⟩

/-- An empty family is not an `r`-sunflower. -/
@[simp]
theorem not_isRSunflowerOf_empty (r : ℕ) : ¬ IsRSunflowerOf r (∅ : Finset (Finset α)) := by
  intro h; have h1 := h.1; have h2 := h.2.1; simp at h1; omega

/-- An empty family is not a classical sunflower of size at least `3`. -/
@[simp]
theorem not_isRSunflower_empty : ¬ IsRSunflower (∅ : Finset (Finset α)) := by
  intro h; have h1 := h.1; simp at h1

/-- A singleton family is not an `r`-sunflower. -/
@[simp]
theorem not_isRSunflowerOf_singleton (r : ℕ) (A : Finset α) :
    ¬ IsRSunflowerOf r ({A} : Finset (Finset α)) := by
  intro h; have h1 := h.1; have h2 := h.2.1; simp at h1; omega

/-- A singleton family is not a classical sunflower of size at least `3`. -/
@[simp]
theorem not_isRSunflower_singleton (A : Finset α) :
    ¬ IsRSunflower ({A} : Finset (Finset α)) := by
  intro h; have h1 := h.1; simp at h1

/-- A family `𝒮` satisfying `IsRSunflower` is an `r`-sunflower for `r = #𝒮`. -/
theorem IsRSunflower.isRSunflowerOf {𝒮 : Finset (Finset α)} (h𝒮 : IsRSunflower 𝒮) :
    IsRSunflowerOf #𝒮 𝒮 :=
  ⟨rfl, h𝒮.1, h𝒮.2⟩

/-- A finite set family `ℰ` is an *even-sunflower* if `ℰ` is nonempty, every set in `ℰ` is
nonempty, and every element of `α` lies in an even number of sets of `ℰ` (possibly `0`). -/
def IsEvenSunflower (ℰ : Finset (Finset α)) : Prop :=
  ℰ.Nonempty ∧ (∀ S ∈ ℰ, S.Nonempty) ∧ ∀ x : α, Even (ℰ.filter (x ∈ ·)).card

/-- Definitional unfolding of `Finset.IsEvenSunflower`. -/
theorem isEvenSunflower_def (ℰ : Finset (Finset α)) :
    IsEvenSunflower ℰ =
      (ℰ.Nonempty ∧ (∀ S ∈ ℰ, S.Nonempty) ∧ ∀ x : α, Even (ℰ.filter (x ∈ ·)).card) := rfl

/-- Elementwise characterization of `Finset.IsEvenSunflower`. -/
@[grind =]
theorem isEvenSunflower_iff (ℰ : Finset (Finset α)) :
    IsEvenSunflower ℰ ↔
      ℰ.Nonempty ∧ (∀ S ∈ ℰ, S.Nonempty) ∧ ∀ x : α, Even (ℰ.filter (x ∈ ·)).card := Iff.rfl

/-- A finite set family `𝒪` is an *odd-sunflower* if `#𝒪 ≥ 2`, every set in `𝒪` is nonempty, and
every element of `α` lies either in `0` or in an odd number of sets of `𝒪`. -/
def IsOddSunflower (𝒪 : Finset (Finset α)) : Prop :=
  2 ≤ #𝒪 ∧ (∀ S ∈ 𝒪, S.Nonempty) ∧
    ∀ x : α, (𝒪.filter (x ∈ ·)).card = 0 ∨ Odd (𝒪.filter (x ∈ ·)).card

/-- Definitional unfolding of `Finset.IsOddSunflower`. -/
theorem isOddSunflower_def (𝒪 : Finset (Finset α)) :
    IsOddSunflower 𝒪 = (2 ≤ #𝒪 ∧ (∀ S ∈ 𝒪, S.Nonempty) ∧
      ∀ x : α, (𝒪.filter (x ∈ ·)).card = 0 ∨ Odd (𝒪.filter (x ∈ ·)).card) := rfl

/-- Elementwise characterization of `Finset.IsOddSunflower`. -/
@[grind =]
theorem isOddSunflower_iff (𝒪 : Finset (Finset α)) :
    IsOddSunflower 𝒪 ↔ 2 ≤ #𝒪 ∧ (∀ S ∈ 𝒪, S.Nonempty) ∧
      ∀ x : α, (𝒪.filter (x ∈ ·)).card = 0 ∨ Odd (𝒪.filter (x ∈ ·)).card := Iff.rfl

/-- A finite set family `ℱ` is *even-sunflower-free* if it contains no even-sunflower `ℰ ⊆ ℱ`. -/
def IsEvenSunflowerFree (ℱ : Finset (Finset α)) : Prop :=
  ∀ ℰ ⊆ ℱ, ¬ IsEvenSunflower ℰ

/-- Definitional unfolding of `Finset.IsEvenSunflowerFree`. -/
theorem isEvenSunflowerFree_def (ℱ : Finset (Finset α)) :
    IsEvenSunflowerFree ℱ = (∀ ℰ ⊆ ℱ, ¬ IsEvenSunflower ℰ) := rfl

/-- Characterization of `Finset.IsEvenSunflowerFree`. -/
@[grind =]
theorem isEvenSunflowerFree_iff (ℱ : Finset (Finset α)) :
    IsEvenSunflowerFree ℱ ↔ ∀ ℰ ⊆ ℱ, ¬ IsEvenSunflower ℰ := Iff.rfl

/-- A finite set family `ℱ` is *odd-sunflower-free* if it contains no odd-sunflower `𝒪 ⊆ ℱ`. -/
def IsOddSunflowerFree (ℱ : Finset (Finset α)) : Prop :=
  ∀ 𝒪 ⊆ ℱ, ¬ IsOddSunflower 𝒪

/-- Definitional unfolding of `Finset.IsOddSunflowerFree`. -/
theorem isOddSunflowerFree_def (ℱ : Finset (Finset α)) :
    IsOddSunflowerFree ℱ = (∀ 𝒪 ⊆ ℱ, ¬ IsOddSunflower 𝒪) := rfl

/-- Characterization of `Finset.IsOddSunflowerFree`. -/
@[grind =]
theorem isOddSunflowerFree_iff (ℱ : Finset (Finset α)) :
    IsOddSunflowerFree ℱ ↔ ∀ 𝒪 ⊆ ℱ, ¬ IsOddSunflower 𝒪 := Iff.rfl

/-- The empty family is not an even-sunflower. -/
@[simp]
theorem not_isEvenSunflower_empty : ¬ IsEvenSunflower (∅ : Finset (Finset α)) :=
  fun h ↦ not_nonempty_empty h.1

/-- The empty family is not an odd-sunflower. -/
@[simp]
theorem not_isOddSunflower_empty : ¬ IsOddSunflower (∅ : Finset (Finset α)) := by
  intro h; have hcard := h.1; simp at hcard

/-- No singleton family is an even-sunflower. -/
@[simp]
theorem not_isEvenSunflower_singleton (A : Finset α) :
    ¬ IsEvenSunflower ({A} : Finset (Finset α)) := by
  intro h
  obtain ⟨x, hx⟩ := h.2.1 A (mem_singleton_self A)
  have hev := h.2.2 x
  simp only [filter_singleton, hx, ↓reduceIte, card_singleton] at hev
  exact Nat.not_even_one hev

/-- No singleton family is an odd-sunflower. -/
@[simp]
theorem not_isOddSunflower_singleton (A : Finset α) :
    ¬ IsOddSunflower ({A} : Finset (Finset α)) := by
  intro h; have hcard := h.1; simp at hcard

/-- The empty family is even-sunflower-free. -/
@[simp]
theorem isEvenSunflowerFree_empty : IsEvenSunflowerFree (∅ : Finset (Finset α)) := fun ℰ hℰ ↦ by
  rw [subset_empty.mp hℰ]; exact not_isEvenSunflower_empty

/-- The empty family is odd-sunflower-free. -/
@[simp]
theorem isOddSunflowerFree_empty : IsOddSunflowerFree (∅ : Finset (Finset α)) := fun 𝒪 h𝒪 ↦ by
  rw [subset_empty.mp h𝒪]; exact not_isOddSunflower_empty

/-- Every singleton family is even-sunflower-free. -/
@[simp]
theorem isEvenSunflowerFree_singleton (A : Finset α) :
    IsEvenSunflowerFree ({A} : Finset (Finset α)) := by
  intro ℰ hℰ
  rcases subset_singleton_iff.mp hℰ with rfl | rfl
  · exact not_isEvenSunflower_empty
  · exact not_isEvenSunflower_singleton A

/-- Every singleton family is odd-sunflower-free. -/
@[simp]
theorem isOddSunflowerFree_singleton (A : Finset α) :
    IsOddSunflowerFree ({A} : Finset (Finset α)) := by
  intro 𝒪 h𝒪
  rcases subset_singleton_iff.mp h𝒪 with rfl | rfl
  · exact not_isOddSunflower_empty
  · exact not_isOddSunflower_singleton A

/-- Even-sunflower-freeness is downward closed under inclusion of families. -/
@[gcongr]
theorem IsEvenSunflowerFree.mono {ℱ₁ ℱ₂ : Finset (Finset α)} (h : ℱ₁ ⊆ ℱ₂)
    (hℱ₂ : IsEvenSunflowerFree ℱ₂) : IsEvenSunflowerFree ℱ₁ :=
  fun ℰ hℰ ↦ hℱ₂ ℰ (hℰ.trans h)

/-- Odd-sunflower-freeness is downward closed under inclusion of families. -/
@[gcongr]
theorem IsOddSunflowerFree.mono {ℱ₁ ℱ₂ : Finset (Finset α)} (h : ℱ₁ ⊆ ℱ₂)
    (hℱ₂ : IsOddSunflowerFree ℱ₂) : IsOddSunflowerFree ℱ₁ :=
  fun 𝒪 h𝒪 ↦ hℱ₂ 𝒪 (h𝒪.trans h)

/-- Inserting `∅` preserves even-sunflower-freeness. -/
theorem IsEvenSunflowerFree.insert_empty {ℱ : Finset (Finset α)}
    (hℱ : IsEvenSunflowerFree ℱ) : IsEvenSunflowerFree (insert ∅ ℱ) := by
  intro ℰ hℰ hEv
  exact hℱ ℰ (fun S hS ↦ (mem_insert.mp (hℰ hS)).resolve_left (hEv.2.1 S hS).ne_empty) hEv

/-- Inserting `∅` preserves odd-sunflower-freeness. -/
theorem IsOddSunflowerFree.insert_empty {ℱ : Finset (Finset α)}
    (hℱ : IsOddSunflowerFree ℱ) : IsOddSunflowerFree (insert ∅ ℱ) := by
  intro 𝒪 h𝒪 hOdd
  exact hℱ 𝒪 (fun S hS ↦ (mem_insert.mp (h𝒪 hS)).resolve_left (hOdd.2.1 S hS).ne_empty) hOdd

private lemma card_filter_mem_image_map_apply (f : α ↪ β) (ℱ : Finset (Finset α)) (x : α) :
    ((ℱ.image (Finset.map f)).filter (f x ∈ ·)).card = (ℱ.filter (x ∈ ·)).card := by
  rw [filter_image, card_image_of_injOn]
  · exact congrArg card (filter_congr fun A _ ↦ mem_map' f)
  · exact fun A _ B _ hAB ↦ map_injective f hAB

omit [DecidableEq α] in
private lemma card_filter_mem_image_map_eq_zero (f : α ↪ β) (ℱ : Finset (Finset α)) {y : β}
    (hy : ∀ x : α, f x ≠ y) :
    ((ℱ.image (Finset.map f)).filter (y ∈ ·)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro S hS hmem
  obtain ⟨A, _, rfl⟩ := mem_image.mp hS
  obtain ⟨x, _, hfx⟩ := mem_map.mp hmem
  exact hy x hfx

omit [DecidableEq α] in
private lemma filter_map_preimage_eq (f : α ↪ β) {ℱ : Finset (Finset α)} {𝒮 : Finset (Finset β)}
    (h𝒮 : 𝒮 ⊆ ℱ.image (Finset.map f)) :
    (ℱ.filter fun A ↦ A.map f ∈ 𝒮).image (Finset.map f) = 𝒮 := by
  ext S
  simp only [mem_image, mem_filter]
  refine ⟨fun ⟨_, ⟨_, hAS⟩, hEq⟩ ↦ hEq ▸ hAS, fun hS ↦ ?_⟩
  obtain ⟨A, hA, rfl⟩ := mem_image.mp (h𝒮 hS)
  exact ⟨A, ⟨hA, hS⟩, rfl⟩

/-- Mapping a family along an embedding `f : α ↪ β` preserves `IsEvenSunflower`. -/
theorem IsEvenSunflower.image_map (f : α ↪ β) {ℰ : Finset (Finset α)}
    (hℰ : IsEvenSunflower ℰ) : IsEvenSunflower (ℰ.image (Finset.map f)) := by
  refine ⟨hℰ.1.image _, ?_, fun y ↦ ?_⟩
  · intro S hS
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨x, hx⟩ := hℰ.2.1 A hA
    exact ⟨f x, mem_map.mpr ⟨x, hx, rfl⟩⟩
  · by_cases hy : ∃ x : α, f x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [card_filter_mem_image_map_apply]
      exact hℰ.2.2 x
    · push Not at hy
      rw [card_filter_mem_image_map_eq_zero f ℰ hy]
      exact Even.zero

/-- Mapping a family along an embedding `f : α ↪ β` preserves `IsOddSunflower`. -/
theorem IsOddSunflower.image_map (f : α ↪ β) {𝒪 : Finset (Finset α)}
    (h𝒪 : IsOddSunflower 𝒪) : IsOddSunflower (𝒪.image (Finset.map f)) := by
  refine ⟨?_, ?_, fun y ↦ ?_⟩
  · rw [card_image_of_injective _ (map_injective f)]; exact h𝒪.1
  · intro S hS
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hS
    obtain ⟨x, hx⟩ := h𝒪.2.1 A hA
    exact ⟨f x, mem_map.mpr ⟨x, hx, rfl⟩⟩
  · by_cases hy : ∃ x : α, f x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [card_filter_mem_image_map_apply]; exact h𝒪.2.2 x
    · push Not at hy
      rw [card_filter_mem_image_map_eq_zero f 𝒪 hy]; exact Or.inl rfl

/-- Mapping along an embedding `f : α ↪ β` preserves and reflects `IsEvenSunflowerFree`. -/
@[simp]
theorem isEvenSunflowerFree_image_map_iff (f : α ↪ β) (ℱ : Finset (Finset α)) :
    IsEvenSunflowerFree (ℱ.image (Finset.map f)) ↔ IsEvenSunflowerFree ℱ := by
  refine ⟨fun h ℰ hℰ hEv ↦ h (ℰ.image (Finset.map f)) (image_subset_image hℰ) (hEv.image_map f),
    fun h ℰ' hℰ' hEv' ↦ ?_⟩
  let ℰ := ℱ.filter fun A ↦ A.map f ∈ ℰ'
  have hℰ_img : ℰ.image (Finset.map f) = ℰ' := filter_map_preimage_eq f hℰ'
  refine h ℰ (filter_subset _ ℱ) ⟨?_, fun A hA ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨S, hS⟩ := hEv'.1
    rw [← hℰ_img, mem_image] at hS
    exact ⟨hS.choose, hS.choose_spec.1⟩
  · obtain ⟨y, hy⟩ := hEv'.2.1 (A.map f) (hℰ_img ▸ mem_image_of_mem _ hA)
    obtain ⟨x, hx, _⟩ := mem_map.mp hy
    exact ⟨x, hx⟩
  · have hev := hEv'.2.2 (f x)
    rwa [← hℰ_img, card_filter_mem_image_map_apply] at hev

/-- Mapping along an embedding `f : α ↪ β` preserves and reflects `IsOddSunflowerFree`. -/
@[simp]
theorem isOddSunflowerFree_image_map_iff (f : α ↪ β) (ℱ : Finset (Finset α)) :
    IsOddSunflowerFree (ℱ.image (Finset.map f)) ↔ IsOddSunflowerFree ℱ := by
  refine ⟨fun h 𝒪 h𝒪 hOdd ↦ h (𝒪.image (Finset.map f)) (image_subset_image h𝒪) (hOdd.image_map f),
    fun h 𝒪' h𝒪' hOdd' ↦ ?_⟩
  let 𝒪 := ℱ.filter fun A ↦ A.map f ∈ 𝒪'
  have h𝒪_img : 𝒪.image (Finset.map f) = 𝒪' := filter_map_preimage_eq f h𝒪'
  refine h 𝒪 (filter_subset _ ℱ) ⟨?_, fun A hA ↦ ?_, fun x ↦ ?_⟩
  · rw [← card_image_of_injective 𝒪 (map_injective f), h𝒪_img]; exact hOdd'.1
  · obtain ⟨y, hy⟩ := hOdd'.2.1 (A.map f) (h𝒪_img ▸ mem_image_of_mem _ hA)
    obtain ⟨x, hx, _⟩ := mem_map.mp hy
    exact ⟨x, hx⟩
  · have hdeg := hOdd'.2.2 (f x)
    rwa [← h𝒪_img, card_filter_mem_image_map_apply] at hdeg

/-- Transporting along an equivalence `e : α ≃ β` preserves and reflects `IsEvenSunflowerFree`. -/
theorem isEvenSunflowerFree_image_equiv_iff (e : α ≃ β) (ℱ : Finset (Finset α)) :
    IsEvenSunflowerFree (ℱ.image (Finset.map e.toEmbedding)) ↔ IsEvenSunflowerFree ℱ :=
  isEvenSunflowerFree_image_map_iff e.toEmbedding ℱ

/-- Transporting along an equivalence `e : α ≃ β` preserves and reflects `IsOddSunflowerFree`. -/
theorem isOddSunflowerFree_image_equiv_iff (e : α ≃ β) (ℱ : Finset (Finset α)) :
    IsOddSunflowerFree (ℱ.image (Finset.map e.toEmbedding)) ↔ IsOddSunflowerFree ℱ :=
  isOddSunflowerFree_image_map_iff e.toEmbedding ℱ

end Definitions

section BridgesAndWitnesses

variable {α : Type*} [DecidableEq α]

/-- Any sunflower `𝒮` of nonempty sets having odd cardinality `3 ≤ #𝒮` is an odd-sunflower:
elements in the core `C` belong to all `#𝒮` sets (odd), elements in a single petal `S \ C` belong
to `1` set (odd), and all other elements belong to `0` sets. -/
theorem isOddSunflower_of_isSunflower_odd {𝒮 : Finset (Finset α)} (hcard : 3 ≤ #𝒮)
    (hodd : Odd #𝒮) (hne : ∀ S ∈ 𝒮, S.Nonempty)
    (hsf : Sunflower.IsSunflower (𝒮 : Set (Finset α))) :
    IsOddSunflower 𝒮 := by
  obtain ⟨C, hC⟩ := Sunflower.isSunflower_iff.mp hsf
  refine ⟨by omega, hne, fun x ↦ ?_⟩
  by_cases hxC : x ∈ C
  · right
    have hsub : ∀ S ∈ 𝒮, C ⊆ S := fun S hS ↦ by
      obtain ⟨T, hT⟩ : (𝒮.erase S).Nonempty := by rw [← card_pos, card_erase_of_mem hS]; omega
      exact (hC hS (mem_of_mem_erase hT) (ne_of_mem_erase hT).symm) ▸ inter_subset_left
    rwa [filter_true_of_mem fun S hS ↦ hsub S hS hxC]
  · by_cases hxU : ∃ S ∈ 𝒮, x ∈ S
    · right
      obtain ⟨S₀, hS₀, hxS₀⟩ := hxU
      have hfilt : 𝒮.filter (x ∈ ·) = {S₀} := by
        rw [eq_singleton_iff_unique_mem]
        refine ⟨mem_filter.mpr ⟨hS₀, hxS₀⟩, fun S hS ↦ ?_⟩
        obtain ⟨hS_mem, hxS⟩ := mem_filter.mp hS
        by_contra hne_S
        exact hxC ((hC hS_mem hS₀ hne_S) ▸ mem_inter.mpr ⟨hxS, hxS₀⟩)
      rw [hfilt, card_singleton]
      exact odd_one
    · left
      push Not at hxU
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun S hS ↦ hxU S hS

/-- Every `3`-sunflower of nonempty sets is an odd-sunflower. -/
theorem isOddSunflower_of_isRSunflowerOf_three {𝒮 : Finset (Finset α)}
    (h𝒮 : IsRSunflowerOf 3 𝒮) (hne : ∀ S ∈ 𝒮, S.Nonempty) : IsOddSunflower 𝒮 :=
  isOddSunflower_of_isSunflower_odd (h𝒮.1.symm ▸ le_rfl)
    (h𝒮.1.symm ▸ (by decide : Odd 3)) hne h𝒮.2.2

/-- Every `r`-sunflower (`3 ≤ #𝒮`) contains a `3`-sunflower. -/
theorem exists_isRSunflowerOf_three_of_isRSunflower {𝒮 : Finset (Finset α)}
    (h𝒮 : IsRSunflower 𝒮) : ∃ 𝒮' ⊆ 𝒮, IsRSunflowerOf 3 𝒮' := by
  obtain ⟨𝒮', h𝒮'_sub, h𝒮'_card⟩ := exists_subset_card_eq h𝒮.1
  exact ⟨𝒮', h𝒮'_sub, h𝒮'_card, le_rfl, h𝒮.2.mono h𝒮'_sub⟩

/-- Any two disjoint nonempty sets form an odd-sunflower. -/
theorem isOddSunflower_pair_of_disjoint {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    (hdisj : Disjoint A B) : IsOddSunflower ({A, B} : Finset (Finset α)) := by
  have hne : A ≠ B := fun h ↦ by subst h; rw [disjoint_self] at hdisj; exact hA.ne_empty hdisj
  refine ⟨by rw [card_pair hne], fun S hS ↦ ?_, fun x ↦ ?_⟩
  · rcases mem_insert.mp hS with rfl | hS
    · exact hA
    · rw [mem_singleton.mp hS]; exact hB
  · by_cases hxA : x ∈ A
    · right
      have hxB : x ∉ B := disjoint_left.mp hdisj hxA
      simp [filter_insert, filter_singleton, hxA, hxB, odd_one]
    · by_cases hxB : x ∈ B
      · right
        simp [filter_insert, filter_singleton, hxA, hxB, odd_one]
      · left
        simp [filter_insert, filter_singleton, hxA, hxB]

/-- Every odd-sunflower-free family (even permitting `∅ ∈ ℱ`) contains no classical `r`-sunflower
(`r ≥ 3`). Any `3`-sunflower containing `∅` has empty core, so its remaining two nonempty sets
are disjoint and form a `2`-set odd-sunflower. -/
theorem not_isRSunflower_of_isOddSunflowerFree {ℱ : Finset (Finset α)}
    (hℱ : IsOddSunflowerFree ℱ) :
    ∀ 𝒮 ⊆ ℱ, ¬ IsRSunflower 𝒮 := by
  intro 𝒮 h𝒮 hRS
  obtain ⟨𝒮', h𝒮'_sub, h3⟩ := exists_isRSunflowerOf_three_of_isRSunflower hRS
  have h𝒮'_ℱ : 𝒮' ⊆ ℱ := h𝒮'_sub.trans h𝒮
  by_cases hem : ∅ ∈ 𝒮'
  · have h3' := (isRSunflowerOf_iff 3 𝒮').mp h3
    have her_card : #(𝒮'.erase ∅) = 2 := by rw [card_erase_of_mem hem, h3'.1]
    obtain ⟨A, B, hAB, hEq⟩ := card_eq_two.mp her_card
    have hA_er : A ∈ 𝒮'.erase ∅ := hEq ▸ mem_insert_self A {B}
    have hB_er : B ∈ 𝒮'.erase ∅ := hEq ▸ mem_insert_of_mem (mem_singleton_self B)
    have hA_ne : A.Nonempty := ne_empty_iff_nonempty.mp (ne_of_mem_erase hA_er)
    have hB_ne : B.Nonempty := ne_empty_iff_nonempty.mp (ne_of_mem_erase hB_er)
    obtain ⟨C, hC⟩ := Sunflower.isSunflower_iff.mp h3'.2.2
    have hC_empty : C = ∅ := by
      have heq := hC (mem_coe.mpr hem) (mem_coe.mpr (mem_of_mem_erase hA_er))
        (ne_of_mem_erase hA_er).symm
      rw [empty_inter] at heq
      exact heq.symm
    have hdisj : Disjoint A B := by
      rw [disjoint_iff_inter_eq_empty]
      have heq := hC (mem_coe.mpr (mem_of_mem_erase hA_er))
        (mem_coe.mpr (mem_of_mem_erase hB_er)) hAB
      exact heq.trans hC_empty
    have hpair_sub : ({A, B} : Finset (Finset α)) ⊆ ℱ := fun X hX ↦ by
      rcases mem_insert.mp hX with rfl | hX
      · exact h𝒮'_ℱ (mem_of_mem_erase hA_er)
      · rw [mem_singleton.mp hX]; exact h𝒮'_ℱ (mem_of_mem_erase hB_er)
    exact hℱ {A, B} hpair_sub (isOddSunflower_pair_of_disjoint hA_ne hB_ne hdisj)
  · refine hℱ 𝒮' h𝒮'_ℱ (isOddSunflower_of_isRSunflowerOf_three h3 fun S hS ↦ ?_)
    exact ne_empty_iff_nonempty.mp fun hSe ↦ hem (hSe ▸ hS)

/-- Every odd-sunflower-free family of nonempty sets is intersecting (`Set.Intersecting`). -/
theorem intersecting_of_isOddSunflowerFree {ℱ : Finset (Finset α)}
    (hℱ : IsOddSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) :
    (ℱ : Set (Finset α)).Intersecting := by
  intro A hA B hB hdisj
  refine hℱ {A, B} (fun S hS ↦ ?_) (isOddSunflower_pair_of_disjoint (hne A hA) (hne B hB) hdisj)
  rcases mem_insert.mp hS with rfl | hS
  · exact hA
  · rw [mem_singleton.mp hS]; exact hB

/-- `[Nontrivial]` witness showing the nonempty-member hypothesis is required for `3`-sunflowers to
be odd-sunflowers: on `Fin 2`, `{∅, {0}, {1}}` satisfies `IsRSunflowerOf 3` and `IsRSunflower`, yet
fails `IsOddSunflower`. -/
theorem isRSunflowerOf_three_empty_witness_fin_two :
    Nontrivial (Fin 2) ∧
      IsRSunflowerOf 3 ({∅, {0}, {1}} : Finset (Finset (Fin 2))) ∧
      IsRSunflower ({∅, {0}, {1}} : Finset (Finset (Fin 2))) ∧
      ¬ IsOddSunflower ({∅, {0}, {1}} : Finset (Finset (Fin 2))) := by
  have hsf :
      Sunflower.IsSunflower
        (({∅, {0}, {1}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2))) := by
    rw [Sunflower.isSunflower_iff]
    refine ⟨∅, fun A hA B hB hAB ↦ ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl <;>
      first | exact absurd rfl hAB | decide
  have h3 : IsRSunflowerOf 3 ({∅, {0}, {1}} : Finset (Finset (Fin 2))) :=
    ⟨by decide, le_rfl, hsf⟩
  refine ⟨inferInstance, h3, h3.isRSunflower, fun h ↦ (h.2.1 ∅ (by simp)).ne_empty rfl⟩

/-- `[Nontrivial]` witness showing the nonempty-member hypothesis is required for odd-sunflower-free
families to be intersecting: on `Fin 2`, `{∅, {0}}` is `IsOddSunflowerFree`, yet not
`Set.Intersecting`. -/
theorem isOddSunflowerFree_not_intersecting_witness_fin_two :
    Nontrivial (Fin 2) ∧
      IsOddSunflowerFree ({∅, {0}} : Finset (Finset (Fin 2))) ∧
      ¬ (({∅, {0}} : Finset (Finset (Fin 2))) : Set (Finset (Fin 2))).Intersecting := by
  refine ⟨inferInstance, (isOddSunflowerFree_singleton ({0} : Finset (Fin 2))).insert_empty,
    fun h ↦ h (by simp : (∅ : Finset (Fin 2)) ∈ _) (by simp : ({0} : Finset (Fin 2)) ∈ _)
      disjoint_bot_left⟩

/-- `[Nontrivial]` witness showing that an odd-sunflower need not be a classical sunflower: on
`Fin 3`, `{{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}}` satisfies `IsOddSunflower`, yet fails
`Sunflower.IsSunflower`. -/
theorem isOddSunflower_not_isSunflower_witness_fin_three :
    Nontrivial (Fin 3) ∧
      IsOddSunflower ({{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) ∧
      ¬ Sunflower.IsSunflower (({{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) :
        Set (Finset (Fin 3))) := by
  refine ⟨inferInstance, ⟨by decide, by decide, fun x ↦ by fin_cases x <;> right <;> decide⟩,
    fun hsf ↦ ?_⟩
  obtain ⟨C, hC⟩ := Sunflower.isSunflower_iff.mp hsf
  have h1 : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = C := hC (by simp) (by simp) (by decide)
  have h2 : ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = C := hC (by simp) (by simp) (by decide)
  exact (by decide : ({0, 1} : Finset (Fin 3)) ∩ {0, 2} ≠ ({0, 1} : Finset (Fin 3)) ∩ {1, 2})
    (h1.trans h2.symm)

/-- `[Nontrivial]` witness showing that an even-sunflower need not be a classical sunflower: on
`Fin 4`, `{{0, 1}, {0, 2}, {1, 3}, {2, 3}}` satisfies `IsEvenSunflower`, yet fails
`Sunflower.IsSunflower`. -/
theorem isEvenSunflower_not_isSunflower_witness_fin_four :
    Nontrivial (Fin 4) ∧
      IsEvenSunflower ({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) ∧
      ¬ Sunflower.IsSunflower (({{0, 1}, {0, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))) := by
  refine ⟨inferInstance, ⟨by decide, by decide, fun x ↦ by fin_cases x <;> decide⟩,
    fun hsf ↦ ?_⟩
  obtain ⟨C, hC⟩ := Sunflower.isSunflower_iff.mp hsf
  have h1 : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = C := hC (by simp) (by simp) (by decide)
  have h2 : ({0, 1} : Finset (Fin 4)) ∩ {1, 3} = C := hC (by simp) (by simp) (by decide)
  exact (by decide : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} ≠ ({0, 1} : Finset (Fin 4)) ∩ {1, 3})
    (h1.trans h2.symm)

end BridgesAndWitnesses

section EvenSunflowerExtremal

variable {α : Type*} [DecidableEq α]

/-- Binary `0`-`1` indicator vector `α → ZMod 2` of a finite subset `A : Finset α`. -/
def zmodIndicator (A : Finset α) : α → ZMod 2 :=
  fun x ↦ if x ∈ A then 1 else 0

/-- Definitional unfolding of `Finset.zmodIndicator`. -/
theorem zmodIndicator_def (A : Finset α) :
    zmodIndicator A = fun x ↦ if x ∈ A then 1 else 0 := rfl

/-- Coordinate evaluation of `Finset.zmodIndicator`. -/
@[simp, grind =]
theorem zmodIndicator_apply (A : Finset α) (x : α) :
    zmodIndicator A x = if x ∈ A then 1 else 0 := rfl

private lemma sum_zmodIndicator_apply (𝒮 : Finset (Finset α)) (x : α) :
    (∑ A ∈ 𝒮, zmodIndicator A x) = ((𝒮.filter (x ∈ ·)).card : ZMod 2) := by
  simp only [zmodIndicator_apply, sum_boole]

private lemma sum_zmodIndicator_eq_zero_iff (𝒮 : Finset (Finset α)) :
    (∑ A ∈ 𝒮, zmodIndicator A) = 0 ↔ ∀ x : α, Even (𝒮.filter (x ∈ ·)).card := by
  rw [funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Finset.sum_apply, Pi.zero_apply, sum_zmodIndicator_apply, ZMod.natCast_eq_zero_iff_even]

private lemma zmod_two_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  revert z hz; decide

omit [DecidableEq α] in
private lemma linearIndependent_zmodTwo_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {ℱ : Finset (Finset α)} (v : Finset α → V) :
    LinearIndependent (ZMod 2) (fun A : ↥ℱ ↦ v A.val) ↔
      ∀ 𝒮 ⊆ ℱ, 𝒮.Nonempty → (∑ A ∈ 𝒮, v A) ≠ 0 := by
  classical
  rw [linearIndependent_iff']
  constructor
  · intro hli 𝒮 h𝒮 ⟨B₀, hB₀⟩ hsum
    let c : ↥ℱ → ZMod 2 := fun A ↦ if A.val ∈ 𝒮 then 1 else 0
    let t : Finset ↥ℱ := univ.filter fun A ↦ A.val ∈ 𝒮
    have hsum_t : ∑ A ∈ t, c A • v A.val = 0 := by
      have hinj : ∀ A ∈ t, c A • v A.val = v A.val := fun A hA ↦ by simp [c, (mem_filter.mp hA).2]
      rw [sum_congr rfl hinj]
      have hbi : ∑ A ∈ t, v A.val = ∑ B ∈ 𝒮, v B :=
        sum_bij (fun A _ ↦ A.val) (fun _ hA ↦ (mem_filter.mp hA).2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun B hB ↦ ⟨⟨B, h𝒮 hB⟩, mem_filter.mpr ⟨mem_univ _, hB⟩, rfl⟩) (fun _ _ ↦ rfl)
      rw [hbi, hsum]
    have hc0 := hli t c hsum_t ⟨B₀, h𝒮 hB₀⟩ (mem_filter.mpr ⟨mem_univ _, hB₀⟩)
    simp [c, hB₀] at hc0
  · intro hno t c hsum A hA
    by_contra hcA
    let t' : Finset ↥ℱ := t.filter fun B ↦ c B ≠ 0
    let 𝒮 : Finset (Finset α) := t'.image Subtype.val
    have hsum_t' : ∑ B ∈ t', v B.val = 0 := by
      rw [← hsum]
      calc ∑ B ∈ t', v B.val
          = ∑ B ∈ t', c B • v B.val :=
              sum_congr rfl fun B hB ↦ by
                rw [zmod_two_eq_one_of_ne_zero (mem_filter.mp hB).2, one_smul]
        _ = ∑ B ∈ t, c B • v B.val :=
              sum_subset (filter_subset _ t) fun B hBt hBn ↦ by
                have hcz : c B = 0 := by_contra fun hnz ↦ hBn (mem_filter.mpr ⟨hBt, hnz⟩)
                rw [hcz, zero_smul]
    have hbi : ∑ B ∈ 𝒮, v B = ∑ B ∈ t', v B.val :=
      sum_image fun _ _ _ _ hxy ↦ Subtype.ext hxy
    exact hno 𝒮 (fun B hB ↦ by obtain ⟨C, _, rfl⟩ := mem_image.mp hB; exact C.property)
      ⟨A.val, mem_image_of_mem _ (mem_filter.mpr ⟨hA, hcA⟩)⟩ (hbi.trans hsum_t')

/-- Over `ZMod 2`, the indicator vectors `zmodIndicator A` (`A ∈ ℱ`) of any even-sunflower-free
family of nonempty sets are linearly independent. -/
theorem linearIndependent_zmodIndicator_of_isEvenSunflowerFree {ℱ : Finset (Finset α)}
    (hℱ : IsEvenSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) :
    LinearIndependent (ZMod 2) (fun A : ↥ℱ ↦ zmodIndicator A.val) := by
  rw [linearIndependent_zmodTwo_iff]
  intro ℰ hℰ hℰ_ne hsum
  rw [sum_zmodIndicator_eq_zero_iff] at hsum
  exact hℱ ℰ hℰ ⟨hℰ_ne, fun S hS ↦ hne S (hℰ hS), hsum⟩

/-- **Even-Sunflower Extremal Upper Bound**: any even-sunflower-free family `ℱ` of nonempty subsets
of a finite ground type `α` has cardinality at most `Fintype.card α`. -/
theorem card_le_card_of_isEvenSunflowerFree [Fintype α] {ℱ : Finset (Finset α)}
    (hℱ : IsEvenSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) :
    #ℱ ≤ Fintype.card α := by
  have hli := linearIndependent_zmodIndicator_of_isEvenSunflowerFree hℱ hne
  simpa [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank

/-- Sharpness of the even-sunflower bound: the family of all singletons on `α` consists of nonempty
sets, is even-sunflower-free, and has cardinality `Fintype.card α`. -/
theorem isEvenSunflowerFree_singletons [Fintype α] :
    (∀ A ∈ ((univ : Finset α).image fun x : α ↦ ({x} : Finset α)), A.Nonempty) ∧
      IsEvenSunflowerFree ((univ : Finset α).image fun x : α ↦ ({x} : Finset α)) ∧
      #((univ : Finset α).image fun x : α ↦ ({x} : Finset α)) = Fintype.card α := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨x, _, rfl⟩ := mem_image.mp hA
    exact singleton_nonempty x
  · intro ℰ hℰ hEv
    obtain ⟨A, hA⟩ := hEv.1
    obtain ⟨x, _, rfl⟩ := mem_image.mp (hℰ hA)
    have hfilt : ℰ.filter (x ∈ ·) = {{x}} := by
      rw [eq_singleton_iff_unique_mem]
      refine ⟨mem_filter.mpr ⟨hA, mem_singleton_self x⟩, fun S hS ↦ ?_⟩
      obtain ⟨hS_mem, hxS⟩ := mem_filter.mp hS
      obtain ⟨y, _, rfl⟩ := mem_image.mp (hℰ hS_mem)
      rw [mem_singleton.mp hxS]
    have hev := hEv.2.2 x
    rw [hfilt, card_singleton] at hev
    exact Nat.not_even_one hev
  · rw [card_image_of_injective _ fun x y hxy ↦ singleton_injective hxy, card_univ]

/-- Emptiness-hypothesis sharpness for the even-sunflower bound: allowing `∅` raises the maximum
even-sunflower-free family size on `α` to `Fintype.card α + 1`. -/
theorem isEvenSunflowerFree_insert_empty_singletons [Fintype α] :
    IsEvenSunflowerFree (insert ∅ ((univ : Finset α).image fun x : α ↦ ({x} : Finset α))) ∧
      #(insert (∅ : Finset α) ((univ : Finset α).image fun x : α ↦ ({x} : Finset α))) =
        Fintype.card α + 1 := by
  obtain ⟨hne, hfree, hcard⟩ := isEvenSunflowerFree_singletons (α := α)
  refine ⟨hfree.insert_empty, ?_⟩
  have hnot : (∅ : Finset α) ∉ (univ : Finset α).image fun x : α ↦ ({x} : Finset α) := fun h ↦
    (hne ∅ h).ne_empty rfl
  rw [card_insert_of_notMem hnot, hcard]

end EvenSunflowerExtremal

section ProductAndLowerBound

/-- Disjoint-sum product family `ℬ * 𝒢 = {A.disjSum B | A ∈ ℬ, B ∈ 𝒢}` on `α ⊕ β`. -/
def sumProdFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℬ : Finset (Finset α)) (𝒢 : Finset (Finset β)) : Finset (Finset (α ⊕ β)) :=
  (ℬ ×ˢ 𝒢).image fun p ↦ p.1.disjSum p.2

/-- Definitional unfolding of `Finset.sumProdFamily`. -/
theorem sumProdFamily_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℬ : Finset (Finset α)) (𝒢 : Finset (Finset β)) :
    sumProdFamily ℬ 𝒢 = (ℬ ×ˢ 𝒢).image fun p ↦ p.1.disjSum p.2 := rfl

/-- Membership characterization for `Finset.sumProdFamily`. -/
@[simp, grind =]
theorem mem_sumProdFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℬ : Finset (Finset α)} {𝒢 : Finset (Finset β)} {u : Finset (α ⊕ β)} :
    u ∈ sumProdFamily ℬ 𝒢 ↔ u.toLeft ∈ ℬ ∧ u.toRight ∈ 𝒢 := by
  simp only [sumProdFamily, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨hA, hB⟩, hEq⟩ ↦ hEq ▸ by simp [hA, hB],
    fun ⟨hL, hR⟩ ↦ ⟨u.toLeft, u.toRight, ⟨hL, hR⟩, toLeft_disjSum_toRight⟩⟩

/-- Cardinality of `Finset.sumProdFamily`. -/
@[simp]
theorem card_sumProdFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    (ℬ : Finset (Finset α)) (𝒢 : Finset (Finset β)) :
    #(sumProdFamily ℬ 𝒢) = #ℬ * #𝒢 := by
  rw [sumProdFamily, card_image_of_injective]
  · exact card_product ℬ 𝒢
  · rintro ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h
    simp only [disjSum_inj] at h
    exact Prod.ext h.1 h.2

/-- If every member of `ℬ` is nonempty, then every member of `sumProdFamily ℬ 𝒢` is nonempty. -/
theorem nonempty_of_mem_sumProdFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℬ : Finset (Finset α)} {𝒢 : Finset (Finset β)} (hne : ∀ A ∈ ℬ, A.Nonempty)
    {u : Finset (α ⊕ β)} (hu : u ∈ sumProdFamily ℬ 𝒢) : u.Nonempty := by
  obtain ⟨x, hx⟩ := hne u.toLeft (mem_sumProdFamily.mp hu).1
  exact ⟨Sum.inl x, mem_toLeft.mp hx⟩

private lemma card_filter_inl_eq_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℬ : Finset (Finset α)} {𝒪 : Finset (Finset (α ⊕ β))}
    (h𝒪_left : ∀ u ∈ 𝒪, u.toLeft ∈ ℬ) (x : α) :
    (𝒪.filter (Sum.inl x ∈ ·)).card =
      ∑ A ∈ ℬ.filter (x ∈ ·), (𝒪.filter (fun u ↦ u.toLeft = A)).card := by
  have hpart : (𝒪.filter (Sum.inl x ∈ ·)) =
      (ℬ.filter (x ∈ ·)).biUnion fun A ↦ 𝒪.filter (fun u ↦ u.toLeft = A) := by
    ext u
    simp only [mem_filter, mem_biUnion, ← mem_toLeft]
    exact ⟨fun ⟨hu, hx⟩ ↦ ⟨u.toLeft, ⟨h𝒪_left u hu, hx⟩, hu, rfl⟩,
      fun ⟨A, ⟨_, hxA⟩, hu, hEq⟩ ↦ ⟨hu, hEq ▸ hxA⟩⟩
  rw [hpart, card_biUnion]
  intro A₁ _ A₂ _ hne
  change Disjoint _ _
  rw [disjoint_left]
  intro u hu1 hu2
  exact hne ((mem_filter.mp hu1).2.symm.trans (mem_filter.mp hu2).2)

/-- **Odd-Sunflower Product Closure**: if `ℬ` is an odd-sunflower-free antichain of nonempty
subsets of `α` and `𝒢` is an odd-sunflower-free family of subsets of `β` (possibly containing `∅`),
then `sumProdFamily ℬ 𝒢` is odd-sunflower-free on `α ⊕ β`. -/
theorem isOddSunflowerFree_sumProdFamily {α β : Type*} [DecidableEq α] [DecidableEq β]
    {ℬ : Finset (Finset α)} {𝒢 : Finset (Finset β)}
    (hℬ_free : IsOddSunflowerFree ℬ) (hℬ_anti : IsAntichain (· ⊆ ·) (ℬ : Set (Finset α)))
    (hℬ_ne : ∀ A ∈ ℬ, A.Nonempty) (h𝒢_free : IsOddSunflowerFree 𝒢) :
    IsOddSunflowerFree (sumProdFamily ℬ 𝒢) := by
  intro 𝒪 h𝒪 hOdd
  have h𝒪_left : ∀ u ∈ 𝒪, u.toLeft ∈ ℬ := fun u hu ↦ (mem_sumProdFamily.mp (h𝒪 hu)).1
  have h𝒪_right : ∀ u ∈ 𝒪, u.toRight ∈ 𝒢 := fun u hu ↦ (mem_sumProdFamily.mp (h𝒪 hu)).2
  let ℬ_odd : Finset (Finset α) :=
    ℬ.filter fun A ↦ Odd (𝒪.filter fun u ↦ u.toLeft = A).card
  have hmod : ∀ x : α,
      ((𝒪.filter (Sum.inl x ∈ ·)).card : ZMod 2) = ((ℬ_odd.filter (x ∈ ·)).card : ZMod 2) := by
    intro x
    rw [card_filter_inl_eq_sum h𝒪_left x, Nat.cast_sum]
    have hsplit : ∑ A ∈ ℬ.filter (x ∈ ·), ((𝒪.filter fun u ↦ u.toLeft = A).card : ZMod 2) =
        ∑ A ∈ (ℬ.filter (x ∈ ·)).filter (fun A ↦ Odd (𝒪.filter fun u ↦ u.toLeft = A).card),
          (1 : ZMod 2) := by
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun A _ ↦ ?_
      split_ifs with hA
      · exact hA.natCast_zmod_two
      · rw [Nat.not_odd_iff_even] at hA; exact hA.natCast_zmod_two
    rw [hsplit]
    have hfilt_eq : (ℬ.filter (x ∈ ·)).filter
        (fun A ↦ Odd (𝒪.filter fun u ↦ u.toLeft = A).card) = ℬ_odd.filter (x ∈ ·) := by
      ext A; simp only [mem_filter, ℬ_odd]; tauto
    rw [hfilt_eq, sum_const, nsmul_eq_mul, mul_one]
  have hmem_odd : ∀ {x : α}, 0 < (𝒪.filter (Sum.inl x ∈ ·)).card →
      (ℬ_odd.filter (x ∈ ·)).Nonempty ∧ Odd (ℬ_odd.filter (x ∈ ·)).card := by
    intro x hpos
    have hodd_inl : Odd (𝒪.filter (Sum.inl x ∈ ·)).card :=
      (hOdd.2.2 (Sum.inl x)).resolve_left hpos.ne'
    have hcast : ((ℬ_odd.filter (x ∈ ·)).card : ZMod 2) = 1 :=
      (hmod x).symm.trans hodd_inl.natCast_zmod_two
    have hodd_B : Odd (ℬ_odd.filter (x ∈ ·)).card := ZMod.natCast_eq_one_iff_odd.mp hcast
    exact ⟨card_pos.mp hodd_B.pos, hodd_B⟩
  have hℬ_odd_deg : ∀ x : α,
      (ℬ_odd.filter (x ∈ ·)).card = 0 ∨ Odd (ℬ_odd.filter (x ∈ ·)).card := by
    intro x
    by_cases h0 : (ℬ_odd.filter (x ∈ ·)).card = 0
    · exact Or.inl h0
    · right
      obtain ⟨A, hA⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
      obtain ⟨hA_odd, hxA⟩ := mem_filter.mp hA
      obtain ⟨u, hu⟩ := card_pos.mp (mem_filter.mp hA_odd).2.pos
      obtain ⟨hu𝒪, huL⟩ := mem_filter.mp hu
      exact (hmem_odd (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu𝒪, mem_toLeft.mp (huL ▸ hxA)⟩⟩)).2
  have hℬ_odd_ne : ℬ_odd.Nonempty := by
    obtain ⟨u, hu⟩ := card_pos.mp (by have := hOdd.1; omega : 0 < #𝒪)
    obtain ⟨x, hx⟩ := hℬ_ne u.toLeft (h𝒪_left u hu)
    obtain ⟨A, hA⟩ := (hmem_odd (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, mem_toLeft.mp hx⟩⟩)).1
    exact ⟨A, (mem_filter.mp hA).1⟩
  have hℬ_odd_card_le : #ℬ_odd ≤ 1 := by
    by_contra! hgt
    exact hℬ_free ℬ_odd (filter_subset _ ℬ)
      ⟨hgt, fun A hA ↦ hℬ_ne A (mem_filter.mp hA).1, hℬ_odd_deg⟩
  obtain ⟨A₀, hA₀_eq⟩ := card_eq_one.mp (le_antisymm hℬ_odd_card_le (card_pos.mpr hℬ_odd_ne))
  have hA₀_mem : A₀ ∈ ℬ_odd := hA₀_eq ▸ mem_singleton_self A₀
  have huL_eq : ∀ u ∈ 𝒪, u.toLeft = A₀ := fun u hu ↦ by
    refine hℬ_anti.eq (h𝒪_left u hu) (mem_filter.mp hA₀_mem).1 fun x hx ↦ ?_
    obtain ⟨A, hA⟩ := (hmem_odd (card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, mem_toLeft.mp hx⟩⟩)).1
    obtain ⟨hA_odd, hxA⟩ := mem_filter.mp hA
    rw [hA₀_eq, mem_singleton] at hA_odd
    exact hA_odd ▸ hxA
  have h𝒪_odd : Odd #𝒪 := by
    have hfilt : 𝒪.filter (fun u ↦ u.toLeft = A₀) = 𝒪 := filter_true_of_mem huL_eq
    simpa [hfilt] using (mem_filter.mp hA₀_mem).2
  have h𝒪_three : 3 ≤ #𝒪 := by
    have h2 := hOdd.1
    by_contra! hlt
    have hcard2 : #𝒪 = 2 := by omega
    rw [hcard2] at h𝒪_odd
    exact (by decide : ¬ Odd 2) h𝒪_odd
  let 𝒪_R : Finset (Finset β) := 𝒪.image Finset.toRight
  let 𝒪_R' : Finset (Finset β) := 𝒪_R.erase ∅
  have hinj_R : Set.InjOn Finset.toRight (𝒪 : Set (Finset (α ⊕ β))) := fun u hu v hv hR ↦ by
    rw [← toLeft_disjSum_toRight (u := u), ← toLeft_disjSum_toRight (u := v),
      huL_eq u hu, huL_eq v hv, hR]
  have hcard_R : #𝒪_R = #𝒪 := card_image_of_injOn hinj_R
  have hcard_R' : 2 ≤ #𝒪_R' := by
    have hle : #𝒪_R - 1 ≤ #𝒪_R' := pred_card_le_card_erase
    omega
  refine h𝒢_free 𝒪_R' ((erase_subset _ _).trans ?_) ⟨hcard_R', fun B hB ↦ ?_, fun y ↦ ?_⟩
  · intro B hB; obtain ⟨u, hu, rfl⟩ := mem_image.mp hB; exact h𝒪_right u hu
  · exact ne_empty_iff_nonempty.mp (ne_of_mem_erase hB)
  · have hfilt1 : 𝒪_R'.filter (y ∈ ·) = 𝒪_R.filter (y ∈ ·) := by
      ext B
      simp only [mem_filter, mem_erase, 𝒪_R']
      exact ⟨fun ⟨⟨_, hB⟩, hy⟩ ↦ ⟨hB, hy⟩,
        fun ⟨hB, hy⟩ ↦ ⟨⟨fun he ↦ by subst he; simp at hy, hB⟩, hy⟩⟩
    have hfilt2 : (𝒪_R.filter (y ∈ ·)).card = (𝒪.filter (Sum.inr y ∈ ·)).card := by
      rw [filter_image, card_image_of_injOn]
      · exact congrArg card (filter_congr fun u _ ↦ mem_toRight)
      · exact hinj_R.mono (coe_subset.mpr (filter_subset _ 𝒪))
    rw [hfilt1, hfilt2]
    exact hOdd.2.2 (Sum.inr y)

private lemma isOddSunflower_iff_mod {α : Type*} [DecidableEq α] {𝒪 : Finset (Finset α)} :
    IsOddSunflower 𝒪 ↔ 2 ≤ #𝒪 ∧ (∀ S ∈ 𝒪, S.Nonempty) ∧
      ∀ x : α, (𝒪.filter (x ∈ ·)).card = 0 ∨ (𝒪.filter (x ∈ ·)).card % 2 = 1 := by
  simp_rw [isOddSunflower_iff, Nat.odd_iff]

private def triangleThree : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}}

private lemma triangleThree_props :
    IsOddSunflowerFree triangleThree ∧
      IsAntichain (· ⊆ ·) (triangleThree : Set (Finset (Fin 3))) ∧
      (∀ A ∈ triangleThree, A.Nonempty) ∧
      #triangleThree = 3 := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro 𝒪 h𝒪 hOdd
    have hle3 : #𝒪 ≤ 3 := (card_le_card h𝒪).trans (by decide : #triangleThree ≤ 3)
    rcases (by have := hOdd.1; omega : #𝒪 = 2 ∨ #𝒪 = 3) with h2 | h3
    · obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp h2
      have hinter : ∃ x : Fin 3, x ∈ A ∧ x ∈ B :=
        (by decide : ∀ S ∈ triangleThree, ∀ T ∈ triangleThree, S ≠ T → ∃ x : Fin 3, x ∈ S ∧ x ∈ T)
          A (h𝒪 (mem_insert_self _ _)) B (h𝒪 (mem_insert_of_mem (mem_singleton_self _))) hAB
      obtain ⟨x, hxA, hxB⟩ := hinter
      have hdeg : (({A, B} : Finset (Finset (Fin 3))).filter (x ∈ ·)).card = 2 := by
        rw [filter_true_of_mem (fun S hS ↦ ?_), card_pair hAB]
        rcases mem_insert.mp hS with rfl | hS
        · exact hxA
        · exact (mem_singleton.mp hS) ▸ hxB
      have hmod := (isOddSunflower_iff_mod.mp hOdd).2.2 x
      rw [hdeg] at hmod
      exact absurd hmod (by decide)
    · have hEq : 𝒪 = triangleThree := eq_of_subset_of_card_le h𝒪 (by rw [h3]; decide)
      subst hEq
      exact absurd ((isOddSunflower_iff_mod.mp hOdd).2.2 0) (by decide)
  · intro A hA B hB hAB
    exact (by decide : ∀ S ∈ triangleThree, ∀ T ∈ triangleThree, S ≠ T → ¬ S ⊆ T) A hA B hB hAB

private def witnessBase : (n : ℕ) → Finset (Finset (Fin n))
  | 0 => ∅
  | 1 => {{0}}
  | 2 => {{0}, {0, 1}}
  | m + 3 =>
    let e : Fin 3 ⊕ Fin m ≃ Fin (m + 3) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 3 m))
    (sumProdFamily triangleThree (insert ∅ (witnessBase m))).image (Finset.map e.toEmbedding)

private lemma card_witnessBase_add_three (m : ℕ) (hne : ∀ A ∈ witnessBase m, A.Nonempty) :
    #(witnessBase (m + 3)) = 3 * (#(witnessBase m) + 1) := by
  let e : Fin 3 ⊕ Fin m ≃ Fin (m + 3) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 3 m))
  have hnot : (∅ : Finset (Fin m)) ∉ witnessBase m := fun h ↦ (hne ∅ h).ne_empty rfl
  rw [witnessBase, card_image_of_injective _ (map_injective e.toEmbedding), card_sumProdFamily,
    triangleThree_props.2.2.2, card_insert_of_notMem hnot]

private lemma witnessBase_two_free : IsOddSunflowerFree (witnessBase 2) := by
  intro 𝒪 h𝒪 hOdd
  have hcard : #(witnessBase 2) = 2 := by decide
  have hEq : 𝒪 = witnessBase 2 := eq_of_subset_of_card_le h𝒪 (hcard.le.trans hOdd.1)
  subst hEq
  exact absurd ((isOddSunflower_iff_mod.mp hOdd).2.2 0) (by decide)

private lemma witnessBase_props : ∀ n : ℕ,
    IsOddSunflowerFree (witnessBase n) ∧
      (∀ A ∈ witnessBase n, A.Nonempty) ∧
      (1 ≤ n → 3 ^ (n / 3) ≤ #(witnessBase n))
  | 0 => ⟨isOddSunflowerFree_empty, fun _ h ↦ absurd h (notMem_empty _),
      fun h ↦ absurd h (by decide)⟩
  | 1 => ⟨isOddSunflowerFree_singleton {0}, by decide, fun _ ↦ by decide⟩
  | 2 => ⟨witnessBase_two_free, by decide, fun _ ↦ by decide⟩
  | m + 3 => by
    obtain ⟨ih_free, ih_ne, ih_card⟩ := witnessBase_props m
    obtain ⟨ht_free, ht_anti, ht_ne, _⟩ := triangleThree_props
    let e : Fin 3 ⊕ Fin m ≃ Fin (m + 3) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 3 m))
    have hprod_free :
        IsOddSunflowerFree (sumProdFamily triangleThree (insert ∅ (witnessBase m))) :=
      isOddSunflowerFree_sumProdFamily ht_free ht_anti ht_ne ih_free.insert_empty
    refine ⟨?_, ?_, fun _ ↦ ?_⟩
    · rw [witnessBase]
      exact (isOddSunflowerFree_image_equiv_iff e _).mpr hprod_free
    · rw [witnessBase]
      intro A hA
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hA
      obtain ⟨z, hz⟩ := nonempty_of_mem_sumProdFamily ht_ne hu
      exact ⟨e z, mem_map.mpr ⟨z, hz, rfl⟩⟩
    · rw [card_witnessBase_add_three m ih_ne, Nat.add_div_right m (by decide : 0 < 3), pow_succ']
      by_cases hm : m = 0
      · subst hm; simp
      · exact Nat.mul_le_mul_left 3 ((ih_card (Nat.pos_of_ne_zero hm)).trans (Nat.le_succ _))

/-- **Exponential Lower Bound via Triangle Products**: for every `1 ≤ n`, there exists an
odd-sunflower-free family `ℱ` of nonempty subsets of `Fin n` with `3 ^ (n / 3) ≤ #ℱ`. -/
theorem exists_isOddSunflowerFree_pow_div_three_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ ℱ : Finset (Finset (Fin n)),
      IsOddSunflowerFree ℱ ∧ (∀ A ∈ ℱ, A.Nonempty) ∧ 3 ^ (n / 3) ≤ #ℱ :=
  let ⟨hf, hne, hc⟩ := witnessBase_props n
  ⟨witnessBase n, hf, hne, hc hn⟩

/-- Explicit `6`-set odd-sunflower-free family on `Fin 4` exceeding `1.502 ^ 4`:
`{{0, 1}, {0, 2}, {1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}`. -/
theorem oddSfWitnessFour :
    Nontrivial (Fin 4) ∧
      ∃ ℱ : Finset (Finset (Fin 4)),
        IsOddSunflowerFree ℱ ∧ (∀ A ∈ ℱ, A.Nonempty) ∧
        #ℱ = 6 ∧ ((1502 : ℚ) / 1000) ^ 4 < (#ℱ : ℚ) := by
  obtain ⟨hf, hne, _⟩ := witnessBase_props 4
  have hc1 : #(witnessBase 1) = 1 := by decide
  have hc4 : #(witnessBase 4) = 6 := by
    rw [card_witnessBase_add_three 1 (witnessBase_props 1).2.1, hc1]
  refine ⟨inferInstance, witnessBase 4, hf, hne, hc4, ?_⟩
  rw [hc4]
  norm_num

/-- Exact small-`n` bound (`n = 0`): every odd-sunflower-free family of nonempty subsets of `Fin 0`
is empty (`#ℱ = 0`). -/
theorem card_le_of_isOddSunflowerFree_fin_zero {ℱ : Finset (Finset (Fin 0))}
    (hne : ∀ A ∈ ℱ, A.Nonempty) : #ℱ = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨x, _⟩ := hne A hA
  exact Fin.elim0 x

/-- Exact small-`n` bound (`n = 1`): every odd-sunflower-free family of nonempty subsets of `Fin 1`
has cardinality at most `1`. -/
theorem card_le_of_isOddSunflowerFree_fin_one {ℱ : Finset (Finset (Fin 1))}
    (hne : ∀ A ∈ ℱ, A.Nonempty) : #ℱ ≤ 1 := by
  have hsub : ℱ ⊆ {{0}} := fun A hA ↦ by
    rw [mem_singleton]; ext x; fin_cases x; simpa [Finset.Nonempty] using hne A hA
  exact (card_le_card hsub).trans_eq (card_singleton _)

/-- Exact small-`n` bound (`n = 2`): every odd-sunflower-free family of nonempty subsets of `Fin 2`
has cardinality at most `2`. -/
theorem card_le_of_isOddSunflowerFree_fin_two {ℱ : Finset (Finset (Fin 2))}
    (hℱ : IsOddSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) : #ℱ ≤ 2 := by
  have h2 := (intersecting_of_isOddSunflowerFree hℱ hne).card_le
  rw [Fintype.card_finset, Fintype.card_fin] at h2
  omega

/-- Exact small-`n` bound (`n = 3`): every odd-sunflower-free family of nonempty subsets of `Fin 3`
has cardinality at most `3`. -/
theorem card_le_of_isOddSunflowerFree_fin_three {ℱ : Finset (Finset (Fin 3))}
    (hℱ : IsOddSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) : #ℱ ≤ 3 := by
  have hinter : (ℱ : Set (Finset (Fin 3))).Intersecting :=
    intersecting_of_isOddSunflowerFree hℱ hne
  have hle4 : #ℱ ≤ 4 := by
    have h2 := hinter.card_le
    rw [Fintype.card_finset, Fintype.card_fin] at h2
    omega
  by_contra! hgt
  have h4 : #ℱ = 4 := by omega
  have hcases : (∃ x : Fin 3, {x} ∈ ℱ) ∨ ℱ = {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by
    by_cases hs : ∃ x : Fin 3, {x} ∈ ℱ
    · exact Or.inl hs
    · right
      push Not at hs
      have hsub : ℱ ⊆ {{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := fun A hA ↦ by
        have hneA := hne A hA
        have hc2 : 2 ≤ #A := by
          by_contra! hlt
          have hpos := card_pos.mpr hneA
          obtain ⟨x, rfl⟩ := card_eq_one.mp (by omega : #A = 1)
          exact hs x hA
        fin_cases A <;> simp at hc2 <;> decide
      exact eq_of_subset_of_card_le hsub (by rw [h4]; decide)
  rcases hcases with ⟨x, hx⟩ | rfl
  · have hsub : ℱ ⊆ (univ : Finset (Finset (Fin 3))).filter (x ∈ ·) := fun A hA ↦ by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      obtain ⟨y, hy1, hy2⟩ := Set.Intersecting.exists_mem_finset hinter hx hA
      exact (mem_singleton.mp hy1) ▸ hy2
    have heq : ℱ = (univ : Finset (Finset (Fin 3))).filter (x ∈ ·) :=
      eq_of_subset_of_card_le hsub (by rw [h4]; fin_cases x <;> decide)
    have hodd :
        IsOddSunflower ((univ : Finset (Finset (Fin 3))).filter fun A ↦ x ∈ A ∧ #A ≤ 2) := by
      rw [isOddSunflower_iff_mod]
      fin_cases x <;> decide
    refine hℱ _ ?_ hodd
    rw [heq]
    intro A hA
    rw [mem_filter] at hA ⊢
    exact ⟨mem_univ _, hA.2.1⟩
  · exact hℱ _ Subset.rfl (isOddSunflower_iff_mod.mpr (by decide))

/-- Small-`n` strict comparison with `1.502 ^ n`: for every `n ≤ 3` and every odd-sunflower-free
family `ℱ` of nonempty subsets of `Fin n`, `#ℱ ≤ n` and `(#ℱ : ℚ) < ((1502 : ℚ) / 1000) ^ n`. -/
theorem card_lt_fpp_const_of_isOddSunflowerFree_le_three {n : ℕ} (hn : n ≤ 3)
    {ℱ : Finset (Finset (Fin n))} (hℱ : IsOddSunflowerFree ℱ) (hne : ∀ A ∈ ℱ, A.Nonempty) :
    #ℱ ≤ n ∧ (#ℱ : ℚ) < ((1502 : ℚ) / 1000) ^ n := by
  have hle : #ℱ ≤ n := by
    match n, hn, ℱ, hℱ, hne with
    | 0, _, _, _, hne => exact (card_le_of_isOddSunflowerFree_fin_zero hne).le
    | 1, _, _, _, hne => exact card_le_of_isOddSunflowerFree_fin_one hne
    | 2, _, _, hℱ, hne => exact card_le_of_isOddSunflowerFree_fin_two hℱ hne
    | 3, _, _, hℱ, hne => exact card_le_of_isOddSunflowerFree_fin_three hℱ hne
  refine ⟨hle, ?_⟩
  have hcast : (#ℱ : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hle
  have hlt : (n : ℚ) < ((1502 : ℚ) / 1000) ^ n := by
    interval_cases n <;> norm_num
  exact hcast.trans_lt hlt

end ProductAndLowerBound

end Finset
