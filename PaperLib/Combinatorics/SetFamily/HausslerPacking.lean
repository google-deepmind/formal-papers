module

public import PaperLib.Combinatorics.SetFamily.Trace
public import Mathlib.Analysis.Complex.Exponential

import PaperLib.Combinatorics.SetFamily.Shifting
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Haussler's Packing Lemma and $1$-Inclusion Graph Bounds

This module proves **Haussler's Packing Lemma** (1995) unconditionally under standard Lean axioms
for finite set
families of bounded Vapnik–Chervonenkis dimension, together with its greedy $2s$-diameter
partition corollary:

1. **Hamming separation and $1$-inclusion graphs**: defines `Finset.IsHammingSeparated s 𝒜`
   (strict pairwise Hamming distance $> s$), directed unit-distance pairs
   `Finset.unitDistDirectedPairs 𝒜 = {(A, B) ∈ 𝒜 ×ˢ 𝒜 | A ⊆ B ∧ #(B \ A) = 1}`, and symmetric
   unit-distance pairs `Finset.unitDistPairs 𝒜 = {(A, B) ∈ 𝒜 ×ˢ 𝒜 | #(symmDiff A B) = 1}`.
2. **$1$-inclusion graph edge bound**: proves that single-element down-compression `𝓓 a 𝒜` does
   not decrease `#(unitDistDirectedPairs 𝒜)`, iterates down-compression to a downward-closed family
   to obtain the Haussler–Littlestone–Warmuth bound
   `#(unitDistDirectedPairs 𝒜) ≤ 𝒜.vcDim * #𝒜`, and lifts it via layer-cake decomposition to the
   weighted bound `∑ p ∈ unitDistDirectedPairs 𝒱, min (w p.1) (w p.2) ≤ 𝒱.vcDim * ∑ T ∈ 𝒱, w T`.
3. **Binomial prefix bound**: proves `(∑ i ∈ Iic d, (N.choose i : ℝ)) ≤ (Real.exp 1 * N / d) ^ d`
   for `1 ≤ d ≤ N` via exponential tilting.
4. **Haussler's Packing Lemma**: combines double counting over random $k$-element traces with the
   weighted $1$-inclusion bound and the localized Sauer–Shelah–Perles lemma to establish, for any
   `𝒜 ⊆ X.powerset` with `𝒜.vcDim ≤ d` and pairwise Hamming distance at least `s > 0`,
   `(#𝒜 : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d)`, sharpening to
   `(#𝒜 : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d` whenever
   `s ≤ 2 * Real.exp 1 * #X`.
5. **Greedy $2s$-diameter partition and sharpness**: extracts a maximal $s$-separated packing to
   partition any finite family of subsets of `X` of VC-dimension at most `d` into at most
   `Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d` parts of Hamming diameter at most `2 * s`,
   accompanied by concrete non-vacuity and upper-threshold sharpness witnesses.

## Main declarations

- `Finset.IsHammingSeparated`, `Finset.isHammingSeparated_def`, `Finset.isHammingSeparated_iff`,
  `Finset.isHammingSeparated_empty`, `Finset.isHammingSeparated_singleton`,
  `Finset.IsHammingSeparated.mono`, `Finset.IsHammingSeparated.subset`,
  `Finset.IsHammingSeparated.pairwise_le`: strict pairwise Hamming separation API.
- `Finset.unitDistDirectedPairs`, `Finset.unitDistPairs`,
  `Finset.card_unitDistPairs_eq_two_mul_card_unitDistDirectedPairs`: directed and symmetric
  unit-distance pairs of the $1$-inclusion graph.
- `Finset.card_unitDistDirectedPairs_le_card_compression`,
  `Finset.exists_isLowerSet_card_unitDistDirectedPairs_le`,
  `Finset.card_unitDistDirectedPairs_le_vcDim_mul`,
  `Finset.card_unitDistPairs_le_two_mul_vcDim_mul`,
  `Finset.sum_min_unitDistDirectedPairs_le_vcDim_mul`: unweighted and weighted $1$-inclusion graph
  edge bounds.
- `Finset.sum_Iic_choose_le`: exponential binomial prefix bound for `1 ≤ d ≤ N`.
- `Finset.card_le_max_one_haussler_of_pairwise_le_card_symmDiff`,
  `Finset.card_le_haussler_of_pairwise_le_card_symmDiff`,
  `Finset.IsHammingSeparated.card_le_max_one_haussler`,
  `Finset.IsHammingSeparated.card_le_haussler`: Haussler's Packing Lemma.
- `Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le`,
  `Finset.exists_partition_card_symmDiff_le_max_one_of_vcDim_le`,
  `Finset.exists_partition_card_symmDiff_le_of_vcDim_le`: greedy $s$-packing cover and
  $2s$-diameter partition theorems.
- `Finset.exists_isHammingSeparated_fin_three`,
  `Finset.exists_isHammingSeparated_fin_three_uniform`,
  `Finset.exists_not_isHammingSeparated_fin_three`,
  `Finset.exists_haussler_threshold_sharpness`: non-vacuity and threshold sharpness witnesses.

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Hamming separation and unit-distance pairs -/

section Defs

variable {α : Type*} [DecidableEq α]

/-- A finite set family `𝒜` is strictly `s`-Hamming-separated if every two distinct members
`A, B ∈ 𝒜` satisfy `s < (#(symmDiff A B) : ℝ)`. -/
def IsHammingSeparated (s : ℝ) (𝒜 : Finset (Finset α)) : Prop :=
  (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s < (#(symmDiff A B) : ℝ)

/-- Definitional unfolding of `Finset.IsHammingSeparated`. -/
theorem isHammingSeparated_def (s : ℝ) (𝒜 : Finset (Finset α)) :
    IsHammingSeparated s 𝒜 =
      ((𝒜 : Set (Finset α)).Pairwise fun A B ↦ s < (#(symmDiff A B) : ℝ)) :=
  rfl

/-- Elementwise characterization of `Finset.IsHammingSeparated`. -/
@[simp, grind =]
theorem isHammingSeparated_iff {s : ℝ} {𝒜 : Finset (Finset α)} :
    IsHammingSeparated s 𝒜 ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → s < (#(symmDiff A B) : ℝ) :=
  Iff.rfl

/-- The empty family is `s`-Hamming-separated for every threshold `s`. -/
theorem isHammingSeparated_empty (s : ℝ) : IsHammingSeparated s (∅ : Finset (Finset α)) := by
  simp

/-- Every singleton family `{A}` is `s`-Hamming-separated for every threshold `s`. -/
theorem isHammingSeparated_singleton (s : ℝ) (A : Finset α) :
    IsHammingSeparated s ({A} : Finset (Finset α)) := by
  simp

/-- Decreasing the separation threshold preserves `Finset.IsHammingSeparated`. -/
theorem IsHammingSeparated.mono {s₁ s₂ : ℝ} {𝒜 : Finset (Finset α)} (hs : s₁ ≤ s₂)
    (h𝒜 : IsHammingSeparated s₂ 𝒜) : IsHammingSeparated s₁ 𝒜 :=
  fun _A hA _B hB hne ↦ lt_of_le_of_lt hs (h𝒜 hA hB hne)

/-- Any subfamily of an `s`-Hamming-separated family is `s`-Hamming-separated. -/
theorem IsHammingSeparated.subset {s : ℝ} {𝒜 ℬ : Finset (Finset α)} (hℬ𝒜 : ℬ ⊆ 𝒜)
    (h𝒜 : IsHammingSeparated s 𝒜) : IsHammingSeparated s ℬ :=
  fun _A hA _B hB hne ↦ h𝒜 (hℬ𝒜 hA) (hℬ𝒜 hB) hne

/-- Strict `s`-Hamming separation implies non-strict pairwise Hamming separation by `s`. -/
theorem IsHammingSeparated.pairwise_le {s : ℝ} {𝒜 : Finset (Finset α)}
    (h𝒜 : IsHammingSeparated s 𝒜) :
    (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ) :=
  fun _A hA _B hB hne ↦ le_of_lt (h𝒜 hA hB hne)

/-- Directed unit-distance pairs of the $1$-inclusion graph of `𝒜`: ordered pairs `(A, B) ∈ 𝒜 ×ˢ 𝒜`
with `A ⊆ B` and `#(B \ A) = 1`. -/
def unitDistDirectedPairs (𝒜 : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  {p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⊆ p.2 ∧ #(p.2 \ p.1) = 1}

/-- Definitional unfolding of `Finset.unitDistDirectedPairs`. -/
theorem unitDistDirectedPairs_def (𝒜 : Finset (Finset α)) :
    unitDistDirectedPairs 𝒜 = {p ∈ 𝒜 ×ˢ 𝒜 | p.1 ⊆ p.2 ∧ #(p.2 \ p.1) = 1} :=
  rfl

/-- Membership characterization for `Finset.unitDistDirectedPairs`. -/
@[simp, grind =]
theorem mem_unitDistDirectedPairs {𝒜 : Finset (Finset α)} {p : Finset α × Finset α} :
    p ∈ unitDistDirectedPairs 𝒜 ↔ p.1 ∈ 𝒜 ∧ p.2 ∈ 𝒜 ∧ p.1 ⊆ p.2 ∧ #(p.2 \ p.1) = 1 := by
  simp [unitDistDirectedPairs, and_assoc]

/-- The empty family has no directed unit-distance pairs. -/
@[simp]
theorem unitDistDirectedPairs_empty :
    unitDistDirectedPairs (∅ : Finset (Finset α)) = ∅ := by
  ext p
  simp

/-- Monotonicity of `Finset.unitDistDirectedPairs` under family inclusion. -/
@[gcongr]
theorem unitDistDirectedPairs_mono {𝒜 ℬ : Finset (Finset α)} (h : 𝒜 ⊆ ℬ) :
    unitDistDirectedPairs 𝒜 ⊆ unitDistDirectedPairs ℬ := fun _p hp ↦ by
  rw [mem_unitDistDirectedPairs] at hp ⊢
  exact ⟨h hp.1, h hp.2.1, hp.2.2⟩

/-- Symmetric ordered unit-distance pairs of `𝒜`: ordered pairs `(A, B) ∈ 𝒜 ×ˢ 𝒜` with
`#(symmDiff A B) = 1`. -/
def unitDistPairs (𝒜 : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  {p ∈ 𝒜 ×ˢ 𝒜 | #(symmDiff p.1 p.2) = 1}

/-- Definitional unfolding of `Finset.unitDistPairs`. -/
theorem unitDistPairs_def (𝒜 : Finset (Finset α)) :
    unitDistPairs 𝒜 = {p ∈ 𝒜 ×ˢ 𝒜 | #(symmDiff p.1 p.2) = 1} :=
  rfl

/-- Membership characterization for `Finset.unitDistPairs`. -/
@[simp, grind =]
theorem mem_unitDistPairs {𝒜 : Finset (Finset α)} {p : Finset α × Finset α} :
    p ∈ unitDistPairs 𝒜 ↔ p.1 ∈ 𝒜 ∧ p.2 ∈ 𝒜 ∧ #(symmDiff p.1 p.2) = 1 := by
  simp [unitDistPairs, and_assoc]

/-- Two finite sets have symmetric difference of size `1` iff one is contained in the other with
set difference of size `1`. -/
private lemma card_symmDiff_eq_one_iff {A B : Finset α} :
    #(symmDiff A B) = 1 ↔ (A ⊆ B ∧ #(B \ A) = 1) ∨ (B ⊆ A ∧ #(A \ B) = 1) := by
  have hdisj : Disjoint (A \ B) (B \ A) := disjoint_sdiff_sdiff
  have hcard : #(symmDiff A B) = #(A \ B) + #(B \ A) := by
    rw [symmDiff_def, card_union_of_disjoint hdisj]
  rw [hcard]
  constructor
  · intro h
    by_cases h1 : #(A \ B) = 0
    · exact Or.inl ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h1), by omega⟩
    · have h2 : #(B \ A) = 0 := by omega
      exact Or.inr ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h2), by omega⟩
  · rintro (⟨hAB, hBA⟩ | ⟨hBA, hAB⟩)
    · rw [sdiff_eq_empty_iff_subset.mpr hAB, card_empty, zero_add, hBA]
    · rw [sdiff_eq_empty_iff_subset.mpr hBA, card_empty, add_zero, hAB]

/-- Every undirected unit-distance edge is counted twice in `unitDistPairs` and once in
`unitDistDirectedPairs`. -/
theorem card_unitDistPairs_eq_two_mul_card_unitDistDirectedPairs (𝒜 : Finset (Finset α)) :
    #(unitDistPairs 𝒜) = 2 * #(unitDistDirectedPairs 𝒜) := by
  let rev : Finset (Finset α × Finset α) := (unitDistDirectedPairs 𝒜).image Prod.swap
  have hdisj : Disjoint (unitDistDirectedPairs 𝒜) rev := by
    rw [disjoint_left]
    rintro ⟨A, B⟩ hp hrev
    rw [mem_unitDistDirectedPairs] at hp
    obtain ⟨⟨B', A'⟩, hq, heq⟩ := mem_image.mp hrev
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rw [mem_unitDistDirectedPairs] at hq
    dsimp only at hp hq
    have h1 := card_sdiff_add_card_eq_card hq.2.2.1
    have h2 := card_sdiff_add_card_eq_card hp.2.2.1
    have h3 : #(A' \ B') = 1 := hq.2.2.2
    have h4 : #(B' \ A') = 1 := hp.2.2.2
    omega
  have hunion : unitDistPairs 𝒜 = unitDistDirectedPairs 𝒜 ∪ rev := by
    ext ⟨A, B⟩
    simp only [mem_unitDistPairs, mem_union, mem_unitDistDirectedPairs, rev, mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq, card_symmDiff_eq_one_iff]
    constructor
    · rintro ⟨hA, hB, h | h⟩
      · exact Or.inl ⟨hA, hB, h⟩
      · exact Or.inr ⟨B, A, ⟨hB, hA, h⟩, rfl, rfl⟩
    · rintro (⟨hA, hB, h⟩ | ⟨B', A', ⟨hB', hA', h⟩, rfl, rfl⟩)
      · exact ⟨hA, hB, Or.inl h⟩
      · exact ⟨hA', hB', Or.inr h⟩
  have hcard_rev : #rev = #(unitDistDirectedPairs 𝒜) :=
    card_image_of_injective _ Prod.swap_injective
  rw [hunion, card_union_of_disjoint hdisj, hcard_rev, two_mul]

end Defs

/-! ### 2. $1$-inclusion graph edge bound and weighted extension -/

section OneInclusion

variable {α : Type*} [DecidableEq α]

/-- Single-element down-compression does not decrease the number of directed unit-distance pairs. -/
theorem card_unitDistDirectedPairs_le_card_compression (a : α) (𝒜 : Finset (Finset α)) :
    #(unitDistDirectedPairs 𝒜) ≤ #(unitDistDirectedPairs (𝓓 a 𝒜)) := by
  let φ : Finset α × Finset α → Finset α × Finset α := fun p ↦
    if p ∈ unitDistDirectedPairs (𝓓 a 𝒜) then p else (p.1.erase a, p.2.erase a)
  have hmem_a : ∀ p ∈ unitDistDirectedPairs 𝒜,
      p ∉ unitDistDirectedPairs (𝓓 a 𝒜) → a ∈ p.1 ∧ a ∈ p.2 := by
    rintro ⟨A, B⟩ hp hnot
    rcases mem_unitDistDirectedPairs.mp hp with ⟨hA, hB, hAB, hcard⟩
    by_cases haA : a ∈ A
    · exact ⟨haA, hAB haA⟩
    · refine (hnot (mem_unitDistDirectedPairs.mpr ⟨?_, ?_, hAB, hcard⟩)).elim
      · simpa only [erase_eq_of_notMem haA] using Down.erase_mem_compression (a := a) hA
      · by_cases haB : a ∈ B
        · have hsdiff : B \ A = {a} := (card_eq_one.mp hcard).elim fun x hx ↦
            (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨haB, haA⟩)) ▸ hx
          have herase : B.erase a = A := by
            ext x; simp only [mem_erase]
            exact ⟨fun ⟨hxa, hxB⟩ ↦ by_contra fun hxA ↦
              hxa (mem_singleton.mp (hsdiff ▸ mem_sdiff.mpr ⟨hxB, hxA⟩)),
              fun hxA ↦ ⟨fun h ↦ haA (h ▸ hxA), hAB hxA⟩⟩
          exact Down.mem_compression.mpr (Or.inl ⟨hB, herase ▸ hA⟩)
        · simpa only [erase_eq_of_notMem haB] using Down.erase_mem_compression (a := a) hB
  refine card_le_card_of_injOn φ ?_ ?_
  · intro p hp
    rw [mem_coe] at hp ⊢
    simp only [φ]
    split_ifs with h
    · exact h
    · obtain ⟨ha1, _⟩ := hmem_a p hp h
      rw [mem_unitDistDirectedPairs] at hp ⊢
      have hsdiff : p.2.erase a \ p.1.erase a = p.2 \ p.1 := by
        ext x; simp only [mem_sdiff, mem_erase]
        exact ⟨fun ⟨⟨hxa, hx2⟩, hnot1⟩ ↦ ⟨hx2, fun hx1 ↦ hnot1 ⟨hxa, hx1⟩⟩,
          fun ⟨hx2, hx1⟩ ↦ ⟨⟨fun hxa ↦ hx1 (hxa ▸ ha1), hx2⟩, fun ⟨_, h1⟩ ↦ hx1 h1⟩⟩
      exact ⟨Down.erase_mem_compression hp.1, Down.erase_mem_compression hp.2.1,
        erase_subset_erase a hp.2.2.1, hsdiff ▸ hp.2.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_coe] at hp₁ hp₂
    by_cases h₁ : p₁ ∈ unitDistDirectedPairs (𝓓 a 𝒜) <;>
      by_cases h₂ : p₂ ∈ unitDistDirectedPairs (𝓓 a 𝒜) <;>
      simp only [φ, h₁, h₂, ↓reduceIte] at heq
    · exact heq
    · rw [mem_unitDistDirectedPairs] at hp₁ hp₂
      have he1 : p₂.1.erase a = p₁.1 := (Prod.ext_iff.mp heq).1.symm
      have he2 : p₂.2.erase a = p₁.2 := (Prod.ext_iff.mp heq).2.symm
      exact (h₂ (mem_unitDistDirectedPairs.mpr
        ⟨Down.mem_compression.mpr (Or.inl ⟨hp₂.1, he1 ▸ hp₁.1⟩),
          Down.mem_compression.mpr (Or.inl ⟨hp₂.2.1, he2 ▸ hp₁.2.1⟩), hp₂.2.2⟩)).elim
    · rw [mem_unitDistDirectedPairs] at hp₁ hp₂
      have he1 : p₁.1.erase a = p₂.1 := (Prod.ext_iff.mp heq).1
      have he2 : p₁.2.erase a = p₂.2 := (Prod.ext_iff.mp heq).2
      exact (h₁ (mem_unitDistDirectedPairs.mpr
        ⟨Down.mem_compression.mpr (Or.inl ⟨hp₁.1, he1 ▸ hp₂.1⟩),
          Down.mem_compression.mpr (Or.inl ⟨hp₁.2.1, he2 ▸ hp₂.2.1⟩), hp₁.2.2⟩)).elim
    · obtain ⟨ha1, ha2⟩ := hmem_a p₁ hp₁ h₁
      obtain ⟨hb1, hb2⟩ := hmem_a p₂ hp₂ h₂
      have he1 : p₁.1.erase a = p₂.1.erase a := (Prod.ext_iff.mp heq).1
      have he2 : p₁.2.erase a = p₂.2.erase a := (Prod.ext_iff.mp heq).2
      exact Prod.ext (by rw [← insert_erase ha1, ← insert_erase hb1, he1])
        (by rw [← insert_erase ha2, ← insert_erase hb2, he2])

/-- Iterated down-compression produces a downward-closed family `ℬ` with the same cardinality as
`𝒜`, no larger VC-dimension, and at least as many directed unit-distance pairs. -/
theorem exists_isLowerSet_card_unitDistDirectedPairs_le (𝒜 : Finset (Finset α)) :
    ∃ ℬ : Finset (Finset α), IsLowerSet (ℬ : Set (Finset α)) ∧ #ℬ = #𝒜 ∧
      ℬ.vcDim ≤ 𝒜.vcDim ∧ #(unitDistDirectedPairs 𝒜) ≤ #(unitDistDirectedPairs ℬ) := by
  let w := ∑ A ∈ 𝒜, #A
  have hw : ∑ A ∈ 𝒜, #A = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing 𝒜 with
  | ind w ih =>
    by_cases hlow : IsLowerSet (𝒜 : Set (Finset α))
    · exact ⟨𝒜, hlow, rfl, le_rfl, le_rfl⟩
    · rw [Down.isLowerSet_iff_forall_isCompressed] at hlow
      push Not at hlow
      obtain ⟨a, ha⟩ := hlow
      have hlt : ∑ B ∈ 𝓓 a 𝒜, #B < w := hw ▸ Down.sum_card_compression_lt_of_not_isCompressed ha
      obtain ⟨ℬ, hℬlow, hℬcard, hℬvc, hℬedges⟩ := ih _ hlt (𝓓 a 𝒜) rfl
      exact ⟨ℬ, hℬlow, hℬcard.trans (Down.card_compression a 𝒜),
        hℬvc.trans (vcDim_compress_le a 𝒜),
        (card_unitDistDirectedPairs_le_card_compression a 𝒜).trans hℬedges⟩

/-- **$1$-inclusion graph edge bound (Haussler–Littlestone–Warmuth)**: the number of directed
unit-distance pairs in `𝒜` is at most `𝒜.vcDim * #𝒜`. -/
theorem card_unitDistDirectedPairs_le_vcDim_mul (𝒜 : Finset (Finset α)) :
    #(unitDistDirectedPairs 𝒜) ≤ 𝒜.vcDim * #𝒜 := by
  obtain ⟨ℬ, hℬlow, hℬcard, hℬvc, hℬedges⟩ :=
    exists_isLowerSet_card_unitDistDirectedPairs_le 𝒜
  have hℬbound : #(unitDistDirectedPairs ℬ) ≤ ℬ.vcDim * #ℬ := by
    have hsplit : #(unitDistDirectedPairs ℬ) =
        ∑ B ∈ ℬ, #{A ∈ ℬ | A ⊆ B ∧ #(B \ A) = 1} := by
      rw [← card_sigma]
      refine card_bij (fun p _ ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ by rcases mem_unitDistDirectedPairs.mp hp with ⟨h1, h2, h3⟩; simp [h1, h2, h3])
        (fun _ _ _ _ h ↦ by simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.2 h.1)
        (fun ⟨B, A⟩ h ↦ by
          simp only [mem_sigma, mem_filter] at h
          exact ⟨(A, B), mem_unitDistDirectedPairs.mpr ⟨h.2.1, h.1, h.2.2⟩, rfl⟩)
    rw [hsplit]
    calc
      ∑ B ∈ ℬ, #{A ∈ ℬ | A ⊆ B ∧ #(B \ A) = 1}
          ≤ ∑ B ∈ ℬ, #B := sum_le_sum fun B _ ↦ by
            have hsub : {A ∈ ℬ | A ⊆ B ∧ #(B \ A) = 1} ⊆ B.image (B.erase ·) := fun A hA ↦ by
              rw [mem_filter] at hA
              obtain ⟨x, hx⟩ := card_eq_one.mp hA.2.2
              have hxBA : x ∈ B \ A := hx ▸ mem_singleton_self x
              refine mem_image.mpr ⟨x, (mem_sdiff.mp hxBA).1, ?_⟩
              ext y; simp only [mem_erase]
              exact ⟨fun ⟨hyx, hyB⟩ ↦ by_contra fun hyA ↦
                hyx (mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨hyB, hyA⟩)),
                fun hyA ↦ ⟨fun hyx ↦ (mem_sdiff.mp hxBA).2 (hyx ▸ hyA), hA.2.1 hyA⟩⟩
            exact (card_le_card hsub).trans card_image_le
      _ ≤ ∑ _B ∈ ℬ, ℬ.vcDim :=
            sum_le_sum fun B hB ↦ (mem_shatterer.mp (subset_shatterer hℬlow hB)).card_le_vcDim
      _ = ℬ.vcDim * #ℬ := by rw [sum_const, smul_eq_mul, mul_comm]
  exact hℬedges.trans (hℬbound.trans (hℬcard ▸ Nat.mul_le_mul_right _ hℬvc))

/-- Symmetric $1$-inclusion graph edge bound: `#(unitDistPairs 𝒜) ≤ 2 * 𝒜.vcDim * #𝒜`. -/
theorem card_unitDistPairs_le_two_mul_vcDim_mul (𝒜 : Finset (Finset α)) :
    #(unitDistPairs 𝒜) ≤ 2 * 𝒜.vcDim * #𝒜 := by
  rw [card_unitDistPairs_eq_two_mul_card_unitDistDirectedPairs, mul_assoc]
  exact Nat.mul_le_mul_left 2 (card_unitDistDirectedPairs_le_vcDim_mul 𝒜)

/-- Layer-cake identity on `ℕ`: for `a ≤ M`, `a = ∑ j ∈ Icc 1 M, if j ≤ a then 1 else 0`. -/
private lemma eq_sum_Icc_ite_le {a M : ℕ} (ha : a ≤ M) :
    a = ∑ j ∈ Icc 1 M, if j ≤ a then 1 else 0 := by
  rw [← card_filter]
  have hfilt : {j ∈ Icc 1 M | j ≤ a} = Icc 1 a := by ext j; simp only [mem_filter, mem_Icc]; omega
  rw [hfilt, Nat.card_Icc]; omega

/-- **Weighted $1$-inclusion graph bound**: for any finite set family `𝒱` and weight function
`w : Finset α → ℕ`, the weighted directed unit-distance sum is bounded by
`𝒱.vcDim * ∑ T ∈ 𝒱, w T`. -/
theorem sum_min_unitDistDirectedPairs_le_vcDim_mul (𝒱 : Finset (Finset α)) (w : Finset α → ℕ) :
    ∑ p ∈ unitDistDirectedPairs 𝒱, min (w p.1) (w p.2) ≤ 𝒱.vcDim * ∑ T ∈ 𝒱, w T := by
  let M : ℕ := 𝒱.sup w
  have hwM : ∀ T ∈ 𝒱, w T ≤ M := fun _T hT ↦ le_sup hT
  have hLHS : ∑ p ∈ unitDistDirectedPairs 𝒱, min (w p.1) (w p.2) =
      ∑ j ∈ Icc 1 M, #(unitDistDirectedPairs {T ∈ 𝒱 | j ≤ w T}) := by
    calc
      ∑ p ∈ unitDistDirectedPairs 𝒱, min (w p.1) (w p.2)
          = ∑ p ∈ unitDistDirectedPairs 𝒱, ∑ j ∈ Icc 1 M,
              if j ≤ w p.1 ∧ j ≤ w p.2 then 1 else 0 := sum_congr rfl fun p hp ↦ by
            rw [eq_sum_Icc_ite_le ((min_le_left _ _).trans
              (hwM p.1 (mem_unitDistDirectedPairs.mp hp).1))]
            exact sum_congr rfl fun j _ ↦ by simp [le_min_iff]
      _ = ∑ j ∈ Icc 1 M, ∑ p ∈ unitDistDirectedPairs 𝒱,
            if j ≤ w p.1 ∧ j ≤ w p.2 then 1 else 0 := sum_comm
      _ = ∑ j ∈ Icc 1 M, #(unitDistDirectedPairs {T ∈ 𝒱 | j ≤ w T}) := sum_congr rfl fun j _ ↦ by
            rw [← card_filter]; congr 1; ext p; simp only [mem_filter, mem_unitDistDirectedPairs]
            tauto
  have hRHS : ∑ T ∈ 𝒱, w T = ∑ j ∈ Icc 1 M, #{T ∈ 𝒱 | j ≤ w T} := by
    calc
      ∑ T ∈ 𝒱, w T = ∑ T ∈ 𝒱, ∑ j ∈ Icc 1 M, if j ≤ w T then 1 else 0 :=
        sum_congr rfl fun T hT ↦ eq_sum_Icc_ite_le (hwM T hT)
      _ = ∑ j ∈ Icc 1 M, ∑ T ∈ 𝒱, if j ≤ w T then 1 else 0 := sum_comm
      _ = ∑ j ∈ Icc 1 M, #{T ∈ 𝒱 | j ≤ w T} := sum_congr rfl fun j _ ↦ (card_filter _ _).symm
  rw [hLHS, hRHS, mul_sum]
  exact sum_le_sum fun j _ ↦ (card_unitDistDirectedPairs_le_vcDim_mul _).trans
    (Nat.mul_le_mul_right _ (vcDim_mono (filter_subset _ _)))

end OneInclusion

/-! ### 3. Binomial prefix bound -/

section BinomialPrefix

/-- **Binomial prefix bound**: for natural numbers `1 ≤ d ≤ N`,
`∑ i ∈ Iic d, (N.choose i : ℝ) ≤ (Real.exp 1 * N / d) ^ d`. -/
theorem sum_Iic_choose_le {d N : ℕ} (hd : 1 ≤ d) (hdN : d ≤ N) :
    (∑ i ∈ Iic d, (N.choose i : ℝ)) ≤ (Real.exp 1 * N / d) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (d : ℝ) / (N : ℝ)
  have hx_pos : 0 < x := div_pos hd_pos hN_pos
  have hx_le_one : x ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hdN)
  have h1 : x ^ d * ∑ i ∈ Iic d, (N.choose i : ℝ) ≤ Real.exp 1 ^ d := by
    calc
      x ^ d * ∑ i ∈ Iic d, (N.choose i : ℝ)
          = ∑ i ∈ Iic d, (N.choose i : ℝ) * x ^ d := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ ∑ i ∈ Iic d, (N.choose i : ℝ) * x ^ i := sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hx_pos.le hx_le_one (mem_Iic.mp hi)) (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ range (N + 1), (N.choose i : ℝ) * x ^ i := by
            refine sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun _ _ _ ↦ by positivity
            rw [mem_range]; have := mem_Iic.mp hi; omega
      _ = (x + 1) ^ N := by
            rw [add_pow]; exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
      _ ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) N
      _ = Real.exp ((N : ℝ) * x) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp ((d : ℝ) * 1) := by congr 1; simp only [x]; field_simp
      _ = Real.exp 1 ^ d := by rw [Real.exp_natCast_mul]
  refine ((le_div_iff₀' (pow_pos hx_pos d)).mpr h1).trans_eq ?_
  rw [← div_pow]; congr 1; simp only [x]; field_simp

/-- Elementary bound `((d + 1 : ℝ) / d) ^ d ≤ Real.exp 1` for `1 ≤ d`. -/
private lemma div_succ_pow_le_exp {d : ℕ} (hd : 1 ≤ d) :
    (((d : ℝ) + 1) / (d : ℝ)) ^ d ≤ Real.exp 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 : ((d : ℝ) + 1) / (d : ℝ) = (d : ℝ)⁻¹ + 1 := by field_simp; ring
  calc
    (((d : ℝ) + 1) / (d : ℝ)) ^ d = ((d : ℝ)⁻¹ + 1) ^ d := by rw [h1]
    _ ≤ (Real.exp (d : ℝ)⁻¹) ^ d := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) d
    _ = Real.exp ((d : ℝ) * (d : ℝ)⁻¹) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp 1 := by rw [mul_inv_cancel₀ hd_pos.ne']

end BinomialPrefix

/-! ### 4. Haussler's Packing Lemma -/

section HausslerPacking

variable {α : Type*} [DecidableEq α]

/-- Exact double-counting bijection between pairs `(W, x)` with `W ∈ X.powersetCard k, x ∈ W` and
pairs `(U, x)` with `U ∈ X.powersetCard (k - 1), x ∈ X \ U`. -/
private lemma sum_powersetCard_erase (X : Finset α) {k : ℕ} (hk : 1 ≤ k)
    (f : Finset α → α → ℕ) :
    ∑ W ∈ X.powersetCard k, ∑ x ∈ W, f (W.erase x) x =
      ∑ U ∈ X.powersetCard (k - 1), ∑ x ∈ X \ U, f U x := by
  rw [(sum_sigma (X.powersetCard k) (fun W ↦ W) (fun p ↦ f (p.1.erase p.2) p.2)).symm,
    (sum_sigma (X.powersetCard (k - 1)) (fun U ↦ X \ U) (fun p ↦ f p.1 p.2)).symm]
  refine sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨W, x⟩ hp
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hp ⊢
    exact ⟨⟨(erase_subset x W).trans hp.1.1, by rw [card_erase_of_mem hp.2, hp.1.2]⟩,
      hp.1.1 hp.2, notMem_erase x W⟩
  · rintro ⟨W₁, x₁⟩ hp₁ ⟨W₂, x₂⟩ hp₂ h
    simp only [mem_sigma] at hp₁ hp₂
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    rcases h with ⟨hW, rfl⟩
    exact Sigma.ext (by rw [← insert_erase hp₁.2, ← insert_erase hp₂.2, hW]) HEq.rfl
  · rintro ⟨U, x⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h
    refine ⟨⟨insert x U, x⟩, ?_, by simp [erase_insert h.2.2]⟩
    simp only [mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
    exact ⟨insert_subset_iff.mpr ⟨h.2.1, h.1.1⟩, by
      rw [card_insert_of_notMem h.2.2, h.1.2]; omega⟩

/-- Fiber decomposition of the weighted directed unit-distance sum on `𝒜.trace W` by the
coordinate `x ∈ W` at which the two trace sets differ. -/
private lemma sum_min_unitDistDirectedPairs_trace (𝒜 : Finset (Finset α)) (W : Finset α) :
    ∑ p ∈ unitDistDirectedPairs (𝒜.trace W),
        min #{A ∈ 𝒜 | W ∩ A = p.1} #{A ∈ 𝒜 | W ∩ A = p.2} =
      ∑ x ∈ W, ∑ T ∈ 𝒜.trace (W.erase x),
        min #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} := by
  let wW : Finset α → ℕ := fun T ↦ #{A ∈ 𝒜 | W ∩ A = T}
  have hpart : ∀ x ∈ W,
      ∑ p ∈ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}}, min (wW p.1) (wW p.2) =
        ∑ T ∈ 𝒜.trace (W.erase x),
          min #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} := by
    intro x hxW
    have hfilt_eq : ∀ T ∈ 𝒜.trace (W.erase x),
        wW T = #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} ∧
        wW (insert x T) = #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} := by
      intro T hT
      have hTW : T ⊆ W.erase x := mem_powerset.mp (trace_subset_powerset 𝒜 (W.erase x) hT)
      have hxT : x ∉ T := fun hx ↦ notMem_erase x W (hTW hx)
      constructor <;> dsimp only [wW] <;> congr 1 <;> ext A <;> simp only [mem_filter]
      · refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hU, hxA⟩ ↦ ?_⟩
        · have hxA : x ∉ A := fun hxA ↦ hxT (h ▸ mem_inter.mpr ⟨hxW, hxA⟩)
          refine ⟨by rw [← h]; ext y; simp only [mem_inter, mem_erase]; exact
            ⟨fun ⟨⟨_, hyW⟩, hyA⟩ ↦ ⟨hyW, hyA⟩,
              fun ⟨hyW, hyA⟩ ↦ ⟨⟨fun hyx ↦ hxA (hyx ▸ hyA), hyW⟩, hyA⟩⟩, hxA⟩
        · rw [← insert_erase hxW, insert_inter_of_notMem hxA, hU]
      · refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun ⟨hU, hxA⟩ ↦ ?_⟩
        · have hxA : x ∈ A := (mem_inter.mp (h.symm ▸ mem_insert_self x T)).2
          refine ⟨?_, hxA⟩
          ext y
          have hy_iff := Finset.ext_iff.mp h y
          simp only [mem_inter, mem_erase, mem_insert] at hy_iff ⊢
          exact ⟨fun ⟨⟨hyx, hyW⟩, hyA⟩ ↦ (hy_iff.mp ⟨hyW, hyA⟩).resolve_left hyx, fun hyT ↦
            ⟨⟨fun h' ↦ hxT (h' ▸ hyT), (hy_iff.mpr (Or.inr hyT)).1⟩,
              (hy_iff.mpr (Or.inr hyT)).2⟩⟩
        · rw [← insert_erase hxW, insert_inter_of_mem hxA, hU]
    have hsum_zero :
        ∑ T ∈ {T ∈ 𝒜.trace (W.erase x) | T ∈ 𝒜.trace W ∧ insert x T ∈ 𝒜.trace W},
            min (wW T) (wW (insert x T)) =
          ∑ T ∈ 𝒜.trace (W.erase x), min (wW T) (wW (insert x T)) := by
      refine sum_subset (filter_subset _ _) fun T hT hnot ↦ ?_
      simp only [mem_filter, hT, true_and, not_and_or] at hnot
      rcases hnot with h1 | h2
      · have hw0 : wW T = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun A hA heq ↦
          h1 (mem_trace.mpr ⟨A, hA, heq⟩))
        simp [hw0]
      · have hw0 : wW (insert x T) = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun A hA heq ↦
          h2 (mem_trace.mpr ⟨A, hA, heq⟩))
        simp [hw0]
    have hbij :
        ∑ p ∈ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}}, min (wW p.1) (wW p.2) =
          ∑ T ∈ {T ∈ 𝒜.trace (W.erase x) | T ∈ 𝒜.trace W ∧ insert x T ∈ 𝒜.trace W},
            min (wW T) (wW (insert x T)) := by
      have hsdiff_eq : ∀ {U V : Finset α}, U ⊆ V → V \ U = {x} → V = insert x U := by
        intro U V hUV hsdiff; ext y; simp only [mem_insert]
        exact ⟨fun hy ↦ by_cases Or.inr fun hyU ↦
          Or.inl (mem_singleton.mp (hsdiff ▸ mem_sdiff.mpr ⟨hy, hyU⟩)),
          fun h ↦ h.elim (fun hyx ↦ hyx ▸ (mem_sdiff.mp (hsdiff ▸ mem_singleton_self x)).1)
            (fun hy ↦ hUV hy)⟩
      refine sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
      · rintro ⟨T₁, T₂⟩ hp
        simp only [mem_filter, mem_unitDistDirectedPairs] at hp ⊢
        rcases hp with ⟨⟨hT₁, hT₂, hsub, _⟩, hsdiff⟩
        have hxT₁ : x ∉ T₁ := (mem_sdiff.mp (hsdiff ▸ mem_singleton_self x)).2
        have hT₁_tr : T₁ ∈ 𝒜.trace (W.erase x) := by
          obtain ⟨A, hA, rfl⟩ := mem_trace.mp hT₁
          refine mem_trace.mpr ⟨A, hA, ?_⟩
          ext y; simp only [mem_inter, mem_erase]
          exact ⟨fun ⟨⟨_, hyW⟩, hyA⟩ ↦ ⟨hyW, hyA⟩,
            fun ⟨hyW, hyA⟩ ↦ ⟨⟨fun hyx ↦ hxT₁ (mem_inter.mpr ⟨hyx ▸ hyW, hyx ▸ hyA⟩), hyW⟩, hyA⟩⟩
        exact ⟨hT₁_tr, hT₁, (hsdiff_eq hsub hsdiff) ▸ hT₂⟩
      · rintro ⟨T₁, T₂⟩ hp₁ ⟨T₁', T₂'⟩ hp₂ h
        dsimp only at h
        simp only [mem_filter, mem_unitDistDirectedPairs] at hp₁ hp₂
        exact Prod.ext h (by rw [hsdiff_eq hp₁.1.2.2.1 hp₁.2, hsdiff_eq hp₂.1.2.2.1 hp₂.2, h])
      · intro T hT
        simp only [mem_filter] at hT
        have hxT : x ∉ T := fun hx ↦ notMem_erase x W
          (mem_powerset.mp (trace_subset_powerset 𝒜 (W.erase x) hT.1) hx)
        have hsdiff : insert x T \ T = {x} := by
          ext y; simp only [mem_sdiff, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hyT⟩ ↦ h.resolve_right hyT, fun h ↦ ⟨Or.inl h, h ▸ hxT⟩⟩
        exact ⟨(T, insert x T), mem_filter.mpr ⟨mem_unitDistDirectedPairs.mpr
          ⟨hT.2.1, hT.2.2, subset_insert x T, by rw [hsdiff, card_singleton]⟩, hsdiff⟩, rfl⟩
      · rintro ⟨T₁, T₂⟩ hp
        simp only [mem_filter, mem_unitDistDirectedPairs] at hp
        rw [hsdiff_eq hp.1.2.2.1 hp.2]
    rw [hbij, hsum_zero]
    exact sum_congr rfl fun T hT ↦ by rw [(hfilt_eq T hT).1, (hfilt_eq T hT).2]
  have hbiU : unitDistDirectedPairs (𝒜.trace W) =
      W.biUnion fun x ↦ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}} := by
    ext p; simp only [mem_biUnion, mem_filter]
    refine ⟨fun hp ↦ ?_, fun ⟨_, _, hp, _⟩ ↦ hp⟩
    obtain ⟨x, hx⟩ := card_eq_one.mp (mem_unitDistDirectedPairs.mp hp).2.2.2
    exact ⟨x, mem_powerset.mp (trace_subset_powerset 𝒜 W (mem_unitDistDirectedPairs.mp hp).2.1)
      ((mem_sdiff.mp (hx ▸ mem_singleton_self x)).1), hp, hx⟩
  have hdisj : (W : Set α).PairwiseDisjoint fun x ↦
      {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}} :=
    fun _ _ _ _ hxy ↦ disjoint_left.mpr fun _ hpx hpy ↦
      hxy (singleton_injective ((mem_filter.mp hpx).2.symm.trans (mem_filter.mp hpy).2))
  calc
    ∑ p ∈ unitDistDirectedPairs (𝒜.trace W), min (wW p.1) (wW p.2)
        = ∑ x ∈ W, ∑ p ∈ {p ∈ unitDistDirectedPairs (𝒜.trace W) | p.2 \ p.1 = {x}},
            min (wW p.1) (wW p.2) := by conv_lhs => rw [hbiU]; exact sum_biUnion hdisj
    _ = ∑ x ∈ W, ∑ T ∈ 𝒜.trace (W.erase x),
          min #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | W.erase x ∩ A = T ∧ x ∈ A} :=
        sum_congr rfl hpart

/-- Fiber Hamming-separation lower bound: if every pair of distinct sets in a nonempty family `ℱ`
has symmetric difference contained in `Y` of cardinality at least `s`, then
`s * (#ℱ - 1) ≤ 2 * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A}`. -/
private lemma mul_card_sub_one_le_two_mul_sum_min {ℱ : Finset (Finset α)} {Y : Finset α} {s : ℝ}
    (hℱ : ℱ.Nonempty) (hsub : ∀ A ∈ ℱ, ∀ B ∈ ℱ, symmDiff A B ⊆ Y)
    (hsep : (ℱ : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    s * ((#ℱ : ℝ) - 1) ≤
      2 * (∑ x ∈ Y, (min (#{A ∈ ℱ | x ∉ A} : ℝ) (#{A ∈ ℱ | x ∈ A} : ℝ))) := by
  have hnat_id : ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B) =
      2 * ∑ x ∈ Y, #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} := by
    calc
      ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B)
          = ∑ A ∈ ℱ, ∑ B ∈ ℱ, ∑ x ∈ Y, if x ∈ symmDiff A B then 1 else 0 :=
            sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ by
              rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub A hA B hB)]
      _ = ∑ x ∈ Y, ∑ A ∈ ℱ, ∑ B ∈ ℱ, if x ∈ symmDiff A B then 1 else 0 :=
            (sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm
      _ = ∑ x ∈ Y, (2 * (#{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A})) := sum_congr rfl fun x _ ↦ by
            have hinner : ∀ A ∈ ℱ, (∑ B ∈ ℱ, if x ∈ symmDiff A B then 1 else 0) =
                if x ∈ A then #{B ∈ ℱ | x ∉ B} else #{B ∈ ℱ | x ∈ B} := fun A _ ↦ by
              rw [← card_filter]
              split_ifs with hxA <;> (congr 1; ext B; simp [mem_symmDiff, hxA])
            rw [sum_congr rfl hinner, sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
            ring
      _ = 2 * ∑ x ∈ Y, #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} := by rw [mul_sum]
  have hnat_le : ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B) ≤
      2 * #ℱ * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} := by
    calc
      ∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B)
          = 2 * ∑ x ∈ Y, #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} := hnat_id
      _ ≤ 2 * ∑ x ∈ Y, #ℱ * min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} :=
            Nat.mul_le_mul_left 2 (sum_le_sum fun x _ ↦ by
              have hsum : #{A ∈ ℱ | x ∉ A} + #{A ∈ ℱ | x ∈ A} = #ℱ := by
                rw [add_comm]; exact card_filter_add_card_filter_not (fun A ↦ x ∈ A)
              have hprod : #{A ∈ ℱ | x ∉ A} * #{A ∈ ℱ | x ∈ A} =
                  max #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} *
                    min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} := by
                rcases le_total #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} with h | h
                · rw [max_eq_right h, min_eq_left h, mul_comm]
                · rw [max_eq_left h, min_eq_right h]
              rw [hprod]
              exact Nat.mul_le_mul_right _ (max_le (by omega) (by omega)))
      _ = 2 * #ℱ * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} := by rw [← mul_sum, mul_assoc]
  have hreal_lower : (#ℱ : ℝ) * ((#ℱ : ℝ) - 1) * s ≤
      ∑ A ∈ ℱ, ∑ B ∈ ℱ, (#(symmDiff A B) : ℝ) := by
    calc
      (#ℱ : ℝ) * ((#ℱ : ℝ) - 1) * s = ∑ _A ∈ ℱ, ((#ℱ : ℝ) - 1) * s := by
        rw [sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ A ∈ ℱ, ∑ B ∈ ℱ, (#(symmDiff A B) : ℝ) := sum_le_sum fun A hA ↦ by
        rw [← add_sum_erase _ _ hA]
        simp only [symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero, zero_add]
        calc
          ((#ℱ : ℝ) - 1) * s = ∑ _B ∈ ℱ.erase A, s := by
            rw [sum_const, nsmul_eq_mul, card_erase_of_mem hA,
              Nat.cast_sub (card_pos.mpr ⟨A, hA⟩), Nat.cast_one]
          _ ≤ ∑ B ∈ ℱ.erase A, (#(symmDiff A B) : ℝ) :=
            sum_le_sum fun B hB ↦ hsep hA (mem_of_mem_erase hB) (ne_of_mem_erase hB).symm
  have hcast : ((∑ A ∈ ℱ, ∑ B ∈ ℱ, #(symmDiff A B) : ℕ) : ℝ) ≤
      ((2 * #ℱ * ∑ x ∈ Y, min #{A ∈ ℱ | x ∉ A} #{A ∈ ℱ | x ∈ A} : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat_le
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_min] at hcast
  have hℱ_pos : (0 : ℝ) < #ℱ := Nat.cast_pos.mpr (card_pos.mpr hℱ)
  exact le_of_mul_le_mul_left (by linarith : (#ℱ : ℝ) * (s * ((#ℱ : ℝ) - 1)) ≤
    (#ℱ : ℝ) * (2 * ∑ x ∈ Y, min (#{A ∈ ℱ | x ∉ A} : ℝ) (#{A ∈ ℱ | x ∈ A} : ℝ))) hℱ_pos

/-- Core double-counting inequality in Haussler's proof: for any `1 ≤ k ≤ #X`,
`(s / 2 - ((#X - k + 1 : ℕ) : ℝ) / k * d) * #𝒜 ≤ (s / 2) * ∑ i ∈ Iic d, ((k - 1).choose i : ℝ)`.
-/
private lemma haussler_double_count_ineq {X : Finset α} {𝒜 : Finset (Finset α)} {d k : ℕ} {s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hs : 0 ≤ s)
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ))
    (hk1 : 1 ≤ k) (hkX : k ≤ #X) :
    (s / 2 - (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ)) * (#𝒜 : ℝ) ≤
      (s / 2) * (∑ i ∈ Iic d, ((k - 1).choose i : ℝ)) := by
  let S : ℕ := ∑ W ∈ X.powersetCard k,
    ∑ p ∈ unitDistDirectedPairs (𝒜.trace W),
      min #{A ∈ 𝒜 | W ∩ A = p.1} #{A ∈ 𝒜 | W ∩ A = p.2}
  have hS_upper : S ≤ (#X).choose k * (d * #𝒜) := by
    calc
      S ≤ ∑ W ∈ X.powersetCard k, (𝒜.trace W).vcDim * ∑ T ∈ 𝒜.trace W, #{A ∈ 𝒜 | W ∩ A = T} :=
            sum_le_sum fun W _ ↦ sum_min_unitDistDirectedPairs_le_vcDim_mul (𝒜.trace W)
              (fun T ↦ #{A ∈ 𝒜 | W ∩ A = T})
      _ ≤ ∑ _W ∈ X.powersetCard k, d * #𝒜 := sum_le_sum fun W _ ↦ by
            have hsum_card : ∑ T ∈ 𝒜.trace W, #{A ∈ 𝒜 | W ∩ A = T} = #𝒜 := by
              simpa only [trace_def] using (card_eq_sum_card_image (fun A ↦ W ∩ A) 𝒜).symm
            exact hsum_card ▸ Nat.mul_le_mul_right _ ((vcDim_trace_le 𝒜 W).trans hvc)
      _ = (#X).choose k * (d * #𝒜) := by rw [sum_const, smul_eq_mul, card_powersetCard]
  have hS_eq : S = ∑ U ∈ X.powersetCard (k - 1), ∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
      min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} :=
    (sum_congr rfl fun W _ ↦ sum_min_unitDistDirectedPairs_trace 𝒜 W).trans
      (sum_powersetCard_erase X hk1 (fun U x ↦ ∑ T ∈ 𝒜.trace U,
        min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A}))
  have hS_lower : (((#X).choose (k - 1) : ℕ) : ℝ) *
      (s * ((#𝒜 : ℝ) - ∑ i ∈ Iic d, ((k - 1).choose i : ℝ))) ≤ 2 * (S : ℝ) := by
    have hU : ∀ U ∈ X.powersetCard (k - 1),
        s * ((#𝒜 : ℝ) - ∑ i ∈ Iic d, ((k - 1).choose i : ℝ)) ≤
          2 * ((∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
            min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℕ) : ℝ) := by
      intro U hU
      have hT_bound : ∀ T ∈ 𝒜.trace U,
          s * ((#{A ∈ 𝒜 | U ∩ A = T} : ℝ) - 1) ≤
            2 * (∑ x ∈ X \ U,
              min (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} : ℝ) (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℝ)) := by
        intro T hT
        let ℱ := {A ∈ 𝒜 | U ∩ A = T}
        have hℱne : ℱ.Nonempty := let ⟨A, hA, hUA⟩ := mem_trace.mp hT; ⟨A, mem_filter.mpr ⟨hA, hUA⟩⟩
        have hℱsub : ∀ A ∈ ℱ, ∀ B ∈ ℱ, symmDiff A B ⊆ X \ U := fun A hA B hB y hy ↦ by
          rw [mem_filter] at hA hB; rw [mem_symmDiff] at hy; rw [mem_sdiff]
          refine ⟨hy.elim (fun h ↦ mem_powerset.mp (hsub hA.1) h.1)
            (fun h ↦ mem_powerset.mp (hsub hB.1) h.1), fun hyU ↦ ?_⟩
          have hEq : y ∈ U ∩ A ↔ y ∈ U ∩ B := by rw [hA.2, hB.2]
          simp only [mem_inter, hyU, true_and] at hEq
          rcases hy with ⟨hyA, hyB⟩ | ⟨hyB, hyA⟩
          · exact hyB (hEq.mp hyA)
          · exact hyA (hEq.mpr hyB)
        have hℱsep : (ℱ : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ) :=
          fun _A hA _B hB hne ↦ hsep (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne
        refine (mul_card_sub_one_le_two_mul_sum_min hℱne hℱsub hℱsep).trans_eq ?_
        congr 1; refine sum_congr rfl fun x _ ↦ ?_
        have h1 : {A ∈ ℱ | x ∉ A} = {A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} := by ext A; simp [ℱ, and_assoc]
        have h2 : {A ∈ ℱ | x ∈ A} = {A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} := by ext A; simp [ℱ, and_assoc]
        rw [h1, h2]
      have hsum_card : ∑ T ∈ 𝒜.trace U, (#{A ∈ 𝒜 | U ∩ A = T} : ℝ) = (#𝒜 : ℝ) := by
        have hnat : ∑ T ∈ 𝒜.trace U, #{A ∈ 𝒜 | U ∩ A = T} = #𝒜 := by
          simpa only [trace_def] using (card_eq_sum_card_image (fun A ↦ U ∩ A) 𝒜).symm
        simpa only [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
      have htrace_le : (#(𝒜.trace U) : ℝ) ≤ ∑ i ∈ Iic d, ((k - 1).choose i : ℝ) := by
        have hnat : #(𝒜.trace U) ≤ ∑ i ∈ Iic d, (k - 1).choose i :=
          (mem_powersetCard.mp hU).2 ▸ card_trace_le_sum_of_vcDim_le hvc U
        simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
      calc
        s * ((#𝒜 : ℝ) - ∑ i ∈ Iic d, ((k - 1).choose i : ℝ))
            ≤ s * ((#𝒜 : ℝ) - (#(𝒜.trace U) : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hs
        _ = ∑ T ∈ 𝒜.trace U, s * ((#{A ∈ 𝒜 | U ∩ A = T} : ℝ) - 1) := by
              rw [← mul_sum, sum_sub_distrib, hsum_card, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ T ∈ 𝒜.trace U, 2 * (∑ x ∈ X \ U,
              min (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} : ℝ) (#{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℝ)) :=
              sum_le_sum hT_bound
        _ = 2 * ((∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
              min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℕ) : ℝ) := by
              rw [← mul_sum, sum_comm]; simp only [Nat.cast_sum, Nat.cast_min]
    calc
      (((#X).choose (k - 1) : ℕ) : ℝ) *
          (s * ((#𝒜 : ℝ) - ∑ i ∈ Iic d, ((k - 1).choose i : ℝ)))
          = ∑ _U ∈ X.powersetCard (k - 1),
              s * ((#𝒜 : ℝ) - ∑ i ∈ Iic d, ((k - 1).choose i : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, card_powersetCard]
      _ ≤ ∑ U ∈ X.powersetCard (k - 1),
            2 * ((∑ x ∈ X \ U, ∑ T ∈ 𝒜.trace U,
              min #{A ∈ 𝒜 | U ∩ A = T ∧ x ∉ A} #{A ∈ 𝒜 | U ∩ A = T ∧ x ∈ A} : ℕ) : ℝ) :=
            sum_le_sum hU
      _ = 2 * (S : ℝ) := by rw [← mul_sum, hS_eq]; simp only [Nat.cast_sum]
  have hS_real_upper : (S : ℝ) ≤ ((#X).choose k : ℝ) * ((d : ℝ) * (#𝒜 : ℝ)) := by
    simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hS_upper
  have hcomb : (((#X).choose (k - 1) : ℕ) : ℝ) *
      (s * ((#𝒜 : ℝ) - ∑ i ∈ Iic d, ((k - 1).choose i : ℝ))) ≤
      2 * (((#X).choose k : ℝ) * ((d : ℝ) * (#𝒜 : ℝ))) := hS_lower.trans (by linarith)
  have hchoose_pos : (0 : ℝ) < (((#X).choose (k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : ((#X).choose k : ℝ) / (((#X).choose (k - 1) : ℕ) : ℝ) =
      ((#X - k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hnat : (#X).choose k * k = (#X).choose (k - 1) * (#X - k + 1) := by
      have h2 := Nat.choose_succ_right_eq (#X) (k - 1)
      rwa [show k - 1 + 1 = k by omega, show #X - (k - 1) = #X - k + 1 by omega] at h2
    have hreal := congrArg (Nat.cast (R := ℝ)) hnat
    simp only [Nat.cast_mul] at hreal
    rw [div_eq_div_iff hchoose_pos.ne' hk_pos.ne']
    linarith
  have hdiv : s * ((#𝒜 : ℝ) - ∑ i ∈ Iic d, ((k - 1).choose i : ℝ)) ≤
      2 * ((((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * ((d : ℝ) * (#𝒜 : ℝ))) := by
    have h1 := (le_div_iff₀' hchoose_pos).mpr hcomb
    rw [show 2 * (((#X).choose k : ℝ) * ((d : ℝ) * (#𝒜 : ℝ))) /
        (((#X).choose (k - 1) : ℕ) : ℝ) =
        2 * ((((#X).choose k : ℝ) / (((#X).choose (k - 1) : ℕ) : ℝ)) * ((d : ℝ) * (#𝒜 : ℝ))) by
      ring, hratio] at h1
    exact h1
  linarith

/-- **Haussler's Packing Lemma** (general `max 1` form for all `s > 0`): if `𝒜 ⊆ X.powerset` has
VC-dimension at most `d` and any two distinct sets in `𝒜` have Hamming distance at least `s > 0`,
then `(#𝒜 : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d)`. -/
theorem card_le_max_one_haussler_of_pairwise_le_card_symmDiff
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hs : 0 < s)
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    (#𝒜 : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d) := by
  by_cases hcard1 : #𝒜 ≤ 1
  · exact le_trans (by exact_mod_cast hcard1) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right 1 _)
    have hcard2 : 2 ≤ #𝒜 := by omega
    have htrace_eq : 𝒜.trace X = 𝒜 := by
      ext A; simp only [mem_trace]
      exact ⟨fun ⟨B, hB, h⟩ ↦ by rwa [← h, inter_eq_right.mpr (mem_powerset.mp (hsub hB))],
        fun hA ↦ ⟨A, hA, inter_eq_right.mpr (mem_powerset.mp (hsub hA))⟩⟩
    have hssp : #𝒜 ≤ ∑ i ∈ Iic d, (#X).choose i :=
      htrace_eq ▸ card_trace_le_sum_of_vcDim_le hvc X
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      rw [← card_powersetCardLe_eq_sum_Iic, powersetCardLe_zero, card_singleton] at hssp; omega
    have hsX : s ≤ (#X : ℝ) := by
      obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < #𝒜)
      exact (hsep hA hB hAB).trans (Nat.cast_le.mpr (card_le_card
        (symmDiff_subset_union.trans (union_subset (mem_powerset.mp (hsub hA))
          (mem_powerset.mp (hsub hB))))))
    have hX_pos : (0 : ℝ) < (#X : ℝ) := lt_of_lt_of_le hs hsX
    have hexp_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hbase_ge : (2 : ℝ) ≤ 2 * Real.exp 1 * (#X : ℝ) / s := by
      have h1 : (1 : ℝ) ≤ (#X : ℝ) / s := (one_le_div hs).mpr hsX
      linarith [show 2 * Real.exp 1 * (#X : ℝ) / s = 2 * Real.exp 1 * ((#X : ℝ) / s) by ring,
        show (2 : ℝ) * 1 * 1 ≤ 2 * Real.exp 1 * ((#X : ℝ) / s) by nlinarith]
    have hd1_real : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    by_cases hXd : #X < d
    · have hpow : (#𝒜 : ℝ) ≤ (2 : ℝ) ^ #X := by
        exact_mod_cast (card_le_card hsub).trans_eq (card_powerset X)
      calc
        (#𝒜 : ℝ) ≤ (2 : ℝ) ^ d := hpow.trans (pow_le_pow_right₀ (by norm_num) (le_of_lt hXd))
        _ = 1 * 1 * (2 : ℝ) ^ d := by ring
        _ ≤ Real.exp 1 * ((d : ℝ) + 1) * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d := by gcongr
    · have hdX : d ≤ #X := by omega
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      by_cases hs_small : s ≤ 2 * ((d : ℝ) + 1)
      · calc
          (#𝒜 : ℝ) ≤ ∑ i ∈ Iic d, ((#X).choose i : ℝ) := by
                simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr hssp
          _ ≤ (Real.exp 1 * (#X : ℝ) / (d : ℝ)) ^ d := sum_Iic_choose_le hd1 hdX
          _ = (((d : ℝ) + 1) / (d : ℝ)) ^ d * (Real.exp 1 * (#X : ℝ) / ((d : ℝ) + 1)) ^ d := by
                rw [← mul_pow]; congr 1; field_simp
          _ ≤ Real.exp 1 * 1 * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d := by
                rw [mul_one]
                have hbase : Real.exp 1 * (#X : ℝ) / ((d : ℝ) + 1) ≤
                    2 * Real.exp 1 * (#X : ℝ) / s := by
                  rw [div_le_div_iff₀ (by positivity) hs]
                  nlinarith [show 0 ≤ Real.exp 1 * (#X : ℝ) by positivity]
                exact mul_le_mul (div_succ_pow_le_exp hd1)
                  (pow_le_pow_left₀ (by positivity) hbase d) (by positivity) (by positivity)
          _ ≤ Real.exp 1 * ((d : ℝ) + 1) * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d := by gcongr
      · push Not at hs_small
        set r : ℝ := 2 * ((d : ℝ) + 1) * (#X : ℝ) / s
        set k : ℕ := Nat.ceil r
        have hr_pos : 0 < r := by positivity
        have hr_lt_X : r < (#X : ℝ) := by simp only [r]; rw [div_lt_iff₀ hs]; nlinarith
        have hr_ge : 2 * ((d : ℝ) + 1) ≤ r := by simp only [r]; rw [le_div_iff₀ hs]; nlinarith
        have hkX : k ≤ #X := Nat.ceil_le.mpr hr_lt_X.le
        have hk_ge_r : r ≤ (k : ℝ) := Nat.le_ceil r
        have hk_ge_2d2 : 2 * (d + 1) ≤ k := by
          exact_mod_cast (by push_cast; linarith : ((2 * (d + 1) : ℕ) : ℝ) ≤ (k : ℝ))
        have hk1 : 1 ≤ k := by omega
        have hd_le_ksub : d ≤ k - 1 := by omega
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkm1_lt_r : ((k - 1 : ℕ) : ℝ) < r := by
          have hlt := Nat.ceil_lt_add_one hr_pos.le
          rw [Nat.cast_sub hk1, Nat.cast_one]; linarith
        have hdc := haussler_double_count_ineq hsub hvc hs.le hsep hk1 hkX
        have hcoef : s / (2 * ((d : ℝ) + 1)) ≤
            s / 2 - (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ) := by
          have hnum : ((#X - k + 1 : ℕ) : ℝ) ≤ (#X : ℝ) := by exact_mod_cast (by omega)
          have h1 : (((#X - k + 1 : ℕ) : ℝ) / (k : ℝ)) * (d : ℝ) ≤ ((#X : ℝ) / r) * (d : ℝ) :=
            mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right hnum hk_pos.le).trans
              (div_le_div_of_nonneg_left hX_pos.le hr_pos hk_ge_r)) (Nat.cast_nonneg d)
          have h2 : ((#X : ℝ) / r) * (d : ℝ) = (d : ℝ) / ((d : ℝ) + 1) * (s / 2) := by
            simp only [r]; field_simp
          have h3 : s / 2 - (d : ℝ) / ((d : ℝ) + 1) * (s / 2) = s / (2 * ((d : ℝ) + 1)) := by
            field_simp; ring
          linarith
        have hA_le_phi : (#𝒜 : ℝ) ≤ ((d : ℝ) + 1) * ∑ i ∈ Iic d, ((k - 1).choose i : ℝ) := by
          have h1 := (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans hdc
          have h2 : 0 < s / (2 * ((d : ℝ) + 1)) := by positivity
          have h3 : (s / 2) / (s / (2 * ((d : ℝ) + 1))) = (d : ℝ) + 1 := by field_simp
          refine ((le_div_iff₀' h2).mpr h1).trans_eq ?_
          rw [show (s / 2) * (∑ i ∈ Iic d, ((k - 1).choose i : ℝ)) / (s / (2 * ((d : ℝ) + 1))) =
            (s / 2) / (s / (2 * ((d : ℝ) + 1))) * ∑ i ∈ Iic d, ((k - 1).choose i : ℝ) by ring, h3]
        have hphi_le : (∑ i ∈ Iic d, ((k - 1).choose i : ℝ)) ≤
            Real.exp 1 * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d := by
          calc
            (∑ i ∈ Iic d, ((k - 1).choose i : ℝ))
                ≤ (Real.exp 1 * ((k - 1 : ℕ) : ℝ) / (d : ℝ)) ^ d :=
                  sum_Iic_choose_le hd1 hd_le_ksub
            _ ≤ (Real.exp 1 * r / (d : ℝ)) ^ d := pow_le_pow_left₀ (by positivity)
                  (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hkm1_lt_r.le (by positivity)) hd_pos.le) d
            _ = (((d : ℝ) + 1) / (d : ℝ)) ^ d * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d := by
                  rw [← mul_pow]; congr 1; simp only [r]; field_simp
            _ ≤ Real.exp 1 * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d :=
                  mul_le_mul_of_nonneg_right (div_succ_pow_le_exp hd1) (by positivity)
        calc
          (#𝒜 : ℝ) ≤ ((d : ℝ) + 1) * ∑ i ∈ Iic d, ((k - 1).choose i : ℝ) := hA_le_phi
          _ ≤ ((d : ℝ) + 1) * (Real.exp 1 * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d) :=
                mul_le_mul_of_nonneg_left hphi_le (by positivity)
          _ = Real.exp 1 * ((d : ℝ) + 1) * (2 * Real.exp 1 * (#X : ℝ) / s) ^ d := by ring

/-- **Haussler's Packing Lemma** (standard threshold form): whenever `0 < s ≤ 2 * Real.exp 1 * #X`,
the `max 1` wrapper simplifies away and
`(#𝒜 : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d`. -/
theorem card_le_haussler_of_pairwise_le_card_symmDiff
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {s : ℝ}
    (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hs : 0 < s)
    (hsX : s ≤ 2 * Real.exp 1 * #X)
    (hsep : (𝒜 : Set (Finset α)).Pairwise fun A B ↦ s ≤ (#(symmDiff A B) : ℝ)) :
    (#𝒜 : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d := by
  have h1 : (1 : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d := by
    have hbase : (1 : ℝ) ≤ 2 * Real.exp 1 * #X / s := (one_le_div hs).mpr hsX
    have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      (1 : ℝ) = 1 * 1 * 1 ^ d := by ring
      _ ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d := by gcongr
  exact (card_le_max_one_haussler_of_pairwise_le_card_symmDiff hsub hvc hs hsep).trans
    (max_le h1 le_rfl)

/-- **Haussler's Packing Lemma** for strictly `s`-Hamming-separated families (general `max 1`
form for all `s > 0`). -/
theorem IsHammingSeparated.card_le_max_one_haussler
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {s : ℝ}
    (hsep : IsHammingSeparated s 𝒜) (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d) (hs : 0 < s) :
    (#𝒜 : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d) :=
  card_le_max_one_haussler_of_pairwise_le_card_symmDiff hsub hvc hs hsep.pairwise_le

/-- **Haussler's Packing Lemma** for strictly `s`-Hamming-separated families under
`0 < s ≤ 2 * Real.exp 1 * #X`. -/
theorem IsHammingSeparated.card_le_haussler
    {X : Finset α} {𝒜 : Finset (Finset α)} {d : ℕ} {s : ℝ}
    (hsep : IsHammingSeparated s 𝒜) (hsub : 𝒜 ⊆ X.powerset) (hvc : 𝒜.vcDim ≤ d)
    (hs : 0 < s) (hsX : s ≤ 2 * Real.exp 1 * #X) :
    (#𝒜 : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d :=
  card_le_haussler_of_pairwise_le_card_symmDiff hsub hvc hs hsX hsep.pairwise_le

end HausslerPacking

/-! ### 5. Greedy $2s$-diameter partition theorem -/

section GreedyPartition

variable {α : Type*} [DecidableEq α]

/-- Triangle inequality for Hamming distance on `Finset α`. -/
private lemma card_symmDiff_triangle (A B C : Finset α) :
    #(symmDiff A C) ≤ #(symmDiff A B) + #(symmDiff B C) := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := fun x hx ↦ by
    simp only [mem_symmDiff, mem_union] at hx ⊢; by_cases hxB : x ∈ B <;> tauto
  exact (card_le_card hsub).trans (card_union_le _ _)

/-- **Maximal $s$-packing cover**: for any finite set family `𝒜` and `0 < s`, there exists a
strictly `s`-Hamming-separated subfamily `ℳ ⊆ 𝒜` whose closed `s`-Hamming balls cover `𝒜`. -/
theorem exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le
    (𝒜 : Finset (Finset α)) {s : ℝ} (hs : 0 < s) :
    ∃ ℳ ⊆ 𝒜, IsHammingSeparated s ℳ ∧ ∀ A ∈ 𝒜, ∃ M ∈ ℳ, (#(symmDiff A M) : ℝ) ≤ s := by
  classical
  let 𝒮 : Finset (Finset (Finset α)) := {ℳ ∈ 𝒜.powerset | IsHammingSeparated s ℳ}
  have h𝒮ne : 𝒮.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset 𝒜, isHammingSeparated_empty s⟩⟩
  obtain ⟨ℳ, hℳ𝒮, hℳmax⟩ := exists_max_image 𝒮 card h𝒮ne
  rw [mem_filter, mem_powerset] at hℳ𝒮
  refine ⟨ℳ, hℳ𝒮.1, hℳ𝒮.2, fun A hA ↦ ?_⟩
  by_cases hAℳ : A ∈ ℳ
  · refine ⟨A, hAℳ, ?_⟩
    simp only [symmDiff_self, bot_eq_empty, card_empty, Nat.cast_zero]; exact hs.le
  · by_contra hno; push Not at hno
    have hins_sep : IsHammingSeparated s (insert A ℳ) := by
      rw [isHammingSeparated_iff]
      intro U hU V hV hUV
      rw [mem_insert] at hU hV
      rcases hU with rfl | hU <;> rcases hV with rfl | hV
      · exact (hUV rfl).elim
      · exact hno V hV
      · rw [symmDiff_comm]; exact hno U hU
      · exact hℳ𝒮.2 hU hV hUV
    have hle := hℳmax (insert A ℳ)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hA hℳ𝒮.1), hins_sep⟩)
    rw [card_insert_of_notMem hAℳ] at hle; omega

/-- **Greedy $2s$-diameter partition theorem** (general `max 1` form for all `s > 0`): any finite
indexed family `N : V → Finset α` of subsets of `X` whose image has VC-dimension at most `d`
admits a partition of `V` into `m ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d)`
parts such that any two elements in the same part satisfy `#(symmDiff (N u) (N v)) ≤ 2 * s`. -/
theorem exists_partition_card_symmDiff_le_max_one_of_vcDim_le
    {V : Type*} [Fintype V] {X : Finset α} {N : V → Finset α} {d : ℕ} {s : ℝ}
    (hsub : ∀ v, N v ⊆ X) (hvc : (univ.image N).vcDim ≤ d) (hs : 0 < s) :
    ∃ (m : ℕ) (part : V → Fin m),
      (m : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d) ∧
      ∀ u v, part u = part v → (#(symmDiff (N u) (N v)) : ℝ) ≤ 2 * s := by
  classical
  let 𝒜 : Finset (Finset α) := univ.image N
  have h𝒜sub : 𝒜 ⊆ X.powerset := fun A hA ↦ by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hA; exact mem_powerset.mpr (hsub v)
  obtain ⟨ℳ, hℳ𝒜, hℳsep, hℳcov⟩ :=
    exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le 𝒜 hs
  have hℳcard : (#ℳ : ℝ) ≤ max 1 (Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d) :=
    hℳsep.card_le_max_one_haussler (hℳ𝒜.trans h𝒜sub) ((vcDim_mono hℳ𝒜).trans hvc) hs
  have hcenter : ∀ v : V, ∃ M ∈ ℳ, (#(symmDiff (N v) M) : ℝ) ≤ s := fun v ↦
    hℳcov (N v) (mem_image.mpr ⟨v, mem_univ v, rfl⟩)
  let c : V → ℳ := fun v ↦ ⟨Classical.choose (hcenter v), (Classical.choose_spec (hcenter v)).1⟩
  let e : ℳ ≃ Fin #ℳ := ℳ.equivFin
  refine ⟨#ℳ, fun v ↦ e (c v), hℳcard, fun u v huv ↦ ?_⟩
  have hc_eq : (c u : Finset α) = (c v : Finset α) := congrArg Subtype.val (e.injective huv)
  have hu : (#(symmDiff (N u) (c u : Finset α)) : ℝ) ≤ s := (Classical.choose_spec (hcenter u)).2
  have hv : (#(symmDiff (N v) (c v : Finset α)) : ℝ) ≤ s := (Classical.choose_spec (hcenter v)).2
  have htri : (#(symmDiff (N u) (N v)) : ℝ) ≤
      (#(symmDiff (N u) (c u : Finset α)) : ℝ) + (#(symmDiff (c u : Finset α) (N v)) : ℝ) := by
    exact_mod_cast card_symmDiff_triangle (N u) (c u : Finset α) (N v)
  rw [hc_eq] at hu htri; rw [symmDiff_comm (c v : Finset α) (N v)] at htri; linarith

/-- **Greedy $2s$-diameter partition theorem** (standard threshold form): whenever
`0 < s ≤ 2 * Real.exp 1 * #X`, any finite indexed family `N : V → Finset α` of subsets of `X`
whose image has VC-dimension at most `d` admits a partition of `V` into
`m ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d` parts of Hamming diameter at most
`2 * s`. -/
theorem exists_partition_card_symmDiff_le_of_vcDim_le
    {V : Type*} [Fintype V] {X : Finset α} {N : V → Finset α} {d : ℕ} {s : ℝ}
    (hsub : ∀ v, N v ⊆ X) (hvc : (univ.image N).vcDim ≤ d)
    (hs : 0 < s) (hsX : s ≤ 2 * Real.exp 1 * #X) :
    ∃ (m : ℕ) (part : V → Fin m),
      (m : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d ∧
      ∀ u v, part u = part v → (#(symmDiff (N u) (N v)) : ℝ) ≤ 2 * s := by
  obtain ⟨m, part, hm, hdiam⟩ := exists_partition_card_symmDiff_le_max_one_of_vcDim_le hsub hvc hs
  have h1 : (1 : ℝ) ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d := by
    have hbase : (1 : ℝ) ≤ 2 * Real.exp 1 * #X / s := (one_le_div hs).mpr hsX
    have hexp : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    calc
      (1 : ℝ) = 1 * 1 * 1 ^ d := by ring
      _ ≤ Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d := by gcongr
  exact ⟨m, part, hm.trans (max_le h1 le_rfl), hdiam⟩

end GreedyPartition

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete positive non-vacuity witness on `Fin 3`: the 4-set even-weight code
`{∅, {0, 1}, {0, 2}, {1, 2}}` is strictly `1`-Hamming-separated with cardinality `4` and exact
VC-dimension `2`. -/
theorem exists_isHammingSeparated_fin_three :
    ∃ 𝒜 : Finset (Finset (Fin 3)),
      IsHammingSeparated 1 𝒜 ∧ #𝒜 = 4 ∧ 𝒜.vcDim = 2 := by
  let 𝒜 : Finset (Finset (Fin 3)) := {∅, {0, 1}, {0, 2}, {1, 2}}
  refine ⟨𝒜, ?_, by decide, ?_⟩
  · rw [isHammingSeparated_iff]
    intro A hA B hB hne
    have hnat : 1 < #(symmDiff A B) := by
      revert A B hA hB hne
      decide
    exact_mod_cast hnat
  · apply le_antisymm
    · obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim (⟨∅, by simp [𝒜]⟩ : 𝒜.Nonempty)
      have hpow : 2 ^ 𝒜.vcDim ≤ 4 := by
        have htr := shatters_iff_card_trace_eq.mp hS
        have hle := card_trace_le_card 𝒜 S
        have h4 : #𝒜 = 4 := by decide
        rw [hScard] at htr
        omega
      by_contra hgt
      push Not at hgt
      have h8 : 2 ^ 3 ≤ 2 ^ 𝒜.vcDim := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    · have hshat : 𝒜.Shatters ({0, 1} : Finset (Fin 3)) := by rw [shatters_iff]; decide
      have hcard : #({0, 1} : Finset (Fin 3)) = 2 := by decide
      exact hcard ▸ hshat.card_le_vcDim

/-- Concrete uniform 3-set witness on `Fin 3`: `{{0, 1}, {0, 2}, {1, 2}}` is strictly
`1`-Hamming-separated with cardinality `3` and VC-dimension `1`. -/
theorem exists_isHammingSeparated_fin_three_uniform :
    ∃ 𝒜 : Finset (Finset (Fin 3)),
      IsHammingSeparated 1 𝒜 ∧ #𝒜 = 3 ∧ 𝒜.vcDim = 1 := by
  let 𝒜 : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
  refine ⟨𝒜, ?_, by decide, ?_⟩
  · rw [isHammingSeparated_iff]
    intro A hA B hB hne
    have hnat : 1 < #(symmDiff A B) := by revert A B hA hB hne; decide
    exact_mod_cast hnat
  · apply le_antisymm
    · obtain ⟨S, hScard, hS⟩ := exists_shatters_card_eq_vcDim (⟨{0, 1}, by simp [𝒜]⟩ : 𝒜.Nonempty)
      have hpow : 2 ^ 𝒜.vcDim ≤ 3 := by
        have htr := shatters_iff_card_trace_eq.mp hS
        have hle := card_trace_le_card 𝒜 S
        have h3 : #𝒜 = 3 := by decide
        rw [hScard] at htr
        omega
      by_contra hgt
      push Not at hgt
      have h4 : 2 ^ 2 ≤ 2 ^ 𝒜.vcDim := Nat.pow_le_pow_right (by norm_num) hgt
      omega
    · have hshat : 𝒜.Shatters ({0} : Finset (Fin 3)) := by rw [shatters_iff]; decide
      have hcard : #({0} : Finset (Fin 3)) = 1 := by decide
      exact hcard ▸ hshat.card_le_vcDim

/-- Concrete negative witness on `Fin 3`: `{{0}, {0, 1}}` is not strictly `1`-Hamming-separated. -/
theorem exists_not_isHammingSeparated_fin_three :
    ∃ 𝒜 : Finset (Finset (Fin 3)), 𝒜.Nonempty ∧ ¬ IsHammingSeparated 1 𝒜 := by
  refine ⟨{{0}, {0, 1}}, by simp, fun h ↦ ?_⟩
  have h1 := isHammingSeparated_iff.mp h ({0} : Finset (Fin 3)) (by simp)
    ({0, 1} : Finset (Fin 3)) (by simp) (by decide)
  have hcard : #(symmDiff ({0} : Finset (Fin 3)) {0, 1}) = 1 := by decide
  rw [hcard, Nat.cast_one] at h1
  exact lt_irrefl _ h1

/-- Sharpness witness showing that the upper-threshold hypothesis `s ≤ 2 * Real.exp 1 * #X` (or
equivalently the `max 1` guard) cannot be omitted in Haussler's Packing Lemma: for `X = {0}` in
`Fin 2`, `𝒜 = {∅}`, `d = 1`, and `s = 100`, all remaining hypotheses hold while
`Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d < (#𝒜 : ℝ)`. -/
theorem exists_haussler_threshold_sharpness :
    ∃ (X : Finset (Fin 2)) (𝒜 : Finset (Finset (Fin 2))) (d : ℕ) (s : ℝ),
      𝒜 ⊆ X.powerset ∧ 𝒜.vcDim ≤ d ∧ 0 < s ∧ IsHammingSeparated s 𝒜 ∧
      Real.exp 1 * (d + 1) * (2 * Real.exp 1 * #X / s) ^ d < (#𝒜 : ℝ) := by
  refine ⟨{0}, {∅}, 1, 100, ?_, ?_, by norm_num, isHammingSeparated_singleton 100 ∅, ?_⟩
  · intro A hA
    simp only [mem_singleton] at hA
    exact hA ▸ empty_mem_powerset _
  · simp
  · simp only [card_singleton, Nat.cast_one, pow_one]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith

end Witnesses

end Finset
