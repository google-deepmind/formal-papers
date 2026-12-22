module

public import PaperLib.Combinatorics.SetFamily.Snevily
public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Snevily's $L$-Intersecting Set Family Conjecture

This module bridges Snevily's open conjecture `Finset.SnevilyIntersectingConjecture` to the
canonical formulation `Finset.SnevilyConjecture` in `PaperLib.Combinatorics.SetFamily.Snevily`,
providing equivalent reformulations, universe-polymorphic transfer, Snevily's initial-segment
bound `Finset.card_le_choose_of_isIntersectingOf_range` factored onto
`Finset.snevilyConjectureAt_range`, and explicit sharpness and hypothesis-necessity witnesses.

## Main declarations

- `Finset.SnevilyIntersectingConjecture`: Snevily's 1995 conjecture that any $L$-intersecting
  family $\mathcal{A}$ of subsets of $\mathrm{Fin}(n)$ with sizes in $K \subseteq \mathbb{N}_{>0}$
  satisfying $\max L < \min K$ has cardinality $|\mathcal{A}| \le \binom{n}{|L|}$.
- `Finset.snevilyIntersectingConjecture_def`, `Finset.snevilyIntersectingConjecture_iff`:
  definitional and logical-equivalence unfoldings.
- `Finset.snevilyIntersectingConjecture_iff_forall_lt`: equivalence with the quantifier-simplified
  formulation requiring $l < #A$ for all $l \in L$ and $A \in \mathcal{A}$.
- `Finset.snevilyIntersectingConjecture_iff_snevilyConjecture`: equivalence with
  `Finset.SnevilyConjecture`.
- `Finset.SnevilyIntersectingConjecture.card_le_choose`: universe-polymorphic specialization of
  `Finset.SnevilyIntersectingConjecture` to an arbitrary finite ground type $\alpha$.
- `Finset.card_le_choose_of_isIntersectingOf_range`: Snevily's unconditional theorem establishing
  the bound $|\mathcal{A}| \le \binom{|\alpha|}{s}$ when $L = \{0, 1, \dots, s - 1\}$ and every
  member of $\mathcal{A}$ has cardinality at least $s$.
- `Finset.exists_snevily_range_attained`, `Finset.exists_snevily_range_attained_fin_four`,
  `Finset.exists_snevily_lt_counterexample_fin_three`: general and concrete attainment and
  hypothesis-necessity witnesses.

## References

- H. S. Snevily, "A Generalization of the Ray-Chaudhuri-Wilson Theorem", *Journal of Combinatorial
  Designs* **3** (1995), 349--352.
- H. S. Snevily, "A Sharp Bound for the Number of Sets that Pairwise Intersect at k Positive
  Values", *Combinatorica* **23** (2003), 527--533.
* Jiuqiang Liu, Guihai Yu, Lihua Feng, Yongjiang Wu, *Snevily's Conjecture about
  $\mathcal{L}$-intersecting Families on Set Systems and its Analogue on Vector Spaces*,
  arXiv:2403.04139 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

section Conjecture

/-- **Snevily's $L$-Intersecting Conjecture** (Snevily 1995): for every natural number `n`, every
nonempty finite set `L : Finset ℕ` of nonnegative integers, every nonempty finite set
`K : Finset ℕ` of positive integers satisfying `L.max' hL < K.min' hK`, and every
`L`-intersecting family `𝒜 : Finset (Finset (Fin n))` whose members all have cardinalities in `K`,
`#𝒜 ≤ n.choose #L`. -/
def SnevilyIntersectingConjecture : Prop :=
  ∀ (n : ℕ) (L K : Finset ℕ) (hL : L.Nonempty) (hK : K.Nonempty),
    (∀ k ∈ K, 0 < k) → L.max' hL < K.min' hK →
    ∀ (𝒜 : Finset (Finset (Fin n))),
      Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
      (∀ A ∈ 𝒜, #A ∈ K) →
      #𝒜 ≤ n.choose #L

/-- Definitional unfolding of `Finset.SnevilyIntersectingConjecture`. -/
theorem snevilyIntersectingConjecture_def :
    SnevilyIntersectingConjecture =
      (∀ (n : ℕ) (L K : Finset ℕ) (hL : L.Nonempty) (hK : K.Nonempty),
        (∀ k ∈ K, 0 < k) → L.max' hL < K.min' hK →
        ∀ (𝒜 : Finset (Finset (Fin n))),
          Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
          (∀ A ∈ 𝒜, #A ∈ K) →
          #𝒜 ≤ n.choose #L) := by rfl

/-- Logical equivalence unfolding `Finset.SnevilyIntersectingConjecture`. -/
theorem snevilyIntersectingConjecture_iff :
    SnevilyIntersectingConjecture ↔
      ∀ (n : ℕ) (L K : Finset ℕ) (hL : L.Nonempty) (hK : K.Nonempty),
        (∀ k ∈ K, 0 < k) → L.max' hL < K.min' hK →
        ∀ (𝒜 : Finset (Finset (Fin n))),
          Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
          (∀ A ∈ 𝒜, #A ∈ K) →
          #𝒜 ≤ n.choose #L := by rfl

/-- `Finset.SnevilyIntersectingConjecture` is equivalent to the bound `#𝒜 ≤ n.choose #L` for all
`L : Finset ℕ` (including `L = ∅`) and all `L`-intersecting families `𝒜` on `Fin n` satisfying
`∀ l ∈ L, ∀ A ∈ 𝒜, l < #A`. -/
theorem snevilyIntersectingConjecture_iff_forall_lt :
    SnevilyIntersectingConjecture ↔
      ∀ (n : ℕ) (L : Finset ℕ) (𝒜 : Finset (Finset (Fin n))),
        Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin n))) →
        (∀ l ∈ L, ∀ A ∈ 𝒜, l < #A) →
        #𝒜 ≤ n.choose #L := by
  refine ⟨fun hconj n L 𝒜 h𝒜 hlt ↦ ?_, fun hlt n L K hL hK _ hmax 𝒜 h𝒜 hAK ↦ ?_⟩
  · rcases 𝒜.eq_empty_or_nonempty with rfl | h𝒜ne
    · simp
    rcases L.eq_empty_or_nonempty with rfl | hLne
    · rw [card_empty, Nat.choose_zero_right, card_le_one]
      intro A hA B hB
      by_contra hne
      have hfalse : #(A ∩ B) ∈ (∅ : Finset ℕ) := mem_coe.mp (h𝒜 hA hB hne)
      simp at hfalse
    · let K : Finset ℕ := 𝒜.image card
      have hKne : K.Nonempty := h𝒜ne.image card
      have hKpos : ∀ k ∈ K, 0 < k := by
        intro k hk
        rcases mem_image.mp hk with ⟨A, hA, rfl⟩
        rcases hLne with ⟨l, hl⟩
        exact (Nat.zero_le l).trans_lt (hlt l hl A hA)
      have hmax : L.max' hLne < K.min' hKne := by
        rw [max'_lt_iff]
        intro l hl
        rw [lt_min'_iff]
        intro k hk
        rcases mem_image.mp hk with ⟨A, hA, rfl⟩
        exact hlt l hl A hA
      exact hconj n L K hLne hKne hKpos hmax 𝒜 h𝒜 (fun A hA ↦ mem_image_of_mem card hA)
  · exact hlt n L 𝒜 h𝒜 fun l hl A hA ↦
      (le_max' L l hl).trans_lt (hmax.trans_le (min'_le K #A (hAK A hA)))

/-- `Finset.SnevilyIntersectingConjecture` is equivalent to the canonical
`Finset.SnevilyConjecture`. -/
theorem snevilyIntersectingConjecture_iff_snevilyConjecture :
    SnevilyIntersectingConjecture ↔ SnevilyConjecture := by
  rw [snevilyConjecture_iff]
  simp_rw [snevilyConjectureAt_iff]
  refine ⟨fun h n L K hKpos hLK ℱ hK hL ↦ ?_,
    fun h n L K _ _ hKpos hmax 𝒜 h𝒜 hAK ↦ ?_⟩
  · exact (snevilyIntersectingConjecture_iff_forall_lt.mp h) n L ℱ hL
      fun l hl A hA ↦ hLK l hl #A (hK A hA)
  · exact h n L K hKpos (fun l hl k hk ↦
      (le_max' L l hl).trans_lt (hmax.trans_le (min'_le K k hk))) 𝒜 hAK h𝒜

/-- Universe-polymorphic transport of `Finset.SnevilyIntersectingConjecture` to any finite ground
type `α`, factored through `Finset.SnevilyConjectureAt.card_le`. -/
theorem SnevilyIntersectingConjecture.card_le_choose {α : Type*} [Fintype α] [DecidableEq α]
    (hconj : SnevilyIntersectingConjecture) {L : Finset ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset α)))
    (hlt : ∀ l ∈ L, ∀ A ∈ 𝒜, l < #A) :
    #𝒜 ≤ (Fintype.card α).choose #L := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · rw [card_empty, Nat.choose_zero_right, card_le_one]
    intro A hA B hB
    by_contra hne
    simpa using h𝒜 hA hB hne
  · exact (snevilyConjecture_iff.mp (snevilyIntersectingConjecture_iff_snevilyConjecture.mp hconj)
      (Fintype.card α) L (𝒜.image card)).card_le rfl
        (fun k hk ↦ by
          rcases mem_image.mp hk with ⟨A, hA, rfl⟩
          exact (Nat.zero_le l₀).trans_lt (hlt l₀ hl₀ A hA))
        (fun l hl k hk ↦ by
          rcases mem_image.mp hk with ⟨A, hA, rfl⟩
          exact hlt l hl A hA)
        (fun A hA ↦ mem_image_of_mem card hA) h𝒜

end Conjecture

section UnconditionalRangeCase

/-- **Snevily's Initial-Segment Intersection Theorem** (Snevily 1995): if `𝒜` is a
`(Finset.range s)`-intersecting family of subsets of a finite ground type `α` and every member
`A ∈ 𝒜` satisfies `s ≤ #A`, then `#𝒜 ≤ (Fintype.card α).choose s`. Factored onto
`Finset.snevilyConjectureAt_range`. -/
theorem card_le_choose_of_isIntersectingOf_range {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} {𝒜 : Finset (Finset α)}
    (h𝒜 : Set.IsIntersectingOf ((range s : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset α)))
    (hs : ∀ A ∈ 𝒜, s ≤ #A) :
    #𝒜 ≤ (Fintype.card α).choose s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · rw [Nat.choose_zero_right, card_le_one]
    intro A hA B hB
    by_contra hne
    simpa using h𝒜 hA hB hne
  · have hcard : #(range s) = s := card_range s
    simpa [hcard] using
      (snevilyConjectureAt_range (Fintype.card α) s (𝒜.image card)).card_le rfl
        (fun k hk ↦ by
          rcases mem_image.mp hk with ⟨A, hA, rfl⟩
          exact hs_pos.trans_le (hs A hA))
        (fun l hl k hk ↦ by
          rcases mem_image.mp hk with ⟨A, hA, rfl⟩
          exact (mem_range.mp hl).trans_le (hs A hA))
        (fun A hA ↦ mem_image_of_mem card hA) h𝒜

end UnconditionalRangeCase

section Witnesses

/-- Sharpness of Snevily's initial-segment theorem for any finite ground type `α` and `s : ℕ`:
the `s`-uniform slice `powersetCard s univ` is `(range s)`-intersecting, has all member sizes
equal to `s`, and attains the exact bound `(Fintype.card α).choose s`. -/
theorem exists_snevily_range_attained (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ) :
    ∃ 𝒜 : Finset (Finset α),
      Set.IsIntersectingOf ((range s : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset α)) ∧
      (∀ A ∈ 𝒜, #A = s) ∧
      #𝒜 = (Fintype.card α).choose s := by
  refine ⟨powersetCard s univ, ?_, ?_, ?_⟩
  · intro A hA B hB hne
    have hA' : #A = s := (mem_powersetCard.mp (mem_coe.mp hA)).2
    have hB' : #B = s := (mem_powersetCard.mp (mem_coe.mp hB)).2
    rw [mem_coe, mem_range]
    have hnsub : ¬ A ⊆ B := fun hsub ↦ hne (eq_of_subset_of_card_le hsub (by omega))
    have hssub : A ∩ B ⊂ A :=
      ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun h ↦ hnsub (inter_eq_left.mp h)⟩
    exact hA' ▸ card_lt_card hssub
  · intro A hA
    exact (mem_powersetCard.mp hA).2
  · rw [card_powersetCard, card_univ]

/-- Sharpness of Snevily's initial-segment theorem on `Fin 4`: the `2`-uniform slice
`powersetCard 2 univ` is `(range 2)`-intersecting, has all member sizes equal to `2`, and attains
the exact bound `4.choose 2 = 6`. -/
theorem exists_snevily_range_attained_fin_four :
    ∃ 𝒜 : Finset (Finset (Fin 4)),
      Set.IsIntersectingOf ((range 2 : Finset ℕ) : Set ℕ) (𝒜 : Set (Finset (Fin 4))) ∧
      (∀ A ∈ 𝒜, 2 ≤ #A) ∧
      #𝒜 = (4 : ℕ).choose 2 := by
  obtain ⟨𝒜, h𝒜, hcard, hsize⟩ := exists_snevily_range_attained (Fin 4) 2
  exact ⟨𝒜, h𝒜, fun A hA ↦ (hcard A hA).ge, by rwa [Fintype.card_fin] at hsize⟩

/-- Necessity of the strict separation `max L < min K` in `Finset.SnevilyIntersectingConjecture`:
on `Fin 3`, taking `L = {0, 2, 3}` and `𝒜 = {{0}, {1}, {2}}` (`K = {1}`, so `1 ∉ L` and `#A = 1`
violates `max L < min K`) produces an `L`-intersecting family of size `3 > 1 = 3.choose 3`. -/
theorem exists_snevily_lt_counterexample_fin_three :
    ∃ (L : Finset ℕ) (𝒜 : Finset (Finset (Fin 3))),
      Set.IsIntersectingOf (L : Set ℕ) (𝒜 : Set (Finset (Fin 3))) ∧
      (∀ A ∈ 𝒜, #A ∉ L) ∧
      (3 : ℕ).choose #L < #𝒜 := by
  refine ⟨{0, 2, 3}, {{0}, {1}, {2}}, ?_, ?_, ?_⟩
  · rw [Set.isIntersectingOf_iff]
    decide
  · decide
  · decide

end Witnesses

end Finset
end
