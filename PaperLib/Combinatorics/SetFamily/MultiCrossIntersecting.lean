module

public import PaperLib.Combinatorics.SetFamily.ErdosKoRado
public import PaperLib.Combinatorics.SetFamily.Shifting

import PaperLib.Combinatorics.SetFamily.HiltonMilner
import PaperLib.Combinatorics.SetFamily.LexInitialSegment
import PaperLib.Combinatorics.SetFamily.UnequalCrossIntersecting
import PaperLib.Combinatorics.SetFamily.WeightedCrossIntersecting
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multi-Family Cross-Intersecting Sum Bounds and Extremal Configurations

This module develops indexed pairwise cross-intersecting set families and the extremal sum theory
of C. Shi, P. Frankl, and J. Qian (*Combinatorica* **42** (2022), 1513–1525, Theorem 1) for
`t ≥ 2` nonempty `k`-uniform pairwise cross-intersecting families on an `n`-element ground set
with `1 ≤ k` and `2 * k ≤ n`:

1. **Indexed pairwise cross-intersecting families**: `Set.PairwiseCrossIntersecting`, its
   invariance under injective reindexing, equivalences of index and ground types, monotonicity,
   and simultaneous `(x, y)`-coordinate compression (`Set.PairwiseCrossIntersecting.coordShift`).
2. **Extremal configurations**: `Finset.IsCommonStarTuple`, `Finset.IsCliqueCoverSingletonTuple`,
   `Finset.IsComplementPairTuple`, `Finset.IsEqualHalfIntersectingTuple`, and the combined
   extremal disjunction `Finset.IsCrossIntersectingSumExtremalTuple`, together with explicit
   `Fin n` / `Fin t` permutation characterizations.
3. **Converse attainment, base regimes, and sharpness**: exact converse attainment of
   `Finset.IsCrossIntersectingSumExtremalTuple` (nonemptiness, `k`-uniformity, pairwise
   cross-intersection, and exact sum evaluation), the `t = 2` upper bound from Hilton's
   cross-intersecting sum theorem, the full `n = 2 * k` upper bound and iff equality
   characterization for both `t = 2` and `t ≥ 3`, the `k = 1` rigidity and sum evaluation, and
   hypothesis-sharpness counterexamples when either nonemptiness or `2 * k ≤ Fintype.card α` is
   omitted.
4. **Full Shi–Frankl–Qian theorem**: the general upper bound
   `Finset.sum_card_le_of_pairwiseCrossIntersecting`, the `[DecidableEq α]`-free `Set α` coercion
   bound `Finset.sum_card_le_of_pairwiseCrossIntersecting_coe`, the extremal uniqueness theorem
   `Finset.sum_card_eq_of_pairwiseCrossIntersecting_only_if`, and the bidirectional equality
   characterization `Finset.sum_card_eq_iff_isCrossIntersectingSumExtremalTuple`, proved via
   weighted real-binomial quasiconvexity and concentric star rigidity.

## Main declarations

* `Set.PairwiseCrossIntersecting`, `Set.pairwiseCrossIntersecting_def`,
  `Set.pairwiseCrossIntersecting_iff`, `Set.PairwiseCrossIntersecting.comp_injective`,
  `Set.pairwiseCrossIntersecting_equiv`, `Set.PairwiseCrossIntersecting.mono`,
  `Set.PairwiseCrossIntersecting.coordShift`.
* `Finset.pairwiseCrossIntersecting_image_coe`, `Finset.card_image_map_toEmbedding`,
  `Finset.sized_map_finsetCongr_iff`, `Finset.sized_image_map_toEmbedding_iff`,
  `Finset.pairwiseCrossIntersecting_map_finsetCongr_iff`,
  `Finset.pairwiseCrossIntersecting_image_map_toEmbedding_iff`.
* `Finset.IsCommonStarTuple`, `Finset.IsCliqueCoverSingletonTuple`,
  `Finset.IsComplementPairTuple`, `Finset.IsEqualHalfIntersectingTuple`,
  `Finset.IsCrossIntersectingSumExtremalTuple`, `Finset.isCommonStarTuple_fin_iff`,
  `Finset.isCliqueCoverSingletonTuple_fin_iff`.
* `Finset.IsCrossIntersectingSumExtremalTuple.two_mul_le_card`,
  `Finset.IsCrossIntersectingSumExtremalTuple.sized`,
  `Finset.IsCrossIntersectingSumExtremalTuple.nonempty`,
  `Finset.IsCrossIntersectingSumExtremalTuple.pairwiseCrossIntersecting`,
  `Finset.IsCrossIntersectingSumExtremalTuple.sum_card_eq`.
* `Finset.two_mul_choose_pred_le_choose_sub_choose_add_one`,
  `Finset.sum_card_le_of_pairwiseCrossIntersecting_of_card_eq_two`,
  `Finset.sum_card_le_of_pairwiseCrossIntersecting_of_card_eq_two_mul`,
  `Finset.sum_card_eq_iff_of_card_eq_two_mul`,
  `Finset.isCommonStarTuple_and_sum_card_eq_of_pairwiseCrossIntersecting_one`,
  `Finset.sum_card_le_of_pairwiseCrossIntersecting_one`,
  `Finset.exists_pairwiseCrossIntersecting_gt_bound_without_nonempty`,
  `Finset.exists_pairwiseCrossIntersecting_gt_bound_of_card_lt_two_mul`.
* `Finset.sum_card_le_of_pairwiseCrossIntersecting`,
  `Finset.sum_card_le_of_pairwiseCrossIntersecting_coe`,
  `Finset.sum_card_eq_of_pairwiseCrossIntersecting_only_if`,
  `Finset.sum_card_eq_iff_isCrossIntersectingSumExtremalTuple`.

## References

* Mingyang Guo, Hongliang Lu, *A stability result for almost perfect matchings*,
  arXiv:2404.09720 (2024) (source licensed under CC0 1.0).
-/

public section

namespace Set

section PairwiseCrossIntersecting

variable {ι ι' α : Type*} [SemilatticeInf α] [OrderBot α] {𝒜 ℬ : ι → Set α}

/-- An indexed tuple of families `𝒜 : ι → Set α` is *pairwise cross-intersecting* if `𝒜 i` and
`𝒜 j` are cross-intersecting whenever `i ≠ j`. -/
def PairwiseCrossIntersecting (𝒜 : ι → Set α) : Prop :=
  Pairwise fun i j ↦ CrossIntersecting (𝒜 i) (𝒜 j)

/-- Definitional unfolding of `Set.PairwiseCrossIntersecting`. -/
theorem pairwiseCrossIntersecting_def (𝒜 : ι → Set α) :
    PairwiseCrossIntersecting 𝒜 = Pairwise fun i j ↦ CrossIntersecting (𝒜 i) (𝒜 j) :=
  Eq.refl _

/-- Explicit off-diagonal characterization of `Set.PairwiseCrossIntersecting`. -/
theorem pairwiseCrossIntersecting_iff :
    PairwiseCrossIntersecting 𝒜 ↔ ∀ ⦃i j⦄, i ≠ j → CrossIntersecting (𝒜 i) (𝒜 j) := Iff.rfl

/-- Distinct indices in a pairwise cross-intersecting tuple yield cross-intersecting families. -/
theorem PairwiseCrossIntersecting.crossIntersecting (h : PairwiseCrossIntersecting 𝒜)
    {i j : ι} (hij : i ≠ j) : CrossIntersecting (𝒜 i) (𝒜 j) := h hij

/-- Members taken from distinct families of a pairwise cross-intersecting tuple are not
disjoint. -/
theorem PairwiseCrossIntersecting.not_disjoint (h : PairwiseCrossIntersecting 𝒜)
    {i j : ι} (hij : i ≠ j) {a b : α} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) : ¬ Disjoint a b :=
  h hij ha hb

/-- Precomposing an indexed tuple with an injective index map preserves
`Set.PairwiseCrossIntersecting`. -/
theorem PairwiseCrossIntersecting.comp_injective {f : ι' → ι}
    (h : PairwiseCrossIntersecting 𝒜) (hf : Function.Injective f) :
    PairwiseCrossIntersecting (𝒜 ∘ f) :=
  fun _ _ hij ↦ h (hf.ne hij)

/-- Reindexing by an equivalence of index types preserves `Set.PairwiseCrossIntersecting`. -/
theorem pairwiseCrossIntersecting_equiv (e : ι' ≃ ι) :
    PairwiseCrossIntersecting (fun i ↦ 𝒜 (e i)) ↔ PairwiseCrossIntersecting 𝒜 :=
  ⟨fun h _ _ hij ↦ by simpa using h (e.symm.injective.ne hij),
   fun h ↦ h.comp_injective e.injective⟩

/-- Componentwise downward monotonicity of `Set.PairwiseCrossIntersecting`. -/
theorem PairwiseCrossIntersecting.mono (hsub : ∀ i, ℬ i ⊆ 𝒜 i)
    (h : PairwiseCrossIntersecting 𝒜) : PairwiseCrossIntersecting ℬ :=
  fun _ _ hij ↦ (h hij).mono (hsub _) (hsub _)

/-- Repeating an intersecting family at every index produces a pairwise cross-intersecting
tuple. -/
theorem Intersecting.pairwiseCrossIntersecting_const {s : Set α} (hs : s.Intersecting) :
    PairwiseCrossIntersecting (fun _ : ι ↦ s) :=
  fun _ _ _ ↦ crossIntersecting_self_iff.mpr hs

/-- Over a nontrivial index type, a constant tuple is pairwise cross-intersecting if and only if
its common family is intersecting. -/
theorem pairwiseCrossIntersecting_const_iff [Nontrivial ι] {s : Set α} :
    PairwiseCrossIntersecting (fun _ : ι ↦ s) ↔ s.Intersecting := by
  refine ⟨fun h ↦ ?_, Intersecting.pairwiseCrossIntersecting_const⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact crossIntersecting_self_iff.mp (h hij)

/-- Over a subsingleton index type, every indexed tuple is vacuously pairwise
cross-intersecting. -/
theorem pairwiseCrossIntersecting_of_subsingleton [Subsingleton ι] (𝒜 : ι → Set α) :
    PairwiseCrossIntersecting 𝒜 :=
  fun _ _ hij ↦ (hij (Subsingleton.elim _ _)).elim

end PairwiseCrossIntersecting

/-- Simultaneous `(x, y)`-coordinate compression (`Finset.coordShift`) preserves
`Set.PairwiseCrossIntersecting` when `x ≠ y`. -/
theorem PairwiseCrossIntersecting.coordShift {ι α : Type*} [DecidableEq α]
    {x y : α} (hxy : x ≠ y) {𝒜 : ι → Finset (Finset α)}
    (h : PairwiseCrossIntersecting (fun r ↦ (𝒜 r : Set (Finset α)))) :
    PairwiseCrossIntersecting (fun r ↦ (Finset.coordShift x y (𝒜 r) : Set (Finset α))) :=
  fun _ _ hij ↦ (h.crossIntersecting hij).coordShift hxy

end Set

namespace Finset

open PaperLib.Finset

section EquivAndShifting

variable {ι α β : Type*}

/-- Coercing each `Finset α` to `Set α` preserves `Set.PairwiseCrossIntersecting`. -/
theorem pairwiseCrossIntersecting_image_coe [DecidableEq α] {𝒜 : ι → Set (Finset α)} :
    Set.PairwiseCrossIntersecting (fun i ↦ ((↑) : Finset α → Set α) '' 𝒜 i) ↔
      Set.PairwiseCrossIntersecting 𝒜 := by
  simp only [Set.pairwiseCrossIntersecting_iff, crossIntersecting_image_coe]

/-- Mapping a family of finite sets by `Finset.image (Finset.map e.toEmbedding)` agrees with
`Finset.map e.finsetCongr.toEmbedding`. -/
theorem image_map_toEmbedding_eq_map_finsetCongr [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    ℱ.image (Finset.map e.toEmbedding) = ℱ.map e.finsetCongr.toEmbedding := by
  ext B
  simp only [mem_image, mem_map, Equiv.coe_toEmbedding, Equiv.finsetCongr_apply]

/-- Mapping each member of `ℱ` along an equivalence `e : α ≃ β` via `Finset.image` preserves the
cardinality of `ℱ`. -/
theorem card_image_map_toEmbedding [DecidableEq β] (e : α ≃ β) (ℱ : Finset (Finset α)) :
    #(ℱ.image (Finset.map e.toEmbedding)) = #ℱ := by
  rw [image_map_toEmbedding_eq_map_finsetCongr, card_map]

/-- Mapping a family along `e.finsetCongr` preserves `Set.Sized k`. -/
theorem sized_map_finsetCongr_iff {e : α ≃ β} {ℱ : Finset (Finset α)} {k : ℕ} :
    ((ℱ.map e.finsetCongr.toEmbedding : Finset (Finset β)) : Set (Finset β)).Sized k ↔
      (ℱ : Set (Finset α)).Sized k := by
  constructor
  · intro h A hA
    have hA' : e.finsetCongr A ∈ ℱ.map e.finsetCongr.toEmbedding := mem_map_of_mem _ hA
    simpa [Equiv.finsetCongr_apply] using h hA'
  · intro h B hB
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hB
    simpa [Equiv.finsetCongr_apply] using h hA

/-- Mapping a family by `Finset.image (Finset.map e.toEmbedding)` preserves `Set.Sized k`. -/
theorem sized_image_map_toEmbedding_iff [DecidableEq β] {e : α ≃ β} {ℱ : Finset (Finset α)}
    {k : ℕ} :
    ((ℱ.image (Finset.map e.toEmbedding) : Finset (Finset β)) : Set (Finset β)).Sized k ↔
      (ℱ : Set (Finset α)).Sized k := by
  rw [image_map_toEmbedding_eq_map_finsetCongr, sized_map_finsetCongr_iff]

/-- Mapping every family in an indexed tuple along `e.finsetCongr` preserves
`Set.PairwiseCrossIntersecting`. -/
theorem pairwiseCrossIntersecting_map_finsetCongr_iff [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {𝒜 : ι → Finset (Finset α)} :
    Set.PairwiseCrossIntersecting
        (fun r ↦ ((𝒜 r).map e.finsetCongr.toEmbedding : Set (Finset β))) ↔
      Set.PairwiseCrossIntersecting (fun r ↦ (𝒜 r : Set (Finset α))) := by
  simp only [Set.pairwiseCrossIntersecting_iff, Set.crossIntersecting_iff, mem_coe, mem_map,
    Equiv.coe_toEmbedding]
  constructor
  · intro h i j hij A hA B hB hdisj
    refine h hij ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ ?_
    simpa [Equiv.finsetCongr_apply, disjoint_map] using hdisj
  · rintro h i j hij _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hdisj
    rw [Equiv.finsetCongr_apply, Equiv.finsetCongr_apply, disjoint_map] at hdisj
    exact h hij hA hB hdisj

/-- Mapping every family in an indexed tuple via `Finset.image (Finset.map e.toEmbedding)`
preserves `Set.PairwiseCrossIntersecting`. -/
theorem pairwiseCrossIntersecting_image_map_toEmbedding_iff [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {𝒜 : ι → Finset (Finset α)} :
    Set.PairwiseCrossIntersecting
        (fun r ↦ ((𝒜 r).image (Finset.map e.toEmbedding) : Set (Finset β))) ↔
      Set.PairwiseCrossIntersecting (fun r ↦ (𝒜 r : Set (Finset α))) := by
  simp only [image_map_toEmbedding_eq_map_finsetCongr,
    pairwiseCrossIntersecting_map_finsetCongr_iff]

end EquivAndShifting

section ExtremalConfigurations

/-- An indexed tuple `𝒜 : ι → Finset (Finset α)` is a *common `k`-uniform star tuple* if there is
a fixed center `x₀ : α` such that every `𝒜 i` equals `PaperLib.Finset.starFamily x₀ k`. -/
def IsCommonStarTuple {ι α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (𝒜 : ι → Finset (Finset α)) : Prop :=
  ∃ x₀ : α, ∀ i : ι, 𝒜 i = starFamily x₀ k

/-- Definitional unfolding of `Finset.IsCommonStarTuple`. -/
theorem isCommonStarTuple_def {ι α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (𝒜 : ι → Finset (Finset α)) :
    IsCommonStarTuple k 𝒜 = (∃ x₀ : α, ∀ i : ι, 𝒜 i = starFamily x₀ k) := Eq.refl _

/-- Characterization of `Finset.IsCommonStarTuple`. -/
theorem isCommonStarTuple_iff {ι α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {𝒜 : ι → Finset (Finset α)} :
    IsCommonStarTuple k 𝒜 ↔ ∃ x₀ : α, ∀ i : ι, 𝒜 i = starFamily x₀ k := Iff.rfl

/-- An indexed tuple `𝒜 : ι → Finset (Finset α)` is a *clique-cover singleton tuple* of
uniformity `k` if there exist an index `i₀ : ι` and a `k`-element subset `E : Finset α` such that
`𝒜 i₀` consists of all `k`-subsets of `α` meeting `E` and `𝒜 j = {E}` for every `j ≠ i₀`. -/
def IsCliqueCoverSingletonTuple {ι α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (𝒜 : ι → Finset (Finset α)) : Prop :=
  ∃ (i₀ : ι) (E : Finset α), #E = k ∧
    𝒜 i₀ = (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E) ∧
    ∀ j : ι, j ≠ i₀ → 𝒜 j = {E}

/-- Definitional unfolding of `Finset.IsCliqueCoverSingletonTuple`. -/
theorem isCliqueCoverSingletonTuple_def {ι α : Type*} [Fintype α] [DecidableEq α] (k : ℕ)
    (𝒜 : ι → Finset (Finset α)) :
    IsCliqueCoverSingletonTuple k 𝒜 =
      (∃ (i₀ : ι) (E : Finset α), #E = k ∧
        𝒜 i₀ = (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E) ∧
        ∀ j : ι, j ≠ i₀ → 𝒜 j = {E}) := Eq.refl _

/-- Characterization of `Finset.IsCliqueCoverSingletonTuple`. -/
theorem isCliqueCoverSingletonTuple_iff {ι α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {𝒜 : ι → Finset (Finset α)} :
    IsCliqueCoverSingletonTuple k 𝒜 ↔
      ∃ (i₀ : ι) (E : Finset α), #E = k ∧
        𝒜 i₀ = (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E) ∧
        ∀ j : ι, j ≠ i₀ → 𝒜 j = {E} := Iff.rfl

/-- An indexed tuple `𝒜 : ι → Finset (Finset α)` is a *complement-avoiding pair tuple* of
uniformity `k` if `Fintype.card α = 2 * k`, `Fintype.card ι = 2`, and for distinct indices
`i₀ ≠ i₁`, `𝒜 i₀` is a nonempty proper `k`-uniform family while `𝒜 i₁` consists of all
`k`-subsets whose complements do not lie in `𝒜 i₀`. -/
def IsComplementPairTuple {ι α : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (k : ℕ)
    (𝒜 : ι → Finset (Finset α)) : Prop :=
  Fintype.card α = 2 * k ∧ Fintype.card ι = 2 ∧
    ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ (𝒜 i₀ : Set (Finset α)).Sized k ∧
      0 < #(𝒜 i₀) ∧ #(𝒜 i₀) < (2 * k).choose k ∧
      𝒜 i₁ = univ.powersetCard k \ (𝒜 i₀).image compl

/-- Definitional unfolding of `Finset.IsComplementPairTuple`. -/
theorem isComplementPairTuple_def {ι α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (𝒜 : ι → Finset (Finset α)) :
    IsComplementPairTuple k 𝒜 =
      (Fintype.card α = 2 * k ∧ Fintype.card ι = 2 ∧
        ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ (𝒜 i₀ : Set (Finset α)).Sized k ∧
          0 < #(𝒜 i₀) ∧ #(𝒜 i₀) < (2 * k).choose k ∧
          𝒜 i₁ = univ.powersetCard k \ (𝒜 i₀).image compl) := Eq.refl _

/-- Characterization of `Finset.IsComplementPairTuple`. -/
theorem isComplementPairTuple_iff {ι α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {k : ℕ} {𝒜 : ι → Finset (Finset α)} :
    IsComplementPairTuple k 𝒜 ↔
      Fintype.card α = 2 * k ∧ Fintype.card ι = 2 ∧
        ∃ i₀ i₁ : ι, i₀ ≠ i₁ ∧ (𝒜 i₀ : Set (Finset α)).Sized k ∧
          0 < #(𝒜 i₀) ∧ #(𝒜 i₀) < (2 * k).choose k ∧
          𝒜 i₁ = univ.powersetCard k \ (𝒜 i₀).image compl := Iff.rfl

/-- An indexed tuple `𝒜 : ι → Finset (Finset α)` is an *equal half-layer intersecting tuple* of
uniformity `k` if `Fintype.card α = 2 * k`, `3 ≤ Fintype.card ι`, and all `𝒜 i` coincide with a
single `k`-uniform intersecting family `ℬ` of maximum Erdős–Ko–Rado size
`(2 * k - 1).choose (k - 1)` (one member from each complementary pair). -/
def IsEqualHalfIntersectingTuple {ι α : Type*} [Fintype α] [DecidableEq α] [Fintype ι] (k : ℕ)
    (𝒜 : ι → Finset (Finset α)) : Prop :=
  Fintype.card α = 2 * k ∧ 3 ≤ Fintype.card ι ∧
    ∃ ℬ : Finset (Finset α), (ℬ : Set (Finset α)).Sized k ∧
      (ℬ : Set (Finset α)).Intersecting ∧
      #ℬ = (2 * k - 1).choose (k - 1) ∧ ∀ i : ι, 𝒜 i = ℬ

/-- Definitional unfolding of `Finset.IsEqualHalfIntersectingTuple`. -/
theorem isEqualHalfIntersectingTuple_def {ι α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (𝒜 : ι → Finset (Finset α)) :
    IsEqualHalfIntersectingTuple k 𝒜 =
      (Fintype.card α = 2 * k ∧ 3 ≤ Fintype.card ι ∧
        ∃ ℬ : Finset (Finset α), (ℬ : Set (Finset α)).Sized k ∧
          (ℬ : Set (Finset α)).Intersecting ∧
          #ℬ = (2 * k - 1).choose (k - 1) ∧ ∀ i : ι, 𝒜 i = ℬ) := Eq.refl _

/-- Characterization of `Finset.IsEqualHalfIntersectingTuple`. -/
theorem isEqualHalfIntersectingTuple_iff {ι α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {k : ℕ} {𝒜 : ι → Finset (Finset α)} :
    IsEqualHalfIntersectingTuple k 𝒜 ↔
      Fintype.card α = 2 * k ∧ 3 ≤ Fintype.card ι ∧
        ∃ ℬ : Finset (Finset α), (ℬ : Set (Finset α)).Sized k ∧
          (ℬ : Set (Finset α)).Intersecting ∧
          #ℬ = (2 * k - 1).choose (k - 1) ∧ ∀ i : ι, 𝒜 i = ℬ := Iff.rfl

/-- Exact extremal configuration predicate for the sum of cardinalities of `t ≥ 2` nonempty
`k`-uniform pairwise cross-intersecting families on a finite ground type `α` with
`2 * k ≤ Fintype.card α` (Shi, Frankl, and Qian, 2022):
- for `2 * k < Fintype.card α`, either the common-star bound dominates and `𝒜` is a common star
  tuple, or the Hilton-type bound dominates and `𝒜` is a clique-cover singleton tuple;
- for `Fintype.card α = 2 * k` and `Fintype.card ι = 2`, `𝒜` is a complement-avoiding pair tuple;
- for `Fintype.card α = 2 * k` and `3 ≤ Fintype.card ι`, `𝒜` is an equal half-layer intersecting
  tuple. -/
def IsCrossIntersectingSumExtremalTuple {ι α : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    (k : ℕ) (𝒜 : ι → Finset (Finset α)) : Prop :=
  (2 * k < Fintype.card α ∧
    ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1 ≤
        Fintype.card ι * (Fintype.card α - 1).choose (k - 1) ∧
        IsCommonStarTuple k 𝒜 ∨
      Fintype.card ι * (Fintype.card α - 1).choose (k - 1) ≤
        (Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1 ∧
        IsCliqueCoverSingletonTuple k 𝒜)) ∨
    IsComplementPairTuple k 𝒜 ∨
    IsEqualHalfIntersectingTuple k 𝒜

/-- Definitional unfolding of `Finset.IsCrossIntersectingSumExtremalTuple`. -/
theorem isCrossIntersectingSumExtremalTuple_def {ι α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (k : ℕ) (𝒜 : ι → Finset (Finset α)) :
    IsCrossIntersectingSumExtremalTuple k 𝒜 =
      ((2 * k < Fintype.card α ∧
        ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1 ≤
            Fintype.card ι * (Fintype.card α - 1).choose (k - 1) ∧
            IsCommonStarTuple k 𝒜 ∨
          Fintype.card ι * (Fintype.card α - 1).choose (k - 1) ≤
            (Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1 ∧
            IsCliqueCoverSingletonTuple k 𝒜)) ∨
        IsComplementPairTuple k 𝒜 ∨
        IsEqualHalfIntersectingTuple k 𝒜) := Eq.refl _

/-- Characterization of `Finset.IsCrossIntersectingSumExtremalTuple`. -/
theorem isCrossIntersectingSumExtremalTuple_iff {ι α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {k : ℕ} {𝒜 : ι → Finset (Finset α)} :
    IsCrossIntersectingSumExtremalTuple k 𝒜 ↔
      (2 * k < Fintype.card α ∧
        ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1 ≤
            Fintype.card ι * (Fintype.card α - 1).choose (k - 1) ∧
            IsCommonStarTuple k 𝒜 ∨
          Fintype.card ι * (Fintype.card α - 1).choose (k - 1) ≤
            (Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1 ∧
            IsCliqueCoverSingletonTuple k 𝒜)) ∨
        IsComplementPairTuple k 𝒜 ∨
        IsEqualHalfIntersectingTuple k 𝒜 := Iff.rfl

private lemma image_map_symm_image_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (ℱ : Finset (Finset α)) :
    (ℱ.image (Finset.map e.toEmbedding)).image (Finset.map e.symm.toEmbedding) = ℱ := by
  ext A
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨A', hA', rfl⟩, rfl⟩
    simpa [Finset.map_map] using hA'
  · intro hA
    refine ⟨A.map e.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
    ext x
    simp

private lemma image_map_starFamily {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (x₀ : α) (k : ℕ) :
    (starFamily x₀ k).image (Finset.map e.toEmbedding) = starFamily (e x₀) k := by
  ext B
  simp only [mem_image, mem_starFamily]
  constructor
  · rintro ⟨A, ⟨hcard, hx₀⟩, rfl⟩
    exact ⟨by simpa using hcard, mem_map.mpr ⟨x₀, hx₀, rfl⟩⟩
  · rintro ⟨hcard, hex₀⟩
    refine ⟨B.map e.symm.toEmbedding, ⟨by simpa using hcard, ?_⟩, ?_⟩
    · exact mem_map.mpr ⟨e x₀, hex₀, e.symm_apply_apply x₀⟩
    · ext y
      simp

private lemma image_map_filter_not_disjoint {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (E : Finset α) (k : ℕ) :
    ((univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E)).image (Finset.map e.toEmbedding) =
      (univ.powersetCard k).filter (fun B ↦ ¬ Disjoint B (E.map e.toEmbedding)) := by
  ext B
  simp only [mem_image, mem_filter, mem_powersetCard_univ]
  constructor
  · rintro ⟨A, ⟨hcard, hnd⟩, rfl⟩
    exact ⟨by simpa using hcard, by rwa [disjoint_map]⟩
  · rintro ⟨hcard, hnd⟩
    refine ⟨B.map e.symm.toEmbedding, ⟨by simpa using hcard, ?_⟩, ?_⟩
    · intro hdisj
      apply hnd
      have hmap : Disjoint ((B.map e.symm.toEmbedding).map e.toEmbedding)
          (E.map e.toEmbedding) := (disjoint_map e.toEmbedding).2 hdisj
      convert hmap using 1
      ext y
      simp
    · ext y
      simp

private lemma exists_perm_map_eq_of_card_eq {α : Type*} [Finite α] {E F : Finset α}
    (hEF : #E = #F) :
    ∃ σ : Equiv.Perm α, E.map σ.toEmbedding = F := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have hcard1 : Fintype.card (E : Set α) = Fintype.card (F : Set α) := by
    simp [Fintype.card_coe, hEF]
  have hcard2 : Fintype.card ((E : Set α)ᶜ : Set α) = Fintype.card ((F : Set α)ᶜ : Set α) := by
    rw [Fintype.card_compl_set, Fintype.card_compl_set, hcard1]
  let e₁ : (E : Set α) ≃ (F : Set α) := Fintype.equivOfCardEq hcard1
  let e₂ : ((E : Set α)ᶜ : Set α) ≃ ((F : Set α)ᶜ : Set α) := Fintype.equivOfCardEq hcard2
  let σ : Equiv.Perm α :=
    (Equiv.Set.sumCompl (E : Set α)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (F : Set α)))
  refine ⟨σ, eq_of_subset_of_card_le (fun y hy ↦ ?_) (by simp [hEF])⟩
  obtain ⟨x, hx, rfl⟩ := mem_map.mp hy
  have hsum : (Equiv.Set.sumCompl (E : Set α)).symm x = Sum.inl ⟨x, hx⟩ :=
    Equiv.Set.sumCompl_symm_apply_of_mem hx
  change (Equiv.Set.sumCompl (F : Set α))
      ((Equiv.sumCongr e₁ e₂) ((Equiv.Set.sumCompl (E : Set α)).symm x)) ∈ F
  rw [hsum]
  exact (e₁ ⟨x, hx⟩).property

/-- Permutation characterization of `Finset.IsCommonStarTuple` on `Fin n`: `𝒜` is a common
`k`-star tuple if and only if some permutation of `Fin n` sends every `𝒜 i` to the canonical
star `starFamily ⟨0, _⟩ k` centered at `0`. -/
theorem isCommonStarTuple_fin_iff {ι : Type*} {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {𝒜 : ι → Finset (Finset (Fin n))} :
    IsCommonStarTuple k 𝒜 ↔
      ∃ σ : Equiv.Perm (Fin n),
        ∀ i : ι, (𝒜 i).image (Finset.map σ.toEmbedding) =
          starFamily ⟨0, by omega⟩ k := by
  constructor
  · rintro ⟨x₀, hx₀⟩
    refine ⟨Equiv.swap x₀ ⟨0, by omega⟩, fun i ↦ ?_⟩
    rw [hx₀ i, image_map_starFamily, Equiv.swap_apply_left]
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.symm ⟨0, by omega⟩, fun i ↦ ?_⟩
    have h := congrArg (Finset.image (Finset.map σ.symm.toEmbedding)) (hσ i)
    rwa [image_map_symm_image_map, image_map_starFamily] at h

/-- Permutation characterization of `Finset.IsCliqueCoverSingletonTuple` on `Fin n` and `Fin t`:
`𝒜` is a clique-cover singleton tuple if and only if up to permutations `σ` of `Fin n` and `π`
of `Fin t`, `𝒜 (π 0)` is the family of all `k`-subsets meeting `{0, …, k - 1}` and `𝒜 (π j)` is
`{{0, …, k - 1}}` for every nonzero `j : Fin t`. -/
theorem isCliqueCoverSingletonTuple_fin_iff {n t k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (ht : 2 ≤ t) {𝒜 : Fin t → Finset (Finset (Fin n))} :
    IsCliqueCoverSingletonTuple k 𝒜 ↔
      ∃ (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin t)),
        (𝒜 (π ⟨0, by omega⟩)).image (Finset.map σ.toEmbedding) =
          (univ.powersetCard k).filter
            (fun A ↦ ¬ Disjoint A (univ.filter fun x : Fin n ↦ x.val < k)) ∧
        ∀ j : Fin t, j.val ≠ 0 →
          (𝒜 (π j)).image (Finset.map σ.toEmbedding) =
            {univ.filter fun x : Fin n ↦ x.val < k} := by
  set E₀ : Finset (Fin n) := univ.filter fun x : Fin n ↦ x.val < k
  have hE₀_eq : finCyclicArc n k ⟨0, by omega⟩ = E₀ :=
    finCyclicArc_zero_left (by omega) (by omega)
  have hE₀_card : #E₀ = k := by
    rw [← hE₀_eq]
    exact card_finCyclicArc (by omega) _
  constructor
  · rintro ⟨i₀, E, hE, hi₀, hj⟩
    obtain ⟨σ, hσE⟩ := exists_perm_map_eq_of_card_eq (hE.trans hE₀_card.symm)
    set z₀ : Fin t := ⟨0, by omega⟩
    refine ⟨σ, Equiv.swap z₀ i₀, ?_, ?_⟩
    · rw [Equiv.swap_apply_left, hi₀, image_map_filter_not_disjoint, hσE]
    · intro j hj0
      have hj_ne : j ≠ z₀ := fun h ↦ hj0 (congrArg Fin.val h)
      have hswap_ne : Equiv.swap z₀ i₀ j ≠ i₀ := by
        intro hEq
        apply hj_ne
        have := (Equiv.swap z₀ i₀).injective (hEq.trans (Equiv.swap_apply_left z₀ i₀).symm)
        exact this
      rw [hj _ hswap_ne, image_singleton, hσE]
  · rintro ⟨σ, π, h0, hj⟩
    set z₀ : Fin t := ⟨0, by omega⟩
    refine ⟨π z₀, E₀.map σ.symm.toEmbedding, by simp [hE₀_card], ?_, ?_⟩
    · have h := congrArg (Finset.image (Finset.map σ.symm.toEmbedding)) h0
      rwa [image_map_symm_image_map, image_map_filter_not_disjoint] at h
    · intro j' hj'
      have hsymm_ne : (π.symm j').val ≠ 0 := by
        intro hv
        apply hj'
        have hEq : π.symm j' = z₀ := Fin.ext hv
        simp [← hEq]
      have h := congrArg (Finset.image (Finset.map σ.symm.toEmbedding)) (hj (π.symm j') hsymm_ne)
      rw [π.apply_symm_apply, image_map_symm_image_map, image_singleton] at h
      exact h

end ExtremalConfigurations

section StandardAxiomResults

private lemma choose_two_mul_eq_two_mul_choose_pred {k : ℕ} (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose (k - 1) := by
  have h1 := Nat.choose_succ_succ (2 * k - 1) (k - 1)
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 * k),
    Nat.sub_add_cancel hk] at h1
  have h2 : (2 * k - 1).choose k = (2 * k - 1).choose (k - 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k - 1)]
    congr 1
    omega
  omega

private lemma max_bound_eq_of_card_eq_two_mul {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) :
    max ((2 * k).choose k - (2 * k - k).choose k + t - 1) (t * (2 * k - 1).choose (k - 1)) =
      t * (2 * k - 1).choose (k - 1) := by
  set C := (2 * k - 1).choose (k - 1)
  have hC : 1 ≤ C := Nat.choose_pos (by omega)
  have h2k : (2 * k).choose k = 2 * C := choose_two_mul_eq_two_mul_choose_pred hk
  rw [show 2 * k - k = k by omega, Nat.choose_self, h2k, max_eq_right_iff]
  have hmul : (t - 2) * 1 ≤ (t - 2) * C := Nat.mul_le_mul_left _ hC
  have hsplit : t * C = 2 * C + (t - 2) * C := by
    rw [← Nat.add_mul, show 2 + (t - 2) = t by omega]
  omega

private lemma card_filter_powersetCard_not_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} {E : Finset α} (hE : #E = k) :
    #((univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E)) =
      (Fintype.card α).choose k - (Fintype.card α - k).choose k := by
  have hEq : (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E) =
      univ.powersetCard k \ (Eᶜ).powersetCard k := by
    ext A
    simp only [mem_filter, mem_sdiff, mem_powersetCard, subset_compl_iff_disjoint_right,
      subset_univ, true_and, not_and]
    exact ⟨fun ⟨hA, hnd⟩ ↦ ⟨hA, fun hdisj _ ↦ hnd hdisj⟩,
      fun ⟨hA, hnd⟩ ↦ ⟨hA, fun hdisj ↦ hnd hdisj hA⟩⟩
  have hsub : (Eᶜ).powersetCard k ⊆ univ.powersetCard k := powersetCard_mono (subset_univ _)
  rw [hEq, card_sdiff, inter_eq_left.mpr hsub, card_powersetCard, card_univ, card_powersetCard,
    card_compl, hE]

private lemma univ_eq_pair_of_card_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ht : Fintype.card ι = 2) {i₀ i₁ : ι} (hne : i₀ ≠ i₁) :
    (univ : Finset ι) = {i₀, i₁} :=
  (eq_of_subset_of_card_le (subset_univ _) (by simp [hne, ht])).symm

private lemma image_compl_subset_powersetCard {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hn : Fintype.card α = 2 * k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    ℱ.image compl ⊆ univ.powersetCard k := by
  intro B hB
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
  rw [mem_powersetCard_univ, card_compl, hn, hsz hA]
  omega

private lemma card_powersetCard_sdiff_image_compl {α : Type*} [Fintype α] [DecidableEq α]
    {k : ℕ} (hn : Fintype.card α = 2 * k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    #(univ.powersetCard k \ ℱ.image compl) = (2 * k).choose k - #ℱ := by
  have hsub := image_compl_subset_powersetCard hn hsz
  rw [card_sdiff, inter_eq_left.mpr hsub, card_powersetCard, card_univ, hn,
    card_image_of_injective _ compl_injective]

/-- Every extremal tuple in `Finset.IsCrossIntersectingSumExtremalTuple` satisfies
`2 * k ≤ Fintype.card α`. -/
theorem IsCrossIntersectingSumExtremalTuple.two_mul_le_card {ι α : Type*} [Fintype α]
    [DecidableEq α] [Fintype ι] {k : ℕ} {𝒜 : ι → Finset (Finset α)}
    (hext : IsCrossIntersectingSumExtremalTuple k 𝒜) : 2 * k ≤ Fintype.card α := by
  rcases hext with ⟨hgt, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ <;> omega

/-- Every family in an extremal tuple `Finset.IsCrossIntersectingSumExtremalTuple k 𝒜` is
`k`-uniform. -/
theorem IsCrossIntersectingSumExtremalTuple.sized {ι α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {k : ℕ} {𝒜 : ι → Finset (Finset α)}
    (hext : IsCrossIntersectingSumExtremalTuple k 𝒜) (i : ι) :
    (𝒜 i : Set (Finset α)).Sized k := by
  classical
  rcases hext with ⟨_, ⟨_, x₀, hx₀⟩ | ⟨_, i₀, E, hE, hi₀, hj⟩⟩ |
      ⟨_, ht, i₀, i₁, hne, hsz0, _, _, hi₁⟩ | ⟨_, _, ℬ, hszℬ, _, _, hℬ⟩
  · rw [hx₀ i]
    exact sized_starFamily x₀ k
  · by_cases hi : i = i₀
    · rw [hi, hi₀]
      intro A hA
      exact mem_powersetCard_univ.mp (mem_filter.mp hA).1
    · rw [hj i hi]
      intro A hA
      rw [mem_coe, mem_singleton] at hA
      rwa [hA]
  · have huniv := univ_eq_pair_of_card_eq_two ht hne
    have hmem : i ∈ ({i₀, i₁} : Finset ι) := huniv ▸ mem_univ i
    rcases mem_insert.mp hmem with rfl | hi
    · exact hsz0
    · rw [mem_singleton.mp hi, hi₁]
      intro A hA
      exact mem_powersetCard_univ.mp (mem_sdiff.mp hA).1
  · rw [hℬ i]
    exact hszℬ

/-- When `1 ≤ k`, every family in an extremal tuple
`Finset.IsCrossIntersectingSumExtremalTuple k 𝒜` is nonempty. -/
theorem IsCrossIntersectingSumExtremalTuple.nonempty {ι α : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {k : ℕ} {𝒜 : ι → Finset (Finset α)} (hk : 1 ≤ k)
    (hext : IsCrossIntersectingSumExtremalTuple k 𝒜) (i : ι) : (𝒜 i).Nonempty := by
  classical
  rcases hext with ⟨hgt, ⟨_, x₀, hx₀⟩ | ⟨_, i₀, E, hE, hi₀, hj⟩⟩ |
      ⟨hn, ht, i₀, i₁, hne, hsz0, hpos0, hlt0, hi₁⟩ | ⟨_, _, ℬ, _, _, hcardℬ, hℬ⟩
  · rw [hx₀ i, ← card_pos, card_starFamily x₀ hk]
    exact Nat.choose_pos (by omega)
  · by_cases hi : i = i₀
    · rw [hi, hi₀]
      have hEne : E.Nonempty := card_pos.mp (by omega)
      refine ⟨E, mem_filter.mpr ⟨mem_powersetCard_univ.mpr hE, ?_⟩⟩
      rw [disjoint_self, bot_eq_empty]
      exact hEne.ne_empty
    · rw [hj i hi]
      exact singleton_nonempty E
  · have huniv := univ_eq_pair_of_card_eq_two ht hne
    have hmem : i ∈ ({i₀, i₁} : Finset ι) := huniv ▸ mem_univ i
    rcases mem_insert.mp hmem with rfl | hi
    · exact card_pos.mp hpos0
    · rw [mem_singleton.mp hi, hi₁, ← card_pos, card_powersetCard_sdiff_image_compl hn hsz0]
      omega
  · rw [hℬ i, ← card_pos, hcardℬ]
    exact Nat.choose_pos (by omega)

/-- When `1 ≤ k`, every extremal tuple `Finset.IsCrossIntersectingSumExtremalTuple k 𝒜` is
pairwise cross-intersecting. -/
theorem IsCrossIntersectingSumExtremalTuple.pairwiseCrossIntersecting {ι α : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι] {k : ℕ} {𝒜 : ι → Finset (Finset α)} (hk : 1 ≤ k)
    (hext : IsCrossIntersectingSumExtremalTuple k 𝒜) :
    Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α))) := by
  classical
  rw [Set.pairwiseCrossIntersecting_iff]
  rcases hext with ⟨_, ⟨_, x₀, hx₀⟩ | ⟨_, i₀, E, hE, hi₀, hj⟩⟩ |
      ⟨hn, ht, i₀, i₁, hne, hsz0, _, _, hi₁⟩ | ⟨_, _, ℬ, _, hintℬ, _, hℬ⟩
  · intro i j _ A hA B hB
    rw [hx₀ i] at hA
    rw [hx₀ j] at hB
    exact intersecting_starFamily x₀ k hA hB
  · intro i j hij A hA B hB
    by_cases hi : i = i₀
    · have hj₀ : j ≠ i₀ := hi ▸ hij.symm
      rw [hi, hi₀, mem_coe, mem_filter] at hA
      rw [hj j hj₀, mem_coe, mem_singleton] at hB
      exact hB ▸ hA.2
    · by_cases hj₀ : j = i₀
      · rw [hj i hi, mem_coe, mem_singleton] at hA
        rw [hj₀, hi₀, mem_coe, mem_filter] at hB
        exact fun hdisj ↦ hB.2 (hA ▸ hdisj.symm)
      · rw [hj i hi, mem_coe, mem_singleton] at hA
        rw [hj j hj₀, mem_coe, mem_singleton] at hB
        rw [hA, hB, disjoint_self, bot_eq_empty]
        exact (card_pos.mp (by omega : 0 < #E)).ne_empty
  · have hcross01 : Set.CrossIntersecting (𝒜 i₀ : Set (Finset α))
        (𝒜 i₁ : Set (Finset α)) := by
      intro A hA B hB hdisj
      rw [hi₁, mem_coe, mem_sdiff, mem_powersetCard_univ] at hB
      have hsub : B ⊆ Aᶜ := subset_compl_iff_disjoint_left.mpr hdisj
      have hcardAc : #Aᶜ = k := by
        rw [card_compl, hn, hsz0 hA]
        omega
      have hBeq : B = Aᶜ := eq_of_subset_of_card_le hsub (by rw [hcardAc, hB.1])
      exact hB.2 (mem_image.mpr ⟨A, hA, hBeq.symm⟩)
    have huniv := univ_eq_pair_of_card_eq_two ht hne
    intro i j hij
    have hi : i = i₀ ∨ i = i₁ := by
      simpa using (huniv ▸ mem_univ i : i ∈ ({i₀, i₁} : Finset ι))
    have hj : j = i₀ ∨ j = i₁ := by
      simpa using (huniv ▸ mem_univ j : j ∈ ({i₀, i₁} : Finset ι))
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact (hij (hi.trans hj.symm)).elim
    · rw [hi, hj]
      exact hcross01
    · rw [hi, hj]
      exact hcross01.symm
    · exact (hij (hi.trans hj.symm)).elim
  · intro i j _ A hA B hB
    rw [hℬ i] at hA
    rw [hℬ j] at hB
    exact hintℬ hA hB

/-- Exact converse attainment of Shi–Frankl–Qian (2022), Theorem 1: for `1 ≤ k`, every tuple
satisfying `Finset.IsCrossIntersectingSumExtremalTuple k 𝒜` attains the maximum sum of
cardinalities. -/
theorem IsCrossIntersectingSumExtremalTuple.sum_card_eq {ι α : Type*} [Fintype α]
    [DecidableEq α] [Fintype ι] {k : ℕ} {𝒜 : ι → Finset (Finset α)} (hk : 1 ≤ k)
    (hext : IsCrossIntersectingSumExtremalTuple k 𝒜) :
    ∑ i : ι, #(𝒜 i) =
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1)) := by
  classical
  rcases hext with ⟨_, ⟨hle, x₀, hx₀⟩ | ⟨hle, i₀, E, hE, hi₀, hj⟩⟩ |
      ⟨hn, ht, i₀, i₁, hne, hsz0, _, hlt0, hi₁⟩ | ⟨hn, ht, ℬ, _, _, hcardℬ, hℬ⟩
  · rw [max_eq_right hle]
    calc ∑ i : ι, #(𝒜 i)
        = ∑ _i : ι, (Fintype.card α - 1).choose (k - 1) := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [hx₀ i, card_starFamily x₀ hk]
      _ = Fintype.card ι * (Fintype.card α - 1).choose (k - 1) := by simp
  · rw [max_eq_left hle]
    have hpos_t : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    rw [← add_sum_erase univ (fun i ↦ #(𝒜 i)) (mem_univ i₀), hi₀,
      card_filter_powersetCard_not_disjoint hE]
    have hrest : ∑ j ∈ univ.erase i₀, #(𝒜 j) = Fintype.card ι - 1 := by
      calc ∑ j ∈ univ.erase i₀, #(𝒜 j)
          = ∑ _j ∈ univ.erase i₀, 1 := by
            refine sum_congr rfl fun j hjmem ↦ ?_
            rw [hj j (ne_of_mem_erase hjmem), card_singleton]
        _ = #(univ.erase i₀) := by simp
        _ = Fintype.card ι - 1 := by rw [card_erase_of_mem (mem_univ i₀), card_univ]
    rw [hrest]
    omega
  · have huniv := univ_eq_pair_of_card_eq_two ht hne
    have hsum : ∑ i : ι, #(𝒜 i) = (2 * k).choose k := by
      calc ∑ i : ι, #(𝒜 i)
          = ∑ i ∈ ({i₀, i₁} : Finset ι), #(𝒜 i) := by rw [← huniv]
        _ = #(𝒜 i₀) + #(𝒜 i₁) := sum_pair hne
        _ = #(𝒜 i₀) + ((2 * k).choose k - #(𝒜 i₀)) := by
            rw [hi₁, card_powersetCard_sdiff_image_compl hn hsz0]
        _ = (2 * k).choose k := by omega
    rw [hsum, hn, ht, max_bound_eq_of_card_eq_two_mul hk (by omega),
      ← choose_two_mul_eq_two_mul_choose_pred hk]
  · rw [hn, max_bound_eq_of_card_eq_two_mul hk (by omega)]
    calc ∑ i : ι, #(𝒜 i)
        = ∑ _i : ι, (2 * k - 1).choose (k - 1) := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [hℬ i, hcardℬ]
      _ = Fintype.card ι * (2 * k - 1).choose (k - 1) := by simp

/-- Binomial comparison at `t = 2`: when `1 ≤ k` and `2 * k ≤ n`, two `k`-stars have total size
at most Hilton's cross-intersecting sum bound `n.choose k - (n - k).choose k + 1`. -/
theorem two_mul_choose_pred_le_choose_sub_choose_add_one {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ≤ n) :
    2 * (n - 1).choose (k - 1) ≤ n.choose k - (n - k).choose k + 1 := by
  let x₀ : Fin n := ⟨0, by omega⟩
  let 𝒮 : Finset (Finset (Fin n)) := starFamily x₀ k
  have h𝒮_card : #𝒮 = (n - 1).choose (k - 1) := by
    simpa [𝒮] using card_starFamily x₀ hk
  have h𝒮ne : 𝒮.Nonempty := card_pos.mp (by rw [h𝒮_card]; exact Nat.choose_pos (by omega))
  have hbound := card_add_card_le_of_sized_crossIntersecting hk
    (by simpa using hn) h𝒮ne h𝒮ne (sized_starFamily x₀ k) (sized_starFamily x₀ k)
    (Set.crossIntersecting_self_iff.mpr (intersecting_starFamily x₀ k))
  rw [Fintype.card_fin] at hbound
  change #𝒮 + #𝒮 ≤ _ at hbound
  rw [h𝒮_card, ← two_mul] at hbound
  exact hbound

/-- The `t = 2` case of Shi–Frankl–Qian (2022), proved directly from Hilton's cross-intersecting
sum theorem (`Finset.card_add_card_le_of_sized_crossIntersecting`). -/
theorem sum_card_le_of_pairwiseCrossIntersecting_of_card_eq_two {ι α : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card α)
    (ht : Fintype.card ι = 2) {𝒜 : ι → Finset (Finset α)} (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α)))) :
    ∑ i : ι, #(𝒜 i) ≤
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1)) := by
  classical
  obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  have huniv := univ_eq_pair_of_card_eq_two ht hi₀₁
  have hsum : ∑ i : ι, #(𝒜 i) = #(𝒜 i₀) + #(𝒜 i₁) := by
    calc ∑ i : ι, #(𝒜 i)
        = ∑ i ∈ ({i₀, i₁} : Finset ι), #(𝒜 i) := by rw [← huniv]
      _ = #(𝒜 i₀) + #(𝒜 i₁) := sum_pair hi₀₁
  have hhilton := card_add_card_le_of_sized_crossIntersecting hk hn (hne i₀) (hne i₁)
    (hsz i₀) (hsz i₁) (hcross.crossIntersecting hi₀₁)
  refine (hsum ▸ hhilton).trans ?_
  rw [ht, show (Fintype.card α).choose k - (Fintype.card α - k).choose k + 2 - 1 =
    (Fintype.card α).choose k - (Fintype.card α - k).choose k + 1 by omega]
  exact le_max_left _ _

private lemma subset_powersetCard_sdiff_image_compl_of_crossIntersecting {α : Type*}
    [Fintype α] [DecidableEq α] {k : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (h𝒢 : (𝒢 : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    𝒢 ⊆ univ.powersetCard k \ ℱ.image compl := by
  intro B hB
  rw [mem_sdiff, mem_powersetCard_univ, mem_image]
  refine ⟨h𝒢 hB, ?_⟩
  rintro ⟨A, hA, rfl⟩
  exact hcross hA hB disjoint_compl_right

private lemma card_add_card_le_choose_of_card_eq_two_mul {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hn : Fintype.card α = 2 * k) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α))) :
    #ℱ + #𝒢 ≤ (2 * k).choose k := by
  have hsub := subset_powersetCard_sdiff_image_compl_of_crossIntersecting h𝒢 hcross
  have hle := (card_le_card hsub).trans_eq (card_powersetCard_sdiff_image_compl hn hℱ)
  have hℱ_le : #ℱ ≤ (2 * k).choose k := by
    have hℱsub : ℱ ⊆ univ.powersetCard k := fun A hA ↦ mem_powersetCard_univ.mpr (hℱ hA)
    simpa [hn] using card_le_card hℱsub
  omega

private lemma eq_powersetCard_sdiff_image_compl_of_card_add_eq {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hn : Fintype.card α = 2 * k) {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (h𝒢 : (𝒢 : Set (Finset α)).Sized k)
    (hcross : Set.CrossIntersecting (ℱ : Set (Finset α)) (𝒢 : Set (Finset α)))
    (heq : #ℱ + #𝒢 = (2 * k).choose k) :
    𝒢 = univ.powersetCard k \ ℱ.image compl := by
  refine eq_of_subset_of_card_le
    (subset_powersetCard_sdiff_image_compl_of_crossIntersecting h𝒢 hcross) ?_
  rw [card_powersetCard_sdiff_image_compl hn hℱ]
  omega

private lemma sum_card_add_deficit_le_of_card_eq_two_mul {ι α : Type*} [Fintype ι]
    [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card α = 2 * k)
    (ht : 2 ≤ Fintype.card ι) {𝒜 : ι → Finset (Finset α)} (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α))))
    {i₀ : ι} (hmax : ∀ j : ι, #(𝒜 j) ≤ #(𝒜 i₀)) :
    (∑ i : ι, #(𝒜 i)) +
      (Fintype.card ι - 2) * (#(𝒜 i₀) - (2 * k - 1).choose (k - 1)) ≤
      Fintype.card ι * (2 * k - 1).choose (k - 1) := by
  classical
  set C := (2 * k - 1).choose (k - 1)
  have h2k : (2 * k).choose k = 2 * C := choose_two_mul_eq_two_mul_choose_pred hk
  rcases le_or_gt #(𝒜 i₀) C with hleC | hgtC
  · rw [Nat.sub_eq_zero_of_le hleC, Nat.mul_zero, add_zero]
    calc ∑ i : ι, #(𝒜 i)
        ≤ ∑ _i : ι, C := sum_le_sum fun i _ ↦ (hmax i).trans hleC
      _ = Fintype.card ι * C := by simp
  · set d := #(𝒜 i₀) - C
    have hi₀_eq : #(𝒜 i₀) = C + d := by omega
    have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨j₁, hj₁⟩ := exists_ne i₀
    have hj₁_pos : 1 ≤ #(𝒜 j₁) := card_pos.mpr (hne j₁)
    have hpair1 : #(𝒜 i₀) + #(𝒜 j₁) ≤ 2 * C := by
      rw [← h2k]
      exact card_add_card_le_choose_of_card_eq_two_mul hn (hsz i₀) (hsz j₁)
        (hcross.crossIntersecting hj₁.symm)
    have hd_le : d ≤ C := by omega
    have hsum_le : ∑ i : ι, #(𝒜 i) ≤ (C + d) + (Fintype.card ι - 1) * (C - d) := by
      rw [← add_sum_erase univ (fun i ↦ #(𝒜 i)) (mem_univ i₀), hi₀_eq]
      refine Nat.add_le_add_left ?_ _
      calc ∑ j ∈ univ.erase i₀, #(𝒜 j)
          ≤ ∑ _j ∈ univ.erase i₀, (C - d) := by
            refine sum_le_sum fun j hjmem ↦ ?_
            have hpair := card_add_card_le_choose_of_card_eq_two_mul hn (hsz i₀) (hsz j)
              (hcross.crossIntersecting (ne_of_mem_erase hjmem).symm)
            omega
        _ = (Fintype.card ι - 1) * (C - d) := by
            rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, nsmul_eq_mul,
              Nat.cast_id]
    have halg : ((C + d) + (Fintype.card ι - 1) * (C - d)) + (Fintype.card ι - 2) * d =
        Fintype.card ι * C := by
      have h1 : d + (Fintype.card ι - 2) * d = (Fintype.card ι - 1) * d := by
        calc d + (Fintype.card ι - 2) * d
            = 1 * d + (Fintype.card ι - 2) * d := by rw [one_mul]
          _ = (1 + (Fintype.card ι - 2)) * d := by rw [← Nat.add_mul]
          _ = (Fintype.card ι - 1) * d := by congr 1; omega
      have h2 : (Fintype.card ι - 1) * (C - d) + (Fintype.card ι - 1) * d =
          (Fintype.card ι - 1) * C := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hd_le]
      have h3 : C + (Fintype.card ι - 1) * C = Fintype.card ι * C := by
        calc C + (Fintype.card ι - 1) * C
            = 1 * C + (Fintype.card ι - 1) * C := by rw [one_mul]
          _ = (1 + (Fintype.card ι - 1)) * C := by rw [← Nat.add_mul]
          _ = Fintype.card ι * C := by congr 1; omega
      omega
    exact (Nat.add_le_add_right hsum_le _).trans_eq halg

/-- The `n = 2 * k` upper bound of Shi–Frankl–Qian (2022) for all `t ≥ 2` and `k ≥ 1`. -/
theorem sum_card_le_of_pairwiseCrossIntersecting_of_card_eq_two_mul {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (hn : Fintype.card α = 2 * k) (ht : 2 ≤ Fintype.card ι) {𝒜 : ι → Finset (Finset α)}
    (hne : ∀ i, (𝒜 i).Nonempty) (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α)))) :
    ∑ i : ι, #(𝒜 i) ≤
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀, _, hmax⟩ := exists_max_image univ (fun i ↦ #(𝒜 i)) univ_nonempty
  have hdef := sum_card_add_deficit_le_of_card_eq_two_mul hk hn ht hne hsz hcross
    (fun j ↦ hmax j (mem_univ j))
  rw [hn, max_bound_eq_of_card_eq_two_mul hk ht]
  omega

/-- The `n = 2 * k` equality characterization of Shi–Frankl–Qian (2022) for both `t = 2`
(`Finset.IsComplementPairTuple`) and `t ≥ 3` (`Finset.IsEqualHalfIntersectingTuple`). -/
theorem sum_card_eq_iff_of_card_eq_two_mul {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (hn : Fintype.card α = 2 * k)
    (ht : 2 ≤ Fintype.card ι) {𝒜 : ι → Finset (Finset α)} (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α)))) :
    ∑ i : ι, #(𝒜 i) =
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1)) ↔
      IsCrossIntersectingSumExtremalTuple k 𝒜 := by
  refine ⟨fun heq ↦ ?_, fun hext ↦ hext.sum_card_eq hk⟩
  classical
  set C := (2 * k - 1).choose (k - 1)
  have h2k : (2 * k).choose k = 2 * C := choose_two_mul_eq_two_mul_choose_pred hk
  rw [hn, max_bound_eq_of_card_eq_two_mul hk ht] at heq
  rcases eq_or_lt_of_le ht with ht2 | ht3
  · right; left
    obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    have huniv := univ_eq_pair_of_card_eq_two ht2.symm hi₀₁
    have hpair_eq : #(𝒜 i₀) + #(𝒜 i₁) = (2 * k).choose k := by
      calc #(𝒜 i₀) + #(𝒜 i₁)
          = ∑ i ∈ ({i₀, i₁} : Finset ι), #(𝒜 i) :=
            (sum_pair (f := fun i ↦ #(𝒜 i)) hi₀₁).symm
        _ = ∑ i : ι, #(𝒜 i) := by rw [← huniv]
        _ = (2 * k).choose k := by rw [heq, ← ht2, h2k]
    have hi₁_eq := eq_powersetCard_sdiff_image_compl_of_card_add_eq hn (hsz i₀) (hsz i₁)
      (hcross.crossIntersecting hi₀₁) hpair_eq
    have hpos0 : 0 < #(𝒜 i₀) := card_pos.mpr (hne i₀)
    have hpos1 : 0 < #(𝒜 i₁) := card_pos.mpr (hne i₁)
    have hcard1 := card_powersetCard_sdiff_image_compl hn (hsz i₀)
    rw [← hi₁_eq] at hcard1
    exact ⟨hn, ht2.symm, i₀, i₁, hi₀₁, hsz i₀, hpos0, by omega, hi₁_eq⟩
  · right; right
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀, _, hmax_mem⟩ := exists_max_image univ (fun i ↦ #(𝒜 i)) univ_nonempty
    have hmax : ∀ j : ι, #(𝒜 j) ≤ #(𝒜 i₀) := fun j ↦ hmax_mem j (mem_univ j)
    have hdef := sum_card_add_deficit_le_of_card_eq_two_mul hk hn ht hne hsz hcross hmax
    have hi₀_le : #(𝒜 i₀) ≤ C := by
      by_contra hgt
      have hpos_def : 0 < (Fintype.card ι - 2) * (#(𝒜 i₀) - C) :=
        Nat.mul_pos (by omega) (by omega)
      rw [heq] at hdef
      change Fintype.card ι * C + (Fintype.card ι - 2) * (#(𝒜 i₀) - C) ≤
        Fintype.card ι * C at hdef
      omega
    have hcard_all : ∀ i : ι, #(𝒜 i) = C := by
      have hsum_eq : ∑ i : ι, #(𝒜 i) = ∑ _i : ι, C := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact heq
      exact fun i ↦ (sum_eq_sum_iff_of_le fun j _ ↦ (hmax j).trans hi₀_le).mp hsum_eq i
        (mem_univ i)
    have hsdiff : ∀ ⦃i j : ι⦄, i ≠ j → 𝒜 j = univ.powersetCard k \ (𝒜 i).image compl := by
      intro i j hij
      refine eq_powersetCard_sdiff_image_compl_of_card_add_eq hn (hsz i) (hsz j)
        (hcross.crossIntersecting hij) ?_
      rw [hcard_all i, hcard_all j, h2k, two_mul]
    have hcard_erase1 : 0 < #(univ.erase i₀) := by
      rw [card_erase_of_mem (mem_univ i₀), card_univ]
      omega
    obtain ⟨i₁, hi₁_mem⟩ := card_pos.mp hcard_erase1
    have hi₁₀ : i₁ ≠ i₀ := ne_of_mem_erase hi₁_mem
    have hcard_erase2 : 0 < #((univ.erase i₀).erase i₁) := by
      rw [card_erase_of_mem hi₁_mem, card_erase_of_mem (mem_univ i₀), card_univ]
      omega
    obtain ⟨i₂, hi₂_mem⟩ := card_pos.mp hcard_erase2
    have hi₂₁ : i₂ ≠ i₁ := ne_of_mem_erase hi₂_mem
    have hi₂₀ : i₂ ≠ i₀ := ne_of_mem_erase (mem_of_mem_erase hi₂_mem)
    have h0_eq_1 : 𝒜 i₀ = 𝒜 i₁ :=
      (hsdiff hi₂₀).trans (hsdiff hi₂₁).symm
    have hall_eq : ∀ i : ι, 𝒜 i = 𝒜 i₀ := fun i ↦ by
      by_cases hi : i = i₀
      · rw [hi]
      · exact (hsdiff (Ne.symm hi)).trans ((hsdiff hi₁₀.symm).symm.trans h0_eq_1.symm)
    have hint0 : (𝒜 i₀ : Set (Finset α)).Intersecting := by
      rw [← Set.crossIntersecting_self_iff]
      have hc := hcross.crossIntersecting hi₁₀.symm
      rwa [hall_eq i₁] at hc
    exact ⟨hn, ht3, 𝒜 i₀, hsz i₀, hint0, hcard_all i₀, hall_eq⟩

/-- Rigidity and sum identity for `k = 1`: when `2 ≤ Fintype.card ι`, any tuple of nonempty
`1`-uniform pairwise cross-intersecting families is a common singleton star `{{x₀}}` of total
cardinality `Fintype.card ι`. -/
theorem isCommonStarTuple_and_sum_card_eq_of_pairwiseCrossIntersecting_one {ι α : Type*}
    [Fintype ι] [Fintype α] [DecidableEq α] (ht : 2 ≤ Fintype.card ι)
    {𝒜 : ι → Finset (Finset α)} (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized 1)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α)))) :
    IsCommonStarTuple 1 𝒜 ∧ ∑ i : ι, #(𝒜 i) = Fintype.card ι := by
  obtain ⟨i₀, i₁, hi₀₁⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
  obtain ⟨A₀, hA₀⟩ := hne i₀
  obtain ⟨x₀, rfl⟩ := card_eq_one.mp (hsz i₀ hA₀)
  have hstar1 : starFamily x₀ 1 = {{x₀}} := by
    ext B
    simp only [mem_starFamily, mem_singleton]
    refine ⟨fun ⟨hcard, hx⟩ ↦ ?_, fun hB ↦ by subst hB; simp⟩
    obtain ⟨y, rfl⟩ := card_eq_one.mp hcard
    rw [mem_singleton.mp hx]
  have hother : ∀ j : ι, j ≠ i₀ → 𝒜 j = {{x₀}} := fun j hj ↦ by
    obtain ⟨B₀, hB₀⟩ := hne j
    ext B
    simp only [mem_singleton]
    refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
    · obtain ⟨y, rfl⟩ := card_eq_one.mp (hsz j hB)
      have hnd := hcross.not_disjoint hj.symm hA₀ hB
      rw [disjoint_singleton] at hnd
      rw [not_not.mp hnd]
    · subst hB
      obtain ⟨y, hy⟩ := card_eq_one.mp (hsz j hB₀)
      have hnd := hcross.not_disjoint hj.symm hA₀ hB₀
      rw [hy, disjoint_singleton] at hnd
      have hyx : x₀ = y := not_not.mp hnd
      rwa [hyx, ← hy]
  have hx₀_mem_i₁ : {x₀} ∈ 𝒜 i₁ := by
    rw [hother i₁ hi₀₁.symm]
    exact mem_singleton_self _
  have hi₀_eq : 𝒜 i₀ = {{x₀}} := by
    ext A
    simp only [mem_singleton]
    refine ⟨fun hA ↦ ?_, fun hA ↦ hA ▸ hA₀⟩
    obtain ⟨y, rfl⟩ := card_eq_one.mp (hsz i₀ hA)
    have hnd := hcross.not_disjoint hi₀₁ hA hx₀_mem_i₁
    rw [disjoint_singleton] at hnd
    rw [not_not.mp hnd]
  have hall : ∀ i : ι, 𝒜 i = starFamily x₀ 1 := fun i ↦ by
    rw [hstar1]
    by_cases hi : i = i₀
    · exact hi ▸ hi₀_eq
    · exact hother i hi
  refine ⟨⟨x₀, hall⟩, ?_⟩
  calc ∑ i : ι, #(𝒜 i)
      = ∑ _i : ι, 1 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [hall i, hstar1, card_singleton]
    _ = Fintype.card ι := by simp

/-- The `k = 1` upper bound of Shi–Frankl–Qian (2022), Theorem 1. -/
theorem sum_card_le_of_pairwiseCrossIntersecting_one {ι α : Type*} [Fintype ι] [Fintype α]
    [DecidableEq α] (ht : 2 ≤ Fintype.card ι)
    {𝒜 : ι → Finset (Finset α)} (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized 1)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α)))) :
    ∑ i : ι, #(𝒜 i) ≤
      max ((Fintype.card α).choose 1 - (Fintype.card α - 1).choose 1 + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose 0) := by
  rw [(isCommonStarTuple_and_sum_card_eq_of_pairwiseCrossIntersecting_one ht hne hsz hcross).2]
  simp only [Nat.choose_zero_right, mul_one, le_max_iff]
  right
  exact le_rfl

/-- Hypothesis-sharpness counterexample refuting the Shi–Frankl–Qian sum bound when the
`Nonempty` hypothesis is omitted: on `Fin 6` with `k = 2` and `ι = Fin 2`, taking all `2`-subsets
and `∅` gives `2`-uniform pairwise cross-intersecting families of total size `15 > 10`. -/
theorem exists_pairwiseCrossIntersecting_gt_bound_without_nonempty :
    Nontrivial (Fin 6) ∧
      ∃ 𝒜 : Fin 2 → Finset (Finset (Fin 6)),
        (∀ i, (𝒜 i : Set (Finset (Fin 6))).Sized 2) ∧
        Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset (Fin 6)))) ∧
        ¬ (∀ i, (𝒜 i).Nonempty) ∧
        max ((Fintype.card (Fin 6)).choose 2 - (Fintype.card (Fin 6) - 2).choose 2 +
            Fintype.card (Fin 2) - 1)
          (Fintype.card (Fin 2) * (Fintype.card (Fin 6) - 1).choose (2 - 1)) <
          ∑ i : Fin 2, #(𝒜 i) := by
  let 𝒜₀ : Fin 2 → Finset (Finset (Fin 6)) := fun i ↦
    if i = 0 then univ.powersetCard 2 else ∅
  have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
  refine ⟨inferInstance, 𝒜₀, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · intro A hA
      exact mem_powersetCard_univ.mp hA
    · simp [𝒜₀]
  · rw [Set.pairwiseCrossIntersecting_iff]
    intro i j hij
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact (hij rfl).elim
    · simp [𝒜₀]
    · simp [𝒜₀]
    · exact (hij rfl).elim
  · intro hne
    simpa [𝒜₀] using hne 1
  · have hsum : ∑ i : Fin 2, #(𝒜₀ i) = 15 := by
      rw [huniv, sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      simp only [𝒜₀, ↓reduceIte, card_powersetCard, card_univ, Fintype.card_fin]
      decide
    rw [hsum, Fintype.card_fin, Fintype.card_fin]
    decide

/-- Hypothesis-sharpness counterexample refuting the Shi–Frankl–Qian sum bound when
`2 * k ≤ Fintype.card α` is omitted: on `Fin 3` with `k = 2` (`3 < 2 * 2`) and `ι = Fin 2`,
repeating `univ.powersetCard 2` gives nonempty `2`-uniform pairwise cross-intersecting families
of total size `6 > 4`. -/
theorem exists_pairwiseCrossIntersecting_gt_bound_of_card_lt_two_mul :
    Nontrivial (Fin 3) ∧
      ∃ 𝒜 : Fin 2 → Finset (Finset (Fin 3)),
        (∀ i, (𝒜 i).Nonempty) ∧
        (∀ i, (𝒜 i : Set (Finset (Fin 3))).Sized 2) ∧
        Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset (Fin 3)))) ∧
        max ((Fintype.card (Fin 3)).choose 2 - (Fintype.card (Fin 3) - 2).choose 2 +
            Fintype.card (Fin 2) - 1)
          (Fintype.card (Fin 2) * (Fintype.card (Fin 3) - 1).choose (2 - 1)) <
          ∑ i : Fin 2, #(𝒜 i) := by
  have huniv : (univ : Finset (Fin 2)) = {0, 1} := by decide
  refine ⟨inferInstance, fun _ ↦ univ.powersetCard 2, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [← card_pos, card_powersetCard, card_univ, Fintype.card_fin]
    decide
  · intro _ A hA
    exact mem_powersetCard_univ.mp hA
  · exact (intersecting_powersetCard_of_lt_two_mul (by simp : Fintype.card (Fin 3) < 2 * 2)
      ).pairwiseCrossIntersecting_const
  · rw [huniv, sum_pair (by decide : (0 : Fin 2) ≠ 1), card_powersetCard, card_univ,
      Fintype.card_fin, Fintype.card_fin]
    decide

end StandardAxiomResults

section ShiFranklQianTheorem

private lemma starFamily_injective {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hkn : k < Fintype.card α) {x y : α}
    (heq : starFamily x k = starFamily y k) : x = y := by
  by_contra hxy
  have hcard : k - 1 ≤ #((univ.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩),
      card_erase_of_mem (mem_univ x), card_univ]
    omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard
  have hxS : x ∉ S := fun hx ↦ (mem_erase.mp (mem_of_mem_erase (hSsub hx))).1 rfl
  have hyS : y ∉ S := fun hy ↦ (mem_erase.mp (hSsub hy)).1 rfl
  have hmem_x : insert x S ∈ starFamily x k :=
    mem_starFamily.mpr ⟨by rw [card_insert_of_notMem hxS, hScard]; omega, mem_insert_self x S⟩
  rw [heq, mem_starFamily] at hmem_x
  rcases mem_insert.mp hmem_x.2 with rfl | hy
  · exact hxy rfl
  · exact hyS hy

private lemma filter_not_disjoint_eq_imp_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k < Fintype.card α) {E₁ E₂ : Finset α} (hE₁ : #E₁ = k) (hE₂ : #E₂ = k)
    (heq : (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E₁) =
      (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E₂)) : E₁ = E₂ := by
  by_contra hne
  have hdiff : (E₂ \ E₁).Nonempty := sdiff_nonempty.mpr fun hsub ↦
    hne (eq_of_subset_of_card_le hsub (by rw [hE₁, hE₂])).symm
  obtain ⟨y, hy⟩ := hdiff
  obtain ⟨hyE₂, hyE₁⟩ := mem_sdiff.mp hy
  have hcard : k - 1 ≤ #(E₁ᶜ.erase y) := by
    rw [card_erase_of_mem (mem_compl.mpr hyE₁), card_compl, hE₁]
    omega
  obtain ⟨S, hSsub, hScard⟩ := exists_subset_card_eq hcard
  have hyS : y ∉ S := fun h ↦ (mem_erase.mp (hSsub h)).1 rfl
  have hAcard : #(insert y S) = k := by rw [card_insert_of_notMem hyS, hScard]; omega
  have hA_mem₂ : insert y S ∈ (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E₂) := by
    refine mem_filter.mpr ⟨mem_powersetCard_univ.mpr hAcard, fun hdisj ↦ ?_⟩
    exact Finset.disjoint_left.mp hdisj (mem_insert_self y S) hyE₂
  rw [← heq, mem_filter] at hA_mem₂
  refine hA_mem₂.2 (Finset.disjoint_left.mpr fun z hz hzE₁ ↦ ?_)
  rcases mem_insert.mp hz with rfl | hzS
  · exact hyE₁ hzE₁
  · exact (mem_compl.mp (mem_of_mem_erase (hSsub hzS))) hzE₁

private lemma sum_card_le_add_mul_of_max_erase {ι α : Type*} [Fintype ι] [DecidableEq ι]
    {𝒜 : ι → Finset (Finset α)} {i₀ i₁ : ι}
    (hmax₁ : ∀ j ∈ univ.erase i₀, #(𝒜 j) ≤ #(𝒜 i₁)) :
    ∑ i : ι, #(𝒜 i) ≤ #(𝒜 i₀) + (Fintype.card ι - 1) * #(𝒜 i₁) := by
  rw [← add_sum_erase univ (fun i ↦ #(𝒜 i)) (mem_univ i₀)]
  refine Nat.add_le_add_left ?_ _
  calc ∑ j ∈ univ.erase i₀, #(𝒜 j)
      ≤ ∑ _j ∈ univ.erase i₀, #(𝒜 i₁) := sum_le_sum hmax₁
    _ = (Fintype.card ι - 1) * #(𝒜 i₁) := by
        rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, smul_eq_mul]

private lemma choose_sub_add_pred_eq {n k t : ℕ} (ht : 1 ≤ t) :
    n.choose k - (n - k).choose k + (t - 1) = n.choose k - (n - k).choose k + t - 1 := by
  omega

/-- **Shi–Frankl–Qian Multi-Family Cross-Intersecting Sum Bound**
(C. Shi, P. Frankl, and J. Qian, *On non-empty cross-intersecting families*, Combinatorica **42**
(2022), 1513–1525, Theorem 1): if `1 ≤ k`, `2 * k ≤ Fintype.card α`, `2 ≤ Fintype.card ι`, and
`𝒜 : ι → Finset (Finset α)` is an indexed tuple of nonempty `k`-uniform pairwise
cross-intersecting families, then
`∑ i, #(𝒜 i) ≤ max (n.choose k - (n - k).choose k + t - 1) (t * (n - 1).choose (k - 1))`
where `n = Fintype.card α` and `t = Fintype.card ι`. -/
theorem sum_card_le_of_pairwiseCrossIntersecting
    {ι : Type*} {α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card α) (ht : 2 ≤ Fintype.card ι)
    {𝒜 : ι → Finset (Finset α)}
    (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α)))) :
    ∑ i : ι, #(𝒜 i) ≤
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1)) := by
  classical
  rcases eq_or_lt_of_le hn with hn_eq | hn_lt
  · exact sum_card_le_of_pairwiseCrossIntersecting_of_card_eq_two_mul hk hn_eq.symm ht hne hsz
      hcross
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀, _, hmax₀⟩ := exists_max_image univ (fun i ↦ #(𝒜 i)) univ_nonempty
    rcases le_or_gt #(𝒜 i₀) ((Fintype.card α - 1).choose (k - 1)) with hle | hgt
    · refine le_trans ?_ (le_max_right _ _)
      calc ∑ i : ι, #(𝒜 i)
          ≤ ∑ _i : ι, (Fintype.card α - 1).choose (k - 1) :=
            sum_le_sum fun i _ ↦ (hmax₀ i (mem_univ i)).trans hle
        _ = Fintype.card ι * (Fintype.card α - 1).choose (k - 1) := by simp
    · have herase_ne : (univ.erase i₀).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_univ i₀), card_univ]
        omega
      obtain ⟨i₁, hi₁_mem, hmax₁⟩ := exists_max_image (univ.erase i₀) (fun j ↦ #(𝒜 j)) herase_ne
      have hi₁₀ : i₁ ≠ i₀ := ne_of_mem_erase hi₁_mem
      have hle₁ : #(𝒜 i₁) ≤ (Fintype.card α - 1).choose (k - 1) := by
        by_contra hgt₁
        push Not at hgt₁
        exact not_choose_pred_lt_of_crossIntersecting hn (hsz i₀) (hsz i₁)
          (hcross.crossIntersecting hi₁₀.symm) ⟨hgt, hgt₁⟩
      have hsum_le := sum_card_le_add_mul_of_max_erase hmax₁
      have hw := card_add_mul_card_le_of_crossIntersecting (c := Fintype.card ι - 1)
        hk hn_lt (by omega) (hsz i₀) (hsz i₁) (hcross.crossIntersecting hi₁₀.symm) (hne i₁) hle₁
      rw [choose_sub_add_pred_eq (by omega : 1 ≤ Fintype.card ι),
        Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card ι)] at hw
      exact hsum_le.trans hw

/-- `[DecidableEq α]`-free **Shi–Frankl–Qian Multi-Family Cross-Intersecting Sum Bound** phrased
via `Set.PairwiseCrossIntersecting` on coerced `Set α` images. -/
theorem sum_card_le_of_pairwiseCrossIntersecting_coe
    {ι : Type*} {α : Type*} [Fintype ι] [Fintype α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card α) (ht : 2 ≤ Fintype.card ι)
    {𝒜 : ι → Finset (Finset α)}
    (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting
      (fun i ↦ (((↑) : Finset α → Set α) '' (𝒜 i : Set (Finset α))))) :
    ∑ i : ι, #(𝒜 i) ≤
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1)) := by
  classical
  exact sum_card_le_of_pairwiseCrossIntersecting hk hn ht hne hsz
    (pairwiseCrossIntersecting_image_coe.mp hcross)

/-- **Shi–Frankl–Qian Extremal Uniqueness Theorem** (forward necessity direction of C. Shi,
P. Frankl, and J. Qian, *On non-empty cross-intersecting families*, Combinatorica **42** (2022),
1513–1525, Theorem 1): if `1 ≤ k`, `2 * k ≤ Fintype.card α`, `2 ≤ Fintype.card ι`, and
`𝒜 : ι → Finset (Finset α)` is an indexed tuple of nonempty `k`-uniform pairwise
cross-intersecting families attaining the maximum cardinality sum, then
`Finset.IsCrossIntersectingSumExtremalTuple k 𝒜` holds. -/
theorem sum_card_eq_of_pairwiseCrossIntersecting_only_if
    {ι : Type*} {α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card α) (ht : 2 ≤ Fintype.card ι)
    {𝒜 : ι → Finset (Finset α)}
    (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α))))
    (heq : ∑ i : ι, #(𝒜 i) =
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1))) :
    IsCrossIntersectingSumExtremalTuple k 𝒜 := by
  classical
  rcases eq_or_lt_of_le hn with hn_eq | hn_lt
  · exact (sum_card_eq_iff_of_card_eq_two_mul hk hn_eq.symm ht hne hsz hcross).mp heq
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · obtain ⟨hstar, _⟩ :=
        isCommonStarTuple_and_sum_card_eq_of_pairwiseCrossIntersecting_one ht hne hsz hcross
      refine Or.inl ⟨hn_lt, Or.inl ⟨?_, hstar⟩⟩
      simp only [Nat.choose_one_right, Nat.sub_self, Nat.choose_zero_right, mul_one]
      omega
    · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨i₀, _, hmax₀⟩ := exists_max_image univ (fun i ↦ #(𝒜 i)) univ_nonempty
      have herase_ne : (univ.erase i₀).Nonempty := by
        rw [← card_pos, card_erase_of_mem (mem_univ i₀), card_univ]
        omega
      obtain ⟨i₁, hi₁_mem, hmax₁⟩ := exists_max_image (univ.erase i₀) (fun j ↦ #(𝒜 j)) herase_ne
      have hi₁₀ : i₁ ≠ i₀ := ne_of_mem_erase hi₁_mem
      rcases le_or_gt #(𝒜 i₀) ((Fintype.card α - 1).choose (k - 1)) with hle | hgt
      · have hsum_le : ∑ i : ι, #(𝒜 i) ≤ Fintype.card ι * (Fintype.card α - 1).choose (k - 1) := by
          calc ∑ i : ι, #(𝒜 i)
              ≤ ∑ _i : ι, (Fintype.card α - 1).choose (k - 1) :=
                sum_le_sum fun i _ ↦ (hmax₀ i (mem_univ i)).trans hle
            _ = Fintype.card ι * (Fintype.card α - 1).choose (k - 1) := by simp
        have hdom : (Fintype.card α).choose k - (Fintype.card α - k).choose k +
            Fintype.card ι - 1 ≤ Fintype.card ι * (Fintype.card α - 1).choose (k - 1) := by
          have := le_max_left
            ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
            (Fintype.card ι * (Fintype.card α - 1).choose (k - 1))
          omega
        have hsum_eq : ∑ i : ι, #(𝒜 i) = ∑ _i : ι, (Fintype.card α - 1).choose (k - 1) := by
          rw [sum_const, card_univ, smul_eq_mul, heq, max_eq_right hdom]
        have hcard_all : ∀ i : ι, #(𝒜 i) = (Fintype.card α - 1).choose (k - 1) := fun i ↦
          (sum_eq_sum_iff_of_le fun j _ ↦ (hmax₀ j (mem_univ j)).trans hle).mp hsum_eq i
            (mem_univ i)
        obtain ⟨x₀, hi₀_star, _⟩ := exists_eq_starFamily_of_crossIntersecting_of_add_lt_univ
          hk2 hk2 (by omega) (hsz i₀) (hsz i₁) (hcross.crossIntersecting hi₁₀.symm)
          (hcard_all i₀) (hcard_all i₁)
        refine Or.inl ⟨hn_lt, Or.inl ⟨hdom, x₀, fun j ↦ ?_⟩⟩
        by_cases hj : j = i₀
        · exact hj ▸ hi₀_star
        · obtain ⟨xj, hi₀_xj, hj_xj⟩ := exists_eq_starFamily_of_crossIntersecting_of_add_lt_univ
            hk2 hk2 (by omega) (hsz i₀) (hsz j) (hcross.crossIntersecting (Ne.symm hj))
            (hcard_all i₀) (hcard_all j)
          have hxe : xj = x₀ := starFamily_injective hk (by omega) (hi₀_xj.symm.trans hi₀_star)
          exact hxe ▸ hj_xj
      · have hle₁ : #(𝒜 i₁) ≤ (Fintype.card α - 1).choose (k - 1) := by
          by_contra hgt₁
          push Not at hgt₁
          exact not_choose_pred_lt_of_crossIntersecting hn (hsz i₀) (hsz i₁)
            (hcross.crossIntersecting hi₁₀.symm) ⟨hgt, hgt₁⟩
        have hsum_le := sum_card_le_add_mul_of_max_erase hmax₁
        have hw := card_add_mul_card_le_of_crossIntersecting (c := Fintype.card ι - 1)
          hk hn_lt (by omega) (hsz i₀) (hsz i₁) (hcross.crossIntersecting hi₁₀.symm) (hne i₁) hle₁
        have hsub_eq : (Fintype.card α).choose k - (Fintype.card α - k).choose k +
            (Fintype.card ι - 1) =
            (Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1 :=
          choose_sub_add_pred_eq (by omega)
        have hadd_eq : Fintype.card ι - 1 + 1 = Fintype.card ι := Nat.sub_add_cancel (by omega)
        have hpair_eq : #(𝒜 i₀) + (Fintype.card ι - 1) * #(𝒜 i₁) =
            max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + (Fintype.card ι - 1))
              ((Fintype.card ι - 1 + 1) * (Fintype.card α - 1).choose (k - 1)) := by
          apply le_antisymm hw
          rw [hsub_eq, hadd_eq, ← heq]
          exact hsum_le
        rcases card_eq_one_or_choose_pred_of_card_add_mul_card_eq (c := Fintype.card ι - 1)
            hk hn_lt (by omega) (hsz i₀) (hsz i₁) (hcross.crossIntersecting hi₁₀.symm)
            (hne i₁) hle₁ hpair_eq with
            ⟨hcard₁, hcard₀, hdom'⟩ | ⟨_, hcard₀, _⟩
        · rw [hsub_eq, hadd_eq] at hdom'
          obtain ⟨E₀, hE₀_eq⟩ := card_eq_one.mp hcard₁
          have hE₀_card : #E₀ = k := hsz i₁ (by rw [hE₀_eq]; exact mem_singleton_self E₀)
          have hcover : ∀ {j : ι} {E : Finset α}, j ≠ i₀ → 𝒜 j = {E} →
              𝒜 i₀ = (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E) := by
            intro j E hj hEj
            have hE_card : #E = k := hsz j (by rw [hEj]; exact mem_singleton_self E)
            refine eq_of_subset_of_card_le (fun A hA ↦ ?_) ?_
            · refine mem_filter.mpr ⟨mem_powersetCard_univ.mpr (hsz i₀ hA), ?_⟩
              exact hcross.not_disjoint (Ne.symm hj) hA (by rw [hEj]; exact mem_singleton_self E)
            · rw [card_filter_powersetCard_not_disjoint hE_card, hcard₀]
          have hi₀_eq : 𝒜 i₀ = (univ.powersetCard k).filter (fun A ↦ ¬ Disjoint A E₀) :=
            hcover hi₁₀ hE₀_eq
          refine Or.inl ⟨hn_lt, Or.inr ⟨hdom', i₀, E₀, hE₀_card, hi₀_eq, fun j hj ↦ ?_⟩⟩
          have hj_card : #(𝒜 j) = 1 := by
            have hpos : 1 ≤ #(𝒜 j) := card_pos.mpr (hne j)
            have hle_j : #(𝒜 j) ≤ #(𝒜 i₁) := hmax₁ j (mem_erase.mpr ⟨hj, mem_univ j⟩)
            omega
          obtain ⟨E, hE_eq⟩ := card_eq_one.mp hj_card
          have hE_card : #E = k := hsz j (by rw [hE_eq]; exact mem_singleton_self E)
          have hE_eq_E₀ : E = E₀ := filter_not_disjoint_eq_imp_eq hk hn_lt hE_card hE₀_card
            ((hcover hj hE_eq).symm.trans hi₀_eq)
          exact hE_eq_E₀ ▸ hE_eq
        · omega

/-- Full bidirectional equality characterization for Shi–Frankl–Qian (2022), Theorem 1: for
`1 ≤ k`, `2 * k ≤ Fintype.card α`, `2 ≤ Fintype.card ι`, and nonempty `k`-uniform pairwise
cross-intersecting families `𝒜`, the sum `∑ i, #(𝒜 i)` attains the maximum bound if and only if
`Finset.IsCrossIntersectingSumExtremalTuple k 𝒜` holds. -/
theorem sum_card_eq_iff_isCrossIntersectingSumExtremalTuple
    {ι : Type*} {α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (hn : 2 * k ≤ Fintype.card α) (ht : 2 ≤ Fintype.card ι)
    {𝒜 : ι → Finset (Finset α)}
    (hne : ∀ i, (𝒜 i).Nonempty)
    (hsz : ∀ i, (𝒜 i : Set (Finset α)).Sized k)
    (hcross : Set.PairwiseCrossIntersecting (fun i ↦ (𝒜 i : Set (Finset α)))) :
    ∑ i : ι, #(𝒜 i) =
      max ((Fintype.card α).choose k - (Fintype.card α - k).choose k + Fintype.card ι - 1)
        (Fintype.card ι * (Fintype.card α - 1).choose (k - 1)) ↔
      IsCrossIntersectingSumExtremalTuple k 𝒜 :=
  ⟨sum_card_eq_of_pairwiseCrossIntersecting_only_if hk hn ht hne hsz hcross,
   fun hext ↦ hext.sum_card_eq hk⟩

end ShiFranklQianTheorem

end Finset
