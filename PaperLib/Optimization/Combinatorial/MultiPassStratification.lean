module

public import PaperLib.Optimization.Combinatorial.AbcdStratification
public import PaperLib.Order.Partition.Coarsening
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Multi-Pass Fiber-Partition Stratification and Product Hierarchies

Combinatorial and lattice-theoretic foundations for multi-pass Tier-A stratification across finite
kernel partitions (`Finpartition.ker`) and refinement hierarchies over joint attribute partitions:

1. **Multi-pass fiber-partition stratification (`Optimization.sliceWeights`,
   `Optimization.sliceTierASet`, `Optimization.IsSliceUnderRepresented`,
   `Optimization.partitionTierAPass`, `Optimization.multiPassTierASet`)**: fiber restriction via
   `Finset.orderEmbOfFin`, local Tier-A weight guarantee `Optimization.sum_sliceTierASet_ge`,
   elimination of under-representation across all visited `(Finpartition.ker dim).parts`,
   invariance of adequately represented slices, and strict growth on under-represented slices.
2. **Multi-dimension product hierarchy refinement (`Optimization.ker_inf_eq_ker_prod`,
   `Optimization.card_partitionTierAPass_le_of_le`,
   `Optimization.tierA_union_passes_le_intersection`)**:
   identification of `Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂` with the paired kernel
   partition, refinement cardinality monotonicity for `Q ≤ P` on antitone nonnegative weights,
   sequential two-pass union domination, limiting-case full promotion when
   `Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥`, and explicit separation and sharpness
   witnesses.

## Main declarations

- **Fiber restriction and local Tier-A sets**: `Optimization.sliceWeights`,
  `Optimization.sliceWeights_def`, `Optimization.sliceWeights_apply`,
  `Optimization.sum_sliceWeights`, `Optimization.prefixSum_sliceWeights_eq_sum_filter`,
  `Optimization.sliceWeights_antitone`, `Optimization.sliceWeights_nonneg`,
  `Optimization.sliceTierASet`, `Optimization.sliceTierASet_def`,
  `Optimization.sliceTierASet_subset`, `Optimization.mem_sliceTierASet_iff`,
  `Optimization.mem_sliceTierASet_iff_share`, `Optimization.sliceTierASet_univ`,
  `Optimization.sum_sliceTierASet_ge`.
- **Under-representation and multi-pass operators**: `Optimization.IsSliceUnderRepresented`,
  `Optimization.isSliceUnderRepresented_def`, `Optimization.isSliceUnderRepresented_iff`,
  `Optimization.isSliceUnderRepresented_iff_div`,
  `Optimization.not_isSliceUnderRepresented_of_subset`,
  `Optimization.not_isSliceUnderRepresented_sliceTierASet`, `Optimization.partitionTierAPass`,
  `Optimization.mem_partitionTierAPass_iff`, `Optimization.subset_partitionTierAPass`,
  `Optimization.tierA_inter_slice_eq_of_not_underRepresented`,
  `Optimization.not_isSliceUnderRepresented_partitionTierAPass`, `Optimization.multiPassTierASet`,
  `Optimization.multiPassTierASet_def`, `Optimization.multiPassTierASet_nil`,
  `Optimization.multiPassTierASet_cons`, `Optimization.multiPassTierASet_append`,
  `Optimization.subset_multiPassTierASet`,
  `Optimization.not_isSliceUnderRepresented_multiPassTierASet`,
  `Optimization.not_isSliceUnderRepresented_multiPassTierASet_ker`,
  `Optimization.tierA_inter_slice_ssubset_of_underRepresented`.
- **Product-hierarchy refinement and witnesses**: `Optimization.ker_inf_eq_ker_prod`,
  `Optimization.ker_inf_eq_bot_iff`, `Optimization.card_parts_ker_lt_of_inf_lt`,
  `Optimization.card_partitionTierAPass_le_of_le`, `Optimization.card_singlePass_le_intersection`,
  `Optimization.multiPassTierASet_two_le_union`, `Optimization.intersection_eq_univ_of_eq_bot`,
  `Optimization.tierA_union_passes_le_intersection`,
  `Optimization.exists_intersection_strictly_more_tierA_than_sequential`,
  `Optimization.exists_non_injective_union_passes_not_le_intersection`.

## References

* Vikram Govindan, Wei Xie, *On the Stratification of Product Portfolios*, arXiv:2106.02917
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Optimization

/-! ### 1. Multi-pass fiber-partition stratification (`Finpartition.ker`) -/

section MultiPassStratification

/-- Fiber restriction of a weight vector `w : Fin n → ℝ` to a slice `S : Finset (Fin n)`, ordered
by the canonical increasing embedding `S.orderEmbOfFin rfl : Fin S.card ↪o Fin n`. -/
noncomputable def sliceWeights {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    Fin S.card → ℝ :=
  w ∘ S.orderEmbOfFin rfl

/-- Definitional formula for `Optimization.sliceWeights`. -/
theorem sliceWeights_def {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    sliceWeights w S = w ∘ S.orderEmbOfFin rfl := by rfl

@[simp, grind =]
theorem sliceWeights_apply {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) (j : Fin S.card) :
    sliceWeights w S j = w (S.orderEmbOfFin rfl j) := by rfl

/-- Total weight of `sliceWeights w S` equals `∑ i ∈ S, w i`. -/
theorem sum_sliceWeights {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n)) :
    ∑ j : Fin S.card, sliceWeights w S j = ∑ i ∈ S, w i := by
  have hmap : Finset.univ.map (S.orderEmbOfFin rfl).toEmbedding = S :=
    Finset.map_orderEmbOfFin_univ S rfl
  conv_rhs => rw [← hmap, Finset.sum_map]
  rfl

/-- Prefix sum of length `k` on `sliceWeights w S` equals the sum of `w` over the first `k`
elements of `S` in increasing index order. -/
theorem prefixSum_sliceWeights_eq_sum_filter {n : ℕ} (w : Fin n → ℝ) (S : Finset (Fin n))
    (j : Fin S.card) :
    TauCeti.prefixSum j (sliceWeights w S) =
      ∑ i ∈ S with i < S.orderEmbOfFin rfl j, w i := by
  rw [TauCeti.prefixSum_def]
  have hbij :
      (Finset.univ.filter fun m : Fin S.card ↦ (m : ℕ) < (j : ℕ)).map
          (S.orderEmbOfFin rfl).toEmbedding =
        S.filter (· < S.orderEmbOfFin rfl j) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem S rfl m,
        (S.orderEmbOfFin rfl).lt_iff_lt.mpr (Fin.lt_def.mpr hm)⟩
    · rintro ⟨hiS, hij⟩
      have hrange : i ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hiS
      obtain ⟨m, rfl⟩ := hrange
      exact ⟨m, Fin.lt_def.mp ((S.orderEmbOfFin rfl).lt_iff_lt.mp hij), rfl⟩
  rw [← hbij, Finset.sum_map]
  rfl

/-- Fiber restriction preserves antitonicity of weights. -/
theorem sliceWeights_antitone {n : ℕ} {w : Fin n → ℝ} (hw : Antitone w) (S : Finset (Fin n)) :
    Antitone (sliceWeights w S) :=
  hw.comp_monotone (S.orderEmbOfFin rfl).monotone

/-- Fiber restriction preserves nonnegativity of weights. -/
theorem sliceWeights_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (S : Finset (Fin n)) (j : Fin S.card) :
    0 ≤ sliceWeights w S j :=
  hw (S.orderEmbOfFin rfl j)

/-- Local Tier-A item set within slice `S : Finset (Fin n)` at threshold `ta`: items of `S`
whose local preceding cumulative share in `sliceWeights w S` is strictly less than `ta`. -/
noncomputable def sliceTierASet {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin S.card ↦ prefixShare (sliceWeights w S) j < ta).map
    (S.orderEmbOfFin rfl).toEmbedding

/-- Definitional formula for `Optimization.sliceTierASet`. -/
theorem sliceTierASet_def {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (S : Finset (Fin n)) :
    sliceTierASet w ta S =
      (Finset.univ.filter fun j : Fin S.card ↦ prefixShare (sliceWeights w S) j < ta).map
        (S.orderEmbOfFin rfl).toEmbedding := by rfl

/-- Every local Tier-A item of slice `S` belongs to `S`. -/
theorem sliceTierASet_subset {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (S : Finset (Fin n)) :
    sliceTierASet w ta S ⊆ S := by
  intro i hi
  rw [sliceTierASet_def, Finset.mem_map] at hi
  obtain ⟨j, _, rfl⟩ := hi
  exact Finset.orderEmbOfFin_mem S rfl j

/-- Membership in `Optimization.sliceTierASet w ta S` expressed via `S.orderEmbOfFin`. -/
theorem mem_sliceTierASet_iff {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (S : Finset (Fin n))
    (i : Fin n) :
    i ∈ sliceTierASet w ta S ↔
      ∃ j : Fin S.card, S.orderEmbOfFin rfl j = i ∧ prefixShare (sliceWeights w S) j < ta := by
  rw [sliceTierASet_def, Finset.mem_map]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  tauto

/-- Order-embedding-free membership characterization of `Optimization.sliceTierASet w ta S`:
`i ∈ sliceTierASet w ta S ↔ i ∈ S ∧ (∑ m ∈ S with m < i, w m) / (∑ m ∈ S, w m) < ta`
(using Lean's division convention `x / 0 = 0` when `∑ m ∈ S, w m = 0`). -/
theorem mem_sliceTierASet_iff_share {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (S : Finset (Fin n))
    (i : Fin n) :
    i ∈ sliceTierASet w ta S ↔
      i ∈ S ∧ (∑ m ∈ S with m < i, w m) / (∑ m ∈ S, w m) < ta := by
  rw [mem_sliceTierASet_iff]
  constructor
  · rintro ⟨j, rfl, hj⟩
    refine ⟨Finset.orderEmbOfFin_mem S rfl j, ?_⟩
    rwa [prefixShare_def, sum_sliceWeights, prefixSum_sliceWeights_eq_sum_filter] at hj
  · rintro ⟨hiS, hi⟩
    have hrange : i ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hiS
    obtain ⟨j, rfl⟩ := hrange
    refine ⟨j, rfl, ?_⟩
    rwa [prefixShare_def, sum_sliceWeights, prefixSum_sliceWeights_eq_sum_filter]

/-- On `Finset.univ`, `sliceTierASet w ta Finset.univ` coincides with the global Tier-A set
`{i : Fin n | prefixShare w i < ta}`. -/
theorem sliceTierASet_univ {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) :
    sliceTierASet w ta Finset.univ =
      Finset.univ.filter fun i : Fin n ↦ prefixShare w i < ta := by
  ext i
  simp only [mem_sliceTierASet_iff_share, Finset.mem_univ, true_and, Finset.mem_filter,
    prefixShare_def, TauCeti.prefixSum_def, Fin.lt_def]

private lemma sum_sliceTierASet_eq {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (S : Finset (Fin n)) :
    ∑ i ∈ sliceTierASet w ta S, w i =
      ∑ j ∈ Finset.univ.filter (fun j : Fin S.card ↦ prefixShare (sliceWeights w S) j < ta),
        sliceWeights w S j := by
  rw [sliceTierASet_def, Finset.sum_map]
  rfl

/-- **Slice Tier-A weight guarantee**: for any slice `S : Finset (Fin n)` with nonnegative weights
and `ta ≤ 1`, the total weight of `sliceTierASet w ta S` is at least `ta * ∑ i ∈ S, w i`. -/
theorem sum_sliceTierASet_ge {n : ℕ} (w : Fin n → ℝ) {ta : ℝ} {S : Finset (Fin n)}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hta : ta ≤ 1) :
    ta * ∑ i ∈ S, w i ≤ ∑ i ∈ sliceTierASet w ta S, w i := by
  have hwS : ∀ j : Fin S.card, 0 ≤ sliceWeights w S j :=
    fun j ↦ hw _ (Finset.orderEmbOfFin_mem S rfl j)
  have hsum_nonneg : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg hw
  rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
  · rw [← hzero, mul_zero]
    exact Finset.sum_nonneg fun i hi ↦ hw i (sliceTierASet_subset w ta S hi)
  · have hposS : 0 < ∑ j : Fin S.card, sliceWeights w S j := by rwa [sum_sliceWeights]
    have hshare := sum_tierA_div_sum_ge (sliceWeights w S) ta ta hwS hposS hta
    simp only [abcdClassify_eq_tierA_iff] at hshare
    rw [← sum_sliceTierASet_eq, sum_sliceWeights, le_div_iff₀ hpos] at hshare
    exact hshare

/-- A slice `S : Finset (Fin n)` is *under-represented* by a Tier-A set `T : Finset (Fin n)` at
threshold `ta` under weight vector `w` when the Tier-A weight inside `S` is strictly less than
`ta * ∑ i ∈ S, w i`. -/
def IsSliceUnderRepresented {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (T S : Finset (Fin n)) : Prop :=
  ∑ i ∈ T ∩ S, w i < ta * ∑ i ∈ S, w i

/-- Definitional formula for `Optimization.IsSliceUnderRepresented`. -/
theorem isSliceUnderRepresented_def {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (T S : Finset (Fin n)) :
    IsSliceUnderRepresented w ta T S = (∑ i ∈ T ∩ S, w i < ta * ∑ i ∈ S, w i) := by rfl

@[simp, grind =]
theorem isSliceUnderRepresented_iff {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (T S : Finset (Fin n)) :
    IsSliceUnderRepresented w ta T S ↔ ∑ i ∈ T ∩ S, w i < ta * ∑ i ∈ S, w i := by rfl

/-- Ratio characterization of `Optimization.IsSliceUnderRepresented` when `0 < ∑ i ∈ S, w i`. -/
theorem isSliceUnderRepresented_iff_div {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (T S : Finset (Fin n)) (hsum : 0 < ∑ i ∈ S, w i) :
    IsSliceUnderRepresented w ta T S ↔ (∑ i ∈ T ∩ S, w i) / (∑ i ∈ S, w i) < ta := by
  rw [isSliceUnderRepresented_iff, div_lt_iff₀ hsum]

/-- Any superset `T` of `sliceTierASet w ta S` eliminates under-representation on `S` whenever `w`
is nonnegative on `S` and `ta ≤ 1`. -/
theorem not_isSliceUnderRepresented_of_subset {n : ℕ} (w : Fin n → ℝ) {ta : ℝ}
    {T S : Finset (Fin n)} (hw : ∀ i ∈ S, 0 ≤ w i) (hta : ta ≤ 1)
    (hsub : sliceTierASet w ta S ⊆ T) :
    ¬ IsSliceUnderRepresented w ta T S := by
  rw [isSliceUnderRepresented_iff, not_lt]
  have hsub' : sliceTierASet w ta S ⊆ T ∩ S :=
    Finset.subset_inter hsub (sliceTierASet_subset w ta S)
  exact (sum_sliceTierASet_ge w hw hta).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun i hi _ ↦
      hw i (Finset.mem_inter.mp hi).2)

/-- `sliceTierASet w ta S` itself is never under-represented on `S`. -/
theorem not_isSliceUnderRepresented_sliceTierASet {n : ℕ} (w : Fin n → ℝ) {ta : ℝ}
    (S : Finset (Fin n)) (hw : ∀ i ∈ S, 0 ≤ w i) (hta : ta ≤ 1) :
    ¬ IsSliceUnderRepresented w ta (sliceTierASet w ta S) S :=
  not_isSliceUnderRepresented_of_subset w hw hta subset_rfl

/-- Single stratification pass across all blocks `S ∈ P.parts` of a finite partition `P` of
`Finset.univ`: adjoins `sliceTierASet w ta S` for every slice `S ∈ P.parts` that is
under-represented by `T`. -/
noncomputable def partitionTierAPass {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (T : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact T ∪ (P.parts.filter fun S ↦ IsSliceUnderRepresented w ta T S).biUnion
    (sliceTierASet w ta)

/-- Membership characterization for `Optimization.partitionTierAPass`. -/
theorem mem_partitionTierAPass_iff {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (T : Finset (Fin n)) (i : Fin n) :
    i ∈ partitionTierAPass w ta P T ↔
      i ∈ T ∨ ∃ S ∈ P.parts, IsSliceUnderRepresented w ta T S ∧ i ∈ sliceTierASet w ta S := by
  classical
  change i ∈ T ∪ (P.parts.filter fun S ↦ IsSliceUnderRepresented w ta T S).biUnion
    (sliceTierASet w ta) ↔ _
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
  tauto

/-- `partitionTierAPass` is inflationary: `T ⊆ partitionTierAPass w ta P T`. -/
theorem subset_partitionTierAPass {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (T : Finset (Fin n)) :
    T ⊆ partitionTierAPass w ta P T := fun _ hi ↦
  (mem_partitionTierAPass_iff w ta P T _).mpr (Or.inl hi)

/-- **Invariance of adequately represented slices**: if `S ∈ P.parts` is not under-represented by
`T`, then a pass over `P` leaves `T ∩ S` unchanged. -/
theorem tierA_inter_slice_eq_of_not_underRepresented {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (T : Finset (Fin n)) {P : Finpartition (Finset.univ : Finset (Fin n))}
    {S : Finset (Fin n)} (hS : S ∈ P.parts) (hnot : ¬ IsSliceUnderRepresented w ta T S) :
    partitionTierAPass w ta P T ∩ S = T ∩ S := by
  ext i
  simp only [Finset.mem_inter, mem_partitionTierAPass_iff]
  constructor
  · rintro ⟨hiT | ⟨S', hS', hunder', hiS'⟩, hiS⟩
    · exact ⟨hiT, hiS⟩
    · have hne : S' ≠ S := fun heq ↦ hnot (heq ▸ hunder')
      exact absurd hiS (Finset.disjoint_left.mp (P.disjoint hS' hS hne)
        (sliceTierASet_subset w ta S' hiS'))
  · rintro ⟨hiT, hiS⟩
    exact ⟨Or.inl hiT, hiS⟩

private lemma partitionTierAPass_inter_eq_of_underRepresented {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (T : Finset (Fin n)) {P : Finpartition (Finset.univ : Finset (Fin n))}
    {S : Finset (Fin n)} (hS : S ∈ P.parts) (hunder : IsSliceUnderRepresented w ta T S) :
    partitionTierAPass w ta P T ∩ S = (T ∩ S) ∪ sliceTierASet w ta S := by
  ext i
  simp only [Finset.mem_inter, Finset.mem_union, mem_partitionTierAPass_iff]
  constructor
  · rintro ⟨hiT | ⟨S', hS', _, hiS'⟩, hiS⟩
    · exact Or.inl ⟨hiT, hiS⟩
    · rcases eq_or_ne S' S with rfl | hne
      · exact Or.inr hiS'
      · exact absurd hiS (Finset.disjoint_left.mp (P.disjoint hS' hS hne)
          (sliceTierASet_subset w ta S' hiS'))
  · rintro (⟨hiT, hiS⟩ | hiS)
    · exact ⟨Or.inl hiT, hiS⟩
    · exact ⟨Or.inr ⟨S, hS, hunder, hiS⟩, sliceTierASet_subset w ta S hiS⟩

/-- A single pass over `P` eliminates under-representation on every block `S ∈ P.parts`. -/
theorem not_isSliceUnderRepresented_partitionTierAPass {n : ℕ} (w : Fin n → ℝ) {ta : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hta : ta ≤ 1) (T : Finset (Fin n))
    {P : Finpartition (Finset.univ : Finset (Fin n))} {S : Finset (Fin n)} (hS : S ∈ P.parts) :
    ¬ IsSliceUnderRepresented w ta (partitionTierAPass w ta P T) S := by
  by_cases hunder : IsSliceUnderRepresented w ta T S
  · have hinter := partitionTierAPass_inter_eq_of_underRepresented w ta T hS hunder
    rw [isSliceUnderRepresented_iff, hinter, not_lt]
    exact (sum_sliceTierASet_ge w (fun i _ ↦ hw i) hta).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun i _ _ ↦ hw i)
  · rwa [isSliceUnderRepresented_iff,
      tierA_inter_slice_eq_of_not_underRepresented w ta T hS hunder]

/-- Sequential multi-pass fiber-partition Tier-A stratification starting from `T₀` and visiting
each partition in `Ps : List (Finpartition (Finset.univ : Finset (Fin n)))`. -/
noncomputable def multiPassTierASet {n : ℕ} (w : Fin n → ℝ) (ta : ℝ)
    (T₀ : Finset (Fin n)) (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    Finset (Fin n) :=
  Ps.foldl (fun T P ↦ partitionTierAPass w ta P T) T₀

/-- Definitional formula for `Optimization.multiPassTierASet`. -/
theorem multiPassTierASet_def {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    multiPassTierASet w ta T₀ Ps =
      Ps.foldl (fun T P ↦ partitionTierAPass w ta P T) T₀ := by rfl

@[simp]
theorem multiPassTierASet_nil {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n)) :
    multiPassTierASet w ta T₀ [] = T₀ := by rfl

@[simp]
theorem multiPassTierASet_cons {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    multiPassTierASet w ta T₀ (P :: Ps) =
      multiPassTierASet w ta (partitionTierAPass w ta P T₀) Ps := by rfl

/-- Concatenation law for `Optimization.multiPassTierASet`. -/
theorem multiPassTierASet_append {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (Ps₁ Ps₂ : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    multiPassTierASet w ta T₀ (Ps₁ ++ Ps₂) =
      multiPassTierASet w ta (multiPassTierASet w ta T₀ Ps₁) Ps₂ := by
  simp [multiPassTierASet_def, List.foldl_append]

/-- Every multi-pass stratification set contains its starting Tier-A set `T₀`. -/
theorem subset_multiPassTierASet {n : ℕ} (w : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    T₀ ⊆ multiPassTierASet w ta T₀ Ps := by
  induction Ps generalizing T₀ with
  | nil => exact subset_rfl
  | cons P Ps ih => exact (subset_partitionTierAPass w ta P T₀).trans (ih _)

/-- **Elimination of under-representation across all visited partitions**: after running
`multiPassTierASet w ta T₀ Ps`, no block `S ∈ P.parts` of any visited partition `P ∈ Ps` (in
particular `P = Finpartition.ker dim`) remains under-represented. -/
theorem not_isSliceUnderRepresented_multiPassTierASet {n : ℕ} (w : Fin n → ℝ) {ta : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    {Ps : List (Finpartition (Finset.univ : Finset (Fin n)))}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ Ps)
    {S : Finset (Fin n)} (hS : S ∈ P.parts) :
    ¬ IsSliceUnderRepresented w ta (multiPassTierASet w ta T₀ Ps) S := by
  induction Ps generalizing T₀ with
  | nil => simp at hP
  | cons P' Ps ih =>
    rw [multiPassTierASet_cons]
    rcases List.mem_cons.mp hP with rfl | hP_tail
    · have hnot1 := not_isSliceUnderRepresented_partitionTierAPass w hw hta T₀ hS
      have hsub := subset_multiPassTierASet w ta (partitionTierAPass w ta P T₀) Ps
      rw [isSliceUnderRepresented_iff, not_lt] at hnot1 ⊢
      exact hnot1.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.inter_subset_inter_right hsub) fun i _ _ ↦ hw i)
    · exact ih (partitionTierAPass w ta P' T₀) hP_tail

/-- Specialization of `Optimization.not_isSliceUnderRepresented_multiPassTierASet` to kernel
partitions `Finpartition.ker dim` along a list of attribute maps `dims : List (Fin n → α)`. -/
theorem not_isSliceUnderRepresented_multiPassTierASet_ker {n : ℕ} {α : Type*} [DecidableEq α]
    (w : Fin n → ℝ) {ta : ℝ} (hw : ∀ i, 0 ≤ w i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    {dims : List (Fin n → α)} {dim : Fin n → α} (hdim : dim ∈ dims)
    {S : Finset (Fin n)} (hS : S ∈ (Finpartition.ker dim).parts) :
    ¬ IsSliceUnderRepresented w ta
      (multiPassTierASet w ta T₀ (dims.map Finpartition.ker)) S :=
  not_isSliceUnderRepresented_multiPassTierASet w hw hta T₀
    (List.mem_map_of_mem hdim) hS

/-- **Strict growth on under-represented slices**: if `S ∈ P.parts` is under-represented by `T₀`
for some visited partition `P ∈ Ps`, then `T₀ ∩ S` grows strictly (`T₀ ∩ S ⊂ T_final ∩ S`)
during `multiPassTierASet w ta T₀ Ps`. -/
theorem tierA_inter_slice_ssubset_of_underRepresented {n : ℕ} (w : Fin n → ℝ) {ta : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    {Ps : List (Finpartition (Finset.univ : Finset (Fin n)))}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ Ps)
    {S : Finset (Fin n)} (hS : S ∈ P.parts) (hunder : IsSliceUnderRepresented w ta T₀ S) :
    T₀ ∩ S ⊂ multiPassTierASet w ta T₀ Ps ∩ S := by
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_inter_right (subset_multiPassTierASet w ta T₀ Ps), fun heq ↦ ?_⟩
  have hnot := not_isSliceUnderRepresented_multiPassTierASet w hw hta T₀ hP hS
  rw [isSliceUnderRepresented_iff, ← heq] at hnot
  exact hnot hunder

end MultiPassStratification

/-! ### 2. Multi-dimension product hierarchy refinement theorems -/

section ProductHierarchy

/-- The meet `Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂` of two kernel partitions equals the
kernel partition `Finpartition.ker (fun i ↦ (dim₁ i, dim₂ i))` of the paired attribute map. -/
theorem ker_inf_eq_ker_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (dim₁ : ι → α₁) (dim₂ : ι → α₂) :
    Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ =
      Finpartition.ker (fun i ↦ (dim₁ i, dim₂ i)) := by
  refine Finpartition.ext_of_part fun i _ ↦ ?_
  ext j
  simp only [Finpartition.part_inf, Finset.mem_inter, Finpartition.mem_part_ker_iff, Prod.mk.injEq]

/-- The joint kernel partition `Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂` equals the
discrete singleton partition `⊥` if and only if `fun i ↦ (dim₁ i, dim₂ i)` is injective. -/
theorem ker_inf_eq_bot_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (dim₁ : ι → α₁) (dim₂ : ι → α₂) :
    Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥ ↔
      Function.Injective (fun i ↦ (dim₁ i, dim₂ i)) := by
  rw [ker_inf_eq_ker_prod, Finpartition.eq_bot_iff_forall_card_eq_one]
  constructor
  · intro h i j hij
    set K := Finpartition.ker (fun x ↦ (dim₁ x, dim₂ x))
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (h _ (K.part_mem.2 (Finset.mem_univ i)))
    have hi : i = x := Finset.mem_singleton.mp (hx ▸ K.mem_part (Finset.mem_univ i))
    have hj : j = x := Finset.mem_singleton.mp (hx ▸ (Finpartition.mem_part_ker_iff.mpr hij))
    exact hi.trans hj.symm
  · intro hinj B hB
    obtain ⟨i, rfl⟩ := (Finpartition.mem_parts_ker_iff).mp hB
    have heq :
        (Finset.univ.filter fun j : ι ↦ (dim₁ i, dim₂ i) = (dim₁ j, dim₂ j)) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ (hinj h).symm, fun h ↦ h ▸ rfl⟩
    rw [heq, Finset.card_singleton]

/-- When `Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ < Finpartition.ker dim₁`, the joint
partition has strictly more blocks than `Finpartition.ker dim₁`. -/
theorem card_parts_ker_lt_of_inf_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (dim₁ : ι → α₁) (dim₂ : ι → α₂)
    (hlt : Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ < Finpartition.ker dim₁) :
    (Finpartition.ker dim₁).parts.card <
      (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂).parts.card :=
  Finpartition.card_parts_lt_of_lt hlt

private lemma card_fin_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k).card = k := by
  have hmap : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) =
      Finset.univ.map (Fin.castLEEmb hk) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

private lemma card_inter_eq_sum_card_inter_parts {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (T : Finset (Fin n)) :
    T.card = ∑ C ∈ P.parts, (T ∩ C).card := by
  have huniv : T = P.parts.biUnion (fun C ↦ T ∩ C) := by
    rw [← Finset.inter_biUnion]
    change T = T ∩ P.parts.biUnion id
    rw [P.biUnion_parts, Finset.inter_univ]
  conv_lhs => rw [huniv]
  exact Finset.card_biUnion fun C₁ hC₁ C₂ hC₂ hne ↦
    (P.disjoint hC₁ hC₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right

private lemma card_inter_eq_sum_card_inter_filter {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} (hQP : Q ≤ P)
    (T : Finset (Fin n)) {C : Finset (Fin n)} (hC : C ∈ P.parts) :
    (T ∩ C).card = ∑ B ∈ Q.parts.filter (· ⊆ C), (T ∩ B).card := by
  have hC_eq : C = (Q.parts.filter (· ⊆ C)).biUnion id :=
    (Finpartition.le_iff_eq_biUnion.mp hQP C hC).symm
  have hT_eq : T ∩ C = (Q.parts.filter (· ⊆ C)).biUnion (fun B ↦ T ∩ B) := by
    conv_lhs => rw [hC_eq, Finset.inter_biUnion]
    rfl
  rw [hT_eq]
  exact Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
    (Q.disjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne).mono
      Finset.inter_subset_right Finset.inter_subset_right

private lemma sum_inter_eq_sum_inter_filter {n : ℕ}
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} (hQP : Q ≤ P)
    (w : Fin n → ℝ) (T : Finset (Fin n)) {C : Finset (Fin n)} (hC : C ∈ P.parts) :
    ∑ i ∈ T ∩ C, w i = ∑ B ∈ Q.parts.filter (· ⊆ C), ∑ i ∈ T ∩ B, w i := by
  have hC_eq : C = (Q.parts.filter (· ⊆ C)).biUnion id :=
    (Finpartition.le_iff_eq_biUnion.mp hQP C hC).symm
  have hT_eq : T ∩ C = (Q.parts.filter (· ⊆ C)).biUnion (fun B ↦ T ∩ B) := by
    conv_lhs => rw [hC_eq, Finset.inter_biUnion]
    rfl
  rw [hT_eq]
  exact Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
    (Q.disjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne).mono
      Finset.inter_subset_right Finset.inter_subset_right

/-- **Refinement cardinality monotonicity (`Q ≤ P`)**: if `Q` refines `P`, `w` is antitone and
nonnegative, `ta ≤ 1`, and `T₀` is a prefix `{i : Fin n | i < k₀}`, then a pass over the finer
partition `Q` produces at least as many Tier-A items as a pass over the coarser partition `P`. -/
theorem card_partitionTierAPass_le_of_le {n : ℕ} (w : Fin n → ℝ) {ta : ℝ}
    (hw_anti : Antitone w) (hw_nonneg : ∀ i, 0 ≤ w i) (hta : ta ≤ 1)
    (T₀ : Finset (Fin n))
    (hT₀ : ∃ k₀ : ℕ, T₀ = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀)
    {P Q : Finpartition (Finset.univ : Finset (Fin n))} (hQP : Q ≤ P) :
    (partitionTierAPass w ta P T₀).card ≤ (partitionTierAPass w ta Q T₀).card := by
  rw [card_inter_eq_sum_card_inter_parts P, card_inter_eq_sum_card_inter_parts P]
  refine Finset.sum_le_sum fun C hC ↦ ?_
  by_cases hunder : IsSliceUnderRepresented w ta T₀ C
  · obtain ⟨k₀, rfl⟩ := hT₀
    have hsumC_pos : 0 < ∑ i ∈ C, w i := by
      rw [isSliceUnderRepresented_iff] at hunder
      by_contra hnot
      have hC0 : ∑ i ∈ C, w i = 0 :=
        le_antisymm (not_lt.mp hnot) (Finset.sum_nonneg fun i _ ↦ hw_nonneg i)
      have hTC0 : ∑ i ∈ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀) ∩ C, w i = 0 :=
        le_antisymm (hC0 ▸ Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun i _ _ ↦ hw_nonneg i) (Finset.sum_nonneg fun i _ ↦ hw_nonneg i)
      rw [hC0, hTC0, mul_zero] at hunder
      exact lt_irrefl 0 hunder
    have hT₀_sub : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀) ∩ C ⊆
        sliceTierASet w ta C := by
      intro i hi
      rw [Finset.mem_inter, Finset.mem_filter] at hi
      rw [mem_sliceTierASet_iff_share]
      refine ⟨hi.2, (div_lt_iff₀ hsumC_pos).mpr ?_⟩
      have hsub_seg : C.filter (· < i) ⊆
          (Finset.univ.filter fun m : Fin n ↦ (m : ℕ) < k₀) ∩ C := by
        intro m hm
        rw [Finset.mem_filter] at hm
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ m, (Fin.lt_def.mp hm.2).trans hi.1.2⟩, hm.1⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_seg
        fun m _ _ ↦ hw_nonneg m).trans_lt hunder
    have hP_inter : partitionTierAPass w ta P
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀) ∩ C = sliceTierASet w ta C := by
      rw [partitionTierAPass_inter_eq_of_underRepresented w ta _ hC hunder]
      exact Finset.union_eq_right.mpr hT₀_sub
    rw [hP_inter]
    set T_pre := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀
    set U := partitionTierAPass w ta Q T_pre ∩ C
    have hUC : U ⊆ C := Finset.inter_subset_right
    have hU_weight : ta * ∑ i ∈ C, w i ≤ ∑ i ∈ U, w i := by
      have hC_sum : ta * ∑ i ∈ C, w i =
          ∑ B ∈ Q.parts.filter (· ⊆ C), ta * ∑ i ∈ B, w i := by
        conv_lhs => rw [(Finpartition.le_iff_eq_biUnion.mp hQP C hC).symm]
        rw [Finset.sum_biUnion fun B₁ hB₁ B₂ hB₂ hne ↦
          Q.disjoint (Finset.mem_filter.mp hB₁).1 (Finset.mem_filter.mp hB₂).1 hne,
          Finset.mul_sum]
        simp only [id_eq]
      rw [hC_sum, sum_inter_eq_sum_inter_filter hQP w _ hC]
      refine Finset.sum_le_sum fun B hB ↦ ?_
      have hnotB := not_isSliceUnderRepresented_partitionTierAPass w hw_nonneg hta
        T_pre (Finset.mem_filter.mp hB).1
      rw [isSliceUnderRepresented_iff, not_lt] at hnotB
      exact hnotB
    set U' : Finset (Fin C.card) :=
      Finset.univ.filter fun j : Fin C.card ↦ C.orderEmbOfFin rfl j ∈ U
    have hU'_map : U'.map (C.orderEmbOfFin rfl).toEmbedding = U := by
      ext i
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        RelEmbedding.coe_toEmbedding, U']
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hiU
        have hrange : i ∈ Set.range (C.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hUC hiU
        obtain ⟨j, rfl⟩ := hrange
        exact ⟨j, hiU, rfl⟩
    have hU'_card : U'.card = U.card := by rw [← hU'_map, Finset.card_map]
    have hU'_sum : ∑ j ∈ U', sliceWeights w C j = ∑ i ∈ U, w i := by
      rw [← hU'_map, Finset.sum_map]; rfl
    have hmaj : ∑ j ∈ U', sliceWeights w C j ≤
        TauCeti.prefixSum U.card (sliceWeights w C) := by
      have hle := TauCeti.sum_le_prefixSum_decSort (sliceWeights w C) U'
      rw [TauCeti.decSort_eq_self_of_antitone (sliceWeights_antitone hw_anti C), hU'_card] at hle
      exact hle
    have hprefix_ge : ta ≤ prefixShare (sliceWeights w C) U.card := by
      rw [prefixShare_def, sum_sliceWeights, le_div_iff₀ hsumC_pos]
      exact hU_weight.trans (hU'_sum ▸ hmaj)
    have hslice_sub :
        (Finset.univ.filter fun j : Fin C.card ↦ prefixShare (sliceWeights w C) j < ta) ⊆
          Finset.univ.filter fun j : Fin C.card ↦ (j : ℕ) < U.card := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ j, ?_⟩
      by_contra hnot
      have hj_le : U.card ≤ (j : ℕ) := Nat.not_lt.mp hnot
      have h1 : ta ≤ prefixShare (sliceWeights w C) U.card := hprefix_ge
      have h2 : prefixShare (sliceWeights w C) U.card ≤ prefixShare (sliceWeights w C) (j : ℕ) :=
        prefixShare_mono (sliceWeights_nonneg hw_nonneg C) hj_le
      have h3 : prefixShare (sliceWeights w C) (j : ℕ) < ta := hj.2
      exact absurd ((h1.trans h2).trans_lt h3) (lt_irrefl ta)
    rw [sliceTierASet_def, Finset.card_map]
    exact (Finset.card_le_card hslice_sub).trans_eq
      (card_fin_filter_lt (n := C.card) (k := U.card)
        (hU'_card ▸ (Finset.card_le_univ U').trans_eq (Fintype.card_fin C.card)))
  · rw [tierA_inter_slice_eq_of_not_underRepresented w ta T₀ hC hunder,
      card_inter_eq_sum_card_inter_filter hQP T₀ hC,
      card_inter_eq_sum_card_inter_filter hQP _ hC]
    refine Finset.sum_le_sum fun B _ ↦ Finset.card_le_card ?_
    exact Finset.inter_subset_inter_right (subset_partitionTierAPass w ta Q T₀)

/-- Single-dimension pass cardinality domination: for any two attribute maps `dim₁, dim₂`,
antitone nonnegative weights `w`, `ta ≤ 1`, and prefix initial set `T₀`, each single-dimension pass
produces at most as many Tier-A items as the joint intersection pass
`Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂`. -/
theorem card_singlePass_le_intersection {n : ℕ} {α₁ α₂ : Type*} [DecidableEq α₁]
    [DecidableEq α₂] (w : Fin n → ℝ) {ta : ℝ} (hw_anti : Antitone w)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    (hT₀ : ∃ k₀ : ℕ, T₀ = Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k₀)
    (dim₁ : Fin n → α₁) (dim₂ : Fin n → α₂) :
    (partitionTierAPass w ta (Finpartition.ker dim₁) T₀).card ≤
        (partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀).card ∧
      (partitionTierAPass w ta (Finpartition.ker dim₂) T₀).card ≤
        (partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀).card :=
  ⟨card_partitionTierAPass_le_of_le w hw_anti hw_nonneg hta T₀ hT₀ inf_le_left,
    card_partitionTierAPass_le_of_le w hw_anti hw_nonneg hta T₀ hT₀ inf_le_right⟩

/-- Sequential two-pass stratification `multiPassTierASet w ta T₀ [P₁, P₂]` is always a subset of
the union `partitionTierAPass w ta P₁ T₀ ∪ partitionTierAPass w ta P₂ T₀` of independent
single-partition passes. -/
theorem multiPassTierASet_two_le_union {n : ℕ} (w : Fin n → ℝ) {ta : ℝ}
    (hw : ∀ i, 0 ≤ w i) (T₀ : Finset (Fin n))
    (P₁ P₂ : Finpartition (Finset.univ : Finset (Fin n))) :
    multiPassTierASet w ta T₀ [P₁, P₂] ≤
      partitionTierAPass w ta P₁ T₀ ∪ partitionTierAPass w ta P₂ T₀ := by
  rw [multiPassTierASet_cons, multiPassTierASet_cons, multiPassTierASet_nil]
  set T₁ := partitionTierAPass w ta P₁ T₀
  intro i hi
  rw [mem_partitionTierAPass_iff] at hi
  rcases hi with hi1 | ⟨S, hS, hunder1, hiS⟩
  · exact Finset.mem_union_left _ hi1
  · have hunder₀ : IsSliceUnderRepresented w ta T₀ S := by
      have hsub : T₀ ∩ S ⊆ T₁ ∩ S :=
        Finset.inter_subset_inter_right (subset_partitionTierAPass w ta P₁ T₀)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hw x).trans_lt hunder1
    exact Finset.mem_union_right _
      ((mem_partitionTierAPass_iff w ta P₂ T₀ i).mpr (Or.inr ⟨S, hS, hunder₀, hiS⟩))

/-- When `(dim₁, dim₂)` separates all items (`Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥`),
`w` is strictly positive, and `0 < ta`, the joint intersection pass promotes every item in
`Finset.univ`. -/
theorem intersection_eq_univ_of_eq_bot {n : ℕ} {α₁ α₂ : Type*} [DecidableEq α₁]
    [DecidableEq α₂] (w : Fin n → ℝ) {ta : ℝ} (hw : ∀ i, 0 < w i) (hta : 0 < ta)
    (T₀ : Finset (Fin n)) (dim₁ : Fin n → α₁) (dim₂ : Fin n → α₂)
    (hbot : Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥) :
    partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀ = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro i
  have hi_mem : ({i} : Finset (Fin n)) ∈
      (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂).parts := by
    rw [hbot]
    exact Finpartition.mem_bot_iff.mpr ⟨i, Finset.mem_univ i, rfl⟩
  by_cases hiT₀ : i ∈ T₀
  · exact subset_partitionTierAPass w ta _ T₀ hiT₀
  · have hunder : IsSliceUnderRepresented w ta T₀ {i} := by
      rw [isSliceUnderRepresented_iff, Finset.inter_singleton_of_notMem hiT₀,
        Finset.sum_empty, Finset.sum_singleton]
      exact mul_pos hta (hw i)
    have hi_slice : i ∈ sliceTierASet w ta {i} := by
      rw [mem_sliceTierASet_iff_share]
      refine ⟨Finset.mem_singleton_self i, ?_⟩
      have hempty : ({i} : Finset (Fin n)).filter (· < i) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        exact lt_irrefl m
      rw [hempty, Finset.sum_empty, zero_div]
      exact hta
    exact (mem_partitionTierAPass_iff w ta _ T₀ i).mpr
      (Or.inr ⟨{i}, hi_mem, hunder, hi_slice⟩)

/-- **Limiting-case full intersection inclusion**: when `(dim₁, dim₂)` separates all items
(`Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥`), `w` is strictly positive, and `0 < ta`,
the full intersection pass equals `Finset.univ` and contains both single-dimension passes. -/
theorem tierA_union_passes_le_intersection {n : ℕ} {α₁ α₂ : Type*} [DecidableEq α₁]
    [DecidableEq α₂] (w : Fin n → ℝ) {ta : ℝ} (hw : ∀ i, 0 < w i) (hta : 0 < ta)
    (T₀ : Finset (Fin n)) (dim₁ : Fin n → α₁) (dim₂ : Fin n → α₂)
    (hbot : Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥) :
    partitionTierAPass w ta (Finpartition.ker dim₁) T₀ ∪
        partitionTierAPass w ta (Finpartition.ker dim₂) T₀ ≤
      partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀ := by
  rw [intersection_eq_univ_of_eq_bot w hw hta T₀ dim₁ dim₂ hbot]
  exact Finset.subset_univ _

/-- **Limiting-case strict inflation counterexample**: explicit `Fin 4` 2×2 grid witness
(`w = ![10, 10, 1, 1]`, `ta = 1 / 2`) where global Tier A is `{0, 1}`, sequential single-dimension
passes along `dim₁` and `dim₂` leave Tier A unchanged at `{0, 1}` (`card = 2`), whereas full
intersection stratification `Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥` promotes every
item (`Finset.univ`, `card = 4`). -/
theorem exists_intersection_strictly_more_tierA_than_sequential :
    ∃ (w : Fin 4 → ℝ) (ta : ℝ) (dim₁ dim₂ : Fin 4 → Fin 2),
      Antitone w ∧ (∀ i, 0 < w i) ∧ 0 < ta ∧ ta ≤ 1 ∧
      let T₀ := sliceTierASet w ta Finset.univ
      multiPassTierASet w ta T₀ [Finpartition.ker dim₁, Finpartition.ker dim₂] ⊂
        partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀ ∧
      (multiPassTierASet w ta T₀ [Finpartition.ker dim₁, Finpartition.ker dim₂]).card <
        (partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀).card := by
  let w : Fin 4 → ℝ := ![10, 10, 1, 1]
  let ta : ℝ := 1 / 2
  let dim₁ : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  let dim₂ : Fin 4 → Fin 2 := ![0, 1, 1, 0]
  have hw_anti : Antitone w := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [w]
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hT₀_eq : sliceTierASet w ta Finset.univ = {0, 1} := by
    rw [sliceTierASet_univ]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixShare_def]
    fin_cases i <;>
      simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_four,
        Finset.mem_insert, Finset.mem_singleton, w, ta] <;> norm_num
  have hnot₁ : ∀ S ∈ (Finpartition.ker dim₁).parts,
      ¬ IsSliceUnderRepresented w ta {0, 1} S := by
    intro S hS
    obtain ⟨i, rfl⟩ := (Finpartition.mem_parts_ker_iff).mp hS
    have hcases : (Finset.univ.filter fun j : Fin 4 ↦ dim₁ i = dim₁ j) = {0, 2} ∨
        (Finset.univ.filter fun j : Fin 4 ↦ dim₁ i = dim₁ j) = {1, 3} := by
      dsimp [dim₁]
      fin_cases i
      · left; decide
      · right; decide
      · left; decide
      · right; decide
    rw [isSliceUnderRepresented_iff, not_lt]
    rcases hcases with h | h <;> rw [h]
    · have hinter : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = {0} := by decide
      rw [hinter]; norm_num [w, ta]
    · have hinter : ({0, 1} : Finset (Fin 4)) ∩ {1, 3} = {1} := by decide
      rw [hinter]; norm_num [w, ta]
  have hnot₂ : ∀ S ∈ (Finpartition.ker dim₂).parts,
      ¬ IsSliceUnderRepresented w ta {0, 1} S := by
    intro S hS
    obtain ⟨i, rfl⟩ := (Finpartition.mem_parts_ker_iff).mp hS
    have hcases : (Finset.univ.filter fun j : Fin 4 ↦ dim₂ i = dim₂ j) = {0, 3} ∨
        (Finset.univ.filter fun j : Fin 4 ↦ dim₂ i = dim₂ j) = {1, 2} := by
      dsimp [dim₂]
      fin_cases i
      · left; decide
      · right; decide
      · right; decide
      · left; decide
    rw [isSliceUnderRepresented_iff, not_lt]
    rcases hcases with h | h <;> rw [h]
    · have hinter : ({0, 1} : Finset (Fin 4)) ∩ {0, 3} = {0} := by decide
      rw [hinter]; norm_num [w, ta]
    · have hinter : ({0, 1} : Finset (Fin 4)) ∩ {1, 2} = {1} := by decide
      rw [hinter]; norm_num [w, ta]
  have hpass_eq : ∀ (P : Finpartition (Finset.univ : Finset (Fin 4))),
      (∀ S ∈ P.parts, ¬ IsSliceUnderRepresented w ta {0, 1} S) →
      partitionTierAPass w ta P {0, 1} = {0, 1} := by
    intro P hnot
    ext i
    simp only [mem_partitionTierAPass_iff, or_iff_left_iff_imp]
    rintro ⟨S, hS, hunder, _⟩
    exact absurd hunder (hnot S hS)
  have hseq :
      multiPassTierASet w ta (sliceTierASet w ta Finset.univ)
        [Finpartition.ker dim₁, Finpartition.ker dim₂] = {0, 1} := by
    rw [hT₀_eq, multiPassTierASet_cons, hpass_eq _ hnot₁, multiPassTierASet_cons,
      hpass_eq _ hnot₂, multiPassTierASet_nil]
  have hbot : Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥ := by
    rw [ker_inf_eq_bot_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dim₁, dim₂]
  have hinter_eq :
      partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂)
        (sliceTierASet w ta Finset.univ) = Finset.univ :=
    intersection_eq_univ_of_eq_bot w hw_pos (by norm_num [ta])
      (sliceTierASet w ta Finset.univ) dim₁ dim₂ hbot
  refine ⟨w, ta, dim₁, dim₂, hw_anti, hw_pos, by norm_num [ta], by norm_num [ta], ?_, ?_⟩
  · rw [hseq, hinter_eq]
    decide
  · rw [hseq, hinter_eq]
    decide

/-- Sharpness counterexample showing that without
`Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂ = ⊥`, a single-dimension pass can promote a
straddling item (`index 2` in `w = ![30, 10, 9, 8, 1]`) that is not promoted in the finer joint
cell `{1, 2}`, so set inclusion between single-dimension passes and the joint intersection pass
fails even when cardinality monotonicity holds. -/
theorem exists_non_injective_union_passes_not_le_intersection :
    ∃ (w : Fin 5 → ℝ) (ta : ℝ) (dim₁ dim₂ : Fin 5 → Fin 2),
      Antitone w ∧ (∀ i, 0 < w i) ∧ 0 < ta ∧ ta ≤ 1 ∧
      let T₀ := sliceTierASet w ta Finset.univ
      ¬ (partitionTierAPass w ta (Finpartition.ker dim₁) T₀ ∪
          partitionTierAPass w ta (Finpartition.ker dim₂) T₀ ≤
        partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) T₀) := by
  let w : Fin 5 → ℝ := ![30, 10, 9, 8, 1]
  let ta : ℝ := 1 / 2
  let dim₁ : Fin 5 → Fin 2 := ![1, 0, 0, 0, 1]
  let dim₂ : Fin 5 → Fin 2 := ![1, 0, 0, 1, 0]
  have hw_anti : Antitone w := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [w] <;> norm_num
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hT₀_eq : sliceTierASet w ta Finset.univ = {0} := by
    rw [sliceTierASet_univ]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixShare_def]
    fin_cases i <;>
      simp only [TauCeti.prefixSum_def, Finset.sum_filter, Fin.sum_univ_five,
        Finset.mem_singleton, w, ta] <;> norm_num
  refine ⟨w, ta, dim₁, dim₂, hw_anti, hw_pos, by norm_num [ta], by norm_num [ta], ?_⟩
  change ¬ (partitionTierAPass w ta (Finpartition.ker dim₁) (sliceTierASet w ta Finset.univ) ∪
      partitionTierAPass w ta (Finpartition.ker dim₂) (sliceTierASet w ta Finset.univ) ≤
    partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂)
      (sliceTierASet w ta Finset.univ))
  rw [hT₀_eq]
  intro hle
  have h2_mem : (2 : Fin 5) ∈ partitionTierAPass w ta (Finpartition.ker dim₁) {0} := by
    have hS₁ : ({1, 2, 3} : Finset (Fin 5)) ∈ (Finpartition.ker dim₁).parts := by
      rw [Finpartition.mem_parts_ker_iff]
      refine ⟨1, ?_⟩
      dsimp [dim₁]; decide
    have hunder₁ : IsSliceUnderRepresented w ta {0} {1, 2, 3} := by
      rw [isSliceUnderRepresented_iff]
      have hinter : ({0} : Finset (Fin 5)) ∩ {1, 2, 3} = ∅ := by decide
      rw [hinter, Finset.sum_empty]
      norm_num [w, ta]
    have h2_slice : (2 : Fin 5) ∈ sliceTierASet w ta {1, 2, 3} := by
      rw [mem_sliceTierASet_iff_share]
      refine ⟨by decide, ?_⟩
      have hfilt : ({1, 2, 3} : Finset (Fin 5)).filter (· < 2) = {1} := by decide
      rw [hfilt]
      norm_num [w, ta]
    exact (mem_partitionTierAPass_iff w ta (Finpartition.ker dim₁) {0} 2).mpr
      (Or.inr ⟨{1, 2, 3}, hS₁, hunder₁, h2_slice⟩)
  have h2_inter : (2 : Fin 5) ∈
      partitionTierAPass w ta (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂) {0} :=
    hle (Finset.mem_union_left _ h2_mem)
  have hS₁₂ : ({1, 2} : Finset (Fin 5)) ∈
      (Finpartition.ker dim₁ ⊓ Finpartition.ker dim₂).parts := by
    rw [ker_inf_eq_ker_prod, Finpartition.mem_parts_ker_iff]
    refine ⟨1, ?_⟩
    dsimp [dim₁, dim₂]; decide
  have hunder₁₂ : IsSliceUnderRepresented w ta {0} {1, 2} := by
    rw [isSliceUnderRepresented_iff]
    have hinter : ({0} : Finset (Fin 5)) ∩ {1, 2} = ∅ := by decide
    rw [hinter, Finset.sum_empty]
    norm_num [w, ta]
  have hinter₁₂ := partitionTierAPass_inter_eq_of_underRepresented w ta {0} hS₁₂ hunder₁₂
  have h2_in : (2 : Fin 5) ∈ ({0} ∩ ({1, 2} : Finset (Fin 5))) ∪ sliceTierASet w ta {1, 2} := by
    rw [← hinter₁₂]
    exact Finset.mem_inter.mpr ⟨h2_inter, by decide⟩
  have hinter0 : ({0} : Finset (Fin 5)) ∩ {1, 2} = ∅ := by decide
  rw [hinter0, Finset.empty_union, mem_sliceTierASet_iff_share] at h2_in
  have hfilt12 : ({1, 2} : Finset (Fin 5)).filter (· < 2) = {1} := by decide
  rw [hfilt12] at h2_in
  norm_num [w, ta] at h2_in

end ProductHierarchy

end Optimization

end
