module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Finset.Powerset
public import PaperLib.Order.Partition.BlockIntersection
public import PaperLib.Order.Partition.Noncrossing
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.NoncrossingPartition.Catalan

/-!
# Prime Non-Crossing Partition Decompositions, Interval Closures, and Marked Coarsenings

This module develops canonical combinatorial decompositions of non-crossing and prime non-crossing
partitions on finite linearly ordered sets `V : Finset α`, extending
`PaperLib.Order.Partition.Noncrossing` and `PaperLib.Order.Partition.BlockIntersection`:

1. **Block intervals and outermost interval closure**: block spans `blockInterval V A`, the
   interval closure `intervalClosure π hπ`, the canonical bijection `ncEquivIntervalPrime` between
   $\mathrm{NC}(V)$ and $\Sigma_{\sigma \in \mathrm{Int}(V)} \prod_{I \in \sigma} \mathrm{NC}'(I)$,
   and outer/inner weighted sum factorization `sum_isNoncrossing_prod_outer_inner`.
2. **Inner singletons and endpoint-containing subsets**: `innerSingletons`,
   `nonSingletonInnerBlocks`, `endpointSubsets V hV`, `ncPrimeInnerSingletonEquiv`, cardinality
   $2^{|V|-2}$ for $|V| \ge 2$, `sum_endpointSubsets_eq_sum_ncPrime_innerSingleton`,
   `sum_ncPrime_singletonSubsets_zero_eq_sum_endpointSubsets`, and `sum_endpointSubsets_comp`.
3. **Marked prime non-crossing partitions and tight coarsening**: `NCPrimeMarked V`,
   `markedBlocksOfTightLe`, `NCPrimeMarked.toCoarsening`, `ncPrimeMarkedEquivTightCoarsening`,
   `ncPrimeMarkedEquivNestedPrime`, and `sum_ncPrimeMarked_eq_sum_nestedPrime`.
4. **Catalan enumeration of prime non-crossing partitions**: `ncPrimeEquivNoncrossingEraseMax`,
   `card_isNCPrime_eq_catalan` ($|\mathrm{NC}'(V)| = C_{|V|-1}$), small-$n$ counts, and witnesses.

## Main declarations

- `Finpartition.instDecidablePredIsNCPrime`, `Finpartition.instDecidableNCTightLe`
- `Finpartition.blockInterval`, `Finpartition.intervalClosure`,
  `Finpartition.ncEquivIntervalPrime`, `Finpartition.sum_isNoncrossing_prod_outer_inner`
- `Finpartition.innerSingletons`, `Finpartition.nonSingletonInnerBlocks`,
  `Finpartition.endpointSubsets`, `Finpartition.partitionOfEndpointSubset`,
  `Finpartition.ncPrimeInnerSingletonEquiv`,
  `Finpartition.sum_endpointSubsets_eq_sum_ncPrime_innerSingleton`,
  `Finpartition.sum_ncPrime_singletonSubsets_zero_eq_sum_endpointSubsets`,
  `Finpartition.sum_endpointSubsets_comp`
- `Finpartition.NCPrimeMarked`, `Finpartition.markedBlocksOfTightLe`,
  `Finpartition.ncPrimeMarkedOfTightLe`, `Finpartition.NCPrimeMarked.coarsenedBlock`,
  `Finpartition.NCPrimeMarked.toCoarsening`,
  `Finpartition.ncPrimeMarkedEquivTightCoarsening`,
  `Finpartition.ncPrimeMarkedEquivNestedPrime`,
  `Finpartition.sum_ncPrimeMarked_eq_sum_nestedPrime`
- `Finpartition.ncPrimeEquivNoncrossingEraseMax`, `Finpartition.card_isNCPrime_eq_catalan`
-/

public section

open scoped Finset

namespace Finpartition

section Decidability

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- Decidability of `Finpartition.IsNCPrime`. -/
instance instDecidablePredIsNCPrime : DecidablePred (IsNCPrime (V := V)) := fun π ↦
  if hV : V.Nonempty then
    decidable_of_iff (π.IsNoncrossing ∧ π.SameBlock (V.min' hV) (V.max' hV))
      ⟨fun h ↦ (isNCPrime_iff π).mpr ⟨h.1, fun _ ↦ h.2⟩,
       fun h ↦ ⟨h.isNoncrossing, h.sameBlock_min'_max' hV⟩⟩
  else
    decidable_of_iff π.IsNoncrossing
      ⟨fun h ↦ (isNCPrime_iff π).mpr ⟨h, fun hV' ↦ (hV hV').elim⟩, fun h ↦ h.isNoncrossing⟩

/-- Decidability of `Finpartition.NCTightLe`. -/
instance instDecidableNCTightLe (π σ : Finpartition V) : Decidable (π.NCTightLe σ) :=
  decidable_of_iff
    (π ≤ σ ∧ ∀ B ∈ σ.parts, ∀ (hB : B.Nonempty), π.SameBlock (B.min' hB) (B.max' hB))
    (ncTightLe_iff π σ).symm

end Decidability

section BlockIntervalsAndClosure

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- Order-convex interval span of `A` inside `V`: all `x ∈ V` with `i ≤ x ≤ k` for `i, k ∈ A`. -/
def blockInterval (V A : Finset α) : Finset α :=
  V.filter fun x ↦ ∃ i ∈ A, ∃ k ∈ A, i ≤ x ∧ x ≤ k

/-- Definitional unfolding of `Finpartition.blockInterval`. -/
theorem blockInterval_def (V A : Finset α) :
    blockInterval V A = V.filter (fun x ↦ ∃ i ∈ A, ∃ k ∈ A, i ≤ x ∧ x ≤ k) := by rfl

/-- `x ∈ blockInterval V A` iff `x ∈ V` and `i ≤ x ≤ k` for some `i, k ∈ A`. -/
@[simp, grind =]
theorem mem_blockInterval_iff (V A : Finset α) (x : α) :
    x ∈ blockInterval V A ↔ x ∈ V ∧ ∃ i ∈ A, ∃ k ∈ A, i ≤ x ∧ x ≤ k := by
  rw [blockInterval_def, Finset.mem_filter]

/-- `blockInterval V A ⊆ V`. -/
theorem blockInterval_subset (V A : Finset α) : blockInterval V A ⊆ V :=
  fun x hx ↦ ((mem_blockInterval_iff V A x).mp hx).1

/-- `A ⊆ blockInterval V A` for `A ⊆ V`. -/
theorem subset_blockInterval {A : Finset α} (hAV : A ⊆ V) : A ⊆ blockInterval V A :=
  fun x hx ↦ (mem_blockInterval_iff V A x).mpr ⟨hAV hx, x, hx, x, hx, le_rfl, le_rfl⟩

/-- For nonempty `A`, `x ∈ blockInterval V A` iff `x ∈ V` and `A.min' hA ≤ x ≤ A.max' hA`. -/
theorem mem_blockInterval_iff_min'_le_and_le_max' (V : Finset α) {A : Finset α} (hA : A.Nonempty)
    (x : α) : x ∈ blockInterval V A ↔ x ∈ V ∧ A.min' hA ≤ x ∧ x ≤ A.max' hA := by
  rw [mem_blockInterval_iff]
  exact ⟨fun ⟨hxV, i, hi, k, hk, hix, hxk⟩ ↦
      ⟨hxV, (A.min'_le i hi).trans hix, hxk.trans (A.le_max' k hk)⟩,
    fun ⟨hxV, hmin, hmax⟩ ↦
      ⟨hxV, A.min' hA, A.min'_mem hA, A.max' hA, A.max'_mem hA, hmin, hmax⟩⟩

/-- Order-convexity of `blockInterval V A` in `V`. -/
theorem mem_blockInterval_of_le_of_le {A : Finset α} {a b c : α} (hb : b ∈ V)
    (hab : a ≤ b) (hbc : b ≤ c) (ha : a ∈ blockInterval V A) (hc : c ∈ blockInterval V A) :
    b ∈ blockInterval V A := by
  rcases (mem_blockInterval_iff V A a).mp ha with ⟨-, i, hi, -, -, hia, -⟩
  rcases (mem_blockInterval_iff V A c).mp hc with ⟨-, -, -, k, hk, -, hck⟩
  exact (mem_blockInterval_iff V A b).mpr ⟨hb, i, hi, k, hk, hia.trans hab, hbc.trans hck⟩

/-- Monotonicity: `A ⊆ blockInterval V B` implies `blockInterval V A ⊆ blockInterval V B`. -/
theorem blockInterval_subset_of_subset_blockInterval {A B : Finset α}
    (hAB : A ⊆ blockInterval V B) : blockInterval V A ⊆ blockInterval V B := fun _ hx ↦ by
  rcases (mem_blockInterval_iff V A _).mp hx with ⟨hxV, i, hi, k, hk, hix, hxk⟩
  exact mem_blockInterval_of_le_of_le hxV hix hxk (hAB hi) (hAB hk)

/-- For nonempty `A ⊆ V`, `(blockInterval V A).min' = A.min'`. -/
theorem min'_blockInterval {A : Finset α} (hAV : A ⊆ V) (hA : A.Nonempty) :
    (blockInterval V A).min' (hA.mono (subset_blockInterval hAV)) = A.min' hA :=
  le_antisymm (Finset.min'_le _ _ (subset_blockInterval hAV (A.min'_mem hA)))
    (Finset.le_min' _ _ _ fun _ hx ↦
      ((mem_blockInterval_iff_min'_le_and_le_max' V hA _).mp hx).2.1)

/-- For nonempty `A ⊆ V`, `(blockInterval V A).max' = A.max'`. -/
theorem max'_blockInterval {A : Finset α} (hAV : A ⊆ V) (hA : A.Nonempty) :
    (blockInterval V A).max' (hA.mono (subset_blockInterval hAV)) = A.max' hA :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦
      ((mem_blockInterval_iff_min'_le_and_le_max' V hA _).mp hx).2.2)
    (Finset.le_max' _ _ (subset_blockInterval hAV (A.max'_mem hA)))

/-- In any partition `π`, blocks with equal block intervals coincide. -/
theorem eq_of_blockInterval_eq {π : Finpartition V} {A B : Finset α}
    (hA : A ∈ π.parts) (hB : B ∈ π.parts) (heq : blockInterval V A = blockInterval V B) :
    A = B := by
  have hAne := π.nonempty_of_mem_parts hA; have hBne := π.nonempty_of_mem_parts hB
  have hmin : A.min' hAne = B.min' hBne := by
    rw [← min'_blockInterval (π.le hA) hAne, ← min'_blockInterval (π.le hB) hBne]; simp only [heq]
  exact π.eq_of_mem_parts hA hB (A.min'_mem hAne) (hmin ▸ B.min'_mem hBne)

/-- In `π ∈ NC(V)`, any block meeting `blockInterval V A` is contained in `blockInterval V A`. -/
theorem IsNoncrossing.subset_blockInterval_of_mem {π : Finpartition V} (hπ : π.IsNoncrossing)
    {A B : Finset α} (hA : A ∈ π.parts) (hB : B ∈ π.parts) {x : α} (hxB : x ∈ B)
    (hxI : x ∈ blockInterval V A) : B ⊆ blockInterval V A := by
  by_cases hAB : A = B
  · subst hAB; exact subset_blockInterval (π.le hA)
  · rcases (mem_blockInterval_iff V A x).mp hxI with ⟨-, i, hiA, k, hkA, hix, hxk⟩
    have hxA : x ∉ A := fun hxA ↦ hAB (π.eq_of_mem_parts hA hB hxA hxB)
    have hix' : i < x := lt_of_le_of_ne hix fun heq ↦ hxA (heq ▸ hiA)
    have hxk' : x < k := lt_of_le_of_ne hxk fun heq ↦ hxA (heq.symm ▸ hkA)
    intro y hyB
    refine (mem_blockInterval_iff V A y).mpr ⟨π.le hB hyB, i, hiA, k, hkA, ?_, ?_⟩
    · by_contra! hyi
      exact hAB (isNoncrossing_iff.mp hπ B hB A hA y hyB i hiA x hxB k hkA hyi hix' hxk').symm
    · by_contra! hky
      exact hAB (isNoncrossing_iff.mp hπ A hA B hB i hiA x hxB k hkA y hyB hix' hxk' hky)

/-- Laminarity: intersecting block intervals of `π ∈ NC(V)` are nested. -/
theorem IsNoncrossing.blockInterval_subset_total {π : Finpartition V} (hπ : π.IsNoncrossing)
    {A B : Finset α} (hA : A ∈ π.parts) (hB : B ∈ π.parts) {x : α}
    (hxA : x ∈ blockInterval V A) (hxB : x ∈ blockInterval V B) :
    blockInterval V A ⊆ blockInterval V B ∨ blockInterval V B ⊆ blockInterval V A := by
  by_cases hAB : A = B
  · subst hAB; exact Or.inl Finset.Subset.rfl
  · have hAne := π.nonempty_of_mem_parts hA; have hBne := π.nonempty_of_mem_parts hB
    have hmin_ne : A.min' hAne ≠ B.min' hBne := fun heq ↦
      hAB (π.eq_of_mem_parts hA hB (A.min'_mem hAne) (heq ▸ B.min'_mem hBne))
    have hA' := (mem_blockInterval_iff_min'_le_and_le_max' V hAne x).mp hxA
    have hB' := (mem_blockInterval_iff_min'_le_and_le_max' V hBne x).mp hxB
    rcases lt_or_gt_of_ne hmin_ne with hlt | hlt
    · exact Or.inr (blockInterval_subset_of_subset_blockInterval
        (hπ.subset_blockInterval_of_mem hA hB (B.min'_mem hBne)
          ((mem_blockInterval_iff_min'_le_and_le_max' V hAne _).mpr
            ⟨π.le hB (B.min'_mem hBne), hlt.le, hB'.2.1.trans hA'.2.2⟩)))
    · exact Or.inl (blockInterval_subset_of_subset_blockInterval
        (hπ.subset_blockInterval_of_mem hB hA (A.min'_mem hAne)
          ((mem_blockInterval_iff_min'_le_and_le_max' V hBne _).mpr
            ⟨π.le hA (A.min'_mem hAne), hlt.le, hA'.2.1.trans hB'.2.2⟩)))

/-- In `π ∈ NC(V)`, `B ∈ π.parts` is inner iff `blockInterval V B ⊆ blockInterval V A` for some
distinct `A ∈ π.parts`. -/
theorem IsNoncrossing.isInnerBlock_iff_exists_blockInterval_subset {π : Finpartition V}
    (hπ : π.IsNoncrossing) {B : Finset α} (hB : B ∈ π.parts) :
    π.IsInnerBlock B ↔ ∃ A ∈ π.parts, A ≠ B ∧ blockInterval V B ⊆ blockInterval V A := by
  rw [hπ.isInnerBlock_iff_forall B]
  constructor
  · rintro ⟨-, A, hA, hAB, i, hiA, k, hkA, hfor⟩
    exact ⟨A, hA, hAB, blockInterval_subset_of_subset_blockInterval fun j hjB ↦
      (mem_blockInterval_iff V A j).mpr
        ⟨π.le hB hjB, i, hiA, k, hkA, (hfor j hjB).1.le, (hfor j hjB).2.le⟩⟩
  · rintro ⟨A, hA, hAB, hsub⟩
    have hAne := π.nonempty_of_mem_parts hA
    refine ⟨hB, A, hA, hAB, A.min' hAne, A.min'_mem hAne, A.max' hAne, A.max'_mem hAne,
      fun j hjB ↦ ?_⟩
    have hj := (mem_blockInterval_iff_min'_le_and_le_max' V hAne j).mp
      (hsub (subset_blockInterval (π.le hB) hjB))
    have hjA : j ∉ A := fun hjA ↦ hAB (π.eq_of_mem_parts hA hB hjA hjB)
    exact ⟨lt_of_le_of_ne hj.2.1 fun heq ↦ hjA (heq ▸ A.min'_mem hAne),
      lt_of_le_of_ne hj.2.2 fun heq ↦ hjA (heq.symm ▸ A.max'_mem hAne)⟩

/-- Distinct outer blocks of `π ∈ NC(V)` have disjoint block intervals. -/
theorem IsNoncrossing.disjoint_blockInterval_of_outer {π : Finpartition V} (hπ : π.IsNoncrossing)
    {A B : Finset α} (hA : A ∈ π.outerBlocks) (hB : B ∈ π.outerBlocks) (hAB : A ≠ B) :
    Disjoint (blockInterval V A) (blockInterval V B) := Finset.disjoint_left.mpr fun _ hxA hxB ↦ by
  have hAo := (π.mem_outerBlocks_iff A).mp hA; have hBo := (π.mem_outerBlocks_iff B).mp hB
  rcases hπ.blockInterval_subset_total hAo.mem_parts hBo.mem_parts hxA hxB with hsub | hsub
  · exact hAo.not_isInnerBlock
      ((hπ.isInnerBlock_iff_exists_blockInterval_subset hAo.mem_parts).mpr
        ⟨B, hBo.mem_parts, hAB.symm, hsub⟩)
  · exact hBo.not_isInnerBlock
      ((hπ.isInnerBlock_iff_exists_blockInterval_subset hBo.mem_parts).mpr
        ⟨A, hAo.mem_parts, hAB, hsub⟩)

/-- Every `x ∈ V` lies in the block interval of some outer block of `π ∈ NC(V)`. -/
theorem IsNoncrossing.exists_outerBlock_mem_blockInterval {π : Finpartition V}
    (hπ : π.IsNoncrossing) {x : α} (hx : x ∈ V) :
    ∃ A ∈ π.outerBlocks, x ∈ blockInterval V A := by
  let S := π.parts.filter fun A ↦ x ∈ blockInterval V A
  have hSne : S.Nonempty := by
    rcases π.exists_mem hx with ⟨A, hA, hxA⟩
    exact ⟨A, Finset.mem_filter.mpr ⟨hA, subset_blockInterval (π.le hA) hxA⟩⟩
  obtain ⟨A, hAS, hmax⟩ := S.exists_max_image (fun A ↦ #(blockInterval V A)) hSne
  rcases Finset.mem_filter.mp hAS with ⟨hA, hxA⟩
  refine ⟨A, (π.mem_outerBlocks_iff A).mpr ((π.isOuterBlock_iff A).mpr ⟨hA, ?_⟩), hxA⟩
  rw [hπ.isInnerBlock_iff_exists_blockInterval_subset hA]
  rintro ⟨B, hB, hBA, hsub⟩
  exact hBA (eq_of_blockInterval_eq hB hA
    (Finset.eq_of_subset_of_card_le hsub (hmax B (Finset.mem_filter.mpr ⟨hB, hsub hxA⟩))).symm)

/-- The outermost interval closure of `π ∈ NC(V)`: the interval partition with blocks
`blockInterval V A` for `A ∈ π.outerBlocks`. -/
def intervalClosure (π : Finpartition V) (hπ : π.IsNoncrossing) : Finpartition V where
  parts := π.outerBlocks.image (blockInterval V)
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun I hI J hJ hIJ ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hI) with ⟨A, hA, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hJ) with ⟨B, hB, rfl⟩
    exact hπ.disjoint_blockInterval_of_outer hA hB fun heq ↦ hIJ (by rw [heq])
  sup_parts := le_antisymm (Finset.sup_le fun _ hI ↦ by
      rcases Finset.mem_image.mp hI with ⟨A, -, rfl⟩; exact blockInterval_subset V A)
    fun _ hx ↦ by
      rcases hπ.exists_outerBlock_mem_blockInterval hx with ⟨A, hA, hxA⟩
      exact Finset.mem_sup.mpr ⟨blockInterval V A, Finset.mem_image_of_mem _ hA, hxA⟩
  bot_notMem hbot := by
    rcases Finset.mem_image.mp hbot with ⟨A, hA, hIA⟩
    have hAp := π.outerBlocks_subset_parts hA
    exact ((π.nonempty_of_mem_parts hAp).mono (subset_blockInterval (π.le hAp))).ne_empty hIA

/-- Definitional unfolding of `(intervalClosure π hπ).parts`. -/
@[simp]
theorem parts_intervalClosure (π : Finpartition V) (hπ : π.IsNoncrossing) :
    (intervalClosure π hπ).parts = π.outerBlocks.image (blockInterval V) := by rfl

/-- `intervalClosure π hπ` is an interval partition. -/
theorem isIntervalPartition_intervalClosure (π : Finpartition V) (hπ : π.IsNoncrossing) :
    (intervalClosure π hπ).IsIntervalPartition :=
  (isIntervalPartition_iff _).mpr fun _ hI _ _ _ hb _ _ hab hbc ha hc ↦ by
    rcases Finset.mem_image.mp hI with ⟨_, -, rfl⟩
    exact mem_blockInterval_of_le_of_le hb hab hbc ha hc

/-- `π ≪ intervalClosure π hπ` for `π ∈ NC(V)`. -/
theorem ncTightLe_intervalClosure (π : Finpartition V) (hπ : π.IsNoncrossing) :
    π.NCTightLe (intervalClosure π hπ) := (ncTightLe_iff _ _).mpr
  ⟨fun B hB ↦ by
    rcases π.nonempty_of_mem_parts hB with ⟨x, hxB⟩
    rcases hπ.exists_outerBlock_mem_blockInterval (π.le hB hxB) with ⟨A, hA, hxA⟩
    exact ⟨blockInterval V A, Finset.mem_image_of_mem _ hA,
      hπ.subset_blockInterval_of_mem (π.outerBlocks_subset_parts hA) hB hxB hxA⟩,
   fun _ hI _ ↦ by
    rcases Finset.mem_image.mp hI with ⟨A, hA, rfl⟩
    have hAp := π.outerBlocks_subset_parts hA; have hAne := π.nonempty_of_mem_parts hAp
    rw [min'_blockInterval (π.le hAp) hAne, max'_blockInterval (π.le hAp) hAne, sameBlock_iff]
    exact ⟨A, hAp, A.min'_mem hAne, A.max'_mem hAne⟩⟩

/-- `intervalClosure π hπ.isNoncrossing = π` for `π ∈ Int(V)`. -/
theorem intervalClosure_of_isIntervalPartition {π : Finpartition V} (hπ : π.IsIntervalPartition) :
    intervalClosure π hπ.isNoncrossing = π := by
  have hconv : ∀ A ∈ π.parts, blockInterval V A = A := fun A hA ↦
    Finset.Subset.antisymm (fun x hx ↦ by
      rcases (mem_blockInterval_iff V A x).mp hx with ⟨hxV, i, hi, k, hk, hix, hxk⟩
      exact (isIntervalPartition_iff π).mp hπ A hA i (π.le hA hi) x hxV k (π.le hA hk)
        hix hxk hi hk) (subset_blockInterval (π.le hA))
  ext B
  rw [parts_intervalClosure, outerBlocks_eq_parts_of_isIntervalPartition hπ, Finset.mem_image]
  exact ⟨fun ⟨A, hA, hBA⟩ ↦ (hBA ▸ hconv A hA) ▸ hA, fun hB ↦ ⟨B, hB, hconv B hB⟩⟩

/-- `intervalClosure π hπ = ⊤ ↔ π.IsNCPrime`. -/
theorem intervalClosure_eq_top_iff {π : Finpartition V} (hπ : π.IsNoncrossing) :
    intervalClosure π hπ = ⊤ ↔ π.IsNCPrime := by
  refine ⟨fun htop ↦ (isNCPrime_iff_ncTightLe_top hπ).mpr
      (htop ▸ ncTightLe_intervalClosure π hπ), fun hprime ↦ ?_⟩
  by_cases hV : V.Nonempty
  · refine eq_top_of_mem_parts ?_
    rw [parts_intervalClosure, outerBlocks_eq_singleton_outerBlockPrime hprime hV,
      Finset.image_singleton, Finset.mem_singleton]
    exact Finset.Subset.antisymm (fun x hxV ↦ (mem_blockInterval_iff V _ x).mpr
      ⟨hxV, V.min' hV, π.min'_mem_outerBlockPrime hV,
        V.max' hV, hprime.max'_mem_outerBlockPrime hV, V.min'_le x hxV, V.le_max' x hxV⟩)
      (blockInterval_subset V _)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hV
    ext B; simp only [Finpartition.parts_eq_empty_iff.mpr rfl]

/-- Restricting `π` to `I ∈ σ.parts` when `π ≪ σ` yields `NC'(I)`. -/
theorem IsNoncrossing.isNCPrime_restrict_of_ncTightLe {π σ : Finpartition V} (hπ : π.IsNoncrossing)
    (h : π.NCTightLe σ) {I : Finset α} (hI : I ∈ σ.parts) :
    (π.restrict (σ.le hI)).IsNCPrime := (isNCPrime_iff _).mpr
  ⟨hπ.restrict (σ.le hI), fun hIne ↦ by
    rcases (π.sameBlock_iff _ _).mp (h.sameBlock_min'_max' hI hIne) with ⟨A, hA, hminA, hmaxA⟩
    rcases h.le hA with ⟨I', hI', hAI'⟩
    obtain rfl := σ.eq_of_mem_parts hI hI' (I.min'_mem hIne) (hAI' hminA)
    exact (sameBlock_iff _ _ _).mpr ⟨A, by
      rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
      exact ⟨(π.nonempty_of_mem_parts hA).ne_empty, A, hA, Finset.inter_eq_left.mpr hAI'⟩,
      hminA, hmaxA⟩⟩

/-- Binding prime non-crossing partitions over `σ` tightly refines `σ`. -/
theorem IsNoncrossing.ncTightLe_bind_of_isNCPrime {σ : Finpartition V}
    (τ : ∀ I ∈ σ.parts, Finpartition I) (hτ : ∀ I hI, (τ I hI).IsNCPrime) :
    (σ.bind τ).NCTightLe σ := (ncTightLe_iff _ _).mpr
  ⟨Finpartition.bind_le σ τ, fun I hI hIne ↦ by
    rcases (sameBlock_iff _ _ _).mp ((hτ I hI).sameBlock_min'_max' hIne) with ⟨B, hB, hmin, hmax⟩
    exact (sameBlock_iff _ _ _).mpr ⟨B, Finpartition.mem_bind.mpr ⟨I, hI, hB⟩, hmin, hmax⟩⟩

/-- Outer blocks of `σ.bind τ` (for `σ ∈ Int(V)`, `τ_I ∈ NC'(I)`) are `{B^o(τ_I)}`. -/
theorem outerBlocks_bind_of_isIntervalPartition {σ : Finpartition V} (hσ : σ.IsIntervalPartition)
    (τ : ∀ I ∈ σ.parts, Finpartition I) (hτ : ∀ I hI, (τ I hI).IsNCPrime) :
    (σ.bind τ).outerBlocks =
      σ.parts.attach.image fun I ↦ (τ I.val I.property).outerBlockPrime
          (σ.nonempty_of_mem_parts I.property) := by
  have hnc : (σ.bind τ).IsNoncrossing := hσ.isNoncrossing.bind fun I hI ↦ (hτ I hI).isNoncrossing
  ext B; rw [mem_outerBlocks_iff, Finset.mem_image]
  constructor
  · intro hBout
    rcases Finpartition.mem_bind.mp hBout.mem_parts with ⟨I, hI, hBI⟩
    refine ⟨⟨I, hI⟩, Finset.mem_attach _ _, by_contra fun hne ↦ ?_⟩
    rcases ((hτ I hI).isNoncrossing.isInnerBlock_iff_forall B).mp
      ((hτ I hI).isInnerBlock_of_ne_outerBlockPrime (σ.nonempty_of_mem_parts hI) hBI (Ne.symm hne))
      with ⟨-, A, hAI, hAB, i, hiA, k, hkA, hfor⟩
    exact hBout.not_isInnerBlock ((hnc.isInnerBlock_iff_forall B).mpr
      ⟨hBout.mem_parts, A, Finpartition.mem_bind.mpr ⟨I, hI, hAI⟩, hAB, i, hiA, k, hkA, hfor⟩)
  · rintro ⟨⟨I, hI⟩, -, rfl⟩
    refine (isOuterBlock_iff _ _).mpr
      ⟨Finpartition.mem_bind.mpr ⟨I, hI, (τ I hI).outerBlockPrime_mem_parts _⟩, fun hIn ↦ ?_⟩
    rcases (hnc.isInnerBlock_iff_forall _).mp hIn with ⟨-, A, hA, hAB, i, hiA, k, hkA, hfor⟩
    rcases Finpartition.mem_bind.mp hA with ⟨J, hJ, hAJ⟩
    have hm := hfor (I.min' (σ.nonempty_of_mem_parts hI)) ((τ I hI).min'_mem_outerBlockPrime _)
    obtain rfl : J = I := σ.eq_of_mem_parts hJ hI
      ((isIntervalPartition_iff σ).mp hσ J hJ i (σ.le hJ ((τ J hJ).le hAJ hiA)) _
        (σ.le hI (I.min'_mem _)) k (σ.le hJ ((τ J hJ).le hAJ hkA))
        hm.1.le hm.2.le ((τ J hJ).le hAJ hiA) ((τ J hJ).le hAJ hkA)) (I.min'_mem _)
    exact ((hτ J hJ).isOuterBlock_outerBlockPrime _).not_isInnerBlock
      (((hτ J hJ).isNoncrossing.isInnerBlock_iff_forall _).mpr
        ⟨(τ J hJ).outerBlockPrime_mem_parts _, A, hAJ, hAB, i, hiA, k, hkA, hfor⟩)

/-- Inner blocks of `σ.bind τ` (for `σ ∈ Int(V)`, `τ_I ∈ NC'(I)`) are `⋃_I innerBlocks(τ_I)`. -/
theorem innerBlocks_bind_of_isIntervalPartition {σ : Finpartition V} (hσ : σ.IsIntervalPartition)
    (τ : ∀ I ∈ σ.parts, Finpartition I) (hτ : ∀ I hI, (τ I hI).IsNCPrime) :
    (σ.bind τ).innerBlocks = σ.parts.attach.biUnion fun I ↦ (τ I.val I.property).innerBlocks := by
  have hout := outerBlocks_bind_of_isIntervalPartition hσ τ hτ
  ext B; rw [Finset.mem_biUnion]
  constructor
  · intro hBin
    rcases Finpartition.mem_bind.mp ((σ.bind τ).innerBlocks_subset_parts hBin) with ⟨I, hI, hBI⟩
    refine ⟨⟨I, hI⟩, Finset.mem_attach _ _, ?_⟩
    rw [innerBlocks_eq_erase_outerBlockPrime (hτ I hI) (σ.nonempty_of_mem_parts hI),
      Finset.mem_erase]
    exact ⟨fun heq ↦ (((σ.bind τ).mem_outerBlocks_iff B).mp
      (hout ▸ Finset.mem_image.mpr ⟨⟨I, hI⟩, Finset.mem_attach _ _, heq.symm⟩)).not_isInnerBlock
      (((σ.bind τ).mem_innerBlocks_iff B).mp hBin), hBI⟩
  · rintro ⟨⟨I, hI⟩, -, hBI⟩
    rw [innerBlocks_eq_erase_outerBlockPrime (hτ I hI) (σ.nonempty_of_mem_parts hI),
      Finset.mem_erase] at hBI
    refine (Finset.mem_union.mp (innerBlocks_union_outerBlocks (σ.bind τ) ▸
      Finpartition.mem_bind.mpr ⟨I, hI, hBI.2⟩)).resolve_right fun hOut ↦ ?_
    rcases Finset.mem_image.mp (hout ▸ hOut) with ⟨⟨J, hJ⟩, -, hEq⟩
    obtain rfl : J = I := σ.eq_of_mem_parts hJ hI (J.min'_mem _)
      ((τ I hI).le hBI.2 (hEq ▸ (τ J hJ).min'_mem_outerBlockPrime (σ.nonempty_of_mem_parts hJ)))
    exact hBI.1 hEq.symm

/-- `intervalClosure (σ.bind τ) _ = σ` for `σ ∈ Int(V)` and `τ_I ∈ NC'(I)`. -/
theorem intervalClosure_bind_of_isIntervalPartition {σ : Finpartition V}
    (hσ : σ.IsIntervalPartition) (τ : ∀ I ∈ σ.parts, Finpartition I)
    (hτ : ∀ I hI, (τ I hI).IsNCPrime) :
    intervalClosure (σ.bind τ)
      (hσ.isNoncrossing.bind fun I hI ↦ (hτ I hI).isNoncrossing) = σ := by
  have hspan : ∀ J : σ.parts,
      blockInterval V ((τ J.val J.property).outerBlockPrime
          (σ.nonempty_of_mem_parts J.property)) = J.val :=
    fun ⟨J, hJ⟩ ↦ Finset.Subset.antisymm (fun x hx ↦ by
      rcases (mem_blockInterval_iff V _ x).mp hx with ⟨hxV, i, hi, k, hk, hix, hxk⟩
      have hBo := (τ J hJ).outerBlockPrime_mem_parts (σ.nonempty_of_mem_parts hJ)
      exact (isIntervalPartition_iff σ).mp hσ J hJ i (σ.le hJ ((τ J hJ).le hBo hi)) x hxV k
        (σ.le hJ ((τ J hJ).le hBo hk)) hix hxk ((τ J hJ).le hBo hi) ((τ J hJ).le hBo hk))
      fun x hx ↦ (mem_blockInterval_iff V _ x).mpr
        ⟨σ.le hJ hx, J.min' (σ.nonempty_of_mem_parts hJ), (τ J hJ).min'_mem_outerBlockPrime _,
          J.max' (σ.nonempty_of_mem_parts hJ), (hτ J hJ).max'_mem_outerBlockPrime _,
          J.min'_le x hx, J.le_max' x hx⟩
  ext I; rw [parts_intervalClosure, outerBlocks_bind_of_isIntervalPartition hσ τ hτ,
    Finset.image_image, Finset.mem_image]
  constructor
  · rintro ⟨J, -, hJI⟩; change blockInterval V _ =
      I at hJI; rw [hspan J] at hJI; exact hJI ▸ J.property
  · intro hI; exact ⟨⟨I, hI⟩, Finset.mem_attach _ _, hspan ⟨I, hI⟩⟩

private lemma sigma_ncPrime_ext {P : Finpartition V → Prop}
    {σ₁ σ₂ : {σ : Finpartition V // P σ}} (hσ : σ₁ = σ₂)
    {τ₁ : ∀ I : σ₁.val.parts, {τ : Finpartition I.val // τ.IsNCPrime}}
    {τ₂ : ∀ I : σ₂.val.parts, {τ : Finpartition I.val // τ.IsNCPrime}}
    (hτ : ∀ (I : Finset α) (h1 : I ∈ σ₁.val.parts) (h2 : I ∈ σ₂.val.parts),
      (τ₁ ⟨I, h1⟩).val = (τ₂ ⟨I, h2⟩).val) :
    (⟨σ₁, τ₁⟩ : Σ σ : {σ : Finpartition V // P σ},
      ∀ I : σ.val.parts, {τ : Finpartition I.val // τ.IsNCPrime}) = ⟨σ₂, τ₂⟩ := by
  subst hσ; congr 1; funext ⟨I, hI⟩; exact Subtype.ext (hτ I hI hI)

private lemma prod_image_outerBlockPrime {R : Type*} [CommSemiring R] (P : Finpartition V)
    (τ : ∀ B : P.parts, {τ : Finpartition B.val // τ.IsNCPrime}) (w : Finset α → R) :
    ∏ x ∈ P.parts.attach.image (fun B ↦ (τ B).val.outerBlockPrime
        (P.nonempty_of_mem_parts B.property)),
        w x =
      ∏ B : P.parts, w ((τ B).val.outerBlockPrime (P.nonempty_of_mem_parts B.property)) := by
  rw [Finset.prod_image]
  · rfl
  · intro B₁ _ B₂ _ hEq
    have hEq' : (τ B₁).val.outerBlockPrime (P.nonempty_of_mem_parts B₁.property) =
        (τ B₂).val.outerBlockPrime (P.nonempty_of_mem_parts B₂.property) := hEq
    exact Subtype.ext (P.eq_of_mem_parts B₁.property B₂.property (B₁.val.min'_mem _) ((τ B₂).val.le
      ((τ B₂).val.outerBlockPrime_mem_parts _) (hEq' ▸ (τ B₁).val.min'_mem_outerBlockPrime _)))

private lemma prod_biUnion_innerBlocks {R : Type*} [CommSemiring R] (P : Finpartition V)
    (τ : ∀ B : P.parts, {τ : Finpartition B.val // τ.IsNCPrime}) (w : Finset α → R) :
    ∏ C ∈ P.parts.attach.biUnion (fun B ↦ (τ B).val.innerBlocks), w C =
      ∏ B : P.parts, ∏ C ∈ (τ B).val.innerBlocks, w C := by
  rw [Finset.prod_biUnion]
  · rfl
  · intro B₁ _ B₂ _ hne
    change Disjoint (τ B₁).val.innerBlocks (τ B₂).val.innerBlocks
    refine Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ ?_
    have h1 := (τ B₁).val.innerBlocks_subset_parts hC₁
    have h2 := (τ B₂).val.innerBlocks_subset_parts hC₂
    rcases (τ B₁).val.nonempty_of_mem_parts h1 with ⟨x, hxC⟩
    exact hne (Subtype.ext (P.eq_of_mem_parts B₁.property B₂.property ((τ B₁).val.le h1 hxC)
        ((τ B₂).val.le h2 hxC)))

/-- Canonical equivalence `NC(V) ≃ Σ_{σ ∈ Int(V)} Π_{I ∈ σ} NC'(I)`. -/
noncomputable def ncEquivIntervalPrime (V : Finset α) :
    {π : Finpartition V // π.IsNoncrossing} ≃
      Σ (σ : {σ : Finpartition V // σ.IsIntervalPartition}),
        ∀ I : σ.val.parts, {τ : Finpartition I.val // τ.IsNCPrime} where
  toFun π :=
    ⟨⟨intervalClosure π.val π.property, isIntervalPartition_intervalClosure π.val π.property⟩,
      fun I ↦ ⟨π.val.restrict ((intervalClosure π.val π.property).le I.property),
        π.property.isNCPrime_restrict_of_ncTightLe
            (ncTightLe_intervalClosure π.val π.property) I.property⟩⟩
  invFun p :=
    ⟨p.1.val.bind fun I hI ↦ (p.2 ⟨I, hI⟩).val,
      p.1.property.isNoncrossing.bind fun I hI ↦ (p.2 ⟨I, hI⟩).property.isNoncrossing⟩
  left_inv π := Subtype.ext (Finpartition.bind_restrict
      (ncTightLe_intervalClosure π.val π.property).le)
  right_inv := fun ⟨⟨_, hσ⟩, τ⟩ ↦
    sigma_ncPrime_ext (Subtype.ext (intervalClosure_bind_of_isIntervalPartition hσ
      (fun I hI ↦ (τ ⟨I, hI⟩).val) (fun I hI ↦ (τ ⟨I, hI⟩).property))) fun _ _ hI ↦
      Finpartition.restrict_bind hI

@[simp]
theorem ncEquivIntervalPrime_apply_fst (V : Finset α)
    (π : {π : Finpartition V // π.IsNoncrossing}) :
    (ncEquivIntervalPrime V π).1.val = intervalClosure π.val π.property := by rfl

@[simp]
theorem ncEquivIntervalPrime_symm_apply (V : Finset α)
    (p : Σ (σ : {σ : Finpartition V // σ.IsIntervalPartition}),
      ∀ I : σ.val.parts, {τ : Finpartition I.val // τ.IsNCPrime}) :
    ((ncEquivIntervalPrime V).symm p).val = p.1.val.bind fun I hI ↦ (p.2 ⟨I, hI⟩).val := by rfl

/-- Weighted outer/inner sum factorization over `NC(V)`. -/
theorem sum_isNoncrossing_prod_outer_inner {R : Type*} [CommSemiring R]
    (V : Finset α) (fOut fIn : Finset α → R) :
    ∑ π : {π : Finpartition V // π.IsNoncrossing},
      (∏ B ∈ π.val.outerBlocks, fOut B) * (∏ C ∈ π.val.innerBlocks, fIn C) =
    ∑ σ : {σ : Finpartition V // σ.IsIntervalPartition},
      ∏ I : σ.val.parts,
        ∑ τ : {τ : Finpartition I.val // τ.IsNCPrime},
          fOut (τ.val.outerBlockPrime (σ.val.nonempty_of_mem_parts I.property)) *
            ∏ C ∈ τ.val.innerBlocks, fIn C := by
  rw [← Fintype.sum_equiv (ncEquivIntervalPrime V).symm _ _ (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [ncEquivIntervalPrime_symm_apply]
  rw [outerBlocks_bind_of_isIntervalPartition σ.property _ (fun _ hI ↦ (τ ⟨_, hI⟩).property),
    innerBlocks_bind_of_isIntervalPartition σ.property _ (fun _ hI ↦ (τ ⟨_, hI⟩).property),
    prod_image_outerBlockPrime σ.val τ fOut, prod_biUnion_innerBlocks σ.val τ fIn,
    ← Finset.prod_mul_distrib]

end BlockIntervalsAndClosure

section EndpointSubsetsAndInnerSingletons

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- The inner singleton blocks of `π`: all blocks in `π.innerBlocks` of size `1`. -/
def innerSingletons (π : Finpartition V) : Finset (Finset α) :=
  π.innerBlocks.filter fun B ↦ #B = 1

/-- Definitional unfolding of `Finpartition.innerSingletons`. -/
theorem innerSingletons_def (π : Finpartition V) :
    π.innerSingletons = π.innerBlocks.filter (fun B ↦ #B = 1) := by rfl

/-- `B ∈ π.innerSingletons` iff `π.IsInnerBlock B` and `#B = 1`. -/
@[simp, grind =]
theorem mem_innerSingletons_iff (π : Finpartition V) (B : Finset α) :
    B ∈ π.innerSingletons ↔ π.IsInnerBlock B ∧ #B = 1 := by
  rw [innerSingletons_def, Finset.mem_filter, mem_innerBlocks_iff]

/-- `π.innerSingletons = π.innerBlocks ∩ π.singletonBlocks`. -/
theorem innerSingletons_eq_inter_singletonBlocks (π : Finpartition V) :
    π.innerSingletons = π.innerBlocks ∩ π.singletonBlocks := by
  ext B; simp only [mem_innerSingletons_iff, Finset.mem_inter, mem_innerBlocks_iff,
    mem_singletonBlocks_iff]
  exact ⟨fun h ↦ ⟨h.1, h.1.mem_parts, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩

/-- The non-singleton inner blocks of `π`: inner blocks of cardinality `≠ 1`. -/
def nonSingletonInnerBlocks (π : Finpartition V) : Finset (Finset α) :=
  π.innerBlocks.filter fun B ↦ #B ≠ 1

/-- Definitional unfolding of `Finpartition.nonSingletonInnerBlocks`. -/
theorem nonSingletonInnerBlocks_def (π : Finpartition V) :
    π.nonSingletonInnerBlocks = π.innerBlocks.filter (fun B ↦ #B ≠ 1) := by rfl

/-- `B ∈ π.nonSingletonInnerBlocks` iff `π.IsInnerBlock B` and `#B ≠ 1`. -/
@[simp, grind =]
theorem mem_nonSingletonInnerBlocks_iff (π : Finpartition V) (B : Finset α) :
    B ∈ π.nonSingletonInnerBlocks ↔ π.IsInnerBlock B ∧ #B ≠ 1 := by
  rw [nonSingletonInnerBlocks_def, Finset.mem_filter, mem_innerBlocks_iff]

/-- `π.innerSingletons ∪ π.nonSingletonInnerBlocks = π.innerBlocks`. -/
theorem innerSingletons_union_nonSingletonInnerBlocks (π : Finpartition V) :
    π.innerSingletons ∪ π.nonSingletonInnerBlocks = π.innerBlocks := by
  ext B; simp only [Finset.mem_union, mem_innerSingletons_iff, mem_nonSingletonInnerBlocks_iff,
    mem_innerBlocks_iff]
  by_cases hc : #B = 1 <;> simp [hc]

/-- `π.innerSingletons` and `π.nonSingletonInnerBlocks` are disjoint. -/
theorem disjoint_innerSingletons_nonSingletonInnerBlocks (π : Finpartition V) :
    Disjoint π.innerSingletons π.nonSingletonInnerBlocks := Finset.disjoint_left.mpr fun B h1 h2 ↦
  ((π.mem_nonSingletonInnerBlocks_iff B).mp h2).2 ((π.mem_innerSingletons_iff B).mp h1).2

/-- Subsets `Λ ⊆ V` containing both `V.min' hV` and `V.max' hV`. -/
def endpointSubsets (V : Finset α) (hV : V.Nonempty) : Finset (Finset α) :=
  V.powerset.filter fun Λ ↦ V.min' hV ∈ Λ ∧ V.max' hV ∈ Λ

/-- Definitional unfolding of `Finpartition.endpointSubsets`. -/
theorem endpointSubsets_def (V : Finset α) (hV : V.Nonempty) :
    endpointSubsets V hV = V.powerset.filter (fun Λ ↦ V.min' hV ∈ Λ ∧ V.max' hV ∈ Λ) := by rfl

/-- `Λ ∈ endpointSubsets V hV` iff `Λ ⊆ V`, `V.min' hV ∈ Λ`, and `V.max' hV ∈ Λ`. -/
@[simp, grind =]
theorem mem_endpointSubsets_iff (V : Finset α) (hV : V.Nonempty) (Λ : Finset α) :
    Λ ∈ endpointSubsets V hV ↔ Λ ⊆ V ∧ V.min' hV ∈ Λ ∧ V.max' hV ∈ Λ := by
  rw [endpointSubsets_def, Finset.mem_filter, Finset.mem_powerset]

/-- `#(endpointSubsets V hV) = 2 ^ #(V \ {V.min' hV, V.max' hV})`. -/
theorem card_endpointSubsets (V : Finset α) (hV : V.Nonempty) :
    #(endpointSubsets V hV) = 2 ^ #(V \ {V.min' hV, V.max' hV}) := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun Λ _ ↦ Λ \ {V.min' hV, V.max' hV})
    (fun Λ hΛ ↦ Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff ((mem_endpointSubsets_iff V hV Λ).mp hΛ).1 Finset.Subset.rfl))
    (fun Λ₁ hΛ₁ Λ₂ hΛ₂ heq ↦ by
      have h1 := (mem_endpointSubsets_iff V hV Λ₁).mp hΛ₁
      have h2 := (mem_endpointSubsets_iff V hV Λ₂).mp hΛ₂
      ext x; by_cases hx : x ∈ ({V.min' hV, V.max' hV} : Finset α)
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨fun _ ↦ h2.2.1, fun _ ↦ h1.2.1⟩
        · rw [Finset.mem_singleton.mp hx']; exact ⟨fun _ ↦ h2.2.2, fun _ ↦ h1.2.2⟩
      · simpa [Finset.mem_sdiff, hx] using Finset.ext_iff.mp heq x)
    fun U hU ↦ by
      rw [Finset.mem_powerset] at hU
      refine ⟨U ∪ {V.min' hV, V.max' hV}, (mem_endpointSubsets_iff V hV _).mpr
        ⟨Finset.union_subset (hU.trans Finset.sdiff_subset) fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact V.min'_mem hV
            · rw [Finset.mem_singleton.mp hx']; exact V.max'_mem hV,
          Finset.mem_union_right _ (Finset.mem_insert_self _ _),
          Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun h ↦ h.1.resolve_right h.2,
        fun hxU ↦ ⟨Or.inl hxU, (Finset.mem_sdiff.mp (hU hxU)).2⟩⟩

/-- When `2 ≤ #V`, `#(endpointSubsets V hV) = 2 ^ (#V - 2)`. -/
theorem card_endpointSubsets_of_two_le (V : Finset α) (hV : V.Nonempty) (hcard : 2 ≤ #V) :
    #(endpointSubsets V hV) = 2 ^ (#V - 2) := by
  rw [card_endpointSubsets V hV]
  have hmin_ne : V.min' hV ≠ V.max' hV := by
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      Finset.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ((V.min'_le x hx).trans_lt (hlt.trans_le (V.le_max' y hy))).ne
    · exact ((V.min'_le y hy).trans_lt (hlt.trans_le (V.le_max' x hx))).ne
  have hsub : ({V.min' hV, V.max' hV} : Finset α) ⊆ V := fun _ hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact V.min'_mem hV
    · rw [Finset.mem_singleton.mp hx']; exact V.max'_mem hV
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hmin_ne]

/-- When `#V = 1`, `#(endpointSubsets V hV) = 1`. -/
theorem card_endpointSubsets_of_card_eq_one (V : Finset α) (hV : V.Nonempty) (hcard : #V = 1) :
    #(endpointSubsets V hV) = 1 := by
  rw [card_endpointSubsets V hV]; obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hsub : ({x} : Finset α) \ {({x} : Finset α).min' hV, ({x} : Finset α).max' hV} = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun _ hy ↦ by
      rcases Finset.mem_sdiff.mp hy with ⟨hyx, hyn⟩; rw [Finset.mem_singleton.mp hyx] at hyn
      exact hyn (by simp)
  rw [hsub, Finset.card_empty, pow_zero]

/-- Prime non-crossing partition of `V` with outer block `Λ ∈ endpointSubsets V hV` and singleton
inner blocks `{x}` for `x ∈ V \ Λ`. -/
def partitionOfEndpointSubset (hV : V.Nonempty) {Λ : Finset α}
    (hΛ : Λ ∈ endpointSubsets V hV) : Finpartition V where
  parts := insert Λ ((V \ Λ).image fun x ↦ {x})
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne ↦ by
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hB₁ hB₂
    change Disjoint B₁ B₂; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases hB₁ with rfl | ⟨_, hy₁, rfl⟩ <;> rcases hB₂ with rfl | ⟨_, hy₂, rfl⟩
    · exact hne rfl
    · rw [Finset.mem_singleton] at hx₂; subst hx₂; exact (Finset.mem_sdiff.mp hy₂).2 hx₁
    · rw [Finset.mem_singleton] at hx₁; subst hx₁; exact (Finset.mem_sdiff.mp hy₁).2 hx₂
    · rw [Finset.mem_singleton] at hx₁ hx₂; subst hx₁ hx₂; exact hne rfl
  sup_parts := le_antisymm (Finset.sup_le fun B hB ↦ by
      rcases Finset.mem_insert.mp hB with hBL | hB'
      · exact hBL ▸ ((mem_endpointSubsets_iff V hV Λ).mp hΛ).1
      · rcases Finset.mem_image.mp hB' with ⟨_, hy, rfl⟩
        exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hy).1)
    fun x hx ↦ if hxΛ : x ∈ Λ then Finset.mem_sup.mpr ⟨Λ, Finset.mem_insert_self Λ _, hxΛ⟩ else
      Finset.mem_sup.mpr ⟨{x}, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hx, hxΛ⟩)), Finset.mem_singleton_self x⟩
  bot_notMem hbot := by
    rcases Finset.mem_insert.mp hbot with hΛe | hB'
    · exact (Finset.Nonempty.ne_empty ⟨V.min' hV, ((mem_endpointSubsets_iff V hV Λ).mp hΛ).2.1⟩)
        hΛe.symm
    · rcases Finset.mem_image.mp hB' with ⟨y, -, hye⟩
      exact (Finset.singleton_nonempty y).ne_empty hye

@[simp]
theorem parts_partitionOfEndpointSubset (hV : V.Nonempty) {Λ : Finset α}
    (hΛ : Λ ∈ endpointSubsets V hV) :
    (partitionOfEndpointSubset hV hΛ).parts = insert Λ ((V \ Λ).image fun x ↦ {x}) := by rfl

@[simp]
theorem outerBlockPrime_partitionOfEndpointSubset (hV : V.Nonempty) {Λ : Finset α}
    (hΛ : Λ ∈ endpointSubsets V hV) :
    (partitionOfEndpointSubset hV hΛ).outerBlockPrime hV = Λ :=
  (partitionOfEndpointSubset hV hΛ).eq_of_mem_parts
    ((partitionOfEndpointSubset hV hΛ).outerBlockPrime_mem_parts hV)
    (parts_partitionOfEndpointSubset hV hΛ ▸ Finset.mem_insert_self Λ _)
    ((partitionOfEndpointSubset hV hΛ).min'_mem_outerBlockPrime hV)
    ((mem_endpointSubsets_iff V hV Λ).mp hΛ).2.1

/-- `partitionOfEndpointSubset hV hΛ` is prime with all inner blocks singletons. -/
theorem isNCPrime_and_innerBlocks_subset_partitionOfEndpointSubset (hV : V.Nonempty)
    {Λ : Finset α} (hΛ : Λ ∈ endpointSubsets V hV) :
    (partitionOfEndpointSubset hV hΛ).IsNCPrime ∧
      (partitionOfEndpointSubset hV hΛ).innerBlocks ⊆
        (partitionOfEndpointSubset hV hΛ).singletonBlocks := by
  let π := partitionOfEndpointSubset hV hΛ
  have hΛp := (mem_endpointSubsets_iff V hV Λ).mp hΛ
  have hsing : ∀ {B : Finset α} {x y : α}, B ∈ π.parts → x ∈ B → y ∈ B → x < y → B = Λ :=
    fun hB hx hy hxy ↦ by
      rcases Finset.mem_insert.mp (parts_partitionOfEndpointSubset hV hΛ ▸ hB) with rfl | hB'
      · rfl
      · rcases Finset.mem_image.mp hB' with ⟨_, -, rfl⟩
        rw [Finset.mem_singleton] at hx hy; exact (hxy.ne (hx.trans hy.symm)).elim
  have hprime : π.IsNCPrime := (isNCPrime_iff π).mpr
    ⟨isNoncrossing_iff.mpr fun _ hB _ hC _ ha _ hb _ hc _ hd hab hbc hcd ↦
      (hsing hB ha hc (hab.trans hbc)).trans (hsing hC hb hd (hbc.trans hcd)).symm,
     fun _ ↦ (π.sameBlock_iff _ _).mpr
      ⟨Λ, parts_partitionOfEndpointSubset hV hΛ ▸ Finset.mem_insert_self Λ _, hΛp.2.1, hΛp.2.2⟩⟩
  refine ⟨hprime, fun B hB ↦ ?_⟩
  rw [innerBlocks_eq_erase_outerBlockPrime hprime hV,
    outerBlockPrime_partitionOfEndpointSubset hV hΛ, Finset.mem_erase] at hB
  rcases Finset.mem_insert.mp (parts_partitionOfEndpointSubset hV hΛ ▸ hB.2) with rfl | hB'
  · exact (hB.1 rfl).elim
  · rcases Finset.mem_image.mp hB' with ⟨x, -, rfl⟩
    exact mem_singletonBlocks_iff.mpr ⟨hB.2, Finset.card_singleton x⟩

/-- If `π ∈ NC'(V)` has only singleton inner blocks, `π.innerBlocks = {{x} | x ∈ V \ B^o(π)}`. -/
theorem IsNCPrime.innerBlocks_eq_image_sdiff_outerBlockPrime {π : Finpartition V}
    (hπ : π.IsNCPrime) (hV : V.Nonempty) (hinner : π.innerBlocks ⊆ π.singletonBlocks) :
    π.innerBlocks = (V \ π.outerBlockPrime hV).image fun x ↦ {x} := by
  ext B; rw [Finset.mem_image]
  constructor
  · intro hB
    have hBs := mem_singletonBlocks_iff.mp (hinner hB)
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hBs.2
    exact ⟨x, Finset.mem_sdiff.mpr ⟨π.le hBs.1 (Finset.mem_singleton_self x), fun hxBo ↦
      (hπ.isOuterBlock_outerBlockPrime hV).not_isInnerBlock
        (π.eq_of_mem_parts hBs.1 (π.outerBlockPrime_mem_parts hV)
          (Finset.mem_singleton_self x) hxBo ▸ (π.mem_innerBlocks_iff _).mp hB)⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases Finset.mem_sdiff.mp hx with ⟨hxV, hxBo⟩; rcases π.exists_mem hxV with ⟨C, hC, hxC⟩
    have hCin : C ∈ π.innerBlocks := (π.mem_innerBlocks_iff C).mpr
      (hπ.isInnerBlock_of_ne_outerBlockPrime hV hC fun heq ↦ hxBo (heq ▸ hxC))
    obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (mem_singletonBlocks_iff.mp (hinner hCin)).2
    rwa [Finset.mem_singleton.mp hxC]

/-- Canonical bijection `{π ∈ NC'(V) // π.innerBlocks ⊆ π.singletonBlocks} ≃ endpointSubsets V`. -/
def ncPrimeInnerSingletonEquiv (V : Finset α) (hV : V.Nonempty) :
    {π : Finpartition V // π.IsNCPrime ∧ π.innerBlocks ⊆ π.singletonBlocks} ≃
      {Λ : Finset α // Λ ∈ endpointSubsets V hV} where
  toFun π := ⟨π.val.outerBlockPrime hV, (mem_endpointSubsets_iff V hV _).mpr
    ⟨π.val.le (π.val.outerBlockPrime_mem_parts hV), π.val.min'_mem_outerBlockPrime hV,
      π.property.1.max'_mem_outerBlockPrime hV⟩⟩
  invFun Λ := ⟨partitionOfEndpointSubset hV Λ.property,
    isNCPrime_and_innerBlocks_subset_partitionOfEndpointSubset hV Λ.property⟩
  left_inv π := by
    apply Subtype.ext; ext B
    rw [parts_partitionOfEndpointSubset,
      ← π.property.1.innerBlocks_eq_image_sdiff_outerBlockPrime hV π.property.2,
      innerBlocks_eq_erase_outerBlockPrime π.property.1 hV,
      Finset.insert_erase (π.val.outerBlockPrime_mem_parts hV)]
  right_inv Λ := Subtype.ext (outerBlockPrime_partitionOfEndpointSubset hV Λ.property)

@[simp]
theorem ncPrimeInnerSingletonEquiv_apply (V : Finset α) (hV : V.Nonempty)
    (π : {π : Finpartition V // π.IsNCPrime ∧ π.innerBlocks ⊆ π.singletonBlocks}) :
    (ncPrimeInnerSingletonEquiv V hV π).val = π.val.outerBlockPrime hV := by rfl

@[simp]
theorem ncPrimeInnerSingletonEquiv_symm_apply (V : Finset α) (hV : V.Nonempty)
    (Λ : {Λ : Finset α // Λ ∈ endpointSubsets V hV}) :
    ((ncPrimeInnerSingletonEquiv V hV).symm Λ).val = partitionOfEndpointSubset hV Λ.property :=
        by rfl

/-- When `2 ≤ #V`, there are `2 ^ (#V - 2)` prime partitions with singleton inner blocks. -/
theorem card_ncPrimeInnerSingleton_of_two_le (V : Finset α) (hV : V.Nonempty) (hcard : 2 ≤ #V) :
    Fintype.card {π : Finpartition V // π.IsNCPrime ∧ π.innerBlocks ⊆ π.singletonBlocks} =
      2 ^ (#V - 2) := by
  rw [Fintype.card_congr (ncPrimeInnerSingletonEquiv V hV), Fintype.card_coe,
    card_endpointSubsets_of_two_le V hV hcard]

/-- Weighted sum equality between `endpointSubsets V hV` and prime partitions with singleton
inner blocks. -/
theorem sum_endpointSubsets_eq_sum_ncPrime_innerSingleton {R : Type*} [CommSemiring R]
    (V : Finset α) (hV : V.Nonempty) (a : α → R) (f : Finset α → R) :
    ∑ Λ ∈ endpointSubsets V hV, (∏ i ∈ V \ Λ, a i) * f Λ =
      ∑ π : {π : Finpartition V // π.IsNCPrime ∧ π.innerBlocks ⊆ π.singletonBlocks},
        (∏ B ∈ π.val.innerBlocks, ∏ i ∈ B, a i) * f (π.val.outerBlockPrime hV) := by
  symm; rw [← Finset.sum_coe_sort (endpointSubsets V hV)]
  refine Fintype.sum_equiv (ncPrimeInnerSingletonEquiv V hV) _ _ fun π ↦ ?_
  simp only [ncPrimeInnerSingletonEquiv_apply]; congr 1
  rw [π.property.1.innerBlocks_eq_image_sdiff_outerBlockPrime hV π.property.2,
    Finset.prod_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
  exact Finset.prod_congr rfl fun x _ ↦ Finset.prod_singleton a x

/-- Degeneration at `t = 0` of the `(a, t)` singleton-subset sum over `NC'(V)` for `1 < #V`. -/
theorem sum_ncPrime_singletonSubsets_zero_eq_sum_endpointSubsets {R : Type*} [CommSemiring R]
    (V : Finset α) (hV : V.Nonempty) (hcard : 1 < #V) (a : α → R) (f : Finset α → R) :
    ∑ π : {π : Finpartition V // π.IsNCPrime},
      ∑ S ∈ π.val.singletonBlocks.powerset,
        (∏ B ∈ S, ∏ i ∈ B, a i) * (0 : R) ^ (#(π.val.parts \ S) - 1) *
          (∏ B ∈ π.val.parts \ S, f B) =
      ∑ Λ ∈ endpointSubsets V hV, (∏ i ∈ V \ Λ, a i) * f Λ := by
  rw [sum_endpointSubsets_eq_sum_ncPrime_innerSingleton V hV a f]
  have heval : ∀ π : {π : Finpartition V // π.IsNCPrime},
      ∑ S ∈ π.val.singletonBlocks.powerset,
        (∏ B ∈ S, ∏ i ∈ B, a i) * (0 : R) ^ (#(π.val.parts \ S) - 1) *
          (∏ B ∈ π.val.parts \ S, f B) =
        if π.val.innerBlocks ⊆ π.val.singletonBlocks then
          (∏ B ∈ π.val.innerBlocks, ∏ i ∈ B, a i) * f (π.val.outerBlockPrime hV) else 0 :=
              fun π ↦ by
    rw [Finset.sum_congr rfl fun S hS ↦ (show _ = if S = π.val.innerBlocks then
        (∏ B ∈ π.val.innerBlocks, ∏ i ∈ B, a i) * f (π.val.outerBlockPrime hV) else 0 by
      rw [Finset.mem_powerset] at hS
      have hBo : π.val.outerBlockPrime hV ∈ π.val.parts \ S :=
        Finset.mem_sdiff.mpr ⟨π.val.outerBlockPrime_mem_parts hV, fun hm ↦
          π.property.card_outerBlockPrime_ne_one hV hcard (mem_singletonBlocks_iff.mp (hS hm)).2⟩
      by_cases hSeq : S = π.val.innerBlocks
      · subst hSeq
        have hsd : π.val.parts \ π.val.innerBlocks = {π.val.outerBlockPrime hV} := by
          ext B; rw [Finset.mem_sdiff, innerBlocks_eq_erase_outerBlockPrime π.property hV,
            Finset.mem_erase, Finset.mem_singleton]
          exact ⟨fun h ↦ by_contra fun hne ↦ h.2 ⟨hne, h.1⟩,
            fun h ↦ ⟨h ▸ π.val.outerBlockPrime_mem_parts hV, fun hc ↦ hc.1 h⟩⟩
        rw [ite_eq_left rfl, hsd, Finset.card_singleton, Nat.sub_self, pow_zero, mul_one,
          Finset.prod_singleton]
      · rw [ite_eq_right hSeq]
        have hsub : S ⊆ π.val.innerBlocks := fun B hBS ↦ (π.val.mem_innerBlocks_iff B).mpr
          (π.property.isInnerBlock_of_ne_outerBlockPrime hV (π.val.singletonBlocks_subset_parts
              (hS hBS))
            fun hEq ↦ π.property.card_outerBlockPrime_ne_one hV hcard
              (mem_singletonBlocks_iff.mp (hS (hEq ▸ hBS))).2)
        obtain ⟨B, hBin, hBnotS⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hSeq⟩)
        have hgt : 1 < #(π.val.parts \ S) := Finset.one_lt_card.mpr
          ⟨B, Finset.mem_sdiff.mpr ⟨π.val.innerBlocks_subset_parts hBin, hBnotS⟩,
            π.val.outerBlockPrime hV, hBo, fun hEq ↦
              (π.property.isOuterBlock_outerBlockPrime hV).not_isInnerBlock
                (hEq ▸ (π.val.mem_innerBlocks_iff B).mp hBin)⟩
        rw [zero_pow (by omega), mul_zero, zero_mul]),
      Finset.sum_ite_eq']; simp only [Finset.mem_powerset]
  simp_rw [heval]; rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun π hπ ↦ ⟨π.val, π.property, (Finset.mem_filter.mp hπ).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
    (fun π _ ↦ ⟨⟨π.val, π.property.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.property.2⟩,
        rfl⟩)
    (fun _ _ ↦ rfl)

/-- Binomial composition identity on `endpointSubsets V hV` (underlying $\mathbb{B}_{\mathbf{a}, 0}$
and the Oravecz Boolean-to-Fermi inversion). -/
theorem sum_endpointSubsets_comp {R : Type*} [CommSemiring R]
    (V : Finset α) (hV : V.Nonempty) (a b : α → R) (f : Finset α → R) :
    ∑ Λ ∈ (endpointSubsets V hV).attach,
      (∏ i ∈ V \ Λ.val, a i) *
        ∑ Γ ∈ endpointSubsets Λ.val ⟨V.min' hV,
            ((mem_endpointSubsets_iff V hV Λ.val).mp Λ.property).2.1⟩,
          (∏ j ∈ Λ.val \ Γ, b j) * f Γ =
      ∑ Γ ∈ endpointSubsets V hV, (∏ i ∈ V \ Γ, (a i + b i)) * f Γ := by
  have hfilt : ∀ Λ : endpointSubsets V hV,
      endpointSubsets Λ.val ⟨V.min' hV, ((mem_endpointSubsets_iff V hV Λ.val).mp Λ.property).2.1⟩ =
        (endpointSubsets V hV).filter fun Γ ↦ Γ ⊆ Λ.val := fun Λ ↦ by
    have hΛp := (mem_endpointSubsets_iff V hV Λ.val).mp Λ.property
    let hΛne : Λ.val.Nonempty := ⟨V.min' hV, hΛp.2.1⟩
    have hmin : Λ.val.min' hΛne = V.min' hV :=
      le_antisymm (Λ.val.min'_le _ hΛp.2.1) (V.min'_le _ (hΛp.1 (Λ.val.min'_mem _)))
    have hmax : Λ.val.max' hΛne = V.max' hV :=
      le_antisymm (V.le_max' _ (hΛp.1 (Λ.val.max'_mem _))) (Λ.val.le_max' _ hΛp.2.2)
    ext Γ
    rw [Finset.mem_filter, mem_endpointSubsets_iff Λ.val hΛne Γ, mem_endpointSubsets_iff V hV Γ]
    exact ⟨fun ⟨hΓΛ, hm, hM⟩ ↦ ⟨⟨hΓΛ.trans hΛp.1, hmin ▸ hm, hmax ▸ hM⟩, hΓΛ⟩,
      fun ⟨⟨_, hm, hM⟩, hΓΛ⟩ ↦ ⟨hΓΛ, hmin ▸ hm, hmax ▸ hM⟩⟩
  have hinner : ∑ Λ ∈ (endpointSubsets V hV).attach,
      (∏ i ∈ V \ Λ.val, a i) *
        ∑ Γ ∈ endpointSubsets Λ.val ⟨V.min' hV,
            ((mem_endpointSubsets_iff V hV Λ.val).mp Λ.property).2.1⟩,
          (∏ j ∈ Λ.val \ Γ, b j) * f Γ =
      ∑ Λ ∈ endpointSubsets V hV, ∑ Γ ∈ endpointSubsets V hV,
        if Γ ⊆ Λ then (∏ i ∈ V \ Λ, a i) * (∏ j ∈ Λ \ Γ, b j) * f Γ else 0 := by
    rw [Finset.sum_congr rfl fun Λ _ ↦ by rw [hfilt Λ, Finset.mul_sum],
      Finset.sum_attach (endpointSubsets V hV) fun Λ ↦
        ∑ Γ ∈ (endpointSubsets V hV).filter (fun Γ ↦ Γ ⊆ Λ),
          (∏ i ∈ V \ Λ, a i) * ((∏ j ∈ Λ \ Γ, b j) * f Γ)]
    exact Finset.sum_congr rfl fun Λ _ ↦ by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun Γ _ ↦ by split_ifs <;> ring
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  have hΓp := (mem_endpointSubsets_iff V hV Γ).mp hΓ
  rw [← Finset.sum_filter, ← Finset.sum_mul]; congr 1; rw [Finset.prod_add]
  refine Finset.sum_bij (fun Λ _ ↦ V \ Λ)
    (fun _ hΛ ↦ Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.mp hΛ).2))
    (fun Λ₁ hΛ₁ Λ₂ hΛ₂ heq ↦ by
      have h1 := ((mem_endpointSubsets_iff V hV Λ₁).mp (Finset.mem_filter.mp hΛ₁).1).1
      have h2 := ((mem_endpointSubsets_iff V hV Λ₂).mp (Finset.mem_filter.mp hΛ₂).1).1
      rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq])
    (fun T hT ↦ by
      rw [Finset.mem_powerset] at hT
      have hΓsub : Γ ⊆ V \ T := fun x hx ↦
        Finset.mem_sdiff.mpr ⟨hΓp.1 hx, fun hxT ↦ (Finset.mem_sdiff.mp (hT hxT)).2 hx⟩
      exact ⟨V \ T, Finset.mem_filter.mpr ⟨(mem_endpointSubsets_iff V hV _).mpr
        ⟨Finset.sdiff_subset, hΓsub hΓp.2.1, hΓsub hΓp.2.2⟩, hΓsub⟩,
        Finset.sdiff_sdiff_eq_self (hT.trans Finset.sdiff_subset)⟩)
    fun Λ hΛ ↦ by
      have hΛV := ((mem_endpointSubsets_iff V hV Λ).mp (Finset.mem_filter.mp hΛ).1).1
      have hsdiff : (V \ Γ) \ (V \ Λ) = Λ \ Γ := by
        ext x; simp only [Finset.mem_sdiff]
        by_cases hxΛ : x ∈ Λ
        · exact ⟨fun h ↦ ⟨hxΛ, h.1.2⟩, fun h ↦ ⟨⟨hΛV hxΛ, h.2⟩, fun hc ↦ hc.2 hxΛ⟩⟩
        · exact ⟨fun h ↦ (h.2 ⟨h.1.1, hxΛ⟩).elim, fun h ↦ (hxΛ h.1).elim⟩
      rw [hsdiff]

end EndpointSubsetsAndInnerSingletons

section MarkedPrimeDecomposition

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- A marked prime non-crossing partition of `V`: `π ∈ NC'(V)` paired with `marked ⊆ π.parts`
containing `π.outerBlockPrime hV` whenever `V.Nonempty`. -/
@[ext]
structure NCPrimeMarked (V : Finset α) where
  /-- The underlying prime non-crossing partition. -/
  π : Finpartition V
  /-- The subset of marked blocks of `π`. -/
  marked : Finset (Finset α)
  /-- Primality of `π`. -/
  isNCPrime : π.IsNCPrime
  /-- Every marked block belongs to `π.parts`. -/
  marked_subset : marked ⊆ π.parts
  /-- Whenever `V` is nonempty, `π.outerBlockPrime hV` is marked. -/
  outerBlockPrime_mem_marked : ∀ (hV : V.Nonempty), π.outerBlockPrime hV ∈ marked

/-- Decidable equality on `NCPrimeMarked V`. -/
instance instDecidableEqNCPrimeMarked : DecidableEq (NCPrimeMarked V) := fun m₁ m₂ ↦
  decidable_of_iff (m₁.π = m₂.π ∧ m₁.marked = m₂.marked)
    ⟨fun h ↦ NCPrimeMarked.ext h.1 h.2, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- `NCPrimeMarked V` is finite. -/
noncomputable instance instFintypeNCPrimeMarked (V : Finset α) : Fintype (NCPrimeMarked V) := by
  classical
  have : Finite (NCPrimeMarked V) := Finite.of_injective
    (fun m : NCPrimeMarked V ↦ (m.π, (⟨m.marked, Finset.mem_powerset.mpr fun _ hB ↦
      Finset.mem_powerset.mpr (m.π.le (m.marked_subset hB))⟩ : V.powerset.powerset)))
    fun _ _ h ↦ NCPrimeMarked.ext (congrArg Prod.fst h) (congrArg (fun p ↦ p.2.val) h)
  exact Fintype.ofFinite (NCPrimeMarked V)

namespace NCPrimeMarked

/-- The unmarked blocks `m.π.parts \ m.marked` of `m`. -/
def unmarkedBlocks (m : NCPrimeMarked V) : Finset (Finset α) := m.π.parts \ m.marked

/-- Definitional unfolding of `NCPrimeMarked.unmarkedBlocks`. -/
theorem unmarkedBlocks_def (m : NCPrimeMarked V) :
    m.unmarkedBlocks = m.π.parts \ m.marked := by rfl

/-- `B ∈ m.unmarkedBlocks` iff `B ∈ m.π.parts` and `B ∉ m.marked`. -/
@[simp, grind =]
theorem mem_unmarkedBlocks_iff (m : NCPrimeMarked V) (B : Finset α) :
    B ∈ m.unmarkedBlocks ↔ B ∈ m.π.parts ∧ B ∉ m.marked := by
  rw [unmarkedBlocks_def, Finset.mem_sdiff]

/-- `m.unmarkedBlocks` and `m.marked` are disjoint. -/
theorem disjoint_unmarkedBlocks_marked (m : NCPrimeMarked V) :
    Disjoint m.unmarkedBlocks m.marked := Finset.sdiff_disjoint

/-- `m.unmarkedBlocks ∪ m.marked = m.π.parts`. -/
theorem unmarkedBlocks_union_marked (m : NCPrimeMarked V) :
    m.unmarkedBlocks ∪ m.marked = m.π.parts := Finset.sdiff_union_of_subset m.marked_subset

/-- Every unmarked block of `m` is an inner block of `m.π`. -/
theorem unmarkedBlocks_subset_innerBlocks (m : NCPrimeMarked V) :
    m.unmarkedBlocks ⊆ m.π.innerBlocks := fun B hB ↦ by
  rcases (m.mem_unmarkedBlocks_iff B).mp hB with ⟨hBp, hBnot⟩
  have hV : V.Nonempty := (m.π.nonempty_of_mem_parts hBp).mono (m.π.le hBp)
  rw [innerBlocks_eq_erase_outerBlockPrime m.isNCPrime hV, Finset.mem_erase]
  exact ⟨fun heq ↦ hBnot (heq ▸ m.outerBlockPrime_mem_marked hV), hBp⟩

end NCPrimeMarked

/-- Blocks of `π` containing both endpoints of some block `B ∈ σ.parts`. -/
def markedBlocksOfTightLe (π σ : Finpartition V) : Finset (Finset α) :=
  π.parts.filter fun C ↦ ∃ B ∈ σ.parts, ∃ hB : B.Nonempty, B.min' hB ∈ C ∧ B.max' hB ∈ C

/-- Definitional unfolding of `Finpartition.markedBlocksOfTightLe`. -/
theorem markedBlocksOfTightLe_def (π σ : Finpartition V) :
    markedBlocksOfTightLe π σ =
      π.parts.filter
        (fun C ↦ ∃ B ∈ σ.parts, ∃ hB : B.Nonempty, B.min' hB ∈ C ∧ B.max' hB ∈ C) := by rfl

/-- Membership characterization for `Finpartition.markedBlocksOfTightLe`. -/
@[simp, grind =]
theorem mem_markedBlocksOfTightLe_iff (π σ : Finpartition V) (C : Finset α) :
    C ∈ markedBlocksOfTightLe π σ ↔
      C ∈ π.parts ∧ ∃ B ∈ σ.parts, ∃ hB : B.Nonempty, B.min' hB ∈ C ∧ B.max' hB ∈ C := by
  rw [markedBlocksOfTightLe_def, Finset.mem_filter]

/-- `markedBlocksOfTightLe π σ ⊆ π.parts`. -/
theorem markedBlocksOfTightLe_subset_parts (π σ : Finpartition V) :
    markedBlocksOfTightLe π σ ⊆ π.parts :=
  fun C hC ↦ ((mem_markedBlocksOfTightLe_iff π σ C).mp hC).1

/-- When `π ≪ σ` and `B ∈ σ.parts`, `π.part (B.min' hB) ∈ markedBlocksOfTightLe π σ`. -/
theorem part_min'_mem_markedBlocksOfTightLe {π σ : Finpartition V} (h : π.NCTightLe σ)
    {B : Finset α} (hB : B ∈ σ.parts) (hBne : B.Nonempty) :
    π.part (B.min' hBne) ∈ markedBlocksOfTightLe π σ := by
  rcases (π.sameBlock_iff _ _).mp (h.sameBlock_min'_max' hB hBne) with ⟨C, hC, hminC, hmaxC⟩
  rw [π.part_eq_of_mem hC hminC, mem_markedBlocksOfTightLe_iff]
  exact ⟨hC, B, hB, hBne, hminC, hmaxC⟩

/-- When `π ≪ σ`, `markedBlocksOfTightLe π σ = {π.part (B.min' _) | B ∈ σ.parts}`. -/
theorem markedBlocksOfTightLe_eq_image_part_min' {π σ : Finpartition V} (h : π.NCTightLe σ) :
    markedBlocksOfTightLe π σ =
      σ.parts.attach.image fun B ↦ π.part (B.val.min' (σ.nonempty_of_mem_parts B.property)) := by
  ext C; rw [mem_markedBlocksOfTightLe_iff, Finset.mem_image]
  constructor
  · rintro ⟨hC, B, hB, _, hminC, _⟩
    exact ⟨⟨B, hB⟩, Finset.mem_attach _ _, π.part_eq_of_mem hC hminC⟩
  · rintro ⟨⟨B, hB⟩, -, rfl⟩
    exact (mem_markedBlocksOfTightLe_iff π σ _).mp
      (part_min'_mem_markedBlocksOfTightLe h hB (σ.nonempty_of_mem_parts hB))

/-- When `π ≪ σ`, `π.outerBlockPrime hV ∈ markedBlocksOfTightLe π σ`. -/
theorem outerBlockPrime_mem_markedBlocksOfTightLe {π σ : Finpartition V} (h : π.NCTightLe σ)
    (hV : V.Nonempty) : π.outerBlockPrime hV ∈ markedBlocksOfTightLe π σ := by
  have hBo := σ.outerBlockPrime_mem_parts hV; have hBne := σ.nonempty_of_mem_parts hBo
  have hmin : (σ.outerBlockPrime hV).min' hBne = V.min' hV :=
    le_antisymm ((σ.outerBlockPrime hV).min'_le _ (σ.min'_mem_outerBlockPrime hV))
      (V.min'_le _ (σ.le hBo ((σ.outerBlockPrime hV).min'_mem hBne)))
  have hmem := part_min'_mem_markedBlocksOfTightLe h hBo hBne
  rwa [hmin, ← outerBlockPrime_def] at hmem

/-- When `π ≪ σ`, `#(markedBlocksOfTightLe π σ) = #σ.parts`. -/
theorem card_markedBlocksOfTightLe {π σ : Finpartition V} (h : π.NCTightLe σ) :
    #(markedBlocksOfTightLe π σ) = #σ.parts := by
  rw [markedBlocksOfTightLe_eq_image_part_min' h, Finset.card_image_of_injOn, Finset.card_attach]
  intro B₁ _ B₂ _ hEq; dsimp only at hEq
  have h1ne := σ.nonempty_of_mem_parts B₁.property; have h2ne := σ.nonempty_of_mem_parts B₂.property
  have hmem1 : B₁.val.min' h1ne ∈ π.part (B₂.val.min' h2ne) :=
    hEq ▸ π.mem_part (σ.le B₁.property (B₁.val.min'_mem h1ne))
  rcases h.le (π.part_mem.mpr (σ.le B₂.property (B₂.val.min'_mem h2ne))) with ⟨B', hB', hsub⟩
  obtain rfl : B' = B₂.val := σ.eq_of_mem_parts hB' B₂.property
    (hsub (π.mem_part (σ.le B₂.property (B₂.val.min'_mem h2ne)))) (B₂.val.min'_mem h2ne)
  exact Subtype.ext (σ.eq_of_mem_parts B₁.property B₂.property (B₁.val.min'_mem h1ne) (hsub hmem1))

/-- The marked prime non-crossing partition induced by `π ≪ σ` (`π ∈ NC(V)`, `σ ∈ NC'(V)`). -/
def ncPrimeMarkedOfTightLe {π σ : Finpartition V} (hπ : π.IsNoncrossing) (hσ : σ.IsNCPrime)
    (h : π.NCTightLe σ) : NCPrimeMarked V where
  π := π
  marked := markedBlocksOfTightLe π σ
  isNCPrime := h.isNCPrime hπ hσ
  marked_subset := markedBlocksOfTightLe_subset_parts π σ
  outerBlockPrime_mem_marked hV := outerBlockPrime_mem_markedBlocksOfTightLe h hV

namespace NCPrimeMarked

/-- For `C ∈ m.marked`, the coarsened block of `x ∈ blockInterval V C` whose innermost enclosing
marked block is `C`. -/
def coarsenedBlock (m : NCPrimeMarked V) (C : Finset α) : Finset α :=
  (blockInterval V C).filter fun x ↦
    ∀ D ∈ m.marked, x ∈ blockInterval V D → blockInterval V C ⊆ blockInterval V D

/-- Definitional unfolding of `NCPrimeMarked.coarsenedBlock`. -/
theorem coarsenedBlock_def (m : NCPrimeMarked V) (C : Finset α) :
    m.coarsenedBlock C = (blockInterval V C).filter
      (fun x ↦ ∀ D ∈ m.marked, x ∈ blockInterval V D → blockInterval V C ⊆ blockInterval V D) := by
  rfl

/-- Membership characterization for `NCPrimeMarked.coarsenedBlock`. -/
@[simp, grind =]
theorem mem_coarsenedBlock_iff (m : NCPrimeMarked V) (C : Finset α) (x : α) :
    x ∈ m.coarsenedBlock C ↔
      x ∈ blockInterval V C ∧
        ∀ D ∈ m.marked, x ∈ blockInterval V D → blockInterval V C ⊆ blockInterval V D := by
  rw [coarsenedBlock_def, Finset.mem_filter]

/-- `C ⊆ m.coarsenedBlock C` for `C ∈ m.marked`. -/
theorem self_subset_coarsenedBlock (m : NCPrimeMarked V) {C : Finset α} (hC : C ∈ m.marked) :
    C ⊆ m.coarsenedBlock C := fun _ hxC ↦
  (m.mem_coarsenedBlock_iff C _).mpr ⟨subset_blockInterval (m.π.le (m.marked_subset hC)) hxC,
    fun _ hD hxD ↦ blockInterval_subset_of_subset_blockInterval
      (m.isNCPrime.isNoncrossing.subset_blockInterval_of_mem
        (m.marked_subset hD) (m.marked_subset hC) hxC hxD)⟩

/-- `m.coarsenedBlock C ⊆ blockInterval V C`. -/
theorem coarsenedBlock_subset_blockInterval (m : NCPrimeMarked V) (C : Finset α) :
    m.coarsenedBlock C ⊆ blockInterval V C := fun _ hx ↦ ((m.mem_coarsenedBlock_iff C _).mp hx).1

/-- For `C ∈ m.marked`, `(m.coarsenedBlock C).min' = C.min'`. -/
theorem min'_coarsenedBlock (m : NCPrimeMarked V) {C : Finset α} (hC : C ∈ m.marked)
    (hCne : C.Nonempty) :
    (m.coarsenedBlock C).min' (hCne.mono (m.self_subset_coarsenedBlock hC)) = C.min' hCne :=
  le_antisymm (Finset.min'_le _ _ (m.self_subset_coarsenedBlock hC (C.min'_mem hCne)))
    (Finset.le_min' _ _ _ fun _ hx ↦
      ((mem_blockInterval_iff_min'_le_and_le_max' V hCne _).mp
        (m.coarsenedBlock_subset_blockInterval C hx)).2.1)

/-- For `C ∈ m.marked`, `(m.coarsenedBlock C).max' = C.max'`. -/
theorem max'_coarsenedBlock (m : NCPrimeMarked V) {C : Finset α} (hC : C ∈ m.marked)
    (hCne : C.Nonempty) :
    (m.coarsenedBlock C).max' (hCne.mono (m.self_subset_coarsenedBlock hC)) = C.max' hCne :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hx ↦
      ((mem_blockInterval_iff_min'_le_and_le_max' V hCne _).mp
        (m.coarsenedBlock_subset_blockInterval C hx)).2.2)
    (Finset.le_max' _ _ (m.self_subset_coarsenedBlock hC (C.max'_mem hCne)))

/-- Every `x ∈ V` lies in `m.coarsenedBlock C` for some `C ∈ m.marked`. -/
theorem exists_mem_coarsenedBlock (m : NCPrimeMarked V) {x : α} (hx : x ∈ V) :
    ∃ C ∈ m.marked, x ∈ m.coarsenedBlock C := by
  have hV : V.Nonempty := ⟨x, hx⟩
  let S := m.marked.filter fun C ↦ x ∈ blockInterval V C
  have hSne : S.Nonempty := ⟨m.π.outerBlockPrime hV, Finset.mem_filter.mpr
    ⟨m.outerBlockPrime_mem_marked hV, (mem_blockInterval_iff V _ x).mpr
      ⟨hx, V.min' hV, m.π.min'_mem_outerBlockPrime hV,
        V.max' hV, m.isNCPrime.max'_mem_outerBlockPrime hV, V.min'_le x hx, V.le_max' x hx⟩⟩⟩
  obtain ⟨C, hCS, hmin⟩ := S.exists_min_image (fun C ↦ #(blockInterval V C)) hSne
  rcases Finset.mem_filter.mp hCS with ⟨hC, hxC⟩
  refine ⟨C, hC, (m.mem_coarsenedBlock_iff C x).mpr ⟨hxC, fun D hD hxD ↦ ?_⟩⟩
  rcases m.isNCPrime.isNoncrossing.blockInterval_subset_total
    (m.marked_subset hC) (m.marked_subset hD) hxC hxD with hsub | hsub
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsub
      (hmin D (Finset.mem_filter.mpr ⟨hD, hxD⟩))).symm.subset

/-- The tight coarsening `ω(m) ∈ NC'(V)` associated to `m : NCPrimeMarked V`. -/
def toCoarsening (m : NCPrimeMarked V) : Finpartition V where
  parts := m.marked.image m.coarsenedBlock
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨C₂, hC₂, rfl⟩
    change Disjoint (m.coarsenedBlock C₁) (m.coarsenedBlock C₂)
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    have h1 := (m.mem_coarsenedBlock_iff C₁ x).mp hx₁
    have h2 := (m.mem_coarsenedBlock_iff C₂ x).mp hx₂
    rw [eq_of_blockInterval_eq (m.marked_subset hC₁) (m.marked_subset hC₂)
      (Finset.Subset.antisymm (h1.2 C₂ hC₂ h2.1) (h2.2 C₁ hC₁ h1.1))]
  sup_parts := le_antisymm (Finset.sup_le fun _ hB ↦ by
      rcases Finset.mem_image.mp hB with ⟨C, -, rfl⟩
      exact (m.coarsenedBlock_subset_blockInterval C).trans (blockInterval_subset V C))
    fun _ hx ↦ by
      rcases m.exists_mem_coarsenedBlock hx with ⟨C, hC, hxC⟩
      exact Finset.mem_sup.mpr ⟨m.coarsenedBlock C, Finset.mem_image_of_mem _ hC, hxC⟩
  bot_notMem hbot := by
    rcases Finset.mem_image.mp hbot with ⟨C, hC, hCe⟩
    exact ((m.π.nonempty_of_mem_parts (m.marked_subset hC)).mono
      (m.self_subset_coarsenedBlock hC)).ne_empty hCe

@[simp]
theorem parts_toCoarsening (m : NCPrimeMarked V) :
    m.toCoarsening.parts = m.marked.image m.coarsenedBlock := by rfl

/-- `m.toCoarsening` is a prime non-crossing partition of `V`. -/
theorem isNCPrime_toCoarsening (m : NCPrimeMarked V) : m.toCoarsening.IsNCPrime :=
  (isNCPrime_iff _).mpr ⟨isNoncrossing_iff.mpr fun _ hB₁ _ hB₂ _ ha _ hb _ hc _ hd hab hbc hcd ↦ by
    rcases Finset.mem_image.mp (parts_toCoarsening m ▸ hB₁) with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp (parts_toCoarsening m ▸ hB₂) with ⟨C₂, hC₂, rfl⟩
    have hbI₁ := mem_blockInterval_of_le_of_le
      (blockInterval_subset V C₂ (m.coarsenedBlock_subset_blockInterval C₂ hb)) hab.le hbc.le
      (m.coarsenedBlock_subset_blockInterval C₁ ha) (m.coarsenedBlock_subset_blockInterval C₁ hc)
    have hcI₂ := mem_blockInterval_of_le_of_le
      (blockInterval_subset V C₁ (m.coarsenedBlock_subset_blockInterval C₁ hc)) hbc.le hcd.le
      (m.coarsenedBlock_subset_blockInterval C₂ hb) (m.coarsenedBlock_subset_blockInterval C₂ hd)
    rw [eq_of_blockInterval_eq (m.marked_subset hC₁) (m.marked_subset hC₂)
      (Finset.Subset.antisymm (((m.mem_coarsenedBlock_iff C₁ _).mp hc).2 C₂ hC₂ hcI₂)
        (((m.mem_coarsenedBlock_iff C₂ _).mp hb).2 C₁ hC₁ hbI₁))],
   fun hV ↦ (sameBlock_iff _ _ _).mpr ⟨m.coarsenedBlock (m.π.outerBlockPrime hV),
    parts_toCoarsening m ▸ Finset.mem_image_of_mem _ (m.outerBlockPrime_mem_marked hV),
    m.self_subset_coarsenedBlock (m.outerBlockPrime_mem_marked hV)
      (m.π.min'_mem_outerBlockPrime hV),
    m.self_subset_coarsenedBlock (m.outerBlockPrime_mem_marked hV)
      (m.isNCPrime.max'_mem_outerBlockPrime hV)⟩⟩

/-- `m.π ≪ m.toCoarsening`. -/
theorem ncTightLe_toCoarsening (m : NCPrimeMarked V) : m.π.NCTightLe m.toCoarsening :=
  (ncTightLe_iff _ _).mpr
    ⟨fun A hA ↦ by
      rcases m.π.nonempty_of_mem_parts hA with ⟨x, hxA⟩
      rcases m.exists_mem_coarsenedBlock (m.π.le hA hxA) with ⟨C, hC, hxC⟩
      have hxC' := (m.mem_coarsenedBlock_iff C x).mp hxC
      exact ⟨m.coarsenedBlock C, parts_toCoarsening m ▸ Finset.mem_image_of_mem _ hC,
        fun _ hyA ↦ (m.mem_coarsenedBlock_iff C _).mpr
          ⟨m.isNCPrime.isNoncrossing.subset_blockInterval_of_mem
              (m.marked_subset hC) hA hxA hxC'.1 hyA,
            fun D hD hyD ↦ hxC'.2 D hD (m.isNCPrime.isNoncrossing.subset_blockInterval_of_mem
              (m.marked_subset hD) hA hyA hyD hxA)⟩⟩,
     fun _ hB _ ↦ by
      rcases Finset.mem_image.mp (parts_toCoarsening m ▸ hB) with ⟨C, hC, rfl⟩
      have hCp := m.marked_subset hC; have hCne := m.π.nonempty_of_mem_parts hCp
      rw [m.min'_coarsenedBlock hC hCne, m.max'_coarsenedBlock hC hCne, sameBlock_iff]
      exact ⟨C, hCp, C.min'_mem hCne, C.max'_mem hCne⟩⟩

/-- `markedBlocksOfTightLe m.π m.toCoarsening = m.marked`. -/
@[simp]
theorem markedBlocksOfTightLe_toCoarsening (m : NCPrimeMarked V) :
    markedBlocksOfTightLe m.π m.toCoarsening = m.marked := by
  rw [markedBlocksOfTightLe_eq_image_part_min' m.ncTightLe_toCoarsening]
  ext C; rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨_, hB⟩, -, rfl⟩
    rcases Finset.mem_image.mp (parts_toCoarsening m ▸ hB) with ⟨D, hD, rfl⟩
    have hDp := m.marked_subset hD; have hDne := m.π.nonempty_of_mem_parts hDp
    rwa [m.min'_coarsenedBlock hD hDne, m.π.part_eq_of_mem hDp (D.min'_mem hDne)]
  · intro hC
    have hCp := m.marked_subset hC; have hCne := m.π.nonempty_of_mem_parts hCp
    exact ⟨⟨m.coarsenedBlock C, parts_toCoarsening m ▸ Finset.mem_image_of_mem _ hC⟩,
      Finset.mem_attach _ _, by
        rw [m.min'_coarsenedBlock hC hCne, m.π.part_eq_of_mem hCp (C.min'_mem hCne)]⟩

/-- Round-trip: marking `m.π ≪ m.toCoarsening` recovers `m`. -/
@[simp]
theorem ncPrimeMarkedOfTightLe_toCoarsening (m : NCPrimeMarked V) :
    ncPrimeMarkedOfTightLe m.isNCPrime.isNoncrossing m.isNCPrime_toCoarsening
      m.ncTightLe_toCoarsening = m :=
  NCPrimeMarked.ext rfl m.markedBlocksOfTightLe_toCoarsening

/-- `#m.toCoarsening.parts = #m.marked`. -/
theorem card_toCoarsening_parts (m : NCPrimeMarked V) : #m.toCoarsening.parts = #m.marked := by
  rw [← card_markedBlocksOfTightLe m.ncTightLe_toCoarsening, m.markedBlocksOfTightLe_toCoarsening]

end NCPrimeMarked

/-- Round-trip: coarsening `ncPrimeMarkedOfTightLe hπ hσ h` recovers `σ`. -/
@[simp]
theorem toCoarsening_ncPrimeMarkedOfTightLe {π σ : Finpartition V} (hπ : π.IsNoncrossing)
    (hσ : σ.IsNCPrime) (h : π.NCTightLe σ) :
    (ncPrimeMarkedOfTightLe hπ hσ h).toCoarsening = σ := by
  let m := ncPrimeMarkedOfTightLe hπ hσ h
  have hspan : ∀ {B : Finset α} (hB : B ∈ σ.parts),
      blockInterval V (π.part (B.min' (σ.nonempty_of_mem_parts hB))) = blockInterval V B :=
    fun {B} hB ↦ by
      have hBne := σ.nonempty_of_mem_parts hB
      rcases (π.sameBlock_iff _ _).mp (h.sameBlock_min'_max' hB hBne) with ⟨C, hC, hminC, hmaxC⟩
      rw [π.part_eq_of_mem hC hminC]
      rcases h.le hC with ⟨B', hB', hCB'⟩
      obtain rfl := σ.eq_of_mem_parts hB hB' (B.min'_mem hBne) (hCB' hminC)
      refine Finset.Subset.antisymm
        (blockInterval_subset_of_subset_blockInterval (hCB'.trans (subset_blockInterval (σ.le hB))))
        fun x hx ↦ ?_
      have hx' := (mem_blockInterval_iff_min'_le_and_le_max' V hBne x).mp hx
      exact (mem_blockInterval_iff V C x).mpr
        ⟨hx'.1, B.min' hBne, hminC, B.max' hBne, hmaxC, hx'.2.1, hx'.2.2⟩
  have hle : σ ≤ m.toCoarsening := fun B hB ↦
    ⟨m.coarsenedBlock (π.part (B.min' (σ.nonempty_of_mem_parts hB))),
      m.parts_toCoarsening ▸ Finset.mem_image_of_mem _ (part_min'_mem_markedBlocksOfTightLe h hB _),
      fun _ hxB ↦ (m.mem_coarsenedBlock_iff _ _).mpr ⟨hspan hB ▸ subset_blockInterval (σ.le hB) hxB,
        fun D hD hxD ↦ by
          rcases (mem_markedBlocksOfTightLe_iff π σ D).mp hD with ⟨hDp, B', hB', _, hminD, _⟩
          rw [hspan hB]; rw [(π.part_eq_of_mem hDp hminD).symm, hspan hB'] at hxD ⊢
          exact blockInterval_subset_of_subset_blockInterval
            (hσ.isNoncrossing.subset_blockInterval_of_mem hB' hB hxB hxD)⟩⟩
  exact (Finpartition.eq_of_le_of_card_parts_le hle
    (m.card_toCoarsening_parts ▸ (card_markedBlocksOfTightLe h).symm.le)).symm

/-- Canonical bijection between `NCPrimeMarked V` and tight coarsening pairs `(ω, π)` with
`ω ∈ NC'(V)`, `π ∈ NC(V)`, and `π ≪ ω`. -/
def ncPrimeMarkedEquivTightCoarsening (V : Finset α) :
    NCPrimeMarked V ≃
      {p : Finpartition V × Finpartition V //
        p.1.IsNCPrime ∧ p.2.IsNoncrossing ∧ p.2.NCTightLe p.1} where
  toFun m := ⟨(m.toCoarsening, m.π), m.isNCPrime_toCoarsening, m.isNCPrime.isNoncrossing,
    m.ncTightLe_toCoarsening⟩
  invFun p := ncPrimeMarkedOfTightLe p.property.2.1 p.property.1 p.property.2.2
  left_inv m := m.ncPrimeMarkedOfTightLe_toCoarsening
  right_inv p := Subtype.ext
    (Prod.ext (toCoarsening_ncPrimeMarkedOfTightLe p.property.2.1 p.property.1 p.property.2.2) rfl)

@[simp]
theorem ncPrimeMarkedEquivTightCoarsening_apply (V : Finset α) (m : NCPrimeMarked V) :
    (ncPrimeMarkedEquivTightCoarsening V m).val = (m.toCoarsening, m.π) := by rfl

@[simp]
theorem ncPrimeMarkedEquivTightCoarsening_symm_apply (V : Finset α)
    (p : {p : Finpartition V × Finpartition V //
      p.1.IsNCPrime ∧ p.2.IsNoncrossing ∧ p.2.NCTightLe p.1}) :
    (ncPrimeMarkedEquivTightCoarsening V).symm p =
      ncPrimeMarkedOfTightLe p.property.2.1 p.property.1 p.property.2.2 := by rfl

/-- Canonical equivalence `NCPrimeMarked V ≃ Σ_{ω ∈ NC'(V)} Π_{B ∈ ω} NC'(B)`. -/
noncomputable def ncPrimeMarkedEquivNestedPrime (V : Finset α) :
    NCPrimeMarked V ≃
      Σ (ω : {ω : Finpartition V // ω.IsNCPrime}),
        ∀ B : ω.val.parts, {σ : Finpartition B.val // σ.IsNCPrime} where
  toFun m :=
    ⟨⟨m.toCoarsening, m.isNCPrime_toCoarsening⟩,
      fun B ↦ ⟨m.π.restrict (m.toCoarsening.le B.property),
        m.isNCPrime.isNoncrossing.isNCPrime_restrict_of_ncTightLe m.ncTightLe_toCoarsening
            B.property⟩⟩
  invFun p :=
    ncPrimeMarkedOfTightLe
      (p.1.property.isNoncrossing.bind fun B hB ↦ (p.2 ⟨B, hB⟩).property.isNoncrossing) p.1.property
      (IsNoncrossing.ncTightLe_bind_of_isNCPrime (fun B hB ↦ (p.2 ⟨B, hB⟩).val)
        (fun B hB ↦ (p.2 ⟨B, hB⟩).property))
  left_inv m := NCPrimeMarked.ext (Finpartition.bind_restrict m.ncTightLe_toCoarsening.le) (by
    change markedBlocksOfTightLe (m.toCoarsening.bind _) m.toCoarsening = m.marked
    rw [Finpartition.bind_restrict m.ncTightLe_toCoarsening.le,
      m.markedBlocksOfTightLe_toCoarsening])
  right_inv := fun ⟨⟨_, hω⟩, σ⟩ ↦
    sigma_ncPrime_ext (Subtype.ext (toCoarsening_ncPrimeMarkedOfTightLe
      (hω.isNoncrossing.bind fun B hB ↦ (σ ⟨B, hB⟩).property.isNoncrossing) hω
      (IsNoncrossing.ncTightLe_bind_of_isNCPrime (fun B hB ↦ (σ ⟨B, hB⟩).val)
        (fun B hB ↦ (σ ⟨B, hB⟩).property)))) fun _ _ hB ↦ Finpartition.restrict_bind hB

/-- Weighted sum factorization for marked prime non-crossing partitions (Anshelevich's
combinatorial evolution identity). -/
theorem sum_ncPrimeMarked_eq_sum_nestedPrime {R : Type*} [CommSemiring R]
    (V : Finset α) (t : R) (wMarked wUnmarked : Finset α → R) :
    ∑ m : NCPrimeMarked V,
      t ^ (#m.marked - 1) * (∏ B ∈ m.marked, wMarked B) *
        (∏ C ∈ m.unmarkedBlocks, wUnmarked C) =
    ∑ ω : {ω : Finpartition V // ω.IsNCPrime},
      t ^ (#ω.val.parts - 1) *
        ∏ B : ω.val.parts,
          ∑ σ : {σ : Finpartition B.val // σ.IsNCPrime},
            wMarked (σ.val.outerBlockPrime (ω.val.nonempty_of_mem_parts B.property)) *
              ∏ C ∈ σ.val.innerBlocks, wUnmarked C := by
  rw [← Fintype.sum_equiv (ncPrimeMarkedEquivNestedPrime V).symm _ _ (fun _ ↦ rfl),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have htight := IsNoncrossing.ncTightLe_bind_of_isNCPrime (fun B hB ↦ (σ ⟨B, hB⟩).val)
    (fun B hB ↦ (σ ⟨B, hB⟩).property)
  have hmarked : ((ncPrimeMarkedEquivNestedPrime V).symm ⟨ω, σ⟩).marked =
      ω.val.parts.attach.image fun B ↦ (σ B).val.outerBlockPrime
          (ω.val.nonempty_of_mem_parts B.property) := by
    change markedBlocksOfTightLe (ω.val.bind _) ω.val = _
    rw [markedBlocksOfTightLe_eq_image_part_min' htight]
    exact Finset.image_congr fun B _ ↦ by
      rw [outerBlockPrime_def]; exact Finpartition.part_bind B.property (B.val.min'_mem _)
  have hunmarked : ((ncPrimeMarkedEquivNestedPrime V).symm ⟨ω, σ⟩).unmarkedBlocks =
      ω.val.parts.attach.biUnion fun B ↦ (σ B).val.innerBlocks := by
    ext C; rw [NCPrimeMarked.mem_unmarkedBlocks_iff, hmarked, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hCp, hCnot⟩; rcases Finpartition.mem_bind.mp hCp with ⟨B, hB, hCB⟩
      refine ⟨⟨B, hB⟩, Finset.mem_attach _ _, ?_⟩
      rw [innerBlocks_eq_erase_outerBlockPrime (σ ⟨B, hB⟩).property
          (ω.val.nonempty_of_mem_parts hB),
        Finset.mem_erase]
      exact ⟨fun hEq ↦ hCnot ⟨⟨B, hB⟩, Finset.mem_attach _ _, hEq.symm⟩, hCB⟩
    · rintro ⟨⟨B, hB⟩, -, hCB⟩
      rw [innerBlocks_eq_erase_outerBlockPrime (σ ⟨B, hB⟩).property
          (ω.val.nonempty_of_mem_parts hB),
        Finset.mem_erase] at hCB
      refine ⟨Finpartition.mem_bind.mpr ⟨B, hB, hCB.2⟩, ?_⟩
      rintro ⟨⟨B', hB'⟩, -, hEq⟩
      obtain rfl : B' = B := ω.val.eq_of_mem_parts hB' hB (B'.min'_mem _)
        ((σ ⟨B, hB⟩).val.le hCB.2
          (hEq ▸ (σ ⟨B', hB'⟩).val.min'_mem_outerBlockPrime (ω.val.nonempty_of_mem_parts hB')))
      exact hCB.1 hEq.symm
  have hcard : #((ncPrimeMarkedEquivNestedPrime V).symm ⟨ω, σ⟩).marked = #ω.val.parts :=
    card_markedBlocksOfTightLe htight
  rw [hcard, hmarked, hunmarked, prod_image_outerBlockPrime ω.val σ wMarked,
    prod_biUnion_innerBlocks ω.val σ wUnmarked, mul_assoc, ← Finset.prod_mul_distrib]

end MarkedPrimeDecomposition

section CatalanEnumerationAndWitnesses

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- Canonical bijection `NC'(V) ≃ NC(V \ {max V})` by deleting `V.max' hV` (and inversely
adjoining `V.max' hV` to the block of `V.min' hV`). -/
noncomputable def ncPrimeEquivNoncrossingEraseMax (V : Finset α) (hV : V.Nonempty) :
    {π : Finpartition V // π.IsNCPrime} ≃
      TauCeti.NoncrossingPartition (V.erase (V.max' hV)) where
  toFun π := ⟨π.val.restrict (V.erase_subset _), π.property.isNoncrossing.restrict _⟩
  invFun τ := by
    classical
    let m := V.min' hV; let M := V.max' hV
    let key : α → Finset α := fun x ↦ if x = M then τ.val.part m else τ.val.part x
    let π : Finpartition V := Finpartition.ofSetSetoid (Setoid.ker key) V
    have hmem : ∀ {a b : α}, b ∈ π.part a ↔ a ∈ V ∧ b ∈ V ∧ key a = key b := fun {a b} ↦ by
      rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]
    refine ⟨π, (isNCPrime_iff π).mpr
      ⟨isNoncrossing_iff_part.mpr fun a ha b hb c hc d hd hab hbc hcd ↦ ?_, fun _ ↦ ?_⟩⟩
    · obtain ⟨-, hcV, hac⟩ := hmem.mp hc; obtain ⟨-, hdV, hbd⟩ := hmem.mp hd
      have haM : a ≠ M := (hab.trans_le (hbc.le.trans (hcd.le.trans (V.le_max' d hdV)))).ne
      have hbM : b ≠ M := (hbc.trans_le (hcd.le.trans (V.le_max' d hdV))).ne
      have hcM : c ≠ M := (hcd.trans_le (V.le_max' d hdV)).ne
      have haE : a ∈ V.erase M := Finset.mem_erase.mpr ⟨haM, ha⟩
      have hbE : b ∈ V.erase M := Finset.mem_erase.mpr ⟨hbM, hb⟩
      simp only [key, haM, hbM, hcM, ite_false] at hac hbd
      refine (Finpartition.mem_part_iff_part_eq_part π ha hb).mp (hmem.mpr ⟨hb, ha, ?_⟩)
      simp only [key, haM, hbM, ite_false]
      by_cases hdM : d = M
      · rw [ite_eq_left hdM] at hbd
        rcases eq_or_lt_of_le (V.min'_le a ha) with hma | hma
        · exact hbd.trans (congrArg τ.val.part hma)
        · exact hbd.trans (τ.property.part_eq_part
            (Finset.mem_erase.mpr ⟨(hma.trans_le (V.le_max' a ha)).ne, V.min'_mem hV⟩)
            haE hbd.symm hac hma hab hbc)
      · rw [ite_eq_right hdM] at hbd; exact
          (τ.property.part_eq_part haE hbE hac hbd hab hbc hcd).symm
    · rw [sameBlock_iff_mem_part, hmem]
      refine ⟨V.max'_mem hV, V.min'_mem hV, ?_⟩
      simp only [key]; rw [ite_eq_left rfl]
      by_cases hminM : V.min' hV = M
      · rw [ite_eq_left hminM]
      · rw [ite_eq_right hminM]
  left_inv π := by
    classical
    apply Subtype.ext; refine Finpartition.ext_of_part fun a ha ↦ ?_; ext b
    rw [Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]
    let m := V.min' hV; let M := V.max' hV
    have hMpart : π.val.part M = π.val.part m :=
      (sameBlock_iff_part_eq (V.min'_mem hV)).mp (π.property.sameBlock_min'_max' hV).symm
    by_cases hmM : m = M
    · have hEqm : ∀ x ∈ V, x = m := fun x hx ↦
        le_antisymm ((V.le_max' x hx).trans_eq hmM.symm) (V.min'_le x hx)
      exact ⟨fun h ↦ by rw [hEqm a ha, hEqm b h.2.1]; exact π.val.mem_part (V.min'_mem hV),
        fun hba ↦ ⟨ha, π.val.part_subset a hba, by rw [hEqm a ha, hEqm b
            (π.val.part_subset a hba)]⟩⟩
    · have hmE : m ∈ V.erase M := Finset.mem_erase.mpr ⟨hmM, V.min'_mem hV⟩
      have hpe : ∀ x ∈ V, (if x = M then (π.val.restrict (V.erase_subset M)).part m
          else (π.val.restrict (V.erase_subset M)).part x) = π.val.part x ∩ V.erase M :=
              fun x hx ↦ by
        by_cases hxM : x = M
        · subst hxM; rw [ite_eq_left rfl, Finpartition.part_restrict _ _ hmE, hMpart]
        · rw [ite_eq_right hxM, Finpartition.part_restrict _ _ (Finset.mem_erase.mpr ⟨hxM, hx⟩)]
      refine ⟨fun h ↦ ?_, fun hba ↦ ⟨ha, π.val.part_subset a hba, by
        rw [hpe a ha, hpe b (π.val.part_subset a hba),
          (π.val.mem_part_iff_part_eq_part (π.val.part_subset a hba) ha).mp hba]⟩⟩
      have heq := h.2.2; rw [hpe a ha, hpe b h.2.1] at heq
      have hmem_a : (if b = M then m else b) ∈ π.val.part a := (Finset.mem_inter.mp (by
        rw [heq]; by_cases hbM : b = M
        · subst hbM; rw [ite_eq_left rfl, hMpart]
          exact Finset.mem_inter.mpr ⟨π.val.mem_part (V.min'_mem hV), hmE⟩
        · rw [ite_eq_right hbM]
          exact Finset.mem_inter.mpr ⟨π.val.mem_part h.2.1, Finset.mem_erase.mpr ⟨hbM, h.2.1⟩⟩)).1
      by_cases hbM : b = M
      · subst hbM; rw [ite_eq_left rfl] at hmem_a
        exact (π.val.mem_part_iff_part_eq_part h.2.1 ha).mpr
          (hMpart.trans ((π.val.mem_part_iff_part_eq_part (V.min'_mem hV) ha).mp hmem_a))
      · rwa [ite_eq_right hbM] at hmem_a
  right_inv τ := by
    classical
    apply Subtype.ext; refine Finpartition.ext_of_part fun a ha ↦ ?_; ext b
    rw [Finpartition.part_restrict _ _ ha, Finset.mem_inter,
      Finpartition.mem_part_ofSetSetoid_iff_rel, Setoid.ker_def]
    have haM : a ≠ V.max' hV := (Finset.mem_erase.mp ha).1
    constructor
    · rintro ⟨⟨-, -, heq⟩, hbE⟩
      have hbM : b ≠ V.max' hV := (Finset.mem_erase.mp hbE).1
      simp only [haM, hbM, ite_false] at heq
      exact (τ.val.mem_part_iff_part_eq_part hbE ha).mpr heq.symm
    · intro hba
      have hbE := τ.val.part_subset a hba; have hbM : b ≠ V.max' hV := (Finset.mem_erase.mp hbE).1
      refine ⟨⟨Finset.erase_subset _ _ ha, Finset.erase_subset _ _ hbE, ?_⟩, hbE⟩
      simp only [haM, hbM, ite_false]; exact ((τ.val.mem_part_iff_part_eq_part hbE ha).mp hba).symm

/-- For every nonempty finite linearly ordered set `V`, `|NC'(V)| = catalan (#V - 1)`. -/
theorem card_isNCPrime_eq_catalan (V : Finset α) (hV : V.Nonempty) :
    Fintype.card {π : Finpartition V // π.IsNCPrime} = catalan (#V - 1) := by
  rw [Fintype.card_congr (ncPrimeEquivNoncrossingEraseMax V hV),
    TauCeti.NoncrossingPartition.card_eq_catalan, Finset.card_erase_of_mem (V.max'_mem hV)]

/-- On `Fin (n + 1)`, the number of prime non-crossing partitions is `catalan n`. -/
theorem card_isNCPrime_fin (n : ℕ) :
    Fintype.card {π : Finpartition (Finset.univ : Finset (Fin (n + 1))) // π.IsNCPrime} =
      catalan n := by
  rw [card_isNCPrime_eq_catalan _ Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- Concrete Catalan counts of prime non-crossing partitions on `Fin 1..4`: `1, 1, 2, 5`. -/
theorem card_isNCPrime_fin_small :
    Fintype.card {π : Finpartition (Finset.univ : Finset (Fin 1)) // π.IsNCPrime} = 1 ∧
    Fintype.card {π : Finpartition (Finset.univ : Finset (Fin 2)) // π.IsNCPrime} = 1 ∧
    Fintype.card {π : Finpartition (Finset.univ : Finset (Fin 3)) // π.IsNCPrime} = 2 ∧
    Fintype.card {π : Finpartition (Finset.univ : Finset (Fin 4)) // π.IsNCPrime} = 5 :=
  ⟨(card_isNCPrime_fin 0).trans catalan_zero, (card_isNCPrime_fin 1).trans catalan_one,
   (card_isNCPrime_fin 2).trans catalan_two, (card_isNCPrime_fin 3).trans catalan_three⟩

private def mkFin4Partition (P : Finset (Finset (Fin 4)))
    (h1 : P.SupIndep id) (h2 : P.sup id = Finset.univ) (h3 : ⊥ ∉ P) :
    Finpartition (Finset.univ : Finset (Fin 4)) := ⟨P, h1, h2, h3⟩

/-- Non-vacuity witnesses on `Fin 4`: non-singleton inner block (`{{0, 3}, {1, 2}}`), inner
singletons (`{{0, 3}, {1}, {2}}`), and nontrivial interval closure (`{{0, 2}, {1}, {3}}`). -/
theorem exists_primeDecomposition_witnesses_fin_four :
    (∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      π.IsNCPrime ∧ π.nonSingletonInnerBlocks.Nonempty) ∧
    (∃ π : Finpartition (Finset.univ : Finset (Fin 4)),
      π.IsNCPrime ∧ π.innerSingletons.Nonempty) ∧
    (∃ (π : Finpartition (Finset.univ : Finset (Fin 4))) (hπ : π.IsNoncrossing),
      #(intervalClosure π hπ).parts = 2 ∧ π ≠ intervalClosure π hπ) := by
  let V : Finset (Fin 4) := Finset.univ; have hV : V.Nonempty := Finset.univ_nonempty
  have hmin : V.min' hV = 0 := (Finset.min'_eq_iff _ _ _).mpr (by decide)
  have hmax : V.max' hV = 3 := (Finset.max'_eq_iff _ _ _).mpr (by decide)
  let π₁ := mkFin4Partition {{0, 3}, {1, 2}} (by decide) (by decide) (by decide)
  have hπ₁_ns : ({1, 2} : Finset (Fin 4)) ∈ π₁.nonSingletonInnerBlocks :=
    (mem_nonSingletonInnerBlocks_iff _ _).mpr ⟨(isInnerBlock_iff _ _).mpr
      ⟨by simp [π₁, mkFin4Partition], 1, by decide, 0, by decide, 3, by decide, by decide,
        by decide, (π₁.sameBlock_iff 0 3).mpr ⟨{0, 3}, by simp [π₁, mkFin4Partition], by decide,
          by decide⟩, by simp only [sameBlock_iff, π₁, mkFin4Partition]; decide⟩, by decide⟩
  have hΛ : ({0, 3} : Finset (Fin 4)) ∈ endpointSubsets V hV := by
    rw [mem_endpointSubsets_iff, hmin, hmax]; decide
  let π₂ := partitionOfEndpointSubset hV hΛ
  have hπ₂ := isNCPrime_and_innerBlocks_subset_partitionOfEndpointSubset hV hΛ
  have hπ₂_sing : ({1} : Finset (Fin 4)) ∈ π₂.innerSingletons :=
    (mem_innerSingletons_iff _ _).mpr ⟨(π₂.mem_innerBlocks_iff _).mp (by
      rw [hπ₂.1.innerBlocks_eq_image_sdiff_outerBlockPrime hV hπ₂.2,
        outerBlockPrime_partitionOfEndpointSubset hV hΛ]
      exact Finset.mem_image.mpr ⟨1, by decide, rfl⟩), by decide⟩
  let π₃ := mkFin4Partition {{0, 2}, {1}, {3}} (by decide) (by decide) (by decide)
  have hπ₃_nc : π₃.IsNoncrossing := by decide
  have hπ₃_card : #(intervalClosure π₃ hπ₃_nc).parts = 2 := by
    have houter : π₃.outerBlocks = {{0, 2}, {3}} := by
      have h0 : ¬ π₃.IsInnerBlock {0, 2} := ((π₃.isOuterBlock_iff _).mp (by decide)).2
      have h3 : ¬ π₃.IsInnerBlock {3} := ((π₃.isOuterBlock_iff _).mp (by decide)).2
      have h1 : π₃.IsInnerBlock {1} := (isInnerBlock_iff _ _).mpr
        ⟨by simp [π₃, mkFin4Partition], 1, by decide, 0, by decide, 2, by decide, by decide,
          by decide, (π₃.sameBlock_iff 0 2).mpr ⟨{0, 2}, by simp [π₃, mkFin4Partition], by decide,
            by decide⟩, by simp only [sameBlock_iff, π₃, mkFin4Partition]; decide⟩
      ext B; simp only [mem_outerBlocks_iff, isOuterBlock_iff, Finset.mem_insert,
        Finset.mem_singleton, π₃, mkFin4Partition]
      exact ⟨by rintro ⟨rfl | rfl | rfl, hn⟩; exacts [Or.inl rfl, absurd h1 hn, Or.inr rfl],
        by rintro (rfl | rfl); exacts [⟨Or.inl rfl, h0⟩, ⟨Or.inr (Or.inr rfl), h3⟩]⟩
    rw [parts_intervalClosure, houter]
    simpa [Finset.image_insert, Finset.image_singleton] using
      (by decide : #(({blockInterval V {0, 2}, blockInterval V {3}} : Finset (Finset (Fin 4)))) = 2)
  have hπ₃_ne : π₃ ≠ intervalClosure π₃ hπ₃_nc := fun hEq ↦
    absurd (hπ₃_card ▸ congrArg (fun P : Finpartition V ↦ #P.parts) hEq) (by decide)
  exact ⟨⟨π₁, by decide, ⟨{1, 2}, hπ₁_ns⟩⟩, ⟨π₂, hπ₂.1, ⟨{1}, hπ₂_sing⟩⟩,
    ⟨π₃, hπ₃_nc, hπ₃_card, hπ₃_ne⟩⟩

end CatalanEnumerationAndWitnesses
end Finpartition
end
