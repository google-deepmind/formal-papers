module

public import Mathlib.Data.Finset.Max
public import TauCeti.Combinatorics.NoncrossingPartition.Basic

/-!
# Non-Crossing Partitions, Inner and Outer Blocks, and the Belinschi–Nica Tight Order

This module develops the same-block relation on finite set partitions, interval partitions
$\mathrm{Int}(V)$, the decomposition of a partition into inner blocks $\mathrm{Inner}(\pi)$ and
outer blocks $\mathrm{Outer}(\pi)$, prime non-crossing partitions $\mathrm{NC}'(V)$ and their
unique outer block $B^o(\pi)$, and the Belinschi–Nica tight refinement order $\pi \ll \sigma$ on
canonical `Finpartition V` carriers over a finite linearly ordered set `V`, building directly on
`Finpartition.IsNoncrossing` from `TauCeti.Combinatorics.NoncrossingPartition.Basic`.

## Main declarations

- `Finpartition.SameBlock`: same-block relation $i \sim_\pi j$ on `Finpartition V`, together with
  symmetry, reflexivity on `V`, transitivity, refinement monotonicity, `Finpartition.part`
  characterizations, and `Finpartition.isNoncrossing_iff_sameBlock`.
- `Finpartition.IsIntervalPartition`: interval partitions $\mathrm{Int}(V)$ with order-convex
  blocks in `V`, `Finpartition.IsIntervalPartition.isNoncrossing`, `isIntervalPartition_bot`, and
  `isIntervalPartition_top`.
- `Finpartition.IsInnerBlock`, `Finpartition.IsOuterBlock`, `Finpartition.innerBlocks`,
  `Finpartition.outerBlocks`: inner and outer blocks of a partition, the non-crossing strict
  enclosure characterization `Finpartition.IsNoncrossing.isInnerBlock_iff_forall`, disjoint union
  decomposition, and interval-partition characterization
  `Finpartition.IsNoncrossing.innerBlocks_eq_empty_iff_isIntervalPartition`.
- `Finpartition.IsNCPrime`, `Finpartition.outerBlockPrime`: prime non-crossing partitions
  $\mathrm{NC}'(V)$ and their unique outer block $B^o(\pi)$, outer/inner block decompositions
  `Finpartition.outerBlocks_eq_singleton_outerBlockPrime` and
  `Finpartition.innerBlocks_eq_erase_outerBlockPrime`, and singleton-removal bounds
  `Finpartition.IsNCPrime.card_outerBlockPrime_ne_one` and
  `Finpartition.IsNCPrime.one_le_card_parts_sdiff_of_forall_card_eq_one`.
- `Finpartition.NCTightLe`: the Belinschi–Nica tight refinement order $\pi \ll \sigma$, its
  partial-order laws (`ncTightLe_refl`, `ncTightLe_antisymm`, `NCTightLe.trans`), and prime
  partition characterizations (`isNCPrime_iff_ncTightLe_top`, `NCTightLe.isNCPrime`).

## References

* Evan E. Franchere, Kyle Ormsby, Angélica M Osorno, Weihang Qin, Riley Waugh, *Self-duality of
  the lattice of transfer systems via weak factorization systems*, arXiv:2102.04415 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Finpartition

section SameBlock

variable {α : Type*} [DecidableEq α] {V : Finset α}

/-- Two elements `i` and `j` lie in the same block of a finite partition `π` of `V`
($i \sim_\pi j$) if some block `B ∈ π.parts` contains both `i` and `j`. -/
def SameBlock (π : Finpartition V) (i j : α) : Prop :=
  ∃ B ∈ π.parts, i ∈ B ∧ j ∈ B

/-- Definitional characterization of `Finpartition.SameBlock`. -/
theorem sameBlock_def (π : Finpartition V) (i j : α) :
    π.SameBlock i j = (∃ B ∈ π.parts, i ∈ B ∧ j ∈ B) := by
  rfl

/-- `π.SameBlock i j` holds if and only if some block `B ∈ π.parts` contains both `i` and `j`. -/
@[simp, grind =]
theorem sameBlock_iff (π : Finpartition V) (i j : α) :
    π.SameBlock i j ↔ ∃ B ∈ π.parts, i ∈ B ∧ j ∈ B :=
  Iff.rfl

/-- Decidability of `Finpartition.SameBlock` when equality on `α` is decidable. -/
instance instDecidableSameBlock (π : Finpartition V) (i j : α) : Decidable (π.SameBlock i j) :=
  decidable_of_iff (∃ B ∈ π.parts, i ∈ B ∧ j ∈ B) (π.sameBlock_iff i j).symm

/-- Symmetry of the same-block relation `Finpartition.SameBlock`. -/
theorem SameBlock.symm {π : Finpartition V} {i j : α} (h : π.SameBlock i j) :
    π.SameBlock j i := by
  rcases h with ⟨B, hB, hi, hj⟩
  exact ⟨B, hB, hj, hi⟩

/-- The same-block relation `Finpartition.SameBlock` is symmetric. -/
theorem sameBlock_comm (π : Finpartition V) (i j : α) :
    π.SameBlock i j ↔ π.SameBlock j i :=
  ⟨SameBlock.symm, SameBlock.symm⟩

/-- Every element `i ∈ V` lies in the same block of `π` as itself. -/
theorem sameBlock_refl (π : Finpartition V) {i : α} (hi : i ∈ V) :
    π.SameBlock i i := by
  rcases π.exists_mem hi with ⟨B, hB, hiB⟩
  exact ⟨B, hB, hiB, hiB⟩

/-- If `i` and `j` lie in the same block of `π`, then `i ∈ V`. -/
theorem SameBlock.fst_mem {π : Finpartition V} {i j : α} (h : π.SameBlock i j) :
    i ∈ V := by
  rcases h with ⟨B, hB, hi, -⟩
  exact π.le hB hi

/-- If `i` and `j` lie in the same block of `π`, then `j ∈ V`. -/
theorem SameBlock.snd_mem {π : Finpartition V} {i j : α} (h : π.SameBlock i j) :
    j ∈ V :=
  h.symm.fst_mem

/-- Transitivity of the same-block relation `Finpartition.SameBlock`. -/
theorem SameBlock.trans {π : Finpartition V} {i j k : α}
    (hij : π.SameBlock i j) (hjk : π.SameBlock j k) :
    π.SameBlock i k := by
  rcases hij with ⟨B₁, hB₁, hi, hj₁⟩
  rcases hjk with ⟨B₂, hB₂, hj₂, hk⟩
  obtain rfl := π.eq_of_mem_parts hB₁ hB₂ hj₁ hj₂
  exact ⟨B₁, hB₁, hi, hk⟩

/-- Two elements `i` and `j` lie in the same block of `π` if and only if `i ∈ π.part j`. -/
theorem sameBlock_iff_mem_part (π : Finpartition V) (i j : α) :
    π.SameBlock i j ↔ i ∈ π.part j :=
  π.mem_part_iff_exists.symm

/-- For `j ∈ V`, `i` and `j` lie in the same block of `π` if and only if `π.part i = π.part j`. -/
theorem sameBlock_iff_part_eq {π : Finpartition V} {i j : α} (hj : j ∈ V) :
    π.SameBlock i j ↔ π.part i = π.part j := by
  rw [sameBlock_iff_mem_part, ← π.part_eq_iff_mem (π.part_mem.mpr hj)]

/-- Monotonicity of `Finpartition.SameBlock` under partition refinement `π ≤ σ`. -/
theorem SameBlock.mono {π σ : Finpartition V} (h : π ≤ σ) {i j : α}
    (hij : π.SameBlock i j) : σ.SameBlock i j := by
  rcases hij with ⟨B, hB, hi, hj⟩
  rcases h hB with ⟨C, hC, hBC⟩
  exact ⟨C, hC, hBC hi, hBC hj⟩

/-- Refinement `π ≤ σ` holds if and only if every pair of elements of `V` in the same block of
`π` also lies in the same block of `σ`. -/
theorem le_iff_sameBlock {π σ : Finpartition V} :
    π ≤ σ ↔ ∀ i ∈ V, ∀ j ∈ V, π.SameBlock i j → σ.SameBlock i j := by
  refine ⟨fun h i _ j _ hij ↦ hij.mono h, fun h B hB ↦ ?_⟩
  rcases π.nonempty_of_mem_parts hB with ⟨x, hxB⟩
  have hxV : x ∈ V := π.le hB hxB
  rcases σ.exists_mem hxV with ⟨C, hC, hxC⟩
  refine ⟨C, hC, fun y hyB ↦ ?_⟩
  have hyV : y ∈ V := π.le hB hyB
  rcases h x hxV y hyV ⟨B, hB, hxB, hyB⟩ with ⟨C', hC', hxC', hyC'⟩
  obtain rfl := σ.eq_of_mem_parts hC hC' hxC hxC'
  exact hyC'

private lemma eq_of_mem_parts_top {B : Finset α} (hB : B ∈ (⊤ : Finpartition V).parts) :
    B = V :=
  Finset.mem_singleton.mp (Finpartition.parts_top_subset V hB)

/-- Any two elements `i, j ∈ V` lie in the same block of the indiscrete top partition `⊤`. -/
theorem sameBlock_top {i j : α} (hi : i ∈ V) (hj : j ∈ V) :
    (⊤ : Finpartition V).SameBlock i j := by
  rcases (⊤ : Finpartition V).exists_mem hi with ⟨B, hB, hiB⟩
  exact ⟨B, hB, hiB, (eq_of_mem_parts_top hB).symm ▸ hj⟩

/-- Distinct elements `i ≠ j` never lie in the same block of the discrete bottom partition `⊥`. -/
theorem not_sameBlock_bot_of_ne {i j : α} (hij : i ≠ j) :
    ¬ (⊥ : Finpartition V).SameBlock i j := by
  rintro ⟨B, hB, hiB, hjB⟩
  rcases Finpartition.mem_bot_iff.mp hB with ⟨x, -, rfl⟩
  rw [Finset.mem_singleton] at hiB hjB
  exact hij (hiB.trans hjB.symm)

/-- Non-vacuity witness for `Finpartition.SameBlock`: `0` and `1` lie in the same block of `⊤` on
`Fin 2`. -/
theorem sameBlock_top_zero_one :
    (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).SameBlock 0 1 :=
  sameBlock_top (Finset.mem_univ 0) (Finset.mem_univ 1)

/-- Non-tautology witness for `Finpartition.SameBlock`: `0` and `1` do not lie in the same block
of `⊥` on `Fin 2`. -/
theorem not_sameBlock_bot_zero_one :
    ¬ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).SameBlock 0 1 :=
  not_sameBlock_bot_of_ne (by decide)

private def twoBlockFinpartition (A B : Finset α) (hAB : Disjoint A B) (hunion : A ∪ B = V)
    (hA : A ≠ ∅) (hB : B ≠ ∅) : Finpartition V where
  parts := {A, B}
  supIndep := by
    refine Set.PairwiseDisjoint.supIndep fun x hx y hy hxy ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hxy rfl).elim
  sup_parts := by simpa [Finset.sup_insert, Finset.sup_singleton] using hunion
  bot_notMem := by simp [Finset.bot_eq_empty, hA.symm, hB.symm]

end SameBlock

section IntervalAndNoncrossing

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- Characterization of `Finpartition.IsNoncrossing` in terms of `Finpartition.SameBlock`: a
partition `π` of `V` is non-crossing if and only if whenever `a < b < c < d` in `V` satisfy
`π.SameBlock a c` and `π.SameBlock b d`, one also has `π.SameBlock a b`. -/
theorem isNoncrossing_iff_sameBlock {π : Finpartition V} :
    π.IsNoncrossing ↔
      ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
        a < b → b < c → c < d → π.SameBlock a c → π.SameBlock b d → π.SameBlock a b := by
  rw [isNoncrossing_iff_part]
  refine ⟨fun h a ha b hb c _ d _ hab hbc hcd hac hbd ↦ ?_,
    fun h a ha b hb c hc d hd hab hbc hcd ↦ ?_⟩
  · rw [sameBlock_iff_part_eq hb]
    exact h a ha b hb c ((π.sameBlock_iff_mem_part c a).mp hac.symm)
      d ((π.sameBlock_iff_mem_part d b).mp hbd.symm) hab hbc hcd
  · rw [← sameBlock_iff_part_eq hb]
    have hcV : c ∈ V := π.part_subset a hc
    have hdV : d ∈ V := π.part_subset b hd
    exact h a ha b hb c hcV d hdV hab hbc hcd
      ((π.sameBlock_iff_mem_part c a).mpr hc).symm
      ((π.sameBlock_iff_mem_part d b).mpr hd).symm

/-- Non-tautology witness for `Finpartition.IsNoncrossing`: on `Fin 4`, the crossing partition
`{{0, 2}, {1, 3}}` is not non-crossing. -/
theorem exists_not_isNoncrossing :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 4)), ¬ π.IsNoncrossing := by
  let π : Finpartition (Finset.univ : Finset (Fin 4)) :=
    twoBlockFinpartition {0, 2} {1, 3} (by decide) (by decide) (by decide) (by decide)
  refine ⟨π, fun hnc ↦ ?_⟩
  have h01 : π.SameBlock 0 1 :=
    isNoncrossing_iff_sameBlock.mp hnc 0 (by decide) 1 (by decide) 2 (by decide) 3 (by decide)
      (by decide) (by decide) (by decide)
      ⟨{0, 2}, by simp [π, twoBlockFinpartition], by decide, by decide⟩
      ⟨{1, 3}, by simp [π, twoBlockFinpartition], by decide, by decide⟩
  exact absurd h01 (by simp only [sameBlock_iff, π, twoBlockFinpartition]; decide)

/-- A partition `π` of a finite linearly ordered set `V` is an *interval partition*
($\pi \in \mathrm{Int}(V)$) if every block `B ∈ π.parts` is order-convex in `V`: whenever
`a ≤ b ≤ c` in `V` with `a, c ∈ B`, one also has `b ∈ B`. -/
def IsIntervalPartition (π : Finpartition V) : Prop :=
  ∀ B ∈ π.parts, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
    a ≤ b → b ≤ c → a ∈ B → c ∈ B → b ∈ B

/-- Definitional characterization of `Finpartition.IsIntervalPartition`. -/
theorem isIntervalPartition_def (π : Finpartition V) :
    π.IsIntervalPartition =
      (∀ B ∈ π.parts, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
        a ≤ b → b ≤ c → a ∈ B → c ∈ B → b ∈ B) := by
  rfl

/-- `π` is an interval partition if and only if every block `B ∈ π.parts` is order-convex in
`V`. -/
@[simp, grind =]
theorem isIntervalPartition_iff (π : Finpartition V) :
    π.IsIntervalPartition ↔
      ∀ B ∈ π.parts, ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V,
        a ≤ b → b ≤ c → a ∈ B → c ∈ B → b ∈ B :=
  Iff.rfl

/-- Decidability of `Finpartition.IsIntervalPartition` over a finite linearly ordered set. -/
instance instDecidablePredIsIntervalPartition :
    DecidablePred (IsIntervalPartition (V := V)) :=
  fun π ↦ decidable_of_iff _ (isIntervalPartition_iff π).symm

/-- Every interval partition $\pi \in \mathrm{Int}(V)$ is a non-crossing partition
$\pi \in \mathrm{NC}(V)$. -/
theorem IsIntervalPartition.isNoncrossing {π : Finpartition V}
    (hπ : π.IsIntervalPartition) : π.IsNoncrossing := by
  rw [isNoncrossing_iff_sameBlock]
  intro a ha b hb c hc _ _ hab hbc _ hac _
  rcases hac with ⟨B, hB, haB, hcB⟩
  exact ⟨B, hB, haB, hπ B hB a ha b hb c hc (le_of_lt hab) (le_of_lt hbc) haB hcB⟩

/-- The discrete bottom partition `⊥` of any finite linearly ordered set `V` is an interval
partition. -/
theorem isIntervalPartition_bot (V : Finset α) : (⊥ : Finpartition V).IsIntervalPartition := by
  intro B hB a _ b _ c _ hab hbc haB hcB
  rcases Finpartition.mem_bot_iff.mp hB with ⟨x, -, rfl⟩
  rw [Finset.mem_singleton] at haB hcB ⊢
  exact le_antisymm (hbc.trans_eq hcB) (haB ▸ hab)

/-- The indiscrete top partition `⊤` of any finite linearly ordered set `V` is an interval
partition. -/
theorem isIntervalPartition_top (V : Finset α) : (⊤ : Finpartition V).IsIntervalPartition := by
  intro B hB _ _ b hb _ _ _ _ _ _
  rwa [eq_of_mem_parts_top hB]

private def nestedFin3 : Finpartition (Finset.univ : Finset (Fin 3)) :=
  twoBlockFinpartition {0, 2} {1} (by decide) (by decide) (by decide) (by decide)

private lemma isNoncrossing_nestedFin3 : nestedFin3.IsNoncrossing := by
  rw [isNoncrossing_iff_sameBlock]
  intro _ _ _ _ _ _ _ _ hab hbc hcd
  omega

private lemma not_isIntervalPartition_nestedFin3 : ¬ nestedFin3.IsIntervalPartition := by
  intro hint
  have h1 : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) :=
    hint {0, 2} (by simp [nestedFin3, twoBlockFinpartition]) 0 (by decide) 1 (by decide)
      2 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact absurd h1 (by decide)

/-- Strict inclusion $\mathrm{Int}(V) \subsetneq \mathrm{NC}(V)$: on `Fin 3`, the partition
`{{0, 2}, {1}}` is non-crossing but is not an interval partition. -/
theorem exists_isNoncrossing_and_not_isIntervalPartition :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 3)),
      π.IsNoncrossing ∧ ¬ π.IsIntervalPartition :=
  ⟨nestedFin3, isNoncrossing_nestedFin3, not_isIntervalPartition_nestedFin3⟩

end IntervalAndNoncrossing

section InnerAndOuterBlocks

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- A block `B ∈ π.parts` of a partition `π` of `V` is an *inner block*
($B \in \mathrm{Inner}(\pi)$) if there exist `j ∈ B` and `i, k ∈ V` with `i < j < k`,
`π.SameBlock i k`, and `¬ π.SameBlock k j`. -/
def IsInnerBlock (π : Finpartition V) (B : Finset α) : Prop :=
  B ∈ π.parts ∧ ∃ j ∈ B, ∃ i ∈ V, ∃ k ∈ V,
    i < j ∧ j < k ∧ π.SameBlock i k ∧ ¬ π.SameBlock k j

/-- Definitional characterization of `Finpartition.IsInnerBlock`. -/
theorem isInnerBlock_def (π : Finpartition V) (B : Finset α) :
    π.IsInnerBlock B =
      (B ∈ π.parts ∧ ∃ j ∈ B, ∃ i ∈ V, ∃ k ∈ V,
        i < j ∧ j < k ∧ π.SameBlock i k ∧ ¬ π.SameBlock k j) := by
  rfl

/-- `B` is an inner block of `π` if and only if `B ∈ π.parts` and some `j ∈ B` lies strictly
between `i, k ∈ V` with `π.SameBlock i k` and `¬ π.SameBlock k j`. -/
@[simp, grind =]
theorem isInnerBlock_iff (π : Finpartition V) (B : Finset α) :
    π.IsInnerBlock B ↔
      B ∈ π.parts ∧ ∃ j ∈ B, ∃ i ∈ V, ∃ k ∈ V,
        i < j ∧ j < k ∧ π.SameBlock i k ∧ ¬ π.SameBlock k j :=
  Iff.rfl

/-- Decidability of `Finpartition.IsInnerBlock` over a finite linearly ordered set. -/
instance instDecidablePredIsInnerBlock (π : Finpartition V) : DecidablePred π.IsInnerBlock :=
  fun B ↦ decidable_of_iff _ (π.isInnerBlock_iff B).symm

/-- Every inner block of `π` belongs to `π.parts`. -/
theorem IsInnerBlock.mem_parts {π : Finpartition V} {B : Finset α} (h : π.IsInnerBlock B) :
    B ∈ π.parts :=
  h.1

/-- A block `B ∈ π.parts` of a partition `π` of `V` is an *outer block*
($B \in \mathrm{Outer}(\pi)$) if it belongs to `π.parts` and is not an inner block. -/
def IsOuterBlock (π : Finpartition V) (B : Finset α) : Prop :=
  B ∈ π.parts ∧ ¬ π.IsInnerBlock B

/-- Definitional characterization of `Finpartition.IsOuterBlock`. -/
theorem isOuterBlock_def (π : Finpartition V) (B : Finset α) :
    π.IsOuterBlock B = (B ∈ π.parts ∧ ¬ π.IsInnerBlock B) := by
  rfl

/-- `B` is an outer block of `π` if and only if `B ∈ π.parts` and `B` is not an inner block of
`π`. -/
@[simp, grind =]
theorem isOuterBlock_iff (π : Finpartition V) (B : Finset α) :
    π.IsOuterBlock B ↔ B ∈ π.parts ∧ ¬ π.IsInnerBlock B :=
  Iff.rfl

/-- Decidability of `Finpartition.IsOuterBlock` over a finite linearly ordered set. -/
instance instDecidablePredIsOuterBlock (π : Finpartition V) : DecidablePred π.IsOuterBlock :=
  fun B ↦ decidable_of_iff _ (π.isOuterBlock_iff B).symm

/-- Every outer block of `π` belongs to `π.parts`. -/
theorem IsOuterBlock.mem_parts {π : Finpartition V} {B : Finset α} (h : π.IsOuterBlock B) :
    B ∈ π.parts :=
  h.1

/-- An outer block of `π` is not an inner block of `π`. -/
theorem IsOuterBlock.not_isInnerBlock {π : Finpartition V} {B : Finset α}
    (h : π.IsOuterBlock B) : ¬ π.IsInnerBlock B :=
  h.2

private lemma enclose_of_isNoncrossing {π : Finpartition V} (hπ : π.IsNoncrossing)
    {A B : Finset α} (hA : A ∈ π.parts) (hB : B ∈ π.parts) (hAB : A ≠ B)
    {i j₀ k : α} (hiA : i ∈ A) (hkA : k ∈ A) (hj₀B : j₀ ∈ B)
    (hij₀ : i < j₀) (hj₀k : j₀ < k) {j : α} (hjB : j ∈ B) : i < j ∧ j < k := by
  have hjA : j ∉ A := fun h ↦ hAB (π.eq_of_mem_parts hA hB h hjB)
  refine ⟨?_, ?_⟩
  · by_contra! hji
    have hji_lt : j < i := lt_of_le_of_ne hji fun heq ↦ hjA (heq ▸ hiA)
    have hBA : B = A := isNoncrossing_iff.mp hπ B hB A hA j hjB i hiA j₀ hj₀B k hkA hji_lt hij₀ hj₀k
    exact hAB hBA.symm
  · by_contra! hkj
    have hkj_lt : k < j := lt_of_le_of_ne hkj fun heq ↦ hjA (heq.symm ▸ hkA)
    exact hAB (isNoncrossing_iff.mp hπ A hA B hB i hiA j₀ hj₀B k hkA j hjB hij₀ hj₀k hkj_lt)

/-- For a non-crossing partition `π`, a subset `B` is an inner block of `π` if and only if
`B ∈ π.parts` and there exist a distinct block `A ∈ π.parts` (`A ≠ B`) and elements `i, k ∈ A`
strictly enclosing every element `j ∈ B` (`i < j < k`). -/
theorem IsNoncrossing.isInnerBlock_iff_forall {π : Finpartition V} (hπ : π.IsNoncrossing)
    (B : Finset α) :
    π.IsInnerBlock B ↔
      B ∈ π.parts ∧ ∃ A ∈ π.parts, A ≠ B ∧ ∃ i ∈ A, ∃ k ∈ A, ∀ j ∈ B, i < j ∧ j < k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hB, j₀, hj₀B, i, -, k, -, hij₀, hj₀k, ⟨A, hA, hiA, hkA⟩, hnot_kj₀⟩
    have hAB : A ≠ B := by
      rintro rfl
      exact hnot_kj₀ ⟨A, hA, hkA, hj₀B⟩
    exact ⟨hB, A, hA, hAB, i, hiA, k, hkA, fun j hjB ↦
      enclose_of_isNoncrossing hπ hA hB hAB hiA hkA hj₀B hij₀ hj₀k hjB⟩
  · rcases h with ⟨hB, A, hA, hAB, i, hiA, k, hkA, hforall⟩
    rcases π.nonempty_of_mem_parts hB with ⟨j₀, hj₀B⟩
    rcases hforall j₀ hj₀B with ⟨hij₀, hj₀k⟩
    refine ⟨hB, j₀, hj₀B, i, π.le hA hiA, k, π.le hA hkA, hij₀, hj₀k, ⟨A, hA, hiA, hkA⟩, ?_⟩
    rintro ⟨C, hC, hkC, hj₀C⟩
    exact hAB ((π.eq_of_mem_parts hA hC hkA hkC).trans (π.eq_of_mem_parts hC hB hj₀C hj₀B))

/-- The finite set $\mathrm{Inner}(\pi)$ of inner blocks of a partition `π`. -/
def innerBlocks (π : Finpartition V) : Finset (Finset α) :=
  π.parts.filter π.IsInnerBlock

/-- Definitional unfolding of `Finpartition.innerBlocks`. -/
theorem innerBlocks_def (π : Finpartition V) :
    π.innerBlocks = π.parts.filter π.IsInnerBlock := by
  rfl

/-- The finite set $\mathrm{Outer}(\pi)$ of outer blocks of a partition `π`. -/
def outerBlocks (π : Finpartition V) : Finset (Finset α) :=
  π.parts.filter π.IsOuterBlock

/-- Definitional unfolding of `Finpartition.outerBlocks`. -/
theorem outerBlocks_def (π : Finpartition V) :
    π.outerBlocks = π.parts.filter π.IsOuterBlock := by
  rfl

/-- A finset `B` belongs to `π.innerBlocks` if and only if `π.IsInnerBlock B`. -/
@[simp, grind =]
theorem mem_innerBlocks_iff (π : Finpartition V) (B : Finset α) :
    B ∈ π.innerBlocks ↔ π.IsInnerBlock B := by
  rw [innerBlocks_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- A finset `B` belongs to `π.outerBlocks` if and only if `π.IsOuterBlock B`. -/
@[simp, grind =]
theorem mem_outerBlocks_iff (π : Finpartition V) (B : Finset α) :
    B ∈ π.outerBlocks ↔ π.IsOuterBlock B := by
  rw [outerBlocks_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every inner block in `Finpartition.innerBlocks` belongs to `π.parts`. -/
theorem innerBlocks_subset_parts (π : Finpartition V) : π.innerBlocks ⊆ π.parts :=
  fun B hB ↦ ((π.mem_innerBlocks_iff B).mp hB).mem_parts

/-- Every outer block in `Finpartition.outerBlocks` belongs to `π.parts`. -/
theorem outerBlocks_subset_parts (π : Finpartition V) : π.outerBlocks ⊆ π.parts :=
  fun B hB ↦ ((π.mem_outerBlocks_iff B).mp hB).mem_parts

/-- Every partition `π` decomposes as the union of its inner blocks and outer blocks:
$\mathrm{Inner}(\pi) \cup \mathrm{Outer}(\pi) = \pi.\mathrm{parts}$. -/
theorem innerBlocks_union_outerBlocks (π : Finpartition V) :
    π.innerBlocks ∪ π.outerBlocks = π.parts := by
  ext B
  simp only [Finset.mem_union, mem_innerBlocks_iff, mem_outerBlocks_iff, isOuterBlock_iff]
  by_cases h : π.IsInnerBlock B
  · exact ⟨fun _ ↦ h.mem_parts, fun _ ↦ Or.inl h⟩
  · exact ⟨fun h' ↦ h'.elim (fun h1 ↦ (h h1).elim) (fun h2 ↦ h2.1), fun hB ↦ Or.inr ⟨hB, h⟩⟩

/-- The sets of inner blocks and outer blocks of a partition `π` are disjoint. -/
theorem disjoint_innerBlocks_outerBlocks (π : Finpartition V) :
    Disjoint π.innerBlocks π.outerBlocks := by
  rw [Finset.disjoint_left]
  intro B hBin hBout
  exact ((π.mem_outerBlocks_iff B).mp hBout).not_isInnerBlock ((π.mem_innerBlocks_iff B).mp hBin)

/-- No subset `B` is an inner block of an interval partition `π`. -/
theorem not_isInnerBlock_of_isIntervalPartition {π : Finpartition V}
    (hπ : π.IsIntervalPartition) (B : Finset α) :
    ¬ π.IsInnerBlock B := by
  rintro ⟨hB, j, hjB, i, hiV, k, hkV, hij, hjk, ⟨A, hA, hiA, hkA⟩, hnot_kj⟩
  have hjA : j ∈ A := hπ A hA i hiV j (π.le hB hjB) k hkV (le_of_lt hij) (le_of_lt hjk) hiA hkA
  exact hnot_kj ⟨A, hA, hkA, hjA⟩

/-- An interval partition has no inner blocks: $\mathrm{Inner}(\pi) = \emptyset$. -/
theorem innerBlocks_eq_empty_of_isIntervalPartition {π : Finpartition V}
    (hπ : π.IsIntervalPartition) : π.innerBlocks = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro B hB
  exact not_isInnerBlock_of_isIntervalPartition hπ B ((π.mem_innerBlocks_iff B).mp hB)

/-- Every block of an interval partition is an outer block:
$\mathrm{Outer}(\pi) = \pi.\mathrm{parts}$. -/
theorem outerBlocks_eq_parts_of_isIntervalPartition {π : Finpartition V}
    (hπ : π.IsIntervalPartition) : π.outerBlocks = π.parts := by
  rw [← π.innerBlocks_union_outerBlocks, innerBlocks_eq_empty_of_isIntervalPartition hπ,
    Finset.empty_union]

/-- A non-crossing partition $\pi \in \mathrm{NC}(V)$ has no inner blocks
($\mathrm{Inner}(\pi) = \emptyset$) if and only if $\pi$ is an interval partition
($\pi \in \mathrm{Int}(V)$). -/
theorem IsNoncrossing.innerBlocks_eq_empty_iff_isIntervalPartition {π : Finpartition V}
    (hπ : π.IsNoncrossing) : π.innerBlocks = ∅ ↔ π.IsIntervalPartition := by
  refine ⟨fun hempty A hA a ha b hb c hc hab hbc haA hcA ↦ ?_,
    innerBlocks_eq_empty_of_isIntervalPartition⟩
  by_contra hbA
  have hab_lt : a < b := lt_of_le_of_ne hab fun heq ↦ hbA (heq ▸ haA)
  have hbc_lt : b < c := lt_of_le_of_ne hbc fun heq ↦ hbA (heq.symm ▸ hcA)
  rcases π.exists_mem hb with ⟨B, hB, hbB⟩
  have hAB : A ≠ B := fun heq ↦ hbA (heq ▸ hbB)
  have hinner : π.IsInnerBlock B := (hπ.isInnerBlock_iff_forall B).mpr ⟨hB, A, hA, hAB,
    a, haA, c, hcA, fun j hjB ↦
      enclose_of_isNoncrossing hπ hA hB hAB haA hcA hbB hab_lt hbc_lt hjB⟩
  exact Finset.notMem_empty B (hempty ▸ (π.mem_innerBlocks_iff B).mpr hinner)

/-- Non-vacuity witness for `Finpartition.IsInnerBlock`: on `Fin 3`, the non-crossing partition
`{{0, 2}, {1}}` has an inner block. -/
theorem exists_isInnerBlock :
    ∃ (π : Finpartition (Finset.univ : Finset (Fin 3))) (B : Finset (Fin 3)),
      π.IsInnerBlock B := by
  obtain ⟨B, hB⟩ := Finset.ne_empty_iff_nonempty.mp
    (mt isNoncrossing_nestedFin3.innerBlocks_eq_empty_iff_isIntervalPartition.mp
      not_isIntervalPartition_nestedFin3)
  exact ⟨nestedFin3, B, (nestedFin3.mem_innerBlocks_iff B).mp hB⟩

/-- Non-tautology witness for `Finpartition.IsInnerBlock`: on `Fin 3`, the top partition `⊤` has
no inner blocks. -/
theorem exists_not_isInnerBlock :
    ∃ (π : Finpartition (Finset.univ : Finset (Fin 3))) (B : Finset (Fin 3)),
      ¬ π.IsInnerBlock B :=
  ⟨⊤, Finset.univ, not_isInnerBlock_of_isIntervalPartition (isIntervalPartition_top _) _⟩

/-- Non-vacuity witness for `Finpartition.IsOuterBlock`: on `Fin 3`, the top partition `⊤` has an
outer block. -/
theorem exists_isOuterBlock :
    ∃ (π : Finpartition (Finset.univ : Finset (Fin 3))) (B : Finset (Fin 3)),
      π.IsOuterBlock B := by
  rcases (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).exists_mem (Finset.mem_univ 0) with
    ⟨B, hB, -⟩
  exact ⟨⊤, B, hB, not_isInnerBlock_of_isIntervalPartition (isIntervalPartition_top _) B⟩

/-- Non-tautology witness for `Finpartition.IsOuterBlock`: on `Fin 3`, not every subset is an
outer block. -/
theorem exists_not_isOuterBlock :
    ∃ (π : Finpartition (Finset.univ : Finset (Fin 3))) (B : Finset (Fin 3)),
      ¬ π.IsOuterBlock B := by
  rcases exists_isInnerBlock with ⟨π, B, hB⟩
  exact ⟨π, B, fun h ↦ h.not_isInnerBlock hB⟩

end InnerAndOuterBlocks

section NCPrimePartitions

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- A partition `π` of `V` is a *prime non-crossing partition* ($\pi \in \mathrm{NC}'(V)$) if `π`
is non-crossing and, whenever `V` is non-empty, `V.min' hV` and `V.max' hV` lie in the same block
of `π`. -/
def IsNCPrime (π : Finpartition V) : Prop :=
  π.IsNoncrossing ∧ ∀ (hV : V.Nonempty), π.SameBlock (V.min' hV) (V.max' hV)

/-- Definitional characterization of `Finpartition.IsNCPrime`. -/
theorem isNCPrime_def (π : Finpartition V) :
    π.IsNCPrime =
      (π.IsNoncrossing ∧ ∀ (hV : V.Nonempty), π.SameBlock (V.min' hV) (V.max' hV)) := by
  rfl

/-- `π` is a prime non-crossing partition if and only if `π` is non-crossing and, whenever `V` is
nonempty, `V.min' hV` and `V.max' hV` lie in the same block of `π`. -/
@[simp, grind =]
theorem isNCPrime_iff (π : Finpartition V) :
    π.IsNCPrime ↔
      π.IsNoncrossing ∧ ∀ (hV : V.Nonempty), π.SameBlock (V.min' hV) (V.max' hV) :=
  Iff.rfl

/-- Every prime non-crossing partition $\pi \in \mathrm{NC}'(V)$ is non-crossing. -/
theorem IsNCPrime.isNoncrossing {π : Finpartition V} (hπ : π.IsNCPrime) :
    π.IsNoncrossing :=
  hπ.1

/-- For $\pi \in \mathrm{NC}'(V)$ and `hV : V.Nonempty`, `V.min' hV` and `V.max' hV` lie in the
same block of `π`. -/
theorem IsNCPrime.sameBlock_min'_max' {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) : π.SameBlock (V.min' hV) (V.max' hV) :=
  hπ.2 hV

/-- The indiscrete top partition `⊤` of `V` is a prime non-crossing partition. -/
theorem isNCPrime_top (V : Finset α) : (⊤ : Finpartition V).IsNCPrime :=
  ⟨isNoncrossing_top, fun hV ↦ sameBlock_top (V.min'_mem hV) (V.max'_mem hV)⟩

/-- The distinguished outer block $B^o(\pi)$ of a partition `π` of a non-empty finite linearly
ordered set `V`, defined as the block `π.part (V.min' hV)` containing the minimum element of `V`. -/
def outerBlockPrime (π : Finpartition V) (hV : V.Nonempty) : Finset α :=
  π.part (V.min' hV)

/-- Definitional unfolding of `Finpartition.outerBlockPrime`. -/
theorem outerBlockPrime_def (π : Finpartition V) (hV : V.Nonempty) :
    π.outerBlockPrime hV = π.part (V.min' hV) := by
  rfl

/-- For non-empty `V`, the distinguished block `π.outerBlockPrime hV` belongs to `π.parts`. -/
@[simp]
theorem outerBlockPrime_mem_parts (π : Finpartition V) (hV : V.Nonempty) :
    π.outerBlockPrime hV ∈ π.parts :=
  π.part_mem.mpr (V.min'_mem hV)

/-- For non-empty `V`, the minimum element `V.min' hV` belongs to `π.outerBlockPrime hV`. -/
@[simp]
theorem min'_mem_outerBlockPrime (π : Finpartition V) (hV : V.Nonempty) :
    V.min' hV ∈ π.outerBlockPrime hV :=
  π.mem_part (V.min'_mem hV)

/-- An element `x` belongs to `π.outerBlockPrime hV` if and only if `x` lies in the same block of
`π` as `V.min' hV`. -/
theorem mem_outerBlockPrime_iff (π : Finpartition V) (hV : V.Nonempty) (x : α) :
    x ∈ π.outerBlockPrime hV ↔ π.SameBlock x (V.min' hV) :=
  (π.sameBlock_iff_mem_part x (V.min' hV)).symm

/-- For $\pi \in \mathrm{NC}'(V)$ and `hV : V.Nonempty`, the maximum element `V.max' hV` belongs
to `π.outerBlockPrime hV`. -/
theorem IsNCPrime.max'_mem_outerBlockPrime {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) : V.max' hV ∈ π.outerBlockPrime hV :=
  (π.mem_outerBlockPrime_iff hV (V.max' hV)).mpr (hπ.sameBlock_min'_max' hV).symm

/-- For any non-crossing partition `π` of a non-empty set `V`, the block `π.outerBlockPrime hV`
containing `V.min' hV` is an outer block of `π`. -/
theorem IsNoncrossing.isOuterBlock_outerBlockPrime {π : Finpartition V}
    (hπ : π.IsNoncrossing) (hV : V.Nonempty) :
    π.IsOuterBlock (π.outerBlockPrime hV) := by
  refine ⟨π.outerBlockPrime_mem_parts hV, ?_⟩
  rintro ⟨-, j, hjB, i, hiV, k, hkV, hij, hjk, hik, hnot_kj⟩
  have hmj : π.SameBlock (V.min' hV) j :=
    ⟨π.outerBlockPrime hV, π.outerBlockPrime_mem_parts hV, π.min'_mem_outerBlockPrime hV, hjB⟩
  have hmi : V.min' hV ≤ i := V.min'_le i hiV
  rcases lt_or_eq_of_le hmi with hmi_lt | hmi_eq
  · have hmi_same : π.SameBlock (V.min' hV) i :=
      isNoncrossing_iff_sameBlock.mp hπ (V.min' hV) (V.min'_mem hV) i hiV
        j (π.le (π.outerBlockPrime_mem_parts hV) hjB) k hkV hmi_lt hij hjk hmj hik
    exact hnot_kj (hik.symm.trans (hmi_same.symm.trans hmj))
  · subst hmi_eq
    exact hnot_kj (hik.symm.trans hmj)

/-- For $\pi \in \mathrm{NC}'(V)$ and `hV : V.Nonempty`, `π.outerBlockPrime hV` is an outer block
of `π`. -/
theorem IsNCPrime.isOuterBlock_outerBlockPrime {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) : π.IsOuterBlock (π.outerBlockPrime hV) :=
  hπ.isNoncrossing.isOuterBlock_outerBlockPrime hV

/-- For $\pi \in \mathrm{NC}'(V)$ and `hV : V.Nonempty`, every block `B ∈ π.parts` distinct from
`π.outerBlockPrime hV` is an inner block of `π`. -/
theorem IsNCPrime.isInnerBlock_of_ne_outerBlockPrime {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) {B : Finset α} (hB : B ∈ π.parts) (hBne : B ≠ π.outerBlockPrime hV) :
    π.IsInnerBlock B := by
  rcases π.nonempty_of_mem_parts hB with ⟨j, hjB⟩
  have hjV : j ∈ V := π.le hB hjB
  have hj_not_Bo : j ∉ π.outerBlockPrime hV := fun hjBo ↦
    hBne (π.eq_of_mem_parts hB (π.outerBlockPrime_mem_parts hV) hjB hjBo)
  have hmin_lt_j : V.min' hV < j :=
    lt_of_le_of_ne (V.min'_le j hjV) fun heq ↦ hj_not_Bo (heq ▸ π.min'_mem_outerBlockPrime hV)
  have hj_lt_max : j < V.max' hV :=
    lt_of_le_of_ne (V.le_max' j hjV) fun heq ↦ hj_not_Bo (heq ▸ hπ.max'_mem_outerBlockPrime hV)
  refine ⟨hB, j, hjB, V.min' hV, V.min'_mem hV, V.max' hV, V.max'_mem hV,
    hmin_lt_j, hj_lt_max, hπ.sameBlock_min'_max' hV, ?_⟩
  intro hmax_j
  exact hj_not_Bo ((π.mem_outerBlockPrime_iff hV j).mpr
    (hmax_j.symm.trans (hπ.sameBlock_min'_max' hV).symm))

/-- For $\pi \in \mathrm{NC}'(V)$ and `hV : V.Nonempty`, a subset `B` is an outer block of `π` if
and only if `B = π.outerBlockPrime hV`. -/
theorem IsNCPrime.isOuterBlock_iff_eq_outerBlockPrime {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) (B : Finset α) :
    π.IsOuterBlock B ↔ B = π.outerBlockPrime hV := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hπ.isOuterBlock_outerBlockPrime hV⟩
  by_contra hne
  exact h.not_isInnerBlock (hπ.isInnerBlock_of_ne_outerBlockPrime hV h.mem_parts hne)

/-- For $\pi \in \mathrm{NC}'(V)$ and `hV : V.Nonempty`, `π.outerBlockPrime hV` is the unique
outer block of `π`: $\mathrm{Outer}(\pi) = \{B^o(\pi)\}$. -/
theorem outerBlocks_eq_singleton_outerBlockPrime {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) : π.outerBlocks = {π.outerBlockPrime hV} := by
  ext B
  rw [mem_outerBlocks_iff, hπ.isOuterBlock_iff_eq_outerBlockPrime hV, Finset.mem_singleton]

/-- For $\pi \in \mathrm{NC}'(V)$ and `hV : V.Nonempty`, the inner blocks of `π` are precisely all
blocks other than `π.outerBlockPrime hV`:
$\mathrm{Inner}(\pi) = \pi.\mathrm{parts} \setminus \{B^o(\pi)\}$. -/
theorem innerBlocks_eq_erase_outerBlockPrime {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) : π.innerBlocks = π.parts.erase (π.outerBlockPrime hV) := by
  ext B
  simp only [mem_innerBlocks_iff, Finset.mem_erase]
  refine ⟨fun h ↦ ⟨?_, h.mem_parts⟩, fun ⟨hne, hB⟩ ↦
    hπ.isInnerBlock_of_ne_outerBlockPrime hV hB hne⟩
  rintro rfl
  exact (hπ.isOuterBlock_outerBlockPrime hV).not_isInnerBlock h

/-- When `1 < #V` and $\pi \in \mathrm{NC}'(V)$, the outer block `π.outerBlockPrime hV` contains
at least two distinct elements (`V.min' hV` and `V.max' hV`), so `2 ≤ #(π.outerBlockPrime hV)`. -/
theorem IsNCPrime.two_le_card_outerBlockPrime {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) (hcard : 1 < #V) :
    2 ≤ #(π.outerBlockPrime hV) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp hcard
  have hmin_lt_max : V.min' hV < V.max' hV := by
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact (V.min'_le x hx).trans_lt (hlt.trans_le (V.le_max' y hy))
    · exact (V.min'_le y hy).trans_lt (hlt.trans_le (V.le_max' x hx))
  exact Finset.one_lt_card_iff.mpr ⟨V.min' hV, V.max' hV, π.min'_mem_outerBlockPrime hV,
    hπ.max'_mem_outerBlockPrime hV, hmin_lt_max.ne⟩

/-- When `1 < #V` and $\pi \in \mathrm{NC}'(V)$, the outer block `π.outerBlockPrime hV` does not
have cardinality `1`. -/
theorem IsNCPrime.card_outerBlockPrime_ne_one {π : Finpartition V} (hπ : π.IsNCPrime)
    (hV : V.Nonempty) (hcard : 1 < #V) :
    #(π.outerBlockPrime hV) ≠ 1 := by
  have h2 := hπ.two_le_card_outerBlockPrime hV hcard
  omega

/-- When `1 < #V` and $\pi \in \mathrm{NC}'(V)$, removing any family `S` of singleton sets leaves
at least one block (`π.outerBlockPrime hV`) in `π.parts \ S`. -/
theorem IsNCPrime.one_le_card_parts_sdiff_of_forall_card_eq_one {π : Finpartition V}
    (hπ : π.IsNCPrime) (hcard : 1 < #V) {S : Finset (Finset α)}
    (hS : ∀ B ∈ S, #B = 1) :
    1 ≤ #(π.parts \ S) := by
  have hV : V.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  refine Finset.card_pos.mpr ⟨π.outerBlockPrime hV, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · exact π.outerBlockPrime_mem_parts hV
  · intro hmemS
    exact hπ.card_outerBlockPrime_ne_one hV hcard (hS _ hmemS)

/-- On `Fin 2`, the discrete bottom partition `⊥` is not a prime non-crossing partition. -/
theorem not_isNCPrime_bot_fin_two :
    ¬ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).IsNCPrime := by
  intro hprime
  have hmin : (Finset.univ : Finset (Fin 2)).min' Finset.univ_nonempty = 0 :=
    (Finset.min'_eq_iff _ _ _).mpr (by decide)
  have hmax : (Finset.univ : Finset (Fin 2)).max' Finset.univ_nonempty = 1 :=
    (Finset.max'_eq_iff _ _ _).mpr (by decide)
  have hsame := hprime.sameBlock_min'_max' Finset.univ_nonempty
  rw [hmin, hmax] at hsame
  exact not_sameBlock_bot_zero_one hsame

/-- Non-tautology witness for `Finpartition.IsNCPrime`: on `Fin 2`, the discrete partition `⊥` is
non-crossing but is not a prime non-crossing partition. -/
theorem exists_isNoncrossing_and_not_isNCPrime :
    ∃ π : Finpartition (Finset.univ : Finset (Fin 2)),
      π.IsNoncrossing ∧ ¬ π.IsNCPrime :=
  ⟨⊥, isNoncrossing_bot, not_isNCPrime_bot_fin_two⟩

end NCPrimePartitions

section BelinschiNicaOrder

variable {α : Type*} [LinearOrder α] {V : Finset α}

/-- The *Belinschi–Nica tight order* $\pi \ll \sigma$ (`Finpartition.NCTightLe`) on partitions of
a finite linearly ordered set `V`: `π` refines `σ` (`π ≤ σ`) and, for every block `B ∈ σ.parts`
with `hB : B.Nonempty`, `B.min' hB` and `B.max' hB` lie in the same block of `π`. -/
def NCTightLe (π σ : Finpartition V) : Prop :=
  π ≤ σ ∧ ∀ B ∈ σ.parts, ∀ (hB : B.Nonempty), π.SameBlock (B.min' hB) (B.max' hB)

/-- Definitional characterization of `Finpartition.NCTightLe`. -/
theorem ncTightLe_def (π σ : Finpartition V) :
    π.NCTightLe σ =
      (π ≤ σ ∧ ∀ B ∈ σ.parts, ∀ (hB : B.Nonempty), π.SameBlock (B.min' hB) (B.max' hB)) := by
  rfl

/-- `π.NCTightLe σ` holds if and only if `π ≤ σ` and every nonempty block `B ∈ σ.parts` has
`B.min' hB` and `B.max' hB` in the same block of `π`. -/
@[simp, grind =]
theorem ncTightLe_iff (π σ : Finpartition V) :
    π.NCTightLe σ ↔
      π ≤ σ ∧ ∀ B ∈ σ.parts, ∀ (hB : B.Nonempty), π.SameBlock (B.min' hB) (B.max' hB) :=
  Iff.rfl

/-- Tight refinement $\pi \ll \sigma$ implies ordinary partition refinement `π ≤ σ`. -/
theorem NCTightLe.le {π σ : Finpartition V} (h : π.NCTightLe σ) : π ≤ σ :=
  h.1

/-- Under $\pi \ll \sigma$, the minimum and maximum of every non-empty block `B ∈ σ.parts` lie in
the same block of `π`. -/
theorem NCTightLe.sameBlock_min'_max' {π σ : Finpartition V} (h : π.NCTightLe σ)
    {B : Finset α} (hB : B ∈ σ.parts) (hBne : B.Nonempty) :
    π.SameBlock (B.min' hBne) (B.max' hBne) :=
  h.2 B hB hBne

/-- The Belinschi–Nica tight order $\ll$ is reflexive: $\pi \ll \pi$. -/
theorem ncTightLe_refl (π : Finpartition V) : π.NCTightLe π :=
  ⟨le_rfl, fun B hB hBne ↦ ⟨B, hB, B.min'_mem hBne, B.max'_mem hBne⟩⟩

/-- The Belinschi–Nica tight order $\ll$ is antisymmetric: if $\pi \ll \sigma$ and
$\sigma \ll \pi$, then `π = σ`. -/
theorem ncTightLe_antisymm {π σ : Finpartition V}
    (h₁ : π.NCTightLe σ) (h₂ : σ.NCTightLe π) : π = σ :=
  le_antisymm h₁.le h₂.le

/-- The Belinschi–Nica tight order $\ll$ is transitive: if $\pi \ll \sigma$ and $\sigma \ll \tau$,
then $\pi \ll \tau$. -/
theorem NCTightLe.trans {π σ τ : Finpartition V}
    (h₁ : π.NCTightLe σ) (h₂ : σ.NCTightLe τ) : π.NCTightLe τ := by
  refine ⟨h₁.le.trans h₂.le, fun B hB hBne ↦ ?_⟩
  rcases h₂.sameBlock_min'_max' hB hBne with ⟨C, hC, hminC, hmaxC⟩
  rcases h₂.le hC with ⟨B', hB', hCB'⟩
  have hBB' : B = B' := τ.eq_of_mem_parts hB hB' (B.min'_mem hBne) (hCB' hminC)
  have hCB : C ⊆ B := hBB' ▸ hCB'
  have hCne : C.Nonempty := ⟨B.min' hBne, hminC⟩
  have hmin_eq : C.min' hCne = B.min' hBne :=
    le_antisymm (C.min'_le _ hminC) (B.min'_le _ (hCB (C.min'_mem hCne)))
  have hmax_eq : C.max' hCne = B.max' hBne :=
    le_antisymm (B.le_max' _ (hCB (C.max'_mem hCne))) (C.le_max' _ hmaxC)
  rw [← hmin_eq, ← hmax_eq]
  exact h₁.sameBlock_min'_max' hC hCne

/-- For any non-crossing partition $\pi \in \mathrm{NC}(V)$, $\pi \in \mathrm{NC}'(V)$ if and only
if $\pi \ll \top$. -/
theorem isNCPrime_iff_ncTightLe_top {π : Finpartition V} (hπ : π.IsNoncrossing) :
    π.IsNCPrime ↔ π.NCTightLe ⊤ := by
  refine ⟨fun h ↦ ⟨le_top, fun B hB hBne ↦ ?_⟩, fun h ↦ ⟨hπ, fun hV ↦ ?_⟩⟩
  · obtain rfl := eq_of_mem_parts_top hB
    exact h.sameBlock_min'_max' hBne
  · rcases (⊤ : Finpartition V).exists_mem (V.min'_mem hV) with ⟨B, hB, -⟩
    obtain rfl := eq_of_mem_parts_top hB
    exact h.sameBlock_min'_max' hB hV

/-- Downward closure of $\mathrm{NC}'(V)$ under the Belinschi–Nica tight order: if
$\pi \in \mathrm{NC}(V)$ satisfies $\pi \ll \sigma$ for some $\sigma \in \mathrm{NC}'(V)$, then
$\pi \in \mathrm{NC}'(V)$. -/
theorem NCTightLe.isNCPrime {π σ : Finpartition V}
    (hπ : π.IsNoncrossing) (h : π.NCTightLe σ) (hσ : σ.IsNCPrime) :
    π.IsNCPrime :=
  (isNCPrime_iff_ncTightLe_top hπ).mpr
    (h.trans ((isNCPrime_iff_ncTightLe_top hσ.isNoncrossing).mp hσ))

/-- Non-diagonal positive witness for `Finpartition.NCTightLe`: on `Fin 3`, the partition
`π = {{0, 2}, {1}}` satisfies `π ≠ ⊤` and `π.NCTightLe ⊤`. -/
theorem exists_ne_and_ncTightLe :
    ∃ π σ : Finpartition (Finset.univ : Finset (Fin 3)),
      π ≠ σ ∧ π.NCTightLe σ := by
  refine ⟨nestedFin3, ⊤, fun heq ↦ not_isIntervalPartition_nestedFin3 ?_, ?_⟩
  · exact heq.symm ▸ isIntervalPartition_top _
  · refine (isNCPrime_iff_ncTightLe_top isNoncrossing_nestedFin3).mp
      ⟨isNoncrossing_nestedFin3, fun hV ↦ ?_⟩
    have hmin : (Finset.univ : Finset (Fin 3)).min' hV = 0 :=
      (Finset.min'_eq_iff _ _ _).mpr (by decide)
    have hmax : (Finset.univ : Finset (Fin 3)).max' hV = 2 :=
      (Finset.max'_eq_iff _ _ _).mpr (by decide)
    rw [hmin, hmax]
    exact ⟨{0, 2}, by simp [nestedFin3, twoBlockFinpartition], by decide, by decide⟩

/-- Non-tautology witness for `Finpartition.NCTightLe`: on `Fin 2`, `⊥ ≤ ⊤` holds in the partition
lattice, while `¬ (⊥ : Finpartition univ).NCTightLe ⊤`. -/
theorem exists_le_and_not_ncTightLe :
    ∃ π σ : Finpartition (Finset.univ : Finset (Fin 2)),
      π ≤ σ ∧ ¬ π.NCTightLe σ := by
  refine ⟨⊥, ⊤, bot_le, fun h ↦ not_isNCPrime_bot_fin_two ?_⟩
  exact (isNCPrime_iff_ncTightLe_top isNoncrossing_bot).mpr h

end BelinschiNicaOrder

end Finpartition

end
