module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.GroupTheory.Finiteness
public import TauCeti.NumberTheory.UnitEquation.Nondegenerate

import TauCeti.FieldTheory.RatFunc.Basic

/-!
# Multivariate Nondegenerate Subsum Decomposition and Ratio Equivalence

This module extends `TauCeti.NumberTheory.UnitEquation.Nondegenerate` with the partition theory of
vanishing subsums, arity-by-arity finiteness equivalences between inhomogeneous solutions and
homogeneous coordinate ratios, unknown-merging cross-ratio finiteness, and the positive
characteristic Frobenius obstruction in rational function fields, following:

* Reindexing equivalences (`TauCeti.isNondegenerateSolution_comp_equiv_iff`,
  `TauCeti.isNondegenerateHomogeneousSolution_comp_equiv_iff`) and nonzero scalar coefficient
  scaling (`TauCeti.isNondegenerateHomogeneousSolution_smul_left_iff`);
* Nondegenerate zero-sum block partitions (`TauCeti.IsNondegenerateZeroSumPartition`), existence of
  minimal zero-sum partitions over arbitrary semirings
  (`TauCeti.exists_isNondegenerateZeroSumPartition`,
  `TauCeti.exists_isNondegenerateZeroSumPartition_and_compl`), and infinite degenerate solution
  fibers over infinite unit subgroups (`TauCeti.infinite_solutions_of_not_isNondegenerateSolution`);
* Arity finiteness properties (`TauCeti.HasFiniteNondegenerateSolutions`,
  `TauCeti.HasFiniteNondegenerateHomogeneousRatios`), their exact equivalence between arity `m` and
  homogeneous arity `m + 1`
  (`TauCeti.hasFiniteNondegenerateSolutions_iff_hasFiniteNondegenerateHomogeneousRatios_succ`), and
  unknown-merging cross-ratio finiteness
  (`TauCeti.HasFiniteNondegenerateSolutions.finite_crossRatio_of_eq_mul`);
* Positive-characteristic Frobenius counterexample in `RatFunc k`
  (`RatFunc.frobeniusUnitSubgroup`, `RatFunc.frobeniusSolutionPair`,
  `RatFunc.not_hasFiniteNondegenerateSolutions_frobeniusUnitSubgroup`) together with concrete
  non-vacuity and separation witnesses over `ℚ` and `RatFunc (ZMod 2)`.

## Main declarations

* `TauCeti.isNondegenerateSolution_comp_equiv_iff`,
  `TauCeti.isNondegenerateHomogeneousSolution_comp_equiv_iff`,
  `TauCeti.isNondegenerateHomogeneousSolution_smul_left_iff`: reindexing and scalar invariance.
* `TauCeti.IsNondegenerateZeroSumPartition`: partition of a subset `J` into pairwise disjoint
  nonempty nondegenerate homogeneous blocks.
* `TauCeti.exists_isNondegenerateZeroSumPartition`,
  `TauCeti.exists_isNondegenerateZeroSumPartition_and_compl`: decomposition of vanishing subsums
  and general inhomogeneous solutions over semirings.
* `TauCeti.infinite_solutions_of_not_isNondegenerateSolution`: infinite unit subgroups produce
  infinitely many solutions whenever one degenerate solution exists.
* `TauCeti.HasFiniteNondegenerateSolutions`,
  `TauCeti.HasFiniteNondegenerateHomogeneousRatios`: arity-indexed finiteness predicates on
  `Γ : Subgroup Fˣ`.
* `TauCeti.hasFiniteNondegenerateSolutions_iff_hasFiniteNondegenerateHomogeneousRatios_succ`,
  `TauCeti.HasFiniteNondegenerateSolutions.finite_crossRatio_of_eq_mul`: arity equivalence and
  merging cross-ratio finiteness.
* `RatFunc.frobeniusUnitSubgroup`, `RatFunc.frobeniusSolutionPair`,
  `RatFunc.isNondegenerateSolution_frobeniusSolutionPair`,
  `RatFunc.injective_frobeniusSolutionPair`,
  `RatFunc.not_hasFiniteNondegenerateSolutions_frobeniusUnitSubgroup`: characteristic-`p`
  Frobenius family in `⟨X, 1 - X⟩ ⊆ (RatFunc k)ˣ`.
* `TauCeti.isNondegenerateZeroSumPartition_rat_fin4`,
  `TauCeti.not_isNondegenerateZeroSumPartition_rat_fin4_singleton_univ`,
  `TauCeti.hasFiniteNondegenerateSolutions_bot_rat_two`,
  `TauCeti.not_hasFiniteNondegenerateSolutions_ratFunc_zmod2`,
  `TauCeti.hasFiniteNondegenerateHomogeneousRatios_bot_rat_three`,
  `TauCeti.not_hasFiniteNondegenerateHomogeneousRatios_ratFunc_zmod2`: concrete positive and
  negative witnesses over `ℚ` and `RatFunc (ZMod 2)`.
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### Reindexing equivalences and scalar coefficient invariance -/

section EquivAndScaling

variable {R ι κ : Type*} [Fintype ι] [Fintype κ]

section Semiring

variable [Semiring R]

/-- Reindexing the unknowns and coefficients along a bijection `e : ι ≃ κ` preserves
nondegeneracy of an inhomogeneous solution. -/
@[simp]
theorem isNondegenerateSolution_comp_equiv_iff (e : ι ≃ κ) {α x : κ → R} :
    IsNondegenerateSolution (α ∘ e) (x ∘ e) ↔ IsNondegenerateSolution α x := by
  rw [isNondegenerateSolution_iff, isNondegenerateSolution_iff]
  have htot : ∑ i, (α ∘ e) i * (x ∘ e) i = ∑ j, α j * x j :=
    e.sum_comp fun j ↦ α j * x j
  refine ⟨fun ⟨hsum, hsub⟩ ↦ ⟨htot ▸ hsum, fun J hJ ↦ ?_⟩,
    fun ⟨hsum, hsub⟩ ↦ ⟨htot.symm ▸ hsum, fun I hI ↦ ?_⟩⟩
  · simpa [sum_map] using hsub (J.map e.symm.toEmbedding) hJ.map
  · simpa [sum_map] using hsub (I.map e.toEmbedding) hI.map

/-- Reindexing the unknowns and coefficients along a bijection `e : ι ≃ κ` preserves
nondegeneracy of a homogeneous solution. -/
@[simp]
theorem isNondegenerateHomogeneousSolution_comp_equiv_iff (e : ι ≃ κ) {α x : κ → R} :
    IsNondegenerateHomogeneousSolution (α ∘ e) (x ∘ e) ↔
      IsNondegenerateHomogeneousSolution α x := by
  rw [isNondegenerateHomogeneousSolution_iff, isNondegenerateHomogeneousSolution_iff]
  have htot : ∑ i, (α ∘ e) i * (x ∘ e) i = ∑ j, α j * x j :=
    e.sum_comp fun j ↦ α j * x j
  refine ⟨fun ⟨hsum, hsub⟩ ↦ ⟨htot ▸ hsum, fun J hJ hJu ↦ ?_⟩,
    fun ⟨hsum, hsub⟩ ↦ ⟨htot.symm ▸ hsum, fun I hI hIu ↦ ?_⟩⟩
  · have hmu : J.map e.symm.toEmbedding ≠ univ := fun hu ↦
      hJu <| eq_univ_of_forall fun k ↦ by
        have hk : e.symm k ∈ J.map e.symm.toEmbedding := hu ▸ mem_univ _
        simpa using hk
    simpa [sum_map] using hsub (J.map e.symm.toEmbedding) hJ.map hmu
  · have hmu : I.map e.toEmbedding ≠ univ := fun hu ↦
      hIu <| eq_univ_of_forall fun i ↦ by
        have hi : e i ∈ I.map e.toEmbedding := hu ▸ mem_univ _
        simpa using hi
    simpa [sum_map] using hsub (I.map e.toEmbedding) hI.map hmu

/-- Forward transport of `TauCeti.IsNondegenerateHomogeneousSolution` along an equivalence
`e : ι ≃ κ`. -/
theorem IsNondegenerateHomogeneousSolution.comp_equiv {α x : κ → R}
    (h : IsNondegenerateHomogeneousSolution α x) (e : ι ≃ κ) :
    IsNondegenerateHomogeneousSolution (α ∘ e) (x ∘ e) :=
  (isNondegenerateHomogeneousSolution_comp_equiv_iff e).mpr h

end Semiring

section CommSemiring

variable [CommSemiring R] [NoZeroDivisors R]

/-- Scaling the coefficient tuple `α` by a nonzero scalar `c` preserves nondegeneracy of a
homogeneous solution. -/
@[simp]
theorem isNondegenerateHomogeneousSolution_smul_left_iff {α x : ι → R} {c : R} (hc : c ≠ 0) :
    IsNondegenerateHomogeneousSolution (c • α) x ↔
      IsNondegenerateHomogeneousSolution α x := by
  have hsum : ∀ I : Finset ι, ∑ i ∈ I, (c • α) i * x i = c * ∑ i ∈ I, α i * x i := fun I ↦ by
    simp [mul_sum, mul_assoc]
  simp only [isNondegenerateHomogeneousSolution_iff, hsum, mul_eq_zero, hc, false_or, ne_eq]

/-- Forward nonzero scalar rescaling on coefficients for a nondegenerate homogeneous solution. -/
theorem IsNondegenerateHomogeneousSolution.smul_left {α x : ι → R}
    (h : IsNondegenerateHomogeneousSolution α x) {c : R} (hc : c ≠ 0) :
    IsNondegenerateHomogeneousSolution (c • α) x :=
  (isNondegenerateHomogeneousSolution_smul_left_iff hc).mpr h

end CommSemiring

end EquivAndScaling

/-! ### Nondegenerate zero-sum partitions and minimal block decomposition -/

section SubsumPartition

variable {R ι : Type*} [Semiring R]

/-- A finite collection `P` of subsets of `ι` is a *nondegenerate zero-sum partition* of `J` for
`(α, x)` if every block `B ∈ P` is nonempty, the blocks in `P` are pairwise disjoint, their union
is `J`, and the restriction of `(α, x)` to each block `B ∈ P` is a nondegenerate homogeneous
solution. -/
def IsNondegenerateZeroSumPartition (α x : ι → R) (J : Finset ι)
    (P : Finset (Finset ι)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
    (P : Set (Finset ι)).PairwiseDisjoint id ∧
    (∀ i, i ∈ J ↔ ∃ B ∈ P, i ∈ B) ∧
    ∀ B ∈ P, IsNondegenerateHomogeneousSolution (fun i : B ↦ α i) (fun i : B ↦ x i)

/-- Explicit defining formula for `TauCeti.IsNondegenerateZeroSumPartition`. -/
theorem isNondegenerateZeroSumPartition_def (α x : ι → R) (J : Finset ι)
    (P : Finset (Finset ι)) :
    IsNondegenerateZeroSumPartition α x J P =
      ((∀ B ∈ P, B.Nonempty) ∧
        (P : Set (Finset ι)).PairwiseDisjoint id ∧
        (∀ i, i ∈ J ↔ ∃ B ∈ P, i ∈ B) ∧
        ∀ B ∈ P, IsNondegenerateHomogeneousSolution (fun i : B ↦ α i) (fun i : B ↦ x i)) :=
  rfl

/-- Characterization of `TauCeti.IsNondegenerateZeroSumPartition` by nonemptiness, pairwise
disjointness, union coverage, and blockwise homogeneous nondegeneracy. -/
@[simp, grind =]
theorem isNondegenerateZeroSumPartition_iff {α x : ι → R} {J : Finset ι}
    {P : Finset (Finset ι)} :
    IsNondegenerateZeroSumPartition α x J P ↔
      (∀ B ∈ P, B.Nonempty) ∧
        (P : Set (Finset ι)).PairwiseDisjoint id ∧
        (∀ i, i ∈ J ↔ ∃ B ∈ P, i ∈ B) ∧
        ∀ B ∈ P, IsNondegenerateHomogeneousSolution (fun i : B ↦ α i) (fun i : B ↦ x i) :=
  Iff.rfl

namespace IsNondegenerateZeroSumPartition

/-- Every block in a nondegenerate zero-sum partition is nonempty. -/
theorem nonempty_of_mem {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) {B : Finset ι} (hB : B ∈ P) :
    B.Nonempty :=
  hP.1 B hB

/-- Distinct blocks in a nondegenerate zero-sum partition are disjoint. -/
theorem pairwiseDisjoint {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) :
    (P : Set (Finset ι)).PairwiseDisjoint id :=
  hP.2.1

/-- An index belongs to `J` if and only if it belongs to some block of the partition `P`. -/
theorem mem_iff {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) (i : ι) :
    i ∈ J ↔ ∃ B ∈ P, i ∈ B :=
  hP.2.2.1 i

/-- Every block of a nondegenerate zero-sum partition of `J` is contained in `J`. -/
theorem subset_of_mem {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) {B : Finset ι} (hB : B ∈ P) :
    B ⊆ J :=
  fun i hi ↦ (hP.mem_iff i).mpr ⟨B, hB, hi⟩

/-- On every block of a nondegenerate zero-sum partition, `(α, x)` restricts to a nondegenerate
homogeneous solution. -/
theorem nondegenerate_of_mem {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) {B : Finset ι} (hB : B ∈ P) :
    IsNondegenerateHomogeneousSolution (fun i : B ↦ α i) (fun i : B ↦ x i) :=
  hP.2.2.2 B hB

/-- Every block of a nondegenerate zero-sum partition has vanishing subsum. -/
theorem sum_block_eq_zero {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) {B : Finset ι} (hB : B ∈ P) :
    ∑ i ∈ B, α i * x i = 0 := by
  have hsum := (hP.nondegenerate_of_mem hB).sum_eq_zero
  rwa [sum_coe_sort B fun i ↦ α i * x i] at hsum

/-- When equality on `ι` is decidable, the disjoint union `P.biUnion id` equals `J`. -/
theorem biUnion_eq [DecidableEq ι] {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) :
    P.biUnion id = J := by
  ext i
  simp [hP.mem_iff i]

/-- Every subset admitting a nondegenerate zero-sum partition has vanishing subsum. -/
theorem sum_eq_zero {α x : ι → R} {J : Finset ι} {P : Finset (Finset ι)}
    (hP : IsNondegenerateZeroSumPartition α x J P) :
    ∑ i ∈ J, α i * x i = 0 := by
  classical
  rw [← hP.biUnion_eq, sum_biUnion hP.pairwiseDisjoint]
  exact Finset.sum_eq_zero fun B hB ↦ hP.sum_block_eq_zero hB

/-- Disjoint union of two nondegenerate zero-sum partitions over disjoint index subsets. -/
theorem union [DecidableEq ι] {α x : ι → R} {J₁ J₂ : Finset ι} {P₁ P₂ : Finset (Finset ι)}
    (h₁ : IsNondegenerateZeroSumPartition α x J₁ P₁)
    (h₂ : IsNondegenerateZeroSumPartition α x J₂ P₂) (hd : Disjoint J₁ J₂) :
    IsNondegenerateZeroSumPartition α x (J₁ ∪ J₂) (P₁ ∪ P₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases mem_union.mp hB with hB₁ | hB₂
    · exact h₁.nonempty_of_mem hB₁
    · exact h₂.nonempty_of_mem hB₂
  · intro B₁ hB₁ B₂ hB₂ hne
    rcases mem_union.mp (mem_coe.mp hB₁) with h₁₁ | h₁₂ <;>
      rcases mem_union.mp (mem_coe.mp hB₂) with h₂₁ | h₂₂
    · exact h₁.pairwiseDisjoint h₁₁ h₂₁ hne
    · exact Disjoint.mono (h₁.subset_of_mem h₁₁) (h₂.subset_of_mem h₂₂) hd
    · exact (Disjoint.mono (h₁.subset_of_mem h₂₁) (h₂.subset_of_mem h₁₂) hd).symm
    · exact h₂.pairwiseDisjoint h₁₂ h₂₂ hne
  · intro i
    rw [mem_union, h₁.mem_iff i, h₂.mem_iff i]
    constructor
    · rintro (⟨B, hB, hi⟩ | ⟨B, hB, hi⟩)
      · exact ⟨B, mem_union_left _ hB, hi⟩
      · exact ⟨B, mem_union_right _ hB, hi⟩
    · rintro ⟨B, hB, hi⟩
      rcases mem_union.mp hB with hB₁ | hB₂
      · exact Or.inl ⟨B, hB₁, hi⟩
      · exact Or.inr ⟨B, hB₂, hi⟩
  · intro B hB
    rcases mem_union.mp hB with hB₁ | hB₂
    · exact h₁.nondegenerate_of_mem hB₁
    · exact h₂.nondegenerate_of_mem hB₂

end IsNondegenerateZeroSumPartition

/-- The empty collection is a nondegenerate zero-sum partition of `∅`. -/
theorem isNondegenerateZeroSumPartition_empty (α x : ι → R) :
    IsNondegenerateZeroSumPartition α x ∅ ∅ := by
  simp [IsNondegenerateZeroSumPartition]

/-- A nondegenerate zero-sum partition of `∅` is necessarily `∅`. -/
theorem isNondegenerateZeroSumPartition_empty_left_iff {α x : ι → R}
    {P : Finset (Finset ι)} :
    IsNondegenerateZeroSumPartition α x ∅ P ↔ P = ∅ := by
  refine ⟨fun hP ↦ eq_empty_iff_forall_notMem.mpr fun B hB ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hP.nonempty_of_mem hB
    exact notMem_empty i (hP.subset_of_mem hB hi)
  · rintro rfl
    exact isNondegenerateZeroSumPartition_empty α x

/-- Every subset `J` with vanishing subsum `∑ i ∈ J, α i * x i = 0` over an arbitrary semiring
admits a nondegenerate zero-sum partition into minimal nonempty zero-sum blocks. -/
theorem exists_isNondegenerateZeroSumPartition {α x : ι → R} {J : Finset ι}
    (hJ : ∑ i ∈ J, α i * x i = 0) :
    ∃ P : Finset (Finset ι), IsNondegenerateZeroSumPartition α x J P := by
  classical
  induction hn : J.card using Nat.strong_induction_on generalizing J with
  | _ n ih =>
    by_cases hJne : J.Nonempty
    · let S : Finset (Finset ι) :=
        J.powerset.filter fun B ↦ B.Nonempty ∧ ∑ i ∈ B, α i * x i = 0
      have hJS : J ∈ S := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hJne, hJ⟩
      obtain ⟨B, hBmin⟩ := S.exists_minimal ⟨J, hJS⟩
      have hBS : B ∈ S := hBmin.prop
      have hBsub : B ⊆ J := mem_powerset.mp (mem_filter.mp hBS).1
      have hBne : B.Nonempty := (mem_filter.mp hBS).2.1
      have hBsum : ∑ i ∈ B, α i * x i = 0 := (mem_filter.mp hBS).2.2
      have hBnondeg : IsNondegenerateHomogeneousSolution (fun i : B ↦ α i) (fun i : B ↦ x i) := by
        rw [isNondegenerateHomogeneousSolution_iff]
        refine ⟨by rwa [sum_coe_sort B fun i ↦ α i * x i], fun K hK hKu hKsum ↦ ?_⟩
        let K' : Finset ι := K.map (Function.Embedding.subtype _)
        have hK'sub : K' ⊆ B := fun i hi ↦ by
          obtain ⟨j, -, rfl⟩ := mem_map.mp hi
          exact j.property
        have hK'S : K' ∈ S := by
          refine mem_filter.mpr ⟨mem_powerset.mpr (hK'sub.trans hBsub), hK.map, ?_⟩
          simpa [K', sum_map] using hKsum
        have hBK' : B ⊆ K' := hBmin.le_of_le hK'S hK'sub
        refine hKu (eq_univ_of_forall fun j ↦ ?_)
        simpa [K'] using hBK' j.property
      have hsdiff_sum : ∑ i ∈ J \ B, α i * x i = 0 := by
        have hsplit : ∑ i ∈ B, α i * x i + ∑ i ∈ J \ B, α i * x i = ∑ i ∈ J, α i * x i := by
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hBsub]
        rwa [hBsum, hJ, zero_add] at hsplit
      have hcard_lt : (J \ B).card < n := hn ▸ card_lt_card (sdiff_ssubset hBsub hBne)
      obtain ⟨P', hP'⟩ := ih (J \ B).card hcard_lt hsdiff_sum rfl
      have hBsingle : IsNondegenerateZeroSumPartition α x B {B} := by
        refine ⟨by simp [hBne], by simp, fun i ↦ by simp, by simp [hBnondeg]⟩
      have hunion := hBsingle.union hP' disjoint_sdiff_self_right
      rw [union_sdiff_of_subset hBsub] at hunion
      exact ⟨{B} ∪ P', hunion⟩
    · rw [not_nonempty_iff_eq_empty.mp hJne]
      exact ⟨∅, isNondegenerateZeroSumPartition_empty α x⟩

/-- Every solution of `∑ i, α i * x i = 1` over a semiring admits a subset `J` partitioned into
minimal nondegenerate homogeneous blocks together with a nondegenerate inhomogeneous solution on
the complement `Jᶜ`. -/
theorem exists_isNondegenerateZeroSumPartition_and_compl [Fintype ι] [DecidableEq ι] {α x : ι → R}
    (h : ∑ i, α i * x i = 1) :
    ∃ (J : Finset ι) (P : Finset (Finset ι)),
      IsNondegenerateZeroSumPartition α x J P ∧
        IsNondegenerateSolution (fun i : ↥(Jᶜ) ↦ α i) (fun i ↦ x i) := by
  obtain ⟨J, hJ0, hJcompl⟩ := exists_sum_eq_zero_and_isNondegenerateSolution_compl h
  obtain ⟨P, hP⟩ := exists_isNondegenerateZeroSumPartition hJ0
  exact ⟨J, P, hP, hJcompl⟩

end SubsumPartition

/-! ### Infinite degenerate fibers -/

section InfiniteDegenerateFiber

/-- Over a commutative semiring `R`, if `Γ` is an infinite subgroup of `Rˣ` and `x : ι → Γ` is a
degenerate solution of `∑ i, α i * x i = 1`, then the full solution set in `ι → Γ` is infinite
because scaling a nonempty vanishing subsum by arbitrary elements of `Γ` embeds `Γ` into the
solution set. -/
theorem infinite_solutions_of_not_isNondegenerateSolution {R ι : Type*} [CommSemiring R]
    [Fintype ι] (Γ : Subgroup Rˣ) [Infinite Γ] {α : ι → R} {x : ι → Γ}
    (hsum : ∑ i, α i * ((x i : Rˣ) : R) = 1)
    (hdeg : ¬ IsNondegenerateSolution α (fun i ↦ ((x i : Rˣ) : R))) :
    {y : ι → Γ | ∑ i, α i * ((y i : Rˣ) : R) = 1}.Infinite := by
  classical
  rw [isNondegenerateSolution_iff] at hdeg
  push Not at hdeg
  obtain ⟨J, ⟨j₀, hj₀⟩, hJ0⟩ := hdeg hsum
  let f : Γ → ι → Γ := fun g i ↦ if i ∈ J then g * x i else x i
  have hf_mem : ∀ g : Γ, f g ∈ {y : ι → Γ | ∑ i, α i * ((y i : Rˣ) : R) = 1} := by
    intro g
    change ∑ i, α i * (((f g i : Γ) : Rˣ) : R) = 1
    rw [← sum_add_sum_compl J]
    have hleft :
        ∑ i ∈ J, α i * (((f g i : Γ) : Rˣ) : R) =
          ((g : Rˣ) : R) * ∑ i ∈ J, α i * ((x i : Rˣ) : R) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      simp [f, hi, Subgroup.coe_mul, Units.val_mul, mul_left_comm]
    have hright :
        ∑ i ∈ Jᶜ, α i * (((f g i : Γ) : Rˣ) : R) = ∑ i ∈ Jᶜ, α i * ((x i : Rˣ) : R) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hiJ : i ∉ J := mem_compl.mp hi
      simp [f, hiJ]
    rw [hleft, hJ0, mul_zero, zero_add, hright]
    have hsplit := sum_add_sum_compl J fun i ↦ α i * ((x i : Rˣ) : R)
    rw [hJ0, zero_add] at hsplit
    exact hsplit.trans hsum
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ hg
    have hval := congr_fun hg j₀
    simp only [f, hj₀, ↓reduceIte] at hval
    exact mul_right_cancel hval
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

end InfiniteDegenerateFiber

/-! ### Arity finiteness predicates, ratio equivalence, and merging cross-ratio finiteness -/

section ArityFiniteness

variable {F : Type*} [Field F]

/-- A subgroup `Γ` of `Fˣ` has *finite `m`-term nondegenerate solutions* if for every tuple
`α : Fin m → F` of nonzero coefficients, the set of `x : Fin m → Γ` forming a nondegenerate
solution of `∑ i, α i * x i = 1` is finite. -/
def HasFiniteNondegenerateSolutions (Γ : Subgroup Fˣ) (m : ℕ) : Prop :=
  ∀ α : Fin m → F, (∀ i, α i ≠ 0) →
    {x : Fin m → Γ | IsNondegenerateSolution α (fun i ↦ ((x i : Fˣ) : F))}.Finite

/-- Explicit defining formula for `TauCeti.HasFiniteNondegenerateSolutions`. -/
theorem hasFiniteNondegenerateSolutions_def (Γ : Subgroup Fˣ) (m : ℕ) :
    HasFiniteNondegenerateSolutions Γ m =
      (∀ α : Fin m → F, (∀ i, α i ≠ 0) →
        {x : Fin m → Γ | IsNondegenerateSolution α (fun i ↦ ((x i : Fˣ) : F))}.Finite) :=
  rfl

/-- Unfolding equivalence for `TauCeti.HasFiniteNondegenerateSolutions`. -/
@[simp, grind =]
theorem hasFiniteNondegenerateSolutions_iff {Γ : Subgroup Fˣ} {m : ℕ} :
    HasFiniteNondegenerateSolutions Γ m ↔
      ∀ α : Fin m → F, (∀ i, α i ≠ 0) →
        {x : Fin m → Γ | IsNondegenerateSolution α (fun i ↦ ((x i : Fˣ) : F))}.Finite :=
  Iff.rfl

/-- A subgroup `Γ` of `Fˣ` has *finite `m`-term nondegenerate homogeneous ratios* if for every
tuple `α : Fin m → F` of nonzero coefficients and all indices `p, q : Fin m`, the set of ratios
`(x p : F) / (x q : F)` realized by nondegenerate homogeneous solutions `x : Fin m → Γ` is
finite. -/
def HasFiniteNondegenerateHomogeneousRatios (Γ : Subgroup Fˣ) (m : ℕ) : Prop :=
  ∀ α : Fin m → F, (∀ i, α i ≠ 0) → ∀ p q : Fin m,
    {r : F | ∃ x : Fin m → Γ,
      IsNondegenerateHomogeneousSolution α (fun i ↦ ((x i : Fˣ) : F)) ∧
        r = ((x p : Fˣ) : F) / ((x q : Fˣ) : F)}.Finite

/-- Explicit defining formula for `TauCeti.HasFiniteNondegenerateHomogeneousRatios`. -/
theorem hasFiniteNondegenerateHomogeneousRatios_def (Γ : Subgroup Fˣ) (m : ℕ) :
    HasFiniteNondegenerateHomogeneousRatios Γ m =
      (∀ α : Fin m → F, (∀ i, α i ≠ 0) → ∀ p q : Fin m,
        {r : F | ∃ x : Fin m → Γ,
          IsNondegenerateHomogeneousSolution α (fun i ↦ ((x i : Fˣ) : F)) ∧
            r = ((x p : Fˣ) : F) / ((x q : Fˣ) : F)}.Finite) :=
  rfl

/-- Unfolding equivalence for `TauCeti.HasFiniteNondegenerateHomogeneousRatios`. -/
@[simp, grind =]
theorem hasFiniteNondegenerateHomogeneousRatios_iff {Γ : Subgroup Fˣ} {m : ℕ} :
    HasFiniteNondegenerateHomogeneousRatios Γ m ↔
      ∀ α : Fin m → F, (∀ i, α i ≠ 0) → ∀ p q : Fin m,
        {r : F | ∃ x : Fin m → Γ,
          IsNondegenerateHomogeneousSolution α (fun i ↦ ((x i : Fˣ) : F)) ∧
            r = ((x p : Fˣ) : F) / ((x q : Fˣ) : F)}.Finite :=
  Iff.rfl

/-- Transport of finite nondegenerate solutions to an arbitrary finite index type `ι` of
cardinality `m`. -/
theorem HasFiniteNondegenerateSolutions.finite_of_card_eq {Γ : Subgroup Fˣ} {m : ℕ}
    (hΓ : HasFiniteNondegenerateSolutions Γ m) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = m) {α : ι → F} (hα : ∀ i, α i ≠ 0) :
    {x : ι → Γ | IsNondegenerateSolution α (fun i ↦ ((x i : Fˣ) : F))}.Finite := by
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  have hfin := hΓ (α ∘ e) (fun i ↦ hα (e i))
  refine (hfin.image fun y : Fin m → Γ ↦ y ∘ e.symm).subset ?_
  intro x hx
  refine ⟨x ∘ e, ?_, ?_⟩
  · change IsNondegenerateSolution (α ∘ e) ((fun i ↦ ((x i : Fˣ) : F)) ∘ e)
    exact (isNondegenerateSolution_comp_equiv_iff e).mpr hx
  · ext i
    simp

/-- Equivalence between `HasFiniteNondegenerateSolutions Γ m` and finiteness on any fixed finite
index type `ι` of cardinality `m`. -/
theorem hasFiniteNondegenerateSolutions_iff_of_card_eq {Γ : Subgroup Fˣ} {m : ℕ}
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = m) :
    HasFiniteNondegenerateSolutions Γ m ↔
      ∀ α : ι → F, (∀ i, α i ≠ 0) →
        {x : ι → Γ | IsNondegenerateSolution α (fun i ↦ ((x i : Fˣ) : F))}.Finite := by
  refine ⟨fun hΓ α hα ↦ hΓ.finite_of_card_eq hcard hα, fun hι α hα ↦ ?_⟩
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq hcard
  have hfin := hι (α ∘ e) (fun i ↦ hα (e i))
  refine (hfin.image fun y : ι → Γ ↦ y ∘ e.symm).subset ?_
  intro x hx
  refine ⟨x ∘ e, ?_, ?_⟩
  · change IsNondegenerateSolution (α ∘ e) ((fun i ↦ ((x i : Fˣ) : F)) ∘ e)
    exact (isNondegenerateSolution_comp_equiv_iff e).mpr hx
  · ext i
    simp

/-- Transport of finite nondegenerate homogeneous ratios to an arbitrary finite index type `ι` of
cardinality `m`. -/
theorem HasFiniteNondegenerateHomogeneousRatios.finite_of_card_eq {Γ : Subgroup Fˣ} {m : ℕ}
    (hΓ : HasFiniteNondegenerateHomogeneousRatios Γ m) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = m) {α : ι → F} (hα : ∀ i, α i ≠ 0) (p q : ι) :
    {r : F | ∃ x : ι → Γ,
      IsNondegenerateHomogeneousSolution α (fun i ↦ ((x i : Fˣ) : F)) ∧
        r = ((x p : Fˣ) : F) / ((x q : Fˣ) : F)}.Finite := by
  let e : Fin m ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  refine (hΓ (α ∘ e) (fun i ↦ hα (e i)) (e.symm p) (e.symm q)).subset ?_
  rintro r ⟨x, hx, rfl⟩
  refine ⟨x ∘ e, ?_, by simp⟩
  change IsNondegenerateHomogeneousSolution (α ∘ e) ((fun i ↦ ((x i : Fˣ) : F)) ∘ e)
  exact (isNondegenerateHomogeneousSolution_comp_equiv_iff e).mpr hx

/-- Equivalence between `HasFiniteNondegenerateHomogeneousRatios Γ m` and ratio finiteness on any
fixed finite index type `ι` of cardinality `m`. -/
theorem hasFiniteNondegenerateHomogeneousRatios_iff_of_card_eq {Γ : Subgroup Fˣ} {m : ℕ}
    {ι : Type*} [Fintype ι] (hcard : Fintype.card ι = m) :
    HasFiniteNondegenerateHomogeneousRatios Γ m ↔
      ∀ α : ι → F, (∀ i, α i ≠ 0) → ∀ p q : ι,
        {r : F | ∃ x : ι → Γ,
          IsNondegenerateHomogeneousSolution α (fun i ↦ ((x i : Fˣ) : F)) ∧
            r = ((x p : Fˣ) : F) / ((x q : Fˣ) : F)}.Finite := by
  refine ⟨fun hΓ α hα p q ↦ hΓ.finite_of_card_eq hcard hα p q, fun hι α hα p q ↦ ?_⟩
  let e : ι ≃ Fin m := Fintype.equivFinOfCardEq hcard
  refine (hι (α ∘ e) (fun i ↦ hα (e i)) (e.symm p) (e.symm q)).subset ?_
  rintro r ⟨x, hx, rfl⟩
  refine ⟨x ∘ e, ?_, by simp⟩
  change IsNondegenerateHomogeneousSolution (α ∘ e) ((fun i ↦ ((x i : Fˣ) : F)) ∘ e)
  exact (isNondegenerateHomogeneousSolution_comp_equiv_iff e).mpr hx

/-- Subgroup anti-monotonicity for `HasFiniteNondegenerateSolutions`. -/
theorem HasFiniteNondegenerateSolutions.mono {Γ₁ Γ₂ : Subgroup Fˣ} {m : ℕ} (h : Γ₁ ≤ Γ₂)
    (h₂ : HasFiniteNondegenerateSolutions Γ₂ m) :
    HasFiniteNondegenerateSolutions Γ₁ m := by
  intro α hα
  let incl : (Fin m → Γ₁) → (Fin m → Γ₂) := fun x i ↦ ⟨x i, h (x i).property⟩
  have hinj : Function.Injective incl := by
    intro x y hxy
    funext i
    have hi : ((incl x i : Γ₂) : Fˣ) = (incl y i : Γ₂) := congr_arg Subtype.val (congr_fun hxy i)
    exact Subtype.ext hi
  refine Set.Finite.of_finite_image (f := incl) ?_ hinj.injOn
  refine (h₂ α hα).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- Subgroup anti-monotonicity for `HasFiniteNondegenerateHomogeneousRatios`. -/
theorem HasFiniteNondegenerateHomogeneousRatios.mono {Γ₁ Γ₂ : Subgroup Fˣ} {m : ℕ}
    (h : Γ₁ ≤ Γ₂) (h₂ : HasFiniteNondegenerateHomogeneousRatios Γ₂ m) :
    HasFiniteNondegenerateHomogeneousRatios Γ₁ m := by
  intro α hα p q
  refine (h₂ α hα p q).subset ?_
  rintro r ⟨x, hx, rfl⟩
  exact ⟨fun i ↦ ⟨x i, h (x i).property⟩, hx, rfl⟩

/-- Unconditional `0`-term nondegenerate solution finiteness. -/
theorem hasFiniteNondegenerateSolutions_zero (Γ : Subgroup Fˣ) :
    HasFiniteNondegenerateSolutions Γ 0 :=
  fun _ _ ↦ Set.toFinite _

/-- Unconditional `1`-term nondegenerate solution finiteness: `α 0 * x 0 = 1` uniquely determines
`x 0 = (α 0)⁻¹`. -/
theorem hasFiniteNondegenerateSolutions_one (Γ : Subgroup Fˣ) :
    HasFiniteNondegenerateSolutions Γ 1 := by
  intro α hα
  refine Set.Subsingleton.finite fun x hx y hy ↦ ?_
  have hx1 : α 0 * ((x 0 : Fˣ) : F) = 1 := by simpa using hx.sum_eq_one
  have hy1 : α 0 * ((y 0 : Fˣ) : F) = 1 := by simpa using hy.sum_eq_one
  funext i
  fin_cases i
  exact Subtype.ext (Units.ext (mul_left_cancel₀ (hα 0) (hx1.trans hy1.symm)))

/-- Unconditional `0`-term nondegenerate homogeneous ratio finiteness. -/
theorem hasFiniteNondegenerateHomogeneousRatios_zero (Γ : Subgroup Fˣ) :
    HasFiniteNondegenerateHomogeneousRatios Γ 0 :=
  fun _ _ p ↦ p.elim0

/-- Unconditional `1`-term nondegenerate homogeneous ratio finiteness: the single ratio is always
`1` (and in fact no solution exists since `α 0 ≠ 0`). -/
theorem hasFiniteNondegenerateHomogeneousRatios_one (Γ : Subgroup Fˣ) :
    HasFiniteNondegenerateHomogeneousRatios Γ 1 := by
  intro α _ p q
  fin_cases p
  fin_cases q
  refine (Set.finite_singleton (1 : F)).subset ?_
  rintro r ⟨x, -, rfl⟩
  exact div_self (Units.ne_zero (x 0 : Fˣ))

/-- Every finite subgroup `Γ` has finite `m`-term nondegenerate solutions for all `m`. -/
theorem hasFiniteNondegenerateSolutions_of_finite (Γ : Subgroup Fˣ) [Finite Γ] (m : ℕ) :
    HasFiniteNondegenerateSolutions Γ m :=
  fun _ _ ↦ Set.toFinite _

/-- Every finite subgroup `Γ` has finite `m`-term nondegenerate homogeneous ratios for all `m`. -/
theorem hasFiniteNondegenerateHomogeneousRatios_of_finite (Γ : Subgroup Fˣ) [Finite Γ] (m : ℕ) :
    HasFiniteNondegenerateHomogeneousRatios Γ m := by
  intro α _ p q
  refine ((Set.finite_univ : (Set.univ : Set (Fin m → Γ)).Finite).image
    fun x : Fin m → Γ ↦ ((x p : Fˣ) : F) / ((x q : Fˣ) : F)).subset ?_
  rintro r ⟨x, -, rfl⟩
  exact ⟨x, Set.mem_univ x, rfl⟩

/-- **Arity equivalence between inhomogeneous solution finiteness and homogeneous ratio
finiteness**: a subgroup `Γ ⊆ Fˣ` has finite `m`-term nondegenerate solutions if and only if it
has finite `(m + 1)`-term nondegenerate homogeneous ratios. -/
theorem hasFiniteNondegenerateSolutions_iff_hasFiniteNondegenerateHomogeneousRatios_succ
    (Γ : Subgroup Fˣ) (m : ℕ) :
    HasFiniteNondegenerateSolutions Γ m ↔
      HasFiniteNondegenerateHomogeneousRatios Γ (m + 1) := by
  have hcard_opt : Fintype.card (Option (Fin m)) = m + 1 := by simp
  rw [hasFiniteNondegenerateHomogeneousRatios_iff_of_card_eq hcard_opt]
  constructor
  · intro hsol α hα p q
    by_cases hpq : p = q
    · subst hpq
      refine (Set.finite_singleton (1 : F)).subset ?_
      rintro r ⟨x, -, rfl⟩
      exact div_self (Units.ne_zero (x p : Fˣ))
    · classical
      let e : Option {j : Option (Fin m) // j ≠ q} ≃ Option (Fin m) :=
        { toFun := fun o ↦ o.elim q Subtype.val
          invFun := fun j ↦ if h : j = q then none else some ⟨j, h⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some j => simp [j.property]
          right_inv := fun j ↦ by
            by_cases hj : j = q <;> simp [hj] }
      have hcard_sub : Fintype.card {j : Option (Fin m) // j ≠ q} = m := by
        have h1 := Fintype.card_congr e
        rw [Fintype.card_option, hcard_opt] at h1
        exact Nat.succ.inj h1
      let β : Option {j : Option (Fin m) // j ≠ q} → F := (-(α q)⁻¹) • (α ∘ e)
      have hβ0 : ∀ j : {j : Option (Fin m) // j ≠ q}, (β ∘ some) j ≠ 0 := by
        intro j
        simp [β, hα (e (some j)), hα q]
      have hβnone : β none = -1 := by
        change -(α q)⁻¹ * α q = -1
        rw [neg_mul, inv_mul_cancel₀ (hα q)]
      have hfin_sub := hsol.finite_of_card_eq hcard_sub hβ0
      let p' : {j : Option (Fin m) // j ≠ q} := ⟨p, hpq⟩
      refine (hfin_sub.image fun z : {j : Option (Fin m) // j ≠ q} → Γ ↦
          ((z p' : Fˣ) : F)).subset ?_
      rintro r ⟨x, hx, rfl⟩
      let y : Option {j : Option (Fin m) // j ≠ q} → Γ := fun o ↦ (x q)⁻¹ * x (e o)
      have hy_hom :
          IsNondegenerateHomogeneousSolution β (fun o ↦ ((y o : Fˣ) : F)) := by
        have hx_e :
            IsNondegenerateHomogeneousSolution (α ∘ e)
              (fun o ↦ ((x (e o) : Fˣ) : F)) :=
          hx.comp_equiv e
        have hy_val :
            (fun o ↦ ((y o : Fˣ) : F)) =
              (((x q : Fˣ) : F)⁻¹) • fun o ↦ ((x (e o) : Fˣ) : F) := by
          ext o
          simp [y, Subgroup.coe_mul, Units.val_mul]
        rw [hy_val]
        exact (hx_e.smul (inv_ne_zero (Units.ne_zero (x q : Fˣ)))).smul_left
          (neg_ne_zero.mpr (inv_ne_zero (hα q)))
      have hy_none : ((y none : Fˣ) : F) = 1 := by
        simp [y, e]
      have hy_inhom :
          IsNondegenerateSolution (β ∘ some) ((fun o ↦ ((y o : Fˣ) : F)) ∘ some) :=
        (isNondegenerateHomogeneousSolution_option_iff hβnone hy_none).mp hy_hom
      refine ⟨y ∘ some, hy_inhom, ?_⟩
      simp [y, e, p', Subgroup.coe_mul, Units.val_mul, div_eq_inv_mul]
  · intro hrat α hα
    let α' : Option (Fin m) → F := fun o ↦ o.elim (-1) α
    have hα' : ∀ o, α' o ≠ 0 := by
      rintro (_ | i)
      · exact neg_ne_zero.mpr one_ne_zero
      · exact hα i
    have hfin_coord : ∀ i : Fin m,
        {c : Γ | ∃ x : Fin m → Γ,
          IsNondegenerateSolution α (fun j ↦ ((x j : Fˣ) : F)) ∧ x i = c}.Finite := by
      intro i
      have hrat_i := hrat α' hα' (some i) none
      have hinj : Function.Injective (fun c : Γ ↦ ((c : Fˣ) : F)) :=
        fun a b hab ↦ Subtype.ext (Units.ext hab)
      refine Set.Finite.of_finite_image (f := fun c : Γ ↦ ((c : Fˣ) : F)) ?_ hinj.injOn
      refine hrat_i.subset ?_
      rintro _ ⟨c, ⟨x, hx, rfl⟩, rfl⟩
      let x' : Option (Fin m) → Γ := fun o ↦ o.elim 1 x
      refine ⟨x', ?_, ?_⟩
      · refine (isNondegenerateHomogeneousSolution_option_iff (α := α')
            (x := fun o ↦ ((x' o : Fˣ) : F)) rfl ?_).mpr hx
        simp [x']
      · simp [x']
    refine (Set.Finite.pi' hfin_coord).subset ?_
    intro x hx i
    exact ⟨x, hx, rfl⟩

/-- **Unknown-merging cross-ratio finiteness**: if `Γ` has finite `m`-term nondegenerate solutions
with `1 ≤ m`, then on any `(m + 2)`-element index set `ι` with nonzero coefficients `α : ι → F`,
fixing a proportionality `(x p : F) = β * (x q : F)` between distinct coordinates `p ≠ q` confines
every remaining ratio `(x r : F) / (x s : F)` (`r ≠ p`, `s ≠ p`) of nondegenerate homogeneous
solutions `x : ι → Γ` to a finite set. -/
theorem HasFiniteNondegenerateSolutions.finite_crossRatio_of_eq_mul {Γ : Subgroup Fˣ} {m : ℕ}
    (hΓ : HasFiniteNondegenerateSolutions Γ m) (hm : 1 ≤ m) {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = m + 2) {α : ι → F} (hα : ∀ i, α i ≠ 0) {p q r s : ι}
    (hpq : p ≠ q) (hr : r ≠ p) (hs : s ≠ p) (β : F) :
    {w : F | ∃ x : ι → Γ,
      IsNondegenerateHomogeneousSolution α (fun i ↦ ((x i : Fˣ) : F)) ∧
        ((x p : Fˣ) : F) = β * ((x q : Fˣ) : F) ∧
        w = ((x r : Fˣ) : F) / ((x s : Fˣ) : F)}.Finite := by
  classical
  have hcard_sub : Fintype.card {i : ι // i ≠ p} = m + 1 := by
    have hc := Fintype.card_subtype_compl (fun i : ι ↦ i = p)
    rw [Fintype.card_subtype_eq p, hcard] at hc
    exact hc
  have hnt : Nontrivial {i : ι // i ≠ p} := by
    rw [← Fintype.one_lt_card_iff_nontrivial, hcard_sub]
    omega
  let α' : {i : ι // i ≠ p} → F := fun i ↦ Function.update α q (α q + α p * β) i
  by_cases hq0 : α q + α p * β = 0
  · refine Set.finite_empty.subset ?_
    rintro w ⟨x, hx, hxp, -⟩
    have hmerge :
        IsNondegenerateHomogeneousSolution α' (fun i : {i : ι // i ≠ p} ↦ ((x i : Fˣ) : F)) :=
      hx.merge hpq hxp
    have hterm := hmerge.ne_zero ⟨q, hpq.symm⟩
    simp [α', hq0] at hterm
  · have hα' : ∀ i : {i : ι // i ≠ p}, α' i ≠ 0 := by
      intro i
      by_cases hiq : (i : ι) = q
      · simp [α', hiq, hq0]
      · simp [α', Function.update_of_ne hiq, hα i]
    have hrat : HasFiniteNondegenerateHomogeneousRatios Γ (m + 1) :=
      (hasFiniteNondegenerateSolutions_iff_hasFiniteNondegenerateHomogeneousRatios_succ Γ m).mp hΓ
    refine (hrat.finite_of_card_eq hcard_sub hα' ⟨r, hr⟩ ⟨s, hs⟩).subset ?_
    rintro w ⟨x, hx, hxp, rfl⟩
    exact ⟨fun i ↦ x i, hx.merge hpq hxp, rfl⟩

end ArityFiniteness

end TauCeti

/-! ### Positive-characteristic Frobenius counterexample in `RatFunc k` -/

namespace RatFunc

section FrobeniusCounterexample

variable (k : Type*) [Field k]

/-- `1 - X` is a nonzero element of the univariate rational function field `RatFunc k`. -/
theorem one_sub_X_ne_zero : (1 - RatFunc.X : RatFunc k) ≠ 0 := by
  intro h
  have hsub : (RatFunc.X - RatFunc.C (1 : k) : RatFunc k) = -(1 - RatFunc.X) := by
    rw [map_one]
    ring
  exact TauCeti.RatFunc.X_sub_C_ne_zero (1 : k) (by rw [hsub, h, neg_zero])

/-- The `2`-generated subgroup `⟨X, 1 - X⟩` of `(RatFunc k)ˣ`. -/
noncomputable def frobeniusUnitSubgroup : Subgroup (RatFunc k)ˣ :=
  Subgroup.closure
    {Units.mk0 RatFunc.X RatFunc.X_ne_zero,
      Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k)}

/-- Explicit defining formula for `RatFunc.frobeniusUnitSubgroup`. -/
theorem frobeniusUnitSubgroup_def :
    frobeniusUnitSubgroup k =
      Subgroup.closure
        {Units.mk0 RatFunc.X RatFunc.X_ne_zero,
          Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k)} :=
  rfl

/-- The unit `X` belongs to `RatFunc.frobeniusUnitSubgroup k`. -/
@[simp]
theorem mk0_X_mem_frobeniusUnitSubgroup :
    Units.mk0 RatFunc.X RatFunc.X_ne_zero ∈ frobeniusUnitSubgroup k :=
  Subgroup.subset_closure (by simp)

/-- The unit `1 - X` belongs to `RatFunc.frobeniusUnitSubgroup k`. -/
@[simp]
theorem mk0_one_sub_X_mem_frobeniusUnitSubgroup :
    Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k) ∈ frobeniusUnitSubgroup k :=
  Subgroup.subset_closure (by simp)

/-- `RatFunc.frobeniusUnitSubgroup k` is finitely generated as a group. -/
instance instFGFrobeniusUnitSubgroup : Group.FG (frobeniusUnitSubgroup k) := by
  classical
  let s : Finset (RatFunc k)ˣ :=
    {Units.mk0 RatFunc.X RatFunc.X_ne_zero,
      Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k)}
  have hs : (s : Set (RatFunc k)ˣ) =
      {Units.mk0 RatFunc.X RatFunc.X_ne_zero,
        Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k)} := by
    simp [s]
  rw [frobeniusUnitSubgroup_def, ← hs]
  infer_instance

/-- The `r`-th Frobenius power pair `(X ^ (p ^ r), (1 - X) ^ (p ^ r))` inside
`RatFunc.frobeniusUnitSubgroup k × RatFunc.frobeniusUnitSubgroup k`. -/
noncomputable def frobeniusSolutionPair (p : ℕ) (r : ℕ) :
    frobeniusUnitSubgroup k × frobeniusUnitSubgroup k :=
  (⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, mk0_X_mem_frobeniusUnitSubgroup k⟩ ^ (p ^ r),
    ⟨Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k),
      mk0_one_sub_X_mem_frobeniusUnitSubgroup k⟩ ^ (p ^ r))

/-- Explicit defining formula for `RatFunc.frobeniusSolutionPair`. -/
theorem frobeniusSolutionPair_def (p r : ℕ) :
    frobeniusSolutionPair k p r =
      (⟨Units.mk0 RatFunc.X RatFunc.X_ne_zero, mk0_X_mem_frobeniusUnitSubgroup k⟩ ^ (p ^ r),
        ⟨Units.mk0 (1 - RatFunc.X) (one_sub_X_ne_zero k),
          mk0_one_sub_X_mem_frobeniusUnitSubgroup k⟩ ^ (p ^ r)) :=
  rfl

/-- First coordinate of `RatFunc.frobeniusSolutionPair` in `RatFunc k`. -/
@[simp, grind =]
theorem coe_fst_frobeniusSolutionPair (p r : ℕ) :
    (((frobeniusSolutionPair k p r).1 : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X ^ (p ^ r) := by
  simp [frobeniusSolutionPair]

/-- Second coordinate of `RatFunc.frobeniusSolutionPair` in `RatFunc k`. -/
@[simp, grind =]
theorem coe_snd_frobeniusSolutionPair (p r : ℕ) :
    (((frobeniusSolutionPair k p r).2 : (RatFunc k)ˣ) : RatFunc k) =
      (1 - RatFunc.X) ^ (p ^ r) := by
  simp [frobeniusSolutionPair]

variable {k}

/-- In prime characteristic `p`, every Frobenius pair `(X ^ (p ^ r), (1 - X) ^ (p ^ r))` is a
nondegenerate solution of `x + y = 1` in `RatFunc k`. -/
theorem isNondegenerateSolution_frobeniusSolutionPair {p : ℕ} [CharP k p] (hp : p.Prime)
    (r : ℕ) :
    TauCeti.IsNondegenerateSolution (R := RatFunc k) ![1, 1]
      ![(((frobeniusSolutionPair k p r).1 : (RatFunc k)ˣ) : RatFunc k),
        (((frobeniusSolutionPair k p r).2 : (RatFunc k)ˣ) : RatFunc k)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : CharP (RatFunc k) p := charP_of_injective_algebraMap (RatFunc.C_injective (K := k)) p
  rw [TauCeti.isNondegenerateSolution_fin_two_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
    coe_fst_frobeniusSolutionPair, coe_snd_frobeniusSolutionPair]
  refine ⟨?_, pow_ne_zero _ RatFunc.X_ne_zero, pow_ne_zero _ (one_sub_X_ne_zero k)⟩
  rw [← add_pow_char_pow, add_sub_cancel, one_pow]

/-- When `2 ≤ p` (in particular for prime `p`), the family `r ↦ frobeniusSolutionPair k p r` is
injective on `ℕ`. -/
theorem injective_frobeniusSolutionPair {p : ℕ} (hp : 2 ≤ p) :
    Function.Injective (frobeniusSolutionPair k p) := by
  intro r₁ r₂ h
  have hfst : (((frobeniusSolutionPair k p r₁).1 : (RatFunc k)ˣ) : RatFunc k) =
      (((frobeniusSolutionPair k p r₂).1 : (RatFunc k)ˣ) : RatFunc k) :=
    congr_arg (fun z ↦ ((z.1 : (RatFunc k)ˣ) : RatFunc k)) h
  simp only [coe_fst_frobeniusSolutionPair, ← RatFunc.algebraMap_X, ← map_pow] at hfst
  have hpoly : (Polynomial.X : Polynomial k) ^ (p ^ r₁) = Polynomial.X ^ (p ^ r₂) :=
    IsFractionRing.injective (Polynomial k) (RatFunc k) hfst
  have hdeg := congr_arg Polynomial.natDegree hpoly
  simp only [Polynomial.natDegree_X_pow] at hdeg
  exact Nat.pow_right_injective hp hdeg

/-- **Positive-characteristic Frobenius counterexample to two-term unit equation finiteness**:
over a field `k` of prime characteristic `p`, the finitely generated subgroup
`RatFunc.frobeniusUnitSubgroup k = ⟨X, 1 - X⟩ ⊆ (RatFunc k)ˣ` admits infinitely many nondegenerate
solutions of `x + y = 1`. -/
theorem not_hasFiniteNondegenerateSolutions_frobeniusUnitSubgroup {p : ℕ} [CharP k p]
    (hp : p.Prime) :
    ¬ TauCeti.HasFiniteNondegenerateSolutions (frobeniusUnitSubgroup k) 2 := by
  intro hfin
  let f : ℕ → Fin 2 → frobeniusUnitSubgroup k :=
    fun r ↦ ![(frobeniusSolutionPair k p r).1, (frobeniusSolutionPair k p r).2]
  have hf_mem : ∀ r : ℕ,
      f r ∈ {x : Fin 2 → frobeniusUnitSubgroup k |
        TauCeti.IsNondegenerateSolution ![1, 1] (fun i ↦ ((x i : (RatFunc k)ˣ) : RatFunc k))} := by
    intro r
    have hsol := isNondegenerateSolution_frobeniusSolutionPair (k := k) hp r
    have heq : (fun i : Fin 2 ↦ (((f r i : frobeniusUnitSubgroup k) : (RatFunc k)ˣ) : RatFunc k)) =
        ![(((frobeniusSolutionPair k p r).1 : (RatFunc k)ˣ) : RatFunc k),
          (((frobeniusSolutionPair k p r).2 : (RatFunc k)ˣ) : RatFunc k)] := by
      ext i
      fin_cases i <;> rfl
    change TauCeti.IsNondegenerateSolution ![1, 1]
      (fun i : Fin 2 ↦ (((f r i : frobeniusUnitSubgroup k) : (RatFunc k)ˣ) : RatFunc k))
    rwa [heq]
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    exact injective_frobeniusSolutionPair (k := k) hp.two_le
      (Prod.ext (congr_fun h 0) (congr_fun h 1))
  have hcoeff : ∀ i : Fin 2, (![1, 1] : Fin 2 → RatFunc k) i ≠ 0 := by
    intro i
    fin_cases i <;> exact one_ne_zero
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem (hfin ![1, 1] hcoeff)

end FrobeniusCounterexample

end RatFunc

/-! ### Non-vacuity and separation witnesses -/

namespace TauCeti

section Witnesses

/-- Non-vacuity witness for `TauCeti.IsNondegenerateZeroSumPartition` on `ℚ`: on `Fin 4`,
`1 * 2 + (-1) * 2 + 3 * 1 + (-3) * 1 = 0` partitions `univ` into the two minimal `2`-element blocks
`{0, 1}` and `{2, 3}`. -/
theorem isNondegenerateZeroSumPartition_rat_fin4 :
    IsNondegenerateZeroSumPartition (R := ℚ) ![1, -1, 3, -3] ![2, 2, 1, 1] univ
      {{0, 1}, {2, 3}} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl <;> exact insert_nonempty _ _
  · intro B₁ hB₁ B₂ hB₂ hne
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hB₁ hB₂
    rcases hB₁ with rfl | rfl <;> rcases hB₂ with rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · intro i
    fin_cases i <;> decide
  · intro B hB
    simp only [mem_insert, mem_singleton] at hB
    rcases hB with rfl | rfl
    · let e01 : Fin 2 ≃ ({0, 1} : Finset (Fin 4)) :=
        { toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩]
          invFun := fun x ↦ if x.val = 0 then 0 else 1
          left_inv := fun j ↦ by fin_cases j <;> decide
          right_inv := fun x ↦ by
            rcases x with ⟨x, hx⟩
            fin_cases x <;> simp at hx ⊢ }
      rw [← isNondegenerateHomogeneousSolution_comp_equiv_iff e01,
        isNondegenerateHomogeneousSolution_fin_two_iff]
      norm_num [e01]
    · let e23 : Fin 2 ≃ ({2, 3} : Finset (Fin 4)) :=
        { toFun := ![⟨2, by decide⟩, ⟨3, by decide⟩]
          invFun := fun x ↦ if x.val = 2 then 0 else 1
          left_inv := fun j ↦ by fin_cases j <;> decide
          right_inv := fun x ↦ by
            rcases x with ⟨x, hx⟩
            fin_cases x <;> simp at hx ⊢ }
      rw [← isNondegenerateHomogeneousSolution_comp_equiv_iff e23,
        isNondegenerateHomogeneousSolution_fin_two_iff]
      norm_num [e23]

/-- Non-tautology witness for `TauCeti.IsNondegenerateZeroSumPartition` on `ℚ`: the single
`4`-element block `{univ}` is *not* a nondegenerate zero-sum partition for
`1 * 2 + (-1) * 2 + 3 * 1 + (-3) * 1 = 0` because `{0, 1}` is a vanishing proper nonempty
subsum. -/
theorem not_isNondegenerateZeroSumPartition_rat_fin4_singleton_univ :
    ¬ IsNondegenerateZeroSumPartition (R := ℚ) ![1, -1, 3, -3] ![2, 2, 1, 1] univ {univ} := by
  intro hP
  have hhom := hP.nondegenerate_of_mem (mem_singleton_self univ)
  let I : Finset (univ : Finset (Fin 4)) := {⟨0, mem_univ 0⟩, ⟨1, mem_univ 1⟩}
  have hIne : I.Nonempty := insert_nonempty _ _
  have hIu : I ≠ univ := by
    intro hu
    have hmem : (⟨2, mem_univ 2⟩ : (univ : Finset (Fin 4))) ∈ I := hu ▸ mem_univ _
    simp [I] at hmem
  exact hhom.subsum_ne_zero hIne hIu (by simp [I])

/-- Non-vacuity witness for `TauCeti.HasFiniteNondegenerateSolutions` at arity `2` over `ℚ`:
the subgroup `⊥ = {1} ≤ ℚˣ` is finite and satisfies `HasFiniteNondegenerateSolutions ⊥ 2`. -/
theorem hasFiniteNondegenerateSolutions_bot_rat_two :
    HasFiniteNondegenerateSolutions (⊥ : Subgroup ℚˣ) 2 :=
  hasFiniteNondegenerateSolutions_of_finite (⊥ : Subgroup ℚˣ) 2

/-- Non-tautology witness for `TauCeti.HasFiniteNondegenerateSolutions` at arity `2` over
`RatFunc (ZMod 2)`: the `2`-generated subgroup `RatFunc.frobeniusUnitSubgroup (ZMod 2)` fails
`HasFiniteNondegenerateSolutions` at arity `2`. -/
theorem not_hasFiniteNondegenerateSolutions_ratFunc_zmod2 :
    ¬ HasFiniteNondegenerateSolutions (RatFunc.frobeniusUnitSubgroup (ZMod 2)) 2 :=
  RatFunc.not_hasFiniteNondegenerateSolutions_frobeniusUnitSubgroup Nat.prime_two

/-- Non-vacuity witness for `TauCeti.HasFiniteNondegenerateHomogeneousRatios` at arity `3` over `ℚ`:
the finite subgroup `⊥ = {1} ≤ ℚˣ` satisfies `HasFiniteNondegenerateHomogeneousRatios ⊥ 3`. -/
theorem hasFiniteNondegenerateHomogeneousRatios_bot_rat_three :
    HasFiniteNondegenerateHomogeneousRatios (⊥ : Subgroup ℚˣ) 3 :=
  hasFiniteNondegenerateHomogeneousRatios_of_finite (⊥ : Subgroup ℚˣ) 3

/-- Non-tautology witness for `TauCeti.HasFiniteNondegenerateHomogeneousRatios` at arity `3` over
`RatFunc (ZMod 2)`: `RatFunc.frobeniusUnitSubgroup (ZMod 2)` fails
`HasFiniteNondegenerateHomogeneousRatios` at arity `3` via the arity equivalence with `2`-term
inhomogeneous solutions. -/
theorem not_hasFiniteNondegenerateHomogeneousRatios_ratFunc_zmod2 :
    ¬ HasFiniteNondegenerateHomogeneousRatios (RatFunc.frobeniusUnitSubgroup (ZMod 2)) 3 :=
  fun h ↦ not_hasFiniteNondegenerateSolutions_ratFunc_zmod2
    ((hasFiniteNondegenerateSolutions_iff_hasFiniteNondegenerateHomogeneousRatios_succ
      (RatFunc.frobeniusUnitSubgroup (ZMod 2)) 2).mpr h)

end Witnesses

end TauCeti

end
