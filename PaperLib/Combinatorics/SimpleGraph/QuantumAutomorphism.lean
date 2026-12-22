/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Quantum Permutations and Quantum Automorphism Groups of Simple Graphs

Foundational Hilbert-space theory of quantum permutations of arbitrary sets (Voigt 2023) and
quantum automorphisms of simple graphs (Bichon 2003, Banica 2005, Voigt 2023):

1. **Quantum permutations (`QuantumSymmetry.IsQuantumPermutation`)**: magic-unitary families
   `u : X → X → (H →L[𝕜] H)` of orthogonal projections on a Hilbert space `H` whose rows and columns
   are pairwise orthogonal and sum to `1` in the strong operator topology
   (`PointwiseConvergenceCLM`), together with the pointwise `HasSum` characterization, finite-sum
   projection lemmas, block-sum and `2 × 2` magic unitary constructors, reindexing, classical
   permutation embeddings on `H`, and commutativity whenever `Fintype.card X ≤ 3`.
2. **Quantum graph automorphisms (`SimpleGraph.IsQuantumAutomorphism`)**: quantum permutations of
   the vertex set of `G : SimpleGraph V` satisfying `u x₁ y₁ * u x₂ y₂ = 0` whenever
   `¬ (G.Adj x₁ x₂ ↔ G.Adj y₁ y₂)`, including complement invariance (`Gᶜ`), graph-isomorphism
   transfer (`G ≃g G'`), complete-graph inclusion, and classical automorphism embedding.
3. **Quantum symmetry (`SimpleGraph.HasQuantumSymmetryOver`, `SimpleGraph.HasQuantumSymmetry`)**:
   existence of a quantum automorphism with noncommuting entries, proved impossible for graphs on
   at most `3` vertices (in particular `completeGraph (Fin 3)`) and witnessed on
   `completeGraph (Fin 4)` via an explicit noncommuting pair of rank-one projections on `ℂ²`.

## Main declarations

- `QuantumSymmetry.IsQuantumPermutation`, `QuantumSymmetry.isQuantumPermutation_def`,
  `QuantumSymmetry.isQuantumPermutation_iff_apply`,
  `QuantumSymmetry.IsQuantumPermutation.row_hasSum_apply`,
  `QuantumSymmetry.IsQuantumPermutation.col_hasSum_apply`,
  `QuantumSymmetry.IsQuantumPermutation.row_summable_apply`,
  `QuantumSymmetry.IsQuantumPermutation.col_summable_apply`,
  `QuantumSymmetry.IsQuantumPermutation.row_tsum_apply`,
  `QuantumSymmetry.IsQuantumPermutation.col_tsum_apply`,
  `QuantumSymmetry.IsQuantumPermutation.ortho_of_ne`,
  `QuantumSymmetry.IsQuantumPermutation.isStarProjection_sum_row`,
  `QuantumSymmetry.IsQuantumPermutation.isStarProjection_sum_col`,
  `QuantumSymmetry.IsQuantumPermutation.sum_row_univ_eq_one`,
  `QuantumSymmetry.IsQuantumPermutation.sum_col_univ_eq_one`,
  `QuantumSymmetry.IsQuantumPermutation.congr`,
  `QuantumSymmetry.IsQuantumPermutation.reindex`,
  `QuantumSymmetry.IsQuantumPermutation.twoByTwo`,
  `QuantumSymmetry.IsQuantumPermutation.isQuantumPermutation_twoByTwo`,
  `QuantumSymmetry.IsQuantumPermutation.blockSum`,
  `QuantumSymmetry.IsQuantumPermutation.isQuantumPermutation_blockSum`,
  `QuantumSymmetry.IsQuantumPermutation.classicalPerm`,
  `QuantumSymmetry.IsQuantumPermutation.isQuantumPermutation_classicalPerm`,
  `QuantumSymmetry.IsQuantumPermutation.commute_classicalPerm`,
  `QuantumSymmetry.isQuantumPermutation_commute_of_card_le_three`.
- `SimpleGraph.IsQuantumAutomorphism`, `SimpleGraph.isQuantumAutomorphism_def`,
  `SimpleGraph.IsQuantumAutomorphism.compl_iff`,
  `SimpleGraph.Iso.isQuantumAutomorphism_iff`,
  `QuantumSymmetry.IsQuantumPermutation.isQuantumAutomorphism_top`,
  `SimpleGraph.classicalAut`, `SimpleGraph.isQuantumAutomorphism_classicalAut`,
  `SimpleGraph.commute_classicalAut`.
- `SimpleGraph.HasQuantumSymmetryOver`, `SimpleGraph.hasQuantumSymmetryOver_def`,
  `SimpleGraph.HasQuantumSymmetry`, `SimpleGraph.hasQuantumSymmetry_def`,
  `SimpleGraph.hasQuantumSymmetryOver_compl_iff`, `SimpleGraph.hasQuantumSymmetry_compl_iff`,
  `SimpleGraph.Iso.hasQuantumSymmetryOver_iff`, `SimpleGraph.Iso.hasQuantumSymmetry_iff`,
  `SimpleGraph.not_hasQuantumSymmetryOver_of_card_le_three`,
  `SimpleGraph.not_hasQuantumSymmetry_of_card_le_three`,
  `SimpleGraph.not_hasQuantumSymmetry_completeGraph_fin_three`,
  `SimpleGraph.hasQuantumSymmetry_completeGraph_fin_four`.

## References

* Husam Ismaeel, *Rado's Graph has no Quantum Symmetry*, arXiv:2511.17536 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped InnerProductSpace

/-! ### 1. Quantum Permutations of Arbitrary Sets -/

namespace QuantumSymmetry

section QuantumPermutation

variable {𝕜 X H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A **quantum permutation** of a set `X` on a Hilbert space `H` is a matrix
`u : X → X → (H →L[𝕜] H)` of orthogonal projections whose rows and columns are pairwise
orthogonal and sum to the identity operator in the strong operator topology. -/
structure IsQuantumPermutation (u : X → X → (H →L[𝕜] H)) : Prop where
  /-- Every entry `u x y` is an orthogonal projection in `B(H)`. -/
  isStarProjection : ∀ x y, IsStarProjection (u x y)
  /-- Every row sums to `1` in the strong operator topology. -/
  row_hasSum : ∀ x, HasSum
    (fun y ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (u x y))
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H 1)
  /-- Every column sums to `1` in the strong operator topology. -/
  col_hasSum : ∀ y, HasSum
    (fun x ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (u x y))
    (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H 1)
  /-- Distinct entries in the same row are orthogonal. -/
  row_ortho : ∀ x {y₁ y₂}, y₁ ≠ y₂ → u x y₁ * u x y₂ = 0
  /-- Distinct entries in the same column are orthogonal. -/
  col_ortho : ∀ {x₁ x₂} y, x₁ ≠ x₂ → u x₁ y * u x₂ y = 0

/-- Definitional unfolding of `IsQuantumPermutation`. -/
theorem isQuantumPermutation_def (u : X → X → (H →L[𝕜] H)) :
    IsQuantumPermutation u ↔
      (∀ x y, IsStarProjection (u x y)) ∧
      (∀ x, HasSum
        (fun y ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (u x y))
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H 1)) ∧
      (∀ y, HasSum
        (fun x ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (u x y))
        (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H 1)) ∧
      (∀ x {y₁ y₂}, y₁ ≠ y₂ → u x y₁ * u x y₂ = 0) ∧
      (∀ {x₁ x₂} y, x₁ ≠ x₂ → u x₁ y * u x₂ y = 0) :=
  ⟨fun h ↦ ⟨h.isStarProjection, h.row_hasSum, h.col_hasSum, h.row_ortho, h.col_ortho⟩, fun ⟨h1, h2,
    h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

omit [CompleteSpace H] in
private lemma hasSum_toPointwiseCLM_iff {ι : Type*} (f : ι → H →L[𝕜] H) (g : H →L[𝕜] H) :
    HasSum (fun i ↦ ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (f i))
      (ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H g) ↔
      ∀ v : H, HasSum (fun i ↦ f i v) (g v) := by
  simp only [HasSum, PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  refine forall_congr' fun v ↦ Filter.tendsto_congr fun s ↦ ?_
  change (∑ i ∈ s, ContinuousLinearMap.toPointwiseConvergenceCLM 𝕜 (.id 𝕜) H H (f i)) v =
    ∑ i ∈ s, f i v
  rw [← map_sum]
  change (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v
  rw [sum_apply]

/-- Pointwise characterization of `IsQuantumPermutation`: row and column SOT sums equal `1`
if and only if `HasSum (fun y ↦ u x y v) v` and `HasSum (fun x ↦ u x y v) v` for every `v`. -/
theorem isQuantumPermutation_iff_apply (u : X → X → (H →L[𝕜] H)) :
    IsQuantumPermutation u ↔
      (∀ x y, IsStarProjection (u x y)) ∧
      (∀ x (v : H), HasSum (fun y ↦ u x y v) v) ∧
      (∀ y (v : H), HasSum (fun x ↦ u x y v) v) ∧
      (∀ x {y₁ y₂}, y₁ ≠ y₂ → u x y₁ * u x y₂ = 0) ∧
      (∀ {x₁ x₂} y, x₁ ≠ x₂ → u x₁ y * u x₂ y = 0) := by
  rw [isQuantumPermutation_def]
  simp only [hasSum_toPointwiseCLM_iff, one_apply_eq_self]

namespace IsQuantumPermutation

variable {u : X → X → (H →L[𝕜] H)}

/-- Each entry `u x y` is self-adjoint. -/
theorem isSelfAdjoint (hu : IsQuantumPermutation u) (x y : X) : IsSelfAdjoint (u x y) :=
  (hu.isStarProjection x y).isSelfAdjoint

/-- Each entry `u x y` is idempotent. -/
theorem isIdempotentElem (hu : IsQuantumPermutation u) (x y : X) : IsIdempotentElem (u x y) :=
  (hu.isStarProjection x y).isIdempotentElem

/-- Every row evaluates at `v : H` to an unconditionally summable family with sum `v`. -/
theorem row_hasSum_apply (hu : IsQuantumPermutation u) (x : X) (v : H) :
    HasSum (fun y ↦ u x y v) v :=
  (isQuantumPermutation_iff_apply u).mp hu |>.2.1 x v

/-- Every column evaluates at `v : H` to an unconditionally summable family with sum `v`. -/
theorem col_hasSum_apply (hu : IsQuantumPermutation u) (y : X) (v : H) :
    HasSum (fun x ↦ u x y v) v :=
  (isQuantumPermutation_iff_apply u).mp hu |>.2.2.1 y v

/-- Every row evaluates at `v : H` to an unconditionally summable family. -/
theorem row_summable_apply (hu : IsQuantumPermutation u) (x : X) (v : H) :
    Summable (fun y ↦ u x y v) :=
  (hu.row_hasSum_apply x v).summable

/-- Every column evaluates at `v : H` to an unconditionally summable family. -/
theorem col_summable_apply (hu : IsQuantumPermutation u) (y : X) (v : H) :
    Summable (fun x ↦ u x y v) :=
  (hu.col_hasSum_apply y v).summable

/-- The unconditional sum of a row evaluated at `v` equals `v`. -/
@[simp]
theorem row_tsum_apply (hu : IsQuantumPermutation u) (x : X) (v : H) :
    ∑' y, u x y v = v :=
  (hu.row_hasSum_apply x v).tsum_eq

/-- The unconditional sum of a column evaluated at `v` equals `v`. -/
@[simp]
theorem col_tsum_apply (hu : IsQuantumPermutation u) (y : X) (v : H) :
    ∑' x, u x y v = v :=
  (hu.col_hasSum_apply y v).tsum_eq

/-- Two distinct entries sharing a row or a column are orthogonal. -/
theorem ortho_of_ne (hu : IsQuantumPermutation u) {x y a b : X}
    (hne : (x, y) ≠ (a, b)) (hrc : x = a ∨ y = b) : u x y * u a b = 0 := by
  rcases hrc with rfl | rfl
  · exact hu.row_ortho x fun hy ↦ hne (by rw [hy])
  · exact hu.col_ortho y fun hx ↦ hne (by rw [hx])

/-- Any finite sum of entries from a single row is an orthogonal projection. -/
theorem isStarProjection_sum_row (hu : IsQuantumPermutation u) (x : X) (S : Finset X) :
    IsStarProjection (∑ y ∈ S, u x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsStarProjection.zero]
  | @insert y S hy ih =>
    rw [Finset.sum_insert hy]
    refine (hu.isStarProjection x y).add ih ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun z hz ↦ hu.row_ortho x fun h ↦ hy (h ▸ hz)

/-- Any finite sum of entries from a single column is an orthogonal projection. -/
theorem isStarProjection_sum_col (hu : IsQuantumPermutation u) (y : X) (S : Finset X) :
    IsStarProjection (∑ x ∈ S, u x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [IsStarProjection.zero]
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx]
    refine (hu.isStarProjection x y).add ih ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun z hz ↦ hu.col_ortho y fun h ↦ hx (h ▸ hz)

/-- Finite row sums over disjoint subsets multiply to `0`. -/
theorem sum_row_mul_sum_row_of_disjoint (hu : IsQuantumPermutation u) (x : X)
    {S T : Finset X} (hST : Disjoint S T) :
    (∑ y ∈ S, u x y) * (∑ y ∈ T, u x y) = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun z hz ↦
    hu.row_ortho x fun h ↦ Finset.disjoint_left.mp hST hy (h ▸ hz)

/-- Finite column sums over disjoint subsets multiply to `0`. -/
theorem sum_col_mul_sum_col_of_disjoint (hu : IsQuantumPermutation u) (y : X)
    {S T : Finset X} (hST : Disjoint S T) :
    (∑ x ∈ S, u x y) * (∑ x ∈ T, u x y) = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun z hz ↦
    hu.col_ortho y fun h ↦ Finset.disjoint_left.mp hST hx (h ▸ hz)

/-- On a finite set `X`, each row sums to `1` in `B(H)`. -/
theorem sum_row_univ_eq_one [Fintype X] (hu : IsQuantumPermutation u) (x : X) :
    ∑ y : X, u x y = 1 := by
  ext v
  rw [sum_apply, one_apply_eq_self]
  exact ((hu.row_hasSum_apply x v).unique (hasSum_fintype _)).symm

/-- On a finite set `X`, each column sums to `1` in `B(H)`. -/
theorem sum_col_univ_eq_one [Fintype X] (hu : IsQuantumPermutation u) (y : X) :
    ∑ x : X, u x y = 1 := by
  ext v
  rw [sum_apply, one_apply_eq_self]
  exact ((hu.col_hasSum_apply y v).unique (hasSum_fintype _)).symm

/-- Entrywise equality preserves `IsQuantumPermutation`. -/
theorem congr {v : X → X → (H →L[𝕜] H)} (hu : IsQuantumPermutation u)
    (h : ∀ x y, u x y = v x y) : IsQuantumPermutation v := by
  obtain rfl : u = v := funext fun x ↦ funext (h x)
  exact hu

/-- Reindexing rows and columns of a quantum permutation by an equivalence yields a quantum
permutation. -/
theorem reindex {Y : Type*} (hu : IsQuantumPermutation u) (e : Y ≃ X) :
    IsQuantumPermutation (fun y₁ y₂ ↦ u (e y₁) (e y₂)) := by
  refine (isQuantumPermutation_iff_apply _).mpr ⟨fun y₁ y₂ ↦ hu.isStarProjection _ _,
    fun y₁ v ↦ ?_, fun y₂ v ↦ ?_, fun y₁ {y₂ y₃} hne ↦ hu.row_ortho _ (e.injective.ne hne),
    fun {y₁ y₂} y₃ hne ↦ hu.col_ortho _ (e.injective.ne hne)⟩
  · exact e.hasSum_iff.mpr (hu.row_hasSum_apply (e y₁) v)
  · exact e.hasSum_iff.mpr (hu.col_hasSum_apply (e y₂) v)

section BlockConstructions

/-- The `2 × 2` magic-unitary matrix built from an orthogonal projection `p` and `1 - p`. -/
def twoByTwo (p : H →L[𝕜] H) : Fin 2 → Fin 2 → (H →L[𝕜] H) :=
  fun i j ↦ if i = j then p else 1 - p

omit [CompleteSpace H] in
/-- Evaluation lemma for `IsQuantumPermutation.twoByTwo`. -/
@[simp]
theorem twoByTwo_apply (p : H →L[𝕜] H) (i j : Fin 2) :
    twoByTwo p i j = if i = j then p else 1 - p := by
  simp [twoByTwo]

/-- For any orthogonal projection `p`, `twoByTwo p` is a quantum permutation of `Fin 2`. -/
theorem isQuantumPermutation_twoByTwo {p : H →L[𝕜] H} (hp : IsStarProjection p) :
    IsQuantumPermutation (twoByTwo p) := by
  refine (isQuantumPermutation_iff_apply _).mpr ⟨fun i j ↦ ?_, fun i v ↦ ?_, fun j v ↦ ?_,
    fun i {j₁ j₂} hne ↦ ?_, fun {i₁ i₂} j hne ↦ ?_⟩
  · simp only [twoByTwo_apply]
    split_ifs
    · exact hp
    · exact hp.one_sub
  · convert hasSum_fintype (fun j : Fin 2 ↦ twoByTwo p i j v) using 1
    fin_cases i <;> simp [Fin.sum_univ_two, twoByTwo_apply]
  · convert hasSum_fintype (fun i : Fin 2 ↦ twoByTwo p i j v) using 1
    fin_cases j <;> simp [Fin.sum_univ_two, twoByTwo_apply]
  · simp only [twoByTwo_apply]
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all <;>
      simp [mul_sub, sub_mul, hp.isIdempotentElem.eq]
  · simp only [twoByTwo_apply]
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp_all <;>
      simp [mul_sub, sub_mul, hp.isIdempotentElem.eq]

/-- Block-diagonal direct sum of two operator matrices on `X` and `Y`. -/
def blockSum {Y : Type*} (u₁ : X → X → (H →L[𝕜] H)) (u₂ : Y → Y → (H →L[𝕜] H)) :
    X ⊕ Y → X ⊕ Y → (H →L[𝕜] H) :=
  Sum.elim (fun x₁ ↦ Sum.elim (u₁ x₁) (fun _ ↦ 0)) (fun y₁ ↦ Sum.elim (fun _ ↦ 0) (u₂ y₁))

omit [CompleteSpace H] in
/-- Evaluation of `blockSum` on left-left indices. -/
@[simp]
theorem blockSum_inl_inl {Y : Type*} (u₁ : X → X → (H →L[𝕜] H)) (u₂ : Y → Y → (H →L[𝕜] H))
    (x₁ x₂ : X) : blockSum u₁ u₂ (.inl x₁) (.inl x₂) = u₁ x₁ x₂ := by
  simp [blockSum]

omit [CompleteSpace H] in
/-- Evaluation of `blockSum` on right-right indices. -/
@[simp]
theorem blockSum_inr_inr {Y : Type*} (u₁ : X → X → (H →L[𝕜] H)) (u₂ : Y → Y → (H →L[𝕜] H))
    (y₁ y₂ : Y) : blockSum u₁ u₂ (.inr y₁) (.inr y₂) = u₂ y₁ y₂ := by
  simp [blockSum]

omit [CompleteSpace H] in
/-- Evaluation of `blockSum` on left-right indices. -/
@[simp]
theorem blockSum_inl_inr {Y : Type*} (u₁ : X → X → (H →L[𝕜] H)) (u₂ : Y → Y → (H →L[𝕜] H))
    (x : X) (y : Y) : blockSum u₁ u₂ (.inl x) (.inr y) = 0 := by
  simp [blockSum]

omit [CompleteSpace H] in
/-- Evaluation of `blockSum` on right-left indices. -/
@[simp]
theorem blockSum_inr_inl {Y : Type*} (u₁ : X → X → (H →L[𝕜] H)) (u₂ : Y → Y → (H →L[𝕜] H))
    (y : Y) (x : X) : blockSum u₁ u₂ (.inr y) (.inl x) = 0 := by
  simp [blockSum]

/-- Direct sum of two quantum permutations is a quantum permutation of `X ⊕ Y`. -/
theorem isQuantumPermutation_blockSum {Y : Type*} {u₁ : X → X → (H →L[𝕜] H)}
    {u₂ : Y → Y → (H →L[𝕜] H)} (hu₁ : IsQuantumPermutation u₁) (hu₂ : IsQuantumPermutation u₂) :
    IsQuantumPermutation (blockSum u₁ u₂) := by
  refine (isQuantumPermutation_iff_apply _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (x₁ | y₁) (x₂ | y₂)
    · exact hu₁.isStarProjection x₁ x₂
    · exact IsStarProjection.zero (H →L[𝕜] H)
    · exact IsStarProjection.zero (H →L[𝕜] H)
    · exact hu₂.isStarProjection y₁ y₂
  · rintro (x | y) v
    · exact (Sum.inl_injective.hasSum_iff (by rintro (_ | _) h <;> simp_all)).mp
        (hu₁.row_hasSum_apply x v)
    · exact (Sum.inr_injective.hasSum_iff (by rintro (_ | _) h <;> simp_all)).mp
        (hu₂.row_hasSum_apply y v)
  · rintro (x | y) v
    · exact (Sum.inl_injective.hasSum_iff (by rintro (_ | _) h <;> simp_all)).mp
        (hu₁.col_hasSum_apply x v)
    · exact (Sum.inr_injective.hasSum_iff (by rintro (_ | _) h <;> simp_all)).mp
        (hu₂.col_hasSum_apply y v)
  · rintro (x | y) (a | b) (c | d) hne <;>
      simp only [blockSum_inl_inl, blockSum_inl_inr, blockSum_inr_inl, blockSum_inr_inr,
        mul_zero, zero_mul]
    · exact hu₁.row_ortho x (fun h ↦ hne (congrArg Sum.inl h))
    · exact hu₂.row_ortho y (fun h ↦ hne (congrArg Sum.inr h))
  · rintro (a | b) (c | d) (x | y) hne <;>
      simp only [blockSum_inl_inl, blockSum_inl_inr, blockSum_inr_inl, blockSum_inr_inr,
        mul_zero, zero_mul]
    · exact hu₁.col_ortho x (fun h ↦ hne (congrArg Sum.inl h))
    · exact hu₂.col_ortho y (fun h ↦ hne (congrArg Sum.inr h))

end BlockConstructions

section ClassicalPerm

variable (𝕜 H)

/-- Classical permutation matrix attached to `σ : Equiv.Perm X` acting on a Hilbert space `H`. -/
noncomputable def classicalPerm (σ : Equiv.Perm X) : X → X → (H →L[𝕜] H) :=
  fun x y ↦ by classical exact if σ x = y then 1 else 0

variable {𝕜 H}

omit [CompleteSpace H] in
/-- Evaluation lemma for `classicalPerm`. -/
@[simp]
theorem classicalPerm_apply (σ : Equiv.Perm X) [DecidableEq X] (x y : X) :
    classicalPerm 𝕜 H σ x y = if σ x = y then 1 else 0 := by
  classical
  simp [classicalPerm]

/-- Every classical permutation matrix is a quantum permutation. -/
theorem isQuantumPermutation_classicalPerm (σ : Equiv.Perm X) :
    IsQuantumPermutation (classicalPerm 𝕜 H σ) := by
  classical
  refine (isQuantumPermutation_iff_apply _).mpr ⟨fun x y ↦ ?_, fun x v ↦ ?_, fun y v ↦ ?_,
    fun x {y₁ y₂} hne ↦ ?_, fun {x₁ x₂} y hne ↦ ?_⟩
  · simp only [classicalPerm_apply]
    split_ifs
    · exact IsStarProjection.one (H →L[𝕜] H)
    · exact IsStarProjection.zero (H →L[𝕜] H)
  · convert hasSum_ite_eq (σ x) v using 1
    ext y
    simp only [classicalPerm_apply]
    split_ifs with h1 h2 <;> simp_all [eq_comm]
  · convert hasSum_ite_eq (σ.symm y) v using 1
    ext x
    simp only [classicalPerm_apply]
    by_cases h : σ x = y
    · have hx : x = σ.symm y := by rw [← h, σ.symm_apply_apply]
      simp [hx]
    · have hx : x ≠ σ.symm y := fun h0 ↦ h (by rw [h0, σ.apply_symm_apply])
      simp [h, hx]
  · simp only [classicalPerm_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hne
    · simp
    · simp
    · simp
  · simp only [classicalPerm_apply]
    split_ifs with h1 h2
    · exact absurd (σ.injective (h1.trans h2.symm)) hne
    · simp
    · simp
    · simp

omit [CompleteSpace H] in
/-- Entries of a classical permutation matrix pairwise commute. -/
theorem commute_classicalPerm (σ : Equiv.Perm X) (x y s t : X) :
    Commute (classicalPerm 𝕜 H σ x y) (classicalPerm 𝕜 H σ s t) := by
  classical
  simp only [classicalPerm_apply]
  split_ifs <;> simp [Commute, SemiconjBy]

end ClassicalPerm

end IsQuantumPermutation

private lemma isStarProjection_norm_le {p : H →L[𝕜] H} (hp : IsStarProjection p) (v : H) :
    ‖p v‖ ≤ ‖v‖ := by
  have hsq : ‖p v‖ ^ 2 + ‖(1 - p) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hinner : ⟪p v, (1 - p) v⟫_𝕜 = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right p v ((1 - p) v),
        ← ContinuousLinearMap.star_eq_adjoint, hp.isSelfAdjoint.star_eq]
      change ⟪v, (p * (1 - p)) v⟫_𝕜 = 0
      rw [mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self, zero_apply, inner_zero_right]
    have hadd : p v + (1 - p) v = v := by simp
    simp only [sq]
    conv_rhs => rw [← hadd, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
  nlinarith [norm_nonneg (p v), norm_nonneg v, sq_nonneg ‖(1 - p) v‖]

private lemma isStarProjection_commute_of_mul_idempotent {p q : H →L[𝕜] H}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hidem : IsIdempotentElem (p * q)) :
    Commute p q := by
  have hqpq : q * (p * q) = p * q := by
    ext v
    set w := (p * q) v
    have hpw : p (q w) = w := by
      change ((p * q) * (p * q)) v = (p * q) v
      rw [hidem.eq]
    have hnorm : ‖w‖ ≤ ‖q w‖ := by
      calc
        ‖w‖ = ‖p (q w)‖ := by rw [hpw]
        _ ≤ ‖q w‖ := isStarProjection_norm_le hp (q w)
    have hpyth : ‖q w‖ ^ 2 + ‖(1 - q) w‖ ^ 2 = ‖w‖ ^ 2 := by
      have hinner : ⟪q w, (1 - q) w⟫_𝕜 = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right q w ((1 - q) w),
          ← ContinuousLinearMap.star_eq_adjoint, hq.isSelfAdjoint.star_eq]
        change ⟪w, (q * (1 - q)) w⟫_𝕜 = 0
        rw [mul_sub, mul_one, hq.isIdempotentElem.eq, sub_self, zero_apply, inner_zero_right]
      have hadd : q w + (1 - q) w = w := by simp
      simp only [sq]
      conv_rhs => rw [← hadd, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hinner]
    have hzero : ‖(1 - q) w‖ = 0 := by
      nlinarith [norm_nonneg w, norm_nonneg (q w), norm_nonneg ((1 - q) w)]
    have hsub : w - q w = 0 := by
      have h1 : (1 - q) w = w - q w := by simp
      rw [← h1]
      exact norm_eq_zero.mp hzero
    exact (sub_eq_zero.mp hsub).symm
  have hstar : star (q * (p * q)) = star (p * q) := congrArg star hqpq
  simp only [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at hstar
  rw [← mul_assoc] at hqpq
  rw [Commute, SemiconjBy, ← hqpq, hstar]

/-- Every quantum permutation of a set `X` with `Fintype.card X ≤ 3` has pairwise commuting
entries (so `S_n^+ = S_n` for `n ≤ 3`). -/
theorem isQuantumPermutation_commute_of_card_le_three [Fintype X]
    (hcard : Fintype.card X ≤ 3) {u : X → X → (H →L[𝕜] H)} (hu : IsQuantumPermutation u)
    (x y s t : X) : Commute (u x y) (u s t) := by
  by_cases hxs : x = s
  · subst hxs
    by_cases hyt : y = t
    · subst hyt
      exact Commute.refl _
    · rw [Commute, SemiconjBy, hu.row_ortho x hyt, hu.row_ortho x (Ne.symm hyt)]
  · by_cases hyt : y = t
    · subst hyt
      rw [Commute, SemiconjBy, hu.col_ortho y hxs, hu.col_ortho y (Ne.symm hxs)]
    · classical
      have h2 : 2 ≤ Fintype.card X := by
        simpa [Finset.card_pair hxs] using Finset.card_le_univ ({x, s} : Finset X)
      rcases Nat.lt_or_eq_of_le hcard with hlt | h3
      · have heq2 : Fintype.card X = 2 := by omega
        have hxs_univ : ({x, s} : Finset X) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_pair hxs, Finset.card_univ, heq2])
        have hyt_univ : ({y, t} : Finset X) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
            (by rw [Finset.card_pair hyt, Finset.card_univ, heq2])
        have hrow : u x y + u x t = 1 := by
          have := hu.sum_row_univ_eq_one x
          rwa [← hyt_univ, Finset.sum_pair hyt] at this
        have hcol : u x t + u s t = 1 := by
          have := hu.sum_col_univ_eq_one t
          rwa [← hxs_univ, Finset.sum_pair hxs] at this
        have huxy : u x y = u s t := by
          apply add_right_cancel (b := u x t)
          rw [hrow, add_comm, hcol]
        rw [huxy]
      · have hxs_sub : ({x, s} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
        have hcard_c : (Finset.univ \ ({x, s} : Finset X)).card = 1 := by
          rw [Finset.card_sdiff_of_subset hxs_sub, Finset.card_univ, h3, Finset.card_pair hxs]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard_c
        have hcs_mem : c ∈ (Finset.univ \ ({x, s} : Finset X)) := by rw [hc]; simp
        have hc_ne : c ∉ ({x, s} : Finset X) := (Finset.mem_sdiff.mp hcs_mem).2
        have hcx : c ≠ x := fun h ↦ hc_ne (by simp [h])
        have hcs : c ≠ s := fun h ↦ hc_ne (by simp [h])
        have hsum_row : ∀ (f : X → H →L[𝕜] H), ∑ a : X, f a = f x + f s + f c := fun f ↦ by
          have hunion : (Finset.univ : Finset X) = {x, s} ∪ {c} := by
            rw [← hc]
            exact (Finset.union_sdiff_of_subset hxs_sub).symm
          have hdisj : Disjoint ({x, s} : Finset X) {c} :=
            Finset.disjoint_singleton_right.mpr hc_ne
          change ∑ a ∈ Finset.univ, f a = f x + f s + f c
          rw [hunion, Finset.sum_union hdisj, Finset.sum_pair hxs, Finset.sum_singleton]
        have hyt_sub : ({y, t} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
        have hcard_r : (Finset.univ \ ({y, t} : Finset X)).card = 1 := by
          rw [Finset.card_sdiff_of_subset hyt_sub, Finset.card_univ, h3, Finset.card_pair hyt]
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard_r
        have hrt_mem : r ∈ (Finset.univ \ ({y, t} : Finset X)) := by rw [hr]; simp
        have hr_ne : r ∉ ({y, t} : Finset X) := (Finset.mem_sdiff.mp hrt_mem).2
        have hry : r ≠ y := fun h ↦ hr_ne (by simp [h])
        have hrt : r ≠ t := fun h ↦ hr_ne (by simp [h])
        have hsum_col : ∀ (f : X → H →L[𝕜] H), ∑ b : X, f b = f y + f t + f r := fun f ↦ by
          have hunion : (Finset.univ : Finset X) = {y, t} ∪ {r} := by
            rw [← hr]
            exact (Finset.union_sdiff_of_subset hyt_sub).symm
          have hdisj : Disjoint ({y, t} : Finset X) {r} :=
            Finset.disjoint_singleton_right.mpr hr_ne
          change ∑ b ∈ Finset.univ, f b = f y + f t + f r
          rw [hunion, Finset.sum_union hdisj, Finset.sum_pair hyt, Finset.sum_singleton]
        have hcy : u x y + u s y + u c y = 1 := by
          have := hu.sum_col_univ_eq_one y
          rwa [hsum_row] at this
        have hcr_row : u c y + u c t + u c r = 1 := by
          have := hu.sum_row_univ_eq_one c
          rwa [hsum_col] at this
        have hct_col : u x t + u s t + u c t = 1 := by
          have := hu.sum_col_univ_eq_one t
          rwa [hsum_row] at this
        have h1 : u x y * u s t + u c y * u s t = u s t := by
          have := congrArg (· * u s t) hcy
          simp only [add_mul, one_mul, hu.row_ortho s hyt] at this ⊢
          simpa using this
        have h2' : u c y * u s t + u c r * u s t = u s t := by
          have := congrArg (· * u s t) hcr_row
          simp only [add_mul, one_mul] at this
          have hct : u c t * u s t = 0 := hu.col_ortho t hcs
          simpa [hct] using this
        have hl : u x y * u s t = u c r * u s t := by
          apply add_right_cancel (b := u c y * u s t)
          rw [h1, add_comm (u c r * u s t), h2']
        have h3' : u x y * u s t + u x y * u c t = u x y := by
          have := congrArg (u x y * ·) hct_col
          simp only [mul_add, mul_one] at this
          have hxt : u x y * u x t = 0 := hu.row_ortho x hyt
          simpa [hxt] using this
        have h4' : u x y * u c t + u x y * u c r = u x y := by
          have := congrArg (u x y * ·) hcr_row
          simp only [mul_add, mul_one] at this
          have hxy_cy : u x y * u c y = 0 := hu.col_ortho y (Ne.symm hcx)
          simpa [hxy_cy] using this
        have hr_eq : u x y * u s t = u x y * u c r := by
          apply add_left_cancel (a := u x y * u c t)
          rw [add_comm (u x y * u c t) (u x y * u s t), h3', h4']
        have hidem : IsIdempotentElem (u x y * u s t) := by
          change (u x y * u s t) * (u x y * u s t) = u x y * u s t
          calc
            (u x y * u s t) * (u x y * u s t) = (u x y * u c r) * (u c r * u s t) := by
              rw [← hr_eq, ← hl]
            _ = u x y * ((u c r * u c r) * u s t) := by simp only [mul_assoc]
            _ = (u x y * u c r) * u s t := by
              rw [(hu.isStarProjection c r).isIdempotentElem.eq, mul_assoc]
            _ = (u x y * u s t) * u s t := by rw [← hr_eq]
            _ = u x y * (u s t * u s t) := by simp only [mul_assoc]
            _ = u x y * u s t := by rw [(hu.isStarProjection s t).isIdempotentElem.eq]
        exact isStarProjection_commute_of_mul_idempotent
          (hu.isStarProjection x y) (hu.isStarProjection s t) hidem

end QuantumPermutation

end QuantumSymmetry

/-! ### 2. Quantum Automorphisms and Quantum Symmetry of Simple Graphs -/

namespace SimpleGraph

open QuantumSymmetry

section QuantumAutomorphism

variable {𝕜 V H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- A **quantum automorphism** of a simple graph `G : SimpleGraph V` on a Hilbert space `H` is a
quantum permutation `u` of `V` satisfying `u x₁ y₁ * u x₂ y₂ = 0` whenever
`¬ (G.Adj x₁ x₂ ↔ G.Adj y₁ y₂)`. -/
structure IsQuantumAutomorphism (G : SimpleGraph V) (u : V → V → (H →L[𝕜] H)) : Prop
    extends IsQuantumPermutation u where
  /-- Adjacency constraint: entries vanish in product when adjacency disagrees. -/
  adj_compat : ∀ x₁ x₂ y₁ y₂, ¬ (G.Adj x₁ x₂ ↔ G.Adj y₁ y₂) → u x₁ y₁ * u x₂ y₂ = 0

/-- Definitional unfolding of `SimpleGraph.IsQuantumAutomorphism`. -/
theorem isQuantumAutomorphism_def (G : SimpleGraph V) (u : V → V → (H →L[𝕜] H)) :
    G.IsQuantumAutomorphism u ↔
      IsQuantumPermutation u ∧
        ∀ x₁ x₂ y₁ y₂, ¬ (G.Adj x₁ x₂ ↔ G.Adj y₁ y₂) → u x₁ y₁ * u x₂ y₂ = 0 :=
  ⟨fun h ↦ ⟨h.toIsQuantumPermutation, h.adj_compat⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

namespace IsQuantumAutomorphism

variable {G : SimpleGraph V} {u : V → V → (H →L[𝕜] H)}

/-- Taking adjoints reverses the adjacency-compatibility product. -/
theorem adj_compat_symm (hu : G.IsQuantumAutomorphism u) {x₁ x₂ y₁ y₂ : V}
    (h : ¬ (G.Adj x₁ x₂ ↔ G.Adj y₁ y₂)) : u x₂ y₂ * u x₁ y₁ = 0 := by
  have h0 := congrArg star (hu.adj_compat x₁ x₂ y₁ y₂ h)
  simpa [star_mul, (hu.toIsQuantumPermutation.isSelfAdjoint _ _).star_eq] using h0

/-- A quantum permutation is a quantum automorphism of `Gᶜ` iff it is a quantum automorphism
of `G`. -/
@[simp]
theorem compl_iff : Gᶜ.IsQuantumAutomorphism u ↔ G.IsQuantumAutomorphism u := by
  suffices ∀ (G' : SimpleGraph V), G'.IsQuantumAutomorphism u → G'ᶜ.IsQuantumAutomorphism u from
    ⟨fun h ↦ compl_compl G ▸ this Gᶜ h, this G⟩
  intro G' hG'
  refine ⟨hG'.toIsQuantumPermutation, fun x₁ x₂ y₁ y₂ h ↦ ?_⟩
  by_cases hx : x₁ = x₂
  · subst hx
    by_cases hy : y₁ = y₂
    · subst hy
      exact absurd (by simp) h
    · exact hG'.toIsQuantumPermutation.row_ortho x₁ hy
  · by_cases hy : y₁ = y₂
    · subst hy
      exact hG'.toIsQuantumPermutation.col_ortho y₁ hx
    · apply hG'.adj_compat
      intro hadj
      apply h
      simp only [compl_adj, hx, ne_eq, not_false_eq_true, true_and, hy, hadj]

end IsQuantumAutomorphism

/-- Transfer of quantum automorphisms along a graph isomorphism `e : G ≃g G'`. -/
theorem Iso.isQuantumAutomorphism_iff {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') {u : V' → V' → (H →L[𝕜] H)} :
    G.IsQuantumAutomorphism (fun x y ↦ u (e x) (e y)) ↔ G'.IsQuantumAutomorphism u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · refine ⟨(hu.toIsQuantumPermutation.reindex e.symm.toEquiv).congr fun x y ↦ by simp,
      fun x₁ x₂ y₁ y₂ h ↦ ?_⟩
    have h' : ¬ (G.Adj (e.symm x₁) (e.symm x₂) ↔ G.Adj (e.symm y₁) (e.symm y₂)) := by
      simpa [e.symm.map_adj_iff] using h
    simpa using hu.adj_compat (e.symm x₁) (e.symm x₂) (e.symm y₁) (e.symm y₂) h'
  · refine ⟨hu.toIsQuantumPermutation.reindex e.toEquiv, fun x₁ x₂ y₁ y₂ h ↦ ?_⟩
    apply hu.adj_compat
    simpa [e.map_adj_iff] using h

section ClassicalAut

variable (𝕜 H)

/-- Classical permutation matrix attached to a graph automorphism `e : G ≃g G`. -/
noncomputable def classicalAut {G : SimpleGraph V} (e : G ≃g G) :
    V → V → (H →L[𝕜] H) :=
  IsQuantumPermutation.classicalPerm 𝕜 H e.toEquiv

variable {𝕜 H}

omit [CompleteSpace H] in
/-- Evaluation lemma for `SimpleGraph.classicalAut`. -/
@[simp]
theorem classicalAut_apply {G : SimpleGraph V} (e : G ≃g G) [DecidableEq V] (x y : V) :
    G.classicalAut 𝕜 H e x y = if e x = y then 1 else 0 :=
  IsQuantumPermutation.classicalPerm_apply e.toEquiv x y

/-- Every classical graph automorphism defines a quantum automorphism. -/
theorem isQuantumAutomorphism_classicalAut {G : SimpleGraph V} (e : G ≃g G) :
    G.IsQuantumAutomorphism (G.classicalAut 𝕜 H e) := by
  classical
  refine ⟨IsQuantumPermutation.isQuantumPermutation_classicalPerm e.toEquiv,
    fun x₁ x₂ y₁ y₂ h ↦ ?_⟩
  simp only [classicalAut_apply]
  split_ifs with h1 h2
  · exact absurd (by rw [← h1, ← h2, e.map_adj_iff]) h
  · simp
  · simp
  · simp

omit [CompleteSpace H] in
/-- Entries of a classical graph automorphism matrix pairwise commute. -/
theorem commute_classicalAut {G : SimpleGraph V} (e : G ≃g G) (x y s t : V) :
    Commute (G.classicalAut 𝕜 H e x y) (G.classicalAut 𝕜 H e s t) :=
  IsQuantumPermutation.commute_classicalPerm e.toEquiv x y s t

end ClassicalAut

end QuantumAutomorphism

end SimpleGraph

namespace QuantumSymmetry

open SimpleGraph

/-- Every quantum permutation of `V` is a quantum automorphism of the complete graph `⊤`. -/
theorem IsQuantumPermutation.isQuantumAutomorphism_top {𝕜 V H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {u : V → V → (H →L[𝕜] H)} (hu : IsQuantumPermutation u) :
    (⊤ : SimpleGraph V).IsQuantumAutomorphism u := by
  refine ⟨hu, fun x₁ x₂ y₁ y₂ h ↦ ?_⟩
  simp only [top_adj] at h
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ y₂ := fun heq ↦ h (by simp [heq])
    exact hu.row_ortho x₁ hy
  · have hy : y₁ = y₂ := by_contra fun hne ↦ h (by simp [hx, hne])
    subst hy
    exact hu.col_ortho y₁ hx

end QuantumSymmetry

namespace SimpleGraph

open QuantumSymmetry

section GraphQuantumSymmetry

universe u

/-- A simple graph `G : SimpleGraph V` has **quantum symmetry** over `𝕜` (at Hilbert-space
universe `u`) if there exist a Hilbert space `H : Type u` over `𝕜` and a quantum automorphism
`u` of `G` on `H` whose entries do not all pairwise commute. -/
def HasQuantumSymmetryOver (𝕜 : Type*) [RCLike 𝕜] {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
    (u : V → V → (H →L[𝕜] H)),
    G.IsQuantumAutomorphism u ∧ ∃ x y s t : V, ¬ Commute (u x y) (u s t)

/-- Definitional unfolding of `SimpleGraph.HasQuantumSymmetryOver`. -/
theorem hasQuantumSymmetryOver_def (𝕜 : Type*) [RCLike 𝕜] {V : Type*} (G : SimpleGraph V) :
    G.HasQuantumSymmetryOver.{u} 𝕜 ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H) (_ : CompleteSpace H)
        (u : V → V → (H →L[𝕜] H)),
        G.IsQuantumAutomorphism u ∧ ∃ x y s t : V, ¬ Commute (u x y) (u s t) :=
  Iff.rfl

/-- A simple graph `G` has **quantum symmetry** if it has quantum symmetry over `ℂ`. -/
def HasQuantumSymmetry {V : Type*} (G : SimpleGraph V) : Prop :=
  G.HasQuantumSymmetryOver.{u} ℂ

/-- Definitional unfolding of `SimpleGraph.HasQuantumSymmetry`. -/
theorem hasQuantumSymmetry_def {V : Type*} (G : SimpleGraph V) :
    G.HasQuantumSymmetry.{u} ↔ G.HasQuantumSymmetryOver.{u} ℂ :=
  Iff.rfl

/-- Quantum symmetry over `𝕜` is invariant under graph complementation. -/
@[simp]
theorem hasQuantumSymmetryOver_compl_iff (𝕜 : Type*) [RCLike 𝕜] {V : Type*}
    (G : SimpleGraph V) :
    Gᶜ.HasQuantumSymmetryOver.{u} 𝕜 ↔ G.HasQuantumSymmetryOver.{u} 𝕜 := by
  simp only [HasQuantumSymmetryOver, IsQuantumAutomorphism.compl_iff]

/-- Quantum symmetry is invariant under graph complementation. -/
@[simp]
theorem hasQuantumSymmetry_compl_iff {V : Type*} (G : SimpleGraph V) :
    Gᶜ.HasQuantumSymmetry.{u} ↔ G.HasQuantumSymmetry.{u} :=
  hasQuantumSymmetryOver_compl_iff ℂ G

/-- Quantum symmetry over `𝕜` transfers across graph isomorphisms `G ≃g G'`. -/
theorem Iso.hasQuantumSymmetryOver_iff {𝕜 V V' : Type*} [RCLike 𝕜]
    {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G') :
    G.HasQuantumSymmetryOver.{u} 𝕜 ↔ G'.HasQuantumSymmetryOver.{u} 𝕜 := by
  constructor
  · rintro ⟨H, h1, h2, h3, v, hv, x, y, s, t, hnc⟩
    refine ⟨H, h1, h2, h3, fun a b ↦ v (e.symm a) (e.symm b),
      (e.symm.isQuantumAutomorphism_iff).mpr hv, e x, e y, e s, e t, ?_⟩
    simpa using hnc
  · rintro ⟨H, h1, h2, h3, v, hv, x, y, s, t, hnc⟩
    refine ⟨H, h1, h2, h3, fun a b ↦ v (e a) (e b),
      (e.isQuantumAutomorphism_iff).mpr hv, e.symm x, e.symm y, e.symm s, e.symm t, ?_⟩
    simpa using hnc

/-- Quantum symmetry transfers across graph isomorphisms `G ≃g G'`. -/
theorem Iso.hasQuantumSymmetry_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') : G.HasQuantumSymmetry.{u} ↔ G'.HasQuantumSymmetry.{u} :=
  e.hasQuantumSymmetryOver_iff

/-- Every simple graph on at most `3` vertices has no quantum symmetry over any `𝕜`. -/
theorem not_hasQuantumSymmetryOver_of_card_le_three (𝕜 : Type*) [RCLike 𝕜]
    {V : Type*} [Fintype V] (hcard : Fintype.card V ≤ 3) (G : SimpleGraph V) :
    ¬ G.HasQuantumSymmetryOver.{u} 𝕜 := by
  rintro ⟨H, _, _, _, v, hv, x, y, s, t, hnc⟩
  exact hnc (isQuantumPermutation_commute_of_card_le_three hcard hv.toIsQuantumPermutation x y s t)

/-- Every simple graph on at most `3` vertices has no quantum symmetry. -/
theorem not_hasQuantumSymmetry_of_card_le_three {V : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 3) (G : SimpleGraph V) : ¬ G.HasQuantumSymmetry.{u} :=
  not_hasQuantumSymmetryOver_of_card_le_three ℂ hcard G

/-- The complete graph `K_3` has no quantum symmetry. -/
theorem not_hasQuantumSymmetry_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3)).HasQuantumSymmetry.{u} :=
  not_hasQuantumSymmetry_of_card_le_three (by simp) (completeGraph (Fin 3))

/-- The complete graph `K_4` has quantum symmetry (via the `2 × 2` block-diagonal magic unitary
built from two noncommuting rank-one projections on `ℂ²`). -/
theorem hasQuantumSymmetry_completeGraph_fin_four :
    (completeGraph (Fin 4)).HasQuantumSymmetry.{u} := by
  let H : Type u := EuclideanSpace ℂ (ULift.{u} (Fin 2))
  let i₀ : ULift.{u} (Fin 2) := ULift.up 0
  let i₁ : ULift.{u} (Fin 2) := ULift.up 1
  let e₀ : H := PiLp.single 2 i₀ (1 : ℂ)
  let e₁ : H := PiLp.single 2 i₁ (1 : ℂ)
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have he0_norm : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 i₀ (1 : ℂ) from rfl, PiLp.norm_single, norm_one]
  have he0_inner : ⟪e₀, e₀⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, ← Equiv.ulift.symm.sum_comp]
    simp [Fin.sum_univ_two, e₀, PiLp.single_apply, i₀]
  have he1_inner : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, ← Equiv.ulift.symm.sum_comp]
    simp [Fin.sum_univ_two, e₁, PiLp.single_apply, i₁]
  have he01_inner : ⟪e₀, e₁⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, ← Equiv.ulift.symm.sum_comp]
    simp [e₀, e₁, PiLp.single_apply, i₀, i₁]
  have he10_inner : ⟪e₁, e₀⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, ← Equiv.ulift.symm.sum_comp]
    simp [e₀, e₁, PiLp.single_apply, i₀, i₁]
  let r : ℝ := (Real.sqrt 2)⁻¹
  let d : H := (r : ℂ) • (e₀ + e₁)
  have hr2 : r ^ 2 = (2 : ℝ)⁻¹ := by
    simp [r, inv_pow]
  have hd_inner : ⟪d, d⟫_ℂ = 1 := by
    rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
      he0_inner, he1_inner, he01_inner, he10_inner, add_zero, zero_add, Complex.conj_ofReal]
    rw [show (1 : ℂ) + 1 = ((2 : ℝ) : ℂ) by norm_num]
    norm_cast
    rw [← mul_assoc, ← sq, hr2]
    norm_num
  have hd_norm : ‖d‖ = 1 := by
    have hsq : ‖d‖ ^ 2 = 1 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) d
      rw [hd_inner] at this
      simpa using this.symm
    nlinarith [norm_nonneg d]
  let p : H →L[ℂ] H := InnerProductSpace.rankOne ℂ e₀ e₀
  let q : H →L[ℂ] H := InnerProductSpace.rankOne ℂ d d
  have hp : IsStarProjection p := InnerProductSpace.isStarProjection_rankOne_self he0_norm
  have hq : IsStarProjection q := InnerProductSpace.isStarProjection_rankOne_self hd_norm
  let u₀ : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → (H →L[ℂ] H) :=
    IsQuantumPermutation.blockSum (IsQuantumPermutation.twoByTwo p)
      (IsQuantumPermutation.twoByTwo q)
  have hu₀ : IsQuantumPermutation u₀ :=
    IsQuantumPermutation.isQuantumPermutation_blockSum
      (IsQuantumPermutation.isQuantumPermutation_twoByTwo hp)
      (IsQuantumPermutation.isQuantumPermutation_twoByTwo hq)
  let eqv : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let u : Fin 4 → Fin 4 → (H →L[ℂ] H) := fun a b ↦ u₀ (eqv.symm a) (eqv.symm b)
  have hu : IsQuantumPermutation u := hu₀.reindex eqv.symm
  refine ⟨H, inferInstance, inferInstance, inferInstance, u, ?_,
    eqv (.inl 0), eqv (.inl 0), eqv (.inr 0), eqv (.inr 0), ?_⟩
  · rw [completeGraph_eq_top]
    exact hu.isQuantumAutomorphism_top
  · have hu00 : u (eqv (.inl 0)) (eqv (.inl 0)) = p := by
      simp [u, u₀]
    have hu22 : u (eqv (.inr 0)) (eqv (.inr 0)) = q := by
      simp [u, u₀]
    rw [hu00, hu22]
    intro hcomm
    have heval : ⟪e₁, (p * q) e₀⟫_ℂ = ⟪e₁, (q * p) e₀⟫_ℂ := by
      rw [hcomm.eq]
    have hlhs : ⟪e₁, (p * q) e₀⟫_ℂ = 0 := by
      change ⟪e₁, p (q e₀)⟫_ℂ = 0
      rw [InnerProductSpace.rankOne_apply, inner_smul_right, he10_inner, mul_zero]
    have hrhs : ⟪e₁, (q * p) e₀⟫_ℂ = (2 : ℂ)⁻¹ := by
      change ⟪e₁, q (p e₀)⟫_ℂ = (2 : ℂ)⁻¹
      have hpe0 : p e₀ = e₀ := by
        rw [InnerProductSpace.rankOne_apply, he0_inner, one_smul]
      have hde0 : ⟪d, e₀⟫_ℂ = (r : ℂ) := by
        rw [inner_smul_left, inner_add_left, he0_inner, he10_inner, add_zero,
          Complex.conj_ofReal, mul_one]
      have he1d : ⟪e₁, d⟫_ℂ = (r : ℂ) := by
        rw [inner_smul_right, inner_add_right, he10_inner, he1_inner, zero_add, mul_one]
      rw [hpe0, InnerProductSpace.rankOne_apply, inner_smul_right, hde0, he1d]
      norm_cast
      rw [← sq, hr2]
      norm_num
    rw [hlhs, hrhs] at heval
    norm_num at heval

end GraphQuantumSymmetry

end SimpleGraph
