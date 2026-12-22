module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid

/-!
# Aggregation-Based Algebraic Multigrid Coarsening

Piecewise-constant unsmoothed-aggregation algebraic multigrid (AMG) coarsening (Notay 2010),
built directly on `Matrix.amgCoarseMatrix`, `Matrix.amgCoarseCorrection`,
`Matrix.amgErrorPropagation`, and `Matrix.energyQuad`:

1. **Aggregation prolongation and aggregate families**:
   - Piecewise-constant Boolean prolongation matrix `Matrix.aggProlongation G` with entry
     `(aggProlongation G) i j = if i ∈ G j then 1 else 0`, together with general prolongation and
     restriction action formulas `aggProlongation_mulVec` and `aggProlongation_transpose_mulVec`.
   - Pairwise-disjoint aggregate families (`Matrix.IsAggregateFamily`) and full aggregate
     partitions (`Matrix.IsAggregatePartition`), with `_def` and `_iff` characterizations.
2. **Row sparsity, constant preservation, Gram matrix, and column rank**:
   - Under `IsAggregateFamily G`, every fine row of `aggProlongation G` has at most one nonzero
     entry (`card_filter_aggProlongation_ne_zero_le_one`), `aggProlongation_mulVec_of_mem` /
     `aggProlongation_mulVec_of_forall_notMem` evaluate `P *ᵥ u` directly, and row sums are `1`
     on aggregated indices and `0` on unaggregated indices.
   - Under `IsAggregatePartition G`, every fine index belongs to a unique aggregate, every row sum
     is `1` (`aggProlongation_mulVec_const_one`), and `aggProlongation G` preserves every constant
     vector (`aggProlongation_mulVec_const`).
   - Diagonal Gram matrix `transpose_mul_aggProlongation`
     (`(aggProlongation G)ᵀ * aggProlongation G = Matrix.diagonal (fun j ↦ ((G j).card : R))`)
     and unconditional semiring injectivity `IsAggregateFamily.aggProlongation_mulVec_injective`
     whenever every aggregate is nonempty.
3. **Exact direct Galerkin coarse-grid matrix, inheritance, and accretive invertibility**:
   - Exact entrywise block-sum formula `amgCoarseMatrix_aggProlongation_apply`:
     `amgCoarseMatrix (aggProlongation G)ᵀ A (aggProlongation G) i j = ∑ k ∈ G i, ∑ l ∈ G j, A k l`.
   - Conservation of total matrix entry sum under `IsAggregatePartition G`
     (`sum_amgCoarseMatrix_aggProlongation`).
   - Quadratic form identity (`dotProduct_amgCoarseMatrix_aggProlongation_mulVec`), symmetry
     inheritance (`isSymm_amgCoarseMatrix_aggProlongation`), positive-definite inheritance
     (`posDef_amgCoarseMatrix_aggProlongation`), real coercivity inheritance
     (`IsAggregateFamily.coercive_amgCoarseMatrix_aggProlongation`), non-symmetric strictly
     accretive coarse-grid invertibility
     (`IsAggregateFamily.isUnit_amgCoarseMatrix_aggProlongation_of_pos`), and coarse-space
     annihilation and projection idempotence
     (`IsAggregateFamily.amgErrorPropagation_aggProlongation_mul_prolongation`,
     `IsAggregateFamily.amgErrorPropagation_aggProlongation_mul_self`).
4. **Concrete `Fin 4 → Fin 2` witnesses and sharpness**:
   - Partitioning aggregates (`exists_isAggregatePartition_fin_four`), unaggregated fine variable
     with zero row (`exists_isAggregateFamily_unaggregated_fin_four`), non-symmetric strictly
     accretive fine matrix yielding a non-symmetric invertible coarse matrix
     (`exists_nonSymm_accretive_amgCoarseMatrix_fin_four`), and negative sharpness witnesses for
     overlapping aggregates and empty aggregates (`exists_not_isAggregateFamily_fin_four`,
     `exists_isAggregateFamily_not_injective_fin_four`).

## Main declarations

- `Matrix.aggProlongation`, `Matrix.aggProlongation_def`, `Matrix.aggProlongation_apply`,
  `Matrix.aggProlongation_apply_of_mem`, `Matrix.aggProlongation_apply_of_not_mem`,
  `Matrix.aggProlongation_mulVec`, `Matrix.aggProlongation_transpose_mulVec`.
- `Matrix.IsAggregateFamily`, `Matrix.isAggregateFamily_def`, `Matrix.isAggregateFamily_iff`,
  `Matrix.IsAggregatePartition`, `Matrix.isAggregatePartition_def`,
  `Matrix.isAggregatePartition_iff`.
- `Matrix.IsAggregateFamily.card_filter_aggProlongation_ne_zero_le_one`,
  `Matrix.IsAggregateFamily.aggProlongation_mulVec_of_mem`,
  `Matrix.IsAggregateFamily.aggProlongation_mulVec_of_forall_notMem`,
  `Matrix.IsAggregateFamily.rowSum_aggProlongation_of_mem`,
  `Matrix.IsAggregateFamily.rowSum_aggProlongation_of_forall_notMem`,
  `Matrix.IsAggregatePartition.existsUnique_mem`,
  `Matrix.IsAggregatePartition.aggProlongation_mulVec_const_one`,
  `Matrix.IsAggregatePartition.aggProlongation_mulVec_const`.
- `Matrix.IsAggregateFamily.transpose_mul_aggProlongation`,
  `Matrix.IsAggregateFamily.aggProlongation_mulVec_injective`.
- `Matrix.amgCoarseMatrix_aggProlongation_apply`,
  `Matrix.IsAggregatePartition.sum_amgCoarseMatrix_aggProlongation`,
  `Matrix.dotProduct_amgCoarseMatrix_aggProlongation_mulVec`,
  `Matrix.energyQuad_amgCoarseMatrix_aggProlongation`,
  `Matrix.isSymm_amgCoarseMatrix_aggProlongation`,
  `Matrix.posDef_amgCoarseMatrix_aggProlongation`,
  `Matrix.IsAggregateFamily.posDef_amgCoarseMatrix_aggProlongation`,
  `Matrix.IsAggregateFamily.coercive_amgCoarseMatrix_aggProlongation`,
  `Matrix.IsAggregateFamily.dotProduct_amgCoarseMatrix_aggProlongation_pos`,
  `Matrix.IsAggregateFamily.isUnit_amgCoarseMatrix_aggProlongation_of_pos`,
  `Matrix.IsAggregateFamily.amgErrorPropagation_aggProlongation_mul_prolongation`,
  `Matrix.IsAggregateFamily.amgErrorPropagation_aggProlongation_mul_self`.
- `Matrix.exists_isAggregatePartition_fin_four`,
  `Matrix.exists_isAggregateFamily_unaggregated_fin_four`,
  `Matrix.exists_nonSymm_accretive_amgCoarseMatrix_fin_four`,
  `Matrix.exists_not_isAggregateFamily_fin_four`,
  `Matrix.exists_isAggregateFamily_not_injective_fin_four`.

## References

* Changjian Xie, *Efficient Multigrid Methods for Semi-implicit Landau-Lifshitz Schemes in
  Micromagnetic Simulations*, arXiv:2608.09102 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Piecewise-constant aggregation prolongation and aggregate families -/

section AggregationDefs

variable {I J R : Type*}

/-- The piecewise-constant unsmoothed-aggregation prolongation matrix `P(G)` whose `(i, j)` entry
is `1` when fine index `i` belongs to aggregate `G j` and `0` otherwise. -/
@[expose]
noncomputable def aggProlongation [Zero R] [One R] (G : J → Finset I) : Matrix I J R :=
  by
    classical
    exact Matrix.of fun i j ↦ if i ∈ G j then (1 : R) else 0

/-- Definitional expansion of `Matrix.aggProlongation`. -/
theorem aggProlongation_def [Zero R] [One R] [DecidableEq I] (G : J → Finset I) :
    (aggProlongation G : Matrix I J R) =
      Matrix.of fun i j ↦ if i ∈ G j then (1 : R) else 0 := by
  ext i j
  classical
  simp [aggProlongation]

/-- Entrywise evaluation of `Matrix.aggProlongation`. -/
@[simp, grind =]
theorem aggProlongation_apply [Zero R] [One R] [DecidableEq I] (G : J → Finset I) (i : I) (j : J) :
    (aggProlongation G : Matrix I J R) i j = if i ∈ G j then 1 else 0 := by
  classical
  simp [aggProlongation]

/-- If `i ∈ G j`, then `(aggProlongation G) i j = 1`. -/
theorem aggProlongation_apply_of_mem [Zero R] [One R] {G : J → Finset I} {i : I} {j : J}
    (hi : i ∈ G j) : (aggProlongation G : Matrix I J R) i j = 1 := by
  classical
  simp [aggProlongation_apply, hi]

/-- If `i ∉ G j`, then `(aggProlongation G) i j = 0`. -/
theorem aggProlongation_apply_of_not_mem [Zero R] [One R] {G : J → Finset I} {i : I} {j : J}
    (hi : i ∉ G j) : (aggProlongation G : Matrix I J R) i j = 0 := by
  classical
  simp [aggProlongation_apply, hi]

/-- A family of aggregates `G : J → Finset I` is an **aggregate family** if distinct coarse indices
have pairwise disjoint aggregates. -/
@[expose]
def IsAggregateFamily (G : J → Finset I) : Prop :=
  Pairwise (Function.onFun Disjoint G)

/-- Definitional expansion of `Matrix.IsAggregateFamily`. -/
theorem isAggregateFamily_def (G : J → Finset I) :
    IsAggregateFamily G = Pairwise (Function.onFun Disjoint G) := rfl

/-- Characterization of `Matrix.IsAggregateFamily` via pairwise disjointness. -/
theorem isAggregateFamily_iff (G : J → Finset I) :
    IsAggregateFamily G ↔ Pairwise (Function.onFun Disjoint G) := Iff.rfl

/-- A family of aggregates `G : J → Finset I` is an **aggregate partition** of `I` if the
aggregates are pairwise disjoint and cover every fine index `i : I` (no unaggregated variables). -/
@[expose]
def IsAggregatePartition (G : J → Finset I) : Prop :=
  IsAggregateFamily G ∧ ∀ i : I, ∃ j : J, i ∈ G j

/-- Definitional expansion of `Matrix.IsAggregatePartition`. -/
theorem isAggregatePartition_def (G : J → Finset I) :
    IsAggregatePartition G = (IsAggregateFamily G ∧ ∀ i : I, ∃ j : J, i ∈ G j) := rfl

/-- Characterization of `Matrix.IsAggregatePartition`. -/
theorem isAggregatePartition_iff (G : J → Finset I) :
    IsAggregatePartition G ↔ IsAggregateFamily G ∧ ∀ i : I, ∃ j : J, i ∈ G j := Iff.rfl

end AggregationDefs

/-! ### 2. Prolongation and restriction actions, row sparsity, and constant preservation -/

section AggregationActions

variable {I J R : Type*}

/-- **General aggregation prolongation action**: for any aggregate collection `G : J → Finset I`
and coarse vector `u : J → R`, the `i`-th entry of `aggProlongation G *ᵥ u` sums `u j` over all
aggregates `G j` containing `i`. -/
theorem aggProlongation_mulVec [Fintype J] [DecidableEq I] [Semiring R] (G : J → Finset I)
    (u : J → R) (i : I) :
    ((aggProlongation G : Matrix I J R) *ᵥ u) i =
      ∑ j ∈ Finset.univ.filter (fun j : J ↦ i ∈ G j), u j := by
  simp only [mulVec, dotProduct, aggProlongation_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_filter]

/-- **General aggregation restriction action**: for any aggregate collection `G : J → Finset I`
and fine vector `v : I → R`, the `j`-th entry of `(aggProlongation G)ᵀ *ᵥ v` is the sum of `v i`
over all fine indices `i ∈ G j`. -/
theorem aggProlongation_transpose_mulVec [Fintype I] [Semiring R] (G : J → Finset I)
    (v : I → R) (j : J) :
    ((aggProlongation G : Matrix I J R)ᵀ *ᵥ v) j = ∑ i ∈ G j, v i := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, aggProlongation_apply, ite_mul, one_mul,
    zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

namespace IsAggregateFamily

/-- If `G` is an aggregate family and `i` belongs to both `G j₁` and `G j₂`, then `j₁ = j₂`. -/
theorem eq_of_mem_of_mem {G : J → Finset I} (hG : IsAggregateFamily G) {i : I} {j₁ j₂ : J}
    (h₁ : i ∈ G j₁) (h₂ : i ∈ G j₂) : j₁ = j₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hG hne) h₁ h₂

/-- **Row-sparsity bound**: under an aggregate family `G`, every fine row `i` of
`aggProlongation G` contains at most one nonzero entry. -/
theorem card_filter_aggProlongation_ne_zero_le_one [Fintype J] [Zero R] [One R] [DecidableEq R]
    {G : J → Finset I} (hG : IsAggregateFamily G) (i : I) :
    (Finset.univ.filter fun j : J ↦ (aggProlongation G : Matrix I J R) i j ≠ 0).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
  have h1 : (aggProlongation G : Matrix I J R) i j₁ ≠ 0 := (Finset.mem_filter.mp hj₁).2
  have h2 : (aggProlongation G : Matrix I J R) i j₂ ≠ 0 := (Finset.mem_filter.mp hj₂).2
  have hm1 : i ∈ G j₁ := by
    by_contra hnot
    exact h1 (aggProlongation_apply_of_not_mem hnot)
  have hm2 : i ∈ G j₂ := by
    by_contra hnot
    exact h2 (aggProlongation_apply_of_not_mem hnot)
  exact hG.eq_of_mem_of_mem hm1 hm2

/-- **Piecewise-constant prolongation evaluation on an aggregated fine index**: if `G` is an
aggregate family and `i ∈ G j`, then `(aggProlongation G *ᵥ u) i = u j`. -/
theorem aggProlongation_mulVec_of_mem [Fintype J] [Semiring R] {G : J → Finset I}
    (hG : IsAggregateFamily G) (u : J → R) {i : I} {j : J} (hi : i ∈ G j) :
    ((aggProlongation G : Matrix I J R) *ᵥ u) i = u j := by
  classical
  rw [aggProlongation_mulVec]
  have hfilter : Finset.univ.filter (fun k : J ↦ i ∈ G k) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk ↦ hG.eq_of_mem_of_mem hk hi, fun hk ↦ hk ▸ hi⟩
  rw [hfilter, Finset.sum_singleton]

/-- **Piecewise-constant prolongation evaluation on an unaggregated fine index**: if `G` is an
aggregate family and `i ∉ G j` for all `j`, then `(aggProlongation G *ᵥ u) i = 0`. -/
theorem aggProlongation_mulVec_of_forall_notMem [Fintype J] [Semiring R] {G : J → Finset I}
    (_hG : IsAggregateFamily G) (u : J → R) {i : I} (hi : ∀ j : J, i ∉ G j) :
    ((aggProlongation G : Matrix I J R) *ᵥ u) i = 0 := by
  classical
  rw [aggProlongation_mulVec]
  exact Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_filter.mp hj).2 (hi j)

/-- Row sum of `aggProlongation G` at an aggregated fine index `i ∈ G j` equals `1`. -/
theorem rowSum_aggProlongation_of_mem [Fintype J] [Semiring R] {G : J → Finset I}
    (hG : IsAggregateFamily G) {i : I} (hi : ∃ j : J, i ∈ G j) :
    ∑ j : J, (aggProlongation G : Matrix I J R) i j = 1 := by
  rcases hi with ⟨j, hj⟩
  simpa only [mulVec, dotProduct, mul_one] using
    hG.aggProlongation_mulVec_of_mem (R := R) (fun _ ↦ (1 : R)) hj

/-- Row sum of `aggProlongation G` at an unaggregated fine index (`∀ j, i ∉ G j`) equals `0`. -/
theorem rowSum_aggProlongation_of_forall_notMem [Fintype J] [Semiring R] {G : J → Finset I}
    (hG : IsAggregateFamily G) {i : I} (hi : ∀ j : J, i ∉ G j) :
    ∑ j : J, (aggProlongation G : Matrix I J R) i j = 0 := by
  simpa only [mulVec, dotProduct, mul_one] using
    hG.aggProlongation_mulVec_of_forall_notMem (R := R) (fun _ ↦ (1 : R)) hi

/-- **Row-sum dichotomization**: under an aggregate family `G`, the `i`-th row sum of
`aggProlongation G` equals `1` if `∃ j, i ∈ G j` and `0` otherwise. -/
theorem rowSum_aggProlongation [Fintype J] [DecidableEq I] [Semiring R] {G : J → Finset I}
    (hG : IsAggregateFamily G) (i : I) :
    ∑ j : J, (aggProlongation G : Matrix I J R) i j = if ∃ j : J, i ∈ G j then 1 else 0 := by
  split_ifs with hi
  · exact hG.rowSum_aggProlongation_of_mem hi
  · push Not at hi
    exact hG.rowSum_aggProlongation_of_forall_notMem hi

end IsAggregateFamily

namespace IsAggregatePartition

/-- An aggregate partition is in particular an aggregate family. -/
theorem isAggregateFamily {G : J → Finset I} (hG : IsAggregatePartition G) :
    IsAggregateFamily G := hG.1

/-- Under an aggregate partition `G`, every fine index `i` belongs to a unique aggregate `G j`. -/
theorem existsUnique_mem {G : J → Finset I} (hG : IsAggregatePartition G) (i : I) :
    ∃! j : J, i ∈ G j := by
  rcases hG.2 i with ⟨j, hj⟩
  exact ⟨j, hj, fun k hk ↦ hG.1.eq_of_mem_of_mem hk hj⟩

/-- **Constant-vector preservation**: under an aggregate partition `G`, `aggProlongation G` maps
every constant coarse vector `fun _ ↦ c` to the constant fine vector `fun _ ↦ c`. -/
theorem aggProlongation_mulVec_const [Fintype J] [Semiring R] {G : J → Finset I}
    (hG : IsAggregatePartition G) (c : R) :
    (aggProlongation G : Matrix I J R) *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  ext i
  rcases hG.2 i with ⟨j, hj⟩
  exact hG.1.aggProlongation_mulVec_of_mem (fun _ ↦ c) hj

/-- **Unit row-sum property**: under an aggregate partition `G`, every row of `aggProlongation G`
sums to `1`, equivalently `aggProlongation G *ᵥ (fun _ ↦ 1) = fun _ ↦ 1`. -/
theorem aggProlongation_mulVec_const_one [Fintype J] [Semiring R] {G : J → Finset I}
    (hG : IsAggregatePartition G) :
    (aggProlongation G : Matrix I J R) *ᵥ (fun _ ↦ (1 : R)) = fun _ ↦ 1 :=
  hG.aggProlongation_mulVec_const 1

/-- Entrywise row-sum equality under an aggregate partition `G`: `∑ j, P i j = 1` for every `i`. -/
theorem rowSum_aggProlongation [Fintype J] [Semiring R] {G : J → Finset I}
    (hG : IsAggregatePartition G) (i : I) :
    ∑ j : J, (aggProlongation G : Matrix I J R) i j = 1 :=
  hG.1.rowSum_aggProlongation_of_mem (hG.2 i)

end IsAggregatePartition

end AggregationActions

/-! ### 3. Gram matrix and full column rank -/

section GramAndRank

variable {I J R : Type*}

namespace IsAggregateFamily

/-- **Diagonal Gram matrix of aggregation prolongation**: if `G` is an aggregate family, then
`(aggProlongation G)ᵀ * aggProlongation G = Matrix.diagonal (fun j ↦ ((G j).card : R))`. -/
theorem transpose_mul_aggProlongation [Fintype I] [DecidableEq J] [Semiring R]
    {G : J → Finset I} (hG : IsAggregateFamily G) :
    (aggProlongation G : Matrix I J R)ᵀ * aggProlongation G =
      Matrix.diagonal fun j ↦ ((G j).card : R) := by
  classical
  ext j₁ j₂
  simp only [Matrix.mul_apply, transpose_apply, aggProlongation_apply, diagonal_apply]
  by_cases hEq : j₁ = j₂
  · subst hEq
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.inter_self, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  · simp only [hEq, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : i ∈ G j₁
    · have h2 : i ∉ G j₂ := Finset.disjoint_left.mp (hG hEq) h1
      simp [h1, h2]
    · simp [h1]

/-- **Full column rank of aggregation prolongation over any semiring**: if `G` is an aggregate
family with every aggregate nonempty (`∀ j, (G j).Nonempty`), then `(aggProlongation G).mulVec` is
injective over every semiring `R` (no characteristic or cancellation hypothesis needed). -/
theorem aggProlongation_mulVec_injective [Fintype J] [Semiring R] {G : J → Finset I}
    (hG : IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty) :
    Function.Injective (aggProlongation G : Matrix I J R).mulVec := by
  intro u₁ u₂ hEq
  ext j
  rcases hne j with ⟨i, hi⟩
  have hi_eq : ((aggProlongation G : Matrix I J R) *ᵥ u₁) i =
      ((aggProlongation G : Matrix I J R) *ᵥ u₂) i := congr_fun hEq i
  rwa [hG.aggProlongation_mulVec_of_mem u₁ hi, hG.aggProlongation_mulVec_of_mem u₂ hi] at hi_eq

/-- Euclidean squared-norm scaling identity for aggregation prolongation: under an aggregate family
`G`, `(P *ᵥ u) ⬝ᵥ (P *ᵥ u) = ∑ j, ((G j).card : R) * (u j * u j)`. -/
theorem dotProduct_aggProlongation_mulVec [Fintype I] [Fintype J] [CommSemiring R]
    {G : J → Finset I} (hG : IsAggregateFamily G) (u : J → R) :
    dotProduct ((aggProlongation G : Matrix I J R) *ᵥ u)
        ((aggProlongation G : Matrix I J R) *ᵥ u) =
      ∑ j : J, ((G j).card : R) * (u j * u j) := by
  classical
  let P : Matrix I J R := aggProlongation G
  have hgram : Pᵀ * P = Matrix.diagonal fun j ↦ ((G j).card : R) := hG.transpose_mul_aggProlongation
  calc dotProduct (P *ᵥ u) (P *ᵥ u)
    _ = dotProduct (vecMul (P *ᵥ u) P) u := dotProduct_mulVec (P *ᵥ u) P u
    _ = dotProduct (Pᵀ *ᵥ (P *ᵥ u)) u := by rw [← mulVec_transpose]
    _ = dotProduct ((Pᵀ * P) *ᵥ u) u := by rw [mulVec_mulVec]
    _ = dotProduct ((Matrix.diagonal fun j ↦ ((G j).card : R)) *ᵥ u) u := by rw [hgram]
    _ = ∑ j : J, ((G j).card : R) * (u j * u j) := by
          simp only [dotProduct, mulVec_diagonal]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

end IsAggregateFamily

end GramAndRank

/-! ### 4. Direct Galerkin coarse-grid matrix formula and structural inheritance -/

section GalerkinCoarseMatrix

section Semiring

variable {I J R : Type*} [Fintype I] [Semiring R]

/-- **Exact direct Galerkin coarse-grid matrix formula**: unconditionally for any aggregate
collection `G : J → Finset I` and any fine-grid matrix `A : Matrix I I R` over any semiring `R`,
`(amgCoarseMatrix (aggProlongation G)ᵀ A (aggProlongation G)) i j = ∑ k ∈ G i, ∑ l ∈ G j, A k l`.
-/
theorem amgCoarseMatrix_aggProlongation_apply (G : J → Finset I) (A : Matrix I I R) (i j : J) :
    amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A (aggProlongation G) i j =
      ∑ k ∈ G i, ∑ l ∈ G j, A k l := by
  classical
  rw [amgCoarseMatrix_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, transpose_apply, aggProlongation_apply]
  calc ∑ l : I, (∑ k : I, (if k ∈ G i then (1 : R) else 0) * A k l) *
          (if l ∈ G j then (1 : R) else 0)
    _ = ∑ l ∈ G j, ∑ k ∈ G i, A k l := by
          simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ k ∈ G i, ∑ l ∈ G j, A k l := Finset.sum_comm

/-- **Conservation of total matrix entry sum**: under an aggregate partition `G`, summing all
entries of the Galerkin coarse-grid matrix equals summing all entries of the fine-grid matrix `A`.
-/
theorem IsAggregatePartition.sum_amgCoarseMatrix_aggProlongation [Fintype J] {G : J → Finset I}
    (hG : IsAggregatePartition G) (A : Matrix I I R) :
    ∑ i : J, ∑ j : J,
        amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A (aggProlongation G) i j =
      ∑ k : I, ∑ l : I, A k l := by
  classical
  have hbiUnion : Finset.univ.biUnion G = (Finset.univ : Finset I) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hG.2 k
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) G :=
    fun j₁ _ j₂ _ hne ↦ hG.1 hne
  simp_rw [amgCoarseMatrix_aggProlongation_apply]
  calc ∑ i : J, ∑ j : J, ∑ k ∈ G i, ∑ l ∈ G j, A k l
    _ = ∑ i : J, ∑ k ∈ G i, ∑ j : J, ∑ l ∈ G j, A k l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : J, ∑ k ∈ G i, ∑ l ∈ Finset.univ.biUnion G, A k l :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
            (Finset.sum_biUnion hdisj).symm
    _ = ∑ k ∈ Finset.univ.biUnion G, ∑ l ∈ Finset.univ.biUnion G, A k l :=
          (Finset.sum_biUnion hdisj).symm
    _ = ∑ k : I, ∑ l : I, A k l := by rw [hbiUnion]

end Semiring

section CommSemiring

variable {I J R : Type*} [Fintype I] [CommSemiring R]

/-- **Quadratic form identity for aggregation Galerkin coarse matrices**:
`u ⬝ᵥ (A_c *ᵥ u) = (P *ᵥ u) ⬝ᵥ (A *ᵥ (P *ᵥ u))`. -/
theorem dotProduct_amgCoarseMatrix_aggProlongation_mulVec [Fintype J] (G : J → Finset I)
    (A : Matrix I I R) (u : J → R) :
    dotProduct u
        (amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A (aggProlongation G) *ᵥ u) =
      dotProduct ((aggProlongation G : Matrix I J R) *ᵥ u)
        (A *ᵥ ((aggProlongation G : Matrix I J R) *ᵥ u)) := by
  rw [amgCoarseMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- **`energyQuad` bridge for aggregation Galerkin coarse matrices**:
`energyQuad (amgCoarseMatrix Pᵀ A P) u = energyQuad A (P *ᵥ u)`. -/
theorem energyQuad_amgCoarseMatrix_aggProlongation [Fintype J] (G : J → Finset I)
    (A : Matrix I I R) (u : J → R) :
    energyQuad (amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A (aggProlongation G)) u =
      energyQuad A ((aggProlongation G : Matrix I J R) *ᵥ u) :=
  dotProduct_amgCoarseMatrix_aggProlongation_mulVec G A u

/-- **Symmetry inheritance**: if `A` is symmetric, then the aggregation Galerkin coarse-grid matrix
`amgCoarseMatrix (aggProlongation G)ᵀ A (aggProlongation G)` is symmetric. -/
theorem isSymm_amgCoarseMatrix_aggProlongation (G : J → Finset I) {A : Matrix I I R}
    (hA : A.IsSymm) :
    (amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A (aggProlongation G)).IsSymm := by
  rw [IsSymm, amgCoarseMatrix_def, transpose_mul, transpose_mul, transpose_transpose, hA.eq,
    Matrix.mul_assoc]

end CommSemiring

section PosDefAndCoercivity

variable {I J : Type*} [Fintype I]

/-- **Positive-definiteness inheritance for aggregation Galerkin coarsening**: over an ordered
commutative ring with trivial star (in particular `ℝ`), if `A` is positive definite and `G` is an
aggregate family of nonempty aggregates, then `amgCoarseMatrix Pᵀ A P` is positive definite. -/
theorem IsAggregateFamily.posDef_amgCoarseMatrix_aggProlongation [Finite J] {R : Type*}
    [CommRing R] [PartialOrder R] [StarRing R] [TrivialStar R] {G : J → Finset I}
    (hG : IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty) {A : Matrix I I R}
    (hA : A.PosDef) :
    (amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A
      (aggProlongation G : Matrix I J R)).PosDef := by
  cases nonempty_fintype J
  have hP := hG.aggProlongation_mulVec_injective (R := R) hne
  simpa only [conjTranspose_eq_transpose_of_trivial] using posDef_amgCoarseMatrix hA hP

/-- Real specialization of positive-definiteness inheritance for aggregation Galerkin coarsening:
if `A : Matrix I I ℝ` is positive definite and `G` is an aggregate family of nonempty aggregates,
then `amgCoarseMatrix (aggProlongation G)ᵀ A (aggProlongation G)` is positive definite. -/
theorem posDef_amgCoarseMatrix_aggProlongation [Finite J] {G : J → Finset I} {A : Matrix I I ℝ}
    (hA : A.PosDef) (hG : IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty) :
    (amgCoarseMatrix (aggProlongation G : Matrix I J ℝ)ᵀ A
      (aggProlongation G : Matrix I J ℝ)).PosDef :=
  hG.posDef_amgCoarseMatrix_aggProlongation hne hA

variable [Fintype J]

/-- **Coercivity inheritance under uniform minimum aggregate size**: over `ℝ`, if `A` is
`c`-coercive (`0 ≤ c`, `c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)` for all `v`) and `G` is an aggregate family
with `m ≤ (G j).card` for every `j`, then the Galerkin coarse-grid matrix `A_c` is
`(c * m)`-coercive: `(c * (m : ℝ)) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A_c *ᵥ u)`. -/
theorem IsAggregateFamily.coercive_amgCoarseMatrix_aggProlongation {G : J → Finset I}
    (hG : IsAggregateFamily G) {m : ℕ} (hm : ∀ j : J, m ≤ (G j).card) {A : Matrix I I ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hA : ∀ v : I → ℝ, c * dotProduct v v ≤ dotProduct v (A *ᵥ v))
    (u : J → ℝ) :
    (c * (m : ℝ)) * dotProduct u u ≤
      dotProduct u
        (amgCoarseMatrix (aggProlongation G : Matrix I J ℝ)ᵀ A
          (aggProlongation G : Matrix I J ℝ) *ᵥ u) := by
  have hnorm : (m : ℝ) * dotProduct u u ≤
      dotProduct ((aggProlongation G : Matrix I J ℝ) *ᵥ u)
        ((aggProlongation G : Matrix I J ℝ) *ᵥ u) := by
    rw [hG.dotProduct_aggProlongation_mulVec u, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hm j)) (mul_self_nonneg (u j))
  calc (c * (m : ℝ)) * dotProduct u u
    _ = c * ((m : ℝ) * dotProduct u u) := by ring
    _ ≤ c * dotProduct ((aggProlongation G : Matrix I J ℝ) *ᵥ u)
          ((aggProlongation G : Matrix I J ℝ) *ᵥ u) :=
          mul_le_mul_of_nonneg_left hnorm hc
    _ ≤ dotProduct ((aggProlongation G : Matrix I J ℝ) *ᵥ u)
          (A *ᵥ ((aggProlongation G : Matrix I J ℝ) *ᵥ u)) := hA _
    _ = dotProduct u
          (amgCoarseMatrix (aggProlongation G : Matrix I J ℝ)ᵀ A
            (aggProlongation G : Matrix I J ℝ) *ᵥ u) :=
          (dotProduct_amgCoarseMatrix_aggProlongation_mulVec G A u).symm

/-- **Strict accretivity inheritance (without assuming symmetry)**: over `ℝ`, if
`0 < v ⬝ᵥ (A *ᵥ v)` for every nonzero `v` and `G` is an aggregate family of nonempty aggregates,
then `0 < u ⬝ᵥ (A_c *ᵥ u)` for every nonzero `u`. -/
theorem IsAggregateFamily.dotProduct_amgCoarseMatrix_aggProlongation_pos {G : J → Finset I}
    (hG : IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty) {A : Matrix I I ℝ}
    (hA : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v (A *ᵥ v)) {u : J → ℝ} (hu : u ≠ 0) :
    0 < dotProduct u
      (amgCoarseMatrix (aggProlongation G : Matrix I J ℝ)ᵀ A
        (aggProlongation G : Matrix I J ℝ) *ᵥ u) := by
  rw [dotProduct_amgCoarseMatrix_aggProlongation_mulVec]
  have hPu : (aggProlongation G : Matrix I J ℝ) *ᵥ u ≠ 0 := by
    intro h0
    apply hu
    exact hG.aggProlongation_mulVec_injective hne (by simpa [mulVec_zero] using h0)
  exact hA _ hPu

/-- **Non-symmetric strictly accretive coarse-grid invertibility**: over `ℝ`, if `A` is strictly
accretive (`∀ v ≠ 0, 0 < v ⬝ᵥ (A *ᵥ v)`, with no symmetry assumption) and `G` is an aggregate
family of nonempty aggregates, then the Galerkin coarse-grid matrix `A_c` is invertible
(`IsUnit`). -/
theorem IsAggregateFamily.isUnit_amgCoarseMatrix_aggProlongation_of_pos [DecidableEq J]
    {G : J → Finset I} (hG : IsAggregateFamily G) (hne : ∀ j : J, (G j).Nonempty)
    {A : Matrix I I ℝ} (hA : ∀ v : I → ℝ, v ≠ 0 → 0 < dotProduct v (A *ᵥ v)) :
    IsUnit (amgCoarseMatrix (aggProlongation G : Matrix I J ℝ)ᵀ A
      (aggProlongation G : Matrix I J ℝ)) := by
  set Ac := amgCoarseMatrix (aggProlongation G : Matrix I J ℝ)ᵀ A
    (aggProlongation G : Matrix I J ℝ)
  have hinj : Function.Injective Ac.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne_u
    have hpos : 0 < dotProduct u (Ac *ᵥ u) :=
      hG.dotProduct_amgCoarseMatrix_aggProlongation_pos hne hA hne_u
    have hzero : Ac *ᵥ u = 0 := hu
    rw [hzero, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj

end PosDefAndCoercivity

section ErrorPropagation

variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [CommRing R]

/-- **Exact annihilation of piecewise-constant coarse vectors**: when the aggregation Galerkin
coarse-grid matrix `A_c` is a unit, the two-grid error propagation operator annihilates
`aggProlongation G`. -/
theorem IsAggregateFamily.amgErrorPropagation_aggProlongation_mul_prolongation {G : J → Finset I}
    (_hG : IsAggregateFamily G) {A : Matrix I I R}
    (hAc : IsUnit (amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A
      (aggProlongation G : Matrix I J R))) :
    amgErrorPropagation (aggProlongation G : Matrix I J R)ᵀ A (aggProlongation G : Matrix I J R) *
        (aggProlongation G : Matrix I J R) = 0 :=
  amgErrorPropagation_mul_prolongation hAc

/-- **Idempotence of the aggregation coarse-grid error propagator**: when the aggregation Galerkin
coarse-grid matrix `A_c` is a unit, `E_c * E_c = E_c`. -/
theorem IsAggregateFamily.amgErrorPropagation_aggProlongation_mul_self {G : J → Finset I}
    (_hG : IsAggregateFamily G) {A : Matrix I I R}
    (hAc : IsUnit (amgCoarseMatrix (aggProlongation G : Matrix I J R)ᵀ A
      (aggProlongation G : Matrix I J R))) :
    amgErrorPropagation (aggProlongation G : Matrix I J R)ᵀ A (aggProlongation G : Matrix I J R) *
        amgErrorPropagation (aggProlongation G : Matrix I J R)ᵀ A
          (aggProlongation G : Matrix I J R) =
      amgErrorPropagation (aggProlongation G : Matrix I J R)ᵀ A
        (aggProlongation G : Matrix I J R) :=
  amgErrorPropagation_mul_self hAc

end ErrorPropagation

end GalerkinCoarseMatrix

/-! ### 5. Concrete `Fin 4 → Fin 2` witnesses and sharpness -/

section Witnesses

private def fin4Partition : Fin 2 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {2, 3}

private lemma isAggregatePartition_fin4Partition : IsAggregatePartition fin4Partition := by
  refine ⟨fun j₁ j₂ hne ↦ ?_, fun i ↦ ?_⟩
  · fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩

private lemma fin4Partition_card (j : Fin 2) : (fin4Partition j).card = 2 := by
  fin_cases j <;> decide

private def fin4Unaggregated : Fin 2 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {2}

private def fin4Overlapping : Fin 2 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {1, 2}

private def fin4WithEmpty : Fin 2 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => ∅

/-- **Partitioning witness on `Fin 4 → Fin 2`**: over any semiring `R`, the partition
`G 0 = {0, 1}`, `G 1 = {2, 3}` satisfies `IsAggregatePartition G`, has uniform aggregate size `2`,
diagonal Gram matrix `Matrix.diagonal (fun _ ↦ (2 : R))`, preserves all constant vectors, and has
injective prolongation `mulVec`. -/
theorem exists_isAggregatePartition_fin_four {R : Type*} [Semiring R] :
    ∃ G : Fin 2 → Finset (Fin 4),
      IsAggregatePartition G ∧
      (∀ j : Fin 2, (G j).card = 2) ∧
      (aggProlongation G : Matrix (Fin 4) (Fin 2) R)ᵀ *
          (aggProlongation G : Matrix (Fin 4) (Fin 2) R) =
        Matrix.diagonal (fun _ : Fin 2 ↦ (2 : R)) ∧
      (∀ c : R, (aggProlongation G : Matrix (Fin 4) (Fin 2) R) *ᵥ (fun _ ↦ c) = fun _ ↦ c) ∧
      Function.Injective (aggProlongation G : Matrix (Fin 4) (Fin 2) R).mulVec := by
  have hpart := isAggregatePartition_fin4Partition
  have hne : ∀ j : Fin 2, (fin4Partition j).Nonempty := fun j ↦
    Finset.card_pos.mp (by rw [fin4Partition_card j]; norm_num)
  refine ⟨fin4Partition, hpart, fin4Partition_card, ?_,
    fun c ↦ hpart.aggProlongation_mulVec_const c,
    hpart.isAggregateFamily.aggProlongation_mulVec_injective hne⟩
  rw [hpart.isAggregateFamily.transpose_mul_aggProlongation]
  ext j₁ j₂
  simp [fin4Partition_card]

/-- **Unaggregated-variable witness on `Fin 4 → Fin 2`**: over any semiring `R`, the
family `G 0 = {0, 1}`, `G 1 = {2}` is an aggregate family with nonempty aggregates and injective
prolongation, fails to be an aggregate partition, and has a zero fourth row (`i = 3`). -/
theorem exists_isAggregateFamily_unaggregated_fin_four {R : Type*} [Semiring R] :
    ∃ G : Fin 2 → Finset (Fin 4),
      IsAggregateFamily G ∧
      ¬ IsAggregatePartition G ∧
      (∀ u : Fin 2 → R, ((aggProlongation G : Matrix (Fin 4) (Fin 2) R) *ᵥ u) 3 = 0) ∧
      Function.Injective (aggProlongation G : Matrix (Fin 4) (Fin 2) R).mulVec := by
  have hfam : IsAggregateFamily fin4Unaggregated := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  have hnotpart : ¬ IsAggregatePartition fin4Unaggregated := by
    intro hpart
    rcases hpart.2 3 with ⟨j, hj⟩
    fin_cases j <;> revert hj <;> decide
  have hne : ∀ j : Fin 2, (fin4Unaggregated j).Nonempty := fun j ↦ by
    fin_cases j <;> decide
  have hrow3 : ∀ j : Fin 2, (3 : Fin 4) ∉ fin4Unaggregated j := fun j ↦ by
    fin_cases j <;> decide
  exact ⟨fin4Unaggregated, hfam, hnotpart,
    fun u ↦ hfam.aggProlongation_mulVec_of_forall_notMem u hrow3,
    hfam.aggProlongation_mulVec_injective hne⟩

/-- **Non-symmetric strictly accretive witness on `Fin 4 → Fin 2`**: over `ℝ`, there exist a
partition `G` and a non-symmetric `2`-coercive (strictly accretive) fine matrix `A` whose Galerkin
coarse matrix `A_c` is explicitly non-symmetric, `4`-coercive, and invertible, with error
propagator annihilating `aggProlongation G`. -/
theorem exists_nonSymm_accretive_amgCoarseMatrix_fin_four :
    ∃ (G : Fin 2 → Finset (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℝ),
      IsAggregatePartition G ∧
      ¬ A.IsSymm ∧
      (∀ v : Fin 4 → ℝ, 2 * dotProduct v v ≤ dotProduct v (A *ᵥ v)) ∧
      (∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (A *ᵥ v)) ∧
      ¬ (amgCoarseMatrix (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ)ᵀ A
          (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ)).IsSymm ∧
      IsUnit (amgCoarseMatrix (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ)ᵀ A
        (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ)) ∧
      (∀ u : Fin 2 → ℝ, 4 * dotProduct u u ≤
        dotProduct u (amgCoarseMatrix (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ)ᵀ A
          (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ) *ᵥ u)) ∧
      amgErrorPropagation (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ)ᵀ A
          (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ) *
        (aggProlongation G : Matrix (Fin 4) (Fin 2) ℝ) = 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i = j then 2
    else if i = 0 ∧ j = 2 then 1
    else if i = 2 ∧ j = 0 then -1
    else 0
  have hpart := isAggregatePartition_fin4Partition
  have hfam := hpart.isAggregateFamily
  have hne : ∀ j : Fin 2, (fin4Partition j).Nonempty := fun j ↦
    Finset.card_pos.mp (by rw [fin4Partition_card j]; norm_num)
  have hnotSymmA : ¬ A.IsSymm := by
    intro hsym
    have h02 := congr_fun (congr_fun hsym.eq 0) 2
    simp [A] at h02
    linarith
  have hquad : ∀ v : Fin 4 → ℝ, dotProduct v (A *ᵥ v) = 2 * dotProduct v v := by
    intro v
    simp only [dotProduct, mulVec, Fin.sum_univ_four, A, Matrix.of_apply, Fin.isValue]
    norm_num
    ring
  have hcoerc : ∀ v : Fin 4 → ℝ, 2 * dotProduct v v ≤ dotProduct v (A *ᵥ v) := fun v ↦ by
    rw [hquad v]
  have hacc : ∀ v : Fin 4 → ℝ, v ≠ 0 → 0 < dotProduct v (A *ᵥ v) := by
    intro v hv
    rw [hquad v]
    have hdot_pos : 0 < dotProduct v v := by
      have hne_i : ∃ i : Fin 4, v i ≠ 0 := Function.ne_iff.mp hv
      rcases hne_i with ⟨i, hi⟩
      exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v k))
        ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    linarith
  have hnotSymmAc :
      ¬ (amgCoarseMatrix (aggProlongation fin4Partition : Matrix (Fin 4) (Fin 2) ℝ)ᵀ A
          (aggProlongation fin4Partition : Matrix (Fin 4) (Fin 2) ℝ)).IsSymm := by
    intro hsym
    have h01 := congr_fun (congr_fun hsym.eq 0) 1
    simp only [transpose_apply, amgCoarseMatrix_aggProlongation_apply] at h01
    have h10_val :
        ∑ k ∈ fin4Partition 1, ∑ l ∈ fin4Partition 0, A k l = (-1 : ℝ) := by
      simp [fin4Partition, A]
    have h01_val :
        ∑ k ∈ fin4Partition 0, ∑ l ∈ fin4Partition 1, A k l = (1 : ℝ) := by
      simp [fin4Partition, A]
    rw [h10_val, h01_val] at h01
    linarith
  have hunit :
      IsUnit (amgCoarseMatrix (aggProlongation fin4Partition : Matrix (Fin 4) (Fin 2) ℝ)ᵀ A
        (aggProlongation fin4Partition : Matrix (Fin 4) (Fin 2) ℝ)) :=
    hfam.isUnit_amgCoarseMatrix_aggProlongation_of_pos hne hacc
  have hcoercAc :
      ∀ u : Fin 2 → ℝ, 4 * dotProduct u u ≤
        dotProduct u (amgCoarseMatrix (aggProlongation fin4Partition : Matrix (Fin 4) (Fin 2) ℝ)ᵀ
          A (aggProlongation fin4Partition : Matrix (Fin 4) (Fin 2) ℝ) *ᵥ u) := by
    intro u
    have h := hfam.coercive_amgCoarseMatrix_aggProlongation
      (m := 2) (fun j ↦ by rw [fin4Partition_card j]) (c := 2) (by norm_num) hcoerc u
    have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
    rwa [h4] at h
  exact ⟨fin4Partition, A, hpart, hnotSymmA, hcoerc, hacc, hnotSymmAc, hunit, hcoercAc,
    hfam.amgErrorPropagation_aggProlongation_mul_prolongation hunit⟩

/-- **Overlapping-aggregates negative witness on `Fin 4 → Fin 2`**: over any nontrivial semiring
`R`, the overlapping family `H 0 = {0, 1}`, `H 1 = {1, 2}` fails `IsAggregateFamily` and has a
non-diagonal Gram matrix (`(Pᵀ * P) 0 1 = 1 ≠ 0`). -/
theorem exists_not_isAggregateFamily_fin_four {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ G : Fin 2 → Finset (Fin 4),
      ¬ IsAggregateFamily G ∧
      ((aggProlongation G : Matrix (Fin 4) (Fin 2) R)ᵀ *
        (aggProlongation G : Matrix (Fin 4) (Fin 2) R)) 0 1 ≠ 0 := by
  refine ⟨fin4Overlapping, ?_, ?_⟩
  · intro hfam
    have hdisj : Disjoint (fin4Overlapping 0) (fin4Overlapping 1) :=
      hfam (by decide : (0 : Fin 2) ≠ 1)
    have hm0 : (1 : Fin 4) ∈ fin4Overlapping 0 := by decide
    have hm1 : (1 : Fin 4) ∈ fin4Overlapping 1 := by decide
    exact Finset.disjoint_left.mp hdisj hm0 hm1
  · have hval : ((aggProlongation fin4Overlapping : Matrix (Fin 4) (Fin 2) R)ᵀ *
        (aggProlongation fin4Overlapping : Matrix (Fin 4) (Fin 2) R)) 0 1 = 1 := by
      simp [Matrix.mul_apply, Fin.sum_univ_four, fin4Overlapping]
    rw [hval]
    exact one_ne_zero

/-- **Empty-aggregate negative witness on `Fin 4 → Fin 2`**: over any nontrivial semiring `R`, the
family `K 0 = {0, 1}`, `K 1 = ∅` satisfies `IsAggregateFamily K` yet has a non-injective
prolongation `mulVec` (showing the nonemptiness hypothesis in
`IsAggregateFamily.aggProlongation_mulVec_injective` is sharp). -/
theorem exists_isAggregateFamily_not_injective_fin_four {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ G : Fin 2 → Finset (Fin 4),
      IsAggregateFamily G ∧
      ¬ Function.Injective (aggProlongation G : Matrix (Fin 4) (Fin 2) R).mulVec := by
  have hfam : IsAggregateFamily fin4WithEmpty := by
    intro j₁ j₂ hne
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  refine ⟨fin4WithEmpty, hfam, fun hinj ↦ ?_⟩
  let u : Fin 2 → R := fun j ↦ if j = 1 then 1 else 0
  have hmul : (aggProlongation fin4WithEmpty : Matrix (Fin 4) (Fin 2) R) *ᵥ u =
      (aggProlongation fin4WithEmpty : Matrix (Fin 4) (Fin 2) R) *ᵥ 0 := by
    ext i
    rw [mulVec_zero]
    fin_cases i
    · rw [hfam.aggProlongation_mulVec_of_mem u (j := 0) (by decide)]
      simp [u]
    · rw [hfam.aggProlongation_mulVec_of_mem u (j := 0) (by decide)]
      simp [u]
    · rw [hfam.aggProlongation_mulVec_of_forall_notMem u (fun j ↦ by fin_cases j <;> decide)]
      rfl
    · rw [hfam.aggProlongation_mulVec_of_forall_notMem u (fun j ↦ by fin_cases j <;> decide)]
      rfl
  have hu0 : u = 0 := hinj hmul
  have h1 : u 1 = 0 := congr_fun hu0 1
  simp [u] at h1

end Witnesses

end Matrix
