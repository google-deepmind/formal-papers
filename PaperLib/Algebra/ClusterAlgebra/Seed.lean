module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Basic
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation.Class

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Cluster Monomials, Exchange Binomials, and Involutive Seed Mutation

This module formalizes cluster monomials, normalized and coefficient-free exchange binomials,
cluster variable tuple mutation, labeled cluster seeds, Fomin--Zelevinsky exchange relations,
diagonal independence at zero-diagonal pivots, positivity preservation in ordered fields, and seed
mutation involutivity on top of `TauCeti.Algebra.Cluster.ExchangeMatrix.Mutation`.

1. **Cluster monomials and exchange binomials**: Over any commutative semiring `F` and finite index
   type `K`, `TauCeti.clusterPosMonomial`, `TauCeti.clusterNegMonomial`,
   `TauCeti.clusterExchangeBinomial`, and `TauCeti.weightedExchangeBinomial` evaluate the positive
   and negative exchange monomials and binomials of `B : Matrix K K ℤ` in direction `k : K`, with
   homomorphism equivariance, matrix-mutation swap laws, and independence of `x k` when `B k k = 0`.
2. **Cluster variable tuple mutation and labeled cluster seeds**: Over a field `F`,
   `TauCeti.clusterTupleMutation` and `TauCeti.weightedClusterTupleMutation` update coordinate `k`
   by `(x k)⁻¹ * E` while fixing `i ≠ k`. `TauCeti.ClusterSeed` bundles `(x, B)` with single-step
   mutation `TauCeti.ClusterSeed.mutate`, word mutation `TauCeti.ClusterSeed.mutateWord`, index
   transport `TauCeti.ClusterSeed.reindex`, and `TauCeti.ClusterSeed.ofExchangeMatrix` bridging
   `TauCeti.ExchangeMatrix`.
3. **Exchange relations, diagonal independence, positivity, and involutivity**: We prove the
   exchange relations `TauCeti.mul_clusterTupleMutation_same` and
   `TauCeti.mul_weightedClusterTupleMutation_same`, invariance of exchange binomials under mutation
   at zero-diagonal pivots, involutivity of tuple and seed mutation, positivity preservation and
   unconditional involutivity `TauCeti.ClusterSeed.mutate_mutate_of_pos` over linearly ordered
   fields, and `Fin 2` witnesses over `ℚ` demonstrating skew-symmetrizable involutivity and
   sharpness of `B k k = 0`.

## Main declarations

- `TauCeti.clusterPosMonomial`, `TauCeti.clusterNegMonomial`,
  `TauCeti.clusterExchangeBinomial`, `TauCeti.weightedExchangeBinomial`
- `TauCeti.clusterPosMonomial_update_self_of_diag_eq_zero`,
  `TauCeti.clusterNegMonomial_update_self_of_diag_eq_zero`,
  `TauCeti.clusterExchangeBinomial_update_self_of_diag_eq_zero`,
  `TauCeti.clusterPosMonomial_matrixMutation_same`,
  `TauCeti.clusterNegMonomial_matrixMutation_same`,
  `TauCeti.clusterExchangeBinomial_matrixMutation_same`
- `TauCeti.clusterTupleMutation`, `TauCeti.weightedClusterTupleMutation`,
  `TauCeti.ClusterSeed`, `TauCeti.ClusterSeed.mutate`, `TauCeti.ClusterSeed.mutateWord`,
  `TauCeti.ClusterSeed.reindex`, `TauCeti.ClusterSeed.ofExchangeMatrix`
- `TauCeti.mul_clusterTupleMutation_same`, `TauCeti.mul_weightedClusterTupleMutation_same`,
  `TauCeti.clusterPosMonomial_clusterTupleMutation_same`,
  `TauCeti.clusterExchangeBinomial_clusterTupleMutation_same`,
  `TauCeti.weightedExchangeBinomial_weightedClusterTupleMutation_same`,
  `TauCeti.clusterTupleMutation_clusterTupleMutation`,
  `TauCeti.weightedClusterTupleMutation_weightedClusterTupleMutation`,
  `TauCeti.ClusterSeed.mutate_mutate`, `TauCeti.ClusterSeed.mutate_mutate_of_pos`
- `TauCeti.a2ExchangeMatrix`, `TauCeti.finTwoPositiveRatSeed`,
  `TauCeti.finTwoDiagOneMatrix`, `TauCeti.finTwoDiagOneRatSeed`,
  `TauCeti.mutate_mutate_finTwoDiagOneRatSeed_ne_self`,
  `TauCeti.exists_clusterSeed_mutate_mutate_ne_self`

## Source correspondence

- `subsec:ca-cluster-seed`: `TauCeti.clusterPosMonomial`, `TauCeti.clusterNegMonomial`,
  `TauCeti.clusterExchangeBinomial`, `TauCeti.weightedExchangeBinomial`,
  `TauCeti.clusterTupleMutation`, `TauCeti.weightedClusterTupleMutation`,
  `TauCeti.ClusterSeed`.
- `def:ca-cluster-seed`: `TauCeti.clusterPosMonomial`, `TauCeti.clusterNegMonomial`,
  `TauCeti.clusterExchangeBinomial`, `TauCeti.weightedExchangeBinomial`,
  `TauCeti.clusterTupleMutation`, `TauCeti.weightedClusterTupleMutation`,
  `TauCeti.ClusterSeed`, `TauCeti.ClusterSeed.mutate`, `TauCeti.ClusterSeed.mutateWord`,
  `TauCeti.ClusterSeed.reindex`, `TauCeti.ClusterSeed.ofExchangeMatrix`.
- `thm:ca-seed-mutation-involutive`: `TauCeti.mul_clusterTupleMutation_same`,
  `TauCeti.mul_weightedClusterTupleMutation_same`,
  `TauCeti.clusterPosMonomial_update_self_of_diag_eq_zero`,
  `TauCeti.clusterNegMonomial_update_self_of_diag_eq_zero`,
  `TauCeti.clusterExchangeBinomial_update_self_of_diag_eq_zero`,
  `TauCeti.clusterPosMonomial_clusterTupleMutation_same`,
  `TauCeti.clusterNegMonomial_clusterTupleMutation_same`,
  `TauCeti.clusterExchangeBinomial_clusterTupleMutation_same`,
  `TauCeti.weightedExchangeBinomial_weightedClusterTupleMutation_same`,
  `TauCeti.clusterTupleMutation_clusterTupleMutation`,
  `TauCeti.weightedClusterTupleMutation_weightedClusterTupleMutation`,
  `TauCeti.ClusterSeed.mutate_mutate`, `TauCeti.ClusterSeed.mutate_mutate_of_pos`,
  `TauCeti.mutate_mutate_finTwoPositiveRatSeed`,
  `TauCeti.mutate_mutate_finTwoDiagOneRatSeed_ne_self`.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Matrix

namespace TauCeti

/-! ### 1. Cluster Monomials and Exchange Binomials -/

section Monomials

variable {K K' F F' : Type*} [Fintype K] [CommSemiring F]

/-- The positive cluster monomial $\prod_{i \in K} x_i^{[B_{i, k}]_+}$ in direction `k` associated
to a cluster variable tuple `x : K → F` and an exchange matrix `B : Matrix K K ℤ`. -/
def clusterPosMonomial (x : K → F) (B : Matrix K K ℤ) (k : K) : F :=
  ∏ i : K, x i ^ (B i k)⁺.toNat

/-- Definitional unfolding of `clusterPosMonomial`. -/
theorem clusterPosMonomial_def (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterPosMonomial x B k = ∏ i : K, x i ^ (B i k)⁺.toNat := rfl

/-- The negative cluster monomial $\prod_{i \in K} x_i^{[-B_{i, k}]_+}$ in direction `k` associated
to a cluster variable tuple `x : K → F` and an exchange matrix `B : Matrix K K ℤ`. -/
def clusterNegMonomial (x : K → F) (B : Matrix K K ℤ) (k : K) : F :=
  ∏ i : K, x i ^ (B i k)⁻.toNat

/-- Definitional unfolding of `clusterNegMonomial`. -/
theorem clusterNegMonomial_def (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterNegMonomial x B k = ∏ i : K, x i ^ (B i k)⁻.toNat := rfl

/-- The unnormalized (coefficient-free) cluster exchange binomial
$\prod_{i \in K} x_i^{[B_{i, k}]_+} + \prod_{i \in K} x_i^{[-B_{i, k}]_+}$ in direction `k`. -/
def clusterExchangeBinomial (x : K → F) (B : Matrix K K ℤ) (k : K) : F :=
  clusterPosMonomial x B k + clusterNegMonomial x B k

/-- Definitional unfolding of `clusterExchangeBinomial`. -/
theorem clusterExchangeBinomial_def (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterExchangeBinomial x B k = clusterPosMonomial x B k + clusterNegMonomial x B k := rfl

/-- The coefficient-weighted cluster exchange binomial
$p_+ \prod_{i \in K} x_i^{[B_{i, k}]_+} + p_- \prod_{i \in K} x_i^{[-B_{i, k}]_+}$ in direction `k`
with positive and negative coefficient weights `pPos pNeg : F`. -/
def weightedExchangeBinomial (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ) (k : K) : F :=
  pPos * clusterPosMonomial x B k + pNeg * clusterNegMonomial x B k

/-- Definitional unfolding of `weightedExchangeBinomial`. -/
theorem weightedExchangeBinomial_def (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    weightedExchangeBinomial pPos pNeg x B k =
      pPos * clusterPosMonomial x B k + pNeg * clusterNegMonomial x B k := rfl

/-- Setting both weights to `1` specializes `weightedExchangeBinomial` to
`clusterExchangeBinomial`. -/
@[simp, grind =]
theorem weightedExchangeBinomial_one_one (x : K → F) (B : Matrix K K ℤ) (k : K) :
    weightedExchangeBinomial 1 1 x B k = clusterExchangeBinomial x B k := by
  simp [weightedExchangeBinomial_def, clusterExchangeBinomial_def]

/-- Evaluating `clusterPosMonomial` at the zero matrix gives `1`. -/
@[simp, grind =]
theorem clusterPosMonomial_zero (x : K → F) (k : K) : clusterPosMonomial x 0 k = 1 := by
  simp [clusterPosMonomial_def]

/-- Evaluating `clusterNegMonomial` at the zero matrix gives `1`. -/
@[simp, grind =]
theorem clusterNegMonomial_zero (x : K → F) (k : K) : clusterNegMonomial x 0 k = 1 := by
  simp [clusterNegMonomial_def]

/-- Evaluating `weightedExchangeBinomial` at the zero matrix gives `pPos + pNeg`. -/
@[simp, grind =]
theorem weightedExchangeBinomial_zero (pPos pNeg : F) (x : K → F) (k : K) :
    weightedExchangeBinomial pPos pNeg x 0 k = pPos + pNeg := by
  simp [weightedExchangeBinomial_def]

/-- Evaluating `clusterExchangeBinomial` at the zero matrix gives `2`. -/
@[simp, grind =]
theorem clusterExchangeBinomial_zero (x : K → F) (k : K) : clusterExchangeBinomial x 0 k = 2 := by
  simpa only [weightedExchangeBinomial_one_one, one_add_one_eq_two] using
    weightedExchangeBinomial_zero (1 : F) 1 x k

/-- Negating the exchange matrix swaps the positive and negative cluster monomials. -/
@[simp, grind =]
theorem clusterPosMonomial_neg (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterPosMonomial x (-B) k = clusterNegMonomial x B k := by
  simp [clusterPosMonomial_def, clusterNegMonomial_def]

/-- Negating the exchange matrix swaps the negative and positive cluster monomials. -/
@[simp, grind =]
theorem clusterNegMonomial_neg (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterNegMonomial x (-B) k = clusterPosMonomial x B k := by
  simp [clusterPosMonomial_def, clusterNegMonomial_def]

/-- Negating the exchange matrix swaps the positive and negative coefficient weights in
`weightedExchangeBinomial`. -/
@[simp, grind =]
theorem weightedExchangeBinomial_neg (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    weightedExchangeBinomial pPos pNeg x (-B) k =
      weightedExchangeBinomial pNeg pPos x B k := by
  rw [weightedExchangeBinomial_def, clusterPosMonomial_neg, clusterNegMonomial_neg,
    add_comm, ← weightedExchangeBinomial_def]

/-- The unnormalized cluster exchange binomial is invariant under negating the exchange matrix. -/
@[simp, grind =]
theorem clusterExchangeBinomial_neg (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterExchangeBinomial x (-B) k = clusterExchangeBinomial x B k := by
  simpa only [weightedExchangeBinomial_one_one] using weightedExchangeBinomial_neg (1 : F) 1 x B k

/-- Multiplicative homomorphisms preserve `clusterPosMonomial`. -/
@[simp, grind =]
theorem map_clusterPosMonomial [CommSemiring F'] {H : Type*} [FunLike H F F']
    [MonoidHomClass H F F'] (φ : H) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    φ (clusterPosMonomial x B k) = clusterPosMonomial (φ ∘ x) B k := by
  simp [clusterPosMonomial_def, map_prod]

/-- Multiplicative homomorphisms preserve `clusterNegMonomial`. -/
@[simp, grind =]
theorem map_clusterNegMonomial [CommSemiring F'] {H : Type*} [FunLike H F F']
    [MonoidHomClass H F F'] (φ : H) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    φ (clusterNegMonomial x B k) = clusterNegMonomial (φ ∘ x) B k := by
  simp [clusterNegMonomial_def, map_prod]

/-- Ring homomorphisms preserve `clusterExchangeBinomial`. -/
@[simp, grind =]
theorem map_clusterExchangeBinomial [CommSemiring F'] {H : Type*} [FunLike H F F']
    [RingHomClass H F F'] (φ : H) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    φ (clusterExchangeBinomial x B k) = clusterExchangeBinomial (φ ∘ x) B k := by
  simp [clusterExchangeBinomial_def]

/-- Ring homomorphisms preserve `weightedExchangeBinomial`. -/
@[simp, grind =]
theorem map_weightedExchangeBinomial [CommSemiring F'] {H : Type*} [FunLike H F F']
    [RingHomClass H F F'] (φ : H) (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    φ (weightedExchangeBinomial pPos pNeg x B k) =
      weightedExchangeBinomial (φ pPos) (φ pNeg) (φ ∘ x) B k := by
  simp [weightedExchangeBinomial_def]

/-- Reindexing `clusterPosMonomial` along an index equivalence `e : K ≃ K'`. -/
theorem clusterPosMonomial_reindex [Fintype K'] (e : K ≃ K') (x : K → F) (B : Matrix K K ℤ)
    (k : K') :
    clusterPosMonomial (x ∘ e.symm) (B.submatrix e.symm e.symm) k =
      clusterPosMonomial x B (e.symm k) :=
  Equiv.prod_comp e.symm fun i ↦ x i ^ (B i (e.symm k))⁺.toNat

/-- Reindexing `clusterNegMonomial` along an index equivalence `e : K ≃ K'`. -/
theorem clusterNegMonomial_reindex [Fintype K'] (e : K ≃ K') (x : K → F) (B : Matrix K K ℤ)
    (k : K') :
    clusterNegMonomial (x ∘ e.symm) (B.submatrix e.symm e.symm) k =
      clusterNegMonomial x B (e.symm k) :=
  Equiv.prod_comp e.symm fun i ↦ x i ^ (B i (e.symm k))⁻.toNat

/-- Reindexing `clusterExchangeBinomial` along an index equivalence `e : K ≃ K'`. -/
theorem clusterExchangeBinomial_reindex [Fintype K'] (e : K ≃ K') (x : K → F) (B : Matrix K K ℤ)
    (k : K') :
    clusterExchangeBinomial (x ∘ e.symm) (B.submatrix e.symm e.symm) k =
      clusterExchangeBinomial x B (e.symm k) := by
  rw [clusterExchangeBinomial_def, clusterPosMonomial_reindex, clusterNegMonomial_reindex,
    ← clusterExchangeBinomial_def]

/-- When `B k k = 0`, `clusterPosMonomial x B k` depends only on `x i` for `i ≠ k`. -/
theorem clusterPosMonomial_congr_of_diag_eq_zero {x y : K → F} {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (hxy : ∀ i, i ≠ k → x i = y i) :
    clusterPosMonomial x B k = clusterPosMonomial y B k := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik; simp [hB]
  · rw [hxy i hik]

/-- When `B k k = 0`, `clusterNegMonomial x B k` depends only on `x i` for `i ≠ k`. -/
theorem clusterNegMonomial_congr_of_diag_eq_zero {x y : K → F} {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (hxy : ∀ i, i ≠ k → x i = y i) :
    clusterNegMonomial x B k = clusterNegMonomial y B k := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hik : i = k
  · subst hik; simp [hB]
  · rw [hxy i hik]

/-- Updating `x` at `k` leaves `clusterPosMonomial x B k` unchanged whenever `B k k = 0`. -/
@[simp, grind =]
theorem clusterPosMonomial_update_self_of_diag_eq_zero [DecidableEq K] (x : K → F)
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) (v : F) :
    clusterPosMonomial (Function.update x k v) B k = clusterPosMonomial x B k :=
  clusterPosMonomial_congr_of_diag_eq_zero hB fun _ hi ↦ Function.update_of_ne hi v x

/-- Updating `x` at `k` leaves `clusterNegMonomial x B k` unchanged whenever `B k k = 0`. -/
@[simp, grind =]
theorem clusterNegMonomial_update_self_of_diag_eq_zero [DecidableEq K] (x : K → F)
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) (v : F) :
    clusterNegMonomial (Function.update x k v) B k = clusterNegMonomial x B k :=
  clusterNegMonomial_congr_of_diag_eq_zero hB fun _ hi ↦ Function.update_of_ne hi v x

/-- Updating `x` at `k` leaves `weightedExchangeBinomial pPos pNeg x B k` unchanged whenever
`B k k = 0`. -/
@[simp, grind =]
theorem weightedExchangeBinomial_update_self_of_diag_eq_zero [DecidableEq K] (pPos pNeg : F)
    (x : K → F) {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) (v : F) :
    weightedExchangeBinomial pPos pNeg (Function.update x k v) B k =
      weightedExchangeBinomial pPos pNeg x B k := by
  rw [weightedExchangeBinomial_def, clusterPosMonomial_update_self_of_diag_eq_zero x hB v,
    clusterNegMonomial_update_self_of_diag_eq_zero x hB v, ← weightedExchangeBinomial_def]

/-- Updating `x` at `k` leaves `clusterExchangeBinomial x B k` unchanged whenever `B k k = 0`. -/
@[simp, grind =]
theorem clusterExchangeBinomial_update_self_of_diag_eq_zero [DecidableEq K] (x : K → F)
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) (v : F) :
    clusterExchangeBinomial (Function.update x k v) B k = clusterExchangeBinomial x B k := by
  simpa using weightedExchangeBinomial_update_self_of_diag_eq_zero (1 : F) 1 x hB v

/-- Mutating `B` in direction `k` swaps `clusterPosMonomial` at `k` into `clusterNegMonomial`. -/
@[simp, grind =]
theorem clusterPosMonomial_matrixMutation_same [DecidableEq K] (x : K → F)
    (B : Matrix K K ℤ) (k : K) :
    clusterPosMonomial x (matrixMutation (Function.Embedding.refl K) B k) k =
      clusterNegMonomial x B k := by
  simp [clusterPosMonomial_def, clusterNegMonomial_def]

/-- Mutating `B` in direction `k` swaps `clusterNegMonomial` at `k` into `clusterPosMonomial`. -/
@[simp, grind =]
theorem clusterNegMonomial_matrixMutation_same [DecidableEq K] (x : K → F)
    (B : Matrix K K ℤ) (k : K) :
    clusterNegMonomial x (matrixMutation (Function.Embedding.refl K) B k) k =
      clusterPosMonomial x B k := by
  simp [clusterPosMonomial_def, clusterNegMonomial_def]

/-- Mutating `B` in direction `k` swaps the positive and negative coefficient weights in
`weightedExchangeBinomial`. -/
@[simp, grind =]
theorem weightedExchangeBinomial_matrixMutation_same [DecidableEq K] (pPos pNeg : F) (x : K → F)
    (B : Matrix K K ℤ) (k : K) :
    weightedExchangeBinomial pPos pNeg x (matrixMutation (Function.Embedding.refl K) B k) k =
      weightedExchangeBinomial pNeg pPos x B k := by
  rw [weightedExchangeBinomial_def, clusterPosMonomial_matrixMutation_same,
    clusterNegMonomial_matrixMutation_same, add_comm, ← weightedExchangeBinomial_def]

/-- Mutating `B` in direction `k` preserves `clusterExchangeBinomial x B k` for a fixed tuple
`x`. -/
@[simp, grind =]
theorem clusterExchangeBinomial_matrixMutation_same [DecidableEq K] (x : K → F)
    (B : Matrix K K ℤ) (k : K) :
    clusterExchangeBinomial x (matrixMutation (Function.Embedding.refl K) B k) k =
      clusterExchangeBinomial x B k := by
  simpa only [weightedExchangeBinomial_one_one] using
    weightedExchangeBinomial_matrixMutation_same (1 : F) 1 x B k

end Monomials

/-! ### 2. Cluster Variable Tuple Mutation and Labeled Cluster Seeds -/

section TupleMutation

variable {K K' F : Type*} [Fintype K] [DecidableEq K] [Field F]

/-- Coefficient-free Fomin--Zelevinsky mutation of a cluster variable tuple `x : K → F` in
direction `k : K` with respect to an exchange matrix `B : Matrix K K ℤ`: coordinate `k` is
replaced by `(x k)⁻¹ * clusterExchangeBinomial x B k` and all other coordinates are unchanged. -/
def clusterTupleMutation (x : K → F) (B : Matrix K K ℤ) (k : K) : K → F := fun i ↦
  if i = k then (x k)⁻¹ * clusterExchangeBinomial x B k else x i

/-- Definitional unfolding of `clusterTupleMutation`. -/
theorem clusterTupleMutation_def (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterTupleMutation x B k =
      fun i ↦ if i = k then (x k)⁻¹ * clusterExchangeBinomial x B k else x i := rfl

/-- Coordinatewise formula for `clusterTupleMutation x B k i`. -/
@[simp, grind =]
theorem clusterTupleMutation_apply (x : K → F) (B : Matrix K K ℤ) (k i : K) :
    clusterTupleMutation x B k i =
      if i = k then (x k)⁻¹ * clusterExchangeBinomial x B k else x i := rfl

/-- At the mutated index `k`, `clusterTupleMutation x B k k` equals
`(x k)⁻¹ * clusterExchangeBinomial x B k`. -/
theorem clusterTupleMutation_apply_same (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterTupleMutation x B k k = (x k)⁻¹ * clusterExchangeBinomial x B k := by
  simp [clusterTupleMutation_apply]

/-- Away from the mutated index `k`, `clusterTupleMutation x B k i` leaves `x i` unchanged. -/
theorem clusterTupleMutation_apply_of_ne (x : K → F) (B : Matrix K K ℤ) {k i : K} (h : i ≠ k) :
    clusterTupleMutation x B k i = x i := by
  simp [clusterTupleMutation_apply, h]

/-- `clusterTupleMutation` expressed via `Function.update`. -/
theorem clusterTupleMutation_eq_update (x : K → F) (B : Matrix K K ℤ) (k : K) :
    clusterTupleMutation x B k =
      Function.update x k ((x k)⁻¹ * clusterExchangeBinomial x B k) := by
  ext i; by_cases hik : i = k <;> simp [hik]

/-- Coefficient-weighted Fomin--Zelevinsky mutation of a cluster variable tuple `x : K → F` in
direction `k : K` with coefficient weights `pPos pNeg : F`: coordinate `k` is replaced by
`(x k)⁻¹ * weightedExchangeBinomial pPos pNeg x B k` and all other coordinates are unchanged. -/
def weightedClusterTupleMutation (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ) (k : K) : K → F :=
  fun i ↦ if i = k then (x k)⁻¹ * weightedExchangeBinomial pPos pNeg x B k else x i

/-- Definitional unfolding of `weightedClusterTupleMutation`. -/
theorem weightedClusterTupleMutation_def (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ) (k : K) :
    weightedClusterTupleMutation pPos pNeg x B k =
      fun i ↦ if i = k then (x k)⁻¹ * weightedExchangeBinomial pPos pNeg x B k else x i := rfl

/-- Coordinatewise formula for `weightedClusterTupleMutation pPos pNeg x B k i`. -/
@[simp, grind =]
theorem weightedClusterTupleMutation_apply (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ)
    (k i : K) :
    weightedClusterTupleMutation pPos pNeg x B k i =
      if i = k then (x k)⁻¹ * weightedExchangeBinomial pPos pNeg x B k else x i := rfl

/-- At the mutated index `k`, `weightedClusterTupleMutation pPos pNeg x B k k` equals
`(x k)⁻¹ * weightedExchangeBinomial pPos pNeg x B k`. -/
theorem weightedClusterTupleMutation_apply_same (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ)
    (k : K) :
    weightedClusterTupleMutation pPos pNeg x B k k =
      (x k)⁻¹ * weightedExchangeBinomial pPos pNeg x B k := by
  simp [weightedClusterTupleMutation_apply]

/-- Away from the mutated index `k`, `weightedClusterTupleMutation` leaves `x i` unchanged. -/
theorem weightedClusterTupleMutation_apply_of_ne (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ)
    {k i : K} (h : i ≠ k) :
    weightedClusterTupleMutation pPos pNeg x B k i = x i := by
  simp [weightedClusterTupleMutation_apply, h]

/-- `weightedClusterTupleMutation` expressed via `Function.update`. -/
theorem weightedClusterTupleMutation_eq_update (pPos pNeg : F) (x : K → F) (B : Matrix K K ℤ)
    (k : K) :
    weightedClusterTupleMutation pPos pNeg x B k =
      Function.update x k ((x k)⁻¹ * weightedExchangeBinomial pPos pNeg x B k) := by
  ext i; by_cases hik : i = k <;> simp [hik]

/-- Setting both weights to `1` specializes `weightedClusterTupleMutation` to
`clusterTupleMutation`. -/
@[simp, grind =]
theorem weightedClusterTupleMutation_one_one (x : K → F) (B : Matrix K K ℤ) (k : K) :
    weightedClusterTupleMutation 1 1 x B k = clusterTupleMutation x B k := by
  ext i; simp [weightedClusterTupleMutation_apply, clusterTupleMutation_apply]

/-- Reindexing `clusterTupleMutation` along an equivalence `e : K ≃ K'`. -/
theorem clusterTupleMutation_reindex [Fintype K'] [DecidableEq K'] (e : K ≃ K') (x : K → F)
    (B : Matrix K K ℤ) (k : K) :
    clusterTupleMutation (x ∘ e.symm) (B.submatrix e.symm e.symm) (e k) =
      clusterTupleMutation x B k ∘ e.symm := by
  ext i
  have hik : i = e k ↔ e.symm i = k := by rw [← e.symm_apply_eq]
  by_cases h : e.symm i = k
  · subst h; simp [clusterExchangeBinomial_reindex]
  · have hi : i ≠ e k := fun h' ↦ h (hik.mp h')
    simp [hi, h]

end TupleMutation

/-- A labeled coefficient-free *cluster seed* on an index type `K` with cluster variables in `F`,
consisting of a cluster tuple `x : K → F` and a square integer exchange matrix
`B : Matrix K K ℤ`. -/
@[ext]
structure ClusterSeed (K F : Type*) where
  /-- The tuple of cluster variables indexed by `K`. -/
  x : K → F
  /-- The square integer exchange matrix indexed by `K`. -/
  B : Matrix K K ℤ

namespace ClusterSeed

variable {K K' K'' F : Type*}

/-- Construct a `ClusterSeed` from a cluster tuple `x : K → F` and a bundled square
`TauCeti.ExchangeMatrix (Function.Embedding.refl K)`. -/
def ofExchangeMatrix (x : K → F) (E : ExchangeMatrix (Function.Embedding.refl K)) :
    ClusterSeed K F := ⟨x, E.matrix⟩

/-- Definitional unfolding of `ClusterSeed.ofExchangeMatrix`. -/
theorem ofExchangeMatrix_def (x : K → F) (E : ExchangeMatrix (Function.Embedding.refl K)) :
    ofExchangeMatrix x E = ⟨x, E.matrix⟩ := rfl

/-- The cluster tuple of `ofExchangeMatrix x E` is `x`. -/
@[simp, grind =]
theorem ofExchangeMatrix_x (x : K → F) (E : ExchangeMatrix (Function.Embedding.refl K)) :
    (ofExchangeMatrix x E).x = x := rfl

/-- The exchange matrix of `ofExchangeMatrix x E` is `E.matrix`. -/
@[simp, grind =]
theorem ofExchangeMatrix_B (x : K → F) (E : ExchangeMatrix (Function.Embedding.refl K)) :
    (ofExchangeMatrix x E).B = E.matrix := rfl

/-- The exchange matrix of a seed constructed from `TauCeti.ExchangeMatrix` has zero diagonal. -/
@[simp, grind =]
theorem ofExchangeMatrix_B_apply_self (x : K → F) (E : ExchangeMatrix (Function.Embedding.refl K))
    (k : K) : (ofExchangeMatrix x E).B k k = 0 := E.matrix_row_self k

/-- Reindex a labeled cluster seed along an equivalence `e : K ≃ K'` of index types. -/
def reindex (e : K ≃ K') : ClusterSeed K F ≃ ClusterSeed K' F where
  toFun s := ⟨s.x ∘ e.symm, s.B.submatrix e.symm e.symm⟩
  invFun s := ⟨s.x ∘ e, s.B.submatrix e e⟩
  left_inv s := by ext i j <;> simp
  right_inv s := by ext i j <;> simp

/-- Definitional unfolding of `ClusterSeed.reindex`. -/
theorem reindex_def (e : K ≃ K') (s : ClusterSeed K F) :
    s.reindex e = ⟨s.x ∘ e.symm, s.B.submatrix e.symm e.symm⟩ := rfl

/-- The cluster tuple of `s.reindex e` is `s.x ∘ e.symm`. -/
@[simp, grind =]
theorem reindex_x (e : K ≃ K') (s : ClusterSeed K F) : (s.reindex e).x = s.x ∘ e.symm := rfl

/-- The exchange matrix of `s.reindex e` is `s.B.submatrix e.symm e.symm`. -/
@[simp, grind =]
theorem reindex_B (e : K ≃ K') (s : ClusterSeed K F) :
    (s.reindex e).B = s.B.submatrix e.symm e.symm := rfl

/-- The inverse of `ClusterSeed.reindex e` reindexes along `e.symm`. -/
@[simp, grind =]
theorem reindex_symm_apply (e : K ≃ K') (s : ClusterSeed K' F) :
    (reindex e).symm s = s.reindex e.symm := rfl

/-- Reindexing a `ClusterSeed` along `Equiv.refl K` leaves it unchanged. -/
@[simp, grind =]
theorem reindex_refl (s : ClusterSeed K F) : s.reindex (Equiv.refl K) = s := by
  ext i j <;> simp

/-- Reindexing twice is reindexing along the composite equivalence. -/
theorem reindex_trans (e : K ≃ K') (e' : K' ≃ K'') (s : ClusterSeed K F) :
    (s.reindex e).reindex e' = s.reindex (e.trans e') := by
  ext i j <;> simp

section Mutate

variable [Fintype K] [DecidableEq K] [Field F]

/-- Mutate a labeled cluster seed `s = (x, B)` in direction `k : K`, updating `s.x` by
`clusterTupleMutation s.x s.B k` and `s.B` by
`matrixMutation (Function.Embedding.refl K) s.B k`. -/
def mutate (s : ClusterSeed K F) (k : K) : ClusterSeed K F where
  x := clusterTupleMutation s.x s.B k
  B := matrixMutation (Function.Embedding.refl K) s.B k

/-- Definitional unfolding of `ClusterSeed.mutate`. -/
theorem mutate_def (s : ClusterSeed K F) (k : K) :
    s.mutate k = ⟨clusterTupleMutation s.x s.B k,
      matrixMutation (Function.Embedding.refl K) s.B k⟩ := rfl

/-- The cluster tuple of `s.mutate k` is `clusterTupleMutation s.x s.B k`. -/
@[simp, grind =]
theorem mutate_x (s : ClusterSeed K F) (k : K) :
    (s.mutate k).x = clusterTupleMutation s.x s.B k := rfl

/-- The exchange matrix of `s.mutate k` is `matrixMutation (Function.Embedding.refl K) s.B k`. -/
@[simp, grind =]
theorem mutate_B (s : ClusterSeed K F) (k : K) :
    (s.mutate k).B = matrixMutation (Function.Embedding.refl K) s.B k := rfl

/-- At the mutated index `k`, `(s.mutate k).x k` equals
`(s.x k)⁻¹ * clusterExchangeBinomial s.x s.B k`. -/
theorem mutate_x_same (s : ClusterSeed K F) (k : K) :
    (s.mutate k).x k = (s.x k)⁻¹ * clusterExchangeBinomial s.x s.B k := by
  simp [mutate_x]

/-- Away from the mutated index `k`, `(s.mutate k).x i` equals `s.x i`. -/
theorem mutate_x_of_ne (s : ClusterSeed K F) {k i : K} (h : i ≠ k) :
    (s.mutate k).x i = s.x i := by
  simp [mutate_x, h]

/-- Mutating a seed built via `ofExchangeMatrix` agrees with mutating the underlying bundled
`ExchangeMatrix`. -/
@[simp, grind =]
theorem mutate_ofExchangeMatrix (x : K → F) (E : ExchangeMatrix (Function.Embedding.refl K))
    (k : K) :
    (ofExchangeMatrix x E).mutate k =
      ofExchangeMatrix (clusterTupleMutation x E.matrix k) (E.mutation k) := by
  ext i j <;> simp

/-- Seed mutation commutes with reindexing along an equivalence `e : K ≃ K'`. -/
theorem mutate_reindex [Fintype K'] [DecidableEq K'] (e : K ≃ K') (s : ClusterSeed K F) (k : K) :
    (s.reindex e).mutate (e k) = (s.mutate k).reindex e := by
  refine ClusterSeed.ext (clusterTupleMutation_reindex e s.x s.B k) ?_
  have hB := matrixMutation_submatrix (row := Function.Embedding.refl K)
    (row' := Function.Embedding.refl K') (f := e.symm) (g := e.symm) e.symm.injective
    (fun _ ↦ rfl) s.B (e k)
  simpa using hB

/-- Iterated left-to-right seed mutation along a finite word `w : List K` of mutation
directions. -/
def mutateWord (s : ClusterSeed K F) (w : List K) : ClusterSeed K F :=
  w.foldl ClusterSeed.mutate s

/-- Definitional unfolding of `ClusterSeed.mutateWord`. -/
theorem mutateWord_def (s : ClusterSeed K F) (w : List K) :
    s.mutateWord w = w.foldl ClusterSeed.mutate s := rfl

/-- Mutating a `ClusterSeed` along the empty word leaves it unchanged. -/
@[simp, grind =]
theorem mutateWord_nil (s : ClusterSeed K F) : s.mutateWord [] = s := rfl

/-- Mutating along `k :: w` first mutates in direction `k` and then along `w`. -/
@[simp, grind =]
theorem mutateWord_cons (s : ClusterSeed K F) (k : K) (w : List K) :
    s.mutateWord (k :: w) = (s.mutate k).mutateWord w := rfl

/-- Mutating along a singleton word `[k]` agrees with `s.mutate k`. -/
@[simp, grind =]
theorem mutateWord_singleton (s : ClusterSeed K F) (k : K) :
    s.mutateWord [k] = s.mutate k := rfl

/-- Mutating along a concatenated word `w₁ ++ w₂` mutates along `w₁` and then along `w₂`. -/
@[simp, grind =]
theorem mutateWord_append (s : ClusterSeed K F) (w₁ w₂ : List K) :
    s.mutateWord (w₁ ++ w₂) = (s.mutateWord w₁).mutateWord w₂ := List.foldl_append

/-- Appending a single direction `k` to a mutation word `w` applies one further mutation in
direction `k`. -/
theorem mutateWord_concat (s : ClusterSeed K F) (w : List K) (k : K) :
    s.mutateWord (w ++ [k]) = (s.mutateWord w).mutate k := by
  rw [mutateWord_append, mutateWord_singleton]

/-- Word mutation commutes with reindexing along an equivalence `e : K ≃ K'`. -/
theorem mutateWord_reindex [Fintype K'] [DecidableEq K'] (e : K ≃ K') (s : ClusterSeed K F)
    (w : List K) :
    (s.reindex e).mutateWord (w.map e) = (s.mutateWord w).reindex e := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => simp only [List.map_cons, mutateWord_cons, mutate_reindex, ih]

end Mutate

end ClusterSeed

/-! ### 3. Exchange Relations, Diagonal Independence, and Seed Involutivity -/

section ExchangeAndInvolutivity

variable {K F : Type*} [Fintype K] [DecidableEq K] [Field F]

/-- The Fomin--Zelevinsky exchange relation for coefficient-free tuple mutation: when `x k ≠ 0`,
the product of the old and mutated `k`-th cluster variables equals the exchange binomial
`clusterExchangeBinomial x B k`. -/
theorem mul_clusterTupleMutation_same {x : K → F} (B : Matrix K K ℤ) {k : K} (hx : x k ≠ 0) :
    x k * clusterTupleMutation x B k k = clusterExchangeBinomial x B k := by
  rw [clusterTupleMutation_apply_same, mul_inv_cancel_left₀ hx]

/-- Right-multiplied form of the coefficient-free exchange relation. -/
theorem clusterTupleMutation_same_mul {x : K → F} (B : Matrix K K ℤ) {k : K} (hx : x k ≠ 0) :
    clusterTupleMutation x B k k * x k = clusterExchangeBinomial x B k := by
  rw [mul_comm, mul_clusterTupleMutation_same B hx]

/-- The Fomin--Zelevinsky exchange relation for weighted tuple mutation: when `x k ≠ 0`,
multiplying `x k` by the mutated `k`-th coordinate recovers
`weightedExchangeBinomial pPos pNeg x B k`. -/
theorem mul_weightedClusterTupleMutation_same (pPos pNeg : F) {x : K → F} (B : Matrix K K ℤ)
    {k : K} (hx : x k ≠ 0) :
    x k * weightedClusterTupleMutation pPos pNeg x B k k =
      weightedExchangeBinomial pPos pNeg x B k := by
  rw [weightedClusterTupleMutation_apply_same, mul_inv_cancel_left₀ hx]

/-- Right-multiplied form of the weighted exchange relation. -/
theorem weightedClusterTupleMutation_same_mul (pPos pNeg : F) {x : K → F} (B : Matrix K K ℤ)
    {k : K} (hx : x k ≠ 0) :
    weightedClusterTupleMutation pPos pNeg x B k k * x k =
      weightedExchangeBinomial pPos pNeg x B k := by
  rw [mul_comm, mul_weightedClusterTupleMutation_same pPos pNeg B hx]

/-- When `B k k = 0`, the positive cluster monomial at the weighted-mutated tuple and mutated
matrix in direction `k` equals the original negative cluster monomial. -/
theorem clusterPosMonomial_weightedClusterTupleMutation_same (pPos pNeg : F) (x : K → F)
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) :
    clusterPosMonomial (weightedClusterTupleMutation pPos pNeg x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = clusterNegMonomial x B k := by
  rw [clusterPosMonomial_matrixMutation_same]
  exact clusterNegMonomial_congr_of_diag_eq_zero hB fun _ hi ↦
    weightedClusterTupleMutation_apply_of_ne pPos pNeg x B hi

/-- When `B k k = 0`, the negative cluster monomial at the weighted-mutated tuple and mutated
matrix in direction `k` equals the original positive cluster monomial. -/
theorem clusterNegMonomial_weightedClusterTupleMutation_same (pPos pNeg : F) (x : K → F)
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) :
    clusterNegMonomial (weightedClusterTupleMutation pPos pNeg x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = clusterPosMonomial x B k := by
  rw [clusterNegMonomial_matrixMutation_same]
  exact clusterPosMonomial_congr_of_diag_eq_zero hB fun _ hi ↦
    weightedClusterTupleMutation_apply_of_ne pPos pNeg x B hi

/-- When `B k k = 0` and the coefficient weights `pPos` and `pNeg` swap (as occurs under
`y'_k = y_k⁻¹` for normalized semifield ratios), the weighted exchange binomial is invariant under
mutation in direction `k`. -/
theorem weightedExchangeBinomial_weightedClusterTupleMutation_same (pPos pNeg : F) (x : K → F)
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) :
    weightedExchangeBinomial pNeg pPos (weightedClusterTupleMutation pPos pNeg x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k =
      weightedExchangeBinomial pPos pNeg x B k := by
  rw [weightedExchangeBinomial_def,
    clusterPosMonomial_weightedClusterTupleMutation_same pPos pNeg x hB,
    clusterNegMonomial_weightedClusterTupleMutation_same pPos pNeg x hB, add_comm,
    ← weightedExchangeBinomial_def]

/-- When `B k k = 0`, the positive cluster monomial at the mutated seed in direction `k` equals
the original negative cluster monomial. -/
theorem clusterPosMonomial_clusterTupleMutation_same (x : K → F) {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) :
    clusterPosMonomial (clusterTupleMutation x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = clusterNegMonomial x B k := by
  simpa using clusterPosMonomial_weightedClusterTupleMutation_same (1 : F) 1 x hB

/-- When `B k k = 0`, the negative cluster monomial at the mutated seed in direction `k` equals
the original positive cluster monomial. -/
theorem clusterNegMonomial_clusterTupleMutation_same (x : K → F) {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) :
    clusterNegMonomial (clusterTupleMutation x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = clusterPosMonomial x B k := by
  simpa using clusterNegMonomial_weightedClusterTupleMutation_same (1 : F) 1 x hB

/-- When `B k k = 0`, the coefficient-free exchange binomial in direction `k` is preserved by
mutating both `x` and `B` in direction `k`. -/
theorem clusterExchangeBinomial_clusterTupleMutation_same (x : K → F) {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) :
    clusterExchangeBinomial (clusterTupleMutation x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = clusterExchangeBinomial x B k := by
  simpa using weightedExchangeBinomial_weightedClusterTupleMutation_same (1 : F) 1 x hB

/-- Involutivity of weighted cluster tuple mutation under swapped weights `(pNeg, pPos)`: if
`B k k = 0`, `x k ≠ 0`, and `weightedExchangeBinomial pPos pNeg x B k ≠ 0`, mutating twice in
direction `k` recovers `x`. -/
theorem weightedClusterTupleMutation_weightedClusterTupleMutation (pPos pNeg : F) {x : K → F}
    {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) (hx : x k ≠ 0)
    (hE : weightedExchangeBinomial pPos pNeg x B k ≠ 0) :
    weightedClusterTupleMutation pNeg pPos (weightedClusterTupleMutation pPos pNeg x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = x := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [weightedClusterTupleMutation_apply, ↓reduceIte,
      weightedExchangeBinomial_weightedClusterTupleMutation_same pPos pNeg x hB]
    have hx' : (x i)⁻¹ * weightedExchangeBinomial pPos pNeg x B i ≠ 0 :=
      mul_ne_zero (inv_ne_zero hx) hE
    rw [inv_mul_eq_iff_eq_mul₀ hx', mul_right_comm, inv_mul_cancel₀ hx, one_mul]
  · simp [hik]

/-- Involutivity of coefficient-free cluster tuple mutation: if `B k k = 0`, `x k ≠ 0`, and
`clusterExchangeBinomial x B k ≠ 0`, mutating twice in direction `k` recovers `x`. -/
theorem clusterTupleMutation_clusterTupleMutation {x : K → F} {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (hx : x k ≠ 0) (hE : clusterExchangeBinomial x B k ≠ 0) :
    clusterTupleMutation (clusterTupleMutation x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = x := by
  simpa using weightedClusterTupleMutation_weightedClusterTupleMutation (1 : F) 1 hB hx
    (by simpa using hE)

namespace ClusterSeed

/-- Exchange relation for a labeled cluster seed: when `s.x k ≠ 0`, the product of the old and
mutated `k`-th cluster variables equals `clusterExchangeBinomial s.x s.B k`. -/
theorem mul_mutate_x_same {s : ClusterSeed K F} {k : K} (hx : s.x k ≠ 0) :
    s.x k * (s.mutate k).x k = clusterExchangeBinomial s.x s.B k :=
  mul_clusterTupleMutation_same s.B hx

/-- Right-multiplied exchange relation for a labeled cluster seed. -/
theorem mutate_x_same_mul {s : ClusterSeed K F} {k : K} (hx : s.x k ≠ 0) :
    (s.mutate k).x k * s.x k = clusterExchangeBinomial s.x s.B k :=
  clusterTupleMutation_same_mul s.B hx

/-- Involutivity of cluster seed mutation: when `s.B k k = 0`, `s.x k ≠ 0`, and
`clusterExchangeBinomial s.x s.B k ≠ 0`, mutating `s` twice in direction `k` recovers `s`. -/
theorem mutate_mutate {s : ClusterSeed K F} {k : K} (hB : s.B k k = 0) (hx : s.x k ≠ 0)
    (hE : clusterExchangeBinomial s.x s.B k ≠ 0) :
    (s.mutate k).mutate k = s :=
  ClusterSeed.ext (clusterTupleMutation_clusterTupleMutation hB hx hE)
    (matrixMutation_matrixMutation (Function.Embedding.refl K) s.B k)

/-- Involutivity of cluster seed mutation when `s.B` admits a skew-symmetrizer `d : K → ℤ`. -/
theorem mutate_mutate_of_isSkewSymmetrizer {s : ClusterSeed K F} {d : K → ℤ} {k : K}
    (hd : s.B.IsSkewSymmetrizer d) (hx : s.x k ≠ 0)
    (hE : clusterExchangeBinomial s.x s.B k ≠ 0) :
    (s.mutate k).mutate k = s :=
  s.mutate_mutate (hd.apply_self k) hx hE

/-- Skew-symmetrizers of `s.B` are preserved by `ClusterSeed.mutate`. -/
theorem isSkewSymmetrizer_mutate {s : ClusterSeed K F} {d : K → ℤ}
    (hd : s.B.IsSkewSymmetrizer d) (k : K) :
    (s.mutate k).B.IsSkewSymmetrizer d :=
  hd.matrixMutation k

/-- Skew-symmetrizers of `s.B` are preserved by `ClusterSeed.mutateWord` along any finite word. -/
theorem isSkewSymmetrizer_mutateWord {s : ClusterSeed K F} {d : K → ℤ}
    (hd : s.B.IsSkewSymmetrizer d) (w : List K) :
    (s.mutateWord w).B.IsSkewSymmetrizer d := by
  induction w generalizing s with
  | nil => exact hd
  | cons k w ih => exact ih (s.isSkewSymmetrizer_mutate hd k)

end ClusterSeed

end ExchangeAndInvolutivity

/-! ### 4. Positivity Preservation and Unconditional Involutivity in Ordered Fields -/

section OrderedField

variable {K F : Type*} [Fintype K] [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- If all coordinates of `x : K → F` are positive, then `clusterPosMonomial x B k` is positive. -/
theorem clusterPosMonomial_pos {x : K → F} (B : Matrix K K ℤ) (k : K) (hx : ∀ i, 0 < x i) :
    0 < clusterPosMonomial x B k :=
  Finset.prod_pos fun i _ ↦ pow_pos (hx i) _

/-- If all coordinates of `x : K → F` are positive, then `clusterNegMonomial x B k` is positive. -/
theorem clusterNegMonomial_pos {x : K → F} (B : Matrix K K ℤ) (k : K) (hx : ∀ i, 0 < x i) :
    0 < clusterNegMonomial x B k :=
  Finset.prod_pos fun i _ ↦ pow_pos (hx i) _

/-- If all coordinates of `x : K → F` are positive, then `clusterExchangeBinomial x B k` is
strictly positive. -/
theorem clusterExchangeBinomial_pos {x : K → F} (B : Matrix K K ℤ) (k : K) (hx : ∀ i, 0 < x i) :
    0 < clusterExchangeBinomial x B k :=
  add_pos (clusterPosMonomial_pos B k hx) (clusterNegMonomial_pos B k hx)

/-- If all coordinates of `x : K → F` are positive, then `clusterExchangeBinomial x B k ≠ 0`. -/
theorem clusterExchangeBinomial_ne_zero_of_pos {x : K → F} (B : Matrix K K ℤ) (k : K)
    (hx : ∀ i, 0 < x i) : clusterExchangeBinomial x B k ≠ 0 :=
  (clusterExchangeBinomial_pos B k hx).ne'

/-- If `0 < pPos`, `0 < pNeg`, and all coordinates of `x : K → F` are positive, then
`weightedExchangeBinomial pPos pNeg x B k` is strictly positive. -/
theorem weightedExchangeBinomial_pos {pPos pNeg : F} {x : K → F} (B : Matrix K K ℤ) (k : K)
    (hpPos : 0 < pPos) (hpNeg : 0 < pNeg) (hx : ∀ i, 0 < x i) :
    0 < weightedExchangeBinomial pPos pNeg x B k :=
  add_pos (mul_pos hpPos (clusterPosMonomial_pos B k hx))
    (mul_pos hpNeg (clusterNegMonomial_pos B k hx))

variable [DecidableEq K]

/-- Weighted cluster tuple mutation preserves strict positivity of all cluster coordinates whenever
`0 < pPos` and `0 < pNeg`. -/
theorem weightedClusterTupleMutation_pos {pPos pNeg : F} {x : K → F} (B : Matrix K K ℤ) (k : K)
    (hpPos : 0 < pPos) (hpNeg : 0 < pNeg) (hx : ∀ i, 0 < x i) (i : K) :
    0 < weightedClusterTupleMutation pPos pNeg x B k i := by
  by_cases hik : i = k
  · subst hik
    rw [weightedClusterTupleMutation_apply_same]
    exact mul_pos (inv_pos.mpr (hx i)) (weightedExchangeBinomial_pos B i hpPos hpNeg hx)
  · rw [weightedClusterTupleMutation_apply_of_ne pPos pNeg x B hik]
    exact hx i

/-- Cluster tuple mutation preserves strict positivity of all cluster coordinates. -/
theorem clusterTupleMutation_pos {x : K → F} (B : Matrix K K ℤ) (k : K) (hx : ∀ i, 0 < x i)
    (i : K) : 0 < clusterTupleMutation x B k i := by
  simpa using weightedClusterTupleMutation_pos B k zero_lt_one zero_lt_one hx i

/-- Over a linearly ordered field, `weightedClusterTupleMutation` is unconditionally involutive at
any zero-diagonal pivot `B k k = 0` for positive weights `0 < pPos`, `0 < pNeg` and positive
tuples `∀ i, 0 < x i`. -/
theorem weightedClusterTupleMutation_weightedClusterTupleMutation_of_pos {pPos pNeg : F}
    {x : K → F} {B : Matrix K K ℤ} {k : K} (hB : B k k = 0) (hpPos : 0 < pPos) (hpNeg : 0 < pNeg)
    (hx : ∀ i, 0 < x i) :
    weightedClusterTupleMutation pNeg pPos (weightedClusterTupleMutation pPos pNeg x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = x :=
  weightedClusterTupleMutation_weightedClusterTupleMutation pPos pNeg hB (hx k).ne'
    (weightedExchangeBinomial_pos B k hpPos hpNeg hx).ne'

/-- Over a linearly ordered field, `clusterTupleMutation` is unconditionally involutive at any
zero-diagonal pivot `B k k = 0` for positive tuples `∀ i, 0 < x i`. -/
theorem clusterTupleMutation_clusterTupleMutation_of_pos {x : K → F} {B : Matrix K K ℤ} {k : K}
    (hB : B k k = 0) (hx : ∀ i, 0 < x i) :
    clusterTupleMutation (clusterTupleMutation x B k)
      (matrixMutation (Function.Embedding.refl K) B k) k = x := by
  simpa using weightedClusterTupleMutation_weightedClusterTupleMutation_of_pos hB
    zero_lt_one zero_lt_one hx

namespace ClusterSeed

/-- Single-step seed mutation preserves strict positivity of all cluster variables. -/
theorem mutate_x_pos {s : ClusterSeed K F} (k : K) (hx : ∀ i, 0 < s.x i) (i : K) :
    0 < (s.mutate k).x i :=
  clusterTupleMutation_pos s.B k hx i

/-- Word mutation along any finite sequence `w : List K` preserves strict positivity of all
cluster variables. -/
theorem mutateWord_x_pos {s : ClusterSeed K F} (w : List K) (hx : ∀ i, 0 < s.x i) (i : K) :
    0 < (s.mutateWord w).x i := by
  induction w generalizing s with
  | nil => exact hx i
  | cons k w ih => exact ih (s.mutate_x_pos k hx)

/-- Over a linearly ordered field, seed mutation in direction `k` is unconditionally involutive
whenever `s.B k k = 0` and all coordinates of `s.x` are strictly positive. -/
theorem mutate_mutate_of_pos {s : ClusterSeed K F} {k : K} (hB : s.B k k = 0)
    (hx : ∀ i, 0 < s.x i) :
    (s.mutate k).mutate k = s :=
  s.mutate_mutate hB (hx k).ne' (clusterExchangeBinomial_ne_zero_of_pos s.B k hx)

/-- Over a linearly ordered field, seed mutation in direction `k` is unconditionally involutive
whenever `s.B` is skew-symmetrizable and all coordinates of `s.x` are strictly positive. -/
theorem mutate_mutate_of_isSkewSymmetrizer_of_pos {s : ClusterSeed K F} {d : K → ℤ} {k : K}
    (hd : s.B.IsSkewSymmetrizer d) (hx : ∀ i, 0 < s.x i) :
    (s.mutate k).mutate k = s :=
  s.mutate_mutate_of_pos (hd.apply_self k) hx

/-- Along any mutation word `u ++ k :: k :: v`, adjacent equal steps `k :: k` cancel whenever
`s.B` is skew-symmetrizable and `s.x` has strictly positive coordinates. -/
theorem mutateWord_append_cons_cons_of_isSkewSymmetrizer_of_pos {s : ClusterSeed K F} {d : K → ℤ}
    (hd : s.B.IsSkewSymmetrizer d) (hx : ∀ i, 0 < s.x i) (u : List K) (k : K) (v : List K) :
    s.mutateWord (u ++ k :: k :: v) = s.mutateWord (u ++ v) := by
  rw [mutateWord_append, mutateWord_cons, mutateWord_cons,
    mutate_mutate_of_isSkewSymmetrizer_of_pos (s.isSkewSymmetrizer_mutateWord hd u)
      (s.mutateWord_x_pos u hx),
    ← mutateWord_append]

end ClusterSeed

end OrderedField

/-! ### 5. Concrete Rank-Two Witnesses and Sharpness of the Zero-Diagonal Hypothesis -/

section Witnesses

/-- The canonical rank-two $A_2$ skew-symmetric integer exchange matrix
$\bigl(\begin{smallmatrix} 0 & 1 \\ -1 & 0 \end{smallmatrix}\bigr)$ on `Fin 2`. -/
def a2ExchangeMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional unfolding of `a2ExchangeMatrix`. -/
theorem a2ExchangeMatrix_def :
    a2ExchangeMatrix =
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- Entrywise formula for `a2ExchangeMatrix`. -/
@[simp, grind =]
theorem a2ExchangeMatrix_apply (i j : Fin 2) :
    a2ExchangeMatrix i j =
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- `a2ExchangeMatrix` is skew-symmetrized by the constant family `fun _ ↦ 1`. -/
theorem isSkewSymmetrizer_a2ExchangeMatrix :
    a2ExchangeMatrix.IsSkewSymmetrizer (fun _ ↦ 1) where
  pos _ := zero_lt_one
  mul_apply i j := by fin_cases i <;> fin_cases j <;> decide

/-- A concrete positive rational cluster seed on `Fin 2` with initial cluster variables `(2, 3)`
and exchange matrix `a2ExchangeMatrix`. -/
def finTwoPositiveRatSeed : ClusterSeed (Fin 2) ℚ where
  x := fun i ↦ if i = 0 then 2 else 3
  B := a2ExchangeMatrix

/-- Definitional unfolding of `finTwoPositiveRatSeed`. -/
theorem finTwoPositiveRatSeed_def :
    finTwoPositiveRatSeed = ⟨fun i ↦ if i = 0 then 2 else 3, a2ExchangeMatrix⟩ := rfl

/-- All coordinates of `finTwoPositiveRatSeed` are strictly positive. -/
theorem finTwoPositiveRatSeed_x_pos (i : Fin 2) : 0 < finTwoPositiveRatSeed.x i := by
  fin_cases i <;> decide

/-- Mutating `finTwoPositiveRatSeed` in direction `1` actively replaces `x 1 = 3` by
`(2 + 1) / 3 = 1`. -/
theorem mutate_finTwoPositiveRatSeed_one_x_one :
    (finTwoPositiveRatSeed.mutate 1).x 1 = 1 := by
  have hpos : clusterPosMonomial finTwoPositiveRatSeed.x finTwoPositiveRatSeed.B 1 = 2 := by
    rw [clusterPosMonomial_def, Fin.prod_univ_two]
    change (2 : ℚ) ^ (1 : ℤ)⁺.toNat * (3 : ℚ) ^ (0 : ℤ)⁺.toNat = 2
    norm_num
  have hneg : clusterNegMonomial finTwoPositiveRatSeed.x finTwoPositiveRatSeed.B 1 = 1 := by
    rw [clusterNegMonomial_def, Fin.prod_univ_two]
    change (2 : ℚ) ^ (1 : ℤ)⁻.toNat * (3 : ℚ) ^ (0 : ℤ)⁻.toNat = 1
    norm_num
  rw [ClusterSeed.mutate_x_same, clusterExchangeBinomial_def, hpos, hneg]
  change (3 : ℚ)⁻¹ * (2 + 1) = 1
  norm_num

/-- `finTwoPositiveRatSeed` is involutive in every direction `k : Fin 2`. -/
@[simp, grind =]
theorem mutate_mutate_finTwoPositiveRatSeed (k : Fin 2) :
    (finTwoPositiveRatSeed.mutate k).mutate k = finTwoPositiveRatSeed :=
  finTwoPositiveRatSeed.mutate_mutate_of_isSkewSymmetrizer_of_pos
    isSkewSymmetrizer_a2ExchangeMatrix finTwoPositiveRatSeed_x_pos

/-- The rank-two integer matrix on `Fin 2` with `1` at `(0, 0)` and `0` elsewhere, used to
demonstrate sharpness of the zero-diagonal hypothesis `B k k = 0` for seed mutation
involutivity. -/
def finTwoDiagOneMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `finTwoDiagOneMatrix`. -/
theorem finTwoDiagOneMatrix_def :
    finTwoDiagOneMatrix = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- Entrywise formula for `finTwoDiagOneMatrix`. -/
@[simp, grind =]
theorem finTwoDiagOneMatrix_apply (i j : Fin 2) :
    finTwoDiagOneMatrix i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

/-- A rational cluster seed on `Fin 2` with positive coordinates `(2, 2)` and non-zero-diagonal
matrix `finTwoDiagOneMatrix`. -/
def finTwoDiagOneRatSeed : ClusterSeed (Fin 2) ℚ where
  x := fun _ ↦ 2
  B := finTwoDiagOneMatrix

/-- Definitional unfolding of `finTwoDiagOneRatSeed`. -/
theorem finTwoDiagOneRatSeed_def :
    finTwoDiagOneRatSeed = ⟨fun _ ↦ 2, finTwoDiagOneMatrix⟩ := rfl

/-- All coordinates of `finTwoDiagOneRatSeed` are strictly positive. -/
theorem finTwoDiagOneRatSeed_x_pos (i : Fin 2) : 0 < finTwoDiagOneRatSeed.x i := by
  change (0 : ℚ) < 2
  norm_num

/-- At `finTwoDiagOneRatSeed`, the first mutation in direction `0` sends `x 0 = 2` to `3 / 2`. -/
theorem mutate_finTwoDiagOneRatSeed_x_zero :
    (finTwoDiagOneRatSeed.mutate 0).x 0 = 3 / 2 := by
  have hpos : clusterPosMonomial finTwoDiagOneRatSeed.x finTwoDiagOneRatSeed.B 0 = 2 := by
    rw [clusterPosMonomial_def, Fin.prod_univ_two]
    change (2 : ℚ) ^ (1 : ℤ)⁺.toNat * (2 : ℚ) ^ (0 : ℤ)⁺.toNat = 2
    norm_num
  have hneg : clusterNegMonomial finTwoDiagOneRatSeed.x finTwoDiagOneRatSeed.B 0 = 1 := by
    rw [clusterNegMonomial_def, Fin.prod_univ_two]
    change (2 : ℚ) ^ (1 : ℤ)⁻.toNat * (2 : ℚ) ^ (0 : ℤ)⁻.toNat = 1
    norm_num
  rw [ClusterSeed.mutate_x_same, clusterExchangeBinomial_def, hpos, hneg]
  change (2 : ℚ)⁻¹ * (2 + 1) = 3 / 2
  norm_num

/-- At `finTwoDiagOneRatSeed`, mutating twice in direction `0` sends `x 0 = 2` to `5 / 3 ≠ 2`. -/
theorem mutate_mutate_finTwoDiagOneRatSeed_x_zero :
    ((finTwoDiagOneRatSeed.mutate 0).mutate 0).x 0 = 5 / 3 := by
  have hB00 : (finTwoDiagOneRatSeed.mutate 0).B 0 0 = -1 := by simp [finTwoDiagOneRatSeed]
  have hB10 : (finTwoDiagOneRatSeed.mutate 0).B 1 0 = 0 := by simp [finTwoDiagOneRatSeed]
  have hpos : clusterPosMonomial (finTwoDiagOneRatSeed.mutate 0).x
      (finTwoDiagOneRatSeed.mutate 0).B 0 = 1 := by
    rw [clusterPosMonomial_def, Fin.prod_univ_two, hB00, hB10]
    norm_num
  have hneg : clusterNegMonomial (finTwoDiagOneRatSeed.mutate 0).x
      (finTwoDiagOneRatSeed.mutate 0).B 0 = 3 / 2 := by
    rw [clusterNegMonomial_def, Fin.prod_univ_two, hB00, hB10, mutate_finTwoDiagOneRatSeed_x_zero]
    norm_num
  rw [ClusterSeed.mutate_x_same, clusterExchangeBinomial_def,
    mutate_finTwoDiagOneRatSeed_x_zero, hpos, hneg]
  norm_num

/-- Because `finTwoDiagOneRatSeed.B 0 0 = 1 ≠ 0`, mutating `finTwoDiagOneRatSeed` twice in
direction `0` does not recover `finTwoDiagOneRatSeed`. -/
theorem mutate_mutate_finTwoDiagOneRatSeed_ne_self :
    (finTwoDiagOneRatSeed.mutate 0).mutate 0 ≠ finTwoDiagOneRatSeed := by
  intro h
  have hx0 : ((finTwoDiagOneRatSeed.mutate 0).mutate 0).x 0 = finTwoDiagOneRatSeed.x 0 :=
    congr_fun (congr_arg ClusterSeed.x h) 0
  rw [mutate_mutate_finTwoDiagOneRatSeed_x_zero] at hx0
  change (5 / 3 : ℚ) = 2 at hx0
  norm_num at hx0

/-- Sharpness witness for `ClusterSeed.mutate_mutate`: on `Fin 2` over `ℚ`, there exists a cluster
seed with strictly positive coordinates (hence `s.x k ≠ 0` and
`clusterExchangeBinomial s.x s.B k ≠ 0`) with `s.B k k ≠ 0` and `(s.mutate k).mutate k ≠ s`. -/
theorem exists_clusterSeed_mutate_mutate_ne_self :
    ∃ (s : ClusterSeed (Fin 2) ℚ) (k : Fin 2),
      (∀ i, 0 < s.x i) ∧
      clusterExchangeBinomial s.x s.B k ≠ 0 ∧
      s.B k k ≠ 0 ∧
      (s.mutate k).mutate k ≠ s :=
  ⟨finTwoDiagOneRatSeed, 0, finTwoDiagOneRatSeed_x_pos,
    clusterExchangeBinomial_ne_zero_of_pos _ 0 finTwoDiagOneRatSeed_x_pos,
    by decide, mutate_mutate_finTwoDiagOneRatSeed_ne_self⟩

end Witnesses

end TauCeti
