module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Per-Graph and Disjoint-Batch Graph Normalization

This module develops the mathematical foundations of per-graph and batch-wide normalization
for scalar vertex signals across batches of disjoint graphs of either uniform or variable
vertex counts:

1. **Per-graph normalization (`perGraphMean`, `perGraphVariance`, `perGraphNormalize`)**:
   empirical vertex mean and variance on a single `n`-vertex graph, zero-mean and unit-variance
   standardization identities when `0 < perGraphVariance x`, constant-vector variance
   characterization (`perGraphVariance_eq_zero_iff`), and invariance under batch embedding
   (`perGraphNormalize_batch_independent`).
2. **Variable-size disjoint-batch normalization (`batchTotalVertices`, `disjointBatchMean`,
   `disjointBatchVariance`, `disjointBatchNormalize`)**: batch-wide empirical mean and variance
   over a batch of `B` disjoint graphs with vertex counts `size : Fin B → ℕ`, together with the
   exact **Weighted Law of Total Variance Decomposition**
   (`disjointBatchMean_eq_weighted_perGraphMean`, `disjointBatchVariance_eq_within_add_between`)
   splitting total batch variance into size-weighted within-graph variance plus size-weighted
   between-graph variance of graph means.
3. **Uniform-size specialization, single-graph coincidence, and separation witness**:
   specialization to uniform `n`-vertex graphs (`uniformBatchMean`, `uniformBatchVariance`,
   `uniformBatchNormalize`), exact single-graph (`B = 1`) coincidence (`disjointBatchMean_single`,
   `disjointBatchVariance_single`, `disjointBatchNormalize_single`), equality of batch and
   per-graph statistics under uniform per-graph moments
   (`disjointBatchMean_eq_of_uniform_moments`, `disjointBatchVariance_eq_of_uniform_moments`,
   `disjointBatchNormalize_eq_perGraphNormalize_of_uniform_moments`), and a non-degenerate
   `2`-graph variable-size witness (`exists_disjointBatchNormalize_ne_perGraphNormalize`)
   showing that batch-wide and per-graph normalization differ under inter-graph mean shift.

## Main declarations

- **Per-graph normalization**: `NeuralNetwork.perGraphMean`, `NeuralNetwork.perGraphVariance`,
  `NeuralNetwork.perGraphVariance_nonneg`, `NeuralNetwork.perGraphVariance_eq_zero_iff`,
  `NeuralNetwork.sum_sub_perGraphMean_eq_zero`, `NeuralNetwork.perGraphNormalize`,
  `NeuralNetwork.perGraphMean_perGraphNormalize`,
  `NeuralNetwork.perGraphVariance_perGraphNormalize`,
  `NeuralNetwork.perGraphNormalize_batch_independent` (with `_def` / `_apply` API).
- **Disjoint-batch normalization & total variance**: `NeuralNetwork.batchTotalVertices`,
  `NeuralNetwork.disjointBatchMean`, `NeuralNetwork.disjointBatchVariance`,
  `NeuralNetwork.disjointBatchVariance_nonneg`, `NeuralNetwork.disjointBatchNormalize`,
  `NeuralNetwork.disjointBatchMean_eq_weighted_perGraphMean`,
  `NeuralNetwork.disjointBatchVariance_eq_within_add_between`,
  `NeuralNetwork.disjointBatchMean_single`, `NeuralNetwork.disjointBatchVariance_single`,
  `NeuralNetwork.disjointBatchNormalize_single` (with `_def` / `_apply` API).
- **Uniform-size specialization, uniform moments & witness**: `NeuralNetwork.uniformBatchMean`,
  `NeuralNetwork.uniformBatchVariance`, `NeuralNetwork.uniformBatchNormalize`,
  `NeuralNetwork.uniformBatchMean_eq_disjointBatchMean`,
  `NeuralNetwork.uniformBatchVariance_eq_disjointBatchVariance`,
  `NeuralNetwork.uniformBatchNormalize_eq_disjointBatchNormalize`,
  `NeuralNetwork.disjointBatchMean_eq_of_uniform_moments`,
  `NeuralNetwork.disjointBatchVariance_eq_of_uniform_moments`,
  `NeuralNetwork.disjointBatchNormalize_eq_perGraphNormalize_of_uniform_moments`,
  `NeuralNetwork.uniformBatchNormalize_eq_perGraphNormalize_of_uniform_moments`,
  `NeuralNetwork.exists_disjointBatchNormalize_ne_perGraphNormalize` (with `_def` / `_apply` API).

## References

* Julian Suk, Christoph Brune, Jelmer M. Wolterink, *SE(3) symmetry lets graph neural networks
  learn arterial velocity estimation from small datasets*, arXiv:2302.08780 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace NeuralNetwork

section PerGraph

/-- Empirical vertex mean `(∑ j : Fin n, x j) / (n : ℝ)` of a scalar signal on an
`n`-vertex graph (`0` when `n = 0`). -/
noncomputable def perGraphMean {n : ℕ} (x : Fin n → ℝ) : ℝ := (∑ j : Fin n, x j) / (n : ℝ)

/-- Unfolded definition of `NeuralNetwork.perGraphMean`. -/
theorem perGraphMean_def {n : ℕ} (x : Fin n → ℝ) :
    perGraphMean x = (∑ j : Fin n, x j) / (n : ℝ) := rfl

/-- Empirical vertex variance `(∑ j : Fin n, (x j - perGraphMean x) ^ 2) / (n : ℝ)` of a
scalar signal on an `n`-vertex graph (`0` when `n = 0`). -/
noncomputable def perGraphVariance {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ j : Fin n, (x j - perGraphMean x) ^ 2) / (n : ℝ)

/-- Unfolded definition of `NeuralNetwork.perGraphVariance`. -/
theorem perGraphVariance_def {n : ℕ} (x : Fin n → ℝ) :
    perGraphVariance x = (∑ j : Fin n, (x j - perGraphMean x) ^ 2) / (n : ℝ) := rfl

/-- Empirical per-graph variance is always nonnegative. -/
theorem perGraphVariance_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ perGraphVariance x := by
  rw [perGraphVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)

private lemma sum_perGraphMean_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    (∑ _j : Fin n, perGraphMean x) = ∑ j : Fin n, x j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, perGraphMean_def, mul_div_cancel₀ _ hn0]

private lemma sum_sq_sub_perGraphMean_eq {n : ℕ} (x : Fin n → ℝ) :
    ∑ j : Fin n, (x j - perGraphMean x) ^ 2 = (n : ℝ) * perGraphVariance x := by
  by_cases hn : n = 0
  · subst hn; simp [perGraphVariance_def]
  · rw [perGraphVariance_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- Centering property: the sum of deviations from `perGraphMean x` vanishes on any nonempty
graph (`0 < n`). -/
theorem sum_sub_perGraphMean_eq_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ j : Fin n, (x j - perGraphMean x) = 0 := by
  rw [Finset.sum_sub_distrib, sum_perGraphMean_eq hn x, sub_self]

/-- On a nonempty graph (`0 < n`), `perGraphVariance x = 0` if and only if every vertex takes
the mean value `perGraphMean x`. -/
theorem perGraphVariance_eq_zero_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    perGraphVariance x = 0 ↔ ∀ j : Fin n, x j = perGraphMean x := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [perGraphVariance_def, div_eq_zero_iff]
  constructor
  · rintro (hsum | hzero)
    · have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), (x j - perGraphMean x) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j - perGraphMean x)).mp hsum
      intro j
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hmem j (Finset.mem_univ j)))
    · exact absurd hzero hnPos.ne'
  · intro hconst
    left
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hconst j, sub_self, sq_eq_zero_iff]

/-- Per-graph standardization `(x j - perGraphMean x) / Real.sqrt (perGraphVariance x)`. -/
noncomputable def perGraphNormalize {n : ℕ} (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  (x j - perGraphMean x) / Real.sqrt (perGraphVariance x)

/-- Function-valued definitional expansion of `NeuralNetwork.perGraphNormalize`. -/
theorem perGraphNormalize_def {n : ℕ} (x : Fin n → ℝ) :
    perGraphNormalize x = fun j ↦ (x j - perGraphMean x) / Real.sqrt (perGraphVariance x) := rfl

/-- Pointwise definitional expansion of `NeuralNetwork.perGraphNormalize`. -/
@[simp, grind =]
theorem perGraphNormalize_apply {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    perGraphNormalize x j = (x j - perGraphMean x) / Real.sqrt (perGraphVariance x) := rfl

/-- Whenever `0 < n`, `perGraphNormalize x` has exact zero mean. -/
theorem perGraphMean_perGraphNormalize {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    perGraphMean (perGraphNormalize x) = 0 := by
  rw [perGraphMean_def]
  simp only [perGraphNormalize_apply, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_sub_perGraphMean_eq_zero hn x, zero_mul, zero_mul]

/-- Whenever `0 < perGraphVariance x`, `perGraphNormalize x` has exact unit variance. -/
theorem perGraphVariance_perGraphNormalize {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hvar : 0 < perGraphVariance x) :
    perGraphVariance (perGraphNormalize x) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [perGraphVariance_def, perGraphMean_perGraphNormalize hn x]
  have hsq : ∀ j : Fin n,
      (perGraphNormalize x j - 0) ^ 2 = (x j - perGraphMean x) ^ 2 / perGraphVariance x := by
    intro j; rw [sub_zero, perGraphNormalize_apply, div_pow, Real.sq_sqrt hvar.le]
  simp_rw [hsq, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_sq_sub_perGraphMean_eq x]
  field_simp [hn0, hvar.ne']

/-- Per-graph normalization of graph `g` depends only on `x g`, remaining completely
invariant under arbitrary changes to the remaining graphs in a batch. -/
theorem perGraphNormalize_batch_independent {B : ℕ} {size : Fin B → ℕ}
    (x y : ∀ g : Fin B, Fin (size g) → ℝ) (g : Fin B) (hxy : x g = y g) :
    perGraphNormalize (x g) = perGraphNormalize (y g) := by rw [hxy]

end PerGraph

section DisjointBatch

/-- Total vertex count `∑ g : Fin B, size g` across a batch of `B` disjoint graphs. -/
def batchTotalVertices {B : ℕ} (size : Fin B → ℕ) : ℕ := ∑ g : Fin B, size g

/-- Unfolded definition of `NeuralNetwork.batchTotalVertices`. -/
theorem batchTotalVertices_def {B : ℕ} (size : Fin B → ℕ) :
    batchTotalVertices size = ∑ g : Fin B, size g := rfl

/-- Batch-wide empirical vertex mean over `B` disjoint graphs of vertex counts `size g`. -/
noncomputable def disjointBatchMean {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) : ℝ :=
  (∑ g : Fin B, ∑ j : Fin (size g), x g j) / (batchTotalVertices size : ℝ)

/-- Unfolded definition of `NeuralNetwork.disjointBatchMean`. -/
theorem disjointBatchMean_def {B : ℕ} {size : Fin B → ℕ} (x : ∀ g : Fin B, Fin (size g) → ℝ) :
    disjointBatchMean x =
      (∑ g : Fin B, ∑ j : Fin (size g), x g j) / (batchTotalVertices size : ℝ) := rfl

/-- Batch-wide empirical vertex variance over `B` disjoint graphs of vertex counts `size g`. -/
noncomputable def disjointBatchVariance {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) : ℝ :=
  (∑ g : Fin B, ∑ j : Fin (size g), (x g j - disjointBatchMean x) ^ 2) /
    (batchTotalVertices size : ℝ)

/-- Unfolded definition of `NeuralNetwork.disjointBatchVariance`. -/
theorem disjointBatchVariance_def {B : ℕ} {size : Fin B → ℕ} (x : ∀ g : Fin B, Fin (size g) → ℝ) :
    disjointBatchVariance x =
      (∑ g : Fin B, ∑ j : Fin (size g), (x g j - disjointBatchMean x) ^ 2) /
        (batchTotalVertices size : ℝ) := rfl

/-- Disjoint-batch empirical variance is always nonnegative. -/
theorem disjointBatchVariance_nonneg {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) : 0 ≤ disjointBatchVariance x := by
  rw [disjointBatchVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Disjoint-batch standardization of vertex `(g, j)` across a batch of `B` disjoint graphs. -/
noncomputable def disjointBatchNormalize {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) (g : Fin B) (j : Fin (size g)) : ℝ :=
  (x g j - disjointBatchMean x) / Real.sqrt (disjointBatchVariance x)

/-- Curried definitional expansion of `NeuralNetwork.disjointBatchNormalize`. -/
theorem disjointBatchNormalize_def {B : ℕ} {size : Fin B → ℕ} (x : ∀ g : Fin B, Fin (size g) → ℝ) :
    disjointBatchNormalize x =
      fun g j ↦ (x g j - disjointBatchMean x) / Real.sqrt (disjointBatchVariance x) := rfl

/-- Pointwise definitional expansion of `NeuralNetwork.disjointBatchNormalize`. -/
@[simp, grind =]
theorem disjointBatchNormalize_apply {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) (g : Fin B) (j : Fin (size g)) :
    disjointBatchNormalize x g j =
      (x g j - disjointBatchMean x) / Real.sqrt (disjointBatchVariance x) := rfl

private lemma size_mul_perGraphMean_eq {n : ℕ} (x : Fin n → ℝ) :
    (n : ℝ) * perGraphMean x = ∑ j : Fin n, x j := by
  by_cases hn : n = 0
  · subst hn; simp [perGraphMean_def]
  · rw [perGraphMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

/-- **Size-weighted batch mean identity**: across any batch of disjoint graphs with vertex counts
`size : Fin B → ℕ`, the batch mean equals the vertex-count-weighted average of the per-graph
means (holding unconditionally even if some `size g = 0`). -/
theorem disjointBatchMean_eq_weighted_perGraphMean {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) :
    disjointBatchMean x =
      (∑ g : Fin B, (size g : ℝ) * perGraphMean (x g)) / (batchTotalVertices size : ℝ) := by
  rw [disjointBatchMean_def]; congr 1
  exact Finset.sum_congr rfl fun g _ ↦ (size_mul_perGraphMean_eq (x g)).symm

private lemma sum_sq_sub_eq_within_add_between_graph {n : ℕ} (x : Fin n → ℝ) (μ : ℝ) :
    ∑ j : Fin n, (x j - μ) ^ 2 =
      (n : ℝ) * perGraphVariance x + (n : ℝ) * (perGraphMean x - μ) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp [perGraphVariance_def]
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hexpand :
        ∑ j : Fin n, (x j - μ) ^ 2 =
          (∑ j : Fin n, (x j - perGraphMean x) ^ 2) +
            2 * (perGraphMean x - μ) * (∑ j : Fin n, (x j - perGraphMean x)) +
            ∑ _j : Fin n, (perGraphMean x - μ) ^ 2 := by
      have hterm : ∀ j : Fin n,
          (x j - μ) ^ 2 =
            (x j - perGraphMean x) ^ 2 +
              2 * (perGraphMean x - μ) * (x j - perGraphMean x) +
              (perGraphMean x - μ) ^ 2 := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexpand, sum_sub_perGraphMean_eq_zero hnPos x, mul_zero, add_zero,
      sum_sq_sub_perGraphMean_eq x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- **Weighted Law of Total Variance Decomposition**: across any batch of `B` disjoint graphs
with vertex counts `size : Fin B → ℕ`, the batch variance decomposes into the size-weighted
average of within-graph variances plus the size-weighted variance of per-graph means around the
batch mean. -/
theorem disjointBatchVariance_eq_within_add_between {B : ℕ} {size : Fin B → ℕ}
    (x : ∀ g : Fin B, Fin (size g) → ℝ) :
    disjointBatchVariance x =
      (∑ g : Fin B, (size g : ℝ) * perGraphVariance (x g)) / (batchTotalVertices size : ℝ) +
        (∑ g : Fin B, (size g : ℝ) * (perGraphMean (x g) - disjointBatchMean x) ^ 2) /
          (batchTotalVertices size : ℝ) := by
  rw [disjointBatchVariance_def, ← add_div, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun g _ ↦ sum_sq_sub_eq_within_add_between_graph (x g) _

/-- **Single-graph batch coincidence (mean)**: for a batch of size `B = 1` with `n` vertices,
the disjoint-batch mean coincides identically with `perGraphMean (x 0)`. -/
theorem disjointBatchMean_single {n : ℕ} (x : ∀ _g : Fin 1, Fin n → ℝ) :
    disjointBatchMean (size := fun _ : Fin 1 ↦ n) x = perGraphMean (x 0) := by
  simp [disjointBatchMean_def, batchTotalVertices_def, perGraphMean_def]

/-- **Single-graph batch coincidence (variance)**: for a batch of size `B = 1` with `n`
vertices, the disjoint-batch variance coincides identically with `perGraphVariance (x 0)`. -/
theorem disjointBatchVariance_single {n : ℕ} (x : ∀ _g : Fin 1, Fin n → ℝ) :
    disjointBatchVariance (size := fun _ : Fin 1 ↦ n) x = perGraphVariance (x 0) := by
  simp [disjointBatchVariance_def, batchTotalVertices_def, perGraphVariance_def,
    disjointBatchMean_single]

/-- **Single-graph batch coincidence (normalization)**: for a batch of size `B = 1` with `n`
vertices, disjoint-batch normalization coincides pointwise with `perGraphNormalize (x 0)`. -/
theorem disjointBatchNormalize_single {n : ℕ} (x : ∀ _g : Fin 1, Fin n → ℝ) (j : Fin n) :
    disjointBatchNormalize (size := fun _ : Fin 1 ↦ n) x 0 j = perGraphNormalize (x 0) j := by
  simp [disjointBatchNormalize_apply, perGraphNormalize_apply, disjointBatchMean_single,
    disjointBatchVariance_single]

end DisjointBatch

section UniformAndWitness

/-- Empirical mean over a uniform batch of `B` graphs, each with `n` vertices. -/
noncomputable def uniformBatchMean {B n : ℕ} (x : Fin B → Fin n → ℝ) : ℝ :=
  (∑ g : Fin B, ∑ j : Fin n, x g j) / ((B * n : ℕ) : ℝ)

/-- Unfolded definition of `NeuralNetwork.uniformBatchMean`. -/
theorem uniformBatchMean_def {B n : ℕ} (x : Fin B → Fin n → ℝ) :
    uniformBatchMean x = (∑ g : Fin B, ∑ j : Fin n, x g j) / ((B * n : ℕ) : ℝ) := rfl

/-- Empirical variance over a uniform batch of `B` graphs, each with `n` vertices. -/
noncomputable def uniformBatchVariance {B n : ℕ} (x : Fin B → Fin n → ℝ) : ℝ :=
  (∑ g : Fin B, ∑ j : Fin n, (x g j - uniformBatchMean x) ^ 2) / ((B * n : ℕ) : ℝ)

/-- Unfolded definition of `NeuralNetwork.uniformBatchVariance`. -/
theorem uniformBatchVariance_def {B n : ℕ} (x : Fin B → Fin n → ℝ) :
    uniformBatchVariance x =
      (∑ g : Fin B, ∑ j : Fin n, (x g j - uniformBatchMean x) ^ 2) / ((B * n : ℕ) : ℝ) := rfl

/-- Batch-wide standardization over a uniform batch of `B` graphs, each with `n` vertices. -/
noncomputable def uniformBatchNormalize {B n : ℕ} (x : Fin B → Fin n → ℝ) (g : Fin B) (j : Fin n) :
    ℝ :=
  (x g j - uniformBatchMean x) / Real.sqrt (uniformBatchVariance x)

/-- Curried definitional expansion of `NeuralNetwork.uniformBatchNormalize`. -/
theorem uniformBatchNormalize_def {B n : ℕ} (x : Fin B → Fin n → ℝ) :
    uniformBatchNormalize x =
      fun g j ↦ (x g j - uniformBatchMean x) / Real.sqrt (uniformBatchVariance x) := rfl

/-- Pointwise definitional expansion of `NeuralNetwork.uniformBatchNormalize`. -/
@[simp, grind =]
theorem uniformBatchNormalize_apply {B n : ℕ} (x : Fin B → Fin n → ℝ) (g : Fin B) (j : Fin n) :
    uniformBatchNormalize x g j =
      (x g j - uniformBatchMean x) / Real.sqrt (uniformBatchVariance x) := rfl

/-- Uniform-batch mean coincides with `disjointBatchMean` under constant graph size `n`. -/
theorem uniformBatchMean_eq_disjointBatchMean {B n : ℕ} (x : Fin B → Fin n → ℝ) :
    uniformBatchMean x = disjointBatchMean (size := fun _ : Fin B ↦ n) x := by
  simp [uniformBatchMean_def, disjointBatchMean_def, batchTotalVertices_def]

/-- Uniform-batch variance coincides with `disjointBatchVariance` under constant size `n`. -/
theorem uniformBatchVariance_eq_disjointBatchVariance {B n : ℕ} (x : Fin B → Fin n → ℝ) :
    uniformBatchVariance x = disjointBatchVariance (size := fun _ : Fin B ↦ n) x := by
  simp [uniformBatchVariance_def, disjointBatchVariance_def, batchTotalVertices_def,
    uniformBatchMean_eq_disjointBatchMean]

/-- Uniform-batch normalization coincides with `disjointBatchNormalize` under constant size `n`.
-/
theorem uniformBatchNormalize_eq_disjointBatchNormalize {B n : ℕ} (x : Fin B → Fin n → ℝ)
    (g : Fin B) (j : Fin n) :
    uniformBatchNormalize x g j = disjointBatchNormalize (size := fun _ : Fin B ↦ n) x g j := by
  simp [uniformBatchNormalize_apply, disjointBatchNormalize_apply,
    uniformBatchMean_eq_disjointBatchMean, uniformBatchVariance_eq_disjointBatchVariance]

/-- **Uniform-moments batch mean equality**: whenever every graph in a batch of `B` disjoint
graphs has equal per-graph mean `μ` and at least one graph has positive vertex count
(`0 < batchTotalVertices size`), the batch mean equals `μ`. -/
theorem disjointBatchMean_eq_of_uniform_moments {B : ℕ} {size : Fin B → ℕ}
    (htot : 0 < batchTotalVertices size) (x : ∀ g : Fin B, Fin (size g) → ℝ) (μ : ℝ)
    (hmean : ∀ g : Fin B, perGraphMean (x g) = μ) :
    disjointBatchMean x = μ := by
  have htot0 : (batchTotalVertices size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot.ne'
  rw [disjointBatchMean_eq_weighted_perGraphMean]
  simp_rw [hmean, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [← batchTotalVertices_def size, mul_div_cancel_left₀ _ htot0]

/-- **Uniform-moments batch variance equality**: whenever every graph in a batch of `B`
disjoint graphs has equal per-graph mean `μ` and equal per-graph variance `σ_sq` with
`0 < batchTotalVertices size`, the between-graph term vanishes and `disjointBatchVariance x = σ_sq`.
-/
theorem disjointBatchVariance_eq_of_uniform_moments {B : ℕ} {size : Fin B → ℕ}
    (htot : 0 < batchTotalVertices size) (x : ∀ g : Fin B, Fin (size g) → ℝ) (μ σ_sq : ℝ)
    (hmean : ∀ g : Fin B, perGraphMean (x g) = μ)
    (hvar : ∀ g : Fin B, perGraphVariance (x g) = σ_sq) :
    disjointBatchVariance x = σ_sq := by
  have htot0 : (batchTotalVertices size : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr htot.ne'
  have hbmean : disjointBatchMean x = μ :=
    disjointBatchMean_eq_of_uniform_moments htot x μ hmean
  rw [disjointBatchVariance_eq_within_add_between, hbmean]
  simp_rw [hmean, hvar, sub_self, sq_eq_zero_iff.mpr rfl, mul_zero, Finset.sum_const_zero,
    zero_div, add_zero, ← Finset.sum_mul, ← Nat.cast_sum]
  rw [← batchTotalVertices_def size, mul_div_cancel_left₀ _ htot0]

/-- **Uniform-moments normalization coincidence**: when every graph in a batch has identical
per-graph mean `μ` and variance `σ_sq` with `0 < batchTotalVertices size`, batch-wide
normalization agrees pointwise with per-graph normalization on every graph. -/
theorem disjointBatchNormalize_eq_perGraphNormalize_of_uniform_moments
    {B : ℕ} {size : Fin B → ℕ} (htot : 0 < batchTotalVertices size)
    (x : ∀ g : Fin B, Fin (size g) → ℝ) (μ σ_sq : ℝ)
    (hmean : ∀ g : Fin B, perGraphMean (x g) = μ)
    (hvar : ∀ g : Fin B, perGraphVariance (x g) = σ_sq)
    (g : Fin B) (j : Fin (size g)) :
    disjointBatchNormalize x g j = perGraphNormalize (x g) j := by
  rw [disjointBatchNormalize_apply, perGraphNormalize_apply,
    disjointBatchMean_eq_of_uniform_moments htot x μ hmean,
    disjointBatchVariance_eq_of_uniform_moments htot x μ σ_sq hmean hvar, hmean g, hvar g]

/-- **Uniform-batch uniform-moments coincidence**: on a nonempty uniform batch (`0 < B`,
`0 < n`), if every graph has identical per-graph mean `μ` and variance `σ_sq`, then
`uniformBatchNormalize x g j = perGraphNormalize (x g) j` for all `g` and `j`. -/
theorem uniformBatchNormalize_eq_perGraphNormalize_of_uniform_moments
    {B n : ℕ} (hB : 0 < B) (hn : 0 < n) (x : Fin B → Fin n → ℝ) (μ σ_sq : ℝ)
    (hmean : ∀ g : Fin B, perGraphMean (x g) = μ)
    (hvar : ∀ g : Fin B, perGraphVariance (x g) = σ_sq)
    (g : Fin B) (j : Fin n) :
    uniformBatchNormalize x g j = perGraphNormalize (x g) j := by
  have htot : 0 < batchTotalVertices (fun _ : Fin B ↦ n) := by
    simp [batchTotalVertices_def, Nat.mul_pos hB hn]
  rw [uniformBatchNormalize_eq_disjointBatchNormalize]
  exact disjointBatchNormalize_eq_perGraphNormalize_of_uniform_moments htot x μ σ_sq hmean hvar g j

private def witnessSize : Fin 2 → ℕ := ![2, 3]

private def witnessSignal : ∀ g : Fin 2, Fin (witnessSize g) → ℝ
  | ⟨0, _⟩ => ![0, 2]
  | ⟨1, _⟩ => ![10, 10, 10]

private lemma witness_batchTotalVertices : batchTotalVertices witnessSize = 5 := by decide

private lemma witness_perGraphMean_zero : perGraphMean (witnessSignal 0) = 1 := by
  rw [perGraphMean_def]
  change (∑ j : Fin 2, (![0, 2] : Fin 2 → ℝ) j) / (2 : ℝ) = 1
  rw [Fin.sum_univ_two]; norm_num

private lemma witness_perGraphVariance_zero : perGraphVariance (witnessSignal 0) = 1 := by
  rw [perGraphVariance_def, witness_perGraphMean_zero]
  change (∑ j : Fin 2, ((![0, 2] : Fin 2 → ℝ) j - 1) ^ 2) / (2 : ℝ) = 1
  rw [Fin.sum_univ_two]; norm_num

private lemma witness_disjointBatchMean : disjointBatchMean witnessSignal = 32 / 5 := by
  rw [disjointBatchMean_def, witness_batchTotalVertices, Fin.sum_univ_two]
  have h0 : (∑ j : Fin (witnessSize 0), witnessSignal 0 j) = 2 := by
    change ∑ j : Fin 2, (![0, 2] : Fin 2 → ℝ) j = 2; rw [Fin.sum_univ_two]; norm_num
  have h1 : (∑ j : Fin (witnessSize 1), witnessSignal 1 j) = 30 := by
    change ∑ j : Fin 3, (![10, 10, 10] : Fin 3 → ℝ) j = 30; rw [Fin.sum_univ_three]; norm_num
  rw [h0, h1]; norm_num

private lemma witness_disjointBatchVariance : disjointBatchVariance witnessSignal = 496 / 25 := by
  rw [disjointBatchVariance_def, witness_batchTotalVertices, witness_disjointBatchMean,
    Fin.sum_univ_two]
  have h0 : (∑ j : Fin (witnessSize 0), (witnessSignal 0 j - 32 / 5) ^ 2) = 1508 / 25 := by
    change ∑ j : Fin 2, ((![0, 2] : Fin 2 → ℝ) j - 32 / 5) ^ 2 = 1508 / 25
    rw [Fin.sum_univ_two]; norm_num
  have h1 : (∑ j : Fin (witnessSize 1), (witnessSignal 1 j - 32 / 5) ^ 2) = 972 / 25 := by
    change ∑ j : Fin 3, ((![10, 10, 10] : Fin 3 → ℝ) j - 32 / 5) ^ 2 = 972 / 25
    rw [Fin.sum_univ_three]; norm_num
  rw [h0, h1]; norm_num

/-- **Non-degenerate 2-graph separation witness**: there exist two disjoint graphs of nonzero,
unequal sizes (`0 < size 0`, `0 < size 1`, `size 0 ≠ size 1`, witnessed by `2` and `3`) with
non-constant signal on graph `0` (`0 < perGraphVariance`) where per-graph and disjoint-batch
normalization strictly disagree, whereas restricting to `B = 1` restores exact agreement. -/
theorem exists_disjointBatchNormalize_ne_perGraphNormalize :
    ∃ (size : Fin 2 → ℕ) (x : ∀ g : Fin 2, Fin (size g) → ℝ) (h0 : 0 < size 0),
      0 < size 1 ∧ size 0 ≠ size 1 ∧ 0 < perGraphVariance (x 0) ∧
      perGraphNormalize (x 0) ⟨0, h0⟩ ≠ disjointBatchNormalize x 0 ⟨0, h0⟩ ∧
      disjointBatchNormalize (size := fun _ : Fin 1 ↦ size 0) (fun _ ↦ x 0) 0 ⟨0, h0⟩ =
        perGraphNormalize (x 0) ⟨0, h0⟩ := by
  refine ⟨witnessSize, witnessSignal, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [witness_perGraphVariance_zero]; norm_num
  · have h0val : witnessSignal 0 ⟨0, by decide⟩ = 0 := rfl
    have hpg : perGraphNormalize (witnessSignal 0) ⟨0, by decide⟩ = -1 := by
      rw [perGraphNormalize_apply, h0val, witness_perGraphMean_zero, witness_perGraphVariance_zero]
      norm_num
    intro heq; rw [hpg] at heq
    have hsq : (-1 : ℝ) ^ 2 = (disjointBatchNormalize witnessSignal 0 ⟨0, by decide⟩) ^ 2 :=
      congrArg (· ^ 2) heq
    have hvar : 0 < disjointBatchVariance witnessSignal := by
      rw [witness_disjointBatchVariance]; norm_num
    rw [disjointBatchNormalize_apply, h0val, witness_disjointBatchMean, div_pow,
      Real.sq_sqrt hvar.le, witness_disjointBatchVariance] at hsq
    norm_num at hsq
  · exact disjointBatchNormalize_single (fun _ ↦ witnessSignal 0) ⟨0, by decide⟩

end UniformAndWitness

end NeuralNetwork
