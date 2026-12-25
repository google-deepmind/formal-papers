module

public import PaperLib.Combinatorics.SpectralGraph.SeidelSwitching
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Weighted Seidel Matrices, Feasible Weights, and Gram Absolute Sums

This module develops the finite-dimensional matrix and graph prerequisites for Chalmers–Lewicki
and Deręgowska–Lewandowska projection-constant characterizations:

1. **Weighted Seidel matrices** (`SimpleGraph.weightedSeidelMatrix`):
   `M(G, w) = diag(w) (I + S(G)) diag(w)` for a simple graph `G` and vertex weights
   `w : V → ℝ`, with entrywise formulas and real symmetry (`IsHermitian`).
2. **Feasible weights (`Matrix.IsFeasibleWeight`)**: nonnegative unit `ℓ_2`-norm weight vectors
   and compactness of the feasible simplex sphere.
3. **Gram absolute sums (`Matrix.gramAbsSum`)**: `σ(U, w) = ∑ i, ∑ j, w i * w j * |⟨x_i, x_j⟩|`,
   sign invariance, nonnegativity, and trace comparison against weighted Seidel matrices.

## Main declarations

- `SimpleGraph.weightedSeidelMatrix`, `SimpleGraph.weightedSeidelMatrix_def`,
  `SimpleGraph.weightedSeidelMatrix_apply`, `SimpleGraph.weightedSeidelMatrix_apply_self`,
  `SimpleGraph.weightedSeidelMatrix_apply_of_adj`,
  `SimpleGraph.weightedSeidelMatrix_apply_of_not_adj`,
  `SimpleGraph.isSymm_weightedSeidelMatrix`, `SimpleGraph.isHermitian_weightedSeidelMatrix`.
- `Matrix.IsFeasibleWeight`, `Matrix.isFeasibleWeight_iff`, `Matrix.IsFeasibleWeight.nonneg`,
  `Matrix.IsFeasibleWeight.dotProduct_self`, `Matrix.IsFeasibleWeight.sum_sq`,
  `Matrix.isFeasibleWeight_single`, `Matrix.isCompact_isFeasibleWeight`.
- `Matrix.gramAbsSum`, `Matrix.gramAbsSum_def`, `Matrix.gramAbsSum_neg_left`,
  `Matrix.gramAbsSum_neg_right`, `Matrix.gramAbsSum_nonneg`,
  `Matrix.trace_transpose_weightedSeidelMatrix_mul`,
  `Matrix.trace_transpose_weightedSeidelMatrix_mul_le_gramAbsSum`,
  `Matrix.gramAbsSum_eq_trace_of_adj_iff`.

## References

* Hitesh Kumar, Bojan Mohar, Seyed Ahmad Mojallal, Shivaramakrishna Pragada, *Stability of
  maximal relative projection constants*, arXiv:2609.03200 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators

/-! ### 1. Weighted Seidel matrices -/

namespace SimpleGraph

section WeightedSeidel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **weighted Seidel matrix** `M(G, w) = diag(w) * (1 + S(G)) * diag(w)` of a simple graph
`G` with real vertex weights `w : V → ℝ`. -/
noncomputable def weightedSeidelMatrix (G : SimpleGraph V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal w * (1 + @PaperLib.Combinatorics.SpectralGraph.seidelMatrix V G
    (Classical.decRel G.Adj) ℝ _ _) *
    Matrix.diagonal w

/-- Definitional expansion of `SimpleGraph.weightedSeidelMatrix` given `[DecidableRel G.Adj]`. -/
theorem weightedSeidelMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    G.weightedSeidelMatrix
      w = Matrix.diagonal w * (1 + (PaperLib.Combinatorics.SpectralGraph.seidelMatrix G) ℝ)
      * Matrix.diagonal w := by
  ext i j
  simp only [weightedSeidelMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.add_apply, Matrix.one_apply, PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply]
  by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;> simp [hij, hadj]

/-- Entrywise formula for `SimpleGraph.weightedSeidelMatrix`. -/
@[simp, grind =]
theorem weightedSeidelMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (i j : V) :
    G.weightedSeidelMatrix w i j =
      w i * w j * (if i = j then 1 else if G.Adj i j then -1 else 1) := by
  rw [weightedSeidelMatrix_def, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp
    only
    [Matrix.add_apply, Matrix.one_apply, PaperLib.Combinatorics.SpectralGraph.seidelMatrix_apply]
  split_ifs <;> ring

/-- Diagonal entries of `SimpleGraph.weightedSeidelMatrix` equal `w i ^ 2`. -/
theorem weightedSeidelMatrix_apply_self (G : SimpleGraph V) (w : V → ℝ) (i : V) :
    G.weightedSeidelMatrix w i i = w i ^ 2 := by
  classical
  simp [sq]

/-- Off-diagonal entry of `SimpleGraph.weightedSeidelMatrix` along an edge. -/
theorem weightedSeidelMatrix_apply_of_adj (G : SimpleGraph V) (w : V → ℝ) {i j : V}
    (hadj : G.Adj i j) : G.weightedSeidelMatrix w i j = -(w i * w j) := by
  classical
  simp [hadj.ne, hadj]

/-- Off-diagonal entry of `SimpleGraph.weightedSeidelMatrix` along a non-edge. -/
theorem weightedSeidelMatrix_apply_of_not_adj (G : SimpleGraph V) (w : V → ℝ) {i j : V}
    (hnot : ¬ G.Adj i j) : G.weightedSeidelMatrix w i j = w i * w j := by
  classical
  by_cases hij : i = j <;> simp [hij, hnot]

/-- The weighted Seidel matrix `G.weightedSeidelMatrix w` is symmetric. -/
theorem isSymm_weightedSeidelMatrix (G : SimpleGraph V) (w : V → ℝ) :
    (G.weightedSeidelMatrix w).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, weightedSeidelMatrix_apply, eq_comm (a := j), G.adj_comm]
  ring

/-- The weighted Seidel matrix `G.weightedSeidelMatrix w` is Hermitian (real symmetric). -/
theorem isHermitian_weightedSeidelMatrix (G : SimpleGraph V) (w : V → ℝ) :
    (G.weightedSeidelMatrix w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_weightedSeidelMatrix w)

end WeightedSeidel

end SimpleGraph

/-! ### 2. Feasible weights and Gram absolute sums -/

namespace Matrix

section GramAndWeight

/-- A weight vector `w : n → ℝ` is **feasible** (`IsFeasibleWeight w`) if its coordinates are
nonnegative and it has Euclidean unit norm (`w ⬝ᵥ w = 1`). -/
def IsFeasibleWeight {n : Type*} [Fintype n] (w : n → ℝ) : Prop :=
  (∀ i : n, 0 ≤ w i) ∧ w ⬝ᵥ w = 1

/-- Definitional expansion of `Matrix.IsFeasibleWeight`. -/
theorem isFeasibleWeight_iff {n : Type*} [Fintype n] (w : n → ℝ) :
    IsFeasibleWeight w ↔ (∀ i : n, 0 ≤ w i) ∧ w ⬝ᵥ w = 1 :=
  Iff.rfl

/-- Nonnegativity of each coordinate of a feasible weight vector. -/
theorem IsFeasibleWeight.nonneg {n : Type*} [Fintype n] {w : n → ℝ}
    (hw : IsFeasibleWeight w) (i : n) : 0 ≤ w i :=
  hw.1 i

/-- Unit dot-product identity `w ⬝ᵥ w = 1` for a feasible weight vector. -/
theorem IsFeasibleWeight.dotProduct_self {n : Type*} [Fintype n] {w : n → ℝ}
    (hw : IsFeasibleWeight w) : w ⬝ᵥ w = 1 :=
  hw.2

/-- Sum-of-squares identity `∑ i, w i ^ 2 = 1` for a feasible weight vector. -/
theorem IsFeasibleWeight.sum_sq {n : Type*} [Fintype n] {w : n → ℝ}
    (hw : IsFeasibleWeight w) : ∑ i : n, w i ^ 2 = 1 := by
  simpa only [dotProduct, sq] using hw.2

/-- Every standard basis vector `Pi.single i₀ 1` is a feasible weight vector. -/
theorem isFeasibleWeight_single {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n) :
    IsFeasibleWeight (Pi.single i₀ (1 : ℝ)) := by
  refine ⟨fun i ↦ by by_cases h : i = i₀ <;> simp [h], ?_⟩
  simp [dotProduct, Pi.single_apply]

/-- The set `{w : n → ℝ | IsFeasibleWeight w}` of feasible weight vectors is compact. -/
theorem isCompact_isFeasibleWeight (n : Type*) [Fintype n] :
    IsCompact {w : n → ℝ | IsFeasibleWeight w} := by
  have hsub : {w : n → ℝ | IsFeasibleWeight w} ⊆ Metric.closedBall (0 : n → ℝ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hw.nonneg i)]
    have hsq : w i ^ 2 ≤ 1 := by
      rw [← hw.sum_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
    nlinarith [hw.nonneg i]
  have hclosed : IsClosed {w : n → ℝ | IsFeasibleWeight w} := by
    rw [show {w : n → ℝ | IsFeasibleWeight w} =
        (⋂ i : n, (fun w : n → ℝ ↦ w i) ⁻¹' Set.Ici 0) ∩
          ((fun w : n → ℝ ↦ ∑ i : n, w i ^ 2) ⁻¹' {1}) by
      ext w
      simp [isFeasibleWeight_iff, dotProduct, sq]]
    refine (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter ?_
    exact isClosed_singleton.preimage (by fun_prop)
  exact isCompact_closedBall (0 : n → ℝ) 1 |>.of_isClosed_subset hclosed hsub

/-- The **Gram absolute sum** `σ(U, w) = ∑ i, ∑ j, w i * w j * |⟨x_i, x_j⟩|`, where `x_i` is the
`i`-th row of `U`. -/
def gramAbsSum {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) (w : m → ℝ) : ℝ :=
  ∑ i : m, ∑ j : m, w i * w j * |∑ k : r, U i k * U j k|

/-- Definitional expansion of `Matrix.gramAbsSum`. -/
theorem gramAbsSum_def {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) (w : m → ℝ) :
    gramAbsSum U w = ∑ i : m, ∑ j : m, w i * w j * |∑ k : r, U i k * U j k| :=
  rfl

/-- Sign invariance of `Matrix.gramAbsSum` under negation of `U`. -/
@[simp]
theorem gramAbsSum_neg_left {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) (w : m → ℝ) :
    gramAbsSum (-U) w = gramAbsSum U w := by
  simp only [gramAbsSum_def, Matrix.neg_apply, neg_mul_neg]

/-- Sign invariance of `Matrix.gramAbsSum` under negation of `w`. -/
theorem gramAbsSum_neg_right {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) (w : m → ℝ) :
    gramAbsSum U (-w) = gramAbsSum U w := by
  simp only [gramAbsSum_def, Pi.neg_apply, neg_mul_neg]

/-- Nonnegativity of `Matrix.gramAbsSum` for nonnegative weights. -/
theorem gramAbsSum_nonneg {m r : Type*} [Fintype m] [Fintype r] (U : Matrix m r ℝ) {w : m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ gramAbsSum U w :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hw i) (hw j)) (abs_nonneg _)

/-- Trace expansion of `(Uᵀ * G.weightedSeidelMatrix w * U).trace` in terms of row inner
products. -/
theorem trace_transpose_weightedSeidelMatrix_mul {m r : Type*} [Fintype m] [DecidableEq m]
    [Fintype r] (G : SimpleGraph m) [DecidableRel G.Adj] (U : Matrix m r ℝ) (w : m → ℝ) :
    (Uᵀ * G.weightedSeidelMatrix w * U).trace =
      ∑ i : m, ∑ j : m, w i * w j *
        (if i = j then 1 else if G.Adj i j then -1 else 1) * (∑ k : r, U i k * U j k) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    G.weightedSeidelMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [eq_comm (a := j), G.adj_comm]
  ring

/-- For nonnegative weights `w` and any simple graph `G`,
`(Uᵀ * G.weightedSeidelMatrix w * U).trace ≤ gramAbsSum U w`. -/
theorem trace_transpose_weightedSeidelMatrix_mul_le_gramAbsSum {m r : Type*} [Fintype m]
    [DecidableEq m] [Fintype r] (G : SimpleGraph m) (U : Matrix m r ℝ) {w : m → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    (Uᵀ * G.weightedSeidelMatrix w * U).trace ≤ gramAbsSum U w := by
  classical
  rw [trace_transpose_weightedSeidelMatrix_mul G U w, gramAbsSum_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_assoc (w i * w j)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw i) (hw j))
  split_ifs
  · simpa only [one_mul] using le_abs_self _
  · simpa only [neg_one_mul] using neg_le_abs _
  · simpa only [one_mul] using le_abs_self _

/-- When `G.Adj i j ↔ i ≠ j ∧ ∑ k, U i k * U j k < 0`, the compressed trace equals
`gramAbsSum U w`. -/
theorem gramAbsSum_eq_trace_of_adj_iff {m r : Type*} [Fintype m] [DecidableEq m] [Fintype r]
    (G : SimpleGraph m) (U : Matrix m r ℝ) (w : m → ℝ)
    (hG : ∀ i j : m, G.Adj i j ↔ i ≠ j ∧ ∑ k : r, U i k * U j k < 0) :
    gramAbsSum U w = (Uᵀ * G.weightedSeidelMatrix w * U).trace := by
  classical
  rw [trace_transpose_weightedSeidelMatrix_mul G U w, gramAbsSum_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc (w i * w j)]
  congr 1
  by_cases hij : i = j
  · subst hij
    have hnn : 0 ≤ ∑ k : r, U i k * U i k := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (U i k)
    simp [abs_of_nonneg hnn]
  · by_cases hlt : ∑ k : r, U i k * U j k < 0
    · have hadj : G.Adj i j := (hG i j).mpr ⟨hij, hlt⟩
      simp [hij, hadj, abs_of_neg hlt]
    · have hnot : ¬ G.Adj i j := fun ha ↦ hlt ((hG i j).mp ha).2
      simp [hij, hnot, abs_of_nonneg (not_lt.mp hlt)]

end GramAndWeight

end Matrix
