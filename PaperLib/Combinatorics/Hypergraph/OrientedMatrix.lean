/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.Hypergraph.Oriented

import Mathlib.Algebra.Order.Star.Real

/-!
# Oriented Hypergraph Matrices, Laplacians, and Rayleigh Quotients

This module develops matrix and variational Rayleigh-quotient infrastructure for finite oriented
hypergraphs `OrientedHypergraph V`, bridging combinatorial orientations with spectral matrix theory:

1. **Active edge index type and incidence/Kirchhoff/adjacency matrices**: `Edge`, `incMatrix`,
   `kirchhoffMatrix = incMatrix * incMatrixᵀ = degMatrix - adjMatrix`, symmetry, Hermiticity,
   positive semidefiniteness, and unoriented pair-adjacency simplification.
2. **Degree scaling matrices**: `degMatrix`, `invDegMatrix`, `sqrtDegMatrix`, `invSqrtDegMatrix`,
   and unconditional/positive-degree diagonal multiplication identities.
3. **Normalized, symmetric normalized, and edge Laplacians**: `normLapMatrix`, `symNormLapMatrix`,
   `edgeLapMatrix`, positive semidefiniteness, eigenvalue/eigenvector transfer via `sqrtDegMatrix`,
   `A = 0 ↔ L = I` characterizations, trace identities, and constant-vector eigenfunctions on
   unoriented uniform hypergraphs.
4. **Degree inner product and Rayleigh quotients**: `degInner`, self-adjointness of
   `normLapMatrix`, `rayleighQuotient` (matching both `Matrix.rayleighQuotient symNormLapMatrix`
   and adjacency-sum expansions), and `edgeRayleighQuotient` (matching the vertex incidence-sum
   formula).
5. **Orientation symmetries, bipartite conjugation, and graph bridges**: invariance under
   `negOrient`, diagonal `±1` conjugation to `Γ.underlying` when `Γ.IsBipartite`, and
   `SimpleGraph` matrix bridges.

## Main declarations

- `OrientedHypergraph.Edge`, `OrientedHypergraph.incMatrix`,
  `OrientedHypergraph.kirchhoffMatrix`, `OrientedHypergraph.degMatrix`,
  `OrientedHypergraph.invDegMatrix`, `OrientedHypergraph.sqrtDegMatrix`,
  `OrientedHypergraph.invSqrtDegMatrix`, `OrientedHypergraph.adjMatrix`,
  `OrientedHypergraph.kirchhoffMatrix_eq_degMatrix_sub_adjMatrix`,
  `OrientedHypergraph.IsUnoriented.adjMatrix_apply_of_ne`.
- `OrientedHypergraph.normLapMatrix`, `OrientedHypergraph.normLapMatrix_mulVec_apply`,
  `OrientedHypergraph.normLapMatrix_mulVec_one_of_isUnoriented_isUniform`,
  `OrientedHypergraph.normLapMatrix_eq_one_iff_adjMatrix_eq_zero`,
  `OrientedHypergraph.symNormLapMatrix`, `OrientedHypergraph.symNormLapMatrix_mulVec_sqrtDeg_iff`,
  `OrientedHypergraph.symNormLapMatrix_eq_one_iff_adjMatrix_eq_zero`,
  `OrientedHypergraph.trace_symNormLapMatrix`, `OrientedHypergraph.edgeLapMatrix`,
  `OrientedHypergraph.trace_edgeLapMatrix_eq_trace_symNormLapMatrix`,
  `OrientedHypergraph.edgeLapMatrix_mulVec_one_of_isUnoriented_isUniform`.
- `OrientedHypergraph.degInner`, `OrientedHypergraph.degInner_self_pos_iff`,
  `OrientedHypergraph.degInner_normLapMatrix_mulVec_eq`,
  `OrientedHypergraph.degInner_normLapMatrix_mulVec_comm`, `OrientedHypergraph.rayleighQuotient`,
  `OrientedHypergraph.rayleighQuotient_eq_matrix_rayleighQuotient`,
  `OrientedHypergraph.rayleighQuotient_eq_one_sub_adj_div`,
  `OrientedHypergraph.rayleighQuotient_eq_one_sub_two_mul_adj_div`,
  `OrientedHypergraph.edgeRayleighQuotient`,
  `OrientedHypergraph.edgeRayleighQuotient_eq_sum_vertices`.
- `OrientedHypergraph.IsBipartite.exists_diagonal_conj_matrices`, and `SimpleGraph` bridges.

## References

* Lies Beers, Raffaella Mulas, *Coloring outside the lines: Spectral bounds for generalized
  hypergraph colorings*, arXiv:2506.17659 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset Matrix

namespace OrientedHypergraph

/-! ### Active Edge Index Type, Incidence Matrix, Kirchhoff Matrix, and Adjacency Matrix -/

section Incidence

variable {V : Type*} [Fintype V]

/-- The finite subtype of active hyperedges `↥Γ.edgeFinset` of an oriented hypergraph `Γ`. -/
abbrev Edge (Γ : OrientedHypergraph V) := ↥Γ.edgeFinset

theorem card_edge (Γ : OrientedHypergraph V) : Fintype.card Γ.Edge = #Γ.edgeFinset :=
  Fintype.card_coe _

@[simp] theorem underlying_edgeFinset (Γ : OrientedHypergraph V) :
    Γ.underlying.edgeFinset = Γ.edgeFinset := rfl

@[simp] theorem bot_edgeFinset : (⊥ : OrientedHypergraph V).edgeFinset = ∅ := by ext s; simp

/-- The vertex-edge incidence matrix `I(Γ) : Matrix V Γ.Edge ℝ` with `(v, e)` entry given by
the signed incidence `(Γ.orient v (e.1 : Set V) : ℝ) ∈ {-1, 0, 1}`. -/
noncomputable def incMatrix (Γ : OrientedHypergraph V) : Matrix V Γ.Edge ℝ :=
  Matrix.of fun v e ↦ ((Γ.orient v (e.val : Set V) : ℤ) : ℝ)

lemma incMatrix_def (Γ : OrientedHypergraph V) :
    Γ.incMatrix = Matrix.of fun v e ↦ ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) := rfl

@[simp, grind =] theorem incMatrix_apply (Γ : OrientedHypergraph V) (v : V) (e : Γ.Edge) :
    Γ.incMatrix v e = ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) := rfl

theorem incMatrix_apply_of_notMem {Γ : OrientedHypergraph V} {v : V} {e : Γ.Edge}
    (hv : v ∉ e.val) : Γ.incMatrix v e = 0 := by
  rw [incMatrix_apply, Γ.orient_eq_zero_of_notMem (by simpa using hv)]; simp

theorem incMatrix_apply_sq_of_mem {Γ : OrientedHypergraph V} {v : V} {e : Γ.Edge}
    (hv : v ∈ e.val) : Γ.incMatrix v e ^ 2 = 1 := by
  rw [incMatrix_apply]
  rcases orient_eq_one_or_neg_one_of_mem (mem_edgeFinset.mp e.property) (Finset.mem_coe.mpr hv) with
    h | h <;> simp [h]

theorem incMatrix_apply_sq [DecidableEq V] (Γ : OrientedHypergraph V) (v : V) (e : Γ.Edge) :
    Γ.incMatrix v e ^ 2 = if v ∈ e.val then 1 else 0 := by
  split_ifs with hv
  · exact incMatrix_apply_sq_of_mem hv
  · rw [incMatrix_apply_of_notMem hv]; norm_num

theorem incMatrix_mulVec_apply (Γ : OrientedHypergraph V) (γ : Γ.Edge → ℝ) (v : V) :
    (Γ.incMatrix *ᵥ γ) v = ∑ e : Γ.Edge, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * γ e := by
  simp [Matrix.mulVec, dotProduct]

theorem incMatrix_transpose_mulVec_apply (Γ : OrientedHypergraph V) (f : V → ℝ) (e : Γ.Edge) :
    (Γ.incMatrixᵀ *ᵥ f) e = ∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incMatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ e.val)]
  intro v _ hv
  rw [show ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) = 0 from by
    rw [Γ.orient_eq_zero_of_notMem (by simpa using hv)]; simp, zero_mul]

@[simp] theorem negOrient_incMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.incMatrix = -Γ.incMatrix := by
  ext v e
  change ((Γ.negOrient.orient v (e.val : Set V) : ℤ) : ℝ) = -((Γ.orient v (e.val : Set V) : ℤ) : ℝ)
  simp

/-- The Kirchhoff Laplacian `K(Γ) = I(Γ) I(Γ)ᵀ : Matrix V V ℝ`. -/
noncomputable def kirchhoffMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Γ.incMatrix * Γ.incMatrixᵀ

lemma kirchhoffMatrix_def (Γ : OrientedHypergraph V) :
    Γ.kirchhoffMatrix = Γ.incMatrix * Γ.incMatrixᵀ := rfl

theorem kirchhoffMatrix_apply (Γ : OrientedHypergraph V) (v w : V) :
    Γ.kirchhoffMatrix v w =
      ∑ e : Γ.Edge,
        ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * ((Γ.orient w (e.val : Set V) : ℤ) : ℝ) := by
  simp [kirchhoffMatrix_def, Matrix.mul_apply]

/-- The `(v, v)` diagonal entry of `Γ.kirchhoffMatrix` equals `(Γ.degree v : ℝ)`. -/
theorem kirchhoffMatrix_apply_self (Γ : OrientedHypergraph V) (v : V) :
    Γ.kirchhoffMatrix v v = (Γ.degree v : ℝ) := by
  classical
  rw [kirchhoffMatrix_apply, ← Γ.card_incEdgeFinset v]
  have hsum :
      (∑ e : Γ.Edge,
        ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * ((Γ.orient v (e.val : Set V) : ℤ) : ℝ)) =
      ∑ e ∈ Γ.edgeFinset, if v ∈ e then (1 : ℝ) else 0 := by
    rw [Finset.sum_coe_sort Γ.edgeFinset
      (fun e ↦ ((Γ.orient v (e : Set V) : ℤ) : ℝ) * ((Γ.orient v (e : Set V) : ℤ) : ℝ))]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    simpa only [sq, incMatrix_apply] using Γ.incMatrix_apply_sq v ⟨e, he⟩
  rw [hsum, Finset.sum_boole, incEdgeFinset_def, Finset.card_filter]

/-- For distinct `v ≠ w`, `Γ.kirchhoffMatrix v w = -(Γ.pairAdjCoeff v w : ℝ)`. -/
theorem kirchhoffMatrix_apply_of_ne {Γ : OrientedHypergraph V} {v w : V} (h : v ≠ w) :
    Γ.kirchhoffMatrix v w = -(Γ.pairAdjCoeff v w : ℝ) := by
  rw [kirchhoffMatrix_apply, pairAdjCoeff_eq_neg_sum_orient h, Int.cast_neg, neg_neg, Int.cast_sum]
  rw [Finset.sum_coe_sort Γ.edgeFinset
    (fun e ↦ ((Γ.orient v (e : Set V) : ℤ) : ℝ) * ((Γ.orient w (e : Set V) : ℤ) : ℝ))]
  push_cast; rfl

theorem kirchhoffMatrix_apply_eq_zero_of_degree_eq_zero_left {Γ : OrientedHypergraph V}
    {v w : V} (hv : Γ.degree v = 0) : Γ.kirchhoffMatrix v w = 0 := by
  rw [kirchhoffMatrix_apply]
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  have hvnot : v ∉ e.val := fun hmem ↦ by
    have hpos : 0 < Γ.degree v := by
      rw [← Γ.card_incEdgeFinset v]
      exact Finset.card_pos.mpr ⟨e.val, mem_incEdgeFinset.mpr ⟨mem_edgeFinset.mp e.property, hmem⟩⟩
    omega
  rw [Γ.orient_eq_zero_of_notMem (by simpa using hvnot)]; simp

/-- The Kirchhoff Laplacian `Γ.kirchhoffMatrix` is symmetric. -/
theorem isSymm_kirchhoffMatrix (Γ : OrientedHypergraph V) : Γ.kirchhoffMatrix.IsSymm := by
  rw [Matrix.IsSymm, kirchhoffMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem kirchhoffMatrix_apply_eq_zero_of_degree_eq_zero_right {Γ : OrientedHypergraph V}
    {v w : V} (hw : Γ.degree w = 0) : Γ.kirchhoffMatrix v w = 0 := by
  rw [← Γ.isSymm_kirchhoffMatrix.apply v w]
  exact kirchhoffMatrix_apply_eq_zero_of_degree_eq_zero_left hw

@[simp] theorem kirchhoffMatrix_bot : (⊥ : OrientedHypergraph V).kirchhoffMatrix = 0 := by
  ext v w; exact kirchhoffMatrix_apply_eq_zero_of_degree_eq_zero_left (bot_degree v)

@[simp] theorem negOrient_kirchhoffMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.kirchhoffMatrix = Γ.kirchhoffMatrix := by
  ext v w
  rw [kirchhoffMatrix_apply, kirchhoffMatrix_apply,
    Finset.sum_coe_sort Γ.negOrient.edgeFinset
      (fun e ↦ ((Γ.negOrient.orient v (e : Set V) : ℤ) : ℝ) *
        ((Γ.negOrient.orient w (e : Set V) : ℤ) : ℝ)),
    Finset.sum_coe_sort Γ.edgeFinset
      (fun e ↦ ((Γ.orient v (e : Set V) : ℤ) : ℝ) * ((Γ.orient w (e : Set V) : ℤ) : ℝ))]
  rw [negOrient_edgeFinset]
  exact Finset.sum_congr rfl fun e _ ↦ by simp

/-- The Kirchhoff Laplacian `Γ.kirchhoffMatrix` is Hermitian. -/
theorem isHermitian_kirchhoffMatrix (Γ : OrientedHypergraph V) : Γ.kirchhoffMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_kirchhoffMatrix

/-- The Kirchhoff Laplacian `Γ.kirchhoffMatrix` is positive semidefinite. -/
theorem posSemidef_kirchhoffMatrix (Γ : OrientedHypergraph V) : Γ.kirchhoffMatrix.PosSemidef := by
  rw [kirchhoffMatrix_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose Γ.incMatrix

/-- Quadratic form of the Kirchhoff Laplacian as a sum of squared edge discrepancies. -/
theorem dotProduct_kirchhoffMatrix_mulVec (Γ : OrientedHypergraph V) (f : V → ℝ) :
    f ⬝ᵥ (Γ.kirchhoffMatrix *ᵥ f) =
      ∑ e : Γ.Edge, (∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v) ^ 2 := by
  have hvec : f ᵥ* Γ.incMatrix = Γ.incMatrixᵀ *ᵥ f := (Matrix.mulVec_transpose Γ.incMatrix f).symm
  calc f ⬝ᵥ (Γ.kirchhoffMatrix *ᵥ f)
      = f ⬝ᵥ (Γ.incMatrix *ᵥ (Γ.incMatrixᵀ *ᵥ f)) := by
          rw [kirchhoffMatrix_def, Matrix.mulVec_mulVec]
    _ = (Γ.incMatrixᵀ *ᵥ f) ⬝ᵥ (Γ.incMatrixᵀ *ᵥ f) := by
          rw [Matrix.dotProduct_mulVec, hvec]
    _ = ∑ e : Γ.Edge, (∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v) ^ 2 := by
          simp [dotProduct, sq, incMatrix_transpose_mulVec_apply]

/-- The real-valued oriented adjacency matrix `A(Γ) : Matrix V V ℝ` with entry
`(Γ.pairAdjCoeff v w : ℝ)`. -/
noncomputable def adjMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Matrix.of fun v w ↦ (Γ.pairAdjCoeff v w : ℝ)

lemma adjMatrix_def (Γ : OrientedHypergraph V) :
    Γ.adjMatrix = Matrix.of fun v w ↦ (Γ.pairAdjCoeff v w : ℝ) := rfl

@[simp, grind =] theorem adjMatrix_apply (Γ : OrientedHypergraph V) (v w : V) :
    Γ.adjMatrix v w = (Γ.pairAdjCoeff v w : ℝ) := rfl

theorem adjMatrix_apply_self (Γ : OrientedHypergraph V) (v : V) : Γ.adjMatrix v v = 0 := by simp

@[simp] theorem adjMatrix_bot : (⊥ : OrientedHypergraph V).adjMatrix = 0 := by
  ext v w
  by_cases h : v = w
  · subst h; simp
  · simp [adjMatrix_apply, pairAdjCoeff_eq_neg_sum_orient h]

@[simp] theorem negOrient_adjMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.adjMatrix = Γ.adjMatrix := by ext v w; simp

/-- The oriented adjacency matrix `Γ.adjMatrix` is symmetric. -/
theorem isSymm_adjMatrix (Γ : OrientedHypergraph V) : Γ.adjMatrix.IsSymm := by
  ext v w; simp [Matrix.transpose_apply, pairAdjCoeff_comm]

/-- The oriented adjacency matrix `Γ.adjMatrix` is Hermitian. -/
theorem isHermitian_adjMatrix (Γ : OrientedHypergraph V) : Γ.adjMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_adjMatrix

/-- `Γ.adjMatrix = 0` holds if and only if every pair adjacency coefficient vanishes. -/
theorem adjMatrix_eq_zero_iff (Γ : OrientedHypergraph V) :
    Γ.adjMatrix = 0 ↔ ∀ v w : V, Γ.pairAdjCoeff v w = 0 := by
  refine ⟨fun h v w ↦ ?_, fun h ↦ by ext v w; simp [h v w]⟩
  simpa [adjMatrix_apply] using congrFun (congrFun h v) w

/-- On an unoriented hypergraph, distinct vertices `(v, w)` have adjacency entry
`-#{e ∈ Γ.edgeFinset | v ∈ e ∧ w ∈ e}`. -/
theorem IsUnoriented.adjMatrix_apply_of_ne [DecidableEq V] {Γ : OrientedHypergraph V}
    (hu : Γ.IsUnoriented) {v w : V} (h : v ≠ w) :
    Γ.adjMatrix v w = -(#(Γ.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) : ℝ) := by
  rw [adjMatrix_apply, hu.pairAdjCoeff_eq_neg_card_filter h]; simp

end Incidence

/-! ### Degree Scaling Matrices and the Kirchhoff Identity `K = D - A` -/

section DegreeMatricesBase

variable {V : Type*} [DecidableEq V]

/-- The diagonal degree matrix `D(Γ)` with `(v, v)` entry `(Γ.degree v : ℝ)`. -/
noncomputable def degMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Γ.degree v : ℝ)

lemma degMatrix_def (Γ : OrientedHypergraph V) :
    Γ.degMatrix = Matrix.diagonal fun v ↦ (Γ.degree v : ℝ) := rfl

@[simp, grind =] theorem degMatrix_apply_self (Γ : OrientedHypergraph V) (v : V) :
    Γ.degMatrix v v = (Γ.degree v : ℝ) := by simp [degMatrix_def]

@[simp, grind =] theorem degMatrix_apply_of_ne (Γ : OrientedHypergraph V) {v w : V} (h : v ≠ w) :
    Γ.degMatrix v w = 0 := by simp [degMatrix_def, h]

theorem isSymm_degMatrix (Γ : OrientedHypergraph V) : Γ.degMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

theorem isHermitian_degMatrix (Γ : OrientedHypergraph V) : Γ.degMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_degMatrix

@[simp] theorem degMatrix_bot : (⊥ : OrientedHypergraph V).degMatrix = 0 := by
  ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem negOrient_degMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.degMatrix = Γ.degMatrix := by ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem underlying_degMatrix (Γ : OrientedHypergraph V) :
    Γ.underlying.degMatrix = Γ.degMatrix := by ext v w; by_cases h : v = w <;> simp [h]

/-- The Moore–Penrose inverse degree matrix `D(Γ)⁻¹` with `(v, v)` entry `(Γ.degree v : ℝ)⁻¹`
(evaluating to `0` at isolated vertices). -/
noncomputable def invDegMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Γ.degree v : ℝ)⁻¹

lemma invDegMatrix_def (Γ : OrientedHypergraph V) :
    Γ.invDegMatrix = Matrix.diagonal fun v ↦ (Γ.degree v : ℝ)⁻¹ := rfl

@[simp, grind =] theorem invDegMatrix_apply_self (Γ : OrientedHypergraph V) (v : V) :
    Γ.invDegMatrix v v = (Γ.degree v : ℝ)⁻¹ := by simp [invDegMatrix_def]

@[simp, grind =] theorem invDegMatrix_apply_of_ne (Γ : OrientedHypergraph V) {v w : V}
    (h : v ≠ w) : Γ.invDegMatrix v w = 0 := by simp [invDegMatrix_def, h]

theorem isSymm_invDegMatrix (Γ : OrientedHypergraph V) : Γ.invDegMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

theorem isHermitian_invDegMatrix (Γ : OrientedHypergraph V) : Γ.invDegMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_invDegMatrix

@[simp] theorem invDegMatrix_bot : (⊥ : OrientedHypergraph V).invDegMatrix = 0 := by
  ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem negOrient_invDegMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.invDegMatrix = Γ.invDegMatrix := by ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem underlying_invDegMatrix (Γ : OrientedHypergraph V) :
    Γ.underlying.invDegMatrix = Γ.invDegMatrix := by ext v w; by_cases h : v = w <;> simp [h]

/-- The diagonal degree square-root matrix `D(Γ)^{1/2}` with `(v, v)` entry
`Real.sqrt (Γ.degree v)`. -/
noncomputable def sqrtDegMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ Real.sqrt (Γ.degree v)

lemma sqrtDegMatrix_def (Γ : OrientedHypergraph V) :
    Γ.sqrtDegMatrix = Matrix.diagonal fun v ↦ Real.sqrt (Γ.degree v) := rfl

@[simp, grind =] theorem sqrtDegMatrix_apply_self (Γ : OrientedHypergraph V) (v : V) :
    Γ.sqrtDegMatrix v v = Real.sqrt (Γ.degree v) := by simp [sqrtDegMatrix_def]

@[simp, grind =] theorem sqrtDegMatrix_apply_of_ne (Γ : OrientedHypergraph V) {v w : V}
    (h : v ≠ w) : Γ.sqrtDegMatrix v w = 0 := by simp [sqrtDegMatrix_def, h]

theorem isSymm_sqrtDegMatrix (Γ : OrientedHypergraph V) : Γ.sqrtDegMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

theorem isHermitian_sqrtDegMatrix (Γ : OrientedHypergraph V) : Γ.sqrtDegMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_sqrtDegMatrix

@[simp] theorem sqrtDegMatrix_bot : (⊥ : OrientedHypergraph V).sqrtDegMatrix = 0 := by
  ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem negOrient_sqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.sqrtDegMatrix = Γ.sqrtDegMatrix := by ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem underlying_sqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.underlying.sqrtDegMatrix = Γ.sqrtDegMatrix := by ext v w; by_cases h : v = w <;> simp [h]

/-- The Moore–Penrose inverse square-root degree matrix `D(Γ)^{-1/2}` with `(v, v)` entry
`(Real.sqrt (Γ.degree v))⁻¹` (evaluating to `0` at isolated vertices). -/
noncomputable def invSqrtDegMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Real.sqrt (Γ.degree v))⁻¹

lemma invSqrtDegMatrix_def (Γ : OrientedHypergraph V) :
    Γ.invSqrtDegMatrix = Matrix.diagonal fun v ↦ (Real.sqrt (Γ.degree v))⁻¹ := rfl

@[simp, grind =] theorem invSqrtDegMatrix_apply_self (Γ : OrientedHypergraph V) (v : V) :
    Γ.invSqrtDegMatrix v v = (Real.sqrt (Γ.degree v))⁻¹ := by simp [invSqrtDegMatrix_def]

@[simp, grind =] theorem invSqrtDegMatrix_apply_of_ne (Γ : OrientedHypergraph V) {v w : V}
    (h : v ≠ w) : Γ.invSqrtDegMatrix v w = 0 := by simp [invSqrtDegMatrix_def, h]

theorem isSymm_invSqrtDegMatrix (Γ : OrientedHypergraph V) : Γ.invSqrtDegMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

theorem isHermitian_invSqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.invSqrtDegMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_invSqrtDegMatrix

@[simp] theorem invSqrtDegMatrix_bot : (⊥ : OrientedHypergraph V).invSqrtDegMatrix = 0 := by
  ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem negOrient_invSqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.invSqrtDegMatrix = Γ.invSqrtDegMatrix := by ext v w; by_cases h : v = w <;> simp [h]

@[simp] theorem underlying_invSqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.underlying.invSqrtDegMatrix = Γ.invSqrtDegMatrix := by
  ext v w; by_cases h : v = w <;> simp [h]

end DegreeMatricesBase

section DegreeMatrices

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =] theorem degMatrix_mulVec_apply (Γ : OrientedHypergraph V) (f : V → ℝ) (v : V) :
    (Γ.degMatrix *ᵥ f) v = (Γ.degree v : ℝ) * f v := by
  rw [degMatrix_def, Matrix.mulVec_diagonal]

@[simp, grind =] theorem invDegMatrix_mulVec_apply (Γ : OrientedHypergraph V) (f : V → ℝ)
    (v : V) : (Γ.invDegMatrix *ᵥ f) v = (Γ.degree v : ℝ)⁻¹ * f v := by
  rw [invDegMatrix_def, Matrix.mulVec_diagonal]

@[simp, grind =] theorem sqrtDegMatrix_mulVec_apply (Γ : OrientedHypergraph V) (f : V → ℝ)
    (v : V) : (Γ.sqrtDegMatrix *ᵥ f) v = Real.sqrt (Γ.degree v) * f v := by
  rw [sqrtDegMatrix_def, Matrix.mulVec_diagonal]

@[simp, grind =] theorem invSqrtDegMatrix_mulVec_apply (Γ : OrientedHypergraph V) (f : V → ℝ)
    (v : V) : (Γ.invSqrtDegMatrix *ᵥ f) v = (Real.sqrt (Γ.degree v))⁻¹ * f v := by
  rw [invSqrtDegMatrix_def, Matrix.mulVec_diagonal]

theorem degMatrix_mul_invDegMatrix (Γ : OrientedHypergraph V) :
    Γ.degMatrix * Γ.invDegMatrix =
      Matrix.diagonal fun v ↦ if Γ.degree v = 0 then (0 : ℝ) else 1 := by
  rw [degMatrix_def, invDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; by_cases hv : Γ.degree v = 0 <;> simp [hv]

theorem invDegMatrix_mul_degMatrix (Γ : OrientedHypergraph V) :
    Γ.invDegMatrix * Γ.degMatrix =
      Matrix.diagonal fun v ↦ if Γ.degree v = 0 then (0 : ℝ) else 1 := by
  rw [invDegMatrix_def, degMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; by_cases hv : Γ.degree v = 0 <;> simp [hv]

theorem degMatrix_mul_invDegMatrix_eq_one {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.degMatrix * Γ.invDegMatrix = 1 := by
  rw [degMatrix_mul_invDegMatrix, ← Matrix.diagonal_one]
  congr 1; funext v; simp [(hdeg v).ne']

theorem invDegMatrix_mul_degMatrix_eq_one {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.invDegMatrix * Γ.degMatrix = 1 := by
  rw [invDegMatrix_mul_degMatrix, ← Matrix.diagonal_one]
  congr 1; funext v; simp [(hdeg v).ne']

theorem sqrtDegMatrix_mul_invSqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.sqrtDegMatrix * Γ.invSqrtDegMatrix =
      Matrix.diagonal fun v ↦ if Γ.degree v = 0 then (0 : ℝ) else 1 := by
  rw [sqrtDegMatrix_def, invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; by_cases hv : Γ.degree v = 0 <;> simp [hv]

theorem invSqrtDegMatrix_mul_sqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.invSqrtDegMatrix * Γ.sqrtDegMatrix =
      Matrix.diagonal fun v ↦ if Γ.degree v = 0 then (0 : ℝ) else 1 := by
  rw [invSqrtDegMatrix_def, sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; by_cases hv : Γ.degree v = 0 <;> simp [hv]

theorem sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.sqrtDegMatrix * Γ.invSqrtDegMatrix = 1 := by
  rw [sqrtDegMatrix_mul_invSqrtDegMatrix, ← Matrix.diagonal_one]
  congr 1; funext v; simp [(hdeg v).ne']

theorem invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.invSqrtDegMatrix * Γ.sqrtDegMatrix = 1 := by
  rw [invSqrtDegMatrix_mul_sqrtDegMatrix, ← Matrix.diagonal_one]
  congr 1; funext v; simp [(hdeg v).ne']

theorem sqrtDegMatrix_mul_sqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.sqrtDegMatrix * Γ.sqrtDegMatrix = Γ.degMatrix := by
  rw [sqrtDegMatrix_def, degMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; exact Real.mul_self_sqrt (Nat.cast_nonneg _)

theorem invSqrtDegMatrix_mul_invSqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.invSqrtDegMatrix * Γ.invSqrtDegMatrix = Γ.invDegMatrix := by
  rw [invSqrtDegMatrix_def, invDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v; rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem sqrtDegMatrix_mul_invDegMatrix (Γ : OrientedHypergraph V) :
    Γ.sqrtDegMatrix * Γ.invDegMatrix = Γ.invSqrtDegMatrix := by
  rw [sqrtDegMatrix_def, invDegMatrix_def, invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v
  by_cases hv : Γ.degree v = 0
  · simp [hv]
  · have hpos : (0 : ℝ) < Γ.degree v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
    have hne : Real.sqrt (Γ.degree v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    nth_rw 2 [← Real.mul_self_sqrt hpos.le]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

theorem invDegMatrix_mul_sqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.invDegMatrix * Γ.sqrtDegMatrix = Γ.invSqrtDegMatrix := by
  rw [invDegMatrix_def, sqrtDegMatrix_def, invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v
  by_cases hv : Γ.degree v = 0
  · simp [hv]
  · have hpos : (0 : ℝ) < Γ.degree v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
    have hne : Real.sqrt (Γ.degree v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    nth_rw 1 [← Real.mul_self_sqrt hpos.le]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hne, mul_one]

theorem degMatrix_mul_invSqrtDegMatrix (Γ : OrientedHypergraph V) :
    Γ.degMatrix * Γ.invSqrtDegMatrix = Γ.sqrtDegMatrix := by
  rw [degMatrix_def, invSqrtDegMatrix_def, sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext v
  by_cases hv : Γ.degree v = 0
  · simp [hv]
  · have hpos : (0 : ℝ) < Γ.degree v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
    have hne : Real.sqrt (Γ.degree v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    nth_rw 1 [← Real.mul_self_sqrt hpos.le]
    rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

theorem sqrtDegMatrix_mulVec_injective {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) :
    Function.Injective (Γ.sqrtDegMatrix *ᵥ ·) := by
  intro f g hfg
  have h := congrArg (Γ.invSqrtDegMatrix *ᵥ ·) hfg
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg,
    Matrix.one_mulVec, Matrix.one_mulVec] at h

/-- Fundamental Kirchhoff Laplacian identity `K(Γ) = D(Γ) - A(Γ)`. -/
theorem kirchhoffMatrix_eq_degMatrix_sub_adjMatrix (Γ : OrientedHypergraph V) :
    Γ.kirchhoffMatrix = Γ.degMatrix - Γ.adjMatrix := by
  ext v w; rw [Matrix.sub_apply]
  by_cases hvw : v = w
  · subst hvw; rw [kirchhoffMatrix_apply_self, degMatrix_apply_self, adjMatrix_apply_self, sub_zero]
  · rw [kirchhoffMatrix_apply_of_ne hvw, degMatrix_apply_of_ne Γ hvw, adjMatrix_apply, zero_sub]

theorem kirchhoffMatrix_eq_degMatrix_iff_adjMatrix_eq_zero (Γ : OrientedHypergraph V) :
    Γ.kirchhoffMatrix = Γ.degMatrix ↔ Γ.adjMatrix = 0 := by
  rw [kirchhoffMatrix_eq_degMatrix_sub_adjMatrix, sub_eq_self]

end DegreeMatrices

/-! ### Normalized, Symmetric Normalized, and Edge Laplacians -/

section Laplacians

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_ite_mem_eq_degree (Γ : OrientedHypergraph V) (v : V) (c : ℝ) :
    (∑ e ∈ Γ.edgeFinset, if v ∈ e then c else 0) = (Γ.degree v : ℝ) * c := by
  have hcard : #(Γ.edgeFinset.filter fun e ↦ v ∈ e) = #(Γ.incEdgeFinset v) := by
    rw [incEdgeFinset_def]; congr!
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard, Γ.card_incEdgeFinset v, mul_comm]

private lemma inv_sqrt_mul_self_mul_inv_sqrt {n : ℕ} (hn : n ≠ 0) :
    (Real.sqrt n)⁻¹ * (n : ℝ) * (Real.sqrt n)⁻¹ = 1 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  nth_rw 2 [← Real.mul_self_sqrt hpos.le]
  rw [← mul_assoc (Real.sqrt n)⁻¹ (Real.sqrt n) _, inv_mul_cancel₀ hne, one_mul,
    mul_inv_cancel₀ hne]

private lemma proj_mul_kirchhoffMatrix (Γ : OrientedHypergraph V) :
    (Matrix.diagonal fun v ↦ if Γ.degree v = 0 then (0 : ℝ) else 1) * Γ.kirchhoffMatrix =
      Γ.kirchhoffMatrix := by
  ext v w; rw [Matrix.diagonal_mul]
  by_cases hv : Γ.degree v = 0
  · simp [hv, kirchhoffMatrix_apply_eq_zero_of_degree_eq_zero_left hv]
  · simp [hv]

private lemma kirchhoffMatrix_mul_proj (Γ : OrientedHypergraph V) :
    Γ.kirchhoffMatrix * (Matrix.diagonal fun v ↦ if Γ.degree v = 0 then (0 : ℝ) else 1) =
      Γ.kirchhoffMatrix := by
  ext v w; rw [Matrix.mul_diagonal]
  by_cases hw : Γ.degree w = 0
  · simp [hw, kirchhoffMatrix_apply_eq_zero_of_degree_eq_zero_right hw]
  · simp [hw]

/-- The row-normalized hypergraph Laplacian `L(Γ) = D(Γ)⁻¹ K(Γ)`. -/
noncomputable def normLapMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Γ.invDegMatrix * Γ.kirchhoffMatrix

lemma normLapMatrix_def (Γ : OrientedHypergraph V) :
    Γ.normLapMatrix = Γ.invDegMatrix * Γ.kirchhoffMatrix := rfl

theorem normLapMatrix_apply (Γ : OrientedHypergraph V) (v w : V) :
    Γ.normLapMatrix v w = (Γ.degree v : ℝ)⁻¹ * Γ.kirchhoffMatrix v w := by
  rw [normLapMatrix_def, invDegMatrix_def, Matrix.diagonal_mul]

theorem normLapMatrix_apply_self (Γ : OrientedHypergraph V) (v : V) :
    Γ.normLapMatrix v v = if Γ.degree v = 0 then 0 else 1 := by
  rw [normLapMatrix_apply, kirchhoffMatrix_apply_self]
  by_cases hv : Γ.degree v = 0 <;> simp [hv]

theorem normLapMatrix_apply_of_ne {Γ : OrientedHypergraph V} {v w : V} (h : v ≠ w) :
    Γ.normLapMatrix v w = -(Γ.degree v : ℝ)⁻¹ * Γ.adjMatrix v w := by
  rw [normLapMatrix_apply, kirchhoffMatrix_apply_of_ne h, adjMatrix_apply, mul_neg, neg_mul]

@[simp] theorem normLapMatrix_bot : (⊥ : OrientedHypergraph V).normLapMatrix = 0 := by
  simp [normLapMatrix_def]

@[simp] theorem negOrient_normLapMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.normLapMatrix = Γ.normLapMatrix := by simp [normLapMatrix_def]

theorem normLapMatrix_eq_sub_invDegMatrix_mul_adjMatrix (Γ : OrientedHypergraph V) :
    Γ.normLapMatrix = Γ.invDegMatrix * Γ.degMatrix - Γ.invDegMatrix * Γ.adjMatrix := by
  rw [normLapMatrix_def, kirchhoffMatrix_eq_degMatrix_sub_adjMatrix, Matrix.mul_sub]

/-- When every vertex has positive degree, `L(Γ) = I - D(Γ)⁻¹ A(Γ)`. -/
theorem normLapMatrix_eq_one_sub_invDegMatrix_mul_adjMatrix {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.normLapMatrix = 1 - Γ.invDegMatrix * Γ.adjMatrix := by
  rw [normLapMatrix_eq_sub_invDegMatrix_mul_adjMatrix, invDegMatrix_mul_degMatrix_eq_one hdeg]

/-- Vertex-wise action of `Γ.normLapMatrix`:
`(L f)(v) = f(v) - (deg v)⁻¹ ∑ w, A_{v,w} f(w)` whenever `0 < Γ.degree v`. -/
theorem normLapMatrix_mulVec_apply {Γ : OrientedHypergraph V} (f : V → ℝ) {v : V}
    (hv : 0 < Γ.degree v) :
    (Γ.normLapMatrix *ᵥ f) v = f v - (Γ.degree v : ℝ)⁻¹ * ∑ w : V, Γ.adjMatrix v w * f w := by
  have hdeg_ne : (Γ.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  rw [normLapMatrix_def, ← Matrix.mulVec_mulVec, invDegMatrix_mulVec_apply,
    kirchhoffMatrix_eq_degMatrix_sub_adjMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    degMatrix_mulVec_apply, Matrix.mulVec]
  simp only [dotProduct]
  rw [mul_sub, inv_mul_cancel_left₀ hdeg_ne]

/-- On an unoriented `c`-uniform hypergraph with positive vertex degrees, the all-ones vector is
an eigenvector of `Γ.normLapMatrix` with eigenvalue `c`. -/
theorem normLapMatrix_mulVec_one_of_isUnoriented_isUniform {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    Γ.normLapMatrix *ᵥ (1 : V → ℝ) = (c : ℝ) • (1 : V → ℝ) := by
  ext v
  have hK : (Γ.kirchhoffMatrix *ᵥ (1 : V → ℝ)) v = (Γ.degree v : ℝ) * c := by
    simp only [Matrix.mulVec, dotProduct, kirchhoffMatrix_apply, Pi.one_apply, mul_one]
    rw [Finset.sum_comm, Finset.sum_coe_sort Γ.edgeFinset (fun e ↦ ∑ w : V,
      ((Γ.orient v (e : Set V) : ℤ) : ℝ) * ((Γ.orient w (e : Set V) : ℤ) : ℝ))]
    have hterm : ∀ e ∈ Γ.edgeFinset,
        (∑ w : V, ((Γ.orient v (e : Set V) : ℤ) : ℝ) * ((Γ.orient w (e : Set V) : ℤ) : ℝ)) =
          if v ∈ e then (c : ℝ) else 0 := fun e he ↦ by
      split_ifs with hv
      · rw [← Finset.sum_subset (Finset.subset_univ e)]
        · have hconst : ∀ w ∈ e,
              ((Γ.orient v (e : Set V) : ℤ) : ℝ) * ((Γ.orient w (e : Set V) : ℤ) : ℝ) = 1 :=
            fun w hw ↦ by
              rcases hu with hin | hout
              · have h1 := (isAllInput_iff_forall_mem.mp hin) _ (mem_edgeFinset.mp he) v hv
                have h2 := (isAllInput_iff_forall_mem.mp hin) _ (mem_edgeFinset.mp he) w hw
                simp [isInput_iff.mp h1, isInput_iff.mp h2]
              · have h1 := (isAllOutput_iff_forall_mem.mp hout) _ (mem_edgeFinset.mp he) v hv
                have h2 := (isAllOutput_iff_forall_mem.mp hout) _ (mem_edgeFinset.mp he) w hw
                simp [isOutput_iff.mp h1, isOutput_iff.mp h2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
            hc.card_eq_of_mem_edgeFinset he]
        · intro w _ hw; rw [Γ.orient_eq_zero_of_notMem (v := w) (by simpa using hw)]; simp
      · rw [Γ.orient_eq_zero_of_notMem (by simpa using hv)]; simp
    rw [Finset.sum_congr rfl hterm, sum_ite_mem_eq_degree]
  rw [normLapMatrix_def, ← Matrix.mulVec_mulVec, invDegMatrix_mulVec_apply, hK,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (hdeg v).ne'), Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]

/-- Under positive vertex degrees, `L(Γ) = I` holds if and only if `A(Γ) = 0`. -/
theorem normLapMatrix_eq_one_iff_adjMatrix_eq_zero {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.normLapMatrix = 1 ↔ Γ.adjMatrix = 0 := by
  rw [normLapMatrix_eq_one_sub_invDegMatrix_mul_adjMatrix hdeg, sub_eq_self]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mul_zero]⟩
  have hmul := congrArg (Γ.degMatrix * ·) h
  rwa [Matrix.mul_zero, ← Matrix.mul_assoc, degMatrix_mul_invDegMatrix_eq_one hdeg,
    Matrix.one_mul] at hmul

theorem trace_normLapMatrix (Γ : OrientedHypergraph V) :
    Γ.normLapMatrix.trace = ∑ v : V, if Γ.degree v = 0 then (0 : ℝ) else 1 := by
  simp [Matrix.trace, normLapMatrix_apply_self]

theorem trace_normLapMatrix_eq_card {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) :
    Γ.normLapMatrix.trace = (Fintype.card V : ℝ) := by
  rw [trace_normLapMatrix]; simp [fun v ↦ (hdeg v).ne']

/-- The symmetric normalized hypergraph Laplacian `ℒ(Γ) = D(Γ)^{-1/2} K(Γ) D(Γ)^{-1/2}`. -/
noncomputable def symNormLapMatrix (Γ : OrientedHypergraph V) : Matrix V V ℝ :=
  Γ.invSqrtDegMatrix * Γ.kirchhoffMatrix * Γ.invSqrtDegMatrix

lemma symNormLapMatrix_def (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix = Γ.invSqrtDegMatrix * Γ.kirchhoffMatrix * Γ.invSqrtDegMatrix := rfl

theorem symNormLapMatrix_apply (Γ : OrientedHypergraph V) (v w : V) :
    Γ.symNormLapMatrix v w =
      (Real.sqrt (Γ.degree v))⁻¹ * Γ.kirchhoffMatrix v w * (Real.sqrt (Γ.degree w))⁻¹ := by
  rw [symNormLapMatrix_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

@[simp] theorem symNormLapMatrix_bot : (⊥ : OrientedHypergraph V).symNormLapMatrix = 0 := by
  simp [symNormLapMatrix_def]

@[simp] theorem negOrient_symNormLapMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.symNormLapMatrix = Γ.symNormLapMatrix := by simp [symNormLapMatrix_def]

/-- Gram factorization `ℒ(Γ) = (D(Γ)^{-1/2} I(Γ)) (D(Γ)^{-1/2} I(Γ))ᵀ`. -/
theorem symNormLapMatrix_eq_mul_transpose (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix =
      (Γ.invSqrtDegMatrix * Γ.incMatrix) * (Γ.invSqrtDegMatrix * Γ.incMatrix)ᵀ := by
  rw [symNormLapMatrix_def, kirchhoffMatrix_def, Matrix.transpose_mul, Γ.isSymm_invSqrtDegMatrix.eq]
  simp only [Matrix.mul_assoc]

theorem isSymm_symNormLapMatrix (Γ : OrientedHypergraph V) : Γ.symNormLapMatrix.IsSymm := by
  rw [Matrix.IsSymm, symNormLapMatrix_eq_mul_transpose, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem isHermitian_symNormLapMatrix (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_symNormLapMatrix

theorem posSemidef_symNormLapMatrix (Γ : OrientedHypergraph V) : Γ.symNormLapMatrix.PosSemidef := by
  rw [symNormLapMatrix_eq_mul_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Unconditional congruence identity `D(Γ)^{1/2} ℒ(Γ) D(Γ)^{1/2} = K(Γ)`. -/
theorem sqrtDegMatrix_mul_symNormLapMatrix_mul_sqrtDegMatrix_eq_kirchhoffMatrix
    (Γ : OrientedHypergraph V) :
    Γ.sqrtDegMatrix * Γ.symNormLapMatrix * Γ.sqrtDegMatrix = Γ.kirchhoffMatrix := by
  calc Γ.sqrtDegMatrix * Γ.symNormLapMatrix * Γ.sqrtDegMatrix
      = (Γ.sqrtDegMatrix * Γ.invSqrtDegMatrix) * Γ.kirchhoffMatrix *
          (Γ.invSqrtDegMatrix * Γ.sqrtDegMatrix) := by
          rw [symNormLapMatrix_def]; simp only [Matrix.mul_assoc]
    _ = Γ.kirchhoffMatrix := by
          rw [sqrtDegMatrix_mul_invSqrtDegMatrix, invSqrtDegMatrix_mul_sqrtDegMatrix,
            proj_mul_kirchhoffMatrix, kirchhoffMatrix_mul_proj]

/-- Unconditional intertwining `ℒ(Γ) D(Γ)^{1/2} = D(Γ)^{1/2} L(Γ)`. -/
theorem symNormLapMatrix_mul_sqrtDegMatrix_eq_sqrtDegMatrix_mul_normLapMatrix
    (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix * Γ.sqrtDegMatrix = Γ.sqrtDegMatrix * Γ.normLapMatrix := by
  calc Γ.symNormLapMatrix * Γ.sqrtDegMatrix
      = Γ.invSqrtDegMatrix * (Γ.kirchhoffMatrix * (Γ.invSqrtDegMatrix * Γ.sqrtDegMatrix)) := by
          rw [symNormLapMatrix_def]; simp only [Matrix.mul_assoc]
    _ = Γ.invSqrtDegMatrix * Γ.kirchhoffMatrix := by
          rw [invSqrtDegMatrix_mul_sqrtDegMatrix, kirchhoffMatrix_mul_proj]
    _ = (Γ.sqrtDegMatrix * Γ.invDegMatrix) * Γ.kirchhoffMatrix := by
          rw [sqrtDegMatrix_mul_invDegMatrix]
    _ = Γ.sqrtDegMatrix * Γ.normLapMatrix := by rw [normLapMatrix_def, Matrix.mul_assoc]

theorem symNormLapMatrix_mulVec_sqrtDeg (Γ : OrientedHypergraph V) (f : V → ℝ) :
    Γ.symNormLapMatrix *ᵥ (Γ.sqrtDegMatrix *ᵥ f) = Γ.sqrtDegMatrix *ᵥ (Γ.normLapMatrix *ᵥ f) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    symNormLapMatrix_mul_sqrtDegMatrix_eq_sqrtDegMatrix_mul_normLapMatrix]

/-- Similarity bridge for eigenvectors: when `∀ v, 0 < Γ.degree v`, `D^{1/2} f` is a
`μ`-eigenvector of `Γ.symNormLapMatrix` if and only if `f` is a `μ`-eigenvector of
`Γ.normLapMatrix`. -/
theorem symNormLapMatrix_mulVec_sqrtDeg_iff {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (f : V → ℝ) (μ : ℝ) :
    Γ.symNormLapMatrix *ᵥ (Γ.sqrtDegMatrix *ᵥ f) = μ • (Γ.sqrtDegMatrix *ᵥ f) ↔
      Γ.normLapMatrix *ᵥ f = μ • f := by
  rw [symNormLapMatrix_mulVec_sqrtDeg, ← Matrix.mulVec_smul]
  exact (sqrtDegMatrix_mulVec_injective hdeg).eq_iff

theorem normLapMatrix_mulVec_invSqrtDeg (Γ : OrientedHypergraph V) (g : V → ℝ) :
    Γ.normLapMatrix *ᵥ (Γ.invSqrtDegMatrix *ᵥ g) =
      Γ.invSqrtDegMatrix *ᵥ (Γ.symNormLapMatrix *ᵥ g) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc Γ.normLapMatrix * Γ.invSqrtDegMatrix
      = Γ.invDegMatrix * (Γ.kirchhoffMatrix * Γ.invSqrtDegMatrix) := by
          rw [normLapMatrix_def, Matrix.mul_assoc]
    _ = Γ.invDegMatrix * ((Γ.sqrtDegMatrix * Γ.invSqrtDegMatrix) * Γ.kirchhoffMatrix *
          Γ.invSqrtDegMatrix) := by
          rw [sqrtDegMatrix_mul_invSqrtDegMatrix, proj_mul_kirchhoffMatrix]
    _ = (Γ.invDegMatrix * Γ.sqrtDegMatrix) * Γ.symNormLapMatrix := by
          rw [symNormLapMatrix_def]; simp only [Matrix.mul_assoc]
    _ = Γ.invSqrtDegMatrix * Γ.symNormLapMatrix := by rw [invDegMatrix_mul_sqrtDegMatrix]

/-- Under positive vertex degrees, `ℒ(Γ) = I` holds if and only if `A(Γ) = 0`. -/
theorem symNormLapMatrix_eq_one_iff_adjMatrix_eq_zero {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) : Γ.symNormLapMatrix = 1 ↔ Γ.adjMatrix = 0 := by
  constructor
  · intro h
    have hmul := congrArg (fun M ↦ Γ.sqrtDegMatrix * M * Γ.sqrtDegMatrix) h
    rw [sqrtDegMatrix_mul_symNormLapMatrix_mul_sqrtDegMatrix_eq_kirchhoffMatrix, Matrix.mul_one,
      sqrtDegMatrix_mul_sqrtDegMatrix] at hmul
    exact (kirchhoffMatrix_eq_degMatrix_iff_adjMatrix_eq_zero Γ).mp hmul
  · intro h
    have hk : Γ.kirchhoffMatrix = Γ.degMatrix :=
      (kirchhoffMatrix_eq_degMatrix_iff_adjMatrix_eq_zero Γ).mpr h
    rw [symNormLapMatrix_def, hk, Matrix.mul_assoc, degMatrix_mul_invSqrtDegMatrix,
      invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg]

theorem trace_symNormLapMatrix (Γ : OrientedHypergraph V) :
    Γ.symNormLapMatrix.trace = ∑ v : V, if Γ.degree v = 0 then (0 : ℝ) else 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, symNormLapMatrix_apply, kirchhoffMatrix_apply_self]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : Γ.degree v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]; exact inv_sqrt_mul_self_mul_inv_sqrt hv

theorem trace_symNormLapMatrix_eq_card {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v) :
    Γ.symNormLapMatrix.trace = (Fintype.card V : ℝ) := by
  rw [trace_symNormLapMatrix]; simp [fun v ↦ (hdeg v).ne']

/-- The edge Laplacian `L¹(Γ) = I(Γ)ᵀ D(Γ)⁻¹ I(Γ) : Matrix Γ.Edge Γ.Edge ℝ`. -/
noncomputable def edgeLapMatrix (Γ : OrientedHypergraph V) : Matrix Γ.Edge Γ.Edge ℝ :=
  Γ.incMatrixᵀ * Γ.invDegMatrix * Γ.incMatrix

lemma edgeLapMatrix_def (Γ : OrientedHypergraph V) :
    Γ.edgeLapMatrix = Γ.incMatrixᵀ * Γ.invDegMatrix * Γ.incMatrix := rfl

theorem edgeLapMatrix_apply (Γ : OrientedHypergraph V) (e₁ e₂ : Γ.Edge) :
    Γ.edgeLapMatrix e₁ e₂ =
      ∑ v : V, (Γ.degree v : ℝ)⁻¹ *
        ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) * ((Γ.orient v (e₂.val : Set V) : ℤ) : ℝ) := by
  rw [edgeLapMatrix_def, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incMatrix_apply, invDegMatrix_def,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

@[simp] theorem negOrient_edgeLapMatrix (Γ : OrientedHypergraph V) :
    Γ.negOrient.edgeLapMatrix = Γ.edgeLapMatrix := by
  ext e₁ e₂
  let f₁ : Γ.Edge := ⟨e₁.val, e₁.property⟩
  let f₂ : Γ.Edge := ⟨e₂.val, e₂.property⟩
  change Γ.negOrient.edgeLapMatrix e₁ e₂ = Γ.edgeLapMatrix f₁ f₂
  rw [edgeLapMatrix_apply, edgeLapMatrix_apply]
  dsimp only [f₁, f₂]
  simp

/-- Gram factorization `L¹(Γ) = (D(Γ)^{-1/2} I(Γ))ᵀ (D(Γ)^{-1/2} I(Γ))`. -/
theorem edgeLapMatrix_eq_transpose_mul (Γ : OrientedHypergraph V) :
    Γ.edgeLapMatrix =
      (Γ.invSqrtDegMatrix * Γ.incMatrix)ᵀ * (Γ.invSqrtDegMatrix * Γ.incMatrix) := by
  rw [edgeLapMatrix_def, Matrix.transpose_mul, Γ.isSymm_invSqrtDegMatrix.eq]
  calc Γ.incMatrixᵀ * Γ.invDegMatrix * Γ.incMatrix
      = Γ.incMatrixᵀ * (Γ.invSqrtDegMatrix * Γ.invSqrtDegMatrix) * Γ.incMatrix := by
          rw [invSqrtDegMatrix_mul_invSqrtDegMatrix]
    _ = Γ.incMatrixᵀ * Γ.invSqrtDegMatrix * (Γ.invSqrtDegMatrix * Γ.incMatrix) := by
          simp only [Matrix.mul_assoc]

theorem isSymm_edgeLapMatrix (Γ : OrientedHypergraph V) : Γ.edgeLapMatrix.IsSymm := by
  rw [Matrix.IsSymm, edgeLapMatrix_eq_transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem isHermitian_edgeLapMatrix (Γ : OrientedHypergraph V) : Γ.edgeLapMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_edgeLapMatrix

theorem posSemidef_edgeLapMatrix (Γ : OrientedHypergraph V) : Γ.edgeLapMatrix.PosSemidef := by
  rw [edgeLapMatrix_eq_transpose_mul, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Trace duality between the edge Laplacian and symmetric normalized vertex Laplacian. -/
theorem trace_edgeLapMatrix_eq_trace_symNormLapMatrix (Γ : OrientedHypergraph V) :
    Γ.edgeLapMatrix.trace = Γ.symNormLapMatrix.trace := by
  rw [edgeLapMatrix_eq_transpose_mul, symNormLapMatrix_eq_mul_transpose, Matrix.trace_mul_comm]

/-- On an unoriented `c`-uniform hypergraph with positive vertex degrees, the all-ones edge
function is an eigenvector of `Γ.edgeLapMatrix` with eigenvalue `c`. -/
theorem edgeLapMatrix_mulVec_one_of_isUnoriented_isUniform {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (hu : Γ.IsUnoriented) {c : ℕ} (hc : Γ.IsUniform c) :
    Γ.edgeLapMatrix *ᵥ (1 : Γ.Edge → ℝ) = (c : ℝ) • (1 : Γ.Edge → ℝ) := by
  ext e₁
  simp only [Matrix.mulVec, dotProduct, edgeLapMatrix_apply, Pi.one_apply, mul_one, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ v ∈ (Finset.univ : Finset V),
      (∑ e₂ : Γ.Edge, (Γ.degree v : ℝ)⁻¹ *
        ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) * ((Γ.orient v (e₂.val : Set V) : ℤ) : ℝ)) =
        if v ∈ e₁.val then (1 : ℝ) else 0 := fun v _ ↦ by
    split_ifs with hv
    · have hsum :
          (∑ e₂ : Γ.Edge, ((Γ.orient v (e₂.val : Set V) : ℤ) : ℝ)) =
            ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) * (Γ.degree v : ℝ) := by
        rw [Finset.sum_coe_sort Γ.edgeFinset (fun e ↦ ((Γ.orient v (e : Set V) : ℤ) : ℝ))]
        have hinc : ∀ e₂ ∈ Γ.edgeFinset,
            ((Γ.orient v (e₂ : Set V) : ℤ) : ℝ) =
              if v ∈ e₂ then ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) else 0 := fun e₂ he₂ ↦ by
          split_ifs with hv₂
          · rcases hu with hin | hout
            · have h1 := (isAllInput_iff_forall_mem.mp hin) _ (mem_edgeFinset.mp e₁.property) v hv
              have h2 := (isAllInput_iff_forall_mem.mp hin) _ (mem_edgeFinset.mp he₂) v hv₂
              rw [isInput_iff.mp h1, isInput_iff.mp h2]
            · have h1 := (isAllOutput_iff_forall_mem.mp hout) _ (mem_edgeFinset.mp e₁.property) v hv
              have h2 := (isAllOutput_iff_forall_mem.mp hout) _ (mem_edgeFinset.mp he₂) v hv₂
              rw [isOutput_iff.mp h1, isOutput_iff.mp h2]
          · rw [Γ.orient_eq_zero_of_notMem (by simpa using hv₂)]; simp
        rw [Finset.sum_congr rfl hinc, sum_ite_mem_eq_degree, mul_comm]
      have hmul :
          (∑ e₂ : Γ.Edge, (Γ.degree v : ℝ)⁻¹ *
            ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) * ((Γ.orient v (e₂.val : Set V) : ℤ) : ℝ)) =
            (Γ.degree v : ℝ)⁻¹ * ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) *
              ∑ e₂ : Γ.Edge, ((Γ.orient v (e₂.val : Set V) : ℤ) : ℝ) := by
        rw [Finset.mul_sum]
      have hsq : ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) *
          ((Γ.orient v (e₁.val : Set V) : ℤ) : ℝ) = 1 := by
        simpa [sq] using Γ.incMatrix_apply_sq_of_mem hv
      rw [hmul, hsum, ← mul_assoc, mul_assoc (Γ.degree v : ℝ)⁻¹, hsq, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (hdeg v).ne')]
    · rw [Γ.orient_eq_zero_of_notMem (by simpa using hv)]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hc.card_eq_of_mem_edgeFinset e₁.property]

end Laplacians

/-! ### Degree Inner Product and Rayleigh Quotients -/

section RayleighQuotient

variable {V : Type*} [Fintype V]

/-- The degree-weighted inner product `⟨f, g⟩_Γ = ∑ v, deg_Γ(v) * f(v) * g(v)`. -/
noncomputable def degInner (Γ : OrientedHypergraph V) (f g : V → ℝ) : ℝ :=
  ∑ v : V, (Γ.degree v : ℝ) * f v * g v

lemma degInner_def (Γ : OrientedHypergraph V) (f g : V → ℝ) :
    Γ.degInner f g = ∑ v : V, (Γ.degree v : ℝ) * f v * g v := rfl

theorem degInner_comm (Γ : OrientedHypergraph V) (f g : V → ℝ) :
    Γ.degInner f g = Γ.degInner g f :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

theorem degInner_self_nonneg (Γ : OrientedHypergraph V) (f : V → ℝ) : 0 ≤ Γ.degInner f f :=
  Finset.sum_nonneg fun v _ ↦ by
    rw [show (Γ.degree v : ℝ) * f v * f v = (Γ.degree v : ℝ) * f v ^ 2 from by ring]
    positivity

theorem degInner_add_left (Γ : OrientedHypergraph V) (f₁ f₂ g : V → ℝ) :
    Γ.degInner (f₁ + f₂) g = Γ.degInner f₁ g + Γ.degInner f₂ g := by
  simp only [degInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem degInner_add_right (Γ : OrientedHypergraph V) (f g₁ g₂ : V → ℝ) :
    Γ.degInner f (g₁ + g₂) = Γ.degInner f g₁ + Γ.degInner f g₂ := by
  rw [degInner_comm, degInner_add_left, Γ.degInner_comm f g₁, Γ.degInner_comm f g₂]

theorem degInner_smul_left (Γ : OrientedHypergraph V) (c : ℝ) (f g : V → ℝ) :
    Γ.degInner (c • f) g = c * Γ.degInner f g := by
  simp only [degInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem degInner_smul_right (Γ : OrientedHypergraph V) (c : ℝ) (f g : V → ℝ) :
    Γ.degInner f (c • g) = c * Γ.degInner f g := by
  rw [degInner_comm, degInner_smul_left, degInner_comm]

@[simp] theorem degInner_zero_left (Γ : OrientedHypergraph V) (g : V → ℝ) :
    Γ.degInner 0 g = 0 := by simp [degInner_def]

@[simp] theorem degInner_zero_right (Γ : OrientedHypergraph V) (f : V → ℝ) :
    Γ.degInner f 0 = 0 := by simp [degInner_def]

@[simp] theorem degInner_bot (f g : V → ℝ) :
    (⊥ : OrientedHypergraph V).degInner f g = 0 := by simp [degInner_def]

@[simp] theorem negOrient_degInner (Γ : OrientedHypergraph V) (f g : V → ℝ) :
    Γ.negOrient.degInner f g = Γ.degInner f g := by simp [degInner_def]

@[simp] theorem underlying_degInner (Γ : OrientedHypergraph V) (f g : V → ℝ) :
    Γ.underlying.degInner f g = Γ.degInner f g := by simp [degInner_def]

/-- Under positive vertex degrees, `Γ.degInner` is positive definite. -/
theorem degInner_self_pos_iff {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v)
    (f : V → ℝ) : 0 < Γ.degInner f f ↔ f ≠ 0 := by
  refine ⟨fun h h0 ↦ by subst h0; simp at h, fun hf ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hf
  rw [degInner_def]
  refine Finset.sum_pos' (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀, ?_⟩
  · rw [show (Γ.degree v : ℝ) * f v * f v = (Γ.degree v : ℝ) * f v ^ 2 from by ring]; positivity
  · rw [show (Γ.degree v₀ : ℝ) * f v₀ * f v₀ = (Γ.degree v₀ : ℝ) * f v₀ ^ 2 from by ring]
    exact mul_pos (Nat.cast_pos.mpr (hdeg v₀)) (sq_pos_of_ne_zero hv₀)

section DegInnerMatrices

variable [DecidableEq V]

theorem degInner_eq_dotProduct_degMatrix_mulVec (Γ : OrientedHypergraph V) (f g : V → ℝ) :
    Γ.degInner f g = f ⬝ᵥ (Γ.degMatrix *ᵥ g) := by
  simp only [degInner_def, dotProduct, degMatrix_mulVec_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem degInner_eq_dotProduct_sqrtDeg (Γ : OrientedHypergraph V) (f g : V → ℝ) :
    Γ.degInner f g = (Γ.sqrtDegMatrix *ᵥ f) ⬝ᵥ (Γ.sqrtDegMatrix *ᵥ g) := by
  have hvec : f ᵥ* Γ.sqrtDegMatrix = Γ.sqrtDegMatrix *ᵥ f := by
    rw [← Matrix.mulVec_transpose, Γ.isSymm_sqrtDegMatrix.eq]
  calc Γ.degInner f g
      = f ⬝ᵥ (Γ.degMatrix *ᵥ g) := degInner_eq_dotProduct_degMatrix_mulVec Γ f g
    _ = f ⬝ᵥ (Γ.sqrtDegMatrix *ᵥ (Γ.sqrtDegMatrix *ᵥ g)) := by
          rw [Matrix.mulVec_mulVec, sqrtDegMatrix_mul_sqrtDegMatrix]
    _ = (Γ.sqrtDegMatrix *ᵥ f) ⬝ᵥ (Γ.sqrtDegMatrix *ᵥ g) := by
          rw [Matrix.dotProduct_mulVec, hvec]

/-- Under positive vertex degrees, `⟨f, L g⟩_Γ = fᵀ K g`. -/
theorem degInner_normLapMatrix_mulVec_eq {Γ : OrientedHypergraph V} (hdeg : ∀ v, 0 < Γ.degree v)
    (f g : V → ℝ) : Γ.degInner f (Γ.normLapMatrix *ᵥ g) = f ⬝ᵥ (Γ.kirchhoffMatrix *ᵥ g) := by
  rw [degInner_eq_dotProduct_degMatrix_mulVec, normLapMatrix_def, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, degMatrix_mul_invDegMatrix_eq_one hdeg, Matrix.one_mul]

/-- Under positive vertex degrees, `Γ.normLapMatrix` is self-adjoint for `Γ.degInner`. -/
theorem degInner_normLapMatrix_mulVec_comm {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (f g : V → ℝ) :
    Γ.degInner (Γ.normLapMatrix *ᵥ f) g = Γ.degInner f (Γ.normLapMatrix *ᵥ g) := by
  rw [degInner_comm, degInner_normLapMatrix_mulVec_eq hdeg,
    degInner_normLapMatrix_mulVec_eq hdeg, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Γ.isSymm_kirchhoffMatrix.eq, dotProduct_comm]

end DegInnerMatrices

/-- The vertex Rayleigh quotient `RQ_Γ(f)` of `f : V → ℝ` (`0` when `Γ.degInner f f = 0`). -/
noncomputable def rayleighQuotient (Γ : OrientedHypergraph V) (f : V → ℝ) : ℝ :=
  (∑ e : Γ.Edge, (∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v) ^ 2) /
    Γ.degInner f f

lemma rayleighQuotient_def (Γ : OrientedHypergraph V) (f : V → ℝ) :
    Γ.rayleighQuotient f =
      (∑ e : Γ.Edge, (∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v) ^ 2) /
        Γ.degInner f f := rfl

@[simp] theorem rayleighQuotient_zero (Γ : OrientedHypergraph V) :
    Γ.rayleighQuotient 0 = 0 := by simp [rayleighQuotient_def]

theorem rayleighQuotient_smul (Γ : OrientedHypergraph V) {c : ℝ} (hc : c ≠ 0) (f : V → ℝ) :
    Γ.rayleighQuotient (c • f) = Γ.rayleighQuotient f := by
  have hnum :
      (∑ e : Γ.Edge, (∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * (c • f) v) ^ 2) =
        c ^ 2 *
          ∑ e : Γ.Edge, (∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_pow, Finset.mul_sum]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hden : Γ.degInner (c • f) (c • f) = c ^ 2 * Γ.degInner f f := by
    rw [degInner_smul_left, degInner_smul_right]; ring
  rw [rayleighQuotient_def, rayleighQuotient_def, hnum, hden,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem rayleighQuotient_nonneg (Γ : OrientedHypergraph V) (f : V → ℝ) :
    0 ≤ Γ.rayleighQuotient f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Γ.degInner_self_nonneg f)

@[simp] theorem rayleighQuotient_bot (f : V → ℝ) :
    (⊥ : OrientedHypergraph V).rayleighQuotient f = 0 := by simp [rayleighQuotient_def]

@[simp] theorem negOrient_rayleighQuotient (Γ : OrientedHypergraph V) (f : V → ℝ) :
    Γ.negOrient.rayleighQuotient f = Γ.rayleighQuotient f := by
  rw [rayleighQuotient_def, rayleighQuotient_def, negOrient_degInner]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hneg :
      (∑ v ∈ e.val, ((Γ.negOrient.orient v (e.val : Set V) : ℤ) : ℝ) * f v) =
        - ∑ v ∈ e.val, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * f v := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by simp
  rw [hneg, neg_sq]

/-- Bridge between `Γ.rayleighQuotient f` and `Matrix.rayleighQuotient Γ.symNormLapMatrix` at
`Γ.sqrtDegMatrix *ᵥ f`, valid unconditionally (even with isolated vertices). -/
theorem rayleighQuotient_eq_matrix_rayleighQuotient [DecidableEq V] (Γ : OrientedHypergraph V)
    (f : V → ℝ) :
    Γ.rayleighQuotient f = Matrix.rayleighQuotient Γ.symNormLapMatrix (Γ.sqrtDegMatrix *ᵥ f) := by
  have hvec : f ᵥ* Γ.sqrtDegMatrix = Γ.sqrtDegMatrix *ᵥ f := by
    rw [← Matrix.mulVec_transpose, Γ.isSymm_sqrtDegMatrix.eq]
  rw [rayleighQuotient_def, Matrix.rayleighQuotient_def, ← dotProduct_kirchhoffMatrix_mulVec,
    ← degInner_eq_dotProduct_sqrtDeg]
  congr 1
  calc f ⬝ᵥ (Γ.kirchhoffMatrix *ᵥ f)
      = f ⬝ᵥ ((Γ.sqrtDegMatrix * Γ.symNormLapMatrix * Γ.sqrtDegMatrix) *ᵥ f) := by
          rw [sqrtDegMatrix_mul_symNormLapMatrix_mul_sqrtDegMatrix_eq_kirchhoffMatrix]
    _ = f ⬝ᵥ (Γ.sqrtDegMatrix *ᵥ (Γ.symNormLapMatrix *ᵥ (Γ.sqrtDegMatrix *ᵥ f))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (Γ.sqrtDegMatrix *ᵥ f) ⬝ᵥ (Γ.symNormLapMatrix *ᵥ (Γ.sqrtDegMatrix *ᵥ f)) := by
          rw [Matrix.dotProduct_mulVec, hvec]

theorem rayleighQuotient_eq_degInner_div [DecidableEq V] {Γ : OrientedHypergraph V}
    (hdeg : ∀ v, 0 < Γ.degree v) (f : V → ℝ) :
    Γ.rayleighQuotient f = Γ.degInner f (Γ.normLapMatrix *ᵥ f) / Γ.degInner f f := by
  rw [rayleighQuotient_def, ← dotProduct_kirchhoffMatrix_mulVec,
    degInner_normLapMatrix_mulVec_eq hdeg]

private lemma dotProduct_kirchhoffMatrix_mulVec_eq_degInner_sub_adj (Γ : OrientedHypergraph V)
    (f : V → ℝ) :
    f ⬝ᵥ (Γ.kirchhoffMatrix *ᵥ f) =
      Γ.degInner f f - ∑ v : V, ∑ w : V, Γ.adjMatrix v w * f v * f w := by
  classical
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hrow : ∀ v ∈ (Finset.univ : Finset V),
      (∑ w : V, f v * (Γ.kirchhoffMatrix v w * f w)) =
        (Γ.degree v : ℝ) * f v * f v - ∑ w : V, Γ.adjMatrix v w * f v * f w := fun v _ ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), kirchhoffMatrix_apply_self]
    have hdiag : Γ.adjMatrix v v * f v * f v = 0 := by rw [adjMatrix_apply_self]; simp
    have hadj_sum :
        (∑ w : V, Γ.adjMatrix v w * f v * f w) =
          ∑ w ∈ Finset.univ.erase v, Γ.adjMatrix v w * f v * f w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), hdiag, zero_add]
    rw [hadj_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      rw [kirchhoffMatrix_apply_of_ne (Finset.mem_erase.mp hw).1.symm, adjMatrix_apply]; ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, degInner_def]

/-- Adjacency-sum expansion of `Γ.rayleighQuotient f` when `0 < Γ.degInner f f`. -/
theorem rayleighQuotient_eq_one_sub_adj_div {Γ : OrientedHypergraph V} {f : V → ℝ}
    (hf : 0 < Γ.degInner f f) :
    Γ.rayleighQuotient f =
      1 - (∑ v : V, ∑ w : V, Γ.adjMatrix v w * f v * f w) / Γ.degInner f f := by
  rw [rayleighQuotient_def, ← dotProduct_kirchhoffMatrix_mulVec,
    dotProduct_kirchhoffMatrix_mulVec_eq_degInner_sub_adj, sub_div, div_self hf.ne']

/-- Ordered-pair (`v < w`) expansion of `Γ.rayleighQuotient f` with factor `2`. -/
theorem rayleighQuotient_eq_one_sub_two_mul_adj_div [LinearOrder V] {Γ : OrientedHypergraph V}
    {f : V → ℝ} (hf : 0 < Γ.degInner f f) :
    Γ.rayleighQuotient f =
      1 - (2 * ∑ v : V, ∑ w : V, if v < w then Γ.adjMatrix v w * f v * f w else 0) /
        Γ.degInner f f := by
  rw [rayleighQuotient_eq_one_sub_adj_div hf]
  congr 2
  have hswap :
      (∑ v : V, ∑ w : V, if v < w then Γ.adjMatrix v w * f v * f w else 0) =
        ∑ v : V, ∑ w : V, if w < v then Γ.adjMatrix v w * f v * f w else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : w < v
    · simp only [h, ↓reduceIte, adjMatrix_apply, Γ.pairAdjCoeff_comm w v]; ring
    · simp [h]
  rw [two_mul]
  nth_rw 2 [hswap]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  rcases lt_trichotomy v w with hlt | rfl | hgt
  · simp [hlt, hlt.asymm]
  · simp
  · simp [hgt, hgt.asymm]

/-- The edge Rayleigh quotient `RQ_Γ¹(γ)` of `γ : Γ.Edge → ℝ` for the edge Laplacian
`Γ.edgeLapMatrix`. -/
noncomputable def edgeRayleighQuotient (Γ : OrientedHypergraph V) [DecidableEq V]
    (γ : Γ.Edge → ℝ) : ℝ :=
  Matrix.rayleighQuotient Γ.edgeLapMatrix γ

section EdgeRayleigh

variable [DecidableEq V]

lemma edgeRayleighQuotient_def (Γ : OrientedHypergraph V) (γ : Γ.Edge → ℝ) :
    Γ.edgeRayleighQuotient γ = Matrix.rayleighQuotient Γ.edgeLapMatrix γ := rfl

@[simp] theorem edgeRayleighQuotient_zero (Γ : OrientedHypergraph V) :
    Γ.edgeRayleighQuotient 0 = 0 := by simp [edgeRayleighQuotient_def]

theorem edgeRayleighQuotient_smul (Γ : OrientedHypergraph V) {c : ℝ} (hc : c ≠ 0)
    (γ : Γ.Edge → ℝ) : Γ.edgeRayleighQuotient (c • γ) = Γ.edgeRayleighQuotient γ :=
  Matrix.rayleighQuotient_smul Γ.edgeLapMatrix hc γ

theorem edgeRayleighQuotient_nonneg (Γ : OrientedHypergraph V) (γ : Γ.Edge → ℝ) :
    0 ≤ Γ.edgeRayleighQuotient γ := by
  rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def]
  refine div_nonneg ?_ (Finset.sum_nonneg fun e _ ↦ mul_self_nonneg (γ e))
  simpa only [star_trivial] using Γ.posSemidef_edgeLapMatrix.dotProduct_mulVec_nonneg γ

@[simp] theorem negOrient_edgeRayleighQuotient (Γ : OrientedHypergraph V) (γ : Γ.Edge → ℝ) :
    Γ.negOrient.edgeRayleighQuotient γ = Γ.edgeRayleighQuotient γ :=
  congrArg (fun M : Matrix Γ.Edge Γ.Edge ℝ ↦ Matrix.rayleighQuotient M γ) Γ.negOrient_edgeLapMatrix

/-- Vertex incidence-sum formula for `Γ.edgeRayleighQuotient γ`. -/
theorem edgeRayleighQuotient_eq_sum_vertices (Γ : OrientedHypergraph V) (γ : Γ.Edge → ℝ) :
    Γ.edgeRayleighQuotient γ =
      (∑ v : V, (Γ.degree v : ℝ)⁻¹ *
        (∑ e : Γ.Edge, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * γ e) ^ 2) /
        (∑ e : Γ.Edge, γ e ^ 2) := by
  rw [edgeRayleighQuotient_def, Matrix.rayleighQuotient_def]
  have hvec : γ ᵥ* (Γ.invSqrtDegMatrix * Γ.incMatrix)ᵀ =
      (Γ.invSqrtDegMatrix * Γ.incMatrix) *ᵥ γ :=
    (Matrix.mulVec_transpose (Γ.invSqrtDegMatrix * Γ.incMatrix)ᵀ γ).symm.trans (by simp)
  have hnum :
      γ ⬝ᵥ (Γ.edgeLapMatrix *ᵥ γ) =
        ∑ v : V, (Γ.degree v : ℝ)⁻¹ *
          (∑ e : Γ.Edge, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * γ e) ^ 2 := by
    calc γ ⬝ᵥ (Γ.edgeLapMatrix *ᵥ γ)
        = γ ⬝ᵥ ((Γ.invSqrtDegMatrix * Γ.incMatrix)ᵀ *ᵥ
            ((Γ.invSqrtDegMatrix * Γ.incMatrix) *ᵥ γ)) := by
            rw [edgeLapMatrix_eq_transpose_mul, Matrix.mulVec_mulVec]
      _ = ((Γ.invSqrtDegMatrix * Γ.incMatrix) *ᵥ γ) ⬝ᵥ
            ((Γ.invSqrtDegMatrix * Γ.incMatrix) *ᵥ γ) := by
            rw [Matrix.dotProduct_mulVec, hvec]
      _ = ∑ v : V, (Γ.degree v : ℝ)⁻¹ *
            (∑ e : Γ.Edge, ((Γ.orient v (e.val : Set V) : ℤ) : ℝ) * γ e) ^ 2 := by
            simp only [dotProduct, ← Matrix.mulVec_mulVec, invSqrtDegMatrix_mulVec_apply,
              incMatrix_mulVec_apply]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← sq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hden : γ ⬝ᵥ γ = ∑ e : Γ.Edge, γ e ^ 2 := by simp [dotProduct, sq]
  rw [hnum, hden]

end EdgeRayleigh

end RayleighQuotient

/-! ### Bipartite Diagonal Conjugation and Concrete Matrix Witnesses -/

section SymmetriesAndWitnesses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `Γ` is bipartite, there exist diagonal `±1` matrices `S : Matrix V V ℝ` and
`T : Matrix Γ.Edge Γ.Edge ℝ` (`S * S = 1`, `T * T = 1`) conjugating `Γ.incMatrix`,
`Γ.kirchhoffMatrix`, `Γ.normLapMatrix`, `Γ.symNormLapMatrix`, and `Γ.edgeLapMatrix` to those of
`Γ.underlying`. -/
theorem IsBipartite.exists_diagonal_conj_matrices {Γ : OrientedHypergraph V}
    (hbip : Γ.IsBipartite) :
    ∃ (S : Matrix V V ℝ) (T : Matrix Γ.Edge Γ.Edge ℝ),
      (∃ s : V → ℝ, (∀ v, s v = 1 ∨ s v = -1) ∧ S = Matrix.diagonal s) ∧
      (∃ t : Γ.Edge → ℝ, (∀ e, t e = 1 ∨ t e = -1) ∧ T = Matrix.diagonal t) ∧
      S * S = 1 ∧ T * T = 1 ∧
      S * Γ.incMatrix * T = Γ.underlying.incMatrix ∧
      S * Γ.kirchhoffMatrix * S = Γ.underlying.kirchhoffMatrix ∧
      S * Γ.normLapMatrix * S = Γ.underlying.normLapMatrix ∧
      S * Γ.symNormLapMatrix * S = Γ.underlying.symNormLapMatrix ∧
      T * Γ.edgeLapMatrix * T = Γ.underlying.edgeLapMatrix := by
  classical
  obtain ⟨σ, hσ, hE⟩ := hbip.exists_signVec
  let τ : Γ.Edge → SignType := fun e ↦
    if ∀ v ∈ e.val, σ v * Γ.orient v (e.val : Set V) = 1 then 1 else -1
  let s : V → ℝ := fun v ↦ ((σ v : ℤ) : ℝ)
  let t : Γ.Edge → ℝ := fun e ↦ ((τ e : ℤ) : ℝ)
  let S : Matrix V V ℝ := Matrix.diagonal s
  let T : Matrix Γ.Edge Γ.Edge ℝ := Matrix.diagonal t
  have hs_pm : ∀ v, s v = 1 ∨ s v = -1 := fun v ↦ by
    rcases hσ v with h | h <;> simp [s, h]
  have ht_pm : ∀ e, t e = 1 ∨ t e = -1 := fun e ↦ by
    dsimp [t, τ]; split_ifs <;> simp
  have hSS : S * S = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext v; rcases hs_pm v with h | h <;> simp [h]
  have hTT : T * T = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext e; rcases ht_pm e with h | h <;> simp [h]
  have hinc : S * Γ.incMatrix * T = Γ.underlying.incMatrix := by
    ext v e
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    change s v * Γ.incMatrix v e * t e = ((Γ.underlying.orient v (e.val : Set V) : ℤ) : ℝ)
    rw [incMatrix_apply]
    by_cases hv : v ∈ e.val
    · rw [underlying_orient_of_mem (mem_edgeFinset.mp e.property) (Finset.mem_coe.mpr hv)]
      dsimp only [s, t, τ, SignType.coe_one, Int.cast_one]
      split_ifs with hepos
      · rcases SignType.trichotomy (σ v) with hs | hs | hs <;>
          rcases SignType.trichotomy (Γ.orient v (e.val : Set V)) with ho | ho | ho <;>
          have hp := hepos v hv <;> simp_all
      · have heneg : ∀ w ∈ e.val, σ w * Γ.orient w (e.val : Set V) = -1 := by
          rcases hE (e.val : Set V) (mem_edgeFinset.mp e.property) with hp | hn
          · exact absurd (fun w hw ↦ hp w (Finset.mem_coe.mpr hw)) hepos
          · exact fun w hw ↦ hn w (Finset.mem_coe.mpr hw)
        rcases SignType.trichotomy (σ v) with hs | hs | hs <;>
          rcases SignType.trichotomy (Γ.orient v (e.val : Set V)) with ho | ho | ho <;>
          have hn := heneg v hv <;> simp_all
    · rw [Γ.orient_eq_zero_of_notMem (by simpa using hv),
        Γ.underlying.orient_eq_zero_of_notMem (by simpa using hv)]
      simp
  have hS_symm : Sᵀ = S := Matrix.diagonal_transpose _
  have hT_symm : Tᵀ = T := Matrix.diagonal_transpose _
  have hS_comm_diag : ∀ d : V → ℝ, S * Matrix.diagonal d = Matrix.diagonal d * S := fun d ↦ by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext v; ring
  have hK : S * Γ.kirchhoffMatrix * S = Γ.underlying.kirchhoffMatrix := by
    calc S * Γ.kirchhoffMatrix * S
        = S * Γ.incMatrix * (T * Tᵀ) * Γ.incMatrixᵀ * Sᵀ := by
            rw [hT_symm, hTT, hS_symm, Matrix.mul_one, kirchhoffMatrix_def]
            simp only [Matrix.mul_assoc]
      _ = (S * Γ.incMatrix * T) * (S * Γ.incMatrix * T)ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Γ.underlying.kirchhoffMatrix := by rw [hinc]; rfl
  have hL : S * Γ.normLapMatrix * S = Γ.underlying.normLapMatrix := by
    calc S * Γ.normLapMatrix * S
        = (S * Γ.invDegMatrix) * Γ.kirchhoffMatrix * S := by
            rw [normLapMatrix_def]; simp only [Matrix.mul_assoc]
      _ = Γ.invDegMatrix * (S * Γ.kirchhoffMatrix * S) := by
            rw [invDegMatrix_def, hS_comm_diag]; simp only [Matrix.mul_assoc]
      _ = Γ.underlying.normLapMatrix := by
            rw [hK, normLapMatrix_def, underlying_invDegMatrix]
  have hLsym : S * Γ.symNormLapMatrix * S = Γ.underlying.symNormLapMatrix := by
    calc S * Γ.symNormLapMatrix * S
        = (S * Γ.invSqrtDegMatrix) * Γ.kirchhoffMatrix * Γ.invSqrtDegMatrix * S := by
            rw [symNormLapMatrix_def]; simp only [Matrix.mul_assoc]
      _ = (Γ.invSqrtDegMatrix * S) * Γ.kirchhoffMatrix * Γ.invSqrtDegMatrix * S := by
            rw [invSqrtDegMatrix_def, hS_comm_diag]
      _ = Γ.invSqrtDegMatrix * (S * Γ.kirchhoffMatrix) * (Γ.invSqrtDegMatrix * S) := by
            simp only [Matrix.mul_assoc]
      _ = Γ.invSqrtDegMatrix * (S * Γ.kirchhoffMatrix * S) * Γ.invSqrtDegMatrix := by
            rw [invSqrtDegMatrix_def, ← hS_comm_diag]; simp only [Matrix.mul_assoc]
      _ = Γ.underlying.symNormLapMatrix := by
            rw [hK, symNormLapMatrix_def, underlying_invSqrtDegMatrix]
  have hE_mat : T * Γ.edgeLapMatrix * T = Γ.underlying.edgeLapMatrix := by
    have hmid : Γ.invDegMatrix = S * Γ.invDegMatrix * S := by
      rw [invDegMatrix_def, hS_comm_diag, Matrix.mul_assoc, hSS, Matrix.mul_one]
    have h1 : T * Γ.edgeLapMatrix * T =
        (S * Γ.incMatrix * T)ᵀ * Γ.invDegMatrix * (S * Γ.incMatrix * T) := by
      calc T * Γ.edgeLapMatrix * T
          = Tᵀ * Γ.incMatrixᵀ * (S * Γ.invDegMatrix * S) * Γ.incMatrix * T := by
              rw [hT_symm, ← hmid, edgeLapMatrix_def]; simp only [Matrix.mul_assoc]
        _ = (S * Γ.incMatrix * T)ᵀ * Γ.invDegMatrix * (S * Γ.incMatrix * T) := by
              simp only [Matrix.transpose_mul, hS_symm, Matrix.mul_assoc]
    rw [h1]
    exact congrArg (fun M : Matrix V Γ.Edge ℝ ↦ Mᵀ * Γ.invDegMatrix * M) hinc
  exact ⟨S, T, ⟨s, hs_pm, rfl⟩, ⟨t, ht_pm, rfl⟩, hSS, hTT, hinc, hK, hL, hLsym, hE_mat⟩

end SymmetriesAndWitnesses

end OrientedHypergraph

/-! ### Simple Graph Matrix Bridges -/

namespace SimpleGraph

section MatrixBridges

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem toOrientedHypergraph_adjMatrix_apply (v w : V) :
    G.toOrientedHypergraph.adjMatrix v w = if G.Adj v w then 1 else 0 := by
  rw [OrientedHypergraph.adjMatrix_apply, G.toOrientedHypergraph_pairAdjCoeff_eq v w]
  split_ifs <;> simp

theorem toOrientedHypergraph_kirchhoffMatrix_apply_self (v : V) :
    G.toOrientedHypergraph.kirchhoffMatrix v v = (G.degree v : ℝ) := by
  rw [OrientedHypergraph.kirchhoffMatrix_apply_self, G.toOrientedHypergraph_degree_eq v]

theorem toOrientedHypergraph_kirchhoffMatrix_apply_of_ne {v w : V} (h : v ≠ w) :
    G.toOrientedHypergraph.kirchhoffMatrix v w = if G.Adj v w then -1 else 0 := by
  rw [OrientedHypergraph.kirchhoffMatrix_apply_of_ne h,
    ← OrientedHypergraph.adjMatrix_apply, G.toOrientedHypergraph_adjMatrix_apply v w]
  split_ifs <;> simp

theorem toOrientedHypergraph_kirchhoffMatrix_mulVec_apply (f : V → ℝ) (v : V) :
    (G.toOrientedHypergraph.kirchhoffMatrix *ᵥ f) v =
      (G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w := by
  classical
  rw [OrientedHypergraph.kirchhoffMatrix_eq_degMatrix_sub_adjMatrix, Matrix.sub_mulVec,
    Pi.sub_apply, OrientedHypergraph.degMatrix_mulVec_apply, G.toOrientedHypergraph_degree_eq v]
  congr 1
  simp only [Matrix.mulVec, dotProduct, G.toOrientedHypergraph_adjMatrix_apply,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1; ext w; simp [G.mem_neighborFinset]

/-- Quadratic Dirichlet energy of `G.toOrientedHypergraph.kirchhoffMatrix`. -/
theorem toOrientedHypergraph_dotProduct_kirchhoffMatrix_mulVec (f : V → ℝ) :
    f ⬝ᵥ (G.toOrientedHypergraph.kirchhoffMatrix *ᵥ f) =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (f u - f v) ^ 2 else 0 := by
  classical
  have hdot :
      f ⬝ᵥ (G.toOrientedHypergraph.kirchhoffMatrix *ᵥ f) =
        ∑ u : V, (G.degree u : ℝ) * f u ^ 2 -
          ∑ u : V, ∑ v : V, if G.Adj u v then f u * f v else 0 := by
    simp only [dotProduct, toOrientedHypergraph_kirchhoffMatrix_mulVec_apply,
      G.neighborFinset_eq_filter, Finset.sum_filter, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ by ring
    · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> ring
  have hdeg :
      ∑ u : V, (G.degree u : ℝ) * f u ^ 2 =
        ∑ u : V, ∑ v : V, if G.Adj u v then f u ^ 2 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter,
      Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  have hsymm :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then f u ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [G.adj_comm]
  have hcomb :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then f u ^ 2 else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v then f v ^ 2 else 0) -
          2 * ∑ u : V, ∑ v : V, if G.Adj u v then f u * f v else 0 := by
    rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  linarith

theorem toOrientedHypergraph_degMatrix_apply_self [DecidableEq V] (v : V) :
    G.toOrientedHypergraph.degMatrix v v = (G.degree v : ℝ) := by
  simp [G.toOrientedHypergraph_degree_eq v]

theorem toOrientedHypergraph_normLapMatrix_apply_self [DecidableEq V] (v : V) :
    G.toOrientedHypergraph.normLapMatrix v v = if G.degree v = 0 then 0 else 1 := by
  rw [OrientedHypergraph.normLapMatrix_apply_self, G.toOrientedHypergraph_degree_eq v]

theorem toOrientedHypergraph_normLapMatrix_apply_of_ne [DecidableEq V] {v w : V} (h : v ≠ w) :
    G.toOrientedHypergraph.normLapMatrix v w = if G.Adj v w then -(G.degree v : ℝ)⁻¹ else 0 := by
  rw [OrientedHypergraph.normLapMatrix_apply_of_ne h, G.toOrientedHypergraph_adjMatrix_apply v w,
    G.toOrientedHypergraph_degree_eq v]
  split_ifs <;> simp

theorem toOrientedHypergraph_symNormLapMatrix_apply_self [DecidableEq V] (v : V) :
    G.toOrientedHypergraph.symNormLapMatrix v v = if G.degree v = 0 then 0 else 1 := by
  rw [OrientedHypergraph.symNormLapMatrix_apply,
    G.toOrientedHypergraph_kirchhoffMatrix_apply_self, G.toOrientedHypergraph_degree_eq v]
  by_cases hv : G.degree v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]; exact OrientedHypergraph.inv_sqrt_mul_self_mul_inv_sqrt hv

theorem toOrientedHypergraph_symNormLapMatrix_apply_of_ne [DecidableEq V] {v w : V} (h : v ≠ w) :
    G.toOrientedHypergraph.symNormLapMatrix v w =
      if G.Adj v w then -(Real.sqrt ((G.degree v : ℝ) * G.degree w))⁻¹ else 0 := by
  rw [OrientedHypergraph.symNormLapMatrix_apply,
    G.toOrientedHypergraph_kirchhoffMatrix_apply_of_ne h,
    G.toOrientedHypergraph_degree_eq v, G.toOrientedHypergraph_degree_eq w]
  split_ifs
  · rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]; ring
  · simp

theorem toAllInputOrientedHypergraph_adjMatrix_apply_of_ne {v w : V} (h : v ≠ w) :
    G.toAllInputOrientedHypergraph.adjMatrix v w = if G.Adj v w then -1 else 0 := by
  classical
  rw [G.toAllInputOrientedHypergraph_isAllInput.isUnoriented.adjMatrix_apply_of_ne h]
  split_ifs with hadj
  · have hfilt :
        (G.toAllInputOrientedHypergraph.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) =
          {({v, w} : Finset V)} := by
      ext s
      simp only [Finset.mem_filter, OrientedHypergraph.mem_edgeFinset, Finset.mem_singleton]
      constructor
      · rw [toAllInputOrientedHypergraph_def, OrientedHypergraph.allInputOfEdgeSet_edges]
        rintro ⟨⟨a, b, hab, hEq⟩, hv, hw⟩
        have hva : v ∈ ({a, b} : Set V) := by rw [← hEq]; exact Finset.mem_coe.mpr hv
        have hwa : w ∈ ({a, b} : Set V) := by rw [← hEq]; exact Finset.mem_coe.mpr hw
        refine Finset.coe_injective ?_
        rw [Finset.coe_pair, hEq]
        rcases hva with rfl | rfl <;> rcases hwa with rfl | rfl <;>
          first | exact absurd rfl h | rfl | exact Set.pair_comm w v
      · intro hs; subst hs
        exact ⟨by simpa only [Finset.coe_pair] using
          G.pair_mem_toAllInputOrientedHypergraph_edges_iff.mpr hadj, by simp, by simp⟩
    rw [hfilt, Finset.card_singleton]; norm_num
  · have hfilt :
        (G.toAllInputOrientedHypergraph.edgeFinset.filter fun e ↦ v ∈ e ∧ w ∈ e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro s hs ⟨hv, hw⟩
      rw [OrientedHypergraph.mem_edgeFinset, toAllInputOrientedHypergraph_def,
        OrientedHypergraph.allInputOfEdgeSet_edges] at hs
      obtain ⟨a, b, hab, hEq⟩ := hs
      have hva : v ∈ ({a, b} : Set V) := by rw [← hEq]; exact Finset.mem_coe.mpr hv
      have hwa : w ∈ ({a, b} : Set V) := by rw [← hEq]; exact Finset.mem_coe.mpr hw
      rcases hva with rfl | rfl <;> rcases hwa with rfl | rfl
      · exact h rfl
      · exact hadj hab
      · exact hadj hab.symm
      · exact h rfl
    rw [hfilt, Finset.card_empty]; simp

end MatrixBridges

end SimpleGraph
