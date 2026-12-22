/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
import PaperLib.Combinatorics.WeightedSpectrum.Equitable

/-!
# The Convex Adjacency and Convex Laplacian Matrices of a Simple Graph

This module develops Nikiforov's convex adjacency matrix `SimpleGraph.convexAdjMatrix`
($A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$) and the convex Laplacian matrix
`SimpleGraph.convexLapMatrix` ($L_\alpha(G) = \alpha D(G) + (\alpha - 1) A(G)$) of a finite simple
graph, together with vertex-deleted principal submatrices `SimpleGraph.convexLapDeletedSubmatrix`,
characteristic polynomials, real spectrum multisets, sorted real eigenvalues, specializations at
$\alpha \in \{0, 1/2, 1\}$ linking to Mathlib's `SimpleGraph.lapMatrix` and TauCeti's
`SimpleGraph.signlessLapMatrix`, graph isomorphism invariance, positive semidefiniteness for
$\alpha \ge 1/2$, and true-twin / false-twin eigenvalue multiplicity theorems.

## Main declarations

- **Convex adjacency and convex Laplacian matrices (`SimpleGraph`)**:
  `SimpleGraph.convexAdjMatrix`, `SimpleGraph.convexAdjMatrix_def`,
  `SimpleGraph.convexAdjMatrix_apply_self`, `SimpleGraph.convexAdjMatrix_apply_ne`,
  `SimpleGraph.convexAdjMatrix_apply_of_adj`, `SimpleGraph.convexAdjMatrix_apply_of_ne_not_adj`,
  `SimpleGraph.convexAdjMatrix_bot`, `SimpleGraph.convexAdjMatrix_zero`,
  `SimpleGraph.convexAdjMatrix_one`, `SimpleGraph.two_smul_convexAdjMatrix_half`,
  `SimpleGraph.convexAdjMatrix_half`, `SimpleGraph.isSymm_convexAdjMatrix`,
  `SimpleGraph.isHermitian_convexAdjMatrix`, `SimpleGraph.convexAdjMatrix_map`,
  `SimpleGraph.convexLapMatrix`, `SimpleGraph.convexLapMatrix_def`,
  `SimpleGraph.convexLapMatrix_apply_self`, `SimpleGraph.convexLapMatrix_apply_ne`,
  `SimpleGraph.convexLapMatrix_apply_of_adj`, `SimpleGraph.convexLapMatrix_apply_of_ne_not_adj`,
  `SimpleGraph.convexLapMatrix_bot`, `SimpleGraph.convexLapMatrix_zero`,
  `SimpleGraph.convexLapMatrix_one`, `SimpleGraph.two_smul_convexLapMatrix_half`,
  `SimpleGraph.convexLapMatrix_half`, `SimpleGraph.convexLapMatrix_mulVec_apply`,
  `SimpleGraph.convexAdjMatrix_mulVec_apply`, `SimpleGraph.isSymm_convexLapMatrix`,
  `SimpleGraph.isHermitian_convexLapMatrix`, `SimpleGraph.convexLapMatrix_map`,
  `SimpleGraph.convexLapDeletedSubmatrix`, `SimpleGraph.convexLapDeletedSubmatrix_def`,
  `SimpleGraph.convexLapDeletedSubmatrix_apply`, `SimpleGraph.isSymm_convexLapDeletedSubmatrix`,
  `SimpleGraph.isHermitian_convexLapDeletedSubmatrix`.
- **Characteristic polynomials, spectra, and isomorphism invariance (`SimpleGraph`)**:
  `SimpleGraph.convexAdjCharpoly`, `SimpleGraph.convexAdjCharpoly_def`,
  `SimpleGraph.convexAdjCharpoly_one`, `SimpleGraph.monic_convexAdjCharpoly`,
  `SimpleGraph.splits_convexAdjCharpoly`, `SimpleGraph.map_convexAdjCharpoly`,
  `SimpleGraph.convexLapCharpoly`, `SimpleGraph.convexLapCharpoly_def`,
  `SimpleGraph.convexLapCharpoly_one`, `SimpleGraph.monic_convexLapCharpoly`,
  `SimpleGraph.splits_convexLapCharpoly`, `SimpleGraph.map_convexLapCharpoly`,
  `SimpleGraph.convexLapDeletedCharpoly`, `SimpleGraph.convexLapDeletedCharpoly_def`,
  `SimpleGraph.convexAdjSpectrum`, `SimpleGraph.convexAdjSpectrum_def`,
  `SimpleGraph.convexLapSpectrum`, `SimpleGraph.convexLapSpectrum_def`,
  `SimpleGraph.sortedConvexLapEigenvalue`, `SimpleGraph.sortedConvexLapEigenvalue_def`,
  `SimpleGraph.sortedConvexLapEigenvalue_antitone`,
  `SimpleGraph.convexLapSpectrum_eq_map_univ_sortedConvexLapEigenvalue`,
  `SimpleGraph.card_convexLapSpectrum`, `SimpleGraph.card_convexAdjSpectrum`,
  `SimpleGraph.Iso.reindex_convexAdjMatrix`, `SimpleGraph.Iso.reindex_convexLapMatrix`,
  `SimpleGraph.Iso.convexAdjCharpoly_eq`, `SimpleGraph.Iso.convexLapCharpoly_eq`,
  `SimpleGraph.Iso.convexAdjSpectrum_eq`, `SimpleGraph.Iso.convexLapSpectrum_eq`,
  `SimpleGraph.Iso.sortedConvexLapEigenvalue_eq`.
- **Positive semidefiniteness for $\alpha \ge 1/2$ (`SimpleGraph`)**:
  `SimpleGraph.convexLapMatrix_eq_add_lapMatrix`,
  `SimpleGraph.convexLapMatrix_eq_add_signlessLapMatrix`,
  `SimpleGraph.posSemidef_convexLapMatrix`,
  `SimpleGraph.sortedConvexLapEigenvalue_nonneg`,
  `SimpleGraph.nonneg_of_mem_convexLapSpectrum`.
- **True twins, false twins, and eigenvalue multiplicities (`SimpleGraph`)**:
  `SimpleGraph.AreTrueTwins`, `SimpleGraph.areTrueTwins_iff`, `SimpleGraph.AreTrueTwins.symm`,
  `SimpleGraph.AreTrueTwins.adj`, `SimpleGraph.AreTrueTwins.ne`,
  `SimpleGraph.AreTrueTwins.degree_eq`, `SimpleGraph.AreTrueTwins.adj_iff`,
  `SimpleGraph.AreTrueTwins.convexLapMatrix_mulVec_single_sub`,
  `SimpleGraph.AreTrueTwins.mem_convexLapSpectrum`,
  `SimpleGraph.card_sub_one_le_count_convexLapSpectrum_of_trueTwins`,
  `SimpleGraph.AreFalseTwins`, `SimpleGraph.areFalseTwins_iff`, `SimpleGraph.AreFalseTwins.symm`,
  `SimpleGraph.AreFalseTwins.not_adj`, `SimpleGraph.AreFalseTwins.degree_eq`,
  `SimpleGraph.AreFalseTwins.adj_iff`,
  `SimpleGraph.AreFalseTwins.convexLapMatrix_mulVec_single_sub`,
  `SimpleGraph.AreFalseTwins.mem_convexLapSpectrum`,
  `SimpleGraph.card_sub_one_le_count_convexLapSpectrum_of_falseTwins`.
- **Concrete `[Nontrivial]` witnesses**:
  `SimpleGraph.areTrueTwins_top_fin_two`, `SimpleGraph.not_areFalseTwins_top_fin_two`,
  `SimpleGraph.areFalseTwins_bot_fin_two`, `SimpleGraph.not_areTrueTwins_bot_fin_two`,
  `SimpleGraph.exists_neg_mem_convexLapSpectrum_of_lt_half`.

## References

* Nijara Konch, A. Bharali, S. Pirzada, *On the eigenvalues and energy of the $A_\alpha$-matrix
  of graphs*, arXiv:2304.00554 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Convex Adjacency and Convex Laplacian Matrices -/

section MatrixDefs

variable {V R : Type*} [Fintype V] [DecidableEq V] [Ring R]

/-- The **convex adjacency matrix** (Nikiforov's $A_\alpha$-matrix)
$A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$ of a finite simple graph `G` over a ring `R`. -/
def convexAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) : Matrix V V R :=
  α • G.degMatrix R + (1 - α) • G.adjMatrix R

/-- Definitional expansion of `SimpleGraph.convexAdjMatrix`. -/
theorem convexAdjMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    G.convexAdjMatrix α = α • G.degMatrix R + (1 - α) • G.adjMatrix R :=
  rfl

/-- The **convex Laplacian matrix** $L_\alpha(G) = \alpha D(G) + (\alpha - 1) A(G)$ of a finite
simple graph `G` over a ring `R`. -/
def convexLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) : Matrix V V R :=
  α • G.degMatrix R + (α - 1) • G.adjMatrix R

/-- Definitional expansion of `SimpleGraph.convexLapMatrix`. -/
theorem convexLapMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    G.convexLapMatrix α = α • G.degMatrix R + (α - 1) • G.adjMatrix R :=
  rfl

/-- Diagonal entry of `G.convexAdjMatrix α`: equals `α * G.degree v`. -/
@[simp, grind =]
theorem convexAdjMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (v : V) :
    G.convexAdjMatrix α v v = α * (G.degree v : R) := by
  simp [convexAdjMatrix_def, degMatrix, adjMatrix_apply]

/-- Off-diagonal entry (`u ≠ v`) of `G.convexAdjMatrix α`: `1 - α` if `G.Adj u v`, else `0`. -/
@[simp, grind =]
theorem convexAdjMatrix_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) {u v : V}
    (h : u ≠ v) :
    G.convexAdjMatrix α u v = if G.Adj u v then 1 - α else 0 := by
  simp [convexAdjMatrix_def, degMatrix, h, adjMatrix_apply]

/-- Entry of `G.convexAdjMatrix α` at an adjacent pair `G.Adj u v`. -/
theorem convexAdjMatrix_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] (α : R) {u v : V}
    (h : G.Adj u v) : G.convexAdjMatrix α u v = 1 - α := by
  simp [convexAdjMatrix_apply_ne G α (G.ne_of_adj h), h]

/-- Entry of `G.convexAdjMatrix α` at distinct non-adjacent vertices. -/
theorem convexAdjMatrix_apply_of_ne_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] (α : R)
    {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) : G.convexAdjMatrix α u v = 0 := by
  simp [convexAdjMatrix_apply_ne G α hne, hn]

/-- Diagonal entry of `G.convexLapMatrix α`: equals `α * G.degree v`. -/
@[simp, grind =]
theorem convexLapMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (v : V) :
    G.convexLapMatrix α v v = α * (G.degree v : R) := by
  simp [convexLapMatrix_def, degMatrix, adjMatrix_apply]

/-- Off-diagonal entry (`u ≠ v`) of `G.convexLapMatrix α`: `α - 1` if `G.Adj u v`, else `0`. -/
@[simp, grind =]
theorem convexLapMatrix_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) {u v : V}
    (h : u ≠ v) :
    G.convexLapMatrix α u v = if G.Adj u v then α - 1 else 0 := by
  simp [convexLapMatrix_def, degMatrix, h, adjMatrix_apply]

/-- Entry of `G.convexLapMatrix α` at an adjacent pair `G.Adj u v`. -/
theorem convexLapMatrix_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] (α : R) {u v : V}
    (h : G.Adj u v) : G.convexLapMatrix α u v = α - 1 := by
  simp [convexLapMatrix_apply_ne G α (G.ne_of_adj h), h]

/-- Entry of `G.convexLapMatrix α` at distinct non-adjacent vertices. -/
theorem convexLapMatrix_apply_of_ne_not_adj {G : SimpleGraph V} [DecidableRel G.Adj] (α : R)
    {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) : G.convexLapMatrix α u v = 0 := by
  simp [convexLapMatrix_apply_ne G α hne, hn]

/-- The convex adjacency matrix of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem convexAdjMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (α : R) :
    (⊥ : SimpleGraph V).convexAdjMatrix α = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

/-- The convex Laplacian matrix of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem convexLapMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (α : R) :
    (⊥ : SimpleGraph V).convexLapMatrix α = 0 := by
  ext u v; by_cases h : u = v <;> simp [h]

/-- At `α = 0`, `G.convexAdjMatrix 0` equals the adjacency matrix `G.adjMatrix R`. -/
@[simp]
theorem convexAdjMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjMatrix (0 : R) = G.adjMatrix R := by simp [convexAdjMatrix_def]

/-- At `α = 1`, `G.convexAdjMatrix 1` equals the degree matrix `G.degMatrix R`. -/
@[simp]
theorem convexAdjMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjMatrix (1 : R) = G.degMatrix R := by simp [convexAdjMatrix_def]

/-- At `α = 0`, `G.convexLapMatrix 0` equals the negated adjacency matrix `-G.adjMatrix R`. -/
@[simp]
theorem convexLapMatrix_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexLapMatrix (0 : R) = -G.adjMatrix R := by simp [convexLapMatrix_def]

/-- At `α = 1`, `G.convexLapMatrix 1` equals the degree matrix `G.degMatrix R`. -/
@[simp]
theorem convexLapMatrix_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexLapMatrix (1 : R) = G.degMatrix R := by simp [convexLapMatrix_def]

/-- Matrix-vector action of `G.convexAdjMatrix α`. -/
theorem convexAdjMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (v : V)
    (x : V → R) :
    (G.convexAdjMatrix α *ᵥ x) v =
      α * (G.degree v : R) * x v + (1 - α) * ∑ u ∈ G.neighborFinset v, x u := by
  simp only [convexAdjMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, degMatrix_mulVec_apply, adjMatrix_mulVec_apply, mul_assoc]

/-- Matrix-vector action of `G.convexLapMatrix α`. -/
theorem convexLapMatrix_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (v : V)
    (x : V → R) :
    (G.convexLapMatrix α *ᵥ x) v =
      α * (G.degree v : R) * x v + (α - 1) * ∑ u ∈ G.neighborFinset v, x u := by
  simp only [convexLapMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, degMatrix_mulVec_apply, adjMatrix_mulVec_apply, mul_assoc]

/-- `G.convexAdjMatrix α` is symmetric over any ring `R`. -/
theorem isSymm_convexAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (G.convexAdjMatrix α).IsSymm := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp [Matrix.transpose_apply, h, Ne.symm h, G.adj_comm]

/-- `G.convexLapMatrix α` is symmetric over any ring `R`. -/
theorem isSymm_convexLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (G.convexLapMatrix α).IsSymm := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp [Matrix.transpose_apply, h, Ne.symm h, G.adj_comm]

/-- Ring-homomorphism functoriality for `G.convexAdjMatrix α`. -/
theorem convexAdjMatrix_map {S : Type*} [Ring S] (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    (f : R →+* S) : (G.convexAdjMatrix α).map f = G.convexAdjMatrix (f α) := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp only [Matrix.map_apply, convexAdjMatrix_apply_ne G _ h]; split_ifs <;> simp

/-- Ring-homomorphism functoriality for `G.convexLapMatrix α`. -/
theorem convexLapMatrix_map {S : Type*} [Ring S] (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    (f : R →+* S) : (G.convexLapMatrix α).map f = G.convexLapMatrix (f α) := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp only [Matrix.map_apply, convexLapMatrix_apply_ne G _ h]; split_ifs <;> simp

/-- The vertex-deleted principal submatrix $L_\alpha(G)_u$ obtained from `G.convexLapMatrix α` by
deleting row and column `u`. -/
def convexLapDeletedSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (u : V) :
    Matrix {x : V // x ≠ u} {x : V // x ≠ u} R :=
  (G.convexLapMatrix α).submatrix Subtype.val Subtype.val

/-- Definitional expansion of `SimpleGraph.convexLapDeletedSubmatrix`. -/
theorem convexLapDeletedSubmatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (u : V) :
    G.convexLapDeletedSubmatrix α u = (G.convexLapMatrix α).submatrix Subtype.val Subtype.val := rfl

/-- Entrywise formula for `SimpleGraph.convexLapDeletedSubmatrix`. -/
@[simp, grind =]
theorem convexLapDeletedSubmatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (u : V)
    (x y : {x : V // x ≠ u}) :
    G.convexLapDeletedSubmatrix α u x y = G.convexLapMatrix α x.val y.val := rfl

/-- `G.convexLapDeletedSubmatrix α u` is symmetric over any ring `R`. -/
theorem isSymm_convexLapDeletedSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (u : V) :
    (G.convexLapDeletedSubmatrix α u).IsSymm :=
  (G.isSymm_convexLapMatrix α).submatrix Subtype.val

end MatrixDefs

section RealSpecializations

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over `ℝ`, `G.convexAdjMatrix α` is Hermitian. -/
theorem isHermitian_convexAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexAdjMatrix α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_convexAdjMatrix α)

/-- Over `ℝ`, `G.convexLapMatrix α` is Hermitian. -/
theorem isHermitian_convexLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexLapMatrix α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_convexLapMatrix α)

/-- Over `ℝ`, `G.convexLapDeletedSubmatrix α u` is Hermitian. -/
theorem isHermitian_convexLapDeletedSubmatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ)
    (u : V) : (G.convexLapDeletedSubmatrix α u).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_convexLapDeletedSubmatrix α u)

/-- Over `ℝ`, `2 • G.convexAdjMatrix (1 / 2)` equals `G.signlessLapMatrix ℝ`. -/
theorem two_smul_convexAdjMatrix_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 : ℝ) • G.convexAdjMatrix (1 / 2 : ℝ) = G.signlessLapMatrix ℝ := by
  ext u v; by_cases h : u = v
  · subst h; simp
  · simp only [Matrix.smul_apply, smul_eq_mul, convexAdjMatrix_apply_ne G _ h,
      signlessLapMatrix_apply_of_ne G h, adjMatrix_apply]; split_ifs <;> norm_num

/-- Over `ℝ`, `G.convexAdjMatrix (1 / 2)` equals `(1 / 2) • G.signlessLapMatrix ℝ`. -/
theorem convexAdjMatrix_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjMatrix (1 / 2 : ℝ) = (1 / 2 : ℝ) • G.signlessLapMatrix ℝ := by
  rw [← G.two_smul_convexAdjMatrix_half, smul_smul]; norm_num

/-- Over `ℝ`, `2 • G.convexLapMatrix (1 / 2)` equals `G.lapMatrix ℝ`. -/
theorem two_smul_convexLapMatrix_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    (2 : ℝ) • G.convexLapMatrix (1 / 2 : ℝ) = G.lapMatrix ℝ := by
  ext u v; by_cases h : u = v
  · subst h; simp [lapMatrix, degMatrix, adjMatrix_apply]
  · simp only [Matrix.smul_apply, smul_eq_mul, convexLapMatrix_apply_ne G _ h, lapMatrix,
      Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ h, adjMatrix_apply]
    split_ifs <;> norm_num

/-- Over `ℝ`, `G.convexLapMatrix (1 / 2)` equals `(1 / 2) • G.lapMatrix ℝ`. -/
theorem convexLapMatrix_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexLapMatrix (1 / 2 : ℝ) = (1 / 2 : ℝ) • G.lapMatrix ℝ := by
  rw [← G.two_smul_convexLapMatrix_half, smul_smul]; norm_num

end RealSpecializations

/-! ### 2. Characteristic Polynomials, Real Spectra, and Isomorphism Invariance -/

section CharpolyAndSpectrum

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- The monic characteristic polynomial $\det(x I - A_\alpha(G))$ of `G.convexAdjMatrix α` over a
commutative ring `R`. -/
noncomputable def convexAdjCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) : R[X] :=
  (G.convexAdjMatrix α).charpoly

/-- Definitional expansion of `SimpleGraph.convexAdjCharpoly`. -/
theorem convexAdjCharpoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    G.convexAdjCharpoly α = (G.convexAdjMatrix α).charpoly := rfl

/-- The monic characteristic polynomial $\det(x I - L_\alpha(G))$ of `G.convexLapMatrix α` over a
commutative ring `R`. -/
noncomputable def convexLapCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) : R[X] :=
  (G.convexLapMatrix α).charpoly

/-- Definitional expansion of `SimpleGraph.convexLapCharpoly`. -/
theorem convexLapCharpoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    G.convexLapCharpoly α = (G.convexLapMatrix α).charpoly := rfl

/-- The monic characteristic polynomial of the vertex-deleted submatrix $L_\alpha(G)_u$. -/
noncomputable def convexLapDeletedCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : R)
    (u : V) : R[X] :=
  (G.convexLapDeletedSubmatrix α u).charpoly

/-- Definitional expansion of `SimpleGraph.convexLapDeletedCharpoly`. -/
theorem convexLapDeletedCharpoly_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) (u : V) :
    G.convexLapDeletedCharpoly α u = (G.convexLapDeletedSubmatrix α u).charpoly := rfl

/-- `G.convexAdjCharpoly α` is monic. -/
theorem monic_convexAdjCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (G.convexAdjCharpoly α).Monic := Matrix.charpoly_monic _

/-- `G.convexLapCharpoly α` is monic. -/
theorem monic_convexLapCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : R) :
    (G.convexLapCharpoly α).Monic := Matrix.charpoly_monic _

/-- At `α = 1`, `G.convexAdjCharpoly 1` equals `(G.degMatrix R).charpoly`. -/
@[simp]
theorem convexAdjCharpoly_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexAdjCharpoly (1 : R) = (G.degMatrix R).charpoly := by
  rw [convexAdjCharpoly_def, convexAdjMatrix_one]

/-- At `α = 1`, `G.convexLapCharpoly 1` equals `(G.degMatrix R).charpoly`. -/
@[simp]
theorem convexLapCharpoly_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexLapCharpoly (1 : R) = (G.degMatrix R).charpoly := by
  rw [convexLapCharpoly_def, convexLapMatrix_one]

/-- Ring-homomorphism functoriality for `G.convexAdjCharpoly α`. -/
theorem map_convexAdjCharpoly {S : Type*} [CommRing S] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : R) (f : R →+* S) : (G.convexAdjCharpoly α).map f = G.convexAdjCharpoly (f α) := by
  rw [convexAdjCharpoly_def, convexAdjCharpoly_def, ← Matrix.charpoly_map, convexAdjMatrix_map]

/-- Ring-homomorphism functoriality for `G.convexLapCharpoly α`. -/
theorem map_convexLapCharpoly {S : Type*} [CommRing S] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : R) (f : R →+* S) : (G.convexLapCharpoly α).map f = G.convexLapCharpoly (f α) := by
  rw [convexLapCharpoly_def, convexLapCharpoly_def, ← Matrix.charpoly_map, convexLapMatrix_map]

end CharpolyAndSpectrum

section RealSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over `ℝ`, `G.convexAdjCharpoly α` splits into linear factors. -/
theorem splits_convexAdjCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexAdjCharpoly α).Splits := (G.isHermitian_convexAdjMatrix α).splits_charpoly

/-- Over `ℝ`, `G.convexLapCharpoly α` splits into linear factors. -/
theorem splits_convexLapCharpoly (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexLapCharpoly α).Splits := (G.isHermitian_convexLapMatrix α).splits_charpoly

/-- The real $A_\alpha$-spectrum multiset of `G`, defined as `(G.convexAdjCharpoly α).roots`. -/
noncomputable def convexAdjSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Multiset ℝ := (G.convexAdjCharpoly α).roots

/-- Definitional expansion of `SimpleGraph.convexAdjSpectrum`. -/
theorem convexAdjSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.convexAdjSpectrum α = (G.convexAdjCharpoly α).roots := rfl

/-- The real $L_\alpha$-spectrum multiset of `G`, defined as `(G.convexLapCharpoly α).roots`. -/
noncomputable def convexLapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Multiset ℝ := (G.convexLapCharpoly α).roots

/-- Definitional expansion of `SimpleGraph.convexLapSpectrum`. -/
theorem convexLapSpectrum_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.convexLapSpectrum α = (G.convexLapCharpoly α).roots := rfl

/-- The sorted real eigenvalues of `G.convexLapMatrix α`, indexed in nonincreasing order by
`Fin (Fintype.card V)` via `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def sortedConvexLapEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Fin (Fintype.card V) → ℝ := (G.isHermitian_convexLapMatrix α).eigenvalues₀

/-- Definitional expansion of `SimpleGraph.sortedConvexLapEigenvalue`. -/
theorem sortedConvexLapEigenvalue_def (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.sortedConvexLapEigenvalue α = (G.isHermitian_convexLapMatrix α).eigenvalues₀ := rfl

/-- The sorted $L_\alpha$-eigenvalues `G.sortedConvexLapEigenvalue α` are antitone. -/
theorem sortedConvexLapEigenvalue_antitone (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    Antitone (G.sortedConvexLapEigenvalue α) :=
  (G.isHermitian_convexLapMatrix α).eigenvalues₀_antitone

/-- The $L_\alpha$-spectrum multiset equals the multiset of entries of
`G.sortedConvexLapEigenvalue α`. -/
theorem convexLapSpectrum_eq_map_univ_sortedConvexLapEigenvalue (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) :
    G.convexLapSpectrum α = Multiset.map (G.sortedConvexLapEigenvalue α) Finset.univ.val := by
  simpa [convexLapSpectrum_def, convexLapCharpoly_def, sortedConvexLapEigenvalue_def] using
    (G.isHermitian_convexLapMatrix α).roots_charpoly_eq_eigenvalues₀

/-- The real $L_\alpha$-spectrum multiset has cardinality `Fintype.card V`. -/
@[simp]
theorem card_convexLapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexLapSpectrum α).card = Fintype.card V := by
  rw [G.convexLapSpectrum_eq_map_univ_sortedConvexLapEigenvalue, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- The real $A_\alpha$-spectrum multiset has cardinality `Fintype.card V`. -/
@[simp]
theorem card_convexAdjSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    (G.convexAdjSpectrum α).card = Fintype.card V := by
  rw [convexAdjSpectrum_def, convexAdjCharpoly_def,
    (G.isHermitian_convexAdjMatrix α).roots_charpoly_eq_eigenvalues₀, Multiset.card_map,
    Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- At `α = 1`, `G.convexLapSpectrum 1` equals `G.convexAdjSpectrum 1` for every finite simple
graph `G`. -/
theorem convexLapSpectrum_one_eq_convexAdjSpectrum_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.convexLapSpectrum 1 = G.convexAdjSpectrum 1 := by
  rw [convexLapSpectrum_def, convexAdjSpectrum_def, convexLapCharpoly_one, convexAdjCharpoly_one]

end RealSpectrum

private lemma iso_degree_eq_symm {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (w : W) :
    G.degree (e.symm w) = H.degree w := by
  have h := (e.degree_eq (e.symm w)).symm; rwa [e.apply_symm_apply] at h

section IsoInvariance

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Reindexing `G.convexAdjMatrix α` along `e : G ≃g H` yields `H.convexAdjMatrix α`. -/
theorem Iso.reindex_convexAdjMatrix {R : Type*} [Ring R] (e : G ≃g H) (α : R) :
    (G.convexAdjMatrix α).reindex e e = H.convexAdjMatrix α := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change G.convexAdjMatrix α (e.symm u) (e.symm v) = H.convexAdjMatrix α u v
  by_cases huv : u = v
  · subst huv; rw [convexAdjMatrix_apply_self, convexAdjMatrix_apply_self, iso_degree_eq_symm e u]
  · have hne : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
    have hadj : G.Adj (e.symm u) (e.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
    rw [convexAdjMatrix_apply_ne G α hne, convexAdjMatrix_apply_ne H α huv]; simp only [hadj]

/-- Reindexing `G.convexLapMatrix α` along `e : G ≃g H` yields `H.convexLapMatrix α`. -/
theorem Iso.reindex_convexLapMatrix {R : Type*} [Ring R] (e : G ≃g H) (α : R) :
    (G.convexLapMatrix α).reindex e e = H.convexLapMatrix α := by
  ext u v; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change G.convexLapMatrix α (e.symm u) (e.symm v) = H.convexLapMatrix α u v
  by_cases huv : u = v
  · subst huv; rw [convexLapMatrix_apply_self, convexLapMatrix_apply_self, iso_degree_eq_symm e u]
  · have hne : e.symm u ≠ e.symm v := fun h ↦ huv (e.symm.injective h)
    have hadj : G.Adj (e.symm u) (e.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
    rw [convexLapMatrix_apply_ne G α hne, convexLapMatrix_apply_ne H α huv]; simp only [hadj]

/-- Isomorphic finite simple graphs have equal $A_\alpha$-characteristic polynomials. -/
theorem Iso.convexAdjCharpoly_eq {R : Type*} [CommRing R] (e : G ≃g H) (α : R) :
    G.convexAdjCharpoly α = H.convexAdjCharpoly α := by
  rw [convexAdjCharpoly_def, convexAdjCharpoly_def, ← e.reindex_convexAdjMatrix α,
    Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal $L_\alpha$-characteristic polynomials. -/
theorem Iso.convexLapCharpoly_eq {R : Type*} [CommRing R] (e : G ≃g H) (α : R) :
    G.convexLapCharpoly α = H.convexLapCharpoly α := by
  rw [convexLapCharpoly_def, convexLapCharpoly_def, ← e.reindex_convexLapMatrix α,
    Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal real $A_\alpha$-spectra. -/
theorem Iso.convexAdjSpectrum_eq (e : G ≃g H) (α : ℝ) :
    G.convexAdjSpectrum α = H.convexAdjSpectrum α := by
  rw [convexAdjSpectrum_def, convexAdjSpectrum_def, e.convexAdjCharpoly_eq α]

/-- Isomorphic finite simple graphs have equal real $L_\alpha$-spectra. -/
theorem Iso.convexLapSpectrum_eq (e : G ≃g H) (α : ℝ) :
    G.convexLapSpectrum α = H.convexLapSpectrum α := by
  rw [convexLapSpectrum_def, convexLapSpectrum_def, e.convexLapCharpoly_eq α]

/-- Isomorphic finite simple graphs have equal sorted real $L_\alpha$-eigenvalues up to `finCongr`
along the cardinality equivalence. -/
theorem Iso.sortedConvexLapEigenvalue_eq (e : G ≃g H) (α : ℝ) :
    G.sortedConvexLapEigenvalue α =
      H.sortedConvexLapEigenvalue α ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist :
      List.ofFn (G.sortedConvexLapEigenvalue α) = List.ofFn (H.sortedConvexLapEigenvalue α) := by
    rw [sortedConvexLapEigenvalue_def, sortedConvexLapEigenvalue_def,
      ← (G.isHermitian_convexLapMatrix α).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_convexLapMatrix α).sort_roots_charpoly_eq_eigenvalues₀,
      ← convexLapCharpoly_def, ← convexLapCharpoly_def, e.convexLapCharpoly_eq α]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (H.sortedConvexLapEigenvalue α) (Fin.ext rfl))

end IsoInvariance

/-! ### 3. Positive Semidefiniteness of $L_\alpha(G)$ for $\alpha \ge 1/2$ -/

section PosSemidef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decomposition of $L_\alpha(G)$ in terms of the degree matrix and combinatorial Laplacian:
$L_\alpha(G) = (2\alpha - 1) D(G) + (1 - \alpha) L(G)$. -/
theorem convexLapMatrix_eq_add_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.convexLapMatrix α = (2 * α - 1) • G.degMatrix ℝ + (1 - α) • G.lapMatrix ℝ := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [convexLapMatrix_apply_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_eq, lapMatrix, Matrix.sub_apply, adjMatrix_apply,
      G.loopless.irrefl u, ↓reduceIte, sub_zero]
    ring
  · simp only [convexLapMatrix_apply_ne G α h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_ne _ h, mul_zero, zero_add, lapMatrix, Matrix.sub_apply,
      adjMatrix_apply, zero_sub, mul_neg]
    split_ifs <;> ring

/-- Decomposition of $L_\alpha(G)$ in terms of the degree matrix and signless Laplacian:
$L_\alpha(G) = D(G) + (\alpha - 1) Q(G)$. -/
theorem convexLapMatrix_eq_add_signlessLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    G.convexLapMatrix α = G.degMatrix ℝ + (α - 1) • G.signlessLapMatrix ℝ := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [convexLapMatrix_apply_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_eq, signlessLapMatrix_apply_self]
    ring
  · simp only [convexLapMatrix_apply_ne G α h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_ne _ h, zero_add, signlessLapMatrix_apply_of_ne G h,
      adjMatrix_apply]
    split_ifs <;> ring

/-- For every finite simple graph `G` (without connectedness assumptions) and every `α ≥ 1 / 2`,
the convex Laplacian matrix `G.convexLapMatrix α` is positive semidefinite. -/
theorem posSemidef_convexLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα : 1 / 2 ≤ α) :
    (G.convexLapMatrix α).PosSemidef := by
  have hD : (G.degMatrix ℝ).PosSemidef :=
    Matrix.PosSemidef.diagonal fun v ↦ Nat.cast_nonneg (G.degree v)
  by_cases h1 : α ≤ 1
  · rw [G.convexLapMatrix_eq_add_lapMatrix α]
    exact (hD.smul (by linarith)).add ((G.posSemidef_lapMatrix ℝ).smul (by linarith))
  · rw [G.convexLapMatrix_eq_add_signlessLapMatrix α]
    exact hD.add ((G.posSemidef_signlessLapMatrix ℝ).smul (by linarith))

/-- For every finite simple graph `G` and `α ≥ 1 / 2`, every sorted $L_\alpha$-eigenvalue is
nonnegative. -/
theorem sortedConvexLapEigenvalue_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα : 1 / 2 ≤ α) (i : Fin (Fintype.card V)) :
    0 ≤ G.sortedConvexLapEigenvalue α i := by
  let hpsd := G.posSemidef_convexLapMatrix hα
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [sortedConvexLapEigenvalue_def,
    show (G.isHermitian_convexLapMatrix α).eigenvalues₀ i =
      (G.isHermitian_convexLapMatrix α).eigenvalues (e i) by
        simp [Matrix.IsHermitian.eigenvalues, e]]
  exact hpsd.eigenvalues_nonneg (e i)

/-- For every finite simple graph `G` and `α ≥ 1 / 2`, every eigenvalue in `G.convexLapSpectrum α`
is nonnegative. -/
theorem nonneg_of_mem_convexLapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] {α μ : ℝ}
    (hα : 1 / 2 ≤ α) (hμ : μ ∈ G.convexLapSpectrum α) :
    0 ≤ μ := by
  rw [G.convexLapSpectrum_eq_map_univ_sortedConvexLapEigenvalue] at hμ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hμ
  exact G.sortedConvexLapEigenvalue_nonneg hα i

end PosSemidef

/-! ### 4. True Twins, False Twins, and Eigenvalue Multiplicities -/

section Twins

variable {V : Type*}

/-- Two vertices `u` and `v` of a simple graph `G` are **true twins** (`G.AreTrueTwins u v`) if
they are adjacent and have the same closed neighborhood (equivalently, every vertex `w ∉ {u, v}`
is adjacent to `u` if and only if it is adjacent to `v`). -/
def AreTrueTwins (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

/-- Unfolding characterization of `SimpleGraph.AreTrueTwins`. -/
@[simp, grind =]
theorem areTrueTwins_iff (G : SimpleGraph V) (u v : V) :
    G.AreTrueTwins u v ↔ G.Adj u v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) :=
  Iff.rfl

/-- True twins are adjacent. -/
theorem AreTrueTwins.adj {G : SimpleGraph V} {u v : V} (h : G.AreTrueTwins u v) : G.Adj u v :=
  h.1

/-- True twins are distinct. -/
theorem AreTrueTwins.ne {G : SimpleGraph V} {u v : V} (h : G.AreTrueTwins u v) : u ≠ v :=
  G.ne_of_adj h.1

/-- `SimpleGraph.AreTrueTwins` is symmetric. -/
theorem AreTrueTwins.symm {G : SimpleGraph V} {u v : V} (h : G.AreTrueTwins u v) :
    G.AreTrueTwins v u :=
  ⟨h.1.symm, fun w hwu hwv ↦ (h.2 w hwv hwu).symm⟩

/-- For true twins `u` and `v`, every vertex `w ∉ {u, v}` is adjacent to `u` iff it is adjacent to
`v`. -/
theorem AreTrueTwins.adj_iff {G : SimpleGraph V} {u v : V} (h : G.AreTrueTwins u v) {w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) :
    G.Adj u w ↔ G.Adj v w :=
  h.2 w hwu hwv

/-- True twins have equal degrees in a finite simple graph. -/
theorem AreTrueTwins.degree_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.AreTrueTwins u v) :
    G.degree u = G.degree v := by
  classical
  have hsd : G.neighborFinset u \ {v} = G.neighborFinset v \ {u} := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_singleton, mem_neighborFinset]
    by_cases hwu : w = u
    · subst hwu; simp
    · by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwu, hwv, h.2 w hwu hwv]
  have hcard := congrArg Finset.card hsd
  have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr h.1
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr h.1.symm
  rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
    Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem,
    G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
  have hdv : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hu_mem⟩
  omega

/-- Two vertices `u` and `v` of a simple graph `G` are **false twins** (`G.AreFalseTwins u v`) if
they are non-adjacent and share the exact same open neighborhood (`∀ w, G.Adj u w ↔ G.Adj v w`). -/
def AreFalseTwins (G : SimpleGraph V) (u v : V) : Prop :=
  ¬ G.Adj u v ∧ ∀ w : V, G.Adj u w ↔ G.Adj v w

/-- Unfolding characterization of `SimpleGraph.AreFalseTwins`. -/
@[simp, grind =]
theorem areFalseTwins_iff (G : SimpleGraph V) (u v : V) :
    G.AreFalseTwins u v ↔ ¬ G.Adj u v ∧ ∀ w : V, G.Adj u w ↔ G.Adj v w :=
  Iff.rfl

/-- False twins are non-adjacent. -/
theorem AreFalseTwins.not_adj {G : SimpleGraph V} {u v : V} (h : G.AreFalseTwins u v) :
    ¬ G.Adj u v :=
  h.1

/-- `SimpleGraph.AreFalseTwins` is symmetric. -/
theorem AreFalseTwins.symm {G : SimpleGraph V} {u v : V} (h : G.AreFalseTwins u v) :
    G.AreFalseTwins v u :=
  ⟨fun hadj ↦ h.1 hadj.symm, fun w ↦ (h.2 w).symm⟩

/-- False twins have the exact same adjacency to every vertex `w`. -/
theorem AreFalseTwins.adj_iff {G : SimpleGraph V} {u v : V} (h : G.AreFalseTwins u v) (w : V) :
    G.Adj u w ↔ G.Adj v w :=
  h.2 w

/-- False twins have equal degrees in a finite simple graph. -/
theorem AreFalseTwins.degree_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.AreFalseTwins u v) :
    G.degree u = G.degree v := by
  have hnf : G.neighborFinset u = G.neighborFinset v := by
    ext w; simp [mem_neighborFinset, h.2 w]
  exact G.degree_eq_of_neighborFinset_eq hnf

private lemma pairwise_pair_of_symm [DecidableEq V] {R : V → V → Prop}
    (hsym : ∀ {a b}, R a b → R b a) {u v : V} (h : R u v) :
    (({u, v} : Finset V) : Set V).Pairwise R := by
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact h
  · exact hsym h
  · exact absurd rfl hab

section TwinSpectrum

variable [Fintype V] [DecidableEq V]

private lemma rootMultiplicity_eq_count_convexLapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj]
    (α μ : ℝ) :
    (G.convexLapCharpoly α).rootMultiplicity μ = (G.convexLapSpectrum α).count μ := by
  rw [convexLapSpectrum_def, Polynomial.count_roots]

private lemma dvd_charpoly_imp_le_count_convexLapSpectrum (G : SimpleGraph V) [DecidableRel G.Adj]
    (α μ : ℝ) (m : ℕ) (hdvd : (Polynomial.X - Polynomial.C μ) ^ m ∣ G.convexLapCharpoly α) :
    m ≤ (G.convexLapSpectrum α).count μ := by
  rw [← rootMultiplicity_eq_count_convexLapSpectrum]
  exact (Polynomial.le_rootMultiplicity_iff (G.monic_convexLapCharpoly α).ne_zero).mpr hdvd

/-- For true twins `u` and `v`, the difference of indicator vectors `Pi.single u 1 - Pi.single v 1`
is an eigenvector of `G.convexLapMatrix α` with eigenvalue `α * (G.degree u - 1) + 1`. -/
theorem AreTrueTwins.convexLapMatrix_mulVec_single_sub {R : Type*} [Ring R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.AreTrueTwins u v) (α : R) :
    G.convexLapMatrix α *ᵥ (Pi.single u (1 : R) - Pi.single v 1) =
      (α * ((G.degree u : R) - 1) + 1) • (Pi.single u (1 : R) - Pi.single v 1) := by
  ext w
  simp only [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply, op_smul_eq_mul, mul_one]
  by_cases hwu : w = u
  · subst hwu
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h.ne, sub_zero, mul_one,
      convexLapMatrix_apply_self, convexLapMatrix_apply_of_adj α h.adj]; noncomm_ring
  · by_cases hwv : w = v
    · subst hwv
      rw [Pi.single_eq_of_ne h.ne.symm, Pi.single_eq_same, zero_sub, mul_neg_one,
        convexLapMatrix_apply_of_adj α h.adj.symm, convexLapMatrix_apply_self, h.degree_eq]
      noncomm_ring
    · rw [Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv, sub_self, mul_zero,
        convexLapMatrix_apply_ne G α hwu, convexLapMatrix_apply_ne G α hwv]
      simp only [G.adj_comm w u, G.adj_comm w v, h.adj_iff hwu hwv, sub_self]

/-- For false twins `u ≠ v`, the difference of indicator vectors `Pi.single u 1 - Pi.single v 1`
is an eigenvector of `G.convexLapMatrix α` with eigenvalue `α * G.degree u`. -/
theorem AreFalseTwins.convexLapMatrix_mulVec_single_sub {R : Type*} [Ring R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.AreFalseTwins u v) (hne : u ≠ v) (α : R) :
    G.convexLapMatrix α *ᵥ (Pi.single u (1 : R) - Pi.single v 1) =
      (α * (G.degree u : R)) • (Pi.single u (1 : R) - Pi.single v 1) := by
  ext w
  simp only [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply, op_smul_eq_mul, mul_one]
  by_cases hwu : w = u
  · subst hwu
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero, mul_one,
      convexLapMatrix_apply_self, convexLapMatrix_apply_of_ne_not_adj α hne h.not_adj, sub_zero]
  · by_cases hwv : w = v
    · subst hwv
      rw [Pi.single_eq_of_ne hne.symm, Pi.single_eq_same, zero_sub, mul_neg_one,
        convexLapMatrix_apply_of_ne_not_adj α hne.symm (fun hadj ↦ h.not_adj hadj.symm),
        convexLapMatrix_apply_self, h.degree_eq, zero_sub]
    · rw [Pi.single_eq_of_ne hwu, Pi.single_eq_of_ne hwv, sub_self, mul_zero,
        convexLapMatrix_apply_ne G α hwu, convexLapMatrix_apply_ne G α hwv]
      simp only [G.adj_comm w u, G.adj_comm w v, h.adj_iff w, sub_self]

private lemma card_sub_one_le_count_of_zeroSumSubspace (G : SimpleGraph V) [DecidableRel G.Adj]
    (α μ : ℝ) {S : Finset V}
    (heig : ∀ x ∈ zeroSumSubspace S, G.convexLapMatrix α *ᵥ x = μ • x) :
    S.card - 1 ≤ (G.convexLapSpectrum α).count μ := by
  have hdvd :
      (Polynomial.X - Polynomial.C μ) ^ Module.finrank ℝ (zeroSumSubspace S) ∣
        G.convexLapCharpoly α := by
    rw [convexLapCharpoly_def, ← Matrix.charpoly_mulVecLin]
    exact LinearMap.X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem
      (G.convexLapMatrix α).mulVecLin (zeroSumSubspace S) μ heig
  rw [finrank_zeroSumSubspace] at hdvd
  exact G.dvd_charpoly_imp_le_count_convexLapSpectrum α μ (S.card - 1) hdvd

/-- A pairwise true-twin subset `S : Finset V` containing `u₀` contributes multiplicity at least
`S.card - 1` to the eigenvalue `α * (G.degree u₀ - 1) + 1` in `G.convexLapSpectrum α`. -/
theorem card_sub_one_le_count_convexLapSpectrum_of_trueTwins (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {u₀ : V} (hu₀ : u₀ ∈ S)
    (hS : (S : Set V).Pairwise G.AreTrueTwins) (α : ℝ) :
    S.card - 1 ≤ (G.convexLapSpectrum α).count (α * ((G.degree u₀ : ℝ) - 1) + 1) := by
  refine G.card_sub_one_le_count_of_zeroSumSubspace α _ fun x hx ↦ ?_
  ext w
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [(Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by simp [hx.1 v hv]).symm]
  by_cases hw : w ∈ S
  · have hdeg_w : G.degree w = G.degree u₀ := by
      by_cases hwu : w = u₀
      · rw [hwu]
      · exact (hS hw hu₀ hwu).degree_eq
    rw [← Finset.add_sum_erase _ _ hw, convexLapMatrix_apply_self, hdeg_w]
    have herase :
        ∑ v ∈ S.erase w, G.convexLapMatrix α w v * x v = (α - 1) * ∑ v ∈ S.erase w, x v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [convexLapMatrix_apply_of_adj α
        (hS hw (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm).adj]
    have hsum_er : ∑ v ∈ S.erase w, x v = -x w := by
      have htot := hx.2; rw [← Finset.add_sum_erase _ _ hw] at htot; linarith
    rw [herase, hsum_er]; ring
  · have hconst :
        ∑ v ∈ S, G.convexLapMatrix α w v * x v = G.convexLapMatrix α w u₀ * ∑ v ∈ S, x v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne_v : w ≠ v := fun h ↦ hw (h ▸ hv)
      have hne_u₀ : w ≠ u₀ := fun h ↦ hw (h ▸ hu₀)
      have hadj : G.Adj w v ↔ G.Adj w u₀ := by
        by_cases hvu : v = u₀
        · rw [hvu]
        · rw [G.adj_comm w v, G.adj_comm w u₀]; exact (hS hv hu₀ hvu).adj_iff hne_v hne_u₀
      rw [convexLapMatrix_apply_ne G α hne_v, convexLapMatrix_apply_ne G α hne_u₀]; simp only [hadj]
    rw [hconst, hx.2, mul_zero, hx.1 w hw, mul_zero]

/-- If `u` and `v` are distinct true twins in `G`, then `α * (G.degree u - 1) + 1` belongs to
`G.convexLapSpectrum α`. -/
theorem AreTrueTwins.mem_convexLapSpectrum {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.AreTrueTwins u v) (hne : u ≠ v) (α : ℝ) :
    α * ((G.degree u : ℝ) - 1) + 1 ∈ G.convexLapSpectrum α := by
  have hcnt := G.card_sub_one_le_count_convexLapSpectrum_of_trueTwins
    (Finset.mem_insert_self u {v}) (pairwise_pair_of_symm AreTrueTwins.symm h) α
  rw [Finset.card_pair hne] at hcnt
  exact Multiset.count_pos.mp (by omega)

/-- A pairwise false-twin subset `S : Finset V` containing `u₀` contributes multiplicity at least
`S.card - 1` to the eigenvalue `α * G.degree u₀` in `G.convexLapSpectrum α`. -/
theorem card_sub_one_le_count_convexLapSpectrum_of_falseTwins (G : SimpleGraph V)
    [DecidableRel G.Adj] {S : Finset V} {u₀ : V} (hu₀ : u₀ ∈ S)
    (hS : (S : Set V).Pairwise G.AreFalseTwins) (α : ℝ) :
    S.card - 1 ≤ (G.convexLapSpectrum α).count (α * (G.degree u₀ : ℝ)) := by
  refine G.card_sub_one_le_count_of_zeroSumSubspace α _ fun x hx ↦ ?_
  ext w
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [(Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by simp [hx.1 v hv]).symm]
  by_cases hw : w ∈ S
  · have hdeg_w : G.degree w = G.degree u₀ := by
      by_cases hwu : w = u₀
      · rw [hwu]
      · exact (hS hw hu₀ hwu).degree_eq
    rw [← Finset.add_sum_erase _ _ hw, convexLapMatrix_apply_self, hdeg_w]
    have hzero : ∑ v ∈ S.erase w, G.convexLapMatrix α w v * x v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [convexLapMatrix_apply_of_ne_not_adj α (Finset.mem_erase.mp hv).1.symm
        (hS hw (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1.symm).not_adj, zero_mul]
    rw [hzero, add_zero]
  · have hconst :
        ∑ v ∈ S, G.convexLapMatrix α w v * x v = G.convexLapMatrix α w u₀ * ∑ v ∈ S, x v := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne_v : w ≠ v := fun h ↦ hw (h ▸ hv)
      have hne_u₀ : w ≠ u₀ := fun h ↦ hw (h ▸ hu₀)
      have hadj : G.Adj w v ↔ G.Adj w u₀ := by
        by_cases hvu : v = u₀
        · rw [hvu]
        · rw [G.adj_comm w v, G.adj_comm w u₀]; exact (hS hv hu₀ hvu).adj_iff w
      rw [convexLapMatrix_apply_ne G α hne_v, convexLapMatrix_apply_ne G α hne_u₀]; simp only [hadj]
    rw [hconst, hx.2, mul_zero, hx.1 w hw, mul_zero]

/-- If `u` and `v` are distinct false twins in `G`, then `α * G.degree u` belongs to
`G.convexLapSpectrum α`. -/
theorem AreFalseTwins.mem_convexLapSpectrum {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.AreFalseTwins u v) (hne : u ≠ v) (α : ℝ) :
    α * (G.degree u : ℝ) ∈ G.convexLapSpectrum α := by
  have hcnt := G.card_sub_one_le_count_convexLapSpectrum_of_falseTwins
    (Finset.mem_insert_self u {v}) (pairwise_pair_of_symm AreFalseTwins.symm h) α
  rw [Finset.card_pair hne] at hcnt
  exact Multiset.count_pos.mp (by omega)

end TwinSpectrum

end Twins

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `AreTrueTwins` on `Fin 2`: vertices `0` and `1` of `K₂` are true twins. -/
theorem areTrueTwins_top_fin_two : (⊤ : SimpleGraph (Fin 2)).AreTrueTwins 0 1 :=
  ⟨by decide, fun w hw0 hw1 ↦ by fin_cases w <;> contradiction⟩

/-- Negative witness for `AreFalseTwins` on `Fin 2`: vertices `0` and `1` of `K₂` are not false
twins. -/
theorem not_areFalseTwins_top_fin_two : ¬ (⊤ : SimpleGraph (Fin 2)).AreFalseTwins 0 1 :=
  fun h ↦ h.not_adj (by decide)

/-- Positive witness for `AreFalseTwins` on `Fin 2`: vertices `0` and `1` of the edgeless graph on
`Fin 2` are false twins. -/
theorem areFalseTwins_bot_fin_two : (⊥ : SimpleGraph (Fin 2)).AreFalseTwins 0 1 :=
  ⟨by simp, fun _ ↦ by simp⟩

/-- Negative witness for `AreTrueTwins` on `Fin 2`: vertices `0` and `1` of the edgeless graph on
`Fin 2` are not true twins. -/
theorem not_areTrueTwins_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).AreTrueTwins 0 1 :=
  fun h ↦ by simpa using h.adj

/-- Sharpness witness for `posSemidef_convexLapMatrix`: for every `α < 1 / 2`, the complete graph
`K₂` on `Fin 2` has a strictly negative eigenvalue
`2 * α - 1 ∈ (⊤ : SimpleGraph (Fin 2)).convexLapSpectrum α`. -/
theorem exists_neg_mem_convexLapSpectrum_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ∃ μ ∈ (⊤ : SimpleGraph (Fin 2)).convexLapSpectrum α, μ < 0 := by
  refine ⟨2 * α - 1, ?_, by linarith⟩
  rw [convexLapSpectrum_def, Polynomial.mem_roots
    ((⊤ : SimpleGraph (Fin 2)).monic_convexLapCharpoly α).ne_zero, Polynomial.IsRoot]
  have hcp :
      (⊤ : SimpleGraph (Fin 2)).convexLapCharpoly α =
        (Polynomial.X - Polynomial.C α) ^ 2 - (Polynomial.C (α - 1)) ^ 2 := by
    rw [convexLapCharpoly_def, Matrix.charpoly, Matrix.det_fin_two]
    have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
    have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hadj10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      convexLapMatrix_apply_self, convexLapMatrix_apply_of_adj α hadj01,
      convexLapMatrix_apply_of_adj α hadj10, hdeg0, hdeg1, Nat.cast_one, mul_one]
    ring
  rw [hcp]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

end Witnesses

end SimpleGraph
