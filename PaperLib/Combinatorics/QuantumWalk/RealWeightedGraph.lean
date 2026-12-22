/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.QuantumWalk.MatrixSpectralProj
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Real-Weighted Graphs, Isomorphisms, and Canonical Families

Finite undirected real-weighted graphs with possible loops `RealWeightedGraph`, their adjacency,
degree, and Laplacian matrices, bridges to `SimpleGraph`, weighted graph isomorphisms, and
canonical families (`weightedComplete`, `join`, and cocktail party Kronecker structure).

## Main declarations

- **Core carrier & predicates**: `RealWeightedGraph`, `RealWeightedGraph.Adj`,
  `RealWeightedGraph.supportGraph`, `RealWeightedGraph.IsConnected`, `RealWeightedGraph.IsSimple`,
  `RealWeightedGraph.IsUnweighted`, `RealWeightedGraph.PositiveWeights`,
  `RealWeightedGraph.adjMatrix`, `RealWeightedGraph.degree`, `RealWeightedGraph.degreeMatrix`,
  `RealWeightedGraph.laplacianMatrix`, `RealWeightedGraph.delVertex`.
- **Simple-graph bridge**: `SimpleGraph.toRealWeightedGraph` with weight, support, connectedness,
  adjacency, degree, and Laplacian matrix compatibility lemmas.
- **Weighted graph isomorphisms**: `RealWeightedGraph.Iso` (`≃rwg`), `RealWeightedGraph.Aut`,
  and conjugation/cospectrality invariance.
- **Canonical families**: `RealWeightedGraph.weightedComplete`, `RealWeightedGraph.join`, and
  the Kronecker decomposition `RealWeightedGraph.adjMatrix_cocktailPartyGraph_eq_sub_kronecker`.

## References

* Stephen Kirkland, Hermie Monterde, Sarah Plosker, *Quantum state transfer between twins in
  weighted graphs*, arXiv:2201.02720 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Kronecker

/-- A finite or infinite undirected real-weighted graph with possible loops on vertex type `V`,
specified by a symmetric weight function `weight : V → V → ℝ`. Zero weights represent non-edges (or
absent loops). -/
@[ext]
structure RealWeightedGraph (V : Type*) where
  /-- Symmetric real weight assigned to unordered vertex pairs (including diagonal loops). -/
  weight : V → V → ℝ
  /-- Symmetry of edge weights: `weight u v = weight v u`. -/
  weight_symm : ∀ u v : V, weight u v = weight v u

namespace RealWeightedGraph

section Core

variable {V : Type*} (X : RealWeightedGraph V)

/-- Two vertices `u` and `v` are adjacent in `X` (possibly via a loop) iff `X.weight u v ≠ 0`. -/
def Adj (u v : V) : Prop := X.weight u v ≠ 0

/-- Definitional expansion of `RealWeightedGraph.Adj`. -/
theorem adj_def (u v : V) : X.Adj u v = (X.weight u v ≠ 0) := rfl

/-- Adjacency characterization in `RealWeightedGraph`. -/
@[simp, grind =]
theorem adj_iff {u v : V} : X.Adj u v ↔ X.weight u v ≠ 0 := Iff.rfl

/-- Symmetry of `RealWeightedGraph.Adj`. -/
theorem adj_comm {u v : V} : X.Adj u v ↔ X.Adj v u := by
  simp only [adj_iff, X.weight_symm u v]

/-- The underlying loopless simple support graph `G(X)` with edges `{u, v}` where `u ≠ v` and
`X.weight u v ≠ 0`. -/
def supportGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ X.weight u v ≠ 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [X.weight_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `RealWeightedGraph.supportGraph`. -/
theorem supportGraph_def :
    X.supportGraph =
      { Adj := fun u v ↦ u ≠ v ∧ X.weight u v ≠ 0
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [X.weight_symm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `X.supportGraph`. -/
@[simp, grind =]
theorem supportGraph_adj {u v : V} :
    X.supportGraph.Adj u v ↔ u ≠ v ∧ X.weight u v ≠ 0 := Iff.rfl

/-- A real-weighted graph `X` is **connected** if its simple support graph `X.supportGraph` is
connected (which in particular ensures `Nonempty V`). -/
def IsConnected : Prop := X.supportGraph.Connected

/-- Definitional expansion of `RealWeightedGraph.IsConnected`. -/
theorem isConnected_def : X.IsConnected = X.supportGraph.Connected := rfl

/-- Equivalence unfolding `RealWeightedGraph.IsConnected`. -/
theorem isConnected_iff : X.IsConnected ↔ X.supportGraph.Connected := Iff.rfl

/-- Connected real-weighted graphs have a nonempty vertex type. -/
theorem IsConnected.nonempty {X : RealWeightedGraph V} (hX : X.IsConnected) : Nonempty V :=
  SimpleGraph.Connected.nonempty hX

/-- A real-weighted graph `X` is **simple** (loopless) if `X.weight u u = 0` for all `u`. -/
def IsSimple : Prop := ∀ u : V, X.weight u u = 0

/-- Definitional expansion of `RealWeightedGraph.IsSimple`. -/
theorem isSimple_def : X.IsSimple = (∀ u : V, X.weight u u = 0) := rfl

/-- Equivalence unfolding `RealWeightedGraph.IsSimple`. -/
theorem isSimple_iff : X.IsSimple ↔ ∀ u : V, X.weight u u = 0 := Iff.rfl

/-- A real-weighted graph `X` is **unweighted** if every weight belongs to `{0, 1}`. -/
def IsUnweighted : Prop := ∀ u v : V, X.weight u v = 0 ∨ X.weight u v = 1

/-- Definitional expansion of `RealWeightedGraph.IsUnweighted`. -/
theorem isUnweighted_def : X.IsUnweighted = (∀ u v : V, X.weight u v = 0 ∨ X.weight u v = 1) := rfl

/-- Equivalence unfolding `RealWeightedGraph.IsUnweighted`. -/
theorem isUnweighted_iff : X.IsUnweighted ↔ ∀ u v : V, X.weight u v = 0 ∨ X.weight u v = 1 :=
  Iff.rfl

/-- `X` has **positive off-diagonal edge weights** whenever every nonzero non-loop weight is
strictly positive. -/
def PositiveWeights : Prop := ∀ u v : V, u ≠ v → X.weight u v ≠ 0 → 0 < X.weight u v

/-- Definitional expansion of `RealWeightedGraph.PositiveWeights`. -/
theorem positiveWeights_def :
    X.PositiveWeights = (∀ u v : V, u ≠ v → X.weight u v ≠ 0 → 0 < X.weight u v) := rfl

/-- Equivalence unfolding `RealWeightedGraph.PositiveWeights`. -/
theorem positiveWeights_iff :
    X.PositiveWeights ↔ ∀ u v : V, u ≠ v → X.weight u v ≠ 0 → 0 < X.weight u v := Iff.rfl

/-- An unweighted graph has positive off-diagonal edge weights. -/
theorem IsUnweighted.positiveWeights {X : RealWeightedGraph V} (hX : X.IsUnweighted) :
    X.PositiveWeights := fun u v _ hne ↦ by
  rcases hX u v with h0 | h1
  · exact absurd h0 hne
  · rw [h1]; exact zero_lt_one

/-- The adjacency matrix `A(X) ∈ M_V(ℝ)` with entries `A(X)_{u, v} = X.weight u v`. -/
def adjMatrix : Matrix V V ℝ := Matrix.of X.weight

/-- Definitional expansion of `RealWeightedGraph.adjMatrix`. -/
theorem adjMatrix_def : X.adjMatrix = Matrix.of X.weight := rfl

/-- Entrywise evaluation of `RealWeightedGraph.adjMatrix`. -/
@[simp, grind =]
theorem adjMatrix_apply (u v : V) : X.adjMatrix u v = X.weight u v := rfl

/-- `X.adjMatrix` is symmetric. -/
theorem adjMatrix_isSymm : X.adjMatrix.IsSymm := by
  ext u v
  exact X.weight_symm v u

/-- Transpose of `X.adjMatrix` equals itself. -/
@[simp, grind =]
theorem adjMatrix_transpose : X.adjMatrixᵀ = X.adjMatrix := X.adjMatrix_isSymm

/-- `X.adjMatrix` is Hermitian over `ℝ`. -/
theorem adjMatrix_isHermitian : X.adjMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr X.adjMatrix_isSymm

section FiniteOps

variable [Fintype V] [DecidableEq V]

/-- The weighted degree `deg_X(u) = 2 w(u, u) + ∑_{v ≠ u} w(u, v)` of vertex `u`. -/
def degree (u : V) : ℝ := 2 * X.weight u u + ∑ v ∈ Finset.univ.erase u, X.weight u v

/-- Definitional expansion of `RealWeightedGraph.degree`. -/
theorem degree_def (u : V) :
    X.degree u = 2 * X.weight u u + ∑ v ∈ Finset.univ.erase u, X.weight u v := rfl

/-- Equivalent sum formula `deg_X(u) = w(u, u) + ∑ v, w(u, v)`. -/
theorem degree_eq_add_sum (u : V) :
    X.degree u = X.weight u u + ∑ v : V, X.weight u v := by
  rw [degree_def, ← Finset.add_sum_erase Finset.univ (fun v ↦ X.weight u v) (Finset.mem_univ u)]
  ring

/-- On a simple graph, `deg_X(u) = ∑ v, w(u, v)`. -/
theorem IsSimple.degree_eq_sum {X : RealWeightedGraph V} (hX : X.IsSimple) (u : V) :
    X.degree u = ∑ v : V, X.weight u v := by
  rw [X.degree_eq_add_sum, hX u, zero_add]

/-- The weighted degree matrix `D(X) = diag(deg_X(u))`. -/
def degreeMatrix : Matrix V V ℝ := Matrix.diagonal X.degree

/-- Definitional expansion of `RealWeightedGraph.degreeMatrix`. -/
theorem degreeMatrix_def : X.degreeMatrix = Matrix.diagonal X.degree := rfl

/-- Entrywise evaluation of `RealWeightedGraph.degreeMatrix`. -/
@[simp, grind =]
theorem degreeMatrix_apply (u v : V) :
    X.degreeMatrix u v = if u = v then X.degree u else 0 :=
  Matrix.diagonal_apply X.degree u v

/-- `X.degreeMatrix` is symmetric. -/
theorem degreeMatrix_isSymm : X.degreeMatrix.IsSymm :=
  Matrix.isSymm_diagonal X.degree

/-- `X.degreeMatrix` is Hermitian over `ℝ`. -/
theorem degreeMatrix_isHermitian : X.degreeMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr X.degreeMatrix_isSymm

/-- The weighted Laplacian matrix `L(X) = D(X) - A(X)`. -/
def laplacianMatrix : Matrix V V ℝ := X.degreeMatrix - X.adjMatrix

/-- Definitional expansion of `RealWeightedGraph.laplacianMatrix`. -/
theorem laplacianMatrix_def : X.laplacianMatrix = X.degreeMatrix - X.adjMatrix := rfl

/-- Entrywise evaluation of `RealWeightedGraph.laplacianMatrix`. -/
@[simp, grind =]
theorem laplacianMatrix_apply (u v : V) :
    X.laplacianMatrix u v = (if u = v then X.degree u else 0) - X.weight u v := rfl

/-- `X.laplacianMatrix` is symmetric. -/
theorem laplacianMatrix_isSymm : X.laplacianMatrix.IsSymm :=
  X.degreeMatrix_isSymm.sub X.adjMatrix_isSymm

/-- Transpose of `X.laplacianMatrix` equals itself. -/
@[simp, grind =]
theorem laplacianMatrix_transpose : X.laplacianMatrixᵀ = X.laplacianMatrix :=
  X.laplacianMatrix_isSymm

/-- `X.laplacianMatrix` is Hermitian over `ℝ`. -/
theorem laplacianMatrix_isHermitian : X.laplacianMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr X.laplacianMatrix_isSymm

/-- Coordinate action of `X.laplacianMatrix` on a vector `x : V → ℝ`. -/
theorem laplacianMatrix_mulVec_apply (x : V → ℝ) (u : V) :
    (X.laplacianMatrix *ᵥ x) u = X.degree u * x u - ∑ v : V, X.weight u v * x v := by
  rw [laplacianMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, degreeMatrix_def,
    Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

/-- On a simple graph, the all-ones vector lies in the kernel of `X.laplacianMatrix`. -/
theorem IsSimple.laplacianMatrix_mulVec_ones {X : RealWeightedGraph V} (hX : X.IsSimple) :
    X.laplacianMatrix *ᵥ (fun _ ↦ 1) = 0 := by
  ext u
  rw [X.laplacianMatrix_mulVec_apply, Pi.zero_apply, hX.degree_eq_sum u, mul_one]
  simp

/-- On a simple graph, `0` lies in the Laplacian eigenvalue support of every vertex. -/
theorem IsSimple.zero_mem_eigenvalueSupport_laplacianMatrix {X : RealWeightedGraph V}
    (hX : X.IsSimple) (u : V) :
    (0 : ℝ) ∈ X.laplacianMatrix.eigenvalueSupport u :=
  X.laplacianMatrix.mem_eigenvalueSupport_of_mulVec
    (by simpa [zero_smul] using hX.laplacianMatrix_mulVec_ones) one_ne_zero

/-- Quadratic form of the Laplacian on a simple graph:
`x ⬝ᵥ (L(X) *ᵥ x) = (1 / 2) * ∑ u, ∑ v, w(u, v) * (x u - x v)^2`. -/
theorem IsSimple.dotProduct_laplacianMatrix_mulVec {X : RealWeightedGraph V} (hX : X.IsSimple)
    (x : V → ℝ) :
    x ⬝ᵥ (X.laplacianMatrix *ᵥ x) =
      (∑ u : V, ∑ v : V, X.weight u v * (x u - x v) ^ 2) / 2 := by
  have hL : x ⬝ᵥ (X.laplacianMatrix *ᵥ x) =
      ∑ u : V, X.degree u * x u ^ 2 - ∑ u : V, ∑ v : V, X.weight u v * x u * x v := by
    simp only [dotProduct, X.laplacianMatrix_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ by ring
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
  have h1 : ∑ u : V, ∑ v : V, X.weight u v * x u ^ 2 = ∑ u : V, X.degree u * x u ^ 2 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_mul, hX.degree_eq_sum u]
  have h2 : ∑ u : V, ∑ v : V, X.weight u v * x v ^ 2 = ∑ v : V, X.degree v * x v ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    calc
      ∑ u : V, X.weight u v = ∑ u : V, X.weight v u :=
        Finset.sum_congr rfl fun u _ ↦ X.weight_symm u v
      _ = X.degree v := (hX.degree_eq_sum v).symm
  have hR : ∑ u : V, ∑ v : V, X.weight u v * (x u - x v) ^ 2 =
      2 * (x ⬝ᵥ (X.laplacianMatrix *ᵥ x)) := by
    have hexp : ∑ u : V, ∑ v : V, X.weight u v * (x u - x v) ^ 2 =
        ∑ u : V, ∑ v : V, (X.weight u v * x u ^ 2 - 2 * (X.weight u v * x u * x v) +
          X.weight u v * x v ^ 2) :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hexp]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, hL]
    ring
  linarith

/-- On a simple graph with nonnegative off-diagonal weights, `L(X)` is positive semidefinite
(in the quadratic-form sense `0 ≤ x ⬝ᵥ (L(X) *ᵥ x)`). -/
theorem IsSimple.dotProduct_laplacianMatrix_mulVec_nonneg {X : RealWeightedGraph V}
    (hX : X.IsSimple) (hpos : ∀ u v : V, u ≠ v → 0 ≤ X.weight u v) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (X.laplacianMatrix *ᵥ x) := by
  rw [hX.dotProduct_laplacianMatrix_mulVec]
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) two_pos.le
  by_cases huv : u = v
  · subst huv; simp [hX u]
  · exact mul_nonneg (hpos u v huv) (sq_nonneg _)

/-- Any eigenvalue in the spectrum of a simple graph Laplacian with nonnegative edge weights is
nonnegative (`0 ≤ θ`). -/
theorem IsSimple.eigenvalue_nonneg_laplacianMatrix {X : RealWeightedGraph V} (hX : X.IsSimple)
    (hpos : ∀ u v : V, u ≠ v → 0 ≤ X.weight u v) {θ : ℝ}
    (hθ : θ ∈ X.laplacianMatrix.charpoly.roots) : 0 ≤ θ := by
  have heig : X.laplacianMatrix.euclideanEigenspace θ ≠ ⊥ := by
    rw [ne_eq, X.laplacianMatrix.euclideanEigenspace_eq_bot_iff
      X.laplacianMatrix_isHermitian]
    exact fun hnot ↦ hnot (Multiset.mem_toFinset.mpr hθ)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
  have hw_eig : X.laplacianMatrix *ᵥ ⇑w = θ • ⇑w :=
    (X.laplacianMatrix.mem_euclideanEigenspace_iff θ w).mp hw_mem
  have hquad := hX.dotProduct_laplacianMatrix_mulVec_nonneg hpos ⇑w
  rw [hw_eig, dotProduct_smul, smul_eq_mul] at hquad
  have hww_pos : 0 < ⇑w ⬝ᵥ ⇑w := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (w u)) fun h0 ↦ hw_ne ?_
    ext u
    have hsq : w u * w u = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (w x)).mp h0.symm u
        (Finset.mem_univ u)
    exact mul_self_eq_zero.mp hsq
  exact nonneg_of_mul_nonneg_left hquad hww_pos

end FiniteOps

/-- Induced subgraph `X \ u` on `{v : V // v ≠ u}` obtained by deleting vertex `u`. -/
def delVertex (u : V) : RealWeightedGraph {v : V // v ≠ u} where
  weight a b := X.weight a.val b.val
  weight_symm a b := X.weight_symm a.val b.val

/-- Weight of `X.delVertex u`. -/
@[simp, grind =]
theorem delVertex_weight (u : V) (a b : {v : V // v ≠ u}) :
    (X.delVertex u).weight a b = X.weight a.val b.val := rfl

end Core

end RealWeightedGraph

/-! ### 1. Bridge from `SimpleGraph` to `RealWeightedGraph` -/

section SimpleGraphBridge

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Canonical unweighted loopless `RealWeightedGraph` associated with `G : SimpleGraph V`. -/
def SimpleGraph.toRealWeightedGraph : RealWeightedGraph V where
  weight u v := if G.Adj u v then 1 else 0
  weight_symm u v := by simp [G.adj_comm]

/-- Entrywise weight of `G.toRealWeightedGraph`. -/
@[simp, grind =]
theorem SimpleGraph.toRealWeightedGraph_weight (u v : V) :
    G.toRealWeightedGraph.weight u v = if G.Adj u v then 1 else 0 := rfl

/-- The simple support graph of `G.toRealWeightedGraph` recovers `G`. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_supportGraph :
    G.toRealWeightedGraph.supportGraph = G := by
  ext u v
  simp only [RealWeightedGraph.supportGraph_adj, SimpleGraph.toRealWeightedGraph_weight, ne_eq]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ ⟨G.ne_of_adj h, one_ne_zero⟩⟩
  · exact ⟨fun h' ↦ absurd rfl h'.2, fun h' ↦ absurd h' h⟩

/-- `G.toRealWeightedGraph` is always simple (loopless). -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_isSimple : G.toRealWeightedGraph.IsSimple := fun u ↦ by
  simp

/-- `G.toRealWeightedGraph` is always unweighted. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_isUnweighted : G.toRealWeightedGraph.IsUnweighted :=
  fun u v ↦ by
    dsimp [SimpleGraph.toRealWeightedGraph]
    split_ifs <;> simp

/-- `G.toRealWeightedGraph` has positive edge weights. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_positiveWeights :
    G.toRealWeightedGraph.PositiveWeights :=
  G.toRealWeightedGraph_isUnweighted.positiveWeights

/-- Connectedness of `G.toRealWeightedGraph` coincides with `G.Connected`. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_isConnected_iff :
    G.toRealWeightedGraph.IsConnected ↔ G.Connected := by
  rw [RealWeightedGraph.isConnected_iff, SimpleGraph.toRealWeightedGraph_supportGraph]

/-- Adjacency matrix compatibility: `G.toRealWeightedGraph.adjMatrix = G.adjMatrix ℝ`. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_adjMatrix :
    G.toRealWeightedGraph.adjMatrix = G.adjMatrix ℝ := by
  ext u v
  simp [SimpleGraph.adjMatrix_apply]

section FiniteBridge

variable [Fintype V] [DecidableEq V]

/-- Weighted degree compatibility: `G.toRealWeightedGraph.degree u = (G.degree u : ℝ)`. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_degree (u : V) :
    G.toRealWeightedGraph.degree u = (G.degree u : ℝ) := by
  rw [(G.toRealWeightedGraph_isSimple).degree_eq_sum u, G.degree_eq_sum_if_adj (R := ℝ)]
  simp [SimpleGraph.toRealWeightedGraph_weight]

/-- Degree matrix compatibility: `G.toRealWeightedGraph.degreeMatrix = G.degMatrix ℝ`. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_degreeMatrix :
    G.toRealWeightedGraph.degreeMatrix = G.degMatrix ℝ := by
  ext u v
  by_cases h : u = v <;> simp [SimpleGraph.degMatrix, h]

/-- Laplacian matrix compatibility: `G.toRealWeightedGraph.laplacianMatrix = G.lapMatrix ℝ`. -/
@[simp]
theorem SimpleGraph.toRealWeightedGraph_laplacianMatrix :
    G.toRealWeightedGraph.laplacianMatrix = G.lapMatrix ℝ := by
  rw [RealWeightedGraph.laplacianMatrix_def, SimpleGraph.lapMatrix,
    G.toRealWeightedGraph_degreeMatrix, G.toRealWeightedGraph_adjMatrix]

end FiniteBridge

end SimpleGraphBridge

/-! ### 2. Isomorphisms, Transposition Involutions, and Cospectrality -/

namespace RealWeightedGraph

section Iso

/-- An isomorphism `X ≃rwg Y` between two real-weighted graphs is a bijection of vertices preserving
all vertex-pair weights (edges and loops). -/
structure Iso {V W : Type*} (X : RealWeightedGraph V) (Y : RealWeightedGraph W) extends V ≃ W where
  /-- Weight-preservation law: `Y.weight (toEquiv u) (toEquiv v) = X.weight u v`. -/
  map_weight' : ∀ u v : V, Y.weight (toEquiv u) (toEquiv v) = X.weight u v

/-- Notation for `RealWeightedGraph.Iso`. -/
scoped infixl:25 " ≃rwg " => RealWeightedGraph.Iso

open scoped RealWeightedGraph

/-- Automorphisms of a real-weighted graph `X`. -/
abbrev Aut {V : Type*} (X : RealWeightedGraph V) : Type _ := X ≃rwg X

instance {V W : Type*} {X : RealWeightedGraph V} {Y : RealWeightedGraph W} :
    EquivLike (X ≃rwg Y) V W where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Two weighted graph isomorphisms with equal underlying functions are equal. -/
@[ext]
theorem Iso.ext {V W : Type*} {X : RealWeightedGraph V} {Y : RealWeightedGraph W}
    {f g : X ≃rwg Y} (h : ∀ x : V, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Weight preservation for an isomorphism `f : X ≃rwg Y`. -/
@[simp, grind =]
theorem Iso.map_weight {V W : Type*} {X : RealWeightedGraph V} {Y : RealWeightedGraph W}
    (f : X ≃rwg Y) (u v : V) : Y.weight (f u) (f v) = X.weight u v := by
  exact f.map_weight' u v

/-- Weight preservation for the inverse of an isomorphism `f : X ≃rwg Y`. -/
@[simp]
theorem Iso.symm_map_weight {V W : Type*} {X : RealWeightedGraph V} {Y : RealWeightedGraph W}
    (f : X ≃rwg Y) (u v : W) : X.weight (f.toEquiv.symm u) (f.toEquiv.symm v) = Y.weight u v := by
  have h := f.map_weight' (f.toEquiv.symm u) (f.toEquiv.symm v)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Identity isomorphism of `X`. -/
def Iso.refl {V : Type*} (X : RealWeightedGraph V) : X ≃rwg X where
  toEquiv := Equiv.refl V
  map_weight' _ _ := rfl

/-- Inverse isomorphism of `f : X ≃rwg Y`. -/
def Iso.symm {V W : Type*} {X : RealWeightedGraph V} {Y : RealWeightedGraph W}
    (f : X ≃rwg Y) : Y ≃rwg X where
  toEquiv := f.toEquiv.symm
  map_weight' u v := f.symm_map_weight u v

/-- Composition of weighted graph isomorphisms. -/
def Iso.trans {U V W : Type*} {X : RealWeightedGraph U} {Y : RealWeightedGraph V}
    {Z : RealWeightedGraph W} (f : X ≃rwg Y) (g : Y ≃rwg Z) : X ≃rwg Z where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_weight' u v := by
    change Z.weight (g (f u)) (g (f v)) = X.weight u v
    rw [g.map_weight, f.map_weight]

end Iso

end RealWeightedGraph

namespace SimpleGraph

open scoped RealWeightedGraph

/-- Lift an underlying simple-graph isomorphism to a weighted graph isomorphism. -/
def Iso.toRealWeightedGraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.toRealWeightedGraph ≃rwg H.toRealWeightedGraph where
  toEquiv := e.toEquiv
  map_weight' u v := by
    change H.toRealWeightedGraph.weight (e u) (e v) = G.toRealWeightedGraph.weight u v
    simp only [SimpleGraph.toRealWeightedGraph_weight]
    exact if_congr e.map_rel_iff rfl rfl

end SimpleGraph

namespace RealWeightedGraph

section Iso

open scoped RealWeightedGraph

/-- Reindexing `X.adjMatrix` along `f : X ≃rwg Y` gives `Y.adjMatrix`. -/
theorem Iso.reindex_adjMatrix {V W : Type*} {X : RealWeightedGraph V} {Y : RealWeightedGraph W}
    (f : X ≃rwg Y) :
    X.adjMatrix.reindex f.toEquiv f.toEquiv = Y.adjMatrix := by
  ext a b
  exact f.symm_map_weight a b

section FiniteIso

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {X : RealWeightedGraph V} {Y : RealWeightedGraph W} (f : X ≃rwg Y)

/-- Weighted degrees are preserved by `f : X ≃rwg Y`. -/
theorem Iso.degree_apply (u : V) : Y.degree (f u) = X.degree u := by
  rw [Y.degree_eq_add_sum, X.degree_eq_add_sum, f.map_weight u u]
  congr 1
  refine (Equiv.sum_comp f.toEquiv (fun w ↦ Y.weight (f u) w)).symm.trans ?_
  exact Finset.sum_congr rfl fun v _ ↦ f.map_weight u v

/-- Reindexing `X.degreeMatrix` along `f : X ≃rwg Y` gives `Y.degreeMatrix`. -/
theorem Iso.reindex_degreeMatrix :
    X.degreeMatrix.reindex f.toEquiv f.toEquiv = Y.degreeMatrix := by
  ext a b
  by_cases h : a = b
  · subst h
    have hf := (f.degree_apply (f.toEquiv.symm a)).symm
    change X.degree (f.toEquiv.symm a) = Y.degree (f.toEquiv (f.toEquiv.symm a)) at hf
    rw [Equiv.apply_symm_apply] at hf
    simp [Matrix.reindex_apply, hf]
  · have hsym : f.toEquiv.symm a ≠ f.toEquiv.symm b := fun heq ↦ h (f.toEquiv.symm.injective heq)
    simp [Matrix.reindex_apply, h, hsym]

/-- Reindexing `X.laplacianMatrix` along `f : X ≃rwg Y` gives `Y.laplacianMatrix`. -/
theorem Iso.reindex_laplacianMatrix :
    X.laplacianMatrix.reindex f.toEquiv f.toEquiv = Y.laplacianMatrix := by
  ext a b
  have hdeg := congrArg (fun M : Matrix W W ℝ ↦ M a b) f.reindex_degreeMatrix
  have hadj := congrArg (fun M : Matrix W W ℝ ↦ M a b) f.reindex_adjMatrix
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, degreeMatrix_apply,
    adjMatrix_apply] at hdeg hadj
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, laplacianMatrix_apply, hdeg, hadj]

/-- Spectral projections of `X.adjMatrix` transform equivariantly under `f : X ≃rwg Y`. -/
theorem Iso.realSpectralProj_adjMatrix_apply (θ : ℝ) (u v : V) :
    Y.adjMatrix.realSpectralProj θ (f u) (f v) = X.adjMatrix.realSpectralProj θ u v := by
  rw [← f.reindex_adjMatrix]
  exact X.adjMatrix.realSpectralProj_reindex_apply f.toEquiv θ u v

/-- Spectral projections of `X.laplacianMatrix` transform equivariantly under `f : X ≃rwg Y`. -/
theorem Iso.realSpectralProj_laplacianMatrix_apply (θ : ℝ) (u v : V) :
    Y.laplacianMatrix.realSpectralProj θ (f u) (f v) =
      X.laplacianMatrix.realSpectralProj θ u v := by
  rw [← f.reindex_laplacianMatrix]
  exact X.laplacianMatrix.realSpectralProj_reindex_apply f.toEquiv θ u v

/-- Automorphic vertices `u` and `f u` are cospectral with respect to `X.adjMatrix`. -/
theorem Aut.areCospectral_adjMatrix (f : X.Aut) (u : V) :
    X.adjMatrix.AreCospectral u (f u) := fun θ ↦
  (f.realSpectralProj_adjMatrix_apply θ u u).symm

/-- Automorphic vertices `u` and `f u` are cospectral with respect to `X.laplacianMatrix`. -/
theorem Aut.areCospectral_laplacianMatrix (f : X.Aut) (u : V) :
    X.laplacianMatrix.AreCospectral u (f u) := fun θ ↦
  (f.realSpectralProj_laplacianMatrix_apply θ u u).symm

end FiniteIso

end Iso

/-! ### 3. Canonical Weighted and Unweighted Graph Families -/

section Families

/-- The weighted complete graph `K_m(ω, η)` on `Fin m` with loop weights `ω` and off-diagonal
edge weights `η`. -/
def weightedComplete (m : ℕ) (ω η : ℝ) : RealWeightedGraph (Fin m) where
  weight u v := if u = v then ω else η
  weight_symm u v := by by_cases h : u = v <;> simp [h, eq_comm]

/-- Entrywise weight of `weightedComplete m ω η`. -/
@[simp, grind =]
theorem weightedComplete_weight (m : ℕ) (ω η : ℝ) (u v : Fin m) :
    (weightedComplete m ω η).weight u v = if u = v then ω else η := rfl

/-- `weightedComplete 2 ω η` has adjacency matrix `Matrix.weightedK2 ω η`. -/
theorem weightedComplete_two_adjMatrix (ω η : ℝ) :
    (weightedComplete 2 ω η).adjMatrix = Matrix.weightedK2 ω η := rfl

/-- When `η ≠ 0`, `weightedComplete m ω η` (`m ≥ 1`) is connected. -/
theorem isConnected_weightedComplete {m : ℕ} (hm : 1 ≤ m) {ω η : ℝ} (hη : η ≠ 0) :
    (weightedComplete m ω η).IsConnected where
  preconnected u v := by
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable (by simp [huv, hη])
  nonempty := ⟨⟨0, by omega⟩⟩

/-- Adjacency matrix decomposition `A(K_m(ω, η)) = (ω - η) I_m + η J_m`. -/
theorem weightedComplete_adjMatrix_eq (m : ℕ) (ω η : ℝ) :
    (weightedComplete m ω η).adjMatrix =
      (ω - η) • (1 : Matrix (Fin m) (Fin m) ℝ) + η • Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext u v
  by_cases h : u = v <;> simp [h]

/-- When `1 ≤ m`, `K_m(ω, η)` is `(2ω + (m - 1)η)`-regular. -/
theorem weightedComplete_degree (m : ℕ) (ω η : ℝ) (u : Fin m) :
    (weightedComplete m ω η).degree u = 2 * ω + ((m : ℝ) - 1) * η := by
  rw [RealWeightedGraph.degree_eq_add_sum]
  simp only [weightedComplete_weight, ↓reduceIte]
  rw [← Finset.add_sum_erase Finset.univ (fun v : Fin m ↦ if u = v then ω else η)
    (Finset.mem_univ u)]
  have hrest : ∑ v ∈ Finset.univ.erase u, (if u = v then ω else η) = ((m : ℝ) - 1) * η := by
    rw [Finset.sum_congr rfl (fun v hv ↦ show (if u = v then ω else η) = η by
        simp [(Finset.ne_of_mem_erase hv).symm]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
    rw [Nat.cast_sub hm1, Nat.cast_one]
  simp only [↓reduceIte]
  linarith

/-- Join `X ∨ Y` of two real-weighted graphs on `V ⊕ W`: retains internal weights and assigns
weight `1` between `V` and `W`. -/
def join {V W : Type*} (X : RealWeightedGraph V) (Y : RealWeightedGraph W) :
    RealWeightedGraph (V ⊕ W) where
  weight
    | Sum.inl u, Sum.inl v => X.weight u v
    | Sum.inl _, Sum.inr _ => 1
    | Sum.inr _, Sum.inl _ => 1
    | Sum.inr u, Sum.inr v => Y.weight u v
  weight_symm a b := by cases a <;> cases b <;> simp [X.weight_symm, Y.weight_symm]

/-- Weight evaluation of `RealWeightedGraph.join` across `Sum.inl`/`Sum.inr`. -/
@[simp, grind =]
theorem join_weight_inl_inl {V W : Type*} (X : RealWeightedGraph V) (Y : RealWeightedGraph W)
    (u v : V) : (X.join Y).weight (Sum.inl u) (Sum.inl v) = X.weight u v := rfl

/-- Weight evaluation of `RealWeightedGraph.join` from `Sum.inl` to `Sum.inr`. -/
@[simp, grind =]
theorem join_weight_inl_inr {V W : Type*} (X : RealWeightedGraph V) (Y : RealWeightedGraph W)
    (u : V) (v : W) : (X.join Y).weight (Sum.inl u) (Sum.inr v) = 1 := rfl

/-- Weight evaluation of `RealWeightedGraph.join` from `Sum.inr` to `Sum.inl`. -/
@[simp, grind =]
theorem join_weight_inr_inl {V W : Type*} (X : RealWeightedGraph V) (Y : RealWeightedGraph W)
    (u : W) (v : V) : (X.join Y).weight (Sum.inr u) (Sum.inl v) = 1 := rfl

/-- Weight evaluation of `RealWeightedGraph.join` on `Sum.inr`. -/
@[simp, grind =]
theorem join_weight_inr_inr {V W : Type*} (X : RealWeightedGraph V) (Y : RealWeightedGraph W)
    (u v : W) : (X.join Y).weight (Sum.inr u) (Sum.inr v) = Y.weight u v := rfl

/-- Compatibility of graph join with `SimpleGraph.toRealWeightedGraph`. -/
theorem toRealWeightedGraph_join {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.join H).Adj] :
    (G.join H).toRealWeightedGraph = G.toRealWeightedGraph.join H.toRealWeightedGraph := by
  ext (u | u) (v | v) <;> simp only [SimpleGraph.toRealWeightedGraph_weight, join_weight_inl_inl,
    join_weight_inl_inr, join_weight_inr_inl, join_weight_inr_inr, SimpleGraph.join_adj_inl,
    SimpleGraph.join_adj_inl_inr, SimpleGraph.join_adj_inr_inl, SimpleGraph.join_adj_inr,
    ↓reduceIte]

/-- Block decomposition of `A(X ∨ Y)`. -/
theorem join_adjMatrix {V W : Type*} (X : RealWeightedGraph V) (Y : RealWeightedGraph W) :
    (X.join Y).adjMatrix =
      Matrix.fromBlocks X.adjMatrix (Matrix.of fun _ _ ↦ (1 : ℝ))
        (Matrix.of fun _ _ ↦ (1 : ℝ)) Y.adjMatrix := by
  ext (u | u) (v | v) <;> simp

/-- Reindex `(cocktailPartyGraph m).adjMatrix ℝ` to Kronecker form `(J_m - I_m) ⊗ₖ J_2`,
equivalently `A(K_{2m}) - (I_m ⊗ₖ A(K_2))`. -/
theorem adjMatrix_cocktailPartyGraph_eq_sub_kronecker (m : ℕ) :
    (SimpleGraph.cocktailPartyGraph m).adjMatrix ℝ =
      (Matrix.of (fun _ _ : Fin m × Bool ↦ (1 : ℝ)) - 1) -
        ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ
          Matrix.of (fun a b : Bool ↦ if a = b then 0 else 1)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [SimpleGraph.adjMatrix_apply, hij, hab]

end Families

end RealWeightedGraph
