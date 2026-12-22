/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Weighted Undirected Graph Laplacians, Incidence Matrices, and Algebraic Connectivity

Finite weighted undirected graphs `PaperLib.SimpleGraph.WeightedGraph`, combinatorial weighted
Laplacians `X.laplacian := X.weightMatrix.outLaplacian`, oriented weighted incidence matrices
`X.incidenceMatrix`, weighted algebraic connectivity `X.algebraicConnectivity`, Rayleigh and
span-energy inequalities, and $K_2$, $P_3$, $\overline{K_2}$ witnesses.

## Main declarations

- **Weighted graphs & Laplacians**: `PaperLib.SimpleGraph.WeightedGraph`,
  `WeightedGraph.weight_nonneg`,
  `WeightedGraph.weight_self`, `WeightedGraph.weight_pos_iff`, `WeightedGraph.ofSimpleGraph`,
  `WeightedGraph.weightMatrix`, `WeightedGraph.isSymm_weightMatrix`,
  `WeightedGraph.isNonnegWeightMatrix_weightMatrix`,
  `WeightedGraph.isStronglyConnected_weightMatrix_iff`, `WeightedGraph.laplacian`,
  `WeightedGraph.laplacian_def`, `WeightedGraph.isSymm_laplacian`,
  `WeightedGraph.isHermitian_laplacian`, `WeightedGraph.posSemidef_laplacian`,
  `WeightedGraph.laplacian_mulVec_apply`, `WeightedGraph.laplacian_mulVec_one`,
  `WeightedGraph.vecMul_one_laplacian`, `WeightedGraph.laplacian_mulVec_const`,
  `WeightedGraph.laplacian_mulVec_add_const`, `WeightedGraph.laplacian_mulVec_sub_const`,
  `WeightedGraph.dotProduct_laplacian_mulVec_eq_dirichlet`,
  `WeightedGraph.dotProduct_laplacian_mulVec_nonneg`.
- **Oriented weighted incidence matrices**: `WeightedGraph.edgeEndpoints`,
  `WeightedGraph.incidenceMatrix`, `WeightedGraph.edgeCard`,
  `WeightedGraph.edgeCard_eq_card_edgeFinset`, `WeightedGraph.edgeCard_pos_of_connected`,
  `WeightedGraph.vecMul_one_incidenceMatrix`, `WeightedGraph.incidenceMatrix_mul_transpose`,
  `WeightedGraph.dotProduct_transpose_incidenceMatrix_mulVec`,
  `WeightedGraph.neg_incidenceMatrix_mulVec_odd_eq_neighbor_sum`,
  `WeightedGraph.neg_incidenceMatrix_mulVec_odd_const_eq_neighbor_sum`.
- **Weighted algebraic connectivity & witnesses**: `WeightedGraph.algebraicConnectivity`,
  `WeightedGraph.algebraicConnectivity_def`, `WeightedGraph.algebraicConnectivity_nonneg`,
  `WeightedGraph.finrank_ker_toLin'_laplacian_eq_one`,
  `WeightedGraph.rootMultiplicity_zero_charpoly_laplacian_eq_one`,
  `WeightedGraph.algebraicConnectivity_pos`,
  `WeightedGraph.algebraicConnectivity_mem_range_eigenvalues`,
  `WeightedGraph.algebraicConnectivity_le_of_eigenvalue_ne_zero`,
  `WeightedGraph.isLeast_nonzero_eigenvalue_algebraicConnectivity`,
  `WeightedGraph.algebraicConnectivity_attained`,
  `WeightedGraph.algebraicConnectivity_mul_dotProduct_le`,
  `WeightedGraph.algebraicConnectivity_mul_quad_le_quad_sq`,
  `WeightedGraph.algebraicConnectivity_mul_span_sq_le`,
  `WeightedGraph.laplacian_quad_le_sum_weight_mul_span_sq`,
  `WeightedGraph.laplacian_quad_eq_zero_iff_const`, `WeightedGraph.weightedK2`,
  `WeightedGraph.algebraicConnectivity_weightedK2`, `WeightedGraph.weightedK2_span_energy_eq`,
  `WeightedGraph.algebraicConnectivity_ofSimpleGraph_pathGraph_three`,
  `WeightedGraph.algebraicConnectivity_ofSimpleGraph_bot_fin_two`,
  `WeightedGraph.finrank_ker_toLin'_laplacian_ofSimpleGraph_bot_fin_two`.

## References

* R. Aldana-López, D. Gómez-Gutiérrez, E. Jiménez-Rodríguez, J. D. Sánchez-Torres, A. G.
  Loukianov, *On predefined-time consensus protocols for dynamic networks*, arXiv:1910.08450
  (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix InnerProductSpace

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Weighted Undirected Graphs and Weight Matrices -/

/-- A weighted undirected simple graph on vertex type `V`, carrying a simple graph `graph` and
symmetric positive edge weights `weight` supported strictly on adjacent vertex pairs. -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Underlying undirected simple graph on vertex set `V`. -/
  graph : SimpleGraph V
  /-- Edge-weight function on `V × V`. -/
  weight : V → V → ℝ
  /-- Symmetry of edge weights: `weight u v = weight v u`. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Adjacent vertices carry strictly positive edge weight. -/
  weight_pos_of_adj : ∀ {u v}, graph.Adj u v → 0 < weight u v
  /-- Non-adjacent vertex pairs carry zero weight. -/
  weight_eq_zero_of_not_adj : ∀ {u v}, ¬ graph.Adj u v → weight u v = 0

namespace WeightedGraph
section Basic
variable {V : Type*} (X : WeightedGraph V)

/-- Every edge weight of a `WeightedGraph` is nonnegative. -/
theorem weight_nonneg (u v : V) : 0 ≤ X.weight u v := by
  by_cases h : X.graph.Adj u v
  · exact (X.weight_pos_of_adj h).le
  · exact (X.weight_eq_zero_of_not_adj h).ge

/-- Diagonal (self-loop) weights vanish in every `WeightedGraph`. -/
@[simp, grind =] theorem weight_self (u : V) : X.weight u u = 0 :=
  X.weight_eq_zero_of_not_adj X.graph.irrefl

/-- Strict positivity of `X.weight u v` characterizes adjacency in `X.graph`. -/
@[simp, grind =] theorem weight_pos_iff {u v : V} : 0 < X.weight u v ↔ X.graph.Adj u v :=
  ⟨fun h ↦ by by_contra hna; exact lt_irrefl 0 (X.weight_eq_zero_of_not_adj hna ▸ h),
    X.weight_pos_of_adj⟩

/-- Zero weight characterizes non-adjacency in `X.graph`. -/
theorem weight_eq_zero_iff {u v : V} : X.weight u v = 0 ↔ ¬ X.graph.Adj u v :=
  ⟨fun h ha ↦ (X.weight_pos_of_adj ha).ne' h, X.weight_eq_zero_of_not_adj⟩

/-- Promote an unweighted `SimpleGraph V` to a `WeightedGraph V` with unit weights `1` on edges
and `0` on non-edges. -/
noncomputable def ofSimpleGraph (G : SimpleGraph V) : WeightedGraph V where
  graph := G
  weight u v := by classical exact if G.Adj u v then 1 else 0
  weight_symm u v := by classical simp only [G.adj_comm]
  weight_pos_of_adj h := by classical simp [h]
  weight_eq_zero_of_not_adj h := by classical simp [h]

@[simp, grind =] theorem ofSimpleGraph_graph (G : SimpleGraph V) : (ofSimpleGraph G).graph = G := by
  rfl

/-- Definitional evaluation of `(ofSimpleGraph G).weight` when `G.Adj` is decidable. -/
theorem ofSimpleGraph_weight_def (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (ofSimpleGraph G).weight u v = if G.Adj u v then 1 else 0 := by
  unfold ofSimpleGraph; dsimp only; split_ifs with h <;> simp

@[simp] theorem ofSimpleGraph_weight_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (ofSimpleGraph G).weight u v = 1 := by classical simp [ofSimpleGraph_weight_def, h]

@[simp] theorem ofSimpleGraph_weight_of_not_adj {G : SimpleGraph V} {u v : V} (h : ¬ G.Adj u v) :
    (ofSimpleGraph G).weight u v = 0 := by classical simp [ofSimpleGraph_weight_def, h]

/-- The symmetric nonnegative weight matrix `Matrix.of X.weight : Matrix V V ℝ`. -/
def weightMatrix : Matrix V V ℝ := Matrix.of X.weight

lemma weightMatrix_def : X.weightMatrix = Matrix.of X.weight := by rfl

@[simp, grind =] theorem weightMatrix_apply (i j : V) : X.weightMatrix i j = X.weight i j := by rfl

/-- `X.weightMatrix` is symmetric. -/
theorem isSymm_weightMatrix : X.weightMatrix.IsSymm := Matrix.ext fun i j ↦ X.weight_symm j i

/-- `X.weightMatrix` is a nonnegative weight matrix (`Matrix.IsNonnegWeightMatrix`). -/
theorem isNonnegWeightMatrix_weightMatrix : X.weightMatrix.IsNonnegWeightMatrix :=
  fun i j ↦ X.weight_nonneg i j

/-- Adjacency in the support digraph of `X.weightMatrix` coincides with `X.graph.Adj`. -/
@[grind =] theorem supportDigraph_weightMatrix_adj (i j : V) :
    X.weightMatrix.supportDigraph.Adj i j ↔ X.graph.Adj i j := by simp [Matrix.supportDigraph_adj]

/-- Strong connectivity of `X.weightMatrix` is equivalent to preconnectedness of `X.graph`. -/
theorem isStronglyConnected_weightMatrix_iff :
    X.weightMatrix.IsStronglyConnected ↔ X.graph.Preconnected := by
  rw [Matrix.isStronglyConnected_iff, Preconnected]
  have hadj : X.weightMatrix.supportDigraph.Adj = X.graph.Adj :=
    funext₂ fun i j ↦ propext (X.supportDigraph_weightMatrix_adj i j)
  simp_rw [hadj, reachable_iff_reflTransGen]

/-- On a nonempty vertex set, strong connectivity of `X.weightMatrix` is equivalent to
connectedness of `X.graph`. -/
theorem isStronglyConnected_weightMatrix_iff_connected [Nonempty V] :
    X.weightMatrix.IsStronglyConnected ↔ X.graph.Connected :=
  X.isStronglyConnected_weightMatrix_iff.trans ⟨fun h ↦ ⟨h⟩, fun h ↦ h.preconnected⟩
end Basic

/-! ### 2. Weighted Graph Laplacian -/

section Laplacian
variable {V : Type*} [Fintype V] (X : WeightedGraph V)

/-- The weighted graph Laplacian `X.laplacian := X.weightMatrix.outLaplacian` on a finite vertex
type `V`. -/
noncomputable def laplacian : Matrix V V ℝ :=
  let _ := Classical.decEq V
  X.weightMatrix.outLaplacian

lemma laplacian_def [DecidableEq V] : X.laplacian = X.weightMatrix.outLaplacian := by
  unfold laplacian; congr!

/-- `X.laplacian` is symmetric. -/
theorem isSymm_laplacian : X.laplacian.IsSymm := by
  classical rw [X.laplacian_def, Matrix.isSymm_outLaplacian_iff]; exact X.isSymm_weightMatrix

/-- `X.laplacian` is Hermitian. -/
theorem isHermitian_laplacian : X.laplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr X.isSymm_laplacian

/-- `X.laplacian` is positive semidefinite. -/
theorem posSemidef_laplacian : X.laplacian.PosSemidef := by
  classical
  rw [X.laplacian_def, ← Matrix.symOutLaplacian_eq_of_isSymm X.isSymm_weightMatrix]
  exact Matrix.posSemidef_symOutLaplacian_of_isWeightBalanced
    X.isNonnegWeightMatrix_weightMatrix X.isSymm_weightMatrix.isWeightBalanced

/-- Unfiltered row-wise action of `X.laplacian` on a vector `x : V → ℝ`. -/
theorem laplacian_mulVec_apply_univ (x : V → ℝ) (i : V) :
    (X.laplacian *ᵥ x) i = ∑ j : V, X.weight i j * (x i - x j) := by
  classical rw [X.laplacian_def, Matrix.outLaplacian_mulVec_apply]; rfl

/-- Neighbor-sum action of `X.laplacian` on a vector `x : V → ℝ`. -/
theorem laplacian_mulVec_apply [DecidableRel X.graph.Adj] (x : V → ℝ) (i : V) :
    (X.laplacian *ᵥ x) i = ∑ j ∈ X.graph.neighborFinset i, X.weight i j * (x i - x j) := by
  rw [X.laplacian_mulVec_apply_univ]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
  rw [X.weight_eq_zero_of_not_adj (fun ha ↦ hj ((X.graph.mem_neighborFinset i j).mpr ha)), zero_mul]

/-- The all-ones vector lies in the right kernel of `X.laplacian`. -/
@[simp] theorem laplacian_mulVec_one : X.laplacian *ᵥ (1 : V → ℝ) = 0 := by
  classical rw [X.laplacian_def]; exact X.weightMatrix.outLaplacian_mulVec_const 1

/-- The all-ones vector lies in the left kernel of `X.laplacian`. -/
@[simp] theorem vecMul_one_laplacian : (1 : V → ℝ) ᵥ* X.laplacian = 0 := by
  rw [← Matrix.mulVec_transpose, X.isSymm_laplacian.eq, X.laplacian_mulVec_one]

/-- Every constant vector lies in the kernel of `X.laplacian`. -/
@[simp] theorem laplacian_mulVec_const (c : ℝ) : X.laplacian *ᵥ (fun _ ↦ c) = 0 := by
  classical rw [X.laplacian_def]; exact X.weightMatrix.outLaplacian_mulVec_const c

/-- Adding a constant shift to `x` leaves `X.laplacian *ᵥ x` unchanged. -/
theorem laplacian_mulVec_add_const (x : V → ℝ) (c : ℝ) :
    X.laplacian *ᵥ (fun i ↦ x i + c) = X.laplacian *ᵥ x := by
  rw [show (fun i ↦ x i + c) = x + fun _ ↦ c from rfl, Matrix.mulVec_add,
    X.laplacian_mulVec_const, add_zero]

/-- Subtracting a constant shift from `x` leaves `X.laplacian *ᵥ x` unchanged. -/
theorem laplacian_mulVec_sub_const (x : V → ℝ) (c : ℝ) :
    X.laplacian *ᵥ (fun i ↦ x i - c) = X.laplacian *ᵥ x := by
  rw [show (fun i ↦ x i - c) = x - fun _ ↦ c from rfl, Matrix.mulVec_sub,
    X.laplacian_mulVec_const, sub_zero]

/-- Dirichlet quadratic form identity for `X.laplacian`:
`x ⬝ᵥ (X.laplacian *ᵥ x) = (1 / 2 : ℝ) * ∑ i, ∑ j, X.weight i j * (x i - x j) ^ 2`. -/
theorem dotProduct_laplacian_mulVec_eq_dirichlet (x : V → ℝ) :
    x ⬝ᵥ (X.laplacian *ᵥ x) = (1 / 2 : ℝ) * ∑ i, ∑ j, X.weight i j * (x i - x j) ^ 2 := by
  classical
  rw [X.laplacian_def,
    Matrix.dotProduct_outLaplacian_mulVec_eq_dirichlet X.isSymm_weightMatrix.isWeightBalanced,
    one_div]
  rfl

/-- The Laplacian quadratic form `x ⬝ᵥ (X.laplacian *ᵥ x)` is always nonnegative. -/
theorem dotProduct_laplacian_mulVec_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ (X.laplacian *ᵥ x) := by
  simpa only [star_trivial] using X.posSemidef_laplacian.dotProduct_mulVec_nonneg x

/-- For a simple graph `G`, `(WeightedGraph.ofSimpleGraph G).laplacian` equals `G.lapMatrix ℝ`. -/
theorem ofSimpleGraph_laplacian [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (ofSimpleGraph G).laplacian = G.lapMatrix ℝ := by
  rw [laplacian_def, Matrix.outLaplacian_def, lapMatrix, degMatrix]
  have hwt : (ofSimpleGraph G).weightMatrix = G.adjMatrix ℝ := by
    ext i j; simp [ofSimpleGraph_weight_def, adjMatrix_apply]
  rw [hwt]; congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.outWeight_def, G.degree_eq_sum_if_adj, adjMatrix_apply]
  · simp [hij]
end Laplacian
end WeightedGraph

/-! ### 3. Weighted Oriented Incidence Matrix -/

namespace WeightedGraph
section IncidenceMatrix

/-- Canonical orientation endpoints `(u, v)` of an edge `e : G.edgeSet` obtained via
`Classical.choose` on `e.2 : e.1 ∈ G.edgeSet`, satisfying `s(u, v) = e.1` and `G.Adj u v`. -/
noncomputable def edgeEndpoints {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) : V × V :=
  Classical.choose (show ∃ p : V × V, s(p.1, p.2) = e.val ∧ G.Adj p.1 p.2 from by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl, he⟩)

lemma edgeEndpoints_mk {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    s((edgeEndpoints e).1, (edgeEndpoints e).2) = e.val :=
  (Classical.choose_spec (show ∃ p : V × V, s(p.1, p.2) = e.val ∧ G.Adj p.1 p.2 from by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl, he⟩)).1

/-- The chosen orientation endpoints of an edge `e : G.edgeSet` are adjacent in `G`. -/
theorem edgeEndpoints_adj {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    G.Adj (edgeEndpoints e).1 (edgeEndpoints e).2 :=
  (Classical.choose_spec (show ∃ p : V × V, s(p.1, p.2) = e.val ∧ G.Adj p.1 p.2 from by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v => exact ⟨(u, v), rfl, he⟩)).2

/-- The chosen orientation endpoints of an edge `e : G.edgeSet` are distinct. -/
theorem edgeEndpoints_ne {V : Type*} {G : SimpleGraph V} (e : G.edgeSet) :
    (edgeEndpoints e).1 ≠ (edgeEndpoints e).2 := (edgeEndpoints_adj e).ne

end IncidenceMatrix
section IncidenceDefs
variable {V : Type*} (X : WeightedGraph V)

/-- Weighted oriented incidence matrix `X.incidenceMatrix : Matrix V X.graph.edgeSet ℝ`:
each column `e` with chosen orientation `(u, v) = edgeEndpoints e` assigns
`+√(X.weight u v)` at `u`, `-√(X.weight u v)` at `v`, and `0` elsewhere. -/
noncomputable def incidenceMatrix : Matrix V X.graph.edgeSet ℝ :=
  let _ := Classical.decEq V
  Matrix.of fun w e ↦
    let p := edgeEndpoints e
    if w = p.1 then Real.sqrt (X.weight p.1 p.2)
    else if w = p.2 then -Real.sqrt (X.weight p.1 p.2)
    else 0

lemma incidenceMatrix_def [DecidableEq V] :
    X.incidenceMatrix = Matrix.of fun w e ↦
      if w = (edgeEndpoints e).1 then Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2)
      else if w = (edgeEndpoints e).2 then
        -Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2)
      else 0 := by unfold incidenceMatrix; congr!

@[simp, grind =] theorem incidenceMatrix_apply [DecidableEq V] (w : V) (e : X.graph.edgeSet) :
    X.incidenceMatrix w e =
      if w = (edgeEndpoints e).1 then Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2)
      else if w = (edgeEndpoints e).2 then
        -Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2)
      else 0 := by rw [X.incidenceMatrix_def, Matrix.of_apply]

/-- Evaluation of `X.incidenceMatrix` at the head `(edgeEndpoints e).1` of edge `e`. -/
theorem incidenceMatrix_apply_fst (e : X.graph.edgeSet) :
    X.incidenceMatrix (edgeEndpoints e).1 e =
      Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2) := by
  classical simp [incidenceMatrix_apply]

/-- Evaluation of `X.incidenceMatrix` at the tail `(edgeEndpoints e).2` of edge `e`. -/
theorem incidenceMatrix_apply_snd (e : X.graph.edgeSet) :
    X.incidenceMatrix (edgeEndpoints e).2 e =
      -Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2) := by
  classical simp [incidenceMatrix_apply, (edgeEndpoints_ne e).symm]

/-- Vanishing of `X.incidenceMatrix w e` when `w` is not incident to `e`. -/
theorem incidenceMatrix_apply_of_notMem {w : V} {e : X.graph.edgeSet} (hw : w ∉ (e : Sym2 V)) :
    X.incidenceMatrix w e = 0 := by
  classical
  rw [← edgeEndpoints_mk e] at hw
  have h1 : w ≠ (edgeEndpoints e).1 := fun h ↦ hw (h ▸ Sym2.mem_mk_left _ _)
  have h2 : w ≠ (edgeEndpoints e).2 := fun h ↦ hw (h ▸ Sym2.mem_mk_right _ _)
  simp [incidenceMatrix_apply, h1, h2]

/-- Number of undirected edges in `X.graph`, defined as `Nat.card X.graph.edgeSet`. -/
noncomputable def edgeCard : ℕ := Nat.card X.graph.edgeSet

lemma edgeCard_def : X.edgeCard = Nat.card X.graph.edgeSet := by rfl

/-- Identification of `X.edgeCard` with `X.graph.edgeFinset.card`. -/
theorem edgeCard_eq_card_edgeFinset [Fintype X.graph.edgeSet] :
    X.edgeCard = X.graph.edgeFinset.card := by
  rw [edgeCard_def, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

/-- Any connected weighted graph on at least `2` vertices has at least one edge. -/
theorem edgeCard_pos_of_connected [Fintype V] (hconn : X.graph.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < X.edgeCard := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hadj _ =>
    have : Nonempty X.graph.edgeSet := ⟨⟨s(u, b), X.graph.mem_edgeSet.mpr hadj⟩⟩
    exact Nat.card_pos
end IncidenceDefs

section IncidenceCalculus
variable {V : Type*} [Fintype V] (X : WeightedGraph V)

private lemma sum_incidenceMatrix_mul_eq (e : X.graph.edgeSet) (f : V → ℝ) :
    ∑ w : V, X.incidenceMatrix w e * f w =
      Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2) *
        (f (edgeEndpoints e).1 - f (edgeEndpoints e).2) := by
  classical
  set p := edgeEndpoints e
  have hp2 : p.2 ∈ Finset.univ.erase p.1 :=
    Finset.mem_erase.mpr ⟨(edgeEndpoints_ne e).symm, Finset.mem_univ p.2⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
    ← Finset.add_sum_erase _ _ hp2, Finset.sum_eq_zero]
  · rw [incidenceMatrix_apply_fst, incidenceMatrix_apply_snd]; ring
  · intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hw2, hw'⟩
    have hw1 : w ≠ p.1 := (Finset.mem_erase.mp hw').1
    have hnot : w ∉ (e : Sym2 V) := by
      rw [← edgeEndpoints_mk e, Sym2.mem_iff]
      rintro (rfl | rfl) <;> [exact hw1 rfl; exact hw2 rfl]
    rw [X.incidenceMatrix_apply_of_notMem hnot, zero_mul]

/-- Every column of `X.incidenceMatrix` sums to `0`: `(1 : V → ℝ) ᵥ* X.incidenceMatrix = 0`. -/
@[simp] theorem vecMul_one_incidenceMatrix : (1 : V → ℝ) ᵥ* X.incidenceMatrix = 0 := by
  ext e; simpa [Matrix.vecMul, dotProduct] using X.sum_incidenceMatrix_mul_eq e 1

/-- Action of `X.incidenceMatrixᵀ` on a vertex vector `x : V → ℝ`. -/
theorem transpose_incidenceMatrix_mulVec_apply (x : V → ℝ) (e : X.graph.edgeSet) :
    (X.incidenceMatrixᵀ *ᵥ x) e =
      Real.sqrt (X.weight (edgeEndpoints e).1 (edgeEndpoints e).2) *
        (x (edgeEndpoints e).1 - x (edgeEndpoints e).2) := by
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using X.sum_incidenceMatrix_mul_eq e x

private lemma sum_edgeSet_eq_sum_neighborFinset [Fintype X.graph.edgeSet] [DecidableRel X.graph.Adj]
    (i : V) (f : X.graph.edgeSet → ℝ) (g : V → ℝ)
    (hf0 : ∀ e : X.graph.edgeSet, i ∉ (e : Sym2 V) → f e = 0)
    (hfg : ∀ (j : V) (hj : X.graph.Adj i j), f ⟨s(i, j), X.graph.mem_edgeSet.mpr hj⟩ = g j) :
    ∑ e : X.graph.edgeSet, f e = ∑ j ∈ X.graph.neighborFinset i, g j := by
  classical
  have hsub : ∑ e : X.graph.edgeSet, f e =
      ∑ e ∈ Finset.univ.filter (fun e : X.graph.edgeSet ↦ i ∈ (e : Sym2 V)), f e := by
    rw [Finset.sum_filter_of_ne]
    exact fun e _ hne ↦ by_contra fun hnot ↦ hne (hf0 e hnot)
  rw [hsub]; symm
  refine Finset.sum_bij
    (fun j hj ↦ (⟨s(i, j), X.graph.mem_edgeSet.mpr ((X.graph.mem_neighborFinset i j).mp hj)⟩ :
      X.graph.edgeSet))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left i j⟩)
    (fun j₁ _ j₂ hj₂ heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h ((X.graph.mem_neighborFinset i j₂).mp hj₂).ne)
    (fun e he ↦ by
      have hi : i ∈ (e : Sym2 V) := (Finset.mem_filter.mp he).2
      have hspec : s(i, Sym2.Mem.other hi) = (e : Sym2 V) := Sym2.other_spec hi
      exact ⟨Sym2.Mem.other hi,
        (X.graph.mem_neighborFinset i _).mpr (X.graph.mem_edgeSet.mp (hspec.symm ▸ e.property)),
        Subtype.ext hspec⟩)
    (fun j hj ↦ (hfg j ((X.graph.mem_neighborFinset i j).mp hj)).symm)

/-- Incidence factorization of the weighted Laplacian:
`X.incidenceMatrix * X.incidenceMatrixᵀ = X.laplacian`. -/
@[simp] theorem incidenceMatrix_mul_transpose [Fintype X.graph.edgeSet] :
    X.incidenceMatrix * X.incidenceMatrixᵀ = X.laplacian := by
  classical
  ext i j; rw [Matrix.mul_apply, X.laplacian_def, Matrix.outLaplacian_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.outWeight_def, X.weightMatrix_apply, X.weight_self, sub_zero,
      Matrix.transpose_apply]
    have hdiag : ∑ e : X.graph.edgeSet, X.incidenceMatrix i e * X.incidenceMatrix i e =
        ∑ k ∈ X.graph.neighborFinset i, X.weight i k := by
      refine X.sum_edgeSet_eq_sum_neighborFinset i _ _
        (fun e hi ↦ by rw [X.incidenceMatrix_apply_of_notMem hi, mul_zero]) (fun k hk ↦ ?_)
      let e : X.graph.edgeSet := ⟨s(i, k), X.graph.mem_edgeSet.mpr hk⟩
      rcases Sym2.eq_iff.mp (edgeEndpoints_mk e) with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · rw [congrArg (X.incidenceMatrix · e) hp1.symm, incidenceMatrix_apply_fst,
          Real.mul_self_sqrt (X.weight_nonneg _ _), hp1, hp2]
      · rw [congrArg (X.incidenceMatrix · e) hp2.symm, incidenceMatrix_apply_snd, neg_mul_neg,
          Real.mul_self_sqrt (X.weight_nonneg _ _), hp1, hp2, X.weight_symm k i]
    rw [hdiag]
    exact Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦
      X.weight_eq_zero_of_not_adj fun ha ↦ hk ((X.graph.mem_neighborFinset i k).mpr ha)
  · simp only [hij, ↓reduceIte, zero_sub, X.weightMatrix_apply, Matrix.transpose_apply]
    by_cases hadj : X.graph.Adj i j
    · let e₀ : X.graph.edgeSet := ⟨s(i, j), X.graph.mem_edgeSet.mpr hadj⟩
      rw [Finset.sum_eq_single e₀]
      · rcases Sym2.eq_iff.mp (edgeEndpoints_mk e₀) with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · rw [← hp1, ← hp2, incidenceMatrix_apply_fst, incidenceMatrix_apply_snd, mul_neg,
            Real.mul_self_sqrt (X.weight_nonneg _ _), hp1, hp2]
        · rw [← hp1, ← hp2, incidenceMatrix_apply_snd, incidenceMatrix_apply_fst, neg_mul,
            Real.mul_self_sqrt (X.weight_nonneg _ _), hp1, hp2, X.weight_symm j i]
      · intro e _ hne
        by_contra hnz
        have hi : i ∈ (e : Sym2 V) :=
          by_contra fun hni ↦ hnz (by rw [X.incidenceMatrix_apply_of_notMem hni, zero_mul])
        have hj : j ∈ (e : Sym2 V) :=
          by_contra fun hnj ↦ hnz (by rw [X.incidenceMatrix_apply_of_notMem hnj, mul_zero])
        exact hne (Subtype.ext ((Sym2.mem_and_mem_iff hij).mp ⟨hi, hj⟩))
      · exact fun hm ↦ absurd (Finset.mem_univ e₀) hm
    · rw [X.weight_eq_zero_of_not_adj hadj, neg_zero]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases hi : i ∈ (e : Sym2 V)
      · have hj : j ∉ (e : Sym2 V) := fun hj ↦
          hadj (X.graph.mem_edgeSet.mp (((Sym2.mem_and_mem_iff hij).mp ⟨hi, hj⟩) ▸ e.property))
        rw [X.incidenceMatrix_apply_of_notMem hj, mul_zero]
      · rw [X.incidenceMatrix_apply_of_notMem hi, zero_mul]

/-- Coboundary Dirichlet identity:
`(X.incidenceMatrixᵀ *ᵥ x) ⬝ᵥ (X.incidenceMatrixᵀ *ᵥ x) = x ⬝ᵥ (X.laplacian *ᵥ x)`. -/
@[simp] theorem dotProduct_transpose_incidenceMatrix_mulVec [Fintype X.graph.edgeSet] (x : V → ℝ) :
    (X.incidenceMatrixᵀ *ᵥ x) ⬝ᵥ (X.incidenceMatrixᵀ *ᵥ x) = x ⬝ᵥ (X.laplacian *ᵥ x) := by
  calc (X.incidenceMatrixᵀ *ᵥ x) ⬝ᵥ (X.incidenceMatrixᵀ *ᵥ x)
      = (x ᵥ* X.incidenceMatrix) ⬝ᵥ (X.incidenceMatrixᵀ *ᵥ x) := by
          nth_rw 1 [Matrix.mulVec_transpose]
    _ = x ⬝ᵥ (X.incidenceMatrix *ᵥ (X.incidenceMatrixᵀ *ᵥ x)) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
    _ = x ⬝ᵥ ((X.incidenceMatrix * X.incidenceMatrixᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = x ⬝ᵥ (X.laplacian *ᵥ x) := by rw [X.incidenceMatrix_mul_transpose]

/-- Odd-nonlinearity incidence divergence identity with symmetric edge gain `κ`:
`-(X.incidenceMatrix *ᵥ (fun e ↦ Sym2.lift ⟨κ, hκ⟩ e.1 * ψ ((X.incidenceMatrixᵀ *ᵥ x) e))) i =
∑ j ∈ X.graph.neighborFinset i, κ i j * √(X.weight i j) * ψ (√(X.weight i j) * (x j - x i))`. -/
theorem neg_incidenceMatrix_mulVec_odd_eq_neighbor_sum [Fintype X.graph.edgeSet]
    [DecidableRel X.graph.Adj] {ψ : ℝ → ℝ} (hψ : ∀ r, ψ (-r) = -ψ r)
    {κ : V → V → ℝ} (hκ : ∀ u v, κ u v = κ v u) (x : V → ℝ) (i : V) :
    -(X.incidenceMatrix *ᵥ
        (fun e : X.graph.edgeSet ↦ Sym2.lift ⟨κ, hκ⟩ e.val * ψ ((X.incidenceMatrixᵀ *ᵥ x) e))) i =
      ∑ j ∈ X.graph.neighborFinset i,
        κ i j * Real.sqrt (X.weight i j) * ψ (Real.sqrt (X.weight i j) * (x j - x i)) := by
  change -(∑ e : X.graph.edgeSet,
      X.incidenceMatrix i e * (Sym2.lift ⟨κ, hκ⟩ e.val * ψ ((X.incidenceMatrixᵀ *ᵥ x) e))) = _
  rw [← Finset.sum_neg_distrib]
  refine X.sum_edgeSet_eq_sum_neighborFinset i _ _
    (fun e hi ↦ by rw [X.incidenceMatrix_apply_of_notMem hi, zero_mul, neg_zero]) (fun j hj ↦ ?_)
  let e : X.graph.edgeSet := ⟨s(i, j), X.graph.mem_edgeSet.mpr hj⟩
  set p := edgeEndpoints e
  have hlift : Sym2.lift ⟨κ, hκ⟩ e.val = κ i j := rfl
  rw [hlift, transpose_incidenceMatrix_mulVec_apply]
  change -(X.incidenceMatrix i e * (κ i j * ψ (Real.sqrt (X.weight p.1 p.2) * (x p.1 - x p.2)))) =
    κ i j * Real.sqrt (X.weight i j) * ψ (Real.sqrt (X.weight i j) * (x j - x i))
  rcases Sym2.eq_iff.mp (edgeEndpoints_mk e) with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
  · rw [congrArg (X.incidenceMatrix · e) hp1.symm, incidenceMatrix_apply_fst, hp1, hp2,
      show Real.sqrt (X.weight i j) * (x i - x j) = -(Real.sqrt (X.weight i j) * (x j - x i)) by
        ring, hψ]
    ring
  · rw [congrArg (X.incidenceMatrix · e) hp2.symm, incidenceMatrix_apply_snd, hp1, hp2,
      X.weight_symm j i]
    ring

/-- Uniform-gain specialization of `neg_incidenceMatrix_mulVec_odd_eq_neighbor_sum`. -/
theorem neg_incidenceMatrix_mulVec_odd_const_eq_neighbor_sum [Fintype X.graph.edgeSet]
    [DecidableRel X.graph.Adj] {ψ : ℝ → ℝ} (hψ : ∀ r, ψ (-r) = -ψ r)
    (κ : ℝ) (x : V → ℝ) (i : V) :
    -(X.incidenceMatrix *ᵥ (fun e : X.graph.edgeSet ↦ κ * ψ ((X.incidenceMatrixᵀ *ᵥ x) e))) i =
      ∑ j ∈ X.graph.neighborFinset i,
        κ * Real.sqrt (X.weight i j) * ψ (Real.sqrt (X.weight i j) * (x j - x i)) := by
  have hconst : (fun e : X.graph.edgeSet ↦
      Sym2.lift ⟨fun _ _ : V ↦ κ, fun _ _ ↦ rfl⟩ e.val * ψ ((X.incidenceMatrixᵀ *ᵥ x) e)) =
      fun e : X.graph.edgeSet ↦ κ * ψ ((X.incidenceMatrixᵀ *ᵥ x) e) :=
    funext fun e ↦ by induction e.val using Sym2.ind with | _ a b => rfl
  rw [← hconst]
  exact X.neg_incidenceMatrix_mulVec_odd_eq_neighbor_sum hψ (fun _ _ ↦ rfl) x i
end IncidenceCalculus
end WeightedGraph

/-! ### 4. Weighted Algebraic Connectivity, Spectrum, and Span-Energy Bounds -/

namespace WeightedGraph
section AlgebraicConnectivity
variable {V : Type*} [Fintype V]

/-- Weighted algebraic connectivity (weighted Fiedler value) of a finite weighted graph `X`,
defined variationally as the infimum of the Dirichlet Rayleigh quotient `x ⬝ᵥ (X.laplacian *ᵥ x)`
over unit vectors `x : V → ℝ` orthogonal to `1` (`∑ i, x i ^ 2 = 1` and `∑ i, x i = 0`). -/
noncomputable def algebraicConnectivity (X : WeightedGraph V) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, (∑ i, x i ^ 2) = 1 ∧ (∑ i, x i) = 0 ∧
    r = x ⬝ᵥ (X.laplacian *ᵥ x)}

lemma algebraicConnectivity_def (X : WeightedGraph V) :
    X.algebraicConnectivity =
      sInf {r : ℝ | ∃ x : V → ℝ, (∑ i, x i ^ 2) = 1 ∧ (∑ i, x i) = 0 ∧
        r = x ⬝ᵥ (X.laplacian *ᵥ x)} := by rfl

private lemma bddBelow_rayleighSet (X : WeightedGraph V) :
    BddBelow {r : ℝ | ∃ x : V → ℝ, (∑ i, x i ^ 2) = 1 ∧ (∑ i, x i) = 0 ∧
      r = x ⬝ᵥ (X.laplacian *ᵥ x)} :=
  ⟨0, fun _ ⟨x, _, _, hr⟩ ↦ hr ▸ X.dotProduct_laplacian_mulVec_nonneg x⟩

/-- Weighted algebraic connectivity is always nonnegative. -/
theorem algebraicConnectivity_nonneg (X : WeightedGraph V) : 0 ≤ X.algebraicConnectivity :=
  Real.sInf_nonneg fun _ ⟨x, _, _, hr⟩ ↦ hr ▸ X.dotProduct_laplacian_mulVec_nonneg x

/-- On any subsingleton vertex set, `X.algebraicConnectivity` evaluates to `0`. -/
theorem algebraicConnectivity_of_subsingleton [Subsingleton V] (X : WeightedGraph V) :
    X.algebraicConnectivity = 0 := by
  rw [algebraicConnectivity_def]
  suffices {r : ℝ | ∃ x : V → ℝ, (∑ i, x i ^ 2) = 1 ∧ (∑ i, x i) = 0 ∧
      r = x ⬝ᵥ (X.laplacian *ᵥ x)} = ∅ by rw [this, Real.sInf_empty]
  ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro x hx1 hx0 _
  by_cases hne : Nonempty V
  · obtain ⟨i₀⟩ := hne
    have huniv : Finset.univ = ({i₀} : Finset V) := by ext i; simp [Subsingleton.elim i i₀]
    rw [huniv, Finset.sum_singleton] at hx0 hx1; rw [hx0] at hx1; norm_num at hx1
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp at hx1

/-- For a connected weighted graph `X`, the kernel of `X.laplacian.toLin'` has dimension `1`. -/
theorem finrank_ker_toLin'_laplacian_eq_one [DecidableEq V] (X : WeightedGraph V)
    (hconn : X.graph.Connected) :
    Module.finrank ℝ (LinearMap.ker X.laplacian.toLin') = 1 := by
  have : Nonempty V := hconn.nonempty
  rw [X.laplacian_def]
  exact Matrix.finrank_ker_toLin'_outLaplacian_eq_one X.isNonnegWeightMatrix_weightMatrix
    (X.isStronglyConnected_weightMatrix_iff.mpr hconn.preconnected)

/-- For a connected weighted graph `X`, `0` has algebraic multiplicity `1` in the characteristic
polynomial of `X.laplacian`. -/
theorem rootMultiplicity_zero_charpoly_laplacian_eq_one [DecidableEq V] (X : WeightedGraph V)
    (hconn : X.graph.Connected) : X.laplacian.charpoly.rootMultiplicity 0 = 1 := by
  let hH := X.isHermitian_laplacian
  have hrank : X.laplacian.rank + Module.finrank ℝ (LinearMap.ker X.laplacian.toLin') =
      Fintype.card V := by
    have hr := LinearMap.finrank_range_add_finrank_ker X.laplacian.toLin'
    have hreq : X.laplacian.rank = Module.finrank ℝ (LinearMap.range X.laplacian.toLin') := by
      rw [Matrix.rank_eq_finrank_range_toLin X.laplacian (Pi.basisFun ℝ V) (Pi.basisFun ℝ V),
        Matrix.toLin_eq_toLin']
    rw [← hreq] at hr; simpa only [Module.finrank_pi] using hr
  rw [X.finrank_ker_toLin'_laplacian_eq_one hconn, hH.rank_eq_card_non_zero_eigs] at hrank
  have hcompl := Fintype.card_subtype_compl (fun i : V ↦ hH.eigenvalues i = 0)
  have hle : Fintype.card {i : V // hH.eigenvalues i = 0} ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  change Fintype.card {i : V // hH.eigenvalues i ≠ 0} = _ at hcompl
  rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues, Multiset.count_map]
  simp only [Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, eq_comm (a := (0 : ℝ))]
  rw [← Finset.filter_val, Finset.card_val, ← Fintype.card_subtype]; omega

/-- For a connected weighted graph `X`, the quadratic form `x ⬝ᵥ (X.laplacian *ᵥ x)` vanishes
if and only if `x` is constant across all vertices. -/
theorem laplacian_quad_eq_zero_iff_const (X : WeightedGraph V) (hconn : X.graph.Connected)
    (x : V → ℝ) : x ⬝ᵥ (X.laplacian *ᵥ x) = 0 ↔ ∀ i j, x i = x j := by
  classical
  rw [X.laplacian_def]
  exact Matrix.dotProduct_outLaplacian_mulVec_eq_zero_iff_forall_eq
    X.isNonnegWeightMatrix_weightMatrix X.isSymm_weightMatrix.isWeightBalanced
    (X.isStronglyConnected_weightMatrix_iff.mpr hconn.preconnected)

/-- Variational Rayleigh inequality for mean-zero vectors: for any `X : WeightedGraph V` and any
`x : V → ℝ` with `∑ i, x i = 0`, `X.algebraicConnectivity * (x ⬝ᵥ x) ≤ x ⬝ᵥ (X.laplacian *ᵥ x)`. -/
theorem algebraicConnectivity_mul_dotProduct_le (X : WeightedGraph V) {x : V → ℝ}
    (hx : ∑ i, x i = 0) :
    X.algebraicConnectivity * (x ⬝ᵥ x) ≤ x ⬝ᵥ (X.laplacian *ᵥ x) := by
  set s : ℝ := x ⬝ᵥ x
  have hs_eq : s = ∑ i, x i ^ 2 := by simp only [s, dotProduct, sq]
  have hs_nonneg : 0 ≤ s := hs_eq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_cases hs0 : s = 0
  · rw [hs0, mul_zero]; exact X.dotProduct_laplacian_mulVec_nonneg x
  · set c : ℝ := (Real.sqrt s)⁻¹
    let u : V → ℝ := c • x
    have hc2 : c ^ 2 = s⁻¹ := by rw [inv_pow, Real.sq_sqrt hs_nonneg]
    have hu1 : ∑ i, u i ^ 2 = 1 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs_eq, hc2,
        inv_mul_cancel₀ hs0]
    have hu0 : ∑ i, u i = 0 := by
      simp only [u, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]
    have hu_quad : u ⬝ᵥ (X.laplacian *ᵥ u) = s⁻¹ * (x ⬝ᵥ (X.laplacian *ᵥ x)) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, hc2]
    have hle : X.algebraicConnectivity ≤ u ⬝ᵥ (X.laplacian *ᵥ u) :=
      csInf_le (bddBelow_rayleighSet X) ⟨u, hu1, hu0, rfl⟩
    rw [hu_quad] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hs_nonneg
    rwa [mul_comm s⁻¹, mul_assoc, inv_mul_cancel₀ hs0, mul_one] at hmul

private lemma sub_avg_sum_eq_zero [Nonempty V] (x : V → ℝ) :
    ∑ i : V, (x i - (∑ j, x j) / (Fintype.card V : ℝ)) = 0 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard_pos.ne']; ring

/-- Unconditional quadratic-to-norm inequality for `X.laplacian`: for every `x : V → ℝ`,
`X.algebraicConnectivity * (x ⬝ᵥ (X.laplacian *ᵥ x)) ≤ (X.laplacian *ᵥ x) ⬝ᵥ (X.laplacian *ᵥ x)`. -/
theorem algebraicConnectivity_mul_quad_le_quad_sq (X : WeightedGraph V) (x : V → ℝ) :
    X.algebraicConnectivity * (x ⬝ᵥ (X.laplacian *ᵥ x)) ≤
      (X.laplacian *ᵥ x) ⬝ᵥ (X.laplacian *ᵥ x) := by
  by_cases hne : Nonempty V
  · let avg : ℝ := (∑ i, x i) / (Fintype.card V : ℝ)
    let x₀ : V → ℝ := fun i ↦ x i - avg
    have hy_sum : ∑ i, (X.laplacian *ᵥ x) i = 0 := by
      have h1 : (1 : V → ℝ) ⬝ᵥ (X.laplacian *ᵥ x) = 0 := by
        rw [Matrix.dotProduct_mulVec, X.vecMul_one_laplacian, zero_dotProduct]
      simpa [dotProduct] using h1
    have hdot_eq : x₀ ⬝ᵥ (X.laplacian *ᵥ x) = x ⬝ᵥ (X.laplacian *ᵥ x) := by
      simp only [dotProduct, x₀, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hy_sum,
        mul_zero, sub_zero]
    have hx₀_sum : ∑ i, x₀ i = 0 := sub_avg_sum_eq_zero x
    have hLx₀ : X.laplacian *ᵥ x₀ = X.laplacian *ᵥ x := X.laplacian_mulVec_sub_const x avg
    have hray : X.algebraicConnectivity * (x₀ ⬝ᵥ x₀) ≤ x ⬝ᵥ (X.laplacian *ᵥ x) := by
      simpa only [hLx₀, hdot_eq] using X.algebraicConnectivity_mul_dotProduct_le hx₀_sum
    have hcs : (x ⬝ᵥ (X.laplacian *ᵥ x)) ^ 2 ≤
        (x₀ ⬝ᵥ x₀) * ((X.laplacian *ᵥ x) ⬝ᵥ (X.laplacian *ᵥ x)) := by
      rw [← hdot_eq]
      simpa only [dotProduct, ← sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x₀ (X.laplacian *ᵥ x)
    have hx₀_nn : 0 ≤ x₀ ⬝ᵥ x₀ := by
      simpa only [dotProduct, ← sq] using Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hx₀_zero : x₀ ⬝ᵥ x₀ = 0
    · rw [hx₀_zero, zero_mul] at hcs
      rw [sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)), mul_zero]
      simpa only [dotProduct, ← sq] using Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · refine le_of_mul_le_mul_left ?_ (lt_of_le_of_ne hx₀_nn (Ne.symm hx₀_zero))
      calc (x₀ ⬝ᵥ x₀) * (X.algebraicConnectivity * (x ⬝ᵥ (X.laplacian *ᵥ x)))
          = (X.algebraicConnectivity * (x₀ ⬝ᵥ x₀)) * (x ⬝ᵥ (X.laplacian *ᵥ x)) := by ring
        _ ≤ (x ⬝ᵥ (X.laplacian *ᵥ x)) * (x ⬝ᵥ (X.laplacian *ᵥ x)) :=
              mul_le_mul_of_nonneg_right hray (X.dotProduct_laplacian_mulVec_nonneg x)
        _ = (x ⬝ᵥ (X.laplacian *ᵥ x)) ^ 2 := (sq _).symm
        _ ≤ (x₀ ⬝ᵥ x₀) * ((X.laplacian *ᵥ x) ⬝ᵥ (X.laplacian *ᵥ x)) := hcs
  · have : IsEmpty V := not_nonempty_iff.mp hne; simp [dotProduct]

private lemma inner_euclideanSpace_eq_dotProduct (x y : EuclideanSpace ℝ V) :
    ⟪x, y⟫_ℝ = (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp y) := by
  rw [PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_euclideanSpace_eq_sum_sq (x : EuclideanSpace ℝ V) :
    ‖x‖ ^ 2 = ∑ i : V, (WithLp.ofLp x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

private lemma exists_unit_eigenvector_algebraicConnectivity [Nontrivial V] (X : WeightedGraph V) :
    ∃ x : V → ℝ, (∑ i, x i ^ 2) = 1 ∧ (∑ i, x i) = 0 ∧
      X.laplacian *ᵥ x = X.algebraicConnectivity • x := by
  classical
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ i : V, WithLp.ofLp v i = 0 := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_euclideanSpace_eq_dotProduct,
      dotProduct]; simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin X.laplacian
  have hL_symm : L.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr X.isHermitian_laplacian
  have hL_ones : L ones = 0 := PiLp.ext fun i ↦ by simp [L, Matrix.toLpLin_apply, ones]
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_symm : LW.IsSymmetric := hL_symm.restrict_invariant hW_inv
  set m : ℕ := Module.finrank ℝ W
  have hm_pos : 0 < m := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne V
    let w₀ : EuclideanSpace ℝ V :=
      WithLp.toLp 2 (fun i : V ↦ (if i = x₀ then (1 : ℝ) else 0) - if i = x₁ then 1 else 0)
    have hw₀_mem : w₀ ∈ W := (hmem_W w₀).mpr (by simp [w₀, Finset.sum_sub_distrib])
    have hw₀_ne : (⟨w₀, hw₀_mem⟩ : W) ≠ 0 := fun h0 ↦ by
      have hx₀ := congr_fun (congrArg WithLp.ofLp (congrArg Subtype.val h0)) x₀
      simp [w₀, hne] at hx₀
    have : Nontrivial W := ⟨⟨⟨w₀, hw₀_mem⟩, 0, hw₀_ne⟩⟩; exact Module.finrank_pos
  let bW : OrthonormalBasis (Fin m) ℝ W := hLW_symm.eigenvectorBasis rfl
  let lamW : Fin m → ℝ := hLW_symm.eigenvalues rfl
  let kmin : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
  have hmin : ∀ i : Fin m, lamW kmin ≤ lamW i := fun i ↦
    hLW_symm.eigenvalues_antitone rfl (by simp only [kmin, Fin.le_def]; omega)
  let u₀ : V → ℝ := WithLp.ofLp (bW kmin : EuclideanSpace ℝ V)
  have hu₀_sq : ∑ i, u₀ i ^ 2 = 1 := by
    rw [← norm_sq_euclideanSpace_eq_sum_sq (bW kmin : EuclideanSpace ℝ V)]
    change ‖(bW kmin : W)‖ ^ 2 = 1; rw [bW.orthonormal.1 kmin, one_pow]
  have hu₀_sum : ∑ i, u₀ i = 0 := (hmem_W (bW kmin : EuclideanSpace ℝ V)).mp (bW kmin).property
  have hu₀_eig : X.laplacian *ᵥ u₀ = lamW kmin • u₀ :=
    congrArg WithLp.ofLp (congrArg Subtype.val (hLW_symm.apply_eigenvectorBasis rfl kmin))
  have hle : X.algebraicConnectivity ≤ lamW kmin := by
    have hdot_le := X.algebraicConnectivity_mul_dotProduct_le hu₀_sum
    have hu₀_dot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
    simpa only [hu₀_eig, dotProduct_smul, smul_eq_mul, hu₀_dot, mul_one] using hdot_le
  have hge : lamW kmin ≤ X.algebraicConnectivity := by
    rw [algebraicConnectivity_def]
    refine le_csInf ⟨lamW kmin, u₀, hu₀_sq, hu₀_sum, ?_⟩ ?_
    · have hu₀_dot : u₀ ⬝ᵥ u₀ = 1 := by simpa [dotProduct, sq] using hu₀_sq
      rw [hu₀_eig, dotProduct_smul, smul_eq_mul, hu₀_dot, mul_one]
    · rintro r ⟨u, hu1, hu0, rfl⟩
      let v : EuclideanSpace ℝ V := WithLp.toLp 2 u
      let w : W := ⟨v, (hmem_W v).mpr hu0⟩
      have hw_norm : ∑ i : Fin m, ⟪bW i, w⟫_ℝ ^ 2 = 1 := by
        have hparseval := bW.sum_sq_norm_inner_right w
        simp only [Real.norm_eq_abs, sq_abs] at hparseval
        rw [hparseval]; change ‖v‖ ^ 2 = 1; rwa [norm_sq_euclideanSpace_eq_sum_sq]
      have hw_quad : u ⬝ᵥ (X.laplacian *ᵥ u) = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 := by
        have hLWw : LW w = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i := by
          conv_lhs => rw [← bW.sum_repr' w]
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have heig_i : LW (bW i) = lamW i • bW i := hLW_symm.apply_eigenvectorBasis rfl i
          rw [map_smul, heig_i, smul_smul, mul_comm]
        calc u ⬝ᵥ (X.laplacian *ᵥ u)
            = ⟪v, L v⟫_ℝ := (inner_euclideanSpace_eq_dotProduct v (L v)).symm
          _ = ⟪w, ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) • bW i⟫_ℝ := congrArg (⟪w, ·⟫_ℝ) hLWw
          _ = ∑ i : Fin m, (⟪bW i, w⟫_ℝ * lamW i) * ⟪w, bW i⟫_ℝ := by
                rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ inner_smul_right _ _ _
          _ = ∑ i : Fin m, lamW i * ⟪bW i, w⟫_ℝ ^ 2 :=
                Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm w (bW i)]; ring
      rw [hw_quad, ← mul_one (lamW kmin), ← hw_norm, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hmin i) (sq_nonneg _)
  exact ⟨u₀, hu₀_sq, hu₀_sum, (le_antisymm hle hge).symm ▸ hu₀_eig⟩

/-- On at least two vertices, `X.algebraicConnectivity` is attained by a nonzero mean-zero
vector `x` (in fact a Fiedler eigenvector). -/
theorem algebraicConnectivity_attained (X : WeightedGraph V) (hcard : 2 ≤ Fintype.card V) :
    ∃ x : V → ℝ, (∑ i, x i) = 0 ∧ x ≠ 0 ∧
      (x ⬝ᵥ (X.laplacian *ᵥ x)) / (x ⬝ᵥ x) = X.algebraicConnectivity := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx1, hx0, heig⟩ := exists_unit_eigenvector_algebraicConnectivity X
  have hdot : x ⬝ᵥ x = 1 := by simpa [dotProduct, sq] using hx1
  exact ⟨x, hx0, fun h0 ↦ by simp [h0] at hx1,
    by rw [heig, dotProduct_smul, smul_eq_mul, hdot, mul_one, div_one]⟩

/-- For a connected weighted graph on at least two vertices, `0 < X.algebraicConnectivity`. -/
theorem algebraicConnectivity_pos (X : WeightedGraph V) (hconn : X.graph.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < X.algebraicConnectivity := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨x, hx0, hne, hrat⟩ := X.algebraicConnectivity_attained hcard
  have hx_dot_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    simpa [dotProduct, sq] using Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hq_pos : 0 < x ⬝ᵥ (X.laplacian *ᵥ x) := by
    refine lt_of_le_of_ne (X.dotProduct_laplacian_mulVec_nonneg x) fun h0 ↦ ?_
    have hconst := (X.laplacian_quad_eq_zero_iff_const hconn x).mp h0.symm
    obtain ⟨i₀⟩ := hconn.nonempty
    have hall : ∀ i, x i = x i₀ := fun i ↦ hconst i i₀
    have hsum : (Fintype.card V : ℝ) * x i₀ = 0 := by simpa [hall] using hx0
    exact hne (funext fun i ↦ (hall i).trans
      ((mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
  exact hrat ▸ div_pos hq_pos hx_dot_pos

/-- On at least two vertices, `X.algebraicConnectivity` belongs to the spectrum (eigenvalue range)
of `X.laplacian`. -/
theorem algebraicConnectivity_mem_range_eigenvalues [DecidableEq V] (X : WeightedGraph V)
    (hcard : 2 ≤ Fintype.card V) :
    X.algebraicConnectivity ∈ Set.range X.isHermitian_laplacian.eigenvalues := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx1, _, heig⟩ := exists_unit_eigenvector_algebraicConnectivity X
  rw [← X.isHermitian_laplacian.spectrum_real_eq_range_eigenvalues, ← Matrix.spectrum_mulVecLin]
  exact (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_genEigenspace_one.mpr (by simpa [Matrix.mulVecLin_apply] using heig),
      fun h0 ↦ by simp [h0] at hx1⟩).mem_spectrum

/-- Every nonzero eigenvalue of `X.laplacian` is at least `X.algebraicConnectivity`. -/
theorem algebraicConnectivity_le_of_eigenvalue_ne_zero [DecidableEq V] (X : WeightedGraph V)
    {i : V} (hi : X.isHermitian_laplacian.eigenvalues i ≠ 0) :
    X.algebraicConnectivity ≤ X.isHermitian_laplacian.eigenvalues i := by
  let hH := X.isHermitian_laplacian
  let u : V → ℝ := ⇑(hH.eigenvectorBasis i)
  have heig : X.laplacian *ᵥ u = hH.eigenvalues i • u := hH.mulVec_eigenvectorBasis i
  have hu_sum : ∑ v, u v = 0 := by
    have hdot : (1 : V → ℝ) ⬝ᵥ (X.laplacian *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec, X.vecMul_one_laplacian, zero_dotProduct]
    rw [heig, dotProduct_smul, smul_eq_mul] at hdot
    simpa [dotProduct] using (mul_eq_zero.mp hdot).resolve_left hi
  have hu_dot : u ⬝ᵥ u = 1 := by
    have hnorm : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [norm_sq_euclideanSpace_eq_sum_sq] at hnorm; simpa [dotProduct, sq, u] using hnorm
  simpa only [heig, dotProduct_smul, smul_eq_mul, hu_dot, mul_one] using
    X.algebraicConnectivity_mul_dotProduct_le hu_sum

/-- Spectral characterization: for a connected weighted graph on at least two vertices,
`X.algebraicConnectivity` is the least nonzero eigenvalue of `X.laplacian`. -/
theorem isLeast_nonzero_eigenvalue_algebraicConnectivity [DecidableEq V] (X : WeightedGraph V)
    (hconn : X.graph.Connected) (hcard : 2 ≤ Fintype.card V) :
    IsLeast {μ : ℝ | μ ≠ 0 ∧ μ ∈ Set.range X.isHermitian_laplacian.eigenvalues}
      X.algebraicConnectivity :=
  ⟨⟨(X.algebraicConnectivity_pos hconn hcard).ne',
    X.algebraicConnectivity_mem_range_eigenvalues hcard⟩,
    fun _ ⟨hμ_ne, _, h⟩ ↦ h ▸ X.algebraicConnectivity_le_of_eigenvalue_ne_zero (h.symm ▸ hμ_ne)⟩

/-- Lower span-energy inequality: for any `[Nonempty V]`, `X : WeightedGraph V`, and `x : V → ℝ`,
`(X.algebraicConnectivity / 2) * (max x - min x)^2 ≤ x ⬝ᵥ (X.laplacian *ᵥ x)`. -/
theorem algebraicConnectivity_mul_span_sq_le [Nonempty V] (X : WeightedGraph V) (x : V → ℝ) :
    X.algebraicConnectivity / 2 *
      (Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x) ^ 2 ≤
      x ⬝ᵥ (X.laplacian *ᵥ x) := by
  classical
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  obtain ⟨iMax, -, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  obtain ⟨iMin, -, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  by_cases heq : iMax = iMin
  · have hMm : M - m = 0 := by dsimp only [M, m]; rw [hiMax, hiMin, heq, sub_self]
    rw [hMm, zero_pow two_ne_zero, mul_zero]; exact X.dotProduct_laplacian_mulVec_nonneg x
  · let avg : ℝ := (∑ i, x i) / (Fintype.card V : ℝ)
    let y : V → ℝ := fun i ↦ x i - avg
    have hy_quad : y ⬝ᵥ (X.laplacian *ᵥ y) = x ⬝ᵥ (X.laplacian *ᵥ x) := by
      simp only [dotProduct_laplacian_mulVec_eq_dirichlet, y]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hy_pair : (M - m) ^ 2 / 2 ≤ y ⬝ᵥ y := by
      have hsum_le : ∑ i ∈ ({iMax, iMin} : Finset V), y i ^ 2 ≤ ∑ i : V, y i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
      rw [Finset.sum_pair heq] at hsum_le
      have h2 : (M - m) ^ 2 / 2 ≤ y iMax ^ 2 + y iMin ^ 2 := by
        dsimp only [y, M, m]; rw [hiMax, hiMin]; nlinarith [sq_nonneg (x iMax + x iMin - 2 * avg)]
      simpa only [dotProduct, sq] using h2.trans hsum_le
    calc X.algebraicConnectivity / 2 * (M - m) ^ 2
        = X.algebraicConnectivity * ((M - m) ^ 2 / 2) := by ring
      _ ≤ X.algebraicConnectivity * (y ⬝ᵥ y) :=
            mul_le_mul_of_nonneg_left hy_pair X.algebraicConnectivity_nonneg
      _ ≤ y ⬝ᵥ (X.laplacian *ᵥ y) :=
            X.algebraicConnectivity_mul_dotProduct_le (sub_avg_sum_eq_zero x)
      _ = x ⬝ᵥ (X.laplacian *ᵥ x) := hy_quad

/-- Upper span-energy inequality: for any `[Nonempty V]`, `X : WeightedGraph V`, and `x : V → ℝ`,
`x ⬝ᵥ (X.laplacian *ᵥ x) ≤ ((1 / 2 : ℝ) * ∑ i, ∑ j, X.weight i j) * (max x - min x)^2`. -/
theorem laplacian_quad_le_sum_weight_mul_span_sq [Nonempty V] (X : WeightedGraph V)
    (x : V → ℝ) :
    x ⬝ᵥ (X.laplacian *ᵥ x) ≤
      ((1 / 2 : ℝ) * ∑ i, ∑ j, X.weight i j) *
        (Finset.univ.sup' Finset.univ_nonempty x -
          Finset.univ.inf' Finset.univ_nonempty x) ^ 2 := by
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  rw [X.dotProduct_laplacian_mulVec_eq_dirichlet, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc ∑ i, ∑ j, X.weight i j * (x i - x j) ^ 2
      ≤ ∑ i, ∑ j, X.weight i j * (M - m) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          have hi_le : x i ≤ M := Finset.le_sup' x (Finset.mem_univ i)
          have hj_le : x j ≤ M := Finset.le_sup' x (Finset.mem_univ j)
          have hm_i : m ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
          have hm_j : m ≤ x j := Finset.inf'_le x (Finset.mem_univ j)
          refine mul_le_mul_of_nonneg_left ?_ (X.weight_nonneg i j)
          rw [sq_le_sq, abs_of_nonneg (sub_nonneg.mpr (hm_i.trans hi_le)), abs_le]
          exact ⟨by linarith, by linarith⟩
    _ = (∑ i, ∑ j, X.weight i j) * (M - m) ^ 2 := by simp_rw [← Finset.sum_mul]
end AlgebraicConnectivity

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Weighted complete graph $K_2$ on `Fin 2` with uniform positive edge weight `w > 0`. -/
def weightedK2 (w : ℝ) (hw : 0 < w) : WeightedGraph (Fin 2) where
  graph := ⊤
  weight i j := if i = j then 0 else w
  weight_symm _ _ := by simp only [eq_comm]
  weight_pos_of_adj hij := by simp [hij.ne, hw]
  weight_eq_zero_of_not_adj {i j} hij := by simp [show i = j from by_contra fun hne ↦ hij hne]

@[simp, grind =] theorem weightedK2_graph (w : ℝ) (hw : 0 < w) : (weightedK2 w hw).graph = ⊤ := by
  rfl

@[simp, grind =] theorem weightedK2_weight_apply (w : ℝ) (hw : 0 < w) (i j : Fin 2) :
    (weightedK2 w hw).weight i j = if i = j then 0 else w := by rfl

/-- `weightedK2 w hw` has connected underlying graph. -/
theorem connected_weightedK2 (w : ℝ) (hw : 0 < w) : (weightedK2 w hw).graph.Connected :=
  SimpleGraph.connected_top

/-- Exact weighted algebraic connectivity of `weightedK2 w hw`: `2 * w`. -/
theorem algebraicConnectivity_weightedK2 {w : ℝ} (hw : 0 < w) :
    (weightedK2 w hw).algebraicConnectivity = 2 * w := by
  rw [algebraicConnectivity_def]
  have hset : {r : ℝ | ∃ x : Fin 2 → ℝ, (∑ i, x i ^ 2) = 1 ∧ (∑ i, x i) = 0 ∧
      r = x ⬝ᵥ ((weightedK2 w hw).laplacian *ᵥ x)} = {2 * w} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, dotProduct_laplacian_mulVec_eq_dirichlet,
      Fin.sum_univ_two, weightedK2_weight_apply]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h01, h10, sub_self, zero_pow two_ne_zero, mul_zero, zero_add, add_zero]
    refine ⟨fun ⟨x, hx1, hx0, hr⟩ ↦ ?_, fun hr ↦ ?_⟩
    · have hx_sq : (x 0 - x 1) ^ 2 = 2 := by nlinarith
      calc r = w * (x 0 - x 1) ^ 2 := by rw [hr]; ring
        _ = 2 * w := by rw [hx_sq]; ring
    · rw [hr]; refine ⟨![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹], by simp [inv_pow]; ring, by simp, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp; linarith
  rw [hset, csInf_singleton]

/-- Sharpness witness: on `weightedK2 w hw`, both span-energy bounds hold with equality. -/
theorem weightedK2_span_energy_eq {w : ℝ} (hw : 0 < w) (x : Fin 2 → ℝ) :
    (weightedK2 w hw).algebraicConnectivity / 2 *
        (Finset.univ.sup' Finset.univ_nonempty x -
          Finset.univ.inf' Finset.univ_nonempty x) ^ 2 =
      x ⬝ᵥ ((weightedK2 w hw).laplacian *ᵥ x) ∧
    x ⬝ᵥ ((weightedK2 w hw).laplacian *ᵥ x) =
      ((1 / 2 : ℝ) * ∑ i, ∑ j, (weightedK2 w hw).weight i j) *
        (Finset.univ.sup' Finset.univ_nonempty x -
          Finset.univ.inf' Finset.univ_nonempty x) ^ 2 := by
  have halg := algebraicConnectivity_weightedK2 hw
  have hwt : ((1 / 2 : ℝ) * ∑ i, ∑ j, (weightedK2 w hw).weight i j) = w := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.sum_univ_two, weightedK2_weight_apply, ↓reduceIte, h01, h10]; ring
  have hle1 := (weightedK2 w hw).algebraicConnectivity_mul_span_sq_le x
  have hle2 := (weightedK2 w hw).laplacian_quad_le_sum_weight_mul_span_sq x
  have heq : (2 * w) / 2 = w := by ring
  rw [halg, heq] at hle1; rw [hwt] at hle2; rw [halg, hwt, heq]
  exact ⟨le_antisymm hle1 hle2, le_antisymm hle2 hle1⟩

private lemma pathGraph3_quad_eq (x : Fin 3 → ℝ) :
    x ⬝ᵥ ((ofSimpleGraph (pathGraph 3)).laplacian *ᵥ x) = (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 := by
  rw [dotProduct_laplacian_mulVec_eq_dirichlet]
  have h01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
  have h12 : (pathGraph 3).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
  have h02 : ¬ (pathGraph 3).Adj 0 2 := by rw [pathGraph_adj]; decide
  have h20 : ¬ (pathGraph 3).Adj 2 0 := by rw [pathGraph_adj]; decide
  simp only [Fin.sum_univ_three, weight_self, h01, h01.symm, h12, h12.symm, h02, h20,
    ofSimpleGraph_weight_of_adj, ofSimpleGraph_weight_of_not_adj, not_false_eq_true, zero_mul,
    add_zero, zero_add, one_mul]; ring

/-- Exact algebraic connectivity of the unweighted path graph $P_3$ on `Fin 3`: `1`. -/
theorem algebraicConnectivity_ofSimpleGraph_pathGraph_three :
    (ofSimpleGraph (pathGraph 3)).algebraicConnectivity = 1 := by
  rw [algebraicConnectivity_def]
  let u : Fin 3 → ℝ := ![(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu1 : ∑ i : Fin 3, u i ^ 2 = 1 := by
    simp only [u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, neg_sq, inv_pow, hsq]; norm_num
  have hu0 : ∑ i : Fin 3, u i = 0 := by
    simp only [u, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  have hquad : u ⬝ᵥ ((ofSimpleGraph (pathGraph 3)).laplacian *ᵥ u) = 1 := by
    rw [pathGraph3_quad_eq]
    simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, sub_zero, zero_sub, neg_sq, inv_pow, hsq]; norm_num
  refine le_antisymm (csInf_le (bddBelow_rayleighSet _) ⟨u, hu1, hu0, hquad.symm⟩)
    (le_csInf ⟨1, u, hu1, hu0, hquad.symm⟩ fun r ⟨x, hx1, hx0, hr⟩ ↦ ?_)
  rw [hr, pathGraph3_quad_eq]; simp only [Fin.sum_univ_three] at hx1 hx0
  have hid : (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 3 * x 1 ^ 2 - 2 * x 1 * (x 0 + x 1 + x 2) := by ring
  rw [hid, hx1, hx0]; linarith [sq_nonneg (x 1)]

/-- Disconnected negative witness on `Fin 2`: the edgeless graph has algebraic connectivity `0`. -/
theorem algebraicConnectivity_ofSimpleGraph_bot_fin_two :
    (ofSimpleGraph (⊥ : SimpleGraph (Fin 2))).algebraicConnectivity = 0 := by
  refine le_antisymm ?_ (algebraicConnectivity_nonneg _)
  rw [algebraicConnectivity_def]
  let u : Fin 2 → ℝ := ![(Real.sqrt 2)⁻¹, -(Real.sqrt 2)⁻¹]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu1 : ∑ i : Fin 2, u i ^ 2 = 1 := by
    simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, neg_sq, inv_pow, hsq]; norm_num
  have hu0 : ∑ i : Fin 2, u i = 0 := by
    simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hquad : u ⬝ᵥ ((ofSimpleGraph (⊥ : SimpleGraph (Fin 2))).laplacian *ᵥ u) = 0 := by
    rw [dotProduct_laplacian_mulVec_eq_dirichlet]; simp [ofSimpleGraph_weight_of_not_adj]
  exact csInf_le (bddBelow_rayleighSet _) ⟨u, hu1, hu0, hquad.symm⟩

/-- Disconnected negative witness on `Fin 2`: the edgeless graph has Laplacian nullity `2`. -/
theorem finrank_ker_toLin'_laplacian_ofSimpleGraph_bot_fin_two :
    Module.finrank ℝ
      (LinearMap.ker (ofSimpleGraph (⊥ : SimpleGraph (Fin 2))).laplacian.toLin') = 2 := by
  have hlap : (ofSimpleGraph (⊥ : SimpleGraph (Fin 2))).laplacian = 0 := by
    rw [ofSimpleGraph_laplacian, lapMatrix_bot]
  rw [hlap, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_pi, Fintype.card_fin]
end Witnesses
end WeightedGraph
end PaperLib.SimpleGraph
