/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.ElectricalNetwork.SusceptancePTDF
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Positivity

/-!
# Directed Incidence Rank, Slack-Reduced Nonsingularity, and Spanning-Tree Subgraphs

Rank and nonsingularity theory for directed multigraph incidence matrices, weighted normal
equations, slack-reduced bus susceptance Laplacians, and spanning-tree edge subsets on finite
multigraphs (`Graph V E`).

## Main declarations

- `ElectricalNetwork.toMultigraph`: underlying undirected multigraph `Graph V E` of a directed
  edge-endpoint pair `fromNode toNode : E → V`.
- `ElectricalNetwork.ker_toLin'_directedIncidenceMatrix_transpose`,
  `ElectricalNetwork.finrank_ker_toLin'_directedIncidenceMatrix_transpose`,
  `ElectricalNetwork.rank_directedIncidenceMatrix_transpose`,
  `ElectricalNetwork.rank_directedIncidenceMatrix`,
  `ElectricalNetwork.rank_diagonal_mul_directedIncidenceMatrix_transpose`: kernel and rank
  `|V| - 1` of the directed incidence matrix and nonsingular diagonal-weighted incidence matrices
  on connected multigraphs.
- `ElectricalNetwork.slackDeletedIncidence`,
  `ElectricalNetwork.ker_toLin'_slackDeletedIncidence_eq_bot`,
  `ElectricalNetwork.rank_slackDeletedIncidence`: injectivity and full column rank `|V| - 1` of the
  slack-column-deleted incidence matrix.
- `ElectricalNetwork.posDef_transpose_mul_diagonal_mul`,
  `ElectricalNetwork.isUnit_det_transpose_mul_diagonal_mul`,
  `ElectricalNetwork.posDef_slackReducedMatrix_busSusceptanceMatrix`,
  `ElectricalNetwork.isUnit_det_slackReducedMatrix_busSusceptanceMatrix`: positive definiteness and
  determinant unitness of weighted normal matrices `Mᵀ * diagonal w * M` and slack-reduced bus
  susceptance Laplacians.
- `ElectricalNetwork.connected_spanningSubgraph_of_isSpanningTree`,
  `ElectricalNetwork.ncard_eq_card_sub_one_of_isSpanningTree`,
  `ElectricalNetwork.card_eq_card_sub_one_of_isSpanningTree`,
  `ElectricalNetwork.exists_inc_of_isSpanningTree`,
  `ElectricalNetwork.card_sub_one_le_ncard_of_connected`,
  `ElectricalNetwork.isSpanningTree_iff_connected_and_ncard_eq`: connectivity, vertex incidence,
  exact edge count `|V| - 1`, and minimality of spanning trees among connected spanning subgraphs.
- Concrete witnesses on the three-bus triangle network
  (`ElectricalNetwork.triangle_incidence_witness`,
  `ElectricalNetwork.triangle_spanningTree_witness`).

## References

* Ke Sun, Iñaki Esnaola, H. Vincent Poor, *Stealth Attacks Against Moving Target Defense for
  Smart Grid*, arXiv:2411.16024 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix Module Set
open scoped Graph

namespace ElectricalNetwork

/-! ### 1. Underlying Multigraph and Directed Incidence Rank -/

section MultigraphRank

variable {V E : Type*}

/-- Underlying undirected multigraph `Graph V E` associated with directed edge endpoints
`fromNode toNode : E → V`. -/
def toMultigraph (fromNode toNode : E → V) : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ ↦ ⟨fromNode e, toNode e, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

@[simp, grind =]
theorem toMultigraph_vertexSet (fromNode toNode : E → V) :
    V(toMultigraph fromNode toNode) = Set.univ := rfl

@[simp, grind =]
theorem toMultigraph_edgeSet (fromNode toNode : E → V) :
    E(toMultigraph fromNode toNode) = Set.univ := rfl

@[simp, grind =]
theorem toMultigraph_isLink (fromNode toNode : E → V) (e : E) (u v : V) :
    (toMultigraph fromNode toNode).IsLink e u v ↔
      (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) := Iff.rfl

@[simp, grind =]
theorem toMultigraph_inc_iff (fromNode toNode : E → V) (e : E) (u : V) :
    (toMultigraph fromNode toNode).Inc e u ↔ fromNode e = u ∨ toNode e = u := by
  simp only [Graph.Inc, toMultigraph_isLink]
  constructor
  · rintro ⟨v, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ <;> simp
  · rintro (rfl | rfl)
    · exact ⟨toNode e, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨fromNode e, Or.inr ⟨rfl, rfl⟩⟩

@[simp, grind =]
theorem toMultigraph_adj_iff (fromNode toNode : E → V) (u v : V) :
    (toMultigraph fromNode toNode).Adj u v ↔
      ∃ e : E, (fromNode e = u ∧ toNode e = v) ∨ (fromNode e = v ∧ toNode e = u) := Iff.rfl

/-- Functions constant across every edge of `toMultigraph` agree on reachable vertex pairs. -/
theorem eq_of_reachable_toMultigraph {fromNode toNode : E → V} {θ : V → ℝ}
    (hθ : ∀ e : E, θ (fromNode e) = θ (toNode e)) {u v : V}
    (huv : (toMultigraph fromNode toNode).Reachable u v) : θ u = θ v := by
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp huv
  clear huv
  induction w with
  | nil => rfl
  | cons e hxy _ ih =>
    rcases (toMultigraph_isLink fromNode toNode e _ _).mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hθ e).trans (ih (by simp))
    · exact (hθ e).symm.trans (ih (by simp))

/-- On a connected multigraph `toMultigraph fromNode toNode`, any vertex function agreeing on all
edge endpoints is globally constant. -/
theorem eq_const_of_connected_toMultigraph {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) {θ : V → ℝ}
    (hθ : ∀ e : E, θ (fromNode e) = θ (toNode e)) (u v : V) : θ u = θ v :=
  eq_of_reachable_toMultigraph hθ (hconn.reachable (by simp) (by simp))

variable [Fintype V] [DecidableEq V]

/-- A vector `θ : V → ℝ` lies in the kernel of `(directedIncidenceMatrix fromNode toNode)ᵀ` iff
`θ (fromNode e) = θ (toNode e)` for every edge `e`. -/
theorem directedIncidenceMatrix_transpose_mulVec_eq_zero_iff (fromNode toNode : E → V)
    (θ : V → ℝ) :
    (directedIncidenceMatrix fromNode toNode)ᵀ *ᵥ θ = 0 ↔
      ∀ e : E, θ (fromNode e) = θ (toNode e) := by
  simp only [funext_iff, Pi.zero_apply, directedIncidenceMatrix_transpose_mulVec_apply,
    sub_eq_zero, eq_comm]

/-- On a connected multigraph, `(directedIncidenceMatrix fromNode toNode)ᵀ *ᵥ θ = 0` iff `θ` is
globally constant. -/
theorem directedIncidenceMatrix_transpose_mulVec_eq_zero_iff_const {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) (θ : V → ℝ) :
    (directedIncidenceMatrix fromNode toNode)ᵀ *ᵥ θ = 0 ↔ ∀ u v : V, θ u = θ v := by
  rw [directedIncidenceMatrix_transpose_mulVec_eq_zero_iff]
  exact ⟨eq_const_of_connected_toMultigraph hconn, fun h e ↦ h (fromNode e) (toNode e)⟩

/-- On a connected multigraph, the kernel of `(directedIncidenceMatrix fromNode toNode)ᵀ` is the
line spanned by the all-ones vector `fun _ ↦ 1`. -/
theorem ker_toLin'_directedIncidenceMatrix_transpose {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) :
    LinearMap.ker (Matrix.toLin' (directedIncidenceMatrix fromNode toNode)ᵀ) =
      Submodule.span ℝ {fun _ : V ↦ (1 : ℝ)} := by
  ext θ
  rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    directedIncidenceMatrix_transpose_mulVec_eq_zero_iff_const hconn, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨v₀, _⟩ := hconn.nonempty
    exact ⟨θ v₀, funext fun u ↦ by simpa [smul_eq_mul] using h v₀ u⟩
  · rintro ⟨c, rfl⟩ u v
    simp

/-- On a connected multigraph with at least one vertex, the nullspace of
`(directedIncidenceMatrix fromNode toNode)ᵀ` has dimension `1`. -/
theorem finrank_ker_toLin'_directedIncidenceMatrix_transpose {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (directedIncidenceMatrix fromNode toNode)ᵀ)) =
      1 := by
  rw [ker_toLin'_directedIncidenceMatrix_transpose hconn]
  obtain ⟨v₀, _⟩ := hconn.nonempty
  exact finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h v₀))

/-- On a connected multigraph, `(directedIncidenceMatrix fromNode toNode)ᵀ` has rank `|V| - 1`. -/
theorem rank_directedIncidenceMatrix_transpose [Finite E] {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) :
    (directedIncidenceMatrix fromNode toNode)ᵀ.rank = Fintype.card V - 1 := by
  have := Fintype.ofFinite E
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (directedIncidenceMatrix fromNode toNode)ᵀ)
  rw [finrank_ker_toLin'_directedIncidenceMatrix_transpose hconn, Module.finrank_pi,
    Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin] at hrk
  omega

/-- On a connected multigraph, `directedIncidenceMatrix fromNode toNode` has rank `|V| - 1`. -/
theorem rank_directedIncidenceMatrix [Finite E] {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) :
    (directedIncidenceMatrix fromNode toNode).rank = Fintype.card V - 1 := by
  rw [← Matrix.rank_transpose, rank_directedIncidenceMatrix_transpose hconn]

/-- Scaling the rows of `(directedIncidenceMatrix fromNode toNode)ᵀ` by nonzero weights `b : E → ℝ`
preserves the rank `|V| - 1` on any connected multigraph. -/
theorem rank_diagonal_mul_directedIncidenceMatrix_transpose [Fintype E] [DecidableEq E]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected)
    {b : E → ℝ} (hb : ∀ e : E, b e ≠ 0) :
    (Matrix.diagonal b * (directedIncidenceMatrix fromNode toNode)ᵀ).rank =
      Fintype.card V - 1 := by
  let Dinv : Matrix E E ℝ := Matrix.diagonal (fun e ↦ (b e)⁻¹)
  have hDinv : Dinv * Matrix.diagonal b = 1 := by
    ext e₁ e₂
    by_cases h : e₁ = e₂
    · subst h; simp [Dinv, inv_mul_cancel₀ (hb e₁)]
    · simp [Dinv, h]
  have hle₁ : (Matrix.diagonal b * (directedIncidenceMatrix fromNode toNode)ᵀ).rank ≤
      (directedIncidenceMatrix fromNode toNode)ᵀ.rank := Matrix.rank_mul_le_right _ _
  have hle₂ : (directedIncidenceMatrix fromNode toNode)ᵀ.rank ≤
      (Matrix.diagonal b * (directedIncidenceMatrix fromNode toNode)ᵀ).rank := by
    calc (directedIncidenceMatrix fromNode toNode)ᵀ.rank
        = ((Dinv * Matrix.diagonal b) * (directedIncidenceMatrix fromNode toNode)ᵀ).rank := by
          rw [hDinv, Matrix.one_mul]
      _ = (Dinv * (Matrix.diagonal b * (directedIncidenceMatrix fromNode toNode)ᵀ)).rank := by
          rw [Matrix.mul_assoc]
      _ ≤ (Matrix.diagonal b * (directedIncidenceMatrix fromNode toNode)ᵀ).rank :=
          Matrix.rank_mul_le_right _ _
  rw [le_antisymm hle₁ hle₂, rank_directedIncidenceMatrix_transpose hconn]

end MultigraphRank

/-! ### 2. Slack-Deleted Incidence and Positive Definite Normal Matrices -/

section SlackDeletedAndNormal

variable {V E m n : Type*}

/-- Slack-column-deleted transposed directed incidence matrix `B_red ∈ ℝ^{E × {v // v ≠ s}}`. -/
def slackDeletedIncidence [DecidableEq V] (fromNode toNode : E → V) (s : V) :
    Matrix E {v : V // v ≠ s} ℝ :=
  ((directedIncidenceMatrix fromNode toNode)ᵀ).submatrix id Subtype.val

theorem slackDeletedIncidence_def [DecidableEq V] (fromNode toNode : E → V) (s : V) :
    slackDeletedIncidence fromNode toNode s =
      ((directedIncidenceMatrix fromNode toNode)ᵀ).submatrix id Subtype.val := rfl

@[simp, grind =]
theorem slackDeletedIncidence_apply [DecidableEq V] (fromNode toNode : E → V) (s : V)
    (e : E) (v : {u : V // u ≠ s}) :
    slackDeletedIncidence fromNode toNode s e v =
      (if v.val = toNode e then (1 : ℝ) else 0) - (if v.val = fromNode e then 1 else 0) := by
  simp [slackDeletedIncidence_def, directedIncidenceMatrix_apply]

/-- Zero-padding `φ : {v // v ≠ s} → ℝ` by `0` at `s` identifies `slackDeletedIncidence *ᵥ φ` with
applying `(directedIncidenceMatrix fromNode toNode)ᵀ`. -/
theorem slackDeletedIncidence_mulVec_eq [Fintype V] [DecidableEq V]
    (fromNode toNode : E → V) (s : V) (φ : {v : V // v ≠ s} → ℝ) :
    slackDeletedIncidence fromNode toNode s *ᵥ φ =
      (directedIncidenceMatrix fromNode toNode)ᵀ *ᵥ
        (fun v : V ↦ if hv : v = s then 0 else φ ⟨v, hv⟩) := by
  ext e
  let f : V → ℝ := fun v ↦
    ((if v = toNode e then (1 : ℝ) else 0) - (if v = fromNode e then 1 else 0)) *
      (if hv : v = s then 0 else φ ⟨v, hv⟩)
  have hfs : f s = 0 := by simp [f]
  have hsum : ∑ v : V, f v = ∑ v : {u : V // u ≠ s}, f v.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hfs, zero_add]
    exact Finset.sum_subtype (Finset.univ.erase s) (p := (· ≠ s)) (fun x ↦ by simp) f
  have hL : (slackDeletedIncidence fromNode toNode s *ᵥ φ) e = ∑ v : {u : V // u ≠ s}, f v.val := by
    simp only [mulVec, dotProduct, slackDeletedIncidence_apply, f]
    exact Finset.sum_congr rfl fun v _ ↦ by simp [v.property]
  have hR : ((directedIncidenceMatrix fromNode toNode)ᵀ *ᵥ
      (fun v : V ↦ if hv : v = s then 0 else φ ⟨v, hv⟩)) e = ∑ v : V, f v := by
    simp [mulVec, dotProduct, transpose_apply, directedIncidenceMatrix_apply, f]
  rw [hL, hR, hsum]

/-- On a connected multigraph, `slackDeletedIncidence fromNode toNode s` has trivial kernel. -/
theorem mulVec_slackDeletedIncidence_eq_zero [Fintype V] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected)
    (s : V) {φ : {v : V // v ≠ s} → ℝ}
    (hφ : slackDeletedIncidence fromNode toNode s *ᵥ φ = 0) : φ = 0 := by
  rw [slackDeletedIncidence_mulVec_eq,
    directedIncidenceMatrix_transpose_mulVec_eq_zero_iff_const hconn] at hφ
  ext ⟨v, hv⟩
  have hvs := hφ v s
  simp only [hv, ↓reduceDIte] at hvs
  exact hvs

/-- On a connected multigraph, the linear map of `slackDeletedIncidence` has trivial kernel. -/
theorem ker_toLin'_slackDeletedIncidence_eq_bot [Fintype V] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected) (s : V) :
    LinearMap.ker (Matrix.toLin' (slackDeletedIncidence fromNode toNode s)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro φ hφ
  exact mulVec_slackDeletedIncidence_eq_zero hconn s hφ

/-- On a connected multigraph, `slackDeletedIncidence fromNode toNode s` has full column rank
`|V| - 1`. -/
theorem rank_slackDeletedIncidence [Fintype V] [Finite E] [DecidableEq V]
    {fromNode toNode : E → V} (hconn : (toMultigraph fromNode toNode).Connected) (s : V) :
    (slackDeletedIncidence fromNode toNode s).rank = Fintype.card V - 1 := by
  have := Fintype.ofFinite E
  have hrk := LinearMap.finrank_range_add_finrank_ker
    (Matrix.toLin' (slackDeletedIncidence fromNode toNode s))
  rw [ker_toLin'_slackDeletedIncidence_eq_bot hconn s, finrank_bot, add_zero, Module.finrank_pi,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Matrix.toLin'_apply', Matrix.finrank_range_mulVecLin] at hrk
  exact hrk

/-- If `M : Matrix m n ℝ` has trivial kernel (`∀ x, M *ᵥ x = 0 → x = 0`) and `w : m → ℝ` is
strictly positive, then `Mᵀ * Matrix.diagonal w * M` is symmetric positive definite. -/
theorem posDef_transpose_mul_diagonal_mul [Fintype m] [Fintype n] [DecidableEq m]
    {M : Matrix m n ℝ} (hM : ∀ x : n → ℝ, M *ᵥ x = 0 → x = 0)
    {w : m → ℝ} (hw : ∀ i : m, 0 < w i) :
    (Mᵀ * Matrix.diagonal w * M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hMx : M *ᵥ x ≠ 0 := fun h ↦ hx (hM x h)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : m, (M *ᵥ x) i₀ ≠ 0 := Function.ne_iff.mp hMx
    have hquad : star x ⬝ᵥ ((Mᵀ * Matrix.diagonal w * M) *ᵥ x) =
        ∑ i : m, w i * (M *ᵥ x) i ^ 2 := by
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hw i₀) (sq_pos_iff.mpr hi₀)⟩

/-- If `M : Matrix m n ℝ` has trivial kernel and `w : m → ℝ` is strictly positive, then
`det (Mᵀ * Matrix.diagonal w * M)` is a unit in `ℝ`. -/
theorem isUnit_det_transpose_mul_diagonal_mul [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {M : Matrix m n ℝ} (hM : ∀ x : n → ℝ, M *ᵥ x = 0 → x = 0)
    {w : m → ℝ} (hw : ∀ i : m, 0 < w i) :
    IsUnit (Mᵀ * Matrix.diagonal w * M).det :=
  isUnit_iff_ne_zero.mpr (posDef_transpose_mul_diagonal_mul hM hw).det_pos.ne'

/-- On a connected multigraph with strictly positive branch susceptances, the slack-reduced bus
susceptance matrix is symmetric positive definite. -/
theorem posDef_slackReducedMatrix_busSusceptanceMatrix [Finite V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) {b : E → ℝ} (hb : ∀ e : E, 0 < b e)
    (s : V) :
    (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s).PosDef := by
  have := Fintype.ofFinite V
  have heq : slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s =
      (slackDeletedIncidence fromNode toNode s)ᵀ * Matrix.diagonal b *
        slackDeletedIncidence fromNode toNode s := by
    ext i j
    rw [slackReducedMatrix_apply, busSusceptanceMatrix_eq_incidence_mul, Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, slackDeletedIncidence_apply,
      directedIncidenceMatrix_apply]
  rw [heq]
  exact posDef_transpose_mul_diagonal_mul (M := slackDeletedIncidence fromNode toNode s)
    (fun x hx ↦ mulVec_slackDeletedIncidence_eq_zero hconn s hx) hb

/-- On a connected multigraph with strictly positive branch susceptances, the determinant of the
slack-reduced bus susceptance matrix is a unit in `ℝ`. -/
theorem isUnit_det_slackReducedMatrix_busSusceptanceMatrix [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {fromNode toNode : E → V}
    (hconn : (toMultigraph fromNode toNode).Connected) {b : E → ℝ} (hb : ∀ e : E, 0 < b e)
    (s : V) :
    IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode b) s).det :=
  isUnit_iff_ne_zero.mpr
    (posDef_slackReducedMatrix_busSusceptanceMatrix hconn hb s).det_pos.ne'

end SlackDeletedAndNormal

/-! ### 3. Spanning-Tree Subgraphs and Minimum Cardinality -/

section SpanningTreeSubgraphs

variable {V E : Type*}

/-- Every spanning tree `G.restrict S` of `G` is connected. -/
theorem connected_spanningSubgraph_of_isSpanningTree {G : Graph V E} {S : Set E}
    (hST : (G.restrict S).IsSpanningTree G) : (G.restrict S).Connected :=
  hST.isTree.connected

/-- In a finite multigraph `G` with `V(G) = Set.univ` and `E(G) = Set.univ`, any spanning-tree
edge subset `S` has cardinality `|V| - 1`. -/
theorem ncard_eq_card_sub_one_of_isSpanningTree [Fintype V] [Finite E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) {S : Set E}
    (hST : (G.restrict S).IsSpanningTree G) :
    S.ncard = Fintype.card V - 1 := by
  have : Finite V(G.restrict S) := by rw [Graph.vertexSet_restrict, hV]; infer_instance
  have hcard := hST.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [Graph.vertexSet_restrict, hV, Set.ncard_univ, Nat.card_eq_fintype_card,
    Graph.edgeSet_restrict, hE, Set.univ_inter] at hcard
  omega

/-- Finset version of `ncard_eq_card_sub_one_of_isSpanningTree`. -/
theorem card_eq_card_sub_one_of_isSpanningTree [Fintype V] [Finite E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) {S : Finset E}
    (hST : (G.restrict (S : Set E)).IsSpanningTree G) :
    S.card = Fintype.card V - 1 := by
  rw [← Set.ncard_coe_finset]
  exact ncard_eq_card_sub_one_of_isSpanningTree hV hE hST

/-- In a connected spanning subgraph `G.restrict S` of `G` with `V(G) = Set.univ`, if `2 ≤ |V|`,
then every vertex `v : V` is incident in `G` to at least one edge `e ∈ S`. -/
theorem exists_inc_of_connected_spanningSubgraph [Fintype V] {G : Graph V E}
    (hV : V(G) = Set.univ) (hcard : 2 ≤ Fintype.card V) {S : Set E}
    (hconn : (G.restrict S).Connected) (v : V) :
    ∃ e ∈ S, G.Inc e v := by
  have hw : ∃ w : V, w ≠ v := by
    by_contra! h
    have : Subsingleton V := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    have := Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton V›
    omega
  obtain ⟨w, hwv⟩ := hw
  have hreach : (G.restrict S).Reachable v w :=
    hconn.reachable (by simp [hV]) (by simp [hV])
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hreach
  cases p with
  | nil => exact absurd rfl hwv
  | @cons _ u _ e hlink _ =>
    exact ⟨e, hlink.1, ⟨u, hlink.2⟩⟩

/-- In a spanning tree `G.restrict S` of `G` with `V(G) = Set.univ`, if `2 ≤ |V|`, then every vertex
`v : V` is incident in `G` to at least one edge `e ∈ S`. -/
theorem exists_inc_of_isSpanningTree [Fintype V] {G : Graph V E}
    (hV : V(G) = Set.univ) (hcard : 2 ≤ Fintype.card V) {S : Set E}
    (hST : (G.restrict S).IsSpanningTree G) (v : V) :
    ∃ e ∈ S, G.Inc e v :=
  exists_inc_of_connected_spanningSubgraph hV hcard hST.isTree.connected v

/-- Every connected spanning subgraph `G.restrict S` of a finite multigraph `G` with
`V(G) = Set.univ` has at least `|V| - 1` edges. -/
theorem card_sub_one_le_ncard_of_connected [Fintype V] [Finite E] {G : Graph V E}
    (hV : V(G) = Set.univ) {S : Set E} (hconn : (G.restrict S).Connected) :
    Fintype.card V - 1 ≤ S.ncard := by
  obtain ⟨T, hT⟩ := hconn.exists_isSpanningTree
  have hfinV : Finite V(T) := by
    rw [hT.vertexSet_eq, Graph.vertexSet_restrict, hV]
    infer_instance
  have hcard := hT.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [hT.vertexSet_eq, Graph.vertexSet_restrict, hV, Set.ncard_univ,
    Nat.card_eq_fintype_card] at hcard
  have hle : E(T).ncard ≤ S.ncard := by
    refine Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite S)
    exact (Graph.edgeSet_restrict G S ▸ hT.le.edgeSet_mono he).2
  omega

/-- A spanning edge subset `S` of a finite multigraph `G` with `V(G) = Set.univ` and
`E(G) = Set.univ` induces a spanning tree iff `G.restrict S` is connected and
`S.ncard = |V| - 1`. -/
theorem isSpanningTree_iff_connected_and_ncard_eq [Fintype V] [Finite E] {G : Graph V E}
    (hV : V(G) = Set.univ) (hE : E(G) = Set.univ) {S : Set E} :
    (G.restrict S).IsSpanningTree G ↔
      (G.restrict S).Connected ∧ S.ncard = Fintype.card V - 1 := by
  refine ⟨fun hST ↦ ⟨hST.isTree.connected, ncard_eq_card_sub_one_of_isSpanningTree hV hE hST⟩, ?_⟩
  rintro ⟨hconn, hcard⟩
  have : Finite V(G.restrict S) := by rw [Graph.vertexSet_restrict, hV]; infer_instance
  have : Finite E(G.restrict S) := Set.toFinite _
  obtain ⟨v, _⟩ := hconn.nonempty
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  refine (Graph.isSpanningTree_def _ _).mpr ⟨G.restrict_isSpanningSubgraph S,
    Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr ⟨hconn, ?_⟩⟩
  rw [Graph.vertexSet_restrict, hV, Set.ncard_univ, Nat.card_eq_fintype_card,
    Graph.edgeSet_restrict, hE, Set.univ_inter]
  omega

end SpanningTreeSubgraphs

/-! ### 4. Concrete Witnesses on the Three-Bus Triangle Multigraph -/

section Witnesses

private lemma connected_of_reachable_base {V E : Type*} (G : Graph V E) (x₀ : V)
    (hx₀ : x₀ ∈ V(G)) (h : ∀ y ∈ V(G), G.Reachable x₀ y) : G.Connected :=
  Graph.connected_iff_forall_reachable.mpr ⟨⟨x₀, hx₀⟩, fun x y hx hy ↦ (h x hx).symm.trans (h y hy)⟩

/-- On the three-bus directed triangle (`0 → 1 → 2 → 0`), the underlying multigraph is connected,
the directed incidence matrix has rank `2 = 3 - 1`, and the slack-reduced unit-susceptance Laplacian
at bus `0` has determinant `3` (a unit). -/
theorem triangle_incidence_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]
    let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    (toMultigraph fromNode toNode).Connected ∧
      (directedIncidenceMatrix fromNode toNode).rank = 2 ∧
      IsUnit (slackReducedMatrix (busSusceptanceMatrix fromNode toNode (fun _ ↦ 1)) 0).det := by
  intro fromNode toNode
  have hconn : (toMultigraph fromNode toNode).Connected := by
    refine connected_of_reachable_base (toMultigraph fromNode toNode) (0 : Fin 3) (by simp)
      fun y _ ↦ ?_
    fin_cases y
    · exact Graph.Reachable.refl (by simp)
    · exact Graph.IsLink.reachable (x := (0 : Fin 3)) (y := (1 : Fin 3)) (e := (0 : Fin 3))
        (by simp [fromNode, toNode])
    · exact Graph.IsLink.reachable (x := (0 : Fin 3)) (y := (2 : Fin 3)) (e := (2 : Fin 3))
        (by simp [fromNode, toNode])
  refine ⟨hconn, ?_, ?_⟩
  · simpa using rank_directedIncidenceMatrix hconn
  · exact isUnit_det_slackReducedMatrix_busSusceptanceMatrix hconn (fun _ ↦ zero_lt_one) 0

/-- On the three-bus triangle multigraph, the two-edge path `{0, 1}` induces a spanning tree of
cardinality `2`, whereas the single-edge subset `{0}` is not a spanning tree (leaving vertex `2`
isolated). -/
theorem triangle_spanningTree_witness :
    let fromNode : Fin 3 → Fin 3 := ![0, 1, 2]
    let toNode : Fin 3 → Fin 3 := ![1, 2, 0]
    let G := toMultigraph fromNode toNode
    (G.restrict ({0, 1} : Set (Fin 3))).IsSpanningTree G ∧
      ({0, 1} : Finset (Fin 3)).card = 2 ∧
      ¬ (G.restrict ({0} : Set (Fin 3))).IsSpanningTree G := by
  intro fromNode toNode G
  have hconn01 : (G.restrict ({0, 1} : Set (Fin 3))).Connected := by
    refine connected_of_reachable_base (G.restrict ({0, 1} : Set (Fin 3))) (0 : Fin 3)
      (by simp [G]) fun y _ ↦ ?_
    fin_cases y
    · exact Graph.Reachable.refl (by simp [G])
    · exact Graph.IsLink.reachable (x := (0 : Fin 3)) (y := (1 : Fin 3)) (e := (0 : Fin 3))
        (by simp [G, fromNode, toNode])
    · exact (Graph.IsLink.reachable (x := (0 : Fin 3)) (y := (1 : Fin 3)) (e := (0 : Fin 3))
          (by simp [G, fromNode, toNode])).trans
        (Graph.IsLink.reachable (x := (1 : Fin 3)) (y := (2 : Fin 3)) (e := (1 : Fin 3))
          (by simp [G, fromNode, toNode]))
  have hcard01 : ({0, 1} : Set (Fin 3)).ncard = Fintype.card (Fin 3) - 1 := by
    rw [Set.ncard_pair (by decide)]
    decide
  have hST01 : (G.restrict ({0, 1} : Set (Fin 3))).IsSpanningTree G :=
    (isSpanningTree_iff_connected_and_ncard_eq rfl rfl).mpr ⟨hconn01, hcard01⟩
  have hnot0 : ¬ (G.restrict ({0} : Set (Fin 3))).IsSpanningTree G := by
    intro hST
    obtain ⟨e, he, hinc⟩ := exists_inc_of_isSpanningTree (G := G) rfl (by decide) hST (2 : Fin 3)
    rw [Set.mem_singleton_iff] at he
    subst he
    simp [G, fromNode, toNode] at hinc
  exact ⟨hST01, by decide, hnot0⟩

end Witnesses

end ElectricalNetwork
