/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations

/-!
# Single-Vertex Eigenvector Edge Transfer and Subgraph Spectral Monotonicity

This module develops general subgraph spectral-radius monotonicity and rigidity together with
Cvetković–Rowlinson–Simić's single-vertex eigenvector edge-transfer theorem for finite simple
graphs on `SimpleGraph V` and `SimpleGraph.adjSpectralRadius`:

1. **Single-vertex edge transfer (`SimpleGraph.transferEdges`)**: deletes incident edges `{v, u}`
   for `u ∈ U` and adds incident edges `{v, w}` for `w ∈ W \ {v}`, with its full adjacency,
   decidability, and neighborhood API.
2. **General `Subgraph` spectral monotonicity and equality (Brouwer–Haemers Theorem 2.2.1)**:
   `SimpleGraph.Subgraph.adjSpectralRadius_coe_le` establishes `H.coe.adjSpectralRadius ≤
   G.adjSpectralRadius` for any subgraph `H : G.Subgraph`, while
   `SimpleGraph.Connected.adjSpectralRadius_coe_eq_iff` and
   `SimpleGraph.Connected.adjSpectralRadius_coe_lt_iff_ne_top` characterize equality `H = ⊤` for
   nonempty subgraphs of connected graphs (complementing
   `Connected.adjSpectralRadius_coe_lt_of_ne_top`).
3. **Quadratic perturbation & Cvetković–Rowlinson–Simić Theorem 8.1.3**: exact quadratic-form
   identity `SimpleGraph.dotProduct_adjMatrix_transferEdges_sub_mulVec_self` over `Finset V` sets
   `U, W`, and strict spectral-radius increase `SimpleGraph.adjSpectralRadius_lt_transferEdges`
   (together with its connected nonnegative-eigenvector form
   `SimpleGraph.Connected.adjSpectralRadius_lt_transferEdges`) whenever `v ∉ W`, no vertex of `W`
   is `G`-adjacent to `v`, `W.Nonempty`, and `∑ u ∈ U, x u ≤ ∑ w ∈ W, x w`.
4. **Concrete `[Nontrivial]` and sharpness witnesses**: exact golden-ratio spectral radius of
   `pathGraph 4`, strict increase under transferring `{0, 1}` to `{0, 2}` on `pathGraph 4` (even
   with `∑_{u ∈ U} x u = ∑_{w ∈ W} x w`), and sharpness counterexamples on `K₂` showing that
   `W.Nonempty`, `v ∉ W`, and `∀ w ∈ W, ¬ G.Adj v w` cannot be dropped.

## Main declarations

- **Edge transfer (`SimpleGraph`)**: `SimpleGraph.transferEdges`,
  `SimpleGraph.transferEdges_def`, `SimpleGraph.transferEdges_adj`,
  `SimpleGraph.instDecidableRelTransferEdgesAdj`, `SimpleGraph.transferEdges_empty`,
  `SimpleGraph.transferEdges_adj_of_ne`, `SimpleGraph.transferEdges_neighborSet_self`,
  `SimpleGraph.transferEdges_neighborSet_of_mem_W`,
  `SimpleGraph.transferEdges_neighborSet_of_mem_U`.
- **Subgraph monotonicity & equality (`SimpleGraph`)**:
  `SimpleGraph.Subgraph.adjSpectralRadius_coe_le`,
  `SimpleGraph.Connected.adjSpectralRadius_coe_eq_iff`,
  `SimpleGraph.Connected.adjSpectralRadius_coe_lt_iff_ne_top`.
- **Quadratic perturbation & eigenvector transfer (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_adjMatrix_transferEdges_sub_mulVec_self`,
  `SimpleGraph.dotProduct_adjMatrix_transferEdges_sub_mulVec_self_of_adj`,
  `SimpleGraph.adjSpectralRadius_lt_transferEdges`,
  `SimpleGraph.Connected.adjSpectralRadius_lt_transferEdges`.
- **Witnesses (`SimpleGraph`)**:
  `SimpleGraph.adjSpectralRadius_pathGraph_four`,
  `SimpleGraph.adjSpectralRadius_pathGraph_four_lt_transferEdges`,
  `SimpleGraph.not_adjSpectralRadius_lt_transferEdges_top_fin_two_empty`,
  `SimpleGraph.not_adjSpectralRadius_lt_transferEdges_top_fin_two_self`,
  `SimpleGraph.not_adjSpectralRadius_lt_transferEdges_top_fin_two_adj`.

## References

* Xinying Tang, Wenqian Zhang, *Spectral radius and maximum matching covered graphs with bounded
  matching number*, arXiv:2606.06157 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Single-Vertex Edge Transfer (`transferEdges`) -/

section TransferEdges

variable {V : Type*}

/-- Single-vertex edge transfer `G.transferEdges v U W` on `G : SimpleGraph V`: deletes all
edges `{v, u}` with `u ∈ U` and adds all edges `{v, w}` with `w ∈ W \ {v}`. -/
@[expose] def transferEdges (G : SimpleGraph V) (v : V) (U W : Set V) : SimpleGraph V where
  Adj x y :=
    (G.Adj x y ∧ ¬ ((x = v ∧ y ∈ U) ∨ (y = v ∧ x ∈ U))) ∨
      (x = v ∧ y ∈ W ∧ y ≠ v) ∨ (y = v ∧ x ∈ W ∧ x ≠ v)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hndel⟩ | hadd | hadd
    · exact Or.inl ⟨hadj.symm, fun h ↦ hndel h.symm⟩
    · exact Or.inr (Or.inr hadd)
    · exact Or.inr (Or.inl hadd)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | ⟨hx, _, hne⟩ | ⟨hx, _, hne⟩
    · exact G.loopless.irrefl x hadj
    · exact hne hx
    · exact hne hx⟩

/-- Definitional unfolding of `SimpleGraph.transferEdges` adjacency. -/
theorem transferEdges_def (G : SimpleGraph V) (v : V) (U W : Set V) :
    (G.transferEdges v U W).Adj = fun x y ↦
      (G.Adj x y ∧ ¬ ((x = v ∧ y ∈ U) ∨ (y = v ∧ x ∈ U))) ∨
        (x = v ∧ y ∈ W ∧ y ≠ v) ∨ (y = v ∧ x ∈ W ∧ x ≠ v) :=
  rfl

/-- Characterization of adjacency in `G.transferEdges v U W`. -/
@[simp, grind =]
theorem transferEdges_adj (G : SimpleGraph V) (v : V) (U W : Set V) (x y : V) :
    (G.transferEdges v U W).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = v ∧ y ∈ U) ∨ (y = v ∧ x ∈ U))) ∨
        (x = v ∧ y ∈ W ∧ y ≠ v) ∨ (y = v ∧ x ∈ W ∧ x ≠ v) :=
  Iff.rfl

/-- Decidability of adjacency in `G.transferEdges v U W`. -/
instance instDecidableRelTransferEdgesAdj (G : SimpleGraph V) (v : V) (U W : Set V)
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ U)] [DecidablePred (· ∈ W)] :
    DecidableRel (G.transferEdges v U W).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((G.Adj x y ∧ ¬ ((x = v ∧ y ∈ U) ∨ (y = v ∧ x ∈ U))) ∨
      (x = v ∧ y ∈ W ∧ y ≠ v) ∨ (y = v ∧ x ∈ W ∧ x ≠ v)))

/-- Transferring empty edge sets leaves the graph unchanged. -/
@[simp]
theorem transferEdges_empty (G : SimpleGraph V) (v : V) :
    G.transferEdges v ∅ ∅ = G := by
  ext x y; simp

/-- Adjacency between vertices distinct from `v` is unaffected by `G.transferEdges v U W`. -/
theorem transferEdges_adj_of_ne (G : SimpleGraph V) {v : V} (U W : Set V) {x y : V}
    (hx : x ≠ v) (hy : y ≠ v) :
    (G.transferEdges v U W).Adj x y ↔ G.Adj x y := by
  simp [transferEdges_adj, hx, hy]

/-- Neighborhood of the pivot vertex `v` after edge transfer: `(N_G(v) \ U) ∪ (W \ {v})`. -/
theorem transferEdges_neighborSet_self (G : SimpleGraph V) (v : V) (U W : Set V) :
    (G.transferEdges v U W).neighborSet v = (G.neighborSet v \ U) ∪ (W \ {v}) := by
  ext w
  simp only [mem_neighborSet, transferEdges_adj, Set.mem_union, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (⟨hvw, hndel⟩ | ⟨_, hwW, hwv⟩ | ⟨rfl, _, hvv⟩)
    · exact Or.inl ⟨hvw, fun hwU ↦ hndel (Or.inl ⟨trivial, hwU⟩)⟩
    · exact Or.inr ⟨hwW, hwv⟩
    · exact absurd rfl hvv
  · rintro (⟨hvw, hwU⟩ | ⟨hwW, hwv⟩)
    · refine Or.inl ⟨hvw, ?_⟩
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact hwU h
      · exact G.ne_of_adj hvw h.symm
    · exact Or.inr (Or.inl ⟨trivial, hwW, hwv⟩)

/-- Neighborhood of any `w ∈ W` (with `v ∉ W`) after edge transfer: `insert v (N_G(w))`. -/
theorem transferEdges_neighborSet_of_mem_W (G : SimpleGraph V) {v : V} (U : Set V) {W : Set V}
    (hvW : v ∉ W) {w : V} (hw : w ∈ W) :
    (G.transferEdges v U W).neighborSet w = insert v (G.neighborSet w) := by
  have hwv : w ≠ v := fun h ↦ hvW (h ▸ hw)
  ext x
  by_cases hxv : x = v
  · subst hxv
    simp [mem_neighborSet, hw, hwv]
  · simp [mem_neighborSet, hwv, hxv]

/-- Neighborhood of any `u ∈ U` (with `u ≠ v` and `u ∉ W`) after edge transfer: `N_G(u) \ {v}`. -/
theorem transferEdges_neighborSet_of_mem_U (G : SimpleGraph V) {v : V} {U W : Set V} {u : V}
    (huv : u ≠ v) (huU : u ∈ U) (huW : u ∉ W) :
    (G.transferEdges v U W).neighborSet u = G.neighborSet u \ {v} := by
  ext x
  by_cases hxv : x = v
  · subst hxv
    simp [mem_neighborSet, huU, huW, huv]
  · simp [mem_neighborSet, huv, hxv]

end TransferEdges

/-! ### 2. Subgraph Spectral Radius Monotonicity and Equality (Brouwer–Haemers Theorem 2.2.1) -/

section SubgraphSpectralRadius

/-- **Brouwer–Haemers Theorem 2.2.1 (subgraph monotonicity)**: for any subgraph `H : G.Subgraph`
of a finite simple graph `G`, `H.coe.adjSpectralRadius ≤ G.adjSpectralRadius`. -/
theorem Subgraph.adjSpectralRadius_coe_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : G.Subgraph) [Fintype H.verts] [DecidableRel H.coe.Adj] :
    H.coe.adjSpectralRadius ≤ G.adjSpectralRadius :=
  H.hom.adjSpectralRadius_le_of_injective Subgraph.hom_injective

/-- **Brouwer–Haemers Theorem 2.2.1 (connected subgraph equality)**: for a connected finite simple
graph `G` and a subgraph `H : G.Subgraph` with `H.verts.Nonempty`,
`H.coe.adjSpectralRadius = G.adjSpectralRadius ↔ H = ⊤`. -/
theorem Connected.adjSpectralRadius_coe_eq_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : G.Subgraph} [Fintype H.verts]
    [DecidableRel H.coe.Adj] (hH : H.verts.Nonempty) :
    H.coe.adjSpectralRadius = G.adjSpectralRadius ↔ H = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne
    have : Nonempty H.verts := hH.to_subtype
    exact heq.not_lt (hG.adjSpectralRadius_coe_lt_of_ne_top hne)
  · have : Nonempty H.verts := hH.to_subtype
    refine (hG.adjSpectralRadius_eq_iff_bijective_and_adj_iff H.hom
      Subgraph.hom_injective).mpr ⟨⟨Subgraph.hom_injective, fun x ↦ ?_⟩, fun u v ↦ ?_⟩
    · have hx : x ∈ H.verts := by rw [htop]; exact Set.mem_univ x
      exact ⟨⟨x, hx⟩, rfl⟩
    · constructor
      · intro huv
        exact H.adj_sub huv
      · intro huv
        exact (congrFun (congrFun (congrArg Subgraph.Adj htop) u.val) v.val).mpr huv

/-- **Brouwer–Haemers Theorem 2.2.1 (strict subgraph inequality equivalence)**: for a connected
finite simple graph `G` and a subgraph `H : G.Subgraph` with `H.verts.Nonempty`,
`H.coe.adjSpectralRadius < G.adjSpectralRadius ↔ H ≠ ⊤`. -/
theorem Connected.adjSpectralRadius_coe_lt_iff_ne_top {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : G.Subgraph} [Fintype H.verts]
    [DecidableRel H.coe.Adj] (hH : H.verts.Nonempty) :
    H.coe.adjSpectralRadius < G.adjSpectralRadius ↔ H ≠ ⊤ := by
  rw [ne_eq, ← hG.adjSpectralRadius_coe_eq_iff hH]
  exact ⟨ne_of_lt, fun hne ↦ H.adjSpectralRadius_coe_le.lt_of_ne hne⟩

end SubgraphSpectralRadius

/-! ### 3. Quadratic Form Perturbation and Single-Vertex Eigenvector Transfer -/

section EigenvectorTransfer

variable {V : Type*}

private lemma sym2_mk_injOn_of_ne {p : V} {s : Set V} (hs : ∀ a ∈ s, a ≠ p) :
    Set.InjOn (fun w ↦ s(p, w)) s := fun a ha b _ hab ↦ by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
  rcases hab with ⟨_, rfl⟩ | ⟨_, h⟩
  · rfl
  · exact absurd h (hs a ha)

private lemma transferEdges_edgeFinset_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (U W : Finset V) [DecidableRel G.Adj]
    [DecidableRel (G.transferEdges v (U : Set V) (W : Set V)).Adj] :
    (G.transferEdges v (U : Set V) (W : Set V)).edgeFinset \ G.edgeFinset =
      (W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w)).image (fun w ↦ s(v, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, transferEdges_adj, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨htr, hnab⟩
      rcases htr with ⟨hab, _⟩ | ⟨rfl, hbW, hbv⟩ | ⟨rfl, haW, hav⟩
      · exact absurd hab hnab
      · exact ⟨b, ⟨hbW, hbv, hnab⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, ⟨haW, hav, fun h ↦ hnab h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨hwW, hwv, hnw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨Or.inr (Or.inl ⟨rfl, hwW, hwv⟩), hnw⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, hwW, hwv⟩), fun h ↦ hnw h.symm⟩

private lemma edgeFinset_sdiff_transferEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (U W : Finset V) [DecidableRel G.Adj]
    [DecidableRel (G.transferEdges v (U : Set V) (W : Set V)).Adj] :
    G.edgeFinset \ (G.transferEdges v (U : Set V) (W : Set V)).edgeFinset =
      (U.filter (fun u ↦ G.Adj v u ∧ u ∉ W)).image (fun u ↦ s(v, u)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, transferEdges_adj, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨hab, hntr⟩
      push Not at hntr
      rcases hntr with ⟨h1, h2, h3⟩
      rcases h1 hab with ⟨rfl, hbU⟩ | ⟨rfl, haU⟩
      · refine ⟨b, ⟨hbU, hab, fun hbW ↦ ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
        exact (G.ne_of_adj hab).symm (h2 rfl hbW)
      · refine ⟨a, ⟨haU, hab.symm, fun haW ↦ ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
        exact G.ne_of_adj hab (h3 rfl haW)
    · rintro ⟨u, ⟨huU, hvu, huW⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨hvu, ?_⟩
        rintro (⟨_, hndel⟩ | ⟨_, hW, _⟩ | ⟨huv, _, _⟩)
        · exact hndel (Or.inl ⟨rfl, huU⟩)
        · exact huW hW
        · exact G.ne_of_adj hvu huv.symm
      · refine ⟨hvu.symm, ?_⟩
        rintro (⟨_, hndel⟩ | ⟨huv, _, _⟩ | ⟨_, hW, _⟩)
        · exact hndel (Or.inr ⟨rfl, huU⟩)
        · exact G.ne_of_adj hvu huv.symm
        · exact huW hW

/-- Exact quadratic-form perturbation formula for single-vertex edge transfer
`G.transferEdges v (U : Set V) (W : Set V)` over `Finset V` vertex sets `U, W`. -/
theorem dotProduct_adjMatrix_transferEdges_sub_mulVec_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) (U W : Finset V) [DecidableRel G.Adj]
    [DecidableRel (G.transferEdges v (U : Set V) (W : Set V)).Adj] (x : V → ℝ) :
    x ⬝ᵥ (((G.transferEdges v (U : Set V) (W : Set V)).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * x v *
        ((∑ w ∈ W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w), x w) -
          ∑ u ∈ U.filter (fun u ↦ G.Adj v u ∧ u ∉ W), x u) := by
  rw [dotProduct_adjMatrix_sub_mulVec_self_eq_two_mul_sum_sdiff_edgeFinset,
    transferEdges_edgeFinset_sdiff, edgeFinset_sdiff_transferEdges]
  have hinjW : Set.InjOn (fun w ↦ s(v, w))
      ((W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w) : Finset V) : Set V) :=
    sym2_mk_injOn_of_ne fun _ hw ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2.1
  have hinjU : Set.InjOn (fun u ↦ s(v, u))
      ((U.filter (fun u ↦ G.Adj v u ∧ u ∉ W) : Finset V) : Set V) :=
    sym2_mk_injOn_of_ne fun _ hu ↦
      (G.ne_of_adj (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.1).symm
  rw [Finset.sum_image hinjW, Finset.sum_image hinjU]
  simp only [Sym2.lift_mk, ← Finset.mul_sum]
  ring

/-- Simplified quadratic-form perturbation formula when `v ∉ W`, no vertex of `W` is adjacent
to `v` in `G`, and every vertex of `U` is adjacent to `v` in `G`. -/
theorem dotProduct_adjMatrix_transferEdges_sub_mulVec_self_of_adj [Fintype V]
    (G : SimpleGraph V) {v : V} {U W : Finset V} [DecidableRel G.Adj]
    [DecidableRel (G.transferEdges v (U : Set V) (W : Set V)).Adj]
    (hvW : v ∉ W) (hno : ∀ w ∈ W, ¬ G.Adj v w) (hU : ∀ u ∈ U, G.Adj v u) (x : V → ℝ) :
    x ⬝ᵥ (((G.transferEdges v (U : Set V) (W : Set V)).adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * x v * (∑ w ∈ W, x w - ∑ u ∈ U, x u) := by
  classical
  have hWfilt : W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w) = W := by
    ext w
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hw
    exact ⟨fun h ↦ hvW (h ▸ hw), hno w hw⟩
  have hUfilt : U.filter (fun u ↦ G.Adj v u ∧ u ∉ W) = U := by
    ext u
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hu
    have hadj := hU u hu
    exact ⟨hadj, fun huW ↦ hno u huW hadj⟩
  rw [dotProduct_adjMatrix_transferEdges_sub_mulVec_self, hWfilt, hUfilt]

/-- **Cvetković–Rowlinson–Simić Theorem 8.1.3 (positive-eigenvector form)**: if `x` is a strictly
positive eigenvector of `G.adjMatrix ℝ` for `G.adjSpectralRadius`, `v ∉ W`, no vertex of `W` is
`G`-adjacent to `v`, `W.Nonempty`, and `∑ u ∈ U, x u ≤ ∑ w ∈ W, x w`, then transferring edges at
`v` from `U` to `W` strictly increases the adjacency spectral radius. -/
theorem adjSpectralRadius_lt_transferEdges [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {U W : Finset V} [DecidableRel (G.transferEdges v (U : Set V) (W : Set V)).Adj]
    {x : V → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hvW : v ∉ W) (hno : ∀ w ∈ W, ¬ G.Adj v w) (hW : W.Nonempty)
    (hsum : ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w) :
    G.adjSpectralRadius < (G.transferEdges v (U : Set V) (W : Set V)).adjSpectralRadius := by
  classical
  let H := G.transferEdges v (U : Set V) (W : Set V)
  obtain ⟨w₀, hw₀⟩ := hW
  have : Nonempty V := ⟨w₀⟩
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨w₀, (hx_pos w₀).ne'⟩
  have hWfilt : W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w) = W := by
    ext w
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hw
    exact ⟨fun h ↦ hvW (h ▸ hw), hno w hw⟩
  let U' : Finset V := U.filter (fun u ↦ G.Adj v u ∧ u ∉ W)
  have hU'_sub : U' ⊆ U := Finset.filter_subset _ _
  have hU'_le : ∑ u ∈ U', x u ≤ ∑ u ∈ U, x u :=
    Finset.sum_le_sum_of_subset_of_nonneg hU'_sub fun u _ _ ↦ (hx_pos u).le
  have hle_sum : ∑ u ∈ U', x u ≤ ∑ w ∈ W, x w := hU'_le.trans hsum
  have hquad : x ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) =
      2 * x v * (∑ w ∈ W, x w - ∑ u ∈ U', x u) := by
    rw [dotProduct_adjMatrix_transferEdges_sub_mulVec_self, hWfilt]
  rcases hle_sum.lt_or_eq with hlt | heq
  · exact adjSpectralRadius_lt_of_quad_sub_pos hx_ne hx_eig
      (hquad ▸ mul_pos (mul_pos two_pos (hx_pos v)) (sub_pos.mpr hlt))
  · have hdiff0 : x ⬝ᵥ ((H.adjMatrix ℝ - G.adjMatrix ℝ) *ᵥ x) = 0 := by
      rw [hquad, heq, sub_self, mul_zero]
    have hHquad : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (x ⬝ᵥ x) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hx_eig, dotProduct_smul, smul_eq_mul] at hdiff0
      linarith
    refine lt_of_le_of_ne (H.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne hHquad.ge)
      fun hρeq ↦ ?_
    have hH_att : x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x) =
        (H.isSymm_adjMatrix (α := ℝ)).maxEigenvalue * (x ⬝ᵥ x) := by
      rw [← H.adjSpectralRadius_eq_maxEigenvalue, ← hρeq, hHquad]
    have hHeig : H.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x := by
      rw [hρeq, H.adjSpectralRadius_eq_maxEigenvalue]
      exact (H.isSymm_adjMatrix (α := ℝ)).mulVec_eq_maxEigenvalue_smul_of_dotProduct hH_att
    have hrow_eq : (H.adjMatrix ℝ *ᵥ x) w₀ = (G.adjMatrix ℝ *ᵥ x) w₀ := by rw [hHeig, hx_eig]
    rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply] at hrow_eq
    have hnbr_w₀ : H.neighborFinset w₀ = insert v (G.neighborFinset w₀) := by
      ext y
      simpa [H, mem_neighborFinset] using
        Set.ext_iff.mp (G.transferEdges_neighborSet_of_mem_W (U : Set V) hvW hw₀) y
    have hv_notMem : v ∉ G.neighborFinset w₀ := by
      rw [mem_neighborFinset]
      exact fun hw₀v ↦ hno w₀ hw₀ hw₀v.symm
    rw [hnbr_w₀, Finset.sum_insert hv_notMem] at hrow_eq
    linarith [hx_pos v]

/-- **Cvetković–Rowlinson–Simić Theorem 8.1.3 (connected nonnegative-eigenvector form)**:
if `G` is connected, `x` is a nonzero nonnegative eigenvector of `G.adjMatrix ℝ` for
`G.adjSpectralRadius`, `v ∉ W`, no vertex of `W` is `G`-adjacent to `v`, `W.Nonempty`, and
`∑ u ∈ U, x u ≤ ∑ w ∈ W, x w`, then
`G.adjSpectralRadius < (G.transferEdges v (U : Set V) (W : Set V)).adjSpectralRadius`. -/
theorem Connected.adjSpectralRadius_lt_transferEdges [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {v : V} {U W : Finset V}
    [DecidableRel (G.transferEdges v (U : Set V) (W : Set V)).Adj] {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    (hvW : v ∉ W) (hno : ∀ w ∈ W, ¬ G.Adj v w) (hW : W.Nonempty)
    (hsum : ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w) :
    G.adjSpectralRadius < (G.transferEdges v (U : Set V) (W : Set V)).adjSpectralRadius :=
  SimpleGraph.adjSpectralRadius_lt_transferEdges
    (hG.pos_of_adjMatrix_mulVec_eq_smul hx_nn hx_ne hx_eig) hx_eig hvW hno hW hsum

end EigenvectorTransfer

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Exact adjacency spectral radius of the `4`-vertex path graph `pathGraph 4`: `(1 + √5) / 2`. -/
theorem adjSpectralRadius_pathGraph_four :
    (pathGraph 4).adjSpectralRadius = (1 + √5) / 2 := by
  let φ : ℝ := (1 + √5) / 2
  let x : Fin 4 → ℝ := ![1, φ, φ, 1]
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
    fin_cases i <;> dsimp [x, φ] <;> positivity
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    norm_num [x] at this
  have hφ2 : 1 + φ = φ * φ := by
    have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [φ]
    nlinarith [h5]
  have heig : (pathGraph 4).adjMatrix ℝ *ᵥ x = φ • x := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj, x, φ]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, x]
      norm_num
      exact hφ2
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, x]
      norm_num
      linarith [hφ2]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj, x, φ]
  exact ((connected_pathGraph_add_one 3).eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul
    hx_nn hx_ne heig).symm

/-- Positive eigenvector-transfer witness on `pathGraph 4`: transferring the edge `{0, 1}` at
pivot `v = 0` from `U = {1}` to `W = {2}` (forming the star `K_{1, 3}` centered at `2` with
equal eigenvector-weight sum `x 1 = x 2`) strictly increases the adjacency spectral radius. -/
theorem adjSpectralRadius_pathGraph_four_lt_transferEdges
    [DecidableRel ((pathGraph 4).transferEdges 0 ({1} : Set (Fin 4)) ({2} : Set (Fin 4))).Adj] :
    (pathGraph 4).adjSpectralRadius <
      ((pathGraph 4).transferEdges 0
        ({1} : Set (Fin 4)) ({2} : Set (Fin 4))).adjSpectralRadius := by
  let φ : ℝ := (1 + √5) / 2
  let x : Fin 4 → ℝ := ![1, φ, φ, 1]
  have hx_nn : ∀ i, 0 ≤ x i := fun i ↦ by
    fin_cases i <;> dsimp [x, φ] <;> positivity
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0
    norm_num [x] at this
  have hφ2 : 1 + φ = φ * φ := by
    have h5 : (√5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    dsimp [φ]
    nlinarith [h5]
  have heig_phi : (pathGraph 4).adjMatrix ℝ *ᵥ x = φ • x := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj, x, φ]
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, x]
      norm_num
      exact hφ2
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj,
        Pi.smul_apply, smul_eq_mul, x]
      norm_num
      linarith [hφ2]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, adjMatrix_apply, pathGraph_adj, x, φ]
  have heig : (pathGraph 4).adjMatrix ℝ *ᵥ x = (pathGraph 4).adjSpectralRadius • x := by
    rw [adjSpectralRadius_pathGraph_four]
    exact heig_phi
  have hres := (connected_pathGraph_add_one 3).adjSpectralRadius_lt_transferEdges
    (v := (0 : Fin 4)) (U := ({1} : Finset (Fin 4))) (W := ({2} : Finset (Fin 4)))
    hx_nn hx_ne heig (by decide)
    (fun w hw ↦ by
      simp only [Finset.mem_singleton] at hw
      subst hw
      simp [pathGraph_adj])
    ⟨2, by simp⟩ (by simp [x])
  simpa only [Finset.coe_singleton, adjSpectralRadius_congr] using hres

/-- Sharpness witness showing `W.Nonempty` cannot be dropped from
`SimpleGraph.adjSpectralRadius_lt_transferEdges`: on `⊤ : SimpleGraph (Fin 2)` (`K₂`), with
`v = 0`, `U = ∅`, `W = ∅`, and `x = const 1`, all remaining hypotheses hold, yet the transferred
graph equals `⊤` and the spectral radius does not strictly increase. -/
theorem not_adjSpectralRadius_lt_transferEdges_top_fin_two_empty
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)).transferEdges 0
      ((∅ : Finset (Fin 2)) : Set (Fin 2)) ((∅ : Finset (Fin 2)) : Set (Fin 2))).Adj] :
    let G : SimpleGraph (Fin 2) := ⊤
    let U : Finset (Fin 2) := ∅
    let W : Finset (Fin 2) := ∅
    let x : Fin 2 → ℝ := Function.const (Fin 2) 1
    (∀ i, 0 < x i) ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      (0 : Fin 2) ∉ W ∧
      (∀ w ∈ W, ¬ G.Adj 0 w) ∧
      ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w ∧
      G.transferEdges 0 (U : Set (Fin 2)) (W : Set (Fin 2)) = G ∧
      ¬ (G.adjSpectralRadius <
        (G.transferEdges 0 (U : Set (Fin 2)) (W : Set (Fin 2))).adjSpectralRadius) := by
  classical
  dsimp only
  refine ⟨fun _ ↦ zero_lt_one, ?_, Finset.notMem_empty 0,
    fun _ hw ↦ absurd hw (Finset.notMem_empty _), le_rfl, ?_, ?_⟩
  · rw [adjSpectralRadius_top_fin_two, one_smul]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjMatrix_apply]
  · simp
  · let e :
        (⊤ : SimpleGraph (Fin 2)).transferEdges 0
          ((∅ : Finset (Fin 2)) : Set (Fin 2)) ((∅ : Finset (Fin 2)) : Set (Fin 2)) ≃g
          (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by simp }
    rw [e.adjSpectralRadius_eq]
    exact lt_irrefl _

/-- Sharpness witness showing `v ∉ W` cannot be dropped from
`SimpleGraph.adjSpectralRadius_lt_transferEdges`: on `⊤ : SimpleGraph (Fin 2)` (`K₂`), with
`v = 0`, `U = ∅`, `W = {0}`, and `x = const 1`, all remaining hypotheses hold, yet the transferred
graph equals `⊤` and the spectral radius does not strictly increase. -/
theorem not_adjSpectralRadius_lt_transferEdges_top_fin_two_self
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)).transferEdges 0
      ((∅ : Finset (Fin 2)) : Set (Fin 2)) (({0} : Finset (Fin 2)) : Set (Fin 2))).Adj] :
    let G : SimpleGraph (Fin 2) := ⊤
    let U : Finset (Fin 2) := ∅
    let W : Finset (Fin 2) := {0}
    let x : Fin 2 → ℝ := Function.const (Fin 2) 1
    (∀ i, 0 < x i) ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      (∀ w ∈ W, ¬ G.Adj 0 w) ∧
      W.Nonempty ∧
      ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w ∧
      G.transferEdges 0 (U : Set (Fin 2)) (W : Set (Fin 2)) = G ∧
      ¬ (G.adjSpectralRadius <
        (G.transferEdges 0 (U : Set (Fin 2)) (W : Set (Fin 2))).adjSpectralRadius) := by
  classical
  dsimp only
  have htr :
      (⊤ : SimpleGraph (Fin 2)).transferEdges 0
        ((∅ : Finset (Fin 2)) : Set (Fin 2)) (({0} : Finset (Fin 2)) : Set (Fin 2)) = ⊤ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun _ ↦ zero_lt_one, ?_, fun w hw ↦ ?_, ⟨0, by simp⟩, by simp, htr, ?_⟩
  · rw [adjSpectralRadius_top_fin_two, one_smul]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjMatrix_apply]
  · simp only [Finset.mem_singleton] at hw
    subst hw
    simp
  · let e :
        (⊤ : SimpleGraph (Fin 2)).transferEdges 0
          ((∅ : Finset (Fin 2)) : Set (Fin 2)) (({0} : Finset (Fin 2)) : Set (Fin 2)) ≃g
          (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by rw [htr]; rfl }
    rw [e.adjSpectralRadius_eq]
    exact lt_irrefl _

/-- Sharpness witness showing `∀ w ∈ W, ¬ G.Adj v w` cannot be dropped from
`SimpleGraph.adjSpectralRadius_lt_transferEdges`: on `⊤ : SimpleGraph (Fin 2)` (`K₂`), with
`v = 0`, `U = ∅`, `W = {1}`, and `x = const 1`, all remaining hypotheses hold, yet the transferred
graph equals `⊤` and the spectral radius does not strictly increase. -/
theorem not_adjSpectralRadius_lt_transferEdges_top_fin_two_adj
    [DecidableRel ((⊤ : SimpleGraph (Fin 2)).transferEdges 0
      ((∅ : Finset (Fin 2)) : Set (Fin 2)) (({1} : Finset (Fin 2)) : Set (Fin 2))).Adj] :
    let G : SimpleGraph (Fin 2) := ⊤
    let U : Finset (Fin 2) := ∅
    let W : Finset (Fin 2) := {1}
    let x : Fin 2 → ℝ := Function.const (Fin 2) 1
    (∀ i, 0 < x i) ∧
      G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x ∧
      (0 : Fin 2) ∉ W ∧
      W.Nonempty ∧
      ∑ u ∈ U, x u ≤ ∑ w ∈ W, x w ∧
      G.transferEdges 0 (U : Set (Fin 2)) (W : Set (Fin 2)) = G ∧
      ¬ (G.adjSpectralRadius <
        (G.transferEdges 0 (U : Set (Fin 2)) (W : Set (Fin 2))).adjSpectralRadius) := by
  classical
  dsimp only
  have htr :
      (⊤ : SimpleGraph (Fin 2)).transferEdges 0
        ((∅ : Finset (Fin 2)) : Set (Fin 2)) (({1} : Finset (Fin 2)) : Set (Fin 2)) = ⊤ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨fun _ ↦ zero_lt_one, ?_, by decide, ⟨1, by simp⟩, by simp, htr, ?_⟩
  · rw [adjSpectralRadius_top_fin_two, one_smul]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, adjMatrix_apply]
  · let e :
        (⊤ : SimpleGraph (Fin 2)).transferEdges 0
          ((∅ : Finset (Fin 2)) : Set (Fin 2)) (({1} : Finset (Fin 2)) : Set (Fin 2)) ≃g
          (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {a b} ↦ by rw [htr]; rfl }
    rw [e.adjSpectralRadius_eq]
    exact lt_irrefl _

end Witnesses

end SimpleGraph
