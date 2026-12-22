/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
public import PaperLib.Combinatorics.ElectricalNetwork.Platonic
public import PaperLib.Combinatorics.SimpleGraph.DistanceBalanced
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Nicely Distance-Balanced Graphs, Diameter Bounds, and Regular Realizations

This module develops the theory of nicely distance-balanced simple graphs
(`IsNicelyDistanceBalancedWith`, `IsNicelyDistanceBalanced`) and their canonical index `ndbIndex`
on `SimpleGraph V`:

1. **Core definitions, uniqueness, `ndbIndex`, and bridges**:
   a connected graph `G` of positive extended diameter is nicely distance-balanced with index
   `γ ≥ 1` if `(G.closerSet x y).ncard = γ` for every adjacent pair `x ~ y`. We establish
   uniqueness of `γ`, the totalized index `G.ndbIndex`, isomorphism invariance, `[Finite V]`
   characterizations, implication to `SimpleGraph.IsDistanceBalanced`, and edge-transitive
   sufficiency criteria.
2. **Diameter lower bound (`IsNicelyDistanceBalancedWith.diam_le`)**:
   on any finite nicely distance-balanced graph with index `γ`, injecting the vertices along a
   diametral shortest path into the closer set of its initial edge yields `G.diam ≤ γ`
   (`G.diam ≤ G.ndbIndex`).
3. **Standard families, Cartesian products, and separation from `IsDistanceBalanced`**:
   exact parameters for complete graphs (`γ = 1`) and cycle graphs `cycleGraph n` for `3 ≤ n`
   (`γ = n / 2 = (cycleGraph n).diam`), horizontal and vertical closer-set decompositions in
   Cartesian products `G □ H`, closure of `IsDistanceBalanced` under `□`, and separation of
   `IsDistanceBalanced` from `IsNicelyDistanceBalanced` via the triangular prism
   `cycleGraph 3 □ (⊤ : SimpleGraph Bool)`.
4. **Diameter-two regular formula and diameter-three canonical realizations**:
   for connected `k`-regular graphs of diameter at most `2`,
   `(G.closerSet u v).ncard + Fintype.card (G.commonNeighbors u v) = k` along every edge `u ~ v`,
   yielding the equivalence between nicely distance-balanced regular graphs and edge-regular graphs
   at diameter `2`; at diameter `3`, we establish exact diameter `3` and nice distance balance with
   index `4` on `hypercubeGraph 3`, `icosahedronGraph`, and `(hypercubeGraph 3).lineGraph`.

## Main declarations

- `SimpleGraph.IsNicelyDistanceBalancedWith`, `SimpleGraph.IsNicelyDistanceBalanced`,
  `SimpleGraph.ndbIndex`, `SimpleGraph.IsNicelyDistanceBalancedWith.unique`,
  `SimpleGraph.Iso.isNicelyDistanceBalancedWith_iff`,
  `SimpleGraph.Iso.isNicelyDistanceBalanced_iff`, `SimpleGraph.Iso.ndbIndex_eq`,
  `SimpleGraph.IsNicelyDistanceBalancedWith.isDistanceBalanced`,
  `SimpleGraph.IsNicelyDistanceBalanced.isDistanceBalanced`,
  `SimpleGraph.isNicelyDistanceBalancedWith_of_isEdgeTransitive`,
  `SimpleGraph.IsDistanceBalanced.isNicelyDistanceBalanced_of_isEdgeTransitive`
- `SimpleGraph.IsNicelyDistanceBalancedWith.diam_le`,
  `SimpleGraph.IsNicelyDistanceBalanced.diam_le_ndbIndex`
- `SimpleGraph.isNicelyDistanceBalancedWith_top`, `SimpleGraph.ndbIndex_top`,
  `SimpleGraph.isNicelyDistanceBalancedWith_cycleGraph`, `SimpleGraph.ndbIndex_cycleGraph`,
  `SimpleGraph.closerSet_boxProd_left`, `SimpleGraph.closerSet_boxProd_right`,
  `SimpleGraph.IsDistanceBalanced.boxProd`,
  `SimpleGraph.isDistanceBalanced_triangularPrism`,
  `SimpleGraph.not_isNicelyDistanceBalanced_triangularPrism`
- `SimpleGraph.ncard_closerSet_add_card_commonNeighbors_of_diam_le_two`,
  `SimpleGraph.isNicelyDistanceBalancedWith_of_diam_eq_two_of_isEdgeRegularWith`,
  `SimpleGraph.isEdgeRegularWith_of_diam_eq_two_of_isNicelyDistanceBalancedWith`,
  `SimpleGraph.diam_hypercubeGraph_three`, `SimpleGraph.isRegularOfDegree_hypercubeGraph_three`,
  `SimpleGraph.isNicelyDistanceBalancedWith_hypercubeGraph_three`,
  `SimpleGraph.instDecidableRelLineGraphHypercubeGraphAdj`,
  `SimpleGraph.isRegularOfDegree_lineGraph_hypercubeGraph_three`,
  `SimpleGraph.diam_lineGraph_hypercubeGraph_three`,
  `SimpleGraph.isNicelyDistanceBalancedWith_lineGraph_hypercubeGraph_three`,
  `SimpleGraph.diam_icosahedronGraph`,
  `SimpleGraph.isNicelyDistanceBalancedWith_icosahedronGraph`

## References

* Blas Fernandez, Štefko Miklavič, Safet Penjić, *On certain regular nicely distance-balanced
  graphs*, arXiv:2105.10655 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Core Definitions, Uniqueness, `ndbIndex`, and Bridges -/

section CoreAPI

variable {V W : Type*}

/-- A simple graph `G : SimpleGraph V` is *nicely distance-balanced with index `γ`* (`γ : ℕ`) if
`G` is connected, `1 ≤ γ`, `1 ≤ G.ediam`, and `(G.closerSet x y).ncard = γ` for every pair of
adjacent vertices `x, y : V`. -/
def IsNicelyDistanceBalancedWith (G : SimpleGraph V) (γ : ℕ) : Prop :=
  G.Connected ∧ 1 ≤ γ ∧ 1 ≤ G.ediam ∧
    ∀ x y : V, G.Adj x y → (G.closerSet x y).ncard = γ

/-- Definitional unfolding of `SimpleGraph.IsNicelyDistanceBalancedWith`. -/
theorem isNicelyDistanceBalancedWith_def (G : SimpleGraph V) (γ : ℕ) :
    G.IsNicelyDistanceBalancedWith γ ↔
      G.Connected ∧ 1 ≤ γ ∧ 1 ≤ G.ediam ∧
        ∀ x y : V, G.Adj x y → (G.closerSet x y).ncard = γ := .rfl

/-- Symmetric edge characterization of `SimpleGraph.IsNicelyDistanceBalancedWith` via both
opposite closer sets. -/
theorem isNicelyDistanceBalancedWith_symm_iff {G : SimpleGraph V} {γ : ℕ} :
    G.IsNicelyDistanceBalancedWith γ ↔
      G.Connected ∧ 1 ≤ γ ∧ 1 ≤ G.ediam ∧
        ∀ x y : V, G.Adj x y → (G.closerSet x y).ncard = γ ∧ (G.closerSet y x).ncard = γ :=
  ⟨fun ⟨hc, hγ, hed, h⟩ ↦ ⟨hc, hγ, hed, fun x y hxy ↦ ⟨h x y hxy, h y x hxy.symm⟩⟩,
   fun ⟨hc, hγ, hed, h⟩ ↦ ⟨hc, hγ, hed, fun x y hxy ↦ (h x y hxy).1⟩⟩

/-- Connectedness projection from `SimpleGraph.IsNicelyDistanceBalancedWith`. -/
theorem IsNicelyDistanceBalancedWith.connected {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : G.Connected := h.1

/-- Positivity bound `1 ≤ γ` from `SimpleGraph.IsNicelyDistanceBalancedWith`. -/
theorem IsNicelyDistanceBalancedWith.one_le {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : 1 ≤ γ := h.2.1

/-- Extended-diameter lower bound `1 ≤ G.ediam` from `SimpleGraph.IsNicelyDistanceBalancedWith`. -/
theorem IsNicelyDistanceBalancedWith.one_le_ediam {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : 1 ≤ G.ediam := h.2.2.1

/-- Along any edge `x ~ y`, `(G.closerSet x y).ncard = γ`. -/
theorem IsNicelyDistanceBalancedWith.ncard_closerSet_eq {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) {x y : V} (hxy : G.Adj x y) :
    (G.closerSet x y).ncard = γ := h.2.2.2 x y hxy

/-- Along any edge `x ~ y`, `(G.closerSet y x).ncard = γ`. -/
theorem IsNicelyDistanceBalancedWith.ncard_closerSet_symm_eq {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) {x y : V} (hxy : G.Adj x y) :
    (G.closerSet y x).ncard = γ := h.ncard_closerSet_eq hxy.symm

/-- Every nicely distance-balanced graph has at least two distinct vertices (`Nontrivial V`). -/
theorem IsNicelyDistanceBalancedWith.nontrivial {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : Nontrivial V :=
  nontrivial_of_ediam_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one h.one_le_ediam))

/-- Every nicely distance-balanced graph contains at least one edge. -/
theorem IsNicelyDistanceBalancedWith.exists_adj {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : ∃ x y : V, G.Adj x y := by
  have : Nontrivial V := h.nontrivial
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := h.connected u v
  exact ⟨u, p.snd, p.adj_snd (Walk.not_nil_of_ne huv)⟩

/-- No simple graph is nicely distance-balanced with index `0`. -/
@[simp]
theorem not_isNicelyDistanceBalancedWith_zero (G : SimpleGraph V) :
    ¬ G.IsNicelyDistanceBalancedWith 0 :=
  fun h ↦ by have := h.one_le; omega

/-- A simple graph `G : SimpleGraph V` is *nicely distance-balanced* if it is nicely
distance-balanced with some index `γ : ℕ`. -/
def IsNicelyDistanceBalanced (G : SimpleGraph V) : Prop :=
  ∃ γ : ℕ, G.IsNicelyDistanceBalancedWith γ

/-- Definitional unfolding of `SimpleGraph.IsNicelyDistanceBalanced`. -/
theorem isNicelyDistanceBalanced_def (G : SimpleGraph V) :
    G.IsNicelyDistanceBalanced ↔ ∃ γ : ℕ, G.IsNicelyDistanceBalancedWith γ := .rfl

/-- Existential characterization of `SimpleGraph.IsNicelyDistanceBalanced`. -/
theorem isNicelyDistanceBalanced_iff {G : SimpleGraph V} :
    G.IsNicelyDistanceBalanced ↔ ∃ γ : ℕ, G.IsNicelyDistanceBalancedWith γ := .rfl

/-- Forgetful implication from `IsNicelyDistanceBalancedWith γ` to `IsNicelyDistanceBalanced`. -/
theorem IsNicelyDistanceBalancedWith.isNicelyDistanceBalanced {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : G.IsNicelyDistanceBalanced := ⟨γ, h⟩

/-- Every nicely distance-balanced graph is connected. -/
theorem IsNicelyDistanceBalanced.connected {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : G.Connected :=
  let ⟨_, hγ⟩ := h; hγ.connected

/-- Every nicely distance-balanced graph satisfies `1 ≤ G.ediam`. -/
theorem IsNicelyDistanceBalanced.one_le_ediam {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : 1 ≤ G.ediam :=
  let ⟨_, hγ⟩ := h; hγ.one_le_ediam

/-- Every nicely distance-balanced graph has a nontrivial vertex type. -/
theorem IsNicelyDistanceBalanced.nontrivial {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : Nontrivial V :=
  let ⟨_, hγ⟩ := h; hγ.nontrivial

/-- Every nicely distance-balanced graph has at least one edge. -/
theorem IsNicelyDistanceBalanced.exists_adj {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : ∃ x y : V, G.Adj x y :=
  let ⟨_, hγ⟩ := h; hγ.exists_adj

/-- Uniqueness of the index `γ` of a nicely distance-balanced graph. -/
theorem IsNicelyDistanceBalancedWith.unique {G : SimpleGraph V} {γ₁ γ₂ : ℕ}
    (h₁ : G.IsNicelyDistanceBalancedWith γ₁) (h₂ : G.IsNicelyDistanceBalancedWith γ₂) :
    γ₁ = γ₂ := by
  obtain ⟨x, y, hxy⟩ := h₁.exists_adj
  exact (h₁.ncard_closerSet_eq hxy).symm.trans (h₂.ncard_closerSet_eq hxy)

/-- The canonical index `γ = G.ndbIndex` of a nicely distance-balanced graph `G`, defaulting to `0`
when `G` is not nicely distance-balanced. -/
noncomputable def ndbIndex (G : SimpleGraph V) : ℕ :=
  @dite ℕ G.IsNicelyDistanceBalanced (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `SimpleGraph.ndbIndex`. -/
theorem ndbIndex_def (G : SimpleGraph V) :
    G.ndbIndex = @dite ℕ G.IsNicelyDistanceBalanced (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Every nicely distance-balanced graph is nicely distance-balanced with index `G.ndbIndex`. -/
theorem IsNicelyDistanceBalanced.isNicelyDistanceBalancedWith_ndbIndex {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : G.IsNicelyDistanceBalancedWith G.ndbIndex := by
  rw [ndbIndex_def]
  split_ifs
  exact h.choose_spec

/-- If `G` is nicely distance-balanced, then `1 ≤ G.ndbIndex`. -/
theorem IsNicelyDistanceBalanced.one_le_ndbIndex {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : 1 ≤ G.ndbIndex :=
  h.isNicelyDistanceBalancedWith_ndbIndex.one_le

/-- If `G` is nicely distance-balanced, every edge `x ~ y` has `(G.closerSet x y).ncard =
G.ndbIndex`. -/
theorem IsNicelyDistanceBalanced.ncard_closerSet_eq_ndbIndex {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) {x y : V} (hxy : G.Adj x y) :
    (G.closerSet x y).ncard = G.ndbIndex :=
  h.isNicelyDistanceBalancedWith_ndbIndex.ncard_closerSet_eq hxy

/-- If `G.IsNicelyDistanceBalancedWith γ`, then `G.ndbIndex = γ`. -/
theorem IsNicelyDistanceBalancedWith.ndbIndex_eq {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : G.ndbIndex = γ :=
  h.isNicelyDistanceBalanced.isNicelyDistanceBalancedWith_ndbIndex.unique h

/-- If `G` is not nicely distance-balanced, then `G.ndbIndex = 0`. -/
theorem ndbIndex_eq_zero_of_not_isNicelyDistanceBalanced {G : SimpleGraph V}
    (h : ¬ G.IsNicelyDistanceBalanced) : G.ndbIndex = 0 := by
  rw [ndbIndex_def]
  split_ifs
  rfl

/-- `G.ndbIndex = 0` if and only if `G` is not nicely distance-balanced. -/
@[simp, grind =]
theorem ndbIndex_eq_zero_iff {G : SimpleGraph V} :
    G.ndbIndex = 0 ↔ ¬ G.IsNicelyDistanceBalanced :=
  ⟨fun h0 h ↦ by have := h.one_le_ndbIndex; omega, ndbIndex_eq_zero_of_not_isNicelyDistanceBalanced⟩

/-- `0 < G.ndbIndex` if and only if `G` is nicely distance-balanced. -/
@[simp, grind =]
theorem ndbIndex_pos_iff {G : SimpleGraph V} :
    0 < G.ndbIndex ↔ G.IsNicelyDistanceBalanced := by
  rw [Nat.pos_iff_ne_zero, ne_eq, ndbIndex_eq_zero_iff, not_not]

/-- Characterization of `IsNicelyDistanceBalancedWith γ` via `IsNicelyDistanceBalanced` and
`ndbIndex`. -/
theorem isNicelyDistanceBalancedWith_iff_ndbIndex {G : SimpleGraph V} {γ : ℕ} :
    G.IsNicelyDistanceBalancedWith γ ↔ G.IsNicelyDistanceBalanced ∧ G.ndbIndex = γ :=
  ⟨fun h ↦ ⟨h.isNicelyDistanceBalanced, h.ndbIndex_eq⟩,
   fun ⟨h, hγ⟩ ↦ hγ ▸ h.isNicelyDistanceBalancedWith_ndbIndex⟩

private lemma iso_ediam_le {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.ediam ≤ H.ediam :=
  ediam_le_of_edist_le fun u v ↦ (φ.edist_eq u v).symm.trans_le edist_le_ediam

private lemma iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.ediam = H.ediam :=
  le_antisymm (iso_ediam_le φ) (iso_ediam_le φ.symm)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsNicelyDistanceBalancedWith`. -/
theorem Iso.isNicelyDistanceBalancedWith_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {γ : ℕ} :
    H.IsNicelyDistanceBalancedWith γ ↔ G.IsNicelyDistanceBalancedWith γ := by
  rw [isNicelyDistanceBalancedWith_def, isNicelyDistanceBalancedWith_def,
    φ.connected_iff.symm, iso_ediam_eq φ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rw [← φ.ncard_closerSet x y]
    exact h (φ x) (φ y) (φ.map_adj_iff.mpr hxy)
  · have hxy' : G.Adj (φ.symm x) (φ.symm y) := φ.symm.map_adj_iff.mpr hxy
    simpa using (φ.ncard_closerSet (φ.symm x) (φ.symm y)).trans (h _ _ hxy')

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsNicelyDistanceBalanced`. -/
theorem Iso.isNicelyDistanceBalanced_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    H.IsNicelyDistanceBalanced ↔ G.IsNicelyDistanceBalanced :=
  exists_congr fun _ ↦ φ.isNicelyDistanceBalancedWith_iff

/-- Graph isomorphisms preserve `SimpleGraph.ndbIndex`. -/
theorem Iso.ndbIndex_eq {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    H.ndbIndex = G.ndbIndex := by
  by_cases hG : G.IsNicelyDistanceBalanced
  · exact (φ.isNicelyDistanceBalancedWith_iff.mpr
      hG.isNicelyDistanceBalancedWith_ndbIndex).ndbIndex_eq
  · rw [ndbIndex_eq_zero_of_not_isNicelyDistanceBalanced (mt φ.isNicelyDistanceBalanced_iff.mp hG),
      ndbIndex_eq_zero_of_not_isNicelyDistanceBalanced hG]

section Finite

variable [Finite V]

/-- On a finite vertex type `V`, any nicely distance-balanced graph satisfies `1 ≤ G.diam`. -/
theorem IsNicelyDistanceBalancedWith.one_le_diam {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : 1 ≤ G.diam := by
  have : Nonempty V := h.connected.nonempty
  have hed : (G.diam : ℕ∞) = G.ediam :=
    natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp h.connected)
  exact Nat.cast_le.mp ((show ((1 : ℕ) : ℕ∞) ≤ G.ediam from h.one_le_ediam).trans_eq hed.symm)

/-- Finite characterization of `SimpleGraph.IsNicelyDistanceBalancedWith` via `G.diam`. -/
theorem isNicelyDistanceBalancedWith_iff_diam {G : SimpleGraph V} {γ : ℕ} :
    G.IsNicelyDistanceBalancedWith γ ↔
      G.Connected ∧ 1 ≤ γ ∧ 1 ≤ G.diam ∧
        ∀ x y : V, G.Adj x y → (G.closerSet x y).ncard = γ := by
  refine ⟨fun h ↦ ⟨h.connected, h.one_le, h.one_le_diam, fun x y hxy ↦ h.ncard_closerSet_eq hxy⟩,
    fun ⟨hc, hγ, hd, h⟩ ↦ ⟨hc, hγ, ?_, h⟩⟩
  have : Nonempty V := hc.nonempty
  exact ((Nat.cast_le.mpr hd : ((1 : ℕ) : ℕ∞) ≤ G.diam)).trans_eq
    (natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hc))

/-- Symmetric finite characterization of `SimpleGraph.IsNicelyDistanceBalancedWith` via `G.diam`
and both opposite closer sets. -/
theorem isNicelyDistanceBalancedWith_iff {G : SimpleGraph V} {γ : ℕ} :
    G.IsNicelyDistanceBalancedWith γ ↔
      G.Connected ∧ 1 ≤ γ ∧ 1 ≤ G.diam ∧
        ∀ x y : V, G.Adj x y → (G.closerSet x y).ncard = γ ∧ (G.closerSet y x).ncard = γ := by
  rw [isNicelyDistanceBalancedWith_iff_diam]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x y hxy ↦ ⟨h x y hxy, h y x hxy.symm⟩, fun h x y hxy ↦ (h x y hxy).1⟩

/-- On a finite vertex type `V`, adjacent vertices in a nicely distance-balanced graph are
pairwise distance-balanced. -/
theorem IsNicelyDistanceBalancedWith.areDistanceBalanced {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) {x y : V} (hxy : G.Adj x y) :
    G.AreDistanceBalanced x y :=
  areDistanceBalanced_iff_ncard_eq.mpr
    ((h.ncard_closerSet_eq hxy).trans (h.ncard_closerSet_symm_eq hxy).symm)

/-- Every finite nicely distance-balanced graph with index `γ` is distance-balanced. -/
theorem IsNicelyDistanceBalancedWith.isDistanceBalanced {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : G.IsDistanceBalanced :=
  isDistanceBalanced_iff_adj_areDistanceBalanced.mpr
    ⟨h.connected, h.one_le_diam, fun _ _ hxy ↦ h.areDistanceBalanced hxy⟩

/-- Every finite nicely distance-balanced graph is distance-balanced. -/
theorem IsNicelyDistanceBalanced.isDistanceBalanced {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : G.IsDistanceBalanced :=
  let ⟨_, hγ⟩ := h; hγ.isDistanceBalanced

end Finite

/-- Edge-transitive criterion: if `G` is connected and edge-transitive, and a single base edge
`u₀ ~ v₀` satisfies `(G.closerSet u₀ v₀).ncard = γ` and `(G.closerSet v₀ u₀).ncard = γ` with
`1 ≤ γ`, then `G.IsNicelyDistanceBalancedWith γ`. -/
theorem isNicelyDistanceBalancedWith_of_isEdgeTransitive {G : SimpleGraph V} {γ : ℕ}
    (hconn : G.Connected) (hγ : 1 ≤ γ) (het : G.IsEdgeTransitive) {u₀ v₀ : V}
    (hu₀ : G.Adj u₀ v₀) (hc₁ : (G.closerSet u₀ v₀).ncard = γ)
    (hc₂ : (G.closerSet v₀ u₀).ncard = γ) :
    G.IsNicelyDistanceBalancedWith γ := by
  have hed : 1 ≤ G.ediam := (edist_eq_one_iff_adj.mpr hu₀).symm.trans_le edist_le_ediam
  refine ⟨hconn, hγ, hed, fun x y hxy ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := isEdgeTransitive_iff.mp het s(u₀, v₀) hu₀ s(x, y) hxy
  rcases Sym2.eq_iff.mp hσ with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [← hx, ← hy, σ.ncard_closerSet, hc₁]
  · rw [← hy, ← hx, σ.ncard_closerSet, hc₂]

/-- Every finite edge-transitive distance-balanced graph is nicely distance-balanced. -/
theorem IsDistanceBalanced.isNicelyDistanceBalanced_of_isEdgeTransitive [Finite V]
    {G : SimpleGraph V} (hdb : G.IsDistanceBalanced) (het : G.IsEdgeTransitive) :
    G.IsNicelyDistanceBalanced := by
  have : Nontrivial V := hdb.nontrivial
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := hdb.connected u v
  have hadj : G.Adj u p.snd := p.adj_snd (Walk.not_nil_of_ne huv)
  have hbal : (G.closerSet u p.snd).ncard = (G.closerSet p.snd u).ncard :=
    (isDistanceBalanced_iff.mp hdb).2.2 u p.snd hadj
  have hpos : 1 ≤ (G.closerSet u p.snd).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, self_mem_closerSet_of_ne hadj.ne⟩
  exact ⟨(G.closerSet u p.snd).ncard,
    isNicelyDistanceBalancedWith_of_isEdgeTransitive hdb.connected hpos het hadj rfl hbal.symm⟩

end CoreAPI

/-! ### 2. Geodesic Closer-Set Inclusion and the Diameter Lower Bound -/

section DiameterBound

private lemma edist_getVert_of_edist_eq_length {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), G.edist u v = p.length →
      ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
        G.edist (p.getVert i) (p.getVert j) = ((j - i : ℕ) : ℕ∞)
  | _, _, .nil, _, i, j, hij, hj => by
    simp only [Walk.length_nil, nonpos_iff_eq_zero] at hj
    subst hj
    simp only [nonpos_iff_eq_zero.mp hij, Walk.getVert_zero, edist_self, tsub_self, Nat.cast_zero]
  | u, v, .cons (v := w) hadj q, hp, i, j, hij, hj => by
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one] at hp
    have hq_le : G.edist w v ≤ q.length := q.edist_le
    have huw : G.edist u w = 1 := edist_eq_one_iff_adj.mpr hadj
    have htri : G.edist u v ≤ 1 + G.edist w v := huw ▸ G.edist_triangle
    have hq_eq : G.edist w v = q.length := by
      cases h : G.edist w v with
      | top => simp [h] at hq_le
      | coe m =>
        rw [hp, h] at htri
        rw [h] at hq_le
        have h1 : q.length + 1 ≤ 1 + m := by exact_mod_cast htri
        have h2 : m ≤ q.length := Nat.cast_le.mp hq_le
        exact congrArg Nat.cast (by omega : m = q.length)
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ m =>
        rw [Walk.length_cons] at hj
        have hm : m ≤ q.length := by omega
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ, tsub_zero]
        have hwm : G.edist w (q.getVert m) = m := by
          simpa using edist_getVert_of_edist_eq_length q hq_eq (Nat.zero_le m) hm
        have hmv : G.edist (q.getVert m) v = ((q.length - m : ℕ) : ℕ∞) := by
          simpa [Walk.getVert_length] using
            edist_getVert_of_edist_eq_length q hq_eq hm le_rfl
        have hub : G.edist u (q.getVert m) ≤ ((m + 1 : ℕ) : ℕ∞) := by
          calc G.edist u (q.getVert m) ≤ G.edist u w + G.edist w (q.getVert m) := G.edist_triangle
            _ = 1 + m := by rw [huw, hwm]
            _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; abel
        have hlb : ((m + 1 : ℕ) : ℕ∞) ≤ G.edist u (q.getVert m) := by
          have htri2 : G.edist u v ≤ G.edist u (q.getVert m) + G.edist (q.getVert m) v :=
            G.edist_triangle
          rw [hp, hmv] at htri2
          cases hx : G.edist u (q.getVert m) with
          | top => simp
          | coe r =>
            rw [hx] at htri2
            have hr : q.length + 1 ≤ r + (q.length - m) := by exact_mod_cast htri2
            exact Nat.cast_le.mpr (by omega)
        exact le_antisymm hub hlb
    | succ k =>
      cases j with
      | zero => omega
      | succ m =>
        rw [Walk.length_cons] at hj
        simp only [Walk.getVert_cons_succ, Nat.succ_sub_succ_eq_sub]
        exact edist_getVert_of_edist_eq_length q hq_eq (by omega) (by omega)

/-- Kutnar–Miklavič diameter bound: for any finite nicely distance-balanced graph `G` with index
`γ`, `G.diam ≤ γ`. -/
theorem IsNicelyDistanceBalancedWith.diam_le {V : Type*} [Finite V] {G : SimpleGraph V} {γ : ℕ}
    (h : G.IsNicelyDistanceBalancedWith γ) : G.diam ≤ γ := by
  have : Nonempty V := h.connected.nonempty
  let _ := Fintype.ofFinite V
  obtain ⟨x₀, xd, hdiam⟩ := G.exists_dist_eq_diam
  set d := G.diam
  have hd1 : 1 ≤ d := h.one_le_diam
  obtain ⟨p, hp⟩ := h.connected.exists_walk_length_eq_dist x₀ xd
  have hplen : p.length = d := hp.trans hdiam
  have hed : G.edist x₀ xd = p.length := by
    rw [← (h.connected x₀ xd).coe_dist_eq_edist, hdiam, hplen]
  let x₁ := p.getVert 1
  have hadj : G.Adj x₀ x₁ := by
    have h01 := edist_getVert_of_edist_eq_length p hed (Nat.zero_le 1) (by omega : 1 ≤ p.length)
    rw [Walk.getVert_zero] at h01
    exact edist_eq_one_iff_adj.mp (by simpa [x₁] using h01)
  let f : Fin d → V := fun i ↦ p.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hi := edist_getVert_of_edist_eq_length p hed (Nat.zero_le (i.val + 1))
      (by omega : i.val + 1 ≤ p.length)
    have hj := edist_getVert_of_edist_eq_length p hed (Nat.zero_le (j.val + 1))
      (by omega : j.val + 1 ≤ p.length)
    rw [Walk.getVert_zero] at hi hj
    change p.getVert (i.val + 1) = p.getVert (j.val + 1) at hij
    rw [hij, hj] at hi
    have hval : i.val + 1 = j.val + 1 := Nat.cast_injective hi.symm
    exact Fin.ext (by omega)
  have hf_sub : Set.range f ⊆ G.closerSet x₁ x₀ := by
    rintro _ ⟨i, rfl⟩
    rw [mem_closerSet]
    have h1 : G.edist x₁ (f i) = (i.val : ℕ∞) := by
      simpa [x₁, f] using edist_getVert_of_edist_eq_length p hed
        (by omega : 1 ≤ i.val + 1) (by omega : i.val + 1 ≤ p.length)
    have h0 : G.edist x₀ (f i) = ((i.val + 1 : ℕ) : ℕ∞) := by
      simpa [f] using edist_getVert_of_edist_eq_length p hed
        (Nat.zero_le (i.val + 1)) (by omega : i.val + 1 ≤ p.length)
    rw [SimpleGraph.edist_comm (u := f i), SimpleGraph.edist_comm (u := f i), h1, h0]
    exact_mod_cast Nat.lt_succ_self i.val
  calc d = Nat.card (Fin d) := (Nat.card_fin d).symm
    _ = (Set.range f).ncard := by
      rw [← Set.ncard_univ, ← Set.ncard_image_of_injective Set.univ hf_inj, Set.image_univ]
    _ ≤ (G.closerSet x₁ x₀).ncard := Set.ncard_le_ncard hf_sub
    _ = γ := h.ncard_closerSet_symm_eq hadj

/-- Every finite nicely distance-balanced graph satisfies `G.diam ≤ G.ndbIndex`. -/
theorem IsNicelyDistanceBalanced.diam_le_ndbIndex {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : G.IsNicelyDistanceBalanced) : G.diam ≤ G.ndbIndex :=
  h.isNicelyDistanceBalancedWith_ndbIndex.diam_le

end DiameterBound

/-! ### 3. Complete Graphs, Cycles, Cartesian Products, and Separation -/

section FamiliesAndProducts

section CompleteGraph

variable {V : Type*} [Nontrivial V]

/-- Every nontrivial complete graph `(⊤ : SimpleGraph V)` is nicely distance-balanced with index
`1`. -/
theorem isNicelyDistanceBalancedWith_top :
    (⊤ : SimpleGraph V).IsNicelyDistanceBalancedWith 1 :=
  ⟨connected_top, le_rfl, by simp [ediam_top], fun _ _ hxy ↦ by
    rw [closerSet_top_of_ne hxy.ne, Set.ncard_singleton]⟩

/-- Every nontrivial complete graph `(⊤ : SimpleGraph V)` is nicely distance-balanced. -/
theorem isNicelyDistanceBalanced_top : (⊤ : SimpleGraph V).IsNicelyDistanceBalanced :=
  isNicelyDistanceBalancedWith_top.isNicelyDistanceBalanced

/-- Every nontrivial complete graph `(⊤ : SimpleGraph V)` has `ndbIndex` equal to `1`. -/
@[simp]
theorem ndbIndex_top : (⊤ : SimpleGraph V).ndbIndex = 1 :=
  isNicelyDistanceBalancedWith_top.ndbIndex_eq

end CompleteGraph

section CycleGraph

private lemma isEdgeTransitive_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsEdgeTransitive := by
  have : NeZero n := ⟨by omega⟩
  rw [isEdgeTransitive_iff]
  intro e₁ h₁ e₂ h₂
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  have to_base : ∀ x y : Fin n, (cycleGraph n).Adj x y →
      ∃ τ : cycleGraph n ≃g cycleGraph n, s(τ x, τ y) = s((0 : Fin n), 1) := by
    intro x y hxy
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with rfl | rfl
    · refine ⟨TauCeti.cycleGraphAddRightIso (-x), ?_⟩
      simp only [TauCeti.cycleGraphAddRightIso_apply]
      have h0 : x + -x = 0 := add_neg_cancel x
      have h1 : x + 1 + -x = 1 := by abel
      rw [h0, h1]
    · refine ⟨TauCeti.cycleGraphAddRightIso (-y), ?_⟩
      simp only [TauCeti.cycleGraphAddRightIso_apply]
      have h0 : y + -y = 0 := add_neg_cancel y
      have h1 : y + 1 + -y = 1 := by abel
      rw [h0, h1, Sym2.eq_swap]
  obtain ⟨τ₁, hτ₁⟩ := to_base u₁ v₁ h₁
  obtain ⟨τ₂, hτ₂⟩ := to_base u₂ v₂ h₂
  refine ⟨τ₁.trans τ₂.symm, ?_⟩
  have hmap : Sym2.map τ₂.symm s(τ₁ u₁, τ₁ v₁) = Sym2.map τ₂.symm s(τ₂ u₂, τ₂ v₂) :=
    congrArg (Sym2.map τ₂.symm) (hτ₁.trans hτ₂.symm)
  simpa using hmap

private lemma connected_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact connected_cycleGraph_add_one

private lemma walk_cycleGraph_zero_val_bound {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ∀ {z : Fin n} (w : (cycleGraph n).Walk z 0), z.val ≤ w.length ∨ n ≤ z.val + w.length
  | _, .nil => .inl (by simp)
  | _, @Walk.cons _ _ z a _ hadj w => by
    have ih := walk_cycleGraph_zero_val_bound hn w
    have hab := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj
    have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
    have ha := a.isLt; have hz := z.isLt; rw [Walk.length_cons]
    rcases hab with rfl | rfl
    · have hadd : (z + 1).val = if z.val + 1 < n then z.val + 1 else 0 := by
        rw [Fin.val_add, h1]
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · simp [show z.val + 1 = n by omega]
      rw [hadd] at ih; split_ifs at ih <;> omega
    · have hadd : (a + 1).val = if a.val + 1 < n then a.val + 1 else 0 := by
        rw [Fin.val_add, h1]
        split_ifs with h
        · exact Nat.mod_eq_of_lt h
        · simp [show a.val + 1 = n by omega]
      rw [hadd]; split_ifs <;> omega

private lemma dist_cycleGraph_zero_one_lt_of_two_mul_le {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    {z : Fin n} (hz1 : 1 ≤ z.val) (hz2 : 2 * z.val ≤ n) :
    (cycleGraph n).dist z 1 < (cycleGraph n).dist z 0 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  have hwalk1 : ∀ k : ℕ, (hk : k + 1 < n) → (cycleGraph n).dist ⟨k + 1, hk⟩ 1 ≤ k := by
    intro k; induction k with
    | zero => intro hk; rw [show (⟨1, hk⟩ : Fin n) = 1 from Fin.ext h1.symm, dist_self]
    | succ k ih =>
      intro hk
      have hadj : (cycleGraph n).Adj ⟨k + 1, by omega⟩ ⟨k + 1 + 1, hk⟩ := by
        have h := TauCeti.cycleGraph_adj_add_one hn ⟨k + 1, by omega⟩
        rwa [show (⟨k + 1, by omega⟩ : Fin n) + 1 = ⟨k + 1 + 1, hk⟩ by
          ext; rw [Fin.val_add, h1, Nat.mod_eq_of_lt hk]] at h
      have htri : (cycleGraph n).dist ⟨k + 1 + 1, hk⟩ 1 ≤
          (cycleGraph n).dist ⟨k + 1 + 1, hk⟩ ⟨k + 1, by omega⟩ +
            (cycleGraph n).dist ⟨k + 1, by omega⟩ 1 :=
        (connected_cycleGraph_of_three_le hn).dist_triangle
      rw [dist_eq_one_iff_adj.mpr hadj.symm] at htri; have := ih (by omega); omega
  have hzlt := z.isLt
  have hle1 : (cycleGraph n).dist z 1 ≤ z.val - 1 := by
    conv_lhs => rw [show z = ⟨(z.val - 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    exact hwalk1 (z.val - 1) (by omega)
  obtain ⟨w0, hw0⟩ := (connected_cycleGraph_of_three_le hn).exists_walk_length_eq_dist z 0
  have hbnd := walk_cycleGraph_zero_val_bound hn w0; rw [hw0] at hbnd; omega

private lemma mem_equidistantSet_cycleGraph_zero_one_iff {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (z : Fin n) : z ∈ (cycleGraph n).equidistantSet 0 1 ↔ 2 * z.val = n + 1 := by
  have hconn := connected_cycleGraph_of_three_le hn
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · by_contra hne
    by_cases hz0 : z.val = 0
    · obtain rfl : z = 0 := Fin.ext hz0
      have hadj : (cycleGraph n).Adj 0 1 := by simpa using TauCeti.cycleGraph_adj_add_one hn 0
      have hd := hconn.mem_equidistantSet_iff.mp hz
      rw [dist_self, dist_eq_one_iff_adj.mpr hadj] at hd; omega
    · by_cases hle : 2 * z.val ≤ n
      · exact absurd (hconn.mem_equidistantSet_iff.mp hz)
          (ne_of_gt (dist_cycleGraph_zero_one_lt_of_two_mul_le hn (by omega) hle))
      · let z' : Fin n := cycleSwapIso 0 1 z
        have hz'_mem : z' ∈ (cycleGraph n).equidistantSet 0 1 := by
          have himg := (cycleSwapIso (n := n) 0 1).preimage_equidistantSet 0 1
          rw [cycleSwapIso_self_left, cycleSwapIso_self_right, equidistantSet_comm] at himg
          exact Set.ext_iff.mp himg z |>.mpr hz
        have hz'_val : z'.val = n + 1 - z.val := by
          change (0 + 1 - z).val = n + 1 - z.val; rw [zero_add]
          have hsub := Fin.coe_sub_iff_lt.mpr (show (1 : Fin n) < z from
            Fin.lt_def.mpr (by rw [h1]; omega))
          rw [h1] at hsub; omega
        have := z.isLt
        exact absurd (hconn.mem_equidistantSet_iff.mp hz'_mem)
          (ne_of_gt (dist_cycleGraph_zero_one_lt_of_two_mul_le hn (by omega) (by omega)))
  · have hswap : cycleSwapIso 0 1 z = z := by
      ext; change (0 + 1 - z).val = z.val; rw [zero_add]
      have hsub := Fin.coe_sub_iff_lt.mpr (show (1 : Fin n) < z from
        Fin.lt_def.mpr (by rw [h1]; omega))
      rw [h1] at hsub; omega
    rw [mem_equidistantSet]
    have hed := (cycleSwapIso (n := n) 0 1).edist_eq z 0
    rw [hswap, cycleSwapIso_self_left] at hed; exact hed.symm

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` is nicely distance-balanced with index `n / 2`. -/
theorem isNicelyDistanceBalancedWith_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsNicelyDistanceBalancedWith (n / 2) := by
  have hcard_aux : ∀ k : ℕ, 3 ≤ k → ∀ [NeZero k],
      ((cycleGraph k).closerSet 0 1).ncard = k / 2 := by
    intro k hk _
    have hbal := areDistanceBalanced_cycleGraph (n := k) 0 1
    have hsum := (areDistanceBalanced_iff_two_mul_ncard_add_ncard_eq.mp hbal).trans (Nat.card_fin k)
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · have hemp : (cycleGraph (2 * m)).equidistantSet 0 1 = ∅ := by
        ext z
        rw [mem_equidistantSet_cycleGraph_zero_one_iff hk]
        simp only [Set.mem_empty_iff_false, iff_false]
        omega
      rw [hemp, Set.ncard_empty] at hsum
      omega
    · let mid : Fin (2 * m + 1) := ⟨m + 1, by omega⟩
      have hsing : (cycleGraph (2 * m + 1)).equidistantSet 0 1 = {mid} := by
        ext z
        rw [mem_equidistantSet_cycleGraph_zero_one_iff hk, Set.mem_singleton_iff, Fin.ext_iff]
        dsimp [mid]; omega
      rw [hsing, Set.ncard_singleton] at hsum
      omega
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := connected_cycleGraph_of_three_le hn
  have hadj01 : (cycleGraph n).Adj 0 1 := by simpa using TauCeti.cycleGraph_adj_add_one hn 0
  have hcard := hcard_aux n hn
  have hsymm : ((cycleGraph n).closerSet 0 1).ncard = ((cycleGraph n).closerSet 1 0).ncard :=
    areDistanceBalanced_iff_ncard_eq.mp (areDistanceBalanced_cycleGraph 0 1)
  exact isNicelyDistanceBalancedWith_of_isEdgeTransitive hconn (by omega)
    (isEdgeTransitive_cycleGraph hn) hadj01 hcard (hsymm.symm.trans hcard)

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` is nicely distance-balanced. -/
theorem isNicelyDistanceBalanced_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsNicelyDistanceBalanced :=
  (isNicelyDistanceBalancedWith_cycleGraph hn).isNicelyDistanceBalanced

/-- For `3 ≤ n`, `SimpleGraph.cycleGraph n` achieves equality `ndbIndex = diam` (`= n / 2`). -/
theorem ndbIndex_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).ndbIndex = (cycleGraph n).diam := by
  rw [(isNicelyDistanceBalancedWith_cycleGraph hn).ndbIndex_eq, diam_cycleGraph]

end CycleGraph

section BoxProdAndPrism

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Horizontal closer-set decomposition in a Cartesian product `G □ H`: when `H` is connected,
`(G □ H).closerSet (u₁, b) (u₂, b) = G.closerSet u₁ u₂ ×ˢ Set.univ`. -/
theorem closerSet_boxProd_left (hH : H.Connected) (u₁ u₂ : V) (b : W) :
    (G □ H).closerSet (u₁, b) (u₂, b) = G.closerSet u₁ u₂ ×ˢ Set.univ := by
  ext ⟨x, y⟩
  simp only [mem_closerSet, Set.mem_prod, Set.mem_univ, and_true, edist_boxProd]
  exact ENat.add_lt_add_iff_right (edist_ne_top_iff_reachable.mpr (hH y b))

/-- Vertical closer-set decomposition in a Cartesian product `G □ H`: when `G` is connected,
`(G □ H).closerSet (a, v₁) (a, v₂) = Set.univ ×ˢ H.closerSet v₁ v₂`. -/
theorem closerSet_boxProd_right (hG : G.Connected) (a : V) (v₁ v₂ : W) :
    (G □ H).closerSet (a, v₁) (a, v₂) = Set.univ ×ˢ H.closerSet v₁ v₂ := by
  ext ⟨x, y⟩
  simp only [mem_closerSet, Set.mem_prod, Set.mem_univ, true_and, edist_boxProd]
  exact ENat.add_lt_add_iff_left (edist_ne_top_iff_reachable.mpr (hG x a))

/-- Jerebic–Klavžar–Rall product theorem: the Cartesian product `G □ H` of two distance-balanced
simple graphs is distance-balanced. -/
theorem IsDistanceBalanced.boxProd (hG : G.IsDistanceBalanced) (hH : H.IsDistanceBalanced) :
    (G □ H).IsDistanceBalanced := by
  have : Nontrivial V := hG.nontrivial
  obtain ⟨u₁, u₂, hu⟩ := exists_pair_ne V
  obtain ⟨b₀⟩ := hH.connected.nonempty
  have hed : (1 : ℕ∞) ≤ (G □ H).ediam := by
    have hne : (G □ H).edist (u₁, b₀) (u₂, b₀) ≠ 0 := by
      rw [ne_eq, edist_eq_zero_iff]; exact fun h ↦ hu (Prod.mk.inj h).1
    exact Order.one_le_iff_ne_zero.mpr fun h0 ↦
      hne (nonpos_iff_eq_zero.mp (edist_le_ediam.trans_eq h0))
  refine ⟨hG.connected.boxProd hH.connected, le_rfl, hed, fun x y hxy ↦ ?_⟩
  have hadj : (G □ H).Adj x y := edist_eq_one_iff_adj.mp (by simpa using hxy)
  rcases x with ⟨a₁, b₁⟩
  rcases y with ⟨a₂, b₂⟩
  rcases boxProd_adj.mp hadj with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · obtain ⟨e⟩ := hG.areDistanceBalanced (by simpa using edist_eq_one_iff_adj.mpr ha)
    rw [areDistanceBalanced_def, closerSet_boxProd_left hH.connected,
      closerSet_boxProd_left hH.connected]
    exact ⟨(Equiv.Set.prod (G.closerSet a₁ a₂) Set.univ).trans
      ((Equiv.prodCongr e (Equiv.refl _)).trans
        (Equiv.Set.prod (G.closerSet a₂ a₁) Set.univ).symm)⟩
  · obtain ⟨e⟩ := hH.areDistanceBalanced (by simpa using edist_eq_one_iff_adj.mpr hb)
    rw [areDistanceBalanced_def, closerSet_boxProd_right hG.connected,
      closerSet_boxProd_right hG.connected]
    exact ⟨(Equiv.Set.prod Set.univ (H.closerSet b₁ b₂)).trans
      ((Equiv.prodCongr (Equiv.refl _) e).trans
        (Equiv.Set.prod Set.univ (H.closerSet b₂ b₁)).symm)⟩

/-- The triangular prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)` is distance-balanced. -/
theorem isDistanceBalanced_triangularPrism :
    (cycleGraph 3 □ (⊤ : SimpleGraph Bool)).IsDistanceBalanced :=
  (isDistanceBalanced_cycleGraph (by decide)).boxProd isDistanceBalanced_top

/-- The triangular prism `cycleGraph 3 □ (⊤ : SimpleGraph Bool)` is not nicely distance-balanced
(a triangle edge has closer-set cardinality `2`, whereas a prism rung has closer-set cardinality
`3`), strictly separating `IsDistanceBalanced` from `IsNicelyDistanceBalanced`. -/
theorem not_isNicelyDistanceBalanced_triangularPrism :
    ¬ (cycleGraph 3 □ (⊤ : SimpleGraph Bool)).IsNicelyDistanceBalanced := by
  rintro ⟨γ, hγ⟩
  set P := cycleGraph 3 □ (⊤ : SimpleGraph Bool)
  have he₁ : P.Adj (0, false) (1, false) :=
    boxProd_adj_left.mpr (by simpa using TauCeti.cycleGraph_adj_add_one (by decide : 3 ≤ 3) 0)
  have he₂ : P.Adj (0, false) (0, true) := boxProd_adj_right.mpr (by decide)
  have hc₁ : (P.closerSet (0, false) (1, false)).ncard = 2 := by
    rw [closerSet_boxProd_left connected_top, Set.ncard_prod,
      (isNicelyDistanceBalancedWith_cycleGraph (by decide : 3 ≤ 3)).ncard_closerSet_eq
        (boxProd_adj_left.mp he₁),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hc₂ : (P.closerSet (0, false) (0, true)).ncard = 3 := by
    rw [closerSet_boxProd_right (connected_cycleGraph_of_three_le (by decide)), Set.ncard_prod,
      closerSet_top_of_ne (by decide : false ≠ true), Set.ncard_singleton,
      Set.ncard_univ, Nat.card_fin]
  have h1 := hγ.ncard_closerSet_eq he₁
  have h2 := hγ.ncard_closerSet_eq he₂
  omega

end BoxProdAndPrism

end FamiliesAndProducts

/-! ### 4. Diameter-Two Regular Formula, Taylor Graphs, and Diameter-Three Realizations -/

section DiameterTwoAndThree

section DiameterTwoFormula

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Diameter-two closer-set formula: in a connected `k`-regular finite graph `G` with
`G.diam ≤ 2`, every adjacent pair `u ~ v` satisfies
`(G.closerSet u v).ncard + Fintype.card (G.commonNeighbors u v) = k`. -/
theorem ncard_closerSet_add_card_commonNeighbors_of_diam_le_two {k : ℕ}
    (hconn : G.Connected) (hdiam : G.diam ≤ 2) (hreg : G.IsRegularOfDegree k)
    {u v : V} (huv : G.Adj u v) :
    (G.closerSet u v).ncard + Fintype.card (G.commonNeighbors u v) = k := by
  classical
  have : Nonempty V := ⟨u⟩
  have hed_ne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hsub_cn : G.commonNeighbors u v ⊆ G.neighborSet u \ {v} := fun z hz ↦
    ⟨hz.1, fun hzv ↦ G.loopless.irrefl v (hzv ▸ hz.2)⟩
  have hcloser_eq : G.closerSet u v =
      insert u ((G.neighborSet u \ {v}) \ G.commonNeighbors u v) := by
    ext z
    rw [hconn.mem_closerSet_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_sdiff,
      mem_neighborSet, Set.mem_singleton_iff, mem_commonNeighbors]
    refine ⟨fun hlt ↦ ?_, ?_⟩
    · have hzv_le2 : G.dist z v ≤ 2 := (dist_le_diam hed_ne_top).trans hdiam
      have hzu_lt2 : G.dist z u < 2 := by omega
      interval_cases hzu : G.dist z u
      · exact .inl ((hconn z u).dist_eq_zero_iff.mp hzu)
      · have huz : G.Adj u z := (dist_eq_one_iff_adj.mp hzu).symm
        have hzv_ne : z ≠ v := fun h ↦ by subst h; simp at hlt
        have hnvz : ¬ G.Adj v z := fun hvz ↦ by
          rw [dist_eq_one_iff_adj.mpr hvz.symm] at hlt; omega
        exact .inr ⟨⟨huz, hzv_ne⟩, fun ⟨_, hvz⟩ ↦ hnvz hvz⟩
    · rintro (rfl | ⟨⟨huz, hzv⟩, hncn⟩)
      · rw [dist_self, dist_eq_one_iff_adj.mpr huv]; omega
      · rw [dist_eq_one_iff_adj.mpr huz.symm]
        have hnvz : ¬ G.Adj v z := fun hvz ↦ hncn ⟨huz, hvz⟩
        have h0 : G.dist z v ≠ 0 := (hconn z v).dist_eq_zero_iff.not.mpr hzv
        have h1 : G.dist z v ≠ 1 := dist_eq_one_iff_adj.not.mpr (mt Adj.symm hnvz)
        omega
  have hu_notMem : u ∉ (G.neighborSet u \ {v}) \ G.commonNeighbors u v :=
    fun h ↦ G.loopless.irrefl u h.1.1
  have hcard_nb : (G.neighborSet u).ncard = k := by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree, hreg u]
  have hcard_cn : (G.commonNeighbors u v).ncard = Fintype.card (G.commonNeighbors u v) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  have hcn_le : (G.commonNeighbors u v).ncard ≤ (G.neighborSet u \ {v}).ncard :=
    Set.ncard_le_ncard hsub_cn
  have hv_mem : ({v} : Set V) ⊆ G.neighborSet u := Set.singleton_subset_iff.mpr huv
  have h1_le_k : 1 ≤ k := by
    rw [← hcard_nb, ← Set.ncard_singleton v]; exact Set.ncard_le_ncard hv_mem
  rw [hcloser_eq, Set.ncard_insert_of_notMem hu_notMem, Set.ncard_sdiff hsub_cn,
    Set.ncard_sdiff hv_mem, Set.ncard_singleton, hcard_nb, ← hcard_cn]
  rw [Set.ncard_sdiff hv_mem, Set.ncard_singleton, hcard_nb] at hcn_le
  omega

/-- Every connected `(v₀, k, l)`-edge-regular graph of diameter `2` is nicely distance-balanced
with index `k - l`. -/
theorem isNicelyDistanceBalancedWith_of_diam_eq_two_of_isEdgeRegularWith {v₀ k l : ℕ}
    (hconn : G.Connected) (hdiam : G.diam = 2) (her : G.IsEdgeRegularWith v₀ k l) :
    G.IsNicelyDistanceBalancedWith (k - l) := by
  have : Nonempty V := her.nonempty
  obtain ⟨u₀, w₀, huw₀⟩ := G.exists_dist_eq_diam
  have hne : u₀ ≠ w₀ := fun h ↦ by subst h; simp [hdiam] at huw₀
  obtain ⟨p⟩ := hconn u₀ w₀
  have hadj₀ : G.Adj u₀ p.snd := p.adj_snd (Walk.not_nil_of_ne hne)
  have hsum₀ := ncard_closerSet_add_card_commonNeighbors_of_diam_le_two
    hconn hdiam.le her.regular hadj₀
  rw [her.card_commonNeighbors_eq hadj₀] at hsum₀
  have hpos₀ : 1 ≤ (G.closerSet u₀ p.snd).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₀, self_mem_closerSet_of_ne hadj₀.ne⟩
  refine isNicelyDistanceBalancedWith_iff_diam.mpr ⟨hconn, by omega, by omega, fun x y hxy ↦ ?_⟩
  have hsum := ncard_closerSet_add_card_commonNeighbors_of_diam_le_two
    hconn hdiam.le her.regular hxy
  rw [her.card_commonNeighbors_eq hxy] at hsum
  omega

/-- Converse at diameter `2`: if a `k`-regular graph `G` of diameter `2` is nicely
distance-balanced with index `γ`, then `γ ≤ k` and `G` is `(Fintype.card V, k, k - γ)`-edge-regular.
-/
theorem isEdgeRegularWith_of_diam_eq_two_of_isNicelyDistanceBalancedWith {k γ : ℕ}
    (hdiam : G.diam = 2) (hreg : G.IsRegularOfDegree k)
    (hndb : G.IsNicelyDistanceBalancedWith γ) :
    γ ≤ k ∧ G.IsEdgeRegularWith (Fintype.card V) k (k - γ) := by
  have : Nonempty V := hndb.connected.nonempty
  obtain ⟨x₀, y₀, hxy₀⟩ := hndb.exists_adj
  have hsum₀ := ncard_closerSet_add_card_commonNeighbors_of_diam_le_two
    hndb.connected hdiam.le hreg hxy₀
  rw [hndb.ncard_closerSet_eq hxy₀] at hsum₀
  refine ⟨by omega, rfl, Fintype.card_pos, hreg, fun x y hxy ↦ ?_⟩
  have hsum := ncard_closerSet_add_card_commonNeighbors_of_diam_le_two
    hndb.connected hdiam.le hreg hxy
  rw [hndb.ncard_closerSet_eq hxy] at hsum
  omega

end DiameterTwoFormula

section DiamThreeExamples

/-- Exact diameter of the $3$-cube `hypercubeGraph 3`: equals `3`. -/
@[simp]
theorem diam_hypercubeGraph_three : (hypercubeGraph 3).diam = 3 := by
  have hed : (hypercubeGraph 3).ediam = 3 := by
    refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) ?_
    · rw [edist_hypercubeGraph]
      exact Nat.cast_le.mpr ((hammingDist_le_card_fintype).trans_eq (Fintype.card_fin 3))
    · have h3 : (hypercubeGraph 3).edist (fun _ ↦ false) (fun _ ↦ true) = 3 := by
        rw [edist_hypercubeGraph]; decide
      exact h3 ▸ edist_le_ediam
  rw [diam, hed]; rfl

/-- The $3$-cube `hypercubeGraph 3` is $3$-regular. -/
theorem isRegularOfDegree_hypercubeGraph_three : (hypercubeGraph 3).IsRegularOfDegree 3 :=
  isRegularOfDegree_hypercubeGraph 3

/-- The $3$-cube `hypercubeGraph 3` is nicely distance-balanced with index `4`. -/
theorem isNicelyDistanceBalancedWith_hypercubeGraph_three :
    (hypercubeGraph 3).IsNicelyDistanceBalancedWith 4 := by
  refine isNicelyDistanceBalancedWith_iff_diam.mpr
    ⟨connected_hypercubeGraph 3, by decide, by rw [diam_hypercubeGraph_three]; decide,
      fun x y hxy ↦ ?_⟩
  obtain ⟨i, rfl⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hxy
  have hcl : (hypercubeGraph 3).closerSet x (Function.update x i (!x i)) =
      {w : Fin 3 → Bool | w i = x i} := by
    ext w
    rw [(connected_hypercubeGraph 3).mem_closerSet_iff, dist_hypercubeGraph, dist_hypercubeGraph]
    revert x w i; decide
  have hfin : ({w : Fin 3 → Bool | w i = x i} : Set (Fin 3 → Bool)) =
      ↑(Finset.univ.filter fun w : Fin 3 → Bool ↦ w i = x i) := by ext; simp
  have hcard : ∀ (b : Bool) (j : Fin 3),
      (Finset.univ.filter fun w : Fin 3 → Bool ↦ w j = b).card = 4 := by decide
  rw [hcl, hfin, Set.ncard_coe_finset]
  exact hcard (x i) i

/-- Exact `ndbIndex` of `hypercubeGraph 3`: equals `4`. -/
@[simp]
theorem ndbIndex_hypercubeGraph_three : (hypercubeGraph 3).ndbIndex = 4 :=
  isNicelyDistanceBalancedWith_hypercubeGraph_three.ndbIndex_eq

private lemma edist_icosahedronGraph_le_three (u v : Fin 12) :
    icosahedronGraph.edist u v ≤ 3 := by
  have hex : ∀ a b : Fin 12, a = b ∨ icosahedronGraph.Adj a b ∨
      (∃ m : Fin 12, icosahedronGraph.Adj a m ∧ icosahedronGraph.Adj m b) ∨
      (∃ m₁ m₂ : Fin 12, icosahedronGraph.Adj a m₁ ∧ icosahedronGraph.Adj m₁ m₂ ∧
        icosahedronGraph.Adj m₂ b) := by decide
  rcases hex u v with rfl | h1 | ⟨m, hm1, hm2⟩ | ⟨m₁, m₂, h1, h2, h3⟩
  · simp
  · exact (edist_eq_one_iff_adj.mpr h1).le.trans (by decide)
  · have hlen : (Walk.cons hm1 (Walk.cons hm2 .nil)).length = 2 := rfl
    exact (Walk.cons hm1 (Walk.cons hm2 .nil)).edist_le.trans (by rw [hlen]; decide)
  · simpa [Walk.length] using (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil))).edist_le

private lemma edist_icosahedronGraph_eq (u v : Fin 12) :
    icosahedronGraph.edist u v =
      if u = v then 0 else if icosahedronGraph.Adj u v then 1 else
        if ∃ m : Fin 12, icosahedronGraph.Adj u m ∧ icosahedronGraph.Adj m v then 2 else 3 := by
  split_ifs with h0 h1 h2
  · subst h0; simp
  · exact edist_eq_one_iff_adj.mpr h1
  · obtain ⟨m, hm1, hm2⟩ := h2
    have hle : icosahedronGraph.edist u v ≤ 2 :=
      SimpleGraph.edist_triangle.trans_eq
        (by rw [edist_eq_one_iff_adj.mpr hm1, edist_eq_one_iff_adj.mpr hm2]; rfl)
    cases hd : icosahedronGraph.edist u v with
    | top => simp [hd] at hle
    | coe n =>
      have : n ≠ 0 := fun hn ↦ h0 (edist_eq_zero_iff.mp (by rw [hd, hn]; rfl))
      have : n ≠ 1 := fun hn ↦ h1 (edist_eq_one_iff_adj.mp (by rw [hd, hn]; rfl))
      have : n ≤ 2 := Nat.cast_le.mp (hd ▸ hle)
      exact congrArg Nat.cast (by omega : n = 2)
  · refine le_antisymm (edist_icosahedronGraph_le_three u v) ?_
    have hgt : (2 : ℕ∞) < icosahedronGraph.edist u v :=
      two_lt_edist_iff.mpr ⟨h0, h1,
        Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ h2 ⟨m, hm.1, hm.2.symm⟩⟩
    cases hd : icosahedronGraph.edist u v with
    | top => decide
    | coe n =>
      have : 2 < n := Nat.cast_lt.mp (hd ▸ hgt)
      exact_mod_cast (by omega : 3 ≤ n)

/-- Exact diameter of `icosahedronGraph`: equals `3`. -/
@[simp]
theorem diam_icosahedronGraph : icosahedronGraph.diam = 3 := by
  have hed : icosahedronGraph.ediam = 3 := by
    refine le_antisymm (ediam_le_of_edist_le edist_icosahedronGraph_le_three) ?_
    have h3 : icosahedronGraph.edist (10 : Fin 12) 11 = 3 := by
      rw [edist_icosahedronGraph_eq]; decide
    exact h3 ▸ edist_le_ediam
  rw [diam, hed]; rfl

/-- The icosahedral graph `icosahedronGraph` is nicely distance-balanced with index `4`. -/
theorem isNicelyDistanceBalancedWith_icosahedronGraph :
    icosahedronGraph.IsNicelyDistanceBalancedWith 4 := by
  have hadj01 : icosahedronGraph.Adj 0 1 := by decide
  have hc01 : icosahedronGraph.closerSet 0 1 = {(0 : Fin 12), 4, 5, 9} := by
    ext w
    rw [mem_closerSet, edist_icosahedronGraph_eq w 0, edist_icosahedronGraph_eq w 1]
    revert w; decide
  have hc10 : icosahedronGraph.closerSet 1 0 = {(1 : Fin 12), 2, 7, 8} := by
    ext w
    rw [mem_closerSet, edist_icosahedronGraph_eq w 1, edist_icosahedronGraph_eq w 0]
    revert w; decide
  have hcard01 : (icosahedronGraph.closerSet 0 1).ncard = 4 := by
    rw [hc01, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  have hcard10 : (icosahedronGraph.closerSet 1 0).ncard = 4 := by
    rw [hc10, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_pair (by decide)]
  exact isNicelyDistanceBalancedWith_of_isEdgeTransitive connected_icosahedronGraph (by decide)
    isEdgeTransitive_icosahedronGraph hadj01 hcard01 hcard10

/-- Exact `ndbIndex` of `icosahedronGraph`: equals `4`. -/
@[simp]
theorem ndbIndex_icosahedronGraph : icosahedronGraph.ndbIndex = 4 :=
  isNicelyDistanceBalancedWith_icosahedronGraph.ndbIndex_eq

/-! #### The cuboctahedron `(hypercubeGraph 3).lineGraph` -/

/-- Computable decidability of adjacency in `(SimpleGraph.hypercubeGraph n).lineGraph`. -/
scoped instance instDecidableRelLineGraphHypercubeGraphAdj (n : ℕ) :
    DecidableRel (hypercubeGraph n).lineGraph.Adj :=
  fun e₁ e₂ ↦ decidable_of_iff
    (e₁ ≠ e₂ ∧ ∃ v : Fin n → Bool, v ∈ (e₁ : Sym2 _) ∧ v ∈ (e₂ : Sym2 _))
    lineGraph_adj_iff_exists.symm

private abbrev q3Origin : Fin 3 → Bool := fun _ ↦ false

private def q3BaseEdge0 : (hypercubeGraph 3).edgeSet :=
  ⟨s(q3Origin, Function.update q3Origin 0 true),
    adj_hypercubeGraph_update q3Origin 0 (by decide)⟩

private def q3BaseEdge1 : (hypercubeGraph 3).edgeSet :=
  ⟨s(q3Origin, Function.update q3Origin 1 true),
    adj_hypercubeGraph_update q3Origin 1 (by decide)⟩

private def q3OppEdge : (hypercubeGraph 3).edgeSet :=
  ⟨s((![false, true, true] : Fin 3 → Bool), ![true, true, true]), by decide⟩

private def q3Aut (π : Fin 3 ≃ Fin 3) (x : Fin 3 → Bool) :
    hypercubeGraph 3 ≃g hypercubeGraph 3 where
  toFun w k := xor (w (π.symm k)) (x (π.symm k))
  invFun w i := xor (w (π i)) (x i)
  left_inv w := by ext i; simp
  right_inv w := by ext k; simp
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, hypercubeGraph_adj]
    refine ⟨fun ⟨k, hk, hrest⟩ ↦ ⟨π.symm k, fun heq ↦ hk (by rw [heq]), fun j hj ↦ ?_⟩,
      fun ⟨i, hi, hrest⟩ ↦ ⟨π i, ?_, fun k hk ↦ ?_⟩⟩
    · have := hrest (π j) (fun heq ↦ hj (by simpa using congrArg π.symm heq))
      simpa using congrArg (fun t ↦ xor t (x j)) this
    · simpa using fun heq : xor (a i) (x i) = xor (b i) (x i) ↦
        hi (by simpa using congrArg (fun t ↦ xor t (x i)) heq)
    · have := hrest (π.symm k) (fun heq ↦ hk (by simpa using congrArg π heq))
      simp [this]

private lemma exists_perm_fin3_eq {i j : Fin 3} (hij : i ≠ j) :
    ∃ π : Fin 3 ≃ Fin 3, π i = 0 ∧ π j = 1 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
  · exact absurd rfl hij
  · exact ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 2), by decide, by decide⟩
  · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
  · exact absurd rfl hij

private lemma q3_edge_eq_update {e : (hypercubeGraph 3).edgeSet} {x : Fin 3 → Bool}
    (hx : x ∈ (e : Sym2 (Fin 3 → Bool))) :
    ∃ i : Fin 3, (e : Sym2 (Fin 3 → Bool)) = s(x, Function.update x i (!x i)) := by
  rcases e with ⟨se, hse⟩
  induction se using Sym2.ind with | _ a b =>
  have hab : (hypercubeGraph 3).Adj a b := hse
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · obtain ⟨i, hi⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hab
    exact ⟨i, congrArg (s(x, ·)) hi⟩
  · obtain ⟨i, hi⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hab.symm
    exact ⟨i, Sym2.eq_swap.trans (congrArg (s(x, ·)) hi)⟩

private lemma q3_arc_transitive {e₁ e₂ : (hypercubeGraph 3).edgeSet}
    (hadj : (hypercubeGraph 3).lineGraph.Adj e₁ e₂) :
    ∃ φ : (hypercubeGraph 3).lineGraph ≃g (hypercubeGraph 3).lineGraph,
      φ e₁ = q3BaseEdge0 ∧ φ e₂ = q3BaseEdge1 := by
  obtain ⟨hne, x, hx1, hx2⟩ := lineGraph_adj_iff_exists.mp hadj
  obtain ⟨i, hi⟩ := q3_edge_eq_update hx1
  obtain ⟨j, hj⟩ := q3_edge_eq_update hx2
  have hij : i ≠ j := fun heq ↦ hne (Subtype.ext (hi.trans (heq ▸ hj.symm)))
  obtain ⟨π, hπi, hπj⟩ := exists_perm_fin3_eq hij
  let σ := q3Aut π x
  have hσx : σ x = q3Origin := by ext k; simp [σ, q3Aut, q3Origin]
  have hσupd : ∀ r : Fin 3,
      σ (Function.update x r (!x r)) = Function.update q3Origin (π r) true := by
    intro r; ext k
    change xor (Function.update x r (!x r) (π.symm k)) (x (π.symm k)) =
      Function.update q3Origin (π r) true k
    by_cases hk : π.symm k = r
    · subst hk; simp [Function.update_self]
    · have hkr : k ≠ π r := fun h ↦ hk (by simpa using congrArg π.symm h)
      simp [Function.update_of_ne hk, Function.update_of_ne hkr, q3Origin]
  refine ⟨σ.lineGraph, ?_, ?_⟩
  · apply Subtype.ext
    change Sym2.map σ (e₁ : Sym2 _) = (q3BaseEdge0 : Sym2 _)
    rw [hi]
    change s(σ x, σ (Function.update x i (!x i))) = _
    rw [hσx, hσupd i, hπi]; rfl
  · apply Subtype.ext
    change Sym2.map σ (e₂ : Sym2 _) = (q3BaseEdge1 : Sym2 _)
    rw [hj]
    change s(σ x, σ (Function.update x j (!x j))) = _
    rw [hσx, hσupd j, hπj]; rfl

private lemma q3_vertex_transitive (e : (hypercubeGraph 3).edgeSet) :
    ∃ φ : (hypercubeGraph 3).lineGraph ≃g (hypercubeGraph 3).lineGraph, φ e = q3BaseEdge0 := by
  rcases e with ⟨se, hse⟩
  induction se using Sym2.ind with | _ x y =>
  obtain ⟨i, hi⟩ := q3_edge_eq_update (e := ⟨s(x, y), hse⟩) (Sym2.mem_mk_left x y)
  change s(x, y) = s(x, Function.update x i (!x i)) at hi
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by fin_cases i <;> decide
  have hj_adj : (hypercubeGraph 3).Adj x (Function.update x j (!x j)) :=
    adj_hypercubeGraph_update x j (Bool.not_ne_self _)
  let e₂ : (hypercubeGraph 3).edgeSet := ⟨s(x, Function.update x j (!x j)), hj_adj⟩
  have hne : (⟨s(x, y), hse⟩ : (hypercubeGraph 3).edgeSet) ≠ e₂ := by
    intro heq
    have hmem : Function.update x i (!x i) ∈ (e₂ : Sym2 _) := by
      have hval : s(x, y) = (e₂ : Sym2 _) := congrArg Subtype.val heq
      rw [← hval, hi]; exact Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h2
    · have := congrFun h1 i; simp at this
    · have := congrFun h2 i; simp [Function.update_of_ne hij] at this
  have hadj : (hypercubeGraph 3).lineGraph.Adj ⟨s(x, y), hse⟩ e₂ :=
    lineGraph_adj_iff_exists.mpr ⟨hne, x, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  obtain ⟨φ, hφ, _⟩ := q3_arc_transitive hadj
  exact ⟨φ, hφ⟩

/-- The line graph `(hypercubeGraph 3).lineGraph` (the cuboctahedron) is $4$-regular. -/
theorem isRegularOfDegree_lineGraph_hypercubeGraph_three :
    (hypercubeGraph 3).lineGraph.IsRegularOfDegree 4 := by
  have hdeg0 : (hypercubeGraph 3).lineGraph.degree q3BaseEdge0 = 4 := by decide
  intro e
  obtain ⟨φ, hφ⟩ := q3_vertex_transitive e
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  have himg : φ '' (hypercubeGraph 3).lineGraph.neighborSet e =
      (hypercubeGraph 3).lineGraph.neighborSet (φ e) := by
    ext z
    simp only [Set.mem_image, mem_neighborSet]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ φ.map_adj_iff.mpr hw,
      fun hz ↦ ⟨φ.symm z, φ.map_adj_iff.mp ((φ.apply_symm_apply z).symm ▸ hz),
        φ.apply_symm_apply z⟩⟩
  rw [← Set.ncard_image_of_injective _ φ.injective, himg, hφ,
    ← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree, hdeg0]

private lemma edist_lineGraph_q3BaseEdge0_le_three (e : (hypercubeGraph 3).edgeSet) :
    (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 e ≤ 3 := by
  rcases e with ⟨se, hse⟩
  induction se using Sym2.ind with | _ a b =>
  by_cases heq0 : (⟨s(a, b), hse⟩ : (hypercubeGraph 3).edgeSet) = q3BaseEdge0
  · simp [heq0]
  have hstep1 : ∀ w : Fin 3 → Bool, w ∈ (s(a, b) : Sym2 _) → w 1 = false → w 2 = false →
      (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 ⟨s(a, b), hse⟩ ≤ 1 := by
    intro w hw hw1 hw2
    have hw_mem0 : w ∈ (q3BaseEdge0 : Sym2 _) := by
      have hdec : ∀ w : Fin 3 → Bool, w 1 = false → w 2 = false →
          w = q3Origin ∨ w = Function.update q3Origin 0 true := by decide
      simpa [q3BaseEdge0] using hdec w hw1 hw2
    exact (edist_eq_one_iff_adj.mpr
      (lineGraph_adj_iff_exists.mpr ⟨Ne.symm heq0, w, hw_mem0, hw⟩)).le
  by_cases ha0 : a 1 = false ∧ a 2 = false
  · exact (hstep1 a (Sym2.mem_mk_left a b) ha0.1 ha0.2).trans (by decide)
  by_cases hb0 : b 1 = false ∧ b 2 = false
  · exact (hstep1 b (Sym2.mem_mk_right a b) hb0.1 hb0.2).trans (by decide)
  have hstep2 : ∀ w : Fin 3 → Bool, w ∈ (s(a, b) : Sym2 _) → (w 1 = false ∨ w 2 = false) →
      (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 ⟨s(a, b), hse⟩ ≤ 2 := by
    intro w hw hfalse
    let w' : Fin 3 → Bool := fun k ↦ if k = 0 then w 0 else false
    have hw_ne : ¬ (w 1 = false ∧ w 2 = false) := fun h ↦ by
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ha0 h
      · exact hb0 h
    have hadj_ww' : (hypercubeGraph 3).Adj w' w := by
      have hdec : ∀ u : Fin 3 → Bool, (u 1 = false ∨ u 2 = false) →
          ¬ (u 1 = false ∧ u 2 = false) →
          (hypercubeGraph 3).Adj (fun k ↦ if k = 0 then u 0 else false) u := by decide
      exact hdec w hfalse hw_ne
    let mid : (hypercubeGraph 3).edgeSet := ⟨s(w', w), hadj_ww'⟩
    have hm1 : (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 mid ≤ 1 := by
      by_cases hm0 : mid = q3BaseEdge0
      · simp [hm0]
      · have hw'_mem0 : w' ∈ (q3BaseEdge0 : Sym2 _) := by
          have hdec : ∀ b0 : Bool, (fun k : Fin 3 ↦ if k = 0 then b0 else false) = q3Origin ∨
              (fun k : Fin 3 ↦ if k = 0 then b0 else false) =
                Function.update q3Origin 0 true := by decide
          simpa [q3BaseEdge0, w'] using hdec (w 0)
        exact (edist_eq_one_iff_adj.mpr
          (lineGraph_adj_iff_exists.mpr ⟨Ne.symm hm0, w', hw'_mem0, Sym2.mem_mk_left _ _⟩)).le
    have hm2 : (hypercubeGraph 3).lineGraph.edist mid ⟨s(a, b), hse⟩ ≤ 1 := by
      by_cases hme : mid = ⟨s(a, b), hse⟩
      · simp [hme]
      · exact (edist_eq_one_iff_adj.mpr
          (lineGraph_adj_iff_exists.mpr ⟨hme, w, Sym2.mem_mk_right _ _, hw⟩)).le
    calc (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 ⟨s(a, b), hse⟩
        ≤ (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 mid +
            (hypercubeGraph 3).lineGraph.edist mid ⟨s(a, b), hse⟩ := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add hm1 hm2
      _ = 2 := by decide
  by_cases ha1 : a 1 = false ∨ a 2 = false
  · exact (hstep2 a (Sym2.mem_mk_left a b) ha1).trans (by decide)
  by_cases hb1 : b 1 = false ∨ b 2 = false
  · exact (hstep2 b (Sym2.mem_mk_right a b) hb1).trans (by decide)
  have heq_opp : (⟨s(a, b), hse⟩ : (hypercubeGraph 3).edgeSet) = q3OppEdge := by
    apply Subtype.ext
    change s(a, b) = s((![false, true, true] : Fin 3 → Bool), ![true, true, true])
    have ha1t : a 1 = true := Bool.eq_true_of_not_eq_false fun h ↦ ha1 (.inl h)
    have ha2t : a 2 = true := Bool.eq_true_of_not_eq_false fun h ↦ ha1 (.inr h)
    have hb1t : b 1 = true := Bool.eq_true_of_not_eq_false fun h ↦ hb1 (.inl h)
    have hb2t : b 2 = true := Bool.eq_true_of_not_eq_false fun h ↦ hb1 (.inr h)
    have hab_ne : a ≠ b := (show (hypercubeGraph 3).Adj a b from hse).ne
    have ha0_ne : a 0 ≠ b 0 := fun h0 ↦ hab_ne (funext fun k ↦ by
      fin_cases k
      · exact h0
      · exact ha1t.trans hb1t.symm
      · exact ha2t.trans hb2t.symm)
    cases h0 : a 0
    · have hb0t : b 0 = true := by cases hb : b 0 <;> simp_all
      have ha_eq : a = ![false, true, true] := funext fun k ↦ by fin_cases k <;> simp_all
      have hb_eq : b = ![true, true, true] := funext fun k ↦ by fin_cases k <;> simp_all
      rw [ha_eq, hb_eq]
    · have hb0f : b 0 = false := by cases hb : b 0 <;> simp_all
      have ha_eq : a = ![true, true, true] := funext fun k ↦ by fin_cases k <;> simp_all
      have hb_eq : b = ![false, true, true] := funext fun k ↦ by fin_cases k <;> simp_all
      rw [ha_eq, hb_eq, Sym2.eq_swap]
  rw [heq_opp]
  let m₂ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![false, true, false] : Fin 3 → Bool), ![false, true, true]), by decide⟩
  have h01 : (hypercubeGraph 3).lineGraph.Adj q3BaseEdge0 q3BaseEdge1 := by decide
  have h12 : (hypercubeGraph 3).lineGraph.Adj q3BaseEdge1 m₂ := by decide
  have h23 : (hypercubeGraph 3).lineGraph.Adj m₂ q3OppEdge := by decide
  simpa [Walk.length] using (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 .nil))).edist_le

private lemma connected_lineGraph_hypercubeGraph_three :
    (hypercubeGraph 3).lineGraph.Connected := by
  have : Nonempty (hypercubeGraph 3).edgeSet := ⟨q3BaseEdge0⟩
  refine Connected.mk fun e₁ e₂ ↦ ?_
  have hle : (hypercubeGraph 3).lineGraph.edist e₁ e₂ ≤ 6 := by
    calc (hypercubeGraph 3).lineGraph.edist e₁ e₂
        ≤ (hypercubeGraph 3).lineGraph.edist e₁ q3BaseEdge0 +
            (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 e₂ := SimpleGraph.edist_triangle
      _ ≤ 3 + 3 := add_le_add
          (SimpleGraph.edist_comm.trans_le (edist_lineGraph_q3BaseEdge0_le_three e₁))
          (edist_lineGraph_q3BaseEdge0_le_three e₂)
      _ = 6 := by decide
  exact edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by decide) hle)

private lemma edist_lineGraph_q3BaseEdge0_q3OppEdge :
    (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 q3OppEdge = 3 := by
  have hle := edist_lineGraph_q3BaseEdge0_le_three q3OppEdge
  have hgt : (2 : ℕ∞) < (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 q3OppEdge := by
    refine two_lt_edist_iff.mpr ⟨by decide, by decide,
      Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_⟩
    rcases w with ⟨sw, hsw⟩
    induction sw using Sym2.ind with | _ p q =>
    rcases lineGraph_adj_iff_exists.mp hw.1 with ⟨_, v₁, hu1, hu2⟩
    rcases lineGraph_adj_iff_exists.mp hw.2 with ⟨_, v₂, hk1, hk2⟩
    have hv1 : v₁ 1 = false ∧ v₁ 2 = false := by
      have hdec : ∀ u : Fin 3 → Bool, u ∈ (q3BaseEdge0 : Sym2 _) →
          u 1 = false ∧ u 2 = false := by decide
      exact hdec v₁ hu1
    have hv2 : v₂ 1 = true ∧ v₂ 2 = true := by
      have hdec : ∀ u : Fin 3 → Bool, u ∈ (q3OppEdge : Sym2 _) →
          u 1 = true ∧ u 2 = true := by decide
      exact hdec v₂ hk1
    have hpq : (hypercubeGraph 3).Adj p q := hsw
    have hv12_adj : (hypercubeGraph 3).Adj v₁ v₂ := by
      rcases Sym2.mem_iff.mp hu2 with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hk2 with rfl | rfl
      · rw [hv1.1] at hv2; exact Bool.noConfusion hv2.1
      · exact hpq
      · exact hpq.symm
      · rw [hv1.1] at hv2; exact Bool.noConfusion hv2.1
    obtain ⟨i, _, hrest⟩ := hypercubeGraph_adj.mp hv12_adj
    fin_cases i
    · have h1 := hrest 1 (by decide); rw [hv1.1, hv2.1] at h1; exact Bool.noConfusion h1
    · have h2 := hrest 2 (by decide); rw [hv1.2, hv2.2] at h2; exact Bool.noConfusion h2
    · have h1 := hrest 1 (by decide); rw [hv1.1, hv2.1] at h1; exact Bool.noConfusion h1
  cases hd : (hypercubeGraph 3).lineGraph.edist q3BaseEdge0 q3OppEdge with
  | top => simp [hd] at hle
  | coe n =>
    have hn1 : 2 < n := Nat.cast_lt.mp (hd ▸ hgt)
    have hn2 : n ≤ 3 := Nat.cast_le.mp (hd ▸ hle)
    exact congrArg Nat.cast (by omega : n = 3)

/-- Exact diameter of `(hypercubeGraph 3).lineGraph`: equals `3`. -/
@[simp]
theorem diam_lineGraph_hypercubeGraph_three : (hypercubeGraph 3).lineGraph.diam = 3 := by
  have hed : (hypercubeGraph 3).lineGraph.ediam = 3 := by
    refine le_antisymm (ediam_le_of_edist_le fun e₁ e₂ ↦ ?_) ?_
    · obtain ⟨φ, hφ⟩ := q3_vertex_transitive e₁
      rw [← φ.edist_eq, hφ]
      exact edist_lineGraph_q3BaseEdge0_le_three (φ e₂)
    · exact edist_lineGraph_q3BaseEdge0_q3OppEdge ▸ edist_le_ediam
  rw [diam, hed]; rfl

/-- The line graph `(hypercubeGraph 3).lineGraph` is nicely distance-balanced with index `4`. -/
theorem isNicelyDistanceBalancedWith_lineGraph_hypercubeGraph_three :
    (hypercubeGraph 3).lineGraph.IsNicelyDistanceBalancedWith 4 := by
  let L := (hypercubeGraph 3).lineGraph
  have hconn : L.Connected := connected_lineGraph_hypercubeGraph_three
  have hcard12 : Nat.card (hypercubeGraph 3).edgeSet = 12 := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
    exact card_edgeFinset_hypercubeGraph 3
  let swapAut : L ≃g L := (q3Aut (Equiv.swap 0 1) q3Origin).lineGraph
  have hswap01 : swapAut q3BaseEdge0 = q3BaseEdge1 := by
    apply Subtype.ext; decide
  have hswap10 : swapAut q3BaseEdge1 = q3BaseEdge0 := by
    apply Subtype.ext; decide
  have hbal01 : L.AreDistanceBalanced q3BaseEdge0 q3BaseEdge1 :=
    areDistanceBalanced_of_iso_swap swapAut hswap01 hswap10
  have hsum := (areDistanceBalanced_iff_two_mul_ncard_add_ncard_eq.mp hbal01).trans hcard12
  let c₁ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![true, false, false] : Fin 3 → Bool), ![true, true, false]), by decide⟩
  let c₂ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![true, false, false] : Fin 3 → Bool), ![true, false, true]), by decide⟩
  let c₃ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![true, false, true] : Fin 3 → Bool), ![true, true, true]), by decide⟩
  let q₁ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![false, false, false] : Fin 3 → Bool), ![false, false, true]), by decide⟩
  let q₂ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![true, true, false] : Fin 3 → Bool), ![true, true, true]), by decide⟩
  let q₃ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![false, false, true] : Fin 3 → Bool), ![true, false, true]), by decide⟩
  let q₄ : (hypercubeGraph 3).edgeSet :=
    ⟨s((![false, false, true] : Fin 3 → Bool), ![false, true, true]), by decide⟩
  have two_le_edist : ∀ a b : (hypercubeGraph 3).edgeSet, a ≠ b → ¬ L.Adj a b →
      2 ≤ L.edist a b := fun a b hne hnadj ↦ by
    cases hd : L.edist a b with
    | top => decide
    | coe n =>
      have h0 : n ≠ 0 := fun hn ↦ hne (edist_eq_zero_iff.mp (by rw [hd, hn]; rfl))
      have h1 : n ≠ 1 := fun hn ↦ hnadj (edist_eq_one_iff_adj.mp (by rw [hd, hn]; rfl))
      exact_mod_cast (by omega : 2 ≤ n)
  have edist_le_two_of_mid : ∀ a m b : (hypercubeGraph 3).edgeSet, L.Adj a m → L.Adj m b →
      L.edist a b ≤ 2 := fun a m b h1 h2 ↦
    SimpleGraph.edist_triangle.trans_eq
      (by rw [edist_eq_one_iff_adj.mpr h1, edist_eq_one_iff_adj.mpr h2]; rfl)
  have hc_sub : ({q3BaseEdge0, c₁, c₂, c₃} : Set (hypercubeGraph 3).edgeSet) ⊆
      L.closerSet q3BaseEdge0 q3BaseEdge1 := by
    intro e he; rw [mem_closerSet]
    rcases he with rfl | rfl | rfl | rfl
    · rw [edist_self, edist_eq_one_iff_adj.mpr (by decide)]; decide
    · rw [edist_eq_one_iff_adj.mpr (by decide)]
      exact (by decide : (1 : ℕ∞) < 2).trans_le (two_le_edist _ _ (by decide) (by decide))
    · rw [edist_eq_one_iff_adj.mpr (by decide)]
      exact (by decide : (1 : ℕ∞) < 2).trans_le (two_le_edist _ _ (by decide) (by decide))
    · let rot : L ≃g L := (q3Aut ((Equiv.swap 0 1).trans (Equiv.swap 1 2)) q3Origin).lineGraph
      have hrot1 : rot q3BaseEdge1 = q3BaseEdge0 := Subtype.ext (by decide)
      have hrot3 : rot c₃ = q3OppEdge := Subtype.ext (by decide)
      have hd1 : L.edist c₃ q3BaseEdge1 = 3 := by
        rw [← rot.edist_eq, hrot3, hrot1, SimpleGraph.edist_comm,
          edist_lineGraph_q3BaseEdge0_q3OppEdge]
      rw [hd1]; exact (edist_le_two_of_mid c₃ c₂ q3BaseEdge0 (by decide) (by decide)).trans_lt
        (by decide)
  have hd_q3 : L.edist q₃ q3BaseEdge0 = 2 ∧ L.edist q₃ q3BaseEdge1 = 2 :=
    ⟨le_antisymm (edist_le_two_of_mid q₃ q₁ _ (by decide) (by decide))
        (two_le_edist _ _ (by decide) (by decide)),
      le_antisymm (edist_le_two_of_mid q₃ q₁ _ (by decide) (by decide))
        (two_le_edist _ _ (by decide) (by decide))⟩
  have hq_sub : ({q₁, q₂, q₃, q₄} : Set (hypercubeGraph 3).edgeSet) ⊆
      L.equidistantSet q3BaseEdge0 q3BaseEdge1 := by
    intro e he; rw [mem_equidistantSet]
    rcases he with rfl | rfl | rfl | rfl
    · have hfix : swapAut q₁ = q₁ := Subtype.ext (by decide)
      exact (swapAut.edist_eq _ _).symm.trans (by rw [hfix, hswap01])
    · have hfix : swapAut q₂ = q₂ := Subtype.ext (by decide)
      exact (swapAut.edist_eq _ _).symm.trans (by rw [hfix, hswap01])
    · exact hd_q3.1.trans hd_q3.2.symm
    · have hswap34 : swapAut q₃ = q₄ := Subtype.ext (by decide)
      calc L.edist q₄ q3BaseEdge0 = L.edist (swapAut q₃) (swapAut q3BaseEdge1) := by
            rw [hswap34, hswap10]
        _ = L.edist q₃ q3BaseEdge0 := (swapAut.edist_eq _ _).trans (hd_q3.2.trans hd_q3.1.symm)
        _ = L.edist q₄ q3BaseEdge1 := (swapAut.edist_eq _ _).symm.trans (by rw [hswap34, hswap01])
  have ncard4 : ∀ (a b c d : (hypercubeGraph 3).edgeSet),
      a ∉ ({b, c, d} : Set _) → b ∉ ({c, d} : Set _) → c ≠ d →
      ({a, b, c, d} : Set _).ncard = 4 := fun _ _ _ _ ha hb hc ↦ by
    rw [Set.ncard_insert_of_notMem ha, Set.ncard_insert_of_notMem hb, Set.ncard_pair hc]
  have hc4 : 4 ≤ (L.closerSet q3BaseEdge0 q3BaseEdge1).ncard :=
    ncard4 q3BaseEdge0 c₁ c₂ c₃
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]; decide)
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]; decide)
      (by simp only [ne_eq, Subtype.ext_iff]; decide) ▸ Set.ncard_le_ncard hc_sub
  have hq4 : 4 ≤ (L.equidistantSet q3BaseEdge0 q3BaseEdge1).ncard :=
    ncard4 q₁ q₂ q₃ q₄
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]; decide)
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]; decide)
      (by simp only [ne_eq, Subtype.ext_iff]; decide) ▸ Set.ncard_le_ncard hq_sub
  have hbase_card : (L.closerSet q3BaseEdge0 q3BaseEdge1).ncard = 4 := by omega
  refine isNicelyDistanceBalancedWith_iff_diam.mpr
    ⟨hconn, by decide, by rw [diam_lineGraph_hypercubeGraph_three]; decide, fun e₁ e₂ hadj ↦ ?_⟩
  obtain ⟨φ, hφ₁, hφ₂⟩ := q3_arc_transitive hadj
  rw [← φ.ncard_closerSet e₁ e₂, hφ₁, hφ₂]
  exact hbase_card

/-- Exact `ndbIndex` of `(hypercubeGraph 3).lineGraph`: equals `4`. -/
@[simp]
theorem ndbIndex_lineGraph_hypercubeGraph_three : (hypercubeGraph 3).lineGraph.ndbIndex = 4 :=
  isNicelyDistanceBalancedWith_lineGraph_hypercubeGraph_three.ndbIndex_eq

end DiamThreeExamples

end DiameterTwoAndThree

end SimpleGraph
