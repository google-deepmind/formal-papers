/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.RainbowSpanningTree
public import PaperLib.Combinatorics.Hypergraph.Orientation
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Simple

/-!
# Hypertree Shrinking, Lovász's Characterization, and Degree-Preserving Orientations

This module develops hypertree shrinking (`Hypergraph.ShrinksTo`), sparse hypertrees
(`Hypergraph.IsSparseHypertree`), and spanning hypertrees (`Hypergraph.IsSpanningHypertree`) on
set-based hypergraphs (`Hypergraph V`), together with the edge-clique multigraph
`Hypergraph.edgeCliqueGraph` and orientation-star multigraph `Hypergraph.Orientation.starGraph`.

Combining Suzuki's rainbow spanning tree criterion
(`Graph.exists_isRainbowSpanningTree_iff_isVertexPartition` and
`Graph.exists_isRainbowSpanningTree_iff_of_monochromatic_reachable`) with Hall-type bounded-rank
hypergraph orientations (`Hypergraph.exists_orientation_div_le_indegree`), we prove:
- Lovász's shrinking characterization of sparse hypertrees
  (`Hypergraph.isSparseHypertree_iff_exists_shrinksTo_sym2`,
  `Hypergraph.isSparseHypertree_iff_finite_and_exists_shrinksTo_sym2`);
- specialization to simple graphs (`SimpleGraph.toHypergraph_isSparseHypertree_iff_isTree`) and
  Lovász's `2`-colorability theorem for sparse hypertrees
  (`Hypergraph.IsSparseHypertree.exists_isProperColoring_bool`);
- the orientation star-shrinking theorem
  (`Hypergraph.Orientation.exists_shrinking_tree_indegree_le`)
  and the Hylasová–Kaiser bounded-rank degree-preserving hypertree shrinking theorem
  (`Hypergraph.IsSparseHypertree.exists_shrinking_tree_div_le_degree`,
  `Hypergraph.IsSparseHypertree.exists_shrinking_tree_max_one_div_le_degree`).

## Main declarations

- `Hypergraph.ShrinksTo`, `Hypergraph.IsSparseHypertree`, `Hypergraph.IsSpanningHypertree`,
  `Hypergraph.edgeCliqueGraph`, `Hypergraph.edgeCliqueColor`, `Hypergraph.Orientation.starGraph`,
  `Hypergraph.Orientation.starColor`: shrinking relations, hypertrees, and auxiliary colored graphs.
- `Hypergraph.IsSparseHypertree.finite_vertexSet`, `Hypergraph.IsSparseHypertree.two_le_ncard`,
  `Hypergraph.ShrinksTo.loopless`, `Hypergraph.ShrinksTo.exists_sym2_tree`,
  `Hypergraph.IsSparseHypertree.of_shrinksTo`: structural properties and `Sym2 V` tree
  normalization.
- `Hypergraph.IsSparseHypertree.exists_rainbowSpanningTree_edgeCliqueGraph`,
  `Hypergraph.isSparseHypertree_iff_exists_shrinksTo_sym2`,
  `Hypergraph.isSparseHypertree_iff_finite_and_exists_shrinksTo_sym2`: Lovász's characterization.
- `SimpleGraph.toHypergraph_isSparseHypertree_iff_isTree`,
  `SimpleGraph.toHypergraph_isSparseHypertree_iff_finite_and_isTree`,
  `Hypergraph.IsSparseHypertree.exists_isProperColoring_bool`: graph specialization and
  `2`-colorability.
- `Hypergraph.Orientation.exists_shrinking_tree_indegree_le`,
  `Hypergraph.IsSparseHypertree.exists_shrinking_tree_div_le_degree`,
  `Hypergraph.IsSparseHypertree.exists_shrinking_tree_max_one_div_le_degree`: orientation
  star-shrinking and bounded-rank degree-preserving shrinking.
- `Hypergraph.exists_rankThree_sparseHypertree_shrinking_witness_fin_five`,
  `Hypergraph.exists_orderOne_sparseHypertree_degree_zero_fin_one`,
  `Hypergraph.not_isSparseHypertree_triangle_fin_three`: positive non-vacuity and sharpness
  witnesses.

## References

* Karolína Hylasová, Tomáš Kaiser, *Hypertree shrinking avoiding low degree vertices*,
  arXiv:2405.02049 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

/-! ### Shrinking Relations, Sparse Hypertrees, and Structural Consequences -/

section Definitions

variable {V β : Type*}

/-- A hypergraph `H` *shrinks to* a multigraph `T : Graph V β` if `T.vertexSet = V(H)` and there
is a bijection `φ : E(H) ≃ T.edgeSet` such that every edge `(φ e).1` of `T` links two distinct
vertices belonging to `e`. -/
def ShrinksTo (H : Hypergraph V) (T : Graph V β) : Prop :=
  T.vertexSet = V(H) ∧ ∃ φ : E(H) ≃ T.edgeSet,
    ∀ (e : E(H)) (u v : V), T.IsLink (φ e).val u v → u ≠ v ∧ u ∈ (e : Set V) ∧ v ∈ (e : Set V)

/-- Definitional unfolding of `Hypergraph.ShrinksTo`. -/
lemma shrinksTo_def (H : Hypergraph V) (T : Graph V β) :
    H.ShrinksTo T ↔
      T.vertexSet = V(H) ∧ ∃ φ : E(H) ≃ T.edgeSet,
        ∀ (e : E(H)) (u v : V), T.IsLink (φ e).val u v →
            u ≠ v ∧ u ∈ (e : Set V) ∧ v ∈ (e : Set V) :=
  Iff.rfl

/-- Characterization of `Hypergraph.ShrinksTo`. -/
theorem shrinksTo_iff {H : Hypergraph V} {T : Graph V β} :
    H.ShrinksTo T ↔
      T.vertexSet = V(H) ∧ ∃ φ : E(H) ≃ T.edgeSet,
        ∀ (e : E(H)) (u v : V), T.IsLink (φ e).val u v →
            u ≠ v ∧ u ∈ (e : Set V) ∧ v ∈ (e : Set V) :=
  Iff.rfl

/-- A shrinking multigraph `T` has the same vertex set as `H`. -/
theorem ShrinksTo.vertexSet_eq {H : Hypergraph V} {T : Graph V β} (hs : H.ShrinksTo T) :
    T.vertexSet = V(H) :=
  hs.1

/-- If `H` shrinks to `T`, then `T.edgeSet.ncard = H.size`. -/
theorem ShrinksTo.edgeSet_ncard_eq_size {H : Hypergraph V} {T : Graph V β} (hs : H.ShrinksTo T) :
    T.edgeSet.ncard = H.size := by
  obtain ⟨-, φ, -⟩ := hs
  rw [size_def, Set.ncard_def, Set.ncard_def]
  exact Nat.card_congr φ.symm

/-- Every multigraph `T` to which a hypergraph shrinks is loopless. -/
theorem ShrinksTo.loopless {H : Hypergraph V} {T : Graph V β} (hs : H.ShrinksTo T) :
    T.Loopless := by
  obtain ⟨-, φ, hφ⟩ := hs
  refine ⟨fun f x hf ↦ ?_⟩
  have hfE : f ∈ T.edgeSet := hf.edge_mem
  have hlink : T.IsLink (φ (φ.symm ⟨f, hfE⟩)).val x x := by simpa using hf
  exact (hφ (φ.symm ⟨f, hfE⟩) x x hlink).1 rfl

/-- If `H` shrinks to `T`, every hyperedge `e ∈ E(H)` contains two distinct vertices linked in
`T`. -/
theorem ShrinksTo.exists_pair_mem {H : Hypergraph V} {T : Graph V β} (hs : H.ShrinksTo T)
    {e : Set V} (he : e ∈ E(H)) : ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ T.Adj u v := by
  obtain ⟨-, φ, hφ⟩ := hs
  obtain ⟨u, v, huv⟩ := Graph.exists_isLink_of_mem_edgeSet (φ ⟨e, he⟩).property
  obtain ⟨hne, hu, hv⟩ := hφ ⟨e, he⟩ u v huv
  exact ⟨u, hu, v, hv, hne, (φ ⟨e, he⟩).val, huv⟩

/-- If `H` shrinks to `T`, then `H` has nonempty hyperedges (`∅ ∉ E(H)`). -/
theorem ShrinksTo.hasNonemptyEdges {H : Hypergraph V} {T : Graph V β} (hs : H.ShrinksTo T) :
    H.HasNonemptyEdges := by
  intro e he
  obtain ⟨u, hu, -⟩ := hs.exists_pair_mem he
  exact ⟨u, hu⟩

/-- If `H` shrinks to `T` and `e ∈ E(H)` is finite, then `2 ≤ e.ncard`. -/
theorem ShrinksTo.two_le_ncard {H : Hypergraph V} {T : Graph V β} (hs : H.ShrinksTo T)
    {e : Set V} (he : e ∈ E(H)) (hfin : e.Finite) : 2 ≤ e.ncard := by
  obtain ⟨u, hu, v, hv, hne, -⟩ := hs.exists_pair_mem he
  rw [← Set.ncard_pair hne]
  exact Set.ncard_le_ncard (Set.pair_subset hu hv) hfin

/-- A hypergraph `H` is a *sparse hypertree* (Lovász's hypergraphic analogue of a tree) if every
nonempty subset `X ⊆ V(H)` satisfies `(H.induce X).size + 1 ≤ X.ncard`, with equality
`H.size + 1 = H.order` on the full vertex set. -/
def IsSparseHypertree (H : Hypergraph V) : Prop :=
  (∀ X ⊆ V(H), X.Nonempty → (H.induce X).size + 1 ≤ X.ncard) ∧ H.size + 1 = H.order

/-- Definitional unfolding of `Hypergraph.IsSparseHypertree`. -/
lemma isSparseHypertree_def (H : Hypergraph V) :
    H.IsSparseHypertree ↔
      (∀ X ⊆ V(H), X.Nonempty → (H.induce X).size + 1 ≤ X.ncard) ∧ H.size + 1 = H.order :=
  Iff.rfl

/-- Characterization of `Hypergraph.IsSparseHypertree`. -/
theorem isSparseHypertree_iff {H : Hypergraph V} :
    H.IsSparseHypertree ↔
      (∀ X ⊆ V(H), X.Nonempty → (H.induce X).size + 1 ≤ X.ncard) ∧ H.size + 1 = H.order :=
  Iff.rfl

/-- Sparseness bound of a sparse hypertree on any nonempty vertex subset `X ⊆ V(H)`. -/
theorem IsSparseHypertree.induce_size_add_one_le {H : Hypergraph V} (hH : H.IsSparseHypertree)
    {X : Set V} (hXV : X ⊆ V(H)) (hXne : X.Nonempty) : (H.induce X).size + 1 ≤ X.ncard :=
  hH.1 X hXV hXne

/-- Global edge-count identity `H.size + 1 = H.order` of a sparse hypertree. -/
theorem IsSparseHypertree.size_add_one_eq_order {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    H.size + 1 = H.order :=
  hH.2

private lemma finite_and_nonempty_of_one_le_ncard {s : Set V} (hpos : 1 ≤ s.ncard) :
    s.Finite ∧ s.Nonempty := by
  have hfin : s.Finite := by
    by_contra hinf
    have h0 : s.ncard = 0 := Set.Infinite.ncard hinf
    omega
  exact ⟨hfin, (Set.ncard_pos hfin).mp (by omega)⟩

/-- Every sparse hypertree has order at least `1`. -/
theorem IsSparseHypertree.order_pos {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    1 ≤ H.order := by
  have h := hH.size_add_one_eq_order
  omega

/-- Every sparse hypertree has a finite vertex set `V(H)`. -/
theorem IsSparseHypertree.finite_vertexSet {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    V(H).Finite :=
  (finite_and_nonempty_of_one_le_ncard hH.order_pos).1

/-- Every sparse hypertree has a nonempty vertex set `V(H)`. -/
theorem IsSparseHypertree.nonempty_vertexSet {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    V(H).Nonempty :=
  (finite_and_nonempty_of_one_le_ncard hH.order_pos).2

/-- Every sparse hypertree has a finite hyperedge set `E(H)`. -/
theorem IsSparseHypertree.finite_edgeSet {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    E(H).Finite :=
  H.finite_edgeSet_of_finite_vertexSet hH.finite_vertexSet

/-- Every hyperedge of a sparse hypertree is finite. -/
theorem IsSparseHypertree.finite_of_mem {H : Hypergraph V} (hH : H.IsSparseHypertree)
    {e : Set V} (he : e ∈ E(H)) : e.Finite :=
  H.finite_of_mem_edgeSet hH.finite_vertexSet he

/-- Every sparse hypertree has nonempty hyperedges (`∅ ∉ E(H)`). -/
theorem IsSparseHypertree.hasNonemptyEdges {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    H.HasNonemptyEdges := by
  rw [hasNonemptyEdges_iff_empty_notMem]
  intro hemp
  obtain ⟨v, hv⟩ := hH.nonempty_vertexSet
  have hle := hH.induce_size_add_one_le (Set.singleton_subset_iff.mpr hv) (Set.singleton_nonempty v)
  have hemem : (∅ : Set V) ∈ E(H.induce {v}) := ⟨hemp, Set.empty_subset _⟩
  have hfin : E(H.induce {v}).Finite :=
    (H.induce {v}).finite_edgeSet_of_finite_vertexSet (Set.finite_singleton v |>.subset (by simp))
  have hpos : 1 ≤ (H.induce {v}).size :=
    (Set.ncard_pos hfin).mpr ⟨∅, hemem⟩
  rw [Set.ncard_singleton] at hle
  omega

/-- Every hyperedge of a sparse hypertree has cardinality at least `2` (in particular, sparse
hypertrees have no singleton loops). -/
theorem IsSparseHypertree.two_le_ncard {H : Hypergraph V} (hH : H.IsSparseHypertree)
    {e : Set V} (he : e ∈ E(H)) : 2 ≤ e.ncard := by
  have hene : e.Nonempty := hH.hasNonemptyEdges e he
  have hle := hH.induce_size_add_one_le (H.subset_vertexSet_of_mem_edgeSet he) hene
  have hfin : E(H.induce e).Finite :=
    (H.induce e).finite_edgeSet_of_finite_vertexSet
      ((hH.finite_of_mem he).subset Set.inter_subset_right)
  have hemem : e ∈ E(H.induce e) := ⟨he, Set.Subset.rfl⟩
  have hpos : 1 ≤ (H.induce e).size := (Set.ncard_pos hfin).mpr ⟨e, hemem⟩
  omega

/-- A hypergraph `H` is a *spanning hypertree* of `H'` if `H` is a subhypergraph of `H'` with the
same vertex set `V(H) = V(H')` and `H` is a sparse hypertree. -/
def IsSpanningHypertree (H H' : Hypergraph V) : Prop :=
  H.IsSubhypergraph H' ∧ V(H) = V(H') ∧ H.IsSparseHypertree

/-- Definitional unfolding of `Hypergraph.IsSpanningHypertree`. -/
lemma isSpanningHypertree_def (H H' : Hypergraph V) :
    H.IsSpanningHypertree H' ↔ H.IsSubhypergraph H' ∧ V(H) = V(H') ∧ H.IsSparseHypertree :=
  Iff.rfl

/-- `H` is a spanning hypertree of itself if and only if `H` is a sparse hypertree. -/
@[simp]
theorem isSpanningHypertree_self_iff {H : Hypergraph V} :
    H.IsSpanningHypertree H ↔ H.IsSparseHypertree :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨IsSubhypergraph.refl H, rfl, h⟩⟩

end Definitions

/-! ### Normalization to `Sym2 V` Trees and Reverse Direction of Lovász's Theorem -/

section Normalization

variable {V β : Type*}

private def sym2ShrinkGraph (T₀ : Graph V β) : Graph V (Sym2 V) where
  vertexSet := T₀.vertexSet
  IsLink q x y := ∃ e : β, T₀.IsLink e x y ∧ q = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨e, he, hq⟩ ↦ ⟨e, he.symm, hq.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨_, _, rfl⟩
    rcases h₂ with ⟨_, _, hq⟩
    exact (Sym2.eq_iff.mp hq).elim (fun ⟨h, _⟩ ↦ Or.inl h) (fun ⟨h, _⟩ ↦ Or.inr h)
  left_mem_of_isLink _ _ _ := by
    rintro ⟨e, he, -⟩
    exact he.left_mem

private theorem sym2ShrinkGraph_isLink_edgeEnds {T₀ : Graph V β}
    (e : T₀.edgeSet) (x y : V) :
    (sym2ShrinkGraph T₀).IsLink (Sym2.map Subtype.val (T₀.edgeEnds e)) x y ↔
      T₀.IsLink e.val x y := by
  constructor
  · rintro ⟨f, hfx, hq⟩
    have hq' : Sym2.map Subtype.val (T₀.edgeEnds e) =
        Sym2.map Subtype.val s(⟨x, hfx.left_mem⟩, ⟨y, hfx.right_mem⟩) := by
      simpa using hq
    have hends : T₀.edgeEnds e = s(⟨x, hfx.left_mem⟩, ⟨y, hfx.right_mem⟩) :=
      Sym2.map.injective Subtype.coe_injective hq'
    exact (T₀.edgeEnds_eq_iff_isLink e ⟨x, hfx.left_mem⟩ ⟨y, hfx.right_mem⟩).mp hends
  · intro hxy
    have hends : T₀.edgeEnds e = s(⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩) :=
      (T₀.edgeEnds_eq_iff_isLink e ⟨x, hxy.left_mem⟩ ⟨y, hxy.right_mem⟩).mpr hxy
    refine ⟨e.val, hxy, ?_⟩
    simp [hends]

private noncomputable def sym2ShrinkEdgeMap (T₀ : Graph V β) :
    T₀.edgeSet → (sym2ShrinkGraph T₀).edgeSet := fun e ↦
  ⟨Sym2.map Subtype.val (T₀.edgeEnds e), by
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet e.property
    exact ((sym2ShrinkGraph_isLink_edgeEnds e x y).mpr hxy).edge_mem⟩

private lemma sym2ShrinkEdgeMap_bijective (T₀ : Graph V β) [T₀.Simple] :
    Function.Bijective (sym2ShrinkEdgeMap T₀) := by
  refine ⟨fun e₁ e₂ hEq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet e₁.property
    have hq : (sym2ShrinkGraph T₀).IsLink (sym2ShrinkEdgeMap T₀ e₁).val x y :=
      (sym2ShrinkGraph_isLink_edgeEnds e₁ x y).mpr hxy
    have hq' : (sym2ShrinkGraph T₀).IsLink (sym2ShrinkEdgeMap T₀ e₂).val x y := by
      rw [← hEq]
      exact hq
    have hxy₂ : T₀.IsLink e₂.val x y :=
      (sym2ShrinkGraph_isLink_edgeEnds e₂ x y).mp hq'
    exact Subtype.ext (Graph.IsLink.eq hxy hxy₂)
  · obtain ⟨x, y, e₀, he₀, hq⟩ := Graph.exists_isLink_of_mem_edgeSet q.property
    have hmem : e₀ ∈ T₀.edgeSet := he₀.edge_mem
    refine ⟨⟨e₀, hmem⟩, Subtype.ext ?_⟩
    have hends : T₀.edgeEnds ⟨e₀, hmem⟩ = s(⟨x, he₀.left_mem⟩, ⟨y, he₀.right_mem⟩) :=
      (T₀.edgeEnds_eq_iff_isLink ⟨e₀, hmem⟩ ⟨x, he₀.left_mem⟩ ⟨y, he₀.right_mem⟩).mpr he₀
    change Sym2.map Subtype.val (T₀.edgeEnds ⟨e₀, hmem⟩) = q.val
    rw [hends]
    simp [hq.symm]

private noncomputable def sym2ShrinkGraphIso (T₀ : Graph V β) [T₀.Simple] :
    T₀.Iso (sym2ShrinkGraph T₀) where
  vertexEquiv := Equiv.refl T₀.vertexSet
  edgeEquiv := Equiv.ofBijective (sym2ShrinkEdgeMap T₀) (sym2ShrinkEdgeMap_bijective T₀)
  map_isLink_iff e x y := by
    change (sym2ShrinkGraph T₀).IsLink (Sym2.map Subtype.val (T₀.edgeEnds e)) x.val y.val ↔
      T₀.IsLink e.val x.val y.val
    exact sym2ShrinkGraph_isLink_edgeEnds e x.val y.val

/-- Any tree `T₀ : Graph V β` to which `H` shrinks can be replaced by a canonical `Sym2 V`-edged
tree `T : Graph V (Sym2 V)` to which `H` shrinks, with `T.degree v = T₀.degree v` for all
`v : V`. -/
theorem ShrinksTo.exists_sym2_tree {H : Hypergraph V} {T₀ : Graph V β}
    (hs : H.ShrinksTo T₀) (hT₀ : T₀.IsTree) :
    ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧ ∀ v : V, T.degree v = T₀.degree v := by
  classical
  have _ : T₀.Simple := hT₀.simple
  let Φ : T₀.Iso (sym2ShrinkGraph T₀) := sym2ShrinkGraphIso T₀
  have hT_tree : (sym2ShrinkGraph T₀).IsTree := Φ.isTree_iff.mp hT₀
  obtain ⟨hV₀, φ₀, hφ₀⟩ := hs
  refine ⟨sym2ShrinkGraph T₀, hT_tree, ⟨hV₀, φ₀.trans Φ.edgeEquiv, fun e u v huv ↦ ?_⟩, fun v ↦ ?_⟩
  · by_cases hu : u ∈ T₀.vertexSet
    · by_cases hv : v ∈ T₀.vertexSet
      · have hmap := (Φ.map_isLink_iff (φ₀ e) ⟨u, hu⟩ ⟨v, hv⟩).mp huv
        exact hφ₀ e u v hmap
      · exact (hv huv.right_mem).elim
    · exact (hu huv.left_mem).elim
  · by_cases hv : v ∈ T₀.vertexSet
    · have h := Φ.degree_eq ⟨v, hv⟩
      dsimp only [Φ, sym2ShrinkGraphIso, Equiv.refl_apply] at h
      exact h
    · have hv' : v ∉ (sym2ShrinkGraph T₀).vertexSet := hv
      rw [Graph.degree_eq_zero_of_notMem hv, Graph.degree_eq_zero_of_notMem hv']

/-- Reverse direction of Lovász's characterization: if `V(H)` is finite and `H` shrinks to a
tree `T : Graph V β`, then `H` is a sparse hypertree. -/
theorem IsSparseHypertree.of_shrinksTo {H : Hypergraph V} {T : Graph V β}
    (hV : V(H).Finite) (hs : H.ShrinksTo T) (hT : T.IsTree) : H.IsSparseHypertree := by
  have hVT : T.vertexSet = V(H) := hs.vertexSet_eq
  have _ : Finite T.vertexSet := (hVT ▸ hV).to_subtype
  have hE_fin : T.edgeSet.Finite := hT.finite_edgeSet
  have hV_eq : T.vertexSet.ncard = T.edgeSet.ncard + 1 :=
    hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
  refine ⟨fun X hXV hXne ↦ ?_, ?_⟩
  · obtain ⟨-, φ, hφ⟩ := hs
    have hXT : X ⊆ T.vertexSet := hVT.symm ▸ hXV
    have hTX_le : T.induce X ≤ T := Graph.induce_le hXT
    have hTX_for : (T.induce X).IsForest := hT.isForest.anti hTX_le
    have hX_fin : X.Finite := hV.subset hXV
    have _ : Finite (T.induce X).vertexSet := by
      simpa [Graph.vertexSet_induce] using hX_fin.to_subtype
    have hTX_E_fin : (T.induce X).edgeSet.Finite := hTX_for.finite_edgeSet
    have _ : Finite (T.induce X).edgeSet := hTX_E_fin.to_subtype
    have hTX_id := hTX_for.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    have hcomp_pos : 1 ≤ (T.induce X).componentCount := by
      have hne0 : (T.induce X).componentCount ≠ 0 :=
        Graph.componentCount_eq_zero_iff.not.mpr (by simpa using hXne.ne_empty)
      omega
    let mapE : E(H.induce X) → (T.induce X).edgeSet := fun e ↦
      have heH : e.val ∈ E(H) := e.property.1
      let eT := φ ⟨e.val, heH⟩
      have he_link := Graph.exists_isLink_of_mem_edgeSet eT.property
      ⟨eT.val, by
        obtain ⟨u, v, huv⟩ := he_link
        obtain ⟨-, hu, hv⟩ := hφ ⟨e.val, heH⟩ u v huv
        exact ⟨u, v, huv, e.property.2 hu, e.property.2 hv⟩⟩
    have hmap_inj : Function.Injective mapE := by
      intro e₁ e₂ hEq
      have hval : (φ ⟨e₁.val, e₁.property.1⟩).val = (φ ⟨e₂.val, e₂.property.1⟩).val :=
        congrArg (fun p : (T.induce X).edgeSet ↦ p.val) hEq
      have hsub : (⟨e₁.val, e₁.property.1⟩ : E(H)) = ⟨e₂.val, e₂.property.1⟩ :=
          φ.injective (Subtype.ext hval)
      exact Subtype.ext (congrArg (fun p : E(H) ↦ p.val) hsub)
    have hle_edges : (H.induce X).size ≤ (T.induce X).edgeSet.ncard := by
      rw [size_def, Set.ncard_def, Set.ncard_def]
      exact Nat.card_le_card_of_injective mapE hmap_inj
    rw [Graph.vertexSet_induce] at hTX_id
    omega
  · rw [order_def, ← hVT, hV_eq, hs.edgeSet_ncard_eq_size]

end Normalization

/-! ### Edge-Clique Graph and Lovász's Shrinking Theorem -/

section LovaszTheorem

variable {V : Type*}

/-- The *edge-clique multigraph* `H.edgeCliqueGraph : Graph V (E(H) × Sym2 V)`: vertices are
`V(H)`, and each hyperedge `e ∈ E(H)` spans a complete graph with edges `(e, s(u, v))` for all
distinct `u, v ∈ e`. -/
def edgeCliqueGraph (H : Hypergraph V) : Graph V (E(H) × Sym2 V) where
  vertexSet := V(H)
  IsLink p u v := u ≠ v ∧ u ∈ (p.1 : Set V) ∧ v ∈ (p.1 : Set V) ∧ p.2 = s(u, v)
  isLink_symm _ _ := ⟨fun _ _ ⟨hne, hu, hv, hp⟩ ↦ ⟨hne.symm, hv, hu, hp.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    have hq : s(_, _) = s(_, _) := h₁.2.2.2.symm.trans h₂.2.2.2
    exact (Sym2.eq_iff.mp hq).elim (fun ⟨h, _⟩ ↦ Or.inl h) (fun ⟨h, _⟩ ↦ Or.inr h)
  left_mem_of_isLink p _ _ := by
    rintro ⟨-, hu, -⟩
    exact H.mem_vertexSet_of_mem_edgeSet p.1.property hu

/-- The vertex set of `H.edgeCliqueGraph` equals `V(H)`. -/
@[simp]
theorem edgeCliqueGraph_vertexSet (H : Hypergraph V) : H.edgeCliqueGraph.vertexSet = V(H) := rfl

/-- Incidence characterization for `H.edgeCliqueGraph`. -/
@[simp]
theorem edgeCliqueGraph_isLink (H : Hypergraph V) (p : E(H) × Sym2 V) (u v : V) :
    H.edgeCliqueGraph.IsLink p u v ↔
      u ≠ v ∧ u ∈ (p.1 : Set V) ∧ v ∈ (p.1 : Set V) ∧ p.2 = s(u, v) := Iff.rfl

/-- Canonical hyperedge coloring on `H.edgeCliqueGraph` sending `(e, s(u, v))` to `e`. -/
def edgeCliqueColor (H : Hypergraph V) : E(H) × Sym2 V → E(H) := Prod.fst

/-- Evaluation of `Hypergraph.edgeCliqueColor`. -/
@[simp]
theorem edgeCliqueColor_apply (H : Hypergraph V) (p : E(H) × Sym2 V) :
    H.edgeCliqueColor p = p.1 := rfl

private lemma finite_edgeSet_edgeCliqueGraph {H : Hypergraph V} (hV : V(H).Finite) :
    H.edgeCliqueGraph.edgeSet.Finite := by
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite E(H) := hE_fin.to_subtype
  let symPairs : Set (Sym2 V) := (fun uv : V × V ↦ s(uv.1, uv.2)) '' (V(H) ×ˢ V(H))
  have hsym_fin : symPairs.Finite := (hV.prod hV).image _
  have hsub : H.edgeCliqueGraph.edgeSet ⊆ (Set.univ : Set E(H)) ×ˢ symPairs := by
    rintro ⟨e, q⟩ ⟨u, v, -, hu, hv, rfl⟩
    exact ⟨trivial, ⟨(u, v), ⟨H.mem_vertexSet_of_mem_edgeSet e.property hu,
      H.mem_vertexSet_of_mem_edgeSet e.property hv⟩, rfl⟩⟩
  exact ((Set.finite_univ).prod hsym_fin).subset hsub

/-- **Existence of a rainbow spanning tree in `H.edgeCliqueGraph`**: every sparse hypertree `H`
admits a rainbow spanning tree in `(H.edgeCliqueGraph, H.edgeCliqueColor)`. -/
theorem IsSparseHypertree.exists_rainbowSpanningTree_edgeCliqueGraph {H : Hypergraph V}
    (hH : H.IsSparseHypertree) :
    ∃ T : Graph V (E(H) × Sym2 V),
      T.IsRainbowSpanningTree H.edgeCliqueGraph H.edgeCliqueColor := by
  classical
  have hV : V(H).Finite := hH.finite_vertexSet
  have hVne : V(H).Nonempty := hH.nonempty_vertexSet
  have hE : E(H).Finite := hH.finite_edgeSet
  have hne : H.HasNonemptyEdges := hH.hasNonemptyEdges
  have _ : Finite H.edgeCliqueGraph.vertexSet := hV.to_subtype
  have _ : Finite H.edgeCliqueGraph.edgeSet := (finite_edgeSet_edgeCliqueGraph hV).to_subtype
  rw [H.edgeCliqueGraph.exists_isRainbowSpanningTree_iff_isVertexPartition hVne H.edgeCliqueColor]
  intro P hP
  have hP_fin : P.Finite := hP.finite
  let P_fin : Finset (Set V) := hP_fin.toFinset
  have hP_card : P.ncard = P_fin.card := Set.ncard_eq_toFinset_card P hP_fin
  have hdisj : (P_fin : Set (Set V)).PairwiseDisjoint id := fun S₁ hS₁ S₂ hS₂ hneS ↦
    hP.pairwiseDisjoint (hP_fin.mem_toFinset.mp hS₁) (hP_fin.mem_toFinset.mp hS₂) hneS
  have hsum_V : ∑ S ∈ P_fin, S.ncard = H.order := by
    let partSet : Set V → Finset V := fun S ↦
      if hS : S ∈ P then (hV.subset (hP.subset_vertexSet hS)).toFinset else ∅
    have hdisj_fin : (P_fin : Set (Set V)).PairwiseDisjoint partSet := by
      intro S₁ hS₁ S₂ hS₂ hneS
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have hS₁P : S₁ ∈ P := hP_fin.mem_toFinset.mp hS₁
      have hS₂P : S₂ ∈ P := hP_fin.mem_toFinset.mp hS₂
      simp only [partSet, hS₁P, hS₂P, ↓reduceDIte, Set.Finite.mem_toFinset] at hx₁ hx₂
      exact Set.disjoint_left.mp (hdisj hS₁ hS₂ hneS) hx₁ hx₂
    have hpart_card : ∀ S ∈ P_fin, S.ncard = (partSet S).card := by
      intro S hS
      have hSP : S ∈ P := hP_fin.mem_toFinset.mp hS
      simp only [partSet, hSP, ↓reduceDIte]
      exact Set.ncard_eq_toFinset_card S (hV.subset (hP.subset_vertexSet hSP))
    have hbi_eq : P_fin.biUnion partSet = hV.toFinset := by
      ext x
      simp only [Finset.mem_biUnion, P_fin, hP_fin.mem_toFinset, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨S, hSP, hx⟩
        simp only [partSet, hSP, ↓reduceDIte, Set.Finite.mem_toFinset] at hx
        exact hP.subset_vertexSet hSP hx
      · intro hxV
        obtain ⟨S, hSP, hxS⟩ := hP.exists_mem hxV
        refine ⟨S, hSP, ?_⟩
        simp only [partSet, hSP, ↓reduceDIte, Set.Finite.mem_toFinset]
        exact hxS
    rw [Finset.sum_congr rfl hpart_card, ← Finset.card_biUnion hdisj_fin, hbi_eq, order_def,
      Set.ncard_eq_toFinset_card V(H) hV]
  have hsum_ind : ∑ S ∈ P_fin, (H.induce S).size + P.ncard ≤ H.order := by
    have hle_each : ∀ S ∈ P_fin, (H.induce S).size + 1 ≤ S.ncard := fun S hS ↦
      have hSP : S ∈ P := hP_fin.mem_toFinset.mp hS
      hH.induce_size_add_one_le (hP.subset_vertexSet hSP) (hP.nonempty_of_mem hSP)
    have hsum_le := Finset.sum_le_sum hle_each
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hsum_V,
      ← hP_card] at hsum_le
    exact hsum_le
  let E_in_fin : Set V → Finset (Set V) := fun S ↦
    (hE.subset (t := E(H.induce S)) fun _ h ↦ (mem_induce_edgeSet_iff.mp h).1).toFinset
  have hE_disj : (P_fin : Set (Set V)).PairwiseDisjoint E_in_fin := by
    intro S₁ hS₁ S₂ hS₂ hneS
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [E_in_fin, Set.Finite.mem_toFinset, mem_induce_edgeSet_iff] at he₁ he₂
    obtain ⟨x, hxe⟩ := hne e he₁.1
    exact Set.disjoint_left.mp (hdisj hS₁ hS₂ hneS) (he₁.2 hxe) (he₂.2 hxe)
  let E_in_finset : Finset (Set V) := P_fin.biUnion E_in_fin
  have hE_in_card : E_in_finset.card = ∑ S ∈ P_fin, (H.induce S).size := by
    rw [Finset.card_biUnion hE_disj]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [size_def, Set.ncard_eq_toFinset_card E(H.induce S)
      (hE.subset (t := E(H.induce S)) fun _ h ↦ (mem_induce_edgeSet_iff.mp h).1)]
  let E_in : Set (Set V) := (E_in_finset : Set (Set V))
  have hE_in_sub : E_in ⊆ E(H) := by
    intro e he
    simp only [E_in, E_in_finset, Finset.mem_coe, Finset.mem_biUnion, E_in_fin,
      Set.Finite.mem_toFinset, mem_induce_edgeSet_iff] at he
    obtain ⟨_, -, heE, -⟩ := he
    exact heE
  have hcross_cov : E(H) \ E_in ⊆ Subtype.val '' (H.edgeCliqueColor ''
      H.edgeCliqueGraph.crossPartitionEdgeSet P) := by
    rintro e ⟨heE, he_notin⟩
    obtain ⟨u, hue⟩ := hne e heE
    obtain ⟨S₀, hS₀P, huS₀⟩ := hP.exists_mem (H.mem_vertexSet_of_mem_edgeSet heE hue)
    have hnot_sub : ¬ e ⊆ S₀ := by
      intro hesub
      apply he_notin
      simp only [E_in, E_in_finset, Finset.mem_coe, Finset.mem_biUnion, E_in_fin,
        Set.Finite.mem_toFinset, mem_induce_edgeSet_iff, P_fin, hP_fin.mem_toFinset]
      exact ⟨S₀, hS₀P, heE, hesub⟩
    obtain ⟨v, hve, hvS₀⟩ := Set.not_subset.mp hnot_sub
    have huv : u ≠ v := fun h ↦ hvS₀ (h ▸ huS₀)
    have hp_link : H.edgeCliqueGraph.IsLink (⟨e, heE⟩, s(u, v)) u v :=
      ⟨huv, hue, hve, rfl⟩
    have hp_cross : (⟨e, heE⟩, s(u, v)) ∈ H.edgeCliqueGraph.crossPartitionEdgeSet P := by
      rw [H.edgeCliqueGraph.mem_crossPartitionEdgeSet_iff_of_isLink hp_link]
      intro S hSP ⟨huS, hvS⟩
      exact hvS₀ ((hP.eq_of_mem hS₀P hSP huS₀ huS) ▸ hvS)
    exact ⟨⟨e, heE⟩, ⟨(⟨e, heE⟩, s(u, v)), hp_cross, rfl⟩, rfl⟩
  have hcross_card_le : (E(H) \ E_in).ncard ≤
      (H.edgeCliqueColor '' H.edgeCliqueGraph.crossPartitionEdgeSet P).ncard := by
    have himg_fin :
        (H.edgeCliqueColor '' H.edgeCliqueGraph.crossPartitionEdgeSet P).Finite := by
      have _ : Finite H.edgeCliqueGraph.edgeSet := (finite_edgeSet_edgeCliqueGraph hV).to_subtype
      exact (H.edgeCliqueGraph.finite_crossPartitionEdgeSet P).image H.edgeCliqueColor
    calc
      (E(H) \ E_in).ncard
          ≤ (Subtype.val '' (H.edgeCliqueColor ''
              H.edgeCliqueGraph.crossPartitionEdgeSet P)).ncard :=
            Set.ncard_le_ncard hcross_cov (himg_fin.image Subtype.val)
      _ = (H.edgeCliqueColor '' H.edgeCliqueGraph.crossPartitionEdgeSet P).ncard :=
            Set.ncard_image_of_injective _ Subtype.coe_injective
  have hsdiff_card : (E(H) \ E_in).ncard = H.size - E_in_finset.card := by
    rw [Set.ncard_sdiff hE_in_sub E_in_finset.finite_toSet, ← size_def, Set.ncard_coe_finset]
  have hord_eq : H.size + 1 = H.order := hH.size_add_one_eq_order
  omega

private theorem shrinksTo_of_isRainbowSpanningTree {H : Hypergraph V} {β : Type*}
    (hH : H.IsSparseHypertree) {G : Graph V β} {c : β → E(H)} {T₀ : Graph V β}
    (hV_eq : G.vertexSet = V(H))
    (hlink : ∀ (p : β) (u v : V), G.IsLink p u v → u ≠ v ∧ u ∈ (c p : Set V) ∧ v ∈ (c p : Set V))
    (hT₀ : T₀.IsRainbowSpanningTree G c) :
    H.ShrinksTo T₀ := by
  have hV : V(H).Finite := hH.finite_vertexSet
  have hE : E(H).Finite := hH.finite_edgeSet
  have _ : Finite T₀.vertexSet := (hT₀.vertexSet_eq.trans hV_eq ▸ hV).to_subtype
  have hET₀_fin : T₀.edgeSet.Finite := hT₀.isTree.finite_edgeSet
  have _ : Fintype T₀.edgeSet := hET₀_fin.fintype
  have _ : Fintype E(H) := hE.fintype
  let f : T₀.edgeSet → E(H) := fun p ↦ c p.val
  have hf_inj : Function.Injective f :=
    fun p₁ p₂ hEq ↦ Subtype.ext (hT₀.isRainbow.injOn p₁.property p₂.property hEq)
  have hVT₀_card : T₀.vertexSet.ncard = T₀.edgeSet.ncard + 1 :=
    hT₀.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  have hcard_eq : Fintype.card T₀.edgeSet = Fintype.card E(H) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq]
    have hV_match : T₀.vertexSet.ncard = H.order := by rw [hT₀.vertexSet_eq, hV_eq, order_def]
    have hE_match := hH.size_add_one_eq_order
    rw [size_def] at hE_match
    omega
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hcard_eq⟩
  let φ : E(H) ≃ T₀.edgeSet := (Equiv.ofBijective f hf_bij).symm
  refine ⟨hT₀.vertexSet_eq.trans hV_eq, φ, fun e u v huv ↦ ?_⟩
  have hc_eq : c (φ e).val = e := (Equiv.ofBijective f hf_bij).apply_symm_apply e
  simpa [hc_eq] using hlink (φ e).val u v (huv.mono hT₀.le)

/-- **Lovász's Shrinking Theorem (forward direction)**: every sparse hypertree `H` shrinks to a
canonical tree `T : Graph V (Sym2 V)`. -/
theorem IsSparseHypertree.exists_shrinksTo_sym2 {H : Hypergraph V} (hH : H.IsSparseHypertree) :
    ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T := by
  obtain ⟨T₀, hT₀⟩ := hH.exists_rainbowSpanningTree_edgeCliqueGraph
  have hs₀ : H.ShrinksTo T₀ :=
    shrinksTo_of_isRainbowSpanningTree hH (G := H.edgeCliqueGraph) rfl
      (fun _ _ _ ⟨hne, hu, hv, _⟩ ↦ ⟨hne, hu, hv⟩) hT₀
  obtain ⟨T, hT, hs, -⟩ := hs₀.exists_sym2_tree hT₀.isTree
  exact ⟨T, hT, hs⟩

/-- **Lovász's Shrinking Characterization (finite-vertex form)**: for any hypergraph `H` with
finite vertex set `V(H)`, `H` is a sparse hypertree if and only if `H` shrinks to a tree
`T : Graph V (Sym2 V)`. -/
theorem isSparseHypertree_iff_exists_shrinksTo_sym2 {H : Hypergraph V} (hV : V(H).Finite) :
    H.IsSparseHypertree ↔ ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T :=
  ⟨fun hH ↦ hH.exists_shrinksTo_sym2, fun ⟨_, hT, hs⟩ ↦ .of_shrinksTo hV hs hT⟩

/-- **Lovász's Shrinking Characterization (unconditional form)**: without ambient finiteness
assumptions, `H` is a sparse hypertree if and only if `V(H)` is finite and `H` shrinks to a tree
`T : Graph V (Sym2 V)`. -/
theorem isSparseHypertree_iff_finite_and_exists_shrinksTo_sym2 {H : Hypergraph V} :
    H.IsSparseHypertree ↔ V(H).Finite ∧ ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T :=
  ⟨fun hH ↦ ⟨hH.finite_vertexSet, hH.exists_shrinksTo_sym2⟩,
    fun ⟨hV, _, hT, hs⟩ ↦ .of_shrinksTo hV hs hT⟩

end LovaszTheorem

/-! ### Simple Graph Specialization and Lovász's `2`-Colorability Corollary -/

section GraphAndTwoColoring

private theorem ofSimpleGraph_isTree_iff {U : Type*} {G : SimpleGraph U} :
    (Graph.ofSimpleGraph G).IsTree ↔ G.IsTree := by
  constructor
  · intro hG
    obtain ⟨x, -⟩ := hG.nonempty
    exact (SimpleGraph.isTree_iff G).mpr
      ⟨(SimpleGraph.connected_iff G).mpr
        ⟨fun u v ↦ (SimpleGraph.reachable_ofSimpleGraph_iff G u v).mp
          (hG.connected.reachable (by simp) (by simp)), ⟨x⟩⟩,
        Graph.isForest_ofSimpleGraph_iff.mp hG.isForest⟩
  · intro hG
    obtain ⟨x⟩ := hG.connected.nonempty
    exact (Graph.isTree_def _).mpr ⟨Graph.connected_iff_forall_reachable.mpr ⟨⟨x, by simp⟩,
      fun u v _ _ ↦ (SimpleGraph.reachable_ofSimpleGraph_iff G u v).mpr (hG.connected u v)⟩,
      Graph.isForest_ofSimpleGraph_iff.mpr hG.isAcyclic⟩

/-- **Graph specialization (finite vertex type)**: a finite simple graph `G : SimpleGraph U`, viewed
as the `2`-uniform hypergraph `G.toHypergraph`, is a sparse hypertree if and only if `G` is a
tree. -/
theorem _root_.SimpleGraph.toHypergraph_isSparseHypertree_iff_isTree {U : Type*} [Finite U]
    (G : SimpleGraph U) : G.toHypergraph.IsSparseHypertree ↔ G.IsTree := by
  classical
  rw [isSparseHypertree_iff_exists_shrinksTo_sym2 Set.finite_univ]
  constructor
  · rintro ⟨T, hT, hV, φ, hφ⟩
    have _ : T.Simple := hT.simple
    have hVuniv : T.vertexSet = Set.univ := hV.trans G.toHypergraph_vertexSet
    have hT_simp : (Graph.ofSimpleGraph T.toSimpleGraph).IsTree :=
      (Graph.ofSimpleGraphToSimpleGraphIso T).isTree_iff.mpr hT
    have hT_stree : T.toSimpleGraph.IsTree := ofSimpleGraph_isTree_iff.mp hT_simp
    let ψ : T.toSimpleGraph ≃g G :=
      { toFun := Subtype.val
        invFun := fun u ↦ ⟨u, hVuniv ▸ Set.mem_univ u⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro x y
          constructor
          · intro hadj
            have hmem : ({x.val, y.val} : Set U) ∈ E(G.toHypergraph) :=
              SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr hadj
            let eT := φ ⟨{x.val, y.val}, hmem⟩
            obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet eT.property
            obtain ⟨hne, ha, hb⟩ := hφ ⟨{x.val, y.val}, hmem⟩ a b hab
            have hab_link : T.IsLink eT.val x.val y.val := by
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (hne rfl).elim
              · exact hab
              · exact hab.symm
              · exact (hne rfl).elim
            exact (T.toSimpleGraph_adj x y).mpr
              ⟨fun h ↦ hadj.ne (congrArg Subtype.val h), eT.val, hab_link⟩
          · intro hadj
            obtain ⟨_, e, he⟩ := (T.toSimpleGraph_adj x y).mp hadj
            let eH := φ.symm ⟨e, he.edge_mem⟩
            have hlink : T.IsLink (φ eH).val x.val y.val := by simpa [eH] using he
            obtain ⟨-, hx, hy⟩ := hφ eH x.val y.val hlink
            obtain ⟨u, v, huv, he_eq⟩ := eH.property
            rw [he_eq] at hx hy
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · exact (hadj.ne (Subtype.ext (hx.trans hy.symm))).elim
            · change G.Adj x.val y.val
              rw [hx, hy]
              exact huv
            · change G.Adj x.val y.val
              rw [hx, hy]
              exact huv.symm
            · exact (hadj.ne (Subtype.ext (hx.trans hy.symm))).elim }
    exact ψ.isTree_iff.mp hT_stree
  · intro hG
    refine ⟨Graph.ofSimpleGraph G, ofSimpleGraph_isTree_iff.mpr hG, by simp, ?_⟩
    let mapEdge : E(G.toHypergraph) → (Graph.ofSimpleGraph G).edgeSet := fun e ↦
      ⟨s(e.property.choose, e.property.choose_spec.choose), by
        simpa [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] using
          e.property.choose_spec.choose_spec.1⟩
    have hbij : Function.Bijective mapEdge := by
      refine ⟨fun e₁ e₂ hEq ↦ Subtype.ext ?_, fun q ↦ ?_⟩
      · have he₁ : (e₁ : Set U) = {e₁.property.choose, e₁.property.choose_spec.choose} :=
          e₁.property.choose_spec.choose_spec.2
        have he₂ : (e₂ : Set U) = {e₂.property.choose, e₂.property.choose_spec.choose} :=
          e₂.property.choose_spec.choose_spec.2
        have hq : s(e₁.property.choose, e₁.property.choose_spec.choose) =
            s(e₂.property.choose, e₂.property.choose_spec.choose) := congrArg Subtype.val hEq
        rw [he₁, he₂]
        ext w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases Sym2.eq_iff.mp hq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · constructor
          · rintro (rfl | rfl) <;> [exact Or.inl hu; exact Or.inr hv]
          · rintro (rfl | rfl) <;> [exact Or.inl hu.symm; exact Or.inr hv.symm]
        · constructor
          · rintro (rfl | rfl) <;> [exact Or.inr hu; exact Or.inl hv]
          · rintro (rfl | rfl) <;> [exact Or.inr hv.symm; exact Or.inl hu.symm]
      · induction q using Subtype.rec with | mk q hq =>
        induction q using Sym2.ind with | _ u v =>
        have huv : G.Adj u v := by simpa [Graph.edgeSet_ofSimpleGraph] using hq
        refine ⟨⟨{u, v}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr huv⟩, Subtype.ext ?_⟩
        set e : E(G.toHypergraph) := ⟨{u, v}, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr huv⟩
        have he_spec : ({u, v} : Set U) = {e.property.choose, e.property.choose_spec.choose} :=
          e.property.choose_spec.choose_spec.2
        have ha : e.property.choose ∈ ({u, v} : Set U) := he_spec.symm ▸ Set.mem_insert _ _
        have hb : e.property.choose_spec.choose ∈ ({u, v} : Set U) :=
          he_spec.symm ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
        have hab_ne : e.property.choose ≠ e.property.choose_spec.choose :=
            e.property.choose_spec.choose_spec.1.ne
        rw [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
        change s(e.property.choose, e.property.choose_spec.choose) = s(u, v)
        rcases ha with h1 | h1 <;> rcases hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hab_ne
        · exact Sym2.eq_iff.mpr (Or.inl ⟨h1, h2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨h1, h2⟩)
        · exact absurd (h1.trans h2.symm) hab_ne
    refine ⟨Equiv.ofBijective mapEdge hbij, fun e x y hlink ↦ ?_⟩
    rw [Equiv.ofBijective_apply] at hlink
    simp only [Graph.ofSimpleGraph_isLink] at hlink
    have hspec := e.property.choose_spec.choose_spec
    have hxy : s(x, y) = s(e.property.choose, e.property.choose_spec.choose) := hlink.1.symm
    have hne : x ≠ y := fun h ↦ by
      subst h
      simp only [Sym2.eq_iff] at hxy
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hspec.1.ne (hx.symm.trans hy)
      · exact hspec.1.ne (hy.symm.trans hx)
    have hsub : ({x, y} : Set U) = (e : Set U) := by
      rw [hspec.2]
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.pair_comm _ _
    exact ⟨hne, hsub ▸ Set.mem_insert x {y}, hsub ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)⟩

/-- **Graph specialization (unconditional form)**: for any simple graph `G : SimpleGraph U`,
`G.toHypergraph` is a sparse hypertree if and only if `U` is finite and `G` is a tree. -/
theorem _root_.SimpleGraph.toHypergraph_isSparseHypertree_iff_finite_and_isTree {U : Type*}
    (G : SimpleGraph U) : G.toHypergraph.IsSparseHypertree ↔ Finite U ∧ G.IsTree := by
  constructor
  · intro hH
    have hVuniv : (Set.univ : Set U).Finite := by
      simpa [SimpleGraph.toHypergraph_vertexSet] using hH.finite_vertexSet
    have hU : Finite U := Set.finite_univ_iff.mp hVuniv
    exact ⟨hU, (G.toHypergraph_isSparseHypertree_iff_isTree).mp hH⟩
  · rintro ⟨hU, hG⟩
    exact (G.toHypergraph_isSparseHypertree_iff_isTree).mpr hG

/-- **Lovász's `2`-colorability theorem**: every sparse hypertree `H` admits a proper `Bool`-valued
vertex coloring (`∃ c : V → Bool, H.IsProperColoring c`). -/
theorem IsSparseHypertree.exists_isProperColoring_bool {V : Type*} {H : Hypergraph V}
    (hH : H.IsSparseHypertree) : ∃ c : V → Bool, H.IsProperColoring c := by
  classical
  obtain ⟨T, hT, hs⟩ := hH.exists_shrinksTo_sym2
  obtain ⟨A, B, hAB⟩ := (Graph.isBipartite_def T).mp hT.isBipartite
  refine ⟨fun v ↦ decide (v ∈ A), fun e he ↦ ?_⟩
  obtain ⟨u, hu, v, hv, -, f, hlink⟩ := hs.exists_pair_mem he
  refine ⟨u, hu, v, hv, ?_⟩
  rcases hAB.mem_of_isLink hlink with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
  · have hvA : v ∉ A := Set.disjoint_right.mp hAB.disjoint hvB
    simp [huA, hvA]
  · have huA : u ∉ A := Set.disjoint_right.mp hAB.disjoint huB
    simp [huA, hvA]

end GraphAndTwoColoring

/-! ### Orientation Star Graph and Degree-Preserving Hypertree Shrinking -/

section OrientationStarShrinking

variable {V : Type*}

/-- The *orientation-star multigraph* `o.starGraph : Graph V (E(H) × V)` associated to an
orientation `o` of `H`: vertices are `V(H)`, and each hyperedge `e ∈ E(H)` spans a star centered at
`o.head e` with leaves `w ∈ e \ {o.head e}`. -/
def Orientation.starGraph {H : Hypergraph V} (o : H.Orientation) : Graph V (E(H) × V) where
  vertexSet := V(H)
  IsLink p u v :=
    p.2 ∈ (p.1 : Set V) ∧ p.2 ≠ o.head p.1 ∧
      ((u = o.head p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = o.head p.1))
  isLink_symm _ _ := ⟨fun _ _ ⟨hw, hne, huv⟩ ↦
    ⟨hw, hne, huv.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁.2.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases h₂.2.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      tauto
  left_mem_of_isLink p _ _ := by
    rintro ⟨hw, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact o.head_mem_vertexSet p.1
    · exact H.mem_vertexSet_of_mem_edgeSet p.1.property hw

/-- The vertex set of `o.starGraph` equals `V(H)`. -/
@[simp]
theorem Orientation.starGraph_vertexSet {H : Hypergraph V} (o : H.Orientation) :
    o.starGraph.vertexSet = V(H) := rfl

/-- Incidence characterization for `o.starGraph`. -/
@[simp]
theorem Orientation.starGraph_isLink {H : Hypergraph V} (o : H.Orientation) (p : E(H) × V)
    (u v : V) :
    o.starGraph.IsLink p u v ↔
      p.2 ∈ (p.1 : Set V) ∧ p.2 ≠ o.head p.1 ∧
        ((u = o.head p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = o.head p.1)) := Iff.rfl

/-- Canonical hyperedge coloring on `o.starGraph` sending `(e, w)` to `e`. -/
def Orientation.starColor {H : Hypergraph V} (_o : H.Orientation) : E(H) × V → E(H) := Prod.fst

/-- Evaluation of `Hypergraph.Orientation.starColor`. -/
@[simp]
theorem Orientation.starColor_apply {H : Hypergraph V} (o : H.Orientation) (p : E(H) × V) :
    o.starColor p = p.1 := rfl

private lemma finite_edgeSet_starGraph {H : Hypergraph V} (hV : V(H).Finite)
    (o : H.Orientation) : o.starGraph.edgeSet.Finite := by
  have hE_fin : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
  have _ : Finite E(H) := hE_fin.to_subtype
  have hsub : o.starGraph.edgeSet ⊆ (Set.univ : Set E(H)) ×ˢ V(H) := by
    rintro ⟨e, w⟩ ⟨_, _, hw, -⟩
    exact ⟨trivial, H.mem_vertexSet_of_mem_edgeSet e.property hw⟩
  exact ((Set.finite_univ).prod hV).subset hsub

private lemma reachable_restrict_edgeCliqueGraph_iff {H : Hypergraph V} (e : E(H)) (x y : V) :
    (H.edgeCliqueGraph.restrict (H.edgeCliqueColor ⁻¹' {e})).Reachable x y ↔
      (x = y ∧ x ∈ V(H)) ∨ (x ≠ y ∧ x ∈ (e : Set V) ∧ y ∈ (e : Set V)) := by
  constructor
  · intro hr
    obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    clear hr
    revert hx
    induction p with
    | nil => intro hx; exact Or.inl ⟨rfl, hx⟩
    | @cons u v z q hq _ ih =>
      intro _
      have hsub := hq
      simp only [Graph.restrict_isLink, Set.mem_preimage, edgeCliqueColor_apply,
        Set.mem_singleton_iff, edgeCliqueGraph_isLink] at hsub
      obtain ⟨rfl, hne_uv, hu, hv, -⟩ := hsub
      rcases ih hq.right_mem with ⟨rfl, -⟩ | ⟨_, hv', hz⟩
      · by_cases hux : u = v
        · exact absurd hux hne_uv
        · exact Or.inr ⟨hux, hu, hv⟩
      · by_cases huz : u = z
        · exact Or.inl ⟨huz, H.mem_vertexSet_of_mem_edgeSet q.1.property hu⟩
        · exact Or.inr ⟨huz, hu, hz⟩
  · rintro (⟨rfl, hx⟩ | ⟨hne, hx, hy⟩)
    · exact Graph.Reachable.refl (by simpa [edgeCliqueGraph_vertexSet] using hx)
    · exact Graph.IsLink.reachable (e := (e, s(x, y))) ⟨rfl, hne, hx, hy, rfl⟩

private lemma reachable_restrict_starGraph_iff {H : Hypergraph V} (o : H.Orientation)
    (e : E(H)) (x y : V) :
    (o.starGraph.restrict (o.starColor ⁻¹' {e})).Reachable x y ↔
      (x = y ∧ x ∈ V(H)) ∨ (x ≠ y ∧ x ∈ (e : Set V) ∧ y ∈ (e : Set V)) := by
  constructor
  · intro hr
    obtain ⟨hx, ⟨p⟩⟩ := Graph.reachable_def.mp hr
    clear hr
    revert hx
    induction p with
    | nil => intro hx; exact Or.inl ⟨rfl, hx⟩
    | @cons u v z q hq _ ih =>
      intro _
      have hsub := hq
      simp only [Graph.restrict_isLink, Set.mem_preimage, Orientation.starColor_apply,
        Set.mem_singleton_iff, Orientation.starGraph_isLink] at hsub
      obtain ⟨rfl, hw, -, huv⟩ := hsub
      have hu : u ∈ (q.1 : Set V) :=
        huv.elim (fun h ↦ h.1 ▸ o.head_mem q.1) (fun h ↦ h.1 ▸ hw)
      have hv : v ∈ (q.1 : Set V) :=
        huv.elim (fun h ↦ h.2 ▸ hw) (fun h ↦ h.2 ▸ o.head_mem q.1)
      rcases ih hq.right_mem with ⟨rfl, -⟩ | ⟨_, -, hz⟩
      · by_cases huv_ne : u = v
        · exact Or.inl ⟨huv_ne, H.mem_vertexSet_of_mem_edgeSet q.1.property hu⟩
        · exact Or.inr ⟨huv_ne, hu, hv⟩
      · by_cases huz : u = z
        · exact Or.inl ⟨huz, H.mem_vertexSet_of_mem_edgeSet q.1.property hu⟩
        · exact Or.inr ⟨huz, hu, hz⟩
  · rintro (⟨rfl, hx⟩ | ⟨hne, hx, hy⟩)
    · exact Graph.Reachable.refl (by simpa [Orientation.starGraph_vertexSet] using hx)
    · by_cases hxh : x = o.head e
      · have hyh : y ≠ o.head e := fun h ↦ hne (hxh.trans h.symm)
        exact Graph.IsLink.reachable (e := (e, y)) ⟨rfl, hy, hyh, Or.inl ⟨hxh, rfl⟩⟩
      · by_cases hyh : y = o.head e
        · exact Graph.IsLink.reachable (e := (e, x)) ⟨rfl, hx, hxh, Or.inr ⟨rfl, hyh⟩⟩
        · have hx_h : (o.starGraph.restrict (o.starColor ⁻¹' {e})).Reachable x (o.head e) :=
            Graph.IsLink.reachable (e := (e, x)) ⟨rfl, hx, hxh, Or.inr ⟨rfl, rfl⟩⟩
          have hh_y : (o.starGraph.restrict (o.starColor ⁻¹' {e})).Reachable (o.head e) y :=
            Graph.IsLink.reachable (e := (e, y)) ⟨rfl, hy, hyh, Or.inl ⟨rfl, rfl⟩⟩
          exact hx_h.trans hh_y

/-- **Orientation star-shrinking theorem**: for every sparse hypertree `H` and every orientation
`o : H.Orientation`, there exists a tree `T : Graph V (Sym2 V)` such that `H` shrinks to `T` and
`o.indegree v ≤ T.degree v` for every vertex `v ∈ V(H)`. -/
theorem Orientation.exists_shrinking_tree_indegree_le {H : Hypergraph V}
    (hH : H.IsSparseHypertree) (o : H.Orientation) :
    ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H), o.indegree v ≤ T.degree v := by
  classical
  have hV : V(H).Finite := hH.finite_vertexSet
  have hE : E(H).Finite := hH.finite_edgeSet
  have _ : Finite H.edgeCliqueGraph.vertexSet := hV.to_subtype
  have _ : Finite H.edgeCliqueGraph.edgeSet := (finite_edgeSet_edgeCliqueGraph hV).to_subtype
  have _ : Finite o.starGraph.edgeSet := (finite_edgeSet_starGraph hV o).to_subtype
  have hreach : ∀ e : E(H), ∀ x y : V,
      (H.edgeCliqueGraph.restrict (H.edgeCliqueColor ⁻¹' {e})).Reachable x y ↔
        (o.starGraph.restrict (o.starColor ⁻¹' {e})).Reachable x y := fun e x y ↦
    (reachable_restrict_edgeCliqueGraph_iff e x y).trans
      (reachable_restrict_starGraph_iff o e x y).symm
  have hT_ex :=
    (Graph.exists_isRainbowSpanningTree_iff_of_monochromatic_reachable
      (G₁ := H.edgeCliqueGraph) (c₁ := H.edgeCliqueColor)
      (G₂ := o.starGraph) (c₂ := o.starColor) rfl hreach).mp
      hH.exists_rainbowSpanningTree_edgeCliqueGraph
  obtain ⟨T₀, hT₀⟩ := hT_ex
  have hs₀ : H.ShrinksTo T₀ :=
    shrinksTo_of_isRainbowSpanningTree hH (G := o.starGraph) rfl
      (fun ⟨e, w⟩ u v ⟨hw, hne, huv⟩ ↦ by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne.symm, o.head_mem e, hw⟩
        · exact ⟨hne, hw, o.head_mem e⟩) hT₀
  have _ : T₀.Loopless := hs₀.loopless
  have _ : Finite T₀.edgeSet := by
    have _ : Finite T₀.vertexSet :=
      ((hT₀.vertexSet_eq.trans o.starGraph_vertexSet) ▸ hV).to_subtype
    exact hT₀.isTree.finite_edgeSet.to_subtype
  have hind_le₀ : ∀ v ∈ V(H), o.indegree v ≤ T₀.degree v := by
    intro v _
    have _ : Fintype T₀.edgeSet := Fintype.ofFinite T₀.edgeSet
    have _ : Fintype E(H) := hE.fintype
    let f : T₀.edgeSet → E(H) := fun p ↦ o.starColor p.val
    have hf_inj : Function.Injective f :=
      fun p₁ p₂ hEq ↦ Subtype.ext (hT₀.isRainbow.injOn p₁.property p₂.property hEq)
    have hVT₀_card : T₀.vertexSet.ncard = T₀.edgeSet.ncard + 1 := by
      have _ : Finite T₀.vertexSet :=
        ((hT₀.vertexSet_eq.trans o.starGraph_vertexSet) ▸ hV).to_subtype
      exact hT₀.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    have hcard_eq : Fintype.card T₀.edgeSet = Fintype.card E(H) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      have hV_match : T₀.vertexSet.ncard = H.order := by
        rw [hT₀.vertexSet_eq, Orientation.starGraph_vertexSet, order_def]
      have hE_match := hH.size_add_one_eq_order
      rw [size_def] at hE_match
      omega
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, hcard_eq⟩
    let φ : E(H) ≃ T₀.edgeSet := (Equiv.ofBijective f hf_bij).symm
    let incMap : {e : E(H) | o.head e = v} → T₀.incidenceSet v := fun e ↦
      have hc_eq : (φ e.val).val.1 = e.val := (Equiv.ofBijective f hf_bij).apply_symm_apply e.val
      have hlink₀ := Graph.exists_isLink_of_mem_edgeSet (φ e.val).property
      ⟨(φ e.val).val, by
        obtain ⟨x, y, hxy⟩ := hlink₀
        have hstar : o.starGraph.IsLink (φ e.val).val x y := hxy.mono hT₀.le
        rw [Orientation.starGraph_isLink, hc_eq] at hstar
        rcases hstar.2.2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · rw [e.property] at hxy
          exact hxy.inc_left
        · rw [e.property] at hxy
          exact hxy.inc_right⟩
    have hinc_inj : Function.Injective incMap := fun e₁ e₂ hEq ↦ by
      have hφ_eq : φ e₁.val = φ e₂.val :=
        Subtype.ext (congrArg (fun p : T₀.incidenceSet v ↦ p.val) hEq)
      exact Subtype.ext (φ.injective hφ_eq)
    have hle_inc : {e : E(H) | o.head e = v}.ncard ≤ (T₀.incidenceSet v).ncard := by
      have _ : Finite (T₀.incidenceSet v) := (T₀.finite_incidenceSet v).to_subtype
      rw [Set.ncard_def, Set.ncard_def]
      exact Nat.card_le_card_of_injective incMap hinc_inj
    rw [Orientation.indegree_def]
    calc
      {e : E(H) | o.head e = v}.ncard ≤ (T₀.incidenceSet v).ncard := hle_inc
      _ = T₀.degree v := by
        rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
  obtain ⟨T, hT, hs, hdeg⟩ := hs₀.exists_sym2_tree hT₀.isTree
  exact ⟨T, hT, hs, fun v hv ↦ (hind_le₀ v hv).trans (hdeg v).ge⟩

private lemma real_div_two_mul_le_of_div_le {d k t : ℕ} (ht : 1 ≤ t) (hdiv : d / k ≤ t) :
    (d : ℝ) / (2 * (k : ℝ)) ≤ (t : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have h2kpos : 0 < 2 * (k : ℝ) := by positivity
    rw [div_le_iff₀ h2kpos]
    by_cases hdk : d < k
    · have hle1 : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk.le
      have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      nlinarith
    · have hk_le : k ≤ d := Nat.le_of_not_lt hdk
      have hq_pos : 1 ≤ d / k :=
        (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk0)).mpr (by simpa using hk_le)
      have hmod : d ≤ k * (d / k + 1) := by
        have h := Nat.lt_div_mul_add (Nat.pos_of_ne_zero hk0) (a := d)
        calc
          d ≤ d / k * k + k := h.le
          _ = k * (d / k + 1) := by ring
      have h2q : d / k + 1 ≤ 2 * (d / k) := by omega
      have hle_nat : d ≤ 2 * k * t := by
        calc
          d ≤ k * (d / k + 1) := hmod
          _ ≤ k * (2 * (d / k)) := Nat.mul_le_mul_left k h2q
          _ ≤ k * (2 * t) := Nat.mul_le_mul_left k (Nat.mul_le_mul_left 2 hdiv)
          _ = 2 * k * t := by ring
      have hle_real : (d : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) := by exact_mod_cast hle_nat
      linarith

private lemma one_le_degree_of_shrinksTo {H : Hypergraph V} {T : Graph V (Sym2 V)}
    (hs : H.ShrinksTo T) (hT : T.IsTree) (hV : V(H).Finite) (hord : 2 ≤ H.order)
    {v : V} (hv : v ∈ V(H)) :
    1 ≤ T.degree v := by
  have hVT : T.vertexSet = V(H) := hs.vertexSet_eq
  have _ : Finite T.vertexSet := (hVT ▸ hV).to_subtype
  have _ : Finite T.edgeSet := hT.finite_edgeSet.to_subtype
  have hVT_nontriv : T.vertexSet.Nontrivial :=
    Set.one_lt_ncard_iff_nontrivial.mp (by rw [hVT, ← order_def]; omega)
  obtain ⟨w, hw, hvw⟩ := hVT_nontriv.exists_ne v
  obtain ⟨p, -⟩ := (hT.connected.reachable (hVT ▸ hv) hw).exists_isPath
  cases p with
  | nil => exact (hvw rfl).elim
  | cons e h _ =>
    have _ : T.Loopless := hT.loopless
    rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def]
    exact (Set.ncard_pos (T.finite_incidenceSet v)).mpr ⟨e, h.inc_left⟩

/-- **Bounded-rank degree-preserving hypertree shrinking (all orders)**: for every sparse
hypertree `H` with `∀ e ∈ E(H), e.ncard ≤ k` (including `H.order = 1`), `H` shrinks to a tree
`T : Graph V (Sym2 V)` such that `H.degree v / k ≤ T.degree v` and
`(H.degree v : ℝ) / (2 * k) ≤ (T.degree v : ℝ)` for every `v ∈ V(H)`. -/
theorem IsSparseHypertree.exists_shrinking_tree_div_le_degree {H : Hypergraph V}
    (hH : H.IsSparseHypertree) {k : ℕ} (hrank : ∀ e ∈ E(H), e.ncard ≤ k) :
    ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H), H.degree v / k ≤ T.degree v ∧
        (H.degree v : ℝ) / (2 * (k : ℝ)) ≤ (T.degree v : ℝ) := by
  by_cases hord : 2 ≤ H.order
  · have hV : V(H).Finite := hH.finite_vertexSet
    have hEne : E(H).Nonempty := by
      have hsz := hH.size_add_one_eq_order
      rw [size_def] at hsz
      exact (Set.ncard_pos hH.finite_edgeSet).mp (by omega)
    obtain ⟨e₀, he₀⟩ := hEne
    have hk : 1 ≤ k := by
      have h2 : 2 ≤ e₀.ncard := hH.two_le_ncard he₀
      have hle : e₀.ncard ≤ k := hrank e₀ he₀
      omega
    obtain ⟨o, ho⟩ :=
      H.exists_orientation_div_le_indegree hV hH.hasNonemptyEdges hk hrank
    obtain ⟨T, hT, hs, hdeg⟩ := o.exists_shrinking_tree_indegree_le hH
    refine ⟨T, hT, hs, fun v hv ↦ ?_⟩
    have hdiv : H.degree v / k ≤ T.degree v := (ho v hv).trans (hdeg v hv)
    have hpos : 1 ≤ T.degree v := one_le_degree_of_shrinksTo hs hT hV hord hv
    exact ⟨hdiv, real_div_two_mul_le_of_div_le hpos hdiv⟩
  · have hord_pos := hH.order_pos
    have hord1 : H.order = 1 := by omega
    have hsz : H.size = 0 := by have h := hH.size_add_one_eq_order; omega
    have hE0 : E(H) = ∅ := (Set.ncard_eq_zero hH.finite_edgeSet).mp (by rwa [size_def] at hsz)
    obtain ⟨T, hT, hs⟩ := hH.exists_shrinksTo_sym2
    refine ⟨T, hT, hs, fun v _ ↦ ?_⟩
    have hinc0 : H.incEdges v = ∅ := by
      ext e
      simp [hE0]
    have hdeg0 : H.degree v = 0 := by rw [degree_def, hinc0, Set.ncard_empty]
    simp [hdeg0]

/-- **Hylasová–Kaiser bounded-rank hypertree shrinking theorem (`2 ≤ H.order`)**: if `H` is a
sparse hypertree of order at least `2` with `H.IsBounded k` (so automatically `2 ≤ k`), then `H`
shrinks to a tree `T : Graph V (Sym2 V)` such that for every vertex `v ∈ V(H)`,
`max 1 (H.degree v / k) ≤ T.degree v` and `(H.degree v : ℝ) / (2 * k) ≤ (T.degree v : ℝ)`. -/
theorem IsSparseHypertree.exists_shrinking_tree_max_one_div_le_degree {H : Hypergraph V}
    (hH : H.IsSparseHypertree) {k : ℕ} (hk : H.IsBounded k) (hord : 2 ≤ H.order) :
    ∃ T : Graph V (Sym2 V), T.IsTree ∧ H.ShrinksTo T ∧
      ∀ v ∈ V(H), max 1 (H.degree v / k) ≤ T.degree v ∧
        (H.degree v : ℝ) / (2 * (k : ℝ)) ≤ (T.degree v : ℝ) := by
  obtain ⟨T, hT, hs, hbound⟩ := hH.exists_shrinking_tree_div_le_degree fun _ he ↦ hk.ncard_le he
  refine ⟨T, hT, hs, fun v hv ↦ ?_⟩
  have h1 : 1 ≤ T.degree v := one_le_degree_of_shrinksTo hs hT hH.finite_vertexSet hord hv
  obtain ⟨hdiv, hreal⟩ := hbound v hv
  exact ⟨max_le h1 hdiv, hreal⟩

end OrientationStarShrinking

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def finFiveE1 : Set (Fin 5) := ({0, 1, 2} : Finset (Fin 5))

private def finFiveE2 : Set (Fin 5) := ({0, 1, 3} : Finset (Fin 5))

private def finFiveE3 : Set (Fin 5) := ({0, 4} : Finset (Fin 5))

private def finFiveE4 : Set (Fin 5) := ({2, 4} : Finset (Fin 5))

private def finFiveWitness : Hypergraph (Fin 5) where
  vertexSet := Set.univ
  edgeSet := {finFiveE1, finFiveE2, finFiveE3, finFiveE4}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

private lemma finFiveWitness_ne_edges :
    finFiveE1 ≠ finFiveE2 ∧ finFiveE1 ≠ finFiveE3 ∧ finFiveE1 ≠ finFiveE4 ∧
      finFiveE2 ≠ finFiveE3 ∧ finFiveE2 ≠ finFiveE4 ∧ finFiveE3 ≠ finFiveE4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : (2 : Fin 5) ∈ finFiveE2 := h ▸ (by simp [finFiveE1] : (2 : Fin 5) ∈ finFiveE1)
    simp [finFiveE2] at h2
  · have h1 : (1 : Fin 5) ∈ finFiveE3 := h ▸ (by simp [finFiveE1] : (1 : Fin 5) ∈ finFiveE1)
    simp [finFiveE3] at h1
  · have h0 : (0 : Fin 5) ∈ finFiveE4 := h ▸ (by simp [finFiveE1] : (0 : Fin 5) ∈ finFiveE1)
    simp [finFiveE4] at h0
  · have h1 : (1 : Fin 5) ∈ finFiveE3 := h ▸ (by simp [finFiveE2] : (1 : Fin 5) ∈ finFiveE2)
    simp [finFiveE3] at h1
  · have h0 : (0 : Fin 5) ∈ finFiveE4 := h ▸ (by simp [finFiveE2] : (0 : Fin 5) ∈ finFiveE2)
    simp [finFiveE4] at h0
  · have h0 : (0 : Fin 5) ∈ finFiveE4 := h ▸ (by simp [finFiveE3] : (0 : Fin 5) ∈ finFiveE3)
    simp [finFiveE4] at h0

private def finFivePerm : Equiv.Perm (Fin 5) where
  toFun := ![0, 4, 2, 1, 3]
  invFun := ![0, 3, 2, 4, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def finFiveP5 : SimpleGraph (Fin 5) :=
  (SimpleGraph.pathGraph 5).map finFivePerm.toEmbedding

private def finFiveP5Iso : SimpleGraph.pathGraph 5 ≃g finFiveP5 where
  toEquiv := finFivePerm
  map_rel_iff' {a b} := by
    dsimp only [finFiveP5]
    rw [SimpleGraph.map_adj]
    simp only [Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      have hx' : x = a := finFivePerm.injective hx
      have hy' : y = b := finFivePerm.injective hy
      subst hx' hy'
      exact hxy
    · exact fun hab ↦ ⟨a, b, hab, rfl, rfl⟩

private lemma finFiveP5_adj_iff (a b : Fin 5) :
    finFiveP5.Adj a b ↔
      (SimpleGraph.pathGraph 5).Adj (finFivePerm.symm a) (finFivePerm.symm b) := by
  have h := finFiveP5Iso.map_rel_iff (a := finFivePerm.symm a) (b := finFivePerm.symm b)
  rwa [show finFiveP5Iso (finFivePerm.symm a) = a from finFivePerm.apply_symm_apply a,
    show finFiveP5Iso (finFivePerm.symm b) = b from finFivePerm.apply_symm_apply b] at h

private lemma finFiveP5_edgeSet :
    (Graph.ofSimpleGraph finFiveP5).edgeSet = {s(1, 2), s(1, 3), s(0, 4), s(2, 4)} := by
  have hp04 : finFiveP5.Adj 0 4 := (finFiveP5_adj_iff 0 4).mpr (by decide)
  have hp42 : finFiveP5.Adj 4 2 := (finFiveP5_adj_iff 4 2).mpr (by decide)
  have hp21 : finFiveP5.Adj 2 1 := (finFiveP5_adj_iff 2 1).mpr (by decide)
  have hp13 : finFiveP5.Adj 1 3 := (finFiveP5_adj_iff 1 3).mpr (by decide)
  ext q
  induction q using Sym2.ind with | _ a b =>
  simp only [Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hab
    rw [finFiveP5_adj_iff] at hab
    fin_cases a <;> fin_cases b <;> revert hab <;> decide
  · rintro (hq | hq | hq | hq) <;>
      rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp21.symm
    · exact hp21
    · exact hp13
    · exact hp13.symm
    · exact hp04
    · exact hp04.symm
    · exact hp42.symm
    · exact hp42

private lemma finFiveWitness_shrinksTo :
    finFiveWitness.ShrinksTo (Graph.ofSimpleGraph finFiveP5) := by
  classical
  have hET_eq := finFiveP5_edgeSet
  let edgeFun : E(finFiveWitness) → (Graph.ofSimpleGraph finFiveP5).edgeSet := fun e ↦
    if (2 : Fin 5) ∈ (e : Set (Fin 5)) ∧ (1 : Fin 5) ∈ (e : Set (Fin 5)) then
      ⟨s(1, 2), hET_eq ▸ Or.inl rfl⟩
    else if (3 : Fin 5) ∈ (e : Set (Fin 5)) then
      ⟨s(1, 3), hET_eq ▸ Or.inr (Or.inl rfl)⟩
    else if (0 : Fin 5) ∈ (e : Set (Fin 5)) then
      ⟨s(0, 4), hET_eq ▸ Or.inr (Or.inr (Or.inl rfl))⟩
    else
      ⟨s(2, 4), hET_eq ▸ Or.inr (Or.inr (Or.inr rfl))⟩
  have hedge_bij : Function.Bijective edgeFun := by
    refine ⟨fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq ↦ Subtype.ext ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hval : (edgeFun ⟨e₁, he₁⟩).val = (edgeFun ⟨e₂, he₂⟩).val := congrArg Subtype.val hEq
      rcases he₁ with rfl | rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl | rfl <;>
        simp [edgeFun, finFiveE1, finFiveE2, finFiveE3, finFiveE4] at hval ⊢
    · rw [hET_eq] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · refine ⟨⟨finFiveE1, Or.inl rfl⟩, Subtype.ext ?_⟩
        simp [edgeFun, finFiveE1]
      · refine ⟨⟨finFiveE2, Or.inr (Or.inl rfl)⟩, Subtype.ext ?_⟩
        simp [edgeFun, finFiveE2]
      · refine ⟨⟨finFiveE3, Or.inr (Or.inr (Or.inl rfl))⟩, Subtype.ext ?_⟩
        simp [edgeFun, finFiveE3]
      · refine ⟨⟨finFiveE4, Or.inr (Or.inr (Or.inr rfl))⟩, Subtype.ext ?_⟩
        simp [edgeFun, finFiveE4]
  refine ⟨rfl, Equiv.ofBijective edgeFun hedge_bij, fun ⟨e, he⟩ u v huv ↦ ?_⟩
  rw [Equiv.ofBijective_apply] at huv
  simp only [Graph.ofSimpleGraph_isLink] at huv
  rcases he with rfl | rfl | rfl | rfl
  · have hq : s(1, 2) = s(u, v) := by simpa [edgeFun, finFiveE1] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finFiveE1]
  · have hq : s(1, 3) = s(u, v) := by simpa [edgeFun, finFiveE2] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finFiveE2]
  · have hq : s(0, 4) = s(u, v) := by simpa [edgeFun, finFiveE3] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finFiveE3]
  · have hq : s(2, 4) = s(u, v) := by simpa [edgeFun, finFiveE4] using huv.1
    rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [finFiveE4]

/-- **Mixed rank-`3` hypertree shrinking witness on `Fin 5`**: a non-uniform `3`-bounded sparse
hypertree `H` of order `5` with `H.maxRank = 3`, `H.degree 0 = 3`, and an explicit shrinking tree
`T : Graph (Fin 5) (Sym2 (Fin 5))` (`0 - 4 - 2 - 1 - 3`) satisfying the degree lower bound
`max 1 (H.degree v / 3) ≤ T.degree v` everywhere with equality `T.degree 0 = 1` at `v = 0`. -/
theorem exists_rankThree_sparseHypertree_shrinking_witness_fin_five :
    ∃ (H : Hypergraph (Fin 5)) (T : Graph (Fin 5) (Sym2 (Fin 5))),
      H.IsSparseHypertree ∧ H.IsBounded 3 ∧ ¬ H.IsUniform 2 ∧ ¬ H.IsUniform 3 ∧
        H.order = 5 ∧ H.maxRank = 3 ∧ H.degree 0 = 3 ∧ T.IsTree ∧ H.ShrinksTo T ∧
        (∀ v ∈ V(H), max 1 (H.degree v / 3) ≤ T.degree v ∧
          (H.degree v : ℝ) / 6 ≤ (T.degree v : ℝ)) ∧
        T.degree 0 = 1 := by
  classical
  have hP5_tree : finFiveP5.IsTree :=
    finFiveP5Iso.isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one 4)
  let T : Graph (Fin 5) (Sym2 (Fin 5)) := Graph.ofSimpleGraph finFiveP5
  have hT_tree : T.IsTree := ofSimpleGraph_isTree_iff.mpr hP5_tree
  have hs : finFiveWitness.ShrinksTo T := finFiveWitness_shrinksTo
  have hH_tree : finFiveWitness.IsSparseHypertree := .of_shrinksTo Set.finite_univ hs hT_tree
  have hb3 : finFiveWitness.IsBounded 3 := by
    rintro e (rfl | rfl | rfl | rfl) <;>
      · refine ⟨Set.toFinite _, ?_⟩
        simp [finFiveE1, finFiveE2, finFiveE3, finFiveE4]
  have hnot2 : ¬ finFiveWitness.IsUniform 2 := fun hu ↦ by
    have hc := hu.ncard_eq (e := finFiveE1) (Or.inl rfl)
    simp only [finFiveE1, Set.ncard_coe_finset] at hc
    exact absurd hc (by decide)
  have hnot3 : ¬ finFiveWitness.IsUniform 3 := fun hu ↦ by
    have hc := hu.ncard_eq (e := finFiveE3) (Or.inr (Or.inr (Or.inl rfl)))
    simp only [finFiveE3, Set.ncard_coe_finset] at hc
    exact absurd hc (by decide)
  have hord5 : finFiveWitness.order = 5 := by simp [order_def, finFiveWitness]
  have hmax3 : finFiveWitness.maxRank = 3 := by
    refine le_antisymm ((finFiveWitness.maxRank_le_iff_forall_ncard_le Set.finite_univ).mpr
      fun e he ↦ hb3.ncard_le he) ?_
    have hle :=
      finFiveWitness.le_maxRank_of_mem hH_tree.finite_edgeSet (e := finFiveE1) (Or.inl rfl)
    simpa [finFiveE1] using hle
  have hinc0 : finFiveWitness.incEdges 0 = {finFiveE1, finFiveE2, finFiveE3} := by
    ext e
    simp only [mem_incEdges_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, h0⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · simp [finFiveE4] at h0
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [finFiveE1]⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp [finFiveE2]⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [finFiveE3]⟩
  have hdeg0 : finFiveWitness.degree 0 = 3 := by
    obtain ⟨hne12, hne13, -, hne23, -⟩ := finFiveWitness_ne_edges
    rw [degree_def, hinc0, Set.ncard_insert_of_notMem (by simp [hne12, hne13]),
      Set.ncard_insert_of_notMem (by simp [hne23]), Set.ncard_singleton]
  have hincT0 : T.incidenceSet 0 = {s(0, 4)} := by
    ext q
    simp only [Graph.mem_incidenceSet, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw⟩
      have hqE : q ∈ T.edgeSet := hw.edge_mem
      rw [show T.edgeSet = {s(1, 2), s(1, 3), s(0, 4), s(2, 4)} from finFiveP5_edgeSet] at hqE
      rw [Graph.ofSimpleGraph_isLink] at hw
      have hq_link : q = s(0, w) := hw.1
      rcases hqE with rfl | rfl | rfl | rfl
      · have h0 : (0 : Fin 5) ∈ s(1, 2) := by rw [hq_link]; simp
        simp at h0
      · have h0 : (0 : Fin 5) ∈ s(1, 3) := by rw [hq_link]; simp
        simp at h0
      · rfl
      · have h0 : (0 : Fin 5) ∈ s(2, 4) := by rw [hq_link]; simp
        simp at h0
    · rintro rfl
      have hp04 : s(0, 4) ∈ T.edgeSet :=
        (finFiveP5_edgeSet).symm ▸ Or.inr (Or.inr (Or.inl rfl))
      refine ⟨4, ?_⟩
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨rfl, by simpa [T, Graph.edgeSet_ofSimpleGraph, SimpleGraph.mem_edgeSet] using hp04⟩
  have hT_deg0 : T.degree 0 = 1 := by
    have _ : T.Loopless := hT_tree.loopless
    rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def, hincT0, Set.ncard_singleton]
  refine ⟨finFiveWitness, T, hH_tree, hb3, hnot2, hnot3, hord5, hmax3, hdeg0, hT_tree, hs,
    fun v hv ↦ ?_, hT_deg0⟩
  have hdegH_le : finFiveWitness.degree v ≤ 4 := by
    have hsub : finFiveWitness.incEdges v ⊆ E(finFiveWitness) :=
      finFiveWitness.incEdges_subset_edgeSet v
    have hE4 : finFiveWitness.size = 4 := by have h := hH_tree.size_add_one_eq_order; omega
    rw [degree_def, ← hE4, size_def]
    exact Set.ncard_le_ncard hsub hH_tree.finite_edgeSet
  have hdegT_pos : 1 ≤ T.degree v :=
    one_le_degree_of_shrinksTo hs hT_tree Set.finite_univ (by rw [hord5]; decide) hv
  have hdiv1 : finFiveWitness.degree v / 3 ≤ 1 := by omega
  have hdiv_le : max 1 (finFiveWitness.degree v / 3) ≤ T.degree v :=
    max_le hdegT_pos (hdiv1.trans hdegT_pos)
  have hreal : (finFiveWitness.degree v : ℝ) / 6 ≤ (T.degree v : ℝ) := by
    have h4 : (finFiveWitness.degree v : ℝ) ≤ 4 := by exact_mod_cast hdegH_le
    have h1 : (1 : ℝ) ≤ (T.degree v : ℝ) := by exact_mod_cast hdegT_pos
    linarith
  exact ⟨hdiv_le, hreal⟩

/-- **Order-`1` sharpness witness for `2 ≤ H.order`**: the edgeless hypergraph `({0}, ∅)` on
`Fin 1` is a `3`-bounded sparse hypertree (`H.order = 1`) whose unique shrinking tree has
`T.degree 0 = 0 < 1 = max 1 (H.degree 0 / 3)`. -/
theorem exists_orderOne_sparseHypertree_degree_zero_fin_one :
    ∃ H : Hypergraph (Fin 1),
      H.IsSparseHypertree ∧ H.IsBounded 3 ∧ H.order = 1 ∧
        ∀ T : Graph (Fin 1) (Sym2 (Fin 1)), T.IsTree → H.ShrinksTo T →
          T.degree 0 < max 1 (H.degree 0 / 3) := by
  let H : Hypergraph (Fin 1) := trivialOn {0}
  have hH_tree : H.IsSparseHypertree := by
    refine ⟨fun X hXV hXne ↦ ?_, by simp [H]⟩
    have hX0 : X = {0} := Set.Subset.antisymm hXV (Set.singleton_subset_iff.mpr (by
      obtain ⟨x, hx⟩ := hXne
      simpa [Subsingleton.elim x 0] using hx))
    have hsz : (H.induce X).size = 0 := by
      have : E(H.induce X) = ∅ := by ext e; simp [H]
      rw [size_def, this, Set.ncard_empty]
    rw [hsz, hX0, Set.ncard_singleton]
  refine ⟨H, hH_tree, trivialOn_isBounded {0} 3, by simp [H], fun T hT hs ↦ ?_⟩
  have _ : T.Loopless := hT.loopless
  have hinc0 : T.incidenceSet 0 = ∅ := by
    ext e
    simp only [Graph.mem_incidenceSet, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, hy⟩
    have hy0 : y = 0 := Subsingleton.elim y 0
    subst hy0
    exact T.not_isLoopAt e 0 hy
  have hTdeg : T.degree 0 = 0 := by
    rw [Graph.degree_eq_incidenceCount, Graph.incidenceCount_def, hinc0, Set.ncard_empty]
  rw [hTdeg]
  simp [H]

/-- **Sparseness sharpness witness (`K₃`)**: the triangle `K₃ = (⊤ : SimpleGraph (Fin 3))` viewed
as a `2`-bounded hypergraph is not a sparse hypertree and admits no shrinking to any tree
`T : Graph (Fin 3) (Sym2 (Fin 3))`. -/
theorem not_isSparseHypertree_triangle_fin_three :
    let H : Hypergraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toHypergraph
    H.IsBounded 2 ∧ ¬ H.IsSparseHypertree ∧
      ¬ ∃ T : Graph (Fin 3) (Sym2 (Fin 3)), T.IsTree ∧ H.ShrinksTo T := by
  extract_lets H
  have hb2 : H.IsBounded 2 := (⊤ : SimpleGraph (Fin 3)).toHypergraph_isUniform.isBounded
  have hnot_tree : ¬ H.IsSparseHypertree := by
    rw [SimpleGraph.toHypergraph_isSparseHypertree_iff_isTree]
    intro htree
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
    have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by decide
    let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 := .cons h01 (.cons h12 (.cons h20 .nil))
    have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_def p).mpr
      ⟨by rw [SimpleGraph.Walk.isTrail_def]; simp [p], by simp [p], by simp [p]⟩
    exact htree.isAcyclic p hp
  have hnot_sh : ¬ ∃ T : Graph (Fin 3) (Sym2 (Fin 3)), T.IsTree ∧ H.ShrinksTo T := by
    rwa [← isSparseHypertree_iff_exists_shrinksTo_sym2 Set.finite_univ]
  exact ⟨hb2, hnot_tree, hnot_sh⟩

end Witnesses

end Hypergraph
