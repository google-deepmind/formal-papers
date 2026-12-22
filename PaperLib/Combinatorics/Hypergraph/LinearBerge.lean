module

public import PaperLib.Combinatorics.Hypergraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# Linear Uniform Hypergraphs, Primal Degree Scaling, and Linear Berge Extremal Numbers

This module develops linearity on finite `k`-uniform hypergraphs (`TauCeti.UniformHypergraph k V`),
the Gaifman primal `2`-section and unique pair-witness hyperedges of linear uniform hypergraphs,
primal degree scaling, Steiner pair-packing bounds, and the linear Berge extremal number
`TauCeti.UniformHypergraph.linearBergeExtremalNumber`:

1. **Linear uniform hypergraphs (`IsLinear`)**: bridge to `Hypergraph.IsLinear` via `toHypergraph`,
   characterizations by pairwise intersection size `#(e₁ ∩ e₂) ≤ 1`, distinct-vertex uniqueness, and
   pair codegree `H.codegree {u, v} ≤ 1`, together with closure under spanning subhypergraphs,
   vertex-induced subhypergraphs, injective vertex embeddings, bijections, isomorphisms, and the
   complete uniform hypergraph criterion `k ≤ 2 ∨ Fintype.card V ≤ k`.
2. **Primal `2`-section and unique hyperedge witnesses**: `H.primalGraph`, decidability of primal
   adjacency, unique hyperedge witness `IsLinear.uniqueEdge` (`ψ_H(u, v) ∈ H.edges`) for primal
   edges of linear hypergraphs, exact primal degree identity
   `H.primalGraph.degree v = (k - 1) * H.degree v` (`1 ≤ k`) and `3`-uniform specialization
   `H.primalGraph.degree v = 2 * H.degree v`, and Steiner pair-packing bounds
   `k.choose 2 * #H.edges ≤ (Fintype.card V).choose 2` and
   `k * (k - 1) * #H.edges ≤ Fintype.card V * (Fintype.card V - 1)`.
3. **Linear Berge extremal numbers (`linearBergeExtremalNumber`)**: definition over `Fin n`,
   attainment for `F ≠ ⊥`, boundary cases (`F = ⊥` and `n < k`), graph-isomorphism invariance,
   order monotonicity, comparison with `bergeExtremalNumber` and the Steiner pair bound, the
   sub-edge selection bound `linearBergeExtremalNumber k n F ≤ F.extremalNumber n` for `2 ≤ k`, and
   small-order sharpness and strict separation witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `TauCeti.UniformHypergraph.IsLinear`, `isLinear_toHypergraph_iff`,
  `isLinear_iff_card_inter_le_one`, `isLinear_iff_forall_ne_not_mem_both`,
  `isLinear_iff_codegree_pair_le_one`
- `TauCeti.UniformHypergraph.isLinear_empty`, `isLinear_of_le_one`, `IsLinear.of_edges_subset`,
  `IsLinear.induce`, `IsLinear.mapEmb`, `IsLinear.mapEquiv`, `Iso.isLinear_iff`,
  `isLinear_complete_iff`
- `TauCeti.UniformHypergraph.primalGraph`, `primalGraph_adj`, `IsLinear.existsUnique_edge_of_adj`,
  `IsLinear.uniqueEdge`, `IsLinear.eq_uniqueEdge_iff`, `IsLinear.uniqueEdge_symm`,
  `IsLinear.primalGraph_degree_eq`, `IsLinear.primalGraph_degree_eq_two_mul`
- `TauCeti.UniformHypergraph.IsLinear.choose_two_mul_card_edges_le`,
  `IsLinear.card_edges_mul_choose_two_le`, `IsLinear.mul_card_edges_le_card_mul_pred`
- `TauCeti.UniformHypergraph.linearBergeExtremalNumber`,
  `IsLinear.card_edges_le_linearBergeExtremalNumber`, `linearBergeExtremalNumber_le_of_forall`,
  `exists_isLinear_isBergeFree_card_edges_eq`, `linearBergeExtremalNumber_bot`,
  `linearBergeExtremalNumber_eq_zero_of_lt`, `linearBergeExtremalNumber_congr`,
  `linearBergeExtremalNumber_mono_n`, `linearBergeExtremalNumber_mono_n_of_card_le`,
  `linearBergeExtremalNumber_le_bergeExtremalNumber`,
  `choose_two_mul_linearBergeExtremalNumber_le`,
  `linearBergeExtremalNumber_le_extremalNumber`
- `TauCeti.UniformHypergraph.isLinear_singleEdgeThreeFin3`, `twoEdgesThreeFin4`,
  `not_isLinear_twoEdgesThreeFin4`, `linearBergeExtremalNumber_three_four_top_fin3`,
  `linearBergeExtremalNumber_lt_bergeExtremalNumber_fin4`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Linearity of uniform hypergraphs and structural closure -/

section Linearity

variable {k : ℕ} {U V : Type*}

/-- A `k`-uniform hypergraph `H` is **linear** if its underlying simple hypergraph `H.toHypergraph`
is linear, i.e., any two distinct hyperedges of `H` share at most one vertex. -/
def IsLinear (H : UniformHypergraph k V) : Prop :=
  H.toHypergraph.IsLinear

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsLinear`. -/
lemma isLinear_def (H : UniformHypergraph k V) :
    H.IsLinear = H.toHypergraph.IsLinear := by rfl

/-- The set-based bridge `H.toHypergraph` is linear if and only if `H` is linear. -/
@[simp, grind =]
theorem isLinear_toHypergraph_iff {H : UniformHypergraph k V} :
    H.toHypergraph.IsLinear ↔ H.IsLinear := by rfl

/-- Characterization of `H.IsLinear` via subsingleton set intersections of distinct hyperedges. -/
theorem isLinear_iff_subsingleton_inter {H : UniformHypergraph k V} :
    H.IsLinear ↔ ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges →
      e₁ ≠ e₂ → ((e₁ : Set V) ∩ (e₂ : Set V)).Subsingleton := by
  rw [isLinear_def, Hypergraph.isLinear_def]
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    exact h (coe_mem_toHypergraph_edgeSet.mpr he₁) (coe_mem_toHypergraph_edgeSet.mpr he₂)
      fun hEq ↦ hne (Finset.coe_injective hEq)
  · intro h s₁ hs₁ s₂ hs₂ hne
    rw [toHypergraph_edgeSet] at hs₁ hs₂
    rcases hs₁ with ⟨e₁, he₁, rfl⟩
    rcases hs₂ with ⟨e₂, he₂, rfl⟩
    exact h he₁ he₂ fun hEq ↦ hne (congrArg (fun x : Finset V ↦ (x : Set V)) hEq)

/-- A `k`-uniform hypergraph `H` is linear if and only if `#(e₁ ∩ e₂) ≤ 1` for all distinct
hyperedges `e₁, e₂ ∈ H.edges`. -/
theorem isLinear_iff_card_inter_le_one [DecidableEq V] {H : UniformHypergraph k V} :
    H.IsLinear ↔ ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges →
      e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1 := by
  rw [isLinear_iff_subsingleton_inter]
  refine forall₂_congr fun e₁ _ ↦ forall₂_congr fun e₂ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [← Finset.coe_inter, Finset.card_le_one]
  exact ⟨fun h x hx y hy ↦ h hx hy, fun h x hx y hy ↦ h x hx y hy⟩

/-- Distinct hyperedges of a linear `k`-uniform hypergraph intersect in at most one vertex. -/
lemma IsLinear.card_inter_le_one [DecidableEq V] {H : UniformHypergraph k V} (h : H.IsLinear)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges) (hne : e₁ ≠ e₂) :
    #(e₁ ∩ e₂) ≤ 1 :=
  isLinear_iff_card_inter_le_one.mp h he₁ he₂ hne

/-- A `k`-uniform hypergraph `H` is linear if and only if no two distinct vertices `u ≠ v` belong
simultaneously to two distinct hyperedges of `H`. -/
theorem isLinear_iff_forall_ne_not_mem_both {H : UniformHypergraph k V} :
    H.IsLinear ↔ ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges →
      e₁ ≠ e₂ → ∀ ⦃u v : V⦄, u ≠ v → ¬ (u ∈ e₁ ∧ v ∈ e₁ ∧ u ∈ e₂ ∧ v ∈ e₂) := by
  rw [isLinear_iff_subsingleton_inter]
  refine forall₂_congr fun e₁ _ ↦ forall₂_congr fun e₂ _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hsub u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
    exact huv (hsub ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩)
  · intro h u ⟨hu₁, hu₂⟩ v ⟨hv₁, hv₂⟩
    by_contra huv
    exact h huv ⟨hu₁, hv₁, hu₂, hv₂⟩

/-- If `H` is linear and two hyperedges `e₁, e₂ ∈ H.edges` both contain distinct vertices `u ≠ v`,
then `e₁ = e₂`. -/
theorem IsLinear.eq_of_mem_of_ne {H : UniformHypergraph k V} (h : H.IsLinear) {u v : V}
    (huv : u ≠ v) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges)
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  by_contra hne
  exact isLinear_iff_forall_ne_not_mem_both.mp h he₁ he₂ hne huv ⟨hu₁, hv₁, hu₂, hv₂⟩

/-- A `k`-uniform hypergraph `H` is linear if and only if every pair of distinct vertices `u ≠ v`
has pair codegree `H.codegree {u, v} ≤ 1`. -/
theorem isLinear_iff_codegree_pair_le_one [DecidableEq V] {H : UniformHypergraph k V} :
    H.IsLinear ↔ ∀ ⦃u v : V⦄, u ≠ v → H.codegree ({u, v} : Finset V) ≤ 1 := by
  rw [isLinear_iff_forall_ne_not_mem_both]
  constructor
  · intro h u v huv
    rw [codegree_def, Finset.card_le_one]
    intro e₁ he₁ e₂ he₂
    rcases mem_filter.mp he₁ with ⟨he₁M, hsub₁⟩
    rcases mem_filter.mp he₂ with ⟨he₂M, hsub₂⟩
    by_contra hne
    exact h he₁M he₂M hne huv
      ⟨hsub₁ (mem_insert_self u {v}), hsub₁ (mem_insert_of_mem (mem_singleton_self v)),
       hsub₂ (mem_insert_self u {v}), hsub₂ (mem_insert_of_mem (mem_singleton_self v))⟩
  · intro h e₁ he₁ e₂ he₂ hne u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
    have hle := h huv
    rw [codegree_def, Finset.card_le_one] at hle
    have hm₁ : e₁ ∈ H.edges.filter ({u, v} ⊆ ·) :=
      mem_filter.mpr ⟨he₁, insert_subset_iff.mpr ⟨hu₁, singleton_subset_iff.mpr hv₁⟩⟩
    have hm₂ : e₂ ∈ H.edges.filter ({u, v} ⊆ ·) :=
      mem_filter.mpr ⟨he₂, insert_subset_iff.mpr ⟨hu₂, singleton_subset_iff.mpr hv₂⟩⟩
    exact hne (hle e₁ hm₁ e₂ hm₂)

/-- The empty `k`-uniform hypergraph is linear. -/
@[simp]
theorem isLinear_empty : (empty k V).IsLinear := by
  rw [isLinear_iff_forall_ne_not_mem_both]
  intro _ he
  simp at he

/-- Every `k`-uniform hypergraph with `k ≤ 1` is linear. -/
theorem isLinear_of_le_one (H : UniformHypergraph k V) (hk : k ≤ 1) : H.IsLinear := by
  classical
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ _ _ _
  exact (card_le_card inter_subset_left).trans ((H.edge_card e₁ he₁).trans_le hk)

/-- Passing to a spanning subhypergraph preserves linearity. -/
theorem IsLinear.of_edges_subset {H₁ H₂ : UniformHypergraph k V} (h : H₂.IsLinear)
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsLinear := by
  rw [isLinear_iff_subsingleton_inter] at h ⊢
  exact fun _ he₁ _ he₂ hne ↦ h (hsub he₁) (hsub he₂) hne

/-- Every vertex-induced subhypergraph `H.induce S` of a linear `k`-uniform hypergraph is linear. -/
theorem IsLinear.induce [DecidableEq V] {H : UniformHypergraph k V} (h : H.IsLinear)
    (S : Finset V) : (H.induce S).IsLinear :=
  h.of_edges_subset (by rw [edges_induce]; exact filter_subset _ _)

/-- Deleting hyperedges via `sdiff` preserves linearity. -/
theorem IsLinear.sdiff [DecidableEq V] {H₁ : UniformHypergraph k V} (h : H₁.IsLinear)
    (H₂ : UniformHypergraph k V) : (H₁.sdiff H₂).IsLinear :=
  h.of_edges_subset (edges_sdiff_subset H₁ H₂)

/-- Pushing forward a linear `k`-uniform hypergraph along a vertex embedding `f : U ↪ V` preserves
linearity. -/
theorem IsLinear.mapEmb {H : UniformHypergraph k U} (h : H.IsLinear) (f : U ↪ V) :
    (H.map f).IsLinear := by
  rw [isLinear_iff_forall_ne_not_mem_both]
  intro e₁ he₁ e₂ he₂ hne u v huv ⟨hu₁, hv₁, hu₂, hv₂⟩
  rcases mem_map_edges.mp he₁ with ⟨f₁, hf₁, rfl⟩
  rcases mem_map_edges.mp he₂ with ⟨f₂, hf₂, rfl⟩
  rcases mem_map.mp hu₁ with ⟨u₁, hu₁', rfl⟩
  rcases mem_map.mp hv₁ with ⟨v₁, hv₁', rfl⟩
  rcases mem_map.mp hu₂ with ⟨u₂, hu₂', huEq⟩
  rcases mem_map.mp hv₂ with ⟨v₂, hv₂', hvEq⟩
  obtain rfl : u₁ = u₂ := f.injective huEq.symm
  obtain rfl : v₁ = v₂ := f.injective hvEq.symm
  have huv' : u₁ ≠ v₁ := fun hEq ↦ huv (congrArg f hEq)
  exact hne (congrArg (·.map f) (h.eq_of_mem_of_ne huv' hf₁ hf₂ hu₁' hv₁' hu₂' hv₂'))

/-- Pushing forward a linear `k`-uniform hypergraph along a bijection `φ : U ≃ V` preserves
linearity. -/
theorem IsLinear.mapEquiv {H : UniformHypergraph k U} (h : H.IsLinear) (φ : U ≃ V) :
    (H.mapEquiv φ).IsLinear := by
  rw [← map_toEmbedding_eq_mapEquiv]
  exact h.mapEmb φ.toEmbedding

/-- Hypergraph isomorphisms preserve `IsLinear`. -/
theorem Iso.isLinear_iff {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    F.IsLinear ↔ H.IsLinear :=
  ⟨fun h ↦ φ.mapEquiv_eq ▸ h.mapEquiv φ.toEquiv,
   fun h ↦ φ.symm.mapEquiv_eq ▸ h.mapEquiv φ.symm.toEquiv⟩

/-- On a finite vertex type `V`, the complete `k`-uniform hypergraph `complete k V` is linear if
and only if `k ≤ 2` or `Fintype.card V ≤ k`. -/
theorem isLinear_complete_iff [Fintype V] :
    (complete k V).IsLinear ↔ k ≤ 2 ∨ Fintype.card V ≤ k := by
  classical
  constructor
  · intro hlin
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hk, hV⟩
    have hksub : k - 1 ≤ # (univ : Finset V) := by rw [card_univ]; omega
    rcases exists_subset_card_eq hksub with ⟨S, _, hScard⟩
    have hcompl : 1 < #(univ \ S) := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ, hScard]
      omega
    rcases one_lt_card.mp hcompl with ⟨a, ha, b, hb, hab⟩
    have haS : a ∉ S := (mem_sdiff.mp ha).2
    have hbS : b ∉ S := (mem_sdiff.mp hb).2
    let e₁ : Finset V := insert a S
    let e₂ : Finset V := insert b S
    have he₁ : e₁ ∈ (complete k V).edges := by
      rw [mem_edges_complete, card_insert_of_notMem haS, hScard]; omega
    have he₂ : e₂ ∈ (complete k V).edges := by
      rw [mem_edges_complete, card_insert_of_notMem hbS, hScard]; omega
    have hne : e₁ ≠ e₂ := fun hEq ↦ by
      have ha₂ : a ∈ e₂ := hEq ▸ mem_insert_self a S
      rcases mem_insert.mp ha₂ with rfl | haS'
      · exact hab rfl
      · exact haS haS'
    have hle := hlin.card_inter_le_one he₁ he₂ hne
    have hSsub : S ⊆ e₁ ∩ e₂ := subset_inter (subset_insert a S) (subset_insert b S)
    have hScard_le : #S ≤ #(e₁ ∩ e₂) := card_le_card hSsub
    omega
  · rintro (hk | hV)
    · rcases le_or_gt k 1 with hk1 | hk2
      · exact isLinear_of_le_one _ hk1
      · obtain rfl : k = 2 := by omega
        rw [isLinear_iff_card_inter_le_one]
        intro e₁ he₁ e₂ he₂ hne
        by_contra hgt
        have h2 : 2 ≤ #(e₁ ∩ e₂) := by omega
        have hEq₁ : e₁ ∩ e₂ = e₁ := eq_of_subset_of_card_le inter_subset_left
          (by rw [(complete 2 V).edge_card e₁ he₁]; exact h2)
        have hEq₂ : e₁ = e₂ := eq_of_subset_of_card_le (hEq₁ ▸ inter_subset_right)
          (by rw [(complete 2 V).edge_card e₁ he₁, (complete 2 V).edge_card e₂ he₂])
        exact hne hEq₂
    · rw [isLinear_iff_card_inter_le_one]
      intro e₁ he₁ e₂ he₂ hne
      have hc₁ : #e₁ = Fintype.card V := le_antisymm
        ((card_le_univ e₁)) (hV.trans_eq ((complete k V).edge_card e₁ he₁).symm)
      have hc₂ : #e₂ = Fintype.card V := le_antisymm
        ((card_le_univ e₂)) (hV.trans_eq ((complete k V).edge_card e₂ he₂).symm)
      exact absurd ((eq_univ_of_card e₁ hc₁).trans (eq_univ_of_card e₂ hc₂).symm) hne

end Linearity

/-! ### Primal `2`-section, unique pair-witness hyperedges, and primal degree scaling -/

section PrimalGraph

variable {k : ℕ} {V : Type*}

/-- The **primal `2`-section** `G_2(H)` of a `k`-uniform hypergraph `H` on `V`: the simple graph
`H.toHypergraph.primalGraph` in which distinct vertices `u ≠ v` are adjacent iff `{u, v} ⊆ e` for
some `e ∈ H.edges`. -/
def primalGraph (H : UniformHypergraph k V) : SimpleGraph V :=
  H.toHypergraph.primalGraph

/-- Definitional unfolding of `TauCeti.UniformHypergraph.primalGraph`. -/
lemma primalGraph_def (H : UniformHypergraph k V) :
    H.primalGraph = H.toHypergraph.primalGraph := by rfl

/-- Two vertices `u, v : V` are adjacent in `H.primalGraph` iff `u ≠ v` and some hyperedge
`e ∈ H.edges` contains both `u` and `v`. -/
@[simp, grind =]
theorem primalGraph_adj {H : UniformHypergraph k V} {u v : V} :
    H.primalGraph.Adj u v ↔ u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e := by
  rw [primalGraph_def, Hypergraph.primalGraph_adj, Hypergraph.Adj, toHypergraph_edgeSet,
    and_self_left]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨_, ⟨e, he, rfl⟩, hu, hv⟩
    exact ⟨e, he, hu, hv⟩
  · rintro ⟨e, he, hu, hv⟩
    exact ⟨e, ⟨e, he, rfl⟩, hu, hv⟩

/-- Decidability of adjacency in `H.primalGraph` whenever equality on `V` is decidable. -/
instance instDecidableRelPrimalGraphAdj [DecidableEq V] (H : UniformHypergraph k V) :
    DecidableRel H.primalGraph.Adj :=
  fun u v ↦ decidable_of_iff' (u ≠ v ∧ ∃ e ∈ H.edges, u ∈ e ∧ v ∈ e) primalGraph_adj

/-- The primal `2`-section of the empty `k`-uniform hypergraph is the empty graph `⊥`. -/
@[simp]
theorem primalGraph_empty : (empty k V).primalGraph = ⊥ := by
  ext u v
  simp

/-- Monotonicity of `H.primalGraph` with respect to hyperedge inclusion. -/
theorem primalGraph_mono_edges {H₁ H₂ : UniformHypergraph k V} (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.primalGraph ≤ H₂.primalGraph := by
  intro u v hadj
  rcases primalGraph_adj.mp hadj with ⟨hne, e, he, hu, hv⟩
  exact primalGraph_adj.mpr ⟨hne, e, hsub he, hu, hv⟩

/-- The finite neighborhood of `v` in `H.primalGraph` equals the union of `e.erase v` over all
incident hyperedges `e ∈ H.incEdges v`. -/
theorem primalGraph_neighborFinset_eq_biUnion [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    [Fintype (H.primalGraph.neighborSet v)] :
    H.primalGraph.neighborFinset v = (H.incEdges v).biUnion (·.erase v) := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, primalGraph_adj, mem_biUnion, mem_incEdges_iff,
    mem_erase]
  refine ⟨?_, ?_⟩
  · rintro ⟨hne, e, he, hv, hw⟩
    exact ⟨e, ⟨he, hv⟩, hne.symm, hw⟩
  · rintro ⟨e, ⟨he, hv⟩, hne, hw⟩
    exact ⟨hne.symm, e, he, hv, hw⟩

/-- In a linear `k`-uniform hypergraph `H`, every primal edge `u ~ v` in `H.primalGraph` is
contained in a unique hyperedge `e ∈ H.edges`. -/
theorem IsLinear.existsUnique_edge_of_adj {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) :
    ∃! e : Finset V, e ∈ H.edges ∧ u ∈ e ∧ v ∈ e := by
  rcases primalGraph_adj.mp hadj with ⟨hne, e, he, hu, hv⟩
  refine ⟨e, ⟨he, hu, hv⟩, fun e' ⟨he', hu', hv'⟩ ↦ ?_⟩
  exact hlin.eq_of_mem_of_ne hne he' he hu' hv' hu hv

/-- The **unique hyperedge witness** `ψ_H(u, v) ∈ H.edges` containing both endpoints of an edge
`hadj : H.primalGraph.Adj u v` in a linear `k`-uniform hypergraph `H`. -/
noncomputable def IsLinear.uniqueEdge {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) : Finset V :=
  (hlin.existsUnique_edge_of_adj hadj).choose

/-- The unique pair-witness hyperedge `hlin.uniqueEdge hadj` belongs to `H.edges`. -/
@[simp]
theorem IsLinear.uniqueEdge_mem {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) :
    hlin.uniqueEdge hadj ∈ H.edges :=
  (hlin.existsUnique_edge_of_adj hadj).choose_spec.1.1

/-- The left endpoint `u` belongs to `hlin.uniqueEdge hadj`. -/
@[simp]
theorem IsLinear.left_mem_uniqueEdge {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) :
    u ∈ hlin.uniqueEdge hadj :=
  (hlin.existsUnique_edge_of_adj hadj).choose_spec.1.2.1

/-- The right endpoint `v` belongs to `hlin.uniqueEdge hadj`. -/
@[simp]
theorem IsLinear.right_mem_uniqueEdge {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) :
    v ∈ hlin.uniqueEdge hadj :=
  (hlin.existsUnique_edge_of_adj hadj).choose_spec.1.2.2

/-- Characterization of `hlin.uniqueEdge hadj`: a hyperedge `e ∈ H.edges` contains both `u` and `v`
if and only if `e = hlin.uniqueEdge hadj`. -/
theorem IsLinear.eq_uniqueEdge_iff {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) {e : Finset V} (he : e ∈ H.edges) :
    (u ∈ e ∧ v ∈ e) ↔ e = hlin.uniqueEdge hadj :=
  ⟨fun ⟨hu, hv⟩ ↦ (hlin.existsUnique_edge_of_adj hadj).choose_spec.2 e ⟨he, hu, hv⟩,
   fun hEq ↦ hEq ▸ ⟨hlin.left_mem_uniqueEdge hadj, hlin.right_mem_uniqueEdge hadj⟩⟩

/-- If `e ∈ H.edges` contains both endpoints of `hadj : H.primalGraph.Adj u v`, then
`hlin.uniqueEdge hadj = e`. -/
theorem IsLinear.uniqueEdge_eq_of_mem {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) {e : Finset V} (he : e ∈ H.edges)
    (hu : u ∈ e) (hv : v ∈ e) : hlin.uniqueEdge hadj = e :=
  ((hlin.eq_uniqueEdge_iff hadj he).mp ⟨hu, hv⟩).symm

/-- Symmetry of the unique pair-witness hyperedge `hlin.uniqueEdge`: swapping `u` and `v` yields
the same hyperedge. -/
theorem IsLinear.uniqueEdge_symm {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (hadj : H.primalGraph.Adj u v) :
    hlin.uniqueEdge hadj.symm = hlin.uniqueEdge hadj :=
  hlin.uniqueEdge_eq_of_mem hadj.symm (hlin.uniqueEdge_mem hadj)
    (hlin.right_mem_uniqueEdge hadj) (hlin.left_mem_uniqueEdge hadj)

/-- **Subtraction-free primal degree identity**: in any linear `k`-uniform hypergraph `H`, every
vertex `v` satisfies `H.primalGraph.degree v + H.degree v = k * H.degree v`. -/
theorem IsLinear.primalGraph_degree_add_degree_eq [DecidableEq V] {H : UniformHypergraph k V}
    (hlin : H.IsLinear) (v : V) [Fintype (H.primalGraph.neighborSet v)] :
    H.primalGraph.degree v + H.degree v = k * H.degree v := by
  have hdisj : (H.incEdges v : Set (Finset V)).PairwiseDisjoint (·.erase v) := by
    intro e₁ he₁ e₂ he₂ hne
    rcases mem_incEdges_iff.mp he₁ with ⟨he₁M, hv₁⟩
    rcases mem_incEdges_iff.mp he₂ with ⟨he₂M, hv₂⟩
    refine disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases mem_erase.mp hw₁ with ⟨hwv, hw₁M⟩
    exact hne (hlin.eq_of_mem_of_ne hwv he₁M he₂M hw₁M hv₁ (mem_erase.mp hw₂).2 hv₂)
  have hc1 : #(H.incEdges v) = ∑ _e ∈ H.incEdges v, 1 := by simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, H.primalGraph_neighborFinset_eq_biUnion v,
    card_biUnion hdisj, degree_def, hc1, ← sum_add_distrib]
  have hterm : ∀ e ∈ H.incEdges v, #(e.erase v) + 1 = k := fun e he ↦ by
    rcases mem_incEdges_iff.mp he with ⟨heM, hv⟩
    rw [card_erase_add_one hv, H.edge_card e heM]
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm, ← hc1]

/-- **Primal degree scaling for linear uniform hypergraphs**: in a linear `k`-uniform hypergraph
`H` with `1 ≤ k`, every vertex `v` satisfies `H.primalGraph.degree v = (k - 1) * H.degree v`. -/
theorem IsLinear.primalGraph_degree_eq [DecidableEq V] {H : UniformHypergraph k V}
    (hlin : H.IsLinear) (hk : 1 ≤ k) (v : V) [Fintype (H.primalGraph.neighborSet v)] :
    H.primalGraph.degree v = (k - 1) * H.degree v := by
  apply Nat.add_right_cancel (m := H.degree v)
  have hmul : (k - 1) * H.degree v + H.degree v = k * H.degree v := by
    calc (k - 1) * H.degree v + H.degree v
        = (k - 1) * H.degree v + 1 * H.degree v := by rw [one_mul]
      _ = (k - 1 + 1) * H.degree v := (add_mul (k - 1) 1 (H.degree v)).symm
      _ = k * H.degree v := by rw [Nat.sub_add_cancel hk]
  rw [hlin.primalGraph_degree_add_degree_eq v, hmul]

/-- **Primal degree identity for linear `3`-uniform hypergraphs**: every vertex `v` satisfies
`H.primalGraph.degree v = 2 * H.degree v`. -/
theorem IsLinear.primalGraph_degree_eq_two_mul [DecidableEq V] {H : UniformHypergraph 3 V}
    (hlin : H.IsLinear) (v : V) [Fintype (H.primalGraph.neighborSet v)] :
    H.primalGraph.degree v = 2 * H.degree v :=
  hlin.primalGraph_degree_eq (by decide) v

end PrimalGraph

/-! ### Steiner pair-packing bounds for linear uniform hypergraphs -/

section PairPacking

variable {k : ℕ} {V : Type*}

/-- **Steiner pair-packing bound**: in any linear `k`-uniform hypergraph `H` on a finite vertex
type `V`, `k.choose 2 * #H.edges ≤ (Fintype.card V).choose 2`. -/
theorem IsLinear.choose_two_mul_card_edges_le [Fintype V] {H : UniformHypergraph k V}
    (hlin : H.IsLinear) : k.choose 2 * #H.edges ≤ (Fintype.card V).choose 2 := by
  classical
  have hsub : H.edges.biUnion (fun e ↦ e.powersetCard 2) ⊆ univ.powersetCard 2 := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨e, _, hp_e⟩
    exact mem_powersetCard.mpr ⟨subset_univ p, (mem_powersetCard.mp hp_e).2⟩
  have hdisj : (H.edges : Set (Finset V)).PairwiseDisjoint (fun e ↦ e.powersetCard 2) := by
    intro e₁ he₁ e₂ he₂ hne
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    rcases mem_powersetCard.mp hp₁ with ⟨hp_sub₁, hp_card⟩
    have hp_sub₂ : p ⊆ e₂ := (mem_powersetCard.mp hp₂).1
    have hle := (card_le_card (subset_inter hp_sub₁ hp_sub₂)).trans
      (hlin.card_inter_le_one he₁ he₂ hne)
    omega
  have hcard : #(H.edges.biUnion (fun e ↦ e.powersetCard 2)) = k.choose 2 * #H.edges := by
    rw [card_biUnion hdisj]
    have hterm : ∀ e ∈ H.edges, #(e.powersetCard 2) = k.choose 2 := fun e he ↦ by
      rw [card_powersetCard, H.edge_card e he]
    rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
  calc k.choose 2 * #H.edges
      = #(H.edges.biUnion (fun e ↦ e.powersetCard 2)) := hcard.symm
    _ ≤ #(univ.powersetCard 2 : Finset (Finset V)) := card_le_card hsub
    _ = (Fintype.card V).choose 2 := by rw [card_powersetCard, card_univ]

/-- Commuted multiplication form of `IsLinear.choose_two_mul_card_edges_le`. -/
theorem IsLinear.card_edges_mul_choose_two_le [Fintype V] {H : UniformHypergraph k V}
    (hlin : H.IsLinear) : #H.edges * k.choose 2 ≤ (Fintype.card V).choose 2 := by
  rw [mul_comm]
  exact hlin.choose_two_mul_card_edges_le

/-- Expanded polynomial form of the Steiner pair-packing bound:
`k * (k - 1) * #H.edges ≤ Fintype.card V * (Fintype.card V - 1)`. -/
theorem IsLinear.mul_card_edges_le_card_mul_pred [Fintype V] {H : UniformHypergraph k V}
    (hlin : H.IsLinear) :
    k * (k - 1) * #H.edges ≤ Fintype.card V * (Fintype.card V - 1) := by
  have h2 := Nat.mul_le_mul_left 2 hlin.choose_two_mul_card_edges_le
  have hk : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self k))
  have hV : 2 * (Fintype.card V).choose 2 = Fintype.card V * (Fintype.card V - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (Fintype.card V)))
  rwa [← mul_assoc, hk, hV] at h2

end PairPacking

/-! ### Linear Berge extremal numbers and graph-Turán comparison -/

section LinearBergeExtremal

variable {k : ℕ} {W W₁ W₂ : Type*}

/-- The **linear Berge extremal number** $\mathrm{ex}_k^{\mathrm{lin}}(n, \mathrm{Berge}\text{-}F)$:
the supremum of `#H.edges` over all linear Berge-`F`-free `k`-uniform hypergraphs `H` on `Fin n`
(with `sSup ∅ = 0` in `ℕ`). -/
noncomputable def linearBergeExtremalNumber (k n : ℕ) (F : SimpleGraph W) : ℕ :=
  sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n), H.IsLinear ∧ H.IsBergeFree F ∧ #H.edges = m}

/-- Definitional unfolding of `TauCeti.UniformHypergraph.linearBergeExtremalNumber`. -/
lemma linearBergeExtremalNumber_def (k n : ℕ) (F : SimpleGraph W) :
    linearBergeExtremalNumber k n F =
      sSup {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
        H.IsLinear ∧ H.IsBergeFree F ∧ #H.edges = m} := by rfl

private lemma bddAbove_linearBergeFree_set (k n : ℕ) (F : SimpleGraph W) :
    BddAbove {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
      H.IsLinear ∧ H.IsBergeFree F ∧ #H.edges = m} :=
  ⟨n.choose k, by rintro _ ⟨H, _, _, rfl⟩; simpa using H.card_edges_le⟩

/-- Every linear Berge-`F`-free `k`-uniform hypergraph `H` on `Fin n` satisfies
`#H.edges ≤ linearBergeExtremalNumber k n F`. -/
theorem IsLinear.card_edges_le_linearBergeExtremalNumber {n : ℕ} {H : UniformHypergraph k (Fin n)}
    {F : SimpleGraph W} (hlin : H.IsLinear) (hfree : H.IsBergeFree F) :
    #H.edges ≤ linearBergeExtremalNumber k n F :=
  le_csSup (bddAbove_linearBergeFree_set k n F) ⟨H, hlin, hfree, rfl⟩

/-- If `#H.edges ≤ M` for every linear Berge-`F`-free `k`-uniform hypergraph `H` on `Fin n`, then
`linearBergeExtremalNumber k n F ≤ M`. -/
theorem linearBergeExtremalNumber_le_of_forall {n M : ℕ} {F : SimpleGraph W}
    (h : ∀ H : UniformHypergraph k (Fin n), H.IsLinear → H.IsBergeFree F → #H.edges ≤ M) :
    linearBergeExtremalNumber k n F ≤ M := by
  rw [linearBergeExtremalNumber_def]
  rcases ({m : ℕ | ∃ H : UniformHypergraph k (Fin n),
      H.IsLinear ∧ H.IsBergeFree F ∧ #H.edges = m}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, sSup_empty]
    exact Nat.zero_le M
  · exact csSup_le hne fun _ ⟨H, hlin, hfree, hm⟩ ↦ hm ▸ h H hlin hfree

/-- **Attainment of `linearBergeExtremalNumber`**: whenever `F ≠ ⊥`, there exists a linear
Berge-`F`-free `k`-uniform hypergraph `H` on `Fin n` with
`#H.edges = linearBergeExtremalNumber k n F`. -/
theorem exists_isLinear_isBergeFree_card_edges_eq (k n : ℕ) {F : SimpleGraph W} (hF : F ≠ ⊥) :
    ∃ H : UniformHypergraph k (Fin n),
      H.IsLinear ∧ H.IsBergeFree F ∧ #H.edges = linearBergeExtremalNumber k n F := by
  have hne : {m : ℕ | ∃ H : UniformHypergraph k (Fin n),
      H.IsLinear ∧ H.IsBergeFree F ∧ #H.edges = m}.Nonempty :=
    ⟨0, empty k (Fin n), isLinear_empty, isBergeFree_empty_of_ne_bot hF, by simp [edges_empty]⟩
  exact Nat.sSup_mem hne (bddAbove_linearBergeFree_set k n F)

/-- Whenever `W` embeds injectively into `Fin n`, every `k`-uniform hypergraph on `Fin n` contains
a Berge copy of the edgeless graph `⊥ : SimpleGraph W`, so
`linearBergeExtremalNumber k n ⊥ = 0`. -/
theorem linearBergeExtremalNumber_bot (k n : ℕ) (hW : Nonempty (W ↪ Fin n)) :
    linearBergeExtremalNumber k n (⊥ : SimpleGraph W) = 0 := by
  rcases hW with ⟨emb⟩
  refine Nat.eq_zero_of_le_zero (linearBergeExtremalNumber_le_of_forall fun H _ hfree ↦ ?_)
  exfalso
  rw [isBergeFree_iff, containsBerge_iff] at hfree
  exact hfree ⟨{
    toVert := emb
    toEdge := ⟨fun e ↦ False.elim (by simpa using e.property), fun e ↦ False.elim
        (by simpa using e.property)⟩
    mem_toEdge := fun e ↦ False.elim (by simpa using e.property) }⟩

/-- On a finite vertex type `W` with `Nat.card W ≤ n`,
`linearBergeExtremalNumber k n (⊥ : SimpleGraph W) = 0`. -/
theorem linearBergeExtremalNumber_bot_of_card_le [Finite W] (k : ℕ) {n : ℕ}
    (hW : Nat.card W ≤ n) : linearBergeExtremalNumber k n (⊥ : SimpleGraph W) = 0 := by
  have : Fintype W := Fintype.ofFinite W
  have hle : Fintype.card W ≤ Fintype.card (Fin n) := by
    simpa [Nat.card_eq_fintype_card] using hW
  exact linearBergeExtremalNumber_bot k n (Function.Embedding.nonempty_of_card_le hle)

/-- When `n < k`, no `k`-element subset of `Fin n` exists, so
`linearBergeExtremalNumber k n F = 0`. -/
theorem linearBergeExtremalNumber_eq_zero_of_lt {n : ℕ} (hn : n < k)
    (F : SimpleGraph W) : linearBergeExtremalNumber k n F = 0 := by
  refine Nat.eq_zero_of_le_zero (linearBergeExtremalNumber_le_of_forall fun H _ _ ↦ ?_)
  have hle : #H.edges ≤ n.choose k := by simpa using H.card_edges_le
  rwa [Nat.choose_eq_zero_of_lt hn] at hle

/-- Isomorphic pattern graphs have equal linear Berge extremal numbers. -/
theorem linearBergeExtremalNumber_congr (k n : ℕ) {F₁ : SimpleGraph W₁} {F₂ : SimpleGraph W₂}
    (eF : F₁ ≃g F₂) :
    linearBergeExtremalNumber k n F₁ = linearBergeExtremalNumber k n F₂ := by
  rw [linearBergeExtremalNumber_def, linearBergeExtremalNumber_def]
  congr 1; ext m
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ by
    simp only [isBergeFree_iff]
    exact not_congr (containsBerge_congr eF (Iso.refl H))

private lemma isBergeFree_map_of_support_eq_univ {V₁ V₂ : Type*}
    {H : UniformHypergraph k V₁} {F : SimpleGraph W} (hsupp : F.support = Set.univ)
    (hfree : H.IsBergeFree F) (f : V₁ ↪ V₂) : (H.map f).IsBergeFree F := by
  rw [isBergeFree_iff, containsBerge_iff] at hfree ⊢
  rintro ⟨b⟩
  have hmemRange : ∀ w : W, b.toVert w ∈ Set.range f := by
    intro w
    have hw : w ∈ F.support := hsupp ▸ Set.mem_univ w
    rcases (F.mem_support).mp hw with ⟨w', hadj⟩
    let eF : F.edgeSet := ⟨s(w, w'), F.mem_edgeSet.mpr hadj⟩
    have hwE : b.toVert w ∈ (b.toEdge eF).val := b.mem_toEdge eF (Sym2.mem_mk_left w w')
    rcases mem_map_edges.mp (b.toEdge eF).property with ⟨e₀, _, hEq⟩
    rw [← hEq] at hwE
    rcases mem_map.mp hwE with ⟨v, _, hvEq⟩
    exact ⟨v, hvEq⟩
  choose g hg using hmemRange
  have hginj : Function.Injective g := fun w₁ w₂ hEq ↦
    b.toVert.injective (by rw [← hg w₁, ← hg w₂, hEq])
  have heOrig : ∀ e : F.edgeSet, ∃ e₀ ∈ H.edges, e₀.map f = (b.toEdge e).val :=
    fun e ↦ mem_map_edges.mp (b.toEdge e).property
  choose eMap heMap_mem heMap_eq using heOrig
  refine hfree ⟨{
    toVert := ⟨g, hginj⟩
    toEdge := ⟨fun e ↦ ⟨eMap e, heMap_mem e⟩, fun e₁ e₂ hEq ↦ by
      apply b.toEdge.injective
      ext1
      rw [← heMap_eq e₁, ← heMap_eq e₂, Subtype.mk.inj hEq]⟩
    mem_toEdge := fun e {w} hw ↦ by
      have hw' : f (g w) ∈ (eMap e).map f := by
        rw [hg w, heMap_eq e]
        exact b.mem_toEdge e hw
      exact (mem_map' f).mp hw' }⟩

/-- **Order monotonicity of `linearBergeExtremalNumber`** for graphs without isolated vertices:
if `F.support = Set.univ` and `n₁ ≤ n₂`, then
`linearBergeExtremalNumber k n₁ F ≤ linearBergeExtremalNumber k n₂ F`. -/
theorem linearBergeExtremalNumber_mono_n {n₁ n₂ : ℕ} {F : SimpleGraph W}
    (hsupp : F.support = Set.univ) (hn : n₁ ≤ n₂) :
    linearBergeExtremalNumber k n₁ F ≤ linearBergeExtremalNumber k n₂ F := by
  refine linearBergeExtremalNumber_le_of_forall fun H hlin hfree ↦ ?_
  let ι : Fin n₁ ↪ Fin n₂ := Fin.castLEEmb hn
  have hlin' : (H.map ι).IsLinear := hlin.mapEmb ι
  have hfree' : (H.map ι).IsBergeFree F := isBergeFree_map_of_support_eq_univ hsupp hfree ι
  simpa [card_edges_map] using hlin'.card_edges_le_linearBergeExtremalNumber hfree'

/-- **Order monotonicity of `linearBergeExtremalNumber`** on finite pattern graphs once
`Nat.card W ≤ n₁`: for `n₁ ≤ n₂`,
`linearBergeExtremalNumber k n₁ F ≤ linearBergeExtremalNumber k n₂ F`. -/
theorem linearBergeExtremalNumber_mono_n_of_card_le [Finite W] {n₁ n₂ : ℕ} {F : SimpleGraph W}
    (hW : Nat.card W ≤ n₁) (hn : n₁ ≤ n₂) :
    linearBergeExtremalNumber k n₁ F ≤ linearBergeExtremalNumber k n₂ F := by
  have hsupp_ind : (F.induce F.support).support = Set.univ := by
    ext ⟨w, hw⟩
    simp only [SimpleGraph.mem_support, SimpleGraph.induce_adj, Set.mem_univ, iff_true]
    rcases (F.mem_support).mp hw with ⟨w', hadj⟩
    exact ⟨⟨w', hadj.mem_support_right⟩, hadj⟩
  have hEq : ∀ {m : ℕ}, Nat.card W ≤ m →
      linearBergeExtremalNumber k m F = linearBergeExtremalNumber k m (F.induce F.support) := by
    intro m hm
    have hm' : Nat.card W ≤ Nat.card (Fin m) := by simpa using hm
    rw [linearBergeExtremalNumber_def, linearBergeExtremalNumber_def]
    congr 1; ext c
    simp only [Set.mem_ofPred_eq, isBergeFree_iff]
    exact exists_congr fun H ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      not_congr (containsBerge_induce_support_iff hm')
  rw [hEq hW, hEq (hW.trans hn)]
  exact linearBergeExtremalNumber_mono_n hsupp_ind hn

/-- Dropping linearity shows `linearBergeExtremalNumber k n F ≤ bergeExtremalNumber k n F`. -/
theorem linearBergeExtremalNumber_le_bergeExtremalNumber (k n : ℕ) (F : SimpleGraph W) :
    linearBergeExtremalNumber k n F ≤ bergeExtremalNumber k n F :=
  linearBergeExtremalNumber_le_of_forall fun _ _ hfree ↦ card_edges_le_bergeExtremalNumber hfree

/-- **Steiner pair-packing bound for `linearBergeExtremalNumber`**:
`k.choose 2 * linearBergeExtremalNumber k n F ≤ n.choose 2`. -/
theorem choose_two_mul_linearBergeExtremalNumber_le (k n : ℕ) (F : SimpleGraph W) :
    k.choose 2 * linearBergeExtremalNumber k n F ≤ n.choose 2 := by
  rw [linearBergeExtremalNumber_def]
  rcases ({m : ℕ | ∃ H : UniformHypergraph k (Fin n),
      H.IsLinear ∧ H.IsBergeFree F ∧ #H.edges = m}).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]; simp
  · rcases Nat.sSup_mem hne (bddAbove_linearBergeFree_set k n F) with ⟨H, hlin, _, hEq⟩
    rw [← hEq]
    simpa using hlin.choose_two_mul_card_edges_le

/-- **Graph-Turán comparison for linear Berge extremal numbers**: for `2 ≤ k`, selecting one
`2`-element sub-edge from each hyperedge shows
`linearBergeExtremalNumber k n F ≤ F.extremalNumber n`. -/
theorem linearBergeExtremalNumber_le_extremalNumber {k : ℕ} (hk : 2 ≤ k) (n : ℕ)
    (F : SimpleGraph W) :
    linearBergeExtremalNumber k n F ≤ F.extremalNumber n := by
  refine linearBergeExtremalNumber_le_of_forall fun H hlin hfree ↦ ?_
  have hne2 : ∀ e : H.edges, (e.val.powersetCard 2).Nonempty := fun e ↦ by
    rw [← card_pos, card_powersetCard, H.edge_card e.val e.property]
    exact Nat.choose_pos hk
  let σ : H.edges → Finset (Fin n) := fun e ↦ (hne2 e).choose
  have hσ_mem : ∀ e : H.edges, σ e ∈ e.val.powersetCard 2 := fun e ↦ (hne2 e).choose_spec
  have hσ_sub : ∀ e : H.edges, σ e ⊆ e.val := fun e ↦ (mem_powersetCard.mp (hσ_mem e)).1
  have hσ_card : ∀ e : H.edges, #(σ e) = 2 := fun e ↦ (mem_powersetCard.mp (hσ_mem e)).2
  have hσ_inj : Function.Injective σ := by
    intro e₁ e₂ hEq
    by_contra hne
    have hne' : e₁.val ≠ e₂.val := fun h ↦ hne (Subtype.ext h)
    have hsub : σ e₁ ⊆ e₁.val ∩ e₂.val := subset_inter (hσ_sub e₁) (hEq ▸ hσ_sub e₂)
    have hle := (card_le_card hsub).trans (hlin.card_inter_le_one e₁.property e₂.property hne')
    have hc := hσ_card e₁
    omega
  let G : SimpleGraph (Fin n) := {
    Adj u v := u ≠ v ∧ ∃ e : H.edges, ({u, v} : Finset (Fin n)) = σ e
    symm := ⟨fun _ _ ⟨hne, e, hEq⟩ ↦ ⟨hne.symm, e, by rwa [pair_comm]⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  classical
  have hGfree : F.Free G := by
    rintro ⟨c⟩
    have hex : ∀ f : F.edgeSet, ∃ e : H.edges, (c.mapEdgeSet f).val.toFinset = σ e := by
      intro f
      rcases f with ⟨s, hs⟩
      refine Sym2.ind (fun u v huv ↦ ?_) s hs
      have hadjG : G.Adj (c u) (c v) := c.toHom.map_adj (F.mem_edgeSet.mp huv)
      rcases hadjG.2 with ⟨e, heEq⟩
      refine ⟨e, ?_⟩
      have htf : ((c.mapEdgeSet ⟨s(u, v), huv⟩).val).toFinset = {c u, c v} := by
        ext x; simp [SimpleGraph.Copy.mapEdgeSet]
      exact htf.trans heEq
    choose eOf heOf using hex
    have heOf_inj : Function.Injective eOf := by
      intro f₁ f₂ hEq
      have htfEq : (c.mapEdgeSet f₁).val.toFinset = (c.mapEdgeSet f₂).val.toFinset := by
        rw [heOf f₁, heOf f₂, hEq]
      have hsEq : (c.mapEdgeSet f₁).val = (c.mapEdgeSet f₂).val :=
        Sym2.ext fun x ↦ by simpa using congrArg (x ∈ ·) htfEq
      exact c.mapEdgeSet.injective (Subtype.ext hsEq)
    rw [isBergeFree_iff, containsBerge_iff] at hfree
    refine hfree ⟨{
      toVert := c.toEmbedding
      toEdge := ⟨eOf, heOf_inj⟩
      mem_toEdge := fun f {w} hw ↦ by
        have hmem_tf : c w ∈ (c.mapEdgeSet f).val.toFinset := by
          rw [Sym2.mem_toFinset]
          exact Sym2.mem_map.mpr ⟨w, hw, rfl⟩
        rw [heOf f] at hmem_tf
        exact hσ_sub (eOf f) hmem_tf }⟩
  have hcardEq : #H.edges = #G.edgeFinset := by
    have himg : G.edgeFinset.image Sym2.toFinset = univ.image σ := by
      ext p
      simp only [mem_image, SimpleGraph.mem_edgeFinset, mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine Sym2.ind (fun u v huv ↦ ?_) s hs
        rcases (G.mem_edgeSet.mp huv).2 with ⟨e, heEq⟩
        refine ⟨e, heEq.symm.trans ?_⟩
        ext x; simp
      · rintro ⟨e, rfl⟩
        rcases card_eq_two.mp (hσ_card e) with ⟨u, v, huv, hpair⟩
        refine ⟨s(u, v), G.mem_edgeSet.mpr ⟨huv, e, hpair.symm⟩, ?_⟩
        ext x; simp [hpair]
    have hinj_tf : Set.InjOn (Sym2.toFinset : Sym2 (Fin n) → Finset (Fin n)) G.edgeFinset :=
      fun s₁ _ s₂ _ hEq ↦ Sym2.ext fun x ↦ by simpa using congrArg (x ∈ ·) hEq
    have h1 : #(G.edgeFinset.image Sym2.toFinset) = #G.edgeFinset := card_image_of_injOn hinj_tf
    have h2 : #(univ.image σ) = #H.edges := by
      rw [card_image_of_injective univ hσ_inj, card_univ, Fintype.card_coe]
    rw [← h2, ← himg, h1]
  rw [hcardEq]
  simpa using SimpleGraph.card_edgeFinset_le_extremalNumber hGfree

end LinearBergeExtremal

/-! ### Small-order sharpness and strict separation witnesses -/

section Witnesses

/-- The single-hyperedge `3`-uniform hypergraph `singleEdgeThreeFin3` on `Fin 3` is linear. -/
theorem isLinear_singleEdgeThreeFin3 : singleEdgeThreeFin3.IsLinear := by
  rw [isLinear_iff_card_inter_le_one]
  intro e₁ he₁ e₂ he₂ hne
  rw [edges_singleEdgeThreeFin3, mem_singleton] at he₁ he₂
  exact absurd (he₁.trans he₂.symm) hne

/-- Concrete `2`-edge `3`-uniform hypergraph `({0, 1, 2}, {0, 1, 3})` on `Fin 4`, witnessing a
Berge-`K_3`-free `3`-uniform hypergraph that is not linear. -/
def twoEdgesThreeFin4 : UniformHypergraph 3 (Fin 4) where
  edges := {{0, 1, 2}, {0, 1, 3}}
  edge_card := by decide

/-- `twoEdgesThreeFin4` has exactly `2` hyperedges. -/
@[simp]
theorem card_edges_twoEdgesThreeFin4 : #twoEdgesThreeFin4.edges = 2 := by
  decide

/-- `twoEdgesThreeFin4` is not linear because `{0, 1, 2}` and `{0, 1, 3}` share two vertices. -/
theorem not_isLinear_twoEdgesThreeFin4 : ¬ twoEdgesThreeFin4.IsLinear := by
  intro hlin
  have hle := hlin.card_inter_le_one (e₁ := {0, 1, 2}) (by decide)
    (e₂ := {0, 1, 3}) (by decide) (by decide)
  revert hle
  decide

/-- `twoEdgesThreeFin4` is Berge-`K_3`-free because `K_3` has `3` edges while `twoEdgesThreeFin4`
has only `2` hyperedges. -/
theorem isBergeFree_twoEdgesThreeFin4_top_fin3 :
    twoEdgesThreeFin4.IsBergeFree (⊤ : SimpleGraph (Fin 3)) := by
  rw [isBergeFree_iff, containsBerge_iff]
  rintro ⟨b⟩
  have hle := Fintype.card_le_of_injective b.toEdge b.toEdge.injective
  have hc₁ : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
    rw [Fintype.card_ofFinset]
    decide
  have hc₂ : Fintype.card twoEdgesThreeFin4.edges = 2 := by
    rw [Fintype.card_coe, card_edges_twoEdgesThreeFin4]
  omega

/-- Every linear `3`-uniform hypergraph on `Fin 4` has at most `1` hyperedge, since any two
distinct `3`-subsets of `Fin 4` intersect in at least `2` vertices. -/
theorem card_edges_le_one_of_isLinear_three_fin4 {H : UniformHypergraph 3 (Fin 4)}
    (hlin : H.IsLinear) : #H.edges ≤ 1 := by
  by_contra hgt
  have h1 : 1 < #H.edges := by omega
  rcases one_lt_card.mp h1 with ⟨e₁, he₁, e₂, he₂, hne⟩
  have hunion : #(e₁ ∪ e₂) ≤ 4 := (card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hsum := card_union_add_card_inter e₁ e₂
  have hc₁ := H.edge_card e₁ he₁
  have hc₂ := H.edge_card e₂ he₂
  have hinter := hlin.card_inter_le_one he₁ he₂ hne
  omega

/-- Exact value $\mathrm{ex}_3^{\mathrm{lin}}(4, \mathrm{Berge}\text{-}K_3) = 1$. -/
theorem linearBergeExtremalNumber_three_four_top_fin3 :
    linearBergeExtremalNumber 3 4 (⊤ : SimpleGraph (Fin 3)) = 1 := by
  apply le_antisymm
  · exact linearBergeExtremalNumber_le_of_forall fun _ hlin _ ↦
      card_edges_le_one_of_isLinear_three_fin4 hlin
  · let ι : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide)
    let H₁ : UniformHypergraph 3 (Fin 4) := singleEdgeThreeFin3.map ι
    have hlin₁ : H₁.IsLinear := isLinear_singleEdgeThreeFin3.mapEmb ι
    have hcard₁ : #H₁.edges = 1 := by
      rw [card_edges_map, edges_singleEdgeThreeFin3, card_singleton]
    have hfree₁ : H₁.IsBergeFree (⊤ : SimpleGraph (Fin 3)) := by
      rw [isBergeFree_iff, containsBerge_iff]
      rintro ⟨b⟩
      have hle := Fintype.card_le_of_injective b.toEdge b.toEdge.injective
      have hc₁ : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
        rw [Fintype.card_ofFinset]
        decide
      have hc₂ : Fintype.card H₁.edges = 1 := by rw [Fintype.card_coe, hcard₁]
      omega
    exact hcard₁ ▸ hlin₁.card_edges_le_linearBergeExtremalNumber hfree₁

/-- **Strict separation between linear and general Berge extremal numbers**:
`linearBergeExtremalNumber 3 4 ⊤ < bergeExtremalNumber 3 4 ⊤` for `K_3` (`⊤` on `Fin 3`). -/
theorem linearBergeExtremalNumber_lt_bergeExtremalNumber_fin4 :
    linearBergeExtremalNumber 3 4 (⊤ : SimpleGraph (Fin 3)) <
      bergeExtremalNumber 3 4 (⊤ : SimpleGraph (Fin 3)) := by
  rw [linearBergeExtremalNumber_three_four_top_fin3]
  have h2 : 2 ≤ bergeExtremalNumber 3 4 (⊤ : SimpleGraph (Fin 3)) := by
    have hle := card_edges_le_bergeExtremalNumber isBergeFree_twoEdgesThreeFin4_top_fin3
    rwa [card_edges_twoEdgesThreeFin4] at hle
  omega

end Witnesses

end TauCeti.UniformHypergraph
