module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Hypergraph.Wiener

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-!
# Loose Forests, Loose Hypertrees, Loose Paths, and Component Contraction

Loose forests, loose hypertrees, edge matchings, Euler component identities, canonical loose paths,
and component contraction for `TauCeti.UniformHypergraph b V`.

## Main declarations

- `TauCeti.UniformHypergraph.IsLooseForest`, `IsLooseHypertree`, `IsEdgeMatching`,
  `isLooseForest_iff_isAcyclic`, `isLooseHypertree_iff_isHypertree`, `isLooseForest_insert_iff`
- `TauCeti.UniformHypergraph.components`, `compEdges`,
  `IsLooseForest.card_components_add_mul_card_edges`,
  `IsLooseForest.card_component_eq_one_add_mul_compEdges`,
  `IsLooseHypertree.one_add_mul_card_edges`, `IsLooseHypertree.sum_degree_sub_one`
- `TauCeti.UniformHypergraph.loosePathEdge`, `loosePath`, `isLooseHypertree_loosePath`,
  `degree_loosePath_le_two`, `exists_isLooseForest_compEdgeCounts`
- `TauCeti.UniformHypergraph.contractEdge`, `contractHypergraph`, `isLooseForest_iff_contract`,
  `isLooseHypertree_iff_contract`, `contractFiberEquiv`, `natCard_contractFiber_eq_prod_pow_degree`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

variable {b : ℕ} {U V : Type*}

/-! ### 1. Loose Forests, Loose Hypertrees, and Matchings -/

private lemma mem_toH_V (H : UniformHypergraph b V) (v : V) :
    v ∈ H.toHypergraph.vertexSet := by simp

private lemma mem_toH_E {H : UniformHypergraph b V} {e : Set V} :
    e ∈ H.toHypergraph.edgeSet ↔ ∃ f ∈ H.edges, (f : Set V) = e := by rw [toHypergraph_edgeSet]; rfl

/-- A `b`-uniform hypergraph `H` is a **loose forest** if its bipartite Levi incidence graph
`H.toHypergraph.leviGraph` is acyclic (equivalently, `H.toHypergraph` is Berge acyclic). -/
def IsLooseForest (H : UniformHypergraph b V) : Prop := H.toHypergraph.leviGraph.IsAcyclic

lemma isLooseForest_def (H : UniformHypergraph b V) :
    H.IsLooseForest ↔ H.toHypergraph.leviGraph.IsAcyclic := by rfl

/-- A `b`-uniform hypergraph is a loose forest iff its set-based bridge is Berge acyclic. -/
theorem isLooseForest_iff_isAcyclic (H : UniformHypergraph b V) :
    H.IsLooseForest ↔ H.toHypergraph.IsAcyclic :=
  (Hypergraph.isAcyclic_iff_leviGraph_isAcyclic H.toHypergraph).symm

/-- Every loose forest is linear. -/
theorem IsLooseForest.isLinear {H : UniformHypergraph b V} (h : H.IsLooseForest) :
    H.toHypergraph.IsLinear := ((isLooseForest_iff_isAcyclic H).mp h).isLinear

/-- In a loose forest, any two distinct hyperedges share at most one vertex. -/
theorem IsLooseForest.card_inter_le_one [DecidableEq V] {H : UniformHypergraph b V}
    (h : H.IsLooseForest) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges)
    (hne : e₁ ≠ e₂) : #(e₁ ∩ e₂) ≤ 1 :=
  Finset.card_le_one.mpr fun _ hx _ hy ↦
    h.isLinear.inter_subsingleton (coe_mem_toHypergraph_edgeSet.mpr he₁)
      (coe_mem_toHypergraph_edgeSet.mpr he₂) (Finset.coe_injective.ne hne)
      ⟨(mem_inter.mp hx).1, (mem_inter.mp hx).2⟩ ⟨(mem_inter.mp hy).1, (mem_inter.mp hy).2⟩

/-- Any subhypergraph `H₁.edges ⊆ H₂.edges` of a loose forest is a loose forest. -/
theorem IsLooseForest.subset {H₁ H₂ : UniformHypergraph b V} (h : H₂.IsLooseForest)
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsLooseForest := by
  have hE : H₁.toHypergraph.edgeSet ⊆ H₂.toHypergraph.edgeSet := fun _ he ↦ by
    rcases mem_toH_E.mp he with ⟨f, hf, rfl⟩; exact coe_mem_toHypergraph_edgeSet.mpr (hsub hf)
  let f : H₁.toHypergraph.leviGraph →g H₂.toHypergraph.leviGraph :=
    ⟨Sum.map (fun v ↦ ⟨v.val, mem_toH_V H₂ v.val⟩) (fun e ↦ ⟨e.val, hE e.property⟩), by
      rintro (v | e) (w | g) hadj <;> exact hadj⟩
  exact fun _ c hc ↦ h (c.map f) ((SimpleGraph.Walk.isCycle_map_iff_of_injective (by
    rintro (v₁ | e₁) (v₂ | e₂) heq
    · exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj (Sum.inl.inj heq)))
    · exact nomatch heq
    · exact nomatch heq
    · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj (Sum.inr.inj heq))))).mpr hc)

/-- The empty `b`-uniform hypergraph is a loose forest. -/
@[simp]
theorem isLooseForest_empty (b : ℕ) (V : Type*) : (empty b V).IsLooseForest := fun x c hc ↦ by
  cases c with
  | nil => exact hc.not_nil .nil
  | @cons _ y _ hadj _ =>
    rcases x with _ | e
    · rcases y with _ | e
      · exact hadj
      · rcases mem_toH_E.mp e.property with ⟨_, hf, -⟩; simp at hf
    · rcases mem_toH_E.mp e.property with ⟨_, hf, -⟩; simp at hf

/-- A `b`-uniform hypergraph `H` is a **loose hypertree** if its Levi incidence graph is a tree. -/
def IsLooseHypertree (H : UniformHypergraph b V) : Prop := H.toHypergraph.leviGraph.IsTree

lemma isLooseHypertree_def (H : UniformHypergraph b V) :
    H.IsLooseHypertree ↔ H.toHypergraph.leviGraph.IsTree := by rfl

/-- Every loose hypertree is a loose forest. -/
theorem IsLooseHypertree.isLooseForest {H : UniformHypergraph b V} (h : H.IsLooseHypertree) :
    H.IsLooseForest := h.isAcyclic

/-- Every loose hypertree is linear. -/
theorem IsLooseHypertree.isLinear {H : UniformHypergraph b V} (h : H.IsLooseHypertree) :
    H.toHypergraph.IsLinear := h.isLooseForest.isLinear

private lemma leviGraph_reachable_inl {H : UniformHypergraph b V} {u v : V}
    (h : H.toHypergraph.VertReachable u v) :
    H.toHypergraph.leviGraph.Reachable
      (Sum.inl ⟨u, mem_toH_V H u⟩) (Sum.inl ⟨v, mem_toH_V H v⟩) := by
  rcases h with ⟨-, -, hrel⟩
  induction hrel with
  | refl => exact .refl _
  | tail _ hadj ih =>
    rcases hadj with ⟨-, e, he, hx, hy⟩; let e' : H.toHypergraph.edgeSet := ⟨e, he⟩
    exact ih.trans ((SimpleGraph.Adj.reachable (show H.toHypergraph.leviGraph.Adj
      (Sum.inl ⟨_, mem_toH_V H _⟩) (Sum.inr e') from hx)).trans
      (SimpleGraph.Adj.reachable (show H.toHypergraph.leviGraph.Adj
        (Sum.inr e') (Sum.inl ⟨_, mem_toH_V H _⟩) from hy)))

private lemma vertReachable_of_leviWalk {H : UniformHypergraph b V} :
    ∀ n : ℕ, ∀ {x y : H.toHypergraph.vertexSet ⊕ H.toHypergraph.edgeSet}
      (p : H.toHypergraph.leviGraph.Walk x y), p.length = n → ∀ {u v : V},
      x = Sum.inl ⟨u, mem_toH_V H u⟩ → y = Sum.inl ⟨v, mem_toH_V H v⟩ →
      H.toHypergraph.VertReachable u v := fun n ↦ by
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro x y p hlen u v hu hv; cases p with
    | nil =>
      obtain rfl : u = v := congrArg Subtype.val (Sum.inl.inj (hu.symm.trans hv))
      exact Hypergraph.VertReachable.refl (mem_toH_V H u)
    | @cons _ y₁ _ h₁ p₁ =>
      subst hu; rcases y₁ with _ | e
      · exact (Hypergraph.not_leviGraph_adj_inl_inl h₁).elim
      · cases p₁ with
        | nil => cases hv
        | @cons _ z _ h₂ q =>
          rcases z with _ | _
          · exact (Hypergraph.VertReachable.of_mem_edgeSet e.property
              (Hypergraph.leviGraph_adj_inl_inr.mp h₁)
              (Hypergraph.leviGraph_adj_inr_inl.mp h₂)).trans
              (ih q.length (by simp only [SimpleGraph.Walk.length_cons] at hlen; omega)
                q rfl rfl hv)
          · exact (Hypergraph.not_leviGraph_adj_inr_inr h₂).elim

/-- When `1 ≤ b`, connectedness of the Levi incidence graph `H.toHypergraph.leviGraph` is
equivalent to hypergraph connectedness `H.toHypergraph.IsConnected`. -/
theorem leviGraph_connected_iff_isConnected (hb : 1 ≤ b) (H : UniformHypergraph b V) :
    H.toHypergraph.leviGraph.Connected ↔ H.toHypergraph.IsConnected := by
  have hne_edge : ∀ e : H.toHypergraph.edgeSet, ∃ v : V, v ∈ (e : Set V) := fun e ↦ by
    rcases mem_toH_E.mp e.property with ⟨f, hf, hfe⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.edge_card f hf]; omega); exact ⟨v, hfe ▸ hv⟩
  refine ⟨fun hc ↦ ⟨?_, fun u _ v _ ↦ by
      obtain ⟨p⟩ := hc (Sum.inl ⟨u, mem_toH_V H u⟩) (Sum.inl ⟨v, mem_toH_V H v⟩)
      exact vertReachable_of_leviWalk p.length p rfl rfl rfl⟩, ?_⟩
  · rcases hc.nonempty with ⟨v | e⟩
    · exact ⟨v.val, v.property⟩
    · obtain ⟨v, _⟩ := hne_edge e; exact ⟨v, mem_toH_V H v⟩
  · rintro ⟨⟨v₀, _⟩, hreach⟩
    have _ : Nonempty (H.toHypergraph.vertexSet ⊕ H.toHypergraph.edgeSet) :=
      ⟨Sum.inl ⟨v₀, mem_toH_V H v₀⟩⟩
    have hto : ∀ x, H.toHypergraph.leviGraph.Reachable x (Sum.inl ⟨v₀, mem_toH_V H v₀⟩) := by
      rintro (v | e)
      · exact leviGraph_reachable_inl (hreach v.property (mem_toH_V H v₀))
      · obtain ⟨v, hv⟩ := hne_edge e
        exact (SimpleGraph.Adj.reachable (show H.toHypergraph.leviGraph.Adj (Sum.inr e)
          (Sum.inl ⟨v, mem_toH_V H v⟩) from hv)).trans
          (leviGraph_reachable_inl (hreach (mem_toH_V H v) (mem_toH_V H v₀)))
    exact SimpleGraph.Connected.mk fun x y ↦ (hto x).trans (hto y).symm

/-- When `1 ≤ b`, `H.IsLooseHypertree` is equivalent to `H.toHypergraph.IsHypertree`. -/
theorem isLooseHypertree_iff_isHypertree (hb : 1 ≤ b) (H : UniformHypergraph b V) :
    H.IsLooseHypertree ↔ H.toHypergraph.IsHypertree := by
  rw [isLooseHypertree_def, SimpleGraph.isTree_iff, Hypergraph.isHypertree_def,
    leviGraph_connected_iff_isConnected hb H, Hypergraph.isAcyclic_iff_leviGraph_isAcyclic]
  exact ⟨fun ⟨hc, ha⟩ ↦ ⟨hc, H.isUniform_toHypergraph.hasNonemptyEdges hb, ha⟩,
    fun ⟨hc, _, ha⟩ ↦ ⟨hc, ha⟩⟩

/-- When `1 ≤ b`, `H` is a loose hypertree iff it is a connected loose forest. -/
theorem isLooseHypertree_iff_isLooseForest_and_isConnected (hb : 1 ≤ b)
    (H : UniformHypergraph b V) :
    H.IsLooseHypertree ↔ H.IsLooseForest ∧ H.toHypergraph.IsConnected := by
  rw [isLooseHypertree_def, SimpleGraph.isTree_iff, isLooseForest_def,
    leviGraph_connected_iff_isConnected hb H, and_comm]

/-- A `b`-uniform hypergraph `H` is an **edge matching** if its hyperedges are pairwise disjoint. -/
def IsEdgeMatching (H : UniformHypergraph b V) : Prop :=
  (H.edges : Set (Finset V)).PairwiseDisjoint id

lemma isEdgeMatching_def (H : UniformHypergraph b V) :
    H.IsEdgeMatching = (H.edges : Set (Finset V)).PairwiseDisjoint id := by rfl

@[grind =]
theorem isEdgeMatching_iff {H : UniformHypergraph b V} :
    H.IsEdgeMatching ↔
      ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → Disjoint e₁ e₂ := by rfl

@[simp]
theorem isEdgeMatching_empty (b : ℕ) (V : Type*) : (empty b V).IsEdgeMatching := by
  rw [isEdgeMatching_iff]; simp

/-- Any subhypergraph of an edge matching is an edge matching. -/
theorem IsEdgeMatching.subset {H₁ H₂ : UniformHypergraph b V} (h : H₂.IsEdgeMatching)
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsEdgeMatching :=
  fun _ he₁ _ he₂ hne ↦ h (hsub he₁) (hsub he₂) hne

/-- Every edge matching is a loose forest. -/
theorem IsEdgeMatching.isLooseForest {H : UniformHypergraph b V} (h : H.IsEdgeMatching) :
    H.IsLooseForest := by
  rw [isLooseForest_iff_isAcyclic]; intro _ w hw
  cases w with
  | nil _ => have := hw.1; simp at this
  | cons _ he₁ _ hv₁ _ p =>
    cases p with
    | nil _ => have := hw.1; simp at this
    | cons _ he₂ hv₂ _ _ _ =>
      rcases mem_toH_E.mp he₁ with ⟨f₁, hf₁, rfl⟩; rcases mem_toH_E.mp he₂ with ⟨f₂, hf₂, rfl⟩
      exact Finset.disjoint_left.mp (h hf₁ hf₂ fun heq ↦
        (List.nodup_cons.mp hw.2.2).1 (heq ▸ List.mem_cons_self)) hv₁ hv₂

private def leviGraphIsoMapEquiv (φ : U ≃ V) (H : UniformHypergraph b U) :
    H.toHypergraph.leviGraph ≃g (H.mapEquiv φ).toHypergraph.leviGraph where
  toFun := Sum.map (fun v ↦ ⟨φ v.val, mem_toH_V _ _⟩) (fun e ↦ ⟨φ '' e.val, by
    rcases mem_toH_E.mp e.property with ⟨f, hf, hfe⟩
    refine mem_toH_E.mpr ⟨f.map φ.toEmbedding, map_mem_mapEquiv_edges_iff.mpr hf, ?_⟩
    rw [← hfe]; ext y; simp⟩)
  invFun := Sum.map (fun v ↦ ⟨φ.symm v.val, mem_toH_V _ _⟩) (fun e ↦ ⟨φ.symm '' e.val, by
    rcases mem_toH_E.mp e.property with ⟨f, hf, hfe⟩
    refine mem_toH_E.mpr ⟨f.map φ.symm.toEmbedding, mem_mapEquiv_edges_iff.mp hf, ?_⟩
    rw [← hfe]; ext x; simp⟩)
  left_inv := fun x ↦ x.casesOn (fun v ↦ congrArg Sum.inl (Subtype.ext (φ.symm_apply_apply v.val)))
    (fun _ ↦ congrArg Sum.inr (Subtype.ext (by ext x; simp)))
  right_inv := fun x ↦ x.casesOn (fun v ↦ congrArg Sum.inl (Subtype.ext (φ.apply_symm_apply v.val)))
    (fun _ ↦ congrArg Sum.inr (Subtype.ext (by ext y; simp)))
  map_rel_iff' := by rintro (v | e) (w | g) <;> simp

@[simp, grind =]
theorem isLooseForest_mapEquiv (φ : U ≃ V) (H : UniformHypergraph b U) :
    (H.mapEquiv φ).IsLooseForest ↔ H.IsLooseForest := by
  let iso := leviGraphIsoMapEquiv φ H
  exact ⟨fun h _ c hc ↦ h (c.map iso.toHom)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective iso.injective).mpr hc),
    fun h _ c hc ↦ h (c.map iso.symm.toHom)
      ((SimpleGraph.Walk.isCycle_map_iff_of_injective iso.symm.injective).mpr hc)⟩

@[simp, grind =]
theorem isLooseHypertree_mapEquiv (φ : U ≃ V) (H : UniformHypergraph b U) :
    (H.mapEquiv φ).IsLooseHypertree ↔ H.IsLooseHypertree := by
  let iso := leviGraphIsoMapEquiv φ H
  rw [isLooseHypertree_def, isLooseHypertree_def, SimpleGraph.isTree_iff, SimpleGraph.isTree_iff]
  exact and_congr ⟨iso.symm.connected_iff.mp, iso.connected_iff.mp⟩ (isLooseForest_mapEquiv φ H)

@[simp, grind =]
theorem isEdgeMatching_mapEquiv (φ : U ≃ V) (H : UniformHypergraph b U) :
    (H.mapEquiv φ).IsEdgeMatching ↔ H.IsEdgeMatching := by
  simp only [isEdgeMatching_iff]
  refine ⟨fun h e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp (h (map_mem_mapEquiv_edges_iff.mpr he₁)
        (map_mem_mapEquiv_edges_iff.mpr he₂) fun heq ↦
        hne ((Finset.mapEmbedding φ.toEmbedding).injective heq))
      (Finset.mem_map_of_mem _ h1) (Finset.mem_map_of_mem _ h2),
    fun h e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.disjoint_left.mp (h (mem_mapEquiv_edges_iff.mp he₁) (mem_mapEquiv_edges_iff.mp he₂)
        fun heq ↦ hne ((Finset.mapEmbedding φ.symm.toEmbedding).injective heq))
      (Finset.mem_map_of_mem _ h1) (Finset.mem_map_of_mem _ h2)⟩

private lemma isLooseForest_map (emb : U ↪ V) {H : UniformHypergraph b U}
    (hH : H.IsLooseForest) : (H.map emb).IsLooseForest := by
  rw [isLooseForest_iff_isAcyclic] at hH ⊢; intro _ w hw
  have hlift : ∀ {a c : V} (q : (H.map emb).toHypergraph.Walk a c), 1 ≤ q.length →
      ∃ (u v : U) (_ : emb u = a) (_ : emb v = c) (r : H.toHypergraph.Walk u v),
        r.length = q.length ∧ r.vertices.map emb = q.vertices ∧
        r.edges.map (fun s : Set U ↦ emb '' s) = q.edges := fun q hq ↦ by
    induction q with
    | nil _ => simp at hq
    | @cons a₁ b₁ _ _ he ha hb hab p ih =>
      rcases mem_toH_E.mp he with ⟨_, he₀, rfl⟩; rcases mem_map_edges.mp he₀ with ⟨f, hf, rfl⟩
      rcases Finset.mem_map.mp (show a₁ ∈ f.map emb from ha) with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp (show b₁ ∈ f.map emb from hb) with ⟨v, hv, rfl⟩
      have huv : u ≠ v := fun h ↦ hab (congrArg emb h)
      have hf_img : emb '' (f : Set U) = ((f.map emb : Finset V) : Set V) := by ext y; simp
      cases p with
      | nil _ =>
        exact ⟨u, v, rfl, rfl, .cons (f : Set U) (coe_mem_toHypergraph_edgeSet.mpr hf) hu hv huv
          (.nil (mem_toH_V H v)), rfl, rfl, by
            rw [Hypergraph.Walk.edges_cons, Hypergraph.Walk.edges_nil,
              Hypergraph.Walk.edges_cons, Hypergraph.Walk.edges_nil, List.map_singleton, hf_img]⟩
      | cons _ _ _ _ _ _ =>
        obtain ⟨v', w', hv', hw', r, hlen, hverts, hedges⟩ := ih (by simp)
        obtain rfl : v' = v := emb.injective hv'
        exact ⟨u, w', rfl, hw', .cons (f : Set U) (coe_mem_toHypergraph_edgeSet.mpr hf) hu hv huv r,
          by rw [Hypergraph.Walk.length_cons, Hypergraph.Walk.length_cons, hlen],
          by rw [Hypergraph.Walk.vertices_cons, Hypergraph.Walk.vertices_cons, List.map_cons,
            hverts],
          by rw [Hypergraph.Walk.edges_cons, Hypergraph.Walk.edges_cons, List.map_cons, hf_img,
            hedges]⟩
  obtain ⟨u, v, hu, hv, r, hlen, hverts, hedges⟩ := hlift w (by have := hw.1; omega)
  obtain rfl : u = v := emb.injective (hu.trans hv.symm)
  exact hH r ⟨hlen ▸ hw.1, List.Nodup.of_map emb
    (((List.map_tail (f := emb) (l := r.vertices)).trans (congrArg List.tail hverts)).symm ▸
      hw.2.1), List.Nodup.of_map _ (hedges.symm ▸ hw.2.2)⟩

/-! ### 2. Component Decomposition and Euler-Type Identities -/

/-- The finite partition of `V` into connected components of a uniform hypergraph `H`. -/
noncomputable def components [Fintype V] (H : UniformHypergraph b V) : Finset (Finset V) :=
  (H.toHypergraph.finite_components (Set.toFinite _)).toFinset.map
    ⟨fun C ↦ (Set.toFinite C).toFinset, fun _ _ h ↦ by
      simpa using congrArg (fun s : Finset V ↦ (s : Set V)) h⟩

lemma components_def [Fintype V] (H : UniformHypergraph b V) :
    H.components = (H.toHypergraph.finite_components (Set.toFinite _)).toFinset.map
      ⟨fun C ↦ (Set.toFinite C).toFinset, fun _ _ h ↦ by
        simpa using congrArg (fun s : Finset V ↦ (s : Set V)) h⟩ := by rfl

@[simp, grind =]
theorem mem_components_iff [Fintype V] {H : UniformHypergraph b V} {C : Finset V} :
    C ∈ H.components ↔ (C : Set V) ∈ H.toHypergraph.components := by
  rw [components_def, Finset.mem_map]
  refine ⟨fun ⟨S, hS, hSC⟩ ↦ by
      have hS' : S ∈ H.toHypergraph.components := (Set.Finite.mem_toFinset _).mp hS
      rw [← hSC]; change (((Set.toFinite S).toFinset : Finset V) : Set V) ∈ _
      rwa [Set.Finite.coe_toFinset],
    fun hC ↦ ⟨(C : Set V), (Set.Finite.mem_toFinset _).mpr hC, by
      change (Set.toFinite (C : Set V)).toFinset = C
      ext x; exact Set.Finite.mem_toFinset (Set.toFinite (C : Set V))⟩⟩

theorem card_components_eq_componentCount [Fintype V] (H : UniformHypergraph b V) :
    #H.components = H.toHypergraph.componentCount := by
  rw [components_def, Finset.card_map, Hypergraph.componentCount_def,
    Set.ncard_eq_toFinset_card _ (H.toHypergraph.finite_components (Set.toFinite _))]

/-- Distinct connected components of `H` are pairwise disjoint. -/
theorem components_pairwiseDisjoint [Fintype V] (H : UniformHypergraph b V) :
    (H.components : Set (Finset V)).PairwiseDisjoint id := fun _ hC₁ _ hC₂ hne ↦
  Finset.disjoint_coe.mp (H.toHypergraph.pairwiseDisjoint_components
    (mem_components_iff.mp hC₁) (mem_components_iff.mp hC₂) (Finset.coe_injective.ne hne))

/-- Every connected component of `H` is nonempty. -/
theorem nonempty_of_mem_components [Fintype V] {H : UniformHypergraph b V} {C : Finset V}
    (hC : C ∈ H.components) : C.Nonempty :=
  let ⟨v, hv⟩ := H.toHypergraph.nonempty_of_mem_components (mem_components_iff.mp hC); ⟨v, hv⟩

/-- The connected component of a vertex `v : V` as a finset in `H.components`. -/
noncomputable def componentOf [Fintype V] (H : UniformHypergraph b V) (v : V) : Finset V :=
  (Set.toFinite (H.toHypergraph.componentOf v)).toFinset

lemma componentOf_def [Fintype V] (H : UniformHypergraph b V) (v : V) :
    H.componentOf v = (Set.toFinite (H.toHypergraph.componentOf v)).toFinset := by rfl

@[simp, grind =]
theorem mem_componentOf_iff [Fintype V] {H : UniformHypergraph b V} {u v : V} :
    v ∈ H.componentOf u ↔ H.toHypergraph.VertReachable u v := by simp [componentOf_def]

theorem mem_componentOf_self [Fintype V] (H : UniformHypergraph b V) (v : V) :
    v ∈ H.componentOf v :=
  mem_componentOf_iff.mpr (Hypergraph.VertReachable.refl (mem_toH_V H v))

theorem componentOf_mem_components [Fintype V] (H : UniformHypergraph b V) (v : V) :
    H.componentOf v ∈ H.components := by
  rw [mem_components_iff, componentOf_def, Set.Finite.coe_toFinset]
  exact H.toHypergraph.componentOf_mem_components (mem_toH_V H v)

theorem componentOf_eq_of_mem_components [Fintype V] {H : UniformHypergraph b V} {C : Finset V}
    (hC : C ∈ H.components) {v : V} (hv : v ∈ C) : H.componentOf v = C :=
  Finset.coe_injective (by
    rw [componentOf_def, Set.Finite.coe_toFinset]
    exact H.toHypergraph.componentOf_eq_of_mem_components (mem_components_iff.mp hC) hv)

theorem componentOf_eq_componentOf_iff [Fintype V] {H : UniformHypergraph b V} {u v : V} :
    H.componentOf u = H.componentOf v ↔ H.toHypergraph.VertReachable u v := by
  rw [← Finset.coe_inj, componentOf_def, componentOf_def, Set.Finite.coe_toFinset,
    Set.Finite.coe_toFinset]
  exact H.toHypergraph.componentOf_eq_componentOf_iff (mem_toH_V H u)

@[simp]
theorem biUnion_components_eq_univ [Fintype V] [DecidableEq V] (H : UniformHypergraph b V) :
    H.components.biUnion id = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨H.componentOf v, H.componentOf_mem_components v, H.mem_componentOf_self v⟩

/-- The cardinalities of the connected components of `H` sum to `Fintype.card V`. -/
theorem sum_card_components [Fintype V] (H : UniformHypergraph b V) :
    ∑ C ∈ H.components, #C = Fintype.card V := by
  classical
  have h := Finset.card_biUnion (s := H.components) (t := id) H.components_pairwiseDisjoint
  rw [H.biUnion_components_eq_univ, Finset.card_univ] at h; exact h.symm

@[simp]
theorem card_components_empty [Fintype V] (b : ℕ) :
    #(empty b V).components = Fintype.card V := by
  have heq : (empty b V).toHypergraph = Hypergraph.trivialOn Set.univ := by
    ext x <;> simp [toHypergraph_edgeSet]
  rw [card_components_eq_componentCount, heq, Hypergraph.trivialOn_componentCount,
    Set.ncard_univ, Nat.card_eq_fintype_card]

/-- When `1 ≤ b`, `H` is a loose hypertree iff it is a loose forest with `1` component. -/
theorem isLooseHypertree_iff_isLooseForest_and_card_components_eq_one [Fintype V] (hb : 1 ≤ b)
    (H : UniformHypergraph b V) : H.IsLooseHypertree ↔ H.IsLooseForest ∧ #H.components = 1 := by
  rw [isLooseHypertree_iff_isLooseForest_and_isConnected hb H,
    Hypergraph.isConnected_iff_componentCount_eq_one, card_components_eq_componentCount]

/-- Connected components of `H.mapEquiv φ` are the images of the connected components of `H`. -/
theorem components_mapEquiv {U : Type*} [Fintype U] [Fintype V] (φ : U ≃ V)
    (H : UniformHypergraph b U) :
    (H.mapEquiv φ).components =
      H.components.map (Finset.mapEmbedding φ.toEmbedding).toEmbedding := by
  have hreach : ∀ u₁ u₂ : U, (H.mapEquiv φ).toHypergraph.VertReachable (φ u₁) (φ u₂) ↔
      H.toHypergraph.VertReachable u₁ u₂ := fun u₁ u₂ ↦ by
    let iso := leviGraphIsoMapEquiv φ H
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨p⟩ := (iso.reachable_iff (u := Sum.inl ⟨u₁, mem_toH_V H u₁⟩)
        (v := Sum.inl ⟨u₂, mem_toH_V H u₂⟩)).mp (leviGraph_reachable_inl h)
      exact vertReachable_of_leviWalk p.length p rfl rfl rfl
    · obtain ⟨p⟩ := (iso.reachable_iff (u := Sum.inl ⟨u₁, mem_toH_V H u₁⟩)
        (v := Sum.inl ⟨u₂, mem_toH_V H u₂⟩)).mpr (leviGraph_reachable_inl h)
      exact vertReachable_of_leviWalk p.length p rfl rfl rfl
  ext C; simp only [mem_components_iff, Hypergraph.mem_components_iff, toHypergraph_vertexSet,
    Set.mem_univ, true_and, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨v, hv⟩ ↦ ⟨C.map φ.symm.toEmbedding, ⟨φ.symm v, ?_⟩, by ext y; simp⟩,
    fun ⟨D, ⟨u, hu⟩, hDC⟩ ↦ hDC ▸ ⟨φ u, ?_⟩⟩
  · ext u; have hm := congrArg (fun S : Set V ↦ φ u ∈ S) hv
    simp only [Hypergraph.mem_componentOf_iff, Finset.mem_coe] at hm ⊢
    rw [← hreach (φ.symm v) u, φ.apply_symm_apply, hm, Finset.mem_map]
    exact ⟨fun h ↦ ⟨φ u, h, φ.symm_apply_apply u⟩,
      fun ⟨_, hy, hyu⟩ ↦ (φ.symm.injective (hyu.trans (φ.symm_apply_apply u).symm)) ▸ hy⟩
  · ext v; have hm := congrArg (fun S : Set U ↦ φ.symm v ∈ S) hu
    simp only [Hypergraph.mem_componentOf_iff, Finset.mem_coe] at hm ⊢
    have hrv := hreach u (φ.symm v); rw [φ.apply_symm_apply] at hrv; rw [hrv, hm]
    change φ.symm v ∈ D ↔ v ∈ D.map φ.toEmbedding; rw [Finset.mem_map]
    exact ⟨fun h ↦ ⟨φ.symm v, h, φ.apply_symm_apply v⟩,
      fun ⟨_, hx, hxv⟩ ↦ (φ.injective (hxv.trans (φ.apply_symm_apply v).symm)) ▸ hx⟩

@[simp]
theorem card_components_mapEquiv {U : Type*} [Fintype U] [Fintype V] (φ : U ≃ V)
    (H : UniformHypergraph b U) : #(H.mapEquiv φ).components = #H.components := by
  rw [components_mapEquiv, Finset.card_map]

private lemma exists_distinct_in_edge_reachable_of_mem_walk {H H' : UniformHypergraph b V}
    {e : Finset V} (hE : ∀ f, f ∈ H'.edges → f = e ∨ f ∈ H.edges) :
    ∀ {x y : V} (w : H'.toHypergraph.Walk x y), w.edges.Nodup → (e : Set V) ∈ w.edges →
      ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧
        H.toHypergraph.VertReachable x a ∧ H.toHypergraph.VertReachable b y
  | _, _, .nil _, _, hmem => by simp at hmem
  | u, _, .cons f hf hu hv huv p, hnd, hmem => by
    obtain ⟨hfn, hpnd⟩ := List.nodup_cons.mp hnd
    have hlift : ∀ {a c : V} (q : H'.toHypergraph.Walk a c),
        (e : Set V) ∉ q.edges → H.toHypergraph.VertReachable a c := fun q hq ↦ by
      induction q with
      | nil _ => exact Hypergraph.VertReachable.refl (mem_toH_V H _)
      | cons _ hg ha hb _ _ ih =>
        rcases mem_toH_E.mp hg with ⟨g₀, hg₀, rfl⟩
        have hgH := (hE g₀ hg₀).resolve_left fun h ↦ hq (h ▸ List.mem_cons_self)
        exact (Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr hgH)
          ha hb).trans (ih fun hm ↦ hq (List.mem_cons_of_mem _ hm))
    rcases List.mem_cons.mp hmem with rfl | hpmem
    · exact ⟨u, hu, _, hv, huv, Hypergraph.VertReachable.refl (mem_toH_V H u), hlift p hfn⟩
    · by_cases hfe : f = (e : Set V)
      · exact (hfn (hfe ▸ hpmem)).elim
      · rcases mem_toH_E.mp hf with ⟨f₀, hf₀, rfl⟩
        have hfH := (hE f₀ hf₀).resolve_left fun h ↦ hfe (congrArg _ h)
        obtain ⟨a, ha, b, hb, hab, hra, hrb⟩ :=
          exists_distinct_in_edge_reachable_of_mem_walk hE p hpnd hpmem
        exact ⟨a, ha, b, hb, hab, (Hypergraph.VertReachable.of_mem_edgeSet
          (coe_mem_toHypergraph_edgeSet.mpr hfH) hu hv).trans hra, hrb⟩

/-- **Single-edge insertion criterion for loose forests.** Adding `e ∉ F.edges` (`#e = b`) to a
loose forest `F` yields a loose forest iff `e` meets every component of `F` in at most one
vertex. -/
theorem isLooseForest_insert_iff [Fintype V] [DecidableEq V] {F : UniformHypergraph b V}
    (hF : F.IsLooseForest) {e : Finset V} (he_not : e ∉ F.edges) (he_card : #e = b) :
    (⟨insert e F.edges, fun f hf ↦ (Finset.mem_insert.mp hf).elim
      (fun h ↦ h ▸ he_card) (F.edge_card f)⟩ : UniformHypergraph b V).IsLooseForest ↔
      ∀ C ∈ F.components, #(e ∩ C) ≤ 1 := by
  let F' : UniformHypergraph b V := ⟨insert e F.edges, fun f hf ↦
    (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ he_card) (F.edge_card f)⟩
  change F'.IsLooseForest ↔ _; rw [isLooseForest_iff_isAcyclic]
  refine ⟨fun hA C hC ↦ Finset.card_le_one.mpr fun u hu v hv ↦ by_contra fun huv ↦ ?_,
    fun hinter _ w hw ↦ ?_⟩
  · obtain ⟨w⟩ := Hypergraph.vertReachable_iff_exists_walk.mp (F.componentOf_eq_componentOf_iff.mp
      ((F.componentOf_eq_of_mem_components hC (mem_inter.mp hu).2).trans
        (F.componentOf_eq_of_mem_components hC (mem_inter.mp hv).2).symm))
    obtain ⟨p, hp, -, -, -⟩ := w.exists_isPath_le
    have hsub : F.toHypergraph.IsSubhypergraph F'.toHypergraph := ⟨by simp, fun _ hf ↦ by
      rcases mem_toH_E.mp hf with ⟨g, hg, rfl⟩
      exact coe_mem_toHypergraph_edgeSet.mpr (Finset.mem_insert_of_mem hg)⟩
    let p' : F'.toHypergraph.Walk u v := p.ofSubhypergraph hsub
    have hp'_path : p'.IsPath := by
      rw [Hypergraph.Walk.isPath_def, Hypergraph.Walk.vertices_ofSubhypergraph,
        Hypergraph.Walk.edges_ofSubhypergraph]; exact hp
    exact hA (.cons (e : Set V)
      (coe_mem_toHypergraph_edgeSet.mpr (Finset.mem_insert_self e F.edges))
      (mem_inter.mp hv).1 (mem_inter.mp hu).1 (Ne.symm huv) p')
      ⟨by cases p' with | nil _ => exact (huv rfl).elim | cons _ _ _ _ _ _ => simp,
        by simp [hp'_path.1], List.nodup_cons.mpr ⟨fun hm ↦ he_not
          (coe_mem_toHypergraph_edgeSet.mp (p.mem_edgeSet_of_mem_edges
            (Hypergraph.Walk.edges_ofSubhypergraph hsub p ▸ hm))), hp'_path.2⟩⟩
  · by_cases hmem : (e : Set V) ∈ w.edges
    · obtain ⟨a, ha, b, hb, hab, hxa, hbx⟩ :=
        exists_distinct_in_edge_reachable_of_mem_walk (fun _ hf ↦ Finset.mem_insert.mp hf)
          w hw.2.2 hmem
      exact hab (Finset.card_le_one.mp (hinter (F.componentOf a) (F.componentOf_mem_components a))
        a (mem_inter.mpr ⟨ha, F.mem_componentOf_self a⟩)
        b (mem_inter.mpr ⟨hb, mem_componentOf_iff.mpr (hxa.symm.trans hbx.symm)⟩))
    · have hlift : ∀ {u v : V} (q : F'.toHypergraph.Walk u v), (e : Set V) ∉ q.edges →
          ∃ r : F.toHypergraph.Walk u v, r.vertices = q.vertices ∧ r.edges = q.edges :=
        fun q hq ↦ by
          induction q with
          | nil _ => exact ⟨.nil (mem_toH_V F _), rfl, rfl⟩
          | cons _ hg hu hv huv _ ih =>
            rcases mem_toH_E.mp hg with ⟨g₀, hg₀, rfl⟩
            obtain ⟨r', hrv, hre⟩ := ih fun hm ↦ hq (List.mem_cons_of_mem _ hm)
            exact ⟨.cons (g₀ : Set V) (coe_mem_toHypergraph_edgeSet.mpr
              ((Finset.mem_insert.mp hg₀).resolve_left fun h ↦ hq (h ▸ List.mem_cons_self)))
              hu hv huv r', by simp [hrv], by simp [hre]⟩
      obtain ⟨r, hrv, hre⟩ := hlift w hmem
      exact ((isLooseForest_iff_isAcyclic F).mp hF) r
        ⟨by rw [← Hypergraph.Walk.length_edges, hre, Hypergraph.Walk.length_edges]; exact hw.1,
          hrv ▸ hw.2.1, hre ▸ hw.2.2⟩

/-- In a loose forest `H` with `1 ≤ b`, `#H.components + (b - 1) * #H.edges = Fintype.card V`. -/
theorem IsLooseForest.card_components_add_mul_card_edges [Fintype V] (hb : 1 ≤ b)
    {H : UniformHypergraph b V} (hH : H.IsLooseForest) :
    #H.components + (b - 1) * #H.edges = Fintype.card V := by
  classical
  have key : ∀ (E : Finset (Finset V)) (hcard : ∀ e ∈ E, #e = b),
      (⟨E, hcard⟩ : UniformHypergraph b V).IsLooseForest →
        #(⟨E, hcard⟩ : UniformHypergraph b V).components + (b - 1) * #E = Fintype.card V := by
    intro E; induction E using Finset.induction_on with
    | empty =>
      intro hcard _; rw [show (⟨∅, hcard⟩ : UniformHypergraph b V) = empty b V by ext e; simp,
        card_components_empty, Finset.card_empty, mul_zero, add_zero]
    | @insert e E' he_not ih =>
      intro hcard hF'
      let F : UniformHypergraph b V := ⟨E', fun f hf ↦ hcard f (Finset.mem_insert_of_mem hf)⟩
      let F' : UniformHypergraph b V := ⟨insert e E', hcard⟩
      have hF : F.IsLooseForest := hF'.subset (Finset.subset_insert e E')
      have hinter := (isLooseForest_insert_iff hF he_not
        (hcard e (Finset.mem_insert_self e E'))).mp hF'
      have hIH : #F.components + (b - 1) * #E' = Fintype.card V := ih _ hF
      have he_ne : (e : Set V).Nonempty :=
        Finset.card_pos.mp (by rw [hcard e (Finset.mem_insert_self e E')]; omega)
      have hmerge := F'.toHypergraph.componentCount_spanningSub_union_singleton_add_ncard
        (Set.toFinite _) F.toHypergraph.edgeSet
        (coe_mem_toHypergraph_edgeSet.mpr (Finset.mem_insert_self e E')) he_ne
      rw [show F'.toHypergraph.spanningSub (F.toHypergraph.edgeSet ∪ {(e : Set V)}) =
          F'.toHypergraph by
        ext x; · simp
        · simp only [Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_union, Set.mem_singleton_iff,
            mem_toH_E, and_iff_right_iff_imp]
          exact fun ⟨f, hf, hfx⟩ ↦ hfx ▸ (Finset.mem_insert.mp hf).elim
            (fun h ↦ Or.inr (congrArg _ h)) (fun hf' ↦ Or.inl ⟨f, hf', rfl⟩),
        show F'.toHypergraph.spanningSub F.toHypergraph.edgeSet = F.toHypergraph by
          ext x; · simp
          · simp only [Hypergraph.mem_spanningSub_edgeSet_iff, mem_toH_E, and_iff_left_iff_imp]
            exact fun ⟨f, hf, hfx⟩ ↦ ⟨f, Finset.mem_insert_of_mem hf, hfx⟩,
        show {C ∈ F.toHypergraph.components | (C ∩ (e : Set V)).Nonempty}.ncard = b by
          rw [show {C ∈ F.toHypergraph.components | (C ∩ (e : Set V)).Nonempty} =
              F.toHypergraph.componentOf '' (e : Set V) by
            ext C; simp only [Set.mem_sep_iff, Set.mem_image]
            exact ⟨fun ⟨hC, x, hxC, hxe⟩ ↦
                ⟨x, hxe, F.toHypergraph.componentOf_eq_of_mem_components hC hxC⟩,
              fun ⟨x, hxe, hC⟩ ↦ hC ▸ ⟨F.toHypergraph.componentOf_mem_components (mem_toH_V F x),
                x, F.toHypergraph.mem_componentOf_self (mem_toH_V F x), hxe⟩⟩,
            Set.InjOn.ncard_image fun u hu v hv heq ↦
              Finset.card_le_one.mp (hinter (F.componentOf u) (F.componentOf_mem_components u))
                u (mem_inter.mpr ⟨hu, F.mem_componentOf_self u⟩)
                v (mem_inter.mpr ⟨hv, mem_componentOf_iff.mpr
                  ((F.toHypergraph.componentOf_eq_componentOf_iff (mem_toH_V F u)).mp heq)⟩),
            Set.ncard_coe_finset, hcard e (Finset.mem_insert_self e E')],
        ← card_components_eq_componentCount, ← card_components_eq_componentCount] at hmerge
      rw [Finset.card_insert_of_notMem he_not]
      change #F'.components + (b - 1) * (#E' + 1) = Fintype.card V
      have hmul : (b - 1) * (#E' + 1) = (b - 1) * #E' + (b - 1) := by ring
      omega
  exact key H.edges H.edge_card hH

/-- The hyperedges of `H` contained in a vertex subset `C : Finset V`. -/
def compEdges [DecidableEq V] (H : UniformHypergraph b V) (C : Finset V) : Finset (Finset V) :=
  H.edges.filter (· ⊆ C)

lemma compEdges_def [DecidableEq V] (H : UniformHypergraph b V) (C : Finset V) :
    H.compEdges C = H.edges.filter (· ⊆ C) := by rfl

@[simp, grind =]
theorem mem_compEdges_iff [DecidableEq V] {H : UniformHypergraph b V} {C e : Finset V} :
    e ∈ H.compEdges C ↔ e ∈ H.edges ∧ e ⊆ C := by rw [compEdges_def, Finset.mem_filter]

lemma compEdges_eq_edges_induce [DecidableEq V] (H : UniformHypergraph b V) (C : Finset V) :
    H.compEdges C = (H.induce C).edges := by ext e; simp

/-- When `1 ≤ b`, the componentwise edge counts `#(H.compEdges C)` sum to `#H.edges`. -/
theorem sum_card_compEdges_eq_card_edges [Fintype V] [DecidableEq V] (hb : 1 ≤ b)
    (H : UniformHypergraph b V) : ∑ C ∈ H.components, #(H.compEdges C) = #H.edges := by
  have hpart : ∀ e ∈ H.edges, ∃! C ∈ H.components, e ⊆ C := fun e he ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
    refine ⟨H.componentOf v, ⟨H.componentOf_mem_components v, fun w hw ↦
      mem_componentOf_iff.mpr (Hypergraph.VertReachable.of_mem_edgeSet
        (coe_mem_toHypergraph_edgeSet.mpr he) hv hw)⟩,
      fun C ⟨hC, heC⟩ ↦ (H.componentOf_eq_of_mem_components hC (heC hv)).symm⟩
  rw [← Finset.card_biUnion fun C₁ hC₁ C₂ hC₂ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦
      have ⟨_, _, huniq⟩ := hpart e (mem_compEdges_iff.mp he₁).1
      hne ((huniq C₁ ⟨hC₁, (mem_compEdges_iff.mp he₁).2⟩).trans
        (huniq C₂ ⟨hC₂, (mem_compEdges_iff.mp he₂).2⟩).symm),
    show H.components.biUnion H.compEdges = H.edges by
      ext e; simp only [Finset.mem_biUnion, mem_compEdges_iff]
      exact ⟨fun ⟨_, _, he, _⟩ ↦ he,
        fun he ↦ let ⟨C, ⟨hC, heC⟩, _⟩ := hpart e he; ⟨C, hC, he, heC⟩⟩]

/-- In a loose forest `H` (`1 ≤ b`), every component `C ∈ H.components` satisfies
`#C = 1 + (b - 1) * #(H.compEdges C)`. -/
theorem IsLooseForest.card_component_eq_one_add_mul_compEdges [Fintype V] [DecidableEq V]
    (hb : 1 ≤ b) {H : UniformHypergraph b V} (hH : H.IsLooseForest) {C : Finset V}
    (hC : C ∈ H.components) : #C = 1 + (b - 1) * #(H.compEdges C) := by
  have hle_all : ∀ D ∈ H.components, 1 + (b - 1) * #(H.compEdges D) ≤ #D := fun D hD ↦ by
    let HD := H.induce D
    have hHD : HD.IsLooseForest := hH.subset fun _ he ↦ (mem_induce_edges_iff.mp he).1
    have hout : ∀ u ∉ D, HD.componentOf u = {u} := fun u hu ↦ by
      ext v; simp only [mem_componentOf_iff, Finset.mem_singleton]
      refine ⟨?_, fun hv ↦ hv ▸ Hypergraph.VertReachable.refl (mem_toH_V HD _)⟩
      rintro ⟨-, -, hrel⟩
      induction hrel with
      | refl => rfl
      | tail _ hadj ih =>
        subst ih; rcases hadj with ⟨-, _, he, hue, _⟩; rcases mem_toH_E.mp he with ⟨f, hf, rfl⟩
        exact (hu ((mem_induce_edges_iff.mp hf).2 hue)).elim
    obtain ⟨u₀, hu₀⟩ := H.nonempty_of_mem_components hD
    have h1 := Finset.card_le_card (s := insert (HD.componentOf u₀)
        ((Finset.univ \ D).image (fun v ↦ ({v} : Finset V)))) (t := HD.components) fun X hX ↦
      (Finset.mem_insert.mp hX).elim (fun h ↦ h ▸ HD.componentOf_mem_components u₀) fun hX' ↦ by
        rcases Finset.mem_image.mp hX' with ⟨v, hv, rfl⟩
        exact hout v (Finset.mem_sdiff.mp hv).2 ▸ HD.componentOf_mem_components v
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact fun ⟨_, hvD, hv⟩ ↦
          hvD (Finset.mem_singleton.mp (hv ▸ HD.mem_componentOf_self u₀) ▸ hu₀)),
      Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ] at h1
    have heuler := hHD.card_components_add_mul_card_edges hb
    have hD_le : #D ≤ Fintype.card V := Finset.card_le_univ D
    rw [← compEdges_eq_edges_induce] at heuler; omega
  exact ((Finset.sum_eq_sum_iff_of_le hle_all).mp (by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum,
      H.sum_card_compEdges_eq_card_edges hb, H.sum_card_components,
      hH.card_components_add_mul_card_edges hb]) C hC).symm

/-- **Loose hypertree edge-count identity.** Every `b`-uniform loose hypertree `H` (`1 ≤ b`)
satisfies `1 + (b - 1) * #H.edges = Fintype.card V`. -/
theorem IsLooseHypertree.one_add_mul_card_edges [Fintype V] (hb : 1 ≤ b)
    {H : UniformHypergraph b V} (hT : H.IsLooseHypertree) :
    1 + (b - 1) * #H.edges = Fintype.card V := by
  have ⟨hF, h1⟩ := (isLooseHypertree_iff_isLooseForest_and_card_components_eq_one hb H).mp hT
  have := hF.card_components_add_mul_card_edges hb; omega

/-- In a `b`-uniform loose hypertree (`1 ≤ b`),
`∑ v : V, H.degree v = Fintype.card V + #H.edges - 1`. -/
theorem IsLooseHypertree.sum_degree_eq_card_add_edges_sub_one [Fintype V] [DecidableEq V]
    (hb : 1 ≤ b) {H : UniformHypergraph b V} (hT : H.IsLooseHypertree) :
    ∑ v : V, H.degree v = Fintype.card V + #H.edges - 1 := by
  have hsum := H.sum_degree_eq_mul_card_edges; have hedge := hT.one_add_mul_card_edges hb
  have hmul : b * #H.edges = (b - 1) * #H.edges + #H.edges := by
    cases b with | zero => omega | succ d => simp [Nat.succ_mul]
  omega

/-- Every vertex of a `b`-uniform loose hypertree (`1 ≤ b`) with at least one edge has degree
at least `1`. -/
theorem IsLooseHypertree.one_le_degree [DecidableEq V] (hb : 1 ≤ b)
    {H : UniformHypergraph b V} (hT : H.IsLooseHypertree) (he : 1 ≤ #H.edges) (v : V) :
    1 ≤ H.degree v := by
  obtain ⟨e, heH⟩ := Finset.card_pos.mp (by omega : 0 < #H.edges)
  obtain ⟨w, hwe⟩ := Finset.card_pos.mp (by rw [H.edge_card e heH]; omega : 0 < #e)
  by_cases hvw : v = w
  · subst hvw; rw [degree_def]; exact Finset.card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨heH, hwe⟩⟩
  · have hc := ((isLooseHypertree_iff_isLooseForest_and_isConnected hb H).mp hT).2
    obtain ⟨p⟩ := Hypergraph.vertReachable_iff_exists_walk.mp (hc.2 (mem_toH_V H v) (mem_toH_V H w))
    cases p with
    | nil _ => exact (hvw rfl).elim
    | cons _ hf hv _ _ _ =>
      rcases mem_toH_E.mp hf with ⟨f₀, hf₀, rfl⟩
      rw [degree_def]; exact Finset.card_pos.mpr ⟨f₀, mem_incEdges_iff.mpr ⟨hf₀, hv⟩⟩

/-- In a `b`-uniform loose hypertree (`1 ≤ b`) with `1 ≤ #H.edges`,
`∑ v : V, (H.degree v - 1) = #H.edges - 1`. -/
theorem IsLooseHypertree.sum_degree_sub_one [Fintype V] [DecidableEq V] (hb : 1 ≤ b)
    {H : UniformHypergraph b V} (hT : H.IsLooseHypertree) (he : 1 ≤ #H.edges) :
    ∑ v : V, (H.degree v - 1) = #H.edges - 1 := by
  rw [Finset.sum_tsub_distrib Finset.univ (fun v _ ↦ hT.one_le_degree hb he v),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    hT.sum_degree_eq_card_add_edges_sub_one hb]
  have := hT.one_add_mul_card_edges hb; omega

/-! ### 3. Canonical Loose Paths and Realization of Component Edge Counts -/

/-- Vertex embedding `i ↦ (b - 1) * j + i` for the `j`-th hyperedge of `loosePath b k`. -/
def loosePathVertex (b k : ℕ) (j : Fin k) : Fin b ↪ Fin (1 + (b - 1) * k) :=
  ⟨fun i ↦ ⟨(b - 1) * j.val + i.val, by
      have hj : j.val + 1 ≤ k := j.isLt; have hi : i.val ≤ b - 1 := by omega
      have hmul : (b - 1) * j.val + (b - 1) = (b - 1) * (j.val + 1) := by ring
      have hle : (b - 1) * (j.val + 1) ≤ (b - 1) * k := Nat.mul_le_mul_left _ hj; omega⟩,
    fun _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩

/-- The `j`-th hyperedge `{(b - 1) * j, ..., (b - 1) * j + (b - 1)}` of `loosePath b k`. -/
def loosePathEdge (b k : ℕ) (j : Fin k) : Finset (Fin (1 + (b - 1) * k)) :=
  Finset.univ.map (loosePathVertex b k j)

lemma loosePathEdge_def (b k : ℕ) (j : Fin k) :
    loosePathEdge b k j = Finset.univ.map (loosePathVertex b k j) := by rfl

@[simp]
theorem card_loosePathEdge (b k : ℕ) (j : Fin k) : #(loosePathEdge b k j) = b := by
  rw [loosePathEdge_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

@[simp, grind =]
theorem mem_loosePathEdge_iff {b k : ℕ} {j : Fin k} {v : Fin (1 + (b - 1) * k)} :
    v ∈ loosePathEdge b k j ↔ (b - 1) * j.val ≤ v.val ∧ v.val < (b - 1) * j.val + b := by
  rw [loosePathEdge_def, Finset.mem_map]; simp only [Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ by have hv : (b - 1) * j.val + i.val = v.val := congrArg Fin.val hi; omega,
    fun ⟨h1, h2⟩ ↦ ⟨⟨v.val - (b - 1) * j.val, by omega⟩,
      Fin.ext (by change (b - 1) * j.val + (v.val - (b - 1) * j.val) = v.val; omega)⟩⟩

/-- When `2 ≤ b`, distinct indices yield distinct hyperedges `loosePathEdge b k j`. -/
theorem loosePathEdge_injective {b k : ℕ} (hb : 2 ≤ b) :
    Function.Injective (loosePathEdge b k) := fun j₁ j₂ heq ↦ by_contra fun hne ↦ by
  have haux : ∀ {a c : Fin k}, a.val < c.val → loosePathEdge b k a ≠ loosePathEdge b k c :=
    fun {a c} hac h ↦ by
      have hle : (b - 1) * a.val ≤ (b - 1) * k := Nat.mul_le_mul_left _ (by omega)
      have hv1 : (⟨(b - 1) * a.val, by omega⟩ : Fin (1 + (b - 1) * k)) ∈ loosePathEdge b k a :=
        mem_loosePathEdge_iff.mpr ⟨le_rfl, by change (b - 1) * a.val < (b - 1) * a.val + b; omega⟩
      have hge : (b - 1) * c.val ≤ (b - 1) * a.val := (mem_loosePathEdge_iff.mp (h ▸ hv1)).1
      have hlt' : (b - 1) * a.val < (b - 1) * c.val :=
          Nat.mul_lt_mul_of_pos_left hac (by omega); omega
  exact (Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)).elim (fun h ↦ haux h heq) (fun h ↦ haux h heq.symm)

/-- The canonical `k`-edge `b`-uniform **loose path** on `Fin (1 + (b - 1) * k)`. -/
def loosePath (b k : ℕ) : UniformHypergraph b (Fin (1 + (b - 1) * k)) where
  edges := Finset.univ.image (loosePathEdge b k)
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨j, _, rfl⟩; exact card_loosePathEdge b k j

lemma loosePath_def (b k : ℕ) :
    (loosePath b k).edges = Finset.univ.image (loosePathEdge b k) := by rfl

@[simp, grind =]
theorem mem_edges_loosePath_iff {b k : ℕ} {e : Finset (Fin (1 + (b - 1) * k))} :
    e ∈ (loosePath b k).edges ↔ ∃ j : Fin k, loosePathEdge b k j = e := by simp [loosePath_def]

@[simp]
theorem card_edges_loosePath {b : ℕ} (hb : 2 ≤ b) (k : ℕ) : #(loosePath b k).edges = k := by
  rw [loosePath_def, Finset.card_image_of_injective _ (loosePathEdge_injective hb),
    Finset.card_univ, Fintype.card_fin]

/-- When `2 ≤ b`, every vertex of `loosePath b k` has degree at most `2`. -/
theorem degree_loosePath_le_two {b : ℕ} (hb : 2 ≤ b) (k : ℕ) (v : Fin (1 + (b - 1) * k)) :
    (loosePath b k).degree v ≤ 2 := by
  rw [degree_def, incEdges_def, loosePath_def]; set q := v.val / (b - 1)
  have hsub : (Finset.univ.image (loosePathEdge b k)).filter (v ∈ ·) ⊆
      (Finset.univ.filter (fun j : Fin k ↦ j.val = q) ∪
        Finset.univ.filter (fun j : Fin k ↦ j.val + 1 = q)).image (loosePathEdge b k) := by
    intro _ he; rcases Finset.mem_filter.mp he with ⟨he_img, hve⟩
    rcases Finset.mem_image.mp he_img with ⟨j, _, rfl⟩; refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    obtain ⟨h1, h2⟩ := mem_loosePathEdge_iff.mp hve; have hd : 0 < b - 1 := by omega
    have hq1 : j.val ≤ q := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact h1)
    have hq2 : q < j.val + 2 := (Nat.div_lt_iff_lt_mul hd).mpr (by
      have hmul : (j.val + 2) * (b - 1) = (b - 1) * j.val + 2 * (b - 1) := by ring
      omega)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hc1 : #(Finset.univ.filter (fun j : Fin k ↦ j.val = q)) ≤ 1 := Finset.card_le_one.mpr
    fun _ ha _ hc ↦ Fin.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm)
  have hc2 : #(Finset.univ.filter (fun j : Fin k ↦ j.val + 1 = q)) ≤ 1 := Finset.card_le_one.mpr
    fun _ ha _ hc ↦
      Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hc).2; omega)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Finset.card_union_le _ _).trans (by omega)))

/-- When `2 ≤ b`, the canonical loose path `loosePath b k` is a loose hypertree for every `k`. -/
theorem isLooseHypertree_loosePath {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (loosePath b k).IsLooseHypertree := by
  have hb1 : 1 ≤ b := by omega
  induction k with
  | zero =>
    rw [isLooseHypertree_iff_isLooseForest_and_card_components_eq_one hb1,
      show loosePath b 0 = empty b (Fin (1 + (b - 1) * 0)) by
        ext e; simp only [mem_edges_loosePath_iff, edges_empty, Finset.notMem_empty, iff_false,
          not_exists]; exact fun j ↦ j.elim0,
      card_components_empty, Fintype.card_fin]
    exact ⟨isLooseForest_empty b _, by omega⟩
  | succ k ih =>
    let n := 1 + (b - 1) * k; let n' := 1 + (b - 1) * (k + 1)
    let emb : Fin n ↪ Fin n' := Fin.castLEEmb (by
      have : (b - 1) * k ≤ (b - 1) * (k + 1) := Nat.mul_le_mul_left _ (Nat.le_succ k); omega)
    let Pprev : UniformHypergraph b (Fin n') := (loosePath b k).map emb
    let elast : Finset (Fin n') := loosePathEdge b (k + 1) ⟨k, Nat.lt_succ_self k⟩
    have hPprev_edges : ∀ e ∈ Pprev.edges, ∀ v ∈ e, v.val < n := fun _ he _ hv ↦ by
      rcases mem_map_edges.mp he with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩; exact x.isLt
    have helast_not : elast ∉ Pprev.edges := fun hmem ↦ by
      have hmul : (b - 1) * k + (b - 1) = (b - 1) * (k + 1) := by ring
      have hlt := hPprev_edges elast hmem ⟨(b - 1) * k + (b - 1), by omega⟩
        (mem_loosePathEdge_iff.mpr ⟨by dsimp; omega, by dsimp; omega⟩)
      dsimp only [n] at hlt; omega
    have hmap_edge : ∀ j : Fin k,
        (loosePathEdge b k j).map emb =
            loosePathEdge b (k + 1) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
      intro j; ext v; rw [Finset.mem_map, mem_loosePathEdge_iff]
      refine ⟨fun ⟨_, hx, hxv⟩ ↦ by
          obtain ⟨h1, h2⟩ := mem_loosePathEdge_iff.mp hx; exact hxv ▸ ⟨h1, h2⟩,
        fun ⟨hv1, hv2⟩ ↦ ?_⟩
      have h1 : (b - 1) * j.val + (b - 1) = (b - 1) * (j.val + 1) := by ring
      have h2 : (b - 1) * (j.val + 1) ≤ (b - 1) * k := Nat.mul_le_mul_left _ j.isLt
      have hv2' : v.val < (b - 1) * j.val + b := hv2
      exact ⟨⟨v.val, by dsimp only [n]; omega⟩, mem_loosePathEdge_iff.mpr ⟨hv1, hv2'⟩, Fin.ext rfl⟩
    have hEq_path : loosePath b (k + 1) = ⟨insert elast Pprev.edges, fun f hf ↦
        (Finset.mem_insert.mp hf).elim
          (fun h ↦ h ▸ card_loosePathEdge b (k + 1) ⟨k, Nat.lt_succ_self k⟩)
          (Pprev.edge_card f)⟩ := by
      ext e; simp only [mem_edges_loosePath_iff, Finset.mem_insert]
      refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ (if hjk : j.val = k then Or.inl (congrArg _ (Fin.ext hjk)) else
          Or.inr (mem_map_edges.mpr ⟨loosePathEdge b k ⟨j.val, by omega⟩,
            mem_edges_loosePath_iff.mpr ⟨⟨j.val, by omega⟩, rfl⟩,
            (hmap_edge ⟨j.val, by omega⟩).trans (congrArg _ (Fin.ext rfl))⟩)), ?_⟩
      rintro (rfl | he)
      · exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
      · rcases mem_map_edges.mp he with ⟨f, hf, rfl⟩
        rcases mem_edges_loosePath_iff.mp hf with ⟨j, rfl⟩
        exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, (hmap_edge j).symm⟩
    have hreach_ge : ∀ {u v : Fin n'}, n ≤ u.val → Pprev.toHypergraph.VertReachable u v →
        v = u := by
      rintro u v hu ⟨-, -, hrel⟩
      induction hrel with
      | refl => rfl
      | tail _ hadj ih =>
        subst ih; rcases hadj with ⟨-, _, he, hue, _⟩; rcases mem_toH_E.mp he with ⟨f, hf, rfl⟩
        have := hPprev_edges f hf _ hue; omega
    have hforest : (loosePath b (k + 1)).IsLooseForest :=
      hEq_path.symm ▸ (isLooseForest_insert_iff (isLooseForest_map emb ih.isLooseForest)
        helast_not (card_loosePathEdge b (k + 1) ⟨k, Nat.lt_succ_self k⟩)).mpr fun C hC ↦
          Finset.card_le_one.mpr fun u hu v hv ↦ by
            have hu1 : (b - 1) * k ≤ u.val := (mem_loosePathEdge_iff.mp (mem_inter.mp hu).1).1
            have hv1 : (b - 1) * k ≤ v.val := (mem_loosePathEdge_iff.mp (mem_inter.mp hv).1).1
            have huv := Pprev.componentOf_eq_componentOf_iff.mp
              ((Pprev.componentOf_eq_of_mem_components hC (mem_inter.mp hu).2).trans
                (Pprev.componentOf_eq_of_mem_components hC (mem_inter.mp hv).2).symm)
            by_cases hu_ge : n ≤ u.val
            · exact (hreach_ge hu_ge huv).symm
            · by_cases hv_ge : n ≤ v.val
              · exact hreach_ge hv_ge huv.symm
              · exact Fin.ext (by dsimp only [n] at hu_ge hv_ge; omega)
    rw [isLooseHypertree_iff_isLooseForest_and_card_components_eq_one hb1]
    have heuler := hforest.card_components_add_mul_card_edges hb1
    rw [card_edges_loosePath hb (k + 1), Fintype.card_fin] at heuler; exact ⟨hforest, by omega⟩

/-- **Realization of prescribed component edge counts.** Given `2 ≤ b`, a finite vertex type `V`,
and `e : Fin m → ℕ` with `∑ i, (1 + (b - 1) * e i) = Fintype.card V`, there exists a `b`-uniform
loose forest `F` on `V` with `#F.edges = ∑ i, e i`, `#F.components = m`, and a bijection
`φ : Fin m ≃ F.components` with `#(φ i).1 = 1 + (b - 1) * e i` and
`#(F.compEdges (φ i).1) = e i`. -/
theorem exists_isLooseForest_compEdgeCounts {b m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hb : 2 ≤ b) (e : Fin m → ℕ)
    (hsum : ∑ i : Fin m, (1 + (b - 1) * e i) = Fintype.card V) :
    ∃ (F : UniformHypergraph b V),
      F.IsLooseForest ∧ #F.edges = ∑ i : Fin m, e i ∧ #F.components = m ∧
        ∃ φ : Fin m ≃ F.components,
          ∀ i : Fin m, #(φ i).val = 1 + (b - 1) * e i ∧ #(F.compEdges (φ i).val) = e i := by
  have hb1 : 1 ≤ b := by omega
  let U := Σ i : Fin m, Fin (1 + (b - 1) * e i)
  let ψ : U ≃ V := Fintype.equivOfCardEq (by simpa [U] using hsum)
  let fiberEmb (i : Fin m) : Fin (1 + (b - 1) * e i) ↪ U :=
    ⟨fun x ↦ ⟨i, x⟩, fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let fiberEdges (i : Fin m) : Finset (Finset U) :=
    (loosePath b (e i)).edges.map (Finset.mapEmbedding (fiberEmb i)).toEmbedding
  have hdisj_fe : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fiberEdges :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun _ hfi hfj ↦ by
      rcases Finset.mem_map.mp hfi with ⟨g₁, hg₁, rfl⟩
      rcases Finset.mem_map.mp hfj with ⟨_, _, hg₂⟩
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(loosePath b (e i)).edge_card g₁ hg₁]; omega)
      have h1 : fiberEmb i x ∈ (Finset.mapEmbedding (fiberEmb i)).toEmbedding g₁ :=
        Finset.mem_map_of_mem _ hx
      rw [← hg₂] at h1; rcases Finset.mem_map.mp h1 with ⟨_, _, hy⟩
      exact hij (congrArg Sigma.fst hy).symm
  let F₀ : UniformHypergraph b U := ⟨Finset.univ.biUnion fiberEdges, fun _ hf ↦ by
    rcases Finset.mem_biUnion.mp hf with ⟨i, _, hfi⟩; rcases Finset.mem_map.mp hfi with ⟨g, hg, rfl⟩
    simpa using (loosePath b (e i)).edge_card g hg⟩
  have hF₀_edges_card : #F₀.edges = ∑ i : Fin m, e i := by
    change #(Finset.univ.biUnion fiberEdges) = _; rw [Finset.card_biUnion hdisj_fe]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [fiberEdges, card_edges_loosePath hb]
  have hF₀_reach_iff : ∀ x y : U, F₀.toHypergraph.VertReachable x y ↔ x.1 = y.1 := fun x y ↦ by
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases h with ⟨-, -, hrel⟩
      induction hrel with
      | refl => rfl
      | tail _ ha ih =>
        rcases ha with ⟨-, _, hS, hx, hy⟩; rcases mem_toH_E.mp hS with ⟨_, hf, rfl⟩
        rcases Finset.mem_biUnion.mp hf with ⟨i, _, hfi⟩
        rcases Finset.mem_map.mp hfi with ⟨g, _, rfl⟩
        rcases Finset.mem_map.mp (show _ ∈ g.map (fiberEmb i) from hx) with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp (show _ ∈ g.map (fiberEmb i) from hy) with ⟨_, _, rfl⟩
        exact ih
    · rcases x with ⟨i, a⟩; rcases y with ⟨j, c⟩; intro hij; dsimp only at hij; subst hij
      rcases (((isLooseHypertree_iff_isLooseForest_and_isConnected hb1 _).mp
        (isLooseHypertree_loosePath hb (e i))).2).2 (mem_toH_V _ a) (mem_toH_V _ c) with ⟨-, -, hr⟩
      refine ⟨mem_toH_V _ _, mem_toH_V _ _, ?_⟩
      induction hr with
      | refl => exact .refl
      | tail _ ha ih =>
        rcases ha with ⟨hne, _, hS, hz, hw⟩; rcases mem_toH_E.mp hS with ⟨g, hg, rfl⟩
        exact ih.tail ⟨(fiberEmb i).injective.ne hne, _,
          coe_mem_toHypergraph_edgeSet.mpr (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, Finset.mem_map_of_mem _ hg⟩),
          Finset.mem_map_of_mem _ hz, Finset.mem_map_of_mem _ hw⟩
  have hF₀_forest : F₀.IsLooseForest := by
    rw [isLooseForest_iff_isAcyclic]; intro x w hw
    have hsub_i : ∀ {y z : U} (q : F₀.toHypergraph.Walk y z), y.1 = x.1 →
        ∃ r : ((loosePath b (e x.1)).map (fiberEmb x.1)).toHypergraph.Walk y z,
          r.vertices = q.vertices ∧ r.edges = q.edges := fun q hy ↦ by
      induction q with
      | nil _ => exact ⟨.nil (mem_toH_V _ _), rfl, rfl⟩
      | @cons u v _ _ hS hu hv huv _ ih =>
        rcases mem_toH_E.mp hS with ⟨_, hf, rfl⟩; rcases Finset.mem_biUnion.mp hf with ⟨i, _, hfi⟩
        rcases Finset.mem_map.mp hfi with ⟨g, hg, rfl⟩
        rcases Finset.mem_map.mp (show u ∈ g.map (fiberEmb i) from hu) with ⟨_, _, ha⟩
        rcases Finset.mem_map.mp (show v ∈ g.map (fiberEmb i) from hv) with ⟨_, _, hc⟩
        obtain rfl : i = x.1 := (congrArg Sigma.fst ha).trans hy
        obtain ⟨r, hrv, hre⟩ := ih (congrArg Sigma.fst hc).symm
        exact ⟨.cons _ (coe_mem_toHypergraph_edgeSet.mpr (mem_map_edges.mpr ⟨g, hg, rfl⟩))
          hu hv huv r, by simp [hrv], by simp [hre]⟩
    obtain ⟨r, hrv, hre⟩ := hsub_i w rfl
    exact ((isLooseForest_iff_isAcyclic _).mp
      (isLooseForest_map (fiberEmb x.1) (isLooseHypertree_loosePath hb (e x.1)).isLooseForest)) r
      ⟨by rw [← Hypergraph.Walk.length_edges, hre, Hypergraph.Walk.length_edges]; exact hw.1,
        hrv ▸ hw.2.1, hre ▸ hw.2.2⟩
  let fiberSet (i : Fin m) : Finset U := Finset.univ.map (fiberEmb i)
  let z0 (i : Fin m) : Fin (1 + (b - 1) * e i) := ⟨0, by omega⟩
  have hcomp_eq : ∀ i, F₀.componentOf ⟨i, z0 i⟩ = fiberSet i := fun i ↦ by
    ext ⟨j, x⟩; simp only [mem_componentOf_iff, hF₀_reach_iff, fiberSet, Finset.mem_map,
      Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by subst h; exact ⟨x, rfl⟩, fun ⟨_, hx⟩ ↦ congrArg Sigma.fst hx⟩
  have hF₀_comps : F₀.components = Finset.univ.image fiberSet := by
    ext C; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hC ↦ ?_, fun ⟨i, hi⟩ ↦ hi ▸ hcomp_eq i ▸ F₀.componentOf_mem_components _⟩
    obtain ⟨⟨i, x⟩, hxC⟩ := F₀.nonempty_of_mem_components hC
    have h1 : F₀.componentOf ⟨i, z0 i⟩ = F₀.componentOf ⟨i, x⟩ :=
      F₀.componentOf_eq_componentOf_iff.mpr ((hF₀_reach_iff _ _).mpr rfl)
    have h2 : F₀.componentOf ⟨i, x⟩ = C := F₀.componentOf_eq_of_mem_components hC hxC
    exact ⟨i, (hcomp_eq i).symm.trans (h1.trans h2)⟩
  have hfiberSet_inj : Function.Injective fiberSet := fun i j hij ↦ by
    rcases Finset.mem_map.mp (show (⟨i, z0 i⟩ : U) ∈ fiberSet j from
      hij ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)) with ⟨_, _, hx⟩
    exact (congrArg Sigma.fst hx).symm
  let F := F₀.mapEquiv ψ
  have hF_forest : F.IsLooseForest := (isLooseForest_mapEquiv ψ F₀).mpr hF₀_forest
  have hF_comps : F.components =
      (Finset.univ.image fiberSet).map (Finset.mapEmbedding ψ.toEmbedding).toEmbedding := by
    rw [components_mapEquiv, hF₀_comps]
  let toComp (i : Fin m) : F.components := ⟨(fiberSet i).map ψ.toEmbedding,
    hF_comps ▸ Finset.mem_map_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have htoComp_bij : Function.Bijective toComp :=
    ⟨fun _ _ h ↦ hfiberSet_inj ((Finset.mapEmbedding ψ.toEmbedding).injective
        (congrArg Subtype.val h)),
     fun C ↦ by
      have hCmem : C.val ∈ (Finset.univ.image fiberSet).map
          (Finset.mapEmbedding ψ.toEmbedding).toEmbedding := hF_comps ▸ C.property
      rcases Finset.mem_map.mp hCmem with ⟨_, hD, hDC⟩
      rcases Finset.mem_image.mp hD with ⟨i, _, rfl⟩
      exact ⟨i, Subtype.ext hDC⟩⟩
  refine ⟨F, hF_forest, by rw [card_edges_mapEquiv, hF₀_edges_card],
    by rw [card_components_mapEquiv, hF₀_comps, Finset.card_image_of_injective _ hfiberSet_inj,
      Finset.card_univ, Fintype.card_fin], Equiv.ofBijective toComp htoComp_bij, fun i ↦ ?_⟩
  change #(toComp i).val = 1 + (b - 1) * e i ∧ #(F.compEdges (toComp i).val) = e i
  have hcard_i : #(toComp i).val = 1 + (b - 1) * e i := by
    change #((fiberSet i).map ψ.toEmbedding) = _; simp [fiberSet]
  have hce := hF_forest.card_component_eq_one_add_mul_compEdges hb1 (toComp i).property
  rw [hcard_i] at hce
  exact ⟨hcard_i, Nat.eq_of_mul_eq_mul_left (by omega : 0 < b - 1) (by omega)⟩

/-! ### 4. Component Contraction Characterization and Fiber Cardinality -/

/-- The component contraction of `e : Finset V` with respect to `F`: components meeting `e`. -/
noncomputable def contractEdge [Fintype V] [DecidableEq V] (F : UniformHypergraph b V)
    (e : Finset V) : Finset F.components :=
        F.components.attach.filter (fun C ↦ (e ∩ C.val).Nonempty)

lemma contractEdge_def [Fintype V] [DecidableEq V] (F : UniformHypergraph b V) (e : Finset V) :
    F.contractEdge e = F.components.attach.filter (fun C ↦ (e ∩ C.val).Nonempty) := by rfl

@[simp, grind =]
theorem mem_contractEdge_iff [Fintype V] [DecidableEq V] {F : UniformHypergraph b V}
    {e : Finset V} {C : F.components} : C ∈ F.contractEdge e ↔ (e ∩ C.val).Nonempty := by
  simp [contractEdge_def]

/-- `#(F.contractEdge e) = #e` iff `e` meets every component of `F` in at most one vertex. -/
theorem card_contractEdge_eq_iff [Fintype V] [DecidableEq V] (F : UniformHypergraph b V)
    (e : Finset V) : #(F.contractEdge e) = #e ↔ ∀ C ∈ F.components, #(e ∩ C) ≤ 1 := by
  have hdisj : (F.contractEdge e : Set F.components).PairwiseDisjoint (fun C ↦ e ∩ C.val) :=
    fun C₁ _ C₂ _ hne ↦ (F.components_pairwiseDisjoint C₁.property C₂.property
        (Subtype.coe_ne_coe.mpr hne)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hbiUnion : (F.contractEdge e).biUnion (fun C ↦ e ∩ C.val) = e := by
    ext v; simp only [Finset.mem_biUnion, mem_contractEdge_iff, Finset.mem_inter]
    exact ⟨fun ⟨_, _, hv, _⟩ ↦ hv, fun hv ↦
      ⟨⟨F.componentOf v, F.componentOf_mem_components v⟩,
        ⟨v, mem_inter.mpr ⟨hv, F.mem_componentOf_self v⟩⟩, hv, F.mem_componentOf_self v⟩⟩
  have hcard_e : #e = ∑ C ∈ F.contractEdge e, #(e ∩ C.val) := by
    conv_lhs => rw [← hbiUnion]
    exact Finset.card_biUnion hdisj
  have hle_one : ∀ C ∈ F.contractEdge e, 1 ≤ #(e ∩ C.val) :=
    fun _ hC ↦ Finset.card_pos.mpr (mem_contractEdge_iff.mp hC)
  rw [hcard_e, Finset.card_eq_sum_ones, Finset.sum_eq_sum_iff_of_le (fun C hC ↦ hle_one C hC)]
  exact ⟨fun h C hC ↦ if hne : (e ∩ C).Nonempty
      then le_of_eq (h ⟨C, hC⟩ (mem_contractEdge_iff.mpr hne)).symm
      else by rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega,
    fun h C hC ↦ by have := hle_one C hC; have := h C.val C.property; omega⟩

/-- The `b`-uniform hypergraph on `F.components` obtained by contracting a family `E` of
`b`-element subsets each meeting every component of `F` in at most one vertex. -/
noncomputable def contractHypergraph [Fintype V] [DecidableEq V] (F : UniformHypergraph b V)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, #e = b ∧ ∀ C ∈ F.components, #(e ∩ C) ≤ 1) :
    UniformHypergraph b F.components where
  edges := E.image F.contractEdge
  edge_card _ hf := by
    rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
    rw [(F.card_contractEdge_eq_iff e).mpr (hE e he).2, (hE e he).1]

lemma contractHypergraph_def [Fintype V] [DecidableEq V] (F : UniformHypergraph b V)
    (E : Finset (Finset V)) (hE : ∀ e ∈ E, #e = b ∧ ∀ C ∈ F.components, #(e ∩ C) ≤ 1) :
    (F.contractHypergraph E hE).edges = E.image F.contractEdge := by rfl

@[simp, grind =]
theorem mem_edges_contractHypergraph_iff [Fintype V] [DecidableEq V] {F : UniformHypergraph b V}
    {E : Finset (Finset V)} {hE : ∀ e ∈ E, #e = b ∧ ∀ C ∈ F.components, #(e ∩ C) ≤ 1}
    {f : Finset F.components} :
    f ∈ (F.contractHypergraph E hE).edges ↔ ∃ e ∈ E, F.contractEdge e = f := by
  simp [contractHypergraph_def]

private noncomputable def compNode [Fintype V] (F : UniformHypergraph b V) (v : V) :
    F.components := ⟨F.componentOf v, F.componentOf_mem_components v⟩

private lemma compNode_eq [Fintype V] {F : UniformHypergraph b V} {C : F.components} {v : V}
    (hv : v ∈ C.val) : compNode F v = C :=
        Subtype.ext (F.componentOf_eq_of_mem_components C.property hv)

private lemma vertReachable_of_mem_comp [Fintype V] {F : UniformHypergraph b V} {C : Finset V}
    (hC : C ∈ F.components) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    F.toHypergraph.VertReachable u v := F.componentOf_eq_componentOf_iff.mp
  ((F.componentOf_eq_of_mem_components hC hu).trans (F.componentOf_eq_of_mem_components hC hv).symm)

/-- If `T` is a loose forest extending `F`, every added edge meets each component of `F` in at most
one vertex. -/
theorem IsLooseForest.card_inter_component_le_one_of_subset [Fintype V] [DecidableEq V]
    {F T : UniformHypergraph b V} (hT : T.IsLooseForest) (hFT : F.edges ⊆ T.edges)
    {e : Finset V} (he : e ∈ T.edges \ F.edges) : ∀ C ∈ F.components, #(e ∩ C) ≤ 1 := by
  obtain ⟨heT, heF⟩ := Finset.mem_sdiff.mp he
  exact (isLooseForest_insert_iff (hT.subset hFT) heF (T.edge_card e heT)).mp
    (hT.subset (Finset.insert_subset heT hFT))

private def unionHG [DecidableEq V] (F : UniformHypergraph b V) (E : Finset (Finset V))
    (hE : ∀ e ∈ E, #e = b) : UniformHypergraph b V :=
  ⟨F.edges ∪ E, fun e he ↦ (Finset.mem_union.mp he).elim (F.edge_card e) (hE e)⟩

private lemma vertReachable_union_iff_contract [Fintype V] [DecidableEq V]
    (F : UniformHypergraph b V) (E : Finset (Finset V))
    (hE : ∀ e ∈ E, #e = b ∧ ∀ C ∈ F.components, #(e ∩ C) ≤ 1) (u v : V) :
    (unionHG F E fun e he ↦ (hE e he).1).toHypergraph.VertReachable u v ↔
      (F.contractHypergraph E hE).toHypergraph.VertReachable (compNode F u) (compNode F v) := by
  let H := unionHG F E fun e he ↦ (hE e he).1; let Hc := F.contractHypergraph E hE
  have hF_H : ∀ {x y}, F.toHypergraph.VertReachable x y → H.toHypergraph.VertReachable x y :=
    fun h ↦ h.mono_edgeSet (by simp) fun _ he ↦ by
      rcases mem_toH_E.mp he with ⟨f, hf, rfl⟩
      exact coe_mem_toHypergraph_edgeSet.mpr (Finset.mem_union_left _ hf)
  refine ⟨fun h ↦ ?_, fun hrc ↦ ?_⟩
  · rcases h with ⟨-, -, hrel⟩
    induction hrel with
    | refl => exact Hypergraph.VertReachable.refl (mem_toH_V Hc _)
    | @tail x y _ hadj ih =>
      rcases hadj with ⟨-, _, hS, hx, hy⟩; rcases mem_toH_E.mp hS with ⟨e, he, rfl⟩
      rcases Finset.mem_union.mp he with heF | heE
      · exact (Subtype.ext (F.componentOf_eq_componentOf_iff.mpr
          (Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr heF) hx hy)) :
          compNode F x = compNode F y) ▸ ih
      · exact ih.trans (Hypergraph.VertReachable.of_mem_edgeSet
          (coe_mem_toHypergraph_edgeSet.mpr (mem_edges_contractHypergraph_iff.mpr ⟨e, heE, rfl⟩))
          (mem_contractEdge_iff.mpr ⟨x, mem_inter.mpr ⟨hx, F.mem_componentOf_self x⟩⟩)
          (mem_contractEdge_iff.mpr ⟨y, mem_inter.mpr ⟨hy, F.mem_componentOf_self y⟩⟩))
  · have key : ∀ {C₁ C₂ : F.components}, Hc.toHypergraph.VertReachable C₁ C₂ →
        ∀ a ∈ C₁.val, ∀ c ∈ C₂.val, H.toHypergraph.VertReachable a c := by
      rintro C₁ C₂ ⟨-, -, hrel⟩
      induction hrel with
      | refl => exact fun a ha c hc ↦ hF_H (vertReachable_of_mem_comp C₁.property ha hc)
      | @tail _ D₂ _ hadj ih =>
        intro a ha c hc; rcases hadj with ⟨-, _, hS, hD₁, hD₂⟩
        rcases mem_toH_E.mp hS with ⟨_, hf, rfl⟩
        rcases mem_edges_contractHypergraph_iff.mp hf with ⟨e, heE, rfl⟩
        obtain ⟨x, hx⟩ := mem_contractEdge_iff.mp hD₁; obtain ⟨y, hy⟩ := mem_contractEdge_iff.mp hD₂
        exact (ih a ha x (mem_inter.mp hx).2).trans ((Hypergraph.VertReachable.of_mem_edgeSet
            (coe_mem_toHypergraph_edgeSet.mpr (Finset.mem_union_right _ heE))
            (mem_inter.mp hx).1 (mem_inter.mp hy).1).trans
            (hF_H (vertReachable_of_mem_comp D₂.property (mem_inter.mp hy).2 hc)))
    exact key hrc u (F.mem_componentOf_self u) v (F.mem_componentOf_self v)

private lemma isLooseForest_union_iff_contract [Fintype V] [DecidableEq V] (hb : 2 ≤ b)
    {F : UniformHypergraph b V} (hF : F.IsLooseForest) (E : Finset (Finset V))
    (hdisj : Disjoint F.edges E) (hE : ∀ e ∈ E, #e = b ∧ ∀ C ∈ F.components, #(e ∩ C) ≤ 1) :
    (unionHG F E fun e he ↦ (hE e he).1).IsLooseForest ↔
      (F.contractHypergraph E hE).IsLooseForest ∧
        Set.InjOn F.contractEdge (E : Set (Finset V)) := by
  induction E using Finset.induction_on with
  | empty =>
    rw [show unionHG F ∅ (fun e he ↦ (hE e he).1) = F by ext e; simp [unionHG],
      show F.contractHypergraph ∅ hE = empty b F.components by ext f; simp]
    simp [hF]
  | @insert e E' he_not ih =>
    have hdisj' := hdisj.mono_right (Finset.subset_insert e E')
    have he_notF := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self e E')
    have hE' : ∀ g ∈ E', #g = b ∧ ∀ C ∈ F.components, #(g ∩ C) ≤ 1 :=
      fun g hg ↦ hE g (Finset.mem_insert_of_mem hg)
    have he_b : #e = b := (hE e (Finset.mem_insert_self e E')).1
    let H' := unionHG F E' fun g hg ↦ (hE' g hg).1
    let H := unionHG F (insert e E') fun g hg ↦ (hE g hg).1
    let Hc' := F.contractHypergraph E' hE'; let Hc := F.contractHypergraph (insert e E') hE
    have hH_eq : H = ⟨insert e H'.edges, fun g hg ↦
        (Finset.mem_insert.mp hg).elim (fun h ↦ h ▸ he_b) (H'.edge_card g)⟩ := by
      ext g; simp [H, H', unionHG, Finset.union_insert]
    have he_notH' : e ∉ H'.edges := by simp [H', unionHG, he_notF, he_not]
    have hIH := ih hdisj' hE'; have hreach := vertReachable_union_iff_contract F E' hE'
    have hcard_ce : #(F.contractEdge e) = b := by
      rw [(F.card_contractEdge_eq_iff e).mpr (hE e (Finset.mem_insert_self e E')).2, he_b]
    have hH'_sub : H'.edges ⊆ H.edges := fun g hg ↦ (Finset.mem_union.mp hg).elim
      (Finset.mem_union_left _) (fun h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h))
    change H.IsLooseForest ↔
      Hc.IsLooseForest ∧ Set.InjOn F.contractEdge ((insert e E' : Finset _) : Set _)
    by_cases hce_mem : F.contractEdge e ∈ Hc'.edges
    · rcases mem_edges_contractHypergraph_iff.mp hce_mem with ⟨e', he'E', hceq⟩
      refine ⟨fun hH_for ↦ False.elim ?_, fun h ↦ False.elim (he_not ?_)⟩
      · have hinter := (isLooseForest_insert_iff (hH_for.subset hH'_sub) he_notH' he_b).mp
          (hH_eq ▸ hH_for)
        obtain ⟨C₁, hC₁, C₂, hC₂, hCne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < #(F.contractEdge e))
        obtain ⟨u₁, hu₁⟩ := mem_contractEdge_iff.mp hC₁
        obtain ⟨u₂, hu₂⟩ := mem_contractEdge_iff.mp hC₂
        have hu₁₂ := (hreach u₁ u₂).mpr ((compNode_eq (mem_inter.mp hu₁).2).symm ▸
          (compNode_eq (mem_inter.mp hu₂).2).symm ▸ Hypergraph.VertReachable.of_mem_edgeSet
            (coe_mem_toHypergraph_edgeSet.mpr hce_mem) hC₁ hC₂)
        have hu_eq := Finset.card_le_one.mp
          (hinter (H'.componentOf u₁) (H'.componentOf_mem_components u₁))
          u₁ (mem_inter.mpr ⟨(mem_inter.mp hu₁).1, H'.mem_componentOf_self u₁⟩)
          u₂ (mem_inter.mpr ⟨(mem_inter.mp hu₂).1, mem_componentOf_iff.mpr hu₁₂⟩)
        exact Finset.disjoint_left.mp
          (F.components_pairwiseDisjoint C₁.property C₂.property (Subtype.coe_ne_coe.mpr hCne))
          (mem_inter.mp hu₁).2 (hu_eq ▸ (mem_inter.mp hu₂).2)
      · exact h.2 (by simp) (by simp [he'E']) hceq.symm ▸ he'E'
    · have hinj_iff : Set.InjOn F.contractEdge ((insert e E' : Finset _) : Set (Finset V)) ↔
          Set.InjOn F.contractEdge (E' : Set (Finset V)) := by
        rw [Finset.coe_insert]
        refine ⟨fun h ↦ h.mono (Set.subset_insert _ _), fun h a ha b hb hab ↦ ?_⟩
        rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
          rcases Set.mem_insert_iff.mp hb with rfl | hb'
        · rfl
        · exact (hce_mem (mem_edges_contractHypergraph_iff.mpr ⟨b, hb', hab.symm⟩)).elim
        · exact (hce_mem (mem_edges_contractHypergraph_iff.mpr ⟨a, ha', hab⟩)).elim
        · exact h ha' hb' hab
      let HcIns : UniformHypergraph b F.components := ⟨insert (F.contractEdge e) Hc'.edges,
        fun f hf ↦ (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ hcard_ce) (Hc'.edge_card f)⟩
      have hHc_eq : Hc = HcIns := by ext f; simp [Hc, Hc', HcIns, contractHypergraph_def]
      have hinter_iff : (∀ D ∈ H'.components, #(e ∩ D) ≤ 1) ↔
          (∀ Dc ∈ Hc'.components, #(F.contractEdge e ∩ Dc) ≤ 1) := by
        refine ⟨fun h Dc hDc ↦ Finset.card_le_one.mpr fun C₁ hC₁ C₂ hC₂ ↦ ?_,
          fun h D hD ↦ Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
        · obtain ⟨u₁, hu₁⟩ := mem_contractEdge_iff.mp (mem_inter.mp hC₁).1
          obtain ⟨u₂, hu₂⟩ := mem_contractEdge_iff.mp (mem_inter.mp hC₂).1
          have hc_r := vertReachable_of_mem_comp hDc (mem_inter.mp hC₁).2 (mem_inter.mp hC₂).2
          have hc1 := compNode_eq (F := F) (C := C₁) (mem_inter.mp hu₁).2
          have hc2 := compNode_eq (F := F) (C := C₂) (mem_inter.mp hu₂).2
          rw [← hc1, ← hc2, Finset.card_le_one.mp
            (h (H'.componentOf u₁) (H'.componentOf_mem_components u₁))
            u₁ (mem_inter.mpr ⟨(mem_inter.mp hu₁).1, H'.mem_componentOf_self u₁⟩)
            u₂ (mem_inter.mpr ⟨(mem_inter.mp hu₂).1,
              mem_componentOf_iff.mpr ((hreach u₁ u₂).mpr (hc1.symm ▸ hc2.symm ▸ hc_r))⟩)]
        · have hu₁₂ := vertReachable_of_mem_comp hD (mem_inter.mp hu₁).2 (mem_inter.mp hu₂).2
          have hCeq : compNode F u₁ = compNode F u₂ := Finset.card_le_one.mp
            (h (Hc'.componentOf (compNode F u₁)) (Hc'.componentOf_mem_components _))
            (compNode F u₁) (mem_inter.mpr ⟨mem_contractEdge_iff.mpr
              ⟨u₁, mem_inter.mpr ⟨(mem_inter.mp hu₁).1, F.mem_componentOf_self u₁⟩⟩,
              Hc'.mem_componentOf_self _⟩)
            (compNode F u₂) (mem_inter.mpr ⟨mem_contractEdge_iff.mpr
              ⟨u₂, mem_inter.mpr ⟨(mem_inter.mp hu₂).1, F.mem_componentOf_self u₂⟩⟩,
              mem_componentOf_iff.mpr ((hreach u₁ u₂).mp hu₁₂)⟩)
          exact Finset.card_le_one.mp ((hE e (Finset.mem_insert_self e E')).2 _
              (compNode F u₁).property)
            u₁ (mem_inter.mpr ⟨(mem_inter.mp hu₁).1, F.mem_componentOf_self u₁⟩)
            u₂ (mem_inter.mpr ⟨(mem_inter.mp hu₂).1, hCeq ▸ F.mem_componentOf_self u₂⟩)
      refine ⟨fun hH_for ↦ ?_, fun ⟨hHc_for, hinj⟩ ↦ ?_⟩
      · have hH'_for := hH_for.subset hH'_sub
        exact ⟨hHc_eq ▸ (isLooseForest_insert_iff (hIH.mp hH'_for).1 hce_mem hcard_ce).mpr
          (hinter_iff.mp ((isLooseForest_insert_iff hH'_for he_notH' he_b).mp (hH_eq ▸ hH_for))),
          hinj_iff.mpr (hIH.mp hH'_for).2⟩
      · have hHcIns_for : HcIns.IsLooseForest := hHc_eq ▸ hHc_for
        have hHc'_for : Hc'.IsLooseForest := hHcIns_for.subset (Finset.subset_insert _ _)
        exact hH_eq ▸ (isLooseForest_insert_iff (hIH.mpr ⟨hHc'_for, hinj_iff.mp hinj⟩)
          he_notH' he_b).mpr (hinter_iff.mpr
            ((isLooseForest_insert_iff hHc'_for hce_mem hcard_ce).mp hHcIns_for))

/-- **Component contraction criterion for loose forest extensions.** -/
theorem isLooseForest_iff_contract [Fintype V] [DecidableEq V] (hb : 2 ≤ b)
    {F T : UniformHypergraph b V} (hF : F.IsLooseForest) (hFT : F.edges ⊆ T.edges)
    (hsimple : ∀ e ∈ T.edges \ F.edges, ∀ C ∈ F.components, #(e ∩ C) ≤ 1) :
    T.IsLooseForest ↔
      (F.contractHypergraph (T.edges \ F.edges)
        (fun e he ↦ ⟨T.edge_card e (Finset.mem_sdiff.mp he).1, hsimple e he⟩)).IsLooseForest ∧
      Set.InjOn F.contractEdge ((T.edges \ F.edges : Finset (Finset V)) : Set (Finset V)) := by
  conv_lhs => rw [show T = unionHG F (T.edges \ F.edges)
    (fun e he ↦ T.edge_card e (Finset.mem_sdiff.mp he).1) by
      ext e; simp [unionHG, Finset.union_sdiff_of_subset hFT]]
  exact isLooseForest_union_iff_contract hb hF (T.edges \ F.edges) Finset.disjoint_sdiff
    (fun e he ↦ ⟨T.edge_card e (Finset.mem_sdiff.mp he).1, hsimple e he⟩)

/-- **Component contraction criterion for loose hypertree extensions.** -/
theorem isLooseHypertree_iff_contract [Fintype V] [DecidableEq V] (hb : 2 ≤ b)
    {F T : UniformHypergraph b V} (hF : F.IsLooseForest) (hFT : F.edges ⊆ T.edges)
    (hsimple : ∀ e ∈ T.edges \ F.edges, ∀ C ∈ F.components, #(e ∩ C) ≤ 1) :
    T.IsLooseHypertree ↔
      (F.contractHypergraph (T.edges \ F.edges)
        (fun e he ↦ ⟨T.edge_card e (Finset.mem_sdiff.mp he).1, hsimple e he⟩)).IsLooseHypertree ∧
      Set.InjOn F.contractEdge ((T.edges \ F.edges : Finset (Finset V)) : Set (Finset V)) := by
  have hb1 : 1 ≤ b := by omega
  let hE : ∀ e ∈ T.edges \ F.edges, #e = b ∧ ∀ C ∈ F.components, #(e ∩ C) ≤ 1 :=
    fun e he ↦ ⟨T.edge_card e (Finset.mem_sdiff.mp he).1, hsimple e he⟩
  let Tc := F.contractHypergraph (T.edges \ F.edges) hE
  have hreach : ∀ u v : V, T.toHypergraph.VertReachable u v ↔
      Tc.toHypergraph.VertReachable (compNode F u) (compNode F v) := fun u v ↦ by
    conv_lhs => rw [show T = unionHG F (T.edges \ F.edges) fun e he ↦ (hE e he).1 by
      ext e; simp [unionHG, Finset.union_sdiff_of_subset hFT]]
    exact vertReachable_union_iff_contract F (T.edges \ F.edges) hE u v
  have hconn : T.toHypergraph.IsConnected ↔ Tc.toHypergraph.IsConnected := by
    rw [Hypergraph.isConnected_def, Hypergraph.isConnected_def]
    refine ⟨fun ⟨⟨v₀, _⟩, hr⟩ ↦ ⟨⟨compNode F v₀, mem_toH_V Tc _⟩, fun C₁ _ C₂ _ ↦ ?_⟩,
      fun ⟨⟨C₀, _⟩, hr⟩ ↦ let ⟨v₀, _⟩ := F.nonempty_of_mem_components C₀.property
        ⟨⟨v₀, mem_toH_V T v₀⟩, fun u _ v _ ↦
          (hreach u v).mpr (hr (mem_toH_V Tc _) (mem_toH_V Tc _))⟩⟩
    obtain ⟨u₁, hu₁⟩ := F.nonempty_of_mem_components C₁.property
    obtain ⟨u₂, hu₂⟩ := F.nonempty_of_mem_components C₂.property
    exact compNode_eq hu₁ ▸ compNode_eq hu₂ ▸
      (hreach u₁ u₂).mp (hr (mem_toH_V T u₁) (mem_toH_V T u₂))
  rw [isLooseHypertree_iff_isLooseForest_and_isConnected hb1 T,
    isLooseHypertree_iff_isLooseForest_and_isConnected hb1 Tc,
    isLooseForest_iff_contract hb hF hFT hsimple, hconn]; tauto

/-- Combined component contraction characterization of loose hypertree extensions `T` of `F`. -/
theorem isLooseHypertree_iff_exists_contract [Fintype V] [DecidableEq V] (hb : 2 ≤ b)
    {F T : UniformHypergraph b V} (hF : F.IsLooseForest) (hFT : F.edges ⊆ T.edges) :
    T.IsLooseHypertree ↔
      ∃ hsimple : ∀ e ∈ T.edges \ F.edges, ∀ C ∈ F.components, #(e ∩ C) ≤ 1,
        (F.contractHypergraph (T.edges \ F.edges)
          (fun e he ↦ ⟨T.edge_card e (Finset.mem_sdiff.mp he).1, hsimple e he⟩)).IsLooseHypertree ∧
        Set.InjOn F.contractEdge ((T.edges \ F.edges : Finset (Finset V)) : Set (Finset V)) :=
  ⟨fun hT ↦ let hsimple := fun _ he ↦ hT.isLooseForest.card_inter_component_le_one_of_subset hFT he
      ⟨hsimple, (isLooseHypertree_iff_contract hb hF hFT hsimple).mp hT⟩,
   fun ⟨hsimple, h⟩ ↦ (isLooseHypertree_iff_contract hb hF hFT hsimple).mpr h⟩

private noncomputable def liftContractEdge [Fintype V] [DecidableEq V]
    {F : UniformHypergraph b V} {Tc : UniformHypergraph b F.components}
    (φ : ∀ C : F.components, Tc.incEdges C → C.val) (f : Tc.edges) : Finset V :=
  f.val.attach.image (fun C ↦ (φ C.val ⟨f.val, mem_incEdges_iff.mpr ⟨f.property, C.property⟩⟩).val)

private lemma liftContractEdge_inter [Fintype V] [DecidableEq V]
    {F : UniformHypergraph b V} {Tc : UniformHypergraph b F.components}
    (φ : ∀ C : F.components, Tc.incEdges C → C.val) (f : Tc.edges) (C : F.components) :
    liftContractEdge φ f ∩ C.val =
      if hC : C ∈ f.val then {(φ C ⟨f.val, mem_incEdges_iff.mpr ⟨f.property, hC⟩⟩).val} else ∅ := by
  have huniq : ∀ (D : F.components) (hD : D ∈ f.val),
      (φ D ⟨f.val, mem_incEdges_iff.mpr ⟨f.property, hD⟩⟩).val ∈ C.val → D = C :=
          fun D _ hvC ↦ by_contra fun h ↦
    Finset.disjoint_left.mp
      (F.components_pairwiseDisjoint D.property C.property (Subtype.coe_ne_coe.mpr h))
          (φ D _).property hvC
  ext v; by_cases hC : C ∈ f.val
  · simp only [hC, ↓reduceDIte, Finset.mem_inter, Finset.mem_singleton, liftContractEdge,
      Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨⟨D, hD⟩, hEq⟩, hvC⟩ ↦ by subst hEq; obtain rfl := huniq D hD hvC; rfl,
      fun hEq ↦ hEq ▸ ⟨⟨⟨C, hC⟩, rfl⟩, (φ C _).property⟩⟩
  · simp only [hC, ↓reduceDIte, Finset.mem_inter, Finset.notMem_empty, iff_false, not_and,
      liftContractEdge, Finset.mem_image, Finset.mem_attach, true_and]
    rintro ⟨⟨D, hD⟩, rfl⟩ hvC; exact hC (huniq D hD hvC ▸ hD)

private lemma contractEdge_liftContractEdge [Fintype V] [DecidableEq V]
    {F : UniformHypergraph b V} {Tc : UniformHypergraph b F.components}
    (φ : ∀ C : F.components, Tc.incEdges C → C.val) (f : Tc.edges) :
    F.contractEdge (liftContractEdge φ f) = f.val := by
  ext C; rw [mem_contractEdge_iff, liftContractEdge_inter]; by_cases hC : C ∈ f.val <;> simp [hC]

private lemma card_liftContractEdge [Fintype V] [DecidableEq V]
    {F : UniformHypergraph b V} {Tc : UniformHypergraph b F.components}
    (φ : ∀ C : F.components, Tc.incEdges C → C.val) (f : Tc.edges) :
    #(liftContractEdge φ f) = b := by
  have hcard := (F.card_contractEdge_eq_iff (liftContractEdge φ f)).mpr fun C hC ↦ by
    rw [liftContractEdge_inter φ f ⟨C, hC⟩]; by_cases hCf : ⟨C, hC⟩ ∈ f.val <;> simp [hCf]
  rw [contractEdge_liftContractEdge] at hcard; exact hcard.symm.trans
      (Tc.edge_card f.val f.property)

private lemma liftContractEdge_notMem [Fintype V] [DecidableEq V] (hb : 2 ≤ b)
    {F : UniformHypergraph b V} {Tc : UniformHypergraph b F.components}
    (φ : ∀ C : F.components, Tc.incEdges C → C.val) (f : Tc.edges) :
    liftContractEdge φ f ∉ F.edges := fun hmem ↦ by
  obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ :=
      Finset.one_lt_card.mp (by rw [Tc.edge_card f.val f.property]; omega)
  have hreach := Hypergraph.VertReachable.of_mem_edgeSet (coe_mem_toHypergraph_edgeSet.mpr hmem)
    (Finset.mem_image.mpr ⟨⟨C₁, hC₁⟩, Finset.mem_attach _ _, rfl⟩ :
      (φ C₁ ⟨f.val, mem_incEdges_iff.mpr ⟨f.property, hC₁⟩⟩).val ∈ liftContractEdge φ f)
    (Finset.mem_image.mpr ⟨⟨C₂, hC₂⟩, Finset.mem_attach _ _, rfl⟩ :
      (φ C₂ ⟨f.val, mem_incEdges_iff.mpr ⟨f.property, hC₂⟩⟩).val ∈ liftContractEdge φ f)
  exact hne ((compNode_eq (φ C₁ _).property).symm.trans
    ((Subtype.ext (F.componentOf_eq_componentOf_iff.mpr hreach)).trans (compNode_eq
        (φ C₂ _).property)))

private noncomputable def chooseAttach [Fintype V] [DecidableEq V]
    {F T : UniformHypergraph b V} {Tc : UniformHypergraph b F.components}
    (hImg : (T.edges \ F.edges).image F.contractEdge = Tc.edges)
    (C : F.components) (f : Tc.incEdges C) : C.val :=
  have he_ex : ∃ e ∈ T.edges \ F.edges, F.contractEdge e = f.val :=
    Finset.mem_image.mp (hImg.symm ▸ (mem_incEdges_iff.mp f.property).1)
  have hv_ne : (Classical.choose he_ex ∩ C.val).Nonempty :=
    mem_contractEdge_iff.mp ((Classical.choose_spec he_ex).2.symm ▸
        (mem_incEdges_iff.mp f.property).2)
  ⟨Classical.choose hv_ne, (mem_inter.mp (Classical.choose_spec hv_ne)).2⟩

private lemma chooseAttach_mem_inter [Fintype V] [DecidableEq V]
    {F T : UniformHypergraph b V} {Tc : UniformHypergraph b F.components}
    (hImg : (T.edges \ F.edges).image F.contractEdge = Tc.edges)
    (hinj : Set.InjOn F.contractEdge ((T.edges \ F.edges : Finset (Finset V)) : Set _))
    {e₀ : Finset V} (he₀ : e₀ ∈ T.edges \ F.edges) {C : F.components}
    (hC : C ∈ F.contractEdge e₀) :
    (chooseAttach hImg C ⟨F.contractEdge e₀, mem_incEdges_iff.mpr
      ⟨hImg ▸ Finset.mem_image_of_mem _ he₀, hC⟩⟩).val ∈ e₀ ∩ C.val := by
  dsimp only [chooseAttach]; generalize_proofs h1 h2
  have heq : Classical.choose h1 = e₀ :=
    hinj (Classical.choose_spec h1).1 he₀ (Classical.choose_spec h1).2
  have hspec := Classical.choose_spec h2
  set w := Classical.choose h2
  rwa [← heq]

/-- **Explicit fiber bijection for forest completions.** For `2 ≤ b`, a loose forest `F`, and a
contracted loose hypertree `Tc` on `F.components`, loose hypertree extensions `T` of `F`
contracting to `Tc` correspond bijectively to independent attachment choices in each component. -/
noncomputable def contractFiberEquiv [Fintype V] [DecidableEq V] (hb : 2 ≤ b)
    {F : UniformHypergraph b V} (hF : F.IsLooseForest)
    {Tc : UniformHypergraph b F.components} (hTc : Tc.IsLooseHypertree) :
    {T : UniformHypergraph b V //
      F.edges ⊆ T.edges ∧ T.IsLooseHypertree ∧
        (T.edges \ F.edges).image F.contractEdge = Tc.edges} ≃
      ∀ C : F.components, Tc.incEdges C → C.val where
  toFun := fun ⟨_, _, _, hImg⟩ ↦ chooseAttach hImg
  invFun φ := by
    let E : Finset (Finset V) := Tc.edges.attach.image (liftContractEdge φ)
    have hdisj : Disjoint F.edges E := Finset.disjoint_right.mpr fun _ he ↦ by
      rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩; exact liftContractEdge_notMem hb φ f
    let T := unionHG F E fun _ he ↦ by
      rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩; exact card_liftContractEdge φ f
    have hTsdiff : T.edges \ F.edges = E := Finset.union_sdiff_cancel_left hdisj
    have hsimple : ∀ e ∈ T.edges \ F.edges, ∀ C ∈ F.components, #(e ∩ C) ≤ 1 := fun e he C hC ↦ by
      rw [hTsdiff] at he; rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩
      rw [liftContractEdge_inter φ f ⟨C, hC⟩]; by_cases hCf : ⟨C, hC⟩ ∈ f.val <;> simp [hCf]
    have hImg : (T.edges \ F.edges).image F.contractEdge = Tc.edges := by
      rw [hTsdiff]; ext f
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, E]
      exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, hce⟩ ↦ hce ▸ contractEdge_liftContractEdge φ ⟨g, hg⟩ ▸ hg,
        fun hf ↦ ⟨liftContractEdge φ ⟨f, hf⟩, ⟨f, hf, rfl⟩,
          contractEdge_liftContractEdge φ ⟨f, hf⟩⟩⟩
    have hinj : Set.InjOn F.contractEdge ((T.edges \ F.edges : Finset (Finset V)) : Set _) :=
      fun _ he₁ _ he₂ heq ↦ by
        rw [Finset.mem_coe, hTsdiff] at he₁ he₂
        rcases Finset.mem_image.mp he₁ with ⟨f₁, _, rfl⟩
        rcases Finset.mem_image.mp he₂ with ⟨f₂, _, rfl⟩
        rw [contractEdge_liftContractEdge, contractEdge_liftContractEdge] at heq
        exact congrArg (liftContractEdge φ) (Subtype.ext heq)
    exact ⟨T, Finset.subset_union_left,
      (isLooseHypertree_iff_contract hb hF Finset.subset_union_left hsimple).mpr
        ((show F.contractHypergraph (T.edges \ F.edges)
          (fun e he ↦ ⟨T.edge_card e (Finset.mem_sdiff.mp he).1, hsimple e he⟩) = Tc by
            ext f; rw [contractHypergraph_def, hImg]).symm ▸ ⟨hTc, hinj⟩), hImg⟩
  left_inv := by
    rintro ⟨T, hFT, hT, hImg⟩
    have hsimple : ∀ e ∈ T.edges \ F.edges, ∀ C ∈ F.components, #(e ∩ C) ≤ 1 :=
      fun _ he ↦ hT.isLooseForest.card_inter_component_le_one_of_subset hFT he
    have hinj := ((isLooseHypertree_iff_contract hb hF hFT hsimple).mp hT).2
    have hrec : ∀ e₀ (he₀ : e₀ ∈ T.edges \ F.edges),
        liftContractEdge (chooseAttach hImg)
          ⟨F.contractEdge e₀, hImg ▸ Finset.mem_image_of_mem _ he₀⟩ = e₀ := fun e₀ he₀ ↦ by
      ext v; simp only [liftContractEdge, Finset.mem_image, Finset.mem_attach, true_and]
      refine ⟨fun ⟨⟨C, hC⟩, hv⟩ ↦ hv ▸ (mem_inter.mp (chooseAttach_mem_inter hImg hinj he₀ hC)).1,
        fun hv ↦ let hCv : compNode F v ∈ F.contractEdge e₀ :=
          mem_contractEdge_iff.mpr ⟨v, mem_inter.mpr ⟨hv, F.mem_componentOf_self v⟩⟩
          ⟨⟨compNode F v, hCv⟩, Finset.card_le_one.mp (hsimple e₀ he₀ _ (compNode F v).property) _
            (chooseAttach_mem_inter hImg hinj he₀ hCv) v
            (mem_inter.mpr ⟨hv, F.mem_componentOf_self v⟩)⟩⟩
    apply Subtype.ext; ext e
    change e ∈ F.edges ∪ Tc.edges.attach.image (liftContractEdge (chooseAttach hImg)) ↔ e ∈ T.edges
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
    refine ⟨?_, fun heT ↦ if heF : e ∈ F.edges then Or.inl heF else
      Or.inr ⟨⟨F.contractEdge e,
        hImg ▸ Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨heT, heF⟩)⟩,
        hrec e (Finset.mem_sdiff.mpr ⟨heT, heF⟩)⟩⟩
    rintro (heF | ⟨⟨f, hf⟩, rfl⟩)
    · exact hFT heF
    · rcases Finset.mem_image.mp (hImg.symm ▸ hf) with ⟨e₀, he₀, rfl⟩
      rw [hrec e₀ he₀]; exact (Finset.mem_sdiff.mp he₀).1
  right_inv := by
    intro φ; funext C f; apply Subtype.ext; dsimp only [chooseAttach]; generalize_proofs _ h1 h2
    have he_spec := Classical.choose_spec h1
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp he_spec.1).1 with heF' | heE
    · exact ((Finset.mem_sdiff.mp he_spec.1).2 heF').elim
    · rcases Finset.mem_image.mp heE with ⟨g, _, hg_eq⟩
      obtain rfl : g = ⟨f.val, (mem_incEdges_iff.mp f.property).1⟩ := Subtype.ext (by
        rw [← contractEdge_liftContractEdge φ g, hg_eq, he_spec.2])
      have hmem : Classical.choose h2 ∈
          liftContractEdge φ ⟨f.val, (mem_incEdges_iff.mp f.property).1⟩ ∩ C.val :=
        hg_eq.symm ▸ Classical.choose_spec h2
      rw [liftContractEdge_inter φ _ C, dite_eq_left (mem_incEdges_iff.mp f.property).2] at hmem
      exact Finset.mem_singleton.mp hmem

/-- **Exact fiber cardinality for forest completions.** For `2 ≤ b`, a loose forest `F`, and a
contracted loose hypertree `Tc` on `F.components`, the number of loose hypertree extensions `T` of
`F` contracting to `Tc` equals `∏ C : F.components, (#C.1) ^ (Tc.degree C)`. -/
theorem natCard_contractFiber_eq_prod_pow_degree [Fintype V] [DecidableEq V] (hb : 2 ≤ b)
    {F : UniformHypergraph b V} (hF : F.IsLooseForest)
    {Tc : UniformHypergraph b F.components} (hTc : Tc.IsLooseHypertree) :
    Nat.card {T : UniformHypergraph b V //
        F.edges ⊆ T.edges ∧ T.IsLooseHypertree ∧
          (T.edges \ F.edges).image F.contractEdge = Tc.edges} =
      ∏ C : F.components, (#C.val) ^ (Tc.degree C) := by
  rw [Nat.card_congr (contractFiberEquiv hb hF hTc), Nat.card_eq_fintype_card, Fintype.card_pi]
  exact Finset.prod_congr rfl fun C _ ↦ by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, degree_def]

/-! ### 5. Non-Vacuity and Separation Witnesses -/

/-- `[Nontrivial]` positive and negative witnesses on `Fin 3` and `Fin 5` for `IsLooseForest`,
`IsLooseHypertree`, and `IsEdgeMatching`. -/
theorem exists_looseForest_looseHypertree_edgeMatching_witnesses :
    (∃ H : UniformHypergraph 3 (Fin 3), H.IsLooseHypertree ∧ H.IsEdgeMatching) ∧
    (∃ H : UniformHypergraph 3 (Fin 5), H.IsLooseHypertree ∧ ¬ H.IsEdgeMatching) ∧
    (∃ H : UniformHypergraph 3 (Fin 5), H.IsEdgeMatching ∧ H.IsLooseForest ∧ ¬ H.IsLooseHypertree) ∧
    (∃ H : UniformHypergraph 3 (Fin 5), ¬ H.IsLooseForest ∧ ¬ H.IsLooseHypertree) := by
  refine ⟨⟨loosePath 3 1, isLooseHypertree_loosePath (by omega) 1, isEdgeMatching_iff.mpr ?_⟩,
    ⟨loosePath 3 2, isLooseHypertree_loosePath (by omega) 2, fun hm ↦ ?_⟩, ?_, ?_⟩
  · intro _ h₁ _ h₂ hne; rcases mem_edges_loosePath_iff.mp h₁ with ⟨j₁, rfl⟩
    rcases mem_edges_loosePath_iff.mp h₂ with ⟨j₂, rfl⟩
    exact (hne (congrArg _ (Subsingleton.elim j₁ j₂))).elim
  · have hne : loosePathEdge 3 2 ⟨0, by decide⟩ ≠ loosePathEdge 3 2 ⟨1, by decide⟩ := fun h ↦ by
      have := loosePathEdge_injective (b := 3) (k := 2) (by omega) h; simp at this
    exact Finset.disjoint_left.mp
      (hm (mem_edges_loosePath_iff.mpr ⟨⟨0, by decide⟩, rfl⟩)
        (mem_edges_loosePath_iff.mpr ⟨⟨1, by decide⟩, rfl⟩) hne)
      (mem_loosePathEdge_iff.mpr (by decide) : (2 : Fin 5) ∈ loosePathEdge 3 2 ⟨0, by decide⟩)
      (mem_loosePathEdge_iff.mpr (by decide) : (2 : Fin 5) ∈ loosePathEdge 3 2 ⟨1, by decide⟩)
  · let H : UniformHypergraph 3 (Fin 5) :=
      ⟨{{0, 1, 2}}, fun _ he ↦ by rw [Finset.mem_singleton.mp he]; decide⟩
    have hm : H.IsEdgeMatching := isEdgeMatching_iff.mpr fun _ h₁ _ h₂ hne ↦
      (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim
    refine ⟨H, hm, hm.isLooseForest, fun hT ↦ ?_⟩
    have hcnt := hT.one_add_mul_card_edges (by omega)
    rw [show #H.edges = 1 from Finset.card_singleton _, Fintype.card_fin] at hcnt; omega
  · let e₁ : Finset (Fin 5) := {0, 1, 2}; let e₂ : Finset (Fin 5) := {0, 1, 3}
    let H : UniformHypergraph 3 (Fin 5) := ⟨{e₁, e₂}, fun _ he ↦
      (Finset.mem_insert.mp he).elim (fun h ↦ h ▸ by decide)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ by decide)⟩
    have hnot : ¬ H.IsLooseForest := fun hF ↦ by
      have hle := hF.card_inter_le_one (Finset.mem_insert_self e₁ {e₂})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)) (by decide)
      have h2 : #(e₁ ∩ e₂) = 2 := by decide
      omega
    exact ⟨H, hnot, fun hT ↦ hnot hT.isLooseForest⟩

end TauCeti.UniformHypergraph
