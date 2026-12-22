module

public import PaperLib.Combinatorics.Hypergraph.SpernerDuality

/-!
# Maximal-Clique Hypergraphs of Finite Simple Graphs

This module develops the maximal-clique hypergraph $\mathcal{H}_G$ of a finite simple graph
`G : SimpleGraph V` (`[Fintype V]`), associating to `G` the finite family of its nonempty
inclusion-maximal cliques `G.cliqueHyperedgesFinset` and the corresponding set-based hypergraph
`G.maxCliqueHypergraph : Hypergraph V`.

1. **Maximal cliques and `maxCliqueHypergraph`**: `SimpleGraph.cliqueHyperedgesFinset` collects all
   nonempty inclusion-maximal cliques of `G`, forms a Sperner antichain under inclusion
   (`SimpleGraph.isAntichain_cliqueHyperedgesFinset`), extends every nonempty clique
   (`SimpleGraph.exists_mem_cliqueHyperedgesFinset_of_isClique`), and embeds into `Hypergraph V`
   via `SimpleGraph.maxCliqueHypergraph` with nonempty hyperedges
   (`SimpleGraph.hasNonemptyEdges_cliqueHypergraph`).
2. **Isolated vertices and triangle-free specialization**: singleton hyperedges correspond to
   isolated vertices (`SimpleGraph.mem_cliqueHyperedgesFinset_singleton_iff_isIsolated`). In any
   isolate-free triangle-free graph (`G.CliqueFree 3`), the hyperedges of `G.cliqueHyperedgesFinset`
   are precisely the graph edges (`SimpleGraph.mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three`),
   hypergraph transversals coincide with graph vertex covers, independent families coincide with
   independent vertex sets, and clique degrees equal ordinary graph degrees.
3. **Graph operations**: preservation under graph isomorphisms
   (`SimpleGraph.cliqueHyperedgesFinset_map_equiv`), decomposition across disjoint graph sums
   (`SimpleGraph.cliqueHyperedgesFinset_sum`), exact layer decomposition in Cartesian box
   products of isolate-free graphs (`SimpleGraph.cliqueHyperedgesFinset_boxProd`), additive
   incident-clique counts (`SimpleGraph.card_filter_cliqueHyperedgesFinset_boxProd`), and
   monotonicity along triangle-free isolate-free subgraphs
   (`SimpleGraph.cliqueHyperedgesFinset_boxProd_subset_of_le`).
4. **Explicit examples**: explicit evaluations on `⊤ : SimpleGraph (Fin 3)`, `pathGraph 3`,
   `⊥ : SimpleGraph (Fin 2)`, `⊥ : SimpleGraph Empty`, `cycleGraph 3 □ pathGraph 2`, and the
   monotone box-product inclusion `cycleGraph 3 □ pathGraph 4 ≤ cycleGraph 3 □ cycleGraph 4`.

## Main declarations

- `SimpleGraph.cliqueHyperedgesFinset`, `SimpleGraph.cliqueHyperedgesFinset_def`,
  `SimpleGraph.mem_cliqueHyperedgesFinset_iff`,
  `SimpleGraph.mem_cliqueHyperedgesFinset_iff_of_nonempty`,
  `SimpleGraph.isAntichain_cliqueHyperedgesFinset`,
  `SimpleGraph.exists_mem_cliqueHyperedgesFinset_of_isClique`,
  `SimpleGraph.cliqueHyperedgesFinset_eq_empty_iff`,
  `SimpleGraph.transversalDual_transversalDual_cliqueHyperedgesFinset`
- `SimpleGraph.maxCliqueHypergraph`, `SimpleGraph.maxCliqueHypergraph_def`,
  `SimpleGraph.maxCliqueHypergraph_vertexSet`, `SimpleGraph.coe_mem_edgeSet_cliqueHypergraph_iff`,
  `SimpleGraph.hasNonemptyEdges_cliqueHypergraph`,
  `SimpleGraph.maxCliqueHypergraph_degree_eq_card_filter`
- `SimpleGraph.mem_cliqueHyperedgesFinset_singleton_iff_isIsolated`,
  `SimpleGraph.two_le_card_of_mem_cliqueHyperedgesFinset`,
  `SimpleGraph.mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three`,
  `SimpleGraph.isTransversal_cliqueHyperedgesFinset_iff_of_cliqueFree_three`,
  `SimpleGraph.forall_not_subset_cliqueHyperedgesFinset_iff_of_cliqueFree_three`,
  `SimpleGraph.isIndepFamily_cliqueHyperedgesFinset_iff_of_cliqueFree_three`,
  `SimpleGraph.card_filter_cliqueHyperedgesFinset_of_cliqueFree_three`,
  `SimpleGraph.maxCliqueHypergraph_degree_eq_degree_of_cliqueFree_three`
- `SimpleGraph.cliqueHyperedgesFinset_map_equiv`,
  `SimpleGraph.cliqueHyperedgesFinset_map_equiv_map`,
  `SimpleGraph.cliqueHyperedgesFinset_sum`, `SimpleGraph.cliqueHyperedgesFinset_boxProd`,
  `SimpleGraph.card_filter_cliqueHyperedgesFinset_boxProd`,
  `SimpleGraph.cliqueHyperedgesFinset_subset_of_le_of_cliqueFree_three`,
  `SimpleGraph.cliqueHyperedgesFinset_boxProd_subset_of_le`
- `SimpleGraph.cliqueHyperedgesFinset_top_fin_three`,
  `SimpleGraph.cliqueHyperedgesFinset_pathGraph_three`,
  `SimpleGraph.cliqueHyperedgesFinset_bot_fin_two`,
  `SimpleGraph.cliqueHyperedgesFinset_bot_empty`,
  `SimpleGraph.cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_two`,
  `SimpleGraph.card_filter_cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_two`,
  `SimpleGraph.cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_four_subset`

## References

* Csilla Bujtás, Pakanun Dokyeesun, Sandi Klav zar, *Thresholds for the monochromatic clique
  transversal game*, arXiv:2207.03203 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Maximal Cliques and the Clique Hypergraph -/

section MaximalCliqueHypergraph

variable {V : Type*}

private lemma maximal_isClique_iff_notMem_exists_not_adj {G : SimpleGraph V} {C : Set V} :
    Maximal G.IsClique C ↔ G.IsClique C ∧ ∀ x ∉ C, ∃ y ∈ C, ¬ G.Adj x y := by
  refine ⟨fun ⟨hCl, hMax⟩ ↦ ⟨hCl, fun x hx ↦ ?_⟩,
    fun ⟨hCl, hExt⟩ ↦ ⟨hCl, fun T hT hCT x hxT ↦ ?_⟩⟩
  · by_contra! hall
    exact hx (hMax (isClique_insert.mpr ⟨hCl, fun y hy _ ↦ hall y hy⟩)
      (Set.subset_insert x C) (Set.mem_insert x C))
  · by_contra hxC
    obtain ⟨y, hyC, hnadj⟩ := hExt x hxC
    exact hnadj (hT hxT (hCT hyC) fun h ↦ hxC (h ▸ hyC))

variable [Fintype V]

/-- The finset of all nonempty inclusion-maximal cliques of a finite simple graph `G`. -/
noncomputable def cliqueHyperedgesFinset (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun s : Finset V ↦ s.Nonempty ∧ Maximal G.IsClique (s : Set V)

/-- Unfolding identity for `SimpleGraph.cliqueHyperedgesFinset` with any decidability instance. -/
lemma cliqueHyperedgesFinset_def (G : SimpleGraph V)
    [DecidablePred fun s : Finset V ↦ s.Nonempty ∧ Maximal G.IsClique (s : Set V)] :
    G.cliqueHyperedgesFinset =
      Finset.univ.filter fun s : Finset V ↦ s.Nonempty ∧ Maximal G.IsClique (s : Set V) := by
  rw [cliqueHyperedgesFinset]
  ext s
  simp

/-- Membership characterization for `SimpleGraph.cliqueHyperedgesFinset`. -/
@[simp, grind =]
theorem mem_cliqueHyperedgesFinset_iff {G : SimpleGraph V} {s : Finset V} :
    s ∈ G.cliqueHyperedgesFinset ↔ s.Nonempty ∧ Maximal G.IsClique (s : Set V) := by
  classical simp [cliqueHyperedgesFinset_def]

/-- When `V` is nonempty, every inclusion-maximal clique is automatically nonempty, so membership
in `G.cliqueHyperedgesFinset` reduces to `Maximal G.IsClique (s : Set V)`. -/
theorem mem_cliqueHyperedgesFinset_iff_of_nonempty [Nonempty V] {G : SimpleGraph V}
    {s : Finset V} : s ∈ G.cliqueHyperedgesFinset ↔ Maximal G.IsClique (s : Set V) := by
  rw [mem_cliqueHyperedgesFinset_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨v⟩ := ‹Nonempty V›
  have hsub : ({v} : Set V) ⊆ (s : Set V) :=
    h.2 (isClique_singleton v) (by simp [hemp])
  have hv : v ∈ (s : Set V) := hsub (Set.mem_singleton v)
  simp [hemp] at hv

/-- Every member of `G.cliqueHyperedgesFinset` is nonempty. -/
theorem nonempty_of_mem_cliqueHyperedgesFinset {G : SimpleGraph V} {s : Finset V}
    (hs : s ∈ G.cliqueHyperedgesFinset) : s.Nonempty :=
  (mem_cliqueHyperedgesFinset_iff.mp hs).1

/-- Every member of `G.cliqueHyperedgesFinset` is an inclusion-maximal clique of `G`. -/
theorem maximal_isClique_of_mem_cliqueHyperedgesFinset {G : SimpleGraph V} {s : Finset V}
    (hs : s ∈ G.cliqueHyperedgesFinset) : Maximal G.IsClique (s : Set V) :=
  (mem_cliqueHyperedgesFinset_iff.mp hs).2

/-- Every member of `G.cliqueHyperedgesFinset` is a clique of `G`. -/
theorem isClique_of_mem_cliqueHyperedgesFinset {G : SimpleGraph V} {s : Finset V}
    (hs : s ∈ G.cliqueHyperedgesFinset) : G.IsClique (s : Set V) :=
  (maximal_isClique_of_mem_cliqueHyperedgesFinset hs).prop

/-- The maximal-clique family `G.cliqueHyperedgesFinset` is a Sperner antichain under inclusion. -/
theorem isAntichain_cliqueHyperedgesFinset (G : SimpleGraph V) :
    IsAntichain (· ⊆ ·) (G.cliqueHyperedgesFinset : Set (Finset V)) := by
  intro s hs t ht hne hsub
  rw [Finset.mem_coe, mem_cliqueHyperedgesFinset_iff] at hs ht
  have hts : (t : Set V) ⊆ (s : Set V) :=
    hs.2.2 ht.2.prop (Finset.coe_subset.mpr hsub)
  exact hne (Finset.Subset.antisymm hsub (Finset.coe_subset.mp hts))

/-- Every nonempty clique `s : Finset V` of a finite graph `G` extends to a member
`t ∈ G.cliqueHyperedgesFinset`. -/
theorem exists_mem_cliqueHyperedgesFinset_of_isClique {G : SimpleGraph V} {s : Finset V}
    (hne : s.Nonempty) (hs : G.IsClique (s : Set V)) :
    ∃ t ∈ G.cliqueHyperedgesFinset, s ⊆ t := by
  classical
  obtain ⟨t, htmem, htmax⟩ :=
    (Finset.univ.filter fun t : Finset V ↦ s ⊆ t ∧ G.IsClique (t : Set V)).exists_max_image
      Finset.card ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hs⟩⟩
  obtain ⟨-, hst, htcl⟩ := Finset.mem_filter.mp htmem
  refine ⟨t, mem_cliqueHyperedgesFinset_iff.mpr ⟨hne.mono hst, htcl, fun T hTcl htT ↦ ?_⟩, hst⟩
  let Tf : Finset V := (Set.toFinite T).toFinset
  have hTf_coe : (Tf : Set V) = T := Set.Finite.coe_toFinset _
  have htTf : t ⊆ Tf := Finset.coe_subset.mp (hTf_coe.symm ▸ htT)
  have hTf_mem : Tf ∈ Finset.univ.filter fun u : Finset V ↦ s ⊆ u ∧ G.IsClique (u : Set V) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst.trans htTf, hTf_coe.symm ▸ hTcl⟩
  have hEq : t = Tf := Finset.eq_of_subset_of_card_le htTf (htmax Tf hTf_mem)
  rw [← hTf_coe, ← hEq]

/-- Every vertex of a finite simple graph belongs to at least one clique hyperedge. -/
theorem exists_mem_cliqueHyperedgesFinset_mem (G : SimpleGraph V) (v : V) :
    ∃ c ∈ G.cliqueHyperedgesFinset, v ∈ c := by
  obtain ⟨c, hc, hsub⟩ := G.exists_mem_cliqueHyperedgesFinset_of_isClique
    (Finset.singleton_nonempty v) (by simp)
  exact ⟨c, hc, Finset.singleton_subset_iff.mp hsub⟩

/-- `G.cliqueHyperedgesFinset` is empty if and only if the vertex type `V` is empty. -/
@[simp]
theorem cliqueHyperedgesFinset_eq_empty_iff (G : SimpleGraph V) :
    G.cliqueHyperedgesFinset = ∅ ↔ IsEmpty V := by
  constructor
  · intro hemp
    refine ⟨fun v ↦ ?_⟩
    obtain ⟨c, hc, _⟩ := G.exists_mem_cliqueHyperedgesFinset_mem v
    simp [hemp] at hc
  · intro hEmpty
    ext s
    simp only [Finset.notMem_empty, iff_false]
    intro hs
    obtain ⟨v, _⟩ := nonempty_of_mem_cliqueHyperedgesFinset hs
    exact hEmpty.false v

/-- By the Sperner involution theorem, `G.cliqueHyperedgesFinset` equals its double transversal
dual. -/
theorem transversalDual_transversalDual_cliqueHyperedgesFinset [DecidableEq V]
    (G : SimpleGraph V) :
    G.cliqueHyperedgesFinset.transversalDual.transversalDual = G.cliqueHyperedgesFinset :=
  Finset.transversalDual_transversalDual_of_isAntichain (isAntichain_cliqueHyperedgesFinset G)

/-- The **maximal-clique hypergraph** $\mathcal{H}_G$ of a finite simple graph `G`, having vertex
set `Set.univ` and hyperedges consisting of all nonempty inclusion-maximal cliques of `G`. -/
@[expose]
noncomputable def maxCliqueHypergraph (G : SimpleGraph V) : Hypergraph V :=
  G.cliqueHyperedgesFinset.toSimpleHypergraph

/-- Definitional unfolding of `SimpleGraph.maxCliqueHypergraph`. -/
lemma maxCliqueHypergraph_def (G : SimpleGraph V) :
    G.maxCliqueHypergraph = G.cliqueHyperedgesFinset.toSimpleHypergraph := rfl

/-- The vertex set of `G.maxCliqueHypergraph` is `Set.univ`. -/
@[simp]
theorem maxCliqueHypergraph_vertexSet (G : SimpleGraph V) :
    G.maxCliqueHypergraph.vertexSet = Set.univ := rfl

/-- A coerced finset `(e : Set V)` is a hyperedge of `G.maxCliqueHypergraph` if and only if
`e ∈ G.cliqueHyperedgesFinset`. -/
@[simp, grind =]
theorem coe_mem_edgeSet_cliqueHypergraph_iff {G : SimpleGraph V} {e : Finset V} :
    (e : Set V) ∈ G.maxCliqueHypergraph.edgeSet ↔ e ∈ G.cliqueHyperedgesFinset := by
  rw [maxCliqueHypergraph_def, Finset.coe_mem_edgeSet_toSimpleHypergraph_iff]

/-- Every hyperedge of `G.maxCliqueHypergraph` is nonempty. -/
theorem hasNonemptyEdges_cliqueHypergraph (G : SimpleGraph V) :
    G.maxCliqueHypergraph.HasNonemptyEdges := by
  rintro _ ⟨e, he, rfl⟩
  exact nonempty_of_mem_cliqueHyperedgesFinset he

/-- The hypergraph degree of `v` in `G.maxCliqueHypergraph` equals the number of maximal cliques
containing `v`. -/
theorem maxCliqueHypergraph_degree_eq_card_filter [DecidableEq V] (G : SimpleGraph V) (v : V) :
    G.maxCliqueHypergraph.degree v = (G.cliqueHyperedgesFinset.filter (v ∈ ·)).card := by
  have heq : G.maxCliqueHypergraph.incEdges v =
      (fun f : Finset V ↦ (f : Set V)) ''
        ((G.cliqueHyperedgesFinset.filter (v ∈ ·) : Finset (Finset V)) : Set (Finset V)) := by
    ext e
    simp only [Hypergraph.mem_incEdges_iff, maxCliqueHypergraph_def,
      Finset.toSimpleHypergraph_edgeSet,
      Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨f, hf, rfl⟩, hv⟩
      exact ⟨f, ⟨hf, Finset.mem_coe.mp hv⟩, rfl⟩
    · rintro ⟨f, ⟨hf, hv⟩, rfl⟩
      exact ⟨⟨f, hf, rfl⟩, Finset.mem_coe.mpr hv⟩
  rw [Hypergraph.degree_def, heq, Set.ncard_image_of_injective _ Finset.coe_injective,
    Set.ncard_coe_finset]

end MaximalCliqueHypergraph

/-! ### 2. Isolated Vertices and Triangle-Free Specialization -/

section TriangleFree

private lemma card_le_two_of_isClique_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (htf : G.CliqueFree 3) {s : Finset V} (hs : G.IsClique (s : Set V)) : s.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  exact htf t ⟨hs.subset (Finset.coe_subset.mpr hts), htc⟩

variable {V : Type*} [Fintype V]

/-- A singleton `{v}` is a maximal clique in `G.cliqueHyperedgesFinset` if and only if `v` is an
isolated vertex of `G`. -/
theorem mem_cliqueHyperedgesFinset_singleton_iff_isIsolated {G : SimpleGraph V} {v : V} :
    ({v} : Finset V) ∈ G.cliqueHyperedgesFinset ↔ G.IsIsolated v := by
  rw [mem_cliqueHyperedgesFinset_iff]
  constructor
  · rintro ⟨_, hmax⟩ w hadj
    have hcl : G.IsClique ({v, w} : Set V) := isClique_pair.mpr fun _ ↦ hadj
    have hsub : ({v, w} : Set V) ⊆ (({v} : Finset V) : Set V) :=
      hmax.2 hcl (by simp)
    have hw : w ∈ ({v} : Finset V) := by
      exact Finset.mem_coe.mp (hsub (Set.mem_insert_of_mem v (Set.mem_singleton w)))
    exact hadj.ne (Finset.mem_singleton.mp hw).symm
  · intro hiso
    refine ⟨Finset.singleton_nonempty v, ?_, fun T hT hsub w hw ↦ ?_⟩
    · simp
    · simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      have hvT : v ∈ T := hsub (by simp)
      exact hiso w (hT hvT hw (Ne.symm hne))

/-- If `G` has no isolated vertices, then every clique hyperedge has cardinality at least `2`. -/
theorem two_le_card_of_mem_cliqueHyperedgesFinset {G : SimpleGraph V}
    (hiso : ∀ v : V, ¬ G.IsIsolated v) {e : Finset V} (he : e ∈ G.cliqueHyperedgesFinset) :
    2 ≤ e.card := by
  have hne : e.Nonempty := nonempty_of_mem_cliqueHyperedgesFinset he
  by_contra! hlt
  have hcard1 : e.card = 1 := by
    have hpos : 1 ≤ e.card := hne.card_pos
    omega
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard1
  exact hiso v (mem_cliqueHyperedgesFinset_singleton_iff_isIsolated.mp he)

/-- In a triangle-free finite graph with no isolated vertices, the maximal cliques are precisely
the unordered pairs `{u, v}` of adjacent vertices. -/
theorem mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three [DecidableEq V] {G : SimpleGraph V}
    (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) {e : Finset V} :
    e ∈ G.cliqueHyperedgesFinset ↔ ∃ u v : V, u ≠ v ∧ G.Adj u v ∧ e = {u, v} := by
  constructor
  · intro he
    have hge : 2 ≤ e.card := two_le_card_of_mem_cliqueHyperedgesFinset hiso he
    have hcl : G.IsClique (e : Set V) := isClique_of_mem_cliqueHyperedgesFinset he
    have hle : e.card ≤ 2 := card_le_two_of_isClique_of_cliqueFree_three htf hcl
    have hcard : e.card = 2 := by omega
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
    have hadj : G.Adj u v := hcl (by simp) (by simp) huv
    exact ⟨u, v, huv, hadj, rfl⟩
  · rintro ⟨u, v, huv, hadj, rfl⟩
    have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
      simp [hadj]
    obtain ⟨t, ht, hsub⟩ :=
      exists_mem_cliqueHyperedgesFinset_of_isClique ⟨u, by simp⟩ hcl
    have htle : t.card ≤ 2 :=
      card_le_two_of_isClique_of_cliqueFree_three htf (isClique_of_mem_cliqueHyperedgesFinset ht)
    have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    have hEq : ({u, v} : Finset V) = t :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    exact hEq ▸ ht

/-- In a triangle-free finite graph with no isolated vertices, transversals of
`G.cliqueHyperedgesFinset` coincide with vertex covers of `G`. -/
theorem isTransversal_cliqueHyperedgesFinset_iff_of_cliqueFree_three [DecidableEq V]
    {G : SimpleGraph V} (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v)
    {T : Finset V} :
    G.cliqueHyperedgesFinset.IsTransversal T ↔ ∀ ⦃u v : V⦄, G.Adj u v → u ∈ T ∨ v ∈ T := by
  rw [Finset.isTransversal_iff]
  constructor
  · intro hT u v huv
    have he : ({u, v} : Finset V) ∈ G.cliqueHyperedgesFinset :=
      (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mpr
        ⟨u, v, huv.ne, huv, rfl⟩
    obtain ⟨w, hw⟩ := hT {u, v} he
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw.2 with rfl | rfl
    · exact Or.inl hw.1
    · exact Or.inr hw.1
  · intro hvc e he
    obtain ⟨u, v, _, huv, rfl⟩ :=
      (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mp he
    rcases hvc huv with hu | hv
    · exact ⟨u, Finset.mem_inter.mpr ⟨hu, by simp⟩⟩
    · exact ⟨v, Finset.mem_inter.mpr ⟨hv, by simp⟩⟩

/-- In a triangle-free finite graph with no isolated vertices, a vertex subset `B` avoids
containing any maximal clique if and only if `B` is an independent set of `G`. -/
theorem forall_not_subset_cliqueHyperedgesFinset_iff_of_cliqueFree_three {G : SimpleGraph V}
    (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) {B : Finset V} :
    (∀ e ∈ G.cliqueHyperedgesFinset, ¬ e ⊆ B) ↔ G.IsIndepSet (B : Set V) := by
  classical
  constructor
  · intro hB u hu v hv hne huv
    have he : ({u, v} : Finset V) ∈ G.cliqueHyperedgesFinset :=
      (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mpr ⟨u, v, hne, huv, rfl⟩
    refine hB {u, v} he ?_
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_coe.mp hu
    · exact Finset.mem_coe.mp hv
  · intro hB e he hsub
    obtain ⟨u, v, huv, hadj, rfl⟩ :=
      (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mp he
    exact hB (Finset.mem_coe.mpr (hsub (by simp)))
      (Finset.mem_coe.mpr (hsub (by simp))) huv hadj

/-- `Finset.IsIndepFamily` formulation of
`SimpleGraph.forall_not_subset_cliqueHyperedgesFinset_iff_of_cliqueFree_three`. -/
theorem isIndepFamily_cliqueHyperedgesFinset_iff_of_cliqueFree_three {G : SimpleGraph V}
    (htf : G.CliqueFree 3) (hiso : ∀ v : V, ¬ G.IsIsolated v) {B : Finset V} :
    G.cliqueHyperedgesFinset.IsIndepFamily B ↔ G.IsIndepSet (B : Set V) :=
  (Finset.isIndepFamily_iff).trans
    (forall_not_subset_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso)

/-- In a triangle-free finite graph with no isolated vertices, the number of maximal cliques
containing a vertex `v` equals `G.degree v`. -/
theorem card_filter_cliqueHyperedgesFinset_of_cliqueFree_three [DecidableEq V]
    {G : SimpleGraph V} {v : V} [Fintype (G.neighborSet v)] (htf : G.CliqueFree 3)
    (hiso : ∀ w : V, ¬ G.IsIsolated w) :
    (G.cliqueHyperedgesFinset.filter (v ∈ ·)).card = G.degree v := by
  have himg : G.cliqueHyperedgesFinset.filter (v ∈ ·) =
      (G.neighborFinset v).image (fun w ↦ ({v, w} : Finset V)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, mem_neighborFinset]
    constructor
    · rintro ⟨he, hv⟩
      obtain ⟨x, y, hxy, hadj, rfl⟩ :=
        (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mp he
      rw [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨y, hadj, rfl⟩
      · exact ⟨x, hadj.symm, Finset.pair_comm v x⟩
    · rintro ⟨w, hadj, rfl⟩
      exact ⟨(mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso).mpr
        ⟨v, w, hadj.ne, hadj, rfl⟩, by simp⟩
  rw [himg, Finset.card_image_of_injOn, card_neighborFinset_eq_degree]
  intro w₁ hw₁ w₂ hw₂ hEq
  dsimp only at hEq
  have h1 : G.Adj v w₁ := (mem_neighborFinset G v w₁).mp hw₁
  have hw₁_mem : w₁ ∈ ({v, w₂} : Finset V) := by
    rw [← hEq]
    simp
  rw [Finset.mem_insert, Finset.mem_singleton] at hw₁_mem
  exact hw₁_mem.resolve_left h1.ne'

/-- In a triangle-free finite graph with no isolated vertices, the hypergraph degree of `v` in
`G.maxCliqueHypergraph` equals `G.degree v`. -/
theorem maxCliqueHypergraph_degree_eq_degree_of_cliqueFree_three {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] (htf : G.CliqueFree 3) (hiso : ∀ w : V, ¬ G.IsIsolated w) :
    G.maxCliqueHypergraph.degree v = G.degree v := by
  classical
  rw [maxCliqueHypergraph_degree_eq_card_filter,
    card_filter_cliqueHyperedgesFinset_of_cliqueFree_three htf hiso]

end TriangleFree

/-! ### 3. Graph Operations: Isomorphisms, Disjoint Sums, and Box Products -/

section Operations

variable {V W : Type*}

private lemma iso_maximal_isClique_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {C : Set V} : Maximal H.IsClique (e '' C) ↔ Maximal G.IsClique C := by
  have hcl {S : Set V} : H.IsClique (e '' S) ↔ G.IsClique S :=
    ⟨fun h _ ha _ hb hne ↦ e.map_adj_iff.mp (h ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩ (e.injective.ne hne)),
      fun h ↦ by
        rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hne
        exact e.map_adj_iff.mpr (h ha hb (e.injective.ne_iff.mp hne))⟩
  refine ⟨fun ⟨hC, hM⟩ ↦ ⟨hcl.mp hC, fun T hT hCT x hx ↦
      e.injective.mem_set_image.mp (hM (hcl.mpr hT) (Set.image_mono hCT) ⟨x, hx, rfl⟩)⟩,
    fun ⟨hC, hM⟩ ↦ ⟨hcl.mpr hC, fun T hT hCT y hy ↦ ?_⟩⟩
  have hPre : G.IsClique (e.symm '' T) := by
    rintro _ ⟨_, ha, rfl⟩ _ ⟨_, hb, rfl⟩ hne
    exact e.symm.map_adj_iff.mpr (hT ha hb (e.symm.injective.ne_iff.mp hne))
  exact ⟨e.symm y, hM hPre (fun x hx ↦ ⟨e x, hCT ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩)
    ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- Mapping `G.cliqueHyperedgesFinset` along a graph isomorphism `e : G ≃g H` (via `Finset.map`)
yields `H.cliqueHyperedgesFinset`. -/
theorem cliqueHyperedgesFinset_map_equiv_map [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.cliqueHyperedgesFinset.map ⟨Finset.map e.toEquiv.toEmbedding, Finset.map_injective _⟩ =
      H.cliqueHyperedgesFinset := by
  ext D
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_cliqueHyperedgesFinset_iff]
  constructor
  · rintro ⟨C, ⟨hCne, hCmax⟩, rfl⟩
    refine ⟨hCne.map, ?_⟩
    rw [Finset.coe_map]
    exact (iso_maximal_isClique_image_iff e).mpr hCmax
  · rintro ⟨hDne, hDmax⟩
    refine ⟨D.map e.symm.toEquiv.toEmbedding, ⟨hDne.map, ?_⟩, ?_⟩
    · rw [Finset.coe_map]
      exact (iso_maximal_isClique_image_iff e.symm).mpr hDmax
    · ext w
      simp only [Finset.mem_map_equiv]
      change e (e.symm w) ∈ D ↔ w ∈ D
      rw [e.apply_symm_apply]

/-- Mapping `G.cliqueHyperedgesFinset` along a graph isomorphism `e : G ≃g H` (via `Finset.image`)
yields `H.cliqueHyperedgesFinset`. -/
theorem cliqueHyperedgesFinset_map_equiv [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.cliqueHyperedgesFinset =
      G.cliqueHyperedgesFinset.image (Finset.map e.toEquiv.toEmbedding) := by
  rw [← cliqueHyperedgesFinset_map_equiv_map e]
  ext D
  simp

/-- The maximal-clique family of a disjoint sum `G ⊕g H` decomposes as the union of the images of
`G.cliqueHyperedgesFinset` and `H.cliqueHyperedgesFinset` under `Sum.inl` and `Sum.inr`. -/
theorem cliqueHyperedgesFinset_sum [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).cliqueHyperedgesFinset =
      (G.cliqueHyperedgesFinset.image (Finset.map Function.Embedding.inl)) ∪
        (H.cliqueHyperedgesFinset.image (Finset.map Function.Embedding.inr)) := by
  ext K
  simp only [mem_cliqueHyperedgesFinset_iff, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, hKmax⟩
    rcases x₀ with v₀ | w₀
    · let c : Finset V := Finset.univ.filter fun a ↦ Sum.inl a ∈ K
      have hcMem : ∀ a : V, a ∈ c ↔ Sum.inl a ∈ K := fun a ↦ by simp [c]
      have hK_no_inr : ∀ b : W, Sum.inr b ∉ K := fun b hb ↦ by
        have hadj : (G ⊕g H).Adj (.inl v₀) (.inr b) := hKmax.prop hx₀ hb (by simp)
        simp at hadj
      refine Or.inl ⟨c, ⟨⟨v₀, (hcMem v₀).mpr hx₀⟩, ?_, fun T hT hsub v hvT ↦ ?_⟩, ?_⟩
      · intro a ha b hb hab
        exact sum_adj_inl.mp (hKmax.prop ((hcMem a).mp ha) ((hcMem b).mp hb)
          (Sum.inl_injective.ne hab))
      · have hTin : (G ⊕g H).IsClique (Sum.inl '' T) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact sum_adj_inl.mpr (hT ha hb (Sum.inl_injective.ne_iff.mp hab))
        have hKsub : (K : Set (V ⊕ W)) ⊆ Sum.inl '' T := by
          intro y hy
          rcases y with a | b
          · exact ⟨a, hsub ((hcMem a).mpr hy), rfl⟩
          · exact absurd hy (hK_no_inr b)
        exact (hcMem v).mpr (hKmax.2 hTin hKsub ⟨v, hvT, rfl⟩)
      · ext y
        rw [Finset.mem_map]
        rcases y with a | b
        · exact ⟨fun ⟨a', ha', hEq⟩ ↦ (Sum.inl_injective hEq) ▸ (hcMem a').mp ha',
            fun ha ↦ ⟨a, (hcMem a).mpr ha, rfl⟩⟩
        · refine ⟨fun ⟨_, _, hEq⟩ ↦ ?_, fun hb ↦ absurd hb (hK_no_inr b)⟩
          simp at hEq
    · let d : Finset W := Finset.univ.filter fun b ↦ Sum.inr b ∈ K
      have hdMem : ∀ b : W, b ∈ d ↔ Sum.inr b ∈ K := fun b ↦ by simp [d]
      have hK_no_inl : ∀ a : V, Sum.inl a ∉ K := fun a ha ↦ by
        have hadj : (G ⊕g H).Adj (.inr w₀) (.inl a) := hKmax.prop hx₀ ha (by simp)
        simp at hadj
      refine Or.inr ⟨d, ⟨⟨w₀, (hdMem w₀).mpr hx₀⟩, ?_, fun T hT hsub w hwT ↦ ?_⟩, ?_⟩
      · intro a ha b hb hab
        exact sum_adj_inr.mp (hKmax.prop ((hdMem a).mp ha) ((hdMem b).mp hb)
          (Sum.inr_injective.ne hab))
      · have hTin : (G ⊕g H).IsClique (Sum.inr '' T) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact sum_adj_inr.mpr (hT ha hb (Sum.inr_injective.ne_iff.mp hab))
        have hKsub : (K : Set (V ⊕ W)) ⊆ Sum.inr '' T := by
          intro y hy
          rcases y with a | b
          · exact absurd hy (hK_no_inl a)
          · exact ⟨b, hsub ((hdMem b).mpr hy), rfl⟩
        exact (hdMem w).mpr (hKmax.2 hTin hKsub ⟨w, hwT, rfl⟩)
      · ext y
        rw [Finset.mem_map]
        rcases y with a | b
        · refine ⟨fun ⟨_, _, hEq⟩ ↦ ?_, fun ha ↦ absurd ha (hK_no_inl a)⟩
          simp at hEq
        · exact ⟨fun ⟨b', hb', hEq⟩ ↦ (Sum.inr_injective hEq) ▸ (hdMem b').mp hb',
            fun hb ↦ ⟨b, (hdMem b).mpr hb, rfl⟩⟩
  · rintro (⟨c, ⟨⟨v₀, hv₀⟩, hcmax⟩, rfl⟩ | ⟨d, ⟨⟨w₀, hw₀⟩, hdmax⟩, rfl⟩)
    · refine ⟨⟨.inl v₀, Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩⟩, ?_, fun T hT hsub y hyT ↦ ?_⟩
      · rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact sum_adj_inl.mpr (hcmax.prop ha hb (Sum.inl_injective.ne_iff.mp hab))
      · have hv₀T : Sum.inl v₀ ∈ T :=
          hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v₀, hv₀, rfl⟩))
        rcases y with a | b
        · have haT : a ∈ Sum.inl ⁻¹' T := hyT
          have hPreCl : G.IsClique (Sum.inl ⁻¹' T) := fun u hu v hv huv ↦
            sum_adj_inl.mp (hT hu hv (Sum.inl_injective.ne huv))
          have hCsub : (c : Set V) ⊆ Sum.inl ⁻¹' T := fun u hu ↦
            hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, hcmax.2 hPreCl hCsub haT, rfl⟩)
        · have hadj : (G ⊕g H).Adj (.inl v₀) (.inr b) := hT hv₀T hyT (by simp)
          simp at hadj
    · refine ⟨⟨.inr w₀, Finset.mem_map.mpr ⟨w₀, hw₀, rfl⟩⟩, ?_, fun T hT hsub y hyT ↦ ?_⟩
      · rw [Finset.coe_map]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact sum_adj_inr.mpr (hdmax.prop ha hb (Sum.inr_injective.ne_iff.mp hab))
      · have hw₀T : Sum.inr w₀ ∈ T :=
          hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w₀, hw₀, rfl⟩))
        rcases y with a | b
        · have hadj : (G ⊕g H).Adj (.inr w₀) (.inl a) := hT hw₀T hyT (by simp)
          simp at hadj
        · have hbT : b ∈ Sum.inr ⁻¹' T := hyT
          have hPreCl : H.IsClique (Sum.inr ⁻¹' T) := fun u hu v hv huv ↦
            sum_adj_inr.mp (hT hu hv (Sum.inr_injective.ne huv))
          have hDsub : (d : Set W) ⊆ Sum.inr ⁻¹' T := fun u hu ↦
            hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, hu, rfl⟩))
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, hdmax.2 hPreCl hDsub hbT, rfl⟩)

private lemma not_isIsolated_boxProd_of_left {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (x : V × W) : ¬ (G □ H).IsIsolated x := by
  intro hiso
  apply hG x.1
  intro v hadj
  exact hiso (v, x.2) (boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩))

private lemma boxProd_layer_left_maximal [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : ∀ v : V, ¬ G.IsIsolated v) {c : Finset V}
    (hc : c ∈ G.cliqueHyperedgesFinset) (h : W) :
    (c.map ⟨(·, h), fun _ _ ↦ congrArg Prod.fst⟩) ∈ (G □ H).cliqueHyperedgesFinset := by
  classical
  have hge : 2 ≤ c.card := two_le_card_of_mem_cliqueHyperedgesFinset hG hc
  obtain ⟨g₁, hg₁, g₂, hg₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < c.card)
  obtain ⟨hcne, hcmax⟩ := mem_cliqueHyperedgesFinset_iff.mp hc
  refine mem_cliqueHyperedgesFinset_iff.mpr ⟨hcne.map, ?_, fun T hT hsub z hzT ↦ ?_⟩
  · rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact boxProd_adj_left.mpr (hcmax.prop ha hb (fun hEq ↦ hab (congrArg (·, h) hEq)))
  · have hg₁T : (g₁, h) ∈ T := hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨g₁, hg₁, rfl⟩))
    have hg₂T : (g₂, h) ∈ T := hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨g₂, hg₂, rfl⟩))
    have hzh : z.2 = h := by
      by_contra hne
      have hadj1 : (G □ H).Adj z (g₁, h) := hT hzT hg₁T fun hEq ↦ hne (congrArg Prod.snd hEq)
      have hadj2 : (G □ H).Adj z (g₂, h) := hT hzT hg₂T fun hEq ↦ hne (congrArg Prod.snd hEq)
      rw [boxProd_adj] at hadj1 hadj2
      rcases hadj1 with ⟨_, hEq⟩ | ⟨_, hz1⟩
      · exact hne hEq
      · rcases hadj2 with ⟨_, hEq⟩ | ⟨_, hz2⟩
        · exact hne hEq
        · exact hne12 (hz1.symm.trans hz2)
    let T₁ : Set V := (fun v ↦ (v, h)) ⁻¹' T
    have hT₁cl : G.IsClique T₁ := fun u hu v hv huv ↦
      boxProd_adj_left.mp (hT hu hv (fun hEq ↦ huv (congrArg Prod.fst hEq)))
    have hcsub : (c : Set V) ⊆ T₁ := fun v hv ↦
      hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨v, hv, rfl⟩))
    have hz1T : z.1 ∈ T₁ := by
      change (z.1, h) ∈ T
      rwa [← hzh]
    have hz1c : z.1 ∈ (c : Set V) := hcmax.2 hT₁cl hcsub hz1T
    refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨z.1, hz1c, Prod.ext rfl hzh.symm⟩)

private lemma boxProd_layer_right_maximal [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hH : ∀ w : W, ¬ H.IsIsolated w) (g : V) {d : Finset W}
    (hd : d ∈ H.cliqueHyperedgesFinset) :
    (d.map ⟨(g, ·), fun _ _ ↦ congrArg Prod.snd⟩) ∈ (G □ H).cliqueHyperedgesFinset := by
  classical
  have hge : 2 ≤ d.card := two_le_card_of_mem_cliqueHyperedgesFinset hH hd
  obtain ⟨h₁, hh₁, h₂, hh₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < d.card)
  obtain ⟨hdne, hdmax⟩ := mem_cliqueHyperedgesFinset_iff.mp hd
  refine mem_cliqueHyperedgesFinset_iff.mpr ⟨hdne.map, ?_, fun T hT hsub z hzT ↦ ?_⟩
  · rw [Finset.coe_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact boxProd_adj_right.mpr (hdmax.prop ha hb (fun hEq ↦ hab (congrArg (g, ·) hEq)))
  · have hh₁T : (g, h₁) ∈ T := hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨h₁, hh₁, rfl⟩))
    have hh₂T : (g, h₂) ∈ T := hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨h₂, hh₂, rfl⟩))
    have hzg : z.1 = g := by
      by_contra hne
      have hadj1 : (G □ H).Adj z (g, h₁) := hT hzT hh₁T fun hEq ↦ hne (congrArg Prod.fst hEq)
      have hadj2 : (G □ H).Adj z (g, h₂) := hT hzT hh₂T fun hEq ↦ hne (congrArg Prod.fst hEq)
      rw [boxProd_adj] at hadj1 hadj2
      rcases hadj1 with ⟨_, hz1⟩ | ⟨_, hEq⟩
      · rcases hadj2 with ⟨_, hz2⟩ | ⟨_, hEq⟩
        · exact hne12 (hz1.symm.trans hz2)
        · exact hne hEq
      · exact hne hEq
    let T₂ : Set W := (fun w ↦ (g, w)) ⁻¹' T
    have hT₂cl : H.IsClique T₂ := fun u hu v hv huv ↦
      boxProd_adj_right.mp (hT hu hv (fun hEq ↦ huv (congrArg Prod.snd hEq)))
    have hdsub : (d : Set W) ⊆ T₂ := fun w hw ↦
      hsub (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨w, hw, rfl⟩))
    have hz2T : z.2 ∈ T₂ := by
      change (g, z.2) ∈ T
      rwa [← hzg]
    have hz2d : z.2 ∈ (d : Set W) := hdmax.2 hT₂cl hdsub hz2T
    refine Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨z.2, hz2d, Prod.ext hzg.symm rfl⟩)

private lemma boxProd_snd_eq_of_isClique {G : SimpleGraph V} {H : SimpleGraph W} {K : Set (V × W)}
    (hK : (G □ H).IsClique K) {x₁ x₂ : V × W} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K)
    (hadjG : G.Adj x₁.1 x₂.1) (hEq2 : x₁.2 = x₂.2) {z : V × W} (hz : z ∈ K) : z.2 = x₁.2 := by
  by_contra hz2ne
  have hz1_adj : (G □ H).Adj z x₁ := hK hz hx₁ fun h ↦ hz2ne (congrArg Prod.snd h)
  have hz2_adj : (G □ H).Adj z x₂ :=
    hK hz hx₂ fun h ↦ hz2ne ((congrArg Prod.snd h).trans hEq2.symm)
  rw [boxProd_adj] at hz1_adj hz2_adj
  rcases hz1_adj with ⟨_, h⟩ | ⟨_, hz1⟩
  · exact hz2ne h
  · rcases hz2_adj with ⟨_, h⟩ | ⟨_, hz2_eq⟩
    · exact hz2ne (h.trans hEq2.symm)
    · exact hadjG.ne (hz1.symm.trans hz2_eq)

private lemma boxProd_fst_eq_of_isClique {G : SimpleGraph V} {H : SimpleGraph W} {K : Set (V × W)}
    (hK : (G □ H).IsClique K) {x₁ x₂ : V × W} (hx₁ : x₁ ∈ K) (hx₂ : x₂ ∈ K)
    (hadjH : H.Adj x₁.2 x₂.2) (hEq1 : x₁.1 = x₂.1) {z : V × W} (hz : z ∈ K) : z.1 = x₁.1 := by
  by_contra hz1ne
  have hz1_adj : (G □ H).Adj z x₁ := hK hz hx₁ fun h ↦ hz1ne (congrArg Prod.fst h)
  have hz2_adj : (G □ H).Adj z x₂ :=
    hK hz hx₂ fun h ↦ hz1ne ((congrArg Prod.fst h).trans hEq1.symm)
  rw [boxProd_adj] at hz1_adj hz2_adj
  rcases hz1_adj with ⟨_, hz1_eq⟩ | ⟨_, h⟩
  · rcases hz2_adj with ⟨_, hz2_eq⟩ | ⟨_, h⟩
    · exact hadjH.ne (hz1_eq.symm.trans hz2_eq)
    · exact hz1ne (h.trans hEq1.symm)
  · exact hz1ne h

/-- In a Cartesian box product `G □ H` of two isolate-free finite graphs, every maximal clique is
either a maximal clique of `G` embedded in an `H`-fiber `V × {h}` or a maximal clique of `H`
embedded in a `G`-fiber `{g} × W`. -/
theorem cliqueHyperedgesFinset_boxProd [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : ∀ v : V, ¬ G.IsIsolated v) (hH : ∀ w : W, ¬ H.IsIsolated w)
    {K : Finset (V × W)} :
    K ∈ (G □ H).cliqueHyperedgesFinset ↔
      (∃ c ∈ G.cliqueHyperedgesFinset, ∃ h : W,
        K = c.map ⟨(·, h), fun _ _ ↦ congrArg Prod.fst⟩) ∨
      (∃ g : V, ∃ d ∈ H.cliqueHyperedgesFinset,
        K = d.map ⟨(g, ·), fun _ _ ↦ congrArg Prod.snd⟩) := by
  classical
  constructor
  · intro hK
    have hge : 2 ≤ K.card :=
      two_le_card_of_mem_cliqueHyperedgesFinset (not_isIsolated_boxProd_of_left hG) hK
    obtain ⟨x₁, hx₁, x₂, hx₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < K.card)
    have hKmax := maximal_isClique_of_mem_cliqueHyperedgesFinset hK
    have hadj12 : (G □ H).Adj x₁ x₂ := hKmax.prop hx₁ hx₂ hne12
    rw [boxProd_adj] at hadj12
    rcases hadj12 with ⟨hadjG, hEq2⟩ | ⟨hadjH, hEq1⟩
    · have hz2 : ∀ z ∈ K, z.2 = x₁.2 := fun z hz ↦
        boxProd_snd_eq_of_isClique hKmax.prop hx₁ hx₂ hadjG hEq2 hz
      let c : Finset V := K.image Prod.fst
      have hcMem : ∀ a : V, a ∈ c ↔ (a, x₁.2) ∈ K := fun a ↦
        ⟨fun ha ↦ by
          obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp ha
          exact (Prod.ext rfl (hz2 z hzK).symm : (z.1, x₁.2) = z) ▸ hzK,
        fun ha ↦ Finset.mem_image.mpr ⟨(a, x₁.2), ha, rfl⟩⟩
      refine Or.inl ⟨c, mem_cliqueHyperedgesFinset_iff.mpr
          ⟨⟨x₁.1, (hcMem x₁.1).mpr (by simpa using hx₁)⟩, ?_, fun T hT hsub v hvT ↦ ?_⟩,
        x₁.2, ?_⟩
      · intro a ha b hb hab
        exact boxProd_adj_left.mp (hKmax.prop ((hcMem a).mp ha) ((hcMem b).mp hb)
          (fun h ↦ hab (congrArg Prod.fst h)))
      · have hTin : (G □ H).IsClique ((fun a ↦ (a, x₁.2)) '' T) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact boxProd_adj_left.mpr (hT ha hb (fun h ↦ hab (congrArg (·, x₁.2) h)))
        have hKsub : (K : Set (V × W)) ⊆ (fun a ↦ (a, x₁.2)) '' T := fun z hz ↦
          ⟨z.1, hsub ((hcMem z.1).mpr ((Prod.ext rfl (hz2 z hz).symm : (z.1, x₁.2) = z) ▸ hz)),
            Prod.ext rfl (hz2 z hz).symm⟩
        exact (hcMem v).mpr (hKmax.2 hTin hKsub ⟨v, hvT, rfl⟩)
      · ext z
        rw [Finset.mem_map]
        exact ⟨fun hz ↦ ⟨z.1,
              (hcMem z.1).mpr ((Prod.ext rfl (hz2 z hz).symm : (z.1, x₁.2) = z) ▸ hz),
            Prod.ext rfl (hz2 z hz).symm⟩,
          fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (hcMem a).mp ha⟩
    · have hz1 : ∀ z ∈ K, z.1 = x₁.1 := fun z hz ↦
        boxProd_fst_eq_of_isClique hKmax.prop hx₁ hx₂ hadjH hEq1 hz
      let d : Finset W := K.image Prod.snd
      have hdMem : ∀ b : W, b ∈ d ↔ (x₁.1, b) ∈ K := fun b ↦
        ⟨fun hb ↦ by
          obtain ⟨z, hzK, rfl⟩ := Finset.mem_image.mp hb
          exact (Prod.ext (hz1 z hzK).symm rfl : (x₁.1, z.2) = z) ▸ hzK,
        fun hb ↦ Finset.mem_image.mpr ⟨(x₁.1, b), hb, rfl⟩⟩
      refine Or.inr ⟨x₁.1, d, mem_cliqueHyperedgesFinset_iff.mpr
          ⟨⟨x₁.2, (hdMem x₁.2).mpr (by simpa using hx₁)⟩, ?_, fun T hT hsub w hwT ↦ ?_⟩, ?_⟩
      · intro a ha b hb hab
        exact boxProd_adj_right.mp (hKmax.prop ((hdMem a).mp ha) ((hdMem b).mp hb)
          (fun h ↦ hab (congrArg Prod.snd h)))
      · have hTin : (G □ H).IsClique ((fun b ↦ (x₁.1, b)) '' T) := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
          exact boxProd_adj_right.mpr (hT ha hb (fun h ↦ hab (congrArg (x₁.1, ·) h)))
        have hKsub : (K : Set (V × W)) ⊆ (fun b ↦ (x₁.1, b)) '' T := fun z hz ↦
          ⟨z.2, hsub ((hdMem z.2).mpr ((Prod.ext (hz1 z hz).symm rfl : (x₁.1, z.2) = z) ▸ hz)),
            Prod.ext (hz1 z hz).symm rfl⟩
        exact (hdMem w).mpr (hKmax.2 hTin hKsub ⟨w, hwT, rfl⟩)
      · ext z
        rw [Finset.mem_map]
        exact ⟨fun hz ↦ ⟨z.2,
              (hdMem z.2).mpr ((Prod.ext (hz1 z hz).symm rfl : (x₁.1, z.2) = z) ▸ hz),
            Prod.ext (hz1 z hz).symm rfl⟩,
          fun ⟨b, hb, hEq⟩ ↦ hEq ▸ (hdMem b).mp hb⟩
  · rintro (⟨c, hc, h, rfl⟩ | ⟨g, d, hd, rfl⟩)
    · exact boxProd_layer_left_maximal hG hc h
    · exact boxProd_layer_right_maximal hH g hd

/-- In a Cartesian box product `G □ H` of isolate-free finite graphs, the number of maximal
cliques containing `(g, h)` equals the sum of the number of maximal cliques of `G` containing `g`
and the number of maximal cliques of `H` containing `h`. -/
theorem card_filter_cliqueHyperedgesFinset_boxProd [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hH : ∀ w : W, ¬ H.IsIsolated w) (g : V) (h : W) :
    ((G □ H).cliqueHyperedgesFinset.filter ((g, h) ∈ ·)).card =
      (G.cliqueHyperedgesFinset.filter (g ∈ ·)).card +
        (H.cliqueHyperedgesFinset.filter (h ∈ ·)).card := by
  let fL : Finset V ↪ Finset (V × W) :=
    ⟨Finset.map ⟨(·, h), fun _ _ ↦ congrArg Prod.fst⟩, Finset.map_injective _⟩
  let fR : Finset W ↪ Finset (V × W) :=
    ⟨Finset.map ⟨(g, ·), fun _ _ ↦ congrArg Prod.snd⟩, Finset.map_injective _⟩
  have hpart : (G □ H).cliqueHyperedgesFinset.filter ((g, h) ∈ ·) =
      (G.cliqueHyperedgesFinset.filter (g ∈ ·)).map fL ∪
        (H.cliqueHyperedgesFinset.filter (h ∈ ·)).map fR := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, fL, fR,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hK, hgh⟩
      rcases (cliqueHyperedgesFinset_boxProd hG hH).mp hK with
        ⟨c, hc, h', rfl⟩ | ⟨g', d, hd, rfl⟩
      · obtain ⟨a, hac, haEq⟩ := Finset.mem_map.mp hgh
        injection haEq with hag hah
        subst hag hah
        exact Or.inl ⟨c, ⟨hc, hac⟩, rfl⟩
      · obtain ⟨b, hbd, hbEq⟩ := Finset.mem_map.mp hgh
        injection hbEq with hbg hbh
        subst hbg hbh
        exact Or.inr ⟨d, ⟨hd, hbd⟩, rfl⟩
    · rintro (⟨c, ⟨hc, hg⟩, rfl⟩ | ⟨d, ⟨hd, hh⟩, rfl⟩)
      · exact ⟨(cliqueHyperedgesFinset_boxProd hG hH).mpr (Or.inl ⟨c, hc, h, rfl⟩),
          Finset.mem_map.mpr ⟨g, hg, rfl⟩⟩
      · exact ⟨(cliqueHyperedgesFinset_boxProd hG hH).mpr (Or.inr ⟨g, d, hd, rfl⟩),
          Finset.mem_map.mpr ⟨h, hh, rfl⟩⟩
  have hdisj : Disjoint ((G.cliqueHyperedgesFinset.filter (g ∈ ·)).map fL)
      ((H.cliqueHyperedgesFinset.filter (h ∈ ·)).map fR) := by
    rw [Finset.disjoint_left]
    intro K hKL hKR
    obtain ⟨c, hcf, rfl⟩ := Finset.mem_map.mp hKL
    have hc : c ∈ G.cliqueHyperedgesFinset := (Finset.mem_filter.mp hcf).1
    obtain ⟨d, _, hEq⟩ := Finset.mem_map.mp hKR
    have hge : 2 ≤ c.card := two_le_card_of_mem_cliqueHyperedgesFinset hG hc
    obtain ⟨g₁, hg₁, g₂, hg₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < c.card)
    have hm1 : (g₁, h) ∈ fR d := hEq ▸ Finset.mem_map.mpr ⟨g₁, hg₁, rfl⟩
    have hm2 : (g₂, h) ∈ fR d := hEq ▸ Finset.mem_map.mpr ⟨g₂, hg₂, rfl⟩
    obtain ⟨_, _, hg1_eq⟩ := Finset.mem_map.mp hm1
    obtain ⟨_, _, hg2_eq⟩ := Finset.mem_map.mp hm2
    have h1 : g = g₁ := congrArg Prod.fst hg1_eq
    have h2 : g = g₂ := congrArg Prod.fst hg2_eq
    exact hne (h1.symm.trans h2)
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

/-- If `G₁ ≤ G₂`, `G₁` has no isolated vertices, and `G₂` is triangle-free, then every maximal
clique of `G₁` is also a maximal clique of `G₂`. -/
theorem cliqueHyperedgesFinset_subset_of_le_of_cliqueFree_three [Fintype V]
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (hiso : ∀ v : V, ¬ G₁.IsIsolated v)
    (htf : G₂.CliqueFree 3) : G₁.cliqueHyperedgesFinset ⊆ G₂.cliqueHyperedgesFinset := by
  classical
  intro e he
  have htf₁ : G₁.CliqueFree 3 := htf.anti hle
  have hiso₂ : ∀ w : V, ¬ G₂.IsIsolated w := fun w hw ↦
    hiso w fun u hadj ↦ hw u (hle hadj)
  obtain ⟨u, v, huv, hadj, rfl⟩ :=
    (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf₁ hiso).mp he
  exact (mem_cliqueHyperedgesFinset_iff_of_cliqueFree_three htf hiso₂).mpr
    ⟨u, v, huv, hle hadj, rfl⟩

/-- **Box-product clique-hypergraph monotonicity.** If `H₁ ≤ H₂` with `G` and `H₁` isolate-free
and `H₂` triangle-free (in particular, when `H₁ ≤ H₂` are both triangle-free and isolate-free),
then every maximal clique of `G □ H₁` is a maximal clique of `G □ H₂`. -/
theorem cliqueHyperedgesFinset_boxProd_subset_of_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂)
    (hG : ∀ v : V, ¬ G.IsIsolated v) (hH₁ : ∀ w : W, ¬ H₁.IsIsolated w)
    (htf₂ : H₂.CliqueFree 3) :
    (G □ H₁).cliqueHyperedgesFinset ⊆ (G □ H₂).cliqueHyperedgesFinset := by
  have hH₂ : ∀ w : W, ¬ H₂.IsIsolated w := fun w hw ↦
    hH₁ w fun u hadj ↦ hw u (hle hadj)
  intro K hK
  rcases (cliqueHyperedgesFinset_boxProd hG hH₁).mp hK with
    ⟨c, hc, h, rfl⟩ | ⟨g, d, hd, rfl⟩
  · exact (cliqueHyperedgesFinset_boxProd hG hH₂).mpr (Or.inl ⟨c, hc, h, rfl⟩)
  · have hd₂ : d ∈ H₂.cliqueHyperedgesFinset :=
      cliqueHyperedgesFinset_subset_of_le_of_cliqueFree_three hle hH₁ htf₂ hd
    exact (cliqueHyperedgesFinset_boxProd hG hH₂).mpr (Or.inr ⟨g, d, hd₂, rfl⟩)

end Operations

/-! ### 4. Explicit Examples -/

section Examples

/-- The complete graph `K₃` has the single maximal clique `{0, 1, 2}`. -/
theorem cliqueHyperedgesFinset_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).cliqueHyperedgesFinset) = {{0, 1, 2}} := by
  have hdec : ∀ s : Finset (Fin 3),
      (s.Nonempty ∧ (⊤ : SimpleGraph (Fin 3)).IsClique (s : Set (Fin 3)) ∧
        ∀ x : Fin 3, x ∉ s → ∃ y ∈ s, ¬ (⊤ : SimpleGraph (Fin 3)).Adj x y) ↔
      s ∈ ({{0, 1, 2}} : Finset (Finset (Fin 3))) := by decide
  ext s
  rw [mem_cliqueHyperedgesFinset_iff, maximal_isClique_iff_notMem_exists_not_adj]
  exact hdec s

/-- The `3`-vertex path `pathGraph 3` has maximal cliques `{0, 1}` and `{1, 2}`. -/
theorem cliqueHyperedgesFinset_pathGraph_three :
    (pathGraph 3).cliqueHyperedgesFinset = {{0, 1}, {1, 2}} := by
  have hdec : ∀ s : Finset (Fin 3),
      (s.Nonempty ∧ (pathGraph 3).IsClique (s : Set (Fin 3)) ∧
        ∀ x : Fin 3, x ∉ s → ∃ y ∈ s, ¬ (pathGraph 3).Adj x y) ↔
      s ∈ ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) := by decide
  ext s
  rw [mem_cliqueHyperedgesFinset_iff, maximal_isClique_iff_notMem_exists_not_adj]
  exact hdec s

/-- The edgeless graph on `Fin 2` has singleton maximal cliques `{{0}, {1}}`, illustrating
that isolated vertices prevent `2 ≤ e.card`. -/
theorem cliqueHyperedgesFinset_bot_fin_two :
    ((⊥ : SimpleGraph (Fin 2)).cliqueHyperedgesFinset) = {{0}, {1}} := by
  have hdec : ∀ s : Finset (Fin 2),
      (s.Nonempty ∧ (⊥ : SimpleGraph (Fin 2)).IsClique (s : Set (Fin 2)) ∧
        ∀ x : Fin 2, x ∉ s → ∃ y ∈ s, ¬ (⊥ : SimpleGraph (Fin 2)).Adj x y) ↔
      s ∈ ({{0}, {1}} : Finset (Finset (Fin 2))) := by decide
  ext s
  rw [mem_cliqueHyperedgesFinset_iff, maximal_isClique_iff_notMem_exists_not_adj]
  exact hdec s

/-- On the empty vertex type, `cliqueHyperedgesFinset` is empty (ensuring `HasNonemptyEdges`). -/
theorem cliqueHyperedgesFinset_bot_empty :
    ((⊥ : SimpleGraph Empty).cliqueHyperedgesFinset) = ∅ :=
  (cliqueHyperedgesFinset_eq_empty_iff _).mpr inferInstance

private lemma cliqueHyperedgesFinset_cycleGraph_three :
    (cycleGraph 3).cliqueHyperedgesFinset = {{0, 1, 2}} := by
  rw [cycleGraph_three_eq_top]
  exact cliqueHyperedgesFinset_top_fin_three

private lemma cliqueHyperedgesFinset_pathGraph_two :
    (pathGraph 2).cliqueHyperedgesFinset = {{0, 1}} := by
  have hdec : ∀ s : Finset (Fin 2),
      (s.Nonempty ∧ (pathGraph 2).IsClique (s : Set (Fin 2)) ∧
        ∀ x : Fin 2, x ∉ s → ∃ y ∈ s, ¬ (pathGraph 2).Adj x y) ↔
      s ∈ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  ext s
  rw [mem_cliqueHyperedgesFinset_iff, maximal_isClique_iff_notMem_exists_not_adj]
  exact hdec s

private lemma not_isIsolated_cycleGraph_three (v : Fin 3) : ¬ (cycleGraph 3).IsIsolated v := by
  rw [cycleGraph_three_eq_top]
  fin_cases v
  · exact fun h ↦ h 1 (by decide)
  · exact fun h ↦ h 0 (by decide)
  · exact fun h ↦ h 0 (by decide)

private lemma not_isIsolated_pathGraph_two (w : Fin 2) : ¬ (pathGraph 2).IsIsolated w := by
  fin_cases w
  · exact fun h ↦ h 1 (by simp [pathGraph_adj])
  · exact fun h ↦ h 0 (by simp [pathGraph_adj])

/-- The triangular prism `cycleGraph 3 □ pathGraph 2` has exactly five maximal cliques: two
triangles `{(0, 0), (1, 0), (2, 0)}` and `{(0, 1), (1, 1), (2, 1)}` and three vertical edges
`{(0, 0), (0, 1)}`, `{(1, 0), (1, 1)}`, `{(2, 0), (2, 1)}`. -/
theorem cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_two :
    (cycleGraph 3 □ pathGraph 2).cliqueHyperedgesFinset =
      {{(0, 0), (1, 0), (2, 0)}, {(0, 1), (1, 1), (2, 1)},
        {(0, 0), (0, 1)}, {(1, 0), (1, 1)}, {(2, 0), (2, 1)}} := by
  ext K
  rw [cliqueHyperedgesFinset_boxProd not_isIsolated_cycleGraph_three not_isIsolated_pathGraph_two,
    cliqueHyperedgesFinset_cycleGraph_three, cliqueHyperedgesFinset_pathGraph_two]
  simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_insert]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨g, rfl⟩)
    · fin_cases h
      · exact Or.inl (by ext x; simp)
      · exact Or.inr (Or.inl (by ext x; simp))
    · fin_cases g
      · exact Or.inr (Or.inr (Or.inl (by ext x; simp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; simp))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by ext x; simp))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl ⟨0, by decide⟩
    · exact Or.inl ⟨1, by decide⟩
    · exact Or.inr ⟨0, by decide⟩
    · exact Or.inr ⟨1, by decide⟩
    · exact Or.inr ⟨2, by decide⟩

/-- Every vertex of `cycleGraph 3 □ pathGraph 2` belongs to exactly `2` maximal cliques (one
triangle and one edge). -/
theorem card_filter_cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_two
    (g : Fin 3) (h : Fin 2) :
    ((cycleGraph 3 □ pathGraph 2).cliqueHyperedgesFinset.filter ((g, h) ∈ ·)).card = 2 := by
  rw [card_filter_cliqueHyperedgesFinset_boxProd
    not_isIsolated_cycleGraph_three not_isIsolated_pathGraph_two,
    cliqueHyperedgesFinset_cycleGraph_three, cliqueHyperedgesFinset_pathGraph_two]
  fin_cases g <;> fin_cases h <;> decide

/-- Box-product monotonicity example: every maximal clique of `cycleGraph 3 □ pathGraph 4` is
a maximal clique of `cycleGraph 3 □ cycleGraph 4` (even though `cycleGraph 3` is not
triangle-free). -/
theorem cliqueHyperedgesFinset_cycleGraph_three_boxProd_pathGraph_four_subset :
    (cycleGraph 3 □ pathGraph 4).cliqueHyperedgesFinset ⊆
      (cycleGraph 3 □ cycleGraph 4).cliqueHyperedgesFinset := by
  refine cliqueHyperedgesFinset_boxProd_subset_of_le pathGraph_le_cycleGraph
    not_isIsolated_cycleGraph_three ?_ ?_
  · intro w hw
    fin_cases w
    · exact hw 1 (by simp [pathGraph_adj])
    · exact hw 0 (by simp [pathGraph_adj])
    · exact hw 1 (by simp [pathGraph_adj])
    · exact hw 2 (by simp [pathGraph_adj])
  · intro t ht
    have hcl : (cycleGraph 4).IsClique (t : Set (Fin 4)) := ht.isClique
    have hcard : t.card = 3 := ht.card_eq
    revert t hcl hcard
    decide

end Examples

end SimpleGraph
