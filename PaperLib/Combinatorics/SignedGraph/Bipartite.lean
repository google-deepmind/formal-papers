module

public import PaperLib.Combinatorics.SignedGraph.SignedSimple
public import PaperLib.Combinatorics.SimpleGraph.ChainGraph

import PaperLib.Combinatorics.SimpleGraph.VertexCritical

/-!
# Bipartite Signed Graphs, Edge Elimination, and Non-Separable Canonical Orderings

Reusable theory of unsigned bipartite simplicial edges, non-separable (`2K₂`-free) bipartite
canonical orderings, signed bigraphs, signed simplicial edges, chordal signed bigraphs, hereditary
closure, signed forests, complete signed bigraphs, and sign-monotonicity.

## Main declarations

* `SimpleGraph`: `edgeNeighborhood`, `IsSimplicialAdj`, `IsSimplicialEdge`, `IsEdgeElimination`,
  `HasEdgeElimination`, `IsSeparableBigraph`, `IsNonSeparableBigraph`,
  `isNonSeparableBigraph_iff_isChainGraph`, `IsCanonicalOrdering`,
  `tfae_isNonSeparableBigraph_of_bipartiteWith`,
  `IsNonSeparableBigraph.exists_isCanonicalOrdering`, `IsCanonicalOrdering.neighborSet_zero_eq`,
  `IsCanonicalOrdering.neighborSet_last_eq`, `IsCanonicalOrdering.neighborSet_eq_of_adj_zero`,
  `IsCanonicalOrdering.isSimplicialAdj_of_adj_zero`,
  `IsCanonicalOrdering.isSimplicialAdj_zero_zero`,
  `IsNonSeparableBigraph.deleteEdges_singleton_of_isSimplicialEdge`,
  `IsNonSeparableBigraph.hasEdgeElimination`,
  `IsCanonicalOrdering.exists_nonadj_of_not_isSimplicialAdj`.
* `SimpleGraph.SignedSimpleGraph`: `IsSignedBigraph`, `IsSignedBigraphWith`,
  `IsSignedBigraph.exists_bipartition`, `IsPositiveBiclique`, `IsSignedSimplicialAdj`,
  `isSignedSimplicialAdj_iff_isPositiveBiclique`, `IsSignedSimplicialEdge`,
  `IsSignedEdgeElimination`, `IsChordalSignedBigraph`, `IsSeparableBigraph`,
  `IsNonSeparableBigraph`, `IsChordalSignedBigraph.of_deleteEdges_singleton`,
  `IsChordalSignedBigraph.exists_isSignedSimplicialEdge`, `Iso.isSignedSimplicialAdj_iff`,
  `Iso.isSignedSimplicialEdge_iff`, `Embedding.isChordalSignedBigraph`,
  `Iso.isChordalSignedBigraph_iff`, `IsChordalSignedBigraph.induce`,
  `IsChordalSignedBigraph.exists_isSignedSimplicialEdge_induce`,
  `isSignedSimplicialAdj_of_neighborSet_subsingleton`, `isSignedSimplicialAdj_of_degree_eq_one`,
  `isChordalSignedBigraph_of_isAcyclic`,
  `isChordalSignedBigraph_of_isCompleteBetween_of_exists_isSignedSimplicialEdge`,
  `isChordalSignedBigraph_of_toSimpleGraph_eq_completeBipartiteGraph`,
  `not_isSignedSimplicialEdge_allNeg_completeBipartite_fin2`,
  `not_isChordalSignedBigraph_allNeg_completeBipartite_fin2`, `SignLE.isSignedSimplicialAdj`,
  `SignLE.isSignedSimplicialEdge`, `SignLE.isSignedEdgeElimination`,
  `SignLE.isChordalSignedBigraph`, `IsChordalSignedBigraph.hasEdgeElimination`,
  `IsChordalSignedBigraph.isEmpty_cycleGraph_even`, `isChordalSignedBigraph_allPos_iff`.

## References

* Jing Huang, Ying Ying Ye, *Chordal signed graphs and signed bigraphs*, arXiv:2512.14886 (2025)
  (source licensed under CC BY 4.0).
-/

public section

private noncomputable def consEdgeEquiv {α : Type*} {E : Set α} {e : α} (he : e ∈ E) {m : ℕ}
    (τ : Fin m ≃ ↑(E \ {e})) : Fin (m + 1) ≃ E where
  toFun := Fin.cases ⟨e, he⟩ (fun i ↦ ⟨(τ i).val, (τ i).property.1⟩)
  invFun := fun ⟨x, hx⟩ ↦
    let _ := Classical.propDecidable (x = e)
    if hxe : x = e then 0 else (τ.symm ⟨x, hx, hxe⟩).succ
  left_inv i := by
    induction i using Fin.cases with
    | zero => simp
    | succ j =>
      have hne : (τ j).val ≠ e := (τ j).property.2
      dsimp only [Fin.cases_succ]; split_ifs with h
      · exact absurd h hne
      · exact congrArg Fin.succ (τ.symm_apply_apply _)
  right_inv := fun ⟨x, hx⟩ ↦ by
    dsimp only; by_cases hxe : x = e; exacts [by subst hxe; simp, by simp [hxe]]

private lemma consEdgeEquiv_image_Iio_zero {α : Type*} {E : Set α} {e : α} (he : e ∈ E) {m : ℕ}
    (τ : Fin m ≃ ↑(E \ {e})) :
    (Subtype.val ∘ consEdgeEquiv he τ) '' {j : Fin (m + 1) | j < 0} = ∅ := by ext x; simp

private lemma consEdgeEquiv_image_Iio_succ {α : Type*} {E : Set α} {e : α} (he : e ∈ E) {m : ℕ}
    (τ : Fin m ≃ ↑(E \ {e})) (i : Fin m) :
    (Subtype.val ∘ consEdgeEquiv he τ) '' {j : Fin (m + 1) | j < i.succ} =
      {e} ∪ (Subtype.val ∘ τ) '' {j : Fin m | j < i} := by
  ext x; constructor
  · rintro ⟨j, hj, rfl⟩; induction j using Fin.cases with
    | zero => exact Or.inl rfl
    | succ j' => exact Or.inr ⟨j', Fin.succ_lt_succ_iff.mp hj, rfl⟩
  · rintro (rfl | ⟨j', hj', rfl⟩)
    exacts [⟨0, Fin.lt_def.mpr (Nat.zero_lt_succ _), rfl⟩,
      ⟨j'.succ, Fin.succ_lt_succ_iff.mpr hj', rfl⟩]

namespace SimpleGraph

/-! ### 1. Bipartite Edge Neighborhoods, Simplicial Edges, and Edge Elimination -/

section SimplicialEdge
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The open edge neighborhood `(G.neighborSet u ∪ G.neighborSet v) \ {u, v}`. -/
@[expose] def edgeNeighborhood (G : SimpleGraph V) (u v : V) : Set V :=
  (G.neighborSet u ∪ G.neighborSet v) \ {u, v}

theorem edgeNeighborhood_def (G : SimpleGraph V) (u v : V) :
    G.edgeNeighborhood u v = (G.neighborSet u ∪ G.neighborSet v) \ {u, v} := rfl

@[simp, grind =] theorem mem_edgeNeighborhood {u v w : V} :
    w ∈ G.edgeNeighborhood u v ↔ (G.Adj u w ∨ G.Adj v w) ∧ w ≠ u ∧ w ≠ v := by
  simp [edgeNeighborhood_def]

theorem edgeNeighborhood_comm (G : SimpleGraph V) (u v : V) :
    G.edgeNeighborhood u v = G.edgeNeighborhood v u := by
  ext w; simp only [mem_edgeNeighborhood]; tauto

theorem IsBipartiteWith.edgeNeighborhood_inter_left {X Y : Set V} (h : G.IsBipartiteWith X Y)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Y) : G.edgeNeighborhood u v ∩ X = G.neighborSet v \ {u} := by
  ext w; simp only [Set.mem_inter_iff, mem_edgeNeighborhood, Set.mem_sdiff, mem_neighborSet,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨hadj, hwu, _⟩, hwX⟩ ↦ ⟨hadj.elim
    (fun huw ↦ False.elim (Set.disjoint_left.mp h.disjoint hwX (h.mem_of_mem_adj hu huw))) id, hwu⟩,
    fun ⟨hvw, hwu⟩ ↦ ⟨⟨Or.inr hvw, hwu, hvw.ne'⟩, h.mem_of_mem_adj' hv hvw.symm⟩⟩

theorem IsBipartiteWith.edgeNeighborhood_inter_right {X Y : Set V} (h : G.IsBipartiteWith X Y)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Y) : G.edgeNeighborhood u v ∩ Y = G.neighborSet u \ {v} := by
  rw [edgeNeighborhood_comm]; exact h.symm.edgeNeighborhood_inter_left hv hu

/-- `G.IsSimplicialAdj u v` holds when `u` and `v` are adjacent and every neighbor of `v` other than
`u` is adjacent to every neighbor of `u` other than `v`. -/
@[expose] def IsSimplicialAdj (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ ⦃x⦄, x ∈ G.neighborSet v \ {u} → ∀ ⦃y⦄, y ∈ G.neighborSet u \ {v} → G.Adj x y

theorem isSimplicialAdj_def (G : SimpleGraph V) (u v : V) : G.IsSimplicialAdj u v =
    (G.Adj u v ∧ ∀ ⦃x⦄, x ∈ G.neighborSet v \ {u} → ∀ ⦃y⦄, y ∈ G.neighborSet u \ {v} →
      G.Adj x y) := rfl

@[grind =] theorem isSimplicialAdj_iff {u v : V} : G.IsSimplicialAdj u v ↔
    G.Adj u v ∧ ∀ ⦃x⦄, x ∈ G.neighborSet v \ {u} → ∀ ⦃y⦄, y ∈ G.neighborSet u \ {v} →
      G.Adj x y := Iff.rfl

theorem IsSimplicialAdj.adj {u v : V} (h : G.IsSimplicialAdj u v) : G.Adj u v := h.1

/-- Simplicial adjacency is symmetric. -/
@[symm] theorem IsSimplicialAdj.symm {u v : V} (h : G.IsSimplicialAdj u v) :
    G.IsSimplicialAdj v u := ⟨h.1.symm, fun _ hx _ hy ↦ (h.2 hy hx).symm⟩

theorem isSimplicialAdj_comm (G : SimpleGraph V) (u v : V) :
    G.IsSimplicialAdj u v ↔ G.IsSimplicialAdj v u := ⟨.symm, .symm⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsSimplicialAdj`. -/
theorem Iso.isSimplicialAdj_iff (e : G ≃g H) {u v : V} :
    H.IsSimplicialAdj (e u) (e v) ↔ G.IsSimplicialAdj u v := by
  refine ⟨fun ⟨hadj, h⟩ ↦ ⟨e.map_rel_iff.mp hadj, fun x hx y hy ↦ e.map_rel_iff.mp (h
    ⟨e.map_rel_iff.mpr hx.1, fun hxe ↦ hx.2 (e.injective hxe)⟩
    ⟨e.map_rel_iff.mpr hy.1, fun hye ↦ hy.2 (e.injective hye)⟩)⟩,
    fun ⟨hadj, h⟩ ↦ ⟨e.map_rel_iff.mpr hadj, fun x hx y hy ↦ ?_⟩⟩
  have hx' : e.symm x ∈ G.neighborSet v \ {u} :=
    ⟨by simpa [mem_neighborSet] using e.symm.map_rel_iff.mpr hx.1, fun hxs ↦
      hx.2 (Set.mem_singleton_iff.mpr (by rw [← Set.mem_singleton_iff.mp hxs, e.apply_symm_apply]))⟩
  have hy' : e.symm y ∈ G.neighborSet u \ {v} :=
    ⟨by simpa [mem_neighborSet] using e.symm.map_rel_iff.mpr hy.1, fun hys ↦
      hy.2 (Set.mem_singleton_iff.mpr (by rw [← Set.mem_singleton_iff.mp hys, e.apply_symm_apply]))⟩
  simpa using e.map_rel_iff.mpr (h hx' hy')

/-- An edge `e ∈ G.edgeSet` is **simplicial** if its endpoints form a simplicial adjacent pair. -/
@[expose] def IsSimplicialEdge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ u v, e = s(u, v) → G.IsSimplicialAdj u v

theorem isSimplicialEdge_def (G : SimpleGraph V) (e : Sym2 V) :
    G.IsSimplicialEdge e = (e ∈ G.edgeSet ∧ ∀ u v, e = s(u, v) → G.IsSimplicialAdj u v) := rfl

@[grind =] theorem isSimplicialEdge_iff {e : Sym2 V} :
    G.IsSimplicialEdge e ↔ e ∈ G.edgeSet ∧ ∀ u v, e = s(u, v) → G.IsSimplicialAdj u v := Iff.rfl

@[simp, grind =] theorem isSimplicialEdge_mk {u v : V} :
    G.IsSimplicialEdge s(u, v) ↔ G.IsSimplicialAdj u v := by
  refine ⟨fun ⟨_, h⟩ ↦ h u v rfl, fun h ↦ ⟨h.adj, fun a b hab ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h, h.symm]

theorem IsSimplicialEdge.mem_edgeSet {e : Sym2 V} (h : G.IsSimplicialEdge e) : e ∈ G.edgeSet := h.1

/-- `σ : Fin m ≃ G.edgeSet` is a **simplicial edge-without-vertex elimination ordering** of `G`
if each `σ i` is simplicial in the graph obtained by deleting `σ 0, …, σ (i - 1)`. -/
@[expose] def IsEdgeElimination (G : SimpleGraph V) {m : ℕ} (σ : Fin m ≃ G.edgeSet) : Prop :=
  ∀ i : Fin m,
    (G.deleteEdges ((Subtype.val ∘ σ) '' {j : Fin m | j < i})).IsSimplicialEdge (σ i).val

theorem isEdgeElimination_def (G : SimpleGraph V) {m : ℕ} (σ : Fin m ≃ G.edgeSet) :
    G.IsEdgeElimination σ = ∀ i : Fin m,
      (G.deleteEdges ((Subtype.val ∘ σ) '' {j : Fin m | j < i})).IsSimplicialEdge (σ i).val :=
  rfl

@[simp, grind =] theorem isEdgeElimination_iff {m : ℕ} (σ : Fin m ≃ G.edgeSet) :
    G.IsEdgeElimination σ ↔ ∀ i : Fin m,
      (G.deleteEdges ((Subtype.val ∘ σ) '' {j : Fin m | j < i})).IsSimplicialEdge (σ i).val :=
  Iff.rfl

/-- `G` admits a classical perfect edge-without-vertex elimination ordering. -/
@[expose] def HasEdgeElimination (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (σ : Fin m ≃ G.edgeSet), G.IsEdgeElimination σ

theorem hasEdgeElimination_def (G : SimpleGraph V) :
    G.HasEdgeElimination = ∃ (m : ℕ) (σ : Fin m ≃ G.edgeSet), G.IsEdgeElimination σ := rfl

@[grind =] theorem hasEdgeElimination_iff :
    G.HasEdgeElimination ↔ ∃ (m : ℕ) (σ : Fin m ≃ G.edgeSet), G.IsEdgeElimination σ := Iff.rfl

/-- The edgeless graph `⊥` admits the empty edge-elimination ordering. -/
@[simp] theorem hasEdgeElimination_bot : (⊥ : SimpleGraph V).HasEdgeElimination :=
  have : IsEmpty ↑(⊥ : SimpleGraph V).edgeSet :=
    ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ u v => exact he⟩
  ⟨0, Equiv.equivOfIsEmpty _ _, fun i ↦ Fin.elim0 i⟩

/-- Prepending a simplicial edge to an edge elimination of `G.deleteEdges {e}` yields one of
`G`. -/
theorem HasEdgeElimination.of_deleteEdges_singleton {e : Sym2 V} (he : G.IsSimplicialEdge e)
    (hdel : (G.deleteEdges {e}).HasEdgeElimination) : G.HasEdgeElimination := by
  obtain ⟨m, τ, hτ⟩ := hdel
  let τ' : Fin m ≃ ↑(G.edgeSet \ {e}) := τ.trans (Set.equivOfEq (G.edgeSet_deleteEdges {e}))
  refine ⟨m + 1, consEdgeEquiv he.mem_edgeSet τ', fun i ↦ ?_⟩
  induction i using Fin.cases with
  | zero => rw [consEdgeEquiv_image_Iio_zero, deleteEdges_empty]; exact he
  | succ i =>
    rw [consEdgeEquiv_image_Iio_succ, ← deleteEdges_deleteEdges]
    change ((G.deleteEdges {e}).deleteEdges _).IsSimplicialEdge (τ' i).val
    simpa [τ'] using hτ i

private lemma isBipartite_of_deleteEdges_singleton_aux {G : SimpleGraph V} {u v : V}
    (hsim : G.IsSimplicialAdj u v) (c : V → Fin 2)
    (hc : ∀ ⦃a b⦄, G.Adj a b → s(a, b) ≠ s(u, v) → c a ≠ c b)
    (heq : c u = c v) (hv : G.neighborSet v \ {u} = ∅) : G.IsBipartite := by
  classical
  refine ⟨⟨fun w ↦ if w = v then 1 - c v else c w, fun {a b} hab ↦ ?_⟩⟩
  have eq_u {z : V} (hz : G.Adj v z) : z = u :=
    by_contra fun hzu ↦ Set.notMem_empty z (hv ▸ ⟨hz, hzu⟩)
  have ne_2 : 1 - c v ≠ c v := fun h ↦ by
    have := (c v).isLt; have := congrArg Fin.val h; omega
  by_cases hav : a = v
  · subst hav; obtain rfl := eq_u hab; simp only [↓reduceIte, hsim.adj.ne, heq]; exact ne_2
  · by_cases hbv : b = v
    · subst hbv; obtain rfl := eq_u hab.symm
      simp only [hsim.adj.ne, ↓reduceIte, heq]; exact ne_2.symm
    · have hne_e : s(a, b) ≠ s(u, v) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩; exacts [hbv rfl, hav rfl]
      simpa [hav, hbv] using hc hab hne_e

/-- Deleting a simplicial edge preserves bipartiteness. -/
theorem IsBipartite.of_deleteEdges_singleton_of_isSimplicialAdj {u v : V}
    (hsim : G.IsSimplicialAdj u v) (hbip : (G.deleteEdges {s(u, v)}).IsBipartite) :
    G.IsBipartite := by
  classical
  obtain ⟨c⟩ := hbip
  have hc : ∀ ⦃a b⦄, G.Adj a b → s(a, b) ≠ s(u, v) → c a ≠ c b := fun a b hab hne ↦
    c.valid (deleteEdges_adj.mpr ⟨hab, hne⟩)
  by_cases hne : c u ≠ c v
  · exact ⟨⟨c, fun {a b} hab ↦ if heq : s(a, b) = s(u, v) then by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hne, hne.symm]
      else hc hab heq⟩⟩
  · push Not at hne
    by_cases hv : G.neighborSet v \ {u} = ∅
    · exact isBipartite_of_deleteEdges_singleton_aux hsim c hc hne hv
    · by_cases hu : G.neighborSet u \ {v} = ∅
      · exact isBipartite_of_deleteEdges_singleton_aux hsim.symm c
          (fun a b hab h ↦ hc hab fun h' ↦ h (h'.trans Sym2.eq_swap)) hne.symm hu
      · obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hv
        obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp hu
        have hvx : s(v, x) ≠ s(u, v) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun ⟨hvu, _⟩ ↦ hsim.adj.ne hvu.symm) fun ⟨_, hxu⟩ ↦ hx.2 hxu
        have huy : s(u, y) ≠ s(u, v) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun ⟨_, hyv⟩ ↦ hy.2 hyv) fun ⟨huv, _⟩ ↦ hsim.adj.ne huv
        have hxy : s(x, y) ≠ s(u, v) := fun h ↦
          (Sym2.eq_iff.mp h).elim (fun ⟨hxu, _⟩ ↦ hx.2 hxu) fun ⟨hxv, _⟩ ↦ hx.1.ne' hxv
        have hcx := Fin.val_ne_of_ne (hc hx.1 hvx); have hcy := Fin.val_ne_of_ne (hc hy.1 huy)
        have hcxy := Fin.val_ne_of_ne (hc (hsim.2 hx hy) hxy); have heqv := congrArg Fin.val hne
        have := (c x).isLt; have := (c y).isLt; have := (c u).isLt; have := (c v).isLt; omega

end SimplicialEdge

/-! ### 2. Non-Separable Bigraphs and Canonical Nested Orderings -/

section NonSeparable
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A bipartite graph is **separable** if it contains an induced `2K₂` (`twoK2Graph`). -/
@[expose]
def IsSeparableBigraph (G : SimpleGraph V) : Prop := G.IsBipartite ∧ Nonempty (twoK2Graph ↪g G)

theorem isSeparableBigraph_def (G : SimpleGraph V) :
    G.IsSeparableBigraph = (G.IsBipartite ∧ Nonempty (twoK2Graph ↪g G)) := rfl

@[grind =] theorem isSeparableBigraph_iff :
    G.IsSeparableBigraph ↔ G.IsBipartite ∧ Nonempty (twoK2Graph ↪g G) := Iff.rfl

/-- A bipartite graph is **non-separable** if it is `2K₂`-free (`IsEmpty (twoK2Graph ↪g G)`). -/
@[expose]
def IsNonSeparableBigraph (G : SimpleGraph V) : Prop := G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G)

theorem isNonSeparableBigraph_def (G : SimpleGraph V) :
    G.IsNonSeparableBigraph = (G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G)) := rfl

@[grind =] theorem isNonSeparableBigraph_iff :
    G.IsNonSeparableBigraph ↔ G.IsBipartite ∧ IsEmpty (twoK2Graph ↪g G) := Iff.rfl

/-- Non-separable bigraphs coincide with chain graphs (`{2K₂, C₃, C₅}`-free graphs). -/
theorem isNonSeparableBigraph_iff_isChainGraph : G.IsNonSeparableBigraph ↔ G.IsChainGraph :=
  isChainGraph_iff_isBipartite_and_isEmpty_twoK2Graph.symm

theorem IsNonSeparableBigraph.isBipartite (h : G.IsNonSeparableBigraph) : G.IsBipartite := h.1

theorem IsNonSeparableBigraph.isEmpty_twoK2Graph_embedding (h : G.IsNonSeparableBigraph) :
    IsEmpty (twoK2Graph ↪g G) := h.2

theorem IsNonSeparableBigraph.of_embedding (h : H.IsNonSeparableBigraph) (f : G ↪g H) :
    G.IsNonSeparableBigraph := isNonSeparableBigraph_iff_isChainGraph.mpr
  ((isNonSeparableBigraph_iff_isChainGraph.mp h).of_embedding f)

theorem IsNonSeparableBigraph.induce (h : G.IsNonSeparableBigraph) (s : Set V) :
    (G.induce s).IsNonSeparableBigraph := h.of_embedding (Embedding.induce s)

theorem Iso.isNonSeparableBigraph_iff (e : G ≃g H) :
    G.IsNonSeparableBigraph ↔ H.IsNonSeparableBigraph :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- A pair of bijections `x : Fin α ≃ X` and `y : Fin β ≃ Y` onto a bipartition `(X, Y)` of
`G` is a **canonical ordering** if neighborhoods along `x` are antitone and neighborhoods along
`y` are monotone. -/
@[expose] def IsCanonicalOrdering (G : SimpleGraph V) {X Y : Set V} {α β : ℕ}
    (x : Fin α ≃ X) (y : Fin β ≃ Y) : Prop :=
  G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
    (∀ ⦃i₁ i₂ : Fin α⦄, i₁ ≤ i₂ → G.neighborSet (x i₂).val ⊆ G.neighborSet (x i₁).val) ∧
    (∀ ⦃j₁ j₂ : Fin β⦄, j₁ ≤ j₂ → G.neighborSet (y j₁).val ⊆ G.neighborSet (y j₂).val)

theorem isCanonicalOrdering_def (G : SimpleGraph V) {X Y : Set V} {α β : ℕ}
    (x : Fin α ≃ X) (y : Fin β ≃ Y) :
    G.IsCanonicalOrdering x y = (G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
      (∀ ⦃i₁ i₂ : Fin α⦄, i₁ ≤ i₂ → G.neighborSet (x i₂).val ⊆ G.neighborSet (x i₁).val) ∧
      (∀ ⦃j₁ j₂ : Fin β⦄, j₁ ≤ j₂ → G.neighborSet (y j₁).val ⊆ G.neighborSet (y j₂).val)) := rfl

@[simp, grind =] theorem isCanonicalOrdering_iff {X Y : Set V} {α β : ℕ}
    (x : Fin α ≃ X) (y : Fin β ≃ Y) :
    G.IsCanonicalOrdering x y ↔ G.IsBipartiteWith X Y ∧ X ∪ Y = Set.univ ∧
      (∀ ⦃i₁ i₂ : Fin α⦄, i₁ ≤ i₂ → G.neighborSet (x i₂).val ⊆ G.neighborSet (x i₁).val) ∧
      (∀ ⦃j₁ j₂ : Fin β⦄, j₁ ≤ j₂ → G.neighborSet (y j₁).val ⊆ G.neighborSet (y j₂).val) :=
  Iff.rfl

/-- Every canonical ordering yields a nested bipartition on `(X, Y)`. -/
theorem IsCanonicalOrdering.isNestedBipartition {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y) :
    G.IsNestedBipartition X Y := by
  refine (isNestedBipartition_iff).mpr ⟨hord.1, hord.2.1, fun u₁ hu₁ u₂ hu₂ ↦ ?_,
    fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  · rcases le_total (x.symm ⟨u₁, hu₁⟩) (x.symm ⟨u₂, hu₂⟩) with hle | hle
    exacts [Or.inr (by simpa using hord.2.2.1 hle), Or.inl (by simpa using hord.2.2.1 hle)]
  · rcases le_total (y.symm ⟨w₁, hw₁⟩) (y.symm ⟨w₂, hw₂⟩) with hle | hle
    exacts [Or.inl (by simpa using hord.2.2.2 hle), Or.inr (by simpa using hord.2.2.2 hle)]

private theorem orderedEquivOfFin {S : Type*} [Finite S] (r : S → S → Prop)
    (htrans : ∀ ⦃a b c⦄, r a b → r b c → r a c) (htotal : ∀ a b, r a b ∨ r b a) :
    ∃ (n : ℕ) (e : Fin n ≃ S), ∀ ⦃i j : Fin n⦄, i < j → r (e i) (e j) := by
  classical
  have := Fintype.ofFinite S
  let l : List S := (Finset.univ : Finset S).toList.mergeSort (fun a b ↦ decide (r a b))
  have hperm : l.Perm (Finset.univ : Finset S).toList := List.mergeSort_perm _ _
  have hpair : l.Pairwise (fun a b ↦ decide (r a b) = true) :=
    List.pairwise_mergeSort (le := (fun a b ↦ decide (r a b)))
      (fun _ _ _ h₁ h₂ ↦ decide_eq_true (htrans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (fun a b ↦ by rcases htotal a b with h | h <;> simp [h]) _
  refine ⟨l.length, Equiv.ofBijective (fun i : Fin l.length ↦ l[i])
      ⟨fun _ _ hij ↦ Fin.ext ((List.Nodup.getElem_inj_iff
        (hperm.nodup_iff.mpr (Finset.nodup_toList _))).mp hij),
      fun a ↦ by
        obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp
          (hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ a)))
        exact ⟨⟨k, hk⟩, hka⟩⟩,
    fun i j hij ↦ of_decide_eq_true ((List.pairwise_iff_getElem.mp hpair) i.val j.val i.isLt
      j.isLt hij)⟩

private lemma neighborSet_subset_of_card_le_of_cmp {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} (hdeg : G.degree b ≤ G.degree a)
    (hcmp : G.neighborSet a ⊆ G.neighborSet b ∨ G.neighborSet b ⊆ G.neighborSet a) :
    G.neighborSet b ⊆ G.neighborSet a := by
  rcases hcmp with hab | hba
  · have hsub : G.neighborFinset a ⊆ G.neighborFinset b := fun z hz ↦
      (G.mem_neighborFinset _ _).mpr (hab ((G.mem_neighborFinset _ _).mp hz))
    have hcard : (G.neighborFinset a).card = (G.neighborFinset b).card := by
      simp only [card_neighborFinset_eq_degree] at hdeg ⊢
      exact le_antisymm (Finset.card_le_card hsub) hdeg
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    intro z hz; exact (G.mem_neighborFinset _ _).mp (heq ▸ (G.mem_neighborFinset _ _).mpr hz)
  · exact hba

/-- **Three-Way Characterization of Non-Separable Bigraphs**: on a finite vertex type with
bipartition `(X, Y)` covering `Set.univ`, non-separability, nestedness of `(X, Y)`, and existence
of a canonical ordering on `(X, Y)` are equivalent. -/
theorem tfae_isNonSeparableBigraph_of_bipartiteWith [Finite V] {X Y : Set V}
    (hbip : G.IsBipartiteWith X Y) (huniv : X ∪ Y = Set.univ) :
    List.TFAE [G.IsNonSeparableBigraph, G.IsNestedBipartition X Y,
      ∃ (α β : ℕ) (x : Fin α ≃ X) (y : Fin β ≃ Y), G.IsCanonicalOrdering x y] := by
  tfae_have 1 → 2 := fun hG ↦ isNestedBipartition_of_left hbip huniv fun u₁ hu₁ u₂ hu₂ ↦ by
    by_contra! hncmp
    obtain ⟨w₁, hw₁₁, hw₁₂⟩ := Set.not_subset.mp hncmp.1
    obtain ⟨w₂, hw₂₂, hw₂₁⟩ := Set.not_subset.mp hncmp.2
    exact hG.2.false (twoK2GraphEmbedding hw₁₁ hw₂₂
      (fun h ↦ Set.disjoint_left.mp hbip.disjoint hu₂ (hbip.mem_of_mem_adj hu₁ h))
      hw₂₁ (fun h ↦ hw₁₂ h.symm) (fun h ↦ Set.disjoint_left.mp hbip.disjoint
        (hbip.mem_of_mem_adj' (hbip.mem_of_mem_adj hu₂ hw₂₂) h) (hbip.mem_of_mem_adj hu₁ hw₁₁)))
  tfae_have 2 → 3 := by
    classical
    have := Fintype.ofFinite V; intro hXY
    obtain ⟨α, x, hx⟩ := orderedEquivOfFin (S := X) (fun a b ↦ G.degree b.val ≤ G.degree a.val)
      (fun _ _ _ h₁ h₂ ↦ h₂.trans h₁) (fun a b ↦ le_total _ _)
    obtain ⟨β, y, hy⟩ := orderedEquivOfFin (S := Y) (fun a b ↦ G.degree a.val ≤ G.degree b.val)
      (fun _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun a b ↦ le_total _ _)
    refine ⟨α, β, x, y, hbip, huniv, fun i₁ i₂ hle ↦ ?_, fun j₁ j₂ hle ↦ ?_⟩
    · exact (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ Set.Subset.rfl) fun hlt ↦
        neighborSet_subset_of_card_le_of_cmp (hx hlt)
          ((isNestedBipartition_iff.mp hXY).2.2.1 (x i₁).property (x i₂).property)
    · exact (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ Set.Subset.rfl) fun hlt ↦
        neighborSet_subset_of_card_le_of_cmp (hy hlt)
          ((isNestedBipartition_iff.mp hXY).2.2.2 (y j₁).property (y j₂).property).symm
  tfae_have 3 → 1 := by
    rintro ⟨_, _, _, _, hord⟩; exact isNonSeparableBigraph_iff_isChainGraph.mpr
      (isChainGraph_iff_exists_isNestedBipartition.mpr ⟨X, Y, hord.isNestedBipartition⟩)
  tfae_finish

/-- Every finite non-separable bigraph admits a bipartition and a canonical ordering. -/
theorem IsNonSeparableBigraph.exists_isCanonicalOrdering [Finite V]
    (hG : G.IsNonSeparableBigraph) :
    ∃ (X Y : Set V) (α β : ℕ) (x : Fin α ≃ X) (y : Fin β ≃ Y), G.IsCanonicalOrdering x y := by
  obtain ⟨X, Y, hXY⟩ := isChainGraph_iff_exists_isNestedBipartition.mp
    (isNonSeparableBigraph_iff_isChainGraph.mp hG)
  exact ⟨X, Y, ((tfae_isNonSeparableBigraph_of_bipartiteWith hXY.isBipartiteWith
    hXY.union_eq_univ).out 2 3).mp hXY⟩

/-- In an isolate-free canonical ordering, the first vertex of `X` is adjacent to all of `Y`. -/
theorem IsCanonicalOrdering.neighborSet_zero_eq {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (hα : 0 < α) : G.neighborSet (x ⟨0, hα⟩).val = Y := by
  refine Set.Subset.antisymm (isBipartiteWith_neighborSet_subset hord.1 (x ⟨0, hα⟩).property)
    fun w hwY ↦ ?_
  obtain ⟨u, hwu⟩ := exists_adj_iff_not_isIsolated.mpr (hiso w)
  let i : Fin α := x.symm ⟨u, hord.1.mem_of_mem_adj' hwY hwu.symm⟩
  exact hord.2.2.1 (Fin.le_def.mpr (Nat.zero_le i.val)) (by simpa [i] using hwu.symm)

/-- In an isolate-free canonical ordering, the last vertex of `Y` is adjacent to all of `X`. -/
theorem IsCanonicalOrdering.neighborSet_last_eq {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (hβ : 0 < β) :
    G.neighborSet (y ⟨β - 1, Nat.sub_lt hβ zero_lt_one⟩).val = X := by
  refine Set.Subset.antisymm
    (isBipartiteWith_neighborSet_subset' hord.1 (y ⟨β - 1, Nat.sub_lt hβ zero_lt_one⟩).property)
    fun u huX ↦ ?_
  obtain ⟨w, huw⟩ := exists_adj_iff_not_isIsolated.mpr (hiso u)
  let j : Fin β := y.symm ⟨w, hord.1.mem_of_mem_adj huX huw⟩
  exact hord.2.2.2 (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.isLt)) (by simpa [j] using huw.symm)

/-- In any canonical ordering, every `X`-neighbor of the first vertex `y₀` of `Y` is universal
across `Y`. -/
theorem IsCanonicalOrdering.neighborSet_eq_of_adj_zero {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y) (hβ : 0 < β)
    {i : Fin α} (hadj : G.Adj (x i).val (y ⟨0, hβ⟩).val) : G.neighborSet (x i).val = Y := by
  refine Set.Subset.antisymm (isBipartiteWith_neighborSet_subset hord.1
      (x i).property) fun w hwY ↦ ?_
  let j : Fin β := y.symm ⟨w, hwY⟩
  simpa [j] using (hord.2.2.2 (Fin.le_def.mpr (Nat.zero_le j.val)) hadj.symm).symm

/-- Every edge incident to the first vertex `y₀` of `Y` in a canonical ordering is simplicial. -/
theorem IsCanonicalOrdering.isSimplicialAdj_of_adj_zero {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y) (hβ : 0 < β)
    {i : Fin α} (hadj : G.Adj (x i).val (y ⟨0, hβ⟩).val) :
    G.IsSimplicialAdj (x i).val (y ⟨0, hβ⟩).val := by
  refine ⟨hadj, fun u' hu' w' hw' ↦ ?_⟩
  let k : Fin α := x.symm ⟨u', hord.1.mem_of_mem_adj' (y ⟨0, hβ⟩).property hu'.1.symm⟩
  have hxk : G.Adj (x k).val (y ⟨0, hβ⟩).val := by simpa [k] using hu'.1.symm
  simpa [k] using ((hord.neighborSet_eq_of_adj_zero hβ hxk).symm.subset
    (hord.1.mem_of_mem_adj (x i).property hw'.1))

/-- In an isolate-free canonical ordering with nonempty parts, `{x₀, y₀}` is a simplicial edge. -/
theorem IsCanonicalOrdering.isSimplicialAdj_zero_zero {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) (hα : 0 < α) (hβ : 0 < β) :
    G.IsSimplicialAdj (x ⟨0, hα⟩).val (y ⟨0, hβ⟩).val :=
  hord.isSimplicialAdj_of_adj_zero hβ
    ((hord.neighborSet_zero_eq hiso hα).symm.subset (y ⟨0, hβ⟩).property)

private lemma twoK2_cross_contradiction {G : SimpleGraph V} {u v p q r s : V}
    (hsim : G.IsSimplicialAdj u v) (hpq : G.Adj p q) (hrs : G.Adj r s)
    (hpr : s(p, r) = s(u, v)) (hnqs : ¬ (G.deleteEdges {s(u, v)}).Adj q s)
    (hqr : q ≠ r) (hsp : s ≠ p) : False := by
  have hsim_pr : G.IsSimplicialAdj p r :=
    (Sym2.eq_iff.mp hpr).elim (fun ⟨hp, hr⟩ ↦ hp ▸ hr ▸ hsim) fun ⟨hp, hr⟩ ↦ hp ▸ hr ▸ hsim.symm
  have hqs_ne : s(q, s) ≠ s(u, v) := fun heq ↦
    (Sym2.eq_iff.mp (heq.trans hpr.symm)).elim (fun ⟨hq, _⟩ ↦ hpq.ne' hq) fun ⟨hq, _⟩ ↦ hqr hq
  exact hnqs (deleteEdges_adj.mpr ⟨(hsim_pr.2 ⟨hrs, hsp⟩ ⟨hpq, hqr⟩).symm, hqs_ne⟩)

/-- Deleting a simplicial edge from a non-separable bigraph preserves non-separability. -/
theorem IsNonSeparableBigraph.deleteEdges_singleton_of_isSimplicialAdj
    (hG : G.IsNonSeparableBigraph) {u v : V} (hsim : G.IsSimplicialAdj u v) :
    (G.deleteEdges {s(u, v)}).IsNonSeparableBigraph := by
  obtain ⟨⟨c⟩, h2K2⟩ := hG
  refine ⟨⟨⟨c, fun h ↦ c.valid (deleteEdges_le _ h)⟩⟩, ⟨fun f ↦ ?_⟩⟩
  let a := f (.inl 0); let b := f (.inl 1); let d := f (.inr 0); let e := f (.inr 1)
  have hab : G.Adj a b := deleteEdges_le _ (f.map_adj_iff.mpr (by decide))
  have hde : G.Adj d e := deleteEdges_le _ (f.map_adj_iff.mpr (by decide))
  have not_cross {x y : V} (hx : x = a ∨ x = b) (hy : y = d ∨ y = e) : ¬ G.Adj x y := fun hxy ↦ by
    have hxy_eq : s(x, y) = s(u, v) := by
      by_contra hneq; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [mt f.map_adj_iff.mp (by decide) (deleteEdges_adj.mpr ⟨hxy, hneq⟩),
        mt f.map_adj_iff.mp (by decide) (deleteEdges_adj.mpr ⟨hxy, hneq⟩),
        mt f.map_adj_iff.mp (by decide) (deleteEdges_adj.mpr ⟨hxy, hneq⟩),
        mt f.map_adj_iff.mp (by decide) (deleteEdges_adj.mpr ⟨hxy, hneq⟩)]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    exacts [twoK2_cross_contradiction hsim hab hde hxy_eq (mt f.map_adj_iff.mp (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)),
      twoK2_cross_contradiction hsim hab hde.symm hxy_eq (mt f.map_adj_iff.mp (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)),
      twoK2_cross_contradiction hsim hab.symm hde hxy_eq (mt f.map_adj_iff.mp (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide)),
      twoK2_cross_contradiction hsim hab.symm hde.symm hxy_eq (mt f.map_adj_iff.mp (by decide))
        (f.injective.ne (by decide)) (f.injective.ne (by decide))]
  exact h2K2.false (twoK2GraphEmbedding hab hde (not_cross (.inl rfl) (.inl rfl))
    (not_cross (.inl rfl) (.inr rfl)) (not_cross (.inr rfl) (.inl rfl))
    (not_cross (.inr rfl) (.inr rfl)))

/-- Deleting a simplicial edge `e` from a non-separable bigraph preserves non-separability. -/
theorem IsNonSeparableBigraph.deleteEdges_singleton_of_isSimplicialEdge
    (hG : G.IsNonSeparableBigraph) {e : Sym2 V} (he : G.IsSimplicialEdge e) :
    (G.deleteEdges {e}).IsNonSeparableBigraph := by
  induction e using Sym2.ind with
  | _ u v => exact hG.deleteEdges_singleton_of_isSimplicialAdj (isSimplicialEdge_mk.mp he)

/-- Every finite non-separable bigraph admits a classical edge-without-vertex elimination
ordering. -/
theorem IsNonSeparableBigraph.hasEdgeElimination [Finite V] (hG : G.IsNonSeparableBigraph) :
    G.HasEdgeElimination := by
  classical
  suffices h : ∀ (n : ℕ) (H : SimpleGraph V),
      H.edgeSet.ncard = n → H.IsNonSeparableBigraph → H.HasEdgeElimination from
    h G.edgeSet.ncard G rfl hG
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hcard hH
    by_cases hemp : H.edgeSet = ∅
    · have : IsEmpty ↑H.edgeSet := ⟨fun ⟨e, he⟩ ↦ by rw [hemp] at he; exact he⟩
      exact ⟨0, Equiv.equivOfIsEmpty _ _, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨e₀, he₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
      let Hs := H.induce H.support
      obtain ⟨X, Y, α, β, x, y, hord⟩ := (hH.induce H.support).exists_isCanonicalOrdering
      obtain ⟨v₀, hv₀⟩ : H.support.Nonempty := by
        induction e₀ using Sym2.ind with | _ u v => exact ⟨u, v, he₀⟩
      have hiso : ∀ w : H.support, ¬ Hs.IsIsolated w := not_isIsolated_induce_support
      have hXY_ne : 0 < α ∧ 0 < β := by
        obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr (hiso ⟨v₀, hv₀⟩)
        rcases Set.eq_univ_iff_forall.mp hord.2.1 ⟨v₀, hv₀⟩ with hX | hY
        exacts [⟨Fin.pos_iff_nonempty.mpr ⟨x.symm ⟨_, hX⟩⟩,
            Fin.pos_iff_nonempty.mpr ⟨y.symm ⟨_, hord.1.mem_of_mem_adj hX hw⟩⟩⟩,
          ⟨Fin.pos_iff_nonempty.mpr ⟨x.symm ⟨_, hord.1.mem_of_mem_adj' hY hw.symm⟩⟩,
            Fin.pos_iff_nonempty.mpr ⟨y.symm ⟨_, hY⟩⟩⟩]
      have hsim_sub := hord.isSimplicialAdj_zero_zero hiso hXY_ne.1 hXY_ne.2
      let u := (x ⟨0, hXY_ne.1⟩).val.val; let v := (y ⟨0, hXY_ne.2⟩).val.val
      have hsim : H.IsSimplicialAdj u v := ⟨hsim_sub.1, fun a ha b hb ↦ hsim_sub.2
        (x := ⟨a, ha.1.right_mem_support⟩) ⟨ha.1, fun h ↦ ha.2 (congrArg Subtype.val h)⟩
        (y := ⟨b, hb.1.right_mem_support⟩) ⟨hb.1, fun h ↦ hb.2 (congrArg Subtype.val h)⟩⟩
      have hdel_card : (H.deleteEdges {s(u, v)}).edgeSet.ncard < n := by
        rw [← hcard, H.edgeSet_deleteEdges {s(u, v)}]
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub ↦ (hsub hsim.adj).2 rfl⟩
          (Set.toFinite _)
      exact HasEdgeElimination.of_deleteEdges_singleton (isSimplicialEdge_mk.mpr hsim)
        (ih _ hdel_card _ rfl
          (hH.deleteEdges_singleton_of_isSimplicialEdge (isSimplicialEdge_mk.mpr hsim)))

/-- Whenever an edge `{xᵢ, yⱼ}` in a canonical ordering is not simplicial, there exist `k > i` and
`l < j` witnessing a non-adjacent cross-pair `xₖ ≁ yₗ`. -/
theorem IsCanonicalOrdering.exists_nonadj_of_not_isSimplicialAdj {X Y : Set V} {α β : ℕ}
    {x : Fin α ≃ X} {y : Fin β ≃ Y} (hord : G.IsCanonicalOrdering x y)
    {i : Fin α} {j : Fin β} (hadj : G.Adj (x i).val (y j).val)
    (hns : ¬ G.IsSimplicialAdj (x i).val (y j).val) :
    ∃ (k : Fin α) (l : Fin β), i < k ∧ l < j ∧
      G.Adj (x k).val (y j).val ∧ G.Adj (x i).val (y l).val ∧ ¬ G.Adj (x k).val (y l).val := by
  rw [isSimplicialAdj_iff] at hns; push Not at hns
  obtain ⟨u, hu, w, hw, hnuw⟩ := hns hadj
  let k : Fin α := x.symm ⟨u, hord.1.mem_of_mem_adj' (y j).property hu.1.symm⟩
  let l : Fin β := y.symm ⟨w, hord.1.mem_of_mem_adj (x i).property hw.1⟩
  have hxk : (x k).val = u := by simp [k]
  have hyl : (y l).val = w := by simp [l]
  have hik : i < k := by
    by_contra hle; push Not at hle; exact hnuw (hxk ▸ (hord.2.2.1 hle hw.1))
  have hlj : l < j := by
    by_contra hle; push Not at hle
    exact hnuw (by simpa [hxk, hyl] using (hord.2.2.2 hle hu.1).symm)
  exact ⟨k, l, hik, hlj, hxk.symm ▸ hu.1.symm, hyl.symm ▸ hw.1, hxk.symm ▸ hyl.symm ▸ hnuw⟩

end NonSeparable

end SimpleGraph

namespace SimpleGraph.SignedSimpleGraph

/-! ### 3. Signed Bigraphs, Signed Simplicial Edges, and Chordality -/

section Definitions
variable {V : Type*} {G : SignedSimpleGraph V}

@[simp] theorem allPos_deleteEdges (H : SimpleGraph V) (s : Set (Sym2 V)) :
    (allPos H).deleteEdges s = allPos (H.deleteEdges s) := rfl

@[simp] theorem allPos_edgeSet (H : SimpleGraph V) : (allPos H).edgeSet = H.edgeSet := rfl

@[simp] theorem allPos_neighborSet (H : SimpleGraph V) (v : V) :
    (allPos H).neighborSet v = H.neighborSet v := rfl

/-- A signed graph is a **signed bigraph** if its underlying simple graph is bipartite. -/
@[expose] def IsSignedBigraph (G : SignedSimpleGraph V) : Prop := G.toSimpleGraph.IsBipartite

theorem isSignedBigraph_def (G : SignedSimpleGraph V) :
    G.IsSignedBigraph = G.toSimpleGraph.IsBipartite := rfl

@[simp, grind =] theorem isSignedBigraph_iff :
    G.IsSignedBigraph ↔ G.toSimpleGraph.IsBipartite := Iff.rfl

/-- `G.IsSignedBigraphWith X Y` holds when `(X, Y)` is a bipartition of `G.toSimpleGraph`. -/
@[expose] def IsSignedBigraphWith (G : SignedSimpleGraph V) (X Y : Set V) : Prop :=
  G.toSimpleGraph.IsBipartiteWith X Y

theorem isSignedBigraphWith_def (G : SignedSimpleGraph V) (X Y : Set V) :
    G.IsSignedBigraphWith X Y = G.toSimpleGraph.IsBipartiteWith X Y := rfl

@[simp, grind =] theorem isSignedBigraphWith_iff {X Y : Set V} :
    G.IsSignedBigraphWith X Y ↔ G.toSimpleGraph.IsBipartiteWith X Y := Iff.rfl

theorem IsSignedBigraphWith.isSignedBigraph {X Y : Set V} (h : G.IsSignedBigraphWith X Y) :
    G.IsSignedBigraph := h.isBipartite

theorem IsSignedBigraphWith.symm {X Y : Set V} (h : G.IsSignedBigraphWith X Y) :
    G.IsSignedBigraphWith Y X := SimpleGraph.IsBipartiteWith.symm h

theorem isSignedBigraphWith_comm {X Y : Set V} :
    G.IsSignedBigraphWith X Y ↔ G.IsSignedBigraphWith Y X := ⟨.symm, .symm⟩

/-- Every signed bigraph admits a bipartition `(X, Y)` covering `Set.univ`. -/
theorem IsSignedBigraph.exists_bipartition (h : G.IsSignedBigraph) :
    ∃ X Y : Set V, G.IsSignedBigraphWith X Y ∧ X ∪ Y = Set.univ := by
  obtain ⟨c⟩ := h; let X : Set V := {v | c v = 0}; let Y : Set V := {v | c v = 1}
  have hdisj : Disjoint X Y := Set.disjoint_left.mpr fun v hv0 hv1 ↦
    absurd ((hv0 : c v = 0).symm.trans (hv1 : c v = 1)) (by decide)
  have huniv : X ∪ Y = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
    have := (c v).isLt; exact (by omega : (c v).val = 0 ∨ (c v).val = 1).imp Fin.ext Fin.ext
  refine ⟨X, Y, ⟨hdisj, fun {x y} hxy ↦ ?_⟩, huniv⟩
  have hne := c.valid hxy
  rcases Set.eq_univ_iff_forall.mp huniv x with hx | hx <;>
    rcases Set.eq_univ_iff_forall.mp huniv y with hy | hy
  exacts [absurd (hx.trans hy.symm) hne, Or.inl ⟨hx, hy⟩, Or.inr ⟨hx, hy⟩,
    absurd (hx.trans hy.symm) hne]

/-- A subset `S` induces a **positive biclique** with respect to `(X, Y)` if every cross-pair
between `S ∩ X` and `S ∩ Y` is positively adjacent in `G`. -/
@[expose] def IsPositiveBiclique (G : SignedSimpleGraph V) (X Y S : Set V) : Prop :=
  ∀ ⦃x⦄, x ∈ S ∩ X → ∀ ⦃y⦄, y ∈ S ∩ Y → G.PosAdj x y

theorem isPositiveBiclique_def (G : SignedSimpleGraph V) (X Y S : Set V) :
    G.IsPositiveBiclique X Y S = (∀ ⦃x⦄, x ∈ S ∩ X → ∀ ⦃y⦄, y ∈ S ∩ Y → G.PosAdj x y) := rfl

@[simp, grind =] theorem isPositiveBiclique_iff {X Y S : Set V} :
    G.IsPositiveBiclique X Y S ↔ ∀ ⦃x⦄, x ∈ S ∩ X → ∀ ⦃y⦄, y ∈ S ∩ Y → G.PosAdj x y := Iff.rfl

/-- `G.IsSignedSimplicialAdj u v` holds when `G.Adj u v` and every neighbor of `v` other than
`u` is positively adjacent to every neighbor of `u` other than `v`. -/
@[expose] def IsSignedSimplicialAdj (G : SignedSimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∀ ⦃x⦄, x ∈ G.neighborSet v \ {u} → ∀ ⦃y⦄, y ∈ G.neighborSet u \ {v} → G.PosAdj x y

theorem isSignedSimplicialAdj_def (G : SignedSimpleGraph V) (u v : V) :
    G.IsSignedSimplicialAdj u v =
    (G.Adj u v ∧ ∀ ⦃x⦄, x ∈ G.neighborSet v \ {u} → ∀ ⦃y⦄, y ∈ G.neighborSet u \ {v} →
      G.PosAdj x y) := rfl

@[grind =] theorem isSignedSimplicialAdj_iff {u v : V} : G.IsSignedSimplicialAdj u v ↔
    G.Adj u v ∧ ∀ ⦃x⦄, x ∈ G.neighborSet v \ {u} → ∀ ⦃y⦄, y ∈ G.neighborSet u \ {v} →
      G.PosAdj x y := Iff.rfl

theorem IsSignedSimplicialAdj.adj {u v : V} (h : G.IsSignedSimplicialAdj u v) : G.Adj u v := h.1

/-- Signed simplicial adjacency is symmetric. -/
@[symm] theorem IsSignedSimplicialAdj.symm {u v : V} (h : G.IsSignedSimplicialAdj u v) :
    G.IsSignedSimplicialAdj v u := ⟨h.1.symm, fun _ hx _ hy ↦ (h.2 hy hx).symm⟩

theorem isSignedSimplicialAdj_comm (G : SignedSimpleGraph V) (u v : V) :
    G.IsSignedSimplicialAdj u v ↔ G.IsSignedSimplicialAdj v u := ⟨.symm, .symm⟩

/-- Signed simplicial adjacency implies classical simplicial adjacency in `G.toSimpleGraph`. -/
theorem IsSignedSimplicialAdj.isSimplicialAdj {u v : V} (h : G.IsSignedSimplicialAdj u v) :
    G.toSimpleGraph.IsSimplicialAdj u v := ⟨h.1, fun _ hx _ hy ↦ (h.2 hx hy).adj⟩

@[simp] theorem isSignedSimplicialAdj_allPos_iff (H : SimpleGraph V) (u v : V) :
    (allPos H).IsSignedSimplicialAdj u v ↔ H.IsSimplicialAdj u v := by
  simp [IsSignedSimplicialAdj, SimpleGraph.IsSimplicialAdj]

/-- On a bipartition `(X, Y)` with `u ∈ X` and `v ∈ Y`, signed simpliciality of `{u, v}` is
equivalent to `G.Adj u v` together with `G.IsPositiveBiclique X Y (edgeNeighborhood u v)`. -/
theorem isSignedSimplicialAdj_iff_isPositiveBiclique {X Y : Set V}
    (hXY : G.IsSignedBigraphWith X Y) {u v : V} (hu : u ∈ X) (hv : v ∈ Y) :
    G.IsSignedSimplicialAdj u v ↔
      G.Adj u v ∧ G.IsPositiveBiclique X Y (G.toSimpleGraph.edgeNeighborhood u v) := by
  have hL := hXY.edgeNeighborhood_inter_left hu hv
  have hR := hXY.edgeNeighborhood_inter_right hu hv
  simp only [isSignedSimplicialAdj_iff, isPositiveBiclique_iff, neighborSet_def, hL, hR]

/-- An edge `e ∈ G.edgeSet` is **signed simplicial** if its endpoints form a signed simplicial
adjacent pair. -/
@[expose] def IsSignedSimplicialEdge (G : SignedSimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ∀ u v, e = s(u, v) → G.IsSignedSimplicialAdj u v

theorem isSignedSimplicialEdge_def (G : SignedSimpleGraph V) (e : Sym2 V) :
    G.IsSignedSimplicialEdge e =
      (e ∈ G.edgeSet ∧ ∀ u v, e = s(u, v) → G.IsSignedSimplicialAdj u v) := rfl

@[grind =] theorem isSignedSimplicialEdge_iff {e : Sym2 V} :
    G.IsSignedSimplicialEdge e ↔
      e ∈ G.edgeSet ∧ ∀ u v, e = s(u, v) → G.IsSignedSimplicialAdj u v := Iff.rfl

@[simp, grind =] theorem isSignedSimplicialEdge_mk {u v : V} :
    G.IsSignedSimplicialEdge s(u, v) ↔ G.IsSignedSimplicialAdj u v := by
  refine ⟨fun ⟨_, h⟩ ↦ h u v rfl, fun h ↦ ⟨h.adj, fun a b hab ↦ ?_⟩⟩
  rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [h, h.symm]

theorem IsSignedSimplicialEdge.mem_edgeSet {e : Sym2 V} (h : G.IsSignedSimplicialEdge e) :
    e ∈ G.edgeSet := h.1

/-- Signed edge simpliciality implies classical edge simpliciality in `G.toSimpleGraph`. -/
theorem IsSignedSimplicialEdge.isSimplicialEdge {e : Sym2 V} (h : G.IsSignedSimplicialEdge e) :
    G.toSimpleGraph.IsSimplicialEdge e := ⟨h.1, fun u v he ↦ (h.2 u v he).isSimplicialAdj⟩

@[simp] theorem isSignedSimplicialEdge_allPos_iff (H : SimpleGraph V) (e : Sym2 V) :
    (allPos H).IsSignedSimplicialEdge e ↔ H.IsSimplicialEdge e := by
  induction e using Sym2.ind with | _ u v => simp

/-- `σ : Fin m ≃ G.edgeSet` is a **signed simplicial edge-without-vertex elimination ordering** of
`G` if each `σ i` is signed simplicial after deleting `σ 0, …, σ (i - 1)`. -/
@[expose]
def IsSignedEdgeElimination (G : SignedSimpleGraph V) {m : ℕ} (σ : Fin m ≃ G.edgeSet) : Prop :=
  ∀ i : Fin m,
    (G.deleteEdges ((Subtype.val ∘ σ) '' {j : Fin m | j < i})).IsSignedSimplicialEdge (σ i).val

theorem isSignedEdgeElimination_def (G : SignedSimpleGraph V) {m : ℕ} (σ : Fin m ≃ G.edgeSet) :
    G.IsSignedEdgeElimination σ = ∀ i : Fin m,
      (G.deleteEdges ((Subtype.val ∘ σ) '' {j : Fin m | j < i})).IsSignedSimplicialEdge
        (σ i).val := rfl

@[simp, grind =] theorem isSignedEdgeElimination_iff {m : ℕ} (σ : Fin m ≃ G.edgeSet) :
    G.IsSignedEdgeElimination σ ↔ ∀ i : Fin m,
      (G.deleteEdges ((Subtype.val ∘ σ) '' {j : Fin m | j < i})).IsSignedSimplicialEdge
        (σ i).val := Iff.rfl

/-- A signed graph is a **chordal signed bigraph** if it is bipartite and its edge set admits a
signed simplicial edge-without-vertex elimination ordering. -/
@[expose] def IsChordalSignedBigraph (G : SignedSimpleGraph V) : Prop :=
  G.IsSignedBigraph ∧ ∃ (m : ℕ) (σ : Fin m ≃ G.edgeSet), G.IsSignedEdgeElimination σ

theorem isChordalSignedBigraph_def (G : SignedSimpleGraph V) :
    G.IsChordalSignedBigraph =
      (G.IsSignedBigraph ∧ ∃ (m : ℕ) (σ : Fin m ≃ G.edgeSet), G.IsSignedEdgeElimination σ) := rfl

@[grind =] theorem isChordalSignedBigraph_iff :
    G.IsChordalSignedBigraph ↔
      G.IsSignedBigraph ∧ ∃ (m : ℕ) (σ : Fin m ≃ G.edgeSet), G.IsSignedEdgeElimination σ := Iff.rfl

theorem IsChordalSignedBigraph.isSignedBigraph (h : G.IsChordalSignedBigraph) :
    G.IsSignedBigraph := h.1

/-- The edgeless signed graph `SimpleGraph.SignedSimpleGraph.bot` is a chordal signed bigraph. -/
@[simp] theorem isChordalSignedBigraph_bot : (bot : SignedSimpleGraph V).IsChordalSignedBigraph :=
  have : IsEmpty ↑(bot : SignedSimpleGraph V).edgeSet :=
    ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ u v => exact he⟩
  ⟨SimpleGraph.IsBipartite.bot V, 0, Equiv.equivOfIsEmpty _ _, fun i ↦ Fin.elim0 i⟩

/-- A signed graph is a **separable bigraph** if its underlying simple graph is separable. -/
@[expose]
def IsSeparableBigraph (G : SignedSimpleGraph V) : Prop := G.toSimpleGraph.IsSeparableBigraph

theorem isSeparableBigraph_def (G : SignedSimpleGraph V) :
    G.IsSeparableBigraph = G.toSimpleGraph.IsSeparableBigraph := rfl

@[simp, grind =] theorem isSeparableBigraph_iff :
    G.IsSeparableBigraph ↔ G.toSimpleGraph.IsSeparableBigraph := Iff.rfl

/-- A signed graph is a **non-separable bigraph** if its underlying simple graph is
non-separable. -/
@[expose]
def IsNonSeparableBigraph (G : SignedSimpleGraph V) : Prop := G.toSimpleGraph.IsNonSeparableBigraph

theorem isNonSeparableBigraph_def (G : SignedSimpleGraph V) :
    G.IsNonSeparableBigraph = G.toSimpleGraph.IsNonSeparableBigraph := rfl

@[simp, grind =] theorem isNonSeparableBigraph_iff :
    G.IsNonSeparableBigraph ↔ G.toSimpleGraph.IsNonSeparableBigraph := Iff.rfl

end Definitions

/-! ### 4. Inductive Edge Deletion and Simplicial Edge Extraction -/

section InductionHelpers
variable {V : Type*} {G : SignedSimpleGraph V}

/-- Prepending a signed simplicial edge `e` to a chordal signed bigraph on `G.deleteEdges {e}`
yields a chordal signed bigraph on `G`. -/
theorem IsChordalSignedBigraph.of_deleteEdges_singleton {e : Sym2 V}
    (he : G.IsSignedSimplicialEdge e) (hdel : (G.deleteEdges {e}).IsChordalSignedBigraph) :
    G.IsChordalSignedBigraph := by
  have hbip : G.IsSignedBigraph := by
    induction e using Sym2.ind with | _ u v =>
      exact SimpleGraph.IsBipartite.of_deleteEdges_singleton_of_isSimplicialAdj
        (isSignedSimplicialEdge_mk.mp he).isSimplicialAdj hdel.isSignedBigraph
  obtain ⟨m, τ, hτ⟩ := hdel.2
  let τ' : Fin m ≃ ↑(G.edgeSet \ {e}) := τ.trans (Set.equivOfEq (deleteEdges_edgeSet G {e}))
  refine ⟨hbip, m + 1, consEdgeEquiv he.mem_edgeSet τ', fun i ↦ ?_⟩
  induction i using Fin.cases with
  | zero => rw [consEdgeEquiv_image_Iio_zero, deleteEdges_empty]; exact he
  | succ i =>
    rw [consEdgeEquiv_image_Iio_succ, ← deleteEdges_deleteEdges]
    change ((G.deleteEdges {e}).deleteEdges _).IsSignedSimplicialEdge (τ' i).val
    simpa [τ'] using hτ i

/-- Every nontrivial chordal signed bigraph possesses at least one signed simplicial edge. -/
theorem IsChordalSignedBigraph.exists_isSignedSimplicialEdge (hG : G.IsChordalSignedBigraph)
    (hne : G.IsNontrivial) : ∃ e, G.IsSignedSimplicialEdge e := by
  obtain ⟨m, σ, hσ⟩ := hG.2; obtain ⟨e₀, he₀⟩ := hne
  have hm : 0 < m := Fin.pos_iff_nonempty.mpr ⟨σ.symm ⟨e₀, he₀⟩⟩
  have h0 := hσ ⟨0, hm⟩
  have hemp : (Subtype.val ∘ σ) '' {j : Fin m | j < ⟨0, hm⟩} = ∅ := by ext x; simp [Fin.lt_def]
  rw [hemp, deleteEdges_empty] at h0; exact ⟨(σ ⟨0, hm⟩).val, h0⟩

end InductionHelpers

/-! ### 5. Hereditary Closure, Forests, Complete Bigraphs, and Sign-Monotonicity -/

section Properties
variable {V W : Type*} {G : SignedSimpleGraph V} {H : SignedSimpleGraph W}

/-- Signed-graph isomorphisms preserve and reflect
`SimpleGraph.SignedSimpleGraph.IsSignedSimplicialAdj`. -/
theorem Iso.isSignedSimplicialAdj_iff (e : H ≃sg G) {u v : W} :
    G.IsSignedSimplicialAdj (e u) (e v) ↔ H.IsSignedSimplicialAdj u v := by
  refine ⟨fun ⟨hadj, h⟩ ↦ ⟨e.map_adj_iff.mp hadj, fun x hx y hy ↦ e.map_posAdj_iff.mp (h
    ⟨e.map_adj_iff.mpr hx.1, fun hxe ↦ hx.2 (e.injective hxe)⟩
    ⟨e.map_adj_iff.mpr hy.1, fun hye ↦ hy.2 (e.injective hye)⟩)⟩,
    fun ⟨hadj, h⟩ ↦ ⟨e.map_adj_iff.mpr hadj, fun x hx y hy ↦ ?_⟩⟩
  have hx' : e.symm x ∈ H.neighborSet v \ {u} :=
    ⟨by simpa [mem_neighborSet] using e.symm.map_adj_iff.mpr hx.1, fun hxs ↦
      hx.2 (Set.mem_singleton_iff.mpr (by rw [← Set.mem_singleton_iff.mp hxs, e.apply_symm_apply]))⟩
  have hy' : e.symm y ∈ H.neighborSet u \ {v} :=
    ⟨by simpa [mem_neighborSet] using e.symm.map_adj_iff.mpr hy.1, fun hys ↦
      hy.2 (Set.mem_singleton_iff.mpr (by rw [← Set.mem_singleton_iff.mp hys, e.apply_symm_apply]))⟩
  simpa using e.map_posAdj_iff.mpr (h hx' hy')

/-- Signed-graph isomorphisms preserve and reflect
`SimpleGraph.SignedSimpleGraph.IsSignedSimplicialEdge`. -/
theorem Iso.isSignedSimplicialEdge_iff (e : H ≃sg G) {a : Sym2 W} :
    G.IsSignedSimplicialEdge (a.map e) ↔ H.IsSignedSimplicialEdge a := by
  induction a using Sym2.ind with | _ u v =>
    rw [Sym2.map_mk, isSignedSimplicialEdge_mk, isSignedSimplicialEdge_mk]
    exact e.isSignedSimplicialAdj_iff

/-- Chordality of signed bigraphs pulls back along any induced signed-graph embedding. -/
theorem Embedding.isChordalSignedBigraph (f : H ↪sg G) (hG : G.IsChordalSignedBigraph) :
    H.IsChordalSignedBigraph := by
  classical
  obtain ⟨⟨c⟩, m, σ, hσ⟩ := hG
  have hinj_map : Function.Injective (Sym2.map f) := fun a b hab ↦ by
    induction a using Sym2.ind with | _ a₁ a₂ =>
      induction b using Sym2.ind with | _ b₁ b₂ =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hab ⊢
        rcases hab with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        exacts [.inl ⟨f.injective h₁, f.injective h₂⟩, .inr ⟨f.injective h₁, f.injective h₂⟩]
  let S : Finset (Fin m) :=
    Finset.univ.filter (fun i ↦ (σ i).val ∈ Set.range (fun e : H.edgeSet ↦ Sym2.map f e.val))
  let n := S.card; let ι : Fin n ↪o Fin m := S.orderEmbOfFin rfl
  have hex_edge (k : Fin n) : ∃ e : H.edgeSet, Sym2.map f e.val = (σ (ι k)).val :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl k)).2
  let toH : Fin n → H.edgeSet := fun k ↦ (hex_edge k).choose
  have htoH (k : Fin n) : Sym2.map f (toH k).val = (σ (ι k)).val := (hex_edge k).choose_spec
  let τ : Fin n ≃ H.edgeSet := Equiv.ofBijective toH
    ⟨fun _ _ heq ↦ ι.injective (σ.injective (Subtype.ext (by rw [← htoH _, ← htoH _, heq]))),
     fun e ↦ by
       have hmem : Sym2.map f e.val ∈ G.edgeSet := by
         rcases e with ⟨e, he⟩; induction e using Sym2.ind; exact f.map_adj_iff.mpr he
       let i := σ.symm ⟨Sym2.map f e.val, hmem⟩
       have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, by simp [i]⟩
       obtain ⟨k, hk⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S rfl).ge hiS)
       exact ⟨k, Subtype.ext (hinj_map (by rw [htoH k, hk]; simp [i]))⟩⟩
  refine ⟨⟨c.comp f.toEmbedding.toHom⟩, n, τ, fun k ↦ ?_⟩
  let i := ι k
  obtain ⟨u, v, huv⟩ : ∃ u v, (τ k).val = s(u, v) := by
    obtain ⟨e, _⟩ := τ k; induction e using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
  rw [huv, isSignedSimplicialEdge_mk]
  have h_prev {a b : W} (hmem : s(a, b) ∈ (Subtype.val ∘ τ) '' {l : Fin n | l < k}) :
      s(f a, f b) ∈ (Subtype.val ∘ σ) '' {j : Fin m | j < i} := by
    obtain ⟨l, hl, hle⟩ := hmem; refine ⟨ι l, ι.strictMono hl, ?_⟩
    dsimp only [Function.comp_apply] at hle; change (σ (ι l)).val = s(f a, f b)
    rw [← htoH l]; change Sym2.map f (τ l).val = s(f a, f b); rw [hle, Sym2.map_mk]
  have h_not_prev {a b : W} (hab : H.Adj a b)
      (hnot : s(a, b) ∉ (Subtype.val ∘ τ) '' {l : Fin n | l < k}) :
      s(f a, f b) ∉ (Subtype.val ∘ σ) '' {j : Fin m | j < i} := by
    rintro ⟨j, hj, hje⟩
    have hjS : j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨s(a, b), hab⟩, by simpa using hje.symm⟩
    obtain ⟨l, rfl⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S rfl).ge hjS)
    change (σ (ι l)).val = s(f a, f b) at hje
    exact hnot ⟨l, ι.lt_iff_lt.mp hj, hinj_map (by
      change Sym2.map f (toH l).val = Sym2.map f s(a, b); rw [htoH l, hje]; rfl)⟩
  have hσi : (G.deleteEdges ((Subtype.val ∘ σ) '' {j : Fin m | j < i})).IsSignedSimplicialAdj
      (f u) (f v) := (hσ i).2 (f u) (f v) (by
    change (σ (ι k)).val = s(f u, f v); rw [← htoH k]
    change Sym2.map f (τ k).val = s(f u, f v); rw [huv, Sym2.map_mk])
  refine ⟨(H.deleteEdges_adj _ _ _).mpr ⟨f.map_adj_iff.mp ((G.deleteEdges_adj _ _ _).mp
      hσi.adj).1, fun hdel ↦ ((G.deleteEdges_adj _ _ _).mp hσi.adj).2 (h_prev hdel)⟩,
    fun x hx y hy ↦ ?_⟩
  have hx_del := (H.deleteEdges_adj _ _ _).mp hx.1; have hy_del := (H.deleteEdges_adj _ _ _).mp hy.1
  obtain ⟨hpos_G, hnot_G⟩ := (G.deleteEdges_posAdj _ _ _).mp (hσi.2
    (x := f x) ⟨(G.deleteEdges_adj _ _ _).mpr ⟨f.map_adj hx_del.1, h_not_prev hx_del.1 hx_del.2⟩,
      fun hfxu ↦ hx.2 (f.injective hfxu)⟩
    (y := f y) ⟨(G.deleteEdges_adj _ _ _).mpr ⟨f.map_adj hy_del.1, h_not_prev hy_del.1 hy_del.2⟩,
      fun hfyv ↦ hy.2 (f.injective hfyv)⟩)
  exact (H.deleteEdges_posAdj _ _ _).mpr ⟨f.map_posAdj_iff.mp hpos_G,
    fun hxy_del ↦ hnot_G (h_prev hxy_del)⟩

/-- Signed-graph isomorphisms preserve and reflect
`SimpleGraph.SignedSimpleGraph.IsChordalSignedBigraph`. -/
theorem Iso.isChordalSignedBigraph_iff (e : H ≃sg G) :
    H.IsChordalSignedBigraph ↔ G.IsChordalSignedBigraph :=
  ⟨fun h ↦ e.symm.toEmbedding.isChordalSignedBigraph h,
    fun h ↦ e.toEmbedding.isChordalSignedBigraph h⟩

/-- Every induced signed subgraph of a chordal signed bigraph is chordal. -/
theorem IsChordalSignedBigraph.induce (hG : G.IsChordalSignedBigraph) (S : Set V) :
    (G.induce S).IsChordalSignedBigraph := (Embedding.induce G S).isChordalSignedBigraph hG

/-- Every nontrivial induced signed subgraph of a chordal signed bigraph contains a signed
simplicial edge. -/
theorem IsChordalSignedBigraph.exists_isSignedSimplicialEdge_induce
    (hG : G.IsChordalSignedBigraph) {S : Set V} (hne : (G.induce S).IsNontrivial) :
    ∃ e, (G.induce S).IsSignedSimplicialEdge e :=
  (hG.induce S).exists_isSignedSimplicialEdge hne

/-- An edge `{u, v}` is signed simplicial whenever at least one endpoint has subsingleton
neighbor set (e.g. degree `1`). -/
theorem isSignedSimplicialAdj_of_neighborSet_subsingleton {u v : V} (hadj : G.Adj u v)
    (hsub : (G.neighborSet u).Subsingleton ∨ (G.neighborSet v).Subsingleton) :
    G.IsSignedSimplicialAdj u v := ⟨hadj, fun _ hx _ hy ↦
  hsub.elim (fun hsu ↦ absurd (hsu hy.1 hadj) hy.2) (fun hsv ↦ absurd (hsv hx.1 hadj.symm) hx.2)⟩

/-- Every edge incident to a degree-`1` vertex is signed simplicial. -/
theorem isSignedSimplicialAdj_of_degree_eq_one {u v : V}
    [Fintype ↑(G.toSimpleGraph.neighborSet u)] [Fintype ↑(G.toSimpleGraph.neighborSet v)]
    (hadj : G.Adj u v) (hdeg : G.toSimpleGraph.degree u = 1 ∨ G.toSimpleGraph.degree v = 1) :
    G.IsSignedSimplicialAdj u v := by
  apply isSignedSimplicialAdj_of_neighborSet_subsingleton hadj
  have sub_of_deg {z : V} [Fintype ↑(G.toSimpleGraph.neighborSet z)]
      (hz : G.toSimpleGraph.degree z = 1) : (G.neighborSet z).Subsingleton := fun a ha b hb ↦
    Finset.card_le_one.mp (by simpa [SimpleGraph.card_neighborFinset_eq_degree] using hz.le)
      a ((G.toSimpleGraph.mem_neighborFinset z a).mpr ha)
      b ((G.toSimpleGraph.mem_neighborFinset z b).mpr hb)
  exact hdeg.imp sub_of_deg sub_of_deg

/-- Every finite signed forest (`G.toSimpleGraph.IsAcyclic`) is a chordal signed bigraph
regardless of edge signs. -/
theorem isChordalSignedBigraph_of_isAcyclic [Finite V] (hF : G.toSimpleGraph.IsAcyclic) :
    G.IsChordalSignedBigraph := by
  classical
  suffices h : ∀ (n : ℕ) (H : SignedSimpleGraph V),
      H.edgeSet.ncard = n → H.toSimpleGraph.IsAcyclic → H.IsChordalSignedBigraph from
    h G.edgeSet.ncard G rfl hF
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hcard hacyc
    by_cases hemp : H.edgeSet = ∅
    · have : IsEmpty ↑H.edgeSet := ⟨fun ⟨e, he⟩ ↦ by rw [hemp] at he; exact he⟩
      exact ⟨hacyc.isBipartite, 0, Equiv.equivOfIsEmpty _ _, fun i ↦ Fin.elim0 i⟩
    · obtain ⟨e₀, he₀⟩ := Set.ne_empty_iff_nonempty.mp hemp
      have hne_V : Nonempty V := by induction e₀ using Sym2.ind with | _ a _ => exact ⟨a⟩
      obtain ⟨u, v, p, hp, hmax⟩ :=
        SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H.toSimpleGraph
      have hnil : ¬ p.Nil := by
        induction e₀ using Sym2.ind with | _ a b =>
          have hab : H.toSimpleGraph.Adj a b := he₀
          have hle := hmax a b (.cons hab .nil)
            (SimpleGraph.Walk.IsPath.nil.cons (by simpa using hab.ne))
          rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
          exact SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)
      let w := p.penultimate; have hadj : H.Adj w v := p.adj_penultimate hnil
      have hsub : (H.neighborSet v).Subsingleton := fun a ha b hb ↦ by
        have hmem_w : ∀ z, H.Adj v z → z = w := fun z hz ↦ by
          have hz' : H.toSimpleGraph.Adj v z := hz
          by_cases hzs : z ∈ p.support
          · exact hacyc.eq_penultimate_of_adj_end hp hz' hzs
          · have hle := hmax u z (p.concat hz') (hp.concat hzs hz')
            rw [SimpleGraph.Walk.length_concat] at hle; omega
        exact (hmem_w a ha).trans (hmem_w b hb).symm
      have hsim : H.IsSignedSimplicialEdge s(w, v) := isSignedSimplicialEdge_mk.mpr
        (isSignedSimplicialAdj_of_neighborSet_subsingleton hadj (Or.inr hsub))
      have hdel_card : (H.deleteEdges {s(w, v)}).edgeSet.ncard < n := by
        rw [← hcard, deleteEdges_edgeSet]
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun hsub_e ↦ (hsub_e hadj).2 rfl⟩
          (Set.toFinite _)
      exact IsChordalSignedBigraph.of_deleteEdges_singleton hsim
        (ih _ hdel_card (H.deleteEdges {s(w, v)}) rfl (hacyc.anti (SimpleGraph.deleteEdges_le _)))

/-- Every finite complete signed bigraph possessing at least one signed simplicial edge is a
chordal signed bigraph. -/
theorem isChordalSignedBigraph_of_isCompleteBetween_of_exists_isSignedSimplicialEdge
    [Finite V] {X Y : Set V} (hbip : G.IsSignedBigraphWith X Y) (_huniv : X ∪ Y = Set.univ)
    (hcomp : G.toSimpleGraph.IsCompleteBetween X Y) (hex : ∃ e, G.IsSignedSimplicialEdge e) :
    G.IsChordalSignedBigraph := by
  classical
  have := Fintype.ofFinite V; obtain ⟨e₀, he₀⟩ := hex
  obtain ⟨u₀, v₀, huv₀⟩ : ∃ u v, e₀ = s(u, v) ∧ u ∈ X ∧ v ∈ Y := by
    induction e₀ using Sym2.ind with | _ a b =>
      rcases hbip.mem_of_adj (isSignedSimplicialEdge_mk.mp he₀).adj with ⟨ha, hb⟩ | ⟨ha, hb⟩
      exacts [⟨a, b, rfl, ha, hb⟩, ⟨b, a, Sym2.eq_swap, hb, ha⟩]
  have hsim0 : G.IsSignedSimplicialAdj u₀ v₀ := he₀.2 u₀ v₀ huv₀.1
  have hpos_cross : ∀ ⦃x y : V⦄, x ∈ X \ {u₀} → y ∈ Y \ {v₀} → G.PosAdj x y := fun x y hx hy ↦
    hsim0.2 ⟨(hcomp hx.1 huv₀.2.2).symm, hx.2⟩ ⟨hcomp huv₀.2.1 hy.1, hy.2⟩
  let α := Fintype.card X; let β := Fintype.card Y
  let ex0 := Fintype.equivFin X; let ey0 := Fintype.equivFin Y
  have hα : 0 < α := Fintype.card_pos_iff.mpr ⟨⟨u₀, huv₀.2.1⟩⟩
  have hβ : 0 < β := Fintype.card_pos_iff.mpr ⟨⟨v₀, huv₀.2.2⟩⟩
  let x : Fin α ≃ X := (Equiv.swap ⟨0, hα⟩ (ex0 ⟨u₀, huv₀.2.1⟩)).trans ex0.symm
  let y : Fin β ≃ Y := (Equiv.swap ⟨0, hβ⟩ (ey0 ⟨v₀, huv₀.2.2⟩)).trans ey0.symm
  have hx0 : (x ⟨0, hα⟩).val = u₀ := by simp [x]
  have hy0 : (y ⟨0, hβ⟩).val = v₀ := by simp [y]
  have hidx_lt {p q : Fin α × Fin β} :
      finProdFinEquiv p < finProdFinEquiv q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 := by
    change p.2.val + β * p.1.val < q.2.val + β * q.1.val ↔ _
    constructor
    · intro hlt; by_cases hpq : p.1.val < q.1.val; exacts [.inl hpq, by
        by_cases hqp : q.1.val < p.1.val
        · have : β * q.1.val + β ≤ β * p.1.val := by nlinarith
          have := p.2.isLt; have := q.2.isLt; omega
        · have heq : p.1 = q.1 := Fin.ext (by omega)
          refine .inr ⟨heq, ?_⟩; rw [heq] at hlt; omega]
    · rintro (hlt | ⟨heq, hlt⟩)
      · have hmul : β * (p.1.val + 1) ≤ β * q.1.val := Nat.mul_le_mul_left _ hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul; have := p.2.isLt; have := q.2.isLt; omega
      · rw [heq]; change p.2.val < q.2.val at hlt; omega
  let edgeFun : Fin α × Fin β → G.edgeSet := fun p ↦
    ⟨s((x p.1).val, (y p.2).val), hcomp (x p.1).property (y p.2).property⟩
  have hedge_inj : Function.Injective edgeFun := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
      (fun ⟨ha, hb⟩ ↦ Prod.ext (x.injective (Subtype.ext ha)) (y.injective (Subtype.ext hb)))
      (fun ⟨ha, _⟩ ↦ absurd (ha ▸ (x a₁).property) (Set.disjoint_right.mp hbip.disjoint
          (y b₂).property))
  have hedge_surj : Function.Surjective edgeFun := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.ind with | _ a b =>
      rcases hbip.mem_of_adj he with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨(x.symm ⟨a, ha⟩, y.symm ⟨b, hb⟩), Subtype.ext (by simp [edgeFun])⟩
      · exact ⟨(x.symm ⟨b, hb⟩, y.symm ⟨a, ha⟩),
          Subtype.ext (by simp only [edgeFun, Equiv.apply_symm_apply]; exact Sym2.eq_swap)⟩
  let σ : Fin (α * β) ≃ G.edgeSet :=
    finProdFinEquiv.symm.trans (Equiv.ofBijective edgeFun ⟨hedge_inj, hedge_surj⟩)
  refine ⟨hbip.isSignedBigraph, α * β, σ, fun k ↦ ?_⟩
  let p := finProdFinEquiv.symm k
  have hpk : finProdFinEquiv p = k := finProdFinEquiv.apply_symm_apply k
  have hσk : (σ k).val = s((x p.1).val, (y p.2).val) := rfl
  rw [hσk, isSignedSimplicialEdge_mk]
  by_cases hp0 : p = (⟨0, hα⟩, ⟨0, hβ⟩)
  · have hk0 : k = ⟨0, Nat.mul_pos hα hβ⟩ := hpk.symm.trans (Fin.ext (by simp [hp0]))
    have hemp : (Subtype.val ∘ σ) '' {j : Fin (α * β) | j < k} = ∅ := by
      ext z; simp [hk0, Fin.lt_def]
    rw [hemp, deleteEdges_empty, hp0, hx0, hy0]; exact hsim0
  · have hk_self :
        s((x p.1).val, (y p.2).val) ∉ (Subtype.val ∘ σ) '' {j : Fin (α * β) | j < k} := by
      rintro ⟨j, hj, hje⟩; have hjk : j < k := hj
      have heqj : p = finProdFinEquiv.symm j :=
        hedge_inj (Subtype.ext (by change (σ k).val = (σ j).val; rw [hσk]; exact hje.symm))
      exact hjk.ne (by rw [← hpk, heqj, finProdFinEquiv.apply_symm_apply])
    refine ⟨(G.deleteEdges_adj _ _ _).mpr ⟨hcomp (x p.1).property (y p.2).property, hk_self⟩,
      fun a ha b hb ↦ ?_⟩
    have ha_del := (G.deleteEdges_adj _ _ _).mp ha.1
    have hb_del := (G.deleteEdges_adj _ _ _).mp hb.1
    have haX := hbip.mem_of_mem_adj' (y p.2).property ha_del.1.symm
    have hbY := hbip.mem_of_mem_adj (x p.1).property hb_del.1
    let i' := x.symm ⟨a, haX⟩; let j' := y.symm ⟨b, hbY⟩
    have hi'_val : (x i').val = a := by simp [i']
    have hj'_val : (y j').val = b := by simp [j']
    have hlt_i : p.1 < i' := by
      by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
      · exact ha.2 (hi'_val.symm.trans (congrArg (Subtype.val ∘ x) heq))
      · refine ha_del.2 ⟨finProdFinEquiv (i', p.2), hpk ▸ hidx_lt.mpr (.inl hlt), ?_⟩
        change (edgeFun (finProdFinEquiv.symm (finProdFinEquiv (i', p.2)))).val = s((y p.2).val, a)
        rw [finProdFinEquiv.symm_apply_apply]; dsimp only [edgeFun]
        rw [hi'_val]; exact Sym2.eq_swap
    have hlt_j : p.2 < j' := by
      by_contra hle; push Not at hle; rcases eq_or_lt_of_le hle with heq | hlt
      · exact hb.2 (hj'_val.symm.trans (congrArg (Subtype.val ∘ y) heq))
      · refine hb_del.2 ⟨finProdFinEquiv (p.1, j'), hpk ▸ hidx_lt.mpr (.inr ⟨rfl, hlt⟩), ?_⟩
        change (edgeFun (finProdFinEquiv.symm (finProdFinEquiv (p.1, j')))).val = s((x p.1).val, b)
        rw [finProdFinEquiv.symm_apply_apply]; dsimp only [edgeFun]; rw [hj'_val]
    have ha_ne0 : a ≠ u₀ := fun heq ↦ Nat.not_lt_zero p.1.val (Fin.lt_def.mp
      (hlt_i.trans_eq (x.injective (Subtype.ext (hi'_val.trans (heq.trans hx0.symm))))))
    have hb_ne0 : b ≠ v₀ := fun heq ↦ Nat.not_lt_zero p.2.val (Fin.lt_def.mp
      (hlt_j.trans_eq (y.injective (Subtype.ext (hj'_val.trans (heq.trans hy0.symm))))))
    refine (G.deleteEdges_posAdj _ _ _).mpr ⟨hpos_cross ⟨haX, ha_ne0⟩ ⟨hbY, hb_ne0⟩, ?_⟩
    rintro ⟨j, hj, hje⟩
    have hj_eq : finProdFinEquiv.symm j = (i', j') := hedge_inj (Subtype.ext (by
      change (σ j).val = s((x i').val, (y j').val); rw [hi'_val, hj'_val]; exact hje))
    have hj_lt : finProdFinEquiv (i', j') < finProdFinEquiv p := by
      have : finProdFinEquiv (i', j') < k := by
        rw [← hj_eq, finProdFinEquiv.apply_symm_apply]; exact hj
      rwa [← hpk] at this
    rcases hidx_lt.mp hj_lt with h1 | ⟨h1, _⟩; exacts [(hlt_i.trans h1).false, hlt_i.ne h1.symm]

/-- Specialization of `isChordalSignedBigraph_of_isCompleteBetween_of_exists_isSignedSimplicialEdge`
to signed graphs with underlying graph `completeBipartiteGraph α β`. -/
theorem isChordalSignedBigraph_of_toSimpleGraph_eq_completeBipartiteGraph {α β : Type*}
    [Finite α] [Finite β] {G : SignedSimpleGraph (α ⊕ β)}
    (hG : G.toSimpleGraph = completeBipartiteGraph α β)
    (hex : ∃ e, G.IsSignedSimplicialEdge e) : G.IsChordalSignedBigraph :=
  isChordalSignedBigraph_of_isCompleteBetween_of_exists_isSignedSimplicialEdge
    (by rw [isSignedBigraphWith_iff, hG]
        exact SimpleGraph.IsBipartiteWith.completeBipartiteGraph α β)
    (by ext z; cases z <;> simp)
    (by rw [hG]; exact SimpleGraph.IsCompleteBetween.completeBipartiteGraph α β) hex

/-- Negative benchmark: the all-negative `4`-cycle `allNeg (completeBipartiteGraph (Fin 2) (Fin 2))`
has no signed simplicial edge. -/
theorem not_isSignedSimplicialEdge_allNeg_completeBipartite_fin2 (e : Sym2 (Fin 2 ⊕ Fin 2)) :
    ¬ (allNeg (completeBipartiteGraph (Fin 2) (Fin 2))).IsSignedSimplicialEdge e := by
  induction e using Sym2.ind with | _ u v =>
    rw [isSignedSimplicialEdge_mk]; intro hsim; have hadj := hsim.adj
    have fin2_ne (c : Fin 2) : 1 - c ≠ c := fun h ↦ by
      have := c.isLt
      rcases (by omega : c.val = 0 ∨ c.val = 1) with h0 | h1
      · have h0' : c = 0 := Fin.ext h0; subst h0'; exact absurd h (by decide)
      · have h1' : c = 1 := Fin.ext h1; subst h1'; exact absurd h (by decide)
    rcases u with a | a <;> rcases v with b | b
    · simp at hadj
    · exact allNeg_posAdj (completeBipartiteGraph (Fin 2) (Fin 2)) (.inl (1 - a)) (.inr (1 - b))
        (hsim.2 ⟨by simp, fun h ↦ fin2_ne a (Sum.inl.inj h)⟩
          ⟨by simp, fun h ↦ fin2_ne b (Sum.inr.inj h)⟩)
    · exact allNeg_posAdj (completeBipartiteGraph (Fin 2) (Fin 2)) (.inr (1 - a)) (.inl (1 - b))
        (hsim.2 ⟨by simp, fun h ↦ fin2_ne a (Sum.inr.inj h)⟩
          ⟨by simp, fun h ↦ fin2_ne b (Sum.inl.inj h)⟩)
    · simp at hadj

/-- Negative benchmark: the all-negative `4`-cycle `allNeg (completeBipartiteGraph (Fin 2) (Fin 2))`
is not a chordal signed bigraph. -/
theorem not_isChordalSignedBigraph_allNeg_completeBipartite_fin2 :
    ¬ (allNeg (completeBipartiteGraph (Fin 2) (Fin 2))).IsChordalSignedBigraph := fun h ↦
  let ⟨e, he⟩ := h.exists_isSignedSimplicialEdge (isNontrivial_iff.mpr ⟨.inl 0, .inr 0, by simp⟩)
  not_isSignedSimplicialEdge_allNeg_completeBipartite_fin2 e he

/-- Two sign-comparable signed graphs have equal edge sets. -/
theorem SignLE.edgeSet_eq {G G' : SignedSimpleGraph V} (h : G.SignLE G') : G.edgeSet = G'.edgeSet :=
  congrArg SimpleGraph.edgeSet (signLE_iff.mp h).1

/-- Sign strengthening preserves signed simplicial adjacency. -/
theorem SignLE.isSignedSimplicialAdj {G G' : SignedSimpleGraph V} (h : G.SignLE G') {u v : V}
    (hs : G.IsSignedSimplicialAdj u v) : G'.IsSignedSimplicialAdj u v := by
  have heq := (signLE_iff.mp h).1
  refine ⟨by rw [adj_def, ← heq]; exact hs.1, fun x hx y hy ↦ (signLE_iff.mp h).2 (hs.2 ?_ ?_)⟩
  exacts [by simpa [neighborSet_def, heq] using hx, by simpa [neighborSet_def, heq] using hy]

/-- Sign strengthening preserves signed simplicial edges. -/
theorem SignLE.isSignedSimplicialEdge {G G' : SignedSimpleGraph V} (h : G.SignLE G') {e : Sym2 V}
    (hs : G.IsSignedSimplicialEdge e) : G'.IsSignedSimplicialEdge e :=
  ⟨by rw [← h.edgeSet_eq]; exact hs.1, fun u v he ↦ h.isSignedSimplicialAdj (hs.2 u v he)⟩

/-- Sign strengthening preserves signed edge-without-vertex elimination orderings. -/
theorem SignLE.isSignedEdgeElimination {G G' : SignedSimpleGraph V} (h : G.SignLE G') {m : ℕ}
    {σ : Fin m ≃ G.edgeSet} (hσ : G.IsSignedEdgeElimination σ) :
    G'.IsSignedEdgeElimination (σ.trans (Set.equivOfEq h.edgeSet_eq)) := by
  intro i
  have hset : (Subtype.val ∘ (σ.trans (Set.equivOfEq h.edgeSet_eq))) '' {j : Fin m | j < i} =
      (Subtype.val ∘ σ) '' {j : Fin m | j < i} := by
    ext x; exact ⟨fun ⟨j, hj, hje⟩ ↦ ⟨j, hj, hje⟩, fun ⟨j, hj, hje⟩ ↦ ⟨j, hj, hje⟩⟩
  rw [hset]; exact (h.deleteEdges _).isSignedSimplicialEdge (hσ i)

/-- Sign strengthening preserves chordality of signed bigraphs. -/
theorem SignLE.isChordalSignedBigraph {G G' : SignedSimpleGraph V} (h : G.SignLE G')
    (hG : G.IsChordalSignedBigraph) : G'.IsChordalSignedBigraph :=
  ⟨by rw [isSignedBigraph_iff, ← (signLE_iff.mp h).1]; exact hG.1,
    let ⟨m, σ, hσ⟩ := hG.2; ⟨m, _, h.isSignedEdgeElimination hσ⟩⟩

/-- Every chordal signed bigraph has a classical edge-without-vertex elimination ordering on its
underlying simple graph. -/
theorem IsChordalSignedBigraph.hasEdgeElimination (hG : G.IsChordalSignedBigraph) :
    G.toSimpleGraph.HasEdgeElimination :=
  let ⟨m, σ, hσ⟩ := hG.2; ⟨m, σ, fun i ↦ (hσ i).isSimplicialEdge⟩

private lemma cycleGraph_adj_iff_nat {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔
      b.val = a.val + 1 ∨ a.val = b.val + 1 ∨
        (a.val = 0 ∧ b.val = n - 1) ∨ (b.val = 0 ∧ a.val = n - 1) := by
  rw [SimpleGraph.cycleGraph_adj']; have ha := a.isLt; have hb := b.isLt
  constructor
  · rintro (h | h)
    · rcases le_or_gt b a with hle | hlt
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; omega
    · rcases le_or_gt a b with hle | hlt
      · rw [Fin.sub_val_of_le hle] at h; omega
      · rw [Fin.coe_sub_iff_lt.mpr hlt] at h; omega
  · rintro (h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · right; rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    · left; rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    · left; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
    · right; rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega

private lemma cycleGraph_not_isSimplicialAdj {n : ℕ} (hn : 5 ≤ n) (u v : Fin n) :
    ¬ (SimpleGraph.cycleGraph n).IsSimplicialAdj u v := by
  intro hsim
  have hadj := (cycleGraph_adj_iff_nat (by omega) u v).mp hsim.adj
  wlog hvu : v.val = u.val + 1 ∨ (u.val = n - 1 ∧ v.val = 0) generalizing u v
  · rcases hadj with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (.inl h) hvu
    · exact this v u hsim.symm ((cycleGraph_adj_iff_nat (by omega) v u).mp hsim.adj.symm) (.inl h)
    · exact this v u hsim.symm ((cycleGraph_adj_iff_nat (by omega) v u).mp hsim.adj.symm)
        (.inr ⟨h2, h1⟩)
    · exact absurd (.inr ⟨h2, h1⟩) hvu
  let x : Fin n := if hv : v.val + 1 < n then ⟨v.val + 1, hv⟩ else ⟨0, by omega⟩
  let y : Fin n := if hu : 0 < u.val then ⟨u.val - 1, by omega⟩ else ⟨n - 1, by omega⟩
  have hx_val : (v.val + 1 < n ∧ x.val = v.val + 1) ∨ (v.val = n - 1 ∧ x.val = 0) := by
    dsimp [x]; split_ifs with hv; exacts [.inl ⟨hv, rfl⟩, have := v.isLt; .inr ⟨by omega, rfl⟩]
  have hy_val : (0 < u.val ∧ y.val = u.val - 1) ∨ (u.val = 0 ∧ y.val = n - 1) := by
    dsimp [y]; split_ifs with hu; exacts [.inl ⟨hu, rfl⟩, have := u.isLt; .inr ⟨by omega, rfl⟩]
  have hx_mem : x ∈ (SimpleGraph.cycleGraph n).neighborSet v \ {u} := by
    refine ⟨(cycleGraph_adj_iff_nat (by omega) v x).mpr ?_, fun h ↦ ?_⟩
    · rcases hx_val with ⟨_, hx1⟩ | ⟨hv1, hx1⟩; exacts [.inl hx1, .inr (.inr (.inr ⟨hx1, hv1⟩))]
    · have := congrArg Fin.val h
      rcases hvu with h1 | ⟨h1, h2⟩ <;> rcases hx_val with ⟨_, hx1⟩ | ⟨hv1, hx1⟩ <;> omega
  have hy_mem : y ∈ (SimpleGraph.cycleGraph n).neighborSet u \ {v} := by
    refine ⟨(cycleGraph_adj_iff_nat (by omega) u y).mpr ?_, fun h ↦ ?_⟩
    · rcases hy_val with ⟨_, hy1⟩ | ⟨hu1, hy1⟩
      exacts [.inr (.inl (by omega)), .inr (.inr (.inl ⟨hu1, hy1⟩))]
    · have := congrArg Fin.val h
      rcases hvu with h1 | ⟨h1, h2⟩ <;> rcases hy_val with ⟨_, hy1⟩ | ⟨hu1, hy1⟩ <;> omega
  have hxy := (cycleGraph_adj_iff_nat (by omega) x y).mp (hsim.2 hx_mem hy_mem)
  rcases hvu with h1 | ⟨h1, h2⟩ <;> rcases hx_val with ⟨_, hx1⟩ | ⟨hv1, hx1⟩ <;>
    rcases hy_val with ⟨_, hy1⟩ | ⟨hu1, hy1⟩ <;> omega

/-- No chordal signed bigraph contains an induced even cycle `cycleGraph (2 * k)` for `k ≥ 3`. -/
theorem IsChordalSignedBigraph.isEmpty_cycleGraph_even (hG : G.IsChordalSignedBigraph)
    (k : ℕ) (hk : 3 ≤ k) : IsEmpty (SimpleGraph.cycleGraph (2 * k) ↪g G.toSimpleGraph) := by
  refine ⟨fun f ↦ ?_⟩
  let f_sg : allPos (SimpleGraph.cycleGraph (2 * k)) ↪sg allPos G.toSimpleGraph :=
    ⟨f, fun {_ _} ↦ by rw [allPos_posAdj, allPos_posAdj]; exact f.map_adj_iff⟩
  have hc_pos : (allPos (SimpleGraph.cycleGraph (2 * k))).IsChordalSignedBigraph :=
    f_sg.isChordalSignedBigraph (G.signLE_allPos.isChordalSignedBigraph hG)
  have h01 : (SimpleGraph.cycleGraph (2 * k)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']; right
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp))]; simp
  obtain ⟨e, he⟩ := hc_pos.exists_isSignedSimplicialEdge
    (isNontrivial_iff.mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩, h01⟩)
  induction e using Sym2.ind with | _ u v =>
    exact cycleGraph_not_isSimplicialAdj (by omega) u v
      ((isSignedSimplicialEdge_allPos_iff _ _).mp he |> SimpleGraph.isSimplicialEdge_mk.mp)

/-- For any bipartite simple graph `H`, the all-positive signed graph `allPos H` is a chordal
signed bigraph iff `H` admits a classical perfect edge-without-vertex elimination ordering. -/
theorem isChordalSignedBigraph_allPos_iff {H : SimpleGraph V} (hH : H.IsBipartite) :
    (allPos H).IsChordalSignedBigraph ↔ H.HasEdgeElimination :=
  ⟨fun h ↦ h.hasEdgeElimination, fun ⟨m, σ, hσ⟩ ↦
    ⟨hH, m, σ, fun i ↦ (isSignedSimplicialEdge_allPos_iff _ _).mpr (hσ i)⟩⟩

end Properties

end SimpleGraph.SignedSimpleGraph
