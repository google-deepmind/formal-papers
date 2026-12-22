module

public import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking

/-!
# Cyclic Edge Cuts and Cyclic Edge Connectivity

This module develops cyclic edge cuts and the cyclic edge connectivity invariant
$\lambda_c(G) \in \mathbb{N} \cup \{\infty\}$ for canonical simple graphs `SimpleGraph V`:

1. **Cyclic edge cuts (`SimpleGraph.IsCyclicEdgeCut`)**: edge subsets `F ⊆ G.edgeSet` such that
   `G.deleteEdges F` has at least two distinct connected components that each fail to be acyclic,
   equivalently `G.deleteEdges F` contains two cycles in distinct connected components. Includes
   definitional/iff APIs, isomorphism invariance, and vanishing on subsingletons and acyclic
   graphs.
2. **Cyclic edge connectivity (`SimpleGraph.cyclicEdgeConnectivity`)**: the infimum in `ℕ∞` of
   `F.encard` over all cyclic edge cuts `F` of `G` (taking value `⊤` when no cyclic edge cut
   exists or all cyclic edge cuts are infinite), with upper-bound and threshold characterizations,
   finiteness equivalence, the unconditional bound
   `G.edgeConnectivity ≤ G.cyclicEdgeConnectivity`, isomorphism invariance, and `⊤` evaluation on
   subsingletons, `⊥`, and acyclic graphs.
3. **Finite order and degree criteria**: establishes `3 ≤ Nat.card V` for non-acyclic finite
   graphs, `6 ≤ Fintype.card V` for finite graphs admitting a cyclic edge cut (whence
   `G.cyclicEdgeConnectivity = ⊤` for `Fintype.card V ≤ 5`), `¬ H.IsAcyclic` for nonempty finite
   graphs of minimum degree at least `2`, and the cut criterion showing that
   `G.edgeBoundaryFinset S` is a cyclic edge cut whenever `S` and `Sᶜ` are nonempty and both
   induced subgraphs `G[S]` and `G[Sᶜ]` have minimum degree at least `2`.
4. **Concrete non-vacuity and sharpness witnesses**: verifies `cyclicEdgeConnectivity = ⊤` on `K₄`,
   `pathGraph 4`, and `cycleGraph 4` (contrasting `edgeConnectivity = 2`), constructs the barbell
   graph `SimpleGraph.twoTrianglesBridge` on `Fin 6` proving connectedness and
   `edgeConnectivity = cyclicEdgeConnectivity = 1`, and proves `cyclicEdgeConnectivity = 9` on
   `K₆` (contrasting `edgeConnectivity = 5`).

## Main declarations

- `SimpleGraph.IsCyclicEdgeCut`, `SimpleGraph.isCyclicEdgeCut_def`,
  `SimpleGraph.isCyclicEdgeCut_iff`, `SimpleGraph.IsCyclicEdgeCut.subset_edgeSet`,
  `SimpleGraph.IsCyclicEdgeCut.nontrivial`, `SimpleGraph.isCyclicEdgeCut_iff_exists_isCycle`,
  `SimpleGraph.not_isCyclicEdgeCut_of_subsingleton`, `SimpleGraph.IsAcyclic.not_isCyclicEdgeCut`,
  `SimpleGraph.not_isCyclicEdgeCut_bot`, `SimpleGraph.Iso.isCyclicEdgeCut_iff`.
- `SimpleGraph.cyclicEdgeConnectivity`, `SimpleGraph.cyclicEdgeConnectivity_def`,
  `SimpleGraph.cyclicEdgeConnectivity_le_of_isCyclicEdgeCut`,
  `SimpleGraph.cyclicEdgeConnectivity_le_card_of_isCyclicEdgeCut`,
  `SimpleGraph.le_cyclicEdgeConnectivity_iff`,
  `SimpleGraph.cyclicEdgeConnectivity_lt_top_iff_exists`,
  `SimpleGraph.edgeConnectivity_le_cyclicEdgeConnectivity`,
  `SimpleGraph.Iso.cyclicEdgeConnectivity_eq`,
  `SimpleGraph.IsAcyclic.cyclicEdgeConnectivity_eq_top`,
  `SimpleGraph.cyclicEdgeConnectivity_eq_top_of_subsingleton`,
  `SimpleGraph.cyclicEdgeConnectivity_bot`.
- `SimpleGraph.three_le_natCard_of_not_isAcyclic`, `SimpleGraph.six_le_card_of_isCyclicEdgeCut`,
  `SimpleGraph.cyclicEdgeConnectivity_eq_top_of_card_le_five`,
  `SimpleGraph.not_isAcyclic_of_two_le_degree`,
  `SimpleGraph.isCyclicEdgeCut_edgeBoundaryFinset_of_two_le_degree`,
  `SimpleGraph.cyclicEdgeConnectivity_le_card_edgeBoundaryFinset`.
- `SimpleGraph.cyclicEdgeConnectivity_top_fin_four`,
  `SimpleGraph.cyclicEdgeConnectivity_pathGraph_four`,
  `SimpleGraph.cyclicEdgeConnectivity_cycleGraph_four`,
  `SimpleGraph.edgeConnectivity_cycleGraph_four_eq_two`, `SimpleGraph.twoTrianglesBridge`,
  `SimpleGraph.twoTrianglesBridge_def`, `SimpleGraph.twoTrianglesBridge_adj`,
  `SimpleGraph.connected_twoTrianglesBridge`, `SimpleGraph.edgeConnectivity_twoTrianglesBridge`,
  `SimpleGraph.cyclicEdgeConnectivity_twoTrianglesBridge`,
  `SimpleGraph.edgeConnectivity_top_fin_six`,
  `SimpleGraph.cyclicEdgeConnectivity_top_fin_six`.

## References

* Michael Haythorpe, Alex Newcombe, *Constructing Families of Cospectral Regular Graphs*,
  arXiv:2110.04985 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Cyclic Edge Cuts -/

section CyclicEdgeCut

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {F : Set (Sym2 V)}

/-- An edge subset `F : Set (Sym2 V)` is a *cyclic edge cut* of `G` if `F ⊆ G.edgeSet` and
`G.deleteEdges F` has two distinct connected components that are each non-acyclic (each contains a
cycle). -/
@[expose]
def IsCyclicEdgeCut (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧
    ∃ c₁ c₂ : (G.deleteEdges F).ConnectedComponent, c₁ ≠ c₂ ∧
      ¬ ((G.deleteEdges F).induce c₁.supp).IsAcyclic ∧
      ¬ ((G.deleteEdges F).induce c₂.supp).IsAcyclic

/-- Definitional expansion of `SimpleGraph.IsCyclicEdgeCut`. -/
theorem isCyclicEdgeCut_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.IsCyclicEdgeCut F =
      (F ⊆ G.edgeSet ∧
        ∃ c₁ c₂ : (G.deleteEdges F).ConnectedComponent, c₁ ≠ c₂ ∧
          ¬ ((G.deleteEdges F).induce c₁.supp).IsAcyclic ∧
          ¬ ((G.deleteEdges F).induce c₂.supp).IsAcyclic) := rfl

/-- Characterization of `SimpleGraph.IsCyclicEdgeCut`. -/
theorem isCyclicEdgeCut_iff {G : SimpleGraph V} {F : Set (Sym2 V)} :
    G.IsCyclicEdgeCut F ↔
      F ⊆ G.edgeSet ∧
        ∃ c₁ c₂ : (G.deleteEdges F).ConnectedComponent, c₁ ≠ c₂ ∧
          ¬ ((G.deleteEdges F).induce c₁.supp).IsAcyclic ∧
          ¬ ((G.deleteEdges F).induce c₂.supp).IsAcyclic := Iff.rfl

/-- Every cyclic edge cut of `G` is a subset of `G.edgeSet`. -/
theorem IsCyclicEdgeCut.subset_edgeSet (hF : G.IsCyclicEdgeCut F) : F ⊆ G.edgeSet :=
  hF.1

/-- Any graph admitting a cyclic edge cut has at least two vertices. -/
theorem IsCyclicEdgeCut.nontrivial (hF : G.IsCyclicEdgeCut F) : Nontrivial V := by
  obtain ⟨_, c₁, c₂, hne, _, _⟩ := hF
  obtain ⟨u, hu⟩ := c₁.exists_rep
  obtain ⟨v, hv⟩ := c₂.exists_rep
  exact ⟨⟨u, v, fun huv ↦ hne (hu.symm.trans ((congrArg _ huv).trans hv))⟩⟩

private lemma not_isAcyclic_induce_connectedComponent_of_isCycle {D : SimpleGraph V} {u : V}
    {p : D.Walk u u} (hp : p.IsCycle) :
    ¬ (D.induce (D.connectedComponentMk u).supp).IsAcyclic := by
  have hsupp : ∀ x ∈ p.support, x ∈ (D.connectedComponentMk u).supp := fun x hx ↦
    ConnectedComponent.sound (Walk.reachable_of_mem_support p.start_mem_support hx).symm
  refine not_isAcyclic_iff_exists_isCycle.mpr
    ⟨⟨u, rfl⟩, p.induce (D.connectedComponentMk u).supp hsupp, ?_⟩
  refine (Walk.isCycle_map_iff_of_injective Subtype.val_injective
    (f := (Embedding.induce (D.connectedComponentMk u).supp).toHom)).mp ?_
  simpa using hp

/-- An edge set `F` is a cyclic edge cut of `G` if and only if `F ⊆ G.edgeSet` and
`G.deleteEdges F` contains two cycles whose base vertices are unreachable from each other in
`G.deleteEdges F`. -/
theorem isCyclicEdgeCut_iff_exists_isCycle {G : SimpleGraph V} {F : Set (Sym2 V)} :
    G.IsCyclicEdgeCut F ↔
      F ⊆ G.edgeSet ∧
        ∃ (u v : V) (p : (G.deleteEdges F).Walk u u) (q : (G.deleteEdges F).Walk v v),
          p.IsCycle ∧ q.IsCycle ∧ ¬ (G.deleteEdges F).Reachable u v := by
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c₁, c₂, hne, hcyc₁, hcyc₂⟩
    obtain ⟨⟨u, hu⟩, p', hp'⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc₁
    obtain ⟨⟨v, hv⟩, q', hq'⟩ := not_isAcyclic_iff_exists_isCycle.mp hcyc₂
    refine ⟨u, v, p'.map (Embedding.induce _).toHom, q'.map (Embedding.induce _).toHom,
      hp'.map Subtype.val_injective, hq'.map Subtype.val_injective, fun hreach ↦ hne ?_⟩
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    exact hu.symm.trans ((ConnectedComponent.sound hreach).trans hv)
  · rintro ⟨u, v, p, q, hp, hq, hnr⟩
    exact ⟨(G.deleteEdges F).connectedComponentMk u, (G.deleteEdges F).connectedComponentMk v,
      fun heq ↦ hnr (ConnectedComponent.exact heq),
      not_isAcyclic_induce_connectedComponent_of_isCycle hp,
      not_isAcyclic_induce_connectedComponent_of_isCycle hq⟩

/-- No edge set of a graph on a subsingleton vertex type is a cyclic edge cut. -/
@[simp]
theorem not_isCyclicEdgeCut_of_subsingleton [Subsingleton V] (G : SimpleGraph V)
    (F : Set (Sym2 V)) : ¬ G.IsCyclicEdgeCut F := fun hF ↦
  let ⟨_, c₁, c₂, hne, _⟩ := hF
  hne (Subsingleton.elim c₁ c₂)

/-- No edge set of an acyclic graph is a cyclic edge cut. -/
theorem IsAcyclic.not_isCyclicEdgeCut (hG : G.IsAcyclic) (F : Set (Sym2 V)) :
    ¬ G.IsCyclicEdgeCut F := fun hF ↦
  let ⟨_, c₁, _, _, hcyc₁, _⟩ := hF
  hcyc₁ ((hG.anti (G.deleteEdges_le F)).induce c₁.supp)

/-- No edge set of the empty graph `⊥` is a cyclic edge cut. -/
@[simp]
theorem not_isCyclicEdgeCut_bot (F : Set (Sym2 V)) : ¬ (⊥ : SimpleGraph V).IsCyclicEdgeCut F :=
  isAcyclic_bot.not_isCyclicEdgeCut F

private def deleteEdgesIsoOfIso (e : G ≃g H) (F : Set (Sym2 V)) :
    G.deleteEdges F ≃g H.deleteEdges (Sym2.map e '' F) where
  toEquiv := e.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    simp only [deleteEdges_adj, RelIso.coe_fn_toEquiv]
    refine and_congr e.map_adj_iff (not_congr ⟨fun ⟨x, hxF, hxEq⟩ ↦ ?_,
      fun h ↦ ⟨s(a, b), h, rfl⟩⟩)
    exact (Sym2.map.injective e.injective (hxEq.trans (Sym2.map_mk e a b).symm)) ▸ hxF

private def induceSuppIsoOfIso {V' W' : Type*} {G' : SimpleGraph V'} {H' : SimpleGraph W'}
    (e : G' ≃g H') (c : G'.ConnectedComponent) :
    G'.induce c.supp ≃g H'.induce (e.connectedComponentEquiv c).supp where
  toEquiv := ConnectedComponent.isoEquivSupp e c
  map_rel_iff' := fun {a b} ↦ by
    simp only [induce_adj, ConnectedComponent.isoEquivSupp, Equiv.coe_fn_mk, e.map_adj_iff]

/-- Graph isomorphisms preserve and reflect cyclic edge cuts. -/
theorem Iso.isCyclicEdgeCut_iff (e : G ≃g H) (F : Set (Sym2 V)) :
    G.IsCyclicEdgeCut F ↔ H.IsCyclicEdgeCut (Sym2.map e '' F) := by
  let isoDel := deleteEdgesIsoOfIso e F
  have hsub : F ⊆ G.edgeSet ↔ Sym2.map e '' F ⊆ H.edgeSet :=
    ⟨fun h _ ⟨x, hxF, hxEq⟩ ↦ hxEq ▸ e.map_mem_edgeSet_iff.mpr (h hxF),
      fun h x hxF ↦ e.map_mem_edgeSet_iff.mp (h ⟨x, hxF, rfl⟩)⟩
  rw [SimpleGraph.isCyclicEdgeCut_iff (G := G) (F := F),
    SimpleGraph.isCyclicEdgeCut_iff (G := H) (F := Sym2.map e '' F), hsub]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c₁, c₂, hne, hcyc₁, hcyc₂⟩
    refine ⟨isoDel.connectedComponentEquiv c₁, isoDel.connectedComponentEquiv c₂,
      isoDel.connectedComponentEquiv.injective.ne hne, ?_, ?_⟩
    · rwa [← (induceSuppIsoOfIso isoDel c₁).isAcyclic_iff]
    · rwa [← (induceSuppIsoOfIso isoDel c₂).isAcyclic_iff]
  · rintro ⟨c₁', c₂', hne', hcyc₁', hcyc₂'⟩
    obtain ⟨c₁, rfl⟩ := isoDel.connectedComponentEquiv.surjective c₁'
    obtain ⟨c₂, rfl⟩ := isoDel.connectedComponentEquiv.surjective c₂'
    refine ⟨c₁, c₂, fun h ↦ hne' (congrArg isoDel.connectedComponentEquiv h), ?_, ?_⟩
    · rwa [(induceSuppIsoOfIso isoDel c₁).isAcyclic_iff]
    · rwa [(induceSuppIsoOfIso isoDel c₂).isAcyclic_iff]

end CyclicEdgeCut

/-! ### 2. Cyclic Edge Connectivity -/

section CyclicEdgeConnectivity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *cyclic edge connectivity* `λ_c(G) : ℕ∞` of a simple graph `G`: the infimum in `ℕ∞` of
the cardinalities `F.encard` over all cyclic edge cuts `F` of `G` (equal to `⊤` when `G` admits no
cyclic edge cut or only infinite ones). -/
@[expose]
noncomputable def cyclicEdgeConnectivity (G : SimpleGraph V) : ℕ∞ :=
  sInf { k : ℕ∞ | ∃ F : Set (Sym2 V), G.IsCyclicEdgeCut F ∧ F.encard = k }

/-- Definitional expansion of `SimpleGraph.cyclicEdgeConnectivity`. -/
theorem cyclicEdgeConnectivity_def (G : SimpleGraph V) :
    G.cyclicEdgeConnectivity =
      sInf { k : ℕ∞ | ∃ F : Set (Sym2 V), G.IsCyclicEdgeCut F ∧ F.encard = k } := rfl

/-- Any cyclic edge cut `F` bounds `G.cyclicEdgeConnectivity` above by `F.encard`. -/
theorem cyclicEdgeConnectivity_le_of_isCyclicEdgeCut {F : Set (Sym2 V)}
    (hF : G.IsCyclicEdgeCut F) : G.cyclicEdgeConnectivity ≤ F.encard :=
  sInf_le ⟨F, hF, rfl⟩

/-- Any finite cyclic edge cut `F : Finset (Sym2 V)` bounds `G.cyclicEdgeConnectivity` above by
`F.card`. -/
theorem cyclicEdgeConnectivity_le_card_of_isCyclicEdgeCut {F : Finset (Sym2 V)}
    (hF : G.IsCyclicEdgeCut (F : Set (Sym2 V))) : G.cyclicEdgeConnectivity ≤ F.card :=
  (cyclicEdgeConnectivity_le_of_isCyclicEdgeCut hF).trans_eq
    (Set.encard_coe_eq_coe_finsetCard F)

/-- Lower-bound threshold characterization of `SimpleGraph.cyclicEdgeConnectivity`. -/
theorem le_cyclicEdgeConnectivity_iff {k : ℕ∞} :
    k ≤ G.cyclicEdgeConnectivity ↔ ∀ F : Set (Sym2 V), G.IsCyclicEdgeCut F → k ≤ F.encard := by
  rw [cyclicEdgeConnectivity_def, le_sInf_iff]
  exact ⟨fun h F hF ↦ h F.encard ⟨F, hF, rfl⟩, by rintro h _ ⟨F, hF, rfl⟩; exact h F hF⟩

/-- A simple graph has finite cyclic edge connectivity if and only if it admits a finite cyclic
edge cut. -/
theorem cyclicEdgeConnectivity_lt_top_iff_exists :
    G.cyclicEdgeConnectivity < ⊤ ↔ ∃ F : Set (Sym2 V), G.IsCyclicEdgeCut F ∧ F.Finite := by
  constructor
  · intro hlt
    by_contra! h
    have htop : ⊤ ≤ G.cyclicEdgeConnectivity :=
      le_cyclicEdgeConnectivity_iff.mpr fun F hF ↦ by
        rw [← not_lt, Set.encard_lt_top_iff]
        exact h F hF
    exact not_lt_of_ge htop hlt
  · rintro ⟨F, hF, hF_fin⟩
    exact (cyclicEdgeConnectivity_le_of_isCyclicEdgeCut hF).trans_lt
      (Set.encard_lt_top_iff.mpr hF_fin)

/-- For every simple graph `G`, global edge connectivity is at most cyclic edge connectivity. -/
theorem edgeConnectivity_le_cyclicEdgeConnectivity (G : SimpleGraph V) :
    G.edgeConnectivity ≤ G.cyclicEdgeConnectivity := by
  refine le_cyclicEdgeConnectivity_iff.mpr fun F hF ↦ ?_
  obtain ⟨_, c₁, c₂, hne, _, _⟩ := hF
  obtain ⟨u, hu⟩ := c₁.exists_rep
  obtain ⟨v, hv⟩ := c₂.exists_rep
  have hnr : ¬ (G.deleteEdges F).Reachable u v := fun hreach ↦
    hne (hu.symm.trans ((ConnectedComponent.sound hreach).trans hv))
  by_contra! hlt
  have hconn : G.IsEdgeConnected G.edgeConnectivity :=
    isEdgeConnected_iff_le_edgeConnectivity.mpr le_rfl
  exact hnr ((isEdgeConnected_iff.mp hconn hlt) u v)

/-- Graph isomorphisms preserve cyclic edge connectivity. -/
theorem Iso.cyclicEdgeConnectivity_eq (e : G ≃g H) :
    G.cyclicEdgeConnectivity = H.cyclicEdgeConnectivity := by
  refine le_antisymm ?_ ?_
  · refine le_cyclicEdgeConnectivity_iff.mpr fun F' hF' ↦ ?_
    have hF : G.IsCyclicEdgeCut (Sym2.map e.symm '' F') :=
      (e.symm.isCyclicEdgeCut_iff F').mp hF'
    have henc : (Sym2.map e.symm '' F').encard = F'.encard :=
      (Sym2.map.injective e.symm.injective).encard_image F'
    exact henc ▸ cyclicEdgeConnectivity_le_of_isCyclicEdgeCut hF
  · refine le_cyclicEdgeConnectivity_iff.mpr fun F hF ↦ ?_
    have hF' : H.IsCyclicEdgeCut (Sym2.map e '' F) := (e.isCyclicEdgeCut_iff F).mp hF
    have henc : (Sym2.map e '' F).encard = F.encard :=
      (Sym2.map.injective e.injective).encard_image F
    exact henc ▸ cyclicEdgeConnectivity_le_of_isCyclicEdgeCut hF'

/-- Every acyclic graph has cyclic edge connectivity `⊤`. -/
theorem IsAcyclic.cyclicEdgeConnectivity_eq_top (hG : G.IsAcyclic) :
    G.cyclicEdgeConnectivity = ⊤ :=
  top_le_iff.mp (le_cyclicEdgeConnectivity_iff.mpr fun F hF ↦ (hG.not_isCyclicEdgeCut F hF).elim)

/-- Every graph on a subsingleton vertex type has cyclic edge connectivity `⊤`. -/
@[simp]
theorem cyclicEdgeConnectivity_eq_top_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.cyclicEdgeConnectivity = ⊤ :=
  IsAcyclic.of_subsingleton.cyclicEdgeConnectivity_eq_top

/-- The empty graph `⊥` has cyclic edge connectivity `⊤`. -/
@[simp]
theorem cyclicEdgeConnectivity_bot {V : Type*} : (⊥ : SimpleGraph V).cyclicEdgeConnectivity = ⊤ :=
  isAcyclic_bot.cyclicEdgeConnectivity_eq_top

end CyclicEdgeConnectivity

/-! ### 3. Order Bounds, Degree Criteria, and Cut Construction -/

section FiniteBounds

variable {V : Type*}

/-- Every finite graph that is not acyclic has at least `3` vertices. -/
theorem three_le_natCard_of_not_isAcyclic [Finite V] {G : SimpleGraph V} (hG : ¬ G.IsAcyclic) :
    3 ≤ Nat.card V := by
  by_contra! hlt
  have henc : ENat.card V ≤ 2 := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast Nat.le_of_lt_succ hlt
  exact hG (IsAcyclic.of_card_le_two henc)

/-- Every finite graph admitting a cyclic edge cut has at least `6` vertices. -/
theorem six_le_card_of_isCyclicEdgeCut [Fintype V] {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : G.IsCyclicEdgeCut F) : 6 ≤ Fintype.card V := by
  classical
  obtain ⟨_, c₁, c₂, hne, hcyc₁, hcyc₂⟩ := hF
  have hc₁ : 3 ≤ Nat.card c₁.supp := three_le_natCard_of_not_isAcyclic hcyc₁
  have hc₂ : 3 ≤ Nat.card c₂.supp := three_le_natCard_of_not_isAcyclic hcyc₂
  let S₁ : Finset V := c₁.supp.toFinset
  let S₂ : Finset V := c₂.supp.toFinset
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_toFinset] at hx₁ hx₂
    exact Set.disjoint_left.mp
      ((G.deleteEdges F).pairwise_disjoint_supp_connectedComponent hne) hx₁ hx₂
  have h1 : 3 ≤ S₁.card := by
    rwa [← Set.ncard_coe_finset S₁, Set.coe_toFinset, Set.ncard_def]
  have h2 : 3 ≤ S₂.card := by
    rwa [← Set.ncard_coe_finset S₂, Set.coe_toFinset, Set.ncard_def]
  have huniv : S₁.card + S₂.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  omega

/-- Every finite graph on at most `5` vertices has cyclic edge connectivity `⊤`. -/
theorem cyclicEdgeConnectivity_eq_top_of_card_le_five [Fintype V] {G : SimpleGraph V}
    (hV : Fintype.card V ≤ 5) : G.cyclicEdgeConnectivity = ⊤ :=
  top_le_iff.mp (le_cyclicEdgeConnectivity_iff.mpr fun _ hF ↦
    absurd (six_le_card_of_isCyclicEdgeCut hF) (by omega))

/-- Every nonempty finite graph of minimum degree at least `2` contains a cycle. -/
theorem not_isAcyclic_of_two_le_degree {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ w : W, 2 ≤ H.degree w) :
    ¬ H.IsAcyclic := by
  have hsum : 2 * Fintype.card W ≤ 2 * H.edgeFinset.card := by
    calc
      2 * Fintype.card W = ∑ _w : W, 2 := by simp [mul_comm]
      _ ≤ ∑ w : W, H.degree w := Finset.sum_le_sum fun w _ ↦ hdeg w
      _ = 2 * H.edgeFinset.card := H.sum_degrees_eq_twice_card_edges
  have hle : Nat.card W ≤ H.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, ← H.coe_edgeFinset, Set.ncard_coe_finset]
    omega
  exact not_isAcyclic_iff_exists_isCycle.mpr (exists_isCycle_of_card_le hle)

private lemma exists_isCycle_deleteEdges_in_set [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {T : Set V} [Fintype T]
    (hTne : T.Nonempty) (hT : ∀ x : T, 2 ≤ (G.induce T).degree x)
    (hdisj : ∀ {a b : V}, a ∈ T → b ∈ T → s(a, b) ∉ G.edgeBoundaryFinset S) :
    ∃ u ∈ T, ∃ p : (G.deleteEdges (G.edgeBoundaryFinset S : Set (Sym2 V))).Walk u u,
      p.IsCycle := by
  obtain ⟨t₀, ht₀⟩ := hTne
  let _ : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have hnot : ¬ (G.induce T).IsAcyclic := not_isAcyclic_of_two_le_degree (G.induce T) hT
  obtain ⟨⟨u, hu⟩, p₀, hp₀⟩ := not_isAcyclic_iff_exists_isCycle.mp hnot
  let p₁ : G.Walk u u := p₀.map (Embedding.induce T).toHom
  have hp₁ : p₁.IsCycle := hp₀.map Subtype.val_injective
  have havoid : ∀ e ∈ p₁.edges, e ∉ (G.edgeBoundaryFinset S : Set (Sym2 V)) := by
    intro e he hmem
    obtain ⟨e₀, _, he₀⟩ := List.mem_map.mp (Walk.edges_map _ p₀ ▸ he)
    induction e₀ using Sym2.inductionOn with
    | _ x y =>
      have hxy : s(x.val, y.val) = e := by simpa using he₀
      exact hdisj x.property y.property (hxy ▸ Finset.mem_coe.mp hmem)
  exact ⟨u, hu, p₁.toDeleteEdges (G.edgeBoundaryFinset S : Set (Sym2 V)) havoid, hp₁.transfer _⟩

/-- If `S` is a proper nonempty vertex subset of a finite graph `G` such that both induced
subgraphs `G[S]` and `G[Sᶜ]` have minimum degree at least `2`, then `G.edgeBoundaryFinset S` is a
cyclic edge cut of `G`. -/
theorem isCyclicEdgeCut_edgeBoundaryFinset_of_two_le_degree [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (hdegS : ∀ x : (S : Set V), 2 ≤ (G.induce (S : Set V)).degree x)
    (hdegSc : ∀ y : (Sᶜ : Set V), 2 ≤ (G.induce (Sᶜ : Set V)).degree y) :
    G.IsCyclicEdgeCut (G.edgeBoundaryFinset S : Set (Sym2 V)) := by
  let F : Set (Sym2 V) := (G.edgeBoundaryFinset S : Set (Sym2 V))
  have hFsub : F ⊆ G.edgeSet := fun e he ↦
    (mem_edgeBoundaryFinset_iff.mp (Finset.mem_coe.mp he)).1
  obtain ⟨u, huS, p, hp⟩ :=
    exists_isCycle_deleteEdges_in_set G (T := (S : Set V)) hS hdegS
      fun {a b} ha hb hmem ↦ by
        obtain ⟨_, (⟨_, hb'⟩ | ⟨_, ha'⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hmem
        · exact hb' hb
        · exact ha' ha
  have hSc_set : ((S : Set V)ᶜ).Nonempty := by
    obtain ⟨y, hy⟩ := hSc
    exact ⟨y, by simpa [Finset.mem_compl] using hy⟩
  obtain ⟨v, hvSc, q, hq⟩ :=
    exists_isCycle_deleteEdges_in_set G (T := (Sᶜ : Set V)) hSc_set hdegSc
      fun {a b} ha hb hmem ↦ by
        obtain ⟨_, (⟨ha', _⟩ | ⟨hb', _⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp hmem
        · exact ha ha'
        · exact hb hb'
  have hnr : ¬ (G.deleteEdges F).Reachable u v := by
    rintro ⟨w⟩
    obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (S : Set V) huS hvSc
    obtain ⟨hadj, hnotF⟩ := deleteEdges_adj.mp d.adj
    exact hnotF (Finset.mem_coe.mpr (sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj, Or.inl ⟨hd1, hd2⟩⟩))
  exact isCyclicEdgeCut_iff_exists_isCycle.mpr ⟨hFsub, u, v, p, q, hp, hq, hnr⟩

/-- Under the hypotheses of `SimpleGraph.isCyclicEdgeCut_edgeBoundaryFinset_of_two_le_degree`,
`G.cyclicEdgeConnectivity ≤ (G.edgeBoundaryFinset S).card`. -/
theorem cyclicEdgeConnectivity_le_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (hdegS : ∀ x : (S : Set V), 2 ≤ (G.induce (S : Set V)).degree x)
    (hdegSc : ∀ y : (Sᶜ : Set V), 2 ≤ (G.induce (Sᶜ : Set V)).degree y) :
    G.cyclicEdgeConnectivity ≤ (G.edgeBoundaryFinset S).card :=
  cyclicEdgeConnectivity_le_card_of_isCyclicEdgeCut
    (isCyclicEdgeCut_edgeBoundaryFinset_of_two_le_degree G S hS hSc hdegS hdegSc)

end FiniteBounds

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The complete graph `K₄` has cyclic edge connectivity `⊤`. -/
theorem cyclicEdgeConnectivity_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).cyclicEdgeConnectivity = ⊤ :=
  cyclicEdgeConnectivity_eq_top_of_card_le_five (by simp)

/-- The `4`-vertex path graph `pathGraph 4` has cyclic edge connectivity `⊤`. -/
theorem cyclicEdgeConnectivity_pathGraph_four :
    (pathGraph 4).cyclicEdgeConnectivity = ⊤ :=
  (isAcyclic_pathGraph 4).cyclicEdgeConnectivity_eq_top

/-- The `4`-cycle `cycleGraph 4` has cyclic edge connectivity `⊤` (unlike its global edge
connectivity `2`). -/
theorem cyclicEdgeConnectivity_cycleGraph_four :
    (cycleGraph 4).cyclicEdgeConnectivity = ⊤ :=
  cyclicEdgeConnectivity_eq_top_of_card_le_five (by simp)

/-- The `4`-cycle `cycleGraph 4` has global edge connectivity `2`, strictly less than its cyclic
edge connectivity `⊤`. -/
theorem edgeConnectivity_cycleGraph_four_eq_two :
    (cycleGraph 4).edgeConnectivity = 2 := by
  refine le_antisymm ?_ ?_
  · have hdeg0 : (cycleGraph 4).degree 0 = 2 := cycleGraph_degree_three_le (n := 1)
    simpa [hdeg0] using (cycleGraph 4).edgeConnectivity_le_degree 0
  · have hc2 : (cycleGraph 4).IsEdgeConnected (2 : ℕ) :=
      isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mpr (by decide)
    exact isEdgeConnected_iff_le_edgeConnectivity.mp hc2

/-- The `6`-vertex barbell graph consisting of two triangles on `{0, 1, 2}` and `{3, 4, 5}` joined
by the single bridge edge `s(2, 3)`. -/
@[expose]
def twoTrianglesBridge : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
      ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp_all⟩

/-- Definitional expansion of `SimpleGraph.twoTrianglesBridge`. -/
theorem twoTrianglesBridge_def (u v : Fin 6) :
    twoTrianglesBridge.Adj u v =
      ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
        (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
        ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) := rfl

/-- Adjacency characterization of `SimpleGraph.twoTrianglesBridge`. -/
@[simp, grind =]
theorem twoTrianglesBridge_adj (u v : Fin 6) :
    twoTrianglesBridge.Adj u v ↔
      (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
        (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
        ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.twoTrianglesBridge`. -/
instance instDecidableRelTwoTrianglesBridgeAdj : DecidableRel twoTrianglesBridge.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
      (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
      ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- The barbell graph `SimpleGraph.twoTrianglesBridge` is connected. -/
theorem connected_twoTrianglesBridge : twoTrianglesBridge.Connected := by
  have h2 : ∀ u : Fin 6, twoTrianglesBridge.Reachable u 2 := fun u ↦ by
    fin_cases u
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.rfl
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (show twoTrianglesBridge.Adj 4 3 by decide)).trans
        (Adj.reachable (by decide))
    · exact (Adj.reachable (show twoTrianglesBridge.Adj 5 3 by decide)).trans
        (Adj.reachable (by decide))
  exact ⟨fun u v ↦ (h2 u).trans (h2 v).symm⟩

/-- The barbell graph `SimpleGraph.twoTrianglesBridge` has global edge connectivity `1`. -/
theorem edgeConnectivity_twoTrianglesBridge : twoTrianglesBridge.edgeConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · by_contra! hgt
    have h2 : ((2 : ℕ) : ℕ∞) ≤ twoTrianglesBridge.edgeConnectivity :=
      Order.add_one_le_of_lt hgt
    have hc2 : twoTrianglesBridge.IsEdgeConnected (2 : ℕ) :=
      isEdgeConnected_iff_le_edgeConnectivity.mpr h2
    have hbd := hc2.le_card_edgeBoundaryFinset (S := ({0, 1, 2} : Finset (Fin 6)))
      (by decide) (by decide)
    have hcard : (twoTrianglesBridge.edgeBoundaryFinset ({0, 1, 2} : Finset (Fin 6))).card = 1 := by
      decide
    omega
  · exact isEdgeConnected_iff_le_edgeConnectivity.mp
      (isEdgeConnected_one.mpr connected_twoTrianglesBridge.preconnected)

/-- The barbell graph `SimpleGraph.twoTrianglesBridge` has cyclic edge connectivity `1`. -/
theorem cyclicEdgeConnectivity_twoTrianglesBridge :
    twoTrianglesBridge.cyclicEdgeConnectivity = 1 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 6) := {0, 1, 2}
    have hcard : (twoTrianglesBridge.edgeBoundaryFinset S).card = 1 := by decide
    have hle := cyclicEdgeConnectivity_le_card_edgeBoundaryFinset twoTrianglesBridge S
      (by decide) (by decide) (by decide) (by decide)
    simpa [hcard] using hle
  · calc
      (1 : ℕ∞) = twoTrianglesBridge.edgeConnectivity := edgeConnectivity_twoTrianglesBridge.symm
      _ ≤ twoTrianglesBridge.cyclicEdgeConnectivity :=
        edgeConnectivity_le_cyclicEdgeConnectivity twoTrianglesBridge

private lemma card_image_sym2_product {V : Type*} [DecidableEq V] {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) :
    ((S₁ ×ˢ S₂).image fun p ↦ s(p.1, p.2)).card = S₁.card * S₂.card := by
  have hinj : Set.InjOn (fun p : V × V ↦ s(p.1, p.2))
      ((S₁ ×ˢ S₂ : Finset (V × V)) : Set (V × V)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (Finset.disjoint_left.mp hdisj h₁.1 h₂.2).elim
  rw [Finset.card_image_of_injOn hinj, Finset.card_product]

/-- The complete graph `K₆` has cyclic edge connectivity `9` (strictly larger than its global
edge connectivity `5`, yet finite). -/
theorem cyclicEdgeConnectivity_top_fin_six :
    (⊤ : SimpleGraph (Fin 6)).cyclicEdgeConnectivity = 9 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 6) := {0, 1, 2}
    have hcard : ((⊤ : SimpleGraph (Fin 6)).edgeBoundaryFinset S).card = 9 := by decide
    have hle := cyclicEdgeConnectivity_le_card_edgeBoundaryFinset (⊤ : SimpleGraph (Fin 6)) S
      (by decide) (by decide) (by decide) (by decide)
    simpa [hcard] using hle
  · classical
    refine le_cyclicEdgeConnectivity_iff.mpr fun F hF ↦ ?_
    obtain ⟨_, c₁, c₂, hne, hcyc₁, hcyc₂⟩ := hF
    let S₁ : Finset (Fin 6) := c₁.supp.toFinset
    let S₂ : Finset (Fin 6) := c₂.supp.toFinset
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rw [Set.mem_toFinset] at hx₁ hx₂
      exact Set.disjoint_left.mp
        (((⊤ : SimpleGraph (Fin 6)).deleteEdges F).pairwise_disjoint_supp_connectedComponent hne)
        hx₁ hx₂
    have h1 : 3 ≤ S₁.card := by
      have hc₁ := three_le_natCard_of_not_isAcyclic hcyc₁
      rwa [← Set.ncard_coe_finset S₁, Set.coe_toFinset, Set.ncard_def]
    have h2 : 3 ≤ S₂.card := by
      have hc₂ := three_le_natCard_of_not_isAcyclic hcyc₂
      rwa [← Set.ncard_coe_finset S₂, Set.coe_toFinset, Set.ncard_def]
    have hsub : ((S₁ ×ˢ S₂).image fun p ↦ s(p.1, p.2) : Finset (Sym2 (Fin 6))) ⊆
        F.toFinset := by
      intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      have hne_uv : u ≠ v := fun heq ↦ Finset.disjoint_left.mp hdisj hu (heq ▸ hv)
      have hnr : ¬ ((⊤ : SimpleGraph (Fin 6)).deleteEdges F).Reachable u v := fun hr ↦
        hne (by
          have hu' : ((⊤ : SimpleGraph (Fin 6)).deleteEdges F).connectedComponentMk u = c₁ :=
            Set.mem_toFinset.mp hu
          have hv' : ((⊤ : SimpleGraph (Fin 6)).deleteEdges F).connectedComponentMk v = c₂ :=
            Set.mem_toFinset.mp hv
          exact hu'.symm.trans ((ConnectedComponent.sound hr).trans hv'))
      have hnot_adj : ¬ ((⊤ : SimpleGraph (Fin 6)).deleteEdges F).Adj u v := fun hadj ↦
        hnr hadj.reachable
      rw [deleteEdges_adj, top_adj] at hnot_adj
      push Not at hnot_adj
      exact Set.mem_toFinset.mpr (hnot_adj hne_uv)
    have h9 : 9 ≤ F.toFinset.card := by
      calc
        9 = 3 * 3 := by norm_num
        _ ≤ S₁.card * S₂.card := Nat.mul_le_mul h1 h2
        _ = ((S₁ ×ˢ S₂).image fun p ↦ s(p.1, p.2)).card := (card_image_sym2_product hdisj).symm
        _ ≤ F.toFinset.card := Finset.card_le_card hsub
    rw [← Set.coe_toFinset F, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast h9

/-- The complete graph `K₆` has global edge connectivity `5`. -/
theorem edgeConnectivity_top_fin_six : (⊤ : SimpleGraph (Fin 6)).edgeConnectivity = 5 := by
  refine le_antisymm ?_ ?_
  · have hdeg0 : (⊤ : SimpleGraph (Fin 6)).degree 0 = 5 := by decide
    simpa [hdeg0] using (⊤ : SimpleGraph (Fin 6)).edgeConnectivity_le_degree 0
  · refine isEdgeConnected_iff_le_edgeConnectivity.mp
      (isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mpr fun S hS hSc ↦ ?_)
    have hsub : ((S ×ˢ Sᶜ).image fun p ↦ s(p.1, p.2)) ⊆
        (⊤ : SimpleGraph (Fin 6)).edgeBoundaryFinset S := by
      intro e he
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      have huv_ne : u ≠ v := fun heq ↦ Finset.mem_compl.mp hv (heq ▸ hu)
      exact sym2_mem_edgeBoundaryFinset_iff.mpr
        ⟨(top_adj u v).mpr huv_ne, Or.inl ⟨hu, Finset.mem_compl.mp hv⟩⟩
    have hcard : S.card * Sᶜ.card ≤ ((⊤ : SimpleGraph (Fin 6)).edgeBoundaryFinset S).card := by
      calc
        S.card * Sᶜ.card = ((S ×ˢ Sᶜ).image fun p ↦ s(p.1, p.2)).card :=
          (card_image_sym2_product disjoint_compl_right).symm
        _ ≤ ((⊤ : SimpleGraph (Fin 6)).edgeBoundaryFinset S).card := Finset.card_le_card hsub
    have hpos1 : 1 ≤ S.card := Finset.card_pos.mpr hS
    have hpos2 : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc
    have hsum : S.card + Sᶜ.card = 6 := by simp
    have hmul : 5 ≤ S.card * Sᶜ.card := by
      have h1 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 ∨ S.card = 5 := by omega
      rcases h1 with h | h | h | h | h <;> (rw [h] at hsum ⊢; omega)
    exact hmul.trans hcard

end Witnesses

end SimpleGraph
