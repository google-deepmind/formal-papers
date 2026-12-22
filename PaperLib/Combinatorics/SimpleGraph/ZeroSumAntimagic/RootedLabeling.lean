module

public import PaperLib.Combinatorics.LabeledTree.RootedForest
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Rooted Outgoing Edges, Zero-Sum Labelings, and Root Identification on Forests

This module develops incoming parent edges, outgoing edge sets and outgoing degrees, induced vertex
weight decompositions, zero-sum edge labelings, partition-to-labeling assembly combinators, and root
identification on rooted forests for antimagic labelings of trees and forests.

## Main declarations

- **Degree (`neighborSet.ncard`) and `K_2` helpers**: `SimpleGraph.ncard_neighborSet_eq_zero_iff`,
  `SimpleGraph.ZeroSumAntimagic.not_isAntimagic_completeGraph_fin_two`,
  `SimpleGraph.Connected.nonempty_iso_completeGraph_fin_two_iff`,
  `SimpleGraph.IsTree.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one`.
- **Rooted-tree incoming/outgoing edges & zero-sum labelings**:
  `SimpleGraph.IsTree.parentEdge`, `SimpleGraph.IsTree.parentEdge_injective`,
  `SimpleGraph.IsTree.outEdgeSet`, `SimpleGraph.IsTree.outEdgeFinset`,
  `SimpleGraph.IsTree.outDegree`, `SimpleGraph.IsTree.outEdgeSetEquivChildren`,
  `SimpleGraph.IsTree.outDegree_eq_ncard_children`,
  `SimpleGraph.IsTree.outDegree_root_eq_ncard_neighborSet`,
  `SimpleGraph.IsTree.outDegree_add_one_eq_ncard_neighborSet`,
  `SimpleGraph.IsTree.outDegree_eq_zero_iff_isLeaf_of_ne`,
  `SimpleGraph.IsTree.edgeEquivSigmaOutEdgeSet`,
  `SimpleGraph.IsTree.sum_outDegree_eq_ncard_edgeSet`,
  `SimpleGraph.IsTree.sum_univ_outDegree_eq_ncard_edgeSet`,
  `SimpleGraph.IsTree.inducedWeight_root_eq_sum_outEdgeFinset`,
  `SimpleGraph.IsTree.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset`,
  `SimpleGraph.IsTree.IsZeroSumLabeling`,
  `SimpleGraph.IsTree.IsZeroSumLabeling.inducedWeight_mod_eq_parentEdge`,
  `SimpleGraph.IsTree.sum_outEdgeFinset_eq_sum_of_image_eq`,
  `SimpleGraph.IsTree.exists_bijectiveEdgeLabeling_of_partition`,
  `SimpleGraph.IsTree.exists_bijectiveEdgeLabeling_of_partition_pin_edge`,
  `SimpleGraph.IsTree.exists_bijectiveEdgeLabeling_of_partition_pin_subset`.
- **Rooted-forest incoming/outgoing edges & zero-sum labelings**:
  `SimpleGraph.IsRootedForest.parentEdge`, `SimpleGraph.IsRootedForest.parentEdge_injective`,
  `SimpleGraph.IsRootedForest.outEdgeSet`, `SimpleGraph.IsRootedForest.outEdgeFinset`,
  `SimpleGraph.IsRootedForest.outDegree`,
  `SimpleGraph.IsRootedForest.outDegree_of_mem_roots_eq_ncard_neighborSet`,
  `SimpleGraph.IsRootedForest.outDegree_add_one_of_notMem_roots_eq_ncard_neighborSet`,
  `SimpleGraph.IsRootedForest.sum_outDegree_eq_ncard_edgeSet`,
  `SimpleGraph.IsRootedForest.inducedWeight_of_mem_roots_eq_sum_outEdgeFinset`,
  `SimpleGraph.IsRootedForest.inducedWeight_of_notMem_roots_eq_parentEdge_add_sum_outEdgeFinset`,
  `SimpleGraph.IsRootedForest.IsZeroSumLabeling`,
  `SimpleGraph.IsRootedForest.IsZeroSumLabeling.inducedWeight_mod_eq_parentEdge`,
  `SimpleGraph.IsRootedForest.exists_bijectiveEdgeLabeling_of_partition`.
- **Root identification on rooted forests**:
  `SimpleGraph.IsRootedForest.not_adj_of_mem_roots`, `SimpleGraph.IdentifyRootsRel`,
  `SimpleGraph.IdentifyRootsVertex`, `SimpleGraph.identifyRootsMk`,
  `SimpleGraph.identifiedRoot`, `SimpleGraph.identifyRootsMk_eq_identifiedRoot_iff`,
  `SimpleGraph.identifyRootsMk_eq_iff_of_notMem_roots`,
  `SimpleGraph.IsRootedForest.identifyRoots`, `SimpleGraph.IsRootedForest.isTree_identifyRoots`,
  `SimpleGraph.IsRootedForest.identifyRootsEdgeEquiv`,
  `SimpleGraph.IsRootedForest.ncard_edgeSet_identifyRoots`,
  `SimpleGraph.IsRootedForest.treeParent_identifyRoots`,
  `SimpleGraph.IsRootedForest.parentEdge_identifyRoots`,
  `SimpleGraph.IsRootedForest.outDegree_identifyRoots_of_notMem_roots`,
  `SimpleGraph.IsRootedForest.ncard_neighborSet_identifyRoots_of_notMem_roots`,
  `SimpleGraph.IsRootedForest.map_outEdgeFinset_subset_identifiedRoot`,
  `SimpleGraph.IsRootedForest.outDegree_identifiedRoot_eq_sum_ncard_neighborSet`,
  `SimpleGraph.IsRootedForest.ncard_neighborSet_identifiedRoot_eq_sum`,
  `SimpleGraph.IsRootedForest.pullbackIdentifyRoots`,
  `SimpleGraph.IsRootedForest.isBijectiveEdgeLabeling_pullbackIdentifyRoots_iff`,
  `SimpleGraph.IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_notMem_roots`,
  `SimpleGraph.IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_mem_roots`,
  `SimpleGraph.IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_isLeaf_mem_roots`,
  `IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_isLeaf_mem_roots_eq_parentEdge`.

## References

* Johnny Sierra, Daphne Der-Fen Liu, Jessica Toy, *Antimagic Labelings of Forests*,
  arXiv:2307.16836 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Degree (`neighborSet.ncard`) and `K_2` Helpers -/

section DegreeAndK2

/-- On a finite vertex type, `(G.neighborSet v).ncard = 0` iff `v` has no neighbors in `G`. -/
theorem ncard_neighborSet_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} {v : V} :
    (G.neighborSet v).ncard = 0 ↔ ∀ w, ¬ G.Adj v w := by
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]; rfl

private def pathGraphTwoIsoCompleteGraphFinTwo : pathGraph 2 ≃g completeGraph (Fin 2) where
  toEquiv := Equiv.refl (Fin 2)
  map_rel_iff' := by intro u v; fin_cases u <;> fin_cases v <;> decide

namespace ZeroSumAntimagic

/-- The two-vertex complete graph `completeGraph (Fin 2)` (`K_2`) is not antimagic. -/
theorem not_isAntimagic_completeGraph_fin_two : ¬ (completeGraph (Fin 2)).IsAntimagic :=
  fun h ↦ not_isLocalAntimagic_pathGraph_two
    ((pathGraphTwoIsoCompleteGraphFinTwo.isAntimagic_iff.mpr h).isLocalAntimagic)

end ZeroSumAntimagic

/-- A connected finite graph `G` is isomorphic to `completeGraph (Fin 2)` iff `Nat.card V = 2`. -/
theorem Connected.nonempty_iso_completeGraph_fin_two_iff {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : Nonempty (G ≃g completeGraph (Fin 2)) ↔ Nat.card V = 2 := by
  refine ⟨fun ⟨φ⟩ ↦ by simpa using Nat.card_congr φ.toEquiv, fun hcard ↦ ?_⟩
  let e : V ≃ Fin 2 := (Finite.equivFin V).trans (finCongr hcard)
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  simp only [completeGraph_eq_top, top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  refine ⟨fun hne ↦ ?_, fun hadj ↦ G.ne_of_adj hadj⟩
  obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ huw _ =>
    have hwv : w = v := by
      by_contra h
      have : e w ≠ e u ∧ e w ≠ e v ∧ e u ≠ e v :=
        ⟨e.injective.ne (G.ne_of_adj huw).symm, e.injective.ne h, e.injective.ne hne⟩
      omega
    exact hwv ▸ huw

/-- A finite tree `T` is isomorphic to `completeGraph (Fin 2)` iff `T.edgeSet.ncard = 1`. -/
theorem IsTree.nonempty_iso_completeGraph_fin_two_iff_ncard_edgeSet_eq_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    Nonempty (T ≃g completeGraph (Fin 2)) ↔ T.edgeSet.ncard = 1 := by
  rw [hT.connected.nonempty_iso_completeGraph_fin_two_iff]
  have h := hT.ncard_edgeSet_add_one; omega

end DegreeAndK2

/-! ### 2. Rooted-Tree Incoming/Outgoing Edges and Zero-Sum Labelings -/

section RootedTreeLabeling

variable {V : Type*} {T : SimpleGraph V}

/-- The incoming edge from `hT.treeParent o v` to a non-root vertex `v ≠ o` in `(T, o)`. -/
noncomputable def IsTree.parentEdge (hT : T.IsTree) (o : V) {v : V} (hv : v ≠ o) : T.edgeSet :=
  ⟨s(hT.treeParent o v, v), T.mem_edgeSet.mpr (hT.adj_treeParent hv)⟩

lemma IsTree.parentEdge_def (hT : T.IsTree) (o : V) {v : V} (hv : v ≠ o) :
    hT.parentEdge o hv = ⟨s(hT.treeParent o v, v), T.mem_edgeSet.mpr (hT.adj_treeParent hv)⟩ := rfl

@[simp] lemma IsTree.parentEdge_coe (hT : T.IsTree) (o : V) {v : V} (hv : v ≠ o) :
    (hT.parentEdge o hv : Sym2 V) = s(hT.treeParent o v, v) := rfl

/-- Distinct non-root vertices in a rooted tree have distinct incoming parent edges. -/
theorem IsTree.parentEdge_injective (hT : T.IsTree) (o : V) {v₁ v₂ : V} (hv₁ : v₁ ≠ o)
    (hv₂ : v₂ ≠ o) (h : hT.parentEdge o hv₁ = hT.parentEdge o hv₂) : v₁ = v₂ := by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, h12⟩ | ⟨h1, h2⟩
  · exact h12
  · have hl1 := hT.vertexLength_treeParent_add_one hv₁
    have hl2 := hT.vertexLength_treeParent_add_one hv₂
    rw [h1] at hl1; rw [← h2] at hl2; omega

/-- The set of outgoing edges from `v` to its children in `(T, o)`. -/
def IsTree.outEdgeSet (hT : T.IsTree) (o v : V) : Set T.edgeSet :=
  {e : T.edgeSet | ∃ c : V, hT.IsChild o v c ∧ e.val = s(v, c)}

lemma IsTree.outEdgeSet_def (hT : T.IsTree) (o v : V) :
    hT.outEdgeSet o v = {e : T.edgeSet | ∃ c : V, hT.IsChild o v c ∧ e.val = s(v, c)} := rfl

@[simp, grind =] lemma IsTree.mem_outEdgeSet_iff (hT : T.IsTree) {o v : V} {e : T.edgeSet} :
    e ∈ hT.outEdgeSet o v ↔ ∃ c : V, hT.IsChild o v c ∧ e.val = s(v, c) := Iff.rfl

/-- The `Finset` of outgoing edges from `v` in a finite-edge rooted tree `(T, o)`. -/
noncomputable def IsTree.outEdgeFinset (hT : T.IsTree) [Finite T.edgeSet] (o v : V) :
    Finset T.edgeSet :=
  (Set.toFinite (hT.outEdgeSet o v)).toFinset

lemma IsTree.outEdgeFinset_def (hT : T.IsTree) [Finite T.edgeSet] (o v : V) :
    hT.outEdgeFinset o v = (Set.toFinite (hT.outEdgeSet o v)).toFinset := rfl

@[simp, grind =] lemma IsTree.mem_outEdgeFinset_iff (hT : T.IsTree) [Finite T.edgeSet]
    {o v : V} {e : T.edgeSet} :
    e ∈ hT.outEdgeFinset o v ↔ e ∈ hT.outEdgeSet o v := Set.Finite.mem_toFinset _

@[simp, norm_cast] lemma IsTree.coe_outEdgeFinset (hT : T.IsTree) [Finite T.edgeSet] (o v : V) :
    (hT.outEdgeFinset o v : Set T.edgeSet) = hT.outEdgeSet o v := Set.Finite.coe_toFinset _

/-- The outgoing degree `n_v = |E^+(v)|` of `v` in `(T, o)`. -/
noncomputable def IsTree.outDegree (hT : T.IsTree) (o v : V) : ℕ :=
  (hT.outEdgeSet o v).ncard

lemma IsTree.outDegree_def (hT : T.IsTree) (o v : V) :
    hT.outDegree o v = (hT.outEdgeSet o v).ncard := rfl

/-- On a finite-edge tree, `(hT.outEdgeFinset o v).card` equals `hT.outDegree o v`. -/
theorem IsTree.card_outEdgeFinset_eq_outDegree (hT : T.IsTree) [Finite T.edgeSet] (o v : V) :
    (hT.outEdgeFinset o v).card = hT.outDegree o v := by
  rw [IsTree.outEdgeFinset_def, IsTree.outDegree_def, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

/-- Canonical bijection between outgoing edges from `v` and children of `v` in `(T, o)`. -/
noncomputable def IsTree.outEdgeSetEquivChildren (hT : T.IsTree) (o v : V) :
    hT.outEdgeSet o v ≃ hT.children o v := by
  refine (Equiv.ofBijective
    (fun c : hT.children o v ↦
      (⟨⟨s(v, c.val), T.mem_edgeSet.mpr c.property.adj⟩, ⟨c.val, c.property, rfl⟩⟩ : hT.outEdgeSet
          o v))
    ⟨?_, ?_⟩).symm
  · intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h
    rcases Sym2.eq_iff.mp (congrArg (fun x : hT.outEdgeSet o v ↦ x.val.val) h) with
      ⟨_, h12⟩ | ⟨h1, _⟩
    · exact Subtype.ext h12
    · exact absurd h1 hc₂.ne
  · exact fun ⟨_, c, hc, he⟩ ↦ ⟨⟨c, hc⟩, Subtype.ext (Subtype.ext he.symm)⟩

@[simp] lemma IsTree.outEdgeSetEquivChildren_symm_apply_coe (hT : T.IsTree) (o v : V)
    (c : hT.children o v) :
    (((hT.outEdgeSetEquivChildren o v).symm c).val : Sym2 V) = s(v, c.val) := rfl

/-- The outgoing degree of `v` equals `(hT.children o v).ncard`. -/
theorem IsTree.outDegree_eq_ncard_children (hT : T.IsTree) (o v : V) :
    hT.outDegree o v = (hT.children o v).ncard := by
  rw [IsTree.outDegree_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (hT.outEdgeSetEquivChildren o v)

private lemma IsTree.children_root_eq_neighborSet (hT : T.IsTree) (o : V) :
    hT.children o o = T.neighborSet o :=
  Set.ext fun v ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hT.isAncestor_root o v⟩⟩

private lemma IsTree.neighborSet_eq_insert_treeParent_children (hT : T.IsTree) {o v : V}
    (hv : v ≠ o) : T.neighborSet v = insert (hT.treeParent o v) (hT.children o v) := by
  ext w; simp only [mem_neighborSet, Set.mem_insert_iff, IsTree.mem_children_iff,
    hT.adj_iff_isChild_or_isChild (o := o)]
  exact ⟨fun h ↦ h.elim Or.inr fun hwv ↦ Or.inl ((hT.treeParent_eq_iff hv).mpr hwv).symm,
    fun h ↦ h.elim (fun hw ↦ hw ▸ Or.inr (hT.isChild_treeParent hv)) Or.inl⟩

/-- At the root `o`, `hT.outDegree o o` equals `(T.neighborSet o).ncard`. -/
theorem IsTree.outDegree_root_eq_ncard_neighborSet (hT : T.IsTree) (o : V) :
    hT.outDegree o o = (T.neighborSet o).ncard := by
  rw [hT.outDegree_eq_ncard_children, hT.children_root_eq_neighborSet]

/-- At any non-root vertex `v ≠ o`, `hT.outDegree o v + 1 = (T.neighborSet v).ncard`. -/
theorem IsTree.outDegree_add_one_eq_ncard_neighborSet [Finite V] (hT : T.IsTree) {o v : V}
    (hv : v ≠ o) : hT.outDegree o v + 1 = (T.neighborSet v).ncard := by
  have hnotMem : hT.treeParent o v ∉ hT.children o v := fun hc ↦ by
    have := hc.vertexLength_eq; have := hT.vertexLength_treeParent_add_one hv; omega
  rw [hT.outDegree_eq_ncard_children, hT.neighborSet_eq_insert_treeParent_children hv,
    Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]

/-- A non-root vertex `v ≠ o` has `hT.outDegree o v = 0` iff `v` is a leaf of `T`. -/
theorem IsTree.outDegree_eq_zero_iff_isLeaf_of_ne [Finite V] (hT : T.IsTree) {o v : V}
    (hv : v ≠ o) : hT.outDegree o v = 0 ↔ T.IsLeaf v := by
  rw [isLeaf_iff_ncard_neighborSet_eq_one, ← hT.outDegree_add_one_eq_ncard_neighborSet hv]; omega

/-- Outgoing edge sets of distinct vertices in `(T, o)` are disjoint. -/
theorem IsTree.pairwiseDisjoint_outEdgeSet (hT : T.IsTree) (o : V) :
    (Set.univ : Set V).PairwiseDisjoint (hT.outEdgeSet o) := by
  intro u _ v _ huv; refine Set.disjoint_left.mpr ?_
  rintro e ⟨c₁, hc₁, he₁⟩ ⟨c₂, hc₂, he₂⟩
  rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
  · exact huv rfl
  · have := hc₁.vertexLength_eq; have := hc₂.vertexLength_eq; omega

/-- Every edge of `T` belongs to `hT.outEdgeSet o v` for some vertex `v`. -/
theorem IsTree.iUnion_outEdgeSet_eq_univ (hT : T.IsTree) (o : V) :
    ⋃ v : V, hT.outEdgeSet o v = Set.univ := by
  ext ⟨e, he⟩
  simp only [Set.mem_iUnion, IsTree.mem_outEdgeSet_iff, Set.mem_univ, iff_true]
  induction e using Sym2.ind with
  | _ u v =>
    rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp (T.mem_edgeSet.mp he) with hc | hc
    · exact ⟨u, v, hc, rfl⟩
    · exact ⟨v, u, hc, Sym2.eq_swap⟩

/-- Canonical bijection between `T.edgeSet` and the sigma-type of outgoing edge sets. -/
noncomputable def IsTree.edgeEquivSigmaOutEdgeSet (hT : T.IsTree) (o : V) :
    T.edgeSet ≃ Σ v : V, hT.outEdgeSet o v := by
  refine (Equiv.ofBijective (fun p : Σ v : V, hT.outEdgeSet o v ↦ p.2.val) ⟨?_, ?_⟩).symm
  · rintro ⟨u, e₁, he₁⟩ ⟨v, _, he₂⟩ h; dsimp only at h; subst h
    by_cases huv : u = v
    · subst huv; rfl
    · exact (Set.disjoint_left.mp (hT.pairwiseDisjoint_outEdgeSet o trivial trivial huv)
        he₁ he₂).elim
  · intro e
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (show e ∈ ⋃ v : V, hT.outEdgeSet o v by
      rw [hT.iUnion_outEdgeSet_eq_univ o]; trivial)
    exact ⟨⟨v, e, hv⟩, rfl⟩

@[simp] lemma IsTree.edgeEquivSigmaOutEdgeSet_symm_apply (hT : T.IsTree) (o : V)
    (p : Σ v : V, hT.outEdgeSet o v) :
    (hT.edgeEquivSigmaOutEdgeSet o).symm p = p.2.val := rfl

/-- On a `[Fintype V]` tree, the sum of `hT.outDegree o v` over all vertices equals
`T.edgeSet.ncard`. -/
theorem IsTree.sum_univ_outDegree_eq_ncard_edgeSet [Fintype V] (hT : T.IsTree) (o : V) :
    ∑ v : V, hT.outDegree o v = T.edgeSet.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, Nat.card_congr (hT.edgeEquivSigmaOutEdgeSet o),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, IsTree.outDegree_def]

/-- On a finite tree, the sum of `hT.outDegree o v` over `{v | 1 ≤ hT.outDegree o v}` equals
`T.edgeSet.ncard`. -/
theorem IsTree.sum_outDegree_eq_ncard_edgeSet [Finite V] (hT : T.IsTree) (o : V) :
    ∑ v ∈ (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset, hT.outDegree o v =
      T.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [← hT.sum_univ_outDegree_eq_ncard_edgeSet o]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv; omega

/-- At the root `o`, `T.inducedWeight f o` equals the sum of `f` over `hT.outEdgeFinset o o`. -/
theorem IsTree.inducedWeight_root_eq_sum_outEdgeFinset {M : Type*} [AddCommMonoid M] [Finite V]
    (hT : T.IsTree) (o : V) (f : T.EdgeLabeling M) :
    T.inducedWeight f o = ∑ e ∈ hT.outEdgeFinset o o, f e := by
  rw [inducedWeight_def]; congr 1; ext e
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, IsTree.mem_outEdgeFinset_iff,
    IsTree.mem_outEdgeSet_iff]
  refine ⟨fun he ↦ ?_, fun ⟨c, _, he⟩ ↦ ⟨e.property, he ▸ Sym2.mem_mk_left o c⟩⟩
  obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp he.2
  exact ⟨c, ⟨T.mem_edgeSet.mp (hc ▸ e.property), hT.isAncestor_root o c⟩, hc⟩

/-- At any non-root vertex `v ≠ o`, `T.inducedWeight f v` decomposes into `f (hT.parentEdge o hv)`
plus the sum of `f` over `hT.outEdgeFinset o v`. -/
theorem IsTree.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset {M : Type*}
    [AddCommMonoid M] [Finite V] (hT : T.IsTree) {o v : V} (hv : v ≠ o) (f : T.EdgeLabeling M) :
    T.inducedWeight f v = f (hT.parentEdge o hv) + ∑ e ∈ hT.outEdgeFinset o v, f e := by
  classical
  have hnotMem : hT.parentEdge o hv ∉ hT.outEdgeFinset o v := by
    rw [IsTree.mem_outEdgeFinset_iff, IsTree.mem_outEdgeSet_iff]
    rintro ⟨c, hc, hs⟩; rw [IsTree.parentEdge_coe] at hs
    rcases Sym2.eq_iff.mp hs with ⟨hpv, _⟩ | ⟨hpc, _⟩
    · exact (hT.isChild_treeParent hv).ne hpv
    · have hl1 := hc.vertexLength_eq; have hl2 := hT.vertexLength_treeParent_add_one hv
      rw [hpc] at hl2; omega
  have hins : (Set.toFinite {e : T.edgeSet | e.val ∈ T.incidenceSet v}).toFinset =
      insert (hT.parentEdge o hv) (hT.outEdgeFinset o v) := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      IsTree.mem_outEdgeFinset_iff, IsTree.mem_outEdgeSet_iff]
    refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp (T.mem_edgeSet.mp (hw ▸ e.property)) with
        hvc | hwv
      · exact Or.inr ⟨w, hvc, hw⟩
      · exact Or.inl (Subtype.ext (hw.trans (by
          rw [IsTree.parentEdge_coe, (hT.treeParent_eq_iff hv).mpr hwv, Sym2.eq_swap])))
    · rcases h with rfl | ⟨c, _, he⟩
      · exact ⟨(hT.parentEdge o hv).property, Sym2.mem_mk_right _ v⟩
      · exact ⟨e.property, he ▸ Sym2.mem_mk_left v c⟩
  rw [inducedWeight_def, hins, Finset.sum_insert (f := (f : T.edgeSet → M)) hnotMem]

/-- A bijective edge labeling `f : T.EdgeLabeling ℕ` of a rooted tree `(T, o)` is a **zero-sum
labeling** if for every vertex `v` with `1 ≤ hT.outDegree o v`, the sum of `f` over
`hT.outEdgeFinset o v` is `0` modulo `T.edgeSet.ncard + 1` when `T.edgeSet.ncard` is even and
modulo `T.edgeSet.ncard` when `T.edgeSet.ncard` is odd. -/
def IsTree.IsZeroSumLabeling [Finite T.edgeSet] (hT : T.IsTree) (o : V) (f : T.EdgeLabeling ℕ) :
    Prop :=
  T.IsBijectiveEdgeLabeling f ∧ ∀ v : V, 1 ≤ hT.outDegree o v →
    (∑ e ∈ hT.outEdgeFinset o v, f e) %
      (if Even T.edgeSet.ncard then T.edgeSet.ncard + 1 else T.edgeSet.ncard) = 0

lemma IsTree.isZeroSumLabeling_def [Finite T.edgeSet] (hT : T.IsTree) (o : V)
    (f : T.EdgeLabeling ℕ) :
    hT.IsZeroSumLabeling o f = (T.IsBijectiveEdgeLabeling f ∧ ∀ v : V, 1 ≤ hT.outDegree o v →
      (∑ e ∈ hT.outEdgeFinset o v, f e) %
        (if Even T.edgeSet.ncard then T.edgeSet.ncard + 1 else T.edgeSet.ncard) = 0) := rfl

@[simp, grind =] lemma IsTree.isZeroSumLabeling_iff [Finite T.edgeSet] (hT : T.IsTree) {o : V}
    {f : T.EdgeLabeling ℕ} :
    hT.IsZeroSumLabeling o f ↔ T.IsBijectiveEdgeLabeling f ∧ ∀ v : V, 1 ≤ hT.outDegree o v →
      (∑ e ∈ hT.outEdgeFinset o v, f e) %
        (if Even T.edgeSet.ncard then T.edgeSet.ncard + 1 else T.edgeSet.ncard) = 0 := Iff.rfl

/-- Characterization of `IsTree.IsZeroSumLabeling` over all vertices (including leaves). -/
theorem IsTree.isZeroSumLabeling_iff_forall [Finite T.edgeSet] (hT : T.IsTree) {o : V}
    {f : T.EdgeLabeling ℕ} :
    hT.IsZeroSumLabeling o f ↔ T.IsBijectiveEdgeLabeling f ∧ ∀ v : V,
      (∑ e ∈ hT.outEdgeFinset o v, f e) %
        (if Even T.edgeSet.ncard then T.edgeSet.ncard + 1 else T.edgeSet.ncard) = 0 := by
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : 1 ≤ hT.outDegree o v
  · exact h v hv
  · have h0 : (hT.outEdgeFinset o v).card = 0 := by rw [hT.card_outEdgeFinset_eq_outDegree]; omega
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty (f := (f : T.edgeSet → ℕ)), Nat.zero_mod]

lemma IsTree.IsZeroSumLabeling.isBijectiveEdgeLabeling [Finite T.edgeSet] {hT : T.IsTree}
    {o : V} {f : T.EdgeLabeling ℕ} (hf : hT.IsZeroSumLabeling o f) :
    T.IsBijectiveEdgeLabeling f := hf.1

/-- Under a zero-sum labeling `f` of `(T, o)`, every non-root vertex `v ≠ o` has induced weight
congruent to its incoming parent-edge label modulo `m'` (`m + 1` if `Even m`, else `m`). -/
theorem IsTree.IsZeroSumLabeling.inducedWeight_mod_eq_parentEdge [Finite V] {hT : T.IsTree}
    {o : V} {f : T.EdgeLabeling ℕ} (hf : hT.IsZeroSumLabeling o f) {v : V} (hv : v ≠ o) :
    T.inducedWeight f v %
        (if Even T.edgeSet.ncard then T.edgeSet.ncard + 1 else T.edgeSet.ncard) =
      f (hT.parentEdge o hv) %
        (if Even T.edgeSet.ncard then T.edgeSet.ncard + 1 else T.edgeSet.ncard) := by
  have h0 := (hT.isZeroSumLabeling_iff_forall.mp hf).2 v
  rw [hT.inducedWeight_ne_root_eq_parentEdge_add_sum_outEdgeFinset hv f, Nat.add_mod, h0,
    add_zero, Nat.mod_mod]

/-- Under a bijective edge labeling `f`, if `(hT.outEdgeFinset o v).image f = D`, then the sum of
`f` over `hT.outEdgeFinset o v` equals `∑ a ∈ D, a`. -/
theorem IsTree.sum_outEdgeFinset_eq_sum_of_image_eq [Finite T.edgeSet] (hT : T.IsTree) {o v : V}
    {f : T.EdgeLabeling ℕ} {D : Finset ℕ}
    (himg : (hT.outEdgeFinset o v).image f = D) (hf : T.IsBijectiveEdgeLabeling f) :
    ∑ e ∈ hT.outEdgeFinset o v, f e = ∑ a ∈ D, a := by
  classical
  rw [← himg]
  exact (Finset.sum_image (g := (f : T.edgeSet → ℕ)) (f := id)
    fun _ _ _ _ h ↦ hf.injective h).symm

private lemma exists_bijOn_of_ncard_eq {α : Type*} {s : Set α} {t : Set ℕ}
    (hs : s.Finite) (ht : t.Finite) (hcard : s.ncard = t.ncard) :
    ∃ g : α → ℕ, Set.BijOn g s t := by
  classical
  have _ : Finite s := hs.to_subtype
  have _ : Finite t := ht.to_subtype
  let eqv : s ≃ t := (Finite.equivFinOfCardEq (Nat.card_coe_set_eq s)).trans
    (Finite.equivFinOfCardEq ((Nat.card_coe_set_eq t).trans hcard.symm)).symm
  let g : α → ℕ := fun a ↦ if ha : a ∈ s then (eqv ⟨a, ha⟩).val else 0
  refine ⟨g, fun a ha ↦ by simp only [g, ha, ↓reduceDIte]; exact (eqv ⟨a, ha⟩).property,
    fun a₁ ha₁ a₂ ha₂ heq ↦ ?_,
    fun x hx ↦ ⟨(eqv.symm ⟨x, hx⟩).val, (eqv.symm ⟨x, hx⟩).property, by simp [g]⟩⟩
  simp only [g, ha₁, ha₂, ↓reduceDIte] at heq
  exact congrArg Subtype.val (eqv.injective (Subtype.ext heq))

private lemma exists_bijOn_pin_subset {α : Type*} {s E₀ : Set α} {t B₀ : Set ℕ}
    (hs : s.Finite) (ht : t.Finite) (hE₀ : E₀ ⊆ s) (hB₀ : B₀ ⊆ t)
    (hcard : s.ncard = t.ncard) (hcard₀ : E₀.ncard = B₀.ncard) :
    ∃ g : α → ℕ, Set.BijOn g s t ∧ g '' E₀ = B₀ := by
  classical
  have hE₀_fin : E₀.Finite := hs.subset hE₀
  have hB₀_fin : B₀.Finite := ht.subset hB₀
  have hsdiff_card : (s \ E₀).ncard = (t \ B₀).ncard := by
    rw [Set.ncard_sdiff hE₀ hE₀_fin, Set.ncard_sdiff hB₀ hB₀_fin, hcard, hcard₀]
  obtain ⟨g₀, hg₀⟩ := exists_bijOn_of_ncard_eq hE₀_fin hB₀_fin hcard₀
  obtain ⟨g₁, hg₁⟩ := exists_bijOn_of_ncard_eq hs.sdiff ht.sdiff hsdiff_card
  let g : α → ℕ := fun a ↦ if a ∈ E₀ then g₀ a else g₁ a
  have hE₀_img : g '' E₀ = B₀ := by
    rw [← hg₀.image_eq]
    exact Set.image_congr fun a ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ha h
  have hsdiff_img : g '' (s \ E₀) = t \ B₀ := by
    rw [← hg₁.image_eq]
    exact Set.image_congr fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha.2
  have hs_img : g '' s = t := by
    rw [← Set.union_sdiff_cancel hE₀, Set.image_union, hE₀_img, hsdiff_img,
      Set.union_sdiff_cancel hB₀]
  refine ⟨g, ⟨fun a ha ↦ hs_img ▸ Set.mem_image_of_mem g ha, ?_, fun x hx ↦ hs_img ▸ hx⟩, hE₀_img⟩
  intro a₁ ha₁ a₂ ha₂ heq
  by_cases h₁ : a₁ ∈ E₀ <;> by_cases h₂ : a₂ ∈ E₀
  · simp only [g, h₁, h₂, ↓reduceIte] at heq; exact hg₀.injOn h₁ h₂ heq
  · simp only [g, h₁, h₂, ↓reduceIte] at heq
    exact ((hg₁.mapsTo ⟨ha₂, h₂⟩).2 (heq ▸ hg₀.mapsTo h₁)).elim
  · simp only [g, h₁, h₂, ↓reduceIte] at heq
    exact ((hg₁.mapsTo ⟨ha₁, h₁⟩).2 (heq.symm ▸ hg₀.mapsTo h₂)).elim
  · simp only [g, h₁, h₂, ↓reduceIte] at heq; exact hg₁.injOn ⟨ha₁, h₁⟩ ⟨ha₂, h₂⟩ heq

private lemma exists_bijOn_sigma_of_partition_pin_subset {V E : Type*} [Finite V] [Finite E]
    (outSet : V → Set E) (eqv : E ≃ Σ v : V, outSet v)
    (heqv_symm : ∀ p : Σ v : V, outSet v, eqv.symm p = p.2.val) (D : V → Finset ℕ)
    (hdisj : ((Set.toFinite {v : V | 1 ≤ (outSet v).ncard}).toFinset : Set V).PairwiseDisjoint D)
    (hbiUnion : ((Set.toFinite {v : V | 1 ≤ (outSet v).ncard}).toFinset).biUnion D =
      Finset.Icc 1 (Set.univ : Set E).ncard)
    (hempty : ∀ v ∉ (Set.toFinite {v : V | 1 ≤ (outSet v).ncard}).toFinset, D v = ∅)
    (hcard : ∀ v ∈ (Set.toFinite {v : V | 1 ≤ (outSet v).ncard}).toFinset,
      (D v).card = (outSet v).ncard)
    {v₀ : V} {E₀ : Set E} {B₀ : Finset ℕ}
    (hE₀ : E₀ ⊆ outSet v₀) (hB₀ : B₀ ⊆ D v₀) (hcard₀ : E₀.ncard = B₀.card) :
    ∃ f : E → ℕ, Set.BijOn f Set.univ (Set.Icc 1 (Set.univ : Set E).ncard) ∧
      (∀ v : V, f '' outSet v = (D v : Set ℕ)) ∧ f '' E₀ = (B₀ : Set ℕ) := by
  classical
  let I := (Set.toFinite {v : V | 1 ≤ (outSet v).ncard}).toFinset
  have hncard_all : ∀ v : V, (outSet v).ncard = (D v : Set ℕ).ncard := fun v ↦ by
    rw [Set.ncard_coe_finset]
    by_cases hv : v ∈ I
    · exact (hcard v hv).symm
    · rw [hempty v hv, Finset.card_empty]
      simp only [I, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv; omega
  have hex : ∀ v : V, ∃ g : E → ℕ, Set.BijOn g (outSet v) (D v : Set ℕ) ∧
      (v = v₀ → g '' E₀ = (B₀ : Set ℕ)) := fun v ↦ by
    by_cases hv₀ : v = v₀
    · subst hv₀
      obtain ⟨g, hg, hpin⟩ := exists_bijOn_pin_subset (Set.toFinite _) (D v).finite_toSet
        hE₀ (Finset.coe_subset.mpr hB₀) (hncard_all v) (by rw [Set.ncard_coe_finset, hcard₀])
      exact ⟨g, hg, fun _ ↦ hpin⟩
    · obtain ⟨g, hg⟩ := exists_bijOn_of_ncard_eq (Set.toFinite _) (D v).finite_toSet (hncard_all v)
      exact ⟨g, hg, fun h ↦ absurd h hv₀⟩
  choose g hg_bij hg_pin using hex
  let f : E → ℕ := fun e ↦ g (eqv e).1 e
  have hf_eq : ∀ (v : V) (e : E), e ∈ outSet v → f e = g v e := fun v e he ↦ by
    have hp : eqv.symm ⟨v, e, he⟩ = e := heqv_symm ⟨v, e, he⟩
    exact congrArg (fun u ↦ g u e) (by rw [← hp, Equiv.apply_symm_apply])
  have hf_img : ∀ v : V, f '' outSet v = (D v : Set ℕ) := fun v ↦ by
    rw [← (hg_bij v).image_eq]; exact Set.image_congr fun e he ↦ hf_eq v e he
  have hf_pin : f '' E₀ = (B₀ : Set ℕ) := by
    rw [← hg_pin v₀ rfl]; exact Set.image_congr fun e he ↦ hf_eq v₀ e (hE₀ he)
  have he_mem : ∀ e : E, e ∈ outSet (eqv e).1 := fun e ↦ by
    let p := eqv e
    have hval : (p.2 : E) = e := (heqv_symm p).symm.trans (Equiv.symm_apply_apply eqv e)
    have hp2 : (p.2 : E) ∈ outSet p.1 := p.2.property
    rwa [hval] at hp2
  refine ⟨f, ⟨fun e _ ↦ ?_, fun e₁ _ e₂ _ hfeq ↦ ?_, fun x hx ↦ ?_⟩, hf_img, hf_pin⟩
  · let v := (eqv e).1
    have hfe : f e ∈ D v :=
      show f e ∈ (D v : Set ℕ) from hf_img v ▸ Set.mem_image_of_mem f (he_mem e)
    have hvI : v ∈ I := by by_contra h; exact Finset.notMem_empty _ (hempty v h ▸ hfe)
    exact Finset.mem_Icc.mp (hbiUnion ▸ Finset.mem_biUnion.mpr ⟨v, hvI, hfe⟩)
  · let v₁ := (eqv e₁).1; let v₂ := (eqv e₂).1
    have hm₁ : f e₁ ∈ D v₁ :=
      show f e₁ ∈ (D v₁ : Set ℕ) from hf_img v₁ ▸ Set.mem_image_of_mem f (he_mem e₁)
    have hm₂ : f e₂ ∈ D v₂ :=
      show f e₂ ∈ (D v₂ : Set ℕ) from hf_img v₂ ▸ Set.mem_image_of_mem f (he_mem e₂)
    have hv₁I : v₁ ∈ I := by by_contra h; exact Finset.notMem_empty _ (hempty v₁ h ▸ hm₁)
    have hv₂I : v₂ ∈ I := by by_contra h; exact Finset.notMem_empty _ (hempty v₂ h ▸ hm₂)
    have hv_eq : v₁ = v₂ := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hv₁I hv₂I hne) hm₁ (hfeq ▸ hm₂)
    have hg_eq : g v₁ e₁ = g v₁ e₂ := by
      rw [← hf_eq v₁ e₁ (he_mem e₁), hfeq, hf_eq v₂ e₂ (he_mem e₂), hv_eq]
    exact (hg_bij v₁).injOn (he_mem e₁) (hv_eq ▸ he_mem e₂) hg_eq
  · obtain ⟨v, _, hxv⟩ := Finset.mem_biUnion.mp (hbiUnion.symm ▸ Finset.mem_Icc.mpr hx)
    obtain ⟨e, _, rfl⟩ : x ∈ f '' outSet v := by rw [hf_img v]; exact hxv
    exact ⟨e, Set.mem_univ e, rfl⟩

/-- **Out-edge partition assembly with subset pinning**: given a partition `D : V → Finset ℕ` of
`Finset.Icc 1 T.edgeSet.ncard` indexed by `I = {v | 1 ≤ hT.outDegree o v}` matching outgoing
degrees, together with `E₀ ⊆ hT.outEdgeFinset o v₀` and `B₀ ⊆ D v₀` of equal cardinality, there
exists a bijective edge labeling `f` realizing `(hT.outEdgeFinset o v).image f = D v` for every `v`
and `E₀.image f = B₀`. -/
theorem IsTree.exists_bijectiveEdgeLabeling_of_partition_pin_subset [Finite V] (hT : T.IsTree)
    (o : V) (D : V → Finset ℕ)
    (hdisj : ((Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset : Set V).PairwiseDisjoint D)
    (hbiUnion : ((Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset).biUnion D =
      Finset.Icc 1 T.edgeSet.ncard)
    (hempty : ∀ v ∉ (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset, D v = ∅)
    (hcard : ∀ v ∈ (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset,
      (D v).card = hT.outDegree o v)
    {v₀ : V} {E₀ : Finset T.edgeSet} {B₀ : Finset ℕ}
    (hE₀ : E₀ ⊆ hT.outEdgeFinset o v₀) (hB₀ : B₀ ⊆ D v₀) (hcard₀ : E₀.card = B₀.card) :
    ∃ f : T.EdgeLabeling ℕ, T.IsBijectiveEdgeLabeling f ∧
      (∀ v : V, (hT.outEdgeFinset o v).image f = D v) ∧ E₀.image f = B₀ := by
  classical
  have hcard_univ : (Set.univ : Set T.edgeSet).ncard = T.edgeSet.ncard := by
    rw [Set.ncard_univ, Nat.card_coe_set_eq]
  obtain ⟨f₀, hf₀, himg, hpin⟩ := exists_bijOn_sigma_of_partition_pin_subset (hT.outEdgeSet o)
    (hT.edgeEquivSigmaOutEdgeSet o) (fun _ ↦ rfl) D hdisj (hcard_univ ▸ hbiUnion) hempty hcard
    (by simpa [hT.coe_outEdgeFinset] using Finset.coe_subset.mpr hE₀) hB₀
    (by rw [Set.ncard_coe_finset, hcard₀])
  let f : T.EdgeLabeling ℕ := f₀
  refine ⟨f, isBijectiveEdgeLabeling_iff.mpr (hcard_univ ▸ hf₀), fun v ↦ ?_, ?_⟩
  · apply Finset.coe_injective; simpa [f, hT.coe_outEdgeFinset] using himg v
  · apply Finset.coe_injective; simpa [f] using hpin

/-- **Out-edge partition assembly**: given a partition `D : V → Finset ℕ` of
`Finset.Icc 1 T.edgeSet.ncard` indexed by `{v | 1 ≤ hT.outDegree o v}` matching outgoing degrees,
there exists a bijective edge labeling `f` realizing `(hT.outEdgeFinset o v).image f = D v` for
every vertex `v`. -/
theorem IsTree.exists_bijectiveEdgeLabeling_of_partition [Finite V] (hT : T.IsTree)
    (o : V) (D : V → Finset ℕ)
    (hdisj : ((Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset : Set V).PairwiseDisjoint D)
    (hbiUnion : ((Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset).biUnion D =
      Finset.Icc 1 T.edgeSet.ncard)
    (hempty : ∀ v ∉ (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset, D v = ∅)
    (hcard : ∀ v ∈ (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset,
      (D v).card = hT.outDegree o v) :
    ∃ f : T.EdgeLabeling ℕ, T.IsBijectiveEdgeLabeling f ∧
      ∀ v : V, (hT.outEdgeFinset o v).image f = D v := by
  classical
  obtain ⟨f, hf, himg, -⟩ := hT.exists_bijectiveEdgeLabeling_of_partition_pin_subset o D
    hdisj hbiUnion hempty hcard (v₀ := o) (E₀ := ∅) (B₀ := ∅)
    (Finset.empty_subset _) (Finset.empty_subset _) rfl
  exact ⟨f, hf, himg⟩

/-- **Out-edge partition assembly with edge pinning**: given a partition `D : V → Finset ℕ` of
`Finset.Icc 1 T.edgeSet.ncard` indexed by `{v | 1 ≤ hT.outDegree o v}` matching outgoing degrees,
together with `e₀ ∈ hT.outEdgeSet o v₀` and `x₀ ∈ D v₀`, there exists a bijective edge labeling `f`
realizing `(hT.outEdgeFinset o v).image f = D v` for every `v` and `f e₀ = x₀`. -/
theorem IsTree.exists_bijectiveEdgeLabeling_of_partition_pin_edge [Finite V] (hT : T.IsTree)
    (o : V) (D : V → Finset ℕ)
    (hdisj : ((Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset : Set V).PairwiseDisjoint D)
    (hbiUnion : ((Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset).biUnion D =
      Finset.Icc 1 T.edgeSet.ncard)
    (hempty : ∀ v ∉ (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset, D v = ∅)
    (hcard : ∀ v ∈ (Set.toFinite {v : V | 1 ≤ hT.outDegree o v}).toFinset,
      (D v).card = hT.outDegree o v)
    {v₀ : V} {e₀ : T.edgeSet} {x₀ : ℕ}
    (he₀ : e₀ ∈ hT.outEdgeSet o v₀) (hx₀ : x₀ ∈ D v₀) :
    ∃ f : T.EdgeLabeling ℕ, T.IsBijectiveEdgeLabeling f ∧
      (∀ v : V, (hT.outEdgeFinset o v).image f = D v) ∧ f e₀ = x₀ := by
  classical
  obtain ⟨f, hf, himg, hpin⟩ := hT.exists_bijectiveEdgeLabeling_of_partition_pin_subset o D
    hdisj hbiUnion hempty hcard (v₀ := v₀) (E₀ := {e₀}) (B₀ := {x₀})
    (Finset.singleton_subset_iff.mpr ((hT.mem_outEdgeFinset_iff).mpr he₀))
    (Finset.singleton_subset_iff.mpr hx₀) (by simp)
  rw [Finset.image_singleton (f := (f : T.edgeSet → ℕ)), Finset.singleton_inj] at hpin
  exact ⟨f, hf, himg, hpin⟩

end RootedTreeLabeling

/-! ### 3. Rooted-Forest Outgoing Edges and Zero-Sum Labelings -/

section RootedForestLabeling

variable {V : Type*} {F : SimpleGraph V} {roots : Set V}

/-- The incoming edge from `hF.forestParent v` to a non-root vertex `v ∉ roots` in `(F, roots)`. -/
noncomputable def IsRootedForest.parentEdge (hF : F.IsRootedForest roots) {v : V}
    (hv : v ∉ roots) : F.edgeSet :=
  ⟨s(hF.forestParent v, v), F.mem_edgeSet.mpr (hF.adj_forestParent_of_notMem_roots hv).symm⟩

lemma IsRootedForest.parentEdge_def (hF : F.IsRootedForest roots) {v : V} (hv : v ∉ roots) :
    hF.parentEdge hv =
      ⟨s(hF.forestParent v, v),
        F.mem_edgeSet.mpr (hF.adj_forestParent_of_notMem_roots hv).symm⟩ := rfl

@[simp] lemma IsRootedForest.parentEdge_coe (hF : F.IsRootedForest roots) {v : V} (hv : v ∉ roots) :
    (hF.parentEdge hv : Sym2 V) = s(hF.forestParent v, v) := rfl

/-- Distinct non-root vertices in a rooted forest have distinct incoming parent edges. -/
theorem IsRootedForest.parentEdge_injective (hF : F.IsRootedForest roots) {v₁ v₂ : V}
    (hv₁ : v₁ ∉ roots) (hv₂ : v₂ ∉ roots)
    (h : hF.parentEdge hv₁ = hF.parentEdge hv₂) : v₁ = v₂ := by
  have heq : hF.edgeEquivNonRoot.symm ⟨v₁, hv₁⟩ = hF.edgeEquivNonRoot.symm ⟨v₂, hv₂⟩ :=
    Subtype.ext (Sym2.eq_swap.trans ((congrArg Subtype.val h).trans Sym2.eq_swap))
  exact congrArg Subtype.val (hF.edgeEquivNonRoot.symm.injective heq)

private lemma IsRootedForest.adj_iff_forestParent (hF : F.IsRootedForest roots) {u v : V} :
    F.Adj u v ↔ (u ∉ roots ∧ hF.forestParent u = v) ∨ (v ∉ roots ∧ hF.forestParent v = u) := by
  refine ⟨fun huv ↦ ?_, fun h ↦ h.elim (fun ⟨hu, rfl⟩ ↦ hF.adj_forestParent_of_notMem_roots hu)
    fun ⟨hv, rfl⟩ ↦ (hF.adj_forestParent_of_notMem_roots hv).symm⟩
  have hroot := hF.rootOf_eq_of_adj huv
  have hstep : F.dist u (hF.rootOf u) = F.dist v (hF.rootOf u) + 1 ∨
      F.dist v (hF.rootOf u) = F.dist u (hF.rootOf u) + 1 := by
    simpa only [dist_comm] using hF.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable
      (hF.rootOf u) huv (hF.reachable_rootOf u).symm
  rcases hstep with hu_gt | hv_gt
  · have hu_not : u ∉ roots := fun hr ↦ by
      rw [hF.rootOf_eq_of_mem_roots hr, dist_self] at hu_gt; omega
    exact Or.inl ⟨hu_not, (hF.forestParent_eq_iff u v).mpr
      (Or.inr ⟨fun h ↦ hu_not (h ▸ hF.rootOf_mem_roots u), huv, by omega⟩)⟩
  · have hv_not : v ∉ roots := fun hr ↦ by
      have hrr := hF.rootOf_eq_of_mem_roots hr
      rw [← hroot] at hrr; rw [hrr, dist_self] at hv_gt; omega
    exact Or.inr ⟨hv_not, (hF.forestParent_eq_iff v u).mpr
      (Or.inr ⟨fun h ↦ hv_not (h ▸ hF.rootOf_mem_roots v), huv.symm, by rw [← hroot]; omega⟩)⟩

/-- The set of outgoing edges from `v` to its children in a rooted forest `(F, roots)`. -/
def IsRootedForest.outEdgeSet (hF : F.IsRootedForest roots) (v : V) : Set F.edgeSet :=
  {e : F.edgeSet | ∃ c : V, c ∉ roots ∧ hF.forestParent c = v ∧ e.val = s(v, c)}

lemma IsRootedForest.outEdgeSet_def (hF : F.IsRootedForest roots) (v : V) :
    hF.outEdgeSet v =
      {e : F.edgeSet | ∃ c : V, c ∉ roots ∧ hF.forestParent c = v ∧ e.val = s(v, c)} := rfl

@[simp, grind =] lemma IsRootedForest.mem_outEdgeSet_iff (hF : F.IsRootedForest roots)
    {v : V} {e : F.edgeSet} :
    e ∈ hF.outEdgeSet v ↔ ∃ c : V, c ∉ roots ∧ hF.forestParent c = v ∧ e.val = s(v, c) := Iff.rfl

/-- The `Finset` of outgoing edges from `v` in a finite-edge rooted forest `(F, roots)`. -/
noncomputable def IsRootedForest.outEdgeFinset (hF : F.IsRootedForest roots) [Finite F.edgeSet]
    (v : V) : Finset F.edgeSet :=
  (Set.toFinite (hF.outEdgeSet v)).toFinset

lemma IsRootedForest.outEdgeFinset_def (hF : F.IsRootedForest roots) [Finite F.edgeSet] (v : V) :
    hF.outEdgeFinset v = (Set.toFinite (hF.outEdgeSet v)).toFinset := rfl

@[simp, grind =] lemma IsRootedForest.mem_outEdgeFinset_iff (hF : F.IsRootedForest roots)
    [Finite F.edgeSet] {v : V} {e : F.edgeSet} :
    e ∈ hF.outEdgeFinset v ↔ e ∈ hF.outEdgeSet v := Set.Finite.mem_toFinset _

@[simp, norm_cast] lemma IsRootedForest.coe_outEdgeFinset (hF : F.IsRootedForest roots)
    [Finite F.edgeSet] (v : V) :
    (hF.outEdgeFinset v : Set F.edgeSet) = hF.outEdgeSet v := Set.Finite.coe_toFinset _

/-- The outgoing degree `|E^+(v)|` of `v` in a rooted forest `(F, roots)`. -/
noncomputable def IsRootedForest.outDegree (hF : F.IsRootedForest roots) (v : V) : ℕ :=
  (hF.outEdgeSet v).ncard

lemma IsRootedForest.outDegree_def (hF : F.IsRootedForest roots) (v : V) :
    hF.outDegree v = (hF.outEdgeSet v).ncard := rfl

/-- On a finite-edge rooted forest, `(hF.outEdgeFinset v).card` equals `hF.outDegree v`. -/
theorem IsRootedForest.card_outEdgeFinset_eq_outDegree (hF : F.IsRootedForest roots)
    [Finite F.edgeSet] (v : V) : (hF.outEdgeFinset v).card = hF.outDegree v := by
  rw [IsRootedForest.outEdgeFinset_def, IsRootedForest.outDegree_def, ← Set.ncard_coe_finset,
    Set.Finite.coe_toFinset]

private noncomputable def IsRootedForest.outEdgeSetEquivChildren (hF : F.IsRootedForest roots)
    (v : V) : hF.outEdgeSet v ≃ {c : V // c ∉ roots ∧ hF.forestParent c = v} := by
  refine (Equiv.ofBijective
    (fun c : {c : V // c ∉ roots ∧ hF.forestParent c = v} ↦
      (⟨⟨s(v, c.val), F.mem_edgeSet.mpr (by
        have hadj := (hF.adj_forestParent_of_notMem_roots c.property.1).symm
        rwa [c.property.2] at hadj)⟩, ⟨c.val, c.property.1, c.property.2, rfl⟩⟩ : hF.outEdgeSet v))
    ⟨?_, ?_⟩).symm
  · intro ⟨c₁, hc₁, hp₁⟩ ⟨c₂, hc₂, hp₂⟩ h
    rcases Sym2.eq_iff.mp (congrArg (fun x : hF.outEdgeSet v ↦ x.val.val) h) with
      ⟨_, h12⟩ | ⟨h1, _⟩
    · exact Subtype.ext h12
    · have hadj := hF.adj_forestParent_of_notMem_roots hc₂
      rw [hp₂, h1] at hadj; exact (F.loopless.irrefl _ hadj).elim
  · exact fun ⟨_, c, hc, hp, he⟩ ↦ ⟨⟨c, hc, hp⟩, Subtype.ext (Subtype.ext he.symm)⟩

/-- At any root `r ∈ roots`, `hF.outDegree r` equals `(F.neighborSet r).ncard`. -/
theorem IsRootedForest.outDegree_of_mem_roots_eq_ncard_neighborSet
    (hF : F.IsRootedForest roots) {r : V} (hr : r ∈ roots) :
    hF.outDegree r = (F.neighborSet r).ncard := by
  have hset : {c : V | c ∉ roots ∧ hF.forestParent c = r} = F.neighborSet r := by
    ext c; simp only [Set.mem_ofPred_eq, mem_neighborSet, hF.adj_iff_forestParent]
    exact ⟨fun ⟨hc, hp⟩ ↦ Or.inr ⟨hc, hp⟩, fun h ↦ h.resolve_left fun ⟨hr', _⟩ ↦ hr' hr⟩
  rw [IsRootedForest.outDegree_def, ← Nat.card_coe_set_eq,
    Nat.card_congr (hF.outEdgeSetEquivChildren r), ← Set.coe_ofPred, Nat.card_coe_set_eq, hset]

/-- At any non-root vertex `v ∉ roots`, `hF.outDegree v + 1` equals `(F.neighborSet v).ncard`. -/
theorem IsRootedForest.outDegree_add_one_of_notMem_roots_eq_ncard_neighborSet [Finite V]
    (hF : F.IsRootedForest roots) {v : V} (hv : v ∉ roots) :
    hF.outDegree v + 1 = (F.neighborSet v).ncard := by
  have hnotMem : hF.forestParent v ∉ {c : V | c ∉ roots ∧ hF.forestParent c = v} := by
    rintro ⟨hp_not, hp_eq⟩
    have hd1 := hF.dist_forestParent_add_one hv
    have hd2 := hF.dist_forestParent_add_one hp_not
    have hroot := hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hv)
    rw [hp_eq, ← hroot] at hd2; omega
  have hset : F.neighborSet v =
      insert (hF.forestParent v) {c : V | c ∉ roots ∧ hF.forestParent c = v} := by
    ext w; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_ofPred_eq,
      hF.adj_iff_forestParent]
    exact ⟨fun h ↦ h.elim (fun ⟨_, hp⟩ ↦ Or.inl hp.symm) Or.inr,
      fun h ↦ h.elim (fun hw ↦ Or.inl ⟨hv, hw.symm⟩) Or.inr⟩
  have hcard : hF.outDegree v = {c : V | c ∉ roots ∧ hF.forestParent c = v}.ncard := by
    rw [IsRootedForest.outDegree_def, ← Nat.card_coe_set_eq,
      Nat.card_congr (hF.outEdgeSetEquivChildren v), ← Set.coe_ofPred, Nat.card_coe_set_eq]
  rw [hcard, hset, Set.ncard_insert_of_notMem hnotMem (Set.toFinite _)]

/-- Outgoing edge sets of distinct vertices in `(F, roots)` are disjoint. -/
theorem IsRootedForest.pairwiseDisjoint_outEdgeSet (hF : F.IsRootedForest roots) :
    (Set.univ : Set V).PairwiseDisjoint hF.outEdgeSet := by
  intro u _ v _ huv; refine Set.disjoint_left.mpr ?_
  rintro e ⟨c₁, hc₁, hp₁, he₁⟩ ⟨c₂, hc₂, hp₂, he₂⟩
  rcases Sym2.eq_iff.mp (he₁.symm.trans he₂) with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
  · exact huv rfl
  · have hd₁ := hF.dist_forestParent_add_one hc₁
    have hd₂ := hF.dist_forestParent_add_one hc₂
    have hroot := hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hc₁)
    rw [hp₁] at hd₁ hroot; rw [hp₂, ← hroot] at hd₂; omega

/-- Every edge of `F` belongs to `hF.outEdgeSet v` for some vertex `v`. -/
theorem IsRootedForest.iUnion_outEdgeSet_eq_univ (hF : F.IsRootedForest roots) :
    ⋃ v : V, hF.outEdgeSet v = Set.univ := by
  ext ⟨e, he⟩
  simp only [Set.mem_iUnion, IsRootedForest.mem_outEdgeSet_iff, Set.mem_univ, iff_true]
  induction e using Sym2.ind with
  | _ u v =>
    rcases hF.adj_iff_forestParent.mp (F.mem_edgeSet.mp he) with ⟨hu, hp⟩ | ⟨hv, hp⟩
    · exact ⟨v, u, hu, hp, Sym2.eq_swap⟩
    · exact ⟨u, v, hv, hp, rfl⟩

/-- Canonical bijection between `F.edgeSet` and the sigma-type of forest outgoing edge sets. -/
noncomputable def IsRootedForest.edgeEquivSigmaOutEdgeSet (hF : F.IsRootedForest roots) :
    F.edgeSet ≃ Σ v : V, hF.outEdgeSet v := by
  refine (Equiv.ofBijective (fun p : Σ v : V, hF.outEdgeSet v ↦ p.2.val) ⟨?_, ?_⟩).symm
  · rintro ⟨u, e₁, he₁⟩ ⟨v, _, he₂⟩ h; dsimp only at h; subst h
    by_cases huv : u = v
    · subst huv; rfl
    · exact (Set.disjoint_left.mp (hF.pairwiseDisjoint_outEdgeSet trivial trivial huv)
        he₁ he₂).elim
  · intro e
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp (show e ∈ ⋃ v : V, hF.outEdgeSet v by
      rw [hF.iUnion_outEdgeSet_eq_univ]; trivial)
    exact ⟨⟨v, e, hv⟩, rfl⟩

@[simp] lemma IsRootedForest.edgeEquivSigmaOutEdgeSet_symm_apply (hF : F.IsRootedForest roots)
    (p : Σ v : V, hF.outEdgeSet v) :
    hF.edgeEquivSigmaOutEdgeSet.symm p = p.2.val := rfl

/-- On a finite rooted forest, the sum of `hF.outDegree v` over `{v | 1 ≤ hF.outDegree v}` equals
`F.edgeSet.ncard`. -/
theorem IsRootedForest.sum_outDegree_eq_ncard_edgeSet [Finite V] (hF : F.IsRootedForest roots) :
    ∑ v ∈ (Set.toFinite {v : V | 1 ≤ hF.outDegree v}).toFinset, hF.outDegree v =
      F.edgeSet.ncard := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have huniv : ∑ v : V, hF.outDegree v = F.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr hF.edgeEquivSigmaOutEdgeSet, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, IsRootedForest.outDegree_def]
  rw [← huniv]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv; omega

/-- At any root `r ∈ roots`, `F.inducedWeight f r` equals the sum of `f` over
`hF.outEdgeFinset r`. -/
theorem IsRootedForest.inducedWeight_of_mem_roots_eq_sum_outEdgeFinset {M : Type*}
    [AddCommMonoid M] [Finite V] (hF : F.IsRootedForest roots) {r : V} (hr : r ∈ roots)
    (f : F.EdgeLabeling M) :
    F.inducedWeight f r = ∑ e ∈ hF.outEdgeFinset r, f e := by
  rw [inducedWeight_def]; congr 1; ext e
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, IsRootedForest.mem_outEdgeFinset_iff,
    IsRootedForest.mem_outEdgeSet_iff]
  refine ⟨fun he ↦ ?_, fun ⟨c, _, _, he⟩ ↦ ⟨e.property, he ▸ Sym2.mem_mk_left r c⟩⟩
  obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.mp he.2
  rcases hF.adj_iff_forestParent.mp (F.mem_edgeSet.mp
      (hc ▸ e.property)) with ⟨hr', _⟩ | ⟨hc_not, hp⟩
  · exact absurd hr hr'
  · exact ⟨c, hc_not, hp, hc⟩

/-- At any non-root vertex `v ∉ roots`, `F.inducedWeight f v` decomposes into
`f (hF.parentEdge hv)` plus the sum of `f` over `hF.outEdgeFinset v`. -/
theorem IsRootedForest.inducedWeight_of_notMem_roots_eq_parentEdge_add_sum_outEdgeFinset
    {M : Type*} [AddCommMonoid M] [Finite V] (hF : F.IsRootedForest roots) {v : V}
    (hv : v ∉ roots) (f : F.EdgeLabeling M) :
    F.inducedWeight f v = f (hF.parentEdge hv) + ∑ e ∈ hF.outEdgeFinset v, f e := by
  classical
  have hnotMem : hF.parentEdge hv ∉ hF.outEdgeFinset v := by
    rw [IsRootedForest.mem_outEdgeFinset_iff, IsRootedForest.mem_outEdgeSet_iff]
    rintro ⟨c, hc, hp, hs⟩; rw [IsRootedForest.parentEdge_coe] at hs
    rcases Sym2.eq_iff.mp hs with ⟨hpv, _⟩ | ⟨hpc, _⟩
    · exact (F.ne_of_adj (hF.adj_forestParent_of_notMem_roots hv)) hpv.symm
    · have hd1 := hF.dist_forestParent_add_one hv
      have hd2 := hF.dist_forestParent_add_one hc
      have hroot := hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hv)
      rw [hpc] at hd1 hroot; rw [hp, ← hroot] at hd2; omega
  have hins : (Set.toFinite {e : F.edgeSet | e.val ∈ F.incidenceSet v}).toFinset =
      insert (hF.parentEdge hv) (hF.outEdgeFinset v) := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      IsRootedForest.mem_outEdgeFinset_iff, IsRootedForest.mem_outEdgeSet_iff]
    refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      rcases hF.adj_iff_forestParent.mp (F.mem_edgeSet.mp
          (hw ▸ e.property)) with ⟨_, hp⟩ | ⟨hw_not, hp⟩
      · exact Or.inl (Subtype.ext
          (hw.trans (by rw [IsRootedForest.parentEdge_coe, hp, Sym2.eq_swap])))
      · exact Or.inr ⟨w, hw_not, hp, hw⟩
    · rcases h with rfl | ⟨c, _, _, he⟩
      · exact ⟨(hF.parentEdge hv).property, Sym2.mem_mk_right _ v⟩
      · exact ⟨e.property, he ▸ Sym2.mem_mk_left v c⟩
  rw [inducedWeight_def, hins, Finset.sum_insert (f := (f : F.edgeSet → M)) hnotMem]

/-- A bijective edge labeling `f : F.EdgeLabeling ℕ` of a rooted forest `(F, roots)` is a
**zero-sum labeling** if for every vertex `v` with `1 ≤ hF.outDegree v`, the sum of `f` over
`hF.outEdgeFinset v` is `0` modulo `F.edgeSet.ncard + 1` when `F.edgeSet.ncard` is even and modulo
`F.edgeSet.ncard` when `F.edgeSet.ncard` is odd. -/
def IsRootedForest.IsZeroSumLabeling [Finite F.edgeSet] (hF : F.IsRootedForest roots)
    (f : F.EdgeLabeling ℕ) : Prop :=
  F.IsBijectiveEdgeLabeling f ∧ ∀ v : V, 1 ≤ hF.outDegree v →
    (∑ e ∈ hF.outEdgeFinset v, f e) %
      (if Even F.edgeSet.ncard then F.edgeSet.ncard + 1 else F.edgeSet.ncard) = 0

lemma IsRootedForest.isZeroSumLabeling_def [Finite F.edgeSet] (hF : F.IsRootedForest roots)
    (f : F.EdgeLabeling ℕ) :
    hF.IsZeroSumLabeling f = (F.IsBijectiveEdgeLabeling f ∧ ∀ v : V, 1 ≤ hF.outDegree v →
      (∑ e ∈ hF.outEdgeFinset v, f e) %
        (if Even F.edgeSet.ncard then F.edgeSet.ncard + 1 else F.edgeSet.ncard) = 0) := rfl

@[simp, grind =] lemma IsRootedForest.isZeroSumLabeling_iff [Finite F.edgeSet]
    (hF : F.IsRootedForest roots) {f : F.EdgeLabeling ℕ} :
    hF.IsZeroSumLabeling f ↔ F.IsBijectiveEdgeLabeling f ∧ ∀ v : V, 1 ≤ hF.outDegree v →
      (∑ e ∈ hF.outEdgeFinset v, f e) %
        (if Even F.edgeSet.ncard then F.edgeSet.ncard + 1 else F.edgeSet.ncard) = 0 := Iff.rfl

/-- Characterization of `IsRootedForest.IsZeroSumLabeling` over all vertices. -/
theorem IsRootedForest.isZeroSumLabeling_iff_forall [Finite F.edgeSet]
    (hF : F.IsRootedForest roots) {f : F.EdgeLabeling ℕ} :
    hF.IsZeroSumLabeling f ↔ F.IsBijectiveEdgeLabeling f ∧ ∀ v : V,
      (∑ e ∈ hF.outEdgeFinset v, f e) %
        (if Even F.edgeSet.ncard then F.edgeSet.ncard + 1 else F.edgeSet.ncard) = 0 := by
  refine and_congr_right fun _ ↦ ⟨fun h v ↦ ?_, fun h v _ ↦ h v⟩
  by_cases hv : 1 ≤ hF.outDegree v
  · exact h v hv
  · have h0 : (hF.outEdgeFinset v).card = 0 := by rw [hF.card_outEdgeFinset_eq_outDegree]; omega
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty (f := (f : F.edgeSet → ℕ)), Nat.zero_mod]

lemma IsRootedForest.IsZeroSumLabeling.isBijectiveEdgeLabeling [Finite F.edgeSet]
    {hF : F.IsRootedForest roots} {f : F.EdgeLabeling ℕ} (hf : hF.IsZeroSumLabeling f) :
    F.IsBijectiveEdgeLabeling f := hf.1

/-- Under a zero-sum labeling `f` of `(F, roots)`, every non-root vertex `v ∉ roots` has induced
weight congruent to its incoming parent-edge label modulo `m'`. -/
theorem IsRootedForest.IsZeroSumLabeling.inducedWeight_mod_eq_parentEdge [Finite V]
    {hF : F.IsRootedForest roots} {f : F.EdgeLabeling ℕ} (hf : hF.IsZeroSumLabeling f)
    {v : V} (hv : v ∉ roots) :
    F.inducedWeight f v %
        (if Even F.edgeSet.ncard then F.edgeSet.ncard + 1 else F.edgeSet.ncard) =
      f (hF.parentEdge hv) %
        (if Even F.edgeSet.ncard then F.edgeSet.ncard + 1 else F.edgeSet.ncard) := by
  have h0 := (hF.isZeroSumLabeling_iff_forall.mp hf).2 v
  rw [hF.inducedWeight_of_notMem_roots_eq_parentEdge_add_sum_outEdgeFinset hv f, Nat.add_mod, h0,
    add_zero, Nat.mod_mod]

/-- Under a bijective edge labeling `f` of `F`, if `(hF.outEdgeFinset v).image f = D`, then the sum
of `f` over `hF.outEdgeFinset v` equals `∑ a ∈ D, a`. -/
theorem IsRootedForest.sum_outEdgeFinset_eq_sum_of_image_eq [Finite F.edgeSet]
    (hF : F.IsRootedForest roots) {v : V} {f : F.EdgeLabeling ℕ} {D : Finset ℕ}
    (himg : (hF.outEdgeFinset v).image f = D) (hf : F.IsBijectiveEdgeLabeling f) :
    ∑ e ∈ hF.outEdgeFinset v, f e = ∑ a ∈ D, a := by
  classical
  rw [← himg]
  exact (Finset.sum_image (g := (f : F.edgeSet → ℕ)) (f := id)
    fun _ _ _ _ h ↦ hf.injective h).symm

/-- **Out-edge partition assembly for rooted forests**: given a partition `D : V → Finset ℕ` of
`Finset.Icc 1 F.edgeSet.ncard` indexed by `{v | 1 ≤ hF.outDegree v}` matching outgoing degrees,
there exists a bijective edge labeling `f` realizing `(hF.outEdgeFinset v).image f = D v` for every
vertex `v`. -/
theorem IsRootedForest.exists_bijectiveEdgeLabeling_of_partition [Finite V]
    (hF : F.IsRootedForest roots) (D : V → Finset ℕ)
    (hdisj : ((Set.toFinite {v : V | 1 ≤ hF.outDegree v}).toFinset : Set V).PairwiseDisjoint D)
    (hbiUnion : ((Set.toFinite {v : V | 1 ≤ hF.outDegree v}).toFinset).biUnion D =
      Finset.Icc 1 F.edgeSet.ncard)
    (hempty : ∀ v ∉ (Set.toFinite {v : V | 1 ≤ hF.outDegree v}).toFinset, D v = ∅)
    (hcard : ∀ v ∈ (Set.toFinite {v : V | 1 ≤ hF.outDegree v}).toFinset,
      (D v).card = hF.outDegree v) :
    ∃ f : F.EdgeLabeling ℕ, F.IsBijectiveEdgeLabeling f ∧
      ∀ v : V, (hF.outEdgeFinset v).image f = D v := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hcard_univ : (Set.univ : Set F.edgeSet).ncard = F.edgeSet.ncard := by
      rw [Set.ncard_univ, Nat.card_coe_set_eq]
    obtain ⟨f₀, hf₀, himg, -⟩ := exists_bijOn_sigma_of_partition_pin_subset hF.outEdgeSet
      hF.edgeEquivSigmaOutEdgeSet (fun _ ↦ rfl) D hdisj (hcard_univ ▸ hbiUnion) hempty hcard
      (v₀ := v₀) (E₀ := ∅) (B₀ := ∅) (Set.empty_subset _) (Finset.empty_subset _) (by simp)
    let f : F.EdgeLabeling ℕ := f₀
    refine ⟨f, isBijectiveEdgeLabeling_iff.mpr (hcard_univ ▸ hf₀), fun v ↦ ?_⟩
    apply Finset.coe_injective; simpa [f, hF.coe_outEdgeFinset] using himg v
  · have _ : IsEmpty V := not_nonempty_iff.mp hne
    have hedge_empty : F.edgeSet = ∅ := by
      ext e; exact ⟨fun _ ↦ Sym2.ind (fun u _ ↦ isEmptyElim u) e, False.elim⟩
    have h0 : F.edgeSet.ncard = 0 := by rw [hedge_empty, Set.ncard_empty]
    let f : F.EdgeLabeling ℕ := fun _ ↦ 0
    refine ⟨f, isBijectiveEdgeLabeling_iff.mpr ⟨fun e _ ↦ ?_, fun e _ ↦ ?_, fun x hx ↦ ?_⟩,
      fun v ↦ isEmptyElim v⟩
    · exact Sym2.ind (fun u _ ↦ isEmptyElim u) e.val
    · exact Sym2.ind (fun u _ ↦ isEmptyElim u) e.val
    · rw [h0] at hx; simp at hx

end RootedForestLabeling

/-! ### 4. Root Identification `IsRootedForest.identifyRoots` -/

section IdentifyRoots

variable {V : Type*} {F : SimpleGraph V} {roots : Set V}

/-- No two roots in a rooted forest `(F, roots)` are adjacent in `F`. -/
theorem IsRootedForest.not_adj_of_mem_roots (hF : F.IsRootedForest roots) {r₁ r₂ : V}
    (hr₁ : r₁ ∈ roots) (hr₂ : r₂ ∈ roots) : ¬ F.Adj r₁ r₂ := fun hadj ↦
  F.ne_of_adj hadj ((hF.rootOf_eq_of_mem_roots hr₁).symm.trans
    ((hF.rootOf_eq_of_adj hadj).trans (hF.rootOf_eq_of_mem_roots hr₂)))

/-- Equivalence relation on `V` collapsing `roots : Set V` to a single equivalence class and
leaving vertices outside `roots` in singleton classes. -/
def IdentifyRootsRel (roots : Set V) : Setoid V where
  r u v := u = v ∨ (u ∈ roots ∧ v ∈ roots)
  iseqv := {
    refl := fun _ ↦ Or.inl rfl
    symm := fun h ↦ h.elim (fun h' ↦ Or.inl h'.symm) fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩
    trans := by
      rintro u v w (rfl | ⟨hu, hv⟩) (rfl | ⟨hv', hw⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hv', hw⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hw⟩
  }

/-- Vertex quotient obtained by identifying all vertices in `roots : Set V`. -/
def IdentifyRootsVertex (roots : Set V) : Type _ :=
  Quotient (IdentifyRootsRel roots)

/-- Quotient projection onto `IdentifyRootsVertex roots`. -/
def identifyRootsMk (roots : Set V) (v : V) : IdentifyRootsVertex roots :=
  Quotient.mk (IdentifyRootsRel roots) v

lemma identifyRootsMk_def (roots : Set V) (v : V) :
    identifyRootsMk roots v = Quotient.mk (IdentifyRootsRel roots) v := rfl

lemma identifyRootsMk_surjective (roots : Set V) :
    Function.Surjective (identifyRootsMk roots) := Quotient.mk_surjective

@[simp, grind =] lemma identifyRootsMk_eq_iff {u v : V} :
    identifyRootsMk roots u = identifyRootsMk roots v ↔ u = v ∨ (u ∈ roots ∧ v ∈ roots) :=
  Quotient.eq

/-- If `u ∉ roots`, then `identifyRootsMk roots u = identifyRootsMk roots v` iff `u = v`. -/
theorem identifyRootsMk_eq_iff_of_notMem_roots {u v : V} (hu : u ∉ roots) :
    identifyRootsMk roots u = identifyRootsMk roots v ↔ u = v := by
  rw [identifyRootsMk_eq_iff]; exact ⟨fun h ↦ h.resolve_right fun h' ↦ hu h'.1, Or.inl⟩

/-- If `v ∉ roots`, then `identifyRootsMk roots u = identifyRootsMk roots v` iff `u = v`. -/
theorem eq_identifyRootsMk_iff_of_notMem_roots {u v : V} (hv : v ∉ roots) :
    identifyRootsMk roots u = identifyRootsMk roots v ↔ u = v := by
  rw [identifyRootsMk_eq_iff]; exact ⟨fun h ↦ h.resolve_right fun h' ↦ hv h'.2, Or.inl⟩

/-- The distinguished identified root in `IdentifyRootsVertex roots` when `roots.Nonempty`. -/
noncomputable def identifiedRoot (hroots : roots.Nonempty) : IdentifyRootsVertex roots :=
  identifyRootsMk roots hroots.some

lemma identifiedRoot_def (hroots : roots.Nonempty) :
    identifiedRoot hroots = identifyRootsMk roots hroots.some := rfl

/-- For `r ∈ roots`, `identifyRootsMk roots r` equals `identifiedRoot hroots`. -/
theorem identifyRootsMk_eq_identifiedRoot_of_mem {r : V} (hroots : roots.Nonempty)
    (hr : r ∈ roots) : identifyRootsMk roots r = identifiedRoot hroots :=
  identifyRootsMk_eq_iff.mpr (Or.inr ⟨hr, hroots.some_mem⟩)

/-- `identifyRootsMk roots v = identifiedRoot hroots` holds iff `v ∈ roots`. -/
@[simp, grind =]
theorem identifyRootsMk_eq_identifiedRoot_iff (hroots : roots.Nonempty) {v : V} :
    identifyRootsMk roots v = identifiedRoot hroots ↔ v ∈ roots := by
  rw [identifiedRoot_def, identifyRootsMk_eq_iff]
  exact ⟨fun h ↦ h.elim (fun hv ↦ hv ▸ hroots.some_mem) And.left,
    fun hv ↦ Or.inr ⟨hv, hroots.some_mem⟩⟩

/-- For `u ∉ roots`, `identifyRootsMk roots u ≠ identifiedRoot hroots`. -/
theorem identifyRootsMk_ne_identifiedRoot_of_notMem (hroots : roots.Nonempty) {u : V}
    (hu : u ∉ roots) : identifyRootsMk roots u ≠ identifiedRoot hroots :=
  mt (identifyRootsMk_eq_identifiedRoot_iff hroots).mp hu

/-- `IdentifyRootsVertex roots` is finite whenever `V` is finite. -/
instance instFiniteIdentifyRootsVertex [Finite V] (roots : Set V) :
    Finite (IdentifyRootsVertex roots) :=
  Finite.of_surjective (identifyRootsMk roots) (identifyRootsMk_surjective roots)

/-- The simple graph on `IdentifyRootsVertex roots` obtained from a rooted forest `(F, roots)` by
identifying all vertices of `roots` into a single vertex. -/
@[nolint unusedArguments]
def IsRootedForest.identifyRoots (_ : F.IsRootedForest roots) :
    SimpleGraph (IdentifyRootsVertex roots) where
  Adj x y := x ≠ y ∧ ∃ u v : V, identifyRootsMk roots u = x ∧ identifyRootsMk roots v = y ∧
    F.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

@[simp, grind =] lemma IsRootedForest.identifyRoots_adj_iff (hF : F.IsRootedForest roots)
    {x y : IdentifyRootsVertex roots} :
    hF.identifyRoots.Adj x y ↔ x ≠ y ∧ ∃ u v : V,
      identifyRootsMk roots u = x ∧ identifyRootsMk roots v = y ∧ F.Adj u v := Iff.rfl

/-- Canonical graph homomorphism from `F` to `hF.identifyRoots`. -/
def IsRootedForest.identifyRootsHom (hF : F.IsRootedForest roots) :
    F →g hF.identifyRoots where
  toFun := identifyRootsMk roots
  map_rel' {u v} huv := ⟨fun h ↦ (identifyRootsMk_eq_iff.mp h).elim
    (fun h' ↦ F.loopless.irrefl u (h' ▸ huv)) (fun ⟨hu, hv⟩ ↦ hF.not_adj_of_mem_roots hu hv huv),
    u, v, rfl, rfl, huv⟩

@[simp] lemma IsRootedForest.identifyRootsHom_apply (hF : F.IsRootedForest roots) (v : V) :
    hF.identifyRootsHom v = identifyRootsMk roots v := rfl

private noncomputable def identifyRootsParent (hF : F.IsRootedForest roots) :
    IdentifyRootsVertex roots → IdentifyRootsVertex roots :=
  Quotient.lift (fun v ↦ identifyRootsMk roots (hF.forestParent v)) fun _ _ huv ↦
    huv.elim (fun h ↦ h ▸ rfl) fun ⟨hu, hv⟩ ↦ by
      rw [hF.forestParent_of_mem_roots hu, hF.forestParent_of_mem_roots hv]
      exact identifyRootsMk_eq_iff.mpr (Or.inr ⟨hu, hv⟩)

private lemma identifyRootsParent_mk (hF : F.IsRootedForest roots) (v : V) :
    identifyRootsParent hF (identifyRootsMk roots v) =
      identifyRootsMk roots (hF.forestParent v) := rfl

private lemma identifyRootsParent_identifiedRoot (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) :
    identifyRootsParent hF (identifiedRoot hroots) = identifiedRoot hroots := by
  rw [identifiedRoot_def, identifyRootsParent_mk, hF.forestParent_of_mem_roots hroots.some_mem]

private lemma iterate_forestParent_mem_roots (hF : F.IsRootedForest roots) :
    ∀ v : V, ∃ k : ℕ, hF.forestParent^[k] v ∈ roots := by
  suffices ∀ k v, F.dist v (hF.rootOf v) = k → hF.forestParent^[k] v ∈ roots from
    fun v ↦ ⟨F.dist v (hF.rootOf v), this _ v rfl⟩
  intro k; induction k with
  | zero =>
    intro v hv
    exact ((dist_eq_zero_iff_eq_or_not_reachable.mp hv).resolve_right
      (not_not.mpr (hF.reachable_rootOf v))) ▸ hF.rootOf_mem_roots v
  | succ k ih =>
    intro v hv
    have hv_not : v ∉ roots := fun hr ↦ by
      rw [hF.rootOf_eq_of_mem_roots hr, dist_self] at hv; omega
    have hd := hF.dist_forestParent_add_one hv_not
    have hroot := hF.rootOf_eq_of_adj (hF.adj_forestParent_of_notMem_roots hv_not)
    rw [Function.iterate_succ_apply]; exact ih (hF.forestParent v) (by rw [← hroot]; omega)

private lemma iterate_identifyRootsParent_mk (hF : F.IsRootedForest roots) (k : ℕ) (v : V) :
    (identifyRootsParent hF)^[k] (identifyRootsMk roots v) =
      identifyRootsMk roots (hF.forestParent^[k] v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, identifyRootsParent_mk, ih]

private lemma identifyRoots_eq_graphOfParentMap (hF : F.IsRootedForest roots) :
    hF.identifyRoots = graphOfParentMap (identifyRootsParent hF) := by
  ext x y
  obtain ⟨u, rfl⟩ := identifyRootsMk_surjective roots x
  obtain ⟨v, rfl⟩ := identifyRootsMk_surjective roots y
  rw [hF.identifyRoots_adj_iff, graphOfParentMap_adj]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    rcases hF.adj_iff_forestParent.mp hab with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl (by rw [← ha, ← hb, identifyRootsParent_mk])
    · exact Or.inr (by rw [← ha, ← hb, identifyRootsParent_mk])
  · rintro (h1 | h2)
    · rw [identifyRootsParent_mk] at h1
      have hu : u ∉ roots := fun hr ↦ hne (by
        rw [hF.forestParent_of_mem_roots hr] at h1; exact h1)
      exact ⟨u, hF.forestParent u, rfl, h1, hF.adj_forestParent_of_notMem_roots hu⟩
    · rw [identifyRootsParent_mk] at h2
      have hv : v ∉ roots := fun hr ↦ hne (by
        rw [hF.forestParent_of_mem_roots hr] at h2; exact h2.symm)
      exact ⟨hF.forestParent v, v, h2, rfl, (hF.adj_forestParent_of_notMem_roots hv).symm⟩

/-- Identifying the roots of a rooted forest `(F, roots)` with `roots.Nonempty` produces a tree. -/
theorem IsRootedForest.isTree_identifyRoots (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) : hF.identifyRoots.IsTree := by
  rw [identifyRoots_eq_graphOfParentMap hF]
  refine isTree_graphOfParentMap (identifyRootsParent_identifiedRoot hF hroots) fun x ↦ ?_
  obtain ⟨v, rfl⟩ := identifyRootsMk_surjective roots x
  obtain ⟨k, hk⟩ := iterate_forestParent_mem_roots hF v
  exact ⟨k, (iterate_identifyRootsParent_mk hF k v).trans
    (identifyRootsMk_eq_identifiedRoot_of_mem hroots hk)⟩

private lemma endpoint_eq_of_map_adj (hF : F.IsRootedForest roots) {a₁ b₁ a₂ b₂ : V}
    (h₁ : F.Adj a₁ b₁) (h₂ : F.Adj a₂ b₂)
    (ha : identifyRootsMk roots a₁ = identifyRootsMk roots a₂)
    (hb : identifyRootsMk roots b₁ = identifyRootsMk roots b₂) :
    s(a₁, b₁) = s(a₂, b₂) := by
  by_cases ha₁ : a₁ ∈ roots
  · have hb₁ : b₁ ∉ roots := fun h ↦ hF.not_adj_of_mem_roots ha₁ h h₁
    have hb_eq := (identifyRootsMk_eq_iff_of_notMem_roots hb₁).mp hb; subst hb_eq
    have ha₂ : a₂ ∈ roots := (identifyRootsMk_eq_iff.mp ha).elim (fun h ↦ h ▸ ha₁) And.right
    rw [← ((hF.adj_iff_forestParent.mp h₁).resolve_left fun h ↦ h.1 ha₁).2,
      ((hF.adj_iff_forestParent.mp h₂).resolve_left fun h ↦ h.1 ha₂).2]
  · have ha_eq := (identifyRootsMk_eq_iff_of_notMem_roots ha₁).mp ha; subst ha_eq
    by_cases hb₁ : b₁ ∈ roots
    · have hb₂ : b₂ ∈ roots := (identifyRootsMk_eq_iff.mp hb).elim (fun h ↦ h ▸ hb₁) And.right
      rw [← ((hF.adj_iff_forestParent.mp h₁).resolve_right fun h ↦ h.1 hb₁).2,
        ((hF.adj_iff_forestParent.mp h₂).resolve_right fun h ↦ h.1 hb₂).2]
    · rw [(identifyRootsMk_eq_iff_of_notMem_roots hb₁).mp hb]

/-- `hF.identifyRootsHom.mapEdgeSet` is bijective onto `hF.identifyRoots.edgeSet`. -/
theorem IsRootedForest.bijective_identifyRootsHom_mapEdgeSet (hF : F.IsRootedForest roots) :
    Function.Bijective hF.identifyRootsHom.mapEdgeSet := by
  refine ⟨?_, ?_⟩
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
    have hs : e₁.map (identifyRootsMk roots) = e₂.map (identifyRootsMk roots) :=
      congrArg Subtype.val h
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Subtype.ext
            (endpoint_eq_of_map_adj hF (F.mem_edgeSet.mp he₁) (F.mem_edgeSet.mp he₂) h1 h2)
        · exact Subtype.ext ((endpoint_eq_of_map_adj hF (F.mem_edgeSet.mp he₁)
            (F.mem_edgeSet.mp he₂).symm h1 h2).trans Sym2.eq_swap)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨_, u, v, rfl, rfl, huv⟩ := hF.identifyRoots.mem_edgeSet.mp he
      exact ⟨⟨s(u, v), F.mem_edgeSet.mpr huv⟩, Subtype.ext rfl⟩

/-- Canonical bijection between `F.edgeSet` and `hF.identifyRoots.edgeSet`. -/
noncomputable def IsRootedForest.identifyRootsEdgeEquiv (hF : F.IsRootedForest roots) :
    F.edgeSet ≃ hF.identifyRoots.edgeSet :=
  Equiv.ofBijective hF.identifyRootsHom.mapEdgeSet hF.bijective_identifyRootsHom_mapEdgeSet

@[simp] lemma IsRootedForest.identifyRootsEdgeEquiv_apply_coe (hF : F.IsRootedForest roots)
    (e : F.edgeSet) :
    (hF.identifyRootsEdgeEquiv e : Sym2 (IdentifyRootsVertex roots)) =
      e.val.map (identifyRootsMk roots) := rfl

/-- `hF.identifyRoots.edgeSet` is finite whenever `F.edgeSet` is finite. -/
instance instFiniteIdentifyRootsEdgeSet [Finite F.edgeSet] (hF : F.IsRootedForest roots) :
    Finite hF.identifyRoots.edgeSet :=
  Finite.of_equiv F.edgeSet hF.identifyRootsEdgeEquiv

/-- Identifying roots preserves edge count: `hF.identifyRoots.edgeSet.ncard = F.edgeSet.ncard`. -/
theorem IsRootedForest.ncard_edgeSet_identifyRoots (hF : F.IsRootedForest roots) :
    hF.identifyRoots.edgeSet.ncard = F.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr hF.identifyRootsEdgeEquiv.symm

private lemma IsTree.treeParent_eq_rootParent {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (o v : W) : hT.treeParent o v = hT.rootParent o v := by
  by_cases hv : v = o
  · subst hv; simp
  · rw [hT.treeParent_eq_iff hv, hT.isChild_iff_adj_and_dist_eq]
    have hd := hT.dist_rootParent_add_one hv
    rw [dist_comm, @dist_comm _ T v o] at hd
    exact ⟨(hT.adj_rootParent_of_ne hv).symm, hd.symm⟩

private lemma identifyRootsParent_eq_rootParent (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) :
    identifyRootsParent hF =
      (hF.isTree_identifyRoots hroots).rootParent (identifiedRoot hroots) := by
  let p : {q : IdentifyRootsVertex roots → IdentifyRootsVertex roots //
      q (identifiedRoot hroots) = identifiedRoot hroots ∧
        ∀ x, ∃ k, q^[k] x = identifiedRoot hroots} :=
    ⟨identifyRootsParent hF, identifyRootsParent_identifiedRoot hF hroots, fun x ↦
      let ⟨v, hv⟩ := identifyRootsMk_surjective roots x
      let ⟨k, hk⟩ := iterate_forestParent_mem_roots hF v
      ⟨k, hv ▸ (iterate_identifyRootsParent_mk hF k v).trans
        (identifyRootsMk_eq_identifiedRoot_of_mem hroots hk)⟩⟩
  have hsym := (rootedTreeEquivParentMap (identifiedRoot hroots)).apply_symm_apply p
  have h1 : (rootedTreeEquivParentMap (identifiedRoot hroots)).symm p =
      ⟨hF.identifyRoots, hF.isTree_identifyRoots hroots⟩ :=
    Subtype.ext (identifyRoots_eq_graphOfParentMap hF).symm
  rw [h1] at hsym; exact (congrArg Subtype.val hsym).symm

/-- For every vertex `u : V`, the tree parent of `identifyRootsMk roots u` in
`(hF.identifyRoots, identifiedRoot hroots)` equals `identifyRootsMk roots (hF.forestParent u)`. -/
theorem IsRootedForest.treeParent_identifyRoots (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) (u : V) :
    (hF.isTree_identifyRoots hroots).treeParent (identifiedRoot hroots) (identifyRootsMk roots u) =
      identifyRootsMk roots (hF.forestParent u) := by
  rw [IsTree.treeParent_eq_rootParent, ← identifyRootsParent_eq_rootParent hF hroots,
    identifyRootsParent_mk]

/-- For `u ∉ roots`, the incoming parent edge of `identifyRootsMk roots u` in
`(hF.identifyRoots, identifiedRoot hroots)` is the image of `hF.parentEdge hu` under
`hF.identifyRootsEdgeEquiv`. -/
theorem IsRootedForest.parentEdge_identifyRoots (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) {u : V} (hu : u ∉ roots) :
    (hF.isTree_identifyRoots hroots).parentEdge (identifiedRoot hroots)
        (identifyRootsMk_ne_identifiedRoot_of_notMem hroots hu) =
      hF.identifyRootsEdgeEquiv (hF.parentEdge hu) := by
  apply Subtype.ext
  rw [IsTree.parentEdge_coe, hF.identifyRootsEdgeEquiv_apply_coe, IsRootedForest.parentEdge_coe,
    Sym2.map_mk, hF.treeParent_identifyRoots hroots u]

private lemma IsRootedForest.isChild_identifyRoots_iff (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) {x y : IdentifyRootsVertex roots} :
    (hF.isTree_identifyRoots hroots).IsChild (identifiedRoot hroots) x y ↔
      y ≠ identifiedRoot hroots ∧
        (hF.isTree_identifyRoots hroots).treeParent (identifiedRoot hroots) y = x := by
  by_cases hy : y = identifiedRoot hroots
  · subst hy; exact ⟨fun hc ↦ absurd rfl hc.ne_root, fun h ↦ absurd rfl h.1⟩
  · simp only [hy, ne_eq, not_false_eq_true, true_and,
      (hF.isTree_identifyRoots hroots).treeParent_eq_iff hy]

/-- For `u ∉ roots`, `hF.identifyRootsEdgeEquiv` maps `hF.outEdgeSet u` onto
`(hF.isTree_identifyRoots hroots).outEdgeSet (identifiedRoot hroots) (identifyRootsMk roots u)`. -/
theorem IsRootedForest.image_outEdgeSet_of_notMem_roots (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) {u : V} (hu : u ∉ roots) :
    hF.identifyRootsEdgeEquiv '' hF.outEdgeSet u =
      (hF.isTree_identifyRoots hroots).outEdgeSet (identifiedRoot hroots)
        (identifyRootsMk roots u) := by
  ext e'; obtain ⟨e, rfl⟩ := hF.identifyRootsEdgeEquiv.surjective e'
  simp only [Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right,
    IsRootedForest.mem_outEdgeSet_iff, IsTree.mem_outEdgeSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, hp, he⟩
    refine ⟨identifyRootsMk roots c, (hF.isChild_identifyRoots_iff hroots).mpr
      ⟨identifyRootsMk_ne_identifiedRoot_of_notMem hroots hc, by
        rw [hF.treeParent_identifyRoots hroots c, hp]⟩, ?_⟩
    rw [hF.identifyRootsEdgeEquiv_apply_coe, he, Sym2.map_mk]
  · rintro ⟨y, hy, he⟩
    obtain ⟨c, rfl⟩ := identifyRootsMk_surjective roots y
    rw [hF.isChild_identifyRoots_iff hroots, hF.treeParent_identifyRoots hroots c] at hy
    have hc : c ∉ roots := mt (identifyRootsMk_eq_identifiedRoot_iff hroots).mpr hy.1
    have hp : hF.forestParent c = u := (eq_identifyRootsMk_iff_of_notMem_roots hu).mp hy.2
    have heq : hF.identifyRootsEdgeEquiv e =
        hF.identifyRootsEdgeEquiv ⟨s(u, c), F.mem_edgeSet.mpr
          (hp ▸ (hF.adj_forestParent_of_notMem_roots hc).symm)⟩ := by
      apply Subtype.ext; rw [he, hF.identifyRootsEdgeEquiv_apply_coe, Sym2.map_mk]
    exact ⟨c, hc, hp, congrArg Subtype.val (hF.identifyRootsEdgeEquiv.injective heq)⟩

/-- For `u ∉ roots`, the outgoing degree of `identifyRootsMk roots u` in
`(hF.identifyRoots, identifiedRoot hroots)` equals `hF.outDegree u`. -/
theorem IsRootedForest.outDegree_identifyRoots_of_notMem_roots (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) {u : V} (hu : u ∉ roots) :
    (hF.isTree_identifyRoots hroots).outDegree (identifiedRoot hroots) (identifyRootsMk roots u) =
      hF.outDegree u := by
  rw [IsTree.outDegree_def, IsRootedForest.outDegree_def,
    ← hF.image_outEdgeSet_of_notMem_roots hroots hu,
    Set.ncard_image_of_injective _ hF.identifyRootsEdgeEquiv.injective]

/-- On `[Finite V]`, for `u ∉ roots`, the degree `(neighborSet.ncard)` of `identifyRootsMk roots u`
in `hF.identifyRoots` equals `(F.neighborSet u).ncard`. -/
theorem IsRootedForest.ncard_neighborSet_identifyRoots_of_notMem_roots [Finite V]
    (hF : F.IsRootedForest roots) {u : V} (hu : u ∉ roots) :
    (hF.identifyRoots.neighborSet (identifyRootsMk roots u)).ncard =
      (F.neighborSet u).ncard := by
  by_cases hroots : roots.Nonempty
  · rw [← (hF.isTree_identifyRoots hroots).outDegree_add_one_eq_ncard_neighborSet
      (identifyRootsMk_ne_identifiedRoot_of_notMem hroots hu),
      hF.outDegree_identifyRoots_of_notMem_roots hroots hu,
      hF.outDegree_add_one_of_notMem_roots_eq_ncard_neighborSet hu]
  · rw [Set.not_nonempty_iff_eq_empty] at hroots; subst hroots
    have hbij : Set.BijOn (identifyRootsMk (∅ : Set V)) (F.neighborSet u)
        (hF.identifyRoots.neighborSet (identifyRootsMk ∅ u)) :=
      ⟨fun _ hw ↦ hF.identifyRootsHom.map_adj hw,
        fun w₁ _ _ _ h ↦ (identifyRootsMk_eq_iff_of_notMem_roots (Set.notMem_empty w₁)).mp h,
        fun _ ⟨_, a, b, ha, hb, hab⟩ ↦
          ⟨b, (identifyRootsMk_eq_iff_of_notMem_roots (Set.notMem_empty a)).mp ha ▸ hab, hb⟩⟩
    rw [← hbij.image_eq, Set.ncard_image_of_injective]
    exact fun a _ h ↦ (identifyRootsMk_eq_iff_of_notMem_roots (Set.notMem_empty a)).mp h

/-- At `w = identifiedRoot hroots`, the outgoing edge set in `(hF.identifyRoots, w)` is the image
under `hF.identifyRootsEdgeEquiv` of `⋃ r ∈ roots, hF.outEdgeSet r`. -/
theorem IsRootedForest.outEdgeSet_identifiedRoot_eq (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) :
    (hF.isTree_identifyRoots hroots).outEdgeSet (identifiedRoot hroots) (identifiedRoot hroots) =
      hF.identifyRootsEdgeEquiv '' (⋃ r ∈ roots, hF.outEdgeSet r) := by
  ext e'; obtain ⟨e, rfl⟩ := hF.identifyRootsEdgeEquiv.surjective e'
  simp only [IsTree.mem_outEdgeSet_iff, Set.mem_image, EmbeddingLike.apply_eq_iff_eq,
    exists_eq_right, Set.mem_iUnion, IsRootedForest.mem_outEdgeSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨c, rfl⟩ := identifyRootsMk_surjective roots y
    rw [hF.isChild_identifyRoots_iff hroots, hF.treeParent_identifyRoots hroots c,
      identifyRootsMk_eq_identifiedRoot_iff hroots] at hy
    have hc : c ∉ roots := mt (identifyRootsMk_eq_identifiedRoot_iff hroots).mpr hy.1
    have heq : hF.identifyRootsEdgeEquiv e =
        hF.identifyRootsEdgeEquiv ⟨s(hF.forestParent c, c),
          F.mem_edgeSet.mpr (hF.adj_forestParent_of_notMem_roots hc).symm⟩ := by
      apply Subtype.ext
      rw [he, hF.identifyRootsEdgeEquiv_apply_coe, Sym2.map_mk,
        identifyRootsMk_eq_identifiedRoot_of_mem hroots hy.2]
    exact ⟨hF.forestParent c, hy.2, c, hc, rfl,
      congrArg Subtype.val (hF.identifyRootsEdgeEquiv.injective heq)⟩
  · rintro ⟨r, hr, c, hc, hp, he⟩
    refine ⟨identifyRootsMk roots c, (hF.isChild_identifyRoots_iff hroots).mpr
      ⟨identifyRootsMk_ne_identifiedRoot_of_notMem hroots hc, by
        rw [hF.treeParent_identifyRoots hroots c, hp,
          identifyRootsMk_eq_identifiedRoot_of_mem hroots hr]⟩, ?_⟩
    rw [hF.identifyRootsEdgeEquiv_apply_coe, he, Sym2.map_mk,
      identifyRootsMk_eq_identifiedRoot_of_mem hroots hr]

/-- On `[Finite F.edgeSet]`, for each `r ∈ roots`, the mapped outgoing finset of `r` is a subset of
the outgoing finset at `identifiedRoot hroots`. -/
theorem IsRootedForest.map_outEdgeFinset_subset_identifiedRoot [Finite F.edgeSet]
    (hF : F.IsRootedForest roots) (hroots : roots.Nonempty) {r : V} (hr : r ∈ roots) :
    (hF.outEdgeFinset r).map hF.identifyRootsEdgeEquiv.toEmbedding ⊆
      (hF.isTree_identifyRoots hroots).outEdgeFinset (identifiedRoot hroots)
        (identifiedRoot hroots) := by
  intro e' he'; obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp he'
  rw [IsTree.mem_outEdgeFinset_iff, hF.outEdgeSet_identifiedRoot_eq hroots]
  exact ⟨e, Set.mem_biUnion hr ((hF.mem_outEdgeFinset_iff).mp he), rfl⟩

/-- On `[Finite V]`, the outgoing degree of `identifiedRoot hroots` equals the sum of
`(F.neighborSet r).ncard` over `r ∈ roots`. -/
theorem IsRootedForest.outDegree_identifiedRoot_eq_sum_ncard_neighborSet [Finite V]
    (hF : F.IsRootedForest roots) (hroots : roots.Nonempty) :
    (hF.isTree_identifyRoots hroots).outDegree (identifiedRoot hroots) (identifiedRoot hroots) =
      ∑ r ∈ (Set.toFinite roots).toFinset, (F.neighborSet r).ncard := by
  classical
  have hbi : (hF.isTree_identifyRoots hroots).outEdgeFinset (identifiedRoot hroots)
        (identifiedRoot hroots) =
      ((Set.toFinite roots).toFinset).biUnion
        (fun r ↦ (hF.outEdgeFinset r).map hF.identifyRootsEdgeEquiv.toEmbedding) := by
    ext e'
    simp only [IsTree.mem_outEdgeFinset_iff, hF.outEdgeSet_identifiedRoot_eq hroots,
      Finset.mem_biUnion, Set.Finite.mem_toFinset, Finset.mem_map, Equiv.toEmbedding_apply,
      IsRootedForest.mem_outEdgeFinset_iff, Set.mem_image, Set.mem_iUnion]
    exact ⟨fun ⟨e, ⟨r, hr, he⟩, h⟩ ↦ ⟨r, hr, e, he, h⟩,
      fun ⟨r, hr, e, he, h⟩ ↦ ⟨e, ⟨r, hr, he⟩, h⟩⟩
  rw [← (hF.isTree_identifyRoots hroots).card_outEdgeFinset_eq_outDegree, hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.card_map, hF.card_outEdgeFinset_eq_outDegree,
      hF.outDegree_of_mem_roots_eq_ncard_neighborSet ((Set.Finite.mem_toFinset _).mp hr)]
  · intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦ ?_
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp hm₁
    obtain ⟨e₂, he₂, heq⟩ := Finset.mem_map.mp hm₂
    have he₁₂ : e₁ = e₂ := hF.identifyRootsEdgeEquiv.injective heq.symm; subst he₁₂
    exact Set.disjoint_left.mp (hF.pairwiseDisjoint_outEdgeSet trivial trivial hne)
      ((hF.mem_outEdgeFinset_iff).mp he₁) ((hF.mem_outEdgeFinset_iff).mp he₂)

/-- On `[Finite V]`, the degree `(neighborSet.ncard)` of `identifiedRoot hroots` in
`hF.identifyRoots` equals the sum of `(F.neighborSet r).ncard` over `r ∈ roots`. -/
theorem IsRootedForest.ncard_neighborSet_identifiedRoot_eq_sum [Finite V]
    (hF : F.IsRootedForest roots) (hroots : roots.Nonempty) :
    (hF.identifyRoots.neighborSet (identifiedRoot hroots)).ncard =
      ∑ r ∈ (Set.toFinite roots).toFinset, (F.neighborSet r).ncard := by
  rw [← (hF.isTree_identifyRoots hroots).outDegree_root_eq_ncard_neighborSet,
    hF.outDegree_identifiedRoot_eq_sum_ncard_neighborSet hroots]

/-- Pullback of an edge labeling `f : hF.identifyRoots.EdgeLabeling M` on the root-identified tree
to an edge labeling on the forest `F`. -/
noncomputable def IsRootedForest.pullbackIdentifyRoots {M : Type*} (hF : F.IsRootedForest roots)
    (f : hF.identifyRoots.EdgeLabeling M) : F.EdgeLabeling M :=
  fun e ↦ f (hF.identifyRootsEdgeEquiv e)

lemma IsRootedForest.pullbackIdentifyRoots_def {M : Type*} (hF : F.IsRootedForest roots)
    (f : hF.identifyRoots.EdgeLabeling M) :
    hF.pullbackIdentifyRoots f = fun e ↦ f (hF.identifyRootsEdgeEquiv e) := rfl

@[simp, grind =] lemma IsRootedForest.pullbackIdentifyRoots_apply {M : Type*}
    (hF : F.IsRootedForest roots) (f : hF.identifyRoots.EdgeLabeling M) (e : F.edgeSet) :
    hF.pullbackIdentifyRoots f e = f (hF.identifyRootsEdgeEquiv e) := rfl

/-- Pulling back along `hF.identifyRootsEdgeEquiv` preserves bijectivity of `ℕ`-edge labelings. -/
theorem IsRootedForest.isBijectiveEdgeLabeling_pullbackIdentifyRoots_iff [Finite F.edgeSet]
    (hF : F.IsRootedForest roots) (f : hF.identifyRoots.EdgeLabeling ℕ) :
    F.IsBijectiveEdgeLabeling (hF.pullbackIdentifyRoots f) ↔
      hF.identifyRoots.IsBijectiveEdgeLabeling f := by
  rw [isBijectiveEdgeLabeling_iff, isBijectiveEdgeLabeling_iff, hF.ncard_edgeSet_identifyRoots]
  have hcomp : (hF.pullbackIdentifyRoots f : F.edgeSet → ℕ) = f ∘ hF.identifyRootsEdgeEquiv := rfl
  rw [hcomp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp hF.identifyRootsEdgeEquiv.bijective.bijOn_univ⟩
  have h' := h.comp hF.identifyRootsEdgeEquiv.symm.bijective.bijOn_univ
  rwa [show (f ∘ hF.identifyRootsEdgeEquiv) ∘ hF.identifyRootsEdgeEquiv.symm = f from
    funext fun e ↦ congrArg f (hF.identifyRootsEdgeEquiv.apply_symm_apply e)] at h'

/-- At any non-root vertex `u ∉ roots`, `F.inducedWeight (hF.pullbackIdentifyRoots f) u` equals
`hF.identifyRoots.inducedWeight f (identifyRootsMk roots u)`. -/
theorem IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_notMem_roots {M : Type*}
    [AddCommMonoid M] [Finite V] (hF : F.IsRootedForest roots)
    (f : hF.identifyRoots.EdgeLabeling M) {u : V} (hu : u ∉ roots) :
    F.inducedWeight (hF.pullbackIdentifyRoots f) u =
      hF.identifyRoots.inducedWeight f (identifyRootsMk roots u) := by
  rw [inducedWeight_def, inducedWeight_def]
  refine Finset.sum_bij (fun e _ ↦ hF.identifyRootsEdgeEquiv e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ hF.identifyRootsEdgeEquiv.injective h) (fun e' he' ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he ⊢
    refine ⟨(hF.identifyRootsEdgeEquiv e).property, ?_⟩
    rw [hF.identifyRootsEdgeEquiv_apply_coe]
    exact Sym2.mem_map.mpr ⟨u, he.2, rfl⟩
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he'
    refine ⟨hF.identifyRootsEdgeEquiv.symm e', ?_, hF.identifyRootsEdgeEquiv.apply_symm_apply e'⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hmap := hF.identifyRootsEdgeEquiv_apply_coe (hF.identifyRootsEdgeEquiv.symm e')
    rw [hF.identifyRootsEdgeEquiv.apply_symm_apply] at hmap
    obtain ⟨w, hw, hwu⟩ := Sym2.mem_map.mp (hmap ▸ he'.2)
    exact ⟨(hF.identifyRootsEdgeEquiv.symm e').property,
      (eq_identifyRootsMk_iff_of_notMem_roots hu).mp hwu ▸ hw⟩

/-- At any root `r ∈ roots`, `F.inducedWeight (hF.pullbackIdentifyRoots f) r` equals the sum of
`f (hF.identifyRootsEdgeEquiv e)` over `e ∈ hF.outEdgeFinset r`. -/
theorem IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_mem_roots {M : Type*}
    [AddCommMonoid M] [Finite V] (hF : F.IsRootedForest roots)
    (f : hF.identifyRoots.EdgeLabeling M) {r : V} (hr : r ∈ roots) :
    F.inducedWeight (hF.pullbackIdentifyRoots f) r =
      ∑ e ∈ hF.outEdgeFinset r, f (hF.identifyRootsEdgeEquiv e) := by
  rw [hF.inducedWeight_of_mem_roots_eq_sum_outEdgeFinset hr]; rfl

/-- At a leaf root `r ∈ roots` with unique neighbor `w'`, `w' ∉ roots` and the induced weight of `r`
under `hF.pullbackIdentifyRoots f` equals `f (hF.identifyRootsEdgeEquiv ⟨s(r, w'), _⟩)`. -/
theorem IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_isLeaf_mem_roots {M : Type*}
    [AddCommMonoid M] [Finite V] (hF : F.IsRootedForest roots)
    (f : hF.identifyRoots.EdgeLabeling M) {r w' : V} (hr : r ∈ roots) (hl : F.IsLeaf r)
    (hadj : F.Adj r w') :
    F.inducedWeight (hF.pullbackIdentifyRoots f) r =
      f (hF.identifyRootsEdgeEquiv ⟨s(r, w'), F.mem_edgeSet.mpr hadj⟩) := by
  have hw' : w' ∉ roots := fun h ↦ hF.not_adj_of_mem_roots hr h hadj
  have hp : hF.forestParent w' = r :=
    ((hF.adj_iff_forestParent.mp hadj).resolve_left fun h ↦ h.1 hr).2
  rw [hF.inducedWeight_pullbackIdentifyRoots_of_mem_roots f hr]
  have hsing : hF.outEdgeFinset r = {⟨s(r, w'), F.mem_edgeSet.mpr hadj⟩} := by
    ext e; simp only [hF.mem_outEdgeFinset_iff, hF.mem_outEdgeSet_iff, Finset.mem_singleton]
    refine ⟨fun ⟨c, _, _, he⟩ ↦ ?_, fun h ↦ ⟨w', hw', hp, congrArg Subtype.val h⟩⟩
    have hcw : c = w' := hl.eq_of_adj (F.mem_edgeSet.mp (he ▸ e.property)) hadj
    exact Subtype.ext (he.trans (by rw [hcw]))
  rw [hsing, Finset.sum_singleton]

/-- At a leaf root `r ∈ roots` with unique neighbor `w'`, the induced weight of `r` under
`hF.pullbackIdentifyRoots f` equals `f ((hF.isTree_identifyRoots hroots).parentEdge ...)`. -/
theorem IsRootedForest.inducedWeight_pullbackIdentifyRoots_of_isLeaf_mem_roots_eq_parentEdge
    {M : Type*} [AddCommMonoid M] [Finite V] (hF : F.IsRootedForest roots)
    (hroots : roots.Nonempty) (f : hF.identifyRoots.EdgeLabeling M) {r w' : V} (hr : r ∈ roots)
    (hl : F.IsLeaf r) (hadj : F.Adj r w') :
    F.inducedWeight (hF.pullbackIdentifyRoots f) r =
      f ((hF.isTree_identifyRoots hroots).parentEdge (identifiedRoot hroots)
        (identifyRootsMk_ne_identifiedRoot_of_notMem hroots
          (fun hw' ↦ hF.not_adj_of_mem_roots hr hw' hadj))) := by
  have hw'_not : w' ∉ roots := fun hw' ↦ hF.not_adj_of_mem_roots hr hw' hadj
  have hp : hF.forestParent w' = r :=
    ((hF.adj_iff_forestParent.mp hadj).resolve_left fun h ↦ h.1 hr).2
  rw [hF.inducedWeight_pullbackIdentifyRoots_of_isLeaf_mem_roots f hr hl hadj,
    hF.parentEdge_identifyRoots hroots hw'_not]
  congr 2; apply Subtype.ext; simp [IsRootedForest.parentEdge_coe, hp]

end IdentifyRoots

end SimpleGraph
