module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Tree Attached-Star and Edge-Set Contractions

This module develops two complementary contraction operations on trees in `SimpleGraph V`,
extending `PaperLib.Combinatorics.SimpleGraph.TreeGluing` and
`PaperLib.Combinatorics.SimpleGraph.TreeSplitting`:

1. **Internal-node subtree and attached-star decomposition**: in any finite tree `T` with at least
   one internal node, `T.internalNodes` induces a tree
   (`SimpleGraph.IsTree.isTree_induce_internalNodes`). When `2 ≤ T.internalNodes.card`, `T` admits
   an internal edge `v ~ w` such that every neighbor of `v` other than `w` is a leaf
   (`SimpleGraph.IsTree.exists_attachedStar_of_two_le_card_internalNodes`).
2. **Attached-star contraction (`SimpleGraph.contractStar`)**: deleting the attached leaves
   `T.starLeaves v w := (T.neighborFinset v).erase w` yields an induced subtree `T.contractStar v w`
   (`SimpleGraph.IsTree.isTree_contractStar`) in which `v` becomes a leaf
   (`SimpleGraph.IsTree.degree_contractStar_center`), every other surviving vertex preserves its
   degree (`SimpleGraph.IsTree.degree_contractStar_of_ne`), both internal-node and edge counts
   strictly decrease when `v ∈ T.internalNodes`
   (`SimpleGraph.IsTree.card_internalNodes_contractStar_lt`,
   `SimpleGraph.IsTree.card_edgeFinset_contractStar_lt`), and unique-path edge lists satisfy exact
   restriction, crossing, and local-path formulas
   (`SimpleGraph.IsTree.uniquePath_contractStar_edges`,
   `SimpleGraph.IsTree.uniquePath_crossing_edges`, `SimpleGraph.IsTree.uniquePath_local_edges`).
3. **Edge-set complement contraction quotient (`SimpleGraph.contractCompl`)**: for any edge subset
   `E₀ : Finset (Sym2 V)`, contracting all edges of `T` outside `E₀` forms the quotient graph
   `T.contractCompl E₀` on the connected components of `T.deleteEdges (E₀ : Set (Sym2 V))`. When `T`
   is a tree and `E₀ ⊆ T.edgeFinset`, `T.contractCompl E₀` is a tree on `E₀.card + 1` vertices
   (`SimpleGraph.IsTree.isTree_contractCompl`, `SimpleGraph.IsTree.card_contractCompl`) with a
   canonical edge bijection `(T.contractCompl E₀).edgeFinset ≃ E₀`
   (`SimpleGraph.IsTree.contractComplEdgeEquiv`) and exact unique-path edge-membership equivalence
   (`SimpleGraph.IsTree.mem_uniquePath_edges_contractCompl_iff`).
4. **Concrete witnesses**: attached-star contraction on `SimpleGraph.quartetTree`
   (`SimpleGraph.witness_contractStar_quartetTree`) and middle-edge contraction on `pathGraph 4`
   (`SimpleGraph.witness_contractCompl_pathGraph`).

## Main declarations

- `SimpleGraph.IsTree.isTree_induce_internalNodes`,
  `SimpleGraph.IsTree.exists_attachedStar_of_two_le_card_internalNodes`
- `SimpleGraph.starLeaves`, `SimpleGraph.starLeaves_def`, `SimpleGraph.mem_starLeaves_iff`,
  `SimpleGraph.contractStarVerts`, `SimpleGraph.contractStarVerts_def`,
  `SimpleGraph.mem_contractStarVerts_iff`, `SimpleGraph.self_mem_contractStarVerts`,
  `SimpleGraph.target_mem_contractStarVerts`, `SimpleGraph.contractStar`,
  `SimpleGraph.contractStar_def`, `SimpleGraph.contractStar_adj`,
  `SimpleGraph.IsTree.isTree_contractStar`, `SimpleGraph.IsTree.degree_contractStar_center`,
  `SimpleGraph.IsTree.degree_contractStar_of_ne`,
  `SimpleGraph.IsTree.card_internalNodes_contractStar_lt`,
  `SimpleGraph.IsTree.card_edgeFinset_contractStar_lt`,
  `SimpleGraph.IsTree.uniquePath_contractStar_edges`,
  `SimpleGraph.IsTree.uniquePath_crossing_edges`,
  `SimpleGraph.IsTree.uniquePath_local_edges`
- `SimpleGraph.contractCompl`, `SimpleGraph.contractCompl_def`, `SimpleGraph.contractCompl_adj`,
  `SimpleGraph.IsTree.isTree_contractCompl`, `SimpleGraph.IsTree.card_contractCompl`,
  `SimpleGraph.IsTree.contractComplEdgeEquiv`,
  `SimpleGraph.IsTree.uniquePath_contractCompl_edges`,
  `SimpleGraph.IsTree.mem_uniquePath_edges_contractCompl_iff`
- `SimpleGraph.witness_contractStar_quartetTree`, `SimpleGraph.witness_contractCompl_pathGraph`

## References

* Elfarouk Harb, *Improved Integrality Gap for Multicommodity Flow on Trees*, arXiv:2609.07949
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Internal-Node Subtree and Attached-Star Decomposition -/

section AttachedStarDecomposition

variable {V : Type*} {T : SimpleGraph V}

private theorem IsTree.two_le_degree_of_mem_uniquePath_support [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) {a b z : V} (hz : z ∈ (hT.uniquePath a b).support) (hza : z ≠ a)
    (hzb : z ≠ b) : 2 ≤ T.degree z := by
  classical
  have happ := hT.uniquePath_append_of_mem_support hz
  set p₁ := hT.uniquePath a z
  set p₂ := hT.uniquePath z b
  have hp₁ : ¬p₁.Nil := Walk.not_nil_of_ne hza.symm
  have hp₂ : ¬p₂.Nil := Walk.not_nil_of_ne hzb
  have hadj₁ : T.Adj z p₁.penultimate := (p₁.adj_penultimate hp₁).symm
  have hadj₂ : T.Adj z p₂.snd := p₂.adj_snd hp₂
  have hne : p₁.penultimate ≠ p₂.snd := fun heq ↦ by
    have hpath : (p₁.append p₂).IsPath := happ ▸ hT.uniquePath_isPath a b
    have h1 : p₁.penultimate ∈ p₁.support := p₁.getVert_mem_support (p₁.length - 1)
    have h2 : p₂.snd ∈ p₂.support := p₂.getVert_mem_support 1
    rw [heq] at h1
    exact (hpath.ne_of_mem_support_of_append hadj₂.ne.symm h1 h2) rfl
  refine (Finset.card_pair hne).symm.trans_le
    ((Finset.card_le_card fun w hw ↦ ?_).trans_eq (T.card_neighborFinset_eq_degree z))
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact (mem_neighborFinset T z _).mpr hadj₁
  · rw [Finset.mem_singleton.mp hw]
    exact (mem_neighborFinset T z _).mpr hadj₂

/-- In a finite tree with at least one internal node, the internal nodes induce a tree. -/
theorem IsTree.isTree_induce_internalNodes [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (hint : T.internalNodes.Nonempty) :
    (T.induce (T.internalNodes : Set V)).IsTree := by
  obtain ⟨r, hr⟩ := hint
  refine ⟨(connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨⟨r, hr⟩⟩⟩, hT.isAcyclic.induce _⟩
  refine ⟨((hT.uniquePath u.val v.val).induce (T.internalNodes : Set V) fun z hz ↦ ?_).copy
    (Subtype.ext rfl) (Subtype.ext rfl)⟩
  by_cases hzu : z = u.val
  · exact hzu ▸ u.property
  · by_cases hzv : z = v.val
    · exact hzv ▸ v.property
    · exact mem_internalNodes_iff.mpr
        (by have := hT.two_le_degree_of_mem_uniquePath_support hz hzu hzv; omega)

/-- **Attached-star decomposition**: every finite tree with at least two internal nodes contains
an internal edge `v ~ w` such that every neighbor of `v` other than `w` is a leaf. -/
theorem IsTree.exists_attachedStar_of_two_le_card_internalNodes [Fintype V]
    [DecidableRel T.Adj] (hT : T.IsTree) (hint : 2 ≤ T.internalNodes.card) :
    ∃ v w : V, v ∈ T.internalNodes ∧ w ∈ T.internalNodes ∧ T.Adj v w ∧
      ∀ x ∈ T.neighborFinset v, x ≠ w → x ∈ T.leaves := by
  classical
  have hne : T.internalNodes.Nonempty := Finset.card_pos.mp (by omega)
  have hI : (T.induce (T.internalNodes : Set V)).IsTree := hT.isTree_induce_internalNodes hne
  have heq_int : (Finset.univ.filter fun x ↦ x ∈ (T.internalNodes : Set V)) = T.internalNodes := by
    ext x
    simp
  have hcard : 1 < Fintype.card (T.internalNodes : Set V) := by
    rw [Fintype.card_subtype, heq_int]
    exact hint
  have : Nontrivial (T.internalNodes : Set V) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨⟨v, hv⟩, hdeg⟩ := hI.exists_vert_degree_one_of_nontrivial
  obtain ⟨⟨w, hw⟩, hvw, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  refine ⟨v, w, hv, hw, hvw, fun x hx hxw ↦ ?_⟩
  by_contra hxleaf
  rw [mem_leaves_iff] at hxleaf
  have hxint : x ∈ T.internalNodes := mem_internalNodes_iff.mpr hxleaf
  have hadj : (T.induce (T.internalNodes : Set V)).Adj ⟨v, hv⟩ ⟨x, hxint⟩ :=
    (mem_neighborFinset T v x).mp hx
  exact hxw (congrArg Subtype.val (huniq ⟨x, hxint⟩ hadj))

end AttachedStarDecomposition

/-! ### 2. Attached-Star Contraction -/

section ContractStar

variable {V : Type*} {G T : SimpleGraph V}

/-- The finset of attached leaves incident to `v` other than `w` in `G`. -/
def starLeaves (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v w : V) : Finset V :=
  (G.neighborFinset v).erase w

/-- Definitional unfolding of `SimpleGraph.starLeaves`. -/
theorem starLeaves_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v w : V) : G.starLeaves v w = (G.neighborFinset v).erase w := by rfl

@[simp, grind =]
theorem mem_starLeaves_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v w x : V} : x ∈ G.starLeaves v w ↔ x ≠ w ∧ G.Adj v x := by
  simp [starLeaves]

/-- The vertex subset remaining after deleting the attached star leaves `G.starLeaves v w`. -/
def contractStarVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v w : V) : Set V :=
  {u : V | u ∉ G.starLeaves v w}

/-- Definitional unfolding of `SimpleGraph.contractStarVerts`. -/
theorem contractStarVerts_def (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v w : V) :
    G.contractStarVerts v w = {u : V | u ∉ G.starLeaves v w} := by rfl

@[simp, grind =]
theorem mem_contractStarVerts_iff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v w u : V} :
    u ∈ G.contractStarVerts v w ↔ u ∉ G.starLeaves v w := by rfl

theorem self_mem_contractStarVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v w : V) : v ∈ G.contractStarVerts v w := by
  simp

theorem target_mem_contractStarVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v w : V) : w ∈ G.contractStarVerts v w := by
  simp

/-- Decidability of membership in `G.contractStarVerts v w`. -/
instance instDecidablePredContractStarVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v w : V) : DecidablePred (· ∈ G.contractStarVerts v w) := fun u ↦
  decidable_of_iff' (u ∉ G.starLeaves v w) G.mem_contractStarVerts_iff

/-- Finiteness of the vertex subtype `G.contractStarVerts v w`. -/
instance instFintypeContractStarVerts (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v w : V) : Fintype (G.contractStarVerts v w) :=
  Subtype.fintype (· ∈ G.contractStarVerts v w)

/-- The attached-star contraction of `G` at `(v, w)`, obtained by inducing `G` on the
complement of `G.starLeaves v w`. -/
def contractStar (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v w : V) : SimpleGraph (G.contractStarVerts v w) :=
  G.induce (G.contractStarVerts v w)

/-- Definitional unfolding of `SimpleGraph.contractStar`. -/
theorem contractStar_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v w : V) : G.contractStar v w = G.induce (G.contractStarVerts v w) := by rfl

/-- Decidability of adjacency in `G.contractStar v w`. -/
instance instDecidableRelContractStarAdj (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v w : V) : DecidableRel (G.contractStar v w).Adj :=
  inferInstanceAs (DecidableRel (G.induce (G.contractStarVerts v w)).Adj)

@[simp, grind =]
theorem contractStar_adj (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v w : V) (a b : G.contractStarVerts v w) :
    (G.contractStar v w).Adj a b ↔ G.Adj a.val b.val := Iff.rfl

private theorem IsTree.mem_contractStarVerts_of_mem_uniquePath_support [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V}
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) {a b : V}
    (ha : a ∈ T.contractStarVerts v w) (hb : b ∈ T.contractStarVerts v w)
    {z : V} (hz : z ∈ (hT.uniquePath a b).support) :
    z ∈ T.contractStarVerts v w := by
  rw [mem_contractStarVerts_iff] at ha hb ⊢
  intro hz_star
  have hza : z ≠ a := fun h ↦ ha (h ▸ hz_star)
  have hzb : z ≠ b := fun h ↦ hb (h ▸ hz_star)
  have hdeg2 := hT.two_le_degree_of_mem_uniquePath_support hz hza hzb
  have hdeg1 := mem_leaves_iff.mp (hleaves z hz_star)
  omega

/-- Contracting an attached star `(v, w)` whose outer neighbors are leaves produces a tree. -/
theorem IsTree.isTree_contractStar [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {v w : V} (_hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) :
    (T.contractStar v w).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v, T.self_mem_contractStarVerts v w⟩⟩⟩,
    hT.isAcyclic.induce _⟩
  exact ⟨((hT.uniquePath a.val b.val).induce (T.contractStarVerts v w) fun z hz ↦
    hT.mem_contractStarVerts_of_mem_uniquePath_support hleaves a.property b.property hz).copy
    (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- After contracting an attached star `(v, w)`, the center `v` has degree `1` (with `w` as its
unique remaining neighbor). -/
theorem IsTree.degree_contractStar_center [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (_hT : T.IsTree) {v w : V} (hadj : T.Adj v w) :
    (T.contractStar v w).degree ⟨v, T.self_mem_contractStarVerts v w⟩ = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨w, T.target_mem_contractStarVerts v w⟩, hadj, fun z hz ↦ Subtype.ext ?_⟩
  have hz_not : z.val ∉ T.starLeaves v w := z.property
  rw [mem_starLeaves_iff, not_and] at hz_not
  by_contra hzw
  exact hz_not hzw hz

/-- Every surviving vertex other than `v` preserves its exact degree under attached-star
contraction. -/
theorem IsTree.degree_contractStar_of_ne [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (_hT : T.IsTree) {v w : V} (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves)
    {z : T.contractStarVerts v w} (hz : z.val ≠ v) :
    (T.contractStar v w).degree z = T.degree z.val := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun y _ ↦ y.val)
    (fun y hy ↦ (mem_neighborFinset T z.val y.val).mpr ((mem_neighborFinset _ z y).mp hy))
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
  rw [mem_neighborFinset] at hu
  have hu_mem : u ∈ T.contractStarVerts v w := by
    rw [mem_contractStarVerts_iff]
    intro hu_star
    obtain ⟨_, -, huniq⟩ := mem_leaves_iff_isTerminalVertex.mp (hleaves u hu_star)
    have huv : T.Adj u v := ((mem_starLeaves_iff T).mp hu_star).2.symm
    exact hz ((huniq z.val hu.symm).trans (huniq v huv).symm)
  exact ⟨⟨u, hu_mem⟩, (mem_neighborFinset _ z ⟨u, hu_mem⟩).mpr hu, rfl⟩

/-- Contracting an attached star centered at an internal node strictly decreases the number of
internal nodes. -/
theorem IsTree.card_internalNodes_contractStar_lt [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {v w : V} (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) (hv : v ∈ T.internalNodes) :
    (T.contractStar v w).internalNodes.card < T.internalNodes.card := by
  have hle : (T.contractStar v w).internalNodes.card ≤ (T.internalNodes.erase v).card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun z hz ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h)
    rw [Finset.mem_coe, mem_internalNodes_iff] at hz
    have hzv : z.val ≠ v := by
      intro hzeq
      have hdeg := hT.degree_contractStar_center hadj
      have hzeq' : z = ⟨v, T.self_mem_contractStarVerts v w⟩ := Subtype.ext hzeq
      rw [hzeq'] at hz
      exact hz hdeg
    rw [Finset.mem_coe, Finset.mem_erase, mem_internalNodes_iff,
      ← hT.degree_contractStar_of_ne hleaves hzv]
    exact ⟨hzv, hz⟩
  exact hle.trans_lt (Finset.card_erase_lt_of_mem hv)

/-- Contracting an attached star centered at an internal node strictly decreases the number of
edges. -/
theorem IsTree.card_edgeFinset_contractStar_lt [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {v w : V} (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) (hv : v ∈ T.internalNodes) :
    (T.contractStar v w).edgeFinset.card < T.edgeFinset.card := by
  have hT' := hT.isTree_contractStar hadj hleaves
  have hdeg_pos : 0 < (T.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨w, (mem_neighborFinset T v w).mpr hadj⟩
  have hdeg_ne : (T.neighborFinset v).card ≠ 1 := by
    rw [card_neighborFinset_eq_degree]
    exact mem_internalNodes_iff.mp hv
  obtain ⟨x, hx, hxw⟩ := Finset.exists_mem_ne (by omega : 1 < (T.neighborFinset v).card) w
  have hx_star : x ∈ T.starLeaves v w := Finset.mem_erase.mpr ⟨hxw, hx⟩
  have hcard_verts :
      Fintype.card (T.contractStarVerts v w) = Fintype.card V - (T.starLeaves v w).card := by
    rw [Fintype.card_of_subtype (Finset.univ \ T.starLeaves v w) (fun u ↦ by simp),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  have hstar_pos : 0 < (T.starLeaves v w).card := Finset.card_pos.mpr ⟨x, hx_star⟩
  have hcard_v_pos : 0 < Fintype.card (T.contractStarVerts v w) :=
    Fintype.card_pos_iff.mpr ⟨⟨v, T.self_mem_contractStarVerts v w⟩⟩
  have he1 := hT'.card_edgeFinset
  have he2 := hT.card_edgeFinset
  omega

/-- The edge list of the unique path between `a` and `b` in `T.contractStar v w` maps under
`Sym2.map Subtype.val` to the edge list of `hT.uniquePath a.1 b.1` in `T`. -/
theorem IsTree.uniquePath_contractStar_edges [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {v w : V} (hadj : T.Adj v w)
    (hleaves : ∀ x ∈ T.starLeaves v w, x ∈ T.leaves) (a b : T.contractStarVerts v w) :
    ((hT.isTree_contractStar hadj hleaves).uniquePath a b).edges.map (Sym2.map Subtype.val) =
      (hT.uniquePath a.val b.val).edges := by
  set hT' := hT.isTree_contractStar hadj hleaves
  let q : (T.induce (T.contractStarVerts v w)).Walk a b :=
    ((hT.uniquePath a.val b.val).induce (T.contractStarVerts v w) fun z hz ↦
      hT.mem_contractStarVerts_of_mem_uniquePath_support hleaves a.property b.property hz).copy
      (Subtype.ext rfl) (Subtype.ext rfl)
  have hq_map : q.map (Embedding.induce (T.contractStarVerts v w)).toHom =
      hT.uniquePath a.val b.val := by
    simp [q]
  have hq_path : q.IsPath := by
    have hnd : (q.map (Embedding.induce (T.contractStarVerts v w)).toHom).support.Nodup :=
      (congrArg Walk.support hq_map) ▸ (hT.uniquePath_isPath a.val b.val).support_nodup
    rw [Walk.support_map] at hnd
    exact (Walk.isPath_def q).mpr
      ((List.nodup_map_iff (Embedding.induce (G := T) (T.contractStarVerts v w)).injective).mp hnd)
  have huniq : hT'.uniquePath a b = q := (hT'.uniquePath_eq_of_isPath hq_path).symm
  rw [huniq]
  exact (Walk.edges_map (Embedding.induce (T.contractStarVerts v w)).toHom q).symm.trans
    (congrArg Walk.edges hq_map)

/-- Crossing edge-list characterization: for any outer leaf `x ∈ T.starLeaves v w` and any
surviving vertex `b ≠ v`, `s(x, v)` lies on `hT.uniquePath x b.1`, and all other edges of
`hT.uniquePath x b.1` are precisely the edges of `hT.uniquePath v b.1`. -/
theorem IsTree.uniquePath_crossing_edges [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {v w : V} (hleaves : ∀ y ∈ T.starLeaves v w, y ∈ T.leaves)
    {x : V} (hx : x ∈ T.starLeaves v w) (b : T.contractStarVerts v w) (_hbv : b.val ≠ v) :
    s(x, v) ∈ (hT.uniquePath x b.val).edges ∧
      ∀ e, e ≠ s(x, v) →
        (e ∈ (hT.uniquePath x b.val).edges ↔ e ∈ (hT.uniquePath v b.val).edges) := by
  have hxv : T.Adj x v := ((mem_starLeaves_iff T).mp hx).2.symm
  have hx_not : x ∉ (hT.uniquePath v b.val).support := by
    intro hmem
    have hmem_c := hT.mem_contractStarVerts_of_mem_uniquePath_support hleaves
      (T.self_mem_contractStarVerts v w) b.property hmem
    exact hmem_c hx
  have hp : (Walk.cons hxv (hT.uniquePath v b.val)).IsPath :=
    (Walk.cons_isPath_iff hxv (hT.uniquePath v b.val)).mpr ⟨hT.uniquePath_isPath v b.val, hx_not⟩
  have huniq : hT.uniquePath x b.val = Walk.cons hxv (hT.uniquePath v b.val) :=
    (hT.uniquePath_eq_of_isPath hp).symm
  rw [huniq, Walk.edges_cons]
  exact ⟨List.mem_cons_self, fun e he ↦ List.mem_cons.trans (or_iff_right he)⟩

/-- Local edge-list characterization: for distinct outer leaves `x, y ∈ T.starLeaves v w`, the
unique path between `x` and `y` in `T` has edge list `[s(x, v), s(v, y)]`. -/
theorem IsTree.uniquePath_local_edges [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {v w x y : V} (hx : x ∈ T.starLeaves v w) (hy : y ∈ T.starLeaves v w)
    (hxy : x ≠ y) :
    (hT.uniquePath x y).edges = [s(x, v), s(v, y)] := by
  have hxv : T.Adj x v := ((mem_starLeaves_iff T).mp hx).2.symm
  have hvy : T.Adj v y := ((mem_starLeaves_iff T).mp hy).2
  let p : T.Walk x y := Walk.cons hxv (Walk.cons hvy Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hxv.ne, hvy.ne, hxy]
  rw [← hT.uniquePath_eq_of_isPath hp]
  rfl

end ContractStar

/-! ### 3. Arbitrary Edge-Set Contraction Quotient -/

section ContractCompl

variable {V : Type*} {G T : SimpleGraph V}

/-- The contraction quotient of `G` obtained by contracting all edges outside
`E₀ : Finset (Sym2 V)`, whose vertices are the connected components of
`G.deleteEdges (E₀ : Set (Sym2 V))`. -/
def contractCompl (G : SimpleGraph V) (E₀ : Finset (Sym2 V)) :
    SimpleGraph (G.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧
    ∃ u v : V,
      (G.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u = C₁ ∧
      (G.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v = C₂ ∧
      G.Adj u v ∧ s(u, v) ∈ E₀
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj, he⟩ ↦
    ⟨hne.symm, v, u, hv, hu, hadj.symm, Sym2.eq_swap ▸ he⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional unfolding of `SimpleGraph.contractCompl`. -/
theorem contractCompl_def (G : SimpleGraph V) (E₀ : Finset (Sym2 V))
    (C₁ C₂ : (G.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent) :
    (G.contractCompl E₀).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u v : V,
        (G.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u = C₁ ∧
        (G.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v = C₂ ∧
        G.Adj u v ∧ s(u, v) ∈ E₀ :=
  Iff.rfl

@[simp, grind =]
theorem contractCompl_adj (G : SimpleGraph V) (E₀ : Finset (Sym2 V))
    (C₁ C₂ : (G.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent) :
    (G.contractCompl E₀).Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u v : V,
        (G.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u = C₁ ∧
        (G.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v = C₂ ∧
        G.Adj u v ∧ s(u, v) ∈ E₀ :=
  Iff.rfl

private instance instDecidablePredMemFinsetCoe {α : Type*} [DecidableEq α] (s : Finset α) :
    DecidablePred (· ∈ (s : Set α)) := fun x ↦
  inferInstanceAs (Decidable (x ∈ s))

/-- Decidability of adjacency in `G.contractCompl E₀`. -/
instance instDecidableRelContractComplAdj (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (E₀ : Finset (Sym2 V)) :
    DecidableRel (G.contractCompl E₀).Adj := fun C₁ C₂ ↦
  let _ : DecidableEq (G.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent :=
    @Quotient.decidableEq _ (G.deleteEdges (E₀ : Set (Sym2 V))).reachableSetoid
      (inferInstance : DecidableRel (G.deleteEdges (E₀ : Set (Sym2 V))).Reachable)
  decidable_of_iff' _ (G.contractCompl_adj E₀ C₁ C₂)

private theorem IsTree.connectedComponentMk_deleteEdges_ne (hT : T.IsTree)
    (E₀ : Finset (Sym2 V)) {u v : V} (hadj : T.Adj u v) (huv : s(u, v) ∈ E₀) :
    (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u ≠
      (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v := by
  intro heq
  exact (isBridge_iff.mp (hT.isBridge_of_adj hadj))
    ((ConnectedComponent.exact heq).mono (T.deleteEdges_anti (Set.singleton_subset_iff.mpr huv)))

/-- Adjacent vertices `u ~ v` in `T` with `s(u, v) ∈ E₀` project to adjacent components in
`T.contractCompl E₀`. -/
theorem IsTree.contractCompl_adj_mk (hT : T.IsTree) (E₀ : Finset (Sym2 V))
    {u v : V} (hadj : T.Adj u v) (huv : s(u, v) ∈ E₀) :
    (T.contractCompl E₀).Adj
      ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u)
      ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v) :=
  ⟨hT.connectedComponentMk_deleteEdges_ne E₀ hadj huv, u, v, rfl, rfl, hadj, huv⟩

/-- In a tree `T`, any edge `u' ~ v'` whose endpoints lie in the same components of
`T.deleteEdges E₀` as the endpoints of an edge `u ~ v` with `s(u, v) ∈ E₀` must coincide with
`(u, v)`. -/
theorem IsTree.eq_endpoints_of_connectedComponentMk_deleteEdges_eq (hT : T.IsTree)
    (E₀ : Finset (Sym2 V)) {u v u' v' : V} (hadj : T.Adj u v) (huv : s(u, v) ∈ E₀)
    (hadj' : T.Adj u' v')
    (hu : (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u' =
      (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u)
    (hv : (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v' =
      (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v) :
    u' = u ∧ v' = v := by
  have hle : T.deleteEdges (E₀ : Set (Sym2 V)) ≤ T.deleteEdges {s(u, v)} :=
    T.deleteEdges_anti (Set.singleton_subset_iff.mpr huv)
  have hle' : T.deleteEdges (E₀ : Set (Sym2 V)) ≤ T.deleteEdges {s(v, u)} :=
    Sym2.eq_swap (a := v) (b := u) ▸ hle
  have hu_br : u' ∈ T.bridgeReachSet u v :=
    mem_bridgeReachSet.mpr ((ConnectedComponent.exact hu).symm.mono hle)
  have hv_br : v' ∈ T.bridgeReachSet v u :=
    mem_bridgeReachSet.mpr ((ConnectedComponent.exact hv).symm.mono hle')
  rw [hT.bridgeReachSet_eq_sector hadj.symm, ← hT.splitSide_def] at hu_br
  rw [hT.bridgeReachSet_eq_sector hadj, ← hT.splitSide_def] at hv_br
  exact hT.eq_endpoints_of_adj_of_mem_splitSide hadj hadj' hu_br hv_br

/-- Contracting all edges of a tree outside any subset `E₀` yields a tree. -/
theorem IsTree.isTree_contractCompl (hT : T.IsTree) (E₀ : Finset (Sym2 V)) :
    (T.contractCompl E₀).IsTree := by
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  let q := H.connectedComponentMk
  have hconn : (T.contractCompl E₀).Connected := by
    obtain ⟨r⟩ := hT.connected.nonempty
    refine (connected_iff _).mpr ⟨ConnectedComponent.ind₂ fun a b ↦ ?_, ⟨q r⟩⟩
    obtain ⟨p⟩ := hT.connected a b
    induction p with
    | nil => exact Reachable.rfl
    | @cons x y z hxy _ ih =>
      by_cases hmem : s(x, y) ∈ E₀
      · exact (hT.contractCompl_adj_mk E₀ hxy hmem).reachable.trans ih
      · have hHad : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, hmem⟩
        have hqxy : H.connectedComponentMk x = H.connectedComponentMk y :=
          ConnectedComponent.connectedComponentMk_eq_of_adj hHad
        rw [hqxy]
        exact ih
  refine ⟨hconn, isAcyclic_iff_forall_adj_isBridge.mpr fun C₁ C₂ hC ↦ ?_⟩
  rw [isBridge_iff]
  rintro ⟨P⟩
  rcases (contractCompl_adj T E₀ C₁ C₂).mp hC with ⟨_, u, v, hu, hv, huv, he⟩
  have hle : H ≤ T.deleteEdges {s(u, v)} :=
    T.deleteEdges_anti (Set.singleton_subset_iff.mpr he)
  have hpres : ∀ {A B : H.ConnectedComponent}
      (Q : ((T.contractCompl E₀).deleteEdges {s(C₁, C₂)}).Walk A B),
      (∀ x : V, q x = A → x ∈ T.bridgeReachSet u v) →
      (∀ y : V, q y = B → y ∈ T.bridgeReachSet u v) := by
    intro A B Q
    induction Q with
    | nil => exact fun hA ↦ hA
    | @cons A B D hAB _ ih =>
      intro hA
      refine ih fun y hy ↦ ?_
      rw [deleteEdges_adj] at hAB
      rcases (contractCompl_adj T E₀ A B).mp hAB.1 with ⟨_, a, b, ha, hb, hab, _⟩
      have ha_br : a ∈ T.bridgeReachSet u v := hA a ha
      have hb_br : b ∈ T.bridgeReachSet u v := by
        by_contra hb_not
        have ha_side : a ∈ hT.splitSide u v := by
          rwa [hT.splitSide_def, ← hT.bridgeReachSet_eq_sector huv.symm]
        have hb_side : b ∈ hT.splitSide v u := by
          rw [← hT.compl_splitSide huv, Set.mem_compl_iff, hT.splitSide_def,
            ← hT.bridgeReachSet_eq_sector huv.symm]
          exact hb_not
        obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide huv hab ha_side hb_side
        exact hAB.2 (Set.mem_singleton_iff.mpr (by rw [← ha, ← hb, hu, hv]))
      exact mem_bridgeReachSet.mpr
        ((mem_bridgeReachSet.mp hb_br).trans
          ((ConnectedComponent.exact (hb.trans hy.symm)).mono hle))
  have hv_br : v ∈ T.bridgeReachSet u v :=
    hpres P (fun x hx ↦ mem_bridgeReachSet.mpr
      ((ConnectedComponent.exact (hu.trans hx.symm)).mono hle)) v hv
  exact (hT.isBridge_of_adj huv.symm).notMem_bridgeReachSet_swap hv_br

/-- When `E₀ ⊆ T.edgeFinset`, the contracted tree `T.contractCompl E₀` has `E₀.card + 1` vertices.
-/
theorem IsTree.card_contractCompl [Fintype V] [DecidableEq V] [DecidableRel T.Adj]
    (hT : T.IsTree) {E₀ : Finset (Sym2 V)} (hE : E₀ ⊆ T.edgeFinset) :
    Fintype.card (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent = E₀.card + 1 := by
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  have hH_acyc : H.IsAcyclic := hT.isAcyclic.anti (T.deleteEdges_le _)
  have hsub : (E₀ : Set (Sym2 V)) ⊆ T.edgeSet := by
    simpa [← coe_edgeFinset] using hE
  have h1 : T.edgeSet.ncard - E₀.card +
      Fintype.card (T.deleteEdges (E₀ : Set (Sym2 V))).ConnectedComponent = Fintype.card V := by
    have hcount := hH_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [edgeSet_deleteEdges, Set.ncard_sdiff hsub (Set.toFinite _), Set.ncard_coe_finset,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hcount
    exact hcount
  have h2 : T.edgeSet.ncard + 1 = Fintype.card V := by
    rw [← T.coe_edgeFinset, Set.ncard_coe_finset]
    exact hT.card_edgeFinset
  have hE_le : E₀.card ≤ T.edgeSet.ncard := by
    simpa using Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

/-- When `E₀ ⊆ T.edgeFinset`, the edges of `T.contractCompl E₀` are in canonical bijection with
`E₀`, identifying `s(q u, q v)` with `s(u, v)`. -/
noncomputable def IsTree.contractComplEdgeEquiv [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {E₀ : Finset (Sym2 V)} (hE : E₀ ⊆ T.edgeFinset) :
    (T.contractCompl E₀).edgeFinset ≃ E₀ := by
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  let q := H.connectedComponentMk
  let f : E₀ → (T.contractCompl E₀).edgeFinset := fun e ↦
    ⟨Sym2.map q e.val, by
      rcases e with ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : T.Adj u v := mem_edgeFinset.mp (hE he)
        exact mem_edgeFinset.mpr (hT.contractCompl_adj_mk E₀ hadj he)⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun e₁ e₂ heq ↦ Subtype.ext ?_, fun e' ↦ ?_⟩
    · rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : T.Adj u₁ v₁ := mem_edgeFinset.mp (hE he₁)
          have h2 : T.Adj u₂ v₂ := mem_edgeFinset.mp (hE he₂)
          have hsym : s(q u₁, q v₁) = s(q u₂, q v₂) := congrArg Subtype.val heq
          rcases Sym2.eq_iff.mp hsym with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · obtain ⟨rfl, rfl⟩ :=
              hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq E₀ h1 he₁ h2 hu.symm hv.symm
            rfl
          · obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq
              E₀ h2.symm (Sym2.eq_swap ▸ he₂) h1 hu hv
            exact Sym2.eq_swap
    · rcases e' with ⟨e', he'⟩
      induction e' using Sym2.ind with
      | _ C₁ C₂ =>
        rw [mem_edgeFinset] at he'
        rw [mem_edgeSet, contractCompl_adj] at he'
        rcases he' with ⟨_, u, v, rfl, rfl, _, huv⟩
        exact ⟨⟨s(u, v), huv⟩, Subtype.ext rfl⟩
  exact (Equiv.ofBijective f hbij).symm

@[simp]
theorem IsTree.contractComplEdgeEquiv_symm_apply_coe [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {E₀ : Finset (Sym2 V)} (hE : E₀ ⊆ T.edgeFinset)
    (e : E₀) :
    ((hT.contractComplEdgeEquiv hE).symm e).val =
      Sym2.map (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk e.val := by
  rfl

@[simp]
theorem IsTree.contractComplEdgeEquiv_apply_mk [Fintype V] [DecidableEq V]
    [DecidableRel T.Adj] (hT : T.IsTree) {E₀ : Finset (Sym2 V)} (hE : E₀ ⊆ T.edgeFinset)
    {u v : V} (hadj : T.Adj u v) (huv : s(u, v) ∈ E₀) :
    (hT.contractComplEdgeEquiv hE
      ⟨s((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u,
          (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v),
        mem_edgeFinset.mpr (hT.contractCompl_adj_mk E₀ hadj huv)⟩).val = s(u, v) := by
  have hsymm :
      (⟨s((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u,
          (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v),
        mem_edgeFinset.mpr (hT.contractCompl_adj_mk E₀ hadj huv)⟩ :
        (T.contractCompl E₀).edgeFinset) =
      (hT.contractComplEdgeEquiv hE).symm ⟨s(u, v), huv⟩ :=
    Subtype.ext rfl
  rw [hsymm, Equiv.apply_symm_apply]

private theorem Walk.eq_of_edges_eq_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.edges = []) : u = v := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private noncomputable def Walk.projectContractCompl (hT : T.IsTree) (E₀ : Finset (Sym2 V))
    [DecidablePred (· ∈ E₀)] :
    ∀ {a b : V}, T.Walk a b →
      (T.contractCompl E₀).Walk
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk a)
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk b)
  | _, _, .nil => .nil
  | x, _, .cons hxy rest =>
    if hmem : s(x, _) ∈ E₀ then
      .cons (hT.contractCompl_adj_mk E₀ hxy hmem) (Walk.projectContractCompl hT E₀ rest)
    else
      have heq : (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk x =
          (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk _ :=
        ConnectedComponent.connectedComponentMk_eq_of_adj (deleteEdges_adj.mpr ⟨hxy, hmem⟩)
      (Walk.projectContractCompl hT E₀ rest).copy heq.symm rfl

private theorem Walk.edges_projectContractCompl (hT : T.IsTree) (E₀ : Finset (Sym2 V))
    [DecidablePred (· ∈ E₀)] {a b : V} (p : T.Walk a b) :
    (Walk.projectContractCompl hT E₀ p).edges =
      (p.edges.filter (· ∈ E₀)).map
        (Sym2.map (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk) := by
  induction p with
  | nil => rfl
  | @cons x y z hxy rest ih =>
    by_cases hmem : s(x, y) ∈ E₀
    · simp only [Walk.projectContractCompl, dite_eq_left hmem, Walk.edges_cons,
        List.filter_cons, decide_eq_true hmem, ↓reduceIte, List.map_cons, Sym2.map_mk, ih]
    · simp only [Walk.projectContractCompl, dite_eq_right hmem, Walk.edges_copy,
        Walk.edges_cons, List.filter_cons, decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte,
        ih]

/-- The edge list of the unique path between `q a` and `q b` in `T.contractCompl E₀` is obtained
from `(hT.uniquePath a b).edges` by filtering to `E₀` and mapping endpoints through `q`. -/
theorem IsTree.uniquePath_contractCompl_edges (hT : T.IsTree) (E₀ : Finset (Sym2 V))
    [DecidablePred (· ∈ E₀)] (a b : V) :
    ((hT.isTree_contractCompl E₀).uniquePath
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk a)
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk b)).edges =
      ((hT.uniquePath a b).edges.filter (· ∈ E₀)).map
        (Sym2.map (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk) := by
  classical
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  let q := H.connectedComponentMk
  let hTc := hT.isTree_contractCompl E₀
  let p := hT.uniquePath a b
  let Q := Walk.projectContractCompl hT E₀ p
  have hQ_edges : Q.edges = (p.edges.filter (· ∈ E₀)).map (Sym2.map q) :=
    Walk.edges_projectContractCompl hT E₀ p
  have hnodup_filt : (p.edges.filter (· ∈ E₀)).Nodup :=
    (Walk.edges_nodup_of_support_nodup (hT.uniquePath_isPath a b).support_nodup).filter _
  have hnodup_Q : Q.edges.Nodup := by
    rw [hQ_edges]
    refine hnodup_filt.map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
    rw [List.mem_filter] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1 : T.Adj u₁ v₁ := p.adj_of_mem_edges he₁.1
        have h2 : T.Adj u₂ v₂ := p.adj_of_mem_edges he₂.1
        have he₁' : s(u₁, v₁) ∈ E₀ := of_decide_eq_true he₁.2
        have he₂' : s(u₂, v₂) ∈ E₀ := of_decide_eq_true he₂.2
        simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · obtain ⟨rfl, rfl⟩ :=
            hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq E₀ h1 he₁' h2 hu.symm hv.symm
          rfl
        · obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq
            E₀ h2.symm (Sym2.eq_swap ▸ he₂') h1 hu hv
          exact Sym2.eq_swap
  have hQ_path : Q.IsPath :=
    (hTc.isAcyclic.isPath_iff_isChain Q).mpr hnodup_Q.isChain
  rw [← hTc.uniquePath_eq_of_isPath hQ_path]
  convert hQ_edges

/-- Unique-path edge-membership correspondence under `T.contractCompl E₀`: for any edge
`s(u, v) ∈ E₀` of `T`, `s(q u, q v)` lies on the unique path between `q a` and `q b` iff
`s(u, v)` lies on `hT.uniquePath a b`; moreover, `q a = q b` iff `hT.uniquePath a b` uses no edge
of `E₀`. -/
theorem IsTree.mem_uniquePath_edges_contractCompl_iff (hT : T.IsTree) {E₀ : Finset (Sym2 V)}
    (a b : V) {u v : V} (hadj : T.Adj u v) (huv : s(u, v) ∈ E₀) :
    (s((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk u,
        (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk v) ∈
      ((hT.isTree_contractCompl E₀).uniquePath
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk a)
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk b)).edges ↔
      s(u, v) ∈ (hT.uniquePath a b).edges) ∧
    ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk a =
      (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk b ↔
      ∀ e ∈ E₀, e ∉ (hT.uniquePath a b).edges) := by
  classical
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  let q := H.connectedComponentMk
  let hTc := hT.isTree_contractCompl E₀
  have hedges := hT.uniquePath_contractCompl_edges E₀ a b
  refine ⟨?_, ?_⟩
  · rw [hedges, List.mem_map]
    constructor
    · rintro ⟨e, he, heq⟩
      rw [List.mem_filter] at he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : T.Adj x y := (hT.uniquePath a b).adj_of_mem_edges he.1
        simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · obtain ⟨rfl, rfl⟩ :=
            hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq E₀ hadj huv hxy hx hy
          exact he.1
        · obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq
            E₀ hadj.symm (Sym2.eq_swap ▸ huv) hxy hx hy
          rw [Sym2.eq_swap]
          exact he.1
    · intro hmem
      exact ⟨s(u, v), List.mem_filter.mpr ⟨hmem, decide_eq_true huv⟩, rfl⟩
  · constructor
    · intro hq e he hmem
      have hnil : (hTc.uniquePath (q a) (q b)).edges = [] := by
        rw [show q a = q b from hq, hTc.uniquePath_self]
        rfl
      rw [hedges, List.map_eq_nil_iff, List.filter_eq_nil_iff] at hnil
      exact absurd (decide_eq_true he) (hnil e hmem)
    · intro hnot
      have hfilt : (hT.uniquePath a b).edges.filter (· ∈ E₀) = [] := by
        rw [List.filter_eq_nil_iff]
        intro e hmem hdec
        exact hnot e (of_decide_eq_true hdec) hmem
      have hnil : (hTc.uniquePath (q a) (q b)).edges = [] := by
        rw [hedges, hfilt, List.map_nil]
      exact (hTc.uniquePath (q a) (q b)).eq_of_edges_eq_nil hnil

end ContractCompl

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive witness: contracting the attached star `(0, 1)` of `quartetTree` produces a
nontrivial tree and reduces `internalNodes.card` from `2` to `1`. -/
theorem witness_contractStar_quartetTree :
    (quartetTree.contractStar 0 1).IsTree ∧
      Nontrivial (quartetTree.contractStarVerts 0 1) ∧
      quartetTree.internalNodes.card = 2 ∧
      (quartetTree.contractStar 0 1).internalNodes.card = 1 := by
  have htree : (quartetTree.contractStar 0 1).IsTree :=
    isTree_quartetTree.isTree_contractStar (by decide) (by decide)
  have hnt : Nontrivial (quartetTree.contractStarVerts 0 1) :=
    ⟨⟨⟨0, quartetTree.self_mem_contractStarVerts 0 1⟩,
      ⟨1, quartetTree.target_mem_contractStarVerts 0 1⟩, by decide⟩⟩
  exact ⟨htree, hnt, by decide, by decide⟩

/-- Positive witness: contracting the middle edge `s(1, 2)` of `pathGraph 4` (retaining
`E₀ = {s(0, 1), s(2, 3)}`) yields a 2-edge tree on 3 components isomorphic to `pathGraph 3`. -/
theorem witness_contractCompl_pathGraph :
    ((pathGraph 4).contractCompl ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4)))).IsTree ∧
      Fintype.card
        ((pathGraph 4).deleteEdges
          (({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))).ConnectedComponent =
        3 ∧
      ((pathGraph 4).contractCompl
        ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4)))).edgeFinset.card = 2 ∧
      Nonempty
        ((pathGraph 4).contractCompl ({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) ≃g
          pathGraph 3) := by
  let E₀ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  have hP4 : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hE : E₀ ⊆ (pathGraph 4).edgeFinset := by decide
  have hTc : ((pathGraph 4).contractCompl E₀).IsTree := hP4.isTree_contractCompl E₀
  have hcardV :
      Fintype.card
        ((pathGraph 4).deleteEdges (E₀ : Set (Sym2 (Fin 4)))).ConnectedComponent = 3 := by
    rw [hP4.card_contractCompl hE]
    decide
  have hcardE : ((pathGraph 4).contractCompl E₀).edgeFinset.card = 2 := by
    rw [← Fintype.card_coe ((pathGraph 4).contractCompl E₀).edgeFinset,
      Fintype.card_congr (hP4.contractComplEdgeEquiv hE), Fintype.card_coe]
    decide
  refine ⟨hTc, hcardV, hcardE, ?_⟩
  let q := ((pathGraph 4).deleteEdges (E₀ : Set (Sym2 (Fin 4)))).connectedComponentMk
  have h01 : (pathGraph 4).Adj 0 1 := by decide
  have h12 : (pathGraph 4).Adj 1 2 := by decide
  have h23 : (pathGraph 4).Adj 2 3 := by decide
  have h01E : s((0 : Fin 4), 1) ∈ E₀ := by decide
  have h23E : s((2 : Fin 4), 3) ∈ E₀ := by decide
  have h12_not : s((1 : Fin 4), 2) ∉ E₀ := by decide
  have hq12 : q 1 = q 2 :=
    ConnectedComponent.connectedComponentMk_eq_of_adj (deleteEdges_adj.mpr ⟨h12, h12_not⟩)
  have hq01 : q 0 ≠ q 1 := hP4.connectedComponentMk_deleteEdges_ne E₀ h01 h01E
  have hq13 : q 1 ≠ q 3 := by
    rw [hq12]
    exact hP4.connectedComponentMk_deleteEdges_ne E₀ h23 h23E
  have hq03 : q 0 ≠ q 3 := by
    intro heq
    have hnot := (hP4.mem_uniquePath_edges_contractCompl_iff 0 3 h01 h01E).2.mp heq
    let p03 : (pathGraph 4).Walk 0 3 :=
      Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))
    have hp03 : p03.IsPath := by
      rw [Walk.isPath_def]
      simp [p03]
    have hmem01 : s((0 : Fin 4), 1) ∈ (hP4.uniquePath 0 3).edges := by
      rw [← hP4.uniquePath_eq_of_isPath hp03]
      simp [p03]
    exact hnot s(0, 1) h01E hmem01
  let f : Fin 3 → ((pathGraph 4).deleteEdges (E₀ : Set (Sym2 (Fin 4)))).ConnectedComponent :=
    fun | 0 => q 0 | 1 => q 1 | 2 => q 3
  have hinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hq01
    · exact absurd hab hq03
    · exact absurd hab.symm hq01
    · rfl
    · exact absurd hab hq13
    · exact absurd hab.symm hq03
    · exact absurd hab.symm hq13
    · rfl
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_fin]; exact hcardV.symm⟩
  refine ⟨⟨(Equiv.ofBijective f hbij).symm, fun {A B} ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := hbij.surjective A
  obtain ⟨b, rfl⟩ := hbij.surjective B
  simp only [Equiv.ofBijective_symm_apply_apply]
  have hadj01 : ((pathGraph 4).contractCompl E₀).Adj (q 0) (q 1) :=
    hP4.contractCompl_adj_mk E₀ h01 h01E
  have hadj13 : ((pathGraph 4).contractCompl E₀).Adj (q 1) (q 3) := by
    rw [hq12]
    exact hP4.contractCompl_adj_mk E₀ h23 h23E
  have hnot03 : ¬((pathGraph 4).contractCompl E₀).Adj (q 0) (q 3) := by
    intro hadj
    rcases (contractCompl_adj _ E₀ (q 0) (q 3)).mp hadj with ⟨_, u, v, hu, hv, _, huv⟩
    have huv' : s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3) := by simpa [E₀] using huv
    rcases huv' with huv' | huv' <;> rcases Sym2.eq_iff.mp huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hv hq13
    · exact absurd hu.symm hq01
    · exact absurd (hq12.trans hu).symm hq01
    · exact absurd hu.symm hq03
  fin_cases a <;> fin_cases b <;> simp only [f, pathGraph_adj]
  · simp
  · exact ⟨fun _ ↦ hadj01, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hnot03⟩
  · exact ⟨fun _ ↦ hadj01.symm, fun _ ↦ by decide⟩
  · simp
  · exact ⟨fun _ ↦ hadj13, fun _ ↦ by decide⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h.symm hnot03⟩
  · exact ⟨fun _ ↦ hadj13.symm, fun _ ↦ by decide⟩
  · simp

end Witnesses

end SimpleGraph
