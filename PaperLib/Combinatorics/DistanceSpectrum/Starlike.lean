/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import TauCeti.Combinatorics.SimpleGraph.BranchComponents

/-!
# Branch Vertices, Starlike Trees, Spider Graphs, and Tree Component Decompositions

Reusable Layer-3 combinatorics of branch vertices (vertices of degree at least `3`), starlike
trees, spider graphs (extending `SimpleGraph.spiderGraph` from
`PaperLib.Combinatorics.ErdosHajnal.Closures`), the classification of finite starlike trees as
spider graphs, and vertex-deletion component decompositions for arbitrary finite trees.

## Main declarations

- **Branch vertices & starlike trees**: `IsBranchVertex`, `branchVertexSet`, `branchVertexFinset`,
  `IsStarlike`, degree/cardinality characterizations, `Iso` invariance, witnesses (`pathGraph`,
  `starGraph`, `doubleStar`), handshaking leaf formula
  (`IsTree.sum_degree_sub_two_eq_card_leafFinset`), and non-starlike lower bounds
  (`IsTree.card_branchVertexFinset_add_two_le_card_leafFinset`,
  `IsTree.four_le_card_leafFinset_of_not_isStarlike`, `IsTree.six_le_card_of_not_isStarlike`).
- **Tree distances & spider graph API**: `IsTree.dist_eq_length_of_isPath`,
  `dist_spiderGraph_none_some`, `dist_spiderGraph_some_none`,
  `dist_spiderGraph_some_same_of_le`, `dist_spiderGraph_some_same`, `dist_spiderGraph_some_ne`,
  `card_edgeFinset_spiderGraph`, `degree_spiderGraph_none(_eq_card_filter)`,
  `isLeaf_spiderGraph_some_iff`, `isNonLeaf_spiderGraph_some_iff`, `degree_spiderGraph_some`,
  `not_isBranchVertex_spiderGraph_some`, `isStarlike_spiderGraph`,
  `isCaterpillar_spiderGraph_iff`, `not_isCaterpillar_spiderGraph_iff`, `spiderGraphIsoOfEquiv`.
- **Starlike-spider classification**:
  `IsTree.exists_iso_pathGraph_start_zero`,
  `IsTree.exists_iso_spiderGraph_of_forall_ne_not_isBranchVertex`,
  `IsStarlike.exists_iso_spiderGraph`.
- **Vertex-deletion component decomposition**:
  `IsTree.not_isCaterpillar_iff_exists_three_nonLeaf_neighbors`,
  `IsTree.isTree_connectedComponent_induce_compl_singleton`,
  `IsTree.sum_card_connectedComponent_compl_singleton(_add_one)`,
  `IsTree.two_le_card_connectedComponent_compl_singleton_iff`,
  `IsTree.exists_vertex_three_ge_two_components_of_not_isCaterpillar`,
  `IsTree.seven_le_card_of_not_isCaterpillar`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Branch Vertices and Starlike Trees -/

section BranchAndStarlike

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v` is a **branch vertex** of `G` if it has at least three pairwise distinct
neighbors (equivalently, degree at least `3` when locally finite). -/
def IsBranchVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃ u₁ u₂ u₃ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.Adj v u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃

lemma isBranchVertex_def (G : SimpleGraph V) (v : V) :
    G.IsBranchVertex v = (∃ u₁ u₂ u₃ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.Adj v u₃ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃) := rfl

@[simp, grind =] lemma isBranchVertex_iff {v : V} :
    G.IsBranchVertex v ↔ ∃ u₁ u₂ u₃ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ G.Adj v u₃ ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := Iff.rfl

/-- Every branch vertex is a non-leaf vertex. -/
lemma IsBranchVertex.isNonLeaf {v : V} (hv : G.IsBranchVertex v) : G.IsNonLeaf v :=
  let ⟨u₁, u₂, _, h1, h2, _, h12, _, _⟩ := hv; ⟨u₁, h1, u₂, h2, h12⟩

/-- A branch vertex is never a leaf. -/
lemma IsBranchVertex.not_isLeaf {v : V} (hv : G.IsBranchVertex v) : ¬ G.IsLeaf v :=
  hv.isNonLeaf.not_isLeaf

/-- On a locally finite vertex, `G.IsBranchVertex v` holds iff `3 ≤ G.degree v`. -/
theorem isBranchVertex_iff_three_le_degree {v : V} [Fintype (G.neighborSet v)] :
    G.IsBranchVertex v ↔ 3 ≤ G.degree v := by
  rw [← card_neighborFinset_eq_degree, show (3 ≤ (G.neighborFinset v).card) ↔
    2 < (G.neighborFinset v).card by omega, Finset.two_lt_card_iff]
  simp only [mem_neighborFinset, isBranchVertex_iff]

/-- Graph isomorphisms preserve branch vertices. -/
theorem Iso.isBranchVertex_iff (e : G ≃g H) (v : V) :
    G.IsBranchVertex v ↔ H.IsBranchVertex (e v) := by
  refine ⟨fun ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ ↦
      ⟨e u₁, e u₂, e u₃, e.map_adj_iff.mpr h1, e.map_adj_iff.mpr h2, e.map_adj_iff.mpr h3,
        e.injective.ne h12, e.injective.ne h13, e.injective.ne h23⟩,
    fun ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ ↦
      ⟨e.symm u₁, e.symm u₂, e.symm u₃, by simpa using e.symm.map_adj_iff.mpr h1,
        by simpa using e.symm.map_adj_iff.mpr h2, by simpa using e.symm.map_adj_iff.mpr h3,
        e.symm.injective.ne h12, e.symm.injective.ne h13, e.symm.injective.ne h23⟩⟩

/-- The set of all branch vertices (vertices with at least three distinct neighbors) of `G`. -/
def branchVertexSet (G : SimpleGraph V) : Set V := {v | G.IsBranchVertex v}

lemma branchVertexSet_def (G : SimpleGraph V) : G.branchVertexSet = {v | G.IsBranchVertex v} := rfl

@[simp, grind =] lemma mem_branchVertexSet_iff {v : V} :
    v ∈ G.branchVertexSet ↔ G.IsBranchVertex v := Iff.rfl

/-- Graph isomorphisms map `branchVertexSet` onto `branchVertexSet`. -/
theorem Iso.image_branchVertexSet (e : G ≃g H) :
    e '' G.branchVertexSet = H.branchVertexSet := Set.ext fun w ↦
  ⟨by rintro ⟨v, hv, rfl⟩; exact (e.isBranchVertex_iff v).mp hv, fun hw ↦
    ⟨e.symm w, (e.isBranchVertex_iff (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩⟩

/-- On a finite vertex type, the `Finset` of all branch vertices of `G` (requiring no
`[DecidableRel]`). -/
noncomputable def branchVertexFinset [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact G.branchVertexSet.toFinset

@[simp] lemma coe_branchVertexFinset [Fintype V] (G : SimpleGraph V) :
    (G.branchVertexFinset : Set V) = G.branchVertexSet := by classical simp [branchVertexFinset]

@[simp, grind =] lemma mem_branchVertexFinset [Fintype V] {v : V} :
    v ∈ G.branchVertexFinset ↔ G.IsBranchVertex v := by classical simp [branchVertexFinset]

/-- The cardinality of `G.branchVertexFinset` equals `G.branchVertexSet.ncard`. -/
theorem card_branchVertexFinset_eq_ncard_branchVertexSet [Fintype V] (G : SimpleGraph V) :
    G.branchVertexFinset.card = G.branchVertexSet.ncard := by
  classical simp [branchVertexFinset, Set.ncard_eq_toFinset_card']

/-- The sets of leaves and branch vertices of a finite graph are disjoint. -/
lemma disjoint_leafFinset_branchVertexFinset [Fintype V] (G : SimpleGraph V) :
    Disjoint G.leafFinset G.branchVertexFinset :=
  Finset.disjoint_left.mpr fun _ hl hb ↦
    (mem_branchVertexFinset.mp hb).not_isLeaf (mem_leafFinset.mp hl)

/-- Positive witness for `IsBranchVertex` on the nontrivial carrier `Fin 4`. -/
theorem exists_isBranchVertex_nontrivial : ∃ v : Fin 4, (starGraph (0 : Fin 4)).IsBranchVertex v :=
  ⟨0, 1, 2, 3, by simp [starGraph_adj], by simp [starGraph_adj], by simp [starGraph_adj],
    by decide, by decide, by decide⟩

/-- Negative witness for `IsBranchVertex` on the nontrivial carrier `Fin 4`. -/
theorem exists_not_isBranchVertex_nontrivial :
    ∃ v : Fin 4, ¬ (starGraph (0 : Fin 4)).IsBranchVertex v :=
  ⟨1, fun ⟨u₁, u₂, _, h1, h2, _, h12, _, _⟩ ↦ by
    rw [starGraph_adj] at h1 h2
    exact h12 ((h1.2.resolve_left (by decide)).trans (h2.2.resolve_left (by decide)).symm)⟩

/-- A simple graph `G` is **starlike** if it is a tree containing at most one branch vertex
(vertex of degree at least `3`). -/
def IsStarlike (G : SimpleGraph V) : Prop := G.IsTree ∧ G.branchVertexSet.Subsingleton

lemma isStarlike_def (G : SimpleGraph V) :
    G.IsStarlike = (G.IsTree ∧ G.branchVertexSet.Subsingleton) := rfl

@[simp, grind =] lemma isStarlike_iff :
    G.IsStarlike ↔ G.IsTree ∧ G.branchVertexSet.Subsingleton := Iff.rfl

lemma IsStarlike.isTree (h : G.IsStarlike) : G.IsTree := h.1

lemma IsStarlike.subsingleton_branchVertexSet (h : G.IsStarlike) :
    G.branchVertexSet.Subsingleton := h.2

/-- Graph isomorphisms preserve the starlike property. -/
theorem Iso.isStarlike_iff (e : G ≃g H) : G.IsStarlike ↔ H.IsStarlike := by
  refine and_congr e.isTree_iff ?_; rw [← e.image_branchVertexSet]
  exact ⟨fun h ↦ h.image e, fun h x hx y hy ↦ e.injective (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)⟩

/-- On a finite vertex type, `G` is starlike iff it is a tree with at most one branch vertex. -/
theorem isStarlike_iff_card_branchVertexFinset_le_one [Fintype V] (G : SimpleGraph V) :
    G.IsStarlike ↔ G.IsTree ∧ G.branchVertexFinset.card ≤ 1 := by
  simp only [isStarlike_iff, Finset.card_le_one, mem_branchVertexFinset, Set.Subsingleton,
    mem_branchVertexSet_iff]

/-- A tree fails to be starlike iff it has two distinct branch vertices. -/
theorem IsTree.not_isStarlike_iff_exists_ne_branchVertex (hT : G.IsTree) :
    ¬ G.IsStarlike ↔ ∃ u v : V, u ≠ v ∧ G.IsBranchVertex u ∧ G.IsBranchVertex v := by
  rw [isStarlike_iff, not_and_or]
  simp only [hT, not_true_eq_false, false_or, Set.not_subsingleton_iff]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ⟨u, v, huv, hu, hv⟩,
    fun ⟨u, v, huv, hu, hv⟩ ↦ ⟨u, hu, v, hv, huv⟩⟩

/-- A finite tree fails to be starlike iff it has at least two branch vertices. -/
theorem IsTree.not_isStarlike_iff_two_le_card_branchVertexFinset [Fintype V] (hT : G.IsTree) :
    ¬ G.IsStarlike ↔ 2 ≤ G.branchVertexFinset.card := by
  rw [isStarlike_iff_card_branchVertexFinset_le_one]; simp only [hT, true_and, not_le]; omega

/-- Every nonempty path graph `pathGraph n` (`n ≠ 0`) is starlike. -/
theorem isStarlike_pathGraph {n : ℕ} (hn : n ≠ 0) : (pathGraph n).IsStarlike := by
  refine ⟨isTree_pathGraph.mpr hn, fun v hv _ _ ↦ ?_⟩
  exfalso; obtain ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩ := hv
  rw [pathGraph_adj] at h1 h2 h3
  have : u₁.val ≠ u₂.val := fun h ↦ h12 (Fin.ext h)
  have : u₁.val ≠ u₃.val := fun h ↦ h13 (Fin.ext h)
  have : u₂.val ≠ u₃.val := fun h ↦ h23 (Fin.ext h); omega

/-- Every star graph `starGraph r` is starlike. -/
theorem isStarlike_starGraph (r : V) : (starGraph r).IsStarlike := by
  have eq_r : ∀ {v : V}, (starGraph r).IsBranchVertex v → v = r := fun hv ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := hv.isNonLeaf
    rw [mem_neighborSet, starGraph_adj] at ha hb
    exact ha.2.elim id fun h ↦ hb.2.elim id fun h' ↦ absurd (h.trans h'.symm) hab
  exact ⟨isTree_starGraph r, fun u hu v hv ↦ (eq_r hu).trans (eq_r hv).symm⟩

/-- For `2 ≤ a` and `2 ≤ b`, the double star `doubleStar a b` is not starlike (both centers
have degree at least `3`). -/
theorem not_isStarlike_doubleStar {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ (doubleStar a b).IsStarlike := by
  rw [(isTree_doubleStar a b).not_isStarlike_iff_exists_ne_branchVertex]
  refine ⟨.inl none, .inr none, by simp, ?_, ?_⟩
  · rw [isBranchVertex_iff_three_le_degree, degree_doubleStar_inl_none]; omega
  · rw [isBranchVertex_iff_three_le_degree, degree_doubleStar_inr_none]; omega

/-- Positive witness for `IsStarlike` on the nontrivial carrier `Fin 4`. -/
theorem exists_isStarlike_nontrivial : ∃ G : SimpleGraph (Fin 4), G.IsStarlike :=
  ⟨starGraph (0 : Fin 4), isStarlike_starGraph 0⟩

/-- Negative witness for `IsStarlike` on the nontrivial double star `doubleStar 2 2`. -/
theorem exists_not_isStarlike_nontrivial :
    ∃ G : SimpleGraph (Option (Fin 2) ⊕ Option (Fin 2)), G.IsTree ∧ ¬ G.IsStarlike :=
  ⟨doubleStar 2 2, isTree_doubleStar 2 2, not_isStarlike_doubleStar le_rfl le_rfl⟩

/-- In any finite tree on a nontrivial vertex type, the number of leaves is at least two more
than the number of branch vertices. -/
theorem IsTree.card_branchVertexFinset_add_two_le_card_leafFinset [Fintype V] [Nontrivial V]
    (hT : G.IsTree) : G.branchVertexFinset.card + 2 ≤ G.leafFinset.card := by
  classical
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hT.connected.preconnected v u
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hvw _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
  have hpt : ∀ v : V,
      (if v ∈ G.leafFinset then 1 else 2) + (if v ∈ G.branchVertexFinset then 1 else 0) ≤
        G.degree v := fun v ↦ by
    by_cases hl : v ∈ G.leafFinset
    · have hnb : v ∉ G.branchVertexFinset :=
        Finset.disjoint_left.mp (disjoint_leafFinset_branchVertexFinset G) hl
      simp [hl, hnb, isLeaf_iff_degree_eq_one.mp (mem_leafFinset.mp hl)]
    · by_cases hb : v ∈ G.branchVertexFinset
      · simp [hl, hb, isBranchVertex_iff_three_le_degree.mp (mem_branchVertexFinset.mp hb)]
      · have hd1 : G.degree v ≠ 1 := fun h ↦
          hl (mem_leafFinset.mpr (isLeaf_iff_degree_eq_one.mpr h))
        have hpos := hdeg_pos v; simp only [hl, hb, ↓reduceIte, add_zero]; omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _hv ↦ hpt v
  rw [Finset.sum_add_distrib] at hsum
  have hL : (∑ v : V, if v ∈ G.leafFinset then 1 else 2) + G.leafFinset.card =
      2 * Fintype.card V := by
    have h1 : ∀ v : V, (if v ∈ G.leafFinset then 1 else 2) +
        (if v ∈ G.leafFinset then 1 else 0) = 2 := fun v ↦ by split_ifs <;> omega
    have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _hv ↦ h1 v
    rw [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
      show (Finset.univ.filter fun v ↦ v ∈ G.leafFinset) = G.leafFinset by ext; simp,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h2
    exact h2
  have hB : (∑ v : V, if v ∈ G.branchVertexFinset then 1 else 0) = G.branchVertexFinset.card := by
    rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext; simp
  have hdeg : (∑ v : V, G.degree v) + 2 = 2 * Fintype.card V := by
    rw [G.sum_degrees_eq_twice_card_edges]; have he := hT.card_edgeFinset; omega
  omega

/-- Every finite non-starlike tree has at least `4` leaves. -/
theorem IsTree.four_le_card_leafFinset_of_not_isStarlike [Fintype V]
    (hT : G.IsTree) (hns : ¬ G.IsStarlike) : 4 ≤ G.leafFinset.card := by
  obtain ⟨u, v, huv, _, _⟩ := hT.not_isStarlike_iff_exists_ne_branchVertex.mp hns
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  have h2 := hT.not_isStarlike_iff_two_le_card_branchVertexFinset.mp hns
  have hL := hT.card_branchVertexFinset_add_two_le_card_leafFinset; omega

/-- Every finite non-starlike tree has at least `6` vertices. -/
theorem IsTree.six_le_card_of_not_isStarlike [Fintype V]
    (hT : G.IsTree) (hns : ¬ G.IsStarlike) : 6 ≤ Fintype.card V := by
  classical
  have hL := hT.four_le_card_leafFinset_of_not_isStarlike hns
  have hB := hT.not_isStarlike_iff_two_le_card_branchVertexFinset.mp hns
  have hunion : (G.leafFinset ∪ G.branchVertexFinset).card ≤ Fintype.card V := by
    simpa only [Finset.card_univ] using Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint (disjoint_leafFinset_branchVertexFinset G)] at hunion; omega

end BranchAndStarlike

/-! ### 2. Tree Distances and Spider Graph API -/

section SpiderGraphAPI

variable {V ι κ : Type*}

/-- In any tree, the graph distance between two vertices equals the length of any path
connecting them. -/
theorem IsTree.dist_eq_length_of_isPath {G : SimpleGraph V} (hG : G.IsTree)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : G.dist u v = p.length := by
  obtain ⟨q, hq⟩ := hG.connected.exists_walk_length_eq_dist u v
  have heq : (⟨q, q.isPath_of_length_eq_dist hq⟩ : G.Path u v) = ⟨p, hp⟩ :=
    (hG.isAcyclic.subsingleton_path u v).elim _ _
  exact hq.symm.trans (congrArg (fun r : G.Path u v ↦ r.val.length) heq)

private def spiderToCenterWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i), (spiderGraph arms).Walk (some ⟨i, ⟨k, hk⟩⟩) none
  | 0, hk => .cons (show (spiderGraph arms).Adj (some ⟨i, ⟨0, hk⟩⟩) none from rfl) .nil
  | k + 1, hk => .cons (show (spiderGraph arms).Adj (some ⟨i, ⟨k + 1, hk⟩⟩)
      (some ⟨i, ⟨k, by omega⟩⟩) from ⟨rfl, Or.inr rfl⟩) (spiderToCenterWalk arms i k (by omega))

private lemma length_spiderToCenterWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i), (spiderToCenterWalk arms i k hk).length = k + 1
  | 0, _ => rfl
  | k + 1, hk => by simp [spiderToCenterWalk, length_spiderToCenterWalk arms i k (by omega)]

private lemma mem_support_spiderToCenterWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i) {x : Option (Σ j : ι, Fin (arms j))},
      x ∈ (spiderToCenterWalk arms i k hk).support →
        x = none ∨ ∃ (m : Fin (arms i)), x = some ⟨i, m⟩ ∧ m.val ≤ k
  | 0, hk, x, hx => by
    simp only [spiderToCenterWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    exact hx.elim (fun h ↦ Or.inr ⟨⟨0, hk⟩, h, le_rfl⟩) Or.inl
  | k + 1, hk, x, hx => by
    simp only [spiderToCenterWalk, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨⟨k + 1, hk⟩, rfl, le_rfl⟩
    · rcases mem_support_spiderToCenterWalk arms i k (by omega) hx with rfl | ⟨m, rfl, hm⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m, rfl, by omega⟩

private lemma isPath_spiderToCenterWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k : ℕ) (hk : k < arms i), (spiderToCenterWalk arms i k hk).IsPath
  | 0, _ => Walk.IsPath.cons Walk.IsPath.nil (by simp)
  | k + 1, hk => Walk.IsPath.cons (isPath_spiderToCenterWalk arms i k (by omega)) fun hmem ↦ by
    rcases mem_support_spiderToCenterWalk arms i k (by omega) hmem with h | ⟨m, h, hm⟩
    · exact Option.some_ne_none _ h
    · have : k + 1 = m.val :=
        congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (Option.some.inj h)).2 : ⟨k + 1, hk⟩ = m)
      omega

private def spiderArmSegWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i),
      (spiderGraph arms).Walk (some ⟨i, ⟨k, by omega⟩⟩) (some ⟨i, ⟨k + d, hkd⟩⟩)
  | _, 0, _ => .nil
  | k, d + 1, hkd => .cons (show (spiderGraph arms).Adj (some ⟨i, ⟨k, by omega⟩⟩)
      (some ⟨i, ⟨k + 1, by omega⟩⟩) from ⟨rfl, Or.inl rfl⟩)
      ((spiderArmSegWalk arms i (k + 1) d (by omega)).copy rfl (by congr 2; ext; dsimp; omega))

private lemma length_spiderArmSegWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i), (spiderArmSegWalk arms i k d hkd).length = d
  | _, 0, _ => rfl
  | k, d + 1, hkd => by
    simp [spiderArmSegWalk, length_spiderArmSegWalk arms i (k + 1) d (by omega)]

private lemma mem_support_spiderArmSegWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i) {x : Option (Σ j : ι, Fin (arms j))},
      x ∈ (spiderArmSegWalk arms i k d hkd).support →
        ∃ (m : Fin (arms i)), x = some ⟨i, m⟩ ∧ k ≤ m.val ∧ m.val ≤ k + d
  | k, 0, hkd, x, hx => by
    simp only [spiderArmSegWalk, Walk.support_nil, List.mem_singleton] at hx
    exact ⟨⟨k, by omega⟩, hx, le_rfl, by dsimp; omega⟩
  | k, d + 1, hkd, x, hx => by
    simp only [spiderArmSegWalk, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨⟨k, by omega⟩, rfl, le_rfl, by dsimp; omega⟩
    · rw [Walk.support_copy] at hx
      obtain ⟨m, rfl, h1, h2⟩ := mem_support_spiderArmSegWalk arms i (k + 1) d (by omega) hx
      exact ⟨m, rfl, by omega, by omega⟩

private lemma isPath_spiderArmSegWalk (arms : ι → ℕ) (i : ι) :
    ∀ (k d : ℕ) (hkd : k + d < arms i), (spiderArmSegWalk arms i k d hkd).IsPath
  | _, 0, _ => Walk.IsPath.nil
  | k, d + 1, hkd => by
    dsimp only [spiderArmSegWalk]; apply Walk.IsPath.cons
    · rw [Walk.isPath_def, Walk.support_copy]
      exact (isPath_spiderArmSegWalk arms i (k + 1) d (by omega)).support_nodup
    · intro hmem; rw [Walk.support_copy] at hmem
      obtain ⟨m, h, h1, _⟩ := mem_support_spiderArmSegWalk arms i (k + 1) d (by omega) hmem
      have : k = m.val :=
        congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (Option.some.inj h)).2 : ⟨k, by omega⟩ = m)
      omega

/-- In `spiderGraph arms`, the distance from an arm vertex `some ⟨i, k⟩` to the center `none`
is `k.val + 1`. -/
theorem dist_spiderGraph_some_none (arms : ι → ℕ) (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).dist (some ⟨i, k⟩) none = k.val + 1 := by
  simpa [length_spiderToCenterWalk] using (isTree_spiderGraph arms).dist_eq_length_of_isPath
    (isPath_spiderToCenterWalk arms i k.val k.isLt)

/-- In `spiderGraph arms`, the distance from the center `none` to `some ⟨i, k⟩` is `k.val + 1`. -/
theorem dist_spiderGraph_none_some (arms : ι → ℕ) (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).dist none (some ⟨i, k⟩) = k.val + 1 := by
  rw [dist_comm, dist_spiderGraph_some_none]

/-- In `spiderGraph arms`, the distance between two vertices `k ≤ l` on the same arm `i` is
`l.val - k.val`. -/
theorem dist_spiderGraph_some_same_of_le (arms : ι → ℕ) (i : ι) {k l : Fin (arms i)}
    (hkl : k ≤ l) : (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨i, l⟩) = l.val - k.val := by
  have hkd : k.val + (l.val - k.val) < arms i := by omega
  have heq_end : (some ⟨i, ⟨k.val + (l.val - k.val), hkd⟩⟩ : Option (Σ j : ι, Fin (arms j))) =
      some ⟨i, l⟩ := by congr 2; ext; dsimp; omega
  let p := (spiderArmSegWalk arms i k.val (l.val - k.val) hkd).copy rfl heq_end
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_copy]
    exact (isPath_spiderArmSegWalk arms i k.val (l.val - k.val) hkd).support_nodup
  simpa [p, length_spiderArmSegWalk] using (isTree_spiderGraph arms).dist_eq_length_of_isPath hp

/-- In `spiderGraph arms`, the distance between two vertices on the same arm `i` is
`((k.val : ℤ) - l.val).natAbs`. -/
theorem dist_spiderGraph_some_same (arms : ι → ℕ) (i : ι) (k l : Fin (arms i)) :
    (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨i, l⟩) = ((k.val : ℤ) - l.val).natAbs := by
  rcases le_total k l with hkl | hlk
  · rw [dist_spiderGraph_some_same_of_le arms i hkl]; omega
  · rw [dist_comm, dist_spiderGraph_some_same_of_le arms i hlk]; omega

/-- In `spiderGraph arms`, the distance between vertices on distinct arms `i ≠ j` is
`k.val + l.val + 2`. -/
theorem dist_spiderGraph_some_ne (arms : ι → ℕ) {i j : ι} (hij : i ≠ j)
    (k : Fin (arms i)) (l : Fin (arms j)) :
    (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨j, l⟩) = k.val + l.val + 2 := by
  let p₁ := spiderToCenterWalk arms i k.val k.isLt
  let p₂ := (spiderToCenterWalk arms j l.val l.isLt).reverse
  have hp₁ := isPath_spiderToCenterWalk arms i k.val k.isLt
  have hp₂ := (isPath_spiderToCenterWalk arms j l.val l.isLt).reverse
  have hpath : (p₁.append p₂).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr
      ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
    subst hxy; have hx₂' := List.mem_of_mem_tail hy₂
    rw [Walk.support_reverse, List.mem_reverse] at hx₂'
    rcases mem_support_spiderToCenterWalk arms j l.val l.isLt hx₂' with rfl | ⟨mj, rfl, _⟩
    · have hnd := hp₂.support_nodup
      cases hsupp : p₂.support with
      | nil => simp [hsupp] at hy₂
      | cons hd tl =>
        have hhd : hd = none := by
          have := Walk.head_support p₂; simp only [hsupp, List.head_cons] at this; exact this
        subst hhd; rw [hsupp, List.nodup_cons] at hnd; rw [hsupp, List.tail_cons] at hy₂
        exact hnd.1 hy₂
    · rcases mem_support_spiderToCenterWalk arms i k.val k.isLt hx₁ with h | ⟨mi, h, _⟩
      · exact Option.some_ne_none _ h
      · exact hij (congrArg Sigma.fst (Option.some.inj h)).symm
  have hd : (spiderGraph arms).dist (some ⟨i, k⟩) (some ⟨j, l⟩) = (p₁.append p₂).length :=
    (isTree_spiderGraph arms).dist_eq_length_of_isPath hpath
  rw [Walk.length_append, Walk.length_reverse] at hd; dsimp only [p₁, p₂] at hd
  rw [length_spiderToCenterWalk, length_spiderToCenterWalk] at hd; omega

/-- The number of edges of a finite spider graph `spiderGraph arms` equals `∑ i, arms i`. -/
theorem card_edgeFinset_spiderGraph [Fintype ι] [DecidableEq ι] (arms : ι → ℕ) :
    (spiderGraph arms).edgeFinset.card = ∑ i : ι, arms i := by
  have he := (isTree_spiderGraph arms).card_edgeFinset
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin] at he; omega

/-- The degree of the center `none` in `spiderGraph arms` is the number of positive arms. -/
theorem degree_spiderGraph_none_eq_card_filter [Fintype ι] [DecidableEq ι] (arms : ι → ℕ) :
    (spiderGraph arms).degree none = (Finset.univ.filter fun i : ι ↦ 0 < arms i).card := by
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_bij
    (fun (i : ι) (hi : i ∈ Finset.univ.filter fun j : ι ↦ 0 < arms j) ↦
      (some ⟨i, ⟨0, (Finset.mem_filter.mp hi).2⟩⟩ : Option (Σ j : ι, Fin (arms j))))
    ?_ ?_ ?_).symm
  · intro i hi; simp [mem_neighborFinset]
  · intro i₁ _ i₂ _ heq; exact congrArg Sigma.fst (Option.some.inj heq)
  · rintro (none | ⟨i, ⟨k, hk⟩⟩) hx
    · simp [mem_neighborFinset] at hx
    · simp only [mem_neighborFinset, spiderGraph_adj_none_some] at hx
      subst hx; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hk⟩, rfl⟩

/-- When all arms are positive, the center `none` of `spiderGraph arms` has degree
`Fintype.card ι`. -/
theorem degree_spiderGraph_none [Fintype ι] [DecidableEq ι] {arms : ι → ℕ}
    (hpos : ∀ i : ι, 0 < arms i) : (spiderGraph arms).degree none = Fintype.card ι := by
  rw [degree_spiderGraph_none_eq_card_filter]; simp [hpos]

/-- An arm vertex `some ⟨i, k⟩` of `spiderGraph arms` is a leaf iff it is the tip of its arm
(`k.val + 1 = arms i`). -/
theorem isLeaf_spiderGraph_some_iff (arms : ι → ℕ) (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).IsLeaf (some ⟨i, k⟩) ↔ k.val + 1 = arms i := by
  rcases k with ⟨k, hk⟩; dsimp only
  constructor
  · intro hl; by_contra hlt
    have hnxt : (spiderGraph arms).Adj (some ⟨i, ⟨k, hk⟩⟩)
        (some ⟨i, ⟨k + 1, by omega⟩⟩) := ⟨rfl, Or.inl rfl⟩
    cases k with
    | zero => exact Option.some_ne_none _ (hl.eq_of_adj hnxt rfl)
    | succ m =>
      have hprev : (spiderGraph arms).Adj (some ⟨i, ⟨m + 1, hk⟩⟩)
          (some ⟨i, ⟨m, by omega⟩⟩) := ⟨rfl, Or.inr rfl⟩
      have h2 : (⟨m, by omega⟩ : Fin (arms i)) = ⟨m + 2, by omega⟩ :=
        eq_of_heq (Sigma.ext_iff.mp (Option.some.inj (hl.eq_of_adj hprev hnxt))).2
      have : m = m + 2 := congrArg Fin.val h2; omega
  · intro htip
    cases k with
    | zero =>
      refine ⟨none, rfl, fun w hw ↦ ?_⟩
      rcases w with none | ⟨j, ⟨m, hm⟩⟩
      · rfl
      · simp only [spiderGraph_adj_some_some] at hw; rcases hw with ⟨rfl, _⟩; omega
    | succ m =>
      refine ⟨some ⟨i, ⟨m, by omega⟩⟩, ⟨rfl, Or.inr rfl⟩, fun w hw ↦ ?_⟩
      rcases w with none | ⟨j, ⟨r, hr⟩⟩
      · simp only [spiderGraph_adj_some_none] at hw; omega
      · simp only [spiderGraph_adj_some_some] at hw
        rcases hw with ⟨rfl, h | h⟩
        · omega
        · congr 2; ext; dsimp; omega

/-- An arm vertex `some ⟨i, k⟩` of `spiderGraph arms` is a non-leaf iff `k.val + 1 < arms i`. -/
theorem isNonLeaf_spiderGraph_some_iff (arms : ι → ℕ) (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).IsNonLeaf (some ⟨i, k⟩) ↔ k.val + 1 < arms i := by
  have : Nontrivial (Option (Σ j : ι, Fin (arms j))) := ⟨⟨none, some ⟨i, k⟩, by simp⟩⟩
  rw [isNonLeaf_iff_not_isLeaf (isTree_spiderGraph arms).connected,
    isLeaf_spiderGraph_some_iff]; omega

/-- No arm vertex `some p` of `spiderGraph arms` is a branch vertex. -/
theorem not_isBranchVertex_spiderGraph_some (arms : ι → ℕ) (p : Σ i : ι, Fin (arms i)) :
    ¬ (spiderGraph arms).IsBranchVertex (some p) := by
  rintro ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩
  rcases p with ⟨i, ⟨k, hk⟩⟩
  let a : Option (Σ j : ι, Fin (arms j)) :=
    if hk0 : k = 0 then none else some ⟨i, ⟨k - 1, by omega⟩⟩
  let b : Option (Σ j : ι, Fin (arms j)) :=
    some ⟨i, ⟨min (k + 1) (arms i - 1), by omega⟩⟩
  have hmem : ∀ {w}, (spiderGraph arms).Adj (some ⟨i, ⟨k, hk⟩⟩) w → w = a ∨ w = b := by
    intro w hw; rcases w with none | ⟨j, ⟨m, hm⟩⟩
    · change k = 0 at hw; exact Or.inl (by simp [a, hw])
    · simp only [spiderGraph_adj_some_some] at hw; rcases hw with ⟨rfl, h | h⟩
      · exact Or.inr (by simp only [b]; congr 2; ext; dsimp; omega)
      · exact Or.inl (by
          simp only [a, show k ≠ 0 by omega, ↓reduceDIte]; congr 2; ext; dsimp; omega)
  rcases hmem h1 with rfl | rfl <;> rcases hmem h2 with h2' | h2' <;>
    rcases hmem h3 with h3' | h3' <;> simp_all

/-- In a finite spider graph, an arm vertex `some ⟨i, k⟩` has degree `1` at the tip and `2`
otherwise. -/
theorem degree_spiderGraph_some [Fintype ι] [DecidableEq ι] (arms : ι → ℕ)
    (i : ι) (k : Fin (arms i)) :
    (spiderGraph arms).degree (some ⟨i, k⟩) = if k.val + 1 = arms i then 1 else 2 := by
  split_ifs with htip
  · exact isLeaf_iff_degree_eq_one.mp ((isLeaf_spiderGraph_some_iff arms i k).mpr htip)
  · have hge2 : 2 ≤ (spiderGraph arms).degree (some ⟨i, k⟩) :=
      isNonLeaf_iff_two_le_degree.mp ((isNonLeaf_spiderGraph_some_iff arms i k).mpr (by omega))
    have hlt3 : ¬ 3 ≤ (spiderGraph arms).degree (some ⟨i, k⟩) := fun h3 ↦
      not_isBranchVertex_spiderGraph_some arms ⟨i, k⟩ (isBranchVertex_iff_three_le_degree.mpr h3)
    omega

/-- Every spider graph `spiderGraph arms` is starlike (only the center `none` can be a branch
vertex). -/
theorem isStarlike_spiderGraph (arms : ι → ℕ) : (spiderGraph arms).IsStarlike := by
  refine ⟨isTree_spiderGraph arms, fun x hx y hy ↦ ?_⟩
  rcases x with none | p
  · rcases y with none | q
    · rfl
    · exact (not_isBranchVertex_spiderGraph_some arms q hy).elim
  · exact (not_isBranchVertex_spiderGraph_some arms p hx).elim

/-- A finite spider graph `spiderGraph arms` is a caterpillar iff at most two arms have length
at least `2`. -/
theorem isCaterpillar_spiderGraph_iff [Fintype ι] (arms : ι → ℕ) :
    (spiderGraph arms).IsCaterpillar ↔ (Finset.univ.filter fun i : ι ↦ 2 ≤ arms i).card ≤ 2 := by
  classical
  rw [isCaterpillar_iff, isCaterpillarForest_iff]
  have htree := isTree_spiderGraph arms; simp only [htree, htree.isAcyclic, true_and]
  constructor
  · intro hcat; by_contra hgt; push Not at hgt
    obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hgt
    have hl₁ : 2 ≤ arms i₁ := (Finset.mem_filter.mp hi₁).2
    have hl₂ : 2 ≤ arms i₂ := (Finset.mem_filter.mp hi₂).2
    have hl₃ : 2 ≤ arms i₃ := (Finset.mem_filter.mp hi₃).2
    have hdisj := hcat none (some ⟨i₁, ⟨0, by omega⟩⟩) (some ⟨i₂, ⟨0, by omega⟩⟩)
      (some ⟨i₃, ⟨0, by omega⟩⟩) rfl rfl rfl
      ((isNonLeaf_spiderGraph_some_iff arms i₁ ⟨0, by omega⟩).mpr (by dsimp; omega))
      ((isNonLeaf_spiderGraph_some_iff arms i₂ ⟨0, by omega⟩).mpr (by dsimp; omega))
      ((isNonLeaf_spiderGraph_some_iff arms i₃ ⟨0, by omega⟩).mpr (by dsimp; omega))
    rcases hdisj with h | h | h
    · exact h12 (congrArg Sigma.fst (Option.some.inj h))
    · exact h13 (congrArg Sigma.fst (Option.some.inj h))
    · exact h23 (congrArg Sigma.fst (Option.some.inj h))
  · intro hcard v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3
    by_contra hne; push Not at hne; obtain ⟨h12, h13, h23⟩ := hne
    rcases v with none | p
    · rcases u₁ with none | ⟨i₁, k₁⟩; · exact h1.elim
      rcases u₂ with none | ⟨i₂, k₂⟩; · exact h2.elim
      rcases u₃ with none | ⟨i₃, k₃⟩; · exact h3.elim
      have hk₁ : k₁.val = 0 := h1; have hk₂ : k₂.val = 0 := h2; have hk₃ : k₃.val = 0 := h3
      have hlen : ∀ {i : ι} {k : Fin (arms i)}, k.val = 0 →
          (spiderGraph arms).IsNonLeaf (some ⟨i, k⟩) →
          i ∈ Finset.univ.filter fun j : ι ↦ 2 ≤ arms j := fun hk hn ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := (isNonLeaf_spiderGraph_some_iff arms _ _).mp hn; omega⟩
      have hne_i : ∀ {a b : ι} {ka : Fin (arms a)} {kb : Fin (arms b)}, ka.val = 0 → kb.val = 0 →
          (some ⟨a, ka⟩ : Option (Σ j : ι, Fin (arms j))) ≠ some ⟨b, kb⟩ → a ≠ b :=
        fun hka hkb hne heq ↦ hne (by subst heq; congr 2; exact Fin.ext (hka.trans hkb.symm))
      have hgt : 2 < (Finset.univ.filter fun i : ι ↦ 2 ≤ arms i).card :=
        Finset.two_lt_card_iff.mpr ⟨i₁, i₂, i₃, hlen hk₁ hn1, hlen hk₂ hn2, hlen hk₃ hn3,
          hne_i hk₁ hk₂ h12, hne_i hk₁ hk₃ h13, hne_i hk₂ hk₃ h23⟩
      omega
    · exact not_isBranchVertex_spiderGraph_some arms p ⟨u₁, u₂, u₃, h1, h2, h3, h12, h13, h23⟩

/-- A finite spider graph fails to be a caterpillar iff at least three arms have length at
least `2`. -/
theorem not_isCaterpillar_spiderGraph_iff [Fintype ι] (arms : ι → ℕ) :
    ¬ (spiderGraph arms).IsCaterpillar ↔
      3 ≤ (Finset.univ.filter fun i : ι ↦ 2 ≤ arms i).card := by
  rw [isCaterpillar_spiderGraph_iff]; omega

/-- Reindexing the arms of a spider graph along an equivalence `e : ι ≃ κ` yields an isomorphic
spider graph. -/
def spiderGraphIsoOfEquiv (e : ι ≃ κ) (arms : κ → ℕ) :
    spiderGraph (arms ∘ e) ≃g spiderGraph arms where
  toEquiv := Equiv.optionCongr (Equiv.sigmaCongr e fun _ ↦ Equiv.refl _)
  map_rel_iff' {x y} := by
    rcases x with none | ⟨i₁, k₁⟩ <;> rcases y with none | ⟨i₂, k₂⟩
    · simp
    · exact Iff.rfl
    · exact Iff.rfl
    · change e i₁ = e i₂ ∧ (k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val) ↔ _
      simp [e.injective.eq_iff]

@[simp] lemma spiderGraphIsoOfEquiv_apply_none (e : ι ≃ κ) (arms : κ → ℕ) :
    spiderGraphIsoOfEquiv e arms none = none := rfl

@[simp] lemma spiderGraphIsoOfEquiv_apply_some (e : ι ≃ κ) (arms : κ → ℕ)
    (i : ι) (k : Fin (arms (e i))) :
    spiderGraphIsoOfEquiv e arms (some ⟨i, k⟩) = some ⟨e i, k⟩ := rfl

@[simp] lemma spiderGraphIsoOfEquiv_symm_apply_none (e : ι ≃ κ) (arms : κ → ℕ) :
    (spiderGraphIsoOfEquiv e arms).symm none = none := rfl

end SpiderGraphAPI

/-! ### 3. Classification of Finite Starlike Trees as Spider Graphs -/

section StarlikeClassification

variable {V : Type*}

private lemma degree_pathGraph_ge_two_of_interior {n : ℕ} (k : Fin n)
    (h0 : 0 < k.val) (hn : k.val + 1 < n) : 2 ≤ (pathGraph n).degree k := by
  rw [← isNonLeaf_iff_two_le_degree, isNonLeaf_iff]
  refine ⟨⟨k.val - 1, by omega⟩, ?_, ⟨k.val + 1, by omega⟩, ?_, ?_⟩
  · rw [mem_neighborSet, pathGraph_adj]; dsimp; omega
  · rw [mem_neighborSet, pathGraph_adj]; dsimp; omega
  · intro heq; have := congrArg Fin.val heq; dsimp at this; omega

/-- Handshaking identity on any finite tree on a nontrivial vertex type: the number of leaves
equals `2` plus the sum of `deg(v) - 2` over all branch vertices `v`. -/
theorem IsTree.sum_degree_sub_two_eq_card_leafFinset [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) :
    (∑ v ∈ G.branchVertexFinset, (G.degree v - 2)) + 2 = G.leafFinset.card := by
  classical
  have hdeg_pos : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    obtain ⟨u, huv⟩ := exists_ne v
    obtain ⟨p⟩ := hT.connected.preconnected v u
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hvw _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩
  have hpt : ∀ v : V,
      G.degree v + (if v ∈ G.leafFinset then 1 else 0) =
        2 + (if v ∈ G.branchVertexFinset then G.degree v - 2 else 0) := fun v ↦ by
    by_cases hl : v ∈ G.leafFinset
    · have hnb : v ∉ G.branchVertexFinset :=
        Finset.disjoint_left.mp (disjoint_leafFinset_branchVertexFinset G) hl
      simp [hl, hnb, isLeaf_iff_degree_eq_one.mp (mem_leafFinset.mp hl)]
    · by_cases hb : v ∈ G.branchVertexFinset
      · have h3 : 3 ≤ G.degree v :=
          isBranchVertex_iff_three_le_degree.mp (mem_branchVertexFinset.mp hb)
        simp only [hl, hb, ↓reduceIte]; omega
      · have hd1 : G.degree v ≠ 1 := fun h ↦
          hl (mem_leafFinset.mpr (isLeaf_iff_degree_eq_one.mpr h))
        have hd3 : ¬ 3 ≤ G.degree v := fun h ↦
          hb (mem_branchVertexFinset.mpr (isBranchVertex_iff_three_le_degree.mpr h))
        have := hdeg_pos v; simp only [hl, hb, ↓reduceIte]; omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ ↦ hpt v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id,
    show (Finset.univ.filter fun v ↦ v ∈ G.leafFinset) = G.leafFinset by ext; simp,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    Finset.sum_ite_mem, Finset.univ_inter] at hsum
  have hdeg : (∑ v : V, G.degree v) + 2 = 2 * Fintype.card V := by
    rw [G.sum_degrees_eq_twice_card_edges]; have he := hT.card_edgeFinset; omega
  omega

/-- Every finite tree `G` with maximum degree at most `2` and a distinguished endpoint `u` of
degree at most `1` is isomorphic to `pathGraph (Fintype.card V)` sending `u` to vertex `0`. -/
theorem IsTree.exists_iso_pathGraph_start_zero [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]
    (hT : G.IsTree) (hdeg : ∀ v : V, G.degree v ≤ 2) {u : V} (hu : G.degree u ≤ 1) :
    ∃ φ : G ≃g pathGraph (Fintype.card V), (φ u).val = 0 := by
  obtain ⟨φ₀⟩ := hT.nonempty_iso_pathGraph_of_degree_le_two hdeg
  have hdeg_img : (pathGraph (Fintype.card V)).degree (φ₀ u) ≤ 1 := by
    simpa [φ₀.degree_eq u] using hu
  have hlt : (φ₀ u).val < Fintype.card V := (φ₀ u).isLt
  by_cases h0 : (φ₀ u).val = 0
  · exact ⟨φ₀, h0⟩
  · have hlast : (φ₀ u).val + 1 = Fintype.card V := by
      by_contra hne
      have hge2 := degree_pathGraph_ge_two_of_interior (φ₀ u) (by omega) (by omega); omega
    refine ⟨φ₀.trans (TauCeti.pathGraphRevIso (Fintype.card V)), ?_⟩
    change ((TauCeti.pathGraphRevIso (Fintype.card V)) (φ₀ u)).val = 0
    rw [TauCeti.pathGraphRevIso_apply, Fin.val_rev]; omega

/-- Any finite tree `G` with a distinguished vertex `c` such that no other vertex is a branch
vertex is isomorphic to `spiderGraph arms` for positive arm lengths
`arms : Fin (Nat.card ↥(G.neighborSet c)) → ℕ`, via an isomorphism sending `c` to `none`. -/
theorem IsTree.exists_iso_spiderGraph_of_forall_ne_not_isBranchVertex [Finite V]
    {G : SimpleGraph V} (hT : G.IsTree) (c : V) (hc : ∀ v : V, v ≠ c → ¬ G.IsBranchVertex v) :
    ∃ (arms : Fin (Nat.card ↥(G.neighborSet c)) → ℕ),
      (∀ i, 0 < arms i) ∧ ∃ e : G ≃g spiderGraph arms, e c = none := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let H : SimpleGraph ↥({c}ᶜ : Set V) := G.induce ({c}ᶜ : Set V)
  let r : ℕ := Nat.card ↥(G.neighborSet c)
  let eFin : Fin r ≃ ↥(G.neighborSet c) :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm : Fintype.card _ = r)).symm
  let eComp := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c
  let comp : Fin r ≃ H.ConnectedComponent := eFin.trans eComp
  let toCompl : ↥(G.neighborSet c) → ↥({c}ᶜ : Set V) := fun u ↦
    ⟨u.val, Set.mem_compl_singleton_iff.mpr (G.ne_of_adj u.property).symm⟩
  let arms : Fin r → ℕ := fun i ↦ Fintype.card ↥(comp i)
  have hH_acyc : H.IsAcyclic := hT.isAcyclic.induce ({c}ᶜ : Set V)
  have hdegH : ∀ v : ↥({c}ᶜ : Set V), H.degree v ≤ 2 := fun v ↦ by
    have hG2 : G.degree v.val ≤ 2 := by
      have hnb := hc v.val (Set.mem_compl_singleton_iff.mp v.property)
      rw [isBranchVertex_iff_three_le_degree] at hnb; omega
    exact le_trans (((Embedding.induce ({c}ᶜ : Set V)).toCopy).degree_le v) hG2
  have hmem_u : ∀ i : Fin r, toCompl (eFin i) ∈ ConnectedComponent.supp (comp i) := fun i ↦
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT c (eFin i)).symm
  have hpos : ∀ i : Fin r, 0 < arms i := fun i ↦
    Fintype.card_pos_iff.mpr ⟨⟨toCompl (eFin i), hmem_u i⟩⟩
  have hex_iso : ∀ i : Fin r,
      ∃ φ : (comp i).toSimpleGraph ≃g pathGraph (arms i),
        (φ ⟨toCompl (eFin i), hmem_u i⟩).val = 0 := fun i ↦ by
    let u := eFin i; let u' := toCompl u
    have hdegC : ∀ v : ↥(comp i), (comp i).toSimpleGraph.degree v ≤ 2 := fun v ↦
      le_trans (((comp i).toSimpleGraph_hom.toCopy Subtype.val_injective).degree_le v) (hdegH v.val)
    have hdeg_u_le1 : (comp i).toSimpleGraph.degree ⟨u', hmem_u i⟩ ≤ 1 := by
      have hnb := hc u.val (G.ne_of_adj u.property).symm
      rw [isBranchVertex_iff_three_le_degree] at hnb
      have hle_H : (comp i).toSimpleGraph.degree ⟨u', hmem_u i⟩ ≤ H.degree u' :=
        ((comp i).toSimpleGraph_hom.toCopy Subtype.val_injective).degree_le ⟨u', hmem_u i⟩
      have hH_lt : H.degree u' + 1 ≤ G.degree u.val := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have himg : (H.neighborFinset u').image Subtype.val ⊆ (G.neighborFinset u.val).erase c := by
          intro x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_erase.mpr ⟨Set.mem_compl_singleton_iff.mp y.property,
            (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hy)⟩
        have hc_mem : c ∈ G.neighborFinset u.val := (G.mem_neighborFinset _ _).mpr u.property.symm
        have hcard1 := Finset.card_le_card himg
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          Finset.card_erase_of_mem hc_mem] at hcard1
        have hpos_deg : 1 ≤ (G.neighborFinset u.val).card := Finset.card_pos.mpr ⟨c, hc_mem⟩; omega
      omega
    exact (hH_acyc.isTree_connectedComponent (comp i)).exists_iso_pathGraph_start_zero
      hdegC hdeg_u_le1
  choose φ hφ0 using hex_iso
  let toF : V → Option (Σ i : Fin r, Fin (arms i)) := fun v ↦
    if hv : v = c then none
    else
      let v' : ↥({c}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hv⟩
      let i : Fin r := comp.symm (H.connectedComponentMk v')
      some ⟨i, φ i ⟨v', by change H.connectedComponentMk v' = comp i; simp [i]⟩⟩
  let invF : Option (Σ i : Fin r, Fin (arms i)) →
      V | none => c | some ⟨i, k⟩ => ((φ i).symm k).val.val
  have hinv_ne : ∀ (i : Fin r) (k : Fin (arms i)), invF (some ⟨i, k⟩) ≠ c := fun i k ↦
    Set.mem_compl_singleton_iff.mp ((φ i).symm k).val.property
  have hinv_comp : ∀ (i : Fin r) (k : Fin (arms i)),
      H.connectedComponentMk ((φ i).symm k).val = comp i := fun i k ↦ ((φ i).symm k).property
  have h_c_adj : ∀ (y : V) (hy : y ≠ c),
      (spiderGraph arms).Adj none (toF y) ↔ G.Adj c y := fun y hy ↦ by
    let y' : ↥({c}ᶜ : Set V) := ⟨y, Set.mem_compl_singleton_iff.mpr hy⟩
    let j : Fin r := comp.symm (H.connectedComponentMk y')
    have hy_mem : y' ∈ ConnectedComponent.supp (comp j) := by
      change H.connectedComponentMk y' = comp j; simp [j]
    simp only [toF, hy, ↓reduceDIte, spiderGraph_adj_none_some]
    constructor
    · intro h0
      have hval : φ j ⟨y', hy_mem⟩ = φ j ⟨toCompl (eFin j), hmem_u j⟩ :=
        Fin.ext (h0.trans (hφ0 j).symm)
      have hy_eq : y = (eFin j).val :=
        congrArg (fun z : ↥(comp j) ↦ z.val.val) ((φ j).injective hval)
      rw [hy_eq]; exact (eFin j).property
    · intro hcy
      let u : ↥(G.neighborSet c) := ⟨y, hcy⟩
      have hj : j = eFin.symm u := comp.injective <| by
        simp only [j, Equiv.apply_symm_apply, comp, Equiv.trans_apply]
        exact (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT c u).symm
      have hy_eq : (⟨y', hy_mem⟩ : ↥(comp j)) = ⟨toCompl (eFin j), hmem_u j⟩ := by
        apply Subtype.ext; apply Subtype.ext; simp [y', toCompl, hj, u]
      rw [hy_eq]; exact hφ0 j
  refine ⟨arms, hpos, ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun v ↦ by by_cases hv : v = c <;> simp [toF, invF, hv]
    right_inv := fun x ↦ by
      rcases x with none | ⟨i, k⟩
      · change toF c = none; simp [toF]
      · simp only [toF, hinv_ne i k, ↓reduceDIte]
        have hi : comp.symm (H.connectedComponentMk ⟨invF (some ⟨i, k⟩),
            Set.mem_compl_singleton_iff.mpr (hinv_ne i k)⟩) = i := by
          have : (⟨invF (some ⟨i, k⟩), Set.mem_compl_singleton_iff.mpr (hinv_ne i k)⟩ :
              ↥({c}ᶜ : Set V)) = ((φ i).symm k).val := Subtype.ext rfl
          rw [this, hinv_comp i k, Equiv.symm_apply_apply]
        congr 1; refine Sigma.ext hi ?_
        have hsub : ∀ (j : Fin r) (hj : j = i) (hmem :
            (⟨invF (some ⟨i, k⟩), Set.mem_compl_singleton_iff.mpr (hinv_ne i k)⟩ :
              ↥({c}ᶜ : Set V)) ∈ (comp j).supp),
            HEq (φ j ⟨⟨invF (some ⟨i, k⟩), Set.mem_compl_singleton_iff.mpr (hinv_ne i k)⟩, hmem⟩)
              k := fun j hj hmem ↦ by
          cases hj
          have heq : (⟨⟨invF (some ⟨i, k⟩), Set.mem_compl_singleton_iff.mpr (hinv_ne i k)⟩,
              hmem⟩ : ↥(comp i)) = (φ i).symm k := Subtype.ext (Subtype.ext rfl)
          rw [heq]; exact heq_of_eq ((φ i).apply_symm_apply k)
        exact hsub _ hi _
    map_rel_iff' := fun {x y} ↦ by
      change (spiderGraph arms).Adj (toF x) (toF y) ↔ G.Adj x y
      by_cases hx : x = c <;> by_cases hy : y = c
      · rw [hx, hy]; simp [toF]
      · rw [hx, show toF c = none by simp [toF]]; exact h_c_adj y hy
      · rw [hy, show toF c = none by simp [toF], adj_comm, adj_comm (G := G)]; exact h_c_adj x hx
      · simp only [toF, hx, hy, ↓reduceDIte, spiderGraph_adj_some_some]
        have h_non_c : ∀ {x' y' : ↥({c}ᶜ : Set V)} {i j : Fin r}
            (hx' : x' ∈ (comp i).supp) (hy' : y' ∈ (comp j).supp),
            (i = j ∧ ((φ i ⟨x', hx'⟩).val + 1 = (φ j ⟨y', hy'⟩).val ∨
              (φ j ⟨y', hy'⟩).val + 1 = (φ i ⟨x', hx'⟩).val)) ↔ G.Adj x'.val y'.val :=
          fun hx' hy' ↦ ⟨fun ⟨hij, hadj⟩ ↦ by
              subst hij; exact (φ _).map_adj_iff.mp (pathGraph_adj.mpr hadj),
            fun hxy ↦ by
              have hij : _ = _ := comp.injective ((show H.connectedComponentMk _ = comp _ from
                hx').symm.trans ((ConnectedComponent.sound (show H.Adj _ _ from
                hxy).reachable).trans (show H.connectedComponentMk _ = comp _ from hy')))
              subst hij
              exact ⟨rfl, pathGraph_adj.mp ((φ _).map_adj_iff.mpr (show
                (comp _).toSimpleGraph.Adj ⟨_, hx'⟩ ⟨_, hy'⟩ from hxy))⟩⟩
        exact h_non_c _ _
  }, by change toF c = none; simp [toF]⟩⟩

/-- **Classification of finite starlike trees**: every finite starlike tree is isomorphic to
`spiderGraph arms` for some `r : ℕ` and positive arm lengths `arms : Fin r → ℕ`. -/
theorem IsStarlike.exists_iso_spiderGraph [Finite V] {G : SimpleGraph V} (hG : G.IsStarlike) :
    ∃ (r : ℕ) (arms : Fin r → ℕ), (∀ i, 0 < arms i) ∧ Nonempty (G ≃g spiderGraph arms) := by
  have hc_ex : ∃ c : V, ∀ v : V, v ≠ c → ¬ G.IsBranchVertex v := by
    by_cases hne : G.branchVertexSet.Nonempty
    · obtain ⟨c, hc⟩ := hne; exact ⟨c, fun v hv hbv ↦ hv (hG.subsingleton_branchVertexSet hbv hc)⟩
    · obtain ⟨c⟩ := hG.isTree.connected.nonempty; exact ⟨c, fun v _ hbv ↦ hne ⟨v, hbv⟩⟩
  obtain ⟨c, hc⟩ := hc_ex
  obtain ⟨arms, hpos, e, _⟩ := hG.isTree.exists_iso_spiderGraph_of_forall_ne_not_isBranchVertex c hc
  exact ⟨Nat.card ↥(G.neighborSet c), arms, hpos, ⟨e⟩⟩

end StarlikeClassification

/-! ### 4. Vertex-Deletion Component Decomposition of Finite Trees -/

section TreeComponentDecomposition

variable {V : Type*} {G : SimpleGraph V}

/-- A tree fails to be a caterpillar iff some vertex has three pairwise distinct non-leaf
neighbors. -/
theorem IsTree.not_isCaterpillar_iff_exists_three_nonLeaf_neighbors (hT : G.IsTree) :
    ¬ G.IsCaterpillar ↔
      ∃ c u₁ u₂ u₃ : V, G.Adj c u₁ ∧ G.Adj c u₂ ∧ G.Adj c u₃ ∧
        G.IsNonLeaf u₁ ∧ G.IsNonLeaf u₂ ∧ G.IsNonLeaf u₃ ∧
        u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
  rw [isCaterpillar_iff, isCaterpillarForest_iff]
  simp only [hT, hT.isAcyclic, true_and, isNonLeaf_iff]; push Not
  exact ⟨fun ⟨c, u₁, u₂, u₃, h1, h2, h3, hn1, hn2, hn3, h12, h13, h23⟩ ↦
      ⟨c, u₁, u₂, u₃, h1, h2, h3, hn1, hn2, hn3, h12, h13, h23⟩,
    fun ⟨c, u₁, u₂, u₃, h1, h2, h3, hn1, hn2, hn3, h12, h13, h23⟩ ↦
      ⟨c, u₁, u₂, u₃, h1, h2, h3, hn1, hn2, hn3, h12, h13, h23⟩⟩

/-- Every connected component of `G.induce ({c}ᶜ)` in a tree `G` is itself a tree. -/
theorem IsTree.isTree_connectedComponent_induce_compl_singleton (hT : G.IsTree) (c : V)
    (C : (G.induce ({c}ᶜ : Set V)).ConnectedComponent) : C.toSimpleGraph.IsTree :=
  (hT.isAcyclic.induce ({c}ᶜ : Set V)).isTree_connectedComponent C

/-- For any vertex `c` of a finite tree `G`, the sizes of the connected components of
`G.induce ({c}ᶜ)` (indexed by the neighbors of `c`) plus `1` equal `Fintype.card V`. -/
theorem IsTree.sum_card_connectedComponent_compl_singleton_add_one [Fintype V]
    (hT : G.IsTree) (c : V) [Fintype ↥(G.neighborSet c)] :
    (∑ u : ↥(G.neighborSet c),
      Nat.card ↥(ConnectedComponent.supp
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c u))) + 1 =
      Fintype.card V := by
  classical
  let H := G.induce ({c}ᶜ : Set V)
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c
  have : Fintype H.ConnectedComponent := Fintype.ofEquiv _ e
  have hsum : ∑ u : ↥(G.neighborSet c), Nat.card ↥(ConnectedComponent.supp (e u)) =
      ∑ C : H.ConnectedComponent, Fintype.card ↥(ConnectedComponent.supp C) :=
    Fintype.sum_equiv e _ (fun C ↦ Fintype.card ↥(ConnectedComponent.supp C))
      fun _ ↦ Nat.card_eq_fintype_card
  rw [hsum, ← Fintype.card_sigma]
  let equivSigma : (Σ C : H.ConnectedComponent, ↥(ConnectedComponent.supp C)) ≃ ↥({c}ᶜ : Set V) :=
    { toFun := fun p ↦ p.2.val, invFun := fun v ↦ ⟨H.connectedComponentMk v, v, rfl⟩
      left_inv := fun ⟨C, v, hv⟩ ↦ by have hC : H.connectedComponentMk v = C := hv; subst hC; rfl
      right_inv := fun _ ↦ rfl }
  have hcompl : Fintype.card ↥({c}ᶜ : Set V) = Fintype.card {x : V // x ≠ c} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff)
  have huniq : Fintype.card {x : V // x = c} = 1 := Fintype.card_unique
  rw [Fintype.card_congr equivSigma, hcompl, Fintype.card_subtype_compl, huniq]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩; omega

/-- For any vertex `c` of a finite tree `G`, the sizes of the connected components of
`G.induce ({c}ᶜ)` indexed by `G.neighborSet c` sum to `Fintype.card V - 1`. -/
theorem IsTree.sum_card_connectedComponent_compl_singleton [Fintype V]
    (hT : G.IsTree) (c : V) [Fintype ↥(G.neighborSet c)] :
    ∑ u : ↥(G.neighborSet c),
      Nat.card ↥(ConnectedComponent.supp
        (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c u)) = Fintype.card V - 1 := by
  have h := hT.sum_card_connectedComponent_compl_singleton_add_one c; omega

/-- In a finite tree `G`, the component of `G.induce ({c}ᶜ)` corresponding to a neighbor `u` of `c`
has at least `2` vertices iff `u` is a non-leaf vertex of `G`. -/
theorem IsTree.two_le_card_connectedComponent_compl_singleton_iff [Finite V] (hT : G.IsTree)
    (c : V) (u : ↥(G.neighborSet c)) :
    2 ≤ Nat.card ↥(ConnectedComponent.supp
      (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c u)) ↔ G.IsNonLeaf u.val := by
  let H := G.induce ({c}ᶜ : Set V)
  let C := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c u
  let u' : ↥({c}ᶜ : Set V) := ⟨u.val, Set.mem_compl_singleton_iff.mpr (G.ne_of_adj u.property).symm⟩
  have hu' : u' ∈ ConnectedComponent.supp C :=
    (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply hT c u).symm
  rw [show (2 ≤ Nat.card ↥(ConnectedComponent.supp C)) ↔
      1 < Nat.card ↥(ConnectedComponent.supp C) by omega, Finite.one_lt_card_iff_nontrivial]
  constructor
  · intro hnt
    obtain ⟨⟨w', hw'⟩, hne⟩ := exists_ne (⟨u', hu'⟩ : ↥(ConnectedComponent.supp C))
    have hne' : w' ≠ u' := fun h ↦ hne (Subtype.ext h)
    obtain ⟨p⟩ : H.Reachable u' w' := ConnectedComponent.exact (hu'.trans hw'.symm)
    cases p with
    | nil => exact absurd rfl hne'
    | @cons _ v' _ huv _ =>
      exact ⟨c, u.property.symm, v'.val, huv, (Set.mem_compl_singleton_iff.mp v'.property).symm⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    obtain ⟨v, huv, hvc⟩ : ∃ v : V, G.Adj u.val v ∧ v ≠ c := by
      by_cases hac : a = c
      · exact ⟨b, hb, fun hbc ↦ hab (hac.trans hbc.symm)⟩
      · exact ⟨a, ha, hac⟩
    let v' : ↥({c}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hvc⟩
    have hv' : v' ∈ ConnectedComponent.supp C :=
      (ConnectedComponent.sound (Adj.reachable (show H.Adj u' v' from huv)).symm).trans hu'
    exact ⟨⟨⟨u', hu'⟩, ⟨v', hv'⟩, fun heq ↦ G.ne_of_adj huv
      (congrArg (fun z : ↥(ConnectedComponent.supp C) ↦ z.val.val) heq)⟩⟩

/-- Every finite non-caterpillar tree has a vertex `c` whose deletion leaves at least `3`
connected components of cardinality at least `2`. -/
theorem IsTree.exists_vertex_three_ge_two_components_of_not_isCaterpillar [Finite V]
    (hT : G.IsTree) (hnc : ¬ G.IsCaterpillar) :
    ∃ c : V, 3 ≤ {C : (G.induce ({c}ᶜ : Set V)).ConnectedComponent |
      2 ≤ Nat.card ↥(ConnectedComponent.supp C)}.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨c, u₁, u₂, u₃, h1, h2, h3, hn1, hn2, hn3, h12, h13, h23⟩ :=
    hT.not_isCaterpillar_iff_exists_three_nonLeaf_neighbors.mp hnc
  refine ⟨c, ?_⟩
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c
  have : Fintype (G.induce ({c}ᶜ : Set V)).ConnectedComponent := Fintype.ofEquiv _ e
  rw [Set.ncard_eq_toFinset_card']
  have hmem : ∀ {u : V} (hu : G.Adj c u), G.IsNonLeaf u →
      e ⟨u, hu⟩ ∈ {C : (G.induce ({c}ᶜ : Set V)).ConnectedComponent |
        2 ≤ Nat.card ↥(ConnectedComponent.supp C)}.toFinset := fun {u} hu hnu ↦
    Set.mem_toFinset.mpr ((hT.two_le_card_connectedComponent_compl_singleton_iff c ⟨u, hu⟩).mpr hnu)
  have hgt : 2 < ({C : (G.induce ({c}ᶜ : Set V)).ConnectedComponent |
      2 ≤ Nat.card ↥(ConnectedComponent.supp C)}.toFinset).card :=
    Finset.two_lt_card_iff.mpr ⟨e ⟨u₁, h1⟩, e ⟨u₂, h2⟩, e ⟨u₃, h3⟩,
      hmem h1 hn1, hmem h2 hn2, hmem h3 hn3,
      e.injective.ne (fun h ↦ h12 (congrArg Subtype.val h)),
      e.injective.ne (fun h ↦ h13 (congrArg Subtype.val h)),
      e.injective.ne (fun h ↦ h23 (congrArg Subtype.val h))⟩
  omega

/-- Every finite non-caterpillar tree has at least `7` vertices. -/
theorem IsTree.seven_le_card_of_not_isCaterpillar [Fintype V]
    (hT : G.IsTree) (hnc : ¬ G.IsCaterpillar) : 7 ≤ Fintype.card V := by
  classical
  obtain ⟨c, h3⟩ := hT.exists_vertex_three_ge_two_components_of_not_isCaterpillar hnc
  let H := G.induce ({c}ᶜ : Set V)
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT c
  have : Fintype H.ConnectedComponent := Fintype.ofEquiv _ e
  let S : Finset H.ConnectedComponent :=
    {C : H.ConnectedComponent | 2 ≤ Nat.card ↥(ConnectedComponent.supp C)}.toFinset
  have h3' : 3 ≤ S.card := by simpa [S, Set.ncard_eq_toFinset_card'] using h3
  have hsum_eq : ∑ C : H.ConnectedComponent, Nat.card ↥(ConnectedComponent.supp C) =
      Fintype.card V - 1 := by
    rw [← Fintype.sum_equiv e (fun u ↦ Nat.card ↥(ConnectedComponent.supp (e u)))
      (fun C ↦ Nat.card ↥(ConnectedComponent.supp C)) (fun _ ↦ rfl)]
    exact hT.sum_card_connectedComponent_compl_singleton c
  have hle : ∑ _C ∈ S, 2 ≤ ∑ C : H.ConnectedComponent, Nat.card ↥(ConnectedComponent.supp C) :=
    (Finset.sum_le_sum fun C hC ↦ Set.mem_toFinset.mp hC).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
  simp only [Finset.sum_const, smul_eq_mul] at hle; omega

end TreeComponentDecomposition

end SimpleGraph
