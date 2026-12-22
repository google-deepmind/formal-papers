module

public import PaperLib.Combinatorics.Domination.Basic

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Exterior Neighborhoods, Family Ordering, Subgraph Covers, and Path/Cycle Covers

This module provides canonical foundations on `SimpleGraph` for exterior open
neighborhoods of vertex sets, induced-subgraph family ordering and freeness, general
$\mathcal{A}$-covers and $\mathcal{A}$-partitions, and the specialized path and generalized
(degenerate) cycle cover/partition invariants $\mathrm{pc}(G)$, $\mathrm{pp}(G)$,
$\mathrm{cc}(G)$, and $\mathrm{cp}(G)$.

## Main definitions

- `PaperLib.SimpleGraph.extNeighborSet`: exterior open neighborhood $N_G(X)$ of a vertex set `X`.
- `PaperLib.SimpleGraph.IsFamilyInducedSubgraphFree`, `PaperLib.SimpleGraph.FamilyIndLe`:
  $\mathcal{H}$-freeness and the induced-subgraph preorder on graph families.
- `PaperLib.SimpleGraph.IsSubgraphCover`, `PaperLib.SimpleGraph.IsSubgraphPartition`,
  `PaperLib.SimpleGraph.subgraphCoverNum`, `PaperLib.SimpleGraph.subgraphPartitionNum`,
  `PaperLib.SimpleGraph.subgraphMapIsoOfInjective`: general $\mathcal{A}$-covers,
  $\mathcal{A}$-partitions, and their minimum-cardinality invariants.
- `PaperLib.SimpleGraph.IsPathSubgraph`, `PaperLib.SimpleGraph.IsDegenerateCycleSubgraph`,
  `PaperLib.SimpleGraph.IsPathCover`, `PaperLib.SimpleGraph.IsPathSubgraphPartition`,
  `PaperLib.SimpleGraph.pathCoverNum`, `PaperLib.SimpleGraph.pathPartitionNum`,
  `PaperLib.SimpleGraph.IsCycleCover`, `PaperLib.SimpleGraph.IsCyclePartition`,
  `PaperLib.SimpleGraph.cycleCoverNum`, `PaperLib.SimpleGraph.cyclePartitionNum`:
  path and degenerate-cycle subgraphs, covers, partitions, and invariants.

## Main results

- `PaperLib.SimpleGraph.Iso.image_extNeighborSet`,
  `PaperLib.SimpleGraph.Connected.nonempty_extNeighborSet`: isomorphism invariance and boundary
  nonemptiness for exterior open neighborhoods.
- `PaperLib.SimpleGraph.FamilyIndLe.refl`, `PaperLib.SimpleGraph.FamilyIndLe.trans`,
  `PaperLib.SimpleGraph.IsFamilyInducedSubgraphFree.of_familyIndLe`,
  `PaperLib.SimpleGraph.IsFamilyInducedSubgraphFree.of_embedding`,
  `PaperLib.SimpleGraph.Iso.isFamilyInducedSubgraphFree_iff`: preorder and hereditary properties of
  family freeness.
- `PaperLib.SimpleGraph.subgraphCoverNum_le_subgraphPartitionNum`,
  `PaperLib.SimpleGraph.IsSubgraphCover.map_of_injective_bijective`,
  `PaperLib.SimpleGraph.IsSubgraphPartition.map_of_injective_bijective`,
  `PaperLib.SimpleGraph.Iso.subgraphCoverNum_eq`,
  `PaperLib.SimpleGraph.Iso.subgraphPartitionNum_eq`: monotonicity and isomorphism invariance of
  cover and partition numbers.
- `PaperLib.SimpleGraph.IsPathSubgraph.of_isPath`,
  `PaperLib.SimpleGraph.isPathSubgraph_iff_exists_isPath`,
  `PaperLib.SimpleGraph.IsDegenerateCycleSubgraph.of_isCycle`,
  `PaperLib.SimpleGraph.isDegenerateCycleSubgraph_singletonSubgraph`,
  `PaperLib.SimpleGraph.isDegenerateCycleSubgraph_subgraphOfAdj`,
  `PaperLib.SimpleGraph.isDegenerateCycleSubgraph_iff_singleton_or_adj_or_isCycle`:
  walk and cycle characterizations of path and degenerate-cycle subgraphs.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, Springer, London,
  2008, `doi:10.1007/978-1-84628-970-5`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, Springer, New York, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* P. Erdős, A. Gyárfás, and L. Pyber, "Vertex coverings by monochromatic cycles and trees",
  *J. Combin. Theory Ser. B* (1991), `doi:10.1016/0095-8956(91)90007-7`.
* B. Reed, "Paths, Stars and the Number Three", *Combin. Probab. Comput.* (1996),
  `doi:10.1017/s0963548300002042`.
* Shuya Chiba, Michitaka Furuya, *Ramsey-type results for path covers and path partitions*,
  arXiv:2111.00141 (2021) (source licensed under CC BY 4.0).

## Tags

simple graph, exterior neighborhood, forbidden family, subgraph cover, subgraph partition,
path cover, path partition, cycle cover, cycle partition
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Exterior Open Neighborhoods -/

section ExtNeighborSet

variable {V W : Type*}

/-- The exterior open neighborhood $N_G(X) = \bigl(\bigcup_{x \in X} N_G(x)\bigr) \setminus X$
of a vertex subset `X` in `G`. -/
@[expose] def extNeighborSet (G : SimpleGraph V) (X : Set V) : Set V :=
  G.setNeighborSet X \ X

/-- Definitional unfolding of `PaperLib.SimpleGraph.extNeighborSet`. -/
lemma extNeighborSet_def (G : SimpleGraph V) (X : Set V) :
    extNeighborSet G X = G.setNeighborSet X \ X := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.extNeighborSet`. -/
@[simp, grind =]
lemma mem_extNeighborSet (G : SimpleGraph V) (X : Set V) (u : V) :
    u ∈ extNeighborSet G X ↔ u ∉ X ∧ ∃ v ∈ X, G.Adj v u := by
  simp [extNeighborSet_def, and_comm]

@[simp]
lemma extNeighborSet_empty (G : SimpleGraph V) : extNeighborSet G ∅ = ∅ := by
  ext; simp

@[simp]
lemma extNeighborSet_univ (G : SimpleGraph V) : extNeighborSet G Set.univ = ∅ := by
  ext; simp

@[simp]
lemma extNeighborSet_singleton (G : SimpleGraph V) (v : V) :
    extNeighborSet G {v} = G.neighborSet v := by
  ext u
  simp only [mem_extNeighborSet, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩

lemma extNeighborSet_subset_setNeighborSet (G : SimpleGraph V) (X : Set V) :
    extNeighborSet G X ⊆ G.setNeighborSet X :=
  Set.sdiff_subset

lemma disjoint_extNeighborSet (G : SimpleGraph V) (X : Set V) :
    Disjoint (extNeighborSet G X) X :=
  Set.disjoint_sdiff_left

lemma notMem_of_mem_extNeighborSet {G : SimpleGraph V} {X : Set V} {u : V}
    (hu : u ∈ extNeighborSet G X) : u ∉ X :=
  ((mem_extNeighborSet G X u).mp hu).1

@[gcongr]
lemma extNeighborSet_mono_graph {G H : SimpleGraph V} (h : G ≤ H) (X : Set V) :
    extNeighborSet G X ⊆ extNeighborSet H X := by
  intro u hu
  obtain ⟨huX, v, hvX, hadj⟩ := (mem_extNeighborSet G X u).mp hu
  exact (mem_extNeighborSet H X u).mpr ⟨huX, v, hvX, h hadj⟩

/-- Graph isomorphisms preserve exterior open neighborhoods. -/
lemma Iso.image_extNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X : Set V) : e '' extNeighborSet G X = extNeighborSet H (e '' X) := by
  ext w
  simp only [Set.mem_image, mem_extNeighborSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huX, v, hvX, huv⟩, rfl⟩
    refine ⟨fun ⟨x, hxX, hxu⟩ ↦ huX (e.injective hxu ▸ hxX), e v, ⟨v, hvX, rfl⟩, ?_⟩
    exact e.map_adj_iff.mpr huv
  · rintro ⟨hwX, y, ⟨v, hvX, rfl⟩, hvy⟩
    refine ⟨e.symm w, ⟨fun hmem ↦ hwX ⟨e.symm w, hmem, e.apply_symm_apply w⟩, v, hvX, ?_⟩,
      e.apply_symm_apply w⟩
    exact e.map_adj_iff.mp (by simpa using hvy)

private lemma exists_boundary_edge_of_walk {G : SimpleGraph V} {X : Set V} {a b : V}
    (w : G.Walk a b) (ha : a ∈ X) (hb : b ∉ X) :
    ∃ x ∈ X, ∃ y ∉ X, G.Adj x y := by
  induction w with
  | nil => exact absurd ha hb
  | @cons u v z huv _w' ih =>
    by_cases hv : v ∈ X
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, huv⟩

/-- Every nonempty proper vertex subset of a connected graph has a nonempty exterior open
neighborhood. -/
theorem Connected.nonempty_extNeighborSet {G : SimpleGraph V} (hG : G.Connected) {X : Set V}
    (hne : X.Nonempty) (hnu : X ≠ Set.univ) : (extNeighborSet G X).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  have hsub : ∃ b, b ∉ X := by
    by_contra h
    push Not at h
    exact hnu (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨b, hb⟩ := hsub
  obtain ⟨w⟩ := hG a b
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_boundary_edge_of_walk w ha hb
  exact ⟨y, (mem_extNeighborSet G X y).mpr ⟨hy, x, hx, hxy⟩⟩

end ExtNeighborSet

/-! ### 2. Family Induced-Subgraph Ordering and Freeness -/

section FamilyOrdering

variable {V V₁ V₂ : Type*} {ι ι₁ ι₂ ι₃ : Type*}
variable {W : ι → Type*} {W₁ : ι₁ → Type*} {W₂ : ι₂ → Type*} {W₃ : ι₃ → Type*}

/-- A graph `G` is **$\mathcal{H}$-free** for a family `H : ∀ i, SimpleGraph (W i)` if `G` is
induced-`H i`-free for every `i`. -/
@[expose] def IsFamilyInducedSubgraphFree (G : SimpleGraph V)
    (H : ∀ i : ι, SimpleGraph (W i)) : Prop :=
  ∀ i : ι, G.IsInducedSubgraphFree (H i)

lemma isFamilyInducedSubgraphFree_def (G : SimpleGraph V) (H : ∀ i : ι, SimpleGraph (W i)) :
    IsFamilyInducedSubgraphFree G H = (∀ i : ι, G.IsInducedSubgraphFree (H i)) := rfl

@[grind =]
lemma isFamilyInducedSubgraphFree_iff {G : SimpleGraph V} {H : ∀ i : ι, SimpleGraph (W i)} :
    IsFamilyInducedSubgraphFree G H ↔ ∀ i : ι, G.IsInducedSubgraphFree (H i) := Iff.rfl

/-- Preorder $\mathcal{H}_1 \le \mathcal{H}_2$ on families of forbidden subgraphs: every
`H₂ j` contains some `H₁ i` as an induced subgraph. -/
@[expose] def FamilyIndLe (H₁ : ∀ i : ι₁, SimpleGraph (W₁ i))
    (H₂ : ∀ j : ι₂, SimpleGraph (W₂ j)) : Prop :=
  ∀ j : ι₂, ∃ i : ι₁, H₁ i ⊴ H₂ j

lemma familyIndLe_def (H₁ : ∀ i : ι₁, SimpleGraph (W₁ i))
    (H₂ : ∀ j : ι₂, SimpleGraph (W₂ j)) :
    FamilyIndLe H₁ H₂ = (∀ j : ι₂, ∃ i : ι₁, H₁ i ⊴ H₂ j) := rfl

@[grind =]
lemma familyIndLe_iff {H₁ : ∀ i : ι₁, SimpleGraph (W₁ i)}
    {H₂ : ∀ j : ι₂, SimpleGraph (W₂ j)} :
    FamilyIndLe H₁ H₂ ↔ ∀ j : ι₂, ∃ i : ι₁, H₁ i ⊴ H₂ j := Iff.rfl

lemma FamilyIndLe.refl (H : ∀ i : ι, SimpleGraph (W i)) : FamilyIndLe H H :=
  fun i ↦ ⟨i, IsIndContained.rfl⟩

lemma FamilyIndLe.trans {H₁ : ∀ i : ι₁, SimpleGraph (W₁ i)}
    {H₂ : ∀ j : ι₂, SimpleGraph (W₂ j)} {H₃ : ∀ k : ι₃, SimpleGraph (W₃ k)}
    (h₁₂ : FamilyIndLe H₁ H₂) (h₂₃ : FamilyIndLe H₂ H₃) : FamilyIndLe H₁ H₃ := fun k ↦ by
  obtain ⟨j, hj⟩ := h₂₃ k
  obtain ⟨i, hi⟩ := h₁₂ j
  exact ⟨i, hi.trans hj⟩

/-- If $\mathcal{H}_1 \le \mathcal{H}_2$, then every $\mathcal{H}_1$-free graph is also
$\mathcal{H}_2$-free. -/
theorem IsFamilyInducedSubgraphFree.of_familyIndLe {G : SimpleGraph V}
    {H₁ : ∀ i : ι₁, SimpleGraph (W₁ i)} {H₂ : ∀ j : ι₂, SimpleGraph (W₂ j)}
    (hG : IsFamilyInducedSubgraphFree G H₁) (hle : FamilyIndLe H₁ H₂) :
    IsFamilyInducedSubgraphFree G H₂ := fun j ↦ by
  obtain ⟨i, hi⟩ := hle j
  exact (hG i).mono_right hi

lemma IsFamilyInducedSubgraphFree.of_embedding {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H : ∀ i : ι, SimpleGraph (W i)} (hG₂ : IsFamilyInducedSubgraphFree G₂ H) (f : G₁ ↪g G₂) :
    IsFamilyInducedSubgraphFree G₁ H := fun i ↦ (hG₂ i).of_embedding f

lemma IsFamilyInducedSubgraphFree.induce {G : SimpleGraph V} {H : ∀ i : ι, SimpleGraph (W i)}
    (hG : IsFamilyInducedSubgraphFree G H) (s : Set V) :
    IsFamilyInducedSubgraphFree (G.induce s) H :=
  IsFamilyInducedSubgraphFree.of_embedding hG (Embedding.induce s)

lemma Iso.isFamilyInducedSubgraphFree_iff {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : ∀ i : ι, SimpleGraph (W i)) :
    IsFamilyInducedSubgraphFree G₁ H ↔ IsFamilyInducedSubgraphFree G₂ H :=
  ⟨fun h ↦ IsFamilyInducedSubgraphFree.of_embedding h e.symm.toEmbedding,
   fun h ↦ IsFamilyInducedSubgraphFree.of_embedding h e.toEmbedding⟩

end FamilyOrdering

/-! ### 3. General Subgraph Covers and Partitions -/

section SubgraphCovers

variable {V V' : Type*} {ι : Type*} {W : ι → Type*}

/-- A finite collection `P : Finset G.Subgraph` is an **$\mathcal{A}$-cover** of `G` if its
elements cover every vertex of `G` and each subgraph is isomorphic to some member `A i` of
$\mathcal{A}$. -/
@[expose] def IsSubgraphCover (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i))
    (P : Finset G.Subgraph) : Prop :=
  (∀ v : V, ∃ H ∈ P, v ∈ H.verts) ∧ ∀ H ∈ P, ∃ i : ι, Nonempty (H.coe ≃g A i)

lemma isSubgraphCover_def (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i))
    (P : Finset G.Subgraph) :
    IsSubgraphCover G A P =
      ((∀ v : V, ∃ H ∈ P, v ∈ H.verts) ∧ ∀ H ∈ P, ∃ i : ι, Nonempty (H.coe ≃g A i)) := rfl

@[grind =]
lemma isSubgraphCover_iff {G : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    {P : Finset G.Subgraph} :
    IsSubgraphCover G A P ↔
      (∀ v : V, ∃ H ∈ P, v ∈ H.verts) ∧ ∀ H ∈ P, ∃ i : ι, Nonempty (H.coe ≃g A i) := Iff.rfl

lemma IsSubgraphCover.iUnion_verts_eq {G : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    {P : Finset G.Subgraph} (hP : IsSubgraphCover G A P) : (⋃ H ∈ P, H.verts) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
  exact hP.1 v

/-- An $\mathcal{A}$-cover `P` of `G` is an **$\mathcal{A}$-partition** if its elements have
pairwise disjoint vertex sets. -/
@[expose] def IsSubgraphPartition (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i))
    (P : Finset G.Subgraph) : Prop :=
  IsSubgraphCover G A P ∧ (P : Set G.Subgraph).PairwiseDisjoint Subgraph.verts

lemma isSubgraphPartition_def (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i))
    (P : Finset G.Subgraph) :
    IsSubgraphPartition G A P =
      (IsSubgraphCover G A P ∧ (P : Set G.Subgraph).PairwiseDisjoint Subgraph.verts) := rfl

@[simp, grind =]
lemma isSubgraphPartition_iff {G : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    {P : Finset G.Subgraph} :
    IsSubgraphPartition G A P ↔
      IsSubgraphCover G A P ∧ (P : Set G.Subgraph).PairwiseDisjoint Subgraph.verts := Iff.rfl

lemma IsSubgraphPartition.isSubgraphCover {G : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    {P : Finset G.Subgraph} (hP : IsSubgraphPartition G A P) : IsSubgraphCover G A P :=
  hP.1

/-- Minimum cardinality of a finite $\mathcal{A}$-cover of `G` (defaults to `0` when no finite
$\mathcal{A}$-cover exists). -/
noncomputable def subgraphCoverNum (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i)) : ℕ :=
  sInf {k : ℕ | ∃ P : Finset G.Subgraph, IsSubgraphCover G A P ∧ P.card = k}

lemma subgraphCoverNum_def (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i)) :
    subgraphCoverNum G A =
      sInf {k : ℕ | ∃ P : Finset G.Subgraph, IsSubgraphCover G A P ∧ P.card = k} := by rfl

/-- Minimum cardinality of a finite $\mathcal{A}$-partition of `G` (defaults to `0` when no finite
$\mathcal{A}$-partition exists). -/
noncomputable def subgraphPartitionNum (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i)) :
    ℕ :=
  sInf {k : ℕ | ∃ P : Finset G.Subgraph, IsSubgraphPartition G A P ∧ P.card = k}

lemma subgraphPartitionNum_def (G : SimpleGraph V) (A : ∀ i : ι, SimpleGraph (W i)) :
    subgraphPartitionNum G A =
      sInf {k : ℕ | ∃ P : Finset G.Subgraph, IsSubgraphPartition G A P ∧ P.card = k} := by rfl

lemma subgraphCoverNum_le_of_isSubgraphCover {G : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    {P : Finset G.Subgraph} (hP : IsSubgraphCover G A P) :
    subgraphCoverNum G A ≤ P.card :=
  Nat.sInf_le ⟨P, hP, rfl⟩

lemma subgraphPartitionNum_le_of_isSubgraphPartition {G : SimpleGraph V}
    {A : ∀ i : ι, SimpleGraph (W i)} {P : Finset G.Subgraph} (hP : IsSubgraphPartition G A P) :
    subgraphPartitionNum G A ≤ P.card :=
  Nat.sInf_le ⟨P, hP, rfl⟩

lemma exists_isSubgraphCover_card_eq {G : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    (hex : ∃ P : Finset G.Subgraph, IsSubgraphCover G A P) :
    ∃ P : Finset G.Subgraph, IsSubgraphCover G A P ∧ P.card = subgraphCoverNum G A := by
  obtain ⟨P₀, hP₀⟩ := hex
  exact Nat.sInf_mem (s := {k : ℕ | ∃ P : Finset G.Subgraph, IsSubgraphCover G A P ∧ P.card = k})
    ⟨P₀.card, P₀, hP₀, rfl⟩

lemma exists_isSubgraphPartition_card_eq {G : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    (hex : ∃ P : Finset G.Subgraph, IsSubgraphPartition G A P) :
    ∃ P : Finset G.Subgraph, IsSubgraphPartition G A P ∧ P.card = subgraphPartitionNum G A := by
  obtain ⟨P₀, hP₀⟩ := hex
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ P : Finset G.Subgraph, IsSubgraphPartition G A P ∧ P.card = k})
    ⟨P₀.card, P₀, hP₀, rfl⟩

theorem subgraphCoverNum_le_subgraphPartitionNum {G : SimpleGraph V}
    {A : ∀ i : ι, SimpleGraph (W i)} (hex : ∃ P : Finset G.Subgraph, IsSubgraphPartition G A P) :
    subgraphCoverNum G A ≤ subgraphPartitionNum G A := by
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq hex
  exact hcard ▸ subgraphCoverNum_le_of_isSubgraphCover (IsSubgraphPartition.isSubgraphCover hP)

/-- Coercion isomorphism between a subgraph `H` and its image `H.map f` under an injective graph
homomorphism `f : G₁ →g G₂`. -/
noncomputable def subgraphMapIsoOfInjective {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    (f : G₁ →g G₂) (hf : Function.Injective f) (H : G₁.Subgraph) : H.coe ≃g (H.map f).coe :=
  let toFun : H.verts → (H.map f).verts := fun v ↦ ⟨f v, Set.mem_image_of_mem f v.property⟩
  have hbij : Function.Bijective toFun :=
    ⟨fun a b h ↦ Subtype.ext (hf (congrArg Subtype.val h)),
     fun ⟨w, hw⟩ ↦ let ⟨u, hu, hwu⟩ := hw; ⟨⟨u, hu⟩, Subtype.ext hwu⟩⟩
  { toEquiv := Equiv.ofBijective toFun hbij
    map_rel_iff' := fun {u v} ↦ by
      simp only [Equiv.ofBijective_apply, toFun, Subgraph.coe_adj, Subgraph.map_adj, Relation.Map]
      exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ (hf ha ▸ hf hb ▸ hab), fun h ↦ ⟨u.val, v.val, h, rfl, rfl⟩⟩ }

lemma subgraphMap_injective_of_injective {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    (f : G₁ →g G₂) (hf : Function.Injective f) :
    Function.Injective (Subgraph.map f) := by
  intro H₁ H₂ h
  ext u v
  · have hv := congrArg (fun K : G₂.Subgraph ↦ f u ∈ K.verts) h
    simpa [Subgraph.map_verts, hf.mem_set_image] using hv
  · have he := congrArg (fun K : G₂.Subgraph ↦ K.Adj (f u) (f v)) h
    simp only [Subgraph.map_adj, Relation.Map, eq_iff_iff] at he
    constructor <;> intro huv
    · obtain ⟨a, b, hab, ha, hb⟩ := he.mp ⟨u, v, huv, rfl, rfl⟩
      rwa [← hf ha, ← hf hb]
    · obtain ⟨a, b, hab, ha, hb⟩ := he.mpr ⟨u, v, huv, rfl, rfl⟩
      rwa [← hf ha, ← hf hb]

/-- Pushing an $\mathcal{A}$-cover along a bijective graph homomorphism `f : G₁ →g G₂`
preserves $\mathcal{A}$-covers and cardinality. -/
theorem IsSubgraphCover.map_of_injective_bijective {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    {A : ∀ i : ι, SimpleGraph (W i)} {P : Finset G₁.Subgraph} (hP : IsSubgraphCover G₁ A P)
    (f : G₁ →g G₂) (hf : Function.Bijective f) :
    ∃ P' : Finset G₂.Subgraph, IsSubgraphCover G₂ A P' ∧ P'.card = P.card := by
  classical
  refine ⟨P.image (Subgraph.map f), ⟨fun w ↦ ?_, fun K hK ↦ ?_⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := hf.2 w
    obtain ⟨H, hHP, huH⟩ := hP.1 u
    exact ⟨H.map f, Finset.mem_image_of_mem _ hHP, Set.mem_image_of_mem f huH⟩
  · obtain ⟨H, hHP, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨i, ⟨e⟩⟩ := hP.2 H hHP
    exact ⟨i, ⟨(subgraphMapIsoOfInjective f hf.1 H).symm.trans e⟩⟩
  · exact Finset.card_image_of_injective _ (subgraphMap_injective_of_injective f hf.1)

/-- Pushing an $\mathcal{A}$-partition along a bijective graph homomorphism `f : G₁ →g G₂`
preserves $\mathcal{A}$-partitions and cardinality. -/
theorem IsSubgraphPartition.map_of_injective_bijective {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph V'} {A : ∀ i : ι, SimpleGraph (W i)} {P : Finset G₁.Subgraph}
    (hP : IsSubgraphPartition G₁ A P) (f : G₁ →g G₂) (hf : Function.Bijective f) :
    ∃ P' : Finset G₂.Subgraph, IsSubgraphPartition G₂ A P' ∧ P'.card = P.card := by
  classical
  refine ⟨P.image (Subgraph.map f), ⟨⟨fun w ↦ ?_, fun K hK ↦ ?_⟩, fun K₁ hK₁ K₂ hK₂ hne ↦ ?_⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := hf.2 w
    obtain ⟨H, hHP, huH⟩ := hP.1.1 u
    exact ⟨H.map f, Finset.mem_image_of_mem _ hHP, Set.mem_image_of_mem f huH⟩
  · obtain ⟨H, hHP, rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨i, ⟨e⟩⟩ := hP.1.2 H hHP
    exact ⟨i, ⟨(subgraphMapIsoOfInjective f hf.1 H).symm.trans e⟩⟩
  · obtain ⟨H₁, hH₁, rfl⟩ := Finset.mem_image.mp hK₁
    obtain ⟨H₂, hH₂, rfl⟩ := Finset.mem_image.mp hK₂
    exact Set.disjoint_left.mpr fun _ ⟨u, hu, hwu⟩ ⟨v, hv, hwv⟩ ↦
      Set.disjoint_left.mp (hP.2 hH₁ hH₂ fun heq ↦ hne (heq ▸ rfl)) hu
        (hf.1 (hwu.trans hwv.symm) ▸ hv)
  · exact Finset.card_image_of_injective _ (subgraphMap_injective_of_injective f hf.1)

lemma subgraphCoverNum_le_of_le {G₁ G₂ : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    (hle : G₁ ≤ G₂) (hex : ∃ P : Finset G₁.Subgraph, IsSubgraphCover G₁ A P) :
    subgraphCoverNum G₂ A ≤ subgraphCoverNum G₁ A := by
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq hex
  obtain ⟨P', hP', hcard'⟩ :=
    IsSubgraphCover.map_of_injective_bijective hP (Hom.ofLE hle) Function.bijective_id
  exact (subgraphCoverNum_le_of_isSubgraphCover hP').trans_eq (hcard'.trans hcard)

lemma subgraphPartitionNum_le_of_le {G₁ G₂ : SimpleGraph V} {A : ∀ i : ι, SimpleGraph (W i)}
    (hle : G₁ ≤ G₂) (hex : ∃ P : Finset G₁.Subgraph, IsSubgraphPartition G₁ A P) :
    subgraphPartitionNum G₂ A ≤ subgraphPartitionNum G₁ A := by
  obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq hex
  obtain ⟨P', hP', hcard'⟩ :=
    IsSubgraphPartition.map_of_injective_bijective hP (Hom.ofLE hle) Function.bijective_id
  exact (subgraphPartitionNum_le_of_isSubgraphPartition hP').trans_eq (hcard'.trans hcard)

lemma Iso.subgraphCoverNum_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    {A : ∀ i : ι, SimpleGraph (W i)} (e : G₁ ≃g G₂)
    (hex : ∃ P : Finset G₁.Subgraph, IsSubgraphCover G₁ A P) :
    subgraphCoverNum G₁ A = subgraphCoverNum G₂ A := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := hex
    obtain ⟨P₂, hP₂, _⟩ :=
      IsSubgraphCover.map_of_injective_bijective hP e.toHom e.bijective
    obtain ⟨P', hP', hcard'⟩ := exists_isSubgraphCover_card_eq ⟨P₂, hP₂⟩
    obtain ⟨P₁, hP₁, hcard₁⟩ :=
      IsSubgraphCover.map_of_injective_bijective hP' e.symm.toHom e.symm.bijective
    exact (subgraphCoverNum_le_of_isSubgraphCover hP₁).trans_eq (hcard₁.trans hcard')
  · obtain ⟨P, hP, hcard⟩ := exists_isSubgraphCover_card_eq hex
    obtain ⟨P₂, hP₂, hcard₂⟩ :=
      IsSubgraphCover.map_of_injective_bijective hP e.toHom e.bijective
    exact (subgraphCoverNum_le_of_isSubgraphCover hP₂).trans_eq (hcard₂.trans hcard)

lemma Iso.subgraphPartitionNum_eq {G₁ : SimpleGraph V} {G₂ : SimpleGraph V'}
    {A : ∀ i : ι, SimpleGraph (W i)} (e : G₁ ≃g G₂)
    (hex : ∃ P : Finset G₁.Subgraph, IsSubgraphPartition G₁ A P) :
    subgraphPartitionNum G₁ A = subgraphPartitionNum G₂ A := by
  apply le_antisymm
  · obtain ⟨P, hP⟩ := hex
    obtain ⟨P₂, hP₂, _⟩ :=
      IsSubgraphPartition.map_of_injective_bijective hP e.toHom e.bijective
    obtain ⟨P', hP', hcard'⟩ := exists_isSubgraphPartition_card_eq ⟨P₂, hP₂⟩
    obtain ⟨P₁, hP₁, hcard₁⟩ :=
      IsSubgraphPartition.map_of_injective_bijective hP' e.symm.toHom e.symm.bijective
    exact (subgraphPartitionNum_le_of_isSubgraphPartition hP₁).trans_eq (hcard₁.trans hcard')
  · obtain ⟨P, hP, hcard⟩ := exists_isSubgraphPartition_card_eq hex
    obtain ⟨P₂, hP₂, hcard₂⟩ :=
      IsSubgraphPartition.map_of_injective_bijective hP e.toHom e.bijective
    exact (subgraphPartitionNum_le_of_isSubgraphPartition hP₂).trans_eq (hcard₂.trans hcard)

end SubgraphCovers

/-! ### 4. Path Covers, Path Partitions, Cycle Covers, and Cycle Partitions -/

section PathAndCycleCovers

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `H` of `G` is a **path subgraph** if `H.coe` is isomorphic to `pathGraph (n + 1)`
for some `n : ℕ`. -/
@[expose] def IsPathSubgraph (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  ∃ n : ℕ, Nonempty (H.coe ≃g pathGraph (n + 1))

lemma isPathSubgraph_def (G : SimpleGraph V) (H : G.Subgraph) :
    IsPathSubgraph G H = (∃ n : ℕ, Nonempty (H.coe ≃g pathGraph (n + 1))) := rfl

@[grind =]
lemma isPathSubgraph_iff (G : SimpleGraph V) (H : G.Subgraph) :
    IsPathSubgraph G H ↔ ∃ n : ℕ, Nonempty (H.coe ≃g pathGraph (n + 1)) := Iff.rfl

/-- A subgraph `H` of `G` is a **degenerate cycle subgraph** if `H.coe` is isomorphic to one of
`K₁`, `K₂`, or `C_k` (`k ≥ 3`), equivalently `cycleGraph (n + 1)` for some `n : ℕ`. -/
@[expose] def IsDegenerateCycleSubgraph (G : SimpleGraph V) (H : G.Subgraph) : Prop :=
  ∃ n : ℕ, Nonempty (H.coe ≃g cycleGraph (n + 1))

lemma isDegenerateCycleSubgraph_def (G : SimpleGraph V) (H : G.Subgraph) :
    IsDegenerateCycleSubgraph G H = (∃ n : ℕ, Nonempty (H.coe ≃g cycleGraph (n + 1))) := rfl

@[grind =]
lemma isDegenerateCycleSubgraph_iff (G : SimpleGraph V) (H : G.Subgraph) :
    IsDegenerateCycleSubgraph G H ↔
      Nonempty (H.coe ≃g (⊤ : SimpleGraph (Fin 1))) ∨
        Nonempty (H.coe ≃g (⊤ : SimpleGraph (Fin 2))) ∨
        ∃ k ≥ 3, Nonempty (H.coe ≃g cycleGraph k) := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    match n with
    | 0 => exact Or.inl ⟨e.trans (cycleGraph_one_eq_top ▸ _root_.SimpleGraph.Iso.refl)⟩
    | 1 => exact Or.inr (Or.inl ⟨e.trans (cycleGraph_two_eq_top ▸ _root_.SimpleGraph.Iso.refl)⟩)
    | k + 2 => exact Or.inr (Or.inr ⟨k + 3, by omega, ⟨e⟩⟩)
  · intro h
    rcases h with h0 | h1 | ⟨k, hk, ⟨e⟩⟩
    · obtain ⟨e⟩ := h0
      exact ⟨0, ⟨e.trans (cycleGraph_one_eq_top.symm ▸ _root_.SimpleGraph.Iso.refl)⟩⟩
    · obtain ⟨e⟩ := h1
      exact ⟨1, ⟨e.trans (cycleGraph_two_eq_top.symm ▸ _root_.SimpleGraph.Iso.refl)⟩⟩
    · exact ⟨k - 1, ⟨Nat.sub_add_cancel (by omega : 1 ≤ k) ▸ e⟩⟩

/-- A **path cover** of `G` is a finite `{P_i : i ≥ 1}`-cover of `G`. -/
@[expose] def IsPathCover (G : SimpleGraph V) (P : Finset G.Subgraph) : Prop :=
  IsSubgraphCover G (fun n : ℕ ↦ pathGraph (n + 1)) P

/-- A **path partition** of `G` is a finite `{P_i : i ≥ 1}`-partition of `G`. -/
@[expose] def IsPathSubgraphPartition (G : SimpleGraph V) (P : Finset G.Subgraph) : Prop :=
  IsSubgraphPartition G (fun n : ℕ ↦ pathGraph (n + 1)) P

/-- The **path cover number** $\mathrm{pc}(G)$. -/
noncomputable def pathCoverNum (G : SimpleGraph V) : ℕ :=
  subgraphCoverNum G (fun n : ℕ ↦ pathGraph (n + 1))

/-- The **path partition number** $\mathrm{pp}(G)$. -/
noncomputable def pathPartitionNum (G : SimpleGraph V) : ℕ :=
  subgraphPartitionNum G (fun n : ℕ ↦ pathGraph (n + 1))

/-- A **cycle cover** of `G` is a finite `{K₁, K₂, C_i : i ≥ 3}`-cover of `G`. -/
@[expose] def IsCycleCover (G : SimpleGraph V) (P : Finset G.Subgraph) : Prop :=
  IsSubgraphCover G (fun n : ℕ ↦ cycleGraph (n + 1)) P

/-- A **cycle partition** of `G` is a finite `{K₁, K₂, C_i : i ≥ 3}`-partition of `G`. -/
@[expose] def IsCyclePartition (G : SimpleGraph V) (P : Finset G.Subgraph) : Prop :=
  IsSubgraphPartition G (fun n : ℕ ↦ cycleGraph (n + 1)) P

/-- The **cycle cover number** $\mathrm{cc}(G)$. -/
noncomputable def cycleCoverNum (G : SimpleGraph V) : ℕ :=
  subgraphCoverNum G (fun n : ℕ ↦ cycleGraph (n + 1))

/-- The **cycle partition number** $\mathrm{cp}(G)$. -/
noncomputable def cyclePartitionNum (G : SimpleGraph V) : ℕ :=
  subgraphPartitionNum G (fun n : ℕ ↦ cycleGraph (n + 1))

lemma isPathCover_def (G : SimpleGraph V) (P : Finset G.Subgraph) :
    IsPathCover G P = IsSubgraphCover G (fun n : ℕ ↦ pathGraph (n + 1)) P := rfl

lemma isPathSubgraphPartition_def (G : SimpleGraph V) (P : Finset G.Subgraph) :
    IsPathSubgraphPartition G P =
      IsSubgraphPartition G (fun n : ℕ ↦ pathGraph (n + 1)) P := rfl

lemma pathCoverNum_def (G : SimpleGraph V) :
    pathCoverNum G = subgraphCoverNum G (fun n : ℕ ↦ pathGraph (n + 1)) := by rfl

lemma pathPartitionNum_def (G : SimpleGraph V) :
    pathPartitionNum G = subgraphPartitionNum G (fun n : ℕ ↦ pathGraph (n + 1)) := by rfl

lemma isCycleCover_def (G : SimpleGraph V) (P : Finset G.Subgraph) :
    IsCycleCover G P = IsSubgraphCover G (fun n : ℕ ↦ cycleGraph (n + 1)) P := rfl

lemma isCyclePartition_def (G : SimpleGraph V) (P : Finset G.Subgraph) :
    IsCyclePartition G P = IsSubgraphPartition G (fun n : ℕ ↦ cycleGraph (n + 1)) P := rfl

lemma cycleCoverNum_def (G : SimpleGraph V) :
    cycleCoverNum G = subgraphCoverNum G (fun n : ℕ ↦ cycleGraph (n + 1)) := by rfl

lemma cyclePartitionNum_def (G : SimpleGraph V) :
    cyclePartitionNum G = subgraphPartitionNum G (fun n : ℕ ↦ cycleGraph (n + 1)) := by rfl

@[grind =]
lemma isPathCover_iff {G : SimpleGraph V} {P : Finset G.Subgraph} :
    IsPathCover G P ↔ (∀ v : V, ∃ H ∈ P, v ∈ H.verts) ∧ ∀ H ∈ P, IsPathSubgraph G H := Iff.rfl

@[simp, grind =]
lemma isPathSubgraphPartition_iff {G : SimpleGraph V} {P : Finset G.Subgraph} :
    IsPathSubgraphPartition G P ↔
      IsPathCover G P ∧ (P : Set G.Subgraph).PairwiseDisjoint Subgraph.verts := Iff.rfl

@[grind =]
lemma isCycleCover_iff {G : SimpleGraph V} {P : Finset G.Subgraph} :
    IsCycleCover G P ↔
      (∀ v : V, ∃ H ∈ P, v ∈ H.verts) ∧ ∀ H ∈ P, IsDegenerateCycleSubgraph G H := Iff.rfl

@[simp, grind =]
lemma isCyclePartition_iff {G : SimpleGraph V} {P : Finset G.Subgraph} :
    IsCyclePartition G P ↔
      IsCycleCover G P ∧ (P : Set G.Subgraph).PairwiseDisjoint Subgraph.verts := Iff.rfl

lemma IsPathSubgraphPartition.isPathCover {G : SimpleGraph V} {P : Finset G.Subgraph}
    (hP : IsPathSubgraphPartition G P) : IsPathCover G P := hP.1

lemma IsCyclePartition.isCycleCover {G : SimpleGraph V} {P : Finset G.Subgraph}
    (hP : IsCyclePartition G P) : IsCycleCover G P := hP.1

private def canonicalPathWalkPrefix (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), (pathGraph (n + 1)).Walk 0 ⟨m, Nat.lt_succ_of_le hm⟩
  | 0, _ => Walk.nil
  | m + 1, hm =>
    (canonicalPathWalkPrefix n m (by omega)).concat (pathGraph_adj.mpr (Or.inl rfl))

private lemma mem_support_canonicalPathWalkPrefix (n m : ℕ) (hm : m ≤ n) (i : Fin (n + 1)) :
    i ∈ (canonicalPathWalkPrefix n m hm).support ↔ i.val ≤ m := by
  induction m with
  | zero =>
    dsimp [canonicalPathWalkPrefix]
    rw [List.mem_singleton]
    exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h)⟩
  | succ m ih =>
    rw [canonicalPathWalkPrefix, Walk.support_concat, List.mem_append, List.mem_singleton,
      ih (by omega)]
    constructor
    · rintro (hi | rfl); exacts [by omega, le_rfl]
    · intro hi
      rcases Nat.of_le_succ hi with h | h
      · exact Or.inl h
      · exact Or.inr (Fin.ext h)

private lemma isPath_canonicalPathWalkPrefix (n m : ℕ) (hm : m ≤ n) :
    (canonicalPathWalkPrefix n m hm).IsPath := by
  induction m with
  | zero => exact Walk.IsPath.nil
  | succ m ih =>
    refine Walk.IsPath.mk' ?_
    rw [canonicalPathWalkPrefix, Walk.support_concat, ← List.concat_eq_append, List.nodup_concat]
    refine ⟨?_, (ih (by omega)).support_nodup⟩
    rw [mem_support_canonicalPathWalkPrefix]
    simp

private lemma mem_edges_canonicalPathWalkPrefix (n m : ℕ) (hm : m ≤ n) {a b : Fin (n + 1)}
    (hab : a.val + 1 = b.val) (hbm : b.val ≤ m) :
    s(a, b) ∈ (canonicalPathWalkPrefix n m hm).edges := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [canonicalPathWalkPrefix, Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton]
    rcases Nat.of_le_succ hbm with hlt | heq
    · exact Or.inl (ih (by omega) hlt)
    · right
      have ha : a = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
      have hb : b = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext heq
      rw [ha, hb]

private lemma toSubgraph_canonicalPathWalk (n : ℕ) :
    (canonicalPathWalkPrefix n n le_rfl).toSubgraph = ⊤ := by
  ext a b
  · simp [mem_support_canonicalPathWalkPrefix, Fin.is_le]
  · simp only [Walk.adj_toSubgraph_iff_mem_edges, Subgraph.top_adj]
    refine ⟨fun h ↦ (canonicalPathWalkPrefix n n le_rfl).edges_subset_edgeSet h, fun hadj ↦ ?_⟩
    rw [pathGraph_adj] at hadj
    rcases hadj with h | h
    · exact mem_edges_canonicalPathWalkPrefix n n le_rfl h (Fin.is_le b)
    · rw [Sym2.eq_swap]
      exact mem_edges_canonicalPathWalkPrefix n n le_rfl h (Fin.is_le a)

private lemma subgraph_map_comp_top_eq {G₁ : SimpleGraph V} {W : Type*} {G₂ : SimpleGraph W}
    (H : G₁.Subgraph) (e : H.coe ≃g G₂) :
    (⊤ : G₂.Subgraph).map (H.hom.comp e.symm.toHom) = H := by
  ext a b
  · simp only [Subgraph.map_verts, Subgraph.verts_top, Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e.symm x).property, fun ha ↦ ⟨e ⟨a, ha⟩, by simp⟩⟩
  · simp only [Subgraph.map_adj, Relation.Map, Subgraph.top_adj]
    constructor
    · rintro ⟨x, y, hxy, rfl, rfl⟩
      exact (e.symm.map_adj_iff.mpr hxy)
    · intro hab
      refine ⟨e ⟨a, H.edge_vert hab⟩, e ⟨b, H.edge_vert hab.symm⟩, ?_, by simp, by simp⟩
      simpa using (e.map_adj_iff.mpr (show H.coe.Adj ⟨a, H.edge_vert hab⟩
        ⟨b, H.edge_vert hab.symm⟩ from hab))

/-- The subgraph traced by any simple path in `G` is a path subgraph. -/
theorem IsPathSubgraph.of_isPath {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    IsPathSubgraph G p.toSubgraph := by
  classical
  exact ⟨p.length, ⟨hp.pathGraphIsoToSubgraph.symm⟩⟩

/-- A subgraph `H` of `G` is a path subgraph if and only if `H = p.toSubgraph` for some simple
path `p` in `G`. -/
theorem isPathSubgraph_iff_exists_isPath {H : G.Subgraph} :
    IsPathSubgraph G H ↔ ∃ u v : V, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph := by
  refine ⟨?_, ?_⟩
  · rintro ⟨n, ⟨e⟩⟩
    let q := (canonicalPathWalkPrefix n n le_rfl).map (H.hom.comp e.symm.toHom)
    have hq_path : q.IsPath :=
      (isPath_canonicalPathWalkPrefix n n le_rfl).map (H.hom_injective.comp e.symm.injective)
    refine ⟨_, _, q, hq_path, ?_⟩
    rw [Walk.toSubgraph_map, toSubgraph_canonicalPathWalk]
    exact (subgraph_map_comp_top_eq H e).symm
  · rintro ⟨u, v, p, hp, rfl⟩
    exact IsPathSubgraph.of_isPath hp

/-- Every single-vertex subgraph `G.singletonSubgraph v` is a path subgraph. -/
lemma isPathSubgraph_singletonSubgraph (v : V) : IsPathSubgraph G (G.singletonSubgraph v) := by
  simpa using IsPathSubgraph.of_isPath (Walk.IsPath.nil (G := G) (u := v))

/-- Every single-vertex subgraph `G.singletonSubgraph v` is a degenerate cycle subgraph. -/
lemma isDegenerateCycleSubgraph_singletonSubgraph (v : V) :
    IsDegenerateCycleSubgraph G (G.singletonSubgraph v) := by
  refine ⟨0, ⟨⟨⟨fun _ ↦ 0, fun _ ↦ ⟨v, rfl⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨x, hx⟩; exact Subtype.ext (Set.mem_singleton_iff.mp hx).symm
  · intro x; exact (Fin.eq_zero x).symm
  · intro a b; simp

/-- Every single-edge subgraph `G.subgraphOfAdj hadj` is a degenerate cycle subgraph. -/
lemma isDegenerateCycleSubgraph_subgraphOfAdj {u v : V} (hadj : G.Adj u v) :
    IsDegenerateCycleSubgraph G (G.subgraphOfAdj hadj) := by
  classical
  refine ⟨1, ⟨⟨⟨fun x ↦ if x.val = u then 0 else 1,
    fun i ↦ if i = 0 then ⟨u, by simp⟩ else ⟨v, by simp⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨x, hx⟩
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · simp
    · simp [hadj.ne.symm]
  · intro i
    fin_cases i <;> simp [hadj.ne.symm]
  · intro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [hadj.ne, hadj.ne.symm, cycleGraph_two_eq_top]

/-- Every simple cycle `c : G.Walk u u` traces a degenerate cycle subgraph. -/
theorem IsDegenerateCycleSubgraph.of_isCycle {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    IsDegenerateCycleSubgraph G c.toSubgraph := by
  classical
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hinj : Function.Injective (fun i : Fin c.length ↦ c.getVert i.val) := by
    intro i j hij
    exact Fin.ext (hc.getVert_injOn' i.isLt j.isLt hij)
  have hsurj : ∀ w ∈ c.toSubgraph.verts, ∃ i : Fin c.length, c.getVert i.val = w := by
    intro w hw
    rw [Walk.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hw
    obtain ⟨k, rfl, hk⟩ := hw
    rcases lt_or_eq_of_le hk with hlt | rfl
    · exact ⟨⟨k, hlt⟩, rfl⟩
    · exact ⟨⟨0, by omega⟩, by simp [Walk.getVert_length]⟩
  let toFun : Fin c.length → c.toSubgraph.verts :=
    fun i ↦ ⟨c.getVert i.val, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.val)⟩
  have hbij : Function.Bijective toFun :=
    ⟨fun i j h ↦ hinj (congrArg Subtype.val h),
     fun ⟨w, hw⟩ ↦ let ⟨i, hi⟩ := hsurj w hw; ⟨i, Subtype.ext hi⟩⟩
  let eqv := Equiv.ofBijective toFun hbij
  have : NeZero c.length := ⟨by omega⟩
  have hget_succ : ∀ x : Fin c.length,
      c.getVert (x.val + 1) = c.getVert (x + 1 : Fin c.length).val := by
    intro x
    by_cases hx : x.val + 1 < c.length
    · have hval : (x + 1 : Fin c.length).val = x.val + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hx]
      rw [hval]
    · have hxeq : x.val + 1 = c.length := by have := x.isLt; omega
      have hval : (x + 1 : Fin c.length).val = 0 := by
        simp [Fin.val_add, hxeq]
      rw [hxeq, hval, Walk.getVert_length, Walk.getVert_zero]
  have hiso : cycleGraph c.length ≃g c.toSubgraph.coe :=
    { toEquiv := eqv
      map_rel_iff' := fun {i j} ↦ by
        simp only [eqv, Equiv.ofBijective_apply, toFun, Subgraph.coe_adj,
          Walk.adj_toSubgraph_iff_mem_edges, Walk.mk_mem_edges_iff_exists]
        constructor
        · rintro ⟨k, hk, hk_eq⟩
          let kf : Fin c.length := ⟨k, hk⟩
          change s(c.getVert kf.val, c.getVert (kf.val + 1)) =
            s(c.getVert i.val, c.getVert j.val) at hk_eq
          rw [hget_succ kf, Sym2.eq_iff] at hk_eq
          rcases hk_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain rfl : kf = i := hinj h1
            obtain rfl : kf + 1 = j := hinj h2
            exact _root_.TauCeti.cycleGraph_adj_add_one h3 kf
          · obtain rfl : kf = j := hinj h1
            obtain rfl : kf + 1 = i := hinj h2
            exact (_root_.TauCeti.cycleGraph_adj_add_one h3 kf).symm
        · intro hadj
          rcases _root_.TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
          · exact ⟨i.val, i.isLt, by rw [hget_succ i]⟩
          · exact ⟨j.val, j.isLt, by rw [hget_succ j, Sym2.eq_swap]⟩ }
  exact ⟨c.length - 1, ⟨Nat.sub_add_cancel (by omega : 1 ≤ c.length) ▸ hiso.symm⟩⟩

private lemma toSubgraph_cycleGraph_cycle (k : ℕ) : (cycleGraph.cycle k).toSubgraph = ⊤ := by
  ext a b
  · simp [cycleGraph.mem_support_cycle]
  · simp only [Walk.adj_toSubgraph_iff_mem_edges, Subgraph.top_adj]
    refine ⟨fun h ↦ (cycleGraph.cycle k).edges_subset_edgeSet h, fun hadj ↦ ?_⟩
    have hlen : (cycleGraph.cycle k).length = k + 3 := cycleGraph.length_cycle
    rcases _root_.TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · rw [Walk.mk_mem_edges_iff_exists]
      refine ⟨k + 3 - (a.val + 1), by omega, ?_⟩
      have ha : a.val < k + 3 := a.isLt
      have h1 : (cycleGraph.cycle k).getVert (k + 3 - (a.val + 1)) = a + 1 := by
        rw [cycleGraph.getVert_cycle (by omega)]
        apply Fin.ext; dsimp
        rw [Fin.val_add, Fin.val_one, show k + 3 - (k + 3 - (a.val + 1)) = a.val + 1 by omega]
      have h2 : (cycleGraph.cycle k).getVert (k + 3 - (a.val + 1) + 1) = a := by
        rw [cycleGraph.getVert_cycle (by omega)]
        apply Fin.ext; dsimp
        rw [show k + 3 - (k + 3 - (a.val + 1) + 1) = a.val by omega, Nat.mod_eq_of_lt ha]
      rw [h1, h2, Sym2.eq_swap]
    · rw [Walk.mk_mem_edges_iff_exists]
      refine ⟨k + 3 - (b.val + 1), by omega, ?_⟩
      have hb : b.val < k + 3 := b.isLt
      have h1 : (cycleGraph.cycle k).getVert (k + 3 - (b.val + 1)) = b + 1 := by
        rw [cycleGraph.getVert_cycle (by omega)]
        apply Fin.ext; dsimp
        rw [Fin.val_add, Fin.val_one, show k + 3 - (k + 3 - (b.val + 1)) = b.val + 1 by omega]
      have h2 : (cycleGraph.cycle k).getVert (k + 3 - (b.val + 1) + 1) = b := by
        rw [cycleGraph.getVert_cycle (by omega)]
        apply Fin.ext; dsimp
        rw [show k + 3 - (k + 3 - (b.val + 1) + 1) = b.val by omega, Nat.mod_eq_of_lt hb]
      rw [h1, h2]

/-- Characterization of degenerate cycle subgraphs as single-vertex subgraphs, single-edge
subgraphs, or subgraphs traced by simple cycles. -/
theorem isDegenerateCycleSubgraph_iff_singleton_or_adj_or_isCycle {H : G.Subgraph} :
    IsDegenerateCycleSubgraph G H ↔
      (∃ v : V, H = G.singletonSubgraph v) ∨
      (∃ u v : V, ∃ h : G.Adj u v, H = G.subgraphOfAdj h) ∨
      (∃ u : V, ∃ c : G.Walk u u, c.IsCycle ∧ H = c.toSubgraph) := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    rcases n with _ | _ | k
    · refine Or.inl ⟨(e.symm 0).val, ?_⟩
      ext x y
      · simp only [singletonSubgraph_verts, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ (e.symm 0).property⟩
        have h0 : e ⟨x, hx⟩ = 0 := Fin.eq_zero _
        have h1 : e.symm (e ⟨x, hx⟩) = e.symm 0 := congrArg e.symm h0
        rw [e.symm_apply_apply] at h1
        exact congrArg Subtype.val h1
      · simp only [singletonSubgraph_adj, Pi.bot_apply, Prop.bot_eq_false, iff_false]
        intro hxy
        exact cycleGraph_one_adj (e.map_adj_iff.mpr (show H.coe.Adj ⟨x, H.edge_vert hxy⟩
          ⟨y, H.edge_vert hxy.symm⟩ from hxy))
    · let u : V := (e.symm 0).val
      let v : V := (e.symm 1).val
      have huv_coe : H.coe.Adj (e.symm 0) (e.symm 1) :=
        e.symm.map_adj_iff.mpr (by decide)
      have huv : G.Adj u v := H.adj_sub huv_coe
      refine Or.inr (Or.inl ⟨u, v, huv, ?_⟩)
      ext x y
      · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, ?_⟩
        · match hxe : e ⟨x, hx⟩ with
          | ⟨0, _⟩ => left; exact congrArg Subtype.val ((e.symm_apply_eq).mpr hxe.symm).symm
          | ⟨1, _⟩ => right; exact congrArg Subtype.val ((e.symm_apply_eq).mpr hxe.symm).symm
        · rintro (rfl | rfl); exacts [(e.symm 0).property, (e.symm 1).property]
      · simp only [subgraphOfAdj_adj, Sym2.eq_iff]
        constructor
        · intro hxy
          have hadj : (cycleGraph 2).Adj (e ⟨x, H.edge_vert hxy⟩) (e ⟨y, H.edge_vert hxy.symm⟩) :=
            e.map_adj_iff.mpr hxy
          have hne := (cycleGraph 2).ne_of_adj hadj
          match hx : e ⟨x, H.edge_vert hxy⟩, hy : e ⟨y, H.edge_vert hxy.symm⟩ with
          | ⟨0, _⟩, ⟨0, _⟩ => exact absurd (hx.trans hy.symm) hne
          | ⟨0, _⟩, ⟨1, _⟩ =>
            left
            exact ⟨congrArg Subtype.val ((e.symm_apply_eq).mpr hx.symm),
              congrArg Subtype.val ((e.symm_apply_eq).mpr hy.symm)⟩
          | ⟨1, _⟩, ⟨0, _⟩ =>
            right
            exact ⟨congrArg Subtype.val ((e.symm_apply_eq).mpr hy.symm),
              congrArg Subtype.val ((e.symm_apply_eq).mpr hx.symm)⟩
          | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (hx.trans hy.symm) hne
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact huv_coe
          · exact huv_coe.symm
    · let c := (cycleGraph.cycle k).map (H.hom.comp e.symm.toHom)
      have hc : c.IsCycle :=
        cycleGraph.isCycle_cycle.map (H.hom_injective.comp e.symm.injective)
      refine Or.inr (Or.inr ⟨_, c, hc, ?_⟩)
      rw [Walk.toSubgraph_map, toSubgraph_cycleGraph_cycle]
      exact (subgraph_map_comp_top_eq H e).symm
  · rintro (⟨v, rfl⟩ | ⟨u, v, h, rfl⟩ | ⟨u, c, hc, rfl⟩)
    · exact isDegenerateCycleSubgraph_singletonSubgraph v
    · exact isDegenerateCycleSubgraph_subgraphOfAdj h
    · exact IsDegenerateCycleSubgraph.of_isCycle hc

end PathAndCycleCovers

end PaperLib.SimpleGraph
