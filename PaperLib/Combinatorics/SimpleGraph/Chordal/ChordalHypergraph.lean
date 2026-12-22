module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.SimpleGraph.MinimalSeparator

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Clique Hypergraphs, Separator Hypergraphs, and Strictly Chordal Graphs

This module connects maximal cliques, minimal vertex separators, junction trees (clique trees), and
split partitions of simple graphs to their canonical set-based hypergraph representations:

1. **Hypergraph representations and strictly chordal graphs**:
   `PaperLib.SimpleGraph.cliqueHypergraph`, `PaperLib.SimpleGraph.separatorHypergraph`,
   `PaperLib.SimpleGraph.splitHypergraph`, and `PaperLib.SimpleGraph.IsStrictlyChordal`, with
   vertex/hyperedge characterizations and isomorphism invariance.
2. **Blair–Peyton edge-separator bijection and Buneman strict containment**: minimal vertex
   separators of a finite chordal graph coincide with edge intersections `bag a ∩ bag b` along any
   junction tree, every minimal separator is strictly contained in at least two distinct maximal
   cliques, and on connected chordal graphs minimal separators are nonempty with complete-graph
   vanishing criteria and clique-incidence properties.
3. **Clique-hypergraph recovery, split neighborhood inclusions, and benchmarks**: recovery of `G`
   as `(cliqueHypergraph G).primalGraph`, the induced equivalence on finite chordal graphs,
   subhypergraph and hyperedge-equality relations between `separatorHypergraph G` and
   `splitHypergraph G`, non-injectivity/inequality counterexamples on `Fin 4`, and positive/negative
   `IsStrictlyChordal` benchmarks on `pathGraph n`, `diamondGraph`, `cycleGraph 4`, and `Fin 5`.

## Main declarations

- `PaperLib.SimpleGraph.cliqueHypergraph`, `PaperLib.SimpleGraph.separatorHypergraph`,
  `PaperLib.SimpleGraph.splitHypergraph`, `PaperLib.SimpleGraph.IsStrictlyChordal`,
  `PaperLib.SimpleGraph.Iso.isStrictlyChordal_iff`
- `PaperLib.SimpleGraph.IsJunctionTree.isMinimalSeparator_inter_of_adj`,
  `PaperLib.SimpleGraph.IsJunctionTree.isMinimalSeparator_iff_exists_adj_inter_eq`,
  `PaperLib.SimpleGraph.IsChordal.exists_two_maximal_isClique_ssubset_of_isMinimalSeparator`
- `PaperLib.SimpleGraph.IsChordal.nonempty_of_isMinimalSeparator`,
  `PaperLib.SimpleGraph.IsChordal.hasNonemptyEdges_separatorHypergraph`,
  `PaperLib.SimpleGraph.IsChordal.separatorHypergraph_edgeSet_eq_empty_iff_eq_top`,
  `PaperLib.SimpleGraph.IsChordal.separatorHypergraph_vertexSet_eq_empty_iff_eq_top`,
  `PaperLib.SimpleGraph.IsChordal.exists_isMinimalSeparator_subset_of_maximal_isClique`,
  `PaperLib.SimpleGraph.IsChordal.exists_ne_isMinimalSeparator_subset_maximal_isClique`
- `PaperLib.SimpleGraph.primalGraph_cliqueHypergraph`,
  `PaperLib.SimpleGraph.cliqueHypergraph_injective`,
  `PaperLib.SimpleGraph.chordalCliqueHypergraphEquiv`,
  `PaperLib.SimpleGraph.exists_connected_isChordal_cliqueHypergraph_ne_separatorHypergraph_eq`
- `PaperLib.SimpleGraph.IsSplitPartition.exists_eq_neighborSet_of_isMinimalSeparator`,
  `PaperLib.SimpleGraph.IsSplitPartition.isSubhypergraph_separatorHypergraph_splitHypergraph`,
  `PaperLib.SimpleGraph.IsSplitPartition.separatorHypergraph_edgeSet_eq_of_maximal_isClique`,
  `PaperLib.SimpleGraph.exists_splitGraph_maximal_isClique_separatorHypergraph_ne_splitHypergraph`
- `PaperLib.SimpleGraph.isStrictlyChordal_pathGraph`,
  `PaperLib.SimpleGraph.isStrictlyChordal_diamondGraph`,
  `PaperLib.SimpleGraph.not_isStrictlyChordal_cycleGraph_four`,
  `PaperLib.SimpleGraph.exists_connected_isChordal_not_isStrictlyChordal`

## References

* Mohammed Lalou, Nader Mbarek, Abdallah Skender, Olivier Togni, *On Hypergraph Colorings and
  Completely Independent Spanning Trees in Chordal Graphs*, arXiv:2610.08042 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Hypergraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Hypergraph representations and strictly chordal graphs -/

section HypergraphRepresentations

variable {V : Type*}

/-- The *clique hypergraph* of a simple graph `G`: the spanning hypergraph on `V` whose hyperedges
are the inclusion-maximal cliques of `G`. -/
@[expose]
def cliqueHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {C : Set V | Maximal G.IsClique C}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

/-- Definitional unfolding of `PaperLib.SimpleGraph.cliqueHypergraph`. -/
lemma cliqueHypergraph_def (G : SimpleGraph V) :
    cliqueHypergraph G =
      { vertexSet := Set.univ
        edgeSet := {C : Set V | Maximal G.IsClique C}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

/-- The vertex set of `cliqueHypergraph G` is `Set.univ`. -/
@[simp]
theorem cliqueHypergraph_vertexSet (G : SimpleGraph V) :
    V(cliqueHypergraph G) = Set.univ := rfl

/-- The hyperedge set of `cliqueHypergraph G` consists of all inclusion-maximal cliques of `G`. -/
@[simp]
theorem cliqueHypergraph_edgeSet (G : SimpleGraph V) :
    E(cliqueHypergraph G) = {C : Set V | Maximal G.IsClique C} := rfl

/-- Membership characterization for hyperedges of `cliqueHypergraph G`. -/
@[simp, grind =]
theorem mem_cliqueHypergraph_edgeSet_iff {G : SimpleGraph V} {C : Set V} :
    C ∈ E(cliqueHypergraph G) ↔ Maximal G.IsClique C := Iff.rfl

/-- The *separator hypergraph* of a simple graph `G`: the hypergraph whose hyperedges are the
minimal vertex separators of `G` and whose vertex set is their union. -/
@[expose]
def separatorHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := ⋃₀ {S : Set V | G.IsMinimalSeparator S}
  edgeSet := {S : Set V | G.IsMinimalSeparator S}
  subset_vertexSet_of_mem_edgeSet' _ hS := Set.subset_sUnion_of_mem hS

/-- Definitional unfolding of `PaperLib.SimpleGraph.separatorHypergraph`. -/
lemma separatorHypergraph_def (G : SimpleGraph V) :
    separatorHypergraph G =
      { vertexSet := ⋃₀ {S : Set V | G.IsMinimalSeparator S}
        edgeSet := {S : Set V | G.IsMinimalSeparator S}
        subset_vertexSet_of_mem_edgeSet' := fun _ hS ↦ Set.subset_sUnion_of_mem hS } := rfl

/-- The vertex set of `separatorHypergraph G` is the union of all minimal vertex separators of
`G`. -/
@[simp]
theorem separatorHypergraph_vertexSet (G : SimpleGraph V) :
    V(separatorHypergraph G) = ⋃₀ {S : Set V | G.IsMinimalSeparator S} := rfl

/-- The hyperedge set of `separatorHypergraph G` consists of all minimal vertex separators of
`G`. -/
@[simp]
theorem separatorHypergraph_edgeSet (G : SimpleGraph V) :
    E(separatorHypergraph G) = {S : Set V | G.IsMinimalSeparator S} := rfl

-- `@[simp]` omitted on `mem_separatorHypergraph_{edgeSet,vertexSet}_iff` so
-- `separatorHypergraph_{edgeSet,vertexSet}` stay in `simpNF` with `isMinimalSeparator_iff`.
/-- Membership characterization for hyperedges of `separatorHypergraph G`. -/
@[grind =]
theorem mem_separatorHypergraph_edgeSet_iff {G : SimpleGraph V} {S : Set V} :
    S ∈ E(separatorHypergraph G) ↔ G.IsMinimalSeparator S := Iff.rfl

/-- A vertex `v` belongs to `V(separatorHypergraph G)` if and only if `v` belongs to some minimal
vertex separator of `G`. -/
@[grind =]
theorem mem_separatorHypergraph_vertexSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ V(separatorHypergraph G) ↔ ∃ S : Set V, G.IsMinimalSeparator S ∧ v ∈ S := by
  simp [separatorHypergraph_def]

/-- The *split neighborhood hypergraph* associated to a split partition `(D, I)` of `G`: vertex set
`D` and hyperedge set `{N_G(x) | x ∈ I}`. -/
@[expose]
def splitHypergraph (G : SimpleGraph V) (D I : Set V) (h : G.IsSplitPartition D I) :
    Hypergraph V where
  vertexSet := D
  edgeSet := {S : Set V | ∃ x ∈ I, G.neighborSet x = S}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨x, hxI, rfl⟩ y hxy
    exact (h.mem_or_mem y).resolve_right fun hyI ↦
      h.isIndepSet hxI hyI (G.ne_of_adj hxy) hxy

/-- Definitional unfolding of `PaperLib.SimpleGraph.splitHypergraph`. -/
lemma splitHypergraph_def (G : SimpleGraph V) (D I : Set V) (h : G.IsSplitPartition D I) :
    splitHypergraph G D I h =
      { vertexSet := D
        edgeSet := {S : Set V | ∃ x ∈ I, G.neighborSet x = S}
        subset_vertexSet_of_mem_edgeSet' :=
          (splitHypergraph G D I h).subset_vertexSet_of_mem_edgeSet' } := rfl

/-- The vertex set of `splitHypergraph G D I h` is `D`. -/
@[simp]
theorem splitHypergraph_vertexSet (G : SimpleGraph V) (D I : Set V) (h : G.IsSplitPartition D I) :
    V(splitHypergraph G D I h) = D := rfl

/-- The hyperedge set of `splitHypergraph G D I h` consists of the open neighborhoods of vertices in
`I`. -/
@[simp]
theorem splitHypergraph_edgeSet (G : SimpleGraph V) (D I : Set V) (h : G.IsSplitPartition D I) :
    E(splitHypergraph G D I h) = {S : Set V | ∃ x ∈ I, G.neighborSet x = S} := rfl

/-- Membership characterization for hyperedges of `splitHypergraph G D I h`. -/
@[grind =]
theorem mem_splitHypergraph_edgeSet_iff {G : SimpleGraph V} {D I : Set V}
    {h : G.IsSplitPartition D I} {S : Set V} :
    S ∈ E(splitHypergraph G D I h) ↔ ∃ x ∈ I, G.neighborSet x = S := Iff.rfl

/-- A simple graph `G` is *strictly chordal* if `G` is chordal and distinct minimal vertex
separators of `G` are pairwise disjoint. -/
@[expose]
def IsStrictlyChordal (G : SimpleGraph V) : Prop :=
  G.IsChordal ∧ {S : Set V | G.IsMinimalSeparator S}.Pairwise Disjoint

/-- Definitional expansion of `PaperLib.SimpleGraph.IsStrictlyChordal`. -/
lemma isStrictlyChordal_def (G : SimpleGraph V) :
    IsStrictlyChordal G =
      (G.IsChordal ∧ {S : Set V | G.IsMinimalSeparator S}.Pairwise Disjoint) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsStrictlyChordal`. -/
@[grind =]
theorem isStrictlyChordal_iff {G : SimpleGraph V} :
    IsStrictlyChordal G ↔
      G.IsChordal ∧ {S : Set V | G.IsMinimalSeparator S}.Pairwise Disjoint := Iff.rfl

/-- Every strictly chordal graph is chordal. -/
theorem IsStrictlyChordal.isChordal {G : SimpleGraph V} (h : IsStrictlyChordal G) :
    G.IsChordal := h.1

/-- Distinct minimal vertex separators of a strictly chordal graph are pairwise disjoint. -/
theorem IsStrictlyChordal.pairwise_disjoint {G : SimpleGraph V} (h : IsStrictlyChordal G) :
    {S : Set V | G.IsMinimalSeparator S}.Pairwise Disjoint := h.2

private lemma Iso.isStrictlyChordal_imp {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (h : IsStrictlyChordal G) : IsStrictlyChordal H := by
  refine ⟨f.isChordal_iff.mp h.isChordal, fun S₁ hS₁ S₂ hS₂ hne ↦ ?_⟩
  have h₁ : G.IsMinimalSeparator (f.symm '' S₁) := f.symm.isMinimalSeparator_iff.mpr hS₁
  have h₂ : G.IsMinimalSeparator (f.symm '' S₂) := f.symm.isMinimalSeparator_iff.mpr hS₂
  have hdisj := h.pairwise_disjoint h₁ h₂ ((Set.image_injective.mpr f.symm.injective).ne hne)
  exact Set.disjoint_left.mpr fun y hy₁ hy₂ ↦
    Set.disjoint_left.mp hdisj ⟨y, hy₁, rfl⟩ ⟨y, hy₂, rfl⟩

/-- Strict chordality is invariant under graph isomorphism. -/
theorem Iso.isStrictlyChordal_iff {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsStrictlyChordal G ↔ IsStrictlyChordal H :=
  ⟨Iso.isStrictlyChordal_imp e, Iso.isStrictlyChordal_imp e.symm⟩

/-- The complete graph `⊤` on any vertex type is strictly chordal. -/
@[simp]
theorem isStrictlyChordal_top : IsStrictlyChordal (⊤ : SimpleGraph V) := by
  refine ⟨isChordal_top, fun S hS _ _ _ ↦ ?_⟩
  exfalso
  obtain ⟨u, v, hmin⟩ := isMinimalSeparator_iff.mp hS
  exact hmin.1.not_adj ((top_adj u v).mpr hmin.1.ne)

/-- The edgeless graph `⊥` on any vertex type is strictly chordal. -/
@[simp]
theorem isStrictlyChordal_bot : IsStrictlyChordal (⊥ : SimpleGraph V) := by
  have eq_empty {S : Set V} (hS : (⊥ : SimpleGraph V).IsMinimalSeparator S) : S = ∅ := by
    obtain ⟨u, v, hmin⟩ := isMinimalSeparator_iff.mp hS
    have hemp : (⊥ : SimpleGraph V).IsVertexSep u v ∅ := by
      refine isVertexSep_iff.mpr ⟨Set.notMem_empty u, Set.notMem_empty v, fun p ↦ ?_⟩
      cases p with
      | nil => exact (hmin.1.ne rfl).elim
      | cons hadj _ => exact hadj.elim
    exact (hmin.2 (Set.empty_subset S) hemp).symm
  exact ⟨isChordal_bot, fun S₁ h₁ S₂ h₂ hne ↦ (hne ((eq_empty h₁).trans (eq_empty h₂).symm)).elim⟩

end HypergraphRepresentations

/-! ### 2. Blair–Peyton edge-separator bijection and Buneman strict containment -/

section BlairPeytonAndBuneman

private lemma exists_adj_mem_notMem_of_walk_local {W : Type*} {H : SimpleGraph W} {S : Set W}
    {a b : W} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x y : W, H.Adj x y ∧ x ∈ S ∧ y ∉ S ∧ x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj q ih =>
    by_cases hv : v ∈ S
    · obtain ⟨x, y, hxy, hxS, hyS, hx, hy⟩ := ih hv hb
      exact ⟨x, y, hxy, hxS, hyS, List.mem_cons_of_mem u hx, List.mem_cons_of_mem u hy⟩
    · exact ⟨u, v, hadj, ha, hv, List.mem_cons_self, List.mem_cons_of_mem u q.start_mem_support⟩

private lemma eq_of_adj_sector_notMem_local {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {a b x y : I} (hab : T.Adj a b) (hxy : T.Adj x y) (hx : x ∈ hT.sector a b)
    (hy : y ∉ hT.sector a b) : x = b ∧ y = a := by
  have hchild_ab : hT.IsChild a a b := ⟨hab, hT.isAncestor_root a b⟩
  rcases (hT.adj_iff_isChild_or_isChild (o := a)).mp hxy with hchild | hpar
  · exact (hy (hT.isAncestor_trans hx hchild.isAncestor)).elim
  · have hxa : x ≠ a := fun heq ↦ hT.notMem_sector_of_isChild hchild_ab (heq ▸ hx)
    have hparent : hT.treeParent a x = y := hT.isAncestor_treeParent_of_isChild hpar
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hxa).mp hx with rfl | hanc
    · exact ⟨rfl, hpar.unique_parent hchild_ab⟩
    · exact (hy (hparent ▸ hanc)).elim

private lemma mem_inter_of_mem_sector_of_notMem_sector_local {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {bag : I → Set V} (hTD : G.IsTreeDecomposition T bag)
    {a b t₁ t₂ : I} (hab : T.Adj a b) (ht₁ : t₁ ∈ hTD.isTree.sector a b)
    (ht₂ : t₂ ∉ hTD.isTree.sector a b) {z : V} (hz₁ : z ∈ bag t₁) (hz₂ : z ∈ bag t₂) :
    z ∈ bag a ∩ bag b := by
  obtain ⟨p⟩ := hTD.preconnected_fiber z ⟨t₁, hz₁⟩ ⟨t₂, hz₂⟩
  obtain ⟨x, y, hxy, hxS, hyS, -, -⟩ :=
    exists_adj_mem_notMem_of_walk_local
      (S := {t : {t : I | z ∈ bag t} | t.val ∈ hTD.isTree.sector a b}) p ht₁ ht₂
  obtain ⟨hxb, hya⟩ := eq_of_adj_sector_notMem_local hTD.isTree hab hxy hxS hyS
  exact ⟨hya ▸ y.property, hxb ▸ x.property⟩

/-- **Blair–Peyton Edge-Separator Sufficiency**: for every edge `a ~ b` of a junction tree
`(T, bag)` of `G`, the bag intersection `bag a ∩ bag b` is a minimal vertex separator of `G`. -/
theorem IsJunctionTree.isMinimalSeparator_inter_of_adj {V I : Type*} {G : SimpleGraph V}
    {T : SimpleGraph I} {bag : I → Set V} (hJT : G.IsJunctionTree T bag) {a b : I}
    (hab : T.Adj a b) : G.IsMinimalSeparator (bag a ∩ bag b) := by
  have hbag_ne : bag a ≠ bag b := hJT.bag_injective.ne hab.ne
  have hnot_ab : ¬ bag a ⊆ bag b := fun hsub ↦
    hbag_ne (Set.Subset.antisymm hsub ((hJT.bag_maximal_isClique a).le_of_ge
      (hJT.bag_isClique b) hsub))
  have hnot_ba : ¬ bag b ⊆ bag a := fun hsub ↦
    hbag_ne (Set.Subset.antisymm ((hJT.bag_maximal_isClique b).le_of_ge
      (hJT.bag_isClique a) hsub) hsub)
  obtain ⟨u, hua, hub⟩ := Set.not_subset.mp hnot_ab
  obtain ⟨v, hvb, hva⟩ := Set.not_subset.mp hnot_ba
  let S : Set V := bag a ∩ bag b
  have huS : u ∉ S := fun h ↦ hub h.2
  have hvS : v ∉ S := fun h ↦ hva h.1
  let A : Set I := hJT.isTree.sector a b
  have haA : a ∉ A :=
    hJT.isTree.notMem_sector_of_isChild ⟨hab, hJT.isTree.isAncestor_root a b⟩
  have hbA : b ∈ A := hJT.isTree.self_mem_sector a b
  let U : Set V := {z : V | ∃ t ∈ A, z ∈ bag t}
  have hvU : v ∈ U := ⟨b, hbA, hvb⟩
  have huU : u ∉ U := fun ⟨t, htA, hut⟩ ↦
    huS (mem_inter_of_mem_sector_of_notMem_sector_local hJT.isTreeDecomposition hab htA haA hut hua)
  have hsep : G.IsVertexSep u v S := by
    refine isVertexSep_iff.mpr ⟨huS, hvS, fun p ↦ ?_⟩
    obtain ⟨x, y, hxy, hxU, hyU, hx_supp, -⟩ :=
      exists_adj_mem_notMem_of_walk_local p.reverse hvU huU
    obtain ⟨t, htx, hty⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hxy
    have htA : t ∉ A := fun ht ↦ hyU ⟨t, ht, hty⟩
    obtain ⟨t₁, ht₁A, hxt₁⟩ := hxU
    exact ⟨x, (Walk.support_reverse p ▸ List.mem_reverse).mp hx_supp,
      mem_inter_of_mem_sector_of_notMem_sector_local hJT.isTreeDecomposition hab ht₁A htA hxt₁ htx⟩
  refine isMinimalSeparator_iff.mpr ⟨u, v, isMinVertexSep_iff.mpr ⟨hsep, fun S' hS' hsep' ↦ ?_⟩⟩
  refine Set.Subset.antisymm hS' fun s hs ↦ ?_
  have hus : G.Adj u s := hJT.bag_isClique a hua hs.1 (fun h ↦ hub (h ▸ hs.2))
  have hsv : G.Adj s v := hJT.bag_isClique b hs.2 hvb (fun h ↦ hva (h ▸ hs.1))
  obtain ⟨z, hz, hzS'⟩ := hsep'.2.2 (.cons hus (.cons hsv .nil))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (hsep'.1 hzS').elim
  · exact hzS'
  · exact (hsep'.2.1 hzS').elim

private lemma exists_bag_superset_and_inter_nonempty {V I : Type*} [Finite V]
    {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hTD : G.IsTreeDecomposition T bag) {S C : Set V} (hScl : G.IsClique S)
    (hC : G.IsFullComponentOf S C) : ∃ i : I, S ⊆ bag i ∧ (bag i ∩ C).Nonempty := by
  obtain ⟨_, hC_conn, _, hC_full⟩ := isFullComponentOf_iff.mp hC
  let F : Option S → Set I
    | none => bagFiber bag C
    | some s => {t : I | s.val ∈ bag t}
  have hpre : ∀ o : Option S, (T.induce (F o)).Preconnected
    | none => hTD.preconnected_bagFiber hC_conn.preconnected
    | some s => hTD.preconnected_fiber s.val
  have hinter : ∀ o₁ o₂ : Option S, (F o₁ ∩ F o₂).Nonempty := by
    rintro (_ | s₁) (_ | s₂)
    · obtain ⟨t, ht⟩ := hTD.bagFiber_nonempty hC.nonempty
      exact ⟨t, ht, ht⟩
    · obtain ⟨_, x, hxC, hxs⟩ :=
        (G.mem_externalNeighborSet_iff).mp (isFullTo_iff.mp hC_full s₂.property)
      obtain ⟨t, htx, hts⟩ := hTD.exists_bag_of_adj hxs
      exact ⟨t, mem_bagFiber_iff.mpr ⟨x, htx, hxC⟩, hts⟩
    · obtain ⟨_, x, hxC, hxs⟩ :=
        (G.mem_externalNeighborSet_iff).mp (isFullTo_iff.mp hC_full s₁.property)
      obtain ⟨t, htx, hts⟩ := hTD.exists_bag_of_adj hxs
      exact ⟨t, hts, mem_bagFiber_iff.mpr ⟨x, htx, hxC⟩⟩
    · by_cases heq : s₁.val = s₂.val
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex s₁.val
        exact ⟨t, ht, (Subtype.ext heq : s₁ = s₂) ▸ ht⟩
      · obtain ⟨t, ht₁, ht₂⟩ := hTD.exists_bag_of_adj (hScl s₁.property s₂.property heq)
        exact ⟨t, ht₁, ht₂⟩
  obtain ⟨i, hi⟩ := hTD.isTree.iInter_nonempty_of_preconnected hpre hinter
  exact ⟨i, fun s hs ↦ Set.mem_iInter.mp hi (some ⟨s, hs⟩),
    mem_bagFiber_iff.mp (Set.mem_iInter.mp hi none)⟩

private lemma exists_edge_mem_notMem {I : Type*} {T : SimpleGraph I} {P : Set I}
    {x y : I} (p : T.Walk x y) (hx : x ∈ P) (hy : y ∉ P) :
    ∃ a b : I, s(a, b) ∈ p.edges ∧ a ∈ P ∧ b ∉ P := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u v _ huv q ih =>
    by_cases hv : v ∈ P
    · obtain ⟨a, b, hab, ha, hb⟩ := ih hv hy
      exact ⟨a, b, List.mem_cons_of_mem _ hab, ha, hb⟩
    · exact ⟨u, v, List.mem_cons_self, hx, hv⟩

/-- **Blair–Peyton Edge-Separator Characterization**: in a finite chordal graph `G` with junction
tree `(T, bag)`, a subset `S ⊆ V` is a minimal vertex separator of `G` if and only if `S` equals
`bag a ∩ bag b` for some edge `a ~ b` of `T`. -/
theorem IsJunctionTree.isMinimalSeparator_iff_exists_adj_inter_eq {V I : Type*} [Finite V]
    [Finite I] {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}
    (hJT : G.IsJunctionTree T bag) {S : Set V} :
    G.IsMinimalSeparator S ↔ ∃ a b : I, T.Adj a b ∧ bag a ∩ bag b = S := by
  refine ⟨fun hS ↦ ?_,
    fun ⟨a, b, hab, hEq⟩ ↦ hEq ▸ IsJunctionTree.isMinimalSeparator_inter_of_adj hJT hab⟩
  classical
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨u, v, hmin⟩ := isMinimalSeparator_iff.mp hS
  have hScl : G.IsClique S := hJT.isChordal.isClique_of_isMinVertexSep hmin
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ := isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS
  obtain ⟨i₁, hSi₁, hi₁C₁⟩ :=
    exists_bag_superset_and_inter_nonempty hJT.isTreeDecomposition hScl hC₁
  obtain ⟨i₂, hSi₂, hi₂C₂⟩ :=
    exists_bag_superset_and_inter_nonempty hJT.isTreeDecomposition hScl hC₂
  let P : Finset I := Finset.univ.filter fun t : I ↦ (bag t ∩ C₁).Nonempty
  have hi₁P : i₁ ∈ (P : Set I) :=
    Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁C₁⟩)
  have hi₂P : i₂ ∉ (P : Set I) := by
    rw [Finset.mem_coe, Finset.mem_filter]
    rintro ⟨-, x, hxi₂, hxC₁⟩
    obtain ⟨y, hyi₂, hyC₂⟩ := hi₂C₂
    have hxy_ne : x ≠ y := fun h ↦ Set.disjoint_left.mp hdisj hxC₁ (h ▸ hyC₂)
    have hxy_adj : G.Adj x y := hJT.bag_isClique i₂ hxi₂ hyi₂ hxy_ne
    exact (isFullComponentOf_iff.mp hC₁).2.2.1 hxC₁
      ⟨(isFullComponentOf_iff.mp hC₂).1 hyC₂, Set.disjoint_right.mp hdisj hyC₂⟩ hxy_adj
  obtain ⟨a, b, hab_mem, haP, hbP⟩ :=
    exists_edge_mem_notMem (hJT.isTree.uniquePath i₁ i₂) hi₁P hi₂P
  have haC₁ : (bag a ∩ C₁).Nonempty := (Finset.mem_filter.mp (Finset.mem_coe.mp haP)).2
  have hbC₁ : ¬ (bag b ∩ C₁).Nonempty := fun h ↦
    hbP (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hab : T.Adj a b := (hJT.isTree.uniquePath i₁ i₂).edges_subset_edgeSet hab_mem
  have hS_sub : S ⊆ bag a ∩ bag b :=
    (Set.subset_inter hSi₁ hSi₂).trans
      (hJT.inter_subset_inter_of_mem_edges (hJT.isTree.uniquePath_isPath i₁ i₂) hab_mem)
  refine ⟨a, b, hab, Set.Subset.antisymm (fun z hz ↦ ?_) hS_sub⟩
  by_contra hzS
  obtain ⟨x, hxa, hxC₁⟩ := haC₁
  have hzC₁ : z ∈ C₁ := by
    by_cases hzx : z = x
    · exact hzx ▸ hxC₁
    · by_contra hznotC₁
      exact (isFullComponentOf_iff.mp hC₁).2.2.1 hxC₁ ⟨hzS, hznotC₁⟩
        (hJT.bag_isClique a hxa hz.1 (Ne.symm hzx))
  exact hbC₁ ⟨z, hz.2, hzC₁⟩

/-- **Buneman's Strict Two-Clique Containment Theorem**: in a finite chordal graph `G`, every
minimal vertex separator `S` is strictly contained in at least two distinct inclusion-maximal
cliques of `G`. -/
theorem IsChordal.exists_two_maximal_isClique_ssubset_of_isMinimalSeparator {V : Type*}
    [Finite V] {G : SimpleGraph V} (hG : G.IsChordal) {S : Set V}
    (hS : G.IsMinimalSeparator S) :
    ∃ C₁ C₂ : Set V,
      Maximal G.IsClique C₁ ∧ Maximal G.IsClique C₂ ∧ C₁ ≠ C₂ ∧ S ⊂ C₁ ∧ S ⊂ C₂ := by
  obtain ⟨n, T, bag, hJT⟩ := hG.exists_isJunctionTree
  obtain ⟨a, b, hab, rfl⟩ :=
    (IsJunctionTree.isMinimalSeparator_iff_exists_adj_inter_eq hJT).mp hS
  have hne : bag a ≠ bag b := hJT.bag_injective.ne hab.ne
  refine ⟨bag a, bag b, hJT.bag_maximal_isClique a, hJT.bag_maximal_isClique b, hne,
    Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun hEq ↦ ?_⟩,
    Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right, fun hEq ↦ ?_⟩⟩
  · have hsub : bag a ⊆ bag b := fun x hx ↦ (hEq ▸ hx).2
    exact hne (Set.Subset.antisymm hsub
      ((hJT.bag_maximal_isClique a).le_of_ge (hJT.bag_isClique b) hsub))
  · have hsub : bag b ⊆ bag a := fun x hx ↦ (hEq ▸ hx).1
    exact hne (Set.Subset.antisymm
      ((hJT.bag_maximal_isClique b).le_of_ge (hJT.bag_isClique a) hsub) hsub)

section ConnectedChordalSeparators

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Every minimal vertex separator of a finite connected chordal graph is nonempty. -/
theorem IsChordal.nonempty_of_isMinimalSeparator (hconn : G.Connected) (hG : G.IsChordal)
    {S : Set V} (hS : G.IsMinimalSeparator S) : S.Nonempty := by
  obtain ⟨n, T, bag, hJT⟩ := hG.exists_isJunctionTree
  obtain ⟨a, b, hab, rfl⟩ :=
    (IsJunctionTree.isMinimalSeparator_iff_exists_adj_inter_eq hJT).mp hS
  exact hJT.inter_nonempty_of_connected_of_adj hconn hab

/-- The separator hypergraph of any finite connected chordal graph has nonempty hyperedges. -/
theorem IsChordal.hasNonemptyEdges_separatorHypergraph (hconn : G.Connected) (hG : G.IsChordal) :
    (separatorHypergraph G).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def]
  exact fun _ hS ↦
    IsChordal.nonempty_of_isMinimalSeparator hconn hG (mem_separatorHypergraph_edgeSet_iff.mp hS)

/-- On a finite connected chordal graph `G`, the vertex set `V(separatorHypergraph G)` is empty if
and only if `G = ⊤`. -/
theorem IsChordal.separatorHypergraph_vertexSet_eq_empty_iff_eq_top (hconn : G.Connected)
    (hG : G.IsChordal) : V(separatorHypergraph G) = ∅ ↔ G = ⊤ := by
  refine ⟨fun hemp ↦ ?_, fun htop ↦ ?_⟩
  · by_contra hne_top
    obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne_top
    obtain ⟨S, hS⟩ := G.exists_isMinVertexSep_of_ne_of_not_adj huv hnadj
    have hSmin : G.IsMinimalSeparator S := isMinimalSeparator_iff.mpr ⟨u, v, hS⟩
    obtain ⟨x, hxS⟩ := IsChordal.nonempty_of_isMinimalSeparator hconn hG hSmin
    have hxV : x ∈ V(separatorHypergraph G) :=
      mem_separatorHypergraph_vertexSet_iff.mpr ⟨S, hSmin, hxS⟩
    rw [hemp] at hxV
    exact hxV
  · subst htop
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨S, hS, -⟩ := mem_separatorHypergraph_vertexSet_iff.mp hx
    obtain ⟨u, v, hmin⟩ := isMinimalSeparator_iff.mp hS
    exact hmin.1.not_adj ((top_adj u v).mpr hmin.1.ne)

/-- On a finite connected chordal graph `G`, the hyperedge set `E(separatorHypergraph G)` is empty
if and only if `G = ⊤`. -/
theorem IsChordal.separatorHypergraph_edgeSet_eq_empty_iff_eq_top (hconn : G.Connected)
    (hG : G.IsChordal) : E(separatorHypergraph G) = ∅ ↔ G = ⊤ := by
  rw [← IsChordal.separatorHypergraph_vertexSet_eq_empty_iff_eq_top hconn hG]
  refine ⟨fun hE ↦ ?_, fun hV ↦ ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨S, hS, -⟩ := mem_separatorHypergraph_vertexSet_iff.mp hx
    have hSE : S ∈ E(separatorHypergraph G) := mem_separatorHypergraph_edgeSet_iff.mpr hS
    rw [hE] at hSE
    exact hSE
  · refine Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦ ?_
    obtain ⟨x, hxS⟩ := IsChordal.hasNonemptyEdges_separatorHypergraph hconn hG S hS
    have hxV : x ∈ V(separatorHypergraph G) :=
      (separatorHypergraph G).mem_vertexSet_of_mem_edgeSet hS hxS
    rw [hV] at hxV
    exact hxV

/-- In a finite connected non-complete chordal graph `G`, every inclusion-maximal clique `C`
contains at least one minimal vertex separator of `G`. -/
theorem IsChordal.exists_isMinimalSeparator_subset_of_maximal_isClique (hconn : G.Connected)
    (hG : G.IsChordal) (hG_ne_top : G ≠ ⊤) {C : Set V} (hC : Maximal G.IsClique C) :
    ∃ S : Set V, G.IsMinimalSeparator S ∧ S ⊆ C := by
  obtain ⟨n, T, bag, hJT⟩ := hG.exists_isJunctionTree
  obtain ⟨i, hi⟩ := hJT.exists_bag_eq_of_maximal_isClique hC
  have hE_ne : E(separatorHypergraph G) ≠ ∅ :=
    mt (IsChordal.separatorHypergraph_edgeSet_eq_empty_iff_eq_top hconn hG).mp hG_ne_top
  obtain ⟨S₀, hS₀⟩ := Set.ne_empty_iff_nonempty.mp hE_ne
  obtain ⟨a, b, hab, -⟩ :=
    (IsJunctionTree.isMinimalSeparator_iff_exists_adj_inter_eq hJT).mp
      (mem_separatorHypergraph_edgeSet_iff.mp hS₀)
  have hk_ex : ∃ k : Fin n, k ≠ i := by
    by_cases hai : a = i
    · exact ⟨b, fun hbi ↦ hab.ne (hai.trans hbi.symm)⟩
    · exact ⟨a, hai⟩
  obtain ⟨k, hki⟩ := hk_ex
  let p := hJT.isTree.uniquePath i k
  have hadj : T.Adj i p.snd := p.adj_snd (Walk.not_nil_of_ne hki.symm)
  exact ⟨bag i ∩ bag p.snd, IsJunctionTree.isMinimalSeparator_inter_of_adj hJT hadj,
    hi ▸ Set.inter_subset_left⟩

private lemma exists_consecutive_adj_inter_ne {I W : Type*} {T : SimpleGraph I}
    (bag : I → Set W) (S₁ : Set W) {x y z w : I} (hxy : T.Adj x y) (q : T.Walk y z)
    (hzw : T.Adj z w) (hstart : bag x ∩ bag y = S₁) (hend : bag z ∩ bag w ≠ S₁) :
    ∃ a c b : I, T.Adj a c ∧ T.Adj c b ∧ bag a ∩ bag c = S₁ ∧ bag c ∩ bag b ≠ S₁ := by
  induction q generalizing x with
  | nil => exact ⟨x, _, w, hxy, hzw, hstart, hend⟩
  | @cons a₁ a₂ _ hyu r ih =>
    by_cases h : bag a₁ ∩ bag a₂ = S₁
    · exact ih hyu hzw h hend
    · exact ⟨x, a₁, a₂, hxy, hyu, hstart, h⟩

/-- In a finite connected chordal graph `G` with at least two minimal vertex separators, every
minimal vertex separator `S₁` shares some inclusion-maximal clique `C` with another minimal vertex
separator `S₂ ≠ S₁`. -/
theorem IsChordal.exists_ne_isMinimalSeparator_subset_maximal_isClique (hconn : G.Connected)
    (hG : G.IsChordal) (hsize : 2 ≤ (separatorHypergraph G).size) {S₁ : Set V}
    (hS₁ : G.IsMinimalSeparator S₁) :
    ∃ S₂ C : Set V,
      G.IsMinimalSeparator S₂ ∧ S₂ ≠ S₁ ∧ Maximal G.IsClique C ∧ S₁ ⊆ C ∧ S₂ ⊆ C := by
  obtain ⟨n, T, bag, hJT⟩ := hG.exists_isJunctionTree
  have hnot_sub : ¬ E(separatorHypergraph G) ⊆ {S₁} := fun hsub ↦ by
    have hle := Set.ncard_le_ncard hsub (Set.finite_singleton S₁)
    rw [Set.ncard_singleton, ← (separatorHypergraph G).size_def] at hle
    omega
  obtain ⟨S', hS'E, hS'ne⟩ := Set.not_subset.mp hnot_sub
  have hS' : G.IsMinimalSeparator S' := mem_separatorHypergraph_edgeSet_iff.mp hS'E
  obtain ⟨i₁, j₁, h₁, hbag₁⟩ :=
    (IsJunctionTree.isMinimalSeparator_iff_exists_adj_inter_eq hJT).mp hS₁
  obtain ⟨i₂, j₂, h₂, hbag₂⟩ :=
    (IsJunctionTree.isMinimalSeparator_iff_exists_adj_inter_eq hJT).mp hS'
  obtain ⟨u₁, hu₁⟩ := IsChordal.nonempty_of_isMinimalSeparator hconn hG hS₁
  obtain ⟨u₂, hu₂⟩ := IsChordal.nonempty_of_isMinimalSeparator hconn hG hS'
  have hconn_univ : (G.induce Set.univ).Preconnected := fun x y ↦ by
    obtain ⟨p⟩ := hconn x.val y.val
    exact ⟨p.induce Set.univ fun _ _ ↦ Set.mem_univ _⟩
  have hi₁_fib : i₁ ∈ bagFiber bag Set.univ :=
    mem_bagFiber_iff.mpr ⟨u₁, (hbag₁ ▸ hu₁).1, Set.mem_univ u₁⟩
  have hi₂_fib : i₂ ∈ bagFiber bag Set.univ :=
    mem_bagFiber_iff.mpr ⟨u₂, (hbag₂ ▸ hu₂).1, Set.mem_univ u₂⟩
  obtain ⟨q₀⟩ :=
    hJT.isTreeDecomposition.preconnected_bagFiber hconn_univ ⟨i₁, hi₁_fib⟩ ⟨i₂, hi₂_fib⟩
  let q : T.Walk i₁ i₂ := q₀.map (Embedding.induce _).toHom
  obtain ⟨a, c, b, _, hcb, hac_eq, hcb_ne⟩ := exists_consecutive_adj_inter_ne bag S₁ h₁.symm q h₂
    (Set.inter_comm (bag j₁) (bag i₁) ▸ hbag₁) (hbag₂.symm ▸ Set.mem_singleton_iff.not.mp hS'ne)
  exact ⟨bag c ∩ bag b, bag c, IsJunctionTree.isMinimalSeparator_inter_of_adj hJT hcb, hcb_ne,
    hJT.bag_maximal_isClique c, hac_eq ▸ Set.inter_subset_right, Set.inter_subset_left⟩

end ConnectedChordalSeparators

end BlairPeytonAndBuneman

/-! ### 3. Clique-hypergraph bijection, split inclusion, and strictly chordal benchmarks -/

section BijectionSplitAndBenchmarks

section CliqueHypergraphBijection

variable {V : Type*} [Finite V]

/-- The Gaifman primal `2`-section of the clique hypergraph `cliqueHypergraph G` of a finite simple
graph `G` recovers `G`. -/
@[simp]
theorem primalGraph_cliqueHypergraph (G : SimpleGraph V) :
    (cliqueHypergraph G).primalGraph = G := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  ext u v
  rw [Hypergraph.primalGraph_adj]
  refine ⟨fun ⟨hne, _, C, hC, hu, hv⟩ ↦ (mem_cliqueHypergraph_edgeSet_iff.mp hC).prop hu hv hne,
    fun hadj ↦ ⟨hadj.ne, hadj.ne, ?_⟩⟩
  have hcl : G.IsClique (({u, v} : Finset V) : Set V) := by
    rw [Finset.coe_pair, isClique_pair]
    exact fun _ ↦ hadj
  obtain ⟨C, hC, huvC⟩ := G.exists_mem_maximalCliquesFinset_of_isClique hcl
  exact ⟨(C : Set V), mem_cliqueHypergraph_edgeSet_iff.mpr (mem_maximalCliquesFinset_iff.mp hC),
    huvC (Finset.mem_insert_self u {v}),
    huvC (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩

/-- On a finite vertex type `V`, the clique-hypergraph map `G ↦ cliqueHypergraph G` is injective. -/
theorem cliqueHypergraph_injective :
    Function.Injective (cliqueHypergraph (V := V)) :=
  fun G₁ G₂ h ↦ by
    simpa only [primalGraph_cliqueHypergraph] using congrArg Hypergraph.primalGraph h

/-- Canonical bijection between chordal simple graphs on a finite vertex type `V` and their clique
hypergraphs, with inverse given by `Hypergraph.primalGraph`. -/
@[expose]
noncomputable def chordalCliqueHypergraphEquiv :
    {G : SimpleGraph V // G.IsChordal} ≃
      {H : Hypergraph V // ∃ G : SimpleGraph V, G.IsChordal ∧ cliqueHypergraph G = H} where
  toFun G := ⟨cliqueHypergraph G.val, G.val, G.property, rfl⟩
  invFun H := ⟨H.val.primalGraph, by
    obtain ⟨G, hG, hGH⟩ := H.property
    rwa [← hGH, primalGraph_cliqueHypergraph]⟩
  left_inv G := Subtype.ext (primalGraph_cliqueHypergraph G.val)
  right_inv H := by
    obtain ⟨G, _, hGH⟩ := H.property
    exact Subtype.ext (by dsimp only; rw [← hGH, primalGraph_cliqueHypergraph])

/-- Definitional unfolding of `PaperLib.SimpleGraph.chordalCliqueHypergraphEquiv`. -/
lemma chordalCliqueHypergraphEquiv_def (G : {G : SimpleGraph V // G.IsChordal}) :
    chordalCliqueHypergraphEquiv G = ⟨cliqueHypergraph G.val, G.val, G.property, rfl⟩ := rfl

/-- Applying `chordalCliqueHypergraphEquiv` yields `cliqueHypergraph G.1`. -/
@[simp]
theorem chordalCliqueHypergraphEquiv_apply (G : {G : SimpleGraph V // G.IsChordal}) :
    (chordalCliqueHypergraphEquiv G : Hypergraph V) = cliqueHypergraph G.val := rfl

/-- Applying `chordalCliqueHypergraphEquiv.symm` recovers `H.1.primalGraph`. -/
@[simp]
theorem chordalCliqueHypergraphEquiv_symm_apply
    (H : {H : Hypergraph V // ∃ G : SimpleGraph V, G.IsChordal ∧ cliqueHypergraph G = H}) :
    (chordalCliqueHypergraphEquiv.symm H : SimpleGraph V) = H.val.primalGraph := rfl

end CliqueHypergraphBijection

section SplitInclusion

variable {V : Type*}

/-- In any simple graph `G` with split partition `(D, I)`, every minimal vertex separator `S` equals
the open neighborhood `G.neighborSet x` of some vertex `x ∈ I`. -/
theorem IsSplitPartition.exists_eq_neighborSet_of_isMinimalSeparator {G : SimpleGraph V}
    {D I S : Set V} (h : G.IsSplitPartition D I) (hS : G.IsMinimalSeparator S) :
    ∃ x ∈ I, G.neighborSet x = S := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hdisj⟩ := isMinimalSeparator_iff_exists_two_isFullComponentOf.mp hS
  have hex_disjD : ¬ (C₁ ∩ D).Nonempty ∨ ¬ (C₂ ∩ D).Nonempty := by
    by_contra! hboth
    obtain ⟨⟨d₁, hd₁C₁, hd₁D⟩, ⟨d₂, hd₂C₂, hd₂D⟩⟩ := hboth
    have hd_ne : d₁ ≠ d₂ := fun heq ↦ Set.disjoint_left.mp hdisj hd₁C₁ (heq ▸ hd₂C₂)
    exact (isFullComponentOf_iff.mp hC₁).2.2.1 hd₁C₁
      ⟨(isFullComponentOf_iff.mp hC₂).1 hd₂C₂, Set.disjoint_right.mp hdisj hd₂C₂⟩
      (h.isClique hd₁D hd₂D hd_ne)
  have from_comp {C : Set V} (hC : G.IsFullComponentOf S C) (hCD : ¬ (C ∩ D).Nonempty) :
      ∃ x ∈ I, G.neighborSet x = S := by
    have hCI : C ⊆ I := fun z hzC ↦
      (h.mem_or_mem z).resolve_left fun hzD ↦ hCD ⟨z, hzC, hzD⟩
    obtain ⟨x, hxC⟩ := hC.nonempty
    obtain ⟨_, hC_conn, hC_anti, hC_full⟩ := isFullComponentOf_iff.mp hC
    have hC_eq : ∀ y ∈ C, y = x := fun y hyC ↦ by
      by_contra hyx
      obtain ⟨p⟩ := hC_conn.preconnected ⟨x, hxC⟩ ⟨y, hyC⟩
      have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne (Subtype.coe_ne_coe.mp (Ne.symm hyx))
      have hadj : G.Adj x p.snd.val := p.adj_snd hnotnil
      exact h.isIndepSet (hCI hxC) (hCI p.snd.property) hadj.ne hadj
    refine ⟨x, hCI hxC, Set.Subset.antisymm (fun w hwx ↦ ?_) (fun s hs ↦ ?_)⟩
    · by_contra hwS
      have hwC : w ∉ C := fun hw ↦ (G.ne_of_adj hwx) (hC_eq w hw).symm
      exact hC_anti hxC ⟨hwS, hwC⟩ hwx
    · obtain ⟨_, y, hyC, hys⟩ := (G.mem_externalNeighborSet_iff).mp (isFullTo_iff.mp hC_full hs)
      exact (hC_eq y hyC) ▸ hys
  exact hex_disjD.elim (from_comp hC₁) (from_comp hC₂)

/-- For any split partition `(D, I)` of `G`, the separator hypergraph `separatorHypergraph G` is a
subhypergraph of the split neighborhood hypergraph `splitHypergraph G D I h`. -/
theorem IsSplitPartition.isSubhypergraph_separatorHypergraph_splitHypergraph {G : SimpleGraph V}
    {D I : Set V} (h : G.IsSplitPartition D I) :
    (separatorHypergraph G).IsSubhypergraph (splitHypergraph G D I h) := by
  have hE : E(separatorHypergraph G) ⊆ E(splitHypergraph G D I h) := fun S hS ↦
    mem_splitHypergraph_edgeSet_iff.mpr
      (IsSplitPartition.exists_eq_neighborSet_of_isMinimalSeparator h
        (mem_separatorHypergraph_edgeSet_iff.mp hS))
  refine Hypergraph.isSubhypergraph_iff.mpr ⟨fun v hv ↦ ?_, hE⟩
  obtain ⟨S, hS, hvS⟩ := mem_separatorHypergraph_vertexSet_iff.mp hv
  exact (splitHypergraph G D I h).mem_vertexSet_of_mem_edgeSet
    (hE (mem_separatorHypergraph_edgeSet_iff.mpr hS)) hvS

/-- When the clique part `D` of a split partition `(D, I)` of `G` is inclusion-maximal, the
hyperedge sets of `separatorHypergraph G` and `splitHypergraph G D I h` coincide. -/
theorem IsSplitPartition.separatorHypergraph_edgeSet_eq_of_maximal_isClique {G : SimpleGraph V}
    {D I : Set V} (h : G.IsSplitPartition D I) (hD : Maximal G.IsClique D) :
    E(separatorHypergraph G) = E(splitHypergraph G D I h) := by
  refine Set.Subset.antisymm
    (IsSplitPartition.isSubhypergraph_separatorHypergraph_splitHypergraph h).2 ?_
  rintro S ⟨x, hxI, rfl⟩
  have hxD : x ∉ D := Set.disjoint_right.mp h.disjoint hxI
  obtain ⟨d, hdD, hnadj⟩ :=
    (maximal_isClique_iff_forall_notMem_exists_not_adj.mp hD).2 x hxD
  have hxd_ne : x ≠ d := fun heq ↦ hxD (heq ▸ hdD)
  have hND : G.neighborSet x ⊆ D := fun y hxy ↦
    (h.mem_or_mem y).resolve_right fun hyI ↦ h.isIndepSet hxI hyI hxy.ne hxy
  have hsep : G.IsVertexSep x d (G.neighborSet x) := by
    refine isVertexSep_iff.mpr ⟨G.notMem_neighborSet_self, hnadj, fun p ↦ ?_⟩
    cases p with
    | nil => exact (hxd_ne rfl).elim
    | @cons _ y _ hxy q =>
      exact ⟨y, List.mem_cons_of_mem _ q.start_mem_support, hxy⟩
  refine mem_separatorHypergraph_edgeSet_iff.mpr ⟨x, d, isMinVertexSep_iff.mpr ⟨hsep, ?_⟩⟩
  intro T hTsub hTsep
  refine Set.Subset.antisymm hTsub fun y hy ↦ ?_
  have hxy : G.Adj x y := hy
  have hyd : G.Adj y d := hD.prop (hND hy) hdD (fun heq ↦ hnadj (heq ▸ hy))
  obtain ⟨z, hz, hzT⟩ := hTsep.2.2 (.cons hxy (.cons hyd .nil))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact (hTsep.1 hzT).elim
  · exact hzT
  · exact (hTsep.2.1 hzT).elim

end SplitInclusion

section BenchmarksAndCounterexamples

private def starFourGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 2 ∨ v = 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel starFourGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 2 ∨ v = 2)))

private def pawFourGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 2 ∨ v = 2 ∨ (u ≠ 3 ∧ v ≠ 3))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel pawFourGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 2 ∨ v = 2 ∨ (u ≠ 3 ∧ v ≠ 3))))

private lemma connected_starFourGraph : starFourGraph.Connected := by
  have to2 : ∀ v : Fin 4, starFourGraph.Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide : starFourGraph.Adj 2 0)
    · exact Adj.reachable (by decide : starFourGraph.Adj 2 1)
    · exact .refl 2
    · exact Adj.reachable (by decide : starFourGraph.Adj 2 3)
  exact (connected_iff _).mpr ⟨fun u v ↦ (to2 u).symm.trans (to2 v), ⟨2⟩⟩

private lemma connected_pawFourGraph : pawFourGraph.Connected := by
  have to2 : ∀ v : Fin 4, pawFourGraph.Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide : pawFourGraph.Adj 2 0)
    · exact Adj.reachable (by decide : pawFourGraph.Adj 2 1)
    · exact .refl 2
    · exact Adj.reachable (by decide : pawFourGraph.Adj 2 3)
  exact (connected_iff _).mpr ⟨fun u v ↦ (to2 u).symm.trans (to2 v), ⟨2⟩⟩

private lemma isSplitPartition_starFourGraph :
    starFourGraph.IsSplitPartition ({0, 2} : Set (Fin 4)) ({1, 3} : Set (Fin 4)) := by
  refine isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
  · ext x; fin_cases x <;> simp
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [starFourGraph]
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [starFourGraph]

private lemma maximal_isClique_starFourGraph :
    Maximal starFourGraph.IsClique ({0, 2} : Set (Fin 4)) := by
  rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨isSplitPartition_starFourGraph.isClique, fun x hx ↦ ?_⟩
  fin_cases x
  · exact (hx (by simp)).elim
  · exact ⟨0, by simp, by decide⟩
  · exact (hx (by simp)).elim
  · exact ⟨0, by simp, by decide⟩

private lemma isSplitPartition_pawFourGraph :
    pawFourGraph.IsSplitPartition ({0, 1, 2} : Set (Fin 4)) ({3} : Set (Fin 4)) := by
  refine isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
  · ext x; fin_cases x <;> simp
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [pawFourGraph]
  · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all

private lemma maximal_isClique_pawFourGraph :
    Maximal pawFourGraph.IsClique ({0, 1, 2} : Set (Fin 4)) := by
  rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
  refine ⟨isSplitPartition_pawFourGraph.isClique, fun x hx ↦ ?_⟩
  fin_cases x
  · exact (hx (by simp)).elim
  · exact (hx (by simp)).elim
  · exact (hx (by simp)).elim
  · exact ⟨0, by simp, by decide⟩

private lemma separatorHypergraph_edgeSet_pawFourGraph :
    E(separatorHypergraph pawFourGraph) = {{(2 : Fin 4)}} := by
  rw [IsSplitPartition.separatorHypergraph_edgeSet_eq_of_maximal_isClique
    isSplitPartition_pawFourGraph maximal_isClique_pawFourGraph, splitHypergraph_edgeSet]
  have hN3 : pawFourGraph.neighborSet 3 = {(2 : Fin 4)} := by
    ext v; fin_cases v <;> decide
  ext S
  simp [hN3, eq_comm]

/-- Non-injectivity of `H_C(G) ↦ H_S(G)` among connected chordal graphs on `Fin 4`: the star
`K_{1,3}` and the paw graph are connected and chordal with distinct clique hypergraphs but equal
separator hypergraphs. -/
theorem exists_connected_isChordal_cliqueHypergraph_ne_separatorHypergraph_eq :
    ∃ G₁ G₂ : SimpleGraph (Fin 4),
      G₁.Connected ∧ G₁.IsChordal ∧ G₂.Connected ∧ G₂.IsChordal ∧
        cliqueHypergraph G₁ ≠ cliqueHypergraph G₂ ∧
        separatorHypergraph G₁ = separatorHypergraph G₂ := by
  have hG₁_ch : starFourGraph.IsChordal :=
    (isSplit_iff.mpr ⟨_, _, isSplitPartition_starFourGraph⟩).isChordal
  have hG₂_ch : pawFourGraph.IsChordal :=
    (isSplit_iff.mpr ⟨_, _, isSplitPartition_pawFourGraph⟩).isChordal
  have hne : starFourGraph ≠ pawFourGraph := fun h ↦ by
    have hadj : pawFourGraph.Adj 0 1 := by decide
    have hnadj : ¬ starFourGraph.Adj 0 1 := by decide
    exact hnadj (h ▸ hadj)
  have hE₁ : E(separatorHypergraph starFourGraph) = {{(2 : Fin 4)}} := by
    rw [IsSplitPartition.separatorHypergraph_edgeSet_eq_of_maximal_isClique
      isSplitPartition_starFourGraph maximal_isClique_starFourGraph, splitHypergraph_edgeSet]
    have hN1 : starFourGraph.neighborSet 1 = {(2 : Fin 4)} := by ext v; fin_cases v <;> decide
    have hN3 : starFourGraph.neighborSet 3 = {(2 : Fin 4)} := by ext v; fin_cases v <;> decide
    ext S; simp [hN1, hN3, eq_comm]
  have hE_eq : E(separatorHypergraph starFourGraph) = E(separatorHypergraph pawFourGraph) :=
    hE₁.trans separatorHypergraph_edgeSet_pawFourGraph.symm
  have hsep_eq : separatorHypergraph starFourGraph = separatorHypergraph pawFourGraph := by
    refine Hypergraph.ext ?_ hE_eq
    change ⋃₀ E(separatorHypergraph starFourGraph) = ⋃₀ E(separatorHypergraph pawFourGraph)
    rw [hE_eq]
  exact ⟨starFourGraph, pawFourGraph, connected_starFourGraph, hG₁_ch, connected_pawFourGraph,
    hG₂_ch, cliqueHypergraph_injective.ne hne, hsep_eq⟩

/-- Even when `D` is an inclusion-maximal clique in a connected split graph `G`, equality
`separatorHypergraph G = splitHypergraph G D I h` can fail on vertex sets (witnessed on the
`4`-vertex paw graph). -/
theorem exists_splitGraph_maximal_isClique_separatorHypergraph_ne_splitHypergraph :
    ∃ (G : SimpleGraph (Fin 4)) (D I : Set (Fin 4)) (h : G.IsSplitPartition D I),
      G.Connected ∧ Maximal G.IsClique D ∧
        separatorHypergraph G ≠ splitHypergraph G D I h := by
  refine ⟨pawFourGraph, {0, 1, 2}, {3}, isSplitPartition_pawFourGraph, connected_pawFourGraph,
    maximal_isClique_pawFourGraph, fun hEq ↦ ?_⟩
  have hV := congrArg Hypergraph.vertexSet hEq
  rw [splitHypergraph_vertexSet] at hV
  have h0_mem : (0 : Fin 4) ∈ V(separatorHypergraph pawFourGraph) := by
    rw [hV]; simp
  have h0_sUnion : (0 : Fin 4) ∈ ⋃₀ E(separatorHypergraph pawFourGraph) := h0_mem
  rw [separatorHypergraph_edgeSet_pawFourGraph, Set.sUnion_singleton] at h0_sUnion
  exact absurd (Set.mem_singleton_iff.mp h0_sUnion) (by decide)

private lemma isStrictlyChordal_of_isAcyclic {W : Type*} {G : SimpleGraph W} (hG : G.IsAcyclic) :
    IsStrictlyChordal G := by
  have eq_singleton {S : Set W} (hS : G.IsMinimalSeparator S) {x : W} (hx : x ∈ S) : S = {x} := by
    classical
    refine Set.Subset.antisymm (fun y hy ↦ Set.mem_singleton_iff.mpr ?_)
      (Set.singleton_subset_iff.mpr hx)
    by_contra hyx
    obtain ⟨u, v, hmin⟩ := isMinimalSeparator_iff.mp hS
    have hxy : G.Adj x y := hG.isChordal.isClique_of_isMinVertexSep hmin hx hy (Ne.symm hyx)
    obtain ⟨C₁, -, hC₁, -, -, -, -⟩ := isMinVertexSep_iff_exists_isFullComponentOf.mp hmin
    obtain ⟨C₁_sub, C₁_conn, -, C₁_full⟩ := isFullComponentOf_iff.mp hC₁
    obtain ⟨_, a, haC₁, hax⟩ := (G.mem_externalNeighborSet_iff).mp (isFullTo_iff.mp C₁_full hx)
    obtain ⟨_, b, hbC₁, hby⟩ := (G.mem_externalNeighborSet_iff).mp (isFullTo_iff.mp C₁_full hy)
    obtain ⟨r₀⟩ := C₁_conn.preconnected ⟨a, haC₁⟩ ⟨b, hbC₁⟩
    let ι : G.induce C₁ →g G := ⟨Subtype.val, id⟩
    let p : G.Walk a b := r₀.toPath.val.map ι
    have hp : p.IsPath := r₀.toPath.property.map Subtype.val_injective
    have hp_mem {z : W} (hz : z ∈ p.support) : z ∈ C₁ := by
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨z', -, rfl⟩ := hz
      exact z'.property
    have hdisj : hxy.toWalk.support.Disjoint p.support := by
      intro z hz₁ hz₂
      have hzS : z ∈ S := by
        simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hz₁
        exact hz₁.elim (· ▸ hx) (· ▸ hy)
      exact C₁_sub (hp_mem hz₂) hzS
    have hs_ne : s(x, a) ≠ s(b, y) := fun hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact C₁_sub hbC₁ hx
      · exact hyx rfl
    exact hG _ (Adj.isPath_toWalk hxy |>.isCycle_cons_append_cons_reverse hp hdisj
      hax.symm hby hs_ne)
  refine isStrictlyChordal_iff.mpr ⟨hG.isChordal, fun S₁ h₁ S₂ h₂ hne ↦ ?_⟩
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((eq_singleton h₁ hx₁).trans (eq_singleton h₂ hx₂).symm)

/-- Every finite path graph `pathGraph n` is strictly chordal. -/
theorem isStrictlyChordal_pathGraph (n : ℕ) : IsStrictlyChordal (pathGraph n) :=
  isStrictlyChordal_of_isAcyclic (isAcyclic_pathGraph n)

/-- The `4`-vertex diamond graph is strictly chordal. -/
theorem isStrictlyChordal_diamondGraph : IsStrictlyChordal diamondGraph := by
  have hpart : diamondGraph.IsSplitPartition ({0, 1, 2} : Set (Fin 4)) ({3} : Set (Fin 4)) := by
    refine isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
    · ext x; fin_cases x <;> simp
    · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all
    · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all
  have hmax : Maximal diamondGraph.IsClique ({0, 1, 2} : Set (Fin 4)) := by
    have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ diamondGraph.maximalCliquesFinset := by
      rw [maximalCliquesFinset_diamondGraph]; simp
    simpa using maximal_isClique_of_mem_maximalCliquesFinset hmem
  have hE : {S : Set (Fin 4) | diamondGraph.IsMinimalSeparator S} =
      {diamondGraph.neighborSet 3} := by
    change E(separatorHypergraph diamondGraph) = {diamondGraph.neighborSet 3}
    rw [IsSplitPartition.separatorHypergraph_edgeSet_eq_of_maximal_isClique hpart hmax,
      splitHypergraph_edgeSet]
    ext S; simp [eq_comm]
  refine isStrictlyChordal_iff.mpr ⟨isChordal_diamondGraph, fun _ h₁ _ h₂ hne ↦ ?_⟩
  rw [hE, Set.mem_singleton_iff] at h₁ h₂
  exact (hne (h₁.trans h₂.symm)).elim

/-- The `4`-cycle `cycleGraph 4` is not strictly chordal. -/
theorem not_isStrictlyChordal_cycleGraph_four : ¬ IsStrictlyChordal (cycleGraph 4) :=
  fun h ↦ not_isChordal_cycleGraph_four h.isChordal

private def overlapFiveGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    u ≠ v ∧ (((u = 0 ∨ u = 1 ∨ u = 2) ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
      ((u = 3 ∧ (v = 1 ∨ v = 2)) ∨ (v = 3 ∧ (u = 1 ∨ u = 2))) ∨
      ((u = 4 ∧ v = 1) ∨ (v = 4 ∧ u = 1)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel overlapFiveGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (((u = 0 ∨ u = 1 ∨ u = 2) ∧ (v = 0 ∨ v = 1 ∨ v = 2)) ∨
    ((u = 3 ∧ (v = 1 ∨ v = 2)) ∨ (v = 3 ∧ (u = 1 ∨ u = 2))) ∨
    ((u = 4 ∧ v = 1) ∨ (v = 4 ∧ u = 1)))))

/-- There exists a connected chordal graph on `Fin 5` that is not strictly chordal (its minimal
separators `{1, 2}` and `{1}` overlap at vertex `1`). -/
theorem exists_connected_isChordal_not_isStrictlyChordal :
    ∃ G : SimpleGraph (Fin 5), G.Connected ∧ G.IsChordal ∧ ¬ IsStrictlyChordal G := by
  have hconn : overlapFiveGraph.Connected := by
    have to1 : ∀ v : Fin 5, overlapFiveGraph.Reachable 1 v := fun v ↦ by
      fin_cases v
      exacts [Adj.reachable (by decide), .refl 1, Adj.reachable (by decide),
        Adj.reachable (by decide), Adj.reachable (by decide)]
    exact (connected_iff _).mpr ⟨fun u v ↦ (to1 u).symm.trans (to1 v), ⟨1⟩⟩
  have hpart : overlapFiveGraph.IsSplitPartition
      ({0, 1, 2} : Set (Fin 5)) ({3, 4} : Set (Fin 5)) := by
    refine isSplitPartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro x hx1 hx2; fin_cases x <;> simp_all
    · ext x; fin_cases x <;> simp
    · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [overlapFiveGraph]
    · intro x hx y hy hne; fin_cases x <;> fin_cases y <;> simp_all [overlapFiveGraph]
  have hmax : Maximal overlapFiveGraph.IsClique ({0, 1, 2} : Set (Fin 5)) := by
    rw [maximal_isClique_iff_forall_notMem_exists_not_adj]
    refine ⟨hpart.isClique, fun x hx ↦ ?_⟩
    fin_cases x
    exacts [(hx (by simp)).elim, (hx (by simp)).elim, (hx (by simp)).elim,
      ⟨0, by simp, by decide⟩, ⟨0, by simp, by decide⟩]
  have hch : overlapFiveGraph.IsChordal := (isSplit_iff.mpr ⟨_, _, hpart⟩).isChordal
  refine ⟨overlapFiveGraph, hconn, hch, fun hsc ↦ ?_⟩
  have hE := IsSplitPartition.separatorHypergraph_edgeSet_eq_of_maximal_isClique hpart hmax
  have hS₃ : overlapFiveGraph.IsMinimalSeparator (overlapFiveGraph.neighborSet 3) := by
    rw [← mem_separatorHypergraph_edgeSet_iff, hE, mem_splitHypergraph_edgeSet_iff]
    exact ⟨3, by simp, rfl⟩
  have hS₄ : overlapFiveGraph.IsMinimalSeparator (overlapFiveGraph.neighborSet 4) := by
    rw [← mem_separatorHypergraph_edgeSet_iff, hE, mem_splitHypergraph_edgeSet_iff]
    exact ⟨4, by simp, rfl⟩
  have hne : overlapFiveGraph.neighborSet 3 ≠ overlapFiveGraph.neighborSet 4 := fun hEq ↦
    (by decide : (2 : Fin 5) ∉ overlapFiveGraph.neighborSet 4)
      (hEq ▸ (by decide : (2 : Fin 5) ∈ overlapFiveGraph.neighborSet 3))
  exact Set.disjoint_left.mp (hsc.pairwise_disjoint hS₃ hS₄ hne)
    (by decide : (1 : Fin 5) ∈ overlapFiveGraph.neighborSet 3)
    (by decide : (1 : Fin 5) ∈ overlapFiveGraph.neighborSet 4)

end BenchmarksAndCounterexamples

end BijectionSplitAndBenchmarks

end PaperLib.SimpleGraph
