module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.Spine
public import PaperLib.Combinatorics.Digraph.Subgraph

import Mathlib.Data.Nat.Find

/-!
# Entering Forests, Maximal Subtrees, Arc Replacement, and In-Forest Dimension

This module develops the theory of entering forests (acyclic digraphs in which every vertex has at
most one out-neighbor, equivalently converse out-forests), maximal rooted subtrees, outgoing-arc
cuts `Digraph.cutOutArcs`, arc replacement `Digraph.arcReplace`, and the in-forest dimension
`Digraph.inForestDim` on arbitrary and finite vertex types `V` under standard Lean axioms, reusing
`PaperLib.Combinatorics.Digraph.{OutForest, InTree, Boundary, Subgraph, Spine}`:

1. **Entering forests, reversal duality, and root structure**:
   `Digraph.IsInForest`, converse duality `Digraph.isInForest_reverse_iff` and
   `Digraph.isInForest_iff_isOutForest_reverse` with `Digraph.IsOutForest`, unique reaching root
   `Digraph.IsInForest.existsUnique_root_reflTransGen`, `Digraph.inForestRoots`,
   `Digraph.inForestRootCount`, `Digraph.sinkSet`, `Digraph.inForestTreeCount`, canonical
   equivalence `Digraph.IsInForest.wccEquivSinkSet`, and the Euler identities
   `Digraph.IsInForest.arcCount_add_inForestRootCount_eq_card` and
   `Digraph.IsInForest.arcCount_add_inForestTreeCount`.
2. **Maximal subtrees and induced tree characterizations**:
   `Digraph.inSubtreeVerts`, `Digraph.inSubtree`, component partitions
   (`Digraph.IsInForest.pairwiseDisjoint_inSubtreeVerts`,
   `Digraph.IsInForest.biUnion_inSubtreeVerts_eq_univ`), and the four-way characterization of
   induced entering trees (`Digraph.IsInForest.induce_isInTree_tfae`).
3. **Outgoing-arc cuts and induced tree helpers**:
   `Digraph.cutOutArcs`, downward preservation `Digraph.IsInForest.cutOutArcs`, sink-set formula
   `Digraph.inForestRoots_cutOutArcs`, and exit/entry arc witnesses on maximal subtrees.
4. **Arc replacement (`Digraph.arcReplace`)**:
   replacing outgoing arcs on a vertex subset `D`, the boundary-reachability criterion for forest
   preservation (`Digraph.IsInForest.arcReplace_of_unreachable`), and component-based replacement
   criteria.
5. **In-forest dimension and sink-SCC duality**:
   `Digraph.inForestDim` (minimum number of trees in a spanning entering forest), attainment
   `Digraph.exists_isInForest_inForestTreeCount_eq_inForestDim`, antitonicity
   `Digraph.inForestDim_anti`, loop-removal invariance `Digraph.inForestDim_loopless`, and the
   exact combinatorial identification `Digraph.inForestDim_eq_sinkSCCCount` with
   `Digraph.sinkSCCCount` (Chebotarev--Agaev 2002), together with bounds `1 ≤ D.inForestDim ≤ |V|`
   and the symmetric simple-graph identity
   `Digraph.inForestDim_toDigraph_eq_card_connectedComponent`.
6. **Concrete `Fin 3` witnesses**:
   `Digraph.inForestDim_inStar_two`, `Digraph.inForestDim_outStar_two`, and
   `Digraph.inForestDim_bot_fin_three`.

## Main declarations

- `Digraph.IsInForest`, `Digraph.isInForest_reverse_iff`, `Digraph.isOutForest_reverse_iff`,
  `Digraph.isInForest_iff_isOutForest_reverse`, `Digraph.IsInForest.isOutForest_reverse`,
  `Digraph.IsOutForest.isInForest_reverse`, `Digraph.IsInForest.isAcyclic`,
  `Digraph.IsInForest.eq_of_adj_left`, `Digraph.IsInForest.anti`, `Digraph.IsInForest.induce`,
  `Digraph.Iso.isInForest_iff`
- `Digraph.inForestRoots`, `Digraph.inForestRootCount`, `Digraph.inForestRoot`,
  `Digraph.IsInForest.existsUnique_root_reflTransGen`,
  `Digraph.IsInForest.arcCount_add_inForestRootCount_eq_card`
- `Digraph.sinkSet`, `Digraph.sinkSet_def`, `Digraph.mem_sinkSet_iff`,
  `Digraph.sinkSet_eq_rootSet_reverse`, `Digraph.sinkSet_eq_inForestRoots`,
  `Digraph.inForestTreeCount`, `Digraph.inForestTreeCount_def`,
  `Digraph.IsInForest.existsUnique_sink_in_wcc`, `Digraph.IsInForest.wccEquivSinkSet`,
  `Digraph.IsInForest.inForestTreeCount_eq_ncard_sinkSet`,
  `Digraph.IsInForest.arcCount_add_inForestTreeCount`,
  `Digraph.IsInForest.one_le_inForestTreeCount`, `Digraph.IsInForest.inForestTreeCount_le_card`
- `Digraph.inSubtreeVerts`, `Digraph.inSubtree`, `Digraph.IsInForest.induce_isInTree_tfae`,
  `Digraph.IsInForest.induce_singleton_isInTree`,
  `Digraph.IsInForest.induce_isInTree_iff_existsUnique_sink`,
  `Digraph.IsInForest.induce_univ_isInTree`
- `Digraph.cutOutArcs`, `Digraph.cutOutArcs_adj`, `Digraph.cutOutArcs_le`,
  `Digraph.reflTransGen_of_cutOutArcs`, `Digraph.IsInForest.cutOutArcs`,
  `Digraph.inForestRoots_cutOutArcs`
- `Digraph.arcReplace`, `Digraph.IsInForest.arcReplace_of_unreachable`,
  `Digraph.IsInForest.arcReplace_of_component`,
  `Digraph.IsInForest.arcReplace_of_inter_components`,
  `Digraph.IsInForest.arcReplace_of_sdiff_components`,
  `Digraph.IsInForest.arcReplace_of_subset_inter_components`,
  `Digraph.IsInForest.arcReplace_of_subset_sdiff_components`
- `Digraph.inForestDim`, `Digraph.inForestDim_def`, `Digraph.exists_spanning_isInForest`,
  `Digraph.exists_isInForest_inForestTreeCount_eq_inForestDim`,
  `Digraph.inForestDim_le_of_isInForest`, `Digraph.inForestDim_anti`,
  `Digraph.inForestDim_loopless`, `Digraph.inForestDim_eq_sinkSCCCount`,
  `Digraph.one_le_inForestDim`, `Digraph.inForestDim_le_card`,
  `Digraph.inForestDim_toDigraph_eq_card_connectedComponent`
- `Digraph.inForestDim_inStar_two`, `Digraph.inForestDim_outStar_two`,
  `Digraph.inForestDim_bot_fin_three`

## References

- P. Yu. Chebotarev and R. P. Agaev, "Forest matrices around the Laplacian matrix",
  *Linear Algebra and its Applications* (2002), `doi:10.1016/s0024-3795(02)00388-9`
  (`chebotarev_agaev_2002`).
- A. Berman and R. J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*, Classics in
  Applied Mathematics 9, SIAM, 1994, `doi:10.1137/1.9781611971262` (`berman_plemmons_1994`).
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  ISBN 978-0-521-54823-6, `doi:10.1017/cbo9781139020411` (`horn_johnson_2013`).
- J. Edmonds, "Optimum branchings", *Journal of Research of the National Bureau of Standards
  Section B*, 71B(4) (1967), 233, `doi:10.6028/jres.071b.032`.
- V. A. Buslov, "Structure of Minimum-Weight Directed Forests: Related Forests and Convexity
  Inequalities", *Journal of Mathematical Sciences*, 247(3) (2020), 383--393,
  `doi:10.1007/s10958-020-04808-y`.
* Vasily Buslov, *When a forest, narrowed to an atom of subset algebra, turns out to be a tree*,
  arXiv:2501.19068 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function Relation

namespace Digraph

section InForest
variable {V : Type*}

/-- A digraph `F` is an entering forest if it is acyclic and every vertex has at most one
out-neighbor (equivalently, `F.reverse` is an out-forest). -/
def IsInForest (F : Digraph V) : Prop :=
  F.IsAcyclic ∧ ∀ u v₁ v₂ : V, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂

/-- Definitional unfolding of `Digraph.IsInForest`. -/
lemma isInForest_def (F : Digraph V) :
    F.IsInForest = (F.IsAcyclic ∧ ∀ u v₁ v₂ : V, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂) := by
  unfold IsInForest; rfl

/-- Characterization of `Digraph.IsInForest` via acyclicity and out-neighbor uniqueness. -/
@[grind =] theorem isInForest_iff {F : Digraph V} :
    F.IsInForest ↔ F.IsAcyclic ∧ ∀ u v₁ v₂ : V, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂ := by
  rw [isInForest_def]

/-- Converse duality: `F.reverse` is an entering forest if and only if `F` is an out-forest. -/
@[simp] theorem isInForest_reverse_iff {F : Digraph V} :
    F.reverse.IsInForest ↔ F.IsOutForest := by
  simp only [isInForest_iff, isOutForest_iff, isAcyclic_reverse_iff, reverse_adj]
  exact and_congr_right fun _ ↦
    ⟨fun h u₁ u₂ v h₁ h₂ ↦ h v u₁ u₂ h₁ h₂, fun h u v₁ v₂ h₁ h₂ ↦ h v₁ v₂ u h₁ h₂⟩

/-- Converse duality: `F.reverse` is an out-forest if and only if `F` is an entering forest. -/
@[simp] theorem isOutForest_reverse_iff {F : Digraph V} :
    F.reverse.IsOutForest ↔ F.IsInForest := by
  rw [← isInForest_reverse_iff, reverse_reverse]

/-- A digraph `F` is an entering forest if and only if its arc reversal `F.reverse` is an
out-forest. -/
theorem isInForest_iff_isOutForest_reverse {F : Digraph V} :
    F.IsInForest ↔ F.reverse.IsOutForest :=
  isOutForest_reverse_iff.symm

/-- Forward implication from `IsInForest` to `IsOutForest` on `F.reverse`. -/
theorem IsInForest.isOutForest_reverse {F : Digraph V} (h : F.IsInForest) :
    F.reverse.IsOutForest :=
  isOutForest_reverse_iff.mpr h

/-- Reverse implication from `IsOutForest` to `IsInForest` on `F.reverse`. -/
theorem IsOutForest.isInForest_reverse {F : Digraph V} (h : F.IsOutForest) :
    F.reverse.IsInForest :=
  isInForest_reverse_iff.mpr h

/-- Every entering forest is directed-acyclic. -/
theorem IsInForest.isAcyclic {F : Digraph V} (h : F.IsInForest) : F.IsAcyclic := h.1

/-- In an entering forest, every vertex has at most one out-neighbor. -/
theorem IsInForest.eq_of_adj_left {F : Digraph V} (h : F.IsInForest) {u v₁ v₂ : V}
    (h₁ : F.Adj u v₁) (h₂ : F.Adj u v₂) : v₁ = v₂ := h.2 u v₁ v₂ h₁ h₂

/-- Every entering forest is oriented (asymmetric). -/
theorem IsInForest.isOriented {F : Digraph V} (h : F.IsInForest) : F.IsOriented :=
  h.isAcyclic.isOriented

/-- Every entering forest is loopless. -/
theorem IsInForest.isLoopless {F : Digraph V} (h : F.IsInForest) : F.IsLoopless :=
  h.isAcyclic.isLoopless

/-- In an entering forest, the out-neighborhood of every vertex is a subsingleton. -/
theorem IsInForest.outNeighborSet_subsingleton {F : Digraph V} (h : F.IsInForest) (u : V) :
    (F.outNeighborSet u).Subsingleton := fun _ h₁ _ h₂ ↦ h.eq_of_adj_left h₁ h₂

/-- In a finite entering forest, every vertex has outdegree at most `1`. -/
theorem IsInForest.outDegree_le_one [Fintype V] {F : Digraph V} (h : F.IsInForest) (u : V) :
    F.outDegree u ≤ 1 := by
  simpa [outDegree_reverse] using (isOutForest_reverse_iff.mpr h).inDegree_le_one u

/-- A finite digraph is an entering forest if and only if it is acyclic and every vertex has
outdegree at most `1`. -/
theorem isInForest_iff_isAcyclic_and_outDegree_le_one [Fintype V] {F : Digraph V} :
    F.IsInForest ↔ F.IsAcyclic ∧ ∀ u : V, F.outDegree u ≤ 1 := by
  have hr := isOutForest_iff_isAcyclic_and_inDegree_le_one (F := F.reverse)
  simpa [isOutForest_reverse_iff, isAcyclic_reverse_iff, inDegree_reverse] using hr

/-- The empty digraph `⊥` is an entering forest. -/
@[simp] theorem isInForest_bot : (⊥ : Digraph V).IsInForest :=
  ⟨isAcyclic_bot, fun _ _ _ h ↦ h.elim⟩

/-- Every digraph on an empty vertex type is vacuously an entering forest. -/
theorem isInForest_of_isEmpty [IsEmpty V] (F : Digraph V) : F.IsInForest :=
  ⟨isAcyclic_of_isEmpty F, fun u ↦ isEmptyElim u⟩

/-- Being an entering forest is downward closed under spanning subdigraph inclusion. -/
theorem IsInForest.anti {F₁ F₂ : Digraph V} (hle : F₁ ≤ F₂) (h : F₂.IsInForest) :
    F₁.IsInForest :=
  ⟨h.1.anti hle, fun _ _ _ h₁ h₂ ↦ h.2 _ _ _ (hle h₁) (hle h₂)⟩

/-- Every induced subdigraph of an entering forest is an entering forest. -/
theorem IsInForest.induce {F : Digraph V} (h : F.IsInForest) (S : Set V) :
    (F.induce S).IsInForest :=
  ⟨h.1.induce S, fun _ _ _ h₁ h₂ ↦
    Subtype.ext (h.2 _ _ _ (induce_adj.mp h₁) (induce_adj.mp h₂))⟩

/-- Digraph isomorphisms preserve and reflect the entering-forest property. -/
theorem Iso.isInForest_iff {W : Type*} {F : Digraph V} {E : Digraph W} (φ : F.Iso E) :
    F.IsInForest ↔ E.IsInForest := by
  rw [← isOutForest_reverse_iff, ← isOutForest_reverse_iff]
  exact φ.reverse.isOutForest_iff

/-- **Parent-of-child reachability characterization**: if `F.Adj u v` in an entering forest `F`,
then `w` is reachable from `u` if and only if `w = u` or `w` is reachable from `v`. -/
theorem IsInForest.reflTransGen_iff_of_adj {F : Digraph V} (h : F.IsInForest) {u v w : V}
    (huv : F.Adj u v) : ReflTransGen F.Adj u w ↔ u = w ∨ ReflTransGen F.Adj v w := by
  have hr := (isOutForest_reverse_iff.mpr h).reflTransGen_iff_of_adj
    (u := w) (v := v) (c := u) huv
  simpa only [reflTransGen_reverse_iff, eq_comm (a := w) (b := u)] using hr

/-- **Tree-order comparable-descendants property**: in an entering forest, any two vertices
reachable from a common vertex `w` are comparable under `Relation.ReflTransGen F.Adj`. -/
theorem IsInForest.comparable_of_reflTransGen_left {F : Digraph V} (h : F.IsInForest)
    {w u v : V} (hwu : ReflTransGen F.Adj w u) (hwv : ReflTransGen F.Adj w v) :
    ReflTransGen F.Adj u v ∨ ReflTransGen F.Adj v u := by
  have hr := (isOutForest_reverse_iff.mpr h).comparable_of_reflTransGen_right
    (u := u) (v := v) (w := w) (reflTransGen_reverse_iff.mpr hwu)
    (reflTransGen_reverse_iff.mpr hwv)
  simpa only [reflTransGen_reverse_iff, or_comm] using hr

private lemma isChain_adj_reflTransGen {F : Digraph V} :
    ∀ {l : List V} {s t : V},
      l.IsChain F.Adj → l.head? = some s → l.getLast? = some t → ReflTransGen F.Adj s t
  | [], _, _, _, h1, _ => by simp at h1
  | [a], s, t, _, h1, h2 => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    rw [← h1, h2]
  | a :: b :: r, s, t, hc, h1, h2 => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h2
    exact ReflTransGen.head hc.1 (isChain_adj_reflTransGen hc.2 rfl h2)

private lemma IsInForest.list_chain_eq {F : Digraph V} (h : F.IsInForest) :
    ∀ {l₁ l₂ : List V} {s t : V},
      l₁.IsChain F.Adj → l₁.head? = some s → l₁.getLast? = some t →
      l₂.IsChain F.Adj → l₂.head? = some s → l₂.getLast? = some t → l₁ = l₂
  | [], _, _, _, _, h1, _, _, _, _ => by simp at h1
  | _, [], _, _, _, _, _, _, h2, _ => by simp at h2
  | [a], [b], s, _t, _, ha1, _, _, hb1, _ => by
    simp only [List.head?_cons, Option.some.injEq] at ha1 hb1; rw [ha1, hb1]
  | [a], b :: c :: r2, s, t, _, ha1, ha2, hc2, hb1, hb2 => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha1 ha2 hb1
    have hab : a = b := ha1.trans hb1.symm
    have hat : s = t := ha1.symm.trans ha2
    subst hab hat
    rw [List.isChain_cons_cons] at hc2
    exact (h.isAcyclic s (TransGen.head' (ha1 ▸ hc2.1)
      (isChain_adj_reflTransGen hc2.2 rfl hb2))).elim
  | a :: b :: r1, [c], s, t, hc1, ha1, ha2, _, hc2, hc3 => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at ha1 hc2 hc3
    have hac : a = c := ha1.trans hc2.symm
    have hat : s = t := hc2.symm.trans hc3
    subst hac hat
    rw [List.isChain_cons_cons] at hc1
    exact (h.isAcyclic s (TransGen.head' (ha1 ▸ hc1.1)
      (isChain_adj_reflTransGen hc1.2 rfl ha2))).elim
  | a :: b :: r1, c :: d :: r2, s, t, hc1, ha1, ha2, hc2, hb1, hb2 => by
    simp only [List.head?_cons, Option.some.injEq] at ha1 hb1
    subst ha1 hb1
    rw [List.isChain_cons_cons] at hc1 hc2
    have hbd : b = d := h.eq_of_adj_left hc1.1 hc2.1
    subst hbd
    rw [List.getLast?_cons_cons] at ha2 hb2
    congr 1
    exact h.list_chain_eq hc1.2 rfl ha2 hc2.2 rfl hb2

/-- **Directed walk uniqueness**: in an entering forest, any two directed walks between the same
endpoints are equal. -/
theorem IsInForest.eq_of_arrowWalk {F : Digraph V} (h : F.IsInForest) {u v : V}
    (p q : TauCeti.ArrowWalk F.AdjHom u v) : p = q := by
  apply TauCeti.ArrowWalk.vertices_injective
  exact h.list_chain_eq (isChain_vertices p)
    (@Quiver.Path.vertices_head? V ⟨F.AdjHom⟩ u v p) p.vertices_getLast?
    (isChain_vertices q) (@Quiver.Path.vertices_head? V ⟨F.AdjHom⟩ u v q) q.vertices_getLast?

/-- **Underlying forest theorem**: the inclusive underlying simple graph of any entering forest is
acyclic (an undirected forest). -/
theorem IsInForest.isAcyclic_toSimpleGraphInclusive {F : Digraph V} (h : F.IsInForest) :
    F.toSimpleGraphInclusive.IsAcyclic := by
  rw [← toSimpleGraphInclusive_reverse]
  exact (isOutForest_reverse_iff.mpr h).isAcyclic_toSimpleGraphInclusive

end InForest

section RootsAndSubtrees
variable {V : Type*}

/-- The set of root vertices (sinks, having no outgoing arcs) of an entering forest `F`. -/
def inForestRoots (F : Digraph V) : Set V := {v | F.IsSink v}

/-- Definitional unfolding of `Digraph.inForestRoots`. -/
lemma inForestRoots_def (F : Digraph V) : F.inForestRoots = {v | F.IsSink v} := by
  unfold inForestRoots; rfl

/-- Membership characterization for `Digraph.inForestRoots`. -/
@[simp, grind =] theorem mem_inForestRoots_iff {F : Digraph V} {v : V} :
    v ∈ F.inForestRoots ↔ F.IsSink v := by
  rw [inForestRoots_def]; rfl

/-- Root sets of entering forests equal leaf sets (sets of sinks). -/
theorem inForestRoots_eq_leafSet (F : Digraph V) : F.inForestRoots = F.leafSet := by
  rw [inForestRoots_def, leafSet_def]

/-- Root sets of `F.reverse` as an out-forest equal `F.inForestRoots`. -/
@[simp] theorem rootSet_reverse_eq_inForestRoots (F : Digraph V) :
    F.reverse.rootSet = F.inForestRoots := by
  ext v; simp [isSource_reverse_iff]

/-- Every vertex is a root of the empty digraph `⊥`. -/
@[simp] theorem inForestRoots_bot : (⊥ : Digraph V).inForestRoots = Set.univ := by ext v; simp

/-- The number of roots (connected components) of an entering forest `F`. -/
noncomputable def inForestRootCount (F : Digraph V) : ℕ := F.inForestRoots.ncard

/-- Definitional unfolding of `Digraph.inForestRootCount`. -/
lemma inForestRootCount_def (F : Digraph V) : F.inForestRootCount = F.inForestRoots.ncard := by
  unfold inForestRootCount; rfl

/-- On a decidable sink predicate, `F.inForestRootCount` equals `#{v : V | F.IsSink v}`. -/
theorem inForestRootCount_eq_card_filter [Fintype V] (F : Digraph V) [DecidablePred F.IsSink] :
    F.inForestRootCount = #{v : V | F.IsSink v} := by
  rw [inForestRootCount_def, inForestRoots_eq_leafSet, ← leafCount_def,
    leafCount_eq_card_filter]

/-- In the empty digraph `⊥`, every vertex is a root. -/
@[simp] theorem inForestRootCount_bot [Fintype V] :
    (⊥ : Digraph V).inForestRootCount = Fintype.card V := by
  classical rw [inForestRootCount_eq_card_filter]; simp

/-- In a finite entering forest, each non-root vertex has outdegree `1` and each root has outdegree
`0`, so `F.arcCount + F.inForestRootCount = Fintype.card V`. -/
theorem IsInForest.arcCount_add_inForestRootCount_eq_card [Fintype V] {F : Digraph V}
    (h : F.IsInForest) : F.arcCount + F.inForestRootCount = Fintype.card V := by
  classical
  rw [← sum_outDegree_eq_arcCount, inForestRootCount_eq_card_filter]
  have hsum : ∑ v : V, (F.outDegree v + if F.IsSink v then 1 else 0) = Fintype.card V := by
    trans ∑ _v : V, 1
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : F.IsSink v
      · have h0 : F.outDegree v = 0 := outDegree_eq_zero_iff.mpr hv
        simp [hv, h0]
      · have hpos : 0 < F.outDegree v := Nat.pos_iff_ne_zero.mpr (mt outDegree_eq_zero_iff.mp hv)
        have hle : F.outDegree v ≤ 1 := h.outDegree_le_one v
        simp [hv]; omega
    · simp
  rw [Finset.sum_add_distrib] at hsum
  simpa [Finset.sum_ite_mem, Finset.univ_inter] using hsum

/-- The set of sink vertices (vertices of out-degree zero) of a digraph `D`. -/
@[expose] def sinkSet (D : Digraph V) : Set V := {v | D.IsSink v}

/-- Definitional unfolding of `Digraph.sinkSet`. -/
theorem sinkSet_def (D : Digraph V) : D.sinkSet = {v | D.IsSink v} := rfl

/-- Membership in `D.sinkSet` is `D.IsSink`. -/
@[simp] theorem mem_sinkSet_iff {D : Digraph V} {v : V} : v ∈ D.sinkSet ↔ D.IsSink v := Iff.rfl

/-- The sink set of `D` coincides with the root set of `D.reverse`. -/
theorem sinkSet_eq_rootSet_reverse (D : Digraph V) : D.sinkSet = D.reverse.rootSet := rfl

/-- The sink set of `F` coincides with `F.inForestRoots`. -/
theorem sinkSet_eq_inForestRoots (F : Digraph V) : F.sinkSet = F.inForestRoots := by
  rw [sinkSet_def, inForestRoots_def]

/-- The number of weakly connected components (converging trees when `F` is an entering forest)
of a spanning subdigraph `F`. -/
@[expose] noncomputable def inForestTreeCount (F : Digraph V) : ℕ := Nat.card F.WCC

/-- Definitional unfolding of `Digraph.inForestTreeCount`. -/
theorem inForestTreeCount_def (F : Digraph V) : F.inForestTreeCount = Nat.card F.WCC := rfl

/-- In a finite entering forest, every weakly connected component contains a unique sink vertex. -/
theorem IsInForest.existsUnique_sink_in_wcc [Finite V] {F : Digraph V} (h : F.IsInForest)
    (W : F.WCC) : ∃! r : V, r ∈ W.carrier ∧ F.IsSink r := by
  let W' : F.reverse.WCC := (wccReverseEquiv F).symm W
  have hcarr : W'.carrier = W.carrier := by simpa [W'] using (carrier_wccReverseEquiv F W').symm
  obtain ⟨r, ⟨hrW', hrsrc⟩, huniq⟩ := h.isOutForest_reverse.existsUnique_root_in_wcc W'
  exact ⟨r, ⟨hcarr ▸ hrW', hrsrc⟩, fun r' ⟨hr'W, hr'sink⟩ ↦
    huniq r' ⟨hcarr.symm ▸ hr'W, hr'sink⟩⟩

/-- Canonical equivalence between the weakly connected components of a finite entering forest and
its set of converging sinks. -/
@[expose] noncomputable def IsInForest.wccEquivSinkSet [Finite V] {F : Digraph V}
    (h : F.IsInForest) : F.WCC ≃ F.sinkSet where
  toFun W := ⟨(h.existsUnique_sink_in_wcc W).choose,
    (h.existsUnique_sink_in_wcc W).choose_spec.1.2⟩
  invFun r := F.toWCC r.val
  left_inv W := (h.existsUnique_sink_in_wcc W).choose_spec.1.1
  right_inv r := Subtype.ext ((h.existsUnique_sink_in_wcc (F.toWCC r.val)).choose_spec.2
    r.val ⟨WCC.mem_carrier_self F r.val, r.property⟩).symm

/-- For a finite entering forest `F`, `F.inForestTreeCount` equals `F.sinkSet.ncard`. -/
theorem IsInForest.inForestTreeCount_eq_ncard_sinkSet [Finite V] {F : Digraph V}
    (h : F.IsInForest) : F.inForestTreeCount = F.sinkSet.ncard := by
  rw [inForestTreeCount_def, Nat.card_congr h.wccEquivSinkSet, Nat.card_coe_set_eq]

/-- **Euler identity for finite entering forests**: `F.arcCount + F.inForestTreeCount =
Fintype.card V`. -/
theorem IsInForest.arcCount_add_inForestTreeCount [Fintype V] {F : Digraph V}
    (h : F.IsInForest) : F.arcCount + F.inForestTreeCount = Fintype.card V := by
  rw [h.inForestTreeCount_eq_ncard_sinkSet, sinkSet_eq_inForestRoots, ← inForestRootCount_def]
  exact h.arcCount_add_inForestRootCount_eq_card

/-- On a nonempty finite vertex type, every entering forest has at least one tree. -/
theorem IsInForest.one_le_inForestTreeCount [Finite V] [Nonempty V] {F : Digraph V}
    (h : F.IsInForest) : 1 ≤ F.inForestTreeCount := by
  obtain ⟨r, hr⟩ := h.isAcyclic.exists_isSink
  rw [h.inForestTreeCount_eq_ncard_sinkSet]
  exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨r, hr⟩

/-- On a finite vertex type, the tree count of any entering forest is at most `Fintype.card V`. -/
theorem IsInForest.inForestTreeCount_le_card [Fintype V] {F : Digraph V}
    (h : F.IsInForest) : F.inForestTreeCount ≤ Fintype.card V := by
  have := h.arcCount_add_inForestTreeCount
  omega

/-- **Unique reaching root**: in a finite entering forest, every vertex `v` reaches a unique root
(sink) `r`. -/
theorem IsInForest.existsUnique_root_reflTransGen [Finite V] {F : Digraph V} (h : F.IsInForest)
    (v : V) : ∃! r : V, F.IsSink r ∧ ReflTransGen F.Adj v r := by
  have hr := (isOutForest_reverse_iff.mpr h).existsUnique_root_reflTransGen v
  simpa only [isSource_reverse_iff, reflTransGen_reverse_iff] using hr

/-- The unique root (sink) reachable from vertex `v` in a finite entering forest `F` (defaulting to
`v` when `F` is not an entering forest). -/
noncomputable def inForestRoot [Finite V] (F : Digraph V) (v : V) : V := by
  classical exact if h : F.IsInForest then (h.existsUnique_root_reflTransGen v).choose else v

lemma inForestRoot_def [Finite V] (F : Digraph V) (v : V) :
    F.inForestRoot v = by
      classical
      exact if h : F.IsInForest then (h.existsUnique_root_reflTransGen v).choose else v := by
  unfold inForestRoot; rfl

/-- The component root `F.inForestRoot v` of any vertex `v` in a finite entering forest `F` is a
sink. -/
theorem IsInForest.inForestRoot_isSink [Finite V] {F : Digraph V} (h : F.IsInForest) (v : V) :
    F.IsSink (F.inForestRoot v) := by
  classical
  rw [inForestRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (h.existsUnique_root_reflTransGen v).choose_spec.1.1

/-- Every vertex `v` in a finite entering forest `F` reaches its component root `F.inForestRoot v`.
-/
theorem IsInForest.reflTransGen_inForestRoot [Finite V] {F : Digraph V} (h : F.IsInForest)
    (v : V) : ReflTransGen F.Adj v (F.inForestRoot v) := by
  classical
  rw [inForestRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact (h.existsUnique_root_reflTransGen v).choose_spec.1.2

/-- Any sink `r` reachable from `v` in a finite entering forest `F` equals `F.inForestRoot v`. -/
theorem IsInForest.inForestRoot_eq_of_isSink_of_reflTransGen [Finite V] {F : Digraph V}
    (h : F.IsInForest) {v r : V} (hr : F.IsSink r) (hvr : ReflTransGen F.Adj v r) :
    F.inForestRoot v = r := by
  classical
  rw [inForestRoot_def, dite_eq_left_of_eq_true (eq_true h)]
  exact ((h.existsUnique_root_reflTransGen v).unique
    (h.existsUnique_root_reflTransGen v).choose_spec.1 ⟨hr, hvr⟩)

/-- Every sink of a finite entering forest is its own component root. -/
@[simp] theorem IsInForest.inForestRoot_of_isSink [Finite V] {F : Digraph V} (h : F.IsInForest)
    {r : V} (hr : F.IsSink r) : F.inForestRoot r = r :=
  h.inForestRoot_eq_of_isSink_of_reflTransGen hr .refl

/-- Adjacent vertices in a finite entering forest have the same component root. -/
theorem IsInForest.inForestRoot_of_adj [Finite V] {F : Digraph V} (h : F.IsInForest)
    {u v : V} (huv : F.Adj u v) : F.inForestRoot u = F.inForestRoot v :=
  h.inForestRoot_eq_of_isSink_of_reflTransGen (h.inForestRoot_isSink v)
    (ReflTransGen.head huv (h.reflTransGen_inForestRoot v))

/-- Two vertices in a finite entering forest have the same component root if and only if they lie in
the same weakly connected component. -/
theorem IsInForest.inForestRoot_eq_iff_toWCC_eq [Finite V] {F : Digraph V} (h : F.IsInForest)
    (u v : V) : F.inForestRoot u = F.inForestRoot v ↔ F.toWCC u = F.toWCC v := by
  constructor
  · intro heq
    have hu := toWCC_eq_of_reflTransGen (h.reflTransGen_inForestRoot u)
    have hv := toWCC_eq_of_reflTransGen (h.reflTransGen_inForestRoot v)
    exact hu.trans (heq ▸ hv.symm)
  · intro hwcc
    have hwcc_rev : F.reverse.toWCC u = F.reverse.toWCC v := by
      simpa only [toWCC_eq_iff_reachable, toSimpleGraphInclusive_reverse] using hwcc
    have hr := (isOutForest_reverse_iff.mpr h).reflTransGen_of_isSource_of_toWCC_eq
      (r := F.inForestRoot u) (u := u) (v := v)
      (isSource_reverse_iff.mpr (h.inForestRoot_isSink u))
      (reflTransGen_reverse_iff.mpr (h.reflTransGen_inForestRoot u)) hwcc_rev
    exact (h.inForestRoot_eq_of_isSink_of_reflTransGen (h.inForestRoot_isSink u)
      (reflTransGen_reverse_iff.mp hr)).symm

/-- The vertex set `{v | ReflTransGen F.Adj v i}` of the inclusion-maximal subtree of `F`
rooted at vertex `i`. -/
def inSubtreeVerts (F : Digraph V) (i : V) : Set V := {v | ReflTransGen F.Adj v i}

lemma inSubtreeVerts_def (F : Digraph V) (i : V) :
    F.inSubtreeVerts i = {v | ReflTransGen F.Adj v i} := by
  unfold inSubtreeVerts; rfl

@[simp, grind =] theorem mem_inSubtreeVerts_iff {F : Digraph V} {i v : V} :
    v ∈ F.inSubtreeVerts i ↔ ReflTransGen F.Adj v i := by
  rw [inSubtreeVerts_def]; rfl

/-- Every vertex belongs to the maximal subtree rooted at itself. -/
theorem self_mem_inSubtreeVerts (F : Digraph V) (i : V) : i ∈ F.inSubtreeVerts i :=
  mem_inSubtreeVerts_iff.mpr .refl

/-- The inclusion-maximal subtree `T^F_i` of `F` rooted at `i`, packaged as `F.Subgraph`. -/
def inSubtree (F : Digraph V) (i : V) : F.Subgraph :=
  F.induceSubgraph (F.inSubtreeVerts i)

lemma inSubtree_def (F : Digraph V) (i : V) :
    F.inSubtree i = F.induceSubgraph (F.inSubtreeVerts i) := by
  unfold inSubtree; rfl

@[simp] theorem inSubtree_verts (F : Digraph V) (i : V) :
    (F.inSubtree i).verts = F.inSubtreeVerts i := by
  rw [inSubtree_def, induceSubgraph_verts]

private lemma reflTransGen_induce_inSubtreeVerts {F : Digraph V} {i x : V}
    (hx : ReflTransGen F.Adj x i) :
    ReflTransGen (F.induce (F.inSubtreeVerts i)).Adj
      ⟨x, mem_inSubtreeVerts_iff.mpr hx⟩ ⟨i, self_mem_inSubtreeVerts F i⟩ := by
  induction hx using ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b hab hbi ih => exact ReflTransGen.head (induce_adj.2 hab) ih

/-- In an entering forest `F`, for any vertex `i`, the induced subdigraph on `F.inSubtreeVerts i`
is a strict rooted in-tree rooted at `i`. -/
theorem IsInForest.isStrictRootedInTree_induce_inSubtreeVerts {F : Digraph V} (h : F.IsInForest)
    (i : V) :
    (F.induce (F.inSubtreeVerts i)).IsStrictRootedInTree ⟨i, self_mem_inSubtreeVerts F i⟩ := by
  refine ⟨h.isLoopless.induce _, fun ⟨w, hw⟩ hstep ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · exact h.isAcyclic i (TransGen.head' (induce_adj.mp hstep) (mem_inSubtreeVerts_iff.mp hw))
  · obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
      (reflTransGen_induce_inSubtreeVerts (mem_inSubtreeVerts_iff.mp hv))
    exact ⟨p, trivial, fun q _ ↦ (h.induce _).eq_of_arrowWalk q p⟩

/-- In a finite entering forest `F`, for any root `r ∈ F.inForestRoots`, `v ∈ F.inSubtreeVerts r`
if and only if `F.inForestRoot v = r`. -/
theorem IsInForest.mem_inSubtreeVerts_iff_inForestRoot_eq [Finite V] {F : Digraph V}
    (h : F.IsInForest) {r : V} (hr : r ∈ F.inForestRoots) (v : V) :
    v ∈ F.inSubtreeVerts r ↔ F.inForestRoot v = r :=
  ⟨fun hv ↦ h.inForestRoot_eq_of_isSink_of_reflTransGen hr hv,
   fun heq ↦ heq ▸ h.reflTransGen_inForestRoot v⟩

/-- In a finite entering forest `F`, the maximal subtrees rooted at distinct roots are pairwise
disjoint. -/
theorem IsInForest.pairwiseDisjoint_inSubtreeVerts [Finite V] {F : Digraph V} (h : F.IsInForest) :
    F.inForestRoots.PairwiseDisjoint F.inSubtreeVerts := by
  intro r₁ hr₁ r₂ hr₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hv₁ hv₂
  rw [h.mem_inSubtreeVerts_iff_inForestRoot_eq hr₁] at hv₁
  rw [h.mem_inSubtreeVerts_iff_inForestRoot_eq hr₂] at hv₂
  exact hne (hv₁.symm.trans hv₂)

/-- In a finite entering forest `F`, the maximal subtrees rooted at `F.inForestRoots` cover
`Set.univ`. -/
theorem IsInForest.biUnion_inSubtreeVerts_eq_univ [Finite V] {F : Digraph V} (h : F.IsInForest) :
    (⋃ r ∈ F.inForestRoots, F.inSubtreeVerts r) = Set.univ := by
  ext v
  simp only [Set.mem_iUnion, mem_inSubtreeVerts_iff, Set.mem_univ, iff_true]
  exact ⟨F.inForestRoot v, h.inForestRoot_isSink v, h.reflTransGen_inForestRoot v⟩

/-- In an entering forest `F`, if `F.Adj u v` and `v ∈ F.inSubtreeVerts i`, then
`u ∈ F.inSubtreeVerts i` (backward reachability closure for arbitrary `i`). -/
theorem mem_inSubtreeVerts_of_adj {F : Digraph V} {i u v : V} (huv : F.Adj u v)
    (hv : v ∈ F.inSubtreeVerts i) : u ∈ F.inSubtreeVerts i :=
  ReflTransGen.head huv hv

/-- In an entering forest `F`, if `r ∈ F.inForestRoots`, `F.Adj u v`, and `u ∈ F.inSubtreeVerts r`,
then `v ∈ F.inSubtreeVerts r` (forward component closure for root `r`). -/
theorem IsInForest.mem_inSubtreeVerts_of_root_of_adj {F : Digraph V} (h : F.IsInForest) {r u v : V}
    (hr : r ∈ F.inForestRoots) (huv : F.Adj u v) (hu : u ∈ F.inSubtreeVerts r) :
    v ∈ F.inSubtreeVerts r := by
  rcases (h.reflTransGen_iff_of_adj huv).mp hu with rfl | hv
  · exact (hr v huv).elim
  · exact hv

/-- For any root `r ∈ F.inForestRoots` of an entering forest `F`, no arc of `F` leaves
`F.inSubtreeVerts r`. -/
theorem IsInForest.extBoundary_inSubtreeVerts_eq_empty {F : Digraph V} (h : F.IsInForest)
    {r : V} (hr : r ∈ F.inForestRoots) : F.extBoundary (F.inSubtreeVerts r) = ∅ := by
  ext w
  simp only [mem_extBoundary_iff, mem_outImage_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨u, hur, huw⟩ hw
  exact hw (h.mem_inSubtreeVerts_of_root_of_adj hr huw hur)

/-- For any vertex `i` of `F`, no arc of `F` enters `F.inSubtreeVerts i`. -/
theorem inBoundary_inSubtreeVerts_eq_empty (F : Digraph V) (i : V) :
    F.reverse.extBoundary (F.inSubtreeVerts i) = ∅ := by
  ext u
  simp only [mem_extBoundary_iff, mem_outImage_iff, reverse_adj, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨w, hwr, huw⟩ hu
  exact hu (mem_inSubtreeVerts_of_adj huw hwr)

/-- Four-way equivalence characterizing when the restriction `F.induce S` of a finite entering
forest `F` to a nonempty subset `S` is a tree. -/
theorem IsInForest.induce_isInTree_tfae [Finite V] {F : Digraph V} (h : F.IsInForest)
    {S : Set V} (hS : S.Nonempty) :
    List.TFAE [
      (F.induce S).IsInTree,
      ∃ r : S, (F.induce S).IsStrictRootedInTree r,
      ∃! r : S, (F.induce S).IsSink r,
      (F.induce S).toSimpleGraphInclusive.IsTree
    ] := by
  have hF : (F.induce S).IsInForest := h.induce S
  tfae_have 2 → 1 := fun ⟨r, hr⟩ ↦ hr.isInTree
  tfae_have 1 → 2 := fun ⟨_, r, hr⟩ ↦ by
    refine ⟨r, hr.isLoopless, fun w hrw ↦ ?_, fun v ↦ ?_⟩
    · have hne : w ≠ r := fun heq ↦ hr.isLoopless r (heq ▸ hrw)
      obtain ⟨⟨p, -⟩, -, -⟩ := hr.2 w hne
      exact hF.isAcyclic r (TransGen.head' hrw (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩))
    · by_cases hvr : v = r
      · subst hvr
        exact ⟨.nil _, trivial, fun q _ ↦ hF.eq_of_arrowWalk q (.nil _)⟩
      · obtain ⟨⟨p, -⟩, -, -⟩ := hr.2 v hvr
        exact ⟨p, trivial, fun q _ ↦ hF.eq_of_arrowWalk q p⟩
  tfae_have 2 → 4 := fun ⟨r, hr⟩ ↦ hr.isTree_toSimpleGraphInclusive
  tfae_have 4 → 3 := fun htree ↦ by
    obtain ⟨x₀, hx₀⟩ := hS
    let r : S := (F.induce S).inForestRoot ⟨x₀, hx₀⟩
    refine ⟨r, hF.inForestRoot_isSink _, fun r' hr' ↦ ?_⟩
    have hreach : (F.induce S).toSimpleGraphInclusive.Reachable r' r :=
      htree.connected r' r
    have hwcc : (F.induce S).toWCC r' = (F.induce S).toWCC r :=
      toWCC_eq_iff_reachable.mpr hreach
    have heq := (hF.inForestRoot_eq_iff_toWCC_eq r' r).mpr hwcc
    rwa [hF.inForestRoot_of_isSink hr', hF.inForestRoot_of_isSink (hF.inForestRoot_isSink _)] at heq
  tfae_have 3 → 2 := fun ⟨r, hr, huniq⟩ ↦ by
    refine ⟨r, hF.isLoopless, hr, fun v ↦ ?_⟩
    have hvr : ReflTransGen (F.induce S).Adj v r := by
      have heq : (F.induce S).inForestRoot v = r := huniq _ (hF.inForestRoot_isSink v)
      exact heq ▸ hF.reflTransGen_inForestRoot v
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvr
    exact ⟨p, trivial, fun q _ ↦ hF.eq_of_arrowWalk q p⟩
  tfae_finish

end RootsAndSubtrees

section ArcReplacement
variable {V : Type*}

/-- Arc replacement `G^F_{\uparrow S}`: replaces outgoing arcs from vertices in `S` in `G` by
the outgoing arcs from those vertices in `F`. -/
def arcReplace (G F : Digraph V) (S : Set V) : Digraph V where
  Adj u v := (u ∈ S ∧ F.Adj u v) ∨ (u ∉ S ∧ G.Adj u v)

lemma arcReplace_def (G F : Digraph V) (S : Set V) :
    G.arcReplace F S = ⟨fun u v ↦ (u ∈ S ∧ F.Adj u v) ∨ (u ∉ S ∧ G.Adj u v)⟩ := by
  unfold arcReplace; rfl

@[simp, grind =] theorem arcReplace_adj (G F : Digraph V) (S : Set V) (u v : V) :
    (G.arcReplace F S).Adj u v ↔ (u ∈ S ∧ F.Adj u v) ∨ (u ∉ S ∧ G.Adj u v) := by
  rw [arcReplace_def]

/-- Inside `S`, outgoing adjacency in `G.arcReplace F S` agrees with `F`. -/
theorem arcReplace_adj_of_mem {G F : Digraph V} {S : Set V} {u : V} (hu : u ∈ S) (v : V) :
    (G.arcReplace F S).Adj u v ↔ F.Adj u v := by
  simp [hu]

/-- Outside `S`, outgoing adjacency in `G.arcReplace F S` agrees with `G`. -/
theorem arcReplace_adj_of_not_mem {G F : Digraph V} {S : Set V} {u : V} (hu : u ∉ S) (v : V) :
    (G.arcReplace F S).Adj u v ↔ G.Adj u v := by
  simp [hu]

/-- If `G ≤ D` and `F ≤ D`, then `G.arcReplace F S ≤ D`. -/
theorem arcReplace_le {G F D : Digraph V} (hG : G ≤ D) (hF : F ≤ D) (S : Set V) :
    G.arcReplace F S ≤ D := by
  intro u v huv
  rcases huv with ⟨_, h⟩ | ⟨_, h⟩
  · exact hF h
  · exact hG h

/-- If `G` and `F` are entering forests, then every vertex has at most one out-neighbor in
`G.arcReplace F S`. -/
theorem IsInForest.arcReplace_eq_of_adj_left {G F : Digraph V} (hG : G.IsInForest)
    (hF : F.IsInForest) (S : Set V) (u v₁ v₂ : V)
    (h₁ : (G.arcReplace F S).Adj u v₁) (h₂ : (G.arcReplace F S).Adj u v₂) : v₁ = v₂ := by
  by_cases hu : u ∈ S
  · exact hF.eq_of_adj_left ((arcReplace_adj_of_mem hu v₁).mp h₁)
      ((arcReplace_adj_of_mem hu v₂).mp h₂)
  · exact hG.eq_of_adj_left ((arcReplace_adj_of_not_mem hu v₁).mp h₁)
      ((arcReplace_adj_of_not_mem hu v₂).mp h₂)

/-- The root set of `G.arcReplace F S` decomposes into roots of `F` in `S` and roots of `G` outside
`S`. -/
@[simp] theorem arcReplace_inForestRoots (G F : Digraph V) (S : Set V) :
    (G.arcReplace F S).inForestRoots = (S ∩ F.inForestRoots) ∪ (Sᶜ ∩ G.inForestRoots) := by
  ext u
  simp only [mem_inForestRoots_iff, isSink_iff, arcReplace_adj, Set.mem_union, Set.mem_inter_iff,
    Set.mem_compl_iff]
  by_cases hu : u ∈ S <;> simp [hu]

private lemma arrowWalk_mem_comp_left {Q : Digraph V} {a b c : V}
    (p : TauCeti.ArrowWalk Q.AdjHom a b) (q : TauCeti.ArrowWalk Q.AdjHom b c)
    {z : V} (hz : z ∈ p.vertices) : z ∈ (p.comp q).vertices := by
  induction q with
  | nil => exact hz
  | @cons _ w q' e ih =>
    change z ∈ ((p.comp q').cons e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact .inl ih

private lemma arrowWalk_mem_comp_right {Q : Digraph V} {a b c : V}
    (p : TauCeti.ArrowWalk Q.AdjHom a b) (q : TauCeti.ArrowWalk Q.AdjHom b c)
    {z : V} (hz : z ∈ q.vertices) : z ∈ (p.comp q).vertices := by
  induction q with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hz
    subst hz
    exact @Quiver.Path.end_mem_vertices V ⟨Q.AdjHom⟩ a z p
  | @cons _ w q' e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    change z ∈ ((p.comp q').cons e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    rcases hz with hz' | rfl
    · exact .inl (ih hz')
    · exact .inr (List.mem_singleton.mpr rfl)

private lemma exists_exit_of_arcReplace_chain {F G : Digraph V} {D : Set V} :
    ∀ (l : List V) {a b : V}, l.IsChain (F.arcReplace G D).Adj →
      l.head? = some a → l.getLast? = some b → a ∈ D → b ∉ D →
      ∃ x ∈ G.extBoundary D, ReflTransGen F.Adj x b
  | [], _, _, _, h1, _, _, _ => by simp at h1
  | [u], a, b, _, h1, h2, ha, hb => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    subst h1 h2
    exact absurd ha hb
  | a :: c :: r, s, b, hc, h1, h2, hs, hb => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h2
    by_cases hcD : c ∈ D
    · exact exists_exit_of_arcReplace_chain (c :: r) hc.2 rfl h2 hcD hb
    · have hac : G.Adj a c := (arcReplace_adj_of_mem hs c).mp hc.1
      have hxb_or : (∀ z ∈ c :: r, z ∉ D) ∨ ∃ d ∈ c :: r, d ∈ D := by
        by_cases h : ∀ z ∈ c :: r, z ∉ D
        · exact .inl h
        · push Not at h; exact .inr h
      rcases hxb_or with hnoneD | ⟨d, hdmem, hdD⟩
      · refine ⟨c, ⟨⟨a, hs, hac⟩, hcD⟩, ?_⟩
        have hF : (c :: r).IsChain F.Adj :=
          List.isChain_iff_getElem.mpr fun i hi ↦
            (arcReplace_adj_of_not_mem (hnoneD _ (List.getElem_mem _)) _).mp
              ((List.isChain_iff_getElem.mp hc.2) i hi)
        exact isChain_adj_reflTransGen hF rfl h2
      · obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem hdmem
        have hsub : (d :: suff).IsChain (F.arcReplace G D).Adj := by
          rw [hsplit] at hc
          exact hc.2.right_of_append
        have hlast : (d :: suff).getLast? = some b := by
          have : c :: r = pref ++ (d :: suff) := hsplit
          rw [← h2, this, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d suff)]
        exact exists_exit_of_arcReplace_chain (d :: suff) hsub rfl hlast hdD hb
termination_by l => l.length
decreasing_by
  all_goals simp_all [List.length_append]

private lemma exists_entry_of_arcReplace_chain {F G : Digraph V} {D : Set V} :
    ∀ (l : List V) {a b : V}, l.IsChain (F.arcReplace G D).Adj →
      l.head? = some a → l.getLast? = some b → a ∉ D → b ∈ D →
      ∃ y ∈ F.reverse.extBoundary D, ReflTransGen F.Adj a y
  | [], _, _, _, h1, _, _, _ => by simp at h1
  | [u], a, b, _, h1, h2, ha, hb => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at h1 h2
    subst h1 h2
    exact absurd hb ha
  | a :: c :: r, s, b, hc, h1, h2, hs, hb => by
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at h2
    have hac : F.Adj a c := (arcReplace_adj_of_not_mem hs c).mp hc.1
    by_cases hcD : c ∈ D
    · exact ⟨a, ⟨⟨c, hcD, hac⟩, hs⟩, .refl⟩
    · obtain ⟨y, hy, hcy⟩ := exists_entry_of_arcReplace_chain (c :: r) hc.2 rfl h2 hcD hb
      exact ⟨y, hy, ReflTransGen.head hac hcy⟩

private def splitArrowWalk {Q : Digraph V} [DecidableEq V] :
    ∀ {a b : V} (p : TauCeti.ArrowWalk Q.AdjHom a b) {x : V}, x ∈ p.vertices →
      Σ' (p₁ : TauCeti.ArrowWalk Q.AdjHom a x) (p₂ : TauCeti.ArrowWalk Q.AdjHom x b),
        ∀ z, z ∈ p.vertices → z ∈ p₁.vertices ∨ z ∈ p₂.vertices
  | a, _, .nil _, x, hx => by
    have hxa : x = a := by simpa using hx
    subst hxa
    exact ⟨.nil _, .nil _, fun z hz ↦ .inl hz⟩
  | a, b, .cons p' e, x, hx => by
    by_cases hx' : x ∈ p'.vertices
    · obtain ⟨q₁, q₂, hmem⟩ := splitArrowWalk p' hx'
      refine ⟨q₁, q₂.cons e, fun z hz ↦ ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hz ⊢
      rcases hz with hz' | rfl
      · rcases hmem z hz' with h1 | h2
        · exact .inl h1
        · exact .inr (.inl h2)
      · exact .inr (.inr rfl)
    · have hxb : x = b := by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hx
        exact hx.resolve_left hx'
      subst hxb
      exact ⟨p'.cons e, .nil _, fun z hz ↦ .inl hz⟩

private lemma transGen_of_arrowWalk_pos {Q : Digraph V} {v : V}
    (c : TauCeti.ArrowWalk Q.AdjHom v v) (hc : 0 < c.length) : TransGen Q.Adj v v := by
  cases c with
  | nil => simp at hc
  | @cons _ _ p e =>
    exact TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩) e.down

private def mapArrowWalk {Q₁ Q₂ : Digraph V} (P : V → Prop)
    (hsub : ∀ u, P u → ∀ z, Q₁.Adj u z → Q₂.Adj u z) :
    ∀ {x y : V} (p : TauCeti.ArrowWalk Q₁.AdjHom x y), (∀ v ∈ p.vertices, P v) →
      Σ' (q : TauCeti.ArrowWalk Q₂.AdjHom x y), q.length = p.length := by
  let _ : Quiver V := ⟨Q₁.AdjHom⟩
  intro x y p
  induction p with
  | nil => intro _; exact ⟨.nil _, rfl⟩
  | @cons u z p' e ih =>
    intro hp
    have hcons : Quiver.Path.vertices (p'.cons e) = (Quiver.Path.vertices p').concat z :=
      Quiver.Path.vertices_cons p' e
    have hp' : ∀ v ∈ Quiver.Path.vertices p', P v := fun v hv ↦ by
      change ∀ v ∈ Quiver.Path.vertices (p'.cons e), P v at hp
      exact hp v (by rw [hcons, List.concat_eq_append, List.mem_append]; exact .inl hv)
    obtain ⟨q', hq'⟩ := ih hp'
    have hu : P u := by
      cases p' with
      | nil => exact hp' _ (List.mem_singleton.mpr rfl)
      | @cons _ _ p'' e' =>
        have hcons' : Quiver.Path.vertices (p''.cons e') = (Quiver.Path.vertices p'').concat u :=
          Quiver.Path.vertices_cons p'' e'
        exact hp' u (by
          rw [hcons', List.concat_eq_append, List.mem_append, List.mem_singleton]
          exact .inr rfl)
    exact ⟨q'.cons ⟨hsub u hu z e.down⟩, congrArg (· + 1) hq'⟩

private lemma arrowWalk_map_sub {Q₁ Q₂ : Digraph V} (P : V → Prop)
    (hsub : ∀ u, P u → ∀ z, Q₁.Adj u z → Q₂.Adj u z) {x y : V}
    (p : TauCeti.ArrowWalk Q₁.AdjHom x y) (hp : ∀ u ∈ p.vertices, P u) :
    ∃ q : TauCeti.ArrowWalk Q₂.AdjHom x y, q.length = p.length :=
  let ⟨q, hq⟩ := mapArrowWalk P hsub p hp
  ⟨q, hq⟩

/-- **Boundary-reachability criterion for arc replacement**: if `F` and `G` are entering forests
and in `F` no vertex of `F.reverse.extBoundary D` is reachable from `G.extBoundary D`, then
`F.arcReplace G D` is an entering forest. -/
theorem IsInForest.arcReplace_of_unreachable {F G : Digraph V} (hF : F.IsInForest)
    (hG : G.IsInForest) {D : Set V}
    (hunreach : ∀ x ∈ G.extBoundary D, ∀ y ∈ F.reverse.extBoundary D, ¬ ReflTransGen F.Adj x y) :
    (F.arcReplace G D).IsInForest := by
  classical
  refine ⟨?_, hF.arcReplace_eq_of_adj_left hG D⟩
  intro v hvv
  let H := F.arcReplace G D
  obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hvv
  obtain ⟨pwv⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hwv
  let c : TauCeti.ArrowWalk H.AdjHom w w := pwv.cons ⟨hvw⟩
  have hc_pos : 0 < c.length := Nat.succ_pos _
  by_cases hallD : ∀ u ∈ c.vertices, u ∈ D
  · obtain ⟨cG, hlen⟩ := arrowWalk_map_sub (· ∈ D)
      (fun u hu z hab ↦ (arcReplace_adj_of_mem hu z).mp hab) c hallD
    exact hG.isAcyclic w (transGen_of_arrowWalk_pos cG (hlen ▸ hc_pos))
  · push Not at hallD
    obtain ⟨u₀, hu₀c, hu₀D⟩ := hallD
    by_cases hnoneD : ∀ u ∈ c.vertices, u ∉ D
    · obtain ⟨cF, hlen⟩ := arrowWalk_map_sub (· ∉ D)
        (fun u hu z hab ↦ (arcReplace_adj_of_not_mem hu z).mp hab) c hnoneD
      exact hF.isAcyclic w (transGen_of_arrowWalk_pos cF (hlen ▸ hc_pos))
    · push Not at hnoneD
      obtain ⟨d₀, hd₀c, hd₀D⟩ := hnoneD
      obtain ⟨p₁, p₂, hmem⟩ := splitArrowWalk c hd₀c
      let c' : TauCeti.ArrowWalk H.AdjHom d₀ d₀ := p₂.comp p₁
      have hu₀' : u₀ ∈ c'.vertices := by
        rcases hmem u₀ hu₀c with hu | hu
        · exact arrowWalk_mem_comp_right p₂ p₁ hu
        · exact arrowWalk_mem_comp_left p₂ p₁ hu
      obtain ⟨pref, suff, hsplit⟩ := List.append_of_mem hu₀'
      have hc'chain : c'.vertices.IsChain H.Adj := isChain_vertices c'
      have hp1 : (pref ++ [u₀]).IsChain H.Adj := by
        have h' := hc'chain
        rw [hsplit] at h'
        have heq : pref ++ u₀ :: suff = (pref ++ [u₀]) ++ suff := by simp
        rw [heq] at h'
        exact h'.left_of_append
      have hp1_head : (pref ++ [u₀]).head? = some d₀ := by
        have hhd : c'.vertices.head? = some d₀ := @Quiver.Path.vertices_head? V ⟨H.AdjHom⟩ d₀ d₀ c'
        rw [hsplit] at hhd
        cases pref with
        | nil =>
          simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhd
          exact absurd (hhd ▸ hd₀D) hu₀D
        | cons _ _ =>
          simp only [List.cons_append, List.head?_cons] at hhd ⊢
          exact hhd
      have hp2 : (u₀ :: suff).IsChain H.Adj := by
        have h' := hc'chain
        rw [hsplit] at h'
        exact h'.right_of_append
      have hp2_last : (u₀ :: suff).getLast? = some d₀ := by
        have hlt : c'.vertices.getLast? = some d₀ := c'.vertices_getLast?
        rw [hsplit, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u₀ suff)] at hlt
        exact hlt
      obtain ⟨x, hx, hxu₀⟩ := exists_exit_of_arcReplace_chain (pref ++ [u₀])
        hp1 hp1_head List.getLast?_concat hd₀D hu₀D
      obtain ⟨y, hy, hu₀y⟩ := exists_entry_of_arcReplace_chain (u₀ :: suff)
        hp2 rfl hp2_last hu₀D hd₀D
      exact hunreach x hx y hy (hxu₀.trans hu₀y)

/-- **Empty incoming boundary corollary**: if no arc of `F` enters `D`, then `F.arcReplace G D`
is an entering forest. -/
theorem IsInForest.arcReplace_of_inBoundary_eq_empty {F G : Digraph V} (hF : F.IsInForest)
    (hG : G.IsInForest) {D : Set V} (hin : F.reverse.extBoundary D = ∅) :
    (F.arcReplace G D).IsInForest :=
  hF.arcReplace_of_unreachable hG fun _ _ y hy ↦ by simp [hin] at hy

/-- **Empty outgoing boundary corollary**: if no arc of `G` leaves `D`, then `F.arcReplace G D`
is an entering forest. -/
theorem IsInForest.arcReplace_of_outBoundary_eq_empty {F G : Digraph V} (hF : F.IsInForest)
    (hG : G.IsInForest) {D : Set V} (hout : G.extBoundary D = ∅) :
    (F.arcReplace G D).IsInForest :=
  hF.arcReplace_of_unreachable hG fun x hx _ _ ↦ by simp [hout] at hx

private lemma IsInForest.reflTransGen_mem_of_root {F : Digraph V} (h : F.IsInForest) {r x y : V}
    (hr : r ∈ F.inForestRoots) (hx : x ∈ F.inSubtreeVerts r) (hxy : ReflTransGen F.Adj x y) :
    y ∈ F.inSubtreeVerts r := by
  induction hxy with
  | refl => exact hx
  | @tail a b _ hab ih => exact h.mem_inSubtreeVerts_of_root_of_adj hr hab ih

private lemma reflTransGen_not_mem_of_vertex {F : Digraph V} {i x y : V}
    (hx : x ∉ F.inSubtreeVerts i) (hxy : ReflTransGen F.Adj x y) :
    y ∉ F.inSubtreeVerts i := by
  induction hxy with
  | refl => exact hx
  | @tail a b _ hab ih => exact fun hb ↦ ih (mem_inSubtreeVerts_of_adj hab hb)

/-- **Component arc replacement**: replacing outgoing arcs on a connected component
`D = F.inSubtreeVerts r` of `F` yields entering forests `F.arcReplace G D` and
`G.arcReplace F D`. -/
theorem IsInForest.arcReplace_of_component {F G : Digraph V} (hF : F.IsInForest) (hG : G.IsInForest)
    {r : V} (hr : r ∈ F.inForestRoots) :
    (F.arcReplace G (F.inSubtreeVerts r)).IsInForest ∧
      (G.arcReplace F (F.inSubtreeVerts r)).IsInForest :=
  ⟨hF.arcReplace_of_inBoundary_eq_empty hG (inBoundary_inSubtreeVerts_eq_empty F r),
   hG.arcReplace_of_outBoundary_eq_empty hF (hF.extBoundary_inSubtreeVerts_eq_empty hr)⟩

/-- **Component intersection arc replacement**: replacing outgoing arcs on
`D = F.inSubtreeVerts r₁ ∩ G.inSubtreeVerts r₂` yields entering forests `F.arcReplace G D` and
`G.arcReplace F D`. -/
theorem IsInForest.arcReplace_of_inter_components {F G : Digraph V} (hF : F.IsInForest)
    (hG : G.IsInForest) {r₁ r₂ : V} (hr₁ : r₁ ∈ F.inForestRoots) (hr₂ : r₂ ∈ G.inForestRoots) :
    let D := F.inSubtreeVerts r₁ ∩ G.inSubtreeVerts r₂
    (F.arcReplace G D).IsInForest ∧ (G.arcReplace F D).IsInForest := by
  have hhalf : ∀ {F' G' : Digraph V}, F'.IsInForest → G'.IsInForest →
      ∀ {a₁ a₂ : V}, a₁ ∈ F'.inForestRoots → a₂ ∈ G'.inForestRoots →
      (F'.arcReplace G' (F'.inSubtreeVerts a₁ ∩ G'.inSubtreeVerts a₂)).IsInForest := by
    intro F' G' hF' hG' a₁ a₂ _ ha₂
    apply hF'.arcReplace_of_unreachable hG'
    rintro x ⟨⟨_, ⟨_, hu2⟩, hux⟩, hxD⟩ y ⟨⟨d, ⟨hd1, _⟩, hyd⟩, _⟩ hxy
    have hx2 : x ∈ G'.inSubtreeVerts a₂ := hG'.mem_inSubtreeVerts_of_root_of_adj ha₂ hux hu2
    have hx1 : x ∉ F'.inSubtreeVerts a₁ := fun h ↦ hxD ⟨h, hx2⟩
    have hy1 : y ∈ F'.inSubtreeVerts a₁ := mem_inSubtreeVerts_of_adj hyd hd1
    exact reflTransGen_not_mem_of_vertex hx1 hxy hy1
  refine ⟨hhalf hF hG hr₁ hr₂, ?_⟩
  show (G.arcReplace F (F.inSubtreeVerts r₁ ∩ G.inSubtreeVerts r₂)).IsInForest
  rw [Set.inter_comm]
  exact hhalf hG hF hr₂ hr₁

/-- **Component difference arc replacement**: replacing outgoing arcs on
`D = F.inSubtreeVerts r₁ \ G.inSubtreeVerts r₂` yields entering forests `F.arcReplace G D` and
`G.arcReplace F D`. -/
theorem IsInForest.arcReplace_of_sdiff_components {F G : Digraph V} (hF : F.IsInForest)
    (hG : G.IsInForest) {r₁ r₂ : V} (hr₁ : r₁ ∈ F.inForestRoots) (hr₂ : r₂ ∈ G.inForestRoots) :
    let D := F.inSubtreeVerts r₁ \ G.inSubtreeVerts r₂
    (F.arcReplace G D).IsInForest ∧ (G.arcReplace F D).IsInForest := by
  constructor
  · apply hF.arcReplace_of_unreachable hG
    rintro x ⟨⟨_, ⟨_, hu2⟩, hux⟩, hxD⟩ y ⟨⟨d, ⟨hd1, _⟩, hyd⟩, _⟩ hxy
    have hx2 : x ∉ G.inSubtreeVerts r₂ := fun hx ↦ hu2 (mem_inSubtreeVerts_of_adj hux hx)
    have hx1 : x ∉ F.inSubtreeVerts r₁ := fun hx ↦ hxD ⟨hx, hx2⟩
    have hy1 : y ∈ F.inSubtreeVerts r₁ := mem_inSubtreeVerts_of_adj hyd hd1
    exact reflTransGen_not_mem_of_vertex hx1 hxy hy1
  · apply hG.arcReplace_of_unreachable hF
    rintro x ⟨⟨_, ⟨hu1, _⟩, hux⟩, hxD⟩ y ⟨⟨d, ⟨_, hd2⟩, hyd⟩, _⟩ hxy
    have hx1 : x ∈ F.inSubtreeVerts r₁ := hF.mem_inSubtreeVerts_of_root_of_adj hr₁ hux hu1
    have hx2 : x ∈ G.inSubtreeVerts r₂ := by
      by_contra h
      exact hxD ⟨hx1, h⟩
    have hy2 : y ∈ G.inSubtreeVerts r₂ := hG.reflTransGen_mem_of_root hr₂ hx2 hxy
    exact hd2 (hG.mem_inSubtreeVerts_of_root_of_adj hr₂ hyd hy2)

/-- **Subset of component intersection arc replacement**: if
`D ⊆ F.inSubtreeVerts r₁ ∩ G.inSubtreeVerts r₂` has empty incoming `F`-boundary and outgoing
`F`-boundary contained in `F.inSubtreeVerts r₁ \ G.inSubtreeVerts r₂`, then both `F.arcReplace G D`
and `G.arcReplace F D` are entering forests. -/
theorem IsInForest.arcReplace_of_subset_inter_components {F G : Digraph V} (hF : F.IsInForest)
    (hG : G.IsInForest) {r₁ r₂ : V}
    {D : Set V} (hD : D ⊆ F.inSubtreeVerts r₁ ∩ G.inSubtreeVerts r₂)
    (hin : F.reverse.extBoundary D = ∅)
    (hout : F.extBoundary D ⊆ F.inSubtreeVerts r₁ \ G.inSubtreeVerts r₂) :
    (F.arcReplace G D).IsInForest ∧ (G.arcReplace F D).IsInForest := by
  refine ⟨hF.arcReplace_of_inBoundary_eq_empty hG hin, hG.arcReplace_of_unreachable hF ?_⟩
  rintro x hx y ⟨⟨d, hdD, hyd⟩, _⟩ hxy
  have hx2 : x ∉ G.inSubtreeVerts r₂ := (hout hx).2
  have hy2 : y ∉ G.inSubtreeVerts r₂ := reflTransGen_not_mem_of_vertex hx2 hxy
  exact hy2 (mem_inSubtreeVerts_of_adj hyd (hD hdD).2)

/-- **Subset of component difference arc replacement**: if
`D ⊆ F.inSubtreeVerts r₁ \ G.inSubtreeVerts r₂` has empty incoming `F`-boundary and outgoing
`F`-boundary contained in `G.inSubtreeVerts r₂` for a root `r₂ ∈ G.inForestRoots`, then both
`F.arcReplace G D` and `G.arcReplace F D` are entering forests. -/
theorem IsInForest.arcReplace_of_subset_sdiff_components {F G : Digraph V} (hF : F.IsInForest)
    (hG : G.IsInForest) {r₁ r₂ : V} (hr₂ : r₂ ∈ G.inForestRoots)
    {D : Set V} (hD : D ⊆ F.inSubtreeVerts r₁ \ G.inSubtreeVerts r₂)
    (hin : F.reverse.extBoundary D = ∅) (hout : F.extBoundary D ⊆ G.inSubtreeVerts r₂) :
    (F.arcReplace G D).IsInForest ∧ (G.arcReplace F D).IsInForest := by
  refine ⟨hF.arcReplace_of_inBoundary_eq_empty hG hin, hG.arcReplace_of_unreachable hF ?_⟩
  rintro x hx y ⟨⟨d, hdD, hyd⟩, _⟩ hxy
  have hy2 : y ∈ G.inSubtreeVerts r₂ := hG.reflTransGen_mem_of_root hr₂ (hout hx) hxy
  exact (hD hdD).2 (hG.mem_inSubtreeVerts_of_root_of_adj hr₂ hyd hy2)

end ArcReplacement

section OutgoingArcCuts
variable {V : Type*}

/-- The spanning subdigraph obtained from `F` by deleting all outgoing arcs from vertices in `A`. -/
def cutOutArcs (F : Digraph V) (A : Set V) : Digraph V where
  Adj u v := u ∉ A ∧ F.Adj u v

lemma cutOutArcs_def (F : Digraph V) (A : Set V) :
    F.cutOutArcs A = ⟨fun u v ↦ u ∉ A ∧ F.Adj u v⟩ := by
  unfold cutOutArcs; rfl

@[simp, grind =] theorem cutOutArcs_adj (F : Digraph V) (A : Set V) (u v : V) :
    (F.cutOutArcs A).Adj u v ↔ u ∉ A ∧ F.Adj u v := by
  rw [cutOutArcs_def]

/-- Deleting outgoing arcs from `A` yields a spanning subdigraph of `F`. -/
theorem cutOutArcs_le (F : Digraph V) (A : Set V) : F.cutOutArcs A ≤ F :=
  fun _ _ h ↦ h.2

/-- Reachability in `F.cutOutArcs A` implies reachability in `F`. -/
theorem reflTransGen_of_cutOutArcs {F : Digraph V} {A : Set V} {u v : V}
    (h : ReflTransGen (F.cutOutArcs A).Adj u v) : ReflTransGen F.Adj u v :=
  @ReflTransGen.mono V _ _ (F.cutOutArcs_le A) u v h

/-- Deleting outgoing arcs from `A` preserves the entering-forest property. -/
theorem IsInForest.cutOutArcs {F : Digraph V} (h : F.IsInForest) (A : Set V) :
    (F.cutOutArcs A).IsInForest :=
  h.anti (F.cutOutArcs_le A)

/-- If `A` contains every root of `F`, then the root set of `F.cutOutArcs A` equals `A`. -/
@[simp] theorem inForestRoots_cutOutArcs {F : Digraph V} {A : Set V}
    (hroots : F.inForestRoots ⊆ A) : (F.cutOutArcs A).inForestRoots = A := by
  ext u
  constructor
  · intro h
    by_contra hu
    exact hu (hroots fun v hv ↦ h v ⟨hu, hv⟩)
  · intro hu v ⟨hnot, _⟩
    exact hnot hu

/-- For any vertex `v`, the subdigraph of an entering forest `F` induced on `{v}` is a tree. -/
theorem IsInForest.induce_singleton_isInTree {F : Digraph V} (h : F.IsInForest) (v : V) :
    (F.induce ({v} : Set V)).IsInTree := by
  refine ⟨h.isLoopless.induce _, ⟨v, rfl⟩, h.isLoopless.induce _, fun ⟨w, hw⟩ hne ↦ ?_⟩
  exfalso
  exact hne (Subtype.ext hw)

/-- Characterization of when `F.induce S` is an entering tree via unique sink in `S`. -/
theorem IsInForest.induce_isInTree_iff_existsUnique_sink [Finite V] {F : Digraph V}
    (h : F.IsInForest) {S : Set V} (hS : S.Nonempty) :
    (F.induce S).IsInTree ↔ ∃! r : S, (F.induce S).IsSink r :=
  (h.induce_isInTree_tfae hS).out 1 3

/-- For a `1`-component entering forest `F` on a nonempty finite vertex set, `F.induce Set.univ`
is an entering tree. -/
theorem IsInForest.induce_univ_isInTree [Finite V] [Nonempty V] {F : Digraph V}
    (h : F.IsInForest) (hcnt : F.inForestRootCount = 1) :
    (F.induce Set.univ).IsInTree := by
  obtain ⟨r, hr⟩ := Set.ncard_eq_one.mp hcnt
  have hr_root : r ∈ F.inForestRoots := hr ▸ Set.mem_singleton r
  refine (h.induce_isInTree_iff_existsUnique_sink Set.univ_nonempty).mpr
    ⟨⟨r, trivial⟩, fun ⟨w, _⟩ hadj ↦ hr_root w (induce_adj.mp hadj), ?_⟩
  rintro ⟨r', _⟩ hr'
  have hr'_root : r' ∈ F.inForestRoots := fun w hw ↦ hr' ⟨w, trivial⟩ (induce_adj.mpr hw)
  have hmem : r' ∈ ({r} : Set V) := hr ▸ hr'_root
  exact Subtype.ext (Set.mem_singleton_iff.mp hmem)

/-- Outgoing adjacency predicate of `F.arcReplace G D` inside `D`. -/
lemma adj_arcReplace_eq_of_mem {F G : Digraph V} {D : Set V} {u : V} (hu : u ∈ D) :
    (F.arcReplace G D).Adj u = G.Adj u := by
  ext v
  exact arcReplace_adj_of_mem hu v

/-- Outgoing adjacency predicate of `F.arcReplace G D` outside `D`. -/
lemma adj_arcReplace_eq_of_not_mem {F G : Digraph V} {D : Set V} {u : V} (hu : u ∉ D) :
    (F.arcReplace G D).Adj u = F.Adj u := by
  ext v
  exact arcReplace_adj_of_not_mem hu v

/-- Induced subdigraph `F.induce E` depends only on `F.Adj u` for `u ∈ E`. -/
lemma induce_eq_of_forall_mem {F G : Digraph V} {E : Set V}
    (h : ∀ u ∈ E, F.Adj u = G.Adj u) : F.induce E = G.induce E := by
  ext a b
  rw [F.induce_adj, G.induce_adj]
  exact Iff.of_eq (congrArg (fun p : V → Prop ↦ p b.val) (h a.val a.property))

/-- If `x ∈ F.inSubtreeVerts r` and `x ∈ D` while `r ∉ D`, then the unique `F`-path from `x` to
`r` exits `D` via some arc `F.Adj u v` with `u ∈ D` and `v ∉ D`. -/
lemma exists_exit_arc_of_mem_inSubtreeVerts {F : Digraph V} {x r : V} {D : Set V}
    (hxr : ReflTransGen F.Adj x r) (hx : x ∈ D) (hr : r ∉ D) :
    ∃ u ∈ D, ∃ v ∉ D, F.Adj u v := by
  induction hxr using ReflTransGen.head_induction_on with
  | refl => exact absurd hx hr
  | @head a b hab _ ih =>
    by_cases hb : b ∈ D
    · exact ih hb
    · exact ⟨a, hx, b, hb, hab⟩

/-- If `x ∈ F.inSubtreeVerts r` and `x ∉ D` while `r ∈ D`, then the unique `F`-path from `x` to
`r` enters `D` via some arc `F.Adj u v` with `u ∉ D` and `v ∈ D`. -/
lemma exists_entry_arc_of_mem_inSubtreeVerts {F : Digraph V} {x r : V} {D : Set V}
    (hxr : ReflTransGen F.Adj x r) (hx : x ∉ D) (hr : r ∈ D) :
    ∃ u ∉ D, ∃ v ∈ D, F.Adj u v := by
  induction hxr using ReflTransGen.head_induction_on with
  | refl => exact absurd hr hx
  | @head a b hab _ ih =>
    by_cases hb : b ∈ D
    · exact ⟨a, hx, b, hb, hab⟩
    · exact ih hb

end OutgoingArcCuts

section InForestDim
variable {V : Type*}

/-- The *in-forest dimension* `d(D)` of a digraph `D`: the minimum possible number of trees in a
spanning entering forest `F ≤ D`. -/
@[expose] noncomputable def inForestDim (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Digraph V, F ≤ D ∧ F.IsInForest ∧ F.inForestTreeCount = k}

/-- Definitional unfolding of `Digraph.inForestDim`. -/
theorem inForestDim_def (D : Digraph V) :
    D.inForestDim =
      sInf {k : ℕ | ∃ F : Digraph V, F ≤ D ∧ F.IsInForest ∧ F.inForestTreeCount = k} := rfl

/-- Every digraph admits at least one spanning entering forest (namely `⊥`), ensuring that the
defining `sInf` of `Digraph.inForestDim` is taken over a nonempty set of natural numbers. -/
theorem exists_spanning_isInForest (D : Digraph V) :
    {k : ℕ | ∃ F : Digraph V, F ≤ D ∧ F.IsInForest ∧ F.inForestTreeCount = k}.Nonempty :=
  ⟨(⊥ : Digraph V).inForestTreeCount, ⊥, bot_le, isInForest_bot, rfl⟩

/-- Every digraph `D` possesses a spanning entering forest attaining `D.inForestDim` trees. -/
theorem exists_isInForest_inForestTreeCount_eq_inForestDim (D : Digraph V) :
    ∃ F : Digraph V, F ≤ D ∧ F.IsInForest ∧ F.inForestTreeCount = D.inForestDim :=
  Nat.sInf_mem (exists_spanning_isInForest D)

/-- Every spanning entering forest `F ≤ D` has at least `D.inForestDim` trees. -/
theorem inForestDim_le_of_isInForest {D F : Digraph V} (hle : F ≤ D) (hF : F.IsInForest) :
    D.inForestDim ≤ F.inForestTreeCount :=
  Nat.sInf_le ⟨F, hle, hF, rfl⟩

/-- Adding arcs to a digraph can only decrease or preserve its in-forest dimension. -/
theorem inForestDim_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₂.inForestDim ≤ D₁.inForestDim := by
  obtain ⟨F, hFD₁, hF, hcnt⟩ := exists_isInForest_inForestTreeCount_eq_inForestDim D₁
  exact hcnt ▸ inForestDim_le_of_isInForest (hFD₁.trans hle) hF

/-- Removing self-loops leaves `Digraph.inForestDim` unchanged. -/
theorem inForestDim_loopless (D : Digraph V) : D.loopless.inForestDim = D.inForestDim := by
  apply le_antisymm
  · obtain ⟨F, hFD, hF, hcnt⟩ := exists_isInForest_inForestTreeCount_eq_inForestDim D
    have hFloopless : F ≤ D.loopless := fun u v huv ↦
      ⟨hFD huv, hF.isLoopless.ne_of_adj huv⟩
    exact hcnt ▸ inForestDim_le_of_isInForest hFloopless hF
  · exact inForestDim_anti D.loopless_le

private inductive ReachSteps (D : Digraph V) (R : Set V) : ℕ → V → Prop
  | zero {v : V} : v ∈ R → ReachSteps D R 0 v
  | succ {n : ℕ} {u w : V} : D.Adj u w → ReachSteps D R n w → ReachSteps D R (n + 1) u

private lemma exists_reachSteps_of_reflTransGen {D : Digraph V} {R : Set V} {u r : V}
    (hr : r ∈ R) (h : ReflTransGen D.Adj u r) : ∃ n : ℕ, ReachSteps D R n u := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero hr⟩
  | head hxy _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ hxy hn⟩

private lemma sinkSCCCount_le_inForestTreeCount [Finite V] {D F : Digraph V}
    (hle : F ≤ D) (hF : F.IsInForest) : D.sinkSCCCount ≤ F.inForestTreeCount := by
  rw [hF.inForestTreeCount_eq_ncard_sinkSet, sinkSCCCount_def]
  have hex : ∀ C : {C : D.SCC // C.IsSink}, ∃ r : V, r ∈ C.val.carrier ∧ r ∈ F.sinkSet := by
    intro ⟨C, hCsink⟩
    have : Nonempty C.carrier := C.carrier_nonempty.to_subtype
    obtain ⟨⟨r, hrC⟩, hrsink_ind⟩ := (hF.isAcyclic.induce C.carrier).exists_isSink
    refine ⟨r, hrC, fun w hrw ↦ ?_⟩
    have hwC : w ∈ C.carrier := hCsink.mem_carrier_of_adj hrC (hle hrw)
    exact hrsink_ind ⟨w, hwC⟩ (induce_adj.mpr hrw)
  choose φ hφ using hex
  have hinj : Injective (fun C : {C : D.SCC // C.IsSink} ↦
      (⟨φ C, (hφ C).2⟩ : F.sinkSet)) := by
    intro C₁ C₂ heq
    have hval : φ C₁ = φ C₂ := congrArg Subtype.val heq
    have hmem₁ : φ C₁ ∈ C₁.val.carrier := (hφ C₁).1
    have hmem₂ : φ C₁ ∈ C₂.val.carrier := hval ▸ (hφ C₂).1
    exact Subtype.ext (hmem₁.symm.trans hmem₂)
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ hinj

private lemma exists_spanning_isInForest_sinkSCCCount [Finite V] (D : Digraph V) :
    ∃ F : Digraph V, F ≤ D ∧ F.IsInForest ∧ F.inForestTreeCount = D.sinkSCCCount := by
  classical
  let SinkSCC := {C : D.SCC // C.IsSink}
  have hrep_ex : ∀ C : SinkSCC, ∃ r : V, r ∈ C.val.carrier := fun C ↦ C.val.carrier_nonempty
  choose rep hrep using hrep_ex
  let R : Set V := Set.range rep
  have hrep_inj : Injective rep := by
    intro C₁ C₂ heq
    have h₁ : rep C₁ ∈ C₁.val.carrier := hrep C₁
    have h₂ : rep C₁ ∈ C₂.val.carrier := heq ▸ hrep C₂
    exact Subtype.ext (h₁.symm.trans h₂)
  have hreach : ∀ v : V, ∃ n : ℕ, ReachSteps D R n v := fun v ↦ by
    obtain ⟨S, hSsink, hle_S⟩ := D.exists_isSink_le (D.toSCC v)
    let C : SinkSCC := ⟨S, hSsink⟩
    have hpath : ReflTransGen D.Adj v (rep C) := by
      have hto : D.toSCC (rep C) = S := hrep C
      rw [← hto] at hle_S
      exact toSCC_le_iff.mp hle_S
    exact exists_reachSteps_of_reflTransGen ⟨C, rfl⟩ hpath
  let dist : V → ℕ := fun v ↦ Nat.find (hreach v)
  have hdist_zero_iff : ∀ v : V, dist v = 0 ↔ v ∈ R := fun v ↦ by
    constructor
    · intro h0
      have hspec : ReachSteps D R 0 v := h0 ▸ Nat.find_spec (hreach v)
      cases hspec with | zero hv => exact hv
    · intro hv
      exact Nat.eq_zero_of_le_zero (Nat.find_min' (hreach v) (.zero hv))
  have hstep : ∀ v : V, v ∉ R → ∃ w : V, D.Adj v w ∧ dist w < dist v := fun v hv ↦ by
    have hne0 : dist v ≠ 0 := mt (hdist_zero_iff v).mp hv
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
    have hspec : ReachSteps D R (m + 1) v := by
      have hs := Nat.find_spec (hreach v); dsimp [dist] at hm; rwa [hm] at hs
    cases hspec with
    | succ hvw hw =>
      refine ⟨_, hvw, ?_⟩
      have hle : dist _ ≤ m := Nat.find_min' (hreach _) hw
      omega
  let nxt : V → V := fun v ↦ if hv : v ∈ R then v else (hstep v hv).choose
  let F : Digraph V := ⟨fun u w ↦ u ∉ R ∧ w = nxt u⟩
  have hFD : F ≤ D := by
    rintro u w ⟨hu, rfl⟩
    simpa [nxt, hu] using (hstep u hu).choose_spec.1
  have hF_decr : ∀ {u w : V}, F.Adj u w → dist w < dist u := by
    rintro u w ⟨hu, rfl⟩
    simpa [nxt, hu] using (hstep u hu).choose_spec.2
  have hF_trans_decr : ∀ {u w : V}, TransGen F.Adj u w → dist w < dist u := by
    intro u w htr
    induction htr with
    | single h => exact hF_decr h
    | tail _ hbc ih => exact (hF_decr hbc).trans ih
  have hF_in : F.IsInForest := by
    refine ⟨fun v hvv ↦ (lt_irrefl (dist v)) (hF_trans_decr hvv), ?_⟩
    intro u w₁ w₂ h₁ h₂
    exact h₁.2.trans h₂.2.symm
  have hFsinks : F.sinkSet = R := by
    ext v
    simp only [mem_sinkSet_iff, IsSink]
    exact ⟨fun hs ↦ by_contra fun hvR ↦ hs (nxt v) ⟨hvR, rfl⟩,
      fun hvR _ ⟨hne, _⟩ ↦ hne hvR⟩
  refine ⟨F, hFD, hF_in, ?_⟩
  rw [hF_in.inForestTreeCount_eq_ncard_sinkSet, hFsinks, sinkSCCCount_def, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofInjective rep hrep_inj).symm

/-- **Sink-SCC Theorem for In-Forest Dimension**: on any finite vertex type, the in-forest
dimension `D.inForestDim` equals the number of sink strongly connected components `D.sinkSCCCount`.
-/
theorem inForestDim_eq_sinkSCCCount [Finite V] (D : Digraph V) :
    D.inForestDim = D.sinkSCCCount := by
  apply le_antisymm
  · obtain ⟨F, hFD, hF, hcnt⟩ := exists_spanning_isInForest_sinkSCCCount D
    exact hcnt ▸ inForestDim_le_of_isInForest hFD hF
  · obtain ⟨F, hFD, hF, hcnt⟩ := exists_isInForest_inForestTreeCount_eq_inForestDim D
    exact hcnt ▸ sinkSCCCount_le_inForestTreeCount hFD hF

/-- On a nonempty finite vertex type, every digraph has in-forest dimension at least `1`. -/
theorem one_le_inForestDim [Finite V] [Nonempty V] (D : Digraph V) : 1 ≤ D.inForestDim := by
  obtain ⟨F, _, hF, hcnt⟩ := exists_isInForest_inForestTreeCount_eq_inForestDim D
  exact hcnt ▸ hF.one_le_inForestTreeCount

/-- On a finite vertex type, the in-forest dimension of `D` is at most `Fintype.card V`. -/
theorem inForestDim_le_card [Fintype V] (D : Digraph V) : D.inForestDim ≤ Fintype.card V := by
  obtain ⟨F, _, hF, hcnt⟩ := exists_isInForest_inForestTreeCount_eq_inForestDim D
  exact hcnt ▸ hF.inForestTreeCount_le_card

/-- For the symmetric digraph of an undirected simple graph `G`, the in-forest dimension equals
the number of connected components `Nat.card G.ConnectedComponent`. -/
theorem inForestDim_toDigraph_eq_card_connectedComponent [Finite V] (G : SimpleGraph V) :
    (SimpleGraph.toDigraph G).inForestDim = Nat.card G.ConnectedComponent := by
  rw [inForestDim_eq_sinkSCCCount, sinkSCCCount_def]
  have hsymm : (SimpleGraph.toDigraph G).IsSymmetric := fun _ _ h ↦ h.symm
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (isSink_of_isSymmetric hsymm))]
  have hreach_iff : ∀ u v : V,
      (SimpleGraph.toDigraph G).toSCC u = (SimpleGraph.toDigraph G).toSCC v ↔
        G.Reachable u v := by
    intro u v
    rw [toSCC_eq_iff]
    have h1 : ∀ {x y : V}, ReflTransGen G.Adj x y → G.Reachable x y := fun h ↦ by
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | tail _ hbc ih => exact ih.trans (SimpleGraph.Adj.reachable hbc)
    have h2 : ∀ {x y : V}, G.Reachable x y → ReflTransGen G.Adj x y := by
      rintro x y ⟨p⟩
      induction p with
      | nil => exact .refl
      | cons hab _ ih => exact ReflTransGen.head hab ih
    exact ⟨fun ⟨huv, _⟩ ↦ h1 huv, fun huv ↦ ⟨h2 huv, h2 huv.symm⟩⟩
  refine Nat.card_congr
    { toFun := Quotient.lift (fun v ↦ G.connectedComponentMk v) fun u v huv ↦
        SimpleGraph.ConnectedComponent.eq.mpr
          ((hreach_iff u v).mp (Quotient.sound huv))
      invFun := Quot.lift
        (fun v ↦ (SimpleGraph.toDigraph G).toSCC v) fun u v huv ↦
          (hreach_iff u v).mpr huv
      left_inv := fun C ↦ Quotient.inductionOn C fun _ ↦ rfl
      right_inv := fun K ↦ SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) K }

end InForestDim

section Witnesses

/-- On `Fin 3`, the converging star `inStar 2` (arcs `1 → 0` and `2 → 0`) is itself an entering
forest with unique sink `0`, hence has in-forest dimension `1`. -/
theorem inForestDim_inStar_two : (inStar 2).inForestDim = 1 := by
  have hin : (inStar 2).IsInForest := by
    refine ⟨(isOrientedTree_inStar 2).isAcyclic, fun u w₁ w₂ h₁ h₂ ↦ ?_⟩
    rw [inStar_def] at h₁ h₂
    exact h₁.2.trans h₂.2.symm
  have hsinks : (inStar 2).sinkSet = {(0 : Fin 3)} := by
    ext v
    simp only [mem_sinkSet_iff, IsSink, inStar_def, Set.mem_singleton_iff]
    exact ⟨fun hs ↦ by_contra fun hv0 ↦ hs 0 ⟨hv0, rfl⟩, by rintro rfl w ⟨h0, _⟩; exact h0 rfl⟩
  have hcnt : (inStar 2).inForestTreeCount = 1 := by
    rw [hin.inForestTreeCount_eq_ncard_sinkSet, hsinks, Set.ncard_singleton]
  exact le_antisymm ((inForestDim_le_of_isInForest le_rfl hin).trans_eq hcnt)
    (one_le_inForestDim _)

/-- On `Fin 3`, the diverging star `outStar 2` (arcs `0 → 1` and `0 → 2`) has two sink strongly
connected components `{1}` and `{2}`, hence has in-forest dimension `2`. -/
theorem inForestDim_outStar_two : (outStar 2).inForestDim = 2 := by
  apply le_antisymm
  · let F : Digraph (Fin 3) := ⟨fun u w ↦ u = 0 ∧ w = 1⟩
    have hFD : F ≤ outStar 2 := by rintro u w ⟨rfl, rfl⟩; rw [outStar_def]; decide
    have hFin : F.IsInForest :=
      ⟨(isRootedTree_outStar 2).isAcyclic.anti hFD, by rintro u w₁ w₂ ⟨_, rfl⟩ ⟨_, rfl⟩; rfl⟩
    have hcnt : F.inForestTreeCount = 2 := by
      have harc : F.arcCount = 1 := by rw [arcCount_eq_card_filter]; decide
      have heul := hFin.arcCount_add_inForestTreeCount
      rw [harc, Fintype.card_fin] at heul
      omega
    exact (inForestDim_le_of_isInForest hFD hFin).trans_eq hcnt
  · obtain ⟨F, hFD, hFin, hcnt⟩ :=
      exists_isInForest_inForestTreeCount_eq_inForestDim (outStar 2)
    have h1 : (1 : Fin 3) ∈ F.sinkSet := fun w hw ↦ by
      have := hFD hw; rw [outStar_def] at this; exact absurd this.1 (by decide)
    have h2 : (2 : Fin 3) ∈ F.sinkSet := fun w hw ↦ by
      have := hFD hw; rw [outStar_def] at this; exact absurd this.1 (by decide)
    have hsub : ({(1 : Fin 3), 2} : Set (Fin 3)) ⊆ F.sinkSet := by
      rintro x (rfl | rfl) <;> assumption
    have hle : ({(1 : Fin 3), 2} : Set (Fin 3)).ncard ≤ F.sinkSet.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair (by decide), ← hFin.inForestTreeCount_eq_ncard_sinkSet, hcnt] at hle
    exact hle

/-- On `Fin 3`, the edgeless digraph has in-forest dimension `3`. -/
theorem inForestDim_bot_fin_three : (⊥ : Digraph (Fin 3)).inForestDim = 3 := by
  obtain ⟨F, hFbot, hFin, hcnt⟩ :=
    exists_isInForest_inForestTreeCount_eq_inForestDim (⊥ : Digraph (Fin 3))
  have hFeq : F = ⊥ := le_bot_iff.mp hFbot
  subst hFeq
  have heul := hFin.arcCount_add_inForestTreeCount
  rw [arcCount_eq_zero_iff.mpr rfl, zero_add, Fintype.card_fin, hcnt] at heul
  exact heul

end Witnesses

end Digraph
