/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Transitivity Modulators, Arc Modifications, and Bidirectional Cliques in Digraphs

Under standard Lean axioms, this module develops the structural theory of transitive directed graphs
(`Digraph V`), bidirectional cliques, strongly connected components, vertex-deletion transitivity
modulators, and arc-modification sets towards transitivity:

1. **Transitivity and induced subdigraphs**: `PaperLib.Digraph.IsTransitive` is hereditary under
   passing to induced subdigraphs `PaperLib.Digraph.induce` and vertex deletions
   `PaperLib.Digraph.deleteVerts`.
2. **Bidirectional cliques and strongly connected components**: on any transitive digraph,
   bidirectional cliques coincide with mutually reachable vertex sets
   (`PaperLib.Digraph.isBidirectionalClique_iff_isMutuallyReachable`), so strongly connected
   components coincide with inclusion-maximal bidirectional cliques
   (`PaperLib.Digraph.isSCC_iff_maximal_isBidirectionalClique`).
3. **Transitivity modulators and arc-modification sets**:
   `PaperLib.Digraph.IsTransitivityModulator`, `PaperLib.Digraph.modifyArcs`,
   `PaperLib.Digraph.IsArcModificationSet`, `PaperLib.Digraph.IsArcAdditionSet`, and
   `PaperLib.Digraph.IsInherentTransitivityModulator`, together with the unique minimum
   arc-addition set `PaperLib.Digraph.transClosureMissingArcs` and the finite distance inequalities
   `PaperLib.Digraph.transitivityVertexDeletionDist_le_two_mul_arcModDist` and
   `PaperLib.Digraph.transitivityArcModDist_le_arcAddDist`.
4. **Twin and cluster structure outside an inherent transitivity modulator**: in any induced
   subgraph of `G.toSimpleGraphStrict`, adjacent vertices outside an inherent modulator `B` are true
   twins (`PaperLib.Digraph.trueTwins_of_isInherentTransitivityModulator`), every vertex in `B` has
   neighbors in at most one white connected component
   (`PaperLib.Digraph.adj_of_common_neighbor_of_isInherentTransitivityModulator`), and under pure
   arc-additions every vertex outside `B` is universal in its connected component
   (`PaperLib.Digraph.adj_of_reachable_of_isArcAdditionSet`).

## Main definitions

* `PaperLib.Digraph.induce`, `PaperLib.Digraph.deleteVerts`: induced subdigraph and vertex deletion.
* `PaperLib.Digraph.IsTransitive`: transitivity of the arc relation of a `Digraph`.
* `PaperLib.Digraph.IsBidirectionalClique`, `PaperLib.Digraph.Reaches`,
  `PaperLib.Digraph.IsMutuallyReachable`, `PaperLib.Digraph.IsSCC`: bidirectional cliques, directed
  reachability, and strongly connected components.
* `PaperLib.Digraph.IsTransitivityModulator`, `PaperLib.Digraph.modifyArcs`,
  `PaperLib.Digraph.IsArcModificationSet`, `PaperLib.Digraph.IsArcAdditionSet`,
  `PaperLib.Digraph.IsInherentTransitivityModulator`, `PaperLib.Digraph.arcEndpoints`,
  `PaperLib.Digraph.transClosureMissingArcs`: modulator and arc-editing predicates and canonical
  transitive-closure completion.
* `PaperLib.Digraph.transitivityVertexDeletionDist`, `PaperLib.Digraph.transitivityArcModDist`,
  `PaperLib.Digraph.transitivityArcAddDist`: minimum vertex-deletion, arc-modification, and
  arc-addition distances to transitivity on finite digraphs.

## Main results

* `PaperLib.Digraph.IsTransitive.induce`, `PaperLib.Digraph.IsTransitive.deleteVerts`,
  `PaperLib.Digraph.IsTransitive.deleteSingleton`: transitivity is closed under vertex deletion.
* `PaperLib.Digraph.isBidirectionalClique_iff_isMutuallyReachable`,
  `PaperLib.Digraph.isSCC_iff_maximal_isBidirectionalClique`: characterization of bidirectional
  cliques and strongly connected components in transitive digraphs.
* `PaperLib.Digraph.isArcAdditionSet_transClosureMissingArcs`,
  `PaperLib.Digraph.transClosureMissingArcs_subset_of_isArcAdditionSet`: optimality of the
  transitive-closure arc-addition set.
* `PaperLib.Digraph.transitivityVertexDeletionDist_le_two_mul_arcModDist`,
  `PaperLib.Digraph.transitivityArcModDist_le_arcAddDist`: distance inequalities.
* `PaperLib.Digraph.trueTwins_of_isInherentTransitivityModulator`,
  `PaperLib.Digraph.adj_of_common_neighbor_of_isInherentTransitivityModulator`,
  `PaperLib.Digraph.adj_of_reachable_of_isArcAdditionSet`: twin, cluster, and universality theorems.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed., Springer
  Monographs in Mathematics, Springer-Verlag, London, 2009, ISBN 978-1-84800-997-4.
* R. E. Tarjan, *Depth-first search and linear graph algorithms*, SIAM Journal on Computing **1**
  (1972), no. 2, 146–160, doi:10.1137/0201010.
* J. M. Lewis and M. Yannakakis, *The node-deletion problem for hereditary properties is
  NP-complete*, Journal of Computer and System Sciences **20** (1980), no. 2, 219–230,
  doi:10.1016/0022-0000(80)90060-4.
* M. Weller, C. Komusiewicz, R. Niedermeier, and J. Uhlmann, *On making directed graphs transitive*,
  Journal of Computer and System Sciences **78** (2012), no. 2, 559–574,
  doi:10.1016/j.jcss.2011.07.001.
* Arnaud Casteigts, Nils Morawietz, Petra Wolf, *Distance to Transitivity: New Parameters for
  Taming Reachability in Temporal Graphs*, arXiv:2406.19514 (2024) (source licensed under CC BY
  4.0).

## Tags

digraph, transitive digraph, strongly connected component, bidirectional clique, transitivity
modulator, arc modification
-/

public section

namespace PaperLib

namespace Digraph

section Basic

variable {V : Type*}

/-- The induced subdigraph of `G` on a vertex subset `S : Set V`. -/
def induce (G : Digraph V) (S : Set V) : Digraph S where
  Adj u v := G.Adj u.val v.val

@[simp]
theorem induce_adj (G : Digraph V) (S : Set V) (u v : S) :
    (induce G S).Adj u v ↔ G.Adj u.val v.val := by
  rfl

/-- The subdigraph `G - S` obtained by deleting a vertex subset `S : Set V` from `G`. -/
def deleteVerts (G : Digraph V) (S : Set V) : Digraph (↑(Sᶜ : Set V)) :=
  induce G Sᶜ

@[simp]
theorem deleteVerts_adj (G : Digraph V) (S : Set V) (u v : ↑(Sᶜ : Set V)) :
    (deleteVerts G S).Adj u v ↔ G.Adj u.val v.val := by
  rfl

/-- A directed graph `G` is transitive if its arc relation `G.Adj` is transitive. -/
def IsTransitive (G : Digraph V) : Prop :=
  ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → G.Adj u w

/-- Characterization of `IsTransitive` in terms of triples of vertices. -/
theorem isTransitive_iff (G : Digraph V) :
    IsTransitive G ↔ ∀ ⦃u v w : V⦄, G.Adj u v → G.Adj v w → G.Adj u w :=
  Iff.rfl

@[simp]
theorem isTransitive_top : IsTransitive (⊤ : Digraph V) :=
  fun _ _ _ _ _ ↦ trivial

@[simp]
theorem isTransitive_bot : IsTransitive (⊥ : Digraph V) :=
  fun _ _ _ h _ ↦ h.elim

/-- Any induced subdigraph of a transitive digraph is transitive. -/
theorem IsTransitive.induce {G : Digraph V} (hG : IsTransitive G) (S : Set V) :
    IsTransitive (Digraph.induce G S) :=
  fun _ _ _ huv hvw ↦ hG huv hvw

/-- Deleting any set of vertices from a transitive digraph preserves transitivity. -/
theorem IsTransitive.deleteVerts {G : Digraph V} (hG : IsTransitive G) (S : Set V) :
    IsTransitive (Digraph.deleteVerts G S) :=
  hG.induce Sᶜ

/-- Deleting a single vertex from a transitive digraph preserves transitivity. -/
theorem IsTransitive.deleteSingleton {G : Digraph V} (hG : IsTransitive G) (v : V) :
    IsTransitive (Digraph.deleteVerts G {v}) :=
  hG.deleteVerts {v}

/-- In a transitive digraph, any nonempty directed walk collapses to a single arc. -/
theorem IsTransitive.adj_of_transGen {G : Digraph V} (hG : IsTransitive G) {u v : V}
    (h : Relation.TransGen G.Adj u v) : G.Adj u v := by
  induction h with
  | single hab => exact hab
  | tail _ hbc ih => exact hG ih hbc

/-- Directed walk reachability in `G` (reflexive-transitive closure of `G.Adj`). -/
def Reaches (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

/-- Characterization of `Reaches` via `Relation.ReflTransGen`. -/
theorem reaches_iff (G : Digraph V) (u v : V) :
    Reaches G u v ↔ Relation.ReflTransGen G.Adj u v :=
  Iff.rfl

@[simp]
theorem reaches_refl (G : Digraph V) (u : V) : Reaches G u u :=
  Relation.ReflTransGen.refl

/-- One arc implies directed reachability. -/
theorem Reaches.of_adj {G : Digraph V} {u v : V} (h : G.Adj u v) : Reaches G u v :=
  Relation.ReflTransGen.single h

/-- Directed reachability is transitive. -/
theorem Reaches.trans {G : Digraph V} {u v w : V} (huv : Reaches G u v) (hvw : Reaches G v w) :
    Reaches G u w :=
  Relation.ReflTransGen.trans huv hvw

/-- In a transitive digraph, directed reachability between distinct vertices implies a direct
arc. -/
theorem IsTransitive.adj_of_reaches_of_ne {G : Digraph V} (hG : IsTransitive G) {u v : V}
    (h : Reaches G u v) (hne : u ≠ v) : G.Adj u v := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b _ _ hbc ih =>
    by_cases hub : u = b
    · subst hub; exact hbc
    · exact hG (ih hub) hbc

/-- A vertex subset `S` is a bidirectional clique in `G` if every pair of distinct vertices in `S`
is connected by arcs in both directions. -/
def IsBidirectionalClique (G : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → G.Adj u v ∧ G.Adj v u

/-- Characterization of `IsBidirectionalClique` in terms of pairs of distinct vertices. -/
theorem isBidirectionalClique_iff (G : Digraph V) (S : Set V) :
    IsBidirectionalClique G S ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → G.Adj u v ∧ G.Adj v u :=
  Iff.rfl

/-- Equivalence between `IsBidirectionalClique G S` and `G.toSimpleGraphStrict.IsClique S`. -/
theorem isBidirectionalClique_iff_isClique_toSimpleGraphStrict (G : Digraph V) (S : Set V) :
    IsBidirectionalClique G S ↔ G.toSimpleGraphStrict.IsClique S :=
  ⟨fun h _ hu _ hv huv ↦ ⟨huv, h hu hv huv⟩, fun h _ hu _ hv huv ↦ (h hu hv huv).2⟩

@[simp]
theorem isBidirectionalClique_empty (G : Digraph V) : IsBidirectionalClique G ∅ :=
  fun _ hu ↦ False.elim hu

@[simp]
theorem isBidirectionalClique_singleton (G : Digraph V) (v : V) : IsBidirectionalClique G {v} := by
  intro x hx y hy hxy
  rw [Set.mem_singleton_iff] at hx hy
  exact absurd (hx.trans hy.symm) hxy

/-- Any subset of a bidirectional clique is a bidirectional clique. -/
theorem IsBidirectionalClique.subset {G : Digraph V} {S T : Set V}
    (hT : IsBidirectionalClique G T) (hST : S ⊆ T) : IsBidirectionalClique G S :=
  fun _ hu _ hv huv ↦ hT (hST hu) (hST hv) huv

/-- A vertex subset `S` is mutually reachable in `G` if every vertex of `S` reaches every vertex of
`S` by a directed walk in `G`. -/
def IsMutuallyReachable (G : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → Reaches G u v

/-- Characterization of `IsMutuallyReachable` in terms of vertex pairs. -/
theorem isMutuallyReachable_iff (G : Digraph V) (S : Set V) :
    IsMutuallyReachable G S ↔ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → Reaches G u v :=
  Iff.rfl

@[simp]
theorem isMutuallyReachable_empty (G : Digraph V) : IsMutuallyReachable G ∅ :=
  fun _ hu ↦ False.elim hu

@[simp]
theorem isMutuallyReachable_singleton (G : Digraph V) (v : V) : IsMutuallyReachable G {v} := by
  intro x hx y hy
  rw [Set.mem_singleton_iff] at hx hy
  rw [hx, hy]
  exact reaches_refl G v

/-- A strongly connected component (SCC) of `G` is an inclusion-maximal mutually reachable vertex
set in `G`. -/
def IsSCC (G : Digraph V) (S : Set V) : Prop :=
  Maximal (IsMutuallyReachable G) S

/-- Characterization of `IsSCC` via `Maximal`. -/
theorem isSCC_iff (G : Digraph V) (S : Set V) :
    IsSCC G S ↔ Maximal (IsMutuallyReachable G) S :=
  Iff.rfl

/-- Every bidirectional clique in any digraph is mutually reachable. -/
theorem IsBidirectionalClique.isMutuallyReachable {G : Digraph V} {S : Set V}
    (hS : IsBidirectionalClique G S) : IsMutuallyReachable G S := by
  intro u hu v hv
  by_cases huv : u = v
  · subst huv; exact reaches_refl G u
  · exact Reaches.of_adj (hS hu hv huv).1

/-- In a transitive digraph, a vertex set `S` is a bidirectional clique if and only if every pair of
vertices of `S` can reach each other. -/
theorem isBidirectionalClique_iff_isMutuallyReachable {G : Digraph V} (hG : IsTransitive G)
    (S : Set V) : IsBidirectionalClique G S ↔ IsMutuallyReachable G S :=
  ⟨IsBidirectionalClique.isMutuallyReachable, fun hS _ hu _ hv huv ↦
    ⟨hG.adj_of_reaches_of_ne (hS hu hv) huv, hG.adj_of_reaches_of_ne (hS hv hu) huv.symm⟩⟩

/-- In a transitive digraph, a vertex set is a strongly connected component if and only if it is an
inclusion-maximal bidirectional clique. -/
theorem isSCC_iff_maximal_isBidirectionalClique {G : Digraph V} (hG : IsTransitive G)
    (S : Set V) : IsSCC G S ↔ Maximal (IsBidirectionalClique G) S := by
  have heq : IsMutuallyReachable G = IsBidirectionalClique G :=
    funext fun T ↦ propext (isBidirectionalClique_iff_isMutuallyReachable hG T).symm
  rw [IsSCC, heq]

end Basic

/-! ### Transitivity Modulators and Arc Modifications -/

section Modulators

variable {V : Type*}

/-- A vertex set `S : Set V` is a transitivity modulator of `G` if `G - S` is transitive. -/
def IsTransitivityModulator (G : Digraph V) (S : Set V) : Prop :=
  IsTransitive (deleteVerts G S)

/-- Characterization of `IsTransitivityModulator` via vertices outside `S`. -/
theorem isTransitivityModulator_iff (G : Digraph V) (S : Set V) :
    IsTransitivityModulator G S ↔
      ∀ ⦃u v w : V⦄, u ∉ S → v ∉ S → w ∉ S → G.Adj u v → G.Adj v w → G.Adj u w := by
  constructor
  · intro h u v w hu hv hw huv hvw
    exact @h ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv hvw
  · intro h ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv hvw
    exact h hu hv hw huv hvw

@[simp]
theorem isTransitivityModulator_univ (G : Digraph V) : IsTransitivityModulator G Set.univ := by
  rw [isTransitivityModulator_iff]
  intro _ _ _ hu
  exact False.elim (hu (Set.mem_univ _))

@[simp]
theorem isTransitivityModulator_empty_iff (G : Digraph V) :
    IsTransitivityModulator G ∅ ↔ IsTransitive G := by
  simp [isTransitivityModulator_iff, isTransitive_iff]

/-- Enlarging a transitivity modulator preserves the modulator property. -/
theorem IsTransitivityModulator.mono {G : Digraph V} {S T : Set V}
    (hS : IsTransitivityModulator G S) (hST : S ⊆ T) : IsTransitivityModulator G T := by
  rw [isTransitivityModulator_iff] at hS ⊢
  exact fun _ _ _ hu hv hw ↦ hS (fun h ↦ hu (hST h)) (fun h ↦ hv (hST h)) (fun h ↦ hw (hST h))

/-- Symmetric-difference arc modification `(V, A(G) Δ M)` toggling membership of pairs in `M`. -/
def modifyArcs (G : Digraph V) (M : Set (V × V)) : Digraph V where
  Adj u v := (G.Adj u v ∧ (u, v) ∉ M) ∨ (¬G.Adj u v ∧ (u, v) ∈ M)

@[simp]
theorem modifyArcs_adj (G : Digraph V) (M : Set (V × V)) (u v : V) :
    (modifyArcs G M).Adj u v ↔ (G.Adj u v ∧ (u, v) ∉ M) ∨ (¬G.Adj u v ∧ (u, v) ∈ M) := by
  rfl

@[simp]
theorem modifyArcs_empty (G : Digraph V) : modifyArcs G ∅ = G := by
  ext u v; simp

@[simp]
theorem modifyArcs_modifyArcs (G : Digraph V) (M : Set (V × V)) :
    modifyArcs (modifyArcs G M) M = G := by
  ext u v
  simp only [modifyArcs_adj]
  by_cases hm : (u, v) ∈ M <;> by_cases hg : G.Adj u v <;> simp [hm, hg]

/-- Outside `M`, `modifyArcs G M` has the exact same arcs as `G`. -/
theorem modifyArcs_adj_of_notMem {G : Digraph V} {M : Set (V × V)} {u v : V}
    (h : (u, v) ∉ M) : (modifyArcs G M).Adj u v ↔ G.Adj u v := by
  simp [h]

/-- Inside `M`, `modifyArcs G M` complements the arc relation of `G`. -/
theorem modifyArcs_adj_of_mem {G : Digraph V} {M : Set (V × V)} {u v : V}
    (h : (u, v) ∈ M) : (modifyArcs G M).Adj u v ↔ ¬G.Adj u v := by
  simp [h]

/-- An arc set `M ⊆ V × V` is an arc-modification set towards transitivity if `modifyArcs G M` is
transitive. -/
def IsArcModificationSet (G : Digraph V) (M : Set (V × V)) : Prop :=
  IsTransitive (modifyArcs G M)

/-- Characterization of `IsArcModificationSet`. -/
theorem isArcModificationSet_iff (G : Digraph V) (M : Set (V × V)) :
    IsArcModificationSet G M ↔ IsTransitive (modifyArcs G M) :=
  Iff.rfl

@[simp]
theorem isArcModificationSet_empty_iff (G : Digraph V) :
    IsArcModificationSet G ∅ ↔ IsTransitive G := by
  simp [IsArcModificationSet]

/-- Adding all missing arcs makes `modifyArcs G {p | ¬G.Adj p.1 p.2}` equal to `⊤`, hence
transitive. -/
theorem isArcModificationSet_compl (G : Digraph V) :
    IsArcModificationSet G {p : V × V | ¬G.Adj p.1 p.2} := by
  intro u v w _ _
  rw [modifyArcs_adj]
  by_cases h : G.Adj u w
  · exact Or.inl ⟨h, fun hm ↦ hm h⟩
  · exact Or.inr ⟨h, h⟩

/-- An arc set `M ⊆ V × V` is an arc-addition set towards transitivity if `M` contains no existing
arcs of `G` and `modifyArcs G M` is transitive. -/
def IsArcAdditionSet (G : Digraph V) (M : Set (V × V)) : Prop :=
  (∀ ⦃u v : V⦄, (u, v) ∈ M → ¬G.Adj u v) ∧ IsArcModificationSet G M

/-- Characterization of `IsArcAdditionSet`. -/
theorem isArcAdditionSet_iff (G : Digraph V) (M : Set (V × V)) :
    IsArcAdditionSet G M ↔
      (∀ ⦃u v : V⦄, (u, v) ∈ M → ¬G.Adj u v) ∧ IsArcModificationSet G M :=
  Iff.rfl

/-- Under an arc-addition set `M`, `(modifyArcs G M).Adj u v ↔ G.Adj u v ∨ (u, v) ∈ M`. -/
theorem IsArcAdditionSet.modifyArcs_adj_iff {G : Digraph V} {M : Set (V × V)}
    (hM : IsArcAdditionSet G M) (u v : V) :
    (modifyArcs G M).Adj u v ↔ G.Adj u v ∨ (u, v) ∈ M := by
  rw [modifyArcs_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl ⟨h, fun hm ↦ hM.1 hm h⟩
    · exact Or.inr ⟨hM.1 h, h⟩

/-- Adding all missing arcs is always a valid arc-addition set. -/
theorem isArcAdditionSet_compl (G : Digraph V) :
    IsArcAdditionSet G {p : V × V | ¬G.Adj p.1 p.2} :=
  ⟨fun _ _ h ↦ h, isArcModificationSet_compl G⟩

/-- The missing arcs of the transitive closure of `G`: pairs `(u, v)` joined by a nonempty directed
walk in `G` but not by a direct arc. -/
def transClosureMissingArcs (G : Digraph V) : Set (V × V) :=
  {p : V × V | Relation.TransGen G.Adj p.1 p.2 ∧ ¬G.Adj p.1 p.2}

@[simp]
theorem mem_transClosureMissingArcs_iff (G : Digraph V) (p : V × V) :
    p ∈ transClosureMissingArcs G ↔ Relation.TransGen G.Adj p.1 p.2 ∧ ¬G.Adj p.1 p.2 :=
  Iff.rfl

/-- Modifying `G` by `transClosureMissingArcs G` yields `Relation.TransGen G.Adj`. -/
theorem modifyArcs_transClosureMissingArcs_adj (G : Digraph V) (u v : V) :
    (modifyArcs G (transClosureMissingArcs G)).Adj u v ↔ Relation.TransGen G.Adj u v := by
  rw [modifyArcs_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact Relation.TransGen.single h
    · exact h.1
  · intro htr
    by_cases h : G.Adj u v
    · exact Or.inl ⟨h, fun hm ↦ hm.2 h⟩
    · exact Or.inr ⟨h, htr, h⟩

/-- `transClosureMissingArcs G` is a valid arc-addition set towards transitivity. -/
theorem isArcAdditionSet_transClosureMissingArcs (G : Digraph V) :
    IsArcAdditionSet G (transClosureMissingArcs G) := by
  refine ⟨fun _ _ h ↦ h.2, fun u v w huv hvw ↦ ?_⟩
  rw [modifyArcs_transClosureMissingArcs_adj] at huv hvw ⊢
  exact huv.trans hvw

/-- `transClosureMissingArcs G` is contained in every arc-addition set towards transitivity, making
it the unique minimum arc-addition set with respect to set inclusion. -/
theorem transClosureMissingArcs_subset_of_isArcAdditionSet {G : Digraph V} {M : Set (V × V)}
    (hM : IsArcAdditionSet G M) : transClosureMissingArcs G ⊆ M := by
  rintro ⟨u, v⟩ hp
  have htr : Relation.TransGen G.Adj u v := hp.1
  have hnot : ¬G.Adj u v := hp.2
  have hsub : ∀ ⦃x y : V⦄, G.Adj x y → (modifyArcs G M).Adj x y :=
    fun x y hxy ↦ (hM.modifyArcs_adj_iff x y).mpr (Or.inl hxy)
  have htr' : Relation.TransGen (modifyArcs G M).Adj u v := by
    clear hp hnot
    induction htr with
    | single h => exact .single (hsub h)
    | tail _ hbc ih => exact ih.tail (hsub hbc)
  have hadj : (modifyArcs G M).Adj u v := hM.2.adj_of_transGen htr'
  exact ((hM.modifyArcs_adj_iff u v).mp hadj).resolve_left hnot

/-- The set of endpoints `{u | ∃ v, (u, v) ∈ M ∨ (v, u) ∈ M}` of an arc set `M`. -/
def arcEndpoints (M : Set (V × V)) : Set V :=
  Prod.fst '' M ∪ Prod.snd '' M

theorem mem_arcEndpoints_iff {M : Set (V × V)} {u : V} :
    u ∈ arcEndpoints M ↔ u ∈ Prod.fst '' M ∪ Prod.snd '' M :=
  Iff.rfl

theorem fst_mem_arcEndpoints {M : Set (V × V)} {u v : V} (h : (u, v) ∈ M) :
    u ∈ arcEndpoints M :=
  Or.inl ⟨(u, v), h, rfl⟩

theorem snd_mem_arcEndpoints {M : Set (V × V)} {u v : V} (h : (u, v) ∈ M) :
    v ∈ arcEndpoints M :=
  Or.inr ⟨(u, v), h, rfl⟩

/-- A vertex set `B : Set V` is an inherent transitivity modulator of `G` if there exists an
arc-modification set `M ⊆ B ×ˢ B` making `modifyArcs G M` transitive. -/
def IsInherentTransitivityModulator (G : Digraph V) (B : Set V) : Prop :=
  ∃ M : Set (V × V), M ⊆ B ×ˢ B ∧ IsArcModificationSet G M

/-- Characterization of `IsInherentTransitivityModulator`. -/
theorem isInherentTransitivityModulator_iff (G : Digraph V) (B : Set V) :
    IsInherentTransitivityModulator G B ↔
      ∃ M : Set (V × V), M ⊆ B ×ˢ B ∧ IsArcModificationSet G M :=
  Iff.rfl

/-- Every inherent transitivity modulator is a transitivity modulator. -/
theorem IsInherentTransitivityModulator.isTransitivityModulator {G : Digraph V} {B : Set V}
    (hB : IsInherentTransitivityModulator G B) : IsTransitivityModulator G B := by
  rcases hB with ⟨M, hMB, hM⟩
  rw [isTransitivityModulator_iff]
  intro u v w hu hv _ huv hvw
  have huvM : (u, v) ∉ M := fun h ↦ hu (hMB h).1
  have hvwM : (v, w) ∉ M := fun h ↦ hv (hMB h).1
  have huwM : (u, w) ∉ M := fun h ↦ hu (hMB h).1
  have h1 : (modifyArcs G M).Adj u v := (modifyArcs_adj_of_notMem huvM).mpr huv
  have h2 : (modifyArcs G M).Adj v w := (modifyArcs_adj_of_notMem hvwM).mpr hvw
  exact (modifyArcs_adj_of_notMem huwM).mp (hM h1 h2)

/-- The endpoints of any arc-modification set towards transitivity form an inherent transitivity
modulator. -/
theorem IsArcModificationSet.isInherentTransitivityModulator_arcEndpoints {G : Digraph V}
    {M : Set (V × V)} (hM : IsArcModificationSet G M) :
    IsInherentTransitivityModulator G (arcEndpoints M) :=
  ⟨M, fun ⟨_, _⟩ hp ↦ ⟨fst_mem_arcEndpoints hp, snd_mem_arcEndpoints hp⟩, hM⟩

/-- The endpoints of any arc-modification set towards transitivity form a transitivity modulator. -/
theorem IsArcModificationSet.isTransitivityModulator_arcEndpoints {G : Digraph V}
    {M : Set (V × V)} (hM : IsArcModificationSet G M) :
    IsTransitivityModulator G (arcEndpoints M) :=
  hM.isInherentTransitivityModulator_arcEndpoints.isTransitivityModulator

end Modulators

/-! ### Finite Distance-to-Transitivity Invariants -/

section Distances

variable {V : Type*}

/-- Vertex-deletion distance to transitivity `δ_vd(G)`: minimum cardinality of a finite vertex set
`S` whose deletion makes `G` transitive. -/
noncomputable def transitivityVertexDeletionDist (G : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ IsTransitivityModulator G (S : Set V)}

/-- Arc-modification distance to transitivity `δ_am(G)`: minimum cardinality of a finite arc set
`M` whose symmetric difference with `G` is transitive. -/
noncomputable def transitivityArcModDist (G : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ M : Finset (V × V), M.card = k ∧ IsArcModificationSet G (M : Set (V × V))}

/-- Arc-addition distance to transitivity `δ_aa(G)`: minimum cardinality of a finite arc-addition
set `M` making `G` transitive. -/
noncomputable def transitivityArcAddDist (G : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ M : Finset (V × V), M.card = k ∧ IsArcAdditionSet G (M : Set (V × V))}

/-- Any finite transitivity modulator has cardinality at least `transitivityVertexDeletionDist G`.
-/
theorem transitivityVertexDeletionDist_le_card {G : Digraph V} {S : Finset V}
    (hS : IsTransitivityModulator G (S : Set V)) :
    transitivityVertexDeletionDist G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- Any finite arc-modification set has cardinality at least `transitivityArcModDist G`. -/
theorem transitivityArcModDist_le_card {G : Digraph V} {M : Finset (V × V)}
    (hM : IsArcModificationSet G (M : Set (V × V))) :
    transitivityArcModDist G ≤ M.card :=
  Nat.sInf_le ⟨M, rfl, hM⟩

/-- Any finite arc-addition set has cardinality at least `transitivityArcAddDist G`. -/
theorem transitivityArcAddDist_le_card {G : Digraph V} {M : Finset (V × V)}
    (hM : IsArcAdditionSet G (M : Set (V × V))) :
    transitivityArcAddDist G ≤ M.card :=
  Nat.sInf_le ⟨M, rfl, hM⟩

/-- Existence of a minimum-size transitivity modulator achieving `transitivityVertexDeletionDist`
on a finite vertex type. -/
theorem exists_finset_isTransitivityModulator_card_eq [Finite V] (G : Digraph V) :
    ∃ S : Finset V, S.card = transitivityVertexDeletionDist G ∧
      IsTransitivityModulator G (S : Set V) := by
  cases nonempty_fintype V
  have hne : {k : ℕ | ∃ S : Finset V, S.card = k ∧
    IsTransitivityModulator G (S : Set V)}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, Finset.card_univ, by simp⟩
  exact Nat.sInf_mem hne

/-- Existence of a minimum-size arc-modification set achieving `transitivityArcModDist` on a finite
vertex type. -/
theorem exists_finset_isArcModificationSet_card_eq [Finite V] (G : Digraph V) :
    ∃ M : Finset (V × V), M.card = transitivityArcModDist G ∧
      IsArcModificationSet G (M : Set (V × V)) := by
  classical
  cases nonempty_fintype V
  let M₀ : Finset (V × V) := Finset.univ.filter fun p ↦ ¬G.Adj p.1 p.2
  have hM₀ : (M₀ : Set (V × V)) = {p : V × V | ¬G.Adj p.1 p.2} := by
    ext p; simp [M₀]
  have hne :
      {k : ℕ | ∃ M : Finset (V × V), M.card = k ∧
        IsArcModificationSet G (M : Set (V × V))}.Nonempty :=
    ⟨M₀.card, M₀, rfl, hM₀ ▸ isArcModificationSet_compl G⟩
  exact Nat.sInf_mem hne

/-- Existence of a minimum-size arc-addition set achieving `transitivityArcAddDist` on a finite
vertex type. -/
theorem exists_finset_isArcAdditionSet_card_eq [Finite V] (G : Digraph V) :
    ∃ M : Finset (V × V), M.card = transitivityArcAddDist G ∧
      IsArcAdditionSet G (M : Set (V × V)) := by
  classical
  cases nonempty_fintype V
  let M₀ : Finset (V × V) := Finset.univ.filter fun p ↦ ¬G.Adj p.1 p.2
  have hM₀ : (M₀ : Set (V × V)) = {p : V × V | ¬G.Adj p.1 p.2} := by
    ext p; simp [M₀]
  have hne :
      {k : ℕ | ∃ M : Finset (V × V), M.card = k ∧ IsArcAdditionSet G (M : Set (V × V))}.Nonempty :=
    ⟨M₀.card, M₀, rfl, hM₀ ▸ isArcAdditionSet_compl G⟩
  exact Nat.sInf_mem hne

/-- On any finite digraph `G`, `δ_vd(G) ≤ 2 · δ_am(G)` because the endpoints of a minimum
arc-modification set form a transitivity modulator of cardinality at most `2 · |M|`. -/
theorem transitivityVertexDeletionDist_le_two_mul_arcModDist [Finite V] (G : Digraph V) :
    transitivityVertexDeletionDist G ≤ 2 * transitivityArcModDist G := by
  classical
  obtain ⟨M, hMcard, hM⟩ := exists_finset_isArcModificationSet_card_eq G
  let S : Finset V := M.image Prod.fst ∪ M.image Prod.snd
  have hS_set : (S : Set V) = arcEndpoints (M : Set (V × V)) := by
    ext v; simp [S, arcEndpoints]
  have hmod : IsTransitivityModulator G (S : Set V) :=
    hS_set ▸ hM.isTransitivityModulator_arcEndpoints
  have hcard : S.card ≤ 2 * M.card := by
    calc S.card
        ≤ (M.image Prod.fst).card + (M.image Prod.snd).card := Finset.card_union_le _ _
      _ ≤ M.card + M.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * M.card := (two_mul M.card).symm
  exact (transitivityVertexDeletionDist_le_card hmod).trans (hMcard ▸ hcard)

/-- Arc-modification distance never exceeds arc-addition distance: `δ_am(G) ≤ δ_aa(G)`. -/
theorem transitivityArcModDist_le_arcAddDist [Finite V] (G : Digraph V) :
    transitivityArcModDist G ≤ transitivityArcAddDist G := by
  obtain ⟨M, hMcard, hM⟩ := exists_finset_isArcAdditionSet_card_eq G
  exact hMcard ▸ transitivityArcModDist_le_card hM.2

@[simp]
theorem transitivityVertexDeletionDist_eq_zero_iff [Finite V] (G : Digraph V) :
    transitivityVertexDeletionDist G = 0 ↔ IsTransitive G := by
  constructor
  · intro h0
    obtain ⟨S, hScard, hS⟩ := exists_finset_isTransitivityModulator_card_eq G
    rw [h0, Finset.card_eq_zero] at hScard
    subst hScard
    simpa using hS
  · intro hG
    exact Nat.eq_zero_of_le_zero (by
      simpa using transitivityVertexDeletionDist_le_card (S := ∅) (by simpa using hG))

@[simp]
theorem transitivityArcModDist_eq_zero_iff [Finite V] (G : Digraph V) :
    transitivityArcModDist G = 0 ↔ IsTransitive G := by
  constructor
  · intro h0
    obtain ⟨M, hMcard, hM⟩ := exists_finset_isArcModificationSet_card_eq G
    rw [h0, Finset.card_eq_zero] at hMcard
    subst hMcard
    simpa using hM
  · intro hG
    exact Nat.eq_zero_of_le_zero (by
      simpa using transitivityArcModDist_le_card (M := ∅) (by simpa using hG))

end Distances

/-! ### Twin and White-Cluster Structure Outside an Inherent Modulator -/

section WhiteBlueStructure

variable {V : Type*}

/-- **True-twin theorem for inherent transitivity modulators**: let `B : Set V` be an inherent
transitivity modulator of `G` and `U : Set V` any vertex subset inducing
`G' = G.toSimpleGraphStrict.induce U`. If two white vertices `u, v ∈ U` (`u.1 ∉ B`, `v.1 ∉ B`) are
adjacent in `G'`, then they have identical closed neighborhoods in `G'`. -/
theorem trueTwins_of_isInherentTransitivityModulator {G : Digraph V} {B U : Set V}
    (hB : IsInherentTransitivityModulator G B) {u v : U} (hu : u.val ∉ B) (hv : v.val ∉ B)
    (huv : (G.toSimpleGraphStrict.induce U).Adj u v) (w : U) :
    (w = u ∨ (G.toSimpleGraphStrict.induce U).Adj u w) ↔
      (w = v ∨ (G.toSimpleGraphStrict.induce U).Adj v w) := by
  rcases hB with ⟨M, hMB, hM⟩
  have step : ∀ {x y : U}, x.val ∉ B → y.val ∉ B →
      (G.toSimpleGraphStrict.induce U).Adj x y →
      w = x ∨ (G.toSimpleGraphStrict.induce U).Adj x w →
      w = y ∨ (G.toSimpleGraphStrict.induce U).Adj y w := by
    intro x y hx hy hxy hwx
    by_cases hwy : w = y
    · exact Or.inl hwy
    rcases hwx with rfl | hxw
    · exact Or.inr hxy.symm
    · refine Or.inr ⟨Subtype.coe_ne_coe.mpr (Ne.symm hwy), ?_, ?_⟩
      · have hyxM : (y.val, x.val) ∉ M := fun h ↦ hy (hMB h).1
        have hxwM : (x.val, w.val) ∉ M := fun h ↦ hx (hMB h).1
        have hywM : (y.val, w.val) ∉ M := fun h ↦ hy (hMB h).1
        exact (modifyArcs_adj_of_notMem hywM).mp <|
          hM ((modifyArcs_adj_of_notMem hyxM).mpr hxy.2.2)
            ((modifyArcs_adj_of_notMem hxwM).mpr hxw.2.1)
      · have hwxM : (w.val, x.val) ∉ M := fun h ↦ hx (hMB h).2
        have hxyM : (x.val, y.val) ∉ M := fun h ↦ hx (hMB h).1
        have hwyM : (w.val, y.val) ∉ M := fun h ↦ hy (hMB h).2
        exact (modifyArcs_adj_of_notMem hwyM).mp <|
          hM ((modifyArcs_adj_of_notMem hwxM).mpr hxw.2.2)
            ((modifyArcs_adj_of_notMem hxyM).mpr hxy.2.1)
  exact ⟨step hu hv huv, step hv hu huv.symm⟩

/-- **Single white-cluster neighbor theorem**: if `B` is an inherent transitivity modulator of `G`
and any vertex `w ∈ U` (in particular a blue vertex `w.1 ∈ B`) is adjacent in
`G' = G.toSimpleGraphStrict.induce U` to two distinct white vertices `u, v ∈ U` (`u.1 ∉ B`,
`v.1 ∉ B`), then `u` and `v` are directly adjacent in `G'`. -/
theorem adj_of_common_neighbor_of_isInherentTransitivityModulator {G : Digraph V} {B U : Set V}
    (hB : IsInherentTransitivityModulator G B) {w u v : U} (hu : u.val ∉ B) (hv : v.val ∉ B)
    (hwu : (G.toSimpleGraphStrict.induce U).Adj w u)
    (hwv : (G.toSimpleGraphStrict.induce U).Adj w v) (huv : u ≠ v) :
    (G.toSimpleGraphStrict.induce U).Adj u v := by
  rcases hB with ⟨M, hMB, hM⟩
  have huwM : (u.val, w.val) ∉ M := fun h ↦ hu (hMB h).1
  have hwvM : (w.val, v.val) ∉ M := fun h ↦ hv (hMB h).2
  have huvM : (u.val, v.val) ∉ M := fun h ↦ hu (hMB h).1
  have hvwM : (v.val, w.val) ∉ M := fun h ↦ hv (hMB h).1
  have hwuM : (w.val, u.val) ∉ M := fun h ↦ hu (hMB h).2
  have hvuM : (v.val, u.val) ∉ M := fun h ↦ hv (hMB h).1
  refine ⟨Subtype.coe_ne_coe.mpr huv, ?_, ?_⟩
  · exact (modifyArcs_adj_of_notMem huvM).mp <|
      hM ((modifyArcs_adj_of_notMem huwM).mpr hwu.2.2)
        ((modifyArcs_adj_of_notMem hwvM).mpr hwv.2.1)
  · exact (modifyArcs_adj_of_notMem hvuM).mp <|
      hM ((modifyArcs_adj_of_notMem hvwM).mpr hwv.2.2)
        ((modifyArcs_adj_of_notMem hwuM).mpr hwu.2.1)

private theorem adj_of_walk_to_white_of_isArcAdditionSet {G : Digraph V} {B U : Set V}
    {M : Set (V × V)} (hMB : M ⊆ B ×ˢ B) (hM : IsArcAdditionSet G M) {x a : U}
    (q : (G.toSimpleGraphStrict.induce U).Walk x a) (ha : a.val ∉ B) (hax : a ≠ x) :
    (G.toSimpleGraphStrict.induce U).Adj a x := by
  induction q with
  | nil => exact absurd rfl hax
  | @cons y w z hyw q ih =>
    by_cases hzw : z = w
    · subst hzw; exact hyw.symm
    have hzw_adj : (G.toSimpleGraphStrict.induce U).Adj z w := ih ha hzw
    have liftAdj : ∀ {p₁ p₂ : V}, G.Adj p₁ p₂ → (modifyArcs G M).Adj p₁ p₂ :=
      fun hp ↦ (hM.modifyArcs_adj_iff _ _).mpr (Or.inl hp)
    have hzyM : (z.val, y.val) ∉ M := fun hm ↦ ha (hMB hm).1
    have hyzM : (y.val, z.val) ∉ M := fun hm ↦ ha (hMB hm).2
    refine ⟨Subtype.coe_ne_coe.mpr hax, ?_, ?_⟩
    · exact (modifyArcs_adj_of_notMem hzyM).mp <|
        hM.2 (liftAdj hzw_adj.2.1) (liftAdj hyw.2.2)
    · exact (modifyArcs_adj_of_notMem hyzM).mp <|
        hM.2 (liftAdj hyw.2.1) (liftAdj hzw_adj.2.2)

/-- **White-universality theorem for pure arc-addition sets**: if `M ⊆ B ×ˢ B` is an arc-addition
set towards transitivity of `G`, then every white vertex `u ∈ U` (`u.1 ∉ B`) is adjacent in
`G' = G.toSimpleGraphStrict.induce U` to every other vertex `z ∈ U` in its connected component in
`G'`. -/
theorem adj_of_reachable_of_isArcAdditionSet {G : Digraph V} {B U : Set V} {M : Set (V × V)}
    (hMB : M ⊆ B ×ˢ B) (hM : IsArcAdditionSet G M) {u z : U} (hu : u.val ∉ B)
    (hreach : (G.toSimpleGraphStrict.induce U).Reachable u z) (huz : u ≠ z) :
    (G.toSimpleGraphStrict.induce U).Adj u z := by
  obtain ⟨p⟩ := hreach
  exact adj_of_walk_to_white_of_isArcAdditionSet hMB hM p.reverse hu huz

/-! ### Private Non-Vacuity Witnesses -/

private def directedPathThree : Digraph (Fin 4) where
  Adj i j := i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)

private theorem not_isTransitive_directedPathThree : ¬IsTransitive directedPathThree := by
  intro h
  have h01 : directedPathThree.Adj 0 1 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have h12 : directedPathThree.Adj 1 2 := Or.inr (Or.inr ⟨rfl, rfl⟩)
  have h02 := h h01 h12
  simp [directedPathThree] at h02

private example :
    transitivityVertexDeletionDist directedPathThree = 1 ∧
      transitivityArcModDist directedPathThree = 1 := by
  have hvd_pos : 0 < transitivityVertexDeletionDist directedPathThree :=
    Nat.pos_of_ne_zero fun h0 ↦ not_isTransitive_directedPathThree
      ((transitivityVertexDeletionDist_eq_zero_iff _).mp h0)
  have ham_pos : 0 < transitivityArcModDist directedPathThree :=
    Nat.pos_of_ne_zero fun h0 ↦ not_isTransitive_directedPathThree
      ((transitivityArcModDist_eq_zero_iff _).mp h0)
  have hmod1 : IsTransitivityModulator directedPathThree ({(1 : Fin 4)} : Finset (Fin 4)) := by
    rw [isTransitivityModulator_iff]
    intro u v w hu hv hw huv hvw
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv hw
    rcases huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hvw
    · exact absurd rfl hv
    · exact absurd rfl hu
  have harc1 : IsArcModificationSet directedPathThree ({((0 : Fin 4),
    (2 : Fin 4))} : Finset _) := by
    intro u v w huv hvw
    simp only [modifyArcs_adj, Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq,
      directedPathThree] at huv hvw ⊢
    omega
  have hvd_le : transitivityVertexDeletionDist directedPathThree ≤ 1 :=
    transitivityVertexDeletionDist_le_card hmod1
  have ham_le : transitivityArcModDist directedPathThree ≤ 1 :=
    transitivityArcModDist_le_card harc1
  omega

end WhiteBlueStructure

end Digraph

end PaperLib
