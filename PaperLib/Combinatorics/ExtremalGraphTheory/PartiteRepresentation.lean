/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.HypercubeTuran
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Tactic.FinCases

/-!
# Partite Representations in Hypercube Edge Layers and Axenovich's Block Question

This module formalizes $k$-partite representations of simple graphs inside the $k$-th edge layer
$L_k(Q_n)$ (`SimpleGraph.cubeEdgeLayer n k`) of the set-inclusion hypercube $Q_n$
(`SimpleGraph.setHypercubeGraph n`), top and bottom vertex classifications, structural closure and
$(k + 1)$-lifting properties, positive and negative representation benchmarks ($K_1$, $K_2$, $C_8$,
$K_3$, $C_4$, and acyclic blocks), and Axenovich's open characterization question for blocks of
zero-Turán-density cubical graphs. All results in this module are proved unconditionally under
standard Lean axioms:

1. **$k$-partite representations and top/bottom vertices**: `SimpleGraph.PartiteRep`,
   `SimpleGraph.PartiteRep.IsTop`, `SimpleGraph.PartiteRep.IsBot`, `SimpleGraph.PartiteRep.topSet`,
   `SimpleGraph.PartiteRep.botSet`, `SimpleGraph.PartiteRep.partSet`, exact single-element part
   transversal characterizations, equivalence with the representing-subgraph formulation
   `SimpleGraph.nonempty_partiteRep_iff_exists_subgraph`, `SimpleGraph.HasKPartiteRep`, and
   `SimpleGraph.HasPartiteRep`.
2. **Containment, isomorphism transfer, cubicality, and $(k + 1)$-lifting**: pullback along copies
   and graph isomorphisms, downward closure under `⊑`, cubicality, finiteness, bipartiteness, and
   $C_4$-freeness consequences, connected-graph bipartition rigidity, and top-set-preserving
   $(k + 1)$-lifting (`SimpleGraph.PartiteRep.lift`, `SimpleGraph.PartiteRep.liftIter`,
   `SimpleGraph.PartiteRep.liftTo`, `SimpleGraph.HasKPartiteRep.succ`,
   `SimpleGraph.HasKPartiteRep.of_le`).
3. **Positive and negative benchmarks**: explicit $1$-partite representations for subsingletons,
   $K_1$, $K_2$, and vertex-pair induced subgraphs, the explicit $2$-partite representation of
   $C_8$ in $Q_4$, unconditional $1$-partite representations for all blocks of acyclic graphs, and
   non-existence of partite representations for $K_3$ and for the cubical bipartite graph $C_4$.
4. **Canonical open block question**: `SimpleGraph.AxenovichBlockPartiteQuestion`, its
   universe-polymorphic equivalence `SimpleGraph.axenovichBlockPartiteQuestion_iff_forall_type`, and
   block and cut-vertex-free elimination corollaries.

## Main definitions

* `SimpleGraph.PartiteRep`, `SimpleGraph.PartiteRep.mkOfSetHypercube`: a $k$-partite
  representation of a simple graph in `cubeEdgeLayer n k` and its smart constructor.
* `SimpleGraph.PartiteRep.IsTop`, `SimpleGraph.PartiteRep.IsBot`,
  `SimpleGraph.PartiteRep.topSet`, `SimpleGraph.PartiteRep.botSet`,
  `SimpleGraph.PartiteRep.partSet`, `SimpleGraph.PartiteRep.toSubgraph`,
  `SimpleGraph.PartiteRep.isoToSubgraph`: top/bottom vertex classification, ground-set partition
  fibers, and the representing subgraph.
* `SimpleGraph.HasKPartiteRep`, `SimpleGraph.HasPartiteRep`: existence predicates for $k$-partite
  and partite representations.
* `SimpleGraph.PartiteRep.compCopy`, `SimpleGraph.PartiteRep.compIso`,
  `SimpleGraph.PartiteRep.lift`, `SimpleGraph.PartiteRep.liftIter`,
  `SimpleGraph.PartiteRep.cast`, `SimpleGraph.PartiteRep.liftTo`: functorial pullback and
  top-set-preserving layer lifting.
* `SimpleGraph.subsingletonPartiteRep`, `SimpleGraph.completeGraphOnePartiteRep`,
  `SimpleGraph.completeGraphTwoPartiteRep`, `SimpleGraph.cycleGraphEightPartiteRep`: explicit
  representations of subsingleton graphs, $K_1$, $K_2$, and $C_8$.
* `SimpleGraph.AxenovichBlockPartiteQuestion`: Axenovich's open question asking whether every
  block of a finite cubical graph of zero hypercube Turán density admits a partite representation.

## Main results

* `SimpleGraph.PartiteRep.card_inter_partSet_eq_one_of_isTop`,
  `SimpleGraph.nonempty_partiteRep_iff_exists_subgraph`: single-element part transversal property
  and equivalence with the representing-subgraph formulation.
* `SimpleGraph.IsContained.hasKPartiteRep`, `SimpleGraph.IsContained.hasPartiteRep`,
  `SimpleGraph.Iso.hasKPartiteRep_iff`, `SimpleGraph.Iso.hasPartiteRep_iff`: downward closure
  under subgraph containment and isomorphism invariance.
* `SimpleGraph.PartiteRep.isCubical`, `SimpleGraph.HasPartiteRep.isCubical`,
  `SimpleGraph.HasPartiteRep.finite`, `SimpleGraph.HasPartiteRep.isBipartite`,
  `SimpleGraph.HasPartiteRep.free_cycleGraph_four`,
  `SimpleGraph.PartiteRep.topSet_eq_or_eq_of_connected_isBipartiteWith`: structural consequences
  and connected-graph bipartition rigidity.
* `SimpleGraph.HasKPartiteRep.succ`, `SimpleGraph.HasKPartiteRep.of_le`,
  `SimpleGraph.exists_partiteRep_succ_topSet_eq`: monotonicity in the layer index $k$ and
  top-set-preserving $(k + 1)$-lifting.
* `SimpleGraph.hasKPartiteRep_completeGraph_one`, `SimpleGraph.hasKPartiteRep_completeGraph_two`,
  `SimpleGraph.hasKPartiteRep_cycleGraph_eight`, `SimpleGraph.hasPartiteRep_cycleGraph_eight`,
  `SimpleGraph.hasPartiteRep_induce_of_isAcyclic_isBlock`,
  `SimpleGraph.not_hasPartiteRep_completeGraph_three`,
  `SimpleGraph.not_hasPartiteRep_cycleGraph_four`,
  `SimpleGraph.isCubical_and_not_hasPartiteRep_cycleGraph_four`: positive and negative benchmarks.
* `SimpleGraph.axenovichBlockPartiteQuestion_iff_forall_type`,
  `SimpleGraph.AxenovichBlockPartiteQuestion.hasPartiteRep_induce_of_isBlock`,
  `SimpleGraph.AxenovichBlockPartiteQuestion.hasPartiteRep_of_connected_no_cutVertex`:
  universe-polymorphic equivalence and block / cut-vertex-free elimination corollaries.

## References

* M. Axenovich, *A class of graphs of zero Turán density in a hypercube*, Combinatorics,
  Probability and Computing **33** (2024), no. 3, 404–410, doi:10.1017/s0963548324000063.
* D. Conlon, *An Extremal Theorem in the Hypercube*, The Electronic Journal of Combinatorics
  **17** (2010), no. 1, doi:10.37236/383.
* N. Alon, R. Radoičić, B. Sudakov, and J. Vondrák, *A Ramsey-type result for the hypercube*,
  Journal of Graph Theory **53** (2006), no. 3, 196–208, doi:10.1002/jgt.20181.
* B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors and Combinatorial
  Probability*, Cambridge University Press, 1986.
* S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
* Maria Axenovich, *A class of graphs of zero Tur\'an density in a hypercube*, arXiv:2308.11366
  (2023) (source licensed under CC BY 4.0).

## Tags

hypercube, Turán density, partite representation, edge layer, cubical graph, block
-/

public section
open Finset
namespace SimpleGraph

/-! ### 1. $k$-Partite Representations, Top/Bottom Vertices, and Subgraph Equivalence -/
section Defs

/-- A `k`-partite representation of a simple graph `H : SimpleGraph W` in the `k`-th edge layer
`cubeEdgeLayer n k` of `setHypercubeGraph n` (`1 ≤ k ≤ n`).

It consists of a subgraph copy `toCopy : H.Copy (cubeEdgeLayer n k)` placing every vertex of `H` in
`cubeVertexLayer n k` or `cubeVertexLayer n (k - 1)`, together with a `k`-part assignment
`part : Fin n → Fin k` (representing the partition `U_r = {i : Fin n | part i = r}`) that is
injective—and hence bijective onto `Fin k`—on every `k`-element vertex `toCopy w`. -/
@[ext]
structure PartiteRep {W : Type*} (H : SimpleGraph W) (k n : ℕ) where
  /-- Positivity of the layer index (`1 ≤ k`). -/
  hk : 1 ≤ k
  /-- Dimension bound (`k ≤ n`). -/
  hkn : k ≤ n
  /-- Subgraph copy embedding `H` into `cubeEdgeLayer n k`. -/
  toCopy : H.Copy (cubeEdgeLayer n k)
  /-- Every vertex of `H` maps to a subset of cardinality `k` or `k - 1`. -/
  mem_layers : ∀ w : W, #(toCopy w) = k ∨ #(toCopy w) = k - 1
  /-- Partition assignment of the ground set `Fin n` into `k` parts `Fin k`. -/
  part : Fin n → Fin k
  /-- Every `k`-element image `toCopy w` assigns distinct parts to its elements. -/
  injOn_part : ∀ w : W, #(toCopy w) = k → Set.InjOn part (toCopy w : Set (Fin n))

private lemma injOn_part_iff_card_filter_eq_one {n k : ℕ} {A : Finset (Fin n)}
    {part : Fin n → Fin k} (hA : #A = k) :
    Set.InjOn part (A : Set (Fin n)) ↔ ∀ r : Fin k, #(A.filter fun i ↦ part i = r) = 1 := by
  constructor
  · intro hinj r
    have himg : A.image part = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by rw [card_image_of_injOn hinj, hA, card_fin])
    obtain ⟨x, hxA, hxr⟩ : ∃ x ∈ A, part x = r := by
      simpa only [mem_image] using (himg ▸ mem_univ r : r ∈ A.image part)
    refine card_eq_one.mpr ⟨x, ?_⟩
    ext y; simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hyA, hyr⟩ ↦ hinj hyA hxA (hyr.trans hxr.symm), fun hyx ↦ hyx ▸ ⟨hxA, hxr⟩⟩
  · intro hcard x hxA y hyA hxy
    exact card_le_one.mp (hcard (part x)).le x (mem_filter.mpr ⟨hxA, rfl⟩)
      y (mem_filter.mpr ⟨hyA, hxy.symm⟩)

namespace PartiteRep
variable {W : Type*} {H : SimpleGraph W} {k n : ℕ}

/-- The vertex map `rep.toCopy` of a `k`-partite representation is injective. -/
theorem injective (rep : PartiteRep H k n) : Function.Injective rep.toCopy := rep.toCopy.injective

/-- Adjacent vertices in `H` map to adjacent vertices in `cubeEdgeLayer n k`. -/
theorem map_adj (rep : PartiteRep H k n) {u v : W} (h : H.Adj u v) :
    (cubeEdgeLayer n k).Adj (rep.toCopy u) (rep.toCopy v) :=
  rep.toCopy.toHom.map_adj h

/-- Adjacent vertices in `H` map to adjacent vertices in `setHypercubeGraph n`. -/
theorem map_adj_setHypercubeGraph (rep : PartiteRep H k n) {u v : W} (h : H.Adj u v) :
    (setHypercubeGraph n).Adj (rep.toCopy u) (rep.toCopy v) :=
  cubeEdgeLayer_le n k (rep.map_adj h)

/-- Smart constructor building a `PartiteRep H k n` from an injective homomorphism into
`setHypercubeGraph n` whose images have cardinality `k` or `k - 1`. -/
@[expose] def mkOfSetHypercube (hk : 1 ≤ k) (hkn : k ≤ n) (f : W → Finset (Fin n))
    (hinj : Function.Injective f) (hmem : ∀ w : W, #(f w) = k ∨ #(f w) = k - 1)
    (hadj : ∀ {u v : W}, H.Adj u v → (setHypercubeGraph n).Adj (f u) (f v))
    (part : Fin n → Fin k)
    (hinj_part : ∀ w : W, #(f w) = k → Set.InjOn part (f w : Set (Fin n))) :
    PartiteRep H k n where
  hk := hk
  hkn := hkn
  toCopy :=
    { toHom :=
        { toFun := f
          map_rel' := fun {u v} huv ↦ by
            have hq := hadj huv
            rw [cubeEdgeLayer_adj]; refine ⟨hq, hk, ?_⟩; rw [setHypercubeGraph_adj] at hq
            rcases hq with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
              rcases hmem u with hu | hu <;> rcases hmem v with hv | hv <;> omega }
      injective' := hinj }
  mem_layers := hmem
  part := part
  injOn_part := hinj_part

@[simp, grind =] theorem mkOfSetHypercube_toCopy_apply (hk : 1 ≤ k) (hkn : k ≤ n)
    (f : W → Finset (Fin n)) (hinj : Function.Injective f)
    (hmem : ∀ w : W, #(f w) = k ∨ #(f w) = k - 1)
    (hadj : ∀ {u v : W}, H.Adj u v → (setHypercubeGraph n).Adj (f u) (f v))
    (part : Fin n → Fin k)
    (hinj_part : ∀ w : W, #(f w) = k → Set.InjOn part (f w : Set (Fin n))) (w : W) :
    (mkOfSetHypercube hk hkn f hinj hmem hadj part hinj_part).toCopy w = f w := rfl

theorem mkOfSetHypercube_part (hk : 1 ≤ k) (hkn : k ≤ n)
    (f : W → Finset (Fin n)) (hinj : Function.Injective f)
    (hmem : ∀ w : W, #(f w) = k ∨ #(f w) = k - 1)
    (hadj : ∀ {u v : W}, H.Adj u v → (setHypercubeGraph n).Adj (f u) (f v))
    (part : Fin n → Fin k)
    (hinj_part : ∀ w : W, #(f w) = k → Set.InjOn part (f w : Set (Fin n))) :
    (mkOfSetHypercube hk hkn f hinj hmem hadj part hinj_part).part = part := rfl

@[simp, grind =] theorem mkOfSetHypercube_part_apply (hk : 1 ≤ k) (hkn : k ≤ n)
    (f : W → Finset (Fin n)) (hinj : Function.Injective f)
    (hmem : ∀ w : W, #(f w) = k ∨ #(f w) = k - 1)
    (hadj : ∀ {u v : W}, H.Adj u v → (setHypercubeGraph n).Adj (f u) (f v))
    (part : Fin n → Fin k)
    (hinj_part : ∀ w : W, #(f w) = k → Set.InjOn part (f w : Set (Fin n))) (i : Fin n) :
    (mkOfSetHypercube hk hkn f hinj hmem hadj part hinj_part).part i = part i := rfl

/-- A vertex `w : W` is a *top vertex* of `rep : PartiteRep H k n` if `rep.toCopy w` lies in
`cubeVertexLayer n k` (`#(rep.toCopy w) = k`). -/
@[expose] def IsTop (rep : PartiteRep H k n) (w : W) : Prop := #(rep.toCopy w) = k

/-- Definitional expansion of `SimpleGraph.PartiteRep.IsTop`. -/
theorem isTop_def (rep : PartiteRep H k n) (w : W) : rep.IsTop w ↔ #(rep.toCopy w) = k := Iff.rfl

theorem isTop_iff {rep : PartiteRep H k n} {w : W} : rep.IsTop w ↔ #(rep.toCopy w) = k := Iff.rfl

theorem isTop_iff_mem_cubeVertexLayer {rep : PartiteRep H k n} {w : W} :
    rep.IsTop w ↔ rep.toCopy w ∈ cubeVertexLayer n k := by rw [isTop_iff, mem_cubeVertexLayer_iff]

/-- A vertex `w : W` is a *bottom vertex* of `rep : PartiteRep H k n` if `rep.toCopy w` lies in
`cubeVertexLayer n (k - 1)` (`#(rep.toCopy w) = k - 1`). -/
@[expose] def IsBot (rep : PartiteRep H k n) (w : W) : Prop := #(rep.toCopy w) = k - 1

/-- Definitional expansion of `SimpleGraph.PartiteRep.IsBot`. -/
theorem isBot_def (rep : PartiteRep H k n) (w : W) :
    rep.IsBot w ↔ #(rep.toCopy w) = k - 1 := Iff.rfl

theorem isBot_iff {rep : PartiteRep H k n} {w : W} :
    rep.IsBot w ↔ #(rep.toCopy w) = k - 1 := Iff.rfl

theorem isBot_iff_mem_cubeVertexLayer {rep : PartiteRep H k n} {w : W} :
    rep.IsBot w ↔ rep.toCopy w ∈ cubeVertexLayer n (k - 1) := by
  rw [isBot_iff, mem_cubeVertexLayer_iff]

/-- Every vertex in a `k`-partite representation is either a top vertex or a bottom vertex. -/
theorem isTop_or_isBot (rep : PartiteRep H k n) (w : W) : rep.IsTop w ∨ rep.IsBot w :=
  rep.mem_layers w

/-- No vertex in a `k`-partite representation is simultaneously a top vertex and a bottom vertex. -/
theorem not_isTop_and_isBot (rep : PartiteRep H k n) (w : W) : ¬(rep.IsTop w ∧ rep.IsBot w) := by
  rintro ⟨ht, hb⟩; rw [isTop_iff] at ht; rw [isBot_iff] at hb; have hk := rep.hk; omega

theorem isTop_iff_not_isBot {rep : PartiteRep H k n} {w : W} : rep.IsTop w ↔ ¬rep.IsBot w :=
  ⟨fun ht hb ↦ rep.not_isTop_and_isBot w ⟨ht, hb⟩,
    fun hnb ↦ (rep.isTop_or_isBot w).resolve_right hnb⟩

theorem isBot_iff_not_isTop {rep : PartiteRep H k n} {w : W} : rep.IsBot w ↔ ¬rep.IsTop w :=
  ⟨fun hb ht ↦ rep.not_isTop_and_isBot w ⟨ht, hb⟩,
    fun hnt ↦ (rep.isTop_or_isBot w).resolve_left hnt⟩

/-- Every edge of `H` joins a top vertex and a bottom vertex of `rep`. -/
theorem adj_isTop_isBot_or_isBot_isTop (rep : PartiteRep H k n) {u v : W} (h : H.Adj u v) :
    (rep.IsTop u ∧ rep.IsBot v) ∨ (rep.IsBot u ∧ rep.IsTop v) := by
  rcases (rep.map_adj h).2.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  exacts [Or.inr ⟨hu, hv⟩, Or.inl ⟨hu, hv⟩]

theorem isBot_of_adj_isTop (rep : PartiteRep H k n) {u v : W} (h : H.Adj u v) (hu : rep.IsTop u) :
    rep.IsBot v := by
  rcases rep.adj_isTop_isBot_or_isBot_isTop h with ⟨_, hv⟩ | ⟨hbu, _⟩
  exacts [hv, (rep.not_isTop_and_isBot u ⟨hu, hbu⟩).elim]

theorem isTop_of_adj_isBot (rep : PartiteRep H k n) {u v : W} (h : H.Adj u v) (hu : rep.IsBot u) :
    rep.IsTop v := by
  rcases rep.adj_isTop_isBot_or_isBot_isTop h with ⟨htu, _⟩ | ⟨_, hv⟩
  exacts [(rep.not_isTop_and_isBot u ⟨htu, hu⟩).elim, hv]

/-- If `u` is a bottom vertex adjacent to `v` in `H`, then `rep.toCopy u ⊆ rep.toCopy v`. -/
theorem subset_of_adj_isBot (rep : PartiteRep H k n) {u v : W} (h : H.Adj u v) (hu : rep.IsBot u) :
    rep.toCopy u ⊆ rep.toCopy v := by
  have hv : #(rep.toCopy v) = k := rep.isTop_of_adj_isBot h hu
  rw [isBot_iff] at hu; have hk := rep.hk
  exact (subset_and_card_of_setHypercubeGraph_adj (rep.map_adj_setHypercubeGraph h) (by omega)).1

/-- The set of top vertices `{w : W | rep.IsTop w}` of a `k`-partite representation. -/
@[expose] def topSet (rep : PartiteRep H k n) : Set W := {w : W | rep.IsTop w}

/-- Definitional expansion of `SimpleGraph.PartiteRep.topSet`. -/
theorem topSet_def (rep : PartiteRep H k n) : rep.topSet = {w : W | rep.IsTop w} := rfl

@[simp, grind =] theorem mem_topSet_iff {rep : PartiteRep H k n} {w : W} :
    w ∈ rep.topSet ↔ rep.IsTop w := Iff.rfl

/-- The set of bottom vertices `{w : W | rep.IsBot w}` of a `k`-partite representation. -/
@[expose] def botSet (rep : PartiteRep H k n) : Set W := {w : W | rep.IsBot w}

/-- Definitional expansion of `SimpleGraph.PartiteRep.botSet`. -/
theorem botSet_def (rep : PartiteRep H k n) : rep.botSet = {w : W | rep.IsBot w} := rfl

@[simp, grind =] theorem mem_botSet_iff {rep : PartiteRep H k n} {w : W} :
    w ∈ rep.botSet ↔ rep.IsBot w := Iff.rfl

/-- `rep.topSet` and `rep.botSet` are disjoint. -/
theorem disjoint_topSet_botSet (rep : PartiteRep H k n) : Disjoint rep.topSet rep.botSet :=
  Set.disjoint_left.mpr fun w ht hb ↦ rep.not_isTop_and_isBot w ⟨ht, hb⟩

/-- `rep.topSet` and `rep.botSet` cover `W`. -/
@[simp] theorem topSet_union_botSet (rep : PartiteRep H k n) : rep.topSet ∪ rep.botSet = Set.univ :=
  Set.eq_univ_iff_forall.mpr rep.isTop_or_isBot

/-- `H` is bipartite between `rep.botSet` and `rep.topSet`. -/
theorem isBipartiteWith_botSet_topSet (rep : PartiteRep H k n) :
    H.IsBipartiteWith rep.botSet rep.topSet where
  disjoint := rep.disjoint_topSet_botSet.symm
  mem_of_adj _ _ h := (rep.adj_isTop_isBot_or_isBot_isTop h).symm

/-- `H` is bipartite between `rep.topSet` and `rep.botSet`. -/
theorem isBipartiteWith_topSet_botSet (rep : PartiteRep H k n) :
    H.IsBipartiteWith rep.topSet rep.botSet :=
  rep.isBipartiteWith_botSet_topSet.symm

/-- The `r`-th ground-set part `U_r = {i : Fin n | rep.part i = r}` of `rep`. -/
@[expose] def partSet (rep : PartiteRep H k n) (r : Fin k) : Finset (Fin n) :=
  univ.filter fun i ↦ rep.part i = r

/-- Definitional expansion of `SimpleGraph.PartiteRep.partSet`. -/
theorem partSet_def (rep : PartiteRep H k n) (r : Fin k) :
    rep.partSet r = univ.filter fun i ↦ rep.part i = r := rfl

@[simp, grind =] theorem mem_partSet_iff {rep : PartiteRep H k n} {r : Fin k} {i : Fin n} :
    i ∈ rep.partSet r ↔ rep.part i = r := by simp [partSet_def]

/-- The parts `rep.partSet 0, ..., rep.partSet (k - 1)` are pairwise disjoint. -/
theorem pairwiseDisjoint_partSet (rep : PartiteRep H k n) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint rep.partSet := by
  intro r₁ _ r₂ _ hne; refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne ?_
  rw [mem_partSet_iff] at hi₁ hi₂; exact hi₁.symm.trans hi₂

/-- The parts `rep.partSet r` (`r : Fin k`) union to `univ : Finset (Fin n)`. -/
@[simp] theorem biUnion_partSet (rep : PartiteRep H k n) : univ.biUnion rep.partSet = univ := by
  ext i; simp only [mem_biUnion, mem_univ, mem_partSet_iff, true_and, iff_true]
  exact ⟨rep.part i, rfl⟩

/-- Every top vertex `rep.toCopy w` surjects onto `Fin k` under `rep.part`. -/
theorem image_part_eq_univ_of_isTop {rep : PartiteRep H k n} {w : W} (hw : rep.IsTop w) :
    (rep.toCopy w).image rep.part = univ :=
  eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_image_of_injOn (rep.injOn_part w hw), isTop_iff.mp hw, card_fin])

/-- Every top vertex `rep.toCopy w` contains a unique element mapped to `r : Fin k`. -/
theorem card_filter_part_eq_one_of_isTop {rep : PartiteRep H k n} {w : W} (hw : rep.IsTop w)
    (r : Fin k) : #((rep.toCopy w).filter fun i ↦ rep.part i = r) = 1 :=
  (injOn_part_iff_card_filter_eq_one (isTop_iff.mp hw)).mp (rep.injOn_part w hw) r

/-- Every top vertex `rep.toCopy w` meets `rep.partSet r` in a singleton (`|B ∩ U_r| = 1`). -/
theorem card_inter_partSet_eq_one_of_isTop {rep : PartiteRep H k n} {w : W} (hw : rep.IsTop w)
    (r : Fin k) : #(rep.toCopy w ∩ rep.partSet r) = 1 := by
  have hfilter : rep.toCopy w ∩ rep.partSet r = (rep.toCopy w).filter fun i ↦ rep.part i = r := by
    ext i; simp [mem_partSet_iff]
  rw [hfilter]; exact rep.card_filter_part_eq_one_of_isTop hw r

/-- Every top vertex `rep.toCopy w` has a unique `i ∈ rep.toCopy w` with `rep.part i = r`. -/
theorem existsUnique_mem_part_eq_of_isTop {rep : PartiteRep H k n} {w : W} (hw : rep.IsTop w)
    (r : Fin k) : ∃! i : Fin n, i ∈ rep.toCopy w ∧ rep.part i = r := by
  obtain ⟨i, hi⟩ := card_eq_one.mp (rep.card_filter_part_eq_one_of_isTop hw r)
  refine ⟨i, mem_filter.mp (hi ▸ mem_singleton_self i), fun j hj ↦ ?_⟩
  exact mem_singleton.mp (hi ▸ mem_filter.mpr hj)

/-- The representing subgraph `H' ≤ cubeEdgeLayer n k` of `rep : PartiteRep H k n`. -/
@[expose] def toSubgraph (rep : PartiteRep H k n) : (cubeEdgeLayer n k).Subgraph :=
  rep.toCopy.toSubgraph

/-- Definitional expansion of `SimpleGraph.PartiteRep.toSubgraph`. -/
theorem toSubgraph_def (rep : PartiteRep H k n) : rep.toSubgraph = rep.toCopy.toSubgraph := rfl

@[simp] theorem verts_toSubgraph (rep : PartiteRep H k n) :
    rep.toSubgraph.verts = Set.range rep.toCopy := by simp [toSubgraph_def, Copy.toSubgraph]

/-- Canonical graph isomorphism `H ≃g rep.toSubgraph.coe` onto the representing subgraph. -/
@[expose] noncomputable def isoToSubgraph (rep : PartiteRep H k n) : H ≃g rep.toSubgraph.coe :=
  rep.toCopy.isoToSubgraph

/-- Every vertex of `rep.toSubgraph` lies in `cubeVertexLayer n k ∪ cubeVertexLayer n (k - 1)`. -/
theorem verts_toSubgraph_subset (rep : PartiteRep H k n) :
    rep.toSubgraph.verts ⊆
      ((cubeVertexLayer n k ∪ cubeVertexLayer n (k - 1) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := by
  rw [verts_toSubgraph]; rintro _ ⟨w, rfl⟩
  simp only [coe_union, Set.mem_union, SetLike.mem_coe, mem_cubeVertexLayer_iff]
  exact rep.mem_layers w

end PartiteRep

/-- Equivalence between `Nonempty (PartiteRep H k n)` and the existence of a subgraph `H'` of
`cubeEdgeLayer n k` supported on `V_k(Q_n) ∪ V_{k-1}(Q_n)` isomorphic to `H`, together with a
partition `U_0 ⊔ ⋯ ⊔ U_{k-1} = Fin n` met in a singleton by every `B ∈ V(H') ∩ V_k(Q_n)`. -/
theorem nonempty_partiteRep_iff_exists_subgraph {W : Type*} {H : SimpleGraph W} {k n : ℕ} :
    Nonempty (PartiteRep H k n) ↔
      1 ≤ k ∧ k ≤ n ∧
        ∃ H' : (cubeEdgeLayer n k).Subgraph,
          H'.verts ⊆
            ((cubeVertexLayer n k ∪ cubeVertexLayer n (k - 1) : Finset (Finset (Fin n))) :
              Set (Finset (Fin n))) ∧
            Nonempty (H ≃g H'.coe) ∧
            ∃ U : Fin k → Finset (Fin n),
              (Set.univ : Set (Fin k)).PairwiseDisjoint U ∧
                univ.biUnion U = univ ∧
                ∀ B ∈ H'.verts, B ∈ cubeVertexLayer n k → ∀ r : Fin k, #(B ∩ U r) = 1 := by
  constructor
  · rintro ⟨rep⟩
    refine ⟨rep.hk, rep.hkn, rep.toSubgraph, rep.verts_toSubgraph_subset, ⟨rep.isoToSubgraph⟩,
      rep.partSet, rep.pairwiseDisjoint_partSet, rep.biUnion_partSet, ?_⟩
    intro B hB hBk r
    obtain ⟨w, rfl⟩ : B ∈ Set.range rep.toCopy := by rwa [rep.verts_toSubgraph] at hB
    exact rep.card_inter_partSet_eq_one_of_isTop (mem_cubeVertexLayer_iff.mp hBk) r
  · rintro ⟨hk, hkn, H', hverts, ⟨φ⟩, U, hdisj, hcov, htrans⟩
    let c : H.Copy (cubeEdgeLayer n k) := H'.coeCopy.comp φ.toCopy
    have hc_mem : ∀ w : W, c w ∈ H'.verts := fun w ↦ (φ w).property
    have hexists : ∀ i : Fin n, ∃ r : Fin k, i ∈ U r := fun i ↦ by
      simpa only [mem_biUnion, mem_univ, true_and] using (hcov ▸ mem_univ i : i ∈ univ.biUnion U)
    let part : Fin n → Fin k := fun i ↦ Classical.choose (hexists i)
    have hpart_mem : ∀ (i : Fin n) (r : Fin k), i ∈ U r ↔ part i = r := fun i r ↦ by
      have hi : i ∈ U (part i) := Classical.choose_spec (hexists i)
      refine ⟨fun hir ↦ by_contra fun hne ↦ ?_, fun hEq ↦ hEq ▸ hi⟩
      exact Finset.disjoint_left.mp (hdisj (Set.mem_univ _) (Set.mem_univ _) hne) hi hir
    refine ⟨{
      hk := hk
      hkn := hkn
      toCopy := c
      mem_layers := fun w ↦ by
        simpa only [coe_union, Set.mem_union, SetLike.mem_coe, mem_cubeVertexLayer_iff] using
          hverts (hc_mem w)
      part := part
      injOn_part := fun w hcw ↦ by
        refine (injOn_part_iff_card_filter_eq_one hcw).mpr fun r ↦ ?_
        have hinter : ((c w).filter fun i ↦ part i = r) = c w ∩ U r := by
          ext i; simp [hpart_mem]
        rw [hinter]
        exact htrans (c w) (hc_mem w) (mem_cubeVertexLayer_iff.mpr hcw) r }⟩

/-- `H` admits a *`k`-partite representation* if `PartiteRep H k n` is nonempty for some `n`. -/
@[expose] def HasKPartiteRep {W : Type*} (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ n : ℕ, Nonempty (PartiteRep H k n)

/-- Definitional expansion of `SimpleGraph.HasKPartiteRep`. -/
theorem hasKPartiteRep_def {W : Type*} (H : SimpleGraph W) (k : ℕ) :
    H.HasKPartiteRep k ↔ ∃ n : ℕ, Nonempty (PartiteRep H k n) := Iff.rfl

theorem hasKPartiteRep_iff {W : Type*} {H : SimpleGraph W} {k : ℕ} :
    H.HasKPartiteRep k ↔ ∃ n : ℕ, Nonempty (PartiteRep H k n) := Iff.rfl

theorem HasKPartiteRep.one_le {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (h : H.HasKPartiteRep k) : 1 ≤ k :=
  let ⟨_, ⟨rep⟩⟩ := h; rep.hk

@[simp] theorem not_hasKPartiteRep_zero {W : Type*} (H : SimpleGraph W) : ¬H.HasKPartiteRep 0 :=
  fun h ↦ Nat.not_succ_le_zero 0 h.one_le

/-- `H` admits a *partite representation* if it admits a `k`-partite representation for some `k`. -/
@[expose] def HasPartiteRep {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ k : ℕ, H.HasKPartiteRep k

/-- Definitional expansion of `SimpleGraph.HasPartiteRep`. -/
theorem hasPartiteRep_def {W : Type*} (H : SimpleGraph W) :
    H.HasPartiteRep ↔ ∃ k : ℕ, H.HasKPartiteRep k := Iff.rfl

theorem hasPartiteRep_iff {W : Type*} {H : SimpleGraph W} :
    H.HasPartiteRep ↔ ∃ k n : ℕ, Nonempty (PartiteRep H k n) := Iff.rfl

/-- Every `k`-partite representation witnesses `H.HasPartiteRep`. -/
theorem HasKPartiteRep.hasPartiteRep {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (h : H.HasKPartiteRep k) : H.HasPartiteRep := ⟨k, h⟩

end Defs

/-! ### 2. Containment, Isomorphism Transfer, Cubicality, and $(k + 1)$-Lifting -/
section StructureAndLifting

namespace PartiteRep

section Comp
variable {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {k n : ℕ}

/-- Pullback of a `k`-partite representation of `H₂` along a subgraph copy `f : H₁.Copy H₂`. -/
@[expose] def compCopy (rep : PartiteRep H₂ k n) (f : H₁.Copy H₂) : PartiteRep H₁ k n where
  hk := rep.hk
  hkn := rep.hkn
  toCopy := rep.toCopy.comp f
  mem_layers w := rep.mem_layers (f w)
  part := rep.part
  injOn_part w hw := rep.injOn_part (f w) hw

@[simp, grind =] theorem compCopy_toCopy_apply (rep : PartiteRep H₂ k n) (f : H₁.Copy H₂)
    (w : W₁) : (rep.compCopy f).toCopy w = rep.toCopy (f w) := rfl

@[simp, grind =] theorem compCopy_part (rep : PartiteRep H₂ k n) (f : H₁.Copy H₂) :
    (rep.compCopy f).part = rep.part := rfl

@[simp] theorem compCopy_isTop_iff (rep : PartiteRep H₂ k n) (f : H₁.Copy H₂) (w : W₁) :
    (rep.compCopy f).IsTop w ↔ rep.IsTop (f w) := Iff.rfl

@[simp] theorem compCopy_isBot_iff (rep : PartiteRep H₂ k n) (f : H₁.Copy H₂) (w : W₁) :
    (rep.compCopy f).IsBot w ↔ rep.IsBot (f w) := Iff.rfl

@[simp] theorem compCopy_topSet (rep : PartiteRep H₂ k n) (f : H₁.Copy H₂) :
    (rep.compCopy f).topSet = f ⁻¹' rep.topSet := rfl

@[simp] theorem compCopy_botSet (rep : PartiteRep H₂ k n) (f : H₁.Copy H₂) :
    (rep.compCopy f).botSet = f ⁻¹' rep.botSet := rfl

/-- Pullback of a `k`-partite representation along a graph isomorphism `e : H₁ ≃g H₂`. -/
@[expose] def compIso (rep : PartiteRep H₂ k n) (e : H₁ ≃g H₂) : PartiteRep H₁ k n :=
  rep.compCopy e.toCopy

@[simp, grind =] theorem compIso_toCopy_apply (rep : PartiteRep H₂ k n) (e : H₁ ≃g H₂) (w : W₁) :
    (rep.compIso e).toCopy w = rep.toCopy (e w) := rfl

@[simp, grind =] theorem compIso_part (rep : PartiteRep H₂ k n) (e : H₁ ≃g H₂) :
    (rep.compIso e).part = rep.part := rfl

@[simp] theorem compIso_isTop_iff (rep : PartiteRep H₂ k n) (e : H₁ ≃g H₂) (w : W₁) :
    (rep.compIso e).IsTop w ↔ rep.IsTop (e w) := Iff.rfl

@[simp] theorem compIso_isBot_iff (rep : PartiteRep H₂ k n) (e : H₁ ≃g H₂) (w : W₁) :
    (rep.compIso e).IsBot w ↔ rep.IsBot (e w) := Iff.rfl

end Comp

section Lift
variable {W : Type*} {H : SimpleGraph W} {k n : ℕ}

/-- Every `k`-partite representation of `H` embeds `H` as a copy in `cubeEdgeLayer n k`. -/
theorem isContained_cubeEdgeLayer (rep : PartiteRep H k n) : H ⊑ cubeEdgeLayer n k :=
  ⟨rep.toCopy⟩

/-- Every graph admitting a `k`-partite representation in `Q_n` is cubical. -/
theorem isCubical (rep : PartiteRep H k n) : H.IsCubical :=
  (isCubical_cubeEdgeLayer n k).of_isContained rep.isContained_cubeEdgeLayer

/-- Every graph admitting a `k`-partite representation in `Q_n` has a finite vertex set. -/
theorem finite (rep : PartiteRep H k n) : Finite W := rep.isCubical.finite

/-- Every graph admitting a `k`-partite representation in `Q_n` is bipartite. -/
theorem isBipartite (rep : PartiteRep H k n) : H.IsBipartite := rep.isCubical.isBipartite

/-- In a connected graph `H` bipartite between covering sets `s` and `t`, the top/bottom vertex
sets of any `rep : PartiteRep H k n` coincide with `(s, t)` or `(t, s)`. -/
theorem topSet_eq_or_eq_of_connected_isBipartiteWith (rep : PartiteRep H k n) (hconn : H.Connected)
    {s t : Set W} (hbip : H.IsBipartiteWith s t) (hcov : s ∪ t = Set.univ) :
    (rep.topSet = s ∧ rep.botSet = t) ∨ (rep.topSet = t ∧ rep.botSet = s) := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have hmem_st : ∀ w : W, w ∈ t ↔ w ∉ s := fun w ↦
    ⟨fun hwt hws ↦ Set.disjoint_left.mp hbip.disjoint hws hwt,
      fun hwns ↦ (hcov ▸ Set.mem_univ w).resolve_left hwns⟩
  have hwalk_same : ∀ {u w : W}, H.Walk u w →
      ((u ∈ rep.topSet ↔ u ∈ s) ↔ (w ∈ rep.topSet ↔ w ∈ s)) := by
    intro u w p
    induction p with
    | nil => exact Iff.rfl
    | @cons u z w hadj _ ih =>
      have htop_flip : z ∈ rep.topSet ↔ u ∉ rep.topSet := by
        simp only [mem_topSet_iff, isTop_iff_not_isBot]
        rcases rep.adj_isTop_isBot_or_isBot_isTop hadj with ⟨htu, hbz⟩ | ⟨hbu, htz⟩
        · simp [hbz, rep.isTop_iff_not_isBot.mp htu]
        · simp [rep.isTop_iff_not_isBot.mp htz, hbu]
      have hs_flip : z ∈ s ↔ u ∉ s := by
        rcases hbip.mem_of_adj hadj with ⟨hus, hzt⟩ | ⟨hut, hzs⟩
        · simp [hus, (hmem_st z).mp hzt]
        · simp [hzs, (hmem_st u).mp hut]
      exact (by rw [htop_flip, hs_flip]; tauto : (u ∈ rep.topSet ↔ u ∈ s) ↔ _).trans ih
  by_cases hv₀ : v₀ ∈ rep.topSet ↔ v₀ ∈ s
  · refine Or.inl ⟨Set.ext fun w ↦ (hwalk_same (hconn.preconnected v₀ w).some).mp hv₀,
      Set.ext fun w ↦ ?_⟩
    rw [mem_botSet_iff, isBot_iff_not_isTop, ← mem_topSet_iff, hmem_st]
    exact not_congr ((hwalk_same (hconn.preconnected v₀ w).some).mp hv₀)
  · refine Or.inr ⟨Set.ext fun w ↦ ?_, Set.ext fun w ↦ ?_⟩
    · have hw := mt (hwalk_same (hconn.preconnected v₀ w).some).mpr hv₀
      rw [hmem_st]; tauto
    · have hw := mt (hwalk_same (hconn.preconnected v₀ w).some).mpr hv₀
      rw [mem_botSet_iff, isBot_iff_not_isTop, ← mem_topSet_iff]; tauto

private lemma notMem_last_map_castSuccEmb (A : Finset (Fin n)) :
    Fin.last n ∉ A.map Fin.castSuccEmb := by
  intro hmem; obtain ⟨i, _, hi⟩ := mem_map.mp hmem; exact Fin.castSucc_ne_last i hi

private lemma card_insert_last_map_castSuccEmb (A : Finset (Fin n)) :
    #(insert (Fin.last n) (A.map Fin.castSuccEmb)) = #A + 1 := by
  rw [card_insert_of_notMem (notMem_last_map_castSuccEmb A), card_map]

/-- **`(k + 1)`-lifting** of a `k`-partite representation `rep : PartiteRep H k n`: adjoins the
fresh ground element `Fin.last n` (forming a singleton part `{Fin.last n}` mapped to `Fin.last k`)
to every vertex image `rep.toCopy w`, producing a `(k + 1)`-partite representation in `Q_{n + 1}`
with the exact same top and bottom vertices. -/
@[expose] def lift (rep : PartiteRep H k n) : PartiteRep H (k + 1) (n + 1) :=
  mkOfSetHypercube (by omega) (Nat.add_le_add_right rep.hkn 1)
    (fun w ↦ insert (Fin.last n) ((rep.toCopy w).map Fin.castSuccEmb))
    (fun u v huv ↦ rep.injective <| by
      dsimp only at huv
      ext i
      have hmem : Fin.castSucc i ∈ insert (Fin.last n) ((rep.toCopy u).map Fin.castSuccEmb) ↔
          Fin.castSucc i ∈ insert (Fin.last n) ((rep.toCopy v).map Fin.castSuccEmb) := by rw [huv]
      simpa only [mem_insert, Fin.castSucc_ne_last, false_or, mem_map, Fin.castSuccEmb_apply,
        Fin.castSucc_inj, exists_eq_right] using hmem)
    (fun w ↦ by
      rw [card_insert_last_map_castSuccEmb]
      have hk := rep.hk; rcases rep.mem_layers w with hw | hw <;> omega)
    (fun {u v} huv ↦ by
      rw [setHypercubeGraph_adj, card_insert_last_map_castSuccEmb, card_insert_last_map_castSuccEmb]
      rcases setHypercubeGraph_adj.mp (rep.map_adj_setHypercubeGraph huv) with
        ⟨hsub, hc⟩ | ⟨hsub, hc⟩
      · exact Or.inl ⟨insert_subset_insert _ (map_subset_map.mpr hsub), by omega⟩
      · exact Or.inr ⟨insert_subset_insert _ (map_subset_map.mpr hsub), by omega⟩)
    (Fin.lastCases (Fin.last k) (fun i ↦ Fin.castSucc (rep.part i)))
    (fun w hfw x hx y hy hxy ↦ by
      have hcardw : #(rep.toCopy w) = k := by
        rw [card_insert_last_map_castSuccEmb] at hfw; omega
      simp only [coe_insert, coe_map, Fin.coe_castSuccEmb, Set.mem_insert_iff,
        Set.mem_image] at hx hy
      rcases hx with rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | ⟨j, hj, rfl⟩
      · rfl
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        exact (Fin.castSucc_ne_last _ hxy.symm).elim
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hxy
        exact (Fin.castSucc_ne_last _ hxy).elim
      · simp only [Fin.lastCases_castSucc, Fin.castSucc_inj] at hxy
        exact congrArg Fin.castSucc (rep.injOn_part w hcardw hi hj hxy))

@[simp, grind =] theorem lift_toCopy_apply (rep : PartiteRep H k n) (w : W) :
    rep.lift.toCopy w = insert (Fin.last n) ((rep.toCopy w).map Fin.castSuccEmb) := rfl

theorem card_lift_toCopy (rep : PartiteRep H k n) (w : W) :
    #(rep.lift.toCopy w) = #(rep.toCopy w) + 1 :=
  card_insert_last_map_castSuccEmb (rep.toCopy w)

@[simp, grind =] theorem lift_part_last (rep : PartiteRep H k n) :
    rep.lift.part (Fin.last n) = Fin.last k := by
  dsimp only [lift, mkOfSetHypercube]; exact Fin.lastCases_last

@[simp, grind =] theorem lift_part_castSucc (rep : PartiteRep H k n) (i : Fin n) :
    rep.lift.part (Fin.castSucc i) = Fin.castSucc (rep.part i) := by
  dsimp only [lift, mkOfSetHypercube]; exact Fin.lastCases_castSucc i

@[simp] theorem lift_isTop_iff (rep : PartiteRep H k n) (w : W) :
    rep.lift.IsTop w ↔ rep.IsTop w := by
  rw [isTop_iff, isTop_iff, card_lift_toCopy]; omega

@[simp] theorem lift_isBot_iff (rep : PartiteRep H k n) (w : W) :
    rep.lift.IsBot w ↔ rep.IsBot w := by
  rw [isBot_iff_not_isTop, isBot_iff_not_isTop, lift_isTop_iff]

@[simp] theorem lift_topSet (rep : PartiteRep H k n) : rep.lift.topSet = rep.topSet :=
  Set.ext fun w ↦ rep.lift_isTop_iff w

@[simp] theorem lift_botSet (rep : PartiteRep H k n) : rep.lift.botSet = rep.botSet :=
  Set.ext fun w ↦ rep.lift_isBot_iff w

/-- Iterated `(k + d)`-lifting of a `k`-partite representation `rep : PartiteRep H k n`. -/
@[expose] def liftIter (rep : PartiteRep H k n) : ∀ d : ℕ, PartiteRep H (k + d) (n + d)
  | 0 => rep
  | d + 1 => (rep.liftIter d).lift

@[simp] theorem liftIter_zero (rep : PartiteRep H k n) : rep.liftIter 0 = rep := rfl

@[simp] theorem liftIter_succ (rep : PartiteRep H k n) (d : ℕ) :
    rep.liftIter (d + 1) = (rep.liftIter d).lift := rfl

@[simp] theorem liftIter_isTop_iff (rep : PartiteRep H k n) (d : ℕ) (w : W) :
    (rep.liftIter d).IsTop w ↔ rep.IsTop w := by
  induction d with
  | zero => rfl
  | succ d ih => rw [liftIter_succ, lift_isTop_iff, ih]

@[simp] theorem liftIter_isBot_iff (rep : PartiteRep H k n) (d : ℕ) (w : W) :
    (rep.liftIter d).IsBot w ↔ rep.IsBot w := by
  rw [isBot_iff_not_isTop, isBot_iff_not_isTop, liftIter_isTop_iff]

@[simp] theorem liftIter_topSet (rep : PartiteRep H k n) (d : ℕ) :
    (rep.liftIter d).topSet = rep.topSet := Set.ext fun w ↦ rep.liftIter_isTop_iff d w

@[simp] theorem liftIter_botSet (rep : PartiteRep H k n) (d : ℕ) :
    (rep.liftIter d).botSet = rep.botSet := Set.ext fun w ↦ rep.liftIter_isBot_iff d w

/-- Cast a `PartiteRep` along equalities of the layer index `k` and dimension `n`. -/
@[expose] def cast {k' n' : ℕ} (hk : k = k') (hn : n = n') (rep : PartiteRep H k n) :
    PartiteRep H k' n' := hk ▸ hn ▸ rep

@[simp] theorem cast_isTop_iff {k' n' : ℕ} (hk : k = k') (hn : n = n') (rep : PartiteRep H k n)
    (w : W) : (rep.cast hk hn).IsTop w ↔ rep.IsTop w := by subst hk hn; rfl

@[simp] theorem cast_isBot_iff {k' n' : ℕ} (hk : k = k') (hn : n = n') (rep : PartiteRep H k n)
    (w : W) : (rep.cast hk hn).IsBot w ↔ rep.IsBot w := by subst hk hn; rfl

@[simp] theorem cast_topSet {k' n' : ℕ} (hk : k = k') (hn : n = n') (rep : PartiteRep H k n) :
    (rep.cast hk hn).topSet = rep.topSet := Set.ext fun w ↦ rep.cast_isTop_iff hk hn w

@[simp] theorem cast_botSet {k' n' : ℕ} (hk : k = k') (hn : n = n') (rep : PartiteRep H k n) :
    (rep.cast hk hn).botSet = rep.botSet := Set.ext fun w ↦ rep.cast_isBot_iff hk hn w

/-- Lift `rep : PartiteRep H k n` to any target layer index `k' ≥ k`, preserving top and bottom
vertices pointwise. -/
@[expose] def liftTo {k' : ℕ} (rep : PartiteRep H k n) (hle : k ≤ k') :
    PartiteRep H k' (n + (k' - k)) :=
  (rep.liftIter (k' - k)).cast (Nat.add_sub_of_le hle) rfl

@[simp] theorem liftTo_isTop_iff {k' : ℕ} (rep : PartiteRep H k n) (hle : k ≤ k') (w : W) :
    (rep.liftTo hle).IsTop w ↔ rep.IsTop w :=
  (cast_isTop_iff _ _ _ w).trans (rep.liftIter_isTop_iff (k' - k) w)

@[simp] theorem liftTo_isBot_iff {k' : ℕ} (rep : PartiteRep H k n) (hle : k ≤ k') (w : W) :
    (rep.liftTo hle).IsBot w ↔ rep.IsBot w := by
  rw [isBot_iff_not_isTop, isBot_iff_not_isTop, liftTo_isTop_iff]

@[simp] theorem liftTo_topSet {k' : ℕ} (rep : PartiteRep H k n) (hle : k ≤ k') :
    (rep.liftTo hle).topSet = rep.topSet := Set.ext fun w ↦ rep.liftTo_isTop_iff hle w

@[simp] theorem liftTo_botSet {k' : ℕ} (rep : PartiteRep H k n) (hle : k ≤ k') :
    (rep.liftTo hle).botSet = rep.botSet := Set.ext fun w ↦ rep.liftTo_isBot_iff hle w

end Lift
end PartiteRep

/-- `HasKPartiteRep` is closed downwards under subgraph copy containment `H₁ ⊑ H₂`. -/
theorem IsContained.hasKPartiteRep {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {k : ℕ} (h : H₁ ⊑ H₂) (hrep : H₂.HasKPartiteRep k) : H₁.HasKPartiteRep k :=
  let ⟨f⟩ := h; let ⟨n, ⟨rep⟩⟩ := hrep; ⟨n, ⟨rep.compCopy f⟩⟩

/-- `HasPartiteRep` is closed downwards under subgraph copy containment `H₁ ⊑ H₂`. -/
theorem IsContained.hasPartiteRep {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (h : H₁ ⊑ H₂) (hrep : H₂.HasPartiteRep) : H₁.HasPartiteRep :=
  let ⟨k, hk⟩ := hrep; ⟨k, h.hasKPartiteRep hk⟩

/-- `HasKPartiteRep` is closed under spanning subgraphs `H₁ ≤ H₂`. -/
theorem HasKPartiteRep.mono {W : Type*} {H₁ H₂ : SimpleGraph W} {k : ℕ} (hle : H₁ ≤ H₂)
    (hrep : H₂.HasKPartiteRep k) : H₁.HasKPartiteRep k :=
  (IsContained.of_le hle).hasKPartiteRep hrep

/-- `HasPartiteRep` is closed under spanning subgraphs `H₁ ≤ H₂`. -/
theorem HasPartiteRep.mono {W : Type*} {H₁ H₂ : SimpleGraph W} (hle : H₁ ≤ H₂)
    (hrep : H₂.HasPartiteRep) : H₁.HasPartiteRep :=
  (IsContained.of_le hle).hasPartiteRep hrep

/-- Every induced subgraph of a graph with a `k`-partite representation has a `k`-partite
representation. -/
theorem HasKPartiteRep.induce {W : Type*} {H : SimpleGraph W} {k : ℕ} (hrep : H.HasKPartiteRep k)
    (s : Set W) : (H.induce s).HasKPartiteRep k :=
  IsContained.hasKPartiteRep ⟨Copy.induce H s⟩ hrep

/-- Every induced subgraph of a graph with a partite representation has a partite representation. -/
theorem HasPartiteRep.induce {W : Type*} {H : SimpleGraph W} (hrep : H.HasPartiteRep)
    (s : Set W) : (H.induce s).HasPartiteRep :=
  IsContained.hasPartiteRep ⟨Copy.induce H s⟩ hrep

/-- Graph isomorphism invariance of `HasKPartiteRep`. -/
theorem Iso.hasKPartiteRep_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) {k : ℕ} : H₁.HasKPartiteRep k ↔ H₂.HasKPartiteRep k :=
  ⟨e.isContained'.hasKPartiteRep, e.isContained.hasKPartiteRep⟩

/-- Graph isomorphism invariance of `HasPartiteRep`. -/
theorem Iso.hasPartiteRep_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.HasPartiteRep ↔ H₂.HasPartiteRep :=
  ⟨e.isContained'.hasPartiteRep, e.isContained.hasPartiteRep⟩

/-- Every graph with a `k`-partite representation is cubical. -/
theorem HasKPartiteRep.isCubical {W : Type*} {H : SimpleGraph W} {k : ℕ}
    (h : H.HasKPartiteRep k) : H.IsCubical :=
  let ⟨_, ⟨rep⟩⟩ := h; rep.isCubical

/-- Every graph with a partite representation is cubical. -/
theorem HasPartiteRep.isCubical {W : Type*} {H : SimpleGraph W} (h : H.HasPartiteRep) :
    H.IsCubical :=
  let ⟨_, hk⟩ := h; hk.isCubical

/-- Every graph with a partite representation has a finite vertex set. -/
theorem HasPartiteRep.finite {W : Type*} {H : SimpleGraph W} (h : H.HasPartiteRep) : Finite W :=
  h.isCubical.finite

/-- Every graph with a partite representation is bipartite. -/
theorem HasPartiteRep.isBipartite {W : Type*} {H : SimpleGraph W} (h : H.HasPartiteRep) :
    H.IsBipartite :=
  h.isCubical.isBipartite

/-- Every graph with a partite representation is $C_4$-free. -/
theorem HasPartiteRep.free_cycleGraph_four {W : Type*} {H : SimpleGraph W} (h : H.HasPartiteRep) :
    (cycleGraph 4).Free H := by
  obtain ⟨k, n, ⟨rep⟩⟩ := h
  intro hcont
  exact cubeEdgeLayer_free_cycleGraph_four n k (hcont.trans rep.isContained_cubeEdgeLayer)

/-- **`(k + 1)`-lifting preserving top vertices**: if `H` admits a `k`-partite representation with
top vertex set `T`, then `H` admits a `(k + 1)`-partite representation with the same top vertex
set `T`. -/
theorem exists_partiteRep_succ_topSet_eq {W : Type*} {H : SimpleGraph W} {k : ℕ} {T : Set W}
    (h : ∃ n : ℕ, ∃ rep : PartiteRep H k n, rep.topSet = T) :
    ∃ n' : ℕ, ∃ rep' : PartiteRep H (k + 1) n', rep'.topSet = T :=
  let ⟨n, rep, hT⟩ := h
  ⟨n + 1, rep.lift, rep.lift_topSet.trans hT⟩

/-- If `H` has a `k`-partite representation, then `H` has a `(k + 1)`-partite representation. -/
theorem HasKPartiteRep.succ {W : Type*} {H : SimpleGraph W} {k : ℕ} (h : H.HasKPartiteRep k) :
    H.HasKPartiteRep (k + 1) :=
  let ⟨n, ⟨rep⟩⟩ := h; ⟨n + 1, ⟨rep.lift⟩⟩

/-- Monotonicity of `HasKPartiteRep` in the layer parameter: if `H` has a `k`-partite
representation and `k ≤ k'`, then `H` has a `k'`-partite representation. -/
theorem HasKPartiteRep.of_le {W : Type*} {H : SimpleGraph W} {k k' : ℕ}
    (h : H.HasKPartiteRep k) (hle : k ≤ k') : H.HasKPartiteRep k' :=
  let ⟨n, ⟨rep⟩⟩ := h; ⟨n + (k' - k), ⟨rep.liftTo hle⟩⟩

end StructureAndLifting

/-! ### 3. Positive and Negative Partite-Representation Benchmarks -/
section Benchmarks

/-- Canonical `1`-partite representation in `Q_1` of any simple graph on a subsingleton vertex
type, sending every vertex (if any) to `{0} ∈ V_1(Q_1)`. -/
@[expose] def subsingletonPartiteRep {W : Type*} [Subsingleton W] (H : SimpleGraph W) :
    PartiteRep H 1 1 :=
  PartiteRep.mkOfSetHypercube le_rfl le_rfl (fun _ ↦ {0})
    (fun u v _ ↦ Subsingleton.elim u v)
    (fun _ ↦ Or.inl rfl)
    (fun {u v} huv ↦ (huv.ne (Subsingleton.elim u v)).elim)
    (fun _ ↦ 0)
    (fun _ _ x _ y _ _ ↦ Subsingleton.elim x y)

/-- Every simple graph on a subsingleton vertex type admits a `1`-partite representation. -/
theorem hasKPartiteRep_of_subsingleton {W : Type*} [Subsingleton W] (H : SimpleGraph W) :
    H.HasKPartiteRep 1 :=
  ⟨1, ⟨subsingletonPartiteRep H⟩⟩

/-- Every simple graph on a subsingleton vertex type admits a partite representation. -/
theorem hasPartiteRep_of_subsingleton {W : Type*} [Subsingleton W] (H : SimpleGraph W) :
    H.HasPartiteRep :=
  (hasKPartiteRep_of_subsingleton H).hasPartiteRep

/-- Canonical `1`-partite representation of $K_1$ (`completeGraph (Fin 1)`) in `Q_1`. -/
@[expose] def completeGraphOnePartiteRep : PartiteRep (completeGraph (Fin 1)) 1 1 :=
  subsingletonPartiteRep (completeGraph (Fin 1))

/-- The single-vertex graph $K_1$ admits a `1`-partite representation. -/
theorem hasKPartiteRep_completeGraph_one : (completeGraph (Fin 1)).HasKPartiteRep 1 :=
  ⟨1, ⟨completeGraphOnePartiteRep⟩⟩

/-- The single-vertex graph $K_1$ admits a partite representation. -/
theorem hasPartiteRep_completeGraph_one : (completeGraph (Fin 1)).HasPartiteRep :=
  hasKPartiteRep_completeGraph_one.hasPartiteRep

/-- Canonical `1`-partite representation of $K_2$ (`completeGraph (Fin 2)`) in `Q_1` sending
`0 ↦ ∅` and `1 ↦ {0}`. -/
@[expose] def completeGraphTwoPartiteRep : PartiteRep (completeGraph (Fin 2)) 1 1 :=
  PartiteRep.mkOfSetHypercube le_rfl le_rfl (fun i ↦ if i = 0 then ∅ else {0})
    (by intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide)
    (by intro i; fin_cases i <;> decide)
    (by intro i j hij; fin_cases i <;> fin_cases j <;> revert hij <;> decide)
    (fun _ ↦ 0)
    (fun _ _ x _ y _ _ ↦ Subsingleton.elim x y)

/-- The single-edge graph $K_2$ admits a `1`-partite representation. -/
theorem hasKPartiteRep_completeGraph_two : (completeGraph (Fin 2)).HasKPartiteRep 1 :=
  ⟨1, ⟨completeGraphTwoPartiteRep⟩⟩

/-- The single-edge graph $K_2$ admits a partite representation. -/
theorem hasPartiteRep_completeGraph_two : (completeGraph (Fin 2)).HasPartiteRep :=
  hasKPartiteRep_completeGraph_two.hasPartiteRep

/-- Every subgraph induced on a pair `{u, v}` of vertices admits a `1`-partite representation. -/
theorem hasKPartiteRep_induce_pair {W : Type*} (H : SimpleGraph W) (u v : W) :
    (H.induce ({u, v} : Set W)).HasKPartiteRep 1 := by
  classical
  let f : ({u, v} : Set W) → Fin 2 := fun x ↦ if x.val = u then 0 else 1
  have hinj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    apply Subtype.ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
    · exact hxu.trans hyu.symm
    · by_cases hvu : v = u
      · exact hxu.trans (hvu.symm.trans hyv.symm)
      · simp [f, hxu, hyv, hvu] at hxy
    · by_cases hvu : v = u
      · exact hxv.trans (hvu.trans hyu.symm)
      · simp [f, hxv, hyu, hvu] at hxy
    · exact hxv.trans hyv.symm
  have hcont : H.induce ({u, v} : Set W) ⊑ completeGraph (Fin 2) :=
    ⟨⟨⟨f, fun hadj ↦ hinj.ne hadj.ne⟩, hinj⟩⟩
  exact hcont.hasKPartiteRep hasKPartiteRep_completeGraph_two

/-- Every subgraph induced on a pair `{u, v}` of vertices admits a partite representation. -/
theorem hasPartiteRep_induce_pair {W : Type*} (H : SimpleGraph W) (u v : W) :
    (H.induce ({u, v} : Set W)).HasPartiteRep :=
  (hasKPartiteRep_induce_pair H u v).hasPartiteRep

/-- Every block of an acyclic simple graph admits a `1`-partite representation. -/
theorem hasKPartiteRep_induce_of_isAcyclic_isBlock {W : Type*} {H : SimpleGraph W}
    (hacyc : H.IsAcyclic) {B : Set W} (hB : H.IsBlock B) :
    (H.induce B).HasKPartiteRep 1 := by
  rcases B.subsingleton_or_nontrivial with hsub | hnt
  · have : Subsingleton B := hsub.coe_sort
    exact hasKPartiteRep_of_subsingleton (H.induce B)
  · obtain ⟨u, v, _, rfl⟩ := hacyc.exists_adj_pair_of_isBlock hB hnt
    exact hasKPartiteRep_induce_pair H u v

/-- Every block of an acyclic simple graph admits a partite representation. -/
theorem hasPartiteRep_induce_of_isAcyclic_isBlock {W : Type*} {H : SimpleGraph W}
    (hacyc : H.IsAcyclic) {B : Set W} (hB : H.IsBlock B) :
    (H.induce B).HasPartiteRep :=
  (hasKPartiteRep_induce_of_isAcyclic_isBlock hacyc hB).hasPartiteRep

/-- Explicit `2`-partite representation of the $8$-cycle `cycleGraph 8` in `setHypercubeGraph 4`
via the cycle `{0}, {0, 2}, {2}, {1, 2}, {1}, {1, 3}, {3}, {0, 3}` with bipartition
`U_0 = {0, 1}` and `U_1 = {2, 3}`. -/
@[expose] def cycleGraphEightPartiteRep : PartiteRep (cycleGraph 8) 2 4 :=
  PartiteRep.mkOfSetHypercube (by decide) (by decide)
    (fun w ↦ match w with
      | 0 => {0} | 1 => {0, 2} | 2 => {2} | 3 => {1, 2}
      | 4 => {1} | 5 => {1, 3} | 6 => {3} | 7 => {0, 3})
    (by intro u v huv; fin_cases u <;> fin_cases v <;> revert huv <;> decide)
    (by intro w; fin_cases w <;> decide)
    (by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp only [cycleGraph_adj] at huv <;> revert huv <;> decide)
    (fun i ↦ if i.val < 2 then 0 else 1)
    (by
      intro w hw x hx y hy hxy
      fin_cases w <;> fin_cases x <;> fin_cases y <;> revert hw hx hy hxy <;> decide)

/-- The $8$-cycle `cycleGraph 8` admits a `2`-partite representation. -/
theorem hasKPartiteRep_cycleGraph_eight : (cycleGraph 8).HasKPartiteRep 2 :=
  ⟨4, ⟨cycleGraphEightPartiteRep⟩⟩

/-- **Positive benchmark**: the $8$-cycle `cycleGraph 8` admits a partite representation. -/
theorem hasPartiteRep_cycleGraph_eight : (cycleGraph 8).HasPartiteRep :=
  hasKPartiteRep_cycleGraph_eight.hasPartiteRep

/-- **Non-bipartite obstruction**: $K_3$ (`completeGraph (Fin 3)`) admits no partite
representation. -/
theorem not_hasPartiteRep_completeGraph_three : ¬(completeGraph (Fin 3)).HasPartiteRep := by
  intro hrep
  obtain ⟨c⟩ := hrep.isBipartite
  have h01 : c 0 ≠ c 1 := c.valid (by decide : (completeGraph (Fin 3)).Adj 0 1)
  have h02 : c 0 ≠ c 2 := c.valid (by decide : (completeGraph (Fin 3)).Adj 0 2)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : (completeGraph (Fin 3)).Adj 1 2)
  have hc0 := (c 0).isLt; have hc1 := (c 1).isLt; have hc2 := (c 2).isLt
  omega

/-- **Negative cubical benchmark**: the $4$-cycle `cycleGraph 4` admits no partite representation
because every hypercube edge layer is $C_4$-free. -/
theorem not_hasPartiteRep_cycleGraph_four : ¬(cycleGraph 4).HasPartiteRep :=
  fun h ↦ h.free_cycleGraph_four .rfl

/-- `cycleGraph 4` separates cubicality from admitting a partite representation. -/
theorem isCubical_and_not_hasPartiteRep_cycleGraph_four :
    (cycleGraph 4).IsCubical ∧ ¬(cycleGraph 4).HasPartiteRep :=
  ⟨isCubical_cycleGraph_four, not_hasPartiteRep_cycleGraph_four⟩

end Benchmarks

/-! ### 4. Axenovich's Open Block Partite-Representation Question -/
section OpenQuestion

/-- **Axenovich's Block Partite-Representation Question** (M. Axenovich, *A class of graphs of
zero Turán density in a hypercube*, Combinatorics, Probability and Computing 33 (2024), Open
Question): does every finite cubical graph `H` having zero Turán density in a hypercube satisfy
that every block of `H` admits a partite representation? -/
@[expose] def AxenovichBlockPartiteQuestion : Prop :=
  ∀ {W : Type} [Finite W] (H : SimpleGraph W),
    H.IsCubical → H.HasZeroHypercubeTuranDensity →
      ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep

/-- Definitional expansion of `SimpleGraph.AxenovichBlockPartiteQuestion`. -/
theorem axenovichBlockPartiteQuestion_def :
    AxenovichBlockPartiteQuestion =
      (∀ {W : Type} [Finite W] (H : SimpleGraph W),
        H.IsCubical → H.HasZeroHypercubeTuranDensity →
          ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep) := rfl

/-- Universe-polymorphic elimination under `AxenovichBlockPartiteQuestion`: for a cubical graph `H`
on an arbitrary vertex type `W : Type*` with zero hypercube Turán density, every block of `H`
admits a partite representation. -/
theorem AxenovichBlockPartiteQuestion.hasPartiteRep_induce_of_isBlock.{u}
    (hQ : AxenovichBlockPartiteQuestion) {W : Type u} {H : SimpleGraph W}
    (hcub : H.IsCubical) (hzero : H.HasZeroHypercubeTuranDensity) {B : Set W}
    (hB : H.IsBlock B) : (H.induce B).HasPartiteRep := by
  classical
  have : Finite W := hcub.finite
  cases nonempty_fintype W
  let ev : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let e : H ≃g H.map ev := Iso.map ev H
  have hcub' : (H.map ev).IsCubical := hcub.congr e
  have hzero' : (H.map ev).HasZeroHypercubeTuranDensity :=
    (hasZeroHypercubeTuranDensity_congr e).mp hzero
  have hB' : (H.map ev).IsBlock (e '' B) := e.isBlock_image_iff.mpr hB
  have hrep' : ((H.map ev).induce (e '' B)).HasPartiteRep := hQ (H.map ev) hcub' hzero' (e '' B) hB'
  exact (e.induce e.injective.injOn.bijOn_image).hasPartiteRep_iff.mpr hrep'

/-- Universe-polymorphic equivalence for `AxenovichBlockPartiteQuestion` over `Type u` (with no
separate `[Finite W]` binder needed since `H.IsCubical` implies `Finite W`). -/
theorem axenovichBlockPartiteQuestion_iff_forall_type.{u} :
    AxenovichBlockPartiteQuestion ↔
      ∀ {W : Type u} (H : SimpleGraph W),
        H.IsCubical → H.HasZeroHypercubeTuranDensity →
          ∀ B : Set W, H.IsBlock B → (H.induce B).HasPartiteRep :=
  ⟨fun hQ {_} _ hcub hzero _ hB ↦ hQ.hasPartiteRep_induce_of_isBlock hcub hzero hB,
    fun h {W} _ H hcub hzero B hB ↦ by
      classical
      have : Finite W := hcub.finite
      cases nonempty_fintype W
      let ev : W ≃ ULift.{u} (Fin (Fintype.card W)) := (Fintype.equivFin W).trans Equiv.ulift.symm
      let e : H ≃g H.map ev := Iso.map ev H
      have hrep := h (H.map ev) (hcub.congr e) ((hasZeroHypercubeTuranDensity_congr e).mp hzero)
        (e '' B) (e.isBlock_image_iff.mpr hB)
      exact (e.induce e.injective.injOn.bijOn_image).hasPartiteRep_iff.mpr hrep⟩

/-- Under `AxenovichBlockPartiteQuestion`, every connected cubical graph without cut vertices
having zero hypercube Turán density admits a partite representation itself. -/
theorem AxenovichBlockPartiteQuestion.hasPartiteRep_of_connected_no_cutVertex.{u}
    (hQ : AxenovichBlockPartiteQuestion) {W : Type u} {H : SimpleGraph W}
    (hconn : H.Connected) (hcut : ∀ v : W, ¬H.IsCutVertex v) (hcub : H.IsCubical)
    (hzero : H.HasZeroHypercubeTuranDensity) : H.HasPartiteRep := by
  let topIso : H.induce (Set.univ : Set W) ≃g H :=
    { toEquiv := Equiv.Set.univ W
      map_rel_iff' := Iff.rfl }
  have huniv_block : H.IsBlock (Set.univ : Set W) := by
    rw [isBlock_iff]
    refine ⟨topIso.connected_iff.mpr hconn, fun v hv ↦ ?_, fun _ _ _ hsub ↦
      (Set.eq_univ_of_univ_subset hsub).symm⟩
    exact hcut (topIso v) (topIso.isCutVertex_iff.mpr hv)
  exact topIso.hasPartiteRep_iff.mp (hQ.hasPartiteRep_induce_of_isBlock hcub hzero huniv_block)

end OpenQuestion

end SimpleGraph
