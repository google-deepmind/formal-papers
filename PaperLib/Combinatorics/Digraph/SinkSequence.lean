/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Acyclic

/-!
# Sink Sequences and Sink Elimination Index of Digraphs

This module develops the iterated sink-elimination sequence `(W_i)_{i ∈ ℕ}`, stage vertex subsets
`(V(D_i))_{i ∈ ℕ}`, induced stage digraphs `(D_i)_{i ∈ ℕ}`, walk-length characterizations from
`W_i`, finite termination via the sink elimination index `ζ(D)`, and the Eoh–Kim–Yoon (2020)
sink-sequence characterization of directed acyclicity. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Digraph.sinkStageVerts`: the `i`-th stage vertex set `V(D_i)` obtained by iteratively removing
  sinks.
* `Digraph.sinkLayer`: the `i`-th sink layer `W_i`, consisting of all sinks of the `i`-th stage
  digraph `D_i`.
* `Digraph.sinkStageDigraph`: the `i`-th induced stage digraph `D_i = D[V(D_i)]`.
* `Digraph.sinkElimIndex`: on finite vertex types, the sink elimination index `ζ(D)`, defined as
  the least stage `k` with `W_k = V_k` or `W_k = ∅`.

## Main results

* `Digraph.sinkStageVerts_antitone`, `Digraph.sinkStageVerts_eq_compl_iUnion`,
  `Digraph.biUnion_sinkLayer_union_sinkStageVerts`, `Digraph.pairwise_disjoint_sinkLayer`,
  `Digraph.adj_notMem_sinkStageVerts_of_mem_sinkLayer`,
  `Digraph.exists_adj_mem_sinkLayer_of_mem_sinkLayer_succ`: unconditional monotonicity,
  complement/partition identities, pairwise disjointness, and escape/predecessor laws for the sink
  sequence.
* `Digraph.Iso.sinkStageVerts_eq`, `Digraph.Iso.sinkLayer_eq`, `Digraph.Iso.sinkElimIndex_eq`:
  invariance of stage vertex sets, sink layers, and the sink elimination index under digraph
  isomorphisms.
* `Digraph.mem_sinkStageVerts_of_mem_isCycle`, `Digraph.not_mem_sinkLayer_of_isCycle`: vertices on
  positive-length closed walks and directed cycles survive every stage and never enter any sink
  layer.
* `Digraph.exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer`,
  `Digraph.arrowWalk_length_le_of_mem_sinkLayer`, `Digraph.mem_sinkLayer_walk_lengths`,
  `Digraph.isPath_arrowWalk_of_mem_sinkLayer`: exact walk-length spectrum `Set.Iic i`, endpoint
  bounds, and automatic simplicity for walks starting in `W_i`.
* `Digraph.exists_sinkSequence_stop`, `Digraph.sinkElimIndex_le_ncard_sub_one`,
  `Digraph.sinkElimIndex_le_card_sub_one`,
  `Digraph.not_isSink_induce_sinkStageVerts_of_not_isAcyclic`,
  `Digraph.exists_adj_sinkStageVerts_of_sinkLayer_sinkElimIndex_eq_empty`: finite termination,
  sharp bound `ζ(D) ≤ |V| - 1`, and sinkless-core behavior at `D_{ζ(D)}`.
* `Digraph.isAcyclic_tfae_sinkSequence`,
  `Digraph.sinkLayer_sinkElimIndex_eq_empty_iff_not_isAcyclic`,
  `Digraph.isAcyclic_sinkStageVerts_of_mem_sinkLayer_le`,
  `Digraph.IsAcyclic.arrowWalk_length_le_sinkElimIndex`,
  `Digraph.IsAcyclic.exists_arrowWalk_length_eq_sinkElimIndex`: the Eoh–Kim–Yoon (2020) three-way
  characterization of directed acyclicity on finite nonempty digraphs and sharp walk-length bounds
  up to `ζ(D)`.
* `Digraph.exists_fin_three_path_sinkSequence`, `Digraph.exists_fin_three_cycle_sinkSequence`,
  `Digraph.exists_fin_four_cycle_with_sink_sinkSequence`: concrete non-vacuity and sharpness
  witnesses on `Fin 3` and `Fin 4`.

## Implementation notes

Sections 1–2 hold for arbitrary (possibly infinite) vertex types `V : Type*`; on infinite carriers
the sink sequence need not stabilize. Self-loops `(v, v)` exclude `v` from every `D.sinkLayer i`,
placing `v ∈ D.sinkStageVerts i` for all `i`. On empty `V`, `D` is vacuously acyclic with
`D.sinkElimIndex = 0` and `D.sinkLayer 0 = ∅`, so `[Nonempty V]` is essential in
`Digraph.isAcyclic_tfae_sinkSequence` and
`Digraph.sinkLayer_sinkElimIndex_eq_empty_iff_not_isAcyclic`.

## References

* J. Bang-Jensen and G. Gutin, *Classes of Directed Graphs*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-71840-8.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, London, 2008.
* F. Harary, R. Z. Norman, and D. Cartwright, *Structural Models: An Introduction to the Theory of
  Directed Graphs*, John Wiley & Sons, New York, 1965.
* L. Mirsky, *A Dual of Dilworth's Decomposition Theorem*, Amer. Math. Monthly 78 (1971),
  876–877, doi:10.1080/00029890.1971.11992886.
* R. P. Dilworth, *A Decomposition Theorem for Partially Ordered Sets*, Ann. of Math. 51 (1950),
  161–166, doi:10.2307/1969503.
* Ji-Hwan Jung, Suh-Ryung Kim, Hyesun Yoon, *On competition indices and periods of multipartite
  tournaments*, arXiv:2012.08147 (2020) (source licensed under CC BY 4.0).

## Tags

digraph, sink sequence, sink elimination index, acyclic digraph, directed walk
-/

public section

open Relation

namespace Digraph

/-! ### 1. Unconditional sink sequences -/

section SinkSequence

variable {V W : Type*}

/-- The `i`-th stage vertex set `V(D_i)` in the iterated sink-elimination sequence of `D`. -/
@[expose] def sinkStageVerts (D : Digraph V) : ℕ → Set V :=
  Nat.rec Set.univ fun _ S ↦ S \ {v ∈ S | ∀ w ∈ S, ¬ D.Adj v w}

/-- Definitional unfolding of `Digraph.sinkStageVerts`. -/
lemma sinkStageVerts_def (D : Digraph V) :
    D.sinkStageVerts = Nat.rec Set.univ fun _ S ↦ S \ {v ∈ S | ∀ w ∈ S, ¬ D.Adj v w} := rfl

/-- The `0`-th stage vertex set `D.sinkStageVerts 0` is `Set.univ`. -/
@[simp] theorem sinkStageVerts_zero (D : Digraph V) : D.sinkStageVerts 0 = Set.univ := rfl

/-- The `i`-th sink set `W_i` of `D`: vertices of `D.sinkStageVerts i` with no out-neighbor in
`D.sinkStageVerts i`. -/
@[expose] def sinkLayer (D : Digraph V) (i : ℕ) : Set V :=
  {v ∈ D.sinkStageVerts i | ∀ w ∈ D.sinkStageVerts i, ¬ D.Adj v w}

/-- Definitional unfolding of `Digraph.sinkLayer`. -/
lemma sinkLayer_def (D : Digraph V) (i : ℕ) :
    D.sinkLayer i = {v ∈ D.sinkStageVerts i | ∀ w ∈ D.sinkStageVerts i, ¬ D.Adj v w} := rfl

/-- Membership characterization for `Digraph.sinkLayer`. -/
@[simp, grind =] theorem mem_sinkLayer_iff {D : Digraph V} {i : ℕ} {v : V} :
    v ∈ D.sinkLayer i ↔ v ∈ D.sinkStageVerts i ∧ ∀ w ∈ D.sinkStageVerts i, ¬ D.Adj v w := .rfl

/-- Stage recurrence `D.sinkStageVerts (i + 1) = D.sinkStageVerts i \ D.sinkLayer i`. -/
theorem sinkStageVerts_succ (D : Digraph V) (i : ℕ) :
    D.sinkStageVerts (i + 1) = D.sinkStageVerts i \ D.sinkLayer i := rfl

/-- The `i`-th stage digraph `D_i := D[D.sinkStageVerts i]` in the sink sequence of `D`. -/
@[expose] def sinkStageDigraph (D : Digraph V) (i : ℕ) : Digraph (D.sinkStageVerts i) :=
  D.induce (D.sinkStageVerts i)

/-- Definitional unfolding of `Digraph.sinkStageDigraph`. -/
lemma sinkStageDigraph_def (D : Digraph V) (i : ℕ) :
    D.sinkStageDigraph i = D.induce (D.sinkStageVerts i) := rfl

/-- Adjacency characterization for `Digraph.sinkStageDigraph`. -/
@[simp, grind =] theorem sinkStageDigraph_adj (D : Digraph V) (i : ℕ) (u v : D.sinkStageVerts i) :
    (D.sinkStageDigraph i).Adj u v ↔ D.Adj u.val v.val := induce_adj

/-- `v ∈ D.sinkLayer i` iff `v ∈ D.sinkStageVerts i` and `v` is a sink of
`D.induce (D.sinkStageVerts i)`. -/
theorem mem_sinkLayer_iff_isSink_induce {D : Digraph V} {i : ℕ} {v : V} :
    v ∈ D.sinkLayer i ↔
      ∃ hv : v ∈ D.sinkStageVerts i, (D.induce (D.sinkStageVerts i)).IsSink ⟨v, hv⟩ := by
  rw [mem_sinkLayer_iff]
  exact ⟨fun ⟨hv, hw⟩ ↦ ⟨hv, fun w hadj ↦ hw w.val w.property (induce_adj.mp hadj)⟩,
    fun ⟨hv, hsink⟩ ↦ ⟨hv, fun w hw hadj ↦ hsink ⟨w, hw⟩ (induce_adj.mpr hadj)⟩⟩

/-- A stage vertex `v : D.sinkStageVerts i` is a sink of `D.sinkStageDigraph i` iff
`v.1 ∈ D.sinkLayer i`. -/
theorem isSink_sinkStageDigraph_iff {D : Digraph V} {i : ℕ} {v : D.sinkStageVerts i} :
    (D.sinkStageDigraph i).IsSink v ↔ v.val ∈ D.sinkLayer i := by
  rw [sinkStageDigraph_def, mem_sinkLayer_iff_isSink_induce]
  exact ⟨fun h ↦ ⟨v.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- A vertex belongs to `D.sinkLayer 0` if and only if it is a sink of `D`. -/
theorem mem_sinkLayer_zero_iff {D : Digraph V} {v : V} : v ∈ D.sinkLayer 0 ↔ D.IsSink v := by
  simp [mem_sinkLayer_iff, isSink_iff]

/-- Every sink set `D.sinkLayer i` is contained in `D.sinkStageVerts i`. -/
theorem sinkLayer_subset_sinkStageVerts (D : Digraph V) (i : ℕ) :
    D.sinkLayer i ⊆ D.sinkStageVerts i := fun _ h ↦ h.1

/-- The stage vertex sets `D.sinkStageVerts` are antitone in `i : ℕ`. -/
theorem sinkStageVerts_antitone (D : Digraph V) : Antitone D.sinkStageVerts :=
  antitone_nat_of_succ_le fun i ↦ by
    rw [sinkStageVerts_succ]
    exact Set.sdiff_subset

/-- At stage `i`, the surviving vertices equal `(⋃ j < i, D.sinkLayer j)ᶜ`. -/
theorem sinkStageVerts_eq_compl_iUnion (D : Digraph V) (i : ℕ) :
    D.sinkStageVerts i = (⋃ j < i, D.sinkLayer j)ᶜ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sinkStageVerts_succ, ih]
    ext v
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_iUnion, exists_prop,
      Nat.lt_succ_iff_lt_or_eq, not_exists, not_and]
    exact ⟨fun ⟨h1, h2⟩ j hj ↦ hj.elim (h1 j) (fun heq ↦ heq ▸ h2),
      fun h ↦ ⟨fun j hj ↦ h j (.inl hj), h i (.inr rfl)⟩⟩

/-- For every stage `i`, `(⋃ j < i, D.sinkLayer j) ∪ D.sinkStageVerts i = Set.univ`. -/
theorem biUnion_sinkLayer_union_sinkStageVerts (D : Digraph V) (i : ℕ) :
    (⋃ j < i, D.sinkLayer j) ∪ D.sinkStageVerts i = Set.univ := by
  rw [sinkStageVerts_eq_compl_iUnion, Set.union_compl_self]

/-- For every `i : ℕ`, `(⋃ j ≤ i, D.sinkLayer j) ∪ D.sinkStageVerts (i + 1) = Set.univ`. -/
theorem biUnion_le_sinkLayer_union_sinkStageVerts_succ (D : Digraph V) (i : ℕ) :
    (⋃ j ≤ i, D.sinkLayer j) ∪ D.sinkStageVerts (i + 1) = Set.univ := by
  simpa only [Nat.lt_succ_iff] using biUnion_sinkLayer_union_sinkStageVerts D (i + 1)

/-- The sink sets `D.sinkLayer i` are pairwise disjoint across distinct indices `i ≠ j`. -/
theorem pairwise_disjoint_sinkLayer (D : Digraph V) :
    Pairwise (fun i j ↦ Disjoint (D.sinkLayer i) (D.sinkLayer j)) := by
  have hlt : ∀ ⦃a b : ℕ⦄, a < b → Disjoint (D.sinkLayer a) (D.sinkLayer b) := fun a b hab ↦
    Set.disjoint_left.mpr fun v hva hvb ↦
      (sinkStageVerts_succ D a ▸
        D.sinkStageVerts_antitone hab (sinkLayer_subset_sinkStageVerts D b hvb)).2 hva
  exact fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim (fun h ↦ hlt h) fun h ↦ (hlt h).symm

/-- Any vertex reached by one arc from `u ∈ D.sinkLayer i` lies outside `D.sinkStageVerts i`. -/
theorem adj_notMem_sinkStageVerts_of_mem_sinkLayer {D : Digraph V} {i : ℕ} {u v : V}
    (hu : u ∈ D.sinkLayer i) (huv : D.Adj u v) : v ∉ D.sinkStageVerts i :=
  fun hv ↦ (mem_sinkLayer_iff.mp hu).2 v hv huv

/-- Any vertex reached by one arc from `u ∈ D.sinkLayer i` lies in `D.sinkLayer j` for some
`j < i`. -/
theorem exists_lt_mem_sinkLayer_of_mem_sinkLayer_of_adj {D : Digraph V} {i : ℕ} {u v : V}
    (hu : u ∈ D.sinkLayer i) (huv : D.Adj u v) : ∃ j < i, v ∈ D.sinkLayer j := by
  have hv : v ∉ D.sinkStageVerts i := adj_notMem_sinkStageVerts_of_mem_sinkLayer hu huv
  rw [sinkStageVerts_eq_compl_iUnion] at hv
  simpa only [Set.mem_compl_iff, not_not, Set.mem_iUnion, exists_prop] using hv

/-- Every vertex in `D.sinkLayer (i + 1)` has an out-neighbor in `D.sinkLayer i`. -/
theorem exists_adj_mem_sinkLayer_of_mem_sinkLayer_succ {D : Digraph V} {i : ℕ} {u : V}
    (hu : u ∈ D.sinkLayer (i + 1)) : ∃ w ∈ D.sinkLayer i, D.Adj u w := by
  have hu_succ : u ∈ D.sinkStageVerts (i + 1) := (mem_sinkLayer_iff.mp hu).1
  rw [sinkStageVerts_succ] at hu_succ
  have hu_not := hu_succ.2
  rw [mem_sinkLayer_iff] at hu_not
  push Not at hu_not
  obtain ⟨w, hw_stage, huw⟩ := hu_not hu_succ.1
  refine ⟨w, ?_, huw⟩
  by_contra hw_not
  exact (mem_sinkLayer_iff.mp hu).2 w ((sinkStageVerts_succ D i).symm ▸ ⟨hw_stage, hw_not⟩) huw

private lemma Iso.forall_not_adj_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} {T : Set W} (hST : ∀ w : V, φ w ∈ T ↔ w ∈ S) (v : V) :
    (∀ y ∈ T, ¬ E.Adj (φ v) y) ↔ (∀ w ∈ S, ¬ D.Adj v w) := by
  refine ⟨fun h w hw hadj ↦ h (φ w) ((hST w).mpr hw) (φ.map_rel_iff.mpr hadj),
    fun h y hy hadj ↦ ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective y
  exact h w ((hST w).mp hy) (φ.map_rel_iff.mp hadj)

private lemma Iso.set_eq_image_of_mem_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} {T : Set W} (hST : ∀ v : V, φ v ∈ T ↔ v ∈ S) : T = φ '' S := by
  ext y
  obtain ⟨v, rfl⟩ := φ.surjective y
  rw [hST]
  exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨_, hu, heq⟩ ↦ φ.injective heq ▸ hu⟩

/-- Digraph isomorphisms preserve and reflect membership in `sinkStageVerts`. -/
theorem Iso.mem_sinkStageVerts_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (i : ℕ) (v : V) :
    φ v ∈ E.sinkStageVerts i ↔ v ∈ D.sinkStageVerts i := by
  induction i generalizing v with
  | zero => simp
  | succ i ih =>
    rw [sinkStageVerts_succ, sinkStageVerts_succ, Set.mem_sdiff, Set.mem_sdiff,
      mem_sinkLayer_iff, mem_sinkLayer_iff, ih]
    exact and_congr_right fun _ ↦ not_congr <| and_congr Iff.rfl (φ.forall_not_adj_iff ih v)

/-- Digraph isomorphisms preserve and reflect membership in `sinkLayer`. -/
theorem Iso.mem_sinkLayer_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (i : ℕ) (v : V) :
    φ v ∈ E.sinkLayer i ↔ v ∈ D.sinkLayer i := by
  rw [Digraph.mem_sinkLayer_iff, Digraph.mem_sinkLayer_iff, φ.mem_sinkStageVerts_iff]
  exact and_congr_right fun _ ↦ φ.forall_not_adj_iff (φ.mem_sinkStageVerts_iff i) v

/-- Digraph isomorphisms map stage vertex sets to stage vertex sets. -/
theorem Iso.sinkStageVerts_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (i : ℕ) :
    E.sinkStageVerts i = φ '' D.sinkStageVerts i :=
  φ.set_eq_image_of_mem_iff (φ.mem_sinkStageVerts_iff i)

/-- Digraph isomorphisms map sink sets to sink sets. -/
theorem Iso.sinkLayer_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (i : ℕ) :
    E.sinkLayer i = φ '' D.sinkLayer i :=
  φ.set_eq_image_of_mem_iff (φ.mem_sinkLayer_iff i)

private lemma exists_adj_of_mem_vertices_ne_end {D : Digraph V} :
    ∀ {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) {u : V},
      u ∈ p.vertices → u = t ∨ ∃ w ∈ p.vertices, D.Adj u w
  | _, _, @Quiver.Path.nil _ .(_) _, _, hu =>
    .inl (by simpa only [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] using hu)
  | s, _, @Quiver.Path.cons _ .(_) _ y x q e, u, hu => by
    let q' : TauCeti.ArrowWalk D.AdjHom s y := q
    let e' : D.AdjHom y x := e
    let p' : TauCeti.ArrowWalk D.AdjHom s x := TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e'
    have hvert : p'.vertices = q'.vertices.concat x := TauCeti.ArrowWalk.vertices_cons q' e'
    have hu' : u ∈ q'.vertices ∨ u = x := by
      have hmem : u ∈ p'.vertices := hu
      rwa [hvert, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
    rcases hu' with hq | rfl
    · rcases exists_adj_of_mem_vertices_ne_end q' hq with rfl | ⟨w, hw, huw⟩
      · exact .inr ⟨x, @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ s x p', e'.down⟩
      · refine .inr ⟨w, ?_, huw⟩
        rw [hvert, List.concat_eq_append, List.mem_append]
        exact .inl hw
    · exact .inl rfl

private lemma exists_adj_of_length_pos {D : Digraph V} :
    ∀ {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t),
      0 < p.length → ∃ w ∈ p.vertices, D.Adj s w
  | _, _, @Quiver.Path.nil _ .(_) _, hp => (Nat.lt_irrefl 0 hp).elim
  | s, _, @Quiver.Path.cons _ .(_) _ y x q e, _ => by
    let q' : TauCeti.ArrowWalk D.AdjHom s y := q
    let e' : D.AdjHom y x := e
    let p' : TauCeti.ArrowWalk D.AdjHom s x := TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e'
    rcases Nat.eq_zero_or_pos q'.length with hq0 | hqpos
    · have hsy : s = y := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ s y q' hq0
      exact ⟨x, @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ s x p', hsy ▸ e'.down⟩
    · obtain ⟨w, hw, hsw⟩ := exists_adj_of_length_pos q' hqpos
      refine ⟨w, ?_, hsw⟩
      rw [TauCeti.ArrowWalk.vertices_cons (Q := D.AdjHom) q' e', List.concat_eq_append]
      exact List.mem_append.mpr (.inl hw)

/-- Every vertex on a positive-length closed directed walk has an out-neighbor on that walk. -/
theorem exists_adj_mem_vertices_of_closed_walk {D : Digraph V} {v : V}
    {p : TauCeti.ArrowWalk D.AdjHom v v} (hp : 0 < p.length) {u : V} (hu : u ∈ p.vertices) :
    ∃ w ∈ p.vertices, D.Adj u w :=
  (exists_adj_of_mem_vertices_ne_end p hu).elim (fun h ↦ h ▸ exists_adj_of_length_pos p hp) id

/-- Every vertex on a positive-length closed walk lies in `D.sinkStageVerts i` for every `i`. -/
theorem mem_sinkStageVerts_of_mem_closed_walk {D : Digraph V} {v : V}
    {p : TauCeti.ArrowWalk D.AdjHom v v} (hp : 0 < p.length) (i : ℕ) {u : V}
    (hu : u ∈ p.vertices) : u ∈ D.sinkStageVerts i := by
  induction i generalizing u with
  | zero => exact Set.mem_univ u
  | succ i ih =>
    rw [sinkStageVerts_succ, Set.mem_sdiff]
    refine ⟨ih hu, fun hu_sink ↦ ?_⟩
    obtain ⟨w, hw, huw⟩ := exists_adj_mem_vertices_of_closed_walk hp hu
    exact (mem_sinkLayer_iff.mp hu_sink).2 w (ih hw) huw

/-- No vertex on a positive-length closed directed walk belongs to `D.sinkLayer i`. -/
theorem not_mem_sinkLayer_of_mem_closed_walk {D : Digraph V} {v : V}
    {p : TauCeti.ArrowWalk D.AdjHom v v} (hp : 0 < p.length) (i : ℕ) {u : V}
    (hu : u ∈ p.vertices) : u ∉ D.sinkLayer i := by
  have hmem := mem_sinkStageVerts_of_mem_closed_walk hp (i + 1) hu
  rw [sinkStageVerts_succ] at hmem
  exact hmem.2

/-- Every vertex on a directed cycle `c.IsCycle` lies in `D.sinkStageVerts i` for every `i`. -/
theorem mem_sinkStageVerts_of_mem_isCycle {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) (i : ℕ) {u : V}
    (hu : u ∈ c.vertices) : u ∈ D.sinkStageVerts i :=
  mem_sinkStageVerts_of_mem_closed_walk ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1 i hu

/-- No vertex on a directed cycle `c.IsCycle` belongs to `D.sinkLayer i`. -/
theorem not_mem_sinkLayer_of_isCycle {D : Digraph V} {v : V}
    {c : TauCeti.ArrowWalk D.AdjHom v v} (hc : c.IsCycle) (i : ℕ) {u : V}
    (hu : u ∈ c.vertices) : u ∉ D.sinkLayer i :=
  not_mem_sinkLayer_of_mem_closed_walk ((TauCeti.ArrowWalk.isCycle_def c).mp hc).1 i hu

end SinkSequence

/-! ### 2. Directed walk lengths from sink layers -/

section WalkLengths

variable {V : Type*}

/-- For `u ∈ D.sinkLayer i` and `m ≤ i`, there exist `v ∈ D.sinkLayer (i - m)` and a directed walk
from `u` to `v` of length `m`. -/
theorem exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer {D : Digraph V} {i m : ℕ} {u : V}
    (hu : u ∈ D.sinkLayer i) (hm : m ≤ i) :
    ∃ v ∈ D.sinkLayer (i - m), ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length = m := by
  induction m generalizing i u with
  | zero => exact ⟨u, hu, .nil u, rfl⟩
  | succ m ih =>
    rcases i with _ | k
    · exact absurd hm (Nat.not_succ_le_zero m)
    · obtain ⟨w, hw, huw⟩ := exists_adj_mem_sinkLayer_of_mem_sinkLayer_succ hu
      obtain ⟨v, hv, q, hq⟩ := ih hw (Nat.le_of_succ_le_succ hm)
      refine ⟨v, by simpa only [Nat.succ_sub_succ_eq_sub] using hv,
        ((TauCeti.ArrowWalk.nil u).cons ⟨huw⟩).comp q, ?_⟩
      have hlen : (((TauCeti.ArrowWalk.nil u).cons ⟨huw⟩).comp q).length = 1 + q.length :=
        @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u w _ v q
      omega

/-- Any directed walk starting at `u ∈ D.sinkLayer i` ends in `D.sinkLayer j` with `j ≤ i` and
`p.length + j ≤ i`. -/
theorem exists_mem_sinkLayer_length_add_le_of_mem_sinkLayer {D : Digraph V} {i : ℕ} {u v : V}
    (hu : u ∈ D.sinkLayer i) (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ j ≤ i, v ∈ D.sinkLayer j ∧ p.length + j ≤ i := by
  induction p with
  | nil => exact ⟨i, le_rfl, hu, (Nat.zero_add i).le⟩
  | @cons x y q e ih =>
    obtain ⟨j, hji, hx, hlen⟩ := ih
    obtain ⟨k, hkj, hy⟩ := exists_lt_mem_sinkLayer_of_mem_sinkLayer_of_adj hx e.down
    refine ⟨k, hkj.le.trans hji, hy, ?_⟩
    change TauCeti.ArrowWalk.length q + 1 + k ≤ i
    omega

/-- Any directed walk starting at `u ∈ D.sinkLayer i` has length at most `i`. -/
theorem arrowWalk_length_le_of_mem_sinkLayer {D : Digraph V} {i : ℕ} {u v : V}
    (hu : u ∈ D.sinkLayer i) (p : TauCeti.ArrowWalk D.AdjHom u v) : p.length ≤ i := by
  obtain ⟨_, -, -, hlen⟩ := exists_mem_sinkLayer_length_add_le_of_mem_sinkLayer hu p
  omega

/-- Any positive-length directed walk starting at `u ∈ D.sinkLayer i` ends in
`⋃ j < i, D.sinkLayer j`. -/
theorem mem_biUnion_sinkLayer_of_arrowWalk_length_pos {D : Digraph V} {i : ℕ} {u v : V}
    (hu : u ∈ D.sinkLayer i) (p : TauCeti.ArrowWalk D.AdjHom u v) (hp : 0 < p.length) :
    v ∈ ⋃ j < i, D.sinkLayer j := by
  obtain ⟨j, -, hv, hlen⟩ := exists_mem_sinkLayer_length_add_le_of_mem_sinkLayer hu p
  exact Set.mem_iUnion₂.mpr ⟨j, by omega, hv⟩

/-- For `u ∈ D.sinkLayer i`, the set of walk lengths starting at `u` is `Set.Iic i`. -/
theorem mem_sinkLayer_walk_lengths {D : Digraph V} {i : ℕ} {u : V} (hu : u ∈ D.sinkLayer i) :
    {m : ℕ | ∃ (v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length = m} = Set.Iic i := by
  refine Set.ext fun m ↦ ⟨fun ⟨_, p, hp⟩ ↦ hp ▸ arrowWalk_length_le_of_mem_sinkLayer hu p, ?_⟩
  intro hm
  obtain ⟨v, -, p, hp⟩ := exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer hu hm
  exact ⟨v, p, hp⟩

/-- Every directed walk starting at a vertex `u ∈ D.sinkLayer i` is a simple directed path. -/
theorem isPath_arrowWalk_of_mem_sinkLayer {D : Digraph V} {i : ℕ} {u v : V}
    (hu : u ∈ D.sinkLayer i) (p : TauCeti.ArrowWalk D.AdjHom u v) : p.IsPath := by
  induction p with
  | nil => exact TauCeti.ArrowWalk.isPath_nil u
  | @cons x y q e ih =>
    let q' : TauCeti.ArrowWalk D.AdjHom u x := q
    let e' : D.AdjHom x y := e
    let p' : TauCeti.ArrowWalk D.AdjHom u y := TauCeti.ArrowWalk.cons (Q := D.AdjHom) q' e'
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons (Q := D.AdjHom) q' e']
    refine ((TauCeti.ArrowWalk.isPath_def q').mp ih).concat fun hy ↦ ?_
    obtain ⟨_, q₂, _⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ u x q' y hy
    let c : TauCeti.ArrowWalk D.AdjHom y y := TauCeti.ArrowWalk.cons (Q := D.AdjHom) q₂ e'
    obtain ⟨j, -, hj, -⟩ := exists_mem_sinkLayer_length_add_le_of_mem_sinkLayer hu p'
    exact not_mem_sinkLayer_of_mem_closed_walk (p := c) (Nat.succ_pos _) j
      (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ y y c) hj

end WalkLengths

/-! ### 3. Finite termination and the sink elimination index -/

section SinkElimIndex

variable {V W : Type*}

private lemma sinkStageVerts_ncard_add_le_of_lt_stop [Finite V] [Nonempty V] {D : Digraph V}
    {k : ℕ} (hstop : ∀ j < k, D.sinkLayer j ≠ D.sinkStageVerts j ∧ D.sinkLayer j ≠ ∅)
    {i : ℕ} (hi : i ≤ k) :
    (D.sinkStageVerts i).Nonempty ∧
      (D.sinkStageVerts i).ncard + i ≤ (Set.univ : Set V).ncard := by
  induction i with
  | zero => exact ⟨Set.univ_nonempty, by simp⟩
  | succ j ih =>
    obtain ⟨_, hcard_j⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hnsink, hne⟩ := hstop j hi
    have hsub : D.sinkLayer j ⊆ D.sinkStageVerts j := sinkLayer_subset_sinkStageVerts D j
    have hne_succ : (D.sinkStageVerts (j + 1)).Nonempty := by
      rw [sinkStageVerts_succ, ← Set.ne_empty_iff_nonempty]
      exact fun hdiff ↦ hnsink (Set.Subset.antisymm hsub (Set.sdiff_eq_empty.mp hdiff))
    have hpos : 0 < (D.sinkLayer j).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr (Set.ne_empty_iff_nonempty.mp hne)
    have heq : (D.sinkStageVerts (j + 1)).ncard + (D.sinkLayer j).ncard =
        (D.sinkStageVerts j).ncard := by
      rw [sinkStageVerts_succ]
      exact Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    exact ⟨hne_succ, by omega⟩

/-- On a finite vertex type, the sink sequence stops at some `k : ℕ` where
`D.sinkLayer k = D.sinkStageVerts k` or `D.sinkLayer k = ∅`. -/
theorem exists_sinkSequence_stop [Finite V] (D : Digraph V) :
    ∃ k : ℕ, D.sinkLayer k = D.sinkStageVerts k ∨ D.sinkLayer k = ∅ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, .inr (Set.eq_empty_of_isEmpty _)⟩
  · by_contra h
    push Not at h
    have ⟨hne, hcard⟩ := sinkStageVerts_ncard_add_le_of_lt_stop (D := D)
      (fun j _ ↦ ⟨(h j).1, Set.ne_empty_iff_nonempty.mpr (h j).2⟩)
      (le_rfl : (Set.univ : Set V).ncard ≤ (Set.univ : Set V).ncard)
    have hpos : 0 < (D.sinkStageVerts (Set.univ : Set V).ncard).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega

/-- The sink elimination index `ζ(D)`: the least `k : ℕ` such that
`D.sinkLayer k = D.sinkStageVerts k` or `D.sinkLayer k = ∅`. -/
@[expose] noncomputable def sinkElimIndex [Finite V] (D : Digraph V) : ℕ := by
  classical exact Nat.find D.exists_sinkSequence_stop

/-- Definitional unfolding of `Digraph.sinkElimIndex`. -/
lemma sinkElimIndex_def [Finite V] (D : Digraph V) :
    D.sinkElimIndex = by classical exact Nat.find D.exists_sinkSequence_stop := rfl

/-- At `D.sinkElimIndex`, either `D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex` or
`D.sinkLayer D.sinkElimIndex = ∅`. -/
theorem sinkElimIndex_spec [Finite V] (D : Digraph V) :
    D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex ∨
      D.sinkLayer D.sinkElimIndex = ∅ := by
  classical exact Nat.find_spec D.exists_sinkSequence_stop

/-- Minimality characterization of `Digraph.sinkElimIndex`. -/
theorem sinkElimIndex_eq_iff [Finite V] {D : Digraph V} {k : ℕ} :
    D.sinkElimIndex = k ↔
      (D.sinkLayer k = D.sinkStageVerts k ∨ D.sinkLayer k = ∅) ∧
        ∀ j < k, D.sinkLayer j ≠ D.sinkStageVerts j ∧ D.sinkLayer j ≠ ∅ := by
  classical
  rw [sinkElimIndex_def, Nat.find_eq_iff]
  simp only [not_or]

/-- Every sink set strictly before `D.sinkElimIndex` is nonempty. -/
theorem sinkLayer_ne_empty_of_lt_sinkElimIndex [Finite V] {D : Digraph V} {i : ℕ}
    (hi : i < D.sinkElimIndex) : D.sinkLayer i ≠ ∅ := by
  classical exact fun h ↦ Nat.find_min D.exists_sinkSequence_stop hi (.inr h)

/-- Every sink set strictly before `D.sinkElimIndex` is strictly smaller than its stage set. -/
theorem sinkLayer_ne_sinkStageVerts_of_lt_sinkElimIndex [Finite V] {D : Digraph V} {i : ℕ}
    (hi : i < D.sinkElimIndex) : D.sinkLayer i ≠ D.sinkStageVerts i := by
  classical exact fun h ↦ Nat.find_min D.exists_sinkSequence_stop hi (.inl h)

/-- On a finite nonempty vertex type, every stage up to `D.sinkElimIndex` is nonempty. -/
theorem sinkStageVerts_nonempty_of_le_sinkElimIndex [Finite V] [Nonempty V] {D : Digraph V}
    {i : ℕ} (hi : i ≤ D.sinkElimIndex) : (D.sinkStageVerts i).Nonempty :=
  (sinkStageVerts_ncard_add_le_of_lt_stop
    (fun _ hj ↦ ⟨sinkLayer_ne_sinkStageVerts_of_lt_sinkElimIndex hj,
      sinkLayer_ne_empty_of_lt_sinkElimIndex hj⟩) hi).1

/-- On any finite vertex type, `D.sinkElimIndex ≤ (Set.univ : Set V).ncard - 1`. -/
theorem sinkElimIndex_le_ncard_sub_one [Finite V] (D : Digraph V) :
    D.sinkElimIndex ≤ (Set.univ : Set V).ncard - 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hzero : D.sinkElimIndex = 0 := sinkElimIndex_eq_iff.mpr
      ⟨.inr (Set.eq_empty_of_isEmpty _), fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
    rw [hzero]
    exact Nat.zero_le _
  · have ⟨hne, hcard⟩ := sinkStageVerts_ncard_add_le_of_lt_stop (D := D)
      (fun _ hj ↦ ⟨sinkLayer_ne_sinkStageVerts_of_lt_sinkElimIndex hj,
        sinkLayer_ne_empty_of_lt_sinkElimIndex hj⟩) le_rfl
    have hpos : 0 < (D.sinkStageVerts D.sinkElimIndex).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega

/-- On any `[Fintype V]`, `D.sinkElimIndex ≤ Fintype.card V - 1`. -/
theorem sinkElimIndex_le_card_sub_one [Fintype V] (D : Digraph V) :
    D.sinkElimIndex ≤ Fintype.card V - 1 := by
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using sinkElimIndex_le_ncard_sub_one D

/-- Characterization of `D.sinkElimIndex = 0`. -/
theorem sinkElimIndex_eq_zero_iff [Finite V] (D : Digraph V) :
    D.sinkElimIndex = 0 ↔ D.sinkLayer 0 = D.sinkStageVerts 0 ∨ D.sinkLayer 0 = ∅ := by
  rw [sinkElimIndex_eq_iff]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩⟩

/-- `D.sinkElimIndex = 0` iff either every vertex is a sink or no vertex is a sink. -/
theorem sinkElimIndex_eq_zero_iff_forall_isSink_or_not [Finite V] (D : Digraph V) :
    D.sinkElimIndex = 0 ↔ (∀ v : V, D.IsSink v) ∨ (∀ v : V, ¬ D.IsSink v) := by
  rw [sinkElimIndex_eq_zero_iff, sinkStageVerts_zero, Set.eq_univ_iff_forall,
    Set.eq_empty_iff_forall_notMem]
  simp only [mem_sinkLayer_zero_iff]

/-- Characterization of `0 < D.sinkElimIndex`. -/
theorem pos_sinkElimIndex_iff [Finite V] (D : Digraph V) :
    0 < D.sinkElimIndex ↔ D.sinkLayer 0 ≠ D.sinkStageVerts 0 ∧ D.sinkLayer 0 ≠ ∅ := by
  rw [Nat.pos_iff_ne_zero, ne_eq, sinkElimIndex_eq_zero_iff, not_or]

/-- Digraph isomorphisms preserve the sink elimination index. -/
theorem Iso.sinkElimIndex_eq [Finite V] [Finite W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.sinkElimIndex = D.sinkElimIndex := by
  rw [sinkElimIndex_eq_iff]
  have himg_eq : ∀ j, (E.sinkLayer j = E.sinkStageVerts j ↔ D.sinkLayer j = D.sinkStageVerts j) :=
    fun j ↦ by
      rw [φ.sinkLayer_eq, φ.sinkStageVerts_eq]
      exact φ.injective.image_injective.eq_iff
  have himg_empty : ∀ j, (E.sinkLayer j = ∅ ↔ D.sinkLayer j = ∅) := fun j ↦ by
    rw [φ.sinkLayer_eq, Set.image_eq_empty]
  exact ⟨D.sinkElimIndex_spec.elim (fun h ↦ .inl ((himg_eq _).mpr h))
    (fun h ↦ .inr ((himg_empty _).mpr h)), fun j hj ↦
      ⟨(himg_eq j).not.mpr (sinkLayer_ne_sinkStageVerts_of_lt_sinkElimIndex hj),
        (himg_empty j).not.mpr (sinkLayer_ne_empty_of_lt_sinkElimIndex hj)⟩⟩

/-- On any non-acyclic digraph, every sink set `D.sinkLayer i` differs from `D.sinkStageVerts i`. -/
theorem sinkLayer_ne_sinkStageVerts_of_not_isAcyclic {D : Digraph V} (h : ¬ D.IsAcyclic) (i : ℕ) :
    D.sinkLayer i ≠ D.sinkStageVerts i := by
  rw [isAcyclic_iff_not_exists_isCycle] at h
  push Not at h
  obtain ⟨v, c, hc⟩ := h
  have hv_stage := mem_sinkStageVerts_of_mem_isCycle hc i
    (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v v c)
  have hv_not := not_mem_sinkLayer_of_isCycle hc i
    (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v v c)
  exact fun heq ↦ hv_not (heq ▸ hv_stage)

/-- In a non-acyclic finite digraph, no vertex of `D.sinkStageVerts D.sinkElimIndex` is a sink
of `D.induce (D.sinkStageVerts D.sinkElimIndex)`. -/
theorem not_isSink_induce_sinkStageVerts_of_not_isAcyclic [Finite V] {D : Digraph V}
    (h : ¬ D.IsAcyclic) (v : D.sinkStageVerts D.sinkElimIndex) :
    ¬ (D.induce (D.sinkStageVerts D.sinkElimIndex)).IsSink v := by
  have hempty : D.sinkLayer D.sinkElimIndex = ∅ :=
    D.sinkElimIndex_spec.resolve_left
      (sinkLayer_ne_sinkStageVerts_of_not_isAcyclic h D.sinkElimIndex)
  intro hsink
  have hv : v.val ∈ D.sinkLayer D.sinkElimIndex :=
      mem_sinkLayer_iff_isSink_induce.mpr ⟨v.property, hsink⟩
  rw [hempty] at hv
  exact hv

/-- Whenever `D.sinkLayer D.sinkElimIndex = ∅`, every vertex in `D.sinkStageVerts D.sinkElimIndex`
has an out-neighbor in `D.sinkStageVerts D.sinkElimIndex`. -/
theorem exists_adj_sinkStageVerts_of_sinkLayer_sinkElimIndex_eq_empty [Finite V] {D : Digraph V}
    (h : D.sinkLayer D.sinkElimIndex = ∅) {u : V} (hu : u ∈ D.sinkStageVerts D.sinkElimIndex) :
    ∃ v ∈ D.sinkStageVerts D.sinkElimIndex, D.Adj u v := by
  have hnot : u ∉ D.sinkLayer D.sinkElimIndex := by
    rw [h]
    exact Set.notMem_empty u
  rw [mem_sinkLayer_iff] at hnot
  push Not at hnot
  exact hnot hu

end SinkElimIndex

/-! ### 4. Sink-sequence characterization of directed acyclicity -/

section AcyclicityCharacterization

variable {V : Type*}

private theorem isAcyclic_induce_of_subset_iUnion_sinkLayer {D : Digraph V} {S : Set V}
    (hS : ∀ v ∈ S, ∃ i : ℕ, v ∈ D.sinkLayer i) : (D.induce S).IsAcyclic := by
  rw [isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  let ι : (D.induce S).Hom D := ⟨Subtype.val, fun h ↦ induce_adj.mp h⟩
  have hc' : (ι.mapArrowWalk c).IsCycle := by
    rw [TauCeti.ArrowWalk.isCycle_def] at hc ⊢
    refine ⟨by rw [ι.length_mapArrowWalk]; exact hc.1, ?_⟩
    rw [ι.vertices_mapArrowWalk, ← List.map_tail]
    exact hc.2.map Subtype.val_injective
  obtain ⟨i, hi⟩ := hS v.val v.property
  exact not_mem_sinkLayer_of_isCycle hc' i
    (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v.val v.val (ι.mapArrowWalk c)) hi

/-- The subdigraph induced on `⋃ i : ℕ, D.sinkLayer i` is always acyclic. -/
theorem isAcyclic_induce_iUnion_sinkLayer (D : Digraph V) :
    (D.induce (⋃ i : ℕ, D.sinkLayer i)).IsAcyclic :=
  isAcyclic_induce_of_subset_iUnion_sinkLayer fun _ hv ↦ Set.mem_iUnion.mp hv

/-- If every vertex of `D` belongs to `D.sinkLayer i` for some `i : ℕ`, then `D` is acyclic. -/
theorem isAcyclic_of_forall_exists_mem_sinkLayer {D : Digraph V}
    (h : ∀ v : V, ∃ i : ℕ, v ∈ D.sinkLayer i) : D.IsAcyclic := by
  rw [isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  obtain ⟨i, hi⟩ := h v
  exact not_mem_sinkLayer_of_isCycle hc i (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v v c) hi

/-- If `D.sinkLayer i = D.sinkStageVerts i` for some stage `i : ℕ`, then `D` is acyclic. -/
theorem isAcyclic_of_sinkLayer_eq_sinkStageVerts {D : Digraph V}
    (h : ∃ i : ℕ, D.sinkLayer i = D.sinkStageVerts i) : D.IsAcyclic := by
  obtain ⟨i, hi⟩ := h
  refine isAcyclic_of_forall_exists_mem_sinkLayer fun v ↦ ?_
  rcases (biUnion_sinkLayer_union_sinkStageVerts D i).symm ▸ Set.mem_univ v with hv | hv
  · obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hv
    exact ⟨j, hj⟩
  · exact ⟨i, hi ▸ hv⟩

/-- If every vertex in `D.sinkStageVerts i` lies in `D.sinkLayer j` for some `j ≤ k`, then
`D.sinkStageDigraph i` is acyclic. -/
theorem isAcyclic_sinkStageVerts_of_mem_sinkLayer_le {D : Digraph V} {i k : ℕ}
    (h : ∀ v ∈ D.sinkStageVerts i, ∃ j ≤ k, v ∈ D.sinkLayer j) :
    (D.sinkStageDigraph i).IsAcyclic :=
  isAcyclic_induce_of_subset_iUnion_sinkLayer fun v hv ↦ let ⟨j, _, hj⟩ := h v hv; ⟨j, hj⟩

/-- **Eoh–Kim–Yoon (2020) sink-sequence characterization of acyclicity**: on a finite nonempty
vertex type, `D.IsAcyclic`, `D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex ∧
(D.sinkLayer D.sinkElimIndex).Nonempty`, and `⋃ i ≤ D.sinkElimIndex, D.sinkLayer i = Set.univ`
are equivalent. -/
theorem isAcyclic_tfae_sinkSequence [Finite V] [Nonempty V] (D : Digraph V) :
    List.TFAE
      [D.IsAcyclic,
        D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex ∧
          (D.sinkLayer D.sinkElimIndex).Nonempty,
        (⋃ i ≤ D.sinkElimIndex, D.sinkLayer i) = Set.univ] := by
  tfae_have 1 → 2 := fun h ↦ by
    have : Nonempty (D.sinkStageVerts D.sinkElimIndex) :=
      (sinkStageVerts_nonempty_of_le_sinkElimIndex le_rfl).to_subtype
    obtain ⟨v, hv⟩ := (h.induce (D.sinkStageVerts D.sinkElimIndex)).exists_isSink
    have hv_mem : v.val ∈ D.sinkLayer D.sinkElimIndex :=
        mem_sinkLayer_iff_isSink_induce.mpr ⟨v.property, hv⟩
    have hne : D.sinkLayer D.sinkElimIndex ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨v.val, hv_mem⟩
    exact ⟨D.sinkElimIndex_spec.resolve_right hne, ⟨v.val, hv_mem⟩⟩
  tfae_have 2 → 3 := fun ⟨heq, _⟩ ↦ by
    ext v
    simp only [Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop]
    rcases (biUnion_sinkLayer_union_sinkStageVerts D D.sinkElimIndex).symm ▸ Set.mem_univ v with
      hv | hv
    · obtain ⟨j, hj, hjm⟩ := Set.mem_iUnion₂.mp hv
      exact ⟨j, hj.le, hjm⟩
    · exact ⟨D.sinkElimIndex, le_rfl, heq ▸ hv⟩
  tfae_have 3 → 1 := fun huniv ↦ isAcyclic_of_forall_exists_mem_sinkLayer fun v ↦
    let ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp (huniv.symm ▸ Set.mem_univ v); ⟨i, hi⟩
  tfae_finish

/-- On a finite nonempty vertex type, `D` is acyclic iff
`D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex` and
`(D.sinkLayer D.sinkElimIndex).Nonempty`. -/
theorem isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts [Finite V] [Nonempty V]
    {D : Digraph V} :
    D.IsAcyclic ↔
      D.sinkLayer D.sinkElimIndex = D.sinkStageVerts D.sinkElimIndex ∧
        (D.sinkLayer D.sinkElimIndex).Nonempty :=
  (isAcyclic_tfae_sinkSequence D).out 1 2

/-- On a finite vertex type, `D` is acyclic iff
`(⋃ i ≤ D.sinkElimIndex, D.sinkLayer i) = Set.univ`. -/
theorem isAcyclic_iff_biUnion_sinkLayer_eq_univ [Finite V] {D : Digraph V} :
    D.IsAcyclic ↔ (⋃ i ≤ D.sinkElimIndex, D.sinkLayer i) = Set.univ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact iff_of_true (isAcyclic_of_isEmpty D) (Set.eq_univ_of_forall isEmptyElim)
  · exact (isAcyclic_tfae_sinkSequence D).out 1 3

/-- On a finite nonempty vertex type, `D.sinkLayer D.sinkElimIndex = ∅` iff `¬ D.IsAcyclic`. -/
theorem sinkLayer_sinkElimIndex_eq_empty_iff_not_isAcyclic [Finite V] [Nonempty V] {D : Digraph V} :
    D.sinkLayer D.sinkElimIndex = ∅ ↔ ¬ D.IsAcyclic := by
  constructor
  · intro hempty hacyc
    obtain ⟨-, ⟨v, hv⟩⟩ := isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp hacyc
    rw [hempty] at hv
    exact hv
  · intro hnot
    exact D.sinkElimIndex_spec.resolve_left
      (sinkLayer_ne_sinkStageVerts_of_not_isAcyclic hnot D.sinkElimIndex)

/-- In a finite acyclic digraph, every vertex lies in `D.sinkLayer i` for some
`i ≤ D.sinkElimIndex`. -/
theorem IsAcyclic.exists_le_sinkElimIndex_mem_sinkLayer [Finite V] {D : Digraph V}
    (h : D.IsAcyclic) (v : V) : ∃ i ≤ D.sinkElimIndex, v ∈ D.sinkLayer i := by
  have hv : v ∈ ⋃ i ≤ D.sinkElimIndex, D.sinkLayer i :=
    isAcyclic_iff_biUnion_sinkLayer_eq_univ.mp h ▸ Set.mem_univ v
  simpa only [Set.mem_iUnion, exists_prop] using hv

/-- In a finite acyclic digraph, every directed walk has length at most `D.sinkElimIndex`. -/
theorem IsAcyclic.arrowWalk_length_le_sinkElimIndex [Finite V] {D : Digraph V}
    (h : D.IsAcyclic) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    p.length ≤ D.sinkElimIndex := by
  obtain ⟨i, hi, hu⟩ := h.exists_le_sinkElimIndex_mem_sinkLayer u
  exact (arrowWalk_length_le_of_mem_sinkLayer hu p).trans hi

/-- In a finite nonempty acyclic digraph, some directed walk achieves length
`D.sinkElimIndex`. -/
theorem IsAcyclic.exists_arrowWalk_length_eq_sinkElimIndex [Finite V] [Nonempty V]
    {D : Digraph V} (h : D.IsAcyclic) :
    ∃ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length = D.sinkElimIndex := by
  obtain ⟨-, ⟨u, hu⟩⟩ := isAcyclic_iff_sinkLayer_sinkElimIndex_eq_sinkStageVerts.mp h
  obtain ⟨v, -, p, hp⟩ := exists_arrowWalk_sinkLayer_sub_of_mem_sinkLayer hu le_rfl
  exact ⟨u, v, p, hp⟩

end AcyclicityCharacterization

/-! ### 5. Finite non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness on `Fin 3`: the directed path `0 → 1 → 2` is acyclic with
`ζ = 2 = Fintype.card (Fin 3) - 1`, `W_0 = {2}`, `W_1 = {1}`, and `W_2 = {0} = V_2`. -/
theorem exists_fin_three_path_sinkSequence :
    ∃ D : Digraph (Fin 3), D.IsAcyclic ∧ D.sinkElimIndex = 2 ∧
      D.sinkLayer 0 = {2} ∧ D.sinkLayer 1 = {1} ∧ D.sinkLayer 2 = {0} ∧
      D.sinkLayer 2 = D.sinkStageVerts 2 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u.val + 1 = v.val⟩
  have hacyc : D.IsAcyclic :=
    isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ Fin.lt_def.mpr (by omega)⟩
  have hV0 : D.sinkStageVerts 0 = Set.univ := rfl
  have hW0 : D.sinkLayer 0 = {2} := by
    ext x
    fin_cases x <;>
      simp only [mem_sinkLayer_zero_iff, isSink_iff, Set.mem_singleton_iff, D] <;> decide
  have hV1 : D.sinkStageVerts 1 = {0, 1} := by
    rw [sinkStageVerts_succ, hV0, hW0]
    ext x
    fin_cases x <;> simp
  have hW1 : D.sinkLayer 1 = {1} := by
    ext x
    fin_cases x <;>
      simp only [mem_sinkLayer_iff, hV1, Set.mem_insert_iff, Set.mem_singleton_iff, D] <;> decide
  have hV2 : D.sinkStageVerts 2 = {0} := by
    rw [sinkStageVerts_succ, hV1, hW1]
    ext x
    fin_cases x <;> simp
  have hW2 : D.sinkLayer 2 = {0} := by
    ext x
    fin_cases x <;> simp only [mem_sinkLayer_iff, hV2, Set.mem_singleton_iff, D] <;> decide
  have hzeta : D.sinkElimIndex = 2 := by
    refine sinkElimIndex_eq_iff.mpr ⟨.inl (hW2.trans hV2.symm), fun j hj ↦ ?_⟩
    interval_cases j
    · rw [hW0, hV0]
      exact ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0,
        (Set.singleton_nonempty 2).ne_empty⟩
    · rw [hW1, hV1]
      exact ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0,
        (Set.singleton_nonempty 1).ne_empty⟩
  exact ⟨D, hacyc, hzeta, hW0, hW1, hW2, hW2.trans hV2.symm⟩

/-- Non-vacuity witness on `Fin 3`: the directed 3-cycle `0 → 1 → 2 → 0` is non-acyclic with
`ζ = 0` and `W_0 = ∅`. -/
theorem exists_fin_three_cycle_sinkSequence :
    ∃ D : Digraph (Fin 3), ¬ D.IsAcyclic ∧ D.sinkElimIndex = 0 ∧ D.sinkLayer 0 = ∅ := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ v = u + 1⟩
  have hnot : ¬ D.IsAcyclic := fun h ↦ by
    have h01 : D.Adj 0 1 := rfl
    have h12 : D.Adj 1 2 := rfl
    have h20 : D.Adj 2 0 := rfl
    exact h 0 (((TransGen.single h01).tail h12).tail h20)
  have hW0 : D.sinkLayer 0 = ∅ := by
    ext x
    simp only [mem_sinkLayer_zero_iff, isSink_iff, Set.mem_empty_iff_false, iff_false,
      not_forall, not_not]
    exact ⟨x + 1, rfl⟩
  exact ⟨D, hnot, (sinkElimIndex_eq_zero_iff D).mpr (.inr hW0), hW0⟩

/-- Sharpness witness on `Fin 4`: the 3-cycle `0 → 1 → 2 → 0` plus arc `0 → 3` is oriented,
non-acyclic, and satisfies `ζ = 1`, `W_0 = {3}`, `V_1 = {0, 1, 2}`, and `W_1 = ∅`. -/
theorem exists_fin_four_cycle_with_sink_sinkSequence :
    ∃ D : Digraph (Fin 4), D.IsOriented ∧ ¬ D.IsAcyclic ∧ D.sinkElimIndex = 1 ∧
      D.sinkLayer 0 = {3} ∧ D.sinkStageVerts 1 = {0, 1, 2} ∧ D.sinkLayer 1 = ∅ := by
  let D : Digraph (Fin 4) :=
    ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 3)⟩
  have horient : D.IsOriented := by
    rw [isOriented_iff]
    intro u v
    fin_cases u <;> fin_cases v <;> simp [D]
  have hnot : ¬ D.IsAcyclic := fun h ↦ by
    have h01 : D.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    have h12 : D.Adj 1 2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have h20 : D.Adj 2 0 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    exact h 0 (((TransGen.single h01).tail h12).tail h20)
  have hV0 : D.sinkStageVerts 0 = Set.univ := rfl
  have hW0 : D.sinkLayer 0 = {3} := by
    ext x
    fin_cases x <;>
      simp only [mem_sinkLayer_zero_iff, isSink_iff, Set.mem_singleton_iff, D] <;> decide
  have hV1 : D.sinkStageVerts 1 = {0, 1, 2} := by
    rw [sinkStageVerts_succ, hV0, hW0]
    ext x
    fin_cases x <;> simp
  have hW1 : D.sinkLayer 1 = ∅ := by
    ext x
    fin_cases x <;> simp only [mem_sinkLayer_iff, hV1, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, D] <;> decide
  have hzeta : D.sinkElimIndex = 1 := by
    refine sinkElimIndex_eq_iff.mpr ⟨.inr hW1, fun j hj ↦ ?_⟩
    interval_cases j
    rw [hW0, hV0]
    exact ⟨fun h ↦ by have h0 := Set.ext_iff.mp h 0; simp at h0,
      (Set.singleton_nonempty 3).ne_empty⟩
  exact ⟨D, horient, hnot, hzeta, hW0, hV1, hW1⟩

end Witnesses

end Digraph
