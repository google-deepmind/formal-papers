/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Tracks, branches and subdivisions

This file sets up the language for the graph `H` whose line graph appears inside a Berge graph. A
track is a path of `H` as a subgraph, not necessarily induced, so `H` may have more edges among the
vertices of a track. A track is represented by the list of its vertices in order. A branch-vertex
has degree at least three, and a branch is a maximal track whose internal vertices are not
branch-vertices. A subdivision of `J` replaces each edge of `J` by a track between the same ends,
with the tracks disjoint except at their ends. The file also defines `k`-connectivity, cyclic
3-connectivity, the biparity of two vertices, and when two edges meet.

## Main definitions

* `IsTrackList`: a list of vertices that forms a track
* `trackLength`: the number of edges of a track
* `trackEdges`: the edges of a track
* `trackInterior`: the internal vertices of a track
* `IsTrackFrom`: a track with given ends
* `branchVertices`: vertices of degree at least three
* `IsBranch`: branches
* `incidentEdges`: the edges at a vertex
* `IsSubdivisionWith`: `H` is a subdivision of `J` with given branch map and tracks
* `IsSubdivision`: subdivisions
* `IsBranchExtension`: a graph with one new track added between two old vertices
* `IsBipartiteSubdivision`: bipartite subdivisions
* `IsKConnected`: `k`-connected graphs, and `isKConnected_iff_of_finite` for finite graphs
* `CyclicallyThreeConnected`: subdivisions of 3-connected graphs
* `SameBiparity`: vertices joined only by even tracks
* `DifferentBiparity`: vertices joined only by odd tracks
* `DisjointEdges`: edges with no common end
* `MeetEdges`: edges with a common end

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The list `q` is a track of `H`: it is nonempty, has no repeated vertex, and consecutive entries
are adjacent in `H`. Other pairs of entries may also be adjacent, since a track need not be induced.
-/
@[expose] def IsTrackList {W : Type*} (H : SimpleGraph W) (q : List W) : Prop :=
  q ≠ [] ∧ q.Nodup ∧ ∀ i : ℕ, (h : i + 1 < q.length) → H.Adj q[i] q[i + 1]

/-- The length of a track, which is its number of edges: one less than its number of vertices. -/
@[expose] def trackLength {W : Type*} (q : List W) : ℕ := q.length - 1

/-- The edges of the track `q`: the pairs of consecutive entries. An edge of `H` that joins two
entries that are not consecutive is not an edge of the track. -/
@[expose] def trackEdges {W : Type*} (q : List W) : Set (Sym2 W) :=
  {e : Sym2 W | ∃ i : ℕ, ∃ _h : i + 1 < q.length, e = s(q[i], q[i + 1])}

/-- The internal vertices of a track: the list with its first and last entries removed. -/
@[expose] def trackInterior {W : Type*} (q : List W) : List W := q.tail.dropLast

/-- The list `q` is a track of `H` whose first vertex is `u` and whose last vertex is `v`. A track
with one vertex has both ends equal to it. -/
@[expose] def IsTrackFrom {W : Type*} (H : SimpleGraph W) (q : List W) (u v : W) : Prop :=
  IsTrackList H q ∧ q.head? = some u ∧ q.getLast? = some v

/-! ### The parts of the definitions of tracks -/

section Parts

variable {W : Type*} {H : SimpleGraph W} {q : List W} {u v : W}

/-- A track is a nonempty list. -/
theorem IsTrackList.ne_nil (h : IsTrackList H q) : q ≠ [] := h.1

/-- A track has no repeated vertex. -/
theorem IsTrackList.nodup (h : IsTrackList H q) : q.Nodup := h.2.1

/-- Consecutive entries of a track are adjacent. -/
theorem IsTrackList.adj (h : IsTrackList H q) (i : ℕ) (hi : i + 1 < q.length) :
    H.Adj q[i] q[i + 1] :=
  h.2.2 i hi

/-- A track from `u` to `v` is a track. -/
theorem IsTrackFrom.isTrackList (h : IsTrackFrom H q u v) : IsTrackList H q := h.1

/-- A track from `u` to `v` starts at `u`. -/
theorem IsTrackFrom.head?_eq (h : IsTrackFrom H q u v) : q.head? = some u := h.2.1

/-- A track from `u` to `v` ends at `v`. -/
theorem IsTrackFrom.getLast?_eq (h : IsTrackFrom H q u v) : q.getLast? = some v := h.2.2

/-- A track from `u` to `v` is a nonempty list. -/
theorem IsTrackFrom.ne_nil (h : IsTrackFrom H q u v) : q ≠ [] := h.1.1

/-- A track from `u` to `v` has no repeated vertex. -/
theorem IsTrackFrom.nodup (h : IsTrackFrom H q u v) : q.Nodup := h.1.nodup

/-- Consecutive entries of a track from `u` to `v` are adjacent. -/
theorem IsTrackFrom.adj (h : IsTrackFrom H q u v) (i : ℕ) (hi : i + 1 < q.length) :
    H.Adj q[i] q[i + 1] :=
  h.1.adj i hi

end Parts

/-- A branch-vertex of a graph `H` is a vertex of degree at least `3`.

The degree of `v` is written here as `(H.neighborSet v).encard`, the number of neighbours of
`v` as an extended natural number. A vertex with infinitely many neighbours therefore counts as
a branch-vertex. For a finite graph this is the usual degree, see `mem_branchVertices_iff`.
Writing it this way keeps the definition free of a `DecidableRel H.Adj` instance argument,
which `SimpleGraph.degree` requires and which would otherwise have to be carried by every
definition below. -/
@[expose] def branchVertices {W : Type*} (H : SimpleGraph W) : Set W :=
  {v : W | 3 ≤ (H.neighborSet v).encard}

/-- If `v` has finitely many neighbours, then `v` is a branch-vertex if and only if it has at
least three neighbours, counted with `Set.ncard`. -/
theorem mem_branchVertices_iff_of_finite {W : Type*} {H : SimpleGraph W} {v : W}
    (hv : (H.neighborSet v).Finite) : v ∈ branchVertices H ↔ 3 ≤ (H.neighborSet v).ncard := by
  rw [branchVertices, Set.mem_ofPred_eq, ← hv.cast_ncard_eq]
  exact Nat.ofNat_le_cast

/-- On a finite vertex type, `v` is a branch-vertex if and only if it has at least three
neighbours, counted with `Set.ncard`. -/
theorem mem_branchVertices_iff {W : Type*} [Finite W] {H : SimpleGraph W} {v : W} :
    v ∈ branchVertices H ↔ 3 ≤ (H.neighborSet v).ncard :=
  mem_branchVertices_iff_of_finite (Set.toFinite _)

/-- The list `q` is a branch of `H`: a track with no branch-vertex in its interior that is maximal
with this property. Maximality compares subgraphs, so any such track that contains all edges and
vertices of `q` has the same edges as `q`. -/
@[expose] def IsBranch {W : Type*} (H : SimpleGraph W) (q : List W) : Prop :=
  IsTrackList H q ∧
    (∀ v ∈ trackInterior q, v ∉ branchVertices H) ∧
    (∀ q' : List W, IsTrackList H q' →
      (∀ v ∈ trackInterior q', v ∉ branchVertices H) →
      trackEdges q ⊆ trackEdges q' → (∀ v ∈ q, v ∈ q') →
      trackEdges q' = trackEdges q)

/-- The set of edges of `H` incident with the vertex `v`. -/
@[expose] def incidentEdges {W : Type*} (H : SimpleGraph W) (v : W) : Set (Sym2 W) :=
  {e ∈ H.edgeSet | v ∈ e}

/-- The graph `H` is a subdivision of `J` with branch map `ι` and tracks `T`. The map `ι` from
the vertices of `J` to those of `H` is injective and, for each edge `uv` of `J`, `T u v` is a track
of length at least one from `ι u` to `ι v`, with `T v u` the reverse of `T u v`. The internal
vertices of a track avoid the image of `ι` and the other tracks. Every vertex of `H` is some `ι u`
or an internal vertex of some track, and the edges of `H` are exactly the edges of the tracks. -/
structure IsSubdivisionWith {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W)
    (T : U → U → List W) : Prop where
  /-- Distinct vertices of `J` go to distinct branch-vertices. -/
  inj : Function.Injective ι
  /-- Each edge `uv` of `J` becomes a track from `ι u` to `ι v`. -/
  track : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v)
  /-- Each track has at least one edge. -/
  len : ∀ u v : U, J.Adj u v → 1 ≤ trackLength (T u v)
  /-- The track for `vu` is the reverse of the track for `uv`. -/
  rev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse
  /-- An internal vertex of one track lies on no track of another edge. -/
  disj : ∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ w ∈ trackInterior (T u v), w ∉ T u' v'
  /-- The internal vertices of the tracks are not branch-vertices. -/
  new : ∀ u v : U, J.Adj u v → ∀ w ∈ trackInterior (T u v), w ∉ Set.range ι
  /-- Every vertex of `H` is a branch-vertex or an internal vertex of a track. -/
  cover : ∀ w : W, (∃ u : U, w = ι u) ∨ ∃ u v : U, J.Adj u v ∧ w ∈ trackInterior (T u v)
  /-- The edges of `H` are exactly the edges of the tracks. -/
  edges : H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v)

/-- The graph `H` is a subdivision of `J`: it is a subdivision of `J` with some branch map and some
tracks, see `IsSubdivisionWith`. -/
@[expose] def IsSubdivision {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  ∃ (ι : U → W) (T : U → U → List W), IsSubdivisionWith J H ι T

/-- The graph `D` is obtained from `H` by adding one new track `q` between the old vertices `c₁` and
`c₂`. The map `ρ` embeds `H` into `D`, the internal vertices of `q` are the only new vertices, and
every edge of `D` is an old edge or an edge of `q`. -/
structure IsBranchExtension {W Z : Type*} (H : SimpleGraph W) (c₁ c₂ : W)
    (D : SimpleGraph Z) (ρ : W → Z) (q : List Z) : Prop where
  /-- The old vertices stay distinct. -/
  inj : Function.Injective ρ
  /-- Old edges stay edges. -/
  map_adj : ∀ x y, H.Adj x y → D.Adj (ρ x) (ρ y)
  /-- The new track joins the images of `c₁` and `c₂`. -/
  track : IsTrackFrom D q (ρ c₁) (ρ c₂)
  /-- The new track has at least one edge. -/
  length : 2 ≤ q.length
  /-- The internal vertices of the new track are new. -/
  notMem_range : ∀ x ∈ trackInterior q, x ∉ Set.range ρ
  /-- Every vertex of `D` is old or internal to the new track. -/
  cover : ∀ x, x ∈ Set.range ρ ∨ x ∈ trackInterior q
  /-- The edges of `D` are the old edges and the edges of the new track. -/
  edges : D.edgeSet = Sym2.map ρ '' H.edgeSet ∪ trackEdges q

/-- The graph `H` is a bipartite subdivision of `J`: a subdivision of `J` that is bipartite. -/
@[expose] def IsBipartiteSubdivision {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  IsSubdivision J H ∧ H.IsBipartite

/-- The graph `H` is `k`-connected: it has more than `k` vertices, and deleting any set of fewer
than `k` vertices leaves a connected graph. The counts use `ENat.card` and `Set.encard`, so an
infinite graph is counted correctly. -/
@[expose] def IsKConnected {W : Type*} (H : SimpleGraph W) (k : ℕ) : Prop :=
  k < ENat.card W ∧ ∀ S : Set W, S.encard < k → (H.induce Sᶜ).Connected

/-- On a finite vertex type, `k`-connectivity can be stated with `Nat.card` and `Set.ncard`. -/
theorem isKConnected_iff_of_finite {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ} :
    IsKConnected H k ↔ k < Nat.card W ∧ ∀ S : Set W, S.ncard < k → (H.induce Sᶜ).Connected := by
  refine and_congr ?_ (forall_congr' fun S => ?_)
  · rw [ENat.card_eq_coe_natCard, Nat.cast_lt]
  · rw [← (Set.toFinite S).cast_ncard_eq, Nat.cast_lt]

/-- A `k`-connected finite graph has more than `k` vertices. -/
theorem IsKConnected.lt_card {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (h : IsKConnected H k) : k < Nat.card W :=
  (isKConnected_iff_of_finite.mp h).1

/-- Deleting fewer than `k` vertices from a `k`-connected finite graph leaves a connected graph. -/
theorem IsKConnected.connected_induce_compl {W : Type*} [Finite W] {H : SimpleGraph W} {k : ℕ}
    (h : IsKConnected H k) (S : Set W) (hS : S.ncard < k) : (H.induce Sᶜ).Connected :=
  (isKConnected_iff_of_finite.mp h).2 S hS

/-- The graph `H` is cyclically 3-connected: it is a subdivision of some 3-connected finite graph.
-/
@[expose] def CyclicallyThreeConnected {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ (n : ℕ) (J : SimpleGraph (Fin n)), IsKConnected J 3 ∧ IsSubdivision J H

/-- The vertices `u` and `v` have the same biparity in `H`: every track of `H` from `u` to `v` has
even length. -/
@[expose] def SameBiparity {W : Type*} (H : SimpleGraph W) (u v : W) : Prop :=
  ∀ q : List W, IsTrackFrom H q u v → Even (trackLength q)

/-- The vertices `u` and `v` have different biparity in `H`: every track of `H` from `u` to `v` has
odd length. -/
@[expose] def DifferentBiparity {W : Type*} (H : SimpleGraph W) (u v : W) : Prop :=
  ∀ q : List W, IsTrackFrom H q u v → Odd (trackLength q)

/-- The edges `e` and `f` are disjoint: they have no end in common. -/
@[expose] def DisjointEdges {W : Type*} (e f : Sym2 W) : Prop :=
  ∀ w : W, ¬(w ∈ e ∧ w ∈ f)

/-- The edges `e` and `f` meet: they have an end in common. -/
@[expose] def MeetEdges {W : Type*} (e f : Sym2 W) : Prop :=
  ¬ DisjointEdges e f

/-! ### Examples -/

/-- The list `0, 1, 2` is a track of the complete graph on three vertices. It is not induced,
since `0` and `2` are also adjacent. -/
example : IsTrackFrom (⊤ : SimpleGraph (Fin 3)) [0, 1, 2] 0 2 := by
  refine ⟨⟨by simp, by decide, fun i h => ?_⟩, rfl, rfl⟩
  have hi : i < 2 := by simp only [List.length_cons, List.length_nil] at h; omega
  interval_cases i <;> decide +revert

/-- Two tracks with different biparity: in the complete graph on two vertices, the only track from
`0` to `1` is `0, 1`, which has odd length, and the only track from `0` to `0` is `0`. -/
example : DifferentBiparity (⊤ : SimpleGraph (Fin 2)) 0 1 ∧
    SameBiparity (⊤ : SimpleGraph (Fin 2)) 0 0 := by
  have hlen : ∀ q : List (Fin 2), q.Nodup → q.length ≤ 2 := fun q hq => by
    simpa using hq.length_le_card
  refine ⟨fun q ⟨⟨_, hnd, _⟩, hh, hl⟩ => ?_, fun q ⟨⟨_, hnd, _⟩, hh, hl⟩ => ?_⟩
  · have := hlen q hnd
    match q, hh, hl, hnd with
    | [a], hh, hl, _ => simp_all
    | [a, b], _, _, _ => exact ⟨0, rfl⟩
  · have := hlen q hnd
    match q, hh, hl, hnd with
    | [a], _, _, _ => exact ⟨0, rfl⟩
    | [a, b], hh, hl, hnd => simp_all

/-- Every graph is a subdivision of itself: each edge `uv` is the track `u, v`. -/
private theorem isSubdivision_self {U : Type*} (J : SimpleGraph U) : IsSubdivision J J := by
  refine ⟨id, fun u v => [u, v], Function.injective_id, fun u v h => ⟨⟨by simp, ?_, ?_⟩, rfl, rfl⟩,
    fun u v _ => by simp [trackLength], fun u v _ => rfl, fun u v u' v' _ _ _ w hw => by
      simp [trackInterior] at hw,
    fun u v _ w hw => by simp [trackInterior] at hw, fun w => Or.inl ⟨w, rfl⟩, ?_⟩
  · simpa using h.ne
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    obtain rfl : i = 0 := by omega
    exact h
  · ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_iUnion, trackEdges, Set.mem_ofPred_eq,
        List.length_cons, List.length_nil]
      constructor
      · exact fun h => ⟨a, b, h, 0, by omega, rfl⟩
      · rintro ⟨u, v, huv, i, hi, he⟩
        obtain rfl : i = 0 := by omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huv
        · exact huv.symm

/-- The complete graph on four vertices is `3`-connected: deleting at most two vertices leaves a
complete graph on at least two vertices. -/
theorem k4_three_connected : IsKConnected (⊤ : SimpleGraph (Fin 4)) 3 := by
  refine isKConnected_iff_of_finite.mpr ⟨by simp, fun S hS => ?_⟩
  have hne : (Sᶜ : Set (Fin 4)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    subst h
    simp at hS
  rw [SimpleGraph.induce_top]
  have : Nonempty (Sᶜ : Set (Fin 4)) := hne.to_subtype
  exact SimpleGraph.connected_top

/-- The complete graph on four vertices is cyclically `3`-connected. -/
example : CyclicallyThreeConnected (⊤ : SimpleGraph (Fin 4)) :=
  ⟨4, ⊤, k4_three_connected, isSubdivision_self ⊤⟩

/-- The complete graph on two vertices is a bipartite subdivision of itself. -/
example : IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) :=
  ⟨isSubdivision_self ⊤, by simpa using SimpleGraph.colorable_of_fintype (⊤ : SimpleGraph (Fin 2))⟩

/-- In the complete graph on two vertices, the edge `0, 1` is a branch: it has no interior, and
every track contains only this edge. -/
example : IsBranch (⊤ : SimpleGraph (Fin 2)) [0, 1] := by
  refine ⟨⟨by simp, by decide, fun i h => ?_⟩, by simp [trackInterior], fun q' hq' _ hsub _ => ?_⟩
  · obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at h; omega
    decide +revert
  · refine Set.Subset.antisymm (fun e ⟨i, hi, he⟩ => ⟨0, by simp, ?_⟩) hsub
    have hadj := hq'.2.2 i hi
    subst he
    generalize q'[i] = a at hadj ⊢
    generalize q'[i + 1] = b at hadj ⊢
    fin_cases a <;> fin_cases b <;> first | exact absurd hadj (by decide) | decide

/-- The edges `01` and `23` are disjoint, and the edges `01` and `12` meet. -/
example : DisjointEdges (s(0, 1) : Sym2 (Fin 4)) s(2, 3) ∧
    MeetEdges (s(0, 1) : Sym2 (Fin 4)) s(1, 2) := by
  simp only [MeetEdges, DisjointEdges]
  decide

end PaperLib.PerfectGraph
