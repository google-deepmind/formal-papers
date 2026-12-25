/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.Tactic.TypeStar

/-!
# Tracks, branches and subdivisions

This file sets up the language for the graph `H` whose line graph appears inside a Berge graph. A
track is a path of `H` as a subgraph, not necessarily induced, so `H` may have more edges among the
vertices of a track. A track is represented by the list of its vertices in order. Its length and its
internal vertices are `pathLength` and `interior` from `Basic/Defs.lean`. A branch-vertex
has degree at least three, and a branch is a maximal track whose internal vertices are not
branch-vertices. A subdivision of `J` replaces each edge of `J` by a track between the same ends,
with the tracks disjoint except at their ends. The file also defines cyclic 3-connectivity,
the biparity of two vertices, and when two edges meet. Graph connectivity is
`SimpleGraph.IsVertexConnected`.

## Main definitions

* `IsTrackList`: a list of vertices that forms a track
* `trackEdges`: the edges of a track
* `IsTrackFrom`: a track with given ends
* `branchVertices`: vertices of degree at least three
* `IsBranch`: branches
* `SubdivWitness`: a branch map and tracks that place a subdivision of `J` inside `H`
* `IsSubdivisionWith`: `H` is a subdivision of `J` with given branch map and tracks
* `IsSubdivision`: subdivisions
* `IsBranchExtension`: a graph with one new track added between two old vertices
* `IsBipartiteSubdivision`: bipartite subdivisions
* `CyclicallyThreeConnected`: subdivisions of 3-connected graphs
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
structure IsTrackList {W : Type*} (H : SimpleGraph W) (q : List W) : Prop where
  /-- A track is a nonempty list. -/
  ne_nil : q ≠ []
  /-- A track has no repeated vertex. -/
  nodup : q.Nodup
  /-- Consecutive entries of a track are adjacent. -/
  adj : ∀ (i : ℕ) (hi : i + 1 < q.length), H.Adj q[i] q[i + 1]

/-- The edges of the track `q`: the pairs of consecutive entries. An edge of `H` that joins two
entries that are not consecutive is not an edge of the track. -/
@[expose] def trackEdges {W : Type*} (q : List W) : Set (Sym2 W) :=
  {e : Sym2 W | ∃ i : ℕ, ∃ _h : i + 1 < q.length, e = s(q[i], q[i + 1])}

/-- The list `q` is a track of `H` whose first vertex is `u` and whose last vertex is `v`. A track
with one vertex has both ends equal to it. -/
structure IsTrackFrom {W : Type*} (H : SimpleGraph W) (q : List W) (u v : W) : Prop where
  /-- The list is a track. -/
  isTrackList : IsTrackList H q
  /-- The track starts at `u`. -/
  head?_eq : q.head? = some u
  /-- The track ends at `v`. -/
  getLast?_eq : q.getLast? = some v

/-! ### The parts of the definitions of tracks -/

section Parts

variable {W : Type*} {H : SimpleGraph W} {q : List W} {u v : W}

/-- An induced path is a track. -/
theorem IsPathList.isTrackList (h : IsPathList H q) : IsTrackList H q :=
  ⟨h.ne_nil, h.nodup, fun _ hi => (h.adj_iff (by omega) hi).mpr (Or.inl rfl)⟩

/-- An induced path from `u` to `v` is a track from `u` to `v`. -/
theorem IsPathFrom.isTrackFrom (h : IsPathFrom H q u v) : IsTrackFrom H q u v :=
  ⟨h.isPathList.isTrackList, h.head?_eq, h.getLast?_eq⟩

/-- A track from `u` to `v` is a nonempty list. -/
theorem IsTrackFrom.ne_nil (h : IsTrackFrom H q u v) : q ≠ [] :=
  h.isTrackList.ne_nil

/-- A track from `u` to `v` has no repeated vertex. -/
theorem IsTrackFrom.nodup (h : IsTrackFrom H q u v) : q.Nodup :=
  h.isTrackList.nodup

/-- Consecutive entries of a track from `u` to `v` are adjacent. -/
theorem IsTrackFrom.adj (h : IsTrackFrom H q u v) (i : ℕ) (hi : i + 1 < q.length) :
    H.Adj q[i] q[i + 1] :=
  h.isTrackList.adj i hi

/-- A track is a nonempty list without repeated vertices that is a chain for adjacency. -/
theorem isTrackList_iff_isChain :
    IsTrackList H q ↔ q ≠ [] ∧ q.Nodup ∧ q.IsChain H.Adj :=
  ⟨fun h => ⟨h.ne_nil, h.nodup, List.isChain_iff_getElem.mpr h.adj⟩,
    fun h => ⟨h.1, h.2.1, List.isChain_iff_getElem.mp h.2.2⟩⟩

/-- A track is a chain for adjacency. -/
theorem IsTrackList.isChain (h : IsTrackList H q) : q.IsChain H.Adj :=
  List.isChain_iff_getElem.mpr h.adj

/-- A track of a graph is a track of every graph with more edges. -/
theorem IsTrackList.mono {G : SimpleGraph W} (hGH : G ≤ H) (h : IsTrackList G q) :
    IsTrackList H q :=
  ⟨h.ne_nil, h.nodup, fun i hi => hGH (h.adj i hi)⟩

/-- A track from `u` to `v` in a graph is one in every graph with more edges. -/
theorem IsTrackFrom.mono {G : SimpleGraph W} (hGH : G ≤ H) (h : IsTrackFrom G q u v) :
    IsTrackFrom H q u v :=
  ⟨h.isTrackList.mono hGH, h.head?_eq, h.getLast?_eq⟩

/-- A map that is injective on the vertices of a track and sends its edges to edges sends the track
to a track. -/
private theorem IsTrackList.map_on {U : Type*} {J : SimpleGraph U} {p : List U} {f : U → W}
    (h : IsTrackList J p) (hinj : ∀ x ∈ p, ∀ y ∈ p, f x = f y → x = y)
    (hf : ∀ x y, s(x, y) ∈ trackEdges p → H.Adj (f x) (f y)) : IsTrackList H (p.map f) := by
  refine ⟨by simpa using h.ne_nil, h.nodup.map_on hinj, fun i hi => ?_⟩
  rw [List.length_map] at hi
  simp only [List.getElem_map]
  exact hf _ _ ⟨i, hi, rfl⟩

/-- An injective map that keeps adjacency sends a track to a track. The map need not be onto and
need not reflect adjacency. -/
theorem IsTrackList.map {U : Type*} {J : SimpleGraph U} {p : List U} {f : U → W}
    (h : IsTrackList J p) (hinj : Function.Injective f)
    (hf : ∀ x y, J.Adj x y → H.Adj (f x) (f y)) : IsTrackList H (p.map f) :=
  h.map_on (fun _ _ _ _ hxy => hinj hxy) fun x y ⟨i, hi, hxy⟩ => hf x y <| by
    rw [← SimpleGraph.mem_edgeSet, hxy]
    exact h.adj i hi

/-- A map sends the ends of a track to the ends of the image, when the image is a track. -/
theorem IsTrackFrom.of_map {U : Type*} {J : SimpleGraph U} {p : List U} {a b : U} {f : U → W}
    (h : IsTrackFrom J p a b) (hp : IsTrackList H (p.map f)) :
    IsTrackFrom H (p.map f) (f a) (f b) :=
  ⟨hp, by rw [List.head?_map, h.head?_eq, Option.map_some],
    by rw [List.getLast?_map, h.getLast?_eq, Option.map_some]⟩

/-- An injective map that keeps adjacency sends a track from `a` to `b` to a track from the image of
`a` to the image of `b`. -/
theorem IsTrackFrom.map {U : Type*} {J : SimpleGraph U} {p : List U} {a b : U} {f : U → W}
    (h : IsTrackFrom J p a b) (hinj : Function.Injective f)
    (hf : ∀ x y, J.Adj x y → H.Adj (f x) (f y)) : IsTrackFrom H (p.map f) (f a) (f b) :=
  h.of_map (h.isTrackList.map hinj hf)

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

/-- On a finite vertex type, `v` is a branch-vertex if and only if it has at least three
neighbours, counted with `Set.ncard`. -/
theorem mem_branchVertices_iff {W : Type*} [Finite W] {H : SimpleGraph W} {v : W} :
    v ∈ branchVertices H ↔ 3 ≤ (H.neighborSet v).ncard := by
  rw [branchVertices, Set.mem_ofPred_eq, ← (Set.toFinite (H.neighborSet v)).cast_ncard_eq]
  exact Nat.ofNat_le_cast

/-- A vertex with three different neighbours is a branch-vertex. -/
theorem mem_branchVertices_of_three_adj {W : Type*} {H : SimpleGraph W} {v a b c : W}
    (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    v ∈ branchVertices H :=
  (Set.encard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩).symm.le.trans
    (Set.encard_le_encard (by rintro _ (rfl | rfl | rfl) <;> assumption))

/-- The list `q` is a branch of `H`: a track with no branch-vertex in its interior that is maximal
with this property. Maximality compares subgraphs, so any such track that contains all edges and
vertices of `q` has the same edges as `q`. -/
structure IsBranch {W : Type*} (H : SimpleGraph W) (q : List W) : Prop where
  /-- A branch is a track. -/
  isTrackList : IsTrackList H q
  /-- No internal vertex of a branch is a branch-vertex. -/
  notMem_branchVertices : ∀ v ∈ interior q, v ∉ branchVertices H
  /-- A track with no internal branch-vertex that contains the branch has the same edges. -/
  maximal : ∀ q' : List W, IsTrackList H q' → (∀ v ∈ interior q', v ∉ branchVertices H) →
    trackEdges q ⊆ trackEdges q' → (∀ v ∈ q, v ∈ q') → trackEdges q' = trackEdges q

/-- The branch map `ι` and the tracks `T` place a subdivision of `J` inside `H`. The map `ι` from
the vertices of `J` to those of `H` is injective and, for each edge `uv` of `J`, `T u v` is a track
of length at least one from `ι u` to `ι v`, with `T v u` the reverse of `T u v`. The internal
vertices of a track avoid the image of `ι` and the other tracks. The graph `H` may have more
vertices and edges, so such a pair exists exactly when `J` is a topological minor of `H`. -/
structure SubdivWitness {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W)
    (T : U → U → List W) : Prop where
  /-- Distinct vertices of `J` go to distinct vertices of `H`. -/
  inj : Function.Injective ι
  /-- Each edge `uv` of `J` becomes a track from `ι u` to `ι v`. -/
  track : ∀ u v : U, J.Adj u v → IsTrackFrom H (T u v) (ι u) (ι v)
  /-- Each track has at least one edge. -/
  len : ∀ u v : U, J.Adj u v → 1 ≤ pathLength (T u v)
  /-- The track for `vu` is the reverse of the track for `uv`. -/
  rev : ∀ u v : U, J.Adj u v → T v u = (T u v).reverse
  /-- An internal vertex of one track lies on no track of another edge. -/
  disj : ∀ u v u' v' : U, J.Adj u v → J.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ w ∈ interior (T u v), w ∉ T u' v'
  /-- The internal vertices of the tracks are not in the image of `ι`. -/
  new : ∀ u v : U, J.Adj u v → ∀ w ∈ interior (T u v), w ∉ Set.range ι

/-- The graph `H` is a subdivision of `J` with branch map `ι` and tracks `T`: they place a
subdivision of `J` inside `H` that uses all of `H`. Every vertex of `H` is some `ι u` or an internal
vertex of some track, and the edges of `H` are exactly the edges of the tracks. -/
structure IsSubdivisionWith {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W)
    (T : U → U → List W) : Prop extends SubdivWitness J H ι T where
  /-- Every vertex of `H` is in the image of `ι` or an internal vertex of a track. -/
  cover : ∀ w : W, (∃ u : U, w = ι u) ∨ ∃ u v : U, J.Adj u v ∧ w ∈ interior (T u v)
  /-- The edges of `H` are exactly the edges of the tracks. -/
  edges : H.edgeSet = ⋃ (u : U) (v : U) (_ : J.Adj u v), trackEdges (T u v)

/-- The graph `H` is a subdivision of `J`: it is a subdivision of `J` with some branch map and some
tracks, see `IsSubdivisionWith`. -/
@[expose] def IsSubdivision {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  ∃ (ι : U → W) (T : U → U → List W), IsSubdivisionWith J H ι T

/-- An edge belongs to a subdivision exactly when it lies on one of the subdividing tracks. -/
theorem IsSubdivisionWith.mem_edgeSet_iff {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (hS : IsSubdivisionWith J H ι T) {e : Sym2 W} :
    e ∈ H.edgeSet ↔ ∃ u v, J.Adj u v ∧ e ∈ trackEdges (T u v) := by
  simp only [hS.edges, Set.mem_iUnion, exists_prop]

/-- Two vertices of a subdivision are adjacent exactly when they are consecutive on one of the
subdividing tracks. -/
theorem IsSubdivisionWith.adj_iff {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W}
    {ι : U → W} {T : U → U → List W} (hS : IsSubdivisionWith J H ι T) {x y : W} :
    H.Adj x y ↔ ∃ u v, J.Adj u v ∧ s(x, y) ∈ trackEdges (T u v) :=
  H.mem_edgeSet.symm.trans hS.mem_edgeSet_iff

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
  notMem_range : ∀ x ∈ interior q, x ∉ Set.range ρ
  /-- Every vertex of `D` is old or internal to the new track. -/
  cover : ∀ x, x ∈ Set.range ρ ∨ x ∈ interior q
  /-- The edges of `D` are the old edges and the edges of the new track. -/
  edges : D.edgeSet = Sym2.map ρ '' H.edgeSet ∪ trackEdges q

/-- The graph `H` is a bipartite subdivision of `J`: a subdivision of `J` that is bipartite. -/
@[expose] def IsBipartiteSubdivision {U W : Type*} (J : SimpleGraph U) (H : SimpleGraph W) : Prop :=
  IsSubdivision J H ∧ H.IsBipartite

/-- The graph `H` is cyclically 3-connected: it is a subdivision of some 3-connected finite graph.
-/
@[expose] def CyclicallyThreeConnected {W : Type*} (H : SimpleGraph W) : Prop :=
  ∃ (n : ℕ) (J : SimpleGraph (Fin n)), J.IsVertexConnected 3 ∧ IsSubdivision J H

/-- The vertices `u` and `v` have different biparity in `H`: every track of `H` from `u` to `v` has
odd length. -/
@[expose] def DifferentBiparity {W : Type*} (H : SimpleGraph W) (u v : W) : Prop :=
  ∀ q : List W, IsTrackFrom H q u v → Odd (pathLength q)

/-- The edges `e` and `f` are disjoint: they have no end in common. -/
@[expose] def DisjointEdges {W : Type*} (e f : Sym2 W) : Prop :=
  ∀ w : W, ¬(w ∈ e ∧ w ∈ f)

/-- Two edges given by their ends are disjoint exactly when no end of one is an end of the other. -/
theorem disjointEdges_mk {W : Type*} {a b c d : W} :
    DisjointEdges s(a, b) s(c, d) ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃, h₄⟩ w ⟨hw, hw'⟩ => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    exacts [h a (by simp), h a (by simp), h b (by simp), h b (by simp)]
  · rcases Sym2.mem_iff.mp hw with rfl | rfl <;> simp_all

/-- The edges `e` and `f` meet: they have an end in common. -/
@[expose] def MeetEdges {W : Type*} (e f : Sym2 W) : Prop :=
  ¬ DisjointEdges e f

/-! ### Examples -/

/-- The list `0, 1, 2` is a track of the complete graph on three vertices. It is not induced,
since `0` and `2` are also adjacent. -/
example : IsTrackList (⊤ : SimpleGraph (Fin 3)) [0, 1, 2] :=
  isTrackList_iff_isChain.mpr ⟨by simp, by decide, by simp⟩

/-- The track `0, 1, 2` has the ends `0` and `2`. -/
example : IsTrackFrom (⊤ : SimpleGraph (Fin 3)) [0, 1, 2] 0 2 :=
  ⟨isTrackList_iff_isChain.mpr ⟨by simp, by decide, by simp⟩, rfl, rfl⟩

/-- In the complete graph on two vertices, the only track from `0` to `1` is `0, 1`, which has odd
length. -/
example : DifferentBiparity (⊤ : SimpleGraph (Fin 2)) 0 1 := by
  have hlen : ∀ q : List (Fin 2), q.Nodup → q.length ≤ 2 := fun q hq => by
    simpa using hq.length_le_card
  intro q ⟨⟨_, hnd, _⟩, hh, hl⟩
  have := hlen q hnd
  match q, hh, hl with
  | [a], hh, hl => simp_all
  | [a, b], _, _ => exact ⟨0, rfl⟩

/-- Every graph is a subdivision of itself. Every vertex is its own branch-vertex, and the track of
an edge `uv` is `[u, v]`. -/
theorem isSubdivisionWith_self {U : Type*} (J : SimpleGraph U) :
    IsSubdivisionWith J J id (fun u v => [u, v]) := by
  refine ⟨⟨Function.injective_id, fun u v h => ⟨isTrackList_iff_isChain.mpr ⟨by simp, by
    simpa using h.ne, by simpa using h⟩, rfl, rfl⟩, fun u v _ => by simp [pathLength],
    fun u v _ => rfl, fun u v u' v' _ _ _ w hw => by simp [interior] at hw,
    fun u v _ w hw => by simp [interior] at hw⟩, fun w => Or.inl ⟨w, rfl⟩, ?_⟩
  ext e
  simp only [Set.mem_iUnion]
  constructor
  · induction e using Sym2.ind with
    | _ a b => exact fun h => ⟨a, b, h, 0, by simp, rfl⟩
  · rintro ⟨u, v, huv, i, hi, rfl⟩
    obtain rfl : i = 0 := by simpa using hi
    exact huv

/-- Every graph is a subdivision of itself. -/
theorem isSubdivision_self {U : Type*} (J : SimpleGraph U) : IsSubdivision J J :=
  ⟨id, _, isSubdivisionWith_self J⟩

/-- The complete graph on four vertices is cyclically `3`-connected. -/
example : CyclicallyThreeConnected (⊤ : SimpleGraph (Fin 4)) :=
  ⟨4, ⊤, by norm_num, isSubdivision_self ⊤⟩

/-- The complete graph on two vertices is a bipartite subdivision of itself. -/
example : IsBipartiteSubdivision (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2)) :=
  ⟨isSubdivision_self ⊤, by simpa using SimpleGraph.colorable_of_fintype (⊤ : SimpleGraph (Fin 2))⟩

/-- In the complete graph on two vertices, the edge `0, 1` is a branch: it has no interior, and
every track contains only this edge. -/
example : IsBranch (⊤ : SimpleGraph (Fin 2)) [0, 1] := by
  refine ⟨⟨by simp, by decide, fun i h => ?_⟩, by simp [interior], fun q' hq' _ hsub _ => ?_⟩
  · obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at h; omega
    decide +revert
  · refine Set.Subset.antisymm (fun e ⟨i, hi, he⟩ => ⟨0, by simp, ?_⟩) hsub
    have hadj := hq'.adj i hi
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
