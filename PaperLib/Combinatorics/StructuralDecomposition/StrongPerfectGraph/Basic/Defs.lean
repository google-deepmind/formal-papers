/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.MkIffOfInductiveProp
import Mathlib.Tactic.TypeStar

/-!
# Paths, holes and complete sets

This file sets up the basic language for Berge graphs. Paths, antipaths, holes and antiholes are
induced subgraphs, and each is represented by the list of its vertices in order. A vertex is
complete to a set if it is adjacent to every vertex of the set, and anticomplete to it if it has no
neighbour in it. A set is connected if it induces a connected graph, so the empty set counts as
connected, and anticonnected if it is connected in the complement. Components and anticomponents of
a set are its maximal connected and anticonnected subsets. The file also defines balanced pairs of
sets and minimum imperfect graphs.

## Main definitions

* `IsPathList`: a list of vertices that forms an induced path
* `pathLength`: the number of edges of a path
* `interior`: the internal vertices of a path
* `IsAntipathList`: a path of the complement
* `IsPathFrom`: a path with given ends
* `IsAntipathFrom`: an antipath with given ends
* `IsHoleList`: a list of vertices that forms an induced cycle of length at least four
* `IsAntiholeList`: a hole of the complement
* `JoinedAtEnds`: the only edges between two paths join their first and their last vertices
* `SeesOnly`: a vertex off a list with exactly one neighbour on it
* `VertexComplete`: a vertex adjacent to every vertex of a set
* `VertexAnticomplete`: a vertex with no neighbour in a set
* `EdgeComplete`: an edge whose ends are both complete to a set
* `ConnectedSet`: connected sets
* `AnticonnectedSet`: sets that are connected in the complement
* `IsComponent`: maximal connected subsets
* `IsAnticomponent`: maximal anticonnected subsets
* `IsBalanced`: pairs `(A, B)` with no odd path between nonadjacent vertices of `B` with interior in
  `A`, and no odd antipath between adjacent vertices of `A` with interior in `B`
* `MinimumImperfect`: smallest Berge graphs that are not perfect

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- The list `p` is a path of `G`: it is nonempty, has no repeated vertex, and two of its entries
are adjacent in `G` exactly when they are consecutive in the list. So `p` lists the vertices of an
induced path in order. -/
@[mk_iff]
structure IsPathList (G : SimpleGraph V) (p : List V) : Prop where
  /-- A path is a nonempty list. -/
  ne_nil : p ≠ []
  /-- A path has no repeated vertex. -/
  nodup : p.Nodup
  /-- Two entries of a path are adjacent exactly when they are consecutive. -/
  adj_iff ⦃i j : ℕ⦄ (hi : i < p.length) (hj : j < p.length) :
    G.Adj p[i] p[j] ↔ i + 1 = j ∨ j + 1 = i

/-- The length of a path or a track, which is its number of edges: one less than its number of
vertices. -/
@[expose] def pathLength (p : List V) : ℕ := p.length - 1

/-- The internal vertices of a path or a track: the list with its first and last entries removed. -/
@[expose] def interior (p : List V) : List V := p.tail.dropLast

/-- The list `p` is an antipath of `G`, that is, a path of the complement `Gᶜ`. -/
@[expose] def IsAntipathList (G : SimpleGraph V) (p : List V) : Prop := IsPathList Gᶜ p

/-- The list `p` is a path of `G` whose first vertex is `u` and whose last vertex is `v`. -/
@[mk_iff]
structure IsPathFrom (G : SimpleGraph V) (p : List V) (u v : V) : Prop where
  /-- The list is a path. -/
  isPathList : IsPathList G p
  /-- The path starts at `u`. -/
  head?_eq : p.head? = some u
  /-- The path ends at `v`. -/
  getLast?_eq : p.getLast? = some v

/-- The list `p` is an antipath of `G` whose first vertex is `u` and whose last vertex is `v`. -/
@[expose] def IsAntipathFrom (G : SimpleGraph V) (p : List V) (u v : V) : Prop :=
  IsPathFrom Gᶜ p u v

/-- The list `c` is a hole of `G`: it has at least four entries and no repeated vertex, and two
entries are adjacent in `G` exactly when they are cyclically consecutive. So `c` lists the vertices
of an induced cycle of length at least four in cyclic order. -/
@[mk_iff]
structure IsHoleList (G : SimpleGraph V) (c : List V) : Prop where
  /-- A hole has at least four vertices. -/
  four_le_length : 4 ≤ c.length
  /-- A hole has no repeated vertex. -/
  nodup : c.Nodup
  /-- Two entries of a hole are adjacent exactly when they are cyclically consecutive. -/
  adj_iff ⦃i j : ℕ⦄ (hi : i < c.length) (hj : j < c.length) :
    G.Adj c[i] c[j] ↔ j = (i + 1) % c.length ∨ i = (j + 1) % c.length

/-- The list `c` is an antihole of `G`, that is, a hole of the complement `Gᶜ`. -/
@[expose] def IsAntiholeList (G : SimpleGraph V) (c : List V) : Prop := IsHoleList Gᶜ c

/-! ### Paths with given ends, antipaths and antiholes -/

section Parts

variable {G : SimpleGraph V} {p : List V} {u v : V}

/-- A path from `u` to `v` is a nonempty list. -/
theorem IsPathFrom.ne_nil (h : IsPathFrom G p u v) : p ≠ [] := h.isPathList.ne_nil

/-- A path from `u` to `v` has no repeated vertex. -/
theorem IsPathFrom.nodup (h : IsPathFrom G p u v) : p.Nodup := h.isPathList.nodup

/-- Two entries of a path from `u` to `v` are adjacent exactly when they are consecutive. -/
theorem IsPathFrom.adj_iff (h : IsPathFrom G p u v) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) : G.Adj p[i] p[j] ↔ i + 1 = j ∨ j + 1 = i :=
  h.isPathList.adj_iff hi hj

/-- An antipath of `G` is a path of the complement of `G`. -/
theorem IsAntipathList.isPathList (h : IsAntipathList G p) : IsPathList Gᶜ p := h

/-- An antipath of `G` from `u` to `v` is a path of the complement of `G` from `u` to `v`. -/
theorem IsAntipathFrom.isPathFrom (h : IsAntipathFrom G p u v) : IsPathFrom Gᶜ p u v := h

/-- An antipath from `u` to `v` is an antipath. -/
theorem IsAntipathFrom.isAntipathList (h : IsAntipathFrom G p u v) : IsAntipathList G p :=
  h.isPathList

/-- An antihole of `G` is a hole of the complement of `G`. -/
theorem IsAntiholeList.isHoleList (h : IsAntiholeList G p) : IsHoleList Gᶜ p := h

end Parts

/-! ### Edges to a path -/

/-- The only edges between the lists `p` and `q` are `x x'` and `y y'`. -/
@[expose] def JoinedAtEnds (G : SimpleGraph V) (p : List V) (x y : V) (q : List V) (x' y' : V) :
    Prop :=
  ∀ u ∈ p, ∀ v ∈ q, (G.Adj u v ↔ (u = x ∧ v = x') ∨ (u = y ∧ v = y'))

/-- The vertex `a` is not on the list `f`, and `s` is its only neighbour on it. -/
structure SeesOnly (G : SimpleGraph V) (f : List V) (s a : V) : Prop where
  /-- The vertex is not on the list. -/
  notMem : a ∉ f
  /-- The only neighbour on the list is `s`. -/
  adj_iff : ∀ x ∈ f, (G.Adj a x ↔ x = s)

section Edges

variable {G : SimpleGraph V} {f g p q : List V} {s a x y x' y' : V}

/-- The two lists can be exchanged. -/
theorem JoinedAtEnds.symm (h : JoinedAtEnds G p x y q x' y') : JoinedAtEnds G q x' y' p x y :=
  fun u hu v hv => by rw [G.adj_comm, h v hv u hu, and_comm, and_comm (a := v = y)]

/-- Both lists can be reversed. -/
theorem JoinedAtEnds.reverse (h : JoinedAtEnds G p x y q x' y') :
    JoinedAtEnds G p.reverse y x q.reverse y' x' := fun u hu v hv => by
  rw [h u (List.mem_reverse.mp hu) v (List.mem_reverse.mp hv), or_comm]

/-- Seeing only `s` depends only on the vertices of the list. -/
theorem SeesOnly.congr (h : SeesOnly G f s a) (hfg : ∀ x, x ∈ g ↔ x ∈ f) : SeesOnly G g s a :=
  ⟨fun ha => h.notMem ((hfg a).mp ha), fun x hx => h.adj_iff x ((hfg x).mp hx)⟩

/-- Seeing only `s` does not change when the list is reversed. -/
theorem SeesOnly.reverse (h : SeesOnly G f s a) : SeesOnly G f.reverse s a :=
  h.congr fun _ => List.mem_reverse

end Edges

/-- The vertex `v` is `X`-complete: it is adjacent to every vertex of `X`. -/
@[expose] def VertexComplete (G : SimpleGraph V) (v : V) (X : Set V) : Prop :=
  ∀ x ∈ X, G.Adj v x

/-- The vertex `v` is `X`-anticomplete: it has no neighbour in `X`. -/
@[expose] def VertexAnticomplete (G : SimpleGraph V) (v : V) (X : Set V) : Prop :=
  ∀ x ∈ X, ¬ G.Adj v x

/-- The edge `uv` is `X`-complete: `u` and `v` are adjacent and both are `X`-complete. -/
@[expose] def EdgeComplete (G : SimpleGraph V) (X : Set V) (u v : V) : Prop :=
  G.Adj u v ∧ VertexComplete G u X ∧ VertexComplete G v X

/-- An `X`-complete vertex is complete to every subset of `X`. -/
theorem VertexComplete.mono {G : SimpleGraph V} {v : V} {X Y : Set V} (h : VertexComplete G v X)
    (hYX : Y ⊆ X) : VertexComplete G v Y :=
  fun y hy => h y (hYX hy)

/-- A vertex is complete to `{x}` exactly when it is adjacent to `x`. -/
theorem vertexComplete_singleton {G : SimpleGraph V} {v x : V} :
    VertexComplete G v {x} ↔ G.Adj v x :=
  Set.forall_mem_singleton

/-- Complete to the set `{x, y}` is the same as adjacent to `x` and to `y`. -/
theorem vertexComplete_pair {G : SimpleGraph V} {v x y : V} :
    VertexComplete G v {x, y} ↔ G.Adj v x ∧ G.Adj v y := by
  simp [VertexComplete]

/-- A vertex is complete to `X ∪ Y` exactly when it is complete to `X` and to `Y`. -/
theorem vertexComplete_union {G : SimpleGraph V} {v : V} {X Y : Set V} :
    VertexComplete G v (X ∪ Y) ↔ VertexComplete G v X ∧ VertexComplete G v Y :=
  Set.forall_mem_union

/-- A vertex is complete to `X ∪ {x}` exactly when it is complete to `X` and adjacent to `x`. -/
theorem vertexComplete_union_singleton {G : SimpleGraph V} {v x : V} {X : Set V} :
    VertexComplete G v (X ∪ {x}) ↔ VertexComplete G v X ∧ G.Adj v x := by
  rw [vertexComplete_union, vertexComplete_singleton]

/-- A vertex is not `X`-complete exactly when it has a nonneighbour in `X`. -/
theorem not_vertexComplete_iff {G : SimpleGraph V} {v : V} {X : Set V} :
    ¬ VertexComplete G v X ↔ ∃ x ∈ X, ¬ G.Adj v x := by
  simp only [VertexComplete, not_forall, exists_prop]

/-- Every vertex is complete to the empty set, so `X` is nonempty when some vertex is not
`X`-complete. -/
theorem nonempty_of_not_vertexComplete {G : SimpleGraph V} {v : V} {X : Set V}
    (h : ¬ VertexComplete G v X) : X.Nonempty :=
  (not_vertexComplete_iff.mp h).imp fun _ hx => hx.1

/-- Being an `X`-complete edge does not depend on the order of the ends. -/
theorem EdgeComplete.symm {G : SimpleGraph V} {X : Set V} {u v : V} (h : EdgeComplete G X u v) :
    EdgeComplete G X v u :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- An `X`-complete edge is complete to every subset of `X`. -/
theorem EdgeComplete.mono {G : SimpleGraph V} {X Y : Set V} {u v : V} (h : EdgeComplete G X u v)
    (hYX : Y ⊆ X) : EdgeComplete G Y u v :=
  ⟨h.1, h.2.1.mono hYX, h.2.2.mono hYX⟩

/-- If every `X`-complete vertex of the list `l` is one of two nonadjacent vertices `a` and `b`,
then no edge with both ends on `l` is `X`-complete. -/
theorem no_completeEdge_of_not_adj {G : SimpleGraph V} {X : Set V} {l : List V} {a b : V}
    (h : ∀ w ∈ l, VertexComplete G w X → w = a ∨ w = b) (hab : ¬ G.Adj a b) :
    ¬ ∃ u ∈ l, ∃ v ∈ l, EdgeComplete G X u v := by
  rintro ⟨u, hu, v, hv, hadj, huc, hvc⟩
  rcases h u hu huc with rfl | rfl <;> rcases h v hv hvc with rfl | rfl
  · exact G.irrefl hadj
  · exact hab hadj
  · exact hab hadj.symm
  · exact G.irrefl hadj

/-- The set `X` is connected: the subgraph of `G` induced on `X` is preconnected. The empty set
counts as connected. This is the difference from `SimpleGraph.IsConnectedSet`, which asks for a
nonempty set. -/
@[expose] def ConnectedSet (G : SimpleGraph V) (X : Set V) : Prop := (G.induce X).Preconnected

/-- The set `X` is anticonnected: it is connected in the complement `Gᶜ`. -/
@[expose] def AnticonnectedSet (G : SimpleGraph V) (X : Set V) : Prop := ConnectedSet Gᶜ X

/-- The set `C` is a component of `A`: a connected subset of `A` that is not contained in any larger
connected subset of `A`. -/
structure IsComponent (G : SimpleGraph V) (A C : Set V) : Prop where
  /-- A component of `A` is a subset of `A`. -/
  subset : C ⊆ A
  /-- A component is connected. -/
  connectedSet : ConnectedSet G C
  /-- A connected subset of `A` that contains the component is equal to it. -/
  maximal : ∀ D : Set V, C ⊆ D → D ⊆ A → ConnectedSet G D → D = C

/-- The set `C` is an anticomponent of `A`: a component of `A` in the complement `Gᶜ`. -/
@[expose] def IsAnticomponent (G : SimpleGraph V) (A C : Set V) : Prop := IsComponent Gᶜ A C

/-- The pair `(A, B)` is balanced: no odd path joins two nonadjacent vertices of `B` with interior
in `A`, and no odd antipath joins two adjacent vertices of `A` with interior in `B`. -/
@[expose] def IsBalanced (G : SimpleGraph V) (A B : Set V) : Prop :=
  (∀ (u v : V) (p : List V), u ∈ B → v ∈ B → ¬ G.Adj u v → IsPathFrom G p u v →
      (∀ x ∈ interior p, x ∈ A) → ¬ Odd (pathLength p)) ∧
  (∀ (u v : V) (p : List V), u ∈ A → v ∈ A → G.Adj u v → IsAntipathFrom G p u v →
      (∀ x ∈ interior p, x ∈ B) → ¬ Odd (pathLength p))

/-- Shrinking both sides of a balanced pair keeps it balanced. -/
theorem IsBalanced.mono {G : SimpleGraph V} {A B A' B' : Set V} (h : IsBalanced G A B)
    (hA : A' ⊆ A) (hB : B' ⊆ B) : IsBalanced G A' B' :=
  ⟨fun u v p hu hv h1 h2 h3 => h.1 u v p (hB hu) (hB hv) h1 h2 fun x hx => hA (h3 x hx),
    fun u v p hu hv h1 h2 h3 => h.2 u v p (hA hu) (hA hv) h1 h2 fun x hx => hB (h3 x hx)⟩

/-- A finite graph `G` is minimum imperfect if it is a Berge graph that is not perfect, and every
Berge graph with fewer vertices is perfect. The smaller graphs are taken on `Fin n`, since every
finite graph is isomorphic to one of these. The definition is meant for finite `V` only, because
`Nat.card V` is `0` for infinite `V`. -/
structure MinimumImperfect (G : SimpleGraph V) : Prop where
  /-- The graph is Berge. -/
  isBerge : IsBerge G
  /-- The graph is not perfect. -/
  not_isPerfect : ¬ G.IsPerfect
  /-- A Berge graph on `Fin n` that is not perfect has at least as many vertices. -/
  card_le (n : ℕ) (H : SimpleGraph (Fin n)) (hH : IsBerge H) (hHP : ¬ H.IsPerfect) : Nat.card V ≤ n

/-! ### Examples

Small examples of the definitions above, mostly in the cycle on five vertices. A minimum imperfect
graph has no example, since by the strong perfect graph theorem every Berge graph is perfect. -/

/-- The path `0-1-2` inside the cycle on five vertices. -/
example : IsPathFrom (SimpleGraph.cycleGraph 5) [0, 1, 2] 0 2 := by
  refine ⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, rfl, rfl⟩
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> decide +revert

/-- The complement of the cycle on five vertices is the cycle `0-2-4-1-3`, so `0-2-4` is an
antipath. -/
example : IsAntipathFrom (SimpleGraph.cycleGraph 5) [0, 2, 4] 0 4 := by
  refine ⟨⟨by simp, by decide, fun i j hi hj => ?_⟩, rfl, rfl⟩
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> decide +revert

/-- The cycle on five vertices is a hole. -/
example : IsHoleList (SimpleGraph.cycleGraph 5) [0, 1, 2, 3, 4] := by
  refine ⟨by simp, by decide, fun i j hi hj => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> decide +revert

/-- The complement of the cycle on five vertices is the cycle `0-2-4-1-3`, an antihole. -/
example : IsAntiholeList (SimpleGraph.cycleGraph 5) [0, 2, 4, 1, 3] := by
  refine ⟨by simp, by decide, fun i j hi hj => ?_⟩
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> decide +revert

/-- In the cycle on four vertices, the only edges between the paths `0-1` and `3-2` are `03` and
`12`. -/
example : JoinedAtEnds (SimpleGraph.cycleGraph 4) [0, 1] 0 1 [3, 2] 3 2 := by
  unfold JoinedAtEnds
  decide

/-- In the cycle on five vertices, the only neighbour of `4` on the path `0-1-2` is `0`. -/
example : SeesOnly (SimpleGraph.cycleGraph 5) [0, 1, 2] 0 4 := ⟨by decide, by decide⟩

/-- In the cycle on five vertices, `1` is complete to `{0, 2}` and anticomplete to `{3, 4}`. -/
example : VertexComplete (SimpleGraph.cycleGraph 5) 1 {0, 2} ∧ VertexAnticomplete
    (SimpleGraph.cycleGraph 5) 1 {3, 4} := by
  constructor <;> rintro x (rfl | rfl) <;> decide

/-- In the complete graph on three vertices, the edge `01` is complete to `{2}`. -/
example : EdgeComplete (⊤ : SimpleGraph (Fin 3)) {2} 0 1 :=
  ⟨by decide, fun x hx => by rw [Set.mem_singleton_iff.mp hx]; decide,
    fun x hx => by rw [Set.mem_singleton_iff.mp hx]; decide⟩

/-- In the cycle on five vertices, the edge `{0, 1}` is a connected set. -/
example : ConnectedSet (SimpleGraph.cycleGraph 5) {0, 1} :=
  (SimpleGraph.induce_pair_connected_of_adj
    (by decide : (SimpleGraph.cycleGraph 5).Adj 0 1)).preconnected

/-- In the cycle on five vertices, `{0, 2}` is anticonnected, since `0` and `2` are not adjacent. -/
example : AnticonnectedSet (SimpleGraph.cycleGraph 5) {0, 2} :=
  (SimpleGraph.induce_pair_connected_of_adj
    (by decide : (SimpleGraph.cycleGraph 5)ᶜ.Adj 0 2)).preconnected

/-- The complement of the cycle on five vertices is the cycle `0-2-4-1-3`. So `{0, 2}` is an
anticomponent of `{0, 2, 1}`: in the complement, `1` has no neighbour in `{0, 2}`. -/
example : IsAnticomponent (SimpleGraph.cycleGraph 5) {0, 2, 1} {0, 2} := by
  refine ⟨by intro x hx; rcases hx with rfl | rfl <;> simp,
    (SimpleGraph.induce_pair_connected_of_adj
      (by decide : (SimpleGraph.cycleGraph 5)ᶜ.Adj 0 2)).preconnected, ?_⟩
  intro D hCD hDA hD
  refine (Set.Subset.antisymm ?_ hCD)
  intro x hx
  rcases hDA hx with rfl | rfl | rfl
  · simp
  · simp
  exfalso
  obtain ⟨w⟩ := hD ⟨1, hx⟩ ⟨0, hCD (by simp)⟩
  obtain ⟨d, -, hd, hd'⟩ := w.exists_boundary_dart {⟨1, hx⟩} rfl (by simp)
  rw [Set.mem_singleton_iff] at hd hd'
  have hadj := d.adj
  have hfst : (d.fst : Fin 5) = 1 := by rw [hd]
  rw [SimpleGraph.induce_adj, hfst] at hadj
  rcases hDA d.snd.property with h | h | h
  · rw [h] at hadj; revert hadj; decide
  · rw [h] at hadj; revert hadj; decide
  · exact hd' (Subtype.ext h)

/-- In the cycle on five vertices, the pair `(∅, {0, 2})` is balanced. The vertices `0` and `2` of
`{0, 2}` are not adjacent, and a path with empty interior has at most two vertices, so it cannot
join them by an odd path. -/
example : IsBalanced (SimpleGraph.cycleGraph 5) ∅ {0, 2} := by
  refine ⟨fun u v p hu hv huv hp hint hodd => ?_, fun u v p hu => absurd hu id⟩
  have hlen : p.length ≤ 2 := by
    have h : interior p = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => hint x hx
    have := congrArg List.length h
    simp only [interior, List.length_dropLast, List.length_tail, List.length_nil] at this
    omega
  have h2 : p.length = 2 := by
    obtain ⟨k, hk⟩ := hodd
    simp only [pathLength] at hk
    omega
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h2
  obtain ⟨hpl, hh, hl⟩ := hp
  simp only [List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton,
    Option.some.injEq] at hh hl
  subst hh hl
  exact huv ((hpl.adj_iff (i := 0) (j := 1) (by simp) (by simp)).mpr (Or.inl rfl))

end PaperLib.PerfectGraph
