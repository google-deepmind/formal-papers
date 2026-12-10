/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Berge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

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
* `holeLength`: the length of a hole
* `IsAntiholeList`: a hole of the complement
* `VertexComplete`: a vertex adjacent to every vertex of a set
* `VertexAnticomplete`: a vertex with no neighbour in a set
* `EdgeComplete`: an edge whose ends are both complete to a set
* `ConnectedSet`: connected sets
* `AnticonnectedSet`: sets that are connected in the complement
* `IsComponent`: maximal connected subsets
* `IsAnticomponent`: maximal anticonnected subsets
* `Balanced`: pairs with no odd path or antipath of the wrong kind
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
@[expose] def IsPathList (G : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧
    ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length),
      (G.Adj (p[i]'hi) (p[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i))

/-- The length of a path, which is its number of edges: one less than its number of vertices. -/
@[expose] def pathLength (p : List V) : ℕ := p.length - 1

/-- The internal vertices of a path: the list with its first and last entries removed. -/
@[expose] def interior (p : List V) : List V := p.tail.dropLast

/-- The list `p` is an antipath of `G`, that is, a path of the complement `Gᶜ`. -/
@[expose] def IsAntipathList (G : SimpleGraph V) (p : List V) : Prop := IsPathList Gᶜ p

/-- The list `p` is a path of `G` whose first vertex is `u` and whose last vertex is `v`. -/
@[expose] def IsPathFrom (G : SimpleGraph V) (p : List V) (u v : V) : Prop :=
  IsPathList G p ∧ p.head? = some u ∧ p.getLast? = some v

/-- The list `p` is an antipath of `G` whose first vertex is `u` and whose last vertex is `v`. -/
@[expose] def IsAntipathFrom (G : SimpleGraph V) (p : List V) (u v : V) : Prop :=
  IsPathFrom Gᶜ p u v

/-- The list `c` is a hole of `G`: it has at least four entries and no repeated vertex, and two
entries are adjacent in `G` exactly when they are cyclically consecutive. So `c` lists the vertices
of an induced cycle of length at least four in cyclic order. -/
@[expose] def IsHoleList (G : SimpleGraph V) (c : List V) : Prop :=
  4 ≤ c.length ∧ c.Nodup ∧
    ∀ (i j : ℕ) (hi : i < c.length) (hj : j < c.length),
      (G.Adj ((c)[i]'hi) ((c)[j]'hj) ↔ (j = (i + 1) % c.length ∨ i = (j + 1) % c.length))

/-- The length of a cycle is its number of edges, which for a cycle equals its
number of vertices. -/
@[expose] def holeLength (c : List V) : ℕ := c.length

/-- The list `c` is an antihole of `G`, that is, a hole of the complement `Gᶜ`. -/
@[expose] def IsAntiholeList (G : SimpleGraph V) (c : List V) : Prop := IsHoleList Gᶜ c

/-! ### The parts of the definitions of paths, antipaths and holes -/

section Parts

variable {G : SimpleGraph V} {p : List V} {u v : V}

/-- A path is a nonempty list. -/
theorem IsPathList.ne_nil (h : IsPathList G p) : p ≠ [] := h.1

/-- A path has no repeated vertex. -/
theorem IsPathList.nodup (h : IsPathList G p) : p.Nodup := h.2.1

/-- Two entries of a path are adjacent exactly when they are consecutive. -/
theorem IsPathList.adj_iff (h : IsPathList G p) (i j : ℕ) (hi : i < p.length)
    (hj : j < p.length) : G.Adj (p[i]'hi) (p[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i) :=
  h.2.2 i j hi hj

/-- A path from `u` to `v` is a path. -/
theorem IsPathFrom.isPathList (h : IsPathFrom G p u v) : IsPathList G p := h.1

/-- A path from `u` to `v` starts at `u`. -/
theorem IsPathFrom.head?_eq (h : IsPathFrom G p u v) : p.head? = some u := h.2.1

/-- A path from `u` to `v` ends at `v`. -/
theorem IsPathFrom.getLast?_eq (h : IsPathFrom G p u v) : p.getLast? = some v := h.2.2

/-- A path from `u` to `v` is a nonempty list. -/
theorem IsPathFrom.ne_nil (h : IsPathFrom G p u v) : p ≠ [] := h.1.1

/-- A path from `u` to `v` has no repeated vertex. -/
theorem IsPathFrom.nodup (h : IsPathFrom G p u v) : p.Nodup := h.1.nodup

/-- Two entries of a path from `u` to `v` are adjacent exactly when they are consecutive. -/
theorem IsPathFrom.adj_iff (h : IsPathFrom G p u v) (i j : ℕ) (hi : i < p.length)
    (hj : j < p.length) : G.Adj (p[i]'hi) (p[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i) :=
  h.1.adj_iff i j hi hj

/-- An antipath of `G` is a path of the complement of `G`. -/
theorem IsAntipathList.isPathList (h : IsAntipathList G p) : IsPathList Gᶜ p := h

/-- An antipath is a nonempty list. -/
theorem IsAntipathList.ne_nil (h : IsAntipathList G p) : p ≠ [] := h.1

/-- An antipath has no repeated vertex. -/
theorem IsAntipathList.nodup (h : IsAntipathList G p) : p.Nodup := h.2.1

/-- Two entries of an antipath of `G` are adjacent in the complement of `G` exactly when they are
consecutive. -/
theorem IsAntipathList.adj_iff (h : IsAntipathList G p) (i j : ℕ) (hi : i < p.length)
    (hj : j < p.length) : Gᶜ.Adj (p[i]'hi) (p[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i) :=
  h.2.2 i j hi hj

/-- An antipath of `G` from `u` to `v` is a path of the complement of `G` from `u` to `v`. -/
theorem IsAntipathFrom.isPathFrom (h : IsAntipathFrom G p u v) : IsPathFrom Gᶜ p u v := h

/-- An antipath from `u` to `v` is an antipath. -/
theorem IsAntipathFrom.isAntipathList (h : IsAntipathFrom G p u v) : IsAntipathList G p := h.1

/-- An antipath from `u` to `v` starts at `u`. -/
theorem IsAntipathFrom.head?_eq (h : IsAntipathFrom G p u v) : p.head? = some u := h.2.1

/-- An antipath from `u` to `v` ends at `v`. -/
theorem IsAntipathFrom.getLast?_eq (h : IsAntipathFrom G p u v) : p.getLast? = some v := h.2.2

/-- An antipath from `u` to `v` is a nonempty list. -/
theorem IsAntipathFrom.ne_nil (h : IsAntipathFrom G p u v) : p ≠ [] := h.1.1

/-- An antipath from `u` to `v` has no repeated vertex. -/
theorem IsAntipathFrom.nodup (h : IsAntipathFrom G p u v) : p.Nodup := h.1.nodup

/-- Two entries of an antipath of `G` from `u` to `v` are adjacent in the complement of `G`
exactly when they are consecutive. -/
theorem IsAntipathFrom.adj_iff (h : IsAntipathFrom G p u v) (i j : ℕ) (hi : i < p.length)
    (hj : j < p.length) : Gᶜ.Adj (p[i]'hi) (p[j]'hj) ↔ (i + 1 = j ∨ j + 1 = i) :=
  h.1.adj_iff i j hi hj

/-- A hole has at least four vertices. -/
theorem IsHoleList.four_le_length (h : IsHoleList G p) : 4 ≤ p.length := h.1

/-- A hole has no repeated vertex. -/
theorem IsHoleList.nodup (h : IsHoleList G p) : p.Nodup := h.2.1

/-- Two entries of a hole are adjacent exactly when they are cyclically consecutive. -/
theorem IsHoleList.adj_iff (h : IsHoleList G p) (i j : ℕ) (hi : i < p.length)
    (hj : j < p.length) :
    G.Adj (p[i]'hi) (p[j]'hj) ↔ (j = (i + 1) % p.length ∨ i = (j + 1) % p.length) :=
  h.2.2 i j hi hj

/-- An antihole of `G` is a hole of the complement of `G`. -/
theorem IsAntiholeList.isHoleList (h : IsAntiholeList G p) : IsHoleList Gᶜ p := h

/-- An antihole has at least four vertices. -/
theorem IsAntiholeList.four_le_length (h : IsAntiholeList G p) : 4 ≤ p.length := h.1

/-- An antihole has no repeated vertex. -/
theorem IsAntiholeList.nodup (h : IsAntiholeList G p) : p.Nodup := h.2.1

/-- Two entries of an antihole of `G` are adjacent in the complement of `G` exactly when they are
cyclically consecutive. -/
theorem IsAntiholeList.adj_iff (h : IsAntiholeList G p) (i j : ℕ) (hi : i < p.length)
    (hj : j < p.length) :
    Gᶜ.Adj (p[i]'hi) (p[j]'hj) ↔ (j = (i + 1) % p.length ∨ i = (j + 1) % p.length) :=
  h.2.2 i j hi hj

end Parts

/-- The vertex `v` is `X`-complete: it is adjacent to every vertex of `X`. -/
@[expose] def VertexComplete (G : SimpleGraph V) (v : V) (X : Set V) : Prop :=
  ∀ x ∈ X, G.Adj v x

/-- The vertex `v` is `X`-anticomplete: it has no neighbour in `X`. -/
@[expose] def VertexAnticomplete (G : SimpleGraph V) (v : V) (X : Set V) : Prop :=
  ∀ x ∈ X, ¬ G.Adj v x

/-- The edge `uv` is `X`-complete: `u` and `v` are adjacent and both are `X`-complete. -/
@[expose] def EdgeComplete (G : SimpleGraph V) (X : Set V) (u v : V) : Prop :=
  G.Adj u v ∧ VertexComplete G u X ∧ VertexComplete G v X

/-- The set `X` is connected: the subgraph of `G` induced on `X` is preconnected. The empty set
counts as connected. -/
@[expose] def ConnectedSet (G : SimpleGraph V) (X : Set V) : Prop := (G.induce X).Preconnected

/-- The set `X` is anticonnected: it is connected in the complement `Gᶜ`. -/
@[expose] def AnticonnectedSet (G : SimpleGraph V) (X : Set V) : Prop := ConnectedSet Gᶜ X

/-- The set `C` is a component of `A`: a connected subset of `A` that is not contained in any larger
connected subset of `A`. -/
@[expose] def IsComponent (G : SimpleGraph V) (A C : Set V) : Prop :=
  C ⊆ A ∧ ConnectedSet G C ∧ ∀ D : Set V, C ⊆ D → D ⊆ A → ConnectedSet G D → D = C

/-- The set `C` is an anticomponent of `A`: a component of `A` in the complement `Gᶜ`. -/
@[expose] def IsAnticomponent (G : SimpleGraph V) (A C : Set V) : Prop := IsComponent Gᶜ A C

/-- The pair `(A, B)` is balanced: no odd path joins two nonadjacent vertices of `B` with interior
in `A`, and no odd antipath joins two adjacent vertices of `A` with interior in `B`. -/
@[expose] def Balanced (G : SimpleGraph V) (A B : Set V) : Prop :=
  (∀ (u v : V) (p : List V), u ∈ B → v ∈ B → ¬ G.Adj u v → IsPathFrom G p u v →
      (∀ x ∈ interior p, x ∈ A) → ¬ Odd (pathLength p)) ∧
  (∀ (u v : V) (p : List V), u ∈ A → v ∈ A → G.Adj u v → IsAntipathFrom G p u v →
      (∀ x ∈ interior p, x ∈ B) → ¬ Odd (pathLength p))

/-- `G` is minimum imperfect if `G` is a Berge graph that is not perfect, and every Berge
graph with fewer vertices is perfect. The smaller graphs are taken on `Fin n`; every finite graph
is isomorphic to one of these. -/
@[expose] def MinimumImperfect (G : SimpleGraph V) : Prop :=
  IsBerge G ∧ ¬ G.IsPerfect ∧
    ∀ (n : ℕ) (H : SimpleGraph (Fin n)), IsBerge H → ¬ H.IsPerfect → Nat.card V ≤ n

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
  (SimpleGraph.induce_pair_connected_of_adj (by decide : (SimpleGraph.cycleGraph 5).Adj 0
      1)).preconnected

/-- In the cycle on five vertices, `{0, 2}` is anticonnected, since `0` and `2` are not adjacent. -/
example : AnticonnectedSet (SimpleGraph.cycleGraph 5) {0, 2} :=
  (SimpleGraph.induce_pair_connected_of_adj (by decide : (SimpleGraph.cycleGraph 5)ᶜ.Adj 0
      2)).preconnected

/-- In the cycle on five vertices, `{0, 1}` is a component of `{0, 1, 3}`: the vertex `3` has no
neighbour in `{0, 1}`. -/
private theorem isComponent_cycleGraph_five : IsComponent (SimpleGraph.cycleGraph 5) {0, 1, 3} {0,
    1} := by
  refine ⟨by intro x hx; rcases hx with rfl | rfl <;> simp,
    (SimpleGraph.induce_pair_connected_of_adj (by decide : (SimpleGraph.cycleGraph 5).Adj 0
        1)).preconnected, ?_⟩
  intro D hCD hDA hD
  refine (Set.Subset.antisymm ?_ hCD)
  intro x hx
  rcases hDA hx with rfl | rfl | rfl
  · simp
  · simp
  exfalso
  obtain ⟨w⟩ := hD ⟨3, hx⟩ ⟨0, hCD (by simp)⟩
  obtain ⟨d, -, hd, hd'⟩ := w.exists_boundary_dart {⟨3, hx⟩} rfl (by simp)
  rw [Set.mem_singleton_iff] at hd hd'
  have hadj := d.adj
  have hfst : (d.fst : Fin 5) = 3 := by rw [hd]
  rw [SimpleGraph.induce_adj, hfst] at hadj
  rcases hDA d.snd.2 with h | h | h
  · rw [h] at hadj; revert hadj; decide
  · rw [h] at hadj; revert hadj; decide
  · exact hd' (Subtype.ext h)

/-- The complement of the cycle on five vertices is the cycle `0-2-4-1-3`. So `{0, 2}` is an
anticomponent of `{0, 2, 1}`: in the complement, `1` has no neighbour in `{0, 2}`. -/
example : IsAnticomponent (SimpleGraph.cycleGraph 5) {0, 2, 1} {0, 2} := by
  refine ⟨by intro x hx; rcases hx with rfl | rfl <;> simp,
    (SimpleGraph.induce_pair_connected_of_adj (by decide : (SimpleGraph.cycleGraph 5)ᶜ.Adj 0
        2)).preconnected, ?_⟩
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
  rcases hDA d.snd.2 with h | h | h
  · rw [h] at hadj; revert hadj; decide
  · rw [h] at hadj; revert hadj; decide
  · exact hd' (Subtype.ext h)

/-- In the cycle on five vertices, the pair `(∅, {0, 2})` is balanced. The vertices `0` and `2` of
`{0, 2}` are not adjacent, and a path with empty interior has at most two vertices, so it cannot
join them by an odd path. -/
example : Balanced (SimpleGraph.cycleGraph 5) ∅ {0, 2} := by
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
  exact huv ((hpl.2.2 0 1 (by simp) (by simp)).mpr (Or.inl rfl))

end PaperLib.PerfectGraph

/-! ### Berge graphs and holes given as lists -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Two vertices of the cycle on `Fin (m + 2)` are adjacent exactly when their positions are
cyclically consecutive. -/
private theorem cycleGraph_adj_iff_val (m : ℕ) (a b : Fin (m + 2)) :
    (cycleGraph (m + 2)).Adj a b ↔
      (b.val = (a.val + 1) % (m + 2) ∨ a.val = (b.val + 1) % (m + 2)) := by
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', Fin.ext_iff, Fin.ext_iff,
    Fin.val_add, Fin.val_add, Fin.val_one]
  exact Or.comm

/-- For `n ≥ 4`, `G` has a hole with `n` vertices, given as a list, if and only if the cycle on
`n` vertices is an induced subgraph of `G`. The list `c` gives the embedding `i ↦ c[i]`, and an
embedding `f` gives the list `[f 0, …, f (n - 1)]`. -/
private theorem exists_isHoleList_iff_isIndContained (G : SimpleGraph V) {n : ℕ} (hn : 4 ≤ n) :
    (∃ c : List V, IsHoleList G c ∧ c.length = n) ↔ (cycleGraph n).IsIndContained G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  constructor
  · rintro ⟨c, ⟨-, hnd, hadj⟩, hlen⟩
    refine ⟨{ toFun := fun i => c.get (i.cast hlen.symm), inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro i j hij
      simpa [Fin.ext_iff] using (List.Nodup.get_inj_iff hnd).1 hij
    · intro i j
      simp only [Function.Embedding.coeFn_mk, List.get_eq_getElem, Fin.val_cast]
      rw [hadj i.val j.val (by omega) (by omega), cycleGraph_adj_iff_val, hlen]
  · rintro ⟨f⟩
    refine ⟨List.ofFn f, ⟨by simpa using hn, List.nodup_ofFn.2 f.injective, ?_⟩, by simp⟩
    intro i j hi hj
    simp only [List.length_ofFn] at hi hj ⊢
    simp only [List.getElem_ofFn]
    rw [f.map_adj_iff, cycleGraph_adj_iff_val]

/-- A graph has no odd hole if and only if every hole of it, given as a list, has even length.
A hole has at least four vertices, so a hole of odd length has at least five. -/
private theorem not_hasOddHole_iff_forall_isHoleList (G : SimpleGraph V) :
    ¬ HasOddHole G ↔ ∀ c : List V, IsHoleList G c → Even (holeLength c) := by
  constructor
  · intro h c hc
    by_contra heven
    have hodd : Odd c.length := Nat.not_even_iff_odd.1 heven
    have h5 : 5 ≤ c.length := by
      have h4 : 4 ≤ c.length := hc.1
      obtain ⟨k, hk⟩ := hodd
      omega
    exact h ⟨c.length, hodd, h5, (exists_isHoleList_iff_isIndContained G hc.1).1 ⟨c, hc, rfl⟩⟩
  · rintro h ⟨n, hodd, hn5, hind⟩
    obtain ⟨c, hc, rfl⟩ := (exists_isHoleList_iff_isIndContained G (by omega)).2 hind
    exact Nat.not_even_iff_odd.2 hodd (h c hc)

/-- A graph is Berge if and only if every hole of the graph and every hole of its complement,
given as lists, have even length. -/
theorem isBerge_iff_forall_isHoleList :
    IsBerge G ↔ (∀ c : List V, IsHoleList G c → Even (holeLength c)) ∧
      ∀ c : List V, IsHoleList Gᶜ c → Even (holeLength c) :=
  and_congr (not_hasOddHole_iff_forall_isHoleList G) (not_hasOddHole_iff_forall_isHoleList Gᶜ)

/-- Every hole of a Berge graph has even length. -/
theorem IsBerge.even_of_isHoleList (hG : IsBerge G) {c : List V} (hc : IsHoleList G c) :
    Even (holeLength c) :=
  (isBerge_iff_forall_isHoleList.mp hG).1 c hc

/-- Every antihole of a Berge graph, that is, every hole of its complement, has even length. -/
theorem IsBerge.even_of_isHoleList_compl (hG : IsBerge G) {c : List V}
    (hc : IsHoleList Gᶜ c) : Even (holeLength c) :=
  (isBerge_iff_forall_isHoleList.mp hG).2 c hc

/-- A graph is Berge if every hole of the graph and every hole of its complement have even
length. -/
theorem IsBerge.of_forall_isHoleList (h : ∀ c : List V, IsHoleList G c → Even (holeLength c))
    (hc : ∀ c : List V, IsHoleList Gᶜ c → Even (holeLength c)) : IsBerge G :=
  isBerge_iff_forall_isHoleList.mpr ⟨h, hc⟩

end PaperLib.SimpleGraph
