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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import Mathlib.Tactic.TypeStar

/-!
# Paths as lists

A path is stored as a list of distinct vertices in which two entries are adjacent exactly when they
are consecutive. An antipath is a path of the complement. This file collects the routine facts about
this encoding: adjacency by position, the two ends, reversing, and initial and final pieces and the
piece between two positions.

## Main results

* `isPathList_cons_cons_iff`: paths by their first vertices
* `IsPathFrom.reverse`: reversing a path
* `IsPathFrom.getElem_eq_first_iff`, `IsPathFrom.getElem_eq_last_iff`: the positions of the ends
* `IsPathFrom.take_succ`, `IsPathFrom.drop`, `IsPathList.isPathFrom_slice`: the pieces of a path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V}

/-! ### Adjacency by position -/

/-- A path has at least one vertex. -/
theorem IsPathList.length_pos (h : IsPathList G p) : 0 < p.length :=
  List.length_pos_of_ne_nil h.ne_nil

/-- Consecutive vertices of a path are adjacent. -/
theorem IsPathList.adj_succ (h : IsPathList G p) {i : ℕ} (hi : i + 1 < p.length) :
    G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi) :=
  (h.adj_iff (Nat.lt_of_succ_lt hi) hi).mpr (Or.inl rfl)

/-- Vertices of a path at positions that are not consecutive are nonadjacent. -/
theorem IsPathList.not_adj_of_gap (h : IsPathList G p) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) :
    ¬ G.Adj (p[i]'hi) (p[j]'hj) := by
  intro hadj
  rcases (h.adj_iff hi hj).mp hadj with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- Distinct positions of a path carry distinct vertices. -/
theorem IsPathList.ne_of_ne_index (h : IsPathList G p) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) (hij : i ≠ j) : (p[i]'hi) ≠ (p[j]'hj) := fun he =>
  hij ((List.Nodup.getElem_inj_iff h.nodup).mp he)

/-- A nonempty list of distinct vertices is a path if, for all positions `i < j`, its `i`-th and
`j`-th vertices are adjacent exactly when `j = i + 1`. -/
theorem isPathList_of_lt (hne : p ≠ []) (hnd : p.Nodup)
    (hadj : ∀ (i j : ℕ) (hj : j < p.length) (hij : i < j),
      G.Adj (p[i]'(hij.trans hj)) p[j] ↔ i + 1 = j) : IsPathList G p := by
  refine ⟨hne, hnd, fun i j hi hj => ?_⟩
  rcases lt_trichotomy i j with h | rfl | h
  · rw [hadj i j hj h]
    omega
  · simp
  · rw [G.adj_comm, hadj j i hi h]
    omega

/-! ### Paths by their first vertices -/

/-- A single vertex is a path of length `0`. -/
theorem isPathList_singleton (G : SimpleGraph V) (a : V) : IsPathList G [a] :=
  isPathList_of_lt (List.cons_ne_nil _ _) (List.nodup_singleton a) fun i j hj hij => by
    rw [List.length_singleton] at hj
    omega

/-- A single vertex forms a path from itself to itself. -/
theorem isPathFrom_singleton (G : SimpleGraph V) (x : V) : IsPathFrom G [x] x x :=
  ⟨isPathList_singleton G x, rfl, rfl⟩

/-- A list `a :: b :: t` is a path exactly when `ab` is an edge, `a` is different from and not
adjacent to all vertices of `t`, and `b :: t` is a path. -/
theorem isPathList_cons_cons_iff {a b : V} {t : List V} :
    IsPathList G (a :: b :: t) ↔
      G.Adj a b ∧ (∀ x ∈ t, a ≠ x ∧ ¬ G.Adj a x) ∧ IsPathList G (b :: t) := by
  constructor
  · intro h
    refine ⟨h.adj_succ (i := 0) (by simp), fun x hx => ⟨?_, fun hax => ?_⟩, ?_⟩
    · rintro rfl
      exact (List.nodup_cons.mp h.nodup).1 (List.mem_cons_of_mem _ hx)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact h.not_adj_of_gap (i := 0) (j := j + 2) (by simp) (by simpa using hj) (by omega)
        (by omega) hax
    · refine isPathList_of_lt (List.cons_ne_nil _ _) (List.nodup_cons.mp h.nodup).2
        fun i j hj hij => ?_
      have hadj := h.adj_iff (i := i + 1) (j := j + 1) (by simpa using hij.trans hj)
        (by simpa using hj)
      rw [List.getElem_cons_succ, List.getElem_cons_succ] at hadj
      rw [hadj]
      omega
  · rintro ⟨hab, ha, h⟩
    refine isPathList_of_lt (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨fun hm => ?_, h.nodup⟩)
      fun i j hj hij => ?_
    · exact (List.mem_cons.mp hm).elim hab.ne fun hm => (ha a hm).1 rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hij
      rcases i with _ | i
      · rcases j with _ | j
        · simpa using hab
        · simpa using (ha _ (List.getElem_mem (l := t) (n := j) (by simpa using hj))).2
      · simp only [List.getElem_cons_succ]
        rw [h.adj_iff]
        omega

/-- An edge is a path (of length `1`). -/
theorem isPathList_pair {a b : V} (h : G.Adj a b) : IsPathList G [a, b] := by
  simp [isPathList_cons_cons_iff, isPathList_singleton, h]

/-- An edge is a path with two vertices. -/
theorem isPathFrom_pair {u v : V} (huv : G.Adj u v) : IsPathFrom G [u, v] u v :=
  ⟨isPathList_pair huv, rfl, rfl⟩

/-! ### Length -/

/-- The length of `a :: q` is the number of vertices of `q`. This holds also for `q = []`. -/
@[simp]
theorem pathLength_cons (a : V) (q : List V) : pathLength (a :: q) = q.length := by
  simp [pathLength]

/-- The number of vertices of a path is its length plus one. -/
theorem IsPathList.length_eq_pathLength_add_one (h : IsPathList G p) :
    p.length = pathLength p + 1 := by
  have := h.length_pos
  simp only [pathLength]
  omega

/-! ### Reversal -/

/-- The reverse of a path is a path. -/
theorem IsPathList.reverse (h : IsPathList G p) : IsPathList G p.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, by simpa using hnd, ?_⟩
  intro i j hi hj
  have hi' : i < p.length := by simpa using hi
  have hj' : j < p.length := by simpa using hj
  simp only [List.getElem_reverse]
  refine (hadj (by omega) (by omega)).trans ?_
  omega

/-- Reversing a list does not change its length as a path. -/
@[simp]
theorem pathLength_reverse (p : List V) : pathLength p.reverse = pathLength p := by
  simp [pathLength]

/-- Reversing a path from `u` to `v` gives a path from `v` to `u`. -/
theorem IsPathFrom.reverse (h : IsPathFrom G p u v) : IsPathFrom G p.reverse v u :=
  ⟨h.isPathList.reverse, by rw [List.head?_reverse]; exact h.getLast?_eq,
    by rw [List.getLast?_reverse]; exact h.head?_eq⟩

/-! ### Ends -/

/-- Both ends of a path lie on it. -/
theorem IsPathFrom.ends_mem (h : IsPathFrom G p u v) : u ∈ p ∧ v ∈ p :=
  ⟨List.mem_of_mem_head? h.head?_eq, List.mem_of_mem_getLast? h.getLast?_eq⟩

/-- The first vertex of a path from `u` to `v` is `u`. -/
theorem IsPathFrom.getElem_zero (h : IsPathFrom G p u v) :
    p[0]'(h.isPathList.length_pos) = u :=
  getElem_zero_of_head? h.head?_eq _

/-- The last vertex of a path from `u` to `v` is `v`. -/
theorem IsPathFrom.getElem_last (h : IsPathFrom G p u v) :
    p[p.length - 1]'(Nat.sub_one_lt_of_lt h.isPathList.length_pos) = v :=
  getElem_last_of_getLast? h.getLast?_eq h.isPathList.length_pos

/-- The vertex at position `i` of a path from `u` to `v` is `u` exactly when `i = 0`. -/
theorem IsPathFrom.getElem_eq_first_iff (h : IsPathFrom G p u v) {i : ℕ} (hi : i < p.length) :
    p[i] = u ↔ i = 0 := by
  rw [← h.getElem_zero, h.nodup.getElem_inj_iff]

/-- The vertex at position `i` of a path from `u` to `v` is `v` exactly when `i` is the last
position. -/
theorem IsPathFrom.getElem_eq_last_iff (h : IsPathFrom G p u v) {i : ℕ} (hi : i < p.length) :
    p[i] = v ↔ i = p.length - 1 := by
  rw [← h.getElem_last, h.nodup.getElem_inj_iff]

/-- A path is a path from its first vertex to its last vertex. -/
theorem IsPathList.isPathFrom (hp : IsPathList G p) :
    IsPathFrom G p (p[0]'(hp.length_pos))
      (p[p.length - 1]'(Nat.sub_one_lt_of_lt hp.length_pos)) :=
  ⟨hp, by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem],
    by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]⟩

/-- The two ends of a path are determined by the list. -/
theorem IsPathFrom.ends_unique {a b c d : V} (h : IsPathFrom G p a b) (h' : IsPathFrom G p c d) :
    a = c ∧ b = d :=
  ⟨Option.some.inj (h.head?_eq.symm.trans h'.head?_eq),
    Option.some.inj (h.getLast?_eq.symm.trans h'.getLast?_eq)⟩

/-- The ends of a path of length `≥ 1` are distinct. -/
theorem IsPathFrom.ends_ne (h : IsPathFrom G p u v) (hl : 1 ≤ pathLength p) : u ≠ v := by
  rw [← h.getElem_zero, ne_eq, h.getElem_eq_last_iff]
  rw [pathLength] at hl
  omega

/-- A path whose two ends are distinct has at least two vertices. -/
theorem IsPathFrom.two_le_length_of_ends_ne {x y : V} (hp : IsPathFrom G p x y) (hxy : x ≠ y) :
    2 ≤ p.length :=
  two_le_length_of_mem_ne (List.mem_of_mem_head? hp.head?_eq)
    (List.mem_of_mem_getLast? hp.getLast?_eq) hxy

/-- A path whose two ends are distinct has length at least one. -/
theorem IsPathFrom.one_le_pathLength_of_ends_ne {x y : V} (hp : IsPathFrom G p x y) (hxy : x ≠ y) :
    1 ≤ pathLength p :=
  Nat.le_sub_one_of_lt (hp.two_le_length_of_ends_ne hxy)

/-- A path whose two named ends coincide is a single vertex. -/
theorem IsPathFrom.eq_singleton_of_self {x : V} (h : IsPathFrom G p x x) : p = [x] := by
  have hpos := h.isPathList.length_pos
  have h0 := (h.getElem_eq_last_iff hpos).mp h.getElem_zero
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : p.length = 1)
  rw [Option.some.inj h.head?_eq]

/-- A path whose two ends coincide is a single vertex. -/
theorem IsPathFrom.eq_of_mem_of_ends_eq {A : List V} {x y : V} (hA : IsPathFrom G A x y)
    (hxy : x = y) : ∀ z ∈ A, z = x := by
  subst hxy
  simp [hA.eq_singleton_of_self]

/-- A path whose two ends are equal is a single vertex, so its length `0` is not odd. -/
theorem IsPathFrom.not_odd_pathLength_of_ends_eq {u : V} (h : IsPathFrom G p u u) :
    ¬ Odd (pathLength p) := by
  rw [h.eq_singleton_of_self]
  simp [pathLength]

/-- A path of length `1` is the two-element list of its ends. -/
theorem IsPathFrom.eq_pair_of_length_one {u v : V} (h : IsPathFrom G p u v)
    (hlen : pathLength p = 1) : p = [u, v] := by
  have h2 : p.length = 2 := by rw [pathLength] at hlen; omega
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h2
  obtain rfl : a = u := by simpa using h.head?_eq
  obtain rfl : b = v := by simpa using h.getLast?_eq
  rfl

/-- A path of length `1` has exactly its two ends as vertices. -/
theorem IsPathFrom.eq_or_eq_of_pathLength_one {P : List V} {a b : V} (hP : IsPathFrom G P a b)
    (h1 : pathLength P = 1) : ∀ x ∈ P, x = a ∨ x = b := by
  simp [hP.eq_pair_of_length_one h1]

/-! ### Pieces of a path

The piece of `p` between the positions `i` and `j` is `(p.drop i).take (j - i + 1)`. -/

/-- Any non-empty initial segment of a path is a path. -/
theorem IsPathList.take (h : IsPathList G p) {k : ℕ} (hk : 0 < k) :
    IsPathList G (p.take k) := by
  refine ⟨by simp [hk.ne', h.ne_nil], h.nodup.sublist (List.take_sublist k p), fun i j hi hj => ?_⟩
  rw [List.length_take, lt_min_iff] at hi hj
  simpa only [List.getElem_take] using h.adj_iff hi.2 hj.2

/-- Any non-empty final segment of a path is a path. -/
theorem IsPathList.drop (h : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathList G (p.drop k) := by
  refine ⟨by simpa using hk, h.nodup.sublist (List.drop_sublist k p), fun i j hi hj => ?_⟩
  rw [List.length_drop] at hi hj
  rw [List.getElem_drop, List.getElem_drop, h.adj_iff (by omega) (by omega)]
  omega

/-- Removing the last vertex of a path with at least two vertices gives a path. -/
theorem IsPathList.dropLast (h : IsPathList G p) (hlen : 2 ≤ p.length) :
    IsPathList G p.dropLast := by
  rw [List.dropLast_eq_take]
  exact h.take (by omega)

/-- Removing the first vertex of a path with at least two vertices gives a path. -/
theorem IsPathList.tail (h : IsPathList G p) (hlen : 2 ≤ p.length) : IsPathList G p.tail := by
  rw [← List.drop_one]
  exact h.drop (by omega)

/-- An initial segment of a path from `u` is a path from `u` to its last vertex. -/
theorem IsPathFrom.take_succ {u w : V} (hp : IsPathFrom G p u w) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.take (k + 1)) u (p[k]'hk) :=
  ⟨hp.isPathList.take k.succ_pos,
    by rw [List.head?_take, ite_eq_right k.succ_ne_zero, hp.head?_eq],
    by simp [List.getLast?_take, hk]⟩

/-- A final segment of an induced path to `w` is an induced path from its first vertex to `w`. -/
theorem IsPathFrom.drop {u w : V} (hp : IsPathFrom G p u w) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.drop k) (p[k]'hk) w := by
  refine ⟨hp.isPathList.drop hk, by simp [hk], ?_⟩
  rw [List.getLast?_drop, ite_eq_right hk.not_ge, hp.getLast?_eq]

/-- For positions `i ≤ j` of a path `p`, the piece from position `i` to position `j` is a path from
`p[i]` to `p[j]`. -/
theorem IsPathList.isPathFrom_slice (h : IsPathList G p) {i j : ℕ} (hij : i ≤ j)
    (hj : j < p.length) : IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega))
    (p[j]'hj) := by
  have h' := (h.isPathFrom.take_succ hj).drop (k := i) (by grind)
  rwa [List.getElem_take, List.drop_take, Nat.sub_add_comm hij] at h'

/-- Removing the last vertex of a path with at least two vertices leaves a path to the
second-to-last vertex. -/
theorem IsPathFrom.dropLast {a b : V} (hp : IsPathFrom G p a b) (hlen : 2 ≤ p.length) :
    IsPathFrom G p.dropLast a (p[p.length - 2]'(by omega)) := by
  have h := hp.take_succ (show p.length - 2 < p.length by omega)
  rwa [show p.length - 2 + 1 = p.length - 1 by omega, ← List.dropLast_eq_take] at h

/-- Removing the first vertex of a path with at least two vertices and named ends leaves a path from
the second vertex. -/
theorem IsPathFrom.tail {a b : V} (hp : IsPathFrom G p a b) (hlen : 2 ≤ p.length) :
    IsPathFrom G p.tail (p[1]'(by omega)) b := by
  simpa only [List.drop_one] using hp.drop (k := 1) hlen

/-- A vertex lies in a path to `v` without its last vertex exactly when it lies on the path and
differs from `v`. -/
theorem IsPathFrom.mem_dropLast_iff {u v : V} (h : IsPathFrom G p u v) {x : V} :
    x ∈ p.dropLast ↔ (x ∈ p ∧ x ≠ v) :=
  mem_dropLast_iff_of_nodup h.nodup h.getLast?_eq

/-- A vertex lies in the tail of a path from `u` exactly when it lies on the path and differs from
`u`. -/
theorem IsPathFrom.mem_tail_iff {u v : V} (h : IsPathFrom G p u v) {x : V} :
    x ∈ p.tail ↔ (x ∈ p ∧ x ≠ u) :=
  mem_tail_iff_of_nodup h.nodup h.head?_eq

/-- The last vertex of an induced path does not lie in a proper initial segment. -/
theorem IsPathFrom.notMem_take_last {u w : V} (hp : IsPathFrom G p u w) {k : ℕ}
    (hk : k < p.length) : w ∉ p.take k := by
  intro hmem
  obtain ⟨t, ht, htk, hte⟩ := mem_take_iff_exists_getElem.mp hmem
  have := (hp.getElem_eq_last_iff ht).mp hte
  omega

/-- The first vertex of an induced path does not lie in a nonempty proper suffix. -/
theorem IsPathFrom.notMem_drop_head {u w : V} (hp : IsPathFrom G p u w) {k : ℕ} (hk : 0 < k) :
    u ∉ p.drop k := by
  intro hmem
  obtain ⟨t, ht, hkt, hte⟩ := mem_drop_iff_exists_le_getElem.mp hmem
  have := (hp.getElem_eq_first_iff ht).mp hte
  omega

/-! ### Antipaths -/

/-- An antipath of `Gᶜ` is a path of `G`. -/
theorem isAntipathFrom_compl : IsAntipathFrom Gᶜ p u v ↔ IsPathFrom G p u v := by
  rw [IsAntipathFrom, compl_compl]

/-- Reversing an antipath from `u` to `v` gives an antipath from `v` to `u`. -/
theorem IsAntipathFrom.reverse (h : IsAntipathFrom G p u v) : IsAntipathFrom G p.reverse v u :=
  IsPathFrom.reverse h

end PaperLib.PerfectGraph
