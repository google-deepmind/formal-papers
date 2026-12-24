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
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# Paths as lists

A path is stored as a list of distinct vertices in which two entries are adjacent exactly when they
are consecutive. An antipath is a path of the complement. This file collects the routine facts about
this encoding: adjacency by position, reversing, initial and final pieces, the piece between two
positions, and the interior of a path.

## Main results

* `isPathFrom_reverse`: reversing a path
* `isPathFrom_slice`: the piece between two positions
* `mem_interior_iff_of_pathFrom`: the interior of a path
* `mem_slice_iff`, `mem_interior_slice_iff`: the vertices and the interior of a piece of a list

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {p : List V} {u v : V}

/-! ### Equal positions -/

/-- If `a = b`, then the entries of `q` at positions `a` and `b` are equal. Rewriting `a` inside
`q[a]` fails, because the bound proof mentions `a`. Unlike in `getElem_congr_idx`, both bounds are
arguments, so they can be used to say which positions are meant. -/
theorem getElem_eq_of_index_eq (q : List V) {a b : ℕ} (h : a = b) (ha : a < q.length)
    (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

/-! ### Basic projections and adjacency -/

/-- A path has at least one vertex. -/
theorem path_length_pos (h : IsPathList G p) : 0 < p.length :=
  List.length_pos_of_ne_nil h.ne_nil

/-- Consecutive vertices of a path are adjacent. -/
theorem path_adj_succ (h : IsPathList G p) {i : ℕ} (hi : i + 1 < p.length) :
    G.Adj (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi) :=
  (h.adj_iff (Nat.lt_of_succ_lt hi) hi).mpr (Or.inl rfl)

/-- Vertices of a path at positions that are not consecutive are nonadjacent. -/
theorem path_not_adj_of_gap (h : IsPathList G p) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) :
    ¬ G.Adj (p[i]'hi) (p[j]'hj) := by
  intro hadj
  rcases (h.adj_iff hi hj).mp hadj with h' | h'
  · exact h1 h'
  · exact h2 h'

/-- The two ends of a path with at least three vertices are nonadjacent. -/
theorem path_ends_not_adj (h : IsPathList G p) (hlen : 3 ≤ p.length) :
    ¬ G.Adj (p[0]'(by omega)) (p[p.length - 1]'(by omega)) :=
  path_not_adj_of_gap h (by omega) (by omega) (by omega) (by omega)

/-- Distinct positions of a path carry distinct vertices. -/
theorem path_ne_of_ne_index (h : IsPathList G p) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) (hij : i ≠ j) : (p[i]'hi) ≠ (p[j]'hj) := fun he =>
  hij ((List.Nodup.getElem_inj_iff h.nodup).mp he)

/-! ### Small paths -/

/-- A single vertex is a path of length `0`. -/
theorem isPathList_singleton (G : SimpleGraph V) (a : V) : IsPathList G [a] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i
  interval_cases j
  simp

/-- An edge is a path (of length `1`). -/
theorem isPathList_pair {a b : V} (h : G.Adj a b) : IsPathList G [a, b] := by
  refine ⟨by simp, by simp [h.ne], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> simp [h, h.symm]

/-- A list of three distinct vertices with the two consecutive edges present and the end pair absent
is a path. -/
theorem isPathList_of_two_edges {G : SimpleGraph V} {a b c : V}
    (hnd : [a, b, c].Nodup) (h1 : G.Adj a b) (h2 : G.Adj b c) (n1 : ¬ G.Adj a c) :
    IsPathList G [a, b, c] := by
  have key : ∀ i j : ℕ, i < 3 → j < 3 →
      ∀ (hi : i < [a, b, c].length) (hj : j < [a, b, c].length),
        (G.Adj ([a, b, c][i]'hi) ([a, b, c][j]'hj) ↔ (i + 1 = j ∨ j + 1 = i)) := by
    intro i j hi3 hj3
    interval_cases i <;> interval_cases j <;> intro hi hj <;>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;>
    first
      | exact iff_of_false G.irrefl (by decide)
      | exact iff_of_true h1 (by decide)
      | exact iff_of_true h2 (by decide)
      | exact iff_of_true h1.symm (by decide)
      | exact iff_of_true h2.symm (by decide)
      | exact iff_of_false n1 (by decide)
      | exact iff_of_false (fun h => n1 h.symm) (by decide)
  exact ⟨List.cons_ne_nil _ _, hnd, fun i j hi hj =>
    key i j (by simpa only [List.length_cons, List.length_nil] using hi)
      (by simpa only [List.length_cons, List.length_nil] using hj) hi hj⟩

/-! ### Length -/

private theorem pathLength_singleton (a : V) : pathLength [a] = 0 := rfl

/-- A path with two vertices has length one. -/
theorem pathLength_pair (a b : V) : pathLength [a, b] = 1 := rfl

/-- The length of `a :: q` is the number of vertices of `q`. This holds also for `q = []`. -/
@[simp]
theorem pathLength_cons (a : V) (q : List V) : pathLength (a :: q) = q.length := by
  simp [pathLength]

/-- For an actual path (which is non-empty) the natural subtraction in `pathLength`
can be undone. -/
theorem length_eq_pathLength_add_one (h : IsPathList G p) : p.length = pathLength p + 1 := by
  have := path_length_pos h
  simp only [pathLength]
  omega

/-! ### Reversal -/

/-- The reverse of a path is a path. -/
theorem isPathList_reverse (h : IsPathList G p) : IsPathList G p.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, by simpa using hnd, ?_⟩
  intro i j hi hj
  have hi' : i < p.length := by simpa using hi
  have hj' : j < p.length := by simpa using hj
  simp only [List.getElem_reverse]
  refine (hadj (p.length - 1 - i) (p.length - 1 - j) (by omega) (by omega)).trans ?_
  omega

/-- Reversing a list does not change its length as a path. -/
@[simp]
theorem pathLength_reverse (p : List V) : pathLength p.reverse = pathLength p := by
  simp [pathLength]

/-- Reversing a path from `u` to `v` gives a path from `v` to `u`. -/
theorem isPathFrom_reverse (h : IsPathFrom G p u v) : IsPathFrom G p.reverse v u :=
  ⟨isPathList_reverse h.1, by rw [List.head?_reverse]; exact h.2.2,
    by rw [List.getLast?_reverse]; exact h.2.1⟩

/-! ### Sub-paths

We write `p_i-⋯-p_j` for a stretch of a path.  In the 0-based list encoding
that stretch is `(p.drop i).take (j - i + 1)`. -/

/-- Any non-empty initial segment of a path is a path. -/
theorem isPathList_take (h : IsPathList G p) {k : ℕ} (hk : 0 < k) :
    IsPathList G (p.take k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨?_, List.Nodup.sublist (List.take_sublist k p) hnd, ?_⟩
  · rw [Ne, List.take_eq_nil_iff, not_or]
    exact ⟨by omega, hne⟩
  · intro i j hi hj
    have hle : (p.take k).length ≤ p.length := by simp only [List.length_take]; omega
    have hik : i < p.length := lt_of_lt_of_le hi hle
    have hjk : j < p.length := lt_of_lt_of_le hj hle
    simp only [List.getElem_take]
    exact hadj i j hik hjk

/-- Any non-empty final segment of a path is a path. -/
theorem isPathList_drop (h : IsPathList G p) {k : ℕ} (hk : k < p.length) :
    IsPathList G (p.drop k) := by
  obtain ⟨hne, hnd, hadj⟩ := h
  have hlen : (p.drop k).length = p.length - k := List.length_drop
  refine ⟨?_, List.Nodup.sublist (List.drop_sublist k p) hnd, ?_⟩
  · intro hc
    have h0 : (p.drop k).length = 0 := by rw [hc]; rfl
    omega
  · intro i j hi hj
    have hik : k + i < p.length := by omega
    have hjk : k + j < p.length := by omega
    simp only [List.getElem_drop]
    refine (hadj (k + i) (k + j) hik hjk).trans ?_
    omega

/-- For positions `i < j` of a path `p`, the piece of `p` from position `i` to position `j` is a
path. -/
theorem isPathList_slice (h : IsPathList G p) {i j : ℕ} (hij : i < j) (hj : j < p.length) :
    IsPathList G ((p.drop i).take (j - i + 1)) :=
  isPathList_take (isPathList_drop h (by omega)) (by omega)

/-- The piece of `p` from position `i` to position `j` has `j - i + 1` vertices. -/
theorem length_slice (p : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    ((p.drop i).take (j - i + 1)).length = j - i + 1 := by
  simp only [List.length_take, List.length_drop]
  omega

/-- The `k`-th vertex of the piece of `p` starting at position `i` is the vertex of `p` at position
`i + k`. -/
theorem getElem_slice (p : List V) {i j k : ℕ}
    (h : k < ((p.drop i).take (j - i + 1)).length) :
    ((p.drop i).take (j - i + 1))[k] =
      p[i + k]'(by simp only [List.length_take, List.length_drop] at h; omega) := by
  simp only [List.getElem_take, List.getElem_drop]

/-- The same as `getElem_slice`, with the target position given as a separate variable `m = i + k`.
-/
theorem getElem_slice' (p : List V) {i j k m : ℕ}
    (hk : k < ((p.drop i).take (j - i + 1)).length) (hm : m < p.length) (h : m = i + k) :
    ((p.drop i).take (j - i + 1))[k]'hk = p[m]'hm := by
  subst h
  simp only [List.getElem_take, List.getElem_drop]

/-- The first vertex of the stretch from position `i` to position `j` is `p_i`. -/
theorem head?_slice (p : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    ((p.drop i).take (j - i + 1)).head? = some (p[i]'(by omega)) := by
  have hlen := length_slice p hij hj
  have h0 : 0 < ((p.drop i).take (j - i + 1)).length := by omega
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  exact congrArg some (getElem_slice' p h0 (by omega) (by omega))

/-- The last vertex of the stretch from position `i` to position `j` is `p_j`. -/
theorem getLast?_slice (p : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) :
    ((p.drop i).take (j - i + 1)).getLast? = some (p[j]'hj) := by
  have hlen := length_slice p hij hj
  have h0 : ((p.drop i).take (j - i + 1)).length - 1 <
      ((p.drop i).take (j - i + 1)).length := by omega
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h0]
  exact congrArg some (getElem_slice' p h0 hj (by omega))

/-- The last vertex of an initial stretch. -/
theorem getLast?_take {l : List V} {k : ℕ} (h1 : 0 < k) (h2 : k ≤ l.length) :
    (l.take k).getLast? = l[k - 1]? := by
  rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left h2,
    List.getElem?_take, ite_eq_left (by omega)]

/-- The last entry of the first `k + 1` entries of a list is its entry at index `k`. -/
theorem getLast?_take_succ (l : List V) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).getLast? = some (l[k]'hk) := by
  simpa using getLast?_slice l (i := 0) (j := k) (Nat.zero_le _) hk

/-- The last entry of a rotation, in `getElem?` form. -/
theorem getLast?_rotate {H : List V} (hn : 0 < H.length) (k : ℕ) :
    (H.rotate k).getLast? = H[(H.length - 1 + k) % H.length]? := by
  rw [List.getLast?_eq_getElem?, List.length_rotate,
    List.getElem?_rotate (show H.length - 1 < H.length by omega)]

/-- For positions `i < j` of a path `p`, the piece from position `i` to position `j` is a path from
`p[i]` to `p[j]`. -/
theorem isPathFrom_slice (h : IsPathList G p) {i j : ℕ} (hij : i < j) (hj : j < p.length) :
    IsPathFrom G ((p.drop i).take (j - i + 1)) (p[i]'(by omega)) (p[j]'hj) :=
  ⟨isPathList_slice h hij hj, head?_slice p (le_of_lt hij) hj,
    getLast?_slice p (le_of_lt hij) hj⟩

/-- The vertices of the piece of `p` from position `i` to position `j` are the `p[k]` with `i ≤ k ≤
j`. -/
theorem mem_slice_iff (p : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) {x : V} :
    x ∈ (p.drop i).take (j - i + 1) ↔
      ∃ (k : ℕ) (hk : k < p.length), i ≤ k ∧ k ≤ j ∧ p[k]'hk = x := by
  have hlen := length_slice p hij hj
  constructor
  · intro hx
    obtain ⟨n, hn, hnx⟩ := List.mem_iff_getElem.mp hx
    refine ⟨i + n, by omega, by omega, by omega, ?_⟩
    rw [← hnx]
    exact (getElem_slice' p hn (by omega) rfl).symm
  · rintro ⟨k, hk, h1, h2, rfl⟩
    exact List.mem_iff_getElem.mpr
      ⟨k - i, by omega, getElem_slice' p (by omega) hk (by omega)⟩

/-- A vertex lies in `p.take k` exactly when it is `p[t]` for some `t < k`. -/
theorem mem_take_iff_exists_getElem {p : List V} {k : ℕ} {y : V} :
    y ∈ p.take k ↔ ∃ (t : ℕ) (ht : t < p.length), t < k ∧ p[t]'ht = y := by
  constructor
  · intro hy
    obtain ⟨t, ht, hty⟩ := List.getElem_of_mem hy
    rw [List.length_take] at ht
    exact ⟨t, by omega, by omega, by rw [← hty]; exact (List.getElem_take ..).symm⟩
  · rintro ⟨t, ht, htk, rfl⟩
    have hlt : t < (p.take k).length := by rw [List.length_take]; omega
    have he : (p.take k)[t]'hlt = p[t]'ht := List.getElem_take ..
    rw [← he]
    exact List.getElem_mem _

/-- A vertex lies in `p.take (k + 1)` exactly when it is `p[t]` for some `t ≤ k`. -/
theorem mem_take_succ_iff_exists_getElem {p : List V} {k : ℕ} {y : V} :
    y ∈ p.take (k + 1) ↔ ∃ (t : ℕ) (ht : t < p.length), t ≤ k ∧ p[t]'ht = y := by
  simpa only [Nat.lt_add_one_iff] using mem_take_iff_exists_getElem (p := p) (k := k + 1) (y := y)

/-- A vertex lies in `P.drop k` if and only if it is `P[i]` for some `i ≥ k`. -/
theorem mem_drop_iff_exists_le_getElem {P : List V} {k : ℕ} {v : V} :
    v ∈ P.drop k ↔ ∃ i, ∃ hi : i < P.length, k ≤ i ∧ P[i]'hi = v := by
  constructor
  · intro hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine ⟨k + i, by have hh := hi; simp only [List.length_drop] at hh; omega,
      by omega, ?_⟩
    simp
  · rintro ⟨i, hi, hki, rfl⟩
    have hj : i - k < (P.drop k).length := by rw [List.length_drop]; omega
    have he : (P.drop k)[i - k]'hj = P[i]'hi := by simp [Nat.add_sub_of_le hki]
    exact he ▸ List.getElem_mem hj

/-- Every vertex of a piece of `p` lies on `p`. -/
theorem mem_of_mem_slice {i j : ℕ} {x : V} (h : x ∈ (p.drop i).take (j - i + 1)) : x ∈ p :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- The interior of `p` consists of the `p.length - 2` entries after the first. -/
theorem interior_eq_drop_take (p : List V) :
    interior p = (p.drop 1).take (p.length - 2) := by
  rw [interior, List.drop_one, List.dropLast_eq_take, List.length_tail]
  congr 1

/-- Membership in `dropLast`, for lists without repetition. -/
theorem mem_dropLast_iff {l : List V} (hnd : l.Nodup) (hne : l ≠ []) {x : V} :
    x ∈ l.dropLast ↔ x ∈ l ∧ x ≠ l.getLast hne := by
  have hsplit := List.dropLast_append_getLast hne
  have hnd' : (l.dropLast ++ [l.getLast hne]).Nodup := by rw [hsplit]; exact hnd
  rw [List.nodup_append] at hnd'
  constructor
  · intro hx
    refine ⟨by rw [← hsplit]; simp [hx], ?_⟩
    rintro rfl
    exact hnd'.2.2 _ hx _ (List.mem_singleton_self _) rfl
  · rintro ⟨hx, hne'⟩
    rw [← hsplit] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    tauto

/-- For a list without repetition, the interior consists of the entries that are neither the first
nor the last. -/
theorem mem_interior_iff (hnd : p.Nodup) {x : V} :
    x ∈ interior p ↔ (x ∈ p ∧ p.head? ≠ some x ∧ p.getLast? ≠ some x) := by
  rcases p with _ | ⟨a, t⟩
  · simp [interior]
  · rcases eq_or_ne t [] with rfl | ht
    · refine ⟨fun hx => absurd hx (by simp [interior]), ?_⟩
      rintro ⟨hx, hha, -⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.head?_cons, ne_eq, Option.some.injEq] at hha
      exact absurd hx.symm hha
    · rw [interior]
      simp only [List.tail_cons]
      rw [mem_dropLast_iff hnd.of_cons ht, List.head?_cons,
        List.getLast?_cons_of_ne_nil ht, List.getLast?_eq_some_getLast ht]
      have hat : a ∉ t := (List.nodup_cons.mp hnd).1
      simp only [ne_eq, Option.some.injEq]
      constructor
      · rintro ⟨hx, hxl⟩
        refine ⟨List.mem_cons_of_mem _ hx, ?_, fun hc => hxl hc.symm⟩
        rintro rfl
        exact hat hx
      · rintro ⟨hx, hha, hgl⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hha
        · exact ⟨hx', fun hc => hgl hc.symm⟩

/-- Interior membership for a path with named ends. -/
theorem mem_interior_iff_of_pathFrom (h : IsPathFrom G p u v) {x : V} :
    x ∈ interior p ↔ (x ∈ p ∧ x ≠ u ∧ x ≠ v) := by
  rw [mem_interior_iff h.1.nodup, h.2.1, h.2.2]
  simp only [ne_eq, Option.some.injEq]
  constructor
  · rintro ⟨ha, hb, hc⟩; exact ⟨ha, fun e => hb e.symm, fun e => hc e.symm⟩
  · rintro ⟨ha, hb, hc⟩; exact ⟨ha, fun e => hb e.symm, fun e => hc e.symm⟩

/-- A vertex lies in a path to `v` without its last vertex exactly when it lies on the path and
differs from `v`. -/
theorem mem_dropLast_iff_of_pathFrom {p : List V} {u v : V} (h : IsPathFrom G p u v) {x : V} :
    x ∈ p.dropLast ↔ (x ∈ p ∧ x ≠ v) := by
  have hne : p ≠ [] := h.1.1
  rw [mem_dropLast_iff h.1.nodup hne]
  have hv : p.getLast hne = v := by
    have hg := h.2.2
    rw [List.getLast?_eq_some_getLast hne] at hg
    exact Option.some_injective _ hg
  rw [hv]

/-- Every interior vertex of a list lies on the list. -/
theorem interior_subset {x : V} (h : x ∈ interior p) : x ∈ p :=
  (List.tail_sublist p).subset ((List.dropLast_sublist p.tail).subset h)

/-- The interior of `p` has `p.length - 2` entries. -/
theorem length_interior (p : List V) : (interior p).length = p.length - 2 := by
  rw [interior, List.length_dropLast, List.length_tail]
  omega

/-- The interior of the reverse of `p` is the reverse of the interior of `p`. -/
theorem interior_reverse (p : List V) :
    interior p.reverse = (interior p).reverse := by
  rw [interior, interior, List.tail_reverse,
      List.dropLast_reverse, List.tail_dropLast]

/-- Consequently membership in the interior is reversal-invariant. -/
theorem mem_interior_reverse {x : V} : x ∈ interior p.reverse ↔ x ∈ interior p := by
  rw [interior_reverse, List.mem_reverse]

/-- The interior of a mapped list is the mapped interior. -/
theorem interior_map {W : Type*} (f : V → W) (p : List V) :
    interior (p.map f) = (interior p).map f := by
  simp only [interior, List.map_tail, List.map_dropLast]

/-- Entry `t` of the interior of `p` is entry `t + 1` of `p`. -/
theorem getElem_interior (p : List V) (t : ℕ) (h : t < (interior p).length) :
    (interior p)[t] = p[t + 1]'(by rw [length_interior] at h; omega) := by
  simp only [interior] at h ⊢
  rw [List.getElem_dropLast, List.getElem_tail]

/-- An entry of a list at a position that is neither the first nor the last is in its interior. -/
theorem getElem_succ_mem_interior (p : List V) (j : ℕ) (h : j + 2 < p.length) :
    p[j + 1]'(by omega) ∈ interior p := by
  have hj : j < (interior p).length := by rw [length_interior]; omega
  rw [← getElem_interior p j hj]
  exact List.getElem_mem hj

/-- The interior of a list consists of the entries `p[j + 1]` with `j + 2 < p.length`. -/
theorem mem_interior_iff_exists_getElem_succ (p : List V) (x : V) :
    x ∈ interior p ↔ ∃ (j : ℕ) (h : j + 2 < p.length), p[j + 1]'(by omega) = x := by
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨j, by rw [length_interior] at hj; omega, (getElem_interior p j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact getElem_succ_mem_interior p j hj

/-- A vertex lies in the interior of `p` exactly when it is `p[i]` for some `i` with `1 ≤ i` and
`i + 1 < p.length`. -/
theorem mem_interior_iff_exists_getElem {x : V} :
    x ∈ interior p ↔ ∃ (i : ℕ) (h : i < p.length), 1 ≤ i ∧ i + 1 < p.length ∧ p[i] = x := by
  rw [mem_interior_iff_exists_getElem_succ]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 1, by omega, by omega, by omega, rfl⟩
  · rintro ⟨i, hi, h1, h2, rfl⟩
    exact ⟨i - 1, by omega, getElem_eq_of_index_eq p (by omega) _ _⟩

/-- In a list without repetition, an interior vertex is not the first vertex. -/
theorem ne_head_of_mem_interior (hnd : p.Nodup) (hh : p.head? = some u) {x : V}
    (hx : x ∈ interior p) : x ≠ u := by
  rintro rfl
  exact ((mem_interior_iff hnd).mp hx).2.1 hh

/-- In a list without repetition, an interior vertex is not the last vertex. -/
theorem ne_getLast_of_mem_interior (hnd : p.Nodup) (hl : p.getLast? = some v) {x : V}
    (hx : x ∈ interior p) : x ≠ v := by
  rintro rfl
  exact ((mem_interior_iff hnd).mp hx).2.2 hl

/-- The vertex of a path at a position strictly between the two extreme positions
is an interior vertex.  (Section proofs re-derive this by hand constantly; the
index side conditions are `1 ≤ k` and `k ≤ p.length - 2`, stated without natural
subtraction.) -/
theorem getElem_mem_interior (h : IsPathList G p) {k : ℕ} (hk : k < p.length)
    (h1 : 1 ≤ k) (h2 : k + 2 ≤ p.length) : (p[k]'hk) ∈ interior p := by
  have hpos : 0 < p.length := path_length_pos h
  rw [mem_interior_iff h.nodup]
  refine ⟨List.getElem_mem hk, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos]
    simp only [ne_eq, Option.some.injEq]
    exact path_ne_of_ne_index h hpos hk (by omega)
  · rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show p.length - 1 < p.length by omega)]
    simp only [ne_eq, Option.some.injEq]
    exact path_ne_of_ne_index h (by omega) hk (by omega)

/-- Conversely, every interior vertex of a path sits at a position strictly
between the two extreme positions.  Together with `getElem_mem_interior` this is
the index-level decoder for `P*`. -/
theorem exists_getElem_of_mem_interior (h : IsPathList G p) {x : V}
    (hx : x ∈ interior p) :
    ∃ (k : ℕ) (hk : k < p.length), 1 ≤ k ∧ k + 2 ≤ p.length ∧ (p[k]'hk) = x := by
  have hpos : 0 < p.length := path_length_pos h
  rw [mem_interior_iff h.nodup] at hx
  obtain ⟨hxp, hhd, hlt⟩ := hx
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hxp
  refine ⟨k, hk, ?_, ?_, hkx⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact absurd (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, hkx]) hhd
    · exact hk0
  · by_contra hcon
    have hke : k = p.length - 1 := by omega
    subst hke
    refine hlt ?_
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show p.length - 1 < p.length by omega)]
    exact congrArg some hkx

/-- A path with at least three vertices really does have an interior vertex,
namely the one at position `1`. -/
theorem interior_ne_nil (h : IsPathList G p) (hlen : 3 ≤ p.length) :
    interior p ≠ [] := fun hnil => by
  have := getElem_mem_interior h (k := 1) (by omega) le_rfl (by omega)
  rw [hnil] at this
  exact absurd this (List.not_mem_nil)

/-- A path whose two ends are distinct has at least two vertices. -/
theorem two_le_length_of_ends_ne {p : List V} {x y : V} (hp : IsPathFrom G p x y)
    (hxy : x ≠ y) : 2 ≤ p.length := by
  have hpos : 0 < p.length := path_length_pos hp.1
  by_cases h2 : 2 ≤ p.length
  · exact h2
  · exfalso
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp (by omega : p.length = 1)
    have hx : c = x := Option.some.inj hp.2.1
    have hy : c = y := Option.some.inj hp.2.2
    exact hxy (hx.symm.trans hy)

/-- A path of length `1` is the two-element list of its ends. -/
theorem eq_pair_of_length_one {G : SimpleGraph V} {p : List V} {u v : V}
    (h : IsPathFrom G p u v) (hlen : pathLength p = 1) : p = [u, v] := by
  obtain ⟨hpath, hhead, hlast⟩ := h
  have hl : p.length = 2 := by
    have := hpath.ne_nil
    unfold pathLength at hlen
    cases p with
    | nil => simp at this
    | cons a t => simp only [List.length_cons] at hlen ⊢; omega
  match p, hl with
  | [a, b], _ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast; rfl

/-! ### Antipaths -/

/-- Adjacent vertices of the complement are not adjacent in `G`. -/
theorem not_adj_of_adj_compl {G : SimpleGraph V} {u v : V} (h : Gᶜ.Adj u v) :
    ¬ G.Adj u v := by
  rw [SimpleGraph.compl_adj] at h; exact h.2

private theorem isAntipathList_iff : IsAntipathList G p ↔ IsPathList Gᶜ p := Iff.rfl

/-- An antipath of `Gᶜ` is exactly a path of `G`. -/
private theorem isAntipathList_compl : IsAntipathList Gᶜ p ↔ IsPathList G p := by
  rw [isAntipathList_iff, compl_compl]

/-- An antipath of `Gᶜ` is a path of `G`. -/
theorem isAntipathFrom_compl : IsAntipathFrom Gᶜ p u v ↔ IsPathFrom G p u v := by
  rw [IsAntipathFrom, compl_compl]

private theorem isAntipathList_reverse (h : IsAntipathList G p) : IsAntipathList G p.reverse :=
  isPathList_reverse h

/-- Reversing an antipath from `u` to `v` gives an antipath from `v` to `u`. -/
theorem isAntipathFrom_reverse (h : IsAntipathFrom G p u v) : IsAntipathFrom G p.reverse v u :=
  isPathFrom_reverse h

/-! ### Ends -/

/-- Both ends of a path lie on it. -/
theorem isPathFrom_ends_mem (h : IsPathFrom G p u v) : u ∈ p ∧ v ∈ p :=
  ⟨List.mem_of_mem_head? h.2.1, List.mem_of_mem_getLast? h.2.2⟩

/-- If `p.head? = some u`, then the entry of `p` at index `0` is `u`. -/
theorem getElem_zero_of_head? (h : p.head? = some u) (hlen : 0 < p.length) :
    p[0]'hlen = u := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at h
  exact Option.some_injective _ h

/-- If the last entry of `p` is `v`, then `p[p.length - 1] = v`. -/
theorem getElem_last_of_getLast? (h : p.getLast? = some v) (hlen : 0 < p.length) :
    p[p.length - 1]'(by omega) = v := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show p.length - 1 < p.length by omega)]
    at h
  exact Option.some_injective _ h

/-- The ends of a path of length `1` are adjacent. -/
theorem isPathFrom_ends_adj_of_length_one (h : IsPathFrom G p u v) (hl : pathLength p = 1) :
    G.Adj u v := by
  obtain ⟨hp, hu, hv⟩ := h
  have hpos : 0 < p.length := path_length_pos hp
  rw [pathLength.eq_1] at hl
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hu hpos
  have h1 : p[p.length - 1]'(by omega) = v := getElem_last_of_getLast? hv hpos
  rw [← h0, ← h1]
  exact (hp.adj_iff hpos (by omega)).mpr (by omega)

/-- The ends of a path of length `≥ 1` are distinct. -/
theorem isPathFrom_ends_ne (h : IsPathFrom G p u v) (hl : 1 ≤ pathLength p) : u ≠ v := by
  obtain ⟨hp, hu, hv⟩ := h
  have hpos : 0 < p.length := path_length_pos hp
  rw [pathLength.eq_1] at hl
  have h0 : p[0]'hpos = u := getElem_zero_of_head? hu hpos
  have h1 : p[p.length - 1]'(by omega) = v := getElem_last_of_getLast? hv hpos
  rw [← h0, ← h1]
  exact path_ne_of_ne_index hp hpos (by omega) (by omega)

/-- For `i ≤ j < p.length`, the interior of the piece of `p` from position `i` to position `j`
consists of the `p[k]` with `i < k < j`. -/
theorem mem_interior_slice_iff (p : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) {x : V} :
    x ∈ interior ((p.drop i).take (j - i + 1)) ↔
      ∃ (k : ℕ) (hk : k < p.length), i < k ∧ k < j ∧ p[k]'hk = x := by
  have hlen := length_slice p hij hj
  rw [mem_interior_iff_exists_getElem_succ]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨i + (m + 1), by omega, by omega, by omega, (getElem_slice p (by omega)).symm⟩
  · rintro ⟨k, hk, hik, hkj, rfl⟩
    exact ⟨k - i - 1, by omega, getElem_slice' p (by omega) hk (by omega)⟩

end PaperLib.PerfectGraph
