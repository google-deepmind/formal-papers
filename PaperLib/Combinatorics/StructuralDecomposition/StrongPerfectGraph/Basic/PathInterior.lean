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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import Mathlib.Tactic.TypeStar

/-!
# The interior of a path

The interior of a list is the list without its first and its last entry. This file describes the
interior of lists and of paths: its entries, its length, and the neighbours of the ends of the path
in it. The interior of a path with at least three vertices is itself a path.

## Main results

* `IsPathFrom.mem_interior_iff`: the interior holds all vertices except the two ends
* `mem_interior_iff_exists_getElem`, `mem_interior_slice_iff`: the interior by positions
* `IsPathFrom.eq_cons_interior_append`: a path is its first vertex, its interior and its last vertex
* `IsPathList.isPathFrom_interior`: the interior is a path
* `IsPathFrom.adj_head_interior_iff`, `IsPathFrom.adj_last_interior_iff`: the neighbours of the ends
  in the interior

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V}

/-! ### The interior of a list -/

/-- A list with two entries has no internal entries. -/
theorem interior_pair (a b : V) : interior [a, b] = [] := by
  simp [interior]

/-- The interior of a list with three entries is its middle entry. -/
theorem interior_triple (a b c : V) : interior [a, b, c] = [b] := by
  simp [interior]

/-- Adding a vertex at each end of `p` gives a list with interior `p`. -/
theorem interior_cons_append_singleton (s t : V) (p : List V) : interior (s :: (p ++ [t])) = p := by
  simp [interior]

/-- An entry `c` that is not the first or the last one cuts the interior of a list into the
interiors of the two parts that both contain `c`. -/
theorem interior_append_cons {l t : List V} (c : V) (hl : l ≠ []) (ht : t ≠ []) :
    interior (l ++ c :: t) = interior (l ++ [c]) ++ c :: interior (c :: t) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨t, b, rfl⟩ := (List.eq_nil_or_concat' t).resolve_left ht
  have h : a :: l ++ c :: (t ++ [b]) = a :: (l ++ c :: t ++ [b]) := by simp
  rw [h, List.cons_append]
  simp only [interior_cons_append_singleton]

/-- Every interior vertex of a list lies on the list. -/
theorem interior_subset {x : V} (h : x ∈ interior p) : x ∈ p :=
  (List.tail_sublist p).subset ((List.dropLast_sublist p.tail).subset h)

/-- The interior of a list without repeated entries has no repeated entries. -/
theorem interior_nodup (h : p.Nodup) : (interior p).Nodup :=
  h.sublist ((List.dropLast_sublist p.tail).trans (List.tail_sublist p))

/-- The interior of `p` has `p.length - 2` entries. -/
theorem length_interior (p : List V) : (interior p).length = p.length - 2 := by
  rw [interior, List.length_dropLast, List.length_tail]
  omega

/-- The interior of a mapped list is the mapped interior. -/
theorem interior_map {W : Type*} (f : V → W) (p : List V) :
    interior (p.map f) = (interior p).map f := by
  simp only [interior, List.map_tail, List.map_dropLast]

/-- The interior of the reverse of `p` is the reverse of the interior of `p`. -/
theorem interior_reverse (p : List V) :
    interior p.reverse = (interior p).reverse := by
  rw [interior, interior, List.tail_reverse, List.dropLast_reverse, List.tail_dropLast]

/-- A path and its reverse have the same internal vertices. -/
theorem mem_interior_reverse {x : V} : x ∈ interior p.reverse ↔ x ∈ interior p := by
  rw [interior_reverse, List.mem_reverse]

/-- Every entry of a list with first entry `a` and last entry `b` is `a`, `b` or an internal entry.
-/
theorem eq_or_eq_or_mem_interior_of_ends {a b x : V} (ha : p.head? = some a)
    (hb : p.getLast? = some b) (hx : x ∈ p) : x = a ∨ x = b ∨ x ∈ interior p := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp ha
  rcases t.eq_nil_or_concat with rfl | ⟨l, c, rfl⟩
  · exact Or.inl (by simpa using hx)
  · simp_all [interior, List.getLast?_cons, or_comm]

/-! ### The interior by positions -/

/-- Entry `t` of the interior of `p` is entry `t + 1` of `p`. -/
private theorem getElem_interior (p : List V) (t : ℕ) (h : t < (interior p).length) :
    (interior p)[t] = p[t + 1]'(by rw [length_interior] at h; omega) := by
  simp only [interior] at h ⊢
  rw [List.getElem_dropLast, List.getElem_tail]

/-- A vertex lies in the interior of `p` exactly when it is `p[i]` for some `i` with `1 ≤ i` and
`i + 1 < p.length`. -/
theorem mem_interior_iff_exists_getElem {x : V} :
    x ∈ interior p ↔ ∃ (i : ℕ) (h : i < p.length), 1 ≤ i ∧ i + 1 < p.length ∧ p[i] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' := length_interior p ▸ hj
    exact ⟨j + 1, by omega, by omega, by omega, (getElem_interior p j hj).symm⟩
  · rintro ⟨i, hi, h1, h2, rfl⟩
    refine ⟨i - 1, by rw [length_interior]; omega, ?_⟩
    rw [getElem_interior]
    exact getElem_congr_idx (by omega)

/-- The vertex of a list at a position strictly between the first and the last position is in the
interior. -/
theorem getElem_mem_interior {k : ℕ} (h1 : 1 ≤ k) (h2 : k + 1 < p.length) : p[k] ∈ interior p :=
  mem_interior_iff_exists_getElem.mpr ⟨k, _, h1, h2, rfl⟩

/-- A list with at least three entries has an interior vertex, namely the one at position `1`. -/
theorem interior_ne_nil (hlen : 3 ≤ p.length) : interior p ≠ [] :=
  List.ne_nil_of_mem (getElem_mem_interior le_rfl hlen)

/-- For `i ≤ j < p.length`, the interior of the piece of `p` from position `i` to position `j`
consists of the `p[k]` with `i < k < j`. -/
theorem mem_interior_slice_iff (p : List V) {i j : ℕ} (hij : i ≤ j) (hj : j < p.length) {x : V} :
    x ∈ interior ((p.drop i).take (j - i + 1)) ↔
      ∃ (k : ℕ) (hk : k < p.length), i < k ∧ k < j ∧ p[k]'hk = x := by
  have hlen := length_slice p hij hj
  rw [mem_interior_iff_exists_getElem]
  constructor
  · rintro ⟨m, hm, h1, h2, rfl⟩
    exact ⟨i + m, by omega, by omega, by omega, (getElem_slice p hm).symm⟩
  · rintro ⟨k, hk, hik, hkj, rfl⟩
    exact ⟨k - i, by omega, by omega, by omega,
      (getElem_slice p _).trans (getElem_congr_idx (by omega))⟩

/-! ### The interior and the ends of a path -/

/-- In a list without repeated entries that starts with `u` and ends with `v`, the interior holds
every entry except `u` and `v`. -/
theorem mem_interior_iff_of_nodup (hnd : p.Nodup) (hu : p.head? = some u)
    (hv : p.getLast? = some v) {x : V} : x ∈ interior p ↔ (x ∈ p ∧ x ≠ u ∧ x ≠ v) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hu
  rcases List.eq_nil_or_concat' t with rfl | ⟨t, b, rfl⟩
  · simp +contextual [interior]
  · obtain rfl : b = v := by simpa [List.getLast?_cons] using hv
    have ha := (List.nodup_cons.mp hnd).1
    have hb := List.disjoint_of_nodup_append (List.nodup_cons.mp hnd).2
    rw [interior_cons_append_singleton]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha ⊢
    grind

/-- Interior membership for a path with named ends. -/
protected theorem IsPathFrom.mem_interior_iff (h : IsPathFrom G p u v) {x : V} :
    x ∈ interior p ↔ (x ∈ p ∧ x ≠ u ∧ x ≠ v) :=
  mem_interior_iff_of_nodup h.nodup h.head?_eq h.getLast?_eq

/-- Every vertex of a path from `u` to `w` is `u`, `w` or an interior vertex. -/
theorem IsPathFrom.eq_or_eq_or_mem_interior {P : List V} {u w x : V} (hP : IsPathFrom G P u w)
    (hx : x ∈ P) : x = u ∨ x = w ∨ x ∈ interior P :=
  eq_or_eq_or_mem_interior_of_ends hP.head?_eq hP.getLast?_eq hx

/-- Every vertex of a path with named ends is one of the two ends or an interior vertex. -/
theorem IsPathFrom.mem_ends_or_mem_of_interior_subset {C : Set V} {a b : V}
    (hp : IsPathFrom G p a b) (hint : ∀ v ∈ interior p, v ∈ C) {u : V} (hu : u ∈ p) :
    u = a ∨ u = b ∨ u ∈ C :=
  (hp.eq_or_eq_or_mem_interior hu).imp_right (·.imp_right (hint u))

/-- A path with distinct ends consists of its first vertex, its interior and its last vertex. -/
theorem IsPathFrom.eq_cons_interior_append {P : List V} {a b : V} (hP : IsPathFrom G P a b)
    (hab : a ≠ b) : P = a :: (interior P ++ [b]) := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hP.head?_eq
  rcases List.eq_nil_or_concat' t with rfl | ⟨t, c, rfl⟩
  · exact absurd (Option.some.inj hP.getLast?_eq) hab
  · obtain rfl : c = b := by simpa [List.getLast?_cons] using hP.getLast?_eq
    rw [interior_cons_append_singleton]

/-! ### The neighbours of the ends in the interior -/

/-- The first vertex of a path with at least three vertices has a neighbour in the interior of the
path. -/
theorem IsPathFrom.exists_interior_adj_head {P : List V} {a b : V} (hP : IsPathFrom G P a b)
    (h3 : 3 ≤ P.length) : ∃ x ∈ interior P, G.Adj a x :=
  ⟨_, getElem_mem_interior le_rfl h3, hP.adj_second (by omega)⟩

/-- The last vertex of a path with at least three vertices has a neighbour in the interior of the
path. -/
theorem IsPathFrom.exists_interior_adj_last {P : List V} {a b : V} (hP : IsPathFrom G P a b)
    (h3 : 3 ≤ P.length) : ∃ x ∈ interior P, G.Adj b x :=
  ⟨P[P.length - 2]'(by omega), getElem_mem_interior (by omega) (by omega),
    hP.adj_penultimate (by omega)⟩

/-- Among the internal vertices of a path, the only neighbour of the first vertex is the second
vertex. -/
theorem IsPathFrom.adj_head_interior_iff {H : SimpleGraph V} {P : List V} {a b x : V}
    (hP : IsPathFrom H P a b) (h3 : 3 ≤ P.length) (hx : x ∈ interior P) :
    (H.Adj a x ↔ x = P[1]'(by omega)) := by
  obtain ⟨i, hi, hi1, hi2, rfl⟩ := mem_interior_iff_exists_getElem.mp hx
  rw [hP.adj_first_iff, hP.nodup.getElem_inj_iff]

/-- Among the internal vertices of a path, the only neighbour of the last vertex is the
second-to-last vertex. -/
theorem IsPathFrom.adj_last_interior_iff {H : SimpleGraph V} {P : List V} {a b x : V}
    (hP : IsPathFrom H P a b) (h3 : 3 ≤ P.length) (hx : x ∈ interior P) :
    (H.Adj b x ↔ x = P[P.length - 2]'(by omega)) := by
  obtain ⟨i, hi, hi1, hi2, rfl⟩ := mem_interior_iff_exists_getElem.mp hx
  rw [hP.adj_last_iff, hP.nodup.getElem_inj_iff]
  omega

/-! ### The interior as a path -/

/-- The interior of a path with at least three vertices is a path from its second vertex to its
second to last vertex. -/
theorem IsPathList.isPathFrom_interior (hp : IsPathList G p) (h3 : 3 ≤ p.length) :
    IsPathFrom G (interior p) (p[1]'(by omega)) (p[p.length - 2]'(by omega)) := by
  have h := IsPathFrom.dropLast (hp.isPathFrom.tail (by omega))
    (by rw [List.length_tail]; omega)
  simp only [List.length_tail, List.getElem_tail] at h
  convert h using 2
  · rw [interior]
  · omega

/-- The interior of a path from `a` to `b` with at least three vertices is a path from `r` to `s`,
where `r` is the only neighbour of `a` in it and `s` the only neighbour of `b`. -/
theorem IsPathFrom.exists_interior_ends {H : SimpleGraph V} {P : List V} {a b : V}
    (hP : IsPathFrom H P a b) (h3 : 3 ≤ P.length) :
    ∃ r s, IsPathFrom H (interior P) r s ∧ (∀ z ∈ interior P, (H.Adj a z ↔ z = r)) ∧
      ∀ z ∈ interior P, (H.Adj b z ↔ z = s) :=
  ⟨_, _, hP.isPathList.isPathFrom_interior h3, fun _ => hP.adj_head_interior_iff h3,
    fun _ => hP.adj_last_interior_iff h3⟩

/-- If some interior vertex of a path has no neighbour in the interior, then the path has length
two. -/
theorem IsPathList.pathLength_eq_two_of_isolated_interior (hp : IsPathList G p) {w : V}
    (hw : w ∈ interior p) (h : ∀ x ∈ interior p, ¬ G.Adj w x) : pathLength p = 2 := by
  obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp hw
  have hprev : ¬ 2 ≤ k := fun h2 => h _ (getElem_mem_interior (k := k - 1) (by omega) (by omega))
    ((hp.adj_iff hk (by omega)).mpr (by omega))
  have hnext : ¬ k + 2 < p.length := fun h2 => h _ (getElem_mem_interior (k := k + 1) (by omega) h2)
    ((hp.adj_iff hk (by omega)).mpr (by omega))
  rw [pathLength.eq_1]
  omega

/-! ### Complete vertices -/

/-- If the ends of a path are nonadjacent and no interior vertex is `F`-complete, then no edge of
the path is `F`-complete. -/
theorem IsPathFrom.no_completeEdge_of_interior {a b : V} {F : Set V} (hp : IsPathFrom G p a b)
    (hab : ¬ G.Adj a b) (hinterior : ∀ w ∈ interior p, ¬ VertexComplete G w F) :
    ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G F u v :=
  no_completeEdge_of_not_adj (fun w hw hc => (hp.eq_or_eq_or_mem_interior hw).imp_right
    (·.resolve_right (hinterior w · hc))) hab

/-- If only the ends of a path can be `F`-complete, then no internal vertex is `F`-complete. -/
theorem IsPathFrom.not_vertexComplete_interior_of_only_ends {a b : V} {F : Set V}
    (hp : IsPathFrom G p a b) (hends : ∀ w ∈ p, VertexComplete G w F → w = a ∨ w = b) :
    ∀ w ∈ interior p, ¬ VertexComplete G w F := fun w hw hc =>
  let ⟨hw, ha, hb⟩ := hp.mem_interior_iff.mp hw
  (hends w hw hc).elim ha hb

end PaperLib.PerfectGraph
