/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# Pieces of tracks

Arguments about subdivisions often cut a track between two positions. This file shows that the piece
of a track from position `i` to position `j`, written `(R.drop i).take (j - i + 1)` as in
`Basic/Path.lean`, is a track. It also collects facts about reversing tracks.

## Main results

* `IsTrackList.isTrackFrom_slice`: pieces are tracks
* `IsTrackList.isTrackFrom`: a track runs from its first entry to its last entry
* `IsTrackFrom.split`, `IsTrackFrom.exists_split`: a vertex cuts a track into two tracks
* `IsTrackFrom.eq_of_trackEdges_subset`: a track is determined by its ends and its edges
* `exists_first_trackEdge`, `IsTrackFrom.exists_first_edge`: the first edge of a track in a set, and
  the part of the track before it
* `IsTrackFrom.reverse`: a track read backwards is a track
* `IsTrackFrom.exists_suffix`: the piece of a track from one of its vertices to its end
* `IsTrackFrom.exists_without_last`: a track without its last vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- The first `m` vertices of a track form a track when `m` is positive. -/
theorem IsTrackList.take {H : SimpleGraph W} {R : List W} (hR : IsTrackList H R) {m : ℕ}
    (hm : 0 < m) : IsTrackList H (R.take m) :=
  isTrackList_iff_isChain.mpr ⟨by simp [hR.ne_nil, hm.ne'],
    hR.nodup.sublist (List.take_sublist _ _), hR.isChain.take m⟩

/-- A track without its first `m` vertices is a track when some vertex is left. -/
theorem IsTrackList.drop {H : SimpleGraph W} {R : List W} (hR : IsTrackList H R) {m : ℕ}
    (hm : m < R.length) : IsTrackList H (R.drop m) :=
  isTrackList_iff_isChain.mpr ⟨by simpa using hm,
    hR.nodup.sublist (List.drop_sublist _ _), hR.isChain.drop m⟩

/-- For `i ≤ j < |R|`, the piece of the track `R` from `i` to `j` is a track from `R[i]` to `R[j]`.
-/
theorem IsTrackList.isTrackFrom_slice {H : SimpleGraph W} {R : List W} (hR : IsTrackList H R)
    {i j : ℕ} (hj : j < R.length) (hij : i ≤ j) :
    IsTrackFrom H ((R.drop i).take (j - i + 1)) (R[i]'(by omega)) (R[j]'hj) := by
  have hlen := length_slice R hij hj
  refine ⟨(hR.drop (by omega)).take (Nat.succ_pos _), ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    exact congrArg some (getElem_slice R (by omega))
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    refine congrArg some ?_
    rw [getElem_slice R (by omega)]
    exact getElem_congr_idx (by omega)

/-- A track runs from its first entry to its last entry. -/
theorem IsTrackList.isTrackFrom {H : SimpleGraph W} {R : List W} (hR : IsTrackList H R)
    (h : 0 < R.length) : IsTrackFrom H R (R[0]'h) (R[R.length - 1]'(by omega)) :=
  ⟨hR, by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h],
    by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]⟩

/-- A track without its first vertex is a track from its second vertex. -/
theorem IsTrackFrom.tail {H : SimpleGraph W} {a b c : W} {l : List W}
    (h : IsTrackFrom H (a :: c :: l) a b) : IsTrackFrom H (c :: l) c b :=
  ⟨h.isTrackList.drop (m := 1) (by simp), rfl, by simpa using h.getLast?_eq⟩

/-- A vertex `c` of a track cuts it into two tracks that end and start at `c`. -/
theorem IsTrackFrom.split {H : SimpleGraph W} {a b c : W} {l t : List W}
    (h : IsTrackFrom H (l ++ c :: t) a b) :
    IsTrackFrom H (l ++ [c]) a c ∧ IsTrackFrom H (c :: t) c b := by
  have hd := h.isTrackList.drop (m := l.length) (by simp)
  have ht := h.isTrackList.take (m := l.length + 1) (Nat.succ_pos _)
  rw [List.drop_left] at hd
  rw [List.take_length_add_append, List.take_succ_cons, List.take_zero] at ht
  refine ⟨⟨ht, ?_, by simp⟩, hd, rfl, by simpa using h.getLast?_eq⟩
  cases l <;> simpa using h.head?_eq

/-- A vertex `z` of a track from `a` to `b` cuts it into a track from `a` to `z` and a track from
`z` to `b`, and these share only `z`. -/
theorem IsTrackFrom.exists_split {H : SimpleGraph W} {q : List W} {a b z : W}
    (h : IsTrackFrom H q a b) (hz : z ∈ q) :
    ∃ A D : List W, IsTrackFrom H A a z ∧ IsTrackFrom H D z b ∧ (∀ w ∈ A, w ∈ D → w = z) ∧
      pathLength q = pathLength A + pathLength D ∧ trackEdges q = trackEdges A ∪ trackEdges D ∧
      ∀ w, w ∈ q ↔ w ∈ A ∨ w ∈ D := by
  obtain ⟨l, t, rfl⟩ := List.append_of_mem hz
  refine ⟨l ++ [z], z :: t, h.split.1, h.split.2, fun w hw hw' => ?_, by simp [pathLength],
    trackEdges_append_cons l t z, fun w => by simp; tauto⟩
  by_contra hwz
  exact List.disjoint_of_nodup_append h.nodup (by simpa [hwz] using hw) hw'

/-- Two tracks with the same ends are equal if every edge of one is an edge of the other. The
tracks start at the same vertex, so they have the same first edge, and the rest follows by induction
on the length. -/
theorem IsTrackFrom.eq_of_trackEdges_subset {H : SimpleGraph W} {t t' : List W} {u v : W}
    (ht : IsTrackFrom H t u v) (ht' : IsTrackFrom H t' u v)
    (hsub : trackEdges t ⊆ trackEdges t') : t = t' := by
  induction t generalizing t' u with
  | nil => exact absurd rfl ht.ne_nil
  | cons a l ih =>
    obtain rfl : a = u := by simpa using ht.head?_eq
    obtain ⟨l', rfl⟩ := List.head?_eq_some_iff.mp ht'.head?_eq
    cases l with
    | nil =>
      obtain rfl : a = v := by simpa using ht.getLast?_eq
      have h : ¬ 2 ≤ (a :: l').length := fun h => ht'.two_le_length_iff.mp h rfl
      rw [List.length_cons] at h
      rw [List.eq_nil_of_length_eq_zero (l := l') (by omega)]
    | cons b m =>
      have hab : s(a, b) ∈ trackEdges (a :: l') := hsub (by simp [trackEdges_cons_cons])
      cases l' with
      | nil => simp [trackEdges_singleton] at hab
      | cons b' m' =>
        rw [trackEdges_cons_cons a b'] at hab hsub
        rcases hab with hab | hab
        · obtain rfl := Sym2.congr_right.mp hab
          rw [ih ht.tail ht'.tail fun e he => ?_]
          refine (hsub (trackEdges_cons_cons a b m ▸ Or.inr he)).resolve_left fun h => ?_
          exact (List.nodup_cons.mp ht.nodup).1
            (ends_mem_of_mem_trackEdges he (h ▸ Sym2.mem_mk_left a b))
        · exact absurd (mem_of_mem_trackEdges hab).1 (List.nodup_cons.mp ht'.nodup).1

/-- If some edge of a list lies in the set `E`, then the list has a first edge `xy` in `E`. No edge
of the piece `l ++ [x]` before it lies in `E`. -/
theorem exists_first_trackEdge {q : List W} {E : Set (Sym2 W)} (h : ∃ e ∈ trackEdges q, e ∈ E) :
    ∃ (l : List W) (x y : W) (r : List W), q = l ++ x :: y :: r ∧ s(x, y) ∈ E ∧
      ∀ e ∈ trackEdges (l ++ [x]), e ∉ E := by
  induction q with
  | nil =>
    obtain ⟨_, ⟨i, hi, -⟩, -⟩ := h
    simp at hi
  | cons a q ih =>
    cases q with
    | nil => simp [trackEdges_singleton] at h
    | cons b q =>
      by_cases hab : s(a, b) ∈ E
      · exact ⟨[], a, b, q, rfl, hab, by simp [trackEdges_singleton]⟩
      · obtain ⟨l, x, y, r, hq, hxy, hl⟩ := ih (by
          rw [trackEdges_cons_cons] at h
          obtain ⟨e, rfl | he, heE⟩ := h
          exacts [(hab heE).elim, ⟨e, he, heE⟩])
        obtain ⟨t, ht⟩ : ∃ t, l ++ [x] = b :: t := by cases l <;> simp_all
        refine ⟨a :: l, x, y, r, by rw [hq, List.cons_append], hxy, ?_⟩
        rw [List.cons_append, ht, trackEdges_cons_cons, ← ht]
        rintro e (rfl | he)
        exacts [hab, hl e he]

/-- Let some edge of a track from `a` lie in `S`. Then the track starts with a track `M` from `a` to
some `x` with no edge in `S`, followed by an edge `xc` in `S`. -/
theorem IsTrackFrom.exists_first_edge {H : SimpleGraph W} {q : List W} {a b : W}
    {S : Set (Sym2 W)} (h : IsTrackFrom H q a b) (hS : ¬ Disjoint S (trackEdges q)) :
    ∃ (M : List W) (x c : W), IsTrackFrom H M a x ∧ Disjoint S (trackEdges M) ∧ s(x, c) ∈ S ∧
      s(x, c) ∈ trackEdges q ∧ c ∉ M ∧ ∀ w ∈ M, w ∈ q := by
  obtain ⟨e, heS, he⟩ := Set.not_disjoint_iff.mp hS
  obtain ⟨l, x, c, r, rfl, hxc, hl⟩ := exists_first_trackEdge ⟨e, he, heS⟩
  refine ⟨l ++ [x], x, c, h.split.1, Set.disjoint_right.mpr hl, hxc, ?_, fun hc => ?_,
    fun w hw => ?_⟩
  · rw [trackEdges_append_cons, trackEdges_cons_cons]
    exact Or.inr (Or.inl rfl)
  · have hnd : ((l ++ [x]) ++ c :: r).Nodup := by simpa using h.nodup
    exact List.disjoint_of_nodup_append hnd hc (by simp)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    tauto

/-! ### Reversing a track

Tracks built from pieces also use reversal and one more vertex at the far end. The lemmas below
reverse tracks and describe the interior of the result. -/

/-- The reverse of a track is a track. -/
private theorem isTrackList_reverse {H : SimpleGraph W} {q : List W} (hq : IsTrackList H q) :
    IsTrackList H q.reverse :=
  isTrackList_iff_isChain.mpr ⟨by simpa using hq.ne_nil, List.nodup_reverse.mpr hq.nodup,
    List.isChain_reverse.mpr (hq.isChain.imp fun _ _ h => h.symm)⟩

/-- The reverse of a track from `a` to `b` is a track from `b` to `a`. -/
theorem IsTrackFrom.reverse {H : SimpleGraph W} {q : List W} {a b : W}
    (hq : IsTrackFrom H q a b) : IsTrackFrom H q.reverse b a := by
  refine ⟨isTrackList_reverse hq.isTrackList, ?_, ?_⟩
  · rw [List.head?_reverse]; exact hq.getLast?_eq
  · rw [List.getLast?_reverse]; exact hq.head?_eq

/-- A track between distinct vertices starts with its first vertex followed by an adjacent one. -/
theorem IsTrackFrom.exists_eq_cons_cons {H : SimpleGraph W} {q : List W} {a b : W}
    (h : IsTrackFrom H q a b) (hab : a ≠ b) :
    ∃ (x : W) (l : List W), q = a :: x :: l ∧ H.Adj a x := by
  match q, h with
  | [], h => exact (h.ne_nil rfl).elim
  | [_], h => exact (hab (Option.some.inj (h.head?_eq.symm.trans h.getLast?_eq))).elim
  | c :: x :: l, h =>
    obtain rfl : c = a := Option.some.inj h.head?_eq
    exact ⟨x, l, rfl, h.isTrackList.adj 0 (by simp)⟩

/-- A track from `a` to `b` through `r` contains a track from `r` to `b`. It misses `a` when `r` is
not `a`. -/
theorem IsTrackFrom.exists_suffix {H : SimpleGraph W} {q : List W} {a b r : W}
    (h : IsTrackFrom H q a b) (hr : r ∈ q) :
    ∃ Q : List W, IsTrackFrom H Q r b ∧ (∀ z ∈ Q, z ∈ q) ∧ (r ≠ a → a ∉ Q) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hr
  refine ⟨r :: t, h.split.2, fun z hz => List.mem_append_right s hz, fun hra haQ => ?_⟩
  cases s with
  | nil => exact hra (Option.some.inj h.head?_eq)
  | cons x s =>
    obtain rfl : x = a := Option.some.inj h.head?_eq
    exact (List.nodup_cons.mp h.nodup).1 (List.mem_append_right s haQ)

/-- A track from `a` to `b` with at least two vertices consists of a track from `a` that misses `b`
and one more edge at `b`. -/
theorem IsTrackFrom.exists_without_last {H : SimpleGraph W} {q : List W} {a b : W}
    (h : IsTrackFrom H q a b) (h2 : 2 ≤ q.length) :
    ∃ (x : W) (Q : List W), IsTrackFrom H Q a x ∧ Q.length + 1 = q.length ∧
      (∀ z ∈ Q, z ∈ q ∧ z ≠ b) ∧ trackEdges q = insert s(b, x) (trackEdges Q) := by
  have hr := h.reverse
  rw [← List.length_reverse (as := q)] at h2 ⊢
  rw [← trackEdges_reverse q]
  simp only [← List.mem_reverse (as := q)]
  match q.reverse, hr, h2 with
  | c :: x :: l, hr, _ =>
    obtain rfl : c = b := Option.some.inj hr.head?_eq
    exact ⟨x, (x :: l).reverse, hr.tail.reverse, by simp,
      fun z hz => ⟨List.mem_cons_of_mem _ (List.mem_reverse.mp hz), fun hc =>
        (List.nodup_cons.mp hr.nodup).1 (hc ▸ List.mem_reverse.mp hz)⟩,
      by rw [trackEdges_cons_cons, trackEdges_reverse]⟩

/-- A branch read backwards is a branch. -/
theorem IsBranch.reverse {H : SimpleGraph W} {q : List W} (hq : IsBranch H q) :
    IsBranch H q.reverse := by
  refine ⟨isTrackList_reverse hq.isTrackList, ?_, ?_⟩
  · intro v hv
    exact hq.notMem_branchVertices v (mem_interior_reverse.mp hv)
  · intro q' hq' hq'' hsub hmem
    rw [trackEdges_reverse]
    refine hq.maximal q' hq' hq'' ?_ fun v hv => hmem v (List.mem_reverse.mpr hv)
    rwa [trackEdges_reverse] at hsub

end PaperLib.PerfectGraph
