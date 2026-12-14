/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.RungReplacement.BranchDeletion
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# A rung has as many vertices as its track has edges

Under an appearance, the edges of a track of `H` become the vertices of a path of `G`, the rung. The
ordered rung `trackRung φ q` is a path with `trackLength q` vertices. This file shows that the
unordered rung `rungSet` is its vertex set, so any path with that vertex set also has `trackLength
q` vertices. It follows that an odd track has an even rung.

## Main results

* `rung_length_eq_trackLength`: the length of a rung
* `even_pathLength_of_odd_trackLength`: the parity of a rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Rewriting the *index* of a `getElem` is a motive error; this is the usable form. -/
private theorem gidx {W : Type*} (q : List W) {a b : ℕ} (h : a = b)
    (ha : a < q.length) (hb : b < q.length) : q[a]'ha = q[b]'hb := by
  subst h; rfl

/-- A path with two distinct ends has at least two vertices. This repeats
`two_le_length_of_ends_ne`. -/
theorem two_le_length_of_isPathFrom_of_ne {V : Type*} {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) (huv : u ≠ v) : 2 ≤ p.length := by
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  by_contra hcon
  have h1 : p.length = 1 := by omega
  have h0 := getElem_zero_of_head? hp.head?_eq hpos
  have hl := getElem_last_of_getLast? hp.getLast?_eq hpos
  exact huv (((gidx p (show (0 : ℕ) = p.length - 1 by omega) hpos (by omega)).symm.trans
    h0).symm.trans hl)

/-- The vertex set of a list without repeats has as many elements as the list. -/
private theorem ncard_setOf_mem {α : Type*} (l : List α) (h : l.Nodup) :
    {x : α | x ∈ l}.ncard = l.length := by
  classical
  have hset : {x : α | x ∈ l} = (↑l.toFinset : Set α) := by ext x; simp
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup h]

/-- The unordered rung of a track is the vertex set of its ordered rung. -/
theorem rungSet_eq_trackRung {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V}
    (φ : H.lineGraph ≃g G.induce K) (q : List W) (hq : IsTrackList H q) :
    rungSet G H K φ q = {x : V | x ∈ trackRung φ q hq} := by
  have hlen : (trackRung φ q hq).length = q.length - 1 := by
    rw [trackRung_length]; rfl
  ext x
  constructor
  · rintro ⟨e, he, ⟨i, hi, rfl⟩, rfl⟩
    have hidx : i < (trackRung φ q hq).length := by rw [hlen]; omega
    have hget := trackRung_getElem φ q hq i hidx hi he
    rw [← hget]
    exact List.getElem_mem _
  · intro hx
    obtain ⟨i, hidx, hxi⟩ := List.mem_iff_getElem.mp hx
    have hi : i + 1 < q.length := by rw [hlen] at hidx; omega
    have he : s(q[i]'(by omega), q[i + 1]'hi) ∈ H.edgeSet :=
      trackEdge_mem_edgeSet hq i hi
    refine ⟨s(q[i]'(by omega), q[i + 1]'hi), he, ⟨i, hi, rfl⟩, ?_⟩
    rw [← hxi]
    exact trackRung_getElem φ q hq i hidx hi he

/-- **The length dictionary.**  A path of `G` whose vertex set is the rung of a track `q` has
exactly `trackLength q` vertices. -/
theorem rung_length_eq_trackLength {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    (q : List W) (hq : IsTrackList H q) (hlen : 1 ≤ trackLength q)
    (R : List V) (hR : IsPathList G R) (hRset : {x : V | x ∈ R} = rungSet G H K φ q) :
    R.length = trackLength q := by
  have h1 : {x : V | x ∈ R} = {x : V | x ∈ trackRung φ q hq} :=
    hRset.trans (rungSet_eq_trackRung φ q hq)
  have hnd : (trackRung φ q hq).Nodup :=
    (trackRung_isPathList φ q hq hlen).2.1
  have hcard := congrArg Set.ncard h1
  rw [ncard_setOf_mem R hR.nodup, ncard_setOf_mem _ hnd,
    trackRung_length] at hcard
  exact hcard

/-- The same statement as a parity dictionary: an odd branch has an even rung. -/
theorem even_pathLength_of_odd_trackLength {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {K : Set V} (φ : H.lineGraph ≃g G.induce K)
    (q : List W) (hq : IsTrackList H q) (hodd : Odd (trackLength q))
    (R : List V) (hR : IsPathList G R) (hRset : {x : V | x ∈ R} = rungSet G H K φ q) :
    Even (pathLength R) := by
  have h1 : 1 ≤ trackLength q := by
    rcases hodd with ⟨k, hk⟩; omega
  have hL := rung_length_eq_trackLength φ q hq h1 R hR hRset
  obtain ⟨k, hk⟩ := hodd
  refine ⟨k, ?_⟩
  simp only [pathLength, hL, hk]
  omega

end PaperLib.PerfectGraph
