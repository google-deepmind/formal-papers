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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityForm
import Mathlib.Tactic.TypeStar

/-!
# Complete vertices see the interior

Let `P` be an odd path and `X` an anticonnected set in a Berge graph. Suppose the ends of `P` are
`X`-complete and no edge of `P` is. Then every `X`-complete vertex has a neighbour in the interior
of `P`. This follows from the Roussel–Rubio lemma.

## Main results

* `completeEdge_parity_or_exists_interior_adj`: the complete edges have the parity of the length, or
  every complete vertex sees the interior
* `exists_interior_adj_of_vertexComplete`: every complete vertex sees the interior
* `exists_interior_adj_of_odd_path`: the case where no internal vertex is complete
* `even_pathLength_of_no_interior_adj`: the path is even when a complete vertex misses the interior
* `exists_vertexComplete_interior_of_no_interior_adj`: an odd path has a complete internal vertex
  when a complete vertex misses the interior
* `exists_vertexComplete_ne_last`: a complete vertex on an even path other than its last vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 2.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, let `X` be anticonnected, and let `p` be a path with `X`-complete ends. Then
the number of `X`-complete edges of `p` has the same parity as the length of `p`, or `p` has odd
length and every `X`-complete vertex is outside the interior of `p` and has a neighbour there. -/
theorem completeEdge_parity_or_exists_interior_adj [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V} (hX : AnticonnectedSet G X) {p : List V} {a b : V} (hp : IsPathFrom G p a b)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) :
    (listCompleteEdges G X p).ncard % 2 = pathLength p % 2 ∨ (Odd (pathLength p) ∧
      ∀ z, VertexComplete G z X → z ∉ interior p ∧ ∃ w ∈ interior p, G.Adj z w) := by
  rw [← hp.isPathList.ncard_edgeCompleteIndices]
  refine (completeEdge_parity_or_leap_or_antipath hG hX hp ha hb).imp_right ?_
  have hlen := hp.isPathList.length_eq_pathLength_add_one
  rintro (⟨hodd, h5, x, hx, y, hy, hleap⟩ | ⟨h3, c, d, hcd, q, hq, hqodd, hqint⟩)
  · refine ⟨hodd, fun z hz => ⟨fun hzp => ?_, ?_⟩⟩
    · -- no internal vertex sees both vertices of the leap
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp hzp
      obtain ⟨-, -, -, -, hxp, hyp⟩ := hleap
      have := (hxp k hk).mp (hz x hx).symm
      have := (hyp k hk).mp (hz y hy).symm
      omega
    · -- `z` sees both ends of the odd path through the leap, so it has a neighbour inside
      obtain ⟨w, hw, hzw⟩ := exists_adj_interior_of_odd_pathLength hG
        hleap.isPathFrom hleap.not_adj (hz x hx) (hz y hy) (by rwa [hleap.pathLength_eq])
      rw [interior_cons_append_singleton] at hw
      exact ⟨w, hw, hzw⟩
  · -- both ends of the odd antipath have a nonneighbour in `X`, and `z` sees one of the ends
    have hadj := hp.isPathList.adj_of_interior_eq_pair hcd
    have h3q := hq.three_le_length_of_adj hadj
    refine ⟨h3 ▸ ⟨1, rfl⟩, fun z hz => ?_⟩
    have hzc : z ≠ c := by
      rintro rfl
      obtain ⟨x, hx, hzx⟩ := hq.isPathFrom.exists_interior_adj_head h3q
      exact hzx.2 (hz x (hqint x hx))
    have hzd : z ≠ d := by
      rintro rfl
      obtain ⟨x, hx, hzx⟩ := hq.isPathFrom.exists_interior_adj_last h3q
      exact hzx.2 (hz x (hqint x hx))
    refine ⟨by simp [hcd, hzc, hzd], ?_⟩
    by_contra! hcon
    exact Nat.not_even_iff_odd.mpr hqodd (even_pathLength_of_witness hG hadj hz
      (hcon c (by simp [hcd])) (hcon d (by simp [hcd])) hq hqint)

/-- Let `G` be Berge, let `X` be anticonnected, and let `P` be a path of odd length from `p₁` to
`pₙ` such that `p₁` and `pₙ` are `X`-complete, and no edge of `P` is `X`-complete. Then every
`X`-complete vertex of `G` has a neighbour in the interior of `P`. This is statement 2.2 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_interior_adj_of_vertexComplete [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {X : Set V} (hX : AnticonnectedSet G X) {p : List V} {p₁ pn : V} (hp : IsPathFrom G p p₁ pn)
    (hodd : Odd (pathLength p)) (hp₁ : VertexComplete G p₁ X) (hpn : VertexComplete G pn X)
    (hnoedge : ¬ ∃ u ∈ p, ∃ v ∈ p, EdgeComplete G X u v) {v : V} (hv : VertexComplete G v X) :
    ∃ w ∈ interior p, G.Adj v w := by
  refine (((completeEdge_parity_or_exists_interior_adj hG hX hp hp₁ hpn).resolve_left
    fun h => ?_).2 v hv).2
  rw [listCompleteEdges_eq_empty fun u hu w hw hE => hnoedge ⟨u, hu, w, hw, hE⟩, Set.ncard_empty,
    Nat.odd_iff.mp hodd] at h
  omega

/-- Let `G` be Berge, let `p` be an induced path of odd length at least three from `a` to `b`, and
let `X` be anticonnected. Suppose `a` and `b` are `X`-complete, and no internal vertex of `p` is
`X`-complete. Then every `X`-complete vertex has a neighbour in the interior of `p`. -/
theorem exists_interior_adj_of_odd_path [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p))
    (h2 : 2 ≤ pathLength p) {X : Set V} (hX : AnticonnectedSet G X)
    (hpX : ∀ w ∈ interior p, ¬ VertexComplete G w X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) {z : V} (hz : VertexComplete G z X) :
    ∃ w ∈ interior p, G.Adj z w :=
  exists_interior_adj_of_vertexComplete hG hX hp hodd ha hb
    (hp.no_completeEdge_of_interior (hp.not_adj_of_two_le_pathLength h2) hpX) hz

/-- Let `G` be Berge, let `p` be an induced path of length at least two from `a` to `b`, and let `X`
be anticonnected. Suppose `a` and `b` are `X`-complete, and no internal vertex of `p` is
`X`-complete. If some `X`-complete vertex has no neighbour in the interior of `p`, then `p` has even
length. -/
theorem even_pathLength_of_no_interior_adj [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {p : List V} {a b : V} (hp : IsPathFrom G p a b) (h2 : 2 ≤ pathLength p) {X : Set V}
    (hX : AnticonnectedSet G X) (hpX : ∀ w ∈ interior p, ¬ VertexComplete G w X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) {z : V} (hz : VertexComplete G z X)
    (hzp : ∀ w ∈ interior p, ¬ G.Adj z w) : Even (pathLength p) := by
  by_contra hodd
  obtain ⟨w, hw, hzw⟩ := exists_interior_adj_of_odd_path hG hp (Nat.not_even_iff_odd.mp hodd) h2 hX
    hpX ha hb hz
  exact hzp w hw hzw

/-- Let `G` be Berge, let `p` be an induced path of odd length at least three from `a` to `b`, and
let `X` be anticonnected. Suppose `a` and `b` are `X`-complete, and some `X`-complete vertex has no
neighbour in the interior of `p`. Then some internal vertex of `p` is `X`-complete. -/
theorem exists_vertexComplete_interior_of_no_interior_adj [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {p : List V} {a b : V} (hp : IsPathFrom G p a b) (hodd : Odd (pathLength p))
    (h2 : 2 ≤ pathLength p) {X : Set V} (hX : AnticonnectedSet G X)
    (ha : VertexComplete G a X) (hb : VertexComplete G b X) {z : V} (hz : VertexComplete G z X)
    (hzp : ∀ w ∈ interior p, ¬ G.Adj z w) : ∃ w ∈ interior p, VertexComplete G w X := by
  by_contra! h
  exact Nat.not_even_iff_odd.mpr hodd
    (even_pathLength_of_no_interior_adj hG hp h2 hX h ha hb hz hzp)

/-- In a Berge graph, let `P` be a path of even length at least two from `n` to `m`, and let `X` be
an anticonnected set to which `m` is complete. Let `r` and `z` be `X`-complete vertices such that
`n` is the only neighbour of `r` on `P` and `m` is the only neighbour of `z` on `P`. Then some
vertex of `P` other than `m` is `X`-complete. Indeed `P` with `r` put in front is an odd path, and
`z` has no neighbour in its interior. -/
theorem exists_vertexComplete_ne_last [Finite V] {G : SimpleGraph V} (hG : IsBerge G) {X : Set V}
    (hX : AnticonnectedSet G X) {r n m z : V} {P : List V} (hP : IsPathFrom G P n m)
    (h2 : 2 ≤ pathLength P) (heven : Even (pathLength P)) (hr : SeesOnly G P n r)
    (hz : ∀ u ∈ P, (G.Adj z u ↔ u = m))
    (hrX : VertexComplete G r X) (hmX : VertexComplete G m X) (hzX : VertexComplete G z X) :
    ∃ u ∈ P, u ≠ m ∧ VertexComplete G u X := by
  have hQ : IsPathFrom G (r :: P) r m := hP.cons_of_seesOnly hr
  have hlen : pathLength (r :: P) = pathLength P + 1 := by
    rw [pathLength_cons, hP.isPathList.length_eq_pathLength_add_one]
  have hint : ∀ w ∈ interior (r :: P), w ∈ P ∧ w ≠ m := fun w hw =>
    let ⟨hw, hwr, hwm⟩ := hQ.mem_interior_iff.mp hw
    ⟨(List.mem_cons.mp hw).resolve_left hwr, hwm⟩
  obtain ⟨w, hw, hwX⟩ := exists_vertexComplete_interior_of_no_interior_adj hG hQ
    (hlen ▸ heven.add_one) (by omega) hX hrX hmX hzX
    fun w hw h => (hint w hw).2 ((hz w (hint w hw).1).mp h)
  exact ⟨w, (hint w hw).1, (hint w hw).2, hwX⟩

end PaperLib.PerfectGraph
