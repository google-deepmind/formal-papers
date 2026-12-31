/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EdgeClasses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.K33Iso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# The odd case of statement 6.1

Let `X`, `X₁` and `X₂` be the three classes of edges of a bipartite subdivision `H` of a 3-connected
graph `J`. When the antipath of statement 6.1 is odd, two more facts hold: no four-cycle through a
branch-vertex has two edges in `X` and one edge in each of `X₁` and `X₂`, and every edge of `X`
meets one of `e₁` and `e₂` when `e₁` in `X₁` and `e₂` in `X₂` meet. This file finds all such
subdivisions.

Let `u` be a vertex of `J` with two tracks to `v` and `w` that do not start in `X`. The second fact
says that every track that starts in `X` starts near `u`, `v` or `w`. If `t` is another neighbour
of `u`, then only one track from `t` starts in `X`, so `t` also has two tracks that do not start in
`X`. If one of the tracks at such vertices is long, then `J` is `K₄` and four tracks of length one
form a square. Otherwise the argument passes from `u` to its neighbours, and `J` is `K₃,₃`.

## Main results

* `OddClasses.shape`: `J` is `K₄` with a square of tracks of length one, or `J` is `K₃,₃`, all
  tracks have length one, and each of the three classes is a perfect matching

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
  {X X₁ X₂ : Set (Sym2 W)} {b v u w t p q : U}

/-- The odd case without the squares of `OddClasses.isSquare_of_startsIn`. If a vertex `u` has two
tracks that do not start in `X`, then a track from `u` to `t` that starts in `X` has length one, and
no other track from `t` starts in `X`. -/
private structure MatchedClasses (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W)
    (T : U → U → List W) (X X₁ X₂ : Set (Sym2 W)) : Prop extends OddClasses J H ι T X X₁ X₂ where
  matched {u v w t : U} : IsSplit J ι T X u v w → StartsIn J ι T X u t →
    pathLength (T u t) = 1 ∧ ∀ s, StartsIn J ι T X t s → s = u

/-- The odd case in which, in addition, all tracks have length one at a vertex with two tracks that
do not start in `X`. -/
private structure ShortClasses (J : SimpleGraph U) (H : SimpleGraph W) (ι : U → W)
    (T : U → U → List W) (X X₁ X₂ : Set (Sym2 W)) : Prop
    extends MatchedClasses J H ι T X X₁ X₂ where
  length_eq_one {u v w : U} : IsSplit J ι T X u v w → pathLength (T u v) = 1

namespace OddClasses

/-- The sets `X₁` and `X₂` can be exchanged. -/
theorem symm (h : OddClasses J H ι T X X₁ X₂) : OddClasses J H ι T X X₂ X₁ :=
  ⟨h.toEdgeClasses.symm, fun u x y z hx hz hxy hyz => h.no_four_cycle u z y x hz hx
    (Sym2.eq_swap ▸ hyz) (Sym2.eq_swap ▸ hxy),
    fun e₁ h₁ e₂ h₂ hm e he =>
      (h.meets e₂ h₂ e₁ h₁ (fun hd => hm fun z hz => hd z hz.symm) e he).symm⟩

variable [Finite U]

/-- Let the tracks from `u` to `v` and to `w` not start in `X`. Then every edge of `X` meets the
first edge of one of these two tracks. -/
private theorem meetEdges_or (h : OddClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    {e : Sym2 W} (he : e ∈ X) :
    MeetEdges e (startEdge ι T u v) ∨ MeetEdges e (startEdge ι T u w) := by
  have hm : ∀ {v w}, MeetEdges (startEdge ι T u v) (startEdge ι T u w) :=
    fun hd => hd (ι u) ⟨mem_startEdge, mem_startEdge⟩
  rcases h.split_of_compl hu with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  exacts [h.meets _ h₁.2 _ h₂.2 hm e he, (h.meets _ h₁.2 _ h₂.2 hm e he).symm]

/-- Let the tracks from `u` to `v` and to `w` not start in `X`. Then the first edge of a track from
another vertex `p` that starts in `X` meets the first edge of one of these two tracks. -/
private theorem near (h : OddClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (hpq : StartsIn J ι T X p q) (hpu : p ≠ u) :
    StartsMeet T p q u v ∨ StartsMeet T p q u w :=
  (h.meetEdges_or hu hpq.2).imp (h.witness.startsMeet_of_meetEdges hu.left.1 hpq.1 hpu)
    (h.witness.startsMeet_of_meetEdges hu.right.1 hpq.1 hpu)

/-- Four tracks of length one between `u, t` and `v, w` cannot start in `X` at `t` and outside `X`
at `u`. -/
private theorem no_square (h : OddClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (htv : StartsIn J ι T X t v) (htw : StartsIn J ι T X t w) (h₁ : pathLength (T u v) = 1)
    (h₂ : pathLength (T u w) = 1) (h₃ : pathLength (T t v) = 1) (h₄ : pathLength (T t w) = 1) :
    False := by
  have e₁ := h.witness.startEdge_eq_of_length_one hu.left.1 h₁
  have e₂ := h.witness.startEdge_eq_of_length_one hu.right.1 h₂
  have e₃ := h.witness.startEdge_eq_of_length_one htv.1 h₃
  have e₄ := h.witness.startEdge_eq_of_length_one htw.1 h₄
  rcases h.split_of_compl hu with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · exact h.no_four_cycle u (ι v) (ι t) (ι w) (e₁ ▸ h₁.2) (e₂ ▸ h₂.2)
      (Sym2.eq_swap ▸ e₃ ▸ htv.2) (e₄ ▸ htw.2)
  · exact h.no_four_cycle u (ι w) (ι t) (ι v) (e₂ ▸ h₁.2) (e₁ ▸ h₂.2)
      (Sym2.eq_swap ▸ e₄ ▸ htw.2) (e₃ ▸ htv.2)

/-- Suppose that the tracks from `u` to `v` and `w` do not start in `X`, and that the track from `u`
to `t` does. Then only one track from `t` starts in `X`. It has length one and ends in `u`, `v` or
`w`. -/
private theorem exists_unique_startsIn (h : OddClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (ht : StartsIn J ι T X u t) :
    ∃ s, (s = u ∨ (s = v ∧ pathLength (T u v) = 1) ∨ (s = w ∧ pathLength (T u w) = 1)) ∧
      pathLength (T t s) = 1 ∧ StartsIn J ι T X t s ∧ ∀ s', StartsIn J ι T X t s' → s' = s := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  obtain ⟨s, hs⟩ := h.exists_startsIn t
  have key : ∀ s, StartsIn J ι T X t s → pathLength (T t s) = 1 ∧ (s = u ∨
      (s = v ∧ pathLength (T u v) = 1) ∨ (s = w ∧ pathLength (T u w) = 1)) := fun s hs => by
    have := h.near hu hs ht.1.ne'
    grind [StartsMeet]
  have h4 := h.no_square hu (t := t)
  refine ⟨s, (key s hs).2, (key s hs).1, hs, fun s' hs' => ?_⟩
  have := key s hs
  have := key s' hs'
  grind

/-- Suppose that the tracks from `u` to `v` and `w` do not start in `X`, and that the tracks from
`u` to `t` and from `t` to `v` do. Then all lengths between `u, t` and `v, w` are one, and the track
from `u` to `t` has length two. -/
private theorem lengths_of_startsIn (h : OddClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (ht : StartsIn J ι T X u t) (htv : StartsIn J ι T X t v) :
    pathLength (T u t) = 2 ∧ pathLength (T u v) = 1 ∧ pathLength (T u w) = 1 ∧
      pathLength (T t v) = 1 ∧ pathLength (T t w) = 1 ∧ IsSplit J ι T X t u w ∧
      ∀ s, StartsIn J ι T X t s → s = v := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  obtain ⟨s, hs, hts, -, huniq⟩ := h.exists_unique_startsIn hu ht
  obtain rfl := huniq v htv
  obtain ⟨y, z, htt⟩ := h.exists_split_of_unique huniq
  obtain ⟨r, hr⟩ := h.exists_startsIn w
  have h₁ := h.near htt ht ht.1.ne
  have h₂ := h.near hu hr hu.right.1.ne'
  have h₃ := h.near htt hr (by grind)
  have h1 : pathLength (T u t) = 2 ∧ (u = y ∨ u = z) := by grind [StartsMeet]
  have h2 : pathLength (T t w) = 1 ∧ (w = y ∨ w = z) ∧ pathLength (T u w) = 1 := by
    grind [StartsMeet]
  have htu : IsSplit J ι T X t u w := ⟨by grind, by grind, hu.right.1.ne⟩
  grind

/-- In the situation of `lengths_of_startsIn` the vertices `u, v, t, w` form a square of tracks of
length one, and the two other tracks have length two. -/
private theorem isSquare_of_startsIn (h : OddClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (ht : StartsIn J ι T X u t) (htv : StartsIn J ι T X t v) :
    IsSquare T u v t w ∧ pathLength (T u t) = 2 ∧ pathLength (T v w) = 2 := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  obtain ⟨hut2, huv1, huw1, htv1, htw1, htt, huniq⟩ := h.lengths_of_startsIn hu ht htv
  have hcov := h.threeConnected.cover_of_adj (x := u) (y := t) (p := v) (q := w)
    hu.left.1.ne hu.right.1.ne (fun q hq => by
      by_contra hne
      have := h.near htt (h.startsIn_of_ne hu hq (by tauto) (by tauto)) ht.1.ne
      grind [StartsMeet])
    (fun q hq => by
      by_contra hne
      have := huniq q (h.startsIn_of_ne htt hq (by grind) (by grind))
      grind)
  obtain ⟨q, hq, hqu, hqt⟩ := h.threeConnected.exists_adj_ne_ne v u t
  obtain rfl : w = q := by have := hcov q; grind
  obtain ⟨r, hr⟩ := h.exists_startsIn w
  obtain rfl : r = v := by have := hcov r; grind
  have hvw' : StartsIn J ι T Xᶜ r w := (startsIn_or_compl hq).resolve_left fun hX => by
    have := h.near htt hX htv.1.ne'
    grind [StartsMeet]
  have hlen : pathLength (T r w) = 2 := by
    have := h.near ⟨h.startsIn_comm hu.left huv1, hvw', hqu.symm⟩ hr hq.ne'
    grind [StartsMeet]
  exact ⟨⟨by grind, fun z => by have := hcov z; tauto, by grind, by grind, by grind, by grind⟩,
    hut2, hlen⟩

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `OddClasses`. Let `b` be a vertex whose tracks
to `u` and `w` do not start in `X`. Then a track from `u` to a vertex `t` other than `b` and `w` has
no edge in `X` if it does not start in `X`. -/
theorem disjoint_trackEdges (h : OddClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b u w)
    (ht : StartsIn J ι T Xᶜ u t) (htb : t ≠ b) (htw : t ≠ w) : Disjoint X (trackEdges (T u t)) := by
  refine Set.disjoint_left.mpr fun e he het => ?_
  have hoff : ∀ {p q z}, J.Adj p q → s(u, t) ≠ s(p, q) → z ∈ e → z ∈ startEdge ι T p q →
      ∃ r, z = ι r ∧ (r = u ∨ r = t) ∧ (r = p ∨ r = q) := fun hpq hne hz hz' =>
    h.witness.eq_end_of_mem_two_tracks ht.1 hpq hne (ends_mem_of_mem_trackEdges het hz)
      (ends_mem_of_mem_trackEdges (h.witness.startEdge_mem_trackEdges hpq) hz')
  have hne := ht.1.ne
  rcases h.meetEdges_or hb he with hm | hm <;>
    simp only [MeetEdges, DisjointEdges, not_forall, not_not] at hm <;>
    obtain ⟨z, hz, hz'⟩ := hm
  · obtain ⟨r, rfl, h₁, h₂⟩ := hoff hb.left.1 (by grind) hz hz'
    obtain rfl : r = u := by grind
    exact ht.2 (h.witness.eq_startEdge_of_mem ht.1 het hz ▸ he)
  · obtain ⟨r, rfl, h₁, h₂⟩ := hoff hb.right.1 (by grind) hz hz'
    grind

end OddClasses

namespace MatchedClasses

variable [Finite U]

/-- Suppose that `u` has two tracks that do not start in `X`, one of length one to `v` and a longer
one to `w`. Then `u, v, w` and the end `t` of a track that starts in `X` form a square of tracks of
length one, and the two other tracks have no edge in `X`. -/
private theorem isSquare_of_long (h : MatchedClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (ht : StartsIn J ι T X u t) (h1 : pathLength (T u v) = 1) (h2 : pathLength (T u w) ≠ 1) :
    IsSquare T u v w t ∧ Disjoint X (trackEdges (T u w) ∪ trackEdges (T v t)) := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  -- a track from `w` that starts in `X` is a single edge to `v`, or has length two and ends in `u`
  have hr : ∀ r, StartsIn J ι T X w r →
      r = v ∧ pathLength (T w r) = 1 ∨ r = u ∧ pathLength (T w u) = 2 := fun r hr => by
    have := h.near hu hr hu.right.1.ne'
    grind [StartsMeet]
  -- it does not end in `u`, as this gives a four-cycle in `H` or a matched track of length two
  have hn : ¬ StartsIn J ι T X w u := fun hwu => by
    have hwu2 : pathLength (T w u) = 2 := by have := hr u hwu; have := hu.left.1.ne; grind
    by_cases hwv : StartsIn J ι T X w v
    · obtain ⟨m, hm, hm'⟩ := h.witness.exists_middle_of_length_two hu.right.1 (by grind)
      have e₁ := h.witness.startEdge_eq_of_length_one hu.left.1 h1
      have e₂ := h.witness.startEdge_eq_of_length_one hwv.1 (by
        have := hr v hwv
        have := hu.left.1.ne
        grind)
      have hX₁ := e₂ ▸ hwv.2
      have hX₂ := hm' ▸ hwu.2
      rcases h.split_of_compl hu with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
      · exact h.no_four_cycle u (ι v) (ι w) m (e₁ ▸ h₁.2) (hm ▸ h₂.2) (Sym2.eq_swap ▸ hX₁) hX₂
      · exact h.no_four_cycle u m (ι w) (ι v) (hm ▸ h₁.2) (e₁ ▸ h₂.2) (Sym2.eq_swap ▸ hX₂) hX₁
    · obtain ⟨y, z, hw⟩ := h.exists_split_of_unique (u := w) (t := u) (by grind)
      have := h.matched hw hwu
      grind
  -- so the tracks from `w` to `v`, from `u` to `t` and from `t` to `w` are single edges
  obtain ⟨r, hwv⟩ := h.exists_startsIn w
  obtain ⟨rfl, hwv1⟩ : r = v ∧ pathLength (T w r) = 1 := by have := hr r hwv; grind
  have huniq : ∀ s, StartsIn J ι T X w s → s = r := by grind
  obtain ⟨y, z, hw⟩ := h.exists_split_of_unique huniq
  have hrw := h.matched hw hwv
  have hut := h.matched hu ht
  obtain ⟨p, q, htt⟩ := h.exists_split_of_unique hut.2
  have htu := h.matched htt (h.startsIn_comm ht hut.1)
  have hvt : r ≠ t := by grind
  have htw : StartsIn J ι T Xᶜ t w ∧ pathLength (T t w) = 1 := by
    have := h.near htt (h.startsIn_comm hwv hwv1) hvt
    grind [StartsMeet]
  have hwt := h.startsIn_comm htw.1 htw.2
  have hwu := (startsIn_or_compl hu.right.1.symm).resolve_left hn
  clear hr hn hw htt
  -- the neighbours of `u` and of `w` are among the four vertices, so there are no others
  have hcov := h.threeConnected.cover_of_adj (x := u) (y := w) (p := r) (q := t)
    hu.left.1.ne ht.1.ne (fun s hs => by
      by_contra hne
      have := htu.2 s (h.startsIn_of_ne hu hs (by tauto) (by tauto))
      tauto)
    (fun s hs => by
      by_contra hne
      have := huniq s (h.startsIn_of_ne ⟨hwu, hwt, ht.1.ne⟩ hs (by tauto) (by tauto))
      tauto)
  -- the third neighbour of `r = v` is `t`, and the track to `t` does not start in `X`
  obtain ⟨x, hrx, hxu, hxw⟩ := h.threeConnected.exists_adj_ne_ne r u w
  obtain rfl : x = t := by have := hcov x; have := hrx.ne; grind
  have hrx' := (startsIn_or_compl hrx).resolve_left fun hX => hxw (hrw.2 x hX)
  have hru := h.startsIn_comm hu.left h1
  refine ⟨⟨by grind, fun z => by have := hcov z; tauto, by grind, by grind, by grind, by grind⟩,
    Set.disjoint_union_right.mpr ⟨?_, ?_⟩⟩
  · exact h.disjoint_trackEdges ⟨hru, hrx', ht.1.ne⟩ hu.right hu.ne.symm htw.1.1.ne'
  · exact h.disjoint_trackEdges hu hrx' ht.1.ne' htw.1.1.ne

end MatchedClasses

namespace ShortClasses

variable [Finite U]

/-- If the tracks from `u` to `v` and `w` do not start in `X` and the track to `t` does, then there
are two more vertices `p` and `q` that are joined to `t, v, w` in the same way. -/
private theorem k33_of_split (h : ShortClasses J H ι T X X₁ X₂) (hu : IsSplit J ι T X u v w)
    (ht : StartsIn J ι T X u t) :
    ∃ p q, IsSplit J ι T X t p q ∧ StartsIn J ι T X v p ∧ StartsIn J ι T X w q ∧
      StartsIn J ι T Xᶜ v q ∧ StartsIn J ι T Xᶜ w p ∧ (∀ s, StartsIn J ι T X v s → s = p) ∧
      ∀ s, StartsIn J ι T X w s → s = q := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  have hut := h.matched hu ht
  obtain ⟨p, q, htt⟩ := h.exists_split_of_unique hut.2
  have hu1 := h.length_eq_one hu
  have hu2 := h.length_eq_one hu.symm
  have ht1 := h.length_eq_one htt
  have ht2 := h.length_eq_one htt.symm
  have key : ∀ x, x = v ∨ x = w → ∀ s, StartsIn J ι T X x s → pathLength (T x s) = 1 ∧
      (s = p ∨ s = q) := fun x hx s hs => by
    have := h.near htt hs (by grind)
    grind [StartsMeet]
  obtain ⟨p', hvp⟩ := h.exists_startsIn v
  obtain ⟨q', hwq⟩ := h.exists_startsIn w
  have h4 : ∀ s, StartsIn J ι T X v s → ¬ StartsIn J ι T X w s := fun s h₁ h₂ => by
    have := key v (Or.inl rfl) s h₁
    have := key w (Or.inr rfl) s h₂
    exact h.no_square hu (h.startsIn_comm h₁ (by tauto)) (h.startsIn_comm h₂ (by tauto))
      hu1 hu2 (by grind) (by grind)
  have hvp1 := key v (Or.inl rfl)
  have hwq1 := key w (Or.inr rfl)
  have hpq' : p' ≠ q' := by rintro rfl; exact h4 _ hvp hwq
  have huv : ∀ s, StartsIn J ι T X v s → s = p' := fun s hs => by grind
  have huw : ∀ s, StartsIn J ι T X w s → s = q' := fun s hs => by grind
  refine ⟨p', q', ⟨by grind, by grind, hpq'⟩, hvp, hwq, ?_, ?_, huv, huw⟩
  · obtain ⟨y, z, hv⟩ := h.exists_split_of_unique huv
    have := h.near hv hwq hu.ne.symm
    grind [StartsMeet]
  · obtain ⟨y, z, hw⟩ := h.exists_split_of_unique huw
    have := h.near hw hvp hu.ne
    grind [StartsMeet]

/-- Under the conditions of `ShortClasses` the graph `J` is `K₃,₃`, and the three classes are
perfect matchings. -/
private theorem k33_of_short (h : ShortClasses J H ι T X X₁ X₂) :
    HasK33Matchings J ι T X X₁ X₂ := by
  obtain ⟨u, v, w, hv₁, hw₂⟩ : ∃ u v w, StartsIn J ι T X₁ u v ∧ StartsIn J ι T X₂ u w := by
    obtain ⟨u, v, w, hu⟩ := h.exists_split
    rcases h.split_of_compl hu with hvw' | hvw'
    exacts [⟨u, v, w, hvw'⟩, ⟨u, w, v, hvw'.symm⟩]
  have hu : IsSplit J ι T X u v w := ⟨h.compl_of_startsIn₁ hv₁, h.symm.compl_of_startsIn₁ hw₂,
    by rintro rfl; exact h.not_startsIn₁₂ hv₁ hw₂⟩
  obtain ⟨t, hut, htv, htw⟩ := h.threeConnected.exists_adj_ne_ne u v w
  have ht := h.startsIn_of_ne hu hut htv htw
  obtain ⟨p, q, htt, hvp, hwq, hvq, hwp, hvp1, hwq1⟩ := h.k33_of_split hu ht
  have hu1 := h.matched hu ht
  have hut := h.startsIn_comm ht hu1.1
  have hv : IsSplit J ι T X v u q :=
    ⟨h.startsIn_comm hu.left (h.length_eq_one hu), hvq, hut.ne_of_compl htt.right⟩
  have hw : IsSplit J ι T X w u p :=
    ⟨h.startsIn_comm hu.right (h.length_eq_one hu.symm), hwp, hut.ne_of_compl htt.left⟩
  have hp : IsSplit J ι T X p t w := ⟨h.startsIn_comm htt.left (h.length_eq_one htt),
    h.startsIn_comm hwp (h.length_eq_one hw.symm), htw⟩
  have hq : IsSplit J ι T X q t v := ⟨h.startsIn_comm htt.right (h.length_eq_one htt.symm),
    h.startsIn_comm hvq (h.length_eq_one hv.symm), htv⟩
  have hv1 := h.matched hv hvp
  have hw1 := h.matched hw hwq
  have ht1 := h.matched htt hut
  -- The remaining classes follow from the classes at `u`.
  have hvq₂ := h.startsIn₂_of_ne (h.startsIn_comm hv₁ (h.length_eq_one hu)) hvq hv.ne
  have hwp₁ := h.symm.startsIn₂_of_ne (h.startsIn_comm hw₂ (h.length_eq_one hu.symm)) hwp hw.ne
  have hpw₁ := h.startsIn_comm hwp₁ (h.length_eq_one hw.symm)
  have hqv₂ := h.startsIn_comm hvq₂ (h.length_eq_one hv.symm)
  have hpt₂ := h.startsIn₂_of_ne hpw₁ hp.left htw.symm
  have hqt₁ := h.symm.startsIn₂_of_ne hqv₂ hq.left htv.symm
  obtain ⟨g, hgr, hgc⟩ := exists_k33_iso (r := ![u, p, q]) (c := ![t, v, w]) h.threeConnected
    (fun i => by
      fin_cases i
      exacts [h.eq_of_adj hu ht1.2, fun z hz => by
        have := h.eq_of_adj hp hv1.2 z hz
        tauto, fun z hz => by
        have := h.eq_of_adj hq hw1.2 z hz
        tauto])
    fun j => by
      fin_cases j
      exacts [h.eq_of_adj htt hu1.2, fun z hz => by
        have := h.eq_of_adj hv hvp1 z hz
        tauto, fun z hz => by
        have := h.eq_of_adj hw hwq1 z hz
        tauto]
  refine ⟨g, fun i j => ?_⟩
  rw [hgr, hgc]
  fin_cases i <;> fin_cases j
  exacts [⟨hu1.1, ht⟩, ⟨h.length_eq_one hu, hv₁⟩, ⟨h.length_eq_one hu.symm, hw₂⟩,
    ⟨h.length_eq_one hp, hpt₂⟩, ⟨(h.length_comm hvp.1).trans hv1.1, h.startsIn_comm hvp hv1.1⟩,
    ⟨h.length_eq_one hp.symm, hpw₁⟩, ⟨h.length_eq_one hq, hqt₁⟩, ⟨h.length_eq_one hq.symm, hqv₂⟩,
    ⟨(h.length_comm hwq.1).trans hw1.1, h.startsIn_comm hwq hw1.1⟩]

end ShortClasses

namespace OddClasses

/-- If the sets of edges `X`, `X₁` and `X₂` satisfy `OddClasses`, there are two possibilities.
Either `J` is `K₄` with a square of tracks of length one, as in `HasPlainSquare`, or `J` is `K₃,₃`
and all tracks have length one. In the second case each of the three classes is a perfect matching,
as in `HasK33Matchings`. -/
theorem shape [Finite U] (h : OddClasses J H ι T X X₁ X₂) :
    HasPlainSquare T X ∨ HasK33Matchings J ι T X X₁ X₂ := by
  by_contra! hno
  obtain ⟨hno, hK⟩ := hno
  have hi : ∀ {u v w t}, IsSplit J ι T X u v w → StartsIn J ι T X u t →
      pathLength (T u t) = 1 ∧ ∀ s, StartsIn J ι T X t s → s = u := by
    intro u v w t hu ht
    obtain ⟨s, hs | ⟨rfl, -⟩ | ⟨rfl, -⟩, hts, hX, huniq⟩ := h.exists_unique_startsIn hu ht
    · exact ⟨(h.length_comm ht.1.symm).trans (hs ▸ hts), hs ▸ huniq⟩
    · obtain ⟨h₁, h₂⟩ := h.isSquare_of_startsIn hu ht hX
      exact (hno ⟨_, _, _, _, h₁, Or.inl h₂⟩).elim
    · obtain ⟨h₁, h₂⟩ := h.isSquare_of_startsIn hu.symm ht hX
      exact (hno ⟨_, _, _, _, h₁, Or.inl h₂⟩).elim
  refine hK (ShortClasses.k33_of_short ⟨⟨h, hi⟩, fun {u v w} hu => ?_⟩)
  by_contra h1
  obtain ⟨t, hut, htv, htw⟩ := h.threeConnected.exists_adj_ne_ne u v w
  have ht := h.startsIn_of_ne hu hut htv htw
  have h2 : pathLength (T u w) ≠ 1 := fun h2 => by
    obtain ⟨h₁, h₂⟩ := MatchedClasses.isSquare_of_long ⟨h, hi⟩ hu.symm ht h2 h1
    exact hno ⟨_, _, _, _, h₁, Or.inr h₂⟩
  have hvs : ∀ s, StartsIn J ι T X v s → s = u := fun s hs => by
    have := h.near hu hs hu.left.1.ne'
    grind [StartsMeet]
  obtain ⟨s, hs⟩ := h.exists_startsIn v
  obtain ⟨y, z, hv⟩ := h.exists_split_of_unique hvs
  exact h1 ((h.length_comm hu.left.1.symm).trans (hi hv (hvs s hs ▸ hs)).1)

end OddClasses

end PaperLib.PerfectGraph
