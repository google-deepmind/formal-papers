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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Tracks that start outside `X` in the even case

This file applies the facts on even tracks to the tracks `T u v` of the subdivision. Let `b` be a
vertex of `J` with two tracks to `v₁` and `v₂` that do not start in `X`, and let the track from `b`
to `t` start in `X`. If the edge of `X` at `v₂` is not next to the edge of `X` at `b`, then the
track from `b` to `v₁` has no edge in `X`, with one exception. In the exception the track from `v₂`
to `v₁` is a single edge in `X`.

## Main results

* `EvenClasses.eq_or_eq_of_two_single`: which tracks start in `X` when two tracks of length one at a
  vertex do not
* `EvenClasses.disjoint_trackEdges`: a track with no edge in `X`
* `EvenClasses.startsMeet_of_arms`: the tracks in `X` at `v₁` and `v₂` meet
* `EvenClasses.length_eq_two`: the length of the track in the exceptional case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
  {X X₁ X₂ S : Set (Sym2 W)} {b p q r s t u v s₁ s₂ v₁ v₂ : U}

/-- The ends of the first edge of a track lie on the track. -/
private theorem mem_track_of_mem_startEdge (hS : SubdivWitness J H ι T) (huv : J.Adj u v) {a : W}
    (ha : a ∈ startEdge ι T u v) : a ∈ T u v :=
  ends_mem_of_mem_trackEdges (hS.startEdge_mem_trackEdges huv) ha

/-- Two tracks from the same vertex meet only in the image of this vertex. -/
private theorem eq_of_mem_two_tracks (hS : SubdivWitness J H ι T) (hp : J.Adj b p) (hq : J.Adj b q)
    (hpq : p ≠ q) {a : W} (ha : a ∈ T b p) (ha' : a ∈ T b q) : a = ι b := by
  obtain ⟨r, rfl, h₁, h₂⟩ := hS.eq_end_of_mem_two_tracks hp hq (hpq ∘ Sym2.congr_right.mp) ha ha'
  grind

namespace EvenClasses

/-- The first edges of a track that starts in `X₁` and of a track that starts in `X₂` meet. -/
private theorem startsMeet (h : EvenClasses J H ι T X X₁ X₂) (hv : StartsIn J ι T X₁ p q)
    (hw : StartsIn J ι T X₂ u v) (hpu : p ≠ u) : StartsMeet T p q u v :=
  h.witness.startsMeet_of_meetEdges hw.1 hv.1 hpu (h.meets _ hv.2 _ hw.2)

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Suppose that the tracks from `b`
to `v₁` and `v₂` and those from `p` to `q` and `r` do not start in `X`. Then one of the two first
edges at `p` meets the first edge of the track from `b` to `v₂`. -/
theorem startsMeet_or [Finite U] (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (hp : IsSplit J ι T X p q r) (hpb : p ≠ b) :
    StartsMeet T p q b v₂ ∨ StartsMeet T p r b v₂ := by
  rcases h.split_of_compl hb with ⟨-, hv⟩ | ⟨-, hv⟩ <;>
    rcases h.split_of_compl hp with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  exacts [Or.inl (h.startsMeet h₁ hv hpb), Or.inr (h.startsMeet h₁ hv hpb),
    Or.inr (h.symm.startsMeet h₂ hv hpb), Or.inl (h.symm.startsMeet h₂ hv hpb)]

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Let the track from `u` to `v`
have even length and no edge in `S`. If tracks from `u` to `s` and from `v` to `t` start in `S` and
their first edges do not meet, then every edge of `S` contains `ι u` or `ι v`. -/
theorem mem_or_mem_of_even (h : EvenClasses J H ι T X X₁ X₂) (hS : S = X ∨ S = X ∪ X₁ ∨ S = X ∪ X₂)
    (huv : J.Adj u v) (heven : pathLength (T u v) % 2 = 0) (hSuv : Disjoint S (trackEdges (T u v)))
    (hs : StartsIn J ι T S u s) (ht : StartsIn J ι T S v t) (hst : ¬ StartsMeet T u s v t)
    {f : Sym2 W} (hf : f ∈ S) : ι u ∈ f ∨ ι v ∈ f := by
  have hsv : v ≠ s := by
    rintro rfl
    exact Set.disjoint_left.mp hSuv hs.2 (h.witness.startEdge_mem_trackEdges huv)
  have htu : u ≠ t := by
    rintro rfl
    exact Set.disjoint_left.mp hSuv ht.2 (h.witness.trackEdges_eq_of_sym2_eq huv Sym2.eq_swap ▸
      h.witness.startEdge_mem_trackEdges huv.symm)
  obtain ⟨a, ha, -, ha'⟩ := h.witness.exists_startEdge_eq hs.1
  obtain ⟨c, hc, -, hc'⟩ := h.witness.exists_startEdge_eq ht.1
  refine h.mem_or_mem hS (M := T u v) (a := a) (c := c) ⟨h.witness.track u v huv,
    Nat.even_iff.mpr heven, h.witness.inj.ne huv.ne, hSuv, Sym2.eq_swap ▸ ha ▸ hs.2, hc ▸ ht.2,
    ha' v huv hsv, ?_, ?_⟩ hf
  · simpa [h.witness.rev v u huv.symm] using hc' u huv.symm htu
  · rintro rfl
    exact hst (h.witness.startsMeet_of_meetEdges ht.1 hs.1 huv.ne fun hd =>
      hd a ⟨ha ▸ Sym2.mem_mk_right _ _, hc ▸ Sym2.mem_mk_right _ _⟩)

/-- Suppose that the tracks from `q` to `p` and `r` have length one and do not start in `X`. If
tracks from `p` and `r` start in `X` and their first edges do not meet, then every edge of `X`
contains `ι p` or `ι r`. -/
private theorem mem_or_mem_of_two_single (h : EvenClasses J H ι T X X₁ X₂)
    (hq : IsSplit J ι T X q p r) (hp1 : pathLength (T q p) = 1) (hr1 : pathLength (T q r) = 1)
    (hs : StartsIn J ι T X p s) (ht : StartsIn J ι T X r t) (hst : ¬ StartsMeet T p s r t)
    {f : Sym2 W} (hf : f ∈ X) : ι p ∈ f ∨ ι r ∈ f := by
  have hS := h.witness
  obtain ⟨a, ha, hpa, -⟩ := hS.exists_startEdge_eq hs.1
  obtain ⟨c, hc, hrc, -⟩ := hS.exists_startEdge_eq ht.1
  have hd : ∀ z, z ∈ startEdge ι T p s → z ∉ startEdge ι T r t := fun z hz hz' =>
    hst (hS.startsMeet_of_meetEdges ht.1 hs.1 hq.ne fun hd => hd z ⟨hz, hz'⟩)
  have e₁ := hS.startEdge_eq_of_length_one hq.left.1 hp1
  have e₂ := hS.startEdge_eq_of_length_one hq.right.1 hr1
  have hqp : H.Adj (ι q) (ι p) :=
    H.mem_edgeSet.mp (e₁ ▸ (hS.startEdge_mem_incidenceSet hq.left.1).1)
  have hqr : H.Adj (ι q) (ι r) :=
    H.mem_edgeSet.mp (e₂ ▸ (hS.startEdge_mem_incidenceSet hq.right.1).1)
  have haq : a ≠ ι q := by
    rintro rfl
    exact hq.left.2 (e₁ ▸ Sym2.eq_swap ▸ ha ▸ hs.2)
  have hcq : c ≠ ι q := by
    rintro rfl
    exact hq.right.2 (e₂ ▸ Sym2.eq_swap ▸ hc ▸ ht.2)
  have hapr : a ≠ ι r := fun h => hd a (ha ▸ Sym2.mem_mk_right _ _) (h ▸ mem_startEdge)
  have hcpr : c ≠ ι p := fun h => hd c (h ▸ mem_startEdge) (hc ▸ Sym2.mem_mk_right _ _)
  refine h.mem_or_mem (Or.inl rfl) (M := [ι p, ι q, ι r]) (a := a) (c := c)
    ⟨isTrackFrom_triple hqp.symm hqr (hS.inj.ne hq.ne), ⟨1, rfl⟩, hS.inj.ne hq.ne, ?_,
      Sym2.eq_swap ▸ ha ▸ hs.2, hc ▸ ht.2, by simp [hpa.ne', haq, hapr],
      by simp [hrc.ne', hcq, hcpr], ?_⟩ hf
  · rw [trackEdges_triple, Set.disjoint_insert_right, Set.disjoint_singleton_right, Sym2.eq_swap,
      ← e₁, ← e₂]
    exact ⟨hq.left.2, hq.right.2⟩
  · rintro rfl
    exact hd a (ha ▸ Sym2.mem_mk_right _ _) (hc ▸ Sym2.mem_mk_right _ _)

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Suppose that the tracks from `q`
to `p` and to `r` are single edges that are not in `X`, that tracks from `p` to `s` and from `r` to
`t` start in `X`, and that their first edges do not meet. Then every track that starts in `X` starts
at `p` or `r`, or it has length one and ends at `p` or `r`. -/
theorem eq_or_eq_of_two_single (h : EvenClasses J H ι T X X₁ X₂) (hq : IsSplit J ι T X q p r)
    (hp1 : pathLength (T q p) = 1) (hr1 : pathLength (T q r) = 1) (hs : StartsIn J ι T X p s)
    (ht : StartsIn J ι T X r t) (hst : ¬ StartsMeet T p s r t) (huv : StartsIn J ι T X u v) :
    (u = p ∨ u = r) ∨ (v = p ∨ v = r) ∧ pathLength (T u v) = 1 := by
  rcases h.mem_or_mem_of_two_single hq hp1 hr1 hs ht hst huv.2 with hm | hm <;>
    have := h.witness.eq_of_mem_startEdge huv.1 hm <;> tauto

/-- Suppose that the tracks from `b` to `v₁` and `v₂` do not start in `X`, that those from `b` to
`t` and from `v₂` to `s₂` do, and that the first edges of the last two do not meet. Let `P` be a
track from `ι b` that starts like the track to `v₁` and avoids the other three tracks. Then `P` has
no edge in `X`. -/
private theorem disjoint_arm (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (ht : StartsIn J ι T X b t) (hs₂ : StartsIn J ι T X v₂ s₂) (hst : ¬ StartsMeet T v₂ s₂ b t)
    {P : List W} {z : W} (hP : IsTrackFrom H P (ι b) z) (hPv : startEdge ι T b v₁ ∈ trackEdges P)
    (hPt : ∀ a ∈ P, a ∈ startEdge ι T b t → a = ι b)
    (hPv₂ : ∀ a ∈ P, a ∈ T b v₂ ∨ a ∈ startEdge ι T v₂ s₂ → a = ι b) :
    Disjoint X (trackEdges P) := by
  by_contra hPX
  have hS := h.witness
  obtain ⟨Q, y, hQ, hQs, hQv, hmem⟩ := hS.exists_track_through_startEdge hb.right.1 hs₂.1
  obtain ⟨a, ha, hba, ha'⟩ := hS.exists_startEdge_eq ht.1
  refine hb.right.2 (h.not_disjoint_arms (P₃ := [ι b, a]) hP hQ (isTrackFrom_pair hba)
    (fun z hz hz' => hPv₂ z hz (hmem z hz')) (fun z hz hz' => hPt z hz (ha ▸ by simpa using hz'))
    (fun z hz hz' => ?_) hPX ?_ ?_ hPv mem_startEdge hQv mem_startEdge hb.left.2)
  · refine (List.mem_pair.mp hz').resolve_right ?_
    rintro rfl
    rcases hmem z hz with hz | hz
    · exact ha' v₂ hb.right.1 (ht.ne_of_compl hb.right).symm hz
    · exact hst (hS.startsMeet_of_meetEdges ht.1 hs₂.1 hb.right.1.ne' fun hd =>
        hd z ⟨hz, ha ▸ Sym2.mem_mk_right _ _⟩)
  · exact Set.not_disjoint_iff.mpr ⟨_, hs₂.2, hQs⟩
  · exact Set.not_disjoint_iff.mpr ⟨_, ht.2, by rw [trackEdges_pair, ha]; rfl⟩

/-- A vertex of the track from `b` to `v₁` that lies on the first edge of a track from `v₂` is `ι
b`, or it is `ι v₁` and the second track is a single edge. -/
private theorem eq_of_mem_track_of_mem_start (h : EvenClasses J H ι T X X₁ X₂)
    (hb : IsSplit J ι T X b v₁ v₂) (hs₂ : J.Adj v₂ s₂) {a : W} (ha : a ∈ T b v₁)
    (ha' : a ∈ startEdge ι T v₂ s₂) :
    a = ι b ∨ a = ι v₁ ∧ s₂ = v₁ ∧ pathLength (T v₂ s₂) = 1 := by
  obtain ⟨r, rfl, hr, -⟩ := h.witness.eq_end_of_mem_two_tracks hb.left.1 hs₂
    (by have := hb.right.1.ne; grind) ha (mem_track_of_mem_startEdge h.witness hs₂ ha')
  have := h.witness.eq_of_mem_startEdge hs₂ ha'
  grind

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Suppose that the tracks from `b`
to `v₁` and `v₂` do not start in `X`, that those from `b` to `t` and from `v₂` to `s₂` do, and that
the first edges of the last two do not meet. Then the track from `b` to `v₁` has no edge in `X`,
unless the track from `v₂` to `s₂` is a single edge to `v₁`. -/
theorem disjoint_trackEdges (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (ht : StartsIn J ι T X b t) (hs₂ : StartsIn J ι T X v₂ s₂) (hst : ¬ StartsMeet T v₂ s₂ b t)
    (hs : ¬ (s₂ = v₁ ∧ pathLength (T v₂ s₂) = 1)) : Disjoint X (trackEdges (T b v₁)) := by
  have hS := h.witness
  refine h.disjoint_arm hb ht hs₂ hst (hS.track b v₁ hb.left.1)
    (hS.startEdge_mem_trackEdges hb.left.1) (fun a ha ha' => ?_) fun a ha ha' => ?_
  · exact eq_of_mem_two_tracks hS hb.left.1 ht.1 (ht.ne_of_compl hb.left).symm ha
      (mem_track_of_mem_startEdge hS ht.1 ha')
  · rcases ha' with ha' | ha'
    · exact eq_of_mem_two_tracks hS hb.left.1 hb.right.1 hb.ne ha ha'
    · exact (h.eq_of_mem_track_of_mem_start hb hs₂.1 ha ha').resolve_right (hs ·.2)

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Suppose that the tracks from `b`
to `v₁` and `v₂` do not start in `X`, and that tracks from `b`, `v₁` and `v₂` to `t`, `s₁` and `s₂`
do. If the first edges at `v₁` and `v₂` do not meet the one at `b`, then they meet each other. -/
theorem startsMeet_of_arms (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (ht : StartsIn J ι T X b t) (hs₁ : StartsIn J ι T X v₁ s₁) (hs₂ : StartsIn J ι T X v₂ s₂)
    (hst₁ : ¬ StartsMeet T v₁ s₁ b t) (hst₂ : ¬ StartsMeet T v₂ s₂ b t) :
    StartsMeet T v₁ s₁ v₂ s₂ := by
  by_contra hne
  have hS := h.witness
  have hd : ∀ z, z ∈ startEdge ι T v₁ s₁ → z ∉ startEdge ι T v₂ s₂ := fun z hz hz' =>
    hne (hS.startsMeet_of_meetEdges hs₂.1 hs₁.1 hb.ne fun hd => hd z ⟨hz, hz'⟩)
  obtain ⟨P, y, hP, hPs, hPv, hmem⟩ := hS.exists_track_through_startEdge hb.left.1 hs₁.1
  refine Set.disjoint_left.mp (h.disjoint_arm hb ht hs₂ hst₂ hP hPv (fun a ha ha' => ?_)
    fun a ha ha' => ?_) hs₁.2 hPs
  · rcases hmem a ha with ha | ha
    · exact eq_of_mem_two_tracks hS hb.left.1 ht.1 (ht.ne_of_compl hb.left).symm ha
        (mem_track_of_mem_startEdge hS ht.1 ha')
    · exact (hst₁ (hS.startsMeet_of_meetEdges ht.1 hs₁.1 hb.left.1.ne' fun hd =>
        hd a ⟨ha, ha'⟩)).elim
  · rcases hmem a ha with ha | ha <;> rcases ha' with ha' | ha'
    · exact eq_of_mem_two_tracks hS hb.left.1 hb.right.1 hb.ne ha ha'
    · refine (h.eq_of_mem_track_of_mem_start hb hs₂.1 ha ha').resolve_right ?_
      rintro ⟨rfl, -⟩
      exact hd _ mem_startEdge ha'
    · refine (h.eq_of_mem_track_of_mem_start hb.symm hs₁.1 ha' ha).resolve_right ?_
      rintro ⟨rfl, -⟩
      exact hd _ ha mem_startEdge
    · exact (hd a ha ha').elim

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Suppose that the tracks from `b`
to `v₁` and `v₂` do not start in `X`, that the track from `v₂` to `v₁` does, and that its first edge
does not meet a first edge at `b` in `X`. Then the last edge of the track from `b` to `v₁` is the
only edge of this track that can lie in `X`. -/
theorem eq_startEdge_of_mem (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (ht : StartsIn J ι T X b t) (hs : StartsIn J ι T X v₂ v₁) (hst : ¬ StartsMeet T v₂ v₁ b t)
    (h2 : pathLength (T b v₁) ≠ 1) {e : Sym2 W} (he : e ∈ X) (heT : e ∈ trackEdges (T b v₁)) :
    e = startEdge ι T v₁ b := by
  have hS := h.witness
  obtain ⟨x, Q, hQ, hlen, hmem, hE⟩ :=
    (hS.track b v₁ hb.left.1).exists_without_last (hS.two_le_track_length hb.left.1)
  have hvE : startEdge ι T v₁ b ∈ trackEdges (T b v₁) :=
    hS.trackEdges_eq_of_sym2_eq hb.left.1 Sym2.eq_swap ▸ hS.startEdge_mem_trackEdges hb.left.1.symm
  have hx : s(ι v₁, x) = startEdge ι T v₁ b := (hS.track b v₁ hb.left.1).edge_eq_of_last_mem
    (hE ▸ Set.mem_insert _ _) hvE (Sym2.mem_mk_left _ _) mem_startEdge
  have hbQ : startEdge ι T b v₁ ∈ trackEdges Q := by
    have hmem := hS.startEdge_mem_trackEdges hb.left.1
    rw [hE] at hmem
    refine hmem.resolve_left fun he => ?_
    have := hS.eq_of_mem_startEdge hb.left.1 (p := v₁) (he ▸ Sym2.mem_mk_left _ _)
    exact this.elim hb.left.1.ne' fun h => h2 h.2
  have hdisj := h.disjoint_arm hb ht hs hst hQ hbQ (fun a ha ha' => ?_) fun a ha ha' => ?_
  · rw [hE] at heT
    exact (heT.resolve_right (Set.disjoint_left.mp hdisj he)).trans hx
  · exact eq_of_mem_two_tracks hS hb.left.1 ht.1 (ht.ne_of_compl hb.left).symm (hmem a ha).1
      (mem_track_of_mem_startEdge hS ht.1 ha')
  · rcases ha' with ha' | ha'
    · exact eq_of_mem_two_tracks hS hb.left.1 hb.right.1 hb.ne (hmem a ha).1 ha'
    · exact (h.eq_of_mem_track_of_mem_start hb hs.1 (hmem a ha).1
        ha').resolve_right fun h => (hmem a ha).2 h.1

/-- Let the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`. Suppose that the track from `b`
to `v₁` is even, starts in `X₁`, and has only its last edge in `X`. If the track from `b` to `v₂` is
a single edge in `X₂` and some track from `b` starts in `X`, then the track from `b` to `v₁` has
length two. -/
theorem length_eq_two (h : EvenClasses J H ι T X X₁ X₂) (hv₁ : StartsIn J ι T X₁ b v₁)
    (hv₂ : StartsIn J ι T X₂ b v₂) (ht : StartsIn J ι T X b t) (hv₁b : StartsIn J ι T X v₁ b)
    (honly : ∀ e ∈ X, e ∈ trackEdges (T b v₁) → e = startEdge ι T v₁ b)
    (h1 : pathLength (T b v₂) = 1) (heven : pathLength (T b v₁) % 2 = 0) :
    pathLength (T b v₁) = 2 := by
  by_contra h2
  have hS := h.witness
  have hT := hS.track b v₁ hv₁.1
  have hvv : v₂ ≠ v₁ := by rintro rfl; exact h.not_startsIn₁₂ hv₁ hv₂
  have hlenT := hS.two_le_track_length hv₁.1
  rw [pathLength] at h2 heven
  -- if the length is not two, then let `N` be the track without its first and last edge, from `y`
  -- to `x`
  obtain ⟨y, Q, hQ, hlen, hmem, hE⟩ := hT.exists_without_last hlenT
  obtain ⟨x, N, hN, hlenN, hmemN, hEN⟩ := hQ.reverse.exists_without_last
    (by rw [List.length_reverse]; omega)
  rw [List.length_reverse] at hlenN
  rw [trackEdges_reverse] at hEN
  have hNT : ∀ z ∈ N, z ∈ T b v₁ := fun z hz => (hmem z (List.mem_reverse.mp (hmemN z hz).1)).1
  have hbN : ι b ∉ N := fun hb => (hmemN _ hb).2 rfl
  have hvN : ι v₁ ∉ N := fun hv => (hmem _ (List.mem_reverse.mp (hmemN _ hv).1)).2 rfl
  have hyN : y ∈ N := List.mem_of_head? hN.head?_eq
  have hxN : x ∈ N := List.mem_of_getLast? hN.getLast?_eq
  have hyE : s(ι v₁, y) = startEdge ι T v₁ b := hT.edge_eq_of_last_mem (hE ▸ Set.mem_insert _ _)
    (hS.trackEdges_eq_of_sym2_eq hv₁.1 Sym2.eq_swap ▸ hS.startEdge_mem_trackEdges hv₁.1.symm)
    (Sym2.mem_mk_left _ _) mem_startEdge
  have hxE : s(ι b, x) = startEdge ι T b v₁ := hT.edge_eq_of_first_mem
    (hE ▸ Set.mem_insert_of_mem _ (hEN ▸ Set.mem_insert _ _)) (hS.startEdge_mem_trackEdges hv₁.1)
    (Sym2.mem_mk_left _ _) mem_startEdge
  -- let `c` be the second vertex of the track from `b` to `t`. It is not on the track from `b` to
  -- `v₁`
  obtain ⟨c, hc, -, hc'⟩ := hS.exists_startEdge_eq ht.1
  have hcT := hc' v₁ hv₁.1 (by rintro rfl; exact h.not_startsIn₁ ht hv₁)
  -- `N` is an even gap for `X ∪ X₁`, so every edge in `X` contains `x` or `y`, but the edge from
  -- `b` to `c` does not
  have := h.mem_or_mem (S := X ∪ X₁) (by simp) (M := N) (x := y) (y := x) (a := ι v₁) (c := ι b)
    ⟨hN, ?_, ?_, ?_, Or.inl (hyE ▸ hv₁b.2), Or.inr (Sym2.eq_swap ▸ hxE ▸ hv₁.2),
      hvN, hbN, hS.inj.ne hv₁.1.ne'⟩ (Or.inl ht.2)
  · rw [hc, Sym2.mem_iff, Sym2.mem_iff] at this
    rcases this with (rfl | rfl) | rfl | rfl
    exacts [hbN hyN, hcT (hNT _ hyN), hbN hxN, hcT (hNT _ hxN)]
  · rw [pathLength, Nat.even_iff]
    omega
  · refine hN.one_le_pathLength_iff.mp ?_
    rw [pathLength]
    omega
  · -- no edge of `N` is in `X ∪ X₁`
    refine Set.disjoint_right.mpr fun e he heS => ?_
    have heT : e ∈ trackEdges (T b v₁) :=
      hE ▸ Set.mem_insert_of_mem _ (hEN ▸ Set.mem_insert_of_mem _ he)
    have hends : ∀ z ∈ e, z ∈ N := fun z hz => ends_mem_of_mem_trackEdges he hz
    rcases heS with heX | heX
    · exact hvN (hends (ι v₁) (honly e heX heT ▸ mem_startEdge))
    · refine h.meets e heX _ hv₂.2 fun z hz => ?_
      rw [hS.startEdge_eq_of_length_one hv₂.1 h1, Sym2.mem_iff] at hz
      obtain ⟨hz, rfl | rfl⟩ := hz
      · exact hbN (hends _ hz)
      · exact (hS.eq_or_eq_of_mem hv₁.1 (hNT _ (hends _ hz))).elim hv₂.1.ne' hvv

end EvenClasses

end PaperLib.PerfectGraph
