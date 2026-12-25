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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenStarts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.EvenTracks
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.MajorAttachment.K33Iso
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# The even case of statement 6.1

This file finds all bipartite subdivisions of 3-connected graphs `J` with three classes of edges as
in the even case of statement 6.1. Among the vertices of `J` with two tracks that do not start in
`X`, choose `b` and a track from `b` that starts in `X` of largest length. Let `v₁` and `v₂` be the
ends of the two tracks from `b` that do not start in `X`. By the choice of `b`, there are edges of
`X` at `v₁` and `v₂` that do not meet the chosen edge of `X` at `b`.

If the track between `v₁` and `v₂` is a single edge in `X`, then `J` has only one more vertex, so
`J` is `K₄`. Otherwise the tracks from `b` to `v₁` and `v₂` are single edges, and the tracks in `X`
at `v₁` and `v₂` meet. So do the other tracks at `v₁` and `v₂` that do not start in `X`. This leaves
`K₄` and `K₃,₃`.

## Main results

* `EvenClasses.shape`: the four possible configurations

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 6.1)
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W} {T : U → U → List W}
  {X X₁ X₂ S : Set (Sym2 W)} {b p q r s t u v w s₁ s₂ v₁ v₂ : U}

namespace EvenClasses

variable [Finite U]

/-- Let `b` be a vertex whose tracks to `v₁` and `v₂` do not start in `X`, and choose `b` and a
track from `b` to `t` that starts in `X` such that this track has largest length. Then some track
from `v₁` starts in `X` and its first edge does not meet the first edge from `b` to `t`. -/
private theorem exists_startsIn_not_meet (h : EvenClasses J H ι T X X₁ X₂)
    (hb : IsSplit J ι T X b v₁ v₂) (ht : StartsIn J ι T X b t)
    (hmax : ∀ b' v₁ v₂ t', IsSplit J ι T X b' v₁ v₂ → StartsIn J ι T X b' t' →
      pathLength (T b' t') ≤ pathLength (T b t)) :
    ∃ s, StartsIn J ι T X v₁ s ∧ ¬ StartsMeet T v₁ s b t := by
  by_contra! hno
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  have key : ∀ s, StartsIn J ι T X v₁ s → s = t ∧ pathLength (T v₁ t) = 1 ∧
      pathLength (T b t) = 1 := fun s hs => by have := hno s hs; grind [StartsMeet]
  have huniq : ∀ s, StartsIn J ι T X v₁ s → s = t := fun s hs => (key s hs).1
  obtain ⟨hv₁t, h1, h2⟩ : StartsIn J ι T X v₁ t ∧ pathLength (T v₁ t) = 1 ∧
      pathLength (T b t) = 1 := by
    obtain ⟨s, hs⟩ := h.exists_startsIn v₁
    exact ⟨huniq s hs ▸ hs, (key s hs).2⟩
  clear hno key
  obtain ⟨y, z, hv₁⟩ := h.exists_split_of_unique huniq
  have hm := h.startsMeet_or hb hv₁ hb.left.1.ne'
  obtain ⟨hv₁v₂, h3, h4⟩ : StartsIn J ι T Xᶜ v₁ v₂ ∧ pathLength (T v₁ v₂) = 1 ∧
      pathLength (T b v₂) = 1 := by grind [StartsMeet]
  clear hm hv₁
  have hv₁b := (startsIn_or_compl hb.left.1.symm).resolve_left fun hX => ht.1.ne (huniq b hX)
  have hv₂ : IsSplit J ι T X v₂ v₁ b :=
    ⟨h.startsIn_comm hv₁v₂ h3, h.startsIn_comm hb.right h4, hb.left.1.ne'⟩
  have hv₂1 := (h.length_comm hv₁v₂.1).trans h3
  have hb1 := (h.length_comm hb.right.1).trans h4
  -- There is no fourth edge at `b`.
  have ht' : ∀ q, StartsIn J ι T X b q → q = t := fun q hq => by
    by_contra hqt
    obtain ⟨s, hs⟩ := h.exists_startsIn v₂
    have := h.eq_or_eq_of_two_single hv₂ hv₂1 hb1 hv₁t hq
      (by have := hq.1.ne; grind [StartsMeet]) hs
    grind
  have hcov := h.threeConnected.cover_of_adj (y := v₁) hb.right.1.ne ht.1.ne
    (fun s hs => by have := h.eq_of_adj hb ht' s hs; tauto)
    fun s hs => by have := h.eq_of_adj ⟨hv₁b, hv₁v₂, hb.right.1.ne⟩ huniq s hs; tauto
  obtain ⟨s, hs⟩ := h.exists_startsIn v₂
  have hle := hmax v₂ v₁ b s hv₂ hs
  have hpos := h.witness.len v₂ s hs.1
  clear hmax ht' huniq
  have := hcov s
  grind

/-- Suppose that the tracks from `b` to `v₁` and `v₂` do not start in `X`, that tracks from `b`,
`v₁` and `v₂` do, and that the first edges of the last two do not meet the first one. If the track
in `X` at `v₂` is not a single edge to `v₁`, then only one track from `v₁` starts in `X`, and the
track between `b` and `v₁` is a single edge outside `X`. -/
private theorem short_side (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (ht : StartsIn J ι T X b t) (hs₁ : StartsIn J ι T X v₁ s₁) (hs₂ : StartsIn J ι T X v₂ s₂)
    (hst₁ : ¬ StartsMeet T v₁ s₁ b t) (hst₂ : ¬ StartsMeet T v₂ s₂ b t)
    (hne₂ : ¬ (s₂ = v₁ ∧ pathLength (T v₂ s₂) = 1)) :
    (∀ s, StartsIn J ι T X v₁ s → s = s₁) ∧ StartsIn J ι T Xᶜ v₁ b ∧ pathLength (T b v₁) = 1 := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  have hD := h.disjoint_trackEdges hb ht hs₂ hst₂ hne₂
  have hv₁b := (startsIn_or_compl (ι := ι) (T := T) (S := X) hb.left.1.symm).resolve_left fun hX =>
    Set.disjoint_left.mp hD hX.2 (h.witness.trackEdges_eq_of_sym2_eq hb.left.1 Sym2.eq_swap ▸
      h.witness.startEdge_mem_trackEdges hb.left.1.symm)
  have hM := h.startsMeet_of_arms hb ht hs₁ hs₂ hst₁ hst₂
  have huniq : ∀ s, StartsIn J ι T X v₁ s → s = s₁ := fun s hs => by
    by_contra hss
    by_cases hm : StartsMeet T v₁ s b t
    · have := h.mem_or_mem_of_even (Or.inl rfl) hb.left.1 (by grind [StartsMeet]) hD ht hs₁
        (by grind [StartsMeet]) hs₂.2
      have := h.witness.eq_of_mem_startEdge (p := b) hs₂.1
      have := h.witness.eq_of_mem_startEdge (p := v₁) hs₂.1
      grind
    · have := h.startsMeet_of_arms hb ht hs hs₂ hm hst₂
      grind [StartsMeet]
  refine ⟨huniq, hv₁b, ?_⟩
  obtain ⟨d, hd⟩ := h.exists_split_of_compl huniq hv₁b
  have := h.startsMeet_or hb hd hb.left.1.ne'
  grind [StartsMeet]

/-- Let `r i` and `c j` be vertices of `J` as in `exists_k33_iso`. If the tracks between them have
the lengths and the first edges of `IsK33Cross`, then `J` is `K₃,₃` as in `IsK33Cross`. -/
private theorem exists_isK33Cross (hJ : J.IsVertexConnected 3) {r c : Fin 3 → U}
    (hr : ∀ i z, J.Adj (r i) z → z = c 0 ∨ z = c 1 ∨ z = c 2)
    (hc : ∀ j z, J.Adj (c j) z → z = r 0 ∨ z = r 1 ∨ z = r 2)
    (key : ∀ i j, ¬ (i = 2 ∧ j = 2) → pathLength (T (r i) (c j)) = 1 ∧
      StartsIn J ι T (if i = 2 ∨ j = 2 then X else Xᶜ) (r i) (c j))
    (hodd : J.Adj (r 2) (c 2) → pathLength (T (r 2) (c 2)) % 2 = 1) :
    ∃ g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J, IsK33Cross J ι T X g := by
  obtain ⟨g, hgr, hgc⟩ := exists_k33_iso hJ hr hc
  refine ⟨g, fun i j hij => ?_, ?_, fun i j hij => ?_⟩ <;> rw [hgr, hgc]
  exacts [(key i j hij).1, hodd (hgr 2 ▸ hgc 2 ▸ g.map_adj_iff.mpr (by simp)), (key i j hij).2]

/-- Suppose that `v₁` and `v₂` have only the neighbours `b`, `v` and `u`, that all six tracks have
length one, and that only those to `u` start in `X`. Then `J` is `K₃,₃` as in `IsK33Cross`. -/
private theorem k33_of_not_edge (h : EvenClasses J H ι T X X₁ X₂) (hvv : v₁ ≠ v₂)
    (hv₁ : IsSplit J ι T X v₁ b v) (hv₁u : StartsIn J ι T X v₁ u) (hv₂ : IsSplit J ι T X v₂ b v)
    (hv₂u : StartsIn J ι T X v₂ u) (huniq₁ : ∀ s, StartsIn J ι T X v₁ s → s = u)
    (huniq₂ : ∀ s, StartsIn J ι T X v₂ s → s = u) (h₁b : pathLength (T v₁ b) = 1)
    (h₁v : pathLength (T v₁ v) = 1) (h₁u : pathLength (T v₁ u) = 1) (h₂b : pathLength (T v₂ b) = 1)
    (h₂v : pathLength (T v₂ v) = 1) (h₂u : pathLength (T v₂ u) = 1) :
    ∃ g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J, IsK33Cross J ι T X g := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  have hub := hv₁u.ne_of_compl hv₁.left
  have huv := hv₁u.ne_of_compl hv₁.right
  have hbv₁ := h.startsIn_comm hv₁.left h₁b
  have hbv₂ := h.startsIn_comm hv₂.left h₂b
  have hvv₁ := h.startsIn_comm hv₁.right h₁v
  have hvv₂ := h.startsIn_comm hv₂.right h₂v
  -- the tracks from `v` and `b` that start in `X` are single edges with a common end, or join `v`
  -- to `b`
  have hM : ∀ g t, StartsIn J ι T X v g → StartsIn J ι T X b t →
      (g = t ∧ pathLength (T v t) = 1 ∧ pathLength (T b t) = 1) ∨ (v = t ∧ g = b) := by
    intro g t hg ht
    by_contra hne
    have := h.eq_or_eq_of_two_single hv₂.symm h₂v h₂b hg ht
      (by grind [StartsMeet]) hv₁u
    grind
  obtain ⟨t, hbt⟩ := h.exists_startsIn b
  obtain ⟨g, hvg⟩ := h.exists_startsIn v
  have hbt' : ∀ s, StartsIn J ι T X b s → s = t := by grind
  have hvg' : ∀ s, StartsIn J ι T X v s → s = g := by grind
  have hbJ := h.eq_of_adj ⟨hbv₁, hbv₂, hvv⟩ hbt'
  have hvJ := h.eq_of_adj ⟨hvv₁, hvv₂, hvv⟩ hvg'
  have hv₁J := h.eq_of_adj hv₁ huniq₁
  have hv₂J := h.eq_of_adj hv₂ huniq₂
  rcases hM g t hvg hbt with ⟨rfl, hvt, hbt1⟩ | ⟨rfl, rfl⟩
  · -- the common end `g` is the sixth vertex, and the two sides are `{v₁, v₂, g}` and `{b, v, u}`
    have hcov := h.threeConnected.mem_or_eq_or_eq_of_closed (C := {b, v, v₁, v₂}) (c := b) (p := g)
      (q := u) (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro x (rfl | rfl | rfl | rfl) y hy
        exacts [by have := hbJ y hy; tauto, by have := hvJ y hy; tauto,
          by have := hv₁J y hy; tauto, by have := hv₂J y hy; tauto])
      (Or.inl rfl) hbt.1.ne hub.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hcov
    have hgu : g ≠ u := by grind
    -- the neighbours of `g` and of `u`
    have hgJ : ∀ z, J.Adj g z → z = b ∨ z = v ∨ z = u := fun z hz => by
      have := hcov z
      have := hz.ne
      have := hv₁J g
      have := hv₂J g
      have := hz.symm
      grind
    have huJ : ∀ z, J.Adj u z → z = v₁ ∨ z = v₂ ∨ z = g := fun z hz => by
      have := hcov z
      have := hz.ne
      have := hbJ u
      have := hvJ u
      have := hz.symm
      grind
    have htb := h.startsIn_comm hbt hbt1
    have htv := h.startsIn_comm hvg hvt
    refine exists_isK33Cross (r := ![v₁, v₂, g]) (c := ![b, v, u]) h.threeConnected ?_ ?_ ?_ ?_
    · intro i
      fin_cases i
      exacts [fun z hz => by have := hv₁J z hz; tauto, fun z hz => by have := hv₂J z hz; tauto, hgJ]
    · intro j
      fin_cases j
      exacts [fun z hz => by have := hbJ z hz; tauto, fun z hz => by have := hvJ z hz; tauto, huJ]
    · intro i j hij
      fin_cases i <;> fin_cases j
      exacts [⟨h₁b, hv₁.left⟩, ⟨h₁v, hv₁.right⟩, ⟨h₁u, hv₁u⟩, ⟨h₂b, hv₂.left⟩,
        ⟨h₂v, hv₂.right⟩, ⟨h₂u, hv₂u⟩,
        ⟨(h.length_comm hbt.1).trans hbt1, htb⟩, ⟨(h.length_comm hvg.1).trans hvt, htv⟩,
        (hij ⟨rfl, rfl⟩).elim]
    · intro hgu
      simp only [Matrix.cons_val] at hgu ⊢
      grind
  · -- then `b`, `v`, `v₁` and `v₂` are all vertices of `J`, but `u` is none of them
    have := h.threeConnected.cover_of_adj (x := g) (y := v) (p := v₁) (q := v₂) hbv₁.1.ne hbv₂.1.ne
      hbJ hvJ u
    grind

/-- The configurations in which the track from `v₁` to `v₂` is not a single edge of `X`. Either `J`
is `K₄` and the diagonals of a square have length two, or one of the two exceptional configurations
occurs. -/
private theorem shape_of_not_edge (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (ht : StartsIn J ι T X b t) (hs₁ : StartsIn J ι T X v₁ s₁) (hs₂ : StartsIn J ι T X v₂ s₂)
    (hst₁ : ¬ StartsMeet T v₁ s₁ b t) (hst₂ : ¬ StartsMeet T v₂ s₂ b t)
    (hne₁ : ¬ (s₁ = v₂ ∧ pathLength (T v₁ s₁) = 1))
    (hne₂ : ¬ (s₂ = v₁ ∧ pathLength (T v₂ s₂) = 1)) :
    (∃ a b c d, IsSquare T a b c d ∧ pathLength (T a c) = 2 ∧ pathLength (T b d) = 2) ∨
    (∃ a b c d, IsK4Cross J ι T X a b c d) ∨
    ∃ g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J, IsK33Cross J ι T X g := by
  obtain ⟨huniq₁, hv₁b, hb1⟩ := h.short_side hb ht hs₁ hs₂ hst₁ hst₂ hne₂
  obtain ⟨huniq₂, hv₂b, hb2⟩ := h.short_side hb.symm ht hs₂ hs₁ hst₂ hst₁ hne₁
  have hM := h.startsMeet_of_arms hb ht hs₁ hs₂ hst₁ hst₂
  obtain ⟨d₁, hv₁⟩ := h.exists_split_of_compl huniq₁ hv₁b
  obtain ⟨d₂, hv₂⟩ := h.exists_split_of_compl huniq₂ hv₂b
  have hMd := h.startsMeet_or hv₂ hv₁ hb.ne
  have hv₁J := h.eq_of_adj hv₁ huniq₁
  have hv₂J := h.eq_of_adj hv₂ huniq₂
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  have hM' : (s₁ = s₂ ∧ pathLength (T v₁ s₁) = 1 ∧ pathLength (T v₂ s₁) = 1) ∨
      (v₂ = s₁ ∧ v₁ = s₂ ∧ pathLength (T v₁ v₂) = 2) := by grind [StartsMeet]
  have hMd' : (d₁ = d₂ ∧ pathLength (T v₁ d₁) = 1 ∧ pathLength (T v₂ d₁) = 1) ∨
      (v₂ = d₁ ∧ v₁ = d₂ ∧ pathLength (T v₁ v₂) = 2) := by grind [StartsMeet]
  clear hM hMd hne₁ hne₂
  rcases hM' with ⟨rfl, h₁, h₂⟩ | ⟨rfl, rfl, h₂⟩ <;>
    rcases hMd' with ⟨rfl, h₃, h₄⟩ | ⟨rfl, rfl, h₄⟩
  · exact Or.inr (Or.inr (h.k33_of_not_edge hb.ne hv₁ hs₁ hv₂ hs₂ huniq₁ huniq₂
      ((h.length_comm hb.left.1).trans hb1) h₃ h₁ ((h.length_comm hb.right.1).trans hb2) h₄ h₂))
  · have hcov := h.threeConnected.cover_of_adj (y := v₂) hs₁.1.ne hb.left.1.ne'
      (fun z hz => by have := hv₁J z hz; tauto) (fun z hz => by have := hv₂J z hz; tauto)
    obtain rfl : t = s₁ := by have := hcov t; grind
    exact Or.inr (Or.inl ⟨b, v₁, t, v₂, ⟨by grind, fun z => by have := hcov z; tauto, hb1, h₁,
      by grind, by grind⟩, h₄, hv₁b, hv₂b, hv₁.right, hv₂.right, hs₁, hs₂, ht⟩)
  · have hcov := h.threeConnected.cover_of_adj (y := v₂) hb.left.1.ne' hv₁.right.1.ne
      (fun z hz => by have := hv₁J z hz; tauto) (fun z hz => by have := hv₂J z hz; tauto)
    obtain rfl : t = d₁ := by have := hcov t; grind
    obtain ⟨g, hg⟩ := h.exists_startsIn t
    have hlen : pathLength (T b t) = 2 := by
      by_contra hne
      have := h.eq_or_eq_of_two_single hv₂.symm h₄ (by grind) hg ht (by grind [StartsMeet]) hs₁
      grind
    exact Or.inl ⟨b, v₁, t, v₂, ⟨by grind, fun z => by have := hcov z; tauto, hb1, h₃, by grind,
      by grind⟩, hlen, h₂⟩
  · exact (hs₁.not_compl hv₁.right).elim

/-- If the track from `v₂` to `v₁` is a single edge in `X` and the track from `b` to `v₁` is even,
then `J` has only one more vertex `w`. The tracks from `b` to `v₂` and `w` are single edges. -/
private theorem fourth_vertex (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (hv₂v₁ : StartsIn J ι T X v₂ v₁) (h1 : pathLength (T v₂ v₁) = 1)
    (heven : pathLength (T b v₁) % 2 = 0) :
    ∃ w, (∀ z, z = b ∨ z = v₂ ∨ z = v₁ ∨ z = w) ∧ StartsIn J ι T X b w ∧ pathLength (T b w) = 1 ∧
      pathLength (T b v₂) = 1 ∧ IsSplit J ι T X v₂ b w := by
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  have hv₁v₂ := h.startsIn_comm hv₂v₁ h1
  obtain ⟨t, ht⟩ := h.exists_startsIn b
  -- only the track to `v₁` starts in `X` at `v₂`
  have huniq : ∀ s, StartsIn J ι T X v₂ s → s = v₁ := fun s hs => by
    by_contra hne
    have hst : ¬ StartsMeet T v₂ s b t := by grind [StartsMeet]
    have hD := h.disjoint_trackEdges hb ht hs hst (by tauto)
    have := h.mem_or_mem_of_even (Or.inl rfl) hb.left.1 heven hD ht hv₁v₂ (by grind [StartsMeet])
      hs.2
    have := h.witness.eq_of_mem_startEdge (p := b) hs.1
    have := h.witness.eq_of_mem_startEdge (p := v₁) hs.1
    grind
  have hv₂b := (startsIn_or_compl (ι := ι) (T := T) (S := X) hb.right.1.symm).resolve_left
    fun hX => hb.left.1.ne (huniq b hX)
  -- let `w` be the end of the second track from `v₂` that does not start in `X`
  obtain ⟨w, hv₂⟩ := h.exists_split_of_compl huniq hv₂b
  have hb2 : pathLength (T b v₂) = 1 := by
    have := h.startsMeet_or hb.symm hv₂ hb.right.1.ne'
    grind [StartsMeet]
  have hwv := (hv₂v₁.ne_of_compl hv₂.right).symm
  have hbw : ¬ StartsIn J ι T Xᶜ b w := fun hbw =>
    (h.startsIn_of_ne hb hbw.1 hwv hv₂.right.1.ne').not_compl hbw
  -- at most one track from `w` does not start in `X`, so at least two do
  have hwN : ∀ y z, StartsIn J ι T Xᶜ w y → StartsIn J ι T Xᶜ w z → y = z := by
    intro y z hy hz
    by_contra hyz
    have := h.startsMeet_or hb.symm ⟨hy, hz, hyz⟩ hv₂.ne.symm
    grind [StartsMeet]
  obtain ⟨g₁, g₂, hg₁, hg₂, hgg⟩ := h.exists_two_startsIn hwN
  have hU : ∀ g t, StartsIn J ι T X w g → StartsIn J ι T X b t →
      (g = v₁ ∧ pathLength (T w v₁) = 1) ∨ StartsMeet T w g b t := by
    intro g t hg ht
    by_contra! hne
    exact hne.2 (h.startsMeet_of_arms hv₂.symm hv₂v₁ hg ht (by grind [StartsMeet])
      (by grind [StartsMeet]))
  -- a track from `b` that starts in `X` ends in `w`, since otherwise `b`, `v₁`, `v₂` and `w` would
  -- be all vertices
  have hbX : ∀ t, StartsIn J ι T X b t → t = w ∧ pathLength (T b w) = 1 := by
    intro t ht
    by_contra hne
    have hwJ : ∀ g, StartsIn J ι T X w g → g = v₁ ∨ g = b := by
      intro g hg
      have h₁ := hU g₁ t hg₁ ht
      have h₂ := hU g₂ t hg₂ ht
      have h₃ := hU g t hg ht
      grind [StartsMeet]
    have hwt : w ≠ t := by
      have h₁ := hU g₁ t hg₁ ht
      have h₂ := hU g₂ t hg₂ ht
      grind [StartsMeet]
    have hwv₂ := (startsIn_or_compl (ι := ι) (T := T) (S := X) hv₂.right.1.symm).resolve_left
      fun hX => by have := hwJ v₂ hX; grind
    have := h.threeConnected.cover_of_adj (x := v₂) (y := w) (p := v₁) (q := b) hv₂v₁.1.ne hv₂b.1.ne
      (fun z hz => by have := h.eq_of_adj hv₂ huniq z hz; tauto)
      (fun z hz => by
        rcases startsIn_or_compl (ι := ι) (T := T) (S := X) hz with hz | hz
        exacts [Or.inr (hwJ z hz), Or.inl (hwN z v₂ hz hwv₂)]) t
    grind
  obtain ⟨rfl, hbw1⟩ := hbX t ht
  refine ⟨t, ?_, ht, hbw1, hb2, hv₂⟩
  -- the neighbours of `b` and of `v₂` are among the four vertices, so there are no others
  exact h.threeConnected.cover_of_adj hb.left.1.ne ht.1.ne
    (fun z hz => by have := h.eq_of_adj hb (fun s hs => (hbX s hs).1) z hz; tauto)
    fun z hz => by have := h.eq_of_adj hv₂ huniq z hz; tauto

/-- In the situation of `fourth_vertex`, the track from `b` to `v₁` has length two if it has an edge
in `X`. -/
private theorem diagonal_eq_two (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (hw : StartsIn J ι T X b w) (hv₂v₁ : StartsIn J ι T X v₂ v₁) (hbv₂ : pathLength (T b v₂) = 1)
    (heven : pathLength (T b v₁) % 2 = 0) (hD : ¬ Disjoint X (trackEdges (T b v₁))) :
    pathLength (T b v₁) = 2 := by
  have h' := h.toEdgeClasses
  have honly : ∀ e ∈ X, e ∈ trackEdges (T b v₁) → e = startEdge ι T v₁ b := fun e he heT =>
    h.eq_startEdge_of_mem hb hw hv₂v₁ (by grind [StartsMeet]) (by omega) he heT
  obtain ⟨e, he, heT⟩ := Set.not_disjoint_iff.mp hD
  have hv₁b : StartsIn J ι T X v₁ b := ⟨hb.left.1.symm, honly e he heT ▸ he⟩
  rcases h.split_of_compl hb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  exacts [h.length_eq_two h₁ h₂ hw hv₁b honly hbv₂ heven,
    h.symm.length_eq_two h₁ h₂ hw hv₁b honly hbv₂ heven]

omit [Finite U] in
/-- In the situation of `fourth_vertex`, if one of the two diagonals has no edge in `X`, then so has
the other one. -/
private theorem disjoint_diagonal (h : EvenClasses J H ι T X X₁ X₂) (hv₁ : J.Adj b v₁)
    (hv₂ : J.Adj v₂ w) (hbw : StartsIn J ι T X b w) (hv₁v₂ : StartsIn J ι T X v₁ v₂)
    (hbv₂ : b ≠ v₂) (hwv : w ≠ v₁) (heven : pathLength (T b v₁) % 2 = 0)
    (hD : Disjoint X (trackEdges (T b v₁))) : Disjoint X (trackEdges (T v₂ w)) := by
  have h' := h.toEdgeClasses
  refine Set.disjoint_left.mpr fun e he heT => ?_
  have hm : ∀ z, ι z ∈ e → z = v₂ ∨ z = w := fun z hz =>
    h.witness.eq_or_eq_of_mem hv₂ (ends_mem_of_mem_trackEdges heT hz)
  rcases h.mem_or_mem_of_even (Or.inl rfl) hv₁ heven hD hbw hv₁v₂ (by grind [StartsMeet]) he with
    hb | hb <;> have := hm _ hb <;> grind

/-- The configurations in which the track from `v₂` to `v₁` is a single edge of `X`. Then `J` is
`K₄`, and there is a square as in `HasPlainSquare` or a track of odd length at least three. -/
private theorem shape_of_edge (h : EvenClasses J H ι T X X₁ X₂) (hb : IsSplit J ι T X b v₁ v₂)
    (hv₂v₁ : StartsIn J ι T X v₂ v₁) (h1 : pathLength (T v₂ v₁) = 1)
    (heven : pathLength (T b v₁) % 2 = 0) :
    HasPlainSquare T X ∨
    Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧
      ∃ u v, J.Adj u v ∧ pathLength (T u v) % 2 = 1 ∧ pathLength (T u v) ≠ 1 := by
  obtain ⟨w, hcov, hbw, hbw1, hbv₂, hv₂⟩ := h.fourth_vertex hb hv₂v₁ h1 heven
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  obtain ⟨z, hz, hzb, hzv⟩ := h.threeConnected.exists_adj_ne_ne v₁ b v₂
  obtain rfl : w = z := by have := hcov z; have := hz.ne; grind
  by_cases h3 : pathLength (T v₁ w) = 1
  swap
  · exact Or.inr ⟨h.threeConnected.nonempty_iso_top_of_injective Function.injective_id hcov, v₁, w,
      hz, by grind, h3⟩
  refine Or.inl ⟨b, v₂, v₁, w, ⟨by grind, hcov, hbv₂, h1, h3, by grind⟩, ?_⟩
  have hv₁v₂ := h.startsIn_comm hv₂v₁ h1
  have hwb := h.startsIn_comm hbw hbw1
  have heven' : pathLength (T v₂ w) % 2 = 0 := by grind
  by_cases hD₁ : Disjoint X (trackEdges (T b v₁))
  · exact Or.inr (Set.disjoint_union_right.mpr ⟨hD₁, h.disjoint_diagonal hb.left.1 hv₂.right.1 hbw
      hv₁v₂ hb.right.1.ne hz.ne' heven hD₁⟩)
  by_cases hD₂ : Disjoint X (trackEdges (T v₂ w))
  · exact Or.inr (Set.disjoint_union_right.mpr ⟨h.disjoint_diagonal hv₂.right.1 hb.left.1 hv₂v₁ hwb
      hb.right.1.ne' hz.ne heven' hD₂, hD₂⟩)
  exact Or.inl ⟨h.diagonal_eq_two hb hbw hv₂v₁ hbv₂ heven hD₁,
    h.diagonal_eq_two hv₂.symm hv₂v₁ hbw (by grind) heven' hD₂⟩

/-- If the sets of edges `X`, `X₁` and `X₂` satisfy `EvenClasses`, there are four possibilities. The
first three have `J = K₄`: a square as in `HasPlainSquare`, a track of odd length at least three, or
the exceptional configuration of `IsK4Cross`. In the last one `J` is `K₃,₃`, as in `IsK33Cross`. -/
theorem shape (h : EvenClasses J H ι T X X₁ X₂) :
    HasPlainSquare T X ∨
    (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) ∧
      ∃ u v, J.Adj u v ∧ pathLength (T u v) % 2 = 1 ∧ pathLength (T u v) ≠ 1) ∨
    (∃ a b c d, IsK4Cross J ι T X a b c d) ∨
    ∃ g : completeBipartiteGraph (Fin 3) (Fin 3) ≃g J, IsK33Cross J ι T X g := by
  obtain ⟨u, v, w, hu⟩ := h.exists_split
  obtain ⟨t, ht⟩ := h.exists_startsIn u
  obtain ⟨⟨b, t⟩, ⟨⟨v₁, v₂, hb⟩, ht⟩, hmax⟩ := Set.exists_max_image
    {p : U × U | (∃ v w, IsSplit J ι T X p.1 v w) ∧ StartsIn J ι T X p.1 p.2}
    (fun p => pathLength (T p.1 p.2)) (Set.toFinite _) ⟨(u, t), ⟨v, w, hu⟩, ht⟩
  have hmax' : ∀ b' v₁ v₂ t', IsSplit J ι T X b' v₁ v₂ → StartsIn J ι T X b' t' →
      pathLength (T b' t') ≤ pathLength (T b t) :=
    fun b' v₁ v₂ t' hb' ht' => hmax (b', t') ⟨⟨v₁, v₂, hb'⟩, ht'⟩
  obtain ⟨s₁, hs₁, hst₁⟩ := h.exists_startsIn_not_meet hb ht hmax'
  obtain ⟨s₂, hs₂, hst₂⟩ := h.exists_startsIn_not_meet hb.symm ht hmax'
  obtain ⟨c, hc⟩ := h.witness.exists_parity h.isBipartite
  have h' := h.toEdgeClasses
  by_cases he : pathLength (T v₂ v₁) = 1 ∧ StartsIn J ι T X v₂ v₁
  · obtain ⟨h1, hX⟩ := he
    have := h.length_comm hX.1
    by_cases heven : pathLength (T b v₁) % 2 = 0
    · exact (h.shape_of_edge hb hX h1 heven).imp_right Or.inl
    · exact (h.shape_of_edge hb.symm (h.startsIn_comm hX h1) (by omega)
        (by grind)).imp_right Or.inl
  · rcases h.shape_of_not_edge hb ht hs₁ hs₂ hst₁ hst₂ (by grind) (by grind) with
      ⟨a, b, c, d, hsq, hl⟩ | hr
    exacts [Or.inl ⟨a, b, c, d, hsq, Or.inl hl⟩, Or.inr (Or.inr hr)]

end EvenClasses

end PaperLib.PerfectGraph
