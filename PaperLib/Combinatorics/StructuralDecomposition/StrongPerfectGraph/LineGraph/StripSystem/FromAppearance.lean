/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.OfRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# The natural strip system of an appearance

An appearance `L(H)` of `J` turns into a `J`-strip system. The strip for an edge `uv` of `J` is the
set of edges on the track from `u` to `v`, and the set for a vertex `u` is the set of edges at `u`,
both read in `G`. The edges of one track, in order, form a rung of its strip, since only the first
edge lies at the first end of the track and only the last edge at the last end. Two different tracks
meet only in a common end, and this gives the edges between the strips. This file builds this strip
system and shows that its rungs, one for each track, form `L(H)`.

## Main results

* `IsAppearance.exists_stripSystem`: the natural strip system

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U} {H : SimpleGraph W} {K : Set V}
  {ι : U → W} {T : U → U → List W}

/-- If `L(H)` is an appearance of `J` in `G`, then there are a `J`-strip system `(S, N)` and a
choice of rungs `R` that forms `L(H)`, such that each strip consists of the vertices of its rung
and the rungs together have the vertices of the appearance. -/
theorem IsAppearance.exists_stripSystem (happ : IsAppearance G J H K) :
    ∃ (S : U → U → Set V) (N : U → Set V) (R : U → U → List V),
      IsJStripSystem G J S N ∧ FormsLineGraph G J S N R H ∧
      (∀ u v : U, J.Adj u v → ∀ x ∈ S u v, x ∈ R u v) ∧ rungUnion J R = K := by
  classical
  obtain ⟨⟨⟨ι, T, hS⟩, hbip⟩, ⟨φ⟩⟩ := id happ
  obtain ⟨col⟩ := exists_boolColoring_of_isBipartite hbip
  have hW := hS.toSubdivWitness
  -- `N u` is the star of `ι u`, and `R u v` is the path of `G` given by the edges of the track `T u
  -- v`
  let N : U → Set V := fun u => vertexStar φ (ι u)
  let R : U → U → List V := fun u v =>
    if huv : J.Adj u v then trackRung φ (T u v) (hS.track u v huv).isTrackList else []
  have hRT : ∀ (u v : U) (huv : J.Adj u v),
      R u v = trackRung φ (T u v) (hS.track u v huv).isTrackList := fun u v huv => dite_eq_left huv
  -- membership in `R u v` in terms of the edges of `H`
  have hmem : ∀ u v : U, J.Adj u v → ∀ x : V, x ∈ R u v ↔ x ∈ edgeImage φ (trackEdges (T u v)) :=
    fun u v huv x => by rw [hRT u v huv]; exact mem_trackRung_iff φ _
  have hedge : ∀ {u v e} (he : e ∈ H.edgeSet), J.Adj u v →
      ((φ ⟨e, he⟩ : V) ∈ R u v ↔ e ∈ trackEdges (T u v)) := fun he huv =>
    (hmem _ _ huv _).trans (apply_mem_edgeImage_iff he)
  have hrev : ∀ {u v e}, J.Adj u v → e ∈ trackEdges (T u v) → e ∈ trackEdges (T v u) :=
    fun huv he => by rwa [hS.rev _ _ huv, trackEdges_reverse]
  -- each `R u v` is a rung
  have hrung : ∀ u v : U, J.Adj u v →
      IsUVRung G J (fun u v => {x | x ∈ R u v}) N u v (R u v) := fun u v huv => by
    have h2 := hW.two_le_track_length huv
    refine ⟨huv, fun _ hx => hx, firstRungVertex φ (T u v) (hS.track u v huv).isTrackList h2,
      lastRungVertex φ (T u v) (hS.track u v huv).isTrackList h2, ?_, ?_, ?_⟩ <;>
      rw [hRT u v huv]
    · exact trackRung_isPathFrom_ends φ (hS.track u v huv) h2
    · exact fun x hx => mem_star_iff_eq_firstRungVertex (hS.track u v huv) h2 hx
    · exact fun x hx => mem_star_iff_eq_lastRungVertex (hS.track u v huv) h2 hx
  -- these rungs and stars satisfy the conditions of a strip system
  have hsys : IsJStripSystem G J (fun u v => {x | x ∈ R u v}) N := by
    refine isJStripSystem_of_rungs hrung (fun u v huv x hx => ?_)
      (fun u v p q huv hpq x hx hx' => ?_) (fun u x hx => ?_)
      (fun u v p q huv hpq hne a ha b hb => ?_) (fun u => col (ι u)) fun u v huv => ?_
    · obtain ⟨e, he, heT, rfl⟩ := (hmem u v huv x).mp hx
      exact (hedge he huv.symm).mpr (hrev huv heT)
    · obtain ⟨e, he, heT, rfl⟩ := (hmem u v huv x).mp hx
      exact hW.trackEdges_disjoint u v p q huv hpq e heT ((hedge he hpq).mp hx')
    · -- every vertex of `N u` lies on a rung at `u`
      obtain ⟨e, he, hue, rfl⟩ := hx
      obtain ⟨p, q, hpq, heT⟩ := hS.mem_edgeSet_iff.mp he
      rcases (hS.track p q hpq).eq_or_eq_or_mem_interior (ends_mem_of_mem_trackEdges heT hue.2)
        with h | h | h
      · obtain rfl := hS.inj h
        exact ⟨q, hpq, (hedge he hpq).mpr heT⟩
      · obtain rfl := hS.inj h
        exact ⟨p, hpq.symm, (hedge he hpq.symm).mpr (hrev hpq heT)⟩
      · exact absurd ⟨u, rfl⟩ (hS.new p q hpq _ h)
    · -- an edge of `G` between two rungs joins two edges of `H` at a common end of the tracks
      obtain ⟨e, he, heT, rfl⟩ := (hmem u v huv a).mp ha
      obtain ⟨f, hf, hfT, rfl⟩ := (hmem p q hpq b).mp hb
      rw [adj_iff_edges_meet φ]
      constructor
      · rintro ⟨-, z, hze, hzf⟩
        obtain ⟨r, rfl, -, -⟩ := hW.eq_end_of_mem_two_tracks huv hpq hne
          (ends_mem_of_mem_trackEdges heT hze) (ends_mem_of_mem_trackEdges hfT hzf)
        exact ⟨r, ⟨e, he, ⟨he, hze⟩, rfl⟩, ⟨f, hf, ⟨hf, hzf⟩, rfl⟩⟩
      · rintro ⟨r, hr, hr'⟩
        refine ⟨fun h => hne (hW.trackEdges_disjoint u v p q huv hpq e heT ?_), ι r,
          ((apply_mem_edgeImage_iff he).mp hr).2, ((apply_mem_edgeImage_iff hf).mp hr').2⟩
        obtain rfl : e = f := h
        exact hfT
    · -- the lengths of the rungs have the parity given by the colours of the ends
      have hlen := hW.two_le_track_length huv
      have hpar := (hS.track u v huv).even_pathLength_iff col
      rw [hRT u v huv, trackRung_pathLength, ← hpar, Nat.odd_sub (by rw [pathLength]; omega)]
      simp
  -- every vertex of the appearance lies on a rung
  have hRK : rungUnion J R = K := by
    ext x
    rw [mem_rungUnion]
    constructor
    · rintro ⟨u, v, huv, hx⟩
      exact edgeImage_subset ((hmem u v huv x).mp hx)
    · intro hx
      obtain ⟨e, he, rfl⟩ := exists_edge φ hx
      obtain ⟨u, v, huv, heT⟩ := hS.mem_edgeSet_iff.mp he
      exact ⟨u, v, huv, (hedge he huv).mpr heT⟩
  exact ⟨_, N, R, hsys, ⟨hrung, hRK ▸ happ⟩, fun _ _ _ _ hx => hx, hRK⟩

end PaperLib.PerfectGraph
