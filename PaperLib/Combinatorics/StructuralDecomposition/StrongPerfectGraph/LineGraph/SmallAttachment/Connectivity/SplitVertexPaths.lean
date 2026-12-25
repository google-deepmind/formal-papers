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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CleanTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.CyclicallyThreeConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TwoDisjointTracks
import Mathlib.Tactic.TypeStar

/-!
# Two disjoint tracks from prescribed neighbours of a vertex

Let `c` be a vertex of a cyclically 3-connected graph, and split the neighbours of `c` into two
nonempty sets. This file finds two disjoint tracks that avoid `c`, start at neighbours of `c` in
different sets, and end at two given vertices.

The graph is 2-connected, so there are tracks from `c` to the two given vertices that meet only in
`c`. If both start with a neighbour in the same set, take a neighbour `y` of `c` in the other set.
The graph without `c` is connected, so `y` can be joined to one of the two tracks, and followed to
its end.

## Main results

* `CyclicallyThreeConnected.exists_split_paths`: the two disjoint tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*} {H : SimpleGraph W}

/-- Let `P` and `Q` be tracks from `a` to `b` and to `b'`, and suppose the vertices other than `a`
form a connected set. Then every other vertex `y` is joined to `b` or to `b'` by a track that misses
`a` and meets the other one of the two tracks only in common vertices of `P` and `Q`. -/
private theorem exists_track_avoiding_of_two_tracks {a b b' y : W}
    (hconn : ConnectedSet H ({a}ᶜ : Set W)) {P Q : List W} (hP : IsTrackFrom H P a b)
    (hQ : IsTrackFrom H Q a b') (hab : b ≠ a) (hy : y ≠ a) :
    (∃ R, IsTrackFrom H R y b ∧ a ∉ R ∧ ∀ z ∈ R, z ∈ Q → z ∈ P) ∨
      ∃ R, IsTrackFrom H R y b' ∧ a ∉ R ∧ ∀ z ∈ R, z ∈ P → z ∈ Q := by
  obtain ⟨y, rfl, r, ⟨hr, hra⟩, R, hR, hRa, -, hRr⟩ :=
    hconn.exists_track_meeting_sets_only_at_ends {y} ({z | z ∈ P ∨ z ∈ Q} \ {a}) ⟨y, rfl⟩
      ⟨b, Or.inl (List.mem_of_mem_getLast? hP.getLast?_eq), hab⟩ (Set.singleton_subset_iff.mpr hy)
      fun _ hz => hz.2
  have key : ∀ {T : List W} {d : W}, IsTrackFrom H T a d → r ∈ T → (∀ z ∈ T, z ∈ P ∨ z ∈ Q) →
      ∃ R', IsTrackFrom H R' y d ∧ a ∉ R' ∧ ∀ z ∈ R', z ∈ P ∨ z ∈ Q → z ∈ T := by
    intro T d hT hrT hTPQ
    obtain ⟨T', hT', hT'T, haT'⟩ := hT.exists_suffix hrT
    refine ⟨R ++ T'.tail, hR.append_tail hT' fun z hz hzT => ?_, fun h => ?_,
      fun z hz hzPQ => ?_⟩
    · exact hRr z hz ⟨hTPQ z (hT'T z hzT), hRa z hz⟩
    · exact (List.mem_append.mp h).elim (fun h => hRa a h rfl)
        fun h => haT' hra (List.mem_of_mem_tail h)
    · rcases List.mem_append.mp hz with hz | hz
      · exact hRr z hz ⟨hzPQ, hRa z hz⟩ ▸ hrT
      · exact hT'T z (List.mem_of_mem_tail hz)
  refine hr.imp (fun hr => ?_) fun hr => ?_
  · obtain ⟨R', h₁, h₂, h₃⟩ := key hP hr fun _ => Or.inl
    exact ⟨R', h₁, h₂, fun z hz hzQ => h₃ z hz (Or.inr hzQ)⟩
  · obtain ⟨R', h₁, h₂, h₃⟩ := key hQ hr fun _ => Or.inr
    exact ⟨R', h₁, h₂, fun z hz hzP => h₃ z hz (Or.inl hzP)⟩

variable {c v₁ v₂ : W}

/-- In a cyclically 3-connected graph, two vertices `v₁` and `v₂` other than `c` are the ends of two
disjoint tracks that miss `c` and start at neighbours of `c`. -/
private theorem exists_disjoint_tracks_from_neighbours [Finite W]
    (hc3 : CyclicallyThreeConnected H) (hv : v₁ ≠ v₂) (hc₁ : c ≠ v₁) (hc₂ : c ≠ v₂) :
    ∃ (x₁ x₂ : W) (R₁ R₂ : List W), H.Adj c x₁ ∧ H.Adj c x₂ ∧ IsTrackFrom H R₁ x₁ v₁ ∧
      IsTrackFrom H R₂ x₂ v₂ ∧ c ∉ R₁ ∧ c ∉ R₂ ∧ R₁.Disjoint R₂ := by
  obtain ⟨P₁, P₂, hP₁, hP₂, hmeet⟩ :=
    exists_two_tracks_to_pair hc3.isVertexConnected_two hv hc₁ hc₂
  obtain ⟨x₁, R₁, rfl, hadj₁⟩ := hP₁.exists_eq_cons_cons hc₁
  obtain ⟨x₂, R₂, rfl, hadj₂⟩ := hP₂.exists_eq_cons_cons hc₂
  have hc₁' := (List.nodup_cons.mp hP₁.nodup).1
  exact ⟨x₁, x₂, x₁ :: R₁, x₂ :: R₂, hadj₁, hadj₂, hP₁.tail, hP₂.tail, hc₁',
    (List.nodup_cons.mp hP₂.nodup).1, fun z hz₁ hz₂ =>
      hc₁' (hmeet z (List.mem_cons_of_mem _ hz₁) (List.mem_cons_of_mem _ hz₂) ▸ hz₁)⟩

/-- Let `H` be cyclically 3-connected, let `v₁` and `v₂` be two vertices other than `c`, and suppose
`c` has a neighbour in `A` and a neighbour outside `A`. Then there are two disjoint tracks that miss
`c`, one from a neighbour of `c` in `A` and one from a neighbour of `c` outside `A`, that end at
`v₁` and `v₂` in some order. -/
theorem CyclicallyThreeConnected.exists_split_paths [Finite W] (hc3 : CyclicallyThreeConnected H)
    (hv : v₁ ≠ v₂) (hc₁ : c ≠ v₁) (hc₂ : c ≠ v₂)
    {A : Set W} (hA : ∃ x, H.Adj c x ∧ x ∈ A) (hB : ∃ x, H.Adj c x ∧ x ∉ A) :
    ∃ (xA xB w₁ w₂ : W) (RA RB : List W), (H.Adj c xA ∧ xA ∈ A) ∧ (H.Adj c xB ∧ xB ∉ A) ∧
      IsTrackFrom H RA xA w₁ ∧ IsTrackFrom H RB xB w₂ ∧ c ∉ RA ∧ c ∉ RB ∧ RA.Disjoint RB ∧
      ((w₁ = v₁ ∧ w₂ = v₂) ∨ (w₁ = v₂ ∧ w₂ = v₁)) := by
  obtain ⟨x₁, x₂, R₁, R₂, hadj₁, hadj₂, hR₁, hR₂, hcR₁, hcR₂, hdisj⟩ :=
    exists_disjoint_tracks_from_neighbours hc3 hv hc₁ hc₂
  -- a further neighbour `y` of `c` can replace `x₁` or `x₂`
  have key : ∀ y, H.Adj c y →
      (∃ R, IsTrackFrom H R y v₁ ∧ c ∉ R ∧ R.Disjoint R₂) ∨
        ∃ R, IsTrackFrom H R y v₂ ∧ c ∉ R ∧ R.Disjoint R₁ := by
    intro y hy
    have hdisj' : ∀ {R T T' : List W}, c ∉ R → (∀ z ∈ R, z ∈ c :: T → z ∈ c :: T') →
        T'.Disjoint T → R.Disjoint T := fun hcR hRT hTT z hz hzT =>
      hTT ((List.mem_cons.mp (hRT z hz (List.mem_cons_of_mem _ hzT))).resolve_left
        fun h => hcR (h ▸ hz)) hzT
    exact (exists_track_avoiding_of_two_tracks
      (hc3.connectedSet_compl_of_subsingleton Set.subsingleton_singleton)
      (hR₁.cons hadj₁ hcR₁) (hR₂.cons hadj₂ hcR₂) hc₁.symm hy.ne').imp
      (fun ⟨R, hR, hcR, hRT⟩ => ⟨R, hR, hcR, hdisj' hcR hRT hdisj⟩)
      fun ⟨R, hR, hcR, hRT⟩ => ⟨R, hR, hcR, hdisj' hcR hRT hdisj.symm⟩
  -- two disjoint tracks whose first vertices are on different sides of `A`
  obtain ⟨x, y, w, w', R, R', hx, hy, hxy, hR, hR', hcR, hcR', hRR', hw⟩ :
      ∃ (x y w w' : W) (R R' : List W), H.Adj c x ∧ H.Adj c y ∧ (x ∈ A ↔ y ∉ A) ∧
        IsTrackFrom H R x w ∧ IsTrackFrom H R' y w' ∧ c ∉ R ∧ c ∉ R' ∧ R.Disjoint R' ∧
        ((w = v₁ ∧ w' = v₂) ∨ (w = v₂ ∧ w' = v₁)) := by
    by_cases h₁₂ : x₁ ∈ A ↔ x₂ ∈ A
    · obtain ⟨y, hy, hyA⟩ : ∃ y, H.Adj c y ∧ (y ∈ A ↔ x₁ ∉ A) := by
        by_cases h₁ : x₁ ∈ A
        exacts [hB.imp fun y hy => ⟨hy.1, by simp [h₁, hy.2]⟩,
          hA.imp fun y hy => ⟨hy.1, by simp [h₁, hy.2]⟩]
      rcases key y hy with ⟨R, hR, hcR, hd⟩ | ⟨R, hR, hcR, hd⟩
      · exact ⟨y, x₂, v₁, v₂, R, R₂, hy, hadj₂, hyA.trans (not_congr h₁₂), hR, hR₂, hcR, hcR₂, hd,
          Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨y, x₁, v₂, v₁, R, R₁, hy, hadj₁, hyA, hR, hR₁, hcR, hcR₁, hd, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨x₁, x₂, v₁, v₂, R₁, R₂, hadj₁, hadj₂, by tauto, hR₁, hR₂, hcR₁, hcR₂, hdisj,
        Or.inl ⟨rfl, rfl⟩⟩
  by_cases hxA : x ∈ A
  · exact ⟨x, y, w, w', R, R', ⟨hx, hxA⟩, ⟨hy, hxy.mp hxA⟩, hR, hR', hcR, hcR', hRR', hw⟩
  · exact ⟨y, x, w', w, R', R, ⟨hy, by tauto⟩, ⟨hx, hxA⟩, hR', hR, hcR', hcR, hRR'.symm,
      hw.symm.imp And.symm And.symm⟩

end PaperLib.PerfectGraph
