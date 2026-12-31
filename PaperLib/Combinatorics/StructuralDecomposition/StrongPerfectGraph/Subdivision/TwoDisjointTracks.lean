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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan
import Mathlib.Tactic.TypeStar

/-!
# Two disjoint tracks in a 2-connected graph

The fan lemma gives two paths from a vertex of a 2-connected graph to two other vertices that meet
only where they start. This file states it with tracks, which are lists of vertices.

## Main results

* `exists_two_tracks_to_pair`: the two tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- In a finite 2-connected graph there are tracks from `c` to `v₁` and to `v₂` that meet only at
`c`, for any distinct vertices `v₁` and `v₂` other than `c`. -/
theorem exists_two_tracks_to_pair {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsVertexConnected 2) {c v₁ v₂ : W} (hv : v₁ ≠ v₂) (h₁ : c ≠ v₁) (h₂ : c ≠ v₂) :
    ∃ P Q : List W, IsTrackFrom H P c v₁ ∧ IsTrackFrom H Q c v₂ ∧ ∀ z ∈ P, z ∈ Q → z = c := by
  classical
  obtain ⟨u, P, hu, hmem, hP, -, hdisj⟩ :=
    hH.exists_fan (x := c) (U := {v₁, v₂}) (by simp [h₁, h₂]) (Finset.card_pair hv).ge
  have key : ∀ i j, u i = v₁ → u j = v₂ → ∃ P Q : List W,
      IsTrackFrom H P c v₁ ∧ IsTrackFrom H Q c v₂ ∧ ∀ z ∈ P, z ∈ Q → z = c := by
    rintro i j rfl rfl
    exact ⟨_, _, isTrackFrom_support (hP i), isTrackFrom_support (hP j),
      hdisj fun h => hv (congrArg u h)⟩
  have h01 := hu.ne (show (0 : Fin 2) ≠ 1 by decide)
  have h := fun i => Finset.mem_insert.mp (hmem i)
  simp only [Finset.mem_singleton] at h
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1
  exacts [(h01 (h0.trans h1.symm)).elim, key 0 1 h0 h1, key 1 0 h1 h0,
    (h01 (h0.trans h1.symm)).elim]

end PaperLib.PerfectGraph
