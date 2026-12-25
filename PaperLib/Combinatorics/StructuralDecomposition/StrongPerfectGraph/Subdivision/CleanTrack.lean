/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import Mathlib.Tactic.TypeStar

/-!
# A track between two sets meeting them only at its ends

Let `S` be a connected set containing two nonempty sets `A` and `B`. This file finds a track inside
`S` from a vertex of `A` to a vertex of `B` that meets `A` and `B` only at its ends. The induced
path of `Basic/CrossingPath.lean` is such a track.

## Main results

* `ReachableIn.exists_isTrackFrom`: a track between two vertices that reach each other in a set
* `ConnectedSet.exists_isTrackFrom`: a track between two vertices of a connected set
* `ConnectedSet.exists_track_meeting_sets_only_at_ends`: a track between two sets that meets them
  only at its ends

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Two vertices that reach each other inside `S` are joined by a track inside `S`. -/
theorem ReachableIn.exists_isTrackFrom {V : Type*} {H : SimpleGraph V} {S : Set V} {a b : V}
    (h : ReachableIn H S a b) : ∃ P : List V, IsTrackFrom H P a b ∧ ∀ v ∈ P, v ∈ S := by
  classical
  obtain ⟨p, hp⟩ := h.exists_walk
  exact ⟨p.bypass.support, isTrackFrom_support p.bypass_isPath,
    fun v hv => hp v (p.support_bypass_subset_support hv)⟩

/-- Any two vertices of a connected set `S` are joined by a track inside `S`. -/
theorem ConnectedSet.exists_isTrackFrom {V : Type*} {H : SimpleGraph V} {S : Set V}
    (hS : ConnectedSet H S) {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ P : List V, IsTrackFrom H P a b ∧ ∀ v ∈ P, v ∈ S :=
  (hS.reachableIn subset_rfl ha hb).exists_isTrackFrom

/-- Let `S` be a connected set of `H`, and let `A, B ⊆ S` be nonempty. Then there are `a ∈ A`, `b ∈
B` and a track from `a` to `b` inside `S` that meets `A` only at `a` and `B` only at `b`. -/
theorem ConnectedSet.exists_track_meeting_sets_only_at_ends
    {V : Type*} {H : SimpleGraph V} {S : Set V} (A B : Set V)
    (hS : ConnectedSet H S)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAS : A ⊆ S) (hBS : B ⊆ S) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ P : List V,
      IsTrackFrom H P a b ∧
      (∀ v ∈ P, v ∈ S) ∧
      (∀ v ∈ P, v ∈ A → v = a) ∧
      (∀ v ∈ P, v ∈ B → v = b) := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := hB
  obtain ⟨P, a, b, hP, hPS, hPA, hPB⟩ := hS.exists_path_between (L := (· ∈ A)) (R := (· ∈ B))
    ⟨u, hAS hu, hu⟩ ⟨v, hBS hv, hv⟩
  obtain ⟨ha, hb⟩ := hP.ends_mem
  exact ⟨a, (hPA a ha).mpr rfl, b, (hPB b hb).mpr rfl, P, hP.isTrackFrom, hPS,
    fun v hv => (hPA v hv).mp, fun v hv => (hPB v hv).mp⟩

end PaperLib.PerfectGraph
