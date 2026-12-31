/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackWalk
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.WitnessTracks
import Mathlib.Tactic.TypeStar

/-!
# Subdivisions inside a graph and topological minors

A graph `J` is a topological minor of `H` when some subgraph of `H` is a subdivision of `J`.
PaperLib defines this with walks, as `SimpleGraph.IsTopologicalMinor`. The proof of the strong
perfect graph theorem cuts tracks at given positions, reverses them and joins them, and it uses the
parity of their lengths. These steps are easier for lists of vertices than for walks, whose type
depends on their ends. So the tracks here are lists, and `SubdivWitness` is the list form of a
topological minor model. This file proves that the two notions agree.

## Main results

* `SubdivWitness.isTopologicalMinorModel`: a `SubdivWitness` gives a topological minor model
* `isTopologicalMinor_iff_exists_subdivWitness`: `J` is a topological minor of `H` exactly when `H`
  has a `SubdivWitness` for `J`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {U W : Type*} {J : SimpleGraph U} {H : SimpleGraph W} {ι : U → W}

/-- The branch map of a `SubdivWitness` extends to a topological minor model. -/
theorem SubdivWitness.isTopologicalMinorModel {T : U → U → List W}
    (hS : SubdivWitness J H ι T) : J.IsTopologicalMinorModel H ι := by
  choose P hP hsupp using fun (u v : U) (h : J.Adj u v) => (hS.track u v h).exists_isPath_support_eq
  -- a common vertex of two tracks of different edges is an end of the first one
  have hends : ∀ ⦃u₁ v₁ u₂ v₂ : U⦄, J.Adj u₁ v₁ → J.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
      ∀ z, z ∈ T u₁ v₁ → z ∈ T u₂ v₂ → z = ι u₁ ∨ z = ι v₁ := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rcases (hS.track u₁ v₁ h₁).eq_or_eq_or_mem_interior hz₁ with h | h | h
    exacts [Or.inl h, Or.inr h, (hS.disj u₁ v₁ u₂ v₂ h₁ h₂ hne z h hz₂).elim]
  refine .of_unsymmetrized hS.inj (fun u v h => P u v h) (fun u v h => hP u v h) ?_ ?_
  · intro u v h w hw
    rw [hsupp] at hw
    exact hS.eq_or_eq_of_mem h hw
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne z hz₁ hz₂
    rw [hsupp] at hz₁ hz₂
    exact ⟨hends h₁ h₂ hne z hz₁ hz₂, hends h₂ h₁ hne.symm z hz₂ hz₁⟩

/-- A map from the vertices of `J` to those of `H` extends to a topological minor model of `J` in
`H` if and only if there are tracks of `H` that, together with this map, place a subdivision of `J`
inside `H`. -/
private theorem isTopologicalMinorModel_iff_exists_subdivWitness :
    J.IsTopologicalMinorModel H ι ↔ ∃ T : U → U → List W, SubdivWitness J H ι T := by
  classical
  refine ⟨fun ⟨hι, P, hsymm, hpath, havoid, hdisj⟩ => ?_, fun ⟨T, hS⟩ => hS.isTopologicalMinorModel⟩
  have hT : ∀ {u v : U} (h : J.Adj u v),
      (if h : J.Adj u v then (P h).support else []) = (P h).support := fun h => dite_eq_left h
  -- an internal vertex of a track is not one of its ends
  have hne : ∀ {u v : U} (h : J.Adj u v) {w : W}, w ∈ interior (P h).support →
      w ≠ ι u ∧ w ≠ ι v := fun h w hw =>
    have ht := isTrackFrom_support (hpath h)
    ((mem_interior_iff_of_nodup ht.nodup ht.head?_eq ht.getLast?_eq).mp hw).2
  refine ⟨fun u v => if h : J.Adj u v then (P h).support else [], hι, fun u v h => ?_,
    fun u v h => ?_, fun u v h => ?_, fun u v u' v' h h' hs w hw hw' => ?_,
    fun u v h w hw hr => ?_⟩
  · rw [hT h]
    exact isTrackFrom_support (hpath h)
  · rw [hT h, pathLength, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
    exact Nat.one_le_iff_ne_zero.mpr
      fun h0 => hι.ne h.ne (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  · rw [hT h, hT h.symm, hsymm h, SimpleGraph.Walk.support_reverse]
  · rw [hT h] at hw
    rw [hT h'] at hw'
    rcases (hdisj h h' hs w (interior_subset hw) hw').1 with rfl | rfl
    exacts [(hne h hw).1 rfl, (hne h hw).2 rfl]
  · rw [hT h] at hw
    obtain ⟨k, rfl⟩ := hr
    rcases havoid h k (interior_subset hw) with rfl | rfl
    exacts [(hne h hw).1 rfl, (hne h hw).2 rfl]

/-- The graph `J` is a topological minor of `H` if and only if some branch map and some tracks place
a subdivision of `J` inside `H`. -/
theorem isTopologicalMinor_iff_exists_subdivWitness :
    J.IsTopologicalMinor H ↔ ∃ (ι : U → W) (T : U → U → List W), SubdivWitness J H ι T :=
  exists_congr fun _ => isTopologicalMinorModel_iff_exists_subdivWitness

end PaperLib.PerfectGraph
