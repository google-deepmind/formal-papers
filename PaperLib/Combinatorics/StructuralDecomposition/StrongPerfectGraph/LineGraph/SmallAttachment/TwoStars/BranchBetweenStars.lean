/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Lists
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.TrackPieces
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.SplitAttachmentPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.TrackRung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# The branch between the two cliques

When `c₁` and `c₂` lie on a common branch, this file orients the branch from `c₁` to `c₂` and gives
its rung `R` with ends `r₁` and `r₂`. It also shows that the two cliques can only meet on the rung.

## Main results

* `exists_rung_meeting_stars_once`: the rung of a track meets the two end cliques once each
* `StarStarContext.orient_branch`: the branch can be read from `c₁` to `c₂`
* `StarStarContext.stars_inter_subset_rung`: the two cliques meet only on the rung

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V U W : Type*} {G : SimpleGraph V} {J : SimpleGraph U}
  {H : SimpleGraph W} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {P : List V} {p₁ p₂ : V} {c₁ c₂ : W}

/-- The rung of a track from `a` to `b` is an induced path, and it meets the clique at `a` only in
its first vertex and the clique at `b` only in its last vertex. -/
theorem exists_rung_meeting_stars_once (φ : H.lineGraph ≃g G.induce K) {Q : List W} {a b : W}
    (hfrom : IsTrackFrom H Q a b) (h2 : 2 ≤ Q.length) :
    ∃ (R : List V) (r s : V), IsPathFrom G R r s ∧
      {x : V | x ∈ R} = edgeImage φ (trackEdges Q) ∧
      vertexStar φ a ∩ {x : V | x ∈ R} = {r} ∧ vertexStar φ b ∩ {x : V | x ∈ R} = {s} :=
  ⟨trackRung φ Q hfrom.isTrackList, _, _, trackRung_isPathFrom_ends φ hfrom h2,
    Set.ext fun _ => mem_trackRung_iff φ hfrom.isTrackList,
    star_inter_trackRung_first φ hfrom h2, star_inter_trackRung_last φ hfrom h2⟩

namespace StarStarContext

variable (h : StarStarContext J φ P p₁ p₂ c₁ c₂)

include h

/-- A branch that contains `c₁` and `c₂` can be read from `c₁` to `c₂`. -/
theorem orient_branch {q : List W} (hq : IsBranch H q) (h₁ : c₁ ∈ q) (h₂ : c₂ ∈ q) :
    ∃ Q, IsBranch H Q ∧ IsTrackFrom H Q c₁ c₂ := by
  have hq2 : 2 ≤ q.length := two_le_length_of_mem_ne h₁ h₂ h.stars_ne
  obtain ⟨b, Q, hQ, hfrom, hE⟩ :=
    hq.exists_from_end hq2 h₁ fun hi => hq.notMem_branchVertices c₁ hi h.star₁
  have hc₂ : c₂ = b := (hfrom.eq_or_eq_of_notMem_interior
    (mem_of_trackEdges_subset hq2 hE.ge h₂) fun hi =>
      hQ.notMem_branchVertices c₂ hi h.star₂).resolve_left h.stars_ne.symm
  exact ⟨Q, hQ, hc₂ ▸ hfrom⟩

variable {q : List W} (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂)
include hq hfrom

/-- In the setting of `StarStarContext`, if a branch joins `c₁` and `c₂`, then the two cliques meet
only on its rung. -/
theorem stars_inter_subset_rung [Finite U] :
    vertexStar φ c₁ ∩ vertexStar φ c₂ ⊆ edgeImage φ (trackEdges q) := by
  intro x hx
  obtain ⟨he, rfl⟩ := h.eq_edge_of_mem_star_inter hx
  exact (apply_mem_edgeImage_iff he).mpr (hq.mem_trackEdges_of_ends_mem h.cyclicallyThreeConnected
    hfrom he (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _))

end StarStarContext

end PaperLib.PerfectGraph
