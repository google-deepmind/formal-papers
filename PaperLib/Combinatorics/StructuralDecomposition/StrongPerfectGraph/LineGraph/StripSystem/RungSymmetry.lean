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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.RungBranch
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Branches
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Isomorphism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackEdges
import Mathlib.Tactic.TypeStar

/-!
# A choice of rungs forming a line graph is symmetric

For each edge `uv` of `J`, a choice of rungs picks a `uv`-rung `R u v`. This file shows that if the
choice forms a line graph, then `R v u` is the reverse of `R u v`. The two rungs come from branches
of `H` with the same ends, so they have the same vertices and the same path.

## Main results

* `rungChoice_of_formsLineGraph`: the rungs are symmetric

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `(S, N)` be a `J`-strip system with `J` 3-connected, and let the rungs `R` form `L(H)`. Then
`R` is a choice of rungs: for every edge `uv` of `J`, the rung `R v u` is the reverse of `R u v`. -/
theorem rungChoice_of_formsLineGraph {V U W : Type*} [Finite U] [Finite W] {G : SimpleGraph V}
    {J : SimpleGraph U} (hJ : J.IsVertexConnected 3) {S : U → U → Set V} {N : U → Set V}
    (hSN : IsJStripSystem G J S N) {H : SimpleGraph W} {R : U → U → List V}
    (hForms : FormsLineGraph G J S N R H) : RungChoice G J S N R := by
  have hc3 := hForms.isAppearance.isBipartiteSubdivision.1.cyclicallyThreeConnected hJ
  obtain ⟨φ⟩ := hForms.isAppearance.nonempty_iso
  obtain ⟨ι, B, hB⟩ := exists_branch_dictionary hJ hSN hForms φ
  refine ⟨hForms.isUVRung, fun u v huv => ?_⟩
  have hBuv := hB.isBranch huv
  have hBvu := hB.isBranch huv.symm
  have hBuvFrom := hB.isTrackFrom huv
  have hBvuFrom := hB.isTrackFrom huv.symm
  -- the branches of the two rungs have the same ends, so the two rungs have the same vertices
  have hBE : trackEdges (B v u) = trackEdges (B u v) :=
    hc3.trackEdges_eq_of_two_common hBvu hBuv
      (hBvuFrom.two_le_length_iff.mp (hc3.two_le_length_of_isBranch hBvu))
      (List.mem_of_mem_head? hBvuFrom.head?_eq) (List.mem_of_getLast? hBvuFrom.getLast?_eq)
      (List.mem_of_getLast? hBuvFrom.getLast?_eq) (List.mem_of_mem_head? hBuvFrom.head?_eq)
  have hmem : ∀ x ∈ R v u, x ∈ R u v := by
    have h := hB.edgeImage_eq huv.symm
    rw [hBE, hB.edgeImage_eq huv] at h
    exact fun x hx => h.superset hx
  obtain ⟨s, t, hp, hs, ht⟩ := (hForms.isUVRung u v huv).exists_isPathFrom
  obtain ⟨s', t', hq, hs', ht'⟩ := (hForms.isUVRung v u huv.symm).exists_isPathFrom
  obtain ⟨hs'R, ht'R⟩ := hq.ends_mem
  -- a rung has only one vertex in `N u` and only one vertex in `N v`
  have hst : t' = s := (hs t' (hmem t' ht'R)).mp ((ht' t' ht'R).mpr rfl)
  have hts : s' = t := (ht s' (hmem s' hs'R)).mp ((hs' s' hs'R).mpr rfl)
  subst hst hts
  exact hq.eq_of_subset hp.reverse fun x hx =>
    List.mem_reverse.mpr (hmem x hx)

end PaperLib.PerfectGraph
