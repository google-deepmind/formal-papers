/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.MinimalWindow
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Datum.Compose
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.CommonNeighbourParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.CommonOuterNeighbour
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.TwoRoutesAroundWindow
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowDeletion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.WindowEdgesExhausted
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackParity
import Mathlib.Tactic.TypeStar

/-!
# The two parity cases for a window

This file splits on whether the two ends of a shortest window meeting every edge of `X` lie on the
same side of the bipartition. The same side is impossible. On different sides, every edge at a
window end that is not in the window is in `X`.

## Main results

* `same_biparity_impossible`: the window ends do not lie on the same side
* `different_biparity_exhaustion`: on different sides, all edges at the window ends are in `X`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- Any two vertices in a bipartite graph have either the same or different biparity. -/
theorem same_or_different_biparity (H : SimpleGraph W) (hbip : H.IsBipartite) (u v : W) :
    SameBiparity H u v ∨ DifferentBiparity H u v := by
  obtain ⟨col⟩ :=
    exists_boolColoring_of_isBipartite
        hbip
  by_cases huv : col u = col v
  · left
    intro q hq
    exact (even_pathLength_iff col hq).2
        huv
  · right
    intro q hq
    apply Nat.not_even_iff_odd.mp
    intro heven
    exact huv
      ((even_pathLength_iff col hq).1
          heven)

/-- Let `C` be a stretch of a branch such that every edge of `X` outside `C` is at an end of `C`,
and both ends have an edge of `X` outside `C`. If `X` has two disjoint edges and there is no even
track between edges of `X`, then the ends of `C` do not lie on the same side of the bipartition. -/
theorem same_biparity_impossible [Finite W] (H : SimpleGraph W) (hc3 : CyclicallyThreeConnected H)
    (X : Set (Sym2 W)) (hnotrack : NoEvenTrackBetweenEdges H X)
    (hdisj : TwoDisjointEdges X) {B : List W} (hB : IsBranch H B) {i j : ℕ}
    (hij : i < j) (hj : j < B.length)
    (hA₁ : (markedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[i]).Nonempty)
    (hA₂ : (markedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[j]).Nonempty)
    (houtside : X \ trackEdges ((B.drop i).take (j - i + 1)) ⊆
      H.incidenceSet B[i] ∪ H.incidenceSet B[j])
    (hsame : SameBiparity H B[i] B[j]) : False := by
  classical
  obtain ⟨a, hAeq₁, hAeq₂⟩ :=
    common_outer_neighbor
      H hc3 X hnotrack hB hij hj hA₁ hA₂ houtside hsame
  let C := (B.drop i).take (j - i + 1)
  have hC : IsTrackFrom H C B[i] B[j] := isTrackFrom_slice hB.1 hj (by omega)
  have hClen : 3 ≤ C.length := by
    have hlen : C.length = j - i + 1 := length_slice B (by omega) hj
    have heven := hsame C hC
    rw [pathLength, Nat.even_iff] at heven
    omega
  have he₁ : s(B[i], a) ∈ markedEdgesOffTrack H X C B[i] := by rw [hAeq₁]; simp
  have he₂ : s(B[j], a) ∈ markedEdgesOffTrack H X C B[j] := by rw [hAeq₂]; simp
  obtain ⟨⟨⟨hadj₁, _⟩, he₁X⟩, he₁C⟩ := he₁
  obtain ⟨⟨⟨hadj₂, _⟩, he₂X⟩, he₂C⟩ := he₂
  have haC : a ∉ C := by
    intro ha
    have haint := outside_edge_ends
      hB hij hj hadj₁ he₁C a (Sym2.mem_mk_right _ _)
    rcases mem_ends_of_mem hC.2.1 hC.2.2 ha
        haint with h | h
    · exact hadj₁.ne h.symm
    · exact hadj₂.ne h.symm
  have houtpair : X \ trackEdges C ⊆ {s(B[i], a), s(B[j], a)} := by
    intro e he
    rcases houtside he with h | h
    · have hA : e ∈ markedEdgesOffTrack H X C B[i] := ⟨⟨h, he.1⟩, he.2⟩
      rw [hAeq₁] at hA
      exact Or.inl hA
    · have hA : e ∈ markedEdgesOffTrack H X C B[j] := ⟨⟨h, he.1⟩, he.2⟩
      rw [hAeq₂] at hA
      exact Or.inr hA
  have hCX : ∃ e ∈ trackEdges C, e ∈ X := by
    obtain ⟨e, he, f, hf, hdisjoint⟩ := hdisj
    by_cases heC : e ∈ trackEdges C
    · exact ⟨e, heC, he⟩
    by_cases hfC : f ∈ trackEdges C
    · exact ⟨f, hfC, hf⟩
    have hcommon : ∀ d ∈ X, d ∉ trackEdges C → a ∈ d := by
      intro d hd hdC
      rcases houtpair ⟨hd, hdC⟩ with h | h <;> rw [h] <;> simp
    exact (hdisjoint a ⟨hcommon e he heC, hcommon f hf hfC⟩).elim
  obtain ⟨R, S, hR, hS, hRlen, hSlen, haR, hc₂S, hRmeet, hSmeet, havoid⟩ :=
    common_neighbor_routes
      H hc3 hB hij hj hClen hadj₁ hadj₂ he₁C he₂C
  have hclean : ∀ e ∈ trackEdges R ∪ trackEdges S, e ∉ X := by
    intro e he heX
    have hnot := Set.disjoint_left.mp havoid he
    by_cases heC : e ∈ trackEdges C
    · exact hnot (Or.inl heC)
    · exact hnot (Or.inr (houtpair ⟨heX, heC⟩))
  exact two_routes_contradiction
    hnotrack hC hClen hsame hR hS (by omega) (by omega) haC haR hc₂S hRmeet hSmeet
    hadj₁ hadj₂ he₁X he₂X
    (fun e he => hclean e (Or.inl he)) (fun e he => hclean e (Or.inr he)) hCX

/-- Let `C` be a stretch of a branch such that every edge of `X` outside `C` is at an end of `C`,
and both ends have an edge of `X` outside `C`. If there is no even track between edges of `X` and
the ends of `C` lie on different sides of the bipartition, then every edge at an end of `C` that is
not in `C` is in `X`. -/
theorem different_biparity_exhaustion [Finite W] (H : SimpleGraph W) (hbip : H.IsBipartite)
    (hc3 : CyclicallyThreeConnected H) (X : Set (Sym2 W))
    (hnotrack : NoEvenTrackBetweenEdges H X) {B : List W} (hB : IsBranch H B) {i j : ℕ}
    (hij : i < j) (hj : j < B.length)
    (hA₁ : (markedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[i]).Nonempty)
    (hA₂ : (markedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[j]).Nonempty)
    (houtside : X \ trackEdges ((B.drop i).take (j - i + 1)) ⊆
      H.incidenceSet B[i] ∪ H.incidenceSet B[j])
    (hdiff : DifferentBiparity H B[i] B[j]) :
    unmarkedEdgesOffTrack H X ((B.drop i).take (j - i + 1)) B[i] ∪ unmarkedEdgesOffTrack H X
        ((B.drop i).take (j - i + 1)) B[j] = ∅ := by
  classical
  apply exhaustion_of_connectivity
    H hbip hc3 X hnotrack hB hij hj hA₁ hA₂ houtside hdiff
  · exact complement_connected
      H hc3 hB hij hj
  · intro e he u v heq
    subst e
    apply complement_delete_incident_connected
      H hc3 hB hij hj
    rcases he with he | he
    · exact Or.inl he.1.1
    · exact Or.inr he.1.1

end PaperLib.PerfectGraph
