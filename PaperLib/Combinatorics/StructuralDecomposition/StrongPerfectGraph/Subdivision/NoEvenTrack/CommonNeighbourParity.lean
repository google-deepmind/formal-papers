/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.NoEvenTrackOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.TrackSlice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.CleanTrackJoin
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.NoEvenTrack.FirstMarkedEdge
import Mathlib.Tactic.TypeStar

/-!
# Two routes through a common neighbour

This file treats the case where the ends `c₁, c₂` of the window lie on the same side of the
bipartition and have a common neighbour `a` with `c₁a` and `c₂a` in `X`. Two routes from `c₁` force
a starting piece of the window to be both even and odd.

## Main results

* `two_routes_contradiction`: two routes through a common neighbour give a contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {W : Type*}

/-- The same track shows that the final edge of `C` cannot belong to `X` at all. -/
private theorem last_edge_not_X {H : SimpleGraph W} {X : Set (Sym2 W)}
    (hnotrack : NoEvenTrackBetweenEdges H X) {C R : List W} {c₁ c₂ a : W}
    (hC : IsTrackFrom H C c₁ c₂) (hClen : 3 ≤ C.length)
    (hsame : SameBiparity H c₁ c₂) (hR : IsTrackFrom H R c₁ c₂) (hRlen : 2 ≤ R.length)
    (hmeet : ∀ w ∈ R, w ∈ C → w = c₁ ∨ w = c₂)
    (haC : a ∉ C) (haR : a ∉ R) (hadj : H.Adj c₁ a) (haX : s(c₁, a) ∈ X)
    (hclean : ∀ e ∈ trackEdges R, e ∉ X) :
    s(C[C.length - 2], C[C.length - 1]) ∉ X := by
  classical
  intro hX
  obtain ⟨⟨-, hCnd, hCadj⟩, -, hClast⟩ := id hC
  let d := C[C.length - 2]'(by omega)
  have hdC : d ∈ C := List.getElem_mem _
  have hdc₁ : d ≠ c₁ := by
    intro h
    have hidx := hCnd.getElem_inj_iff.mp (h.trans (track_head hC (by omega)).symm)
    omega
  have hdc₂ : d ≠ c₂ := by
    intro h
    have hidx := hCnd.getElem_inj_iff.mp
      (h.trans (track_getLast hC (List.length_pos_of_ne_nil hC.1.1)).symm)
    omega
  have hdR : d ∉ R := by
    intro h
    exact (hmeet d h hdC).elim hdc₁ hdc₂
  have hdcadj : H.Adj d c₂ := by
    have h := hCadj (C.length - 2) (by omega)
    rw [getElem_eq_of_index_eq C (by omega : C.length - 2 + 1 = C.length - 1)
      (by omega) (by omega), track_getLast hC (List.length_pos_of_ne_nil hC.1.1)] at h
    exact h
  have hP := isTrackFrom_pair hdcadj
  have hcommon : ∀ w ∈ [d, c₂], w ∈ R.reverse → w = c₂ := by
    intro w hw hwR
    rcases List.mem_cons.mp hw with h | h
    · exact (hdR (h ▸ List.mem_reverse.mp hwR)).elim
    · exact List.mem_singleton.mp h
  have haP : a ∉ [d, c₂] := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact haC (h ▸ hdC)
    · exact haC ((List.mem_singleton.mp h) ▸ List.mem_of_mem_getLast? hClast)
  have hodd := clean_join_odd hnotrack hP (isTrackFrom_reverse hR) (by simp)
    (by simpa using hRlen) hcommon haP (by simpa using haR) hadj
    (by simpa only [List.getElem_cons_zero, List.getElem_cons_succ, d,
      track_getLast hC (List.length_pos_of_ne_nil hC.1.1)] using hX) haX
    (by
      rintro e ⟨k, hk, rfl⟩ _
      have hk0 : k = 0 := by simpa using hk
      subst k
      rfl)
    (by simpa only [trackEdges_reverse] using hclean)
  have heven := hsame R hR
  simp only [pathLength, List.length_cons, List.length_nil, List.length_reverse,
    Nat.even_iff, Nat.odd_iff] at hodd heven
  omega

/-- Let `C` be a track from `c₁` to `c₂` that contains an edge of `X`, with `c₁, c₂` on the same
side of the bipartition, and let `a` be a common neighbour of `c₁, c₂` off `C` with `c₁a` and `c₂a`
in `X`. Then there are no tracks `R` from `c₁` to `c₂` and `S` from `c₁` to `a` with no edge in `X`
that meet `C` only as stated. A starting piece of `C` whose only edge in `X` is its first edge,
followed by `R` and `c₂a`, must have odd length. The same piece followed by `S` and `ac₂` must also
have odd length, which is impossible since `R` is even and `S` is odd. -/
theorem two_routes_contradiction {H : SimpleGraph W} {X : Set (Sym2 W)}
    (hnotrack : NoEvenTrackBetweenEdges H X) {C R S : List W} {c₁ c₂ a : W}
    (hC : IsTrackFrom H C c₁ c₂) (hClen : 3 ≤ C.length)
    (hsame : SameBiparity H c₁ c₂) (hR : IsTrackFrom H R c₁ c₂)
    (hS : IsTrackFrom H S c₁ a) (hRlen : 2 ≤ R.length) (hSlen : 2 ≤ S.length)
    (haC : a ∉ C) (haR : a ∉ R) (hc₂S : c₂ ∉ S)
    (hRmeet : ∀ w ∈ R, w ∈ C → w = c₁ ∨ w = c₂)
    (hSmeet : ∀ w ∈ S, w ∈ C → w = c₁)
    (hadj₁ : H.Adj c₁ a) (hadj₂ : H.Adj c₂ a)
    (hX₁ : s(c₁, a) ∈ X) (hX₂ : s(c₂, a) ∈ X)
    (hRclean : ∀ e ∈ trackEdges R, e ∉ X) (hSclean : ∀ e ∈ trackEdges S, e ∉ X)
    (hCX : ∃ e ∈ trackEdges C, e ∈ X) : False := by
  classical
  have hlast := last_edge_not_X hnotrack hC hClen hsame hR hRlen hRmeet
    haC haR hadj₁ hX₁ hRclean
  obtain ⟨P, d, hPlen, hP, hPmem, hc₂P, hPfirst, hPclean⟩ :=
    exists_initial_clean hC hClen hCX hlast
  have hcommonR : ∀ w ∈ P, w ∈ R → w = c₁ := by
    intro w hw hwR
    rcases hRmeet w hwR (hPmem w hw) with h | h
    · exact h
    · exact (hc₂P (h ▸ hw)).elim
  have hcommonS : ∀ w ∈ P, w ∈ S → w = c₁ :=
    fun w hw hwS => hSmeet w hwS (hPmem w hw)
  have haP : a ∉ P := fun h => haC (hPmem a h)
  have hoddR := clean_join_odd hnotrack hP hR hPlen hRlen hcommonR haP haR
    hadj₂ hPfirst hX₂ hPclean hRclean
  have hoddS := clean_join_odd hnotrack hP hS hPlen hSlen hcommonS hc₂P hc₂S
    hadj₂.symm hPfirst (by simpa only [Sym2.eq_swap] using hX₂) hPclean hSclean
  have hevenR := hsame R hR
  have hevenS := hsame _ (isTrackFrom_concat hS hadj₂.symm hc₂S)
  simp only [pathLength, List.length_append, List.length_singleton, Nat.even_iff,
    Nat.odd_iff] at hevenR hevenS hoddR hoddS
  omega

end PaperLib.PerfectGraph
