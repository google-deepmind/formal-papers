/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# An odd hole through an odd path

Let `R` be an odd path from `r` to `s` in a Berge graph. Let `p` and `q` be nonadjacent vertices off
`R` with no neighbours in its interior, where `p` is adjacent to `r` and not to `s`, and `q` is
adjacent to `s` and not to `r`. This file shows that `p` and `q` have no common neighbour `d` off
`R` that has no neighbour on `R`. Otherwise `d-p-r-R-s-q-d` is a hole whose length is the length of
`R` plus four, which is odd.

## Main results

* `no_nonedge_with_common_neighbour`: no such common neighbour

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge and let `R` be an odd path from `r` to `s`. Let `p`, `q` and `d` be vertices
off `R` such that `p` is adjacent to `r` and not to `s`, `q` is adjacent to `s` and not to `r`, and
`p` and `q` are not adjacent and have no neighbours in the interior of `R`. If `d` is adjacent to
`p` and `q` and to no vertex of `R`, then we get a contradiction. -/
theorem no_nonedge_with_common_neighbour {G : SimpleGraph V} (hG : IsBerge G)
    {R : List V} {r s : V} (hR : IsPathFrom G R r s) (hodd : Odd (pathLength R))
    {p q d : V}
    (hrp : G.Adj r p) (hsp : ¬ G.Adj s p)
    (hsq : G.Adj s q) (hrq : ¬ G.Adj r q)
    (hpq : ¬ G.Adj p q)
    (hdp : G.Adj d p) (hdq : G.Adj d q)
    (hpR : p ∉ R) (hqR : q ∉ R) (hdR : d ∉ R)
    (hpint : ∀ w ∈ interior R, ¬ G.Adj p w)
    (hqint : ∀ w ∈ interior R, ¬ G.Adj q w)
    (hdnone : ∀ w ∈ R, ¬ G.Adj d w) : False := by
  classical
  have hsplit : ∀ w ∈ R, w = r ∨ w = s ∨ w ∈ interior R := by
    intro w hw
    by_cases h1 : w = r
    · exact Or.inl h1
    by_cases h2 : w = s
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ((mem_interior_iff_of_pathFrom hR).mpr ⟨hw, h1, h2⟩))
  have hpqne : p ≠ q := by rintro rfl; exact hrq hrp
  have hdpne : d ≠ p := fun h => G.irrefl (h ▸ hdp)
  have hdqne : d ≠ q := fun h => G.irrefl (h ▸ hdq)
  have hpathq : IsPathFrom G [q, d, p] q p := by
    refine ⟨isPathList_of_two_edges ?_ hdq.symm hdp (fun h => hpq h.symm), rfl, rfl⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      or_false, not_or, and_true]
    exact ⟨⟨Ne.symm hdqne, Ne.symm hpqne⟩, hdpne, not_false⟩
  have hdisj : ∀ w ∈ R, w ∉ [q, d, p] := by
    intro w hw hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hqR hw
    · exact hdR hw
    · exact hpR hw
  have hcross : ∀ w ∈ R, ∀ z ∈ [q, d, p],
      (G.Adj w z ↔ (w = s ∧ z = q) ∨ (w = r ∧ z = p)) := by
    intro w hw z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · constructor
      · intro hadj
        rcases hsplit w hw with rfl | rfl | h
        · exact absurd hadj hrq
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd hadj.symm (hqint w h)
      · rintro (⟨rfl, -⟩ | ⟨-, h⟩)
        · exact hsq
        · exact absurd h.symm hpqne
    · constructor
      · intro hadj; exact absurd hadj.symm (hdnone w hw)
      · rintro (⟨-, h⟩ | ⟨-, h⟩)
        · exact absurd h hdqne
        · exact absurd h hdpne
    · constructor
      · intro hadj
        rcases hsplit w hw with rfl | rfl | h
        · exact Or.inr ⟨rfl, rfl⟩
        · exact absurd hadj hsp
        · exact absurd hadj.symm (hpint w h)
      · rintro (⟨-, h⟩ | ⟨rfl, -⟩)
        · exact absurd h hpqne
        · exact hrp
  have hlen : 4 ≤ R.length + [q, d, p].length := by
    have := path_length_pos hR.1
    simp only [List.length_cons, List.length_nil]
    omega
  have hhole : IsHoleList G (R ++ [q, d, p]) :=
    glue_hole hR hpathq hdisj hcross hlen
  have heven := hG.even_of_isHoleList hhole
  rw [holeLength, List.length_append] at heven
  simp only [List.length_cons, List.length_nil] at heven
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hR.1
  rw [Nat.even_iff] at heven
  rw [Nat.odd_iff] at hodd
  omega

end PaperLib.PerfectGraph
