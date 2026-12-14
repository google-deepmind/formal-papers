/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.NineVertexDegrees
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.NineVertices
import Mathlib.Tactic.TypeStar

/-!
# A long odd prism rules out the nine-vertex even prism

Let `G` be Berge and contain a long odd prism. This file shows that neither `G` nor its complement
is an even prism on nine vertices. The degree pattern forced by the long odd prism does not match
that of the nine-vertex even prism or its complement.

## Main results

* `not_nine_vertex_evenPrism_of_long_odd_prism`: no nine-vertex even prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- If `G` is Berge and contains a long odd prism, then neither `G` nor `Gᶜ` is an even prism whose
three paths cover all of its nine vertices. -/
theorem not_nine_vertex_evenPrism_of_long_odd_prism
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hprism : ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsLongPrism G s t R₁ R₂ R₃ ∧ IsOddPrism G s t R₁ R₂ R₃) :
    ¬ ((∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G a b P₁ P₂ P₃ ∧
          {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ P₃} = Set.univ) ∧
      Nat.card V = 9) ∧
    ¬ ((∃ (a b : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism Gᶜ a b P₁ P₂ P₃ ∧
          {v : V | v ∈ P₁} ∪ {v : V | v ∈ P₂} ∪ {v : V | v ∈ P₃} = Set.univ) ∧
      Nat.card V = 9) := by
  have := Fintype.ofFinite V
  classical
  constructor
  · rintro ⟨⟨a, b, P₁, P₂, P₃, heven, hcover⟩, hcard⟩
    rcases exists_degree_profile_of_long_odd_prism G hG hcard hprism with
      ⟨W, hWcard, hdegreeThree, hdegreeTwo⟩
    have hbounds :=
      induce_degree_bounds_of_nine_vertex_evenPrism G hcard
        ⟨a, b, P₁, P₂, P₃, heven, hcover⟩ W hWcard
    omega
  · rintro ⟨⟨a, b, P₁, P₂, P₃, heven, hcover⟩, hcard⟩
    rcases exists_degree_profile_of_long_odd_prism G hG hcard hprism with
      ⟨W, hWcard, hdegreeThree, hdegreeTwo⟩
    have hbounds :=
      induce_degree_bounds_of_nine_vertex_evenPrism Gᶜ hcard
        ⟨a, b, P₁, P₂, P₃, heven, hcover⟩ W hWcard
    rw [compl_compl] at hbounds
    have hdegreeTwoNonempty :
        {w : W |
          letI : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
          (G.induce W).degree w = 2}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.ncard_empty] at hdegreeTwo
      omega
    rcases hdegreeTwoNonempty with ⟨w, hw⟩
    let : Fintype ((G.induce W).neighborSet w) := Fintype.ofFinite _
    have hw' : (G.induce W).degree w = 2 := by
      simpa only [Set.mem_ofPred_eq] using hw
    have hlower : 4 ≤ (G.induce W).degree w := hbounds.2 w
    omega

end PaperLib.PerfectGraph
