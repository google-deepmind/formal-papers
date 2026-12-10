/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.TwoStarsContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.AdjacentStarPaths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.HoleCompletion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.TwoStars.NonadjacentStars
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The three constructions of the two-clique case

Each result here builds paths of the appearance from tracks of `H` and closes them through `F`. Two
of them give two holes of different parity. The third, for adjacent cliques that `p₁` and `p₂` see
completely outside the rung, shows that `P` and the rung have the same parity.

## Main results

* `holes_of_nonadjacent_stars`: two holes when no branch joins `c₁` and `c₂`
* `even_path_iff_even_rung_of_stars_complete`: the parity of `P` and the rung agree
* `holes_of_adjacent_stars`: two holes when a branch joins `c₁` and `c₂`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {m n : ℕ} {J : SimpleGraph (Fin m)}
  {H : SimpleGraph (Fin n)} {K : Set V} {φ : H.lineGraph ≃g G.induce K}
  {N : Fin n → Set V} {F : Set V} {P : List V} {p₁ p₂ : V} {c₁ c₂ : Fin n}

variable (h : StarStarContext G m J n H K φ N F P p₁ p₂ c₁ c₂)

include h

/-- If no branch contains both `c₁` and `c₂`, and some vertex of one clique is not adjacent to the
corresponding end of `P`, then `G` has two holes of different parity. -/
theorem holes_of_nonadjacent_stars [Finite V]
    (hnb : ¬ ∃ q : List (Fin n), IsBranch H q ∧ c₁ ∈ q ∧ c₂ ∈ q)
    (hB : (∃ x ∈ N c₁, ¬ G.Adj p₁ x) ∨ (∃ x ∈ N c₂, ¬ G.Adj p₂ x)) :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧ C.length % 2 ≠ D.length % 2 := by
  exact holes_of_no_branch_between_stars h hnb hB

variable {q : List (Fin n)} {R : List V} {r₁ r₂ : V}

/-- Let `c₁` and `c₂` be joined by a branch with rung `R`. If `p₁` is complete to the clique at `c₁`
minus `r₁` and `p₂` is complete to the clique at `c₂` minus `r₂`, then `P` and `R` have lengths of
the same parity. Both close into holes with a path through the rest of a cycle of `J`. -/
theorem even_path_iff_even_rung_of_stars_complete [Finite V]
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hq2 : 2 ≤ q.length)
    (hR : IsPathFrom G R r₁ r₂)
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    (hi₁ : N c₁ ∩ {x : V | x ∈ R} = {r₁}) (hi₂ : N c₂ ∩ {x : V | x ∈ R} = {r₂})
    (hA₁ : ∃ x ∈ N c₁ \ {r₁}, G.Adj p₁ x) (hA₂ : ∃ x ∈ N c₂ \ {r₂}, G.Adj p₂ x)
    (hB₁ : ∀ x ∈ N c₁ \ {r₁}, G.Adj p₁ x) (hB₂ : ∀ x ∈ N c₂ \ {r₂}, G.Adj p₂ x) :
    (Even (pathLength P) ↔ Even (pathLength R)) := by
  classical
  obtain ⟨T, a₁, a₂, hT, hTK, hT3, ha₁, hp₁, ha₂, hp₂, hint⟩ :=
    exists_crossPath h hq hfrom hq2 hRset hi₁ hi₂ hB₁ hB₂
  have hinterR := inter_subset_rung h hq hfrom hq2 hRset
  have ha₁ne : a₁ ≠ r₁ := by simpa using ha₁.2
  have ha₂ne : a₂ ≠ r₂ := by simpa using ha₂.2
  have ha₁R : a₁ ∉ R := not_mem_rung₁ hi₁ ha₁.1 ha₁ne
  have ha₂R : a₂ ∉ R := not_mem_rung₂ hi₂ ha₂.1 ha₂ne
  have ha₂not₁ : a₂ ∉ N c₁ := fun hc => ha₂R (hinterR ⟨hc, ha₂.1⟩)
  have ha₁not₂ : a₁ ∉ N c₂ := fun hc => ha₁R (hinterR ⟨ha₁.1, hc⟩)
  have hTR : ∀ x ∈ T, x ∉ R := by
    intro x hx
    by_cases hx₁ : x = a₁
    · exact hx₁ ▸ ha₁R
    by_cases hx₂ : x = a₂
    · exact hx₂ ▸ ha₂R
    · exact (hint x hx hx₁ hx₂).2.2
  have hTedge : ∀ x ∈ T, x ∉ edgeImage φ (trackEdges q) := by
    intro x hx hmem
    have hxR : x ∈ {y : V | y ∈ R} := by rw [hRset]; exact hmem
    exact hTR x hx hxR
  have hr₁ := mem_rung₁ hi₁
  have hr₂ := mem_rung₂ hi₂
  have hcross : ∀ x ∈ T, ∀ y ∈ R, (G.Adj x y ↔ (x = a₂ ∧ y = r₂) ∨ (x = a₁ ∧ y = r₁)) := by
    intro x hx y hy
    constructor
    · intro hadj
      have hyE : y ∈ edgeImage φ (trackEdges q) := by rw [← hRset]; exact hy
      rcases mem_end_star_of_adj_rung (StarStarContext.star_eq h) hq hfrom (hTK x hx) (hTedge x hx)
          hyE hadj with
        ⟨hx₁, hy₁⟩ | ⟨hx₂, hy₂⟩
      · have hyr : y = r₁ := by
          have hmem : y ∈ N c₁ ∩ {z : V | z ∈ R} := ⟨hy₁, hy⟩
          rw [hi₁] at hmem
          exact hmem
        by_cases hxa₁ : x = a₁
        · exact Or.inr ⟨hxa₁, hyr⟩
        by_cases hxa₂ : x = a₂
        · exact absurd (hxa₂ ▸ hx₁) ha₂not₁
        · exact absurd hx₁ (hint x hx hxa₁ hxa₂).1
      · have hyr : y = r₂ := by
          have hmem : y ∈ N c₂ ∩ {z : V | z ∈ R} := ⟨hy₂, hy⟩
          rw [hi₂] at hmem
          exact hmem
        by_cases hxa₂ : x = a₂
        · exact Or.inl ⟨hxa₂, hyr⟩
        by_cases hxa₁ : x = a₁
        · exact absurd (hxa₁ ▸ hx₂) ha₁not₂
        · exact absurd hx₂ (hint x hx hxa₁ hxa₂).2.1
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact star_adj (StarStarContext.star_eq h) c₂ ha₂.1 hr₂.1 ha₂ne
      · exact star_adj (StarStarContext.star_eq h) c₁ ha₁.1 hr₁.1 ha₁ne
  have hRpos : 0 < R.length := path_length_pos hR.isPathList
  have hC : IsHoleList G (T ++ R.reverse) :=
    hole_of_two_paths hT hR hTR hcross (by omega)
  have hcompl : PathCompletion G K (N c₁ ∩ N c₂) p₁ p₂ T a₁ a₂ := by
    refine ⟨hT, hTK, hp₁, hp₂, ?_, ?_, ?_, ?_⟩
    · intro x hx hadj
      have hxN : x ∈ N c₁ := StarStarContext.first_adj_mem h (hTK x hx) hadj
      by_cases hxa₁ : x = a₁
      · exact hxa₁
      by_cases hxa₂ : x = a₂
      · exact absurd (hxa₂ ▸ hxN) ha₂not₁
      · exact absurd hxN (hint x hx hxa₁ hxa₂).1
    · intro x hx hadj
      have hxN : x ∈ N c₂ := StarStarContext.last_adj_mem h (hTK x hx) hadj
      by_cases hxa₂ : x = a₂
      · exact hxa₂
      by_cases hxa₁ : x = a₁
      · exact absurd (hxa₁ ▸ hxN) ha₁not₂
      · exact absurd hxN (hint x hx hxa₁ hxa₂).2.1
    · intro x hx hmem
      exact hTR x hx (hinterR hmem)
    · intro hcon
      exact ha₁R (hinterR ⟨ha₁.1, hcon ▸ ha₂.1⟩)
  have hD : IsHoleList G (T ++ P.reverse) := isHoleList_of_pathCompletion h hcompl
  have hCe := (StarStarContext.berge h).even_of_isHoleList hC
  have hDe := (StarStarContext.berge h).even_of_isHoleList hD
  have hP2 := StarStarContext.two_le_length h
  simp only [holeLength, List.length_append, List.length_reverse, Nat.even_iff] at hCe hDe
  simp only [pathLength, Nat.even_iff]
  omega

/-- Let `c₁` and `c₂` be joined by a branch with rung `R`, and suppose some vertex of one clique
outside the rung is not adjacent to the corresponding end of `P`. Then `G` has two holes of
different parity. -/
theorem holes_of_adjacent_stars [Finite V]
    (hq : IsBranch H q) (hfrom : IsTrackFrom H q c₁ c₂) (hq2 : 2 ≤ q.length)
    (hR : IsPathFrom G R r₁ r₂)
    (hRset : {x : V | x ∈ R} = edgeImage φ (trackEdges q))
    (hi₁ : N c₁ ∩ {x : V | x ∈ R} = {r₁}) (hi₂ : N c₂ ∩ {x : V | x ∈ R} = {r₂})
    (hA₁ : ∃ x ∈ N c₁ \ {r₁}, G.Adj p₁ x) (hA₂ : ∃ x ∈ N c₂ \ {r₂}, G.Adj p₂ x)
    (hB : (∃ x ∈ N c₁ \ {r₁}, ¬ G.Adj p₁ x) ∨ (∃ x ∈ N c₂ \ {r₂}, ¬ G.Adj p₂ x)) :
    ∃ C D : List V, IsHoleList G C ∧ IsHoleList G D ∧ C.length % 2 ≠ D.length % 2 := by
  classical
  by_cases hw : ∃ w : Fin n, (∀ x ∈ N c₁ \ {r₁}, G.Adj p₁ x → x ∈ N w) ∧
      (∀ x ∈ N c₂ \ {r₂}, G.Adj p₂ x → x ∈ N w)
  · exact covered_holes h hq hfrom hq2 hR hRset hi₁ hi₂ hA₁ hA₂ hB hw
  · exact holes_of_not_covered h hq hfrom hq2 hRset hi₁ hi₂
      hA₁ hA₂ hB hw

end PaperLib.PerfectGraph
