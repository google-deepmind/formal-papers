/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.LeftStarBanister.BanisterInPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Connected sets with a left star

Let `F` be a connected set outside the strip of a maximal staircase that contains a left star and
has an attachment in `B ∪ C`. Then `F` contains a major vertex or a banister. Here `F` may meet the
banister of the staircase.

## Main results

* `major_or_banister_of_leftStar_attachment`: a major vertex or a banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.3)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Transport a banister obtained after exchanging the two ends of the staircase back to the
original orientation. -/
private theorem banister_of_swapped {G : SimpleGraph V} {A C B : Set V} {u v : V}
    {R : List V} (h : IsBanister G B C A u R v) :
    IsBanister G A C B v R.reverse u := by
  obtain ⟨hpath, hout, hleft, hright, hanti⟩ := h
  refine ⟨isPathFrom_reverse hpath, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hwR : w ∈ R := List.mem_reverse.mp hw
    simpa [Set.union_comm A B] using hout w hwR
  · exact
      isRightStar_swap.mp hright
  · exact
      isLeftStar_swap.mp hleft
  · intro w hw
    have hwR := mem_interior_reverse.mp hw
    simpa [Set.union_comm A B] using hanti hwR

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be maximal, and let `F` be a connected set outside `A ∪ B ∪ C` that contains a left star
and has an attachment in `B ∪ C`. Then `F` contains a major vertex or a banister. This is statement
12.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem major_or_banister_of_leftStar_attachment [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    (F : Set V) (hFS : F ⊆ (A ∪ B ∪ C)ᶜ) (hFconn : ConnectedSet G F)
    (hFstar : ∃ u ∈ F, IsLeftStar G A C B u)
    (hFatt : (attachments G F (B ∪ C)).Nonempty) :
    (∃ w ∈ F, MajorForStaircase G A C B R₀ w) ∨
    (∃ (u v : V) (R : List V), (∀ w ∈ R, w ∈ F) ∧ IsBanister G A C B u R v) := by
  classical
  by_cases hmaj : ∃ w ∈ F, MajorForStaircase G A C B R₀ w
  · exact Or.inl hmaj
  refine Or.inr ?_
  have hCand : LeftStarCandidate G A C B F :=
    ⟨hFS, hFconn, hFstar, hFatt⟩
  obtain ⟨F', f, f₁, fk, hsub, hmin, hFf, hpath, hlen, horient⟩ :=
    exists_minimal_leftStarCandidate_path G A C B F hCand
  rcases horient with
    ⟨hCand', hstar, hstaruniq, hatt, hattuniq⟩ |
      ⟨hCand', hstar, hstaruniq, hatt, hattuniq⟩
  · -- The selected set has the displayed orientation.
    have hnomaj : ∀ w ∈ F', ¬ MajorForStaircase G A C B R₀ w := by
      intro w hw hw'
      exact hmaj ⟨w, hsub hw, hw'⟩
    have hS : MinimalLeftStarPath G A C B R₀ F' f f₁ fk :=
      ⟨hCand', hmin, hFf, hpath, hlen, hstar, hstaruniq, hatt, hattuniq, hnomaj⟩
    obtain ⟨u, v, R, hRF', hban⟩ :=
      exists_banister_of_minimalLeftStarPath G hG hK4 hprism hbreaker A C B a₀ b₀
          R₀ hK
        F' f f₁ fk hS
    exact ⟨u, v, R, fun w hw => hsub (hRF' w hw), hban⟩
  · -- The whole argument is run after exchanging `A` and `B`.
    have hKswap : MaximalStaircase G B C A b₀ R₀.reverse a₀ :=
      maximalStaircase_swap.mp hK
    have hminswap :
        ∀ F'' ⊆ F',
          (LeftStarCandidate G B C A F'' ∨
            LeftStarCandidate G A C B F'') → F'' = F' := by
      intro F'' hF'' hor
      exact hmin F'' hF'' (hor.elim Or.inr Or.inl)
    have hnomaj : ∀ w ∈ F', ¬ MajorForStaircase G B C A R₀.reverse w := by
      intro w hw hw'
      exact hmaj ⟨w, hsub hw,
        majorForStaircase_swap.mpr hw'⟩
    have hS : MinimalLeftStarPath G B C A R₀.reverse F' f f₁
        fk :=
      ⟨hCand', hminswap, hFf, hpath, hlen, hstar, hstaruniq, hatt, hattuniq, hnomaj⟩
    obtain ⟨u, v, R, hRF', hban⟩ :=
      exists_banister_of_minimalLeftStarPath G hG hK4 hprism hbreaker B C A b₀ a₀
        R₀.reverse hKswap F' f f₁ fk hS
    exact ⟨v, u, R.reverse, fun w hw => hsub (hRF' w (List.mem_reverse.mp hw)),
      banister_of_swapped hban⟩

end PaperLib.PerfectGraph
