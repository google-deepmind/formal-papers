/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.AttachmentOutcome
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.Labels
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.OddLengths
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.LeapPairs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.NotSaturated
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Knot.ShortPaths.Saturated
import Mathlib.Tactic.TypeStar

/-!
# Attachments when every vertex is major

Let a knot in a Berge graph have paths of length one, and let at least one antipath be longer. In
the complement the knot has antipaths of length one, so its vertex set `K` carries a degenerate
appearance `L(H)` of `K₄` in the complement. This file treats a connected set `F` outside `K` with
nonlocal attachments, all of whose vertices are major for `L(H)` in the complement. Let `X` be the
set of vertices of `K` with no neighbour in `F`. If `X` does not saturate `L(H)` in the complement,
the major attachment theorem gives two adjacent vertices of `F` that give the third outcome of the
attachment theorem for knots. If `X` saturates `L(H)`, then a leap for one of the antipaths gives
the same outcome.

## Main results

* `knotAttachmentOutcome_of_all_major`: the outcome when every vertex is major

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If the non-attachments saturate the line graph, a leap gives an adjacent copy pair. -/
private theorem saturated_case [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hsat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}) :
    AdjacentCopyPair G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ F := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hPcommon, hmiss1, hmiss2⟩ := nonAttachments_of_saturates G hG P₁ P₂ Q₁ Q₂
    a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len K hK
    F hFsub hFconn hFattach H phi happ c₁ c₂ c₃ c₄ N hdict hsat
  obtain ⟨_, d1q1, d1q2, _, _, dq, _, _, _, _, _, hcomp, _, _, _, _, n11, n12, _, _⟩ :=
    knot_labels hknot hP₁ hP₂ hQ₁ hQ₂
  have ha1 := (isPathFrom_ends_mem hP₁).1
  have hb1 := (isPathFrom_ends_mem hP₁).2
  have hab := isPathFrom_ends_adj_of_length_one hP₁ hP₁len
  have hp1 := isPathFrom_compl_of_antipath_ends hQ₁ hab (d1q1 _ ha1) (d1q1 _ hb1) n11
  have hp2 := isPathFrom_compl_of_antipath_ends hQ₂ hab (d1q2 _ ha1) (d1q2 _ hb1) n12
  have haX := hPcommon (Or.inl ha1)
  have hbX := hPcommon (Or.inl hb1)
  have hQ1K : ∀ w ∈ Q₁, w ∈ K := by rw [hK]; exact fun _ hw => Or.inl (Or.inr hw)
  have hQ2K : ∀ w ∈ Q₂, w ∈ K := by rw [hK]; exact fun _ hw => Or.inr hw
  obtain ⟨⟨_, _, ho1, ho2⟩, _⟩ := odd_and_short_of_isKnot G hG _ _ _ _
      hknot
  have hleap : (∃ f ∈ F, ∃ g ∈ F, IsLeapForPath Gᶜ (b₁ :: (Q₁ ++ [a₁])) f g) ∨
      (∃ f ∈ F, ∃ g ∈ F, IsLeapForPath Gᶜ (b₁ :: (Q₂ ++ [a₁])) f g) := by
    by_cases hl1 : 3 ≤ pathLength Q₁
    · exact Or.inl (exists_leap_of_long_antipath hG hFsub hFconn hp1 ho1 hl1 hQ1K haX hbX hmiss1)
    · have hl2 : 3 ≤ pathLength Q₂ := by
        obtain ⟨i, hi⟩ := ho1
        obtain ⟨j, hj⟩ := ho2
        omega
      exact Or.inr (exists_leap_of_long_antipath hG hFsub hFconn hp2 ho2 hl2 hQ2K haX hbX hmiss2)
  have hpairs := antipathEndPair_of_leap hG hFsub hQ₁ hQ₂ ho1 ho2 hp1 hp2
    hQ1K hQ2K haX hbX dq hcomp hleap
  exact adjacentCopyPair_of_antipathEndPair hknot hP₁ hP₂ hQ₁ hQ₂ hK hFsub hPcommon hpairs

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no appearance of a `K₄`-enlargement in `G` or its complement and no
overshadowed appearance of `K₄` in either. Let a knot have paths of length one and antipaths not
both of length one, with vertex set `K`, and let `L(H)` be the appearance of `K₄` in the complement
carried by `K`, matched to the knot by `KnotAppearanceDictionary`. Let `F` be a connected set
outside `K` whose attachments are not local for the knot. If every vertex of `F` is major for `L(H)`
in the complement, then `KnotAttachmentOutcome` holds for `F`. -/
theorem knotAttachmentOutcome_of_all_major [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (P₁ P₂ Q₁ Q₂ : List V) (a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ : V)
    (hknot : IsKnot G P₁ P₂ Q₁ Q₂)
    (hP₁ : IsPathFrom G P₁ a₁ b₁) (hP₂ : IsPathFrom G P₂ a₂ b₂)
    (hQ₁ : IsAntipathFrom G Q₁ x₁ y₁) (hQ₂ : IsAntipathFrom G Q₂ x₂ y₂)
    (hP₁len : pathLength P₁ = 1) (hP₂len : pathLength P₂ = 1)
    (hQlong : ¬ (pathLength Q₁ = 1 ∧ pathLength Q₂ = 1))
    (K : Set V) (hK : KnotInduces P₁ P₂ Q₁ Q₂ K)
    (hnoover : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g G.induce K'),
      IsAppearance G (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance G H' K' psi)
    (hnoovercompl : ¬ ∃ (n' : ℕ) (H' : SimpleGraph (Fin n')) (K' : Set V)
      (psi : H'.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H' K' ∧ IsOvershadowedAppearance Gᶜ H' K' psi)
    (F : Set V) (hFsub : F ⊆ Kᶜ) (hFconn : ConnectedSet G F)
    (hFattach : ¬ LocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G F K))
    {n : ℕ} (H : SimpleGraph (Fin n)) (phi : H.lineGraph ≃g Gᶜ.induce K)
    (happ : IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K)
    (c₁ c₂ c₃ c₄ : Fin n) (N : Fin n → Set V)
    (hdict : KnotAppearanceDictionary Gᶜ H K phi Q₁ Q₂ x₁ y₁ x₂ y₂ b₁ a₁ b₂ a₂
      c₁ c₂ c₃ c₄ N)
    (hallmajor : ∀ f ∈ F, MajorForLineGraph Gᶜ H K phi f) :
    KnotAttachmentOutcome G P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ K F := by
  classical
  have := Fintype.ofFinite V
  by_cases hsat : SaturatesLineGraph H {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
      VertexComplete Gᶜ (↑(phi ⟨e, he⟩) : V) F}
  · apply knotAttachmentOutcome_of_adjacentCopyPair
    exact saturated_case G hG P₁ P₂ Q₁ Q₂ a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂
      hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong K hK F hFsub hFconn hFattach
      H phi happ c₁ c₂ c₃ c₄ N hdict hsat
  · apply knotAttachmentOutcome_of_adjacentCopyPair
    exact adjacentCopyPair_of_not_saturates G hG P₁ P₂ Q₁ Q₂
      a₁ b₁ a₂ b₂ x₁ y₁ x₂ y₂ hknot hP₁ hP₂ hQ₁ hQ₂ hP₁len hP₂len hQlong K hK
      hnoover hnoovercompl F hFsub hFconn H phi happ c₁ c₂ c₃ c₄ N hdict hallmajor hsat
end PaperLib.PerfectGraph
