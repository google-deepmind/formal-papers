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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.AttachedPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrismAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrismCases
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A nonlocal path not complete to `A`

Let `F` be a minimal connected set outside a maximal staircase whose attachments are not local, so
`F` is a path `f₁-⋯-f_k`. Suppose `f₁` has a neighbour in `A ∪ C` but is not complete to `A`. This
file shows that one of the outcomes of the theorem on nonlocal staircase attachments holds. It picks
a step whose first rung has a neighbour of `f₁`, applies the theorem on prisms to the prism made by
that step and the banister, and handles each outcome.

## Main results

* `outcome_of_nonlocal_path_not_left_complete`: the outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `G` be Berge with no appearance of `K₄` and no even prism, and let `(A, C, B, R₀)` be a
maximal staircase. Let `F ⊆ F_orig` be a minimal connected set outside the staircase with nonlocal
attachments, forming a path from `f₁` to `f_k`, where `f₁` is the only vertex with a neighbour in `A
∪ C`, `f_k` is the only one with a neighbour in `R₀ \ {a₀}`, and `f₁` is not complete to `A`. Then
some vertex of `F_orig` is major for the staircase, or a path in `F_orig` is a banister anticomplete
to `R₀`, or a path in `F_orig` starts at a left star (or right star) and ends at a neighbour of `R₀
\ {a₀}` (or `R₀ \ {b₀}`), with no other edges to the strip. -/
theorem outcome_of_nonlocal_path_not_left_complete
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (F_orig F : Set V) (f : List V) (f₁ fk : V)
    (hBerge : IsBerge G)
    (hNoK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hNoEvenPrism :
      ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
        IsEvenPrism G alpha beta P₁ P₂ P₃)
    (hMaximalStaircase : MaximalStaircase G A C B a₀ R₀ b₀)
    (hFsub : F ⊆ F_orig)
    (hFoutside : F ⊆ (staircaseVertices A C B R₀)ᶜ)
    (hFconnected : ConnectedSet G F)
    (hMinimal : ∀ D : Set V, D ⊂ F → ConnectedSet G D →
      LocalForStaircase A C B a₀ R₀ b₀
        (attachments G D (staircaseVertices A C B R₀)))
    (hFvertices : F = {v : V | v ∈ f})
    (hPath : IsPathFrom G f f₁ fk)
    (hf₁LeftAttachment : ∃ u ∈ A ∪ C, G.Adj f₁ u)
    (hf₁Unique : ∀ x ∈ F, (∃ u ∈ A ∪ C, G.Adj x u) → x = f₁)
    (hfkR₀Attachment : ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj fk r)
    (hf₁NotComplete : ¬ VertexComplete G f₁ A) :
    (∃ w ∈ F_orig, MajorForStaircase G A C B R₀ w) ∨
    (∃ (u v : V) (R : List V),
      (∀ w ∈ R, w ∈ F_orig) ∧
      IsBanister G A C B u R v ∧
      G.IsAntiCompleteBetween {w : V | w ∈ R} {w : V | w ∈ R₀}) ∨
    (∃ (u v : V) (R : List V),
      (∀ w ∈ R, w ∈ F_orig) ∧
      IsPathFrom G R u v ∧
      ((IsLeftStar G A C B u ∧
          (∃ x ∈ R₀, x ≠ a₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)) ∨
        (IsRightStar G A C B u ∧
          (∃ x ∈ R₀, x ≠ b₀ ∧ G.Adj v x) ∧
          G.IsAntiCompleteBetween {w : V | w ∈ R ∧ w ≠ u} (A ∪ B ∪ C)))) := by
  classical
  have hK : IsStaircase G A C B a₀ R₀ b₀ := hMaximalStaircase.1
  obtain ⟨a₁, b₁, a₂, b₂, R₁, R₂, hstep, hy, hfa₂⟩ :=
    exists_selected_step G A C B f₁ hK.stepConnected hf₁LeftAttachment hf₁NotComplete
  have hf₁F : f₁ ∈ F := hFvertices ▸ mem_of_head?_eq_some hPath.head?_eq
  have hfkF : fk ∈ F := hFvertices ▸ mem_of_getLast?_eq_some hPath.getLast?_eq
  let Kp : Set V := {z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}
  have hform : FormPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] R₁ R₂ R₀ :=
    formPrism_of_banister_and_step hK.isBanister hstep
  obtain ⟨hFKp, hnonlocalPrism⟩ := not_localForPrism_of_step G A C B a₀ b₀ R₀ F f₁ fk hK hFoutside
    a₁ b₁ a₂ b₂ R₁ R₂ hstep hy hf₁F hfkR₀Attachment hfkF
  by_cases hmajor : ∃ v ∈ F, MajorForPrism G ![a₁, a₂, a₀] ![b₁, b₂, b₀] v
  · left
    obtain ⟨v, hvF, hvmaj⟩ := hmajor
    exact ⟨v, hFsub hvF, majorForStaircase_of_majorForPrism G hBerge hNoEvenPrism A C B a₀ b₀ R₀ hK
      a₁ b₁ a₂ b₂ R₁ R₂ hstep v (hFoutside hvF) hvmaj⟩
  · push Not at hmajor
    have hnoa₂ : ∀ x ∈ F, ¬ G.Adj x a₂ := fun x hxF hxa₂ =>
      hfa₂ (hf₁Unique x hxF ⟨a₂, Or.inl hstep.rung₂.left_mem, hxa₂⟩ ▸ hxa₂)
    obtain ⟨q, p₁, p₂, hq, hqF, -, a', b', R', σ, hR', hab, hcase⟩ :=
      exists_prismPathOutcome_of_nonlocal G hBerge ![a₁, a₂, a₀] ![b₁, b₂, b₀] ![R₁, R₂, R₀]
        Kp F hform (by simp [Kp]) hFKp hFconnected hnonlocalPrism hmajor
    have hp₁F : p₁ ∈ F := hqF p₁ (mem_of_head?_eq_some hq.head?_eq)
    have hp₂F : p₂ ∈ F := hqF p₂ (mem_of_getLast?_eq_some hq.getLast?_eq)
    rcases hcase with hcase1 | ⟨-, hp₁a', hp₂b', -⟩ | hcase3 | hcase4
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, happ⟩ := hcase1
      exact (hNoK4 happ).elim
    · rcases hab with ⟨ha', _⟩ | ⟨_, hb'⟩
      · exact (hnoa₂ p₁ hp₁F (by simpa [ha'] using hp₁a' (σ.symm 1))).elim
      · exact (hnoa₂ p₂ hp₂F (by simpa [hb'] using hp₂b' (σ.symm 1))).elim
    · exact (false_of_path_between_triangles G A C B a₀ b₀ R₀ hMaximalStaircase F hFoutside
        a₁ b₁ a₂ b₂ R₁ R₂ hstep hnoa₂ q p₁ p₂ hq hqF a' b' σ hab (by simpa [Kp] using hcase3)).elim
    · exact (false_of_path_from_triangle_to_rung G A C B a₀ b₀ R₀ hMaximalStaircase F hFoutside
        hMinimal f₁ hf₁F a₁ b₁ a₂ b₂ R₁ R₂ hstep hy hnoa₂ q p₁ p₂ hq hqF a' b' R' σ hR' hab
        (by simpa [Kp] using hcase4)).elim

end PaperLib.PerfectGraph
