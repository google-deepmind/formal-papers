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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.CrossingPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.K4Appearance
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.AttachedPath.NonlocalAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BanisterPrism
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.StepTriangle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.LeftStarCriterion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Complete to the right side or a left-star

Let a vertex outside a step-connected strip have a neighbour in the strip and miss `b₀`. If it has
paths to both ends of a banister whose interiors miss the strip, then it is complete to `B` or it is
a left-star.

## Main results

* `vertexComplete_B_or_isLeftStar_of_paths`: the two outcomes

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.2)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- No vertex outside the strip with paths to `a₀` and `b₀` can miss `b₀` while seeing one right end
`b₁` of a step and missing the other right end `b₂`. Such a vertex `v` has no neighbour on `R₂`,
because otherwise it can be linked onto the triangle `{b₀, b₁, b₂}`. The part of the path to `a₀`
before the banister is a connected set with a nonlocal set of attachments on the prism of the
banister and the step, and only `v` has neighbours in the strip. This contradicts the theorem on
nonlocal attachments. -/
private theorem false_of_mixed_B_step {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    {A C B : Set V} {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {v : V} (hvR₀ : v ∉ R₀)
    (hvb₀ : ¬ G.Adj v b₀) (hvb₁ : G.Adj v b₁) (hvb₂ : ¬ G.Adj v b₂)
    {P Q : List V} (hP : IsPathFrom G P v a₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({b₀} : Set V))
    (hQ : IsPathFrom G Q v b₀)
    (hQavoid : ∀ w ∈ Q, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPQint : G.IsAntiCompleteBetween
      ({w : V | w ∈ interior P} ∪ {w : V | w ∈ interior Q}) (A ∪ B ∪ C)) : False := by
  have hvne_b₀ : v ≠ b₀ := fun h => hvR₀ (h ▸ hban.last_mem)
  have hR₁ := hstep.rung₁
  have hR₂ := hstep.rung₂
  have hprism := hban.isPrism hstep
  have ha₀R₀ := hban.first_mem
  obtain ⟨F, z, hFconn, hvF, hF, hzP, hzR₀, x₀, hx₀F, hzx₀⟩ :=
    hP.exists_connected_prefix (Q := (· ∈ R₀)) hvR₀ ha₀R₀
  -- Only `v` has a neighbour in the strip, and it has none on `R₂`.
  have honlyv : ∀ x ∈ F, ∀ y ∈ A ∪ B ∪ C, G.Adj x y → x = v := fun x hx y hy hxy =>
    by_contra fun hxv => hPQint (Or.inl (hP.mem_interior_iff.mpr
      ⟨(hF x hx).1, hxv, fun h => (hF x hx).2 (h ▸ ha₀R₀)⟩)) hy hxy
  have hno : ∀ x ∈ F, ∀ y ∈ R₂, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain rfl := honlyv x hx y (hR₂.mem_strip y hy) hxy
    rcases adj_two_right_ends_of_path hG hstep hban.isRightStar hQ hvne_b₀
      (fun x hx hxS => hQavoid x hx (Or.inl hxS)) (fun x hx => hPQint (Or.inr hx))
      ⟨b₁, hR₁.last_mem, (hR₁.ends_ne hban.disjoint).symm, hvb₁⟩ ⟨y, hy, hxy⟩ with h | h | h
    exacts [hvb₀ h.1, hvb₀ h.1, hvb₂ h.2]
  have hFR : ∀ x ∈ F, ∀ l, x ∉ ![R₀, R₁, R₂] l := fun x hx => hstep.notMem_prism
    (not_or.mpr ⟨(hF x hx).2, fun h => hPavoid x (hF x hx).1 (Or.inl h)⟩)
  have hmaj : ∀ x ∈ F, ¬ MajorForPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] x := by
    intro x hx hmaj
    have hxb₂ := hno x hx b₂ hR₂.last_mem
    obtain rfl := honlyv x hx b₁ (Or.inl (Or.inr hR₁.right_mem))
      ((hmaj.adj_b (i := 1) (j := 2) (by decide)).resolve_right hxb₂)
    exact (hmaj.adj_b (i := 0) (j := 2) (by decide)).elim hvb₀ hvb₂
  obtain ⟨f, s, t, hf, hfF, hout⟩ := exists_attached_path hG hprism hFR hFconn hmaj
    (hprism.not_localForPrism (i := 1) (j := 0) (by decide) hR₁.last_mem ⟨v, hvF, hvb₁⟩ hzR₀
      ⟨x₀, hx₀F, hzx₀.symm⟩ fun hbz =>
        ((hprism.adj_iff (i := 1) (j := 0) (by decide) hR₁.last_mem hzR₀).mp hbz).elim
          (fun h => hprism.a_ne_b 1 1 h.1.symm) fun h => hPavoid z hzP (Or.inr h.2))
  obtain ⟨hs, ht⟩ := hf.ends_mem
  rcases hout with hout | ⟨hst, I, hI, hadj⟩ | ⟨m, hm⟩ | ⟨m, hm⟩
  · exact hK4 (hout.exists_appearance hG ⟨hprism, hf, fun x hx => hFR x (hfF x hx)⟩
      (hmaj s (hfF s hs)))
  · -- Both ends of the path would be `v`.
    obtain ⟨l, hl, hl0⟩ := hI.exists_ne 0
    have hS : ![a₀, a₁, a₂] l ∈ A ∪ B ∪ C ∧ ![b₀, b₁, b₂] l ∈ A ∪ B ∪ C := by
      fin_cases l
      exacts [absurd rfl hl0, ⟨Or.inl (Or.inl hR₁.left_mem), Or.inl (Or.inr hR₁.right_mem)⟩,
        ⟨Or.inl (Or.inl hR₂.left_mem), Or.inl (Or.inr hR₂.right_mem)⟩]
    exact hst ((honlyv s (hfF s hs) _ hS.1
      ((hadj s hs l _ (hprism.a_mem l)).mpr ⟨hl, Or.inl ⟨rfl, rfl⟩⟩)).trans
      (honlyv t (hfF t ht) _ hS.2
        ((hadj t ht l _ (hprism.b_mem l)).mpr ⟨hl, Or.inr ⟨rfl, rfl⟩⟩)).symm)
  all_goals
    -- The path would see `R₂`.
    by_cases hm2 : m = 2
    · obtain ⟨y, hy, -, hty⟩ := hm.exists_adj
      exact hno t (hfF t ht) y (by rwa [hm2] at hy) hty
    · have := hm.adj (Ne.symm hm2)
      first
        | exact hno s (hfF s hs) a₂ hR₂.first_mem this
        | exact hno s (hfF s hs) b₂ hR₂.last_mem this

/-- Let `G` be Berge with no appearance of `K₄`, let `(A, C, B)` be a step-connected strip, and let
`a₀-R₀-b₀` be a banister. Let `v` be outside the strip, with a neighbour in the strip and not
adjacent to `b₀`. Suppose `P` is a path from `v` to `a₀` avoiding the strip and `b₀`, `Q` is a path
from `v` to `b₀` avoiding the strip and `a₀`, and the interiors of `P` and `Q` have no neighbour in
the strip. Then `v` is complete to `B` or `v` is a left-star. This is statement 11.2 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem vertexComplete_B_or_isLeftStar_of_paths (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀)
    (v : V) (hv : v ∉ A ∪ B ∪ C)
    (hvS : ∃ x ∈ A ∪ B ∪ C, G.Adj v x)
    (hvb₀ : ¬ G.Adj v b₀)
    (P Q : List V)
    (hP : IsPathFrom G P v a₀)
    (hPavoid : ∀ w ∈ P, w ∉ (A ∪ B ∪ C) ∪ ({b₀} : Set V))
    (hQ : IsPathFrom G Q v b₀)
    (hQavoid : ∀ w ∈ Q, w ∉ (A ∪ B ∪ C) ∪ ({a₀} : Set V))
    (hPQint : G.IsAntiCompleteBetween
      ({w : V | w ∈ interior P} ∪ {w : V | w ∈ interior Q}) (A ∪ B ∪ C)) :
    VertexComplete G v B ∨ IsLeftStar G A C B v := by
  by_cases hvb₀' : v = b₀
  · exact Or.inl (hvb₀'.symm ▸ hban.isRightStar.complete)
  by_cases hva₀ : v = a₀
  · exact Or.inr (hva₀.symm ▸ hban.isLeftStar)
  obtain ⟨x, hxS, hvx⟩ := hvS
  have hvR₀ : v ∉ R₀ := fun hc => hban.interior_anticomplete
    (hban.isPathFrom.mem_interior_iff.mpr ⟨hc, hva₀, hvb₀'⟩) hxS hvx
  by_cases hvB : ∃ y ∈ B, G.Adj v y
  · by_contra! hcon
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hvb₁, hvb₂⟩ :=
      hS.exists_step_right (p := G.Adj v) hvB (not_vertexComplete_iff.mp hcon.1)
    exact false_of_mixed_B_step hG hK4 hban hstep hvR₀ hvb₀ hvb₁ hvb₂ hP hPavoid hQ hQavoid
      hPQint
  · push Not at hvB
    exact Or.inr (isLeftStar_of_path_to_right_end G hG
      (noNondegenerateK4Appearance_of_not_appears hK4) A C B hS a₀ b₀ R₀ hban v hv
      ⟨x, hxS.imp_left fun h => h.resolve_right fun hxB => hvB x hxB hvx, hvx⟩ hvB Q hQ hQavoid
      fun w hw => hPQint (Or.inr hw))

end PaperLib.PerfectGraph
