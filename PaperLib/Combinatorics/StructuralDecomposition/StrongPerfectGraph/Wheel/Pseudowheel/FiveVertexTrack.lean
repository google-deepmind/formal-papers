/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import Mathlib.Tactic.TypeStar

/-!
# A track with five vertices

Let `X` and `Y` be anticonnected sets and let `p₁-⋯-p₅` be a track that is induced except possibly
for the edge `p₂p₅`. Suppose `p₁` and `p₅` are its only `X`-complete vertices. If `p₁, p₃, p₄` are
`Y`-complete, then `p₂` or `p₅` is `Y`-complete. This is used in the study of pseudowheels, with
`p₁-⋯-p₄` at the start of the path of the pseudowheel.

In the complement `p₁, p₃, p₅` form a triangle, which is caught by `X ∪ Y ∪ {p₂, p₄}`. If the claim
fails, then this set contains a reflection of the triangle. It gives a vertex of `X` that closes
`p₁-⋯-p₅` into a hole, and this hole is the rim of an odd wheel with hub `Y`.

## Main results

* `vertexComplete_second_or_last_of_five_track`: `p₂` or `p₅` is `Y`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {p₁ p₂ p₃ p₄ p₅ x : V}

/-- In `F₇`, let `p₁-⋯-p₅` be a path and let `x` be a vertex whose only neighbours on it are `p₁`
and `p₅`. Let `Y` be an anticonnected set. Then `p₁, p₃, p₄` are not the only `Y`-complete
vertices of the path. Otherwise the path and `x` form the rim of an odd wheel with hub `Y`. -/
private theorem false_of_closed_path [Finite V] (hG : InF7 G)
    (hYa : AnticonnectedSet G Y) (hp : IsPathList G [p₁, p₂, p₃, p₄, p₅]) (hx1 : G.Adj x p₁)
    (hx5 : G.Adj x p₅) (hx : ∀ p ∈ [p₂, p₃, p₄], ¬ G.Adj x p) (h1 : VertexComplete G p₁ Y)
    (h2 : ¬ VertexComplete G p₂ Y) (h3 : VertexComplete G p₃ Y) (h4 : VertexComplete G p₄ Y)
    (h5 : ¬ VertexComplete G p₅ Y) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hx
  obtain ⟨hx2, hx3, hx4⟩ := hx
  have h13 : ¬ G.Adj p₁ p₃ := by simpa using hp.adj_iff (i := 0) (j := 2) (by simp) (by simp)
  have h14 : ¬ G.Adj p₁ p₄ := by simpa using hp.adj_iff (i := 0) (j := 3) (by simp) (by simp)
  have h15 : ¬ G.Adj p₁ p₅ := by simpa using hp.adj_iff (i := 0) (j := 4) (by simp) (by simp)
  have h42 : ¬ G.Adj p₄ p₂ := by simpa using hp.adj_iff (i := 3) (j := 1) (by simp) (by simp)
  have h23 : G.Adj p₂ p₃ := by simpa using hp.adj_iff (i := 1) (j := 2) (by simp) (by simp)
  have h34 : G.Adj p₃ p₄ := by simpa using hp.adj_iff (i := 2) (j := 3) (by simp) (by simp)
  have hhole : IsHoleList G [x, p₁, p₂, p₃, p₄, p₅] := by
    refine IsPathFrom.isHoleList_cons ⟨hp, rfl, rfl⟩ (by simp [pathLength]) hx1 hx5 ?_
      (by simp [interior, hx2, hx3, hx4])
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hx1.ne, fun h => hx3 (h ▸ h23), fun h => h13 (h ▸ hx1).symm,
      fun h => h14 (h ▸ hx1).symm, hx5.ne⟩
  refine (only_two_complete hG.isBerge hG.not_isOddWheel hhole (by simp) hYa ?_ (u := p₃)
    (v := p₄) (by simp) (by simp) h34 h3 h4 ?_ p₁ (by simp) h1).elim
    (fun h => h14 (h ▸ h34)) fun h => h13 (h ▸ h34.symm)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun h => hx3 (h3 x h).symm, fun h => (h1 p₁ h).ne rfl, fun h => h42 (h4 p₂ h),
      fun h => (h3 p₃ h).ne rfl, fun h => (h4 p₄ h).ne rfl, fun h => h15 (h1 p₅ h)⟩
  · simp [h13, h14, hx3, hx4, h2, h5]

/-- Let `G` be in `F₇`, and let `X` and `Y` be anticonnected sets. Let `p₁-p₂-p₃-p₄` be a path, and
let `p₅` be adjacent to `p₄` but not to `p₁` and `p₃`. So `p₁-⋯-p₅` is a track that is induced
except possibly for the edge `p₂p₅`. Suppose `p₁` and `p₅` are `X`-complete and `p₂` and `p₃` are
not. If `p₁, p₃, p₄` are `Y`-complete, then so is `p₂` or `p₅`. This is statement 18.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). It is stated there for
nonempty disjoint sets `X` and `Y` that are complete to each other and avoided by the track, and
`p₄` is not `X`-complete. The proof does not need this. -/
theorem vertexComplete_second_or_last_of_five_track [Finite V] (hG : InF7 G)
    (hXa : AnticonnectedSet G X) (hYa : AnticonnectedSet G Y)
    (hp : IsPathList G [p₁, p₂, p₃, p₄]) (h45 : G.Adj p₄ p₅) (h15 : ¬ G.Adj p₁ p₅)
    (h35 : ¬ G.Adj p₃ p₅) (hX1 : VertexComplete G p₁ X) (hX5 : VertexComplete G p₅ X)
    (hX2 : ¬ VertexComplete G p₂ X) (hX3 : ¬ VertexComplete G p₃ X)
    (hY1 : VertexComplete G p₁ Y) (hY3 : VertexComplete G p₃ Y) (hY4 : VertexComplete G p₄ Y) :
    VertexComplete G p₂ Y ∨ VertexComplete G p₅ Y := by
  by_contra! ⟨hY2, hY5⟩
  obtain ⟨h12, h23, h34, h13, h14, h24⟩ := isPathList_four_iff.mp hp
  obtain ⟨x₃, hx₃, hp₃x₃⟩ := not_vertexComplete_iff.mp hX3
  obtain ⟨y₂, hy₂, hp₂y₂⟩ := not_vertexComplete_iff.mp hY2
  obtain ⟨y₅, hy₅, hp₅y₅⟩ := not_vertexComplete_iff.mp hY5
  -- In the complement, `p₁p₃p₅` is a triangle. The connected set `X ∪ {p₂} ∪ Y` has no neighbour
  -- of `p₁`, and `p₄` joins the two.
  have hA : ConnectedSet Gᶜ (X ∪ {p₂} ∪ Y) :=
    (hXa.union_singleton hX2).union hYa
      (Or.inr ⟨p₂, Or.inr rfl, y₂, hy₂, fun h => h24 (hY4 p₂ (h ▸ hy₂)).symm, hp₂y₂⟩)
  have hp₁A : ∀ g ∈ X ∪ {p₂} ∪ Y, G.Adj p₁ g := by
    rintro g ((hg | rfl) | hg)
    exacts [hX1 g hg, h12, hY1 g hg]
  have hp₃A : ∀ g ∈ X ∪ {p₂} ∪ Y, Gᶜ.Adj p₃ g → g ∈ X := by
    rintro g ((hg | rfl) | hg) h
    exacts [hg, absurd h23.symm h.2, absurd (hY3 g hg) h.2]
  rcases cases_of_attached_neighbour hG.compl (z := p₁) (p := p₃) (q := p₅) (s := p₄)
      ⟨fun h => h14 (h ▸ h34), h13⟩ ⟨fun h => h14 (h ▸ h45.symm), h15⟩
      ⟨fun h => hX3 (h ▸ hX5), h35⟩ ⟨fun h => h13 (h ▸ h34.symm), h14⟩ hA
      (fun h => (hp₁A p₁ h).ne rfl) (fun g hg h => h.2 (hp₁A g hg))
      ⟨p₂, Or.inl (Or.inr rfl), fun h => h14 (h ▸ h12), fun h => h24 h.symm⟩
      ⟨x₃, Or.inl (Or.inl hx₃), fun h => h13 (hX1 p₃ (h ▸ hx₃)), hp₃x₃⟩
      ⟨y₅, Or.inr hy₅, fun h => h15 (hY1 p₅ (h ▸ hy₅)), hp₅y₅⟩ with
    h | h | ⟨f, hf, h₃, h₅⟩ | ⟨v, hv, w, hw, href⟩
  · exact h.2 h34
  · exact h.2 h45.symm
  · exact h₅.2 (hX5 f (hp₃A f hf h₃))
  · have hp₃v := href.adj₂
    have hp₅w := href.adj₃
    obtain ⟨hp₄v, hp₄w, hvw⟩ := href.isTriangle_reflection.adj
    have hvX : v ∈ X := hp₃A v hv hp₃v
    rcases hw with (hw | rfl) | hw
    · exact hp₅w.2 (hX5 w hw)
    · exact false_of_closed_path hG hYa (isPathList_five h12 h23 h34 h45 h13 h14 h15 h24
        (fun h => hp₅w.2 h.symm) h35) (hX1 v hvX).symm (hX5 v hvX).symm
        (by simp [hvw.2, mt G.adj_symm hp₃v.2, mt G.adj_symm hp₄v.2]) hY1 hY2 hY3 hY4 hY5
    · exact hp₄w.2 (hY4 w hw)

end PaperLib.PerfectGraph
