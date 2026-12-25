/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.TriangleFacts
import Mathlib.Tactic.TypeStar

/-!
# A reflection of a triangle is an antihole of length six

If `{b₁, b₂, b₃}` is a reflection of the triangle `{a₁, a₂, a₃}`, the six vertices induce a prism.
The complement of a prism on six vertices is a cycle of length six. This file shows that the list
`a₁, b₂, a₃, b₁, a₂, b₃` is a hole of the complement. So a graph with no antihole of length six has
no reflection of a triangle.

## Main results

* `IsReflectionOfTriangle.isAntiholeList`: the antihole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- If `{b₁, b₂, b₃}` is a reflection of the triangle `{a₁, a₂, a₃}` in `G`, then the six vertices,
in the cyclic order `a₁, b₂, a₃, b₁, a₂, b₃`, form an antihole of `G`. -/
theorem IsReflectionOfTriangle.isAntiholeList {V : Type*} {G : SimpleGraph V}
    {a₁ a₂ a₃ b₁ b₂ b₃ : V} (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) :
    IsAntiholeList G [a₁, b₂, a₃, b₁, a₂, b₃] := by
  have h11 := h.adj₁
  have h22 := h.adj₂
  have h33 := h.adj₃
  obtain ⟨hb12, hb13, hb23⟩ := h.isTriangle_reflection.adj
  obtain ⟨⟨hn12, hn13⟩, ⟨hn21, hn23⟩, hn31, hn32⟩ := h.not_adj
  obtain ⟨hTa, -, hdisj, -⟩ := h
  obtain ⟨ha12, ha13, ha23⟩ := hTa.adj
  simp only [Set.disjoint_insert_left, Set.disjoint_singleton_left, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hdisj
  obtain ⟨⟨-, hne12, hne13⟩, ⟨hne21, -, hne23⟩, hne31, hne32, -⟩ := hdisj
  have hc : ∀ {x y : V}, x ≠ y → ¬ G.Adj x y → Gᶜ.Adj x y :=
    fun hne hn => (G.compl_adj _ _).mpr ⟨hne, hn⟩
  have hnc : ∀ {x y : V}, G.Adj x y → ¬ Gᶜ.Adj x y := fun hadj h => h.2 hadj
  refine IsPathFrom.isHoleList_cons (p := [b₂, a₃, b₁, a₂, b₃])
    ⟨isPathList_five (hc hne32 hn32).symm (hc hne31 hn31) (hc hne21 hn21).symm (hc hne23 hn23)
      (hnc hb12.symm) (hnc h22.symm) (hnc hb23) (hnc ha23.symm) (hnc h33) (hnc hb13), rfl, rfl⟩
    (by simp [pathLength]) (hc hne12 hn12) (hc hne13 hn13) ?_ ?_
  · simp [hne12, ha13.ne, h11.ne, ha12.ne, hne13]
  · simp [interior, ha13, h11, ha12]

end PaperLib.PerfectGraph
