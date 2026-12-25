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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets

/-!
# Edges between a triangle and its reflection

The definition of a reflection speaks about all pairs of vertices of the two triangles. This file
lists the edges and the nonadjacent pairs one by one.

## Main results

* `IsReflectionOfTriangle.adj₁`, `IsReflectionOfTriangle.adj₂`, `IsReflectionOfTriangle.adj₃`: the
  edges between the triangles
* `IsReflectionOfTriangle.reflection_adj₁₂`, `IsReflectionOfTriangle.reflection_adj₁₃`,
  `IsReflectionOfTriangle.reflection_adj₂₃`: the edges of the second triangle
* `IsReflectionOfTriangle.not_adj`: the nonadjacent pairs

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {a₁ a₂ a₃ b₁ b₂ b₃ : V}

/-- In a reflection, `a₁` is adjacent to `b₁`. -/
theorem IsReflectionOfTriangle.adj₁ (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) :
    G.Adj a₁ b₁ :=
  (h.adj_iff a₁ (by simp) b₁ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)

/-- In a reflection, `a₂` is adjacent to `b₂`. -/
theorem IsReflectionOfTriangle.adj₂ (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) :
    G.Adj a₂ b₂ :=
  (h.adj_iff a₂ (by simp) b₂ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- In a reflection, `a₃` is adjacent to `b₃`. -/
theorem IsReflectionOfTriangle.adj₃ (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) :
    G.Adj a₃ b₃ :=
  (h.adj_iff a₃ (by simp) b₃ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- In a reflection, `b₁` is adjacent to `b₂`. -/
theorem IsReflectionOfTriangle.reflection_adj₁₂
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) : G.Adj b₁ b₂ :=
  have ⟨h₁₂, _, _⟩ := h.isTriangle_reflection.adj
  h₁₂

/-- In a reflection, `b₁` is adjacent to `b₃`. -/
theorem IsReflectionOfTriangle.reflection_adj₁₃
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) : G.Adj b₁ b₃ :=
  have ⟨_, h₁₃, _⟩ := h.isTriangle_reflection.adj
  h₁₃

/-- In a reflection, `b₂` is adjacent to `b₃`. -/
theorem IsReflectionOfTriangle.reflection_adj₂₃
    (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) : G.Adj b₂ b₃ :=
  have ⟨_, _, h₂₃⟩ := h.isTriangle_reflection.adj
  h₂₃

/-- Vertices of a triangle and of its reflection that are not matched are not adjacent. -/
theorem IsReflectionOfTriangle.not_adj (h : IsReflectionOfTriangle G a₁ a₂ a₃ b₁ b₂ b₃) :
    (¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₁ b₃) ∧ (¬ G.Adj a₂ b₁ ∧ ¬ G.Adj a₂ b₃) ∧
      ¬ G.Adj a₃ b₁ ∧ ¬ G.Adj a₃ b₂ := by
  obtain ⟨ha12, ha13, ha23⟩ := ne_of_ncard_triple_eq_three h.isTriangle.1
  obtain ⟨hb12, hb13, hb23⟩ := ne_of_ncard_triple_eq_three h.isTriangle_reflection.1
  have hnot : ∀ {x y : V}, x ∈ ({a₁, a₂, a₃} : Set V) → y ∈ ({b₁, b₂, b₃} : Set V) →
      (x ≠ a₁ ∨ y ≠ b₁) → (x ≠ a₂ ∨ y ≠ b₂) → (x ≠ a₃ ∨ y ≠ b₃) → ¬ G.Adj x y := by
    intro x y hx hy h1 h2 h3 hc
    rcases (h.adj_iff x hx y hy).mp hc with ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩ | ⟨hxa, hyb⟩
    · exact h1.elim (· hxa) (· hyb)
    · exact h2.elim (· hxa) (· hyb)
    · exact h3.elim (· hxa) (· hyb)
  exact ⟨⟨hnot (by simp) (by simp) (Or.inr hb12.symm) (Or.inl ha12) (Or.inl ha13),
      hnot (by simp) (by simp) (Or.inr hb13.symm) (Or.inl ha12) (Or.inl ha13)⟩,
    ⟨hnot (by simp) (by simp) (Or.inl ha12.symm) (Or.inr hb12) (Or.inl ha23),
      hnot (by simp) (by simp) (Or.inl ha12.symm) (Or.inr hb23.symm) (Or.inl ha23)⟩,
    hnot (by simp) (by simp) (Or.inl ha13.symm) (Or.inl ha23.symm) (Or.inr hb13),
    hnot (by simp) (by simp) (Or.inl ha13.symm) (Or.inl ha23.symm) (Or.inr hb23)⟩

end PaperLib.PerfectGraph
