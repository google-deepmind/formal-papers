/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Tactic.TypeStar

/-!
# Edges between a banister and its strip

Let `a₀-R₀-b₀` be a banister for a strip `(A, C, B)`. The end `a₀` is complete to `A`, the end `b₀`
is complete to `B`, and the banister has no other edges to the strip. This file states this as one
equivalence, which also characterizes banisters. It gives the versions for a vertex of `A` or `B`
and for a rung, and extends the banister by a vertex at each end.

## Main results

* `IsBanister.adj_iff`: the edges between the strip and a banister
* `IsPathFrom.isBanister_of_adj_iff`: a path with exactly these edges to the strip is a banister
* `IsBanister.adj_left_iff`, `IsBanister.adj_right_iff`: the edges from `A` and from `B`
* `IsBanister.eq_right_of_vertexComplete`, `IsBanister.not_vertexComplete`: vertices of the banister
  that are complete to `B` or to `A ∪ B`
* `IsStaircase.notMem_of_vertexComplete_right`, `IsStaircase.notMem_of_vertexComplete_left`: a
  vertex complete to `B` other than `b₀`, or complete to `A` other than `a₀`, lies outside the
  staircase
* `IsStaircase.rightDiagonal`, `IsStaircase.leftDiagonal`: a vertex complete to `B` that sees `a₀`
  is right-diagonal, and a vertex complete to `A` that sees `b₀` is left-diagonal
* `IsBanister.isPathFrom_cons_concat`: the banister with a new vertex at each end
* `IsBanister.adj_rung_iff`: the edges between a banister and a rung
* `IsBanister.isPathFrom_across_rung`: a rung between the two ends of a banister

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}

/-- If the strip has a banister, then `A` and `B` are disjoint, because the first end of the
banister sees every vertex of `A` and no vertex of `B`. -/
theorem IsBanister.disjoint (h : IsBanister G A C B a₀ R₀ b₀) : Disjoint A B :=
  Set.disjoint_left.mpr fun x hxA hxB =>
    h.isLeftStar.anticomplete x (Or.inl hxB) (h.isLeftStar.complete x hxA)

/-- The first end of a banister lies on it. -/
theorem IsBanister.first_mem (h : IsBanister G A C B a₀ R₀ b₀) : a₀ ∈ R₀ :=
  h.isPathFrom.ends_mem.1

/-- The last end of a banister lies on it. -/
theorem IsBanister.last_mem (h : IsBanister G A C B a₀ R₀ b₀) : b₀ ∈ R₀ :=
  h.isPathFrom.ends_mem.2

/-- The two ends of a banister are distinct when `A` is nonempty. -/
theorem IsBanister.ends_ne (h : IsBanister G A C B a₀ R₀ b₀) (hA : A.Nonempty) : a₀ ≠ b₀ := by
  obtain ⟨x, hx⟩ := hA
  exact fun he =>
    h.isRightStar.anticomplete x (Or.inl hx) (he ▸ h.isLeftStar.complete x hx)

/-- The edges between the strip and the banister `a₀-R₀-b₀` join `A` to `a₀` and `B` to `b₀`. -/
theorem IsBanister.adj_iff (h : IsBanister G A C B a₀ R₀ b₀) {x v : V} (hx : x ∈ A ∪ B ∪ C)
    (hv : v ∈ R₀) : G.Adj x v ↔ (x ∈ A ∧ v = a₀) ∨ (x ∈ B ∧ v = b₀) := by
  constructor
  · intro hadj
    have hl := h.isLeftStar.anticomplete x
    have hr := h.isRightStar.anticomplete x
    have hi : v ∈ interior R₀ → ¬ G.Adj v x := fun hv => h.interior_anticomplete hv hx
    rw [h.isPathFrom.mem_interior_iff] at hi
    simp only [Set.mem_union] at hx hl hr
    grind [hadj.symm]
  · rintro (⟨hxA, hva⟩ | ⟨hxB, hvb⟩)
    · exact hva ▸ (h.isLeftStar.complete x hxA).symm
    · exact hvb ▸ (h.isRightStar.complete x hxB).symm

/-- The only neighbour of a vertex of `A` on the banister `a₀-R₀-b₀` is `a₀`. -/
theorem IsBanister.adj_left_iff (h : IsBanister G A C B a₀ R₀ b₀) {x v : V} (hx : x ∈ A)
    (hv : v ∈ R₀) : G.Adj x v ↔ v = a₀ :=
  (h.adj_iff (Or.inl (Or.inl hx)) hv).trans
    ⟨fun h' => h'.elim And.right fun h' => (Set.disjoint_left.mp h.disjoint hx h'.1).elim,
      fun h' => Or.inl ⟨hx, h'⟩⟩

/-- The only neighbour of a vertex of `B` on the banister `a₀-R₀-b₀` is `b₀`. -/
theorem IsBanister.adj_right_iff (h : IsBanister G A C B a₀ R₀ b₀) {x v : V} (hx : x ∈ B)
    (hv : v ∈ R₀) : G.Adj x v ↔ v = b₀ :=
  h.swap.adj_left_iff hx (List.mem_reverse.mpr hv)

/-- A path outside the strip is a banister if its first vertex is complete to `A`, its last vertex
is complete to `B`, only its first vertex has a neighbour in `A ∪ C`, and only its last vertex has a
neighbour in `B ∪ C`. -/
theorem IsPathFrom.isBanister (hR : IsPathFrom G R₀ a₀ b₀) (hne : a₀ ≠ b₀)
    (hout : ∀ v ∈ R₀, v ∉ A ∪ B ∪ C) (ha₀ : VertexComplete G a₀ A) (hb₀ : VertexComplete G b₀ B)
    (hA : ∀ v ∈ R₀, ∀ x ∈ A ∪ C, G.Adj v x → v = a₀)
    (hB : ∀ v ∈ R₀, ∀ x ∈ B ∪ C, G.Adj v x → v = b₀) : IsBanister G A C B a₀ R₀ b₀ := by
  obtain ⟨h₁, h₂⟩ := hR.ends_mem
  refine ⟨hR, hout, ⟨hout a₀ h₁, ha₀, fun x hx h => hne (hB a₀ h₁ x hx h)⟩,
    ⟨hout b₀ h₂, hb₀, fun x hx h => hne (hA b₀ h₂ x hx h).symm⟩, fun v hv x hx h => ?_⟩
  obtain ⟨hvR, hva, hvb⟩ := hR.mem_interior_iff.mp hv
  rcases hx with (hx | hx) | hx
  exacts [hva (hA v hvR x (Or.inl hx) h), hvb (hB v hvR x (Or.inl hx) h),
    hva (hA v hvR x (Or.inr hx) h)]

/-- A path `a₀-R₀-b₀` with distinct ends that avoids the strip is a banister if the edges between
the strip and the path are exactly those from `A` to `a₀` and from `B` to `b₀`. -/
theorem IsPathFrom.isBanister_of_adj_iff (hR : IsPathFrom G R₀ a₀ b₀) (hne : a₀ ≠ b₀)
    (hdisj : DisjointStrip A C B) (hout : ∀ v ∈ R₀, v ∉ A ∪ B ∪ C)
    (hadj : ∀ x ∈ A ∪ B ∪ C, ∀ v ∈ R₀, (G.Adj x v ↔ (x ∈ A ∧ v = a₀) ∨ (x ∈ B ∧ v = b₀))) :
    IsBanister G A C B a₀ R₀ b₀ := by
  obtain ⟨ha₀, hb₀⟩ := hR.ends_mem
  refine hR.isBanister hne hout
    (fun x hx => ((hadj x (Or.inl (Or.inl hx)) a₀ ha₀).mpr (Or.inl ⟨hx, rfl⟩)).symm)
    (fun x hx => ((hadj x (Or.inl (Or.inr hx)) b₀ hb₀).mpr (Or.inr ⟨hx, rfl⟩)).symm)
    (fun v hv x hx h => ?_) fun v hv x hx h => ?_
  · exact ((hadj x (hx.imp_left Or.inl) v hv).mp h.symm).elim And.right fun h' =>
      (hx.elim (hdisj.disjoint_left_right.notMem_of_mem_right h'.1)
        (hdisj.disjoint_right_middle.notMem_of_mem_left h'.1)).elim
  · exact ((hadj x (hx.imp_left Or.inr) v hv).mp h.symm).elim (fun h' =>
      (hx.elim (hdisj.disjoint_left_right.notMem_of_mem_left h'.1)
        (hdisj.disjoint_left_middle.notMem_of_mem_left h'.1)).elim) And.right

/-- If a vertex of the banister `a₀-R₀-b₀` is complete to the nonempty set `B`, then it is `b₀`. -/
theorem IsBanister.eq_right_of_vertexComplete (h : IsBanister G A C B a₀ R₀ b₀) (hB : B.Nonempty)
    {v : V} (hv : v ∈ R₀) (hvB : VertexComplete G v B) : v = b₀ := by
  obtain ⟨y, hy⟩ := hB
  exact (h.adj_right_iff hy hv).mp (hvB y hy).symm

/-- A vertex that is complete to `B` and different from `b₀` lies outside the staircase. -/
theorem IsStaircase.notMem_of_vertexComplete_right (hK : IsStaircase G A C B a₀ R₀ b₀) {v : V}
    (hv : VertexComplete G v B) (hvb : v ≠ b₀) : v ∉ staircaseVertices A C B R₀ := by
  rintro (h | h)
  · exact hvb (hK.isBanister.eq_right_of_vertexComplete hK.stepConnected.right_nonempty h hv)
  · exact hK.stepConnected.notMem_of_vertexComplete_right hv h

/-- A vertex that is complete to `A` and different from `a₀` lies outside the staircase. -/
theorem IsStaircase.notMem_of_vertexComplete_left (hK : IsStaircase G A C B a₀ R₀ b₀) {v : V}
    (hv : VertexComplete G v A) (hva : v ≠ a₀) : v ∉ staircaseVertices A C B R₀ :=
  staircaseVertices_swap_ends A C B R₀ ▸
    hK.swap.notMem_of_vertexComplete_right hv hva

/-- A vertex that is complete to `B` and adjacent to `a₀` is right-diagonal. -/
theorem IsStaircase.rightDiagonal (hK : IsStaircase G A C B a₀ R₀ b₀) {v : V}
    (hv : VertexComplete G v B) (hva : G.Adj v a₀) : RightDiagonal G A C B a₀ R₀ v := by
  refine ⟨hK.notMem_of_vertexComplete_right hv ?_, Set.forall_mem_union.mpr ⟨hv, by simpa⟩⟩
  rintro rfl
  have := hK.three_le_length
  exact hK.isBanister.isPathFrom.not_adj_of_two_le_pathLength (by omega) hva.symm

/-- A vertex that is complete to `A` and adjacent to `b₀` is left-diagonal. -/
theorem IsStaircase.leftDiagonal (hK : IsStaircase G A C B a₀ R₀ b₀) {v : V}
    (hv : VertexComplete G v A) (hvb : G.Adj v b₀) : LeftDiagonal G A C B R₀ b₀ v :=
  leftDiagonal_swap.mpr (hK.swap.rightDiagonal hv hvb)

/-- If `A` and `B` are nonempty, then no vertex of the banister is complete to `A ∪ B`. -/
theorem IsBanister.not_vertexComplete (h : IsBanister G A C B a₀ R₀ b₀) (hA : A.Nonempty)
    (hB : B.Nonempty) {v : V} (hv : v ∈ R₀) : ¬ VertexComplete G v (A ∪ B) := by
  intro hc
  have hva : v = a₀ := h.swap.eq_right_of_vertexComplete hA (List.mem_reverse.mpr hv)
    fun y hy => hc y (Or.inl hy)
  have hvb : v = b₀ := h.eq_right_of_vertexComplete hB hv fun y hy => hc y (Or.inr hy)
  exact h.ends_ne hA (hva.symm.trans hvb)

/-- If `x ∈ A` and `y ∈ B` are not adjacent, then the banister `a₀-R₀-b₀` with `x` put before it and
`y` put after it is a path from `x` to `y`. -/
theorem IsBanister.isPathFrom_cons_concat (h : IsBanister G A C B a₀ R₀ b₀) {x y : V}
    (hx : x ∈ A) (hy : y ∈ B) (hxy : ¬ G.Adj x y) : IsPathFrom G (x :: (R₀ ++ [y])) x y := by
  exact h.isPathFrom.cons_concat (h.isLeftStar.complete x hx).symm
    (h.isRightStar.complete y hy).symm hxy (h.disjoint.ne_of_mem hx hy)
    (fun v hv hva hadj => hva ((h.adj_left_iff hx hv).mp hadj))
    fun v hv hvb hadj => hvb ((h.adj_right_iff hy hv).mp hadj)

/-- The only edges between a banister `a₀-R₀-b₀` and a rung `a-R-b` are `a₀a` and `b₀b`. -/
theorem IsBanister.adj_rung_iff {a b : V} {R : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hr : IsRungOfStrip G A C B a R b) :
    JoinedAtEnds G R₀ a₀ b₀ R a b := by
  intro u hu w hw
  rw [SimpleGraph.adj_comm, hban.adj_iff (hr.mem_strip w hw) hu]
  refine or_congr ?_ ?_
  · exact ⟨fun h => ⟨h.2, hr.eq_left w hw h.1⟩, fun h => ⟨h.2 ▸ hr.left_mem, h.1⟩⟩
  · exact ⟨fun h => ⟨h.2, hr.eq_right w hw h.1⟩, fun h => ⟨h.2 ▸ hr.right_mem, h.1⟩⟩

/-- If the ends of the banister `a₀-R₀-b₀` are not adjacent, then a rung with `a₀` put before it and
`b₀` put after it is a path from `a₀` to `b₀`. -/
theorem IsBanister.isPathFrom_across_rung {a b : V} {R : List V}
    (h : IsBanister G A C B a₀ R₀ b₀) (hr : IsRungOfStrip G A C B a R b) (hnadj : ¬ G.Adj a₀ b₀) :
    IsPathFrom G (a₀ :: (R ++ [b₀])) a₀ b₀ := by
  have hne := h.ends_ne ⟨a, hr.left_mem⟩
  obtain ⟨ha₀, hb₀⟩ := h.isPathFrom.ends_mem
  refine hr.isPathFrom.cons_concat (h.isLeftStar.complete a hr.left_mem)
    (h.isRightStar.complete b hr.right_mem) hnadj hne (fun x hx hxa => ?_) fun x hx hxb => ?_
  · simp [h.adj_rung_iff hr a₀ ha₀ x hx, hxa, hne]
  · simp [h.adj_rung_iff hr b₀ hb₀ x hx, hxb, hne.symm]

end PaperLib.PerfectGraph
