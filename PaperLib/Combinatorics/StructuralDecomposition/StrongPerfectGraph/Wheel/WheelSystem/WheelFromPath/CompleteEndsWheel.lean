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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Hole
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAppend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OnlyTwoComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.WheelSystem.WheelFromPath.CommonNonneighbour
import Mathlib.Tactic.TypeStar

/-!
# A wheel from a path with complete ends

Let `X` and `Y` be disjoint nonempty anticonnected sets complete to each other, and let `P` be a
path off `X ∪ Y` of length at least four whose only `X`-complete vertices are its ends. This file
shows that `P` gives a wheel with hub `Y` when its `Y`-complete vertices follow one of three
patterns.

In each pattern, two consecutive internal vertices `b` and `c` of the path are `Y`-complete. Some
member `x` of `X` is adjacent to neither of them, and the part of `P` around `b` and `c` closes
through `x` to a hole. In the first two patterns this hole is the rim of the wheel. In the third
pattern `bc` would be its only `Y`-complete edge, and the vertex `x` is `Y`-complete too. This is
impossible in the class `F₇`.

## Main results

* `IsCompleteEndsPath.vertexComplete_or`: the third pattern is impossible
* `exists_wheel_of_path_with_complete_ends`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {X Y : Set V} {P : List V} {p₁ pₙ a b c d : V}

/-- Let `a, b, c, d` be consecutive vertices of a path `P` with complete ends for `X` and `Y`. Then
some `x ∈ X` is adjacent to neither `b` nor `c`, and there is a hole of length at least six that
contains `x, a, b, c, d` and otherwise only vertices of `P`. -/
private theorem IsCompleteEndsPath.exists_hole [Finite V] (hG : InF7 G)
    (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hP : [a, b, c, d] <:+: P) :
    ∃ x ∈ X, ¬ G.Adj x b ∧ ¬ G.Adj x c ∧ ∃ C, IsHoleList G C ∧ 6 ≤ C.length ∧
      (∀ v ∈ C, v = x ∨ v ∈ P) ∧ ∀ v ∈ [x, a, b, c, d], v ∈ C := by
  obtain ⟨L, M, rfl⟩ := hP
  obtain ⟨-, hbc, -⟩ := isPathList_four_iff.mp (h.isPathList.of_infix ⟨L, M, rfl⟩ (by simp))
  have heq : L ++ [a, b, c, d] ++ M = (L ++ [a]) ++ [b, c] ++ d :: M := by simp
  rw [heq] at h ⊢
  have hX : ∀ v ∈ [b, c], ¬ VertexComplete G v X := fun v hv =>
    h.not_vertexComplete_left_interior v (by
      rw [List.append_assoc, List.cons_append, interior_append_cons b (by simp) (by simp)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [interior])
  obtain ⟨x, hx, hxb, hxc⟩ := exists_common_nonneighbour_of_path hG.toInF6 h.left_anticonnected
    h.isPathFrom h.five_le_length h.vertexComplete_left_first h.vertexComplete_left_last
    (x := b) (y := c) (by simp) (by simp) hbc (hX b (by simp)) (hX c (by simp))
  have hfirst : p₁ ∈ L ++ [a] := List.mem_of_mem_head? (by
    simpa [List.head?_append] using h.isPathFrom.head?_eq)
  have hlast : pₙ ∈ d :: M := List.mem_of_getLast? (by
    simpa [List.getLast?_append_of_ne_nil] using h.isPathFrom.getLast?_eq)
  obtain ⟨L', M', hL', hLL, hM', hMM, hC⟩ := h.isPathList.exists_hole_through_gap
    (fun hm => (h.notMem x hm).1 hx) (by simp) (by simp [hxb, hxc])
    ⟨p₁, hfirst, (h.vertexComplete_left_first x hx).symm⟩
    ⟨pₙ, hlast, (h.vertexComplete_left_last x hx).symm⟩
  -- The vertices `a` and `d` are on the hole.
  obtain ⟨L₀, rfl⟩ : ∃ L₀, L' = L₀ ++ [a] :=
    ((List.suffix_concat_iff.mp hLL).resolve_left hL').imp fun _ h => h.1
  obtain ⟨M₀, rfl⟩ : ∃ M₀, M' = d :: M₀ :=
    ((List.prefix_cons_iff.mp hMM).resolve_left hM').imp fun _ h => h.1
  refine ⟨x, hx, hxb, hxc, _, hC, ?_, fun v hv => ?_, by simp⟩
  · have h3 := Nat.even_iff.mp (hG.isBerge.even_of_isHoleList hC)
    simp only [List.length_cons, List.length_append, List.length_nil] at h3 ⊢
    omega
  · refine (List.mem_cons.mp hv).imp_right fun hv => ?_
    rcases List.mem_append.mp hv with hv | hv
    · exact List.mem_append_left _ ((List.mem_append.mp hv).elim
        (fun hv => List.mem_append_left _ (hLL.subset hv)) fun hv => List.mem_append_right _ hv)
    · exact List.mem_append_right _ (hMM.subset hv)

/-- Let `a, b, c, d` be consecutive vertices of a path with complete ends for `X` and `Y` in a graph
of the class `F₇`. If `b` and `c` are `Y`-complete, then so is `a` or `d`. Otherwise some hole would
have exactly one `Y`-complete edge and a third `Y`-complete vertex. -/
theorem IsCompleteEndsPath.vertexComplete_or [Finite V] (hG : InF7 G)
    (h : IsCompleteEndsPath G X Y P p₁ pₙ) (hP : [a, b, c, d] <:+: P) (hbY : VertexComplete G b Y)
    (hcY : VertexComplete G c Y) : VertexComplete G a Y ∨ VertexComplete G d Y := by
  by_contra! hno
  obtain ⟨x, hx, hxb, hxc, C, hC, hC6, hCP, hmem⟩ := h.exists_hole hG hP
  obtain ⟨L, M, rfl⟩ := hP
  obtain ⟨-, hbc, -⟩ := isPathList_four_iff.mp (h.isPathList.of_infix ⟨L, M, rfl⟩ (by simp))
  have hxP : ∀ v ∈ L ++ [a, b, c, d] ++ M, x ≠ v := fun v hv hxv => (h.notMem v hv).1 (hxv ▸ hx)
  refine (only_two_complete hG.isBerge hG.not_isOddWheel hC hC6
    h.right_anticonnected (fun v hv => ?_) (hmem b (by simp)) (hmem c (by simp)) hbc hbY hcY
    (fun w hw hadj hwY => ?_) x (hmem x (by simp)) (h.isCompleteBetween hx)).elim
    (hxP b (by simp)) (hxP c (by simp))
  · rcases hCP v hv with rfl | hv
    exacts [Set.disjoint_left.mp h.disjoint hx, (h.notMem v hv).2]
  have hwbc : ¬ (¬ G.Adj w b ∧ ¬ G.Adj w c) := fun hno => hadj.elim hno.1 hno.2
  rcases hCP w hw with rfl | hw
  · exact (hwbc ⟨hxb, hxc⟩).elim
  have hLbc : w ∉ L := fun hwL => hwbc (by
    constructor <;> exact IsPathList.not_adj_of_append (L := L) (N := [a])
      (M := b :: c :: d :: M) (by simpa using h.isPathList) (by simp) hwL (by simp))
  have hMbc : w ∉ M := fun hwM => hwbc (by
    constructor <;> exact fun hwb => IsPathList.not_adj_of_append (L := L ++ [a, b, c]) (N := [d])
      (M := M) (by simpa using h.isPathList) (by simp) (by simp) hwM hwb.symm)
  have hwa : w ≠ a := fun hwa => hno.1 (hwa ▸ hwY)
  have hwd : w ≠ d := fun hwd => hno.2 (hwd ▸ hwY)
  simpa [hLbc, hMbc, hwa, hwd] using hw

/-- Let `G` be in `F₇`, and let `X` and `Y` be disjoint nonempty anticonnected sets complete to each
other. Let `p₁-⋯-pₙ` be a path off `X ∪ Y` of length at least four whose only `X`-complete vertices
are `p₁` and `pₙ`. Suppose that `p₁`, `p₂` and `p₃` are `Y`-complete, or some four consecutive
vertices are `Y`-complete, or some `pᵢ` and `pᵢ₊₁` are `Y`-complete while `pᵢ₋₁` and `pᵢ₊₂` are not.
Then there is a wheel with hub `Y`. This is statement 21.1 of Chudnovsky, Robertson, Seymour and
Thomas (2006). -/
theorem exists_wheel_of_path_with_complete_ends [Finite V] (hG : InF7 G)
    (h : IsCompleteEndsPath G X Y P p₁ pₙ)
    (hP : (∃ a b c, [a, b, c] <+: P ∧ VertexComplete G a Y ∧ VertexComplete G b Y ∧
        VertexComplete G c Y) ∨
      (∃ a b c d, [a, b, c, d] <:+: P ∧ VertexComplete G a Y ∧ VertexComplete G b Y ∧
        VertexComplete G c Y ∧ VertexComplete G d Y) ∨
      ∃ a b c d, [a, b, c, d] <:+: P ∧ ¬ VertexComplete G a Y ∧ VertexComplete G b Y ∧
        VertexComplete G c Y ∧ ¬ VertexComplete G d Y) :
    ∃ C, IsWheel G C Y := by
  -- In each case four consecutive vertices `a, b, c, d` have `b` and `c` complete to `Y`.
  obtain ⟨a, b, c, d, hinf, hbY, hcY, hcase⟩ : ∃ a b c d, [a, b, c, d] <:+: P ∧
      VertexComplete G b Y ∧ VertexComplete G c Y ∧
      ((a = p₁ ∧ VertexComplete G a Y) ∨ (VertexComplete G a Y ∧ VertexComplete G d Y)) := by
    rcases hP with ⟨a, b, c, ⟨M, rfl⟩, ha, hb, hc⟩ | ⟨a, b, c, d, hinf, ha, hb, hc, hd⟩ |
      ⟨a, b, c, d, hinf, ha, hb, hc, hd⟩
    · obtain ⟨d, M, rfl⟩ := List.exists_cons_of_ne_nil (l := M) (by
        rintro rfl
        simpa using h.five_le_length)
      exact ⟨a, b, c, d, ⟨[], M, by simp⟩, hb, hc,
        Or.inl ⟨by simpa using h.isPathFrom.head?_eq, ha⟩⟩
    · exact ⟨a, b, c, d, hinf, hb, hc, Or.inr ⟨ha, hd⟩⟩
    · exact ((h.vertexComplete_or hG hinf hb hc).elim ha hd).elim
  obtain ⟨x, hx, hxb, hxc, C, hC, hC6, hCP, hmem⟩ := h.exists_hole hG hinf
  have hpath : IsPathList G [a, b, c, d] := h.isPathList.of_infix hinf (by simp)
  obtain ⟨hab, hbc, hcd, -⟩ := isPathList_four_iff.mp hpath
  have hnd := hpath.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab', hac, had⟩, ⟨hbc', hbd⟩, hcd', -⟩ := hnd
  refine ⟨C, hC, hC6, h.right_nonempty, h.right_anticonnected, fun v hv => ?_, ?_⟩
  · rcases hCP v hv with rfl | hv
    exacts [Set.disjoint_left.mp h.disjoint hx, (h.notMem v hv).2]
  rcases hcase with ⟨rfl, haY⟩ | ⟨haY, hdY⟩
  · -- The edges `xa` and `bc` are disjoint.
    have hxP : ∀ v ∈ [a, b, c, d], x ≠ v := fun v hv hxv =>
      (h.notMem v (hinf.subset hv)).1 (hxv ▸ hx)
    exact ⟨x, a, b, c, hmem x (by simp), hmem a (by simp), hmem b (by simp), hmem c (by simp),
      ⟨(h.vertexComplete_left_first x hx).symm, h.isCompleteBetween hx, haY⟩, ⟨hbc, hbY, hcY⟩,
      hxP b (by simp), hxP c (by simp), hab', hac⟩
  · -- The edges `ab` and `cd` are disjoint.
    exact ⟨a, b, c, d, hmem a (by simp), hmem b (by simp), hmem c (by simp), hmem d (by simp),
      ⟨hab, haY, hbY⟩, ⟨hcd, hcY, hdY⟩, hac, had, hbc', hbd⟩

end PaperLib.PerfectGraph
