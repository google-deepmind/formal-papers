/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Basic
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import Mathlib.Tactic.TypeStar

/-!
# A long path of a prism is a banister

Take a prism in which one path has length at least three. Use that path as the banister. The other
two paths are the two rungs of a single step, and their interiors form the middle set of the strip.
This file shows that this gives a staircase.

## Main results

* `IsPrism.exists_isStaircase`: the staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- If `R 0, R 1, R 2` form a prism with triangles `a` and `b`, and `R k` has length at least three,
then for some strip `(A, C, B)` the path `R k` from `a k` to `b k` is a staircase banister. The
other two paths are the rungs of the step that covers the strip. -/
theorem IsPrism.exists_isStaircase {a b : Fin 3 → V} {R : Fin 3 → List V} (h : IsPrism G a b R)
    {k : Fin 3} (hlen : 3 ≤ pathLength (R k)) :
    ∃ A C B : Set V, IsStaircase G A C B (a k) (R k) (b k) := by
  obtain ⟨i, j, hij, hki, hkj⟩ := (by decide : ∀ k : Fin 3, ∃ i j, i ≠ j ∧ k ≠ i ∧ k ≠ j) k
  let A : Set V := {a i, a j}
  let B : Set V := {b i, b j}
  let C : Set V := {x | x ∈ R i ∨ x ∈ R j} \ (A ∪ B)
  have hA : ∀ {m : Fin 3} {x : V}, x ∈ R m → x ∈ A → x = a m := by
    rintro m x hx (rfl | rfl) <;> exact congrArg a (h.eq_of_mem (h.a_mem _) hx)
  have hB : ∀ {m : Fin 3} {x : V}, x ∈ R m → x ∈ B → x = b m := by
    rintro m x hx (rfl | rfl) <;> exact congrArg b (h.eq_of_mem (h.b_mem _) hx)
  have hdisj : DisjointStrip A C B := by
    refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr fun x hx hxC => hxC.2 (Or.inl hx),
      Set.disjoint_left.mpr fun x hx hxC => hxC.2 (Or.inr hx)⟩
    rintro x (rfl | rfl) (hx | hx) <;> exact h.a_ne_b _ _ hx
  have hcover : ∀ x ∈ A ∪ B ∪ C, x ∈ R i ∨ x ∈ R j := by
    rintro x (((rfl | rfl) | (rfl | rfl)) | hx)
    exacts [Or.inl (h.a_mem i), Or.inr (h.a_mem j), Or.inl (h.b_mem i), Or.inr (h.b_mem j), hx.1]
  have hrung : ∀ {m : Fin 3}, m = i ∨ m = j → IsRungOfStrip G A C B (a m) (R m) (b m) := by
    refine fun {m} hm => ⟨h.isPathFrom m, hm.imp (congrArg a) (congrArg a),
      hm.imp (congrArg b) (congrArg b), fun x => hA, fun x => hB, fun x hx => ?_⟩
    obtain ⟨hxR, hxa, hxb⟩ := (h.isPathFrom m).mem_interior_iff.mp hx
    refine ⟨?_, fun hx => hx.elim (hxa ∘ hA hxR) (hxb ∘ hB hxR)⟩
    rcases hm with rfl | rfl
    exacts [Or.inl hxR, Or.inr hxR]
  have hadj : ∀ {m : Fin 3}, m = i ∨ m = j → ∀ x ∈ R m, ∀ v ∈ R k,
      (G.Adj x v ↔ (x ∈ A ∧ v = a k) ∨ (x ∈ B ∧ v = b k)) := by
    intro m hm x hx v hv
    rw [h.adj_iff (hm.elim (· ▸ hki.symm) (· ▸ hkj.symm)) hx hv]
    exact or_congr (and_congr_left fun _ => ⟨(· ▸ (hrung hm).left_mem), hA hx⟩)
      (and_congr_left fun _ => ⟨(· ▸ (hrung hm).right_mem), hB hx⟩)
  refine ⟨A, C, B, hdisj.stepConnected_of_isStep ⟨hrung (Or.inl rfl), hrung (Or.inr rfl),
    fun _ => h.disjoint hij, fun _ hu _ => h.adj_iff hij hu⟩ hcover,
    (h.isPathFrom k).isBanister_of_adj_iff (h.ne k) hdisj ?_ fun x hx =>
      (hcover x hx).elim (hadj (Or.inl rfl) x) (hadj (Or.inr rfl) x), hlen⟩
  exact fun v hv hvS => (hcover v hvS).elim (h.disjoint hki hv) (h.disjoint hkj hv)

end PaperLib.PerfectGraph
