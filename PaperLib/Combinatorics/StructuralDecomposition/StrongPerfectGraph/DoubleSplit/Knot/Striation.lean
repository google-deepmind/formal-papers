/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Knot.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# A knot gives a striation

Let a Berge graph contain a knot. This file shows that the vertices of the knot carry a striation
with two strips and two antistrips. The strip of a path `P i` consists of its first vertex, its
interior, and its last vertex, and the antistrips come from the antipaths in the same way. If the
sign of `P i` and `Q j` is `0` then the strip and the antistrip are parallel, and if it is `1` they
are co-parallel. Since the four signs have odd sum, the two strips and the two antistrips form a
twist.

A rung of the strip of `P i` is a path with the same ends whose vertices lie on `P i`. The end of `Q
0` that sees its first vertex and the end of `Q 1` that sees its last vertex are adjacent and close
it to a hole, so the rung has odd length.

## Main results

* `Knot.hasStriationOn_verts`: the striation

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

namespace Knot

variable {V : Type*} {G : SimpleGraph V} (k : Knot G)

/-- The strip of the path `P i`: its first vertex, its interior, and its last vertex. -/
private def strip (i : Fin 2) : StripTriple V := pathStrip (k.P i) (k.p i 0) (k.p i 1)

/-- The vertices of the strip of `P i` are the vertices of `P i`. -/
private theorem vertices_strip (i : Fin 2) : (k.strip i).vertices = {v | v ∈ k.P i} :=
  (k.isPathFrom i).vertices_pathStrip

/-- The strip of a path is a strip. -/
private theorem isStrip_strip (i : Fin 2) : IsStrip G (k.strip i) :=
  (k.isPathFrom i).isStrip_pathStrip ((k.p_injective i).ne (by decide))

/-- In a Berge graph, every rung of the strip of a path has odd length. -/
private theorem odd_of_isSRung_strip (hG : IsBerge G) (i : Fin 2) {R : List V}
    (hR : IsSRung G (k.strip i) R) : Odd (pathLength R) := by
  have hRP : ∀ v ∈ R, v ∈ k.P i := fun v hv =>
    (k.vertices_strip i).subset (hR.mem_vertices hv)
  obtain ⟨_, _, hR, rfl, rfl⟩ := hR
  have hs : ∀ a : Fin 2, a + a = 0 ∧ a + 1 + a = 1 := by decide
  have hoff : ∀ j t, k.q j t ∉ R := fun j t h => k.disjoint i j _ (hRP _ h) (k.q_mem j t)
  have hadj : ∀ j t, ∀ v ∈ R, (G.Adj (k.q j t) v ↔ v = k.p i (t + k.sign i j)) := fun j t v hv =>
    (G.adj_comm _ _).trans (k.adj_iff i j t v (hRP v hv))
  refine odd_pathLength_of_two_attachments (s := k.q 0 (k.sign i 0))
    (t := k.q 1 (k.sign i 1 + 1)) hG hR
    (hR.one_le_pathLength_of_ends_ne ((k.p_injective i).ne (by decide)))
    (k.complete 0 _ (k.q_mem 0 _) _ (k.q_mem 1 _)) (fun v hv => ?_) fun v hv => ?_
  · rw [hadj 0 _ v hv, (hs _).1]
  · rw [hadj 1 _ v hv, (hs _).2]

/-- The strip of `P i` is parallel to the antistrip of `Q j` if the sign is `0`, and co-parallel to
it if the sign is `1`. -/
private theorem parallel_strip (i j : Fin 2) :
    (k.sign i j = 0 → ParallelStripAntistrip G (k.strip i) (k.compl.strip j)) ∧
      (k.sign i j = 1 → CoParallel G (k.strip i) (k.compl.strip j)) := by
  have hZ : ∀ {w}, w ∈ interior (k.Q j) → w ∈ k.Q j ∧ ∀ t, w ≠ k.q j t := fun hw =>
    ((k.isAntipathFrom j).mem_interior_iff.mp hw).imp_right Fin.forall_fin_two.mpr
  have hC : ∀ {u}, u ∈ interior (k.P i) → u ∈ k.P i ∧ ∀ s, u ≠ k.p i s := fun hu =>
    ((k.isPathFrom i).mem_interior_iff.mp hu).imp_right Fin.forall_fin_two.mpr
  have hne : ∀ s a : Fin 2, s + a ≠ s + a + 1 ∧ s + 1 ≠ s + a + a := by decide
  -- the end `p i s` sees `q j (s + sign i j)` and the interior of `Q j`
  have hcomp : ∀ s, G.IsCompleteBetween {k.p i s}
      ({k.q j (s + k.sign i j)} ∪ {w | w ∈ interior (k.Q j)}) := by
    rintro s _ rfl w hw
    refine not_not.mp fun h => ?_
    rcases hw with rfl | hw
    · exact (hne s _).1 (k.q_injective j ((k.not_adj_iff i j s _ (k.q_mem j _)).mp h))
    · exact (hZ hw).2 _ ((k.not_adj_iff i j s w (hZ hw).1).mp h)
  -- the end `q j (s + sign i j)` misses `p i (s + 1)` and the interior of `P i`
  have hanti : ∀ s, G.IsAntiCompleteBetween {k.q j (s + k.sign i j)}
      ({k.p i (s + 1)} ∪ {u | u ∈ interior (k.P i)}) := by
    rintro s _ rfl u hu h
    rcases hu with rfl | hu
    · exact (hne s _).2 (k.p_injective i ((k.adj_iff i j _ _ (k.p_mem i _)).mp h.symm))
    · exact (hC hu).2 _ ((k.adj_iff i j _ u (hC hu).1).mp h.symm)
  constructor <;> intro h <;> rw [h] at hcomp hanti <;>
    exact ⟨hcomp 0, hcomp 1, hanti 0, hanti 1⟩

/-- The two strips and the two antistrips of a knot form a twist. -/
private theorem isTwist_strip :
    IsTwist G (k.strip 0) (k.strip 1) (k.compl.strip 0) (k.compl.strip 1) := by
  have h : ∀ i j,
      (k.sign i j = 0 ∧ ParallelStripAntistrip G (k.strip i) (k.compl.strip j)) ∨
        (k.sign i j = 1 ∧ CoParallel G (k.strip i) (k.compl.strip j)) := fun i j =>
    ((by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) (k.sign i j)).imp
      (fun h => ⟨h, (k.parallel_strip i j).1 h⟩) fun h => ⟨h, (k.parallel_strip i j).2 h⟩
  have hsum := k.sign_sum
  rcases h 0 0 with ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ <;> rcases h 0 1 with ⟨e₂, h₂⟩ | ⟨e₂, h₂⟩ <;>
    rcases h 1 0 with ⟨e₃, h₃⟩ | ⟨e₃, h₃⟩ <;> rcases h 1 1 with ⟨e₄, h₄⟩ | ⟨e₄, h₄⟩ <;>
    rw [e₁, e₂, e₃, e₄] at hsum <;> first
    | exact absurd hsum (by decide)
    | simp only [IsTwist, AgreeOn, DisagreeOn, h₁, h₂, h₃, h₄, true_and, true_or, or_true]

/-- If a Berge graph contains a knot, then it has a striation whose vertices are those of the knot.
-/
theorem hasStriationOn_verts (hG : IsBerge G) : HasStriationOn G k.verts := by
  have h01 : ∀ {i i' : Fin 2}, i ≠ i' → (i = 0 ∧ i' = 1) ∨ (i = 1 ∧ i' = 0) := by decide
  have h : IsStriation G k.strip k.compl.strip :=
    { nontrivial_strips := inferInstance
      nontrivial_antistrips := inferInstance
      isStrip := k.isStrip_strip
      isAntistrip := k.compl.isStrip_strip
      disjoint_strips := fun {i i'} h => by
        rw [k.vertices_strip, k.vertices_strip]
        exact Set.disjoint_left.mpr fun v hv hv' => h (k.eq_of_mem_P hv hv')
      disjoint_strip_antistrip := fun i j => by
        rw [k.vertices_strip, k.compl.vertices_strip]
        exact Set.disjoint_left.mpr fun v hv hv' => k.disjoint i j v hv hv'
      odd_of_isSRung := k.odd_of_isSRung_strip hG
      odd_of_isSRung_compl := k.compl.odd_of_isSRung_strip hG.compl
      anticomplete_strips := fun {i i'} h => by
        rw [k.vertices_strip, k.vertices_strip]
        exact fun u hu w hw => k.anticomplete_of_ne h hu hw
      complete_antistrips := fun {j j'} h => by
        rw [k.compl.vertices_strip, k.compl.vertices_strip]
        exact fun u hu w hw => k.complete_of_ne h hu hw
      parallel_or_coParallel := fun i j =>
        ((by decide : ∀ s : Fin 2, s = 0 ∨ s = 1) (k.sign i j)).imp (k.parallel_strip i j).1
          (k.parallel_strip i j).2
      exists_isTwist_of_strips := fun h => by
        refine ⟨0, 1, by decide, ?_⟩
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h01 h
        exacts [k.isTwist_strip, k.isTwist_strip.swap_strips]
      exists_isTwist_of_antistrips := fun h => by
        refine ⟨0, 1, by decide, ?_⟩
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h01 h
        exacts [k.isTwist_strip, k.isTwist_strip.swap_antistrips] }
  convert h.hasStriationOn
  ext v
  simp only [striationVertices, k.vertices_strip, k.compl.vertices_strip, Set.mem_union,
    Set.mem_iUnion]
  exact Iff.rfl

end Knot

end PaperLib.PerfectGraph
