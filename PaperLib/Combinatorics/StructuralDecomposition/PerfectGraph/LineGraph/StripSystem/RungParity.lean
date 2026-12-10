/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.Axioms
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.CycleOfRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.StripSystem.CycleThroughEdge
import Mathlib.Tactic.TypeStar

/-!
# All rungs of a strip have the same parity

Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. This file states
that for every edge `uv` of `J`, any two `uv`-rungs have lengths of the same parity. Since `J` is
3-connected, some cycle of `J` with at least four vertices passes through `uv`. Choose a rung for
each other edge of this cycle. Together with any `uv`-rung, these rungs close into a hole, which is
even since `G` is Berge. The length of this hole is the sum of the rung lengths plus the number of
vertices of the cycle. So the parity of the `uv`-rung is fixed by the other rungs.

## Main results

* `even_pathLength_iff_of_isUVRung`: rungs of one strip have the same parity

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 8.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Then for
every edge `uv` of `J`, any two `uv`-rungs `R` and `R'` have lengths of the same parity. This is
statement 8.1 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem even_pathLength_iff_of_isUVRung [Finite V] {U : Type*} [Finite U] (G : SimpleGraph V) (hG :
    IsBerge G)
    (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (u v : U) (huv : J.Adj u v) (R R' : List V)
    (hR : IsUVRung G J S N u v R) (hR' : IsUVRung G J S N u v R') :
    (Even (pathLength R) ↔ Even (pathLength R')) := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  classical
  -- a cycle of `J` through `uv` with at least four vertices, which exists since `J` is 3-connected
  obtain ⟨w, hw2, hnd, hadj⟩ :=
    exists_cycle_through_edge J hJ huv
  -- a rung for every other edge of the cycle
  obtain ⟨Rs, hRs, -⟩ := exists_special_rungs
      hSN
  have hlen : 4 ≤ (u :: v :: w).length := by
    simp only [List.length_cons]
    omega
  have hrot : (u :: v :: w).rotate 1 = v :: (w ++ [u]) := by
    simp [List.rotate_cons_succ]
  have hzip : (u :: v :: w).zip ((u :: v :: w).rotate 1)
      = (u, v) :: ((v :: w).zip (w ++ [u])) := by
    rw [hrot]
    rfl
  have hune : u ∉ (v :: w) := (List.nodup_cons.mp hnd).1
  have hfst : ∀ p ∈ (v :: w).zip (w ++ [u]), p.1 ≠ u := by
    rintro ⟨a, b⟩ hp
    have := (List.of_mem_zip hp).1
    intro hau
    exact hune (hau ▸ this)
  -- The key computation: for any `uv`-rung `Q`, the hole through `Q` and the `R_xy` is even.
  have key : ∀ Q : List V, IsUVRung G J S N u v Q →
      Even (pathLength Q +
        ((((v :: w).zip (w ++ [u])).map (fun p => pathLength (Rs p.1 p.2))).sum
          + (u :: v :: w).length)) := by
    intro Q hQ
    set F : U → U → List V := fun x y => if x = u ∧ y = v then Q else Rs x y with hF
    have hFuv : F u v = Q := by simp [hF]
    have hFother : ∀ p ∈ (v :: w).zip (w ++ [u]), F p.1 p.2 = Rs p.1 p.2 := by
      intro p hp
      have := hfst p hp
      simp [hF, this]
    have hFother' : ∀ p ∈ (v :: w).zip (w ++ [u]),
        pathLength (F p.1 p.2) = pathLength (Rs p.1 p.2) := by
      intro p hp
      rw [hFother p hp]
    have hmain := even_cycle_sum G hG J S N hSN
      (u :: v :: w) hlen hnd F ?_
    · rw [hzip] at hmain
      simp only [List.map_cons, List.sum_cons] at hmain
      rw [hFuv] at hmain
      rw [List.map_congr_left hFother'] at hmain
      · rw [← add_assoc]
        exact hmain
    · intro p hp
      rw [hzip] at hp
      rcases List.mem_cons.mp hp with h | h
      · subst h
        simpa [hFuv] using hQ
      · rw [hFother p h]
        exact hRs p.1 p.2 (hadj p (by rw [hzip]; exact List.mem_cons_of_mem _ h))
  have h1 := key R hR
  have h2 := key R' hR'
  rw [Nat.even_add] at h1 h2
  exact h1.trans h2.symm

end PaperLib.PerfectGraph
