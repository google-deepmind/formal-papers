/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.MarkedIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Parity of final pieces and lines

If a final piece of the path after the last mark were odd, it would give a smaller counterexample.
The same holds for a line whose two ends are not adjacent. So these pieces are even.

## Main results

* `even_tail_of_last_complete`: the final piece is even
* `oriented_line_even`: lines are even

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- A strictly shorter sub-interval with unique `A`-mark at `a` and unique `B`-mark at `b` has
even length in an optimal counterexample. -/
private theorem even_short_slice (G : SimpleGraph V) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (A B : Set V) (hA : AnticonnectedSet G A) (hB : AnticonnectedSet G B)
    (hAB : AnticonnectedSet G (A ∪ B))
    (hAsub : A ⊆ c.X ∪ c.Y) (hBsub : B ⊆ c.X ∪ c.Y)
    (a b : ℕ) (ha : 0 < a) (hab : a + 1 < b) (hb : b < c.core.p.length)
    (hAa : CompleteAtIndex G A c.core.p a) (hBb : CompleteAtIndex G B c.core.p b)
    (honlyA : ∀ k, a ≤ k → k ≤ b → CompleteAtIndex G A c.core.p k → k = a)
    (honlyB : ∀ k, a ≤ k → k ≤ b → CompleteAtIndex G B c.core.p k → k = b) :
    Even (b - a) := by
  classical
  have hal : a < c.core.p.length := by omega
  let q := (c.core.p.drop a).take (b - a + 1)
  have hq := isPathFrom_slice c.core.isPathFrom.isPathList (by omega : a < b) hb
  have hlen : q.length = b - a + 1 :=
    length_slice c.core.p (by omega) hb
  have hplen : pathLength q = b - a := by rw [pathLength, hlen]; omega
  have hsub : ∀ w ∈ q, w ∈ c.core.p :=
    fun _ hw => List.drop_subset _ _ (List.take_subset _ _ hw)
  have hout : ∀ w ∈ q, w ∉ c.X ∪ c.Y := by
    intro w hw
    rintro (hx | hy)
    · exact c.core.notMem_X w (hsub w hw) hx
    · exact c.core.notMem_Y w (hsub w hw) hy
  have huniqA : ∀ w ∈ q, VertexComplete G w A → w = c.core.p[a]'hal := by
    intro w hw hc
    obtain ⟨k, hk, hka, hkb, rfl⟩ :=
      (mem_slice_iff c.core.p (by omega) hb).mp hw
    have he := honlyA k hka hkb ⟨hk, hc⟩
    subst k
    rfl
  have huniqB : ∀ w ∈ q, VertexComplete G w B ↔ w = c.core.p[b]'hb := by
    intro w hw
    constructor
    · intro hc
      obtain ⟨k, hk, hka, hkb, rfl⟩ :=
        (mem_slice_iff c.core.p (by omega) hb).mp hw
      have he := honlyB k hka hkb ⟨hk, hc⟩
      subst k
      rfl
    · rintro rfl
      exact hBb.2
  apply Nat.not_odd_iff_even.mp
  intro hodd
  apply shorter_unique_not_odd G z c hopt A B hA hB hAB q
    (c.core.p[a]'hal) (c.core.p[b]'hb) hq
    (by rw [hplen]; omega) (by rw [hlen]; omega)
    (fun w hw hwA => hout w hw (hAsub hwA))
    (fun w hw hwB => hout w hw (hBsub hwB))
    hAa.2 huniqA huniqB
    (fun hz => c.z_notMem_union (hz.elim (fun h => hAsub h) (fun h => hBsub h)))
    (fun w hw => c.vertexComplete_z w (hw.elim (fun h => hAsub h) (fun h => hBsub h)))
    (fun hz => c.core.z_notMem (hsub z hz))
    (fun w hw => c.core.vertexAnticomplete_z w (hsub w hw))
  rwa [hplen]

/-- Let `c` be an optimal counterexample, and let `A ⊆ X` be anticonnected with `A ∪ Y`
anticonnected. If `i > 0` is the last index of an `A`-complete vertex and `i + 2` is at most the
path length, then the path length minus `i` is even. -/
theorem even_tail_of_last_complete (G : SimpleGraph V) (z : V) (c :
    EvenEdgeCounterexample G z)
    (hopt : IsOptimalCounterexample c) (A : Set V) (hA : AnticonnectedSet G A)
    (hAY : AnticonnectedSet G (A ∪ c.Y)) (hAsub : A ⊆ c.X)
    (i : ℕ) (hi : 0 < i) (hin : i + 2 ≤ pathLength c.core.p)
    (hAi : CompleteAtIndex G A c.core.p i)
    (hlast : ∀ k, i < k → ¬ CompleteAtIndex G A c.core.p k) :
    Even (pathLength c.core.p - i) := by
  classical
  have hpos := path_length_pos c.core.isPathFrom.isPathList
  have hlastidx : c.core.p[c.core.p.length - 1]'(by omega) = c.core.pₙ :=
    getElem_last_of_getLast? c.core.isPathFrom.getLast?_eq hpos
  apply even_short_slice G z c hopt A c.Y hA c.anticonnectedSet_Y hAY
    (fun _ h => Or.inl (hAsub h)) (fun _ h => Or.inr h)
    i (c.core.p.length - 1) hi (by simp only [pathLength] at hin; omega) (by omega) hAi
  · refine ⟨by omega, ?_⟩
    rw [hlastidx]
    exact (c.core.vertexComplete_Y_iff _
      (List.mem_of_mem_getLast? c.core.isPathFrom.getLast?_eq)).mpr rfl
  · intro k hik _ hk
    by_contra hn
    exact hlast k (by omega) hk
  · intro k _ _ hk
    obtain ⟨hkl, hkc⟩ := hk
    have he := (c.core.vertexComplete_Y_iff _ (List.getElem_mem hkl)).mp hkc
    exact c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hlastidx.symm)

/-- Let `c` be an optimal counterexample, and let `A, B ⊆ X ∪ Y` be anticonnected with `A ∪ B`
anticonnected and no common mark away from zero. If the interval from `a` to `b` is a line with an
`A`-mark at `a`, a `B`-mark at `b`, and nonadjacent ends, then `b - a` is even. -/
theorem oriented_line_even (G : SimpleGraph V) (z : V)
    (c : EvenEdgeCounterexample G z) (hopt : IsOptimalCounterexample c)
    (A B : Set V) (hA : AnticonnectedSet G A) (hB : AnticonnectedSet G B)
    (hAB : AnticonnectedSet G (A ∪ B))
    (hAsub : A ⊆ c.X ∪ c.Y) (hBsub : B ⊆ c.X ∪ c.Y)
    (hsep : ∀ i, CompleteAtIndex G A c.core.p i → CompleteAtIndex G B c.core.p i → i = 0)
    (a b : ℕ) (hl : IsMixedLine (CompleteAtIndex G A c.core.p) (CompleteAtIndex G B c.core.p) a b)
    (haA : CompleteAtIndex G A c.core.p a) (hbB : CompleteAtIndex G B c.core.p b)
    (hnadj : ¬ G.Adj (c.core.p[a]'haA.1) (c.core.p[b]'hbB.1)) :
    Even (b - a) := by
  classical
  obtain ⟨ha, hab, -, hclean⟩ := hl
  have hablong : a + 1 < b := by
    by_contra hn
    have he : a + 1 = b := by omega
    exact hnadj ((c.core.isPathFrom.isPathList.adj_iff haA.1 hbB.1).mpr (Or.inl he))
  apply even_short_slice G z c hopt A B hA hB hAB hAsub hBsub
    a b ha hablong hbB.1 haA hbB
  · intro k hka hkb hk
    by_contra hne
    by_cases he : k = b
    · have := hsep b (he ▸ hk) hbB
      omega
    · exact (hclean k (by omega) (by omega)).1 hk
  · intro k hka hkb hk
    by_contra hne
    by_cases he : k = a
    · have := hsep a haA (he ▸ hk)
      omega
    · exact (hclean k (by omega) (by omega)).2 hk

end PaperLib.PerfectGraph
