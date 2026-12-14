/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockData
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SecondCompleteVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SecondVertexMisses
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar

/-!
# Two antiholes of different parity

Two adjacent vertices of the path, one complete to `W` and one complete to `X \ {x_s}`, give two
antiholes whose lengths differ by one. One of them is odd, which is impossible.

## Main results

* `adjacent_complete_contradiction`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- Two adjacent vertices `u, v ∈ P \ {p₁}`, with `u` complete to `W` and `v` complete to
`X \ {x_s}`, combine with `z` and `s.qX` to form an antihole. -/
private theorem antihole_of_adjacent_completions (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (ht0 : s.t₀ = 0) {u v : V} (huP : u ∈ c.core.p) (hvP : v ∈ c.core.p)
    (hune : u ≠ c.core.p₁) (hvne : v ≠ c.core.p₁) (huv : G.Adj u v)
    (huW : VertexComplete G u (FirstMissBlocks.missSet s))
    (hvV : VertexComplete G v
      (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)})) :
    IsAntiholeList G (z :: u :: (s.qX ++ [v])) := by
  classical
  have hs := s.one_lt_length_qX
  let xs := s.qX[s.qX.length - 1]'(by omega)
  have hxsX : xs ∈ c.X := (s.mem_qX_iff xs).mp (List.getElem_mem (by omega))
  have hW : FirstMissBlocks.missSet s = c.X \ {s.x₁} := by simp [FirstMissBlocks.missSet, ht0]
  have hux : ¬ G.Adj u s.x₁ := fun ha =>
    hune ((hfirst u huP).mp (FirstMissBlocks.vertexComplete_X_of_missSet s huW ha.symm))
  have hvxs : ¬ G.Adj v xs := fun ha => hvne ((hfirst v hvP).mp fun x hx =>
    if he : x = xs then by simpa only [he] using ha else hvV x ⟨hx, he⟩)
  have hqpath : IsPathList Gᶜ s.qX := by
    have ht := isPathList_take s.isAntipathFrom.isAntipathList (k := s.qX.length) (by omega)
    simpa only [List.take_left] using ht
  have hq : IsAntipathFrom G s.qX s.x₁ xs := by
    refine ⟨hqpath, s.head?_qX_eq, ?_⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  have huq : u ∉ s.qX := fun hm => c.core.notMem_X u huP ((s.mem_qX_iff u).mp hm)
  have hvq : v ∉ s.qX := fun hm => c.core.notMem_X v hvP ((s.mem_qX_iff v).mp hm)
  have hR : IsAntipathFrom G (u :: (s.qX ++ [v])) u v := by
    apply isPathFrom_cons_concat hq
    · exact (SimpleGraph.compl_adj G u s.x₁).mpr
        ⟨fun he => c.core.notMem_X u huP (he ▸ FirstMissBlocks.x₁_mem s), hux⟩
    · exact (SimpleGraph.compl_adj G v xs).mpr
        ⟨fun he => c.core.notMem_X v hvP (he ▸ hxsX), hvxs⟩
    · exact fun ha => ((SimpleGraph.compl_adj G u v).mp ha).2 huv
    · exact huv.ne
    · exact huq
    · exact hvq
    · intro x hx hne ha
      exact ((SimpleGraph.compl_adj G u x).mp ha).2
        (huW x (by rw [hW]; exact ⟨(s.mem_qX_iff x).mp hx, hne⟩))
    · intro x hx hne ha
      exact ((SimpleGraph.compl_adj G v x).mp ha).2 (hvV x ⟨(s.mem_qX_iff x).mp hx, hne⟩)
  have hzR : z ∉ u :: (s.qX ++ [v]) := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · exact c.core.z_notMem ((congrArg (fun w => w ∈ c.core.p) he).mpr huP)
    · rcases List.mem_append.mp hm with hzq | hzv
      · exact c.z_notMem_union (Or.inl ((s.mem_qX_iff z).mp hzq))
      · exact c.core.z_notMem
          ((congrArg (fun w => w ∈ c.core.p) (List.mem_singleton.mp hzv)).mpr hvP)
  apply isAntiholeList_of_antipath_add_vertex hR
  · simp only [pathLength, List.length_cons, List.length_append]; omega
  · exact (SimpleGraph.compl_adj G z u).mpr
      ⟨fun he => c.core.z_notMem ((congrArg (fun w => w ∈ c.core.p) he).mpr huP),
        c.core.vertexAnticomplete_z u huP⟩
  · exact (SimpleGraph.compl_adj G z v).mpr
      ⟨fun he => c.core.z_notMem ((congrArg (fun w => w ∈ c.core.p) he).mpr hvP),
        c.core.vertexAnticomplete_z v hvP⟩
  · exact hzR
  · intro x hx ha
    have hxq : x ∈ s.qX := by simpa [interior] using hx
    exact ((SimpleGraph.compl_adj G z x).mp ha).2
      (c.vertexComplete_z x (Or.inl ((s.mem_qX_iff x).mp hxq)))

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, suppose the first missed vertex is
the first vertex of `Y` and `p₂` is `W`-complete. Then no two adjacent vertices of `P` other than
`p₁` are such that one is `W`-complete and the other is complete to `X \ {x_s}`. -/
theorem adjacent_complete_contradiction [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (ht0 : s.t₀ = 0) (h1 : 1 < c.core.p.length)
    (hp₂W : VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s))
    (u v : V) (huP : u ∈ c.core.p) (hvP : v ∈ c.core.p)
    (hune : u ≠ c.core.p₁) (hvne : v ≠ c.core.p₁)
    (huv : G.Adj u v) (huW : VertexComplete G u (FirstMissBlocks.missSet s))
    (hvV : VertexComplete G v
      (c.X \ {s.qX[s.qX.length - 1]'(by have := s.one_lt_length_qX; omega)})) : False := by
  classical
  have hs := s.one_lt_length_qX
  have hD₁ := antihole_of_adjacent_completions s hfirst ht0 huP hvP hune hvne huv huW hvV
  have hp₂P := List.getElem_mem h1
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  have hp₂x : ¬ G.Adj (c.core.p[1]'h1) s.x₁ := fun ha => by
    have he := (hfirst _ hp₂P).mp (FirstMissBlocks.vertexComplete_X_of_missSet s hp₂W ha.symm)
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hp0.symm); omega
  have hp₂out : c.core.p[1]'h1 ∉ FirstMissBlocks.antiPrefix s := fun hm =>
    (FirstMissBlocks.antiPrefix_subset s _ hm).elim (c.core.notMem_X _ hp₂P)
      (c.core.notMem_Y _ hp₂P)
  have hD₂ : IsAntiholeList G ((c.core.p[1]'h1) :: FirstMissBlocks.antiPrefix s) := by
    apply isAntiholeList_of_antipath_add_vertex (FirstMissBlocks.isAntipathFrom_antiPrefix s)
    · simp only [pathLength, FirstMissBlocks.antiPrefix, List.length_append, List.length_take]
      have := s.t₀_lt_length; omega
    · exact (SimpleGraph.compl_adj G _ _).mpr
        ⟨fun he => c.core.notMem_X _ hp₂P (he ▸ FirstMissBlocks.x₁_mem s), hp₂x⟩
    · exact (SimpleGraph.compl_adj G _ _).mpr
        ⟨fun he => c.core.notMem_Y _ hp₂P
          (he ▸ (s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length)),
          second_not_adj_missed hG s hfirst h1⟩
    · exact hp₂out
    · intro x hx ha
      exact ((SimpleGraph.compl_adj G _ _).mp ha).2
        (hp₂W x (FirstMissBlocks.interior_antiPrefix_subset_missSet s x hx))
  have he₁ := hG.isBerge.even_of_isHoleList_compl hD₁
  have he₂ := hG.isBerge.even_of_isHoleList_compl hD₂
  rw [Nat.even_iff] at he₁ he₂
  simp only [holeLength, List.length_cons, List.length_append, List.length_nil] at he₁
  simp only [holeLength, FirstMissBlocks.antiPrefix, List.length_cons, List.length_append,
    List.length_take, ht0] at he₂
  have := s.one_lt_length_qY
  omega

end PaperLib.PerfectGraph
