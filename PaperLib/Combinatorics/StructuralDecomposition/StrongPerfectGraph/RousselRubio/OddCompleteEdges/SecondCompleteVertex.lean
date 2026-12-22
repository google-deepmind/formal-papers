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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.ComplementAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.SecondVertexMisses
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.LastCompleteIndex
import Mathlib.Tactic.TypeStar

/-!
# The last complete vertex is the second

If `p₁` is the only neighbour of `x₁` on the path, the last `W`-complete vertex is `p₂`. Then `p₂`
with the antipath prefix forms an antihole.

## Main results

* `four_le_length_path`: the path has at least four vertices
* `last_complete_is_second`: the last complete vertex is `p₂`
* `second_prefix_antihole`: the antihole

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
variable {G : SimpleGraph V} {z : V} {c : EvenEdgeCounterexample G z}

/-- The path of a counterexample has at least four vertices. -/
theorem four_le_length_path (c : EvenEdgeCounterexample G z) : 4 ≤ c.core.p.length := by
  have ho := c.core.odd_pathLength
  have hl := c.core.one_lt_pathLength
  rw [Nat.odd_iff, pathLength] at ho
  rw [pathLength] at hl
  omega

/-- Let `G` be in `F₇`, and let `c` be an optimal counterexample to the odd edge count theorem, with
path `P = p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, if `p₁` is the only neighbour of
`x₁` on `P`, then `p₂` is `W`-complete and no later vertex of `P` is. -/
theorem last_complete_is_second [Finite V] (hG : InF7 G) (s : FirstMissBlocks c) (hopt :
    IsOptimalCounterexample c)
    (hxonly : ∀ v ∈ c.core.p, G.Adj s.x₁ v → v = c.core.p₁) :
    ∃ h1 : 1 < c.core.p.length,
      VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s) ∧
      ∀ k (hk : k < c.core.p.length),
        VertexComplete G (c.core.p[k]'hk) (FirstMissBlocks.missSet s) → k ≤ 1 := by
  classical
  have hlen := four_le_length_path c
  have hp0 : c.core.p[0]'(by omega) = c.core.p₁ :=
    getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  obtain ⟨j, hj, hjC, hjmax⟩ := exists_max_complete_index
    G (FirstMissBlocks.missSet s) c.core.p (by omega) (by
        rw [hp0]; exact FirstMissBlocks.vertexComplete_p₁_missSet s)
  have hjpos : 0 < j := by
    by_contra hn
    have hj0 : j = 0 := by omega
    have ho := FirstMissBlocks.odd_listCompleteEdges_missSet s hopt
    have hpos : 0 < (listCompleteEdges G (FirstMissBlocks.missSet s) c.core.p).ncard := by
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨e, u, hu, v, hv, he, hE⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have hi0 : i = 0 := by have := hjmax i hi hE.2.1; omega
    have hk0 : k = 0 := by have := hjmax k hk hE.2.2; omega
    subst i
    subst k
    exact G.irrefl hE.1
  let S := FirstMissBlocks.antiPrefix s ++ [c.core.p₁]
  have hS := FirstMissBlocks.isAntipathFrom_antiPrefix_append s
  have hSl : 4 ≤ S.length := by
    dsimp [S, FirstMissBlocks.antiPrefix]
    simp only [List.length_append, List.length_singleton, List.length_take]
    have := s.one_lt_length_qX
    have := s.t₀_lt_length
    omega
  have hSP : ∀ v ∈ S, v ∈ c.core.p → v = c.core.p₁ := by
    intro v hv hvP
    rcases List.mem_append.mp hv with hv | hv
    · rcases FirstMissBlocks.antiPrefix_subset s v hv with hx | hy
      · exact (c.core.notMem_X v hvP hx).elim
      · exact (c.core.notMem_Y v hvP hy).elim
    · simpa using hv
  have hzS : z ∉ S := by
    intro hz
    rcases List.mem_append.mp hz with hz | hz
    · exact c.z_notMem_union (FirstMissBlocks.antiPrefix_subset s z hz)
    · apply c.core.z_notMem
      have he : z = c.core.p₁ := by simpa using hz
      exact (congrArg (fun v => v ∈ c.core.p) he).mpr
        (List.mem_of_mem_head? c.core.isPathFrom.head?_eq)
  have hzcomp : ∀ v ∈ S, v ≠ c.core.p₁ → G.Adj z v := by
    intro v hv hne
    rcases List.mem_append.mp hv with hv | hv
    · exact c.vertexComplete_z v (FirstMissBlocks.antiPrefix_subset s v hv)
    · exact (hne (by simpa using hv)).elim
  have hint : ∀ v ∈ interior S,
      G.Adj v (c.core.p[j]'hj) ∨ G.Adj v c.core.pₙ := by
    intro v hv
    have hparts := (mem_interior_iff_of_pathFrom hS).mp hv
    have hvR : v ∈ FirstMissBlocks.antiPrefix s := by
      rcases List.mem_append.mp hparts.1 with hv | hv
      · exact hv
      · exact (hparts.2.2 (by simpa using hv)).elim
    rcases FirstMissBlocks.antiPrefix_subset s v hvR with hx | hy
    · exact Or.inl (hjC v (Or.inl ⟨hx, hparts.2.1⟩)).symm
    · exact Or.inr (((c.core.vertexComplete_Y_iff c.core.pₙ
        (List.mem_of_mem_getLast? c.core.isPathFrom.getLast?_eq)).mpr rfl) v hy).symm
  have hj1 := complete_index_eq_one G hG.1.1 c.core.p
    c.core.p₁ c.core.pₙ s.x₁ z c.core.isPathFrom hlen (FirstMissBlocks.x₁_notMem_path s)
    c.core.z_notMem hxonly c.core.vertexAnticomplete_z S hS hSl hSP hzS hzcomp j hj hjpos hint
  subst j
  exact ⟨hj, hjC, hjmax⟩

/-- The interior of the antipath prefix lies in `W`. -/
theorem FirstMissBlocks.interior_antiPrefix_subset_missSet (s : FirstMissBlocks c) :
    ∀ v ∈ interior (FirstMissBlocks.antiPrefix s), v ∈ FirstMissBlocks.missSet s := by
  classical
  intro v hv
  have hparts := (mem_interior_iff_of_pathFrom (FirstMissBlocks.isAntipathFrom_antiPrefix s)).mp hv
  rcases List.mem_append.mp hparts.1 with hx | hy
  · exact Or.inl ⟨(s.mem_qX_iff v).mp hx, hparts.2.1⟩
  · right
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hit : i < s.t₀ + 1 := lt_of_lt_of_le hi (List.length_take_le _ _)
    have hine : i ≠ s.t₀ := by
      intro he
      apply hparts.2.2
      simp only [List.getElem_take]
      subst i
      rfl
    have hi' : i < (s.qY.take s.t₀).length := by
      simp only [List.length_take]
      have := s.t₀_lt_length
      omega
    simpa using (List.getElem_mem hi' : (s.qY.take s.t₀)[i]'hi' ∈ s.qY.take s.t₀)

/-- Let `G` be in `F₇`, and let `c` be a counterexample to the odd edge count theorem, with path `P
= p₁-⋯-pₙ`, anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only
`X`-complete vertex of `P`. In the setting of `FirstMissBlocks`, if `p₁` is the only neighbour of
`x₁` on `P` and `p₂` is `W`-complete, then `p₂` followed by the antipath prefix is an antihole. -/
theorem second_prefix_antihole [Finite V] (hG : InF7 G) (s : FirstMissBlocks c)
    (hfirst : ∀ v ∈ c.core.p, (VertexComplete G v c.X ↔ v = c.core.p₁))
    (hxonly : ∀ v ∈ c.core.p, G.Adj s.x₁ v → v = c.core.p₁)
    (h1 : 1 < c.core.p.length)
    (hp₂W : VertexComplete G (c.core.p[1]'h1) (FirstMissBlocks.missSet s)) :
    IsAntiholeList G ((c.core.p[1]'h1) :: FirstMissBlocks.antiPrefix s) := by
  classical
  have hp₂mem : c.core.p[1]'h1 ∈ c.core.p := List.getElem_mem h1
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq (by omega)
  have hx : ¬ G.Adj (c.core.p[1]'h1) s.x₁ := by
    intro ha
    have he := hxonly _ hp₂mem ha.symm
    have := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans hp0.symm)
    omega
  have hout : c.core.p[1]'h1 ∉ FirstMissBlocks.antiPrefix s := by
    intro hm
    rcases FirstMissBlocks.antiPrefix_subset s _ hm with hX | hY
    · exact c.core.notMem_X _ hp₂mem hX
    · exact c.core.notMem_Y _ hp₂mem hY
  apply isAntiholeList_of_antipath_add_vertex (FirstMissBlocks.isAntipathFrom_antiPrefix s)
  · simp only [pathLength, FirstMissBlocks.antiPrefix, List.length_append, List.length_take]
    have := s.one_lt_length_qX
    have := s.t₀_lt_length
    omega
  · exact (SimpleGraph.compl_adj G _ _).mpr
      ⟨fun he => c.core.notMem_X _ hp₂mem (he ▸ FirstMissBlocks.x₁_mem s), hx⟩
  · exact (SimpleGraph.compl_adj G _ _).mpr
      ⟨fun he => c.core.notMem_Y _ hp₂mem (he ▸
        ((s.mem_qY_iff _).mp (List.getElem_mem s.t₀_lt_length))),
       second_not_adj_missed hG s hfirst h1⟩
  · exact hout
  · intro v hv hanti
    exact ((SimpleGraph.compl_adj G _ _).mp hanti).2 (hp₂W v
        (FirstMissBlocks.interior_antiPrefix_subset_missSet s v hv))

end PaperLib.PerfectGraph
