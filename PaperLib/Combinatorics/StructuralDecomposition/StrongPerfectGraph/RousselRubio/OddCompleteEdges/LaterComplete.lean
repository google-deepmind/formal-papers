/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.CounterexampleStructure
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddCompleteEdges.BlockFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.Pseudowheel.OddEdgeCount.CompleteEdgesPrefix
import Mathlib.Tactic.TypeStar

/-!
# A complete vertex after the last neighbour

Let `p_h` be the last neighbour of `x₁` on the path. Then `p_h` is not complete to `X \ {x₁}`. An
odd count of `W`-complete edges on the final piece of the path gives a `W`-complete vertex after
`p_{h+1}`.

## Main results

* `not_vertexComplete_last_neighbour`: `p_h` is not complete
* `exists_later_complete_vertex`: a later complete vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- In an optimal counterexample, the first-miss set `W` has an odd number of complete edges on `P`.
-/
private theorem odd_W_edges [Finite V] {G : SimpleGraph V} {z : V} (c : EvenEdgeCounterexample G z)
    (hopt : IsOptimalCounterexample c) (b : AntipathBlocks G c.X c.Y)
    (t : FirstMissContext c.core.p₁ b) :
    Odd (completePathEdges G (firstMissSet b t) c.core.p).ncard := by
  classical
  have hWsub : firstMissSet b t ⊆ c.X ∪ c.Y := by
    rintro v (hv | hv)
    · exact Or.inl hv.1
    · exact Or.inr ((b.mem_qY_iff v).mp (List.take_subset _ _ hv))
  have hpW : VertexComplete G c.core.p₁ (firstMissSet b t) := by
    rintro v (hv | hv)
    · exact c.core.vertexComplete_p₁ v hv.1
    · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hv
      have hit : i < t.t₀ := by have := hi; simp only [List.length_take] at this; omega
      have hiv : b.qY[i]'(lt_trans hit t.t₀_lt_length) = v := by
        simpa only [List.getElem_take] using he
      exact hiv ▸ t.adj_getElem_of_lt i hit
  have hxX : b.x₁ ∈ c.X := (b.mem_qX_iff _).mp (List.mem_of_mem_head? b.head?_qX_eq)
  have hxY : b.x₁ ∉ c.Y := fun hy => Set.disjoint_left.mp (AntipathBlocks.disjoint b) hxX hy
  have hxW : b.x₁ ∉ firstMissSet b t := by
    rintro (hx | hx)
    · exact hx.2 rfl
    · exact hxY ((b.mem_qY_iff _).mp (List.take_subset _ _ hx))
  obtain ⟨hWa, hWYa⟩ := anticonnectedSet_firstMissSet b t
  by_contra hnot
  let d : EvenEdgeCounterexample G z :=
    { X := firstMissSet b t
      Y := c.Y
      core :=
        { p := c.core.p
          p₁ := c.core.p₁
          pₙ := c.core.pₙ
          isPathFrom := c.core.isPathFrom
          odd_pathLength := c.core.odd_pathLength
          one_lt_pathLength := c.core.one_lt_pathLength
          notMem_X := by
            intro v hv hW
            rcases hWsub hW with hx | hy
            · exact c.core.notMem_X v hv hx
            · exact c.core.notMem_Y v hv hy
          notMem_Y := c.core.notMem_Y
          vertexComplete_p₁ := hpW
          vertexComplete_Y_iff := c.core.vertexComplete_Y_iff
          z_notMem := c.core.z_notMem
          vertexAnticomplete_z := c.core.vertexAnticomplete_z
          even_ncard := Nat.not_odd_iff_even.mp hnot }
      anticonnectedSet_X := hWa
      anticonnectedSet_Y := c.anticonnectedSet_Y
      anticonnectedSet_union := hWYa
      z_notMem_union := by
        rintro (hW | hy)
        · exact c.z_notMem_union (hWsub hW)
        · exact c.z_notMem_union (Or.inr hy)
      vertexComplete_z := by
        rintro v (hW | hy)
        · exact c.vertexComplete_z v (hWsub hW)
        · exact c.vertexComplete_z v (Or.inr hy) }
  apply hopt.2.1 d rfl
  apply Set.ncard_lt_ncard _ (Set.toFinite _)
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro v (hW | hy)
    · exact hWsub hW
    · exact Or.inr hy
  · intro he
    have hx : b.x₁ ∈ d.X ∪ d.Y := he.symm ▸ (Or.inl hxX : b.x₁ ∈ c.X ∪ c.Y)
    exact hx.elim hxW hxY

/-- Let `c` be a counterexample to the odd edge count theorem, with path `P = p₁-⋯-pₙ`,
anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only `X`-complete vertex
of `P`. If `p_h` is the last neighbour of `x₁` on `P` and `h > 0`, then `p_h` is not complete to `X
\ {x₁}`. -/
theorem not_vertexComplete_last_neighbour {G : SimpleGraph V} {z : V} (c :
    EvenEdgeCounterexample G z)
    (hfirst : ∀ w ∈ c.core.p, VertexComplete G w c.X ↔ w = c.core.p₁)
    (b : AntipathBlocks G c.X c.Y) (last : LastNeighborContext c b)
    (h5 : 0 < last.h) :
    ¬ VertexComplete G (c.core.p[last.h]'last.h_lt_length) (c.X \ {b.x₁}) := by
  classical
  intro hc
  have hcomp : VertexComplete G (c.core.p[last.h]'last.h_lt_length) c.X := by
    intro x hx
    by_cases he : x = b.x₁
    · exact he ▸ last.adj_getElem_h.symm
    · exact hc x ⟨hx, he⟩
  have he := (hfirst _ (List.getElem_mem _) ).mp hcomp
  have h0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq
    (path_length_pos c.core.isPathFrom.isPathList)
  have hi := c.core.isPathFrom.nodup.getElem_inj_iff.mp (he.trans h0.symm)
  omega

/-- Let `c` be a counterexample to the odd edge count theorem, with path `P = p₁-⋯-pₙ`,
anticonnected sets `X`, `Y` and outside vertex `z`, such that `p₁` is the only `X`-complete vertex
of `P`. Let `c` be optimal, and suppose every interval between neighbours of `x₁` has an even number
of `W`-complete edges. If `p_h` is the last neighbour of `x₁` on `P` and `h > 0`, then some `p_j`
with `j > h + 1` is complete to `W`. -/
theorem exists_later_complete_vertex [Finite V] {G : SimpleGraph V} {z : V} (c :
    EvenEdgeCounterexample G z)
    (hopt : IsOptimalCounterexample c)
    (hfirst : ∀ w ∈ c.core.p, VertexComplete G w c.X ↔ w = c.core.p₁)
    (b : AntipathBlocks G c.X c.Y) (t : FirstMissContext c.core.p₁ b)
    (h4 : EvenCompleteEdgesOnIntervals c b t) (last : LastNeighborContext c b)
    (h5 : 0 < last.h) :
    ∃ j, ∃ hj : j < c.core.p.length,
      last.h + 1 < j ∧ VertexComplete G (c.core.p[j]'hj) (firstMissSet b t) := by
  classical
  have hodd := odd_W_edges c hopt b t
  have hnot := not_vertexComplete_last_neighbour c hfirst b last h5
  have hnotW : ¬ VertexComplete G (c.core.p[last.h]'last.h_lt_length) (firstMissSet b t) :=
    fun h => hnot (fun v hv => h v (Or.inl hv))
  have hxX : b.x₁ ∈ c.X := (b.mem_qX_iff _).mp (List.mem_of_mem_head? b.head?_qX_eq)
  have hp0 := getElem_zero_of_head? c.core.isPathFrom.head?_eq
    (path_length_pos c.core.isPathFrom.isPathList)
  have heven : Even (completePathEdges G (firstMissSet b t)
      (c.core.p.take (last.h + 1))).ncard := by
    have hh := h4 0 last.h h5 last.h_lt_length
      (by simpa only [hp0] using (c.core.vertexComplete_p₁ b.x₁ hxX).symm) last.adj_getElem_h
    simpa only [List.drop_zero, Nat.sub_zero] using hh
  by_contra hn
  have hbound (i : ℕ) (hi : i < c.core.p.length)
      (hc : VertexComplete G (c.core.p[i]'hi) (firstMissSet b t)) : i ≤ last.h + 1 := by
    by_contra hle
    exact hn ⟨i, hi, by omega, hc⟩
  have heq : completePathEdges G (firstMissSet b t) c.core.p =
      completePathEdges G (firstMissSet b t) (c.core.p.take (last.h + 1)) := by
    ext e
    constructor
    · rintro ⟨u, hu, v, hv, rfl, hE⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      have hbi := hbound i hi hE.2.1
      have hbj := hbound j hj hE.2.2
      have hni : i ≠ last.h := by intro he; subst i; exact hnotW hE.2.1
      have hnj : j ≠ last.h := by intro he; subst j; exact hnotW hE.2.2
      have hadj := (c.core.isPathFrom.isPathList.adj_iff hi hj).mp hE.1
      have hil : i ≤ last.h := by omega
      have hjl : j ≤ last.h := by omega
      exact ⟨_, getElem_mem_take _ hi hil,
        _, getElem_mem_take _ hj hjl, rfl, hE⟩
    · rintro ⟨u, hu, v, hv, rfl, hE⟩
      exact ⟨u, List.take_subset _ _ hu, v, List.take_subset _ _ hv, rfl, hE⟩
  rw [heq] at hodd
  exact (Nat.not_odd_iff_even.mpr heven) hodd

end PaperLib.PerfectGraph
