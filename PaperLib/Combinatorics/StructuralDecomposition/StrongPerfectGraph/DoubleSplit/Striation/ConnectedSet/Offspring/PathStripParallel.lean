/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.ConnectedSet.Offspring.AntirungEnds
import Mathlib.Tactic.TypeStar

/-!
# The path strip against the offspring

Let `R` be an odd path from `r` to `s` off a striation of a Berge graph, with no neighbours on the
strips, whose ends share the antistrips. This file shows that the path strip of `R` is parallel to
the offspring of each antistrip for the neighbours of `r`, and co-parallel to the offspring for the
neighbours of `s`. The second fact is the first one for the reverse of `R`.

## Main results

* `IsPathOffStrips.parallel_offspring`: parallel to one offspring
* `IsPathOffStrips.coParallel_offspring`: co-parallel to the other
* `IsPathOffStrips.parallel_or_coParallel_pathOffspring`: both cases together

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V}
  {T : κ → StripTriple V} {R : List V} {r s : V}

/-- Let `G` be Berge with a striation, and let `R` be a path from `r` to `s` off the strips that
shares the antistrips. Then the path strip of `R` is parallel to the offspring of every antistrip
for the neighbours of `r`. -/
theorem IsPathOffStrips.parallel_offspring (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) (j : κ) :
    ParallelStripAntistrip G (pathStrip R r s) (offspring G (T j) {z : V | G.Adj r z}) := by
  have hr : ∀ v ∈ offspringVertices G (T j) {z : V | G.Adj r z}, v ∈ (T j).left → G.Adj r v :=
    fun v hv hvX => mem_of_mem_offspringVertices_left hv hvX
  have hs : ∀ v ∈ offspringVertices G (T j) {z : V | G.Adj r z}, v ∈ (T j).right → G.Adj s v := by
    rintro v ⟨Q, x, y, hQ, hxy, hvQ, hrx⟩ hvY
    rw [(hQ.eq_ends hxy).2 v hvQ hvY]
    rcases hR.adj_ends_of_antirung hG hL hQ hxy with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact (hR.not_adj_both j x (Or.inl (hQ.ends_mem hxy).1) ⟨hrx, h⟩).elim
  have hint : ∀ v ∈ offspringVertices G (T j) {z : V | G.Adj r z},
      ∀ w ∈ interior R, ¬ G.Adj v w := fun v hv w hw hadj =>
    hR.not_adj_interior w hw j v (offspringVertices_subset _ _ hv) hadj.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro v rfl w (hw | hw)
    · exact hr w hw.1 hw.2
    · exact (hR.adj_middle j w hw.2).1
  · rintro v rfl w (hw | hw)
    · exact hs w hw.1 hw.2
    · exact (hR.adj_middle j w hw.2).2
  · rintro x hx w (rfl | hw) hadj
    · exact hR.not_adj_both j x (Or.inl hx.2) ⟨hr x hx.1 hx.2, hadj.symm⟩
    · exact hint x hx.1 w hw hadj
  · rintro y hy w (rfl | hw) hadj
    · exact hR.not_adj_both j y (Or.inr hy.2) ⟨hadj.symm, hs y hy.1 hy.2⟩
    · exact hint y hy.1 w hw hadj

/-- Let `G` be Berge with a striation, and let `R` be a path from `r` to `s` off the strips that
shares the antistrips. Then the path strip of `R` is co-parallel to the offspring of every antistrip
for the neighbours of `s`. -/
theorem IsPathOffStrips.coParallel_offspring (hG : IsBerge G) (hL : IsStriation G S T)
    (hR : IsPathOffStrips G S T R r s) (j : κ) :
    CoParallel G (pathStrip R r s) (offspring G (T j) {z : V | G.Adj s z}) := by
  have h := hR.reverse.parallel_offspring hG hL j
  rwa [pathStrip_reverse, parallel_reverse_left] at h

/-- Let `G` be Berge with a striation, and let `R` be a path from `r` to `s` off the strips that
shares the antistrips. Then the path strip of `R` is parallel or co-parallel to the offspring of
every antistrip for either end of `R`. -/
theorem IsPathOffStrips.parallel_or_coParallel_pathOffspring (hG : IsBerge G)
    (hL : IsStriation G S T) (hR : IsPathOffStrips G S T R r s) (p : κ × Bool) :
    ParallelStripAntistrip G (pathStrip R r s) (pathOffspring G T r s p) ∨
      CoParallel G (pathStrip R r s) (pathOffspring G T r s p) := by
  obtain ⟨j, _ | _⟩ := p
  · exact Or.inr (hR.coParallel_offspring hG hL j)
  · exact Or.inl (hR.parallel_offspring hG hL j)

end PaperLib.PerfectGraph
