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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.EndPatterns
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Striation.LongAntirung
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Strips
import Mathlib.Tactic.TypeStar

/-!
# A vertex that misses a rung misses a vertex of every antirung

Let `P` be a rung and `Q` an antirung of a striation of a Berge graph, and let `f` be a vertex with
no neighbour on `P`. This file shows that `f` is not adjacent to every vertex of `Q`. Suppose it is.
If `Q` has length one, then its two vertices see the two ends of `P` and are not adjacent, so `f`,
`Q` and `P` form an odd hole. Otherwise every rung has length one, and the same argument applies in
the complement.

## Main results

* `false_of_short_antirung`: the case of an antirung of length one
* `exists_not_adj_of_not_adj_rung`: the general case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V ι κ : Type*} {G : SimpleGraph V} {S : ι → StripTriple V}
  {T : κ → StripTriple V} {i : ι} {j : κ} {P Q : List V} {f : V}

/-- Let `G` be Berge with a striation, let `P` be a rung, and let `Q` be an antirung of length one.
No vertex is adjacent to both vertices of `Q` and to no vertex of `P`. -/
theorem false_of_short_antirung (hG : IsBerge G) (hL : IsStriation G S T)
    (hP : IsSRung G (S i) P) (hQ : IsSRung Gᶜ (T j) Q) (hone : pathLength Q = 1)
    (hfP : ∀ v ∈ P, ¬ G.Adj f v) (hfQ : ∀ v ∈ Q, G.Adj f v) : False := by
  obtain ⟨a, b, hab, -⟩ := hP.exists_ends
  obtain ⟨x, y, hxy, -⟩ := hQ.exists_ends
  obtain ⟨z, hzQ, z', hz'Q, hz, hz'⟩ := exists_rung_end_private_neighbours_on_antirung
    (hL.parallel_or_coParallel i j) hP hab hQ
  have hPQ : ∀ v ∈ Q, v ∉ P := fun v hvQ hvP =>
    Set.disjoint_left.mp (hL.disjoint_strip_antistrip i j) (hP.mem_vertices hvP)
      (hQ.mem_vertices hvQ)
  have hnadj : ¬ G.Adj z z' := by
    have hzz' : z ≠ z' := by
      rintro rfl
      obtain ⟨haP, -⟩ := hab.ends_mem
      exact (hL.isStrip i).ends_ne_of_isSRung hP hab ((hz' a haP).mp ((hz a haP).mpr rfl))
    have hxy' : ¬ G.Adj x y := (hxy.adj_ends_iff.mpr hone).2
    rw [hxy.eq_pair_of_length_one hone, List.mem_pair] at hzQ hz'Q
    rcases hzQ with rfl | rfl <;> rcases hz'Q with rfl | rfl
    · exact absurd rfl hzz'
    · exact hxy'
    · exact fun h => hxy' h.symm
    · exact absurd rfl hzz'
  obtain ⟨v, hv, hfv⟩ := exists_adj_of_odd_pathLength_of_two_attachments hG hab
    (hL.odd_of_isSRung i hP) hnadj hz hz' (hfQ z hzQ) (hfQ z' hz'Q)
  exact hfP v hv hfv

/-- Let `G` be Berge with a striation, let `P` be a rung, and let `Q` be an antirung. A vertex off
`P` with no neighbour on `P` is not adjacent to some vertex of `Q`. -/
theorem exists_not_adj_of_not_adj_rung [Finite V] (hG : IsBerge G) (hL : IsStriation G S T)
    (hP : IsSRung G (S i) P) (hQ : IsSRung Gᶜ (T j) Q) (hf : f ∉ P)
    (hfP : ∀ v ∈ P, ¬ G.Adj f v) : ∃ v ∈ Q, ¬ G.Adj f v := by
  by_contra h
  push Not at h
  by_cases hone : pathLength Q = 1
  · exact false_of_short_antirung hG hL hP hQ hone hfP h
  · have hP' : IsSRung Gᶜᶜ (S i) P := by rwa [compl_compl]
    exact false_of_short_antirung hG.compl hL.compl hQ hP'
      (all_rungs_one_of_long_antirung hG hL hQ hone hP) (fun v hv hadj => hadj.2 (h v hv))
      fun v hv => ⟨fun hfv => hf (by rw [hfv]; exact hv), hfP v hv⟩

end PaperLib.PerfectGraph
