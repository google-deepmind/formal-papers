/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathCompleteEdges
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.CompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.CompleteInteriorVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.NonstableSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.StableSet
import Mathlib.Tactic.TypeStar

/-!
# The parity form of the Roussel–Rubio lemma

Let `G` be Berge, let `T` be an anticonnected set, and let `P` be a path whose two ends are
`T`-complete. The parity form of the Roussel–Rubio lemma says that the number of `T`-complete edges
of `P` has the same parity as the length of `P`, unless `P` is odd, has length at least five and `T`
contains a leap for `P`, or `P` has length three and its two interior vertices are joined by an odd
antipath with interior in `T`. A leap is a pair of nonadjacent vertices `a, b` of `T` such that `a`
sees exactly the first two and the last vertex of `P`, and `b` sees exactly the first and the last
two.

The proof is by induction on the number of vertices of `P` and `T` together. If some interior vertex
of `P` is `T`-complete, it splits `P` into two shorter paths. Otherwise a path of length at least
two has no `T`-complete edge, so the claim holds if `P` is even. For odd `P` there are two cases,
for a stable set `T` and for a set `T` that is not stable.

## Main results

* `completeEdge_parity_or_leap_or_antipath`: the parity form

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge, let `T` be anticonnected, and let `P` be a path with `T`-complete ends. Then
the number of `T`-complete edges of `P` has the same parity as the length of `P`, or `P` is odd, has
length at least five and `T` contains a leap for `P`, or `P` has length three and its two interior
vertices are joined by an odd antipath with interior in `T`. -/
theorem completeEdge_parity_or_leap_or_antipath [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {T : Set V} (hT : AnticonnectedSet G T) {P : List V} {r s : V} (hP : IsPathFrom G P r s)
    (hr : VertexComplete G r T) (hs : VertexComplete G s T) :
    (edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2 ∨
      Odd (pathLength P) ∧ HasLongLeap G T P ∨ HasShortAntipath G T P := by
  induction hm : P.length + T.ncard using Nat.strong_induction_on generalizing T P r s with
  | _ m ih =>
    subst hm
    have hP' : IsPathWithCompleteEnds G T P r s := ⟨hP, hr, hs⟩
    by_cases hz : ∃ z ∈ interior P, VertexComplete G z T
    · obtain ⟨z, hz, hzT⟩ := hz
      exact Or.inl (completeEdge_parity_of_complete_interior hG hP' hz hzT
        fun Q a b hlt hQ => ih _ (by omega) hT hQ.toIsPathFrom hQ.complete_first hQ.complete_last
          rfl)
    have hint : ∀ z ∈ interior P, ¬ VertexComplete G z T := fun z hz' h => hz ⟨z, hz', h⟩
    have hlen := hP.isPathList.length_eq_pathLength_add_one
    by_cases h1 : pathLength P = 1
    · -- the only edge of `P` is `T`-complete
      obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp (by omega : P.length = 2)
      obtain rfl : a = r := by simpa using hP.head?_eq
      obtain rfl : b = s := by simpa using hP.getLast?_eq
      have heq : edgeCompleteIndices G T [a, b] = {0} := Set.eq_singleton_iff_unique_mem.mpr
        ⟨(hP.isPathList.mem_edgeCompleteIndices_iff (by simp)).mpr ⟨hr, hs⟩, fun i hi => by
          have := edgeCompleteIndices_lt hi
          omega⟩
      rw [heq, Set.ncard_singleton, h1]
      exact Or.inl rfl
    have hempty : edgeCompleteIndices G T P = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun i hi => ?_
      have := edgeCompleteIndices_lt hi
      exact hP.no_completeEdge_of_interior (hP.not_adj_of_two_le_pathLength (by omega)) hint
        ⟨_, List.getElem_mem _, _, List.getElem_mem _, hi.2⟩
    rcases Nat.even_or_odd (pathLength P) with heven | hodd
    · rw [hempty, Set.ncard_empty, Nat.even_iff.mp heven]
      exact Or.inl rfl
    by_cases hleap : ∃ a ∈ T, ∃ b ∈ T, IsLeapForPath G P a b
    · obtain ⟨a, ha, b, hb, h⟩ := hleap
      exact Or.inr ((h.hasLongLeap_or_hasShortAntipath ha hb hodd).imp_left fun h => ⟨hodd, h⟩)
    by_cases hstable : T.Pairwise fun x y => ¬ G.Adj x y
    · refine Or.inl (ncard_edgeCompleteIndices_mod_two_of_stable hG (Set.toFinite T) ?_ hstable
        hP' fun a ha b hb h => hleap ⟨a, ha, b, hb, h⟩)
      -- every vertex is complete to the empty set
      by_contra hne
      obtain ⟨k, hk⟩ := hodd
      exact hint _ (getElem_mem_interior (k := 1) le_rfl (by omega))
        fun x hx => (hne ⟨x, hx⟩).elim
    · by_cases hshort : HasShortAntipath G T P
      · exact Or.inr (Or.inr hshort)
      refine Or.inr (Or.inr (hasShortAntipath_of_not_stable hG hT hstable hP' hodd
        (by obtain ⟨k, hk⟩ := hodd; omega) hint fun S hS hSanti => ?_))
      have hlt := Set.ncard_lt_ncard hS (Set.toFinite T)
      rcases ih _ (by omega) hSanti hP (hr.mono hS.1) (hs.mono hS.1) rfl with
        h | ⟨-, -, a, ha, b, hb, h⟩ | h
      · exact h
      · exact (hleap ⟨a, hS.1 ha, b, hS.1 hb, h⟩).elim
      · exact (hshort (h.mono hS.1)).elim

end PaperLib.PerfectGraph
