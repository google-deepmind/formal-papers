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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.ParityInduction.CompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.SmallPaths
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.LeapPath
import Mathlib.Tactic.TypeStar

/-!
# Paths with a `T`-complete interior vertex

Let `G` be Berge, and let `P` be a path whose two ends are `T`-complete. The parity form of the
Roussel–Rubio lemma says that the number of `T`-complete edges of `P` has the same parity as the
length of `P`, except when `P` is odd and has a leap or an odd antipath through `T`. This file
handles the case where some interior vertex `z` of `P` is `T`-complete and the parity form holds for
all shorter paths. Then `z` splits `P` into two shorter paths with `T`-complete ends. The exceptions
do not occur for the two pieces, because the end of `P` outside a piece is `T`-complete and would
close an odd hole or an odd antihole. So the two parities add up.

## Main results

* `completeEdge_parity_of_complete_interior`: the case of a `T`-complete interior vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} {G : SimpleGraph V} {T : Set V} {p : List V} {w : V}

/-- If some `T`-complete vertex `w` has no neighbour in the interior of an odd path `p`, then `T`
contains no leap for `p`, since `w` would close the path between the two vertices of the leap to an
odd hole. -/
private theorem not_hasLongLeap_of_anticomplete_interior (hG : IsBerge G)
    (hw : VertexComplete G w T) (hwp : ∀ y ∈ interior p, ¬ G.Adj w y)
    (hodd : Odd (pathLength p)) : ¬ HasLongLeap G T p := by
  rintro ⟨-, a, ha, b, hb, hleap⟩
  have heven := even_pathLength_of_common_neighbour hG hleap.isPathFrom hleap.not_adj
    (hw a ha) (hw b hb) fun y hy => hwp y (by rwa [interior_cons_append_singleton] at hy)
  rw [hleap.pathLength_eq] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- If some `T`-complete vertex `w` has no neighbour in the interior of a path `p`, then `p` has no
odd antipath through `T` between its interior vertices, since `w` would close it to an odd
antihole. -/
private theorem not_hasShortAntipath_of_anticomplete_interior (hG : IsBerge G)
    (hp : IsPathList G p) (hw : VertexComplete G w T) (hwp : ∀ y ∈ interior p, ¬ G.Adj w y) :
    ¬ HasShortAntipath G T p := by
  rintro ⟨-, c, d, hcd, q, hq, hqodd, hqT⟩
  have hadj := hp.adj_of_interior_eq_pair hcd
  have hc : ¬ G.Adj w c := hwp c (by simp [hcd])
  have hd : ¬ G.Adj w d := hwp d (by simp [hcd])
  exact Nat.not_even_iff_odd.mpr hqodd (even_pathLength_of_witness hG hadj hw hc hd hq hqT)

/-- Let `G` be Berge, and let `P` be a path with `T`-complete ends and a `T`-complete interior
vertex. If the parity form of the Roussel–Rubio lemma holds for all shorter paths with `T`-complete
ends, then the number of `T`-complete edges of `P` has the same parity as the length of `P`. -/
theorem completeEdge_parity_of_complete_interior (hG : IsBerge G) {P : List V} {r s z : V}
    (hP : IsPathWithCompleteEnds G T P r s) (hz : z ∈ interior P) (hzT : VertexComplete G z T)
    (hshorter : ∀ (Q : List V) (a b : V), Q.length < P.length → IsPathWithCompleteEnds G T Q a b →
      (edgeCompleteIndices G T Q).ncard % 2 = pathLength Q % 2 ∨
        Odd (pathLength Q) ∧ HasLongLeap G T Q ∨ HasShortAntipath G T Q) :
    (edgeCompleteIndices G T P).ncard % 2 = pathLength P % 2 := by
  -- the exceptions do not occur for a piece `Q` such that a `T`-complete vertex sees no interior
  -- vertex
  have key : ∀ (Q : List V) (a b w : V), Q.length < P.length →
      IsPathWithCompleteEnds G T Q a b → VertexComplete G w T → (∀ y ∈ interior Q, ¬ G.Adj w y) →
      (edgeCompleteIndices G T Q).ncard % 2 = pathLength Q % 2 :=
    fun Q a b w hlt hQ hw hwQ => (hshorter Q a b hlt hQ).resolve_right fun h =>
      h.elim (fun h => not_hasLongLeap_of_anticomplete_interior hG hw hwQ h.1 h.2)
        (not_hasShortAntipath_of_anticomplete_interior hG hQ.isPathList hw hwQ)
  obtain ⟨j, hj, hj1, hj2, rfl⟩ := mem_interior_iff_exists_getElem.mp hz
  have h0 : P[0] = r := hP.getElem_zero
  have hn : P[P.length - 1] = s := hP.getElem_last
  have hleft := key (P.take (j + 1)) r P[j] s (by rw [List.length_take]; omega)
    ⟨hP.toIsPathFrom.take_succ hj, hP.complete_first, hzT⟩
    hP.complete_last fun y hy => by
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp hy
      rw [List.length_take] at hk2
      rw [List.getElem_take, ← hn]
      exact hP.isPathList.not_adj_of_gap _ _ (by omega) (by omega)
  have hright := key (P.drop j) P[j] s r (by rw [List.length_drop]; omega)
    ⟨hP.toIsPathFrom.drop hj, hzT, hP.complete_last⟩ hP.complete_first fun y hy => by
      obtain ⟨k, hk, hk1, hk2, rfl⟩ := mem_interior_iff_exists_getElem.mp hy
      rw [List.getElem_drop, ← h0]
      exact hP.isPathList.not_adj_of_gap _ _ (by omega) (by omega)
  rw [pathLength, List.length_take] at hleft
  rw [pathLength, List.length_drop] at hright
  rw [ncard_edgeCompleteIndices_split hj, pathLength]
  omega

end PaperLib.PerfectGraph
