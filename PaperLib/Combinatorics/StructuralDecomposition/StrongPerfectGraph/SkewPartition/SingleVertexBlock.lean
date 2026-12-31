/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ClosePath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import Mathlib.Tactic.TypeStar

/-!
# A part with one vertex

If some component of `A` or some anticomponent of `B` in a skew partition `(A, B)` of a Berge graph
has only one vertex, then the graph admits a balanced skew partition. By taking complements we may
assume that `{a}` is a component of `A`. Then all neighbours of `a` lie in `B`. Among the sets that
contain them and are not anticonnected, take a minimal one. It is one side of a balanced skew
partition, and `a` is alone in a component of the other side.

## Main results

* `balancedSkewPartition_of_singleton_part`: a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 4.1)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- If `G` is Berge and `{a}` is a component of `A` for a skew partition `(A, B)`, then `G` admits a
balanced skew partition. -/
private theorem balancedSkewPartition_of_singleton_component [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) {A B : Set V} (hAB : IsSkewPartition G A B) {a : V}
    (ha : IsComponent G A {a}) : AdmitsBalancedSkewPartition G := by
  obtain ⟨hcompl, hA, hB⟩ := hAB
  have hdisj := hcompl.disjoint
  have haA : a ∈ A := ha.subset rfl
  obtain ⟨z, hzA, hza⟩ : ∃ z ∈ A, z ≠ a := by
    by_contra! h
    exact hA (Set.eq_singleton_iff_unique_mem.mpr ⟨haA, h⟩ ▸ connectedSet_singleton G a)
  have hN : ∀ x, G.Adj a x → x ∈ B := fun x hx =>
    (hcompl.sup_eq_top.superset (Set.mem_univ x)).resolve_left fun hxA =>
      hx.ne' (ha.mem_of_adj rfl hxA hx)
  obtain ⟨S, hSB, ⟨hNS, hS⟩, hmin⟩ := exists_minimal_le_of_wellFoundedLT
    (fun S : Set V => (∀ x, G.Adj a x → x ∈ S) ∧ ¬ AnticonnectedSet G S) B ⟨hN, hB⟩
  have hiso : ∀ x ∈ Sᶜ, ¬ G.Adj a x := fun x hx h => hx (hNS x h)
  -- by minimality, a vertex of `S` that is not a neighbour of `a` is complete to the rest of `S`
  have hcomp : ∀ w ∈ S, ¬ G.Adj a w → ∀ x ∈ S, x ≠ w → G.Adj w x := by
    intro w hw haw x hx hxw
    by_contra hwx
    have hconn : AnticonnectedSet G (S \ {w}) := by_contra fun h =>
      (hmin (y := S \ {w}) ⟨fun y hy => ⟨hNS y hy, fun e => haw ((e : y = w) ▸ hy)⟩, h⟩
        Set.sdiff_subset hw).2 rfl
    have := hconn.union_singleton fun h => hwx (h x ⟨hx, hxw⟩)
    rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hw)] at this
    exact hS this
  refine ⟨Sᶜ, S, ⟨isCompl_compl.symm,
    not_connectedSet_of_isolated (fun h => Set.disjoint_left.mp hdisj haA (hSB h))
      (fun h => Set.disjoint_left.mp hdisj hzA (hSB h)) hza.symm hiso, hS⟩,
    fun u v p hu hv huv hp hint hodd => ?_, fun u v q hu hv huv hq hint hodd => ?_⟩
  · -- both ends are neighbours of `a`, and no interior vertex is
    have hne : u ≠ v := by rintro rfl; exact hp.not_odd_pathLength_of_ends_eq hodd
    exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_common_neighbour hG hp huv
      (by_contra fun h => huv (hcomp u hu h v hv hne.symm))
      (by_contra fun h => huv (hcomp v hv h u hu hne).symm) fun x hx => hiso x (hint x hx))
  · by_cases hw : ∃ w ∈ interior q, ¬ G.Adj a w
    · -- such a vertex `w` has no neighbour in the interior of `q`, so it is the whole interior
      obtain ⟨w, hw, haw⟩ := hw
      rw [hq.isAntipathList.isPathList.pathLength_eq_two_of_isolated_interior hw fun x hx h =>
        h.2 (hcomp w (hint w hw) haw x (hint x hx) h.ne')] at hodd
      exact absurd hodd (by decide)
    · -- in the complement, `a` is adjacent to both ends and to no interior vertex
      push Not at hw
      exact Nat.not_even_iff_odd.mpr hodd (even_pathLength_of_common_neighbour hG.compl
        (w := a) hq (fun h => h.2 huv) ⟨fun h => hiso v hv (h ▸ huv), hiso u hu⟩
        ⟨fun h => hiso u hu (h ▸ huv.symm), hiso v hv⟩ fun x hx h => h.2 (hw x hx))

/-- Let `G` be Berge with a skew partition `(A, B)`. If some component of `A` or some anticomponent
of `B` has only one vertex, then `G` admits a balanced skew partition. This is statement 4.1 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_singleton_part [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (A B : Set V) (hAB : IsSkewPartition G A B)
    (hone : (∃ A' : Set V, IsComponent G A A' ∧ ∃ a : V, A' = {a}) ∨
      (∃ B' : Set V, IsAnticomponent G B B' ∧ ∃ b : V, B' = {b})) :
    AdmitsBalancedSkewPartition G := by
  rcases hone with ⟨_, hA', a, rfl⟩ | ⟨_, hB', b, rfl⟩
  · exact balancedSkewPartition_of_singleton_component hG hAB hA'
  · exact admitsBalancedSkewPartition_compl.mp (balancedSkewPartition_of_singleton_component
      hG.compl (isSkewPartition_compl.mpr hAB) hB')

end PaperLib.PerfectGraph
