/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Trajectory.Tail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.SeparatedBanisters
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# Trajectories with one vertex after the first

Let `a-R-b` be an optimal banister for a right-sequence `x`, and let `a, z` be the trajectory of
`a`. This file proves statement 13.1 when `z` is a right-star. Then some banister `r-Q-z` is optimal
for the terms before `z`, and statement 13.1 holds for it by induction. This shows that `a` sees
exactly `r` on `Q`. The two banisters are separated, so `z` sees exactly `b` on `R`.

## Main results

* `trajectoryConclusion_of_length_one`: statement 13.1 in this case

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.1)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Finite V] {G : SimpleGraph V} {A C B : Set V} {a r y z : V}
  {x Q t : List V} {j : ℕ}

/-- Let `r-Q-z` be a banister, let `r :: t` be the trajectory of `r` with last vertex `y`, and let
`a` be complete to `t`. If `z` is the only vertex of `Q` complete to `t`, then every path from `a`
to `z` of length at least two has even length, if its other vertices lie in `Q` or are equal to a
vertex `s ∈ A` that misses `y`. -/
private theorem even_length_of_path_through (hG : IsBerge G) (hS : StepConnected G A C B)
    (hx : IsRightSequence G A C B x) (hQ : IsBanister G A C B r Q z)
    (ht : IsTrajectoryPath G (VertexComplete G · A) x r t y j)
    (hat : VertexComplete G a {u | u ∈ t})
    (hQt : ∀ q ∈ Q, (VertexComplete G q {u | u ∈ t} ↔ q = z)) {s : V} (hs : s ∈ A)
    (hys : ¬ G.Adj y s) {p : List V} (hp : IsPathFrom G (a :: p) a z) (hp2 : 2 ≤ p.length)
    (hpQ : ∀ q ∈ p, q ∈ Q ∨ q = s) : Even p.length := by
  obtain ⟨b₂, hb₂, hsb₂⟩ := hS.exists_not_adj_right hs
  have hint : ∀ q ∈ interior (a :: p), (q ∈ Q ∨ q = s) ∧ q ≠ z := fun q hq => by
    obtain ⟨hq, hqa, hqz⟩ := hp.mem_interior_iff.mp hq
    exact ⟨hpQ q ((List.mem_cons.mp hq).resolve_left hqa), hqz⟩
  refine pathLength_cons a p ▸ even_pathLength_of_no_interior_adj hG hp
    (by rwa [pathLength_cons]) ht.anticonnectedSet (fun q hq hc => ?_) hat
    ((hQt z hQ.last_mem).mpr rfl) (z := b₂)
    (fun u hu => (ht.complete_right hx hu b₂ hb₂).symm) fun q hq hadj => ?_
  · obtain ⟨hqQ | rfl, hqz⟩ := hint q hq
    · exact hqz ((hQt q hqQ).mp hc)
    · exact hys (hc y ht.last_mem).symm
  · obtain ⟨hqQ | rfl, hqz⟩ := hint q hq
    · exact hqz ((hQ.adj_right_iff hb₂ hqQ).mp hadj)
    · exact hsb₂ hadj.symm

/-- Let `r-Q-z` be a banister for which statement 13.1 holds with the trajectory `r :: t`. If `a` is
a left-star outside `Q` that is complete to `t` and misses `z`, then `r` is the only neighbour of
`a` on `Q`. -/
private theorem adj_iff_eq_left_end (hG : IsBerge G)
    (heven : ¬ ∃ s t P, IsEvenPrism G s t P)
    (hS : StepConnected G A C B) (hx : IsRightSequence G A C B x) (hQ : IsBanister G A C B r Q z)
    (ht : IsTrajectoryPath G (VertexComplete G · A) x r t y j)
    (hQt : TrajectoryConclusion G r Q z t) (ha : IsLeftStar G A C B a) (haQ : a ∉ Q)
    (haz : ¬ G.Adj a z) (hat : VertexComplete G a {u | u ∈ t}) :
    ∀ q ∈ Q, (G.Adj a q ↔ q = r) := by
  obtain ⟨s, hs, hys⟩ := not_vertexComplete_iff.mp ht.not_prop
  have hsQ : s ∉ Q := fun h => hQ.notMem s h (Or.inl (Or.inl hs))
  have hrQ := hQ.first_mem
  have honly : ∀ q ∈ Q, G.Adj a q → q = r := by
    intro q hq haq
    by_contra hqr
    rcases hQt.2 with hQt | ⟨hQ1, -⟩
    · obtain ⟨S, q', hS', hsub, haS, hSodd⟩ :=
        hQ.exists_odd_suffix hG heven hS ha haQ haz ⟨q, hq, hqr, haq⟩
      refine Nat.not_even_iff_odd.mpr hSodd (even_length_of_path_through hG hS hx hQ ht hat hQt hs
        hys (hS'.cons_of_seesOnly ⟨fun h => haQ (hsub a h), haS⟩)
        (hS'.two_le_length_of_ends_ne fun h => haz ?_) fun u hu => Or.inl (hsub u hu))
      exact (haS z hS'.ends_mem.2).mpr h.symm
    · rw [hQ.isPathFrom.eq_pair_of_length_one hQ1, List.mem_pair] at hq
      exact haz (hq.resolve_left hqr ▸ haq)
  refine fun q hq => ⟨honly q hq, fun hqr => hqr ▸ by_contra fun har => ?_⟩
  have hn : ∀ q ∈ Q, ¬ G.Adj a q := fun q hq haq => har (honly q hq haq ▸ haq)
  rcases hQt.2 with hQt | ⟨hQ1, m, hm, -, hmt, hanti⟩
  · have hQlen := hQ.isPathFrom.isPathList.length_eq_pathLength_add_one
    have hQodd := (odd_rungs_and_odd_banister G hG heven A C B hS r z Q hQ).2
    have has := ha.complete s hs
    have hp := IsPathFrom.cons (hQ.isPathFrom.cons_of_seesOnly ⟨hsQ,
      fun q hq => hQ.adj_left_iff hs hq⟩) has (fun h => (List.mem_cons.mp h).elim has.ne haQ)
      fun q hq hqs => hn q ((List.mem_cons.mp hq).resolve_left hqs)
    have := even_length_of_path_through hG hS hx hQ ht hat hQt hs hys hp
      (by simp only [List.length_cons]; omega) fun q hq => (List.mem_cons.mp hq).symm
    simp only [List.length_cons] at this
    grind
  · have hT : IsAntipathFrom G (r :: (t.take m ++ [z])) r z := ⟨hanti, rfl, by
      rw [← List.cons_append, List.getLast?_concat]⟩
    have := even_pathLength_of_witness hG (hQ.isPathFrom.adj_ends_iff.mpr hQ1) hat
      har haz hT
      fun u hu => List.mem_of_mem_take (interior_cons_append_singleton r z (t.take m) ▸ hu)
    rw [pathLength_cons_append_singleton, List.length_take, min_eq_left hmt.le] at this
    grind

/-- Let `G` be Berge with no even prism, and take a step-connected strip with a right-sequence `x`.
Let `a-R-b` be `b`-optimal, let `a :: w` be the trajectory of `a`, and let `w` consist of one
right-star `z`. If statement 13.1 holds for every banister that is `z`-optimal for a proper initial
part of `x`, then its conclusion holds for `a-R-b`. -/
theorem trajectoryConclusion_of_length_one (hG : IsBerge G)
    (heven : ¬ ∃ s t P, IsEvenPrism G s t P)
    {b : V} {R w : List V} {i : ℕ} (hS : StepConnected G A C B)
    (hx : IsRightSequence G A C B x) (hopt : BOptimalBanister G A C B x a R b i)
    (h : IsTrajectoryPath G (VertexComplete G · A) x a w z i) (hz : IsRightStar G A C B z)
    (hw : w.length = 1)
    (hind : ∀ n < x.length, ∀ (r : V) (Q : List V) (j : ℕ) (t : List V) (y : V),
      BOptimalBanister G A C B (x.take n) r Q z j →
      IsTrajectoryPath G (VertexComplete G · A) (x.take n) r t y j →
      TrajectoryConclusion G r Q z t) : TrajectoryConclusion G a R b w := by
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hw
  obtain rfl : z = y := List.mem_singleton.mp h.last_mem
  refine ⟨odd_one, Or.inl fun u hu => ?_⟩
  have haz : ¬ G.Adj a z := (h.isAntipathFrom.adj_ends_iff.mpr rfl).2
  obtain ⟨n, r, Q, j, hni, hxn, hjn, hoptQ⟩ := hx.exists_optimalBanister (h.mem_take z h.last_mem)
    fun y hy => hz.anticomplete y (Or.inl hy)
  have hR := hopt.isBanister
  have hQ := hoptQ.isBanister
  have hsep := hopt.separated hS.left_nonempty hR hQ hoptQ.isBirth.of_take (hjn.trans_le hni)
  -- statement 13.1 for the trajectory `r :: t`, whose tail is complete to `a`
  obtain ⟨t, y, ht⟩ := (hx.take n).exists_isTrajectoryPath (fun _ h => h)
    ((hx.take n).leftStar_notMem hS.right_nonempty hQ.isLeftStar) hoptQ.isBirth
  have hat : VertexComplete G a {u | u ∈ t} := fun u hu => hopt.isBirth.adj_of_mem_take u
    (List.take_subset_take_left x hni (List.mem_of_mem_take (ht.mem_take u hu)))
  have haQ := adj_iff_eq_left_end hG heven hS (hx.take n) hQ ht
    (hind n (List.getElem?_eq_some_iff.mp hxn).1 r Q j t y hoptQ ht) hR.isLeftStar
    (hsep.disjoint hS.left_nonempty hR hQ a hR.first_mem) haz hat
  -- so `a` sees exactly `r` on `Q`, and the separated banisters can be exchanged
  rw [← hsep.swap.adj_left_iff hG heven hS.swap hQ.swap
    hR.swap (fun q hq => (G.adj_comm q a).trans (haQ q (List.mem_reverse.mp hq)))
    u (List.mem_reverse.mpr hu)]
  simp [VertexComplete, G.adj_comm]

end PaperLib.PerfectGraph
