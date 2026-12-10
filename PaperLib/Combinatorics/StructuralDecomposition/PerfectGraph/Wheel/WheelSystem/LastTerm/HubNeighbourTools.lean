/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleCatching
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.HatOrLeap
import Mathlib.Tactic.TypeStar

/-!
# Two tools for the hub step

The step showing that the hub sees the attaching path uses two arguments. The first applies the
result on antipaths with ends missing a connected set, in the complement, to find a neighbour. The
second shows that a catching set where one triangle vertex has a unique neighbour, and no vertex has
two neighbours in the triangle, cannot exist.

## Main results

* `exists_adj_of_two_antipaths`: a neighbour in `B`
* `false_of_catches_unique_neighbour`: the catching obstruction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge, let `A ⊆ B` be connected, and let `X` be anticonnected with every member
having a neighbour in `A`. Let `z ∉ B` and `y ∉ B` have no neighbours in `B`, both `X`-complete. Let
`u` and `f` be adjacent vertices outside `B` and `X`, neither `X`-complete and neither with a
neighbour in `A`. Suppose `z` is adjacent to `u`, `y` is adjacent to `f` but not to `u`, and `u` has
a neighbour in `B`. Then `f` has a neighbour in `B`. -/
theorem exists_adj_of_two_antipaths [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    {A B X : Set V} {z y u f : V}
    (hA : ConnectedSet G A) (hB : ConnectedSet G B) (hAB : A ⊆ B)
    (hX : AnticonnectedSet G X)
    (hzB : z ∉ B) (hzanti : VertexAnticomplete G z B)
    (hzX : VertexComplete G z X) (hyX : VertexComplete G y X)
    (hzU : G.Adj z u) (huB : u ∉ B) (hfB : f ∉ B)
    (huX : u ∉ X) (hfX : f ∉ X)
    (hunc : ¬ VertexComplete G u X) (hfnc : ¬ VertexComplete G f X)
    (huf : G.Adj u f) (hyf : G.Adj y f) (hyu : ¬ G.Adj y u)
    (hyNotB : y ∉ B) (hyB : VertexAnticomplete G y B)
    (huA : VertexAnticomplete G u A) (hfA : VertexAnticomplete G f A)
    (huNbr : ∃ b ∈ B, G.Adj u b)
    (hXNbr : ∀ w ∈ X, ∃ a ∈ A, G.Adj w a) :
    ∃ b ∈ B, G.Adj f b := by
  have := Fintype.ofFinite V
  classical
  have hunc' : ∃ w ∈ X, ¬ G.Adj u w := by
    simpa only [VertexComplete, not_forall, exists_prop] using hunc
  have hfnc' : ∃ w ∈ X, ¬ G.Adj f w := by
    simpa only [VertexComplete, not_forall, exists_prop] using hfnc
  obtain ⟨Q, hQ, hQI⟩ := exists_antipath_interior_in
    hX hfX huX hfnc' hunc'
  have hQB : ∀ w ∈ Q, w ∉ B := by
    intro w hw hwB
    by_cases hwf : w = f
    · exact hfB (hwf ▸ hwB)
    by_cases hwu : w = u
    · exact huB (hwu ▸ hwB)
    exact hzanti w hwB (hzX w (hQI w
      ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hw, hwf, hwu⟩)))
  have hQeven : Even (pathLength Q) := by
    apply Nat.not_odd_iff_even.mp
    intro hodd
    rcases exists_adj_end_of_odd_antipath hG hA
        (fun hzA => hzB (hAB hzA)) (fun a ha => hzanti a (hAB ha))
        hQ hodd huf.symm (fun w hw hwA => hQB w hw (hAB hwA))
        (fun w hw => hXNbr w (hQI w hw)) (fun w hw => hzX w (hQI w hw)) with
      ⟨a, ha, hfa⟩ | ⟨a, ha, hua⟩
    · exact hfA a ha hfa
    · exact huA a ha hua
  have hyQ : ∀ w ∈ Q, w ≠ u → G.Adj y w := by
    intro w hw hwu
    by_cases hwf : w = f
    · simpa only [hwf] using hyf
    · exact hyX w (hQI w
        ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hw, hwf, hwu⟩))
  have hyne : y ≠ u := by
    intro he
    obtain ⟨b, hb, hub⟩ := huNbr
    exact hyB b hb (he ▸ hub)
  have hyNotQ : y ∉ Q := fun hyQmem => G.irrefl (hyQ y hyQmem hyne)
  have hR : IsAntipathFrom G (y :: Q.reverse) y f :=
    isPathFrom_cons (isAntipathFrom_reverse hQ)
      ((SimpleGraph.compl_adj G y u).mpr ⟨hyne, hyu⟩)
      (fun h => hyNotQ (List.mem_reverse.mp h))
      (fun w hw hwu hc => ((SimpleGraph.compl_adj G y w).mp hc).2
        (hyQ w (List.mem_reverse.mp hw) hwu))
  have hRodd : Odd (pathLength (y :: Q.reverse)) := by
    obtain ⟨d, hd⟩ := hQeven
    refine ⟨d, ?_⟩
    have hpos := path_length_pos hQ.1
    simp only [pathLength, List.length_cons, List.length_reverse] at *
    omega
  have hRint : ∀ w ∈ interior (y :: Q.reverse),
      w = u ∨ w ∈ X := by
    intro w hw
    obtain ⟨hwR, hwy, hwf⟩ := (mem_interior_iff_of_pathFrom hR).mp hw
    have hwQ : w ∈ Q := by
      rcases List.mem_cons.mp hwR with h | hwQ
      · exact (hwy h).elim
      · exact List.mem_reverse.mp hwQ
    by_cases hwu : w = u
    · exact Or.inl hwu
    · exact Or.inr (hQI w
        ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hwQ, hwf, hwu⟩))
  have hRB : ∀ w ∈ y :: Q.reverse, w ∉ B := by
    intro w hw hwB
    rcases List.mem_cons.mp hw with rfl | hwQ
    · exact hyNotB hwB
    · exact hQB w (List.mem_reverse.mp hwQ) hwB
  have hRnbr : ∀ w ∈ interior (y :: Q.reverse), ∃ b ∈ B, G.Adj w b := by
    intro w hw
    rcases hRint w hw with rfl | hwX
    · exact huNbr
    · obtain ⟨a, ha, hwa⟩ := hXNbr w hwX
      exact ⟨a, hAB ha, hwa⟩
  have hRz : ∀ w ∈ interior (y :: Q.reverse), G.Adj z w := by
    intro w hw
    rcases hRint w hw with rfl | hwX
    · exact hzU
    · exact hzX w hwX
  rcases exists_adj_end_of_odd_antipath hG hB hzB hzanti
      hR hRodd hyf hRB hRnbr hRz with ⟨b, hb, hyb⟩ | hf
  · exact (hyB b hb hyb).elim
  · exact hf

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇` and let `F` catch the triangle `T`. Let `u ≠ v` be vertices of `T`, where `z`
is the only neighbour of `u` in `F` and no neighbour of `z` in `F` is adjacent to `v`. Then some
vertex of `F` has at least two neighbours in `T`. -/
theorem false_of_catches_unique_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {F T : Set V} {u v z : V} (hc : Catches G F T)
    (hu : u ∈ T) (hv : v ∈ T) (huv : u ≠ v)
    (hunique : ∀ w ∈ F, G.Adj u w → w = z)
    (hcommon : ∀ w ∈ F, G.Adj z w → ¬ G.Adj v w)
    (hone : ∀ w ∈ F, (G.neighborSet w ∩ T).ncard ≤ 1) : False := by
  classical
  have := Fintype.ofFinite V
  rcases reflection_or_two_neighbours_of_catches G hG T hc.1 F
      hc with href | htwo
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, heq, hbF, href⟩ := href
    obtain ⟨bu, hbu, bv, hbv, hubu, hvbv, hbb⟩ :=
      reflection_pair href (by rwa [← heq]) (by rwa [← heq]) huv
    have he : bu = z := hunique bu (hbF hbu) hubu
    exact hcommon bv (hbF hbv) (by rwa [← he]) hvbv
  · obtain ⟨w, hw, htwo⟩ := htwo
    have := hone w hw
    omega

end PaperLib.PerfectGraph
