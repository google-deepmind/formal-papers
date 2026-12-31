/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Berge
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.NineVertex
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.ThreeOutcomes
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.StrongStaircase
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.BalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Regions.Decomposition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Regions.StripRegion
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.BalancedSkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OneBreaker

/-!
# Berge graphs with a long odd prism

If a Berge graph and its complement have no appearance of `K₄`, and the graph has a long odd prism,
then the graph or its complement admits a proper 2-join, or the graph admits a balanced skew
partition or a proper homogeneous pair.

Suppose there is no proper 2-join and no balanced skew partition. By the theorem on even prisms, the
graph and its complement have no even prism, because the nine-vertex even prism and its complement
have no long odd prism. By the theorems on breakers, they have no 1-breaker, 2-breaker or 3-breaker.
One of them has a strongly maximal staircase, and the component of the vertices around its strip
gives a proper 2-join or a proper homogeneous pair.

## Main results

* `proper2Join_or_balancedSkewPartition_or_homogeneousPair_of_longOddPrism`: the outcomes for a long
  odd prism

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.4)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Let `G` be Berge with no appearance of `K₄`, no proper 2-join and no balanced skew partition,
and suppose that `G` is not an even prism on nine vertices. If `G` has a strongly maximal staircase,
then `G` admits a proper homogeneous pair. -/
private theorem admitsProperHomogeneousPair_of_staircase [Finite V] {G : SimpleGraph V}
    (hG : IsBerge G) (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4))) (h9 : ¬ IsNineVertexEvenPrism G)
    (h2join : ¬ AdmitsProper2Join G) (hskew : ¬ AdmitsBalancedSkewPartition G)
    (hK : ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V),
      StronglyMaximalStaircase G A C B a₀ R₀ b₀) : AdmitsProperHomogeneousPair G := by
  obtain ⟨A, C, B, a₀, R₀, b₀, hK⟩ := hK
  have heven : ¬ ∃ a b R, IsEvenPrism G a b R := fun h =>
    (evenPrism_or_proper2Join_or_balancedSkewPartition G hG
      (noNondegenerateK4Appearance_of_not_appears hK4) h).elim h9 fun h => h.elim h2join hskew
  have hone : OneBreakerFree G :=
    ⟨⟨hG, hK4, heven⟩, mt (balancedSkewPartition_of_oneBreaker G ⟨hG, hK4, heven⟩) hskew⟩
  have htwo : TwoBreakerFree G := ⟨hone, mt (balancedSkewPartition_of_twoBreaker G hone) hskew⟩
  have hodd := (odd_rungs_and_odd_banister G hG heven A C B hK.stepConnected a₀ b₀ R₀
    hK.isBanister).2
  obtain ⟨K, h⟩ := exists_isStripRegion hone
    (mt (balancedSkewPartition_of_threeBreaker G htwo) hskew) hskew hK
  by_cases hN : ∃ v, VertexComplete G v (A ∪ B)
  · by_cases hKAB : K = A ∪ B
    · exact ⟨A, B, h.isProperHomogeneousPair hK.toIsStaircase hN hKAB⟩
    · exact absurd (h.admitsBalancedSkewPartition hG hK.toMaximalStaircase hodd hN hKAB) hskew
  · exact absurd (h.admitsProper2Join hK.toIsStaircase hodd (not_exists.mp hN)) h2join

/-- Let `G` be Berge such that neither `G` nor its complement contains an appearance of `K₄`. If `G`
contains a long odd prism, then `G` or its complement admits a proper 2-join, or `G` admits a
balanced skew partition, or `G` admits a proper homogeneous pair. This is statement 13.4 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem proper2Join_or_balancedSkewPartition_or_homogeneousPair_of_longOddPrism [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4G : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hK4Gc : ¬ Appears Gᶜ (⊤ : SimpleGraph (Fin 4)))
    (hprism : ∃ a b R, IsLongPrism G a b R ∧ ¬ ∀ i, Even (pathLength (R i))) :
    (AdmitsProper2Join G ∨ AdmitsProper2Join Gᶜ) ∨
      AdmitsBalancedSkewPartition G ∨ AdmitsProperHomogeneousPair G := by
  obtain ⟨a, b, R, ⟨h, k, hk⟩, heven⟩ := hprism
  by_contra! ⟨h2join, hskew, hhom⟩
  obtain ⟨q, hq⟩ := h.odd_pathLength hG heven k
  obtain ⟨H, rfl | rfl, hK⟩ := h.exists_stronglyMaximalStaircase (k := k) (by omega)
  · refine hhom (admitsProperHomogeneousPair_of_staircase hG hK4G (fun h9 => ?_) h2join.1 hskew hK)
    have := h9.pathLength_eq_two h k
    omega
  · refine hhom (admitsProperHomogeneousPair_compl.mp (admitsProperHomogeneousPair_of_staircase
      hG.compl hK4Gc (fun h9 => ?_) h2join.2 (mt admitsBalancedSkewPartition_compl.mp hskew) hK))
    have := h9.pathLength_eq_one_of_compl h k
    omega

end PaperLib.PerfectGraph
