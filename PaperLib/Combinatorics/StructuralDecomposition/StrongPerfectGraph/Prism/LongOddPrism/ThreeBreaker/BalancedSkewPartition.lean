/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.EvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.PathsMeetSide
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.SkewPartition
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel.KernelParity
import Mathlib.Tactic.TypeStar

/-!
# A 3-breaker gives a balanced skew partition

If a Berge graph with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker has a
3-breaker, then it admits a balanced skew partition.

## Main results

* `balancedSkewPartition_of_threeBreaker`: a 3-breaker gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker.
If `G` has a 3-breaker, then `G` admits a balanced skew partition. This is statement 13.3 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_threeBreaker [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    (h3br : ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ x : V),
      IsThreeBreaker G A C B a₀ R₀ b₀ x) :
    AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨A, C, B, a₀, R₀, b₀, x₁, hstrong, -, hx₁B, hx₁notA, hx₁notAntiA⟩ := h3br
  have hsingle : IsRightSequence G A C B [x₁] := by
    refine ⟨⟨List.nodup_singleton x₁, ?_⟩, ?_, ?_⟩
    · intro z hz
      exact (List.mem_singleton.mp hz) ▸ hx₁B
    · intro i hi hcomp
      have hi0 : i = 0 := by rw [List.length_singleton] at hi; omega
      subst i
      exact False.elim (hx₁notA hcomp)
    · intro i hi hanti
      have hi0 : i = 0 := by rw [List.length_singleton] at hi; omega
      subst i
      exact False.elim (hx₁notAntiA hanti)
  obtain ⟨x, hx, hxlen, hxmax⟩ := exists_max_rightSequence hsingle
  have hxne : x ≠ [] := by
    intro he
    rw [he, List.length_nil, List.length_singleton] at hxlen
    omega
  let c : ThreeBreakerContext G A C B a₀ b₀ R₀ x :=
    { isBerge := hG
      not_appears_K4 := hK4
      not_exists_isEvenPrism := heven
      not_exists_isOneBreaker := h1br
      not_exists_isTwoBreaker := h2br
      stronglyMaximalStaircase := hstrong
      isRightSequence := hx
      maximal := hxmax
      nonempty := hxne }
  by_cases hno : ¬ AdmitsBalancedSkewPartition G
  · have hclaim : ∀ (u : V) (P : List V), u ∈ A ∪ C → IsPathFrom G P u b₀ →
        ∃ w ∈ interior P,
          w ∈ breakerSide G A C B x := by
      intro u P hu hP
      exact ThreeBreakerContext.exists_interior_mem_breakerSide c hu hP
    obtain ⟨A₁, hskewc, hkernel, hA₁, hA₁sub⟩ :=
      ThreeBreakerContext.exists_skew_partition_compl c hclaim
    have hskew : IsSkewPartition G
        (breakerSide G A C B x)ᶜ
        (breakerSide G A C B x) :=
      isSkewPartition_compl.mp hskewc
    have hcompResult : AdmitsBalancedSkewPartition Gᶜ :=
      balancedSkewPartition_of_kernel_parity Gᶜ
        hG.compl
        (breakerSide G A C B x)
        (breakerSide G A C B x)ᶜ (A ∪ C) A₁
        hskewc hkernel hA₁
        (by
          intro u hu v hv huv _ _
          by_cases huvEq : u = v
          · subst v
            refine ⟨[u], ⟨isPathList_singleton Gᶜ u, rfl, rfl⟩,
              fun _ hz => absurd hz List.not_mem_nil, ⟨0, rfl⟩⟩
          · have huvG : G.Adj u v := by
              by_contra hn
              exact huv ((G.compl_adj u v).mpr ⟨huvEq, hn⟩)
            obtain ⟨q, hq, hqint, hqeven⟩ :=
              ThreeBreakerContext.exists_even_antipath
                c hskew hno hu hv huvG
            exact ⟨q, hq, hqint, hqeven⟩)
        (by
          intro u hu v hv huv _ _
          have hu' : u ∈ breakerCompleteSet G A C B x ∪ B := hA₁sub hu
          have hv' : v ∈ breakerCompleteSet G A C B x ∪ B := hA₁sub hv
          obtain ⟨p, hp, hpint, hpeven⟩ :=
            ThreeBreakerContext.exists_even_path c hu' hv' huv.2 huv.1
          refine ⟨p, ?_, fun z hz => c.AC_disjoint_W z (hpint z hz), hpeven⟩
          rw [IsAntipathFrom, compl_compl]
          exact hp)
    exact admitsBalancedSkewPartition_compl.mp
        hcompResult
  · exact Classical.byContradiction hno

end PaperLib.PerfectGraph
