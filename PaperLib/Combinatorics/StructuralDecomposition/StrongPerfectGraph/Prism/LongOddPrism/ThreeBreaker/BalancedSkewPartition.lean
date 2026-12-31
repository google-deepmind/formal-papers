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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerFree
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Complement
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.BreakerContext
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.EvenAntipath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.EvenPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.ThreeBreaker.SideNotConnected
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.SkewPartition.Kernel

/-!
# Balanced skew partitions from a 3-breaker

A Berge graph with a 3-breaker, but with no appearance of `K₄`, no even prism, no 1-breaker and no
2-breaker, admits a balanced skew partition. In the setting of `ThreeBreakerContext`, the set
`X ∪ Y ∪ B` and its complement form a skew partition, and `A ∪ C` is a kernel for it in the
complement graph. The component of `X ∪ Y ∪ B` in the complement graph that contains `a₀` lies in
`Y ∪ B`. So the even paths and even antipaths of `ThreeBreakerContext.exists_even_path` and
`ThreeBreakerContext.exists_even_antipath` are what statement 4.6 needs.

## Main results

* `balancedSkewPartition_of_threeBreaker`: the balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 13.3)
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}

/-- In the setting of `ThreeBreakerContext`, the complement of `X ∪ Y ∪ B` together with this set is
a skew partition. -/
private theorem ThreeBreakerContext.isSkewPartition [Finite V]
    (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) :
    IsSkewPartition G (breakerSide G A C B x)ᶜ (breakerSide G A C B x) := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil x c.nonempty
  have ha₀ := c.a₀_mem_breakerCompleteSet
  exact ⟨isCompl_compl.symm, c.not_connectedSet_compl,
    not_anticonnectedSet_of_meets subset_rfl c.isCompleteBetween (Or.inl hv) hv
      (Or.inr (Or.inl ha₀)) (Or.inl ha₀)⟩

/-- In the setting of `ThreeBreakerContext`, the component of `a₀` in the complement graph on
`X ∪ Y ∪ B` lies in `Y ∪ B`, and so `A ∪ C` is a kernel in the complement graph. -/
private theorem ThreeBreakerContext.exists_isComponent_compl [Finite V]
    (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) :
    ∃ A₁ : Set V, IsComponent Gᶜ (breakerSide G A C B x) A₁ ∧
      A₁ ⊆ breakerCompleteSet G A C B x ∪ B ∧
      IsKernel Gᶜ (breakerSide G A C B x) (breakerSide G A C B x)ᶜ (A ∪ C) := by
  have ha₀ := c.a₀_mem_breakerCompleteSet
  obtain ⟨A₁, hA₁, ha₀A₁⟩ :=
    exists_isComponent_mem Gᶜ (breakerSide G A C B x) (Or.inr (Or.inl ha₀))
  have hsub : A₁ ⊆ breakerCompleteSet G A C B x ∪ B := fun v hv =>
    (hA₁.subset hv).resolve_left fun hvx =>
      not_anticonnectedSet_of_meets hA₁.subset c.isCompleteBetween hv hvx ha₀A₁ (Or.inl ha₀)
        hA₁.connectedSet
  refine ⟨A₁, hA₁, hsub, isSkewPartition_compl.mpr c.isSkewPartition,
    c.connectedSet_left_union_middle.anticonnectedSet_compl, c.notMem_breakerSide, A₁, hA₁,
    fun v hv hvc => ?_⟩
  obtain ⟨z, hz, hvz⟩ := c.exists_adj_left_or_middle (hsub hv)
  exact (hvc z hz).2 hvz

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker.
If `G` has a 3-breaker, then `G` admits a balanced skew partition. This is statement 13.3 of
Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_threeBreaker [Finite V] (G : SimpleGraph V) (hG : TwoBreakerFree G)
    (h3br : ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ x : V),
      IsThreeBreaker G A C B a₀ R₀ b₀ x) :
    AdmitsBalancedSkewPartition G := by
  obtain ⟨A, C, B, a₀, R₀, b₀, v, hv⟩ := h3br
  obtain ⟨x, c⟩ := ThreeBreakerContext.of_isThreeBreaker hG hv
  by_contra hno
  obtain ⟨A₁, hA₁, hsub, hkernel⟩ := c.exists_isComponent_compl
  refine hno (admitsBalancedSkewPartition_compl.mp (balancedSkewPartition_of_kernel_parity
    hG.isBerge.compl hkernel hA₁ (fun u hu v hv huv _ _ => ?_)
    fun u hu v hv huv _ _ => ?_))
  · by_cases hne : u = v
    · subst hne
      exact ⟨[u], isPathFrom_singleton _ u, by simp [interior], (by decide : Even 0)⟩
    · exact c.exists_even_antipath c.isSkewPartition hno hu hv (adj_of_not_compl_adj hne huv)
  · obtain ⟨p, hp, hint, hp'⟩ := c.exists_even_path (hsub hu) (hsub hv) huv.2 huv.1
    exact ⟨p, isAntipathFrom_compl.mpr hp, fun z hz => c.notMem_breakerSide z (hint z hz), hp'⟩

end PaperLib.PerfectGraph
