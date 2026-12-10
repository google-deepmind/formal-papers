/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.ThreeBreaker.BreakerContext
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.FromSeparator
import Mathlib.Tactic.TypeStar

/-!
# The skew partition from a 3-breaker

The pair `(X ∪ Y ∪ B, its complement)` is a skew partition of the complement of `G`, `A ∪ C` is a
kernel for it, and some component of `X ∪ Y ∪ B` in the complement lies in `Y ∪ B`. The complement
side is disconnected in `G` because every path from `A ∪ C` to `b₀` meets `X ∪ Y ∪ B`.

## Main results

* `ThreeBreakerContext.exists_skew_partition_compl`: the skew partition of the complement

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- If every path from `A ∪ C` to `b₀` has an interior vertex in `breakerSide`, then `breakerSide`
and its complement form a skew partition of the complement of `G`, `A ∪ C` is a kernel for it, and
some component of `breakerSide` in the complement lies in `breakerCompleteSet ∪ B`. -/
theorem ThreeBreakerContext.exists_skew_partition_compl [Finite V] {G : SimpleGraph V} {A C B : Set
    V} {a₀ b₀ : V} {R₀ : List V}
    {x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    (hpath_meets : ∀ (u : V) (P : List V), u ∈ A ∪ C → IsPathFrom G P u b₀ →
      ∃ w ∈ interior P, w ∈ breakerSide G A C B x) :
    ∃ A₁ : Set V,
      IsSkewPartition Gᶜ (breakerSide G A C B x) (breakerSide G A C B x)ᶜ ∧
      IsKernel Gᶜ (breakerSide G A C B x) (breakerSide G A C B x)ᶜ (A ∪ C) ∧
      IsComponent Gᶜ (breakerSide G A C B x) A₁ ∧
      A₁ ⊆ breakerCompleteSet G A C B x ∪ B := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨a, haA⟩ := c.A_nonempty
  have ha₀Y : a₀ ∈ breakerCompleteSet G A C B x := c.a₀_mem_Y
  have ha₀W : a₀ ∈ breakerSide G A C B x := Or.inl (Or.inr ha₀Y)
  obtain ⟨x₁, hx₁⟩ := c.X_nonempty
  have hx₁W : x₁ ∈ breakerSide G A C B x := Or.inl (Or.inl hx₁)
  have hWsub : breakerSide G A C B x ⊆ breakerTerms x ∪ (breakerCompleteSet G A C B x ∪ B) := by
    rintro z ((hz | hz) | hz)
    · exact Or.inl hz
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr hz)
  have hcompl : ∀ s ∈ breakerTerms x, ∀ t ∈ breakerCompleteSet G A C B x ∪ B, G.Adj s t :=
    fun s hs t ht => (c.YB_complete_X t ht s hs).symm
  -- `X ∪ Y ∪ B` is not anticonnected: `X` is nonempty, `a₀ ∈ Y`, and `X` is complete
  -- to `Y ∪ B`, so in `Ḡ` no walk inside it can cross from `X` to `Y ∪ B`.
  have hWnotanti : ¬ AnticonnectedSet G (breakerSide G A C B x) :=
    not_anticonnectedSet_of_meets hWsub hcompl
      hx₁W hx₁ ha₀W (Or.inl ha₀Y)
  have hACsubWc : A ∪ C ⊆ (breakerSide G A C B x)ᶜ := fun z hz => c.AC_disjoint_W z hz
  have hb₀Wc : b₀ ∈ (breakerSide G A C B x)ᶜ := c.b₀_not_mem_W
  have hWcnotconn : ¬ ConnectedSet G (breakerSide G A C B x)ᶜ := by
    intro hconn
    obtain ⟨P, hP, hPmem⟩ :=
      exists_isPathFrom_of_connected hconn
        (hACsubWc (Or.inl haA)) hb₀Wc
    obtain ⟨w, hwint, hwW⟩ := hpath_meets a P (Or.inl haA) hP
    exact hPmem w (interior_subset hwint) hwW
  have hskew : IsSkewPartition Gᶜ (breakerSide G A C B x) (breakerSide G A C B x)ᶜ := by
    refine ⟨Set.union_compl_self _, disjoint_compl_right, hWnotanti, ?_⟩
    intro hc'
    apply hWcnotconn
    unfold AnticonnectedSet at hc'
    rwa [compl_compl] at hc'
  -- The `Ḡ`-component of `X ∪ Y ∪ B` containing `a₀`.
  obtain ⟨A₁, hA₁, ha₀A₁⟩ :=
    exists_isComponent_mem Gᶜ (breakerSide G A C B x) ha₀W
  -- It avoids `X`: otherwise it would meet both sides of a complete pair, so it could
  -- not be connected in `Ḡ`.
  have hsub : A₁ ⊆ breakerCompleteSet G A C B x ∪ B := by
    intro z hz
    rcases hA₁.1 hz with (hzX | hzY) | hzB
    · exact absurd hA₁.2.1
        (not_anticonnectedSet_of_meets
          (D := A₁) (fun w hw => hWsub (hA₁.1 hw)) hcompl hz hzX ha₀A₁ (Or.inl ha₀Y))
    · exact Or.inl hzY
    · exact Or.inr hzB
  have hkernel : IsKernel Gᶜ (breakerSide G A C B x) (breakerSide G A C B x)ᶜ (A ∪ C) := by
    refine ⟨hskew, ?_, hACsubWc, A₁, hA₁, ?_⟩
    · unfold AnticonnectedSet
      rw [compl_compl]
      exact c.AC_connected
    · intro v hv hvcomp
      have hz : ∃ z ∈ A ∪ C, G.Adj v z := by
        rcases hsub hv with hvY | hvB
        · exact ⟨a, Or.inl haA, hvY.2 a (Or.inl haA)⟩
        · exact bVertex_has_neighbour_in_AC c.staircase_maximal v hvB
      obtain ⟨z, hzAC, hvz⟩ := hz
      exact ((SimpleGraph.compl_adj G v z).mp (hvcomp z hzAC)).2 hvz
  exact ⟨A₁, hskew, hkernel, hA₁, hsub⟩

end PaperLib.PerfectGraph
