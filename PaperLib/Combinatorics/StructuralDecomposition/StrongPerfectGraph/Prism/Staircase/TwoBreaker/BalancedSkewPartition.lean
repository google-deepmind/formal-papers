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
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.PathsMeetComplete
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.TwoBreaker.SkewPartition
import Mathlib.Tactic.TypeStar

/-!
# A 2-breaker gives a balanced skew partition

If a Berge graph with no appearance of `K₄`, no even prism and no 1-breaker has a 2-breaker, then it
admits a balanced skew partition.

## Main results

* `balancedSkewPartition_of_twoBreaker`: a 2-breaker gives a balanced skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 12.4)
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. If `G` has a
2-breaker, then `G` admits a balanced skew partition. This is statement 12.4 of Chudnovsky,
Robertson, Seymour and Thomas (2006). -/
theorem balancedSkewPartition_of_twoBreaker [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (h2breaker : ∃ (A C B : Set V) (a₀ : V) (R₀ : List V) (b₀ : V) (Q : Set V),
      IsTwoBreaker G A C B a₀ R₀ b₀ Q) :
    AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨A, C, B, a₀, R₀, b₀, Q, h⟩ :=
    exists_twoBreakerSetup
      G hG hK4 hprism hbreaker h2breaker
  obtain ⟨b, hbB, hbQ⟩ := h.exists_vertexComplete_mem_B
  have hQne : Q.Nonempty := by
    by_contra hQempty
    apply h.not_vertexComplete_a₀
    intro q hq
    exact (hQempty ⟨q, hq⟩).elim
  have ha₀Q : a₀ ∉ Q :=
    h.not_mem_Q_of_mem_banister a₀ (mem_of_head?_eq_some h.isPathFrom_banister.2.1)
  have hb₀Q : b₀ ∉ Q :=
    h.not_mem_Q_of_mem_banister b₀ (mem_of_getLast?_eq_some h.isPathFrom_banister.2.2)
  have hb₀att : ∃ z ∈ B ∪ C, G.Adj b₀ z :=
    ⟨b, Or.inl hbB, h.isRightStar_b₀.complete b hbB⟩
  exact balancedSkewPartition_of_paths_meet_complete
    G hG A B C Q a₀ b₀ hQne ha₀Q h.not_vertexComplete_a₀ hb₀Q h.not_vertexComplete_b₀
      h.isLeftStar_a₀.complete hb₀att b hbB hbQ
      (exists_mem_or_vertexComplete_of_path h)

end PaperLib.PerfectGraph
