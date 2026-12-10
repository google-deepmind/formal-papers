/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.AdjoinBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.EndAttachment
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.OptimalBanister
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The original banister is not optimal

At the first term of a right-sequence that misses `a₀`, that term is a right star. The trajectory of
`a₀` then ends at that term. The trajectory theorem, the separation of optimal banisters, the
attachment parity lemma and the enlargement of the strip together show that the original banister is
not optimal.

## Main results

* `initial_banister_not_optimal`: the original banister is not `b₀`-optimal

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker, and the
staircase is strongly maximal. If `x[i]` is the first term of a right-sequence not adjacent
to `a₀` and it is a right star, then `a₀-R₀-b₀` is not `b₀`-optimal. -/
theorem initial_banister_not_optimal [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    (i : ℕ) (hi : i < x.length)
    (hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀)
    (hbad : ¬ G.Adj x[i] a₀)
    (hvstar : IsRightStar G A C B x[i]) :
    ¬ BOptimalBanister G A C B x a₀ R₀ b₀ := by
  have := Fintype.ofFinite V
  classical
  intro hopt
  let v : V := x[i]
  have hStair := hK.1.1
  have hS : StepConnected G A C B := hStair.stepConnected
  have hP : IsBanister G A C B a₀ R₀ b₀ := hStair.isBanister
  have haLeft : IsLeftStar G A C B a₀ := hP.isLeftStar
  have hbRight : IsRightStar G A C B b₀ := hP.isRightStar
  have hvRight : IsRightStar G A C B v := hvstar
  obtain ⟨a₁, ha₁⟩ := hS.nonempty.1
  obtain ⟨b₁, hb₁⟩ := hS.nonempty.2
  have ha_not_mem_x : a₀ ∉ x := by
    intro hax
    have haB := hx.1.2 a₀ hax
    exact haLeft.anticomplete b₁ (Or.inl hb₁) (haB b₁ hb₁)
  have ha_not_complete : ¬ VertexComplete G a₀ {z : V | z ∈ x} := fun hac =>
    hbad (hac v (by simp [v])).symm
  have hav : ¬ G.Adj a₀ v := fun h => hbad h.symm
  have htrajIndex : IsTrajectoryOfIndex G A x i [v] := by
    refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
    · simp [v, hi]
    · exact ⟨v, rfl, a₁, ha₁, hvRight.anticomplete a₁ (Or.inl ha₁)⟩
    · intro j hj
      simp only [List.length_singleton] at hj
      omega
  have htraj : IsTrajectoryOfVertex G A x a₀ [a₀, v] :=
    ⟨⟨haLeft.complete, ha_not_mem_x, ha_not_complete⟩,
      i, hi, [v], ⟨hav, fun k hk => (hprev k hk).symm⟩, htrajIndex, rfl⟩
  have h13 := trajectoryConclusion_of_optimal_banister
    G hG hK4 heven h1br A C B a₀ b₀ R₀ hK x hx b₀ hbRight
      a₀ R₀ hopt [v] htraj
  have hunique : ∀ z ∈ R₀, (VertexComplete G z {u : V | u ∈ [v]} ↔ z = b₀) := by
    rcases h13.2 with h | h
    · exact h
    · have hlen : 3 ≤ pathLength R₀ := hStair.three_le_length
      exact absurd h.1 (by omega : pathLength R₀ ≠ 1)
  have hvonly : ∀ z ∈ R₀, (G.Adj z v ↔ z = b₀) := fun z hz => by
    simpa [VertexComplete] using hunique z hz
  -- The right-sequence condition gives an earlier-born banister ending at `v`.
  have hvAntiA : VertexAnticomplete G v A := fun z hz => hvRight.anticomplete z (Or.inl hz)
  obtain ⟨r, Q, hQ, y, hyTake, hry⟩ := hx.2.2 i hi hvAntiA
  have hr_not_complete : ¬ VertexComplete G r {z : V | z ∈ x} := fun hrc =>
    hry (hrc y (List.mem_of_mem_take hyTake))
  obtain ⟨j, hj, hbirthR⟩ := exists_isBirth hQ.isLeftStar hr_not_complete
  have hbirthR' := hbirthR
  obtain ⟨-, -, j', hj', hj'eq, -, hbeforeR⟩ := hbirthR'
  have hj'j : j' = j := (List.Nodup.getElem_inj_iff hx.1.1).mp hj'eq
  subst j'
  have hbirthP : IsBirth G A C B x a₀ v :=
    ⟨haLeft, ha_not_complete, i, hi, rfl, hav, fun k hk => (hprev k hk).symm⟩
  obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hyTake
  have hki : k < i := by
    have hklen : k < (x.take i).length := hk
    simp only [List.length_take] at hklen
    omega
  have hjle : j ≤ k := by
    by_contra hjk
    have hrk := hbeforeR k (by omega)
    apply hry
    rw [← hky, List.getElem_take]
    exact hrk
  have hearlier : Earlier x x[j] v := ⟨j, i, hj, hi, rfl, rfl, lt_of_le_of_lt hjle hki⟩
  have hnolink := optimal_halves_not_linked hS.nonempty.1 hopt hQ hbirthR hbirthP hearlier
  have hdisj := banisters_disjoint_of_halves_not_linked hS.nonempty.1 hP hQ hnolink
  have haonly := left_end_sees_exactly_left_end hG heven hS hP hQ hav hvonly hnolink hdisj
  exact attached_banister_contradicts_maximality hK.1 hQ hdisj hvonly haonly hnolink

end PaperLib.PerfectGraph
