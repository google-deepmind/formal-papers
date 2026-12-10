/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.MaximalSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.ComplementStaircase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.AdjacentStars
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.CompleteVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.LeapAdjacencies
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.TwoBreaker.StarLeap
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No edge between two stars that miss `Q`

In the setting for a 2-breaker, no edge joins a left star and a right star that are both not
complete to `Q`. Such an edge forces `C` to be empty and gives adjacent vertices `a, b` in the
interior of the banister. These turn the antipath through `Q` into the banister of a larger
staircase in the complement, which contradicts strong maximality.

## Main results

* `vertexComplete_or_of_adj_stars`: one of the two stars is `Q`-complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- In the complement graph, the reversed antipath `q.reverse` is a banister for the enlarged
strip `(A ∪ {a}, ∅, B ∪ {b})`. -/
private theorem isBanister_compl_of_leap [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ u v a b : V} {R₀ q : List V} {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q)
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v)
    (hq : IsAntipathFrom G q u v) (hqQ : ∀ z ∈ interior q, z ∈ Q)
    (hav : ¬ G.Adj a v) (hbv : G.Adj b v) (hbu : ¬ G.Adj b u) (hau : G.Adj a u)
    (hqadj : ∀ w ∈ interior q, G.Adj a w ∧ G.Adj b w)
    (hanu : a ≠ u) (hanv : a ≠ v) (hbnu : b ≠ u) (hbnv : b ≠ v)
    (hqne : ∀ w ∈ q, a ≠ w ∧ b ≠ w) :
    IsBanister Gᶜ (A ∪ {a}) (∅ : Set V) (B ∪ {b}) v q.reverse u := by
  have := Fintype.ofFinite V
  classical
  have hqStrip : ∀ z ∈ q, z ∉ A ∪ B ∪ C := by
    intro z hz hzS
    by_cases hzu : z = u
    · exact hu.notMem (hzu ▸ hzS)
    by_cases hzv : z = v
    · exact hv.notMem (hzv ▸ hzS)
    exact h.not_mem_Q_of_mem_strip z hzS
      (hqQ z ((mem_interior_iff_of_pathFrom hq).mpr ⟨hz, hzu, hzv⟩))
  refine ⟨isPathFrom_reverse hq, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro z hz hznew
    have hzq : z ∈ q := List.mem_reverse.mp hz
    rcases hznew with ((hzA | hza) | (hzB | hzb)) | hz0
    · exact hqStrip z hzq (Or.inl (Or.inl hzA))
    · exact (hqne z hzq).1 hza.symm
    · exact hqStrip z hzq (Or.inl (Or.inr hzB))
    · exact (hqne z hzq).2 hzb.symm
    · exact Set.notMem_empty z hz0
  · rintro (((hvA | hva) | (hvB | hvb)) | hv0)
    · exact hv.notMem (Or.inl (Or.inl hvA))
    · exact hanv hva.symm
    · exact hv.notMem (Or.inl (Or.inr hvB))
    · exact hbnv hvb.symm
    · exact Set.notMem_empty v hv0
  · intro z hz
    rw [SimpleGraph.compl_adj]
    rcases hz with hzA | rfl
    · exact ⟨fun he => hv.notMem (Or.inl (Or.inl (he ▸ hzA))), hv.anticomplete z (Or.inl hzA)⟩
    · exact ⟨hanv.symm, fun hadj => hav hadj.symm⟩
  · rintro z ((hzB | rfl) | hz0) hadj
    · exact ((SimpleGraph.compl_adj G v z).mp hadj).2 (hv.complete z hzB)
    · exact ((SimpleGraph.compl_adj G v _).mp hadj).2 hbv.symm
    · exact Set.notMem_empty z hz0
  · rintro (((huA | hua) | (huB | hub)) | hu0)
    · exact hu.notMem (Or.inl (Or.inl huA))
    · exact hanu hua.symm
    · exact hu.notMem (Or.inl (Or.inr huB))
    · exact hbnu hub.symm
    · exact Set.notMem_empty u hu0
  · intro z hz
    rw [SimpleGraph.compl_adj]
    rcases hz with hzB | rfl
    · exact ⟨fun he => hu.notMem (Or.inl (Or.inr (he ▸ hzB))), hu.anticomplete z (Or.inl hzB)⟩
    · exact ⟨hbnu.symm, fun hadj => hbu hadj.symm⟩
  · rintro z ((hzA | rfl) | hz0) hadj
    · exact ((SimpleGraph.compl_adj G u z).mp hadj).2 (hu.complete z hzA)
    · exact ((SimpleGraph.compl_adj G u _).mp hadj).2 hau.symm
    · exact Set.notMem_empty z hz0
  · intro z hz w hw hadj
    have hzint : z ∈ interior q := mem_interior_reverse.mp hz
    have hzQ : z ∈ Q := hqQ z hzint
    rcases hw with ((hwA | rfl) | (hwB | rfl)) | hw0
    · exact ((SimpleGraph.compl_adj G z w).mp hadj).2
        (vertexComplete_of_mem_end_classes h w (Or.inl hwA) z hzQ).symm
    · exact ((SimpleGraph.compl_adj G z _).mp hadj).2 (hqadj z hzint).1.symm
    · exact ((SimpleGraph.compl_adj G z w).mp hadj).2
        (vertexComplete_of_mem_end_classes h w (Or.inr hwB) z hzQ).symm
    · exact ((SimpleGraph.compl_adj G z _).mp hadj).2 (hqadj z hzint).2.symm
    · exact Set.notMem_empty w hw0

/-- In the setting for a 2-breaker, if a left star `u` and a right star `v` are adjacent, then `u`
or `v` is complete to `Q`. -/
theorem vertexComplete_or_of_adj_stars [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} {Q : Set V}
    (h : TwoBreakerSetup G A C B a₀ R₀ b₀ Q) {u v : V} (huv : G.Adj u v)
    (hu : IsLeftStar G A C B u) (hv : IsRightStar G A C B v) :
    VertexComplete G u Q ∨ VertexComplete G v Q := by
  have := Fintype.ofFinite V
  classical
  by_contra hcon
  obtain ⟨hunc, hvnc⟩ := not_or.mp hcon
  have hC : C = ∅ := C_eq_empty_of_adj_stars h huv hu hv hunc hvnc
  obtain ⟨a, b, _, _, q, _, _, _, hq, hqQ, hqlen, haR, hbR, hab, hleap⟩ :=
    exists_leap_of_adj_stars h huv hu hv hunc hvnc
  obtain ⟨hav, hbv, hbu, hau, hqadj, hanu, hanv, hbnu, hbnv, hqne⟩ :=
    leap_adjacencies h hu hv hq hqlen hqQ haR hbR hleap
  have hSswap : StepConnected G B (∅ : Set V) A := by
    simpa [hC] using (TwoBreakerSetup.swap h).strip_stepConnected
  have hout : ∀ x ∈ interior R₀, x ∉ B ∪ A := fun x hxR hxBA =>
    h.banister_not_mem_strip x (interior_subset hxR)
      (hxBA.elim (fun hB => Or.inl (Or.inr hB)) (fun hA => Or.inl (Or.inl hA)))
  have hanti : ∀ x ∈ interior R₀, VertexAnticomplete G x (B ∪ A) := fun x hxR z hz hadj =>
    h.interior_anticomplete_strip hxR
      (hz.elim (fun hB => Or.inl (Or.inr hB)) (fun hA => Or.inl (Or.inl hA))) hadj
  have hSnew : StepConnected Gᶜ (A ∪ {a}) (∅ : Set V) (B ∪ {b}) :=
    stepConnected_compl_adjoin_pair G B A a b hSswap
      (hout a haR) (hout b hbR) hab (hanti a haR) (hanti b hbR)
  have hbannew := isBanister_compl_of_leap h hu hv hq hqQ hav hbv hbu hau hqadj
    hanu hanv hbnu hbnv hqne
  have hnew : IsStaircase Gᶜ (A ∪ {a}) (∅ : Set V) (B ∪ {b}) v q.reverse u :=
    ⟨hSnew, hbannew, by simpa [pathLength_reverse] using hqlen⟩
  apply no_compl_staircase h hC
  refine ⟨A ∪ {a}, ∅, B ∪ {b}, v, q.reverse, u, hnew, (Set.ssubset_iff_of_subset ?_).2
    ⟨a, Or.inl (Or.inl (Or.inr rfl)), h.banister_not_mem_strip a (interior_subset haR)⟩⟩
  rintro z ((hzA | hzB) | hzC)
  · exact Or.inl (Or.inl (Or.inl hzA))
  · exact Or.inl (Or.inr (Or.inl hzB))
  · exact (hC ▸ hzC).elim

end PaperLib.PerfectGraph
