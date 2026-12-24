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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.VertexClassification.VertexCases
import Mathlib.Tactic.TypeStar

/-!
# Classifying the vertices outside a staircase

Let `(A, C, B)` with banister `a₀-R₀-b₀` be a strongly maximal staircase in a Berge graph `H`. Let
`A₀` be the left-stars, `B₀` the right-stars, `N` the `(A ∪ B)`-complete vertices, and `H₀` the
remaining vertices outside the strip. Let `M` be the union of the components of `H₀` with no
attachment in the strip and `D` the union of the others. Suppose `H` has no appearance of `K₄`, no
even prism, no 1-breaker and no 3-breaker. This file shows that `A₀`, `B₀` and `N` are pairwise
disjoint and disjoint from the strip, that every `A`-complete vertex is in `A₀ ∪ N` and every
`B`-complete vertex in `B₀ ∪ N`, that every major vertex outside the strip is `A`-complete or
`B`-complete, and that the vertices of `H₀` are none of these. The interior of the banister lies in
`H₀`.

## Main results

* `vertex_classes_of_stronglyMaximalStaircase`: the classification

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- No vertex of a step-connected strip is complete to `A`. A vertex `v` of `A` is not adjacent to
itself. Any other vertex `v` lies on a step `a₁-R₁-b₁`, `a₂-R₂-b₂`. If `v` is on `R₁`, its only
possible neighbour `a₂` on `R₂` forces `v = a₁ ∈ A` or `v = b₁`, and then `a₂ = b₂` lies in `A` and
in `B`. The case of `R₂` is the same. -/
private theorem not_vertexComplete_left_of_mem {V : Type*} {H : SimpleGraph V} {A C B : Set V}
    (hsc : StepConnected H A C B) {v : V} (hv : v ∈ A ∪ B ∪ C) : ¬ VertexComplete H v A := by
  intro hcomp
  by_cases hvA : v ∈ A
  · exact H.irrefl (hcomp v hvA)
  obtain ⟨⟨hAB, -, -⟩, -, -, hstep, -⟩ := hsc
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, ⟨hr1, hr2, -, hadj⟩, hmem⟩ := hstep v hv
  have ha₁mem : a₁ ∈ R₁ := List.mem_of_mem_head? hr1.isPathFrom.2.1
  have ha₂mem : a₂ ∈ R₂ := List.mem_of_mem_head? hr2.isPathFrom.2.1
  rcases hmem with h | h
  · rcases (hadj v h a₂ ha₂mem).mp (hcomp a₂ hr2.left_mem) with ⟨he, -⟩ | ⟨-, he⟩
    · exact hvA (by rw [he]; exact hr1.left_mem)
    · exact Set.disjoint_left.mp hAB hr2.left_mem (by rw [he]; exact hr2.right_mem)
  · rcases (hadj a₁ ha₁mem v h).mp (hcomp a₁ hr1.left_mem).symm with ⟨-, he⟩ | ⟨he, -⟩
    · exact hvA (by rw [he]; exact hr2.left_mem)
    · exact Set.disjoint_left.mp hAB hr1.left_mem (by rw [he]; exact hr1.right_mem)

/-- A vertex that is major for a staircase is not minor for it. A major vertex has neighbours in
`A`, in `B` and on `R₀`, while a minor vertex has all its neighbours in the staircase inside one of
`R₀`, `V(S)`, `A ∪ {a₀}` or `B ∪ {b₀}`. -/
private theorem not_minor_of_major {V : Type*} {H : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ v : V} {R₀ : List V} (hban : IsBanister H A C B a₀ R₀ b₀) (hAB : Disjoint A B)
    (hmaj : MajorForStaircase H A C B R₀ v) : ¬ MinorForStaircase H A C B a₀ R₀ b₀ v := by
  intro hmin
  obtain ⟨-, ⟨x, hxA, hax⟩, ⟨y, hyB, hay⟩, ⟨z, hzR, haz⟩⟩ := hmaj
  have hxnb : x ∈ H.neighborSet v ∩ staircaseVertices A C B R₀ :=
    ⟨hax, Or.inr (Or.inl (Or.inl hxA))⟩
  have hynb : y ∈ H.neighborSet v ∩ staircaseVertices A C B R₀ :=
    ⟨hay, Or.inr (Or.inl (Or.inr hyB))⟩
  have hznb : z ∈ H.neighborSet v ∩ staircaseVertices A C B R₀ :=
    ⟨haz, Or.inl hzR⟩
  rcases hmin.2 with h | h | h | h
  · exact hban.notMem z hzR (h hznb)
  · exact hban.notMem x (h hxnb) (Or.inl (Or.inl hxA))
  · rcases h hynb with hyA | hya0
    · exact Set.disjoint_left.mp hAB hyA hyB
    · exact hban.isLeftStar.notMem
        (Or.inl (Or.inr ((Set.mem_singleton_iff.mp hya0) ▸ hyB)))
  · rcases h hxnb with hxB | hxb0
    · exact Set.disjoint_left.mp hAB hxA hxB
    · exact hban.isRightStar.notMem
        (Or.inl (Or.inl ((Set.mem_singleton_iff.mp hxb0) ▸ hxA)))

/-- Let `H` and the strongly maximal staircase be as in
`vertex_classes_of_stronglyMaximalStaircase`. A vertex complete to `B` is a right-star or is
complete to `A ∪ B`. Such a vertex is not in the staircase, so it falls in one of the cases of
`staircase_vertex_cases`. A major vertex complete to `B` that is not complete to `A` would give a
3-breaker. -/
private theorem isRightStar_or_complete_of_vertexComplete_right {V : Type*} [Finite V]
    {H : SimpleGraph V} (hBerge : IsBerge H) (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker H A' C' B' F Q)
    (h3breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
      IsThreeBreaker H A' C' B' a₀' R₀' b₀' x)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀) {v : V}
    (hcomp : VertexComplete H v B) :
    IsRightStar H A C B v ∨ VertexComplete H v (A ∪ B) := by
  have hmaxst : MaximalStaircase H A C B a₀ R₀ b₀ := hstairs.1
  have hban : IsBanister H A C B a₀ R₀ b₀ := hmaxst.1.isBanister
  obtain ⟨-, ⟨-, ⟨bw, hbw⟩⟩, -, -, -⟩ := hmaxst.1.stepConnected
  by_cases hvb : v = b₀
  · subst hvb
    exact Or.inl hban.isRightStar
  -- `a₀` and the interior of `R₀` are anticomplete to `B`, and no vertex of the strip is
  -- complete to `B`, so `v` is not in the staircase
  have hvK : v ∉ staircaseVertices A C B R₀ := by
    rintro (hR | hV)
    · by_cases hva : v = a₀
      · subst hva
        exact hban.isLeftStar.anticomplete bw (Or.inl hbw) (hcomp bw hbw)
      · have hint : v ∈ interior R₀ :=
          (mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hR, hva, hvb⟩
        exact hban.interior_anticomplete hint (Or.inl (Or.inr hbw)) (hcomp bw hbw)
    · exact not_vertexComplete_left_of_mem (stepConnected_swap hmaxst.1.stepConnected)
        (by rw [union3_comm B A C]; exact hV) hcomp
  rcases staircase_vertex_cases H hBerge hK4 heven h1breaker A C B a₀ b₀ R₀ hmaxst v hvK with
    ⟨-, -, hs2⟩ | ⟨hmaj, -⟩ | (⟨hstar, -⟩ | ⟨hstar, -⟩)
  · rcases hs2 with hstar | hnc
    · exact Or.inl hstar
    · exact absurd hcomp hnc
  · right
    by_contra hnN
    have hnA : ¬ VertexComplete H v A := fun hA =>
      hnN fun x hx => hx.elim (hA x) (hcomp x)
    have hnAanti : ¬ VertexAnticomplete H v A := by
      intro hanti
      obtain ⟨y, hyA, hadjy⟩ := hmaj.exists_adj_left
      exact hanti y hyA hadjy
    exact h3breaker ⟨A, C, B, a₀, R₀, b₀, v, hstairs, hvK, hcomp, hnA, hnAanti⟩
  · exact (hstar.anticomplete bw (Or.inl hbw) (hcomp bw hbw)).elim
  · exact Or.inl hstar

/-- Let `H` be Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 3-breaker, and
let `(A, C, B)` with banister `a₀-R₀-b₀` be a strongly maximal staircase. Then the left-stars, the
right-stars and the `(A ∪ B)`-complete vertices form three pairwise disjoint sets disjoint from the
strip. Every `A`-complete vertex is a left-star or `(A ∪ B)`-complete, and the same holds for `B`
with right-stars. Every major vertex outside the strip is `A`-complete or `B`-complete. No vertex of
the rest `H₀` is `A`-complete, `B`-complete, a star or major, and the interior of `R₀` lies in `H₀`.
-/
theorem vertex_classes_of_stronglyMaximalStaircase
    {V : Type*} [Finite V]
    (H : SimpleGraph V) (hBerge : IsBerge H)
    (hK4 : ¬ Appears H (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism H s t R₁ R₂ R₃)
    (h1breaker : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker H A' C' B' F Q)
    (h3breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' x : V),
      IsThreeBreaker H A' C' B' a₀' R₀' b₀' x)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hstairs : StronglyMaximalStaircase H A C B a₀ R₀ b₀) :
    let VS : Set V := A ∪ B ∪ C
    let A₀ : Set V := {v : V | IsLeftStar H A C B v}
    let B₀ : Set V := {v : V | IsRightStar H A C B v}
    let N : Set V := {v : V | VertexComplete H v (A ∪ B)}
    let H₀ : Set V := Set.univ \ (VS ∪ A₀ ∪ B₀ ∪ N)
    (Disjoint A₀ B₀ ∧ Disjoint A₀ N ∧ Disjoint B₀ N) ∧
    (Disjoint A₀ VS ∧ Disjoint B₀ VS ∧ Disjoint N VS) ∧
    (∀ v : V, VertexComplete H v A → v ∈ A₀ ∪ N) ∧
    (∀ v : V, VertexComplete H v B → v ∈ B₀ ∪ N) ∧
    (∀ v : V, v ∉ VS → MajorForStaircase H A C B R₀ v →
      VertexComplete H v A ∨ VertexComplete H v B) ∧
    (∀ v ∈ H₀, ¬ VertexComplete H v A ∧ ¬ VertexComplete H v B ∧
      ¬ IsLeftStar H A C B v ∧ ¬ IsRightStar H A C B v ∧
      ¬ MajorForStaircase H A C B R₀ v) ∧
    {v : V | v ∈ interior R₀} ⊆ H₀ := by
  classical
  intro VS A₀ B₀ N H₀
  -- the staircase data
  have hmaxst : MaximalStaircase H A C B a₀ R₀ b₀ := hstairs.1
  have hsc : StepConnected H A C B := hstairs.1.1.stepConnected
  have hban : IsBanister H A C B a₀ R₀ b₀ := hstairs.1.1.isBanister
  obtain ⟨⟨hAB, -, -⟩, ⟨⟨aw, haw⟩, ⟨bw, hbw⟩⟩, -, -, -⟩ := hsc
  -- Stars are never complete to the far side of the strip.
  have hRightStarNotA : ∀ v : V, IsRightStar H A C B v → ¬ VertexComplete H v A :=
    fun v h hc => h.anticomplete aw (Or.inl haw) (hc aw haw)
  have hLeftStarNotB : ∀ v : V, IsLeftStar H A C B v → ¬ VertexComplete H v B :=
    fun v h hc => h.anticomplete bw (Or.inl hbw) (hc bw hbw)
  -- No vertex of `V(S)` is `A`-complete or `B`-complete.
  have hVSnotA : ∀ v : V, v ∈ A ∪ B ∪ C → ¬ VertexComplete H v A := fun v hv =>
    not_vertexComplete_left_of_mem hmaxst.1.stepConnected hv
  -- every `B`-complete vertex is in `B₀ ∪ N`, and by symmetry every `A`-complete vertex is in
  -- `A₀ ∪ N`
  have hBcomp : ∀ v : V, VertexComplete H v B → v ∈ B₀ ∪ N := fun v hcomp =>
    isRightStar_or_complete_of_vertexComplete_right hBerge hK4 heven h1breaker h3breaker hstairs
      hcomp
  have hAcomp : ∀ v : V, VertexComplete H v A → v ∈ A₀ ∪ N := by
    intro v hcomp
    rcases isRightStar_or_complete_of_vertexComplete_right hBerge hK4 heven h1breaker h3breaker
      (stronglyMaximalStaircase_swap.mp hstairs) hcomp with h | h
    · exact Or.inl (isLeftStar_swap.mpr h)
    · exact Or.inr (by rwa [Set.union_comm] at h)
  -- major vertices outside `V(S)` are `A`- or `B`-complete
  have hmajorComplete : ∀ v : V, v ∉ VS → MajorForStaircase H A C B R₀ v →
      VertexComplete H v A ∨ VertexComplete H v B := by
    intro v _ hmaj
    rcases staircase_vertex_cases H hBerge hK4 heven h1breaker A C B a₀ b₀ R₀ hstairs.1 v
        hmaj.notMem
      with ⟨hmin, -⟩ | ⟨-, hd⟩ | (⟨hstar, -⟩ | ⟨hstar, -⟩)
    · exact absurd hmin (not_minor_of_major hban hAB hmaj)
    · rcases hd with hL | hR | hCn
      · exact Or.inl fun x hx => hL.2 x (Or.inl hx)
      · exact Or.inr fun x hx => hR.2 x (Or.inl hx)
      · exact Or.inl fun x hx => hCn.complete x (Or.inl hx)
    · exact Or.inl hstar.complete
    · exact Or.inr hstar.complete
  -- assembling the seven conclusions
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, hAcomp, hBcomp, hmajorComplete, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun v hvA₀ hvB₀ => hRightStarNotA v hvB₀ hvA₀.complete
  · exact Set.disjoint_left.mpr fun v hvA₀ hvN =>
      hLeftStarNotB v hvA₀ (fun x hx => hvN x (Or.inr hx))
  · exact Set.disjoint_left.mpr fun v hvB₀ hvN =>
      hRightStarNotA v hvB₀ (fun x hx => hvN x (Or.inl hx))
  · exact Set.disjoint_left.mpr fun v hv => hv.notMem
  · exact Set.disjoint_left.mpr fun v hv => hv.notMem
  · refine Set.disjoint_left.mpr ?_
    intro v hvN hvVS
    exact hVSnotA v hvVS (fun x hx => hvN x (Or.inl hx))
  · -- nothing in `H₀` is complete to `A` or to `B`, a star, or major
    intro v hv
    have hv2 : v ∉ VS ∪ A₀ ∪ B₀ ∪ N := hv.2
    have hvVS : v ∉ VS := fun h => hv2 (Or.inl (Or.inl (Or.inl h)))
    have hvA₀ : v ∉ A₀ := fun h => hv2 (Or.inl (Or.inl (Or.inr h)))
    have hvB₀ : v ∉ B₀ := fun h => hv2 (Or.inl (Or.inr h))
    have hvN : v ∉ N := fun h => hv2 (Or.inr h)
    refine ⟨fun hc => (hAcomp v hc).elim hvA₀ hvN, fun hc => (hBcomp v hc).elim hvB₀ hvN, hvA₀,
      hvB₀, fun hmaj => ?_⟩
    rcases hmajorComplete v hvVS hmaj with hc | hc
    · exact (hAcomp v hc).elim hvA₀ hvN
    · exact (hBcomp v hc).elim hvB₀ hvN
  · -- the interior of the banister lies in `H₀`
    intro v hv
    have hvR : v ∈ R₀ := interior_subset hv
    have hanti : VertexAnticomplete H v (A ∪ B ∪ C) := hban.interior_anticomplete hv
    refine ⟨trivial, ?_⟩
    rintro (((hc | hc) | hc) | hc)
    · exact hban.notMem v hvR hc
    · exact hanti aw (Or.inl (Or.inl haw)) (hc.complete aw haw)
    · exact hanti bw (Or.inl (Or.inr hbw)) (hc.complete bw hbw)
    · exact hanti aw (Or.inl (Or.inl haw)) (hc aw (Or.inl haw))

end PaperLib.PerfectGraph
