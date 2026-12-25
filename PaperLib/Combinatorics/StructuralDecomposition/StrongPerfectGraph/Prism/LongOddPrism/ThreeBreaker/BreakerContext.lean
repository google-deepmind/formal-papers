/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.BreakerSetup
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ExtremalChoice
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.LeftEndAdjacent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Banister
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts

/-!
# The setting for a 3-breaker

This file fixes the hypotheses of the 3-breaker theorem together with a longest right-sequence `x`.
Let `X` be the set of its terms, and let `Y` be the set of vertices outside the strip that are
complete to `A ∪ X`. The set `X ∪ Y ∪ B` is one side of the skew partition that the theorem gives.

## Main definitions

* `ThreeBreakerContext`: the hypotheses with a longest right-sequence
* `breakerCompleteSet`: the set `Y`
* `breakerSide`: the set `X ∪ Y ∪ B`

## Main results

* `IsRightSequence.concat`: a right-sequence with one more term
* `ThreeBreakerContext.of_isThreeBreaker`: a 3-breaker gives this setting
* `ThreeBreakerContext.not_isRightSequence_concat`: the right-sequence `x` cannot be continued

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ v : V} {R₀ x : List V}

/-! ### Longer right-sequences -/

/-- If a statement about a term and the list of the terms before it holds for all terms of `x`, and
it holds for `v` and `x`, then it holds for all terms of `x ++ [v]`. -/
private theorem forall_getElem_concat {P : V → List V → Prop}
    (h : ∀ (i : ℕ) (hi : i < x.length), P x[i] (x.take i)) (hv : P v x) :
    ∀ (i : ℕ) (hi : i < (x ++ [v]).length), P (x ++ [v])[i] ((x ++ [v]).take i) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h' | rfl
  · simpa [List.getElem_append_left h', List.take_append_of_le_length h'.le] using h i h'
  · simpa using hv

/-- Let `v` be a vertex complete to `B` that is not a term of the right-sequence `x`. Suppose `v`
misses a term if it is complete to `A`, and `v` is the right end of a banister whose left end misses
a term if it is anticomplete to `A`. Then `x` followed by `v` is a right-sequence. -/
theorem IsRightSequence.concat (hx : IsRightSequence G A C B x) (hvx : v ∉ x)
    (hvB : VertexComplete G v B) (h₁ : VertexComplete G v A → ∃ y ∈ x, ¬ G.Adj v y)
    (h₂ : VertexAnticomplete G v A →
      ∃ (r : V) (R : List V), IsBanister G A C B r R v ∧ ∃ y ∈ x, ¬ G.Adj r y) :
    IsRightSequence G A C B (x ++ [v]) where
  nodup := List.concat_eq_append ▸ hx.nodup.concat hvx
  complete := List.forall_mem_append.mpr ⟨hx.complete, List.forall_mem_singleton.mpr hvB⟩
  exists_not_adj := forall_getElem_concat
    (P := fun u l => VertexComplete G u A → ∃ y ∈ l, ¬ G.Adj u y) hx.exists_not_adj h₁
  exists_isBanister := forall_getElem_concat (P := fun u l => VertexAnticomplete G u A →
    ∃ (r : V) (R : List V), IsBanister G A C B r R u ∧ ∃ y ∈ l, ¬ G.Adj r y)
    hx.exists_isBanister h₂

/-! ### The setting -/

/-- The setting for a 3-breaker: the common setting for breakers, no 2-breaker, and a nonempty
right-sequence `x` of maximum length. -/
structure ThreeBreakerContext (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (x : List V) : Prop extends BreakerSetup G A C B a₀ R₀ b₀, TwoBreakerFree G where
  /-- The list `x` is a right-sequence. -/
  isRightSequence : IsRightSequence G A C B x
  /-- No right-sequence is longer than `x`. -/
  maximal : ∀ y : List V, IsRightSequence G A C B y → y.length ≤ x.length
  /-- The right-sequence has a term. -/
  nonempty : x ≠ []

/-- The set `Y` of vertices outside the strip that are complete to `A` and to the terms of `x`. -/
@[expose] def breakerCompleteSet (G : SimpleGraph V) (A C B : Set V) (x : List V) : Set V :=
  {v : V | v ∉ A ∪ B ∪ C ∧ VertexComplete G v (A ∪ {v : V | v ∈ x})}

/-- The set `X ∪ (Y ∪ B)`, one side of the skew partition. Here `X` is the set of the terms of `x`,
and `Y` is `breakerCompleteSet G A C B x`. -/
@[expose] def breakerSide (G : SimpleGraph V) (A C B : Set V) (x : List V) : Set V :=
  {v : V | v ∈ x} ∪ (breakerCompleteSet G A C B x ∪ B)

/-- A vertex outside the strip and outside `X ∪ Y ∪ B` that is complete to `A` misses a term of
`x`. -/
theorem exists_not_adj_of_notMem_breakerSide (hv : v ∉ breakerSide G A C B x)
    (hvS : v ∉ A ∪ B ∪ C) (hvA : VertexComplete G v A) : ∃ y ∈ x, ¬ G.Adj v y := by
  by_contra h
  push Not at h
  exact hv (Or.inr (Or.inl ⟨hvS, Set.forall_mem_union.mpr ⟨hvA, h⟩⟩))

namespace ThreeBreakerContext

/-- Let `(A, C, B)` with the banister `a₀-R₀-b₀` be a strongly maximal staircase, and let `v` be a
vertex that forms a 3-breaker with it. Then `v` alone is a right-sequence, so there is a longest
nonempty right-sequence. -/
theorem of_isThreeBreaker [Finite V] (hG : TwoBreakerFree G)
    (hv : IsThreeBreaker G A C B a₀ R₀ b₀ v) :
    ∃ x : List V, ThreeBreakerContext G A C B a₀ b₀ R₀ x := by
  obtain ⟨hK, -, hvB, hvA, hvA'⟩ := hv
  have hnil : IsRightSequence G A C B [] := ⟨List.nodup_nil, by simp, by simp, by simp⟩
  have hsingle := hnil.concat List.not_mem_nil hvB (fun h => absurd h hvA) fun h => absurd h hvA'
  have := Fintype.ofFinite V
  obtain ⟨x, hx, hmax⟩ := exists_max_nat (IsRightSequence G A C B) List.length (Fintype.card V)
    (fun y hy => hy.nodup.length_le_card) ⟨_, hsingle⟩
  exact ⟨x, ⟨hK, hG.toOneBreakerFree⟩, hG.not_isTwoBreaker, hx, hmax,
    List.ne_nil_of_length_pos (hmax _ hsingle)⟩

variable (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)

include c

/-- The right-sequence of maximum length cannot be continued. -/
theorem not_isRightSequence_concat (v : V) : ¬ IsRightSequence G A C B (x ++ [v]) :=
  fun h => by simpa using c.maximal _ h

/-- Every term of the right-sequence is adjacent to `a₀`. -/
theorem adj_a₀ [Finite V] : ∀ v ∈ x, G.Adj v a₀ :=
  rightSequence_adj_left_end c.toTwoBreakerFree c.toStronglyMaximalStaircase
    c.isRightSequence

/-- The vertex `a₀` lies in `Y`. -/
theorem a₀_mem_breakerCompleteSet [Finite V] : a₀ ∈ breakerCompleteSet G A C B x :=
  ⟨c.isBanister.isLeftStar.notMem, Set.forall_mem_union.mpr
    ⟨c.isBanister.isLeftStar.complete, fun v hv => (c.adj_a₀ v hv).symm⟩⟩

/-- The set of terms is complete to `Y ∪ B`. -/
theorem isCompleteBetween :
    G.IsCompleteBetween {v | v ∈ x} (breakerCompleteSet G A C B x ∪ B) := by
  rintro v hv y (hy | hy)
  · exact (hy.2 v (Or.inr hv)).symm
  · exact c.isRightSequence.complete v hv y hy

/-- The vertex `b₀` is not in `X ∪ Y ∪ B`. -/
theorem b₀_notMem_breakerSide [Finite V] : b₀ ∉ breakerSide G A C B x := by
  obtain ⟨a, ha⟩ := c.stepConnected.left_nonempty
  rintro (hb | hb | hb)
  · exact (c.rightDiagonal (c.isRightSequence.complete _ hb) (c.adj_a₀ _ hb)).notMem
      (Or.inl c.isBanister.last_mem)
  · exact c.isBanister.isRightStar.anticomplete a (Or.inl ha) (hb.2 a (Or.inl ha))
  · exact c.isBanister.isRightStar.notMem (Or.inl (Or.inr hb))

/-- No vertex of `A ∪ C` lies in `X ∪ Y ∪ B`. -/
theorem notMem_breakerSide : ∀ v ∈ A ∪ C, v ∉ breakerSide G A C B x := by
  have hS : ∀ v ∈ A ∪ C, v ∈ A ∪ B ∪ C := fun v hv => hv.imp_left Or.inl
  rintro v hv (h | h | h)
  · exact c.stepConnected.notMem_of_vertexComplete_right (c.isRightSequence.complete v h) (hS v hv)
  · exact h.1 (hS v hv)
  · exact hv.elim (c.stepConnected.disjoint_left_right.notMem_of_mem_right h)
      (c.stepConnected.disjoint_right_middle.notMem_of_mem_left h)

/-- The set `A ∪ C` is connected. -/
theorem connectedSet_left_union_middle : ConnectedSet G (A ∪ C) :=
  c.stepConnected.swap.connectedSet_union_right_middle

/-- Every vertex of `Y ∪ B` has a neighbour in `A ∪ C`. -/
theorem exists_adj_left_or_middle {v : V} (hv : v ∈ breakerCompleteSet G A C B x ∪ B) :
    ∃ z ∈ A ∪ C, G.Adj v z := by
  rcases hv with hv | hv
  · obtain ⟨a, ha⟩ := c.stepConnected.left_nonempty
    exact ⟨a, Or.inl ha, hv.2 a (Or.inl ha)⟩
  · exact c.stepConnected.swap.exists_adj_right_or_middle v hv

end ThreeBreakerContext

end PaperLib.PerfectGraph
