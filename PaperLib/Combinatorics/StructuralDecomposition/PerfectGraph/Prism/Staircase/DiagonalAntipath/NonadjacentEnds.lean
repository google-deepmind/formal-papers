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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.AdjoinCrossedPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.CrossedPair
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Neither antipath end sees its banister end

If `q_k` has a neighbour in `A`, the crossed pair enlarges the strip, against maximality. The same
holds for `q₁` and `B` by symmetry. Otherwise the theorem on vertices outside a staircase makes the
two ends stars.

## Main results

* `leftDiagonal_swap`: left-diagonal under exchange
* `rightDiagonal_swap`: right-diagonal under exchange
* `stars_of_diagonal_antipath_of_nonadj_ends`: the ends are stars

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
private theorem staircaseVertices_swap (A C B : Set V) (R : List V) :
    staircaseVertices B C A R.reverse = staircaseVertices A C B R := by
  ext z
  simp only [staircaseVertices, Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse]
  tauto

/-- A vertex is left-diagonal for a staircase if and only if it is right-diagonal for the staircase
with the two ends exchanged. -/
theorem leftDiagonal_swap [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {b₀ v : V} {R₀ : List V} :
    LeftDiagonal G A C B R₀ b₀ v ↔
      RightDiagonal G B C A b₀ R₀.reverse v := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨hout, hc⟩
    exact ⟨by rwa [staircaseVertices_swap], hc⟩
  · rintro ⟨hout, hc⟩
    exact ⟨by rwa [staircaseVertices_swap] at hout, hc⟩

/-- A vertex is right-diagonal for a staircase if and only if it is left-diagonal for the staircase
with the two ends exchanged. -/
theorem rightDiagonal_swap [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {a₀ v : V} {R₀ : List V} :
    RightDiagonal G A C B a₀ R₀ v ↔
      LeftDiagonal G B C A R₀.reverse a₀ v := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨hout, hc⟩
    exact ⟨by rwa [staircaseVertices_swap], hc⟩
  · rintro ⟨hout, hc⟩
    exact ⟨by rwa [staircaseVertices_swap] at hout, hc⟩

/-- In the orientation where `qk` has an `A`-neighbour, the crossed pair enlarges the
strongly maximal staircase. -/
private theorem oriented_contra [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (h2breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' : V)
      (Q' : Set V), IsTwoBreaker G A' C' B' a₀' R₀' b₀' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqa₀ : ¬ G.Adj q₁ a₀) (hqkb₀ : ¬ G.Adj qk b₀)
    (aneigh : V) (haneighA : aneigh ∈ A) (hqkaneigh : G.Adj qk aneigh) : False := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a₁, ha₁A, b₁, hb₁B, hqka₁, hq₁b₁, ha₁b₁, hqshape,
      hq₁int, hqkint⟩ :=
    exists_crossed_pair_of_adj_A G hG hprism h2breaker
      A C B a₀ b₀ R₀ hK q q₁ qk hq hqint hq₁ hqk hqa₀ hqkb₀
      aneigh haneighA hqkaneigh
  have hne : q₁ ≠ qk := endpoint_ne hq₁ hqk
  have hqnon : ¬ G.Adj q₁ qk := by
    have hc : Gᶜ.Adj q₁ qk := by
      have h := path_adj_succ hq.1 (i := 0) (by
        rw [hqshape]
        simp)
      simpa [hqshape] using h
    exact ((G.compl_adj q₁ qk).1 hc).2
  have hnew := isStaircase_adjoin_crossed_pair
    G A C B a₀ b₀ R₀ qk q₁ a₁ b₁ hK.1.1
      hqk.1.1 hq₁.1.1 hne.symm (fun h => hqnon h.symm)
      (fun b hb => hqk.1.2 b (Or.inl hb))
      (fun a ha => hq₁.1.2 a (Or.inl ha))
      ha₁A hb₁B hqka₁ hq₁b₁ ha₁b₁
      (hqk.1.2 a₀ (Or.inr rfl)) hqkb₀ hqa₀
      (hq₁.1.2 b₀ (Or.inr rfl)) hqkint hq₁int
  apply hK.1.2
  refine ⟨A ∪ {qk}, C, B ∪ {q₁}, a₀, R₀, b₀, hnew,
    Set.subset_union_left, Set.subset_union_left, Set.Subset.rfl, ?_⟩
  constructor
  · intro z hz
    rcases hz with (hzA | hzB) | hzC
    · exact Or.inl (Or.inl (Or.inl hzA))
    · exact Or.inl (Or.inr (Or.inl hzB))
    · exact Or.inr hzC
  · intro hback
    have hqknew : qk ∈ (A ∪ {qk}) ∪ (B ∪ {q₁}) ∪ C :=
      Or.inl (Or.inl (Or.inr rfl))
    exact hqk.1.1 (Or.inr (hback hqknew))

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be strongly maximal, and let `q₁-⋯-q_k` be an antipath whose interior vertices are
left-diagonal and right-diagonal, with `q₁` left-diagonal and not right-diagonal and `q_k`
right-diagonal and not left-diagonal. If `q₁` misses `a₀` and `q_k` misses `b₀`, then `q₁` is a left
star and `q_k` is a right star. -/
theorem stars_of_diagonal_antipath_of_nonadj_ends [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    (h2breaker : ¬ ∃ (A' C' B' : Set V) (a₀' : V) (R₀' : List V) (b₀' : V)
      (Q' : Set V), IsTwoBreaker G A' C' B' a₀' R₀' b₀' Q')
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqa₀ : ¬ G.Adj q₁ a₀) (hqkb₀ : ¬ G.Adj qk b₀) :
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  have := Fintype.ofFinite V
  classical
  by_cases hkA : ∃ a ∈ A, G.Adj qk a
  · obtain ⟨a, haA, hka⟩ := hkA
    exact (oriented_contra G hG hprism h2breaker A C B a₀ b₀ R₀ hK
      q q₁ qk hq hqint hq₁ hqk hqa₀ hqkb₀ a haA hka).elim
  push Not at hkA
  by_cases h₁B : ∃ b ∈ B, G.Adj q₁ b
  · obtain ⟨b, hbB, h₁b⟩ := h₁B
    have hKswap :=
      stronglyMaximalStaircase_swap.mp
          hK
    have hqrev : IsAntipathFrom G q.reverse qk q₁ :=
      isPathFrom_reverse hq
    have hqintSwap : ∀ w ∈ interior q.reverse,
        LeftDiagonal G B C A R₀.reverse a₀ w ∧
          RightDiagonal G B C A b₀ R₀.reverse w := by
      intro w hw
      have ho := hqint w (mem_interior_reverse.mp hw)
      exact ⟨rightDiagonal_swap.mp ho.2, leftDiagonal_swap.mp ho.1⟩
    have hqkSwap : LeftDiagonal G B C A R₀.reverse a₀ qk ∧
        ¬ RightDiagonal G B C A b₀ R₀.reverse qk :=
      ⟨rightDiagonal_swap.mp hqk.1, fun h => hqk.2 (leftDiagonal_swap.mpr h)⟩
    have hq₁Swap : RightDiagonal G B C A b₀ R₀.reverse q₁ ∧
        ¬ LeftDiagonal G B C A R₀.reverse a₀ q₁ :=
      ⟨leftDiagonal_swap.mp hq₁.1, fun h => hq₁.2 (rightDiagonal_swap.mpr h)⟩
    exact (oriented_contra G hG hprism h2breaker B C A b₀ a₀ R₀.reverse hKswap
      q.reverse qk q₁ hqrev hqintSwap hqkSwap hq₁Swap hqkb₀ hqa₀
      b hbB h₁b).elim
  push Not at h₁B
  have hleft : IsLeftStar G A C B q₁ := by
    obtain ⟨j, hj, -⟩ := existsUnique_staircase_vertex_case G hG hK4 hprism
      hbreaker A C B a₀ b₀ R₀ hK.1 q₁ hq₁.1.1
    fin_cases j
    · rcases hj.2.1 with h | hnA
      · exact h
      · exact (hnA (fun a ha => hq₁.1.2 a (Or.inl ha))).elim
    · obtain ⟨b, hbB, hqb⟩ := hj.1.exists_adj_right
      exact (h₁B b hbB hqb).elim
    · rcases hj with h | h
      · exact h.1
      · obtain ⟨b, hbB⟩ := hK.1.1.stepConnected.nonempty.2
        exact (h₁B b hbB (h.1.complete b hbB)).elim
  have hright : IsRightStar G A C B qk := by
    obtain ⟨j, hj, -⟩ := existsUnique_staircase_vertex_case G hG hK4 hprism
      hbreaker A C B a₀ b₀ R₀ hK.1 qk hqk.1.1
    fin_cases j
    · rcases hj.2.2 with h | hnB
      · exact h
      · exact (hnB (fun b hb => hqk.1.2 b (Or.inl hb))).elim
    · obtain ⟨a, haA, hqa⟩ := hj.1.exists_adj_left
      exact (hkA a haA hqa).elim
    · rcases hj with h | h
      · obtain ⟨a, haA⟩ := hK.1.1.stepConnected.nonempty.1
        exact (hkA a haA (h.1.complete a haA)).elim
      · exact h.1
  exact ⟨hleft, hright⟩

end PaperLib.PerfectGraph
