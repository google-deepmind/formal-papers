/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.MinimalSegment
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.NoShortPath
import Mathlib.Tactic.TypeStar

/-!
# An odd path from the next term

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. Since
`x_{t+1}` has a neighbour in `A_t`, there is a path `R` from `x_{t+1}` through `A_t` to a
`Y`-complete vertex `r`, with no other `Y`-complete vertex. This file shows that `R` has odd length.
A path of length two is excluded separately.

## Main results

* `odd_pathLength_from_next_term`: the path is odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`.
Suppose `x_{t+1}` is not `Y`-complete. Let `R` be a path from `x_{t+1}` to a `Y`-complete vertex
`r`, with all other vertices in `A_t` and no `Y`-complete vertex other than `r`. Then `R` has odd
length. -/
theorem odd_pathLength_from_next_term [Finite V] {G : SimpleGraph V} (hG : InF8 G) {C : List V} {Y
    : Set V}
    {z : V} {x : ℕ → V} {T : List V}
    (hT : IsTail G C Y z (x 0) (x 1) T) {y : V} {R : List V} (hTshape : T = z :: y :: R)
    {A₀ : Set V} (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1}) {t : ℕ}
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    {u : List V} (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    (hxt1 : ¬ VertexComplete G (x (t + 1)) Y)
    {Rp : List V} {r : V} (hRp : IsPathFrom G Rp (x (t + 1)) r)
    (hRsub : ∀ v ∈ Rp, v ≠ x (t + 1) → v ∈ wheelSystemA G z A₀ x t)
    (hr : VertexComplete G r Y)
    (hRnc : ∀ v ∈ Rp, v ≠ r → ¬ VertexComplete G v Y) :
    Odd (pathLength Rp) := by
  classical
  have hcons :=
    wheel_system_tail_facts
      hT hTshape hA₀ hhub hu
  obtain ⟨-, -, -, -, -, hzA, hAnoX, -, -, hXanti, -, -, -, hqYy, -, hzXq,
    hzYy, -, -, hAY, -, -, -, -⟩ := hcons
  have hzq : G.Adj z (x (t + 1)) := hzXq _ (Or.inr rfl)
  have hqzne : x (t + 1) ≠ z := hzq.ne.symm
  have hqrne : x (t + 1) ≠ r := by
    intro hqr
    apply hxt1
    rwa [hqr]
  have hrRp : r ∈ Rp := mem_of_getLast?_eq_some hRp.2.2
  have hrA : r ∈ wheelSystemA G z A₀ x t := hRsub r hrRp hqrne.symm
  have hzr : ¬ G.Adj z r := hzA r hrA
  have hzNotRp : z ∉ Rp := by
    intro hzRp
    have hzA' : z ∈ wheelSystemA G z A₀ x t := hRsub z hzRp hqzne.symm
    exact hAnoX z hzA' (fun w hw => hzXq w (Or.inl hw))
  have hzpath : IsPathFrom G [z] z z := by
    simp [IsPathFrom, IsPathList]
  have hcross : ∀ zz ∈ [z], ∀ w ∈ Rp,
      (G.Adj zz w ↔ (zz = z ∧ w = x (t + 1))) := by
    intro zz hzz w hw
    simp only [List.mem_singleton] at hzz
    subst zz
    constructor
    · intro hzw
      by_cases hwq : w = x (t + 1)
      · exact ⟨rfl, hwq⟩
      · exact (hzA w (hRsub w hw hwq) hzw).elim
    · rintro ⟨-, rfl⟩
      exact hzq
  have hZR : IsPathFrom G (z :: Rp) z r := by
    simpa using glue_path hzpath hRp (by simpa using hzNotRp) hcross
  have hlenZR : pathLength (z :: Rp) = pathLength Rp + 1 := by
    rw [pathLength_cons, length_eq_pathLength_add_one hRp.1]
  have hYanti : AnticonnectedSet G Y :=
    wheel_hub_anticonnected (tail_isWheel hT)
  have hYP : Y ⊆ {v : V | v ∈ z :: Rp}ᶜ := by
    intro w hwY hwP
    simp only [List.mem_cons] at hwP
    rcases hwP with rfl | hwRp
    · exact G.irrefl (hzYy _ (Or.inl hwY))
    · by_cases hwq : w = x (t + 1)
      · subst w
        exact hqYy (Or.inl hwY)
      · exact (Set.disjoint_left.mp hAY) (hRsub w hwRp hwq) hwY
  have hYuniq : ∀ w ∈ z :: Rp, VertexComplete G w Y → w = z ∨ w = r := by
    intro w hwP hwc
    simp only [List.mem_cons] at hwP
    rcases hwP with rfl | hwRp
    · exact Or.inl rfl
    · by_cases hwr : w = r
      · exact Or.inr hwr
      · exact (hRnc w hwRp hwr hwc).elim
  by_contra hnotOdd
  have hevenRp : Even (pathLength Rp) := Nat.not_odd_iff_even.mp hnotOdd
  have hoddZR : Odd (pathLength (z :: Rp)) := by
    rw [hlenZR, Nat.odd_iff]
    have hmod := Nat.even_iff.mp hevenRp
    omega
  have ⟨⟨⟨hF5, _⟩, _⟩, _⟩ := hG
  rcases complete_edge_or_short_of_odd_path G hF5
      (z :: Rp) z r hZR hoddZR Y hYP hYanti
      (fun w hw => hzYy w (Or.inl hw)) hr with hedge | hthree
  · obtain ⟨a, haP, b, hbP, hab, haY, hbY⟩ := hedge
    rcases hYuniq a haP haY with rfl | rfl <;>
      rcases hYuniq b hbP hbY with rfl | rfl
    · exact G.irrefl hab
    · exact hzr hab
    · exact hzr hab.symm
    · exact G.irrefl hab
  · obtain ⟨hthree, -⟩ := hthree
    have hnotTwo :=
      pathLength_ne_two_from_next_term
        hG hT hTshape hA₀ hhub hcon hu hxt1 hRp hRsub hr hRnc
    apply hnotTwo
    omega

end PaperLib.PerfectGraph
