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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.TailNeighbour.BasicFacts
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar

/-!
# No path of length two from the next term

Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`. A path
from `x_{t+1}` through `A_t` to a `Y`-complete vertex, with no other `Y`-complete vertex, cannot
have length two.

## Main results

* `pathLength_ne_two_from_next_term`: the path does not have length two

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- A vertex not complete to a set `S` has a non-neighbour in `S`. -/
private theorem exists_not_adj_of_not_complete {V : Type*} {G : SimpleGraph V}
    {v : V} {S : Set V} (h : ¬ VertexComplete G v S) : ∃ w ∈ S, ¬ G.Adj v w := by
  by_contra hex
  apply h
  intro w hw
  by_contra hvw
  exact hex ⟨w, hw, hvw⟩

/-- An antipath between `q` and `a` with interior in `Y` has odd length when `z` is complete to `Y`
and adjacent to `q` but misses `a, r`, while `r` is complete to `Y` and adjacent to `a` but misses
`q`. -/
private theorem exists_odd_antipath_in_hub {V : Type*} {G : SimpleGraph V}
    (hBerge : IsBerge G) {Y : Set V} (hYanti : AnticonnectedSet G Y)
    {q a z r : V} (hqa : G.Adj q a) (har : G.Adj a r) (hqr : ¬ G.Adj q r) (hqrne : q ≠ r)
    (hza : z ≠ a) (hzrne : z ≠ r) (hzr : ¬ G.Adj z r) (haz : ¬ G.Adj a z)
    (hzq : G.Adj z q) (hqnotY : q ∉ Y) (hanotY : a ∉ Y)
    (hzY : VertexComplete G z Y) (hrY : VertexComplete G r Y)
    (hqY : ¬ VertexComplete G q Y) (haNotY : ¬ VertexComplete G a Y) :
    ∃ LY : List V, IsPathFrom Gᶜ LY q a ∧ (∀ w ∈ interior LY, w ∈ Y) ∧ Odd (pathLength LY) := by
  have hznY : z ∉ Y := fun h => G.irrefl (hzY z h)
  have hrnY : r ∉ Y := fun h => G.irrefl (hrY r h)
  obtain ⟨LY, hLY, hLYint⟩ :=
    exists_antipath_interior_in hYanti hqnotY hanotY
      (exists_not_adj_of_not_complete hqY) (exists_not_adj_of_not_complete haNotY)
  have hZR : IsPathFrom Gᶜ [z, r] z r :=
    ⟨isPathList_pair ((G.compl_adj z r).mpr ⟨hzrne, hzr⟩), by simp, by simp⟩
  have hznotLY : z ∉ LY := fun hzLY =>
    hznY (hLYint z ((mem_interior_iff_of_pathFrom hLY).mpr ⟨hzLY, hzq.ne, hza⟩))
  have hrnotLY : r ∉ LY := fun hrLY =>
    hrnY (hLYint r ((mem_interior_iff_of_pathFrom hLY).mpr ⟨hrLY, hqrne.symm, har.ne.symm⟩))
  have hdisj : ∀ w ∈ LY, w ∉ [z, r] := by
    intro w hw hwr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwr
    rcases hwr with rfl | rfl
    · exact hznotLY hw
    · exact hrnotLY hw
  have hcross : ∀ w ∈ LY, ∀ v ∈ [z, r],
      (Gᶜ.Adj w v ↔ (w = a ∧ v = z) ∨ (w = q ∧ v = r)) := by
    intro w hw v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | hv
    · subst v
      constructor
      · intro hwz
        by_cases hwa : w = a
        · exact Or.inl ⟨hwa, rfl⟩
        by_cases hwq : w = q
        · subst w; exact (((G.compl_adj _ _).mp hwz).2 hzq.symm).elim
        · have hwY : w ∈ Y := hLYint w ((mem_interior_iff_of_pathFrom hLY).mpr ⟨hw, hwq, hwa⟩)
          exact (((G.compl_adj _ _).mp hwz).2 (hzY w hwY).symm).elim
      · rintro (⟨hwa, -⟩ | ⟨-, hzr'⟩)
        · subst w; exact (G.compl_adj a z).mpr ⟨hza.symm, haz⟩
        · exact (hzrne hzr').elim
    · subst v
      constructor
      · intro hwr
        by_cases hwa : w = a
        · subst w; exact (((G.compl_adj _ _).mp hwr).2 har).elim
        by_cases hwq : w = q
        · exact Or.inr ⟨hwq, rfl⟩
        · have hwY : w ∈ Y := hLYint w ((mem_interior_iff_of_pathFrom hLY).mpr ⟨hw, hwq, hwa⟩)
          exact (((G.compl_adj _ _).mp hwr).2 (hrY w hwY).symm).elim
      · rintro (⟨-, hrz⟩ | ⟨hwq, -⟩)
        · exact (hzrne hrz.symm).elim
        · subst w; exact (G.compl_adj q r).mpr ⟨hqrne, hqr⟩
  have hLY3 : 3 ≤ LY.length := three_le_length_of_antipath hLY hqa
  have hhole : IsHoleList Gᶜ (LY ++ [z, r]) :=
    glue_hole hLY hZR hdisj hcross
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hLYodd : Odd (pathLength LY) := by
    have hmod := Nat.even_iff.mp (hBerge.even_of_isHoleList_compl hhole)
    simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hmod
    rw [Nat.odd_iff]
    simp only [pathLength]
    omega
  exact ⟨LY, hLY, hLYint, hLYodd⟩

/-- Let `G` be in `F₈`, let `(C, Y)` be an optimal wheel, and let `T` be a tail for it that starts
`z-y`. Let `x` be a wheel system with hub `Y ∪ {y}` and height `t + 1`, and suppose `y` has no
neighbour in `A_t ∪ {x_{t+1}}`. Let `u = u₁-⋯-uₙ` be a minimal segment of the tail after `y`.
Suppose `x_{t+1}` is not `Y`-complete. Let `R` be a path from `x_{t+1}` to a `Y`-complete vertex
`r`, with all other vertices in `A_t` and no `Y`-complete vertex other than `r`. Then `R` does not
have length two. -/
theorem pathLength_ne_two_from_next_term
    {V : Type*}
    {G : SimpleGraph V} (hG : InF8 G)
    {C T R u Rp : List V} {Y A₀ : Set V} {z y r : V} {x : ℕ → V} {t : ℕ}
    (hT : IsTail G C Y z (x 0) (x 1) T)
    (hTshape : T = z :: y :: R)
    (hA₀ : A₀ = {v : V | v ∈ C} \ {z, x 0, x 1})
    (hhub : IsHubForWheelSystem G z A₀ x (t + 1) (Y ∪ {y}))
    (hcon : VertexAnticomplete G y (wheelSystemA G z A₀ x t ∪ {x (t + 1)}))
    (hu : IsMinimalTailSegment G z A₀ x t Y T y u)
    (hqY : ¬ VertexComplete G (x (t + 1)) Y)
    (hRp : IsPathFrom G Rp (x (t + 1)) r)
    (hRsub : ∀ v ∈ Rp, v ≠ x (t + 1) → v ∈ wheelSystemA G z A₀ x t)
    (hr : VertexComplete G r Y)
    (hRnc : ∀ v ∈ Rp, v ≠ r → ¬ VertexComplete G v Y) :
    pathLength Rp ≠ 2 := by
  classical
  intro hlen
  have hcons := wheel_system_tail_facts hT hTshape hA₀ hhub hu
  obtain ⟨-, -, -, -, -, hzA, hAnoX, -, -, hXanti, -, -, hqX, hqYy,
    hqXnc, hzXq, hzYy, hXY, hyX, hAY, hpath, -, -, -⟩ := hcons
  have ⟨⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hRpLen : Rp.length = 3 := by rw [pathLength] at hlen; omega
  obtain ⟨q, a, s, hRpeq⟩ := List.length_eq_three.mp hRpLen
  subst Rp
  have hq : q = x (t + 1) := by simpa using hRp.2.1
  have hs : s = r := by simpa using hRp.2.2
  subst q; subst s
  have hqa : G.Adj (x (t + 1)) a := by simpa using path_adj_succ hRp.1 (i := 0) (by simp)
  have har : G.Adj a r := by simpa using path_adj_succ hRp.1 (i := 1) (by simp)
  have hqr : ¬ G.Adj (x (t + 1)) r := by
    simpa using path_not_adj_of_gap hRp.1 (i := 0) (j := 2)
      (by simp) (by simp) (by omega) (by omega)
  have hqrne : x (t + 1) ≠ r := by
    simpa using path_ne_of_ne_index hRp.1 (i := 0) (j := 2) (by simp) (by simp) (by omega)
  have haA : a ∈ wheelSystemA G z A₀ x t := hRsub a (by simp) hqa.ne.symm
  have hrA : r ∈ wheelSystemA G z A₀ x t := hRsub r (by simp) hqrne.symm
  have hzy : G.Adj z y := by simpa using path_adj_succ hpath (i := 0) (by simp)
  have hza : z ≠ a := fun h => (by simpa [h] using hcon a (Or.inl haA) : ¬ G.Adj y z) hzy.symm
  have hzrne : z ≠ r := fun h => (by simpa [h] using hcon r (Or.inl hrA) : ¬ G.Adj y z) hzy.symm
  obtain ⟨LY, hLY, hLYint, hLYodd⟩ := exists_odd_antipath_in_hub hBerge
    (wheel_hub_anticonnected (tail_isWheel hT)) hqa har hqr hqrne hza hzrne
    (hzA r hrA) (fun h => hzA a haA h.symm) (hzXq _ (Or.inr rfl))
    (fun h => hqYy (Or.inl h)) (fun h => Set.disjoint_left.mp hAY haA h)
    (fun w hw => hzYy w (Or.inl hw)) hr hqY (hRnc a (by simp) har.ne)
  have hanotX : a ∉ wheelSystemX x t := fun haX => hzA a haA (hzXq a (Or.inl haX))
  have haNotX : ¬ VertexComplete G a (wheelSystemX x t) := hAnoX a haA
  obtain ⟨LX, hLX, hLXint⟩ := exists_antipath_interior_in hXanti hqX hanotX
    (exists_not_adj_of_not_complete hqXnc) (exists_not_adj_of_not_complete haNotX)
  have hXYdis : Disjoint (wheelSystemX x t) Y :=
    Set.disjoint_left.mpr fun w hwX hwY => G.irrefl (hXY hwX hwY)
  have hsumEven : Even (pathLength LY + pathLength LX) :=
    even_add_pathLength_of_two_antipaths hBerge hXYdis hXY hqa
      hqX hanotX hLY hLYint hLX hLXint
  have hLXodd : Odd (pathLength LX) := by
    have hsum := Nat.even_iff.mp hsumEven
    have hly := Nat.odd_iff.mp hLYodd
    rw [Nat.odd_iff]; omega
  have hLXeven : Even (pathLength LX) :=
    even_pathLength_of_witness hBerge hqa hyX (hcon _ (Or.inr rfl)) (hcon _ (Or.inl haA))
      (fun h => hqYy (Or.inr h.symm)) (fun h => haNotX (by simpa [h] using hyX)) hLX hLXint
  have heven := Nat.even_iff.mp hLXeven
  have hodd := Nat.odd_iff.mp hLXodd
  omega

end PaperLib.PerfectGraph
