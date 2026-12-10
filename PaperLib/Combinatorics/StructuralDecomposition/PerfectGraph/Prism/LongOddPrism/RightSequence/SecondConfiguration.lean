/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.OptimalTrajectoryData
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.BaseSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalLength
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.SecondOptimal
import Mathlib.Tactic.TypeStar

/-!
# A second optimal banister

This file chooses a second optimal banister, separates it from the old one, and uses the final odd
path to show that its left end misses `r`.

## Main results

* `exists_second_configuration`: the second banister and its properties

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Choose the second optimal banister, separate it from the old one, and use
the final Roussel-Rubio path to show that its left end misses `r`. -/
theorem exists_second_configuration [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hlast : IsRightStar G A C B d.last)
    (hwone : d.w.length = 1)
    (P : List V) (hP : IsPathFrom G P d.r d.last)
    (hPodd : Odd (pathLength P))
    (hPint : ∀ z, z ∈ interior P ↔ z ∈ interior R₀)
    (hIH : ∀ y : List V, y.length < x.length → IsRightSequence G A C B y →
      ∀ (a' b' : V) (R' : List V), StronglyMaximalStaircase G A C B a' R' b' →
      ∀ v ∈ y, G.Adj v a') :
    ∃ (r' : V) (R' : List V) (j : ℕ) (hj : j < x.length),
      BOptimalBanister G A C B x r' R' d.last ∧
      IsBirth G A C B x r' x[j] ∧ j < d.birthIndex ∧
      pathLength R' = 1 ∧
      (∀ z ∈ R₀, z ∉ R') ∧
      (∀ p ∈ R₀.tail, ∀ q ∈ R'.dropLast, ¬ G.Adj p q) ∧
      ¬ G.Adj d.r r' := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hStair, -⟩, -⟩ := id hK
  obtain ⟨r', R', j, hj, hopt', hbirth', hjd⟩ :=
    exists_second_optimal hx d hlast hwone
  obtain ⟨hopt'Ban, -, -⟩ := id hopt'
  have hR'one := optimal_banister_length_one
    hG heven hK hx hopt' j hj hbirth'
    (by have := d.birthIndex_lt; omega) hIH
  have hearlier : Earlier x (x[j]'hj) (x[d.birthIndex]'d.birthIndex_lt) :=
    ⟨j, d.birthIndex, hj, d.birthIndex_lt, rfl, rfl, hjd⟩
  have hA : A.Nonempty := hStair.stepConnected.nonempty.1
  have hnolink := base_halves_not_linked
    hA d.optimal hStair.isBanister hopt'Ban hbirth' d.birth_r hearlier
  have hdisj : ∀ z ∈ R₀, z ∉ R' :=
    banisters_disjoint_of_halves_not_linked
      hA hStair.isBanister hopt'Ban hnolink
  have hanti : ∀ p ∈ R₀.tail, ∀ q ∈ R'.dropLast, ¬ G.Adj p q :=
    halves_anticomplete_of_not_linked hnolink
  have hR'len : R'.length = 2 := by
    rw [pathLength] at hR'one
    have hpos := path_length_pos hopt'Ban.isPathFrom.1
    omega
  obtain ⟨u, v, hR'shape⟩ := length_eq_two hR'len
  have hu : u = r' := by
    have hhead := hopt'Ban.isPathFrom.2.1
    rw [hR'shape] at hhead
    exact Option.some.inj hhead
  have hv : v = d.last := by
    have hlast' := hopt'Ban.isPathFrom.2.2
    rw [hR'shape] at hlast'
    exact Option.some.inj hlast'
  subst u
  subst v
  have hr'last : G.Adj r' d.last :=
    isPathFrom_ends_adj_of_length_one hopt'Ban.isPathFrom hR'one
  have hrw : ¬ G.Adj d.r d.last := by
    have htrajOne : pathLength (d.r :: d.w) = 1 := by
      rw [pathLength.eq_1, List.length_cons, hwone]
    exact ((SimpleGraph.compl_adj G _ _).mp
      (isPathFrom_ends_adj_of_length_one d.trajectory_antipath htrajOne)).2
  have hno : ¬ G.Adj d.r r' := by
    intro hrr'
    have hr'neR : r' ∉ R₀ := fun hm =>
      hdisj r' hm (by rw [hR'shape]; exact List.mem_cons_self)
    have hr'notP : r' ∉ P := by
      intro hm
      by_cases hint : r' ∈ interior P
      · exact hr'neR (interior_subset ((hPint r').mp hint))
      · have hc := (mem_interior_iff_of_pathFrom hP).not.mp hint
        push Not at hc
        by_cases hne : r' = d.r
        · exact G.irrefl (hne ▸ hrr')
        · exact G.irrefl ((hc hm hne) ▸ hr'last)
    have hcross : ∀ z ∈ P, (G.Adj z r' ↔ z = d.r ∨ z = d.last) := by
      intro z hz
      constructor
      · intro hzr'
        by_cases hint : z ∈ interior P
        · have hzR : z ∈ interior R₀ := (hPint z).mp hint
          have hbanPf := hStair.isBanister.isPathFrom
          obtain ⟨hzmem, hzneA, -⟩ := (mem_interior_iff_of_pathFrom hbanPf).mp hzR
          have hztail := (mem_tail_iff_of_pathFrom hbanPf).mpr ⟨hzmem, hzneA⟩
          exact absurd hzr' (hanti z hztail r' (by rw [hR'shape]; exact List.mem_singleton_self r'))
        · have hc := (mem_interior_iff_of_pathFrom hP).not.mp hint
          push Not at hc
          by_cases hzr : z = d.r
          · exact Or.inl hzr
          · exact Or.inr (hc hz hzr)
      · rintro (rfl | rfl)
        · exact hrr'
        · exact hr'last.symm
    have hP3 : 3 ≤ P.length := by
      have hpnotone : pathLength P ≠ 1 := fun hone =>
        hrw (isPathFrom_ends_adj_of_length_one hP hone)
      obtain ⟨k, hk⟩ := hPodd
      rw [pathLength.eq_1] at hk hpnotone
      have hp := path_length_pos hP.1
      omega
    exact no_odd_path_closer hG hP hPodd hP3 hr'notP hcross
  exact ⟨r', R', j, hj, hopt', hbirth', hjd, hR'one, hdisj, hanti, hno⟩

end PaperLib.PerfectGraph
