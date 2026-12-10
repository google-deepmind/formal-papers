/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.ThreeCompleteEdges
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondDescent.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.DiamondSquare.DiamondTruncation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar

/-!
# When `x_{t−1}` has no neighbour in the set

In the descent for diamonds, let `q ∈ A_{t−2}` be adjacent to `x_t` and `x_{t−1}`, and let `S` be a
connected set between `A_{t−3}` and `A_{t−2}` with a neighbour of `q`. This file treats the case
where `x_{t−1}` has no neighbour in `S`. An even antipath from `x_{t−1}` to `q` then gives a wheel
with hub `Y`.

## Main results

* `exists_wheel_of_no_adj_set`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Closing the odd path `P` from `q` to `m ∈ X_{t - 2}` through `SR` with `z` and `x (t - 1)`
produces a hole `z :: x (t - 1) :: P` of length at least six avoiding `Y`. -/
private theorem isHoleList_of_odd_path_q_to_m [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q m : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2)) (hqt1 : G.Adj q (x (t - 1)))
    {SR : Set V} (hSRsub : SR ⊆ wheelSystemA G z A₀ x (t - 2))
    (hx1SR : ∀ s ∈ SR, ¬ G.Adj (x (t - 1)) s)
    (hmX2 : m ∈ wheelSystemX x (t - 2)) (hcompl1 : Gᶜ.Adj (x (t - 1)) m)
    (hcompl2 : Gᶜ.Adj m q) {P : List V} (hP : IsPathFrom G P q m)
    (hPodd : Odd (pathLength P)) (hPint : ∀ y ∈ interior P, y ∈ SR) :
    IsHoleList G (z :: x (t - 1) :: P) ∧
      6 ≤ holeLength (z :: x (t - 1) :: P) ∧ (∀ y ∈ z :: x (t - 1) :: P, y ∉ Y) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, _, ⟨hzY, hxY⟩, hVC, _, _, _, _⟩ := id hd
  have ⟨_, _, _, _, _, _, hzadj⟩ := hws
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hzA2 : z ∉ wheelSystemA G z A₀ x (t - 2) := z_notMem_wheelSystemA_of_le hws (by omega)
  have hxSR : ∀ j ≤ t, x j ∉ SR := fun j hj h => hxA2 j hj (hSRsub h)
  have hzSR : z ∉ SR := fun h => hzA2 (hSRsub h)
  have hzNadjSR : ∀ s ∈ SR, ¬ G.Adj z s := fun s hs => wheelSystemA_no_nbr (hSRsub hs)
  have hqnez : q ≠ z := fun h => hzA2 (h ▸ hqA2)
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA2
  have hqnex : ∀ j ≤ t, q ≠ x j := fun j hj h => hxA2 j hj (h ▸ hqA2)
  have hzm : G.Adj z m := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hzadj j (by omega)
  have hPlen1 : pathLength P ≠ 1 := fun h => hcompl2.2 (isPathFrom_ends_adj_of_length_one hP h).symm
  have hPlen3 : 3 ≤ pathLength P := by
    obtain ⟨k, hk⟩ := hPodd; have := path_length_pos hP.1; have := pathLength.eq_1 P; omega
  have hPmem : ∀ y ∈ P, y = q ∨ y = m ∨ y ∈ SR := by
    intro y hy
    by_cases h1 : y = q
    · exact Or.inl h1
    by_cases h2 : y = m
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hPint y ((mem_interior_iff_of_pathFrom hP).mpr ⟨hy, h1, h2⟩)))
  have hzP : z ∉ P := fun hm => by
    rcases hPmem z hm with h | h | h
    · exact hqnez h.symm
    · exact G.irrefl (h.symm ▸ hzm)
    · exact hzSR h
  have hx1P : x (t - 1) ∉ P := fun hm => by
    rcases hPmem (x (t - 1)) hm with h | h | h
    · exact hqnex (t - 1) (by omega) h.symm
    · exact hcompl1.1 h
    · exact hxSR (t - 1) (by omega) h
  have hC : IsHoleList G (z :: x (t - 1) :: P) :=
    isHoleList_of_path_add_two_vertices hP (by omega) hqt1.symm hzm
      (hzadj (t - 1) (by omega)).symm hx1P hzP hcompl1.2 hzq
      (fun y hy => hx1SR y (hPint y hy)) (fun y hy => hzNadjSR y (hPint y hy))
  have hClen6 : 6 ≤ holeLength (z :: x (t - 1) :: P) := by
    have hPnlen : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.1
    simp only [holeLength, List.length_cons]; omega
  refine ⟨hC, hClen6, fun y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy1
  · exact hzY
  rcases List.mem_cons.mp hy1 with rfl | hyP
  · exact hxY (t - 1) (by omega)
  rcases hPmem y hyP with rfl | rfl | h'
  · exact fun hyY => not_mem_wheelSystemA_of_mem_hub hVC (by omega : t - 2 < t) hyY hqA2
  · obtain ⟨j, hj, rfl⟩ := hmX2; exact hxY j (by omega)
  · exact fun hyY => not_mem_wheelSystemA_of_mem_hub hVC (by omega : t - 2 < t) hyY (hSRsub h')

omit [DecidableEq V] [Fintype V] in
/-- Forces `Q` to have length two (`Q = [x (t - 1), m, q]`) with an odd path `P` from `q` to `m`
through `SR`, so that `z :: x (t - 1) :: P` is a hole of length at least six off `Y`. -/
private theorem exists_hole_of_even_antipath_no_adj [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2)) (hqt1 : G.Adj q (x (t - 1)))
    {SR : Set V} (hSRcon : ConnectedSet G SR)
    (hSRsub : SR ⊆ wheelSystemA G z A₀ x (t - 2))
    (hA3SR : wheelSystemA G z A₀ x (t - 3) ⊆ SR)
    (hqSR : ∃ s ∈ SR, G.Adj q s) (hx1SR : ∀ s ∈ SR, ¬ G.Adj (x (t - 1)) s)
    {Q : List V} (hQ : IsAntipathFrom G Q (x (t - 1)) q)
    (hQint : ∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2)) (hQeven : Even (pathLength Q)) :
    ∃ (m : V) (P : List V),
      m ∈ wheelSystemX x (t - 2) ∧ Gᶜ.Adj (x (t - 1)) m ∧ Gᶜ.Adj m q ∧
      IsPathFrom G P q m ∧ IsHoleList G (z :: x (t - 1) :: P) ∧
      6 ≤ holeLength (z :: x (t - 1) :: P) ∧ (∀ y ∈ z :: x (t - 1) :: P, y ∉ Y) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, _, _, _, _, _, _, _⟩ := id hd
  have ⟨_, _, _, _, _, _, hzadj⟩ := hws
  have hxA2 : ∀ j ≤ t, x j ∉ wheelSystemA G z A₀ x (t - 2) := fun j hj =>
    x_notMem_wheelSystemA hws hj
  have hzA2 : z ∉ wheelSystemA G z A₀ x (t - 2) := z_notMem_wheelSystemA_of_le hws (by omega)
  have hxSR : ∀ j ≤ t, x j ∉ SR := fun j hj h => hxA2 j hj (hSRsub h)
  have hzSR : z ∉ SR := fun h => hzA2 (hSRsub h)
  have hzNadjSR : ∀ s ∈ SR, ¬ G.Adj z s := fun s hs => wheelSystemA_no_nbr (hSRsub hs)
  have hqSRnot : q ∉ SR := fun h => hx1SR q h hqt1.symm
  have hqnez : q ≠ z := fun h => hzA2 (h ▸ hqA2)
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA2
  have hX2adjz : ∀ y ∈ wheelSystemX x (t - 2), G.Adj z y := by
    rintro y ⟨j, hj, rfl⟩; exact hzadj j (by omega)
  have hX2nbrSR : ∀ y ∈ wheelSystemX x (t - 2), ∃ a ∈ SR, G.Adj y a := by
    rintro y ⟨j, hj, rfl⟩
    obtain ⟨a, ha, hadj⟩ := exists_nbr_wheelSystemA hframe hws (i := j) (k := t - 3)
      (by omega) (by omega) (by omega)
    exact ⟨a, hA3SR ha, hadj⟩
  have hX2notSR : ∀ y ∈ wheelSystemX x (t - 2), y ∉ SR := by
    rintro y ⟨j, hj, rfl⟩; exact hxSR j (by omega)
  have hQp : IsPathFrom Gᶜ Q (x (t - 1)) q := hQ
  have hQmem : ∀ y ∈ Q, y = x (t - 1) ∨ y = q ∨ y ∈ wheelSystemX x (t - 2) := by
    intro y hy
    by_cases h1 : y = x (t - 1)
    · exact Or.inl h1
    by_cases h2 : y = q
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hQint y ((mem_interior_iff_of_pathFrom hQp).mpr ⟨hy, h1, h2⟩)))
  have hzQ : z ∉ Q := fun hmem => by
    rcases hQmem z hmem with h | h | h
    · exact G.irrefl (h ▸ hzadj (t - 1) (by omega))
    · exact hqnez h.symm
    · exact G.irrefl (hX2adjz z h)
  have hZQ : IsPathFrom Gᶜ (z :: Q.reverse) z (x (t - 1)) := by
    refine isPathFrom_cons (isPathFrom_reverse hQp) ?_ (by simpa using hzQ) ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hqnez.symm, hzq⟩
    · intro y hy hyq
      rw [SimpleGraph.compl_adj]
      rintro ⟨-, hnadj⟩
      rcases hQmem y (by simpa using hy) with h | h | h
      · exact hnadj (h ▸ hzadj (t - 1) (by omega))
      · exact hyq h
      · exact hnadj (hX2adjz y h)
  have hZQlen : pathLength (z :: Q.reverse) = Q.length := by rw [pathLength_cons]; simp
  have hQnlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQp.1
  have hZQodd : Odd (pathLength (z :: Q.reverse)) := by
    obtain ⟨k, hk⟩ := hQeven; exact ⟨k, by omega⟩
  have hZQmem : ∀ y ∈ z :: Q.reverse, y = z ∨ y ∈ Q := fun y hy => by
    rcases List.mem_cons.mp hy with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  have hZQnotSR : ∀ y ∈ z :: Q.reverse, y ∉ SR := fun y hy => by
    rcases hZQmem y hy with rfl | h
    · exact hzSR
    · rcases hQmem y h with rfl | rfl | h'
      · exact hxSR (t - 1) (by omega)
      · exact hqSRnot
      · exact hX2notSR y h'
  have hZQintSR : ∀ y ∈ interior (z :: Q.reverse), ∃ a ∈ SR, G.Adj y a := by
    intro y hy
    obtain ⟨hymem, hyz, hy1⟩ := (mem_interior_iff_of_pathFrom hZQ).mp hy
    rcases hZQmem y hymem with h | h
    · exact absurd h hyz
    · rcases hQmem y h with h' | rfl | h'
      · exact absurd h' hy1
      · exact hqSR
      · exact hX2nbrSR y h'
  obtain ⟨hlen3, c, d, hcd, P, hP, hPodd, hPint⟩ :=
    antipath_length_three_and_odd_path hF5 hSRcon hZQ hZQodd
      (hzadj (t - 1) (by omega)) hZQnotSR hzNadjSR hx1SR hZQintSR
  have hQlen3 : Q.length = 3 := by omega
  obtain ⟨a0, m, a2, hQeq0⟩ := length_eq_three hQlen3
  have ha0 : a0 = x (t - 1) := by rw [hQeq0] at hQp; simpa using hQp.2.1
  have ha2 : a2 = q := by rw [hQeq0] at hQp; simpa using hQp.2.2
  rw [ha0, ha2] at hQeq0
  have hQ' : IsPathFrom Gᶜ [x (t - 1), m, q] (x (t - 1)) q := hQeq0 ▸ hQp
  have hmX2 : m ∈ wheelSystemX x (t - 2) := hQint m (by rw [hQeq0]; simp [interior])
  have hintZQ : interior (z :: Q.reverse) = [q, m] := by rw [hQeq0]; rfl
  rw [hintZQ] at hcd
  have hqc : q = c := by injection hcd
  have hmd : m = d := by injection hcd with _ h2; injection h2
  rw [← hqc, ← hmd] at hP
  have hcompl1 : Gᶜ.Adj (x (t - 1)) m := by simpa using path_adj_succ hQ'.1 (i := 0) (by simp)
  have hcompl2 : Gᶜ.Adj m q := by simpa using path_adj_succ hQ'.1 (i := 1) (by simp)
  obtain ⟨hC, hClen6, hCY⟩ :=
    isHoleList_of_odd_path_q_to_m hd ht hqA2 hqt1 hSRsub hx1SR hmX2 hcompl1 hcompl2 hP hPodd hPint
  exact ⟨m, P, hmX2, hcompl1, hcompl2, hP, hC, hClen6, hCY⟩

omit [DecidableEq V] [Fintype V] in
/-- If `q` were not `Y`-complete, an antipath from `q` to `x_t` through `Y` would close with
`x_{t−1}` and `m` to an antihole of length at least six containing `{q, m, x_{t−1}}`. -/
private theorem vertexComplete_q_of_no_antihole [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q m : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqt : G.Adj q (x t)) (hqt1 : G.Adj q (x (t - 1)))
    (hmX2 : m ∈ wheelSystemX x (t - 2)) (hcompl1 : Gᶜ.Adj (x (t - 1)) m) (hcompl2 : Gᶜ.Adj m q)
    (hno_antihole : ∀ D : List V, IsAntiholeList G D → 4 < holeLength D →
      q ∈ D → m ∈ D → x (t - 1) ∈ D → False) :
    VertexComplete G q Y := by
  have := Fintype.ofFinite V
  classical
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  obtain ⟨hws, _, hYanti, ⟨_, hxY⟩, hVC, hnVC, _, hXc, _⟩ := id hd
  have ⟨_, hinj, _, _, _, _, _⟩ := hws
  have hqY : q ∉ Y := fun hy => not_mem_wheelSystemA_of_mem_hub hVC (by omega : t - 2 < t) hy hqA2
  have hqnex : ∀ j ≤ t, q ≠ x j := fun j hj h => x_notMem_wheelSystemA hws hj (h ▸ hqA2)
  have hmY : m ∉ Y := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hxY j (by omega)
  have hmYC : VertexComplete G m Y := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hVC j (by omega)
  have hxtm : G.Adj (x t) m := hXc m hmX2
  by_contra hqnc
  obtain ⟨y1, hy1, hqy1⟩ : ∃ y ∈ Y, ¬ G.Adj q y := by
    by_contra hc; push Not at hc; exact hqnc fun y hy => hc y hy
  obtain ⟨y2, hy2, hty2⟩ : ∃ y ∈ Y, ¬ G.Adj (x t) y := by
    by_contra hc; push Not at hc; exact hnVC fun y hy => hc y hy
  obtain ⟨D, hD, hDint⟩ :=
    exists_antipath_interior_in hYanti hqY (hxY t le_rfl) ⟨y1, hy1, hqy1⟩ ⟨y2, hy2, hty2⟩
  have hDp : IsPathFrom Gᶜ D q (x t) := hD
  have hDmem : ∀ y ∈ D, y = q ∨ y = x t ∨ y ∈ Y := by
    intro y hy
    by_cases h1 : y = q
    · exact Or.inl h1
    by_cases h2 : y = x t
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hDint y ((mem_interior_iff_of_pathFrom hDp).mpr ⟨hy, h1, h2⟩)))
  have hDlen0 : pathLength D ≠ 0 := by
    intro h0
    have hpos : 0 < D.length := path_length_pos hDp.1
    have hlen1 : D.length = 1 := by have := pathLength.eq_1 D; omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
    have e1 : a = q := by simpa using hDp.2.1
    have e2 : a = x t := by simpa using hDp.2.2
    exact hqnex t le_rfl (e1.symm.trans e2)
  have hDlen1 : pathLength D ≠ 1 := fun h1 =>
    (isPathFrom_ends_adj_of_length_one hDp h1).2 hqt
  have hmD : m ∉ D := fun hm => by
    rcases hDmem m hm with h | h | h
    · exact hcompl2.1 h
    · exact G.irrefl (h ▸ hxtm)
    · exact hmY h
  have hx1D : x (t - 1) ∉ D := fun hm => by
    rcases hDmem (x (t - 1)) hm with h | h | h
    · exact hqnex (t - 1) (by omega) h.symm
    · have := hinj (t - 1) (by omega) t le_rfl h; omega
    · exact hxY (t - 1) (by omega) h
  have hAH : IsHoleList Gᶜ (x (t - 1) :: m :: D) := by
    refine isHoleList_of_path_add_two_vertices hDp (by omega) hcompl2 ?_ hcompl1.symm hmD hx1D
      ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]
      exact ⟨fun h => by have := hinj (t - 1) (by omega) t le_rfl h; omega, fun h => hnonadj h.symm⟩
    · rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩; exact hn hxtm.symm
    · rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩; exact hn hqt1.symm
    · intro y hy; rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩; exact hn (hmYC y (hDint y hy))
    · intro y hy; rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
      exact hn (hVC (t - 1) (by omega) y (hDint y hy))
  have hAHlen : holeLength (x (t - 1) :: m :: D) = D.length + 2 := by simp [holeLength]
  have hDnlen : D.length = pathLength D + 1 := length_eq_pathLength_add_one hDp.1
  have hAHeven : Even (holeLength (x (t - 1) :: m :: D)) := hBerge.even_of_isHoleList_compl hAH
  have hAHlen6 : 4 < holeLength (x (t - 1) :: m :: D) := by obtain ⟨k, hk⟩ := hAHeven; omega
  exact hno_antihole (x (t - 1) :: m :: D) hAH hAHlen6
    (by simp [(isPathFrom_ends_mem hDp).1]) (by simp) (by simp)

omit [DecidableEq V] [Fintype V] in
/-- Closing an antipath `D` from `z` to `x t` through `Y` with `x (t - 1)`, `m`, and `q` gives an
antihole of length greater than four. -/
private theorem isAntiholeList_of_z_xt_antipath [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q m : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqt : G.Adj q (x t)) (hqt1 : G.Adj q (x (t - 1))) (hqYC : VertexComplete G q Y)
    (hmX2 : m ∈ wheelSystemX x (t - 2)) (hcompl1 : Gᶜ.Adj (x (t - 1)) m) (hcompl2 : Gᶜ.Adj m q)
    {D : List V} (hDp : IsPathFrom Gᶜ D z (x t))
    (hDmem : ∀ y ∈ D, y = z ∨ y = x t ∨ y ∈ Y) (hDlen : 2 ≤ pathLength D) :
    IsAntiholeList G (q :: ((D ++ [x (t - 1)]) ++ [m])) ∧
      4 < holeLength (q :: ((D ++ [x (t - 1)]) ++ [m])) := by
  have := Fintype.ofFinite V
  classical
  have hnonadj : ¬ G.Adj (x t) (x (t - 1)) := ydiamond_top_nonadj hd
  obtain ⟨hws, _, _, ⟨_, hxY⟩, hVC, _, _, hXc, _⟩ := id hd
  have ⟨_, hinj, hout, _, _, _, hzadj⟩ := hws
  have hqY : q ∉ Y := fun hy => not_mem_wheelSystemA_of_mem_hub hVC (by omega : t - 2 < t) hy hqA2
  have hqnez : q ≠ z := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h ▸ hqA2)
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA2
  have hqnex : ∀ j ≤ t, q ≠ x j := fun j hj h => x_notMem_wheelSystemA hws hj (h ▸ hqA2)
  have hmY : m ∉ Y := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hxY j (by omega)
  have hmYC : VertexComplete G m Y := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hVC j (by omega)
  have hzm : G.Adj z m := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hzadj j (by omega)
  have hxtm : G.Adj (x t) m := hXc m hmX2
  have hx1D : x (t - 1) ∉ D := fun hm => by
    rcases hDmem (x (t - 1)) hm with h | h | h
    · exact (hout (t - 1) (by omega)).2 h
    · have := hinj (t - 1) (by omega) t le_rfl h; omega
    · exact hxY (t - 1) (by omega) h
  have hmD : m ∉ D := fun hm => by
    rcases hDmem m hm with h | h | h
    · exact G.irrefl (h ▸ hzm)
    · exact G.irrefl (h ▸ hxtm)
    · exact hmY h
  have hqD : q ∉ D := fun hm => by
    rcases hDmem q hm with h | h | h
    · exact hqnez h
    · exact hqnex t le_rfl h
    · exact hqY h
  have hD1 : IsPathFrom Gᶜ (D ++ [x (t - 1)]) z (x (t - 1)) := by
    refine isPathFrom_concat hDp ?_ hx1D ?_
    · rw [SimpleGraph.compl_adj]
      exact ⟨fun h => by have := hinj (t - 1) (by omega) t le_rfl h; omega, fun h => hnonadj h.symm⟩
    · intro y hy hyt
      rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
      rcases hDmem y hy with h | h | h
      · exact hn (h ▸ (hzadj (t - 1) (by omega)).symm)
      · exact hyt h
      · exact hn (hVC (t - 1) (by omega) y h)
  have hD1mem : ∀ y ∈ D ++ [x (t - 1)], y ∈ D ∨ y = x (t - 1) := fun y hy =>
    (List.mem_append.mp hy).imp_right List.mem_singleton.mp
  have hmD1 : m ∉ D ++ [x (t - 1)] := fun hm => (hD1mem m hm).elim hmD (fun h => hcompl1.1 h.symm)
  have hD2 : IsPathFrom Gᶜ ((D ++ [x (t - 1)]) ++ [m]) z m := by
    refine isPathFrom_concat hD1 hcompl1.symm hmD1 ?_
    intro y hy hy1
    rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
    rcases hD1mem y hy with h | h
    · rcases hDmem y h with h' | h' | h'
      · exact hn (h' ▸ hzm.symm)
      · exact hn (h' ▸ hxtm.symm)
      · exact hn (hmYC y h')
    · exact hy1 h
  have hD2mem : ∀ y ∈ (D ++ [x (t - 1)]) ++ [m], y ∈ D ∨ y = x (t - 1) ∨ y = m := fun y hy =>
    (List.mem_append.mp hy).elim (fun h => (hD1mem y h).imp_right Or.inl)
      (fun h => Or.inr (Or.inr (by simpa using h)))
  have hqD2 : q ∉ (D ++ [x (t - 1)]) ++ [m] := fun hm => by
    rcases hD2mem q hm with h | h | h
    · exact hqD h
    · exact hqnex (t - 1) (by omega) h
    · exact hcompl2.1 h.symm
  have hDnlen : D.length = pathLength D + 1 := length_eq_pathLength_add_one hDp.1
  have hD2plen : pathLength ((D ++ [x (t - 1)]) ++ [m]) = pathLength D + 2 := by
    have h1 := pathLength.eq_1 ((D ++ [x (t - 1)]) ++ [m])
    simp only [List.length_append, List.length_singleton] at h1; omega
  have hAH : IsHoleList Gᶜ (q :: ((D ++ [x (t - 1)]) ++ [m])) := by
    refine isHoleList_of_path_add_vertex hD2 (by omega) ?_ hcompl2.symm hqD2 ?_
    · rw [SimpleGraph.compl_adj]; exact ⟨hqnez, fun h => hzq h.symm⟩
    · intro y hy
      obtain ⟨hymem, hyz, hym⟩ := (mem_interior_iff_of_pathFrom hD2).mp hy
      rw [SimpleGraph.compl_adj]; rintro ⟨-, hn⟩
      rcases hD2mem y hymem with h | h | h
      · rcases hDmem y h with h' | h' | h'
        · exact hyz h'
        · exact hn (h' ▸ hqt)
        · exact hn (hqYC y h')
      · exact hn (h ▸ hqt1)
      · exact hym h
  refine ⟨hAH, ?_⟩
  simp only [holeLength, List.length_cons, List.length_append]; omega

omit [DecidableEq V] [Fintype V] in
/-- If `z` were not `Y`-complete, an antipath from `z` to `x_t` through `Y` would close with
`x_{t−1}`, `m`, and `q` to an antihole of length at least six containing `{q, m, x_{t−1}}`. -/
private theorem vertexComplete_z_of_no_antihole [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q m : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqt : G.Adj q (x t)) (hqt1 : G.Adj q (x (t - 1))) (hqYC : VertexComplete G q Y)
    (hmX2 : m ∈ wheelSystemX x (t - 2)) (hcompl1 : Gᶜ.Adj (x (t - 1)) m) (hcompl2 : Gᶜ.Adj m q)
    (hno_antihole : ∀ D : List V, IsAntiholeList G D → 4 < holeLength D →
      q ∈ D → m ∈ D → x (t - 1) ∈ D → False) :
    VertexComplete G z Y := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hws, _, hYanti, ⟨hzY, hxY⟩, _, hnVC, _, _, _⟩ := id hd
  have ⟨_, _, _, _, _, _, hzadj⟩ := hws
  by_contra hznc
  obtain ⟨y1, hy1, hzy1⟩ : ∃ y ∈ Y, ¬ G.Adj z y := by
    by_contra hc; push Not at hc; exact hznc fun y hy => hc y hy
  obtain ⟨y2, hy2, hty2⟩ : ∃ y ∈ Y, ¬ G.Adj (x t) y := by
    by_contra hc; push Not at hc; exact hnVC fun y hy => hc y hy
  obtain ⟨D, hD, hDint⟩ :=
    exists_antipath_interior_in hYanti hzY (hxY t le_rfl) ⟨y1, hy1, hzy1⟩ ⟨y2, hy2, hty2⟩
  have hDp : IsPathFrom Gᶜ D z (x t) := hD
  have hDmem : ∀ y ∈ D, y = z ∨ y = x t ∨ y ∈ Y := by
    intro y hy
    by_cases h1 : y = z
    · exact Or.inl h1
    by_cases h2 : y = x t
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hDint y ((mem_interior_iff_of_pathFrom hDp).mpr ⟨hy, h1, h2⟩)))
  have hDlen1 : pathLength D ≠ 1 := fun h1 =>
    (isPathFrom_ends_adj_of_length_one hDp h1).2 (hzadj t le_rfl)
  have hDlen0 : pathLength D ≠ 0 := by
    intro h0
    have hpos : 0 < D.length := path_length_pos hDp.1
    have hlen1 : D.length = 1 := by have := pathLength.eq_1 D; omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
    have e1 : a = z := by simpa using hDp.2.1
    have e2 : a = x t := by simpa using hDp.2.2
    exact G.irrefl ((e1.symm.trans e2) ▸ hzadj t le_rfl)
  obtain ⟨hAH, hAHlen⟩ :=
    isAntiholeList_of_z_xt_antipath hd ht hqA2 hqt hqt1 hqYC hmX2 hcompl1 hcompl2 hDp hDmem
      (by omega)
  exact hno_antihole _ hAH hAHlen (by simp) (by simp) (by simp)

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, …, x_t` be a `Y`-diamond with `t ≥
4`. Let `q ∈ A_{t−2}` be adjacent to `x_t` and `x_{t−1}`, and let `S` be a connected set with
`A_{t−3} ⊆ S ⊆ A_{t−2}` that contains a neighbour of `q` and no neighbour of `x_{t−1}`. If there is
an even antipath from `x_{t−1}` to `q` with interior in `X_{t−2}`, then `z` is `Y`-complete and
there is a wheel with hub `Y`. -/
theorem exists_wheel_of_no_adj_set [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} {Y : Set V}
    (hd : IsYDiamond G z A₀ x t Y) (ht : 4 ≤ t)
    {q : V} (hqA2 : q ∈ wheelSystemA G z A₀ x (t - 2))
    (hqt : G.Adj q (x t)) (hqt1 : G.Adj q (x (t - 1)))
    {SR : Set V} (hSRcon : ConnectedSet G SR)
    (hSRsub : SR ⊆ wheelSystemA G z A₀ x (t - 2))
    (hA3SR : wheelSystemA G z A₀ x (t - 3) ⊆ SR)
    (hqSR : ∃ s ∈ SR, G.Adj q s)
    (hx1SR : ∀ s ∈ SR, ¬ G.Adj (x (t - 1)) s)
    {Q : List V} (hQ : IsAntipathFrom G Q (x (t - 1)) q)
    (hQint : ∀ y ∈ interior Q, y ∈ wheelSystemX x (t - 2))
    (hQeven : Even (pathLength Q)) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C Y := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, _⟩ := hG
  have ⟨hF5, _⟩ := hF6
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  obtain ⟨hws, hYne, hYanti, _, hVC, _, _, _, _⟩ := id hd
  have ⟨_, _, _, _, _, _, hzadj⟩ := hws
  have hqnez : q ≠ z := fun h => z_notMem_wheelSystemA_of_le hws (by omega) (h ▸ hqA2)
  have hqnex : ∀ j ≤ t, q ≠ x j := fun j hj h => x_notMem_wheelSystemA hws hj (h ▸ hqA2)
  obtain ⟨m, P, hmX2, hcompl1, hcompl2, hP, hC, hClen6, hCY⟩ :=
    exists_hole_of_even_antipath_no_adj hF5 hframe hd ht hqA2 hqt1 hSRcon hSRsub hA3SR hqSR hx1SR
      hQ hQint hQeven
  have hzm : G.Adj z m := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hzadj j (by omega)
  have hmYC : VertexComplete G m Y := by obtain ⟨j, hj, rfl⟩ := hmX2; exact hVC j (by omega)
  have hmnez : m ≠ z := fun h => G.irrefl (h ▸ hzm)
  have hqC : q ∈ z :: x (t - 1) :: P := by simp [(isPathFrom_ends_mem hP).1]
  have hmC : m ∈ z :: x (t - 1) :: P := by simp [(isPathFrom_ends_mem hP).2]
  have hx1C : x (t - 1) ∈ z :: x (t - 1) :: P := by simp
  have hno_antihole : ∀ D : List V, IsAntiholeList G D → 4 < holeLength D →
      q ∈ D → m ∈ D → x (t - 1) ∈ D → False := by
    intro D hD hDlen hqD hmD hx1D
    have h157 := ncard_hole_inter_antihole_le_two G hF6 (z :: x (t - 1) :: P) D hC (by omega)
      hD hDlen
    have hsub : ({q, m, x (t - 1)} : Set V) ⊆
        {w : V | w ∈ z :: x (t - 1) :: P} ∩ {w : V | w ∈ D} := by
      rintro y (rfl | rfl | rfl)
      · exact ⟨hqC, hqD⟩
      · exact ⟨hmC, hmD⟩
      · exact ⟨hx1C, hx1D⟩
    have hcard : ({q, m, x (t - 1)} : Set V).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨q, m, x (t - 1), hcompl2.1.symm, hqnex (t - 1) (by omega),
        hcompl1.1.symm, rfl⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  have hqYC : VertexComplete G q Y :=
    vertexComplete_q_of_no_antihole hBerge hd ht hqA2 hqt hqt1 hmX2 hcompl1 hcompl2 hno_antihole
  have hzYC : VertexComplete G z Y :=
    vertexComplete_z_of_no_antihole hd ht hqA2 hqt hqt1 hqYC hmX2 hcompl1 hcompl2 hno_antihole
  have hx1YC : VertexComplete G (x (t - 1)) Y := hVC (t - 1) (by omega)
  have h3 : 3 ≤ yEdgeCount G Y (z :: x (t - 1) :: P) := by
    rw [yEdgeCount_def]
    have hsub : ({s(m, z), s(z, x (t - 1)), s(x (t - 1), q)} : Set (Sym2 V)) ⊆
        {e : Sym2 V | ∃ u ∈ z :: x (t - 1) :: P, ∃ v ∈ z :: x (t - 1) :: P,
          e = s(u, v) ∧ EdgeComplete G Y u v} := by
      rintro e (rfl | rfl | rfl)
      · exact ⟨m, hmC, z, by simp, rfl, hzm.symm, hmYC, hzYC⟩
      · exact ⟨z, by simp, x (t - 1), hx1C, rfl, hzadj (t - 1) (by omega), hzYC, hx1YC⟩
      · exact ⟨x (t - 1), hx1C, q, hqC, rfl, hqt1.symm, hx1YC, hqYC⟩
    have hcard : ({s(m, z), s(z, x (t - 1)), s(x (t - 1), q)} : Set (Sym2 V)).ncard = 3 := by
      refine Set.ncard_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h => absurd h hmnez, fun h => absurd h hcompl1.1.symm⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h => absurd h hcompl1.1.symm, fun h => absurd h hcompl2.1⟩
      · simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun _ => (hqnex (t - 1) (by omega)).symm, fun h => absurd h.symm hqnez⟩
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  exact ⟨hzYC, z :: x (t - 1) :: P, isWheel_of_three_yEdges hC hClen6 hYne hYanti hCY h3⟩

end PaperLib.PerfectGraph
