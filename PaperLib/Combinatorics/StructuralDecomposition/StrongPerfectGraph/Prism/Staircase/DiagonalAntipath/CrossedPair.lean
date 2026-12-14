/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# A crossed pair from the antipath ends

When neither antipath end sees its banister end and `q_k` has a neighbour in `A`, the Roussel–Rubio
lemma shows that the antipath has only its two ends. It also gives `a₁ ∈ A` and `b₁ ∈ B`,
nonadjacent, with `q_k` adjacent to `a₁` and `q₁` adjacent to `b₁`. Neither end has a neighbour in
the interior of the banister.

## Main results

* `exists_crossed_pair_of_adj_A`: the crossed pair

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- In the setting of `exists_crossed_pair_of_adj_A`, `q₁` is adjacent to `b₁`. Otherwise
`b₁-q₁-⋯-q_k-b₀` is an antipath, and with `a₁` it closes up to an antihole. This antihole is odd,
since `q` has an even number of vertices. -/
private theorem adj_q₁_b₁_of_crossed {G : SimpleGraph V} (hG : IsBerge G) {A C B : Set V}
    {a₀ b₀ : V} {R₀ q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk) (hq2 : 2 ≤ q.length)
    (hqint : ∀ w ∈ interior q, LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧ ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqkb₀ : ¬ G.Adj qk b₀) {a₁ : V} (ha₁A : a₁ ∈ A) (hqka₁ : G.Adj qk a₁)
    (hS : StepConnected G A C B) (hban : IsBanister G A C B a₀ R₀ b₀) (hb₀out : b₀ ∉ q)
    (hqeven : Even q.length) {b₁ : V} (hb₁B : b₁ ∈ B) (ha₁b₁ : ¬G.Adj a₁ b₁) (ha₁neb₁ : a₁ ≠ b₁) :
    G.Adj q₁ b₁ := by
  classical
  set Q := {z | z ∈ q}
  by_contra hq₁b₁
  have hb₁out : b₁ ∉ q := by
    intro h
    exact not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 h (Or.inr (Or.inl
        (Or.inr hb₁B)))
  let L : List V := b₁ :: (q ++ [b₀])
  have hL : IsPathFrom Gᶜ L b₁ b₀ := by
    dsimp [L]
    apply isPathFrom_cons_concat hq
    · exact (G.compl_adj b₁ q₁).2 ⟨fun he => hb₁out
        (he ▸ mem_of_head?_eq_some hq.2.1), fun h =>
            hq₁b₁ h.symm⟩
    · exact (G.compl_adj b₀ qk).2 ⟨fun he => hb₀out
        (he ▸ mem_of_getLast?_eq_some hq.2.2), fun h =>
            hqkb₀ h.symm⟩
    · intro hc
      exact hc.2 (hban.isRightStar.complete b₁ hb₁B).symm
    · exact (hban.isRightStar.complete b₁ hb₁B).ne'
    · exact hb₁out
    · exact hb₀out
    · intro z hz hz₁ hc
      exact hc.2 ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2
        b₁ (Or.inl hb₁B)).symm
    · intro z hz hzk hc
      exact hc.2 ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hz hzk).2
        b₀ (Or.inr rfl)).symm
  have ha₁outL : a₁ ∉ L := by
    intro h
    simp only [L, List.mem_cons, List.mem_append] at h
    rcases h with hab | h
    · exact ha₁neb₁ hab
    · rcases h with hqmem | hb
      · exact not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hqmem
          (Or.inr (Or.inl (Or.inl ha₁A)))
      · rcases hb with hb | hb
        · exact hban.isRightStar.notMem (hb.symm ▸ Or.inl (Or.inl ha₁A))
        · simp at hb
  have ha₁b₀ : ¬ G.Adj a₁ b₀ := fun h =>
    hban.isRightStar.anticomplete a₁ (Or.inl ha₁A) h.symm
  have hh : IsHoleList Gᶜ (a₁ :: L) := by
    apply isHoleList_of_path_add_vertex hL
      (by rw [pathLength.eq_1]; simp only [L, List.length_cons, List.length_append]; omega)
    · exact (G.compl_adj a₁ b₁).2 ⟨fun he =>
        Set.disjoint_left.mp hS.disjoint.1 ha₁A (he ▸ hb₁B), ha₁b₁⟩
    · exact (G.compl_adj a₁ b₀).2 ⟨fun he => hban.isRightStar.notMem
        (he.symm ▸ Or.inl (Or.inl ha₁A)), ha₁b₀⟩
    · exact ha₁outL
    · intro z hz hc
      have hzmem := interior_subset hz
      simp only [L, List.mem_cons, List.mem_append] at hzmem
      have hzq : z ∈ q := by
        rcases hzmem with hzb | hzrest
        · exact (((mem_interior_iff_of_pathFrom hL).1
            hz).2.1 hzb).elim
        · rcases hzrest with hzq | hzb₀
          · exact hzq
          · rcases hzb₀ with hzb₀ | hzb₀
            · exact (((mem_interior_iff_of_pathFrom
                  hL).1
                hz).2.2 hzb₀).elim
            · simp at hzb₀
      by_cases hzk : z = qk
      · exact hc.2 (hzk ▸ hqka₁.symm)
      · exact hc.2 ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hzq hzk).2
          a₁ (Or.inl ha₁A)).symm
  have he := hG.compl.even_of_isHoleList hh
  have hoddL : Odd (holeLength (a₁ :: L)) := by
    obtain ⟨k, hk⟩ := hqeven
    refine ⟨k + 1, ?_⟩
    simp [holeLength, L]
    omega
  exact (Nat.not_even_iff_odd.mpr hoddL) he

/-- An antipath from `q₁` to `q_k` with at least two vertices, whose ends are adjacent in the
complement, has only these two vertices. -/
private theorem eq_pair_of_compl_adj {G : SimpleGraph V} {q : List V} {q₁ qk : V}
    (hq : IsAntipathFrom G q q₁ qk) (hq2 : 2 ≤ q.length) (hq₁qkC : Gᶜ.Adj q₁ qk) :
    q = [q₁, qk] := by
  have hq0 : q[0]'(by omega) = q₁ :=
    getElem_zero_of_head? hq.2.1 (by omega)
  have hqlast : q[q.length - 1]'(by omega) = qk :=
    getElem_last_of_getLast? hq.2.2 (by omega)
  have hqlen : q.length = 2 := by
    have hadj : Gᶜ.Adj (q[0]'(by omega)) (q[q.length - 1]'(by omega)) := by
      rw [hq0, hqlast]
      exact hq₁qkC
    rcases (hq.1.adj_iff
        (i := 0) (j := q.length - 1) (by omega) (by omega)).mp hadj with h | h <;>
      omega
  obtain ⟨r, s, hqrs⟩ := exists_eq_pair_of_length_eq_two hqlen
  have hr : r = q₁ := by simpa [hqrs] using hq.2.1
  have hs : s = qk := by simpa [hqrs] using hq.2.2
  simpa [hr, hs] using hqrs

/-- Let `R₀` be a path and let `P = a₁-R₀-b₁`. A vertex `x` whose neighbours on `P` are among the
first two and the last two vertices of `P` has no neighbour in the interior of `R₀`. -/
private theorem not_adj_interior_of_adj_ends {G : SimpleGraph V} {R₀ : List V} {a₀ b₀ a₁ b₁ x : V}
    (hR : IsPathFrom G R₀ a₀ b₀)
    (hx : ∀ (i : ℕ) (hi : i < (a₁ :: (R₀ ++ [b₁])).length),
      G.Adj x ((a₁ :: (R₀ ++ [b₁]))[i]'hi) → i = 0 ∨ i = 1 ∨
        i = (a₁ :: (R₀ ++ [b₁])).length - 2 ∨ i = (a₁ :: (R₀ ++ [b₁])).length - 1) :
    ∀ z ∈ interior R₀, ¬ G.Adj x z := by
  intro z hz hadj
  obtain ⟨k, hk, hk1, hk2, hkz⟩ := (mem_interior_iff_index hR).1 hz
  have hkP : k + 1 < (a₁ :: (R₀ ++ [b₁])).length := by
    rw [List.length_cons, List.length_append, List.length_singleton]; omega
  have hPk : (a₁ :: (R₀ ++ [b₁]))[k + 1]'hkP = z := by
    rw [List.getElem_cons_succ, List.getElem_append_left hk]
    exact hkz
  have h := hx (k + 1) hkP (by rw [hPk]; exact hadj)
  simp only [List.length_cons, List.length_append] at h
  omega

/-- The leap case of `exists_crossed_pair_of_adj_A`: two vertices of `q` form a leap for the path
`a₁-R₀-b₁`. Then the two ends of the leap are `q₁` and `q_k`, so `q = [q₁, q_k]`, and neither has a
neighbour in the interior of `R₀`. -/
private theorem crossed_pair_of_leap {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk) (hq2 : 2 ≤ q.length)
    (hqint : ∀ w ∈ interior q, LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    {a₁ : V} (ha₁A : a₁ ∈ A) (hqka₁ : G.Adj qk a₁) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hne : q₁ ≠ qk) {b₁ : V} (hb₁B : b₁ ∈ B) (ha₁b₁ : ¬G.Adj a₁ b₁) (hq₁b₁ : G.Adj q₁ b₁)
    (hP5 : 5 ≤ pathLength (a₁ :: (R₀ ++ [b₁])))
    (hleap : 5 ≤ pathLength (a₁ :: (R₀ ++ [b₁])) ∧ ∃ a ∈ {z | z ∈ q}, ∃ b ∈ {z | z ∈ q},
      IsLeapForPath G (a₁ :: (R₀ ++ [b₁])) a b) :
    ∃ a₁ ∈ A, ∃ b₁ ∈ B, G.Adj qk a₁ ∧ G.Adj q₁ b₁ ∧ ¬G.Adj a₁ b₁ ∧ q = [q₁, qk] ∧
      (∀ z ∈ interior R₀, ¬G.Adj q₁ z) ∧ ∀ z ∈ interior R₀, ¬G.Adj qk z := by
  classical
  set Q := {z | z ∈ q}
  set P := a₁ :: (R₀ ++ [b₁])
  obtain ⟨-, x, hxQ, y, hyQ, hleap⟩ := hleap
  obtain ⟨-, -, hxyne, hxynon, hxadj, hyadj⟩ := hleap
  have hP6 : 6 ≤ P.length := by
    rw [pathLength.eq_1] at hP5
    omega
  have hPlen : P.length = R₀.length + 2 := by simp [P]
  have hRpos : 0 < R₀.length :=
    path_length_pos hban.isPathFrom.1
  have hRzero : R₀[0]'hRpos = a₀ :=
    getElem_zero_of_head? hban.isPathFrom.2.1 hRpos
  have hRlast : R₀[R₀.length - 1]'(by omega) = b₀ :=
    getElem_last_of_getLast? hban.isPathFrom.2.2 hRpos
  have hPget : ∀ (k : ℕ) (hk : k < R₀.length) (hkP : k + 1 < P.length),
      P[k + 1]'hkP = R₀[k]'hk := by
    intro k hk hkP
    dsimp [P]
    rw [List.getElem_append_left hk]
  have hPone : P[1]'(by omega) = a₀ := by
    calc
      P[1]'(by omega) = R₀[0]'hRpos := hPget 0 hRpos (by omega)
      _ = a₀ := hRzero
  have hPpenult : P[P.length - 2]'(by omega) = b₀ := by
    calc
      P[P.length - 2]'(by omega) = P[(R₀.length - 1) + 1]'(by omega) :=
        getElem_eq_index P _ _ (by omega)
      _ = R₀[R₀.length - 1]'(by omega) := hPget _ (by omega) (by omega)
      _ = b₀ := hRlast
  have hxb₀ : ¬ G.Adj x b₀ := by
    intro hxb
    have hxat : G.Adj x (P[P.length - 2]'(by omega)) := by
      rw [hPpenult]
      exact hxb
    rcases (hxadj (P.length - 2) (by omega)).mp hxat with h | h | h <;> omega
  have hya₀ : ¬ G.Adj y a₀ := by
    intro hya
    have hyat : G.Adj y (P[1]'(by omega)) := by
      rw [hPone]
      exact hya
    rcases (hyadj 1 (by omega)).mp hyat with h | h | h <;> omega
  have hxq : x ∈ q := by simpa [Q] using hxQ
  have hyq : y ∈ q := by simpa [Q] using hyQ
  have hxend : x = q₁ ∨ x = qk := by
    by_cases hx₁ : x = q₁
    · exact Or.inl hx₁
    by_cases hxk : x = qk
    · exact Or.inr hxk
    have hxint : x ∈ interior q :=
      (mem_interior_iff_of_pathFrom hq).2
        ⟨hxq, hx₁, hxk⟩
    exact (hxb₀ ((hqint x hxint).1.2 b₀ (Or.inr rfl))).elim
  have hyend : y = q₁ ∨ y = qk := by
    by_cases hy₁ : y = q₁
    · exact Or.inl hy₁
    by_cases hyk : y = qk
    · exact Or.inr hyk
    have hyint : y ∈ interior q :=
      (mem_interior_iff_of_pathFrom hq).2
        ⟨hyq, hy₁, hyk⟩
    exact (hya₀ ((hqint y hyint).2.2 a₀ (Or.inr rfl))).elim
  have hends : (x = q₁ ∧ y = qk) ∨ (x = qk ∧ y = q₁) := by
    rcases hxend with hx₁ | hxk <;> rcases hyend with hy₁ | hyk
    · exact (hxyne (hx₁.trans hy₁.symm)).elim
    · exact Or.inl ⟨hx₁, hyk⟩
    · exact Or.inr ⟨hxk, hy₁⟩
    · exact (hxyne (hxk.trans hyk.symm)).elim
  have hq₁qk : ¬ G.Adj q₁ qk := by
    rcases hends with ⟨hx₁, hyk⟩ | ⟨hxk, hy₁⟩
    · simpa [hx₁, hyk] using hxynon
    · intro hadj
      exact hxynon (by simpa [hxk, hy₁] using hadj.symm)
  have hqshape : q = [q₁, qk] :=
    eq_pair_of_compl_adj hq hq2 ((G.compl_adj q₁ qk).2 ⟨hne, hq₁qk⟩)
  have hxNoInt := not_adj_interior_of_adj_ends hban.isPathFrom (x := x) fun i hi h => by
    have h' := (hxadj i hi).mp h
    -- spell the goal out as a disjunction of equations, which `omega` can read
    change i = 0 ∨ i = 1 ∨ i = P.length - 2 ∨ i = P.length - 1
    omega
  have hyNoInt := not_adj_interior_of_adj_ends hban.isPathFrom (x := y) fun i hi h => by
    have h' := (hyadj i hi).mp h
    -- spell the goal out as a disjunction of equations, which `omega` can read
    change i = 0 ∨ i = 1 ∨ i = P.length - 2 ∨ i = P.length - 1
    omega
  refine ⟨a₁, ha₁A, b₁, hb₁B, hqka₁, hq₁b₁, ha₁b₁, hqshape, ?_⟩
  rcases hends with ⟨hx₁, hyk⟩ | ⟨hxk, hy₁⟩
  · exact ⟨by simpa [hx₁] using hxNoInt, by simpa [hyk] using hyNoInt⟩
  · exact ⟨by simpa [hy₁] using hyNoInt, by simpa [hxk] using hxNoInt⟩

/-- Under the hypotheses of `exists_crossed_pair_of_adj_A`, the antipath `q` has an even number of
vertices. Otherwise `b₀-a₀-q₁-⋯-q_k-b₀` is an odd antihole: `a₀` misses `q₁`, `b₀` misses `q_k`,
and every other vertex of `q` is adjacent to both `a₀` and `b₀`, since it is left-diagonal or
right-diagonal. -/
private theorem even_length_of_diagonal_antipath {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ q₁ qk : V} {R₀ q : List V} (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁) (hqk : RightDiagonal G A C B a₀ R₀ qk)
    (hne : q₁ ≠ qk) (hq2 : 2 ≤ q.length) (hqa₀ : ¬ G.Adj q₁ a₀) (hqkb₀ : ¬ G.Adj qk b₀)
    (ha₀b₀ : ¬ G.Adj a₀ b₀) (ha₀b₀ne : a₀ ≠ b₀) (ha₀out : a₀ ∉ q) (hb₀out : b₀ ∉ q) :
    Even q.length := by
  have hh : IsHoleList Gᶜ (b₀ :: a₀ :: q) := by
    apply isHoleList_of_path_add_two_vertices hq
      (by rw [pathLength.eq_1]; omega)
    · exact (G.compl_adj a₀ q₁).2 ⟨fun he => ha₀out
        (he ▸ mem_of_head?_eq_some hq.2.1), fun h => hqa₀ h.symm⟩
    · exact (G.compl_adj b₀ qk).2 ⟨fun he => hb₀out
        (he ▸ mem_of_getLast?_eq_some hq.2.2), fun h =>
            hqkb₀ h.symm⟩
    · exact (G.compl_adj a₀ b₀).2 ⟨ha₀b₀ne, ha₀b₀⟩
    · exact ha₀out
    · exact hb₀out
    · intro hc
      exact hc.2 ((rightDiagonal_of_mem_ne_first hq hqint hqk
        (mem_of_getLast?_eq_some hq.2.2) hne.symm).2 a₀
          (Or.inr rfl)).symm
    · intro hc
      exact hc.2 ((leftDiagonal_of_mem_ne_last hq hqint hq₁
        (mem_of_head?_eq_some hq.2.1) hne).2 b₀
          (Or.inr rfl)).symm
    · intro z hz hc
      have hzq := interior_subset hz
      have hz₁ := (mem_interior_iff_of_pathFrom hq).1
          hz |>.2.1
      exact hc.2 ((rightDiagonal_of_mem_ne_first hq hqint hqk hzq hz₁).2
        a₀ (Or.inr rfl)).symm
    · intro z hz hc
      have hzq := interior_subset hz
      have hzk := (mem_interior_iff_of_pathFrom hq).1
          hz |>.2.2
      exact hc.2 ((leftDiagonal_of_mem_ne_last hq hqint hq₁ hzq hzk).2
        b₀ (Or.inr rfl)).symm
  have he := hG.compl.even_of_isHoleList hh
  simp only [holeLength, List.length_cons] at he
  obtain ⟨k, hk⟩ := he
  exact ⟨k - 1, by omega⟩

/-- Adding `a₁ ∈ A` in front of the banister `a₀-R₀-b₀` and a nonneighbour `b₁ ∈ B` of `a₁` at
its end gives a path from `a₁` to `b₁`. -/
private theorem isPathFrom_cons_banister {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a₁ b₁ : V}
    {R₀ : List V} (hAB : Disjoint A B) (hban : IsBanister G A C B a₀ R₀ b₀) (ha₁A : a₁ ∈ A)
    (hb₁B : b₁ ∈ B) (ha₁b₁ : ¬ G.Adj a₁ b₁) : IsPathFrom G (a₁ :: (R₀ ++ [b₁])) a₁ b₁ := by
  have ha₁R₀ : a₁ ∉ R₀ := fun h => hban.notMem a₁ h (Or.inl (Or.inl ha₁A))
  have hb₁R₀ : b₁ ∉ R₀ := fun h => hban.notMem b₁ h (Or.inl (Or.inr hb₁B))
  have ha₁a₀ : G.Adj a₁ a₀ := (hban.isLeftStar.complete a₁ ha₁A).symm
  have hb₁b₀ : G.Adj b₁ b₀ := (hban.isRightStar.complete b₁ hb₁B).symm
  have ha₁b₀ : ¬ G.Adj a₁ b₀ := fun h =>
    hban.isRightStar.anticomplete a₁ (Or.inl ha₁A) h.symm
  have hb₁a₀ : ¬ G.Adj b₁ a₀ := fun h =>
    hban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) h.symm
  apply isPathFrom_cons_concat hban.isPathFrom
  · exact ha₁a₀
  · exact hb₁b₀
  · exact ha₁b₁
  · exact fun he => Set.disjoint_left.mp hAB ha₁A (he ▸ hb₁B)
  · exact ha₁R₀
  · exact hb₁R₀
  · intro z hz hza₀ hadj
    by_cases hzb₀ : z = b₀
    · exact ha₁b₀ (hzb₀ ▸ hadj)
    · have hzint : z ∈ interior R₀ :=
        (mem_interior_iff_of_pathFrom hban.isPathFrom).2
          ⟨hz, hza₀, hzb₀⟩
      exact hban.interior_anticomplete hzint (Or.inl (Or.inl ha₁A)) hadj.symm
  · intro z hz hzb₀ hadj
    by_cases hza₀ : z = a₀
    · exact hb₁a₀ (hza₀ ▸ hadj)
    · have hzint : z ∈ interior R₀ :=
        (mem_interior_iff_of_pathFrom hban.isPathFrom).2
          ⟨hz, hza₀, hzb₀⟩
      exact hban.interior_anticomplete hzint (Or.inl (Or.inr hb₁B)) hadj.symm

/-- A vertex of `a₁-R₀-b₁`, with `a₁ ∈ A` and `b₁ ∈ B`, is a vertex of the staircase. -/
private theorem mem_staircaseVertices_of_mem_cons {A C B : Set V} {R₀ : List V} {a₁ b₁ z : V}
    (ha₁A : a₁ ∈ A) (hb₁B : b₁ ∈ B) (hzP : z ∈ a₁ :: (R₀ ++ [b₁])) :
    z ∈ staircaseVertices A C B R₀ := by
  simp only [List.mem_cons, List.mem_append] at hzP
  rcases hzP with rfl | hzR | rfl | hzb
  · exact Or.inr (Or.inl (Or.inl ha₁A))
  · exact Or.inl hzR
  · exact Or.inr (Or.inl (Or.inr hb₁B))
  · simp at hzb

/-- Let `R₀` be a path from `a₀` to `b₀`. A vertex `z` of `a₁-R₀-b₁` is `a₁` or `b₁`, provided `z`
is neither `a₀`, nor `b₀`, nor in the interior of `R₀`. -/
private theorem eq_or_eq_of_mem_cons_banister {G : SimpleGraph V} {R₀ : List V} {a₀ b₀ a₁ b₁ z : V}
    (hR : IsPathFrom G R₀ a₀ b₀) (hzP : z ∈ a₁ :: (R₀ ++ [b₁])) (hza₀ : z ≠ a₀) (hzb₀ : z ≠ b₀)
    (hzint : z ∉ interior R₀) : z = a₁ ∨ z = b₁ := by
  simp only [List.mem_cons, List.mem_append] at hzP
  rcases hzP with hza | hzR | hzb | hzb
  · exact Or.inl hza
  · exact (hzint ((mem_interior_iff_of_pathFrom hR).2 ⟨hzR, hza₀, hzb₀⟩)).elim
  · exact Or.inr hzb
  · simp at hzb

/-- The two ends `a₀` and `b₀` of the banister of a staircase are distinct and nonadjacent, since
the banister is a path with at least four vertices. -/
private theorem not_adj_and_ne_ends {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hstair : IsStaircase G A C B a₀ R₀ b₀) : ¬ G.Adj a₀ b₀ ∧ a₀ ≠ b₀ := by
  have hban := hstair.isBanister
  have hlen : 4 ≤ R₀.length := by
    have hR3 := hstair.three_le_length
    rw [pathLength.eq_1] at hR3
    omega
  have hn := path_ends_not_adj hban.isPathFrom.1 (by omega)
  have h0 : R₀[0]'(by omega) = a₀ :=
    getElem_zero_of_head? hban.isPathFrom.2.1 (by omega)
  have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
    getElem_last_of_getLast? hban.isPathFrom.2.2 (by omega)
  exact ⟨by simpa [h0, hl] using hn,
    isPathFrom_ends_ne hban.isPathFrom (hstair.three_le_length.trans' (by omega))⟩

/-- Let `G` be Berge with no even prism and no 2-breaker. Let the staircase be strongly maximal, and
let `q₁-⋯-q_k` be an antipath whose interior vertices are left-diagonal and right-diagonal, with
`q₁` left-diagonal and not right-diagonal and `q_k` right-diagonal and not left-diagonal. If `q₁`
misses `a₀`, `q_k` misses `b₀`, and `q_k` has a neighbour in `A`, then `q = [q₁, q_k]`, there are
nonadjacent `a₁ ∈ A` and `b₁ ∈ B` with `q_k` adjacent to `a₁` and `q₁` adjacent to `b₁`, and neither
`q₁` nor `q_k` has a neighbour in the interior of the banister. -/
theorem exists_crossed_pair_of_adj_A [Finite V]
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
    (a₁ : V) (ha₁A : a₁ ∈ A) (hqka₁ : G.Adj qk a₁) :
    ∃ a₁ ∈ A, ∃ b₁ ∈ B,
      G.Adj qk a₁ ∧ G.Adj q₁ b₁ ∧ ¬ G.Adj a₁ b₁ ∧
      q = [q₁, qk] ∧
      (∀ z ∈ interior R₀, ¬ G.Adj q₁ z) ∧
      (∀ z ∈ interior R₀, ¬ G.Adj qk z) := by
  classical
  let Q : Set V := {z : V | z ∈ q}
  have hstair : IsStaircase G A C B a₀ R₀ b₀ := hK.1.1
  have hS : StepConnected G A C B := hstair.stepConnected
  have hban : IsBanister G A C B a₀ R₀ b₀ := hstair.isBanister
  have hne : q₁ ≠ qk := endpoint_ne hq₁ hqk
  have hq2 : 2 ≤ q.length := by
    have hpos := path_length_pos hq.1
    by_contra hc
    have hlen : q.length = 1 := by omega
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
    have h1 : x = q₁ := by simpa using hq.2.1
    have hk : x = qk := by simpa using hq.2.2
    exact hne (h1.symm.trans hk)
  obtain ⟨ha₀b₀, ha₀b₀ne⟩ := not_adj_and_ne_ends hstair
  have ha₀out : a₀ ∉ q := by
    intro h
    exact not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 h
      (Or.inl (mem_of_head?_eq_some hban.isPathFrom.2.1))
  have hb₀out : b₀ ∉ q := by
    intro h
    exact not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 h
      (Or.inl (mem_of_getLast?_eq_some hban.isPathFrom.2.2))
  have hqeven : Even q.length :=
    even_length_of_diagonal_antipath hG hq hqint hq₁.1 hqk.1 hne hq2 hqa₀ hqkb₀ ha₀b₀ ha₀b₀ne
      ha₀out hb₀out
  obtain ⟨b₁, hb₁B, ha₁b₁⟩ :=
    exists_nonneighbour_in_B hS ha₁A
  have ha₁neb₁ : a₁ ≠ b₁ := fun he =>
    Set.disjoint_left.mp hS.disjoint.1 ha₁A (he ▸ hb₁B)
  have hq₁b₁ : G.Adj q₁ b₁ :=
    adj_q₁_b₁_of_crossed hG hq hq2 hqint hq₁ hqk hqkb₀ ha₁A hqka₁ hS hban hb₀out hqeven hb₁B ha₁b₁
      ha₁neb₁
  have ha₁Q : VertexComplete G a₁ Q := by
    intro z hz
    by_cases hzk : z = qk
    · simpa [hzk] using hqka₁.symm
    · exact ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hz hzk).2
        a₁ (Or.inl ha₁A)).symm
  have hb₁Q : VertexComplete G b₁ Q := by
    intro z hz
    by_cases hz₁ : z = q₁
    · simpa [hz₁] using hq₁b₁.symm
    · exact ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2
        b₁ (Or.inl hb₁B)).symm
  have hQanti : AnticonnectedSet G Q :=
    anticonnectedSet_setOf_mem_of_isAntipathList hq.1
  have hQout : ∀ z ∈ Q, z ∉ staircaseVertices A C B R₀ :=
    fun z hz => not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hz
  have ha₀notQ : ¬ VertexComplete G a₀ Q := fun hc =>
    hqa₀ (hc q₁ (mem_of_head?_eq_some hq.2.1)).symm
  have hb₀notQ : ¬ VertexComplete G b₀ Q := fun hc =>
    hqkb₀ (hc qk (mem_of_getLast?_eq_some hq.2.2)).symm
  have hnoIntQ : ∀ z ∈ interior R₀, ¬ VertexComplete G z Q := by
    intro z hz hzc
    apply h2breaker
    exact ⟨A, C, B, a₀, R₀, b₀, Q, hK, ⟨hQout, hQanti⟩,
      ⟨⟨a₁, ha₁A, ha₁Q⟩, ⟨b₁, hb₁B, hb₁Q⟩⟩,
      ⟨ha₀notQ, hb₀notQ⟩, ⟨z, interior_subset hz, hzc⟩⟩
  let P : List V := a₁ :: (R₀ ++ [b₁])
  have hP : IsPathFrom G P a₁ b₁ := isPathFrom_cons_banister hS.disjoint.1 hban ha₁A hb₁B ha₁b₁
  have hPodd : Odd (pathLength P) := by
    have hRodd := (odd_rungs_and_odd_banister G hG hprism A C B hS
      a₀ b₀ R₀ hban).2
    obtain ⟨k, hk⟩ := hRodd
    refine ⟨k + 1, ?_⟩
    simp [P, pathLength] at hk ⊢
    omega
  have hP5 : 5 ≤ pathLength P := by
    simp only [P, pathLength, List.length_cons, List.length_append]
    have := hstair.three_le_length
    rw [pathLength.eq_1] at this
    omega
  have hPout : ∀ z ∈ P, z ∉ Q := fun z hzP hzQ =>
    hQout z hzQ (mem_staircaseVertices_of_mem_cons ha₁A hb₁B hzP)
  have honlyP : ∀ z ∈ P, VertexComplete G z Q → z = a₁ ∨ z = b₁ :=
    fun z hzP hzc => eq_or_eq_of_mem_cons_banister hban.isPathFrom hzP
      (fun h => ha₀notQ (h ▸ hzc)) (fun h => hb₀notQ (h ▸ hzc)) (fun hz => hnoIntQ z hz hzc)
  have hrr := completeEdge_or_leap_or_short_antipath G hG Q hQanti P a₁ b₁ hP hPout
    hPodd ha₁Q hb₁Q
  rcases hrr with hedge | hleap | hshort
  · obtain ⟨u, huP, v, hvP, huv, huQ, hvQ⟩ := hedge
    have huend := honlyP u huP huQ
    have hvend := honlyP v hvP hvQ
    rcases huend with rfl | rfl <;> rcases hvend with rfl | rfl
    · exact (G.irrefl huv).elim
    · exact (ha₁b₁ huv).elim
    · exact (ha₁b₁ huv.symm).elim
    · exact (G.irrefl huv).elim
  · exact crossed_pair_of_leap hq hq2 hqint ha₁A hqka₁ hban hne hb₁B ha₁b₁ hq₁b₁ hP5 hleap
  · omega

end PaperLib.PerfectGraph
