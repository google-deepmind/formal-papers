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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar

/-!
# An interior vertex complete to the antipath

When `q₁` sees `a₀` and `q_k` misses `b₀`, the antipath has an odd number of vertices, and some
interior vertex of the banister is complete to it. This follows from parity and the Roussel–Rubio
lemma.

## Main results

* `odd_and_exists_complete_interior_vertex`: the parity and the complete vertex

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

/-- Three vertices with edges `x-y` and `y-z` and no edge `x-z` form an induced path. -/
private theorem path_three {G : SimpleGraph V} {x y z : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hxz' : x ≠ z) :
    IsPathList G [x, y, z] := by
  have hxy' := hxy.ne
  have hyz' := hyz.ne
  have hxzsym : ¬ G.Adj z x := fun h => hxz h.symm
  refine ⟨by simp, by simp [hxy', hyz', hxz'], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [hxy, hxy.symm, hyz, hyz.symm, hxz, hxzsym]

/-- The ends of a banister of length at least three are nonadjacent. -/
private theorem banister_ends_nonadjacent
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hR3 : 3 ≤ pathLength R₀) :
    ¬ G.Adj a₀ b₀ := by
  have hlen : 4 ≤ R₀.length := by rw [pathLength.eq_1] at hR3; omega
  have h := path_ends_not_adj hban.isPathFrom.isPathList (by omega)
  have h0 : R₀[0]'(by omega) = a₀ := getElem_zero_of_head? hban.isPathFrom.head?_eq (by omega)
  have hl : R₀[R₀.length - 1]'(by omega) = b₀ :=
    getElem_last_of_getLast? hban.isPathFrom.getLast?_eq (by omega)
  simpa [h0, hl] using h

/-- An antipath with distinct ends has at least two vertices. -/
private theorem two_le_length_of_antipath_ne {G : SimpleGraph V} {q : List V} {q₁ qk : V}
    (hq : IsAntipathFrom G q q₁ qk) (hne : q₁ ≠ qk) : 2 ≤ q.length := by
  have hpos := path_length_pos hq.isPathList
  by_contra hc
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : q.length = 1)
  have h1 : x = q₁ := by simpa using hq.head?_eq
  have h2 : x = qk := by simpa using hq.getLast?_eq
  exact hne (h1.symm.trans h2)

/-- Gluing `q` with `[b₀, a₀, b]` in `Gᶜ` yields an antihole, forcing `q.length` to be odd. -/
private theorem odd_length_of_diagonal_antipath
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ b : V} {R₀ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hR3 : 3 ≤ pathLength R₀)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧ ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqa₀ : G.Adj q₁ a₀) (hqkb₀ : ¬ G.Adj qk b₀)
    (hbB : b ∈ B) (hq₁b : ¬ G.Adj q₁ b) : Odd q.length := by
  have hR4 : 4 ≤ R₀.length := by rw [pathLength.eq_1] at hR3; omega
  have hq2 : 2 ≤ q.length := two_le_length_of_antipath_ne hq (endpoint_ne hq₁ hqk)
  have ha₀b₀ : ¬ G.Adj a₀ b₀ := banister_ends_nonadjacent hban hR3
  have ha₀b₀ne : a₀ ≠ b₀ := isPathFrom_ends_ne hban.isPathFrom (by omega)
  have hbout : b ∉ q := fun hbq =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hbq
      (Or.inr (Or.inl (Or.inr hbB)))
  have ha₀out : a₀ ∉ q := fun ha =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 ha
      (Or.inl (List.mem_of_mem_head? hban.isPathFrom.head?_eq))
  have hb₀out : b₀ ∉ q := fun hbq =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hbq
      (Or.inl (List.mem_of_mem_getLast? hban.isPathFrom.getLast?_eq))
  have hb₀b : G.Adj b₀ b := hban.isRightStar.complete b hbB
  have hRb : IsPathFrom Gᶜ [b₀, a₀, b] b₀ b := by
    have e1 : Gᶜ.Adj b₀ a₀ := (G.compl_adj b₀ a₀).2 ⟨ha₀b₀ne.symm, fun h => ha₀b₀ h.symm⟩
    have e2 : Gᶜ.Adj a₀ b := (G.compl_adj a₀ b).2
      ⟨fun he => hban.isLeftStar.notMem (he ▸ Or.inl (Or.inr hbB)),
        hban.isLeftStar.anticomplete b (Or.inl hbB)⟩
    have e3 : ¬ Gᶜ.Adj b₀ b := fun h => ((G.compl_adj b₀ b).1 h).2 hb₀b
    exact ⟨path_three e1 e2 e3 hb₀b.ne, rfl, by simp⟩
  have hcross : ∀ z ∈ q, ∀ y ∈ [b₀, a₀, b],
      (Gᶜ.Adj z y ↔ (z = qk ∧ y = b₀) ∨ (z = q₁ ∧ y = b)) := by
    intro z hz y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with hy | hy | hy
    · subst y
      by_cases hzk : z = qk
      · subst z
        exact iff_of_true ((G.compl_adj qk b₀).2 ⟨fun he => hb₀out (he.symm ▸ hz), hqkb₀⟩)
          (Or.inl ⟨rfl, rfl⟩)
      · have hadj := (leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hz hzk).2 b₀ (Or.inr rfl)
        exact iff_of_false (fun hc => ((G.compl_adj z b₀).1 hc).2 hadj)
          (fun h => h.elim (fun h => hzk h.1) (fun h => hb₀b.ne h.2))
    · subst y
      have hadj : G.Adj z a₀ := by
        by_cases hz₁ : z = q₁
        · exact hz₁ ▸ hqa₀
        · exact (rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 a₀ (Or.inr rfl)
      exact iff_of_false (fun hc => ((G.compl_adj z a₀).1 hc).2 hadj)
        (by
          rintro (⟨-, h⟩ | ⟨-, h⟩)
          · exact ha₀b₀ne h
          · exact hban.isLeftStar.notMem (h ▸ Or.inl (Or.inr hbB)))
    · subst y
      by_cases hz₁ : z = q₁
      · subst z
        exact iff_of_true ((G.compl_adj q₁ b).2 ⟨fun he => hbout (he.symm ▸ hz), hq₁b⟩)
          (Or.inr ⟨rfl, rfl⟩)
      · have hadj := (rightDiagonal_of_mem_ne_first hq hqint hqk.1 hz hz₁).2 b (Or.inl hbB)
        exact iff_of_false (fun hc => ((G.compl_adj z b).1 hc).2 hadj)
          (fun h => h.elim (fun h => hb₀b.ne h.2.symm) (fun h => hz₁ h.1))
  have hhole : IsHoleList Gᶜ (q ++ [b₀, a₀, b]) :=
    glue_hole hq hRb
      (fun z hz hzmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hzmem
        rcases hzmem with hz0 | hza | hzb
        · subst z; exact hb₀out hz
        · subst z; exact ha₀out hz
        · subst z; exact hbout hz)
      hcross (by simp only [List.length_cons, List.length_nil]; omega)
  have hev := hG.compl.even_of_isHoleList hhole
  simp only [List.length_append, List.length_cons, List.length_nil] at hev
  obtain ⟨k, hk⟩ := hev
  exact ⟨k - 2, by omega⟩

/-- Some interior vertex of the banister is complete to `q.dropLast`. -/
private theorem exists_interior_complete_dropLast [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hS : StepConnected G A C B) (hban : IsBanister G A C B a₀ R₀ b₀)
    (hR3 : 3 ≤ pathLength R₀) (hRodd : Odd (pathLength R₀))
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧ ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqa₀ : G.Adj q₁ a₀) :
    ∃ t ∈ interior R₀, VertexComplete G t {z : V | z ∈ q ∧ z ≠ qk} := by
  classical
  have hq2 : 2 ≤ q.length := two_le_length_of_antipath_ne hq (endpoint_ne hq₁ hqk)
  have ha₀b₀ : ¬ G.Adj a₀ b₀ := banister_ends_nonadjacent hban hR3
  let X : Set V := {z : V | z ∈ q.dropLast}
  have hXanti : AnticonnectedSet G X := by
    apply connectedSet_setOf_mem_of_isPathList
    rw [List.dropLast_eq_take]
    exact isPathList_take hq.isPathList (by omega)
  have hXmem : ∀ z : V, z ∈ X ↔ z ∈ q ∧ z ≠ qk := by
    intro z
    dsimp only [X]
    rw [Set.mem_ofPred_eq, mem_dropLast_iff hq.nodup hq.ne_nil]
    have hlast : q.getLast hq.ne_nil = qk :=
      Option.some_injective _ ((List.getLast?_eq_some_getLast hq.ne_nil).symm.trans hq.getLast?_eq)
    rw [hlast]
  have hRoutX : ∀ z ∈ R₀, z ∉ X := fun z hzR hzX =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 ((hXmem z).1 hzX).1
      (Or.inl hzR)
  have ha₀X : VertexComplete G a₀ X := by
    intro z hzX
    obtain ⟨hzq, -⟩ := (hXmem z).1 hzX
    by_cases hz₁ : z = q₁
    · exact hz₁ ▸ hqa₀.symm
    · exact ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 hzq hz₁).2 a₀ (Or.inr rfl)).symm
  have hb₀X : VertexComplete G b₀ X := fun z hzX =>
    let ⟨hzq, hzk⟩ := (hXmem z).1 hzX
    ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hzq hzk).2 b₀ (Or.inr rfl)).symm
  have hexedge : ∃ u ∈ R₀, ∃ v ∈ R₀, EdgeComplete G X u v := by
    by_contra hno
    obtain ⟨a, haA⟩ := hS.nonempty.1
    have haX : VertexComplete G a X := fun z hzX =>
      let ⟨hzq, hzk⟩ := (hXmem z).1 hzX
      ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hzq hzk).2 a (Or.inl haA)).symm
    obtain ⟨w, hwint, haw⟩ := exists_interior_adj_of_vertexComplete G hG X hXanti
      R₀ a₀ b₀ hban.isPathFrom hRoutX hRodd ha₀X hb₀X hno a haX
    exact hban.interior_anticomplete hwint (Or.inl (Or.inl haA)) haw.symm
  obtain ⟨u, huR, v, hvR, huv, huX, hvX⟩ := hexedge
  have hXeq : X = {z : V | z ∈ q ∧ z ≠ qk} := Set.ext hXmem
  rw [hXeq] at huX hvX
  by_cases hua : u = a₀
  · refine ⟨v, (mem_interior_iff_of_pathFrom hban.isPathFrom).2 ⟨hvR, ?_, ?_⟩, hvX⟩
    · exact fun hva => huv.ne (hua.trans hva.symm)
    · exact fun hvb => ha₀b₀ (hua ▸ hvb ▸ huv)
  · by_cases hub : u = b₀
    · refine ⟨v, (mem_interior_iff_of_pathFrom hban.isPathFrom).2 ⟨hvR, ?_, ?_⟩, hvX⟩
      · exact fun hva => ha₀b₀ (hva ▸ hub ▸ huv.symm)
      · exact fun hvb => huv.ne (hub.trans hvb.symm)
    · exact ⟨u, (mem_interior_iff_of_pathFrom hban.isPathFrom).2 ⟨huR, hua, hub⟩, huX⟩

/-- An interior vertex `t` of the banister that is complete to `q \ {qk}` must also see `qk`. -/
private theorem adj_last_of_interior_complete_dropLast
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ b t : V} {R₀ : List V}
    (hban : IsBanister G A C B a₀ R₀ b₀) (hbB : b ∈ B) (htint : t ∈ interior R₀)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧ ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqodd : Odd q.length) (hq₁b : ¬ G.Adj q₁ b)
    (htX : VertexComplete G t {z : V | z ∈ q ∧ z ≠ qk}) : G.Adj t qk := by
  have hne : q₁ ≠ qk := endpoint_ne hq₁ hqk
  have hq2 : 2 ≤ q.length := two_le_length_of_antipath_ne hq hne
  have hbout : b ∉ q := fun hbq =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hbq
      (Or.inr (Or.inl (Or.inr hbB)))
  by_contra htqk
  have htout : t ∉ q := fun htq =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 htq
      (Or.inl (interior_subset htint))
  have htb : ¬ G.Adj t b := hban.interior_anticomplete htint (Or.inl (Or.inr hbB))
  have hanti := isHoleList_of_path_add_two_vertices (G := Gᶜ) hq (by rw [pathLength.eq_1]; omega)
    ((G.compl_adj b q₁).2 ⟨fun he => hbout (he ▸ List.mem_of_mem_head? hq.head?_eq),
      fun h => hq₁b h.symm⟩)
    ((G.compl_adj t qk).2 ⟨fun he => htout (he ▸ List.mem_of_mem_getLast? hq.getLast?_eq), htqk⟩)
    ((G.compl_adj b t).2 ⟨fun he => hban.notMem t (interior_subset htint)
      (he.symm ▸ Or.inl (Or.inr hbB)), fun h => htb h.symm⟩)
    hbout htout
    (fun hc => ((G.compl_adj b qk).1 hc).2 (hqk.1.2 b (Or.inl hbB)).symm)
    (fun hc => ((G.compl_adj t q₁).1 hc).2 (htX q₁ ⟨List.mem_of_mem_head? hq.head?_eq, hne⟩))
    (fun z hzint hc => ((G.compl_adj b z).1 hc).2
      ((rightDiagonal_of_mem_ne_first hq hqint hqk.1 (interior_subset hzint)
        ((mem_interior_iff_of_pathFrom hq).1 hzint).2.1).2 b (Or.inl hbB)).symm)
    (fun z hzint hc => ((G.compl_adj t z).1 hc).2
      (htX z ⟨interior_subset hzint, ((mem_interior_iff_of_pathFrom hq).1 hzint).2.2⟩))
  have hev := hG.compl.even_of_isHoleList hanti
  rw [length_cons_cons_eq_pathLength_add_three b t hq.ne_nil] at hev
  obtain ⟨ke, hke⟩ := hev
  obtain ⟨ko, hko⟩ := hqodd
  rw [pathLength.eq_1] at hke
  omega

/-- Let `G` be Berge with no even prism. Let the staircase be strongly maximal, and
let `q₁-⋯-q_k` be an antipath whose interior vertices are left-diagonal and right-diagonal, with
`q₁` left-diagonal and not right-diagonal and `q_k` right-diagonal and not left-diagonal. If `q₁`
sees `a₀` and `q_k` misses `b₀`, then `q` has an odd number of vertices and some interior vertex of
the banister is complete to `q`. -/
theorem odd_and_exists_complete_interior_vertex [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (q : List V) (q₁ qk : V) (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧
      ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧
      ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hqa₀ : G.Adj q₁ a₀) (hqkb₀ : ¬ G.Adj qk b₀) :
    Odd q.length ∧ ∃ t ∈ interior R₀, VertexComplete G t {z : V | z ∈ q} := by
  classical
  have hstair := hK.1.1
  have hS := hstair.stepConnected
  have hban := hstair.isBanister
  have hRodd : Odd (pathLength R₀) :=
    (odd_rungs_and_odd_banister G hG hprism A C B hS a₀ b₀ R₀ hban).2
  have hmissB : ∃ b ∈ B, ¬ G.Adj q₁ b := by
    by_contra hno
    push Not at hno
    exact hq₁.2 ⟨hq₁.1.1, fun z hz => hz.elim (hno z) (fun e => e ▸ hqa₀)⟩
  obtain ⟨b, hbB, hq₁b⟩ := hmissB
  have hqodd : Odd q.length := odd_length_of_diagonal_antipath hG hban hstair.three_le_length
    hq hqint hq₁ hqk hqa₀ hqkb₀ hbB hq₁b
  obtain ⟨t, htint, htX⟩ := exists_interior_complete_dropLast hG hS hban hstair.three_le_length
    hRodd hq hqint hq₁ hqk hqa₀
  have htqk : G.Adj t qk := adj_last_of_interior_complete_dropLast hG hban hbB htint hq hqint
    hq₁ hqk hqodd hq₁b htX
  refine ⟨hqodd, t, htint, fun z hz => ?_⟩
  by_cases hzk : z = qk
  · exact hzk ▸ htqk
  · exact htX z ⟨hz, hzk⟩

end PaperLib.PerfectGraph
