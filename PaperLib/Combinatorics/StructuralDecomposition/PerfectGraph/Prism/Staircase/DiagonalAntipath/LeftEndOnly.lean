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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.ComplementStaircase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.AntipathFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.CompleteInteriorVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.InteriorEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.LeftStarEnd
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.StripFacts
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Only the first antipath end sees its banister end

Assume `q₁` sees `a₀` and `q_k` misses `b₀`. The interior edge `t-u` near `b₀` and an odd antihole
argument show that `q_k` is complete to `A`. Applying this to every step makes `C` empty. Then the
complement contains a larger staircase, which contradicts strong maximality.

## Main results

* `stars_of_diagonal_antipath_of_adj_left_end`: the ends are stars

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}
/-- Every vertex of a step-connected strip lies on the first rung of some step. -/
private theorem exists_step_first [Finite V] {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {v : V} (hv : v ∈ A ∪ B ∪ C) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ v ∈ R₁ := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hv₁ | hv₂⟩ := hS.exists_step v hv
  · exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hv₁⟩
  · exact ⟨a₂, R₂, b₂, a₁, R₁, b₁, isStep_symm hs, hv₂⟩

/-- If `q_k` is not a right star, then `q_k` is complete to `A`. -/
private theorem vertexComplete_left_of_not_rightStar [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A C B R₀ b₀ w ∧ RightDiagonal G A C B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A C B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A C B a₀ R₀ q₁)
    (hqk : RightDiagonal G A C B a₀ R₀ qk ∧ ¬ LeftDiagonal G A C B R₀ b₀ qk)
    (hleft : IsLeftStar G A C B q₁) (hqa₀ : G.Adj q₁ a₀) (hqkb₀ : ¬ G.Adj qk b₀)
    (hqodd : Odd q.length) (ht₀ : ∃ t ∈ interior R₀, VertexComplete G t {w : V | w ∈ q})
    (hnright : ¬ IsRightStar G A C B qk) :
    VertexComplete G qk A := by
  classical
  have := Fintype.ofFinite V
  have hS := hK.1.1.stepConnected
  have hban := hK.1.1.isBanister
  have hne : q₁ ≠ qk := endpoint_ne hq₁ hqk
  have hq2 : 2 ≤ q.length := by
    have hpos := path_length_pos hq.isPathList
    by_contra hc
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (by omega : q.length = 1)
    have h1 : x = q₁ := by simpa using hq.head?_eq
    have hk : x = qk := by simpa using hq.getLast?_eq
    exact hne (h1.symm.trans hk)
  have hmajor : MajorForStaircase G A C B R₀ qk := by
    obtain ⟨j, hj, -⟩ := existsUnique_staircase_vertex_case G hG hK4 hprism
      hbreaker A C B a₀ b₀ R₀ hK.1 qk hqk.1.1
    fin_cases j
    · exfalso
      rcases hj.2.2 with hr | hnB
      · exact hnright hr
      · exact hnB (fun b hb => hqk.1.2 b (Or.inl hb))
    · exact hj.1
    · exfalso
      rcases hj with hl | hr
      · obtain ⟨b, hb⟩ := hS.nonempty.2
        exact hl.1.anticomplete b (Or.inl hb) (hqk.1.2 b (Or.inl hb))
      · exact hnright hr.1
  obtain ⟨aneigh, haneighA, hqkaneigh⟩ := hmajor.exists_adj_left
  intro a haA
  by_contra hqka
  let A₁ : Set V := {x : V | x ∈ A ∧ G.Adj qk x}
  let A₂ : Set V := {x : V | x ∈ A ∧ ¬ G.Adj qk x}
  have hAunion : A₁ ∪ A₂ = A := by
    ext x
    simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq]
    by_cases hx : G.Adj qk x <;> simp [hx]
  have hAdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun _ ⟨_, hx⟩ ⟨_, hnx⟩ => hnx hx
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hend₁, hend₂⟩ :=
    hS.exists_step_of_partition A₁ A₂ (Or.inl hAunion) hAdisj ⟨aneigh, haneighA, hqkaneigh⟩
      ⟨a, haA, hqka⟩
  have ha₁A₁ : a₁ ∈ A₁ := hend₁.elim id fun hb =>
    (Set.disjoint_left.mp hS.disjoint.1 hb.1 hstep.rung₁.right_mem).elim
  have ha₂A₂ : a₂ ∈ A₂ := hend₂.elim id fun hb =>
    (Set.disjoint_left.mp hS.disjoint.1 hb.1 hstep.rung₂.right_mem).elim
  obtain ⟨_, u, _, huit, _, _, _, _, huQ, huq₁, -⟩ :=
    exists_interior_edge_of_diagonal_antipath G hG A C B a₀ b₀ R₀ hK
      q q₁ qk hq hqint hq₁ hqk hleft hqa₀ hqodd ht₀ hqkb₀ a₁ b₁ a₂ b₂ R₁ R₂ hstep ha₁A₁.2
  have huout : u ∉ q := fun huq =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 huq
      (Or.inl (interior_subset huit))
  have ha₂out : a₂ ∉ q := fun haq =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 haq
      (Or.inr (Or.inl (Or.inl ha₂A₂.1)))
  have hoddHole : IsHoleList Gᶜ (a₂ :: u :: q) := by
    apply isHoleList_of_path_add_two_vertices hq (by rw [pathLength.eq_1]; omega)
    · exact (G.compl_adj u q₁).2 ⟨fun he => huout (he ▸ mem_of_head?_eq_some hq.head?_eq), huq₁⟩
    · exact (G.compl_adj a₂ qk).2
        ⟨fun he => ha₂out (he ▸ mem_of_getLast?_eq_some hq.getLast?_eq), fun h => ha₂A₂.2 h.symm⟩
    · exact (G.compl_adj u a₂).2
        ⟨fun he => hban.notMem u (interior_subset huit) (he ▸ Or.inl (Or.inl ha₂A₂.1)),
          hban.interior_anticomplete huit (Or.inl (Or.inl ha₂A₂.1))⟩
    · exact huout
    · exact ha₂out
    · exact fun hc => hc.2 (huQ qk ⟨mem_of_getLast?_eq_some hq.getLast?_eq, hne.symm⟩)
    · exact fun hc => hc.2 (hq₁.1.2 a₂ (Or.inl ha₂A₂.1)).symm
    · intro z hz hc
      exact hc.2 (huQ z ⟨interior_subset hz, ((mem_interior_iff_of_pathFrom hq).1 hz).2.1⟩)
    · intro z hz hc
      exact hc.2 ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 (interior_subset hz)
        ((mem_interior_iff_of_pathFrom hq).1 hz).2.2).2 a₂ (Or.inl ha₂A₂.1)).symm
  have heven := hG.compl.even_of_isHoleList hoddHole
  simp only [holeLength, List.length_cons] at heven
  obtain ⟨k, hk⟩ := heven
  obtain ⟨m, hm⟩ := hqodd
  omega

/-- When `C` is empty and `q_k` is complete to `A`, adjoining `u` and `t` produces a larger
staircase in the complement `Gᶜ`. -/
private theorem exists_larger_compl_staircase [Finite V] {G : SimpleGraph V}
    {A B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A (∅ : Set V) B a₀ R₀ b₀)
    {q : List V} {q₁ qk : V} (hq : IsAntipathFrom G q q₁ qk)
    (hqint : ∀ w ∈ interior q,
      LeftDiagonal G A ∅ B R₀ b₀ w ∧ RightDiagonal G A ∅ B a₀ R₀ w)
    (hq₁ : LeftDiagonal G A ∅ B R₀ b₀ q₁ ∧ ¬ RightDiagonal G A ∅ B a₀ R₀ q₁)
    (hqk : RightDiagonal G A ∅ B a₀ R₀ qk ∧ ¬ LeftDiagonal G A ∅ B R₀ b₀ qk)
    (hleft : IsLeftStar G A ∅ B q₁) (hqkb₀ : ¬ G.Adj qk b₀) (hqodd : Odd q.length)
    (hqkA : VertexComplete G qk A)
    {t u : V} (htint : t ∈ interior R₀) (huit : u ∈ interior R₀)
    (htu : G.Adj t u) (hub₀ : G.Adj u b₀) (htb₀ : ¬ G.Adj t b₀)
    (htQ : VertexComplete G t {w : V | w ∈ q})
    (huQ : VertexComplete G u {w : V | w ∈ q ∧ w ≠ q₁}) (huq₁ : ¬ G.Adj u q₁) :
    ∃ (A' C' B' : Set V) (a₀' : V) (R' : List V) (b₀' : V),
      IsStaircase Gᶜ A' C' B' a₀' R' b₀' ∧ (A ∪ B ∪ (∅ : Set V)) ⊂ (A' ∪ B' ∪ C') := by
  have hS := hK.1.1.stepConnected
  have hban := hK.1.1.isBanister
  let T : List V := q ++ [b₀]
  have hb₀outq : b₀ ∉ q := fun hbq =>
    not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hbq
      (Or.inl (mem_of_getLast?_eq_some hban.isPathFrom.getLast?_eq))
  have hTb : IsPathFrom Gᶜ T q₁ b₀ := isPathFrom_concat hq
    ((G.compl_adj b₀ qk).2
      ⟨fun he => hb₀outq (he ▸ mem_of_getLast?_eq_some hq.getLast?_eq), fun h => hqkb₀ h.symm⟩)
    hb₀outq fun z hz hzk hc =>
      hc.2 ((leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hz hzk).2 b₀ (Or.inr rfl)).symm
  have hTlen : 3 ≤ pathLength T := by
    have hq2 : 2 ≤ q.length := two_le_length_of_ne hq (endpoint_ne hq₁ hqk)
    rw [pathLength.eq_1]
    simp only [T, List.length_append, List.length_singleton]
    obtain ⟨k, hk⟩ := hqodd
    omega
  have hTout : ∀ z ∈ T, z ∉ A ∪ B := fun z hz hAB => by
    rcases List.mem_append.1 hz with hzq | hzb
    · exact not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 hzq
        (Or.inr (by simpa using hAB))
    · exact hban.isRightStar.notMem ((List.mem_singleton.mp hzb) ▸ (by simpa using hAB))
  have hTint : ∀ z ∈ interior T, VertexComplete G z (A ∪ B) := by
    intro z hzint w hw
    have hzq : z ∈ q := (List.mem_append.1 (interior_subset hzint)).elim id fun h =>
      (((mem_interior_iff_of_pathFrom hTb).1 hzint).2.2 (List.mem_singleton.mp h)).elim
    have hzq₁ : z ≠ q₁ := ((mem_interior_iff_of_pathFrom hTb).1 hzint).2.1
    rcases hw with hwA | hwB
    · by_cases hzk : z = qk
      · exact hzk ▸ hqkA w hwA
      · exact (leftDiagonal_of_mem_ne_last hq hqint hq₁.1 hzq hzk).2 w (Or.inl hwA)
    · exact (rightDiagonal_of_mem_ne_first hq hqint hqk.1 hzq hzq₁).2 w (Or.inl hwB)
  have huoutAB : u ∉ A ∪ B := fun hu =>
    hban.notMem u (interior_subset huit) (by simpa using hu)
  have htoutAB : t ∉ A ∪ B := fun ht =>
    hban.notMem t (interior_subset htint) (by simpa using ht)
  have huT : u ∉ T := fun hu => (List.mem_append.1 hu).elim
    (fun huq => not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 huq
      (Or.inl (interior_subset huit)))
    (fun hub => ((mem_interior_iff_of_pathFrom hban.isPathFrom).1 huit).2.2
      (List.mem_singleton.mp hub))
  have htT : t ∉ T := fun ht => (List.mem_append.1 ht).elim
    (fun htq => not_mem_staircase_of_mem_diagonal_antipath hq hqint hq₁.1 hqk.1 htq
      (Or.inl (interior_subset htint)))
    (fun htb => ((mem_interior_iff_of_pathFrom hban.isPathFrom).1 htint).2.2
      (List.mem_singleton.mp htb))
  have hQ : IsPathFrom Gᶜ (u :: (T ++ [t])) u t := isPathFrom_cons_concat hTb
    ((G.compl_adj u q₁).2 ⟨fun he => huT (he ▸ mem_of_head?_eq_some hTb.head?_eq), huq₁⟩)
    ((G.compl_adj t b₀).2 ⟨fun he => htT (he ▸ mem_of_getLast?_eq_some hTb.getLast?_eq), htb₀⟩)
    (fun hc => hc.2 htu.symm) htu.ne' huT htT
    (fun z hz hzq₁ hc => (List.mem_append.1 hz).elim
      (fun hzq => hc.2 (huQ z ⟨hzq, hzq₁⟩))
      (fun hzb => hc.2 ((List.mem_singleton.mp hzb) ▸ hub₀)))
    (fun z hz hzb₀ hc => (List.mem_append.1 hz).elim
      (fun hzq => hc.2 (htQ z hzq))
      (fun hzb => hzb₀ (List.mem_singleton.mp hzb)))
  have hnew := staircase_compl_of_outer_path G A B u t q₁ b₀ T (u :: (T ++ [t]))
    hS hleft hban.isRightStar hTb hTlen hTout hTint huoutAB htoutAB huT htT htu.symm
    (fun _ hz => hban.interior_anticomplete huit (by simpa using hz))
    (fun _ hz => hban.interior_anticomplete htint (by simpa using hz)) hQ rfl
  refine ⟨B ∪ {u}, ∅, A ∪ {t}, q₁, T, b₀, hnew, (Set.ssubset_iff_of_subset ?_).2
    ⟨u, Or.inl (Or.inl (Or.inr rfl)), by simpa using huoutAB⟩⟩
  rintro z ((hzA | hzB) | hz0)
  · exact Or.inl (Or.inr (Or.inl hzA))
  · exact Or.inl (Or.inl (Or.inl hzB))
  · exact hz0.elim

/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism and no 1-breaker. Let the
staircase be strongly maximal, and let `q₁-⋯-q_k` be an antipath whose interior vertices are
left-diagonal and right-diagonal, with `q₁` left-diagonal and not right-diagonal and `q_k`
right-diagonal and not left-diagonal. If `q₁` sees `a₀` and `q_k` misses `b₀`, then `q₁` is a left
star and `q_k` is a right star. -/
theorem stars_of_diagonal_antipath_of_adj_left_end [Finite V]
    (G : SimpleGraph V) (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (hbreaker : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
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
    IsLeftStar G A C B q₁ ∧ IsRightStar G A C B qk := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hqodd, t₀, ht₀int, ht₀Q⟩ :=
    odd_and_exists_complete_interior_vertex G hG hprism
      A C B a₀ b₀ R₀ hK q q₁ qk hq hqint hq₁ hqk hqa₀ hqkb₀
  have hleft := isLeftStar_first_of_complete_interior G hG hK4 hprism
    A C B a₀ b₀ R₀ hK q q₁ qk hq hqint hq₁ hqk hqa₀ hqkb₀ t₀ ht₀int ht₀Q
  refine ⟨hleft, ?_⟩
  by_contra hnright
  have hS := hK.1.1.stepConnected
  have hqkA := vertexComplete_left_of_not_rightStar hG hK4 hprism hbreaker hK hq hqint hq₁ hqk
    hleft hqa₀ hqkb₀ hqodd ⟨t₀, ht₀int, ht₀Q⟩ hnright
  obtain ⟨aA, haA⟩ := hS.nonempty.1
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, haR₁⟩ := exists_step_first hS (Or.inl (Or.inl haA))
  obtain ⟨t, u, htint, huit, htu, hub₀, htb₀, htQ, huQ, huq₁, _⟩ :=
    exists_interior_edge_of_diagonal_antipath G hG A C B a₀ b₀ R₀ hK
      q q₁ qk hq hqint hq₁ hqk hleft hqa₀ hqodd ⟨t₀, ht₀int, ht₀Q⟩ hqkb₀
      a₁ b₁ a₂ b₂ R₁ R₂ hstep (hstep.rung₁.eq_left aA haR₁ haA ▸ hqkA aA haA)
  have hCempty : C = ∅ := Set.eq_empty_iff_forall_notMem.2 fun c hcC => by
    obtain ⟨c₁, P₁, d₁, c₂, P₂, d₂, hs, hcP₁⟩ := exists_step_first hS (Or.inr hcC)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hP₁one⟩ :=
      exists_interior_edge_of_diagonal_antipath G hG A C B a₀ b₀ R₀ hK
        q q₁ qk hq hqint hq₁ hqk hleft hqa₀ hqodd ⟨t₀, ht₀int, ht₀Q⟩ hqkb₀
        c₁ d₁ c₂ d₂ P₁ P₂ hs (hqkA c₁ hs.rung₁.left_mem)
    have hcne₁ : c ≠ c₁ := fun he =>
      Set.disjoint_left.mp hS.disjoint.2.1 (he ▸ hs.rung₁.left_mem) hcC
    have hcned₁ : c ≠ d₁ := fun he =>
      Set.disjoint_left.mp hS.disjoint.2.2 (he ▸ hs.rung₁.right_mem) hcC
    have hcint := (mem_interior_iff_index hs.rung₁.isPathFrom).1
      ((mem_interior_iff_of_pathFrom hs.rung₁.isPathFrom).2 ⟨hcP₁, hcne₁, hcned₁⟩)
    obtain ⟨i, hi, hi1, hi2, -⟩ := hcint
    rw [pathLength.eq_1] at hP₁one
    omega
  subst C
  have hnnew := hK.2.resolve_left Set.not_nonempty_empty
  exact hnnew (exists_larger_compl_staircase hK hq hqint hq₁ hqk hleft hqkb₀ hqodd hqkA
    htint huit htu hub₀ htb₀ htQ huQ huq₁)

end PaperLib.PerfectGraph
