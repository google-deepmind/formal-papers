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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.DiagonalAntipath.StarEnds
import Mathlib.Tactic.TypeStar

/-!
# The right end sees the whole trajectory

For the optimal banister `r-R-b₀` and the trajectory `r-w₁-⋯-wₙ`, the right end `b₀` is complete to
the trajectory vertices. The second outcome of the trajectory theorem would give an antipath ending
at `b₀` whose prefix has a diagonal pattern that cannot occur.

## Main results

* `right_end_complete_trajectory`: `b₀` is complete to the trajectory tail

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Equal indices give equal list elements. -/
private theorem getElem_eq_of_index_eq' {l : List V} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i = j) :
    l[i] = l[j] := by
  subst j
  rfl

omit [Fintype V] [DecidableEq V] in
/-- An initial segment of an induced path is an induced path. -/
private theorem take_pathFrom {G : SimpleGraph V} {p : List V} {u v : V}
    (hp : IsPathFrom G p u v) {k : ℕ} (hk : k < p.length) :
    IsPathFrom G (p.take (k + 1)) u p[k] := by
  refine ⟨isPathList_take hp.1 (by omega), ?_, ?_⟩
  · obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
    rw [List.take_succ_cons]
    exact hp.2.1
  · rw [List.getLast?_eq_getElem?, List.length_take, min_eq_left (by omega),
      Nat.add_sub_cancel, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hk]

omit [Fintype V] [DecidableEq V] in
/-- A left star other than `a₀` that is adjacent to `b₀` is not a vertex of the staircase. -/
theorem leftStar_adj_rightEnd_outside
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ r : V} {R₀ : List V}
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hr : IsLeftStar G A C B r) (hrne : r ≠ a₀) (hrb : G.Adj r b₀) :
    r ∉ staircaseVertices A C B R₀ := by
  rintro (hrR | hrS)
  · have hrbne : r ≠ b₀ := hrb.ne
    have hrint : r ∈ interior R₀ :=
      (mem_interior_iff_of_pathFrom hK.isBanister.isPathFrom).mpr ⟨hrR, hrne, hrbne⟩
    obtain ⟨a, ha⟩ := hK.stepConnected.nonempty.1
    exact hK.isBanister.interior_anticomplete hrint (Or.inl (Or.inl ha)) (hr.complete a ha)
  · exact hr.notMem hrS

omit [DecidableEq V] [Fintype V] in
/-- Every interior vertex of the prefix `d.r :: d.w.take m` of a short antipath to `b₀` is both
left-diagonal and right-diagonal for the staircase. -/
private theorem interior_diagonal_of_short_antipath [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i m : ℕ}
    (hStair : IsStaircase G A C B a₀ R₀ b₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hmlt : m < d.w.length) (hm1 : 1 ≤ m)
    (hQfrom : IsAntipathFrom G (d.r :: (d.w.take m ++ [b₀])) d.r b₀)
    (hLfrom : IsAntipathFrom G (d.r :: d.w.take m) d.r (d.w[m - 1]'(by omega)))
    (hQlast : ∀ z ∈ d.r :: (d.w.take m ++ [b₀]),
      (Gᶜ.Adj z b₀ ↔ z = d.w[m - 1]'(by omega)))
    (hwmLast : d.w[d.w.length - 1]'(by omega) = d.last) :
    ∀ z ∈ interior (d.r :: d.w.take m),
      LeftDiagonal G A C B R₀ b₀ z ∧ RightDiagonal G A C B a₀ R₀ z := by
  have := Fintype.ofFinite V
  classical
  have hmle : m ≤ d.w.length := le_of_lt hmlt
  have ⟨⟨_, htrajNd, _⟩, _, _⟩ := d.trajectory_antipath
  have ⟨⟨_, hQnd, _⟩, _, _⟩ := hQfrom
  have hQeq : d.r :: (d.w.take m ++ [b₀]) = (d.r :: d.w.take m) ++ [b₀] := rfl
  intro z hz
  obtain ⟨hzmemL, hzneR, hzneWm⟩ := (mem_interior_iff_of_pathFrom hLfrom).mp hz
  have hzwtake : z ∈ d.w.take m := (List.mem_cons.mp hzmemL).resolve_left hzneR
  have hzw : z ∈ d.w := List.mem_of_mem_take hzwtake
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hzwtake
  have hlenTake : (d.w.take m).length = m := by rw [List.length_take, min_eq_left hmle]
  have hklt : k < m := by omega
  have hkw : k < d.w.length := by omega
  have hkzW : d.w[k]'hkw = z := by
    calc
      d.w[k] = (d.w.take m)[k] := (List.getElem_take).symm
      _ = z := hkz
  have hzneLast : z ≠ d.last := by
    intro heq
    have he : d.w[k]'hkw = d.w[d.w.length - 1]'(by omega) :=
      hkzW.trans (heq.trans hwmLast.symm)
    have := (List.Nodup.getElem_inj_iff htrajNd.tail).mp he
    omega
  have hzA := d.before_last_A_complete z hzw hzneLast
  have hzneB₀ : z ≠ b₀ := by
    rw [hQeq] at hQnd
    exact (List.nodup_append.mp hQnd).2.2 z hzmemL b₀ (List.mem_singleton_self b₀)
  have hzb₀ : G.Adj z b₀ := by
    by_contra hn
    have hc : Gᶜ.Adj z b₀ := (G.compl_adj z b₀).mpr ⟨hzneB₀, hn⟩
    have hzQ : z ∈ d.r :: (d.w.take m ++ [b₀]) := by
      rw [hQeq]
      exact List.mem_append_left _ hzmemL
    exact hzneWm ((hQlast z hzQ).mp hc)
  have hzout := bComplete_adj_left_not_mem_staircase hStair
    (d.w_B_complete z hzw) (d.a₀_complete_w z hzw).symm
  refine ⟨⟨hzout, ?_⟩, ⟨hzout, ?_⟩⟩
  · intro y hy
    rcases hy with hyA | rfl
    · exact hzA y hyA
    · exact hzb₀
  · intro y hy
    rcases hy with hyB | rfl
    · exact d.w_B_complete z hzw y hyB
    · exact (d.a₀_complete_w z hzw).symm

omit [DecidableEq V] [Fintype V] in
/-- A short trajectory antipath from `d.r` to `b₀` contradicts the diagonal-antipath theorem. -/
private theorem not_short_antipath_to_rightEnd [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V} {i m : ℕ}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    (hi : i < x.length)
    (hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hm1 : 1 ≤ m) (hmlt : m < d.w.length)
    (hQlist : IsAntipathList G (d.r :: (d.w.take m ++ [b₀]))) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hStair, _⟩, _⟩ := hK
  have ⟨hoptBan, _, _⟩ := d.optimal
  have ⟨⟨_, htrajNd, _⟩, _, htrajLast⟩ := d.trajectory_antipath
  let Q : List V := d.r :: (d.w.take m ++ [b₀])
  let L : List V := d.r :: d.w.take m
  let wm : V := d.w[m - 1]
  have hmle : m ≤ d.w.length := le_of_lt hmlt
  have hQfrom : IsAntipathFrom G Q d.r b₀ := by
    refine ⟨hQlist, rfl, ?_⟩
    have ht : d.w.take m ++ [b₀] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [List.getLast?_cons_of_ne_nil ht, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  have hQlen : Q.length = m + 2 := by
    simp only [Q, List.length_cons, List.length_append, List.length_take, List.length_nil,
      min_eq_left hmle]
  have hwmem : wm ∈ d.w := List.getElem_mem (by omega)
  have hwmLast : d.w[d.w.length - 1]'(by omega) = d.last := by
    have hwne : d.w ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_cons_of_ne_nil hwne] at htrajLast
    exact getElem_last_of_getLast? htrajLast (by omega)
  have hwmneLast : wm ≠ d.last := by
    intro heq
    have he : d.w[m - 1]'(by omega) = d.w[d.w.length - 1]'(by omega) :=
      heq.trans hwmLast.symm
    have := (List.Nodup.getElem_inj_iff htrajNd.tail).mp he
    omega
  have hwmA : VertexComplete G wm A := d.before_last_A_complete wm hwmem hwmneLast
  have hQm : Q[m]'(by omega) = wm := by
    cases m with
    | zero => omega
    | succ m =>
      simp only [Q, wm, List.getElem_cons_succ, Nat.add_sub_cancel]
      rw [List.getElem_append_left (by rw [List.length_take, min_eq_left hmle]; omega),
        List.getElem_take]
  have hQpen : Q[Q.length - 2]'(by omega) = wm :=
    (getElem_eq_of_index_eq' (by omega) (by omega) (by omega)).trans hQm
  have hQlast : ∀ z ∈ Q, (Gᶜ.Adj z b₀ ↔ z = wm) := by
    intro z hz
    rw [← hQpen]
    exact adj_last_iff_eq_penultimate hQfrom (by omega) hz
  have hLfrom : IsAntipathFrom G L d.r wm := by
    have ht := take_pathFrom hQfrom (k := m) (by omega)
    have htake : Q.take (m + 1) = L := by
      simp only [Q, L, List.take_succ_cons]
      congr 1
      rw [List.take_append_of_le_length (by rw [List.length_take, min_eq_left hmle]),
        List.take_take, min_self]
    rw [htake, hQm] at ht
    exact ht
  have hrb : G.Adj d.r b₀ :=
    isPathFrom_ends_adj_of_length_one hoptBan.isPathFrom d.R_length_one
  have hrne : d.r ≠ a₀ := by
    intro hre
    obtain ⟨-, -, j', hj', hj'eq, hj'non, -⟩ := d.birth_r
    have hj'j : j' = d.birthIndex := (List.Nodup.getElem_inj_iff hx.1.1).mp hj'eq
    subst j'
    exact hj'non (by simpa [hre] using (hprev d.birthIndex d.birth_before_bad).symm)
  have hrout := leftStar_adj_rightEnd_outside hStair hoptBan.isLeftStar hrne hrb
  have hrleft : LeftDiagonal G A C B R₀ b₀ d.r := by
    refine ⟨hrout, fun z hz => ?_⟩
    rcases hz with hzA | rfl
    · exact hoptBan.isLeftStar.complete z hzA
    · exact hrb
  have hrright : ¬ RightDiagonal G A C B a₀ R₀ d.r := by
    rintro ⟨-, hc⟩
    obtain ⟨b, hb⟩ := hStair.stepConnected.nonempty.2
    exact hoptBan.isLeftStar.anticomplete b (Or.inl hb) (hc b (Or.inl hb))
  have hwmout : wm ∉ staircaseVertices A C B R₀ :=
    bComplete_adj_left_not_mem_staircase hStair
      (d.w_B_complete wm hwmem) (d.a₀_complete_w wm hwmem).symm
  have hwmright : RightDiagonal G A C B a₀ R₀ wm := by
    refine ⟨hwmout, fun z hz => ?_⟩
    rcases hz with hzB | rfl
    · exact d.w_B_complete wm hwmem z hzB
    · exact (d.a₀_complete_w wm hwmem).symm
  have hwmBnon : ¬ G.Adj wm b₀ := by
    have hk : m - 1 < (d.w.take m).length := by
      rw [List.length_take, min_eq_left hmle]
      omega
    have hwmTake : wm ∈ d.w.take m := by
      have he : (d.w.take m)[m - 1]'hk = wm := List.getElem_take
      exact he ▸ List.getElem_mem hk
    have hwmQ : wm ∈ Q := List.mem_cons_of_mem _ (List.mem_append_left _ hwmTake)
    exact ((G.compl_adj wm b₀).mp ((hQlast wm hwmQ).mpr rfl)).2
  have hwmleft : ¬ LeftDiagonal G A C B R₀ b₀ wm := fun ⟨_, hc⟩ =>
    hwmBnon (hc b₀ (Or.inr rfl))
  have hInt := interior_diagonal_of_short_antipath hStair d hmlt hm1 hQfrom hLfrom hQlast hwmLast
  obtain ⟨-, hwmStar⟩ := stars_of_diagonal_antipath G hG hK4 heven h1br h2br
    A C B a₀ b₀ R₀ hK L d.r wm hLfrom hInt ⟨hrleft, hrright⟩ ⟨hwmright, hwmleft⟩
  obtain ⟨a, ha⟩ := hStair.stepConnected.nonempty.1
  exact hwmStar.anticomplete a (Or.inl ha) (hwmA a ha)

omit [DecidableEq V] [Fintype V] in
/-- Let the staircase `(A, C, B)` with banister `a₀-R₀-b₀` be strongly maximal, let `x` be a
right-sequence, and let `x[i]` be its first term not adjacent to `a₀`, with the data of
`OptimalTrajectoryData`. Then `b₀` is complete to the tail of the trajectory. -/
theorem right_end_complete_trajectory [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
    (h2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    {i : ℕ} (hi : i < x.length)
    (hprev : ∀ (j : ℕ) (hj : j < i), G.Adj x[j] a₀)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i) :
    VertexComplete G b₀ {z : V | z ∈ d.w} := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hStair, _⟩, _⟩ := hK
  have ⟨hoptBan, _, _⟩ := d.optimal
  have h13 := trajectoryConclusion_of_optimal_banister G hG hK4 heven h1br
    A C B a₀ b₀ R₀ hK x hx b₀ hStair.isBanister.isRightStar
      d.r d.R d.optimal d.w d.trajectory
  rcases h13.2 with hunique | hshort
  · have hbmem : b₀ ∈ d.R := (isPathFrom_ends_mem hoptBan.isPathFrom).2
    exact (hunique b₀ hbmem).mpr rfl
  · obtain ⟨-, m, -, hm1, hmlt, hQlist⟩ := hshort
    exact False.elim (not_short_antipath_to_rightEnd hG hK4 heven h1br h2br hK hx hi hprev d
      hm1 hmlt hQlist)

end PaperLib.PerfectGraph
