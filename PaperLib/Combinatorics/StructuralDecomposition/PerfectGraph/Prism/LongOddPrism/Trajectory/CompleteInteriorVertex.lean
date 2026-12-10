/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.EmptyMiddleClass
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.StaircaseEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TrajectoryAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.AntipathAcrossPath
import Mathlib.Tactic.TypeStar

/-!
# A complete vertex inside the banister

Suppose some vertex of the banister other than `b` is complete to the trajectory. The theorem on an
antipath across a path then shows that a short piece of the banister gives a staircase in the
complement. This contradicts strong maximality.

## Main results

* `false_of_complete_vertex_off_right_end`: such a vertex is impossible

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- When the middle class is empty, some vertex of `A` is adjacent to some vertex of `B`. -/
private theorem exists_adj_left_right_of_empty_middle
    {G : SimpleGraph V} {A B : Set V} (hS : StepConnected G A (∅ : Set V) B) :
    ∃ a₁ ∈ A, ∃ b₁ ∈ B, G.Adj a₁ b₁ := by
  obtain ⟨a₁, ha₁A⟩ := hS.nonempty.1
  obtain ⟨R₁, b₁, _, _, _, hstep⟩ := exists_step_with_left_end hS ha₁A
  have hR₁ : IsRungOfStrip G A (∅ : Set V) B a₁ R₁ b₁ := hstep.rung₁
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have hint : interior R₁ = [] := by
    rcases hh : interior R₁ with _ | ⟨z, rest⟩
    · rfl
    · exact absurd (hR₁.interior_mem z (by rw [hh]; exact List.mem_cons_self)) (Set.notMem_empty z)
  have hlenI := length_interior R₁
  rw [hint] at hlenI
  simp only [List.length_nil] at hlenI
  have hne : a₁ ≠ b₁ := fun he =>
    Set.disjoint_left.mp hS.disjoint.1 ha₁A (he ▸ hb₁B)
  have h2 : 2 ≤ R₁.length := by
    by_contra hlt
    have h1 : R₁.length = 1 := by
      have := path_length_pos hR₁.isPathFrom.1
      omega
    have hhead : R₁[0]'(by omega) = a₁ := getElem_zero_of_head? hR₁.isPathFrom.2.1 (by omega)
    have hlastR : R₁[R₁.length - 1]'(by omega) = b₁ :=
      getElem_last_of_getLast? hR₁.isPathFrom.2.2 (by omega)
    apply hne
    rw [← hhead, ← hlastR]
    exact getElem_congr rfl (by omega) (by omega)
  have hpl : pathLength R₁ = 1 := by simp only [pathLength]; omega
  exact ⟨a₁, ha₁A, b₁, hb₁B, isPathFrom_ends_adj_of_length_one hR₁.isPathFrom hpl⟩

omit [DecidableEq V] [Fintype V] in
/-- Prepending an adjacent pair from `B` and `A` to a proper initial segment of a banister gives a
path. -/
private theorem path_adjoin_left_right_take
    {G : SimpleGraph V} {A B : Set V} (hS : StepConnected G A (∅ : Set V) B)
    {a b a₁ b₁ : V} {R : List V} (hR : IsBanister G A (∅ : Set V) B a R b)
    (ha₁A : a₁ ∈ A) (hb₁B : b₁ ∈ B) (ha₁b₁ : G.Adj a₁ b₁)
    {m : ℕ} (hmR : m < R.length) (hmlt : m < R.length - 1) :
    IsPathList G (b₁ :: a₁ :: R.take (m + 1)) := by
  classical
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  have hRb : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.isPathFrom.2.2 hRpos
  have hRnodup : R.Nodup := path_nodup hR.isPathFrom.1
  have htakelen : (R.take (m + 1)).length = m + 1 := by simp only [List.length_take]; omega
  have htakeFrom : IsPathFrom G (R.take (m + 1)) a (R[m]'hmR) := by
    refine ⟨isPathList_take hR.isPathFrom.1 (by omega), ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take, hR0]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take]
      exact congrArg some (getElem_congr rfl (by omega) (by omega))
  have htakeint : ∀ z ∈ R.take (m + 1), z ≠ a → z ∈ interior R := by
    intro z hz hza
    obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_take] at hkz
    have hkR : k < R.length := by omega
    have hzb : z ≠ b := by
      intro he
      have heq : R[k]'hkR = R[R.length - 1]'(by omega) := by rw [hkz, he, hRb]
      have := (List.Nodup.getElem_inj_iff hRnodup).mp heq
      omega
    exact (mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨List.mem_of_mem_take hz, hza, hzb⟩
  have hcons1 : IsPathFrom G (a₁ :: R.take (m + 1)) a₁ (R[m]'hmR) := by
    refine isPathFrom_cons htakeFrom (hR.isLeftStar.complete a₁ ha₁A).symm ?_ ?_
    · intro hmem
      exact hR.notMem a₁ (List.mem_of_mem_take hmem) (Or.inl (Or.inl ha₁A))
    · intro z hz hza hadj
      exact hR.interior_anticomplete (htakeint z hz hza) (Or.inl (Or.inl ha₁A)) hadj.symm
  have hcons2 : IsPathFrom G (b₁ :: a₁ :: R.take (m + 1)) b₁ (R[m]'hmR) := by
    refine isPathFrom_cons hcons1 ha₁b₁.symm ?_ ?_
    · intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact Set.disjoint_left.mp hS.disjoint.1 ha₁A (h ▸ hb₁B)
      · exact hR.notMem b₁ (List.mem_of_mem_take h) (Or.inl (Or.inr hb₁B))
    · intro z hz hza hadj
      rcases List.mem_cons.mp hz with h | h
      · exact hza h
      · by_cases hza' : z = a
        · exact hR.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (hza' ▸ hadj).symm
        · exact hR.interior_anticomplete (htakeint z h hza') (Or.inl (Or.inr hb₁B)) hadj.symm
  exact hcons2.1

omit [DecidableEq V] [Fintype V] in
/-- Prepending a vertex of `A` to the reversed trajectory antipath gives an antipath from that
vertex to `a`. -/
private theorem antipath_cons_reverse_tail
    {G : SimpleGraph V} {A B : Set V} (hS : StepConnected G A (∅ : Set V) B)
    {a last a₁ : V} {w : List V} (hleft : IsLeftStar G A (∅ : Set V) B a)
    (hlast : IsRightStar G A (∅ : Set V) B last) (ha₁A : a₁ ∈ A)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B) :
    IsAntipathFrom G (a₁ :: (w.reverse ++ [a])) a₁ a := by
  have hrev : IsAntipathFrom G (w.reverse ++ [a]) last a := by
    have h := isPathFrom_reverse hanti
    rw [List.reverse_cons] at h
    exact h
  have ha₁a : G.Adj a₁ a := (hleft.complete a₁ ha₁A).symm
  have ha₁last : ¬ G.Adj a₁ last := fun h => hlast.anticomplete a₁ (Or.inl ha₁A) h.symm
  refine isPathFrom_cons hrev ?_ ?_ ?_
  · exact (G.compl_adj a₁ last).mpr ⟨fun he => hlast.notMem (Or.inl (Or.inl (he ▸ ha₁A))), ha₁last⟩
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact bComplete_not_mem_strip hS (hwB a₁ (List.mem_reverse.mp h)) (Or.inl (Or.inl ha₁A))
    · exact hleft.notMem ((List.mem_singleton.mp h) ▸ Or.inl (Or.inl ha₁A))
  · intro z hz hzl hadj
    rcases List.mem_append.mp hz with h | h
    · exact hadj.2 (hbeforeA z (List.mem_reverse.mp h) hzl a₁ ha₁A).symm
    · exact hadj.2 ((List.mem_singleton.mp h) ▸ ha₁a)

omit [DecidableEq V] [Fintype V] in
/-- Applying `antipath_across_path_nonedges` to `b₁ :: a₁ :: R.take (m + 1)` and `w.reverse`
yields `2 ≤ m` and characterizes all nonedges between the first five vertices of that path and
`w`. -/
private theorem adjoined_banister_nonedges [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A B : Set V} (hS : StepConnected G A (∅ : Set V) B)
    {a b last a₁ b₁ : V} {R w : List V} (hR : IsBanister G A (∅ : Set V) B a R b)
    (ha₁A : a₁ ∈ A) (hb₁B : b₁ ∈ B) (ha₁b₁ : G.Adj a₁ b₁)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hw3 : 3 ≤ w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hlast : IsRightStar G A (∅ : Set V) B last)
    {m : ℕ} (hmR : m < R.length) (hm1 : 1 ≤ m) (hmlt : m < R.length - 1)
    (hmW : VertexComplete G (R[m]'hmR) {u : V | u ∈ w}) :
    let L : List V := b₁ :: a₁ :: R.take (m + 1)
    5 ≤ L.length ∧ ∀ x ∈ L.take 5, ∀ y ∈ w,
      (¬ G.Adj x y ↔
        (x = a₁ ∧ y = last) ∨
        (x = a ∧ y = w[0]'(by omega)) ∨
        (x = R[1]'(by omega) ∧ y = last)) := by
  have := Fintype.ofFinite V
  classical
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastW : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  have hlastElem : w[w.length - 1]'(by omega) = last :=
    getElem_last_of_getLast? hlastW (by omega)
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  set L : List V := b₁ :: a₁ :: R.take (m + 1) with hLdef
  have hL : IsPathList G L := path_adjoin_left_right_take hS hR ha₁A hb₁B ha₁b₁ hmR hmlt
  have hLlen : L.length = m + 3 := by
    simp only [hLdef, List.length_cons, List.length_take]
    omega
  have hL1 : L[2 - 1]'(by omega) = a₁ := rfl
  have hL2 : L[2]'(by omega) = a := by
    simp only [hLdef, List.getElem_cons_succ, List.getElem_take]
    exact hR0
  have hLget : ∀ (k : ℕ) (hk : k + 2 < L.length), L[k + 2]'hk = R[k]'(by omega) := by
    intro k hk
    simp only [hLdef, List.getElem_cons_succ, List.getElem_take]
  have hQ : IsAntipathFrom G ((L[2 - 1]'(by omega)) :: (w.reverse ++ [L[2]'(by omega)]))
      (L[2 - 1]'(by omega)) (L[2]'(by omega)) := by
    rw [hL1, hL2]
    exact antipath_cons_reverse_tail hS hR.isLeftStar hlast ha₁A hanti hbeforeA hwB
  have hqleft : ∀ z ∈ w.reverse, ∃ y ∈ L.take (2 - 1), G.Adj z y := fun z hz =>
    ⟨b₁, by simp only [hLdef, List.take_succ_cons, List.take_zero, List.mem_singleton],
      hwB z (List.mem_reverse.mp hz) b₁ hb₁B⟩
  have hqright : ∀ z ∈ w.reverse, ∃ y ∈ L.drop (2 + 1), G.Adj z y := by
    intro z hz
    have hmDrop : R[m]'hmR ∈ L.drop 3 := by
      have hk : m - 1 < (L.drop 3).length := by rw [List.length_drop]; omega
      have hget : (L.drop 3)[m - 1]'hk = R[m]'hmR := by
        rw [List.getElem_drop]
        have hidx : 3 + (m - 1) = m + 2 := by omega
        rw [getElem_congr rfl hidx (by omega), hLget m (by omega)]
      exact hget ▸ List.getElem_mem hk
    exact ⟨R[m]'hmR, hmDrop, (hmW z (List.mem_reverse.mp hz)).symm⟩
  have hnrev : w.reverse.length = w.length := List.length_reverse
  rcases antipath_across_path_nonedges G hG L.length w.length 2 L w.reverse
      hL rfl (by omega) (by omega) hnrev (by omega) hodd hQ hqleft hqright with
    hleftout | ⟨hs3, hpat⟩
  · exact absurd hleftout.1 (by omega)
  refine ⟨by omega, fun x hx y hy => ?_⟩
  have hq0 : w.reverse[0]'(by rw [hnrev]; omega) = last := by
    rw [List.getElem_reverse]
    exact (getElem_congr rfl (by omega) (by omega)).trans hlastElem
  have hqn : w.reverse[w.length - 1]'(by rw [hnrev]; omega) = w[0]'(by omega) := by
    rw [List.getElem_reverse]
    exact getElem_congr rfl (by omega) (by omega)
  have hL3 : L[2 + 1]'(by omega) = R[1]'(by omega) := hLget 1 (by omega)
  have h0 :=
    hpat x (by simpa only [Nat.sub_self, List.drop_zero] using hx) y (List.mem_reverse.mpr hy)
  rw [hL1, hL2, hL3, hq0, hqn] at h0
  exact h0

omit [DecidableEq V] [Fintype V] in
/-- Applying the antipath-across-path theorem forces the first vertex of `R` complete to `w` to
occur at index `2`, and determines the adjacencies of `R[1]` in `w`. -/
private theorem first_complete_index_eq_two [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A B : Set V} (hS : StepConnected G A (∅ : Set V) B)
    {a b last : V} {R w : List V} (hR : IsBanister G A (∅ : Set V) B a R b)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hlast : IsRightStar G A (∅ : Set V) B last)
    {m : ℕ} (hmR : m < R.length) (hm1 : 1 ≤ m) (hmlt : m < R.length - 1)
    (hmW : VertexComplete G (R[m]'hmR) {u : V | u ∈ w})
    (hmmin : ∀ (k : ℕ) (hk : k < R.length), k < m →
      ¬ VertexComplete G (R[k]'hk) {u : V | u ∈ w}) :
    m = 2 ∧ ¬ G.Adj (R[1]'(by omega)) last ∧
      ∀ z ∈ w, z ≠ last → G.Adj (R[1]'(by omega)) z := by
  have := Fintype.ofFinite V
  classical
  have hw3 : 3 ≤ w.length := by obtain ⟨k, hk⟩ := hodd; omega
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastw : last ∈ w := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact mem_of_getLast?_eq_some h
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  have hRnodup : R.Nodup := path_nodup hR.isPathFrom.1
  obtain ⟨a₁, ha₁A, b₁, hb₁B, ha₁b₁⟩ := exists_adj_left_right_of_empty_middle hS
  set L : List V := b₁ :: a₁ :: R.take (m + 1) with hLdef
  have hLlen : L.length = m + 3 := by
    simp only [hLdef, List.length_cons, List.length_take]
    omega
  have hLget : ∀ (k : ℕ) (hk : k + 2 < L.length), L[k + 2]'hk = R[k]'(by omega) := by
    intro k hk
    simp only [hLdef, List.getElem_cons_succ, List.getElem_take]
  obtain ⟨hL5, hpat'⟩ : 5 ≤ L.length ∧ ∀ x ∈ L.take 5, ∀ y ∈ w,
      (¬ G.Adj x y ↔
        (x = a₁ ∧ y = last) ∨
        (x = a ∧ y = w[0]'(by omega)) ∨
        (x = R[1]'(by omega) ∧ y = last)) :=
    adjoined_banister_nonedges hG hS hR ha₁A hb₁B ha₁b₁ hanti hodd hw3 hbeforeA hwB hlast
      hmR hm1 hmlt hmW
  have hmemtake : ∀ (i : ℕ) (hi : i < L.length), i < 5 → (L[i]'hi) ∈ L.take 5 := by
    intro i hi h5
    have hlt : i < (L.take 5).length := by simp only [List.length_take]; omega
    have heq : (L.take 5)[i]'hlt = L[i]'hi := List.getElem_take
    exact heq ▸ List.getElem_mem hlt
  have hLne : ∀ z ∈ R, z ≠ a₁ := fun z hz he => hR.notMem z hz (he ▸ Or.inl (Or.inl ha₁A))
  have hm2 : m = 2 := by
    by_contra hne
    have hR2lt : 2 < R.length := by omega
    have hcomp : VertexComplete G (R[2]'hR2lt) {u : V | u ∈ w} := by
      intro y hy
      by_contra hadj
      have hx : R[2]'hR2lt ∈ L.take 5 :=
        (hLget 2 (by omega)) ▸ hmemtake 4 (by omega) (by omega)
      rcases (hpat' _ hx y hy).1 hadj with ⟨hx1, -⟩ | ⟨hx2, -⟩ | ⟨hx3, -⟩
      · exact hLne (R[2]'hR2lt) (List.getElem_mem hR2lt) hx1
      · have := (List.Nodup.getElem_inj_iff hRnodup).mp (hx2.trans hR0.symm)
        omega
      · have := (List.Nodup.getElem_inj_iff hRnodup).mp hx3
        omega
    exact hmmin 2 hR2lt (by omega) hcomp
  have hqmem : R[1]'(by omega) ∈ L.take 5 :=
    (hLget 1 (by omega)) ▸ hmemtake 3 (by omega) (by omega)
  refine ⟨hm2, (hpat' _ hqmem last hlastw).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
  intro z hz hzl
  by_contra hadj
  rcases (hpat' _ hqmem z hz).1 hadj with ⟨hx1, -⟩ | ⟨hx2, -⟩ | ⟨-, hy3⟩
  · exact hLne (R[1]'(by omega)) (List.getElem_mem (by omega)) hx1
  · have := (List.Nodup.getElem_inj_iff hRnodup).mp (hx2.trans hR0.symm)
    omega
  · exact hzl hy3

omit [DecidableEq V] [Fintype V] in
/-- When `R[2]` is complete to `w` and `R[1]` misses only `last` on `w`, adjoining `R[2]` and `R[1]`
in the complement enlarges the staircase and contradicts strong maximality. -/
private theorem false_of_complete_at_index_two [Finite V]
    {G : SimpleGraph V} {A B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A (∅ : Set V) B a₀ R₀ b₀)
    {a b last : V} {R w : List V} (hR : IsBanister G A (∅ : Set V) B a R b)
    (hanti : IsAntipathFrom G (a :: w) a last) (hlastw : last ∈ w) (hw3 : 3 ≤ w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B) (hbnotw : b ∉ w)
    (hlast : IsRightStar G A (∅ : Set V) B last)
    (hR2lt : 2 < R.length - 1)
    (hpW : VertexComplete G (R[2]'(by omega)) {u : V | u ∈ w})
    (hqmiss : ¬ G.Adj (R[1]'(by omega)) last)
    (hqbefore : ∀ z ∈ w, z ≠ last → G.Adj (R[1]'(by omega)) z) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A (∅ : Set V) B := hKstair.stepConnected
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  have hRnodup : R.Nodup := path_nodup hR.isPathFrom.1
  have hp2 : 2 < R.length := by omega
  have hq1 : 1 < R.length := by omega
  set p : V := R[2]'hp2
  set q : V := R[1]'hq1
  have hpq : G.Adj q p := path_adj_succ hR.isPathFrom.1 (i := 1) hp2
  have hpint : p ∈ interior R := getElem_mem_interior hR.isPathFrom.1 hp2 (by omega) (by omega)
  have hqint : q ∈ interior R := getElem_mem_interior hR.isPathFrom.1 hq1 (by omega) (by omega)
  have hpOut : p ∉ A ∪ B ∪ (∅ : Set V) := hR.notMem p (interior_subset hpint)
  have hqOut : q ∉ A ∪ B ∪ (∅ : Set V) := hR.notMem q (interior_subset hqint)
  have hpAB : VertexAnticomplete G p (A ∪ B) :=
    fun _ hz => hR.interior_anticomplete hpint (Or.inl hz)
  have hqAB : VertexAnticomplete G q (A ∪ B) :=
    fun _ hz => hR.interior_anticomplete hqint (Or.inl hz)
  have hRw : ∀ z ∈ R, z ∉ w := by
    intro z hz hzw
    obtain ⟨b', hb'B⟩ := hS.nonempty.2
    by_cases hza : z = a
    · exact (List.nodup_cons.mp (path_nodup hanti.1)).1 (hza ▸ hzw)
    by_cases hzb : z = b
    · exact hbnotw (hzb ▸ hzw)
    · exact hR.interior_anticomplete ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inr hb'B)) (hwB z hzw b' hb'B)
  have hpa : ¬ G.Adj p a := by
    intro hadj
    have h1 : G.Adj (R[0]'hRpos) (R[2]'hp2) := hR0.symm ▸ hadj.symm
    have := (path_adj_iff hR.isPathFrom.1 hRpos hp2).1 h1
    omega
  have hpane : p ≠ a := fun he => by
    have := (List.Nodup.getElem_inj_iff hRnodup).mp (he.trans hR0.symm); omega
  have hqane : q ≠ a := fun he => by
    have := (List.Nodup.getElem_inj_iff hRnodup).mp (he.trans hR0.symm); omega
  have hqa : G.Adj q a := by
    have h := path_adj_succ hR.isPathFrom.1 (i := 0) hq1
    rw [hR0] at h
    exact h.symm
  have hpT : ∀ z ∈ a :: w, (Gᶜ.Adj p z ↔ z = a) := by
    intro z hz
    refine ⟨fun hadj => ?_, fun h => h ▸ (G.compl_adj p a).mpr ⟨hpane, hpa⟩⟩
    rcases List.mem_cons.mp hz with h | h
    · exact h
    · exact absurd (hpW z h) hadj.2
  have hqT : ∀ z ∈ a :: w, (Gᶜ.Adj q z ↔ z = last) := by
    intro z hz
    refine ⟨fun hadj => ?_, fun h => h ▸ (G.compl_adj q last).mpr
      ⟨fun he => hRw q (List.getElem_mem hq1) (he ▸ hlastw), hqmiss⟩⟩
    rcases List.mem_cons.mp hz with h | h
    · exact absurd (h ▸ hqa) hadj.2
    · by_contra hzl
      exact hadj.2 (hqbefore z h hzl)
  have hpnotT : p ∉ a :: w := fun hmem =>
    (List.mem_cons.mp hmem).elim hpane (hRw p (List.getElem_mem hp2))
  have hqnotT : q ∉ a :: w := fun hmem =>
    (List.mem_cons.mp hmem).elim hqane (hRw q (List.getElem_mem hq1))
  have hT3 : 3 ≤ pathLength (a :: w) := by simp only [pathLength, List.length_cons]; omega
  have hSnew : StepConnected Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) :=
    stepConnected_compl_adjoin_interior_pair hS hpOut hqOut hpAB hqAB hpq.symm
  have hstair : IsStaircase Gᶜ (B ∪ {p}) (∅ : Set V) (A ∪ {q}) a (a :: w) last :=
    staircase_compl_adjoin_pair hS hSnew hR.isLeftStar hlast hbeforeA hwB hanti hT3
      hpT hqT hpnotT hqnotT
  exact compl_adjoin_pair_absurd hK rfl hpOut hstair

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the trajectory theorem, with the last tail vertex a right star, no vertex of
`R` other than `b` is complete to the tail. -/
theorem false_of_complete_vertex_off_right_end [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (P₁ P₂ P₃ : List V), IsEvenPrism G s t P₁ P₂ P₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    {a b last : V} {R w : List V}
    (hR : IsBanister G A C B a R b)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hbnotw : b ∉ w)
    (hlast : IsRightStar G A C B last)
    (hgood : ∃ p ∈ R, p ≠ b ∧ VertexComplete G p {u : V | u ∈ w}) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hCempty : C = ∅ := middle_empty_of_last_rightStar hG heven hK
    hR.isLeftStar hlast hanti hodd hwlong hbeforeA hwB
  subst hCempty
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastw : last ∈ w := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact mem_of_getLast?_eq_some h
  have hw3 : 3 ≤ w.length := by obtain ⟨k, hk⟩ := hodd; omega
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  have hRb : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.isPathFrom.2.2 hRpos
  have hex : ∃ k : ℕ, ∃ hk : k < R.length, VertexComplete G (R[k]'hk) {u : V | u ∈ w} := by
    obtain ⟨p₀, hp₀R, -, hp₀W⟩ := hgood
    obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp₀R
    exact ⟨k, hk, hkp ▸ hp₀W⟩
  obtain ⟨hmR, hmW⟩ := Nat.find_spec hex
  set m : ℕ := Nat.find hex
  have hmmin : ∀ (k : ℕ) (hk : k < R.length), k < m →
      ¬ VertexComplete G (R[k]'hk) {u : V | u ∈ w} :=
    fun k hk hlt hc => Nat.find_min hex hlt ⟨hk, hc⟩
  have haNotW : ¬ VertexComplete G a {u : V | u ∈ w} := by
    intro hc
    have hp := path_adj_succ hanti.1 (i := 0) (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp
    exact hp.2 (hc _ (List.getElem_mem (by omega)))
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · exfalso
      apply haNotW
      have hEq : R[m]'hmR = a := (getElem_congr rfl h0 hmR).trans hR0
      exact hEq ▸ hmW
    · exact h1
  have hmlt : m < R.length - 1 := by
    obtain ⟨p₀, hp₀R, hp₀b, hp₀W⟩ := hgood
    obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp₀R
    have hkne : k ≠ R.length - 1 := fun he =>
      hp₀b (hkp ▸ (getElem_congr rfl he hk).trans hRb)
    have hle : m ≤ k := Nat.find_le ⟨hk, hkp ▸ hp₀W⟩
    omega
  obtain ⟨hm2, hqmiss, hqbefore⟩ := first_complete_index_eq_two hG hS hR hanti hodd hwlong
    hbeforeA hwB hlast hmR hm1 hmlt hmW hmmin
  have hp2 : 2 < R.length := by omega
  have hpEq : R[m]'hmR = R[2]'hp2 := getElem_congr rfl hm2 hmR
  have hpW : VertexComplete G (R[2]'hp2) {u : V | u ∈ w} := hpEq ▸ hmW
  exact false_of_complete_at_index_two hK hR hanti hlastw hw3 hbeforeA hwB hbnotw hlast
    (by omega) hpW hqmiss hqbefore

end PaperLib.PerfectGraph
