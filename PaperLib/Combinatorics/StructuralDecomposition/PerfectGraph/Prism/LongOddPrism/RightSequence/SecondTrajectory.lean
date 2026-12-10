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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.NoLeap
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.SecondConfiguration
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# The trajectory of the second left end

Both outcomes of the trajectory theorem for the left end of the second optimal banister are
impossible. This finishes the proof that all terms of a right-sequence see `a₀`.

## Main results

* `false_of_second_optimal_banister`: both outcomes are impossible

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* F. Roussel, P. Rubio, *About skew partitions in minimal imperfect graphs*, J. Combin. Theory Ser.
  B 83 (2001) 171–190, doi:10.1006/jctb.2001.2044
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Every `A`-vertex of a step-connected strip has a nonneighbour in `B`. -/
private theorem exists_B_nonneighbor {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨⟨hdAB, -, -⟩, -, -, hinstep, -⟩ := hS
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstep, hmem⟩ :=
    hinstep a (Or.inl (Or.inl ha))
  obtain ⟨hr₁, hr₂, -, hcross⟩ := hstep
  have hne : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := by
    intro x hx y hy hxy
    exact Set.disjoint_left.mp hdAB hx (hxy ▸ hy)
  rcases hmem with hmem | hmem
  · refine ⟨b₂, hr₂.right_mem, ?_⟩
    intro hadj
    rcases (hcross a hmem b₂ (isPathFrom_ends_mem hr₂.isPathFrom).2).mp hadj with
      ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hne a₂ hr₂.left_mem b₂ hr₂.right_mem h2.symm
    · exact hne a ha b₁ hr₁.right_mem h1
  · refine ⟨b₁, hr₁.right_mem, ?_⟩
    intro hadj
    rcases (hcross b₁ (isPathFrom_ends_mem hr₁.isPathFrom).2 a hmem).mp hadj.symm with
      ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hne a₁ hr₁.left_mem b₁ hr₁.right_mem h1.symm
    · exact hne a ha b₂ hr₂.right_mem h2

omit [DecidableEq V] [Fintype V] in
/-- The unique-complete outcome for the second optimal banister contradicts the Roussel-Rubio
lemma on the 4-vertex path `[d.last, r', a₁, d.r]`. -/
private theorem false_of_unique_complete_second_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a₀ b₀ r' : V} {R₀ x R' w : List V} {i : ℕ}
    (hS : StepConnected G A C B)
    (d : OptimalTrajectoryData G A C B a₀ b₀ R₀ x i)
    (hlast : IsRightStar G A C B d.last)
    (hopt'Ban : IsBanister G A C B r' R' d.last)
    (htraj : IsTrajectoryOfVertex G A x r' (r' :: w))
    (hwidx : ∀ z ∈ w, ∃ (k : ℕ) (hk : k < x.length), k ≤ d.birthIndex ∧ x[k] = z)
    (hrW : VertexComplete G d.r {z : V | z ∈ w})
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hWanti : AnticonnectedSet G {z : V | z ∈ w})
    (hr'last : G.Adj r' d.last) (hrneLast : d.r ≠ d.last)
    (hrw : ¬ G.Adj d.r d.last) (hnrr' : ¬ G.Adj d.r r')
    (hunique : ∀ u ∈ R', VertexComplete G u {z : V | z ∈ w} ↔ u = d.last) :
    False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hoptBan, -, -⟩ := d.optimal
  let W : Set V := {z : V | z ∈ w}
  have hlastR' : d.last ∈ R' := mem_of_getLast?_eq_some hopt'Ban.isPathFrom.2.2
  have hr'R' : r' ∈ R' := mem_of_head?_eq_some hopt'Ban.isPathFrom.2.1
  have hlastW : VertexComplete G d.last W := (hunique d.last hlastR').mpr rfl
  have hr'notW : ¬ VertexComplete G r' W := fun hc =>
    hr'last.ne ((hunique r' hr'R').mp hc)
  obtain ⟨⟨_, hr'notx, _⟩, _, _, wt, _, hwt, hshape⟩ := htraj
  have hwtw : wt = w := (List.cons.inj hshape).2.symm
  subst wt
  obtain ⟨vm, hvmLast, a₁, ha₁A, hvma⟩ := hwt.2.1
  have hvmW : vm ∈ W := mem_of_getLast?_eq_some hvmLast
  have ha₁notW : ¬ VertexComplete G a₁ W := fun hc => hvma (hc vm hvmW).symm
  have hr'a₁ : G.Adj r' a₁ := hopt'Ban.isLeftStar.complete a₁ ha₁A
  have ha₁r : G.Adj a₁ d.r := (hoptBan.isLeftStar.complete a₁ ha₁A).symm
  have hlasta₁ : ¬ G.Adj d.last a₁ := hlast.anticomplete a₁ (Or.inl ha₁A)
  have hr'neR : r' ≠ d.r := fun he => hrw (he ▸ hr'last)
  have hlastneR : d.last ≠ d.r := hrneLast.symm
  have hlastnea₁ : d.last ≠ a₁ := fun he => hlast.notMem (he ▸ Or.inl (Or.inl ha₁A))
  have hnd : ([d.last, r', a₁, d.r] : List V).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hr'last.ne', hlastnea₁, hlastneR⟩, ⟨hr'a₁.ne, hr'neR⟩, ha₁r.ne⟩
  let L : List V := [d.last, r', a₁, d.r]
  have hL : IsPathFrom G L d.last d.r :=
    ⟨isPathList_four hnd hr'last.symm hr'a₁ ha₁r
      hlasta₁ (fun h => hrw h.symm) (fun h => hnrr' h.symm), rfl, rfl⟩
  have hLodd : Odd (pathLength L) := ⟨1, rfl⟩
  have hLW : ∀ z ∈ L, z ∉ W := by
    intro z hz hzW
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact G.irrefl (hlastW d.last hzW)
    · obtain ⟨kk, hkk, -, hkkz⟩ := hwidx z hzW
      exact hr'notx (hkkz ▸ List.getElem_mem hkk)
    · exact bComplete_not_mem_strip hS (hwB z hzW) (Or.inl (Or.inl ha₁A))
    · exact G.irrefl (hrW d.r hzW)
  have hcompleteEnds : ∀ z ∈ L, VertexComplete G z W → z = d.last ∨ z = d.r := by
    intro z hz hc
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hc hr'notW
    · exact absurd hc ha₁notW
    · exact Or.inr rfl
  have hnoedge : ¬ ∃ u ∈ L, ∃ v ∈ L, EdgeComplete G W u v := by
    rintro ⟨u, hu, v, hv, huv, huW, hvW⟩
    rcases hcompleteEnds u hu huW with rfl | rfl <;>
      rcases hcompleteEnds v hv hvW with rfl | rfl
    · exact G.irrefl huv
    · exact hrw huv.symm
    · exact hrw huv
    · exact G.irrefl huv
  obtain ⟨b₁, hb₁B, ha₁b₁⟩ := exists_B_nonneighbor hS ha₁A
  have hb₁W : VertexComplete G b₁ W := fun z hz => (hwB z hz b₁ hb₁B).symm
  obtain ⟨z, hzint, hb₁z⟩ := exists_interior_adj_of_vertexComplete
    G hG W hWanti L d.last d.r hL hLW hLodd hlastW hrW hnoedge b₁ hb₁W
  have hzmem : z = r' ∨ z = a₁ := by
    simp only [L, interior, List.dropLast_cons_of_ne_nil, List.dropLast_singleton,
      List.tail_cons, List.mem_cons, List.not_mem_nil, or_false, ne_eq,
      List.cons_ne_self, not_false_eq_true, List.cons_ne_nil] at hzint
    exact hzint
  rcases hzmem with rfl | rfl
  · exact hopt'Ban.isLeftStar.anticomplete b₁ (Or.inl hb₁B) hb₁z.symm
  · exact ha₁b₁ hb₁z.symm

omit [DecidableEq V] [Fintype V] in
/-- The antipath outcome for the second optimal banister closes through `r` to an odd antihole. -/
private theorem false_of_antipath_second_banister
    {G : SimpleGraph V} (hG : IsBerge G)
    {r r' last : V} {w : List V} {m : ℕ}
    (hrW : VertexComplete G r {z : V | z ∈ w})
    (hr'last : G.Adj r' last) (hrneLast : r ≠ last)
    (hrw : ¬ G.Adj r last) (hnrr' : ¬ G.Adj r r')
    (hmEven : Even m) (hm1 : 1 ≤ m) (hmw : m < w.length)
    (hqpath : IsAntipathList G (r' :: (w.take m ++ [last]))) :
    False := by
  let Q : List V := r' :: (w.take m ++ [last])
  have hQ : IsPathFrom Gᶜ Q r' last := by
    refine ⟨hqpath, rfl, ?_⟩
    simp only [Q]
    rw [List.getLast?_cons_of_ne_nil
      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))]
    exact List.getLast?_concat
  have htlen : (w.take m).length = m := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hmw)]
  have hQLength : Q.length = m + 2 := by
    simp only [Q, List.length_cons, List.length_append, List.length_nil, htlen]
  have hQpathLength : pathLength Q = m + 1 := by
    rw [pathLength, hQLength]
    omega
  have hQodd : Odd (pathLength Q) := by
    obtain ⟨k, hk⟩ := hmEven
    exact ⟨k, by omega⟩
  have hQ3 : 3 ≤ Q.length := by omega
  have hrneR' : r ≠ r' := fun he => hrw (he ▸ hr'last)
  have hrnotQ : r ∉ Q := by
    intro hz
    simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
    rcases hz with hz | hz | hz
    · exact hrneR' hz
    · exact G.irrefl (hrW r (List.mem_of_mem_take hz))
    · exact hrneLast hz
  have hcross : ∀ z ∈ Q, (Gᶜ.Adj z r ↔ z = r' ∨ z = last) := by
    intro z hz
    constructor
    · intro hzr
      simp only [Q, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · rw [SimpleGraph.compl_adj] at hzr
        exact absurd (hrW z (List.mem_of_mem_take hz)).symm hzr.2
      · exact Or.inr hz
    · rintro (rfl | rfl)
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hrneR'.symm, fun h => hnrr' h.symm⟩
      · exact (SimpleGraph.compl_adj G _ _).mpr ⟨hrneLast.symm, fun h => hrw h.symm⟩
  exact no_odd_path_closer hG.compl hQ hQodd hQ3 hrnotQ hcross

omit [DecidableEq V] [Fintype V] in
/-- In the final configuration, with the second optimal banister and the odd path `P` from `r` to
the last trajectory vertex, and with the result known for shorter right-sequences, we get a
contradiction. -/
theorem false_of_second_optimal_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q)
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
      ∀ v ∈ y, G.Adj v a') : False := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hStair, -⟩, -⟩ := id hK
  obtain ⟨⟨hnd, hB⟩, -, -⟩ := id hx
  obtain ⟨r', R', j, hj, hopt', hbirth', hjd, hR'one, -, -, hnrr'⟩ :=
    exists_second_configuration
      hG heven hK hx d hlast hwone P hP hPodd hPint hIH
  obtain ⟨hopt'Ban, hopt'NC, -⟩ := id hopt'
  obtain ⟨w, q, hq, _, _, htraj, hbirthQ, hanti, hwidx⟩ :=
    exists_isTrajectoryOfVertex_of_isLeftStar
      hStair.stepConnected hx hopt'Ban.isLeftStar hopt'NC
  have hqj : q = j := by
    obtain ⟨-, -, q', hq', hq'eq, hq'non, -⟩ := id hbirthQ
    obtain ⟨-, -, j', hj', hj'eq, hj'non, -⟩ := id hbirth'
    have hq'q : q' = q := (List.Nodup.getElem_inj_iff hnd (hi := hq') (hj := hq)).mp hq'eq
    have hj'j : j' = j := (List.Nodup.getElem_inj_iff hnd (hi := hj') (hj := hj)).mp hj'eq
    have hsame := isBirth_index_unique hnd hbirthQ hbirth' hq' hj' hq'eq hq'non hj'eq hj'non
    omega
  subst q
  have hrW : VertexComplete G d.r {z : V | z ∈ w} := by
    obtain ⟨-, -, p, hp, hpeq, -, hpBefore⟩ := d.birth_r
    have hpidx : p = d.birthIndex :=
      (List.Nodup.getElem_inj_iff hnd (hi := hp) (hj := d.birthIndex_lt)).mp hpeq
    subst p
    intro z hz
    obtain ⟨k, hk, hkj, hkz⟩ := hwidx z hz
    rw [← hkz]
    exact hpBefore k (by omega)
  have hwB : ∀ z ∈ w, VertexComplete G z B := by
    intro z hz
    obtain ⟨k, hk, -, hkz⟩ := hwidx z hz
    rw [← hkz]
    exact hB x[k] (List.getElem_mem hk)
  have hwpos : 0 < w.length := by
    obtain ⟨_, _, _, wt, _, hwt, hshape⟩ := id htraj
    have hwtw : wt = w := (List.cons.inj hshape).2.symm
    subst wt
    exact hwt.1.1
  have hWanti : AnticonnectedSet G {z : V | z ∈ w} :=
    anticonnectedSet_setOf_mem_of_isAntipathList
      (isPathList_tail hanti.1 (by rw [List.length_cons]; omega))
  have hr'last : G.Adj r' d.last :=
    isPathFrom_ends_adj_of_length_one hopt'Ban.isPathFrom hR'one
  have hcompRW := isPathFrom_ends_adj_of_length_one d.trajectory_antipath
    (by rw [pathLength.eq_1, List.length_cons, hwone])
  rw [SimpleGraph.compl_adj] at hcompRW
  have hrneLast : d.r ≠ d.last := hcompRW.1
  have hrw : ¬ G.Adj d.r d.last := hcompRW.2
  have h13 := trajectoryConclusion_of_optimal_banister G hG hK4 heven h1br
    A C B a₀ b₀ R₀ hK x hx d.last hlast r' R' hopt' w htraj
  rcases h13.2 with hunique | hantipath
  · have hwidx' : ∀ z ∈ w, ∃ (k : ℕ) (hk : k < x.length), k ≤ d.birthIndex ∧ x[k] = z := by
      intro z hz
      obtain ⟨k, hk, hkj, hkz⟩ := hwidx z hz
      exact ⟨k, hk, by omega, hkz⟩
    exact false_of_unique_complete_second_banister hG hStair.stepConnected d hlast hopt'Ban
      htraj hwidx' hrW hwB hWanti hr'last hrneLast hrw hnrr' hunique
  · obtain ⟨-, m, hmEven, hm1, hmw, hqpath⟩ := hantipath
    exact false_of_antipath_second_banister hG hrW hr'last hrneLast hrw hnrr'
      hmEven hm1 hmw hqpath

end PaperLib.PerfectGraph
