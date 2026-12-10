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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TrajectoryAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.AntipathParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.TwoPathsHole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.CompleteVertexNeighbour
import Mathlib.Tactic.TypeStar

/-!
# A trajectory with one tail vertex

If the trajectory of a left star has a single vertex after `a`, then the conclusion about
trajectories holds. The proof compares two paths with complete ends and uses the induction
hypothesis for earlier banisters.

## Main results

* `trajectoryConclusion_of_length_one`: the conclusion when the tail has one vertex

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

omit [DecidableEq V] [Fintype V] in
/-- A rung `a₁-R₁-b₁` joins a nonadjacent left star `a` and right star `last` by a path
`a :: (R₁ ++ [last])` with interior `R₁` and length `pathLength R₁ + 2`. -/
private theorem path_through_rung_to_stars
    {G : SimpleGraph V} {A C B : Set V} (hS : StepConnected G A C B)
    {a last a₁ b₁ : V} {R₁ : List V} (hR₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (ha : IsLeftStar G A C B a) (hlast : IsRightStar G A C B last)
    (halastne : a ≠ last) (hanlast : ¬ G.Adj a last) :
    IsPathFrom G (a :: (R₁ ++ [last])) a last ∧
      interior (a :: (R₁ ++ [last])) = R₁ ∧
      pathLength (a :: (R₁ ++ [last])) = pathLength R₁ + 2 := by
  have ha₁a : G.Adj a a₁ := ha.complete a₁ hR₁.left_mem
  have hlastb₁ : G.Adj last b₁ := hlast.complete b₁ hR₁.right_mem
  have hlastnotR₁ : last ∉ R₁ := fun hmem =>
    bComplete_not_mem_strip hS hlast.complete (IsRungOfStrip.mem_strip hR₁ last hmem)
  have hlastother : ∀ z' ∈ R₁, z' ≠ b₁ → ¬ G.Adj last z' := by
    intro z' hz' hz'b hadj
    rcases IsRungOfStrip.mem_strip hR₁ z' hz' with (hz'A | hz'B) | hz'C
    · exact hlast.anticomplete z' (Or.inl hz'A) hadj
    · exact hz'b (hR₁.eq_right z' hz' hz'B)
    · exact hlast.anticomplete z' (Or.inr hz'C) hadj
  have hL₂' : IsPathFrom G (R₁ ++ [last]) a₁ last :=
    isPathFrom_concat hR₁.isPathFrom hlastb₁ hlastnotR₁ hlastother
  have hanotR₁ : a ∉ R₁ ++ [last] := fun hmem =>
    (List.mem_append.mp hmem).elim (fun h => ha.notMem (IsRungOfStrip.mem_strip hR₁ a h))
      (fun h => halastne (List.mem_singleton.mp h))
  have haotherR₁ : ∀ z' ∈ R₁ ++ [last], z' ≠ a₁ → ¬ G.Adj a z' := by
    intro z' hz' hz'a hadj
    rcases List.mem_append.mp hz' with h | h
    · rcases IsRungOfStrip.mem_strip hR₁ z' h with (hz'A | hz'B) | hz'C
      · exact hz'a (hR₁.eq_left z' h hz'A)
      · exact ha.anticomplete z' (Or.inl hz'B) hadj
      · exact ha.anticomplete z' (Or.inr hz'C) hadj
    · exact hanlast ((List.mem_singleton.mp h) ▸ hadj)
  have hL₂ : IsPathFrom G (a :: (R₁ ++ [last])) a last :=
    isPathFrom_cons hL₂' ha₁a hanotR₁ haotherR₁
  have hL₂int : interior (a :: (R₁ ++ [last])) = R₁ := by
    simp only [interior, List.tail_cons]
    exact List.dropLast_concat
  have hR₁pos : 1 ≤ R₁.length := path_length_pos hR₁.isPathFrom.1
  have hL₂len : pathLength (a :: (R₁ ++ [last])) = pathLength R₁ + 2 := by
    simp only [pathLength, List.length_cons, List.length_append, List.length_nil]
    omega
  exact ⟨hL₂, hL₂int, hL₂len⟩

omit [DecidableEq V] [Fintype V] in
/-- A birth in a prefix `x.take i` of a duplicate-free list `x` is also a birth in `x`. -/
private theorem isBirth_of_take
    {G : SimpleGraph V} {A C B : Set V} {x : List V} (hxnodup : x.Nodup)
    {i ell : ℕ} (hi : i < x.length) (hell : ell < (x.take i).length)
    {r : V} (hbirth : IsBirth G A C B (x.take i) r (x.take i)[ell]) :
    IsBirth G A C B x r (x[ell]'(by simp only [List.length_take] at hell; omega)) := by
  have hylen : (x.take i).length = i := by simp only [List.length_take]; omega
  have hellx : ell < x.length := by omega
  have hyellx : (x.take i)[ell]'hell = x[ell]'hellx := List.getElem_take
  obtain ⟨hrleft, -, ell', hell', hell'eq, hell'non, hell'before⟩ := hbirth
  have hell'x : ell' < x.length := by omega
  have htell' : (x.take i)[ell']'hell' = x[ell']'hell'x := List.getElem_take
  have hell'ell : ell' = ell :=
    (List.Nodup.getElem_inj_iff hxnodup).mp (htell'.symm.trans (hell'eq.trans hyellx))
  subst ell'
  have hrncx : ¬ VertexComplete G r {z : V | z ∈ x} := fun hc =>
    hell'non (hyellx.symm ▸ hc x[ell] (List.getElem_mem hellx))
  refine ⟨hrleft, hrncx, ell, hellx, rfl, hyellx ▸ hell'non, fun k hk => ?_⟩
  have hky : k < (x.take i).length := by omega
  have htk : (x.take i)[k]'hky = x[k]'(by omega) := List.getElem_take
  exact htk ▸ hell'before k hk

omit [DecidableEq V] [Fintype V] in
/-- In the unique-complete-vertex branch of the induction hypothesis, `a` cannot be anticomplete
to the auxiliary banister `Q`. -/
private theorem false_of_no_adj_auxiliary_banister_unique [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a r last endR : V} {Q t : List V}
    (ha : IsLeftStar G A C B a) (hlast : IsRightStar G A C B last)
    (hanlast : ¬ G.Adj a last)
    (hQlast : IsBanister G A C B r Q last) (hQodd : Odd (pathLength Q))
    (haNotQ : a ∉ Q) (htlast : endR ∈ t) (htanti : AnticonnectedSet G {u : V | u ∈ t})
    (htB : ∀ u ∈ t, VertexComplete G u B) (haT : VertexComplete G a {u : V | u ∈ t})
    (hQtDisj : ∀ q ∈ Q, q ∉ t) (hnb : ∀ z ∈ Q, ¬ G.Adj a z)
    {a₁ b₂ : V} (ha₁A : a₁ ∈ A) (henda₁ : ¬ G.Adj endR a₁)
    (hb₂B : b₂ ∈ B) (ha₁b₂ : ¬ G.Adj a₁ b₂)
    (hunique : ∀ q ∈ Q, (VertexComplete G q {u : V | u ∈ t} ↔ q = last)) : False := by
  have := Fintype.ofFinite V
  classical
  have hlastQ : last ∈ Q := mem_of_getLast?_eq_some hQlast.isPathFrom.2.2
  have ha₁r : G.Adj a₁ r := (hQlast.isLeftStar.complete a₁ ha₁A).symm
  have ha₁notQ : a₁ ∉ Q := fun hm => hQlast.notMem a₁ hm (Or.inl (Or.inl ha₁A))
  have ha₁other : ∀ q ∈ Q, q ≠ r → ¬ G.Adj a₁ q := by
    intro q hq hqr hadj
    by_cases hql : q = last
    · exact hlast.anticomplete a₁ (Or.inl ha₁A) (hql ▸ hadj.symm)
    · exact hQlast.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hQlast.isPathFrom).2 ⟨hq, hqr, hql⟩)
        (Or.inl (Or.inl ha₁A)) hadj.symm
  have ha₁Q : IsPathFrom G (a₁ :: Q) a₁ last :=
    isPathFrom_cons hQlast.isPathFrom ha₁r ha₁notQ ha₁other
  have haNotA₁Q : a ∉ a₁ :: Q := fun hm =>
    (List.mem_cons.mp hm).elim (fun heq => ha.notMem (heq ▸ Or.inl (Or.inl ha₁A))) haNotQ
  have haOther : ∀ q ∈ a₁ :: Q, q ≠ a₁ → ¬ G.Adj a q := fun q hq hqa₁ hadj =>
    (List.mem_cons.mp hq).elim hqa₁ (fun hqQ => hnb q hqQ hadj)
  let L : List V := a :: a₁ :: Q
  have hL : IsPathFrom G L a last := isPathFrom_cons ha₁Q (ha.complete a₁ ha₁A) haNotA₁Q haOther
  have hLodd : Odd (pathLength L) := by
    have hQpos := path_length_pos hQlast.isPathFrom.1
    obtain ⟨m, hm⟩ := hQodd
    refine ⟨m + 1, ?_⟩
    simp only [L, pathLength, List.length_cons] at hm ⊢
    omega
  have hLout : ∀ u ∈ L, u ∉ {q : V | q ∈ t} := by
    intro u hu hut
    simp only [L, List.mem_cons] at hu
    rcases hu with rfl | hua₁ | huQ
    · exact G.irrefl (haT u hut)
    · exact bComplete_not_mem_strip hS (htB u hut) (hua₁ ▸ Or.inl (Or.inl ha₁A))
    · exact hQtDisj u huQ hut
  have hvT : VertexComplete G last {q : V | q ∈ t} := (hunique last hlastQ).2 rfl
  have ha₁NotComplete : ¬ VertexComplete G a₁ {q : V | q ∈ t} :=
    fun hc => henda₁ (hc endR htlast).symm
  have hcomplete : ∀ u ∈ L, VertexComplete G u {q : V | q ∈ t} → u = a ∨ u = last := by
    intro u hu hc
    simp only [L, List.mem_cons] at hu
    rcases hu with hua | hua₁ | huQ
    · exact Or.inl hua
    · exact absurd (hua₁ ▸ hc) ha₁NotComplete
    · exact Or.inr ((hunique u huQ).1 hc)
  have hnoedge : ¬ ∃ u ∈ L, ∃ q ∈ L, EdgeComplete G {s : V | s ∈ t} u q := by
    rintro ⟨u, hu, q, hq, huq, huT, hqT⟩
    rcases hcomplete u hu huT with rfl | rfl <;> rcases hcomplete q hq hqT with rfl | rfl
    · exact G.irrefl huq
    · exact hanlast huq
    · exact hanlast huq.symm
    · exact G.irrefl huq
  have hb₂T : VertexComplete G b₂ {q : V | q ∈ t} := fun q hq => (htB q hq b₂ hb₂B).symm
  obtain ⟨u, huInt, hb₂u⟩ := exists_interior_adj_of_vertexComplete
    G hG {q : V | q ∈ t} htanti L a last hL hLout hLodd haT hvT hnoedge b₂ hb₂T
  obtain ⟨huL, hua, hul⟩ := (mem_interior_iff_of_pathFrom hL).1 huInt
  simp only [L, List.mem_cons] at huL
  rcases huL with rfl | rfl | huQ
  · exact hua rfl
  · exact ha₁b₂ hb₂u.symm
  · by_cases hur : u = r
    · exact hQlast.isLeftStar.anticomplete b₂ (Or.inl hb₂B) (hur ▸ hb₂u.symm)
    · exact hQlast.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hQlast.isPathFrom).2 ⟨huQ, hur, hul⟩)
        (Or.inl (Or.inr hb₂B)) hb₂u.symm

omit [DecidableEq V] [Fintype V] in
/-- The left star `a` must have at least one neighbour on the auxiliary banister `Q`. -/
private theorem exists_adj_on_auxiliary_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} (hS : StepConnected G A C B)
    {a r last endR : V} {x Q t : List V}
    (ha : IsLeftStar G A C B a) (hlast : IsRightStar G A C B last)
    (halastne : a ≠ last) (hanlast : ¬ G.Adj a last)
    (hQlast : IsBanister G A C B r Q last) (hQodd : Odd (pathLength Q))
    (haNotQ : a ∉ Q) (harne : a ≠ r)
    (hantiR : IsAntipathFrom G (r :: t) r endR)
    (htrajR : IsTrajectoryOfVertex G A x r (r :: t))
    (hrec : TrajectoryConclusion G r Q last t)
    (htB : ∀ u ∈ t, VertexComplete G u B) (haT : VertexComplete G a {u : V | u ∈ t})
    (hQtDisj : ∀ q ∈ Q, q ∉ t) : ∃ z ∈ Q, G.Adj a z := by
  have := Fintype.ofFinite V
  classical
  have htpos : 0 < t.length := by obtain ⟨k, hk⟩ := hrec.1; omega
  have htne : t ≠ [] := List.ne_nil_of_length_pos htpos
  have htlast : endR ∈ t := by
    have h := hantiR.2.2
    rw [List.getLast?_cons_of_ne_nil htne] at h
    exact mem_of_getLast?_eq_some h
  have htanti : AnticonnectedSet G {u : V | u ∈ t} :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_tail hantiR.1 (by simp only [List.length_cons]; omega))
  have hrQ : r ∈ Q := mem_of_head?_eq_some hQlast.isPathFrom.2.1
  by_contra hnb
  push Not at hnb
  obtain ⟨a₁, ha₁A, henda₁⟩ := trajectory_last_misses_left htrajR hantiR
  obtain ⟨b₂, hb₂B, ha₁b₂⟩ := exists_right_nonneighbor hS ha₁A
  rcases hrec.2 with hunique | halt
  · exact false_of_no_adj_auxiliary_banister_unique hG hS ha hlast hanlast hQlast hQodd haNotQ
      htlast htanti htB haT hQtDisj hnb ha₁A henda₁ hb₂B ha₁b₂ hunique
  · obtain ⟨hQone, m, hmEven, hm1, hmt, hmanti⟩ := halt
    have hrlast : G.Adj r last := isPathFrom_ends_adj_of_length_one hQlast.isPathFrom hQone
    let U : List V := r :: (t.take m ++ [last])
    have hU : IsAntipathFrom G U r last :=
      ⟨hmanti, rfl, by
        simp only [U,
          List.getLast?_cons_of_ne_nil
            (List.append_ne_nil_of_right_ne_nil (t.take m) (List.cons_ne_nil last [])),
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil last []), List.getLast?_singleton]⟩
    have haUint : ∀ u ∈ interior U, u ∈ {q : V | q ∈ t} := by
      intro u hu
      obtain ⟨humem, hur, hul⟩ := (mem_interior_iff_of_pathFrom hU).1 hu
      simp only [U, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at humem
      rcases humem with h | h | h
      · exact absurd h hur
      · exact List.mem_of_mem_take h
      · exact absurd h hul
    have hUeven := even_pathLength_of_witness
      hG hrlast haT (hnb r hrQ) hanlast harne halastne hU haUint
    have hUlen : pathLength U = m + 1 := by
      simp only [U, pathLength, List.length_cons, List.length_append, List.length_nil,
        List.length_take]
      omega
    obtain ⟨ke, hke⟩ := hUeven
    obtain ⟨km, hkm⟩ := hmEven
    rw [hUlen] at hke
    omega

omit [DecidableEq V] [Fintype V] in
/-- If `a` is adjacent to an interior vertex of `Q` and misses `last`, then `a` together with the
suffix of `Q` from its last neighbour forms a path of length at least `3` whose interior lies in
`interior Q`. -/
private theorem exists_suffix_path_from_last_adj {G : SimpleGraph V} {A C B : Set V}
    {a r last z : V} {Q : List V} (hQlast : IsBanister G A C B r Q last)
    (hanlast : ¬ G.Adj a last) (haNotQ : a ∉ Q)
    (hzint : z ∈ interior Q) (hza : G.Adj a z) :
    ∃ P' : List V, IsPathFrom G P' a last ∧ 3 ≤ P'.length ∧
      (∀ u ∈ P', u = a ∨ u ∈ Q) ∧ (∀ u ∈ interior P', u ∈ interior Q) := by
  classical
  obtain ⟨kz, hkz, hkz1, hkz2, hkzz⟩ := exists_getElem_of_mem_interior hQlast.isPathFrom.1 hzint
  have hQlastElem : Q[Q.length - 1]'(by omega) = last :=
    getElem_last_of_getLast? hQlast.isPathFrom.2.2 (by omega)
  obtain ⟨m, hm, hm1, hmadj, hmmax⟩ :
      ∃ (m : ℕ) (hm : m < Q.length), 1 ≤ m ∧ G.Adj a (Q[m]'hm) ∧
        ∀ (k : ℕ) (hk : k < Q.length), m < k → ¬ G.Adj a (Q[k]'hk) := by
    have hspec := Nat.findGreatest_spec
      (P := fun k => ∃ hk : k < Q.length, 1 ≤ k ∧ G.Adj a (Q[k]'hk))
      (m := kz) (n := Q.length) (le_of_lt hkz) ⟨hkz, hkz1, hkzz ▸ hza⟩
    obtain ⟨hlt, h1, hadj⟩ := hspec
    refine ⟨_, hlt, h1, hadj, fun k hk hgt hadjk => ?_⟩
    have := Nat.le_findGreatest (P := fun k => ∃ hk : k < Q.length, 1 ≤ k ∧ G.Adj a (Q[k]'hk))
      (le_of_lt hk) ⟨hk, by omega, hadjk⟩
    omega
  have hmlt : m < Q.length - 1 := by
    by_contra hge
    have hmEq : m = Q.length - 1 := by omega
    exact hanlast (((getElem_congr rfl hmEq hm).trans hQlastElem) ▸ hmadj)
  have hdroplen : (Q.drop m).length = Q.length - m := List.length_drop
  have hdropFrom : IsPathFrom G (Q.drop m) (Q[m]'hm) last := by
    refine ⟨isPathList_drop hQlast.isPathFrom.1 hm, ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_drop]
      exact congrArg some (getElem_congr rfl (by omega) (by omega))
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_drop]
      exact congrArg some ((getElem_congr rfl (by omega) (by omega)).trans hQlastElem)
  have haother : ∀ z' ∈ Q.drop m, z' ≠ Q[m]'hm → ¬ G.Adj a z' := by
    intro z' hz' hz'ne hadj
    obtain ⟨k, hk, hkz'⟩ := List.mem_iff_getElem.mp hz'
    rw [List.getElem_drop] at hkz'
    have hmk : m + k < Q.length := by omega
    have hk0 : k ≠ 0 := fun he =>
      hz'ne (hkz'.symm.trans (getElem_congr (c := Q) rfl (by omega) hmk))
    exact hmmax (m + k) hmk (by omega) (hkz'.symm ▸ hadj)
  have hP' : IsPathFrom G (a :: Q.drop m) a last :=
    isPathFrom_cons hdropFrom hmadj (fun h => haNotQ (List.mem_of_mem_drop h)) haother
  refine ⟨a :: Q.drop m, hP', by simp only [List.length_cons, hdroplen]; omega,
    fun u hu => (List.mem_cons.mp hu).elim Or.inl (fun h => Or.inr (List.mem_of_mem_drop h)), ?_⟩
  intro z' hz'
  obtain ⟨hz'P, hz'a, hz'l⟩ := (mem_interior_iff_of_pathFrom hP').1 hz'
  have hz'd : z' ∈ Q.drop m := (List.mem_cons.mp hz'P).resolve_left hz'a
  obtain ⟨k, hk, hkz'⟩ := List.mem_iff_getElem.mp hz'd
  rw [List.getElem_drop] at hkz'
  rw [← hkz']
  refine getElem_mem_interior hQlast.isPathFrom.1 (by omega) (by omega) ?_
  have hne : m + k ≠ Q.length - 1 := fun he =>
    hz'l (hkz'.symm.trans ((getElem_congr rfl he (by omega)).trans hQlastElem))
  omega

omit [DecidableEq V] [Fintype V] in
/-- The only possible neighbour of `a` on the auxiliary banister `Q` is its left end `r`. -/
private theorem eq_left_end_of_adj_on_auxiliary_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} (hKstair : IsStaircase G A C B a₀ R₀ b₀)
    {a r last endR : V} {Q t : List V}
    (ha : IsLeftStar G A C B a) (hlast : IsRightStar G A C B last)
    (halastne : a ≠ last) (hanlast : ¬ G.Adj a last)
    (hQlast : IsBanister G A C B r Q last) (hQodd : Odd (pathLength Q))
    (haNotQ : a ∉ Q)
    (hantiR : IsAntipathFrom G (r :: t) r endR)
    (hrec : TrajectoryConclusion G r Q last t)
    (htB : ∀ u ∈ t, VertexComplete G u B) (haT : VertexComplete G a {u : V | u ∈ t})
    (hQtDisj : ∀ q ∈ Q, q ∉ t)
    {z : V} (hzQ : z ∈ Q) (hza : G.Adj a z) : z = r := by
  have := Fintype.ofFinite V
  classical
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQlast.isPathFrom.1
  have hlastQ : last ∈ Q := mem_of_getLast?_eq_some hQlast.isPathFrom.2.2
  have htpos : 0 < t.length := by obtain ⟨k, hk⟩ := hrec.1; omega
  have htanti : AnticonnectedSet G {u : V | u ∈ t} :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_tail hantiR.1 (by simp only [List.length_cons]; omega))
  by_contra hzr
  have hzl : z ≠ last := fun he => hanlast (he ▸ hza)
  have hzint : z ∈ interior Q :=
    (mem_interior_iff_of_pathFrom hQlast.isPathFrom).2 ⟨hzQ, hzr, hzl⟩
  obtain ⟨kz, hkz, hkz1, hkz2, -⟩ := exists_getElem_of_mem_interior hQlast.isPathFrom.1 hzint
  have hQ4 : 4 ≤ Q.length := by obtain ⟨mm, hmm⟩ := hQodd; omega
  obtain ⟨P', hP', hP'3, hP'sub, hP'int⟩ :=
    exists_suffix_path_from_last_adj hQlast hanlast haNotQ hzint hza
  have hunique : ∀ q ∈ Q, (VertexComplete G q {u : V | u ∈ t} ↔ q = last) :=
    hrec.2.resolve_right (fun ⟨hQone, _⟩ => by omega)
  have hlastT : VertexComplete G last {u : V | u ∈ t} := (hunique last hlastQ).2 rfl
  have hP'out : ∀ u ∈ P', u ∉ {q : V | q ∈ t} := fun u hu hut =>
    (hP'sub u hu).elim (fun h => G.irrefl (h ▸ haT u hut)) (fun h => hQtDisj u h hut)
  have hP'noedge : ¬ ∃ u ∈ P', ∃ v ∈ P', EdgeComplete G {q : V | q ∈ t} u v := by
    rintro ⟨u, hu, v, hv, huv, huT, hvT⟩
    have hkey : ∀ z' ∈ P', VertexComplete G z' {q : V | q ∈ t} → z' = a ∨ z' = last :=
      fun z' hz' hz'c => (hP'sub z' hz').elim Or.inl (fun h => Or.inr ((hunique z' h).1 hz'c))
    rcases hkey u hu huT with rfl | rfl <;> rcases hkey v hv hvT with rfl | rfl
    · exact G.irrefl huv
    · exact hanlast huv
    · exact hanlast huv.symm
    · exact G.irrefl huv
  obtain ⟨a₁, ha₁A⟩ := hS.nonempty.1
  obtain ⟨R₁, b₁, _, _, _, hstep⟩ := exists_step_with_left_end hS ha₁A
  have hR₁ : IsRungOfStrip G A C B a₁ R₁ b₁ := hstep.rung₁
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have hP'even : Even (pathLength P') := by
    rcases Nat.even_or_odd (pathLength P') with hE | hodd'
    · exact hE
    exfalso
    obtain ⟨u, huInt, hb₁u⟩ := exists_interior_adj_of_vertexComplete
      G hG {q : V | q ∈ t} htanti P' a last hP' hP'out hodd' haT hlastT hP'noedge b₁
      (fun q hq => (htB q hq b₁ hb₁B).symm)
    exact hQlast.interior_anticomplete (hP'int u huInt) (Or.inl (Or.inr hb₁B)) hb₁u.symm
  have hR₁odd : Odd (pathLength R₁) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hKstair.isBanister).1 a₁ R₁ b₁ hR₁
  obtain ⟨hL₂, hL₂int, hL₂len⟩ := path_through_rung_to_stars hS hR₁ ha hlast halastne hanlast
  have hL₂3 : 3 ≤ (a :: (R₁ ++ [last])).length := by
    have := path_length_pos hR₁.isPathFrom.1
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  obtain ⟨hhole, hhlen⟩ := odd_hole_of_two_paths hP' hL₂ hP'3 hL₂3
    (fun u hu hv => hQlast.notMem u (interior_subset (hP'int u hu))
      (IsRungOfStrip.mem_strip hR₁ u (hL₂int ▸ hv)))
    (fun u hu v hv => hQlast.interior_anticomplete (hP'int u hu)
      (IsRungOfStrip.mem_strip hR₁ v (hL₂int ▸ hv)))
  have hev := hG.even_of_isHoleList hhole
  rw [hhlen, hL₂len] at hev
  obtain ⟨ke, hke⟩ := hev
  obtain ⟨kp, hkp⟩ := hP'even
  obtain ⟨kr, hkr⟩ := hR₁odd
  omega

omit [DecidableEq V] [Fintype V] in
/-- The vertex `last` must have at least one neighbour on `P`, otherwise `a :: Q` and
`(P ++ [b₁]) ++ [last]` form an odd hole. -/
private theorem exists_adj_on_banister_of_length_one [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a b r last b₁ : V} {P Q : List V}
    (hP : IsBanister G A C B a P b) (hQlast : IsBanister G A C B r Q last)
    (hPodd : Odd (pathLength P)) (hQodd : Odd (pathLength Q))
    (hb₁B : b₁ ∈ B) (hbb₁ : G.Adj b b₁) (hlastb₁ : G.Adj last b₁)
    (hL₁ : IsPathFrom G (a :: Q) a last)
    (hdisj : ∀ z ∈ P, z ∉ Q)
    (hsep : G.IsAntiCompleteBetween {z : V | z ∈ P.tail} {z : V | z ∈ Q.dropLast}) :
    ∃ z ∈ P, G.Adj last z := by
  have := Fintype.ofFinite V
  classical
  have hPlenEq : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathFrom.1
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQlast.isPathFrom.1
  have hP2 : 2 ≤ P.length := by obtain ⟨mm, hmm⟩ := hPodd; omega
  have hQ2 : 2 ≤ Q.length := by obtain ⟨mm, hmm⟩ := hQodd; omega
  have hlastQ : last ∈ Q := mem_of_getLast?_eq_some hQlast.isPathFrom.2.2
  have hlastNotP : last ∉ P := fun h => hdisj last h hlastQ
  have hdropIff : ∀ z : V, z ∈ Q.dropLast ↔ (z ∈ Q ∧ z ≠ last) := fun z =>
    mem_dropLast_iff_of_pathFrom hQlast.isPathFrom
  have hdropAntiB : ∀ z ∈ Q.dropLast, ¬ G.Adj z b₁ := by
    intro z hz
    obtain ⟨hzQ, hzl⟩ := (hdropIff z).1 hz
    by_cases hzr : z = r
    · exact hzr ▸ hQlast.isLeftStar.anticomplete b₁ (Or.inl hb₁B)
    · exact hQlast.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hQlast.isPathFrom).2 ⟨hzQ, hzr, hzl⟩) (Or.inl (Or.inr hb₁B))
  have hPtail : ∀ u ∈ P, u ≠ a → u ∈ P.tail := by
    intro u hu hua
    cases hPc : P with
    | nil => simp only [hPc, List.not_mem_nil] at hu
    | cons hd tl =>
      have hhd : hd = a :=
        Option.some.inj (by simpa only [hPc, List.head?_cons] using hP.isPathFrom.2.1)
      rw [hPc, hhd] at hu
      exact (List.mem_cons.mp hu).resolve_left hua
  by_contra hno
  push Not at hno
  have hb₁notP : b₁ ∉ P := fun h => hP.notMem b₁ h (Or.inl (Or.inr hb₁B))
  have hb₁other : ∀ z ∈ P, z ≠ b → ¬ G.Adj b₁ z := by
    intro z hz hzb hadj
    by_cases hza : z = a
    · exact hP.isLeftStar.anticomplete b₁ (Or.inl hb₁B) (hza ▸ hadj).symm
    · exact hP.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hP.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inr hb₁B)) hadj.symm
  have hM1 : IsPathFrom G (P ++ [b₁]) a b₁ :=
    isPathFrom_concat hP.isPathFrom hbb₁.symm hb₁notP hb₁other
  have hlastnotM : last ∉ P ++ [b₁] := fun hm =>
    (List.mem_append.mp hm).elim hlastNotP (fun h => hlastb₁.ne (List.mem_singleton.mp h))
  have hlastotherM : ∀ z ∈ P ++ [b₁], z ≠ b₁ → ¬ G.Adj last z := fun z hz hzb₁ hadj =>
    (List.mem_append.mp hz).elim (fun h => hno z h hadj) (fun h => hzb₁ (List.mem_singleton.mp h))
  have hM : IsPathFrom G ((P ++ [b₁]) ++ [last]) a last :=
    isPathFrom_concat hM1 hlastb₁ hlastnotM hlastotherM
  have hMint : ∀ u ∈ interior ((P ++ [b₁]) ++ [last]), u ∈ P.tail ∨ u = b₁ := by
    intro u hu
    obtain ⟨huM, hua, hul⟩ := (mem_interior_iff_of_pathFrom hM).1 hu
    rcases List.mem_append.mp huM with h | h
    · rcases List.mem_append.mp h with h1 | h1
      · exact Or.inl (hPtail u h1 hua)
      · exact Or.inr (List.mem_singleton.mp h1)
    · exact absurd (List.mem_singleton.mp h) hul
  have hL₁int : interior (a :: Q) = Q.dropLast := rfl
  have hL₁3 : 3 ≤ (a :: Q).length := by simp only [List.length_cons]; omega
  have hM3 : 3 ≤ ((P ++ [b₁]) ++ [last]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  obtain ⟨hhole, hhlen⟩ := odd_hole_of_two_paths hL₁ hM hL₁3 hM3
    (fun u hu hv => by
      rw [hL₁int] at hu
      rcases hMint u hv with h | h
      · exact hdisj u (List.mem_of_mem_tail h) ((hdropIff u).1 hu).1
      · exact hQlast.notMem u ((hdropIff u).1 hu).1 (h ▸ Or.inl (Or.inr hb₁B)))
    (fun u hu v hv hadj => by
      rw [hL₁int] at hu
      rcases hMint v hv with h | h
      · exact hsep h hu hadj.symm
      · exact hdropAntiB u hu (h ▸ hadj))
  have hev := hG.even_of_isHoleList hhole
  rw [hhlen] at hev
  have hL₁len : pathLength (a :: Q) = pathLength Q + 1 := by
    simp only [pathLength, List.length_cons]; omega
  have hMlen : pathLength ((P ++ [b₁]) ++ [last]) = pathLength P + 2 := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_nil]; omega
  obtain ⟨ke, hke⟩ := hev
  obtain ⟨kq, hkq⟩ := hQodd
  obtain ⟨kp, hkp⟩ := hPodd
  rw [hL₁len, hMlen, hkq, hkp] at hke
  omega

omit [DecidableEq V] [Fintype V] in
/-- If `last` is adjacent to a vertex of `P` other than `b` and misses `a`, the prefix of `P` to
its first neighbour appended with `last` gives a path of length at least `3` whose interior lies
in `interior P`. -/
private theorem exists_prefix_path_to_first_adj {G : SimpleGraph V} {A C B : Set V}
    {a b last z' : V} {P : List V} (hP : IsBanister G A C B a P b)
    (hPodd : Odd (pathLength P)) (hanlast : ¬ G.Adj a last) (hlastNotP : last ∉ P)
    (hz'P : z' ∈ P) (hz'adj : G.Adj last z') (hz'b : z' ≠ b) :
    ∃ (m : ℕ) (T : List V), IsPathFrom G T a last ∧ 3 ≤ T.length ∧ pathLength T = m + 1 ∧
      ∀ u ∈ interior T, u ∈ interior P := by
  classical
  have hPlenEq : P.length = pathLength P + 1 := length_eq_pathLength_add_one hP.isPathFrom.1
  have hP2 : 2 ≤ P.length := by obtain ⟨mm, hmm⟩ := hPodd; omega
  have hPpos : 0 < P.length := by omega
  have hP0 : P[0]'hPpos = a := getElem_zero_of_head? hP.isPathFrom.2.1 hPpos
  have hPlastElem : P[P.length - 1]'(by omega) = b :=
    getElem_last_of_getLast? hP.isPathFrom.2.2 hPpos
  have hex2 : ∃ k : ℕ, ∃ hk : k < P.length, G.Adj last (P[k]'hk) := by
    obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz'P
    exact ⟨k, hk, hkz ▸ hz'adj⟩
  obtain ⟨hmP, hmadj⟩ := Nat.find_spec hex2
  set m : ℕ := Nat.find hex2
  have hmmin : ∀ (k : ℕ) (hk : k < P.length), k < m → ¬ G.Adj last (P[k]'hk) :=
    fun k hk hlt hadj => Nat.find_min hex2 hlt ⟨hk, hadj⟩
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h1
    · exact absurd (((getElem_congr rfl h0 hmP).trans hP0) ▸ hmadj).symm hanlast
    · exact h1
  have hmlt : m < P.length - 1 := by
    obtain ⟨kz, hkz, hkzeq⟩ := List.mem_iff_getElem.mp hz'P
    have hkzne : kz ≠ P.length - 1 := fun he =>
      hz'b (hkzeq ▸ (getElem_congr rfl he hkz).trans hPlastElem)
    have hmle : m ≤ kz := Nat.find_le ⟨hkz, hkzeq ▸ hz'adj⟩
    omega
  have htakelen : (P.take (m + 1)).length = m + 1 := by simp only [List.length_take]; omega
  have htakeFrom : IsPathFrom G (P.take (m + 1)) a (P[m]'hmP) := by
    refine ⟨isPathList_take hP.isPathFrom.1 (by omega), ?_, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take, hP0]
    · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take]
      exact congrArg some (getElem_congr rfl (by omega) (by omega))
  have hlastotherT : ∀ z ∈ P.take (m + 1), z ≠ P[m]'hmP → ¬ G.Adj last z := by
    intro z hz hzne hadj
    obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
    rw [List.getElem_take] at hkz
    have hkP : k < P.length := by omega
    have hkm : k < m := by
      rcases lt_or_ge k m with h | h
      · exact h
      · exact absurd (hkz.symm.trans (getElem_congr (c := P) rfl (by omega) hkP)) hzne
    exact hmmin k hkP hkm (hkz.symm ▸ hadj)
  have hT : IsPathFrom G (P.take (m + 1) ++ [last]) a last :=
    isPathFrom_concat htakeFrom hmadj (fun h => hlastNotP (List.mem_of_mem_take h)) hlastotherT
  refine ⟨m, P.take (m + 1) ++ [last], hT,
    by simp only [List.length_append, List.length_cons, List.length_nil, htakelen]; omega,
    by simp only [pathLength, List.length_append, List.length_cons, List.length_nil, htakelen]
       omega, ?_⟩
  intro u hu
  obtain ⟨huT, hua, hul⟩ := (mem_interior_iff_of_pathFrom hT).1 hu
  have hutake : u ∈ P.take (m + 1) :=
    (List.mem_append.mp huT).resolve_right (fun h => hul (List.mem_singleton.mp h))
  obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hutake
  rw [List.getElem_take] at hkz
  have hkP : k < P.length := by omega
  have hub : u ≠ b := fun he => by
    have heq : P[k]'hkP = P[P.length - 1]'(by omega) := by rw [hkz, he, hPlastElem]
    have := (List.Nodup.getElem_inj_iff (path_nodup hP.isPathFrom.1)).mp heq
    omega
  exact (mem_interior_iff_of_pathFrom hP.isPathFrom).2 ⟨List.mem_of_mem_take hutake, hua, hub⟩

omit [DecidableEq V] [Fintype V] in
/-- If `last` has a neighbour on `P` other than `b`, the shortest path from `a` to `last` through
`P` forms holes of opposite parity with `a :: Q` and with `a :: (R₁ ++ [last])`. -/
private theorem false_of_adj_off_right_end_of_length_one [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A C B : Set V} {a b r last a₁ b₁ : V} {P Q R₁ : List V}
    (hP : IsBanister G A C B a P b) (hQlast : IsBanister G A C B r Q last)
    (hR₁ : IsRungOfStrip G A C B a₁ R₁ b₁)
    (hPodd : Odd (pathLength P)) (hQodd : Odd (pathLength Q)) (hR₁odd : Odd (pathLength R₁))
    (hanlast : ¬ G.Adj a last)
    (hL₁ : IsPathFrom G (a :: Q) a last)
    (hL₂ : IsPathFrom G (a :: (R₁ ++ [last])) a last)
    (hL₂int : interior (a :: (R₁ ++ [last])) = R₁)
    (hL₂len : pathLength (a :: (R₁ ++ [last])) = pathLength R₁ + 2)
    (hdisj : ∀ z ∈ P, z ∉ Q)
    (hsep : G.IsAntiCompleteBetween {z : V | z ∈ P.tail} {z : V | z ∈ Q.dropLast})
    {z' : V} (hz'P : z' ∈ P) (hz'adj : G.Adj last z') (hz'b : z' ≠ b) : False := by
  have := Fintype.ofFinite V
  classical
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQlast.isPathFrom.1
  have hQ2 : 2 ≤ Q.length := by obtain ⟨mm, hmm⟩ := hQodd; omega
  have hlastNotP : last ∉ P := fun h => hdisj last h (mem_of_getLast?_eq_some hQlast.isPathFrom.2.2)
  have hdropIff : ∀ z : V, z ∈ Q.dropLast ↔ (z ∈ Q ∧ z ≠ last) := fun z =>
    mem_dropLast_iff_of_pathFrom hQlast.isPathFrom
  have hPtail : ∀ u ∈ P, u ≠ a → u ∈ P.tail := by
    intro u hu hua
    cases hPc : P with
    | nil => simp only [hPc, List.not_mem_nil] at hu
    | cons hd tl =>
      have hhd : hd = a :=
        Option.some.inj (by simpa only [hPc, List.head?_cons] using hP.isPathFrom.2.1)
      rw [hPc, hhd] at hu
      exact (List.mem_cons.mp hu).resolve_left hua
  obtain ⟨m, T, hT, hT3, hTlen, hTint⟩ :=
    exists_prefix_path_to_first_adj hP hPodd hanlast hlastNotP hz'P hz'adj hz'b
  have hTtail : ∀ u ∈ interior T, u ∈ P.tail := fun u hu =>
    hPtail u (interior_subset (hTint u hu)) ((mem_interior_iff_of_pathFrom hT).1 hu).2.1
  have hL₁int : interior (a :: Q) = Q.dropLast := rfl
  have hL₁len : pathLength (a :: Q) = pathLength Q + 1 := by
    simp only [pathLength, List.length_cons]; omega
  have hL₁3 : 3 ≤ (a :: Q).length := by simp only [List.length_cons]; omega
  have hmodd : Odd m := by
    obtain ⟨hhole, hhlen⟩ := odd_hole_of_two_paths hT hL₁ hT3 hL₁3
      (fun u hu hv => hdisj u (interior_subset (hTint u hu)) ((hdropIff u).1 (hL₁int ▸ hv)).1)
      (fun u hu v hv => hsep (hTtail u hu) (hL₁int ▸ hv))
    have hev := hG.even_of_isHoleList hhole
    rw [hhlen, hTlen, hL₁len] at hev
    obtain ⟨ke, hke⟩ := hev
    obtain ⟨kq, hkq⟩ := hQodd
    exact ⟨(m - 1) / 2, by omega⟩
  have hL₂3 : 3 ≤ (a :: (R₁ ++ [last])).length := by
    have := path_length_pos hR₁.isPathFrom.1
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega
  obtain ⟨hhole, hhlen⟩ := odd_hole_of_two_paths hT hL₂ hT3 hL₂3
    (fun u hu hv => hP.notMem u (interior_subset (hTint u hu))
      (IsRungOfStrip.mem_strip hR₁ u (hL₂int ▸ hv)))
    (fun u hu v hv => hP.interior_anticomplete (hTint u hu)
      (IsRungOfStrip.mem_strip hR₁ v (hL₂int ▸ hv)))
  have hev := hG.even_of_isHoleList hhole
  rw [hhlen, hTlen, hL₂len] at hev
  obtain ⟨ke, hke⟩ := hev
  obtain ⟨kr, hkr⟩ := hR₁odd
  obtain ⟨km, hkm⟩ := hmodd
  omega

omit [DecidableEq V] [Fintype V] in
/-- Once the auxiliary banister `r-Q-last` and its trajectory `r :: t` are in place, `a` attaches
to `Q` only at `r`, and `last` attaches to `P` only at `b`. -/
private theorem trajectoryConclusion_of_auxiliary_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ y : List V} (hKstair : IsStaircase G A C B a₀ R₀ b₀)
    {a b r last endR : V} {P Q w t : List V}
    (hb : IsRightStar G A C B b) (hlast : IsRightStar G A C B last)
    (hP : IsBanister G A C B a P b) (hQlast : IsBanister G A C B r Q last)
    (hPodd : Odd (pathLength P)) (hQodd : Odd (pathLength Q))
    (halastne : a ≠ last) (hanlast : ¬ G.Adj a last)
    (hdisj : ∀ z ∈ P, z ∉ Q)
    (hsep : G.IsAntiCompleteBetween {z : V | z ∈ P.tail} {z : V | z ∈ Q.dropLast})
    (haNotQ : a ∉ Q) (harne : a ≠ r)
    (hantiR₀ : IsAntipathFrom G (r :: t) r endR)
    (htrajR : IsTrajectoryOfVertex G A y r (r :: t))
    (hrec : TrajectoryConclusion G r Q last t)
    (htB : ∀ u ∈ t, VertexComplete G u B) (haT : VertexComplete G a {u : V | u ∈ t})
    (hQtDisj : ∀ q ∈ Q, q ∉ t)
    (hwone : w.length = 1) (hlastw : last ∈ w) :
    TrajectoryConclusion G a P b w := by
  have := Fintype.ofFinite V
  classical
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hnbex : ∃ z ∈ Q, G.Adj a z :=
    exists_adj_on_auxiliary_banister hG hS hP.isLeftStar hlast halastne hanlast hQlast hQodd
      haNotQ harne hantiR₀ htrajR hrec htB haT hQtDisj
  have haonly : ∀ z ∈ Q, G.Adj a z → z = r := fun z hzQ hza =>
    eq_left_end_of_adj_on_auxiliary_banister hG heven hKstair hP.isLeftStar hlast halastne hanlast
      hQlast hQodd haNotQ hantiR₀ hrec htB haT hQtDisj hzQ hza
  obtain ⟨z0, hz0Q, hz0adj⟩ := hnbex
  have har : G.Adj a r := (haonly z0 hz0Q hz0adj) ▸ hz0adj
  have hL₁ : IsPathFrom G (a :: Q) a last :=
    isPathFrom_cons hQlast.isPathFrom har haNotQ (fun z hz hzr hadj => hzr (haonly z hz hadj))
  obtain ⟨a₁, ha₁A⟩ := hS.nonempty.1
  obtain ⟨R₁, b₁, _, _, _, hstep⟩ := exists_step_with_left_end hS ha₁A
  have hR₁ : IsRungOfStrip G A C B a₁ R₁ b₁ := hstep.rung₁
  have hb₁B : b₁ ∈ B := hR₁.right_mem
  have hR₁odd : Odd (pathLength R₁) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a₀ b₀ R₀ hKstair.isBanister).1 a₁ R₁ b₁ hR₁
  obtain ⟨hL₂, hL₂int, hL₂len⟩ :=
    path_through_rung_to_stars hS hR₁ hP.isLeftStar hlast halastne hanlast
  have hweq : w = [last] := by
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp hwone
    have hul : last = u := List.mem_singleton.mp (hu ▸ hlastw)
    rw [hu, ← hul]
  have hWiff : ∀ z : V, VertexComplete G z {u : V | u ∈ w} ↔ G.Adj z last := fun z =>
    ⟨fun hc => hc last hlastw, fun hadj u hu => (List.mem_singleton.mp (hweq ▸ hu)) ▸ hadj⟩
  have hoddOne : Odd w.length := by rw [hwone]; exact ⟨0, rfl⟩
  by_cases huniq : ∀ z ∈ P, (G.Adj last z ↔ z = b)
  · exact ⟨hoddOne, Or.inl fun r' hr' =>
      ⟨fun hc => (huniq r' hr').1 ((hWiff r').1 hc).symm,
        fun h => (hWiff r').2 ((huniq r' hr').2 h).symm⟩⟩
  · exfalso
    push Not at huniq
    obtain ⟨z, hzP, hzadj⟩ := exists_adj_on_banister_of_length_one hG hP hQlast hPodd hQodd
      hb₁B (hb.complete b₁ hb₁B) (hlast.complete b₁ hb₁B) hL₁ hdisj hsep
    have hexne : ∃ z' ∈ P, G.Adj last z' ∧ z' ≠ b := by
      obtain ⟨u, huP, hu⟩ := huniq
      rcases hu with ⟨hua, hub⟩ | ⟨hua, hub⟩
      · exact ⟨u, huP, hua, hub⟩
      · exact ⟨z, hzP, hzadj, fun he => hua (hub.symm ▸ he ▸ hzadj)⟩
    obtain ⟨z', hz'P, hz'adj, hz'b⟩ := hexne
    exact false_of_adj_off_right_end_of_length_one hG hP hQlast hR₁ hPodd hQodd hR₁odd
      hanlast hL₁ hL₂ hL₂int hL₂len hdisj hsep hz'P hz'adj hz'b

omit [DecidableEq V] [Fintype V] in
/-- The auxiliary banister `r-Q-last` is disjoint from the trajectory tail `t` in `x.take i`. -/
private theorem auxiliary_banister_disjoint_tail {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {x Q t : List V} (hxnodup : x.Nodup)
    {i : ℕ} (hi : i < x.length) {r last : V} (hxilast : x[i] = last)
    (hQlast : IsBanister G A C B r Q last)
    (htrajR : IsTrajectoryOfVertex G A (x.take i) r (r :: t))
    (htidx : ∀ u ∈ t, ∃ (k : ℕ) (hk : k < (x.take i).length), k ≤ (x.take i).length ∧
      (x.take i)[k]'hk = u)
    (htB : ∀ u ∈ t, VertexComplete G u B) : ∀ q ∈ Q, q ∉ t := by
  have hlastNotY : last ∉ x.take i := by
    intro hm
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hm
    have hki : k < i := by simp only [List.length_take] at hk; omega
    have htake : (x.take i)[k]'hk = x[k]'(by omega) := List.getElem_take
    have heq : x[k]'(by omega) = x[i] := htake.symm.trans (hkeq.trans hxilast.symm)
    have := (List.Nodup.getElem_inj_iff hxnodup).mp heq
    omega
  intro q hqQ hqt
  obtain ⟨k, hk, -, hkq⟩ := htidx q hqt
  have hqy : q ∈ x.take i := hkq ▸ List.getElem_mem hk
  by_cases hqr : q = r
  · obtain ⟨⟨-, hrnoty, -⟩, -⟩ := htrajR
    exact hrnoty (hqr ▸ hqy)
  by_cases hqlast : q = last
  · exact hlastNotY (hqlast ▸ hqy)
  obtain ⟨b', hb'B⟩ := hS.nonempty.2
  exact hQlast.interior_anticomplete
    ((mem_interior_iff_of_pathFrom hQlast.isPathFrom).2 ⟨hqQ, hqr, hqlast⟩)
    (Or.inl (Or.inr hb'B)) (htB q hqt b' hb'B)

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the trajectory theorem, with the induction hypothesis for shorter right
sequences, if the tail `w` has exactly one vertex then the conclusion about trajectories holds. -/
theorem trajectoryConclusion_of_length_one [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    {b last : V} (hb : IsRightStar G A C B b)
    (hlast : IsRightStar G A C B last)
    {a : V} {P w : List V}
    (hopt : BOptimalBanister G A C B x a P b)
    (htraj : IsTrajectoryOfVertex G A x a (a :: w))
    (hIH : ∀ (y : List V), y.length < x.length →
      IsRightSequence G A C B y →
      ∀ (d : V), IsRightStar G A C B d →
      ∀ (c : V) (Q : List V), BOptimalBanister G A C B y c Q d →
      ∀ (z : List V), IsTrajectoryOfVertex G A y c (c :: z) →
        TrajectoryConclusion G c Q d z)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hwone : w.length = 1) :
    TrajectoryConclusion G a P b w := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨⟨hKstair, -⟩, -⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hP : IsBanister G A C B a P b := hopt.1
  have ⟨⟨hxnodup, _⟩, _, hxanti⟩ := hx
  have hPodd : Odd (pathLength P) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a b P hP).2
  have haP : a ∈ P := mem_of_head?_eq_some hP.isPathFrom.2.1
  have hantiOne : pathLength (a :: w) = 1 := by simp only [pathLength, List.length_cons, hwone]
  have hac : Gᶜ.Adj a last := isPathFrom_ends_adj_of_length_one hanti hantiOne
  have hanlast : ¬ G.Adj a last := hac.2
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastw : last ∈ w := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact mem_of_getLast?_eq_some h
  obtain ⟨i, hi, j, hj, habirth, hantiData, hidx⟩ :=
    IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom hS hx hP.isLeftStar htraj
  have hxjlast : x[j] = last := Option.some.inj (hantiData.2.2.symm.trans hanti.2.2)
  have hji : j ≤ i := by
    obtain ⟨k, hk, hki, hxklast⟩ := hidx last hlastw
    have hkj : k = j := (List.Nodup.getElem_inj_iff hxnodup).mp (hxklast.trans hxjlast.symm)
    omega
  have habirthFull := habirth
  obtain ⟨-, -, ib, hib, hibEq, -, hibBefore⟩ := habirth
  have hibi : ib = i := (List.Nodup.getElem_inj_iff hxnodup).mp hibEq
  subst ib
  have hij : i = j := by
    by_contra hne
    exact hanlast (hxjlast ▸ hibBefore j (by omega))
  subst j
  have hxilast : x[i] = last := hxjlast
  let y : List V := x.take i
  have hylen : y.length = i := by simp only [y, List.length_take]; omega
  have hyshort : y.length < x.length := by omega
  have hyseq : IsRightSequence G A C B y := rightSequence_take hx i
  have hxianti : VertexAnticomplete G x[i] A := fun z hz => by
    rw [hxilast]; exact hlast.anticomplete z (Or.inl hz)
  obtain ⟨r₀, Q₀, hQ₀, q₀, hq₀y, hr₀q₀⟩ := hxanti i hi hxianti
  have hr₀nc : ¬ VertexComplete G r₀ {z : V | z ∈ y} := fun hc => hr₀q₀ (hc q₀ hq₀y)
  obtain ⟨r, Q, ell, hell, hoptQ, hbirthQ, -⟩ :=
    exists_optimalBanister hyseq ⟨r₀, Q₀, hQ₀, hr₀nc⟩
  have hQlast : IsBanister G A C B r Q last := hxilast ▸ hoptQ.1
  have hQodd : Odd (pathLength Q) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS r last Q hQlast).2
  have hbirthQfull : IsBirth G A C B x r (x[ell]'(by omega)) :=
    isBirth_of_take hxnodup hi hell hbirthQ
  have hearlier : Earlier x (x[ell]'(by omega)) x[i] := ⟨ell, i, by omega, hi, rfl, rfl, by omega⟩
  have hnolink := optimal_halves_not_linked hS.nonempty.1 hopt hQlast
    hbirthQfull habirthFull hearlier
  have hdisj := banisters_disjoint_of_halves_not_linked hS.nonempty.1 hP hQlast hnolink
  have hsep := halves_anticomplete_of_not_linked hnolink
  have haNotQ : a ∉ Q := hdisj a haP
  have harne : a ≠ r := fun he => haNotQ (he ▸ mem_of_head?_eq_some hQlast.isPathFrom.2.1)
  obtain ⟨t, _, _, lastIndex, _, htrajR, _, hantiR₀, htidx⟩ :=
    exists_isTrajectoryOfVertex_of_isLeftStar hS hyseq hoptQ.1.isLeftStar hoptQ.2.1
  have hoptQlast : BOptimalBanister G A C B y r Q last := hxilast ▸ hoptQ
  have hrec := hIH y hyshort hyseq last hlast r Q hoptQlast t htrajR
  have htB : ∀ u ∈ t, VertexComplete G u B := fun u hu => by
    obtain ⟨k, hk, -, hku⟩ := htidx u hu
    exact hku ▸ hyseq.1.2 y[k] (List.getElem_mem hk)
  have haT : VertexComplete G a {u : V | u ∈ t} := fun u hu => by
    obtain ⟨k, hk, -, hku⟩ := htidx u hu
    have hki : k < i := by omega
    have htake : y[k]'hk = x[k]'(by omega) := List.getElem_take
    exact (htake.symm.trans hku) ▸ hibBefore k hki
  have hQtDisj : ∀ q ∈ Q, q ∉ t :=
    auxiliary_banister_disjoint_tail hS hxnodup hi hxilast hQlast htrajR
      (fun u hu => by obtain ⟨k, hk, -, hku⟩ := htidx u hu; exact ⟨k, hk, le_of_lt hk, hku⟩) htB
  exact trajectoryConclusion_of_auxiliary_banister hG heven hKstair hb hlast hP hQlast hPodd hQodd
    hac.ne hanlast hdisj hsep haNotQ harne hantiR₀ htrajR hrec htB haT hQtDisj hwone hlastw

end PaperLib.PerfectGraph
