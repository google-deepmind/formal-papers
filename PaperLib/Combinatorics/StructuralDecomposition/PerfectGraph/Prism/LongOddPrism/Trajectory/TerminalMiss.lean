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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalBanister
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Banister.OptimalSeparation
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.ComplementStars
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.EarlyMiss
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.EmptyMiddleClass
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.StaircaseEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TrajectoryAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# The right end misses only the last vertex

Suppose the banister has length one and `b` sees every trajectory vertex except the last. Then
`b₁-a-w₁-⋯-wₙ-b` is an odd antipath, and the Roussel–Rubio lemma gives a leap. The leap yields a
staircase in the complement that contradicts strong maximality.

## Main results

* `false_of_right_end_misses_only_last`: this case is impossible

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
/-- A birth in a prefix `x.take j` of a duplicate-free list `x` is also a birth in `x`. -/
private theorem isBirth_of_take_prefix
    {G : SimpleGraph V} {A C B : Set V} {x : List V} (hxnodup : x.Nodup)
    {j ell : ℕ} (hj : j < x.length) (hell : ell < (x.take j).length)
    {r : V} (hbirth : IsBirth G A C B (x.take j) r (x.take j)[ell]) :
    IsBirth G A C B x r (x[ell]'(by simp only [List.length_take] at hell; omega)) := by
  have hylen : (x.take j).length = j := by simp only [List.length_take]; omega
  have hellx : ell < x.length := by omega
  have hyellx : (x.take j)[ell]'hell = x[ell]'hellx := List.getElem_take
  obtain ⟨hrleft, -, ell', hell', hell'eq, hell'non, hell'before⟩ := hbirth
  have hell'x : ell' < x.length := by omega
  have htell' : (x.take j)[ell']'hell' = x[ell']'hell'x := List.getElem_take
  have hell'ell : ell' = ell :=
    (List.Nodup.getElem_inj_iff hxnodup).mp (htell'.symm.trans (hell'eq.trans hyellx))
  subst ell'
  have hrncx : ¬ VertexComplete G r {z : V | z ∈ x} := fun hc =>
    hell'non (hyellx.symm ▸ hc x[ell] (List.getElem_mem hellx))
  refine ⟨hrleft, hrncx, ell, hellx, rfl, hyellx ▸ hell'non, fun k hk => ?_⟩
  have hky : k < (x.take j).length := by omega
  have htk : (x.take j)[k]'hky = x[k]'(by omega) := List.getElem_take
  exact htk ▸ hell'before k hk

omit [DecidableEq V] [Fintype V] in
/-- Extending the trajectory antipath `a :: w` by `b₁ ∈ B` on the left and `b` on the right gives
a path in `Gᶜ` from `b₁` to `b`. -/
private theorem extended_antipath_of_terminal_miss
    {G : SimpleGraph V} {A B : Set V} (hS : StepConnected G A (∅ : Set V) B)
    {a b last b₁ : V} {w : List V}
    (ha : IsLeftStar G A (∅ : Set V) B a) (hb : IsRightStar G A (∅ : Set V) B b)
    (hab : G.Adj a b) (hb₁B : b₁ ∈ B)
    (hanti : IsAntipathFrom G (a :: w) a last) (hlastw : last ∈ w)
    (hwB : ∀ z ∈ w, VertexComplete G z B) (hbnotw : b ∉ w)
    (hbBefore : ∀ z ∈ w, z ≠ last → G.Adj b z) (hbmiss : ¬ G.Adj b last) :
    IsPathFrom Gᶜ (b₁ :: ((a :: w) ++ [b])) b₁ b := by
  have hb₁aC : Gᶜ.Adj b₁ a := (G.compl_adj b₁ a).2
    ⟨fun he => ha.notMem (he.symm ▸ Or.inl (Or.inr hb₁B)),
      fun hadj => ha.anticomplete b₁ (Or.inl hb₁B) hadj.symm⟩
  have hblastC : Gᶜ.Adj b last := (G.compl_adj b last).2 ⟨fun he => hbnotw (he ▸ hlastw), hbmiss⟩
  have hb₁b : G.Adj b₁ b := (hb.complete b₁ hb₁B).symm
  have hb₁not : b₁ ∉ a :: w := fun hm =>
    (List.mem_cons.mp hm).elim (fun hba => ha.notMem (hba.symm ▸ Or.inl (Or.inr hb₁B)))
      (fun hbw => bComplete_not_mem_strip hS (hwB b₁ hbw) (Or.inl (Or.inr hb₁B)))
  have hbnot : b ∉ a :: w := fun hm => (List.mem_cons.mp hm).elim hab.ne' hbnotw
  have hb₁other : ∀ z ∈ a :: w, z ≠ a → ¬ Gᶜ.Adj b₁ z := fun z hz hza hadj =>
    ((G.compl_adj b₁ z).mp hadj).2 (hwB z ((List.mem_cons.mp hz).resolve_left hza) b₁ hb₁B).symm
  have hbother : ∀ z ∈ a :: w, z ≠ last → ¬ Gᶜ.Adj b z := fun z hz hzlast hadj =>
    ((G.compl_adj b z).mp hadj).2 <|
      (List.mem_cons.mp hz).elim (fun hza => hza ▸ hab.symm) (fun hzw => hbBefore z hzw hzlast)
  exact isPathFrom_cons_concat hanti hb₁aC hblastC
    (fun hc => ((G.compl_adj b₁ b).mp hc).2 hb₁b) hb₁b.ne hb₁not hbnot hb₁other hbother

omit [DecidableEq V] [Fintype V] in
/-- No edge of the extended antipath `b₁ :: ((a :: w) ++ [b])` is complete in `Gᶜ` to
`Q.dropLast ∪ {a₂}`. -/
private theorem no_complete_edge_on_extended_antipath
    {G : SimpleGraph V} {A B : Set V}
    {a b r last a₂ b₁ : V} {Q w : List V}
    (ha : IsLeftStar G A (∅ : Set V) B a) (hb : IsRightStar G A (∅ : Set V) B b)
    (hQlast : IsBanister G A (∅ : Set V) B r Q last) (hQ2 : 2 ≤ Q.length)
    (ha₂A : a₂ ∈ A) (hb₁B : b₁ ∈ B)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hU : IsPathFrom Gᶜ (b₁ :: ((a :: w) ++ [b])) b₁ b) :
    ¬ ∃ u ∈ b₁ :: ((a :: w) ++ [b]), ∃ v ∈ b₁ :: ((a :: w) ++ [b]),
      EdgeComplete Gᶜ ({z : V | z ∈ Q.dropLast} ∪ {a₂}) u v := by
  classical
  set T : List V := a :: w
  set U : List V := b₁ :: (T ++ [b])
  set D : Set V := {z : V | z ∈ Q.dropLast} ∪ {a₂}
  have hb₁b : G.Adj b₁ b := (hb.complete b₁ hb₁B).symm
  have hIntU : interior U = T := by
    simp only [U, interior, List.tail_cons]
    exact List.dropLast_concat
  have hNoInternal : ∀ z ∈ interior U, ¬ VertexComplete Gᶜ z D := by
    intro z hz hzc
    have hzT : z ∈ T := hIntU ▸ hz
    rcases List.mem_cons.mp hzT with hza | hzw
    · exact ((G.compl_adj z a₂).mp (hzc a₂ (Or.inr rfl))).2 (hza ▸ ha.complete a₂ ha₂A)
    · by_cases hzl : z = last
      · have hpenAdj : G.Adj (Q[Q.length - 2]'(by omega)) last := by
          have h := path_adj_succ hQlast.isPathFrom.1 (i := Q.length - 2) (by omega)
          rw [getElem_congr rfl (by omega : Q.length - 2 + 1 = Q.length - 1) (by omega),
            getElem_last_of_getLast? hQlast.isPathFrom.2.2 (by omega)] at h
          exact h
        have hpenDrop : Q[Q.length - 2]'(by omega) ∈ Q.dropLast :=
          (mem_dropLast_iff_of_pathFrom hQlast.isPathFrom).2 ⟨List.getElem_mem _, hpenAdj.ne⟩
        exact ((G.compl_adj z _).mp (hzc _ (Or.inl hpenDrop))).2 (hzl ▸ hpenAdj.symm)
      · exact ((G.compl_adj z a₂).mp (hzc a₂ (Or.inr rfl))).2 (hbeforeA z hzw hzl a₂ ha₂A)
  rintro ⟨u, hu, v, hv, huv, huD, hvD⟩
  by_cases huI : u ∈ interior U
  · exact hNoInternal u huI huD
  by_cases hvI : v ∈ interior U
  · exact hNoInternal v hvI hvD
  have hend : ∀ z ∈ U, z ∉ interior U → z = b₁ ∨ z = b := fun z hz hzI => by
    by_cases hzb₁ : z = b₁
    · exact Or.inl hzb₁
    · right; by_contra hzb; exact hzI ((mem_interior_iff_of_pathFrom hU).2 ⟨hz, hzb₁, hzb⟩)
  rcases hend u hu huI with hu' | hu' <;> rcases hend v hv hvI with hv' | hv' <;>
    rw [hu', hv'] at huv
  · exact Gᶜ.irrefl huv
  · exact ((G.compl_adj b₁ b).mp huv).2 hb₁b
  · exact ((G.compl_adj b b₁).mp huv).2 hb₁b.symm
  · exact Gᶜ.irrefl huv

omit [DecidableEq V] [Fintype V] in
/-- A complement-side leap `(u, v)` in `Q.dropLast ∪ {a₂}` for `b₁ :: ((a :: w) ++ [b])` forces
`G.Adj u v`, places `u` at the penultimate vertex of `Q`, and characterizes `Gᶜ`-adjacencies of
`u` and `v` on `a :: w`. -/
private theorem compl_leap_endpoint_data {G : SimpleGraph V} {A B : Set V}
    {a b r last a₂ b₁ : V} {Q w : List V}
    (hlast : IsRightStar G A (∅ : Set V) B last) (ha₂A : a₂ ∈ A)
    (hQlast : IsBanister G A (∅ : Set V) B r Q last) (hQ2 : 2 ≤ Q.length)
    (hanti : IsAntipathFrom G (a :: w) a last) (hwlen3 : 3 ≤ w.length)
    (hUD : ∀ z ∈ b₁ :: ((a :: w) ++ [b]), z ∉ ({z : V | z ∈ Q.dropLast} ∪ {a₂}))
    {u v : V} (huD : u ∈ ({z : V | z ∈ Q.dropLast} ∪ {a₂}))
    (hvD : v ∈ ({z : V | z ∈ Q.dropLast} ∪ {a₂}))
    (hleapuv : IsLeapForPath Gᶜ (b₁ :: ((a :: w) ++ [b])) u v) :
    G.Adj u v ∧ u ∈ Q.dropLast ∧ u = Q[Q.length - 2]'(by omega) ∧
      (∀ z ∈ a :: w, Gᶜ.Adj u z ↔ z = a) ∧
      (∀ z ∈ a :: w, Gᶜ.Adj v z ↔ z = last) ∧
      u ∉ a :: w ∧ v ∉ a :: w := by
  set T : List V := a :: w with hTdef
  set U : List V := b₁ :: (T ++ [b]) with hUdef
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastw : last ∈ w := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact mem_of_getLast?_eq_some h
  have hdropIff : ∀ z : V, z ∈ Q.dropLast ↔ (z ∈ Q ∧ z ≠ last) := fun z =>
    mem_dropLast_iff_of_pathFrom hQlast.isPathFrom
  have hTlen : T.length = w.length + 1 := rfl
  have hUlen : U.length = T.length + 2 := length_cons_append_singleton b₁ b T
  have hUget : ∀ (k : ℕ) (hk : k < T.length), U[k + 1]'(by omega) = T[k]'hk := fun k hk => by
    simp only [hUdef, List.getElem_cons_succ, List.getElem_append_left hk]
  have hTlastElem : T[T.length - 1]'(by omega) = last :=
    getElem_last_of_getLast? hanti.2.2 (by omega)
  have hUpen : U[U.length - 2]'(by omega) = last := by
    rw [getElem_congr rfl (by omega : U.length - 2 = (T.length - 1) + 1) (by omega),
      hUget (T.length - 1) (by omega)]
    exact hTlastElem
  have hU1 : U[1]'(by omega) = a := by
    rw [getElem_congr rfl (by omega : (1 : ℕ) = 0 + 1) (by omega), hUget 0 (by omega)]; rfl
  have hTsubU : ∀ z ∈ T, z ∈ U := fun z hz =>
    List.mem_cons_of_mem b₁ (List.mem_append_left _ hz)
  have hUidx : ∀ z ∈ T, ∃ (k : ℕ) (hk : k < U.length),
      1 ≤ k ∧ k ≤ U.length - 2 ∧ U[k]'hk = z := fun z hz => by
    obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp hz
    exact ⟨k + 1, by omega, by omega, by omega, (hUget k hk).trans hkz⟩
  obtain ⟨-, -, huvne, huvnadj, huadj, hvadj⟩ := hleapuv
  have huvG : G.Adj u v := by
    rw [SimpleGraph.compl_adj] at huvnadj; push Not at huvnadj; exact huvnadj huvne
  have huaC : Gᶜ.Adj u a := hU1 ▸ (huadj 1 (by omega)).2 (Or.inr (Or.inl rfl))
  have hulastG : G.Adj u last := by
    have hnot : ¬ Gᶜ.Adj u (U[U.length - 2]'(by omega)) := fun hadj => by
      rcases (huadj (U.length - 2) (by omega)).1 hadj with h | h | h <;> omega
    rw [hUpen, SimpleGraph.compl_adj] at hnot
    push Not at hnot
    exact hnot (fun he => hUD last (hTsubU last (List.mem_cons_of_mem a hlastw)) (he ▸ huD))
  have huQ : u ∈ Q.dropLast := huD.resolve_right fun h =>
    hlast.anticomplete u (Or.inl (h ▸ ha₂A)) hulastG.symm
  have hupen : u = Q[Q.length - 2]'(by omega) :=
    (adj_last_iff_eq_penultimate hQlast.isPathFrom hQ2 ((hdropIff u).1 huQ).1).1 hulastG
  have hvlastC : Gᶜ.Adj v last := hUpen ▸ (hvadj (U.length - 2) (by omega)).2 (Or.inr (Or.inl rfl))
  have hpT : ∀ z ∈ T, (Gᶜ.Adj u z ↔ z = a) := fun z hz => by
    obtain ⟨k, hk, hk1, hk2, hkz⟩ := hUidx z hz
    refine ⟨fun hadj => ?_, fun hza => hza ▸ huaC⟩
    rcases (huadj k hk).1 (hkz.symm ▸ hadj) with h | h | h
    · omega
    · exact hkz.symm.trans ((getElem_congr rfl h hk).trans hU1)
    · omega
  have hqT : ∀ z ∈ T, (Gᶜ.Adj v z ↔ z = last) := fun z hz => by
    obtain ⟨k, hk, hk1, hk2, hkz⟩ := hUidx z hz
    refine ⟨fun hadj => ?_, fun hzl => hzl ▸ hvlastC⟩
    rcases (hvadj k hk).1 (hkz.symm ▸ hadj) with h | h | h
    · omega
    · exact hkz.symm.trans ((getElem_congr rfl h hk).trans hUpen)
    · omega
  exact ⟨huvG, huQ, hupen, hpT, hqT, fun hm => hUD u (hTsubU u hm) huD,
    fun hm => hUD v (hTsubU v hm) hvD⟩

omit [DecidableEq V] [Fintype V] in
/-- A complement-side leap in `Q.dropLast ∪ {a₂}` for `b₁ :: ((a :: w) ++ [b])` gives a staircase
in `Gᶜ` contradicting strong maximality. -/
private theorem false_of_compl_leap_on_auxiliary_banister [Finite V]
    {G : SimpleGraph V} {A B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A (∅ : Set V) B a₀ R₀ b₀)
    {a b r last a₂ b₁ : V} {Q w : List V}
    (ha : IsLeftStar G A (∅ : Set V) B a) (hb : IsRightStar G A (∅ : Set V) B b)
    (hlast : IsRightStar G A (∅ : Set V) B last)
    (hab : G.Adj a b) (ha₂A : a₂ ∈ A)
    (hQlast : IsBanister G A (∅ : Set V) B r Q last) (hQodd : Odd (pathLength Q))
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B) (hbnotw : b ∉ w)
    (hbBefore : ∀ z ∈ w, z ≠ last → G.Adj b z) (hbmiss : ¬ G.Adj b last)
    (hsep : G.IsAntiCompleteBetween {z : V | z ∈ ([a, b] : List V).tail}
      {z : V | z ∈ Q.dropLast})
    (hUD : ∀ z ∈ b₁ :: ((a :: w) ++ [b]), z ∉ ({z : V | z ∈ Q.dropLast} ∪ {a₂}))
    {u v : V} (huD : u ∈ ({z : V | z ∈ Q.dropLast} ∪ {a₂}))
    (hvD : v ∈ ({z : V | z ∈ Q.dropLast} ∪ {a₂}))
    (hleapuv : IsLeapForPath Gᶜ (b₁ :: ((a :: w) ++ [b])) u v) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A (∅ : Set V) B := hKstair.stepConnected
  set T : List V := a :: w with hTdef
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastw : last ∈ w := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact mem_of_getLast?_eq_some h
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQlast.isPathFrom.1
  have hQ2 : 2 ≤ Q.length := by obtain ⟨m, hm⟩ := hQodd; omega
  have hrQ : r ∈ Q := mem_of_head?_eq_some hQlast.isPathFrom.2.1
  have hrlastne : r ≠ last := isPathFrom_ends_ne hQlast.isPathFrom (by omega)
  have hdropIff : ∀ z : V, z ∈ Q.dropLast ↔ (z ∈ Q ∧ z ≠ last) := fun z =>
    mem_dropLast_iff_of_pathFrom hQlast.isPathFrom
  have hrdrop : r ∈ Q.dropLast := (hdropIff r).2 ⟨hrQ, hrlastne⟩
  have hwlen3 : 3 ≤ w.length := by obtain ⟨k, hk⟩ := hodd; omega
  have hT3 : 3 ≤ pathLength T := by simp only [hTdef, pathLength, List.length_cons]; omega
  obtain ⟨huvG, huQ, hupen, hpT, hqT, hunotT, hvnotT⟩ :=
    compl_leap_endpoint_data hlast ha₂A hQlast hQ2 hanti hwlen3 hUD huD hvD hleapuv
  by_cases hQone : pathLength Q = 1
  · have hQeq : Q = [r, last] := path_eq_pair_of_length_one hQlast.isPathFrom hQone
    have hur : u = r := by
      obtain ⟨huQ', hunel⟩ := (hdropIff u).1 huQ
      rw [hQeq, List.mem_cons, List.mem_singleton] at huQ'
      exact huQ'.resolve_right hunel
    rw [hur] at hpT hunotT
    have hrb : ¬ G.Adj r b := fun hadj =>
      hsep (List.mem_singleton_self b) hrdrop hadj.symm
    have hqTb : ∀ z ∈ T, (Gᶜ.Adj b z ↔ z = last) := fun z hz => by
      refine ⟨fun hadj => ?_, fun hzl => hzl ▸ (G.compl_adj b last).2
        ⟨fun he => hbnotw (he ▸ hlastw), hbmiss⟩⟩
      by_contra hzl
      exact ((G.compl_adj b z).mp hadj).2 <|
        (List.mem_cons.mp hz).elim (fun hza => hza ▸ hab.symm) (fun hzw => hbBefore z hzw hzl)
    have hbnotT : b ∉ T := fun hm => (List.mem_cons.mp hm).elim hab.ne' hbnotw
    have hstair := staircase_compl_adjoin_pair (p := r) (q := b) hS
      (stepConnected_compl_adjoin_stars G A B r b hS hQlast.isLeftStar hb hrb)
      ha hlast hbeforeA hwB hanti hT3 hpT hqTb hunotT hbnotT
    exact compl_adjoin_pair_absurd hK rfl hQlast.isLeftStar.notMem hstair
  · have hQ3 : 3 ≤ pathLength Q := by obtain ⟨m, hm⟩ := hQodd; omega
    have hQ4 : 4 ≤ Q.length := by omega
    have huint : u ∈ interior Q :=
      hupen ▸ getElem_mem_interior hQlast.isPathFrom.1 (by omega) (by omega) (by omega)
    have hvQ : v ∈ Q.dropLast := hvD.resolve_right fun he =>
      hQlast.interior_anticomplete huint (Or.inl (Or.inl ha₂A)) (he ▸ huvG)
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp ((hdropIff v).1 hvQ).1
    have hkval : k = Q.length - 3 := by
      have hadj : G.Adj (Q[Q.length - 2]'(by omega)) (Q[k]'hk) := by rw [← hupen, hkv]; exact huvG
      rcases (path_adj_iff hQlast.isPathFrom.1 (by omega) hk).1 hadj with h | h
      · exact absurd (hkv.symm.trans ((getElem_congr rfl (by omega : k = Q.length - 1) hk).trans
          (getElem_last_of_getLast? hQlast.isPathFrom.2.2 (by omega)))) ((hdropIff v).1 hvQ).2
      · omega
    have hvint : v ∈ interior Q :=
      hkv ▸ getElem_mem_interior hQlast.isPathFrom.1 hk (by omega) (by omega)
    have huAB : VertexAnticomplete G u (A ∪ B) := fun _ hz =>
      hQlast.interior_anticomplete huint (Or.inl hz)
    have hvAB : VertexAnticomplete G v (A ∪ B) := fun _ hz =>
      hQlast.interior_anticomplete hvint (Or.inl hz)
    have huOut : u ∉ A ∪ B ∪ (∅ : Set V) := hQlast.notMem u (interior_subset huint)
    have hvOut : v ∉ A ∪ B ∪ (∅ : Set V) := hQlast.notMem v (interior_subset hvint)
    have hstair := staircase_compl_adjoin_pair (p := u) (q := v) hS
      (stepConnected_compl_adjoin_interior_pair hS huOut hvOut huAB hvAB huvG)
      ha hlast hbeforeA hwB hanti hT3 hpT hqT hunotT hvnotT
    exact compl_adjoin_pair_absurd hK rfl huOut hstair

omit [DecidableEq V] [Fintype V] in
/-- Once an auxiliary banister `r-Q-last` separated from `[a, b]` is constructed, applying the
Roussel-Rubio lemma in `Gᶜ` to `b₁ :: ((a :: w) ++ [b])` against `Q.dropLast ∪ {a₂}` gives a
contradiction. -/
private theorem false_of_terminal_miss_with_auxiliary_banister [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {A B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A (∅ : Set V) B a₀ R₀ b₀)
    {a b r last : V} {Q w : List V}
    (ha : IsLeftStar G A (∅ : Set V) B a) (hb : IsRightStar G A (∅ : Set V) B b)
    (hlast : IsRightStar G A (∅ : Set V) B last) (hab : G.Adj a b)
    (hQlast : IsBanister G A (∅ : Set V) B r Q last) (hQodd : Odd (pathLength Q))
    (hanti : IsAntipathFrom G (a :: w) a last) (hlastw : last ∈ w)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B) (hbnotw : b ∉ w)
    (hbBefore : ∀ z ∈ w, z ≠ last → G.Adj b z) (hbmiss : ¬ G.Adj b last)
    (hdisj : ∀ z ∈ ([a, b] : List V), z ∉ Q)
    (hsep : G.IsAntiCompleteBetween {z : V | z ∈ ([a, b] : List V).tail}
      {z : V | z ∈ Q.dropLast}) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A (∅ : Set V) B := hKstair.stepConnected
  have hQlen : Q.length = pathLength Q + 1 := length_eq_pathLength_add_one hQlast.isPathFrom.1
  have hQ2 : 2 ≤ Q.length := by obtain ⟨m, hm⟩ := hQodd; omega
  have hrQ : r ∈ Q := mem_of_head?_eq_some hQlast.isPathFrom.2.1
  have hrlastne : r ≠ last := isPathFrom_ends_ne hQlast.isPathFrom (by omega)
  have hdropIff : ∀ z : V, z ∈ Q.dropLast ↔ (z ∈ Q ∧ z ≠ last) := fun z =>
    mem_dropLast_iff_of_pathFrom hQlast.isPathFrom
  have hrdrop : r ∈ Q.dropLast := (hdropIff r).2 ⟨hrQ, hrlastne⟩
  have hdropOut : ∀ z ∈ Q.dropLast, z ∉ A ∪ B ∪ (∅ : Set V) := fun z hz =>
    hQlast.notMem z ((hdropIff z).1 hz).1
  have hdropAntiB : ∀ z ∈ Q.dropLast, ∀ u ∈ B, ¬ G.Adj z u := by
    intro z hz u hu
    obtain ⟨hzQ, hzl⟩ := (hdropIff z).1 hz
    by_cases hzr : z = r
    · exact hzr ▸ hQlast.isLeftStar.anticomplete u (Or.inl hu)
    · exact hQlast.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hQlast.isPathFrom).2 ⟨hzQ, hzr, hzl⟩) (Or.inl (Or.inr hu))
  obtain ⟨a₂, ha₂A⟩ := hS.nonempty.1
  obtain ⟨b₁, hb₁B, ha₂b₁⟩ := exists_right_nonneighbor hS ha₂A
  set T : List V := a :: w
  set U : List V := b₁ :: (T ++ [b])
  have hU : IsPathFrom Gᶜ U b₁ b :=
    extended_antipath_of_terminal_miss hS ha hb hab hb₁B hanti hlastw hwB hbnotw hbBefore hbmiss
  have hUplen : pathLength U = w.length + 2 := by
    have := pathLength_cons_append_singleton b₁ b T
    simp only [T, List.length_cons] at this
    exact this
  have hUodd : Odd (pathLength U) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  have hU5 : 5 ≤ pathLength U := by obtain ⟨k, hk⟩ := hodd; omega
  set D : Set V := {z : V | z ∈ Q.dropLast} ∪ {a₂}
  have hDanti : AnticonnectedSet Gᶜ D := by
    have hDsing : ConnectedSet G ({a₂} : Set V) := fun u v =>
      (Subtype.ext (u.2.trans v.2.symm) : u = v) ▸ SimpleGraph.Reachable.refl u
    have hDconn : ConnectedSet G D := connectedSet_union
      (connectedSet_setOf_mem_of_isPathList (isPathList_dropLast hQlast.isPathFrom.1 hQ2))
      hDsing (Or.inr ⟨r, hrdrop, a₂, rfl, hQlast.isLeftStar.complete a₂ ha₂A⟩)
    simpa only [AnticonnectedSet, compl_compl] using hDconn
  have hUD : ∀ z ∈ U, z ∉ D := by
    intro z hz hzD
    have hzcase := (mem_cons_append_singleton (x := z) (s := b₁) (t := b) (p := T)).1 hz
    rcases hzD with hzQ | hza₂
    · rcases hzcase with h | h | h
      · exact hdropOut z hzQ (h ▸ Or.inl (Or.inr hb₁B))
      · rcases List.mem_cons.mp h with hza | hzw
        · exact hdisj a List.mem_cons_self (hza ▸ ((hdropIff z).1 hzQ).1)
        · obtain ⟨b', hb'B⟩ := hS.nonempty.2
          exact hdropAntiB z hzQ b' hb'B (hwB z hzw b' hb'B)
      · exact hdisj b (List.mem_cons_of_mem _ (List.mem_singleton_self b))
          (h ▸ ((hdropIff z).1 hzQ).1)
    · have hza : z = a₂ := hza₂
      rcases hzcase with h | h | h
      · exact Set.disjoint_left.mp hS.disjoint.1 ha₂A (hza ▸ h ▸ hb₁B)
      · rcases List.mem_cons.mp h with hzaa | hzw
        · exact ha.notMem (hzaa ▸ hza ▸ Or.inl (Or.inl ha₂A))
        · exact bComplete_not_mem_strip hS (hwB z hzw) (hza ▸ Or.inl (Or.inl ha₂A))
      · exact hb.notMem (h ▸ hza ▸ Or.inl (Or.inl ha₂A))
  have hb₁D : VertexComplete Gᶜ b₁ D := by
    rintro z (hzQ | hza₂)
    · exact (G.compl_adj b₁ z).2
        ⟨fun he => hdropOut z hzQ (he ▸ Or.inl (Or.inr hb₁B)),
          fun hadj => hdropAntiB z hzQ b₁ hb₁B hadj.symm⟩
    · rw [Set.mem_singleton_iff.mp hza₂]
      exact (G.compl_adj b₁ a₂).2
        ⟨fun he => Set.disjoint_left.mp hS.disjoint.1 ha₂A (he.symm ▸ hb₁B),
          fun hadj => ha₂b₁ hadj.symm⟩
  have hbD : VertexComplete Gᶜ b D := by
    rintro z (hzQ | hza₂)
    · exact (G.compl_adj b z).2
        ⟨fun he => hdisj b (List.mem_cons_of_mem _ (List.mem_singleton_self b))
            (he ▸ ((hdropIff z).1 hzQ).1),
          hsep (List.mem_singleton_self b) hzQ⟩
    · rw [Set.mem_singleton_iff.mp hza₂]
      exact (G.compl_adj b a₂).2
        ⟨fun he => hb.notMem (he.symm ▸ Or.inl (Or.inl ha₂A)), hb.anticomplete a₂ (Or.inl ha₂A)⟩
  rcases completeEdge_or_leap_or_short_antipath Gᶜ hG.compl D hDanti U b₁ b
      hU hUD hUodd hb₁D hbD with hedge | ⟨-, u, huD, v, hvD, hleapuv⟩ | ⟨hthree, -⟩
  · exact no_complete_edge_on_extended_antipath ha hb hQlast hQ2 ha₂A hb₁B hbeforeA hU hedge
  · exact false_of_compl_leap_on_auxiliary_banister hK ha hb hlast hab ha₂A hQlast hQodd
      hanti hodd hwlong hbeforeA hwB hbnotw hbBefore hbmiss hsep hUD huD hvD hleapuv
  · omega

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the trajectory theorem, with `R` of length one and the last tail vertex a
right star, it is impossible that `b` sees every tail vertex except the last one. -/
theorem false_of_right_end_misses_only_last [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V),
      IsEvenPrism G s t R₁ R₂ R₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ x : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    (hx : IsRightSequence G A C B x)
    {b : V} (hb : IsRightStar G A C B b)
    {a : V} {R w : List V}
    (hopt : BOptimalBanister G A C B x a R b)
    (htraj : IsTrajectoryOfVertex G A x a (a :: w))
    (hRone : pathLength R = 1)
    {last : V} (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hbnotw : b ∉ w)
    (hbBefore : ∀ z ∈ w, z ≠ last → G.Adj b z)
    (hbmiss : ¬ G.Adj b last)
    (hlast : IsRightStar G A C B last) : False := by
  have := Fintype.ofFinite V
  classical
  have hCempty : C = ∅ := middle_empty_of_last_rightStar hG heven hK
    hopt.1.isLeftStar hlast hanti hodd hwlong hbeforeA hwB
  subst hCempty
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A (∅ : Set V) B := hKstair.stepConnected
  have hR : IsBanister G A (∅ : Set V) B a R b := hopt.1
  have ⟨⟨hxnodup, _⟩, _, hxanti⟩ := hx
  have hab : G.Adj a b := isPathFrom_ends_adj_of_length_one hR.isPathFrom hRone
  have hReq : R = [a, b] := path_eq_pair_of_length_one hR.isPathFrom hRone
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastw : last ∈ w := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact mem_of_getLast?_eq_some h
  obtain ⟨i, hi, j, hj, habirth, hantiData, hidx⟩ :=
    IsTrajectoryOfVertex.exists_isBirth_isAntipathFrom hS hx hR.isLeftStar htraj
  have hxjlast : x[j] = last := Option.some.inj (hantiData.2.2.symm.trans hanti.2.2)
  have hji : j ≤ i := by
    obtain ⟨k, hk, hki, hxklast⟩ := hidx last hlastw
    have hkj : k = j := (List.Nodup.getElem_inj_iff hxnodup).mp (hxklast.trans hxjlast.symm)
    omega
  let y : List V := x.take j
  have hylen : y.length = j := by simp only [y, List.length_take]; omega
  have hyseq : IsRightSequence G A (∅ : Set V) B y := rightSequence_take hx j
  have hxjanti : VertexAnticomplete G x[j] A := fun z hz => by
    rw [hxjlast]; exact hlast.anticomplete z (Or.inl hz)
  obtain ⟨r₀, Q₀, hQ₀, q, hqy, hr₀q⟩ := hxanti j hj hxjanti
  have hr₀nc : ¬ VertexComplete G r₀ {z : V | z ∈ y} := fun hc => hr₀q (hc q hqy)
  obtain ⟨r, Q, ell, hell, hoptQ, hbirthQ, -⟩ :=
    exists_optimalBanister hyseq ⟨r₀, Q₀, hQ₀, hr₀nc⟩
  have hQlast : IsBanister G A (∅ : Set V) B r Q last := hxjlast ▸ hoptQ.1
  have hbirthQfull : IsBirth G A (∅ : Set V) B x r (x[ell]'(by omega)) :=
    isBirth_of_take_prefix hxnodup hj hell hbirthQ
  have hearlier : Earlier x (x[ell]'(by omega)) x[i] := ⟨ell, i, by omega, hi, rfl, rfl, by omega⟩
  have hnolink := optimal_halves_not_linked hS.nonempty.1 hopt hQlast
    hbirthQfull habirth hearlier
  have hsep := halves_anticomplete_of_not_linked hnolink
  have hdisj := banisters_disjoint_of_halves_not_linked hS.nonempty.1 hR hQlast hnolink
  have hQodd : Odd (pathLength Q) :=
    (odd_rungs_and_odd_banister G hG heven A (∅ : Set V) B hS r last Q hQlast).2
  exact false_of_terminal_miss_with_auxiliary_banister hG hK hR.isLeftStar hb hlast hab hQlast
    hQodd hanti hlastw hodd hwlong hbeforeA hwB hbnotw hbBefore hbmiss (hReq ▸ hdisj) (hReq ▸ hsep)

end PaperLib.PerfectGraph
