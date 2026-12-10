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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Hyperprism.Rungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.EarlyMiss
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.StaircaseEnlargement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.OddPathLeap
import Mathlib.Tactic.TypeStar

/-!
# When no edge of the banister is complete

If `b` is not complete to the trajectory minus its last vertex, and no edge of the banister is, then
the conclusion about trajectories holds. The path `a₁-a-R-b-b₂` has complete ends and no complete
edge, so it has a leap. The leap either enlarges the staircase or gives the required antipath.

## Main results

* `trajectoryConclusion_of_no_complete_edge`: the conclusion when no edge is complete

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
/-- A leap in `w.dropLast` for the extended banister `a₁ :: (R ++ [b₂])` yields a larger staircase
and contradicts maximality. -/
private theorem false_of_leap_in_dropLast [Finite V]
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    {a b last a₁ b₂ : V} {R w : List V}
    (hR : IsBanister G A C B a R b) (hR3 : 3 ≤ pathLength R)
    (hW'mem : ∀ z ∈ w.dropLast, z ∈ w ∧ z ≠ last)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    {x y : V} (hxW : x ∈ w.dropLast) (hyW : y ∈ w.dropLast)
    (hleapxy : IsLeapForPath G (a₁ :: (R ++ [b₂])) x y) : False := by
  have := Fintype.ofFinite V
  classical
  have hS : StepConnected G A C B := hK.1.stepConnected
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hR.isPathFrom.1
  have hRpos : 0 < R.length := by omega
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  have hRb : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.isPathFrom.2.2 hRpos
  set U : List V := a₁ :: (R ++ [b₂]) with hUdef
  have hUlen : U.length = R.length + 2 := length_cons_append_singleton a₁ b₂ R
  have hUget : ∀ (j : ℕ) (hj : j < R.length), U[j + 1]'(by omega) = R[j]'hj := fun j hj => by
    simp only [hUdef, List.getElem_cons_succ, List.getElem_append_left hj]
  obtain ⟨-, -, hxyne, hxynadj, hxadj, hyadj⟩ := hleapxy
  have hxw : x ∈ w := (hW'mem x hxW).1
  have hyw : y ∈ w := (hW'mem y hyW).1
  have hxAB : VertexComplete G x (A ∪ B) := fun z hz =>
    hz.elim (hbeforeA x hxw (hW'mem x hxW).2 z) (hwB x hxw z)
  have hyAB : VertexComplete G y (A ∪ B) := fun z hz =>
    hz.elim (hbeforeA y hyw (hW'mem y hyW).2 z) (hwB y hyw z)
  have hxout : x ∉ A ∪ B ∪ C := bComplete_not_mem_strip hS (hwB x hxw)
  have hyout : y ∉ A ∪ B ∪ C := bComplete_not_mem_strip hS (hwB y hyw)
  have hxa : G.Adj x a := by
    have h1 := (hxadj 1 (by omega)).2 (Or.inr (Or.inl rfl))
    rw [hUget 0 hRpos, hR0] at h1
    exact h1
  have hxother : ∀ z ∈ R, z ≠ a → ¬ G.Adj x z := by
    intro z hz hza hadj
    obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
    have hj0 : j ≠ 0 := fun he => hza (hjz ▸ (getElem_congr rfl he hj).trans hR0)
    have hxj : G.Adj x (U[j + 1]'(by omega)) := by rw [hUget j hj, hjz]; exact hadj
    rcases (hxadj (j + 1) (by omega)).1 hxj with h | h | h <;> omega
  have hyb : G.Adj y b := by
    have hlt : U.length - 2 < U.length := by omega
    have h1 := (hyadj (U.length - 2) hlt).2 (Or.inr (Or.inl rfl))
    have hidx : U.length - 2 = (R.length - 1) + 1 := by omega
    have heq : U[U.length - 2]'hlt = b := by
      rw [getElem_congr rfl hidx hlt, hUget (R.length - 1) (by omega)]
      exact hRb
    rw [heq] at h1
    exact h1
  have hyother : ∀ z ∈ R, z ≠ b → ¬ G.Adj y z := by
    intro z hz hzb hadj
    obtain ⟨j, hj, hjz⟩ := List.mem_iff_getElem.mp hz
    have hjne : j ≠ R.length - 1 := fun he => hzb (hjz ▸ (getElem_congr rfl he hj).trans hRb)
    have hyj : G.Adj y (U[j + 1]'(by omega)) := by rw [hUget j hj, hjz]; exact hadj
    rcases (hyadj (j + 1) (by omega)).1 hyj with h | h | h <;> omega
  exact adjoin_complete_pair_absurd hK hxout
    (staircase_adjoin_complete_pair hS hxout hyout hxAB hyAB hxyne hxynadj
      hR hxa hyb hxother hyother hR3)

omit [DecidableEq V] [Fintype V] in
/-- A banister of length at least three cannot avoid complete edges to `w.dropLast` when `b` misses
a vertex of `w.dropLast`. -/
private theorem false_of_long_banister_no_complete_edge [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    (heven : ¬ ∃ (s t : Fin 3 → V) (P₁ P₂ P₃ : List V), IsEvenPrism G s t P₁ P₂ P₃)
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : StronglyMaximalStaircase G A C B a₀ R₀ b₀)
    {a b last : V} {R w : List V}
    (hR : IsBanister G A C B a R b) (hRone : pathLength R ≠ 1)
    (hanti : IsAntipathFrom G (a :: w) a last)
    (hwlong : 1 < w.length)
    (hW'mem : ∀ z ∈ w.dropLast, z ∈ w ∧ z ≠ last)
    (hw0W' : (w[0]'(by omega)) ∈ w.dropLast)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hbnotw : b ∉ w)
    (hbmiss : ¬ VertexComplete G b {z : V | z ∈ w.dropLast})
    (hnoedge : ¬ ∃ u ∈ R, ∃ v ∈ R, EdgeComplete G {z : V | z ∈ w.dropLast} u v) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  set W' : Set V := {z : V | z ∈ w.dropLast}
  have hRodd : Odd (pathLength R) :=
    (odd_rungs_and_odd_banister G hG heven A C B hS a b R hR).2
  have hR3 : 3 ≤ pathLength R := by obtain ⟨m, hm⟩ := hRodd; omega
  have hRlen : R.length = pathLength R + 1 := length_eq_pathLength_add_one hR.isPathFrom.1
  obtain ⟨a₁, ha₁A⟩ := hS.nonempty.1
  obtain ⟨b₂, hb₂B, ha₁b₂⟩ := exists_right_nonneighbor hS ha₁A
  have ha₁ne : a₁ ≠ b₂ := fun he => Set.disjoint_left.mp hS.disjoint.1 ha₁A (he ▸ hb₂B)
  have ha₁a : G.Adj a₁ a := (hR.isLeftStar.complete a₁ ha₁A).symm
  have hb₂b : G.Adj b₂ b := (hR.isRightStar.complete b₂ hb₂B).symm
  have ha₁notR : a₁ ∉ R := fun h => hR.notMem a₁ h (Or.inl (Or.inl ha₁A))
  have hb₂notR : b₂ ∉ R := fun h => hR.notMem b₂ h (Or.inl (Or.inr hb₂B))
  have ha₁other : ∀ z ∈ R, z ≠ a → ¬ G.Adj a₁ z := by
    intro z hz hza hadj
    by_cases hzb : z = b
    · exact hR.isRightStar.anticomplete a₁ (Or.inl ha₁A) (hzb ▸ hadj).symm
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inl ha₁A)) hadj.symm
  have hb₂other : ∀ z ∈ R, z ≠ b → ¬ G.Adj b₂ z := by
    intro z hz hzb hadj
    by_cases hza : z = a
    · exact hR.isLeftStar.anticomplete b₂ (Or.inl hb₂B) (hza ▸ hadj).symm
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inr hb₂B)) hadj.symm
  set U : List V := a₁ :: (R ++ [b₂])
  have hU : IsPathFrom G U a₁ b₂ :=
    isPathFrom_cons_concat hR.isPathFrom ha₁a hb₂b ha₁b₂ ha₁ne ha₁notR hb₂notR ha₁other hb₂other
  have hUplen : pathLength U = R.length + 1 := pathLength_cons_append_singleton a₁ b₂ R
  have hUodd : Odd (pathLength U) := by obtain ⟨m, hm⟩ := hRodd; exact ⟨m + 1, by omega⟩
  have hUmem : ∀ z ∈ U, z = a₁ ∨ z ∈ R ∨ z = b₂ := fun z hz =>
    (mem_cons_append_singleton (x := z) (s := a₁) (t := b₂) (p := R)).1 hz
  have hRW' : ∀ z ∈ R, z ∉ W' := by
    intro z hz hzW
    obtain ⟨b', hb'B⟩ := hS.nonempty.2
    have hzw : z ∈ w := (hW'mem z hzW).1
    by_cases hza : z = a
    · exact (List.nodup_cons.mp (path_nodup hanti.1)).1 (hza ▸ hzw)
    by_cases hzb : z = b
    · exact hbnotw (hzb ▸ hzw)
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨hz, hza, hzb⟩)
        (Or.inl (Or.inr hb'B)) (hwB z hzw b' hb'B)
  have hUW' : ∀ z ∈ U, z ∉ W' := fun z hz hzW => by
    rcases hUmem z hz with hz₁ | hz₂ | hz₃
    · exact bComplete_not_mem_strip hS (hwB z (hW'mem z hzW).1) (hz₁ ▸ Or.inl (Or.inl ha₁A))
    · exact hRW' z hz₂ hzW
    · exact bComplete_not_mem_strip hS (hwB z (hW'mem z hzW).1) (hz₃ ▸ Or.inl (Or.inr hb₂B))
  have ha₁W' : VertexComplete G a₁ W' := fun z hz =>
    (hbeforeA z (hW'mem z hz).1 (hW'mem z hz).2 a₁ ha₁A).symm
  have hb₂W' : VertexComplete G b₂ W' := fun z hz => (hwB z (hW'mem z hz).1 b₂ hb₂B).symm
  have hW'anti : AnticonnectedSet G W' :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_dropLast (isPathList_tail hanti.1 (by simp only [List.length_cons]; omega))
        (by omega))
  have haNotW' : ¬ VertexComplete G a W' := by
    intro hc
    have hp := path_adj_succ hanti.1 (i := 0) (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp
    exact hp.2 (hc _ hw0W')
  rcases completeEdge_or_leap_or_short_antipath G hG W' hW'anti U a₁ b₂ hU hUW'
      hUodd ha₁W' hb₂W' with hedge | hleap | hshort
  · obtain ⟨u, hu, v, hv, huv, huW, hvW⟩ := hedge
    rcases hUmem u hu with hu₁ | hu₂ | hu₃ <;> rcases hUmem v hv with hv₁ | hv₂ | hv₃
    · exact huv.ne (hu₁.trans hv₁.symm)
    · exact if hva : v = a then haNotW' (hva ▸ hvW) else ha₁other v hv₂ hva (hu₁ ▸ huv)
    · exact ha₁b₂ (hu₁ ▸ hv₃ ▸ huv)
    · exact if hua : u = a then haNotW' (hua ▸ huW) else ha₁other u hu₂ hua (hv₁ ▸ huv.symm)
    · exact hnoedge ⟨u, hu₂, v, hv₂, huv, huW, hvW⟩
    · exact if hub : u = b then hbmiss (hub ▸ huW) else hb₂other u hu₂ hub (hv₃ ▸ huv.symm)
    · exact ha₁b₂ (hv₁ ▸ hu₃ ▸ huv.symm)
    · exact if hvb : v = b then hbmiss (hvb ▸ hvW) else hb₂other v hv₂ hvb (hu₃ ▸ huv)
    · exact huv.ne (hu₃.trans hv₃.symm)
  · obtain ⟨-, x, hxW, y, hyW, hleapxy⟩ := hleap
    exact false_of_leap_in_dropLast hK.1 hR hR3 hW'mem hbeforeA hwB hxW hyW hleapxy
  · obtain ⟨h3, -⟩ := hshort
    omega

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the trajectory theorem with a tail of more than one vertex, if `b` is not
complete to the tail minus its last vertex and no edge of `R` is complete to it, then the conclusion
about trajectories holds. -/
theorem trajectoryConclusion_of_no_complete_edge [Finite V]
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
    (hbmiss : ¬ VertexComplete G b {z : V | z ∈ w.dropLast})
    (hnoedge : ¬ ∃ u ∈ R, ∃ v ∈ R, EdgeComplete G {z : V | z ∈ w.dropLast} u v) :
    TrajectoryConclusion G a R b w := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hwnodup : w.Nodup := (List.nodup_cons.mp (path_nodup hanti.1)).2
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlastW : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  have hlastEq : w.getLast hwne = last := by
    have hh := hlastW
    rw [List.getLast?_eq_some_getLast hwne] at hh
    exact Option.some.inj hh
  have hlastElem : w[w.length - 1]'(by omega) = last :=
    getElem_last_of_getLast? hlastW (by omega)
  have hW'mem : ∀ z ∈ w.dropLast, z ∈ w ∧ z ≠ last := fun z hz => by
    have h := (mem_dropLast_iff hwnodup hwne).1 hz
    exact ⟨h.1, hlastEq ▸ h.2⟩
  have hw0W' : (w[0]'(by omega)) ∈ w.dropLast := by
    apply (mem_dropLast_iff hwnodup hwne).2
    refine ⟨List.getElem_mem _, ?_⟩
    rw [hlastEq]
    intro he
    have := (List.Nodup.getElem_inj_iff hwnodup).mp (he.trans hlastElem.symm)
    omega
  by_cases hRone : pathLength R = 1
  · have hex : ∃ k : ℕ, ∃ hk : k < w.length, ¬ G.Adj b (w[k]'hk) := by
      rw [VertexComplete] at hbmiss
      push Not at hbmiss
      obtain ⟨z, hzW, hbz⟩ := hbmiss
      obtain ⟨k, hk, hkz⟩ := List.mem_iff_getElem.mp (hW'mem z hzW).1
      exact ⟨k, hk, hkz.symm ▸ hbz⟩
    set k : ℕ := Nat.find hex
    obtain ⟨hk, hbk⟩ := Nat.find_spec hex
    have hbprev : ∀ (j : ℕ) (hj : j < k), G.Adj b (w[j]'(by omega)) := by
      intro j hj
      by_contra hn
      exact Nat.find_min hex hj ⟨by omega, hn⟩
    have hkearly : k + 1 < w.length := by
      rw [VertexComplete] at hbmiss
      push Not at hbmiss
      obtain ⟨z, hzW, hbz⟩ := hbmiss
      obtain ⟨k₀, hk₀, hk₀z⟩ := List.mem_iff_getElem.mp (hW'mem z hzW).1
      have hk₀ne : k₀ ≠ w.length - 1 := fun he =>
        (hW'mem z hzW).2 (hk₀z ▸ (getElem_congr rfl he hk₀).trans hlastElem)
      have hkk₀ : k ≤ k₀ := Nat.find_le ⟨hk₀, hk₀z.symm ▸ hbz⟩
      omega
    have hab : G.Adj a b := isPathFrom_ends_adj_of_length_one hR.isPathFrom hRone
    obtain ⟨hkeven, hantiPrefix⟩ := early_miss_gives_second_outcome
      hG hS hR.isLeftStar hR.isRightStar hab hanti hbeforeA hwB hbnotw k hk hbk hbprev hkearly
    exact ⟨hodd, Or.inr ⟨hRone, k + 1, hkeven, by omega, hkearly, hantiPrefix⟩⟩
  · exact (false_of_long_banister_no_complete_edge hG heven hK hR hRone hanti hwlong hW'mem hw0W'
      hbeforeA hwB hbnotw hbmiss hnoedge).elim

end PaperLib.PerfectGraph
