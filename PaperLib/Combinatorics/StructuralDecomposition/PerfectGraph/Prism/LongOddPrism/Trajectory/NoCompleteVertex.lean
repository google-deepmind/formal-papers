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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.NoCompleteEdge
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Trajectory.TerminalMiss
import Mathlib.Tactic.TypeStar

/-!
# When no banister vertex is complete

If no vertex of the banister is complete to the trajectory, then the conclusion about trajectories
holds. The previous case gives a vertex complete to the trajectory minus its last vertex. It must be
`b`, and the banister has length one. The remaining case is ruled out in
`false_of_right_end_misses_only_last`.

## Main results

* `trajectoryConclusion_of_no_complete_vertex`: the conclusion when no vertex is complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- A vertex outside an odd-tail antipath `a :: w` that is complete to `w.dropLast` and nonadjacent
to `last` must be adjacent to `a`. -/
private theorem adj_left_end_of_complete_dropLast [Finite V]
    {G : SimpleGraph V} (hG : IsBerge G)
    {a last u : V} {w : List V} (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hune : u ≠ a) (hunotw : u ∉ w) (hulast : ¬ G.Adj u last)
    (huW : VertexComplete G u {z : V | z ∈ w.dropLast}) : G.Adj a u := by
  have := Fintype.ofFinite V
  classical
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hwnodup : w.Nodup := (List.nodup_cons.mp (path_nodup hanti.1)).2
  have hlastW : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  have hlastEq : w.getLast hwne = last := by
    have hh := hlastW
    rw [List.getLast?_eq_some_getLast hwne] at hh
    exact Option.some.inj hh
  have hlastw : last ∈ w := mem_of_getLast?_eq_some hlastW
  have hW'mem : ∀ z, z ∈ w.dropLast ↔ (z ∈ w ∧ z ≠ last) := fun z => by
    rw [mem_dropLast_iff hwnodup hwne, hlastEq]
  by_contra hnadj
  have hone : IsPathFrom Gᶜ [u] u u := ⟨isPathList_singleton Gᶜ u, rfl, rfl⟩
  have hdisj : ∀ z ∈ a :: w, z ∉ [u] := fun z hz hzv => by
    have hzeq : z = u := List.mem_singleton.mp hzv
    exact (List.mem_cons.mp hz).elim (fun h => hune (hzeq ▸ h)) (fun h => hunotw (hzeq ▸ h))
  have hcross : ∀ z ∈ a :: w, ∀ y ∈ [u],
      (Gᶜ.Adj z y ↔ (z = last ∧ y = u) ∨ (z = a ∧ y = u)) := by
    intro z hz y hy
    rw [List.mem_singleton.mp hy]
    constructor
    · intro hzy
      rcases List.mem_cons.mp hz with h | h
      · exact Or.inr ⟨h, rfl⟩
      · by_cases hzl : z = last
        · exact Or.inl ⟨hzl, rfl⟩
        · exact absurd (huW z ((hW'mem z).2 ⟨h, hzl⟩)).symm hzy.2
    · rintro (⟨hzl, -⟩ | ⟨hza, -⟩)
      · rw [hzl]
        exact (G.compl_adj last u).mpr ⟨fun he => hunotw (he ▸ hlastw), fun hh => hulast hh.symm⟩
      · rw [hza]
        exact (G.compl_adj a u).mpr ⟨hune.symm, hnadj⟩
  have hhole : IsHoleList Gᶜ ((a :: w) ++ [u]) :=
    glue_hole hanti hone hdisj hcross
      (by simp only [List.length_cons, List.length_nil]; omega)
  have hev := hG.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_cons, List.length_nil] at hev
  obtain ⟨kk, hkk⟩ := hodd
  rw [Nat.even_iff] at hev
  omega

omit [DecidableEq V] [Fintype V] in
/-- The starting vertex of an induced path has at most one neighbour on the path. -/
private theorem eq_of_adj_start_on_path
    {G : SimpleGraph V} {a b z z' : V} {R : List V}
    (hR : IsPathFrom G R a b) (hz : z ∈ R) (haz : G.Adj a z)
    (hz' : z' ∈ R) (haz' : G.Adj a z') : z = z' := by
  have hRpos : 0 < R.length := path_length_pos hR.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.2.1 hRpos
  have key : ∀ u ∈ R, G.Adj a u → ∃ h : 1 < R.length, u = R[1]'h := by
    intro u hu hau
    obtain ⟨k, hk, hku⟩ := List.mem_iff_getElem.mp hu
    have h1 : G.Adj (R[0]'hRpos) (R[k]'hk) := by rw [hR0, hku]; exact hau
    have hcase := (path_adj_iff hR.1 hRpos hk).1 h1
    have hk1 : k = 1 := by omega
    exact ⟨by omega, hku ▸ getElem_congr rfl hk1 hk⟩
  obtain ⟨_, hz1⟩ := key z hz haz
  obtain ⟨_, hz1'⟩ := key z' hz' haz'
  rw [hz1, hz1']

omit [DecidableEq V] [Fintype V] in
/-- In the setting of the trajectory theorem, if the last tail vertex is a right star and no vertex
of `R` is complete to the tail, then the conclusion about trajectories holds. -/
theorem trajectoryConclusion_of_no_complete_vertex [Finite V]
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
    {last : V} (hanti : IsAntipathFrom G (a :: w) a last)
    (hodd : Odd w.length) (hwlong : 1 < w.length)
    (hbeforeA : ∀ z ∈ w, z ≠ last → VertexComplete G z A)
    (hwB : ∀ z ∈ w, VertexComplete G z B)
    (hbnotw : b ∉ w)
    (hlast : IsRightStar G A C B last)
    (hnoW : ∀ r ∈ R, ¬ VertexComplete G r {u : V | u ∈ w}) :
    TrajectoryConclusion G a R b w := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hKstair, _⟩, _⟩ := hK
  have hS : StepConnected G A C B := hKstair.stepConnected
  have hR : IsBanister G A C B a R b := hopt.1
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hwnodup : w.Nodup := (List.nodup_cons.mp (path_nodup hanti.1)).2
  have hlastW : w.getLast? = some last := by
    have h := hanti.2.2
    rw [List.getLast?_cons_of_ne_nil hwne] at h
    exact h
  have hlastEq : w.getLast hwne = last := by
    have hh := hlastW
    rw [List.getLast?_eq_some_getLast hwne] at hh
    exact Option.some.inj hh
  have hW'mem : ∀ z, z ∈ w.dropLast ↔ (z ∈ w ∧ z ≠ last) := fun z => by
    rw [mem_dropLast_iff hwnodup hwne, hlastEq]
  have hbP : b ∈ R := mem_of_getLast?_eq_some hR.isPathFrom.2.2
  have hRpos : 0 < R.length := path_length_pos hR.isPathFrom.1
  have hR0 : R[0]'hRpos = a := getElem_zero_of_head? hR.isPathFrom.2.1 hRpos
  have hRb : R[R.length - 1]'(by omega) = b := getElem_last_of_getLast? hR.isPathFrom.2.2 hRpos
  have hlastElem : w[w.length - 1]'(by omega) = last :=
    getElem_last_of_getLast? hlastW (by omega)
  have hw0 : (w[0]'(by omega)) ∈ w.dropLast := by
    rw [hW'mem]
    refine ⟨List.getElem_mem _, fun he => ?_⟩
    have := (List.Nodup.getElem_inj_iff hwnodup).mp (he.trans hlastElem.symm)
    omega
  have haNotW' : ¬ VertexComplete G a {z : V | z ∈ w.dropLast} := by
    intro hc
    have hp := path_adj_succ hanti.1 (i := 0) (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hp
    exact hp.2 (hc _ hw0)
  have hmissLast : ∀ u ∈ R, VertexComplete G u {z : V | z ∈ w.dropLast} → ¬ G.Adj u last := by
    intro u huR huW hadj
    refine hnoW u huR fun z hz => ?_
    exact if hzl : z = last then hzl ▸ hadj else huW z ((hW'mem z).2 ⟨hz, hzl⟩)
  have hnotw : ∀ u ∈ R, u ∉ w := by
    intro u huR hmem
    obtain ⟨b', hb'B⟩ := hS.nonempty.2
    by_cases hua : u = a
    · exact (List.nodup_cons.mp (path_nodup hanti.1)).1 (hua ▸ hmem)
    by_cases hub : u = b
    · exact hbnotw (hub ▸ hmem)
    · exact hR.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hR.isPathFrom).2 ⟨huR, hua, hub⟩)
        (Or.inl (Or.inr hb'B)) (hwB u hmem b' hb'B)
  have hadjA : ∀ u ∈ R, VertexComplete G u {z : V | z ∈ w.dropLast} → G.Adj a u :=
    fun u huR huW => adj_left_end_of_complete_dropLast hG hanti hodd hwlong
      (fun he => haNotW' (he ▸ huW)) (hnotw u huR) (hmissLast u huR huW) huW
  by_cases hv : ∃ v ∈ R, VertexComplete G v {z : V | z ∈ w.dropLast}
  · obtain ⟨v, hvR, hvW⟩ := hv
    have hvlast : ¬ G.Adj v last := hmissLast v hvR hvW
    have hva : G.Adj a v := hadjA v hvR hvW
    have huniq : ∀ u ∈ R, VertexComplete G u {z : V | z ∈ w.dropLast} → u = v :=
      fun u huR huW => eq_of_adj_start_on_path hR.isPathFrom huR (hadjA u huR huW) hvR hva
    by_cases hvb : v = b
    · subst hvb
      have hRone : pathLength R = 1 := by
        have h1 : G.Adj (R[0]'hRpos) (R[R.length - 1]'(by omega)) := by rw [hR0, hRb]; exact hva
        have hcase := (path_adj_iff hR.isPathFrom.1 hRpos (by omega)).1 h1
        have hRlen : R.length = 2 := by omega
        simp only [pathLength, hRlen]
      have hbBefore : ∀ z ∈ w, z ≠ last → G.Adj v z := fun z hz hzl =>
        hvW z ((hW'mem z).2 ⟨hz, hzl⟩)
      exact (false_of_right_end_misses_only_last hG heven hK hx hb hopt
        htraj hRone hanti hodd hwlong hbeforeA hwB hbnotw hbBefore hvlast hlast).elim
    · refine trajectoryConclusion_of_no_complete_edge hG heven hK hR hanti hodd hwlong hbeforeA hwB
        hbnotw (fun hbW => hvb (huniq b hbP hbW).symm) ?_
      rintro ⟨u, huR, u', hu'R, huu', huW, hu'W⟩
      exact huu'.ne ((huniq u huR huW).trans (huniq u' hu'R hu'W).symm)
  · push Not at hv
    refine trajectoryConclusion_of_no_complete_edge hG heven hK hR hanti hodd hwlong hbeforeA hwB
      hbnotw (hv b hbP) ?_
    rintro ⟨u, huR, -, -, -, huW, -⟩
    exact hv u huR huW

end PaperLib.PerfectGraph
