/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.ThreeBreaker.BreakerContext
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathInsideConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.StepConnectedStrip.OddRungs
import Mathlib.Tactic.TypeStar

/-!
# Even paths through the strip

Any two nonadjacent vertices of `Y ∪ B` are joined by an even path with interior in `A ∪ C`.

## Main results

* `ThreeBreakerContext.exists_even_path`: the even path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Two distinct nonadjacent vertices of `Y ∪ B` that are both adjacent to `b₀` are joined by an
even path with interior in `A ∪ C`. -/
private theorem exists_even_path_of_both_adj_b₀ [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    {s t : V} (hs : s ∈ breakerCompleteSet G A C B x ∪ B)
    (ht : t ∈ breakerCompleteSet G A C B x ∪ B) (hst : ¬ G.Adj s t) (hsne : s ≠ t)
    (hsb : G.Adj s b₀) (htb : G.Adj t b₀) :
    ∃ p : List V, IsPathFrom G p s t ∧
      (∀ z ∈ interior p, z ∈ A ∪ C) ∧ Even (pathLength p) := by
  obtain ⟨hAB, -, hBC⟩ := c.strip_stepConnected.disjoint
  have houtAC : ∀ w ∈ breakerCompleteSet G A C B x ∪ B, w ∉ A ∪ C := by
    intro w hw hwAC
    rcases hw with hwY | hwB
    · exact hwY.1 (hwAC.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    · rcases hwAC with hwA | hwC
      · exact (Set.disjoint_left.mp hAB hwA) hwB
      · exact (Set.disjoint_left.mp hBC hwB) hwC
  have hneighAC : ∀ w ∈ breakerCompleteSet G A C B x ∪ B, ∃ z ∈ A ∪ C, G.Adj w z := by
    intro w hw
    rcases hw with hwY | hwB
    · obtain ⟨a, ha⟩ := c.A_nonempty
      exact ⟨a, Or.inl ha, hwY.2 a (Or.inl ha)⟩
    · exact bVertex_has_neighbour_in_AC c.staircase_maximal w hwB
  obtain ⟨p, hp, hpint⟩ := exists_path_interior_subset c.AC_connected
    (hneighAC s hs) (hneighAC t ht)
  have hplen2 : 2 ≤ pathLength p := by
    have hpos := path_length_pos hp.1
    have h0 := getElem_zero_of_head? hp.2.1 hpos
    have hl := getElem_last_of_getLast? hp.2.2 hpos
    have hcases : p.length = 1 ∨ p.length = 2 ∨ 3 ≤ p.length := by omega
    rcases hcases with h | h | h
    · exfalso
      apply hsne
      rw [← h0, ← hl]
      congr 1
      omega
    · exfalso
      apply hst
      rw [← h0, ← hl]
      exact (path_adj_iff hp.1 hpos (by omega)).mpr (by omega)
    · rw [pathLength]
      omega
  have heven : Even (pathLength p) := by
    by_cases h2 : pathLength p = 2
    · exact ⟨1, by omega⟩
    · have hlenEq := length_eq_pathLength_add_one hp.1
      have h4 : 4 ≤ p.length := by omega
      have hb₀p : b₀ ∉ p := by
        intro hbmem
        have hbneS : b₀ ≠ s := fun h => G.irrefl (h ▸ hsb.symm)
        have hbneT : b₀ ≠ t := fun h => G.irrefl (h ▸ htb.symm)
        have hbint : b₀ ∈ interior p :=
          (mem_interior_iff_of_pathFrom hp).mpr ⟨hbmem, hbneS, hbneT⟩
        exact c.rightStar_b₀.notMem ((hpint b₀ hbint).elim (fun h => Or.inl (Or.inl h)) Or.inr)
      have hbanti : ∀ z ∈ interior p, ¬ G.Adj b₀ z := fun z hz =>
        c.rightStar_b₀.anticomplete z (hpint z hz)
      obtain ⟨k, hk⟩ := even_of_path_closed_by_vertex c.berge hp h4 hb₀p hsb.symm htb.symm hbanti
      exact ⟨k - 1, by omega⟩
  exact ⟨p, hp, hpint, heven⟩

omit [DecidableEq V] [Fintype V] in
/-- A vertex of `Y` that misses `b₀` and some vertex of `B` is a left star. -/
private theorem isLeftStar_of_mem_Y_nonadj_b₀ [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    {s t : V} (hsY : s ∈ breakerCompleteSet G A C B x) (htB : t ∈ B)
    (hsb : ¬ G.Adj s b₀) (hst : ¬ G.Adj s t) : IsLeftStar G A C B s := by
  have := Fintype.ofFinite V
  classical
  have hsA : VertexComplete G s A := fun z hz => hsY.2 z (Or.inl hz)
  by_cases hsR : s ∈ R₀
  · by_cases hsa : s = a₀
    · exact hsa ▸ c.leftStar_a₀
    · by_cases hsb₀eq : s = b₀
      · obtain ⟨a, ha⟩ := c.A_nonempty
        exact False.elim (c.rightStar_b₀.anticomplete a (Or.inl ha) (hsb₀eq ▸ hsA a ha))
      · have hsint : s ∈ interior R₀ :=
          (mem_interior_iff_of_pathFrom c.R₀_isBanister.isPathFrom).mpr ⟨hsR, hsa, hsb₀eq⟩
        obtain ⟨a, ha⟩ := c.A_nonempty
        exact False.elim
          (c.R₀_isBanister.interior_anticomplete hsint (Or.inl (Or.inl ha)) (hsA a ha))
  · have hsK : s ∉ staircaseVertices A C B R₀ := fun h => h.elim hsR hsY.1
    obtain ⟨i, hi, -⟩ := existsUnique_staircase_vertex_case G c.berge c.noK4 c.noPrism c.no1br
      A C B a₀ b₀ R₀ c.staircase_maximal s hsK
    fin_cases i
    · simp only at hi
      exact hi.2.1.resolve_right (fun hn => hn hsA)
    · simp only at hi
      rcases hi.2 with hld | hrd | hcent
      · exact False.elim (hsb (hld.2 b₀ (Or.inr rfl)))
      · exact False.elim (hst (hrd.2 t (Or.inl htB)))
      · exact False.elim (hst (hcent.complete t (Or.inr htB)))
    · simp only at hi
      rcases hi with hls | hrs
      · exact hls.1
      · exact False.elim (hst (hrs.1.complete t htB))

omit [DecidableEq V] [Fintype V] in
/-- Two distinct nonadjacent vertices of `Y ∪ B`, the first nonadjacent to `b₀`, are joined by an
even path with interior in `A ∪ C`. -/
private theorem exists_even_path_of_nonadj_b₀ [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ : V} {R₀ x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    {s t : V} (hs : s ∈ breakerCompleteSet G A C B x ∪ B)
    (ht : t ∈ breakerCompleteSet G A C B x ∪ B) (hst : ¬ G.Adj s t) (hsne : s ≠ t)
    (hsb : ¬ G.Adj s b₀) :
    ∃ p : List V, IsPathFrom G p s t ∧
      (∀ z ∈ interior p, z ∈ A ∪ C) ∧ Even (pathLength p) := by
  have := Fintype.ofFinite V
  classical
  have hsY : s ∈ breakerCompleteSet G A C B x :=
    hs.resolve_right (fun hsB => hsb (c.rightStar_b₀.complete s hsB).symm)
  rcases ht with htY | htB
  · obtain ⟨a, ha⟩ := c.A_nonempty
    have hat : G.Adj a t := (htY.2 a (Or.inl ha)).symm
    have hsnot : s ∉ [a, t] := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      rintro (hsa | hst')
      · exact hsY.1 (hsa ▸ Or.inl (Or.inl ha))
      · exact hsne hst'
    have hp : IsPathFrom G [s, a, t] s t := by
      apply isPathFrom_cons_of_adj_head_only (S := [a, t]) ⟨isPathList_pair hat, rfl, rfl⟩ hsnot
      intro z hz
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨fun _ => rfl, fun _ => hsY.2 z (Or.inl ha)⟩
      · exact ⟨fun hadj => False.elim (hst hadj),
          fun hta => False.elim (htY.1 (Or.inl (Or.inl (hta.symm ▸ ha))))⟩
    refine ⟨[s, a, t], hp, ?_, ⟨1, rfl⟩⟩
    intro z hz
    have hza : z = a := List.mem_singleton.mp hz
    exact Or.inl (hza ▸ ha)
  · have hleft : IsLeftStar G A C B s := isLeftStar_of_mem_Y_nonadj_b₀ c hsY htB hsb hst
    obtain ⟨a, R, hR⟩ := rung_of_mem_B c.strip_stepConnected htB
    have hsnotR : s ∉ R := by
      intro hsR
      by_cases hsa : s = a
      · exact hsY.1 (Or.inl (Or.inl (hsa ▸ hR.left_mem)))
      by_cases hst' : s = t
      · exact hsne hst'
      have hsint : s ∈ interior R :=
        (mem_interior_iff_of_pathFrom hR.isPathFrom).mpr ⟨hsR, hsa, hst'⟩
      exact hsY.1 (Or.inr (hR.interior_mem s hsint))
    have hadj : ∀ z ∈ R, (G.Adj s z ↔ z = a) := by
      intro z hz
      constructor
      · intro hsz
        by_cases hza : z = a
        · exact hza
        by_cases hzt : z = t
        · exact False.elim (hst (hzt ▸ hsz))
        · have hzint : z ∈ interior R :=
            (mem_interior_iff_of_pathFrom hR.isPathFrom).mpr ⟨hz, hza, hzt⟩
          exact False.elim (hleft.anticomplete z (Or.inr (hR.interior_mem z hzint)) hsz)
      · intro hza
        exact hza ▸ hleft.complete a hR.left_mem
    have hp : IsPathFrom G (s :: R) s t :=
      isPathFrom_cons_of_adj_head_only hR.isPathFrom hsnotR hadj
    have hpint : ∀ z ∈ interior (s :: R), z ∈ A ∪ C := by
      intro z hz
      obtain ⟨hzmem, hzs, hzt⟩ := (mem_interior_iff_of_pathFrom hp).mp hz
      have hzR : z ∈ R := (List.mem_cons.mp hzmem).resolve_left hzs
      by_cases hza : z = a
      · exact Or.inl (hza ▸ hR.left_mem)
      · exact Or.inr (hR.interior_mem z
          ((mem_interior_iff_of_pathFrom hR.isPathFrom).mpr ⟨hzR, hza, hzt⟩))
    have hRodd := (odd_rungs_and_odd_banister G c.berge c.noPrism A C B
      c.strip_stepConnected a₀ b₀ R₀ c.R₀_isBanister).1 a R t hR
    obtain ⟨k, hk⟩ := hRodd
    have hRlen := length_eq_pathLength_add_one hR.isPathFrom.1
    have hplen : pathLength (s :: R) = R.length := pathLength_cons s R
    exact ⟨s :: R, hp, hpint, ⟨k + 1, by omega⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- Any two distinct nonadjacent vertices of `breakerCompleteSet ∪ B` are joined by an even path
with interior in `A ∪ C`. -/
theorem ThreeBreakerContext.exists_even_path [Finite V] {G : SimpleGraph V} {A C B : Set V} {a₀ b₀
    : V} {R₀ : List V}
    {x : List V} (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x)
    {u v : V} (hu : u ∈ breakerCompleteSet G A C B x ∪ B) (hv : v ∈ breakerCompleteSet G A C B
        x ∪ B)
    (huv : ¬ G.Adj u v) (hne : u ≠ v) :
    ∃ p : List V, IsPathFrom G p u v ∧ (∀ z ∈ interior p, z ∈ A ∪ C) ∧
      Even (pathLength p) := by
  have := Fintype.ofFinite V
  classical
  by_cases hub : G.Adj u b₀
  · by_cases hvb : G.Adj v b₀
    · exact exists_even_path_of_both_adj_b₀ c hu hv huv hne hub hvb
    · obtain ⟨p, hp, hpint, heven⟩ :=
        exists_even_path_of_nonadj_b₀ c hv hu (fun h => huv h.symm) hne.symm hvb
      refine ⟨p.reverse, isPathFrom_reverse hp,
        fun z hz => hpint z (mem_interior_reverse.mp hz), ?_⟩
      simpa only [pathLength_reverse] using heven
  · exact exists_even_path_of_nonadj_b₀ c hu hv huv hne hub

end PaperLib.PerfectGraph
