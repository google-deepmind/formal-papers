/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.OddIndex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Complement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.EvenPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.LastTerm.ShortOddAntipath
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.SetFacts
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Return paths are odd

Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. This file shows that every return path from `x_t` to the first
`X_{t−1}`-complete vertex is odd of length at least three. It also shows that `x_{t+1}` is not
`X_{t−1}`-complete once `p₁, …, p_{i−1}` are not.

## Main results

* `oddReturnPaths_of_isAttachingPath`: return paths are odd
* `not_vertexComplete_last_term_of_extended`: `x_{t+1}` is not complete

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section
namespace PaperLib.PerfectGraph
open PaperLib.SimpleGraph (IsBerge)
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Reversing an antipath `Q` from `x t` to `qm` with interior in `X_{t - 1}` and appending an
`X_{t - 1}`-complete vertex `pm ∈ A_t` nonadjacent to `x t` and adjacent to `qm` gives an antipath
from `qm` to `pm`. -/
private theorem isAntipathFrom_rev_append_last [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (ht : 2 ≤ t) (hws : IsWheelSystem G z A₀ x (t + 1)) {pm qm : V}
    {Q : List V} (hpmAt : pm ∈ wheelSystemA G z A₀ x t)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1)))
    (hxtpm : ¬ G.Adj (x t) pm) (hpmqm : G.Adj pm qm)
    (hqmnc : ¬ VertexComplete G qm (wheelSystemX x (t - 1)))
    (hQ : IsAntipathFrom G Q (x t) qm)
    (hQint : ∀ u ∈ interior Q, u ∈ wheelSystemX x (t - 1)) :
    IsPathFrom Gᶜ (Q.reverse ++ [pm]) qm pm ∧
      (∀ w ∈ Q, w = x t ∨ w = qm ∨ w ∈ wheelSystemX x (t - 1)) ∧
      (∀ w ∈ Q.reverse ++ [pm], w = pm ∨ w = x t ∨ w = qm ∨ w ∈ wheelSystemX x (t - 1)) := by
  have := Fintype.ofFinite V
  classical
  have hpmqmne : pm ≠ qm := fun he => hqmnc (he ▸ hpmc)
  have hpmxt : pm ≠ x t :=
    fun he => x_notMem_wheelSystemA hws (j := t) (by omega) (he ▸ hpmAt)
  have hQmem : ∀ w ∈ Q, w = x t ∨ w = qm ∨ w ∈ wheelSystemX x (t - 1) := by
    intro w hw
    rcases eq_or_ne w (x t) with he | hwa
    · exact Or.inl he
    rcases eq_or_ne w qm with he | hwb
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (hQint w ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hw, hwa, hwb⟩)))
  have hpmQ : pm ∉ Q := by
    intro hmem
    rcases hQmem _ hmem with he | he | he
    · exact hpmxt he
    · exact hpmqmne he
    · obtain ⟨j, hj, hje⟩ := he
      exact x_notMem_wheelSystemA hws (j := j) (by omega) (hje ▸ hpmAt)
  have hAP : IsPathFrom Gᶜ (Q.reverse ++ [pm]) qm pm := by
    refine isPathFrom_concat (isAntipathFrom_reverse hQ)
      ⟨hpmxt, fun hc => hxtpm hc.symm⟩ (by simpa only [List.mem_reverse] using hpmQ) ?_
    intro w hw hwne
    rcases hQmem w (List.mem_reverse.mp hw) with he | he | he
    · exact absurd he hwne
    · exact fun hc => hc.2 (he ▸ hpmqm)
    · obtain ⟨j, hj, hje⟩ := he
      exact fun hc => hc.2 (hje ▸ hpmc (x j) ⟨j, hj, rfl⟩)
  refine ⟨hAP, hQmem, fun w hw => ?_⟩
  rcases List.mem_append.mp hw with hw | hw
  · rcases hQmem w (List.mem_reverse.mp hw) with he | he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))
  · exact Or.inl (List.mem_singleton.mp hw)

omit [DecidableEq V] [Fintype V] in
/-- The set `{z, x (t + 1)} ∪ {v | v ∈ p.take n}` is connected and anticomplete to `A_{t - 1}` when
`n + 2 = p.length`. -/
private theorem connectedSet_and_sep_prefix_with_z [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) {n : ℕ} (hn : p.length = n + 2) :
    let Yc : Set V := {z, x (t + 1)} ∪ {v : V | v ∈ p.take n}
    ConnectedSet G Yc ∧
      ∀ a ∈ wheelSystemA G z A₀ x (t - 1), ∀ w ∈ Yc, a ≠ w ∧ ¬ G.Adj a w := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, hxt1A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, _, hpAboth, hpatt⟩ := hp
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hpA1 : ∀ v ∈ p, v ∉ wheelSystemA G z A₀ x (t - 1) := fun v hv => (hpAboth v hv).2
  set Yc : Set V := {z, x (t + 1)} ∪ {v : V | v ∈ p.take n} with hYcdef
  have hzAt : z ∉ wheelSystemA G z A₀ x t := z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
  have hzA1 : z ∉ wheelSystemA G z A₀ x (t - 1) :=
    z_notMem_wheelSystemA_of_le hws (i := t - 1) (by omega)
  have hxt1A1 : x (t + 1) ∉ wheelSystemA G z A₀ x (t - 1) :=
    x_notMem_wheelSystemA hws (j := t + 1) le_rfl
  have hmid : IsPathList G (x (t + 1) :: p.take n) := by
    have hh := isPathList_take hpcons (k := n + 1) (Nat.succ_pos n)
    rwa [List.take_succ_cons] at hh
  have hmidF : IsPathFrom G (x (t + 1) :: p.take n) (x (t + 1))
      ((x (t + 1) :: p.take n).getLast (List.cons_ne_nil _ _)) :=
    ⟨hmid, rfl, List.getLast?_eq_some_getLast _⟩
  have hzmid : z ∉ x (t + 1) :: p.take n := by
    intro hz
    rcases List.mem_cons.mp hz with he | he
    · exact (hws.notMem_and_ne (t + 1) le_rfl).2 he.symm
    · exact hzAt (hpA z (List.mem_of_mem_take he))
  have hPz : IsPathList G (z :: x (t + 1) :: p.take n) :=
    (isPathFrom_cons hmidF (hws.adj (t + 1) le_rfl) hzmid fun w hw hwne => by
      rcases List.mem_cons.mp hw with he | he
      · exact absurd he hwne
      · exact wheelSystemA_no_nbr (hpA w (List.mem_of_mem_take he))).1
  have hYcmem : Yc = {v : V | v ∈ z :: x (t + 1) :: p.take n} := by
    ext w
    simp only [hYcdef, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, List.mem_cons]
    tauto
  refine ⟨by rw [hYcmem]; exact connectedSet_setOf_mem_of_isPathList hPz, fun a ha w hw => ?_⟩
  have haAt : a ∈ wheelSystemA G z A₀ x t := wheelSystemA_mono (by omega) ha
  simp only [hYcdef, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hw
  rcases hw with (rfl | rfl) | hw
  · exact ⟨fun he => hzA1 (he ▸ ha), fun hadj => wheelSystemA_no_nbr haAt hadj.symm⟩
  · exact ⟨fun he => hxt1A1 (he ▸ ha), fun hadj => hxt1A a ha hadj.symm⟩
  · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
    simp only [List.length_take] at hj
    have hjp : j < p.length := by omega
    have hjw' : (p[j]'hjp) = w := by rw [← hjw, List.getElem_take]
    refine ⟨fun he => hpA1 w (hjw' ▸ List.getElem_mem hjp) (he ▸ ha), fun hadj => ?_⟩
    exact (hpatt j hjp).not.mpr (by omega) ⟨a, ha, by rw [hjw']; exact hadj.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- On `Q.reverse ++ [pm]`, the unique vertex anticomplete to `Yc = {z, x (t + 1)} ∪ p.take n` is
`pm`. -/
private theorem vertexComplete_compl_Yc_iff_eq_pm [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t n l : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p Q : List V} (hp : IsAttachingPath G z A₀ x t p) (hn : p.length = n + 2)
    {pm qm : V} (hMlt : p.length - 1 < p.length) (hpmeq : pm = p[p.length - 1]'hMlt)
    (hl : l < p.length) (hlM : l = p.length - 2) (hlq : p[l]'hl = qm)
    (hAPmem : ∀ w ∈ Q.reverse ++ [pm], w = pm ∨ w = x t ∨ w = qm ∨ w ∈ wheelSystemX x (t - 1)) :
    ∀ u ∈ Q.reverse ++ [pm],
      VertexComplete Gᶜ u ({z, x (t + 1)} ∪ {v : V | v ∈ p.take n}) ↔ u = pm := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, _, hpAboth, _⟩ := hp
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hxt1p : ∀ (j : ℕ) (hj : j < p.length), G.Adj (x (t + 1)) (p[j]'hj) ↔ j = 0 := fun j hj => by
    have hh := path_adj_iff hpcons (i := 0) (j := j + 1) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hh; rw [hh]; omega
  have hpmAt : pm ∈ wheelSystemA G z A₀ x t := hpmeq ▸ (hpAboth _ (List.getElem_mem hMlt)).1
  have hzAt : z ∉ wheelSystemA G z A₀ x t := z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
  set Yc : Set V := {z, x (t + 1)} ∪ {v : V | v ∈ p.take n}
  intro u hu
  constructor
  · intro hc
    rcases hAPmem u hu with he | he | he | ⟨j, hj, hje⟩
    · exact he
    · exact ((he ▸ hc z (Or.inl (Set.mem_insert _ _))).2 (hws.adj t (by omega)).symm).elim
    · exfalso
      rcases Nat.eq_zero_or_pos n with hn0 | hn0
      · refine (he ▸ hc (x (t + 1)) (Or.inl (Set.mem_insert_of_mem _ rfl))).2 ?_
        rw [← hlq]; exact ((hxt1p l hl).mpr (by omega)).symm
      · have hprev : (p[l - 1]'(by omega)) ∈ p.take n := by
          have hlt : l - 1 < (p.take n).length := by simp only [List.length_take]; omega
          have hh := List.getElem_mem hlt; rwa [List.getElem_take] at hh
        refine (he ▸ hc (p[l - 1]'(by omega)) (Or.inr hprev)).2 ?_
        rw [← hlq]; exact (hppath.2.2 l (l - 1) hl (by omega)).mpr (by omega)
    · exact ((hje ▸ hc z (Or.inl (Set.mem_insert _ _))).2 (hws.adj j (by omega)).symm).elim
  · rintro rfl w hw
    simp only [Yc, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at hw
    rcases hw with (rfl | rfl) | hw
    · exact ⟨fun he => hzAt (he ▸ hpmAt), fun hadj => wheelSystemA_no_nbr hpmAt hadj.symm⟩
    · refine ⟨fun he => x_notMem_wheelSystemA hws (j := t + 1) le_rfl (he ▸ hpmAt), fun hadj => ?_⟩
      rw [hpmeq] at hadj; have := (hxt1p (p.length - 1) hMlt).mp hadj.symm; omega
    · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem hw
      simp only [List.length_take] at hj
      have hjp : j < p.length := by omega
      have hjw' : (p[j]'hjp) = w := by rw [← hjw, List.getElem_take]
      refine ⟨fun he => ?_, fun hadj => ?_⟩
      · rw [hpmeq, ← hjw'] at he; have := (path_nodup hppath).getElem_inj_iff.mp he; omega
      · rw [hpmeq, ← hjw'] at hadj; have := (hppath.2.2 (p.length - 1) j hMlt hjp).mp hadj; omega

omit [DecidableEq V] [Fintype V] in
/-- An odd antipath from `x t` to a neighbour `qm ∈ p` of `pm` contradicts `InF5 Gᶜ` via the
complete pair `(A_{t - 1}, {z, x (t + 1)} ∪ p.take (p.length - 2))`. -/
private theorem false_of_odd_antipath_to_path_neighbour [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) {pm qm : V} {Q : List V}
    (hpmlast : p.getLast? = some pm)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1)))
    (hxtpm : ¬ G.Adj (x t) pm) (hpmqm : G.Adj pm qm) (hqmp : qm ∈ p)
    (hqmnc : ¬ VertexComplete G qm (wheelSystemX x (t - 1)))
    (hQ : IsAntipathFrom G Q (x t) qm) (hQodd : Odd (pathLength Q))
    (hQ3 : 3 ≤ pathLength Q)
    (hQint : ∀ u ∈ interior Q, u ∈ wheelSystemX x (t - 1)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, hframe, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, hpne_nil, hpAboth, hpatt⟩ := hp
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hpne_nil
  have hMlt : p.length - 1 < p.length := by omega
  have hpmeq : pm = p[p.length - 1]'hMlt := by
    have hh := hpmlast
    rw [List.getLast?_eq_some_getLast hpne_nil, List.getLast_eq_getElem] at hh
    exact (Option.some.inj hh).symm
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hxA : ∀ j ≤ t, ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (x j) a := fun j hj =>
    exists_nbr_wheelSystemA hframe hws (i := j) (k := t - 1) (by omega) (by omega) (by omega)
  obtain ⟨l, hl, hlq⟩ := List.getElem_of_mem hqmp
  have hdisj0 := (hppath.2.2 l (p.length - 1) hl hMlt).mp (by rw [hlq, ← hpmeq]; exact hpmqm.symm)
  have hlM : l = p.length - 2 := by omega
  obtain ⟨n, hn⟩ : ∃ n, p.length = n + 2 := ⟨p.length - 2, by omega⟩
  set Yc : Set V := {z, x (t + 1)} ∪ {v : V | v ∈ p.take n}
  obtain ⟨hYccon, hsep⟩ := connectedSet_and_sep_prefix_with_z h hp hn
  have hpmAt : pm ∈ wheelSystemA G z A₀ x t := hpmeq ▸ (hpAboth _ (List.getElem_mem hMlt)).1
  obtain ⟨hAP, _, hAPmem⟩ :=
    isAntipathFrom_rev_append_last ht hws hpmAt hpmc hxtpm hpmqm hqmnc hQ hQint
  have hAPlen : pathLength (Q.reverse ++ [pm]) = pathLength Q + 1 := by
    have hQ0 : 0 < Q.length := path_length_pos hQ.1
    simp only [pathLength, List.length_append, List.length_reverse, List.length_singleton]; omega
  have hqmno : ¬ ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj qm a := by
    rw [← hlq]; exact (hpatt l hl).not.mpr (by omega)
  have hXuniq : ∀ u ∈ Q.reverse ++ [pm],
      (VertexComplete Gᶜ u (wheelSystemA G z A₀ x (t - 1)) ↔ u = qm) := by
    intro u hu
    refine ⟨fun hc => ?_, ?_⟩
    · rcases hAPmem u hu with he | he | he | ⟨j, hj, hje⟩
      · obtain ⟨a, ha, hadj⟩ : ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj pm a := by
          rw [hpmeq]; exact (hpatt (p.length - 1) hMlt).mpr (by omega)
        exact ((he ▸ hc a ha).2 hadj).elim
      · obtain ⟨a, ha, hadj⟩ := hxA t (by omega); exact ((he ▸ hc a ha).2 hadj).elim
      · exact he
      · obtain ⟨a, ha, hadj⟩ := hxA j (by omega); exact ((hje ▸ hc a ha).2 hadj).elim
    · rintro rfl a ha
      exact ⟨fun h' => (hpAboth u hqmp).2 (h' ▸ ha), fun hadj => hqmno ⟨a, ha, hadj⟩⟩
  have hYuniq := vertexComplete_compl_Yc_iff_eq_pm h hp hn hMlt hpmeq hl hlM hlq hAPmem
  have h137 := length_two_and_antipaths_of_even_path Gᶜ (inF5_compl.mpr hGF.inF6.inF5)
    (wheelSystemA G z A₀ x (t - 1)) Yc
    (Set.disjoint_left.mpr fun a ha hw => (hsep a ha a hw).1 rfl)
    (by rw [AnticonnectedSet, compl_compl]; exact connectedSet_wheelSystemA hframe.nonempty)
    (by rw [AnticonnectedSet, compl_compl]; exact hYccon) hsep
    (Q.reverse ++ [pm]) qm pm hAP.1
    (by obtain ⟨dd, hdd⟩ := hQodd; exact ⟨dd + 1, by omega⟩) (by omega)
    hAP.2.1 hAP.2.2 hXuniq hYuniq
  omega

omit [DecidableEq V] [Fintype V] in
/-- The vertex `x t` is not adjacent to the penultimate vertex of `p`, and when `p.length = 1` it is
not adjacent to `x (t + 1)`. -/
private theorem not_adj_xt_penultimate_and_last_term [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) (hc2 : HasCommonNonneighbour G x t p) {pm : V}
    (hpmlast : p.getLast? = some pm)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1))) (hxtpm : ¬ G.Adj (x t) pm) :
    (∀ (j : ℕ) (hj : j < p.length), j + 2 = p.length → ¬ G.Adj (x t) (p[j]'hj)) ∧
      (p.length = 1 → ¬ G.Adj (x t) (x (t + 1))) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, hpne_nil, hpAboth, _⟩ := hp
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hpne_nil
  have hMlt : p.length - 1 < p.length := by omega
  have hpmeq : pm = p[p.length - 1]'hMlt := by
    have hh := hpmlast
    rw [List.getLast?_eq_some_getLast hpne_nil, List.getLast_eq_getElem] at hh
    exact (Option.some.inj hh).symm
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hpmA : pm ∈ wheelSystemA G z A₀ x t := hpmeq ▸ hpA _ (List.getElem_mem hMlt)
  have hzAt : z ∉ wheelSystemA G z A₀ x t := z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
  constructor
  · intro j hj hjlen hcon
    have hjmem : (p[j]'hj) ∈ p := List.getElem_mem hj
    have hjA : (p[j]'hj) ∈ wheelSystemA G z A₀ x t := hpA _ hjmem
    have hbc : G.Adj (p[j]'hj) pm := by
      rw [hpmeq]; exact (hppath.2.2 j (p.length - 1) hj hMlt).mpr (by omega)
    have hbX : ¬ VertexComplete G (p[j]'hj) (wheelSystemX x (t - 1)) := fun hcomp =>
      wheelSystemA_no_complete hjA fun _ ⟨k, hk, he⟩ => by
        subst he; rcases Nat.lt_or_ge k t with hkt | hkt
        · exact hcomp (x k) ⟨k, by omega, rfl⟩
        · rw [show k = t by omega]; exact hcon.symm
    obtain ⟨Q', hQ', hQ'odd, hQ'3, hQ'int⟩ :=
      exists_odd_antipath_of_four_vertex_path (G := G) hGF.inF6.inF5
        (anticonnected_wheelSystemX hws (t - 1) (by omega))
        (hws.adj t (by omega)) hcon hbc hxtpm (wheelSystemA_no_nbr hjA) (wheelSystemA_no_nbr hpmA)
        (fun he => hzAt (he ▸ hjA)) (fun he => hzAt (he ▸ hpmA))
        (fun he => x_notMem_wheelSystemA hws (j := t) (by omega) (he.symm ▸ hpmA))
        (fun _ ⟨k, hk, he⟩ => he ▸ hws.adj k (by omega)) hpmc
        (hws.not_vertexComplete t (by omega) (by omega)) hbX
        (fun ⟨k, hk, he⟩ => (hws.notMem_and_ne k (by omega)).2 he.symm)
        (fun ⟨k, hk, he⟩ => absurd (hws.inj k (by omega) t (by omega) he.symm) (by omega))
        (fun ⟨k, hk, he⟩ => x_notMem_wheelSystemA hws (j := k) (by omega) (he ▸ hjA))
        (fun ⟨k, hk, he⟩ => x_notMem_wheelSystemA hws (j := k) (by omega) (he ▸ hpmA))
    exact false_of_odd_antipath_to_path_neighbour h hp hpmlast hpmc hxtpm hbc.symm hjmem hbX hQ'
      hQ'odd hQ'3 hQ'int
  · intro hlen1 hadj
    obtain ⟨s, hst, hsx, p₁, hp₁, hsp₁⟩ := hc2
    have hhead : p.head? = some (p[0]'hpne) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpne]
    have hp₁eq : p₁ = pm := by
      rw [hhead] at hp₁
      have h0 : (p[0]'hpne) = pm := by rw [hpmeq]; exact getElem_congr_idx p hpne hMlt (by omega)
      rw [← h0]; exact (Option.some.inj hp₁).symm
    rw [hp₁eq] at hsp₁
    have hs : s = t := by
      by_contra hsne; exact hsp₁ (hpmc (x s) ⟨s, by omega, rfl⟩).symm
    rw [hs] at hsx; exact hsx hadj

omit [DecidableEq V] [Fintype V] in
/-- For a neighbour `qm ∈ A_{t - 1}` of `pm` and `x t`, there is a hole `[qm] ++ R` of length at
least `5` through `x t`, `qm`, and `pm`. -/
private theorem exists_hole_through_qm [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) (hc2 : HasCommonNonneighbour G x t p) {pm qm : V}
    (hpmlast : p.getLast? = some pm)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1)))
    (hxtpm : ¬ G.Adj (x t) pm) (hpmqm : G.Adj pm qm)
    (hqmA : qm ∈ wheelSystemA G z A₀ x (t - 1)) (hxtqm : G.Adj (x t) qm) :
    ∃ R : List V, IsHoleList G ([qm] ++ R) ∧ 4 < holeLength ([qm] ++ R) ∧
      x t ∈ R ∧ pm ∈ R := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, hxt1A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, hpne_nil, hpAboth, hpatt⟩ := hp
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hpne_nil
  have hMlt : p.length - 1 < p.length := by omega
  have hpmeq : pm = p[p.length - 1]'hMlt := by
    have hh := hpmlast
    rw [List.getLast?_eq_some_getLast hpne_nil, List.getLast_eq_getElem] at hh
    exact (Option.some.inj hh).symm
  have hppath : IsPathList G p := by
    have hh := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using hh
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hxt1p : ∀ (j : ℕ) (hj : j < p.length), G.Adj (x (t + 1)) (p[j]'hj) ↔ j = 0 := fun j hj => by
    have hh := path_adj_iff hpcons (i := 0) (j := j + 1) (by simp only [List.length_cons]; omega)
      (by simp only [List.length_cons]; omega)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hh; rw [hh]; omega
  have hpmA : pm ∈ wheelSystemA G z A₀ x t := hpmeq ▸ hpA _ (List.getElem_mem hMlt)
  have hqmAt : qm ∈ wheelSystemA G z A₀ x t := wheelSystemA_mono (by omega) hqmA
  have hzAt : z ∉ wheelSystemA G z A₀ x t := z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
  obtain ⟨hprev, hnotxt1⟩ := not_adj_xt_penultimate_and_last_term h hp hc2 hpmlast hpmc hxtpm
  have hS3 : ConnectedSet G ((({v : V | v ∈ p} ∪ {x (t + 1)}) ∪ {z}) ∪ {x t}) :=
    connectedSet_union_singleton
      (connectedSet_union_singleton
        (connectedSet_union_singleton (connectedSet_setOf_mem_of_isPathList hppath)
          ⟨p[0]'hpne, List.getElem_mem hpne, (hxt1p 0 hpne).mpr rfl⟩)
        ⟨x (t + 1), Or.inr rfl, hws.adj (t + 1) le_rfl⟩)
      ⟨z, Or.inr rfl, (hws.adj t (by omega)).symm⟩
  obtain ⟨R, hR, hRS⟩ := exists_isPathFrom_of_connected hS3
    (Or.inr rfl) (Or.inl (Or.inl (Or.inl (hpmeq ▸ List.getElem_mem hMlt))))
  have hRmem : ∀ w ∈ R, w = x t ∨ w = z ∨ w = x (t + 1) ∨ w ∈ p := fun w hw => by
    have := hRS w hw; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq] at this
    tauto
  have hRpos : 0 < R.length := path_length_pos hR.1
  have hRlt : R.length - 1 < R.length := by omega
  have hR0 : R[0]'hRpos = x t := getElem_zero_of_head? hR.2.1 hRpos
  have hRlast : R[R.length - 1]'hRlt = pm := getElem_last_of_getLast? hR.2.2 hRpos
  have hqmadj : ∀ w ∈ R, (G.Adj qm w ↔ w = x t ∨ w = pm) := fun w hw =>
    ⟨fun hadj => by
      rcases hRmem w hw with he | he | he | he
      · exact Or.inl he
      · exact absurd (he ▸ hadj) (fun hc => wheelSystemA_no_nbr hqmAt hc.symm)
      · exact absurd (he ▸ hadj) (fun hc => hxt1A qm hqmA hc.symm)
      · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem he
        have hjA : j + 1 = p.length := (hpatt j hj).mp ⟨qm, hqmA, by rw [hjw]; exact hadj.symm⟩
        exact Or.inr (by rw [← hjw, hpmeq, getElem_congr_idx p hj hMlt (by omega)]),
      fun hc => hc.elim (fun h => h ▸ hxtqm.symm) (fun h => h ▸ hpmqm.symm)⟩
  have hqmR : qm ∉ R := fun hmem => by
    rcases hRmem qm hmem with he | he | he | he
    · exact x_notMem_wheelSystemA hws (j := t) (by omega) (he ▸ hqmAt)
    · exact hzAt (he ▸ hqmAt)
    · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl (he ▸ hqmAt)
    · exact (hpAboth qm he).2 hqmA
  have hRlen4 : 4 ≤ R.length := by
    by_contra hcon
    rcases (by omega : R.length = 1 ∨ R.length = 2 ∨ R.length = 3) with hn | hn | hn
    · exact x_notMem_wheelSystemA hws (j := t) (by omega)
        (by rw [← hR0, getElem_congr_idx R hRpos hRlt (by omega), hRlast]; exact hpmA)
    · refine hxtpm ?_
      have hadj := path_adj_succ hR.1 (i := 0) (by omega); rw [hR0] at hadj
      rwa [← hRlast, getElem_congr_idx R hRlt (show 0 + 1 < R.length by omega) (by omega)]
    · have h1lt : 1 < R.length := by omega
      have hadj1 : G.Adj (x t) (R[1]'h1lt) := by
        have hadj := path_adj_succ hR.1 (i := 0) (by omega)
        rwa [hR0, getElem_congr_idx R (show 0 + 1 < R.length by omega) h1lt rfl] at hadj
      have hadj2 : G.Adj (R[1]'h1lt) pm := by
        have hadj := path_adj_succ hR.1 (i := 1) (by omega)
        rwa [getElem_congr_idx R (show 1 + 1 < R.length by omega) hRlt (by omega), hRlast] at hadj
      rcases hRmem _ (List.getElem_mem h1lt) with he | he | he | he
      · have := (path_nodup hR.1).getElem_inj_iff.mp (by rw [hR0, he] : R[0]'hRpos = R[1]'h1lt)
        omega
      · exact wheelSystemA_no_nbr hpmA (he ▸ hadj2)
      · rw [he] at hadj1 hadj2
        have hidx := (hxt1p (p.length - 1) hMlt).mp (by rw [← hpmeq]; exact hadj2)
        exact hnotxt1 (by omega) hadj1
      · obtain ⟨j, hj, hjw⟩ := List.getElem_of_mem he
        rw [← hjw] at hadj1 hadj2
        have hje : j + 2 = p.length := by
          have := (hppath.2.2 j (p.length - 1) hj hMlt).mp (by rw [← hpmeq]; exact hadj2); omega
        exact hprev j hj hje hadj1
  have hhole : IsHoleList G ([qm] ++ R) :=
    glue_hole ⟨isPathList_singleton G qm, rfl, rfl⟩ hR (fun w hw => List.mem_singleton.mp hw ▸ hqmR)
      (fun w hw y hy => by rw [List.mem_singleton.mp hw, hqmadj y hy]; tauto)
      (by simp only [List.length_singleton]; omega)
  refine ⟨R, hhole, by simp only [holeLength, List.length_append, List.length_singleton]; omega,
    by rw [← hR0]; exact List.getElem_mem hRpos, by rw [← hRlast]; exact List.getElem_mem hRlt⟩

omit [DecidableEq V] [Fintype V] in
/-- A hole through `x t`, `qm ∈ A_{t - 1}`, and `pm` meets the antihole `[z] ++ (Q.reverse ++ [pm])`
in three vertices, contradicting `InF6 G`. -/
private theorem false_of_odd_antipath_to_A_neighbour [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) (hc2 : HasCommonNonneighbour G x t p) {pm qm : V}
    {Q : List V} (hpmlast : p.getLast? = some pm)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1)))
    (hxtpm : ¬ G.Adj (x t) pm) (hpmqm : G.Adj pm qm)
    (hqmA : qm ∈ wheelSystemA G z A₀ x (t - 1)) (hxtqm : G.Adj (x t) qm)
    (hqmnc : ¬ VertexComplete G qm (wheelSystemX x (t - 1)))
    (hQ : IsAntipathFrom G Q (x t) qm) (hQ3 : 3 ≤ pathLength Q)
    (hQint : ∀ u ∈ interior Q, u ∈ wheelSystemX x (t - 1)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, _, _, _⟩ := h
  have ⟨hInF6, _⟩ := hGF
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨_, hpne_nil, hpAboth, _⟩ := hp
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hpne_nil
  have hMlt : p.length - 1 < p.length := by omega
  have hpmeq : pm = p[p.length - 1]'hMlt := by
    have hh := hpmlast
    rw [List.getLast?_eq_some_getLast hpne_nil, List.getLast_eq_getElem] at hh
    exact (Option.some.inj hh).symm
  have hpmA : pm ∈ wheelSystemA G z A₀ x t := hpmeq ▸ (hpAboth _ (List.getElem_mem hMlt)).1
  have hqmAt : qm ∈ wheelSystemA G z A₀ x t := wheelSystemA_mono (by omega) hqmA
  have hpmxt : pm ≠ x t := fun he => x_notMem_wheelSystemA hws (j := t) (by omega) (he ▸ hpmA)
  have hqmxt : qm ≠ x t := fun he => x_notMem_wheelSystemA hws (j := t) (by omega) (he ▸ hqmAt)
  have hpmqmne : pm ≠ qm := fun he => hqmnc (he ▸ hpmc)
  have hzAt : z ∉ wheelSystemA G z A₀ x t := z_notMem_wheelSystemA_of_le hws (i := t) (by omega)
  have hzpm : ¬ G.Adj z pm := wheelSystemA_no_nbr hpmA
  have hzqm : ¬ G.Adj z qm := wheelSystemA_no_nbr hqmAt
  obtain ⟨R, hhole, hholeLen, hxtR, hpmR⟩ :=
    exists_hole_through_qm h hp hc2 hpmlast hpmc hxtpm hpmqm hqmA hxtqm
  obtain ⟨hAP, hQmem, _⟩ :=
    isAntipathFrom_rev_append_last ht hws hpmA hpmc hxtpm hpmqm hqmnc hQ hQint
  have hzsing : IsPathFrom Gᶜ [z] z z := ⟨isPathList_singleton Gᶜ z, rfl, rfl⟩
  have hzR : z ∉ Q.reverse ++ [pm] := by
    intro hmem
    rcases List.mem_append.mp hmem with hw | hw
    · rcases hQmem z (List.mem_reverse.mp hw) with he | he | ⟨j, hj, hje⟩
      · exact (hws.notMem_and_ne t (by omega)).2 he.symm
      · exact hzAt (he ▸ hqmAt)
      · exact (hws.notMem_and_ne j (by omega)).2 hje.symm
    · exact hzAt (List.mem_singleton.mp hw ▸ hpmA)
  have hanti : IsHoleList Gᶜ ([z] ++ (Q.reverse ++ [pm])) := by
    refine glue_hole hzsing hAP (fun w hw => List.mem_singleton.mp hw ▸ hzR) ?_ ?_
    · intro w hw y hy
      rw [List.mem_singleton.mp hw]
      constructor
      · intro hadj
        rcases List.mem_append.mp hy with hw | hw
        · rcases hQmem y (List.mem_reverse.mp hw) with he | he | ⟨j, hj, hje⟩
          · exact absurd (he ▸ hadj.2) (fun hc => hc (hws.adj t (by omega)))
          · exact Or.inl ⟨rfl, he⟩
          · exact absurd hadj.2 (fun hc => hc (hje ▸ hws.adj j (by omega)))
        · exact Or.inr ⟨rfl, List.mem_singleton.mp hw⟩
      · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
        · exact ⟨fun he => hzAt (he ▸ hqmAt), hzqm⟩
        · exact ⟨fun he => hzAt (he ▸ hpmA), hzpm⟩
    · have := pathLength.eq_1 Q
      simp only [List.length_singleton, List.length_append, List.length_reverse]; omega
  have h157 := ncard_hole_inter_antihole_le_two G hInF6
    ([qm] ++ R) ([z] ++ (Q.reverse ++ [pm])) hhole hholeLen hanti
    (by
      have := pathLength.eq_1 Q
      simp only [holeLength, List.length_append, List.length_singleton, List.length_reverse]; omega)
  have hxtQ : x t ∈ Q := mem_of_head?_eq_some hQ.2.1
  have hqmQ : qm ∈ Q := mem_of_getLast?_eq_some hQ.2.2
  have hsub3 : ({x t, qm, pm} : Set V) ⊆
      ({w : V | w ∈ [qm] ++ R} ∩ {w : V | w ∈ [z] ++ (Q.reverse ++ [pm])}) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    refine ⟨?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
      List.mem_reverse] <;> rcases hw with rfl | rfl | rfl
    · exact Or.inr hxtR
    · exact Or.inl rfl
    · exact Or.inr hpmR
    · exact Or.inr (Or.inl hxtQ)
    · exact Or.inr (Or.inl hqmQ)
    · exact Or.inr (Or.inr rfl)
  have hcard3 : ({x t, qm, pm} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨x t, qm, pm, hqmxt.symm, hpmxt.symm, hpmqmne.symm, rfl⟩
  have := Set.ncard_le_ncard hsub3 (Set.toFinite _)
  omega

omit [DecidableEq V] [Fintype V] in
/-- If `pm ∈ A_t` is `X_{t - 1}`-complete and nonadjacent to `a = x t`, and `Q` is an odd antipath
from `a` to `b` with interior in `X_{t - 1}`, then `pm` is adjacent to `b`. -/
private theorem adj_last_of_odd_antipath [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (ht : 2 ≤ t) (hws : IsWheelSystem G z A₀ x (t + 1))
    {pm a b : V} {Q : List V} (hax : a = x t) (hpmA : pm ∈ wheelSystemA G z A₀ x t)
    (hpmc : VertexComplete G pm (wheelSystemX x (t - 1))) (hxtpm : ¬ G.Adj a pm)
    (hqmnc : ¬ VertexComplete G b (wheelSystemX x (t - 1)))
    (hQ : IsAntipathFrom G Q a b) (hQodd : Odd (pathLength Q)) (hQ3 : 3 ≤ pathLength Q)
    (hQint : ∀ u ∈ interior Q, u ∈ wheelSystemX x (t - 1)) : G.Adj pm b := by
  have := Fintype.ofFinite V
  classical
  by_contra hnadj
  have hpmne_a : pm ≠ a := fun he =>
    x_notMem_wheelSystemA hws (j := t) (by omega) (hax ▸ he ▸ hpmA)
  have hpmne_b : pm ≠ b := fun he => hqmnc (he ▸ hpmc)
  have hQmem : ∀ w ∈ Q, w = a ∨ w = b ∨ w ∈ wheelSystemX x (t - 1) := by
    intro w hw
    rcases eq_or_ne w a with he | hwa
    · exact Or.inl he
    rcases eq_or_ne w b with he | hwb
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (hQint w ((mem_interior_iff_of_pathFrom hQ).mpr ⟨hw, hwa, hwb⟩)))
  have hpmQ : pm ∉ Q := by
    intro hmem
    rcases hQmem _ hmem with he | he | ⟨j, hj, hje⟩
    · exact hpmne_a he
    · exact hpmne_b he
    · exact x_notMem_wheelSystemA hws (j := j) (by omega) (hje ▸ hpmA)
  have hsing : IsPathFrom Gᶜ [pm] pm pm := ⟨isPathList_singleton _ _, rfl, rfl⟩
  have hcross : ∀ w ∈ ([pm] : List V), ∀ v ∈ Q,
      (Gᶜ.Adj w v ↔ (w = pm ∧ v = a) ∨ (w = pm ∧ v = b)) := by
    intro w hw v hv
    rw [List.mem_singleton.mp hw]
    constructor
    · intro hadj
      rcases hQmem v hv with he | he | ⟨j, hj, hje⟩
      · exact Or.inl ⟨rfl, he⟩
      · exact Or.inr ⟨rfl, he⟩
      · exact (hadj.2 (hje ▸ hpmc (x j) ⟨j, hj, rfl⟩)).elim
    · rintro (⟨-, rfl⟩ | ⟨-, rfl⟩)
      · exact ⟨hpmne_a, fun hc => hxtpm hc.symm⟩
      · exact ⟨hpmne_b, hnadj⟩
  have hhole : IsHoleList Gᶜ ([pm] ++ Q) :=
    glue_hole hsing hQ (fun w hw => List.mem_singleton.mp hw ▸ hpmQ) hcross
      (by have := pathLength.eq_1 Q; simp only [List.length_singleton]; omega)
  obtain ⟨w2, hw2⟩ := hBerge.even_of_isHoleList_compl hhole
  simp only [holeLength, List.length_append, List.length_singleton] at hw2
  obtain ⟨dd, hdd⟩ := hQodd
  have hql := pathLength.eq_1 Q
  omega

omit [DecidableEq V] [Fintype V] in
/-- A length-two return path `[a, b, e]` from `x t` to `r` accompanied by an odd antipath `Q` from
`a` to `b` with interior in `X_{t - 1}` yields a contradiction whether `b` lies in `A_{t - 1}` or
in `p`. -/
private theorem false_of_short_return_antipath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) (hc2 : HasCommonNonneighbour G x t p)
    {r a b e : V} (hR : IsPathFrom G [a, b, e] (x t) r)
    (huniq : ∀ v ∈ ([a, b, e] : List V), VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = r)
    (hin : ∀ v ∈ ([a, b, e] : List V), v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p)
    {Q : List V} (hQ : IsAntipathFrom G Q a b) (hQodd : Odd (pathLength Q))
    (hQint : ∀ u ∈ interior Q, u ∈ wheelSystemX x (t - 1)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, hframe, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨_, hpne_nil, hpAboth, hpatt⟩ := hp
  have hpne : 0 < p.length := List.length_pos_of_ne_nil hpne_nil
  have hMlt : p.length - 1 < p.length := by omega
  have hax : a = x t := by
    have := getElem_zero_of_head? hR.2.1 (by simp only [List.length_cons, List.length_nil]; omega)
    simpa only [List.getElem_cons_zero] using this
  have hnd : ([a, b, e] : List V).Nodup := path_nodup hR.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hab, _⟩, hbe, _⟩ := hnd
  have hre : r = e := by
    have := getElem_last_of_getLast? hR.2.2
      (by simp only [List.length_cons, List.length_nil]; omega)
    simpa only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub,
      List.getElem_cons_succ, List.getElem_cons_zero] using this.symm
  have hbmem : b ∈ ([a, b, e] : List V) := List.mem_cons_of_mem _ List.mem_cons_self
  have hqmnc : ¬ VertexComplete G b (wheelSystemX x (t - 1)) := fun hc =>
    hbe (by rw [(huniq b hbmem).mp hc, hre])
  have hxtqm : G.Adj a b := by
    have := path_adj_succ hR.1 (i := 0) (by simp only [List.length_cons, List.length_nil]; omega)
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ] using this
  have hQ3 : 3 ≤ pathLength Q := by
    obtain ⟨dd, hdd⟩ := hQodd
    by_contra hcon
    have hQ2 : Q.length = 2 := by have := pathLength.eq_1 Q; omega
    have hd0 : Q[0]'(by omega) = a := getElem_zero_of_head? hQ.2.1 (by omega)
    have hd1 : Q[1]'(by omega) = b := by
      have hh := getElem_last_of_getLast? hQ.2.2 (by omega)
      rwa [← getElem_congr_idx Q (show 1 < Q.length by omega)
        (show Q.length - 1 < Q.length by omega) (by omega)] at hh
    have hadjc := path_adj_succ hQ.1 (i := 0) (by omega)
    rw [hd0, getElem_congr_idx Q (show 0 + 1 < Q.length by omega)
      (show 1 < Q.length by omega) rfl, hd1] at hadjc
    exact hadjc.2 hxtqm
  have hpmA : (p[p.length - 1]'hMlt) ∈ wheelSystemA G z A₀ x t :=
    (hpAboth _ (List.getElem_mem hMlt)).1
  have hpmc : VertexComplete G (p[p.length - 1]'hMlt) (wheelSystemX x (t - 1)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
      (wheelSystemA_no_nbr hpmA) (hpAboth _ (List.getElem_mem hMlt)).2
      ((hpatt (p.length - 1) hMlt).mpr (by omega))
  have hxtpm : ¬ G.Adj a (p[p.length - 1]'hMlt) := fun hadj =>
    wheelSystemA_no_complete hpmA fun _ ⟨j, hj, he⟩ => by
      subst he; rcases Nat.lt_or_ge j t with hjt | hjt
      · exact hpmc (x j) ⟨j, by omega, rfl⟩
      · rw [show j = t by omega, ← hax]; exact hadj.symm
  have hplast : p.getLast? = some (p[p.length - 1]'hMlt) := by
    rw [List.getLast?_eq_some_getLast hp.2.1, List.getLast_eq_getElem]
  have hpmb : G.Adj (p[p.length - 1]'hMlt) b :=
    adj_last_of_odd_antipath hGF.isBerge ht hws hax hpmA hpmc hxtpm hqmnc hQ hQodd hQ3 hQint
  rw [hax] at hxtqm hxtpm hQ
  rcases hin b hbmem (fun he => hab (by rw [hax, he])) with hbA | hbp
  · exact false_of_odd_antipath_to_A_neighbour h hp hc2 hplast hpmc hxtpm hpmb hbA hxtqm hqmnc hQ
      hQ3 hQint
  · exact false_of_odd_antipath_to_path_neighbour h hp hplast hpmc hxtpm hpmb hbp hqmnc hQ hQodd
      hQ3 hQint

omit [DecidableEq V] [Fintype V] in
/-- Every return path `R` from `x t` to its unique `X_{t - 1}`-complete vertex `r` inside
`A_{t - 1} ∪ p` has odd length. -/
private theorem odd_pathLength_of_return_path [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) (hc2 : HasCommonNonneighbour G x t p) {R : List V} {r : V}
    (hR : IsPathFrom G R (x t) r)
    (huniq : ∀ v ∈ R, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = r)
    (hin : ∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p) :
    Odd (pathLength R) := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  by_contra hnodd
  have heven : Even (pathLength R) := Nat.not_odd_iff_even.mp hnodd
  have hRA : ∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x t := fun v hv hvne =>
    (hin v hv hvne).elim (fun hh => wheelSystemA_mono (by omega) hh) (fun hh => (hp.2.2.1 v hh).1)
  have hrmem : r ∈ R := mem_of_getLast?_eq_some hR.2.2
  have hrc : VertexComplete G r (wheelSystemX x (t - 1)) := (huniq r hrmem).mpr rfl
  have hrne : r ≠ x t := fun he => hws.not_vertexComplete t (by omega) (by omega) (he ▸ hrc)
  have hzX : VertexComplete G z (wheelSystemX x (t - 1)) := fun _ ⟨j, hj, he⟩ =>
    he ▸ hws.adj j (by omega)
  have hzadj : ∀ v ∈ R, v ≠ x t → ¬ G.Adj z v :=
    fun v hv hne => wheelSystemA_no_nbr (hRA v hv hne)
  have hznR : z ∉ R := fun hz =>
    (eq_or_ne z (x t)).elim (fun he => (hws.notMem_and_ne t (by omega)).2 he.symm)
      (fun hne => z_notMem_wheelSystemA_of_le hws (i := t) (by omega) (hRA z hz hne))
  have hL : IsPathFrom G (z :: R) z r := isPathFrom_cons hR (hws.adj t (by omega)) hznR hzadj
  have hLlen : pathLength (z :: R) = pathLength R + 1 := by
    have := path_length_pos hR.1; rw [pathLength_cons, pathLength.eq_1]; omega
  have hLodd : Odd (pathLength (z :: R)) := by obtain ⟨d, hd⟩ := heven; exact ⟨d, by omega⟩
  have hXP : wheelSystemX x (t - 1) ⊆ {v : V | v ∈ z :: R}ᶜ := by
    rintro u ⟨j, hj, rfl⟩ hmem
    rcases List.mem_cons.mp hmem with he | hmem
    · exact (hws.notMem_and_ne j (by omega)).2 he
    · rcases eq_or_ne (x j) (x t) with he | hne
      · have := hws.inj j (by omega) t (by omega) he; omega
      · exact x_notMem_wheelSystemA hws (j := j) (by omega) (hRA _ hmem hne)
  rcases complete_edge_or_short_of_odd_path G hGF.inF6.inF5 (z :: R) z r hL hLodd
      (wheelSystemX x (t - 1)) hXP (anticonnected_wheelSystemX hws (t - 1) (by omega)) hzX hrc with
    ⟨u, hu, v, hv, hedge⟩ | ⟨h3, c, d, hcd, Q, hQ, hQodd, hQint⟩
  · have hcomp : ∀ w ∈ z :: R, VertexComplete G w (wheelSystemX x (t - 1)) → w = z ∨ w = r :=
      fun w hw hwc => (List.mem_cons.mp hw).imp_right (fun h => (huniq w h).mp hwc)
    have hzr : ¬ G.Adj z r := hzadj r hrmem hrne
    rcases hcomp u hu hedge.2.1 with rfl | rfl <;> rcases hcomp v hv hedge.2.2 with he | he
    · exact G.irrefl (he ▸ hedge.1)
    · exact hzr (he ▸ hedge.1)
    · exact hzr (he ▸ hedge.1).symm
    · exact G.irrefl (he ▸ hedge.1)
  · have hRlen : R.length = 3 := by rw [hLlen] at h3; have := pathLength.eq_1 R; omega
    obtain ⟨a, b, e, rfl⟩ : ∃ a b e, R = [a, b, e] := List.length_eq_three.mp hRlen
    have hca : c = a := by injection hcd with h1 _; exact h1.symm
    have hdb : d = b := by injection hcd with _ h2; injection h2 with h3 _; exact h3.symm
    rw [hca, hdb] at hQ
    exact false_of_short_return_antipath h hp hc2 hR huniq hin hQ hQodd hQint

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. If some `x_s` misses both
`x_{t+1}` and `p₁`, then every return path is odd. Here a return path goes from `x_t` to a vertex
`r`, has `r` as its only `X_{t−1}`-complete vertex, and has its other vertices in `A_{t−1}` or on
the attaching path. Each such path is odd and has length at least three. -/
theorem oddReturnPaths_of_isAttachingPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ :
    Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) (hc2 : HasCommonNonneighbour G x t p) :
    OddReturnPaths G z A₀ x t p := by
  classical
  have := Fintype.ofFinite V
  intro R r hR huniq hin
  have hodd := odd_pathLength_of_return_path h hp hc2 hR huniq hin
  refine ⟨hodd, ?_⟩
  obtain ⟨hG, hnops, hframe, ht, hhub, hxt1A, hsub, hyA⟩ := id h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨_, _, hpAboth, _⟩ := hp
  by_contra hlt
  have hlen1 : pathLength R = 1 := by
    obtain ⟨d, hd⟩ := hodd
    omega
  have hRlen : R.length = 2 := by
    have := pathLength.eq_1 R
    omega
  have hR0 : R[0]'(by omega) = x t := getElem_zero_of_head? hR.2.1 (by omega)
  have hR1 : R[1]'(by omega) = r := by
    have := getElem_last_of_getLast? hR.2.2 (show 0 < R.length by omega)
    simpa only [hRlen] using this
  have hrne : r ≠ x t := by
    rw [← hR0, ← hR1]
    exact fun he => by have := (path_nodup hR.1).getElem_inj_iff.mp he; omega
  have hrmem : r ∈ R := mem_of_getLast?_eq_some hR.2.2
  have hrc : VertexComplete G r (wheelSystemX x (t - 1)) := (huniq r hrmem).mpr rfl
  have hadj : G.Adj (x t) r := by
    have := path_adj_succ hR.1 (i := 0) (by omega)
    simpa only [hR0, hR1] using this
  have hrct : VertexComplete G r (wheelSystemX x t) := by
    rintro w ⟨j, hj, rfl⟩
    by_cases hjt : j = t
    · exact (hjt ▸ hadj).symm
    · exact hrc (x j) ⟨j, by omega, rfl⟩
  rcases hin r hrmem hrne with hrA | hrp
  · exact wheelSystemA_no_complete hrA hrc
  · exact wheelSystemA_no_complete (hpAboth r hrp).1 hrct

omit [DecidableEq V] [Fintype V] in
/-- Odd return paths forbid a non-complete vertex `p[l]` of `p` from being adjacent to both `x t`
and `p[p.length - 1]`. -/
private theorem no_short_return_to_last [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (ht : 2 ≤ t) (hws : IsWheelSystem G z A₀ x (t + 1)) {p : List V}
    (hp : IsAttachingPath G z A₀ x t p) (hMp : p.length - 1 < p.length)
    (hpmc : VertexComplete G (p[p.length - 1]'hMp) (wheelSystemX x (t - 1)))
    (hc5 : OddReturnPaths G z A₀ x t p) {l : ℕ} (hl : l < p.length)
    (hlc : ¬ VertexComplete G (p[l]'hl) (wheelSystemX x (t - 1))) (hlne : l ≠ p.length - 1)
    (hadj : G.Adj (x t) (p[l]'hl)) (hadj2 : G.Adj (p[l]'hl) (p[p.length - 1]'hMp)) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hpcons, _, hpAboth, _⟩ := hp
  have hppath : IsPathList G p := by
    have := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using this
  have hnd : p.Nodup := path_nodup hppath
  have hxtnotp : x t ∉ p := fun hm =>
    x_notMem_wheelSystemA hws (j := t) (by omega) (hpAboth _ hm).1
  have hxtnotX : ¬ VertexComplete G (x t) (wheelSystemX x (t - 1)) :=
    hws.not_vertexComplete t (by omega) (by omega)
  have hpair : IsPathFrom G [p[l]'hl, p[p.length - 1]'hMp] (p[l]'hl) (p[p.length - 1]'hMp) :=
    ⟨isPathList_pair hadj2, rfl, rfl⟩
  have hnotmem : x t ∉ [p[l]'hl, p[p.length - 1]'hMp] := by
    intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he
    · exact hxtnotp (he ▸ List.getElem_mem hl)
    · exact hxtnotp (he ▸ List.getElem_mem hMp)
  have htri : IsPathFrom G [x t, p[l]'hl, p[p.length - 1]'hMp] (x t) (p[p.length - 1]'hMp) := by
    refine isPathFrom_cons hpair hadj hnotmem ?_
    intro w hw hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with he | he
    · exact (hne he).elim
    · subst he
      intro hcon
      have hpair2 : IsPathFrom G [x t, p[p.length - 1]'hMp] (x t) (p[p.length - 1]'hMp) :=
        ⟨isPathList_pair hcon, rfl, rfl⟩
      have hu2 : ∀ v ∈ [x t, p[p.length - 1]'hMp],
          VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[p.length - 1]'hMp := by
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact ⟨fun hc => (hxtnotX hc).elim, fun he => absurd (he ▸ List.getElem_mem hMp) hxtnotp⟩
        · exact ⟨fun _ => rfl, fun _ => hpmc⟩
      have hin2 : ∀ v ∈ [x t, p[p.length - 1]'hMp], v ≠ x t →
          v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
        intro v hv hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact (hne rfl).elim
        · exact Or.inr (List.getElem_mem hMp)
      have := (hc5 _ _ hpair2 hu2 hin2).2
      norm_num [pathLength] at this
  have hu : ∀ v ∈ [x t, p[l]'hl, p[p.length - 1]'hMp],
      VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[p.length - 1]'hMp := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨fun hc => (hxtnotX hc).elim, fun he => absurd (he ▸ List.getElem_mem hMp) hxtnotp⟩
    · exact ⟨fun hc => (hlc hc).elim, fun he => absurd (hnd.getElem_inj_iff.mp he) hlne⟩
    · exact ⟨fun _ => rfl, fun _ => hpmc⟩
  have hin : ∀ v ∈ [x t, p[l]'hl, p[p.length - 1]'hMp], v ≠ x t →
      v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := by
    intro v hv hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact Or.inr (List.getElem_mem hl)
    · exact Or.inr (List.getElem_mem hMp)
  exact Nat.not_odd_iff_even.mpr ⟨1, rfl⟩ (hc5 _ _ htri hu hin).1

omit [DecidableEq V] [Fintype V] in
/-- Gluing `x (t + 1) :: p.take i` to a return path `R` from `x t` to `p[p.length - 1]` gives an
induced path from `x (t + 1)` to `p[p.length - 1]` with `x (t + 1) ∉ R`. -/
private theorem isPathFrom_glued_prefix_return [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q R : List V} {i : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hpref : p <+: q) (hi3 : 3 ≤ i) (hile : i + 2 ≤ p.length)
    (hsnone : ∀ w ∈ (x (t + 1) :: q).take i, ¬ G.Adj (x t) w)
    (hi1p : i - 1 < p.length) (hMp : p.length - 1 < p.length)
    (hspi' : G.Adj (x t) (p[i - 1]'hi1p))
    (hRpath : IsPathFrom G R (x t) (p[p.length - 1]'hMp))
    (hRdec : ∀ v ∈ R, v = x t ∨ v = p[p.length - 1]'hMp ∨ v ∈ wheelSystemA G z A₀ x (t - 1)) :
    IsPathFrom G ((x (t + 1) :: p.take i) ++ R) (x (t + 1)) (p[p.length - 1]'hMp) ∧
      x (t + 1) ∉ R := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, _, _, ht, hhub, hxt1A, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, _, hpAboth, hpatt⟩ := hp
  have hppath : IsPathList G p := by
    have := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using this
  have hnd : p.Nodup := path_nodup hppath
  have hxtnotp : x t ∉ p := fun hm => x_notMem_wheelSystemA hws (j := t) (by omega) (hpAboth _ hm).1
  have hxt1notp : x (t + 1) ∉ p := (List.nodup_cons.mp (path_nodup hpcons)).1
  have hsplit : (x (t + 1) :: q).take i = x (t + 1) :: q.take (i - 1) := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩; rfl
  have hMid : IsPathFrom G (x (t + 1) :: p.take i) (x (t + 1)) (p[i - 1]'hi1p) := by
    have htake : IsPathList G (x (t + 1) :: p.take i) := by
      simpa only [List.take_succ_cons] using isPathList_take hpcons (k := i + 1) (by omega)
    refine ⟨htake, rfl, ?_⟩
    have hh := getLast?_take_succ p (i - 1) hi1p
    rw [show i - 1 + 1 = i by omega] at hh
    have htakepos : 0 < (p.take i).length := by simp only [List.length_take]; omega
    rw [List.getLast?_cons_of_ne_nil (List.ne_nil_of_length_pos htakepos)]
    exact hh
  have hMiddec : ∀ w ∈ x (t + 1) :: p.take i,
      w = x (t + 1) ∨ ∃ (l : ℕ) (hl : l < p.length), l < i ∧ (p[l]'hl) = w := fun w hw => by
    rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    · obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
      have hll : l < (p.take i).length := hl
      simp only [List.length_take] at hll
      exact Or.inr ⟨l, by omega, by omega, by rw [← hlw, List.getElem_take]⟩
  have hdisj : ∀ w ∈ x (t + 1) :: p.take i, w ∉ R := fun w hw hwR => by
    rcases hMiddec w hw with rfl | ⟨l, hl, _, hlw⟩
    · rcases hRdec _ hwR with he | he | hA
      · exact absurd (hws.inj (t + 1) le_rfl t (by omega) he) (by omega)
      · exact hxt1notp (he ▸ List.getElem_mem hMp)
      · exact x_notMem_wheelSystemA hws (j := t + 1) le_rfl hA
    · rcases hRdec w hwR with he | he | hA
      · exact hxtnotp (he ▸ hlw ▸ List.getElem_mem hl)
      · have := hnd.getElem_inj_iff.mp (hlw.trans he); omega
      · exact (hpAboth w (hlw ▸ List.getElem_mem hl)).2 hA
  have hcross : ∀ w ∈ x (t + 1) :: p.take i, ∀ y ∈ R,
      (G.Adj w y ↔ w = p[i - 1]'hi1p ∧ y = x t) := fun w hw y hy =>
    ⟨fun hadj => by
      rcases hMiddec w hw with rfl | ⟨l, hl, hli, hlw⟩
      · exfalso
        rcases hRdec y hy with he | he | hA
        · exact hsnone _ (by rw [hsplit]; exact List.mem_cons_self) (he ▸ hadj.symm)
        · refine path_not_adj_of_gap hpcons (i := 0) (j := (p.length - 1) + 1)
            (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
            (by omega) (by omega) ?_
          simpa only [List.getElem_cons_zero, List.getElem_cons_succ, ← he] using hadj
        · exact hxt1A y hA hadj
      · rcases hRdec y hy with he | he | hA
        · refine ⟨?_, he⟩
          by_contra hne
          have hlne : l ≠ i - 1 := fun hcon =>
            hne (by rw [← hlw]; exact getElem_congr_idx p hl hi1p hcon)
          have hqmem : q[l]'(by have := hpref.length_le; omega) ∈ (x (t + 1) :: q).take i := by
            rw [hsplit]; refine List.mem_cons_of_mem _ ?_
            have hlen : l < (q.take (i - 1)).length := by
              have := hpref.length_le; simp only [List.length_take]; omega
            have := List.getElem_mem hlen; rwa [List.getElem_take] at this
          refine hsnone _ hqmem ?_
          rw [(hpref.getElem hl).symm, hlw, ← he]; exact hadj.symm
        · exact absurd (hlw ▸ he ▸ hadj) (path_not_adj_of_gap hppath hl hMp (by omega) (by omega))
        · exact absurd ((hpatt l hl).mp ⟨y, hA, by rw [hlw]; exact hadj⟩) (by omega),
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hspi'.symm⟩
  exact ⟨glue_path hMid hRpath hdisj hcross, hdisj _ List.mem_cons_self⟩

omit [DecidableEq V] [Fintype V] in
/-- Gluing the prefix `x (t + 1) :: p.take i` to a return path `R` from `x t` to `p[p.length - 1]`
gives an odd path with `X_{t - 1}`-complete ends, contradicting `WheelPathHypotheses.even`. -/
private theorem false_of_glued_prefix_and_return [Finite V] {G : SimpleGraph V} {Y : Set V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t)
    {p q R : List V} {i : ℕ} (hp : IsAttachingPath G z A₀ x t p)
    (hpref : p <+: q) (hi3 : 3 ≤ i) (hile : i + 2 ≤ p.length) (hiodd : Odd i)
    (hxc : VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)))
    (hsnone : ∀ w ∈ (x (t + 1) :: q).take i, ¬ G.Adj (x t) w)
    (hnone : ∀ l, l + 2 ≤ i → ∀ hl : l < q.length,
      ¬ VertexComplete G q[l] (wheelSystemX x (t - 1)))
    (hi1p : i - 1 < p.length) (hMp : p.length - 1 < p.length)
    (hinotX' : ¬ VertexComplete G (p[i - 1]'hi1p) (wheelSystemX x (t - 1)))
    (hspi' : G.Adj (x t) (p[i - 1]'hi1p))
    (hRpath : IsPathFrom G R (x t) (p[p.length - 1]'hMp))
    (hRdec : ∀ v ∈ R, v = x t ∨ v = p[p.length - 1]'hMp ∨ v ∈ wheelSystemA G z A₀ x (t - 1))
    (hRu : ∀ v ∈ R, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[p.length - 1]'hMp)
    (hRlen : 4 ≤ R.length) (hRlenEven : Even R.length) : False := by
  have := Fintype.ofFinite V
  classical
  have ⟨hGF, _, _, ht, hhub, _, _, _⟩ := h
  have ⟨hws, hYne, hYanti, _, _, hxY, _⟩ := hhub
  have ⟨hpcons, _, hpAboth, _⟩ := hp
  have hppath : IsPathList G p := by
    have := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using this
  have hnd : p.Nodup := path_nodup hppath
  have hpA : ∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t := fun v hv => (hpAboth v hv).1
  have hxt1notp : x (t + 1) ∉ p := (List.nodup_cons.mp (path_nodup hpcons)).1
  have hMiddec : ∀ w ∈ x (t + 1) :: p.take i,
      w = x (t + 1) ∨ ∃ (l : ℕ) (hl : l < p.length), l < i ∧ (p[l]'hl) = w := fun w hw => by
    rcases List.mem_cons.mp hw with he | hw
    · exact Or.inl he
    · obtain ⟨l, hl, hlw⟩ := List.mem_iff_getElem.mp hw
      have hll : l < (p.take i).length := hl
      simp only [List.length_take] at hll
      exact Or.inr ⟨l, by omega, by omega, by rw [← hlw, List.getElem_take]⟩
  obtain ⟨hglue, hxt1R⟩ :=
    isPathFrom_glued_prefix_return h hp hpref hi3 hile hsnone hi1p hMp hspi' hRpath hRdec
  have hgluelen : pathLength ((x (t + 1) :: p.take i) ++ R) = i + R.length := by
    simp only [pathLength, List.length_append, List.length_cons, List.length_take]; omega
  have hXY : G.IsCompleteBetween (wheelSystemX x (t - 1)) Y := fun _ ⟨j, hj, he⟩ y hy =>
    he ▸ hxY j (by omega) y hy
  have houtA : ∀ v ∈ wheelSystemA G z A₀ x t, v ∉ wheelSystemX x (t - 1) ∧ v ∉ Y := fun v hvA =>
    ⟨fun ⟨j, hj, hej⟩ => x_notMem_wheelSystemA hws (j := j) (by omega) (hej ▸ hvA),
     fun hvY => not_mem_wheelSystemA_of_mem_hub hxY (j := t) (by omega) hvY hvA⟩
  have hPF : WheelPathHypotheses G (wheelSystemX x (t - 1)) Y
      ((x (t + 1) :: p.take i) ++ R) (x (t + 1)) (p[p.length - 1]'hMp) := by
    refine ⟨Set.disjoint_left.mpr (fun v hvX hvY => G.irrefl (hXY hvX hvY)),
      ⟨x 0, 0, by omega, rfl⟩, hYne, anticonnected_wheelSystemX hws (t - 1) (by omega),
      hYanti, hXY, hglue, ?_, by rw [hgluelen]; omega, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases hMiddec v hv with rfl | ⟨l, hl, _, hlw⟩
        · exact ⟨fun ⟨j, hj, he⟩ => absurd (hws.inj (t + 1) le_rfl j (by omega) he) (by omega),
            hub_last_notMem hhub⟩
        · exact houtA v (hlw ▸ hpA _ (List.getElem_mem hl))
      · rcases hRdec v hv with rfl | he | hA
        · exact ⟨fun ⟨j, hj, hej⟩ => by have := hws.inj t (by omega) j (by omega) hej; omega,
            fun hm => G.irrefl (hxY t (by omega) (x t) hm)⟩
        · exact houtA v (he ▸ hpA _ (List.getElem_mem hMp))
        · exact houtA v (wheelSystemA_mono (by omega) hA)
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · rcases hMiddec v hv with rfl | ⟨l, hl, hli, hlw⟩
        · exact ⟨fun _ => Or.inl rfl, fun _ => hxc⟩
        · refine ⟨fun hc => ?_, fun h => h.elim
            (fun he => (hxt1notp (he ▸ hlw ▸ List.getElem_mem hl)).elim)
            (fun he => by have := hnd.getElem_inj_iff.mp (hlw.trans he); omega)⟩
          by_cases hle : l + 2 ≤ i
          · exact (hnone l hle (by have := hpref.length_le; omega)
              (by rw [(hpref.getElem hl).symm, hlw]; exact hc)).elim
          · exact (hinotX' (by rw [← getElem_congr_idx p hl hi1p (by omega), hlw]; exact hc)).elim
      · rw [hRu v hv]
        exact ⟨Or.inr, fun h => h.elim (fun he => absurd (he ▸ hv) hxt1R) id⟩
  have hev := hPF.even hGF.inF6.inF5
  rw [hgluelen] at hev
  obtain ⟨d, hd⟩ := hiodd
  obtain ⟨e, he⟩ := hRlenEven
  obtain ⟨g, hg⟩ := hev
  omega

omit [DecidableEq V] [Fintype V] in
/-- Assume the hypotheses of the last-term theorem: `G` is in `F₇` with no pseudowheel with hub `Y`,
`x₀, …, x_{t+1}` is a wheel system with hub `Y` and `t ≥ 2`, `x_{t+1}` has no neighbour in
`A_{t−1}`, at most one member of `Y` has no neighbour in `A_{t−1} ∪ {x_{t+1}}`, and any such member
has a neighbour in `A_t`. Let `x_{t+1}-p₁-⋯-p_m` be an attaching path. Let `x_{t+1}-p₁-⋯-p_n` be an
extended path with indices `i` and `s`. Suppose `i ≤ m`, none of `p₁, …, p_{i−1}` is
`X_{t−1}`-complete, and every return path is odd. Then `x_{t+1}` is not `X_{t−1}`-complete. -/
theorem not_vertexComplete_last_term_of_extended [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : LastTermHypothesis G Y z A₀ x t) {p q : List V} {i s : ℕ}
    (hp : IsAttachingPath G z A₀ x t p) (hext : IsExtendedPath G z A₀ x t p q i s)
    (hip : i ≤ p.length)
    (hnone : ∀ l, l + 2 ≤ i → ∀ hl : l < q.length,
      ¬ VertexComplete G q[l] (wheelSystemX x (t - 1)))
    (hc5 : OddReturnPaths G z A₀ x t p) :
    ¬ VertexComplete G (x (t + 1)) (wheelSystemX x (t - 1)) := by
  have := Fintype.ofFinite V
  classical
  intro hxc
  have ⟨_, _, hframe, ht, hhub, _, _, _⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.isWheelSystem
  have ⟨hpcons, hpne_nil, hpAboth, hpatt⟩ := hp
  have ⟨hpref, _, hqAt, _, _, hiq, hst, hsnone, hcover⟩ := hext
  have hiodd : Odd i := extended_index_odd h hext
  have hi3 : 3 ≤ i := by obtain ⟨d, hd⟩ := hiodd; omega
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne_nil
  have hppath : IsPathList G p := by
    have := isPathList_drop hpcons (k := 1) (by simp only [List.length_cons]; omega)
    simpa only [List.drop_succ_cons, List.drop_zero] using this
  have hqp : ∀ (l : ℕ) (hl : l < p.length), q[l]'(by have := hpref.length_le; omega) = p[l]'hl :=
    fun _ hl => (hpref.getElem hl).symm
  have hxtnotp : x t ∉ p := fun hm =>
    x_notMem_wheelSystemA hws (j := t) (by omega) (hpAboth _ hm).1
  have hwhole : i < (x (t + 1) :: q).length := by simp only [List.length_cons]; omega
  have helem : (x (t + 1) :: q)[i] = q[i - 1]'(by omega) := by
    cases i with | zero => omega | succ _ => rfl
  have hspi : G.Adj (x s) (q[i - 1]'(by omega)) := by
    obtain ⟨w, hw, hsw⟩ := hcover s hst
    rw [List.take_succ_eq_append_getElem hwhole, List.mem_append] at hw
    rcases hw with hw | hw
    · exact (hsnone w hw hsw).elim
    · have he : w = (x (t + 1) :: q)[i] := List.mem_singleton.mp hw
      simpa only [he, helem] using hsw
  have hsteq : s = t := by
    by_contra hne
    have hxt1take : x (t + 1) ∈ (x (t + 1) :: q).take i := by
      obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      rw [hi', List.take_succ_cons]; exact List.mem_cons_self
    exact hsnone _ hxt1take (hxc (x s) ⟨s, by omega, rfl⟩).symm
  rw [hsteq] at hsnone hspi
  have hi1p : i - 1 < p.length := by omega
  have hMp : p.length - 1 < p.length := by omega
  have hinotX' : ¬ VertexComplete G (p[i - 1]'hi1p) (wheelSystemX x (t - 1)) := fun hcon => by
    rw [← hqp (i - 1) hi1p] at hcon
    refine wheelSystemA_no_complete (hqAt (q[i - 1]'(by omega)) (List.getElem_mem (by omega))) ?_
    rintro w ⟨j, hj, rfl⟩
    by_cases hjs : j = t
    · exact (hjs ▸ hspi).symm
    · exact hcon (x j) ⟨j, by omega, rfl⟩
  have hspi' : G.Adj (x t) (p[i - 1]'hi1p) := by rw [← hqp (i - 1) hi1p]; exact hspi
  have hpmc : VertexComplete G (p[p.length - 1]'hMp) (wheelSystemX x (t - 1)) :=
    vertexComplete_of_nbr_of_notMem hframe hws (i := t - 1) (by omega)
      (wheelSystemA_no_nbr (hpAboth _ (List.getElem_mem hMp)).1)
      (hpAboth _ (List.getElem_mem hMp)).2 ((hpatt (p.length - 1) hMp).mpr (by omega))
  have hilt : i < p.length := (Nat.lt_or_ge i p.length).resolve_right fun hge =>
    hinotX' (by rw [getElem_congr_idx p hi1p hMp (by omega)]; exact hpmc)
  have hile : i + 2 ≤ p.length := by
    rcases Nat.lt_or_ge (i + 1) p.length with hlt | hge
    · omega
    · exfalso
      refine no_short_return_to_last ht hws hp hMp hpmc hc5 hi1p hinotX' (by omega) hspi' ?_
      have hadj := path_adj_succ hppath (i := i - 1) (by omega)
      rwa [getElem_congr_idx p (a := i - 1 + 1) (b := p.length - 1) (by omega) hMp (by omega)]
        at hadj
  obtain ⟨R, hRpath, hRint⟩ := exists_path_interior_in (F := wheelSystemA G z A₀ x (t - 1))
    (connectedSet_wheelSystemA hframe.nonempty)
    (exists_nbr_wheelSystemA hframe hws (i := t) (k := t - 1) (by omega) (by omega) (by omega))
    ((hpatt (p.length - 1) hMp).mpr (by omega))
  have hRdec : ∀ v ∈ R, v = x t ∨ v = p[p.length - 1]'hMp ∨
      v ∈ wheelSystemA G z A₀ x (t - 1) := fun v hv => by
    by_cases h1 : v = x t
    · exact Or.inl h1
    by_cases h2 : v = p[p.length - 1]'hMp
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (hRint v ((mem_interior_iff_of_pathFrom hRpath).mpr ⟨hv, h1, h2⟩)))
  have hRu : ∀ v ∈ R, VertexComplete G v (wheelSystemX x (t - 1)) ↔ v = p[p.length - 1]'hMp :=
    fun v hv => by
      rcases hRdec v hv with rfl | he | hA
      · exact ⟨fun hc => (hws.not_vertexComplete t (by omega) (by omega) hc).elim,
          fun he => absurd (he ▸ List.getElem_mem hMp) hxtnotp⟩
      · exact ⟨fun _ => he, fun _ => he ▸ hpmc⟩
      · exact ⟨fun hc => (wheelSystemA_no_complete hA hc).elim,
          fun he => absurd (he ▸ hA) (hpAboth _ (List.getElem_mem hMp)).2⟩
  have hRin : ∀ v ∈ R, v ≠ x t → v ∈ wheelSystemA G z A₀ x (t - 1) ∨ v ∈ p := fun v hv hne => by
    rcases hRdec v hv with he | he | hA
    · exact (hne he).elim
    · exact Or.inr (he ▸ List.getElem_mem hMp)
    · exact Or.inl hA
  obtain ⟨hRodd, hRlen3⟩ := hc5 R (p[p.length - 1]'hMp) hRpath hRu hRin
  have hRlen : 4 ≤ R.length := by have := pathLength.eq_1 R; have := path_length_pos hRpath.1; omega
  have hRlenEven : Even R.length := by
    obtain ⟨d, hd⟩ := hRodd; have := pathLength.eq_1 R; have := path_length_pos hRpath.1
    exact ⟨d + 1, by omega⟩
  exact false_of_glued_prefix_and_return h hp hpref hi3 hile hiodd hxc hsnone hnone hi1p hMp
    hinotX' hspi' hRpath hRdec hRu hRlen hRlenEven

end PaperLib.PerfectGraph
end
