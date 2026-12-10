/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathInsideConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.HeightTwoTheorem
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.IndexedSets
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Small heights

This file handles the smallest heights of diamonds and squares. There is no `Y`-square of height
three and no polished `Y`-diamond of height four. A `Y`-diamond of height three gives a wheel with
hub `Y ∪ {x₃}`.

## Main results

* `no_low_ySquare_and_wheel_of_low_yDiamond`: the three facts

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 20.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Truncating a wheel system: `x₀,…,x_s` is a wheel system whenever `x₀,…,x_t`
is and `1 ≤ s ≤ t`. -/
private theorem wheelSystem_truncate {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t s : ℕ} (hws : IsWheelSystem G z A₀ x t) (hs : 1 ≤ s) (hst : s ≤ t) :
    IsWheelSystem G z A₀ x s := by
  obtain ⟨-, hinj, hout, hfr, h2, h3, h4⟩ := hws
  exact ⟨hs, fun j hj k hk h => hinj j (by omega) k (by omega) h,
    fun j hj => hout j (by omega), hfr,
    fun i hi hit => h2 i hi (by omega),
    fun i hi hit => h3 i hi (by omega),
    fun j hj => h4 j (by omega)⟩

omit [DecidableEq V] [Fintype V] in
/-- A vertex in `A₂ \ A₁` with a neighbour in `A₁` is `X₁`-complete and nonadjacent to `x 2`. -/
private theorem vertexComplete_wheelSystemX_one_and_not_adj_x2 [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) {q : V}
    (hqA2 : q ∈ wheelSystemA G z A₀ x 2)
    (hqnotA1 : q ∉ wheelSystemA G z A₀ x 1)
    (hqb : ∃ b ∈ wheelSystemA G z A₀ x 1, G.Adj q b) :
    VertexComplete G q (wheelSystemX x 1) ∧ ¬ G.Adj q (x 2) := by
  classical
  have := Fintype.ofFinite V
  have hX1 : wheelSystemX x 1 = ({x 0, x 1} : Set V) := wheelSystemX_one x
  have hA0nc1 : ∀ v ∈ A₀, ¬ VertexComplete G v (wheelSystemX x 1) := by
    intro v hv; rw [hX1]; exact hws.start.2.2 v hv
  have hA0sub : A₀ ⊆ wheelSystemA G z A₀ x 1 := A₀_subset_wheelSystemA hframe hA0nc1
  have hA1conn : ConnectedSet G (wheelSystemA G z A₀ x 1) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA2
  have hqnc2 : ¬ VertexComplete G q (wheelSystemX x 2) := wheelSystemA_no_complete hqA2
  have hqX1 : VertexComplete G q (wheelSystemX x 1) := by
    by_contra hcon
    obtain ⟨b, hb, hqbadj⟩ := hqb
    refine hqnotA1 (mem_wheelSystemA_of_witness
      (B := wheelSystemA G z A₀ x 1 ∪ {q})
      (fun v hv => Or.inl (hA0sub hv))
      (connectedSet_union_singleton hA1conn ⟨b, hb, hqbadj⟩)
      ?_ ?_ (Or.inr rfl))
    · intro v hv
      rcases hv with hv | hv
      · exact wheelSystemA_no_nbr hv
      · rw [Set.mem_singleton_iff] at hv; subst hv; exact hzq
    · intro v hv
      rcases hv with hv | hv
      · exact wheelSystemA_no_complete hv
      · rw [Set.mem_singleton_iff] at hv; subst hv; exact hcon
  refine ⟨hqX1, ?_⟩
  intro hadj
  refine hqnc2 ?_
  intro v hv
  rw [mem_wheelSystemX] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  interval_cases j
  · exact hqX1 (x 0) (self_mem_wheelSystemX x (by omega))
  · exact hqX1 (x 1) (self_mem_wheelSystemX x (by omega))
  · exact hadj

omit [DecidableEq V] [Fintype V] in
/-- A path from `q` to `x 2` through `A₁` extends by `z` to an odd path from `q` to `z`. -/
private theorem exists_odd_path_via_A1 [Finite V] {G : SimpleGraph V} (hBerge : IsBerge G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 2 ≤ t) {w q : V}
    (hzw : G.Adj z w) (hwq : G.Adj w q) (hwx2 : G.Adj w (x 2))
    (hwA1 : ∀ a ∈ wheelSystemA G z A₀ x 1, ¬ G.Adj w a)
    (hqA2 : q ∈ wheelSystemA G z A₀ x 2)
    (hqb : ∃ b ∈ wheelSystemA G z A₀ x 1, G.Adj q b)
    (hqx2 : ¬ G.Adj q (x 2)) :
    ∃ Q : List V, IsPathFrom G Q q (x 2) ∧
      (∀ y ∈ Q, y = q ∨ y = x 2 ∨ y ∈ wheelSystemA G z A₀ x 1) ∧
      IsPathFrom G (Q ++ [z]) q z ∧ Odd (pathLength (Q ++ [z])) ∧
      pathLength (Q ++ [z]) = pathLength Q + 1 := by
  classical
  have := Fintype.ofFinite V
  have hA1conn : ConnectedSet G (wheelSystemA G z A₀ x 1) :=
    connectedSet_wheelSystemA hframe.nonempty
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA2
  have hqnex2 : q ≠ x 2 := fun h => hzq (h ▸ hws.adj 2 ht)
  have hzX1 : VertexComplete G z (wheelSystemX x 1) := by
    intro v hv; rw [mem_wheelSystemX] at hv; obtain ⟨j, hj, rfl⟩ := hv
    exact hws.adj j (by omega)
  have hzX2 : VertexComplete G z (wheelSystemX x 2) := by
    intro v hv; rw [mem_wheelSystemX] at hv; obtain ⟨j, hj, rfl⟩ := hv
    exact hws.adj j (by omega)
  have hznotA1 : z ∉ wheelSystemA G z A₀ x 1 := fun h => wheelSystemA_no_complete h hzX1
  have hzneq : z ≠ q := fun h => wheelSystemA_no_complete hqA2 (h ▸ hzX2)
  have hwnotA1 : w ∉ wheelSystemA G z A₀ x 1 := fun h => wheelSystemA_no_nbr h hzw
  have hx2nb : ∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj (x 2) a := by
    obtain ⟨B, hB0, hBc, hbex, hBz, hBnc⟩ := hws.exists_connectedSet 2 (by omega) ht
    exact exists_adj_wheelSystemA_of_witness hB0 hBc hBz hBnc hbex
  obtain ⟨Q, hQ, hQmem⟩ := exists_path_mem_of_interior_in hA1conn hqb hx2nb
  have hQint : ∀ y ∈ interior Q, y ∈ wheelSystemA G z A₀ x 1 := by
    intro y hy
    obtain ⟨hyQ, hy1, hy2⟩ := (mem_interior_iff_of_pathFrom hQ).mp hy
    rcases hQmem y hyQ with h | h | h
    · exact absurd h hy1
    · exact absurd h hy2
    · exact h
  have hQlen2 : 2 ≤ pathLength Q := by
    by_contra hcon
    have h01 : pathLength Q = 0 ∨ pathLength Q = 1 := by omega
    rcases h01 with h | h
    · have hpos : 0 < Q.length := path_length_pos hQ.isPathList
      have hlen1 : Q.length = 1 := by have := pathLength.eq_1 Q; omega
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
      have e1 : a = q := by simpa using hQ.head?_eq
      have e2 : a = x 2 := by simpa using hQ.getLast?_eq
      exact hqnex2 (e1 ▸ e2)
    · exact hqx2 (isPathFrom_ends_adj_of_length_one hQ h)
  have hwnotQ : w ∉ Q := by
    intro hmem
    rcases hQmem w hmem with h | h | h
    · exact G.irrefl (h ▸ hwq)
    · exact G.irrefl (h ▸ hwx2)
    · exact hwnotA1 h
  have hhole1 : IsHoleList G (w :: Q) :=
    isHoleList_of_path_add_vertex hQ hQlen2 hwq hwx2 hwnotQ
      (fun y hy => hwA1 y (hQint y hy))
  have hQeven : Even (pathLength Q) := by
    have hev := hBerge.even_of_isHoleList hhole1
    rw [holeLength_cons w hQ.ne_nil] at hev
    obtain ⟨k, hk⟩ := hev
    exact ⟨k - 1, by omega⟩
  have hznotQ : z ∉ Q := by
    intro hmem
    rcases hQmem z hmem with h | h | h
    · exact hzneq h
    · exact (hws.notMem_and_ne 2 ht).2 h.symm
    · exact hznotA1 h
  have hP' : IsPathFrom G (Q ++ [z]) q z := by
    refine isPathFrom_concat hQ (hws.adj 2 ht) hznotQ ?_
    intro y hy hyne
    rcases hQmem y hy with h | h | h
    · subst h; exact hzq
    · exact absurd h hyne
    · exact wheelSystemA_no_nbr h
  have hP'len : pathLength (Q ++ [z]) = pathLength Q + 1 := by
    have hpos : 0 < Q.length := path_length_pos hQ.isPathList
    simp only [pathLength, List.length_append, List.length_singleton]
    omega
  exact ⟨Q, hQ, hQmem, hP', hP'len ▸ Even.add_one hQeven, hP'len⟩

omit [DecidableEq V] [Fintype V] in
/-- The odd path `Q ++ [z]` yields an odd antipath from a common neighbour of `q` and `x 2` in `A₁`
to `x 2` with interior in `X₁`. -/
private theorem exists_antipath_from_A1_to_x2 [Finite V] {G : SimpleGraph V} (hF5 : InF5 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t) (ht : 2 ≤ t)
    {q : V} (hqA2 : q ∈ wheelSystemA G z A₀ x 2)
    (hqX1 : VertexComplete G q (wheelSystemX x 1))
    {Q : List V} (hQ : IsPathFrom G Q q (x 2))
    (hQmem : ∀ y ∈ Q, y = q ∨ y = x 2 ∨ y ∈ wheelSystemA G z A₀ x 1)
    (hP' : IsPathFrom G (Q ++ [z]) q z) (hP'odd : Odd (pathLength (Q ++ [z])))
    (hP'len : pathLength (Q ++ [z]) = pathLength Q + 1) :
    ∃ a1 ∈ wheelSystemA G z A₀ x 1, G.Adj q a1 ∧ G.Adj a1 (x 2) ∧
      ∃ qa : List V, IsAntipathFrom G qa a1 (x 2) ∧ Odd (pathLength qa) ∧
        ∀ y ∈ interior qa, y ∈ wheelSystemX x 1 := by
  classical
  have := Fintype.ofFinite V
  have hX1 : wheelSystemX x 1 = ({x 0, x 1} : Set V) := wheelSystemX_one x
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA2
  have hzX1 : VertexComplete G z (wheelSystemX x 1) := by
    intro v hv; rw [mem_wheelSystemX] at hv; obtain ⟨j, hj, rfl⟩ := hv
    exact hws.adj j (by omega)
  have hx2nc : ¬ VertexComplete G (x 2) (wheelSystemX x 1) :=
    hws.not_vertexComplete 2 (by omega) ht
  have hx0nex1 : x 0 ≠ x 1 := fun h => absurd (hws.inj 0 (by omega) 1 (by omega) h) (by omega)
  have hnadj01 : ¬ G.Adj (x 0) (x 1) := by
    intro h
    refine hws.not_vertexComplete 1 le_rfl (by omega) ?_
    intro v hv
    rw [wheelSystemX_zero, Set.mem_singleton_iff] at hv
    subst hv
    exact h.symm
  have hX1anti : AnticonnectedSet G (wheelSystemX x 1) := by
    have hap : IsAntipathList G [x 0, x 1] := by
      refine isPathList_pair ?_
      rw [SimpleGraph.compl_adj]
      exact ⟨hx0nex1, hnadj01⟩
    have h2 := anticonnectedSet_setOf_mem_of_isAntipathList hap
    have hset : {v : V | v ∈ [x 0, x 1]} = wheelSystemX x 1 := by
      rw [hX1]; ext v; simp
    rwa [hset] at h2
  have hXsub : wheelSystemX x 1 ⊆ {v : V | v ∈ Q ++ [z]}ᶜ := by
    intro y hy
    rw [mem_wheelSystemX] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · rcases hQmem _ h with e | e | e
      · exact G.irrefl (e ▸ hqX1 (x j) (self_mem_wheelSystemX x hj))
      · exact absurd (hws.inj j (by omega) 2 ht e) (by omega)
      · exact wheelSystemA_no_nbr e (hws.adj j (by omega))
    · rw [List.mem_singleton] at h
      exact (hws.notMem_and_ne j (by omega)).2 h
  have hclass : ∀ y ∈ Q ++ [z], VertexComplete G y (wheelSystemX x 1) → y = q ∨ y = z := by
    intro y hy hyc
    rcases List.mem_append.mp hy with h | h
    · rcases hQmem y h with e | e | e
      · exact Or.inl e
      · exact absurd (e ▸ hyc) hx2nc
      · exact absurd hyc (wheelSystemA_no_complete e)
    · rw [List.mem_singleton] at h; exact Or.inr h
  rcases complete_edge_or_short_of_odd_path G hF5 (Q ++ [z]) q z hP' hP'odd
      (wheelSystemX x 1) hXsub hX1anti hqX1 hzX1 with halt1 | halt2
  · obtain ⟨u, hu, v, hv, hadj, huc, hvc⟩ := halt1
    rcases hclass u hu huc with rfl | rfl <;> rcases hclass v hv hvc with hv' | hv'
    · exact absurd (hv' ▸ hadj) (G.irrefl)
    · exact absurd (hv' ▸ hadj).symm hzq
    · exact absurd (hv' ▸ hadj) hzq
    · exact absurd (hv' ▸ hadj) (G.irrefl)
  obtain ⟨hlen3, c, d, hint, qa, hqa, hqaodd, hqaint⟩ := halt2
  have hQlen3 : Q.length = 3 := by
    rw [hP'len] at hlen3
    have := pathLength.eq_1 Q
    have hpos : 0 < Q.length := path_length_pos hQ.isPathList
    omega
  obtain ⟨a0, a1, a2, hQeq0⟩ := length_eq_three hQlen3
  have ha0 : a0 = q := by rw [hQeq0] at hQ; simpa using hQ.head?_eq
  have ha2 : a2 = x 2 := by rw [hQeq0] at hQ; simpa using hQ.getLast?_eq
  rw [ha0, ha2] at hQeq0
  have hQ' : IsPathFrom G [q, a1, x 2] q (x 2) := hQeq0 ▸ hQ
  have hQadj01 : G.Adj q a1 := by
    have h := path_adj_succ hQ'.isPathList (i := 0) (by simp)
    simpa using h
  have hQadj12 : G.Adj a1 (x 2) := by
    have h := path_adj_succ hQ'.isPathList (i := 1) (by simp)
    simpa using h
  have hQint : ∀ y ∈ interior Q, y ∈ wheelSystemA G z A₀ x 1 := by
    intro y hy
    obtain ⟨hyQ, hy1, hy2⟩ := (mem_interior_iff_of_pathFrom hQ).mp hy
    rcases hQmem y hyQ with h | h | h
    · exact absurd h hy1
    · exact absurd h hy2
    · exact h
  have ha1A1 : a1 ∈ wheelSystemA G z A₀ x 1 := hQint a1 (by rw [hQeq0]; simp [interior])
  have hintP' : interior (Q ++ [z]) = [a1, x 2] := by rw [hQeq0]; rfl
  rw [hintP'] at hint
  obtain ⟨hc, hd⟩ : c = a1 ∧ d = x 2 := by
    injection hint with h1 h2
    injection h2 with h3 _
    exact ⟨h1.symm, h3.symm⟩
  rw [hc, hd] at hqa
  exact ⟨a1, ha1A1, hQadj01, hQadj12, qa, hqa, hqaodd, hqaint⟩

omit [DecidableEq V] [Fintype V] in
/-- An odd antipath from `a1 ∈ A₁` to `x 2` with interior in `X₁` extends by `q` and `z` to a
6-antihole containing `x 0`, `x 1`, and `z`. -/
private theorem exists_six_antihole_of_antipath [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t) (ht : 2 ≤ t)
    {q a1 : V} (hqA2 : q ∈ wheelSystemA G z A₀ x 2)
    (hqX1 : VertexComplete G q (wheelSystemX x 1)) (hqx2 : ¬ G.Adj q (x 2))
    (ha1A1 : a1 ∈ wheelSystemA G z A₀ x 1) (hqa1 : G.Adj q a1) (ha1x2 : G.Adj a1 (x 2))
    {qa : List V} (hqa : IsAntipathFrom G qa a1 (x 2)) (hqaodd : Odd (pathLength qa))
    (hqaint : ∀ y ∈ interior qa, y ∈ wheelSystemX x 1) :
    ∃ D : List V, IsAntiholeList G D ∧ holeLength D = 6 ∧ x 0 ∈ D ∧ x 1 ∈ D ∧ z ∈ D := by
  classical
  have := Fintype.ofFinite V
  have hX1 : wheelSystemX x 1 = ({x 0, x 1} : Set V) := wheelSystemX_one x
  have hzq : ¬ G.Adj z q := wheelSystemA_no_nbr hqA2
  have hqnex2 : q ≠ x 2 := fun h => hzq (h ▸ hws.adj 2 ht)
  have hzX1 : VertexComplete G z (wheelSystemX x 1) := by
    intro v hv; rw [mem_wheelSystemX] at hv; obtain ⟨j, hj, rfl⟩ := hv
    exact hws.adj j (by omega)
  have hzX2 : VertexComplete G z (wheelSystemX x 2) := by
    intro v hv; rw [mem_wheelSystemX] at hv; obtain ⟨j, hj, rfl⟩ := hv
    exact hws.adj j (by omega)
  have hznotA1 : z ∉ wheelSystemA G z A₀ x 1 := fun h => wheelSystemA_no_complete h hzX1
  have hzneq : z ≠ q := fun h => wheelSystemA_no_complete hqA2 (h ▸ hzX2)
  have hqalen1 : pathLength qa ≠ 1 := by
    intro h
    have := isPathFrom_ends_adj_of_length_one hqa h
    rw [SimpleGraph.compl_adj] at this
    exact this.2 ha1x2
  have hqaNodup : (interior qa).Nodup :=
    ((List.dropLast_sublist qa.tail).trans (List.tail_sublist qa)).nodup hqa.nodup
  have hIle : (interior qa).length ≤ 2 := by
    have h1 : (interior qa).toFinset.card = (interior qa).length :=
      List.toFinset_card_of_nodup hqaNodup
    have h2 : (interior qa).toFinset ⊆ ({x 0, x 1} : Finset V) := by
      intro y hy
      rw [List.mem_toFinset] at hy
      have hy2 := hqaint y hy
      rw [hX1] at hy2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy2
      simpa using hy2
    have h3 := Finset.card_le_card h2
    have h4 : ({x 0, x 1} : Finset V).card ≤ 2 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      simp
    omega
  have hIlen : (interior qa).length = qa.length - 2 := length_interior qa
  have hqapos : 0 < qa.length := path_length_pos hqa.isPathList
  have hqale : pathLength qa ≤ 3 := by have := pathLength.eq_1 qa; omega
  have hqaeq3 : pathLength qa = 3 := by obtain ⟨k, hk⟩ := hqaodd; omega
  have hIlen2 : (interior qa).length = 2 := by have := pathLength.eq_1 qa; omega
  obtain ⟨e0, e1, he⟩ := exists_eq_pair_of_length_eq_two hIlen2
  have he0 : e0 = x 0 ∨ e0 = x 1 := by
    have := hqaint e0 (by rw [he]; simp); rw [hX1] at this; simpa using this
  have he1 : e1 = x 0 ∨ e1 = x 1 := by
    have := hqaint e1 (by rw [he]; simp); rw [hX1] at this; simpa using this
  have hene : e0 ≠ e1 := by rw [he] at hqaNodup; simpa using hqaNodup
  have hx0mem : x 0 ∈ interior qa := by
    rcases he0 with h | h
    · rw [he, ← h]; simp
    · rcases he1 with h' | h'
      · rw [he, ← h']; simp
      · exact absurd (h.trans h'.symm) hene
  have hx1mem : x 1 ∈ interior qa := by
    rcases he0 with h | h
    · rcases he1 with h' | h'
      · exact absurd (h.trans h'.symm) hene
      · rw [he, ← h']; simp
    · rw [he, ← h]; simp
  have hmemqa : ∀ y ∈ qa, y = a1 ∨ y = x 2 ∨ y ∈ wheelSystemX x 1 := by
    intro y hy
    by_cases h1 : y = a1
    · exact Or.inl h1
    by_cases h2 : y = x 2
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hqaint y ((mem_interior_iff_of_pathFrom hqa).mpr ⟨hy, h1, h2⟩)))
  have hznotqa : z ∉ qa := by
    intro hy
    rcases hmemqa z hy with h | h | h
    · exact hznotA1 (h ▸ ha1A1)
    · exact (hws.notMem_and_ne 2 ht).2 h.symm
    · exact G.irrefl (hzX1 z h)
  have hqnotqa : q ∉ qa := by
    intro hy
    rcases hmemqa q hy with h | h | h
    · exact G.irrefl (h ▸ hqa1)
    · exact hqnex2 h
    · exact G.irrefl (hqX1 q h)
  have hantihole : IsAntiholeList G (q :: z :: qa) := by
    refine isHoleList_of_path_add_two_vertices (G := Gᶜ) hqa (by omega) ?_ ?_ ?_
      hznotqa hqnotqa ?_ ?_ ?_ ?_
    · rw [SimpleGraph.compl_adj]
      exact ⟨fun h => hznotA1 (h ▸ ha1A1), wheelSystemA_no_nbr ha1A1⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hqnex2, hqx2⟩
    · rw [SimpleGraph.compl_adj]; exact ⟨hzneq, hzq⟩
    · rw [SimpleGraph.compl_adj]; intro h; exact h.2 (hws.adj 2 ht)
    · rw [SimpleGraph.compl_adj]; intro h; exact h.2 hqa1
    · intro y hy h; rw [SimpleGraph.compl_adj] at h; exact h.2 (hzX1 y (hqaint y hy))
    · intro y hy h; rw [SimpleGraph.compl_adj] at h; exact h.2 (hqX1 y (hqaint y hy))
  refine ⟨q :: z :: qa, hantihole, ?_, ?_, ?_, ?_⟩
  · rw [holeLength_cons_cons z q hqa.ne_nil, hqaeq3]
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (interior_subset hx0mem))
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (interior_subset hx1mem))
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

omit [DecidableEq V] [Fintype V] in
/-- A path from `x 0` to `x 1` through `A₀` closes via `z` to a hole of length greater than four
containing `x 0`, `x 1`, and `z`. -/
private theorem exists_long_hole_containing_X1_z [Finite V] {G : SimpleGraph V}
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) (ht : 1 ≤ t) :
    ∃ C : List V, IsHoleList G C ∧ 4 < holeLength C ∧ x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hnb0, hnb1, hA0nc⟩ := hws.start
  have hx0nex1 : x 0 ≠ x 1 := fun h => absurd (hws.inj 0 (by omega) 1 ht h) (by omega)
  have hnadj01 : ¬ G.Adj (x 0) (x 1) := by
    intro h
    refine hws.not_vertexComplete 1 le_rfl ht ?_
    intro v hv
    rw [wheelSystemX_zero, Set.mem_singleton_iff] at hv
    subst hv
    exact h.symm
  obtain ⟨P, hP, hPmem⟩ := exists_path_mem_of_interior_in hframe.connectedSet hnb0 hnb1
  have hPint : ∀ y ∈ interior P, y ∈ A₀ := by
    intro y hy
    obtain ⟨hyP, hy1, hy2⟩ := (mem_interior_iff_of_pathFrom hP).mp hy
    rcases hPmem y hyP with h | h | h
    · exact absurd h hy1
    · exact absurd h hy2
    · exact h
  have hPlen : 3 ≤ pathLength P := by
    by_contra hcon
    have hpos : 0 < P.length := path_length_pos hP.isPathList
    have hpl := pathLength.eq_1 P
    have h012 : pathLength P = 0 ∨ pathLength P = 1 ∨ pathLength P = 2 := by omega
    rcases h012 with h | h | h
    · have hlen1 : P.length = 1 := by omega
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
      have e1 : a = x 0 := by simpa using hP.head?_eq
      have e2 : a = x 1 := by simpa using hP.getLast?_eq
      exact hx0nex1 (e1 ▸ e2)
    · exact hnadj01 (isPathFrom_ends_adj_of_length_one hP h)
    · have hlen3 : P.length = 3 := by omega
      obtain ⟨b0, b1, b2, hPeq0⟩ := length_eq_three hlen3
      have e1 : b0 = x 0 := by rw [hPeq0] at hP; simpa using hP.head?_eq
      have e2 : b2 = x 1 := by rw [hPeq0] at hP; simpa using hP.getLast?_eq
      rw [e1, e2] at hPeq0
      have hP2 : IsPathFrom G [x 0, b1, x 1] (x 0) (x 1) := hPeq0 ▸ hP
      have hadj0 : G.Adj (x 0) b1 := by
        have h := path_adj_succ hP2.isPathList (i := 0) (by simp)
        simpa using h
      have hadj1 : G.Adj b1 (x 1) := by
        have h := path_adj_succ hP2.isPathList (i := 1) (by simp)
        simpa using h
      have hb1 : b1 ∈ A₀ := hPint b1 (by rw [hPeq0]; simp [interior])
      refine hA0nc b1 hb1 ?_
      intro v hv
      rcases hv with hv | hv
      · subst hv; exact hadj0.symm
      · rw [Set.mem_singleton_iff] at hv; subst hv; exact hadj1
  have hznotP : z ∉ P := by
    intro hy
    rcases hPmem z hy with h | h | h
    · exact (hws.notMem_and_ne 0 (by omega)).2 h.symm
    · exact (hws.notMem_and_ne 1 ht).2 h.symm
    · exact hframe.notMem h
  have hholeC : IsHoleList G (z :: P) :=
    isHoleList_of_path_add_vertex hP (by omega) (hws.adj 0 (by omega)) (hws.adj 1 ht) hznotP
      (fun y hy => hframe.not_adj y (hPint y hy))
  refine ⟨z :: P, hholeC, ?_, ?_, ?_, List.mem_cons_self ..⟩
  · rw [holeLength_cons z hP.ne_nil]; omega
  · exact List.mem_cons_of_mem _ (mem_of_head?_eq_some hP.head?_eq)
  · exact List.mem_cons_of_mem _ (mem_of_getLast?_eq_some hP.getLast?_eq)

omit [DecidableEq V] [Fintype V] in
/-- Common contradiction ruling out both a height-3 square and a height-4 polished diamond. -/
private theorem square_core [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} {t : ℕ} (hws : IsWheelSystem G z A₀ x t)
    (ht : 2 ≤ t) {w q : V}
    (hzw : G.Adj z w) (hwq : G.Adj w q) (hwx2 : G.Adj w (x 2))
    (hwA1 : ∀ a ∈ wheelSystemA G z A₀ x 1, ¬ G.Adj w a)
    (hqA2 : q ∈ wheelSystemA G z A₀ x 2)
    (hqb : ∃ b ∈ wheelSystemA G z A₀ x 1, G.Adj q b) :
    False := by
  classical
  have := Fintype.ofFinite V
  have hF6 : InF6 G := hG.1
  have hF5 : InF5 G := hF6.1
  have hF4 : InF4 G := hF5.1
  obtain ⟨⟨hBerge, -⟩, -⟩ := hF4
  have hqnotA1 : q ∉ wheelSystemA G z A₀ x 1 := fun h => hwA1 q h hwq
  obtain ⟨hqX1, hqx2⟩ :=
    vertexComplete_wheelSystemX_one_and_not_adj_x2 hframe hws hqA2 hqnotA1 hqb
  obtain ⟨Q, hQ, hQmem, hP', hP'odd, hP'len⟩ :=
    exists_odd_path_via_A1 hBerge hframe hws ht hzw hwq hwx2 hwA1 hqA2 hqb hqx2
  obtain ⟨a1, ha1A1, hqa1, ha1x2, qa, hqa, hqaodd, hqaint⟩ :=
    exists_antipath_from_A1_to_x2 hF5 hws ht hqA2 hqX1 hQ hQmem hP' hP'odd hP'len
  obtain ⟨D, hD, hDlen, hx0D, hx1D, hzD⟩ :=
    exists_six_antihole_of_antipath hws ht hqA2 hqX1 hqx2 ha1A1 hqa1 ha1x2 hqa hqaodd hqaint
  obtain ⟨C, hC, hClen, hx0C, hx1C, hzC⟩ :=
    exists_long_hole_containing_X1_z hframe hws (by omega)
  have hmeet := ncard_hole_inter_antihole_le_two G hF6 C D hC hClen hD (by rw [hDlen]; omega)
  have hsub3 : ({x 0, x 1, z} : Set V) ⊆ ({v : V | v ∈ C} ∩ {v : V | v ∈ D}) := by
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨hx0C, hx0D⟩
    · exact ⟨hx1C, hx1D⟩
    · exact ⟨hzC, hzD⟩
  have hx0nex1 : x 0 ≠ x 1 := fun h => absurd (hws.inj 0 (by omega) 1 (by omega) h) (by omega)
  have hcard3 : ({x 0, x 1, z} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨x 0, x 1, z, hx0nex1,
      (hws.notMem_and_ne 0 (by omega)).2, (hws.notMem_and_ne 1 (by omega)).2, rfl⟩
  have := Set.ncard_le_ncard hsub3 (Set.toFinite _)
  omega

omit [DecidableEq V] [Fintype V] in
/-- A `Y`-diamond of height three yields a wheel with hub `Y ∪ {x 3}` and shows `z` is
`Y`-complete. -/
private theorem wheel_of_height_three_yDiamond [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} (hframe : IsFrame G z A₀) {Y : Set V} {x : ℕ → V}
    (hdia : IsYDiamond G z A₀ x 3 Y) :
    VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C (Y ∪ {x 3}) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hws, -, hYanti', ⟨hzY, hxY⟩, hVC, hnVC, -, hx3X1, hx3A1⟩ := hdia
  have h32 : (3 : ℕ) - 2 = 1 := rfl
  rw [h32] at hx3X1 hx3A1
  have hws2 : IsWheelSystem G z A₀ x 2 := wheelSystem_truncate hws (by omega) (by omega)
  have hx3notY : x 3 ∉ Y := hxY 3 le_rfl
  have hadj30 : G.Adj (x 3) (x 0) := hx3X1 (x 0) (self_mem_wheelSystemX x (by omega))
  have hadj31 : G.Adj (x 3) (x 1) := hx3X1 (x 1) (self_mem_wheelSystemX x (by omega))
  have hnadj32 : ¬ G.Adj (x 3) (x 2) := by
    intro h
    refine hws.not_vertexComplete 3 (by omega) (by omega) ?_
    intro v hv
    rw [mem_wheelSystemX] at hv
    obtain ⟨j, hj, rfl⟩ := hv
    interval_cases j
    · exact hadj30
    · exact hadj31
    · exact h
  have hanti : AnticonnectedSet G (Y ∪ {x 3}) := by
    obtain ⟨y, hyY, hnadj⟩ : ∃ y ∈ Y, ¬ G.Adj (x 3) y := by
      by_contra hcon
      push Not at hcon
      exact hnVC (fun y hy => hcon y hy)
    refine connectedSet_union_singleton (G := Gᶜ) hYanti' ?_
    refine ⟨y, hyY, ?_⟩
    rw [SimpleGraph.compl_adj]
    exact ⟨fun h => hx3notY (h ▸ hyY), hnadj⟩
  have hsub : ∀ y ∈ Y ∪ {x 3}, y ≠ z ∧ y ≠ x 0 ∧ y ≠ x 1 ∧ y ≠ x 2 := by
    intro y hy
    rcases hy with hy | hy
    · exact ⟨fun h => hzY (h ▸ hy), fun h => hxY 0 (by omega) (h ▸ hy),
        fun h => hxY 1 (by omega) (h ▸ hy), fun h => hxY 2 (by omega) (h ▸ hy)⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨(hws.notMem_and_ne 3 (by omega)).2, ?_, ?_, ?_⟩
      · intro h; exact absurd (hws.inj 3 (by omega) 0 (by omega) h) (by omega)
      · intro h; exact absurd (hws.inj 3 (by omega) 1 (by omega) h) (by omega)
      · intro h; exact absurd (hws.inj 3 (by omega) 2 (by omega) h) (by omega)
  have hc0 : VertexComplete G (x 0) (Y ∪ {x 3}) := by
    intro y hy
    rcases hy with hy | hy
    · exact hVC 0 (by omega) y hy
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact hadj30.symm
  have hc1 : VertexComplete G (x 1) (Y ∪ {x 3}) := by
    intro y hy
    rcases hy with hy | hy
    · exact hVC 1 (by omega) y hy
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact hadj31.symm
  have hc2 : ¬ VertexComplete G (x 2) (Y ∪ {x 3}) := fun hcon =>
    hnadj32 (hcon (x 3) (Or.inr rfl)).symm
  have hnb : ∀ y ∈ Y ∪ {x 3}, ¬ G.Adj y (x 2) →
      (∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) ∧ G.Adj y z := by
    intro y hy hnadj
    rcases hy with hy | hy
    · exact absurd (hVC 2 (by omega) y hy).symm hnadj
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hx3A1, (hws.adj 3 (by omega)).symm⟩
  obtain ⟨hzc, C, hC, -, -, -, -⟩ :=
    exists_wheel_of_heightTwo G hG z A₀ hframe x hws2 (Y ∪ {x 3})
      hsub hanti hc0 hc1 hc2 hnb
  exact ⟨fun y hy => hzc y (Or.inl hy), C, hC⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `Y` be a nonempty anticonnected set
avoiding `A₀ ∪ {z}`. There is no `Y`-square of height three and no polished `Y`-diamond of height
four. If `x₀, …, x₃` is a `Y`-diamond of height three, then `z` is `Y`-complete and there is a wheel
with hub `Y ∪ {x₃}`. This is statement 20.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem no_low_ySquare_and_wheel_of_low_yDiamond [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (Y : Set V) :
    (¬ ∃ x : ℕ → V, IsYSquare G z A₀ x 3 Y) ∧
    (¬ ∃ x : ℕ → V, IsPolishedYDiamond G z A₀ x 4 Y) ∧
    (∀ x : ℕ → V, IsYDiamond G z A₀ x 3 Y →
      VertexComplete G z Y ∧ ∃ C : List V, IsWheel G C (Y ∪ {x 3})) := by
  classical
  have := Fintype.ofFinite V
  refine ⟨?_, ?_, fun _ hdia => wheel_of_height_three_yDiamond hG hframe hdia⟩
  · -- No `Y`-square has height three.
    rintro ⟨x, hws, -, -, -, -, -, -, hadj32, hnoA1, a, haA2, haw, b, hbA1, hab⟩
    have h21 : (3 : ℕ) - 1 = 2 := rfl
    have h22 : (3 : ℕ) - 2 = 1 := rfl
    rw [h22] at hnoA1 hbA1
    rw [h21] at haA2 hadj32
    exact square_core hG hframe hws (by omega) (hws.adj 3 (by omega))
      haw.symm hadj32 hnoA1 haA2 ⟨b, hbA1, hab⟩
  · -- No polished `Y`-diamond has height four.
    rintro ⟨x, ⟨hws, -, -, -, -, -, -, hx4X2, -⟩, -, -, hnoA1, -,
      a, haA2, haw, -, b, hbA1, hab⟩
    have h42 : (4 : ℕ) - 2 = 2 := rfl
    have h43 : (4 : ℕ) - 3 = 1 := rfl
    rw [h43] at hnoA1 hbA1
    rw [h42] at haA2 hx4X2
    exact square_core hG hframe hws (by omega) (hws.adj 4 (by omega))
      haw.symm (hx4X2 (x 2) (self_mem_wheelSystemX x (by omega)))
      hnoA1 haA2 ⟨b, hbA1, hab⟩

end PaperLib.PerfectGraph
