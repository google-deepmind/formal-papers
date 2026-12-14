/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Hyperprism.FromEvenPrism
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# A long path of a prism is a banister

Take a prism in which one path has length at least three. Use that path as the banister. The other
two paths are the two rungs of a single step, and their interiors form the middle set of the strip.
This file shows that this gives a staircase. It is used when a long odd prism is turned into a
staircase.

## Main results

* `exists_isStaircase_of_formPrism`: the staircase

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The left end-class `{a i, a j}` of the strip formed from prism rungs `i` and `j`. -/
private def stripA (a : Fin 3 → V) (i j : Fin 3) : Set V := {a i, a j}

/-- The right end-class `{b i, b j}` of the strip formed from prism rungs `i` and `j`. -/
private def stripB (b : Fin 3 → V) (i j : Fin 3) : Set V := {b i, b j}

/-- The middle class of the strip formed from prism rungs `i` and `j`, consisting of their
interior vertices. -/
private def stripC (a b : Fin 3 → V) (R : Fin 3 → List V) (i j : Fin 3) : Set V :=
  ({x : V | x ∈ R i} ∪ {x : V | x ∈ R j}) \ (stripA a i j ∪ stripB b i j)

private theorem partition_pair {x y : V} {X Y : Set V}
    (hunion : X ∪ Y = ({x, y} : Set V)) (hdisj : Disjoint X Y)
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    (x ∈ X ∧ y ∈ Y) ∨ (y ∈ X ∧ x ∈ Y) := by
  have hx : x ∈ X ∨ x ∈ Y := by
    have : x ∈ X ∪ Y := by rw [hunion]; simp
    exact this
  have hy : y ∈ X ∨ y ∈ Y := by
    have : y ∈ X ∪ Y := by rw [hunion]; simp
    exact this
  rcases hx with hxX | hxY <;> rcases hy with hyX | hyY
  · obtain ⟨z, hzY⟩ := hY
    have hz : z = x ∨ z = y := by
      have : z ∈ ({x, y} : Set V) := by rw [← hunion]; exact Or.inr hzY
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    rcases hz with rfl | rfl
    · exact False.elim (Set.disjoint_left.mp hdisj hxX hzY)
    · exact False.elim (Set.disjoint_left.mp hdisj hyX hzY)
  · exact Or.inl ⟨hxX, hyY⟩
  · exact Or.inr ⟨hyX, hxY⟩
  · obtain ⟨z, hzX⟩ := hX
    have hz : z = x ∨ z = y := by
      have : z ∈ ({x, y} : Set V) := by rw [← hunion]; exact Or.inl hzX
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
    rcases hz with rfl | rfl
    · exact False.elim (Set.disjoint_left.mp hdisj hzX hxY)
    · exact False.elim (Set.disjoint_left.mp hdisj hzX hyY)

private theorem rung_first {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    IsRungOfStrip G (stripA a i j) (stripC a b R i j) (stripB b i j)
      (a i) (R i) (b i) := by
  have hpath := formPrism_path h i
  have hdisj := formPrism_disjoint h hij
  refine ⟨hpath, by simp [stripA], by simp [stripB], ?_, ?_, ?_⟩
  · intro w hw hwA
    simp only [stripA, Set.mem_insert_iff, Set.mem_singleton_iff] at hwA
    rcases hwA with hwi | hwj
    · exact hwi
    · exfalso
      subst w
      exact hdisj (a j) hw
        (isPathFrom_ends_mem (formPrism_path h j)).1
  · intro w hw hwB
    simp only [stripB, Set.mem_insert_iff, Set.mem_singleton_iff] at hwB
    rcases hwB with hwi | hwj
    · exact hwi
    · exfalso
      subst w
      exact hdisj (b j) hw
        (isPathFrom_ends_mem (formPrism_path h j)).2
  · intro w hwint
    have hwdata := (mem_interior_iff_of_pathFrom hpath).mp hwint
    refine ⟨Or.inl hwdata.1, ?_⟩
    rintro (hwA | hwB)
    · simp only [stripA, Set.mem_insert_iff, Set.mem_singleton_iff] at hwA
      rcases hwA with hwi | hwj
      · exact hwdata.2.1 hwi
      · subst w
        exact hdisj (a j) hwdata.1
          (isPathFrom_ends_mem (formPrism_path h j)).1
    · simp only [stripB, Set.mem_insert_iff, Set.mem_singleton_iff] at hwB
      rcases hwB with hwi | hwj
      · exact hwdata.2.2 hwi
      · subst w
        exact hdisj (b j) hwdata.1
          (isPathFrom_ends_mem (formPrism_path h j)).2

private theorem rung_second {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    IsRungOfStrip G (stripA a i j) (stripC a b R i j) (stripB b i j)
      (a j) (R j) (b j) := by
  simpa [stripA, stripB, stripC, Set.pair_comm, Set.union_comm] using
    (rung_first h hij.symm)

private theorem prism_step {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    IsStep G (stripA a i j) (stripC a b R i j) (stripB b i j)
      (a i) (R i) (b i) (a j) (R j) (b j) := by
  exact ⟨rung_first h hij, rung_second h hij,
    formPrism_disjoint h hij,
    formPrism_cross h hij⟩

private theorem prism_step_reverse {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    IsStep G (stripA a i j) (stripC a b R i j) (stripB b i j)
      (a j) (R j) (b j) (a i) (R i) (b i) := by
  refine ⟨rung_second h hij, rung_first h hij,
    formPrism_disjoint h hij.symm, ?_⟩
  intro u hu v hv
  rw [SimpleGraph.adj_comm,
    formPrism_cross h hij v hv u hu]
  tauto

private theorem mem_one_of_strip_paths {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} {x : V}
    (hx : x ∈ stripA a i j ∪ stripB b i j ∪ stripC a b R i j) :
    x ∈ R i ∨ x ∈ R j := by
  rcases hx with (hxA | hxB) | hxC
  · simp only [stripA, Set.mem_insert_iff, Set.mem_singleton_iff] at hxA
    rcases hxA with rfl | rfl
    · exact Or.inl (isPathFrom_ends_mem
        (formPrism_path h i)).1
    · exact Or.inr (isPathFrom_ends_mem
        (formPrism_path h j)).1
  · simp only [stripB, Set.mem_insert_iff, Set.mem_singleton_iff] at hxB
    rcases hxB with rfl | rfl
    · exact Or.inl (isPathFrom_ends_mem
        (formPrism_path h i)).2
    · exact Or.inr (isPathFrom_ends_mem
        (formPrism_path h j)).2
  · exact hxC.1

/-- The two end-classes `stripA` and `stripB` of a prism strip are disjoint. -/
private theorem disjoint_stripA_stripB {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} :
    Disjoint (stripA a i j) (stripB b i j) := by
  obtain ⟨-, -, hdisj, -⟩ := h
  refine Set.disjoint_left.mpr ?_
  intro x hxA hxB
  simp only [stripA, stripB, Set.mem_insert_iff, Set.mem_singleton_iff] at hxA hxB
  rcases hxA with rfl | rfl <;> rcases hxB with hbi | hbj
  · exact hdisj i i hbi
  · exact hdisj i j hbj
  · exact hdisj j i hbi
  · exact hdisj j j hbj

private theorem stepConnected_of_two_prism_paths
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j) :
    StepConnected G (stripA a i j) (stripC a b R i j) (stripB b i j) := by
  have hstep := prism_step h hij
  have hstep' := prism_step_reverse h hij
  have hAB : Disjoint (stripA a i j) (stripB b i j) := disjoint_stripA_stripB h
  have hAC : Disjoint (stripA a i j) (stripC a b R i j) := by
    refine Set.disjoint_left.mpr ?_
    exact fun _ hxA hxC => hxC.2 (Or.inl hxA)
  have hBC : Disjoint (stripB b i j) (stripC a b R i j) := by
    refine Set.disjoint_left.mpr ?_
    exact fun _ hxB hxC => hxC.2 (Or.inr hxB)
  refine ⟨⟨hAB, hAC, hBC⟩, ⟨⟨a i, by simp [stripA]⟩, ⟨b i, by simp [stripB]⟩⟩,
    ?_, ?_, ?_⟩
  · intro v hv
    rcases mem_one_of_strip_paths h hv with hvi | hvj
    · exact ⟨a i, R i, b i, rung_first h hij, hvi⟩
    · exact ⟨a j, R j, b j, rung_second h hij, hvj⟩
  · intro v hv
    refine ⟨a i, R i, b i, a j, R j, b j, hstep, ?_⟩
    exact mem_one_of_strip_paths h hv
  · intro X Y hXY hdisj hX hY
    rcases hXY with hA | hB
    · rcases partition_pair hA hdisj hX hY with hp | hp
      · exact ⟨a i, R i, b i, a j, R j, b j, hstep,
          Or.inl hp.1, Or.inl hp.2⟩
      · exact ⟨a j, R j, b j, a i, R i, b i, hstep',
          Or.inl hp.1, Or.inl hp.2⟩
    · rcases partition_pair hB hdisj hX hY with hp | hp
      · exact ⟨a i, R i, b i, a j, R j, b j, hstep,
          Or.inr hp.1, Or.inr hp.2⟩
      · exact ⟨a j, R j, b j, a i, R i, b i, hstep',
          Or.inr hp.1, Or.inr hp.2⟩

private theorem left_adj_iff {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j)
    {y : V} (hy : y ∈ R j) : G.Adj (a i) y ↔ y = a j := by
  obtain ⟨-, -, hdisj, -⟩ := id h
  have hai : a i ∈ R i :=
    (isPathFrom_ends_mem (formPrism_path h i)).1
  simpa [hdisj i i] using
    (formPrism_cross h hij (a i) hai y hy)

private theorem right_adj_iff {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2)) {i j : Fin 3} (hij : i ≠ j)
    {y : V} (hy : y ∈ R j) : G.Adj (b i) y ↔ y = b j := by
  obtain ⟨-, -, hdisj, -⟩ := id h
  have hbi : b i ∈ R i :=
    (isPathFrom_ends_mem (formPrism_path h i)).2
  simpa [hdisj i i, (hdisj i i).symm] using
    (formPrism_cross h hij (b i) hbi y hy)

private theorem isBanister_of_third_prism_path
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2))
    {k i j : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) :
    IsBanister G (stripA a i j) (stripC a b R i j) (stripB b i j)
      (a k) (R k) (b k) := by
  have hpath := formPrism_path h k
  have hmemA : a k ∈ R k := (isPathFrom_ends_mem hpath).1
  have hmemB : b k ∈ R k := (isPathFrom_ends_mem hpath).2
  have hout : ∀ v ∈ R k,
      v ∉ stripA a i j ∪ stripB b i j ∪ stripC a b R i j := by
    intro v hv hvS
    rcases mem_one_of_strip_paths h hvS with hvi | hvj
    · exact formPrism_disjoint h hki v hv hvi
    · exact formPrism_disjoint h hkj v hv hvj
  have hA_not_BC : ∀ y,
      y ∈ stripB b i j ∪ stripC a b R i j → y ∉ stripA a i j := by
    intro y hy hyA
    rcases hy with hyB | hyC
    · exact Set.disjoint_left.mp (disjoint_stripA_stripB h) hyA hyB
    · exact hyC.2 (Or.inl hyA)
  have hB_not_AC : ∀ y,
      y ∈ stripA a i j ∪ stripC a b R i j → y ∉ stripB b i j := by
    intro y hy hyB
    rcases hy with hyA | hyC
    · exact hA_not_BC y (Or.inl hyB) hyA
    · exact hyC.2 (Or.inr hyB)
  refine ⟨hpath, hout, ?_, ?_, ?_⟩
  · refine ⟨hout (a k) hmemA, ?_, ?_⟩
    · intro y hyA
      simp only [stripA, Set.mem_insert_iff, Set.mem_singleton_iff] at hyA
      rcases hyA with rfl | rfl
      · exact h.1 k i hki
      · exact h.1 k j hkj
    · intro y hyBC hadj
      have hyS : y ∈ stripA a i j ∪ stripB b i j ∪ stripC a b R i j := by
        rcases hyBC with hyB | hyC
        · exact Or.inl (Or.inr hyB)
        · exact Or.inr hyC
      rcases mem_one_of_strip_paths h hyS with hyi | hyj
      · exact hA_not_BC y hyBC (by
          simp only [stripA, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inl ((left_adj_iff h hki hyi).mp hadj))
      · exact hA_not_BC y hyBC (by
          simp only [stripA, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inr ((left_adj_iff h hkj hyj).mp hadj))
  · refine ⟨hout (b k) hmemB, ?_, ?_⟩
    · intro y hyB
      simp only [stripB, Set.mem_insert_iff, Set.mem_singleton_iff] at hyB
      rcases hyB with rfl | rfl
      · exact h.2.1 k i hki
      · exact h.2.1 k j hkj
    · intro y hyAC hadj
      have hyS : y ∈ stripA a i j ∪ stripB b i j ∪ stripC a b R i j := by
        rcases hyAC with hyA | hyC
        · exact Or.inl (Or.inl hyA)
        · exact Or.inr hyC
      rcases mem_one_of_strip_paths h hyS with hyi | hyj
      · exact hB_not_AC y hyAC (by
          simp only [stripB, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inl ((right_adj_iff h hki hyi).mp hadj))
      · exact hB_not_AC y hyAC (by
          simp only [stripB, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact Or.inr ((right_adj_iff h hkj hyj).mp hadj))
  · intro u hu v hvS hadj
    have hudata := (mem_interior_iff_of_pathFrom hpath).mp hu
    rcases mem_one_of_strip_paths h hvS with hvi | hvj
    · rcases (formPrism_cross h hki u hudata.1 v hvi).mp hadj with
        hc | hc
      · exact hudata.2.1 hc.1
      · exact hudata.2.2 hc.1
    · rcases (formPrism_cross h hkj u hudata.1 v hvj).mp hadj with
        hc | hc
      · exact hudata.2.1 hc.1
      · exact hudata.2.2 hc.1

/-- Choosing one arm of a prism as a banister and the other two as a step gives a staircase,
provided the chosen arm has length at least three. -/
private theorem isStaircase_of_formPrism
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2))
    {k i j : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (hlen : 3 ≤ pathLength (R k)) :
    IsStaircase G (stripA a i j) (stripC a b R i j) (stripB b i j)
      (a k) (R k) (b k) := by
  exact ⟨stepConnected_of_two_prism_paths h hij,
    isBanister_of_third_prism_path h hki hkj, hlen⟩

/-- If `R 0, R 1, R 2` form a prism with triangles `a` and `b`, and `R k` has length at least three,
then for some strip `(A, C, B)` the path `R k` from `a k` to `b k` is a staircase banister. -/
theorem exists_isStaircase_of_formPrism
    {a b : Fin 3 → V} {R : Fin 3 → List V}
    (h : FormPrism G a b (R 0) (R 1) (R 2))
    {k i j : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    (hlen : 3 ≤ pathLength (R k)) :
    ∃ A C B : Set V, IsStaircase G A C B (a k) (R k) (b k) :=
  ⟨stripA a i j, stripC a b R i j, stripB b i j,
    isStaircase_of_formPrism h hki hkj hij hlen⟩

end PaperLib.PerfectGraph
