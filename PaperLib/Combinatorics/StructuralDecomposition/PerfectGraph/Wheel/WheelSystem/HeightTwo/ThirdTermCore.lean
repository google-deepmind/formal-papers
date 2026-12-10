/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.ReflectionAntihole
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.RousselRubio.TriangleReflection
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.HoleAntiholeMeet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermLeap
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Two steps for the third term

This file isolates the two parts of the step on the third term that are not symmetry or direct uses
of earlier steps. The first uses a reflection of a triangle to force an edge `x₀f`. The second
combines a wheel and a leap to reach a contradiction.

## Main results

* `adj_first_term_of_reflection`: `x₀` is adjacent to `f`
* `false_of_third_term_adj_first`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Rules out a reflection of `{z, x 2, x 0}` into `A ∪ {x 1}` by showing its six-antihole meets the
hole `z :: P` in `{z, x 0, x 1}`. -/
private theorem false_of_reflection_meets_rim [Finite V] {G : SimpleGraph V} (hF6 : InF6 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {A : Set V} (hAA1 : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hzA : ∀ a ∈ A, ¬ G.Adj z a) (hznotA : z ∉ A)
    {a₀ a₁ a₂ b₀ b₁ b₂ : V} (hTeq : ({z, x 2, x 0} : Set V) = {a₀, a₁, a₂})
    (hBsub : ({b₀, b₁, b₂} : Set V) ⊆ A ∪ {x 1})
    (hreff : IsReflectionOfTriangle G a₀ a₁ a₂ b₀ b₁ b₂) : False := by
  have := Fintype.ofFinite V
  classical
  have hzx : ∀ i ≤ 2, G.Adj z (x i) := hws.adj
  have hxne : ∀ i ≤ 2, x i ≠ z := fun i hi => (hws.notMem_and_ne i hi).2
  have hxij : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := fun i hi j hj hij he =>
    hij (hws.inj i hi j hj he)
  have ⟨_, _, _, hbij⟩ := hreff
  let D : List V := [a₀, b₁, a₂, b₀, a₁, b₂]
  have hD : IsAntiholeList G D := isAntiholeList_of_reflection hreff
  have hzFirst : z ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp
  have hx0First : x 0 ∈ ({a₀, a₁, a₂} : Set V) := by rw [← hTeq]; simp
  have firstMemD : ∀ w ∈ ({a₀, a₁, a₂} : Set V), w ∈ D := by
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp [D]
  have secondMemD : ∀ w ∈ ({b₀, b₁, b₂} : Set V), w ∈ D := by
    intro w hw; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp [D]
  obtain ⟨bz, hbzB, hzbz⟩ : ∃ bz ∈ ({b₀, b₁, b₂} : Set V), G.Adj z bz := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzFirst
    rcases hzFirst with h | h | h
    · exact ⟨b₀, by simp, h ▸ (hbij a₀ (by simp) b₀ (by simp)).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨b₁, by simp, h ▸ (hbij a₁ (by simp) b₁ (by simp)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨b₂, by simp, h ▸ (hbij a₂ (by simp) b₂ (by simp)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hbz1 : bz = x 1 := by
    rcases hBsub hbzB with hbzA | hbz1
    · exact absurd hzbz (hzA bz hbzA)
    · exact Set.mem_singleton_iff.mp hbz1
  have hx1D : x 1 ∈ D := hbz1 ▸ secondMemD bz hbzB
  have hznotP : z ∉ P := by
    intro hzP
    by_cases hz0 : z = x 0
    · exact hxne 0 (by omega) hz0.symm
    by_cases hz1 : z = x 1
    · exact hxne 1 (by omega) hz1.symm
    exact hznotA (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hzP, hz0, hz1⟩))
  have hC : IsHoleList G (z :: P) :=
    isHoleList_of_path_add_vertex hP (by rw [pathLength]; omega)
      (hzx 0 (by omega)) (hzx 1 (by omega)) hznotP (fun w hw => hzA w (hPint w hw))
  have hPfour : 4 ≤ P.length := by
    by_contra hnot
    have hlen : P.length = 3 := by omega
    have h0 : P[0]'(by omega) = x 0 := getElem_zero_of_head? hP.2.1 (by omega)
    have hlast : P[P.length - 1]'(by omega) = x 1 := getElem_last_of_getLast? hP.2.2 (by omega)
    have h01 := path_adj_succ hP.1 (i := 0) (by omega)
    have h12 := path_adj_succ hP.1 (i := 1) (by omega)
    rw [h0] at h01
    have hlast2 : P[2]'(by omega) = x 1 := by simpa only [hlen] using hlast
    rw [hlast2] at h12
    have hmA := hPint (P[1]'(by omega))
      (getElem_mem_interior hP.1 (by omega) (by omega) (by omega))
    refine not_vertexComplete_of_mem_wheelSystemA (P[1]'(by omega)) (hAA1 hmA) ?_
    rw [wheelSystemX_one_eq_pair]
    rintro w (rfl | rfl)
    · exact h01.symm
    · exact h12
  have hClong : 4 < holeLength (z :: P) := by
    simp only [holeLength, List.length_cons]; omega
  have hDlong : 4 < holeLength D := by simp [D, holeLength]
  have hncard := ncard_hole_inter_antihole_le_two G hF6 (z :: P) D hC hClong hD hDlong
  have hsub : ({z, x 0, x 1} : Set V) ⊆ {w : V | w ∈ z :: P} ∩ {w : V | w ∈ D} := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨List.mem_cons_self, firstMemD _ hzFirst⟩
    · exact ⟨List.mem_cons_of_mem z (mem_of_head?_eq_some hP.2.1), firstMemD (x 0) hx0First⟩
    · exact ⟨List.mem_cons_of_mem z (mem_of_getLast?_eq_some hP.2.2), hx1D⟩
  have hthree : ({z, x 0, x 1} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨z, x 0, x 1, (hxne 0 (by omega)).symm, (hxne 1 (by omega)).symm,
      hxij 0 (by omega) 1 (by omega) (by omega), rfl⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

omit [DecidableEq V] [Fintype V] in
/-- The set `A ∪ {x 1}` catches the triangle `{z, x 2, x 0}` when `x 2` is adjacent to `x 0` and
has a neighbour `f` in `A`. -/
private theorem catches_z_x2_x0 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {Y : Set V} {y : V} {A : Set V}
    (hA : IsGoodSet G z A₀ x Y y A) {f : V} (hfA : f ∈ A) (hfadj : G.Adj (x 2) f)
    (hx20 : G.Adj (x 2) (x 0)) (hznotA : z ∉ A) (hxiA : ∀ i ≤ 2, x i ∉ A) :
    IsTriangle G ({z, x 2, x 0} : Set V) ∧ Catches G (A ∪ {x 1}) ({z, x 2, x 0} : Set V) := by
  have := Fintype.ofFinite V
  classical
  have ⟨_, hAconn, hA0, hA1, _, _, _⟩ := hA
  have hzx : ∀ i ≤ 2, G.Adj z (x i) := hws.adj
  have hxne : ∀ i ≤ 2, x i ≠ z := fun i hi => (hws.notMem_and_ne i hi).2
  have hxij : ∀ i ≤ 2, ∀ j ≤ 2, i ≠ j → x i ≠ x j := fun i hi j hj hij he =>
    hij (hws.inj i hi j hj he)
  let T : Set V := {z, x 2, x 0}
  let F : Set V := A ∪ {x 1}
  have htri : IsTriangle G T := by
    refine ⟨Set.ncard_eq_three.mpr ⟨z, x 2, x 0, (hxne 2 (by omega)).symm, (hxne 0 (by omega)).symm,
      hxij 2 (by omega) 0 (by omega) (by omega), rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hzx 2 (by omega)
    · exact hzx 0 (by omega)
    · exact (hzx 2 (by omega)).symm
    · exact (huv rfl).elim
    · exact hx20
    · exact (hzx 0 (by omega)).symm
    · exact hx20.symm
    · exact (huv rfl).elim
  have hFsub : F ⊆ Tᶜ := by
    rintro g (hgA | hg1) hgT
    · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hgT
      rcases hgT with h | h | h
      · exact hznotA (h ▸ hgA)
      · exact hxiA 2 (by omega) (h ▸ hgA)
      · exact hxiA 0 (by omega) (h ▸ hgA)
    · rw [Set.mem_singleton_iff] at hg1; subst g
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hgT
      rcases hgT with h | h | h
      · exact hxne 1 (by omega) h
      · exact hxij 1 (by omega) 2 (by omega) (by omega) h
      · exact hxij 1 (by omega) 0 (by omega) (by omega) h
  refine ⟨htri, htri, connectedSet_union_singleton hAconn hA1, Set.disjoint_left.mpr hFsub, ?_⟩
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact ⟨x 1, Or.inr rfl, hzx 1 (by omega)⟩
  · exact ⟨f, Or.inl hfA, hfadj⟩
  · obtain ⟨a, haA, h0a⟩ := hA0
    exact ⟨a, Or.inl haA, h0a⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system, and let `A` be a good set for `y`. Let
`P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices, and let `f` be the
only neighbour of `x₂` in `A`. If `x₂` is adjacent to `x₀`, then `x₀` is adjacent to `f`. -/
theorem adj_first_term_of_reflection [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (y : V) (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (f : V) (hfA : f ∈ A) (hfadj : G.Adj (x 2) f)
    (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    (hx20 : G.Adj (x 2) (x 0)) :
    G.Adj (x 0) f := by
  have := Fintype.ofFinite V
  classical
  have ⟨hF6, _⟩ := hG
  have ⟨hAA1, _, _, _, _, _, _⟩ := id hA
  have hzx : ∀ i ≤ 2, G.Adj z (x i) := hws.adj
  have hzA : ∀ a ∈ A, ¬ G.Adj z a := fun a ha => wheelSystemA_no_z a (hAA1 ha)
  have hznotA : z ∉ A := by
    intro hzAmem
    refine not_vertexComplete_of_mem_wheelSystemA z (hAA1 hzAmem) ?_
    rw [wheelSystemX_one_eq_pair]
    rintro w (rfl | rfl)
    · exact hzx 0 (by omega)
    · exact hzx 1 (by omega)
  have hxiA : ∀ i ≤ 2, x i ∉ A := fun i hi hmem => hzA (x i) hmem (hzx i hi)
  have hx21 : ¬ G.Adj (x 2) (x 1) := by
    intro hx21
    refine hws.not_vertexComplete 2 (by omega) (by omega) ?_
    rw [show 2 - 1 = 1 by omega, wheelSystemX_one_eq_pair]
    rintro w (rfl | rfl)
    · exact hx20
    · exact hx21
  by_contra h0f
  let T : Set V := {z, x 2, x 0}
  let F : Set V := A ∪ {x 1}
  obtain ⟨htri, hcatch⟩ := catches_z_x2_x0 hws hA hfA hfadj hx20 hznotA hxiA
  have hnoTwo : ¬ ∃ g ∈ F, 2 ≤ (G.neighborSet g ∩ T).ncard := by
    rintro ⟨g, hgF, hcard⟩
    have hsubsingle : (G.neighborSet g ∩ T).Subsingleton := by
      intro u hu v hv
      rcases hgF with hgA | hg1
      · have hzu : u ≠ z := fun h => hzA g hgA (h ▸ hu.1).symm
        have hzv : v ≠ z := fun h => hzA g hgA (h ▸ hv.1).symm
        have hu' : u = x 2 ∨ u = x 0 :=
          (by simpa [T] using hu.2 : u = z ∨ u = x 2 ∨ u = x 0).resolve_left hzu
        have hv' : v = x 2 ∨ v = x 0 :=
          (by simpa [T] using hv.2 : v = z ∨ v = x 2 ∨ v = x 0).resolve_left hzv
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · rfl
        · exact absurd ((hfuniq g hgA hu.1.symm) ▸ hv.1.symm) h0f
        · exact absurd ((hfuniq g hgA hv.1.symm) ▸ hu.1.symm) h0f
        · rfl
      · rw [Set.mem_singleton_iff] at hg1; subst g
        have hu' : u = z := by
          rcases (by simpa [T] using hu.2 : u = z ∨ u = x 2 ∨ u = x 0) with h | h | h
          · exact h
          · exact absurd (h ▸ hu.1) (fun e => hx21 e.symm)
          · exact absurd (h ▸ hu.1) (fun e => x0_not_adj_x1 hws e.symm)
        have hv' : v = z := by
          rcases (by simpa [T] using hv.2 : v = z ∨ v = x 2 ∨ v = x 0) with h | h | h
          · exact h
          · exact absurd (h ▸ hv.1) (fun e => hx21 e.symm)
          · exact absurd (h ▸ hv.1) (fun e => x0_not_adj_x1 hws e.symm)
        exact hu'.trans hv'.symm
    have hle : (G.neighborSet g ∩ T).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr hsubsingle
    omega
  rcases reflection_or_two_neighbours_of_catches G hG T htri F hcatch with href | htwo
  · obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, hTeq, hBsub, hreff⟩ := href
    exact false_of_reflection_meets_rim hF6 hws hAA1 hP hPint hPlen hzA hznotA hTeq hBsub hreff
  · exact hnoTwo htwo

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. Suppose the conclusion of the theorem
fails for `Y`. Let `P` be a path from `x₀` to `x₁` with interior in `A` and at least three vertices,
such that `x₂` is `Y₀`-complete or `z-P` is the rim of a wheel with hub `Y₀` with two `Y₀`-complete
interior vertices. Let `f ∉ P` be the only neighbour of `x₂` in `A`, with `A \ {f}` connected.
Suppose `x₂` is adjacent to `x₀` and `y` but not to `x₁`, `x₀` is adjacent to `f` but `x₁` is not,
and `x₂` is not `Y₀`-complete. Then we get a contradiction. -/
theorem false_of_third_term_adj_first [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z : V) (A₀ :
    Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    (P : List V) (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    (f : V) (hfA : f ∈ A) (hfC : f ∉ P)
    (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    (hx21 : ¬ G.Adj (x 2) (x 1))
    (h0f : G.Adj (x 0) f)
    (h2y : G.Adj (x 2) y) (h2Y0 : ¬ VertexComplete G (x 2) (Y \ {y})) :
    False :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  false_of_third_term_adj_first_and_y G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
    hAmin hcex P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq hx21
    h0f h2y h2Y0

end PaperLib.PerfectGraph
