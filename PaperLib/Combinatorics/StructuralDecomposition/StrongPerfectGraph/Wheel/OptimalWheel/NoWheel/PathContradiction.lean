/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.KiteTail
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.ClosingSteps
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.MinimalPath
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.NotBothNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SecondVertexMissesMiddle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.OptimalWheel.NoWheel.SecondVertexMissesRim
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The path from `z` gives a contradiction

Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel. Suppose
the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and `c₁-c₂-c₃` of
consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w` other than `z,
x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not `Y`-complete.
Suppose `y` is not adjacent to both `x₀` and `x₁`. This file derives a contradiction. First `y` has
no other rim neighbour. Then the short path case is excluded, one of `x₀, x₁` misses the interior of
`T`, and the closing argument builds an odd wheel.

## Main results

* `false_of_tail_path`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-- The second triple `c₁-c₂-c₃` at offset `d` from `x₀-z-x₁` yields a `Y`-complete rim edge
disjoint from `{x₀, z, x₁}`. -/
private theorem exists_complete_edge_off_triple {G : SimpleGraph V} {C : List V}
    {Y : Set V} (hCl : IsHoleList G C) (hn6 : 6 ≤ C.length)
    {x₀ z x₁ c₁ c₂ c₃ : V} {k d : ℕ} (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k) (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (hc1Y : VertexComplete G c₁ Y) (hc2Y : VertexComplete G c₂ Y)
    (hc3Y : VertexComplete G c₃ Y) (hnbc : IsRimNeighbours G C c₂ c₁ c₃) :
    ∃ u v : V, u ∈ C ∧ v ∈ C ∧
      (u ≠ x₀ ∧ u ≠ z ∧ u ≠ x₁) ∧ (v ≠ x₀ ∧ v ≠ z ∧ v ≠ x₁) ∧ EdgeComplete G Y u v := by
  have hn : 0 < C.length := by omega
  obtain ⟨hc1C, hc2C, hc3C, -⟩ := hole_triple hCl ⟨k + d, hpre2⟩
  obtain ⟨-, -, -, hc2c1, hc2c3, -⟩ := hnbc
  have p0 : C[(k + 0) % C.length]'(Nat.mod_lt _ hn) = x₀ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 0) (j := k + 0) (by simp) rfl).symm
  have p1 : C[(k + 1) % C.length]'(Nat.mod_lt _ hn) = z :=
    (getElem_of_prefix_rotate hn hpre1 (i := 1) (j := k + 1) (by simp) rfl).symm
  have p2 : C[(k + 2) % C.length]'(Nat.mod_lt _ hn) = x₁ :=
    (getElem_of_prefix_rotate hn hpre1 (i := 2) (j := k + 2) (by simp) rfl).symm
  have pd : C[(k + d) % C.length]'(Nat.mod_lt _ hn) = c₁ :=
    (getElem_of_prefix_rotate hn hpre2 (i := 0) (j := k + d) (by simp) (by omega)).symm
  have pd1 : C[(k + (d + 1)) % C.length]'(Nat.mod_lt _ hn) = c₂ :=
    (getElem_of_prefix_rotate hn hpre2 (i := 1) (j := k + (d + 1)) (by simp) (by omega)).symm
  have pd2 : C[(k + (d + 2)) % C.length]'(Nat.mod_lt _ hn) = c₃ :=
    (getElem_of_prefix_rotate hn hpre2 (i := 2) (j := k + (d + 2)) (by simp) (by omega)).symm
  have hoff : ∀ j : ℕ, 3 ≤ j → j < C.length →
      C[(k + j) % C.length]'(Nat.mod_lt _ hn) ≠ x₀ ∧
      C[(k + j) % C.length]'(Nat.mod_lt _ hn) ≠ z ∧
      C[(k + j) % C.length]'(Nat.mod_lt _ hn) ≠ x₁ := by
    intro j hj3 hjn
    have hmod : ∀ i : ℕ, i ≤ 2 → i % C.length ≠ j % C.length := fun i hi => by
      rw [mod_eq_ite_of_le (by omega), mod_eq_ite_of_le (by omega)]; split_ifs <;> omega
    refine ⟨?_, ?_, ?_⟩
    · rw [← p0]
      exact fun he => cyclic_getElem_ne hCl.2.1 hn k j 0 (fun hc => hmod 0 (by omega) hc.symm) he
    · rw [← p1]
      exact fun he => cyclic_getElem_ne hCl.2.1 hn k j 1 (fun hc => hmod 1 (by omega) hc.symm) he
    · rw [← p2]
      exact fun he => cyclic_getElem_ne hCl.2.1 hn k j 2 (fun hc => hmod 2 (by omega) hc.symm) he
  have hc2off := hoff (d + 1) (by omega) (by omega)
  rw [pd1] at hc2off
  rcases Nat.lt_or_ge d 3 with hd | hd
  · have hc3off := hoff (d + 2) (by omega) (by omega)
    rw [pd2] at hc3off
    exact ⟨c₂, c₃, hc2C, hc3C, hc2off, hc3off, hc2c3, hc2Y, hc3Y⟩
  · have hc1off := hoff d (by omega) (by omega)
    rw [pd] at hc1off
    exact ⟨c₁, c₂, hc1C, hc2C, hc1off, hc2off, hc2c1.symm, hc1Y, hc2Y⟩

/-- Let `G` be in `F₈` with no balanced skew partition, and let `(C, Y)` be an optimal wheel.
Suppose the `Y`-complete edges of the rim are exactly the edges of two triples `x₀-z-x₁` and
`c₁-c₂-c₃` of consecutive rim vertices. Let `T = z-y-⋯-w` be a path from `z` to a rim vertex `w`
other than `z, x₀, x₁`, avoiding `x₀` and `x₁`, whose internal vertices are not in `Y` and not
`Y`-complete. If `y` is not adjacent to both `x₀` and `x₁`, then we get a contradiction. -/
theorem false_of_tail_path [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G)
    (C : List V) (Y : Set V) (hopt : OptimalWheel G C Y)
    (x₀ z x₁ c₁ c₂ c₃ : V) (k d : ℕ)
    (hd2 : 2 ≤ d) (hdn : d + 2 ≤ C.length)
    (hpre1 : [x₀, z, x₁] <+: C.rotate k) (hpre2 : [c₁, c₂, c₃] <+: C.rotate (k + d))
    (h0Y : VertexComplete G x₀ Y) (hzY : VertexComplete G z Y) (h1Y : VertexComplete G x₁ Y)
    (hc1Y : VertexComplete G c₁ Y) (hc2Y : VertexComplete G c₂ Y)
    (hc3Y : VertexComplete G c₃ Y)
    (hnb : IsRimNeighbours G C z x₀ x₁)
    (hnbc : IsRimNeighbours G C c₂ c₁ c₃)
    (hexh : ∀ u v : V, u ∈ C → v ∈ C → EdgeComplete G Y u v →
      ({u, v} : Set V) = {x₀, z} ∨ ({u, v} : Set V) = {z, x₁} ∨
      ({u, v} : Set V) = {c₁, c₂} ∨ ({u, v} : Set V) = {c₂, c₃})
    (T R : List V) (y w : V) (hTeq : T = z :: y :: R)
    (hpath : IsPathFrom G T z w) (hwC : w ∈ C) (hwz : w ≠ z) (hw0 : w ≠ x₀) (hw1 : w ≠ x₁)
    (havoid : ∀ v ∈ T, v ≠ x₀ ∧ v ≠ x₁)
    (hint : ∀ v ∈ interior T, v ∉ Y ∧ ¬ VertexComplete G v Y)
    (h2 : ¬ (G.Adj y x₀ ∧ G.Adj y x₁)) :
    False := by
  classical
  have hwheel : IsWheel G C Y := hopt.1
  have hCl : IsHoleList G C := hwheel.isHoleList
  have hn6 : 6 ≤ C.length := hwheel.six_le_holeLength
  obtain ⟨-, hzC, -, -⟩ := hole_triple hCl ⟨k, hpre1⟩
  have hedge := exists_complete_edge_off_triple hCl hn6 hd2 hdn hpre1 hpre2 hc1Y hc2Y hc3Y hnbc
  set A₀ : Set V := {v : V | v ∈ C} \ ({z, x₀, x₁} : Set V) with hA₀def
  have hzA : z ∉ A₀ := fun h => h.2 (by simp)
  have hAF : ∀ a ∈ A₀, a ∉ ({x₀, x₁} : Set V) := by
    intro a ha hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact ha.2 (by simp)
    · exact ha.2 (by simp)
  have hwA : w ∈ A₀ := by
    refine ⟨hwC, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hwz, hw0, hw1⟩
  have hT2 : 2 ≤ T.length := by rw [hTeq]; simp
  obtain ⟨S, v, hS2, hSpath, hvA, hSF, hSint, hSattach⟩ :=
    exists_min_clean_path (G := G) Y A₀
      ({x₀, x₁} : Set V) z hzA hAF T w hT2 hpath hwA
      (fun u hu => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨(havoid u hu).1, (havoid u hu).2⟩) hint
  have hShead : S.head? = some z := hSpath.2.1
  obtain ⟨y', R', hSeq⟩ : ∃ y' R', S = z :: y' :: R' := by
    cases hSl : S with
    | nil => rw [hSl] at hS2; simp only [List.length_nil] at hS2; omega
    | cons a t =>
      cases t with
      | nil => rw [hSl] at hS2; simp only [List.length_cons, List.length_nil] at hS2; omega
      | cons b t' =>
        rw [hSl] at hShead
        simp only [List.head?_cons, Option.some.injEq] at hShead
        exact ⟨b, t', by rw [hShead]⟩
  have hSavoid : ∀ u ∈ S, u ≠ x₀ ∧ u ≠ x₁ := by
    intro u hu
    have := hSF u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
    exact this
  have hvC : v ∈ C := hvA.1
  have hvne : v ≠ z ∧ v ≠ x₀ ∧ v ≠ x₁ := by
    have := hvA.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at this
    exact this
  have h2' : ¬ (G.Adj y' x₀ ∧ G.Adj y' x₁) :=
    not_adj_both_rim_neighbours G hG hbsp C Y hopt
      z x₀ x₁ y' S R' hzC hnb h0Y hzY h1Y hedge hSeq hSavoid
      ⟨v, hSpath, hvC, hvne.1, hvne.2.1, hvne.2.2⟩ hSint
  clear_value A₀
  subst hA₀def
  have h3 := vertexAnticomplete_second_vertex_rim G hG hbsp C Y hopt
    x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y
    hnb hnbc hexh S R' y' v hSeq hSpath hvC hvne.2.1 hvne.2.2 hSavoid hSint
  clear hpath hTeq hwC hwz hw0 hw1 havoid hint h2
  have ctx : TwoTriplesContext
      G C Y x₀ z x₁ c₁ c₂ c₃ k d S R' y' v :=
    { inF8 := hG
      not_admitsBalancedSkewPartition := hbsp
      optimalWheel := hopt
      two_le_d := hd2
      d_add_two_le_length := hdn
      isPrefix_rotate_k := hpre1
      isPrefix_rotate_k_add_d := hpre2
      vertexComplete_x₀ := h0Y
      vertexComplete_z := hzY
      vertexComplete_x₁ := h1Y
      vertexComplete_c₁ := hc1Y
      vertexComplete_c₂ := hc2Y
      vertexComplete_c₃ := hc3Y
      isRimNeighbours_z := hnb
      isRimNeighbours_c₂ := hnbc
      edgeComplete_cases := hexh
      T_eq := hSeq
      isPathFrom := hSpath
      w_mem_C := hvC
      w_ne_z := hvne.1
      w_ne_x₀ := hvne.2.1
      w_ne_x₁ := hvne.2.2
      ne_x₀_and_ne_x₁ := hSavoid
      notMem_Y_and_not_vertexComplete := hSint
      not_adj_y_x₀_and_adj_y_x₁ := h2'
      vertexAnticomplete_y := h3 }
  have h5 := end_anticomplete_tail_interior G hG hbsp C Y hopt
    x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y
    hnb hnbc hexh S R' y' v hSeq hSpath hvC hvne.1 hvne.2.1 hvne.2.2 hSavoid hSint h2' h3
    hSattach
  have horient :=
    orientation_of_context G C Y
      x₀ z x₁ c₁ c₂ c₃ k d S R' y' v ctx h5
  obtain ⟨Q, hQ, hQF, hQiso⟩ :=
    exists_clean_path_to_middle_of_context G C Y
      x₀ z x₁ c₁ c₂ c₃ k d S R' y' v ctx horient
  exact false_of_context_clean_path G C Y
    x₀ z x₁ c₁ c₂ c₃ k d S R' y' v ctx Q horient hQ hQF hQiso

end PaperLib.PerfectGraph
