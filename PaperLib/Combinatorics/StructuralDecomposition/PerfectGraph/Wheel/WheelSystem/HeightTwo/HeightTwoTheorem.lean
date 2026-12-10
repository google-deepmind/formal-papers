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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.NonCutVertices
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathToFirstTarget
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.FirstHubVertex
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.LastContradiction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SharedPathNeighbours.NoSharedNeighbours
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThirdTermNonadjacent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.ThreeNeighbourSubset.BothCases
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.UniformInduction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# Wheel systems of height two

This file proves the height-two theorem. For a wheel system `x₀, x₁, x₂` in a graph of the class
`F₇`, a hub `Y` complete from `x₀` and `x₁` whose members missing `x₂` reach `A₁` and `z` gives a
wheel with hub `Y` through `x₀`, `x₁` and `z`. The proof takes a counterexample with `|Y|` minimum
and a good set of minimum size, and runs through the steps in the files of this directory.

## Main results

* `exists_wheel_of_heightTwo`: the wheel

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 19.2)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Bookkeeping about the frame and `A₁` -/

omit [Fintype V] [DecidableEq V] in
private theorem adj_z_x {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) {j : ℕ} (hj : j ≤ t) : G.Adj z (x j) :=
  hws.adj j hj

omit [Fintype V] [DecidableEq V] in
private theorem x_ne_z {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) {j : ℕ} (hj : j ≤ t) : x j ≠ z :=
  (hws.notMem_and_ne j hj).2

omit [DecidableEq V] [Fintype V] in
private theorem x_notMem_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) {j : ℕ} (hj : j ≤ t) :
    x j ∉ wheelSystemA G z A₀ x 1 :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  fun h => wheelSystemA_no_z _ h (adj_z_x hws hj)

omit [DecidableEq V] [Fintype V] in
private theorem z_notMem_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (hws : IsWheelSystem G z A₀ x t) : z ∉ wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  intro h
  refine not_vertexComplete_of_mem_wheelSystemA _ h ?_
  rw [wheelSystemX_one_eq_pair]
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact adj_z_x hws (Nat.zero_le t)
  · exact adj_z_x hws hws.one_le

omit [DecidableEq V] [Fintype V] in
private theorem Y_notMem_A1 [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {Y : Set V}
    (hx0 : VertexComplete G (x 0) Y) (hx1 : VertexComplete G (x 1) Y) {w : V} (hw : w ∈ Y) :
    w ∉ wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  intro h
  refine not_vertexComplete_of_mem_wheelSystemA _ h ?_
  rw [wheelSystemX_one_eq_pair]
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl
  · exact (hx0 w hw).symm
  · exact (hx1 w hw).symm

omit [DecidableEq V] [Fintype V] in
/-- The three vertices of the wheel system, and `z`, all lie outside `A₁`, hence outside
any `A ⊆ A₁`. -/
private theorem z_notMem_path [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) : z ∉ P := by
  classical
  have := Fintype.ofFinite V
  intro hz
  by_cases h0 : z = x 0
  · exact x_ne_z hws (Nat.zero_le 2) h0.symm
  by_cases h1 : z = x 1
  · exact x_ne_z hws (by omega) h1.symm
  · exact z_notMem_A1 hws
      (hAsub (hPint z ((mem_interior_iff_of_pathFrom hP).mpr ⟨hz, h0, h1⟩)))

omit [DecidableEq V] [Fintype V] in
/-- Adding `z` to a path `P` from `x 0` to `x 1` with interior in `A ⊆ A₁` forms a hole. -/
private theorem hole_zP [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {A : Set V} (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length) :
    IsHoleList G (z :: P) := by
  classical
  have := Fintype.ofFinite V
  refine isHoleList_of_path_add_vertex hP ?_ (adj_z_x hws (Nat.zero_le 2))
    (adj_z_x hws (by omega)) (z_notMem_path hws hAsub hP hPint) ?_
  · have := pathLength.eq_1 P; omega
  · intro w hw
    exact wheelSystemA_no_z _ (hAsub (hPint w hw))

omit [DecidableEq V] [Fintype V] in
/-- The hole `z-x₀-p₁-⋯-pₙ-x₁-z` has at least six vertices: `n = 1` would make `p₁`
an `{x₀,x₁}`-complete vertex of `A₁`, and `n = 2` would make the hole odd. -/
private theorem P_len_ge_five [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length) : 5 ≤ P.length := by
  classical
  have := Fintype.ofFinite V
  have ⟨⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩, _⟩ := hG
  have hhole := hole_zP hws hAsub hP hPint hPlen
  have heven : Even (holeLength (z :: P)) := hBerge.even_of_isHoleList hhole
  have hlen : holeLength (z :: P) = P.length + 1 := by simp only [holeLength, List.length_cons]
  rw [hlen] at heven
  by_contra hcon
  have hcase : P.length = 3 ∨ P.length = 4 := by omega
  rcases hcase with h3 | h4
  · -- `p₁` would be `{x₀,x₁}`-complete
    have hpos : 0 < P.length := by omega
    have h0 : P[0]'hpos = x 0 := getElem_zero_of_head? hP.2.1 hpos
    have hl : P[P.length - 1]'(by omega) = x 1 :=
      getElem_last_of_getLast? hP.2.2 hpos
    have hmem : (P[1]'(by omega)) ∈ interior P :=
      getElem_mem_interior hP.1 (by omega) le_rfl (by omega)
    have hadj0 : G.Adj (x 0) (P[1]'(by omega)) := by
      have := path_adj_succ hP.1 (show 0 + 1 < P.length by omega)
      rwa [h0] at this
    have hadj1 : G.Adj (x 1) (P[1]'(by omega)) := by
      have := path_adj_succ hP.1 (show 1 + 1 < P.length by omega)
      have he : P[1 + 1]'(show 1 + 1 < P.length by omega) = x 1 := by
        rw [← hl]; congr 1; omega
      rw [he] at this
      exact this.symm
    refine not_vertexComplete_of_mem_wheelSystemA _ (hAsub (hPint _ hmem)) ?_
    rw [wheelSystemX_one_eq_pair]
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · exact hadj0.symm
    · exact hadj1.symm
  · rw [h4] at heven
    exact (Nat.not_even_iff_odd.mpr (by decide)) heven

/-! ### Choosing the path `P` and hole `C` -/

omit [DecidableEq V] [Fintype V] in
/-- There is a path from `x 0` to `x 1` with interior in `A`, since `A` is connected and both `x 0`
and `x 1` have neighbours in `A`. -/
private theorem exists_pathA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) {Y : Set V} {y : V} {A : Set V}
    (hA : IsGoodSet G z A₀ x Y y A) :
    ∃ P : List V, IsPathFrom G P (x 0) (x 1) ∧ 3 ≤ P.length ∧
      (∀ w ∈ interior P, w ∈ A) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAsub, hAconn, hA0, hA1, hA2, hAY, hAy⟩ := hA
  have hx0A : x 0 ∉ A := fun h => x_notMem_A1 hws (Nat.zero_le 2) (hAsub h)
  have hx1A : x 1 ∉ A := fun h => x_notMem_A1 hws (by omega) (hAsub h)
  have hne : x 0 ≠ x 1 := fun h => by
    have := hws.inj 0 (by omega) 1 (by omega) h; omega
  have hnadj : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  obtain ⟨P, hP, hPlen, hPint, -, -, -⟩ :=
    exists_path_interior_attached hAconn hne hnadj hA0 hA1
  exact ⟨P, hP, hPlen, hPint⟩

omit [Fintype V] [DecidableEq V] in
/-- Transport of `IsWheel` along a re-listing of the rim with the same vertices and the
same length (used for the `x₀ ↔ x₁` symmetry, where the rim `z-x₀-P-x₁-z` is read backwards
as `z-x₁-P̄-x₀-z`). -/
private theorem isWheel_congr' {G : SimpleGraph V} {W : Set V} {C D : List V}
    (hD : IsHoleList G D) (hlen : C.length = D.length) (hmem : ∀ v : V, v ∈ D ↔ v ∈ C)
    (h : IsWheel G C W) : IsWheel G D W := by
  obtain ⟨-, hC6, hWne, hWanti, hWdisj, a, b, c, d, ha, hb, hc, hd, hab, hcd,
    hac, had, hbc, hbd⟩ := h
  refine ⟨hD, ?_, hWne, hWanti, ?_, a, b, c, d, (hmem a).mpr ha, (hmem b).mpr hb,
    (hmem c).mpr hc, (hmem d).mpr hd, hab, hcd, hac, had, hbc, hbd⟩
  · simpa [holeLength, ← hlen] using hC6
  · intro v hv
    exact hWdisj v ((hmem v).mp hv)

omit [DecidableEq V] [Fintype V] in
/-- There is a path `P` from `x 0` to `x 1` with interior in `A` such that either `x 2` is
`Y \ {y}`-complete, or `(z :: P, Y \ {y})` is a wheel with two distinct `Y \ {y}`-complete vertices
in `interior P`. -/
private theorem interludeChoice [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A) :
    ∃ P : List V, IsPathFrom G P (x 0) (x 1) ∧ (∀ w ∈ interior P, w ∈ A) ∧
      3 ≤ P.length ∧
      (VertexComplete G (x 2) (Y \ {y}) ∨
        (IsWheel G (z :: P) (Y \ {y}) ∧
          ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
            VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y}))) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨P₀, hP₀, hP₀len, hP₀int⟩ := exists_pathA hws hA
  have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := hA.1
  have hne : x 0 ≠ x 1 := fun h => by
    have := hws.inj 0 (by omega) 1 (by omega) h; omega
  have hnadj : ¬ G.Adj (x 0) (x 1) := x0_not_adj_x1 hws
  rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      with
    hL | ⟨hzY, P, hP, hPint, hedges⟩
  · exact ⟨P₀, hP₀, hP₀int, hP₀len, Or.inl hL.1⟩
  by_cases hY0e : Y \ {y} = ∅
  · refine ⟨P₀, hP₀, hP₀int, hP₀len, Or.inl ?_⟩
    rw [hY0e]
    intro v hv
    exact absurd hv (Set.notMem_empty v)
  have hY0anti : AnticonnectedSet G (Y \ {y}) := hY0.resolve_left hY0e
  have hY0ne : (Y \ {y}).Nonempty := Set.nonempty_iff_ne_empty.mpr hY0e
  have hPlen : 3 ≤ P.length := three_le_length_of_not_adj hP hne hnadj
  have htwo : ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
      VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y}) :=
    exists_two_complete_interior hws hAsub hP hPint hedges
  refine ⟨P, hP, hPint, hPlen, Or.inr ⟨?_, htwo⟩⟩
  have hhole : IsHoleList G (z :: P) := hole_zP hws hAsub hP hPint hPlen
  have hlen5 : 5 ≤ P.length := P_len_ge_five hG hws hAsub hP hPint hPlen
  have hzP : z ∉ P := z_notMem_path hws hAsub hP hPint
  have ⟨hYsub, _, hx0Y, hx1Y, _, _⟩ := hHyp
  -- the rim is disjoint from `Y₀`
  have hdisj : ∀ v ∈ z :: P, v ∉ Y \ {y} := by
    intro v hv hvY0
    have ⟨hvz, hv0, hv1, _⟩ := hYsub v hvY0.1
    rcases List.mem_cons.mp hv with heq | hvP
    · exact hvz heq
    by_cases h0 : v = x 0
    · exact hv0 h0
    by_cases h1 : v = x 1
    · exact hv1 h1
    · exact Y_notMem_A1 hx0Y hx1Y hvY0.1
        (hAsub (hPint v ((mem_interior_iff_of_pathFrom hP).mpr ⟨hvP, h0, h1⟩)))
  -- one `Y₀`-complete edge inside `P`
  have hSne : {e : Sym2 V | ∃ u ∈ P, ∃ v ∈ P, e = s(u, v) ∧
      EdgeComplete G (Y \ {y}) u v}.Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e, u, huP, v, hvP, -, hedge⟩ := hSne
  -- together with `z x₀` or `z x₁`, which are disjoint from it
  have hzu : z ≠ u := fun h => hzP (h ▸ huP)
  have hzv : z ≠ v := fun h => hzP (h ▸ hvP)
  have hx0P : x 0 ∈ P := (isPathFrom_ends_mem hP).1
  have hx1P : x 1 ∈ P := (isPathFrom_ends_mem hP).2
  have hedgeZ : ∀ w : V, (w = x 0 ∨ w = x 1) → EdgeComplete G (Y \ {y}) z w := by
    intro w hw
    rcases hw with rfl | rfl
    · exact ⟨adj_z_x hws (Nat.zero_le 2), fun q hq => hzY q hq.1,
        fun q hq => hx0Y q hq.1⟩
    · exact ⟨adj_z_x hws (by omega), fun q hq => hzY q hq.1,
        fun q hq => hx1Y q hq.1⟩
  have hlen6 : 6 ≤ holeLength (z :: P) := by simp only [holeLength, List.length_cons]; omega
  by_cases hc0 : x 0 = u ∨ x 0 = v
  · -- then `x₁ ∉ {u, v}`
    have h1u : x 1 ≠ u := by
      rintro rfl
      rcases hc0 with h | h
      · exact hne (h.trans rfl)
      · exact hnadj (by rw [h]; exact hedge.1.symm)
    have h1v : x 1 ≠ v := by
      rintro rfl
      rcases hc0 with h | h
      · exact hnadj (by rw [h]; exact hedge.1)
      · exact hne (h.trans rfl)
    exact ⟨hhole, hlen6, hY0ne, hY0anti, hdisj,
      z, x 1, u, v, List.mem_cons_self, List.mem_cons_of_mem _ hx1P,
      List.mem_cons_of_mem _ huP, List.mem_cons_of_mem _ hvP,
      hedgeZ (x 1) (Or.inr rfl), hedge, hzu, hzv, h1u, h1v⟩
  · push Not at hc0
    exact ⟨hhole, hlen6, hY0ne, hY0anti, hdisj,
      z, x 0, u, v, List.mem_cons_self, List.mem_cons_of_mem _ hx0P,
      List.mem_cons_of_mem _ huP, List.mem_cons_of_mem _ hvP,
      hedgeZ (x 0) (Or.inl rfl), hedge, hzu, hzv, hc0.1, hc0.2⟩

/-! ### The unique neighbour `f` of `x 2` in `A` -/

omit [Fintype V] [DecidableEq V] in
/-- The two ends of the path `x₀-p₁-⋯-pₙ-x₁` are attached to its interior. -/
private theorem path_ends_attached {G : SimpleGraph V} {P : List V} {u v : V}
    (hP : IsPathFrom G P u v) (hPlen : 3 ≤ P.length) :
    (∃ a ∈ interior P, G.Adj u a) ∧ (∃ a ∈ interior P, G.Adj v a) := by
  have hpos : 0 < P.length := by omega
  have h0 : P[0]'hpos = u := getElem_zero_of_head? hP.2.1 hpos
  have hl : P[P.length - 1]'(by omega) = v := getElem_last_of_getLast? hP.2.2 hpos
  refine ⟨⟨P[1]'(by omega), getElem_mem_interior hP.1 (by omega) le_rfl (by omega),
      ?_⟩, ⟨P[P.length - 2]'(by omega),
      getElem_mem_interior hP.1 (by omega) (by omega) (by omega), ?_⟩⟩
  · have := path_adj_succ hP.1 (show 0 + 1 < P.length by omega)
    rwa [h0] at this
  · have := path_adj_succ hP.1 (show (P.length - 2) + 1 < P.length by omega)
    have he : P[(P.length - 2) + 1]'(show (P.length - 2) + 1 < P.length by omega) = v := by
      rw [← hl]; congr 1; omega
    rw [he] at this
    exact this.symm

omit [DecidableEq V] [Fintype V] in
/-- The vertex `x 2` has no neighbour in the interior of `P`. -/
private theorem hx2_noP [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y}))) :
    ∀ w ∈ interior P, ¬ G.Adj (x 2) w := by
  classical
  have := Fintype.ofFinite V
  intro w hw hadj
  obtain ⟨hnb0, hnb1⟩ := path_ends_attached hP hPlen
  have hEq : {v : V | v ∈ interior P} = A :=
    eq_of_connected_subset_with_three_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A
        hA hAmin hcex
      {v : V | v ∈ interior P} (fun v hv => hPint v hv)
      (connectedSet_interior hP) hnb0 hnb1 ⟨w, hw, hadj⟩
  have ⟨_, _, _, _, _, _, ⟨a, haA, hya⟩⟩ := hA
  rw [← hEq] at haA
  exact not_both_adj_path_interior G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA hAmin hcex
    P hP hPint hPlen hchoice ⟨⟨w, hw, hadj⟩, ⟨a, haA, hya⟩⟩

omit [Fintype V] [DecidableEq V] in
/-- Membership in `R.drop 1` for a path `R` starting at `u` excludes `u`. -/
private theorem mem_drop_one_of_pathFrom {G : SimpleGraph V} {R : List V} {u v : V}
    (hR : IsPathFrom G R u v) (a : V) : a ∈ R.drop 1 ↔ a ∈ R ∧ a ≠ u := by
  have htake1 : R.take 1 = [u] := by
    rw [List.take_one, hR.2.1]; rfl
  constructor
  · intro ha
    have hdisj : ∀ w ∈ R.take 1, ∀ z ∈ R.drop 1, w ≠ z := by
      have hnd := path_nodup hR.1
      rw [← List.take_append_drop 1 R] at hnd
      exact (List.nodup_append.mp hnd).2.2
    refine ⟨(List.drop_sublist 1 R).subset ha, fun hc => ?_⟩
    exact hdisj u (by rw [htake1]; exact List.mem_singleton_self _) a ha hc.symm
  · rintro ⟨ha, hane⟩
    have hmem : a ∈ R.take 1 ++ R.drop 1 := by rwa [List.take_append_drop]
    rcases List.mem_append.mp hmem with h | h
    · rw [htake1] at h; exact absurd (List.mem_singleton.mp h) hane
    · exact h

omit [Fintype V] [DecidableEq V] in
/-- Membership in `R.drop 2` for a path `R` starting at `u` excludes `u` and `R[1]`. -/
private theorem mem_drop_two_of_pathFrom {G : SimpleGraph V} {R : List V} {u v : V}
    (hR : IsPathFrom G R u v) (hRlen : 2 ≤ R.length) (a : V) :
    a ∈ R.drop 2 ↔ a ∈ R ∧ a ≠ u ∧ a ≠ R[1]'(by omega) := by
  have htake1 : R.take 1 = [u] := by
    rw [List.take_one, hR.2.1]; rfl
  have htake2 : R.take 2 = [u, R[1]'(by omega)] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, List.take_add_one, htake1,
      List.getElem?_eq_getElem (by omega)]
    rfl
  constructor
  · intro ha
    have hdisj : ∀ w ∈ R.take 2, ∀ z ∈ R.drop 2, w ≠ z := by
      have hnd := path_nodup hR.1
      rw [← List.take_append_drop 2 R] at hnd
      exact (List.nodup_append.mp hnd).2.2
    refine ⟨(List.drop_sublist 2 R).subset ha, fun hc => ?_, fun hc => ?_⟩
    · exact hdisj u (by rw [htake2]; exact List.mem_cons_self) a ha hc.symm
    · exact hdisj (R[1]'(by omega))
        (by rw [htake2]; exact List.mem_cons_of_mem _ List.mem_cons_self) a ha hc.symm
  · rintro ⟨ha, hu, hf⟩
    have hmem : a ∈ R.take 2 ++ R.drop 2 := by rwa [List.take_append_drop]
    rcases List.mem_append.mp hmem with h | h
    · rw [htake2] at h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · exact absurd h hu
      · exact absurd h hf
    · exact h

omit [DecidableEq V] [Fintype V] in
/-- When `A = B ∪ (R.drop 1)` for a path `R` from `x 2` to `p ∈ B` and `x 2` has no neighbour in
`B`, the vertex `f = R[1]` is the unique neighbour of `x 2` in `A`, misses `P`, and leaves
`A \ {f}` connected. -/
private theorem unique_nbr_and_connected_diff_of_eq [Finite V] {G : SimpleGraph V} {z : V}
    {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {A : Set V}
    (hAsub : A ⊆ wheelSystemA G z A₀ x 1) {P R : List V} {p : V}
    (hP : IsPathFrom G P (x 0) (x 1)) (hR : IsPathFrom G R (x 2) p) (hRlen3 : 3 ≤ R.length)
    (hR0 : R[0]'(by omega) = x 2) (hRmem : ∀ a ∈ R, a ≠ x 2 → a ∈ A)
    (hBsub : {v : V | v ∈ interior P} ⊆ A) (hBconn : ConnectedSet G {v : V | v ∈ interior P})
    (hpB : p ∈ interior P) (hpR : p ∈ R) (hpne2 : p ≠ x 2)
    (hfA : R[1]'(by omega) ∈ A) (hfB : R[1]'(by omega) ∉ interior P) (hfp : R[1]'(by omega) ≠ p)
    (hx2noP : ∀ w ∈ interior P, ¬ G.Adj (x 2) w)
    (hFeq : {v : V | v ∈ interior P} ∪ {v : V | v ∈ R.drop 1} = A) :
    ConnectedSet G (A \ {R[1]'(by omega)}) ∧ R[1]'(by omega) ∉ P ∧
      ∀ a ∈ A, G.Adj (x 2) a → a = R[1]'(by omega) := by
  classical
  set B : Set V := {v : V | v ∈ interior P}
  set f : V := R[1]'(by omega) with hfdef
  have hmem1 : ∀ a : V, a ∈ R.drop 1 ↔ (a ∈ R ∧ a ≠ x 2) := mem_drop_one_of_pathFrom hR
  have hmem2 : ∀ a : V, a ∈ R.drop 2 ↔ (a ∈ R ∧ a ≠ x 2 ∧ a ≠ f) :=
    mem_drop_two_of_pathFrom hR (by omega)
  have hR2conn : ConnectedSet G {v : V | v ∈ R.drop 2} :=
    connectedSet_setOf_mem_of_isPathList (isPathList_drop hR.1 (by omega))
  have hpdrop2 : p ∈ R.drop 2 := (hmem2 p).mpr ⟨hpR, hpne2, fun h => hfp h.symm⟩
  have huniq : ∀ a ∈ A, G.Adj (x 2) a → a = f := by
    intro a haA hadj
    rw [← hFeq] at haA
    rcases haA with hv | hv
    · exact absurd hadj (hx2noP a hv)
    · obtain ⟨haR, -⟩ := (hmem1 a).mp hv
      obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp haR
      have hadj' : G.Adj (R[0]'(by omega)) (R[k]'hk) := by rw [hR0, hka]; exact hadj
      have hk1 : k = 1 := by
        rcases (path_adj_iff hR.1 (show 0 < R.length by omega) hk).mp hadj' with h | h
        · omega
        · omega
      rw [hfdef, ← hka]
      congr 1
  have hAf : A \ {f} = B ∪ {v : V | v ∈ R.drop 2} := by
    ext a
    constructor
    · rintro ⟨haA, haf⟩
      rw [← hFeq] at haA
      rcases haA with hv | hv
      · exact Or.inl hv
      · obtain ⟨haR, hane⟩ := (hmem1 a).mp hv
        exact Or.inr ((hmem2 a).mpr ⟨haR, hane, by simpa using haf⟩)
    · rintro (hv | hv)
      · exact ⟨hBsub hv, by simp only [Set.mem_singleton_iff]; rintro rfl; exact hfB hv⟩
      · obtain ⟨haR, hane, hanef⟩ := (hmem2 a).mp hv
        exact ⟨hRmem a haR hane, by simpa using hanef⟩
  refine ⟨?_, ?_, huniq⟩
  · rw [hAf]
    exact connectedSet_union hBconn hR2conn (Or.inl ⟨p, hpB, hpdrop2⟩)
  · intro hfP
    have hf0 : f ≠ x 0 := fun h => x_notMem_A1 hws (Nat.zero_le 2) (h ▸ hAsub hfA)
    have hf1 : f ≠ x 1 := fun h => x_notMem_A1 hws (by omega) (h ▸ hAsub hfA)
    exact hfB ((mem_interior_iff_of_pathFrom hP).mpr ⟨hfP, hf0, hf1⟩)

omit [DecidableEq V] [Fintype V] in
/-- There is a vertex `f ∈ A` outside `P` such that `A \ {f}` is connected and `f` is the unique
neighbour of `x 2` in `A`. -/
private theorem interludeF [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hx2noP : ∀ w ∈ interior P, ¬ G.Adj (x 2) w) :
    ∃ f : V, f ∈ A ∧ ConnectedSet G (A \ {f}) ∧ f ∉ P ∧ G.Adj (x 2) f ∧
      (∀ a ∈ A, G.Adj (x 2) a → a = f) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAsub, hAconn, hA0, hA1, hA2, hAY, hAy⟩ := hA
  set B : Set V := {v : V | v ∈ interior P} with hBdef
  have hBsub : B ⊆ A := fun v hv => hPint v hv
  have hBconn : ConnectedSet G B := connectedSet_interior hP
  obtain ⟨hnb0, hnb1⟩ := path_ends_attached hP hPlen
  have hABne : (A ∩ B).Nonempty := by
    obtain ⟨a, haB, -⟩ := hnb0
    exact ⟨a, hBsub haB, haB⟩
  have hx2B : x 2 ∉ B := fun h => x_notMem_A1 hws (by omega) (hAsub (hBsub h))
  obtain ⟨p, hpAB, R, hR, hRpos, hRmem, hRB⟩ :=
    exists_path_to_first_target G A B (x 2)
      hAconn hA2 hABne hx2B
  have hRlen2 : 2 ≤ R.length := by have := pathLength.eq_1 R; omega
  have hR0 : R[0]'(by omega) = x 2 := getElem_zero_of_head? hR.2.1 (by omega)
  have hRlast : R[R.length - 1]'(by omega) = p :=
    getElem_last_of_getLast? hR.2.2 (by omega)
  set f : V := R[1]'(by omega) with hfdef
  have hfadj : G.Adj (x 2) f := by
    have := path_adj_succ hR.1 (show 0 + 1 < R.length by omega)
    rwa [hR0] at this
  have hfmemR : f ∈ R := List.getElem_mem _
  have hfne2 : f ≠ x 2 := by
    rw [hfdef, ← hR0]
    exact path_ne_of_ne_index hR.1 (by omega) (by omega) (by omega)
  have hfA : f ∈ A := hRmem f hfmemR hfne2
  have hfB : f ∉ B := fun h => hx2noP f h hfadj
  have hfp : f ≠ p := fun h => hfB ((hRB f hfmemR).mpr h)
  have hpB : p ∈ B := hpAB.2
  have hpR : p ∈ R := by
    rw [← hRlast]; exact List.getElem_mem _
  have hpne2 : p ≠ x 2 := fun h => hx2B (h ▸ hpB)
  have hRlen3 : 3 ≤ R.length := by
    by_contra hcon
    have h2 : R.length = 2 := by omega
    exact hfp (by rw [hfdef, ← hRlast]; congr 1; omega)
  have hmem1 : ∀ a : V, a ∈ R.drop 1 ↔ (a ∈ R ∧ a ≠ x 2) := mem_drop_one_of_pathFrom hR
  have hR1conn : ConnectedSet G {v : V | v ∈ R.drop 1} :=
    connectedSet_setOf_mem_of_isPathList
      (isPathList_drop hR.1 (by omega))
  have hfdrop1 : f ∈ R.drop 1 := (hmem1 f).mpr ⟨hfmemR, hfne2⟩
  have hpdrop1 : p ∈ R.drop 1 := (hmem1 p).mpr ⟨hpR, hpne2⟩
  -- `F = interior(P) ∪ (R \ x₂)` is connected, lies in `A`, and catches all of `x₀,x₁,x₂`
  have hFconn : ConnectedSet G (B ∪ {v : V | v ∈ R.drop 1}) :=
    connectedSet_union hBconn hR1conn (Or.inl ⟨p, hpB, hpdrop1⟩)
  have hFsub : B ∪ {v : V | v ∈ R.drop 1} ⊆ A := by
    rintro v (hv | hv)
    · exact hBsub hv
    · exact hRmem v ((hmem1 v).mp hv).1 ((hmem1 v).mp hv).2
  have hFeq : B ∪ {v : V | v ∈ R.drop 1} = A := by
    refine eq_of_connected_subset_with_three_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY
        hyz hY0 A
      ⟨hAsub, hAconn, hA0, hA1, hA2, hAY, hAy⟩ hAmin hcex _ hFsub hFconn ?_ ?_ ?_
    · obtain ⟨a, haB, hadj⟩ := hnb0
      exact ⟨a, Or.inl haB, hadj⟩
    · obtain ⟨a, haB, hadj⟩ := hnb1
      exact ⟨a, Or.inl haB, hadj⟩
    · exact ⟨f, Or.inr hfdrop1, hfadj⟩
  obtain ⟨hAfconn, hfnotP, huniq⟩ := unique_nbr_and_connected_diff_of_eq hws hAsub hP hR hRlen3
    hR0 hRmem hBsub hBconn hpB hpR hpne2 hfA hfB hfp hx2noP hFeq
  exact ⟨f, hfA, hAfconn, hfnotP, hfadj, huniq⟩

/-! ### Unique neighbour of `x 0` or `x 1` in `A` -/

omit [DecidableEq V] [Fintype V] in
private theorem interludeUnique [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    {f : V} (hfA : f ∈ A) (hfP : f ∉ P) :
    (∃ f₁, f₁ ∈ A ∧ G.Adj (x 0) f₁ ∧ ∀ a ∈ A, G.Adj (x 0) a → a = f₁) ∨
    (∃ f₁, f₁ ∈ A ∧ G.Adj (x 1) f₁ ∧ ∀ a ∈ A, G.Adj (x 1) a → a = f₁) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hnb0, hnb1⟩ := path_ends_attached hP hPlen
  -- `A` has at least two vertices: `f ∉ P`, while `p₁ ∈ P`
  have hAns : ¬ A.Subsingleton := by
    obtain ⟨a, haInt, -⟩ := hnb0
    intro hsub
    exact hfP (hsub hfA (hPint a haInt) ▸ interior_subset haInt)
  have ⟨_, hAconn, hA0, hA1, hA2, _, _⟩ := hA
  -- Every non-cut vertex of `A` is the unique neighbour in `A` of one of `x 0`, `x 1`, `x 2`.
  have key : ∀ v ∈ A, ConnectedSet G (A \ {v}) →
      (G.Adj (x 0) v ∧ ∀ a ∈ A, G.Adj (x 0) a → a = v) ∨
      (G.Adj (x 1) v ∧ ∀ a ∈ A, G.Adj (x 1) a → a = v) ∨
      (G.Adj (x 2) v ∧ ∀ a ∈ A, G.Adj (x 2) a → a = v) := by
    intro v hvA hconn
    by_cases h0 : ∃ a ∈ A \ {v}, G.Adj (x 0) a
    · by_cases h1 : ∃ a ∈ A \ {v}, G.Adj (x 1) a
      · by_cases h2 : ∃ a ∈ A \ {v}, G.Adj (x 2) a
        · exfalso
          have heq : A \ {v} = A :=
            eq_of_connected_subset_with_three_neighbours G hG z A₀ hframe x hws Y hHyp ih y hyY hyz
                hY0 A hA hAmin hcex
              (A \ {v}) Set.sdiff_subset hconn h0 h1 h2
          have hvv : v ∈ A \ {v} := by rw [heq]; exact hvA
          exact hvv.2 rfl
        · push Not at h2
          obtain ⟨a, haA, hadj⟩ := hA2
          have hav : a = v := by
            by_contra hne
            exact h2 a ⟨haA, by simpa using hne⟩ hadj
          exact Or.inr (Or.inr ⟨hav ▸ hadj, fun b hbA hbadj => by
            by_contra hne; exact h2 b ⟨hbA, by simpa using hne⟩ hbadj⟩)
      · push Not at h1
        obtain ⟨a, haA, hadj⟩ := hA1
        have hav : a = v := by
          by_contra hne
          exact h1 a ⟨haA, by simpa using hne⟩ hadj
        exact Or.inr (Or.inl ⟨hav ▸ hadj, fun b hbA hbadj => by
          by_contra hne; exact h1 b ⟨hbA, by simpa using hne⟩ hbadj⟩)
    · push Not at h0
      obtain ⟨a, haA, hadj⟩ := hA0
      have hav : a = v := by
        by_contra hne
        exact h0 a ⟨haA, by simpa using hne⟩ hadj
      exact Or.inl ⟨hav ▸ hadj, fun b hbA hbadj => by
        by_contra hne; exact h0 b ⟨hbA, by simpa using hne⟩ hbadj⟩
  obtain ⟨a, haA, b, hbA, hab, hAa, hAb⟩ := exists_two_noncut hAconn hAns
  rcases key a haA hAa with ha | ha | ha
  · exact Or.inl ⟨a, haA, ha⟩
  · exact Or.inr ⟨a, haA, ha⟩
  · rcases key b hbA hAb with hb | hb | hb
    · exact Or.inl ⟨b, hbA, hb⟩
    · exact Or.inr ⟨b, hbA, hb⟩
    · exact absurd (ha.2 b hbA hb.1).symm hab

/-! ### Contradiction when `x 1` has a unique neighbour `f₁` in `A` -/

omit [DecidableEq V] [Fintype V] in
private theorem endgameAt [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    {y : V} (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    {A : Set V} (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard)
    (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ A) (hPlen : 3 ≤ P.length)
    (hchoice : VertexComplete G (x 2) (Y \ {y}) ∨
      (IsWheel G (z :: P) (Y \ {y}) ∧
        ∃ c ∈ interior P, ∃ d ∈ interior P, c ≠ d ∧
          VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})))
    {f : V} (hfA : f ∈ A) (hfC : f ∉ P)
    (hfadj : G.Adj (x 2) f) (hfuniq : ∀ a ∈ A, G.Adj (x 2) a → a = f)
    {f₁ : V} (hf₁A : f₁ ∈ A) (hf₁adj : G.Adj (x 1) f₁)
    (hf₁uniq : ∀ a ∈ A, G.Adj (x 1) a → a = f₁) : False := by
  classical
  have := Fintype.ofFinite V
  have hAsub : A ⊆ wheelSystemA G z A₀ x 1 := hA.1
  -- In particular `f ≠ f₁`, since `f₁ ∈ P` while `f ∉ P`.
  obtain ⟨-, hnb1⟩ := path_ends_attached hP hPlen
  obtain ⟨q, hqInt, hqadj⟩ := hnb1
  have hf₁P : f₁ ∈ P := by
    rw [← hf₁uniq q (hPint q hqInt) hqadj]
    exact interior_subset hqInt
  have hff₁ : f ≠ f₁ := fun h => hfC (by rw [h]; exact hf₁P)
  -- Choose a path `Q` in `A` from `f` to `f₁`.
  obtain ⟨Q, hQ, hQA⟩ := exists_isPathFrom_of_connected hA.2.1 hfA hf₁A
  have hQlen : 0 < Q.length := path_length_pos hQ.1
  have hx2x1 : ¬ G.Adj (x 2) (x 1) :=
    (not_adj_third_term_first_two G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA hAmin hcex
      P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq).2
  have hx2ne1 : x 2 ≠ x 1 := by
    intro h; have := hws.inj 2 (by omega) 1 (by omega) h; omega
  have hx2Q : x 2 ∉ Q := fun h => x_notMem_A1 hws (by omega) (hAsub (hQA _ h))
  have hx1Q : x 1 ∉ Q := fun h => x_notMem_A1 hws (by omega) (hAsub (hQA _ h))
  have hpath : IsPathFrom G (x 2 :: (Q ++ [x 1])) (x 2) (x 1) :=
    isPathFrom_cons_concat hQ hfadj hf₁adj hx2x1 hx2ne1 hx2Q hx1Q
      (fun w hw hwf hadj => hwf (hfuniq w (hQA w hw) hadj))
      (fun w hw hwf hadj => hwf (hf₁uniq w (hQA w hw) hadj))
  have hint : interior (x 2 :: (Q ++ [x 1])) = Q := by
    simp only [interior, List.tail_cons, List.dropLast_concat]
  -- The cycle `z :: x 2 :: (Q ++ [x 1])` is a hole.
  have hC₁ : IsHoleList G (z :: x 2 :: (Q ++ [x 1])) := by
    refine isHoleList_of_path_add_vertex hpath ?_ (adj_z_x hws (by omega))
      (adj_z_x hws (by omega)) ?_ ?_
    · rw [pathLength_cons_append_singleton]; omega
    · intro hz
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hz
      rcases hz with h | h | h
      · exact x_ne_z hws (show 2 ≤ 2 by omega) h.symm
      · exact z_notMem_A1 hws (hAsub (hQA z h))
      · exact x_ne_z hws (show 1 ≤ 2 by omega) h.symm
    · intro w hw
      rw [hint] at hw
      exact wheelSystemA_no_z _ (hAsub (hQA w hw))
  exact false_of_hole_through_third_term G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      hAmin hcex
    P hP hPint hPlen hchoice f hfA hfC hfadj hfuniq f₁ hf₁A hf₁adj hf₁uniq
    hff₁ Q hQ hQA hC₁

/-! ### Symmetry between `x 0` and `x 1` -/

private def sw (x : ℕ → V) : ℕ → V :=
  fun n => if n = 0 then x 1 else if n = 1 then x 0 else x n

omit [Fintype V] [DecidableEq V] in
private theorem sw_zero (x : ℕ → V) : sw x 0 = x 1 := by simp [sw]

omit [Fintype V] [DecidableEq V] in
private theorem sw_one (x : ℕ → V) : sw x 1 = x 0 := by simp [sw]

omit [Fintype V] [DecidableEq V] in
private theorem sw_two (x : ℕ → V) : sw x 2 = x 2 := by simp [sw]

omit [Fintype V] [DecidableEq V] in
private theorem sw_apply (x : ℕ → V) (n : ℕ) :
    sw x n = x (if n = 0 then 1 else if n = 1 then 0 else n) := by
  simp only [sw]; split_ifs <;> rfl

omit [DecidableEq V] [Fintype V] in
private theorem sw_sw [Finite V] (x : ℕ → V) : sw (sw x) = x := by
  classical
  have := Fintype.ofFinite V
  funext n
  by_cases h0 : n = 0
  · subst h0; rw [sw_zero, sw_one]
  by_cases h1 : n = 1
  · subst h1; rw [sw_one, sw_zero]
  · rw [sw_apply, sw_apply]
    simp [h0, h1]

omit [DecidableEq V] [Fintype V] in
private theorem sw_X1 [Finite V] (x : ℕ → V) : wheelSystemX (sw x) 1 = wheelSystemX x 1 := by
  classical
  have := Fintype.ofFinite V
  rw [wheelSystemX_one_eq_pair, wheelSystemX_one_eq_pair, sw_zero, sw_one]
  exact Set.pair_comm _ _

omit [DecidableEq V] [Fintype V] in
private theorem sw_A1 [Finite V] (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) :
    wheelSystemA G z A₀ (sw x) 1 = wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  simp only [wheelSystemA, sw_X1]

omit [DecidableEq V] [Fintype V] in
private theorem sw_ws [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V}
    (hws : IsWheelSystem G z A₀ x 2) : IsWheelSystem G z A₀ (sw x) 2 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨h1, hinj, hout, ⟨he0, he1, hnc⟩, hcond2, hcond3, hz⟩ := hws
  refine ⟨h1, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j hj k hk hjk
    rw [sw_apply, sw_apply] at hjk
    have := hinj _ (by split_ifs <;> omega) _ (by split_ifs <;> omega) hjk
    split_ifs at this <;> omega
  · intro j hj
    rw [sw_apply]
    exact hout _ (by split_ifs <;> omega)
  · rw [sw_zero]; exact he1
  · rw [sw_one]; exact he0
  · intro a ha hcon
    refine hnc a ha ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    refine hcon v ?_
    simp only [sw_zero, sw_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · intro i hi2 hi2'
    have hi : i = 2 := by omega
    subst hi
    obtain ⟨B, hB0, hBc, ⟨b, hbB, hadj⟩, hBz, hBX⟩ := hcond2 2 (by omega) (by omega)
    exact ⟨B, hB0, hBc, ⟨b, hbB, by rw [sw_two]; exact hadj⟩, hBz,
      by simp only [show (2 : ℕ) - 1 = 1 from rfl, sw_X1]; exact hBX⟩
  · intro i hi1 hi2
    interval_cases i
    · intro hcon
      refine hcond3 1 (by omega) (by omega) ?_
      intro v hv
      obtain ⟨j, hj, rfl⟩ := hv
      have hj0 : j = 0 := by omega
      subst hj0
      have h := hcon (sw x 0) ⟨0, le_rfl, rfl⟩
      rw [sw_zero, sw_one] at h
      exact h.symm
    · simp only [sw_two, show (2 : ℕ) - 1 = 1 from rfl, sw_X1]
      exact hcond3 2 (by omega) (by omega)
  · intro j hj
    rw [sw_apply]
    exact hz _ (by split_ifs <;> omega)

omit [DecidableEq V] [Fintype V] in
private theorem sw_hyp [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    (h : HeightTwoHypothesis G z A₀ x Y) : HeightTwoHypothesis G z A₀ (sw x) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hsub, hanti, h0, h1, h2, hnb⟩ := h
  refine ⟨?_, hanti, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨ha, hb, hc, hd⟩ := hsub w hw
    exact ⟨ha, by rw [sw_zero]; exact hc, by rw [sw_one]; exact hb, by rw [sw_two]; exact hd⟩
  · rw [sw_zero]; exact h1
  · rw [sw_one]; exact h0
  · rw [sw_two]; exact h2
  · intro w hw hnadj
    rw [sw_two] at hnadj
    rw [sw_A1]
    exact hnb w hw hnadj

omit [DecidableEq V] [Fintype V] in
private theorem sw_concl [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    (h : HeightTwoConclusion G z A₀ x Y) : HeightTwoConclusion G z A₀ (sw x) Y := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hz, C, hW, h0, h1, hzC, hCsub⟩ := h
  refine ⟨hz, C, hW, by rw [sw_zero]; exact h1, by rw [sw_one]; exact h0, hzC, ?_⟩
  rw [sw_zero, sw_one, sw_A1]
  intro v hv
  rcases hCsub hv with hh | hh
  · refine Or.inl ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh ⊢
    tauto
  · exact Or.inr hh

omit [DecidableEq V] [Fintype V] in
private theorem sw_goodA [Finite V] {G : SimpleGraph V} {z : V} {A₀ : Set V} {x : ℕ → V} {Y : Set V}
    {y : V} {A : Set V} (h : IsGoodSet G z A₀ x Y y A) : IsGoodSet G z A₀ (sw x) Y y A := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hsub, hconn, h0, h1, h2, hY, hy⟩ := h
  exact ⟨by rw [sw_A1]; exact hsub, hconn, by rw [sw_zero]; exact h1,
    by rw [sw_one]; exact h0, by rw [sw_two]; exact h2,
    by simpa only [sw_two] using hY, hy⟩

/-! ### Main induction step -/

omit [DecidableEq V] [Fintype V] in
private theorem core [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ : Set V}
    (hframe : IsFrame G z A₀) {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {Y : Set V} (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard) :
    HeightTwoConclusion G z A₀ x Y := by
  classical
  have := Fintype.ofFinite V
  -- Assume `Y` is a counterexample of minimum size.
  by_contra hcex
  -- Find `y ∈ Y` adjacent to `z` with a neighbour in `A₁` such that `Y \ {y}` is empty or
  -- anticonnected.
  obtain ⟨y, hyY, hyz, hyA1, hY0⟩ := exists_hub_vertex_adj_z G z A₀ x Y hHyp ih
  -- Choose a minimal good subset `A ⊆ A₁`.
  obtain ⟨A, hA, hAmin⟩ := exists_minimal_isGoodSet hframe hws hHyp hyA1
  -- Choose a path `P` from `x 0` to `x 1` through `A` with either `x 2` complete to `Y \ {y}`
  -- or `(z :: P, Y \ {y})` a wheel with two `Y \ {y}`-complete interior vertices.
  obtain ⟨P, hP, hPint, hPlen, hchoice⟩ :=
    interludeChoice hG hframe hws hHyp ih hyY hyz hY0 hA
  have hx2noP :=
    hx2_noP hG hframe hws hHyp ih hyY hyz hY0 hA hAmin hcex hP hPint hPlen hchoice
  obtain ⟨f, hfA, _, hfP, hfadj, hfuniq⟩ :=
    interludeF hG hframe hws hHyp ih hyY hyz hY0 hA hAmin hcex hP hPint hPlen hx2noP
  rcases interludeUnique hG hframe hws hHyp ih hyY hyz hY0 hA hAmin hcex hP hPint hPlen
    hfA hfP with h0 | h1
  · -- By symmetry between `x 0` and `x 1`, reduce to the case of `x 1`.
    obtain ⟨f₁, hf₁A, hf₁adj, hf₁uniq⟩ := h0
    have hwsS : IsWheelSystem G z A₀ (sw x) 2 := sw_ws hws
    have hHypS : HeightTwoHypothesis G z A₀ (sw x) Y := sw_hyp hHyp
    have ihS : (∀ Y' : Set V, Y'.ncard < Y.ncard →
        HeightTwoHypothesis G z A₀ (sw x) Y' → HeightTwoConclusion G z A₀ (sw x) Y') ∧
        HeightTwoInduction G Y.ncard := by
      refine ⟨?_, ih.2⟩
      intro Y' hlt hH
      have hH' : HeightTwoHypothesis G z A₀ x Y' := by
        have hh := sw_hyp hH
        rwa [sw_sw] at hh
      exact sw_concl (ih.1 Y' hlt hH')
    have hAS : IsGoodSet G z A₀ (sw x) Y y A := sw_goodA hA
    have hAminS : ∀ B : Set V, IsGoodSet G z A₀ (sw x) Y y B → A.ncard ≤ B.ncard := by
      intro B hB
      refine hAmin B ?_
      have hh := sw_goodA hB
      rwa [sw_sw] at hh
    have hcexS : ¬ HeightTwoConclusion G z A₀ (sw x) Y := by
      intro hcon
      have hh := sw_concl hcon
      rw [sw_sw] at hh
      exact hcex hh
    have hPS : IsPathFrom G P.reverse (sw x 0) (sw x 1) := by
      rw [sw_zero, sw_one]; exact isPathFrom_reverse hP
    have hPintS : ∀ w ∈ interior P.reverse, w ∈ A := fun w hw =>
      hPint w (mem_interior_reverse.mp hw)
    have hPlenS : 3 ≤ P.reverse.length := by simpa using hPlen
    -- Reversing `P` permutes its interior, preserving the two `Y \ {y}`-complete vertices.
    have hchoiceS : VertexComplete G (sw x 2) (Y \ {y}) ∨
        (IsWheel G (z :: P.reverse) (Y \ {y}) ∧
          ∃ c ∈ interior P.reverse, ∃ d ∈ interior P.reverse, c ≠ d ∧
            VertexComplete G c (Y \ {y}) ∧ VertexComplete G d (Y \ {y})) := by
      rcases hchoice with h | ⟨h, c, hcI, d, hdI, hcd, hcY, hdY⟩
      · exact Or.inl (by rw [sw_two]; exact h)
      · exact Or.inr ⟨isWheel_congr' (hole_zP hwsS hAS.1 hPS hPintS hPlenS)
          (by simp only [List.length_cons, List.length_reverse])
          (fun v => by simp only [List.mem_cons, List.mem_reverse]) h,
          c, mem_interior_reverse.mpr hcI,
          d, mem_interior_reverse.mpr hdI, hcd, hcY, hdY⟩
    have hfCS : f ∉ P.reverse := by simpa using hfP
    have hfadjS : G.Adj (sw x 2) f := by rw [sw_two]; exact hfadj
    have hfuniqS : ∀ a ∈ A, G.Adj (sw x 2) a → a = f := by
      intro a ha hadj; rw [sw_two] at hadj; exact hfuniq a ha hadj
    have hf₁adjS : G.Adj (sw x 1) f₁ := by rw [sw_one]; exact hf₁adj
    have hf₁uniqS : ∀ a ∈ A, G.Adj (sw x 1) a → a = f₁ := by
      intro a ha hadj; rw [sw_one] at hadj; exact hf₁uniq a ha hadj
    exact endgameAt hG hframe hwsS hHypS ihS hyY hyz hY0 hAS hAminS hcexS hPS hPintS hPlenS
      hchoiceS hfA hfCS hfadjS hfuniqS hf₁A hf₁adjS hf₁uniqS
  · obtain ⟨f₁, hf₁A, hf₁adj, hf₁uniq⟩ := h1
    exact endgameAt hG hframe hws hHyp ih hyY hyz hY0 hA hAmin hcex hP hPint hPlen hchoice
      hfA hfP hfadj hfuniq hf₁A hf₁adj hf₁uniq

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `(z, A₀)` be a frame, and let `x₀, x₁, x₂` be a wheel system. Let `Y` be
an anticonnected set avoiding `z, x₀, x₁, x₂` such that `x₀` and `x₁` are `Y`-complete, `x₂` is not,
and every member of `Y` nonadjacent to `x₂` has a neighbour in `A₁` and is adjacent to `z`. Then `z`
is `Y`-complete, and there is a wheel with hub `Y` whose rim contains `x₀`, `x₁` and `z` and lies in
`{x₀, x₁, z} ∪ A₁`. This is statement 19.2 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem exists_wheel_of_heightTwo [Finite V] (G : SimpleGraph V) (hG : InF7 G)
    (z : V) (A₀ : Set V) (hframe : IsFrame G z A₀)
    (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V)
    (hYsub : ∀ y ∈ Y, y ≠ z ∧ y ≠ x 0 ∧ y ≠ x 1 ∧ y ≠ x 2)
    (hYanti : AnticonnectedSet G Y)
    (hx0 : VertexComplete G (x 0) Y) (hx1 : VertexComplete G (x 1) Y)
    (hx2 : ¬ VertexComplete G (x 2) Y)
    (hnb : ∀ y ∈ Y, ¬ G.Adj y (x 2) →
      (∃ a ∈ wheelSystemA G z A₀ x 1, G.Adj y a) ∧ G.Adj y z) :
    VertexComplete G z Y ∧
      ∃ C : List V, IsWheel G C Y ∧
        x 0 ∈ C ∧ x 1 ∈ C ∧ z ∈ C ∧
        {v : V | v ∈ C} ⊆ ({x 0, x 1, z} : Set V) ∪ wheelSystemA G z A₀ x 1 := by
  classical
  have := Fintype.ofFinite V
  refine heightTwoConclusion_of_induction_step
    (fun W _ _ G' z' A₀' x' Y' hG' hframe' hws' hHyp' ih' =>
      @core W inferInstance G' hG' z' A₀' hframe' x' hws' Y' hHyp' ih')
    Y.ncard V inferInstance inferInstance G z A₀ x Y hG hframe hws le_rfl
    ⟨hYsub, hYanti, hx0, hx1, hx2, hnb⟩

end PaperLib.PerfectGraph
