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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.OddPathCompleteEnds
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CompleteRimVertices.RimHole
import Mathlib.Tactic.TypeStar

/-!
# A late neighbour of the third term

Suppose `x₀` is adjacent to `x₂` and the last neighbour of `x₂` on `P` is `pᵢ` with `2 ≤ i < n`.
Then `x₀-x₂-pᵢ-⋯-pₙ-x₁` is an odd path of length at least five. Applying the result on odd paths
with complete ends, first with `Y ∪ {z}` and then with `Y`, gives a `Y`-complete edge of `z-P`. This
contradicts the step on complete rim vertices.

## Main results

* `false_of_late_last_neighbour`: the contradiction

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Builds the odd cut path `x₀ :: x₂ :: P.drop i` of length at least five when `pᵢ` is the last
neighbour of `x₂` on `P`. -/
private theorem isPathFrom_odd_cut [Finite V] {G : SimpleGraph V} (hG : InF7 G)
    {z : V} {A₀ : Set V} {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hPlen : 3 ≤ P.length)
    (h02 : G.Adj (x 0) (x 2)) {i : ℕ} (hi : 2 ≤ i) (hil : i + 2 < P.length)
    (hmax : ∀ (j : ℕ) (hj : j < P.length), i ≤ j → (G.Adj (x 2) (P[j]'hj) ↔ j = i)) :
    IsPathFrom G (x 0 :: x 2 :: P.drop i) (x 0) (x 1) ∧
      6 ≤ (x 0 :: x 2 :: P.drop i).length ∧
      Odd (pathLength (x 0 :: x 2 :: P.drop i)) ∧
      z ∉ P ∧
      (∀ a ∈ P.drop i, a ∈ P ∧ a ≠ x 0 ∧ ¬ G.Adj (x 0) a) := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have ⟨hPl, hPhead, hPlast⟩ := hP
  have ⟨_, hPnd, _⟩ := hPl
  obtain ⟨hCrim, _⟩ := isHoleList_rim_of_path hBerge hws hP hPint hPlen
  have ⟨_, hCrimNd, _⟩ := hCrim
  have hzP : z ∉ P := (List.nodup_cons.mp hCrimNd).1
  have hzx : ∀ j ≤ 2, G.Adj z (x j) := hws.adj
  have h0 := getElem_zero_of_head? hPhead (by omega)
  have h2P : x 2 ∉ P := by
    intro h2
    have h21 : x 2 ≠ x 1 := fun he => by have := hws.inj 2 (by omega) 1 (by omega) he; omega
    exact wheelSystemA_no_z _
      (hPint _ ((mem_interior_iff_of_pathFrom hP).mpr ⟨h2, h02.ne.symm, h21⟩))
      (hzx 2 (by omega))
  have hS : IsPathFrom G (P.drop i) (P[i]'(by omega)) (x 1) :=
    ⟨isPathList_drop hPl (by omega),
      by rw [List.head?_drop, List.getElem?_eq_getElem (by omega)],
      by rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hPlast⟩
  have hSmem : ∀ a ∈ P.drop i, a ∈ P ∧ a ≠ x 0 ∧ ¬ G.Adj (x 0) a := by
    intro a ha
    obtain ⟨j, hj, he⟩ := List.mem_drop_iff_getElem.mp ha
    have hji : i + j < P.length := by omega
    refine ⟨List.mem_of_mem_drop ha, ?_, ?_⟩
    · intro heq
      have := hPnd.getElem_inj_iff.mp (he.trans (heq.trans h0.symm))
      omega
    · rw [← he, ← h0]
      exact path_not_adj_of_gap hPl (by omega) hji (by omega) (by omega)
  have h2S : IsPathFrom G (x 2 :: P.drop i) (x 2) (x 1) := by
    refine isPathFrom_cons hS ((hmax i (by omega) le_rfl).mpr rfl)
      (fun hm => h2P (List.mem_of_mem_drop hm)) ?_
    intro a ha hne hadj
    obtain ⟨j, hj, he⟩ := List.mem_drop_iff_getElem.mp ha
    have hji : i + j < P.length := by omega
    have heq := (hmax (i + j) hji (by omega)).mp (he ▸ hadj)
    exact hne (he.symm.trans (hPnd.getElem_inj_iff.mpr heq))
  have hT : IsPathFrom G (x 0 :: x 2 :: P.drop i) (x 0) (x 1) := by
    refine isPathFrom_cons h2S h02 ?_ ?_
    · rintro ha
      rcases List.mem_cons.mp ha with he | he
      · exact h02.ne he
      · exact (hSmem _ he).2.1 rfl
    · intro a ha hne
      rcases List.mem_cons.mp ha with he | he
      · exact (hne he).elim
      · exact (hSmem a he).2.2
  have hC : IsHoleList G (z :: x 2 :: P.drop i) :=
    isHoleList_cons_cons_drop hP hPint (fun a ha => wheelSystemA_no_z a ha)
      (hzx 1 (by omega)) (hzx 2 (by omega)) hzP h2P (by omega) (by omega) hmax
  obtain ⟨k, hk⟩ := hBerge.even_of_isHoleList hC
  simp only [holeLength, List.length_cons, List.length_drop] at hk
  refine ⟨hT, by simp only [List.length_cons, List.length_drop]; omega,
    ⟨k - 1, by simp only [pathLength, List.length_cons, List.length_drop]; omega⟩, hzP, hSmem⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system, and let `Y` satisfy the hypotheses of
the height-two theorem while its conclusion fails. Let `P = x₀-p₁-⋯-pₙ-x₁` be a path with interior
in `A₁` and at least three vertices, and suppose `x₀` is adjacent to `x₂`. Then the last neighbour
of `x₂` on `P` is not `pᵢ` for any `i` with `2 ≤ i < n`. -/
theorem false_of_late_last_neighbour [Finite V] {G : SimpleGraph V} (hG : InF7 G) {z : V} {A₀ :
    Set V}
    {x : ℕ → V} (hws : IsWheelSystem G z A₀ x 2) {Y : Set V}
    (hHyp : HeightTwoHypothesis G z A₀ x Y) (hcex : ¬ HeightTwoConclusion G z A₀ x Y)
    {P : List V} (hP : IsPathFrom G P (x 0) (x 1))
    (hPint : ∀ w ∈ interior P, w ∈ wheelSystemA G z A₀ x 1) (hPlen : 3 ≤ P.length)
    (h02 : G.Adj (x 0) (x 2)) {i : ℕ} (hi : 2 ≤ i) (hil : i + 2 < P.length)
    (hmax : ∀ (j : ℕ) (hj : j < P.length), i ≤ j → (G.Adj (x 2) (P[j]'hj) ↔ j = i)) :
    False := by
  have := Fintype.ofFinite V
  classical
  have ⟨⟨hF5, _⟩, _⟩ := hG
  have ⟨⟨⟨hBerge, _⟩, _⟩, _⟩ := hF5
  have ⟨hYsub, hYanti, hYx0, hYx1, hYx2, _⟩ := hHyp
  have hzx : ∀ j ≤ 2, G.Adj z (x j) := hws.adj
  obtain ⟨hT, hTlen, hTodd, hzP, hSmem⟩ :=
    isPathFrom_odd_cut hG hws hP hPint hPlen h02 hi hil hmax
  have hSA : ∀ a ∈ P.drop i, a ≠ x 1 → a ∈ wheelSystemA G z A₀ x 1 := fun a ha ha1 =>
    hPint a ((mem_interior_iff_of_pathFrom hP).mpr ⟨(hSmem a ha).1, (hSmem a ha).2.1, ha1⟩)
  have hTout : ∀ a ∈ x 0 :: x 2 :: P.drop i, a ∉ Y ∧ a ≠ z := by
    intro a ha
    simp only [List.mem_cons] at ha
    rcases ha with rfl | rfl | he
    · exact ⟨fun ha => let ⟨_, hne0, _, _⟩ := hYsub _ ha; hne0 rfl, (hzx 0 (by omega)).ne.symm⟩
    · exact ⟨fun ha => let ⟨_, _, _, hne2⟩ := hYsub _ ha; hne2 rfl, (hzx 2 (by omega)).ne.symm⟩
    · refine ⟨?_, fun heq => hzP (heq ▸ (hSmem a he).1)⟩
      by_cases ha1 : a = x 1
      · rw [ha1]; exact fun ha => let ⟨_, _, hne1, _⟩ := hYsub _ ha; hne1 rfl
      · exact not_mem_hub_of_mem_wheelSystemA hHyp (hSA a he ha1)
  have h0c : VertexComplete G (x 0) (Y ∪ {z}) := by
    rintro a (ha | rfl)
    · exact hYx0 a ha
    · exact (hzx 0 (by omega)).symm
  have h1c : VertexComplete G (x 1) (Y ∪ {z}) := by
    rintro a (ha | rfl)
    · exact hYx1 a ha
    · exact (hzx 1 (by omega)).symm
  have hzY : VertexComplete G z Y := by
    by_contra hn
    obtain ⟨w, hw, hnw⟩ : ∃ w ∈ Y, ¬ G.Adj z w := by
      simpa only [VertexComplete, not_forall, exists_prop] using hn
    have hanti : AnticonnectedSet G (Y ∪ {z}) :=
      connectedSet_union_singleton hYanti ⟨w, hw, ⟨fun he => (hYsub w hw).1 he.symm, hnw⟩⟩
    have honly : ∀ a ∈ x 0 :: x 2 :: P.drop i,
        VertexComplete G a (Y ∪ {z}) → a = x 0 ∨ a = x 1 := by
      intro a ha hc
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | he
      · exact Or.inl rfl
      · exact (hYx2 fun b hb => hc b (Or.inl hb)).elim
      · by_cases ha1 : a = x 1
        · exact Or.inr ha1
        · exact (wheelSystemA_no_z a (hSA a he ha1) (hc z (Or.inr rfl)).symm).elim
    have hXP : Y ∪ {z} ⊆ {a : V | a ∈ x 0 :: x 2 :: P.drop i}ᶜ := by
      rintro a (ha | ha) hm
      · exact (hTout a hm).1 ha
      · exact (hTout a hm).2 ha
    rcases complete_edge_or_short_of_odd_path G hF5 _ _ _ hT hTodd
        _ hXP hanti h0c h1c with ⟨u, hu, v, hv, he⟩ | ⟨h3, _⟩
    · rcases honly u hu he.2.1 with rfl | rfl <;> rcases honly v hv he.2.2 with rfl | rfl
      · exact G.irrefl he.1
      · exact x0_not_adj_x1 hws he.1
      · exact x0_not_adj_x1 hws he.1.symm
      · exact G.irrefl he.1
    · simp only [pathLength] at h3; omega
  have hXP : Y ⊆ {a : V | a ∈ x 0 :: x 2 :: P.drop i}ᶜ := fun a ha hm => (hTout a hm).1 ha
  rcases complete_edge_or_short_of_odd_path G hF5 _ _ _ hT hTodd
      _ hXP hYanti hYx0 hYx1 with ⟨u, hu, v, hv, he⟩ | ⟨h3, _⟩
  · have hmem : ∀ a ∈ x 0 :: x 2 :: P.drop i, VertexComplete G a Y → a ∈ P := by
      intro a ha hc
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | he
      · exact mem_of_head?_eq_some hP.2.1
      · exact (hYx2 hc).elim
      · exact (hSmem a he).1
    exact hcex (heightTwoConclusion_of_completeEdge hBerge hws hHyp hzY hP hPint hPlen
      (hmem u hu he.2.1) (hmem v hv he.2.2) he)
  · simp only [pathLength] at h3; omega

end PaperLib.PerfectGraph
