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
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.CommonFacts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.WheelSystem.HeightTwo.SecondHubCase
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# No smaller set meets all four

Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y` satisfy
the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub, also
inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or anticonnected,
and let `A ⊆ A₁` be a good set of minimum size. This file shows that the only connected subset of
`A` that contains neighbours of `x₀`, `x₁`, `x₂` and `y` is `A` itself.

## Main results

* `eq_of_connected_subset_with_four_neighbours`: the subset is `A`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be in `F₇`, let `x₀, x₁, x₂` be a wheel system for the frame `(z, A₀)`, and let `Y`
satisfy the hypotheses of the height-two theorem. Assume the theorem holds for every smaller hub,
also inside induced subgraphs. Let `y ∈ Y` be adjacent to `z` with `Y₀ = Y \ {y}` empty or
anticonnected, and let `A ⊆ A₁` be a good set of minimum size. If `F ⊆ A` is connected and contains
neighbours of `x₀`, `x₁`, `x₂` and `y`, then `F = A`. -/
theorem eq_of_connected_subset_with_four_neighbours [Finite V] (G : SimpleGraph V) (hG : InF7 G) (z
    : V) (A₀ : Set V)
    (hframe : IsFrame G z A₀) (x : ℕ → V) (hws : IsWheelSystem G z A₀ x 2)
    (Y : Set V) (hHyp : HeightTwoHypothesis G z A₀ x Y)
    (ih : (∀ Y' : Set V, Y'.ncard < Y.ncard → HeightTwoHypothesis G z A₀ x Y' → HeightTwoConclusion
        G z A₀ x Y') ∧
      HeightTwoInduction G Y.ncard)
    (y : V) (hyY : y ∈ Y) (hyz : G.Adj y z)
    (hY0 : Y \ {y} = ∅ ∨ AnticonnectedSet G (Y \ {y}))
    (A : Set V) (hA : IsGoodSet G z A₀ x Y y A)
    (hAmin : ∀ B : Set V, IsGoodSet G z A₀ x Y y B → A.ncard ≤ B.ncard) :
    ∀ F : Set V, F ⊆ A → ConnectedSet G F →
      (∃ a ∈ F, G.Adj (x 0) a) → (∃ a ∈ F, G.Adj (x 1) a) → (∃ a ∈ F, G.Adj (x 2) a) →
      (∃ a ∈ F, G.Adj y a) → F = A := by
  classical
  have := Fintype.ofFinite V
  intro F hFA hFconn hF0 hF1 hF2 hFy
  by_contra hFneA
  have hlt : F.ncard < A.ncard :=
    Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hFA, hFneA⟩) (Set.toFinite A)
  have hbad : ∃ w ∈ Y, ¬ G.Adj w (x 2) ∧ ∀ a ∈ F, ¬ G.Adj w a := by
    by_contra hcon
    push Not at hcon
    have hFgood : IsGoodSet G z A₀ x Y y F :=
      ⟨hFA.trans hA.1, hFconn, hF0, hF1, hF2, (fun w hw hw2 => hcon w hw hw2), hFy⟩
    have := hAmin F hFgood
    omega
  obtain ⟨w₀, hw₀Y, hw₀2, hw₀F⟩ := hbad
  obtain ⟨by₀, hby₀F, hby₀⟩ := hFy
  have hw₀y : w₀ ≠ y := by rintro rfl; exact hw₀F by₀ hby₀F hby₀
  have hw₀Y0 : w₀ ∈ Y \ {y} := ⟨hw₀Y, by simpa using hw₀y⟩
  have hx2nc : ¬ VertexComplete G (x 2) (Y \ {y}) := fun hcon => hw₀2 (hcon w₀ hw₀Y0).symm
  rcases third_term_complete_or_rim_path G hG z A₀ hframe x hws Y hHyp ih y hyY hyz hY0 A hA
      with
    hL | ⟨-, P, hP, hPint, hcard⟩
  · exact hx2nc hL.1
  obtain ⟨c, hcI, d, hdI, hcd, hcY, hdY⟩ :=
    exists_two_complete_interior hws hA.1 hP hPint hcard
  have hcA : c ∈ A := hPint c hcI
  have hdA : d ∈ A := hPint d hdI
  obtain ⟨f, ⟨hfA, hfF⟩, hfconn⟩ :=
    exists_noncut_outside hA.2.1 hFconn hFA hFneA ⟨by₀, hby₀F⟩
  have hFsub' : F ⊆ A \ {f} := by
    intro v hv
    refine ⟨hFA hv, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro h
    exact hfF (h ▸ hv)
  have hgood : IsGoodSet G z A₀ x Y y (A \ {f}) := by
    refine ⟨Set.sdiff_subset.trans hA.1, hfconn, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨a, haF, ha⟩ := hF0; exact ⟨a, hFsub' haF, ha⟩
    · obtain ⟨a, haF, ha⟩ := hF1; exact ⟨a, hFsub' haF, ha⟩
    · obtain ⟨a, haF, ha⟩ := hF2; exact ⟨a, hFsub' haF, ha⟩
    · intro v hvY hv2
      by_cases hvy : v = y
      · exact ⟨by₀, hFsub' hby₀F, by rw [hvy]; exact hby₀⟩
      · have hvY0 : v ∈ Y \ {y} := ⟨hvY, by simpa using hvy⟩
        by_cases hcf : c = f
        · refine ⟨d, ⟨hdA, ?_⟩, (hdY v hvY0).symm⟩
          simp only [Set.mem_singleton_iff]
          intro h
          exact hcd (hcf.trans h.symm)
        · exact ⟨c, ⟨hcA, by simpa using hcf⟩, (hcY v hvY0).symm⟩
    · exact ⟨by₀, hFsub' hby₀F, hby₀⟩
  have hle := hAmin _ hgood
  have hdc : (A \ {f}).ncard = A.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hfA
  have hpos : 0 < A.ncard := (Set.ncard_pos (Set.toFinite A)).mpr ⟨f, hfA⟩
  omega

end PaperLib.PerfectGraph
