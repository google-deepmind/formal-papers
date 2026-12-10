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
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Construction
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.RungParity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.SelectedRungs
import Mathlib.Tactic.TypeStar

/-!
# Rungs and banisters are odd

In a Berge graph with no even prism, every rung of a step-connected strip has odd length, and so
does every banister. A rung and the banister close a hole, and two rungs of a step with the banister
form a prism.

## Main results

* `odd_rungs_and_odd_banister`: rungs and banisters are odd

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 11.3)
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-! ### Helper lemmas

Edge bookkeeping around a banister and the rungs of its strip. -/

section Helpers

variable {V : Type*}

/-- A path with two distinct ends has at least two vertices. -/
private theorem len_ge_two {G : SimpleGraph V} {P : List V} {x y : V}
    (hP : IsPathFrom G P x y) (hxy : x ≠ y) : 2 ≤ P.length := by
  have h0 : 0 < P.length := path_length_pos hP.1
  by_contra hcon
  have hone : P.length = 1 := by omega
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hone
  have h1 : c = x := Option.some_injective _ hP.2.1
  have h2 : c = y := Option.some_injective _ hP.2.2
  exact hxy (h1.symm.trans h2)

/-- The only edges between a banister `a₀-R₀-b₀` and a rung `a-R-b` are `a₀a` and `b₀b`. -/
private theorem banister_rung_edges {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ a b : V}
    {R₀ R : List V} (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr : IsRungOfStrip G A C B a R b) :
    ∀ u ∈ R₀, ∀ w ∈ R, (G.Adj u w ↔ (u = a₀ ∧ w = a) ∨ (u = b₀ ∧ w = b)) := by
  obtain ⟨hR₀path, -, hLS, hRS, hR₀int⟩ := hban
  intro u hu w hw
  constructor
  · intro hadj
    have hwS : w ∈ A ∪ B ∪ C := rung_mem_strip hr w hw
    by_cases hua : u = a₀
    · subst u
      refine Or.inl ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact hr.eq_left w hw hwA
      · exact absurd hadj (hLS.anticomplete w (Or.inl hwB))
      · exact absurd hadj (hLS.anticomplete w (Or.inr hwC))
    by_cases hub : u = b₀
    · subst u
      refine Or.inr ⟨rfl, ?_⟩
      rcases hwS with (hwA | hwB) | hwC
      · exact absurd hadj (hRS.anticomplete w (Or.inl hwA))
      · exact hr.eq_right w hw hwB
      · exact absurd hadj (hRS.anticomplete w (Or.inr hwC))
    · exact absurd hadj (hR₀int
        ((mem_interior_iff_of_pathFrom hR₀path).mpr ⟨hu, hua, hub⟩) hwS)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hLS.complete w hr.left_mem
    · exact hRS.complete w hr.right_mem

/-- If a banister has odd length in a Berge graph, then every rung of the strip has odd length. -/
private theorem rung_odd_of_banister_odd {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ a b : V} {R₀ R : List V}
    (hdAB : Disjoint A B) (hBerge : IsBerge G)
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hr : IsRungOfStrip G A C B a R b)
    (hodd0 : Odd (pathLength R₀)) :
    Odd (pathLength R) := by
  obtain ⟨hR₀path, hR₀out, hLS, hRS, -⟩ := id hban
  have haA : a ∈ A := hr.left_mem
  have hbB : b ∈ B := hr.right_mem
  have hne : a₀ ≠ b₀ := fun hc => hRS.anticomplete a (Or.inl haA) (hc ▸ hLS.complete a haA)
  have hab : a ≠ b := fun hc => Set.disjoint_left.mp hdAB haA (hc ▸ hbB)
  have hlen0 : 2 ≤ R₀.length := len_ge_two hR₀path hne
  have hlenR : 2 ≤ R.length := len_ge_two hr.isPathFrom hab
  have hRrev : IsPathFrom G R.reverse b a := isPathFrom_reverse hr.isPathFrom
  have hcross := banister_rung_edges hban hr
  have hhole : IsHoleList G (R₀ ++ R.reverse) := by
    refine glue_hole hR₀path hRrev ?_ ?_ ?_
    · intro x hx hx'
      exact hR₀out x hx (rung_mem_strip hr x (List.mem_reverse.mp hx'))
    · intro x hx y hy
      rw [hcross x hx y (List.mem_reverse.mp hy)]
      exact Or.comm
    · simp only [List.length_reverse]; omega
  have hev : Even ((R₀ ++ R.reverse).length) := hBerge.even_of_isHoleList hhole
  simp only [List.length_append, List.length_reverse] at hev
  rw [Nat.even_iff] at hev
  rw [Nat.odd_iff] at hodd0 ⊢
  simp only [pathLength.eq_1] at hodd0 ⊢
  omega

/-- A banister together with any step of a strip forms a prism, so the banister has odd length
when the graph is Berge with no even prism. -/
private theorem banister_odd [Finite V] {G : SimpleGraph V} {A C B : Set V}
    {a₀ b₀ a₁ b₁ a₂ b₂ : V} {R₀ R₁ R₂ : List V}
    (hdAB : Disjoint A B)
    (hban : IsBanister G A C B a₀ R₀ b₀)
    (hStep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hBerge : IsBerge G)
    (hNoEven : ¬ ∃ (alpha beta : Fin 3 → V) (P₁ P₂ P₃ : List V),
      IsEvenPrism G alpha beta P₁ P₂ P₃) :
    Odd (pathLength R₀) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hR₀path, -, hLS, hRS, -⟩ := id hban
  obtain ⟨hr₁, hr₂, -, hcross12⟩ := hStep
  have ha₁A : a₁ ∈ A := hr₁.left_mem
  have hb₁B : b₁ ∈ B := hr₁.right_mem
  have ha₂A : a₂ ∈ A := hr₂.left_mem
  have hb₂B : b₂ ∈ B := hr₂.right_mem
  have hAdj_a0a1 : G.Adj a₀ a₁ := hLS.complete a₁ ha₁A
  have hAdj_a0a2 : G.Adj a₀ a₂ := hLS.complete a₂ ha₂A
  have hAdj_a1a2 : G.Adj a₁ a₂ :=
    (hcross12 a₁ (isPathFrom_ends_mem hr₁.isPathFrom).1
      a₂ (isPathFrom_ends_mem hr₂.isPathFrom).1).mpr (Or.inl ⟨rfl, rfl⟩)
  have hAdj_b0b1 : G.Adj b₀ b₁ := hRS.complete b₁ hb₁B
  have hAdj_b0b2 : G.Adj b₀ b₂ := hRS.complete b₂ hb₂B
  have hAdj_b1b2 : G.Adj b₁ b₂ :=
    (hcross12 b₁ (isPathFrom_ends_mem hr₁.isPathFrom).2
      b₂ (isPathFrom_ends_mem hr₂.isPathFrom).2).mpr (Or.inr ⟨rfl, rfl⟩)
  have hne_AB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hc =>
    Set.disjoint_left.mp hdAB hx (hc ▸ hy)
  have hne_a0B : ∀ y ∈ B, a₀ ≠ y := fun y hy hc => hLS.notMem (hc ▸ Or.inl (Or.inr hy))
  have hne_Ab0 : ∀ x ∈ A, x ≠ b₀ := fun x hx hc => hRS.notMem (hc ▸ Or.inl (Or.inl hx))
  have hne_a0b0 : a₀ ≠ b₀ := fun hc => hRS.anticomplete a₁ (Or.inl ha₁A) (hc ▸ hAdj_a0a1)
  have hprism : FormPrism G ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ :=
    formPrism_of_data
      hAdj_a0a1 hAdj_a0a2 hAdj_a1a2 hAdj_b0b1 hAdj_b0b2 hAdj_b1b2
      hne_a0b0 (hne_a0B b₁ hb₁B) (hne_a0B b₂ hb₂B)
      (hne_Ab0 a₁ ha₁A) (hne_AB a₁ ha₁A b₁ hb₁B) (hne_AB a₁ ha₁A b₂ hb₂B)
      (hne_Ab0 a₂ ha₂A) (hne_AB a₂ ha₂A b₁ hb₁B) (hne_AB a₂ ha₂A b₂ hb₂B)
      hR₀path hr₁.isPathFrom hr₂.isPathFrom
      (banister_rung_edges hban hr₁) (banister_rung_edges hban hr₂) hcross12
  have hpar := formPrism_rungs_same_parity G hBerge
    ![a₀, a₁, a₂] ![b₀, b₁, b₂] R₀ R₁ R₂ hprism
  have hnotEven0 : ¬ Even (pathLength R₀) := fun he0 =>
    hNoEven ⟨![a₀, a₁, a₂], ![b₀, b₁, b₂], R₀, R₁, R₂, hprism, he0, hpar.1.mp he0, hpar.2.mp he0⟩
  exact Nat.not_even_iff_odd.mp hnotEven0

end Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- Let `G` be Berge with no even prism, let `(A, C, B)` be a step-connected strip, and let
`a₀-R₀-b₀` be a banister. Then every rung of the strip has odd length, and `R₀` has odd length. This
is statement 11.3 of Chudnovsky, Robertson, Seymour and Thomas (2006). -/
theorem odd_rungs_and_odd_banister [Finite V] (G : SimpleGraph V) (hG : IsBerge G)
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (A C B : Set V) (hS : StepConnected G A C B)
    (a₀ b₀ : V) (R₀ : List V) (hban : IsBanister G A C B a₀ R₀ b₀) :
    (∀ (a : V) (p : List V) (b : V), IsRungOfStrip G A C B a p b → Odd (pathLength p)) ∧
      Odd (pathLength R₀) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨hdAB, -, -⟩, ⟨hAne, -⟩, -, hinstep, -⟩ := hS
  obtain ⟨x, hx⟩ := hAne
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hStep, -⟩ := hinstep x (Or.inl (Or.inl hx))
  have hodd0 : Odd (pathLength R₀) := banister_odd hdAB hban hStep hG hprism
  refine ⟨?_, hodd0⟩
  intro a p b hr
  exact rung_odd_of_banister_odd hdAB hG hban hr hodd0

end PaperLib.PerfectGraph
