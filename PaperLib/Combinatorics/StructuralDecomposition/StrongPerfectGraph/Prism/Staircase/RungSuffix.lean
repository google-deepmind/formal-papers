/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.EvenPrism.SingleVertexAttachments
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.AdjoinLeftEnd
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Joining an outside path to a rung

Let `q` be a path outside a maximal staircase from `p₁` to `p₂`, where `p₁` sees `a₀` and `a₂`, and
`p₂` sees a vertex of the rung `R₁` other than `a₁`. Take the last neighbour of `p₂` on `R₁`. The
path followed by the rest of `R₁` is a new rung that forms a step with `R₂`. So `p₁` can be added to
`A` and the rest of `q` to `C`, contrary to maximality. This file proves this, and the same with `A`
and `B` exchanged.

## Main results

* `false_of_path_from_left_ends`: the left version
* `false_of_path_from_right_ends`: the right version

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}
/-- Gluing an outside path `q` from `p₁` to `p₂` with a proper suffix `R₁.drop k` forms a step
with `R₂` in the enlarged strip `(A ∪ {p₁}, C ∪ (q \ {p₁}), B)`. -/
private theorem isStep_adjoin_rung_suffix
    {G : SimpleGraph V} {A C B : Set V} {a₁ b₁ a₂ b₂ p₁ : V} {R₁ R₂ q : List V} {k : ℕ}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    (hpout : p₁ ∉ A ∪ B ∪ C) (hqstrip : ∀ x ∈ q, x ∉ A ∪ B ∪ C)
    (hpa₂ : G.Adj p₁ a₂)
    (hcross₂ : ∀ x ∈ q, ∀ z ∈ R₂, G.Adj x z ↔ x = p₁ ∧ z = a₂)
    (hSufSub : ∀ z ∈ R₁.drop k, z ∈ R₁) (hSufNe : ∀ z ∈ R₁.drop k, z ≠ a₁)
    (hT : IsPathFrom G (q ++ R₁.drop k) p₁ b₁) :
    IsStep G (A ∪ {p₁}) (C ∪ {x | x ∈ q ∧ x ≠ p₁}) B p₁ (q ++ R₁.drop k) b₁ a₂ R₂ b₂ := by
  have hb₁R := List.mem_of_mem_getLast? hstep.rung₁.isPathFrom.getLast?_eq
  have hb₂R := List.mem_of_mem_getLast? hstep.rung₂.isPathFrom.getLast?_eq
  have hnewrung : IsRungOfStrip G (A ∪ {p₁}) (C ∪ {x | x ∈ q ∧ x ≠ p₁}) B
      p₁ (q ++ R₁.drop k) b₁ := by
    refine ⟨hT, Or.inr rfl, hstep.rung₁.right_mem, ?_, ?_, ?_⟩
    · rintro z hz (hzA | he)
      · rcases List.mem_append.mp hz with hzq | hzS
        · exact (hqstrip z hzq (Or.inl (Or.inl hzA))).elim
        · exact (hSufNe z hzS (hstep.rung₁.eq_left z (hSufSub z hzS) hzA)).elim
      · exact he
    · intro z hz hzB
      rcases List.mem_append.mp hz with hzq | hzS
      · exact (hqstrip z hzq (Or.inl (Or.inr hzB))).elim
      · exact hstep.rung₁.eq_right z (hSufSub z hzS) hzB
    · intro z hz
      obtain ⟨hzmem, hzp₁, hzb₁⟩ := (mem_interior_iff_of_pathFrom hT).1 hz
      rcases List.mem_append.mp hzmem with hzq | hzS
      · exact Or.inr ⟨hzq, hzp₁⟩
      · exact Or.inl (hstep.rung₁.interior_mem z
          ((mem_interior_iff_of_pathFrom hstep.rung₁.isPathFrom).2
            ⟨hSufSub z hzS, hSufNe z hzS, hzb₁⟩))
  refine ⟨hnewrung, isRungOfStrip_adjoin_left hpout hstep.rung₂, ?_, ?_⟩
  · intro z hz hz₂
    rcases List.mem_append.mp hz with hzq | hzS
    · exact hqstrip z hzq (IsRungOfStrip.mem_strip hstep.rung₂ z hz₂)
    · exact hstep.disjoint z (hSufSub z hzS) hz₂
  · intro x hx z hz
    constructor
    · intro hadj
      rcases List.mem_append.mp hx with hxq | hxS
      · exact Or.inl ((hcross₂ x hxq z hz).1 hadj)
      · rcases (hstep.adj_iff x (hSufSub x hxS) z hz).1 hadj with h | h
        · exact (hSufNe x hxS h.1).elim
        · exact Or.inr h
    · rintro (⟨hx', hz'⟩ | ⟨hx', hz'⟩)
      · exact hx' ▸ hz' ▸ hpa₂
      · exact hx' ▸ hz' ▸ (hstep.adj_iff b₁ hb₁R b₂ hb₂R).2 (Or.inr ⟨rfl, rfl⟩)

/-- Let the staircase be maximal with a step `a₁-R₁-b₁, a₂-R₂-b₂`, and let `q` be a path outside it
from `p₁` to `p₂`. Suppose `p₁` sees `a₀` and `a₂`, `p₂` has a neighbour in `R₁ \ {a₁}`, and apart
from `a₁` the only edges between `q` and the three rungs go from `p₁` to `a₀, a₂` or from `p₂` to
`R₁`. Then we get a contradiction. -/
theorem false_of_path_from_left_ends
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {q : List V} {p₁ p₂ : V} (hq : IsPathFrom G q p₁ p₂)
    (hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀)
    (hpa₀ : G.Adj p₁ a₀) (hpa₂ : G.Adj p₁ a₂)
    (hattach : ∃ y ∈ R₁, y ≠ a₁ ∧ G.Adj p₂ y)
    (honly : ∀ x ∈ q, ∀ z ∈
      ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}),
      z ≠ a₁ → G.Adj x z →
        (x = p₁ ∧ (z = a₀ ∨ z = a₂)) ∨ (x = p₂ ∧ z ∈ R₁)) : False := by
  classical
  have hban := hMax.1.isBanister
  have hpq := List.mem_of_mem_head? hq.head?_eq
  have hpout : p₁ ∉ A ∪ B ∪ C := fun hp => hqout p₁ hpq (Or.inr hp)
  have hqstrip : ∀ x ∈ q, x ∉ A ∪ B ∪ C := fun x hx h => hqout x hx (Or.inr h)
  have ha₀R := List.mem_of_mem_head? hban.isPathFrom.head?_eq
  have ha₁R := List.mem_of_mem_head? hstep.rung₁.isPathFrom.head?_eq
  have ha₂R := List.mem_of_mem_head? hstep.rung₂.isPathFrom.head?_eq
  have ha₀not₁ : a₀ ∉ R₁ := fun hm =>
      hban.notMem a₀ ha₀R (IsRungOfStrip.mem_strip hstep.rung₁ a₀ hm)
  have ha₀not₂ : a₀ ∉ R₂ := fun hm =>
      hban.notMem a₀ ha₀R (IsRungOfStrip.mem_strip hstep.rung₂ a₀ hm)
  have ha₂not₁ : a₂ ∉ R₁ := fun hm => hstep.disjoint a₂ hm ha₂R
  have ha₁not₂ : a₁ ∉ R₂ := hstep.disjoint a₁ ha₁R
  have hcross₀ : ∀ x ∈ q, ∀ z ∈ R₀, G.Adj x z ↔ x = p₁ ∧ z = a₀ := by
    intro x hx z hz
    have hzne : z ≠ a₁ := fun he =>
      hban.notMem z hz (he ▸ IsRungOfStrip.mem_strip hstep.rung₁ z (he ▸ ha₁R))
    refine ⟨fun hadj => ?_, fun ⟨rfl, rfl⟩ => hpa₀⟩
    rcases honly x hx z (Or.inr hz) hzne hadj with ⟨he, hz₀ | hz₂⟩ | ⟨_, hz₁⟩
    · exact ⟨he, hz₀⟩
    · exact (hban.notMem z hz (hz₂ ▸ IsRungOfStrip.mem_strip hstep.rung₂ z (hz₂ ▸ ha₂R))).elim
    · exact (hban.notMem z hz (IsRungOfStrip.mem_strip hstep.rung₁ z hz₁)).elim
  have hcross₂ : ∀ x ∈ q, ∀ z ∈ R₂, G.Adj x z ↔ x = p₁ ∧ z = a₂ := by
    intro x hx z hz
    refine ⟨fun hadj => ?_, fun ⟨rfl, rfl⟩ => hpa₂⟩
    rcases honly x hx z (Or.inl (Or.inr hz)) (fun he => ha₁not₂ (he ▸ hz)) hadj with
      ⟨he, hz₀ | hz₂⟩ | ⟨_, hz₁⟩
    · exact (ha₀not₂ (hz₀ ▸ hz)).elim
    · exact ⟨he, hz₂⟩
    · exact (hstep.disjoint z hz₁ hz).elim
  obtain ⟨y, hyR, hya, hp₂y⟩ := hattach
  obtain ⟨k, hk, hSuf, hp₂k, hSufSub, hlast, haSuf, hmax⟩ :=
    exists_last_attachment hstep.rung₁.isPathFrom ⟨y, hyR, hp₂y⟩
  have haNotSuf : a₁ ∉ R₁.drop k := fun ha => by
    have hfirst := getElem_zero_of_head? hstep.rung₁.isPathFrom.head?_eq
      (path_length_pos hstep.rung₁.isPathFrom.isPathList)
    have hkzero : k = 0 := hstep.rung₁.isPathFrom.nodup.getElem_inj_iff.mp
      ((haSuf.mp ha).trans hfirst.symm)
    obtain ⟨j, hj, hjy⟩ := List.getElem_of_mem hyR
    have hjle := hmax j hj (hjy ▸ hp₂y)
    have hjzero : j = 0 := by omega
    have hsame : R₁[j]'hj = R₁[0]'(path_length_pos hstep.rung₁.isPathFrom.isPathList) := by
      congr 1
    exact hya (hjy.symm.trans (hsame.trans hfirst))
  have hSufNe : ∀ z ∈ R₁.drop k, z ≠ a₁ := fun z hz he => haNotSuf (he ▸ hz)
  have hqSuf : ∀ x ∈ q, ∀ z ∈ R₁.drop k, G.Adj x z ↔ x = p₂ ∧ z = R₁[k]'hk := by
    intro x hx z hz
    have hzR := hSufSub z hz
    refine ⟨fun hadj => ?_, fun ⟨hx', hz'⟩ => hx' ▸ hz' ▸ hp₂k⟩
    rcases honly x hx z (Or.inl (Or.inl hzR)) (hSufNe z hz) hadj with
      ⟨_, he | he⟩ | ⟨hxp, _⟩
    · exact (ha₀not₁ (he ▸ hzR)).elim
    · exact (ha₂not₁ (he ▸ hzR)).elim
    · exact ⟨hxp, hlast z hz (hxp ▸ hadj)⟩
  have hT : IsPathFrom G (q ++ R₁.drop k) p₁ b₁ := glue_path hq hSuf
    (fun x hx hm => hqstrip x hx (IsRungOfStrip.mem_strip hstep.rung₁ x (hSufSub x hm))) hqSuf
  have hnewstep := isStep_adjoin_rung_suffix hstep hpout hqstrip hpa₂ hcross₂ hSufSub hSufNe hT
  have hSnew := stepConnected_adjoin_left hMax.1.stepConnected p₁ {x | x ∈ q ∧ x ≠ p₁}
    hpout (fun z hz => hqstrip z hz.1) (fun h => h.2 rfl)
    b₁ a₂ b₂ (q ++ R₁.drop k) R₂ hstep.rung₂.left_mem hnewstep
    (fun z hz => List.mem_append_left _ hz.1)
  exact false_of_stepConnected_adjoin_left hMax hpq hqout hSnew hcross₀

/-- The version of `false_of_path_from_left_ends` with `A` and `B` exchanged: `p₁` sees `b₀` and
`b₂`, and `p₂` has a neighbour in `R₁ \ {b₁}`. It follows by reversing both rungs and the banister.
-/
theorem false_of_path_from_right_ends
    {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hMax : MaximalStaircase G A C B a₀ R₀ b₀)
    {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (hstep : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂)
    {q : List V} {p₁ p₂ : V} (hq : IsPathFrom G q p₁ p₂)
    (hqout : ∀ x ∈ q, x ∉ staircaseVertices A C B R₀)
    (hpb₀ : G.Adj p₁ b₀) (hpb₂ : G.Adj p₁ b₂)
    (hattach : ∃ y ∈ R₁, y ≠ b₁ ∧ G.Adj p₂ y)
    (honly : ∀ x ∈ q, ∀ z ∈
      ({z : V | z ∈ R₁} ∪ {z : V | z ∈ R₂} ∪ {z : V | z ∈ R₀}),
      z ≠ b₁ → G.Adj x z →
        (x = p₁ ∧ (z = b₀ ∨ z = b₂)) ∨ (x = p₂ ∧ z ∈ R₁)) : False := by
  classical
  have rung_rev : ∀ {a b : V} {R : List V}, IsRungOfStrip G A C B a R b →
      IsRungOfStrip G B C A b R.reverse a := by
    intro a b R h
    exact ⟨isPathFrom_reverse h.isPathFrom, h.right_mem, h.left_mem,
      fun z hz => h.eq_right z (List.mem_reverse.mp hz),
      fun z hz => h.eq_left z (List.mem_reverse.mp hz),
      fun z hz => h.interior_mem z (mem_interior_reverse.mp hz)⟩
  have hrev : IsStep G B C A b₁ R₁.reverse a₁ b₂ R₂.reverse a₂ := by
    refine ⟨rung_rev hstep.rung₁, rung_rev hstep.rung₂, ?_, ?_⟩
    · simpa only [List.mem_reverse] using hstep.disjoint
    · intro x hx z hz
      exact (hstep.adj_iff x (List.mem_reverse.mp hx) z (List.mem_reverse.mp hz)).trans or_comm
  have hsets : staircaseVertices B C A R₀.reverse = staircaseVertices A C B R₀ := by
    ext z
    simp only [staircaseVertices, Set.mem_union, Set.mem_ofPred_eq, List.mem_reverse]
    tauto
  apply false_of_path_from_left_ends (maximalStaircase_swap.mp hMax) hrev hq
    (by simpa only [hsets] using hqout) hpb₀ hpb₂
  · simpa only [List.mem_reverse] using hattach
  · simpa only [List.mem_reverse] using honly

end PaperLib.PerfectGraph
