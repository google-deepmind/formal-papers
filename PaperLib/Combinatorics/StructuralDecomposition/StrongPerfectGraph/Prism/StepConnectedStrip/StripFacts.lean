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
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.ConnectedSets
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathAdjacency
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathEndExtension
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathExtraction
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathInterior
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# Facts about strips

This file collects small facts used for step-connected strips. They concern rungs, steps with a
given property at their ends, vertices with neighbours in the end classes, and connected sets
outside the strip that link a left-star to a right-star.

## Main definitions

* `IsStarLink`: a connected set outside the strip that links a left-star to a right-star

## Main results

* `IsRungOfStrip.mem_strip`, `IsRungOfStrip.ends_ne`: basic facts about rungs
* `IsStep.not_adj_left_right`: the ends on opposite sides of the two rungs are not adjacent
* `StepConnected.exists_step_first`, `StepConnected.exists_step_ne_left`,
  `StepConnected.exists_step_ne_right`: every vertex lies on the first rung of a step
* `StepConnected.exists_step_left`, `StepConnected.exists_step_right`: a step that separates the
  vertices of `A`, or of `B`, with a property from those without it
* `StepConnected.connectedSet_union_right_middle`: the set `B ∪ C` is connected
* `StepConnected.notMem_of_vertexComplete_right`: a vertex complete to `B` lies outside the strip
* `StepConnected.exists_not_adj_right`: every vertex of `A` misses part of `B`
* `IsStarLink.exists_isBanister`: a banister through the linking set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V} {A C B : Set V}

/-! ### Rungs -/

/-- The first end of a rung lies on it. -/
theorem IsRungOfStrip.first_mem {a b : V} {p : List V} (h : IsRungOfStrip G A C B a p b) : a ∈ p :=
  h.isPathFrom.ends_mem.1

/-- The last end of a rung lies on it. -/
theorem IsRungOfStrip.last_mem {a b : V} {p : List V} (h : IsRungOfStrip G A C B a p b) : b ∈ p :=
  h.isPathFrom.ends_mem.2

/-- The two ends of a rung are distinct when `A` and `B` are disjoint. -/
theorem IsRungOfStrip.ends_ne {a b : V} {p : List V} (h : IsRungOfStrip G A C B a p b)
    (hAB : Disjoint A B) : a ≠ b :=
  hAB.ne_of_mem h.left_mem h.right_mem

/-- Every vertex of a rung lies in `A ∪ B ∪ C`. -/
theorem IsRungOfStrip.mem_strip {a b : V} {p : List V} (h : IsRungOfStrip G A C B a p b) :
    ∀ w ∈ p, w ∈ A ∪ B ∪ C := by
  intro w hw
  rcases h.isPathFrom.mem_ends_or_mem_of_interior_subset h.interior_mem hw with rfl | rfl | hC
  exacts [Or.inl (Or.inl h.left_mem), Or.inl (Or.inr h.right_mem), Or.inr hC]

/-- If the middle class is empty, then the two ends of a rung are adjacent. -/
private theorem IsRungOfStrip.adj_of_empty_middle {a b : V} {R : List V}
    (hAB : Disjoint A B) (h : IsRungOfStrip G A (∅ : Set V) B a R b) : G.Adj a b := by
  by_contra hn
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
    (interior_ne_nil (h.isPathFrom.three_le_length_of_not_adj (h.ends_ne hAB) hn))
  exact h.interior_mem x hx

/-- Every vertex of a rung `a-P-b` other than `a` lies in `B ∪ C`. -/
theorem IsRungOfStrip.mem_right_or_middle {a b : V} {P : List V} (h : IsRungOfStrip G A C B a P b)
    {w : V} (hw : w ∈ P) (hwa : w ≠ a) : w ∈ B ∪ C := by
  rcases h.isPathFrom.mem_ends_or_mem_of_interior_subset h.interior_mem hw with hwa' | rfl | hC
  exacts [absurd hwa' hwa, Or.inl h.right_mem, Or.inr hC]

/-- In a step-connected strip, every vertex of `A` has a neighbour in `B ∪ C`, namely its neighbour
on a rung. -/
theorem StepConnected.exists_adj_right_or_middle (h : StepConnected G A C B) (a : V) (ha : a ∈ A) :
    ∃ x ∈ B ∪ C, G.Adj a x := by
  obtain ⟨a', P, b, hr, haP⟩ := h.exists_rung a (Or.inl (Or.inl ha))
  obtain rfl := hr.eq_left a haP ha
  obtain ⟨x, hx, hax⟩ := hr.isPathFrom.isPathList.exists_adj_mem
    (hr.isPathFrom.two_le_length_of_ends_ne (hr.ends_ne h.disjoint_left_right)) haP
  exact ⟨x, hr.mem_right_or_middle hx hax.ne', hax⟩

/-- In a step-connected strip with empty middle class, every vertex of `A` has a neighbour in `B`,
namely the other end of its rung. -/
theorem StepConnected.exists_adj_right_of_empty_middle (hS : StepConnected G A (∅ : Set V) B)
    {a : V} (ha : a ∈ A) : ∃ b ∈ B, G.Adj a b := by
  obtain ⟨c, R, b, hR, haR⟩ := hS.exists_rung a (Or.inl (Or.inl ha))
  exact ⟨b, hR.right_mem, hR.eq_left a haR ha ▸ hR.adj_of_empty_middle hS.disjoint_left_right⟩

/-! ### A left-star and a rung -/

/-- A left-star sees only the first vertex of a rung. -/
private theorem IsLeftStar.adj_rung_iff {s a b w : V} {R : List V} (hs : IsLeftStar G A C B s)
    (hR : IsRungOfStrip G A C B a R b) (hw : w ∈ R) : G.Adj s w ↔ w = a := by
  refine ⟨fun h => ?_, fun h => h ▸ hs.complete a hR.left_mem⟩
  by_contra hwa
  exact hs.anticomplete w (hR.mem_right_or_middle hw hwa) h

/-- A left-star put before a rung gives a path. -/
theorem IsLeftStar.isPathFrom_cons_rung {s a b : V} {R : List V} (hs : IsLeftStar G A C B s)
    (hR : IsRungOfStrip G A C B a R b) : IsPathFrom G (s :: R) s b :=
  hR.isPathFrom.cons_of_seesOnly ⟨fun h => hs.notMem (hR.mem_strip s h),
    fun _ hw => hs.adj_rung_iff hR hw⟩

/-! ### Steps -/

/-- The left end of the first rung of a step is not adjacent to the right end of the second rung. -/
theorem IsStep.not_adj_left_right {a₁ b₁ a₂ b₂ : V} {R₁ R₂ : List V}
    (h : IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂) (hAB : Disjoint A B) : ¬ G.Adj a₁ b₂ := by
  rw [h.adj_iff a₁ h.rung₁.first_mem b₂ h.rung₂.last_mem]
  exact fun h' => h'.elim (fun h' => h.rung₂.ends_ne hAB h'.2.symm)
    (fun h' => h.rung₁.ends_ne hAB h'.1)

/-- Every vertex of a step-connected strip lies on the first rung of some step. -/
theorem StepConnected.exists_step_first (hS : StepConnected G A C B) {v : V}
    (hv : v ∈ A ∪ B ∪ C) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ v ∈ R₁ := by
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hv₁ | hv₂⟩ := hS.exists_step v hv
  · exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hv₁⟩
  · exact ⟨a₂, R₂, b₂, a₁, R₁, b₁, hs.symm, hv₂⟩

/-- Every vertex of `A ∪ C` lies on the first rung of a step, and it is not the right end of this
rung. -/
theorem StepConnected.exists_step_ne_right (hS : StepConnected G A C B) {v : V} (hv : v ∈ A ∪ C) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ v ∈ R₁ ∧ v ≠ b₁ := by
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hvR⟩ := hS.exists_step_first (hv.imp_left Or.inl)
  exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hvR, hv.elim
    (hS.disjoint_left_right.ne_of_mem · hs.rung₁.right_mem)
    (hS.disjoint_right_middle.symm.ne_of_mem · hs.rung₁.right_mem)⟩

/-- Every vertex of `B ∪ C` lies on the first rung of a step, and it is not the left end of this
rung. -/
theorem StepConnected.exists_step_ne_left (hS : StepConnected G A C B) {v : V} (hv : v ∈ B ∪ C) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ : V) (a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ v ∈ R₁ ∧ v ≠ a₁ := by
  obtain ⟨b₁, R₁, a₁, b₂, R₂, a₂, hs, hvR, hne⟩ := hS.swap.exists_step_ne_right hv
  exact ⟨a₁, R₁.reverse, b₁, a₂, R₂.reverse, b₂, hs.swap, List.mem_reverse.mpr hvR, hne⟩

/-- If a property holds for some vertex of `A` and fails for another, then some step has the
property at the left end of its first rung and not at the left end of its second rung. -/
theorem StepConnected.exists_step_left (hS : StepConnected G A C B) {p : V → Prop}
    (hp : ∃ a ∈ A, p a) (hn : ∃ a ∈ A, ¬ p a) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ p a₁ ∧ ¬ p a₂ := by
  have hAB := Set.disjoint_left.mp hS.disjoint_left_right
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, h₁, h₂⟩ :=
    hS.exists_step_of_partition {a | a ∈ A ∧ p a} {a | a ∈ A ∧ ¬ p a}
      (Or.inl (by ext z; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto))
      (Set.disjoint_left.mpr fun _ hz hz' => hz'.2 hz.2) hp hn
  exact ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, (h₁.resolve_right fun h => hAB h.1 hs.rung₁.right_mem).2,
    (h₂.resolve_right fun h => hAB h.1 hs.rung₂.right_mem).2⟩

/-- If a property holds for some vertex of `B` and fails for another, then some step has the
property at the right end of its first rung and not at the right end of its second rung. -/
theorem StepConnected.exists_step_right (hS : StepConnected G A C B) {p : V → Prop}
    (hp : ∃ b ∈ B, p b) (hn : ∃ b ∈ B, ¬ p b) :
    ∃ (a₁ : V) (R₁ : List V) (b₁ a₂ : V) (R₂ : List V) (b₂ : V),
      IsStep G A C B a₁ R₁ b₁ a₂ R₂ b₂ ∧ p b₁ ∧ ¬ p b₂ := by
  obtain ⟨b₁, R₁, a₁, b₂, R₂, a₂, hs, h⟩ := hS.swap.exists_step_left hp hn
  exact ⟨a₁, R₁.reverse, b₁, a₂, R₂.reverse, b₂, hs.swap, h⟩

/-- Every `B`-complete vertex lies outside a step-connected strip. On the first rung `a₁-R₁-b₁` of
a step it could only be `b₁`, because it sees the right end of the second rung. -/
theorem StepConnected.notMem_of_vertexComplete_right (hS : StepConnected G A C B) {v : V}
    (hv : VertexComplete G v B) : v ∉ A ∪ B ∪ C := by
  intro hmem
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, hvR⟩ := hS.exists_step_first hmem
  rcases (hs.adj_iff v hvR b₂ hs.rung₂.last_mem).mp (hv b₂ hs.rung₂.right_mem) with h | ⟨rfl, -⟩
  · exact hs.rung₂.ends_ne hS.disjoint_left_right h.2.symm
  · exact G.irrefl (hv v hs.rung₁.right_mem)

/-- In a step-connected strip, every vertex of `A` has a nonneighbour in `B`. It is the left end of
the first rung of some step, and the right end of the other rung is not adjacent to it. -/
theorem StepConnected.exists_not_adj_right (hS : StepConnected G A C B) {a : V} (ha : a ∈ A) :
    ∃ b ∈ B, ¬ G.Adj a b := by
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, haR⟩ := hS.exists_step_first (Or.inl (Or.inl ha))
  exact ⟨b₂, hs.rung₂.right_mem,
    hs.rung₁.eq_left a haR ha ▸ hs.not_adj_left_right hS.disjoint_left_right⟩

/-- In a step-connected strip, `B ∪ C` is connected. Every vertex of `C` lies on a rung whose tail
reaches `B`, and `B` is connected inside `B ∪ C`, because otherwise some step would join two parts
of it by an edge. -/
theorem StepConnected.connectedSet_union_right_middle (h : StepConnected G A C B) :
    ConnectedSet G (B ∪ C) := by
  obtain ⟨b₀, hb₀⟩ := h.right_nonempty
  have hB : ∀ b ∈ B, ReachableIn G (B ∪ C) b b₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hs, h₁, h₂⟩ :=
      h.exists_step_right (p := fun b => ReachableIn G (B ∪ C) b b₀)
        ⟨b₀, hb₀, .refl (Or.inl hb₀)⟩ hcon
    have hadj := (hs.adj_iff b₁ hs.rung₁.last_mem b₂ hs.rung₂.last_mem).mpr (Or.inr ⟨rfl, rfl⟩)
    exact h₂ ((ReachableIn.of_adj (Or.inl hs.rung₂.right_mem) (Or.inl hs.rung₁.right_mem)
      hadj.symm).trans h₁)
  refine connectedSet_of_reachableIn (b := b₀) ?_
  rintro x (hxB | hxC)
  · exact hB x hxB
  · obtain ⟨a, P, b, hr, hx⟩ := h.exists_rung x (Or.inr hxC)
    exact (hr.isPathFrom.connectedSet_sdiff_first.reachableIn
      (fun w hw => hr.mem_right_or_middle hw.1 hw.2)
      ⟨hx, h.disjoint_left_middle.symm.ne_of_mem hxC hr.left_mem⟩
      ⟨hr.last_mem, (hr.ends_ne h.disjoint_left_right).symm⟩).trans (hB b hr.right_mem)

/-! ### Connected sets that link two stars -/

variable {F : Set V}

/-- If `F` has no neighbour in the strip, then a vertex with a neighbour in the strip is not in `F`.
-/
theorem notMem_of_adj_strip (hF : G.IsAntiCompleteBetween F (A ∪ B ∪ C)) {x y : V}
    (hy : y ∈ A ∪ B ∪ C) (hadj : G.Adj x y) : x ∉ F := fun hx => hF hx hy hadj

/-- The set `F` links the left-star `u` to the right-star `w` of the step-connected strip
`(A, C, B)`: it is connected, it lies outside the strip and is anticomplete to it, and both `u` and
`w` have a neighbour in `F`. -/
structure IsStarLink (G : SimpleGraph V) (A C B F : Set V) (u w : V) : Prop where
  /-- The strip is step-connected. -/
  stepConnected : StepConnected G A C B
  /-- The set `F` lies outside the strip. -/
  notMem : ∀ x ∈ F, x ∉ A ∪ B ∪ C
  /-- The set `F` is connected. -/
  connectedSet : ConnectedSet G F
  /-- The set `F` is anticomplete to the strip. -/
  anticomplete : G.IsAntiCompleteBetween F (A ∪ B ∪ C)
  /-- The vertex `u` is a left-star. -/
  isLeftStar : IsLeftStar G A C B u
  /-- The vertex `u` has a neighbour in `F`. -/
  exists_adj_left : ∃ f ∈ F, G.Adj u f
  /-- The vertex `w` is a right-star. -/
  isRightStar : IsRightStar G A C B w
  /-- The vertex `w` has a neighbour in `F`. -/
  exists_adj_right : ∃ f ∈ F, G.Adj w f

namespace IsStarLink

variable {u w : V}

/-- Exchanging the two ends of the strip exchanges the two stars. -/
theorem swap (h : IsStarLink G A C B F u w) : IsStarLink G B C A F w u where
  stepConnected := h.stepConnected.swap
  notMem x hx := Set.union_comm A B ▸ h.notMem x hx
  connectedSet := h.connectedSet
  anticomplete := Set.union_comm A B ▸ h.anticomplete
  isLeftStar := isRightStar_swap.mp h.isRightStar
  exists_adj_left := h.exists_adj_right
  isRightStar := isLeftStar_swap.mp h.isLeftStar
  exists_adj_right := h.exists_adj_left

/-- A vertex with a neighbour in `F` is outside the strip, since `F` is anticomplete to it. -/
theorem notMem_strip_of_adj (h : IsStarLink G A C B F u w) {v : V} (hv : ∃ f ∈ F, G.Adj v f) :
    v ∉ A ∪ B ∪ C := fun hvS =>
  let ⟨_, hf, hvf⟩ := hv; h.anticomplete hf hvS hvf.symm

/-- The left-star `u` is not in `F`, because it sees the strip. -/
theorem left_notMem (h : IsStarLink G A C B F u w) : u ∉ F := by
  obtain ⟨a, ha⟩ := h.stepConnected.left_nonempty
  exact notMem_of_adj_strip h.anticomplete (Or.inl (Or.inl ha)) (h.isLeftStar.complete a ha)

/-- The two stars are distinct, because `u` sees `A` and `w` does not. -/
theorem ne (h : IsStarLink G A C B F u w) : u ≠ w := by
  rintro rfl
  obtain ⟨a, ha⟩ := h.stepConnected.left_nonempty
  exact h.isRightStar.anticomplete a (Or.inl ha) (h.isLeftStar.complete a ha)

/-- Let `x ≠ u` be a vertex outside the strip with a neighbour in `F`. Then there is a path from `x`
to `w` that avoids the strip and `u` and whose interior is anticomplete to the strip. -/
theorem exists_path_right (h : IsStarLink G A C B F u w) {x : V} (hx : x ∉ A ∪ B ∪ C)
    (hxF : ∃ f ∈ F, G.Adj x f) (hxu : x ≠ u) :
    ∃ P : List V, IsPathFrom G P x w ∧ (∀ y ∈ P, y ∉ (A ∪ B ∪ C) ∪ {u}) ∧
      G.IsAntiCompleteBetween {y | y ∈ interior P} (A ∪ B ∪ C) := by
  obtain ⟨P, hP, hPF⟩ := h.connectedSet.exists_path_interior_in hxF h.exists_adj_right
  refine ⟨P, hP, ?_, fun y hy z hz => h.anticomplete (hPF y hy) hz⟩
  intro y hy
  rcases hP.mem_ends_or_mem_of_interior_subset hPF hy with rfl | rfl | hyF
  · exact fun hc => hc.elim hx hxu
  · exact fun hc => hc.elim h.isRightStar.notMem h.ne.symm
  · exact fun hc => hc.elim (h.notMem y hyF) fun hc => h.left_notMem (hc ▸ hyF)

/-- There is a banister from `u` to `w` with interior in `F`. -/
theorem exists_isBanister (h : IsStarLink G A C B F u w) :
    ∃ R₀ : List V, IsBanister G A C B u R₀ w ∧ ∀ y ∈ interior R₀, y ∈ F := by
  obtain ⟨P, hP, hPF⟩ := h.connectedSet.exists_path_interior_in h.exists_adj_left h.exists_adj_right
  refine ⟨P, ⟨hP, fun y hy => ?_, h.isLeftStar, h.isRightStar,
    fun y hy z hz => h.anticomplete (hPF y hy) hz⟩, hPF⟩
  rcases hP.mem_ends_or_mem_of_interior_subset hPF hy with rfl | rfl | hyF
  exacts [h.isLeftStar.notMem, h.isRightStar.notMem, h.notMem y hyF]

end IsStarLink

/-- The interior of a banister of length at least three links the two ends of the banister. -/
theorem IsBanister.isStarLink {a₀ b₀ : V} {R₀ : List V} (h : IsBanister G A C B a₀ R₀ b₀)
    (hS : StepConnected G A C B) (hlen : 3 ≤ pathLength R₀) :
    IsStarLink G A C B {z | z ∈ interior R₀} a₀ b₀ := by
  have h3 : 3 ≤ R₀.length := by rw [pathLength] at hlen; omega
  exact {
    stepConnected := hS
    notMem := fun z hz => h.notMem z (interior_subset hz)
    connectedSet :=
      (h.isPathFrom.isPathList.isPathFrom_interior h3).isPathList.connectedSet_setOf_mem
    anticomplete := h.interior_anticomplete
    isLeftStar := h.isLeftStar
    exists_adj_left := h.isPathFrom.exists_interior_adj_head h3
    isRightStar := h.isRightStar
    exists_adj_right := h.isPathFrom.exists_interior_adj_last h3 }

/-! ### Examples -/

/-- The strip is the square `0-2-3-1-0`, with `A = {0, 1}`, `B = {2, 3}` and `C = ∅`, and the vertex
`5` of the path `4-5-6` links the left-star `4` to the right-star `6`. -/
example : IsStarLink (SimpleGraph.fromRel fun x y : Fin 7 => (x, y) ∈
    [(0, 2), (1, 3), (0, 1), (2, 3), (4, 0), (4, 1), (4, 5), (5, 6), (6, 2), (6, 3)])
    {0, 1} ∅ {2, 3} {5} 4 6 := by
  refine ⟨stepConnected_square (by rw [Set.disjoint_left]; decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), by decide, connectedSet_singleton _ 5, ?_,
    ⟨by decide, ?_, ?_⟩, by decide, ⟨by decide, ?_, ?_⟩, by decide⟩
  · unfold SimpleGraph.IsAntiCompleteBetween; decide
  all_goals first | (unfold VertexComplete; decide) | (unfold VertexAnticomplete; decide)

end PaperLib.PerfectGraph
