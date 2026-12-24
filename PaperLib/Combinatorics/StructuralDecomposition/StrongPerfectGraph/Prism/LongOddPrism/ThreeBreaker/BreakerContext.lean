/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.StepConnectedStrip.StripFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.RightSequenceFacts
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathPrepend
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.LongOddPrism.RightSequence.LeftEndAdjacent
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Prism.Staircase.Symmetry
import Mathlib.Tactic.TypeStar

/-!
# The setting for a 3-breaker

This file fixes the hypotheses of the 3-breaker theorem together with a longest right-sequence `x`.
It defines the sets `X`, `Y` and `X ∪ Y ∪ B` and proves their basic properties. It also proves small
facts about step-connected strips and right-sequences.

## Main definitions

* `ThreeBreakerContext`: the hypotheses with a longest right-sequence
* `breakerTerms`: the set `X` of terms of the right-sequence
* `breakerCompleteSet`: the set `Y` of `A ∪ X`-complete vertices outside the strip
* `breakerSide`: the set `X ∪ Y ∪ B`

## Main results

* `ThreeBreakerContext.a₀_mem_Y`: `a₀` lies in `Y`
* `ThreeBreakerContext.b₀_not_mem_W`: `b₀` is not in `X ∪ Y ∪ B`
* `ThreeBreakerContext.YB_complete_X`: `Y ∪ B` is complete to `X`
* `ThreeBreakerContext.AC_connected`: `A ∪ C` is connected

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Small facts about a step-connected strip -/

/-- The strip of a maximal staircase with its two end classes swapped. -/
private theorem stepConnected_swap' {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) : StepConnected G B C A :=
  (maximalStaircase_swap.mp hK).1.stepConnected

/-- `A ∪ C` is connected. -/
private theorem nearSideConnected {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) : ConnectedSet G (A ∪ C) :=
  StepConnected.connectedSet_union_right_middle (stepConnected_swap' hK)

/-- Every vertex of `B` is the far end of some rung. -/
theorem rung_of_mem_B {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {b : V} (hb : b ∈ B) :
    ∃ (a : V) (R : List V), IsRungOfStrip G A C B a R b := by
  obtain ⟨a, p, b', hr, hmem⟩ := hS.exists_rung b (Or.inl (Or.inr hb))
  have : b = b' := hr.eq_right b hmem hb
  exact ⟨a, p, this ▸ hr⟩

/-- Every vertex of `B` has a neighbour in `A ∪ C`. -/
theorem bVertex_has_neighbour_in_AC {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) :
    ∀ b ∈ B, ∃ z ∈ A ∪ C, G.Adj b z :=
  open scoped Classical in
  exists_far_neighbour_of_mem_left (stepConnected_swap' hK)

/-! ### Right-sequences -/

/-- Adding one vertex at the end of a right-sequence. -/
theorem rightSequence_snoc {G : SimpleGraph V} {A C B : Set V} {x : List V} {v : V}
    (hx : IsRightSequence G A C B x) (hvx : v ∉ x)
    (hvB : VertexComplete G v B)
    (h2 : VertexComplete G v A → ∃ y ∈ x, ¬ G.Adj y v)
    (h3 : VertexAnticomplete G v A → ∃ (r : V) (R : List V), IsBanister G A C B r R v ∧
        ∃ y ∈ x, ¬ G.Adj r y) :
    IsRightSequence G A C B (x ++ [v]) := by
  obtain ⟨⟨hnd, hB⟩, hax2, hax3⟩ := hx
  have hlen : (x ++ [v]).length = x.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have hget : ∀ (i : ℕ) (hi : i < (x ++ [v]).length),
      (∃ h : i < x.length, (x ++ [v])[i] = x[i]'h) ∨
        (i = x.length ∧ (x ++ [v])[i] = v) := by
    intro i hi
    rcases lt_or_ge i x.length with h | h
    · exact Or.inl ⟨h, List.getElem_append_left h⟩
    · have hix : i = x.length := by omega
      subst hix
      refine Or.inr ⟨rfl, ?_⟩
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
  have htake : ∀ (i : ℕ), i ≤ x.length → (x ++ [v]).take i = x.take i := fun i hi =>
    List.take_append_of_le_length hi
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, true_and]
    refine ⟨hnd, ?_⟩
    rintro a ha b hb rfl
    exact hvx ((List.mem_singleton.mp hb) ▸ ha)
  · intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact hB w h
    · rw [List.mem_singleton.mp h]
      exact hvB
  · intro i hi hcomp
    rcases hget i hi with ⟨hix, he⟩ | ⟨hix, he⟩
    · rw [he] at hcomp ⊢
      obtain ⟨y, hy, hny⟩ := hax2 i hix hcomp
      exact ⟨y, by rw [htake i (by omega)]; exact hy, hny⟩
    · rw [he] at hcomp ⊢
      obtain ⟨y, hy, hny⟩ := h2 hcomp
      refine ⟨y, ?_, hny⟩
      rw [htake i (by omega), hix, List.take_length]
      exact hy
  · intro i hi hanti
    rcases hget i hi with ⟨hix, he⟩ | ⟨hix, he⟩
    · rw [he] at hanti ⊢
      obtain ⟨r, R, hban, y, hy, hny⟩ := hax3 i hix hanti
      exact ⟨r, R, hban, y, by rw [htake i (by omega)]; exact hy, hny⟩
    · rw [he] at hanti ⊢
      obtain ⟨r, R, hban, y, hy, hny⟩ := h3 hanti
      refine ⟨r, R, hban, y, ?_, hny⟩
      rw [htake i (by omega), hix, List.take_length]
      exact hy

/-- A right-sequence of maximum length. -/
theorem exists_max_rightSequence [Finite V] {G : SimpleGraph V} {A C B : Set V} {x₀ : List V}
    (h : IsRightSequence G A C B x₀) :
    ∃ x : List V, IsRightSequence G A C B x ∧ x₀.length ≤ x.length ∧
      ∀ y : List V, IsRightSequence G A C B y → y.length ≤ x.length := by
  have := Fintype.ofFinite V
  classical
  set P : ℕ → Prop := fun n => ∃ y : List V, IsRightSequence G A C B y ∧ y.length = n with hP
  have hbound : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨y, hy, rfl⟩
    exact hy.1.1.length_le_card
  have hP0 : P x₀.length := ⟨x₀, h, rfl⟩
  have hle : x₀.length ≤ Fintype.card V := hbound _ hP0
  obtain ⟨x, hx, hxlen⟩ := Nat.findGreatest_spec (P := P) hle hP0
  refine ⟨x, hx, ?_, ?_⟩
  · rw [hxlen]; exact Nat.le_findGreatest hle hP0
  · intro y hy
    rw [hxlen]
    exact Nat.le_findGreatest (hbound _ ⟨y, hy, rfl⟩) ⟨y, hy, rfl⟩

/-! ### Truncated predecessor chains

Following predecessors from the earliest nonneighbour of a vertex in `x` until the first term that
fails a predicate `LD` yields an antipath. -/

/-- For a vertex `v` off the right-sequence and not complete to it, there is an antipath from `v`
into the right-sequence whose interior consists of terms satisfying `LD` and whose far end is a term
failing `LD`. -/
theorem exists_chain_from_vertex {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : IsRightSequence G A C B x) (LD : V → Prop)
    (hLD : ∀ w : V, LD w → VertexComplete G w A)
    {v : V} (hvx : v ∉ x) (hvnc : ¬ VertexComplete G v {y : V | y ∈ x}) :
    ∃ (Q : List V) (z : V), IsAntipathFrom G Q v z ∧ z ∈ x ∧
      (∀ w ∈ interior Q, w ∈ x ∧ LD w) ∧ ¬ LD z := by
  classical
  -- the earliest nonneighbour of `v` in `X`
  have hex : ∃ k : ℕ, ∃ hk : k < x.length, ¬ G.Adj v (x[k]'hk) := by
    rw [VertexComplete] at hvnc
    push Not at hvnc
    obtain ⟨y, hy, hny⟩ := hvnc
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hy
    exact ⟨k, hk, by rw [hkv]; exact hny⟩
  set Q₀ : ℕ → Prop := fun k => ∃ hk : k < x.length, ¬ G.Adj v (x[k]'hk) with hQ₀
  have hQex : ∃ k, Q₀ k := hex
  obtain ⟨hi₀x, hi₀adj⟩ := Nat.find_spec hQex
  set i₀ := Nat.find hQex with hi₀def
  have hmin : ∀ k : ℕ, k < i₀ → ∀ hk : k < x.length, G.Adj v (x[k]'hk) := by
    intro k hki hk
    have := Nat.find_min hQex hki
    by_contra hcon
    exact this ⟨hk, hcon⟩
  obtain ⟨L, j, hj, hL, hidx, hLD', hnLD⟩ := exists_predecessor_chain hx LD hLD i₀ hi₀x
  have hmemx : ∀ w ∈ L, w ∈ x := by
    intro w hw
    obtain ⟨k, hk, -, hkw⟩ := hidx w hw
    exact hkw ▸ List.getElem_mem hk
  have hvnotL : v ∉ L := fun hmem => hvx (hmemx v hmem)
  have hcons : ∀ y ∈ L, (Gᶜ.Adj v y ↔ y = x[i₀]'hi₀x) := by
    intro y hy
    constructor
    · intro hadj
      by_contra hyne
      obtain ⟨k, hk, hki, hkw⟩ := hidx y hy
      have hki' : k < i₀ := by
        rcases lt_or_eq_of_le hki with h1 | h1
        · exact h1
        · exfalso
          apply hyne
          have heq : x[k]'hk = x[i₀]'hi₀x := by subst h1; rfl
          rw [← hkw, heq]
      have := hmin k hki' hk
      rw [hkw] at this
      exact ((SimpleGraph.compl_adj G _ _).mp hadj).2 this
    · intro hyh
      subst hyh
      exact (SimpleGraph.compl_adj G _ _).mpr
        ⟨fun hcon => hvx (hcon ▸ List.getElem_mem hi₀x), hi₀adj⟩
  have hpath : IsPathFrom Gᶜ (v :: L) v (x[j]'hj) := isPathFrom_cons_of_unique_adj
      (G := Gᶜ) hL hvnotL hcons
  refine ⟨v :: L, x[j]'hj, hpath, List.getElem_mem hj, ?_, hnLD⟩
  intro w hw
  rw [mem_interior_iff_of_pathFrom hpath] at hw
  obtain ⟨hwmem, hwv, hwz⟩ := hw
  rcases List.mem_cons.mp hwmem with rfl | hwL
  · exact absurd rfl hwv
  · exact ⟨hmemx w hwL, hLD' w hwL hwz⟩

/-! ## Context for a 3-breaker -/

/-- The hypotheses of the 3-breaker theorem for a strongly maximal staircase, together with a
right-sequence `x` of maximum length. -/
structure ThreeBreakerContext (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (x : List V) : Prop where
  isBerge : IsBerge G
  not_appears_K4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4))
  not_exists_isEvenPrism : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃
  not_exists_isOneBreaker : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q
  not_exists_isTwoBreaker : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q
  stronglyMaximalStaircase : StronglyMaximalStaircase G A C B a₀ R₀ b₀
  isRightSequence : IsRightSequence G A C B x
  maximal : ∀ y : List V, IsRightSequence G A C B y → y.length ≤ x.length
  nonempty : x ≠ []

/-- The set of terms of the right-sequence `x`. -/
@[expose] def breakerTerms (x : List V) : Set V := {v : V | v ∈ x}

/-- The set of vertices outside the strip that are complete to `A` and to the terms of `x`. -/
@[expose] def breakerCompleteSet (G : SimpleGraph V) (A C B : Set V) (x : List V) : Set V :=
  {v : V | v ∉ A ∪ B ∪ C ∧ VertexComplete G v (A ∪ breakerTerms x)}

/-- The set `X ∪ Y ∪ B`, one side of the skew partition. -/
@[expose] def breakerSide (G : SimpleGraph V) (A C B : Set V) (x : List V) : Set V :=
  breakerTerms x ∪ breakerCompleteSet G A C B x ∪ B

namespace ThreeBreakerContext

variable {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} {x : List V}

/-- The underlying staircase of the context. -/
private theorem staircase
    (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsStaircase G A C B a₀ R₀ b₀ :=
  c.stronglyMaximalStaircase.1.1

/-- The staircase is maximal. -/
theorem staircase_maximal (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : MaximalStaircase G A C B
    a₀ R₀ b₀ :=
  c.stronglyMaximalStaircase.1

/-- The strip is step-connected. -/
theorem strip_stepConnected (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : StepConnected
    G A C B := by
  classical
  exact c.staircase.stepConnected

/-- The path `a₀-R₀-b₀` is a banister. -/
theorem R₀_isBanister (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsBanister G A C B
    a₀ R₀ b₀ := by
  classical
  exact c.staircase.isBanister

/-- The class `A` is nonempty. -/
theorem A_nonempty (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : A.Nonempty := by
  classical
  exact c.strip_stepConnected.nonempty.1

/-- The class `B` is nonempty. -/
theorem B_nonempty (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : B.Nonempty := by
  classical
  exact c.strip_stepConnected.nonempty.2

/-- The vertex `a₀` is a left star. -/
theorem leftStar_a₀ (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsLeftStar G A C B
    a₀ := by
  classical
  exact c.R₀_isBanister.isLeftStar

/-- The vertex `b₀` is a right star. -/
theorem rightStar_b₀ (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsRightStar G A C
    B b₀ :=
  open scoped Classical in
  c.R₀_isBanister.isRightStar

/-- Every term of the right-sequence is adjacent to `a₀`. -/
theorem adj_a₀ [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ∀ v ∈ x, G.Adj v a₀ :=
  open scoped Classical in
  rightSequence_adj_left_end G c.isBerge c.not_appears_K4 c.not_exists_isEvenPrism
    c.not_exists_isOneBreaker c.not_exists_isTwoBreaker A C B a₀ b₀ R₀ c.stronglyMaximalStaircase x
    c.isRightSequence

/-- Every term of the right-sequence is complete to `B`. -/
theorem vertexComplete_B (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ∀ v ∈ x, VertexComplete G
    v B :=
  c.isRightSequence.1.2

/-- No term of the right-sequence is a vertex of the staircase. -/
theorem x_not_mem_staircase [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) :
    ∀ v ∈ x, v ∉ staircaseVertices A C B R₀ :=
  fun v hv =>
      bComplete_adj_left_not_mem_staircase c.staircase (c.vertexComplete_B v hv) (c.adj_a₀ v hv)

/-- The right-sequence has a term. -/
theorem X_nonempty (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : (breakerTerms x).Nonempty := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil x c.nonempty
  exact ⟨v, hv⟩

/-- The vertex `a₀` lies in `Y`. -/
theorem a₀_mem_Y [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : a₀ ∈ breakerCompleteSet
    G A C B x := by
  classical
  refine ⟨c.leftStar_a₀.notMem, ?_⟩
  rintro y (hy | hy)
  · exact c.leftStar_a₀.complete y hy
  · exact (c.adj_a₀ y hy).symm

/-- The vertex `b₀` is not in `X ∪ Y ∪ B`. -/
theorem b₀_not_mem_W [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : b₀ ∉ breakerSide G A
    C B x := by
  classical
  obtain ⟨a, ha⟩ := c.A_nonempty
  rintro ((hb | hb) | hb)
  · exact c.x_not_mem_staircase b₀ hb
      (Or.inl (List.mem_of_mem_getLast? c.R₀_isBanister.isPathFrom.2.2))
  · exact c.rightStar_b₀.anticomplete a (Or.inl ha) (hb.2 a (Or.inl ha))
  · exact c.rightStar_b₀.notMem (Or.inl (Or.inr hb))

/-- Every vertex of `Y ∪ B` is adjacent to every term of the right-sequence. -/
theorem YB_complete_X (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) :
    ∀ v ∈ breakerCompleteSet G A C B x ∪ B, ∀ u ∈ breakerTerms x, G.Adj v u := by
  classical
  rintro v (hv | hv) u hu
  · exact hv.2 u (Or.inr hu)
  · exact (c.vertexComplete_B u hu v hv).symm

/-- No vertex of `A ∪ C` lies in `X ∪ Y ∪ B`. -/
theorem AC_disjoint_W [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ∀ v ∈ A ∪ C, v ∉
    breakerSide G A C B x := by
  classical
  obtain ⟨hAB, -, hBC⟩ := c.strip_stepConnected.disjoint
  rintro v hv ((hw | hw) | hw)
  · rcases hv with h | h
    · exact c.x_not_mem_staircase v hw (Or.inr (Or.inl (Or.inl h)))
    · exact c.x_not_mem_staircase v hw (Or.inr (Or.inr h))
  · rcases hv with h | h
    · exact hw.1 (Or.inl (Or.inl h))
    · exact hw.1 (Or.inr h)
  · rcases hv with h | h
    · exact (Set.disjoint_left.mp hAB h) hw
    · exact (Set.disjoint_left.mp hBC hw) h

/-- The set `A ∪ C` is connected. -/
theorem AC_connected (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ConnectedSet G (A
    ∪ C) :=
  nearSideConnected c.staircase_maximal

end ThreeBreakerContext

end PaperLib.PerfectGraph
