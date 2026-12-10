/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathGlue
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.Regions.StripConnectivity
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.LongOddPrism.RightSequence.LeftEndAdjacent
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Symmetry
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.VertexClassification.ExactlyOneCase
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

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Small facts about a step-connected strip -/

omit [Fintype V] [DecidableEq V] in
/-- If `S` is an induced path from `w₀` to `w₁` and `z` is off `S` and adjacent on `S` exactly to
`w₀`, then `z :: S` is an induced path from `z` to `w₁`. -/
theorem isPathFrom_cons_of_adj_head_only {G : SimpleGraph V} {S : List V} {w₀ w₁ z : V}
    (hS : IsPathFrom G S w₀ w₁) (hz : z ∉ S)
    (hadj : ∀ y ∈ S, (G.Adj z y ↔ y = w₀)) :
    IsPathFrom G (z :: S) z w₁ := by
  have h := glue_path (R := [z]) (S := S) (u₀ := z) (u₁ := z)
    ⟨isPathList_singleton G z, rfl, rfl⟩ hS
    (fun x hx => (List.mem_singleton.mp hx) ▸ hz)
    (by
      intro x hx y hy
      rw [List.mem_singleton.mp hx]
      exact (hadj y hy).trans ⟨fun h => ⟨rfl, h⟩, And.right⟩)
  exact h

omit [Fintype V] [DecidableEq V] in
/-- Every `B`-complete vertex lies outside the strip. -/
private theorem bComplete_not_mem_strip' {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {v : V} (hv : VertexComplete G v B) :
    v ∉ A ∪ B ∪ C := by
  obtain ⟨⟨hAB, -, -⟩, -, -, hstep, -⟩ := hS
  intro hmem
  obtain ⟨a₁, R₁, b₁, a₂, R₂, b₂, hstp, hvin⟩ := hstep v hmem
  obtain ⟨hr1, hr2, -, hcross⟩ := hstp
  have hb₁ : b₁ ∈ R₁ := mem_of_getLast?_eq_some hr1.isPathFrom.2.2
  have hb₂ : b₂ ∈ R₂ := mem_of_getLast?_eq_some hr2.isPathFrom.2.2
  rcases hvin with hv1 | hv2
  · have hadj : G.Adj v b₂ := hv b₂ hr2.right_mem
    rcases (hcross v hv1 b₂ hb₂).mp hadj with ⟨-, hba⟩ | ⟨hvb, -⟩
    · exact (Set.disjoint_left.mp hAB hr2.left_mem) (hba ▸ hr2.right_mem)
    · exact G.irrefl (hvb ▸ hv v (hvb ▸ hr1.right_mem))
  · have hadj : G.Adj b₁ v := (hv b₁ hr1.right_mem).symm
    rcases (hcross b₁ hb₁ v hv2).mp hadj with ⟨hb1a, -⟩ | ⟨-, hvb⟩
    · exact (Set.disjoint_left.mp hAB hr1.left_mem) (hb1a ▸ hr1.right_mem)
    · exact G.irrefl (hvb ▸ hv v (hvb ▸ hr2.right_mem))

omit [Fintype V] [DecidableEq V] in
/-- The strip of a maximal staircase with its two end classes swapped. -/
private theorem stepConnected_swap' {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : MaximalStaircase G A C B a₀ R₀ b₀) : StepConnected G B C A :=
  (maximalStaircase_swap.mp hK).1.stepConnected

omit [DecidableEq V] [Fintype V] in
/-- `A ∪ C` is connected. -/
private theorem nearSideConnected {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) : ConnectedSet G (A ∪ C) :=
  connectedSet_far_side (stepConnected_swap' hK)

omit [Fintype V] [DecidableEq V] in
/-- Every vertex of `B` is the far end of some rung. -/
theorem rung_of_mem_B {G : SimpleGraph V} {A C B : Set V}
    (hS : StepConnected G A C B) {b : V} (hb : b ∈ B) :
    ∃ (a : V) (R : List V), IsRungOfStrip G A C B a R b := by
  obtain ⟨a, p, b', hr, hmem⟩ := hS.exists_rung b (Or.inl (Or.inr hb))
  have : b = b' := hr.eq_right b hmem hb
  exact ⟨a, p, this ▸ hr⟩

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of `B` has a neighbour in `A ∪ C`. -/
theorem bVertex_has_neighbour_in_AC {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀) :
    ∀ b ∈ B, ∃ z ∈ A ∪ C, G.Adj b z :=
  open scoped Classical in
  exists_far_neighbour_of_mem_left (stepConnected_swap' hK)

/-! ### Right-sequences -/

omit [Fintype V] [DecidableEq V] in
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

omit [Fintype V] [DecidableEq V] in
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

omit [DecidableEq V] [Fintype V] in
/-- The chain of predecessors starting at `x[i]`, stopped at the first term failing `LD`.
It is an antipath because each predecessor is the earliest nonneighbour. -/
private theorem exists_predecessor_chain' {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : IsRightSequence G A C B x) (LD : V → Prop)
    (hLD : ∀ w : V, LD w → VertexComplete G w A) :
    ∀ (i : ℕ) (hi : i < x.length),
      ∃ (L : List V) (j : ℕ) (hj : j < x.length),
        IsAntipathFrom G L (x[i]'hi) (x[j]'hj) ∧
        (∀ w ∈ L, ∃ (k : ℕ) (hk : k < x.length), k ≤ i ∧ x[k]'hk = w) ∧
        (∀ w ∈ L, w ≠ x[j]'hj → LD w) ∧
        ¬ LD (x[j]'hj) := by
  classical
  obtain ⟨⟨hnd, -⟩, hcompPred, -⟩ := hx
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro hi
    by_cases hLDi : LD (x[i]'hi)
    · have hcomp : VertexComplete G (x[i]'hi) A := hLD _ hLDi
      obtain ⟨y, hy, hny⟩ := hcompPred i hi hcomp
      have hQ : ∃ k : ℕ, ∃ hk : k < x.length, k < i ∧ ¬ G.Adj (x[k]'hk) (x[i]'hi) := by
        obtain ⟨k, hk, hkval⟩ := List.mem_iff_getElem.mp hy
        have hklen : k < (x.take i).length := hk
        rw [List.length_take] at hklen
        have hkx : k < x.length := by omega
        refine ⟨k, hkx, by omega, ?_⟩
        have : (x.take i)[k]'hk = x[k]'hkx := List.getElem_take
        rw [this] at hkval
        rw [hkval]
        exact hny
      set Q : ℕ → Prop := fun k => ∃ hk : k < x.length, k < i ∧ ¬ G.Adj (x[k]'hk) (x[i]'hi)
      have hQex : ∃ k, Q k := hQ
      obtain ⟨hhx, hhi, hhadj⟩ := Nat.find_spec hQex
      set h := Nat.find hQex
      have hmin : ∀ k : ℕ, k < h → ∀ hk : k < x.length, G.Adj (x[k]'hk) (x[i]'hi) := by
        intro k hkh hk
        have := Nat.find_min hQex hkh
        by_contra hcon
        exact this ⟨hk, by omega, hcon⟩
      obtain ⟨L', j, hj, hL', hidx', hLD', hnLD'⟩ := IH h hhi hhx
      have hidxlt : ∀ w ∈ L', w ≠ x[h]'hhx →
          ∃ (k : ℕ) (hk : k < x.length), k < h ∧ x[k]'hk = w := by
        intro w hw hwne
        obtain ⟨k, hk, hkh, hkw⟩ := hidx' w hw
        refine ⟨k, hk, ?_, hkw⟩
        rcases lt_or_eq_of_le hkh with h1 | h1
        · exact h1
        · exfalso
          apply hwne
          have heq : x[k]'hk = x[h]'hhx := by subst h1; rfl
          rw [← hkw, heq]
      have hxinotL' : (x[i]'hi) ∉ L' := by
        intro hmem
        obtain ⟨k, hk, hkh, hkw⟩ := hidx' _ hmem
        have hne : k ≠ i := by omega
        exact hne ((List.Nodup.getElem_inj_iff hnd).mp hkw)
      have hcons : ∀ y ∈ L', (Gᶜ.Adj (x[i]'hi) y ↔ y = x[h]'hhx) := by
        intro y hy
        constructor
        · intro hadj
          by_contra hyne
          obtain ⟨k, hk, hkh, hkw⟩ := hidxlt y hy hyne
          have : G.Adj (x[k]'hk) (x[i]'hi) := hmin k hkh hk
          rw [hkw] at this
          exact ((SimpleGraph.compl_adj G _ _).mp hadj).2 this.symm
        · intro hyh
          subst hyh
          refine (SimpleGraph.compl_adj G _ _).mpr ⟨?_, fun hcon => hhadj hcon.symm⟩
          intro hcon
          have : i = h := (List.Nodup.getElem_inj_iff hnd).mp hcon
          omega
      have hpath : IsPathFrom Gᶜ ((x[i]'hi) :: L') (x[i]'hi) (x[j]'hj) :=
        isPathFrom_cons_of_adj_head_only (G := Gᶜ) hL' hxinotL' hcons
      refine ⟨(x[i]'hi) :: L', j, hj, hpath, ?_, ?_, hnLD'⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨i, hi, le_rfl, rfl⟩
        · obtain ⟨k, hk, hkh, hkw⟩ := hidx' w hw
          exact ⟨k, hk, by omega, hkw⟩
      · intro w hw hwne
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hLDi
        · exact hLD' w hw hwne
    · exact ⟨[x[i]'hi], i, hi,
        ⟨isPathList_singleton Gᶜ _, rfl, rfl⟩,
        fun w hw => ⟨i, hi, le_rfl, (List.mem_singleton.mp hw).symm⟩,
        fun w hw hwne => absurd (List.mem_singleton.mp hw) hwne,
        hLDi⟩

omit [DecidableEq V] [Fintype V] in
/-- For a vertex `v` off the right-sequence and not complete to it, there is an antipath from `v`
into the right-sequence whose interior consists of terms satisfying `LD` and whose far end is a term
failing `LD`. -/
theorem exists_chain_from_vertex [Finite V] {G : SimpleGraph V} {A C B : Set V} {x : List V}
    (hx : IsRightSequence G A C B x) (LD : V → Prop)
    (hLD : ∀ w : V, LD w → VertexComplete G w A)
    {v : V} (hvx : v ∉ x) (hvnc : ¬ VertexComplete G v {y : V | y ∈ x}) :
    ∃ (Q : List V) (z : V), IsAntipathFrom G Q v z ∧ z ∈ x ∧
      (∀ w ∈ interior Q, w ∈ x ∧ LD w) ∧ ¬ LD z := by
  have := Fintype.ofFinite V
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
  obtain ⟨L, j, hj, hL, hidx, hLD', hnLD⟩ := exists_predecessor_chain' hx LD hLD i₀ hi₀x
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
  have hpath : IsPathFrom Gᶜ (v :: L) v (x[j]'hj) := isPathFrom_cons_of_adj_head_only (G :=
      Gᶜ) hL hvnotL hcons
  refine ⟨v :: L, x[j]'hj, hpath, List.getElem_mem hj, ?_, hnLD⟩
  intro w hw
  rw [mem_interior_iff_of_pathFrom hpath] at hw
  obtain ⟨hwmem, hwv, hwz⟩ := hw
  rcases List.mem_cons.mp hwmem with rfl | hwL
  · exact absurd rfl hwv
  · exact ⟨hmemx w hwL, hLD' w hwL hwz⟩

omit [Fintype V] [DecidableEq V] in
/-- The two ends of a path of length `≥ 2` are nonadjacent. -/
private theorem ends_not_adj {G : SimpleGraph V} {p : List V} {u v : V} (h : IsPathFrom G p u v)
    (hlen : 2 ≤ pathLength p) : ¬ G.Adj u v := by
  have hlen' : 3 ≤ p.length := by
    have := length_eq_pathLength_add_one h.1; omega
  have h0 : p[0]'(by omega) = u := getElem_zero_of_head? h.2.1 (by omega)
  have hl : p[p.length - 1]'(by omega) = v := getElem_last_of_getLast? h.2.2 (by omega)
  have := path_ends_not_adj h.1 hlen'
  rwa [h0, hl] at this

/-! ### Where the terms of the right-sequence live -/

omit [DecidableEq V] [Fintype V] in
/-- A `B`-complete vertex adjacent to `a₀` lies outside the staircase. -/
private theorem not_mem_staircaseVertices {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V}
    {R₀ : List V} (hK : IsStaircase G A C B a₀ R₀ b₀)
    {v : V} (hvB : VertexComplete G v B) (hva₀ : G.Adj v a₀) :
    v ∉ staircaseVertices A C B R₀ := by
  obtain ⟨hSC, hban, hlen⟩ := hK
  obtain ⟨b, hb⟩ := hSC.nonempty.2
  rintro (hmem | hmem)
  · by_cases hva : v = a₀
    · exact hban.isLeftStar.anticomplete b (Or.inl hb) (hva ▸ hvB b hb)
    by_cases hvb : v = b₀
    · exact ends_not_adj hban.isPathFrom (by omega) ((hvb ▸ hva₀ : G.Adj b₀ a₀).symm)
    · exact hban.interior_anticomplete
        ((mem_interior_iff_of_pathFrom hban.isPathFrom).mpr ⟨hmem, hva, hvb⟩)
        (Or.inl (Or.inr hb)) (hvB b hb)
  · exact bComplete_not_mem_strip' hSC hvB hmem

/-! ### Major vertices -/

omit [Fintype V] [DecidableEq V] in
/-- A major vertex is not minor. -/
private theorem not_minor_of_major {G : SimpleGraph V} {A C B : Set V} {a₀ b₀ : V} {R₀ : List V}
    (hK : IsStaircase G A C B a₀ R₀ b₀) {v : V}
    (hmaj : MajorForStaircase G A C B R₀ v) :
    ¬ MinorForStaircase G A C B a₀ R₀ b₀ v := by
  obtain ⟨hSC, hban, -⟩ := hK
  obtain ⟨-, ⟨p, hp, hvp⟩, ⟨q, hq, hvq⟩, ⟨r, hr, hvr⟩⟩ := hmaj
  rintro ⟨-, hloc⟩
  have hmemp : p ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ :=
    ⟨hvp, Or.inr (Or.inl (Or.inl hp))⟩
  have hmemq : q ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ :=
    ⟨hvq, Or.inr (Or.inl (Or.inr hq))⟩
  have hmemr : r ∈ G.neighborSet v ∩ staircaseVertices A C B R₀ := ⟨hvr, Or.inl hr⟩
  have hrS : r ∉ A ∪ B ∪ C := hban.notMem r hr
  rcases hloc with h | h | h | h
  · exact hrS (h hmemr)
  · exact hban.notMem p (h hmemp) (Or.inl (Or.inl hp))
  · rcases h hmemq with hqA | hqa
    · exact (Set.disjoint_left.mp hSC.disjoint.1 hqA) hq
    · exact hban.isLeftStar.notMem (Or.inl (Or.inr ((hqa : q = a₀) ▸ hq)))
  · rcases h hmemp with hpB | hpb
    · exact (Set.disjoint_left.mp hSC.disjoint.1 hp) hpB
    · exact hban.isRightStar.notMem (Or.inl (Or.inl ((hpb : p = b₀) ▸ hp)))

omit [DecidableEq V] [Fintype V] in
/-- Suppose `G` is Berge with no appearance of `K₄`, no even prism, no 1-breaker and no 2-breaker. A
major vertex outside a maximal staircase is left-diagonal, right-diagonal or central. -/
theorem diagonal_or_central_of_major [Finite V] {G : SimpleGraph V} (hG : IsBerge G)
    (hK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4)))
    (hprism : ¬ ∃ (a b : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G a b R₁ R₂ R₃)
    (h1br : ¬ ∃ A' C' B' F' Q' : Set V, IsOneBreaker G A' C' B' F' Q')
    {A C B : Set V} {a₀ b₀ : V} {R₀ : List V} (hK : MaximalStaircase G A C B a₀ R₀ b₀)
    {v : V} (hv : v ∉ staircaseVertices A C B R₀)
    (hmaj : MajorForStaircase G A C B R₀ v) :
    LeftDiagonal G A C B R₀ b₀ v ∨ RightDiagonal G A C B a₀ R₀ v ∨
      CentralForStaircase G A C B a₀ R₀ b₀ v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨i, hi, -⟩ :=
    existsUnique_staircase_vertex_case G hG hK4 hprism h1br A C B a₀ b₀ R₀ hK
        v hv
  fin_cases i
  · simp only at hi
    exact absurd hi.1 (not_minor_of_major hK.1 hmaj)
  · simpa only [Matrix.cons_val_one, Matrix.head_cons] using hi.2
  · simp only at hi
    exfalso
    obtain ⟨-, ⟨p, hp, hvp⟩, ⟨q, hq, hvq⟩, -⟩ := hmaj
    rcases hi with ⟨hls, -⟩ | ⟨hrs, -⟩
    · exact hls.anticomplete q (Or.inl hq) hvq
    · exact hrs.anticomplete p (Or.inl hp) hvp

/-! ## Context for a 3-breaker -/

/-- The hypotheses of the 3-breaker theorem for a strongly maximal staircase, together with a
right-sequence `x` of maximum length. -/
structure ThreeBreakerContext (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (x : List V) : Prop where
  berge : IsBerge G
  noK4 : ¬ Appears G (⊤ : SimpleGraph (Fin 4))
  noPrism : ¬ ∃ (s t : Fin 3 → V) (R₁ R₂ R₃ : List V), IsEvenPrism G s t R₁ R₂ R₃
  no1br : ¬ ∃ A' C' B' F Q : Set V, IsOneBreaker G A' C' B' F Q
  no2br : ¬ ∃ (A' C' B' : Set V) (a' : V) (R' : List V) (b' : V) (Q : Set V),
      IsTwoBreaker G A' C' B' a' R' b' Q
  strongMax : StronglyMaximalStaircase G A C B a₀ R₀ b₀
  rseq : IsRightSequence G A C B x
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

omit [Fintype V] [DecidableEq V] in
/-- The underlying staircase of the context. -/
private theorem staircase
    (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsStaircase G A C B a₀ R₀ b₀ := c.strongMax.1.1

omit [Fintype V] [DecidableEq V] in
/-- The staircase is maximal. -/
theorem staircase_maximal (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : MaximalStaircase G A C B
    a₀ R₀ b₀ :=
  c.strongMax.1

omit [DecidableEq V] [Fintype V] in
/-- The strip is step-connected. -/
theorem strip_stepConnected [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : StepConnected
    G A C B := by
  classical
  have := Fintype.ofFinite V
  exact c.staircase.stepConnected

omit [DecidableEq V] [Fintype V] in
/-- The path `a₀-R₀-b₀` is a banister. -/
theorem R₀_isBanister [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsBanister G A C B
    a₀ R₀ b₀ := by
  classical
  have := Fintype.ofFinite V
  exact c.staircase.isBanister

omit [DecidableEq V] [Fintype V] in
/-- The class `A` is nonempty. -/
theorem A_nonempty [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : A.Nonempty := by
  classical
  have := Fintype.ofFinite V
  exact c.strip_stepConnected.nonempty.1

omit [DecidableEq V] [Fintype V] in
/-- The class `B` is nonempty. -/
theorem B_nonempty [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : B.Nonempty := by
  classical
  have := Fintype.ofFinite V
  exact c.strip_stepConnected.nonempty.2

omit [DecidableEq V] [Fintype V] in
/-- The vertex `a₀` is a left star. -/
theorem leftStar_a₀ [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsLeftStar G A C B
    a₀ := by
  classical
  have := Fintype.ofFinite V
  exact c.R₀_isBanister.isLeftStar

omit [DecidableEq V] [Fintype V] in
/-- The vertex `b₀` is a right star. -/
theorem rightStar_b₀ [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : IsRightStar G A C
    B b₀ :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  c.R₀_isBanister.isRightStar

omit [DecidableEq V] [Fintype V] in
/-- Every term of the right-sequence is adjacent to `a₀`. -/
theorem adj_a₀ [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ∀ v ∈ x, G.Adj v a₀ :=
  haveI := Fintype.ofFinite V
  open scoped Classical in
  rightSequence_adj_left_end G c.berge c.noK4 c.noPrism c.no1br c.no2br
    A C B a₀ b₀ R₀ c.strongMax x c.rseq

omit [Fintype V] [DecidableEq V] in
/-- Every term of the right-sequence is complete to `B`. -/
theorem vertexComplete_B (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ∀ v ∈ x, VertexComplete G
    v B :=
  c.rseq.1.2

omit [DecidableEq V] [Fintype V] in
/-- No term of the right-sequence is a vertex of the staircase. -/
theorem x_not_mem_staircase [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) :
    ∀ v ∈ x, v ∉ staircaseVertices A C B R₀ :=
  fun v hv => not_mem_staircaseVertices c.staircase (c.vertexComplete_B v hv) (c.adj_a₀ v hv)

omit [Fintype V] [DecidableEq V] in
/-- The right-sequence has a term. -/
theorem X_nonempty (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : (breakerTerms x).Nonempty := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil x c.nonempty
  exact ⟨v, hv⟩

omit [DecidableEq V] [Fintype V] in
/-- The vertex `a₀` lies in `Y`. -/
theorem a₀_mem_Y [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : a₀ ∈ breakerCompleteSet
    G A C B x := by
  classical
  have := Fintype.ofFinite V
  refine ⟨c.leftStar_a₀.notMem, ?_⟩
  rintro y (hy | hy)
  · exact c.leftStar_a₀.complete y hy
  · exact (c.adj_a₀ y hy).symm

omit [DecidableEq V] [Fintype V] in
/-- The vertex `b₀` is not in `X ∪ Y ∪ B`. -/
theorem b₀_not_mem_W [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : b₀ ∉ breakerSide G A
    C B x := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨a, ha⟩ := c.A_nonempty
  rintro ((hb | hb) | hb)
  · exact c.x_not_mem_staircase b₀ hb
      (Or.inl (mem_of_getLast?_eq_some c.R₀_isBanister.isPathFrom.2.2))
  · exact c.rightStar_b₀.anticomplete a (Or.inl ha) (hb.2 a (Or.inl ha))
  · exact c.rightStar_b₀.notMem (Or.inl (Or.inr hb))

omit [DecidableEq V] [Fintype V] in
/-- Every vertex of `Y ∪ B` is adjacent to every term of the right-sequence. -/
theorem YB_complete_X [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) :
    ∀ v ∈ breakerCompleteSet G A C B x ∪ B, ∀ u ∈ breakerTerms x, G.Adj v u := by
  classical
  have := Fintype.ofFinite V
  rintro v (hv | hv) u hu
  · exact hv.2 u (Or.inr hu)
  · exact (c.vertexComplete_B u hu v hv).symm

omit [DecidableEq V] [Fintype V] in
/-- No vertex of `A ∪ C` lies in `X ∪ Y ∪ B`. -/
theorem AC_disjoint_W [Finite V] (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ∀ v ∈ A ∪ C, v ∉
    breakerSide G A C B x := by
  classical
  have := Fintype.ofFinite V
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

omit [DecidableEq V] [Fintype V] in
/-- The set `A ∪ C` is connected. -/
theorem AC_connected (c : ThreeBreakerContext G A C B a₀ b₀ R₀ x) : ConnectedSet G (A
    ∪ C) :=
  nearSideConnected c.staircase_maximal

end ThreeBreakerContext

end PaperLib.PerfectGraph
