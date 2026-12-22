/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DecisionDiagram.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Network Flows and Path Decomposition on Decision Diagrams

Constrained integral and fractional root-to-terminal network flows on layered binary decision
diagrams (`DecisionDiagram n`), path-flow induction, exact nonnegative real and integer path
decompositions, compactness attainment of optimal fractional flows, and concrete witnesses.

## Main definitions

- `PaperLib.Combinatorics.DecisionDiagram.outArcs`,
  `PaperLib.Combinatorics.DecisionDiagram.inArcs`,
  `PaperLib.Combinatorics.DecisionDiagram.layerOneArcs`: outgoing, incoming, and layer-`1` arc
  finsets.
- `PaperLib.Combinatorics.DecisionDiagram.flowValue`,
  `PaperLib.Combinatorics.DecisionDiagram.intFlowValue`: real and integer root-to-terminal flow
  values.
- `PaperLib.Combinatorics.DecisionDiagram.IsRTFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.pathFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.IsIntRTFlow`: nonnegative real and integer
  root-to-terminal flows and path-induced flows.
- `PaperLib.Combinatorics.DecisionDiagram.IsIntegralColoringFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.integralFlowVal`,
  `PaperLib.Combinatorics.DecisionDiagram.IsFractionalColoringFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.fractionalFlowVal`: constrained integral and fractional
  coloring flow programs and their optimal objective values.

## Main results

- `PaperLib.Combinatorics.DecisionDiagram.outArcs_terminal`: the terminal node has no outgoing
  arcs.
- `PaperLib.Combinatorics.DecisionDiagram.isRTFlow_pathFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.flowValue_pathFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.sum_layerOneArcs_pathFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.card_support_pathFlow_le`,
  `PaperLib.Combinatorics.DecisionDiagram.IsRTFlow.exists_path_decomposition`,
  `PaperLib.Combinatorics.DecisionDiagram.IsIntRTFlow.exists_path_decomposition`: properties of
  path-induced flows, support bounds, and exact real and integer path decompositions.
- `PaperLib.Combinatorics.DecisionDiagram.IsIntegralColoringFlow.exists_optimal`,
  `PaperLib.Combinatorics.DecisionDiagram.IsFractionalColoringFlow.exists_optimal`,
  `PaperLib.Combinatorics.DecisionDiagram.IsIntegralColoringFlow.cast_isFractionalColoringFlow`,
  `PaperLib.Combinatorics.DecisionDiagram.fractionalFlowVal_le_integralFlowVal`: optimal
  attainment and LP relaxation inequality.

## References

- W.-J. van Hoeve, *Graph coloring with decision diagrams*, Math. Program. **192** (2021),
  631–674, DOI: `10.1007/s10107-021-01662-x`.
- D. Bergman, A. A. Cire, W.-J. van Hoeve, and J. N. Hooker, *Discrete Optimization with Decision
  Diagrams*, INFORMS J. Comput. **28**(1) (2016), 47–66, DOI: `10.1287/ijoc.2015.0648`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  1988, DOI: `10.1002/9781118627372`.
* Timo Brand, Stephan Held, *Fractional Chromatic Numbers from Exact Decision Diagrams*,
  arXiv:2411.03003 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Combinatorics.DecisionDiagram

section ArcSetsAndValues

/-- The finset of arcs in `D` whose tail is `u`. -/
def outArcs {n : ℕ} (D : DecisionDiagram n) (u : D.Node) : Finset D.Arc :=
  Finset.univ.filter fun a ↦ D.tail a = u

/-- The finset of arcs in `D` whose head is `u`. -/
def inArcs {n : ℕ} (D : DecisionDiagram n) (u : D.Node) : Finset D.Arc :=
  Finset.univ.filter fun a ↦ D.head a = u

/-- The finset of `true`-labeled (`1`-labeled) arcs in `D` whose tail lies at layer `j`. -/
def layerOneArcs {n : ℕ} (D : DecisionDiagram n) (j : Fin n) : Finset D.Arc :=
  Finset.univ.filter fun a ↦ D.layer (D.tail a) = j.castSucc ∧ D.label a = true

/-- Membership in `D.outArcs u` characterizes arcs with tail `u`. -/
@[simp, grind =]
theorem mem_outArcs_iff {n : ℕ} (D : DecisionDiagram n) (u : D.Node) (a : D.Arc) :
    a ∈ D.outArcs u ↔ D.tail a = u := by
  simp [outArcs]

/-- Membership in `D.inArcs u` characterizes arcs with head `u`. -/
@[simp, grind =]
theorem mem_inArcs_iff {n : ℕ} (D : DecisionDiagram n) (u : D.Node) (a : D.Arc) :
    a ∈ D.inArcs u ↔ D.head a = u := by
  simp [inArcs]

/-- Membership in `D.layerOneArcs j` characterizes `true`-labeled arcs whose tail lies at
layer `j`. -/
@[simp, grind =]
theorem mem_layerOneArcs_iff {n : ℕ} (D : DecisionDiagram n) (j : Fin n) (a : D.Arc) :
    a ∈ D.layerOneArcs j ↔ D.layer (D.tail a) = j.castSucc ∧ D.label a = true := by
  simp [layerOneArcs]

/-- Total real flow value leaving `D.root`. -/
def flowValue {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℝ) : ℝ :=
  ∑ a ∈ D.outArcs D.root, y a

/-- Definitional unfolding of `DecisionDiagram.flowValue`. -/
theorem flowValue_def {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℝ) :
    D.flowValue y = ∑ a ∈ D.outArcs D.root, y a := by
  rfl

/-- Total integer flow value leaving `D.root`. -/
def intFlowValue {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℤ) : ℤ :=
  ∑ a ∈ D.outArcs D.root, y a

/-- Definitional unfolding of `DecisionDiagram.intFlowValue`. -/
theorem intFlowValue_def {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℤ) :
    D.intFlowValue y = ∑ a ∈ D.outArcs D.root, y a := by
  rfl

/-- The terminal node of `D` has no outgoing arcs. -/
theorem outArcs_terminal {n : ℕ} (D : DecisionDiagram n) :
    D.outArcs D.terminal = ∅ := by
  ext a
  simp [D.tail_ne_terminal a]

end ArcSetsAndValues

section RTFlowsAndPathDecomposition

/-- Decidability of arc membership in a root-to-terminal path. -/
instance instDecidableMemArcRTPath {n : ℕ} {D : DecisionDiagram n} (a : D.Arc) (p : D.RTPath) :
    Decidable (a ∈ p) :=
  decidable_of_iff (∃ j : Fin n, p.arcs j = a) (mem_rtPath_iff a p).symm

private def IsGenRTFlow {n : ℕ} (D : DecisionDiagram n)
    {R : Type*} [AddCommMonoid R] [Preorder R] (y : D.Arc → R) : Prop :=
  (∀ a : D.Arc, 0 ≤ y a) ∧
    ∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
      ∑ a ∈ D.inArcs u, y a = ∑ a ∈ D.outArcs u, y a

private lemma sum_inArcs_ite_mem_eq_sum_outArcs_ite_mem {n : ℕ} {D : DecisionDiagram n}
    {R : Type*} [AddCommMonoid R] (c : R) (p : D.RTPath)
    {u : D.Node} (hr : u ≠ D.root) (ht : u ≠ D.terminal) :
    (∑ a ∈ D.inArcs u, if a ∈ p then c else 0) =
      ∑ a ∈ D.outArcs u, if a ∈ p then c else 0 := by
  by_cases hu : ∃ i : Fin (n + 1), p.node i = u
  · obtain ⟨i, hi⟩ := hu
    have hi_pos : 0 < i.val := by
      by_contra h0
      have hi0 : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [hi0, p.node_zero] at hi
      exact hr hi.symm
    have hi_lt : i.val < n := by
      by_contra hge
      have hilast : i = Fin.last n := Fin.ext (by simp; omega)
      rw [hilast, p.node_last] at hi
      exact ht hi.symm
    let jIn : Fin n := ⟨i.val - 1, by omega⟩
    let jOut : Fin n := ⟨i.val, hi_lt⟩
    have hsum_single : ∀ (s : Finset D.Arc) (j : Fin n), p.arcs j ∈ s →
        (∀ a ∈ s, a ∈ p → a = p.arcs j) → (∑ a ∈ s, if a ∈ p then c else 0) = c := by
      intro s j hj huniq
      rw [Finset.sum_eq_single (p.arcs j)]
      · simp [(mem_rtPath_iff _ p).mpr ⟨j, rfl⟩]
      · intro a ha hne
        split_ifs with hap
        · exact absurd (huniq a ha hap) hne
        · rfl
      · exact fun hnot ↦ absurd hj hnot
    have hL : (∑ a ∈ D.inArcs u, if a ∈ p then c else 0) = c := by
      refine hsum_single (D.inArcs u) jIn ?_ fun a ha hap ↦ ?_
      · rw [mem_inArcs_iff, ← p.node_succ]
        exact (congrArg p.node (Fin.ext (by simp [jIn]; omega))).trans hi
      · obtain ⟨k, rfl⟩ := (mem_rtPath_iff a p).mp hap
        have hk_layer : k.succ = i := by
          rw [← p.layer_node k.succ, p.node_succ, (mem_inArcs_iff D u _).mp ha, ← hi, p.layer_node]
        exact congrArg p.arcs (Fin.ext (by
          have hval := congrArg Fin.val hk_layer; simp [jIn] at hval ⊢; omega))
    have hR : (∑ a ∈ D.outArcs u, if a ∈ p then c else 0) = c := by
      refine hsum_single (D.outArcs u) jOut ?_ fun a ha hap ↦ ?_
      · rw [mem_outArcs_iff, p.tail_arcs]
        exact (congrArg p.node (Fin.ext rfl)).trans hi
      · obtain ⟨k, rfl⟩ := (mem_rtPath_iff a p).mp hap
        have hk_layer : k.castSucc = i := by
          rw [← p.layer_node k.castSucc, ← p.tail_arcs, (mem_outArcs_iff D u _).mp ha, ← hi,
            p.layer_node]
        exact congrArg p.arcs (Fin.ext (by simpa [jOut] using congrArg Fin.val hk_layer))
    exact hL.trans hR.symm
  · have hsum_zero : ∀ (s : Finset D.Arc), (∀ a ∈ s, a ∉ p) →
        (∑ a ∈ s, if a ∈ p then c else 0) = 0 := fun s hs ↦
      Finset.sum_eq_zero fun a ha ↦ ite_eq_right (hs a ha)
    refine (hsum_zero (D.inArcs u) fun a ha hap ↦ ?_).trans
      (hsum_zero (D.outArcs u) fun a ha hap ↦ ?_).symm
    · obtain ⟨k, rfl⟩ := (mem_rtPath_iff a p).mp hap
      exact hu ⟨k.succ, by rw [p.node_succ]; exact (mem_inArcs_iff D u _).mp ha⟩
    · obtain ⟨k, rfl⟩ := (mem_rtPath_iff a p).mp hap
      exact hu ⟨k.castSucc, by rw [← p.tail_arcs]; exact (mem_outArcs_iff D u _).mp ha⟩

private lemma sum_outArcs_root_ite_mem {n : ℕ} {D : DecisionDiagram n} (hn : 0 < n)
    {R : Type*} [AddCommMonoid R] (c : R) (p : D.RTPath) :
    (∑ a ∈ D.outArcs D.root, if a ∈ p then c else 0) = c := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hj₀_mem : p.arcs j₀ ∈ D.outArcs D.root := by
    rw [mem_outArcs_iff, p.tail_arcs]
    exact (congrArg p.node (Fin.ext rfl)).trans p.node_zero
  rw [Finset.sum_eq_single (p.arcs j₀)]
  · simp [(mem_rtPath_iff _ p).mpr ⟨j₀, rfl⟩]
  · intro a ha hne
    split_ifs with hap
    · obtain ⟨k, rfl⟩ := (mem_rtPath_iff a p).mp hap
      have hk_layer : k.castSucc = j₀.castSucc := by
        rw [← p.layer_tail_arcs k, (mem_outArcs_iff D D.root _).mp ha, D.layer_root]
        exact Fin.ext rfl
      exact absurd (congrArg p.arcs (Fin.castSucc_inj.mp hk_layer)) hne
    · rfl
  · exact fun hnot ↦ absurd hj₀_mem hnot

private def mkRTPath {n : ℕ} (D : DecisionDiagram n) (hn : 0 < n)
    (arcs : Fin n → D.Arc)
    (h0 : D.tail (arcs ⟨0, hn⟩) = D.root)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n),
      D.tail (arcs ⟨k + 1, hk⟩) = D.head (arcs ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    D.RTPath where
  arcs := arcs
  isRaw := by
    rw [isRawRTPath_def]
    have htail : ∀ (k : ℕ) (hk : k < n),
        D.tail (arcs ⟨k, hk⟩) = pathNode D.root D.head arcs ⟨k, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [show (⟨0, by omega⟩ : Fin (n + 1)) = 0 from Fin.ext rfl, pathNode_zero]
        exact h0
      | succ k _ =>
        intro hk
        rw [show (⟨k + 1, by omega⟩ : Fin (n + 1)) = (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n).succ
          from Fin.ext rfl, pathNode_succ]
        exact hstep k hk
    have hlayer : ∀ (k : ℕ) (hk : k < n), (D.layer (D.tail (arcs ⟨k, hk⟩))).val = k := by
      intro k
      induction k with
      | zero => intro hk; rw [h0, D.layer_root]; rfl
      | succ k ih => intro hk; rw [hstep k hk, D.layer_head, ih (Nat.lt_of_succ_lt hk)]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [show j = ⟨j.val, j.isLt⟩ from Fin.ext rfl,
        show j.castSucc = ⟨j.val, by omega⟩ from Fin.ext rfl]
      exact htail j.val j.isLt
    · rw [show Fin.last n = (⟨n - 1, by omega⟩ : Fin n).succ from Fin.ext (by simp; omega),
        pathNode_succ]
      apply D.eq_terminal_of_layer_last
      apply Fin.ext
      rw [D.layer_head, hlayer (n - 1) (by omega), Fin.val_last]
      omega

private lemma exists_pos_rtPath {n : ℕ} (D : DecisionDiagram n)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (y : D.Arc → R) (hy : IsGenRTFlow D y) (aStar : D.Arc) (haStar : 0 < y aStar) :
    ∃ p : D.RTPath, ∀ j : Fin n, 0 < y (p.arcs j) := by
  classical
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (D.layer_tail_lt aStar)
  have hexists_pos : ∀ {a : D.Arc} {s₁ s₂ : Finset D.Arc},
      0 < y a → a ∈ s₁ → (∑ b ∈ s₁, y b = ∑ b ∈ s₂, y b) → ∃ b ∈ s₂, 0 < y b := by
    intro a s₁ s₂ ha has1 heq
    have hsum_pos : 0 < ∑ b ∈ s₂, y b :=
      heq ▸ lt_of_lt_of_le ha (Finset.single_le_sum (fun b _ ↦ hy.1 b) has1)
    obtain ⟨b, hb, hbp⟩ := Finset.exists_lt_of_sum_lt (by simpa using hsum_pos :
      ∑ _b ∈ s₂, (0 : R) < ∑ b ∈ s₂, y b)
    exact ⟨b, hb, hbp⟩
  have hlayer_ne : ∀ u : D.Node, 0 < (D.layer u).val → (D.layer u).val < n →
      u ≠ D.root ∧ u ≠ D.terminal := by
    intro u h0 hn'
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hr : (D.layer D.root).val = 0 := by rw [D.layer_root]; rfl
      rw [heq, hr] at h0; omega
    · have ht : (D.layer D.terminal).val = n := by rw [D.layer_terminal, Fin.val_last]
      rw [heq, ht] at hn'; omega
  have hfwd : ∀ a : D.Arc, (D.layer (D.tail a)).val + 1 < n → 0 < y a →
      ∃ b : D.Arc, D.tail b = D.head a ∧ 0 < y b := by
    intro a hlt ha
    have hne := hlayer_ne (D.head a) (by rw [D.layer_head]; omega) (by rw [D.layer_head]; exact hlt)
    obtain ⟨b, hb, hbp⟩ := hexists_pos ha ((mem_inArcs_iff D (D.head a) a).mpr rfl)
      (hy.2 (D.head a) hne.1 hne.2)
    exact ⟨b, (mem_outArcs_iff D (D.head a) b).mp hb, hbp⟩
  have hbwd : ∀ a : D.Arc, 0 < (D.layer (D.tail a)).val → 0 < y a →
      ∃ b : D.Arc, D.head b = D.tail a ∧ 0 < y b := by
    intro a hpos ha
    have hne := hlayer_ne (D.tail a) hpos (D.layer_tail_lt a)
    obtain ⟨b, hb, hbp⟩ := hexists_pos ha ((mem_outArcs_iff D (D.tail a) a).mpr rfl)
      (hy.2 (D.tail a) hne.1 hne.2).symm
    exact ⟨b, (mem_inArcs_iff D (D.tail a) b).mp hb, hbp⟩
  have hroot_aux : ∀ (m : ℕ) (a : D.Arc),
      (D.layer (D.tail a)).val = m → 0 < y a →
      ∃ a₀ : D.Arc, D.tail a₀ = D.root ∧ 0 < y a₀ := by
    intro m
    induction m with
    | zero => intro a hm ha; exact ⟨a, D.eq_root_of_layer_zero _ (Fin.ext hm), ha⟩
    | succ m ih =>
      intro a hm ha
      obtain ⟨b, hb_head, hb_pos⟩ := hbwd a (by omega) ha
      exact ih b (by have := D.layer_head b; rw [hb_head, hm] at this; omega) hb_pos
  obtain ⟨a₀, ha₀_tail, ha₀_pos⟩ := hroot_aux (D.layer (D.tail aStar)).val aStar rfl haStar
  let next : D.Arc → D.Arc := fun a ↦
    if h : (D.layer (D.tail a)).val + 1 < n ∧ 0 < y a then
      Classical.choose (hfwd a h.1 h.2)
    else a
  let seq : ℕ → D.Arc := Nat.rec a₀ (fun _ a ↦ next a)
  have hseq : ∀ k : ℕ, k < n → (D.layer (D.tail (seq k))).val = k ∧ 0 < y (seq k) := by
    intro k
    induction k with
    | zero => intro _
              change (D.layer (D.tail a₀)).val = 0 ∧ 0 < y a₀
              rw [ha₀_tail, D.layer_root]; exact ⟨rfl, ha₀_pos⟩
    | succ k ih =>
      intro hk1
      obtain ⟨hlk, hpk⟩ := ih (Nat.lt_of_succ_lt hk1)
      have hcond : (D.layer (D.tail (seq k))).val + 1 < n ∧ 0 < y (seq k) := ⟨by omega, hpk⟩
      change (D.layer (D.tail (next (seq k)))).val = k + 1 ∧ 0 < y (next (seq k))
      dsimp only [next]; rw [dite_eq_left hcond]
      have hspec := Classical.choose_spec (hfwd (seq k) hcond.1 hcond.2)
      have hhead := D.layer_head (seq k); rw [hlk] at hhead; rw [← hspec.1] at hhead
      exact ⟨hhead, hspec.2⟩
  have hstep : ∀ k : ℕ, k + 1 < n → D.tail (seq (k + 1)) = D.head (seq k) := by
    intro k hk
    obtain ⟨hlk, hpk⟩ := hseq k (Nat.lt_of_succ_lt hk)
    have hcond : (D.layer (D.tail (seq k))).val + 1 < n ∧ 0 < y (seq k) := ⟨by omega, hpk⟩
    change D.tail (next (seq k)) = D.head (seq k)
    dsimp only [next]; rw [dite_eq_left hcond]
    exact (Classical.choose_spec (hfwd (seq k) hcond.1 hcond.2)).1
  exact ⟨mkRTPath D hn (fun j ↦ seq j.val) ha₀_tail hstep, fun j ↦ (hseq j.val j.isLt).2⟩

private theorem exists_gen_path_decomposition {n : ℕ} (D : DecisionDiagram n)
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (y : D.Arc → R) (hy : IsGenRTFlow D y) :
    ∃ w : D.RTPath → R,
      (∀ p : D.RTPath, 0 ≤ w p) ∧
      (∀ a : D.Arc, y a = ∑ p : D.RTPath, if a ∈ p then w p else 0) ∧
      (∑ p : D.RTPath, w p = ∑ a ∈ D.outArcs D.root, y a) := by
  classical
  have H : ∀ s : ℕ, ∀ y : D.Arc → R, IsGenRTFlow D y →
      (Finset.univ.filter fun a : D.Arc ↦ 0 < y a).card = s →
      ∃ w : D.RTPath → R,
        (∀ p : D.RTPath, 0 ≤ w p) ∧
        (∀ a : D.Arc, y a = ∑ p : D.RTPath, if a ∈ p then w p else 0) ∧
        (∑ p : D.RTPath, w p = ∑ a ∈ D.outArcs D.root, y a) := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro y hy hs
      set S : Finset D.Arc := Finset.univ.filter fun a : D.Arc ↦ 0 < y a
      by_cases hS : S = ∅
      · have hy0 : ∀ a : D.Arc, y a = 0 := fun a ↦
          le_antisymm (not_lt.mp fun hpos ↦ by
            have hm : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
            rw [hS] at hm; exact Finset.notMem_empty a hm) (hy.1 a)
        refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun a ↦ ?_, by simp [hy0]⟩
        rw [hy0 a]; simp
      · obtain ⟨aStar, haStar⟩ := Finset.ne_empty_iff_nonempty.mp hS
        have haStar_pos : 0 < y aStar := (Finset.mem_filter.mp haStar).2
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (D.layer_tail_lt aStar)
        obtain ⟨p, hp_pos⟩ := exists_pos_rtPath D y hy aStar haStar_pos
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        let lam : R := Finset.univ.inf' hne fun j ↦ y (p.arcs j)
        have hlam_pos : 0 < lam := (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hp_pos j
        obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' hne fun j ↦ y (p.arcs j)
        have hlam_le : ∀ j : Fin n, lam ≤ y (p.arcs j) :=
          fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
        let y' : D.Arc → R := fun a ↦ y a - if a ∈ p then lam else 0
        have hy' : IsGenRTFlow D y' := by
          refine ⟨fun a ↦ ?_, fun u hr ht ↦ ?_⟩
          · dsimp only [y']; split_ifs with hap
            · obtain ⟨j, rfl⟩ := (mem_rtPath_iff a p).mp hap
              exact sub_nonneg.mpr (hlam_le j)
            · rw [sub_zero]; exact hy.1 a
          · dsimp only [y']; simp only [Finset.sum_sub_distrib]
            rw [hy.2 u hr ht, sum_inArcs_ite_mem_eq_sum_outArcs_ite_mem lam p hr ht]
        set S' : Finset D.Arc := Finset.univ.filter fun a : D.Arc ↦ 0 < y' a
        have hsub : S' ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩
          · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, y'] at ha
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            have hite : (0 : R) ≤ if a ∈ p then lam else 0 := by
              split_ifs <;> [exact le_of_lt hlam_pos; exact le_rfl]
            linarith
          · have hm : p.arcs jmin ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_pos jmin⟩
            rw [← heq] at hm
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, y'] at hm
            have hpmin : p.arcs jmin ∈ p := (mem_rtPath_iff _ p).mpr ⟨jmin, rfl⟩
            split_ifs at hm
            have hlam_eq : y (p.arcs jmin) = lam := hjmin.symm
            rw [hlam_eq, sub_self] at hm
            exact lt_irrefl 0 hm
        obtain ⟨w', hw'_nonneg, hw'_eq, hw'_sum⟩ :=
          ih S'.card (hs ▸ Finset.card_lt_card hsub) y' hy' rfl
        let w : D.RTPath → R := fun q ↦ if q = p then w' q + lam else w' q
        refine ⟨w, fun q ↦ ?_, fun a ↦ ?_, ?_⟩
        · dsimp only [w]; split_ifs
          · exact add_nonneg (hw'_nonneg q) (le_of_lt hlam_pos)
          · exact hw'_nonneg q
        · have hterm : ∀ q : D.RTPath, (if a ∈ q then w q else 0) =
              (if a ∈ q then w' q else 0) +
                (if q = p then (if a ∈ p then lam else 0) else 0) := fun q ↦ by
            dsimp only [w]; split_ifs <;> simp_all [add_zero]
          simp_rw [hterm, Finset.sum_add_distrib]
          rw [← hw'_eq a, Finset.sum_ite_eq' Finset.univ p]
          simp only [Finset.mem_univ, ↓reduceIte]
          exact (sub_add_cancel (y a) (if a ∈ p then lam else 0)).symm
        · have hterm : ∀ q : D.RTPath, w q = w' q + (if q = p then lam else 0) := fun q ↦ by
            dsimp only [w]; split_ifs <;> simp
          simp_rw [hterm, Finset.sum_add_distrib]
          rw [hw'_sum, Finset.sum_ite_eq' Finset.univ p]
          simp only [Finset.mem_univ, ↓reduceIte]
          have hval' : (∑ a ∈ D.outArcs D.root, y' a) = (∑ a ∈ D.outArcs D.root, y a) - lam := by
            dsimp only [y']; rw [Finset.sum_sub_distrib, sum_outArcs_root_ite_mem hn lam p]
          rw [hval', sub_add_cancel]
  exact H _ y hy rfl

/-- Predicate stating that `y : D.Arc → ℝ` is a nonnegative root-to-terminal flow on `D`,
satisfying nonnegativity on all arcs and flow conservation at every intermediate node. -/
def IsRTFlow {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℝ) : Prop :=
  (∀ a : D.Arc, 0 ≤ y a) ∧
    ∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
      ∑ a ∈ D.inArcs u, y a = ∑ a ∈ D.outArcs u, y a

/-- Definitional unfolding of `DecisionDiagram.IsRTFlow`. -/
theorem isRTFlow_def {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℝ) :
    D.IsRTFlow y =
      ((∀ a : D.Arc, 0 ≤ y a) ∧
        ∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
          ∑ a ∈ D.inArcs u, y a = ∑ a ∈ D.outArcs u, y a) := by
  rfl

/-- Every arc weight in a nonnegative root-to-terminal flow is nonnegative. -/
theorem IsRTFlow.nonneg {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℝ}
    (hy : D.IsRTFlow y) (a : D.Arc) : 0 ≤ y a :=
  hy.1 a

/-- Flow conservation at any intermediate node `u` of `D` for a root-to-terminal flow. -/
theorem IsRTFlow.conservation {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℝ}
    (hy : D.IsRTFlow y) {u : D.Node} (hr : u ≠ D.root) (ht : u ≠ D.terminal) :
    ∑ a ∈ D.inArcs u, y a = ∑ a ∈ D.outArcs u, y a :=
  hy.2 u hr ht

/-- The arc flow on `D` induced by assigning real weight `w p` to each root-to-terminal path
`p : D.RTPath`. -/
def pathFlow {n : ℕ} (D : DecisionDiagram n) (w : D.RTPath → ℝ) (a : D.Arc) : ℝ :=
  ∑ p : D.RTPath, if a ∈ p then w p else 0

/-- Characterization of `DecisionDiagram.pathFlow` at arc `a`. -/
@[simp, grind =]
theorem pathFlow_apply {n : ℕ} (D : DecisionDiagram n) (w : D.RTPath → ℝ) (a : D.Arc) :
    D.pathFlow w a = ∑ p : D.RTPath, if a ∈ p then w p else 0 := by
  rfl

/-- Any nonnegative weighting `w` of root-to-terminal paths induces a nonnegative root-to-terminal
flow `D.pathFlow w`. -/
theorem isRTFlow_pathFlow {n : ℕ} (D : DecisionDiagram n) {w : D.RTPath → ℝ}
    (hw : ∀ p : D.RTPath, 0 ≤ w p) :
    D.IsRTFlow (D.pathFlow w) := by
  refine ⟨fun a ↦ Finset.sum_nonneg fun p _ ↦ ?_, fun u hr ht ↦ ?_⟩
  · split_ifs
    · exact hw p
    · exact le_rfl
  · simp only [pathFlow_apply]
    rw [Finset.sum_comm, Finset.sum_comm (s := D.outArcs u)]
    exact Finset.sum_congr rfl fun p _ ↦ sum_inArcs_ite_mem_eq_sum_outArcs_ite_mem (w p) p hr ht

/-- On a decision diagram of positive depth `n > 0`, the flow value of `D.pathFlow w` equals the
sum of the path weights `w p`. -/
theorem flowValue_pathFlow {n : ℕ} (D : DecisionDiagram n) (hn : 0 < n) (w : D.RTPath → ℝ) :
    D.flowValue (D.pathFlow w) = ∑ p : D.RTPath, w p := by
  simp only [flowValue_def, pathFlow_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ sum_outArcs_root_ite_mem hn (w p) p

/-- For every coordinate `j : Fin n`, the total `D.pathFlow w` across `D.layerOneArcs j` equals
the sum of `w p` over root-to-terminal paths `p` evaluating to `true` at `j`. -/
theorem sum_layerOneArcs_pathFlow {n : ℕ} (D : DecisionDiagram n) (w : D.RTPath → ℝ)
    (j : Fin n) :
    ∑ a ∈ D.layerOneArcs j, D.pathFlow w a =
      ∑ p : D.RTPath, if p.eval j = true then w p else 0 := by
  simp only [pathFlow_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  obtain ⟨a₀, ⟨ha₀_p, ha₀_layer⟩, ha₀_uniq⟩ := p.existsUnique_arc_at_layer j
  obtain ⟨k, rfl⟩ := (mem_rtPath_iff a₀ p).mp ha₀_p
  obtain rfl : k = j := by
    have hlayer := p.layer_tail_arcs k
    rw [ha₀_layer] at hlayer
    exact Fin.castSucc_inj.mp hlayer.symm
  split_ifs with heval
  · have hmem : p.arcs k ∈ D.layerOneArcs k :=
      (mem_layerOneArcs_iff D k (p.arcs k)).mpr ⟨ha₀_layer, (p.eval_apply k).symm.trans heval⟩
    rw [Finset.sum_eq_single (p.arcs k)]
    · have hm : p.arcs k ∈ p := (mem_rtPath_iff _ p).mpr ⟨k, rfl⟩
      simp [hm]
    · intro a ha hne
      split_ifs with hap
      · exact absurd (ha₀_uniq a ⟨hap, ((mem_layerOneArcs_iff D k a).mp ha).1⟩) hne
      · rfl
    · intro hnot
      exact absurd hmem hnot
  · refine Finset.sum_eq_zero fun a ha ↦ ?_
    split_ifs with hap
    · have ha_eq : a = p.arcs k := ha₀_uniq a ⟨hap, ((mem_layerOneArcs_iff D k a).mp ha).1⟩
      have hlabel : D.label a = true := ((mem_layerOneArcs_iff D k a).mp ha).2
      rw [ha_eq, ← p.eval_apply k] at hlabel
      exact absurd hlabel heval
    · rfl

/-- If `w` is nonnegative on `D.RTPath`, then the number of arcs carrying positive flow under
`D.pathFlow w` is at most `n` times the number of paths with positive weight. -/
theorem card_support_pathFlow_le {n : ℕ} (D : DecisionDiagram n) {w : D.RTPath → ℝ}
    (hw : ∀ p : D.RTPath, 0 ≤ w p) :
    (Finset.univ.filter fun a : D.Arc ↦ 0 < D.pathFlow w a).card ≤
      (Finset.univ.filter fun p : D.RTPath ↦ 0 < w p).card * n := by
  have hsub : (Finset.univ.filter fun a : D.Arc ↦ 0 < D.pathFlow w a) ⊆
      (Finset.univ.filter fun p : D.RTPath ↦ 0 < w p).biUnion
        fun p ↦ Finset.univ.image p.arcs := by
    intro a ha
    rw [Finset.mem_filter] at ha
    by_contra ha_not
    have hzero : D.pathFlow w a = 0 := by
      rw [pathFlow_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      split_ifs with hap
      · obtain ⟨j, rfl⟩ := (mem_rtPath_iff a p).mp hap
        have hp_not : ¬ (0 < w p) := fun hpos ↦ ha_not (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpos⟩,
            Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩)
        exact le_antisymm (not_lt.mp hp_not) (hw p)
      · rfl
    exact lt_irrefl 0 (hzero ▸ ha.2)
  calc
    (Finset.univ.filter fun a : D.Arc ↦ 0 < D.pathFlow w a).card
        ≤ ((Finset.univ.filter fun p : D.RTPath ↦ 0 < w p).biUnion
            fun p ↦ Finset.univ.image p.arcs).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ Finset.univ.filter fun p : D.RTPath ↦ 0 < w p,
          (Finset.univ.image p.arcs).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ Finset.univ.filter fun p : D.RTPath ↦ 0 < w p, n :=
          Finset.sum_le_sum fun p _ ↦ Finset.card_image_le.trans_eq (Finset.card_fin n)
    _ = (Finset.univ.filter fun p : D.RTPath ↦ 0 < w p).card * n := by
          rw [Finset.sum_const, smul_eq_mul]

/-- Every nonnegative root-to-terminal flow `y` on `D` (for any depth `n : ℕ`, including `n = 0`)
decomposes as `D.pathFlow w` for a nonnegative path-weight function `w` whose total weight equals
`D.flowValue y`. -/
theorem IsRTFlow.exists_path_decomposition {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℝ}
    (hy : D.IsRTFlow y) :
    ∃ w : D.RTPath → ℝ,
      (∀ p : D.RTPath, 0 ≤ w p) ∧
      (∀ a : D.Arc, y a = D.pathFlow w a) ∧
      (∑ p : D.RTPath, w p = D.flowValue y) := by
  obtain ⟨w, hw_nonneg, hw_eq, hw_sum⟩ := exists_gen_path_decomposition D y hy
  exact ⟨w, hw_nonneg, hw_eq, hw_sum⟩

/-- Predicate stating that `y : D.Arc → ℤ` is a nonnegative integer root-to-terminal flow on `D`,
satisfying nonnegativity on all arcs and flow conservation at every intermediate node. -/
def IsIntRTFlow {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℤ) : Prop :=
  (∀ a : D.Arc, 0 ≤ y a) ∧
    ∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
      ∑ a ∈ D.inArcs u, y a = ∑ a ∈ D.outArcs u, y a

/-- Definitional unfolding of `DecisionDiagram.IsIntRTFlow`. -/
theorem isIntRTFlow_def {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℤ) :
    D.IsIntRTFlow y =
      ((∀ a : D.Arc, 0 ≤ y a) ∧
        ∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
          ∑ a ∈ D.inArcs u, y a = ∑ a ∈ D.outArcs u, y a) := by
  rfl

/-- Every arc weight in a nonnegative integer root-to-terminal flow is nonnegative. -/
theorem IsIntRTFlow.nonneg {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℤ}
    (hy : D.IsIntRTFlow y) (a : D.Arc) : 0 ≤ y a :=
  hy.1 a

/-- Flow conservation at any intermediate node `u` of `D` for an integer root-to-terminal flow. -/
theorem IsIntRTFlow.conservation {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℤ}
    (hy : D.IsIntRTFlow y) {u : D.Node} (hr : u ≠ D.root) (ht : u ≠ D.terminal) :
    ∑ a ∈ D.inArcs u, y a = ∑ a ∈ D.outArcs u, y a :=
  hy.2 u hr ht

/-- Every nonnegative integer root-to-terminal flow `y` on `D` (for any depth `n : ℕ`) decomposes
into nonnegative integer weights `w : D.RTPath → ℕ` summing to `D.intFlowValue y`. -/
theorem IsIntRTFlow.exists_path_decomposition {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℤ}
    (hy : D.IsIntRTFlow y) :
    ∃ w : D.RTPath → ℕ,
      (∀ a : D.Arc, y a = ∑ p : D.RTPath, if a ∈ p then (w p : ℤ) else 0) ∧
      ((∑ p : D.RTPath, w p : ℤ) = D.intFlowValue y) := by
  obtain ⟨w, hw_nonneg, hw_eq, hw_sum⟩ := exists_gen_path_decomposition D y hy
  refine ⟨fun p ↦ (w p).toNat, fun a ↦ ?_, ?_⟩
  · rw [hw_eq a]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · exact (Int.toNat_of_nonneg (hw_nonneg p)).symm
    · rfl
  · rw [intFlowValue_def, ← hw_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Int.toNat_of_nonneg (hw_nonneg p)

end RTFlowsAndPathDecomposition

section ColoringFlows

/-- Feasibility predicate for the constrained integral network flow program `(F)` on `D`: unit
lower bound on each layer's `1`-arcs, intermediate flow conservation, and `[0, n]` arc bounds. -/
def IsIntegralColoringFlow {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℤ) : Prop :=
  (∀ j : Fin n, 1 ≤ ∑ a ∈ D.layerOneArcs j, y a) ∧
    (∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
      ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0) ∧
    (∀ a : D.Arc, 0 ≤ y a ∧ y a ≤ n)

/-- Definitional unfolding of `DecisionDiagram.IsIntegralColoringFlow`. -/
theorem isIntegralColoringFlow_def {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℤ) :
    D.IsIntegralColoringFlow y =
      ((∀ j : Fin n, 1 ≤ ∑ a ∈ D.layerOneArcs j, y a) ∧
        (∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
          ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0) ∧
        (∀ a : D.Arc, 0 ≤ y a ∧ y a ≤ n)) := by
  rfl

/-- Every feasible integral coloring flow is a nonnegative integer root-to-terminal flow. -/
theorem IsIntegralColoringFlow.isIntRTFlow {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℤ}
    (hy : D.IsIntegralColoringFlow y) : D.IsIntRTFlow y :=
  ⟨fun a ↦ (hy.2.2 a).1, fun u hr ht ↦ sub_eq_zero.mp (hy.2.1 u hr ht)⟩

/-- Layer-`1` coverage inequality for an integral coloring flow. -/
theorem IsIntegralColoringFlow.layerOne_ge {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℤ}
    (hy : D.IsIntegralColoringFlow y) (j : Fin n) :
    1 ≤ ∑ a ∈ D.layerOneArcs j, y a :=
  hy.1 j

/-- Intermediate flow conservation for an integral coloring flow. -/
theorem IsIntegralColoringFlow.conservation {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℤ}
    (hy : D.IsIntegralColoringFlow y) {u : D.Node} (hr : u ≠ D.root) (ht : u ≠ D.terminal) :
    ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0 :=
  hy.2.1 u hr ht

/-- Arc capacity bounds `0 ≤ y a ≤ n` for an integral coloring flow. -/
theorem IsIntegralColoringFlow.bounds {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℤ}
    (hy : D.IsIntegralColoringFlow y) (a : D.Arc) :
    0 ≤ y a ∧ y a ≤ n :=
  hy.2.2 a

/-- Optimal objective value of the constrained integral network flow program `(F)` on `D`. -/
noncomputable def integralFlowVal {n : ℕ} (D : DecisionDiagram n) : ℕ :=
  sInf {k : ℕ | ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y ∧ D.intFlowValue y = (k : ℤ)}

/-- Definitional unfolding of `DecisionDiagram.integralFlowVal`. -/
theorem integralFlowVal_def {n : ℕ} (D : DecisionDiagram n) :
    D.integralFlowVal =
      sInf {k : ℕ | ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y ∧ D.intFlowValue y = (k : ℤ)} := by
  rfl

/-- Whenever the constrained integral flow program on `D` is feasible, it attains its minimum value
`D.integralFlowVal`. -/
theorem IsIntegralColoringFlow.exists_optimal {n : ℕ} {D : DecisionDiagram n}
    (h : ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y) :
    ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y ∧ D.intFlowValue y = (D.integralFlowVal : ℤ) := by
  obtain ⟨y₀, hy₀⟩ := h
  have hval_nonneg : 0 ≤ D.intFlowValue y₀ :=
    Finset.sum_nonneg fun a _ ↦ (hy₀.bounds a).1
  have hne : {k : ℕ | ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y ∧
      D.intFlowValue y = (k : ℤ)}.Nonempty :=
    ⟨(D.intFlowValue y₀).toNat, y₀, hy₀, (Int.toNat_of_nonneg hval_nonneg).symm⟩
  exact Nat.sInf_mem hne

/-- Feasibility predicate for the linear programming relaxation `(F')` on `D`: unit lower bound on
each layer's `1`-arcs, intermediate flow conservation, and `[0, n]` arc bounds. -/
def IsFractionalColoringFlow {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℝ) : Prop :=
  (∀ j : Fin n, 1 ≤ ∑ a ∈ D.layerOneArcs j, y a) ∧
    (∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
      ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0) ∧
    (∀ a : D.Arc, 0 ≤ y a ∧ y a ≤ n)

/-- Definitional unfolding of `DecisionDiagram.IsFractionalColoringFlow`. -/
theorem isFractionalColoringFlow_def {n : ℕ} (D : DecisionDiagram n) (y : D.Arc → ℝ) :
    D.IsFractionalColoringFlow y =
      ((∀ j : Fin n, 1 ≤ ∑ a ∈ D.layerOneArcs j, y a) ∧
        (∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
          ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0) ∧
        (∀ a : D.Arc, 0 ≤ y a ∧ y a ≤ n)) := by
  rfl

/-- Every feasible fractional coloring flow is a nonnegative root-to-terminal flow. -/
theorem IsFractionalColoringFlow.isRTFlow {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℝ}
    (hy : D.IsFractionalColoringFlow y) : D.IsRTFlow y :=
  ⟨fun a ↦ (hy.2.2 a).1, fun u hr ht ↦ sub_eq_zero.mp (hy.2.1 u hr ht)⟩

/-- Layer-`1` coverage inequality for a fractional coloring flow. -/
theorem IsFractionalColoringFlow.layerOne_ge {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℝ}
    (hy : D.IsFractionalColoringFlow y) (j : Fin n) :
    1 ≤ ∑ a ∈ D.layerOneArcs j, y a :=
  hy.1 j

/-- Intermediate flow conservation for a fractional coloring flow. -/
theorem IsFractionalColoringFlow.conservation {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℝ}
    (hy : D.IsFractionalColoringFlow y) {u : D.Node} (hr : u ≠ D.root) (ht : u ≠ D.terminal) :
    ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0 :=
  hy.2.1 u hr ht

/-- Arc capacity bounds `0 ≤ y a ≤ n` for a fractional coloring flow. -/
theorem IsFractionalColoringFlow.bounds {n : ℕ} {D : DecisionDiagram n} {y : D.Arc → ℝ}
    (hy : D.IsFractionalColoringFlow y) (a : D.Arc) :
    0 ≤ y a ∧ y a ≤ n :=
  hy.2.2 a

/-- Optimal objective value of the linear relaxation `(F')` on `D`. -/
noncomputable def fractionalFlowVal {n : ℕ} (D : DecisionDiagram n) : ℝ :=
  sInf {w : ℝ | ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y ∧ D.flowValue y = w}

/-- Definitional unfolding of `DecisionDiagram.fractionalFlowVal`. -/
theorem fractionalFlowVal_def {n : ℕ} (D : DecisionDiagram n) :
    D.fractionalFlowVal =
      sInf {w : ℝ | ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y ∧ D.flowValue y = w} := by
  rfl

private lemma continuous_sum_apply {ι : Type*} (s : Finset ι) :
    Continuous fun y : ι → ℝ ↦ ∑ a ∈ s, y a := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (continuous_apply a).add ih

/-- Whenever the fractional coloring flow program on `D` is feasible, it attains its minimum value
`D.fractionalFlowVal` by compactness of the feasible polytope inside `[0, n]^A`. -/
theorem IsFractionalColoringFlow.exists_optimal {n : ℕ} {D : DecisionDiagram n}
    (h : ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y) :
    ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y ∧ D.flowValue y = D.fractionalFlowVal := by
  let F : Set (D.Arc → ℝ) := {y : D.Arc → ℝ | D.IsFractionalColoringFlow y}
  have hF_closed : IsClosed F := by
    have hF_eq : F =
        (⋂ j : Fin n, {y : D.Arc → ℝ | (1 : ℝ) ≤ ∑ a ∈ D.layerOneArcs j, y a}) ∩
        (⋂ u : D.Node, ⋂ _ : u ≠ D.root, ⋂ _ : u ≠ D.terminal,
          {y : D.Arc → ℝ | ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0}) ∩
        (⋂ a : D.Arc, {y : D.Arc → ℝ | (0 : ℝ) ≤ y a ∧ y a ≤ n}) := by
      ext y
      simp only [F, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        isFractionalColoringFlow_def]
      tauto
    rw [hF_eq]
    refine ((isClosed_iInter fun j ↦ isClosed_le continuous_const
      (continuous_sum_apply (D.layerOneArcs j))).inter
      (isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq
        ((continuous_sum_apply (D.inArcs u)).sub (continuous_sum_apply (D.outArcs u)))
        continuous_const)).inter
      (isClosed_iInter fun a ↦ (isClosed_le continuous_const (continuous_apply a)).inter
        (isClosed_le (continuous_apply a) continuous_const))
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ : D.Arc ↦ isCompact_Icc (a := (0 : ℝ)) (b := n)).of_isClosed_subset
      hF_closed fun y hy a _ ↦ hy.bounds a
  obtain ⟨y₀, hy₀⟩ := h
  obtain ⟨yStar, hyStar_mem, hyStar_min⟩ := hF_compact.exists_isMinOn ⟨y₀, hy₀⟩
    (continuous_sum_apply (D.outArcs D.root)).continuousOn
  have hyStar : D.IsFractionalColoringFlow yStar := hyStar_mem
  have hW_lb : D.flowValue yStar ∈
      lowerBounds {w : ℝ | ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y ∧ D.flowValue y = w} := by
    rintro w ⟨y, hy, rfl⟩; exact hyStar_min hy
  exact ⟨yStar, hyStar, (le_antisymm (csInf_le ⟨D.flowValue yStar, hW_lb⟩ ⟨yStar, hyStar, rfl⟩)
    (le_csInf ⟨D.flowValue yStar, yStar, hyStar, rfl⟩ hW_lb)).symm⟩

private lemma sum_intCast_eq {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Casting an integral coloring flow `y : D.Arc → ℤ` to `ℝ` yields a feasible fractional coloring
flow with identical flow value. -/
theorem IsIntegralColoringFlow.cast_isFractionalColoringFlow {n : ℕ} {D : DecisionDiagram n}
    {y : D.Arc → ℤ} (hy : D.IsIntegralColoringFlow y) :
    D.IsFractionalColoringFlow (fun a ↦ (y a : ℝ)) ∧
      D.flowValue (fun a ↦ (y a : ℝ)) = (D.intFlowValue y : ℝ) := by
  refine ⟨⟨fun j ↦ ?_, fun u hr ht ↦ ?_, fun a ↦ ?_⟩, ?_⟩
  · rw [← sum_intCast_eq, ← Int.cast_one]
    exact Int.cast_le (R := ℝ).mpr (hy.layerOne_ge j)
  · rw [← sum_intCast_eq, ← sum_intCast_eq, ← Int.cast_sub, hy.conservation hr ht, Int.cast_zero]
  · exact ⟨Int.cast_nonneg (hy.bounds a).1,
      (Int.cast_le (R := ℝ).mpr (hy.bounds a).2).trans_eq (Int.cast_natCast n)⟩
  · rw [flowValue_def, intFlowValue_def, sum_intCast_eq]

/-- Whenever the integral coloring flow program on `D` is feasible, the optimal fractional flow
value is at most the optimal integral flow value. -/
theorem fractionalFlowVal_le_integralFlowVal {n : ℕ} (D : DecisionDiagram n)
    (h : ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y) :
    D.fractionalFlowVal ≤ (D.integralFlowVal : ℝ) := by
  obtain ⟨y, hy, hval⟩ := IsIntegralColoringFlow.exists_optimal h
  obtain ⟨hyR, hvalR⟩ := hy.cast_isFractionalColoringFlow
  have hle : D.fractionalFlowVal ≤ D.flowValue fun a ↦ (y a : ℝ) := by
    refine csInf_le ⟨0, ?_⟩ ⟨fun a ↦ (y a : ℝ), hyR, rfl⟩
    rintro w ⟨y', hy', rfl⟩
    exact Finset.sum_nonneg fun a _ ↦ (hy'.bounds a).1
  exact hle.trans_eq (hvalR.trans (by rw [hval]; exact Int.cast_natCast D.integralFlowVal))

end ColoringFlows

section Witnesses

private lemma exampleReducedDiagram_isRTFlow_iff (y : Fin 5 → ℝ) :
    exampleReducedDiagram.IsRTFlow y ↔
      (∀ a : Fin 5, 0 ≤ y a) ∧ y 0 = y 2 ∧ y 1 = y 3 + y 4 := by
  have hin1 : exampleReducedDiagram.inArcs ⟨1, by decide⟩ = {0} := by decide
  have hout1 : exampleReducedDiagram.outArcs ⟨1, by decide⟩ = {2} := by decide
  have hin2 : exampleReducedDiagram.inArcs ⟨2, by decide⟩ = {1} := by decide
  have hout2 : exampleReducedDiagram.outArcs ⟨2, by decide⟩ = {3, 4} := by decide
  rw [isRTFlow_def, and_congr_right_iff]
  intro _
  constructor
  · intro hcons
    have h1 := hcons ⟨1, by decide⟩ (by decide) (by decide)
    have h2 := hcons ⟨2, by decide⟩ (by decide) (by decide)
    rw [hin1, hout1, Finset.sum_singleton, Finset.sum_singleton] at h1
    rw [hin2, hout2, Finset.sum_singleton, Finset.sum_pair (by decide)] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ u hr ht
    fin_cases u <;> dsimp only
    · exact absurd rfl hr
    · rw [hin1, hout1, Finset.sum_singleton, Finset.sum_singleton]; exact h1
    · rw [hin2, hout2, Finset.sum_singleton, Finset.sum_pair (by decide)]; exact h2
    · exact absurd rfl ht

private def witnessOptimalIntFlow : Fin 5 → ℤ :=
  fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 0 | 4 => 1

private lemma witnessOptimalIntFlow_spec :
    exampleReducedDiagram.IsIntegralColoringFlow witnessOptimalIntFlow ∧
      exampleReducedDiagram.intFlowValue witnessOptimalIntFlow = 1 := by
  refine ⟨⟨fun j ↦ ?_, fun u hr ht ↦ ?_, fun a ↦ ?_⟩, by decide⟩
  · fin_cases j <;> decide
  · fin_cases u <;> first | exact absurd rfl hr | exact absurd rfl ht | decide
  · fin_cases a <;> decide

/-- Positive witness on `exampleReducedDiagram`: there exists a feasible integral coloring flow
(hence also a feasible fractional coloring flow) of value `1`. -/
theorem exampleReducedDiagram_exists_isIntegralColoringFlow :
    ∃ y : exampleReducedDiagram.Arc → ℤ,
      exampleReducedDiagram.IsIntegralColoringFlow y ∧
        exampleReducedDiagram.intFlowValue y = 1 :=
  ⟨witnessOptimalIntFlow, witnessOptimalIntFlow_spec⟩

/-- Positive witness on `exampleReducedDiagram`: there exists a multi-branch feasible integral
coloring flow of value `2` assigning positive weight to both outgoing arcs of the root. -/
theorem exampleReducedDiagram_exists_multiBranch_isIntegralColoringFlow :
    ∃ y : exampleReducedDiagram.Arc → ℤ,
      exampleReducedDiagram.IsIntegralColoringFlow y ∧
        exampleReducedDiagram.intFlowValue y = 2 := by
  let y : Fin 5 → ℤ := fun | 0 => 1 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => 1
  refine ⟨y, ⟨fun j ↦ ?_, fun u hr ht ↦ ?_, fun a ↦ ?_⟩, by decide⟩
  · fin_cases j <;> decide
  · fin_cases u <;> first | exact absurd rfl hr | exact absurd rfl ht | decide
  · fin_cases a <;> decide

/-- On `exampleReducedDiagram`, the optimal fractional flow value equals `1`. -/
theorem exampleReducedDiagram_fractionalFlowVal :
    exampleReducedDiagram.fractionalFlowVal = 1 := by
  obtain ⟨hyInt, hvalInt⟩ := witnessOptimalIntFlow_spec
  obtain ⟨hyFrac, hvalFrac⟩ := hyInt.cast_isFractionalColoringFlow
  have h1 : exampleReducedDiagram.flowValue (fun a ↦ (witnessOptimalIntFlow a : ℝ)) = 1 := by
    rw [hvalFrac, hvalInt]; norm_num
  let W : Set ℝ := {w : ℝ | ∃ y : exampleReducedDiagram.Arc → ℝ,
    exampleReducedDiagram.IsFractionalColoringFlow y ∧ exampleReducedDiagram.flowValue y = w}
  have hub : exampleReducedDiagram.fractionalFlowVal ≤ 1 := by
    have hlb0 : (0 : ℝ) ∈ lowerBounds W := by
      rintro w ⟨y', hy', rfl⟩; exact Finset.sum_nonneg fun a _ ↦ (hy'.bounds a).1
    exact (csInf_le ⟨0, hlb0⟩ ⟨fun a ↦ (witnessOptimalIntFlow a : ℝ), hyFrac, rfl⟩).trans_eq h1
  have hlb : 1 ≤ exampleReducedDiagram.fractionalFlowVal := by
    refine le_csInf ⟨1, fun a ↦ (witnessOptimalIntFlow a : ℝ), hyFrac, h1⟩ ?_
    rintro w ⟨y, hy, rfl⟩
    have hcov0 : (1 : ℝ) ≤ ∑ a ∈ exampleReducedDiagram.layerOneArcs 0, y a := hy.layerOne_ge 0
    have hb0 : 0 ≤ y 0 := (hy.bounds 0).1
    have hl0 : exampleReducedDiagram.layerOneArcs 0 = {1} := by decide
    have hout0 : exampleReducedDiagram.outArcs exampleReducedDiagram.root = {0, 1} := by decide
    rw [hl0, Finset.sum_singleton] at hcov0
    rw [flowValue_def, hout0, Finset.sum_pair (by decide)]
    linarith
  exact le_antisymm hub hlb

/-- On `exampleReducedDiagram`, the optimal integral flow value equals `1`. -/
theorem exampleReducedDiagram_integralFlowVal :
    exampleReducedDiagram.integralFlowVal = 1 := by
  obtain ⟨hyInt, hvalInt⟩ := witnessOptimalIntFlow_spec
  have hub : exampleReducedDiagram.integralFlowVal ≤ 1 :=
    Nat.sInf_le ⟨witnessOptimalIntFlow, hyInt, hvalInt⟩
  have hlb : (1 : ℝ) ≤ (exampleReducedDiagram.integralFlowVal : ℝ) := by
    rw [← exampleReducedDiagram_fractionalFlowVal]
    exact exampleReducedDiagram.fractionalFlowVal_le_integralFlowVal ⟨witnessOptimalIntFlow, hyInt⟩
  exact le_antisymm hub (by exact_mod_cast hlb)

/-- Negative witness on `exampleReducedDiagram`: placing unit flow on arc `1` alone violates
intermediate flow conservation at node `2`. -/
theorem exampleReducedDiagram_not_isRTFlow_conservation :
    ¬ exampleReducedDiagram.IsRTFlow (fun a : Fin 5 ↦ if a = 1 then (1 : ℝ) else 0) := by
  rw [exampleReducedDiagram_isRTFlow_iff]
  rintro ⟨_, _, h2⟩
  norm_num at h2

/-- Negative witness on `exampleReducedDiagram`: placing unit flow along the path `(0, 2)` yields
a valid nonnegative `r`-`t` flow of value `1` that violates layer-`1` coverage at coordinate `0`. -/
theorem exampleReducedDiagram_isRTFlow_not_layerOne :
    exampleReducedDiagram.IsRTFlow (fun a : Fin 5 ↦ if a = 0 ∨ a = 2 then (1 : ℝ) else 0) ∧
      ¬ exampleReducedDiagram.IsFractionalColoringFlow
        (fun a : Fin 5 ↦ if a = 0 ∨ a = 2 then (1 : ℝ) else 0) := by
  have hl0 : exampleReducedDiagram.layerOneArcs 0 = {1} := by decide
  rw [exampleReducedDiagram_isRTFlow_iff]
  refine ⟨⟨fun a ↦ ?_, rfl, ?_⟩, fun hy ↦ ?_⟩
  · fin_cases a <;> norm_num
  · norm_num
  · have hcov0 := hy.layerOne_ge 0
    rw [hl0, Finset.sum_singleton] at hcov0
    norm_num at hcov0

/-- Negative witness on `exampleReducedDiagram`: placing weight `3` on arcs `0, 2` and `1` on arcs
`1, 4` yields a valid `r`-`t` flow with layer-`1` coverage that violates the capacity bound
`y a ≤ 2`. -/
theorem exampleReducedDiagram_isRTFlow_not_upperBound :
    let y : Fin 5 → ℝ :=
      fun a ↦ if a = 0 ∨ a = 2 then 3 else if a = 1 ∨ a = 4 then 1 else 0
    exampleReducedDiagram.IsRTFlow y ∧
      (∀ j : Fin 2, 1 ≤ ∑ a ∈ exampleReducedDiagram.layerOneArcs j, y a) ∧
      ¬ exampleReducedDiagram.IsFractionalColoringFlow y := by
  intro y
  have hl0 : exampleReducedDiagram.layerOneArcs ⟨0, by decide⟩ = {1} := by decide
  have hl1 : exampleReducedDiagram.layerOneArcs ⟨1, by decide⟩ = {4} := by decide
  rw [exampleReducedDiagram_isRTFlow_iff]
  refine ⟨⟨fun a ↦ ?_, ?_, ?_⟩, fun j ↦ ?_, fun hy ↦ ?_⟩
  · fin_cases a <;> dsimp [y] <;> norm_num
  · dsimp [y]
  · dsimp [y]; norm_num
  · fin_cases j <;> dsimp only
    · rw [hl0, Finset.sum_singleton]; dsimp [y]; norm_num
    · rw [hl1, Finset.sum_singleton]; dsimp [y]; norm_num
  · have hb0 := (hy.bounds 0).2
    dsimp [y] at hb0
    norm_num at hb0

end Witnesses

end PaperLib.Combinatorics.DecisionDiagram
