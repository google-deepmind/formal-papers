/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.LatticePath.SkewDyck.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Sublists

/-!
# Bijection Between Marked Ordered Trees and Skew Dyck Paths

Canonical bijections between marked ordered trees, decorated Dyck paths, and skew Dyck paths
(Deutsch–Munarini–Rinaldi 2010; Kemp 1990), together with metric-preservation theorems,
computable finite size slices, and low-order benchmarks.

## Main declarations

- `Combinatorics.MarkedOrderedTree.toDecoratedDyckPath`,
  `Combinatorics.MarkedOrderedTree.toSkewPath` (with backward-compatibility alias
  `Combinatorics.MarkedOrderedTree.toSkewDyckPath`),
  `Combinatorics.DecoratedDyckPath.toMarkedOrderedTree`,
  `Combinatorics.markedOrderedTreeEquivDecoratedDyckPath`,
  `Combinatorics.markedOrderedTreeEquivSkewDyckPath`.
- `Combinatorics.MarkedOrderedTree.size_eq_semilength_add_one`,
  `Combinatorics.MarkedOrderedTree.size_eq_skewPath_semilength_add_one`
  (`Combinatorics.MarkedOrderedTree.size_eq_skew_semilength_add_one`),
  `Combinatorics.MarkedOrderedTree.height_eq_maxHeight_add_one`,
  `Combinatorics.MarkedOrderedTree.height_eq_skewPath_maxHeight_add_one`
  (`Combinatorics.MarkedOrderedTree.height_eq_skew_maxHeight_add_one`),
  `Combinatorics.MarkedOrderedTree.levelCount_eq_peakCountAt`,
  `Combinatorics.MarkedOrderedTree.levelCount_eq_skewPath_peakCountAt`
  (`Combinatorics.MarkedOrderedTree.levelCount_eq_skew_peakCountAt`),
  `Combinatorics.MarkedOrderedTree.deepestNodes_eq_peakCountAt_maxHeight`,
  `Combinatorics.MarkedOrderedTree.deepestNodes_eq_skewPath_peakCountAt_maxHeight`
  (`Combinatorics.MarkedOrderedTree.deepestNodes_eq_skew_peakCountAt_maxHeight`).
- `Combinatorics.treesOfSize`, `Combinatorics.nonLeafTreesOfSize`,
  `Combinatorics.mem_treesOfSize_iff`, `Combinatorics.mem_nonLeafTreesOfSize_iff`,
  `Combinatorics.instFintypeSubtypeSize`, `Combinatorics.instFintypeSubtypeSkewSemilength`,
  `Combinatorics.card_subtype_skewSemilength_eq`, and low-order benchmarks
  `Combinatorics.card_treesOfSize_one`..`four` and
  `Combinatorics.sum_deepestNodes_treesOfSize_four`.

## References

* Helmut Prodinger, *Deepest nodes in marked ordered trees*, arXiv:2202.05455 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

/-! ### Encoding of marked ordered trees as decorated Dyck paths -/

private def decUpCount (l : List DecoratedDyckStep) : ℕ := l.count .up

private def decDownCount (l : List DecoratedDyckStep) : ℕ := l.count .downBlack + l.count .downRed

private theorem decUpCount_up : decUpCount [.up] = 1 := rfl

private theorem decDownCount_up : decDownCount [.up] = 0 := rfl

private theorem decUpCount_down {d : DecoratedDyckStep}
    (hd : d = .downBlack ∨ d = .downRed) : decUpCount [d] = 0 := by rcases hd with rfl | rfl <;> rfl

private theorem decDownCount_down {d : DecoratedDyckStep}
    (hd : d = .downBlack ∨ d = .downRed) : decDownCount [d] = 1 := by
  rcases hd with rfl | rfl <;> rfl

private def decHeightAt (l : List DecoratedDyckStep) (k : ℕ) : ℕ :=
  decUpCount (l.take k) - decDownCount (l.take k)

private def decMaxHeight (l : List DecoratedDyckStep) : ℕ :=
  ((List.range (l.length + 1)).map (decHeightAt l)).foldr max 0

private def decPeakCountAt (l : List DecoratedDyckStep) (h : ℕ) : ℕ :=
  ((List.range l.length).filter
    (fun i ↦ isDecPeakAt l i && decide (decHeightAt l (i + 1) = h))).length

mutual
  private def MarkedOrderedTree.toSteps : MarkedOrderedTree → List DecoratedDyckStep
    | .leaf => []
    | .node t => t.toSteps

  private def NonLeafMarkedTree.toSteps : NonLeafMarkedTree → List DecoratedDyckStep
    | .unmarked head tail =>
      [.up] ++ head.toSteps ++ [.downBlack] ++ MarkedOrderedTree.toStepsList tail
    | .marked left right =>
      MarkedOrderedTree.toStepsList left ++ [.up] ++ right.toSteps ++ [.downRed]

  private def MarkedOrderedTree.toStepsList : List MarkedOrderedTree → List DecoratedDyckStep
    | [] => []
    | c :: cs => [.up] ++ c.toSteps ++ [.downBlack] ++ MarkedOrderedTree.toStepsList cs
end

private theorem getLast?_toStepsList (l : List MarkedOrderedTree) :
    (l = [] ∧ MarkedOrderedTree.toStepsList l = []) ∨
      (MarkedOrderedTree.toStepsList l).getLast? = some .downBlack := by
  induction l with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons c cs ih =>
    right; rw [MarkedOrderedTree.toStepsList]
    rcases ih with ⟨rfl, hcs⟩ | hcs
    · rw [hcs, List.append_nil]; exact List.getLast?_concat
    · exact (List.getLast?_append_of_ne_nil _ (fun h ↦ by simp [h] at hcs)).trans hcs

private theorem toSteps_nonLeaf_endpoints :
    ∀ t : NonLeafMarkedTree, t.toSteps.head? = some .up ∧
      (t.toSteps.getLast? = some .downBlack ∨ t.toSteps.getLast? = some .downRed)
  | .unmarked head tail => by
    refine ⟨by simp [NonLeafMarkedTree.toSteps], Or.inl ?_⟩; rw [NonLeafMarkedTree.toSteps]
    rcases getLast?_toStepsList tail with ⟨rfl, htail⟩ | htail
    · rw [htail, List.append_nil]; exact List.getLast?_concat
    · exact (List.getLast?_append_of_ne_nil _ (fun h ↦ by simp [h] at htail)).trans htail
  | .marked left right =>
    ⟨by cases left <;> simp [NonLeafMarkedTree.toSteps, MarkedOrderedTree.toStepsList],
      Or.inr (by rw [NonLeafMarkedTree.toSteps]; exact List.getLast?_concat)⟩

private theorem toSteps_head?_ne_downRed :
    ∀ T : MarkedOrderedTree, T.toSteps.head? ≠ some .downRed
  | .leaf => by simp [MarkedOrderedTree.toSteps]
  | .node t => by rw [MarkedOrderedTree.toSteps, (toSteps_nonLeaf_endpoints t).1]; simp

private theorem infix_two_iff_exists_getElem? {α : Type*} (a b : α) (l : List α) :
    [a, b] <:+: l ↔ ∃ i : ℕ, l[i]? = some a ∧ l[i + 1]? = some b := by
  constructor
  · rintro ⟨s, t, rfl⟩; refine ⟨s.length, by simp, ?_⟩
    have h1 := List.getElem?_append_right (l₁ := s) (l₂ := [a, b] ++ t) (Nat.le_succ s.length)
    rw [List.append_assoc]; simp
  · rintro ⟨i, hi1, hi2⟩; refine ⟨l.take i, l.drop (i + 2), ?_⟩
    have hmid : (l.drop i).take 2 = [a, b] := by
      have h0 : (l.drop i)[0]? = some a := by simpa using hi1
      have h1 : (l.drop i)[1]? = some b := by simpa [Nat.add_comm 1 i] using hi2
      rcases hd : l.drop i with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp_all
    have hsplit : l.drop i = [a, b] ++ l.drop (i + 2) := by
      have htd := List.take_append_drop 2 (l.drop i); rw [hmid, List.drop_drop] at htd
      exact htd.symm
    rw [List.append_assoc, ← hsplit, List.take_append_drop]

private theorem no_infix_two_append {α : Type*} {a b : α} {l₁ l₂ : List α}
    (h1 : ¬ ([a, b] <:+: l₁)) (h2 : ¬ ([a, b] <:+: l₂))
    (h12 : ¬ (l₁.getLast? = some a ∧ l₂.head? = some b)) : ¬ ([a, b] <:+: l₁ ++ l₂) := by
  rw [infix_two_iff_exists_getElem?] at h1 h2 ⊢; rintro ⟨i, hi1, hi2⟩
  rcases Nat.lt_trichotomy (i + 1) l₁.length with hlt | heq | hgt
  · exact h1 ⟨i, by simpa [List.getElem?_append_left (by omega : i < l₁.length)] using hi1,
      by simpa [List.getElem?_append_left hlt] using hi2⟩
  · apply h12; constructor
    · have hi1' : l₁[i]? = some a :=
        by simpa [List.getElem?_append_left (by omega : i < l₁.length)] using hi1
      rw [List.getLast?_eq_getElem?]; exact (by omega : l₁.length - 1 = i) ▸ hi1'
    · have h1' := List.getElem?_append_right (l₁ := l₁) (l₂ := l₂) (by omega : l₁.length ≤ i + 1)
      rw [heq, Nat.sub_self] at h1'; rw [List.head?_eq_getElem?, ← h1', ← heq]; exact hi2
  · refine h2 ⟨i - l₁.length,
      by simpa [List.getElem?_append_right (by omega : l₁.length ≤ i)] using hi1, ?_⟩
    simpa [List.getElem?_append_right (by omega : l₁.length ≤ i + 1),
      show i + 1 - l₁.length = i - l₁.length + 1 from by omega] using hi2

private theorem decUpCount_append (l₁ l₂ : List DecoratedDyckStep) :
    decUpCount (l₁ ++ l₂) = decUpCount l₁ + decUpCount l₂ := by simp [decUpCount, List.count_append]

private theorem decDownCount_append (l₁ l₂ : List DecoratedDyckStep) :
    decDownCount (l₁ ++ l₂) = decDownCount l₁ + decDownCount l₂ := by
  simp [decDownCount, List.count_append]; omega

private theorem decUp_eq_decDown_nest {u : List DecoratedDyckStep} {d : DecoratedDyckStep}
    (hd : d = .downBlack ∨ d = .downRed) (hb : decUpCount u = decDownCount u) :
    decUpCount ([.up] ++ u ++ [d]) = decDownCount ([.up] ++ u ++ [d]) := by
  have h1 := decUpCount_up; have h2 := decDownCount_up
  have h3 := decUpCount_down hd; have h4 := decDownCount_down hd
  rw [decUpCount_append, decUpCount_append, decDownCount_append, decDownCount_append]; omega

private theorem prefix_of_prefix_append_le {α : Type*} {p l₁ l₂ : List α}
    (h : p <+: l₁ ++ l₂) (hlen : p.length ≤ l₁.length) : p <+: l₁ := by
  rcases h with ⟨t, ht⟩; refine ⟨l₁.drop p.length, ?_⟩
  have h1 := congr_arg (List.take p.length) ht
  rw [List.take_append_of_le_length le_rfl, List.take_length,
    List.take_append_of_le_length hlen] at h1
  have htd := List.take_append_drop p.length l₁; rw [← h1] at htd; exact htd

private theorem prefix_nonneg_append {l₁ l₂ : List DecoratedDyckStep}
    (hb₁ : decUpCount l₁ = decDownCount l₁) (hp₁ : ∀ p, p <+: l₁ → decDownCount p ≤ decUpCount p)
    (hp₂ : ∀ p, p <+: l₂ → decDownCount p ≤ decUpCount p) :
    ∀ p, p <+: l₁ ++ l₂ → decDownCount p ≤ decUpCount p := by
  intro p hp; rcases le_or_gt p.length l₁.length with hlen | hlen
  · exact hp₁ p (prefix_of_prefix_append_le hp hlen)
  · rcases hp with ⟨t, ht⟩
    have htake : p.take l₁.length = l₁ := by
      have h1 := congr_arg (List.take l₁.length) ht
      rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length le_rfl,
        List.take_length] at h1; exact h1
    have hdrop : p.drop l₁.length <+: l₂ := ⟨t, by
      have h1 := congr_arg (List.drop l₁.length) ht
      rw [List.drop_append_of_le_length (by omega), List.drop_append_of_le_length le_rfl] at h1
      simpa using h1⟩
    rw [← List.take_append_drop l₁.length p, htake, decUpCount_append, decDownCount_append]
    have := hp₂ _ hdrop; omega

private theorem prefix_nonneg_nest {u : List DecoratedDyckStep} {d : DecoratedDyckStep}
    (hd : d = .downBlack ∨ d = .downRed) (hb : decUpCount u = decDownCount u)
    (hp : ∀ p, p <+: u → decDownCount p ≤ decUpCount p) :
    ∀ p, p <+: [.up] ++ u ++ [d] → decDownCount p ≤ decUpCount p := by
  have hup1 := decUpCount_up; have hdn1 := decDownCount_up
  have hupd := decUpCount_down hd; have hdnd := decDownCount_down hd
  intro p hp_in; rcases le_or_gt p.length ([DecoratedDyckStep.up] ++ u).length with hp1 | hp1
  · rcases prefix_of_prefix_append_le hp_in hp1 with ⟨s, hs⟩; rcases p with _ | ⟨x, p'⟩
    · simp [decUpCount, decDownCount]
    · simp only [List.cons_append, List.cons.injEq] at hs; rcases hs with ⟨rfl, hs'⟩
      rw [← List.singleton_append, decUpCount_append, decDownCount_append]
      have := hp p' ⟨s, hs'⟩; omega
  · rcases hp_in with ⟨t, ht⟩
    have hlen : p.length = ([DecoratedDyckStep.up] ++ u ++ [d]).length := by
      have hlt := congr_arg List.length ht; simp at hp1 hlt ⊢; omega
    have hpeq : p = [DecoratedDyckStep.up] ++ u ++ [d] := by
      have h1 := congr_arg (List.take p.length) ht
      rw [List.take_append_of_le_length le_rfl, List.take_length, hlen, List.take_length] at h1
      exact h1
    rw [hpeq, decUpCount_append, decUpCount_append, decDownCount_append, decDownCount_append]; omega

private theorem getLast?_cons_concat {α : Type*} (x : α) (u : List α) (d : α) :
    (x :: (u ++ [d])).getLast? = some d := by rw [← List.cons_append]; exact List.getLast?_concat

private theorem not_infix_two_singleton {α : Type*} (a b x : α) : ¬ ([a, b] <:+: [x]) := by
  intro h; have := h.length_le; simp at this

private abbrev ValidWord (l : List DecoratedDyckStep) : Prop :=
  decUpCount l = decDownCount l ∧ (∀ p, p <+: l → decDownCount p ≤ decUpCount p) ∧
  ¬ ([.up, .downRed] <:+: l) ∧ ¬ ([.downRed, .up] <:+: l)

private theorem validWord_nil : ValidWord [] :=
  ⟨rfl, fun p hp ↦ by rw [List.prefix_nil] at hp; subst hp; rfl, by simp, by simp⟩

private theorem validWord_append {l₁ l₂ : List DecoratedDyckStep}
    (h1 : ValidWord l₁) (h2 : ValidWord l₂)
    (hur : ¬ (l₁.getLast? = some .up ∧ l₂.head? = some .downRed))
    (hru : ¬ (l₁.getLast? = some .downRed ∧ l₂.head? = some .up)) : ValidWord (l₁ ++ l₂) :=
  ⟨by rw [decUpCount_append, decDownCount_append, h1.1, h2.1],
   prefix_nonneg_append h1.1 h1.2.1 h2.2.1,
   no_infix_two_append h1.2.2.1 h2.2.2.1 hur, no_infix_two_append h1.2.2.2 h2.2.2.2 hru⟩

private theorem validWord_nest {u : List DecoratedDyckStep} {d : DecoratedDyckStep}
    (hd : d = .downBlack ∨ d = .downRed) (hu : ValidWord u)
    (hhead : u.head? ≠ some .downRed) (hlast : d = .downRed → u ≠ [] ∧ u.getLast? ≠ some .up) :
    ValidWord ([.up] ++ u ++ [d]) :=
  ⟨decUp_eq_decDown_nest hd hu.1, prefix_nonneg_nest hd hu.1 hu.2.1,
    no_infix_two_append (no_infix_two_append (not_infix_two_singleton _ _ _) hu.2.2.1
      (fun ⟨_, h⟩ ↦ hhead h)) (not_infix_two_singleton _ _ _) (fun ⟨hl, hd'⟩ ↦ by
        cases hd'; obtain ⟨hne, hgl⟩ := hlast rfl
        rw [← List.singleton_append, List.getLast?_append_of_ne_nil _ hne] at hl; exact hgl hl),
    no_infix_two_append (no_infix_two_append (not_infix_two_singleton _ _ _) hu.2.2.2
      (fun ⟨h, _⟩ ↦ by cases h)) (not_infix_two_singleton _ _ _)
      (fun ⟨_, hd'⟩ ↦ by rcases hd with rfl | rfl <;> cases hd')⟩

private theorem toStepsList_valid (l : List MarkedOrderedTree)
    (hl : ∀ c ∈ l, ValidWord c.toSteps) : ValidWord (MarkedOrderedTree.toStepsList l) := by
  induction l with
  | nil => exact validWord_nil
  | cons c cs ih =>
    rw [MarkedOrderedTree.toStepsList]
    exact validWord_append (validWord_nest (Or.inl rfl) (hl c List.mem_cons_self)
        (toSteps_head?_ne_downRed c) (fun h ↦ by cases h))
      (ih (fun x hx ↦ hl x (List.mem_cons_of_mem c hx)))
      (by cases cs <;> simp [MarkedOrderedTree.toStepsList]) (by simp [getLast?_cons_concat])

private theorem toSteps_valid :
    (∀ T : MarkedOrderedTree, ValidWord T.toSteps) ∧
      (∀ t : NonLeafMarkedTree, ValidWord t.toSteps) := by
  apply MarkedOrderedTree.rec_mutual (fun T ↦ ValidWord T.toSteps) (fun t ↦ ValidWord t.toSteps)
  · exact validWord_nil
  · intro t ht; simpa [MarkedOrderedTree.toSteps] using ht
  · intro head tail hh htail; rw [NonLeafMarkedTree.toSteps]
    exact validWord_append
      (validWord_nest (Or.inl rfl) hh (toSteps_head?_ne_downRed head) (fun h ↦ by cases h))
      (toStepsList_valid tail htail) (by cases tail <;> simp [MarkedOrderedTree.toStepsList])
      (by simp [getLast?_cons_concat])
  · intro left right hleft hr
    rw [show (NonLeafMarkedTree.marked left right).toSteps =
      MarkedOrderedTree.toStepsList left ++ ([.up] ++ right.toSteps ++ [.downRed])
      from by simp [NonLeafMarkedTree.toSteps, List.append_assoc]]
    refine validWord_append (toStepsList_valid left hleft)
      (validWord_nest (Or.inr rfl) hr (by rw [(toSteps_nonLeaf_endpoints right).1]; simp)
        (fun _ ↦ ⟨fun h0 ↦ by
            have hh := (toSteps_nonLeaf_endpoints right).1; rw [h0] at hh; simp at hh,
          fun hgl ↦ by
            rcases (toSteps_nonLeaf_endpoints right).2 with h | h <;> (rw [h] at hgl; cases hgl)⟩))
      (by rintro ⟨_, h⟩; cases h)
      (by rintro ⟨hlast, _⟩; rcases getLast?_toStepsList left with ⟨rfl, h0⟩ | hl <;>
            [rw [h0] at hlast; rw [hl] at hlast] <;> cases hlast)

/-- Encodes a marked ordered tree as a decorated Dyck path. -/
def MarkedOrderedTree.toDecoratedDyckPath (T : MarkedOrderedTree) : DecoratedDyckPath where
  toList := T.toSteps
  count_up_eq := (toSteps_valid.1 T).1
  prefix_nonneg := (toSteps_valid.1 T).2.1
  no_up_downRed := (toSteps_valid.1 T).2.2.1
  no_downRed_up := (toSteps_valid.1 T).2.2.2

@[simp] private theorem MarkedOrderedTree.toList_toDecoratedDyckPath (T : MarkedOrderedTree) :
    T.toDecoratedDyckPath.toList = T.toSteps := rfl

/-- Encodes a marked ordered tree as a skew Dyck path (canonical tree-to-skew-path
encoding factored onto `DecoratedDyckPath.toSkewDyckPath`). -/
@[expose] def MarkedOrderedTree.toSkewPath (T : MarkedOrderedTree) : SkewDyckPath :=
  T.toDecoratedDyckPath.toSkewDyckPath

/-- Definitional expansion of `MarkedOrderedTree.toSkewPath` via
`DecoratedDyckPath.toSkewDyckPath`. -/
theorem MarkedOrderedTree.toSkewPath_def (T : MarkedOrderedTree) :
    T.toSkewPath = T.toDecoratedDyckPath.toSkewDyckPath := by rfl

/-- Expresses `T.toSkewPath` via `T.toDecoratedDyckPath.toSkewDyckPath`. -/
@[simp, grind =] theorem MarkedOrderedTree.toSkewPath_eq (T : MarkedOrderedTree) :
    T.toSkewPath = T.toDecoratedDyckPath.toSkewDyckPath := by rfl

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatibility alias for `Combinatorics.MarkedOrderedTree.toSkewPath`. -/
abbrev MarkedOrderedTree.toSkewDyckPath (T : MarkedOrderedTree) : SkewDyckPath :=
  T.toSkewPath

/-- Expresses `T.toSkewDyckPath` via `T.toDecoratedDyckPath.toSkewDyckPath`. -/
@[grind =] theorem MarkedOrderedTree.toSkewDyckPath_eq (T : MarkedOrderedTree) :
    T.toSkewDyckPath = T.toDecoratedDyckPath.toSkewDyckPath := by rfl

/-! ### Injectivity of the path encoding -/

private theorem first_return_unique {u₁ u₂ v₁ v₂ : List DecoratedDyckStep}
    {d₁ d₂ : DecoratedDyckStep}
    (hd₁ : d₁ = .downBlack ∨ d₁ = .downRed) (hd₂ : d₂ = .downBlack ∨ d₂ = .downRed)
    (hb₁ : decUpCount u₁ = decDownCount u₁) (hb₂ : decUpCount u₂ = decDownCount u₂)
    (hp₁ : ∀ p, p <+: u₁ → decDownCount p ≤ decUpCount p)
    (hp₂ : ∀ p, p <+: u₂ → decDownCount p ≤ decUpCount p)
    (heq : [.up] ++ u₁ ++ [d₁] ++ v₁ = [.up] ++ u₂ ++ [d₂] ++ v₂) :
    u₁ = u₂ ∧ d₁ = d₂ ∧ v₁ = v₂ := by
  have hle : ∀ {x y a b : List DecoratedDyckStep} {dx dy : DecoratedDyckStep},
      (dx = .downBlack ∨ dx = .downRed) → decUpCount x = decDownCount x →
      (∀ p, p <+: y → decDownCount p ≤ decUpCount p) →
      x ++ dx :: a = y ++ dy :: b → y.length ≤ x.length := by
    intro x y a b dx dy hdx hbx hpy hxy
    by_contra hlt; have hlt' : x.length + 1 ≤ y.length := by omega
    have h1 := congr_arg (List.take (x.length + 1)) hxy
    rw [List.take_append_of_le_length hlt'] at h1
    have h1' : (x ++ dx :: a).take (x.length + 1) = x ++ [dx] := by
      rw [← List.singleton_append, ← List.append_assoc, List.take_append_of_le_length (by simp)]
      simp
    rw [h1'] at h1
    have hp := hpy (x ++ [dx]) ⟨y.drop (x.length + 1), by rw [h1, List.take_append_drop]⟩
    rw [decUpCount_append, decDownCount_append] at hp
    have hupx := decUpCount_down hdx; have hdnx := decDownCount_down hdx; omega
  have htail : u₁ ++ d₁ :: v₁ = u₂ ++ d₂ :: v₂ := by simpa [List.append_assoc] using heq
  have hlen : u₁.length = u₂.length :=
    le_antisymm (hle hd₂ hb₂ hp₁ htail.symm) (hle hd₁ hb₁ hp₂ htail)
  have hu : u₁ = u₂ := by simpa [hlen] using congr_arg (List.take u₁.length) htail
  subst hu; cases List.append_cancel_left htail; exact ⟨rfl, rfl, rfl⟩

private def splitNonLeaf :
    NonLeafMarkedTree → MarkedOrderedTree × DecoratedDyckStep × Option NonLeafMarkedTree
  | .unmarked h [] => (h, .downBlack, none)
  | .unmarked h (c :: ts) => (h, .downBlack, some (.unmarked c ts))
  | .marked [] r => (.node r, .downRed, none)
  | .marked (c :: ls) r => (c, .downBlack, some (.marked ls r))

private def optNonLeafSteps : Option NonLeafMarkedTree → List DecoratedDyckStep
  | none => []
  | some t => t.toSteps

private theorem splitNonLeaf_injective : Function.Injective splitNonLeaf := by
  intro t₁ t₂ h
  rcases t₁ with ⟨h₁, _ | ⟨c₁, ts₁⟩⟩ | ⟨_ | ⟨c₁, ls₁⟩, r₁⟩ <;>
    rcases t₂ with ⟨h₂, _ | ⟨c₂, ts₂⟩⟩ | ⟨_ | ⟨c₂, ls₂⟩, r₂⟩ <;>
    dsimp only [splitNonLeaf] at h <;> cases h <;> rfl

private theorem splitNonLeaf_spec (t : NonLeafMarkedTree) :
    let res := splitNonLeaf t
    t.toSteps = [.up] ++ res.1.toSteps ++ [res.2.1] ++ optNonLeafSteps res.2.2 ∧
    (res.2.1 = .downBlack ∨ res.2.1 = .downRed) ∧
    res.1.size < t.size ∧ (∀ t', res.2.2 = some t' → t'.size < t.size) := by
  cases t with
  | unmarked h ts => cases ts with
    | nil =>
      refine ⟨by simp [splitNonLeaf, NonLeafMarkedTree.toSteps, MarkedOrderedTree.toStepsList,
        optNonLeafSteps], Or.inl rfl, ?_, fun _ h' ↦ by cases h'⟩
      change h.size < (NonLeafMarkedTree.unmarked h []).size
      rw [NonLeafMarkedTree.size_unmarked]; omega
    | cons c cs =>
      refine ⟨by simp [splitNonLeaf, NonLeafMarkedTree.toSteps, MarkedOrderedTree.toStepsList,
        optNonLeafSteps, List.append_assoc], Or.inl rfl, ?_, fun t' h' ↦ ?_⟩
      · change h.size < (NonLeafMarkedTree.unmarked h (c :: cs)).size
        rw [NonLeafMarkedTree.size_unmarked]; omega
      · dsimp [splitNonLeaf] at h'; cases h'; have := h.size_pos
        rw [NonLeafMarkedTree.size_unmarked, NonLeafMarkedTree.size_unmarked,
          List.map_cons, List.sum_cons]; omega
  | marked l r => cases l with
    | nil =>
      refine ⟨by simp [splitNonLeaf, NonLeafMarkedTree.toSteps, MarkedOrderedTree.toStepsList,
        MarkedOrderedTree.toSteps, optNonLeafSteps], Or.inr rfl, ?_, fun _ h' ↦ by cases h'⟩
      change (MarkedOrderedTree.node r).size < (NonLeafMarkedTree.marked [] r).size
      rw [MarkedOrderedTree.size_node, NonLeafMarkedTree.size_marked]; omega
    | cons c cs =>
      refine ⟨by simp [splitNonLeaf, NonLeafMarkedTree.toSteps, MarkedOrderedTree.toStepsList,
        optNonLeafSteps, List.append_assoc], Or.inl rfl, ?_, fun t' h' ↦ ?_⟩
      · change c.size < (NonLeafMarkedTree.marked (c :: cs) r).size
        rw [NonLeafMarkedTree.size_marked, List.map_cons, List.sum_cons]; omega
      · dsimp [splitNonLeaf] at h'; cases h'; have := c.size_pos
        rw [NonLeafMarkedTree.size_marked, NonLeafMarkedTree.size_marked,
          List.map_cons, List.sum_cons]; omega

private theorem toSteps_injective_aux :
    ∀ N : ℕ,
      (∀ {T₁ T₂ : MarkedOrderedTree}, T₁.size ≤ N → T₁.toSteps = T₂.toSteps → T₁ = T₂) ∧
      (∀ {t₁ t₂ : NonLeafMarkedTree}, t₁.size ≤ N → t₁.toSteps = t₂.toSteps → t₁ = t₂)
  | 0 => ⟨fun {T₁} _ h ↦ absurd h (by have := T₁.size_pos; omega),
      fun {t₁} _ h ↦ absurd h (by have := t₁.two_le_size; omega)⟩
  | N + 1 => by
    obtain ⟨ihT, iht⟩ := toSteps_injective_aux N
    have hnonLeaf :
        ∀ {t₁ t₂ : NonLeafMarkedTree}, t₁.size ≤ N + 1 → t₁.toSteps = t₂.toSteps → t₁ = t₂ := by
      intro t₁ t₂ hN heq
      obtain ⟨h1_eq, h1_d, h1_fst, h1_rst⟩ := splitNonLeaf_spec t₁
      obtain ⟨h2_eq, h2_d, _, _⟩ := splitNonLeaf_spec t₂
      obtain ⟨hfst_steps, hd_eq, hrst_steps⟩ := first_return_unique h1_d h2_d
        (toSteps_valid.1 (splitNonLeaf t₁).1).1 (toSteps_valid.1 (splitNonLeaf t₂).1).1
        (toSteps_valid.1 (splitNonLeaf t₁).1).2.1 (toSteps_valid.1 (splitNonLeaf t₂).1).2.1
        (by rw [← h1_eq, ← h2_eq, heq])
      have hrst_eq : (splitNonLeaf t₁).2.2 = (splitNonLeaf t₂).2.2 := by
        rcases h1_opt : (splitNonLeaf t₁).2.2 with _ | t₁' <;>
          rcases h2_opt : (splitNonLeaf t₂).2.2 with _ | t₂'
        · rfl
        · rw [h1_opt, h2_opt, optNonLeafSteps, optNonLeafSteps] at hrst_steps
          have hh := (toSteps_nonLeaf_endpoints t₂').1; rw [← hrst_steps] at hh; simp at hh
        · rw [h1_opt, h2_opt, optNonLeafSteps, optNonLeafSteps] at hrst_steps
          have hh := (toSteps_nonLeaf_endpoints t₁').1; rw [hrst_steps] at hh; simp at hh
        · rw [h1_opt, h2_opt, optNonLeafSteps, optNonLeafSteps] at hrst_steps
          exact congrArg some (iht (by have := h1_rst t₁' h1_opt; omega) hrst_steps)
      exact splitNonLeaf_injective (Prod.ext (ihT (by omega) hfst_steps) (Prod.ext hd_eq hrst_eq))
    refine ⟨?_, hnonLeaf⟩
    intro T₁ T₂ hN heq; cases T₁ with
    | leaf => cases T₂ with
      | leaf => rfl
      | node t₂ =>
        have hh := (toSteps_nonLeaf_endpoints t₂).1
        rw [← MarkedOrderedTree.toSteps, ← heq, MarkedOrderedTree.toSteps] at hh; simp at hh
    | node t₁ => cases T₂ with
      | leaf =>
        have hh := (toSteps_nonLeaf_endpoints t₁).1
        rw [← MarkedOrderedTree.toSteps, heq, MarkedOrderedTree.toSteps] at hh; simp at hh
      | node t₂ =>
        rw [MarkedOrderedTree.size_node] at hN
        exact congrArg MarkedOrderedTree.node (hnonLeaf hN heq)

/-- The encoding `MarkedOrderedTree.toDecoratedDyckPath` is injective. -/
theorem MarkedOrderedTree.toDecoratedDyckPath_injective :
    Function.Injective MarkedOrderedTree.toDecoratedDyckPath :=
  fun T₁ _ h ↦ (toSteps_injective_aux T₁.size).1 le_rfl (congrArg DecoratedDyckPath.toList h)

/-- The encoding `MarkedOrderedTree.toSkewPath` is injective. -/
theorem MarkedOrderedTree.toSkewPath_injective :
    Function.Injective MarkedOrderedTree.toSkewPath :=
  decoratedDyckPathEquivSkewDyckPath.injective.comp MarkedOrderedTree.toDecoratedDyckPath_injective

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatibility alias for `Combinatorics.MarkedOrderedTree.toSkewPath_injective`. -/
theorem MarkedOrderedTree.toSkewDyckPath_injective :
    Function.Injective MarkedOrderedTree.toSkewDyckPath :=
  MarkedOrderedTree.toSkewPath_injective

/-! ### First-return excursion decomposition and inverse bijection -/

-- Each scanned step is consed in constant time. Restore forward order only at a matching close.
private def splitInsideRev :
    ℕ → List DecoratedDyckStep → List DecoratedDyckStep →
      Option (List DecoratedDyckStep × DecoratedDyckStep × List DecoratedDyckStep)
  | _, _, [] => none
  | d, acc, .up :: rest => splitInsideRev (d + 1) (.up :: acc) rest
  | 0, acc, s :: rest => some (acc.reverse, s, rest)
  | d + 1, acc, s :: rest => splitInsideRev d (s :: acc) rest

private def splitInside (d : ℕ) (acc rest : List DecoratedDyckStep) :
    Option (List DecoratedDyckStep × DecoratedDyckStep × List DecoratedDyckStep) :=
  splitInsideRev d acc.reverse rest

private theorem prefix_nonneg_snoc {acc : List DecoratedDyckStep} {s : DecoratedDyckStep}
    (h_pre : ∀ p, p <+: acc → decDownCount p ≤ decUpCount p)
    (h_snoc : decDownCount (acc ++ [s]) ≤ decUpCount (acc ++ [s])) :
    ∀ p, p <+: acc ++ [s] → decDownCount p ≤ decUpCount p := by
  intro p hp; rcases le_or_gt p.length acc.length with hlen | hlen
  · exact h_pre p (prefix_of_prefix_append_le hp hlen)
  · rcases hp with ⟨t, ht⟩
    have hpeq : p = acc ++ [s] := by
      have hlen' : p.length = acc.length + 1 := by
        have := congr_arg List.length ht; simp at this; omega
      have h1 := congr_arg (List.take p.length) ht
      rw [List.take_append_of_le_length le_rfl, List.take_length, hlen',
        List.take_of_length_le (by simp)] at h1; exact h1
    exact hpeq ▸ h_snoc

private theorem splitInside_down_zero (l acc rest : List DecoratedDyckStep)
    (s : DecoratedDyckStep) (hs : s = .downBlack ∨ s = .downRed)
    (hl_bal : decUpCount l = decDownCount l)
    (hl_pre : ∀ p, p <+: l → decDownCount p ≤ decUpCount p)
    (h_eq : l = [.up] ++ acc ++ s :: rest) (h_bal : decUpCount acc = decDownCount acc) :
    decUpCount rest = decDownCount rest ∧ (∀ p, p <+: rest → decDownCount p ≤ decUpCount p) := by
  have hup1 := decUpCount_up; have hdn1 := decDownCount_up
  have hups := decUpCount_down hs; have hdns := decDownCount_down hs
  constructor
  · have hb := hl_bal
    rw [h_eq, decUpCount_append, decUpCount_append, decDownCount_append, decDownCount_append] at hb
    have h1 := decUpCount_append [.up] acc; have h2 := decDownCount_append [.up] acc
    have h3 : decUpCount (s :: rest) = decUpCount [s] + decUpCount rest :=
      decUpCount_append [s] rest
    have h4 : decDownCount (s :: rest) = decDownCount [s] + decDownCount rest :=
      decDownCount_append [s] rest
    omega
  · rintro p ⟨t, rfl⟩
    have hpref : [.up] ++ acc ++ [s] ++ p <+: l := ⟨t, by
      calc ([.up] ++ acc ++ [s] ++ p) ++ t
          = [.up] ++ acc ++ ([s] ++ (p ++ t)) := by simp [List.append_assoc]
        _ = [.up] ++ acc ++ (s :: (p ++ t)) := by simp
        _ = l := h_eq.symm⟩
    have hle := hl_pre _ hpref
    rw [decUpCount_append, decUpCount_append, decUpCount_append,
      decDownCount_append, decDownCount_append, decDownCount_append] at hle; omega

private theorem splitInside_spec (l : List DecoratedDyckStep)
    (hl_bal : decUpCount l = decDownCount l)
    (hl_pre : ∀ p, p <+: l → decDownCount p ≤ decUpCount p) :
    ∀ (rest acc : List DecoratedDyckStep) (d : ℕ),
      l = [.up] ++ acc ++ rest → decUpCount acc = decDownCount acc + d →
      (∀ p, p <+: acc → decDownCount p ≤ decUpCount p) →
      ∃ u s v, splitInside d acc rest = some (u, s, v) ∧ l = [.up] ++ u ++ [s] ++ v ∧
        (s = .downBlack ∨ s = .downRed) ∧ decUpCount u = decDownCount u ∧
        (∀ p, p <+: u → decDownCount p ≤ decUpCount p) ∧ decUpCount v = decDownCount v ∧
        (∀ p, p <+: v → decDownCount p ≤ decUpCount p)
  | [], acc, d, h_eq, h_bal, _ => by
    exfalso; rw [h_eq, List.append_nil, decUpCount_append, decDownCount_append] at hl_bal
    have hup1 := decUpCount_up; have hdn1 := decDownCount_up; omega
  | s :: rest, acc, d, h_eq, h_bal, h_pre => by
    have hdown : ∀ (hs : s = .downBlack ∨ s = .downRed),
        ∃ u s' v, splitInside d acc (s :: rest) = some (u, s', v) ∧
          l = [.up] ++ u ++ [s'] ++ v ∧ (s' = .downBlack ∨ s' = .downRed) ∧
          decUpCount u = decDownCount u ∧ (∀ p, p <+: u → decDownCount p ≤ decUpCount p) ∧
          decUpCount v = decDownCount v ∧ (∀ p, p <+: v → decDownCount p ≤ decUpCount p) := by
      intro hs; have hups := decUpCount_down hs; have hdns := decDownCount_down hs
      rcases d with _ | d'
      · have hsp : splitInside 0 acc (s :: rest) = some (acc, s, rest) := by
          rcases hs with rfl | rfl <;> simp [splitInside, splitInsideRev]
        obtain ⟨hv_bal, hv_pre⟩ :=
          splitInside_down_zero l acc rest s hs hl_bal hl_pre h_eq (by omega)
        exact ⟨acc, s, rest, hsp, by simpa [List.append_assoc] using h_eq,
          hs, by omega, h_pre, hv_bal, hv_pre⟩
      · have hsp : splitInside (d' + 1) acc (s :: rest) = splitInside d' (acc ++ [s]) rest := by
          rcases hs with rfl | rfl <;> simp [splitInside, splitInsideRev]
        rw [hsp]; exact splitInside_spec l hl_bal hl_pre rest (acc ++ [s]) d'
          (by simpa [List.append_assoc] using h_eq)
          (by rw [decUpCount_append, decDownCount_append]; omega)
          (prefix_nonneg_snoc h_pre (by rw [decUpCount_append, decDownCount_append]; omega))
    cases s with
    | up =>
      have hsp : splitInside d acc (.up :: rest) = splitInside (d + 1) (acc ++ [.up]) rest := by
        simp [splitInside, splitInsideRev]
      rw [hsp]; have hup1 := decUpCount_up; have hdn1 := decDownCount_up
      exact splitInside_spec l hl_bal hl_pre rest (acc ++ [.up]) (d + 1)
        (by simpa [List.append_assoc] using h_eq)
        (by rw [decUpCount_append, decDownCount_append]; omega)
        (prefix_nonneg_snoc h_pre (by rw [decUpCount_append, decDownCount_append]; omega))
    | downBlack => exact hdown (Or.inl rfl)
    | downRed => exact hdown (Or.inr rfl)

private theorem head_eq_up_of_ne_nil (p : DecoratedDyckPath) (hp : p.toList ≠ []) :
    ∃ body, p.toList = .up :: body := by
  rcases h : p.toList with _ | ⟨s, body⟩
  · exact absurd h hp
  · have hpre := p.prefix_nonneg [s] (h ▸ List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩)
    cases s <;> simp_all

private theorem no_infix_of_infix_sub {α : Type*} {a b : α} {u l : List α}
    (hu : u <:+: l) (hl : ¬ ([a, b] <:+: l)) : ¬ ([a, b] <:+: u) :=
  fun h ↦ hl (h.trans hu)

private def decomposePath (p : DecoratedDyckPath) (hp : p.toList ≠ []) :
    { x : DecoratedDyckPath × DecoratedDyckStep × DecoratedDyckPath //
      p.toList = [.up] ++ x.1.toList ++ [x.2.1] ++ x.2.2.toList ∧
      (x.2.1 = .downBlack ∨ x.2.1 = .downRed) ∧
      x.1.toList.length < p.toList.length ∧ x.2.2.toList.length < p.toList.length ∧
      (x.2.1 = .downRed → x.1.toList ≠ [] ∧ x.2.2.toList = []) } :=
  let body := p.toList.tail
  have hspec : ∃ u s v, splitInside 0 [] body = some (u, s, v) ∧
      p.toList = [.up] ++ u ++ [s] ++ v ∧ (s = .downBlack ∨ s = .downRed) ∧
      decUpCount u = decDownCount u ∧ (∀ q, q <+: u → decDownCount q ≤ decUpCount q) ∧
      decUpCount v = decDownCount v ∧ (∀ q, q <+: v → decDownCount q ≤ decUpCount q) := by
    obtain ⟨b, hb⟩ := head_eq_up_of_ne_nil p hp; have hbody : body = b := by simp [body, hb]
    rw [hbody]; exact splitInside_spec p.toList p.count_up_eq p.prefix_nonneg b [] 0
      (by simp [hb]) rfl (fun q hq ↦ by rw [List.prefix_nil] at hq; subst hq; rfl)
  have hisSome : (splitInside 0 [] body).isSome = true := by
    obtain ⟨u, s, v, h, _⟩ := hspec; simp [h]
  let raw := (splitInside 0 [] body).get hisSome
  have hraw : splitInside 0 [] body = some raw := (Option.some_get hisSome).symm
  have hprops : p.toList = [.up] ++ raw.1 ++ [raw.2.1] ++ raw.2.2 ∧
      (raw.2.1 = .downBlack ∨ raw.2.1 = .downRed) ∧ decUpCount raw.1 = decDownCount raw.1 ∧
      (∀ q, q <+: raw.1 → decDownCount q ≤ decUpCount q) ∧
      decUpCount raw.2.2 = decDownCount raw.2.2 ∧
      (∀ q, q <+: raw.2.2 → decDownCount q ≤ decUpCount q) := by
    obtain ⟨u, s, v, h, rest⟩ := hspec; rw [h] at hraw; have hinj := Option.some.inj hraw
    rw [← congrArg Prod.fst hinj, ← congrArg (fun x ↦ x.2.1) hinj,
      ← congrArg (fun x ↦ x.2.2) hinj]; exact rest
  let sub1 : raw.1 <:+: p.toList :=
    ⟨[.up], [raw.2.1] ++ raw.2.2, by simpa [List.append_assoc] using hprops.1.symm⟩
  let sub2 : raw.2.2 <:+: p.toList :=
    ⟨[.up] ++ raw.1 ++ [raw.2.1], [], by simpa [List.append_assoc] using hprops.1.symm⟩
  let pu : DecoratedDyckPath :=
    { toList := raw.1, count_up_eq := hprops.2.2.1, prefix_nonneg := hprops.2.2.2.1
      no_up_downRed := no_infix_of_infix_sub sub1 p.no_up_downRed
      no_downRed_up := no_infix_of_infix_sub sub1 p.no_downRed_up }
  let pv : DecoratedDyckPath :=
    { toList := raw.2.2, count_up_eq := hprops.2.2.2.2.1, prefix_nonneg := hprops.2.2.2.2.2
      no_up_downRed := no_infix_of_infix_sub sub2 p.no_up_downRed
      no_downRed_up := no_infix_of_infix_sub sub2 p.no_downRed_up }
  ⟨(pu, raw.2.1, pv), by
    refine ⟨hprops.1, hprops.2.1, ?_, ?_, ?_⟩
    · have := congr_arg List.length hprops.1; simp [pu] at this ⊢; omega
    · have := congr_arg List.length hprops.1; simp [pv] at this ⊢; omega
    · intro hred; have hred' : raw.2.1 = .downRed := hred; constructor
      · intro hu0; have hu0' : raw.1 = [] := hu0
        exact p.no_up_downRed ⟨[], raw.2.2, by simpa [hu0', hred'] using hprops.1.symm⟩
      · by_contra hv0; obtain ⟨v', hv'⟩ := head_eq_up_of_ne_nil pv hv0
        have hv'' : raw.2.2 = .up :: v' := hv'
        exact p.no_downRed_up ⟨[.up] ++ raw.1, v',
          by simpa [hv'', hred', List.append_assoc] using hprops.1.symm⟩⟩

private def prependChild (c : MarkedOrderedTree) : NonLeafMarkedTree → NonLeafMarkedTree
  | .unmarked head tail => .unmarked c (head :: tail)
  | .marked left right => .marked (c :: left) right

private theorem toSteps_prependChild (c : MarkedOrderedTree) (t : NonLeafMarkedTree) :
    (prependChild c t).toSteps = [.up] ++ c.toSteps ++ [.downBlack] ++ t.toSteps := by
  cases t <;>
    simp [prependChild, NonLeafMarkedTree.toSteps, MarkedOrderedTree.toStepsList, List.append_assoc]

private def ofDecoratedDyckPathAux :
    (n : ℕ) → (p : DecoratedDyckPath) → p.toList.length ≤ n → MarkedOrderedTree
  | 0, _, _ => .leaf
  | n + 1, p, hp =>
    if h0 : p.toList = [] then .leaf
    else
      let d := decomposePath p h0
      have hpu : d.val.1.toList.length ≤ n := by
        have hlt := d.property.2.2.1; change d.val.1.toList.length < p.toList.length at hlt; omega
      have hpv : d.val.2.2.toList.length ≤ n := by
        have hlt :=
          d.property.2.2.2.1; change d.val.2.2.toList.length < p.toList.length at hlt; omega
      match d.val.2.1 with
      | .up => .leaf
      | .downBlack =>
        if d.val.2.2.toList = [] then .node (.unmarked (ofDecoratedDyckPathAux n d.val.1 hpu) [])
        else match ofDecoratedDyckPathAux n d.val.2.2 hpv with
          | .leaf => .node (.unmarked (ofDecoratedDyckPathAux n d.val.1 hpu) [])
          | .node tv => .node (prependChild (ofDecoratedDyckPathAux n d.val.1 hpu) tv)
      | .downRed => match ofDecoratedDyckPathAux n d.val.1 hpu with
        | .leaf => .leaf
        | .node tr => .node (.marked [] tr)

private theorem toSteps_ofDecoratedDyckPathAux :
    ∀ (n : ℕ) (p : DecoratedDyckPath) (hp : p.toList.length ≤ n),
      (ofDecoratedDyckPathAux n p hp).toSteps = p.toList
  | 0, p, hp => by
    have h0 : p.toList = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [ofDecoratedDyckPathAux, MarkedOrderedTree.toSteps, h0]
  | n + 1, p, hp => by
    rw [ofDecoratedDyckPathAux]; split_ifs with h0
    · simp [MarkedOrderedTree.toSteps, h0]
    · dsimp only; have hp_eq := (decomposePath p h0).property.1
      have hpu : (decomposePath p h0).val.1.toList.length ≤ n := by
        have := (decomposePath p h0).property.2.2.1; omega
      have hpv : (decomposePath p h0).val.2.2.toList.length ≤ n := by
        have := (decomposePath p h0).property.2.2.2.1; omega
      have ihu := toSteps_ofDecoratedDyckPathAux n _ hpu
      have ihv := toSteps_ofDecoratedDyckPathAux n _ hpv
      rcases (decomposePath p h0).property.2.1 with hdb | hdr
      · rw [hdb]; dsimp only; split_ifs with hv0
        · simp only [MarkedOrderedTree.toSteps, NonLeafMarkedTree.toSteps,
            MarkedOrderedTree.toStepsList, ihu, List.append_nil]; simpa [hdb, hv0] using hp_eq.symm
        · cases htv : ofDecoratedDyckPathAux n _ hpv with
          | leaf => rw [htv, MarkedOrderedTree.toSteps] at ihv; exact absurd ihv.symm hv0
          | node tv =>
            rw [htv, MarkedOrderedTree.toSteps] at ihv
            rw [MarkedOrderedTree.toSteps, toSteps_prependChild, ihu, ihv]
            simpa [hdb] using hp_eq.symm
      · rw [hdr]; dsimp only; obtain ⟨hu0, hv0⟩ := (decomposePath p h0).property.2.2.2.2 hdr
        cases htr : ofDecoratedDyckPathAux n _ hpu with
        | leaf => rw [htr, MarkedOrderedTree.toSteps] at ihu; exact absurd ihu.symm hu0
        | node tr =>
          rw [htr, MarkedOrderedTree.toSteps] at ihu
          simp only [MarkedOrderedTree.toSteps, NonLeafMarkedTree.toSteps,
            MarkedOrderedTree.toStepsList, List.nil_append, ihu]; simpa [hdr, hv0] using hp_eq.symm

/-- Decodes a decorated Dyck path back into a marked ordered tree. -/
def DecoratedDyckPath.toMarkedOrderedTree (p : DecoratedDyckPath) :
    MarkedOrderedTree :=
  ofDecoratedDyckPathAux p.toList.length p le_rfl

/-- Explicit bijection between marked ordered trees and decorated Dyck paths. -/
def markedOrderedTreeEquivDecoratedDyckPath :
    MarkedOrderedTree ≃ DecoratedDyckPath where
  toFun := MarkedOrderedTree.toDecoratedDyckPath
  invFun := DecoratedDyckPath.toMarkedOrderedTree
  left_inv T := by
    apply MarkedOrderedTree.toDecoratedDyckPath_injective
    ext1; exact toSteps_ofDecoratedDyckPathAux _ _ le_rfl
  right_inv p := by ext1; exact toSteps_ofDecoratedDyckPathAux p.toList.length p le_rfl

/-- Explicit bijection between marked ordered trees and skew Dyck paths. -/
def markedOrderedTreeEquivSkewDyckPath : MarkedOrderedTree ≃ SkewDyckPath :=
  markedOrderedTreeEquivDecoratedDyckPath.trans decoratedDyckPathEquivSkewDyckPath

/-- Forward application of `markedOrderedTreeEquivDecoratedDyckPath`. -/
@[simp, grind =] theorem markedOrderedTreeEquivDecoratedDyckPath_apply (T : MarkedOrderedTree) :
    markedOrderedTreeEquivDecoratedDyckPath T = T.toDecoratedDyckPath := by rfl

/-- Inverse application of `markedOrderedTreeEquivDecoratedDyckPath`. -/
@[simp, grind =] theorem markedOrderedTreeEquivDecoratedDyckPath_symm_apply
    (p : DecoratedDyckPath) :
    markedOrderedTreeEquivDecoratedDyckPath.symm p = p.toMarkedOrderedTree := by rfl

/-- Forward application of `markedOrderedTreeEquivSkewDyckPath`. -/
@[simp, grind =] theorem markedOrderedTreeEquivSkewDyckPath_apply (T : MarkedOrderedTree) :
    markedOrderedTreeEquivSkewDyckPath T = T.toSkewPath := by rfl

/-- Inverse application of `markedOrderedTreeEquivSkewDyckPath`. -/
@[simp, grind =] theorem markedOrderedTreeEquivSkewDyckPath_symm_apply (p : SkewDyckPath) :
    markedOrderedTreeEquivSkewDyckPath.symm p = p.toDecoratedDyckPath.toMarkedOrderedTree := by rfl

/-! ### Preservation of size, height, level counts, and deepest nodes -/

private theorem semilength_eq_size_both :
    (∀ T : MarkedOrderedTree, decUpCount T.toSteps + 1 = T.size) ∧
    (∀ t : NonLeafMarkedTree, decUpCount t.toSteps + 1 = t.size) := by
  have hlist : ∀ l : List MarkedOrderedTree, (∀ c ∈ l, decUpCount c.toSteps + 1 = c.size) →
      decUpCount (MarkedOrderedTree.toStepsList l) = (l.map MarkedOrderedTree.size).sum := by
    intro l hl; induction l with
    | nil => rfl
    | cons c cs ih =>
      rw [MarkedOrderedTree.toStepsList, decUpCount_append, decUpCount_append, decUpCount_append,
        List.map_cons, List.sum_cons]
      have h1 := hl c List.mem_cons_self
      have h2 := ih (fun x hx ↦ hl x (List.mem_cons_of_mem c hx))
      have h3 := decUpCount_up; have h4 := decUpCount_down (Or.inl rfl); omega
  apply MarkedOrderedTree.rec_mutual (fun T ↦ decUpCount T.toSteps + 1 = T.size)
    (fun t ↦ decUpCount t.toSteps + 1 = t.size)
  · rfl
  · intro t ht; simpa [MarkedOrderedTree.toSteps] using ht
  · intro head tail _ htail
    rw [NonLeafMarkedTree.toSteps, NonLeafMarkedTree.size_unmarked, decUpCount_append,
      decUpCount_append, decUpCount_append, hlist tail htail]
    have h1 := decUpCount_up; have h2 := decUpCount_down (Or.inl rfl); omega
  · intro left right hleft _
    rw [NonLeafMarkedTree.toSteps, NonLeafMarkedTree.size_marked, decUpCount_append,
      decUpCount_append, decUpCount_append, hlist left hleft]
    have h1 := decUpCount_up; have h2 := decUpCount_down (Or.inr rfl); omega

/-- The vertex count of `T` equals `T.toDecoratedDyckPath.semilength + 1`. -/
theorem MarkedOrderedTree.size_eq_semilength_add_one (T : MarkedOrderedTree) :
    T.size = T.toDecoratedDyckPath.semilength + 1 := (semilength_eq_size_both.1 T).symm

/-- The vertex count of `T` equals `T.toSkewPath.semilength + 1`. -/
theorem MarkedOrderedTree.size_eq_skewPath_semilength_add_one (T : MarkedOrderedTree) :
    T.size = T.toSkewPath.semilength + 1 := by
  rw [MarkedOrderedTree.toSkewPath_def, semilength_toSkewDyckPath]
  exact T.size_eq_semilength_add_one

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Combinatorics.MarkedOrderedTree.size_eq_skewPath_semilength_add_one`.
-/
theorem MarkedOrderedTree.size_eq_skew_semilength_add_one (T : MarkedOrderedTree) :
    T.size = T.toSkewDyckPath.semilength + 1 :=
  T.size_eq_skewPath_semilength_add_one

private theorem listMax_le_iff {xs : List ℕ} {m : ℕ} : xs.foldr max 0 ≤ m ↔ ∀ x ∈ xs, x ≤ m := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp, max_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ih.mpr h2⟩⟩

private theorem add_listMax_map {α : Type*} (xs : List α) (hxs : xs ≠ []) (f : α → ℕ) :
    1 + (xs.map f).foldr max 0 = (xs.map (fun x ↦ 1 + f x)).foldr max 0 := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a as ih => cases as with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, List.foldr_cons] at ih ⊢; rw [← Nat.add_max_add_left, ih (by simp)]

private theorem decHeightAt_of_length_le {l : List DecoratedDyckStep}
    (hb : decUpCount l = decDownCount l) {k : ℕ} (hk : l.length ≤ k) :
    decHeightAt l k = 0 := by simp only [decHeightAt, List.take_of_length_le hk]; omega

private theorem le_decMaxHeight {l : List DecoratedDyckStep}
    (hb : decUpCount l = decDownCount l) (k : ℕ) : decHeightAt l k ≤ decMaxHeight l := by
  rcases le_or_gt k l.length with hk | hk
  · exact listMax_le_iff.mp le_rfl _ (List.mem_map_of_mem (List.mem_range.mpr (by omega)))
  · rw [decHeightAt_of_length_le hb (by omega)]; exact Nat.zero_le _

private theorem decMaxHeight_le_iff {l : List DecoratedDyckStep}
    (hb : decUpCount l = decDownCount l) {m : ℕ} :
    decMaxHeight l ≤ m ↔ ∀ k, decHeightAt l k ≤ m := by
  refine ⟨fun h k ↦ le_trans (le_decMaxHeight hb k) h, fun h ↦ ?_⟩
  rw [decMaxHeight, listMax_le_iff]; intro y hy; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hy; exact h k

private theorem decHeightAt_append_left {l₁ l₂ : List DecoratedDyckStep} {k : ℕ}
    (hk : k ≤ l₁.length) : decHeightAt (l₁ ++ l₂) k = decHeightAt l₁ k := by
  simp [decHeightAt, List.take_append_of_le_length hk]

private theorem decHeightAt_append_right {l₁ l₂ : List DecoratedDyckStep}
    (hb₁ : decUpCount l₁ = decDownCount l₁) (j : ℕ) :
    decHeightAt (l₁ ++ l₂) (l₁.length + j) = decHeightAt l₂ j := by
  rw [decHeightAt, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, decUpCount_append, decDownCount_append, decHeightAt]; omega

private theorem decMaxHeight_append {l₁ l₂ : List DecoratedDyckStep}
    (hb₁ : decUpCount l₁ = decDownCount l₁) (hb₂ : decUpCount l₂ = decDownCount l₂) :
    decMaxHeight (l₁ ++ l₂) = max (decMaxHeight l₁) (decMaxHeight l₂) := by
  have hb12 : decUpCount (l₁ ++ l₂) = decDownCount (l₁ ++ l₂) := by
    rw [decUpCount_append, decDownCount_append, hb₁, hb₂]
  apply le_antisymm
  · rw [decMaxHeight_le_iff hb12]; intro k
    rcases le_or_gt k l₁.length with hk | hk
    · rw [decHeightAt_append_left hk]; exact le_trans (le_decMaxHeight hb₁ k) (le_max_left _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, k = l₁.length + j := ⟨k - l₁.length, by omega⟩
      rw [decHeightAt_append_right hb₁ j]
      exact le_trans (le_decMaxHeight hb₂ j) (le_max_right _ _)
  · apply max_le
    · rw [decMaxHeight_le_iff hb₁]; intro k
      rcases le_or_gt k l₁.length with hk | hk
      · rw [← decHeightAt_append_left hk]; exact le_decMaxHeight hb12 k
      · rw [decHeightAt_of_length_le hb₁ (by omega)]; exact Nat.zero_le _
    · rw [decMaxHeight_le_iff hb₂]
      intro j; rw [← decHeightAt_append_right hb₁ j]; exact le_decMaxHeight hb12 (l₁.length + j)

private theorem decHeightAt_nest_succ {u : List DecoratedDyckStep} {d : DecoratedDyckStep}
    (hp : ∀ p, p <+: u → decDownCount p ≤ decUpCount p) {j : ℕ} (hj : j ≤ u.length) :
    decHeightAt ([.up] ++ u ++ [d]) (1 + j) = 1 + decHeightAt u j := by
  have hle : 1 + j ≤ ([DecoratedDyckStep.up] ++ u).length := by simp; omega
  have htake : (([DecoratedDyckStep.up] ++ u) ++ [d]).take (1 + j) =
      [DecoratedDyckStep.up] ++ u.take j := by
    rw [List.take_append_of_le_length hle, List.take_append]; simp [Nat.add_comm 1 j]
  rw [decHeightAt, htake, decUpCount_append, decDownCount_append, decHeightAt]
  have hpre := hp (u.take j) (List.take_prefix j u)
  have hup1 := decUpCount_up; have hdn1 := decDownCount_up; omega

private theorem decMaxHeight_nest {u : List DecoratedDyckStep} {d : DecoratedDyckStep}
    (hd : d = .downBlack ∨ d = .downRed) (hb : decUpCount u = decDownCount u)
    (hp : ∀ p, p <+: u → decDownCount p ≤ decUpCount p) :
    decMaxHeight ([.up] ++ u ++ [d]) = 1 + decMaxHeight u := by
  have hbal := decUp_eq_decDown_nest hd hb; apply le_antisymm
  · rw [decMaxHeight_le_iff hbal]; intro k; rcases k with _ | j
    · simp only [decHeightAt, List.take_zero, decUpCount, decDownCount, List.count_nil]; omega
    · rcases le_or_gt j u.length with hj | hj
      · rw [Nat.add_comm j 1, decHeightAt_nest_succ hp hj]
        exact Nat.add_le_add_left (le_decMaxHeight hb j) 1
      · have hle : ([DecoratedDyckStep.up] ++ u ++ [d]).length ≤ j + 1 := by simp; omega
        rw [decHeightAt_of_length_le hbal hle]; exact Nat.zero_le _
  · rw [decMaxHeight, add_listMax_map (List.range (u.length + 1)) (by simp), listMax_le_iff]
    intro y hy; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    have hj' : j ≤ u.length := by rw [List.mem_range] at hj; omega
    rw [← decHeightAt_nest_succ hp hj']; exact le_decMaxHeight hbal (1 + j)

private theorem height_eq_maxHeight_both :
    (∀ T : MarkedOrderedTree, T.height = decMaxHeight T.toSteps + 1) ∧
    (∀ t : NonLeafMarkedTree, t.height = decMaxHeight t.toSteps + 1) := by
  have hlist : ∀ l : List MarkedOrderedTree, (∀ c ∈ l, c.height = decMaxHeight c.toSteps + 1) →
      decMaxHeight (MarkedOrderedTree.toStepsList l) =
        (l.map MarkedOrderedTree.height).foldr max 0 := by
    intro l hl; induction l with
    | nil => rfl
    | cons c cs ih =>
      rw [MarkedOrderedTree.toStepsList, List.map_cons, List.foldr_cons]
      have hc := toSteps_valid.1 c; have hcs := toStepsList_valid cs (fun x _ ↦ toSteps_valid.1 x)
      rw [decMaxHeight_append (decUp_eq_decDown_nest (Or.inl rfl) hc.1) hcs.1,
        decMaxHeight_nest (Or.inl rfl) hc.1 hc.2.1,
        ih (fun x hx ↦ hl x (List.mem_cons_of_mem c hx)),
        Nat.add_comm 1, ← hl c List.mem_cons_self]
  apply MarkedOrderedTree.rec_mutual (fun T ↦ T.height = decMaxHeight T.toSteps + 1)
    (fun t ↦ t.height = decMaxHeight t.toSteps + 1)
  · rfl
  · intro t ht; simpa [MarkedOrderedTree.toSteps] using ht
  · intro head tail hh htail
    have hh_val := toSteps_valid.1 head
    have htail_val := toStepsList_valid tail (fun x _ ↦ toSteps_valid.1 x)
    rw [NonLeafMarkedTree.toSteps, NonLeafMarkedTree.height_unmarked,
      decMaxHeight_append (decUp_eq_decDown_nest (Or.inl rfl) hh_val.1) htail_val.1,
      decMaxHeight_nest (Or.inl rfl) hh_val.1 hh_val.2.1, hlist tail htail,
      Nat.add_comm 1 (decMaxHeight head.toSteps), ← hh, Nat.add_comm 1]
  · intro left right hleft hr
    have hr_val := toSteps_valid.2 right
    have hleft_val := toStepsList_valid left (fun x _ ↦ toSteps_valid.1 x)
    rw [NonLeafMarkedTree.toSteps, NonLeafMarkedTree.height_marked,
      List.append_assoc, List.append_assoc,
      show [DecoratedDyckStep.up] ++ (right.toSteps ++ [DecoratedDyckStep.downRed]) =
        [DecoratedDyckStep.up] ++ right.toSteps ++ [DecoratedDyckStep.downRed] from by simp,
      decMaxHeight_append hleft_val.1 (decUp_eq_decDown_nest (Or.inr rfl) hr_val.1),
      decMaxHeight_nest (Or.inr rfl) hr_val.1 hr_val.2.1, hlist left hleft,
      Nat.add_comm 1 (decMaxHeight right.toSteps), ← hr, Nat.add_comm 1]

/-- The height of `T` equals `T.toDecoratedDyckPath.maxHeight + 1`. -/
theorem MarkedOrderedTree.height_eq_maxHeight_add_one (T : MarkedOrderedTree) :
    T.height = T.toDecoratedDyckPath.maxHeight + 1 := height_eq_maxHeight_both.1 T

/-- The height of `T` equals `T.toSkewPath.maxHeight + 1`. -/
theorem MarkedOrderedTree.height_eq_skewPath_maxHeight_add_one (T : MarkedOrderedTree) :
    T.height = T.toSkewPath.maxHeight + 1 := by
  rw [MarkedOrderedTree.toSkewPath_def, maxHeight_toSkewDyckPath]
  exact T.height_eq_maxHeight_add_one

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `Combinatorics.MarkedOrderedTree.height_eq_skewPath_maxHeight_add_one`.
-/
theorem MarkedOrderedTree.height_eq_skew_maxHeight_add_one (T : MarkedOrderedTree) :
    T.height = T.toSkewDyckPath.maxHeight + 1 :=
  T.height_eq_skewPath_maxHeight_add_one

private theorem getElem?_last_ne_up {u : List DecoratedDyckStep}
    (hb : decUpCount u = decDownCount u)
    (hp : ∀ p, p <+: u → decDownCount p ≤ decUpCount p) (hu : u ≠ []) :
    u[u.length - 1]? ≠ some .up := by
  have hlast := List.dropLast_append_getLast hu; have := hp u.dropLast ⟨[u.getLast hu], hlast⟩
  intro heq
  have hgl : u.getLast hu = .up := by
    have h1 : u[u.length - 1]? = some (u.getLast hu) := by
      rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_getLast hu]
    rw [h1] at heq; exact Option.some.inj heq
  have hb' := hb; rw [← hlast, hgl, decUpCount_append, decDownCount_append] at hb'
  have hup1 := decUpCount_up; have hdn1 := decDownCount_up; omega

private theorem isDecPeakAt_ne_up {l : List DecoratedDyckStep} {i : ℕ}
    (hi : l[i]? ≠ some .up) : isDecPeakAt l i = false := by
  rw [isDecPeakAt_def]; cases h : l[i]? with
  | none => rfl
  | some s => cases s <;> [exact absurd h hi; rfl; rfl]

private theorem filter_range_map_add (a b : ℕ) (P : ℕ → Bool) :
    (((List.range b).map (a + ·)).filter P).length =
      ((List.range b).filter (fun j ↦ P (a + j))).length := by
  rw [List.filter_map, List.length_map]; rfl

private theorem decPeakCountAt_append {l₁ l₂ : List DecoratedDyckStep}
    (hb₁ : decUpCount l₁ = decDownCount l₁)
    (hp₁ : ∀ p, p <+: l₁ → decDownCount p ≤ decUpCount p) (h : ℕ) :
    decPeakCountAt (l₁ ++ l₂) h = decPeakCountAt l₁ h + decPeakCountAt l₂ h := by
  simp only [decPeakCountAt, List.length_append, List.range_add, List.filter_append,
    List.length_append, filter_range_map_add]
  congr 1
  · congr 1; refine List.filter_congr (fun i hi ↦ ?_)
    have hilt : i < l₁.length := List.mem_range.mp hi
    rcases lt_trichotomy (i + 1) l₁.length with hlt | _ | hgt
    · rw [isDecPeakAt_def, isDecPeakAt_def, List.getElem?_append_left hilt,
        List.getElem?_append_left hlt, decHeightAt_append_left (by omega)]
    · have hne : l₁ ≠ [] := fun h0 ↦ by simp [h0] at hilt
      have hnot1 : l₁[i]? ≠ some .up :=
        (by omega : l₁.length - 1 = i) ▸ getElem?_last_ne_up hb₁ hp₁ hne
      have hnot2 : (l₁ ++ l₂)[i]? ≠ some .up := (List.getElem?_append_left hilt).symm ▸ hnot1
      rw [isDecPeakAt_ne_up hnot1, isDecPeakAt_ne_up hnot2]; rfl
    · omega
  · congr 1; refine List.filter_congr (fun j _ ↦ ?_)
    have h1 : (l₁ ++ l₂)[l₁.length + j]? = l₂[j]? := by
      rw [List.getElem?_append_right (Nat.le_add_right l₁.length j), Nat.add_sub_cancel_left]
    have h2 : (l₁ ++ l₂)[l₁.length + j + 1]? = l₂[j + 1]? := by
      rw [List.getElem?_append_right (by omega : l₁.length ≤ l₁.length + j + 1),
        show l₁.length + j + 1 - l₁.length = j + 1 from by omega]
    have h3 : decHeightAt (l₁ ++ l₂) (l₁.length + j + 1) = decHeightAt l₂ (j + 1) := by
      rw [Nat.add_assoc]; exact decHeightAt_append_right hb₁ (j + 1)
    rw [isDecPeakAt_def, isDecPeakAt_def, h1, h2, h3]

private theorem filter_singleton_zero (a : ℕ) (P : ℕ → Bool) (h : P a = false) :
    ([a].filter P).length = 0 := by rw [List.filter_cons, List.filter_nil, h]; rfl

private theorem decPeakCountAt_nest_ne_nil {u : List DecoratedDyckStep} {d : DecoratedDyckStep}
    (hb : decUpCount u = decDownCount u)
    (hp : ∀ p, p <+: u → decDownCount p ≤ decUpCount p) (hu : u ≠ []) (h : ℕ) :
    decPeakCountAt ([.up] ++ u ++ [d]) h = if h ≤ 1 then 0 else decPeakCountAt u (h - 1) := by
  set E := [.up] ++ u ++ [d]
  have hlenE : E.length = 1 + (u.length + 1) := by simp [E]; omega
  have hget_mid : ∀ k, k < u.length → E[1 + k]? = u[k]? := fun k hk ↦ by
    have h1 : ([DecoratedDyckStep.up] ++ (u ++ [d]))[1 + k]? = (u ++ [d])[k]? := by
      simp [Nat.add_comm 1 k]
    simpa [E, List.append_assoc] using h1.trans (List.getElem?_append_left hk)
  have hu0 : u[0]? = some .up := by
    rcases h0 : u with _ | ⟨s, _⟩
    · exact absurd h0 hu
    · have := hp [s] (h0 ▸ List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩); cases s
      · rfl
      · have h1 := decUpCount_down (Or.inl rfl); have h2 := decDownCount_down (Or.inl rfl); omega
      · have h1 := decUpCount_down (Or.inr rfl); have h2 := decDownCount_down (Or.inr rfl); omega
  have hE1 : E[1]? = some .up := by
    simpa using (hget_mid 0 (List.length_pos_of_ne_nil hu)).trans hu0
  have hzero := filter_singleton_zero 0
    (fun i ↦ isDecPeakAt E i && decide (decHeightAt E (i + 1) = h))
    (by simp [isDecPeakAt_def, hE1])
  have hlast := filter_singleton_zero u.length
    (fun j ↦ isDecPeakAt E (1 + j) && decide (decHeightAt E (1 + j + 1) = h))
    (by simp [isDecPeakAt_def, List.getElem?_eq_none (by omega : E.length ≤ 1 + u.length + 1)])
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu
  have hrange_u : List.range u.length = List.range (u.length - 1) ++ [u.length - 1] := by
    conv_lhs => rw [← Nat.sub_add_cancel hu_pos]
    exact List.range_succ
  have hnot_u : u[u.length - 1]? ≠ some .up := getElem?_last_ne_up hb hp hu
  have hpk_E_last : isDecPeakAt E (1 + (u.length - 1)) = false :=
    isDecPeakAt_ne_up ((hget_mid (u.length - 1) (by omega)).symm ▸ hnot_u)
  have hpk_u_last : isDecPeakAt u (u.length - 1) = false := isDecPeakAt_ne_up hnot_u
  have hdrop_E := filter_singleton_zero (u.length - 1)
    (fun j ↦ isDecPeakAt E (1 + j) && decide (decHeightAt E (1 + j + 1) = h))
    (by simp [hpk_E_last])
  simp only [decPeakCountAt]
  rw [hlenE, List.range_add, List.filter_append, List.length_append, filter_range_map_add,
    show List.range 1 = [0] from rfl, hzero, Nat.zero_add, List.range_succ, List.filter_append,
    List.length_append, hlast, Nat.add_zero, hrange_u, List.filter_append, List.length_append,
    hdrop_E, Nat.add_zero]
  split_ifs with hh1
  · rw [List.filter_eq_nil_iff.mpr]; · simp
    · intro j hj; have hjlt : j < u.length - 1 := List.mem_range.mp hj
      rw [Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨hpk, hht⟩
      have hEj : E[1 + j]? = u[j]? := hget_mid j (by omega)
      have huj : u[j]? = some .up := by
        rcases hu_j : u[j]? with _ | s
        · simp [isDecPeakAt_def, hEj, hu_j] at hpk
        · cases s <;> simp [isDecPeakAt_def, hEj, hu_j] at hpk ⊢
      have h1le : 1 ≤ decHeightAt u (j + 1) := by
        have htake : u.take (j + 1) = u.take j ++ [.up] := by rw [List.take_add_one, huj]; rfl
        rw [decHeightAt, htake, decUpCount_append, decDownCount_append]
        have := hp (u.take j) (List.take_prefix j u)
        have h1 := decUpCount_up; have h2 := decDownCount_up; omega
      have hht' : decHeightAt E (1 + (j + 1)) = h := by simpa [Nat.add_assoc] using hht
      rw [decHeightAt_nest_succ hp (by omega)] at hht'; omega
  · have hdrop_u := filter_singleton_zero (u.length - 1)
      (fun j ↦ isDecPeakAt u j && decide (decHeightAt u (j + 1) = h - 1))
      (by simp [hpk_u_last])
    rw [List.filter_append, List.length_append, hdrop_u, Nat.add_zero]
    congr 1; refine List.filter_congr (fun j hj ↦ ?_)
    have hjlt : j < u.length - 1 := List.mem_range.mp hj
    have hEj : E[1 + j]? = u[j]? := hget_mid j (by omega)
    have hEj1 : E[1 + j + 1]? = u[j + 1]? := by
      simpa [Nat.add_assoc] using hget_mid (j + 1) (by omega)
    have hht : (decHeightAt E (1 + j + 1) = h) ↔ (decHeightAt u (j + 1) = h - 1) := by
      rw [show 1 + j + 1 = 1 + (j + 1) from by omega, decHeightAt_nest_succ hp (by omega)]; omega
    rw [isDecPeakAt_def, isDecPeakAt_def, hEj, hEj1]
    simp only [hht]

private theorem decPeakCountAt_child (c : MarkedOrderedTree) (d : DecoratedDyckStep)
    (hd : d = .downBlack ∨ d = .downRed)
    (ih : ∀ r, c = .node r → ∀ m, 2 ≤ m → c.height ≤ m →
      c.levelCount m = decPeakCountAt c.toSteps (m - 1))
    {m : ℕ} (hm : 1 ≤ m) (hcm : c.height ≤ m) :
    decPeakCountAt ([.up] ++ c.toSteps ++ [d]) m = c.levelCount m := by
  cases c with
  | leaf =>
    rcases m with _ | _ | k
    · omega
    · rcases hd with rfl | rfl <;> rfl
    · have h1 : decHeightAt [.up, d] 1 = 1 := by rcases hd with rfl | rfl <;> rfl
      have hpk1 : isDecPeakAt [.up, d] 1 = false := by rcases hd with rfl | rfl <;> rfl
      suffices h : (([DecoratedDyckStep.up, d].length |> List.range).filter
          (fun i ↦ isDecPeakAt [.up, d] i &&
            decide (decHeightAt [.up, d] (i + 1) = k + 2))).length = 0 by
        simpa [MarkedOrderedTree.toSteps, decPeakCountAt] using h
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro a ha; rw [Bool.and_eq_true, decide_eq_true_eq]; rintro ⟨hpk, hht⟩
      rcases a with _ | _ | a
      · rw [h1] at hht; omega
      · rw [hpk1] at hpk; cases hpk
      · simp at ha; omega
  | node r =>
    have hm2 : 2 ≤ m := le_trans (by simp [r.two_le_height]) hcm
    have hne : (MarkedOrderedTree.node r).toSteps ≠ [] := by
      intro h0; have hh := (toSteps_nonLeaf_endpoints r).1
      rw [← MarkedOrderedTree.toSteps, h0] at hh; simp at hh
    have hc_val := toSteps_valid.1 (.node r)
    rw [decPeakCountAt_nest_ne_nil hc_val.1 hc_val.2.1 hne]
    split_ifs with hle <;> [omega; exact (ih r rfl m hm2 hcm).symm]

private theorem levelCount_eq_peakCountAt_both :
    (∀ T : MarkedOrderedTree, ∀ h, 2 ≤ h → T.height ≤ h →
      T.levelCount h = decPeakCountAt T.toSteps (h - 1)) ∧
    (∀ t : NonLeafMarkedTree, ∀ h, 2 ≤ h → t.height ≤ h →
      t.levelCount h = decPeakCountAt t.toSteps (h - 1)) := by
  have hlist : ∀ (l : List MarkedOrderedTree) (m : ℕ), 1 ≤ m → (∀ c ∈ l, c.height ≤ m) →
      (∀ c ∈ l, ∀ k, 2 ≤ k → c.height ≤ k →
        c.levelCount k = decPeakCountAt c.toSteps (k - 1)) →
      decPeakCountAt (MarkedOrderedTree.toStepsList l) m =
        (l.map (fun c ↦ c.levelCount m)).sum := by
    intro l m hm hl_ht hl_ih; induction l with
    | nil => simp [MarkedOrderedTree.toStepsList, decPeakCountAt]
    | cons c cs ih =>
      rw [MarkedOrderedTree.toStepsList, List.map_cons, List.sum_cons]
      have hc_val := toSteps_valid.1 c
      rw [decPeakCountAt_append (decUp_eq_decDown_nest (Or.inl rfl) hc_val.1)
        (prefix_nonneg_nest (Or.inl rfl) hc_val.1 hc_val.2.1)]
      have hc_eq := decPeakCountAt_child c .downBlack (Or.inl rfl)
        (fun r h ↦ by subst h; exact hl_ih _ List.mem_cons_self) hm (hl_ht c List.mem_cons_self)
      have hcs_eq := ih (fun x hx ↦ hl_ht x (List.mem_cons_of_mem c hx))
        (fun x hx ↦ hl_ih x (List.mem_cons_of_mem c hx))
      omega
  apply MarkedOrderedTree.rec_mutual
    (fun T ↦ ∀ h, 2 ≤ h → T.height ≤ h → T.levelCount h = decPeakCountAt T.toSteps (h - 1))
    (fun t ↦ ∀ h, 2 ≤ h → t.height ≤ h → t.levelCount h = decPeakCountAt t.toSteps (h - 1))
  · intro h hh _; obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
    simp [MarkedOrderedTree.toSteps, decPeakCountAt]
  · intro t ht h hh hle; exact ht h hh (by simpa using hle)
  · intro head tail hh htail h hh2 hle
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
    rw [NonLeafMarkedTree.height_unmarked] at hle
    have hmax : max head.height ((tail.map MarkedOrderedTree.height).foldr max 0) ≤ m + 1 := by
      omega
    have hh_val := toSteps_valid.1 head
    rw [show m + 2 - 1 = m + 1 from rfl, NonLeafMarkedTree.toSteps,
      decPeakCountAt_append (decUp_eq_decDown_nest (Or.inl rfl) hh_val.1)
        (prefix_nonneg_nest (Or.inl rfl) hh_val.1 hh_val.2.1),
      decPeakCountAt_child head .downBlack (Or.inl rfl) (fun r h ↦ by subst h; exact hh)
        (by omega) (le_trans (le_max_left _ _) hmax),
      hlist tail (m + 1) (by omega) (fun c hc ↦ listMax_le_iff.mp
        (le_trans (le_max_right _ _) hmax) c.height (List.mem_map_of_mem hc))
        htail, NonLeafMarkedTree.levelCount_unmarked_add_two]
  · intro left right hleft hr h hh2 hle
    obtain ⟨m, rfl⟩ : ∃ m, h = m + 2 := ⟨h - 2, by omega⟩
    rw [NonLeafMarkedTree.height_marked] at hle
    have hmax : max ((left.map MarkedOrderedTree.height).foldr max 0) right.height ≤ m + 1 := by
      omega
    have hleft_val := toStepsList_valid left (fun x _ ↦ toSteps_valid.1 x)
    have hrle : (MarkedOrderedTree.node right).height ≤ m + 1 := by
      rw [MarkedOrderedTree.height_node]; exact le_trans (le_max_right _ _) hmax
    have hr_eq : decPeakCountAt ([.up] ++ right.toSteps ++ [.downRed]) (m + 1) =
        right.levelCount (m + 1) := by
      have h1 := decPeakCountAt_child (.node right) .downRed (Or.inr rfl)
        (fun r' hr' ↦ by cases hr'; exact hr) (by omega) hrle
      simpa [MarkedOrderedTree.toSteps, MarkedOrderedTree.levelCount_node] using h1
    rw [show m + 2 - 1 = m + 1 from rfl, NonLeafMarkedTree.toSteps, List.append_assoc,
      List.append_assoc, decPeakCountAt_append hleft_val.1 hleft_val.2.1, ← List.append_assoc,
      hlist left (m + 1) (by omega) (fun c hc ↦ listMax_le_iff.mp
        (le_trans (le_max_left _ _) hmax) c.height (List.mem_map_of_mem hc))
        hleft, hr_eq, NonLeafMarkedTree.levelCount_marked_add_two]

/-- For `h ≥ 2` with `T.height ≤ h`, `T.levelCount h` equals the number of peaks at height `h - 1`
in `T.toDecoratedDyckPath`. -/
theorem MarkedOrderedTree.levelCount_eq_peakCountAt (T : MarkedOrderedTree) {h : ℕ}
    (hh : 2 ≤ h) (hle : T.height ≤ h) :
    T.levelCount h = T.toDecoratedDyckPath.peakCountAt (h - 1) :=
  levelCount_eq_peakCountAt_both.1 T h hh hle

/-- For `h ≥ 2` with `T.height ≤ h`, `T.levelCount h` equals the number of peaks at height `h - 1`
in `T.toSkewPath`. -/
theorem MarkedOrderedTree.levelCount_eq_skewPath_peakCountAt (T : MarkedOrderedTree) {h : ℕ}
    (hh : 2 ≤ h) (hle : T.height ≤ h) :
    T.levelCount h = T.toSkewPath.peakCountAt (h - 1) := by
  rw [MarkedOrderedTree.toSkewPath_def, peakCountAt_toSkewDyckPath]
  exact T.levelCount_eq_peakCountAt hh hle

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Combinatorics.MarkedOrderedTree.levelCount_eq_skewPath_peakCountAt`. -/
theorem MarkedOrderedTree.levelCount_eq_skew_peakCountAt (T : MarkedOrderedTree) {h : ℕ}
    (hh : 2 ≤ h) (hle : T.height ≤ h) :
    T.levelCount h = T.toSkewDyckPath.peakCountAt (h - 1) :=
  T.levelCount_eq_skewPath_peakCountAt hh hle

/-- For any non-leaf tree `T`, `T.deepestNodes` equals the number of peaks at `maxHeight` in
`T.toDecoratedDyckPath`. -/
theorem MarkedOrderedTree.deepestNodes_eq_peakCountAt_maxHeight (T : MarkedOrderedTree)
    (hT : T ≠ .leaf) :
    T.deepestNodes = T.toDecoratedDyckPath.peakCountAt T.toDecoratedDyckPath.maxHeight := by
  have hh2 : 2 ≤ T.height := by
    cases T with | leaf => exact absurd rfl hT | node t => simp [t.two_le_height]
  have hmax : T.height - 1 = T.toDecoratedDyckPath.maxHeight := by
    have := T.height_eq_maxHeight_add_one; omega
  rw [MarkedOrderedTree.deepestNodes_def, T.levelCount_eq_peakCountAt hh2 le_rfl, hmax]

/-- For any non-leaf tree `T`, `T.deepestNodes` equals the number of peaks at `maxHeight` in
`T.toSkewPath`. -/
theorem MarkedOrderedTree.deepestNodes_eq_skewPath_peakCountAt_maxHeight (T : MarkedOrderedTree)
    (hT : T ≠ .leaf) :
    T.deepestNodes = T.toSkewPath.peakCountAt T.toSkewPath.maxHeight := by
  rw [MarkedOrderedTree.toSkewPath_def, maxHeight_toSkewDyckPath, peakCountAt_toSkewDyckPath]
  exact T.deepestNodes_eq_peakCountAt_maxHeight hT

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`Combinatorics.MarkedOrderedTree.deepestNodes_eq_skewPath_peakCountAt_maxHeight`. -/
theorem MarkedOrderedTree.deepestNodes_eq_skew_peakCountAt_maxHeight (T : MarkedOrderedTree)
    (hT : T ≠ .leaf) :
    T.deepestNodes = T.toSkewDyckPath.peakCountAt T.toSkewDyckPath.maxHeight :=
  T.deepestNodes_eq_skewPath_peakCountAt_maxHeight hT

/-! ### Computable finite size slices and low-order benchmarks -/

mutual
  /-- Fuel-bounded recursive slice of marked ordered trees of vertex count `n`. -/
  @[expose] def treesOfSizeAux : ℕ → ℕ → Finset MarkedOrderedTree
    | 0, _ | _ + 1, 0 => ∅
    | _ + 1, 1 => {.leaf}
    | b + 1, m + 2 => (nonLeafTreesOfSizeAux b (m + 2)).image MarkedOrderedTree.node

  /-- Fuel-bounded recursive slice of non-leaf marked ordered trees of vertex count `n`. -/
  @[expose] def nonLeafTreesOfSizeAux : ℕ → ℕ → Finset NonLeafMarkedTree
    | 0, _ | _ + 1, 0 | _ + 1, 1 => ∅
    | b + 1, m + 2 =>
      let unmarkedSlice := (Finset.Icc 1 (m + 1)).biUnion fun k ↦
        (treesOfSizeAux b k).biUnion fun head ↦
          (forestsOfSizeAux b (m + 1 - k)).image (NonLeafMarkedTree.unmarked head)
      let markedSlice := (Finset.Icc 2 (m + 1)).biUnion fun k ↦
        (nonLeafTreesOfSizeAux b k).biUnion fun right ↦
          (forestsOfSizeAux b (m + 1 - k)).image (fun left ↦ NonLeafMarkedTree.marked left right)
      unmarkedSlice ∪ markedSlice

  /-- Fuel-bounded recursive slice of forests of marked ordered trees of total vertex count `s`. -/
  @[expose] def forestsOfSizeAux : ℕ → ℕ → Finset (List MarkedOrderedTree)
    | 0, _ => ∅
    | _ + 1, 0 => {[]}
    | b + 1, r + 1 =>
      (Finset.Icc 1 (r + 1)).biUnion fun k ↦
        (treesOfSizeAux b k).biUnion fun c ↦
          (forestsOfSizeAux b (r + 1 - k)).image (c :: ·)
end

/-- Computable finite set of all marked ordered trees of vertex count `n`. -/
@[expose] def treesOfSize (n : ℕ) : Finset MarkedOrderedTree := treesOfSizeAux (2 * n + 1) n

/-- Computable finite set of all non-leaf marked ordered trees of vertex count `n`. -/
@[expose] def nonLeafTreesOfSize (n : ℕ) : Finset NonLeafMarkedTree :=
  nonLeafTreesOfSizeAux (2 * n) n

/-- `treesOfSize 0` is empty because every marked ordered tree has positive vertex count. -/
@[simp, grind =] theorem treesOfSize_zero : treesOfSize 0 = ∅ := rfl

/-- `treesOfSize 1` consists solely of the single leaf tree. -/
@[simp, grind =] theorem treesOfSize_one : treesOfSize 1 = {.leaf} := rfl

/-- `nonLeafTreesOfSize 0` is empty. -/
@[simp, grind =] theorem nonLeafTreesOfSize_zero : nonLeafTreesOfSize 0 = ∅ := rfl

/-- `nonLeafTreesOfSize 1` is empty because every non-leaf marked ordered tree has size `≥ 2`. -/
@[simp, grind =] theorem nonLeafTreesOfSize_one : nonLeafTreesOfSize 1 = ∅ := rfl

private theorem mem_slicesAux_iff : ∀ b : ℕ,
      (∀ n, 2 * n + 1 ≤ b → ∀ T : MarkedOrderedTree, T ∈ treesOfSizeAux b n ↔ T.size = n) ∧
      (∀ n, 2 * n ≤ b → ∀ t : NonLeafMarkedTree, t ∈ nonLeafTreesOfSizeAux b n ↔ t.size = n) ∧
      (∀ s, 2 * s + 2 ≤ b → ∀ l : List MarkedOrderedTree,
        l ∈ forestsOfSizeAux b s ↔ (l.map MarkedOrderedTree.size).sum = s)
  | 0 => ⟨fun _ h ↦ by omega,
      fun n h t ↦ by rcases n with _ | _ | m <;>
        [have := t.two_le_size; have := t.two_le_size; omega] <;>
        simp [nonLeafTreesOfSizeAux] <;> omega,
      fun _ h ↦ by omega⟩
  | b + 1 => by
    obtain ⟨ihT, iht, ihf⟩ := mem_slicesAux_iff b; refine ⟨?_, ?_, ?_⟩
    · intro n hb T; rcases n with _ | _ | m
      · have := T.size_pos; rw [treesOfSizeAux]; simp; omega
      · simp only [Nat.zero_add]; rw [treesOfSizeAux]
        cases T with | leaf => simp | node t => have := t.two_le_size; simp; omega
      · rw [treesOfSizeAux, Finset.mem_image]; constructor
        · rintro ⟨t, ht, rfl⟩; exact (iht (m + 2) (by omega) t).mp ht
        · intro hT; cases T with
          | leaf => simp at hT
          | node t => exact ⟨t, (iht (m + 2) (by omega) t).mpr hT, rfl⟩
    · intro n hb t; rcases n with _ | _ | m
      · have := t.two_le_size; rw [nonLeafTreesOfSizeAux]; simp; omega
      · have := t.two_le_size; simp only [Nat.zero_add]; rw [nonLeafTreesOfSizeAux]; simp; omega
      · rw [nonLeafTreesOfSizeAux]
        simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
        cases t with
        | unmarked head tail =>
          constructor
          · rintro (⟨k, hk, h, hh, ts, hts, heq⟩ | ⟨k, hk, r, _, ls, _, heq⟩) <;> cases heq
            have hh' := (ihT k (by omega) head).mp hh
            have hts' := (ihf (m + 1 - k) (by omega) tail).mp hts; simp; omega
          · intro hsz; have := head.size_pos; simp at hsz
            exact Or.inl ⟨head.size, ⟨by omega, by omega⟩, head,
              (ihT head.size (by omega) head).mpr rfl,
              tail, (ihf (m + 1 - head.size) (by omega) tail).mpr (by omega), rfl⟩
        | marked left right =>
          constructor
          · rintro (⟨k, hk, h, _, ts, _, heq⟩ | ⟨k, hk, r, hr, ls, hls, heq⟩) <;> cases heq
            have hr' := (iht k (by omega) right).mp hr
            have hls' := (ihf (m + 1 - k) (by omega) left).mp hls; simp; omega
          · intro hsz; have := right.two_le_size; simp at hsz
            exact Or.inr ⟨right.size, ⟨by omega, by omega⟩, right,
              (iht right.size (by omega) right).mpr rfl,
              left, (ihf (m + 1 - right.size) (by omega) left).mpr (by omega), rfl⟩
    · intro s hb l; rcases s with _ | r
      · rw [forestsOfSizeAux]; cases l with
        | nil => simp
        | cons c cs => have := c.size_pos; simp; omega
      · rw [forestsOfSizeAux]; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
        cases l with
        | nil => simp
        | cons c cs =>
          constructor
          · rintro ⟨k, hk, c', hc', cs', hcs', heq⟩; cases heq
            have hc'' := (ihT k (by omega) c).mp hc'
            have hcs'' := (ihf (r + 1 - k) (by omega) cs).mp hcs'; simp; omega
          · intro hsz; have := c.size_pos; simp at hsz
            exact ⟨c.size, ⟨by omega, by omega⟩, c, (ihT c.size (by omega) c).mpr rfl,
              cs, (ihf (r + 1 - c.size) (by omega) cs).mpr (by omega), rfl⟩

/-- Membership in `treesOfSize n` characterizes marked ordered trees of vertex count `n`. -/
@[simp, grind =] theorem mem_treesOfSize_iff {T : MarkedOrderedTree} {n : ℕ} :
    T ∈ treesOfSize n ↔ T.size = n :=
  (mem_slicesAux_iff (2 * n + 1)).1 n le_rfl T

/-- Membership in `nonLeafTreesOfSize n` characterizes non-leaf marked ordered trees of vertex
count `n`. -/
@[simp, grind =] theorem mem_nonLeafTreesOfSize_iff {t : NonLeafMarkedTree} {n : ℕ} :
    t ∈ nonLeafTreesOfSize n ↔ t.size = n :=
  (mem_slicesAux_iff (2 * n)).2.1 n le_rfl t

/-- Computable `Fintype` instance on marked ordered trees of vertex count `n`. -/
instance instFintypeSubtypeSize (n : ℕ) : Fintype {T : MarkedOrderedTree // T.size = n} :=
  Fintype.subtype (treesOfSize n) (fun _ ↦ mem_treesOfSize_iff)

/-- Equivalence between marked ordered trees of size `n + 1` and skew Dyck paths of semilength
`n`. -/
def subtypeSizeSuccEquivSkewSemilength (n : ℕ) :
    {T : MarkedOrderedTree // T.size = n + 1} ≃ {p : SkewDyckPath // p.semilength = n} where
  toFun T := ⟨markedOrderedTreeEquivSkewDyckPath T.val, by
    have h := T.val.size_eq_skewPath_semilength_add_one
    rw [T.property] at h; change T.val.toSkewPath.semilength = n; omega⟩
  invFun p := ⟨markedOrderedTreeEquivSkewDyckPath.symm p.val, by
    have h := (markedOrderedTreeEquivSkewDyckPath.symm p.val).size_eq_skewPath_semilength_add_one
    have hp : (markedOrderedTreeEquivSkewDyckPath.symm p.val).toSkewPath = p.val :=
      markedOrderedTreeEquivSkewDyckPath.apply_symm_apply p.val
    rw [hp, p.property] at h; exact h⟩
  left_inv T := by ext1; exact markedOrderedTreeEquivSkewDyckPath.symm_apply_apply T.val
  right_inv p := by ext1; exact markedOrderedTreeEquivSkewDyckPath.apply_symm_apply p.val

/-- Underlying skew Dyck path of `subtypeSizeSuccEquivSkewSemilength n T`. -/
@[simp, grind =] theorem subtypeSizeSuccEquivSkewSemilength_apply (n : ℕ)
    (T : {T : MarkedOrderedTree // T.size = n + 1}) :
    (subtypeSizeSuccEquivSkewSemilength n T).val = T.val.toSkewPath := by rfl

/-- Computable `Fintype` instance on skew Dyck paths of semilength `n`. -/
instance instFintypeSubtypeSkewSemilength (n : ℕ) :
    Fintype {p : SkewDyckPath // p.semilength = n} :=
  Fintype.ofEquiv {T : MarkedOrderedTree // T.size = n + 1} (subtypeSizeSuccEquivSkewSemilength n)

/-- The number of skew Dyck paths of semilength `n` equals the number of marked ordered trees of
size `n + 1`. -/
theorem card_subtype_skewSemilength_eq (n : ℕ) :
    Fintype.card {p : SkewDyckPath // p.semilength = n} = (treesOfSize (n + 1)).card := by
  rw [Fintype.card_congr (subtypeSizeSuccEquivSkewSemilength n).symm]
  exact Fintype.card_of_subtype (treesOfSize (n + 1)) (fun _ ↦ mem_treesOfSize_iff)

/-- There is `1` marked ordered tree of size `1` (corresponding to semilength `0`). -/
theorem card_treesOfSize_one : (treesOfSize 1).card = 1 := by decide

/-- There is `1` marked ordered tree of size `2` (corresponding to semilength `1`). -/
theorem card_treesOfSize_two : (treesOfSize 2).card = 1 := by decide

/-- There are `3` marked ordered trees of size `3` (corresponding to semilength `2`). -/
theorem card_treesOfSize_three : (treesOfSize 3).card = 3 := by decide

/-- There are `10` marked ordered trees of size `4` (corresponding to semilength `3`). -/
theorem card_treesOfSize_four : (treesOfSize 4).card = 10 := by decide

/-- The sum of `deepestNodes` over all marked ordered trees of size `4` equals `14`. -/
theorem sum_deepestNodes_treesOfSize_four : ∑ T ∈ treesOfSize 4, T.deepestNodes = 14 := by decide

end Combinatorics
