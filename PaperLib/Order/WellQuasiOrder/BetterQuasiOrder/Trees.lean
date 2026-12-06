/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Ramsey
public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.MinBad
public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.WellFoundedTree
import PaperLib.SetTheory.Descriptive.SubwordQuasiOrder
import PaperLib.Order.WellQuasiOrder.Higman

/-!
# Well-founded labelled trees are better-quasi-ordered

If the leaf labels and node tags form a bqo (`L ⊕ T`), then the well-founded labelled trees
`PaperLib.Order.BQO.WTree L T` are bqo under embeddability (`PaperLib.Order.BQO.WTree.bqo`).
This is the case of well-founded trees of Laver's generalization (Laver 1971, Theorem 2.2) of
Nash-Williams' infinite tree theorem, which is all that is needed for scattered linear
orders. The proof is by a minimal bad array (ranked by the proper-subtree relation) together
with the clopen Ramsey theorem.

We also record Higman's lemma for bqo in the form used for Laver's theorem
(`PaperLib.Order.BQO.bqo_list`, finite lists under `List.SublistForall₂`), obtained from the
existing `Descriptive.IsBetterQuasiOrder.dominatedSubword`.

## Main declarations

- `PaperLib.Order.BQO.WTree.bqo`: well-founded labelled trees over a bqo are bqo.
- `PaperLib.Order.BQO.bqo_list`: finite sequences over a bqo, under subsequence embedding, are
  bqo.

## References

- C. St. J. A. Nash-Williams, *On well-quasi-ordering infinite trees*, Proc. Cambridge
  Philos. Soc. 61 (1965), 697–720.
- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.BQO

section TreesAux

variable {L : Type v} {T : Type w}

/-- The root label of a tree, in `L ⊕ T`. -/
private def rootLab : WTree.{u} L T → L ⊕ T
  | .leaf a => .inl a
  | .node t _ _ => .inr t

open Classical in
/-- A child of `x` witnessing that `x` does not embed into `y` (if there is one). -/
private noncomputable def pick [Preorder L] [Preorder T] :
    WTree.{u} L T → WTree.{u} L T → WTree.{u} L T
  | .node t I f, .node _ _ g =>
    if h : ∃ i, ∀ j, ¬ f i ≤ g j then f h.choose else .node t I f
  | x, _ => x

private theorem pick_spec [Preorder L] [Preorder T] {x y : WTree.{u} L T}
    (hρ : rootLab x ≤ rootLab y) (hxy : ¬ x ≤ y) :
    WTree.Child (pick x y) x ∧ ∀ z, WTree.Child z y → ¬ pick x y ≤ z := by
  cases x with
  | leaf a =>
    cases y with
    | leaf b =>
      exact absurd (WTree.Le.leaf (Sum.inl_le_inl_iff.mp hρ)) hxy
    | node t' J g => exact absurd hρ (by simp [rootLab])
  | node t I f =>
    cases y with
    | leaf b => exact absurd hρ (by simp [rootLab])
    | node t' J g =>
      have ht : t ≤ t' := Sum.inr_le_inr_iff.mp hρ
      have hex : ∃ i, ∀ j, ¬ f i ≤ g j := by
        by_contra hne
        push Not at hne
        choose φ hφ using hne
        exact hxy (WTree.node_le_node_iff.mpr (.inl ⟨ht, φ, hφ⟩))
      have hp : pick (.node t I f) (.node t' J g) = f hex.choose := by
        simp only [pick, hex, ↓reduceDIte]
      rw [hp]
      refine ⟨.mk _, fun z hz ↦ ?_⟩
      cases hz with
      | mk j => exact hex.choose_spec j

end TreesAux

/-- Well-founded labelled trees over a bqo are bqo (Laver 1971, Theorem 2.2, for well-founded
trees). -/
theorem WTree.bqo {L : Type v} {T : Type w} [Preorder L] [Preorder T]
    (h : BetterQuasiOrderedLE (L ⊕ T)) :
    BetterQuasiOrderedLE (WTree.{u} L T) := by
  classical
  by_contra hne
  obtain ⟨f, hf, hbad⟩ := not_isBQO_iff.mp hne
  have hR : PartialRanking (α := WTree.{u} L T) (· ≤ ·) WTree.Sub :=
    ⟨fun a ↦ le_refl a, WTree.sub_wf, fun _ _ _ h1 h2 ↦ Relation.TransGen.trans h1 h2,
      fun _ _ _ h1 h2 ↦ WTree.le_trans_sub h1 h2, fun _ _ h ↦ WTree.le_of_sub h⟩
  obtain ⟨g, hg, hgbad, hmin⟩ := exists_minimal_bad hR f hf hbad
  obtain ⟨w, b, hb⟩ := clopen_ramsey
    (fun X ↦ decide (rootLab (g X) ≤ rootLab (g (shift X))))
    ((hg.prod hg.shift).comp
      (fun p : WTree.{u} L T × WTree.{u} L T ↦ decide (rootLab p.1 ≤ rootLab p.2)))
  cases b with
  | false =>
    obtain ⟨X, hX⟩ := h (fun X ↦ rootLab (g (X.trans w))) ((hg.restrict w).comp rootLab)
    have := hb X
    rw [shift_trans] at this
    exact absurd hX (of_decide_eq_false this)
  | true =>
    have hρ : ∀ X : InfSeq, rootLab (g (X.trans w)) ≤ rootLab (g ((shift X).trans w)) := by
      intro X
      have := of_decide_eq_true (hb X)
      rwa [shift_trans] at this
    have hspec : ∀ X : InfSeq, WTree.Child (pick (g (X.trans w)) (g ((shift X).trans w)))
        (g (X.trans w)) ∧ ∀ z, WTree.Child z (g ((shift X).trans w)) →
          ¬ pick (g (X.trans w)) (g ((shift X).trans w)) ≤ z := by
      intro X
      refine pick_spec (hρ X) ?_
      have := hgbad (X.trans w)
      rwa [shift_trans] at this
    refine hmin w (fun X ↦ pick (g (X.trans w)) (g ((shift X).trans w))) ?_
      (fun X ↦ Relation.TransGen.single (hspec X).1) ?_
    · have := ((hg.restrict w).prod (hg.restrict w).shift).comp
        (fun p : WTree.{u} L T × WTree.{u} L T ↦ pick p.1 p.2)
      exact this
    · intro X hX
      exact (hspec X).2 _ (hspec (shift X)).1 hX

open _root_.Descriptive in
/-- Higman's lemma for bqo: lists over a bqo, under subsequence embedding, are bqo. This is
`Descriptive.IsBetterQuasiOrder.dominatedSubword` together with
`Order.dominatedSubword_iff_sublistForall₂`. -/
theorem bqo_list {α : Type v} [Preorder α] (h : BetterQuasiOrderedLE α) :
    IsBQO (List.SublistForall₂ (α := α) (· ≤ ·)) :=
  (isBetterQuasiOrder_iff_isBQO_and_isTrans _).1
    ((betterQuasiOrderedLE_iff_isBetterQuasiOrder α).1 h).dominatedSubword
    |>.1.mono fun _ _ ↦ _root_.Order.dominatedSubword_iff_sublistForall₂.1

end PaperLib.Order.BQO
