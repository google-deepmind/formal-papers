/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.PartialOrder

/-!
# Well-founded labelled trees

`PaperLib.Order.BQO.WTree.{u} L T` is the type of well-founded trees whose leaves carry labels
in `L`, whose inner nodes carry tags in `T`, and whose inner nodes branch over an arbitrary
index type `I : Type u`. The preorder `PaperLib.Order.BQO.WTree.Le` is Laver's embeddability
`≤_m` of labelled trees (label-respecting strictly increasing maps), restricted to
well-founded trees.

We prove that it is a preorder, that the proper-subtree relation is well-founded, and
inversion lemmas for `≤`.

## Main declarations

- `PaperLib.Order.BQO.WTree`, `PaperLib.Order.BQO.WTree.Le`: trees and embeddability.
- `PaperLib.Order.BQO.WTree.Child`, `PaperLib.Order.BQO.WTree.Sub`: immediate and proper
  subtrees; `PaperLib.Order.BQO.WTree.sub_wf`: well-foundedness of `Sub`.
- `PaperLib.Order.BQO.WTree.node_le_node_iff`: inversion for `≤` between nodes.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- C. St. J. A. Nash-Williams, *On well-quasi-ordering infinite trees*, Proc. Cambridge
  Philos. Soc. 61 (1965), 697–720.
-/

public section

universe u v w

namespace PaperLib.Order.BQO

/-- Well-founded trees with leaf labels in `L`, node tags in `T`, branching over `Type u`. -/
inductive WTree (L : Type v) (T : Type w) : Type (max (u + 1) v w) where
  | leaf : L → WTree L T
  | node : T → (I : Type u) → (I → WTree L T) → WTree L T

/-- Laver's `≤_m` restricted to well-founded trees: label-respecting strictly increasing maps. -/
inductive WTree.Le {L T} [LE L] [LE T] : WTree.{u} L T → WTree.{u} L T → Prop
  | leaf {a b : L} : a ≤ b → Le (.leaf a) (.leaf b)
  | desc {x : WTree L T} {t : T} {I : Type u} {g : I → WTree L T} (i : I) :
      Le x (g i) → Le x (.node t I g)
  | root {t t' : T} {I J : Type u} {f : I → WTree L T} {g : J → WTree L T} (φ : I → J) :
      t ≤ t' → (∀ i, Le (f i) (g (φ i))) → Le (.node t I f) (.node t' J g)

namespace WTree

variable {L : Type v} {T : Type w}

/-- Reflexivity of `WTree.Le`. -/
theorem Le.refl' [Preorder L] [Preorder T] (x : WTree.{u} L T) : WTree.Le x x := by
  induction x with
  | leaf a => exact .leaf le_rfl
  | node t I f ih => exact .root id le_rfl ih

/-- Transitivity of `WTree.Le`. -/
theorem Le.trans' [Preorder L] [Preorder T] {x y z : WTree.{u} L T} (hxy : WTree.Le x y)
    (hyz : WTree.Le y z) : WTree.Le x z := by
  induction hyz generalizing x with
  | leaf hab =>
    cases hxy with
    | leaf hca => exact .leaf (le_trans hca hab)
  | desc i _ ih => exact .desc i (ih hxy)
  | root φ htt' _ ih =>
    cases hxy with
    | desc i hx => exact .desc (φ i) (ih i hx)
    | root ψ hst hx => exact .root (φ ∘ ψ) (le_trans hst htt') (fun k ↦ ih (ψ k) (hx k))

/-- The embeddability preorder on well-founded labelled trees. -/
instance instPreorder [Preorder L] [Preorder T] : Preorder (WTree.{u} L T) where
  le := WTree.Le
  le_refl := Le.refl'
  le_trans _ _ _ := Le.trans'

/-- `≤` on trees is `WTree.Le`. -/
theorem le_def [Preorder L] [Preorder T] {x y : WTree.{u} L T} : x ≤ y ↔ WTree.Le x y := Iff.rfl

/-- `x` is an immediate subtree of `y`. -/
inductive Child : WTree.{u} L T → WTree.{u} L T → Prop
  | mk {t I f} (i : I) : Child (f i) (.node t I f)

/-- `x` is a proper subtree of `y`. -/
@[expose] def Sub : WTree.{u} L T → WTree.{u} L T → Prop :=
  Relation.TransGen (WTree.Child (L := L) (T := T))

/-- The immediate-subtree relation is well-founded. -/
theorem child_wf : WellFounded (WTree.Child.{u} (L := L) (T := T)) := ⟨fun x ↦ by
  induction x with
  | leaf a => exact ⟨_, fun y h ↦ by cases h⟩
  | node t I f ih => exact ⟨_, fun y h ↦ by cases h; exact ih _⟩⟩

/-- The proper-subtree relation is well-founded. -/
theorem sub_wf : WellFounded (WTree.Sub.{u} (L := L) (T := T)) := child_wf.transGen

/-- A proper subtree embeds into the tree. -/
theorem le_of_sub [Preorder L] [Preorder T] {x y : WTree.{u} L T} : WTree.Sub x y → x ≤ y := by
  intro h
  induction h with
  | single hc =>
    cases hc with
    | mk i => exact .desc i (Le.refl' _)
  | tail _ hc ih =>
    cases hc with
    | mk i => exact .desc i ih

/-- `≤` composed with a proper-subtree step is `≤`. -/
theorem le_trans_sub [Preorder L] [Preorder T] {x y z : WTree.{u} L T} :
    x ≤ y → WTree.Sub y z → x ≤ z :=
  fun h h' ↦ le_trans h (le_of_sub h')

/-- A node never embeds into a leaf. -/
theorem not_node_le_leaf [Preorder L] [Preorder T] {t : T} {I : Type u} {f : I → WTree.{u} L T}
    {a : L} : ¬ (WTree.node t I f ≤ WTree.leaf a) := by
  intro h
  cases h

/-- Inversion for `≤` between two nodes: either the root maps to the root, or the first tree
embeds into a child of the second. -/
theorem node_le_node_iff [Preorder L] [Preorder T] {t t' : T} {I J : Type u}
    {f : I → WTree.{u} L T} {g : J → WTree.{u} L T} :
    node t I f ≤ node t' J g ↔
      (t ≤ t' ∧ ∃ φ : I → J, ∀ i, f i ≤ g (φ i)) ∨ ∃ j, node t I f ≤ g j := by
  constructor
  · intro h
    cases h with
    | desc j h => exact .inr ⟨j, h⟩
    | root φ ht hf => exact .inl ⟨ht, φ, hf⟩
  · rintro (⟨ht, φ, hf⟩ | ⟨j, h⟩)
    · exact .root φ ht hf
    · exact .desc j h

end WTree

end PaperLib.Order.BQO
