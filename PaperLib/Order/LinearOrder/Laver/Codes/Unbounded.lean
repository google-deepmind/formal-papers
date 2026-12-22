/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.LabelledOrder
public import PaperLib.Order.LinearOrder.Laver.Ordinals

/-!
# Unbounded sums of labelled linear orders

Laver's Lemma 4.1: let `κ ≤ δ` be regular cardinals, `Φ = Σ_{x < κ} A x` a sum of labelled
linear orders and `Ψ = Σ_{y < δ} B y` a `δ`-unbounded sum, i.e. every summand embeds into
cofinally many later summands. If every `A x` embeds into some `B y`, then `Φ` embeds into `Ψ`.
The same holds for the reverse sums indexed by `κ*` and `δ*`, where unboundedness is towards the
unbounded left end.

The proof chooses, by transfinite recursion on `x < κ`, a strictly increasing `g : κ → δ` with
`A x ≤ B (g x)`; at each stage the earlier values form a set of size `< κ ≤ δ`, which is bounded
in the regular cardinal `δ`.

## Main declarations

- `PaperLib.Order.Laver.unbounded_sum_le`: Laver's Lemma 4.1 for sums indexed by `κ`.
- `PaperLib.Order.Laver.unbounded_sum_le_dual`: Laver's Lemma 4.1 for sums indexed by `κ*`.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open Cardinal

/-- Core of Laver's Lemma 4.1: a strictly monotone choice function into a regular `δ`. -/
private theorem exists_strictMono_aux {κ δ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hδ : δ.IsRegular)
    (hκδ : κ ≤ δ) (P : κ.ord.ToType → δ.ord.ToType → Prop)
    (h : ∀ x y₀, ∃ y, y₀ ≤ y ∧ P x y) :
    ∃ g : κ.ord.ToType → δ.ord.ToType, StrictMono g ∧ ∀ x, P x (g x) := by
  classical
  have hub : ∀ (x : κ.ord.ToType) (r : ∀ x', x' < x → δ.ord.ToType),
      ∃ y, ∀ z ∈ Set.range (fun x' : Set.Iio x ↦ r x'.val x'.property), z < y := by
    intro x r
    apply bounded_of_mk_lt hδ
    exact lt_of_lt_of_le (lt_of_le_of_lt Cardinal.mk_range_le (mk_Iio_lt hκ x)) hκδ
  let F : ∀ x, (∀ x', x' < x → δ.ord.ToType) → δ.ord.ToType :=
    fun x r ↦ Classical.choose (h x (Classical.choose (hub x r)))
  let g := (wellFounded_lt (α := κ.ord.ToType)).fix F
  have hg : ∀ x, g x = F x (fun x' _ ↦ g x') := fun x ↦
    (wellFounded_lt (α := κ.ord.ToType)).fix_eq F x
  refine ⟨g, ?_, ?_⟩
  · intro a b hab
    rw [hg b]
    have h1 := (Classical.choose_spec (h b (Classical.choose (hub b fun x' _ ↦ g x')))).1
    have h2 := Classical.choose_spec (hub b fun x' _ ↦ g x') (g a) ⟨⟨a, hab⟩, rfl⟩
    exact lt_of_lt_of_le h2 h1
  · intro x
    rw [hg x]
    exact (Classical.choose_spec (h x (Classical.choose (hub x fun x' _ ↦ g x')))).2

/-- Laver's Lemma 4.1 for sums indexed by regular cardinals `κ ≤ δ`: if `Σ_{y < δ} B y` is
unbounded (every summand embeds into cofinally many later ones) and every `A x` embeds into some
`B y`, then `Σ_{x < κ} A x ≤ Σ_{y < δ} B y`. -/
theorem unbounded_sum_le {Q : Type v} [Preorder Q] {κ δ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hδ : δ.IsRegular) (hκδ : κ ≤ δ) (A : κ.ord.ToType → QLO.{u} Q)
    (B : δ.ord.ToType → QLO.{u} Q)
    (hB : ∀ y y₀, ∃ y', y₀ ≤ y' ∧ B y ≤ B y') (hAB : ∀ x, ∃ y, A x ≤ B y) :
    QLO.sum _ A ≤ QLO.sum _ B := by
  obtain ⟨g, hg, hP⟩ := exists_strictMono_aux hκ.aleph0_le hδ hκδ (fun x y ↦ A x ≤ B y)
    (fun x y₀ ↦ by
      obtain ⟨y, hy⟩ := hAB x
      obtain ⟨y', hy', hB'⟩ := hB y y₀
      exact ⟨y', hy', hy.trans hB'⟩)
  exact QLO.sum_le_sum (OrderEmbedding.ofStrictMono g hg) A B hP

/-- Laver's Lemma 4.1 for reverse sums indexed by `κ*` and `δ*` (`κ ≤ δ` regular). Here
unboundedness of `Σ_{y ∈ δ*} B y` is towards the unbounded left end of `δ*`, that is,
downwards in `(δ.ord.ToType)ᵒᵈ`. -/
theorem unbounded_sum_le_dual {Q : Type v} [Preorder Q] {κ δ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hδ : δ.IsRegular) (hκδ : κ ≤ δ) (A : (κ.ord.ToType)ᵒᵈ → QLO.{u} Q)
    (B : (δ.ord.ToType)ᵒᵈ → QLO.{u} Q) (hB : ∀ y y₀, ∃ y', y' ≤ y₀ ∧ B y ≤ B y')
    (hAB : ∀ x, ∃ y, A x ≤ B y) : QLO.sum _ A ≤ QLO.sum _ B := by
  obtain ⟨g, hg, hP⟩ := exists_strictMono_aux hκ.aleph0_le hδ hκδ
    (fun x y ↦ A (OrderDual.toDual x) ≤ B (OrderDual.toDual y))
    (fun x y₀ ↦ by
      obtain ⟨y, hy⟩ := hAB (OrderDual.toDual x)
      obtain ⟨y', hy', hB'⟩ := hB y (OrderDual.toDual y₀)
      exact ⟨OrderDual.ofDual y', hy', hy.trans hB'⟩)
  exact QLO.sum_le_sum
    (OrderEmbedding.ofStrictMono (fun x ↦ OrderDual.toDual (g (OrderDual.ofDual x)))
      (fun _ _ hab ↦ hg hab)) A B (fun x ↦ hP (OrderDual.ofDual x))

end PaperLib.Order.Laver
