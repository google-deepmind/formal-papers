/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.LabelledOrder
public import PaperLib.Order.LinearOrder.Laver.Ordinals

/-!
# Shuffles of labelled linear orders

Laver's Lemma 4.2: if `Φ` is an `(𝔘, α, β)`-shuffle, `Ψ` is a `(𝔙, γ, δ)`-shuffle with
`α ≤ γ`, `β ≤ δ`, and every member of `𝔘` embeds into a member of `𝔙`, then `Φ ≤ Ψ`.

Here a shuffle is a sum `Σ_{y ∈ M} Θ (M.lab y)` over an `I`-labelled base order `M` in the class
`Cls α β`, and the target base `M'` is universal for `Cls γ δ` with respect to the quasi-order
`j ≼ j' :↔ Θ' j ≤ Θ' j'`. Since `Cls` is monotone in `(α, β)`, the lemma follows by relabelling
`M` along a choice `σ` with `Θ i ≤ Θ' (σ i)` and using the universality of `M'`.

## Main declarations

- `PaperLib.Order.Laver.shuffle_le`: Laver's Lemma 4.2.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open Cardinal

/-- Laver's Lemma 4.2: a shuffle over a base in `Cls α β` embeds into a shuffle over a base
universal for `Cls γ δ` (`α ≤ γ`, `β ≤ δ`) whenever every summand of the first embeds into a
summand of the second. -/
theorem shuffle_le {Q : Type v} [Preorder Q] {I J : Type u} {α β γ δ : Cardinal.{u}}
    (hαγ : α ≤ γ) (hβδ : β ≤ δ)
    (Θ : I → QLO.{u} Q) (Θ' : J → QLO.{u} Q) (M : QLO.{u} I) (M' : QLO.{u} J)
    (hM : Cls α β M.carrier)
    (hU : ∀ N : QLO.{u} J, Cls γ δ N.carrier → QLO.LEmb (fun i j ↦ Θ' i ≤ Θ' j) N M')
    (hΘ : ∀ i, ∃ j, Θ i ≤ Θ' j) :
    QLO.sum M.carrier (fun y ↦ Θ (M.lab y)) ≤ QLO.sum M'.carrier (fun y ↦ Θ' (M'.lab y)) := by
  choose σ hσ using hΘ
  obtain ⟨g, hg⟩ := hU (M.relabel σ) (hM.mono hαγ hβδ)
  exact QLO.sum_le_sum g _ _ (fun y ↦ (hσ (M.lab y)).trans (hg y))

end PaperLib.Order.Laver
