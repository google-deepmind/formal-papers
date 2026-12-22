/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Embeddability
public import PaperLib.Order.LinearOrder.BakerGame.SigmaWellOrdered
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Push

/-!
# σ-scattered sums of σ-scattered linear orders

A linear order is *σ-scattered* (`PaperLib.Order.IsSigmaScattered`) if it is a countable union
of scattered subsets (`PaperLib.Order.IsScattered`). The basic closure properties of these two
library notions (subsets, embeddings, reversal, well-orders, countable orders, scattered sums of
scattered orders) are already available in `PaperLib.Order.LinearOrder.Scattered.Basic` and
`PaperLib.Order.LinearOrder.BakerGame.SigmaWellOrdered`. This module adds the closure property
used in Laver's proof of Fraïssé's conjecture that is not covered there: a σ-scattered sum of
σ-scattered orders is σ-scattered. The proof uses the core of Laver 1971, 3.2(i): a copy of `ℚ`
inside an indexed sum yields a copy of `ℚ` among the indices used or inside one block.

## Main declarations

- `PaperLib.Order.IsSigmaScattered.sigmaLex`: a σ-scattered sum of σ-scattered orders is
  σ-scattered.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press,
  New York, 1982.
-/

public section

universe u v

namespace PaperLib.Order.Laver

section

variable {α : Type u} [LinearOrder α]

private theorem emb_of_subset {s t : Set α} (h : s ⊆ t) : Emb s t :=
  Emb.ofStrictMono (Set.inclusion h) (fun _ _ hab ↦ hab)

/-- A scattered order admits no embedding of `ℚ`. -/
private theorem not_emb_rat (h : IsScattered α) : ¬ Emb ℚ α := fun ⟨f⟩ ↦
  (isScattered_iff.1 h).false f

private theorem sigma_mk_lt_mk {I : Type u} [LinearOrder I] {A : I → Type v}
    [∀ i, LinearOrder (A i)] {i : I} {a b : A i}
    (h : (toLex (⟨i, a⟩ : Σ i, A i)) < toLex ⟨i, b⟩) : a < b := by
  rcases Sigma.Lex.lt_def.1 h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · exact h

/-- Core of Laver 3.2(i): a copy of `ℚ` inside an indexed sum yields a copy of `ℚ` either
among the indices used or inside a single block. -/
private theorem rat_in_sigma {I : Type u} [LinearOrder I] {A : I → Type v}
    [∀ i, LinearOrder (A i)] (f : ℚ ↪o Σₗ i, A i) :
    Emb ℚ (Set.range (fun q ↦ (f q).1)) ∨
      ∃ i, Emb ℚ {a : A i | toLex (⟨i, a⟩ : Σ i, A i) ∈ Set.range f} := by
  set p : ℚ → I := fun q ↦ (f q).1 with hp
  have hmono : Monotone p := by
    intro q q' hqq'
    rcases Sigma.Lex.le_def.1 (f.monotone hqq') with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  by_cases hinj : Function.Injective p
  · left
    have hsm : StrictMono p := hmono.strictMono_of_injective hinj
    exact Emb.ofStrictMono (fun q ↦ ⟨p q, q, rfl⟩) (fun _ _ h ↦ hsm h)
  · right
    obtain ⟨q₁, q₂, heq, hne⟩ : ∃ q₁ q₂, p q₁ = p q₂ ∧ q₁ ≠ q₂ := by
      by_contra hc
      push Not at hc
      exact hinj fun a b h ↦ by_contra fun hab ↦ hab (hc a b h)
    wlog hlt : q₁ < q₂ generalizing q₁ q₂
    · exact this q₂ q₁ heq.symm hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
    refine ⟨p q₁, ?_⟩
    have hfib : ∀ q : Set.Ioo q₁ q₂, ∃ a : A (p q₁), f q = toLex (⟨p q₁, a⟩ : Σ i, A i) := by
      intro q
      have h1 : p q = p q₁ := le_antisymm (heq ▸ hmono q.property.2.le) (hmono q.property.1.le)
      simp only [hp] at h1
      revert h1
      generalize f q = x
      intro h1
      obtain ⟨j, b⟩ := x
      simp only at h1
      subst h1
      exact ⟨b, rfl⟩
    choose g hg using hfib
    have : Nontrivial (Set.Ioo q₁ q₂) := by
      obtain ⟨m, hm1, hm2⟩ := exists_between hlt
      obtain ⟨m', hm1', hm2'⟩ := exists_between hm2
      exact ⟨⟨⟨m, hm1, hm2⟩, ⟨m', hm1.trans hm1', hm2'⟩, fun h ↦ (ne_of_lt hm1')
        (congrArg Subtype.val h)⟩⟩
    have e1 : Emb ℚ (Set.Ioo q₁ q₂) := Order.embedding_from_countable_to_dense ℚ _
    refine e1.trans (Emb.ofStrictMono (fun q ↦ ⟨g q, q, hg q⟩) ?_)
    intro x y hxy
    have : f x < f y := f.strictMono hxy
    rw [hg x, hg y] at this
    exact sigma_mk_lt_mk (A := A) this

end

end PaperLib.Order.Laver

namespace PaperLib.Order

open Laver

/-- A σ-scattered sum of σ-scattered orders is σ-scattered. -/
theorem IsSigmaScattered.sigmaLex {I : Type u} [LinearOrder I]
    {A : I → Type v} [∀ i, LinearOrder (A i)] (hI : IsSigmaScattered I)
    (hA : ∀ i, IsSigmaScattered (A i)) : IsSigmaScattered (Σₗ i, A i) := by
  obtain ⟨M, hM, hMs⟩ := hI
  choose N hN hNs using hA
  let P : ℕ → ℕ → Set (Σₗ i, A i) := fun n k ↦ {x | x.1 ∈ M n ∧ x.2 ∈ N x.1 k}
  refine ⟨fun m ↦ P m.unpair.1 m.unpair.2, ?_, fun m ↦ ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have h1 : x.1 ∈ ⋃ n, M n := hM ▸ Set.mem_univ _
    have h2 : x.2 ∈ ⋃ k, N x.1 k := (hN x.1) ▸ Set.mem_univ _
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h1
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h2
    exact ⟨Nat.pair n k, by simpa [P] using ⟨hn, hk⟩⟩
  · refine isScattered_iff.2 ⟨fun f ↦ ?_⟩
    set n := m.unpair.1
    set k := m.unpair.2
    let g : ℚ ↪o Σₗ i, A i := f.trans (OrderEmbedding.subtype _)
    have hg : ∀ q, g q ∈ P n k := fun q ↦ (f q).property
    rcases rat_in_sigma g with h | ⟨i, h⟩
    · refine not_emb_rat (hMs n) (h.trans (emb_of_subset ?_))
      rintro _ ⟨q, rfl⟩
      exact (hg q).1
    · refine not_emb_rat (hNs i k) (h.trans (emb_of_subset ?_))
      rintro a ⟨q, hq⟩
      have := (hg q).2
      rw [hq] at this
      exact this

end PaperLib.Order
