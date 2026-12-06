/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order

/-!
# Embeddability of linear orders

The embeddability quasi-order on linear orders: `α` embeds into `β` when there is an order
embedding `α ↪o β`. This module collects the basic API used in the proof of Laver's theorem
(Fraïssé's conjecture): composition, reversal, functoriality of ordered sums `α ⊕ₗ β` and of
indexed lexicographic sums `Σₗ i, A i`.

`PaperLib.Order.Laver.Emb α β` is a proof-internal abbreviation for `Nonempty (α ↪o β)`; the
headline results of `PaperLib.Order.LinearOrder.Laver.Theorem` are stated with
`Nonempty (α ↪o β)` directly. Scatteredness uses the library carrier
`PaperLib.Order.IsScattered`.

## Main declarations

- `PaperLib.Order.Laver.Emb`: `α` order-embeds into `β`.
- `PaperLib.Order.Laver.emb_dual_right`, `PaperLib.Order.Laver.emb_dual_left`: moving a
  reversal across embeddability.
- `PaperLib.Order.Laver.sumLexMapEmb`, `PaperLib.Order.Laver.sigmaLexMapEmb`: functoriality
  of ordered sums and indexed lexicographic sums.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press,
  New York, 1982.
-/

public section

universe u v w x

namespace PaperLib.Order.Laver

open Sum OrderDual

/-! ## Embeddability -/

/-- `α` embeds (as a linear order) into `β`: an abbreviation for `Nonempty (α ↪o β)` used
throughout the proof of Laver's theorem. -/
@[expose] def Emb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Nonempty (α ↪o β)

section Emb

variable {α : Type u} {β : Type v} {γ : Type w}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- An order isomorphism yields embeddability. -/
theorem Emb.ofIso (e : α ≃o β) : Emb α β := ⟨e.toOrderEmbedding⟩

/-- Embeddability is transitive. -/
theorem Emb.trans (h₁ : Emb α β) (h₂ : Emb β γ) : Emb α γ :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨f.trans g⟩

/-- A strictly monotone map yields embeddability. -/
theorem Emb.ofStrictMono (f : α → β) (hf : StrictMono f) : Emb α β :=
  ⟨OrderEmbedding.ofStrictMono f hf⟩

/-- The empty order embeds into every linear order. -/
theorem Emb.of_isEmpty [IsEmpty α] : Emb α β :=
  ⟨OrderEmbedding.ofStrictMono (fun a ↦ isEmptyElim a) (fun a ↦ isEmptyElim a)⟩

end Emb

/-! ## Reversal -/

section Dual

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

/-- Embeddability is preserved by reversing both orders. -/
theorem Emb.dual (h : Emb α β) : Emb αᵒᵈ βᵒᵈ := let ⟨f⟩ := h; ⟨f.dual⟩

/-- Embeddability is invariant under reversing both orders. -/
theorem emb_dual_iff : Emb αᵒᵈ βᵒᵈ ↔ Emb α β :=
  ⟨fun h ↦ h.dual, fun h ↦ h.dual⟩

/-- Moving a reversal across `Emb`. -/
theorem emb_dual_right : Emb α βᵒᵈ ↔ Emb αᵒᵈ β :=
  ⟨fun ⟨f⟩ ↦ ⟨f.dual⟩, fun ⟨f⟩ ↦ ⟨f.dual⟩⟩

/-- Moving a reversal across `Emb` (left form). -/
theorem emb_dual_left : Emb αᵒᵈ β ↔ Emb α βᵒᵈ := emb_dual_right.symm

end Dual

/-! ## Ordered sums -/

section Sum

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- Right summand inclusion `β ↪o α ⊕ₗ β`. -/
@[expose] def inrEmb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : β ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun b ↦ toLex (inr b)) Lex.inr_strictMono

/-- Functoriality of `⊕ₗ` with respect to order embeddings. -/
@[expose] def sumLexMapEmb (f : α ↪o γ) (g : β ↪o δ) : α ⊕ₗ β ↪o γ ⊕ₗ δ :=
  OrderEmbedding.ofStrictMono (fun x ↦ toLex (Sum.map f g (ofLex x))) <| by
    rintro (a | b) (a' | b') h
    · exact Lex.inl_strictMono (f.strictMono (Lex.inl_lt_inl_iff.1 h))
    · exact Lex.inl_lt_inr _ _
    · exact absurd h Lex.not_inr_lt_inl
    · exact Lex.inr_strictMono (g.strictMono (Lex.inr_lt_inr_iff.1 h))

end Sum

/-! ## Indexed lexicographic sums -/

section Sigma

variable {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]

/-- Inclusion of the block `A i` into `Σₗ i, A i`. -/
@[expose] def blockEmb (A : I → Type w) [∀ i, LinearOrder (A i)] (i : I) : A i ↪o Σₗ i, A i :=
  OrderEmbedding.ofStrictMono (fun a ↦ toLex (⟨i, a⟩ : Σ i, A i)) fun _ _ h ↦
    Sigma.Lex.right _ _ h

/-- General map of indexed sums: an embedding of index sets together with
blockwise embeddings `A i ↪o B (f i)`. -/
@[expose] def sigmaLexMapEmb {A : I → Type w} {B : J → Type x} [∀ i, LinearOrder (A i)]
    [∀ j, LinearOrder (B j)] (f : I ↪o J) (g : ∀ i, A i ↪o B (f i)) :
    (Σₗ i, A i) ↪o Σₗ j, B j :=
  OrderEmbedding.ofStrictMono
    (fun x ↦ toLex (⟨f (ofLex x).1, g (ofLex x).1 (ofLex x).2⟩ : Σ j, B j)) <| by
    rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Sigma.Lex.left _ _ (f.strictMono h)
    · exact Sigma.Lex.right _ _ ((g i).strictMono h)

variable {A : I → Type w} [∀ i, LinearOrder (A i)]

/-- Each block embeds into the indexed sum. -/
theorem emb_block (i : I) : Emb (A i) (Σₗ i, A i) := ⟨blockEmb A i⟩

end Sigma

end PaperLib.Order.Laver
