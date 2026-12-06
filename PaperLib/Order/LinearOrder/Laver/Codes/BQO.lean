/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Codes.Embed
public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Trees

/-!
# Laver's class `𝒦(Q)` is better-quasi-ordered

Laver's Corollary 4.4: if `Q` is a better-quasi-order, then so is `𝒦(Q)` under embeddability.
The tags form a bqo (they reflect into `Cardinal ⊕ (Cardinal ⊕ (Cardinal × Cardinal))`), so codes
form a bqo by Nash-Williams' theorem on well-founded labelled trees (`WTree.bqo`), realized codes
form a bqo as a subtype, and `𝒦(Q)` itself is a bqo because codes embed like their realizers
(Laver's Theorem 4.3, `realizes_mono`).

## Main declarations

- `PaperLib.Order.Laver.Tag.bqo`, `PaperLib.Order.Laver.code_bqo`,
  `PaperLib.Order.Laver.rcode_bqo`.
- `PaperLib.Order.Laver.inK_bqo`: Laver's Corollary 4.4.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- C. St. J. A. Nash-Williams, *On well-quasi-ordering infinite trees*, Proc. Cambridge
  Philos. Soc. 61 (1965), 697–720.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open BQO Cardinal

/-- The node tags of codes form a better-quasi-order. -/
theorem Tag.bqo : BetterQuasiOrderedLE Tag.{u} := by
  let σ : Tag.{u} → Cardinal.{u} ⊕ (Cardinal.{u} ⊕ (Cardinal.{u} × Cardinal.{u})) := fun t ↦
    match t with
    | .a κ => .inl κ
    | .b κ => .inr (.inl κ)
    | .c α β => .inr (.inr (α, β))
  refine IsBQO.of_reflect σ ?_
    (BetterQuasiOrderedLE.sum bqo_cardinal
      (BetterQuasiOrderedLE.sum bqo_cardinal
        (BetterQuasiOrderedLE.prod bqo_cardinal bqo_cardinal)))
  intro x y h
  cases x <;> cases y <;>
    simp only [σ, Sum.inl_le_inl_iff, Sum.inr_le_inr_iff, Sum.not_inl_le_inr, Sum.not_inr_le_inl,
      Prod.mk_le_mk] at h
  · exact .a h
  · exact .b h
  · exact .c h.1 h.2

/-- If `Q` is a better-quasi-order, then so are the codes over `Q`. -/
theorem code_bqo {Q : Type w} [Preorder Q] (hQ : BetterQuasiOrderedLE Q) :
    BetterQuasiOrderedLE (Code.{u} Q) :=
  WTree.bqo (BetterQuasiOrderedLE.sum hQ Tag.bqo)

/-- If `Q` is a better-quasi-order, then so are the realized codes over `Q`. -/
theorem rcode_bqo {Q : Type w} [Preorder Q] (hQ : BetterQuasiOrderedLE Q) :
    BetterQuasiOrderedLE (RCode.{u} Q) :=
  (code_bqo hQ).subtype _

/-- Laver's Corollary 4.4: if `Q` is a better-quasi-order, then so is Laver's class `𝒦(Q)` of
`Q`-labelled linear orders under embeddability. -/
theorem inK_bqo {Q : Type w} [Preorder Q] (hQ : BetterQuasiOrderedLE Q) :
    BetterQuasiOrderedLE {Φ : QLO.{u} Q // InK Φ} :=
  IsBQO.of_reflect (r := ((· ≤ ·) : RCode.{u} Q → RCode.{u} Q → Prop))
    (fun Φ ↦ ⟨Φ.property.choose, Φ.val, Φ.property.choose_spec⟩)
    (fun Φ Ψ h ↦ realizes_mono h Φ.property.choose_spec Ψ.property.choose_spec) (rcode_bqo hQ)

/-- If `Q` is a better-quasi-order, then the realized codes over `Q` are well-quasi-ordered. -/
theorem rcode_wqo {Q : Type w} [Preorder Q] (hQ : BetterQuasiOrderedLE Q) :
    WellQuasiOrdered (α := RCode.{u} Q) (· ≤ ·) :=
  (rcode_bqo hQ).wellQuasiOrdered

end PaperLib.Order.Laver
