/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.FinSum
public import PaperLib.Order.LinearOrder.Laver.Codes.BQO
public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Trees

/-!
# Laver's theorem and Fraïssé's conjecture

This module proves Laver's theorem (Laver 1971, Theorem 4.8): if `Q` is a better-quasi-order,
then the class of `Q`-labelled σ-scattered linear orders is better-quasi-ordered under labelled
embeddability. Consequently the σ-scattered linear orders, and in particular the scattered and
the countable linear orders, are better-quasi-ordered under embeddability (Laver's
Corollary 4.9), which proves Fraïssé's conjecture that the countable linear orders are
well-quasi-ordered under embeddability.

By Laver's Theorem 4.7 (`finSumK_of_sigmaScattered`) every such labelled order is equivalent to
the sum of a finite list of realized codes. Realized codes form a better-quasi-order (Laver's
Corollary 4.4, `rcode_bqo`), hence so do finite lists of them under the Higman order
(`bqo_list`), and the Higman order on lists maps to embeddability of the sums (`RCode.real_mono`,
`lsum_le_lsum`).

The headline results in namespace `PaperLib.Order` are stated with the library notions
`Descriptive.IsBetterQuasiOrder`, `PaperLib.Order.IsSigmaScattered`,
`PaperLib.Order.IsScattered`, Mathlib's `LinOrd`, order embeddings `↪o` and
`WellQuasiOrdered`. The labelled form uses the internal type `PaperLib.Order.Laver.QLO Q` of
`Q`-labelled linear orders.

## Main declarations

- `PaperLib.Order.isBetterQuasiOrder_labelled_sigmaScattered`: Laver's theorem for labelled
  σ-scattered orders.
- `PaperLib.Order.isBetterQuasiOrder_sigmaScattered_embedding`,
  `PaperLib.Order.isBetterQuasiOrder_scattered_embedding`: σ-scattered (resp. scattered) linear
  orders form a better-quasi-order under embeddability.
- `PaperLib.Order.wellQuasiOrdered_countable_embedding`, `PaperLib.Order.fraisse_conjecture`:
  Fraïssé's conjecture.
- `PaperLib.Order.nonempty_sigmaScattered_linOrd`: the class is nonempty.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- C. St. J. A. Nash-Williams, *On well-quasi-ordering transfinite sequences*, Proc. Cambridge
  Philos. Soc. 61 (1965), 33–39, DOI: 10.1017/S0305004100038603.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open BQO Cardinal QLO

/-- Transport `SublistForall₂ (≤)` along `RCode.real`. -/
private theorem sublistForall₂_map_real {Q : Type w} [Preorder Q] {l l' : List (RCode.{u} Q)}
    (h : List.SublistForall₂ (· ≤ ·) l l') :
    List.SublistForall₂ (· ≤ ·) (l.map RCode.real) (l'.map RCode.real) := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (RCode.real_mono hab) ih
  | cons_right _ ih => exact .cons_right ih

/-- Laver Thm 4.8 for labels in the universe `Type (max (u + 1) w)`. -/
private theorem laver_core {Q : Type (max (u + 1) w)} [Preorder Q] (hQ : BetterQuasiOrderedLE Q) :
    BetterQuasiOrderedLE {Φ : QLO.{u} Q // IsSigmaScattered Φ.carrier} := by
  have hfs : ∀ Φ : {Φ : QLO.{u} Q // IsSigmaScattered Φ.carrier}, FinSumK Φ.val := fun Φ ↦
    finSumK_of_sigmaScattered.{u, w} (fun hR ↦ rcode_bqo hR) hQ Φ.val Φ.property
  choose lst hlst using hfs
  refine IsBQO.of_reflect lst (fun Φ Ψ h ↦ ?_) (bqo_list (rcode_bqo hQ))
  have hm : List.SublistForall₂ (· ≤ ·) ((lst Φ).map RCode.real) ((lst Ψ).map RCode.real) :=
    sublistForall₂_map_real h
  change Φ.val ≤ Ψ.val
  exact le_trans (hlst Φ).1 (le_trans (lsum_le_lsum hm) (hlst Ψ).2)

/-- Laver's theorem in the internal carriers: labels in an arbitrary universe. -/
private theorem laver {Q : Type v} [Preorder Q] (hQ : BetterQuasiOrderedLE Q) :
    BetterQuasiOrderedLE {Φ : QLO.{u} Q // IsSigmaScattered Φ.carrier} :=
  IsBQO.of_reflect
    (fun Φ ↦ (⟨Φ.val.relabel ULift.up, Φ.property⟩ :
      {Φ : QLO.{u} (ULift.{max (u + 1) v} Q) // IsSigmaScattered Φ.carrier}))
    (fun _ _ h ↦ relabel_le_relabel (fun _ _ hab ↦ hab) h)
    (laver_core.{u, v} (BetterQuasiOrderedLE.ulift hQ))

/-- Unlabelled σ-scattered orders, in the internal carriers. -/
private theorem sigmaScattered_bqo :
    IsBQO (fun A B : {L : LinOrd.{u} // IsSigmaScattered L} ↦ Emb A.val B.val) :=
  IsBQO.of_reflect
    (fun A ↦ (⟨QLO.ofLO.{u} A.val (fun _ ↦ PUnit.unit.{1}), A.property⟩ :
      {Φ : QLO.{u} PUnit.{1} // IsSigmaScattered Φ.carrier}))
    (fun _ _ h ↦ emb_of_le _ _ h)
    (laver.{u, 0} (bqo_of_wellFoundedLT PUnit.{1}))

end PaperLib.Order.Laver

/-! ### The headline results, stated with the library notions

The headline results are placed directly in the namespace `PaperLib.Order`, next to the
library notions `PaperLib.Order.IsScattered` and `PaperLib.Order.IsSigmaScattered` they are
stated with. -/

namespace PaperLib.Order

open _root_.Descriptive Laver BQO

/-- The relation "is labelled-embeddable into" on `Q`-labelled linear orders is transitive. -/
private theorem isTrans_subtype_le {Q : Type v} [Preorder Q] (p : QLO.{u} Q → Prop) :
    IsTrans {Φ : QLO.{u} Q // p Φ} (fun Φ Ψ ↦ Φ.val ≤ Ψ.val) :=
  ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂⟩

/-- Embeddability of linear orders is transitive. -/
private theorem isTrans_subtype_embedding (p : LinOrd.{u} → Prop) :
    IsTrans {L : LinOrd.{u} // p L} (fun A B ↦ Nonempty (A.val ↪o B.val)) :=
  ⟨fun _ _ _ ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

/-- **Laver's theorem** (Laver 1971, Theorem 4.8), labelled form: if `Q` is a better-quasi-order,
then the `Q`-labelled σ-scattered linear orders form a better-quasi-order under labelled
embeddability.

A `Q`-labelled linear order is an element of `PaperLib.Order.Laver.QLO Q`: a linear order
`Φ.carrier : Type u` together with a labelling `Φ.lab : Φ.carrier → Q`. For two of them,
`Φ ≤ Ψ` means that there is an order embedding `f : Φ.carrier ↪o Ψ.carrier` with
`Φ.lab x ≤ Ψ.lab (f x)` for every `x`. -/
theorem isBetterQuasiOrder_labelled_sigmaScattered {Q : Type v} [Preorder Q]
    (hQ : IsBetterQuasiOrder (A := Q) (· ≤ ·)) :
    IsBetterQuasiOrder
      (fun Φ Ψ : {Φ : QLO.{u} Q // IsSigmaScattered Φ.carrier} ↦ Φ.val ≤ Ψ.val) := by
  have : IsTrans {Φ : QLO.{u} Q // IsSigmaScattered Φ.carrier} (fun Φ Ψ ↦ Φ.val ≤ Ψ.val) :=
    isTrans_subtype_le _
  rw [← isBQO_iff_isBetterQuasiOrder]
  exact laver ((betterQuasiOrderedLE_iff_isBetterQuasiOrder Q).2 hQ)

/-- **Laver's theorem** (Laver 1971, Corollary 4.9): the σ-scattered linear orders form a
better-quasi-order under embeddability. -/
theorem isBetterQuasiOrder_sigmaScattered_embedding :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsSigmaScattered L} ↦ Nonempty (A.val ↪o B.val)) := by
  have := isTrans_subtype_embedding (fun L ↦ IsSigmaScattered L)
  rw [← isBQO_iff_isBetterQuasiOrder]
  exact sigmaScattered_bqo

/-- **Laver's theorem** for scattered orders: the scattered linear orders form a
better-quasi-order under embeddability. -/
theorem isBetterQuasiOrder_scattered_embedding :
    IsBetterQuasiOrder
      (fun A B : {L : LinOrd.{u} // IsScattered L} ↦ Nonempty (A.val ↪o B.val)) := by
  have := isTrans_subtype_embedding (fun L ↦ IsScattered L)
  rw [← isBQO_iff_isBetterQuasiOrder]
  exact IsBQO.of_reflect (fun A ↦ ⟨A.val, @IsSigmaScattered.of_isScattered A.val _ A.property⟩)
    (fun _ _ h ↦ h) sigmaScattered_bqo

/-- Every countable linear order is σ-scattered. In particular `ℚ`, which is not scattered
(`PaperLib.Order.not_isScattered_rat`), is σ-scattered, so the class in
`isBetterQuasiOrder_sigmaScattered_embedding` strictly contains the scattered orders. -/
theorem isSigmaScattered_of_countable (L : Type u) [LinearOrder L] [Countable L] :
    IsSigmaScattered L :=
  .of_isSigmaWellOrdered (.of_countable L)

/-- **Fraïssé's conjecture** (proved by Laver 1971): the countable linear orders are
well-quasi-ordered under embeddability. -/
theorem wellQuasiOrdered_countable_embedding :
    WellQuasiOrdered (fun A B : {L : LinOrd.{u} // Countable L} ↦ Nonempty (A.val ↪o B.val)) :=
  fun f ↦ isBetterQuasiOrder_sigmaScattered_embedding.exists_lt
    (fun n ↦ ⟨(f n).val, @isSigmaScattered_of_countable (f n).val _ (f n).property⟩)

/-- **Fraïssé's conjecture** (proved by Laver 1971), sequence form: in every sequence of countable
linear orders, some term embeds into a later term. -/
theorem fraisse_conjecture (L : ℕ → Type u) [∀ n, LinearOrder (L n)] [∀ n, Countable (L n)] :
    ∃ i j, i < j ∧ Nonempty (L i ↪o L j) :=
  wellQuasiOrdered_countable_embedding
    (fun n ↦ ⟨LinOrd.of (L n), inferInstanceAs (Countable (L n))⟩)

/-- Non-vacuity of the headline theorems: the class of σ-scattered linear orders in `Type u`
contains (a lift of) `ℚ`. -/
theorem nonempty_sigmaScattered_linOrd : Nonempty {L : LinOrd.{u} // IsSigmaScattered L} :=
  ⟨⟨LinOrd.of (ULift.{u} ℚ), isSigmaScattered_of_countable _⟩⟩

end PaperLib.Order
