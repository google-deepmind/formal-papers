/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Codes.Defs
import PaperLib.Order.LinearOrder.Laver.Codes.Unbounded
import PaperLib.Order.LinearOrder.Laver.Codes.Shuffle

/-!
# Codes embed like their realizers

Laver's Theorem 4.3: if `Φ, Ψ ∈ 𝒦(Q)` and `T(Φ) ≤_m T(Ψ)`, then `Φ ≤ Ψ`. Here: if `T ≤ T'` as
well-founded trees and `T`, `T'` are realized by `Φ`, `Ψ`, then `Φ ≤ Ψ` (`realizes_mono`).
Consequently a code determines its realizer up to mutual embeddability (`realizes_lequiv`), and
the chosen realizer `RCode.real` is monotone.

The proof is by induction on the derivation of `T ≤ T'`: the leaf case is monotonicity of the
one-point orders, the descent case uses `child_le_of_realizes`, and the root cases are Laver's
Lemma 4.1 (`unbounded_sum_le`, `unbounded_sum_le_dual`) and Lemma 4.2 (`shuffle_le`).

We also define the duality on codes (swap `a κ ↔ b κ`, `c α β ↦ c β α`), which realizes the
reversed labelled order (`realizes_dual`).

## Main declarations

- `PaperLib.Order.Laver.realizes_mono`: Laver's Theorem 4.3.
- `PaperLib.Order.Laver.realizes_lequiv`, `PaperLib.Order.Laver.RCode.real_mono`.
- `PaperLib.Order.Laver.Code.dual`, `PaperLib.Order.Laver.realizes_dual`,
  `PaperLib.Order.Laver.FinSumK.dual`.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open BQO


open Cardinal QLO

variable {Q : Type w} [Preorder Q]

/-- The children's realizers chosen inside a node embed into the node's realizer.
Stated for the internal witnesses, to avoid a circularity with `realizes_lequiv`. -/
theorem child_le_of_realizes {t : Tag.{u}} {I : Type u} {T : I → Code.{u} Q} {Φ : QLO.{u} Q}
    (hΦ : Realizes (.node t I T) Φ) :
    ∃ Θ : I → QLO.{u} Q, (∀ i, Realizes (T i) (Θ i)) ∧ ∀ i, Θ i ≤ Φ := by
  cases t with
  | a κ =>
    obtain ⟨-, Θ, hΘ, e, hs, -, hΦ⟩ := hΦ
    refine ⟨Θ, hΘ, fun i ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hs i
    exact (le_sum (fun x ↦ Θ (e x)) x).trans hΦ.2
  | b κ =>
    obtain ⟨-, Θ, hΘ, e, hs, -, hΦ⟩ := hΦ
    refine ⟨Θ, hΘ, fun i ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hs i
    exact (le_sum (fun x ↦ Θ (e x)) x).trans hΦ.2
  | c α β =>
    obtain ⟨hα, hβ, Θ, hΘ, M, -, hΦ, hU⟩ := hΦ
    refine ⟨Θ, hΘ, fun i ↦ ?_⟩
    have : Finite (pt.{u} i).carrier := inferInstanceAs (Finite PUnit)
    obtain ⟨f, hf⟩ := hU (pt.{u} i) (cls_of_finite hα.le hβ.le)
    exact (hf PUnit.unit).trans
      ((le_sum (fun y ↦ Θ (M.lab y)) (f PUnit.unit)).trans hΦ.2)

/-- Laver's Theorem 4.3: codes embed like their realizers. If `T ≤ T'`, `T` realizes `Φ` and
`T'` realizes `Ψ`, then `Φ ≤ Ψ`. -/
theorem realizes_mono {T T' : Code.{u} Q} (h : T ≤ T') {Φ Ψ : QLO.{u} Q}
    (hΦ : Realizes T Φ) (hΨ : Realizes T' Ψ) : Φ ≤ Ψ := by
  change WTree.Le T T' at h
  induction h generalizing Φ Ψ with
  | leaf hab =>
    have hΦ' : LEquiv Φ (pt _) := hΦ
    have hΨ' : LEquiv Ψ (pt _) := hΨ
    exact hΦ'.1.trans ((pt_le_pt_iff.2 hab).trans hΨ'.2)
  | desc i _ ih =>
    obtain ⟨Θ, hΘ, hle⟩ := child_le_of_realizes hΨ
    exact (ih hΦ (hΘ i)).trans (hle i)
  | root φ ht _ ih =>
    rw [Tag.le_def] at ht
    cases ht with
    | a hκ =>
      obtain ⟨hκr, Θ, hΘ, e, -, -, hΦ⟩ := hΦ
      obtain ⟨hκr', Θ', hΘ', e', hs', hu', hΨ⟩ := hΨ
      refine hΦ.1.trans ((unbounded_sum_le hκr hκr' hκ _ _ hu' (fun x ↦ ?_)).trans hΨ.2)
      obtain ⟨y, hy⟩ := hs' (φ (e x))
      exact ⟨y, ih (e x) (hΘ _) (hy ▸ hΘ' _)⟩
    | b hκ =>
      obtain ⟨hκr, Θ, hΘ, e, -, -, hΦ⟩ := hΦ
      obtain ⟨hκr', Θ', hΘ', e', hs', hu', hΨ⟩ := hΨ
      refine hΦ.1.trans ((unbounded_sum_le_dual hκr hκr' hκ _ _ hu' (fun x ↦ ?_)).trans hΨ.2)
      obtain ⟨y, hy⟩ := hs' (φ (e x))
      exact ⟨y, ih (e x) (hΘ _) (hy ▸ hΘ' _)⟩
    | c hα hβ =>
      obtain ⟨-, -, Θ, hΘ, M, hM, hΦ, -⟩ := hΦ
      obtain ⟨-, -, Θ', hΘ', M', -, hΨ, hU'⟩ := hΨ
      exact hΦ.1.trans ((shuffle_le hα hβ Θ Θ' M M' hM hU'
        (fun i ↦ ⟨φ i, ih i (hΘ i) (hΘ' (φ i))⟩)).trans hΨ.2)

/-- A code determines its realizer up to mutual embeddability. -/
theorem realizes_lequiv {T : Code.{u} Q} {Φ Ψ : QLO.{u} Q} (hΦ : Realizes T Φ)
    (hΨ : Realizes T Ψ) : QLO.LEquiv Φ Ψ :=
  ⟨realizes_mono le_rfl hΦ hΨ, realizes_mono le_rfl hΨ hΦ⟩

/-- Realized codes are preordered as codes. -/
instance instPreorderRCode : Preorder (RCode.{u} Q) := Subtype.preorder _

/-- The chosen realizer of realized codes is monotone. -/
theorem RCode.real_mono {T T' : RCode.{u} Q} (h : T ≤ T') : T.real ≤ T'.real :=
  realizes_mono h T.realizes T'.realizes

/-! ## Duality -/

/-- Duality on tags: `a κ ↔ b κ`, `c α β ↦ c β α`. -/
@[expose] def Tag.dual : Tag.{u} → Tag.{u}
  | .a κ => .b κ
  | .b κ => .a κ
  | .c α β => .c β α

/-- Duality on codes: `Tag.dual` at every node, recursively. -/
@[expose] def Code.dual : Code.{u} Q → Code.{u} Q
  | .leaf q => .leaf q
  | .node t I T => .node t.dual I (fun i ↦ Code.dual (T i))

private theorem lequiv_dual {Φ Ψ : QLO.{u} Q} (h : LEquiv Φ Ψ) :
    LEquiv (QLO.dual Φ) (QLO.dual Ψ) :=
  ⟨dual_le_dual_iff.2 h.1, dual_le_dual_iff.2 h.2⟩

/-- The dual code realizes the reversed labelled order. -/
theorem realizes_dual {T : Code.{u} Q} {Φ : QLO.{u} Q} (h : Realizes T Φ) :
    Realizes T.dual (QLO.dual Φ) := by
  induction T generalizing Φ with
  | leaf q =>
    have h' : LEquiv Φ (pt q) := h
    change LEquiv (QLO.dual Φ) (pt q)
    refine (lequiv_dual h').trans ?_
    have hs : ∀ (a b : PUnit.{u + 1}), a < b → False := fun a b h ↦ by
      rw [show a = b from Subsingleton.elim a b] at h; exact lt_irrefl _ h
    exact ⟨⟨OrderEmbedding.ofStrictMono (α := (QLO.dual (pt.{u} q)).carrier)
        (β := (pt.{u} q).carrier) (fun _ ↦ PUnit.unit)
        (fun x y h ↦ (hs (OrderDual.ofDual y) (OrderDual.ofDual x) h).elim), fun _ ↦ le_rfl⟩,
      ⟨OrderEmbedding.ofStrictMono (α := (pt.{u} q).carrier) (β := (QLO.dual (pt.{u} q)).carrier)
        (fun _ ↦ OrderDual.toDual PUnit.unit) (fun x y h ↦ (hs x y h).elim), fun _ ↦ le_rfl⟩⟩
  | node t I T ih =>
    cases t with
    | a κ =>
      obtain ⟨hκ, Θ, hΘ, e, hs, hu, hΦ⟩ := h
      refine ⟨hκ, fun i ↦ QLO.dual (Θ i), fun i ↦ ih i (hΘ i),
        fun x ↦ e (OrderDual.ofDual x), ?_, ?_, ?_⟩
      · intro i
        obtain ⟨x, hx⟩ := hs i
        exact ⟨OrderDual.toDual x, hx⟩
      · intro x x₀
        obtain ⟨y, hy, hle⟩ := hu (OrderDual.ofDual x) (OrderDual.ofDual x₀)
        exact ⟨OrderDual.toDual y, hy, dual_le_dual_iff.2 hle⟩
      · exact (lequiv_dual hΦ).trans (dual_sum _).lequiv
    | b κ =>
      obtain ⟨hκ, Θ, hΘ, e, hs, hu, hΦ⟩ := h
      refine ⟨hκ, fun i ↦ QLO.dual (Θ i), fun i ↦ ih i (hΘ i),
        fun x ↦ e (OrderDual.toDual x), ?_, ?_, ?_⟩
      · intro i
        obtain ⟨x, hx⟩ := hs i
        exact ⟨OrderDual.ofDual x, hx⟩
      · intro x x₀
        obtain ⟨y, hy, hle⟩ := hu (OrderDual.toDual x) (OrderDual.toDual x₀)
        exact ⟨OrderDual.ofDual y, hy, dual_le_dual_iff.2 hle⟩
      · refine (lequiv_dual hΦ).trans ((dual_sum _).lequiv.trans ?_)
        exact (sum_reindex (OrderIso.dualDual _) _).symm.lequiv
    | c α β =>
      obtain ⟨hα, hβ, Θ, hΘ, M, hM, hΦ, hU⟩ := h
      refine ⟨hβ, hα, fun i ↦ QLO.dual (Θ i), fun i ↦ ih i (hΘ i), QLO.dual M, hM.dual,
        (lequiv_dual hΦ).trans (dual_sum _).lequiv, ?_⟩
      intro N hN
      obtain ⟨f, hf⟩ := hU (QLO.dual N) hN.dual
      refine ⟨OrderEmbedding.ofStrictMono
        (fun x ↦ OrderDual.toDual (f (OrderDual.toDual x))) ?_, fun x ↦ ?_⟩
      · intro x y hxy
        exact f.strictMono (show OrderDual.toDual y < OrderDual.toDual x from hxy)
      · exact dual_le_dual_iff.2 (hf (OrderDual.toDual x))

/-- Finite sums of members of `𝒦(Q)` are closed under reversal. -/
theorem FinSumK.dual {Φ : QLO.{u} Q} (h : FinSumK Φ) : FinSumK (QLO.dual Φ) := by
  obtain ⟨l, hl⟩ := h
  let d : RCode.{u} Q → RCode.{u} Q := fun T ↦
    ⟨T.val.dual, QLO.dual T.real, realizes_dual T.realizes⟩
  refine ⟨l.reverse.map d, (lequiv_dual hl).trans ((dual_lsum _).lequiv.trans ?_)⟩
  simp only [List.map_reverse, List.map_map]
  apply lsum_lequiv
  rw [List.forall₂_reverse_iff]
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro T _
  exact realizes_lequiv (realizes_dual T.realizes) (d T).realizes

end PaperLib.Order.Laver
