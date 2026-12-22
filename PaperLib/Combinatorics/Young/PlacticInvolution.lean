/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Young.Plactic
public import Mathlib.Algebra.Star.Basic

/-!
# Order-Dual Reversal and the Schützenberger Involution on Plactic Monoids

This module constructs the canonical order-dual anti-isomorphism
`FreeMonoid.Plactic.reverseDualEquiv : FreeMonoid.Plactic α ≃* (FreeMonoid.Plactic αᵒᵈ)ᵐᵒᵖ` for any
linearly ordered alphabet `α`, and specializes it via `Fin.rev` to the **Schützenberger involution**
`FreeMonoid.Plactic.schutzenbergerInvolution n :`
`FreeMonoid.Plactic (Fin n) → FreeMonoid.Plactic (Fin n)` together with the induced
`StarMul (FreeMonoid.Plactic (Fin n))` structure.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `FreeMonoid.Plactic.reverseDualEquiv`: canonical monoid isomorphism
  `FreeMonoid.Plactic α ≃* (FreeMonoid.Plactic αᵒᵈ)ᵐᵒᵖ` reversing words and dualizing the
  alphabet order.
* `FreeMonoid.Plactic.schutzenbergerAntiEquiv`: canonical monoid anti-isomorphism
  `FreeMonoid.Plactic (Fin n) ≃* (FreeMonoid.Plactic (Fin n))ᵐᵒᵖ`.
* `FreeMonoid.Plactic.schutzenbergerInvolution`: Schützenberger's involutive anti-automorphism on
  `FreeMonoid.Plactic (Fin n)`.
* `FreeMonoid.Plactic.instStarMulFin`: `StarMul` structure on `FreeMonoid.Plactic (Fin n)` given
  by the Schützenberger involution.

## Main results

* `FreeMonoid.Plactic.reverseDualEquiv_of`, `FreeMonoid.Plactic.reverseDualEquiv_mk`,
  `FreeMonoid.Plactic.reverseDualEquiv_symm_op_of`: generator, word-representative, and inverse
  evaluation rules for `reverseDualEquiv`.
* `FreeMonoid.Plactic.schutzenbergerAntiEquiv_of`: generator evaluation for
  `schutzenbergerAntiEquiv`.
* `FreeMonoid.Plactic.schutzenbergerInvolution_def`,
  `FreeMonoid.Plactic.schutzenbergerInvolution_one`,
  `FreeMonoid.Plactic.schutzenbergerInvolution_mul`,
  `FreeMonoid.Plactic.schutzenbergerInvolution_of`,
  `FreeMonoid.Plactic.schutzenbergerInvolution_mk`,
  `FreeMonoid.Plactic.schutzenbergerInvolution_involutive`,
  `FreeMonoid.Plactic.schutzenbergerInvolution_invol`: algebraic, word-level, and involution
  laws for `schutzenbergerInvolution`.
* `FreeMonoid.Plactic.star_eq_schutzenbergerInvolution`: identification of `star` on
  `FreeMonoid.Plactic (Fin n)` with `schutzenbergerInvolution n`.

## References

* M.-P. Schützenberger, *Quelques remarques sur une construction de Schensted*, Math. Scand. 12
  (1963), 117–128, doi:10.7146/math.scand.a-10676.
* A. Lascoux and M.-P. Schützenberger, *Le monoïde plaxique*, in *Noncommutative structures in
  algebra and geometric combinatorics* (Naples, 1978), Quad. Ricerca Sci. 109 (1981), 129–156.
* W. Fulton, *Young Tableaux*, Cambridge University Press, Cambridge (1997),
  doi:10.1017/cbo9780511626241.
* M. Lothaire, *Algebraic Combinatorics on Words*, Encyclopedia of Mathematics and its
  Applications 90, Cambridge University Press (2002), Chapter 5.
* Daniel Turaev, *Principal ideals in a plactic monoid always intersect*, arXiv:2410.11047
  (2024) (source licensed under CC BY 4.0).

## Tags

plactic monoid, Knuth relations, Schützenberger involution, order-dual reversal
-/

public section

universe u

namespace FreeMonoid.Plactic

section ReverseDual

variable {α : Type u} [LinearOrder α]

/-! ### 1. Order-dual reversal anti-isomorphism -/

private theorem mk_op_eq_op_mk {β : Type*} [LinearOrder β] {a b c d e f : β}
    (h : KnuthRel β (FreeMonoid.of c * FreeMonoid.of b * FreeMonoid.of a)
      (FreeMonoid.of f * FreeMonoid.of e * FreeMonoid.of d)) :
    MulOpposite.op (of a) * MulOpposite.op (of b) * MulOpposite.op (of c) =
      MulOpposite.op (of d) * MulOpposite.op (of e) * MulOpposite.op (of f) := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
  congr 1
  simp only [← mk_of, ← map_mul mk, ← mul_assoc]
  exact mk_eq_mk_of_rel h

private def reverseAntitoneHom {β : Type*} [LinearOrder β] (f : α → β)
    (hf_le : ∀ {a b : α}, a ≤ b → f b ≤ f a) (hf_lt : ∀ {a b : α}, a < b → f b < f a) :
    Plactic α →* (Plactic β)ᵐᵒᵖ :=
  lift (fun a ↦ MulOpposite.op (of (f a)))
    (lift_of_rel (fun a ↦ MulOpposite.op (of (f a)))
      (fun _ _ _ hxy hyz ↦ mk_op_eq_op_mk (KnuthRel.yxz (hf_lt hyz) (hf_le hxy)))
      (fun _ _ _ hxy hyz ↦ mk_op_eq_op_mk (KnuthRel.xzy (hf_le hyz) (hf_lt hxy))))

private def reverseDualHom : Plactic α →* (Plactic αᵒᵈ)ᵐᵒᵖ :=
  reverseAntitoneHom OrderDual.toDual
    (fun h ↦ OrderDual.toDual_le_toDual.mpr h)
    (fun h ↦ OrderDual.toDual_lt_toDual.mpr h)

private theorem reverseDualHom_of (a : α) :
    reverseDualHom (of a) = MulOpposite.op (of (OrderDual.toDual a)) := by
  dsimp only [reverseDualHom, reverseAntitoneHom]
  exact lift_of _ _ a

private def reverseOfDualHom : Plactic αᵒᵈ →* (Plactic α)ᵐᵒᵖ :=
  reverseAntitoneHom OrderDual.ofDual
    (fun h ↦ OrderDual.ofDual_le_ofDual.mpr h)
    (fun h ↦ OrderDual.ofDual_lt_ofDual.mpr h)

private theorem reverseOfDualHom_of (a : αᵒᵈ) :
    reverseOfDualHom (of a) = MulOpposite.op (of (OrderDual.ofDual a)) := by
  dsimp only [reverseOfDualHom, reverseAntitoneHom]
  exact lift_of _ _ a

private def unopReverseOfDualHom : (Plactic αᵒᵈ)ᵐᵒᵖ →* Plactic α where
  toFun x := MulOpposite.unop (reverseOfDualHom (MulOpposite.unop x))
  map_one' := by simp
  map_mul' x y := by simp only [MulOpposite.unop_mul, map_mul]

/-- Canonical monoid isomorphism `Plactic α ≃* (Plactic αᵒᵈ)ᵐᵒᵖ` induced by word reversal and
order dualization of the alphabet. -/
def reverseDualEquiv : Plactic α ≃* (Plactic αᵒᵈ)ᵐᵒᵖ where
  toFun := reverseDualHom
  invFun := unopReverseOfDualHom
  left_inv x := by
    induction x with
    | h w =>
      induction w with
      | one => simp
      | of a =>
        rw [mk_of]
        change MulOpposite.unop
          (reverseOfDualHom (MulOpposite.unop (reverseDualHom (of a)))) = of a
        rw [reverseDualHom_of, MulOpposite.unop_op, reverseOfDualHom_of, MulOpposite.unop_op,
          OrderDual.ofDual_toDual]
      | mul u v ihu ihv =>
        rw [map_mul mk, map_mul, map_mul]
        exact congrArg₂ (· * ·) ihu ihv
  right_inv y := by
    induction y using MulOpposite.rec' with
    | h x =>
      induction x with
      | h w =>
        induction w with
        | one => simp
        | of a =>
          rw [mk_of]
          change reverseDualHom
            (MulOpposite.unop (reverseOfDualHom (of a))) = MulOpposite.op (of a)
          rw [reverseOfDualHom_of, MulOpposite.unop_op, reverseDualHom_of,
            OrderDual.toDual_ofDual]
        | mul u v ihu ihv =>
          rw [map_mul mk, MulOpposite.op_mul, map_mul, map_mul]
          exact congrArg₂ (· * ·) ihv ihu
  map_mul' := map_mul reverseDualHom

/-- Evaluating `Plactic.reverseDualEquiv` on a generator `of a`. -/
@[simp]
theorem reverseDualEquiv_of (a : α) :
    reverseDualEquiv (of a) = MulOpposite.op (of (OrderDual.toDual a)) :=
  reverseDualHom_of a

/-- Evaluating `Plactic.reverseDualEquiv` on a word representative `mk w`. -/
@[simp]
theorem reverseDualEquiv_mk (w : FreeMonoid α) :
    reverseDualEquiv (mk w) =
      MulOpposite.op (mk (FreeMonoid.ofList (w.toList.reverse.map OrderDual.toDual))) := by
  induction w with
  | one => simp
  | of a =>
    rw [mk_of, reverseDualEquiv_of]
    simp
  | mul u v ihu ihv =>
    rw [map_mul mk, map_mul, ihu, ihv, ← MulOpposite.op_mul]
    congr 1
    rw [← map_mul mk, FreeMonoid.toList_mul, List.reverse_append, List.map_append,
      FreeMonoid.ofList_append]

/-- Evaluating `(Plactic.reverseDualEquiv).symm` on `MulOpposite.op (of a)`. -/
@[simp]
theorem reverseDualEquiv_symm_op_of (a : αᵒᵈ) :
    (reverseDualEquiv (α := α)).symm (MulOpposite.op (of a)) = of (OrderDual.ofDual a) := by
  rw [MulEquiv.symm_apply_eq, reverseDualEquiv_of, OrderDual.toDual_ofDual]

end ReverseDual

section Schutzenberger

/-! ### 2. The Schützenberger involution on finite-rank plactic monoids -/

private def finRevOrderIso (n : ℕ) : (Fin n)ᵒᵈ ≃o Fin n where
  toFun i := (OrderDual.ofDual i).rev
  invFun i := OrderDual.toDual i.rev
  left_inv i := by simp
  right_inv i := by simp
  map_rel_iff' {i j} := by
    change (OrderDual.ofDual i).rev ≤ (OrderDual.ofDual j).rev ↔ i ≤ j
    rw [Fin.rev_le_rev]
    rfl

private theorem mapEmb_orderIso_left_inv {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (x : Plactic α) :
    mapEmb e.symm.toOrderEmbedding (mapEmb e.toOrderEmbedding x) = x := by
  induction x with
  | h w =>
    induction w with
    | one => simp
    | of a =>
      rw [mk_of, mapEmb_of, mapEmb_of]
      exact congrArg of (e.left_inv a)
    | mul u v ihu ihv =>
      rw [map_mul, map_mul, map_mul]
      exact congrArg₂ (· * ·) ihu ihv

private def finDualMulEquiv (n : ℕ) : Plactic (Fin n)ᵒᵈ ≃* Plactic (Fin n) where
  toFun := mapEmb (finRevOrderIso n).toOrderEmbedding
  invFun := mapEmb (finRevOrderIso n).symm.toOrderEmbedding
  left_inv := mapEmb_orderIso_left_inv (finRevOrderIso n)
  right_inv := mapEmb_orderIso_left_inv (finRevOrderIso n).symm
  map_mul' := map_mul _

/-- Canonical monoid anti-isomorphism `Plactic (Fin n) ≃* (Plactic (Fin n))ᵐᵒᵖ` realizing the
Schützenberger involution. -/
def schutzenbergerAntiEquiv (n : ℕ) : Plactic (Fin n) ≃* (Plactic (Fin n))ᵐᵒᵖ :=
  reverseDualEquiv.trans (MulEquiv.op (finDualMulEquiv n))

/-- Evaluating `Plactic.schutzenbergerAntiEquiv n` on a generator `of i`. -/
@[simp]
theorem schutzenbergerAntiEquiv_of (n : ℕ) (i : Fin n) :
    schutzenbergerAntiEquiv n (of i) = MulOpposite.op (of i.rev) := by
  dsimp only [schutzenbergerAntiEquiv, finDualMulEquiv]
  rw [MulEquiv.trans_apply, reverseDualEquiv_of]
  change MulOpposite.op (mapEmb (finRevOrderIso n).toOrderEmbedding (of (OrderDual.toDual i))) =
    MulOpposite.op (of i.rev)
  rw [mapEmb_of]
  rfl

/-- The **Schützenberger involution** on `Plactic (Fin n)`, reversing words and sending each
letter `i : Fin n` to `i.rev`. -/
@[expose] def schutzenbergerInvolution (n : ℕ) (x : Plactic (Fin n)) : Plactic (Fin n) :=
  MulOpposite.unop (schutzenbergerAntiEquiv n x)

/-- Definitional unfolding of `Plactic.schutzenbergerInvolution`. -/
theorem schutzenbergerInvolution_def (n : ℕ) (x : Plactic (Fin n)) :
    schutzenbergerInvolution n x = MulOpposite.unop (schutzenbergerAntiEquiv n x) := rfl

/-- The Schützenberger involution fixes the identity element `1`. -/
@[simp]
theorem schutzenbergerInvolution_one (n : ℕ) : schutzenbergerInvolution n 1 = 1 := by
  rw [schutzenbergerInvolution_def, map_one, MulOpposite.unop_one]

/-- The Schützenberger involution is anti-multiplicative on `Plactic (Fin n)`. -/
@[simp]
theorem schutzenbergerInvolution_mul (n : ℕ) (x y : Plactic (Fin n)) :
    schutzenbergerInvolution n (x * y) =
      schutzenbergerInvolution n y * schutzenbergerInvolution n x := by
  rw [schutzenbergerInvolution_def, schutzenbergerInvolution_def, schutzenbergerInvolution_def,
    map_mul, MulOpposite.unop_mul]

/-- The Schützenberger involution sends each generator `of i` to `of i.rev`. -/
@[simp]
theorem schutzenbergerInvolution_of (n : ℕ) (i : Fin n) :
    schutzenbergerInvolution n (of i) = of i.rev := by
  rw [schutzenbergerInvolution_def, schutzenbergerAntiEquiv_of, MulOpposite.unop_op]

/-- Action of the Schützenberger involution on a word representative `mk w`. -/
@[simp]
theorem schutzenbergerInvolution_mk (n : ℕ) (w : FreeMonoid (Fin n)) :
    schutzenbergerInvolution n (mk w) =
      mk (FreeMonoid.ofList (w.toList.reverse.map Fin.rev)) := by
  rcases w with ⟨l⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    have hcons : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := rfl
    conv_lhs => rw [hcons]
    rw [map_mul mk, mk_of, schutzenbergerInvolution_mul, schutzenbergerInvolution_of, ih,
      ← mk_of, ← map_mul mk, List.reverse_cons, List.map_append, List.map_singleton,
      FreeMonoid.ofList_append]
    rfl

/-- The Schützenberger involution is involutive. -/
theorem schutzenbergerInvolution_involutive (n : ℕ) :
    Function.Involutive (schutzenbergerInvolution n) := by
  intro x
  induction x with
  | h w =>
    rw [schutzenbergerInvolution_mk, schutzenbergerInvolution_mk, FreeMonoid.toList_ofList,
      ← List.map_reverse, List.reverse_reverse, List.map_map]
    simp only [Function.comp_def, Fin.rev_rev, List.map_id']

/-- Applying the Schützenberger involution twice yields the identity. -/
@[simp]
theorem schutzenbergerInvolution_invol (n : ℕ) (x : Plactic (Fin n)) :
    schutzenbergerInvolution n (schutzenbergerInvolution n x) = x :=
  schutzenbergerInvolution_involutive n x

/-- `StarMul` structure on `Plactic (Fin n)` given by the Schützenberger involution. -/
instance instStarMulFin (n : ℕ) : StarMul (Plactic (Fin n)) where
  star := schutzenbergerInvolution n
  star_involutive := schutzenbergerInvolution_involutive n
  star_mul := schutzenbergerInvolution_mul n

/-- The `star` operation on `Plactic (Fin n)` is the Schützenberger involution. -/
theorem star_eq_schutzenbergerInvolution (n : ℕ) (x : Plactic (Fin n)) :
    star x = schutzenbergerInvolution n x := rfl

end Schutzenberger

end FreeMonoid.Plactic
