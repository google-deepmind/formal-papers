module

public import Mathlib.Data.EReal.Operations

import TauCeti.Data.EReal.Operations

/-!
# Complete-Lattice Duality and Real Translation Automorphisms in `EReal`

This file develops the complete-lattice calculus of negation, real translation, and real-minuend
subtraction on the extended real line `EReal`. Because coercions `(c : EReal)` of real numbers
avoid the indeterminate `⊥ + ⊤` sum, left and right translation by `(c : EReal)` as well as right
subtraction `x ↦ x - (c : EReal)` are order automorphisms of `EReal`, while subtraction from a
real minuend `x ↦ (c : EReal) - x` is an antitone involution giving an order isomorphism
`EReal ≃o ERealᵒᵈ`. Consequently, all four operations distribute unconditionally over arbitrary
indexed and set-indexed suprema and infima, including empty index sets.

## Main declarations

* `EReal.neg_iSup`, `EReal.neg_iInf`, `EReal.neg_sSup`, `EReal.neg_sInf`,
  `EReal.neg_sSup_image`, `EReal.neg_sInf_image` — unconditional De Morgan duality of negation
  with `iSup`, `iInf`, `sSup`, and `sInf` on `EReal`.
* `EReal.neg_coe_add_cancel_left`, `EReal.coe_add_neg_cancel_left`,
  `EReal.add_neg_coe_cancel_right`, `EReal.neg_coe_add_cancel_right` — unconditional cancellation
  laws for addition of coerced real constants on `EReal`.
* `EReal.add_le_add_iff_coe_left`, `EReal.add_le_add_iff_coe_right`,
  `EReal.add_lt_add_iff_coe_left`, `EReal.add_lt_add_iff_coe_right`,
  `EReal.coe_add_eq_coe_add_iff`, `EReal.add_coe_eq_add_coe_iff` — order and equality reflection
  for addition of coerced real constants on `EReal`.
* `EReal.addLeftCoeOrderIso`, `EReal.addRightCoeOrderIso`, `EReal.subRightCoeOrderIso` — order
  automorphisms `EReal ≃o EReal` induced by real left/right addition and right subtraction, with
  `EReal.addLeftCoeOrderIso_def`, `EReal.addLeftCoeOrderIso_zero`,
  `EReal.addLeftCoeOrderIso_add`, `EReal.addRightCoeOrderIso_def`,
  `EReal.addRightCoeOrderIso_zero`, `EReal.addRightCoeOrderIso_add`,
  `EReal.subRightCoeOrderIso_def`, and `EReal.subRightCoeOrderIso_zero`.
* `EReal.add_iSup_coe`, `EReal.iSup_add_coe`, `EReal.add_sSup_coe`, `EReal.sSup_add_coe`,
  `EReal.add_sSup_image_coe`, `EReal.sSup_add_image_coe`, `EReal.add_iInf_coe`,
  `EReal.iInf_add_coe`, `EReal.add_sInf_coe`, `EReal.sInf_add_coe`,
  `EReal.add_sInf_image_coe`, `EReal.sInf_add_image_coe`, `EReal.sSup_sub_coe`,
  `EReal.sInf_sub_coe`, `EReal.sSup_sub_image_coe`, `EReal.sInf_sub_image_coe` — unconditional
  complete-lattice distributivity for real translation and right subtraction.
* `EReal.coe_sub_coe_sub_cancel`, `EReal.coe_sub_le_coe_sub_iff`, `EReal.coe_sub_lt_coe_sub_iff`,
  `EReal.coe_sub_eq_coe_sub_iff`, `EReal.coeSubOrderIso`, `EReal.coeSubOrderIso_def`,
  `EReal.coe_sub_iSup`, `EReal.coe_sub_iInf`, `EReal.coe_sub_sSup`, `EReal.coe_sub_sInf`,
  `EReal.coe_sub_sSup_image`, `EReal.coe_sub_sInf_image` — involutive order-reversing isomorphism
  `EReal ≃o ERealᵒᵈ` for real-minuend subtraction and its complete-lattice duality laws.

## References

* Bastien Mallein, Francesco Paparella, Emmanuel Schertzer, Zsófia Talyigás, *Selection of the
  fittest or selection of the luckiest: the emergence of Goodhart's law in evolution*,
  arXiv:2503.21849 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

namespace EReal

/-! ### Negation duality for suprema and infima -/

/-- Negating an indexed supremum in `EReal` yields the indexed infimum of the negated family,
unconditionally (including when `ι` is empty). -/
theorem neg_iSup {ι : Sort*} (f : ι → EReal) : -(⨆ i, f i) = ⨅ i, -f i := by
  apply le_antisymm
  · rw [le_iInf_iff]
    intro i
    exact neg_le_neg_iff.2 (le_iSup f i)
  · rw [EReal.le_neg, iSup_le_iff]
    intro i
    exact EReal.le_neg.1 (iInf_le (fun j ↦ -f j) i)

/-- Negating an indexed infimum in `EReal` yields the indexed supremum of the negated family,
unconditionally (including when `ι` is empty). -/
theorem neg_iInf {ι : Sort*} (f : ι → EReal) : -(⨅ i, f i) = ⨆ i, -f i := by
  rw [← neg_inj, neg_neg, neg_iSup]
  simp only [neg_neg]

/-- Negating the supremum of a subset of `EReal` yields the bounded infimum of negated elements. -/
theorem neg_sSup (s : Set EReal) : -sSup s = ⨅ x ∈ s, -x := by
  rw [sSup_eq_iSup, neg_iSup]
  exact iInf_congr fun x ↦ neg_iSup _

/-- Negating the infimum of a subset of `EReal` yields the bounded supremum of negated elements. -/
theorem neg_sInf (s : Set EReal) : -sInf s = ⨆ x ∈ s, -x := by
  rw [sInf_eq_iInf, neg_iInf]
  exact iSup_congr fun x ↦ neg_iInf _

/-- Negating `sSup s` equals `sInf` of the negated image `(- ·) '' s`. -/
theorem neg_sSup_image (s : Set EReal) : -sSup s = sInf ((- ·) '' s) := by
  rw [neg_sSup, sInf_image]

/-- Negating `sInf s` equals `sSup` of the negated image `(- ·) '' s`. -/
theorem neg_sInf_image (s : Set EReal) : -sInf s = sSup ((- ·) '' s) := by
  rw [neg_sInf, sSup_image]

/-! ### Real translation cancellation, order reflection, and order automorphisms -/

/-- Adding `(c : EReal)` and then `-(c : EReal)` on the right cancels on all of `EReal`. -/
@[simp, grind =]
theorem add_neg_coe_cancel_right (c : ℝ) (x : EReal) :
    x + (c : EReal) + -(c : EReal) = x := by
  rw [← sub_eq_add_neg, EReal.add_sub_cancel_right]

/-- Adding `-(c : EReal)` and then `(c : EReal)` on the right cancels on all of `EReal`. -/
@[simp, grind =]
theorem neg_coe_add_cancel_right (c : ℝ) (x : EReal) :
    x + -(c : EReal) + (c : EReal) = x := by
  rw [← sub_eq_add_neg, EReal.sub_add_cancel]

/-- Left addition by `-(c : EReal)` cancels left addition by `(c : EReal)` on all of `EReal`. -/
@[simp, grind =]
theorem neg_coe_add_cancel_left (c : ℝ) (x : EReal) :
    -(c : EReal) + ((c : EReal) + x) = x := by
  rw [add_comm (-(c : EReal)), add_comm (c : EReal) x, add_neg_coe_cancel_right]

/-- Left addition by `(c : EReal)` cancels left addition by `-(c : EReal)` on all of `EReal`. -/
@[simp, grind =]
theorem coe_add_neg_cancel_left (c : ℝ) (x : EReal) :
    (c : EReal) + (-(c : EReal) + x) = x := by
  rw [add_comm (c : EReal), add_comm (-(c : EReal)) x, neg_coe_add_cancel_right]

/-- Left addition by a coerced real number preserves and reflects `≤` on `EReal`. -/
@[simp, grind =]
theorem add_le_add_iff_coe_left (c : ℝ) {x y : EReal} :
    (c : EReal) + x ≤ (c : EReal) + y ↔ x ≤ y :=
  (addLECancellable_coe c).add_le_add_iff_left

/-- Right addition by a coerced real number preserves and reflects `≤` on `EReal`. -/
@[simp, grind =]
theorem add_le_add_iff_coe_right (c : ℝ) {x y : EReal} :
    x + (c : EReal) ≤ y + (c : EReal) ↔ x ≤ y :=
  (addLECancellable_coe c).add_le_add_iff_right

/-- Left addition by a coerced real number preserves and reflects `<` on `EReal`. -/
@[simp, grind =]
theorem add_lt_add_iff_coe_left (c : ℝ) {x y : EReal} :
    (c : EReal) + x < (c : EReal) + y ↔ x < y := by
  rw [← not_le, add_le_add_iff_coe_left, not_le]

/-- Right addition by a coerced real number preserves and reflects `<` on `EReal`. -/
@[simp, grind =]
theorem add_lt_add_iff_coe_right (c : ℝ) {x y : EReal} :
    x + (c : EReal) < y + (c : EReal) ↔ x < y := by
  rw [← not_le, add_le_add_iff_coe_right, not_le]

/-- Left addition by a coerced real number is injective on `EReal`. -/
@[simp, grind =]
theorem coe_add_eq_coe_add_iff (c : ℝ) {x y : EReal} :
    (c : EReal) + x = (c : EReal) + y ↔ x = y :=
  (addLECancellable_coe c).inj_right

/-- Right addition by a coerced real number is injective on `EReal`. -/
@[simp, grind =]
theorem add_coe_eq_add_coe_iff (c : ℝ) {x y : EReal} :
    x + (c : EReal) = y + (c : EReal) ↔ x = y :=
  (addLECancellable_coe c).inj_left

/-- Left addition by a coerced real number `c` as an order automorphism of `EReal`. -/
noncomputable def addLeftCoeOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := (c : EReal) + x
  invFun x := -(c : EReal) + x
  left_inv := neg_coe_add_cancel_left c
  right_inv := coe_add_neg_cancel_left c
  map_rel_iff' := add_le_add_iff_coe_left c

/-- Underlying function of `EReal.addLeftCoeOrderIso`. -/
theorem addLeftCoeOrderIso_def (c : ℝ) :
    ⇑(addLeftCoeOrderIso c) = fun x ↦ (c : EReal) + x :=
  rfl

/-- Applying `EReal.addLeftCoeOrderIso c` adds `(c : EReal)` on the left. -/
@[simp, grind =]
theorem addLeftCoeOrderIso_apply (c : ℝ) (x : EReal) :
    addLeftCoeOrderIso c x = (c : EReal) + x :=
  rfl

/-- Applying `(EReal.addLeftCoeOrderIso c).symm` adds `-(c : EReal)` on the left. -/
@[simp, grind =]
theorem addLeftCoeOrderIso_symm_apply (c : ℝ) (x : EReal) :
    (addLeftCoeOrderIso c).symm x = -(c : EReal) + x :=
  rfl

/-- Left translation by `0` is the identity order automorphism on `EReal`. -/
@[simp]
theorem addLeftCoeOrderIso_zero : addLeftCoeOrderIso 0 = OrderIso.refl EReal := by
  ext x
  simp

/-- Left translation order automorphisms compose contravariantly with real addition in
`OrderIso.trans` order: translating by `d` then by `c` equals translating by `c + d`. -/
theorem addLeftCoeOrderIso_add (c d : ℝ) :
    addLeftCoeOrderIso (c + d) = (addLeftCoeOrderIso d).trans (addLeftCoeOrderIso c) := by
  ext x
  simp [add_assoc]

/-- Right addition by a coerced real number `c` as an order automorphism of `EReal`. -/
noncomputable def addRightCoeOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x + (c : EReal)
  invFun x := x + -(c : EReal)
  left_inv := add_neg_coe_cancel_right c
  right_inv := neg_coe_add_cancel_right c
  map_rel_iff' := add_le_add_iff_coe_right c

/-- Underlying function of `EReal.addRightCoeOrderIso`. -/
theorem addRightCoeOrderIso_def (c : ℝ) :
    ⇑(addRightCoeOrderIso c) = fun x ↦ x + (c : EReal) :=
  rfl

/-- Applying `EReal.addRightCoeOrderIso c` adds `(c : EReal)` on the right. -/
@[simp, grind =]
theorem addRightCoeOrderIso_apply (c : ℝ) (x : EReal) :
    addRightCoeOrderIso c x = x + (c : EReal) :=
  rfl

/-- Applying `(EReal.addRightCoeOrderIso c).symm` adds `-(c : EReal)` on the right. -/
@[simp, grind =]
theorem addRightCoeOrderIso_symm_apply (c : ℝ) (x : EReal) :
    (addRightCoeOrderIso c).symm x = x + -(c : EReal) :=
  rfl

/-- Right translation by `0` is the identity order automorphism on `EReal`. -/
@[simp]
theorem addRightCoeOrderIso_zero : addRightCoeOrderIso 0 = OrderIso.refl EReal := by
  ext x
  simp

/-- Right translation order automorphisms compose covariantly with real addition in `OrderIso.trans`
order: translating by `c` then by `d` equals translating by `c + d`. -/
theorem addRightCoeOrderIso_add (c d : ℝ) :
    addRightCoeOrderIso (c + d) = (addRightCoeOrderIso c).trans (addRightCoeOrderIso d) := by
  ext x
  simp [add_assoc]

/-- Right subtraction of a coerced real number `c` as an order automorphism of `EReal`. -/
noncomputable def subRightCoeOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := x - (c : EReal)
  invFun x := x + (c : EReal)
  left_inv _ := EReal.sub_add_cancel
  right_inv _ := EReal.add_sub_cancel_right
  map_rel_iff' {x y} := by
    change x - (c : EReal) ≤ y - (c : EReal) ↔ x ≤ y
    rw [sub_eq_add_neg, sub_eq_add_neg, ← coe_neg, add_le_add_iff_coe_right]

/-- Underlying function of `EReal.subRightCoeOrderIso`. -/
theorem subRightCoeOrderIso_def (c : ℝ) :
    ⇑(subRightCoeOrderIso c) = fun x ↦ x - (c : EReal) :=
  rfl

/-- Applying `EReal.subRightCoeOrderIso c` subtracts `(c : EReal)` on the right. -/
@[simp, grind =]
theorem subRightCoeOrderIso_apply (c : ℝ) (x : EReal) :
    subRightCoeOrderIso c x = x - (c : EReal) :=
  rfl

/-- Applying `(EReal.subRightCoeOrderIso c).symm` adds `(c : EReal)` on the right. -/
@[simp, grind =]
theorem subRightCoeOrderIso_symm_apply (c : ℝ) (x : EReal) :
    (subRightCoeOrderIso c).symm x = x + (c : EReal) :=
  rfl

/-- Right subtraction by `0` is the identity order automorphism on `EReal`. -/
@[simp]
theorem subRightCoeOrderIso_zero : subRightCoeOrderIso 0 = OrderIso.refl EReal := by
  ext x
  simp

/-! ### Complete-lattice distributivity of real addition and right subtraction -/

/-- Left addition by a coerced real number distributes unconditionally over indexed suprema. -/
theorem add_iSup_coe {ι : Sort*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨆ i, f i = ⨆ i, ((c : EReal) + f i) := by
  simpa only [addLeftCoeOrderIso_apply] using (addLeftCoeOrderIso c).map_iSup f

/-- Right addition by a coerced real number distributes unconditionally over indexed suprema. -/
theorem iSup_add_coe {ι : Sort*} (f : ι → EReal) (c : ℝ) :
    (⨆ i, f i) + (c : EReal) = ⨆ i, (f i + (c : EReal)) := by
  simpa only [addRightCoeOrderIso_apply] using (addRightCoeOrderIso c).map_iSup f

/-- Left addition by a coerced real number distributes unconditionally over `sSup`. -/
theorem add_sSup_coe (c : ℝ) (s : Set EReal) :
    (c : EReal) + sSup s = ⨆ x ∈ s, ((c : EReal) + x) := by
  simpa only [addLeftCoeOrderIso_apply] using (addLeftCoeOrderIso c).map_sSup s

/-- Right addition by a coerced real number distributes unconditionally over `sSup`. -/
theorem sSup_add_coe (s : Set EReal) (c : ℝ) :
    sSup s + (c : EReal) = ⨆ x ∈ s, (x + (c : EReal)) := by
  simpa only [addRightCoeOrderIso_apply] using (addRightCoeOrderIso c).map_sSup s

/-- Left addition of `(c : EReal)` to `sSup s` equals `sSup` of the translated set. -/
theorem add_sSup_image_coe (c : ℝ) (s : Set EReal) :
    (c : EReal) + sSup s = sSup (((c : EReal) + ·) '' s) := by
  rw [add_sSup_coe, sSup_image]

/-- Right addition of `(c : EReal)` to `sSup s` equals `sSup` of the translated set. -/
theorem sSup_add_image_coe (s : Set EReal) (c : ℝ) :
    sSup s + (c : EReal) = sSup ((· + (c : EReal)) '' s) := by
  rw [sSup_add_coe, sSup_image]

/-- Left addition by a coerced real number distributes unconditionally over indexed infima. -/
theorem add_iInf_coe {ι : Sort*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) + ⨅ i, f i = ⨅ i, ((c : EReal) + f i) := by
  simpa only [addLeftCoeOrderIso_apply] using (addLeftCoeOrderIso c).map_iInf f

/-- Right addition by a coerced real number distributes unconditionally over indexed infima. -/
theorem iInf_add_coe {ι : Sort*} (f : ι → EReal) (c : ℝ) :
    (⨅ i, f i) + (c : EReal) = ⨅ i, (f i + (c : EReal)) := by
  simpa only [addRightCoeOrderIso_apply] using (addRightCoeOrderIso c).map_iInf f

/-- Left addition by a coerced real number distributes unconditionally over `sInf`. -/
theorem add_sInf_coe (c : ℝ) (s : Set EReal) :
    (c : EReal) + sInf s = ⨅ x ∈ s, ((c : EReal) + x) := by
  simpa only [addLeftCoeOrderIso_apply] using (addLeftCoeOrderIso c).map_sInf s

/-- Right addition by a coerced real number distributes unconditionally over `sInf`. -/
theorem sInf_add_coe (s : Set EReal) (c : ℝ) :
    sInf s + (c : EReal) = ⨅ x ∈ s, (x + (c : EReal)) := by
  simpa only [addRightCoeOrderIso_apply] using (addRightCoeOrderIso c).map_sInf s

/-- Left addition of `(c : EReal)` to `sInf s` equals `sInf` of the translated set. -/
theorem add_sInf_image_coe (c : ℝ) (s : Set EReal) :
    (c : EReal) + sInf s = sInf (((c : EReal) + ·) '' s) := by
  rw [add_sInf_coe, sInf_image]

/-- Right addition of `(c : EReal)` to `sInf s` equals `sInf` of the translated set. -/
theorem sInf_add_image_coe (s : Set EReal) (c : ℝ) :
    sInf s + (c : EReal) = sInf ((· + (c : EReal)) '' s) := by
  rw [sInf_add_coe, sInf_image]

/-- Right subtraction of a coerced real number distributes unconditionally over `sSup`. -/
theorem sSup_sub_coe (s : Set EReal) (c : ℝ) :
    sSup s - (c : EReal) = ⨆ x ∈ s, (x - (c : EReal)) := by
  simpa only [subRightCoeOrderIso_apply] using (subRightCoeOrderIso c).map_sSup s

/-- Right subtraction of a coerced real number distributes unconditionally over `sInf`. -/
theorem sInf_sub_coe (s : Set EReal) (c : ℝ) :
    sInf s - (c : EReal) = ⨅ x ∈ s, (x - (c : EReal)) := by
  simpa only [subRightCoeOrderIso_apply] using (subRightCoeOrderIso c).map_sInf s

/-- Subtracting `(c : EReal)` from `sSup s` equals `sSup` of `(· - (c : EReal)) '' s`. -/
theorem sSup_sub_image_coe (s : Set EReal) (c : ℝ) :
    sSup s - (c : EReal) = sSup ((· - (c : EReal)) '' s) := by
  rw [sSup_sub_coe, sSup_image]

/-- Subtracting `(c : EReal)` from `sInf s` equals `sInf` of `(· - (c : EReal)) '' s`. -/
theorem sInf_sub_image_coe (s : Set EReal) (c : ℝ) :
    sInf s - (c : EReal) = sInf ((· - (c : EReal)) '' s) := by
  rw [sInf_sub_coe, sInf_image]

/-! ### Real-minuend subtraction antitone isomorphism and duality -/

/-- Subtracting from a coerced real number `c` is an involution on all of `EReal`. -/
@[simp, grind =]
theorem coe_sub_coe_sub_cancel (c : ℝ) (x : EReal) :
    (c : EReal) - ((c : EReal) - x) = x := by
  rw [sub_eq_add_neg (c : EReal), neg_coe_sub, add_comm, EReal.sub_add_cancel]

/-- Subtracting from a coerced real number reverses `≤` unconditionally on `EReal`. -/
@[simp, grind =]
theorem coe_sub_le_coe_sub_iff (c : ℝ) {x y : EReal} :
    (c : EReal) - x ≤ (c : EReal) - y ↔ y ≤ x := by
  rw [coe_sub_le_comm, coe_sub_coe_sub_cancel]

/-- Subtracting from a coerced real number reverses `<` unconditionally on `EReal`. -/
@[simp, grind =]
theorem coe_sub_lt_coe_sub_iff (c : ℝ) {x y : EReal} :
    (c : EReal) - x < (c : EReal) - y ↔ y < x := by
  rw [← not_le, coe_sub_le_coe_sub_iff, not_le]

/-- Subtracting from a coerced real number is injective on all of `EReal`. -/
@[simp, grind =]
theorem coe_sub_eq_coe_sub_iff (c : ℝ) {x y : EReal} :
    (c : EReal) - x = (c : EReal) - y ↔ x = y := by
  rw [le_antisymm_iff, coe_sub_le_coe_sub_iff, coe_sub_le_coe_sub_iff, and_comm, ← le_antisymm_iff]

/-- Subtracting from a coerced real number `c` as an order isomorphism `EReal ≃o ERealᵒᵈ`. -/
noncomputable def coeSubOrderIso (c : ℝ) : EReal ≃o ERealᵒᵈ where
  toFun x := OrderDual.toDual ((c : EReal) - x)
  invFun x := (c : EReal) - OrderDual.ofDual x
  left_inv := coe_sub_coe_sub_cancel c
  right_inv x := by
    dsimp only
    rw [coe_sub_coe_sub_cancel, OrderDual.toDual_ofDual]
  map_rel_iff' {x y} := by
    change OrderDual.toDual ((c : EReal) - x) ≤ OrderDual.toDual ((c : EReal) - y) ↔ x ≤ y
    rw [OrderDual.toDual_le_toDual, coe_sub_le_coe_sub_iff]

/-- Underlying function of `EReal.coeSubOrderIso`. -/
theorem coeSubOrderIso_def (c : ℝ) :
    ⇑(coeSubOrderIso c) = fun x ↦ OrderDual.toDual ((c : EReal) - x) :=
  rfl

/-- Applying `EReal.coeSubOrderIso c` sends `x` to `OrderDual.toDual ((c : EReal) - x)`. -/
@[simp, grind =]
theorem coeSubOrderIso_apply (c : ℝ) (x : EReal) :
    coeSubOrderIso c x = OrderDual.toDual ((c : EReal) - x) :=
  rfl

/-- Applying `(EReal.coeSubOrderIso c).symm` sends `x` to `(c : EReal) - OrderDual.ofDual x`. -/
@[simp, grind =]
theorem coeSubOrderIso_symm_apply (c : ℝ) (x : ERealᵒᵈ) :
    (coeSubOrderIso c).symm x = (c : EReal) - OrderDual.ofDual x :=
  rfl

/-- Subtracting an indexed supremum from `(c : EReal)` yields the indexed infimum of
`(c : EReal) - f i`, unconditionally. -/
theorem coe_sub_iSup {ι : Sort*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) - ⨆ i, f i = ⨅ i, ((c : EReal) - f i) := by
  simpa only [coeSubOrderIso_apply, ofDual_iSup, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((coeSubOrderIso c).map_iSup f)

/-- Subtracting an indexed infimum from `(c : EReal)` yields the indexed supremum of
`(c : EReal) - f i`, unconditionally. -/
theorem coe_sub_iInf {ι : Sort*} (c : ℝ) (f : ι → EReal) :
    (c : EReal) - ⨅ i, f i = ⨆ i, ((c : EReal) - f i) := by
  simpa only [coeSubOrderIso_apply, ofDual_iInf, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((coeSubOrderIso c).map_iInf f)

/-- Subtracting `sSup s` from `(c : EReal)` yields the bounded infimum `⨅ x ∈ s, (c - x)`. -/
theorem coe_sub_sSup (c : ℝ) (s : Set EReal) :
    (c : EReal) - sSup s = ⨅ x ∈ s, ((c : EReal) - x) := by
  rw [sSup_eq_iSup, coe_sub_iSup]
  exact iInf_congr fun x ↦ coe_sub_iSup c _

/-- Subtracting `sInf s` from `(c : EReal)` yields the bounded supremum `⨆ x ∈ s, (c - x)`. -/
theorem coe_sub_sInf (c : ℝ) (s : Set EReal) :
    (c : EReal) - sInf s = ⨆ x ∈ s, ((c : EReal) - x) := by
  rw [sInf_eq_iInf, coe_sub_iInf]
  exact iSup_congr fun x ↦ coe_sub_iInf c _

/-- Subtracting `sSup s` from `(c : EReal)` equals `sInf` of `((c : EReal) - ·) '' s`. -/
theorem coe_sub_sSup_image (c : ℝ) (s : Set EReal) :
    (c : EReal) - sSup s = sInf (((c : EReal) - ·) '' s) := by
  rw [coe_sub_sSup, sInf_image]

/-- Subtracting `sInf s` from `(c : EReal)` equals `sSup` of `((c : EReal) - ·) '' s`. -/
theorem coe_sub_sInf_image (c : ℝ) (s : Set EReal) :
    (c : EReal) - sInf s = sSup (((c : EReal) - ·) '' s) := by
  rw [coe_sub_sInf, sSup_image]

end EReal

end

end
