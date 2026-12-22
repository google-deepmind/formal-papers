module

public import Mathlib.Data.EReal.Inv

import TauCeti.Data.EReal.Operations

/-!
# Real Scaling, Affine Automorphisms, and Lattice Distributivity in `EReal`

This file develops the order automorphisms, order-reversing isomorphisms, and complete-lattice
distributivity laws induced by real scaling, division by positive reals, and positive affine
transformations on `EReal`. Positive real multipliers `0 < c` yield order automorphisms
`EReal ≃o EReal` that commute unconditionally with arbitrary `iSup`, `iInf`, `sSup`, and `sInf`;
nonnegative multipliers `0 ≤ c` commute over nonempty index types and nonempty sets (with sharp
empty-set failure at `c = 0`); negative multipliers `c < 0` yield order isomorphisms
`EReal ≃o ERealᵒᵈ` that interchange suprema and infima unconditionally; and positive affine maps
`x ↦ (a : EReal) * x + (b : EReal)` (`0 < a`) form order automorphisms with explicit inverse
`y ↦ ((a⁻¹ : ℝ) : EReal) * (y - (b : EReal))` satisfying the affine group laws.

## Main declarations

* `EReal.inv_coe_mul_cancel_left`, `EReal.coe_mul_inv_cancel_left`,
  `EReal.mul_inv_coe_cancel_right`, `EReal.inv_coe_mul_cancel_right`,
  `EReal.div_coe_mul_cancel`, `EReal.mul_coe_div_cancel`,
  `EReal.coe_mul_eq_coe_mul_iff`, `EReal.mul_coe_eq_mul_coe_iff`, `EReal.div_coe_eq_div_coe_iff` —
  cancellation and injectivity for nonzero real multipliers and divisors on `EReal`.
* `EReal.mul_coe_le_mul_coe_iff`, `EReal.coe_mul_lt_coe_mul_iff`, `EReal.mul_coe_lt_mul_coe_iff`,
  `EReal.div_coe_le_div_coe_iff`, `EReal.div_coe_lt_div_coe_iff` — order reflection for positive
  real multipliers and divisors on `EReal`.
* `EReal.mulLeftCoeOrderIso`, `EReal.mulRightCoeOrderIso`, `EReal.divRightCoeOrderIso` — order
  automorphisms `EReal ≃o EReal` for positive real scaling and division, together with
  `EReal.mulLeftCoeOrderIso_def`, `EReal.mulLeftCoeOrderIso_one`, `EReal.mulLeftCoeOrderIso_mul`,
  `EReal.mulRightCoeOrderIso_def`, `EReal.mulRightCoeOrderIso_one`,
  `EReal.mulRightCoeOrderIso_mul`, `EReal.divRightCoeOrderIso_def`,
  `EReal.divRightCoeOrderIso_one`, and `EReal.divRightCoeOrderIso_mul`.
* `EReal.coe_mul_iSup_of_pos`, `EReal.iSup_mul_coe_of_pos`, `EReal.coe_mul_sSup_of_pos`,
  `EReal.sSup_mul_coe_of_pos`, `EReal.coe_mul_sSup_image_of_pos`,
  `EReal.sSup_mul_image_coe_of_pos`, `EReal.coe_mul_iInf_of_pos`, `EReal.iInf_mul_coe_of_pos`,
  `EReal.coe_mul_sInf_of_pos`, `EReal.sInf_mul_coe_of_pos`, `EReal.coe_mul_sInf_image_of_pos`,
  `EReal.sInf_mul_image_coe_of_pos`, `EReal.iSup_div_coe_of_pos`, `EReal.iInf_div_coe_of_pos`,
  `EReal.sSup_div_coe_of_pos`, `EReal.sInf_div_coe_of_pos`, `EReal.sSup_div_image_coe_of_pos`,
  `EReal.sInf_div_image_coe_of_pos` — unconditional lattice distributivity for `0 < c`.
* `EReal.coe_mul_iSup_of_nonneg`, `EReal.iSup_mul_coe_of_nonneg`, `EReal.coe_mul_iInf_of_nonneg`,
  `EReal.iInf_mul_coe_of_nonneg`, `EReal.coe_mul_sSup_of_nonneg`, `EReal.sSup_mul_coe_of_nonneg`,
  `EReal.coe_mul_sSup_image_of_nonneg`, `EReal.sSup_mul_image_coe_of_nonneg`,
  `EReal.coe_mul_sInf_of_nonneg`, `EReal.sInf_mul_coe_of_nonneg`,
  `EReal.coe_mul_sInf_image_of_nonneg`, `EReal.sInf_mul_image_coe_of_nonneg`,
  `EReal.zero_mul_sSup_empty_ne`, `EReal.zero_mul_sInf_empty_ne`,
  `EReal.zero_mul_sSup_image_empty_ne`, `EReal.zero_mul_sInf_image_empty_ne` — nonnegative real
  scaling over nonempty families/sets and sharp empty-set boundary witnesses at `c = 0`.
* `EReal.coe_mul_le_coe_mul_iff_of_neg`, `EReal.mul_coe_le_mul_coe_iff_of_neg`,
  `EReal.mulLeftNegCoeOrderIso`, `EReal.mulLeftNegCoeOrderIso_def`,
  `EReal.mulRightNegCoeOrderIso`, `EReal.mulRightNegCoeOrderIso_def`,
  `EReal.coe_mul_iSup_of_neg`, `EReal.iSup_mul_coe_of_neg`, `EReal.coe_mul_iInf_of_neg`,
  `EReal.iInf_mul_coe_of_neg`, `EReal.coe_mul_sSup_of_neg`, `EReal.sSup_mul_coe_of_neg`,
  `EReal.coe_mul_sInf_of_neg`, `EReal.sInf_mul_coe_of_neg`, `EReal.coe_mul_sSup_image_of_neg`,
  `EReal.sSup_mul_image_coe_of_neg`, `EReal.coe_mul_sInf_image_of_neg`,
  `EReal.sInf_mul_image_coe_of_neg` — left and right negative real scaling isomorphisms
  `EReal ≃o ERealᵒᵈ` and order-reversing lattice distributivity.
* `EReal.coe_mul_add_coe_of_pos`, `EReal.inv_coe_mul_sub_coe_of_pos`,
  `EReal.affineCoeOrderIso`, `EReal.affineCoeOrderIso_def`, `EReal.affineCoeOrderIso_one_zero`,
  `EReal.affineCoeOrderIso_trans`, `EReal.affineCoeOrderIso_symm`,
  `EReal.affine_iSup_of_pos`, `EReal.affine_iInf_of_pos`, `EReal.affine_sSup_of_pos`,
  `EReal.affine_sSup_image_of_pos`, `EReal.affine_sInf_of_pos`, `EReal.affine_sInf_image_of_pos` —
  positive affine order automorphisms of `EReal`, affine group laws, and lattice distributivity.

## References

* Cailu Wang, Yuegang Tao, *A Note on Global Optimization for Max-Plus Linear Systems*,
  arXiv:2103.15271 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace EReal

/-! ### Positive real scaling cancellation, order reflection, and automorphisms -/

/-- Left multiplication by `(c⁻¹ : ℝ)` cancels left multiplication by a nonzero real `c` on all
of `EReal`. -/
theorem inv_coe_mul_cancel_left {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    ((c⁻¹ : ℝ) : EReal) * ((c : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc, EReal.coe_one, one_mul]

/-- Left multiplication by a nonzero real `c` cancels left multiplication by `(c⁻¹ : ℝ)` on all
of `EReal`. -/
theorem coe_mul_inv_cancel_left {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * x) = x := by
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc, EReal.coe_one, one_mul]

/-- Right multiplication by a nonzero real `c` followed by `(c⁻¹ : ℝ)` cancels on `EReal`. -/
theorem mul_inv_coe_cancel_right {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    x * (c : EReal) * ((c⁻¹ : ℝ) : EReal) = x := by
  rw [mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hc, EReal.coe_one, mul_one]

/-- Right multiplication by `(c⁻¹ : ℝ)` followed by a nonzero real `c` cancels on `EReal`. -/
theorem inv_coe_mul_cancel_right {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    x * ((c⁻¹ : ℝ) : EReal) * (c : EReal) = x := by
  rw [mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc, EReal.coe_one, mul_one]

/-- Dividing by a nonzero real `c` and then multiplying by `c` cancels on all of `EReal`. -/
theorem div_coe_mul_cancel {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    x / (c : EReal) * (c : EReal) = x := by
  rw [div_eq_mul_inv, ← coe_inv, inv_coe_mul_cancel_right hc]

/-- Multiplying by a nonzero real `c` and then dividing by `c` cancels on all of `EReal`. -/
theorem mul_coe_div_cancel {c : ℝ} (hc : c ≠ 0) (x : EReal) :
    x * (c : EReal) / (c : EReal) = x := by
  rw [div_eq_mul_inv, ← coe_inv, mul_inv_coe_cancel_right hc]

/-- Right multiplication by a positive real number preserves and reflects `≤` on `EReal`. -/
@[simp]
theorem mul_coe_le_mul_coe_iff {c : ℝ} (hc : 0 < c) {x y : EReal} :
    x * (c : EReal) ≤ y * (c : EReal) ↔ x ≤ y := by
  rw [mul_comm x, mul_comm y, coe_mul_le_coe_mul_iff hc]

/-- Left multiplication by a positive real number preserves and reflects `<` on `EReal`. -/
@[simp]
theorem coe_mul_lt_coe_mul_iff {c : ℝ} (hc : 0 < c) {x y : EReal} :
    (c : EReal) * x < (c : EReal) * y ↔ x < y := by
  rw [← not_le, coe_mul_le_coe_mul_iff hc, not_le]

/-- Right multiplication by a positive real number preserves and reflects `<` on `EReal`. -/
@[simp]
theorem mul_coe_lt_mul_coe_iff {c : ℝ} (hc : 0 < c) {x y : EReal} :
    x * (c : EReal) < y * (c : EReal) ↔ x < y := by
  rw [← not_le, mul_coe_le_mul_coe_iff hc, not_le]

/-- Right division by a positive real number preserves and reflects `≤` on `EReal`. -/
@[simp]
theorem div_coe_le_div_coe_iff {c : ℝ} (hc : 0 < c) {x y : EReal} :
    x / (c : EReal) ≤ y / (c : EReal) ↔ x ≤ y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← coe_inv, mul_coe_le_mul_coe_iff (inv_pos_of_pos hc)]

/-- Right division by a positive real number preserves and reflects `<` on `EReal`. -/
@[simp]
theorem div_coe_lt_div_coe_iff {c : ℝ} (hc : 0 < c) {x y : EReal} :
    x / (c : EReal) < y / (c : EReal) ↔ x < y := by
  rw [← not_le, div_coe_le_div_coe_iff hc, not_le]

/-- Left multiplication by a nonzero real number is injective on `EReal`. -/
theorem coe_mul_eq_coe_mul_iff {c : ℝ} (hc : c ≠ 0) {x y : EReal} :
    (c : EReal) * x = (c : EReal) * y ↔ x = y :=
  ⟨fun h ↦ by rw [← inv_coe_mul_cancel_left hc x, h, inv_coe_mul_cancel_left hc y],
    fun h ↦ by rw [h]⟩

/-- Right multiplication by a nonzero real number is injective on `EReal`. -/
theorem mul_coe_eq_mul_coe_iff {c : ℝ} (hc : c ≠ 0) {x y : EReal} :
    x * (c : EReal) = y * (c : EReal) ↔ x = y := by
  rw [mul_comm x, mul_comm y, coe_mul_eq_coe_mul_iff hc]

/-- Right division by a nonzero real number is injective on `EReal`. -/
theorem div_coe_eq_div_coe_iff {c : ℝ} (hc : c ≠ 0) {x y : EReal} :
    x / (c : EReal) = y / (c : EReal) ↔ x = y := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← coe_inv, mul_coe_eq_mul_coe_iff (inv_ne_zero hc)]

/-- Left multiplication by a positive real number `c` as an order automorphism of `EReal`. -/
noncomputable def mulLeftCoeOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun x := (c : EReal) * x
  invFun x := ((c⁻¹ : ℝ) : EReal) * x
  left_inv := inv_coe_mul_cancel_left hc.ne'
  right_inv := coe_mul_inv_cancel_left hc.ne'
  map_rel_iff' {x y} := by exact coe_mul_le_coe_mul_iff hc x y

/-- Underlying function of `EReal.mulLeftCoeOrderIso`. -/
theorem mulLeftCoeOrderIso_def (c : ℝ) (hc : 0 < c) :
    ⇑(mulLeftCoeOrderIso c hc) = fun x ↦ (c : EReal) * x :=
  rfl

/-- Applying `EReal.mulLeftCoeOrderIso c hc` multiplies by `(c : EReal)` on the left. -/
@[simp, grind =]
theorem mulLeftCoeOrderIso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    mulLeftCoeOrderIso c hc x = (c : EReal) * x :=
  rfl

/-- Applying `(EReal.mulLeftCoeOrderIso c hc).symm` multiplies by `((c⁻¹ : ℝ) : EReal)` on the
left. -/
@[simp, grind =]
theorem mulLeftCoeOrderIso_symm_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    (mulLeftCoeOrderIso c hc).symm x = ((c⁻¹ : ℝ) : EReal) * x :=
  rfl

/-- Left scaling by `1` is the identity order automorphism on `EReal`. -/
@[simp]
theorem mulLeftCoeOrderIso_one (h : (0 : ℝ) < 1) :
    mulLeftCoeOrderIso 1 h = OrderIso.refl EReal := by
  ext x
  simp

/-- Left scaling order automorphisms compose contravariantly in `OrderIso.trans` order: scaling by
`d` then by `c` equals scaling by `c * d`. -/
theorem mulLeftCoeOrderIso_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    mulLeftCoeOrderIso (c * d) (mul_pos hc hd) =
      (mulLeftCoeOrderIso d hd).trans (mulLeftCoeOrderIso c hc) := by
  ext x
  simp [mul_assoc]

/-- Right multiplication by a positive real number `c` as an order automorphism of `EReal`. -/
noncomputable def mulRightCoeOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun x := x * (c : EReal)
  invFun x := x * ((c⁻¹ : ℝ) : EReal)
  left_inv := mul_inv_coe_cancel_right hc.ne'
  right_inv := inv_coe_mul_cancel_right hc.ne'
  map_rel_iff' := mul_coe_le_mul_coe_iff hc

/-- Underlying function of `EReal.mulRightCoeOrderIso`. -/
theorem mulRightCoeOrderIso_def (c : ℝ) (hc : 0 < c) :
    ⇑(mulRightCoeOrderIso c hc) = fun x ↦ x * (c : EReal) :=
  rfl

/-- Applying `EReal.mulRightCoeOrderIso c hc` multiplies by `(c : EReal)` on the right. -/
@[simp, grind =]
theorem mulRightCoeOrderIso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    mulRightCoeOrderIso c hc x = x * (c : EReal) :=
  rfl

/-- Applying `(EReal.mulRightCoeOrderIso c hc).symm` multiplies by `((c⁻¹ : ℝ) : EReal)` on the
right. -/
@[simp, grind =]
theorem mulRightCoeOrderIso_symm_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    (mulRightCoeOrderIso c hc).symm x = x * ((c⁻¹ : ℝ) : EReal) :=
  rfl

/-- Right scaling by `1` is the identity order automorphism on `EReal`. -/
@[simp]
theorem mulRightCoeOrderIso_one (h : (0 : ℝ) < 1) :
    mulRightCoeOrderIso 1 h = OrderIso.refl EReal := by
  ext x
  simp

/-- Right scaling order automorphisms compose covariantly in `OrderIso.trans` order: scaling by `c`
then by `d` equals scaling by `c * d`. -/
theorem mulRightCoeOrderIso_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    mulRightCoeOrderIso (c * d) (mul_pos hc hd) =
      (mulRightCoeOrderIso c hc).trans (mulRightCoeOrderIso d hd) := by
  ext x
  simp [mul_assoc]

/-- Right division by a positive real number `c` as an order automorphism of `EReal`. -/
noncomputable def divRightCoeOrderIso (c : ℝ) (hc : 0 < c) : EReal ≃o EReal where
  toFun x := x / (c : EReal)
  invFun x := x * (c : EReal)
  left_inv := div_coe_mul_cancel hc.ne'
  right_inv := mul_coe_div_cancel hc.ne'
  map_rel_iff' := div_coe_le_div_coe_iff hc

/-- Underlying function of `EReal.divRightCoeOrderIso`. -/
theorem divRightCoeOrderIso_def (c : ℝ) (hc : 0 < c) :
    ⇑(divRightCoeOrderIso c hc) = fun x ↦ x / (c : EReal) :=
  rfl

/-- Applying `EReal.divRightCoeOrderIso c hc` divides by `(c : EReal)` on the right. -/
@[simp, grind =]
theorem divRightCoeOrderIso_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    divRightCoeOrderIso c hc x = x / (c : EReal) :=
  rfl

/-- Applying `(EReal.divRightCoeOrderIso c hc).symm` multiplies by `(c : EReal)` on the right. -/
@[simp, grind =]
theorem divRightCoeOrderIso_symm_apply (c : ℝ) (hc : 0 < c) (x : EReal) :
    (divRightCoeOrderIso c hc).symm x = x * (c : EReal) :=
  rfl

/-- Right division by `1` is the identity order automorphism on `EReal`. -/
@[simp]
theorem divRightCoeOrderIso_one (h : (0 : ℝ) < 1) :
    divRightCoeOrderIso 1 h = OrderIso.refl EReal := by
  ext x
  simp

/-- Right division order automorphisms compose covariantly in `OrderIso.trans` order: dividing by
`c` then by `d` equals dividing by `c * d`. -/
theorem divRightCoeOrderIso_mul {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    divRightCoeOrderIso (c * d) (mul_pos hc hd) =
      (divRightCoeOrderIso c hc).trans (divRightCoeOrderIso d hd) := by
  ext x
  simp [EReal.div_div]

/-! ### Unconditional lattice distributivity for positive real scaling and division -/

/-- Left multiplication by a positive real distributes unconditionally over indexed suprema. -/
theorem coe_mul_iSup_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    (c : EReal) * ⨆ i, f i = ⨆ i, ((c : EReal) * f i) := by
  simpa only [mulLeftCoeOrderIso_apply] using (mulLeftCoeOrderIso c hc).map_iSup f

/-- Right multiplication by a positive real distributes unconditionally over indexed suprema. -/
theorem iSup_mul_coe_of_pos {ι : Sort*} (f : ι → EReal) {c : ℝ} (hc : 0 < c) :
    (⨆ i, f i) * (c : EReal) = ⨆ i, (f i * (c : EReal)) := by
  simpa only [mulRightCoeOrderIso_apply] using (mulRightCoeOrderIso c hc).map_iSup f

/-- Left multiplication by a positive real distributes unconditionally over `sSup`. -/
theorem coe_mul_sSup_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    (c : EReal) * sSup s = ⨆ x ∈ s, ((c : EReal) * x) := by
  simpa only [mulLeftCoeOrderIso_apply] using (mulLeftCoeOrderIso c hc).map_sSup s

/-- Right multiplication by a positive real distributes unconditionally over `sSup`. -/
theorem sSup_mul_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sSup s * (c : EReal) = ⨆ x ∈ s, (x * (c : EReal)) := by
  simpa only [mulRightCoeOrderIso_apply] using (mulRightCoeOrderIso c hc).map_sSup s

/-- Left multiplication of `sSup s` by a positive real equals `sSup` of the scaled set. -/
theorem coe_mul_sSup_image_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    (c : EReal) * sSup s = sSup (((c : EReal) * ·) '' s) := by
  rw [coe_mul_sSup_of_pos hc, sSup_image]

/-- Right multiplication of `sSup s` by a positive real equals `sSup` of the scaled set. -/
theorem sSup_mul_image_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sSup s * (c : EReal) = sSup ((· * (c : EReal)) '' s) := by
  rw [sSup_mul_coe_of_pos s hc, sSup_image]

/-- Left multiplication by a positive real distributes unconditionally over indexed infima. -/
theorem coe_mul_iInf_of_pos {ι : Sort*} {c : ℝ} (hc : 0 < c) (f : ι → EReal) :
    (c : EReal) * ⨅ i, f i = ⨅ i, ((c : EReal) * f i) := by
  simpa only [mulLeftCoeOrderIso_apply] using (mulLeftCoeOrderIso c hc).map_iInf f

/-- Right multiplication by a positive real distributes unconditionally over indexed infima. -/
theorem iInf_mul_coe_of_pos {ι : Sort*} (f : ι → EReal) {c : ℝ} (hc : 0 < c) :
    (⨅ i, f i) * (c : EReal) = ⨅ i, (f i * (c : EReal)) := by
  simpa only [mulRightCoeOrderIso_apply] using (mulRightCoeOrderIso c hc).map_iInf f

/-- Left multiplication by a positive real distributes unconditionally over `sInf`. -/
theorem coe_mul_sInf_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    (c : EReal) * sInf s = ⨅ x ∈ s, ((c : EReal) * x) := by
  simpa only [mulLeftCoeOrderIso_apply] using (mulLeftCoeOrderIso c hc).map_sInf s

/-- Right multiplication by a positive real distributes unconditionally over `sInf`. -/
theorem sInf_mul_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sInf s * (c : EReal) = ⨅ x ∈ s, (x * (c : EReal)) := by
  simpa only [mulRightCoeOrderIso_apply] using (mulRightCoeOrderIso c hc).map_sInf s

/-- Left multiplication of `sInf s` by a positive real equals `sInf` of the scaled set. -/
theorem coe_mul_sInf_image_of_pos {c : ℝ} (hc : 0 < c) (s : Set EReal) :
    (c : EReal) * sInf s = sInf (((c : EReal) * ·) '' s) := by
  rw [coe_mul_sInf_of_pos hc, sInf_image]

/-- Right multiplication of `sInf s` by a positive real equals `sInf` of the scaled set. -/
theorem sInf_mul_image_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sInf s * (c : EReal) = sInf ((· * (c : EReal)) '' s) := by
  rw [sInf_mul_coe_of_pos s hc, sInf_image]

/-- Right division by a positive real distributes unconditionally over indexed suprema. -/
theorem iSup_div_coe_of_pos {ι : Sort*} (f : ι → EReal) {c : ℝ} (hc : 0 < c) :
    (⨆ i, f i) / (c : EReal) = ⨆ i, (f i / (c : EReal)) := by
  simpa only [divRightCoeOrderIso_apply] using (divRightCoeOrderIso c hc).map_iSup f

/-- Right division by a positive real distributes unconditionally over indexed infima. -/
theorem iInf_div_coe_of_pos {ι : Sort*} (f : ι → EReal) {c : ℝ} (hc : 0 < c) :
    (⨅ i, f i) / (c : EReal) = ⨅ i, (f i / (c : EReal)) := by
  simpa only [divRightCoeOrderIso_apply] using (divRightCoeOrderIso c hc).map_iInf f

/-- Right division by a positive real distributes unconditionally over `sSup`. -/
theorem sSup_div_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sSup s / (c : EReal) = ⨆ x ∈ s, (x / (c : EReal)) := by
  simpa only [divRightCoeOrderIso_apply] using (divRightCoeOrderIso c hc).map_sSup s

/-- Right division by a positive real distributes unconditionally over `sInf`. -/
theorem sInf_div_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sInf s / (c : EReal) = ⨅ x ∈ s, (x / (c : EReal)) := by
  simpa only [divRightCoeOrderIso_apply] using (divRightCoeOrderIso c hc).map_sInf s

/-- Dividing `sSup s` by a positive real equals `sSup` of `(· / (c : EReal)) '' s`. -/
theorem sSup_div_image_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sSup s / (c : EReal) = sSup ((· / (c : EReal)) '' s) := by
  rw [sSup_div_coe_of_pos s hc, sSup_image]

/-- Dividing `sInf s` by a positive real equals `sInf` of `(· / (c : EReal)) '' s`. -/
theorem sInf_div_image_coe_of_pos (s : Set EReal) {c : ℝ} (hc : 0 < c) :
    sInf s / (c : EReal) = sInf ((· / (c : EReal)) '' s) := by
  rw [sInf_div_coe_of_pos s hc, sInf_image]

/-! ### Nonnegative real scaling over nonempty families and empty-set boundary witnesses -/

/-- Left multiplication by a nonnegative real distributes over nonempty indexed suprema. -/
theorem coe_mul_iSup_of_nonneg {ι : Sort*} [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (f : ι → EReal) :
    (c : EReal) * ⨆ i, f i = ⨆ i, ((c : EReal) * f i) := by
  rcases hc.lt_or_eq with hpos | hzero
  · exact coe_mul_iSup_of_pos hpos f
  · simp only [← hzero, coe_zero, zero_mul, iSup_const]

/-- Right multiplication by a nonnegative real distributes over nonempty indexed suprema. -/
theorem iSup_mul_coe_of_nonneg {ι : Sort*} [Nonempty ι] (f : ι → EReal) {c : ℝ} (hc : 0 ≤ c) :
    (⨆ i, f i) * (c : EReal) = ⨆ i, (f i * (c : EReal)) := by
  simp_rw [mul_comm _ (c : EReal)]
  exact coe_mul_iSup_of_nonneg hc f

/-- Left multiplication by a nonnegative real distributes over nonempty indexed infima. -/
theorem coe_mul_iInf_of_nonneg {ι : Sort*} [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) (f : ι → EReal) :
    (c : EReal) * ⨅ i, f i = ⨅ i, ((c : EReal) * f i) := by
  rcases hc.lt_or_eq with hpos | hzero
  · exact coe_mul_iInf_of_pos hpos f
  · simp only [← hzero, coe_zero, zero_mul, iInf_const]

/-- Right multiplication by a nonnegative real distributes over nonempty indexed infima. -/
theorem iInf_mul_coe_of_nonneg {ι : Sort*} [Nonempty ι] (f : ι → EReal) {c : ℝ} (hc : 0 ≤ c) :
    (⨅ i, f i) * (c : EReal) = ⨅ i, (f i * (c : EReal)) := by
  simp_rw [mul_comm _ (c : EReal)]
  exact coe_mul_iInf_of_nonneg hc f

/-- Left multiplication by a nonnegative real distributes over `sSup` of a nonempty set. -/
theorem coe_mul_sSup_of_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Set EReal} (hs : s.Nonempty) :
    (c : EReal) * sSup s = ⨆ x ∈ s, ((c : EReal) * x) := by
  rcases hc.lt_or_eq with hpos | hzero
  · exact coe_mul_sSup_of_pos hpos s
  · simp only [← hzero, coe_zero, zero_mul, biSup_const hs]

/-- Right multiplication by a nonnegative real distributes over `sSup` of a nonempty set. -/
theorem sSup_mul_coe_of_nonneg {s : Set EReal} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    sSup s * (c : EReal) = ⨆ x ∈ s, (x * (c : EReal)) := by
  simp_rw [mul_comm _ (c : EReal)]
  exact coe_mul_sSup_of_nonneg hc hs

/-- Left multiplication of `sSup s` (`s.Nonempty`) by a nonnegative real equals `sSup` of the
scaled image. -/
theorem coe_mul_sSup_image_of_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Set EReal} (hs : s.Nonempty) :
    (c : EReal) * sSup s = sSup (((c : EReal) * ·) '' s) := by
  rw [coe_mul_sSup_of_nonneg hc hs, sSup_image]

/-- Right multiplication of `sSup s` (`s.Nonempty`) by a nonnegative real equals `sSup` of the
scaled image. -/
theorem sSup_mul_image_coe_of_nonneg {s : Set EReal} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    sSup s * (c : EReal) = sSup ((· * (c : EReal)) '' s) := by
  rw [sSup_mul_coe_of_nonneg hs hc, sSup_image]

/-- Left multiplication by a nonnegative real distributes over `sInf` of a nonempty set. -/
theorem coe_mul_sInf_of_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Set EReal} (hs : s.Nonempty) :
    (c : EReal) * sInf s = ⨅ x ∈ s, ((c : EReal) * x) := by
  rcases hc.lt_or_eq with hpos | hzero
  · exact coe_mul_sInf_of_pos hpos s
  · simp only [← hzero, coe_zero, zero_mul, biInf_const hs]

/-- Right multiplication by a nonnegative real distributes over `sInf` of a nonempty set. -/
theorem sInf_mul_coe_of_nonneg {s : Set EReal} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    sInf s * (c : EReal) = ⨅ x ∈ s, (x * (c : EReal)) := by
  simp_rw [mul_comm _ (c : EReal)]
  exact coe_mul_sInf_of_nonneg hc hs

/-- Left multiplication of `sInf s` (`s.Nonempty`) by a nonnegative real equals `sInf` of the
scaled image. -/
theorem coe_mul_sInf_image_of_nonneg {c : ℝ} (hc : 0 ≤ c) {s : Set EReal} (hs : s.Nonempty) :
    (c : EReal) * sInf s = sInf (((c : EReal) * ·) '' s) := by
  rw [coe_mul_sInf_of_nonneg hc hs, sInf_image]

/-- Right multiplication of `sInf s` (`s.Nonempty`) by a nonnegative real equals `sInf` of the
scaled image. -/
theorem sInf_mul_image_coe_of_nonneg {s : Set EReal} (hs : s.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    sInf s * (c : EReal) = sInf ((· * (c : EReal)) '' s) := by
  rw [sInf_mul_coe_of_nonneg hs hc, sInf_image]

/-- Sharp boundary witness at `c = 0` on the empty set: `0 * sSup ∅ = 0 ≠ ⊥ = ⨆ x ∈ ∅, 0 * x`,
showing that `s.Nonempty` cannot be omitted in `EReal.coe_mul_sSup_of_nonneg`. -/
theorem zero_mul_sSup_empty_ne :
    ((0 : ℝ) : EReal) * sSup (∅ : Set EReal) ≠
      ⨆ x ∈ (∅ : Set EReal), (((0 : ℝ) : EReal) * x) := by
  simp

/-- Sharp boundary witness at `c = 0` on the empty set: `0 * sInf ∅ = 0 ≠ ⊤ = ⨅ x ∈ ∅, 0 * x`,
showing that `s.Nonempty` cannot be omitted in `EReal.coe_mul_sInf_of_nonneg`. -/
theorem zero_mul_sInf_empty_ne :
    ((0 : ℝ) : EReal) * sInf (∅ : Set EReal) ≠
      ⨅ x ∈ (∅ : Set EReal), (((0 : ℝ) : EReal) * x) := by
  simp

/-- Sharp image-set boundary witness at `c = 0` on the empty set:
`0 * sSup ∅ = 0 ≠ ⊥ = sSup ((0 * ·) '' ∅)`, showing that `s.Nonempty` cannot be omitted in
`EReal.coe_mul_sSup_image_of_nonneg`. -/
theorem zero_mul_sSup_image_empty_ne :
    (0 : EReal) * sSup (∅ : Set EReal) ≠
      sSup ((fun x : EReal ↦ (0 : EReal) * x) '' (∅ : Set EReal)) := by
  simp

/-- Sharp image-set boundary witness at `c = 0` on the empty set:
`0 * sInf ∅ = 0 ≠ ⊤ = sInf ((0 * ·) '' ∅)`, showing that `s.Nonempty` cannot be omitted in
`EReal.coe_mul_sInf_image_of_nonneg`. -/
theorem zero_mul_sInf_image_empty_ne :
    (0 : EReal) * sInf (∅ : Set EReal) ≠
      sInf ((fun x : EReal ↦ (0 : EReal) * x) '' (∅ : Set EReal)) := by
  simp

/-! ### Negative real scaling antitone isomorphisms and lattice duality -/

/-- Left multiplication by a negative real number reverses `≤` unconditionally on `EReal`. -/
@[simp]
theorem coe_mul_le_coe_mul_iff_of_neg {c : ℝ} (hc : c < 0) {x y : EReal} :
    (c : EReal) * x ≤ (c : EReal) * y ↔ y ≤ x := by
  rw [← neg_le_neg_iff, ← EReal.neg_mul, ← EReal.neg_mul, ← coe_neg,
    coe_mul_le_coe_mul_iff (neg_pos.2 hc)]

/-- Right multiplication by a negative real number reverses `≤` unconditionally on `EReal`. -/
@[simp]
theorem mul_coe_le_mul_coe_iff_of_neg {c : ℝ} (hc : c < 0) {x y : EReal} :
    x * (c : EReal) ≤ y * (c : EReal) ↔ y ≤ x := by
  rw [mul_comm x, mul_comm y, coe_mul_le_coe_mul_iff_of_neg hc]

/-- Left multiplication by a negative real number `c` as an order isomorphism `EReal ≃o ERealᵒᵈ`. -/
noncomputable def mulLeftNegCoeOrderIso (c : ℝ) (hc : c < 0) : EReal ≃o ERealᵒᵈ where
  toFun x := OrderDual.toDual ((c : EReal) * x)
  invFun x := ((c⁻¹ : ℝ) : EReal) * OrderDual.ofDual x
  left_inv := inv_coe_mul_cancel_left hc.ne
  right_inv x := by
    dsimp only
    rw [coe_mul_inv_cancel_left hc.ne, OrderDual.toDual_ofDual]
  map_rel_iff' {x y} := by
    change OrderDual.toDual ((c : EReal) * x) ≤ OrderDual.toDual ((c : EReal) * y) ↔ x ≤ y
    rw [OrderDual.toDual_le_toDual, coe_mul_le_coe_mul_iff_of_neg hc]

/-- Underlying function of `EReal.mulLeftNegCoeOrderIso`. -/
theorem mulLeftNegCoeOrderIso_def (c : ℝ) (hc : c < 0) :
    ⇑(mulLeftNegCoeOrderIso c hc) = fun x ↦ OrderDual.toDual ((c : EReal) * x) :=
  rfl

/-- Applying `EReal.mulLeftNegCoeOrderIso c hc` sends `x` to `OrderDual.toDual ((c : EReal) * x)`.
-/
@[simp, grind =]
theorem mulLeftNegCoeOrderIso_apply (c : ℝ) (hc : c < 0) (x : EReal) :
    mulLeftNegCoeOrderIso c hc x = OrderDual.toDual ((c : EReal) * x) :=
  rfl

/-- Applying `(EReal.mulLeftNegCoeOrderIso c hc).symm` multiplies `OrderDual.ofDual x` by
`((c⁻¹ : ℝ) : EReal)` on the left. -/
@[simp, grind =]
theorem mulLeftNegCoeOrderIso_symm_apply (c : ℝ) (hc : c < 0) (x : ERealᵒᵈ) :
    (mulLeftNegCoeOrderIso c hc).symm x = ((c⁻¹ : ℝ) : EReal) * OrderDual.ofDual x :=
  rfl

/-- Right multiplication by a negative real number `c` as an order isomorphism
`EReal ≃o ERealᵒᵈ`. -/
noncomputable def mulRightNegCoeOrderIso (c : ℝ) (hc : c < 0) : EReal ≃o ERealᵒᵈ where
  toFun x := OrderDual.toDual (x * (c : EReal))
  invFun x := OrderDual.ofDual x * ((c⁻¹ : ℝ) : EReal)
  left_inv := mul_inv_coe_cancel_right hc.ne
  right_inv x := by
    dsimp only
    rw [inv_coe_mul_cancel_right hc.ne, OrderDual.toDual_ofDual]
  map_rel_iff' {x y} := by
    change OrderDual.toDual (x * (c : EReal)) ≤ OrderDual.toDual (y * (c : EReal)) ↔ x ≤ y
    rw [OrderDual.toDual_le_toDual, mul_coe_le_mul_coe_iff_of_neg hc]

/-- Underlying function of `EReal.mulRightNegCoeOrderIso`. -/
theorem mulRightNegCoeOrderIso_def (c : ℝ) (hc : c < 0) :
    ⇑(mulRightNegCoeOrderIso c hc) = fun x ↦ OrderDual.toDual (x * (c : EReal)) :=
  rfl

/-- Applying `EReal.mulRightNegCoeOrderIso c hc` sends `x` to `OrderDual.toDual (x * (c : EReal))`.
-/
@[simp, grind =]
theorem mulRightNegCoeOrderIso_apply (c : ℝ) (hc : c < 0) (x : EReal) :
    mulRightNegCoeOrderIso c hc x = OrderDual.toDual (x * (c : EReal)) :=
  rfl

/-- Applying `(EReal.mulRightNegCoeOrderIso c hc).symm` multiplies `OrderDual.ofDual x` by
`((c⁻¹ : ℝ) : EReal)` on the right. -/
@[simp, grind =]
theorem mulRightNegCoeOrderIso_symm_apply (c : ℝ) (hc : c < 0) (x : ERealᵒᵈ) :
    (mulRightNegCoeOrderIso c hc).symm x = OrderDual.ofDual x * ((c⁻¹ : ℝ) : EReal) :=
  rfl

/-- Left multiplication by a negative real sends an indexed supremum to the indexed infimum of
scaled terms, unconditionally. -/
theorem coe_mul_iSup_of_neg {ι : Sort*} {c : ℝ} (hc : c < 0) (f : ι → EReal) :
    (c : EReal) * ⨆ i, f i = ⨅ i, ((c : EReal) * f i) := by
  simpa only [mulLeftNegCoeOrderIso_apply, ofDual_iSup, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((mulLeftNegCoeOrderIso c hc).map_iSup f)

/-- Right multiplication by a negative real sends an indexed supremum to the indexed infimum of
scaled terms, unconditionally. -/
theorem iSup_mul_coe_of_neg {ι : Sort*} (f : ι → EReal) {c : ℝ} (hc : c < 0) :
    (⨆ i, f i) * (c : EReal) = ⨅ i, (f i * (c : EReal)) := by
  simpa only [mulRightNegCoeOrderIso_apply, ofDual_iSup, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((mulRightNegCoeOrderIso c hc).map_iSup f)

/-- Left multiplication by a negative real sends an indexed infimum to the indexed supremum of
scaled terms, unconditionally. -/
theorem coe_mul_iInf_of_neg {ι : Sort*} {c : ℝ} (hc : c < 0) (f : ι → EReal) :
    (c : EReal) * ⨅ i, f i = ⨆ i, ((c : EReal) * f i) := by
  simpa only [mulLeftNegCoeOrderIso_apply, ofDual_iInf, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((mulLeftNegCoeOrderIso c hc).map_iInf f)

/-- Right multiplication by a negative real sends an indexed infimum to the indexed supremum of
scaled terms, unconditionally. -/
theorem iInf_mul_coe_of_neg {ι : Sort*} (f : ι → EReal) {c : ℝ} (hc : c < 0) :
    (⨅ i, f i) * (c : EReal) = ⨆ i, (f i * (c : EReal)) := by
  simpa only [mulRightNegCoeOrderIso_apply, ofDual_iInf, OrderDual.ofDual_toDual] using
    congrArg OrderDual.ofDual ((mulRightNegCoeOrderIso c hc).map_iInf f)

/-- Left multiplication by a negative real sends `sSup s` to the bounded infimum of scaled
elements, unconditionally. -/
theorem coe_mul_sSup_of_neg {c : ℝ} (hc : c < 0) (s : Set EReal) :
    (c : EReal) * sSup s = ⨅ x ∈ s, ((c : EReal) * x) := by
  rw [sSup_eq_iSup, coe_mul_iSup_of_neg hc]
  exact iInf_congr fun x ↦ coe_mul_iSup_of_neg hc _

/-- Right multiplication by a negative real sends `sSup s` to the bounded infimum of scaled
elements, unconditionally. -/
theorem sSup_mul_coe_of_neg (s : Set EReal) {c : ℝ} (hc : c < 0) :
    sSup s * (c : EReal) = ⨅ x ∈ s, (x * (c : EReal)) := by
  simp_rw [mul_comm _ (c : EReal)]
  exact coe_mul_sSup_of_neg hc s

/-- Left multiplication by a negative real sends `sInf s` to the bounded supremum of scaled
elements, unconditionally. -/
theorem coe_mul_sInf_of_neg {c : ℝ} (hc : c < 0) (s : Set EReal) :
    (c : EReal) * sInf s = ⨆ x ∈ s, ((c : EReal) * x) := by
  rw [sInf_eq_iInf, coe_mul_iInf_of_neg hc]
  exact iSup_congr fun x ↦ coe_mul_iInf_of_neg hc _

/-- Right multiplication by a negative real sends `sInf s` to the bounded supremum of scaled
elements, unconditionally. -/
theorem sInf_mul_coe_of_neg (s : Set EReal) {c : ℝ} (hc : c < 0) :
    sInf s * (c : EReal) = ⨆ x ∈ s, (x * (c : EReal)) := by
  simp_rw [mul_comm _ (c : EReal)]
  exact coe_mul_sInf_of_neg hc s

/-- Left multiplication of `sSup s` by a negative real equals `sInf` of `((c : EReal) * ·) '' s`. -/
theorem coe_mul_sSup_image_of_neg {c : ℝ} (hc : c < 0) (s : Set EReal) :
    (c : EReal) * sSup s = sInf (((c : EReal) * ·) '' s) := by
  rw [coe_mul_sSup_of_neg hc, sInf_image]

/-- Right multiplication of `sSup s` by a negative real equals `sInf` of
`(· * (c : EReal)) '' s`. -/
theorem sSup_mul_image_coe_of_neg (s : Set EReal) {c : ℝ} (hc : c < 0) :
    sSup s * (c : EReal) = sInf ((· * (c : EReal)) '' s) := by
  rw [sSup_mul_coe_of_neg s hc, sInf_image]

/-- Left multiplication of `sInf s` by a negative real equals `sSup` of `((c : EReal) * ·) '' s`. -/
theorem coe_mul_sInf_image_of_neg {c : ℝ} (hc : c < 0) (s : Set EReal) :
    (c : EReal) * sInf s = sSup (((c : EReal) * ·) '' s) := by
  rw [coe_mul_sInf_of_neg hc, sSup_image]

/-- Right multiplication of `sInf s` by a negative real equals `sSup` of
`(· * (c : EReal)) '' s`. -/
theorem sInf_mul_image_coe_of_neg (s : Set EReal) {c : ℝ} (hc : c < 0) :
    sInf s * (c : EReal) = sSup ((· * (c : EReal)) '' s) := by
  rw [sInf_mul_coe_of_neg s hc, sSup_image]

/-! ### Positive affine order automorphisms -/

/-- Positive real scaling distributes unconditionally over addition of a coerced real constant on
all of `EReal`. -/
theorem coe_mul_add_coe_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (x : EReal) :
    (a : EReal) * (x + (b : EReal)) = (a : EReal) * x + ((a * b : ℝ) : EReal) := by
  rw [left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha.le) (coe_ne_top a), ← coe_mul]

/-- Expanded affine form `a⁻¹ * (y - b) = a⁻¹ * y + (-a⁻¹ * b)` for the inverse of a positive
affine transformation on `EReal`. -/
theorem inv_coe_mul_sub_coe_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (y : EReal) :
    ((a⁻¹ : ℝ) : EReal) * (y - (b : EReal)) =
      ((a⁻¹ : ℝ) : EReal) * y + ((-(a⁻¹ * b) : ℝ) : EReal) := by
  rw [sub_eq_add_neg, ← coe_neg, coe_mul_add_coe_of_pos (inv_pos.2 ha) (-b) y, mul_neg]

/-- Positive affine transformation `x ↦ (a : EReal) * x + (b : EReal)` (`0 < a`) as an order
automorphism of `EReal`, with explicit inverse `y ↦ ((a⁻¹ : ℝ) : EReal) * (y - (b : EReal))`. -/
noncomputable def affineCoeOrderIso (a : ℝ) (ha : 0 < a) (b : ℝ) : EReal ≃o EReal where
  toFun x := (a : EReal) * x + (b : EReal)
  invFun y := ((a⁻¹ : ℝ) : EReal) * (y - (b : EReal))
  left_inv x := by
    dsimp only
    rw [EReal.add_sub_cancel_right, inv_coe_mul_cancel_left ha.ne']
  right_inv y := by
    dsimp only
    rw [coe_mul_inv_cancel_left ha.ne', EReal.sub_add_cancel]
  map_rel_iff' {x y} := by
    change (a : EReal) * x + (b : EReal) ≤ (a : EReal) * y + (b : EReal) ↔ x ≤ y
    rw [(addLECancellable_coe b).add_le_add_iff_right, coe_mul_le_coe_mul_iff ha]

/-- Underlying function of `EReal.affineCoeOrderIso`. -/
theorem affineCoeOrderIso_def (a : ℝ) (ha : 0 < a) (b : ℝ) :
    ⇑(affineCoeOrderIso a ha b) = fun x ↦ (a : EReal) * x + (b : EReal) :=
  rfl

/-- Applying `EReal.affineCoeOrderIso a ha b` sends `x` to `(a : EReal) * x + (b : EReal)`. -/
@[simp, grind =]
theorem affineCoeOrderIso_apply (a : ℝ) (ha : 0 < a) (b : ℝ) (x : EReal) :
    affineCoeOrderIso a ha b x = (a : EReal) * x + (b : EReal) :=
  rfl

/-- Applying `(EReal.affineCoeOrderIso a ha b).symm` sends `y` to
`((a⁻¹ : ℝ) : EReal) * (y - (b : EReal))`. -/
@[simp, grind =]
theorem affineCoeOrderIso_symm_apply (a : ℝ) (ha : 0 < a) (b : ℝ) (y : EReal) :
    (affineCoeOrderIso a ha b).symm y = ((a⁻¹ : ℝ) : EReal) * (y - (b : EReal)) :=
  rfl

/-- Identity law `α_{1, 0} = id` for positive affine order automorphisms of `EReal`. -/
@[simp]
theorem affineCoeOrderIso_one_zero (h : (0 : ℝ) < 1) :
    affineCoeOrderIso 1 h 0 = OrderIso.refl EReal := by
  ext x
  simp

/-- Affine group composition law: applying `α_{a₂, b₂}` followed by `α_{a₁, b₁}` equals
`α_{a₁ * a₂, a₁ * b₂ + b₁}` on `EReal`. -/
theorem affineCoeOrderIso_trans {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (b₁ b₂ : ℝ) :
    (affineCoeOrderIso a₂ ha₂ b₂).trans (affineCoeOrderIso a₁ ha₁ b₁) =
      affineCoeOrderIso (a₁ * a₂) (mul_pos ha₁ ha₂) (a₁ * b₂ + b₁) := by
  ext x
  simp only [OrderIso.trans_apply, affineCoeOrderIso_apply]
  rw [coe_mul_add_coe_of_pos ha₁ b₂ ((a₂ : EReal) * x), ← mul_assoc, ← coe_mul, add_assoc,
    ← coe_add]

/-- Inverse law `α_{a, b}⁻¹ = α_{a⁻¹, -a⁻¹ * b}` for positive affine order automorphisms of
`EReal`. -/
theorem affineCoeOrderIso_symm (a : ℝ) (ha : 0 < a) (b : ℝ) :
    (affineCoeOrderIso a ha b).symm = affineCoeOrderIso a⁻¹ (inv_pos.2 ha) (-(a⁻¹ * b)) := by
  ext y
  simp only [affineCoeOrderIso_symm_apply, affineCoeOrderIso_apply]
  exact inv_coe_mul_sub_coe_of_pos ha b y

/-- Positive real affine maps `x ↦ (a : EReal) * x + (b : EReal)` (`0 < a`) distribute
unconditionally over indexed suprema in `EReal`. -/
theorem affine_iSup_of_pos {ι : Sort*} {a : ℝ} (ha : 0 < a) (b : ℝ) (f : ι → EReal) :
    (a : EReal) * (⨆ i, f i) + (b : EReal) = ⨆ i, ((a : EReal) * f i + (b : EReal)) := by
  simpa only [affineCoeOrderIso_apply] using (affineCoeOrderIso a ha b).map_iSup f

/-- Positive real affine maps `x ↦ (a : EReal) * x + (b : EReal)` (`0 < a`) distribute
unconditionally over indexed infima in `EReal`. -/
theorem affine_iInf_of_pos {ι : Sort*} {a : ℝ} (ha : 0 < a) (b : ℝ) (f : ι → EReal) :
    (a : EReal) * (⨅ i, f i) + (b : EReal) = ⨅ i, ((a : EReal) * f i + (b : EReal)) := by
  simpa only [affineCoeOrderIso_apply] using (affineCoeOrderIso a ha b).map_iInf f

/-- Positive real affine maps `x ↦ (a : EReal) * x + (b : EReal)` (`0 < a`) distribute
unconditionally over `sSup` in `EReal`. -/
theorem affine_sSup_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (s : Set EReal) :
    (a : EReal) * sSup s + (b : EReal) = ⨆ x ∈ s, ((a : EReal) * x + (b : EReal)) := by
  simpa only [affineCoeOrderIso_apply] using (affineCoeOrderIso a ha b).map_sSup s

/-- Positive real affine image identity for `sSup` in `EReal`. -/
theorem affine_sSup_image_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (s : Set EReal) :
    (a : EReal) * sSup s + (b : EReal) = sSup ((fun x ↦ (a : EReal) * x + (b : EReal)) '' s) := by
  rw [affine_sSup_of_pos ha b s, sSup_image]

/-- Positive real affine maps `x ↦ (a : EReal) * x + (b : EReal)` (`0 < a`) distribute
unconditionally over `sInf` in `EReal`. -/
theorem affine_sInf_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (s : Set EReal) :
    (a : EReal) * sInf s + (b : EReal) = ⨅ x ∈ s, ((a : EReal) * x + (b : EReal)) := by
  simpa only [affineCoeOrderIso_apply] using (affineCoeOrderIso a ha b).map_sInf s

/-- Positive real affine image identity for `sInf` in `EReal`. -/
theorem affine_sInf_image_of_pos {a : ℝ} (ha : 0 < a) (b : ℝ) (s : Set EReal) :
    (a : EReal) * sInf s + (b : EReal) = sInf ((fun x ↦ (a : EReal) * x + (b : EReal)) '' s) := by
  rw [affine_sInf_of_pos ha b s, sInf_image]

end EReal

end

end
