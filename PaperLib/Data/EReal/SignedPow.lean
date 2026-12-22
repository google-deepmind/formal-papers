/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Signed Real Powers on `EReal`

This file defines the signed real power operation `z.signedPow p = (sign z : EReal) * (z.abs ^ p)`
on the extended real line `EReal`, extending `x ↦ sign x * |x|^p` to `±∞` with `0.signedPow p = 0`
for every `p : ℝ`. We establish its algebraic, boundary, real-coercion, sign/abs, unconditional
multiplicativity, and exponent-composition laws, bundle `signedPowOrderIso p hp : EReal ≃o EReal`
for `0 < p`, prove unconditional complete-lattice distributivity over `iSup`, `iInf`, `sSup`, and
`sInf`, and record concrete evaluation and hypothesis-sharpness boundary witnesses. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `EReal.signedPow`: signed real power `|z|_±^p = sign(z) * |z|^p` on `EReal`.
* `EReal.signedPowOrderIso`: order automorphism `EReal ≃o EReal` given by `z ↦ z.signedPow p`
  for `0 < p`.

## Main results

* `EReal.signedPow_def`, `EReal.signedPow_zero`, `EReal.signedPow_zero_exp`, `EReal.signedPow_one`,
  `EReal.signedPow_one_base`, `EReal.signedPow_neg_one`, `EReal.signedPow_neg`: definitional
  formula, evaluation at special bases and exponents, extended inversion at `p = -1`, and odd
  symmetry.
* `EReal.signedPow_top_of_pos`, `EReal.signedPow_bot_of_pos`, `EReal.signedPow_top_of_neg`,
  `EReal.signedPow_bot_of_neg`, `EReal.signedPow_coe_of_pos`, `EReal.signedPow_coe_of_nonneg`,
  `EReal.signedPow_coe_of_neg`, `EReal.signedPow_coe_of_nonpos`: evaluations at `±∞` and finite
  real coercions.
* `EReal.abs_signedPow_of_ne_zero`, `EReal.abs_signedPow_of_pos`, `EReal.sign_signedPow_of_pos`,
  `EReal.signedPow_eq_zero_iff_of_pos`, `EReal.signedPow_pos_iff_of_pos`,
  `EReal.signedPow_nonneg_iff_of_pos`, `EReal.signedPow_neg_iff_of_pos`,
  `EReal.signedPow_nonpos_iff_of_pos`, `EReal.signedPow_nonneg_iff_of_nonneg`: modulus, sign,
  zero, and sign-order characterizations.
* `EReal.signedPow_mul`, `EReal.signedPow_signedPow_of_nonneg`,
  `EReal.signedPow_signedPow_of_ne_bot_ne_top`, `EReal.signedPow_signedPow_inv`,
  `EReal.signedPow_inv_signedPow`, `EReal.signedPow_eq_signedPow_iff`,
  `EReal.signedPow_le_signedPow_iff`, `EReal.signedPow_lt_signedPow_iff`,
  `EReal.signedPow_strictMono`, `EReal.signedPow_injective`: unconditional multiplicativity,
  exponent composition, inverse exponent cancellation, and strict monotonicity / injectivity for
  `0 < p`.
* `EReal.signedPowOrderIso_def`, `EReal.signedPowOrderIso_apply`,
  `EReal.signedPowOrderIso_symm_apply`, `EReal.signedPowOrderIso_symm`,
  `EReal.signedPowOrderIso_one`, `EReal.signedPowOrderIso_trans`, `EReal.signedPow_iSup_of_pos`,
  `EReal.signedPow_iInf_of_pos`, `EReal.signedPow_sSup_of_pos`, `EReal.signedPow_sInf_of_pos`,
  `EReal.signedPow_sSup_image_of_pos`, `EReal.signedPow_sInf_image_of_pos`: automorphism group
  laws and unconditional complete-lattice distributivity for `0 < p`.
* `EReal.signedPow_neg_eight_third`, `EReal.signedPow_top_neg_one_signedPow_zero_ne`,
  `EReal.signedPow_zero_zero_ne_coe`: concrete evaluation and hypothesis-sharpness witnesses.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, 3rd ed.,
  Ch. 1 (Extended Real Number System), ISBN `0-07-100276-6`.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, 2nd ed., Ch. 2, `doi:10.1017/cbo9780511809088`,
  ISBN `0-521-78451-4`, MR1902334.
* Leandro Lyra Braga Dognini, Constantino Tsallis, *Generalized Algebra Grounded on Nonadditive
  Entropies*, arXiv:2508.13324 (2025) (source licensed under CC BY 4.0).

## Tags

EReal, signedPow, order isomorphism, complete lattice
-/

public section

open ENNReal SignType

noncomputable section

namespace EReal

/-! ### Definition and basic algebraic evaluations -/

/-- Signed real power `|z|_±^p = sign(z) * |z|^p` on `EReal`, extending `z ↦ sign(z) * |z|^p`
to `±∞` with `0.signedPow p = 0` for all `p : ℝ`. -/
@[expose]
noncomputable def signedPow (z : EReal) (p : ℝ) : EReal :=
  (sign z : EReal) * ((z.abs ^ p : ℝ≥0∞) : EReal)

/-- Definitional formula for `EReal.signedPow`. -/
theorem signedPow_def (z : EReal) (p : ℝ) :
    z.signedPow p = (sign z : EReal) * ((z.abs ^ p : ℝ≥0∞) : EReal) :=
  rfl

/-- Signed real power of `0` is `0` for every real exponent `p`. -/
@[simp, grind =]
theorem signedPow_zero (p : ℝ) : (0 : EReal).signedPow p = 0 := by
  simp [signedPow_def]

/-- Signed real power with exponent `0` is the sign of the base in `EReal`. -/
theorem signedPow_zero_exp (z : EReal) : z.signedPow 0 = (sign z : EReal) := by
  simp [signedPow_def]

/-- Signed real power with exponent `1` is the identity on `EReal`. -/
@[simp, grind =]
theorem signedPow_one (z : EReal) : z.signedPow 1 = z := by
  simp [signedPow_def]

private lemma abs_one : (1 : EReal).abs = 1 := by
  rw [← EReal.coe_one, EReal.abs_def]
  simp

private lemma coe_sign_neg (s : SignType) : ((-s : SignType) : EReal) = -(s : EReal) := by
  cases s <;> simp

/-- Signed real power with base `1` is `1` for every real exponent `p`. -/
@[simp, grind =]
theorem signedPow_one_base (p : ℝ) : (1 : EReal).signedPow p = 1 := by
  simp [signedPow_def, abs_one]

/-- Signed real power with exponent `-1` is the extended reciprocal `z⁻¹` on `EReal`. -/
theorem signedPow_neg_one (z : EReal) : z.signedPow (-1) = z⁻¹ := by
  rw [signedPow_def, ENNReal.rpow_neg_one, EReal.sign_mul_inv_abs']

/-- Signed real power commutes with negation on `EReal` for every real exponent `p`. -/
@[simp, grind =]
theorem signedPow_neg (z : EReal) (p : ℝ) : (-z).signedPow p = -(z.signedPow p) := by
  rw [signedPow_def, signedPow_def, EReal.sign_neg, coe_sign_neg, EReal.abs_neg, EReal.neg_mul]

/-! ### Private sign and modulus helpers -/

private lemma abs_coe_ennreal (u : ℝ≥0∞) : (u : EReal).abs = u := by
  cases u with
  | top => rfl
  | coe x => simp [EReal.coe_nnreal_eq_coe_real, EReal.abs_def]

private lemma abs_coe_sign_of_ne_zero {s : SignType} (hs : s ≠ 0) : (s : EReal).abs = 1 := by
  cases s <;> simp_all [abs_one]

private lemma sign_coe_sign (s : SignType) : sign (s : EReal) = s := by
  cases s <;> simp

private lemma sign_signedPow_of_nonneg {p : ℝ} (hp : 0 ≤ p) (z : EReal) :
    sign (z.signedPow p) = sign z := by
  by_cases hz : z = 0
  · rw [hz, signedPow_zero]
  · have hpow : 0 < z.abs ^ p :=
      ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 (EReal.abs_eq_zero_iff.not.2 hz)) hp
    rw [signedPow_def, EReal.sign_mul, sign_coe_sign, sign_pos (EReal.coe_ennreal_pos.2 hpow),
      mul_one]

/-! ### Boundaries and finite real coercions -/

/-- Signed real power of `⊤` with positive exponent equals `⊤`. -/
theorem signedPow_top_of_pos {p : ℝ} (hp : 0 < p) : (⊤ : EReal).signedPow p = ⊤ := by
  simp [signedPow_def, ENNReal.top_rpow_of_pos hp]

/-- Signed real power of `⊥` with positive exponent equals `⊥`. -/
theorem signedPow_bot_of_pos {p : ℝ} (hp : 0 < p) : (⊥ : EReal).signedPow p = ⊥ := by
  rw [← neg_top, signedPow_neg, signedPow_top_of_pos hp, neg_top]

/-- Signed real power of `⊤` with negative exponent equals `0`. -/
theorem signedPow_top_of_neg {p : ℝ} (hp : p < 0) : (⊤ : EReal).signedPow p = 0 := by
  simp [signedPow_def, ENNReal.top_rpow_of_neg hp]

/-- Signed real power of `⊥` with negative exponent equals `0`. -/
theorem signedPow_bot_of_neg {p : ℝ} (hp : p < 0) : (⊥ : EReal).signedPow p = 0 := by
  rw [← neg_top, signedPow_neg, signedPow_top_of_neg hp, neg_zero]

/-- Signed real power of a coerced positive real equals the coerced real power for every
exponent `p : ℝ`. -/
theorem signedPow_coe_of_pos {x p : ℝ} (hx : 0 < x) :
    (x : EReal).signedPow p = ((x ^ p : ℝ) : EReal) := by
  rw [signedPow_def, EReal.sign_coe, sign_pos hx, SignType.coe_one, one_mul, EReal.abs_def,
    abs_of_pos hx, ENNReal.ofReal_rpow_of_pos hx, EReal.coe_ennreal_ofReal,
    max_eq_left (Real.rpow_nonneg hx.le p)]

/-- Signed real power of a coerced nonnegative real equals the coerced real power whenever
`p ≠ 0`. -/
theorem signedPow_coe_of_nonneg {x p : ℝ} (hx : 0 ≤ x) (hp : p ≠ 0) :
    (x : EReal).signedPow p = ((x ^ p : ℝ) : EReal) := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [EReal.coe_zero, signedPow_zero, Real.zero_rpow hp, EReal.coe_zero]
  · exact signedPow_coe_of_pos hpos

/-- Signed real power of a coerced negative real `x` equals `-(((-x) ^ p : ℝ) : EReal)` for every
exponent `p : ℝ`. -/
theorem signedPow_coe_of_neg {x p : ℝ} (hx : x < 0) :
    (x : EReal).signedPow p = -((((-x) ^ p : ℝ) : EReal)) := by
  rw [← neg_neg (x : EReal), signedPow_neg, ← EReal.coe_neg, signedPow_coe_of_pos (neg_pos.2 hx)]

/-- Signed real power of a coerced nonpositive real `x` equals `-(((-x) ^ p : ℝ) : EReal)`
whenever `p ≠ 0`. -/
theorem signedPow_coe_of_nonpos {x p : ℝ} (hx : x ≤ 0) (hp : p ≠ 0) :
    (x : EReal).signedPow p = -((((-x) ^ p : ℝ) : EReal)) := by
  rw [← neg_neg (x : EReal), signedPow_neg, ← EReal.coe_neg,
    signedPow_coe_of_nonneg (neg_nonneg.2 hx) hp]

/-! ### Modulus, sign, zero, and sign-order characterizations -/

/-- The modulus of `z.signedPow p` equals `z.abs ^ p` for every `z ≠ 0` and every `p : ℝ`. -/
theorem abs_signedPow_of_ne_zero {z : EReal} (hz : z ≠ 0) (p : ℝ) :
    (z.signedPow p).abs = z.abs ^ p := by
  rw [signedPow_def, EReal.abs_mul, abs_coe_sign_of_ne_zero (sign_ne_zero.2 hz), abs_coe_ennreal,
    one_mul]

/-- The modulus of `z.signedPow p` equals `z.abs ^ p` unconditionally when `0 < p`. -/
theorem abs_signedPow_of_pos {p : ℝ} (hp : 0 < p) (z : EReal) :
    (z.signedPow p).abs = z.abs ^ p := by
  by_cases hz : z = 0
  · simp [hz, ENNReal.zero_rpow_of_pos hp]
  · exact abs_signedPow_of_ne_zero hz p

/-- Taking a signed power with `0 < p` preserves the sign of every `z : EReal`. -/
theorem sign_signedPow_of_pos {p : ℝ} (hp : 0 < p) (z : EReal) :
    sign (z.signedPow p) = sign z :=
  sign_signedPow_of_nonneg hp.le z

/-- For `0 < p`, `z.signedPow p = 0` if and only if `z = 0`. -/
theorem signedPow_eq_zero_iff_of_pos {p : ℝ} (hp : 0 < p) {z : EReal} :
    z.signedPow p = 0 ↔ z = 0 := by
  rw [← sign_eq_zero_iff, sign_signedPow_of_pos hp, sign_eq_zero_iff]

/-- For `0 < p`, `0 < z.signedPow p` if and only if `0 < z`. -/
theorem signedPow_pos_iff_of_pos {p : ℝ} (hp : 0 < p) {z : EReal} :
    0 < z.signedPow p ↔ 0 < z := by
  rw [← sign_eq_one_iff, sign_signedPow_of_pos hp, sign_eq_one_iff]

/-- For `0 < p`, `0 ≤ z.signedPow p` if and only if `0 ≤ z`. -/
theorem signedPow_nonneg_iff_of_pos {p : ℝ} (hp : 0 < p) {z : EReal} :
    0 ≤ z.signedPow p ↔ 0 ≤ z := by
  rw [← sign_nonneg_iff, sign_signedPow_of_pos hp, sign_nonneg_iff]

/-- For `0 < p`, `z.signedPow p < 0` if and only if `z < 0`. -/
theorem signedPow_neg_iff_of_pos {p : ℝ} (hp : 0 < p) {z : EReal} :
    z.signedPow p < 0 ↔ z < 0 := by
  rw [← sign_eq_neg_one_iff, sign_signedPow_of_pos hp, sign_eq_neg_one_iff]

/-- For `0 < p`, `z.signedPow p ≤ 0` if and only if `z ≤ 0`. -/
theorem signedPow_nonpos_iff_of_pos {p : ℝ} (hp : 0 < p) {z : EReal} :
    z.signedPow p ≤ 0 ↔ z ≤ 0 := by
  rw [← sign_nonpos_iff, sign_signedPow_of_pos hp, sign_nonpos_iff]

/-- For `0 ≤ p`, `0 ≤ z.signedPow p` if and only if `0 ≤ z`. -/
theorem signedPow_nonneg_iff_of_nonneg {p : ℝ} (hp : 0 ≤ p) {z : EReal} :
    0 ≤ z.signedPow p ↔ 0 ≤ z := by
  rw [← sign_nonneg_iff, sign_signedPow_of_nonneg hp, sign_nonneg_iff]

/-! ### Multiplicativity, exponent composition, and strict monotonicity -/

/-- Signed real power distributes unconditionally over multiplication on `EReal`. -/
theorem signedPow_mul (a b : EReal) (p : ℝ) :
    (a * b).signedPow p = a.signedPow p * b.signedPow p := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp only [signedPow_def, EReal.sign_mul, SignType.coe_mul, EReal.abs_mul,
    ENNReal.mul_rpow_of_ne_zero (EReal.abs_eq_zero_iff.not.2 ha) (EReal.abs_eq_zero_iff.not.2 hb),
    EReal.coe_ennreal_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- Exponent composition `(z.signedPow a).signedPow b = z.signedPow (a * b)` holds for all
`z : EReal` and `b : ℝ` whenever `0 ≤ a`. -/
theorem signedPow_signedPow_of_nonneg (z : EReal) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (z.signedPow a).signedPow b = z.signedPow (a * b) := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [signedPow_def, sign_signedPow_of_nonneg ha, abs_signedPow_of_ne_zero hz a,
      ← ENNReal.rpow_mul, ← signedPow_def]

/-- Exponent composition `(z.signedPow a).signedPow b = z.signedPow (a * b)` holds for all
exponents `a, b : ℝ` whenever `z` is finite (`z ≠ ⊥` and `z ≠ ⊤`). -/
theorem signedPow_signedPow_of_ne_bot_ne_top {z : EReal} (hb : z ≠ ⊥) (ht : z ≠ ⊤) (a b : ℝ) :
    (z.signedPow a).signedPow b = z.signedPow (a * b) := by
  lift z to ℝ using ⟨ht, hb⟩
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [signedPow_coe_of_neg hz, signedPow_neg, signedPow_coe_of_pos (Real.rpow_pos_of_pos
      (neg_pos.2 hz) a), ← Real.rpow_mul (neg_pos.2 hz).le, signedPow_coe_of_neg hz]
  · simp
  · rw [signedPow_coe_of_pos hz, signedPow_coe_of_pos (Real.rpow_pos_of_pos hz a),
      ← Real.rpow_mul hz.le, signedPow_coe_of_pos hz]

/-- Composing `signedPow p` with `signedPow p⁻¹` is the identity on `EReal` for `0 < p`. -/
@[simp, grind =]
theorem signedPow_signedPow_inv (z : EReal) {p : ℝ} (hp : 0 < p) :
    (z.signedPow p).signedPow p⁻¹ = z := by
  rw [signedPow_signedPow_of_nonneg z hp.le p⁻¹, mul_inv_cancel₀ hp.ne', signedPow_one]

/-- Composing `signedPow p⁻¹` with `signedPow p` is the identity on `EReal` for `0 < p`. -/
@[simp, grind =]
theorem signedPow_inv_signedPow (z : EReal) {p : ℝ} (hp : 0 < p) :
    (z.signedPow p⁻¹).signedPow p = z := by
  rw [signedPow_signedPow_of_nonneg z (inv_pos.2 hp).le p, inv_mul_cancel₀ hp.ne', signedPow_one]

/-- Signed real power with positive exponent `0 < p` preserves and reflects `≤` on `EReal`. -/
theorem signedPow_le_signedPow_iff {p : ℝ} (hp : 0 < p) {a b : EReal} :
    a.signedPow p ≤ b.signedPow p ↔ a ≤ b := by
  rw [le_iff_sign, le_iff_sign, sign_signedPow_of_pos hp, sign_signedPow_of_pos hp,
    abs_signedPow_of_pos hp, abs_signedPow_of_pos hp, ENNReal.rpow_le_rpow_iff hp,
    ENNReal.rpow_le_rpow_iff hp]

/-- Signed real power with positive exponent `0 < p` preserves and reflects `<` on `EReal`. -/
theorem signedPow_lt_signedPow_iff {p : ℝ} (hp : 0 < p) {a b : EReal} :
    a.signedPow p < b.signedPow p ↔ a < b := by
  rw [← not_le, signedPow_le_signedPow_iff hp, not_le]

/-- Signed real power with positive exponent `0 < p` is injective on `EReal`. -/
theorem signedPow_eq_signedPow_iff {p : ℝ} (hp : 0 < p) {a b : EReal} :
    a.signedPow p = b.signedPow p ↔ a = b := by
  rw [le_antisymm_iff, signedPow_le_signedPow_iff hp, signedPow_le_signedPow_iff hp,
    ← le_antisymm_iff]

/-- Signed real power `z ↦ z.signedPow p` is strictly monotone on `EReal` for `0 < p`. -/
theorem signedPow_strictMono {p : ℝ} (hp : 0 < p) :
    StrictMono (fun z : EReal ↦ z.signedPow p) :=
  fun _ _ h ↦ (signedPow_lt_signedPow_iff hp).2 h

/-- Signed real power `z ↦ z.signedPow p` is injective on `EReal` for `0 < p`. -/
theorem signedPow_injective {p : ℝ} (hp : 0 < p) :
    Function.Injective (fun z : EReal ↦ z.signedPow p) :=
  fun _ _ h ↦ (signedPow_eq_signedPow_iff hp).1 h

/-! ### Order automorphisms and complete-lattice distributivity -/

/-- Signed real power `z ↦ z.signedPow p` (`0 < p`) as an order automorphism of `EReal`. -/
@[expose]
noncomputable def signedPowOrderIso (p : ℝ) (hp : 0 < p) : EReal ≃o EReal where
  toFun z := z.signedPow p
  invFun z := z.signedPow p⁻¹
  left_inv z := signedPow_signedPow_inv z hp
  right_inv z := signedPow_inv_signedPow z hp
  map_rel_iff' := signedPow_le_signedPow_iff hp

/-- Underlying function of `EReal.signedPowOrderIso`. -/
theorem signedPowOrderIso_def (p : ℝ) (hp : 0 < p) :
    ⇑(signedPowOrderIso p hp) = fun z ↦ z.signedPow p :=
  rfl

/-- Applying `EReal.signedPowOrderIso p hp` computes `z.signedPow p`. -/
@[simp, grind =]
theorem signedPowOrderIso_apply (p : ℝ) (hp : 0 < p) (z : EReal) :
    signedPowOrderIso p hp z = z.signedPow p :=
  rfl

/-- Applying `(EReal.signedPowOrderIso p hp).symm` computes `z.signedPow p⁻¹`. -/
@[simp, grind =]
theorem signedPowOrderIso_symm_apply (p : ℝ) (hp : 0 < p) (z : EReal) :
    (signedPowOrderIso p hp).symm z = z.signedPow p⁻¹ :=
  rfl

/-- The inverse of `EReal.signedPowOrderIso p hp` is `EReal.signedPowOrderIso p⁻¹`. -/
theorem signedPowOrderIso_symm (p : ℝ) (hp : 0 < p) :
    (signedPowOrderIso p hp).symm = signedPowOrderIso p⁻¹ (inv_pos.2 hp) := by
  ext z
  rfl

/-- Signed real power with exponent `1` gives the identity order automorphism on `EReal`. -/
@[simp]
theorem signedPowOrderIso_one (hp : (0 : ℝ) < 1) :
    signedPowOrderIso 1 hp = OrderIso.refl EReal := by
  ext z
  simp

/-- Signed-power order automorphisms compose covariantly in `OrderIso.trans` order: applying
exponent `a` then exponent `b` equals exponent `a * b`. -/
theorem signedPowOrderIso_trans {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (signedPowOrderIso a ha).trans (signedPowOrderIso b hb) =
      signedPowOrderIso (a * b) (mul_pos ha hb) := by
  ext z
  simp [signedPow_signedPow_of_nonneg z ha.le b]

/-- Signed real power with `0 < p` distributes unconditionally over indexed suprema in `EReal`. -/
theorem signedPow_iSup_of_pos {ι : Sort*} {p : ℝ} (hp : 0 < p) (f : ι → EReal) :
    (⨆ i, f i).signedPow p = ⨆ i, (f i).signedPow p := by
  simpa only [signedPowOrderIso_apply] using (signedPowOrderIso p hp).map_iSup f

/-- Signed real power with `0 < p` distributes unconditionally over indexed infima in `EReal`. -/
theorem signedPow_iInf_of_pos {ι : Sort*} {p : ℝ} (hp : 0 < p) (f : ι → EReal) :
    (⨅ i, f i).signedPow p = ⨅ i, (f i).signedPow p := by
  simpa only [signedPowOrderIso_apply] using (signedPowOrderIso p hp).map_iInf f

/-- Signed real power with `0 < p` distributes unconditionally over `sSup` in `EReal`. -/
theorem signedPow_sSup_of_pos {p : ℝ} (hp : 0 < p) (s : Set EReal) :
    (sSup s).signedPow p = ⨆ z ∈ s, z.signedPow p := by
  simpa only [signedPowOrderIso_apply] using (signedPowOrderIso p hp).map_sSup s

/-- Signed real power with `0 < p` distributes unconditionally over `sInf` in `EReal`. -/
theorem signedPow_sInf_of_pos {p : ℝ} (hp : 0 < p) (s : Set EReal) :
    (sInf s).signedPow p = ⨅ z ∈ s, z.signedPow p := by
  simpa only [signedPowOrderIso_apply] using (signedPowOrderIso p hp).map_sInf s

/-- Signed real power of `sSup s` with `0 < p` equals `sSup` of the image set. -/
theorem signedPow_sSup_image_of_pos {p : ℝ} (hp : 0 < p) (s : Set EReal) :
    (sSup s).signedPow p = sSup ((·.signedPow p) '' s) := by
  rw [signedPow_sSup_of_pos hp, sSup_image]

/-- Signed real power of `sInf s` with `0 < p` equals `sInf` of the image set. -/
theorem signedPow_sInf_image_of_pos {p : ℝ} (hp : 0 < p) (s : Set EReal) :
    (sInf s).signedPow p = sInf ((·.signedPow p) '' s) := by
  rw [signedPow_sInf_of_pos hp, sInf_image]

/-! ### Concrete evaluation and sharpness boundary witnesses -/

/-- Concrete nontrivial evaluation: `(-8 : EReal).signedPow (1 / 3) = -2`. -/
theorem signedPow_neg_eight_third :
    (-8 : EReal).signedPow (1 / 3 : ℝ) = (-2 : EReal) := by
  have hcoe : (-8 : EReal) = ((-8 : ℝ) : EReal) := rfl
  have hcube : (-(-8 : ℝ)) ^ (1 / 3 : ℝ) = 2 := by
    rw [neg_neg, show (8 : ℝ) = (2 : ℝ) ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hcoe, signedPow_coe_of_neg (by norm_num), hcube]
  rfl

/-- Sharpness boundary witness for exponent composition: at `z = ⊤`, `a = -1 < 0`, `b = 0`,
`((⊤).signedPow (-1)).signedPow 0 = 0 ≠ 1 = (⊤).signedPow ((-1) * 0)`, showing neither
`0 ≤ a` in `EReal.signedPow_signedPow_of_nonneg` nor `z ≠ ⊤` in
`EReal.signedPow_signedPow_of_ne_bot_ne_top` can be dropped. -/
theorem signedPow_top_neg_one_signedPow_zero_ne :
    ((⊤ : EReal).signedPow (-1)).signedPow 0 ≠ (⊤ : EReal).signedPow ((-1) * 0) := by
  rw [signedPow_top_of_neg (by norm_num), signedPow_zero, mul_zero, signedPow_zero_exp, sign_top,
    SignType.coe_one]
  exact zero_ne_one

/-- Sharpness boundary witness for real coercion at `x = 0`, `p = 0`:
`((0 : ℝ) : EReal).signedPow 0 = 0 ≠ 1 = ((0 ^ (0 : ℝ) : ℝ) : EReal)`, showing `p ≠ 0`
cannot be dropped in `EReal.signedPow_coe_of_nonneg` or `EReal.signedPow_coe_of_nonpos`. -/
theorem signedPow_zero_zero_ne_coe :
    ((0 : ℝ) : EReal).signedPow 0 ≠ (((0 : ℝ) ^ (0 : ℝ) : ℝ) : EReal) := by
  simp

end EReal

end
