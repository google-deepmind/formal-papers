/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Signed Real Cube Roots and Cardano's Formula for Depressed Cubics

Because `Real.rpow` is totalized via the complex principal branch on negative bases, `x ^ (1 / 3)`
fails to invert `x ↦ x ^ 3` on `(-∞, 0)`. This module defines the odd, order-preserving *signed
real cube root* `Real.signedCbrt : ℝ → ℝ` and develops its complete algebraic, order,
continuity, and differentiability API, including the order isomorphism
`Real.signedCbrtOrderIso : ℝ ≃o ℝ`.

Building on `Real.signedCbrt`, we formalize **Cardano's formula** for the depressed real cubic
`x ^ 3 + p * x + q = 0` with discriminant `Δ = -(4 * p ^ 3 + 27 * q ^ 2)` and radicand
`R = q ^ 2 / 4 + p ^ 3 / 27 = -Δ / 108`. Whenever `Δ ≤ 0` (equivalently `0 ≤ R`), the Cardano
expression `Real.cardanoRoot p q` is a real root of `Real.depressedCubic p q`; whenever `0 ≤ p` or
`Δ < 0`, it is the **unique** real root, with explicit `iff` and `∃!` characterizations. We also
prove joint continuity of `(p, q) ↦ Real.cardanoRoot p q` on `ℝ × ℝ` and record concrete
non-vacuity and sharpness witnesses in the regimes `Δ < 0`, `Δ = 0`, and `Δ > 0`.

## Main declarations

* `Real.signedCbrt`, `Real.signedCbrt_def`, `Real.signedCbrt_of_nonneg`, `Real.signedCbrt_of_neg`,
  `Real.signedCbrt_of_nonpos`, `Real.signedCbrt_zero`, `Real.signedCbrt_one`,
  `Real.signedCbrt_neg`, `Real.signedCbrt_pow_three`, `Real.signedCbrt_cube`,
  `Real.signedCbrt_mul`, `Real.signedCbrt_inv`, `Real.signedCbrt_div`, `Real.signedCbrt_pow`:
  definition and algebraic identities for the signed real cube root.
* `Real.signedCbrt_nonneg_iff`, `Real.signedCbrt_pos_iff`, `Real.signedCbrt_nonpos_iff`,
  `Real.signedCbrt_neg_iff`, `Real.signedCbrt_eq_zero_iff`, `Real.strictMono_signedCbrt`,
  `Real.signedCbrt_le_signedCbrt_iff`, `Real.signedCbrt_lt_signedCbrt_iff`,
  `Real.signedCbrt_injective`, `Real.signedCbrt_eq_iff`, `Real.signedCbrt_bijective`,
  `Real.signedCbrtOrderIso`, `Real.continuous_signedCbrt`, `Real.hasDerivAt_signedCbrt`,
  `Real.differentiableAt_signedCbrt`, `Real.deriv_signedCbrt`: order, bijectivity, continuity,
  and differentiability of `Real.signedCbrt`.
* `Real.depressedCubic`, `Real.depressedCubicDiscriminant`, `Real.depressedCubicRadicand`,
  `Real.cardanoRoot`, `Real.depressedCubicRadicand_eq_neg_discriminant_div`,
  `Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos`, `Real.cardanoRoot_eq_sub`:
  depressed cubic polynomial, discriminant, Cardano radicand, and Cardano root formula.
* `Real.depressedCubic_cardanoRoot`, `Real.cardanoRoot_eq_zero_of_q_eq_zero`,
  `Real.cardanoRoot_neg_q`, `Real.strictMono_depressedCubic`,
  `Real.depressedCubic_eq_zero_iff_eq_cardanoRoot`, `Real.existsUnique_depressedCubic_eq_zero`,
  `Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg`,
  `Real.existsUnique_depressedCubic_eq_zero_of_discriminant_neg`, `Real.continuous_cardanoRoot`:
  Cardano's root theorem, uniqueness characterizations for `0 ≤ p` and `Δ < 0`, and joint
  continuity.
* `Real.signedCbrt_neg_eight`, `Real.not_differentiableAt_signedCbrt_zero`,
  `Real.cardanoRoot_one_neg_two`, `Real.existsUnique_depressedCubic_neg_three_neg_four`,
  `Real.depressedCubic_neg_three_two_two_roots`, `Real.cardanoRoot_neg_three_two`,
  `Real.depressedCubic_neg_one_zero_three_roots`: concrete evaluations and sharpness witnesses
  separating `x ≠ 0` vs `x = 0` differentiability and the cubic regimes `Δ < 0`, `Δ = 0`, and
  `Δ > 0`.

## References

* Gustave Bainier, Benoit Marx, Jean-Christophe Ponsart, *Orthogonal Projection of Convex Sets
  with a Differentiable Boundary*, arXiv:2302.08937 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Signed real cube root -/

section SignedCbrt

/-- The odd, order-preserving *signed real cube root* of a real number `x`, equal to
`x ^ (1 / 3)` for `0 ≤ x` and `-((-x) ^ (1 / 3))` for `x < 0`. -/
noncomputable def signedCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

/-- Definitional expansion of `Real.signedCbrt`. -/
theorem signedCbrt_def (x : ℝ) :
    signedCbrt x = if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3)) := rfl

/-- Evaluation of `Real.signedCbrt` on nonnegative reals. -/
theorem signedCbrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) : signedCbrt x = x ^ ((1 : ℝ) / 3) :=
  ite_eq_left hx

/-- Evaluation of `Real.signedCbrt` on negative reals. -/
theorem signedCbrt_of_neg {x : ℝ} (hx : x < 0) : signedCbrt x = -((-x) ^ ((1 : ℝ) / 3)) :=
  ite_eq_right (not_le_of_gt hx)

/-- Evaluation of `Real.signedCbrt` on nonpositive reals. -/
theorem signedCbrt_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    signedCbrt x = -((-x) ^ ((1 : ℝ) / 3)) := by
  rcases hx.eq_or_lt with rfl | hlt
  · simp [signedCbrt_def]
  · exact signedCbrt_of_neg hlt

@[simp, grind =] theorem signedCbrt_zero : signedCbrt 0 = 0 := by
  simp [signedCbrt_def]

@[simp, grind =] theorem signedCbrt_one : signedCbrt 1 = 1 := by
  simp [signedCbrt_def]

@[simp, grind =] theorem signedCbrt_neg (x : ℝ) : signedCbrt (-x) = -signedCbrt x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [signedCbrt_of_neg hlt, signedCbrt_of_nonneg (by linarith), neg_neg]
  · simp
  · rw [signedCbrt_of_nonneg hgt.le, signedCbrt_of_neg (by linarith), neg_neg]

private lemma rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
  rw [← rpow_natCast (x ^ ((1 : ℝ) / 3)) 3, ← rpow_mul hx]
  norm_num

@[simp, grind =] theorem signedCbrt_pow_three (x : ℝ) : signedCbrt x ^ 3 = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedCbrt_of_nonneg hx, rpow_one_third_pow_three hx]
  · rw [signedCbrt_of_neg hx, neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num,
      show ((-x) ^ ((1 : ℝ) / 3)) ^ 3 = -x from rpow_one_third_pow_three (by linarith)]
    ring

@[simp, grind =] theorem signedCbrt_cube (x : ℝ) : signedCbrt (x ^ 3) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedCbrt_of_nonneg (pow_nonneg hx 3), ← rpow_natCast x 3, ← rpow_mul hx]
    norm_num
  · have hx' : 0 ≤ -x := by linarith
    have hneg : -(x ^ 3) = (-x) ^ 3 := by ring
    rw [signedCbrt_of_neg (Odd.pow_neg (by decide : Odd 3) hx), hneg, ← rpow_natCast (-x) 3,
      ← rpow_mul hx']
    norm_num

/-- `Real.signedCbrt` is multiplicative on all of `ℝ`. -/
theorem signedCbrt_mul (x y : ℝ) : signedCbrt (x * y) = signedCbrt x * signedCbrt y := by
  have hpow : (signedCbrt x * signedCbrt y) ^ 3 = x * y := by
    rw [mul_pow, signedCbrt_pow_three, signedCbrt_pow_three]
  rw [← hpow, signedCbrt_cube]

/-- `Real.signedCbrt` commutes with multiplicative inversion on all of `ℝ`. -/
@[simp, grind =] theorem signedCbrt_inv (x : ℝ) : signedCbrt x⁻¹ = (signedCbrt x)⁻¹ := by
  have hpow : (signedCbrt x)⁻¹ ^ 3 = x⁻¹ := by
    rw [inv_pow, signedCbrt_pow_three]
  rw [← hpow, signedCbrt_cube]

/-- `Real.signedCbrt` commutes with division on all of `ℝ`. -/
theorem signedCbrt_div (x y : ℝ) : signedCbrt (x / y) = signedCbrt x / signedCbrt y := by
  rw [div_eq_mul_inv, signedCbrt_mul, signedCbrt_inv, div_eq_mul_inv]

/-- `Real.signedCbrt` commutes with natural-number powers on all of `ℝ`. -/
theorem signedCbrt_pow (x : ℝ) (n : ℕ) : signedCbrt (x ^ n) = signedCbrt x ^ n := by
  have hpow : (signedCbrt x ^ n) ^ 3 = x ^ n := by
    rw [← pow_mul, mul_comm n 3, pow_mul, signedCbrt_pow_three]
  rw [← hpow, signedCbrt_cube]

/-- `Real.signedCbrt x` is nonnegative if and only if `0 ≤ x`. -/
@[simp, grind =] theorem signedCbrt_nonneg_iff {x : ℝ} : 0 ≤ signedCbrt x ↔ 0 ≤ x := by
  constructor
  · intro h
    simpa [signedCbrt_pow_three] using pow_nonneg h 3
  · intro h
    rw [signedCbrt_of_nonneg h]
    exact rpow_nonneg h _

/-- `Real.signedCbrt x` is positive if and only if `0 < x`. -/
@[simp, grind =] theorem signedCbrt_pos_iff {x : ℝ} : 0 < signedCbrt x ↔ 0 < x := by
  constructor
  · intro h
    simpa [signedCbrt_pow_three] using pow_pos h 3
  · intro h
    rw [signedCbrt_of_nonneg h.le]
    exact rpow_pos_of_pos h _

/-- `Real.signedCbrt x` is nonpositive if and only if `x ≤ 0`. -/
@[simp, grind =] theorem signedCbrt_nonpos_iff {x : ℝ} : signedCbrt x ≤ 0 ↔ x ≤ 0 := by
  rw [← neg_nonneg, ← signedCbrt_neg, signedCbrt_nonneg_iff, neg_nonneg]

/-- `Real.signedCbrt x` is negative if and only if `x < 0`. -/
@[simp, grind =] theorem signedCbrt_neg_iff {x : ℝ} : signedCbrt x < 0 ↔ x < 0 := by
  constructor
  · intro h
    simpa [signedCbrt_pow_three] using Odd.pow_neg (by decide : Odd 3) h
  · intro h
    rw [signedCbrt_of_neg h]
    linarith [rpow_pos_of_pos (show 0 < -x by linarith) ((1 : ℝ) / 3)]

/-- `Real.signedCbrt x` vanishes if and only if `x = 0`. -/
@[simp, grind =] theorem signedCbrt_eq_zero_iff {x : ℝ} : signedCbrt x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h3 : signedCbrt x ^ 3 = 0 := by rw [h]; norm_num
    simpa [signedCbrt_pow_three] using h3
  · rintro rfl
    exact signedCbrt_zero

/-- `Real.signedCbrt` is strictly increasing on `ℝ`. -/
theorem strictMono_signedCbrt : StrictMono signedCbrt := by
  intro a b hab
  by_contra hle
  push Not at hle
  have hcube : b ≤ a := by
    have hmono : StrictMono (fun t : ℝ ↦ t ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
    simpa [signedCbrt_pow_three] using hmono.monotone hle
  linarith

/-- Order equivalence for `Real.signedCbrt`: `signedCbrt a ≤ signedCbrt b ↔ a ≤ b`. -/
@[simp, grind =] theorem signedCbrt_le_signedCbrt_iff {a b : ℝ} :
    signedCbrt a ≤ signedCbrt b ↔ a ≤ b :=
  strictMono_signedCbrt.le_iff_le

/-- Strict order equivalence for `Real.signedCbrt`: `signedCbrt a < signedCbrt b ↔ a < b`. -/
@[simp, grind =] theorem signedCbrt_lt_signedCbrt_iff {a b : ℝ} :
    signedCbrt a < signedCbrt b ↔ a < b :=
  strictMono_signedCbrt.lt_iff_lt

/-- `Real.signedCbrt` is injective on `ℝ`. -/
theorem signedCbrt_injective : Function.Injective signedCbrt :=
  strictMono_signedCbrt.injective

/-- Equality characterization for `Real.signedCbrt`: `signedCbrt a = signedCbrt b ↔ a = b`. -/
@[simp, grind =] theorem signedCbrt_eq_iff {a b : ℝ} : signedCbrt a = signedCbrt b ↔ a = b :=
  signedCbrt_injective.eq_iff

/-- `Real.signedCbrt` is bijective on `ℝ` (with inverse `x ↦ x ^ 3`). -/
theorem signedCbrt_bijective : Function.Bijective signedCbrt :=
  ⟨signedCbrt_injective, fun y ↦ ⟨y ^ 3, signedCbrt_cube y⟩⟩

/-- Order isomorphism `ℝ ≃o ℝ` sending `x` to `Real.signedCbrt x`, with inverse
`x ↦ x ^ 3`. -/
noncomputable def signedCbrtOrderIso : ℝ ≃o ℝ where
  toFun := signedCbrt
  invFun x := x ^ 3
  left_inv := signedCbrt_pow_three
  right_inv := signedCbrt_cube
  map_rel_iff' := strictMono_signedCbrt.le_iff_le

/-- Definitional expansion of `Real.signedCbrtOrderIso`. -/
theorem signedCbrtOrderIso_def :
    signedCbrtOrderIso =
      ⟨⟨signedCbrt, fun x ↦ x ^ 3, signedCbrt_pow_three, signedCbrt_cube⟩,
        strictMono_signedCbrt.le_iff_le⟩ := rfl

@[simp, grind =] theorem signedCbrtOrderIso_apply (x : ℝ) :
    signedCbrtOrderIso x = signedCbrt x := rfl

@[simp, grind =] theorem signedCbrtOrderIso_symm_apply (x : ℝ) :
    signedCbrtOrderIso.symm x = x ^ 3 := rfl

/-- `Real.signedCbrt` is continuous on `ℝ`. -/
theorem continuous_signedCbrt : Continuous signedCbrt := by
  have hfun : signedCbrt = fun x : ℝ ↦
      if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3)) := rfl
  rw [hfun]
  have h1 : Continuous (fun x : ℝ ↦ x ^ ((1 : ℝ) / 3)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by norm_num))
  have h2 : Continuous (fun x : ℝ ↦ -((-x) ^ ((1 : ℝ) / 3))) :=
    (continuous_neg.rpow_const (fun _ ↦ Or.inr (by norm_num))).neg
  refine Continuous.if_le h1 h2 continuous_const continuous_id ?_
  intro x hx
  have hx0 : x = 0 := hx.symm
  simp [hx0]

private lemma rpow_neg_two_thirds_mul_sq {y : ℝ} (hy : 0 < y) :
    y ^ (((1 : ℝ) / 3) - 1) * (y ^ ((1 : ℝ) / 3)) ^ 2 = 1 := by
  rw [← rpow_natCast (y ^ ((1 : ℝ) / 3)) 2, ← rpow_mul hy.le, ← rpow_add hy]
  norm_num

/-- Derivative of `Real.signedCbrt` at every nonzero real `x ≠ 0`:
`d/dx signedCbrt x = 1 / (3 * signedCbrt x ^ 2)`. -/
theorem hasDerivAt_signedCbrt {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt signedCbrt (1 / (3 * signedCbrt x ^ 2)) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : signedCbrt =ᶠ[nhds x] fun t : ℝ ↦ -((-t) ^ ((1 : ℝ) / 3)) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      exact signedCbrt_of_neg ht
    have hpos : 0 < -x := by linarith
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3))
        (((1 : ℝ) / 3) * (-x) ^ (((1 : ℝ) / 3) - 1)) (-x) :=
      hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp : HasDerivAt (fun t : ℝ ↦ -((-t) ^ ((1 : ℝ) / 3)))
        (-((((1 : ℝ) / 3) * (-x) ^ (((1 : ℝ) / 3) - 1)) * (-1))) x :=
      (hpow.comp x (hasDerivAt_id x).neg).neg
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    have hmul := rpow_neg_two_thirds_mul_sq hpos
    have hsq_pos : 0 < ((-x) ^ ((1 : ℝ) / 3)) ^ 2 := pow_pos (rpow_pos_of_pos hpos _) 2
    rw [signedCbrt_of_neg hlt, neg_sq]
    have hden : 3 * ((-x) ^ ((1 : ℝ) / 3)) ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    linarith [hmul]
  · have hev : signedCbrt =ᶠ[nhds x] fun t : ℝ ↦ t ^ ((1 : ℝ) / 3) := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      exact signedCbrt_of_nonneg (le_of_lt ht)
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3))
        (((1 : ℝ) / 3) * x ^ (((1 : ℝ) / 3) - 1)) x :=
      hasDerivAt_rpow_const (Or.inl hgt.ne')
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    have hmul := rpow_neg_two_thirds_mul_sq hgt
    have hsq_pos : 0 < (x ^ ((1 : ℝ) / 3)) ^ 2 := pow_pos (rpow_pos_of_pos hgt _) 2
    rw [signedCbrt_of_nonneg hgt.le]
    have hden : 3 * (x ^ ((1 : ℝ) / 3)) ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    linarith [hmul]

/-- `Real.signedCbrt` is differentiable at every nonzero real `x ≠ 0`. -/
theorem differentiableAt_signedCbrt {x : ℝ} (hx : x ≠ 0) : DifferentiableAt ℝ signedCbrt x :=
  (hasDerivAt_signedCbrt hx).differentiableAt

/-- Explicit derivative formula `deriv Real.signedCbrt x = 1 / (3 * signedCbrt x ^ 2)` for
`x ≠ 0`. -/
theorem deriv_signedCbrt {x : ℝ} (hx : x ≠ 0) :
    deriv signedCbrt x = 1 / (3 * signedCbrt x ^ 2) :=
  (hasDerivAt_signedCbrt hx).deriv

end SignedCbrt

/-! ### Depressed cubic polynomial and Cardano's formula -/

section DepressedCubic

/-- Evaluation of the depressed real cubic polynomial `x ↦ x ^ 3 + p * x + q`. -/
def depressedCubic (p q x : ℝ) : ℝ :=
  x ^ 3 + p * x + q

/-- Definitional expansion of `Real.depressedCubic`. -/
theorem depressedCubic_def (p q x : ℝ) : depressedCubic p q x = x ^ 3 + p * x + q := rfl

@[simp, grind =] theorem depressedCubic_zero (p q : ℝ) : depressedCubic p q 0 = q := by
  simp [depressedCubic_def]

/-- Discriminant `Δ = -(4 * p ^ 3 + 27 * q ^ 2)` of the depressed cubic `x ^ 3 + p * x + q`. -/
def depressedCubicDiscriminant (p q : ℝ) : ℝ :=
  -(4 * p ^ 3 + 27 * q ^ 2)

/-- Definitional expansion of `Real.depressedCubicDiscriminant`. -/
theorem depressedCubicDiscriminant_def (p q : ℝ) :
    depressedCubicDiscriminant p q = -(4 * p ^ 3 + 27 * q ^ 2) := rfl

/-- Cardano radicand `R = q ^ 2 / 4 + p ^ 3 / 27` under the square root in Cardano's formula. -/
noncomputable def depressedCubicRadicand (p q : ℝ) : ℝ :=
  q ^ 2 / 4 + p ^ 3 / 27

/-- Definitional expansion of `Real.depressedCubicRadicand`. -/
theorem depressedCubicRadicand_def (p q : ℝ) :
    depressedCubicRadicand p q = q ^ 2 / 4 + p ^ 3 / 27 := rfl

/-- Exact algebraic relation `R = -Δ / 108` between the Cardano radicand and the depressed cubic
discriminant. -/
theorem depressedCubicRadicand_eq_neg_discriminant_div (p q : ℝ) :
    depressedCubicRadicand p q = -depressedCubicDiscriminant p q / 108 := by
  rw [depressedCubicRadicand_def, depressedCubicDiscriminant_def]
  ring

/-- The Cardano radicand `q ^ 2 / 4 + p ^ 3 / 27` is nonnegative if and only if the depressed
cubic discriminant `-(4 * p ^ 3 + 27 * q ^ 2)` is nonpositive. -/
theorem depressedCubicRadicand_nonneg_iff_discriminant_nonpos (p q : ℝ) :
    0 ≤ depressedCubicRadicand p q ↔ depressedCubicDiscriminant p q ≤ 0 := by
  rw [depressedCubicRadicand_eq_neg_discriminant_div]
  constructor <;> intro h <;> linarith

/-- **Cardano's root formula** for the depressed cubic `x ^ 3 + p * x + q = 0`, using
`Real.signedCbrt` to avoid negative-base `Real.rpow` branch defects. -/
noncomputable def cardanoRoot (p q : ℝ) : ℝ :=
  signedCbrt (-q / 2 + √(depressedCubicRadicand p q)) +
    signedCbrt (-q / 2 - √(depressedCubicRadicand p q))

/-- Definitional expansion of `Real.cardanoRoot`. -/
theorem cardanoRoot_def (p q : ℝ) :
    cardanoRoot p q =
      signedCbrt (-q / 2 + √(depressedCubicRadicand p q)) +
        signedCbrt (-q / 2 - √(depressedCubicRadicand p q)) := rfl

/-- Difference form of `Real.cardanoRoot` obtained from oddness of `Real.signedCbrt`. -/
theorem cardanoRoot_eq_sub (p q : ℝ) :
    cardanoRoot p q =
      signedCbrt (-q / 2 + √(depressedCubicRadicand p q)) -
        signedCbrt (q / 2 + √(depressedCubicRadicand p q)) := by
  rw [cardanoRoot_def, sub_eq_add_neg (signedCbrt _)]
  congr 1
  rw [← signedCbrt_neg]
  congr 1
  ring

/-- **Cardano's formula**: whenever the discriminant satisfies
`depressedCubicDiscriminant p q ≤ 0` (equivalently `0 ≤ q ^ 2 / 4 + p ^ 3 / 27`),
`Real.cardanoRoot p q` is a real root of `x ^ 3 + p * x + q = 0`. -/
theorem depressedCubic_cardanoRoot {p q : ℝ} (hΔ : depressedCubicDiscriminant p q ≤ 0) :
    depressedCubic p q (cardanoRoot p q) = 0 := by
  have hR : 0 ≤ depressedCubicRadicand p q :=
    (depressedCubicRadicand_nonneg_iff_discriminant_nonpos p q).mpr hΔ
  set s := √(depressedCubicRadicand p q)
  set u := signedCbrt (-q / 2 + s)
  set v := signedCbrt (-q / 2 - s)
  have hu3 : u ^ 3 = -q / 2 + s := signedCbrt_pow_three _
  have hv3 : v ^ 3 = -q / 2 - s := signedCbrt_pow_three _
  have hs2 : s ^ 2 = depressedCubicRadicand p q := sq_sqrt hR
  have huv_prod : (-q / 2 + s) * (-q / 2 - s) = (-p / 3) ^ 3 := by
    calc
      (-q / 2 + s) * (-q / 2 - s) = q ^ 2 / 4 - s ^ 2 := by ring
      _ = q ^ 2 / 4 - (q ^ 2 / 4 + p ^ 3 / 27) := by rw [hs2, depressedCubicRadicand_def]
      _ = (-p / 3) ^ 3 := by ring
  have huv : u * v = -p / 3 := by
    rw [← signedCbrt_mul, huv_prod, signedCbrt_cube]
  rw [depressedCubic_def, cardanoRoot_def]
  change (u + v) ^ 3 + p * (u + v) + q = 0
  calc
    (u + v) ^ 3 + p * (u + v) + q
        = u ^ 3 + v ^ 3 + (3 * (u * v) + p) * (u + v) + q := by ring
    _ = (-q / 2 + s) + (-q / 2 - s) + (3 * (-p / 3) + p) * (u + v) + q := by
      rw [hu3, hv3, huv]
    _ = 0 := by ring

/-- Odd symmetry of `Real.cardanoRoot` in the constant term `q`:
`cardanoRoot p (-q) = -cardanoRoot p q`. -/
theorem cardanoRoot_neg_q (p q : ℝ) : cardanoRoot p (-q) = -cardanoRoot p q := by
  have hR : depressedCubicRadicand p (-q) = depressedCubicRadicand p q := by
    rw [depressedCubicRadicand_def, depressedCubicRadicand_def]
    ring
  rw [cardanoRoot_def, cardanoRoot_def, hR]
  have h1 : -(-q) / 2 + √(depressedCubicRadicand p q) =
      -(-q / 2 - √(depressedCubicRadicand p q)) := by ring
  have h2 : -(-q) / 2 - √(depressedCubicRadicand p q) =
      -(-q / 2 + √(depressedCubicRadicand p q)) := by ring
  rw [h1, h2, signedCbrt_neg, signedCbrt_neg]
  ring

/-- For `0 ≤ p`, the depressed cubic `x ↦ x ^ 3 + p * x + q` is strictly increasing on `ℝ`. -/
theorem strictMono_depressedCubic {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    StrictMono (depressedCubic p q) := by
  intro a b hab
  rw [depressedCubic_def, depressedCubic_def]
  have hcube : a ^ 3 < b ^ 3 := Odd.strictMono_pow (by decide : Odd 3) hab
  have hlin : p * a ≤ p * b := mul_le_mul_of_nonneg_left hab.le hp
  linarith

/-- Whenever `0 ≤ p`, `Real.cardanoRoot p q` is the unique real solution of
`x ^ 3 + p * x + q = 0`, expressed as an equivalence. -/
theorem depressedCubic_eq_zero_iff_eq_cardanoRoot {p : ℝ} (hp : 0 ≤ p) (q x : ℝ) :
    depressedCubic p q x = 0 ↔ x = cardanoRoot p q := by
  have hΔ : depressedCubicDiscriminant p q ≤ 0 := by
    rw [depressedCubicDiscriminant_def]
    have hp3 : 0 ≤ 4 * p ^ 3 := by positivity
    have hq2 : 0 ≤ 27 * q ^ 2 := by positivity
    linarith
  have hroot : depressedCubic p q (cardanoRoot p q) = 0 := depressedCubic_cardanoRoot hΔ
  constructor
  · intro hx
    exact (strictMono_depressedCubic hp q).injective (hx.trans hroot.symm)
  · rintro rfl
    exact hroot

/-- When `0 ≤ p`, `Real.cardanoRoot p 0 = 0`, matching the unique real root of
`x ^ 3 + p * x = 0`. -/
theorem cardanoRoot_eq_zero_of_q_eq_zero {p : ℝ} (hp : 0 ≤ p) : cardanoRoot p 0 = 0 :=
  ((depressedCubic_eq_zero_iff_eq_cardanoRoot hp 0 0).mp (depressedCubic_zero p 0)).symm

/-- Whenever `0 ≤ p`, the depressed cubic `x ^ 3 + p * x + q = 0` has a unique real root. -/
theorem existsUnique_depressedCubic_eq_zero {p : ℝ} (hp : 0 ≤ p) (q : ℝ) :
    ∃! x : ℝ, depressedCubic p q x = 0 :=
  ⟨cardanoRoot p q,
    (depressedCubic_eq_zero_iff_eq_cardanoRoot hp q _).mpr rfl,
    fun x hx ↦ (depressedCubic_eq_zero_iff_eq_cardanoRoot hp q x).mp hx⟩

private lemma depressedCubic_sub_factor (p q x r : ℝ) :
    depressedCubic p q x - depressedCubic p q r = (x - r) * (x ^ 2 + r * x + r ^ 2 + p) := by
  rw [depressedCubic_def, depressedCubic_def]
  ring

private lemma quadratic_factor_pos_of_discriminant_neg {p q r : ℝ}
    (hΔ : depressedCubicDiscriminant p q < 0) (hr : depressedCubic p q r = 0) (x : ℝ) :
    0 < x ^ 2 + r * x + r ^ 2 + p := by
  have h4p3 : 0 < 4 * p ^ 3 + 27 * q ^ 2 := by
    rw [depressedCubicDiscriminant_def] at hΔ
    linarith
  have hq : q = -(r ^ 3 + p * r) := by
    rw [depressedCubic_def] at hr
    linarith
  have hfactor : 4 * p ^ 3 + 27 * q ^ 2 = (3 * r ^ 2 + 4 * p) * (3 * r ^ 2 + p) ^ 2 := by
    rw [hq]
    ring
  have h3r2 : 0 < 3 * r ^ 2 + 4 * p := by
    have hprod : 0 < (3 * r ^ 2 + 4 * p) * (3 * r ^ 2 + p) ^ 2 := hfactor ▸ h4p3
    have hsq_nonneg : 0 ≤ (3 * r ^ 2 + p) ^ 2 := sq_nonneg _
    rcases hsq_nonneg.eq_or_lt with hzero | hsq_pos
    · rw [← hzero, mul_zero] at hprod
      exact (lt_irrefl 0 hprod).elim
    · exact pos_of_mul_pos_left hprod hsq_pos.le
  have hquad : x ^ 2 + r * x + r ^ 2 + p = (x + r / 2) ^ 2 + (3 * r ^ 2 + 4 * p) / 4 := by
    ring
  rw [hquad]
  nlinarith [sq_nonneg (x + r / 2)]

/-- Whenever the discriminant is strictly negative (`depressedCubicDiscriminant p q < 0`),
`Real.cardanoRoot p q` is the unique real root of `x ^ 3 + p * x + q = 0`, even when `p < 0`. -/
theorem depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg {p q : ℝ}
    (hΔ : depressedCubicDiscriminant p q < 0) (x : ℝ) :
    depressedCubic p q x = 0 ↔ x = cardanoRoot p q := by
  have hroot : depressedCubic p q (cardanoRoot p q) = 0 := depressedCubic_cardanoRoot hΔ.le
  constructor
  · intro hx
    have hdiff : (x - cardanoRoot p q) *
        (x ^ 2 + cardanoRoot p q * x + cardanoRoot p q ^ 2 + p) = 0 := by
      rw [← depressedCubic_sub_factor p q x (cardanoRoot p q), hx, hroot, sub_zero]
    have hpos : 0 < x ^ 2 + cardanoRoot p q * x + cardanoRoot p q ^ 2 + p :=
      quadratic_factor_pos_of_discriminant_neg hΔ hroot x
    have hsub : x - cardanoRoot p q = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right hpos.ne'
    linarith
  · rintro rfl
    exact hroot

/-- Whenever `depressedCubicDiscriminant p q < 0`, the depressed cubic `x ^ 3 + p * x + q = 0`
has a unique real root. -/
theorem existsUnique_depressedCubic_eq_zero_of_discriminant_neg {p q : ℝ}
    (hΔ : depressedCubicDiscriminant p q < 0) :
    ∃! x : ℝ, depressedCubic p q x = 0 :=
  ⟨cardanoRoot p q,
    (depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ _).mpr rfl,
    fun x hx ↦ (depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hΔ x).mp hx⟩

/-- Joint continuity of Cardano's root `(p, q) ↦ Real.cardanoRoot p q` on `ℝ × ℝ`. -/
theorem continuous_cardanoRoot : Continuous (fun pq : ℝ × ℝ ↦ cardanoRoot pq.1 pq.2) := by
  have hR : Continuous (fun pq : ℝ × ℝ ↦ depressedCubicRadicand pq.1 pq.2) := by
    have hfun : (fun pq : ℝ × ℝ ↦ depressedCubicRadicand pq.1 pq.2) =
        fun pq : ℝ × ℝ ↦ pq.2 ^ 2 / 4 + pq.1 ^ 3 / 27 := by
      funext pq
      exact depressedCubicRadicand_def pq.1 pq.2
    rw [hfun]
    fun_prop
  have hs : Continuous (fun pq : ℝ × ℝ ↦ √(depressedCubicRadicand pq.1 pq.2)) :=
    continuous_sqrt.comp hR
  have h1 : Continuous (fun pq : ℝ × ℝ ↦
      signedCbrt (-pq.2 / 2 + √(depressedCubicRadicand pq.1 pq.2))) :=
    continuous_signedCbrt.comp ((continuous_snd.neg.div_const 2).add hs)
  have h2 : Continuous (fun pq : ℝ × ℝ ↦
      signedCbrt (-pq.2 / 2 - √(depressedCubicRadicand pq.1 pq.2))) :=
    continuous_signedCbrt.comp ((continuous_snd.neg.div_const 2).sub hs)
  exact h1.add h2

end DepressedCubic

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete negative-argument evaluation witness showing that `Real.signedCbrt` properly inverts
cubing on negative reals: `signedCbrt (-8) = -2`. -/
theorem signedCbrt_neg_eight : signedCbrt (-8) = -2 := by
  rw [show (-8 : ℝ) = (-2) ^ 3 by norm_num, signedCbrt_cube]

/-- Sharpness witness for `Real.hasDerivAt_signedCbrt`: `Real.signedCbrt` is not differentiable
at `0` because the difference quotients `signedCbrt (t ^ 3) / t ^ 3 = t ^ (-2)` diverge as
`t → 0`. -/
theorem not_differentiableAt_signedCbrt_zero : ¬ DifferentiableAt ℝ signedCbrt 0 := by
  intro hdiff
  set L := deriv signedCbrt 0
  have hL : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (signedCbrt (0 + t) - signedCbrt 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    hdiff.hasDerivAt.tendsto_slope_zero_right
  have hbound : ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      x⁻¹ • (signedCbrt (0 + x) - signedCbrt 0) < |L| + 1 :=
    hL.eventually (Iio_mem_nhds (by linarith [le_abs_self L]))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hmem⟩ := hbound
  set t := min (δ / 2) (1 / (|L| + 2))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_le_one : t ≤ 1 := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_one (by positivity)]
    linarith [abs_nonneg L]
  have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
  have ht3_lt : t ^ 3 < δ := by
    have h1 : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
    have h2 : t ≤ δ / 2 := min_le_left _ _
    linarith
  have hlt := hmem (y := t ^ 3) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht3_pos]
    exact ht3_lt) ht3_pos
  have hval : (t ^ 3)⁻¹ • (signedCbrt (0 + t ^ 3) - signedCbrt 0) = 1 / t ^ 2 := by
    rw [zero_add, signedCbrt_cube, signedCbrt_zero, sub_zero, smul_eq_mul]
    field_simp [ht_pos.ne']
  rw [hval] at hlt
  have hinv : |L| + 2 ≤ 1 / t := by
    rw [le_div_iff₀ ht_pos]
    have ht_le : t ≤ 1 / (|L| + 2) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left ht_le (show 0 ≤ |L| + 2 by positivity)
    rwa [mul_one_div_cancel (by positivity)] at hmul
  have hinv_le : 1 / t ≤ 1 / t ^ 2 := by
    rw [div_le_div_iff₀ ht_pos (pow_pos ht_pos 2)]
    nlinarith
  linarith

/-- Concrete evaluation witness (`Δ = -112 < 0`): `cardanoRoot 1 (-2) = 1`, matching the unique
real root of `x ^ 3 + x - 2 = 0`. -/
theorem cardanoRoot_one_neg_two : cardanoRoot 1 (-2) = 1 := by
  have hroot : depressedCubic 1 (-2) 1 = 0 := by
    rw [depressedCubic_def]
    norm_num
  exact ((depressedCubic_eq_zero_iff_eq_cardanoRoot (by norm_num : (0 : ℝ) ≤ 1) (-2) 1).mp
    hroot).symm

/-- Concrete negative-`p` unique-root witness (`p = -3, q = -4`, `Δ = -324 < 0`): even with
`p < 0`, `cardanoRoot (-3) (-4)` is the unique real root of `x ^ 3 - 3 * x - 4 = 0`. -/
theorem existsUnique_depressedCubic_neg_three_neg_four :
    depressedCubicDiscriminant (-3) (-4) = -324 ∧
      ∃! x : ℝ, depressedCubic (-3) (-4) x = 0 := by
  have hΔ : depressedCubicDiscriminant (-3) (-4) = -324 := by
    rw [depressedCubicDiscriminant_def]
    norm_num
  exact ⟨hΔ, existsUnique_depressedCubic_eq_zero_of_discriminant_neg (by linarith)⟩

/-- Boundary sharpness witness (`Δ = 0`): for `p = -3, q = 2`, the discriminant vanishes,
`cardanoRoot (-3) 2 = -2`, and `x ^ 3 - 3 * x + 2 = (x - 1) ^ 2 * (x + 2)` admits two distinct
real roots `1` and `-2`, showing that `Δ < 0` cannot be weakened to `Δ ≤ 0` in the uniqueness
theorem. -/
theorem depressedCubic_neg_three_two_two_roots :
    depressedCubicDiscriminant (-3) 2 = 0 ∧
      depressedCubic (-3) 2 1 = 0 ∧
      depressedCubic (-3) 2 (-2) = 0 ∧
      (1 : ℝ) ≠ -2 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [depressedCubicDiscriminant_def]; norm_num
  · rw [depressedCubic_def]; norm_num
  · rw [depressedCubic_def]; norm_num

/-- At the boundary discriminant case `p = -3, q = 2` (`Δ = 0`), Cardano's formula evaluates to the
simple root `-2`. -/
theorem cardanoRoot_neg_three_two : cardanoRoot (-3) 2 = -2 := by
  have hR : depressedCubicRadicand (-3) 2 = 0 := by
    rw [depressedCubicRadicand_def]
    norm_num
  rw [cardanoRoot_def, hR, sqrt_zero]
  norm_num

/-- Casus irreducibilis sharpness witness (`Δ = 4 > 0`): for `p = -1, q = 0`, the discriminant is
strictly positive and `x ^ 3 - x` has three distinct real roots `-1`, `0`, and `1`. -/
theorem depressedCubic_neg_one_zero_three_roots :
    depressedCubicDiscriminant (-1) 0 = 4 ∧
      depressedCubic (-1) 0 (-1) = 0 ∧
      depressedCubic (-1) 0 0 = 0 ∧
      depressedCubic (-1) 0 1 = 0 ∧
      (-1 : ℝ) ≠ 0 ∧ (0 : ℝ) ≠ 1 ∧ (-1 : ℝ) ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · rw [depressedCubicDiscriminant_def]; norm_num
  · rw [depressedCubic_def]; norm_num
  · rw [depressedCubic_def]; norm_num
  · rw [depressedCubic_def]; norm_num

end Witnesses

end Real
