module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Higher Derivatives of `(1 + t ^ 2)⁻¹` and `Real.arctan`

This module develops closed-form complex, algebraic, and trigonometric representations together
with sharp magnitude bounds for the iterated derivatives of `(1 - z ^ 2)⁻¹`, `(1 + t ^ 2)⁻¹`, and
`Real.arctan`.

## Main declarations

* `iteratedDeriv_inv`, `iteratedDeriv_inv_sub`, `iteratedDeriv_inv_const_sub`,
  `iteratedDeriv_inv_add`, `iteratedDeriv_inv_const_add`, `iteratedDeriv_inv_one_sub_sq`:
  exact closed forms for iterated derivatives of reciprocal affine functions and `(1 - z ^ 2)⁻¹`
  over a nontrivially normed field.
* `Real.contDiff_inv_one_add_sq`, `Real.iteratedDeriv_arctan_succ`,
  `Real.iteratedDeriv_inv_one_add_sq_eq_complex`,
  `Real.iteratedDeriv_inv_one_add_sq_eq_complex_one_sub`,
  `Real.iteratedDeriv_arctan_eq_complex`, `Real.iteratedDeriv_arctan_eq_complex_one_sub`,
  `Real.iteratedDeriv_div_one_add_mul_sq`, `Real.iteratedDeriv_arctan_comp_mul`,
  `Real.iteratedDeriv_inv_one_add_sq_zero`, `Real.iteratedDeriv_inv_one_add_sq_zero_even`,
  `Real.iteratedDeriv_inv_one_add_sq_zero_odd`, `Real.iteratedDeriv_arctan_zero`:
  smoothness, complex partial-fraction formulas, scaled derivatives, and origin values.
* `Real.abs_iteratedDeriv_inv_one_add_sq_le_div_sqrt_pow`,
  `Real.abs_iteratedDeriv_inv_one_add_sq_le_factorial`,
  `Real.abs_iteratedDeriv_arctan_le_div_sqrt_pow`,
  `Real.abs_iteratedDeriv_div_one_add_mul_sq_le`,
  `Real.abs_iteratedDeriv_div_one_add_mul_sq_le_factorial`:
  derivative magnitude bounds.
* `Real.arctanDerivNumPoly`, `Real.arctanDerivNumPoly_def`, `Real.arctanDerivNumPoly_zero`,
  `Real.arctanDerivNumPoly_one`, `Real.arctanDerivNumPoly_two`, `Real.arctanDerivNumPoly_three`,
  `Real.arctanDerivNumPoly_succ`, `Real.arctanDerivNumPoly_ne_zero`,
  `Real.natDegree_arctanDerivNumPoly`, `Real.natDegree_arctanDerivNumPoly_lt`,
  `Real.leadingCoeff_arctanDerivNumPoly`, `Real.iteratedDeriv_arctan_eq_eval_div`:
  exact real numerator polynomials for higher derivatives of `Real.arctan`.
* `Real.nonnegSign`, `Real.nonnegSign_def`, `Real.nonnegSign_of_nonneg`,
  `Real.nonnegSign_of_neg`, `Real.nonnegSign_zero`, `Real.nonnegSign_sq`,
  `Real.abs_nonnegSign`, `Real.nonnegSign_mul_self`, `Real.nonnegSign_eq_one_iff`,
  `Real.nonnegSign_eq_neg_one_iff`, `Real.nonnegSign_neg_of_ne_zero`,
  `Real.iteratedDeriv_arctan_eq_sin_mul_pi_div_two_sub_arctan`,
  `Real.iteratedDeriv_arctan_eq_sin_mul_arcsin`,
  `Real.iteratedDeriv_arctan_eq_nonnegSign_neg_mul_sin_arcsin`,
  `Real.iteratedDeriv_arctan_eq_sin_mul_arcsin_of_nonneg`,
  `Real.iteratedDeriv_arctan_eq_sin_mul_arctan_inv`,
  `Real.iteratedDeriv_arctan_eq_sin_mul_arctan_inv_of_pos`:
  the `{1, -1}`-valued sign function and Adegoke--Layeni--Lampret trigonometric formulas.
* `Real.iteratedDeriv_arctan_one`, `Real.iteratedDeriv_arctan_two`,
  `Real.iteratedDeriv_arctan_three`, `Real.abs_iteratedDeriv_inv_one_add_sq_zero_even`:
  explicit low-order evaluations and sharpness witnesses.
-/

@[expose] public section

open Filter Topology
open scoped Nat

/-! ### General reciprocal and `(1 - z ^ 2)⁻¹` iterated derivatives -/

section ReciprocalIteratedDeriv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The `n`-th derivative of `w ↦ w⁻¹` at a nonzero point `z` equals
`(-1) ^ n * n! * z⁻¹ ^ (n + 1)`. -/
theorem iteratedDeriv_inv {z : 𝕜} (hz : z ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun w : 𝕜 ↦ w⁻¹) z = (-1 : 𝕜) ^ n * (n ! : 𝕜) * z⁻¹ ^ (n + 1) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hev : iteratedDeriv n (fun w : 𝕜 ↦ w⁻¹) =ᶠ[𝓝 z]
        fun w : 𝕜 ↦ (-1 : 𝕜) ^ n * (n ! : 𝕜) * w⁻¹ ^ (n + 1) := by
      filter_upwards [eventually_ne_nhds hz] with w hw using ih hw
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hpow : HasDerivAt (fun w : 𝕜 ↦ w⁻¹ ^ (n + 1))
        (-((n + 1 : ℕ) : 𝕜) * z⁻¹ ^ (n + 2)) z := by
      convert (hasDerivAt_inv hz).pow (n + 1) using 1
      rw [Nat.add_sub_cancel, pow_add]
      field_simp [hz]
    rw [(hpow.const_mul ((-1 : 𝕜) ^ n * (n ! : 𝕜))).deriv, Nat.factorial_succ]
    push_cast
    ring

/-- The `n`-th derivative of `w ↦ (w - a)⁻¹` at `z ≠ a` equals
`(-1) ^ n * n! * (z - a)⁻¹ ^ (n + 1)`. -/
theorem iteratedDeriv_inv_sub (a : 𝕜) {z : 𝕜} (hz : z ≠ a) (n : ℕ) :
    iteratedDeriv n (fun w : 𝕜 ↦ (w - a)⁻¹) z =
      (-1 : 𝕜) ^ n * (n ! : 𝕜) * (z - a)⁻¹ ^ (n + 1) := by
  have h := congr_fun (iteratedDeriv_comp_sub_const n (fun w : 𝕜 ↦ w⁻¹) a) z
  simpa only [iteratedDeriv_inv (sub_ne_zero.mpr hz) n] using h

/-- The `n`-th derivative of `w ↦ (a - w)⁻¹` at `z ≠ a` equals
`n! * (a - z)⁻¹ ^ (n + 1)`. -/
theorem iteratedDeriv_inv_const_sub (a : 𝕜) {z : 𝕜} (hz : z ≠ a) (n : ℕ) :
    iteratedDeriv n (fun w : 𝕜 ↦ (a - w)⁻¹) z = (n ! : 𝕜) * (a - z)⁻¹ ^ (n + 1) := by
  have h := congr_fun (iteratedDeriv_comp_const_sub n (fun w : 𝕜 ↦ w⁻¹) a) z
  rw [h, smul_eq_mul, iteratedDeriv_inv (sub_ne_zero.mpr hz.symm) n, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The `n`-th derivative of `w ↦ (w + a)⁻¹` at `z` with `z + a ≠ 0` equals
`(-1) ^ n * n! * (z + a)⁻¹ ^ (n + 1)`. -/
theorem iteratedDeriv_inv_add (a : 𝕜) {z : 𝕜} (hz : z + a ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun w : 𝕜 ↦ (w + a)⁻¹) z =
      (-1 : 𝕜) ^ n * (n ! : 𝕜) * (z + a)⁻¹ ^ (n + 1) := by
  have h := congr_fun (iteratedDeriv_comp_add_const n (fun w : 𝕜 ↦ w⁻¹) a) z
  simpa only [iteratedDeriv_inv hz n] using h

/-- The `n`-th derivative of `w ↦ (a + w)⁻¹` at `z` with `a + z ≠ 0` equals
`(-1) ^ n * n! * (a + z)⁻¹ ^ (n + 1)`. -/
theorem iteratedDeriv_inv_const_add (a : 𝕜) {z : 𝕜} (hz : a + z ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun w : 𝕜 ↦ (a + w)⁻¹) z =
      (-1 : 𝕜) ^ n * (n ! : 𝕜) * (a + z)⁻¹ ^ (n + 1) := by
  have h := congr_fun (iteratedDeriv_comp_const_add n (fun w : 𝕜 ↦ w⁻¹) a) z
  simpa only [iteratedDeriv_inv hz n] using h

/-- Partial-fraction formula for the `n`-th derivative of `z ↦ (1 - z ^ 2)⁻¹` away from `±1`
over any nontrivially normed field of characteristic zero. -/
theorem iteratedDeriv_inv_one_sub_sq [CharZero 𝕜] {u : 𝕜} (hu1 : u ≠ 1) (hu2 : u ≠ -1) (n : ℕ) :
    iteratedDeriv n (fun z : 𝕜 ↦ (1 - z ^ 2)⁻¹) u =
      ((n ! : 𝕜) / 2) * ((1 - u)⁻¹ ^ (n + 1) + (-1 : 𝕜) ^ n * (1 + u)⁻¹ ^ (n + 1)) := by
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hev : (fun z : 𝕜 ↦ (1 - z ^ 2)⁻¹) =ᶠ[𝓝 u]
      fun z : 𝕜 ↦ ((1 - z)⁻¹ + (1 + z)⁻¹) / 2 := by
    filter_upwards [eventually_ne_nhds hu1, eventually_ne_nhds hu2] with z hz1 hz2
    have h1 : (1 : 𝕜) - z ≠ 0 := sub_ne_zero.mpr hz1.symm
    have h1' : (1 : 𝕜) + z ≠ 0 := fun h ↦ hz2 (eq_neg_of_add_eq_zero_right h)
    rw [show (1 : 𝕜) - z ^ 2 = (1 - z) * (1 + z) by ring]
    field_simp [h1, h1', h2]
    ring
  have hu1' : (1 : 𝕜) + u ≠ 0 := fun h ↦ hu2 (eq_neg_of_add_eq_zero_right h)
  have hcd1 : ContDiffAt 𝕜 n (fun z : 𝕜 ↦ (1 - z)⁻¹) u :=
    (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hu1.symm)
  have hcd2 : ContDiffAt 𝕜 n (fun z : 𝕜 ↦ (1 + z)⁻¹) u :=
    (contDiffAt_const.add contDiffAt_id).inv hu1'
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_div_const, iteratedDeriv_fun_add hcd1 hcd2,
    iteratedDeriv_inv_const_sub 1 hu1 n, iteratedDeriv_inv_const_add 1 hu1' n]
  ring

end ReciprocalIteratedDeriv

/-! ### Complex partial-fraction formulas and origin values for `(1 + t ^ 2)⁻¹` and `Real.arctan` -/

namespace Real

/-- The function `t ↦ (1 + t ^ 2)⁻¹` is analytic (hence smooth of every order) on `ℝ`. -/
theorem contDiff_inv_one_add_sq {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) :=
  (contDiff_const.add (contDiff_id.pow 2)).inv fun t ↦ by positivity

/-- The `(m + 1)`-st derivative of `Real.arctan` equals the `m`-th derivative of
`s ↦ (1 + s ^ 2)⁻¹`. -/
theorem iteratedDeriv_arctan_succ (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) arctan t = iteratedDeriv m (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t := by
  rw [iteratedDeriv_succ', deriv_arctan]
  simp only [one_div]

private lemma complex_I_mul_ofReal_ne_one (t : ℝ) : Complex.I * (t : ℂ) ≠ 1 := by
  intro h; have := congr_arg Complex.re h; simp at this

private lemma complex_I_mul_ofReal_ne_neg_one (t : ℝ) : Complex.I * (t : ℂ) ≠ -1 := by
  intro h; have := congr_arg Complex.re h; simp at this

private lemma ofReal_iteratedDeriv_inv_one_add_sq_eq (n : ℕ) (t : ℝ) :
    ((iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t : ℝ) : ℂ) =
      Complex.I ^ n * iteratedDeriv n (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) (Complex.I * t) := by
  induction n generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    push_cast; rw [mul_pow, Complex.I_sq]; ring_nf
  | succ n ih =>
    have hcd : ContDiff ℝ (n + 1 : ℕ) (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) := contDiff_inv_one_add_sq
    have hd : HasDerivAt (iteratedDeriv n (fun r : ℝ ↦ (1 + r ^ 2)⁻¹))
        (iteratedDeriv (n + 1) (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t) t := by
      rw [iteratedDeriv_succ]
      exact (hcd.differentiable_iteratedDeriv n (by norm_cast; omega) t).hasDerivAt
    have hreal : HasDerivAt
        (fun s : ℝ ↦ ((iteratedDeriv n (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) s : ℝ) : ℂ))
        ((iteratedDeriv (n + 1) (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) t : ℝ) : ℂ) t := by
      simpa [Function.comp_def] using
        (Complex.ofRealCLM.hasFDerivAt.comp t hd.hasFDerivAt).hasDerivAt
    have hne1 : Complex.I * (t : ℂ) ≠ 1 := complex_I_mul_ofReal_ne_one t
    have hne2 : Complex.I * (t : ℂ) ≠ -1 := complex_I_mul_ofReal_ne_neg_one t
    have hev : iteratedDeriv n (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) =ᶠ[𝓝 (Complex.I * t)]
        fun z : ℂ ↦ ((n ! : ℂ) / 2) *
          ((1 - z)⁻¹ ^ (n + 1) + (-1 : ℂ) ^ n * (1 + z)⁻¹ ^ (n + 1)) := by
      filter_upwards [eventually_ne_nhds hne1, eventually_ne_nhds hne2] with z hz1 hz2
      exact iteratedDeriv_inv_one_sub_sq hz1 hz2 n
    have h1 : (1 : ℂ) - Complex.I * t ≠ 0 := sub_ne_zero.mpr hne1.symm
    have h2 : (1 : ℂ) + Complex.I * t ≠ 0 := fun h ↦ hne2 (eq_neg_of_add_eq_zero_right h)
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (1 - z)⁻¹ ^ (n + 1)) (Complex.I * t) :=
      (((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).inv h1).pow (n + 1)
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (1 + z)⁻¹ ^ (n + 1)) (Complex.I * t) :=
      (((differentiableAt_const (1 : ℂ)).add differentiableAt_id).inv h2).pow (n + 1)
    have hc : HasDerivAt (iteratedDeriv n (fun z : ℂ ↦ (1 - z ^ 2)⁻¹))
        (iteratedDeriv (n + 1) (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) (Complex.I * t)) (Complex.I * t) := by
      rw [iteratedDeriv_succ]
      exact (hev.differentiableAt_iff.mpr ((hd1.add (hd2.const_mul _)).const_mul _)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.const_mul Complex.I
    have hchain : HasDerivAt
        (fun s : ℝ ↦ iteratedDeriv n (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) (Complex.I * (s : ℂ)))
        (iteratedDeriv (n + 1) (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) (Complex.I * t) * Complex.I) t := by
      simpa [Function.comp_def, mul_comm] using
        ((hc.hasFDerivAt.restrictScalars ℝ).comp t hlin.hasFDerivAt).hasDerivAt
    have hcomp := hchain.const_mul (Complex.I ^ n)
    rw [show (fun s : ℝ ↦ ((iteratedDeriv n (fun r : ℝ ↦ (1 + r ^ 2)⁻¹) s : ℝ) : ℂ)) =
        fun s : ℝ ↦ Complex.I ^ n *
          iteratedDeriv n (fun z : ℂ ↦ (1 - z ^ 2)⁻¹) (Complex.I * (s : ℂ)) from funext ih]
      at hreal
    rw [hreal.unique hcomp]; ring

/-- Complex `(1 ∓ i t)⁻¹` partial-fraction formula for the `n`-th derivative of
`s ↦ (1 + s ^ 2)⁻¹`. -/
theorem iteratedDeriv_inv_one_add_sq_eq_complex_one_sub (n : ℕ) (t : ℝ) :
    ((iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t : ℝ) : ℂ) =
      ((Complex.I ^ n * (n ! : ℂ)) / 2) *
        ((1 - Complex.I * t)⁻¹ ^ (n + 1) + (-1 : ℂ) ^ n * (1 + Complex.I * t)⁻¹ ^ (n + 1)) := by
  rw [ofReal_iteratedDeriv_inv_one_add_sq_eq n t,
    iteratedDeriv_inv_one_sub_sq (complex_I_mul_ofReal_ne_one t)
      (complex_I_mul_ofReal_ne_neg_one t) n]
  ring

/-- Complex `(t ∓ i)⁻¹` partial-fraction formula for the `n`-th derivative of
`s ↦ (1 + s ^ 2)⁻¹`. -/
theorem iteratedDeriv_inv_one_add_sq_eq_complex (n : ℕ) (t : ℝ) :
    ((iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t : ℝ) : ℂ) =
      (((-1 : ℂ) ^ n * (n ! : ℂ)) / (2 * Complex.I)) *
        (((t : ℂ) - Complex.I)⁻¹ ^ (n + 1) - ((t : ℂ) + Complex.I)⁻¹ ^ (n + 1)) := by
  rw [iteratedDeriv_inv_one_add_sq_eq_complex_one_sub n t]
  have h1 : (1 : ℂ) - Complex.I * t = -Complex.I * ((t : ℂ) + Complex.I) := by
    ring_nf; rw [Complex.I_sq]; ring
  have h2 : (1 : ℂ) + Complex.I * t = Complex.I * ((t : ℂ) - Complex.I) := by
    ring_nf; rw [Complex.I_sq]; ring
  have hnegI_inv : (-Complex.I)⁻¹ = Complex.I := by simp [Complex.inv_I]
  have hnegI_pow : (-Complex.I) ^ (n + 1) = (-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [h1, h2, mul_inv, mul_inv, hnegI_inv, Complex.inv_I, mul_pow, mul_pow, hnegI_pow]
  have hIpow : Complex.I ^ n * Complex.I ^ (n + 1) = (-1 : ℂ) ^ n * Complex.I := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul, Complex.I_sq]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1) = -1 := by
    rw [← pow_add, show n + (n + 1) = 2 * n + 1 by omega, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul]
  calc
    Complex.I ^ n * (n ! : ℂ) / 2 *
        (Complex.I ^ (n + 1) * ((t : ℂ) + Complex.I)⁻¹ ^ (n + 1) +
          (-1 : ℂ) ^ n * ((-1 : ℂ) ^ (n + 1) * Complex.I ^ (n + 1) *
            ((t : ℂ) - Complex.I)⁻¹ ^ (n + 1)))
      = ((Complex.I ^ n * Complex.I ^ (n + 1)) * (n ! : ℂ) / 2) *
          (((t : ℂ) + Complex.I)⁻¹ ^ (n + 1) +
            ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n + 1)) * ((t : ℂ) - Complex.I)⁻¹ ^ (n + 1)) := by ring
    _ = ((-1 : ℂ) ^ n * (n ! : ℂ)) / (2 * Complex.I) *
          (((t : ℂ) - Complex.I)⁻¹ ^ (n + 1) - ((t : ℂ) + Complex.I)⁻¹ ^ (n + 1)) := by
        rw [hIpow, hsign]; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring

/-- Complex `(t ∓ i)⁻¹` partial-fraction formula for the `m`-th derivative of `Real.arctan`
(`1 ≤ m`). -/
theorem iteratedDeriv_arctan_eq_complex {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ((iteratedDeriv m arctan t : ℝ) : ℂ) =
      (((-1 : ℂ) ^ (m - 1) * ((m - 1)! : ℂ)) / (2 * Complex.I)) *
        (((t : ℂ) - Complex.I)⁻¹ ^ m - ((t : ℂ) + Complex.I)⁻¹ ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [iteratedDeriv_arctan_succ] using iteratedDeriv_inv_one_add_sq_eq_complex k t

/-- Complex `(1 ∓ i t)⁻¹` partial-fraction formula for the `m`-th derivative of `Real.arctan`
(`1 ≤ m`). -/
theorem iteratedDeriv_arctan_eq_complex_one_sub {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ((iteratedDeriv m arctan t : ℝ) : ℂ) =
      ((Complex.I ^ (m - 1) * ((m - 1)! : ℂ)) / 2) *
        ((1 - Complex.I * t)⁻¹ ^ m + (-1 : ℂ) ^ (m - 1) * (1 + Complex.I * t)⁻¹ ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [iteratedDeriv_arctan_succ] using iteratedDeriv_inv_one_add_sq_eq_complex_one_sub k t

/-- Scaling identity for the `n`-th derivative of `s ↦ x / (1 + (x * s) ^ 2)`. -/
theorem iteratedDeriv_div_one_add_mul_sq (n : ℕ) (x t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ x / (1 + (x * s) ^ 2)) t =
      x ^ (n + 1) * iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (x * t) := by
  rw [show (fun s : ℝ ↦ x / (1 + (x * s) ^ 2)) = fun s : ℝ ↦ x * (1 + (x * s) ^ 2)⁻¹ from
    funext fun s ↦ div_eq_mul_inv _ _, iteratedDeriv_const_mul_field,
    congr_fun (iteratedDeriv_comp_const_mul (n := n) contDiff_inv_one_add_sq x) t, pow_succ']
  ring

/-- Scaling identity for the `m`-th derivative of `s ↦ Real.arctan (x * s)`. -/
theorem iteratedDeriv_arctan_comp_mul (m : ℕ) (x t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ arctan (x * s)) t = x ^ m * iteratedDeriv m arctan (x * t) :=
  congr_fun (iteratedDeriv_comp_const_mul (n := m) contDiff_arctan x) t

/-- Value at `t = 0` of the `n`-th derivative of `s ↦ (1 + s ^ 2)⁻¹`. -/
theorem iteratedDeriv_inv_one_add_sq_zero (n : ℕ) :
    iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) 0 =
      if Even n then (-1 : ℝ) ^ (n / 2) * (n ! : ℝ) else 0 := by
  apply Complex.ofReal_injective
  rw [iteratedDeriv_inv_one_add_sq_eq_complex_one_sub n 0]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, add_zero, inv_one, one_pow, mul_one]
  by_cases h : Even n
  · obtain ⟨k, rfl⟩ := h
    rw [ite_eq_left ⟨k, rfl⟩, ← two_mul, Nat.mul_div_right k (by omega)]
    push_cast; rw [pow_mul, pow_mul, Complex.I_sq, neg_one_sq, one_pow]; ring
  · rw [ite_eq_right h, Complex.ofReal_zero]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp h
    rw [show (-1 : ℂ) ^ (2 * k + 1) = -1 by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]]
    ring

/-- Even-order derivative of `s ↦ (1 + s ^ 2)⁻¹` at `t = 0`. -/
theorem iteratedDeriv_inv_one_add_sq_zero_even (k : ℕ) :
    iteratedDeriv (2 * k) (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) 0 = (-1 : ℝ) ^ k * ((2 * k)! : ℝ) := by
  rw [iteratedDeriv_inv_one_add_sq_zero, ite_eq_left (even_two_mul k),
    Nat.mul_div_right k (by omega)]

/-- Odd-order derivative of `s ↦ (1 + s ^ 2)⁻¹` at `t = 0` vanishes. -/
theorem iteratedDeriv_inv_one_add_sq_zero_odd (k : ℕ) :
    iteratedDeriv (2 * k + 1) (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) 0 = 0 := by
  rw [iteratedDeriv_inv_one_add_sq_zero, ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]

/-- Value at `t = 0` of the `m`-th derivative of `Real.arctan`. -/
theorem iteratedDeriv_arctan_zero (m : ℕ) :
    iteratedDeriv m arctan 0 = if Odd m then (-1 : ℝ) ^ (m / 2) * ((m - 1)! : ℝ) else 0 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [iteratedDeriv_arctan_succ, iteratedDeriv_inv_one_add_sq_zero]
    by_cases hk : Even k
    · obtain ⟨j, rfl⟩ := hk
      have heven : Even (j + j) := ⟨j, rfl⟩; have hodd : Odd (j + j + 1) := ⟨j, by omega⟩
      have hdiv : (j + j + 1) / 2 = (j + j) / 2 := by omega
      simp [heven, hodd, hdiv]
    · have hnotodd : ¬ Odd (k + 1) := by
        obtain ⟨j, rfl⟩ := Nat.not_even_iff_odd.mp hk
        exact Nat.not_odd_iff_even.mpr ⟨j + 1, by omega⟩
      simp [hk, hnotodd]

/-! ### Derivative magnitude bounds -/

private lemma norm_ofReal_sub_I (t : ℝ) : ‖(t : ℂ) - Complex.I‖ = √(1 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero, Complex.sub_im,
    Complex.ofReal_im, Complex.I_im, zero_sub, mul_neg, neg_mul, neg_neg, one_mul]
  congr 1; ring

private lemma norm_ofReal_add_I (t : ℝ) : ‖(t : ℂ) + Complex.I‖ = √(1 + t ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, zero_add, one_mul]
  congr 1; ring

/-- Magnitude bound `|dⁿ/dtⁿ (1 + t²)⁻¹| ≤ n! / (√(1 + t²))^(n + 1)`. -/
theorem abs_iteratedDeriv_inv_one_add_sq_le_div_sqrt_pow (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t| ≤ (n ! : ℝ) / √(1 + t ^ 2) ^ (n + 1) := by
  have h := congr_arg (‖·‖ : ℂ → ℝ) (iteratedDeriv_inv_one_add_sq_eq_complex n t)
  simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, norm_pow,
    norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, Complex.norm_ofNat,
    Complex.norm_I, mul_one] at h
  rw [h]
  calc
    (n ! : ℝ) / 2 * ‖((t : ℂ) - Complex.I)⁻¹ ^ (n + 1) - ((t : ℂ) + Complex.I)⁻¹ ^ (n + 1)‖
      ≤ (n ! : ℝ) / 2 *
          (‖((t : ℂ) - Complex.I)⁻¹ ^ (n + 1)‖ + ‖((t : ℂ) + Complex.I)⁻¹ ^ (n + 1)‖) := by
        gcongr; exact norm_sub_le _ _
    _ = (n ! : ℝ) / 2 * ((√(1 + t ^ 2))⁻¹ ^ (n + 1) + (√(1 + t ^ 2))⁻¹ ^ (n + 1)) := by
        simp only [norm_pow, norm_inv, norm_ofReal_sub_I, norm_ofReal_add_I]
    _ = (n ! : ℝ) / √(1 + t ^ 2) ^ (n + 1) := by rw [inv_pow]; ring

/-- Uniform factorial bound `|dⁿ/dtⁿ (1 + t²)⁻¹| ≤ n!`. -/
theorem abs_iteratedDeriv_inv_one_add_sq_le_factorial (n : ℕ) (t : ℝ) :
    |iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) t| ≤ (n ! : ℝ) := by
  refine (abs_iteratedDeriv_inv_one_add_sq_le_div_sqrt_pow n t).trans ?_
  have h1 : (1 : ℝ) ≤ √(1 + t ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
  exact div_le_self (Nat.cast_nonneg _) (one_le_pow₀ h1)

/-- Magnitude bound `|dᵐ/dtᵐ arctan t| ≤ (m - 1)! / (√(1 + t²))^m` for `1 ≤ m`. -/
theorem abs_iteratedDeriv_arctan_le_div_sqrt_pow {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |iteratedDeriv m arctan t| ≤ ((m - 1)! : ℝ) / √(1 + t ^ 2) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [iteratedDeriv_arctan_succ] using abs_iteratedDeriv_inv_one_add_sq_le_div_sqrt_pow k t

/-- Scaled magnitude bound for `s ↦ x / (1 + (x * s) ^ 2)`. -/
theorem abs_iteratedDeriv_div_one_add_mul_sq_le (n : ℕ) (x t : ℝ) :
    |iteratedDeriv n (fun s : ℝ ↦ x / (1 + (x * s) ^ 2)) t| ≤
      (n ! : ℝ) * |x| ^ (n + 1) / √(1 + (x * t) ^ 2) ^ (n + 1) := by
  rw [iteratedDeriv_div_one_add_mul_sq, abs_mul, abs_pow]
  calc
    |x| ^ (n + 1) * |iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (x * t)|
      ≤ |x| ^ (n + 1) * ((n ! : ℝ) / √(1 + (x * t) ^ 2) ^ (n + 1)) := by
        gcongr; exact abs_iteratedDeriv_inv_one_add_sq_le_div_sqrt_pow n (x * t)
    _ = (n ! : ℝ) * |x| ^ (n + 1) / √(1 + (x * t) ^ 2) ^ (n + 1) := by ring

/-- Uniform scaled factorial bound for `s ↦ x / (1 + (x * s) ^ 2)`. -/
theorem abs_iteratedDeriv_div_one_add_mul_sq_le_factorial (n : ℕ) (x t : ℝ) :
    |iteratedDeriv n (fun s : ℝ ↦ x / (1 + (x * s) ^ 2)) t| ≤ (n ! : ℝ) * |x| ^ (n + 1) := by
  rw [iteratedDeriv_div_one_add_mul_sq, abs_mul, abs_pow]
  calc
    |x| ^ (n + 1) * |iteratedDeriv n (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) (x * t)|
      ≤ |x| ^ (n + 1) * (n ! : ℝ) := by
        gcongr; exact abs_iteratedDeriv_inv_one_add_sq_le_factorial n (x * t)
    _ = (n ! : ℝ) * |x| ^ (n + 1) := by ring

/-! ### Real numerator polynomial `Real.arctanDerivNumPoly` -/

/-- The `m`-th real numerator polynomial `Pₘ ∈ ℝ[X]` satisfying
`iteratedDeriv m Real.arctan t = Pₘ.eval t / (1 + t ^ 2) ^ m` for all `1 ≤ m`. -/
noncomputable def arctanDerivNumPoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => 1
  | m + 2 =>
    (1 + Polynomial.X ^ 2) * Polynomial.derivative (arctanDerivNumPoly (m + 1)) -
      Polynomial.C (2 * ((m + 1 : ℕ) : ℝ)) * Polynomial.X * arctanDerivNumPoly (m + 1)

/-- Definitional unfolding of `Real.arctanDerivNumPoly`. -/
theorem arctanDerivNumPoly_def (m : ℕ) :
    arctanDerivNumPoly m =
      match m with
      | 0 => 0
      | 1 => 1
      | k + 2 =>
        (1 + Polynomial.X ^ 2) * Polynomial.derivative (arctanDerivNumPoly (k + 1)) -
          Polynomial.C (2 * ((k + 1 : ℕ) : ℝ)) * Polynomial.X * arctanDerivNumPoly (k + 1) := by
  cases m with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- `arctanDerivNumPoly 0 = 0`. -/
@[simp, grind =]
theorem arctanDerivNumPoly_zero : arctanDerivNumPoly 0 = 0 := rfl

/-- `arctanDerivNumPoly 1 = 1`. -/
@[simp, grind =]
theorem arctanDerivNumPoly_one : arctanDerivNumPoly 1 = 1 := rfl

/-- Recurrence for `Real.arctanDerivNumPoly` at orders `1 ≤ m`. -/
theorem arctanDerivNumPoly_succ {m : ℕ} (hm : 1 ≤ m) :
    arctanDerivNumPoly (m + 1) =
      (1 + Polynomial.X ^ 2) * Polynomial.derivative (arctanDerivNumPoly m) -
        Polynomial.C (2 * (m : ℝ)) * Polynomial.X * arctanDerivNumPoly m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rfl

/-- `arctanDerivNumPoly 2 = -(2 * X)`. -/
@[simp, grind =]
theorem arctanDerivNumPoly_two : arctanDerivNumPoly 2 = -(2 * Polynomial.X) := by
  rw [arctanDerivNumPoly_succ (m := 1) le_rfl, arctanDerivNumPoly_one, Polynomial.derivative_one]
  simp [Polynomial.C_ofNat]

/-- `arctanDerivNumPoly 3 = 6 * X ^ 2 - 2`. -/
@[simp, grind =]
theorem arctanDerivNumPoly_three : arctanDerivNumPoly 3 = 6 * Polynomial.X ^ 2 - 2 := by
  rw [arctanDerivNumPoly_succ (m := 2) (by omega), arctanDerivNumPoly_two]
  have hd : Polynomial.derivative (-(2 * Polynomial.X) : Polynomial ℝ) = -2 := by simp
  rw [hd, show (2 * ((2 : ℕ) : ℝ)) = 4 by norm_num, Polynomial.C_ofNat]
  ring

private lemma coeff_arctanDerivNumPoly_top_and_above {m : ℕ} (hm : 1 ≤ m) :
    (arctanDerivNumPoly m).coeff (m - 1) = (-1 : ℝ) ^ (m - 1) * (m ! : ℝ) ∧
      ∀ k, m ≤ k → (arctanDerivNumPoly m).coeff k = 0 := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨by simp, fun k hk ↦ ?_⟩
    rw [arctanDerivNumPoly_one, Polynomial.coeff_one, ite_eq_right (by omega)]
  | succ m hm ih =>
    have hcoeff : ∀ k, (arctanDerivNumPoly (m + 1)).coeff k =
        ((k + 1 : ℕ) : ℝ) * (arctanDerivNumPoly m).coeff (k + 1) +
          (if 2 ≤ k then ((k - 1 : ℕ) : ℝ) * (arctanDerivNumPoly m).coeff (k - 1) else 0) -
          (if 1 ≤ k then 2 * (m : ℝ) * (arctanDerivNumPoly m).coeff (k - 1) else 0) := by
      intro k
      rw [arctanDerivNumPoly_succ hm, add_mul, one_mul, Polynomial.coeff_sub,
        Polynomial.coeff_add, Polynomial.coeff_derivative, mul_comm ((k + 1 : ℕ) : ℝ)]
      have hX2 : (Polynomial.X ^ 2 * Polynomial.derivative (arctanDerivNumPoly m)).coeff k =
          if 2 ≤ k then ((k - 1 : ℕ) : ℝ) * (arctanDerivNumPoly m).coeff (k - 1) else 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with h2
        · rw [Polynomial.coeff_derivative, show k - 2 + 1 = k - 1 by omega, mul_comm]
          congr 1
          exact_mod_cast (show (k - 2) + 1 = k - 1 by omega)
        · rfl
      have hX : (Polynomial.C (2 * (m : ℝ)) * Polynomial.X * arctanDerivNumPoly m).coeff k =
          if 1 ≤ k then 2 * (m : ℝ) * (arctanDerivNumPoly m).coeff (k - 1) else 0 := by
        rw [mul_assoc, Polynomial.coeff_C_mul]
        cases k with
        | zero => simp
        | succ j => simp [Polynomial.coeff_X_mul]
      rw [hX2, hX, Nat.cast_add_one]
    refine ⟨?_, ?_⟩
    · simp only [Nat.add_sub_cancel, hcoeff m, ih.2 (m + 1) (by omega), mul_zero, zero_add,
        ite_eq_left hm]
      by_cases hm2 : 2 ≤ m
      · rw [ite_eq_left hm2, ih.1, Nat.factorial_succ,
          show ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 by rw [Nat.cast_sub hm, Nat.cast_one],
          show (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) by rw [← pow_succ, Nat.sub_add_cancel hm]]
        push_cast; ring
      · have hm1 : m = 1 := by omega
        subst hm1
        simp
    · intro k hk
      rw [hcoeff k, ih.2 (k + 1) (by omega), mul_zero, zero_add, ih.2 (k - 1) (by omega),
        mul_zero, mul_zero]
      split_ifs <;> ring

/-- For `1 ≤ m`, `Real.arctanDerivNumPoly m` is nonzero. -/
theorem arctanDerivNumPoly_ne_zero {m : ℕ} (hm : 1 ≤ m) : arctanDerivNumPoly m ≠ 0 := by
  intro h
  have htop := (coeff_arctanDerivNumPoly_top_and_above hm).1
  rw [h, Polynomial.coeff_zero] at htop
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) htop.symm

/-- For `1 ≤ m`, the degree of `Real.arctanDerivNumPoly m` is `m - 1`. -/
theorem natDegree_arctanDerivNumPoly {m : ℕ} (hm : 1 ≤ m) :
    (arctanDerivNumPoly m).natDegree = m - 1 := by
  have ⟨htop, habove⟩ := coeff_arctanDerivNumPoly_top_and_above hm
  refine le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ habove k (by omega))
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [htop]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))

/-- For `1 ≤ m`, the degree of `Real.arctanDerivNumPoly m` is strictly less than `m`. -/
theorem natDegree_arctanDerivNumPoly_lt {m : ℕ} (hm : 1 ≤ m) :
    (arctanDerivNumPoly m).natDegree < m := by
  rw [natDegree_arctanDerivNumPoly hm]; omega

/-- For `1 ≤ m`, the leading coefficient of `Real.arctanDerivNumPoly m` is `(-1) ^ (m - 1) * m!`. -/
theorem leadingCoeff_arctanDerivNumPoly {m : ℕ} (hm : 1 ≤ m) :
    (arctanDerivNumPoly m).leadingCoeff = (-1 : ℝ) ^ (m - 1) * (m ! : ℝ) := by
  rw [Polynomial.leadingCoeff, natDegree_arctanDerivNumPoly hm]
  exact (coeff_arctanDerivNumPoly_top_and_above hm).1

/-- Rational-function representation of the `m`-th derivative of `Real.arctan` (`1 ≤ m`):
`iteratedDeriv m arctan t = (arctanDerivNumPoly m).eval t / (1 + t ^ 2) ^ m`. -/
theorem iteratedDeriv_arctan_eq_eval_div {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    iteratedDeriv m arctan t = (arctanDerivNumPoly m).eval t / (1 + t ^ 2) ^ m := by
  induction m, hm using Nat.le_induction generalizing t with
  | base => simp [iteratedDeriv_one, deriv_arctan]
  | succ m hm ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv m arctan =
      fun s : ℝ ↦ (arctanDerivNumPoly m).eval s / (1 + s ^ 2) ^ m from funext ih]
    have hnum : HasDerivAt (fun s : ℝ ↦ (arctanDerivNumPoly m).eval s)
        ((Polynomial.derivative (arctanDerivNumPoly m)).eval t) t :=
      (arctanDerivNumPoly m).hasDerivAt t
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have hden : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ m)
        ((m : ℝ) * (1 + t ^ 2) ^ (m - 1) * (2 * t)) t := by
      simpa using hbase.fun_pow m
    have hpos : (1 + t ^ 2) ^ m ≠ 0 := by positivity
    rw [(hnum.fun_div hden hpos).deriv, arctanDerivNumPoly_succ hm]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    have hpow : (1 + t ^ 2) ^ m = (1 + t ^ 2) ^ (m - 1) * (1 + t ^ 2) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
    have h1m : (1 + t ^ 2) ^ (m - 1) ≠ 0 := by positivity
    rw [pow_succ (1 + t ^ 2) m, hpow]
    field_simp [h1, h1m]

/-! ### Sign function `Real.nonnegSign` and Adegoke--Layeni--Lampret trigonometric formulas -/

/-- The `{1, -1}`-valued sign function on `ℝ` taking value `1` for `0 ≤ t` and `-1` for `t < 0`. -/
noncomputable def nonnegSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

/-- Definitional unfolding of `Real.nonnegSign`. -/
theorem nonnegSign_def (t : ℝ) : nonnegSign t = if 0 ≤ t then 1 else -1 := rfl

@[simp, grind =]
theorem nonnegSign_of_nonneg {t : ℝ} (ht : 0 ≤ t) : nonnegSign t = 1 :=
  ite_eq_left ht

@[simp, grind =]
theorem nonnegSign_of_neg {t : ℝ} (ht : t < 0) : nonnegSign t = -1 :=
  ite_eq_right (not_le.mpr ht)

@[grind =]
theorem nonnegSign_zero : nonnegSign 0 = 1 :=
  nonnegSign_of_nonneg le_rfl

@[simp, grind =]
theorem nonnegSign_sq (t : ℝ) : nonnegSign t ^ 2 = 1 := by
  by_cases ht : 0 ≤ t <;> simp [ht, lt_of_not_ge]

@[simp, grind =]
theorem abs_nonnegSign (t : ℝ) : |nonnegSign t| = 1 := by
  by_cases ht : 0 ≤ t <;> simp [ht, lt_of_not_ge]

@[simp, grind =]
theorem nonnegSign_mul_self (t : ℝ) : nonnegSign t * nonnegSign t = 1 := by
  rw [← sq, nonnegSign_sq]

@[simp, grind =]
theorem nonnegSign_eq_one_iff {t : ℝ} : nonnegSign t = 1 ↔ 0 ≤ t := by
  by_cases ht : 0 ≤ t
  · simp [ht]
  · simp [ht, lt_of_not_ge ht]; norm_num

@[simp, grind =]
theorem nonnegSign_eq_neg_one_iff {t : ℝ} : nonnegSign t = -1 ↔ t < 0 := by
  by_cases ht : 0 ≤ t
  · simp [ht, not_lt.mpr ht]; norm_num
  · simp [lt_of_not_ge ht]

/-- Away from `0`, `Real.nonnegSign` is odd. -/
theorem nonnegSign_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) : nonnegSign (-t) = -nonnegSign t := by
  rcases lt_or_gt_of_ne ht with h | h
  · rw [nonnegSign_of_neg h, nonnegSign_of_nonneg (neg_nonneg.mpr h.le), neg_neg]
  · rw [nonnegSign_of_nonneg h.le, nonnegSign_of_neg (neg_lt_zero.mpr h)]

private lemma sqrt_one_add_sq_pow_eq_rpow (m : ℕ) (t : ℝ) :
    √(1 + t ^ 2) ^ m = (1 + t ^ 2) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- Sign-free trigonometric formula for the `m`-th derivative of `Real.arctan` (`1 ≤ m`) valid
for all `t : ℝ`. -/
theorem iteratedDeriv_arctan_eq_sin_mul_pi_div_two_sub_arctan {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    iteratedDeriv m arctan t =
      (-1) ^ (m - 1) * ((m - 1)! : ℝ) / (1 + t ^ 2) ^ ((m : ℝ) / 2) *
        sin (m * (π / 2 - arctan t)) := by
  set theta : ℝ := π / 2 - arctan t
  set r : ℝ := √(1 + t ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hcos : cos theta = t / r := by rw [cos_pi_div_two_sub, sin_arctan]
  have hsin : sin theta = 1 / r := by rw [sin_pi_div_two_sub, cos_arctan]
  have hadd : (t : ℂ) + Complex.I = (r : ℂ) * Complex.exp ((theta : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    push_cast; field_simp [hrne]
  have hsub : (t : ℂ) - Complex.I = (r : ℂ) * Complex.exp (-((theta : ℂ) * Complex.I)) := by
    rw [show -((theta : ℂ) * Complex.I) = ((-theta : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg, hcos, hsin]
    push_cast; field_simp [hrne]; ring
  apply Complex.ofReal_injective
  rw [iteratedDeriv_arctan_eq_complex hm t, hadd, hsub, mul_inv, mul_inv, mul_pow, mul_pow,
    ← Complex.exp_neg, neg_neg, ← Complex.exp_neg, ← Complex.exp_natCast_mul,
      ← Complex.exp_natCast_mul]
  have hsinC : Complex.exp ((m : ℂ) * ((theta : ℂ) * Complex.I)) -
      Complex.exp ((m : ℂ) * -((theta : ℂ) * Complex.I)) =
      2 * Complex.I * Complex.sin ((m : ℂ) * (theta : ℂ)) := by
    rw [Complex.sin,
      show (m : ℂ) * -((theta : ℂ) * Complex.I) = -((m : ℂ) * (theta : ℂ) * Complex.I) by ring,
      show (m : ℂ) * ((theta : ℂ) * Complex.I) = (m : ℂ) * (theta : ℂ) * Complex.I by ring]
    field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  rw [← mul_sub, hsinC, ← sqrt_one_add_sq_pow_eq_rpow m t]
  push_cast
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [inv_pow, show √(1 + t ^ 2) = r from rfl]
  field_simp [h2I, hrne]

private lemma pi_div_two_sub_arctan_eq_arcsin_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    π / 2 - arctan t = arcsin (1 / √(1 + t ^ 2)) := by
  symm
  refine arcsin_eq_of_sin_eq (by rw [sin_pi_div_two_sub, cos_arctan]) ?_
  have hlt := (arctan_mem_Ioo t).2; have hnn := arctan_nonneg.mpr ht
  constructor <;> linarith

/-- The Adegoke--Layeni--Lampret formula for the `m`-th derivative of `Real.arctan` (`1 ≤ m`)
valid for all `t : ℝ`. -/
theorem iteratedDeriv_arctan_eq_sin_mul_arcsin {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    iteratedDeriv m arctan t =
      (-1) ^ (m - 1) * ((m - 1)! : ℝ) / (1 + t ^ 2) ^ ((m : ℝ) / 2) *
        sin (m * arcsin (1 / √(1 + t ^ 2))) * nonnegSign t ^ (m - 1) := by
  rw [iteratedDeriv_arctan_eq_sin_mul_pi_div_two_sub_arctan hm t]
  by_cases ht : 0 ≤ t
  · rw [pi_div_two_sub_arctan_eq_arcsin_of_nonneg ht, nonnegSign_of_nonneg ht, one_pow, mul_one]
  · have hneg : t < 0 := lt_of_not_ge ht
    have hphi : π / 2 - arctan t = π - arcsin (1 / √(1 + t ^ 2)) := by
      have h := pi_div_two_sub_arctan_eq_arcsin_of_nonneg (t := -t) (neg_nonneg.mpr hneg.le)
      rw [arctan_neg, neg_sq] at h; linarith
    rw [hphi, mul_sub, sin_nat_mul_pi_sub, nonnegSign_of_neg hneg,
      show (-1 : ℝ) ^ m = (-1 : ℝ) ^ (m - 1) * (-1) by rw [← pow_succ, Nat.sub_add_cancel hm]]
    ring

/-- Equivalent form of the Adegoke--Layeni--Lampret formula with prefactor
`Real.nonnegSign (-t) ^ (m - 1)`, valid for all `1 ≤ m` and `t : ℝ`. -/
theorem iteratedDeriv_arctan_eq_nonnegSign_neg_mul_sin_arcsin {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    iteratedDeriv m arctan t =
      nonnegSign (-t) ^ (m - 1) * ((m - 1)! : ℝ) / (1 + t ^ 2) ^ ((m : ℝ) / 2) *
        sin (m * arcsin (1 / √(1 + t ^ 2))) := by
  rw [iteratedDeriv_arctan_eq_sin_mul_arcsin hm t]
  by_cases ht : t = 0
  · subst ht
    simp only [neg_zero, nonnegSign_zero, one_pow, mul_one, sq, mul_zero, add_zero,
      Real.sqrt_one, div_one, arcsin_one]
    by_cases hodd : Odd m
    · obtain ⟨k, rfl⟩ := hodd; simp [pow_mul]
    · obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hodd
      have hsin : sin (((k + k : ℕ) : ℝ) * (π / 2)) = 0 := by
        rw [show ((k + k : ℕ) : ℝ) * (π / 2) = (k : ℝ) * π by push_cast; ring, sin_nat_mul_pi]
      rw [hsin]; ring
  · rw [nonnegSign_neg_of_ne_zero ht, neg_pow]; ring

/-- Unsigned Adegoke--Layeni--Lampret formula on `[0, ∞)`. -/
theorem iteratedDeriv_arctan_eq_sin_mul_arcsin_of_nonneg {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv m arctan t =
      (-1) ^ (m - 1) * ((m - 1)! : ℝ) / (1 + t ^ 2) ^ ((m : ℝ) / 2) *
        sin (m * arcsin (1 / √(1 + t ^ 2))) := by
  rw [iteratedDeriv_arctan_eq_sin_mul_arcsin hm t, nonnegSign_of_nonneg ht, one_pow, mul_one]

/-- Reciprocal-arctangent form of the Adegoke--Layeni--Lampret formula for all `t ≠ 0`. -/
theorem iteratedDeriv_arctan_eq_sin_mul_arctan_inv {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ≠ 0) :
    iteratedDeriv m arctan t =
      (-1) ^ (m - 1) * ((m - 1)! : ℝ) / (1 + t ^ 2) ^ ((m : ℝ) / 2) *
        sin (m * arctan t⁻¹) * nonnegSign t ^ m := by
  rw [iteratedDeriv_arctan_eq_sin_mul_pi_div_two_sub_arctan hm t]
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hphi : π / 2 - arctan t = arctan t⁻¹ + π := by linarith [arctan_inv_of_neg hneg]
    rw [hphi, mul_add, nonnegSign_of_neg hneg,
      show sin (m * arctan t⁻¹ + m * π) = (-1 : ℝ) ^ m * sin (m * arctan t⁻¹) by
        simpa using sin_add_int_mul_pi (m * arctan t⁻¹) (m : ℤ)]
    ring
  · rw [← arctan_inv_of_pos hpos, nonnegSign_of_nonneg hpos.le, one_pow, mul_one]

/-- Positive-argument reciprocal-arctangent form of the Adegoke--Layeni--Lampret formula. -/
theorem iteratedDeriv_arctan_eq_sin_mul_arctan_inv_of_pos {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv m arctan t =
      (-1) ^ (m - 1) * ((m - 1)! : ℝ) / (1 + t ^ 2) ^ ((m : ℝ) / 2) *
        sin (m * arctan t⁻¹) := by
  rw [iteratedDeriv_arctan_eq_sin_mul_arctan_inv hm ht.ne', nonnegSign_of_nonneg ht.le,
    one_pow, mul_one]

/-! ### Explicit low-order evaluations and sharpness witnesses -/

/-- Explicit first derivative of `Real.arctan`: `iteratedDeriv 1 arctan t = (1 + t ^ 2)⁻¹`. -/
theorem iteratedDeriv_arctan_one (t : ℝ) : iteratedDeriv 1 arctan t = (1 + t ^ 2)⁻¹ := by
  rw [iteratedDeriv_arctan_eq_eval_div le_rfl t, arctanDerivNumPoly_one]; simp

/-- Explicit second derivative of `Real.arctan`:
`iteratedDeriv 2 arctan t = -2 * t / (1 + t ^ 2) ^ 2`. -/
theorem iteratedDeriv_arctan_two (t : ℝ) :
    iteratedDeriv 2 arctan t = -2 * t / (1 + t ^ 2) ^ 2 := by
  rw [iteratedDeriv_arctan_eq_eval_div (by omega) t, arctanDerivNumPoly_two]; simp [neg_mul]

/-- Explicit third derivative of `Real.arctan`:
`iteratedDeriv 3 arctan t = (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3`. -/
theorem iteratedDeriv_arctan_three (t : ℝ) :
    iteratedDeriv 3 arctan t = (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3 := by
  rw [iteratedDeriv_arctan_eq_eval_div (by omega) t, arctanDerivNumPoly_three]; simp

/-- Sharpness witness: the uniform factorial bound
`Real.abs_iteratedDeriv_inv_one_add_sq_le_factorial` is attained at `t = 0` for every even order
`n = 2 * k`. -/
theorem abs_iteratedDeriv_inv_one_add_sq_zero_even (k : ℕ) :
    |iteratedDeriv (2 * k) (fun s : ℝ ↦ (1 + s ^ 2)⁻¹) 0| = ((2 * k)! : ℝ) := by
  rw [iteratedDeriv_inv_one_add_sq_zero_even, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

end Real
