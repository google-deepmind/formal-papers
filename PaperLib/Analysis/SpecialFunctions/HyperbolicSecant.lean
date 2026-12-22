module


public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reciprocal Hyperbolic and Trigonometric Functions, Soliton ODEs, and Line Integrals

Develops the real and complex hyperbolic secant (`Real.sech`, `Complex.sech`), hyperbolic cosecant
(`Real.csch`, `Complex.csch`), and circular cosecant (`Real.csc`, `Complex.csc`), together with
their zero loci, Pythagorean and imaginary-shift identities, derivatives, nonlinear soliton and
Pöschl–Teller Sturm–Liouville differential identities, shifted-line improper integrals over `ℝ`,
and off-real period integrals over `[-π, π]`.

## Main declarations

* `Complex.sech`, `Complex.csch`, `Complex.csc`, `Real.sech`, `Real.csch`, `Real.csc`: reciprocal
  hyperbolic and circular functions with `_def` unfolding lemmas, `@[simp, grind =]` origin and
  parity rules, and real-axis coercions.
* `Complex.cosh_eq_zero_iff_re_im`, `Complex.cosh_ne_zero_of_cos_im_ne_zero`,
  `Complex.sinh_eq_zero_iff_re_im`, `Complex.sin_eq_zero_iff_re_im`,
  `Complex.sin_ne_zero_of_im_ne_zero`: Cartesian zero-locus characterizations and nonvanishing
  criteria on shifted horizontal lines.
* `Complex.one_sub_tanh_sq_eq_sech_sq`, `Real.one_sub_tanh_sq_eq_sech_sq`,
  `Complex.cot_sq_add_one`, `Complex.sech_I_mul_add_I_mul_pi_div_two`,
  `Complex.sech_I_mul_sub_I_mul_pi_div_two`, `Complex.sinh_half_pow_four_mul_csch_pow_three`:
  Pythagorean, imaginary-shift, and half-angle identities.
* `Real.hasDerivAt_sech`, `Real.deriv_sech`, `Real.contDiff_sech`, `Real.tendsto_sech_atTop`,
  `Real.tendsto_sech_atBot`, `Complex.hasDerivAt_sech`,
  `Complex.hasDerivAt_csc`: calculus and asymptotic decay.
* `Real.deriv_deriv_sech`, `Complex.deriv_deriv_sech`, `Real.deriv_deriv_sech_mul_tanh`,
  `Complex.deriv_deriv_sech_mul_tanh`, `Real.deriv_three_sech_sq`,
  `Real.deriv_three_two_mul_sech_sq`, `Complex.deriv_deriv_csc`,
  `Complex.deriv_deriv_csc_mul_cot`: cubic NLS, KdV, and Pöschl–Teller Sturm–Liouville
  differential identities.
* `Complex.integrable_sech_pow`, `Complex.integrable_sech_pow_mul_tanh_pow`,
  `Complex.integral_sech_sq`, `Complex.integral_sech_pow_four`, `Complex.integral_sech_pow_six`,
  `Complex.integral_sech_pow_eight`, `Complex.integral_sech_pow_mul_tanh`,
  `Complex.integral_sech_pow_mul_tanh_cube`, `Complex.integral_sech_sq_mul_tanh_sq`,
  `Complex.integral_sech_pow_four_mul_tanh_pow_four`: shifted-line improper integrals over `ℝ`.
* `Complex.intervalIntegrable_csc_pow_mul_cot_pow`, `Complex.integral_csc_pow_mul_cot`,
  `Complex.integral_csc_pow_two_mul`: off-real period integrals over `[-π, π]`.

## References

* Julia Cen, Francisco Correa, Andreas Fring, Takanobu Taira, *Stability in integrable nonlocal
  nonlinear equations*, arXiv:2112.12206 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Interval Real Topology

/-! ### Complex reciprocal hyperbolic and trigonometric functions -/

namespace Complex

/-- The complex hyperbolic secant `sech z = (cosh z)⁻¹`. -/
@[pp_nodot]
def sech (z : ℂ) : ℂ := (cosh z)⁻¹

/-- Definitional unfolding of `Complex.sech`. -/
theorem sech_def (z : ℂ) : sech z = (cosh z)⁻¹ := rfl

/-- The complex hyperbolic cosecant `csch z = (sinh z)⁻¹`. -/
@[pp_nodot]
def csch (z : ℂ) : ℂ := (sinh z)⁻¹

/-- Definitional unfolding of `Complex.csch`. -/
theorem csch_def (z : ℂ) : csch z = (sinh z)⁻¹ := rfl

/-- The complex circular cosecant `csc z = (sin z)⁻¹`. -/
@[pp_nodot]
def csc (z : ℂ) : ℂ := (sin z)⁻¹

/-- Definitional unfolding of `Complex.csc`. -/
theorem csc_def (z : ℂ) : csc z = (sin z)⁻¹ := rfl

/-- At the origin, `Complex.sech 0 = 1`. -/
@[simp, grind =]
theorem sech_zero : sech 0 = 1 := by simp [sech_def]

/-- At the origin, the totalized complex hyperbolic cosecant equals `0`. -/
@[simp, grind =]
theorem csch_zero : csch 0 = 0 := by simp [csch_def]

/-- At the origin, the totalized complex circular cosecant equals `0`. -/
@[simp, grind =]
theorem csc_zero : csc 0 = 0 := by simp [csc_def]

/-- Even parity of `Complex.sech`. -/
@[simp, grind =]
theorem sech_neg (z : ℂ) : sech (-z) = sech z := by simp [sech_def]

/-- Odd parity of `Complex.csch`. -/
@[simp, grind =]
theorem csch_neg (z : ℂ) : csch (-z) = -csch z := by simp [csch_def, inv_neg]

/-- Odd parity of `Complex.csc`. -/
@[simp, grind =]
theorem csc_neg (z : ℂ) : csc (-z) = -csc z := by simp [csc_def, inv_neg]

/-- Complex conjugation commutes with `Complex.sech`. -/
theorem sech_conj (z : ℂ) : sech (conj z) = conj (sech z) := by
  rw [sech_def, cosh_conj, ← map_inv₀, sech_def]

/-- Complex conjugation commutes with `Complex.csch`. -/
theorem csch_conj (z : ℂ) : csch (conj z) = conj (csch z) := by
  rw [csch_def, sinh_conj, ← map_inv₀, csch_def]

/-- Complex conjugation commutes with `Complex.csc`. -/
theorem csc_conj (z : ℂ) : csc (conj z) = conj (csc z) := by
  rw [csc_def, sin_conj, ← map_inv₀, csc_def]

end Complex

/-! ### Real reciprocal hyperbolic and trigonometric functions -/

namespace Real

/-- The real hyperbolic secant `sech x = (cosh x)⁻¹`. -/
@[pp_nodot]
def sech (x : ℝ) : ℝ := (cosh x)⁻¹

/-- Definitional unfolding of `Real.sech`. -/
theorem sech_def (x : ℝ) : sech x = (cosh x)⁻¹ := rfl

/-- The real hyperbolic cosecant `csch x = (sinh x)⁻¹`. -/
@[pp_nodot]
def csch (x : ℝ) : ℝ := (sinh x)⁻¹

/-- Definitional unfolding of `Real.csch`. -/
theorem csch_def (x : ℝ) : csch x = (sinh x)⁻¹ := rfl

/-- The real circular cosecant `csc x = (sin x)⁻¹`. -/
@[pp_nodot]
def csc (x : ℝ) : ℝ := (sin x)⁻¹

/-- Definitional unfolding of `Real.csc`. -/
theorem csc_def (x : ℝ) : csc x = (sin x)⁻¹ := rfl

/-- At the origin, `Real.sech 0 = 1`. -/
@[simp, grind =]
theorem sech_zero : sech 0 = 1 := by simp [sech_def]

/-- At the origin, `Real.csch 0 = 0`. -/
@[simp, grind =]
theorem csch_zero : csch 0 = 0 := by simp [csch_def]

/-- At the origin, `Real.csc 0 = 0`. -/
@[simp, grind =]
theorem csc_zero : csc 0 = 0 := by simp [csc_def]

/-- Even parity of `Real.sech`. -/
@[simp, grind =]
theorem sech_neg (x : ℝ) : sech (-x) = sech x := by simp [sech_def]

/-- Odd parity of `Real.csch`. -/
@[simp, grind =]
theorem csch_neg (x : ℝ) : csch (-x) = -csch x := by simp [csch_def, inv_neg]

/-- Odd parity of `Real.csc`. -/
@[simp, grind =]
theorem csc_neg (x : ℝ) : csc (-x) = -csc x := by simp [csc_def, inv_neg]

/-- `Real.sech` is always strictly positive. -/
theorem sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (cosh_pos x)

/-- `Real.sech x ≤ 1` for all `x : ℝ`. -/
theorem sech_le_one (x : ℝ) : sech x ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh x)

/-- Pythagorean identity `1 - tanh x ^ 2 = sech x ^ 2` on `ℝ`. -/
theorem one_sub_tanh_sq_eq_sech_sq (x : ℝ) : 1 - tanh x ^ 2 = sech x ^ 2 := by
  rw [one_sub_tanh_sq, sech_def, one_div, inv_pow]

end Real

namespace Complex

/-- Real-axis coercion of `Real.sech`. -/
@[simp, grind =]
theorem ofReal_sech (x : ℝ) : (Real.sech x : ℂ) = sech x := by simp [Real.sech_def, sech_def]

/-- Real-axis coercion of `Real.csch`. -/
@[simp, grind =]
theorem ofReal_csch (x : ℝ) : (Real.csch x : ℂ) = csch x := by simp [Real.csch_def, csch_def]

/-- Real-axis coercion of `Real.csc`. -/
@[simp, grind =]
theorem ofReal_csc (x : ℝ) : (Real.csc x : ℂ) = csc x := by simp [Real.csc_def, csc_def]

/-! ### Cartesian zero loci, Pythagorean identities, and imaginary-axis shifts -/

/-- Cartesian decomposition of `Complex.cosh`:
`cosh (u + v * I) = cosh u * cos v + sinh u * sin v * I`. -/
theorem cosh_ofReal_add_ofReal_mul_I (u v : ℝ) :
    cosh (u + v * I) = Real.cosh u * Real.cos v + Real.sinh u * Real.sin v * I := by
  rw [cosh_add, cosh_mul_I, sinh_mul_I]
  push_cast
  ring

/-- Cartesian decomposition of `Complex.sinh`:
`sinh (u + v * I) = sinh u * cos v + cosh u * sin v * I`. -/
theorem sinh_ofReal_add_ofReal_mul_I (u v : ℝ) :
    sinh (u + v * I) = Real.sinh u * Real.cos v + Real.cosh u * Real.sin v * I := by
  rw [sinh_add, cosh_mul_I, sinh_mul_I]
  push_cast
  ring

/-- Cartesian decomposition of `Complex.sin`:
`sin (u + v * I) = sin u * cosh v + cos u * sinh v * I`. -/
theorem sin_ofReal_add_ofReal_mul_I (u v : ℝ) :
    sin (u + v * I) = Real.sin u * Real.cosh v + Real.cos u * Real.sinh v * I := by
  rw [sin_add, sin_mul_I, cos_mul_I]
  push_cast
  ring

/-- Squared modulus of `Complex.cosh (u + v * I)` equals `Real.sinh u ^ 2 + Real.cos v ^ 2`. -/
theorem normSq_cosh_ofReal_add_ofReal_mul_I (u v : ℝ) :
    normSq (cosh (u + v * I)) = Real.sinh u ^ 2 + Real.cos v ^ 2 := by
  have hcast : cosh (u + v * I) =
      ((Real.cosh u * Real.cos v : ℝ) : ℂ) + ((Real.sinh u * Real.sin v : ℝ) : ℂ) * I := by
    rw [cosh_ofReal_add_ofReal_mul_I]
    push_cast
    ring
  rw [hcast, normSq_add_mul_I]
  have hc := Real.cosh_sq_sub_sinh_sq u
  have hs := Real.sin_sq_add_cos_sq v
  nlinarith

/-- Squared modulus of `Complex.sin (u + v * I)` equals `Real.sin u ^ 2 + Real.sinh v ^ 2`. -/
theorem normSq_sin_ofReal_add_ofReal_mul_I (u v : ℝ) :
    normSq (sin (u + v * I)) = Real.sin u ^ 2 + Real.sinh v ^ 2 := by
  have hcast : sin (u + v * I) =
      ((Real.sin u * Real.cosh v : ℝ) : ℂ) + ((Real.cos u * Real.sinh v : ℝ) : ℂ) * I := by
    rw [sin_ofReal_add_ofReal_mul_I]
    push_cast
    ring
  rw [hcast, normSq_add_mul_I]
  have hc := Real.cosh_sq_sub_sinh_sq v
  have hs := Real.sin_sq_add_cos_sq u
  nlinarith

/-- Zero locus of `Complex.cosh`: `cosh (u + v * I) = 0 ↔ u = 0 ∧ Real.cos v = 0`. -/
theorem cosh_eq_zero_iff_re_im (u v : ℝ) :
    cosh (u + v * I) = 0 ↔ u = 0 ∧ Real.cos v = 0 := by
  rw [← normSq_eq_zero, normSq_cosh_ofReal_add_ofReal_mul_I]
  have h1 : 0 ≤ Real.sinh u ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Real.cos v ^ 2 := sq_nonneg _
  constructor
  · intro h
    have hsh : Real.sinh u = 0 := sq_eq_zero_iff.mp (by linarith)
    have hcs : Real.cos v = 0 := sq_eq_zero_iff.mp (by linarith)
    exact ⟨Real.sinh_eq_zero.mp hsh, hcs⟩
  · rintro ⟨rfl, hcs⟩
    simp [hcs]

/-- Sufficient condition for `Complex.cosh z ≠ 0`: `Real.cos z.im ≠ 0`. -/
theorem cosh_ne_zero_of_cos_im_ne_zero {z : ℂ} (hz : Real.cos z.im ≠ 0) : cosh z ≠ 0 := by
  rw [← re_add_im z]
  intro h
  exact hz ((cosh_eq_zero_iff_re_im z.re z.im).mp h).2

/-- Zero locus of `Complex.sin`: `sin (u + v * I) = 0 ↔ Real.sin u = 0 ∧ v = 0`. -/
theorem sin_eq_zero_iff_re_im (u v : ℝ) :
    sin (u + v * I) = 0 ↔ Real.sin u = 0 ∧ v = 0 := by
  rw [← normSq_eq_zero, normSq_sin_ofReal_add_ofReal_mul_I]
  have h1 : 0 ≤ Real.sin u ^ 2 := sq_nonneg _
  have h2 : 0 ≤ Real.sinh v ^ 2 := sq_nonneg _
  constructor
  · intro h
    have hsn : Real.sin u = 0 := sq_eq_zero_iff.mp (by linarith)
    have hsh : Real.sinh v = 0 := sq_eq_zero_iff.mp (by linarith)
    exact ⟨hsn, Real.sinh_eq_zero.mp hsh⟩
  · rintro ⟨hsn, rfl⟩
    simp [hsn]

/-- Zero locus of `Complex.sinh`: `sinh (u + v * I) = 0 ↔ u = 0 ∧ Real.sin v = 0`. -/
theorem sinh_eq_zero_iff_re_im (u v : ℝ) :
    sinh (u + v * I) = 0 ↔ u = 0 ∧ Real.sin v = 0 := by
  have h : sinh (u + v * I) = -I * sin ((u + v * I) * I) := by
    rw [sin_mul_I]
    calc sinh (u + v * I) = -(I * I) * sinh (u + v * I) := by simp
      _ = -I * (sinh (u + v * I) * I) := by ring
  rw [h, mul_eq_zero]
  simp only [neg_eq_zero, I_ne_zero, false_or]
  have hmul : (u + v * I) * I = ((-v : ℝ) : ℂ) + (u : ℂ) * I := by
    calc (u + v * I) * I = u * I + v * (I * I) := by ring
      _ = ((-v : ℝ) : ℂ) + (u : ℂ) * I := by rw [I_mul_I, ofReal_neg]; ring
  rw [hmul, sin_eq_zero_iff_re_im, Real.sin_neg, neg_eq_zero]
  tauto

/-- Sufficient condition for `Complex.sin z ≠ 0`: `z.im ≠ 0`. -/
theorem sin_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : sin z ≠ 0 := by
  rw [← re_add_im z]
  intro h
  exact hz ((sin_eq_zero_iff_re_im z.re z.im).mp h).2

/-- Pythagorean identity `1 - tanh z ^ 2 = sech z ^ 2` for `cosh z ≠ 0`. -/
theorem one_sub_tanh_sq_eq_sech_sq {z : ℂ} (hz : cosh z ≠ 0) :
    1 - tanh z ^ 2 = sech z ^ 2 := by
  rw [tanh_eq_sinh_div_cosh, sech_def, inv_pow]
  field_simp [hz]
  have h := cosh_sq_sub_sinh_sq z
  linear_combination h

/-- Pythagorean identity `cot z ^ 2 + 1 = csc z ^ 2` for `sin z ≠ 0`. -/
theorem cot_sq_add_one {z : ℂ} (hz : sin z ≠ 0) :
    cot z ^ 2 + 1 = csc z ^ 2 := by
  rw [cot_eq_cos_div_sin, csc_def, inv_pow]
  field_simp [hz]
  exact cos_sq_add_sin_sq z

/-- `Complex.sech (I * z) = (Complex.cos z)⁻¹`. -/
theorem sech_I_mul (z : ℂ) : sech (I * z) = (cos z)⁻¹ := by
  rw [sech_def, mul_comm, cosh_mul_I]

/-- `Complex.cosh (z + I * π / 2) = I * Complex.sinh z`. -/
theorem cosh_add_I_mul_pi_div_two (z : ℂ) :
    cosh (z + I * π / 2) = I * sinh z := by
  have h : z + I * π / 2 = z + (π / 2 : ℝ) * I := by push_cast; ring
  rw [h, cosh_add, cosh_mul_I, sinh_mul_I]
  simp [mul_comm]

/-- `Complex.cosh (z - I * π / 2) = -I * Complex.sinh z`. -/
theorem cosh_sub_I_mul_pi_div_two (z : ℂ) :
    cosh (z - I * π / 2) = -I * sinh z := by
  have h : z - I * π / 2 = z + (-(π / 2) : ℝ) * I := by push_cast; ring
  rw [h, cosh_add, cosh_mul_I, sinh_mul_I]
  simp
  ring

/-- Conversion identity `sech (I * w + I * π / 2) = -csc w` for all `w : ℂ`. -/
theorem sech_I_mul_add_I_mul_pi_div_two (w : ℂ) :
    sech (I * w + I * π / 2) = -csc w := by
  rw [sech_def, cosh_add_I_mul_pi_div_two, mul_comm I w, sinh_mul_I, csc_def]
  have hI : I * (sin w * I) = -sin w := by
    calc I * (sin w * I) = (I * I) * sin w := by ring
      _ = -sin w := by simp
  rw [hI, inv_neg]

/-- Conversion identity `sech (I * w - I * π / 2) = csc w` for all `w : ℂ`. -/
theorem sech_I_mul_sub_I_mul_pi_div_two (w : ℂ) :
    sech (I * w - I * π / 2) = csc w := by
  rw [sech_def, cosh_sub_I_mul_pi_div_two, mul_comm I w, sinh_mul_I, csc_def]
  have hI : -I * (sin w * I) = sin w := by
    calc -I * (sin w * I) = -(I * I) * sin w := by ring
      _ = sin w := by simp
  rw [hI]

/-- Half-angle identity `sinh (z / 2) ^ 4 * csch z ^ 3 = sinh (z / 2) / (8 * cosh (z / 2) ^ 3)`
for all `z : ℂ`. -/
theorem sinh_half_pow_four_mul_csch_pow_three (z : ℂ) :
    sinh (z / 2) ^ 4 * csch z ^ 3 = sinh (z / 2) / (8 * cosh (z / 2) ^ 3) := by
  have h2 : sinh z = 2 * sinh (z / 2) * cosh (z / 2) := by
    have hz : z = 2 * (z / 2) := by ring
    conv_lhs => rw [hz, sinh_two_mul]
  rw [csch_def, h2]
  by_cases hs : sinh (z / 2) = 0
  · simp [hs]
  · by_cases hc : cosh (z / 2) = 0
    · simp [hc]
    · field_simp [hs, hc]
      ring

end Complex

/-! ### Derivatives, asymptotics, and nonlinear soliton differential identities -/

namespace Real

/-- Derivative of `Real.sech` on `ℝ`. -/
theorem hasDerivAt_sech (x : ℝ) : HasDerivAt sech (-sech x * tanh x) x := by
  have hc : cosh x ≠ 0 := (cosh_pos x).ne'
  have h : HasDerivAt (fun t ↦ (cosh t)⁻¹) (-(sinh x) / cosh x ^ 2) x :=
    (hasDerivAt_cosh x).inv hc
  rw [← funext sech_def] at h
  convert h using 1
  rw [sech_def, tanh_eq_sinh_div_cosh]
  field_simp [hc]

/-- `deriv Real.sech x = -Real.sech x * Real.tanh x`. -/
@[simp]
theorem deriv_sech (x : ℝ) : deriv sech x = -sech x * tanh x :=
  (hasDerivAt_sech x).deriv

/-- `Real.sech` is `C^n`-smooth for every `n : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_sech {n : WithTop ℕ∞} : ContDiff ℝ n sech := by
  rw [show sech = fun x ↦ (cosh x)⁻¹ from funext sech_def]
  exact contDiff_cosh.inv fun x ↦ (cosh_pos x).ne'

/-- `Real.sech` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_sech : Continuous sech :=
  (contDiff_sech (n := 0)).continuous

/-- `Real.sech x → 0` as `x → +∞`. -/
theorem tendsto_sech_atTop : Tendsto sech atTop (𝓝 0) := by
  rw [show sech = fun x ↦ (cosh x)⁻¹ from funext sech_def]
  exact tendsto_inv_atTop_zero.comp tendsto_cosh_atTop

/-- `Real.sech x → 0` as `x → -∞`. -/
theorem tendsto_sech_atBot : Tendsto sech atBot (𝓝 0) := by
  rw [show sech = fun x ↦ (cosh x)⁻¹ from funext sech_def]
  exact tendsto_inv_atTop_zero.comp tendsto_cosh_atBot

/-- Second derivative of `Real.sech`: `sech'' x = sech x - 2 * sech x ^ 3`. -/
theorem deriv_deriv_sech (x : ℝ) :
    deriv (deriv sech) x = sech x - 2 * sech x ^ 3 := by
  have h1 : deriv sech = fun t ↦ -sech t * tanh t := funext deriv_sech
  rw [h1]
  have hd : HasDerivAt (fun t ↦ -sech t * tanh t)
      (-(-sech x * tanh x) * tanh x + -sech x * (1 / cosh x ^ 2)) x :=
    (hasDerivAt_sech x).neg.mul (hasDerivAt_tanh x)
  rw [hd.deriv]
  have hsq : tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [one_sub_tanh_sq_eq_sech_sq x]
  have hc : 1 / cosh x ^ 2 = sech x ^ 2 := by rw [sech_def, one_div, inv_pow]
  rw [hc]
  calc -(-sech x * tanh x) * tanh x + -sech x * sech x ^ 2
      = sech x * tanh x ^ 2 - sech x ^ 3 := by ring
    _ = sech x * (1 - sech x ^ 2) - sech x ^ 3 := by rw [hsq]
    _ = sech x - 2 * sech x ^ 3 := by ring

/-- Second derivative of `Real.sech * Real.tanh`:
`(sech * tanh)'' x = sech x * tanh x - 6 * sech x ^ 3 * tanh x`. -/
theorem deriv_deriv_sech_mul_tanh (x : ℝ) :
    deriv (deriv (fun t ↦ sech t * tanh t)) x =
      sech x * tanh x - 6 * sech x ^ 3 * tanh x := by
  have h0 : (fun t ↦ sech t * tanh t) = fun t ↦ -deriv sech t := by
    ext t
    rw [deriv_sech]
    ring
  have h1 : deriv (fun t ↦ sech t * tanh t) = fun t ↦ -(sech t - 2 * sech t ^ 3) := by
    ext t
    rw [h0, deriv.fun_neg, deriv_deriv_sech]
  rw [h1]
  have hd : HasDerivAt (fun t ↦ -(sech t - 2 * sech t ^ 3))
      (-((-sech x * tanh x) - 2 * (3 * sech x ^ 2 * (-sech x * tanh x)))) x :=
    ((hasDerivAt_sech x).sub (((hasDerivAt_sech x).pow 3).const_mul 2)).neg
  rw [hd.deriv]
  ring

private lemma hasDerivAt_sech_sq (x : ℝ) :
    HasDerivAt (fun s ↦ sech s ^ 2) (-2 * sech x ^ 2 * tanh x) x := by
  convert (hasDerivAt_sech x).pow 2 using 1
  ring

private lemma hasDerivAt_sech_sq_deriv (x : ℝ) :
    HasDerivAt (fun s ↦ -2 * sech s ^ 2 * tanh s) (4 * sech x ^ 2 - 6 * sech x ^ 4) x := by
  have hd := ((hasDerivAt_sech x).pow 2).const_mul (-2) |>.mul (hasDerivAt_tanh x)
  refine hd.congr_deriv ?_
  have hsq : tanh x ^ 2 = 1 - sech x ^ 2 := by linarith [one_sub_tanh_sq_eq_sech_sq x]
  have hc : 1 / cosh x ^ 2 = sech x ^ 2 := by rw [sech_def, one_div, inv_pow]
  rw [hc]
  simp only [Nat.add_one_sub_one, Nat.cast_ofNat, pow_one, Pi.pow_apply]
  calc (-2 * (2 * sech x * (-sech x * tanh x))) * tanh x + (-2 * sech x ^ 2) * sech x ^ 2
      = 4 * sech x ^ 2 * tanh x ^ 2 - 2 * sech x ^ 4 := by ring
    _ = 4 * sech x ^ 2 * (1 - sech x ^ 2) - 2 * sech x ^ 4 := by rw [hsq]
    _ = 4 * sech x ^ 2 - 6 * sech x ^ 4 := by ring

/-- Third derivative identity for `Real.sech ^ 2`:
`(sech^2)''' x + 12 * sech x ^ 2 * (sech^2)' x = 4 * (sech^2)' x`. -/
theorem deriv_three_sech_sq (x : ℝ) :
    deriv (deriv (deriv (fun t ↦ sech t ^ 2))) x +
      12 * sech x ^ 2 * deriv (fun t ↦ sech t ^ 2) x =
      4 * deriv (fun t ↦ sech t ^ 2) x := by
  have h1 : deriv (fun s ↦ sech s ^ 2) = fun t ↦ -2 * sech t ^ 2 * tanh t :=
    funext fun t ↦ (hasDerivAt_sech_sq t).deriv
  have h2 : deriv (fun t ↦ -2 * sech t ^ 2 * tanh t) = fun t ↦ 4 * sech t ^ 2 - 6 * sech t ^ 4 :=
    funext fun t ↦ (hasDerivAt_sech_sq_deriv t).deriv
  have d3 : HasDerivAt (fun t ↦ 4 * sech t ^ 2 - 6 * sech t ^ 4)
      (4 * ((2 : ℕ) * sech x ^ (2 - 1) * (-sech x * tanh x)) -
        6 * ((4 : ℕ) * sech x ^ (4 - 1) * (-sech x * tanh x))) x :=
    (((hasDerivAt_sech x).pow 2).const_mul 4).sub (((hasDerivAt_sech x).pow 4).const_mul 6)
  rw [h1, h2, d3.deriv]
  simp only [Nat.add_one_sub_one, Nat.cast_ofNat, pow_one]
  ring

/-- Normalized KdV soliton profile identity for `u x = 2 * sech x ^ 2`:
`u''' x + 6 * u x * u' x = 4 * u' x`. -/
theorem deriv_three_two_mul_sech_sq (x : ℝ) :
    deriv (deriv (deriv (fun t ↦ 2 * sech t ^ 2))) x +
      6 * (2 * sech x ^ 2) * deriv (fun t ↦ 2 * sech t ^ 2) x =
      4 * deriv (fun t ↦ 2 * sech t ^ 2) x := by
  have h1 : deriv (fun t ↦ 2 * sech t ^ 2) = fun t ↦ 2 * deriv (fun s ↦ sech s ^ 2) t :=
    funext fun t ↦ deriv_const_mul 2 (hasDerivAt_sech_sq t).differentiableAt
  have h1' : deriv (fun s ↦ sech s ^ 2) = fun t ↦ -2 * sech t ^ 2 * tanh t :=
    funext fun t ↦ (hasDerivAt_sech_sq t).deriv
  have h2 : deriv (deriv (fun t ↦ 2 * sech t ^ 2)) =
      fun t ↦ 2 * deriv (deriv (fun s ↦ sech s ^ 2)) t :=
    funext fun t ↦ by
      rw [h1]
      exact deriv_const_mul 2 (h1' ▸ (hasDerivAt_sech_sq_deriv t).differentiableAt)
  have h2' : deriv (fun t ↦ -2 * sech t ^ 2 * tanh t) = fun t ↦ 4 * sech t ^ 2 - 6 * sech t ^ 4 :=
    funext fun t ↦ (hasDerivAt_sech_sq_deriv t).deriv
  have hd3 : DifferentiableAt ℝ (deriv (deriv (fun s ↦ sech s ^ 2))) x := by
    rw [h1', h2']
    exact ((((hasDerivAt_sech x).pow 2).const_mul 4).sub
      (((hasDerivAt_sech x).pow 4).const_mul 6)).differentiableAt
  rw [h2, deriv_const_mul 2 hd3, h1]
  linear_combination 2 * deriv_three_sech_sq x

end Real

namespace Complex

/-- Complex derivative of `Complex.sech` where `cosh z ≠ 0`. -/
theorem hasDerivAt_sech {z : ℂ} (hz : cosh z ≠ 0) :
    HasDerivAt sech (-sech z * tanh z) z := by
  have h : HasDerivAt (fun w ↦ (cosh w)⁻¹) (-(sinh z) / cosh z ^ 2) z :=
    (hasDerivAt_cosh z).inv hz
  rw [← funext sech_def] at h
  convert h using 1
  rw [sech_def, tanh_eq_sinh_div_cosh]
  field_simp [hz]

/-- Complex derivative of `Complex.csc` where `sin z ≠ 0`. -/
theorem hasDerivAt_csc {z : ℂ} (hz : sin z ≠ 0) :
    HasDerivAt csc (-csc z * cot z) z := by
  have h : HasDerivAt (fun w ↦ (sin w)⁻¹) (-(cos z) / sin z ^ 2) z :=
    (hasDerivAt_sin z).inv hz
  rw [← funext csc_def] at h
  convert h using 1
  rw [csc_def, cot_eq_cos_div_sin]
  field_simp [hz]

/-- Complex second derivative of `Complex.sech` on `{w | cosh w ≠ 0}`:
`sech'' z = sech z - 2 * sech z ^ 3`. -/
theorem deriv_deriv_sech {z : ℂ} (hz : cosh z ≠ 0) :
    deriv (deriv sech) z = sech z - 2 * sech z ^ 3 := by
  have hopen : IsOpen {w : ℂ | cosh w ≠ 0} := isOpen_ne.preimage continuous_cosh
  have heq : EqOn (deriv sech) (fun w ↦ -sech w * tanh w) {w : ℂ | cosh w ≠ 0} :=
    fun w hw ↦ (hasDerivAt_sech hw).deriv
  have htanh : HasDerivAt tanh (sech z ^ 2) z :=
    (hasDerivAt_tanh z hz).congr_deriv (by rw [sech_def, inv_pow, one_div])
  have hd : HasDerivAt (fun w ↦ -sech w * tanh w)
      (-(-sech z * tanh z) * tanh z + -sech z * sech z ^ 2) z :=
    (hasDerivAt_sech hz).neg.mul htanh
  rw [(hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hopen.mem_nhds hz))).deriv]
  have hsq : tanh z ^ 2 = 1 - sech z ^ 2 := by
    linear_combination -one_sub_tanh_sq_eq_sech_sq hz
  calc -(-sech z * tanh z) * tanh z + -sech z * sech z ^ 2
      = sech z * tanh z ^ 2 - sech z ^ 3 := by ring
    _ = sech z * (1 - sech z ^ 2) - sech z ^ 3 := by rw [hsq]
    _ = sech z - 2 * sech z ^ 3 := by ring

/-- Complex second derivative of `Complex.sech * Complex.tanh` on `{w | cosh w ≠ 0}`:
`(sech * tanh)'' z = sech z * tanh z - 6 * sech z ^ 3 * tanh z`. -/
theorem deriv_deriv_sech_mul_tanh {z : ℂ} (hz : cosh z ≠ 0) :
    deriv (deriv (fun w ↦ sech w * tanh w)) z =
      sech z * tanh z - 6 * sech z ^ 3 * tanh z := by
  have hopen : IsOpen {w : ℂ | cosh w ≠ 0} := isOpen_ne.preimage continuous_cosh
  have heq1 : EqOn (deriv (fun w ↦ sech w * tanh w))
      (fun w ↦ -(sech w - 2 * sech w ^ 3)) {w : ℂ | cosh w ≠ 0} := by
    intro w hw
    have h0 : EqOn (fun s ↦ sech s * tanh s) (fun s ↦ -deriv sech s) {s : ℂ | cosh s ≠ 0} := by
      intro s hs
      dsimp only
      rw [(hasDerivAt_sech hs).deriv]
      ring
    rw [Filter.EventuallyEq.deriv_eq (h0.eventuallyEq_of_mem (hopen.mem_nhds hw)),
      deriv.fun_neg, deriv_deriv_sech hw]
  have hd : HasDerivAt (fun w ↦ -(sech w - 2 * sech w ^ 3))
      (-((-sech z * tanh z) - 2 * ((3 : ℕ) * sech z ^ (3 - 1) * (-sech z * tanh z)))) z :=
    ((hasDerivAt_sech hz).sub (((hasDerivAt_sech hz).pow 3).const_mul 2)).neg
  rw [(hd.congr_of_eventuallyEq (heq1.eventuallyEq_of_mem (hopen.mem_nhds hz))).deriv]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  ring

/-- Complex second derivative of `Complex.csc` on `{w | sin w ≠ 0}`:
`csc'' z = 2 * csc z ^ 3 - csc z`. -/
theorem deriv_deriv_csc {z : ℂ} (hz : sin z ≠ 0) :
    deriv (deriv csc) z = 2 * csc z ^ 3 - csc z := by
  have hopen : IsOpen {w : ℂ | sin w ≠ 0} := isOpen_ne.preimage continuous_sin
  have heq : EqOn (deriv csc) (fun w ↦ -csc w * cot w) {w : ℂ | sin w ≠ 0} :=
    fun w hw ↦ (hasDerivAt_csc hw).deriv
  have hcot : HasDerivAt cot (-csc z ^ 2) z :=
    (hasDerivAt_cot hz).congr_deriv (by rw [csc_def, inv_pow, neg_div, one_div])
  have hd : HasDerivAt (fun w ↦ -csc w * cot w)
      (-(-csc z * cot z) * cot z + -csc z * (-csc z ^ 2)) z :=
    (hasDerivAt_csc hz).neg.mul hcot
  rw [(hd.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (hopen.mem_nhds hz))).deriv]
  have hsq : cot z ^ 2 = csc z ^ 2 - 1 := by
    linear_combination cot_sq_add_one hz
  calc -(-csc z * cot z) * cot z + -csc z * (-csc z ^ 2)
      = csc z * cot z ^ 2 + csc z ^ 3 := by ring
    _ = csc z * (csc z ^ 2 - 1) + csc z ^ 3 := by rw [hsq]
    _ = 2 * csc z ^ 3 - csc z := by ring

/-- Complex second derivative of `Complex.csc * Complex.cot` on `{w | sin w ≠ 0}`:
`(csc * cot)'' z = 6 * csc z ^ 3 * cot z - csc z * cot z`. -/
theorem deriv_deriv_csc_mul_cot {z : ℂ} (hz : sin z ≠ 0) :
    deriv (deriv (fun w ↦ csc w * cot w)) z =
      6 * csc z ^ 3 * cot z - csc z * cot z := by
  have hopen : IsOpen {w : ℂ | sin w ≠ 0} := isOpen_ne.preimage continuous_sin
  have heq1 : EqOn (deriv (fun w ↦ csc w * cot w))
      (fun w ↦ -(2 * csc w ^ 3 - csc w)) {w : ℂ | sin w ≠ 0} := by
    intro w hw
    have h0 : EqOn (fun s ↦ csc s * cot s) (fun s ↦ -deriv csc s) {s : ℂ | sin s ≠ 0} := by
      intro s hs
      dsimp only
      rw [(hasDerivAt_csc hs).deriv]
      ring
    rw [Filter.EventuallyEq.deriv_eq (h0.eventuallyEq_of_mem (hopen.mem_nhds hw)),
      deriv.fun_neg, deriv_deriv_csc hw]
  have hd : HasDerivAt (fun w ↦ -(2 * csc w ^ 3 - csc w))
      (-(2 * ((3 : ℕ) * csc z ^ (3 - 1) * (-csc z * cot z)) - (-csc z * cot z))) z :=
    ((((hasDerivAt_csc hz).pow 3).const_mul 2).sub (hasDerivAt_csc hz)).neg
  rw [(hd.congr_of_eventuallyEq (heq1.eventuallyEq_of_mem (hopen.mem_nhds hz))).deriv]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  ring

end Complex

/-! ### Shifted-line improper integrals over `ℝ` -/

namespace Complex

private lemma continuous_sech_line {a : ℝ} {b : ℂ} (hb : Real.cos b.im ≠ 0) :
    Continuous (fun x : ℝ ↦ sech (a * x + b)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hne : cosh (a * x + b) ≠ 0 :=
    cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
  have haff : ContinuousAt (fun t : ℝ ↦ (a : ℂ) * t + b) x := by fun_prop
  exact (hasDerivAt_sech hne).continuousAt.comp (f := fun t : ℝ ↦ (a : ℂ) * t + b) haff

private lemma continuous_tanh_line {a : ℝ} {b : ℂ} (hb : Real.cos b.im ≠ 0) :
    Continuous (fun x : ℝ ↦ tanh (a * x + b)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hne : cosh (a * x + b) ≠ 0 :=
    cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
  have haff : ContinuousAt (fun t : ℝ ↦ (a : ℂ) * t + b) x := by fun_prop
  exact (hasDerivAt_tanh _ hne).continuousAt.comp (f := fun t : ℝ ↦ (a : ℂ) * t + b) haff

/-- Uniform exponential decay bound
`‖Complex.sech (u + v * I)‖ ≤ (4 / |Real.cos v|) * Real.exp (-|u|)` when `Real.cos v ≠ 0`. -/
theorem norm_sech_add_le (u v : ℝ) (hv : Real.cos v ≠ 0) :
    ‖sech (u + v * I)‖ ≤ (4 / |Real.cos v|) * Real.exp (-|u|) := by
  have hnsq : normSq (cosh (u + v * I)) = Real.sinh u ^ 2 + Real.cos v ^ 2 :=
    normSq_cosh_ofReal_add_ofReal_mul_I u v
  have hcos_pos : 0 < Real.cos v ^ 2 := sq_pos_of_ne_zero hv
  have hnorm_pos : 0 < ‖cosh (u + v * I)‖ := by
    rw [norm_def]
    exact Real.sqrt_pos.mpr (by linarith [sq_nonneg (Real.sinh u)])
  have hcos_le : ‖sech (u + v * I)‖ ≤ |Real.cos v|⁻¹ := by
    rw [sech_def, norm_inv, inv_le_inv₀ hnorm_pos (abs_pos.mpr hv), ← Real.sqrt_sq_eq_abs, norm_def]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sinh u)])
  have hexp_ge_one : ∀ t : ℝ, t ≤ 1 → 1 ≤ 4 * Real.exp (-t) := fun t ht ↦ by
    have h1 : Real.exp (-1) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.exp_one_lt_d9])
    linarith
  by_cases hu : |u| ≤ 1
  · calc ‖sech (u + v * I)‖ ≤ |Real.cos v|⁻¹ := hcos_le
      _ = |Real.cos v|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Real.cos v|⁻¹ * (4 * Real.exp (-|u|)) :=
        mul_le_mul_of_nonneg_left (hexp_ge_one |u| hu) (inv_nonneg.mpr (abs_nonneg _))
      _ = (4 / |Real.cos v|) * Real.exp (-|u|) := by ring
  · push Not at hu
    have hsinh_ge : Real.exp |u| / 4 ≤ |Real.sinh u| := by
      have habs : |Real.sinh u| = (Real.exp |u| - Real.exp (-|u|)) / 2 := by
        rcases le_total 0 u with h0 | h0
        · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0), abs_of_nonneg h0, Real.sinh_eq]
        · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr h0), abs_of_nonpos h0, Real.sinh_eq, neg_neg]
          ring
      have hle : Real.exp (-|u|) ≤ Real.exp |u| / 2 := by
        have hpos : Real.exp (-|u|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hgt : 2 ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
        linarith
      linarith
    have hsech_le : ‖sech (u + v * I)‖ ≤ 4 * Real.exp (-|u|) := by
      rw [sech_def, norm_inv, Real.exp_neg]
      have h1 : Real.exp |u| ≤ 4 * ‖cosh (u + v * I)‖ := by
        have h2 : Real.exp |u| / 4 ≤ ‖cosh (u + v * I)‖ := by
          refine hsinh_ge.trans ?_
          rw [← Real.sqrt_sq_eq_abs, norm_def]
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos v)])
        linarith
      calc ‖cosh (u + v * I)‖⁻¹
          = (4 * ‖cosh (u + v * I)‖)⁻¹ * 4 := by field_simp [hnorm_pos.ne']
        _ ≤ (Real.exp |u|)⁻¹ * 4 := by gcongr
        _ = 4 * (Real.exp |u|)⁻¹ := mul_comm _ _
    have hinv_ge : 1 ≤ |Real.cos v|⁻¹ :=
      one_le_inv₀ (abs_pos.mpr hv) |>.mpr (Real.abs_cos_le_one v)
    calc ‖sech (u + v * I)‖ ≤ 4 * Real.exp (-|u|) := hsech_le
      _ = 1 * (4 * Real.exp (-|u|)) := (one_mul _).symm
      _ ≤ |Real.cos v|⁻¹ * (4 * Real.exp (-|u|)) :=
        mul_le_mul_of_nonneg_right hinv_ge (by positivity)
      _ = (4 / |Real.cos v|) * Real.exp (-|u|) := by ring

/-- Uniform bound on `‖Complex.tanh (u + v * I)‖` when `Real.cos v ≠ 0`. -/
theorem norm_tanh_add_le (u v : ℝ) (hv : Real.cos v ≠ 0) :
    ‖tanh (u + v * I)‖ ≤ Real.cosh 1 / |Real.cos v| + 8 := by
  have hnsq : normSq (cosh (u + v * I)) = Real.sinh u ^ 2 + Real.cos v ^ 2 :=
    normSq_cosh_ofReal_add_ofReal_mul_I u v
  have hcos_pos : 0 < Real.cos v ^ 2 := sq_pos_of_ne_zero hv
  have hsinh_le : ‖sinh (u + v * I)‖ ≤ Real.cosh u := by
    rw [← Real.sqrt_sq (Real.cosh_pos u).le, norm_def]
    apply Real.sqrt_le_sqrt
    have hcast : sinh (u + v * I) =
        ((Real.sinh u * Real.cos v : ℝ) : ℂ) + ((Real.cosh u * Real.sin v : ℝ) : ℂ) * I := by
      rw [sinh_ofReal_add_ofReal_mul_I]
      push_cast
      ring
    rw [hcast, normSq_add_mul_I]
    have hc := Real.cosh_sq_sub_sinh_sq u
    have hs := Real.sin_sq_add_cos_sq v
    nlinarith
  rw [tanh_eq_sinh_div_cosh, norm_div]
  by_cases hu : |u| ≤ 1
  · have hcosh_le : Real.cosh u ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa using hu)
    have hcosh_ge : |Real.cos v| ≤ ‖cosh (u + v * I)‖ := by
      rw [← Real.sqrt_sq_eq_abs, norm_def]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.sinh u)])
    calc ‖sinh (u + v * I)‖ / ‖cosh (u + v * I)‖
        ≤ Real.cosh u / |Real.cos v| :=
          div_le_div₀ (Real.cosh_pos u).le hsinh_le (abs_pos.mpr hv) hcosh_ge
      _ ≤ Real.cosh 1 / |Real.cos v| := by gcongr
      _ ≤ Real.cosh 1 / |Real.cos v| + 8 := by linarith
  · push Not at hu
    have hsinh_ge : Real.exp |u| / 4 ≤ |Real.sinh u| := by
      have habs : |Real.sinh u| = (Real.exp |u| - Real.exp (-|u|)) / 2 := by
        rcases le_total 0 u with h0 | h0
        · rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr h0), abs_of_nonneg h0, Real.sinh_eq]
        · rw [abs_of_nonpos (Real.sinh_nonpos_iff.mpr h0), abs_of_nonpos h0, Real.sinh_eq, neg_neg]
          ring
      have hle : Real.exp (-|u|) ≤ Real.exp |u| / 2 := by
        have hpos : Real.exp (-|u|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hgt : 2 ≤ Real.exp |u| := by linarith [Real.add_one_le_exp |u|]
        linarith
      linarith
    have hcosh_le_exp : Real.cosh u ≤ 2 * Real.exp |u| := by
      rw [Real.cosh_eq]
      have h1 : Real.exp u ≤ Real.exp |u| := Real.exp_le_exp.mpr (le_abs_self u)
      have h2 : Real.exp (-u) ≤ Real.exp |u| := Real.exp_le_exp.mpr (neg_le_abs u)
      linarith [Real.exp_pos |u|]
    have hcosh_ge : Real.exp |u| / 4 ≤ ‖cosh (u + v * I)‖ := by
      refine hsinh_ge.trans ?_
      rw [← Real.sqrt_sq_eq_abs, norm_def]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (Real.cos v)])
    have hdiv8 : ‖sinh (u + v * I)‖ / ‖cosh (u + v * I)‖ ≤ 8 := by
      calc ‖sinh (u + v * I)‖ / ‖cosh (u + v * I)‖
          ≤ (2 * Real.exp |u|) / (Real.exp |u| / 4) :=
            div_le_div₀ (by positivity) (hsinh_le.trans hcosh_le_exp) (by positivity) hcosh_ge
        _ = 8 := by field_simp [(Real.exp_pos |u|).ne']; norm_num
    linarith [div_nonneg (Real.cosh_pos 1).le (abs_nonneg (Real.cos v))]

private lemma integrable_exp_neg_abs_line {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (-|a * x + c|)) := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-|x|)) := by
    have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
        (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
    have hIic : IntegrableOn (fun x : ℝ ↦ Real.exp (-|x|)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0).congr_fun
        (fun x hx ↦ by simp [abs_of_nonpos hx]) measurableSet_Iic
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  have h2 : Integrable (fun x : ℝ ↦ Real.exp (-|a * x|)) := h1.comp_mul_left' ha
  have h3 : Integrable (fun x : ℝ ↦ Real.exp (-|a * (x + c / a)|)) := h2.comp_add_right (c / a)
  refine h3.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_add, mul_div_cancel₀ _ ha]

/-- Along a non-singular horizontal line `x ↦ a * x + b` (`a ≠ 0`, `Real.cos b.im ≠ 0`),
`x ↦ sech (a * x + b) ^ k * tanh (a * x + b) ^ m` is Lebesgue integrable on `ℝ` for all `k ≥ 1`. -/
theorem integrable_sech_pow_mul_tanh_pow {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Integrable (fun x : ℝ ↦ sech (a * x + b) ^ k * tanh (a * x + b) ^ m) := by
  have hcont : Continuous (fun x : ℝ ↦ sech (a * x + b) ^ k * tanh (a * x + b) ^ m) :=
    ((continuous_sech_line hb).pow k).mul ((continuous_tanh_line hb).pow m)
  set C := (4 / |Real.cos b.im|) ^ k * (Real.cosh 1 / |Real.cos b.im| + 8) ^ m
  have hdom : Integrable (fun x : ℝ ↦ C * Real.exp (-|a * x + b.re|)) :=
    (integrable_exp_neg_abs_line ha b.re).const_mul C
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hz : (a * x + b) = ((a * x + b.re : ℝ) : ℂ) + (b.im : ℝ) * I := by
    apply Complex.ext <;> simp
  have hs1 : ‖sech (a * x + b)‖ ≤ (4 / |Real.cos b.im|) * Real.exp (-|a * x + b.re|) := by
    rw [hz]
    exact norm_sech_add_le (a * x + b.re) b.im hb
  have ht1 : ‖tanh (a * x + b)‖ ≤ Real.cosh 1 / |Real.cos b.im| + 8 := by
    rw [hz]
    exact norm_tanh_add_le (a * x + b.re) b.im hb
  have hexp_le : Real.exp (-|a * x + b.re|) ^ k ≤ Real.exp (-|a * x + b.re|) := by
    have hle1 : Real.exp (-|a * x + b.re|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (a * x + b.re)])
    exact pow_le_of_le_one (Real.exp_pos _).le hle1 (by omega)
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖sech (a * x + b)‖ ^ k * ‖tanh (a * x + b)‖ ^ m
      ≤ ((4 / |Real.cos b.im|) * Real.exp (-|a * x + b.re|)) ^ k *
          (Real.cosh 1 / |Real.cos b.im| + 8) ^ m := by
        gcongr
    _ = C * Real.exp (-|a * x + b.re|) ^ k := by
        rw [mul_pow]
        ring
    _ ≤ C * Real.exp (-|a * x + b.re|) := by
        gcongr

/-- Along a non-singular horizontal line `x ↦ a * x + b` (`a ≠ 0`, `Real.cos b.im ≠ 0`),
`x ↦ sech (a * x + b) ^ k` is Lebesgue integrable on `ℝ` for every `k ≥ 1`. -/
theorem integrable_sech_pow {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun x : ℝ ↦ sech (a * x + b) ^ k) := by
  simpa using integrable_sech_pow_mul_tanh_pow ha b hb hk 0

private lemma tendsto_cexp_line_atBot {a : ℝ} (ha : a < 0) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ cexp (a * x + b)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun x : ℝ ↦ ‖cexp (a * x + b)‖) = fun x : ℝ ↦ Real.exp (a * x + b.re) := by
    ext x
    rw [norm_exp]
    simp
  rw [hnorm]
  have hlin : Tendsto (fun x : ℝ ↦ a * x + b.re) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg ha).atBot_add tendsto_const_nhds
  exact Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_cexp_neg_line_atTop {a : ℝ} (ha : 0 < a) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ cexp (-(a * x + b))) atTop (𝓝 0) := by
  refine (tendsto_cexp_line_atBot (a := -a) (neg_neg_of_pos ha) (-b)).congr fun x ↦ ?_
  congr 1
  push_cast
  ring

private lemma tendsto_sech_line_atTop {a : ℝ} (ha : a ≠ 0) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ sech (a * x + b)) atTop (𝓝 0) := by
  rcases ha.lt_or_gt with ha_neg | ha_pos
  · have h : (fun x : ℝ ↦ sech ((a : ℂ) * x + b)) =
        fun x : ℝ ↦ (2 * cexp ((a : ℂ) * x + b)) / (cexp (2 * ((a : ℂ) * x + b)) + 1) := by
      ext x
      rw [sech_def, cosh]
      have hne : cexp ((a : ℂ) * x + b) ≠ 0 := exp_ne_zero _
      have hneg : cexp (-((a : ℂ) * x + b)) = (cexp ((a : ℂ) * x + b))⁻¹ := exp_neg _
      have h2 : cexp (2 * ((a : ℂ) * x + b)) = cexp ((a : ℂ) * x + b) ^ 2 := by
        rw [sq, ← exp_add]
        congr 1
        ring
      rw [hneg, h2]
      field_simp [hne]
    rw [h]
    have hnum : Tendsto (fun x : ℝ ↦ 2 * cexp ((a : ℂ) * x + b)) atTop (𝓝 0) := by
      simpa using (tendsto_cexp_line_atBot (a := a) ha_neg b).const_mul 2
    have hden : Tendsto (fun x : ℝ ↦ cexp (2 * ((a : ℂ) * x + b)) + 1) atTop (𝓝 (0 + 1)) := by
      have h2 : Tendsto (fun x : ℝ ↦ cexp (2 * ((a : ℂ) * x + b))) atTop (𝓝 0) := by
        refine (tendsto_cexp_line_atBot (a := 2 * a) (by linarith) (2 * b)).congr fun x ↦ ?_
        congr 1
        push_cast
        ring
      exact h2.add tendsto_const_nhds
    have hdiv : Tendsto (fun x : ℝ ↦ (2 * cexp ((a : ℂ) * x + b)) /
        (cexp (2 * ((a : ℂ) * x + b)) + 1)) atTop (𝓝 (0 / (0 + 1))) :=
      hnum.div hden (by norm_num)
    simpa using hdiv
  · have h : (fun x : ℝ ↦ sech ((a : ℂ) * x + b)) =
        fun x : ℝ ↦ (2 * cexp (-((a : ℂ) * x + b))) /
          (1 + cexp (-2 * ((a : ℂ) * x + b))) := by
      ext x
      rw [sech_def, cosh]
      have hne : cexp (-((a : ℂ) * x + b)) ≠ 0 := exp_ne_zero _
      have hpos : cexp ((a : ℂ) * x + b) = (cexp (-((a : ℂ) * x + b)))⁻¹ := by
        rw [← exp_neg, neg_neg]
      have h2 : cexp (-2 * ((a : ℂ) * x + b)) = cexp (-((a : ℂ) * x + b)) ^ 2 := by
        rw [sq, ← exp_add]
        congr 1
        ring
      rw [hpos, h2]
      field_simp [hne]
    rw [h]
    have hnum : Tendsto (fun x : ℝ ↦ 2 * cexp (-((a : ℂ) * x + b))) atTop (𝓝 0) := by
      simpa using (tendsto_cexp_neg_line_atTop (a := a) ha_pos b).const_mul 2
    have hden : Tendsto (fun x : ℝ ↦ 1 + cexp (-2 * ((a : ℂ) * x + b))) atTop (𝓝 (1 + 0)) := by
      have h2 : Tendsto (fun x : ℝ ↦ cexp (-2 * ((a : ℂ) * x + b))) atTop (𝓝 0) := by
        refine (tendsto_cexp_neg_line_atTop (a := 2 * a) (by linarith) (2 * b)).congr fun x ↦ ?_
        congr 1
        push_cast
        ring
      exact tendsto_const_nhds.add h2
    have hdiv : Tendsto (fun x : ℝ ↦ (2 * cexp (-((a : ℂ) * x + b))) /
        (1 + cexp (-2 * ((a : ℂ) * x + b)))) atTop (𝓝 (0 / (1 + 0))) :=
      hnum.div hden (by norm_num)
    simpa using hdiv

private lemma tendsto_sech_line_atBot {a : ℝ} (ha : a ≠ 0) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ sech (a * x + b)) atBot (𝓝 0) := by
  have ht := (tendsto_sech_line_atTop (neg_ne_zero.mpr ha) b).comp tendsto_neg_atBot_atTop
  refine ht.congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  push_cast
  ring_nf

private def lineSign (a : ℝ) : ℂ :=
  if 0 < a then 1 else -1

private lemma lineSign_sq {a : ℝ} : lineSign a ^ 2 = 1 := by
  unfold lineSign
  split_ifs <;> norm_num

private lemma lineSign_div {a : ℝ} (ha : a ≠ 0) : lineSign a / a = 1 / |a| := by
  unfold lineSign
  rcases ha.lt_or_gt with ha_neg | ha_pos
  · have hnot : ¬ (0 < a) := not_lt.mpr ha_neg.le
    simp only [hnot, ↓reduceIte, abs_of_neg ha_neg, ofReal_neg]
    ring
  · simp only [ha_pos, ↓reduceIte, abs_of_pos ha_pos]

private lemma tendsto_tanh_line_atTop {a : ℝ} (ha : a ≠ 0) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ tanh (a * x + b)) atTop (𝓝 (lineSign a)) := by
  rcases ha.lt_or_gt with ha_neg | ha_pos
  · have hnot : ¬ (0 < a) := not_lt.mpr ha_neg.le
    have hsign : lineSign a = -1 := by simp [lineSign, hnot]
    rw [hsign]
    have h : (fun x : ℝ ↦ tanh ((a : ℂ) * x + b)) =
        fun x : ℝ ↦ (cexp (2 * ((a : ℂ) * x + b)) - 1) /
          (cexp (2 * ((a : ℂ) * x + b)) + 1) := by
      ext x
      rw [tanh_eq_sinh_div_cosh, sinh, cosh]
      have hne : cexp ((a : ℂ) * x + b) ≠ 0 := exp_ne_zero _
      have hneg : cexp (-((a : ℂ) * x + b)) = (cexp ((a : ℂ) * x + b))⁻¹ := exp_neg _
      have h2 : cexp (2 * ((a : ℂ) * x + b)) = cexp ((a : ℂ) * x + b) ^ 2 := by
        rw [sq, ← exp_add]; congr 1; ring
      rw [hneg, h2]
      field_simp [hne]
    rw [h]
    have h2 : Tendsto (fun x : ℝ ↦ cexp (2 * ((a : ℂ) * x + b))) atTop (𝓝 0) := by
      refine (tendsto_cexp_line_atBot (a := 2 * a) (by linarith) (2 * b)).congr fun x ↦ ?_
      congr 1
      push_cast
      ring
    have hdiv : Tendsto (fun x : ℝ ↦ (cexp (2 * ((a : ℂ) * x + b)) - 1) /
        (cexp (2 * ((a : ℂ) * x + b)) + 1)) atTop (𝓝 ((0 - 1) / (0 + 1))) :=
      (h2.sub tendsto_const_nhds).div (h2.add tendsto_const_nhds) (by norm_num)
    simpa using hdiv
  · have hsign : lineSign a = 1 := by simp [lineSign, ha_pos]
    rw [hsign]
    have h : (fun x : ℝ ↦ tanh ((a : ℂ) * x + b)) =
        fun x : ℝ ↦ (1 - cexp (-2 * ((a : ℂ) * x + b))) /
          (1 + cexp (-2 * ((a : ℂ) * x + b))) := by
      ext x
      rw [tanh_eq_sinh_div_cosh, sinh, cosh]
      have hne : cexp (-((a : ℂ) * x + b)) ≠ 0 := exp_ne_zero _
      have hpos : cexp ((a : ℂ) * x + b) = (cexp (-((a : ℂ) * x + b)))⁻¹ := by
        rw [← exp_neg, neg_neg]
      have h2 : cexp (-2 * ((a : ℂ) * x + b)) = cexp (-((a : ℂ) * x + b)) ^ 2 := by
        rw [sq, ← exp_add]; congr 1; ring
      rw [hpos, h2]
      field_simp [hne]
    rw [h]
    have h2 : Tendsto (fun x : ℝ ↦ cexp (-2 * ((a : ℂ) * x + b))) atTop (𝓝 0) := by
      refine (tendsto_cexp_neg_line_atTop (a := 2 * a) (by linarith) (2 * b)).congr fun x ↦ ?_
      congr 1
      push_cast
      ring
    have hdiv : Tendsto (fun x : ℝ ↦ (1 - cexp (-2 * ((a : ℂ) * x + b))) /
        (1 + cexp (-2 * ((a : ℂ) * x + b)))) atTop (𝓝 ((1 - 0) / (1 + 0))) :=
      (tendsto_const_nhds.sub h2).div (tendsto_const_nhds.add h2) (by norm_num)
    simpa using hdiv

private lemma tendsto_tanh_line_atBot {a : ℝ} (ha : a ≠ 0) (b : ℂ) :
    Tendsto (fun x : ℝ ↦ tanh (a * x + b)) atBot (𝓝 (-lineSign a)) := by
  have hsign : lineSign (-a) = -lineSign a := by
    unfold lineSign
    rcases ha.lt_or_gt with ha_neg | ha_pos
    · have h1 : ¬ (0 < a) := not_lt.mpr ha_neg.le
      have h2 : 0 < -a := neg_pos.mpr ha_neg
      simp [h1, h2]
    · have h2 : ¬ (0 < -a) := not_lt.mpr (neg_nonpos.mpr ha_pos.le)
      simp [ha_pos, h2]
  have ht := (tendsto_tanh_line_atTop (neg_ne_zero.mpr ha) b).comp tendsto_neg_atBot_atTop
  rw [hsign] at ht
  refine ht.congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  push_cast
  ring_nf

private lemma integral_eq_sub_of_hasDerivAt_of_tendsto {F g : ℝ → ℂ} {L₁ L₂ : ℂ}
    (hg : Integrable g) (hF : ∀ x : ℝ, HasDerivAt F (g x) x)
    (hbot : Tendsto F atBot (𝓝 L₁)) (htop : Tendsto F atTop (𝓝 L₂)) :
    ∫ x : ℝ, g x = L₂ - L₁ := by
  have h1 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, g x) atTop (𝓝 (∫ x : ℝ, g x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id
  have h2 : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, g x) atTop (𝓝 (L₂ - L₁)) := by
    have heq : (fun R : ℝ ↦ ∫ x in (-R)..R, g x) = fun R ↦ F R - F (-R) := by
      ext R
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hF x) hg.intervalIntegrable
    rw [heq]
    exact htop.sub (hbot.comp tendsto_neg_atTop_atBot)
  exact tendsto_nhds_unique h1 h2

private lemma hasDerivAt_tanh_line {a : ℝ} (b : ℂ) (hb : Real.cos b.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ tanh (a * t + b)) (a * sech (a * x + b) ^ 2) x := by
  have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
  have hlin : HasDerivAt (fun t : ℝ ↦ (a : ℂ) * t + b) a x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (a : ℂ)).add_const b
  have hd := ((hasDerivAt_tanh _ hne).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
  refine hd.congr_deriv ?_
  simp [sech_def, inv_pow, one_div]

private lemma hasDerivAt_sech_line {a : ℝ} (b : ℂ) (hb : Real.cos b.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ sech (a * t + b)) (-a * sech (a * x + b) * tanh (a * x + b)) x := by
  have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
  have hlin : HasDerivAt (fun t : ℝ ↦ (a : ℂ) * t + b) a x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (a : ℂ)).add_const b
  have hd := ((hasDerivAt_sech hne).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
  refine hd.congr_deriv ?_
  simp
  ring

private lemma integral_odd_tanh_poly {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0)
    (P : ℂ → ℂ) (P' : ℂ → ℂ)
    (hP : ∀ y : ℂ, HasDerivAt P (P' y) y)
    (hodd : ∀ y : ℂ, P (-y) = -P y)
    (hint : Integrable (fun x : ℝ ↦ P' (tanh (a * x + b)) * sech (a * x + b) ^ 2)) :
    ∫ x : ℝ, P' (tanh (a * x + b)) * sech (a * x + b) ^ 2 =
      (2 * P (lineSign a)) / a := by
  let F : ℝ → ℂ := fun x ↦ P (tanh (a * x + b)) / a
  have hF : ∀ x : ℝ, HasDerivAt F (P' (tanh (a * x + b)) * sech (a * x + b) ^ 2) x := by
    intro x
    have hc := (((hP (tanh (a * x + b))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x
      (hasDerivAt_tanh_line b hb x)).div_const (a : ℂ)
    have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
    refine hc.congr_deriv ?_
    simp
    field_simp [haC]
  have hcontP : Continuous P := continuous_iff_continuousAt.mpr fun y ↦ (hP y).continuousAt
  have htop : Tendsto F atTop (𝓝 (P (lineSign a) / a)) :=
    (hcontP.continuousAt.tendsto.comp (tendsto_tanh_line_atTop ha b)).div_const _
  have hbot : Tendsto F atBot (𝓝 (-P (lineSign a) / a)) := by
    have h1 := (hcontP.continuousAt.tendsto.comp (tendsto_tanh_line_atBot ha b)).div_const (a : ℂ)
    rwa [hodd (lineSign a)] at h1
  rw [integral_eq_sub_of_hasDerivAt_of_tendsto hint hF hbot htop]
  ring

/-- Shifted-line integral `∫ x : ℝ, sech (a * x + b) ^ 2 = 2 / |a|`. -/
theorem integral_sech_sq {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0) :
    ∫ x : ℝ, sech (a * x + b) ^ 2 = (2 : ℂ) / |a| := by
  have hint : Integrable (fun x : ℝ ↦ (1 : ℂ) * sech (a * x + b) ^ 2) := by
    simpa using integrable_sech_pow ha b hb (k := 2) (by omega)
  have h := integral_odd_tanh_poly ha b hb (fun y ↦ y) (fun _ ↦ 1)
    hasDerivAt_id (fun y ↦ rfl) hint
  simp only [one_mul] at h
  rw [h, mul_div_assoc, lineSign_div ha]
  ring

/-- Shifted-line integral `∫ x : ℝ, sech (a * x + b) ^ 4 = 4 / (3 * |a|)`. -/
theorem integral_sech_pow_four {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0) :
    ∫ x : ℝ, sech (a * x + b) ^ 4 = (4 : ℂ) / (3 * |a|) := by
  have heq : (fun x : ℝ ↦ sech (a * x + b) ^ 4) =
      fun x : ℝ ↦ (1 - tanh (a * x + b) ^ 2) * sech (a * x + b) ^ 2 := by
    ext x
    have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
    rw [one_sub_tanh_sq_eq_sech_sq hne]
    ring
  rw [heq]
  have hint : Integrable (fun x : ℝ ↦ (1 - tanh (a * x + b) ^ 2) * sech (a * x + b) ^ 2) := by
    rw [← heq]
    exact integrable_sech_pow ha b hb (k := 4) (by omega)
  have hP : ∀ y : ℂ, HasDerivAt (fun t ↦ t - t ^ 3 / 3) (1 - y ^ 2) y := fun y ↦ by
    refine ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hodd : ∀ y : ℂ, (-y) - (-y) ^ 3 / 3 = -(y - y ^ 3 / 3) := fun y ↦ by ring
  have h := integral_odd_tanh_poly ha b hb (fun t ↦ t - t ^ 3 / 3) (fun y ↦ 1 - y ^ 2)
    hP hodd hint
  rw [h]
  have h3 : lineSign a ^ 3 = lineSign a := by
    calc lineSign a ^ 3 = lineSign a ^ 2 * lineSign a := by ring
      _ = 1 * lineSign a := by rw [lineSign_sq]
      _ = lineSign a := one_mul _
  rw [h3]
  have hdiv := lineSign_div ha
  calc 2 * (lineSign a - lineSign a / 3) / a
      = (4 / 3 : ℂ) * (lineSign a / a) := by ring
    _ = (4 / 3 : ℂ) * (1 / |a|) := by rw [hdiv]
    _ = (4 : ℂ) / (3 * |a|) := by ring

/-- Shifted-line integral `∫ x : ℝ, sech (a * x + b) ^ 6 = 16 / (15 * |a|)`. -/
theorem integral_sech_pow_six {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0) :
    ∫ x : ℝ, sech (a * x + b) ^ 6 = (16 : ℂ) / (15 * |a|) := by
  have heq : (fun x : ℝ ↦ sech (a * x + b) ^ 6) =
      fun x : ℝ ↦ (1 - 2 * tanh (a * x + b) ^ 2 + tanh (a * x + b) ^ 4) * sech (a * x + b) ^ 2 := by
    ext x
    have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
    have h1 : 1 - 2 * tanh (a * x + b) ^ 2 + tanh (a * x + b) ^ 4 =
        (1 - tanh (a * x + b) ^ 2) ^ 2 := by ring
    rw [h1, one_sub_tanh_sq_eq_sech_sq hne]
    ring
  rw [heq]
  have hint : Integrable (fun x : ℝ ↦
      (1 - 2 * tanh (a * x + b) ^ 2 + tanh (a * x + b) ^ 4) * sech (a * x + b) ^ 2) := by
    rw [← heq]
    exact integrable_sech_pow ha b hb (k := 6) (by omega)
  have hP : ∀ y : ℂ, HasDerivAt (fun t ↦ t - 2 * t ^ 3 / 3 + t ^ 5 / 5)
      (1 - 2 * y ^ 2 + y ^ 4) y := fun y ↦ by
    refine (((hasDerivAt_id y).sub (((hasDerivAt_pow 3 y).const_mul 2).div_const 3)).add
      ((hasDerivAt_pow 5 y).div_const 5)).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hodd : ∀ y : ℂ, (-y) - 2 * (-y) ^ 3 / 3 + (-y) ^ 5 / 5 =
      -(y - 2 * y ^ 3 / 3 + y ^ 5 / 5) := fun y ↦ by ring
  have h := integral_odd_tanh_poly ha b hb (fun t ↦ t - 2 * t ^ 3 / 3 + t ^ 5 / 5)
    (fun y ↦ 1 - 2 * y ^ 2 + y ^ 4) hP hodd hint
  rw [h]
  have h3 : lineSign a ^ 3 = lineSign a := by
    calc lineSign a ^ 3 = lineSign a ^ 2 * lineSign a := by ring
      _ = 1 * lineSign a := by rw [lineSign_sq]
      _ = lineSign a := one_mul _
  have h5 : lineSign a ^ 5 = lineSign a := by
    calc lineSign a ^ 5 = (lineSign a ^ 2) ^ 2 * lineSign a := by ring
      _ = 1 ^ 2 * lineSign a := by rw [lineSign_sq]
      _ = lineSign a := by ring
  rw [h3, h5]
  have hdiv := lineSign_div ha
  calc 2 * (lineSign a - 2 * lineSign a / 3 + lineSign a / 5) / a
      = (16 / 15 : ℂ) * (lineSign a / a) := by ring
    _ = (16 / 15 : ℂ) * (1 / |a|) := by rw [hdiv]
    _ = (16 : ℂ) / (15 * |a|) := by ring

/-- Shifted-line integral `∫ x : ℝ, sech (a * x + b) ^ 8 = 32 / (35 * |a|)`. -/
theorem integral_sech_pow_eight {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0) :
    ∫ x : ℝ, sech (a * x + b) ^ 8 = (32 : ℂ) / (35 * |a|) := by
  have heq : (fun x : ℝ ↦ sech (a * x + b) ^ 8) =
      fun x : ℝ ↦ (1 - 3 * tanh (a * x + b) ^ 2 + 3 * tanh (a * x + b) ^ 4 -
        tanh (a * x + b) ^ 6) * sech (a * x + b) ^ 2 := by
    ext x
    have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
    have h1 : 1 - 3 * tanh (a * x + b) ^ 2 + 3 * tanh (a * x + b) ^ 4 -
        tanh (a * x + b) ^ 6 = (1 - tanh (a * x + b) ^ 2) ^ 3 := by ring
    rw [h1, one_sub_tanh_sq_eq_sech_sq hne]
    ring
  rw [heq]
  have hint : Integrable (fun x : ℝ ↦
      (1 - 3 * tanh (a * x + b) ^ 2 + 3 * tanh (a * x + b) ^ 4 -
        tanh (a * x + b) ^ 6) * sech (a * x + b) ^ 2) := by
    rw [← heq]
    exact integrable_sech_pow ha b hb (k := 8) (by omega)
  have hP : ∀ y : ℂ, HasDerivAt (fun t ↦ t - t ^ 3 + 3 * t ^ 5 / 5 - t ^ 7 / 7)
      (1 - 3 * y ^ 2 + 3 * y ^ 4 - y ^ 6) y := fun y ↦ by
    refine ((((hasDerivAt_id y).sub (hasDerivAt_pow 3 y)).add
      (((hasDerivAt_pow 5 y).const_mul 3).div_const 5)).sub
      ((hasDerivAt_pow 7 y).div_const 7)).congr_deriv ?_
    simp only [Nat.reduceSub, Nat.cast_ofNat]
    ring
  have hodd : ∀ y : ℂ, (-y) - (-y) ^ 3 + 3 * (-y) ^ 5 / 5 - (-y) ^ 7 / 7 =
      -(y - y ^ 3 + 3 * y ^ 5 / 5 - y ^ 7 / 7) := fun y ↦ by ring
  have h := integral_odd_tanh_poly ha b hb (fun t ↦ t - t ^ 3 + 3 * t ^ 5 / 5 - t ^ 7 / 7)
    (fun y ↦ 1 - 3 * y ^ 2 + 3 * y ^ 4 - y ^ 6) hP hodd hint
  rw [h]
  have h3 : lineSign a ^ 3 = lineSign a := by
    calc lineSign a ^ 3 = lineSign a ^ 2 * lineSign a := by ring
      _ = 1 * lineSign a := by rw [lineSign_sq]
      _ = lineSign a := one_mul _
  have h5 : lineSign a ^ 5 = lineSign a := by
    calc lineSign a ^ 5 = (lineSign a ^ 2) ^ 2 * lineSign a := by ring
      _ = 1 ^ 2 * lineSign a := by rw [lineSign_sq]
      _ = lineSign a := by ring
  have h7 : lineSign a ^ 7 = lineSign a := by
    calc lineSign a ^ 7 = (lineSign a ^ 2) ^ 3 * lineSign a := by ring
      _ = 1 ^ 3 * lineSign a := by rw [lineSign_sq]
      _ = lineSign a := by ring
  rw [h3, h5, h7]
  have hdiv := lineSign_div ha
  calc 2 * (lineSign a - lineSign a + 3 * lineSign a / 5 - lineSign a / 7) / a
      = (32 / 35 : ℂ) * (lineSign a / a) := by ring
    _ = (32 / 35 : ℂ) * (1 / |a|) := by rw [hdiv]
    _ = (32 : ℂ) / (35 * |a|) := by ring

/-- Shifted-line integral `∫ x : ℝ, sech (a * x + b) ^ k * tanh (a * x + b) = 0` for `k ≥ 1`. -/
theorem integral_sech_pow_mul_tanh {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : ℝ, sech (a * x + b) ^ k * tanh (a * x + b) = 0 := by
  have hint : Integrable (fun x : ℝ ↦ sech (a * x + b) ^ k * tanh (a * x + b)) := by
    simpa using integrable_sech_pow_mul_tanh_pow ha b hb hk 1
  let F : ℝ → ℂ := fun x ↦ -sech (a * x + b) ^ k / (k * a)
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
  have hF : ∀ x : ℝ, HasDerivAt F (sech (a * x + b) ^ k * tanh (a * x + b)) x := fun x ↦ by
    have hd := ((hasDerivAt_sech_line (a := a) b hb x).pow k).neg.div_const ((k : ℂ) * a)
    refine hd.congr_deriv ?_
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    calc -((k : ℂ) * sech (a * x + b) ^ (k - 1) * (-a * sech (a * x + b) * tanh (a * x + b))) /
          ((k : ℂ) * a)
        = sech (a * x + b) ^ (k - 1 + 1) * tanh (a * x + b) *
            (((k : ℂ) * a) / ((k : ℂ) * a)) := by
          rw [pow_succ]
          ring
      _ = sech (a * x + b) ^ k * tanh (a * x + b) := by
          rw [hk1, div_self (mul_ne_zero hkC haC), mul_one]
  have hlim0 : Tendsto (fun x : ℝ ↦ sech (a * x + b) ^ k) atTop (𝓝 0) := by
    simpa [zero_pow (by omega : k ≠ 0)] using (tendsto_sech_line_atTop ha b).pow k
  have hlim1 : Tendsto (fun x : ℝ ↦ sech (a * x + b) ^ k) atBot (𝓝 0) := by
    simpa [zero_pow (by omega : k ≠ 0)] using (tendsto_sech_line_atBot ha b).pow k
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa using hlim0.neg.div_const ((k : ℂ) * a)
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa using hlim1.neg.div_const ((k : ℂ) * a)
  simpa using integral_eq_sub_of_hasDerivAt_of_tendsto hint hF hbot htop

/-- Shifted-line integral `∫ x : ℝ, sech (a * x + b) ^ k * tanh (a * x + b) ^ 3 = 0` for `k ≥ 1`. -/
theorem integral_sech_pow_mul_tanh_cube {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ x : ℝ, sech (a * x + b) ^ k * tanh (a * x + b) ^ 3 = 0 := by
  have heq : (fun x : ℝ ↦ sech (a * x + b) ^ k * tanh (a * x + b) ^ 3) =
      fun x : ℝ ↦ sech (a * x + b) ^ k * tanh (a * x + b) -
        sech (a * x + b) ^ (k + 2) * tanh (a * x + b) := by
    ext x
    have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
    have hsq : tanh (a * x + b) ^ 2 = 1 - sech (a * x + b) ^ 2 := by
      linear_combination -one_sub_tanh_sq_eq_sech_sq hne
    calc sech (a * x + b) ^ k * tanh (a * x + b) ^ 3
        = sech (a * x + b) ^ k * tanh (a * x + b) ^ 2 * tanh (a * x + b) := by ring
      _ = sech (a * x + b) ^ k * (1 - sech (a * x + b) ^ 2) * tanh (a * x + b) := by rw [hsq]
      _ = sech (a * x + b) ^ k * tanh (a * x + b) -
            sech (a * x + b) ^ (k + 2) * tanh (a * x + b) := by
          rw [pow_add]
          ring
  rw [heq]
  have h1 : Integrable (fun x : ℝ ↦ sech (a * x + b) ^ k * tanh (a * x + b)) := by
    simpa using integrable_sech_pow_mul_tanh_pow ha b hb hk 1
  have h2 : Integrable (fun x : ℝ ↦ sech (a * x + b) ^ (k + 2) * tanh (a * x + b)) := by
    simpa using integrable_sech_pow_mul_tanh_pow ha b hb (by omega : 1 ≤ k + 2) 1
  rw [integral_sub h1 h2, integral_sech_pow_mul_tanh ha b hb hk,
    integral_sech_pow_mul_tanh ha b hb (by omega : 1 ≤ k + 2), sub_zero]

/-- Shifted-line integral `∫ x : ℝ, sech (a * x + b) ^ 2 * tanh (a * x + b) ^ 2 = 2 / (3 * |a|)`. -/
theorem integral_sech_sq_mul_tanh_sq {a : ℝ} (ha : a ≠ 0) (b : ℂ) (hb : Real.cos b.im ≠ 0) :
    ∫ x : ℝ, sech (a * x + b) ^ 2 * tanh (a * x + b) ^ 2 = (2 : ℂ) / (3 * |a|) := by
  have heq : (fun x : ℝ ↦ sech (a * x + b) ^ 2 * tanh (a * x + b) ^ 2) =
      fun x : ℝ ↦ sech (a * x + b) ^ 2 - sech (a * x + b) ^ 4 := by
    ext x
    have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
    have hsq : tanh (a * x + b) ^ 2 = 1 - sech (a * x + b) ^ 2 := by
      linear_combination -one_sub_tanh_sq_eq_sech_sq hne
    rw [hsq]
    ring
  rw [heq, integral_sub (integrable_sech_pow ha b hb (by omega))
    (integrable_sech_pow ha b hb (by omega)), integral_sech_sq ha b hb,
    integral_sech_pow_four ha b hb]
  ring

/-- Shifted-line integral
`∫ x : ℝ, sech (a * x + b) ^ 4 * tanh (a * x + b) ^ 4 = 4 / (35 * |a|)`. -/
theorem integral_sech_pow_four_mul_tanh_pow_four {a : ℝ} (ha : a ≠ 0) (b : ℂ)
    (hb : Real.cos b.im ≠ 0) :
    ∫ x : ℝ, sech (a * x + b) ^ 4 * tanh (a * x + b) ^ 4 = (4 : ℂ) / (35 * |a|) := by
  have heq : (fun x : ℝ ↦ sech (a * x + b) ^ 4 * tanh (a * x + b) ^ 4) =
      fun x : ℝ ↦ (sech (a * x + b) ^ 4 - 2 * sech (a * x + b) ^ 6) + sech (a * x + b) ^ 8 := by
    ext x
    have hne : cosh (a * x + b) ≠ 0 := cosh_ne_zero_of_cos_im_ne_zero (by simpa using hb)
    have hsq : tanh (a * x + b) ^ 2 = 1 - sech (a * x + b) ^ 2 := by
      linear_combination -one_sub_tanh_sq_eq_sech_sq hne
    calc sech (a * x + b) ^ 4 * tanh (a * x + b) ^ 4
        = sech (a * x + b) ^ 4 * (tanh (a * x + b) ^ 2) ^ 2 := by ring
      _ = sech (a * x + b) ^ 4 * (1 - sech (a * x + b) ^ 2) ^ 2 := by rw [hsq]
      _ = (sech (a * x + b) ^ 4 - 2 * sech (a * x + b) ^ 6) + sech (a * x + b) ^ 8 := by ring
  have h4 : Integrable (fun x : ℝ ↦ sech (a * x + b) ^ 4) :=
    integrable_sech_pow ha b hb (k := 4) (by omega)
  have h6 : Integrable (fun x : ℝ ↦ 2 * sech (a * x + b) ^ 6) :=
    (integrable_sech_pow ha b hb (k := 6) (by omega)).const_mul 2
  have h46 : Integrable (fun x : ℝ ↦ sech (a * x + b) ^ 4 - 2 * sech (a * x + b) ^ 6) :=
    h4.sub h6
  have h8 : Integrable (fun x : ℝ ↦ sech (a * x + b) ^ 8) :=
    integrable_sech_pow ha b hb (k := 8) (by omega)
  rw [heq, integral_add h46 h8, integral_sub h4 h6, integral_const_mul,
    integral_sech_pow_four ha b hb, integral_sech_pow_six ha b hb,
    integral_sech_pow_eight ha b hb]
  ring

end Complex

/-! ### Off-real period integrals over `[-π, π]` -/

namespace Complex

private lemma continuous_csc_line {b : ℂ} (hb : b.im ≠ 0) :
    Continuous (fun x : ℝ ↦ csc (x + b)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hne : sin (x + b) ≠ 0 := sin_ne_zero_of_im_ne_zero (by simpa using hb)
  have haff : ContinuousAt (fun t : ℝ ↦ (t : ℂ) + b) x := by fun_prop
  exact (hasDerivAt_csc hne).continuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) + b) haff

private lemma continuous_cot_line {b : ℂ} (hb : b.im ≠ 0) :
    Continuous (fun x : ℝ ↦ cot (x + b)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hne : sin (x + b) ≠ 0 := sin_ne_zero_of_im_ne_zero (by simpa using hb)
  have haff : ContinuousAt (fun t : ℝ ↦ (t : ℂ) + b) x := by fun_prop
  exact (hasDerivAt_cot hne).continuousAt.comp (f := fun t : ℝ ↦ (t : ℂ) + b) haff

/-- Interval integrability of `x ↦ csc (x + b) ^ k * cot (x + b) ^ m` on `[-π, π]` when
`b.im ≠ 0`. -/
theorem intervalIntegrable_csc_pow_mul_cot_pow {b : ℂ} (hb : b.im ≠ 0) (k m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ csc (x + b) ^ k * cot (x + b) ^ m)
      MeasureTheory.volume (-Real.pi) Real.pi :=
  (((continuous_csc_line hb).pow k).mul ((continuous_cot_line hb).pow m)).intervalIntegrable _ _

private lemma csc_add_pi_eq {b : ℂ} :
    csc ((Real.pi : ℝ) + b) = csc ((-Real.pi : ℝ) + b) := by
  have h : (Real.pi : ℂ) + b = ((-Real.pi : ℝ) + b) + 2 * π := by push_cast; ring
  rw [h, csc_def, csc_def, sin_add_two_pi]

private lemma cot_add_pi_eq {b : ℂ} :
    cot ((Real.pi : ℝ) + b) = cot ((-Real.pi : ℝ) + b) := by
  have h : (Real.pi : ℂ) + b = ((-Real.pi : ℝ) + b) + 2 * π := by push_cast; ring
  rw [h, cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_add_two_pi, cos_add_two_pi]

private lemma hasDerivAt_csc_line {b : ℂ} (hb : b.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ csc (t + b)) (-csc (x + b) * cot (x + b)) x := by
  have hne : sin (x + b) ≠ 0 := sin_ne_zero_of_im_ne_zero (by simpa using hb)
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + b) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const b
  have hd := ((hasDerivAt_csc hne).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
  refine hd.congr_deriv ?_
  simp

private lemma hasDerivAt_cot_line {b : ℂ} (hb : b.im ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cot (t + b)) (-csc (x + b) ^ 2) x := by
  have hne : sin (x + b) ≠ 0 := sin_ne_zero_of_im_ne_zero (by simpa using hb)
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + b) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp.add_const b
  have hd := ((hasDerivAt_cot hne).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin
  refine hd.congr_deriv ?_
  simp [csc_def, inv_pow, neg_div, one_div]

/-- Vanishing of the period integral `∫ x in (-π)..π, csc (x + b) ^ (2 * n) * cot (x + b) = 0`
for `b.im ≠ 0` and `n ≥ 1`. -/
theorem integral_csc_pow_mul_cot {b : ℂ} (hb : b.im ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (-Real.pi)..Real.pi, csc (x + b) ^ (2 * n) * cot (x + b) = 0 := by
  have hnC : ((2 * n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℂ := fun x ↦ -csc (x + b) ^ (2 * n) / (2 * n)
  have hF : ∀ x ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt F (csc (x + b) ^ (2 * n) * cot (x + b)) x := fun x _ ↦ by
    have hd := ((hasDerivAt_csc_line hb x).pow (2 * n)).neg.div_const ((2 * n : ℕ) : ℂ)
    have hpow : 2 * n - 1 + 1 = 2 * n := Nat.sub_add_cancel (by omega)
    have hder : -(((2 * n : ℕ) : ℂ) * csc (x + b) ^ (2 * n - 1) * (-csc (x + b) * cot (x + b))) /
          ((2 * n : ℕ) : ℂ) = csc (x + b) ^ (2 * n) * cot (x + b) := by
      calc -(((2 * n : ℕ) : ℂ) * csc (x + b) ^ (2 * n - 1) * (-csc (x + b) * cot (x + b))) /
            ((2 * n : ℕ) : ℂ)
          = csc (x + b) ^ (2 * n - 1 + 1) * cot (x + b) *
              (((2 * n : ℕ) : ℂ) / ((2 * n : ℕ) : ℂ)) := by rw [pow_succ]; ring
        _ = csc (x + b) ^ (2 * n) * cot (x + b) := by rw [hpow, div_self hnC, mul_one]
    exact (hd.congr_deriv hder).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [F])
  have hint : IntervalIntegrable (fun x : ℝ ↦ csc (x + b) ^ (2 * n) * cot (x + b))
      MeasureTheory.volume (-Real.pi) Real.pi := by
    simpa using intervalIntegrable_csc_pow_mul_cot_pow hb (2 * n) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  dsimp only [F]
  rw [csc_add_pi_eq, sub_self]

/-- Vanishing of the period integral `∫ x in (-π)..π, csc (x + b) ^ (2 * n) = 0`
for `b.im ≠ 0` and `n ≥ 1`. -/
theorem integral_csc_pow_two_mul {b : ℂ} (hb : b.im ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (-Real.pi)..Real.pi, csc (x + b) ^ (2 * n) = 0 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [zero_add, mul_one]
      have hF : ∀ x ∈ uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun t : ℝ ↦ -cot (t + b)) (csc (x + b) ^ 2) x := fun x _ ↦
        (hasDerivAt_cot_line hb x).neg.congr_deriv (by ring)
      have hint : IntervalIntegrable (fun x : ℝ ↦ csc (x + b) ^ 2)
          MeasureTheory.volume (-Real.pi) Real.pi := by
        simpa using intervalIntegrable_csc_pow_mul_cot_pow hb 2 0
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
      simp [cot_add_pi_eq]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have ihk := ih hk1
      let F : ℝ → ℂ := fun x ↦ csc (x + b) ^ (2 * k) * cot (x + b)
      have hF : ∀ x ∈ uIcc (-Real.pi) Real.pi,
          HasDerivAt F (-(2 * k + 1 : ℂ) * csc (x + b) ^ (2 * (k + 1)) +
            (2 * k : ℂ) * csc (x + b) ^ (2 * k)) x := fun x _ ↦ by
        have hne : sin (x + b) ≠ 0 := sin_ne_zero_of_im_ne_zero (by simpa using hb)
        have hd := ((hasDerivAt_csc_line hb x).pow (2 * k)).mul (hasDerivAt_cot_line hb x)
        refine hd.congr_deriv ?_
        have hpow : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
        have hcot : cot (x + b) ^ 2 = csc (x + b) ^ 2 - 1 := by
          linear_combination cot_sq_add_one hne
        calc ((2 * k : ℕ) : ℂ) * csc (x + b) ^ (2 * k - 1) * (-csc (x + b) * cot (x + b)) *
              cot (x + b) + csc (x + b) ^ (2 * k) * (-csc (x + b) ^ 2)
            = -(2 * k : ℂ) * csc (x + b) ^ (2 * k - 1 + 1) * cot (x + b) ^ 2 -
                csc (x + b) ^ (2 * (k + 1)) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_succ]; push_cast; ring
          _ = -(2 * k : ℂ) * csc (x + b) ^ (2 * k) * (csc (x + b) ^ 2 - 1) -
                csc (x + b) ^ (2 * (k + 1)) := by rw [hpow, hcot]
          _ = -(2 * k + 1 : ℂ) * csc (x + b) ^ (2 * (k + 1)) +
                (2 * k : ℂ) * csc (x + b) ^ (2 * k) := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ -(2 * k + 1 : ℂ) * csc (x + b) ^ (2 * (k + 1)))
          MeasureTheory.volume (-Real.pi) Real.pi := by
        simpa using (intervalIntegrable_csc_pow_mul_cot_pow hb (2 * (k + 1)) 0).const_mul
          (-(2 * k + 1 : ℂ))
      have hint2 : IntervalIntegrable (fun x : ℝ ↦ (2 * k : ℂ) * csc (x + b) ^ (2 * k))
          MeasureTheory.volume (-Real.pi) Real.pi := by
        simpa using (intervalIntegrable_csc_pow_mul_cot_pow hb (2 * k) 0).const_mul (2 * k : ℂ)
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint1.add hint2)
      have hzero : F Real.pi - F (-Real.pi) = 0 := by
        dsimp only [F]; rw [csc_add_pi_eq, cot_add_pi_eq, sub_self]
      rw [hzero, intervalIntegral.integral_add hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ihk,
        mul_zero, add_zero] at hsub
      rcases mul_eq_zero.mp hsub with hc | res
      · exfalso
        have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
        exact hpos.ne' (by exact_mod_cast neg_eq_zero.mp hc)
      · exact res

end Complex
