module

public import PaperLib.NumericalAnalysis.RationalStability.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Richardson

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Explicit-Implicit-Null Time Integration and Richardson Extrapolation

Amplification factors, stability thresholds, and asymptotic error-order cancellation for the
explicit-implicit-null (EIN) time-stepping method and its first-order Richardson extrapolation.
Splitting a stiff evolution operator $L = (L - \lambda I) + \lambda I$ treats the stabilizing
shift $\lambda I$ implicitly and the residual $(L - \lambda I)$ explicitly, achieving
unconditional stability for $\lambda \ge e / 2$ in the one-step scheme and for
$\lambda \ge \tfrac{2}{3} e$ in the second-order Richardson-extrapolated scheme
(Douglas & Dupont 1971; Concus & Golub 1973; Duchemin & Eggers 2014).

All proofs rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `NumericalAnalysis.richardsonError`, `NumericalAnalysis.richardsonError_def`,
  `NumericalAnalysis.richardsonError_apply`, `NumericalAnalysis.richardsonError_real`,
  `NumericalAnalysis.richardsonExtrap_one_error_order`: step-halving error estimator and
  simultaneous $O(\Delta t^3)$ extrapolation and $O(\Delta t^3)$ error-indicator bounds.
- `NumericalAnalysis.einAmp1`, `NumericalAnalysis.einAmp1_def`, `NumericalAnalysis.einAmp1_apply`,
  `NumericalAnalysis.einAmp1_eq`, `NumericalAnalysis.einAmp1_zero`,
  `NumericalAnalysis.einAmpHalf`, `NumericalAnalysis.einAmpHalf_def`,
  `NumericalAnalysis.einAmpHalf_apply`, `NumericalAnalysis.einAmpHalf_eq`,
  `NumericalAnalysis.einAmpRichardson`, `NumericalAnalysis.einAmpRichardson_def`,
  `NumericalAnalysis.einAmpRichardson_apply`, `NumericalAnalysis.einAmpRichardson_eq`,
  `NumericalAnalysis.einAmpRichardson_zero`: scalar EIN amplification factors for full step,
  two half steps, and first-order Richardson extrapolation.
- `NumericalAnalysis.abs_einAmp1_lt_one_iff_fixed_dt`,
  `NumericalAnalysis.abs_einAmp1_lt_one_of_ge`,
  `NumericalAnalysis.unconditional_abs_einAmp1_lt_one_iff`,
  `NumericalAnalysis.abs_einAmpRichardson_lt_one_of_ge`,
  `NumericalAnalysis.einAmpRichardson_large_dt_limit`,
  `NumericalAnalysis.unconditional_abs_einAmpRichardson_lt_one_iff`,
  `NumericalAnalysis.abs_einAmp1_zero_lt_one_iff`,
  `NumericalAnalysis.abs_einAmpRichardson_zero_lt_one_iff`: fixed-step and unconditional
  stability classifications and explicit limit ($\lambda = 0$) CFL thresholds.
- `NumericalAnalysis.einStabilityAmp1`, `NumericalAnalysis.einStabilityAmp1_def`,
  `NumericalAnalysis.einStabilityAmp1_apply`, `NumericalAnalysis.einStabilityAmpRichardson`,
  `NumericalAnalysis.einStabilityAmpRichardson_def`,
  `NumericalAnalysis.einStabilityAmpRichardson_apply`,
  `NumericalAnalysis.einStabilityAmp1_eq_einAmp1`,
  `NumericalAnalysis.einStabilityAmpRichardson_eq_einAmpRichardson`,
  `NumericalAnalysis.isA0Stable_einStabilityAmp1`,
  `NumericalAnalysis.isA0Stable_einStabilityAmpRichardson`,
  `NumericalAnalysis.hasExpOrder_einStabilityAmp1`,
  `NumericalAnalysis.hasExpOrder_einStabilityAmpRichardson`,
  `NumericalAnalysis.einAmpRichardson_truncation_identity`,
  `NumericalAnalysis.abs_einAmpRichardson_sub_taylor2_le`: rational stability functions in
  $(r, z)$ coordinates, $A_0$-stability, exponential approximation orders $1$ and $2$, and
  uniform cubic truncation bounds.

## References

* Laurent Duchemin, Jens Eggers, *MARS : a Method for the Adaptive Removal of Stiffness in
  PDEs*, arXiv:2207.10646 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology
open Filter Asymptotics

namespace NumericalAnalysis

/-! ## 1. Step-Halving Error Indicator and First-Order Richardson Extrapolation -/

section ErrorIndicator

/-- Step-halving error indicator `u1 - u2` comparing a coarse-step approximation `u1` with a
two-half-step approximation `u2`. -/
@[expose] def richardsonError {α : Type*} [AddCommGroup α] (u1 u2 : α) : α :=
  u1 - u2

/-- Definitional unfolding of `richardsonError`. -/
theorem richardsonError_def {α : Type*} [AddCommGroup α] :
    (richardsonError : α → α → α) = fun u1 u2 ↦ u1 - u2 := rfl

/-- Pointwise evaluation of `richardsonError`. -/
@[simp, grind =] theorem richardsonError_apply {α : Type*} [AddCommGroup α] (u1 u2 : α) :
    richardsonError u1 u2 = u1 - u2 := rfl

/-- Scalar specialization of `richardsonError` on `ℝ`. -/
theorem richardsonError_real (u1 u2 : ℝ) :
    richardsonError u1 u2 = u1 - u2 := rfl

/-- Simultaneous $O(\Delta t^3)$ accuracy of first-order Richardson extrapolation
`richardsonExtrap 1 u2 u1` and $O(\Delta t^3)$ asymptotic accuracy of the step-halving error
indicator `richardsonError u1 u2` for a first-order scheme with leading error coefficient `c2`. -/
theorem richardsonExtrap_one_error_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u1 u2 uExact c2 : E} {dt C1 C2 : ℝ} (hdt : 0 ≤ dt)
    (hu1 : ‖u1 - (uExact + dt ^ 2 • c2)‖ ≤ C1 * dt ^ 3)
    (hu2 : ‖u2 - (uExact + (dt ^ 2 / 2) • c2)‖ ≤ C2 * dt ^ 3) :
    ‖richardsonExtrap 1 u2 u1 - uExact‖ ≤ (2 * C2 + C1) * dt ^ 3 ∧
      ‖richardsonError u1 u2 - ((1 / 2 : ℝ) * dt ^ 2) • c2‖ ≤ (C1 + C2) * dt ^ 3 := by
  let r1 : E := u1 - (uExact + dt ^ 2 • c2)
  let r2 : E := u2 - (uExact + (dt ^ 2 / 2) • c2)
  have hu1_eq : u1 = uExact + dt ^ 2 • c2 + r1 := by dsimp only [r1]; abel
  have hu2_eq : u2 = uExact + (dt ^ 2 / 2) • c2 + r2 := by dsimp only [r2]; abel
  constructor
  · have hextrap : richardsonExtrap 1 u2 u1 - uExact = (2 : ℝ) • r2 - r1 := by
      rw [richardsonExtrap_def, hu1_eq, hu2_eq]
      norm_num
      module
    rw [hextrap]
    have hdt3 : 0 ≤ dt ^ 3 := pow_nonneg hdt 3
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [mul_le_mul_of_nonneg_left hu2 zero_le_two, hdt3]
  · have herr : richardsonError u1 u2 - ((1 / 2 : ℝ) * dt ^ 2) • c2 = r1 - r2 := by
      rw [richardsonError_apply, hu1_eq, hu2_eq]
      module
    rw [herr]
    refine (norm_sub_le _ _).trans ?_
    linarith

end ErrorIndicator

/-! ## 2. Explicit-Implicit-Null Scalar Amplification Factors -/

section AmplificationDefs

/-- Single-step amplification factor `1 - e / (dt⁻¹ + lam)` of the explicit-implicit-null (EIN)
scheme for step size `dt`, explicit damping rate `e`, and stabilizing null parameter `lam`. -/
@[expose] noncomputable def einAmp1 (dt e lam : ℝ) : ℝ :=
  1 - e / (dt⁻¹ + lam)

/-- Definitional unfolding of `einAmp1`. -/
theorem einAmp1_def : einAmp1 = fun dt e lam ↦ 1 - e / (dt⁻¹ + lam) := rfl

/-- Pointwise evaluation of `einAmp1`. -/
@[simp, grind =] theorem einAmp1_apply (dt e lam : ℝ) :
    einAmp1 dt e lam = 1 - e / (dt⁻¹ + lam) := rfl

/-- Rational form `(1 + dt * (lam - e)) / (1 + dt * lam)` of `einAmp1 dt e lam`. -/
theorem einAmp1_eq {dt e lam : ℝ} (hdt : dt ≠ 0) (hden : 1 + dt * lam ≠ 0) :
    einAmp1 dt e lam = (1 + dt * (lam - e)) / (1 + dt * lam) := by
  rw [einAmp1_apply]
  have hinv : dt⁻¹ + lam ≠ 0 := by
    intro h0
    apply hden
    calc 1 + dt * lam = dt * (dt⁻¹ + lam) := by field_simp [hdt]
      _ = 0 := by rw [h0, mul_zero]
  field_simp [hdt, hden, hinv]
  ring

/-- At `lam = 0`, `einAmp1 dt e 0` reduces to the forward Euler factor `1 - e * dt`. -/
@[grind =] theorem einAmp1_zero (dt e : ℝ) :
    einAmp1 dt e 0 = 1 - e * dt := by
  rw [einAmp1_apply, add_zero, div_inv_eq_mul]

/-- Two-half-step amplification factor `(einAmp1 (dt / 2) e lam) ^ 2` of the EIN scheme. -/
@[expose] noncomputable def einAmpHalf (dt e lam : ℝ) : ℝ :=
  (einAmp1 (dt / 2) e lam) ^ 2

/-- Definitional unfolding of `einAmpHalf`. -/
theorem einAmpHalf_def : einAmpHalf = fun dt e lam ↦ (einAmp1 (dt / 2) e lam) ^ 2 := rfl

/-- Pointwise evaluation of `einAmpHalf`. -/
@[simp, grind =] theorem einAmpHalf_apply (dt e lam : ℝ) :
    einAmpHalf dt e lam = (einAmp1 (dt / 2) e lam) ^ 2 := rfl

/-- Rational form `((1 + (dt / 2) * (lam - e)) / (1 + (dt / 2) * lam)) ^ 2` of
`einAmpHalf dt e lam`. -/
theorem einAmpHalf_eq {dt e lam : ℝ} (hdt : dt ≠ 0) (hden : 1 + (dt / 2) * lam ≠ 0) :
    einAmpHalf dt e lam = ((1 + (dt / 2) * (lam - e)) / (1 + (dt / 2) * lam)) ^ 2 := by
  rw [einAmpHalf_apply, einAmp1_eq (div_ne_zero hdt two_ne_zero) hden]

/-- First-order Richardson-extrapolated EIN amplification factor
`richardsonExtrap 1 (einAmpHalf dt e lam) (einAmp1 dt e lam)`. -/
@[expose] noncomputable def einAmpRichardson (dt e lam : ℝ) : ℝ :=
  richardsonExtrap 1 (einAmpHalf dt e lam) (einAmp1 dt e lam)

/-- Definitional unfolding of `einAmpRichardson`. -/
theorem einAmpRichardson_def :
    einAmpRichardson = fun dt e lam ↦ richardsonExtrap 1 (einAmpHalf dt e lam) (einAmp1 dt e lam) :=
  rfl

/-- Pointwise evaluation of `einAmpRichardson`. -/
@[simp, grind =] theorem einAmpRichardson_apply (dt e lam : ℝ) :
    einAmpRichardson dt e lam = richardsonExtrap 1 (einAmpHalf dt e lam) (einAmp1 dt e lam) := rfl

/-- Expanded combination `2 * einAmpHalf dt e lam - einAmp1 dt e lam` for `einAmpRichardson`. -/
theorem einAmpRichardson_eq (dt e lam : ℝ) :
    einAmpRichardson dt e lam = 2 * einAmpHalf dt e lam - einAmp1 dt e lam := by
  rw [einAmpRichardson_apply, richardsonExtrap_def]
  norm_num

/-- At `lam = 0`, `einAmpRichardson dt e 0` reduces to the second-order Taylor polynomial
`1 - e * dt + (e * dt) ^ 2 / 2`. -/
@[grind =] theorem einAmpRichardson_zero (dt e : ℝ) :
    einAmpRichardson dt e 0 = 1 - e * dt + (e * dt) ^ 2 / 2 := by
  rw [einAmpRichardson_eq, einAmpHalf_apply, einAmp1_zero, einAmp1_zero]
  ring

end AmplificationDefs

/-! ## 3. Fixed-Step and Unconditional Stability Analysis -/

section StabilityAnalysis

/-- Fixed-step strict contractivity criterion for `einAmp1`: for `0 < dt`, `0 < e`, and `0 ≤ lam`,
`|einAmp1 dt e lam| < 1` if and only if `e / 2 - dt⁻¹ < lam`. -/
theorem abs_einAmp1_lt_one_iff_fixed_dt {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e)
    (hlam : 0 ≤ lam) :
    |einAmp1 dt e lam| < 1 ↔ e / 2 - dt⁻¹ < lam := by
  have hden : 0 < dt⁻¹ + lam := add_pos_of_pos_of_nonneg (inv_pos.mpr hdt) hlam
  rw [einAmp1_apply, abs_lt]
  constructor
  · intro h
    have hlt : e / (dt⁻¹ + lam) < 2 := by linarith [h.1]
    have hmul : e < 2 * (dt⁻¹ + lam) := (div_lt_iff₀ hden).mp hlt
    linarith
  · intro h
    have hmul : e < 2 * (dt⁻¹ + lam) := by linarith
    have hlt : e / (dt⁻¹ + lam) < 2 := (div_lt_iff₀ hden).mpr hmul
    have hpos : 0 < e / (dt⁻¹ + lam) := div_pos he hden
    exact ⟨by linarith, by linarith⟩

/-- Sufficient stability condition `e / 2 ≤ lam` for strict contractivity of `einAmp1` at every
positive time step `dt > 0`. -/
theorem abs_einAmp1_lt_one_of_ge {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e) (hlam : e / 2 ≤ lam) :
    |einAmp1 dt e lam| < 1 := by
  have hinv : 0 < dt⁻¹ := inv_pos.mpr hdt
  exact (abs_einAmp1_lt_one_iff_fixed_dt hdt he (by linarith)).mpr (by linarith)

/-- Unconditional strict contractivity characterization for `einAmp1`: for `0 < e` and `0 ≤ lam`,
`|einAmp1 dt e lam| < 1` holds for all `dt > 0` if and only if `e / 2 ≤ lam`. -/
theorem unconditional_abs_einAmp1_lt_one_iff {e lam : ℝ} (he : 0 < e) (hlam : 0 ≤ lam) :
    (∀ dt : ℝ, 0 < dt → |einAmp1 dt e lam| < 1) ↔ e / 2 ≤ lam := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    let δ : ℝ := e / 2 - lam
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hstep := (abs_einAmp1_lt_one_iff_fixed_dt (inv_pos.mpr hδ) he hlam).mp
      (h δ⁻¹ (inv_pos.mpr hδ))
    rw [inv_inv] at hstep
    dsimp only [δ] at hstep
    linarith
  · intro h dt hdt
    exact abs_einAmp1_lt_one_of_ge hdt he h

/-- Sufficient unconditional stability threshold `(2 / 3) * e ≤ lam` for strict contractivity of
the Richardson-extrapolated EIN amplification factor `einAmpRichardson dt e lam`. -/
theorem abs_einAmpRichardson_lt_one_of_ge {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 < e)
    (hlam : (2 / 3 : ℝ) * e ≤ lam) :
    |einAmpRichardson dt e lam| < 1 := by
  let u : ℝ := dt⁻¹
  have hu : 0 < u := inv_pos.mpr hdt
  have hlam0 : 0 < lam := by linarith
  have hD1 : 0 < u + lam := by linarith
  have hD2 : 0 < 2 * u + lam := by linarith
  have hhalf_inv : (dt / 2)⁻¹ = 2 * u := by
    dsimp only [u]
    field_simp [hdt.ne']
  have hR : einAmpRichardson dt e lam =
      (2 * (u + lam) * (2 * u + lam - e) ^ 2 - (2 * u + lam) ^ 2 * (u + lam - e)) /
        ((u + lam) * (2 * u + lam) ^ 2) := by
    rw [einAmpRichardson_eq, einAmpHalf_apply, einAmp1_apply, einAmp1_apply, hhalf_inv]
    change 2 * (1 - e / (2 * u + lam)) ^ 2 - (1 - e / (u + lam)) = _
    field_simp [hD1.ne', hD2.ne']
  rw [hR, abs_lt]
  have hden : 0 < (u + lam) * (2 * u + lam) ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have hid : (2 * (u + lam) * (2 * u + lam - e) ^ 2 - (2 * u + lam) ^ 2 * (u + lam - e)) -
        (-1 * ((u + lam) * (2 * u + lam) ^ 2)) =
        2 * (u + lam) * (2 * u + lam - e) ^ 2 + e * (2 * u + lam) ^ 2 := by ring
    have hpos : 0 < 2 * (u + lam) * (2 * u + lam - e) ^ 2 + e * (2 * u + lam) ^ 2 := by
      positivity
    linarith
  · rw [div_lt_iff₀ hden]
    have hid : 1 * ((u + lam) * (2 * u + lam) ^ 2) -
        (2 * (u + lam) * (2 * u + lam - e) ^ 2 - (2 * u + lam) ^ 2 * (u + lam - e)) =
        e * (4 * u ^ 2 + (8 * lam - 2 * e) * u + lam * (3 * lam - 2 * e)) := by ring
    have hpoly : 0 < 4 * u ^ 2 + (8 * lam - 2 * e) * u + lam * (3 * lam - 2 * e) := by
      have h1 : 0 < 4 * u ^ 2 := by positivity
      have h2 : 0 < (8 * lam - 2 * e) * u := mul_pos (by linarith) hu
      have h3 : 0 ≤ lam * (3 * lam - 2 * e) := mul_nonneg hlam0.le (by linarith)
      linarith
    have hpos : 0 < e * (4 * u ^ 2 + (8 * lam - 2 * e) * u + lam * (3 * lam - 2 * e)) :=
      mul_pos he hpoly
    linarith

/-- Large-time-step asymptotic limit of `einAmpRichardson dt e lam` as `dt → +∞`. -/
theorem einAmpRichardson_large_dt_limit {e lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun dt ↦ einAmpRichardson dt e lam) atTop
      (nhds ((1 - e / lam) * (1 - 2 * e / lam))) := by
  have hinv1 : Tendsto (fun dt : ℝ ↦ dt⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  have hinv2 : Tendsto (fun dt : ℝ ↦ (dt / 2)⁻¹) atTop (nhds 0) := by
    have h2 : Tendsto (fun dt : ℝ ↦ 2 * dt⁻¹) atTop (nhds (2 * 0)) :=
      tendsto_const_nhds.mul hinv1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with dt hdt
    field_simp [hdt]
  have hamp1 : Tendsto (fun dt : ℝ ↦ einAmp1 dt e lam) atTop (nhds (1 - e / lam)) := by
    have hden : Tendsto (fun dt : ℝ ↦ dt⁻¹ + lam) atTop (nhds (0 + lam)) :=
      hinv1.add tendsto_const_nhds
    have hdiv : Tendsto (fun dt : ℝ ↦ e / (dt⁻¹ + lam)) atTop (nhds (e / (0 + lam))) :=
      tendsto_const_nhds.div hden (by linarith)
    simpa [einAmp1_apply] using tendsto_const_nhds.sub hdiv
  have hamph : Tendsto (fun dt : ℝ ↦ einAmpHalf dt e lam) atTop (nhds ((1 - e / lam) ^ 2)) := by
    have hden : Tendsto (fun dt : ℝ ↦ (dt / 2)⁻¹ + lam) atTop (nhds (0 + lam)) :=
      hinv2.add tendsto_const_nhds
    have hdiv : Tendsto (fun dt : ℝ ↦ e / ((dt / 2)⁻¹ + lam)) atTop (nhds (e / (0 + lam))) :=
      tendsto_const_nhds.div hden (by linarith)
    have hbase : Tendsto (fun dt : ℝ ↦ einAmp1 (dt / 2) e lam) atTop (nhds (1 - e / lam)) := by
      simpa [einAmp1_apply] using tendsto_const_nhds.sub hdiv
    simpa [einAmpHalf_apply] using hbase.pow 2
  have hcomb : Tendsto (fun dt : ℝ ↦ 2 * einAmpHalf dt e lam - einAmp1 dt e lam) atTop
      (nhds (2 * (1 - e / lam) ^ 2 - (1 - e / lam))) :=
    (tendsto_const_nhds.mul hamph).sub hamp1
  have hlim : 2 * (1 - e / lam) ^ 2 - (1 - e / lam) = (1 - e / lam) * (1 - 2 * e / lam) := by
    ring
  rw [hlim] at hcomb
  refine hcomb.congr fun dt ↦ ?_
  rw [einAmpRichardson_eq]

/-- Unconditional strict contractivity characterization for `einAmpRichardson`: for `0 < e` and
`0 < lam`, `|einAmpRichardson dt e lam| < 1` holds for all `dt > 0` if and only if
`(2 / 3) * e ≤ lam`. -/
theorem unconditional_abs_einAmpRichardson_lt_one_iff {e lam : ℝ} (he : 0 < e) (hlam : 0 < lam) :
    (∀ dt : ℝ, 0 < dt → |einAmpRichardson dt e lam| < 1) ↔ (2 / 3 : ℝ) * e ≤ lam := by
  constructor
  · intro h
    have hlim := einAmpRichardson_large_dt_limit (e := e) hlam
    have hev : ∀ᶠ dt in atTop, einAmpRichardson dt e lam ≤ 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with dt hdt
      exact (abs_lt.mp (h dt hdt)).2.le
    have hle : (1 - e / lam) * (1 - 2 * e / lam) ≤ 1 := le_of_tendsto hlim hev
    have hnum : (1 - e / lam) * (1 - 2 * e / lam) - 1 =
        (e * (2 * e - 3 * lam)) / lam ^ 2 := by
      field_simp [hlam.ne']
      ring
    have hdiv_nonpos : (e * (2 * e - 3 * lam)) / lam ^ 2 ≤ 0 := by linarith
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hprod_nonpos : e * (2 * e - 3 * lam) ≤ 0 := by
      have hmul := div_mul_cancel₀ (e * (2 * e - 3 * lam)) hlam2.ne'
      nlinarith
    have hlin : 2 * e - 3 * lam ≤ 0 := by nlinarith
    linarith
  · intro h dt hdt
    exact abs_einAmpRichardson_lt_one_of_ge hdt he h

/-- Explicit-limit (`lam = 0`) CFL stability threshold `e < 2 / dt` for `einAmp1`. -/
theorem abs_einAmp1_zero_lt_one_iff {dt e : ℝ} (hdt : 0 < dt) (he : 0 < e) :
    |einAmp1 dt e 0| < 1 ↔ e < 2 / dt := by
  rw [einAmp1_zero, abs_lt]
  constructor
  · intro h
    have hmul : e * dt < 2 := by linarith [h.1]
    exact (lt_div_iff₀ hdt).mpr hmul
  · intro h
    have hmul : e * dt < 2 := (lt_div_iff₀ hdt).mp h
    have hpos : 0 < e * dt := mul_pos he hdt
    exact ⟨by linarith, by linarith⟩

/-- Explicit-limit (`lam = 0`) CFL stability threshold `e < 2 / dt` for `einAmpRichardson`. -/
theorem abs_einAmpRichardson_zero_lt_one_iff {dt e : ℝ} (hdt : 0 < dt) (he : 0 < e) :
    |einAmpRichardson dt e 0| < 1 ↔ e < 2 / dt := by
  rw [einAmpRichardson_zero, abs_lt]
  have hx : 0 < e * dt := mul_pos he hdt
  constructor
  · intro h
    have hquad : (e * dt) * (e * dt - 2) < 0 := by linarith [h.2]
    have hsub : e * dt - 2 < 0 := by
      by_contra hge
      push Not at hge
      linarith [mul_nonneg hx.le hge]
    exact (lt_div_iff₀ hdt).mpr (by linarith)
  · intro h
    have hlt2 : e * dt < 2 := (lt_div_iff₀ hdt).mp h
    have hlow : -1 < 1 - e * dt + (e * dt) ^ 2 / 2 := by
      nlinarith [sq_nonneg (e * dt - 1)]
    have hhigh : 1 - e * dt + (e * dt) ^ 2 / 2 < 1 := by
      nlinarith
    exact ⟨hlow, hhigh⟩

end StabilityAnalysis

/-! ## 4. Rational Stability Functions, $A_0$-Stability, and Truncation Order -/

section RationalStabilityConnection

/-- One-step EIN rational stability function `R₁(r, z) = (1 + (1 - r) * z) / (1 - r * z)` in
dimensionless coordinates `z = -e * dt` and `r = lam / e`. -/
@[expose] noncomputable def einStabilityAmp1 (r z : ℝ) : ℝ :=
  (1 + (1 - r) * z) / (1 - r * z)

/-- Definitional unfolding of `einStabilityAmp1`. -/
theorem einStabilityAmp1_def :
    einStabilityAmp1 = fun r z ↦ (1 + (1 - r) * z) / (1 - r * z) := rfl

/-- Pointwise evaluation of `einStabilityAmp1`. -/
@[simp, grind =] theorem einStabilityAmp1_apply (r z : ℝ) :
    einStabilityAmp1 r z = (1 + (1 - r) * z) / (1 - r * z) := rfl

/-- First-order Richardson-extrapolated EIN rational stability function in `(r, z)` coordinates. -/
@[expose] noncomputable def einStabilityAmpRichardson (r z : ℝ) : ℝ :=
  richardsonExtrap 1 (((1 + (1 - r) * (z / 2)) / (1 - r * (z / 2))) ^ 2)
    (einStabilityAmp1 r z)

/-- Definitional unfolding of `einStabilityAmpRichardson`. -/
theorem einStabilityAmpRichardson_def :
    einStabilityAmpRichardson = fun r z ↦
      richardsonExtrap 1 (((1 + (1 - r) * (z / 2)) / (1 - r * (z / 2))) ^ 2)
        (einStabilityAmp1 r z) := rfl

/-- Pointwise evaluation of `einStabilityAmpRichardson`. -/
@[simp, grind =] theorem einStabilityAmpRichardson_apply (r z : ℝ) :
    einStabilityAmpRichardson r z =
      richardsonExtrap 1 (((1 + (1 - r) * (z / 2)) / (1 - r * (z / 2))) ^ 2)
        (einStabilityAmp1 r z) := rfl

/-- Change-of-variables bridge `einStabilityAmp1 r (-e * dt) = einAmp1 dt e (r * e)`. -/
theorem einStabilityAmp1_eq_einAmp1 {dt e r : ℝ} (hdt : 0 < dt) (he : 0 ≤ e) (hr : 0 ≤ r) :
    einStabilityAmp1 r (-e * dt) = einAmp1 dt e (r * e) := by
  have hden : 1 + dt * (r * e) ≠ 0 := by positivity
  rw [einStabilityAmp1_apply, einAmp1_eq hdt.ne' hden]
  congr 1 <;> ring

/-- Change-of-variables bridge
`einStabilityAmpRichardson r (-e * dt) = einAmpRichardson dt e (r * e)`. -/
theorem einStabilityAmpRichardson_eq_einAmpRichardson {dt e r : ℝ} (hdt : 0 < dt) (he : 0 ≤ e)
    (hr : 0 ≤ r) :
    einStabilityAmpRichardson r (-e * dt) = einAmpRichardson dt e (r * e) := by
  rw [einStabilityAmpRichardson_apply, einAmpRichardson_apply, einAmpHalf_apply]
  have h1 : einStabilityAmp1 r (-e * dt) = einAmp1 dt e (r * e) :=
    einStabilityAmp1_eq_einAmp1 hdt he hr
  have h2 : (1 + (1 - r) * (-e * dt / 2)) / (1 - r * (-e * dt / 2)) =
      einAmp1 (dt / 2) e (r * e) := by
    have hstep := einStabilityAmp1_eq_einAmp1 (half_pos hdt) he hr
    rw [einStabilityAmp1_apply] at hstep
    convert hstep using 2 <;> ring
  rw [h1, h2]

/-- Real-axis $A_0$-stability of `einStabilityAmp1 r` for `1 / 2 ≤ r`. -/
theorem isA0Stable_einStabilityAmp1 {r : ℝ} (hr : 1 / 2 ≤ r) :
    IsA0Stable (einStabilityAmp1 r) := by
  exact isA0Stable_thetaAmplification_iff.mpr hr

/-- Real-axis $A_0$-stability of `einStabilityAmpRichardson r` for `2 / 3 ≤ r`. -/
theorem isA0Stable_einStabilityAmpRichardson {r : ℝ} (hr : 2 / 3 ≤ r) :
    IsA0Stable (einStabilityAmpRichardson r) := by
  intro z hz
  rcases eq_or_lt_of_le hz with rfl | hneg
  · rw [einStabilityAmpRichardson_apply, einStabilityAmp1_apply]
    simp
  · have he : 0 < -z := neg_pos.mpr hneg
    have hr0 : 0 ≤ r := by linarith
    have heq : einStabilityAmpRichardson r z = einAmpRichardson 1 (-z) (r * (-z)) := by
      have h := einStabilityAmpRichardson_eq_einAmpRichardson zero_lt_one he.le hr0
      simpa using h
    rw [heq]
    exact (abs_einAmpRichardson_lt_one_of_ge zero_lt_one he (by nlinarith)).le

private lemma isBigO_poly_mul_pow_div {p : ℕ} {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hg0 : g 0 ≠ 0) :
    (fun z : ℝ ↦ f z * z ^ p / g z) =O[𝓝 0] (fun z : ℝ ↦ z ^ p) := by
  have hquot : ContinuousAt (fun z ↦ f z / g z) 0 := hf.div hg hg0
  have hbd : (fun z : ℝ ↦ f z / g z) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    hquot.norm.isBoundedUnder_le.isBigO_one ℝ
  have hmul := hbd.mul (isBigO_refl (fun z : ℝ ↦ z ^ p) (𝓝 0))
  refine hmul.congr' (Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ by ring)
  ring

/-- `einStabilityAmp1 r` approximates `Real.exp` to order `1` at `0` for every `r : ℝ`. -/
theorem hasExpOrder_einStabilityAmp1 (r : ℝ) :
    HasExpOrder (einStabilityAmp1 r) 1 := by
  rw [hasExpOrder_one_iff]
  let g : ℝ → ℝ := fun z ↦ 1 - r * z
  have hg : ContinuousAt g 0 := by fun_prop
  have hg0 : g 0 ≠ 0 := by simp [g]
  have hO := isBigO_poly_mul_pow_div (p := 2) (f := fun _ ↦ r) continuousAt_const hg hg0
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg.eventually_ne hg0] with z hz
  dsimp [g] at hz ⊢
  rw [div_sub' hz]
  exact (div_eq_div_iff hz hz).mpr (by ring)

/-- `einStabilityAmpRichardson r` approximates `Real.exp` to order `2` at `0` for every `r : ℝ`. -/
theorem hasExpOrder_einStabilityAmpRichardson (r : ℝ) :
    HasExpOrder (einStabilityAmpRichardson r) 2 := by
  rw [hasExpOrder_two_iff]
  let g1 : ℝ → ℝ := fun z ↦ 1 - r * z
  let g2 : ℝ → ℝ := fun z ↦ 1 - r * (z / 2)
  let g : ℝ → ℝ := fun z ↦ 2 * g1 z * g2 z ^ 2
  let f : ℝ → ℝ := fun z ↦
    r * (1 - r) - (1 / 4 : ℝ) * r ^ 2 * (5 - 2 * r) * z + (1 / 4 : ℝ) * r ^ 3 * z ^ 2
  have hf : ContinuousAt f 0 := by fun_prop
  have hg1 : ContinuousAt g1 0 := by fun_prop
  have hg2 : ContinuousAt g2 0 := by fun_prop
  have hg : ContinuousAt g 0 := by fun_prop
  have hg1_0 : g1 0 ≠ 0 := by simp [g1]
  have hg2_0 : g2 0 ≠ 0 := by simp [g2]
  have hg0 : g 0 ≠ 0 := by simp [g, g1, g2]
  have hO := isBigO_poly_mul_pow_div (p := 3) hf hg hg0
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [hg1.eventually_ne hg1_0, hg2.eventually_ne hg2_0, hg.eventually_ne hg0] with
    z hz1 hz2 hz
  dsimp [f, g, g1, g2] at hz1 hz2 hz ⊢
  have hz2' : 2 - r * z ≠ 0 := by
    intro h0
    apply hz2
    linarith
  rw [richardsonExtrap_def]
  simp only [smul_eq_mul]
  norm_num
  field_simp [hz1, hz2', hz]
  ring

/-- Exact algebraic truncation identity for `einAmpRichardson dt e lam` around the second-order
exponential Taylor polynomial `1 - e * dt + (e * dt) ^ 2 / 2`. -/
theorem einAmpRichardson_truncation_identity {dt e lam : ℝ} (hdt : dt ≠ 0)
    (hden1 : 1 + lam * dt ≠ 0) (hden2 : 1 + (lam / 2) * dt ≠ 0) :
    einAmpRichardson dt e lam - (1 - e * dt + (e * dt) ^ 2 / 2) =
      -(e * dt ^ 3 * (4 * lam * (e - lam) + lam ^ 2 * (5 * e - 2 * lam) * dt +
        e * lam ^ 3 * dt ^ 2)) / (8 * (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) := by
  have hden1' : 1 + dt * lam ≠ 0 := by rwa [mul_comm]
  have hden2' : 1 + (dt / 2) * lam ≠ 0 := by
    convert hden2 using 2; ring
  have hden2'' : 2 + dt * lam ≠ 0 := by
    intro h0
    apply hden2
    linarith
  have h1 : ((1 + (dt / 2) * (lam - e)) / (1 + (dt / 2) * lam)) ^ 2 =
      (2 + dt * (lam - e)) ^ 2 / (2 + dt * lam) ^ 2 := by
    rw [div_pow]
    have hnum : (1 + (dt / 2) * (lam - e)) ^ 2 = ((2 + dt * (lam - e)) / 2) ^ 2 := by ring
    have hd : (1 + (dt / 2) * lam) ^ 2 = ((2 + dt * lam) / 2) ^ 2 := by ring
    rw [hnum, hd, div_pow, div_pow, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ^ 2 ≠ 0)]
  have h2 : 8 * (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2 =
      2 * (1 + dt * lam) * (2 + dt * lam) ^ 2 := by ring
  rw [einAmpRichardson_eq, einAmpHalf_eq hdt hden2', einAmp1_eq hdt hden1', h1, h2]
  have hden : 2 * (1 + dt * lam) * (2 + dt * lam) ^ 2 ≠ 0 := by positivity
  field_simp [hden1', hden2'', hden]
  ring

/-- Uniform cubic truncation bound `‖einAmpRichardson dt e lam - (1 - e * dt + (e * dt) ^ 2 / 2)‖
≤ 2 * e * lam * (e + lam) * dt ^ 3` valid for all `0 < dt`, `0 ≤ e`, and `0 ≤ lam`. -/
theorem abs_einAmpRichardson_sub_taylor2_le {dt e lam : ℝ} (hdt : 0 < dt) (he : 0 ≤ e)
    (hlam : 0 ≤ lam) :
    |einAmpRichardson dt e lam - (1 - e * dt + (e * dt) ^ 2 / 2)| ≤
      2 * e * lam * (e + lam) * dt ^ 3 := by
  have hden1 : 1 + lam * dt ≠ 0 := by positivity
  have hden2 : 1 + (lam / 2) * dt ≠ 0 := by positivity
  rw [einAmpRichardson_truncation_identity hdt.ne' hden1 hden2, abs_div, abs_neg]
  have hden_pos : 0 < 8 * (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2 := by positivity
  rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  have hnum_abs :
      |e * dt ^ 3 * (4 * lam * (e - lam) + lam ^ 2 * (5 * e - 2 * lam) * dt +
        e * lam ^ 3 * dt ^ 2)| ≤
      e * dt ^ 3 * (4 * lam * (e + lam) + lam * (5 * e + 2 * lam) * (lam * dt) +
        4 * e * lam * ((lam / 2) * dt) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ e * dt ^ 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht1 : |4 * lam * (e - lam)| ≤ 4 * lam * (e + lam) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * lam)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg he, abs_of_nonneg hlam])
    have ht2 : |lam ^ 2 * (5 * e - 2 * lam) * dt| ≤ lam * (5 * e + 2 * lam) * (lam * dt) := by
      have hid : lam ^ 2 * (5 * e - 2 * lam) * dt = lam * (lam * dt) * (5 * e - 2 * lam) := by ring
      rw [hid, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam * (lam * dt))]
      have habs : |5 * e - 2 * lam| ≤ 5 * e + 2 * lam :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (by positivity : 0 ≤ 5 * e), abs_of_nonneg (by positivity : 0 ≤
            2 * lam)])
      calc lam * (lam * dt) * |5 * e - 2 * lam|
          ≤ lam * (lam * dt) * (5 * e + 2 * lam) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = lam * (5 * e + 2 * lam) * (lam * dt) := by ring
    have ht3 : e * lam ^ 3 * dt ^ 2 = 4 * e * lam * ((lam / 2) * dt) ^ 2 := by ring
    calc |4 * lam * (e - lam) + lam ^ 2 * (5 * e - 2 * lam) * dt + e * lam ^ 3 * dt ^ 2|
        ≤ |4 * lam * (e - lam) + lam ^ 2 * (5 * e - 2 * lam) * dt| + |e * lam ^ 3 * dt ^ 2| :=
          abs_add_le _ _
      _ ≤ |4 * lam * (e - lam)| + |lam ^ 2 * (5 * e - 2 * lam) * dt| +
            |4 * e * lam * ((lam / 2) * dt) ^ 2| := by
          rw [ht3]; linarith [abs_add_le (4 * lam * (e - lam)) (lam ^ 2 * (5 * e - 2 * lam) * dt)]
      _ ≤ 4 * lam * (e + lam) + lam * (5 * e + 2 * lam) * (lam * dt) +
            4 * e * lam * ((lam / 2) * dt) ^ 2 := by
          rw [abs_of_nonneg (by positivity : 0 ≤ 4 * e * lam * ((lam / 2) * dt) ^ 2)]
          linarith
  have h1 : 1 ≤ 1 + lam * dt := by linarith [mul_nonneg hlam hdt.le]
  have h2 : 1 ≤ (1 + (lam / 2) * dt) ^ 2 := by
    have h2' : 1 ≤ 1 + (lam / 2) * dt := by
      linarith [mul_nonneg (by positivity : 0 ≤ lam / 2) hdt.le]
    nlinarith
  have hb1 : 4 * lam * (e + lam) ≤
      4 * lam * (e + lam) * ((1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) := by
    have hprod : 1 ≤ (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * lam) (add_nonneg he hlam)]
  have hb2 : lam * (5 * e + 2 * lam) * (lam * dt) ≤
      lam * (5 * e + 2 * lam) * ((1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) := by
    have hprod : lam * dt ≤ (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2 := by
      have hld : 0 ≤ lam * dt := mul_nonneg hlam hdt.le
      nlinarith
    have hc : 0 ≤ lam * (5 * e + 2 * lam) := by positivity
    exact mul_le_mul_of_nonneg_left hprod hc
  have hb3 : 4 * e * lam * ((lam / 2) * dt) ^ 2 ≤
      4 * e * lam * ((1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) := by
    have hsq : ((lam / 2) * dt) ^ 2 ≤ (1 + (lam / 2) * dt) ^ 2 := by
      have ha : 0 ≤ (lam / 2) * dt := by positivity
      nlinarith
    have hprod : ((lam / 2) * dt) ^ 2 ≤ (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2 := by
      have hsq0 : 0 ≤ ((lam / 2) * dt) ^ 2 := sq_nonneg _
      nlinarith
    have hc : 0 ≤ 4 * e * lam := by positivity
    exact mul_le_mul_of_nonneg_left hprod hc
  have hpoly_le :
      4 * lam * (e + lam) + lam * (5 * e + 2 * lam) * (lam * dt) +
        4 * e * lam * ((lam / 2) * dt) ^ 2 ≤
      16 * lam * (e + lam) * ((1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) := by
    have hcoeff : 4 * lam * (e + lam) + lam * (5 * e + 2 * lam) + 4 * e * lam ≤
        16 * lam * (e + lam) := by nlinarith
    have hpos_prod : 0 ≤ (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2 := by positivity
    calc 4 * lam * (e + lam) + lam * (5 * e + 2 * lam) * (lam * dt) +
          4 * e * lam * ((lam / 2) * dt) ^ 2
        ≤ (4 * lam * (e + lam) + lam * (5 * e + 2 * lam) + 4 * e * lam) *
            ((1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) := by linarith
      _ ≤ 16 * lam * (e + lam) * ((1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hpos_prod
  calc |e * dt ^ 3 * (4 * lam * (e - lam) + lam ^ 2 * (5 * e - 2 * lam) * dt +
          e * lam ^ 3 * dt ^ 2)|
      ≤ e * dt ^ 3 * (4 * lam * (e + lam) + lam * (5 * e + 2 * lam) * (lam * dt) +
          4 * e * lam * ((lam / 2) * dt) ^ 2) := hnum_abs
    _ ≤ e * dt ^ 3 * (16 * lam * (e + lam) * ((1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoly_le (by positivity)
    _ = 2 * e * lam * (e + lam) * dt ^ 3 * (8 * (1 + lam * dt) * (1 + (lam / 2) * dt) ^ 2) := by
        ring

end RationalStabilityConnection

end NumericalAnalysis
