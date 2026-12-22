module

public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Mehler

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus

/-!
# The Scaled Complementary Error Function

Defines `Real.erfcx x := Real.exp (x ^ 2) * TauCeti.Real.erfc x` (matching the notation
$\mathrm{erfcx}$), and develops its defining API, integral representations, differential equation
$\mathrm{erfcx}'(x) = 2x\,\mathrm{erfcx}(x) - 2/\sqrt{\pi}$, strict antitonicity, Komatsu
two-sided algebraic bounds, and asymptotic limits at $+\infty$ and $-\infty$.

## Main declarations

- `Real.erfcx`, `Real.erfcx_def`: definition and unfolding identity.
- `Real.erfcx_zero`, `Real.erfcx_pos`, `Real.erfcx_neg`: normalization
  at `0`, global strict positivity, and reflection identity.
- `Real.erfcx_eq_two_div_sqrt_pi_mul_integral`,
  `Real.erfcx_eq_two_div_sqrt_pi_mul_integral_Ioi`,
  `Real.integral_Ioi_exp_neg_half_sq_sub`,
  `Real.integral_Ioi_mul_exp_neg_half_sq_sub`: improper Gaussian tail and first-moment
  integrals expressed via `erfcx`.
- `Real.hasStrictDerivAt_erfcx`, `Real.hasDerivAt_erfcx`,
  `Real.deriv_erfcx`, `Real.contDiff_erfcx`, `Real.strictAnti_erfcx`,
  `Real.deriv_erfcx_neg`, `Real.deriv2_erfcx_pos`,
  `Real.strictConvexOn_erfcx`: $C^\infty$ smoothness, ODE, strict negativity of the first
  derivative, positivity of the second derivative, global strict decrease, and strict convexity.
- `Real.lt_erfcx_komatsu`, `Real.erfcx_le_komatsu`, `Real.erfcx_lt_inv`,
  `Real.two_mul_sq_add_one_mul_erfcx_gt`: Komatsu bounds and rational lower/upper bounds.
- `Real.tendsto_erfcx_atTop`, `Real.tendsto_mul_erfcx_atTop`,
  `Real.tendsto_erfcx_atBot`, `Real.tendsto_erfcx_sub_atTop`,
  `Real.isBigO_erfcx_sub_inv`: asymptotic limits and remainder bound at $\pm\infty$.

## References

* Tsukasa Yoshida, Kazuho Watanabe, *Empirical Bayes Estimation for Lasso-Type Regularizers:
  Analysis of Automatic Relevance Determination*, arXiv:2501.11280 (2025) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set TauCeti.Real
open scoped ContDiff Topology

namespace Real

/-! ### Definition and elementary algebraic properties -/

/-- The scaled complementary error function `erfcx x = exp (x ^ 2) * erfc x`. -/
def erfcx (x : ℝ) : ℝ := Real.exp (x ^ 2) * erfc x

/-- Defining formula for `erfcx`. -/
theorem erfcx_def (x : ℝ) : erfcx x = Real.exp (x ^ 2) * erfc x := by rw [erfcx]

/-- Normalization at zero: `erfcx 0 = 1`. -/
@[simp, grind =]
theorem erfcx_zero : erfcx 0 = 1 := by
  simp [erfcx_def]

/-- Strict global positivity of `erfcx`. -/
theorem erfcx_pos (x : ℝ) : 0 < erfcx x :=
  mul_pos (Real.exp_pos _) (erfc_pos x)

/-- Reflection identity `erfcx (-x) = 2 * exp (x ^ 2) - erfcx x`. -/
@[simp, grind =]
theorem erfcx_neg (x : ℝ) : erfcx (-x) = 2 * Real.exp (x ^ 2) - erfcx x := by
  rw [erfcx_def, erfcx_def, neg_sq, erfc_neg]
  ring

/-! ### Integral representations -/

/-- Tail integral representation `erfcx x = (2 / √π) * exp (x ^ 2) * ∫ t in Ioi x, exp (-t ^ 2)`. -/
theorem erfcx_eq_two_div_sqrt_pi_mul_integral (x : ℝ) :
    erfcx x = 2 / Real.sqrt Real.pi * Real.exp (x ^ 2) * ∫ t in Ioi x, Real.exp (-t ^ 2) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [integral_Ioi_exp_neg_sq, erfcx_def]
  field_simp [hpi]

/-- Shifted Gaussian Laplace integral representation
`erfcx x = (2 / √π) * ∫ s in Ioi 0, exp (-s ^ 2 - 2 * x * s)`. -/
theorem erfcx_eq_two_div_sqrt_pi_mul_integral_Ioi (x : ℝ) :
    erfcx x = 2 / Real.sqrt Real.pi * ∫ s in Ioi (0 : ℝ), Real.exp (-s ^ 2 - 2 * x * s) := by
  have h_trans :
      ∫ s in Ioi (0 : ℝ), Real.exp (-(s + x) ^ 2) = ∫ t in Ioi x, Real.exp (-t ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp := MeasureTheory.integral_add_right_eq_self
      (fun t : ℝ ↦ (Ioi x).indicator (fun u ↦ Real.exp (-u ^ 2)) t) x (μ := volume)
    rw [← hcomp]
    congr 1
    ext s
    simp [Set.indicator_apply]
  rw [erfcx_eq_two_div_sqrt_pi_mul_integral, ← h_trans, mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [show -s ^ 2 - 2 * x * s = x ^ 2 + -(s + x) ^ 2 by ring, Real.exp_add]

private lemma integrableOn_exp_neg_half_sq_sub (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * a * t)) (Ioi 0) := by
  have heq : (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * a * t)) =
      fun t : ℝ ↦ Real.exp (a ^ 2) * Real.exp (-(1 / 2 : ℝ) * (t + Real.sqrt 2 * a) ^ 2) := by
    ext t
    rw [← Real.exp_add]
    congr 1
    rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [heq]
  exact ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).comp_add_right
    (Real.sqrt 2 * a)).const_mul _ |>.integrableOn

/-- Improper half-line variance-scaled Gaussian integral:
`∫ t in Ioi 0, exp (-t ^ 2 / 2 - √2 * a * t) = √(π / 2) * erfcx a`. -/
theorem integral_Ioi_exp_neg_half_sq_sub (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * a * t) =
      Real.sqrt (Real.pi / 2) * erfcx a := by
  have hsub :
      ∫ s in Ioi (0 : ℝ),
          Real.exp (-(Real.sqrt 2 * s) ^ 2 / 2 - Real.sqrt 2 * a * (Real.sqrt 2 * s))
        = (Real.sqrt 2)⁻¹ * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * a * t) := by
    simpa [mul_zero] using MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * a * t)) 0 (Real.sqrt_pos.mpr two_pos)
  have heq : (fun s : ℝ ↦ Real.exp (-s ^ 2 - 2 * a * s)) =
      fun s : ℝ ↦ Real.exp (-(Real.sqrt 2 * s) ^ 2 / 2 - Real.sqrt 2 * a * (Real.sqrt 2 * s)) := by
    ext s
    congr 1
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc
      -s ^ 2 - 2 * a * s = -(2 * s ^ 2) / 2 - (Real.sqrt 2 * Real.sqrt 2) * a * s := by
        rw [h2]; ring
      _ = -(2 * s ^ 2) / 2 - Real.sqrt 2 * a * (Real.sqrt 2 * s) := by ring
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [erfcx_eq_two_div_sqrt_pi_mul_integral_Ioi, heq, hsub, Real.sqrt_div Real.pi_pos.le]
  field_simp [hpi, hsq2]
  rw [Real.sq_sqrt zero_le_two]

/-- Improper half-line first-moment Gaussian integral:
`∫ t in Ioi 0, t * exp (-t ^ 2 / 2 - √2 * a * t) = 1 - √π * a * erfcx a`. -/
theorem integral_Ioi_mul_exp_neg_half_sq_sub (a : ℝ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * a * t) =
      1 - Real.sqrt Real.pi * a * erfcx a := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2 - Real.sqrt 2 * a * t)
  let F : ℝ → ℝ := fun t ↦ -f t
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F ((t + Real.sqrt 2 * a) * f t) t := fun t _ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2 - Real.sqrt 2 * a * u)
        (-(t + Real.sqrt 2 * a)) t := by
      have h1 := ((hasDerivAt_pow 2 t).neg.div_const 2).sub
        ((hasDerivAt_id t).const_mul (Real.sqrt 2 * a))
      exact h1.congr_deriv (by ring)
    exact (hd.exp.neg).congr_deriv (by dsimp [f]; ring)
  have hint_prod : IntegrableOn (fun t : ℝ ↦ (t + Real.sqrt 2 * a) * f t) (Ioi 0) := by
    have hmul : Integrable (fun u : ℝ ↦ u * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
      simpa using integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)
    have hmul_shift : Integrable (fun t : ℝ ↦ Real.exp (a ^ 2) *
        ((t + Real.sqrt 2 * a) * Real.exp (-(1 / 2 : ℝ) * (t + Real.sqrt 2 * a) ^ 2))) volume :=
      (hmul.comp_add_right (Real.sqrt 2 * a)).const_mul _
    refine (hmul_shift.congr (Eventually.of_forall fun t ↦ ?_)).integrableOn
    dsimp [f]
    rw [show -t ^ 2 / 2 - Real.sqrt 2 * a * t = a ^ 2 + -(1 / 2 : ℝ) * (t + Real.sqrt 2 * a) ^ 2 by
      rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two]; ring, Real.exp_add]
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hexp_top : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2 - Real.sqrt 2 * a * t) atTop atBot := by
      have hquad : (fun t : ℝ ↦ -t ^ 2 / 2 - Real.sqrt 2 * a * t) =
          fun t : ℝ ↦ -((1 / 2 : ℝ) * (t + Real.sqrt 2 * a) ^ 2 - a ^ 2) := by
        ext t
        rw [add_sq, mul_pow, Real.sq_sqrt zero_le_two]
        ring
      rw [hquad]
      refine tendsto_neg_atTop_atBot.comp ?_
      refine tendsto_atTop_add_const_right _ (-a ^ 2) ?_
      exact (tendsto_pow_atTop two_ne_zero |>.comp
        (tendsto_id.atTop_add tendsto_const_nhds)).const_mul_atTop (by norm_num)
    simpa [F, f] using (Real.tendsto_exp_atBot.comp hexp_top).neg
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_prod htop
  have hf_int : IntegrableOn f (Ioi 0) := integrableOn_exp_neg_half_sq_sub a
  have htf_int : IntegrableOn (fun t : ℝ ↦ t * f t) (Ioi 0) := by
    refine (hint_prod.sub (hf_int.const_mul (Real.sqrt 2 * a))).congr_fun (fun t _ ↦ ?_)
      measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hsplit : ∫ t in Ioi (0 : ℝ), (t + Real.sqrt 2 * a) * f t =
      (∫ t in Ioi (0 : ℝ), t * f t) + (Real.sqrt 2 * a) * ∫ t in Ioi (0 : ℝ), f t := by
    rw [← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_add htf_int (hf_int.const_mul _)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  have hF0 : 0 - F 0 = 1 := by simp [F, f]
  rw [hftc, hF0] at hsplit
  have hint_f : ∫ t in Ioi (0 : ℝ), f t = Real.sqrt (Real.pi / 2) * erfcx a :=
    integral_Ioi_exp_neg_half_sq_sub a
  rw [hint_f] at hsplit
  have hsqrt_prod : Real.sqrt 2 * Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
  have hprod : Real.sqrt 2 * a * (Real.sqrt (Real.pi / 2) * erfcx a) =
      Real.sqrt Real.pi * a * erfcx a := by
    calc
      Real.sqrt 2 * a * (Real.sqrt (Real.pi / 2) * erfcx a)
          = (Real.sqrt 2 * Real.sqrt (Real.pi / 2)) * a * erfcx a := by ring
      _ = Real.sqrt Real.pi * a * erfcx a := by rw [hsqrt_prod]
  linarith [hsplit, hprod]

/-! ### Calculus, smoothness, and monotonicity -/

/-- Strict differentiability and ODE `erfcx' x = 2 * x * erfcx x - 2 / √π`. -/
theorem hasStrictDerivAt_erfcx (x : ℝ) :
    HasStrictDerivAt erfcx (2 * x * erfcx x - 2 / Real.sqrt Real.pi) x := by
  have h1 : HasStrictDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (2 * x * Real.exp (x ^ 2)) x := by
    simpa [mul_comm] using (hasStrictDerivAt_pow 2 x).exp
  have h2 := hasStrictDerivAt_erfc x
  have hmul := h1.mul h2
  have hfun : (fun t : ℝ ↦ Real.exp (t ^ 2)) * erfc = erfcx := funext erfcx_def
  rw [hfun] at hmul
  refine hmul.congr_deriv ?_
  rw [erfcx_def]
  calc
    2 * x * Real.exp (x ^ 2) * erfc x +
        Real.exp (x ^ 2) * -(2 / Real.sqrt Real.pi * Real.exp (-x ^ 2))
        = 2 * x * (Real.exp (x ^ 2) * erfc x) -
            (2 / Real.sqrt Real.pi) * (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by ring
    _ = 2 * x * (Real.exp (x ^ 2) * erfc x) - 2 / Real.sqrt Real.pi := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Derivative of `erfcx` at `x`: `2 * x * erfcx x - 2 / √π`. -/
theorem hasDerivAt_erfcx (x : ℝ) :
    HasDerivAt erfcx (2 * x * erfcx x - 2 / Real.sqrt Real.pi) x :=
  (hasStrictDerivAt_erfcx x).hasDerivAt

/-- Pointwise derivative identity for `erfcx`. -/
@[simp, grind =]
theorem deriv_erfcx : deriv erfcx = fun x ↦ 2 * x * erfcx x - 2 / Real.sqrt Real.pi :=
  funext fun x ↦ (hasDerivAt_erfcx x).deriv

/-- Global differentiability of `erfcx`. -/
theorem differentiable_erfcx : Differentiable ℝ erfcx := fun x ↦
  (hasDerivAt_erfcx x).differentiableAt

/-- Global continuity of `erfcx`. -/
@[fun_prop]
theorem continuous_erfcx : Continuous erfcx := differentiable_erfcx.continuous

/-- `C^n` smoothness of `erfcx` for every `n : ℕ∞`. -/
@[fun_prop]
theorem contDiff_erfcx {n : ℕ∞} : ContDiff ℝ n erfcx := by
  have heq : erfcx = fun x : ℝ ↦
      Real.exp (x ^ 2) * (2 * ProbabilityTheory.gaussianQ (Real.sqrt 2 * x)) := by
    ext x
    rw [erfcx_def, erfc_eq_two_mul_gaussianQ]
  rw [heq]
  exact ((contDiff_id.pow 2).exp).mul
    (contDiff_const.mul ((ProbabilityTheory.contDiff_gaussianQ (n := n)).comp
      (contDiff_const.mul contDiff_id)))

/-! ### Komatsu bounds, negativity of the derivative, and asymptotics -/

/-- **Komatsu's strict lower bound for `erfcx`**: for all `x ≥ 0`,
`2 / (√π * (x + √(x ^ 2 + 2))) < erfcx x`. -/
theorem lt_erfcx_komatsu {x : ℝ} (hx : 0 ≤ x) :
    2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) < erfcx x := by
  have hexp : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have h := mul_lt_mul_of_pos_left (lt_erfc_komatsu hx) hexp
  have hlhs : Real.exp (x ^ 2) *
      (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) * Real.exp (-x ^ 2)) =
      2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) := by
    calc
      Real.exp (x ^ 2) * (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) * Real.exp (-x ^ 2))
          = 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) *
              (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by ring
      _ = 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [hlhs, ← erfcx_def] at h

/-- **Komatsu's non-strict lower bound for `erfcx`**: for all `x ≥ 0`,
`2 / (√π * (x + √(x ^ 2 + 2))) ≤ erfcx x`. -/
theorem le_erfcx_komatsu {x : ℝ} (hx : 0 ≤ x) :
    2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) ≤ erfcx x :=
  (lt_erfcx_komatsu hx).le

/-- **Komatsu's sharp upper bound for `erfcx`**: for all `x ≥ 0`,
`erfcx x ≤ 2 / (√π * (x + √(x ^ 2 + 4 / π)))`. -/
theorem erfcx_le_komatsu {x : ℝ} (hx : 0 ≤ x) :
    erfcx x ≤ 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) := by
  have hexp : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have h := mul_le_mul_of_nonneg_left (erfc_le_komatsu hx) hexp.le
  have hrhs : Real.exp (x ^ 2) *
      (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) * Real.exp (-x ^ 2)) =
      2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) := by
    calc
      Real.exp (x ^ 2) *
          (2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) * Real.exp (-x ^ 2))
          = 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) *
              (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) := by ring
      _ = 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rwa [hrhs, ← erfcx_def] at h

/-- Sharp rational upper bound `erfcx x < 1 / (√π * x)` for every `x > 0`. -/
theorem erfcx_lt_inv {x : ℝ} (hx : 0 < x) :
    erfcx x < 1 / (Real.sqrt Real.pi * x) := by
  have hkom := erfcx_le_komatsu hx.le
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h4pi : 0 < 4 / Real.pi := div_pos four_pos Real.pi_pos
  have hsq : x < Real.sqrt (x ^ 2 + 4 / Real.pi) :=
    (Real.sqrt_sq hx.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith))
  have hden :
      Real.sqrt Real.pi * (x + x) < Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi)) :=
    mul_lt_mul_of_pos_left (by linarith) hpi
  have hlt : 2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 4 / Real.pi))) <
      2 / (Real.sqrt Real.pi * (x + x)) :=
    div_lt_div_of_pos_left two_pos (by positivity) hden
  exact hkom.trans_lt (hlt.trans_eq (by ring))

/-- Global strict negativity of the first derivative: `deriv erfcx x < 0` for every `x : ℝ`. -/
theorem deriv_erfcx_neg (x : ℝ) : deriv erfcx x < 0 := by
  rw [deriv_erfcx]
  rcases le_or_gt x 0 with hx | hx
  · have hpos : 0 < erfcx x := erfcx_pos x
    have hnonpos : 2 * x * erfcx x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
    have hpi : 0 < 2 / Real.sqrt Real.pi := by positivity
    linarith
  · have hlt := mul_lt_mul_of_pos_left (erfcx_lt_inv hx) (by positivity : 0 < 2 * x)
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have heq : 2 * x * (1 / (Real.sqrt Real.pi * x)) = 2 / Real.sqrt Real.pi := by
      field_simp [hpi, hx.ne']
    linarith [hlt.trans_eq heq]

/-- Global strict antitonicity of `erfcx` on `ℝ`. -/
theorem strictAnti_erfcx : StrictAnti erfcx :=
  strictAnti_of_deriv_neg deriv_erfcx_neg

/-- Rational lower bound `(2 / √π) * x / (2 * x ^ 2 + 1) < erfcx x` for every `x > 0`. -/
theorem two_mul_div_two_mul_sq_add_one_lt_erfcx {x : ℝ} (hx : 0 < x) :
    (2 / Real.sqrt Real.pi) * (x / (2 * x ^ 2 + 1)) < erfcx x := by
  have hkom := lt_erfcx_komatsu hx.le
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hrad : x * Real.sqrt (x ^ 2 + 2) < x ^ 2 + 1 := by
    have hsq : (x * Real.sqrt (x ^ 2 + 2)) ^ 2 < (x ^ 2 + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring_nf
      linarith
    nlinarith [mul_nonneg hx.le (Real.sqrt_nonneg (x ^ 2 + 2)), sq_nonneg x]
  have hden : x * (x + Real.sqrt (x ^ 2 + 2)) < 2 * x ^ 2 + 1 := by
    calc
      x * (x + Real.sqrt (x ^ 2 + 2)) = x ^ 2 + x * Real.sqrt (x ^ 2 + 2) := by ring
      _ < x ^ 2 + (x ^ 2 + 1) := by linarith
      _ = 2 * x ^ 2 + 1 := by ring
  have hden_pos : 0 < Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2)) := by positivity
  have hlt : (2 / Real.sqrt Real.pi) * (x / (2 * x ^ 2 + 1)) <
      2 / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) := by
    rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) hden_pos]
    calc
      2 * x * (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2)))
          = 2 * Real.sqrt Real.pi * (x * (x + Real.sqrt (x ^ 2 + 2))) := by ring
      _ < 2 * Real.sqrt Real.pi * (2 * x ^ 2 + 1) := by gcongr
      _ = 2 * (Real.sqrt Real.pi * (2 * x ^ 2 + 1)) := by ring
  exact hlt.trans hkom

/-- Positivity of `(2 * x ^ 2 + 1) * erfcx x - (2 / √π) * x` for all `x ≥ 0`. -/
theorem two_mul_sq_add_one_mul_erfcx_gt {x : ℝ} (hx : 0 ≤ x) :
    (2 / Real.sqrt Real.pi) * x < (2 * x ^ 2 + 1) * erfcx x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [erfcx_zero]
  · have hlt := mul_lt_mul_of_pos_left (two_mul_div_two_mul_sq_add_one_lt_erfcx hx_pos)
      (by positivity : 0 < 2 * x ^ 2 + 1)
    have hne : 2 * x ^ 2 + 1 ≠ 0 := by positivity
    calc
      (2 / Real.sqrt Real.pi) * x
          = (2 * x ^ 2 + 1) * ((2 / Real.sqrt Real.pi) * (x / (2 * x ^ 2 + 1))) := by
        field_simp [hne]
      _ < (2 * x ^ 2 + 1) * erfcx x := hlt

/-- Second derivative of `erfcx` at `x`:
`(deriv erfcx)' x = 2 * ((2 * x ^ 2 + 1) * erfcx x - (2 / √π) * x)`. -/
theorem hasDerivAt_deriv_erfcx (x : ℝ) :
    HasDerivAt (deriv erfcx) (2 * ((2 * x ^ 2 + 1) * erfcx x - (2 / Real.sqrt Real.pi) * x)) x := by
  rw [deriv_erfcx]
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * t * erfcx t - 2 / Real.sqrt Real.pi)
      ((2 * 1 * erfcx x + 2 * x * (2 * x * erfcx x - 2 / Real.sqrt Real.pi)) - 0) x := by
    have hmul : HasDerivAt (fun t : ℝ ↦ (2 * t) * erfcx t)
        (2 * 1 * erfcx x + (2 * x) * (2 * x * erfcx x - 2 / Real.sqrt Real.pi)) x :=
      ((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_erfcx x)
    exact hmul.sub (hasDerivAt_const x _)
  exact hd.congr_deriv (by ring)

/-- Pointwise second derivative formula for `erfcx`. -/
theorem deriv2_erfcx (x : ℝ) :
    deriv^[2] erfcx x = 2 * ((2 * x ^ 2 + 1) * erfcx x - (2 / Real.sqrt Real.pi) * x) := by
  simpa [Function.iterate_succ, Function.iterate_zero] using (hasDerivAt_deriv_erfcx x).deriv

/-- Global strict positivity of `deriv^[2] erfcx x` for every `x : ℝ`. -/
theorem deriv2_erfcx_pos (x : ℝ) : 0 < deriv^[2] erfcx x := by
  rw [deriv2_erfcx]
  rcases le_or_gt 0 x with hx | hx
  · linarith [two_mul_sq_add_one_mul_erfcx_gt hx]
  · have hpos1 : 0 < (2 * x ^ 2 + 1) * erfcx x := mul_pos (by positivity) (erfcx_pos x)
    have hneg2 : (2 / Real.sqrt Real.pi) * x < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hx
    linarith

/-- Global strict convexity of `erfcx` on `univ : Set ℝ`. -/
theorem strictConvexOn_erfcx : StrictConvexOn ℝ univ erfcx :=
  strictConvexOn_of_deriv2_pos convex_univ continuous_erfcx.continuousOn fun x _ ↦
    deriv2_erfcx_pos x

/-- Asymptotic big-`O` expansion `erfcx x - 1 / (√π * x) = O(x ^ (-3))` at `+∞`. -/
theorem isBigO_erfcx_sub_inv :
    (fun x : ℝ ↦ erfcx x - 1 / (Real.sqrt Real.pi * x)) =O[atTop] (fun x : ℝ ↦ x ^ (-3 : ℤ)) := by
  refine Asymptotics.isBigO_iff.2 ⟨1 / (2 * Real.sqrt Real.pi), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have h2 := abs_erfc_sub_erfcAsympSum_lt 1 hx
  simp only [erfcAsympSum_def, Finset.sum_range_one, pow_zero, erfcAsympCoeff_zero, div_one,
    mul_one, mul_zero] at h2
  have hc1 : erfcAsympCoeff 1 = 1 / 2 := by
    rw [erfcAsympCoeff_succ 0, erfcAsympCoeff_zero]
    norm_num
  rw [hc1] at h2
  have hexp : 0 < Real.exp (x ^ 2) := Real.exp_pos _
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hmul := mul_lt_mul_of_pos_left h2 hexp
  have hlhs : Real.exp (x ^ 2) * |erfc x - Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x)| =
      |erfcx x - 1 / (Real.sqrt Real.pi * x)| := by
    rw [← abs_of_pos hexp, ← abs_mul, mul_sub, erfcx_def]
    congr 2
    rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrhs : Real.exp (x ^ 2) * (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * (1 / 2 / x ^ 2)) =
      1 / (2 * Real.sqrt Real.pi) * (x ^ (-3 : ℤ)) := by
    have hzpow : x ^ (-3 : ℤ) = (x * x ^ 2)⁻¹ := by
      rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      ring_nf
    rw [hzpow]
    calc
      Real.exp (x ^ 2) * (Real.exp (-x ^ 2) / (Real.sqrt Real.pi * x) * (1 / 2 / x ^ 2))
          = (Real.exp (x ^ 2) * Real.exp (-x ^ 2)) / (2 * Real.sqrt Real.pi * (x * x ^ 2)) := by
        ring
      _ = 1 / (2 * Real.sqrt Real.pi) * (x * x ^ 2)⁻¹ := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
  rw [hlhs] at hmul
  rw [hrhs] at hmul
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zpow_nonneg hx.le _)]
  exact hmul.le

/-- Asymptotic limit `x * erfcx x → 1 / √π` as `x → +∞`. -/
theorem tendsto_mul_erfcx_atTop :
    Tendsto (fun x : ℝ ↦ x * erfcx x) atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlo :
      ∀ᶠ x in atTop, 2 * x / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) ≤ x * erfcx x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (mul_le_mul_of_nonneg_left (le_erfcx_komatsu hx) hx).trans' (le_of_eq (by ring))
  have hhi : ∀ᶠ x in atTop, x * erfcx x ≤ 1 / Real.sqrt Real.pi := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h := (mul_lt_mul_of_pos_left (erfcx_lt_inv hx) hx).le
    refine h.trans_eq ?_
    field_simp [hpi.ne', hx.ne']
  have hlim_lo : Tendsto (fun x : ℝ ↦ 2 * x / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))))
      atTop (𝓝 (1 / Real.sqrt Real.pi)) := by
    have hsqrt_div : Tendsto (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 2) / x) atTop (𝓝 1) := by
      have heq : ∀ᶠ x in atTop, Real.sqrt (x ^ 2 + 2) / x = Real.sqrt (1 + 2 / x ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hsq : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx.le
        calc
          Real.sqrt (x ^ 2 + 2) / x = Real.sqrt (x ^ 2 + 2) / Real.sqrt (x ^ 2) := by rw [hsq]
          _ = Real.sqrt ((x ^ 2 + 2) / x ^ 2) := (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (1 + 2 / x ^ 2) := by congr 1; field_simp [hx.ne']
      have htend : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + 2 / x ^ 2)) atTop (𝓝 (Real.sqrt (1 + 0))) :=
        (Continuous.continuousAt (by fun_prop)).tendsto.comp
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)))
      rw [add_zero, Real.sqrt_one] at htend
      exact htend.congr' (EventuallyEq.symm heq)
    have hquot : ∀ᶠ x in atTop,
        2 * x / (Real.sqrt Real.pi * (x + Real.sqrt (x ^ 2 + 2))) =
          2 / (Real.sqrt Real.pi * (1 + Real.sqrt (x ^ 2 + 2) / x)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hpi.ne', hx.ne']
    have htend : Tendsto (fun x : ℝ ↦ 2 / (Real.sqrt Real.pi * (1 + Real.sqrt (x ^ 2 + 2) / x)))
        atTop (𝓝 (2 / (Real.sqrt Real.pi * (1 + 1)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hsqrt_div))
        (by positivity)
    rw [show 2 / (Real.sqrt Real.pi * (1 + 1)) = 1 / Real.sqrt Real.pi by ring] at htend
    exact htend.congr' (EventuallyEq.symm hquot)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi

/-- Asymptotic limit `erfcx x → 0` as `x → +∞`. -/
theorem tendsto_erfcx_atTop : Tendsto erfcx atTop (𝓝 0) := by
  have heq : ∀ᶠ x in atTop, erfcx x = (x * erfcx x) / x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne']
  exact (tendsto_mul_erfcx_atTop.div_atTop tendsto_id).congr' (EventuallyEq.symm heq)

/-- Shifted asymptotic limit `erfcx (x - a) → 0` as `x → +∞` for every `a : ℝ`. -/
theorem tendsto_erfcx_sub_atTop (a : ℝ) :
    Tendsto (fun x : ℝ ↦ erfcx (x - a)) atTop (𝓝 0) :=
  tendsto_erfcx_atTop.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)

/-- Asymptotic divergence `erfcx x → +∞` as `x → -∞`. -/
theorem tendsto_erfcx_atBot : Tendsto erfcx atBot atTop := by
  have h1 : Tendsto (fun y : ℝ ↦ 2 * Real.exp (y ^ 2) - erfcx y) atTop atTop := by
    refine ((Real.tendsto_exp_atTop.comp (tendsto_pow_atTop two_ne_zero)).const_mul_atTop
      two_pos).atTop_add (tendsto_erfcx_atTop.neg) |>.congr fun _ ↦ sub_eq_add_neg _ _
  have hcomp := h1.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← erfcx_neg, neg_neg]

end Real

end
