module

public import PaperLib.Analysis.SpecialFunctions.Airy
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind

import PaperLib.Analysis.SpecialFunctions.AiryAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gauss–Airy Integral, Bilateral Airy Laplace Transform, and Negative-Axis Bounds

Negative-axis power bounds for `Real.airyAi` and `deriv Real.airyAi`, global polynomial-exponential
moment integrability of `t ↦ exp (α * t) * airyAi t` and `t ↦ exp (α * t) * deriv airyAi t` for
`α > 0`, exact half-line Airy moments of orders `3 * n` and `3 * n + 1`, the three-variable
Gauss–Airy integral `Real.gaussAiry`, its Airy and Macdonald `besselK` closed forms, and the
bilateral Airy Laplace transform `∫ t, exp (α * t) * airyAi t = exp (α ^ 3 / 3)`.

## Main declarations

* `Real.exists_abs_airyAi_le_rpow_neg_fourth`, `Real.exists_abs_airyAi_le_one_add_abs_rpow`,
  `Real.exists_abs_deriv_airyAi_le_one_add_abs_rpow`, `Real.exists_abs_airyAi_le_nonpos`,
  `Real.exists_abs_deriv_airyAi_le_nonpos`: negative-axis and global polynomial bounds on
  `Real.airyAi` and `deriv Real.airyAi`.
* `Real.integrable_pow_mul_exp_mul_airyAi`, `Real.integrable_exp_mul_airyAi`,
  `Real.integrable_pow_mul_exp_mul_deriv_airyAi`, `Real.integrable_exp_mul_deriv_airyAi`,
  `Real.tendsto_pow_mul_exp_mul_airyAi_atTop`, `Real.tendsto_pow_mul_exp_mul_airyAi_atBot`,
  `Real.tendsto_pow_mul_exp_mul_deriv_airyAi_atTop`,
  `Real.tendsto_pow_mul_exp_mul_deriv_airyAi_atBot`: global moment integrability and endpoint decay
  for `exp (α * t) * airyAi t` and `exp (α * t) * deriv airyAi t` when `α > 0`.
* `Real.integrableOn_rpow_mul_airyAi_Ioi`, `Real.integrableOn_pow_mul_airyAi_Ioi`,
  `Real.integrableOn_pow_mul_deriv_airyAi_Ioi`, `Real.integral_Ioi_airyAi`,
  `Real.integral_Ioi_pow_succ_mul_deriv_airyAi`, `Real.integral_Ioi_pow_three_mul_airyAi`,
  `Real.integral_Ioi_pow_three_mul_add_one_mul_deriv_airyAi`: half-line Airy integral `1 / 3` and
  explicit `3 * n` and `3 * n + 1` half-line moments.
* `Real.gaussAiry`, `Real.gaussAiry_def`, `Real.integrableOn_gaussAiry`,
  `Real.gaussAiry_eq_exp_mul_airyAi`, `Real.gaussAiry_eq_besselK`: the Gauss–Airy integral, its
  shifted Airy exponential closed form, and its Macdonald `K_{1/3}` representation.
* `Real.integrable_gaussAiry`, `Real.integral_gaussAiry`, `Real.integral_exp_mul_airyAi`:
  normalization of `gaussAiry · a 1` and the bilateral Airy Laplace transform.

## References

* Khalfa Douak, Pascal Maroni, *On a new class of 2-orthogonal polynomials, II : The integral
  representations*, arXiv:2212.11949 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology Real

namespace Real

/-! ### Negative-axis and global polynomial bounds for `airyAi` and `deriv airyAi` -/

private lemma differentiable_deriv_airyAi_local : Differentiable ℝ (deriv airyAi) := by
  simpa only [iteratedDeriv_one] using contDiff_airyAi.differentiable_iteratedDeriv 1 (by simp)

private lemma continuous_deriv_airyAi_local : Continuous (deriv airyAi) :=
  differentiable_deriv_airyAi_local.continuous

private lemma airyAi_neg_eq_besselJ {x : ℝ} (hx : 0 < x) :
    airyAi (-x) =
      Real.sqrt x / 3 *
        (besselJ (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) +
          besselJ (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))) := by
  rw [airyAi_neg_eq_besselJ_re hx, besselJ_eq_re, besselJ_eq_re]
  push_cast
  rfl

private lemma deriv_airyAi_neg_eq_besselJ {x : ℝ} (hx : 0 < x) :
    let z : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
    deriv airyAi (-x) =
      -(1 / (6 * Real.sqrt x) * (besselJ (-1 / 3) z + besselJ (1 / 3) z) +
        x / 3 * ((besselJ (-4 / 3) z - besselJ (2 / 3) z) / 2 +
          (besselJ (-2 / 3) z - besselJ (4 / 3) z) / 2)) := by
  intro z
  have hz : 0 < z := by positivity
  have hL : HasDerivAt (fun t : ℝ ↦ airyAi (-t)) (-deriv airyAi (-x)) x :=
    ((differentiable_airyAi (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt t / 3) (1 / (6 * Real.sqrt x)) x :=
    ((hasDerivAt_sqrt hx.ne').div_const 3).congr_deriv (by ring)
  have hz_deriv : HasDerivAt (fun t : ℝ ↦ 2 / 3 * t ^ (3 / 2 : ℝ)) (Real.sqrt x) x := by
    refine ((hasDerivAt_rpow_const (p := (3 / 2 : ℝ))
      (Or.inl hx.ne')).const_mul (2 / 3)).congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    ring
  have hJm : HasDerivAt (fun t ↦ besselJ (-1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)))
      (((besselJ (-4 / 3) z - besselJ (2 / 3) z) / 2) * Real.sqrt x) x := by
    refine ((hasDerivAt_besselJ_div (-1 / 3) hz).comp x hz_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [show (-1 / 3 : ℝ) - 1 = -4 / 3 by norm_num, show (-1 / 3 : ℝ) + 1 = 2 / 3 by norm_num]
  have hJp : HasDerivAt (fun t ↦ besselJ (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)))
      (((besselJ (-2 / 3) z - besselJ (4 / 3) z) / 2) * Real.sqrt x) x := by
    refine ((hasDerivAt_besselJ_div (1 / 3) hz).comp x hz_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [show (1 / 3 : ℝ) - 1 = -2 / 3 by norm_num, show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num]
  have hR := hsqrt.mul (hJm.add hJp)
  have hev : (fun t : ℝ ↦ airyAi (-t)) =ᶠ[𝓝 x]
      (fun t ↦ Real.sqrt t / 3) *
        ((fun t ↦ besselJ (-1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ))) +
          fun t ↦ besselJ (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ))) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact airyAi_neg_eq_besselJ ht
  have heq := (hR.congr_of_eventuallyEq hev).unique hL
  simp only [Pi.add_apply] at heq
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  dsimp only [z]
  set y : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  linear_combination heq -
    ((besselJ (-4 / 3) y - besselJ (2 / 3) y) / 2 +
      (besselJ (-2 / 3) y - besselJ (4 / 3) y) / 2) / 3 * hsq

private lemma exists_abs_besselJ_le_airy_arg (ν : ℝ) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |besselJ ν (2 / 3 * x ^ (3 / 2 : ℝ))| ≤ C * x ^ (-3 / 4 : ℝ) := by
  obtain ⟨C, hC, hJ⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all ν
  refine ⟨C * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)), by positivity, fun x hx2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hsq : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← rpow_natCast (x ^ (3 / 2 : ℝ)) 2, ← rpow_mul hx0.le,
      show (3 / 2 : ℝ) * (2 : ℕ) = (3 : ℕ) by norm_num, rpow_natCast]
  have hx2sq : 4 ≤ x ^ 2 := by nlinarith
  have hx3 : 8 ≤ x ^ 3 := by nlinarith
  have hz2 : 1 ≤ (2 / 3 * x ^ (3 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hsq]; linarith
  have hz1 : 1 ≤ 2 / 3 * x ^ (3 / 2 : ℝ) := by
    nlinarith [show 0 ≤ 2 / 3 * x ^ (3 / 2 : ℝ) by positivity]
  have hrpow : (2 / 3 * x ^ (3 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) =
      (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-3 / 4 : ℝ) := by
    rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul hx0.le]
    norm_num
  calc |besselJ ν (2 / 3 * x ^ (3 / 2 : ℝ))|
      ≤ C * (2 / 3 * x ^ (3 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) := hJ _ hz1
    _ = C * (2 / 3 : ℝ) ^ (-(1 / 2 : ℝ)) * x ^ (-3 / 4 : ℝ) := by rw [hrpow, mul_assoc]

private lemma exists_abs_airyAi_neg_le_of_two_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |airyAi (-x)| ≤ C * x ^ (-1 / 4 : ℝ) := by
  obtain ⟨Cm, hCm, hJm⟩ := exists_abs_besselJ_le_airy_arg (-1 / 3)
  obtain ⟨Cp, hCp, hJp⟩ := exists_abs_besselJ_le_airy_arg (1 / 3)
  refine ⟨(Cm + Cp) / 3, by positivity, fun x hx2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hpow : Real.sqrt x * x ^ (-3 / 4 : ℝ) = x ^ (-1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_add hx0]; norm_num
  rw [airyAi_neg_eq_besselJ hx0, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt x / 3)]
  calc Real.sqrt x / 3 *
        |besselJ (-1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ)) +
          besselJ (1 / 3) (2 / 3 * x ^ (3 / 2 : ℝ))|
      ≤ Real.sqrt x / 3 * ((Cm + Cp) * x ^ (-3 / 4 : ℝ)) := by
        gcongr
        exact (abs_add_le _ _).trans (by linarith [hJm x hx2, hJp x hx2])
    _ = (Cm + Cp) / 3 * x ^ (-1 / 4 : ℝ) := by linear_combination (Cm + Cp) / 3 * hpow

private lemma exists_abs_deriv_airyAi_neg_le_of_two_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → |deriv airyAi (-x)| ≤ C * x ^ (1 / 4 : ℝ) := by
  obtain ⟨C1, hC1, hJ1⟩ := exists_abs_besselJ_le_airy_arg (-1 / 3)
  obtain ⟨C2, hC2, hJ2⟩ := exists_abs_besselJ_le_airy_arg (1 / 3)
  obtain ⟨C3, hC3, hJ3⟩ := exists_abs_besselJ_le_airy_arg (-4 / 3)
  obtain ⟨C4, hC4, hJ4⟩ := exists_abs_besselJ_le_airy_arg (2 / 3)
  obtain ⟨C5, hC5, hJ5⟩ := exists_abs_besselJ_le_airy_arg (-2 / 3)
  obtain ⟨C6, hC6, hJ6⟩ := exists_abs_besselJ_le_airy_arg (4 / 3)
  let K : ℝ := (C1 + C2) / 6 + (C3 + C4 + C5 + C6) / 6
  refine ⟨K, by positivity, fun x hx2 ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hpow1 : (Real.sqrt x)⁻¹ * x ^ (-3 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← rpow_neg hx0.le, ← rpow_add hx0]
    exact rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) (by norm_num)
  have hpow2 : x * x ^ (-3 / 4 : ℝ) = x ^ (1 / 4 : ℝ) := by
    nth_rw 1 [← rpow_one x]; rw [← rpow_add hx0]; norm_num
  set z : ℝ := 2 / 3 * x ^ (3 / 2 : ℝ)
  have hT1 : |1 / (6 * Real.sqrt x) * (besselJ (-1 / 3) z + besselJ (1 / 3) z)| ≤
      (C1 + C2) / 6 * x ^ (1 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (6 * Real.sqrt x))]
    calc 1 / (6 * Real.sqrt x) * |besselJ (-1 / 3) z + besselJ (1 / 3) z|
        ≤ 1 / (6 * Real.sqrt x) * ((C1 + C2) * x ^ (-3 / 4 : ℝ)) := by
          gcongr; exact (abs_add_le _ _).trans (by linarith [hJ1 x hx2, hJ2 x hx2])
      _ = (C1 + C2) / 6 * ((Real.sqrt x)⁻¹ * x ^ (-3 / 4 : ℝ)) := by ring
      _ ≤ (C1 + C2) / 6 * x ^ (1 / 4 : ℝ) := by gcongr
  have hT2 : |x / 3 * ((besselJ (-4 / 3) z - besselJ (2 / 3) z) / 2 +
        (besselJ (-2 / 3) z - besselJ (4 / 3) z) / 2)| ≤
      (C3 + C4 + C5 + C6) / 6 * x ^ (1 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x / 3)]
    have hsum : |(besselJ (-4 / 3) z - besselJ (2 / 3) z) / 2 +
        (besselJ (-2 / 3) z - besselJ (4 / 3) z) / 2| ≤
        (C3 + C4 + C5 + C6) / 2 * x ^ (-3 / 4 : ℝ) := by
      calc |(besselJ (-4 / 3) z - besselJ (2 / 3) z) / 2 +
            (besselJ (-2 / 3) z - besselJ (4 / 3) z) / 2|
          ≤ (|besselJ (-4 / 3) z| + |besselJ (2 / 3) z|) / 2 +
              (|besselJ (-2 / 3) z| + |besselJ (4 / 3) z|) / 2 := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_div, abs_div, abs_two]
            gcongr <;> exact abs_sub _ _
        _ ≤ (C3 + C4 + C5 + C6) / 2 * x ^ (-3 / 4 : ℝ) := by
            linarith [hJ3 x hx2, hJ4 x hx2, hJ5 x hx2, hJ6 x hx2]
    calc x / 3 * |(besselJ (-4 / 3) z - besselJ (2 / 3) z) / 2 +
          (besselJ (-2 / 3) z - besselJ (4 / 3) z) / 2|
        ≤ x / 3 * ((C3 + C4 + C5 + C6) / 2 * x ^ (-3 / 4 : ℝ)) := by gcongr
      _ = (C3 + C4 + C5 + C6) / 6 * x ^ (1 / 4 : ℝ) := by
          linear_combination (C3 + C4 + C5 + C6) / 6 * hpow2
  rw [deriv_airyAi_neg_eq_besselJ hx0, abs_neg]
  exact (abs_add_le _ _).trans (by dsimp only [K]; linarith)

private lemma exists_abs_le_on_Icc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) (hab : a ≤ b) :
    ∃ M > 0, ∀ t ∈ Icc a b, |f t| ≤ M := by
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hf.abs.continuousOn
  exact ⟨max |f xm| 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ (hxm ht).trans (le_max_left _ _)⟩

private lemma two_rpow_quarter_mul_neg_quarter :
    (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-1 / 4 : ℝ) = 1 := by
  rw [← rpow_add two_pos, show (1 / 4 : ℝ) + -1 / 4 = 0 by norm_num, rpow_zero]

/-- **Negative-axis `-1 / 4` power decay bound for `Real.airyAi`**: there exists `C > 0` such that
`|Ai(t)| ≤ C * |t| ^ (-1 / 4)` for all `t ≤ -1`. -/
theorem exists_abs_airyAi_le_rpow_neg_fourth :
    ∃ C > 0, ∀ t ≤ (-1 : ℝ), |airyAi t| ≤ C * |t| ^ (-1 / 4 : ℝ) := by
  obtain ⟨C₂, hC₂, hbd⟩ := exists_abs_airyAi_neg_le_of_two_le
  obtain ⟨M, _, hIcc⟩ := exists_abs_le_on_Icc continuous_airyAi (-2) (-1) (by norm_num)
  refine ⟨max C₂ (M * (2 : ℝ) ^ (1 / 4 : ℝ)), lt_max_of_lt_left hC₂, fun t ht ↦ ?_⟩
  by_cases ht2 : t ≤ -2
  · have habs : |t| = -t := abs_of_nonpos (by linarith)
    rw [habs]
    calc |airyAi t| = |airyAi (-(-t))| := by rw [neg_neg]
      _ ≤ C₂ * (-t) ^ (-1 / 4 : ℝ) := hbd (-t) (by linarith)
      _ ≤ max C₂ (M * (2 : ℝ) ^ (1 / 4 : ℝ)) * (-t) ^ (-1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by linarith : 0 ≤ -t) _)
  · push Not at ht2
    have habs_pos : 0 < |t| := by rw [abs_of_nonpos (by linarith)]; linarith
    have habs_le : |t| ≤ 2 := by rw [abs_of_nonpos (by linarith)]; linarith
    have hpow : (2 : ℝ) ^ (-1 / 4 : ℝ) ≤ |t| ^ (-1 / 4 : ℝ) :=
      rpow_le_rpow_of_nonpos habs_pos habs_le (by norm_num)
    calc |airyAi t| ≤ M := hIcc t ⟨ht2.le, ht⟩
      _ = (M * (2 : ℝ) ^ (1 / 4 : ℝ)) * (2 : ℝ) ^ (-1 / 4 : ℝ) := by
          rw [mul_assoc, two_rpow_quarter_mul_neg_quarter, mul_one]
      _ ≤ max C₂ (M * (2 : ℝ) ^ (1 / 4 : ℝ)) * |t| ^ (-1 / 4 : ℝ) :=
          mul_le_mul (le_max_right _ _) hpow (by positivity) (by positivity)

/-- **Global `-1 / 4` power bound for `Real.airyAi`**: there exists `C > 0` such that
`|Ai(t)| ≤ C * (1 + |t|) ^ (-1 / 4)` for all `t : ℝ`. -/
theorem exists_abs_airyAi_le_one_add_abs_rpow :
    ∃ C > 0, ∀ t : ℝ, |airyAi t| ≤ C * (1 + |t|) ^ (-1 / 4 : ℝ) := by
  obtain ⟨C₁, _, hneg⟩ := exists_abs_airyAi_le_rpow_neg_fourth
  obtain ⟨M, _, hIcc⟩ := exists_abs_le_on_Icc continuous_airyAi (-1) 0 (by norm_num)
  obtain ⟨C₂, _, hpos⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
  let C : ℝ := max (C₁ * (2 : ℝ) ^ (1 / 4 : ℝ)) (max (M * (2 : ℝ) ^ (1 / 4 : ℝ)) C₂)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ↦ ?_⟩
  rcases le_or_gt t (-1) with ht1 | ht1
  · have h1t : 1 + |t| ≤ 2 * |t| := by
      have : 1 ≤ |t| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    have hpow : (2 * |t|) ^ (-1 / 4 : ℝ) ≤ (1 + |t|) ^ (-1 / 4 : ℝ) :=
      rpow_le_rpow_of_nonpos (by positivity) h1t (by norm_num)
    have hmul : (2 * |t|) ^ (-1 / 4 : ℝ) = (2 : ℝ) ^ (-1 / 4 : ℝ) * |t| ^ (-1 / 4 : ℝ) :=
      mul_rpow zero_le_two (abs_nonneg t)
    calc |airyAi t| ≤ C₁ * |t| ^ (-1 / 4 : ℝ) := hneg t ht1
      _ = (C₁ * (2 : ℝ) ^ (1 / 4 : ℝ)) * ((2 : ℝ) ^ (-1 / 4 : ℝ) * |t| ^ (-1 / 4 : ℝ)) := by
          linear_combination -C₁ * |t| ^ (-1 / 4 : ℝ) * two_rpow_quarter_mul_neg_quarter
      _ ≤ C * (1 + |t|) ^ (-1 / 4 : ℝ) := by
          rw [← hmul]
          exact mul_le_mul (le_max_left _ _) hpow (by positivity) (by positivity)
  · rcases le_or_gt t 0 with ht0 | ht0
    · have hpow : (2 : ℝ) ^ (-1 / 4 : ℝ) ≤ (1 + |t|) ^ (-1 / 4 : ℝ) := by
        have : 1 + |t| ≤ 2 := by rw [abs_of_nonpos ht0]; linarith
        exact rpow_le_rpow_of_nonpos (by positivity) this (by norm_num)
      calc |airyAi t| ≤ M := hIcc t ⟨ht1.le, ht0⟩
        _ = (M * (2 : ℝ) ^ (1 / 4 : ℝ)) * (2 : ℝ) ^ (-1 / 4 : ℝ) := by
            rw [mul_assoc, two_rpow_quarter_mul_neg_quarter, mul_one]
        _ ≤ C * (1 + |t|) ^ (-1 / 4 : ℝ) :=
            mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hpow (by positivity)
              (by positivity)
    · have hexp_le : exp (-t) ≤ (1 + |t|) ^ (-1 / 4 : ℝ) := by
        have h1t : (1 + t) ^ (1 / 4 : ℝ) ≤ exp t := by
          have h1 : (1 + t) ^ (1 / 4 : ℝ) ≤ 1 + t := by
            simpa [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + t)
              (by norm_num : (1 / 4 : ℝ) ≤ 1)
          linarith [add_one_le_exp t]
        rw [abs_of_pos ht0, show (-1 / 4 : ℝ) = -(1 / 4) by ring, rpow_neg (by linarith), exp_neg]
        exact inv_anti₀ (by positivity) h1t
      calc |airyAi t| ≤ C₂ * exp (-1 * t) := hpos t ht0.le
        _ ≤ C * (1 + |t|) ^ (-1 / 4 : ℝ) := by
            rw [neg_one_mul]
            exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hexp_le
              (exp_pos _).le (by positivity)

/-- **Global `1 / 4` power bound for `deriv Real.airyAi`**: there exists `C > 0` such that
`|Ai'(t)| ≤ C * (1 + |t|) ^ (1 / 4)` for all `t : ℝ`. -/
theorem exists_abs_deriv_airyAi_le_one_add_abs_rpow :
    ∃ C > 0, ∀ t : ℝ, |deriv airyAi t| ≤ C * (1 + |t|) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, hC₁, hneg⟩ := exists_abs_deriv_airyAi_neg_le_of_two_le
  obtain ⟨M, _, hIcc⟩ := exists_abs_le_on_Icc continuous_deriv_airyAi_local (-2) 0 (by norm_num)
  obtain ⟨C₂, _, hpos⟩ := exists_abs_deriv_airyAi_le_exp_neg 1 zero_lt_one
  let C : ℝ := max C₁ (max M C₂)
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, fun t ↦ ?_⟩
  have hge1 : 1 ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
    one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  rcases le_or_gt t (-2) with ht2 | ht2
  · have habs : |t| = -t := abs_of_nonpos (by linarith)
    have hpow : (-t) ^ (1 / 4 : ℝ) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
      rpow_le_rpow (by linarith) (by rw [habs]; linarith) (by norm_num)
    calc |deriv airyAi t| = |deriv airyAi (-(-t))| := by rw [neg_neg]
      _ ≤ C₁ * (-t) ^ (1 / 4 : ℝ) := hneg (-t) (by linarith)
      _ ≤ C * (1 + |t|) ^ (1 / 4 : ℝ) :=
          mul_le_mul (le_max_left _ _) hpow (rpow_nonneg (by linarith : 0 ≤ -t) _) hC.le
  · rcases le_or_gt t 0 with ht0 | ht0
    · calc |deriv airyAi t| ≤ M := hIcc t ⟨ht2.le, ht0⟩
        _ = M * 1 := (mul_one M).symm
        _ ≤ C * (1 + |t|) ^ (1 / 4 : ℝ) :=
            mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) hge1 zero_le_one hC.le
    · have hexp_le : exp (-t) ≤ (1 + |t|) ^ (1 / 4 : ℝ) :=
        (exp_le_one_iff.mpr (by linarith)).trans hge1
      calc |deriv airyAi t| ≤ C₂ * exp (-1 * t) := hpos t ht0.le
        _ ≤ C * (1 + |t|) ^ (1 / 4 : ℝ) := by
            rw [neg_one_mul]
            exact mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) hexp_le
              (exp_pos _).le hC.le

/-- Uniform bound for `Real.airyAi` on the nonpositive half-line `(-∞, 0]`:
there exists `C > 0` such that `|Ai(x)| ≤ C` for all `x ≤ 0`. -/
theorem exists_abs_airyAi_le_nonpos : ∃ C > 0, ∀ x ≤ (0 : ℝ), |airyAi x| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_airyAi_le_one_add_abs_rpow
  refine ⟨C, hC, fun x _ ↦ ?_⟩
  have h1 : (1 + |x|) ^ (-1 / 4 : ℝ) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg x]) (by norm_num)
  calc |airyAi x| ≤ C * (1 + |x|) ^ (-1 / 4 : ℝ) := hbd x
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left h1 hC.le
    _ = C := mul_one C

/-- Linear growth bound for `deriv Real.airyAi` on `(-∞, 0]`:
there exists `C > 0` such that `|Ai'(x)| ≤ C * (1 + |x|)` for all `x ≤ 0`. -/
theorem exists_abs_deriv_airyAi_le_nonpos :
    ∃ C > 0, ∀ x ≤ (0 : ℝ), |deriv airyAi x| ≤ C * (1 + |x|) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_deriv_airyAi_le_one_add_abs_rpow
  refine ⟨C, hC, fun x _ ↦ ?_⟩
  have h1 : (1 + |x|) ^ (1 / 4 : ℝ) ≤ 1 + |x| := by
    simpa [rpow_one] using rpow_le_rpow_of_exponent_le
      (by linarith [abs_nonneg x] : 1 ≤ 1 + |x|) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  calc |deriv airyAi x| ≤ C * (1 + |x|) ^ (1 / 4 : ℝ) := hbd x
    _ ≤ C * (1 + |x|) := mul_le_mul_of_nonneg_left h1 hC.le

/-! ### Global moment integrability and limits at `±∞` for `exp (α * t) * airyAi t` -/

private lemma integrable_exp_neg_mul_abs_local {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun t : ℝ ↦ exp (-γ * |t|)) := by
  have h_pos : IntegrableOn (fun t : ℝ ↦ exp (-γ * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -γ < 0) 0).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have h_nonpos : IntegrableOn (fun t : ℝ ↦ exp (-γ * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hγ 0).congr_fun
      (fun t ht ↦ by rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg]) measurableSet_Iic
  have hunion : Iic (0 : ℝ) ∪ Ioi 0 = univ := by ext x; simp
  exact integrableOn_univ.mp (hunion ▸ h_nonpos.union h_pos)

private lemma exists_abs_exp_mul_le_exp_neg_abs {f : ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hpos : ∃ C₁ > 0, ∀ t ≥ 0, |f t| ≤ C₁ * exp (-(α + 1) * t))
    (hneg : ∃ C₂ > 0, ∀ t ≤ 0, |f t| ≤ C₂ * (1 + |t|)) :
    ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, |exp (α * t) * f t| ≤ C * exp (-δ * |t|) := by
  obtain ⟨C₁, hC₁, hbd_pos⟩ := hpos
  obtain ⟨C₂, hC₂, hbd_neg⟩ := hneg
  let δ : ℝ := min (1 / 2) (α / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hα)
  let C : ℝ := max C₁ (C₂ * (1 + 1 / δ))
  refine ⟨C, lt_of_lt_of_le hC₁ (le_max_left _ _), δ, hδ, fun t ↦ ?_⟩
  rw [abs_mul, abs_of_pos (exp_pos _)]
  rcases le_or_gt 0 t with ht | ht
  · have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hexp : exp (-t) ≤ exp (-δ * |t|) := by
      rw [abs_of_nonneg ht]; exact exp_le_exp.mpr (by nlinarith)
    calc exp (α * t) * |f t|
        ≤ exp (α * t) * (C₁ * exp (-(α + 1) * t)) :=
          mul_le_mul_of_nonneg_left (hbd_pos t ht) (exp_pos _).le
      _ = C₁ * exp (-t) := by rw [mul_left_comm, ← exp_add]; congr 2; ring
      _ ≤ C * exp (-δ * |t|) := mul_le_mul (le_max_left _ _) hexp (exp_pos _).le (by positivity)
  · set u : ℝ := -t
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have habs : |t| = u := abs_of_neg ht
    have h1u : 1 + u ≤ (1 + 1 / δ) * exp (δ * u) := by
      have h1 : 1 ≤ exp (δ * u) := one_le_exp (mul_nonneg hδ.le hu)
      have h2 : δ * u ≤ exp (δ * u) := by linarith [add_one_le_exp (δ * u)]
      have h3 : u ≤ (1 / δ) * exp (δ * u) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hδ]; linarith
      linarith
    have hδa : δ ≤ α - δ := by have : δ ≤ α / 2 := min_le_right _ _; linarith
    have hexp : exp (-(α - δ) * u) ≤ exp (-δ * |t|) := by
      rw [habs]; exact exp_le_exp.mpr (by nlinarith)
    calc exp (α * t) * |f t|
        ≤ exp (-α * u) * (C₂ * (1 + u)) := by
          rw [show α * t = -α * u by dsimp [u]; ring, ← habs]
          exact mul_le_mul_of_nonneg_left (hbd_neg t ht.le) (exp_pos _).le
      _ ≤ exp (-α * u) * (C₂ * ((1 + 1 / δ) * exp (δ * u))) := by gcongr
      _ = (C₂ * (1 + 1 / δ)) * exp (-(α - δ) * u) := by
          rw [show exp (-α * u) * (C₂ * ((1 + 1 / δ) * exp (δ * u))) =
              (C₂ * (1 + 1 / δ)) * (exp (-α * u) * exp (δ * u)) by ring, ← exp_add]
          congr 2; ring
      _ ≤ C * exp (-δ * |t|) := mul_le_mul (le_max_right _ _) hexp (exp_pos _).le (by positivity)

private lemma integrable_and_tendsto_pow_mul_of_abs_le_exp_neg_abs {g : ℝ → ℝ}
    (hg : Continuous g) {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hb : ∀ t : ℝ, |g t| ≤ C * exp (-δ * |t|)) (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n * g t) ∧
      Tendsto (fun t : ℝ ↦ t ^ n * g t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t ^ n * g t) atBot (𝓝 0) := by
  let γ : ℝ := δ / 2
  have hγ : 0 < γ := half_pos hδ
  let M : ℝ := C * (n ! : ℝ) / γ ^ n
  have hM : 0 < M := by positivity
  have hmaj : ∀ t : ℝ, |t ^ n * g t| ≤ M * exp (-γ * |t|) := fun t ↦ by
    have hfac := pow_div_factorial_le_exp (γ * |t|) (mul_nonneg hγ.le (abs_nonneg t)) n
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))] at hfac
    have hpow : |t| ^ n ≤ (n ! : ℝ) / γ ^ n * exp (γ * |t|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hγ n)]; linarith
    rw [abs_mul, abs_pow]
    calc |t| ^ n * |g t|
        ≤ ((n ! : ℝ) / γ ^ n * exp (γ * |t|)) * (C * exp (-δ * |t|)) :=
          mul_le_mul hpow (hb t) (abs_nonneg _) (by positivity)
      _ = M * exp (-γ * |t|) := by
          rw [show ((n ! : ℝ) / γ ^ n * exp (γ * |t|)) * (C * exp (-δ * |t|)) =
              M * (exp (γ * |t|) * exp (-δ * |t|)) by dsimp [M]; ring, ← exp_add]
          congr 2; dsimp [γ]; ring
  have hint : Integrable (fun t : ℝ ↦ t ^ n * g t) := by
    refine ((integrable_exp_neg_mul_abs_local hγ).const_mul M).mono'
      ((continuous_pow n).mul hg).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    simpa [Real.norm_eq_abs] using hmaj t
  have htop_lim : Tendsto (fun t : ℝ ↦ M * exp (-γ * t)) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))).const_mul M
  have hbot_lim : Tendsto (fun t : ℝ ↦ M * exp (γ * t)) atBot (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hγ)).const_mul M
  refine ⟨hint, squeeze_zero_norm' ?_ htop_lim, squeeze_zero_norm' ?_ hbot_lim⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg ht] using hmaj t
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    have h := hmaj t
    rw [abs_of_nonpos ht, mul_neg, neg_mul, neg_neg] at h
    simpa [Real.norm_eq_abs] using h

private lemma airyAi_exp_int_tendsto (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ t ^ n * (exp (α * t) * airyAi t)) ∧
      Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * airyAi t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * airyAi t)) atBot (𝓝 0) := by
  obtain ⟨C, hC, δ, hδ, hb⟩ := exists_abs_exp_mul_le_exp_neg_abs hα
    (exists_abs_airyAi_le_exp_neg (α + 1) (by linarith))
    (by
      obtain ⟨C₀, hC₀, hbd⟩ := exists_abs_airyAi_le_nonpos
      exact ⟨C₀, hC₀, fun t ht ↦ (hbd t ht).trans (le_mul_of_one_le_right hC₀.le
        (by linarith [abs_nonneg t]))⟩)
  exact integrable_and_tendsto_pow_mul_of_abs_le_exp_neg_abs
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_airyAi)
    hC hδ hb n

private lemma deriv_airyAi_exp_int_tendsto (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ t ^ n * (exp (α * t) * deriv airyAi t)) ∧
      Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * deriv airyAi t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * deriv airyAi t)) atBot (𝓝 0) := by
  obtain ⟨C, hC, δ, hδ, hb⟩ := exists_abs_exp_mul_le_exp_neg_abs hα
    (exists_abs_deriv_airyAi_le_exp_neg (α + 1) (by linarith))
    exists_abs_deriv_airyAi_le_nonpos
  exact integrable_and_tendsto_pow_mul_of_abs_le_exp_neg_abs
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_deriv_airyAi_local)
    hC hδ hb n

/-- For `α > 0` and every `n : ℕ`, `t ↦ t ^ n * (exp (α * t) * airyAi t)` is integrable on `ℝ`.
-/
theorem integrable_pow_mul_exp_mul_airyAi (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ t ^ n * (exp (α * t) * airyAi t)) :=
  (airyAi_exp_int_tendsto n hα).1

/-- For `α > 0`, `t ↦ exp (α * t) * airyAi t` is integrable on `ℝ`. -/
theorem integrable_exp_mul_airyAi {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ exp (α * t) * airyAi t) := by
  simpa using integrable_pow_mul_exp_mul_airyAi 0 hα

/-- For `α > 0` and every `n : ℕ`, `t ↦ t ^ n * (exp (α * t) * deriv airyAi t)` is integrable
on `ℝ`. -/
theorem integrable_pow_mul_exp_mul_deriv_airyAi (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ t ^ n * (exp (α * t) * deriv airyAi t)) :=
  (deriv_airyAi_exp_int_tendsto n hα).1

/-- For `α > 0`, `t ↦ exp (α * t) * deriv airyAi t` is integrable on `ℝ`. -/
theorem integrable_exp_mul_deriv_airyAi {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ ↦ exp (α * t) * deriv airyAi t) := by
  simpa using integrable_pow_mul_exp_mul_deriv_airyAi 0 hα

/-- For `α > 0` and every `n : ℕ`, `t ^ n * (exp (α * t) * airyAi t) → 0` as `t → +∞`. -/
theorem tendsto_pow_mul_exp_mul_airyAi_atTop (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * airyAi t)) atTop (𝓝 0) :=
  (airyAi_exp_int_tendsto n hα).2.1

/-- For `α > 0` and every `n : ℕ`, `t ^ n * (exp (α * t) * airyAi t) → 0` as `t → -∞`. -/
theorem tendsto_pow_mul_exp_mul_airyAi_atBot (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * airyAi t)) atBot (𝓝 0) :=
  (airyAi_exp_int_tendsto n hα).2.2

/-- For `α > 0` and every `n : ℕ`, `t ^ n * (exp (α * t) * deriv airyAi t) → 0` as `t → +∞`. -/
theorem tendsto_pow_mul_exp_mul_deriv_airyAi_atTop (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * deriv airyAi t)) atTop (𝓝 0) :=
  (deriv_airyAi_exp_int_tendsto n hα).2.1

/-- For `α > 0` and every `n : ℕ`, `t ^ n * (exp (α * t) * deriv airyAi t) → 0` as `t → -∞`. -/
theorem tendsto_pow_mul_exp_mul_deriv_airyAi_atBot (n : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun t : ℝ ↦ t ^ n * (exp (α * t) * deriv airyAi t)) atBot (𝓝 0) :=
  (deriv_airyAi_exp_int_tendsto n hα).2.2

/-! ### Half-line Airy integral and `3n` moments on `(0, ∞)` -/

/-- For every `p > -1`, `t ↦ t ^ p * airyAi t` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_airyAi_Ioi {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p * airyAi t) (Ioi 0) := by
  have hIoo : IntegrableOn (fun t : ℝ ↦ t ^ p * airyAi t) (Ioo 0 1) := by
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 hp).const_mul (airyAi 0)
      |>.mono' ((continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦
        Or.inl ht.1.ne').mul continuous_airyAi.continuousOn |>.aestronglyMeasurable
        measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpos : 0 < airyAi t := airyAi_pos_of_nonneg ht.1.le
    have hle : airyAi t ≤ airyAi 0 :=
      strictAntiOn_airyAi_Ici.antitoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.1.le) ht.1.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos ht.1 p), abs_of_pos hpos]
    calc t ^ p * airyAi t ≤ t ^ p * airyAi 0 :=
          mul_le_mul_of_nonneg_left hle (rpow_nonneg ht.1.le p)
      _ = airyAi 0 * t ^ p := mul_comm _ _
  have hIci : IntegrableOn (fun t : ℝ ↦ t ^ p * airyAi t) (Ici 1) := by
    obtain ⟨C, _, hbd⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
    have hmaj : IntegrableOn (fun t : ℝ ↦ C * (t ^ p * exp (-t))) (Ioi 0) := by
      have h : IntegrableOn (fun t : ℝ ↦ C * (t ^ p * exp (-t ^ (1 : ℝ)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_rpow hp one_pos).const_mul C
      simpa only [rpow_one] using h
    refine ((hmaj.mono_set (Ioi_subset_Ioi zero_le_one)).congr_set_ae
      Ioi_ae_eq_Ici.symm).mono' ((continuousOn_id.rpow_const
        fun _ (ht : _ ∈ Ici (1 : ℝ)) ↦ Or.inl (zero_lt_one.trans_le ht).ne').mul
        continuous_airyAi.continuousOn |>.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : 1 ≤ t)
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos ht0 p)]
    calc t ^ p * |airyAi t| ≤ t ^ p * (C * exp (-1 * t)) :=
          mul_le_mul_of_nonneg_left (hbd t ht0.le) (rpow_nonneg ht0.le p)
      _ = C * (t ^ p * exp (-t)) := by rw [neg_one_mul]; ring
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one]
  exact hIoo.union hIci

/-- For every `m : ℕ`, `t ↦ t ^ m * airyAi t` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_airyAi_Ioi (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * airyAi t) (Ioi 0) := by
  refine (integrableOn_rpow_mul_airyAi_Ioi
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < (m : ℝ))).congr_fun
    (fun t _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi

/-- For every `m : ℕ`, `t ↦ t ^ m * deriv airyAi t` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_deriv_airyAi_Ioi (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * deriv airyAi t) (Ioi 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_deriv_airyAi_le_exp_neg 1 zero_lt_one
  have hmaj : IntegrableOn (fun t : ℝ ↦ C * (t ^ m * exp (-t))) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ ↦ C * (t ^ (m : ℝ) * exp (-t ^ (1 : ℝ)))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (m : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) m]) one_pos).const_mul C
    refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [rpow_natCast, rpow_one]
  refine hmaj.mono' ((continuous_pow m).mul continuous_deriv_airyAi_local).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.le m)]
  calc t ^ m * |deriv airyAi t| ≤ t ^ m * (C * exp (-1 * t)) :=
        mul_le_mul_of_nonneg_left (hbd t ht.le) (pow_nonneg ht.le m)
    _ = C * (t ^ m * exp (-t)) := by rw [neg_one_mul]; ring

/-- **Half-line Airy integral**: `∫ t in Ioi 0, Ai(t) = 1 / 3`. -/
theorem integral_Ioi_airyAi : ∫ t in Ioi (0 : ℝ), airyAi t = 1 / 3 := by
  have hGamma : Gamma (1 / 3) * Gamma (2 / 3) = 2 * Real.pi / Real.sqrt 3 := by
    have href := Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    rw [href]
    field_simp [hsq3]
  have hmellin : ∫ z in Ioi (0 : ℝ), besselK (1 / 3) z = Real.pi / Real.sqrt 3 := by
    have h := integral_rpow_mul_besselK (ν := 1 / 3) (s := 1) (by norm_num : |(1 / 3 : ℝ)| < 1)
    rw [show (1 - 1 : ℝ) = 0 by norm_num, show (1 - 2 : ℝ) = -1 by norm_num,
      show (1 - 1 / 3 : ℝ) / 2 = 1 / 3 by norm_num,
      show (1 + 1 / 3 : ℝ) / 2 = 2 / 3 by norm_num, rpow_neg_one, mul_assoc, hGamma] at h
    have hcongr : ∫ z in Ioi (0 : ℝ), besselK (1 / 3) z =
        ∫ z in Ioi (0 : ℝ), z ^ (0 : ℝ) * besselK (1 / 3) z :=
      setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by rw [rpow_zero, one_mul]
    rw [hcongr, h]
    ring
  have hlin : ∫ u in Ioi (0 : ℝ), besselK (1 / 3) (2 / 3 * u) =
      3 / 2 * (Real.pi / Real.sqrt 3) := by
    have h := integral_comp_mul_left_Ioi (besselK (1 / 3)) 0 (by norm_num : (0 : ℝ) < 2 / 3)
    rw [mul_zero, smul_eq_mul, hmellin] at h
    rw [h]
    norm_num
  have hrpow : ∫ t in Ioi (0 : ℝ),
      (3 / 2 * t ^ (3 / 2 - 1 : ℝ)) * besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) =
      3 / 2 * (Real.pi / Real.sqrt 3) := by
    have h := integral_comp_rpow_Ioi_of_pos (g := fun u : ℝ ↦ besselK (1 / 3) (2 / 3 * u))
      (by norm_num : (0 : ℝ) < 3 / 2)
    simpa only [smul_eq_mul, hlin] using h
  have hsqrtK : ∫ t in Ioi (0 : ℝ), Real.sqrt t * besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) =
      Real.pi / Real.sqrt 3 := by
    have hcongr : ∫ t in Ioi (0 : ℝ),
        (3 / 2 * t ^ (3 / 2 - 1 : ℝ)) * besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) =
        (3 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ),
          Real.sqrt t * besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      ring
    rw [hcongr] at hrpow
    linarith
  have hAi : ∫ t in Ioi (0 : ℝ), airyAi t =
      (1 / (Real.pi * Real.sqrt 3)) *
        ∫ t in Ioi (0 : ℝ), Real.sqrt t * besselK (1 / 3) (2 / 3 * t ^ (3 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [airyAi_eq_besselK ht, Real.sqrt_div ht.le]
    ring
  rw [hAi, hsqrtK]
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hsq3]
  rw [Real.sq_sqrt (by norm_num)]

private lemma tendsto_pow_mul_exp_neg_atTop (k : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ k * exp (-t)) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) 1 zero_lt_one).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
  rw [rpow_natCast, neg_one_mul]

/-- Integration-by-parts recurrence for half-line derivatives:
`∫ t in Ioi 0, t ^ (m + 1) * deriv airyAi t = -((m + 1 : ℝ) * ∫ t in Ioi 0, t ^ m * airyAi t)`.
-/
theorem integral_Ioi_pow_succ_mul_deriv_airyAi (m : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (m + 1) * deriv airyAi t =
      -((m + 1 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ m * airyAi t) := by
  have hu : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ (m + 1)) ((m + 1 : ℝ) * t ^ m) t :=
    fun t _ ↦ by simpa using hasDerivAt_pow (m + 1) t
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt airyAi (deriv airyAi t) t :=
    fun t _ ↦ (differentiable_airyAi t).hasDerivAt
  have h_zero : Tendsto (fun t : ℝ ↦ t ^ (m + 1) * airyAi t) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℝ ↦ t ^ (m + 1) * airyAi t :=
      (continuous_pow (m + 1)).mul continuous_airyAi
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto (fun t : ℝ ↦ t ^ (m + 1) * airyAi t) atTop (𝓝 0) := by
    obtain ⟨C, _, hbd⟩ := exists_abs_airyAi_le_exp_neg 1 zero_lt_one
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_pow_mul_exp_neg_atTop (m + 1)).const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht (m + 1))]
    calc t ^ (m + 1) * |airyAi t| ≤ t ^ (m + 1) * (C * exp (-1 * t)) :=
          mul_le_mul_of_nonneg_left (hbd t ht) (pow_nonneg ht (m + 1))
      _ = C * (t ^ (m + 1) * exp (-t)) := by rw [neg_one_mul]; ring
  have hu'v : IntegrableOn (fun t : ℝ ↦ ((m + 1 : ℝ) * t ^ m) * airyAi t) (Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ ↦ (m + 1 : ℝ) * (t ^ m * airyAi t)) (Ioi 0) :=
      (integrableOn_pow_mul_airyAi_Ioi m).const_mul (m + 1 : ℝ)
    exact h.congr_fun (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv
    (integrableOn_pow_mul_deriv_airyAi_Ioi (m + 1)) hu'v h_zero h_infty
  have hcongr : ∫ t in Ioi (0 : ℝ), ((m + 1 : ℝ) * t ^ m) * airyAi t =
      (m + 1 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ m * airyAi t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [hibp, sub_zero, zero_sub, hcongr]

/-- **Half-line `3n`-th Airy moment**: for every `n : ℕ`,
`∫ t in Ioi 0, t ^ (3 * n) * airyAi t = (3 * n)! / (3 ^ (n + 1) * n!)`. -/
theorem integral_Ioi_pow_three_mul_airyAi (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (3 * n) * airyAi t =
      ((3 * n)! : ℝ) / (3 ^ (n + 1) * (n ! : ℝ)) := by
  induction n with
  | zero =>
    simpa [Nat.factorial_zero] using integral_Ioi_airyAi
  | succ n ih =>
    have hu : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ (3 * n + 2)) ((3 * n + 2 : ℝ) * t ^ (3 * n + 1)) t :=
      fun t _ ↦ by simpa using hasDerivAt_pow (3 * n + 2) t
    have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (deriv airyAi) (t * airyAi t) t := fun t _ ↦ by
      rw [← deriv_deriv_airyAi]; exact (differentiable_deriv_airyAi_local t).hasDerivAt
    have h_zero : Tendsto (fun t : ℝ ↦ t ^ (3 * n + 2) * deriv airyAi t) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun t : ℝ ↦ t ^ (3 * n + 2) * deriv airyAi t :=
        (continuous_pow (3 * n + 2)).mul continuous_deriv_airyAi_local
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have h_infty : Tendsto (fun t : ℝ ↦ t ^ (3 * n + 2) * deriv airyAi t) atTop (𝓝 0) := by
      obtain ⟨C, _, hbd⟩ := exists_abs_deriv_airyAi_le_exp_neg 1 zero_lt_one
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_pow_mul_exp_neg_atTop (3 * n + 2)).const_mul C)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht (3 * n + 2))]
      calc t ^ (3 * n + 2) * |deriv airyAi t| ≤ t ^ (3 * n + 2) * (C * exp (-1 * t)) :=
            mul_le_mul_of_nonneg_left (hbd t ht) (pow_nonneg ht (3 * n + 2))
        _ = C * (t ^ (3 * n + 2) * exp (-t)) := by rw [neg_one_mul]; ring
    have huv' : IntegrableOn (fun t : ℝ ↦ t ^ (3 * n + 2) * (t * airyAi t)) (Ioi 0) :=
      (integrableOn_pow_mul_airyAi_Ioi (3 * n + 3)).congr_fun
        (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
    have hu'v : IntegrableOn (fun t : ℝ ↦ ((3 * n + 2 : ℝ) * t ^ (3 * n + 1)) * deriv airyAi t)
        (Ioi 0) := by
      have h : IntegrableOn (fun t : ℝ ↦ (3 * n + 2 : ℝ) * (t ^ (3 * n + 1) * deriv airyAi t))
          (Ioi 0) := (integrableOn_pow_mul_deriv_airyAi_Ioi (3 * n + 1)).const_mul (3 * n + 2 : ℝ)
      exact h.congr_fun (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
    have hcongr1 : ∫ t in Ioi (0 : ℝ), t ^ (3 * (n + 1)) * airyAi t =
        ∫ t in Ioi (0 : ℝ), t ^ (3 * n + 2) * (t * airyAi t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
        rw [show 3 * (n + 1) = (3 * n + 2) + 1 by omega, pow_succ]; ring
    have hcongr2 : ∫ t in Ioi (0 : ℝ), ((3 * n + 2 : ℝ) * t ^ (3 * n + 1)) * deriv airyAi t =
        (3 * n + 2 : ℝ) * ∫ t in Ioi (0 : ℝ), t ^ (3 * n + 1) * deriv airyAi t := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hcongr1, hibp, sub_zero, zero_sub, hcongr2,
      integral_Ioi_pow_succ_mul_deriv_airyAi (3 * n), ih]
    have hfac : ((3 * (n + 1))! : ℝ) =
        (3 * n + 3 : ℝ) * (3 * n + 2 : ℝ) * (3 * n + 1 : ℝ) * ((3 * n)! : ℝ) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast; ring
    have hn1 : ((n + 1)! : ℝ) = (n + 1 : ℝ) * (n ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, hn1, pow_succ]
    have hpos : (3 : ℝ) ^ (n + 1) * (n ! : ℝ) * (n + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
    ring

/-- **Half-line `(3n + 1)`-th derivative Airy moment**: for every `n : ℕ`,
`∫ t in Ioi 0, t ^ (3 * n + 1) * deriv airyAi t = -((3 * n + 1)! / (3 ^ (n + 1) * n!))`. -/
theorem integral_Ioi_pow_three_mul_add_one_mul_deriv_airyAi (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (3 * n + 1) * deriv airyAi t =
      -(((3 * n + 1)! : ℝ) / (3 ^ (n + 1) * (n ! : ℝ))) := by
  rw [integral_Ioi_pow_succ_mul_deriv_airyAi (3 * n), integral_Ioi_pow_three_mul_airyAi n,
    Nat.factorial_succ]
  push_cast; ring

/-! ### Gauss–Airy integral, closed form, and Macdonald representation -/

/-- The three-variable Gauss–Airy integral
`GAi(x, ξ, τ) = (1 / π) * ∫ t in Ioi 0, exp (-ξ * t ^ 2) * cos (x * t + τ * t ^ 3 / 3)`. -/
def gaussAiry (x ξ τ : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ t in Ioi (0 : ℝ), Real.exp (-ξ * t ^ 2) * Real.cos (x * t + τ * t ^ 3 / 3)

/-- Unfolding formula for `Real.gaussAiry`. -/
theorem gaussAiry_def (x ξ τ : ℝ) :
    gaussAiry x ξ τ =
      (1 / Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-ξ * t ^ 2) * Real.cos (x * t + τ * t ^ 3 / 3) := (rfl)

/-- Integrability of the Gauss–Airy integrand on `(0, ∞)` whenever `ξ > 0`. -/
theorem integrableOn_gaussAiry (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (τ : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-ξ * t ^ 2) * Real.cos (x * t + τ * t ^ 3 / 3)) (Ioi 0) := by
  refine (integrable_exp_neg_mul_sq hξ).integrableOn.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

private lemma integrableOn_pow_mul_exp_neg_mul_sq_Ioi (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-ξ * t ^ 2)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_sq hξ
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : -1 < (k : ℝ))).congr_fun
    (fun t _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi

private lemma abs_gaussAiry_le (x : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (τ : ℝ) :
    |gaussAiry x ξ τ| ≤ (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), exp (-ξ * t ^ 2) := by
  rw [gaussAiry_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc |∫ t in Ioi (0 : ℝ), exp (-ξ * t ^ 2) * cos (x * t + τ * t ^ 3 / 3)|
      ≤ ∫ t in Ioi (0 : ℝ), ‖exp (-ξ * t ^ 2) * cos (x * t + τ * t ^ 3 / 3)‖ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun t : ℝ ↦ exp (-ξ * t ^ 2) * cos (x * t + τ * t ^ 3 / 3))
          (μ := volume.restrict (Ioi 0))
    _ ≤ ∫ t in Ioi (0 : ℝ), exp (-ξ * t ^ 2) := by
        refine setIntegral_mono_on (integrableOn_gaussAiry x hξ τ).norm
          (integrable_exp_neg_mul_sq hξ).integrableOn measurableSet_Ioi fun t _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)

private lemma hasDerivAt_gaussAiry (x₀ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ gaussAiry x ξ τ)
      ((1 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        -t * exp (-ξ * t ^ 2) * sin (x₀ * t + τ * t ^ 3 / 3)) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ exp (-ξ * t ^ 2) * cos (x * t + τ * t ^ 3 / 3)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -t * exp (-ξ * t ^ 2) * sin (x * t + τ * t ^ 3 / 3)
  let bound : ℝ → ℝ := fun t ↦ |t| * exp (-ξ * t ^ 2)
  have hb_int : IntegrableOn bound (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1 hξ).congr_fun
      (fun t (ht : 0 < t) ↦ by simp [bound, abs_of_pos ht]) measurableSet_Ioi
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := (univ : Set ℝ)) (F := F) (F' := F')
    (bound := bound) univ_mem
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    (integrableOn_gaussAiry x₀ hξ τ)
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable
    (Eventually.of_forall fun t y _ ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
    hb_int
    (Eventually.of_forall fun t y _ ↦ by
      dsimp only [F, F']
      have harg : HasDerivAt (fun u : ℝ ↦ u * t + τ * t ^ 3 / 3) t y := by
        simpa using ((hasDerivAt_id y).mul_const t).add_const (τ * t ^ 3 / 3)
      exact ((harg.cos).const_mul (exp (-ξ * t ^ 2))).congr_deriv (by ring))).2
  simpa only [gaussAiry_def] using hd.const_mul (1 / Real.pi)

private lemma hasDerivAt_deriv_gaussAiry (x₀ : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (τ : ℝ) :
    HasDerivAt (deriv fun x : ℝ ↦ gaussAiry x ξ τ)
      ((1 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        -(t ^ 2 * exp (-ξ * t ^ 2) * cos (x₀ * t + τ * t ^ 3 / 3))) x₀ := by
  have hderiv_eq : deriv (fun x : ℝ ↦ gaussAiry x ξ τ) =
      fun x : ℝ ↦ (1 / Real.pi) * ∫ t in Ioi (0 : ℝ),
        -t * exp (-ξ * t ^ 2) * sin (x * t + τ * t ^ 3 / 3) :=
    funext fun x ↦ (hasDerivAt_gaussAiry x hξ τ).deriv
  rw [hderiv_eq]
  let F : ℝ → ℝ → ℝ := fun x t ↦ -t * exp (-ξ * t ^ 2) * sin (x * t + τ * t ^ 3 / 3)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(t ^ 2 * exp (-ξ * t ^ 2) * cos (x * t + τ * t ^ 3 / 3))
  let bound : ℝ → ℝ := fun t ↦ t ^ 2 * exp (-ξ * t ^ 2)
  have hF_int : IntegrableOn (F x₀) (Ioi 0) := by
    refine (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1 hξ).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_pos (exp_pos _),
      pow_one]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := (univ : Set ℝ)) (F := F) (F' := F')
    (bound := bound) univ_mem
    (Eventually.of_forall fun x ↦ (by fun_prop : Continuous (F x)).aestronglyMeasurable)
    hF_int
    (by fun_prop : Continuous (F' x₀)).aestronglyMeasurable
    (Eventually.of_forall fun t y _ ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 2 hξ)
    (Eventually.of_forall fun t y _ ↦ by
      dsimp only [F, F']
      have harg : HasDerivAt (fun u : ℝ ↦ u * t + τ * t ^ 3 / 3) t y := by
        simpa using ((hasDerivAt_id y).mul_const t).add_const (τ * t ^ 3 / 3)
      exact ((harg.sin).const_mul (-t * exp (-ξ * t ^ 2))).congr_deriv (by ring))).2
  exact hd.const_mul (1 / Real.pi)

private lemma deriv_deriv_gaussAiry_eq (x : ℝ) {a : ℝ} (ha : 0 < a) :
    deriv (deriv fun y : ℝ ↦ gaussAiry y a 1) x =
      2 * a * deriv (fun y : ℝ ↦ gaussAiry y a 1) x + x * gaussAiry x a 1 := by
  let v : ℝ → ℝ := fun t ↦ exp (-a * t ^ 2) * sin (x * t + 1 * t ^ 3 / 3)
  let g1 : ℝ → ℝ := fun t ↦ t * exp (-a * t ^ 2) * sin (x * t + 1 * t ^ 3 / 3)
  let g2 : ℝ → ℝ := fun t ↦ exp (-a * t ^ 2) * cos (x * t + 1 * t ^ 3 / 3)
  let g3 : ℝ → ℝ := fun t ↦ t ^ 2 * exp (-a * t ^ 2) * cos (x * t + 1 * t ^ 3 / 3)
  let v' : ℝ → ℝ := fun t ↦ (-2 * a) * g1 t + x * g2 t + g3 t
  have hg1_int : IntegrableOn g1 (Ioi 0) := by
    refine (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1 ha).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [g1]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (exp_pos _), pow_one]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have hg2_int : IntegrableOn g2 (Ioi 0) := integrableOn_gaussAiry x ha 1
  have hg3_int : IntegrableOn g3 (Ioi 0) := by
    refine (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 2 ha).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [g3]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have hv_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt v (v' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ exp (-a * u ^ 2)) (-2 * a * t * exp (-a * t ^ 2)) t :=
      (((hasDerivAt_pow 2 t).const_mul (-a)).exp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ sin (x * u + 1 * u ^ 3 / 3))
        ((x + t ^ 2) * cos (x * t + 1 * t ^ 3 / 3)) t := by
      have ha1 : HasDerivAt (fun u : ℝ ↦ x * u) x t :=
        ((hasDerivAt_id' t).const_mul x).congr_deriv (by ring)
      have ha2 : HasDerivAt (fun u : ℝ ↦ 1 * u ^ 3 / 3) (t ^ 2) t :=
        (((hasDerivAt_pow 3 t).const_mul 1).div_const 3).congr_deriv (by ring)
      have harg : HasDerivAt (fun u : ℝ ↦ x * u + 1 * u ^ 3 / 3) (x + t ^ 2) t :=
        (ha1.add ha2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact harg.sin.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [v', g1, g2, g3]
    ring
  have hv_lim : Tendsto v atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ exp (-a * t ^ 2)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (neg_lt_zero.mpr ha))
    refine squeeze_zero_norm' ?_ hexp
    filter_upwards with t
    dsimp only [v]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hv_deriv
    (((hg1_int.const_mul (-2 * a)).add (hg2_int.const_mul x)).add hg3_int) hv_lim
  have hv0 : v 0 = 0 := by simp [v]
  rw [hv0, sub_zero] at hftc
  have heval : ∫ t in Ioi (0 : ℝ), v' t =
      -2 * a * (∫ t in Ioi (0 : ℝ), g1 t) + x * (∫ t in Ioi (0 : ℝ), g2 t) +
        ∫ t in Ioi (0 : ℝ), g3 t := by
    have hsplit : ∀ t : ℝ, v' t = (-2 * a * g1 t + x * g2 t) + g3 t := fun t ↦ by
      dsimp only [v']
    have h12 : IntegrableOn (fun t : ℝ ↦ -2 * a * g1 t + x * g2 t) (Ioi 0) :=
      (hg1_int.const_mul (-2 * a)).add (hg2_int.const_mul x)
    simp_rw [hsplit]
    rw [integral_add h12 hg3_int, integral_add (hg1_int.const_mul (-2 * a)) (hg2_int.const_mul x),
      integral_const_mul, integral_const_mul]
  rw [heval] at hftc
  have hF1 : deriv (fun y : ℝ ↦ gaussAiry y a 1) x =
      -(1 / Real.pi * ∫ t in Ioi (0 : ℝ), g1 t) := by
    rw [(hasDerivAt_gaussAiry x ha 1).deriv]
    have hg1_neg : ∫ t in Ioi (0 : ℝ), -t * exp (-a * t ^ 2) * sin (x * t + 1 * t ^ 3 / 3) =
        -∫ t in Ioi (0 : ℝ), g1 t := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [g1]; ring
    rw [hg1_neg]; ring
  have hF2 : deriv (deriv fun y : ℝ ↦ gaussAiry y a 1) x =
      -(1 / Real.pi * ∫ t in Ioi (0 : ℝ), g3 t) := by
    rw [(hasDerivAt_deriv_gaussAiry x ha 1).deriv]
    have hg3_neg : ∫ t in Ioi (0 : ℝ), -(t ^ 2 * exp (-a * t ^ 2) * cos (x * t + 1 * t ^ 3 / 3)) =
        -∫ t in Ioi (0 : ℝ), g3 t := by
      rw [← integral_neg]
    rw [hg3_neg]; ring
  rw [hF1, hF2, gaussAiry_def]
  change -(1 / Real.pi * ∫ t in Ioi (0 : ℝ), g3 t) =
      2 * a * -(1 / Real.pi * ∫ t in Ioi (0 : ℝ), g1 t) +
        x * (1 / Real.pi * ∫ t in Ioi (0 : ℝ), g2 t)
  linear_combination -(1 / Real.pi) * hftc

private lemma hasDerivAt_gaussAiry_shift (u a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun v : ℝ ↦ gaussAiry (v - a ^ 2) a 1)
      (deriv (fun y : ℝ ↦ gaussAiry y a 1) (u - a ^ 2)) u := by
  have h := (hasDerivAt_gaussAiry (u - a ^ 2) ha 1).comp u ((hasDerivAt_id u).sub_const (a ^ 2))
  rw [← (hasDerivAt_gaussAiry (u - a ^ 2) ha 1).deriv, mul_one] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_deriv_gaussAiry_shift (u a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun v : ℝ ↦ deriv (fun y : ℝ ↦ gaussAiry y a 1) (v - a ^ 2))
      (deriv (deriv fun y : ℝ ↦ gaussAiry y a 1) (u - a ^ 2)) u := by
  have h := (hasDerivAt_deriv_gaussAiry (u - a ^ 2) ha 1).comp u
    ((hasDerivAt_id u).sub_const (a ^ 2))
  rw [← (hasDerivAt_deriv_gaussAiry (u - a ^ 2) ha 1).deriv, mul_one] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

private lemma gaussAiry_eq_const_mul (x : ℝ) {a : ℝ} (ha : 0 < a) :
    gaussAiry x a 1 =
      (gaussAiry 0 a 1 / (exp (2 / 3 * a ^ 3) * airyAi (a ^ 2))) *
        (exp (a * (x + 2 / 3 * a ^ 2)) * airyAi (x + a ^ 2)) := by
  let F : ℝ → ℝ := fun y ↦ gaussAiry y a 1
  let h : ℝ → ℝ := fun u ↦ exp (-a * u) * F (u - a ^ 2)
  let h' : ℝ → ℝ := fun u ↦ exp (-a * u) * (deriv F (u - a ^ 2) - a * F (u - a ^ 2))
  have hh_deriv : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u ↦ by
    have hF := hasDerivAt_gaussAiry_shift u a ha
    have hexp : HasDerivAt (fun v : ℝ ↦ exp (-a * v)) (-a * exp (-a * u)) u :=
      (((hasDerivAt_id' u).const_mul (-a)).exp).congr_deriv (by ring)
    refine (hexp.mul hF).congr_deriv ?_
    dsimp only [h', F]; ring
  have hh'_eq : deriv h = h' := funext fun u ↦ (hh_deriv u).deriv
  have hh'_deriv : ∀ u : ℝ, HasDerivAt h' (u * h u) u := fun u ↦ by
    have hF := hasDerivAt_gaussAiry_shift u a ha
    have hF' := hasDerivAt_deriv_gaussAiry_shift u a ha
    have hexp : HasDerivAt (fun v : ℝ ↦ exp (-a * v)) (-a * exp (-a * u)) u :=
      (((hasDerivAt_id' u).const_mul (-a)).exp).congr_deriv (by ring)
    refine (hexp.mul (hF'.sub (hF.const_mul a))).congr_deriv ?_
    have hode := deriv_deriv_gaussAiry_eq (u - a ^ 2) ha
    dsimp only [h, F, Pi.sub_apply] at hode ⊢
    linear_combination exp (-a * u) * hode
  have hbasis := eq_mul_airyAi_add_mul_airyBi_of_deriv_deriv_eq
    (fun u ↦ (hh_deriv u).differentiableAt)
    (fun u ↦ by rw [hh'_eq]; exact (hh'_deriv u).differentiableAt)
    (fun u ↦ by rw [hh'_eq]; exact (hh'_deriv u).deriv)
  set c₁ : ℝ := Real.pi * (h 0 * deriv airyBi 0 - deriv h 0 * airyBi 0)
  set c₂ : ℝ := Real.pi * (airyAi 0 * deriv h 0 - deriv airyAi 0 * h 0)
  have hc₂_zero : c₂ = 0 := by
    let M : ℝ := (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), exp (-a * t ^ 2)
    have hh_lim : Tendsto h atTop (𝓝 0) := by
      have hexp : Tendsto (fun u : ℝ ↦ M * exp (-a * u)) atTop (𝓝 0) := by
        simpa using (tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul M
      refine squeeze_zero_norm' ?_ hexp
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
      dsimp only [h, F]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      calc exp (-a * u) * |gaussAiry (u - a ^ 2) a 1|
          ≤ exp (-a * u) * M := mul_le_mul_of_nonneg_left (abs_gaussAiry_le _ ha 1) (exp_pos _).le
        _ = M * exp (-a * u) := mul_comm _ _
    have hcomb_lim : Tendsto (fun u : ℝ ↦ h u - c₁ * airyAi u) atTop (𝓝 0) := by
      simpa using hh_lim.sub (tendsto_airyAi_atTop.const_mul c₁)
    have hc₂Bi_lim : Tendsto (fun u : ℝ ↦ |c₂ * airyBi u|) atTop (𝓝 0) := by
      have h_abs : Tendsto (fun u : ℝ ↦ |h u - c₁ * airyAi u|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hcomb_lim.abs
      exact h_abs.congr fun u ↦ by
        rw [show h u - c₁ * airyAi u = c₂ * airyBi u by linarith [hbasis u]]
    have hBi0 : 0 < airyBi 0 := airyBi_pos le_rfl
    have hle : |c₂| * airyBi 0 ≤ 0 := by
      refine (ge_of_tendsto hc₂Bi_lim ?_).trans_eq (by ring)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u (hu : 0 ≤ u)
      have hBi_ge : airyBi 0 ≤ airyBi u :=
        strictMonoOn_airyBi_Ici.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
      calc |c₂| * airyBi 0 ≤ |c₂| * airyBi u := mul_le_mul_of_nonneg_left hBi_ge (abs_nonneg c₂)
        _ = |c₂ * airyBi u| := by rw [abs_mul c₂ (airyBi u), abs_of_pos (airyBi_pos hu)]
    exact abs_nonpos_iff.mp ((le_div_iff₀ hBi0).mpr (by simpa using hle) |>.trans_eq (zero_div _))
  have hh_eq : ∀ u : ℝ, h u = c₁ * airyAi u := fun u ↦ by
    have hb := hbasis u; rw [hc₂_zero, zero_mul, add_zero] at hb; exact hb
  have hF_eq : ∀ y : ℝ, F y = (c₁ * exp (a ^ 3 / 3)) * (exp (a * (y + 2 / 3 * a ^ 2)) *
      airyAi (y + a ^ 2)) := fun y ↦ by
    have hy := hh_eq (y + a ^ 2)
    dsimp only [h] at hy
    rw [add_sub_cancel_right] at hy
    have hmul := congrArg (· * exp (a * (y + a ^ 2))) hy
    rw [mul_assoc, mul_comm (F y) (exp (a * (y + a ^ 2))), ← mul_assoc, ← exp_add,
      show -a * (y + a ^ 2) + a * (y + a ^ 2) = 0 by ring, exp_zero, one_mul] at hmul
    rw [hmul, show a * (y + a ^ 2) = a ^ 3 / 3 + a * (y + 2 / 3 * a ^ 2) by ring, exp_add]
    ring
  have h0 := hF_eq 0
  have he_pos : 0 < exp (2 / 3 * a ^ 3) * airyAi (a ^ 2) :=
    mul_pos (exp_pos _) (airyAi_pos_of_nonneg (sq_nonneg a))
  simp only [zero_add, show a * (2 / 3 * a ^ 2) = 2 / 3 * a ^ 3 by ring] at h0
  have hc_eq : c₁ * exp (a ^ 3 / 3) = F 0 / (exp (2 / 3 * a ^ 3) * airyAi (a ^ 2)) := by
    rw [h0, mul_div_cancel_right₀ _ he_pos.ne']
  rw [← hc_eq]
  exact hF_eq x

private lemma hasDerivAt_gaussAiry_zero_param {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun b : ℝ ↦ gaussAiry 0 b 1)
      (deriv (deriv fun x : ℝ ↦ gaussAiry x a 1) 0) a := by
  let F : ℝ → ℝ → ℝ := fun b t ↦ exp (-b * t ^ 2) * cos (0 * t + 1 * t ^ 3 / 3)
  let F' : ℝ → ℝ → ℝ := fun b t ↦ -(t ^ 2 * exp (-b * t ^ 2) * cos (0 * t + 1 * t ^ 3 / 3))
  let bound : ℝ → ℝ := fun t ↦ t ^ 2 * exp (-(a / 2) * t ^ 2)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (a / 2)) (F := F) (F' := F')
    (bound := bound) (Ioi_mem_nhds (half_lt_self ha))
    (Eventually.of_forall fun b ↦ (by fun_prop : Continuous (F b)).aestronglyMeasurable)
    (integrableOn_gaussAiry 0 ha 1)
    (by fun_prop : Continuous (F' a)).aestronglyMeasurable
    (Eventually.of_forall fun t b (hb : a / 2 < b) ↦ by
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t),
        abs_of_pos (exp_pos _)]
      have hexp : exp (-b * t ^ 2) ≤ exp (-(a / 2) * t ^ 2) :=
        exp_le_exp.mpr (by nlinarith [sq_nonneg t])
      calc t ^ 2 * exp (-b * t ^ 2) * |cos (0 * t + 1 * t ^ 3 / 3)|
          ≤ t ^ 2 * exp (-b * t ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
        _ ≤ t ^ 2 * exp (-(a / 2) * t ^ 2) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hexp (sq_nonneg t))
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 2 (half_pos ha))
    (Eventually.of_forall fun t b _ ↦ by
      dsimp only [F, F']
      have hexp : HasDerivAt (fun c : ℝ ↦ exp (-c * t ^ 2)) (-(t ^ 2) * exp (-b * t ^ 2)) b :=
        (((hasDerivAt_id' b).neg.mul_const (t ^ 2)).exp).congr_deriv
          (by dsimp only [Pi.neg_apply]; ring)
      exact (hexp.mul_const (cos (0 * t + 1 * t ^ 3 / 3))).congr_deriv (by ring))).2
  have heq : (1 / Real.pi) * ∫ t in Ioi (0 : ℝ), F' a t =
      deriv (deriv fun x : ℝ ↦ gaussAiry x a 1) 0 := by
    rw [(hasDerivAt_deriv_gaussAiry 0 ha 1).deriv]
  simpa only [gaussAiry_def, heq] using hd.const_mul (1 / Real.pi)

private lemma gaussAiry_zero_ratio_const {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gaussAiry 0 a 1 / (exp (2 / 3 * a ^ 3) * airyAi (a ^ 2)) =
      gaussAiry 0 b 1 / (exp (2 / 3 * b ^ 3) * airyAi (b ^ 2)) := by
  let e : ℝ → ℝ := fun c ↦ exp (2 / 3 * c ^ 3) * airyAi (c ^ 2)
  let q : ℝ → ℝ := fun c ↦ gaussAiry 0 c 1 / e c
  have he_pos : ∀ c > 0, 0 < e c := fun c _ ↦
    mul_pos (exp_pos _) (airyAi_pos_of_nonneg (sq_nonneg c))
  have hconst : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt q 0 c := fun c (hc : 0 < c) ↦ by
    have he_deriv : HasDerivAt e
        (exp (2 / 3 * c ^ 3) * (2 * c ^ 2 * airyAi (c ^ 2) + 2 * c * deriv airyAi (c ^ 2))) c := by
      have h1 : HasDerivAt (fun u : ℝ ↦ exp (2 / 3 * u ^ 3))
          (2 * c ^ 2 * exp (2 / 3 * c ^ 3)) c :=
        ((((hasDerivAt_pow 3 c).const_mul (2 / 3)).exp).congr_deriv (by ring))
      have h2 : HasDerivAt (fun u : ℝ ↦ airyAi (u ^ 2)) (2 * c * deriv airyAi (c ^ 2)) c :=
        (((differentiable_airyAi (c ^ 2)).hasDerivAt.comp c
          (hasDerivAt_pow 2 c)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hF_deriv1 : deriv (fun x : ℝ ↦ gaussAiry x c 1) 0 =
        q c * (exp (2 / 3 * c ^ 3) * (c * airyAi (c ^ 2) + deriv airyAi (c ^ 2))) := by
      have hfun : (fun x : ℝ ↦ gaussAiry x c 1) = fun x : ℝ ↦
          q c * (exp (c * (x + 2 / 3 * c ^ 2)) * airyAi (x + c ^ 2)) :=
        funext fun x ↦ gaussAiry_eq_const_mul x hc
      have hE : HasDerivAt (fun x : ℝ ↦ exp (c * (x + 2 / 3 * c ^ 2)) * airyAi (x + c ^ 2))
          (exp (2 / 3 * c ^ 3) * (c * airyAi (c ^ 2) + deriv airyAi (c ^ 2))) 0 := by
        have h1 : HasDerivAt (fun x : ℝ ↦ exp (c * (x + 2 / 3 * c ^ 2)))
            (c * exp (2 / 3 * c ^ 3)) 0 := by
          refine ((((hasDerivAt_id (0 : ℝ)).add_const (2 / 3 * c ^ 2)).const_mul c).exp).congr_deriv
            ?_
          simp only [id_eq, zero_add]
          rw [show c * (2 / 3 * c ^ 2) = 2 / 3 * c ^ 3 by ring]
          ring
        have h2 : HasDerivAt (fun x : ℝ ↦ airyAi (x + c ^ 2)) (deriv airyAi (c ^ 2)) 0 :=
          ((differentiable_airyAi (0 + c ^ 2)).hasDerivAt.comp 0
            ((hasDerivAt_id (0 : ℝ)).add_const (c ^ 2))).congr_of_eventuallyEq
              (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
        refine (h1.mul h2).congr_deriv ?_
        simp only [zero_add, show c * (2 / 3 * c ^ 2) = 2 / 3 * c ^ 3 by ring]
        ring
      rw [hfun]
      exact (hE.const_mul (q c)).deriv
    have hF_deriv2 : deriv (deriv fun x : ℝ ↦ gaussAiry x c 1) 0 =
        q c * (exp (2 / 3 * c ^ 3) * (2 * c ^ 2 * airyAi (c ^ 2) + 2 * c * deriv airyAi (c ^ 2))) :=
      by rw [deriv_deriv_gaussAiry_eq 0 hc, zero_mul, add_zero, hF_deriv1]; ring
    have hq_deriv := (hasDerivAt_gaussAiry_zero_param hc).div he_deriv (he_pos c hc).ne'
    refine hq_deriv.congr_deriv ?_
    rw [hF_deriv2]
    dsimp only [q, e]
    field_simp [(airyAi_pos_of_nonneg (sq_nonneg c)).ne', (exp_pos (2 / 3 * c ^ 3)).ne']
    ring
  exact (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun c hc ↦ (hconst c hc).differentiableAt.differentiableWithinAt)
    (fun c hc ↦ (hconst c hc).deriv) (mem_Ioi.mpr ha) (mem_Ioi.mpr hb)

private lemma tendsto_sqrt_mul_gaussAiry_zero :
    Tendsto (fun a : ℝ ↦ Real.sqrt a * gaussAiry 0 a 1) atTop
      (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  have hbound_int : Integrable (fun u : ℝ ↦ exp (-u ^ 2)) (volume.restrict (Ioi 0)) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun _ _ ↦ by dsimp only; simp) measurableSet_Ioi
  have hlim_int : Tendsto
      (fun a : ℝ ↦ ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) * cos (((Real.sqrt a)⁻¹ * u) ^ 3 / 3))
      atTop (𝓝 (∫ u in Ioi (0 : ℝ), exp (-u ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ exp (-u ^ 2))
      (Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable) ?_
      hbound_int ?_
    · refine Eventually.of_forall fun _ ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hsq : Tendsto (fun a : ℝ ↦ (Real.sqrt a)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num) |>.congr fun a ↦
          (Real.sqrt_eq_rpow a).symm)
      have harg : Tendsto (fun a : ℝ ↦ ((Real.sqrt a)⁻¹ * u) ^ 3 / 3) atTop (𝓝 0) := by
        simpa using ((hsq.mul_const u).pow 3).div_const 3
      simpa [cos_zero, mul_one] using (Real.continuous_cos.tendsto 0).comp harg |>.const_mul
        (exp (-u ^ 2))
  have hgauss : ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi 1
  rw [hgauss] at hlim_int
  have hlim : Tendsto
      (fun a : ℝ ↦ (1 / Real.pi) *
        ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) * cos (((Real.sqrt a)⁻¹ * u) ^ 3 / 3))
      atTop (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
    have hmul := hlim_int.const_mul (1 / Real.pi)
    have heq : 1 / Real.pi * (Real.sqrt Real.pi / 2) = 1 / (2 * Real.sqrt Real.pi) := by
      have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hspi]; rw [Real.sq_sqrt Real.pi_pos.le]
    rwa [heq] at hmul
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a (ha : 0 < a)
  have hinv_pos : 0 < (Real.sqrt a)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ha)
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ exp (-a * t ^ 2) * cos (0 * t + 1 * t ^ 3 / 3)) 0 hinv_pos
  rw [mul_zero, smul_eq_mul, inv_inv] at hsub
  have hcongr : ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) * cos (((Real.sqrt a)⁻¹ * u) ^ 3 / 3) =
      ∫ u in Ioi (0 : ℝ),
        exp (-a * ((Real.sqrt a)⁻¹ * u) ^ 2) * cos (0 * ((Real.sqrt a)⁻¹ * u) +
          1 * ((Real.sqrt a)⁻¹ * u) ^ 3 / 3) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have ha_sq : -a * ((Real.sqrt a)⁻¹ * u) ^ 2 = -u ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt ha.le]
      field_simp [ha.ne']
    rw [ha_sq, zero_mul, zero_add, one_mul]
  rw [hcongr, hsub, gaussAiry_def]
  ring

private lemma tendsto_sqrt_mul_exp_mul_airyAi_sq :
    Tendsto (fun a : ℝ ↦ Real.sqrt a * (exp (2 / 3 * a ^ 3) * airyAi (a ^ 2))) atTop
      (𝓝 (1 / (2 * Real.sqrt Real.pi))) := by
  have hK := (tendsto_sqrt_mul_exp_mul_besselK (1 / 3)).comp
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3))
  have hdiv := hK.div_const (2 * Real.sqrt Real.pi)
  have hlim : (1 : ℝ) / (2 * Real.sqrt Real.pi) = 1 / (2 * Real.sqrt Real.pi) := rfl
  rw [hlim] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a (ha : 0 < a)
  dsimp only [Function.comp_apply]
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hpow3 : (a ^ 2) ^ (3 / 2 : ℝ) = a ^ 3 := by
    rw [← rpow_natCast a 2, ← rpow_mul ha.le,
      show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast]
  have hsq : Real.sqrt (2 * (2 / 3 * a ^ 3) / Real.pi) =
      2 * Real.sqrt Real.pi * (Real.sqrt a * (1 / Real.pi * Real.sqrt (a ^ 2 / 3))) := by
    have h1 : Real.sqrt (a ^ 2 / 3) = a / Real.sqrt 3 := by
      rw [Real.sqrt_div ha2.le, Real.sqrt_sq ha.le]
    have h2 : Real.sqrt (2 * (2 / 3 * a ^ 3) / Real.pi) =
        2 * a * Real.sqrt a / (Real.sqrt 3 * Real.sqrt Real.pi) := by
      rw [show 2 * (2 / 3 * a ^ 3) / Real.pi = (4 * a ^ 2 / (3 * Real.pi)) * a by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
        show 4 * a ^ 2 = (2 * a) ^ 2 by ring, Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by norm_num)]
      ring
    rw [h1, h2]
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hsq3, hspi]
    rw [Real.sq_sqrt Real.pi_pos.le]
  rw [airyAi_eq_besselK ha2, hpow3, hsq]
  have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hspi]

/-- **Gauss–Airy closed form**: for every `x : ℝ` and `a > 0`,
`gaussAiry x a 1 = exp (a * (x + 2 / 3 * a ^ 2)) * airyAi (x + a ^ 2)`. -/
theorem gaussAiry_eq_exp_mul_airyAi (x : ℝ) {a : ℝ} (ha : 0 < a) :
    gaussAiry x a 1 = Real.exp (a * (x + 2 / 3 * a ^ 2)) * airyAi (x + a ^ 2) := by
  let C : ℝ := gaussAiry 0 a 1 / (exp (2 / 3 * a ^ 3) * airyAi (a ^ 2))
  have hC_lim : Tendsto (fun _ : ℝ ↦ C) atTop (𝓝 1) := by
    have hdiv := tendsto_sqrt_mul_gaussAiry_zero.div tendsto_sqrt_mul_exp_mul_airyAi_sq
      (by positivity : (1 / (2 * Real.sqrt Real.pi)) ≠ 0)
    rw [div_self (by positivity)] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b (hb : 0 < b)
    have hsq_ne : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have he_ne : exp (2 / 3 * b ^ 3) * airyAi (b ^ 2) ≠ 0 :=
      (mul_pos (exp_pos _) (airyAi_pos_of_nonneg (sq_nonneg b))).ne'
    dsimp only [C, Pi.div_apply]
    rw [gaussAiry_zero_ratio_const ha hb]
    field_simp [hsq_ne, he_ne]
  have hC1 : C = 1 := tendsto_nhds_unique tendsto_const_nhds hC_lim
  have hmain := gaussAiry_eq_const_mul x ha
  change gaussAiry x a 1 = C * (exp (a * (x + 2 / 3 * a ^ 2)) * airyAi (x + a ^ 2)) at hmain
  rwa [hC1, one_mul] at hmain

/-- **Macdonald `K_{1/3}` closed form for `Real.gaussAiry`** on `(-a ^ 2, ∞)`: for `a > 0` and
`-a ^ 2 < x`,
`gaussAiry x a 1 = exp (a * (x + 2 / 3 * a ^ 2)) / (π * √3) * √(x + a ^ 2) *
  besselK (1 / 3) (2 / 3 * (x + a ^ 2) ^ (3 / 2))`. -/
theorem gaussAiry_eq_besselK {x a : ℝ} (ha : 0 < a) (hx : -a ^ 2 < x) :
    gaussAiry x a 1 =
      Real.exp (a * (x + 2 / 3 * a ^ 2)) / (Real.pi * Real.sqrt 3) * Real.sqrt (x + a ^ 2) *
        besselK (1 / 3) (2 / 3 * (x + a ^ 2) ^ (3 / 2 : ℝ)) := by
  have hx0 : 0 < x + a ^ 2 := by linarith
  rw [gaussAiry_eq_exp_mul_airyAi x ha, airyAi_eq_besselK hx0, Real.sqrt_div hx0.le]
  ring

/-! ### Normalization of `gaussAiry` and bilateral Airy Laplace transform -/

/-- For every `a > 0`, `x ↦ gaussAiry x a 1` is integrable on `ℝ`. -/
theorem integrable_gaussAiry {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ gaussAiry x a 1) := by
  have hrew : (fun x : ℝ ↦ gaussAiry x a 1) =
      fun x : ℝ ↦ exp (-a ^ 3 / 3) * (exp (a * (x + a ^ 2)) * airyAi (x + a ^ 2)) := by
    ext x
    rw [gaussAiry_eq_exp_mul_airyAi x ha, ← mul_assoc, ← exp_add]
    congr 2; ring
  rw [hrew]
  exact ((integrable_exp_mul_airyAi ha).comp_add_right (a ^ 2)).const_mul _

private lemma integral_cos_mul_exp_neg_mul_sq_local {A b : ℝ} (hA : 0 < A) :
    ∫ x : ℝ, cos (b * x) * exp (-A * x ^ 2) =
      Real.sqrt (Real.pi / A) * exp (-(b ^ 2) / (4 * A)) := by
  let f : ℝ → ℂ := fun x ↦
    Complex.exp (Complex.I * (b : ℂ) * (x : ℂ)) * Complex.exp (-(A : ℂ) * (x : ℂ) ^ 2)
  have hfg := fourierIntegral_gaussian (b := (A : ℂ)) (by simpa using hA) (b : ℂ)
  have hint : Integrable f volume := by
    refine (integrable_exp_neg_mul_sq hA).mono'
      (by fun_prop : Continuous f).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
      show (Complex.I * (b : ℂ) * (x : ℂ)).re = 0 by simp [mul_assoc],
      show (-(A : ℂ) * (x : ℂ) ^ 2).re = -A * x ^ 2 by norm_cast, exp_zero, one_mul]
  have hre_lhs : (∫ x : ℝ, f x).re = ∫ x : ℝ, cos (b * x) * exp (-A * x ^ 2) := by
    rw [show (∫ x : ℝ, f x).re = Complex.reCLM (∫ x : ℝ, f x) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (f x).re = _
    dsimp only [f]
    rw [show Complex.I * (b : ℂ) * (x : ℂ) = ((b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(A : ℂ) * (x : ℂ) ^ 2 = ((-A * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hre_rhs : (((Real.pi : ℂ) / (A : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(b : ℂ) ^ 2 / (4 * (A : ℂ)))).re =
      Real.sqrt (Real.pi / A) * exp (-(b ^ 2) / (4 * A)) := by
    have hpow : ((Real.pi : ℂ) / (A : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / A) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hA.le), Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-(b : ℂ) ^ 2 / (4 * (A : ℂ))) =
        ((exp (-(b ^ 2) / (4 * A)) : ℝ) : ℂ) := by
      rw [show -(b : ℂ) ^ 2 / (4 * (A : ℂ)) = ((-(b ^ 2) / (4 * A) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hre_lhs, hfg, hre_rhs]

private lemma integral_sin_mul_exp_neg_mul_sq_eq_zero {A b : ℝ} :
    ∫ x : ℝ, sin (b * x) * exp (-A * x ^ 2) = 0 := by
  have hodd := integral_neg_eq_self (fun x : ℝ ↦ sin (b * x) * exp (-A * x ^ 2)) volume
  have hneg : (fun x : ℝ ↦ sin (b * -x) * exp (-A * (-x) ^ 2)) =
      fun x : ℝ ↦ -(sin (b * x) * exp (-A * x ^ 2)) := by
    ext x; rw [mul_neg, sin_neg, neg_sq]; ring
  rw [hneg, integral_neg] at hodd
  linarith

private lemma integral_exp_neg_sq_mul_gaussAiry {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∫ x : ℝ, exp (-ε * x ^ 2) * gaussAiry x a 1 =
      (2 / Real.sqrt Real.pi) *
        ∫ u in Ioi (0 : ℝ), exp (-(4 * a * ε + 1) * u ^ 2) * cos ((2 * Real.sqrt ε * u) ^ 3 / 3)
      := by
  let H : ℝ → ℝ → ℝ := fun x t ↦ exp (-ε * x ^ 2) * (exp (-a * t ^ 2) * cos (x * t + t ^ 3 / 3))
  have hH_int : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Ioi 0))) := by
    have hprod : Integrable (fun p : ℝ × ℝ ↦ exp (-ε * p.1 ^ 2) * exp (-a * p.2 ^ 2))
        (volume.prod (volume.restrict (Ioi 0))) :=
      (integrable_exp_neg_mul_sq hε).mul_prod (integrable_exp_neg_mul_sq ha).integrableOn
    refine hprod.mono' (by fun_prop : Continuous (Function.uncurry H)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    rcases p with ⟨x, t⟩
    dsimp only [Function.uncurry_apply_pair, H]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]
    calc exp (-ε * x ^ 2) * (exp (-a * t ^ 2) * |cos (x * t + t ^ 3 / 3)|)
        ≤ exp (-ε * x ^ 2) * (exp (-a * t ^ 2) * 1) := by gcongr; exact abs_cos_le_one _
      _ = exp (-ε * x ^ 2) * exp (-a * t ^ 2) := by ring
  have hswap := integral_integral_swap hH_int
  have hlhs : (∫ x : ℝ, ∫ t in Ioi (0 : ℝ), H x t) =
      Real.pi * ∫ x : ℝ, exp (-ε * x ^ 2) * gaussAiry x a 1 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [H]
    rw [integral_const_mul, gaussAiry_def]
    have heq : ∫ t in Ioi (0 : ℝ), exp (-a * t ^ 2) * cos (x * t + t ^ 3 / 3) =
        ∫ t in Ioi (0 : ℝ), exp (-a * t ^ 2) * cos (x * t + 1 * t ^ 3 / 3) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [one_mul]
    rw [heq]
    field_simp [Real.pi_ne_zero]
  have hrhs_inner (t : ℝ) : ∫ x : ℝ, H x t =
      Real.sqrt (Real.pi / ε) * (exp (-(a + 1 / (4 * ε)) * t ^ 2) * cos (t ^ 3 / 3)) := by
    have hc_int : Integrable (fun x : ℝ ↦ cos (t * x) * exp (-ε * x ^ 2)) :=
      (integrable_exp_neg_mul_sq hε).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _))
    have hs_int : Integrable (fun x : ℝ ↦ sin (t * x) * exp (-ε * x ^ 2)) :=
      (integrable_exp_neg_mul_sq hε).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one _))
    have hcongr : (fun x : ℝ ↦ H x t) = fun x ↦
        (exp (-a * t ^ 2) * cos (t ^ 3 / 3)) * (cos (t * x) * exp (-ε * x ^ 2)) -
          (exp (-a * t ^ 2) * sin (t ^ 3 / 3)) * (sin (t * x) * exp (-ε * x ^ 2)) := by
      ext x; dsimp only [H]
      rw [show x * t + t ^ 3 / 3 = t ^ 3 / 3 + t * x by ring, cos_add]
      ring
    rw [hcongr, integral_sub (hc_int.const_mul _) (hs_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_cos_mul_exp_neg_mul_sq_local hε,
      integral_sin_mul_exp_neg_mul_sq_eq_zero, mul_zero, sub_zero]
    rw [show (exp (-a * t ^ 2) * cos (t ^ 3 / 3)) *
        (Real.sqrt (Real.pi / ε) * exp (-(t ^ 2) / (4 * ε))) =
        Real.sqrt (Real.pi / ε) *
          ((exp (-a * t ^ 2) * exp (-(t ^ 2) / (4 * ε))) * cos (t ^ 3 / 3)) by ring,
      ← exp_add]
    congr 3; ring
  have hrhs : (∫ t in Ioi (0 : ℝ), ∫ x : ℝ, H x t) =
      Real.sqrt (Real.pi / ε) *
        ∫ t in Ioi (0 : ℝ), exp (-(a + 1 / (4 * ε)) * t ^ 2) * cos (t ^ 3 / 3) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hrhs_inner t
  have h2sq : 0 < 2 * Real.sqrt ε := by positivity
  have hsub := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ exp (-(a + 1 / (4 * ε)) * t ^ 2) * cos (t ^ 3 / 3)) 0 h2sq
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr2 : ∫ u in Ioi (0 : ℝ),
      exp (-(a + 1 / (4 * ε)) * (2 * Real.sqrt ε * u) ^ 2) *
        cos ((2 * Real.sqrt ε * u) ^ 3 / 3) =
      ∫ u in Ioi (0 : ℝ),
        exp (-(4 * a * ε + 1) * u ^ 2) * cos ((2 * Real.sqrt ε * u) ^ 3 / 3) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have h1 : -(a + 1 / (4 * ε)) * (2 * Real.sqrt ε * u) ^ 2 = -(4 * a * ε + 1) * u ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']; ring
    rw [h1]
  rw [hcongr2] at hsub
  have hint_t : ∫ t in Ioi (0 : ℝ), exp (-(a + 1 / (4 * ε)) * t ^ 2) * cos (t ^ 3 / 3) =
      2 * Real.sqrt ε *
        ∫ u in Ioi (0 : ℝ), exp (-(4 * a * ε + 1) * u ^ 2) * cos ((2 * Real.sqrt ε * u) ^ 3 / 3)
      := by rw [hsub, ← mul_assoc, mul_inv_cancel₀ h2sq.ne', one_mul]
  rw [hlhs, hrhs, hint_t] at hswap
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hsε_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hpref : Real.sqrt (Real.pi / ε) * (2 * Real.sqrt ε) / Real.pi = 2 / Real.sqrt Real.pi := by
    rw [Real.sqrt_div Real.pi_pos.le]; field_simp [hpi_ne, hspi_ne, hsε_ne]
    rw [Real.sq_sqrt Real.pi_pos.le]
  rw [← hpref, div_mul_eq_mul_div, eq_div_iff hpi_ne, mul_comm _ Real.pi, hswap]
  ring

/-- **Normalization of the Gauss–Airy kernel**: for every `a > 0`,
`∫ x : ℝ, gaussAiry x a 1 = 1`. -/
theorem integral_gaussAiry {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, gaussAiry x a 1 = 1 := by
  have hlim1 : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, exp (-ε * x ^ 2) * gaussAiry x a 1)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, gaussAiry x a 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ ↦ |gaussAiry x a 1|)
      (Eventually.of_forall fun _ ↦ (by
        have hc : Continuous (fun x : ℝ ↦ gaussAiry x a 1) := by
          rw [show (fun x : ℝ ↦ gaussAiry x a 1) = fun x ↦
            exp (a * (x + 2 / 3 * a ^ 2)) * airyAi (x + a ^ 2) from
            funext fun x ↦ gaussAiry_eq_exp_mul_airyAi x ha]
          fun_prop
        exact ((continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul hc)
          |>.aestronglyMeasurable))
      ?_ (integrable_gaussAiry ha).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    · filter_upwards with x
      have h0 : exp (-(0 : ℝ) * x ^ 2) * gaussAiry x a 1 = gaussAiry x a 1 := by simp
      exact h0 ▸ ((continuous_exp.comp (continuous_id.neg.mul_const (x ^ 2))).mul_const
        (gaussAiry x a 1)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hbound_int : Integrable (fun u : ℝ ↦ exp (-u ^ 2)) (volume.restrict (Ioi 0)) :=
    (integrable_exp_neg_mul_sq one_pos).integrableOn.congr_fun
      (fun _ _ ↦ by dsimp only; simp) measurableSet_Ioi
  have hlim2 : Tendsto
      (fun ε : ℝ ↦ (2 / Real.sqrt Real.pi) *
        ∫ u in Ioi (0 : ℝ), exp (-(4 * a * ε + 1) * u ^ 2) * cos ((2 * Real.sqrt ε * u) ^ 3 / 3))
      (𝓝[>] 0) (𝓝 1) := by
    have hint_lim : Tendsto
        (fun ε : ℝ ↦
          ∫ u in Ioi (0 : ℝ), exp (-(4 * a * ε + 1) * u ^ 2) * cos ((2 * Real.sqrt ε * u) ^ 3 / 3))
        (𝓝[>] 0) (𝓝 (∫ u in Ioi (0 : ℝ), exp (-u ^ 2))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ exp (-u ^ 2))
        (Eventually.of_forall fun _ ↦ (by fun_prop : Continuous _).aestronglyMeasurable)
        ?_ hbound_int ?_
      · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        have hexp : exp (-(4 * a * ε + 1) * u ^ 2) ≤ exp (-u ^ 2) :=
          exp_le_exp.mpr (by nlinarith [sq_nonneg u, mul_pos ha hε])
        exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans hexp
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        have hcont : Continuous fun ε : ℝ ↦
            exp (-(4 * a * ε + 1) * u ^ 2) * cos ((2 * Real.sqrt ε * u) ^ 3 / 3) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hgauss : ∫ u in Ioi (0 : ℝ), exp (-u ^ 2) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi 1
    rw [hgauss] at hint_lim
    have hmul := hint_lim.const_mul (2 / Real.sqrt Real.pi)
    have hspi : Real.sqrt Real.pi ≠ 0 := by positivity
    rw [show 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 by field_simp [hspi]] at hmul
    exact hmul
  have hlim2' : Tendsto (fun ε : ℝ ↦ ∫ x : ℝ, exp (-ε * x ^ 2) * gaussAiry x a 1)
      (𝓝[>] 0) (𝓝 1) := by
    refine hlim2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (integral_exp_neg_sq_mul_gaussAiry ha hε).symm
  exact tendsto_nhds_unique hlim1 hlim2'

/-- **Bilateral Airy Laplace transform**: for every `α > 0`,
`∫ t : ℝ, exp (α * t) * airyAi t = exp (α ^ 3 / 3)`. -/
theorem integral_exp_mul_airyAi {α : ℝ} (hα : 0 < α) :
    ∫ t : ℝ, Real.exp (α * t) * airyAi t = Real.exp (α ^ 3 / 3) := by
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun t : ℝ ↦ exp (α * t) * airyAi t) (α ^ 2)
  have hga : ∫ x : ℝ, gaussAiry x α 1 =
      exp (-α ^ 3 / 3) * ∫ x : ℝ, exp (α * (x + α ^ 2)) * airyAi (x + α ^ 2) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [gaussAiry_eq_exp_mul_airyAi x hα, ← mul_assoc, ← exp_add]
    congr 2; ring
  rw [integral_gaussAiry hα, hshift] at hga
  have hmul := congrArg (exp (α ^ 3 / 3) * ·) hga
  rw [mul_one, ← mul_assoc, ← exp_add, show α ^ 3 / 3 + -α ^ 3 / 3 = 0 by ring, exp_zero,
    one_mul] at hmul
  exact hmul.symm

end Real

end
