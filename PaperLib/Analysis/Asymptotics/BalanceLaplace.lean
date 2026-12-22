module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Two-Component Balancing Integrals and Second-Order Perturbation Asymptotics

Exact closed-form evaluations, logarithmic moments, second-order perturbation expansions, and
small-scale Laplace/Gaussian balancing limits for two-component balancing integrals:

1. **Balancing integral** $I(k) = \int_0^\infty (1 + y^{(k+1)/k})^{-1}\,\mathrm{d}y$:
   exponential substitution $y = \mathrm{e}^w$, Beta-reflection closed form
   $I(k) = \frac{k}{k+1}\frac{\pi}{\sin(\pi k / (k+1))}$ for $k > 0$, $I(1) = \pi / 2$,
   $I'(1) = \pi / 4$, and quadratic Taylor remainder $I(k) - \pi/2 - (\pi/4)(k-1) = O((k-1)^2)$
   as $k \to 1$.
2. **Quadratic logarithmic moment**
   $J(k) = \int_0^\infty (\log y)^2 (1 + y^{(k+1)/k})^{-1}\,\mathrm{d}y$: integrability for
   $k > 0$ and $J(1) = \pi^3 / 8$ via differentiation of Euler's Beta reflection formula at $s = 1$.
3. **Second-order perturbation coefficient**
   $C(k_1, k_2) = \frac{1}{2}\int_0^\infty (\log y)^2 (1 + k_2^{-2} y^{(k_1+1)/k_1})
   (1 + y^{(k_1+1)/k_1})^{-2}\,\mathrm{d}y$: $C(k_1, 1) = \frac{1}{2} J(k_1)$ and inversion
   symmetry $y \mapsto y^{-1}$ giving $C(1, k_2) = \frac{1 + k_2^{-2}}{4}\cdot\frac{\pi^3}{8}$.
4. **Two-component Gaussian and Laplace balancing limits on $[0, d]$**: $\sigma \to 0^+$
   convergence of rescaled reciprocal mixture integrals on $[0, d]$ to $I(k)$.

## Main declarations

- `Asymptotics.balanceIntegral`, `Asymptotics.balanceIntegral_def`,
  `Asymptotics.balanceIntegral_eq_integral_exp`,
  `Asymptotics.balanceIntegral_eq_integral_exp_div`,
  `Asymptotics.balanceIntegral_eq_pi_mul_div_sin`, `Asymptotics.balanceIntegral_pos`,
  `Asymptotics.balanceIntegral_one`, `Asymptotics.hasDerivAt_balanceIntegral_one`,
  `Asymptotics.deriv_balanceIntegral_one`, `Asymptotics.isBigO_balanceIntegral_sub_linear_one`.
- `Asymptotics.balanceLogSqIntegral`, `Asymptotics.balanceLogSqIntegral_def`,
  `Asymptotics.integrableOn_balanceLogSqIntegral`, `Asymptotics.balanceLogSqIntegral_one`.
- `Asymptotics.balancePerturbCoeff`, `Asymptotics.balancePerturbCoeff_def`,
  `Asymptotics.balancePerturbCoeff_eq_integral_exp`,
  `Asymptotics.balancePerturbCoeff_one_right`, `Asymptotics.balancePerturbCoeff_one_left`.
- `Asymptotics.tendsto_twoSidedGaussianBalance`, `Asymptotics.tendsto_twoSidedLaplaceBalance`.

## References

* Wuchen Li, Jiaxi Zhao, *Scaling Limits of the Wasserstein information matrix on Gaussian
  Mixture Models*, arXiv:2309.12997 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Asymptotics

/-! ### 1. The Two-Component Balancing Integral -/

section BalanceIntegral

/-- The two-component balancing integral $\int_0^\infty (1 + y^{(k+1)/k})^{-1}\,\mathrm{d}y$
for exponent ratio $k \in \mathbb{R}$. -/
noncomputable def balanceIntegral (k : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), (1 + y ^ ((k + 1) / k))⁻¹

/-- Definitional equation for `Asymptotics.balanceIntegral`. -/
theorem balanceIntegral_def (k : ℝ) :
    balanceIntegral k = ∫ y in Set.Ioi (0 : ℝ), (1 + y ^ ((k + 1) / k))⁻¹ := by
  rfl

private lemma not_integrable_of_half_le_on_Ici {f : ℝ → ℝ} (M : ℝ)
    (hf : ∀ u ∈ Set.Ici M, (2 : ℝ)⁻¹ ≤ f u) : ¬ Integrable f volume := by
  have hconst : ¬ IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)⁻¹) (Set.Ici M) := by
    rw [integrableOn_const_iff]; norm_num
  refine fun h ↦ hconst (h.integrableOn.mono' measurable_const.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
  rw [Real.norm_of_nonneg (by positivity)]; exact hf u hu

private lemma balanceIntegral_zero : balanceIntegral 0 = 0 := by
  have hconst : ¬ IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)⁻¹) (Set.Ioi 0) := by
    rw [integrableOn_const_iff]; norm_num
  exact (balanceIntegral_def 0).symm ▸ integral_undef fun h ↦
    hconst (IntegrableOn.congr_fun h (fun _ _ ↦ by norm_num) measurableSet_Ioi)

/-- Exponential substitution $y = \mathrm{e}^w$ expressing `Asymptotics.balanceIntegral` as a
whole-line integral $\int_{\mathbb{R}} (\mathrm{e}^{-w} + \mathrm{e}^{w/k})^{-1}\,\mathrm{d}w$. -/
theorem balanceIntegral_eq_integral_exp (k : ℝ) :
    balanceIntegral k = ∫ w : ℝ, (Real.exp (-w) + Real.exp (w / k))⁻¹ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [balanceIntegral_zero, integral_undef (not_integrable_of_half_le_on_Ici 0 fun w hw ↦ by
      simp only [div_zero, Real.exp_zero]
      exact inv_anti₀ (by positivity)
        (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)]))]
  · rw [balanceIntegral_def,
      ← MeasureTheory.integral_comp_exp (fun y : ℝ ↦ (1 + y ^ ((k + 1) / k))⁻¹)]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    simp only [smul_eq_mul]
    rw [← Real.exp_mul, show w * ((k + 1) / k) = w + w / k by field_simp,
      Real.exp_add, Real.exp_neg]
    have hw : Real.exp w ≠ 0 := Real.exp_ne_zero w
    field_simp

/-- Alternative exponential form
`balanceIntegral k = ∫ w : ℝ, Real.exp w / (1 + Real.exp (((k + 1) / k) * w))`. -/
theorem balanceIntegral_eq_integral_exp_div (k : ℝ) :
    balanceIntegral k = ∫ w : ℝ, Real.exp w / (1 + Real.exp (((k + 1) / k) * w)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [balanceIntegral_zero, integral_undef (not_integrable_of_half_le_on_Ici 0 fun w hw ↦ by
      simp only [div_zero, zero_mul, Real.exp_zero]; linarith [Real.one_le_exp hw])]
  · rw [balanceIntegral_def,
      ← MeasureTheory.integral_comp_exp (fun y : ℝ ↦ (1 + y ^ ((k + 1) / k))⁻¹)]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      simp only [smul_eq_mul]
      rw [← Real.exp_mul, mul_comm w ((k + 1) / k), (div_eq_mul_inv _ _).symm])

/-- Closed-form Beta-reflection evaluation of `Asymptotics.balanceIntegral` for $k > 0$:
$\int_0^\infty (1 + y^{(k+1)/k})^{-1}\,\mathrm{d}y =
\frac{k}{k+1} \cdot \frac{\pi}{\sin(\pi k / (k+1))}$. -/
theorem balanceIntegral_eq_pi_mul_div_sin {k : ℝ} (hk : 0 < k) :
    balanceIntegral k = (k / (k + 1)) * (Real.pi / Real.sin (Real.pi * k / (k + 1))) := by
  rw [balanceIntegral_def]
  have hk1 : 0 < k + 1 := by linarith
  have hq0 : 0 < k / (k + 1) := div_pos hk hk1
  have hq1 : k / (k + 1) < 1 := (div_lt_one hk1).mpr (by linarith)
  rw [← MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ (1 + y ^ ((k + 1) / k))⁻¹) hq0]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ),
      ((k / (k + 1)) * x ^ (k / (k + 1) - 1)) •
        (1 + (x ^ (k / (k + 1))) ^ ((k + 1) / k))⁻¹ =
      (k / (k + 1)) * ∫ x in Set.Ioi (0 : ℝ), x ^ (k / (k + 1) - 1) / (x + 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    simp only [smul_eq_mul]
    rw [← Real.rpow_mul hx.le,
      show k / (k + 1) * ((k + 1) / k) = 1 by field_simp, Real.rpow_one]
    ring
  rw [hcongr, TauCeti.integral_rpow_div_add (k / (k + 1)) 1 hq0 hq1 one_pos,
    Real.one_rpow, one_mul, mul_div_assoc Real.pi]

/-- Positivity of `Asymptotics.balanceIntegral` for $k > 0$. -/
theorem balanceIntegral_pos {k : ℝ} (hk : 0 < k) : 0 < balanceIntegral k := by
  rw [balanceIntegral_eq_pi_mul_div_sin hk]
  have hk1 : 0 < k + 1 := by linarith
  have hlt : Real.pi * k / (k + 1) < Real.pi := by
    rw [mul_div_assoc]
    exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hk1).mpr (by linarith))
  have hsin : 0 < Real.sin (Real.pi * k / (k + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt
  positivity

private lemma integrableOn_balanceIntegral {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun y : ℝ ↦ (1 + y ^ ((k + 1) / k))⁻¹) (Set.Ioi 0) :=
  Integrable.of_integral_ne_zero (balanceIntegral_pos hk).ne'

/-- Value of the balancing integral at $k = 1$:
$\int_0^\infty (1 + y^2)^{-1}\,\mathrm{d}y = \pi / 2$. -/
@[simp]
theorem balanceIntegral_one : balanceIntegral 1 = Real.pi / 2 := by
  rw [balanceIntegral_eq_pi_mul_div_sin zero_lt_one]; norm_num; ring

/-- First derivative of `Asymptotics.balanceIntegral` at $k = 1$:
`HasDerivAt balanceIntegral (Real.pi / 4) 1`. -/
theorem hasDerivAt_balanceIntegral_one : HasDerivAt balanceIntegral (Real.pi / 4) 1 := by
  have h1 : HasDerivAt (fun k : ℝ ↦ k / (k + 1)) (1 / 4) 1 := by
    refine ((hasDerivAt_id (1 : ℝ)).fun_div ((hasDerivAt_id (1 : ℝ)).add_const 1)
      (by norm_num)).congr_deriv ?_
    simp only [id_eq]; norm_num
  have h2 : HasDerivAt (fun k : ℝ ↦ Real.pi * k / (k + 1)) (Real.pi / 4) 1 := by
    simpa only [mul_div_assoc] using (h1.const_mul Real.pi).congr_deriv (by ring)
  have hsin : Real.sin (Real.pi * 1 / (1 + 1)) = 1 := by
    rw [show Real.pi * 1 / (1 + 1) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hcos : Real.cos (Real.pi * 1 / (1 + 1)) = 0 := by
    rw [show Real.pi * 1 / (1 + 1) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have h4 : HasDerivAt (fun k : ℝ ↦ Real.pi / Real.sin (Real.pi * k / (k + 1))) 0 1 := by
    convert (hasDerivAt_const (1 : ℝ) Real.pi).fun_div h2.sin (by rw [hsin]; norm_num) using 1
    rw [hcos]; ring
  have h5 : HasDerivAt
      (fun k ↦ (k / (k + 1)) * (Real.pi / Real.sin (Real.pi * k / (k + 1)))) (Real.pi / 4) 1 := by
    convert h1.fun_mul h4 using 1; rw [hsin]; ring
  exact h5.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds zero_lt_one)
    fun k hk ↦ balanceIntegral_eq_pi_mul_div_sin hk)

/-- Derivative of `Asymptotics.balanceIntegral` at $k = 1$:
`deriv balanceIntegral 1 = Real.pi / 4`. -/
@[simp]
theorem deriv_balanceIntegral_one : deriv balanceIntegral 1 = Real.pi / 4 :=
  hasDerivAt_balanceIntegral_one.deriv

/-- Quadratic Taylor remainder for `Asymptotics.balanceIntegral` at $k = 1$:
$I(k) - \frac{\pi}{2} - \frac{\pi}{4}(k - 1) = O((k - 1)^2)$ as $k \to 1$. -/
theorem isBigO_balanceIntegral_sub_linear_one :
    (fun k : ℝ ↦ balanceIntegral k - Real.pi / 2 - (Real.pi / 4) * (k - 1)) =O[𝓝 1]
      fun k : ℝ ↦ (k - 1) ^ 2 := by
  let C : ℝ := Real.pi ^ 3 / 18 + Real.pi ^ 3 / 36 + Real.pi / 3
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, eventually_of_mem (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2)) fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := by linarith [hk.1]
  have hk1 : (3 / 2 : ℝ) ≤ k + 1 := by linarith [hk.1]
  have hkm1 : |k - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
  let θ : ℝ := Real.pi * (k - 1) / (2 * (k + 1))
  have hsin_eq : Real.sin (Real.pi * k / (k + 1)) = Real.cos θ := by
    rw [show Real.pi * k / (k + 1) = θ + Real.pi / 2 by simp only [θ]; field_simp; ring,
      Real.sin_add_pi_div_two]
  have hθ_abs : |θ| ≤ Real.pi / 3 := by
    simp only [θ, abs_div, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by linarith : 0 < 2 * (k + 1))]
    rw [div_le_div_iff₀ (by linarith) three_pos]
    nlinarith [Real.pi_pos]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
    rw [← Real.cos_abs θ, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ)
      (by linarith [Real.pi_pos]) hθ_abs
  have hcos_pos : 0 < Real.cos θ := by linarith
  have h1mc_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    linarith
  have h1mc_le : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    rw [h1mc_eq]
    have hsin_le : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    linarith
  have h1mc_nn : 0 ≤ 1 - Real.cos θ := by rw [h1mc_eq]; positivity
  have hθsq_le : θ ^ 2 ≤ (Real.pi ^ 2 / 9) * (k - 1) ^ 2 := by
    have h1 : θ ^ 2 = (Real.pi ^ 2 / (4 * (k + 1) ^ 2)) * (k - 1) ^ 2 := by
      simp only [θ]; field_simp; ring
    have hden : (9 : ℝ) ≤ 4 * (k + 1) ^ 2 := by nlinarith
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg Real.pi) (by norm_num) hden) (sq_nonneg _)
  have hdecomp : balanceIntegral k - Real.pi / 2 - (Real.pi / 4) * (k - 1) =
      (Real.pi / 2) * ((1 - Real.cos θ) / Real.cos θ) +
        (Real.pi * (k - 1) * (1 - Real.cos θ)) / (4 * Real.cos θ) -
        (Real.pi * (k - 1) ^ 2) / (4 * (k + 1) * Real.cos θ) := by
    rw [balanceIntegral_eq_pi_mul_div_sin hk_pos, hsin_eq]
    field_simp; ring
  have hterm1 : |(Real.pi / 2) * ((1 - Real.cos θ) / Real.cos θ)| ≤
      (Real.pi ^ 3 / 18) * (k - 1) ^ 2 := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg h1mc_nn, abs_of_pos hcos_pos]
    calc
      Real.pi / 2 * ((1 - Real.cos θ) / Real.cos θ)
        ≤ Real.pi / 2 * ((θ ^ 2 / 2) / (1 / 2)) := by gcongr
      _ = (Real.pi / 2) * θ ^ 2 := by ring
      _ ≤ (Real.pi / 2) * ((Real.pi ^ 2 / 9) * (k - 1) ^ 2) := by gcongr
      _ = (Real.pi ^ 3 / 18) * (k - 1) ^ 2 := by ring
  have hterm2 : |(Real.pi * (k - 1) * (1 - Real.cos θ)) / (4 * Real.cos θ)| ≤
      (Real.pi ^ 3 / 36) * (k - 1) ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_nonneg h1mc_nn,
      abs_of_pos (by positivity : 0 < 4 * Real.cos θ)]
    calc
      Real.pi * |k - 1| * (1 - Real.cos θ) / (4 * Real.cos θ)
        ≤ Real.pi * 1 * (θ ^ 2 / 2) / (4 * (1 / 2)) := by gcongr
      _ = (Real.pi / 4) * θ ^ 2 := by ring
      _ ≤ (Real.pi / 4) * ((Real.pi ^ 2 / 9) * (k - 1) ^ 2) := by gcongr
      _ = (Real.pi ^ 3 / 36) * (k - 1) ^ 2 := by ring
  have hterm3 : |(Real.pi * (k - 1) ^ 2) / (4 * (k + 1) * Real.cos θ)| ≤
      (Real.pi / 3) * (k - 1) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hden : (3 : ℝ) ≤ 4 * (k + 1) * Real.cos θ := by nlinarith
    calc
      Real.pi * (k - 1) ^ 2 / (4 * (k + 1) * Real.cos θ)
        ≤ Real.pi * (k - 1) ^ 2 / 3 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = (Real.pi / 3) * (k - 1) ^ 2 := by ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _), hdecomp]
  calc
    |(Real.pi / 2) * ((1 - Real.cos θ) / Real.cos θ) +
        (Real.pi * (k - 1) * (1 - Real.cos θ)) / (4 * Real.cos θ) -
        (Real.pi * (k - 1) ^ 2) / (4 * (k + 1) * Real.cos θ)|
      ≤ |(Real.pi / 2) * ((1 - Real.cos θ) / Real.cos θ) +
          (Real.pi * (k - 1) * (1 - Real.cos θ)) / (4 * Real.cos θ)| +
          |(Real.pi * (k - 1) ^ 2) / (4 * (k + 1) * Real.cos θ)| := abs_sub _ _
    _ ≤ |(Real.pi / 2) * ((1 - Real.cos θ) / Real.cos θ)| +
          |(Real.pi * (k - 1) * (1 - Real.cos θ)) / (4 * Real.cos θ)| +
          |(Real.pi * (k - 1) ^ 2) / (4 * (k + 1) * Real.cos θ)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (Real.pi ^ 3 / 18) * (k - 1) ^ 2 + (Real.pi ^ 3 / 36) * (k - 1) ^ 2 +
          (Real.pi / 3) * (k - 1) ^ 2 := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = C * (k - 1) ^ 2 := by simp only [C]; ring

end BalanceIntegral

/-! ### 2. The Quadratic Logarithmic Balancing Moment -/

section BalanceLogSq

/-- The quadratic logarithmic balancing integral
$\int_0^\infty (\log y)^2 (1 + y^{(k+1)/k})^{-1}\,\mathrm{d}y$. -/
noncomputable def balanceLogSqIntegral (k : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0 : ℝ), Real.log y ^ 2 / (1 + y ^ ((k + 1) / k))

/-- Definitional equation for `Asymptotics.balanceLogSqIntegral`. -/
theorem balanceLogSqIntegral_def (k : ℝ) :
    balanceLogSqIntegral k = ∫ y in Set.Ioi (0 : ℝ), Real.log y ^ 2 / (1 + y ^ ((k + 1) / k)) := by
  rfl

private lemma abs_log_le_eight_rpow {y : ℝ} (hy : 0 < y) :
    |Real.log y| ≤ 8 * (y ^ (-1 / 8 : ℝ) + y ^ (1 / 8 : ℝ)) := by
  have hge1 : ∀ z : ℝ, 1 ≤ z → Real.log z ≤ 8 * z ^ (1 / 8 : ℝ) := fun z hz ↦ by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < z ^ (1 / 8 : ℝ))
    rw [Real.log_rpow (by linarith)] at hlog; linarith
  rcases le_total 1 y with hy1 | hy1
  · rw [abs_of_nonneg (Real.log_nonneg hy1)]
    linarith [hge1 y hy1, (by positivity : 0 ≤ y ^ (-1 / 8 : ℝ))]
  · have hlog := hge1 y⁻¹ ((one_le_inv₀ hy).mpr hy1)
    rw [Real.log_inv, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le] at hlog
    rw [abs_of_nonpos (Real.log_nonpos hy.le hy1)]
    linarith [(by positivity : 0 ≤ y ^ (1 / 8 : ℝ))]

private lemma abs_log_and_sq_le_rpow {y : ℝ} (hy : 0 < y) :
    |Real.log y| ≤ 128 * (y ^ (-1 / 4 : ℝ) + y ^ (1 / 4 : ℝ)) ∧
      Real.log y ^ 2 ≤ 128 * (y ^ (-1 / 4 : ℝ) + y ^ (1 / 4 : ℝ)) := by
  have h1 := abs_log_le_eight_rpow hy
  have ha : (y ^ (-1 / 8 : ℝ)) ^ 2 = y ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have hb : (y ^ (1 / 8 : ℝ)) ^ 2 = y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]; norm_num
  have hsq : Real.log y ^ 2 ≤ 128 * (y ^ (-1 / 4 : ℝ) + y ^ (1 / 4 : ℝ)) := by
    have h2 : Real.log y ^ 2 ≤ (8 * (y ^ (-1 / 8 : ℝ) + y ^ (1 / 8 : ℝ))) ^ 2 := by
      rw [← sq_abs (Real.log y)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (y ^ (-1 / 8 : ℝ) - y ^ (1 / 8 : ℝ))]
  have hle : y ^ (-1 / 8 : ℝ) + y ^ (1 / 8 : ℝ) ≤ 2 * (y ^ (-1 / 4 : ℝ) + y ^ (1 / 4 : ℝ)) := by
    rcases le_total 1 y with hy1 | hy1
    · linarith [Real.rpow_le_one_of_one_le_of_nonpos hy1 (by norm_num : (-1 / 8 : ℝ) ≤ 0),
        Real.one_le_rpow hy1 (by norm_num : (0 : ℝ) ≤ 1 / 4),
        Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4),
        (by positivity : 0 ≤ y ^ (-1 / 4 : ℝ))]
    · linarith [Real.rpow_le_one hy.le hy1 (by norm_num : (0 : ℝ) ≤ 1 / 8),
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hy hy1 (by norm_num : (-1 / 4 : ℝ) ≤ 0),
        Real.rpow_le_rpow_of_exponent_ge hy hy1 (by norm_num : (-1 / 4 : ℝ) ≤ -1 / 8),
        (by positivity : 0 ≤ y ^ (1 / 4 : ℝ))]
  have hnonneg : 0 ≤ y ^ (-1 / 4 : ℝ) + y ^ (1 / 4 : ℝ) := by positivity
  exact ⟨by linarith, hsq⟩

private lemma rpow_sub_one_le_of_mem_Ioo {x y : ℝ}
    (hx : x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2)) (hy : 0 < y) :
    y ^ (x - 1) ≤ y ^ (-1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by
  rcases le_total 1 y with hy1 | hy1
  · linarith [Real.rpow_le_rpow_of_exponent_le hy1 (by linarith [hx.2] : x - 1 ≤ 1 / 2),
      (by positivity : 0 ≤ y ^ (-1 / 2 : ℝ))]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith [hx.1] : -1 / 2 ≤ x - 1),
      (by positivity : 0 ≤ y ^ (1 / 2 : ℝ))]

private lemma integrableOn_rpow_div_one_add_sq_of_eq {p s : ℝ} (hs : 0 < s) (hs2 : s < 2)
    (hp : p = s - 1) : IntegrableOn (fun y : ℝ ↦ y ^ p / (1 + y ^ 2)) (Set.Ioi 0) := by
  subst hp; simpa only [add_comm (1 : ℝ), one_pow] using
    TauCeti.integrableOn_rpow_div_sq_add_sq hs hs2 one_ne_zero

private lemma integrableOn_balanceLogSq_dom :
    IntegrableOn (fun y : ℝ ↦
      128 * (y ^ (-3 / 4 : ℝ) / (1 + y ^ 2) + y ^ (-1 / 4 : ℝ) / (1 + y ^ 2) +
        y ^ (1 / 4 : ℝ) / (1 + y ^ 2) + y ^ (3 / 4 : ℝ) / (1 + y ^ 2))) (Set.Ioi 0) :=
  ((((integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
      (by norm_num : (-3 / 4 : ℝ) = 1 / 4 - 1)).add
    (integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
      (by norm_num : (-1 / 4 : ℝ) = 3 / 4 - 1))).add
    (integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num)
      (by norm_num : (1 / 4 : ℝ) = 5 / 4 - 1))).add
    (integrableOn_rpow_div_one_add_sq_of_eq (by norm_num : (0 : ℝ) < 7 / 4) (by norm_num)
      (by norm_num : (3 / 4 : ℝ) = 7 / 4 - 1))).const_mul 128

private lemma rpow_dom_product {y : ℝ} (hy : 0 < y) :
    128 * (y ^ (-1 / 4 : ℝ) + y ^ (1 / 4 : ℝ)) * (y ^ (-1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) /
        (1 + y ^ 2) =
      128 * (y ^ (-3 / 4 : ℝ) / (1 + y ^ 2) + y ^ (-1 / 4 : ℝ) / (1 + y ^ 2) +
        y ^ (1 / 4 : ℝ) / (1 + y ^ 2) + y ^ (3 / 4 : ℝ) / (1 + y ^ 2)) := by
  have e1 : y ^ (-1 / 4 : ℝ) * y ^ (-1 / 2 : ℝ) = y ^ (-3 / 4 : ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  have e2 : y ^ (-1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) = y ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  have e3 : y ^ (1 / 4 : ℝ) * y ^ (-1 / 2 : ℝ) = y ^ (-1 / 4 : ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  have e4 : y ^ (1 / 4 : ℝ) * y ^ (1 / 2 : ℝ) = y ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  ring_nf; rw [e1, e2, e3, e4]; ring

private lemma sum_exp_inv_le_exp_neg_mul_abs {k M : ℝ} (hk : 0 < k) (hkM : k ≤ M) (hM : 1 ≤ M)
    (w : ℝ) : (Real.exp (-w) + Real.exp (w / k))⁻¹ ≤ Real.exp (-((1 / (2 * M)) * |w|)) := by
  let c : ℝ := 1 / (2 * M)
  have hc_inv : c = (2 * M)⁻¹ := one_div (2 * M)
  have hden : Real.exp (c * |w|) ≤ Real.exp (-w) + Real.exp (w / k) := by
    rcases le_total 0 w with hw | hw
    · rw [abs_of_nonneg hw]
      have h1 : c * w ≤ w / k := by
        rw [hc_inv, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (inv_anti₀ hk (by linarith : k ≤ 2 * M)) hw).trans_eq
          (mul_comm _ _)
      linarith [Real.exp_le_exp.mpr h1, Real.exp_pos (-w)]
    · rw [abs_of_nonpos hw]
      have h1 : c * (-w) ≤ -w :=
        mul_le_of_le_one_left (neg_nonneg.mpr hw) (by rw [div_le_one (by positivity)]; linarith)
      linarith [Real.exp_le_exp.mpr h1, Real.exp_pos (w / k)]
  rw [Real.exp_neg (c * |w|)]; exact inv_anti₀ (Real.exp_pos _) hden

private lemma integrable_abs_pow_mul_exp_neg_mul_abs (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|))) volume := by
  have hIoi : IntegrableOn (fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hc)
      (fun w (hw : 0 < w) ↦ by rw [abs_of_pos hw]) measurableSet_Ioi
  have hIio : IntegrableOn (fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|))) (Set.Iio 0) := by
    have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
      (f := fun w : ℝ ↦ |w| ^ n * Real.exp (-(c * |w|)))).mpr hIoi
    have hpre : ((- · : ℝ → ℝ) ⁻¹' Set.Ioi 0) = Set.Iio 0 := by ext x; simp
    simpa only [Function.comp_def, MeasurableEquiv.neg_apply, abs_neg, hpre] using hcomp
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

/-- Integrability of the quadratic logarithmic balancing integrand on $(0, \infty)$ for $k > 0$. -/
theorem integrableOn_balanceLogSqIntegral {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun y : ℝ ↦ Real.log y ^ 2 / (1 + y ^ ((k + 1) / k))) (Set.Ioi 0) := by
  rw [← MeasureTheory.integrable_comp_exp]
  let M : ℝ := max 1 k
  have hc : 0 < (1 : ℝ) / (2 * M) := by positivity
  have hdom : Integrable (fun w : ℝ ↦ w ^ 2 * Real.exp (-((1 / (2 * M)) * |w|))) volume :=
    (integrable_abs_pow_mul_exp_neg_mul_abs 2 hc).congr (ae_of_all _ fun w ↦ by
      simp only [sq_abs])
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun w ↦ ?_)
  have hexp : Real.exp w * (Real.log (Real.exp w) ^ 2 / (1 + (Real.exp w) ^ ((k + 1) / k))) =
      w ^ 2 * (Real.exp (-w) + Real.exp (w / k))⁻¹ := by
    rw [Real.log_exp, ← Real.exp_mul, show w * ((k + 1) / k) = w + w / k by field_simp,
      Real.exp_add, Real.exp_neg]
    have hw : Real.exp w ≠ 0 := Real.exp_ne_zero w
    field_simp
  rw [smul_eq_mul, hexp, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (sum_exp_inv_le_exp_neg_mul_abs hk (le_max_right 1 k) (le_max_left 1 k) w) (sq_nonneg w)

/-- Evaluation of `Asymptotics.balanceLogSqIntegral` at $k = 1$:
$\int_0^\infty \frac{(\log y)^2}{1 + y^2}\,\mathrm{d}y = \frac{\pi^3}{8}$, proved by differentiating
`TauCeti.integral_rpow_div_one_add_sq` twice under the integral sign at $s = 1$. -/
@[simp]
theorem balanceLogSqIntegral_one : balanceLogSqIntegral 1 = Real.pi ^ 3 / 8 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F0 : ℝ → ℝ → ℝ := fun x y ↦ y ^ (x - 1) / (1 + y ^ 2)
  let F1 : ℝ → ℝ → ℝ := fun x y ↦ Real.log y * y ^ (x - 1) / (1 + y ^ 2)
  let F2 : ℝ → ℝ → ℝ := fun x y ↦ Real.log y ^ 2 * y ^ (x - 1) / (1 + y ^ 2)
  let dom : ℝ → ℝ := fun y ↦
    128 * (y ^ (-3 / 4 : ℝ) / (1 + y ^ 2) + y ^ (-1 / 4 : ℝ) / (1 + y ^ 2) +
      y ^ (1 / 4 : ℝ) / (1 + y ^ 2) + y ^ (3 / 4 : ℝ) / (1 + y ^ 2))
  have hS : Set.Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF0_int : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), Integrable (F0 x) μ := fun x hx ↦
    integrableOn_rpow_div_one_add_sq_of_eq (by linarith [hx.1]) (by linarith [hx.2]) rfl
  have hF1_bound : ∀ᵐ y ∂μ, ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), ‖F1 x y‖ ≤ dom y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) x hx
    have hden : 0 < 1 + y ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hden,
      abs_of_pos (Real.rpow_pos_of_pos hy _)]
    dsimp only [dom]; rw [← rpow_dom_product hy]
    exact div_le_div_of_nonneg_right (mul_le_mul (abs_log_and_sq_le_rpow hy).1
      (rpow_sub_one_le_of_mem_Ioo hx hy) (Real.rpow_pos_of_pos hy _).le (by positivity)) hden.le
  have hF1_diff : ∀ᵐ y ∂μ, ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (F0 · y) (F1 x y) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) x _
    refine ((((hasDerivAt_id x).sub_const 1).const_rpow hy).div_const (1 + y ^ 2)).congr_deriv ?_
    simp only [id_eq]; ring
  have hderiv1 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      Integrable (F1 x) μ ∧ HasDerivAt (fun t ↦ ∫ y, F0 t y ∂μ) (∫ y, F1 x y ∂μ) x :=
    fun x hx ↦ hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds hx.1 hx.2)
      (eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ (hF0_int t ht).aestronglyMeasurable)
      (hF0_int x hx) (by fun_prop) hF1_bound integrableOn_balanceLogSq_dom hF1_diff
  have hF2_bound : ∀ᵐ y ∂μ, ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), ‖F2 x y‖ ≤ dom y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) x hx
    have hden : 0 < 1 + y ^ 2 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp only [F2, dom]; rw [← rpow_dom_product hy]
    exact div_le_div_of_nonneg_right (mul_le_mul (abs_log_and_sq_le_rpow hy).2
      (rpow_sub_one_le_of_mem_Ioo hx hy) (Real.rpow_pos_of_pos hy _).le (by positivity)) hden.le
  have hF2_diff : ∀ᵐ y ∂μ, ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (F1 · y) (F2 x y) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y) x _
    refine (((((hasDerivAt_id x).sub_const 1).const_rpow hy).const_mul (Real.log y)).div_const
      (1 + y ^ 2)).congr_deriv ?_
    simp only [id_eq]; ring
  have hderiv2 : HasDerivAt (fun t ↦ ∫ y, F1 t y ∂μ) (∫ y, F2 1 y ∂μ) 1 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
      (eventually_of_mem hS fun t ht ↦ (hderiv1 t ht).1.aestronglyMeasurable)
      (hderiv1 1 (by norm_num)).1 (by fun_prop) hF2_bound
      integrableOn_balanceLogSq_dom hF2_diff).2
  let G : ℝ → ℝ := fun x ↦ Real.pi / (2 * Real.sin (Real.pi * x / 2))
  let G1 : ℝ → ℝ := fun x ↦ -Real.pi ^ 2 * Real.cos (Real.pi * x / 2) /
    (4 * Real.sin (Real.pi * x / 2) ^ 2)
  have hF1_eq_G1 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2), (∫ y, F1 x y ∂μ) = G1 x := fun x hx ↦ by
    have hu : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) x := by
      simpa using ((hasDerivAt_id x).const_mul Real.pi).div_const 2
    have hsin_pos : 0 < Real.sin (Real.pi * x / 2) := Real.sin_pos_of_pos_of_lt_pi
      (by nlinarith [Real.pi_pos, hx.1]) (by nlinarith [Real.pi_pos, hx.2])
    have hG_deriv : HasDerivAt G (G1 x) x := by
      convert (hasDerivAt_const x Real.pi).div (hu.sin.const_mul 2) (by positivity) using 1
      simp only [G1]; ring
    have hev : (fun t ↦ ∫ y, F0 t y ∂μ) =ᶠ[𝓝 x] G :=
      eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
        TauCeti.integral_rpow_div_one_add_sq (by linarith [ht.1]) (by linarith [ht.2])
    exact ((hderiv1 x hx).2.congr_of_eventuallyEq (EventuallyEq.symm hev)).unique hG_deriv
  have hG1_deriv : HasDerivAt G1 (Real.pi ^ 3 / 8) 1 := by
    have hu : HasDerivAt (fun t : ℝ ↦ Real.pi * t / 2) (Real.pi / 2) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).const_mul Real.pi).div_const 2
    have hnum : HasDerivAt (fun t : ℝ ↦ -Real.pi ^ 2 * Real.cos (Real.pi * t / 2))
        (Real.pi ^ 3 / 2) 1 := by convert (hu.cos.const_mul (-Real.pi ^ 2)) using 1; simp; ring
    have hden : HasDerivAt (fun t : ℝ ↦ 4 * Real.sin (Real.pi * t / 2) ^ 2) 0 1 := by
      convert ((hu.sin.pow 2).const_mul 4) using 1; simp
    convert hnum.div hden (by simp) using 1; simp; ring
  have hev2 : (fun t ↦ ∫ y, F1 t y ∂μ) =ᶠ[𝓝 1] G1 := eventually_of_mem hS hF1_eq_G1
  have hF2_val : (∫ y, F2 1 y ∂μ) = Real.pi ^ 3 / 8 :=
    (hderiv2.congr_of_eventuallyEq (EventuallyEq.symm hev2)).unique hG1_deriv
  rw [balanceLogSqIntegral_def, ← hF2_val]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  simp only [F2, sub_self, Real.rpow_zero, mul_one]
  rw [show ((1 : ℝ) + 1) / 1 = (2 : ℝ) by norm_num, Real.rpow_two]

end BalanceLogSq

/-! ### 3. The Second-Order Perturbation Coefficient -/

section BalancePerturbCoeff

/-- The second-order balancing perturbation coefficient
$\frac{1}{2} \int_0^\infty (\log y)^2 (1 + k_2^{-2} y^{(k_1+1)/k_1})
(1 + y^{(k_1+1)/k_1})^{-2}\,\mathrm{d}y$. -/
noncomputable def balancePerturbCoeff (k₁ k₂ : ℝ) : ℝ :=
  (1 / 2) * ∫ y in Set.Ioi (0 : ℝ),
    Real.log y ^ 2 * (1 + k₂⁻¹ ^ 2 * y ^ ((k₁ + 1) / k₁)) /
      (1 + y ^ ((k₁ + 1) / k₁)) ^ 2

/-- Definitional equation for `Asymptotics.balancePerturbCoeff`. -/
theorem balancePerturbCoeff_def (k₁ k₂ : ℝ) :
    balancePerturbCoeff k₁ k₂ = (1 / 2) * ∫ y in Set.Ioi (0 : ℝ),
      Real.log y ^ 2 * (1 + k₂⁻¹ ^ 2 * y ^ ((k₁ + 1) / k₁)) /
        (1 + y ^ ((k₁ + 1) / k₁)) ^ 2 := by
  rfl

/-- Exponential substitution $y = \mathrm{e}^w$ for `Asymptotics.balancePerturbCoeff`
($k_1 > 0$). -/
theorem balancePerturbCoeff_eq_integral_exp {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) :
    balancePerturbCoeff k₁ k₂ = (1 / 2) * ∫ w : ℝ,
      w ^ 2 * (Real.exp (-w) + k₂⁻¹ ^ 2 * Real.exp (w / k₁)) /
        (Real.exp (-w) + Real.exp (w / k₁)) ^ 2 := by
  rw [balancePerturbCoeff_def]; congr 1; rw [← MeasureTheory.integral_comp_exp]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [smul_eq_mul]
  rw [Real.log_exp, ← Real.exp_mul,
    show w * ((k₁ + 1) / k₁) = w + w / k₁ by field_simp, Real.exp_add, Real.exp_neg]
  have hw : Real.exp w ≠ 0 := Real.exp_ne_zero w
  field_simp

/-- Specialization of `Asymptotics.balancePerturbCoeff` at $k_2 = 1$:
`balancePerturbCoeff k₁ 1 = (1 / 2) * balanceLogSqIntegral k₁`. -/
@[simp]
theorem balancePerturbCoeff_one_right {k₁ : ℝ} (hk₁ : 0 < k₁) :
    balancePerturbCoeff k₁ 1 = (1 / 2) * balanceLogSqIntegral k₁ := by
  rw [balancePerturbCoeff_def, balanceLogSqIntegral_def]; congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
  have hexp : 0 < (k₁ + 1) / k₁ := by positivity
  have hden : 0 < 1 + y ^ ((k₁ + 1) / k₁) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_pos_of_pos hy _).le
  rw [inv_one, one_pow, one_mul, sq (1 + y ^ ((k₁ + 1) / k₁)),
    mul_div_mul_right _ _ hden.ne']

/-- Specialization of `Asymptotics.balancePerturbCoeff` at $k_1 = 1$ using the $y \mapsto y^{-1}$
symmetry on $(0, \infty)$:
`balancePerturbCoeff 1 k₂ = (1 + k₂⁻¹ ^ 2) / 4 * (Real.pi ^ 3 / 8)`. -/
@[simp]
theorem balancePerturbCoeff_one_left {k₂ : ℝ} (hk₂ : k₂ ≠ 0) :
    balancePerturbCoeff 1 k₂ = (1 + k₂⁻¹ ^ 2) / 4 * (Real.pi ^ 3 / 8) := by
  let f1 : ℝ → ℝ := fun y ↦ Real.log y ^ 2 / (1 + y ^ 2) ^ 2
  let f2 : ℝ → ℝ := fun y ↦ Real.log y ^ 2 * y ^ 2 / (1 + y ^ 2) ^ 2
  have hlog_int : IntegrableOn (fun y : ℝ ↦ Real.log y ^ 2 / (1 + y ^ 2)) (Set.Ioi 0) := by
    simpa [show ((1 : ℝ) + 1) / 1 = (2 : ℝ) by norm_num, Real.rpow_two] using
      integrableOn_balanceLogSqIntegral zero_lt_one
  have hf1_int : IntegrableOn f1 (Set.Ioi 0) := hlog_int.mono' (by fun_prop)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        have hden : 0 < 1 + y ^ 2 := by positivity
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hden (by nlinarith))
  have hf2_int : IntegrableOn f2 (Set.Ioi 0) := hlog_int.mono' (by fun_prop)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
        have hden : 0 < 1 + y ^ 2 := by positivity
        rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (sq_pos_of_pos hden) hden]
        nlinarith [sq_nonneg (Real.log y), sq_nonneg y])
  have hsymm : (∫ y in Set.Ioi (0 : ℝ), f2 y) = ∫ y in Set.Ioi (0 : ℝ), f1 y := by
    rw [← MeasureTheory.integral_comp_rpow_Ioi f2 (p := -1) (by norm_num)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    simp only [f2, f1, smul_eq_mul, abs_neg, abs_one, one_mul, show (-1 : ℝ) - 1 = -2 by norm_num]
    rw [Real.rpow_neg_one, Real.log_inv, neg_sq, Real.rpow_neg hx.le, Real.rpow_two]
    have hx0 : x ≠ 0 := hx.ne'
    have hden : (1 : ℝ) + x ^ 2 ≠ 0 := by positivity
    field_simp; ring
  have hsum : (∫ y in Set.Ioi (0 : ℝ), f1 y) + (∫ y in Set.Ioi (0 : ℝ), f2 y) =
      Real.pi ^ 3 / 8 := by
    rw [← integral_add hf1_int hf2_int, ← balanceLogSqIntegral_one, balanceLogSqIntegral_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [f1, f2, show ((1 : ℝ) + 1) / 1 = (2 : ℝ) by norm_num, Real.rpow_two]
    have hden : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    field_simp
  have hf1_val : (∫ y in Set.Ioi (0 : ℝ), f1 y) = (Real.pi ^ 3 / 8) / 2 := by linarith
  have hf2_val : (∫ y in Set.Ioi (0 : ℝ), f2 y) = (Real.pi ^ 3 / 8) / 2 := by linarith
  rw [balancePerturbCoeff_def]
  have hsplit : (∫ y in Set.Ioi (0 : ℝ),
      Real.log y ^ 2 * (1 + k₂⁻¹ ^ 2 * y ^ (((1 : ℝ) + 1) / 1)) /
        (1 + y ^ (((1 : ℝ) + 1) / 1)) ^ 2) =
      (∫ y in Set.Ioi (0 : ℝ), f1 y) + k₂⁻¹ ^ 2 * (∫ y in Set.Ioi (0 : ℝ), f2 y) := by
    rw [← integral_const_mul, ← integral_add hf1_int (hf2_int.const_mul _)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [f1, f2, show ((1 : ℝ) + 1) / 1 = (2 : ℝ) by norm_num, Real.rpow_two]
    field_simp
  rw [hsplit, hf1_val, hf2_val]; ring

end BalancePerturbCoeff

/-! ### 4. Two-Component Balancing Integrals on $[0, d]$ -/

section TwoSidedBalance

private lemma mul_add_inv_eq {c a b : ℝ} :
    c * (a + b)⁻¹ = (c⁻¹ * a + c⁻¹ * b)⁻¹ := by
  rw [← mul_add, mul_inv, inv_inv]

private lemma inv_mul_exp_div_exp_eq {c A E1 E2 R : ℝ} (hc : c = A * E1) (hA : A ≠ 0)
    (hratio : E2 / E1 = R) : c⁻¹ * (A * E2) = R := by
  rw [hc, ← hratio]; field_simp

private lemma tendsto_const_div_sq_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ c / σ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  have hpos : 0 < Real.sqrt (c / (max B 0 + 1)) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hpos)] with σ (hσ0 : 0 < σ) hσB
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ0] at hσB
  have hsq : σ ^ 2 < c / (max B 0 + 1) := by
    simpa [Real.sq_sqrt (by positivity : 0 ≤ c / (max B 0 + 1))] using
      pow_lt_pow_left₀ hσB hσ0.le (by norm_num : 2 ≠ 0)
  rw [lt_div_iff₀ (by positivity)] at hsq
  have hdiv : max B 0 + 1 < c / σ ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hσ0)).mpr (by linarith)
  linarith [le_max_left B 0]

private lemma tendsto_const_div_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ c / σ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  have hpos : 0 < c / (max B 0 + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hpos)] with σ (hσ0 : 0 < σ) hσB
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hσ0] at hσB
  rw [lt_div_iff₀ (by positivity)] at hσB
  have hdiv : max B 0 + 1 < c / σ := (lt_div_iff₀ hσ0).mpr (by linarith)
  linarith [le_max_left B 0]

private lemma tendsto_neg_div_atBot_of_le {f g : ℝ → ℝ} {F : Filter ℝ} {c : ℝ}
    (hf : ∀ᶠ x in F, c ≤ f x) (hg : ∀ᶠ x in F, 0 ≤ g x)
    (hdiv : Tendsto (fun x ↦ c / g x) F Filter.atTop) :
    Tendsto (fun x ↦ -f x / g x) F Filter.atBot := by
  rw [Filter.tendsto_atBot]; intro B
  filter_upwards [hf, hg, hdiv.eventually_gt_atTop (-B)] with x hfx hgx hB
  have : c / g x ≤ f x / g x := div_le_div_of_nonneg_right hfx hgx
  rw [neg_div]; linarith

private lemma tendsto_div_atTop_of_le {f g : ℝ → ℝ} {F : Filter ℝ} {c : ℝ}
    (hf : ∀ᶠ x in F, c ≤ f x) (hg : ∀ᶠ x in F, 0 ≤ g x)
    (hdiv : Tendsto (fun x ↦ c / g x) F Filter.atTop) :
    Tendsto (fun x ↦ f x / g x) F Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  filter_upwards [hf, hg, hdiv.eventually_ge_atTop B] with x hfx hgx hB
  exact hB.trans (div_le_div_of_nonneg_right hfx hgx)

private lemma div_pref_eq_integral_indicator_Ioc (g G : ℝ → ℝ) {d l a cσ pref : ℝ}
    (ha : 0 < a) (hl0 : 0 ≤ l) (hdl0 : 0 ≤ d - l) (hpref : pref⁻¹ = a⁻¹ * cσ)
    (hgG : ∀ w ∈ Set.Ioc (-l / a) ((d - l) / a), cσ * g (l + a * w) = G w) :
    (∫ x in (0 : ℝ)..d, g x) / pref =
      ∫ w : ℝ, Set.indicator (Set.Ioc (-l / a) ((d - l) / a)) G w := by
  have hcomp := intervalIntegral.integral_comp_mul_add g ha.ne' l
    (a := -l / a) (b := (d - l) / a)
  rw [show a * (-l / a) + l = 0 by field_simp; ring,
    show a * ((d - l) / a) + l = d by field_simp; ring, smul_eq_mul] at hcomp
  have h1 : a * (a⁻¹ * ∫ x in (0 : ℝ)..d, g x) =
      a * ∫ w in (-l / a)..((d - l) / a), g (l + a * w) := by
    rw [← hcomp]
    exact congrArg (a * ·)
      (intervalIntegral.integral_congr_ae (ae_of_all _ fun w _ ↦ by ring_nf))
  have hint : (∫ x in (0 : ℝ)..d, g x) =
      a * ∫ w in (-l / a)..((d - l) / a), g (l + a * w) := by
    rwa [mul_inv_cancel_left₀ ha.ne'] at h1
  have hle : -l / a ≤ (d - l) / a :=
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl0) ha.le).trans (div_nonneg hdl0 ha.le)
  rw [div_eq_mul_inv, hpref, hint,
    show (a * ∫ w in (-l / a)..((d - l) / a), g (l + a * w)) * (a⁻¹ * cσ) =
      (a * a⁻¹) * (cσ * ∫ w in (-l / a)..((d - l) / a), g (l + a * w)) by ring,
    mul_inv_cancel₀ ha.ne', one_mul, intervalIntegral.integral_of_le hle,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ Set.Ioc (-l / a) ((d - l) / a)
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, hgG w hw]
  · simp only [Set.indicator_of_notMem hw]

private lemma tendsto_twoSidedBalance_of_dom {k a_dom : ℝ} (ha_dom : 0 < a_dom)
    {a b : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (hG_cont : ∀ σ : ℝ, Continuous (G σ))
    (hG_bound : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      ∀ w ∈ Set.Ioc (a σ) (b σ), 0 ≤ G σ w ∧ G σ w ≤ Real.exp (-(a_dom * |w|)))
    (ha_lim : Tendsto a (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot)
    (hb_lim : Tendsto b (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hG_lim : ∀ w : ℝ, Tendsto (fun σ ↦ G σ w) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((Real.exp (-w) + Real.exp (w / k))⁻¹))) :
    Tendsto (fun σ : ℝ ↦ ∫ w : ℝ, Set.indicator (Set.Ioc (a σ) (b σ)) (G σ) w)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (balanceIntegral k)) := by
  rw [balanceIntegral_eq_integral_exp]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun w : ℝ ↦ Real.exp (-(a_dom * |w|)))
    (Eventually.of_forall fun σ ↦ (hG_cont σ).aestronglyMeasurable.indicator measurableSet_Ioc)
    ?_ (TauCeti.integrable_exp_neg_mul_abs ha_dom) ?_
  · filter_upwards [hG_bound] with σ hσ
    refine ae_of_all _ fun w ↦ ?_
    by_cases hw : w ∈ Set.Ioc (a σ) (b σ)
    · rw [Set.indicator_of_mem hw, Real.norm_of_nonneg (hσ w hw).1]; exact (hσ w hw).2
    · rw [Set.indicator_of_notMem hw, norm_zero]; exact (Real.exp_pos _).le
  · refine ae_of_all _ fun w ↦ ?_
    have hev : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), w ∈ Set.Ioc (a σ) (b σ) :=
      (ha_lim.eventually_lt_atBot w).and (hb_lim.eventually_ge_atTop w)
    exact (hG_lim w).congr' (hev.mono fun σ hmem ↦ (Set.indicator_of_mem hmem _).symm)

private lemma tendsto_l_balance_of_pow {d k K : ℝ} (hk : 0 < k) {l : ℝ → ℝ} {p : ℕ}
    (hp : 0 < p)
    (hdiff : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), |(d - l σ) / k - l σ| ≤ K * σ ^ p) :
    Tendsto l (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (d / (k + 1))) := by
  have hk1 : 0 < k + 1 := by linarith
  have hbound : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), |l σ - d / (k + 1)| ≤ K * σ ^ p := by
    filter_upwards [hdiff] with σ hσ
    rw [show l σ - d / (k + 1) = -(k / (k + 1)) * ((d - l σ) / k - l σ) by field_simp; ring,
      abs_mul, abs_neg, abs_of_pos (div_pos hk hk1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hk1).mpr (by linarith))).trans hσ
  have hlim0 : Tendsto (fun σ : ℝ ↦ K * σ ^ p) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa [hp.ne'] using
      ((by fun_prop : Continuous fun σ : ℝ ↦ K * σ ^ p).tendsto 0).mono_left nhdsWithin_le_nhds
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0)

private lemma tendsto_l_gaussian {d p₁ p₂ k : ℝ}
    (hd : 0 < d) (hp₁ : 0 < p₁) (hk : 0 < k) {l : ℝ → ℝ}
    (hl : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      l σ ∈ Set.Ioo 0 d ∧
      p₁ * ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (l σ) =
        p₂ * ProbabilityTheory.gaussianPDFReal 0 ⟨(k * σ) ^ 2, sq_nonneg (k * σ)⟩ (d - l σ)) :
    Tendsto l (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (d / (k + 1))) := by
  let m : ℝ := min 1 k⁻¹
  have hm : 0 < m := lt_min zero_lt_one (inv_pos.mpr hk)
  refine tendsto_l_balance_of_pow hk (by norm_num : 0 < 2)
    (K := 2 * |Real.log (p₂ / (p₁ * k))| / (m * d)) ?_
  filter_upwards [self_mem_nhdsWithin, hl] with σ (hσ : 0 < σ) ⟨hl_mem, hbal⟩
  have hl0 : 0 < l σ := hl_mem.1
  have hdl0 : 0 < d - l σ := sub_pos.mpr hl_mem.2
  change p₁ * ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(l σ - 0) ^ 2 / (2 * σ ^ 2))) =
    p₂ * ((Real.sqrt (2 * Real.pi * (k * σ) ^ 2))⁻¹ *
      Real.exp (-((d - l σ) - 0) ^ 2 / (2 * (k * σ) ^ 2))) at hbal
  rw [sub_zero, sub_zero, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq hσ.le,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_sq (mul_pos hk hσ).le] at hbal
  have hexp_eq : Real.exp ((d - l σ) ^ 2 / (2 * (k * σ) ^ 2) - l σ ^ 2 / (2 * σ ^ 2)) =
      p₂ / (p₁ * k) := by
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have h1 : p₁ * Real.exp (-l σ ^ 2 / (2 * σ ^ 2)) =
        (p₂ / k) * Real.exp (-(d - l σ) ^ 2 / (2 * (k * σ) ^ 2)) := by
      have hmul := congrArg (· * (Real.sqrt (2 * Real.pi) * σ)) hbal
      field_simp at hmul ⊢; linarith
    rw [Real.exp_sub]
    rw [neg_div, Real.exp_neg] at h1
    rw [neg_div, Real.exp_neg] at h1
    field_simp at h1 ⊢; linarith
  have hdiff_sq : ((d - l σ) / k - l σ) * ((d - l σ) / k + l σ) =
      2 * Real.log (p₂ / (p₁ * k)) * σ ^ 2 := by
    have h1 := congrArg (· * (2 * σ ^ 2)) (by rw [← hexp_eq, Real.log_exp] :
      (d - l σ) ^ 2 / (2 * (k * σ) ^ 2) - l σ ^ 2 / (2 * σ ^ 2) = Real.log (p₂ / (p₁ * k)))
    field_simp at h1 ⊢; linarith
  have hsum_ge : m * d ≤ (d - l σ) / k + l σ := by
    have h1 : m * (d - l σ) ≤ (d - l σ) / k := by
      rw [div_eq_mul_inv, mul_comm (d - l σ)]
      exact mul_le_mul_of_nonneg_right (min_le_right 1 k⁻¹) hdl0.le
    have h2 : m * l σ ≤ l σ := mul_le_of_le_one_left hl0.le (min_le_left 1 k⁻¹)
    linarith
  have hsum_pos : 0 < (d - l σ) / k + l σ := lt_of_lt_of_le (by positivity) hsum_ge
  have hprod_abs : |(d - l σ) / k - l σ| * ((d - l σ) / k + l σ) =
      2 * |Real.log (p₂ / (p₁ * k))| * σ ^ 2 := by
    rw [← abs_of_pos hsum_pos, ← abs_mul, hdiff_sq, abs_mul, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (sq_pos_of_pos hσ)]
  rw [← mul_div_right_comm, le_div_iff₀ (by positivity : 0 < m * d)]
  exact (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)).trans hprod_abs.le

private lemma half_div_le_div_sub_sq_div {A B C u : ℝ} (hC : 0 < C)
    (hu : 0 ≤ u) (hAB : A * u ≤ B) :
    B * u / (2 * C) ≤ B * u / C - A / (2 * C) * u ^ 2 := by
  rw [le_sub_iff_add_le, div_mul_eq_mul_div, ← add_div, div_le_div_iff₀ (by positivity) hC]
  have hmul : A * u ^ 2 ≤ B * u :=
    (show A * u ^ 2 = (A * u) * u by ring) ▸ mul_le_mul_of_nonneg_right hAB hu
  nlinarith

/-- Small-scale balancing limit for a two-component Gaussian mixture on $[0, d]$:
when $l(\sigma) \in (0, d)$ equates the two Gaussian densities at scale $\sigma \to 0^+$, the
rescaled reciprocal mixture integral on $[0, d]$ converges to `Asymptotics.balanceIntegral k`. -/
theorem tendsto_twoSidedGaussianBalance {d p₁ p₂ k : ℝ}
    (hd : 0 < d) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hk : 0 < k)
    {l : ℝ → ℝ}
    (hl : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      l σ ∈ Set.Ioo 0 d ∧
      p₁ * ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (l σ) =
        p₂ * ProbabilityTheory.gaussianPDFReal 0 ⟨(k * σ) ^ 2, sq_nonneg (k * σ)⟩ (d - l σ)) :
    Filter.Tendsto
      (fun σ : ℝ ↦
        (∫ x in (0 : ℝ)..d,
          (p₁ * ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x +
            p₂ * ProbabilityTheory.gaussianPDFReal 0 ⟨(k * σ) ^ 2, sq_nonneg (k * σ)⟩ (d - x))⁻¹) /
        (Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * l σ) * Real.exp ((l σ / σ) ^ 2 / 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (balanceIntegral k)) := by
  have hk1 : 0 < k + 1 := by linarith
  have hl_lim := tendsto_l_gaussian hd hp₁ hk hl
  have hdl_lim : Tendsto (fun σ ↦ d - l σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (k * d / (k + 1))) := by
    convert tendsto_const_nhds.sub hl_lim using 1; congr 1; field_simp; ring
  have hslope_lim : Tendsto (fun σ ↦ (d - l σ) / (k ^ 2 * l σ))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / k)) := by
    convert hdl_lim.div (hl_lim.const_mul (k ^ 2)) (by positivity) using 1; field_simp
  have hev_l : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), d / (2 * (k + 1)) ≤ l σ :=
    hl_lim.eventually (le_mem_nhds (div_lt_div_of_pos_left hd (by positivity) (by linarith)))
  have hev_dl : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), k * d / (2 * (k + 1)) ≤ d - l σ :=
    hdl_lim.eventually (le_mem_nhds
      (div_lt_div_of_pos_left (mul_pos hk hd) (by positivity) (by linarith)))
  have hev_slope : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), 1 / (2 * k) ≤ (d - l σ) / (k ^ 2 * l σ) :=
    hslope_lim.eventually (le_mem_nhds
      (div_lt_div_of_pos_left zero_lt_one hk (by linarith)))
  let G : ℝ → ℝ → ℝ := fun σ w ↦
    (Real.exp (-w - σ ^ 2 / (2 * l σ ^ 2) * w ^ 2) +
      Real.exp ((d - l σ) / (k ^ 2 * l σ) * w - σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2))⁻¹
  have hev_eq : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      (∫ x in (0 : ℝ)..d,
        (p₁ * ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x +
          p₂ * ProbabilityTheory.gaussianPDFReal 0 ⟨(k * σ) ^ 2, sq_nonneg (k * σ)⟩ (d - x))⁻¹) /
      (Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * l σ) * Real.exp ((l σ / σ) ^ 2 / 2)) =
      ∫ w : ℝ, Set.indicator (Set.Ioc (-l σ ^ 2 / σ ^ 2) ((d - l σ) * l σ / σ ^ 2)) (G σ) w := by
    filter_upwards [self_mem_nhdsWithin, hl] with σ (hσ : 0 < σ) ⟨hl_mem, hbal⟩
    have hl0 : 0 < l σ := hl_mem.1
    have hdl0 : 0 < d - l σ := sub_pos.mpr hl_mem.2
    have hgauss1 : ∀ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x =
        (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2)) := fun x ↦ by
      change (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * σ ^ 2)) = _
      rw [sub_zero, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hgauss2 : ∀ x : ℝ,
        ProbabilityTheory.gaussianPDFReal 0 ⟨(k * σ) ^ 2, sq_nonneg (k * σ)⟩ x =
        (Real.sqrt (2 * Real.pi) * (k * σ))⁻¹ * Real.exp (-x ^ 2 / (2 * (k * σ) ^ 2)) := fun x ↦ by
      change (Real.sqrt (2 * Real.pi * (k * σ) ^ 2))⁻¹ *
        Real.exp (-(x - 0) ^ 2 / (2 * (k * σ) ^ 2)) = _
      rw [sub_zero, Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_pos hk hσ).le]
    let g : ℝ → ℝ := fun x ↦
      (p₁ * ((Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-x ^ 2 / (2 * σ ^ 2))) +
        p₂ * ((Real.sqrt (2 * Real.pi) * (k * σ))⁻¹ *
          Real.exp (-(d - x) ^ 2 / (2 * (k * σ) ^ 2))))⁻¹
    have hg_eq : (∫ x in (0 : ℝ)..d,
        (p₁ * ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x +
          p₂ * ProbabilityTheory.gaussianPDFReal 0 ⟨(k * σ) ^ 2, sq_nonneg (k * σ)⟩ (d - x))⁻¹) =
        ∫ x in (0 : ℝ)..d, g x :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ by
        simp only [g]; rw [hgauss1, hgauss2])
    let cσ : ℝ := p₁ * (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-l σ ^ 2 / (2 * σ ^ 2))
    have hcσ_eq2 : cσ = p₂ * (Real.sqrt (2 * Real.pi) * (k * σ))⁻¹ *
        Real.exp (-(d - l σ) ^ 2 / (2 * (k * σ) ^ 2)) := by
      rw [hgauss1, hgauss2] at hbal; simpa only [cσ, mul_assoc] using hbal
    have hpref : (Real.sqrt (2 * Real.pi) * σ ^ 3 / (p₁ * l σ) *
        Real.exp ((l σ / σ) ^ 2 / 2))⁻¹ = (σ ^ 2 / l σ)⁻¹ * cσ := by
      have hexp : Real.exp ((l σ / σ) ^ 2 / 2) = (Real.exp (-l σ ^ 2 / (2 * σ ^ 2)))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      simp only [cσ]; rw [hexp]
      have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
      field_simp
    have ha_eq1 : -l σ / (σ ^ 2 / l σ) = -l σ ^ 2 / σ ^ 2 := by field_simp
    have ha_eq2 : (d - l σ) / (σ ^ 2 / l σ) = (d - l σ) * l σ / σ ^ 2 := by field_simp
    rw [hg_eq, ← ha_eq1, ← ha_eq2]
    refine div_pref_eq_integral_indicator_Ioc g (G σ) (by positivity : 0 < σ ^ 2 / l σ)
      hl0.le hdl0.le hpref fun w _ ↦ ?_
    simp only [g, G]
    have hterm1 : cσ⁻¹ * (p₁ * (Real.sqrt (2 * Real.pi) * σ)⁻¹ *
        Real.exp (-(l σ + σ ^ 2 / l σ * w) ^ 2 / (2 * σ ^ 2))) =
        Real.exp (-w - σ ^ 2 / (2 * l σ ^ 2) * w ^ 2) :=
      inv_mul_exp_div_exp_eq rfl (by positivity)
        (by rw [← Real.exp_sub]; congr 1; field_simp; ring)
    have hterm2 : cσ⁻¹ * (p₂ * (Real.sqrt (2 * Real.pi) * (k * σ))⁻¹ *
        Real.exp (-(d - (l σ + σ ^ 2 / l σ * w)) ^ 2 / (2 * (k * σ) ^ 2))) =
        Real.exp ((d - l σ) / (k ^ 2 * l σ) * w - σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2) :=
      inv_mul_exp_div_exp_eq hcσ_eq2 (by positivity)
        (by rw [← Real.exp_sub]; congr 1; field_simp; ring)
    rw [mul_add_inv_eq]; simp only [← mul_assoc] at hterm1 hterm2 ⊢; rw [hterm1, hterm2]
  refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
  let a_dom : ℝ := min (1 / 2) (1 / (4 * k))
  have ha_dom1 : a_dom ≤ 1 / 2 := min_le_left _ _
  have ha_dom2 : a_dom ≤ 1 / (4 * k) := min_le_right _ _
  refine tendsto_twoSidedBalance_of_dom (lt_min (by norm_num) (by positivity) : 0 < a_dom)
    (fun σ ↦ Continuous.inv₀ (by fun_prop) fun w ↦ by positivity) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hl, hev_slope] with σ (hσ : 0 < σ) ⟨hl_mem, _⟩ hsl w hw
    have hl0 : 0 < l σ := hl_mem.1
    have hdl0 : 0 < d - l σ := sub_pos.mpr hl_mem.2
    refine ⟨by positivity, ?_⟩
    have hden : Real.exp (a_dom * |w|) ≤
        Real.exp (-w - σ ^ 2 / (2 * l σ ^ 2) * w ^ 2) +
          Real.exp ((d - l σ) / (k ^ 2 * l σ) * w - σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2) := by
      rcases le_total w 0 with hw0 | hw0
      · rw [abs_of_nonpos hw0]
        have h1 : σ ^ 2 * (-w) ≤ l σ ^ 2 := by
          have hlt : -l σ ^ 2 / σ ^ 2 < w := hw.1
          rw [div_lt_iff₀ (sq_pos_of_pos hσ)] at hlt; linarith
        have ha1 : a_dom * (-w) ≤ (-w) / 2 :=
          (mul_le_mul_of_nonneg_right ha_dom1 (neg_nonneg.mpr hw0)).trans_eq (by ring)
        have ha2 := half_div_le_div_sub_sq_div (sq_pos_of_pos hl0) (neg_nonneg.mpr hw0) h1
        rw [show l σ ^ 2 * (-w) / (2 * l σ ^ 2) = (-w) / 2 by field_simp,
          show l σ ^ 2 * (-w) / l σ ^ 2 = -w by field_simp,
          show (-w) ^ 2 = w ^ 2 by ring] at ha2
        linarith [Real.exp_le_exp.mpr (by linarith :
          a_dom * (-w) ≤ -w - σ ^ 2 / (2 * l σ ^ 2) * w ^ 2),
          Real.exp_pos ((d - l σ) / (k ^ 2 * l σ) * w -
            σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2)]
      · rw [abs_of_nonneg hw0]
        have h1 : σ ^ 2 * w ≤ (d - l σ) * l σ := by
          have hle : w ≤ (d - l σ) * l σ / σ ^ 2 := hw.2
          rwa [le_div_iff₀ (sq_pos_of_pos hσ), mul_comm] at hle
        have hsl2 : 1 / (4 * k) ≤ ((d - l σ) / (k ^ 2 * l σ)) / 2 := by
          rw [show (1 : ℝ) / (4 * k) = (1 / (2 * k)) / 2 by ring]
          exact div_le_div_of_nonneg_right hsl zero_le_two
        have ha1 : a_dom * w ≤ ((d - l σ) / (k ^ 2 * l σ)) * w / 2 :=
          (mul_le_mul_of_nonneg_right (ha_dom2.trans hsl2) hw0).trans_eq (by ring)
        have ha2 := half_div_le_div_sub_sq_div (by positivity : 0 < k ^ 2 * l σ ^ 2) hw0 h1
        rw [show (d - l σ) * l σ * w / (2 * (k ^ 2 * l σ ^ 2)) =
          ((d - l σ) / (k ^ 2 * l σ)) * w / 2 by field_simp,
          show (d - l σ) * l σ * w / (k ^ 2 * l σ ^ 2) =
            (d - l σ) / (k ^ 2 * l σ) * w by field_simp,
          show σ ^ 2 / (2 * (k ^ 2 * l σ ^ 2)) * w ^ 2 =
            σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2 by ring] at ha2
        linarith [Real.exp_le_exp.mpr (by linarith :
          a_dom * w ≤ (d - l σ) / (k ^ 2 * l σ) * w - σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2),
          Real.exp_pos (-w - σ ^ 2 / (2 * l σ ^ 2) * w ^ 2)]
    rw [Real.exp_neg (a_dom * |w|)]; exact inv_anti₀ (Real.exp_pos _) hden
  · exact tendsto_neg_div_atBot_of_le
      (hev_l.mono fun σ h ↦ pow_le_pow_left₀ (by positivity) h 2)
      (Eventually.of_forall fun σ ↦ sq_nonneg σ)
      (tendsto_const_div_sq_nhdsGT_zero (sq_pos_of_pos (div_pos hd (by positivity))))
  · exact tendsto_div_atTop_of_le
      (hev_dl.and hev_l |>.mono fun σ ⟨h1, h2⟩ ↦
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1))
      (Eventually.of_forall fun σ ↦ sq_nonneg σ)
      (tendsto_const_div_sq_nhdsGT_zero
        (mul_pos (div_pos (mul_pos hk hd) (by positivity)) (div_pos hd (by positivity))))
  · intro w
    have hσ_lim : Tendsto (fun σ : ℝ ↦ σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have ht1 : Tendsto (fun σ : ℝ ↦ σ ^ 2 / (2 * l σ ^ 2) * w ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using ((hσ_lim.pow 2).div ((hl_lim.pow 2).const_mul 2) (by positivity)).mul_const
        (w ^ 2)
    have ht2 : Tendsto (fun σ : ℝ ↦ (d - l σ) / (k ^ 2 * l σ) * w)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (w / k)) := by
      simpa [div_eq_mul_inv, mul_comm] using hslope_lim.mul_const w
    have ht3 : Tendsto (fun σ : ℝ ↦ σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using ((hσ_lim.pow 2).div ((hl_lim.pow 2).const_mul (2 * k ^ 2))
        (by positivity)).mul_const (w ^ 2)
    have hsub1 : Tendsto (fun σ : ℝ ↦ -w - σ ^ 2 / (2 * l σ ^ 2) * w ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-w)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := -w)).sub ht1
    have hsub2 : Tendsto
        (fun σ : ℝ ↦ (d - l σ) / (k ^ 2 * l σ) * w - σ ^ 2 / (2 * k ^ 2 * l σ ^ 2) * w ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (w / k)) := by
      simpa only [sub_zero] using ht2.sub ht3
    exact (((Real.continuous_exp.tendsto (-w)).comp hsub1).add
      ((Real.continuous_exp.tendsto (w / k)).comp hsub2)).inv₀
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

private lemma tendsto_l_laplace {d p₁ p₂ k : ℝ}
    (hp₁ : 0 < p₁) (hk : 0 < k) {l : ℝ → ℝ}
    (hl : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      l σ ∈ Set.Ioo 0 d ∧
      p₁ * TauCeti.Probability.laplacePDFReal 0 σ (l σ) =
        p₂ * TauCeti.Probability.laplacePDFReal 0 (k * σ) (d - l σ)) :
    Tendsto l (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (d / (k + 1))) := by
  refine tendsto_l_balance_of_pow hk (by norm_num : 0 < 1)
    (K := |Real.log (p₂ / (p₁ * k))|) ?_
  filter_upwards [self_mem_nhdsWithin, hl] with σ (hσ : 0 < σ) ⟨hl_mem, hbal⟩
  rw [TauCeti.Probability.laplacePDFReal_of_pos hσ,
    TauCeti.Probability.laplacePDFReal_of_pos (mul_pos hk hσ), sub_zero, sub_zero,
    abs_of_pos hl_mem.1, abs_of_pos (sub_pos.mpr hl_mem.2)] at hbal
  have hexp_eq : Real.exp ((d - l σ) / (k * σ) - l σ / σ) = p₂ / (p₁ * k) := by
    have h1 : p₁ * Real.exp (-l σ / σ) = (p₂ / k) * Real.exp (-(d - l σ) / (k * σ)) := by
      have hmul := congrArg (· * (2 * σ)) hbal
      field_simp at hmul ⊢; linarith
    rw [Real.exp_sub]
    rw [neg_div, Real.exp_neg] at h1
    rw [neg_div, Real.exp_neg] at h1
    field_simp at h1 ⊢; linarith
  have hdiff : (d - l σ) / k - l σ = Real.log (p₂ / (p₁ * k)) * σ := by
    have h1 := congrArg (· * σ) (by rw [← hexp_eq, Real.log_exp] :
      (d - l σ) / (k * σ) - l σ / σ = Real.log (p₂ / (p₁ * k)))
    field_simp at h1 ⊢; linarith
  rw [hdiff, pow_one, abs_mul, abs_of_pos hσ]

/-- Small-scale balancing limit for a two-component Laplace mixture on $[0, d]$:
when $l(\sigma) \in (0, d)$ equates the two Laplace densities at scale $\sigma \to 0^+$, the
rescaled reciprocal mixture integral on $[0, d]$ converges to `Asymptotics.balanceIntegral k`. -/
theorem tendsto_twoSidedLaplaceBalance {d p₁ p₂ k : ℝ}
    (hd : 0 < d) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hk : 0 < k)
    {l : ℝ → ℝ}
    (hl : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      l σ ∈ Set.Ioo 0 d ∧
      p₁ * TauCeti.Probability.laplacePDFReal 0 σ (l σ) =
        p₂ * TauCeti.Probability.laplacePDFReal 0 (k * σ) (d - l σ)) :
    Filter.Tendsto
      (fun σ : ℝ ↦
        (∫ x in (0 : ℝ)..d,
          (p₁ * TauCeti.Probability.laplacePDFReal 0 σ x +
            p₂ * TauCeti.Probability.laplacePDFReal 0 (k * σ) (d - x))⁻¹) /
        (2 * σ ^ 2 / p₁ * Real.exp (l σ / σ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (balanceIntegral k)) := by
  have hk1 : 0 < k + 1 := by linarith
  have hl_lim := tendsto_l_laplace hp₁ hk hl
  have hdl_lim : Tendsto (fun σ ↦ d - l σ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (k * d / (k + 1))) := by
    convert tendsto_const_nhds.sub hl_lim using 1; congr 1; field_simp; ring
  have hev_l : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), d / (2 * (k + 1)) ≤ l σ :=
    hl_lim.eventually (le_mem_nhds (div_lt_div_of_pos_left hd (by positivity) (by linarith)))
  have hev_dl : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0), k * d / (2 * (k + 1)) ≤ d - l σ :=
    hdl_lim.eventually (le_mem_nhds
      (div_lt_div_of_pos_left (mul_pos hk hd) (by positivity) (by linarith)))
  let G : ℝ → ℝ := fun w ↦ (Real.exp (-w) + Real.exp (w / k))⁻¹
  have hev_eq : ∀ᶠ σ in nhdsWithin 0 (Set.Ioi 0),
      (∫ x in (0 : ℝ)..d,
        (p₁ * TauCeti.Probability.laplacePDFReal 0 σ x +
          p₂ * TauCeti.Probability.laplacePDFReal 0 (k * σ) (d - x))⁻¹) /
      (2 * σ ^ 2 / p₁ * Real.exp (l σ / σ)) =
      ∫ w : ℝ, Set.indicator (Set.Ioc (-l σ / σ) ((d - l σ) / σ)) G w := by
    filter_upwards [self_mem_nhdsWithin, hl] with σ (hσ : 0 < σ) ⟨hl_mem, hbal⟩
    have hl0 : 0 < l σ := hl_mem.1
    have hdl0 : 0 < d - l σ := sub_pos.mpr hl_mem.2
    let g : ℝ → ℝ := fun x ↦
      (p₁ * TauCeti.Probability.laplacePDFReal 0 σ x +
        p₂ * TauCeti.Probability.laplacePDFReal 0 (k * σ) (d - x))⁻¹
    let cσ : ℝ := p₁ * (2 * σ)⁻¹ * Real.exp (-l σ / σ)
    have hcσ_eq2 : cσ = p₂ * (2 * (k * σ))⁻¹ * Real.exp (-(d - l σ) / (k * σ)) := by
      simpa only [cσ, TauCeti.Probability.laplacePDFReal_of_pos hσ,
        TauCeti.Probability.laplacePDFReal_of_pos (mul_pos hk hσ), sub_zero,
        abs_of_pos hl0, abs_of_pos hdl0, mul_assoc] using hbal
    have hpref : (2 * σ ^ 2 / p₁ * Real.exp (l σ / σ))⁻¹ = σ⁻¹ * cσ := by
      have hexp : Real.exp (l σ / σ) = (Real.exp (-l σ / σ))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      simp only [cσ]; rw [hexp]; field_simp
    refine div_pref_eq_integral_indicator_Ioc g G hσ hl0.le hdl0.le hpref fun w hw ↦ ?_
    have hx_nn : 0 ≤ l σ + σ * w := by
      have hlt : -l σ / σ < w := hw.1
      rw [div_lt_iff₀ hσ] at hlt; linarith
    have hdx_nn : 0 ≤ d - (l σ + σ * w) := by
      have hle : w ≤ (d - l σ) / σ := hw.2
      rw [le_div_iff₀ hσ] at hle; linarith
    simp only [g, G]
    rw [TauCeti.Probability.laplacePDFReal_of_pos hσ,
      TauCeti.Probability.laplacePDFReal_of_pos (mul_pos hk hσ), sub_zero, sub_zero,
      abs_of_nonneg hx_nn, abs_of_nonneg hdx_nn]
    have hterm1 : cσ⁻¹ * (p₁ * (2 * σ)⁻¹ * Real.exp (-(l σ + σ * w) / σ)) =
        Real.exp (-w) :=
      inv_mul_exp_div_exp_eq rfl (by positivity)
        (by rw [← Real.exp_sub]; congr 1; field_simp; ring)
    have hterm2 : cσ⁻¹ * (p₂ * (2 * (k * σ))⁻¹ *
        Real.exp (-(d - (l σ + σ * w)) / (k * σ))) = Real.exp (w / k) :=
      inv_mul_exp_div_exp_eq hcσ_eq2 (by positivity)
        (by rw [← Real.exp_sub]; congr 1; field_simp; ring)
    rw [mul_add_inv_eq]; simp only [← mul_assoc] at hterm1 hterm2 ⊢; rw [hterm1, hterm2]
  refine Tendsto.congr' (EventuallyEq.symm hev_eq) ?_
  let M : ℝ := max 1 k
  refine tendsto_twoSidedBalance_of_dom (by positivity : 0 < (1 : ℝ) / (2 * M))
    (fun _ ↦ Continuous.inv₀ (by fun_prop) fun w ↦ by positivity)
    (Eventually.of_forall fun σ w _ ↦ ⟨by positivity,
      sum_exp_inv_le_exp_neg_mul_abs hk (le_max_right 1 k) (le_max_left 1 k) w⟩)
    (tendsto_neg_div_atBot_of_le hev_l (Filter.Eventually.mono self_mem_nhdsWithin fun _ h ↦ h.le)
      (tendsto_const_div_nhdsGT_zero (div_pos hd (by positivity))))
    (tendsto_div_atTop_of_le hev_dl (Filter.Eventually.mono self_mem_nhdsWithin fun _ h ↦ h.le)
      (tendsto_const_div_nhdsGT_zero (div_pos (mul_pos hk hd) (by positivity))))
    (fun _ ↦ tendsto_const_nhds)

end TwoSidedBalance

end Asymptotics
