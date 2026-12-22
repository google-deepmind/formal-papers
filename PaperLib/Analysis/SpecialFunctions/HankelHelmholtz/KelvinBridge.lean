module

public import PaperLib.Analysis.CylinderFunction.Hankel
public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.HankelHelmholtz.FundSol

import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.Wronskian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Kelvin–Hankel Analytic Continuation Bridge and Scaled 2D Helmholtz Fundamental Solution

Slit-plane analytic continuation `Complex.besselKSlit` of Macdonald's function `Complex.besselK`
to `Complex.slitPlane` via `Complex.hankelH1` and `Complex.hankelH2`, together with the scaled and
translated 2D outgoing Helmholtz fundamental solution in tempered distributions:

1. **Slit-plane analytic continuation of Macdonald's function**: `Complex.besselKSlit` on
   `Complex.slitPlane`, agreeing with `Complex.besselK` on `{z : ℂ | 0 < z.re}` and continuing
   across the imaginary axis via `Complex.hankelH1` on `{z | z.im < 0}` and `Complex.hankelH2`
   on `{z | 0 < z.im}`, together with `Complex.analyticOnNhd_besselKSlit`,
   `Complex.differentiableOn_besselKSlit`, `Complex.hasDerivAt_besselKSlit_zero`,
   negative-imaginary axis evaluations (`Complex.besselKSlit_zero_neg_I_mul`,
   `Complex.besselKSlit_one_neg_I_mul`, `Complex.hasDerivAt_besselKSlit_zero_neg_I_mul`), and the
   limiting absorption boundary limit `Complex.tendsto_besselK_sub_I_mul_nhdsGT_zero`.
2. **Scaled and translated 2D outgoing Helmholtz fundamental solution**:
   `TemperedDistribution.helmholtzFundSol2DScaled`, its `besselKSlit` Kelvin representation,
   Schwartz integrability, `TemperedDistribution.helmholtzFundSol2DScaledTempered`, the
   distributional PDE `(-Δ - k²) Φ_{k, ξ} = δ_ξ`, and the physical parameter Helmholtz pairing
   identity `TemperedDistribution.integral_helmholtz_op_mul_fundSol2DScaled`.
3. **Non-vacuity and sharpness witnesses**: `Complex.besselKSlit_zero_neg_I_ne_zero`,
   `Complex.besselK_zero_neg_I_eq_zero`, `TemperedDistribution.helmholtzFundSol2DScaled_ne_zero`,
   and `TemperedDistribution.helmholtzFundSol2DScaled_single_ne_zero`.

## Main declarations

* `Complex.besselKSlit`, `Complex.besselKSlit_def`, `Complex.besselKSlit_zero`,
  `Complex.besselKSlit_of_re_pos`, `Complex.besselK_eq_hankelH1_of_re_pos`,
  `Complex.besselK_eq_hankelH2_of_re_pos`, `Complex.besselKSlit_eq_hankelH1_of_im_neg`,
  `Complex.besselKSlit_eq_hankelH2_of_im_pos`, `Complex.besselKSlit_neg_left`,
  `Complex.analyticOnNhd_besselKSlit`, `Complex.differentiableOn_besselKSlit`,
  `Complex.hasDerivAt_besselKSlit`, `Complex.hasDerivAt_besselKSlit_zero`,
  `Complex.deriv_besselKSlit_zero`, `Complex.besselKSlit_zero_neg_I_mul`,
  `Complex.besselKSlit_one_neg_I_mul`, `Complex.hasDerivAt_besselKSlit_zero_neg_I_mul`,
  `Complex.tendsto_besselK_sub_I_mul_nhdsGT_zero`.
* `TemperedDistribution.helmholtzFundSol2DScaled`,
  `TemperedDistribution.helmholtzFundSol2DScaled_def`,
  `TemperedDistribution.helmholtzFundSol2DScaled_symm`,
  `TemperedDistribution.helmholtzFundSol2DScaled_one_zero`,
  `TemperedDistribution.helmholtzFundSol2DScaled_eq_besselKSlit`,
  `TemperedDistribution.integrable_schwartz_mul_helmholtzFundSol2DScaled`,
  `TemperedDistribution.helmholtzFundSol2DScaledTempered`,
  `TemperedDistribution.helmholtzFundSol2DScaledTempered_apply`,
  `TemperedDistribution.neg_laplacian_sub_sq_helmholtzFundSol2DScaledTempered`,
  `TemperedDistribution.integral_helmholtz_op_mul_fundSol2DScaled`.
* `Complex.besselKSlit_zero_neg_I_ne_zero`, `Complex.besselK_zero_neg_I_eq_zero`,
  `TemperedDistribution.helmholtzFundSol2DScaled_ne_zero`,
  `TemperedDistribution.helmholtzFundSol2DScaled_single_ne_zero`.

## References

* Tsviatko V. Rangelov, George D. Manolis, Petia S. Dineva, *Half-plane Green`s function for
  anti-plane elastic 1D hexagonal QCs*, arXiv:2511.13354 (2025) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Laplacian MeasureTheory Metric Set Topology
open scoped NNReal Real SchwartzMap

/-! ### Section 1: Slit-Plane Analytic Continuation of Macdonald's Function `Complex.besselK` -/

namespace Complex

private lemma besselY_natCast_ofReal_aux (m : ℕ) {x : ℝ} (hx : 0 < x) :
    besselY (m : ℂ) (x : ℂ) = (Real.besselYInt m x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hsum_add := (Real.hasSum_deriv_order_besselJ_natCast hx m).add
    (Real.hasSum_deriv_order_besselJ_neg_natCast hx m)
  have hsum_rhs := ((Real.hasSum_besselJ_natCast m x).mul_left
    (2 * (Real.log (x / 2) + Real.eulerMascheroniConstant))).sub (Real.hasSum_besselYSeriesNat m x)
  have hsum_eq :
      deriv (fun t : ℝ ↦ Real.besselJ t x) m +
        ((-1 : ℝ) ^ m * deriv (fun t : ℝ ↦ Real.besselJ t x) (-(m : ℝ)) +
          Real.besselYSingularNat m x) =
      2 * (Real.log (x / 2) + Real.eulerMascheroniConstant) * Real.besselJ m x -
        Real.besselYSeriesNat m x := by
    rw [Real.besselYSingularNat_def]
    refine hsum_add.unique (hsum_rhs.congr_fun fun j ↦ ?_)
    ring
  have hreal : Real.besselYInt m x = (1 / Real.pi) *
      (deriv (fun t : ℝ ↦ Real.besselJ t x) m +
        (-1 : ℝ) ^ m * deriv (fun t : ℝ ↦ Real.besselJ t x) (-(m : ℝ))) := by
    rw [Real.besselYInt_natCast_of_pos m hx]
    linear_combination -(1 / Real.pi) * hsum_eq
  have hc := congrArg ofReal hreal
  rw [ofReal_mul, ofReal_div, ofReal_one, ofReal_add, ofReal_mul, ofReal_pow, ofReal_neg,
    ofReal_one, Real.deriv_besselJ_order_ofReal hx (m : ℝ),
    Real.deriv_besselJ_order_ofReal hx (-(m : ℝ)), ofReal_natCast, ofReal_neg, ofReal_natCast] at hc
  rw [← Int.cast_natCast m, besselY_intCast (m : ℤ) hx0, Int.cast_natCast, zpow_natCast, hc]

private lemma besselY_intCast_ofReal_aux (n : ℤ) {x : ℝ} (hx : 0 < x) :
    besselY (n : ℂ) (x : ℂ) = (Real.besselYInt n x : ℂ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using besselY_natCast_ofReal_aux m hx
  · have hm : (( -(m : ℤ) : ℤ) : ℂ) = -((m : ℤ) : ℂ) := by push_cast; ring
    rw [besselY_neg_int, Real.besselYInt_neg_int, ofReal_mul, ofReal_zpow, ofReal_neg, ofReal_one,
      Int.cast_natCast, besselY_natCast_ofReal_aux m hx]

private lemma hankelH1_intCast_ofReal_aux (n : ℤ) {x : ℝ} (hx : 0 < x) :
    hankelH1 (n : ℂ) (x : ℂ) = hankelH1Int n x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [hankelH1_eq _ hx0, hankelH1Int_def, Real.ofReal_besselJ_intCast,
    besselY_intCast_ofReal_aux n hx]

/-- Slit-plane analytic continuation `Complex.besselKSlit` of Macdonald's function `Complex.besselK`
to `Complex.slitPlane`, agreeing with `besselK ν z` for `0 < z.re` and continuing across the
imaginary axis via `hankelH1 ν (I * z)` (`z.im < 0`) and `hankelH2 ν (-I * z)` (`0 < z.im`),
totalized to `0` on `(-∞, 0]`. -/
@[pp_nodot]
def besselKSlit (ν : ℝ) (z : ℂ) : ℂ :=
  if 0 < z.re then besselK ν z
  else if z.im < 0 then
    (I * Real.pi / 2) * exp (I * Real.pi * ν / 2) * hankelH1 ν (I * z)
  else if 0 < z.im then
    -(I * Real.pi / 2) * exp (-I * Real.pi * ν / 2) * hankelH2 ν (-I * z)
  else 0

/-- Definitional unfolding of `Complex.besselKSlit`. -/
theorem besselKSlit_def (ν : ℝ) (z : ℂ) :
    besselKSlit ν z =
      if 0 < z.re then besselK ν z
      else if z.im < 0 then
        (I * Real.pi / 2) * exp (I * Real.pi * ν / 2) * hankelH1 ν (I * z)
      else if 0 < z.im then
        -(I * Real.pi / 2) * exp (-I * Real.pi * ν / 2) * hankelH2 ν (-I * z)
      else 0 := by rfl

/-- Totalized value `Complex.besselKSlit ν 0 = 0`. -/
@[simp, grind =]
theorem besselKSlit_zero (ν : ℝ) : besselKSlit ν 0 = 0 := by
  simp [besselKSlit_def]

/-- Agreement of `Complex.besselKSlit` with `Complex.besselK` on the right half-plane
`{z : ℂ | 0 < z.re}`. -/
@[simp, grind =]
theorem besselKSlit_of_re_pos (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselKSlit ν z = besselK ν z := by
  simp [besselKSlit_def, hz]

private lemma besselJ_I_mul_of_re_pos (μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselJ μ (I * z) = exp (I * Real.pi * μ / 2) * besselI μ z := by
  have hw_re : 0 < (z / 2).re := by simp [hz]
  have hw0 : z / 2 ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  have harg_w := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))
  have hmem : arg I + arg (z / 2) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [arg_I]
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hlog : log (I * (z / 2)) = Real.pi / 2 * I + log (z / 2) := by
    rw [log_mul I_ne_zero hw0 hmem, log_I]
  have hcpow : (I * z / 2) ^ μ = exp (I * Real.pi * μ / 2) * (z / 2) ^ μ := by
    rw [show I * z / 2 = I * (z / 2) by ring, cpow_def_of_ne_zero (mul_ne_zero I_ne_zero hw0),
      cpow_def_of_ne_zero hw0, hlog, add_mul, exp_add]
    congr 1; congr 1; ring
  have hsq : -((I * z / 2) ^ 2) = (z / 2) ^ 2 := by ring_nf; rw [I_sq]; ring
  rw [besselJ_def, besselI_def]
  dsimp only
  rw [hcpow, hsq]; ring

private lemma besselJ_neg_I_mul_of_re_pos (μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselJ μ (-I * z) = exp (-I * Real.pi * μ / 2) * besselI μ z := by
  have hw_re : 0 < (z / 2).re := by simp [hz]
  have hw0 : z / 2 ≠ 0 := fun h0 ↦ by simp [h0] at hw_re
  have harg_w := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re))
  have hmem : arg (-I) + arg (z / 2) ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [arg_neg_I]
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hlog : log (-I * (z / 2)) = -(Real.pi / 2) * I + log (z / 2) := by
    rw [log_mul (neg_ne_zero.mpr I_ne_zero) hw0 hmem, log_neg_I]
  have hcpow : (-I * z / 2) ^ μ = exp (-I * Real.pi * μ / 2) * (z / 2) ^ μ := by
    rw [show -I * z / 2 = -I * (z / 2) by ring,
      cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw0),
      cpow_def_of_ne_zero hw0, hlog, add_mul, exp_add]
    congr 1; congr 1; ring
  have hsq : -((-I * z / 2) ^ 2) = (z / 2) ^ 2 := by ring_nf; rw [I_sq]; ring
  rw [besselJ_def, besselI_def]
  dsimp only
  rw [hcpow, hsq]; ring

private lemma continuous_besselK_order {z : ℂ} (hz : 0 < z.re) :
    Continuous (fun ν : ℝ ↦ besselK ν z) := by
  rw [continuous_iff_continuousAt]
  intro ν₀
  let F : ℝ → ℝ → ℂ := fun ν t ↦ exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ)
  let bound : ℝ → ℝ := fun t ↦ Real.exp (-z.re * Real.cosh t) * Real.cosh ((|ν₀| + 1) * t)
  have hF_meas : ∀ᶠ ν in 𝓝 ν₀, AEStronglyMeasurable (F ν) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun ν ↦ (by fun_prop : Continuous (F ν)).aestronglyMeasurable
  have h_bound : ∀ᶠ ν in 𝓝 ν₀, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ‖F ν t‖ ≤ bound t := by
    filter_upwards [Metric.ball_mem_nhds ν₀ zero_lt_one] with ν hν
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hν_abs : |ν| ≤ |ν₀| + 1 := by
      have hdist : |ν - ν₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hν
      calc |ν| = |(ν - ν₀) + ν₀| := by ring_nf
        _ ≤ |ν - ν₀| + |ν₀| := abs_add_le _ _
        _ ≤ 1 + |ν₀| := by linarith
        _ = |ν₀| + 1 := by ring
    have hcosh : Real.cosh (ν * t) ≤ Real.cosh ((|ν₀| + 1) * t) := by
      rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_pos ht,
        abs_of_nonneg (by positivity : 0 ≤ |ν₀| + 1)]
      exact mul_le_mul_of_nonneg_right hν_abs ht.le
    have hnorm : ‖F ν t‖ = Real.exp (-z.re * Real.cosh t) * Real.cosh (ν * t) := by
      dsimp only [F]
      rw [norm_mul, Complex.norm_exp, norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.cosh_pos _)]
      simp
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
  have h_cont : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ContinuousAt (fun ν : ℝ ↦ F ν t) ν₀ :=
    ae_of_all _ fun t ↦ (by fun_prop : Continuous fun ν : ℝ ↦ F ν t).continuousAt
  simpa only [besselK_def] using continuousAt_of_dominated hF_meas h_bound
    (Real.integrableOn_exp_neg_mul_cosh_mul_cosh (|ν₀| + 1) hz) h_cont

private lemma dense_sin_pi_mul_ne_zero : Dense {ν : ℝ | Real.sin (Real.pi * ν) ≠ 0} := by
  rw [Metric.dense_iff]
  intro ν r hr
  by_cases hsin : Real.sin (Real.pi * ν) = 0
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hνk : ν = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hk)
    let δ : ℝ := min (r / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hr) (by norm_num)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨ν + δ, ?_, ?_⟩
    · rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · intro hsin'
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin'
      have hνm : ν + δ = (m : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination -hm)
      have hdiff : ((m - k : ℤ) : ℝ) = δ := by push_cast; linarith
      have h0 : (0 : ℤ) < m - k := by
        exact_mod_cast (by linarith : (0 : ℝ) < ((m - k : ℤ) : ℝ))
      have h1 : m - k < 1 := by
        exact_mod_cast (by linarith : ((m - k : ℤ) : ℝ) < (1 : ℝ))
      omega
  · exact ⟨ν, mem_ball_self hr, hsin⟩

/-- Overlap identity on `{z : ℂ | 0 < z.re}` expressing `Complex.besselK ν z` in terms of
`Complex.hankelH1 ν (I * z)` for all real orders `ν : ℝ`. -/
theorem besselK_eq_hankelH1_of_re_pos (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = (I * Real.pi / 2) * exp (I * Real.pi * ν / 2) * hankelH1 ν (I * z) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hIz0 : I * z ≠ 0 := mul_ne_zero I_ne_zero hz0
  have hf : Continuous (fun μ : ℝ ↦ besselK μ z) := continuous_besselK_order hz
  have hg : Continuous (fun μ : ℝ ↦
      (I * Real.pi / 2) * exp (I * Real.pi * (μ : ℂ) / 2) * hankelH1 (μ : ℂ) (I * z)) :=
    (continuous_const.mul
      (Continuous.cexp (continuous_const.mul continuous_ofReal |>.div_const 2))).mul
      ((differentiable_hankelH1_order hIz0).continuous.comp continuous_ofReal)
  refine congrFun (hf.ext_on dense_sin_pi_mul_ne_zero hg
    fun μ (hsin : Real.sin (Real.pi * μ) ≠ 0) ↦ ?_) ν
  dsimp only
  have hsinC : sin ((Real.pi : ℂ) * (μ : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr hsin
  rw [besselK_eq_pi_div_two_mul_sin hsin hz, hankelH1_eq_of_sin_ne_zero hIz0 hsinC,
    besselJ_I_mul_of_re_pos (-(μ : ℂ)) hz, besselJ_I_mul_of_re_pos (μ : ℂ) hz]
  have hnum : exp (I * Real.pi * (μ : ℂ) / 2) *
      (exp (I * Real.pi * -(μ : ℂ) / 2) * besselI (-(μ : ℂ)) z -
        exp (-I * Real.pi * (μ : ℂ)) *
          (exp (I * Real.pi * (μ : ℂ) / 2) * besselI (μ : ℂ) z)) =
      besselI (-(μ : ℂ)) z - besselI (μ : ℂ) z := by
    rw [mul_sub, ← mul_assoc, ← exp_add,
      show I * Real.pi * (μ : ℂ) / 2 + I * Real.pi * -(μ : ℂ) / 2 = 0 by ring, exp_zero, one_mul,
      ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add,
      show I * Real.pi * (μ : ℂ) / 2 + -I * Real.pi * (μ : ℂ) +
        I * Real.pi * (μ : ℂ) / 2 = 0 by ring, exp_zero, one_mul]
  rw [mul_assoc (I * (Real.pi : ℂ) / 2), mul_div_assoc', hnum]
  field_simp [hsinC, I_ne_zero]

/-- Overlap identity on `{z : ℂ | 0 < z.re}` expressing `Complex.besselK ν z` in terms of
`Complex.hankelH2 ν (-I * z)` for all real orders `ν : ℝ`. -/
theorem besselK_eq_hankelH2_of_re_pos (ν : ℝ) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = -(I * Real.pi / 2) * exp (-I * Real.pi * ν / 2) * hankelH2 ν (-I * z) := by
  have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz
  have hmIz0 : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz0
  have hf : Continuous (fun μ : ℝ ↦ besselK μ z) := continuous_besselK_order hz
  have hg : Continuous (fun μ : ℝ ↦
      -(I * Real.pi / 2) * exp (-I * Real.pi * (μ : ℂ) / 2) * hankelH2 (μ : ℂ) (-I * z)) :=
    (continuous_const.mul
      (Continuous.cexp (continuous_const.mul continuous_ofReal |>.div_const 2))).mul
      ((differentiable_hankelH2_order hmIz0).continuous.comp continuous_ofReal)
  refine congrFun (hf.ext_on dense_sin_pi_mul_ne_zero hg
    fun μ (hsin : Real.sin (Real.pi * μ) ≠ 0) ↦ ?_) ν
  dsimp only
  have hsinC : sin ((Real.pi : ℂ) * (μ : ℂ)) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]; exact ofReal_ne_zero.mpr hsin
  rw [besselK_eq_pi_div_two_mul_sin hsin hz, hankelH2_eq_of_sin_ne_zero hmIz0 hsinC,
    besselJ_neg_I_mul_of_re_pos (-(μ : ℂ)) hz, besselJ_neg_I_mul_of_re_pos (μ : ℂ) hz]
  have hnum : exp (-I * Real.pi * (μ : ℂ) / 2) *
      (exp (I * Real.pi * (μ : ℂ)) *
          (exp (-I * Real.pi * (μ : ℂ) / 2) * besselI (μ : ℂ) z) -
        exp (-I * Real.pi * -(μ : ℂ) / 2) * besselI (-(μ : ℂ)) z) =
      besselI (μ : ℂ) z - besselI (-(μ : ℂ)) z := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add,
      show -I * Real.pi * (μ : ℂ) / 2 + I * Real.pi * (μ : ℂ) +
        -I * Real.pi * (μ : ℂ) / 2 = 0 by ring, exp_zero, one_mul,
      ← mul_assoc, ← exp_add,
      show -I * Real.pi * (μ : ℂ) / 2 + -I * Real.pi * -(μ : ℂ) / 2 = 0 by ring, exp_zero, one_mul]
  rw [mul_assoc (-(I * (Real.pi : ℂ) / 2)), mul_div_assoc', hnum]
  field_simp [hsinC, I_ne_zero]
  ring

/-- Representation of `Complex.besselKSlit` on the entire lower half-plane `{z : ℂ | z.im < 0}`
via `Complex.hankelH1`. -/
theorem besselKSlit_eq_hankelH1_of_im_neg (ν : ℝ) {z : ℂ} (hz : z.im < 0) :
    besselKSlit ν z = (I * Real.pi / 2) * exp (I * Real.pi * ν / 2) * hankelH1 ν (I * z) := by
  by_cases hre : 0 < z.re
  · rw [besselKSlit_of_re_pos ν hre, besselK_eq_hankelH1_of_re_pos ν hre]
  · simp [besselKSlit_def, hre, hz]

/-- Representation of `Complex.besselKSlit` on the entire upper half-plane `{z : ℂ | 0 < z.im}`
via `Complex.hankelH2`. -/
theorem besselKSlit_eq_hankelH2_of_im_pos (ν : ℝ) {z : ℂ} (hz : 0 < z.im) :
    besselKSlit ν z = -(I * Real.pi / 2) * exp (-I * Real.pi * ν / 2) * hankelH2 ν (-I * z) := by
  by_cases hre : 0 < z.re
  · rw [besselKSlit_of_re_pos ν hre, besselK_eq_hankelH2_of_re_pos ν hre]
  · simp [besselKSlit_def, hre, hz, hz.not_gt]

/-- Order reflection symmetry `Complex.besselKSlit (-ν) z = Complex.besselKSlit ν z`. -/
@[simp, grind =]
theorem besselKSlit_neg_left (ν : ℝ) (z : ℂ) : besselKSlit (-ν) z = besselKSlit ν z := by
  by_cases hre : 0 < z.re
  · simp [hre]
  by_cases him_neg : z.im < 0
  · rw [besselKSlit_eq_hankelH1_of_im_neg (-ν) him_neg,
      besselKSlit_eq_hankelH1_of_im_neg ν him_neg]
    have hIz0 : I * z ≠ 0 := mul_ne_zero I_ne_zero (fun h0 ↦ by simp [h0] at him_neg)
    rw [ofReal_neg, hankelH1_neg_order (ν : ℂ) hIz0]
    have hexp : exp (I * Real.pi * -(ν : ℂ) / 2) * exp (I * Real.pi * (ν : ℂ)) =
        exp (I * Real.pi * (ν : ℂ) / 2) := by
      rw [← exp_add]; congr 1; ring
    linear_combination (I * (Real.pi : ℂ) / 2) * hankelH1 (ν : ℂ) (I * z) * hexp
  by_cases him_pos : 0 < z.im
  · rw [besselKSlit_eq_hankelH2_of_im_pos (-ν) him_pos,
      besselKSlit_eq_hankelH2_of_im_pos ν him_pos]
    have hmIz0 : -I * z ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun h0 ↦ by simp [h0] at him_pos)
    rw [ofReal_neg, hankelH2_neg_order (ν : ℂ) hmIz0]
    have hexp : exp (-I * Real.pi * -(ν : ℂ) / 2) * exp (-I * Real.pi * (ν : ℂ)) =
        exp (-I * Real.pi * (ν : ℂ) / 2) := by
      rw [← exp_add]; congr 1; ring
    linear_combination -(I * (Real.pi : ℂ) / 2) * hankelH2 (ν : ℂ) (-I * z) * hexp
  · simp [besselKSlit_def, hre, him_neg, him_pos]

/-- `Complex.besselKSlit ν` is `ℂ`-analytic on `Complex.slitPlane` for every real order `ν : ℝ`. -/
@[fun_prop]
theorem analyticOnNhd_besselKSlit (ν : ℝ) : AnalyticOnNhd ℂ (besselKSlit ν) slitPlane := by
  intro z hz
  rcases mem_slitPlane_iff.mp hz with hre | him
  · have hev : besselKSlit ν =ᶠ[𝓝 z] besselK ν := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hre] with w hw
      exact besselKSlit_of_re_pos ν hw
    exact (analyticAt_besselK ν hre).congr hev.symm
  · rcases lt_or_gt_of_ne him with him_neg | him_pos
    · have hev : besselKSlit ν =ᶠ[𝓝 z] fun w : ℂ ↦
          (I * Real.pi / 2) * exp (I * Real.pi * ν / 2) * hankelH1 ν (I * w) := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds him_neg] with w hw
        exact besselKSlit_eq_hankelH1_of_im_neg ν hw
      have hIz : I * z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp [him_neg]))
      have han : AnalyticAt ℂ (fun w : ℂ ↦
          (I * Real.pi / 2) * exp (I * Real.pi * ν / 2) * hankelH1 ν (I * w)) z :=
        analyticAt_const.mul ((analyticOnNhd_hankelH1 (ν : ℂ) (I * z) hIz).comp
          (analyticAt_const.mul analyticAt_id))
      exact han.congr hev.symm
    · have hev : besselKSlit ν =ᶠ[𝓝 z] fun w : ℂ ↦
          -(I * Real.pi / 2) * exp (-I * Real.pi * ν / 2) * hankelH2 ν (-I * w) := by
        filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds him_pos] with w hw
        exact besselKSlit_eq_hankelH2_of_im_pos ν hw
      have hmIz : -I * z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp [him_pos]))
      have han : AnalyticAt ℂ (fun w : ℂ ↦
          -(I * Real.pi / 2) * exp (-I * Real.pi * ν / 2) * hankelH2 ν (-I * w)) z :=
        analyticAt_const.mul ((analyticOnNhd_hankelH2 (ν : ℂ) (-I * z) hmIz).comp
          (analyticAt_const.mul analyticAt_id))
      exact han.congr hev.symm

/-- `Complex.besselKSlit ν` is complex-differentiable on `Complex.slitPlane`. -/
@[fun_prop]
theorem differentiableOn_besselKSlit (ν : ℝ) : DifferentiableOn ℂ (besselKSlit ν) slitPlane :=
  (analyticOnNhd_besselKSlit ν).differentiableOn

/-- Order-raising complex derivative of `Complex.besselKSlit ν` on `Complex.slitPlane`:
`K_ν'(z) = (ν / z) K_ν(z) - K_{ν + 1}(z)`. -/
theorem hasDerivAt_besselKSlit (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselKSlit ν) ((ν : ℂ) / z * besselKSlit ν z - besselKSlit (ν + 1) z) z := by
  have hpre : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected
      (by simp [mem_slitPlane_iff])).isConnected.isPreconnected
  have hanL : AnalyticOnNhd ℂ (deriv (besselKSlit ν)) slitPlane :=
    fun w hw ↦ (analyticOnNhd_besselKSlit ν w hw).deriv
  have hanR : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (ν : ℂ) / w * besselKSlit ν w - besselKSlit (ν + 1) w) slitPlane := by
    intro w hw
    exact ((analyticAt_const.div analyticAt_id (slitPlane_ne_zero hw)).mul
      (analyticOnNhd_besselKSlit ν w hw)).sub (analyticOnNhd_besselKSlit (ν + 1) w hw)
  have hev1 : deriv (besselKSlit ν) =ᶠ[𝓝 (1 : ℂ)]
      fun w : ℂ ↦ (ν : ℂ) / w * besselKSlit ν w - besselKSlit (ν + 1) w := by
    have h1_re : (0 : ℝ) < (1 : ℂ).re := by simp
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h1_re] with w hw
    have hev_w : besselKSlit ν =ᶠ[𝓝 w] besselK ν := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw] with u hu
      exact besselKSlit_of_re_pos ν hu
    rw [hev_w.deriv_eq, deriv_besselK ν hw, besselKSlit_of_re_pos ν hw,
      besselKSlit_of_re_pos (ν + 1) hw]
  have hderiv_eq := hanL.eqOn_of_preconnected_of_eventuallyEq hanR hpre one_mem_slitPlane hev1 hz
  dsimp only at hderiv_eq
  rw [← hderiv_eq]
  exact (analyticOnNhd_besselKSlit ν z hz).differentiableAt.hasDerivAt

/-- Complex derivative of `Complex.besselKSlit 0` on `Complex.slitPlane`:
`HasDerivAt (besselKSlit 0) (-besselKSlit 1 z) z`. -/
theorem hasDerivAt_besselKSlit_zero {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (besselKSlit 0) (-besselKSlit 1 z) z := by
  simpa using hasDerivAt_besselKSlit 0 hz

/-- Pointwise derivative `deriv (Complex.besselKSlit 0) z = -Complex.besselKSlit 1 z` on
`Complex.slitPlane`. -/
theorem deriv_besselKSlit_zero {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselKSlit 0) z = -besselKSlit 1 z :=
  (hasDerivAt_besselKSlit_zero hz).deriv

/-- Exact evaluation of `Complex.besselKSlit 0` on the negative imaginary axis:
`besselKSlit 0 (-I * x) = (I * π / 2) * hankelH1Int 0 x` for `0 < x`. -/
theorem besselKSlit_zero_neg_I_mul {x : ℝ} (hx : 0 < x) :
    besselKSlit 0 (-I * (x : ℂ)) = (I * Real.pi / 2) * hankelH1Int 0 x := by
  have him : (-I * (x : ℂ)).im < 0 := by simp [hx]
  rw [besselKSlit_eq_hankelH1_of_im_neg 0 him, show I * (-I * (x : ℂ)) = (x : ℂ) by
    calc I * (-I * (x : ℂ)) = -(I * I) * (x : ℂ) := by ring
      _ = (x : ℂ) := by rw [I_mul_I]; ring]
  simp only [ofReal_zero, mul_zero, zero_div, exp_zero, mul_one]
  rw [← Int.cast_zero, hankelH1_intCast_ofReal_aux 0 hx]

/-- Exact evaluation of `Complex.besselKSlit 1` on the negative imaginary axis:
`besselKSlit 1 (-I * x) = -(π / 2) * hankelH1Int 1 x` for `0 < x`. -/
theorem besselKSlit_one_neg_I_mul {x : ℝ} (hx : 0 < x) :
    besselKSlit 1 (-I * (x : ℂ)) = -(Real.pi / 2) * hankelH1Int 1 x := by
  have him : (-I * (x : ℂ)).im < 0 := by simp [hx]
  rw [besselKSlit_eq_hankelH1_of_im_neg 1 him, show I * (-I * (x : ℂ)) = (x : ℂ) by
    calc I * (-I * (x : ℂ)) = -(I * I) * (x : ℂ) := by ring
      _ = (x : ℂ) := by rw [I_mul_I]; ring]
  have hexp : exp (I * (Real.pi : ℂ) * ((1 : ℝ) : ℂ) / 2) = I := by
    rw [ofReal_one, show I * (Real.pi : ℂ) * 1 / 2 = ((Real.pi : ℂ) / 2) * I by ring,
      exp_pi_div_two_mul_I]
  rw [hexp, show ((1 : ℝ) : ℂ) = ((1 : ℤ) : ℂ) by norm_num, hankelH1_intCast_ofReal_aux 1 hx]
  calc (I * (Real.pi : ℂ) / 2) * I * hankelH1Int 1 x
      = (I * I) * ((Real.pi : ℂ) / 2) * hankelH1Int 1 x := by ring
    _ = -((Real.pi : ℂ) / 2) * hankelH1Int 1 x := by rw [I_mul_I]; ring

/-- Radial derivative of `s ↦ Complex.besselKSlit 0 (-I * k * s)` along `(0, ∞)` for `0 < k` and
`0 < r`: `(d / dr) K_0(-i k r) = i k K_1(-i k r)`. -/
theorem hasDerivAt_besselKSlit_zero_neg_I_mul {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ besselKSlit 0 (-I * (k : ℂ) * (s : ℂ)))
      ((I * (k : ℂ)) * besselKSlit 1 (-I * (k : ℂ) * (r : ℂ))) r := by
  have hmem : -I * (k : ℂ) * (r : ℂ) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr (by simp [(mul_pos hk hr).ne']))
  have hlin : HasDerivAt (fun s : ℝ ↦ -I * (k : ℂ) * (s : ℂ)) (-I * (k : ℂ)) r := by
    simpa using ((hasDerivAt_id' r).ofReal_comp).const_mul (-I * (k : ℂ))
  refine ((hasDerivAt_besselKSlit_zero hmem).comp r hlin).congr_deriv ?_
  ring

/-- Limiting absorption boundary limit: for every `ν : ℝ` and `0 < x`,
`besselK ν (ε - I * x) → besselKSlit ν (-I * x)` as `ε → 0⁺`. -/
theorem tendsto_besselK_sub_I_mul_nhdsGT_zero (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ ↦ besselK ν ((ε : ℂ) - I * (x : ℂ))) (𝓝[>] 0)
      (𝓝 (besselKSlit ν (-I * (x : ℂ)))) := by
  have hmem : -I * (x : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [hx.ne']))
  have hcont : ContinuousAt (besselKSlit ν) (-I * (x : ℂ)) :=
    (analyticOnNhd_besselKSlit ν _ hmem).continuousAt
  have hpath : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - I * (x : ℂ)) (𝓝[>] 0) (𝓝 (-I * (x : ℂ))) := by
    have hc : Continuous fun ε : ℝ ↦ (ε : ℂ) - I * (x : ℂ) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (hcont.tendsto.comp hpath).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact besselKSlit_of_re_pos ν (by simp [hε])

end Complex

/-! ### Section 3: Scaled & Translated 2D Outgoing Helmholtz Fundamental Solution -/

namespace TemperedDistribution

/-- Scaled and translated 2D outgoing Helmholtz fundamental solution
`Φ_{k, ξ}(x) = (i / 4) H_0^{(1)}(k ‖x - ξ‖)` on `EuclideanSpace ℝ (Fin 2)` solving
`(-Δ - k²) Φ_{k, ξ} = δ_ξ` for `0 < k`. -/
@[expose]
def helmholtzFundSol2DScaled (k : ℝ) (ξ x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - ξ‖)

/-- Definitional unfolding of `TemperedDistribution.helmholtzFundSol2DScaled`. -/
theorem helmholtzFundSol2DScaled_def (k : ℝ) (ξ x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2DScaled k ξ x = (Complex.I / 4) * Complex.hankelH1Int 0 (k * ‖x - ξ‖) :=
  rfl

/-- Symmetry `helmholtzFundSol2DScaled k ξ x = helmholtzFundSol2DScaled k x ξ`. -/
theorem helmholtzFundSol2DScaled_symm (k : ℝ) (ξ x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2DScaled k ξ x = helmholtzFundSol2DScaled k x ξ := by
  simp [helmholtzFundSol2DScaled_def, norm_sub_rev]

/-- Specialization at unit wavenumber `k = 1` and center `ξ = 0`. -/
@[simp, grind =]
theorem helmholtzFundSol2DScaled_one_zero (x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2DScaled 1 0 x = helmholtzFundSol2D x := by
  simp [helmholtzFundSol2DScaled_def, helmholtzFundSol2D_def]

/-- Kelvin–Hankel representation of `helmholtzFundSol2DScaled` via `Complex.besselKSlit`:
for `0 < k` and `x ≠ ξ`,
`helmholtzFundSol2DScaled k ξ x = (1 / (2 π)) * besselKSlit 0 (-i k ‖x - ξ‖)`. -/
theorem helmholtzFundSol2DScaled_eq_besselKSlit {k : ℝ} (hk : 0 < k)
    {ξ x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ ξ) :
    helmholtzFundSol2DScaled k ξ x =
      (1 / (2 * Real.pi : ℂ)) * Complex.besselKSlit 0 (-Complex.I * (k : ℂ) * (‖x - ξ‖ : ℂ)) := by
  have hr : 0 < k * ‖x - ξ‖ := mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hK := Complex.besselKSlit_zero_neg_I_mul hr
  rw [show (-Complex.I * ((k * ‖x - ξ‖ : ℝ) : ℂ)) = -Complex.I * (k : ℂ) * (‖x - ξ‖ : ℂ) by
    push_cast; ring] at hK
  rw [helmholtzFundSol2DScaled_def, hK]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]
  ring

private lemma hasTemperateGrowth_affineScale {k : ℝ} (ξ : EuclideanSpace ℝ (Fin 2)) :
    Function.HasTemperateGrowth (fun y : EuclideanSpace ℝ (Fin 2) ↦ ξ + k⁻¹ • y) :=
  (Function.HasTemperateGrowth.const ξ).add
    ((k⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasTemperateGrowth)

private lemma antilipschitzWith_affineScale {k : ℝ} (hk : 0 < k)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    AntilipschitzWith ⟨k, hk.le⟩ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ξ + k⁻¹ • y) := by
  refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk)]
  change ‖y₁ - y₂‖ ≤ k * (k⁻¹ * ‖y₁ - y₂‖)
  rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]

private def schwartzAffineScaleCLM {k : ℝ} (hk : 0 < k) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_affineScale ξ)
    (antilipschitzWith_affineScale hk ξ)

private lemma schwartzAffineScaleCLM_apply {k : ℝ} (hk : 0 < k)
    (ξ y : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    schwartzAffineScaleCLM hk ξ φ y = φ (ξ + k⁻¹ • y) :=
  rfl

private lemma helmholtzFundSol2DScaled_eq_helmholtzFundSol2D {k : ℝ} (hk : 0 ≤ k)
    (ξ x : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2DScaled k ξ x = helmholtzFundSol2D (k • (x - ξ)) := by
  rw [helmholtzFundSol2DScaled_def, helmholtzFundSol2D_def, norm_smul, Real.norm_of_nonneg hk]

private lemma integrable_and_integral_schwartz_mul_helmholtzFundSol2DScaled {k : ℝ} (hk : 0 < k)
    (ξ : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * helmholtzFundSol2DScaled k ξ x) ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzFundSol2DScaled k ξ x =
        ((k ^ 2 : ℝ) : ℂ)⁻¹ * helmholtzFundSol2DTempered (schwartzAffineScaleCLM hk ξ φ) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun y ↦ schwartzAffineScaleCLM hk ξ φ y * helmholtzFundSol2D y
  have hf_int : Integrable f := integrable_schwartz_mul_helmholtzFundSol2D _
  have hcomp_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ f (k • (x - ξ))) =
      fun x ↦ φ x * helmholtzFundSol2DScaled k ξ x := by
    ext x
    dsimp only [f]
    rw [schwartzAffineScaleCLM_apply, ← helmholtzFundSol2DScaled_eq_helmholtzFundSol2D hk.le ξ x,
      smul_smul, inv_mul_cancel₀ hk.ne', one_smul, add_sub_cancel]
  have hint_smul : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (k • z)) :=
    hf_int.comp_smul hk.ne'
  have hint_aff :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * helmholtzFundSol2DScaled k ξ x) := by
    rw [← hcomp_eq]
    exact hint_smul.comp_sub_right ξ
  refine ⟨hint_aff, ?_⟩
  rw [← hcomp_eq, integral_sub_right_eq_self (fun z ↦ f (k • z)) ξ,
    Measure.integral_comp_smul volume f k, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos hk 2)), Complex.real_smul, Complex.ofReal_inv,
    helmholtzFundSol2DTempered_apply]

/-- Integrability of `x ↦ φ x * helmholtzFundSol2DScaled k ξ x` for every `0 < k`, center `ξ`,
and 2D Schwartz function `φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
theorem integrable_schwartz_mul_helmholtzFundSol2DScaled {k : ℝ} (hk : 0 < k)
    (ξ : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ φ x * helmholtzFundSol2DScaled k ξ x) :=
  (integrable_and_integral_schwartz_mul_helmholtzFundSol2DScaled hk ξ φ).1

/-- Scaled and translated 2D outgoing Helmholtz fundamental solution as a tempered distribution in
`𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
def helmholtzFundSol2DScaledTempered (k : ℝ) (hk : 0 < k) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ((k ^ 2 : ℝ) : ℂ)⁻¹ •
    PointwiseConvergenceCLM.precomp ℂ (schwartzAffineScaleCLM hk ξ) helmholtzFundSol2DTempered

/-- Evaluation of `TemperedDistribution.helmholtzFundSol2DScaledTempered` on a 2D Schwartz test
function. -/
@[simp, grind =]
theorem helmholtzFundSol2DScaledTempered_apply {k : ℝ} (hk : 0 < k)
    (ξ : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    helmholtzFundSol2DScaledTempered k hk ξ φ =
      ∫ x : EuclideanSpace ℝ (Fin 2), φ x * helmholtzFundSol2DScaled k ξ x := by
  change ((k ^ 2 : ℝ) : ℂ)⁻¹ * helmholtzFundSol2DTempered (schwartzAffineScaleCLM hk ξ φ) = _
  exact (integrable_and_integral_schwartz_mul_helmholtzFundSol2DScaled hk ξ φ).2.symm

private lemma laplacian_schwartzAffineScaleCLM {k : ℝ} (hk : 0 < k)
    (ξ : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    schwartzAffineScaleCLM hk ξ (Δ φ) = ((k ^ 2 : ℝ) : ℂ) • Δ (schwartzAffineScaleCLM hk ξ φ) := by
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ ξ + k⁻¹ • y
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    k⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hg_deriv : ∀ y, HasFDerivAt g L y := fun y ↦
    ((hasFDerivAt_const ξ y).add ((hasFDerivAt_id y).const_smul k⁻¹)).congr_fderiv (by simp [L])
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : EuclideanSpace ℝ (Fin 2) → ℂ) := φ.smooth ⊤
  have hf1 : fderiv ℝ (fun y ↦ φ (g y)) = fun y ↦ k⁻¹ • fderiv ℝ (φ : _ → ℂ) (g y) := by
    ext y v
    have hc : fderiv ℝ (fun y ↦ φ (g y)) y = (fderiv ℝ (φ : _ → ℂ) (g y)).comp L :=
      ((hφ.differentiable (by simp) (g y)).hasFDerivAt.comp y (hg_deriv y)).fderiv
    rw [hc]
    simp [L]
  have hdf : Differentiable ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℂ)) :=
    (hφ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)
  have hf2 : ∀ y v, iteratedFDeriv ℝ 2 (fun u ↦ φ (g u)) y ![v, v] =
      (k ^ 2)⁻¹ • iteratedFDeriv ℝ 2 (φ : _ → ℂ) (g y) ![v, v] := fun y v ↦ by
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hf1]
    have hfd : HasFDerivAt (fun u ↦ k⁻¹ • fderiv ℝ (φ : _ → ℂ) (g u))
        (k⁻¹ • ((fderiv ℝ (fderiv ℝ (φ : _ → ℂ)) (g y)).comp L)) y :=
      ((hdf (g y)).hasFDerivAt.comp y (hg_deriv y)).const_smul k⁻¹
    rw [hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.id_apply,
      map_smul, smul_smul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    congr 1; ring
  ext y
  simp only [schwartzAffineScaleCLM_apply, SchwartzMap.laplacian_apply, smul_apply, smul_eq_mul]
  change Δ (φ : _ → ℂ) (g y) = ((k ^ 2 : ℝ) : ℂ) * Δ (fun u ↦ φ (g u)) y
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (fun u ↦ φ (g u)),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (φ : _ → ℂ)]
  dsimp only
  simp_rw [hf2 y _, ← Finset.smul_sum, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk.ne')), one_mul]

/-- **Scaled and translated 2D Helmholtz distributional PDE**: for `0 < k` and any source center
`ξ : EuclideanSpace ℝ (Fin 2)`,
`(-Δ - k²) helmholtzFundSol2DScaledTempered k hk ξ = TemperedDistribution.delta ξ` in
`𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)`. -/
theorem neg_laplacian_sub_sq_helmholtzFundSol2DScaledTempered {k : ℝ} (hk : 0 < k)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    -Δ (helmholtzFundSol2DScaledTempered k hk ξ) -
        ((k ^ 2 : ℝ) : ℂ) • helmholtzFundSol2DScaledTempered k hk ξ =
      TemperedDistribution.delta ξ := by
  ext φ
  have heval : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
      helmholtzFundSol2DScaledTempered k hk ξ ψ =
        ((k ^ 2 : ℝ) : ℂ)⁻¹ * helmholtzFundSol2DTempered (schwartzAffineScaleCLM hk ξ ψ) :=
    fun _ ↦ rfl
  have h1 : (-Δ (helmholtzFundSol2DScaledTempered k hk ξ) -
      ((k ^ 2 : ℝ) : ℂ) • helmholtzFundSol2DScaledTempered k hk ξ) φ =
      (-Δ helmholtzFundSol2DTempered - helmholtzFundSol2DTempered)
        (schwartzAffineScaleCLM hk ξ φ) := by
    simp only [sub_apply, neg_apply, smul_apply, laplacian_apply_apply, smul_eq_mul]
    rw [heval (Δ φ), heval φ, laplacian_schwartzAffineScaleCLM hk ξ φ, map_smul, smul_eq_mul]
    have hk2 : ((k ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hk.ne')
    field_simp [hk2]
  rw [h1, neg_laplacian_sub_helmholtzFundSol2DTempered, TemperedDistribution.delta_apply,
    TemperedDistribution.delta_apply, schwartzAffineScaleCLM_apply, smul_zero, add_zero]

/-- **Physical-parameter 2D Helmholtz pairing identity**: for `0 < a`, `0 < ρ`, `0 < ω`,
`k = √(ρ / a) * ω`, `q : ℂ`, `ξ : EuclideanSpace ℝ (Fin 2)`, and
`φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`,
`∫ x, (a Δφ(x) + ρ ω² φ(x)) ((q / a) Φ_{k, ξ}(x)) dx = -q φ(ξ)`. -/
theorem integral_helmholtz_op_mul_fundSol2DScaled {a ρ ω k : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hω : 0 < ω) (hk : k = Real.sqrt (ρ / a) * ω) (q : ℂ)
    (ξ : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      ((a : ℂ) * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((ρ * ω ^ 2 : ℝ) : ℂ) * φ x) *
        ((q / (a : ℂ)) * helmholtzFundSol2DScaled k ξ x) =
      -q * φ ξ := by
  have hk_pos : 0 < k := hk ▸ mul_pos (Real.sqrt_pos.mpr (div_pos hρ ha)) hω
  have hk_sq : (k ^ 2 : ℝ) = ρ * ω ^ 2 / a := by
    rw [hk, mul_pow, Real.sq_sqrt (div_nonneg hρ.le ha.le)]; ring
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have h1 := integrable_schwartz_mul_helmholtzFundSol2DScaled hk_pos ξ (Δ φ)
  have h1n : Integrable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -((Δ φ) x * helmholtzFundSol2DScaled k ξ x)) := h1.neg
  have h2 := integrable_schwartz_mul_helmholtzFundSol2DScaled hk_pos ξ φ
  have hpde := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ) ↦ T φ)
    (neg_laplacian_sub_sq_helmholtzFundSol2DScaledTempered hk_pos ξ)
  simp only [sub_apply, neg_apply, smul_apply, laplacian_apply_apply,
    helmholtzFundSol2DScaledTempered_apply, TemperedDistribution.delta_apply, smul_eq_mul] at hpde
  have hcomb : (∫ x : EuclideanSpace ℝ (Fin 2),
      ((a : ℂ) * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + ((ρ * ω ^ 2 : ℝ) : ℂ) * φ x) *
        ((q / (a : ℂ)) * helmholtzFundSol2DScaled k ξ x)) =
      (-q) * (-(∫ x, (Δ φ) x * helmholtzFundSol2DScaled k ξ x) -
        ((k ^ 2 : ℝ) : ℂ) * ∫ x, φ x * helmholtzFundSol2DScaled k ξ x) := by
    rw [← integral_neg, ← integral_const_mul ((k ^ 2 : ℝ) : ℂ),
      ← integral_sub h1n (h2.const_mul _), ← integral_const_mul (-q)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [SchwartzMap.laplacian_apply, hk_sq]
    push_cast
    field_simp [haC]
    ring
  rw [hcomb, hpde]

end TemperedDistribution

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

namespace Complex

/-- Non-vanishing witness for the slit-plane Macdonald continuation on the negative imaginary axis:
`Complex.besselKSlit 0 (-I) ≠ 0`. -/
theorem besselKSlit_zero_neg_I_ne_zero : besselKSlit 0 (-I) ≠ 0 := by
  have h := besselKSlit_zero_neg_I_mul zero_lt_one
  rw [ofReal_one, mul_one] at h
  rw [h]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
    two_ne_zero) (hankelH1Int_ne_zero 0 zero_lt_one)

/-- Sharpness witness showing that raw Schläfli integration degenerates on the imaginary axis:
`Complex.besselK 0 (-I) = 0`, in contrast with `Complex.besselKSlit 0 (-I) ≠ 0`. -/
theorem besselK_zero_neg_I_eq_zero : besselK 0 (-I) = 0 := by
  have hnot : ¬ BesselKIntegrable 0 (-I) := by simp
  rw [besselKIntegrable_def] at hnot
  rw [besselK_def]
  exact integral_undef hnot

end Complex

namespace TemperedDistribution

/-- Strict nonvanishing of `helmholtzFundSol2DScaled k ξ x` off the pole `x = ξ` for `0 < k`. -/
theorem helmholtzFundSol2DScaled_ne_zero {k : ℝ} (hk : 0 < k)
    {ξ x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ ξ) :
    helmholtzFundSol2DScaled k ξ x ≠ 0 := by
  rw [helmholtzFundSol2DScaled_def]
  exact mul_ne_zero (div_ne_zero Complex.I_ne_zero (by norm_num))
    (Complex.hankelH1Int_ne_zero 0 (mul_pos hk (norm_pos_iff.mpr (sub_ne_zero.mpr hx))))

/-- Non-vanishing witness for the scaled and translated 2D fundamental solution at a unit
coordinate offset from the source center `ξ`. -/
theorem helmholtzFundSol2DScaled_single_ne_zero {k : ℝ} (hk : 0 < k)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    helmholtzFundSol2DScaled k ξ (ξ + EuclideanSpace.single 0 1) ≠ 0 :=
  helmholtzFundSol2DScaled_ne_zero hk fun h ↦ by
    have h0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := add_eq_left.mp h
    simpa using congrArg norm h0

end TemperedDistribution

end
