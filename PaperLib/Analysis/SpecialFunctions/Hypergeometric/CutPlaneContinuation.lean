module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Cut-Plane Analytic Continuation of Gauss's Hypergeometric Function `₂F₁`

This module specializes TauCeti's normalized Euler integral `Complex.eulerIntegral` to Gauss's
ordinary hypergeometric function `₂F₁(a, b; c; z)` on the slit complex plane
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`), and develops its real-variable
specialization on `(-∞, 1)`:

1. **Complex cut-plane Euler continuation via `Complex.eulerIntegral`**:
   one-variable analyticity (`Complex.analyticOnNhd_eulerIntegral_right`) and holomorphy
   (`Complex.differentiableOn_eulerIntegral`) on `{z : ℂ | 1 - z ∈ Complex.slitPlane}`,
   coincidence of `Γ(c) * Complex.eulerIntegral a b c z` with `ordinaryHypergeometric a b c z`
   on `Metric.ball 0 1` (`Complex.Gamma_mul_eulerIntegral_eq_ordinaryHypergeometric`), origin
   evaluation (`Complex.Gamma_mul_eulerIntegral_zero`), identity-theorem uniqueness on connected
   cut-plane domains (`Complex.eqOn_Gamma_mul_eulerIntegral_of_analyticOnNhd`), and upper-parameter
   symmetry of `Complex.eulerIntegral` on the cut plane (`Complex.eulerIntegral_symm`).
2. **Real cut-plane hypergeometric function (`Real.hypergeometric2F1`)**:
   real-valued continuation on `(-∞, 1)` defined via `Complex.Gamma c * Complex.eulerIntegral`,
   coincidence with `ordinaryHypergeometric` on `|x| < 1`
   (`Real.hypergeometric2F1_eq_ordinaryHypergeometric`), real Euler Beta integral
   (`Real.hypergeometric2F1_eq_euler_integral`), upper-parameter symmetry
   (`Real.hypergeometric2F1_symm`), left boundary limit at `1⁻`
   (`Real.tendsto_hypergeometric2F1_one_left`), and nontrivial evaluation and boundary sharpness
   witnesses (`x = -1` and `x → 1⁻`).

## Main declarations

* `Complex.analyticOnNhd_eulerIntegral_right`, `Complex.differentiableOn_eulerIntegral`,
  `Complex.Gamma_mul_eulerIntegral_eq_ordinaryHypergeometric`,
  `Complex.Gamma_mul_eulerIntegral_zero`,
  `Complex.eqOn_Gamma_mul_eulerIntegral_of_analyticOnNhd`, `Complex.eulerIntegral_symm`.
* `Real.hypergeometric2F1`, `Real.hypergeometric2F1_def`,
  `Real.hypergeometric2F1_eq_ordinaryHypergeometric`,
  `Real.hypergeometric2F1_eq_euler_integral`, `Real.hypergeometric2F1_symm`,
  `Real.tendsto_hypergeometric2F1_one_left`,
  `Real.hypergeometric2F1_one_one_two_neg_one`,
  `Real.tendsto_hypergeometric2F1_one_one_three_one_left`.

## References

* Conrad J. Burden, Robert C. Griffiths, *The Feller diffusion as the limit of a coalescent
  point process*, arXiv:2601.03599 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Complex

/-! ### 1. Complex Cut-Plane Euler Analytic Continuation -/

section ComplexCutPlane

/-- One-variable analyticity of `Complex.eulerIntegral a b c` on `{z : ℂ | 1 - z ∈ slitPlane}`
when `0 < b.re < c.re`. -/
theorem analyticOnNhd_eulerIntegral_right (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re) :
    AnalyticOnNhd ℂ (eulerIntegral a b c) {z : ℂ | 1 - z ∈ slitPlane} := by
  intro z hz
  exact (analyticOnNhd_eulerIntegral hb hbc (a, z) hz).comp
    (analyticAt_const.prod analyticAt_id)

/-- **Holomorphy on the cut plane**: when `0 < b.re` and `b.re < c.re`,
`Complex.eulerIntegral a b c` is complex-differentiable throughout
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` (`ℂ \ [1, ∞)`). -/
theorem differentiableOn_eulerIntegral (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re) :
    DifferentiableOn ℂ (eulerIntegral a b c) {z : ℂ | 1 - z ∈ slitPlane} :=
  (analyticOnNhd_eulerIntegral_right a hb hbc).differentiableOn

/-- Coincidence of `Γ(c) * Complex.eulerIntegral a b c z` with the power series
`ordinaryHypergeometric a b c z` on the open unit disk `‖z‖ < 1` when `0 < b.re` and
`b.re < c.re`. -/
theorem Gamma_mul_eulerIntegral_eq_ordinaryHypergeometric {a b c z : ℂ} (hz : ‖z‖ < 1)
    (hb : 0 < b.re) (hbc : b.re < c.re) :
    Gamma c * eulerIntegral a b c z = ordinaryHypergeometric a b c z := by
  have hc : ∀ k : ℕ, c ≠ -k := fun k hk ↦ by
    have hre : c.re = -(k : ℝ) := by simpa using congrArg Complex.re hk
    linarith [hb.trans hbc, Nat.cast_nonneg (α := ℝ) k]
  rw [← regularizedGaussHGFun_eq_eulerIntegral a hb hbc hz, Gamma_mul_regularizedGaussHGFun hc]

/-- Origin evaluation `Γ(c) * Complex.eulerIntegral a b c 0 = 1` when `0 < b.re` and
`b.re < c.re`. -/
theorem Gamma_mul_eulerIntegral_zero (a : ℂ) {b c : ℂ} (hb : 0 < b.re) (hbc : b.re < c.re) :
    Gamma c * eulerIntegral a b c 0 = 1 := by
  rw [Gamma_mul_eulerIntegral_eq_ordinaryHypergeometric (by simp) hb hbc,
    ordinaryHypergeometric_zero]

/-- **Identity-theorem uniqueness on connected cut-plane domains**: if `U` is a connected subset of
`{z : ℂ | 1 - z ∈ Complex.slitPlane}` containing `0`, and `F : ℂ → ℂ` is analytic on `U` and
coincides with `ordinaryHypergeometric a b c` near `0`, then `F` agrees with
`z ↦ Γ(c) * Complex.eulerIntegral a b c z` throughout `U`. -/
theorem eqOn_Gamma_mul_eulerIntegral_of_analyticOnNhd {a b c : ℂ} (hb : 0 < b.re)
    (hbc : b.re < c.re) {U : Set ℂ} (hU_conn : IsPreconnected U)
    (hU_sub : U ⊆ {z : ℂ | 1 - z ∈ slitPlane}) (h0 : (0 : ℂ) ∈ U) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F U) (hF0 : F =ᶠ[𝓝 0] ordinaryHypergeometric a b c) :
    EqOn F (fun z ↦ Gamma c * eulerIntegral a b c z) U := by
  have hE_ana : AnalyticOnNhd ℂ (fun z ↦ Gamma c * eulerIntegral a b c z) U :=
    (analyticOnNhd_const.mul (analyticOnNhd_eulerIntegral_right a hb hbc)).mono hU_sub
  have heq0 : F =ᶠ[𝓝 0] fun z ↦ Gamma c * eulerIntegral a b c z := by
    filter_upwards [hF0, Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz hball
    rw [Metric.mem_ball, dist_zero_right] at hball
    rw [hz, Gamma_mul_eulerIntegral_eq_ordinaryHypergeometric hball hb hbc]
  exact hF.eqOn_of_preconnected_of_frequently_eq hE_ana hU_conn h0
    (heq0.filter_mono nhdsWithin_le_nhds).frequently

/-- **Upper-parameter symmetry of `Complex.eulerIntegral` on the cut plane**: when `0 < a.re < c.re`
and `0 < b.re < c.re`, `Complex.eulerIntegral a b c z = Complex.eulerIntegral b a c z` for all `z`
with `1 - z ∈ Complex.slitPlane`. -/
theorem eulerIntegral_symm {a b c z : ℂ} (ha : 0 < a.re) (hac : a.re < c.re)
    (hb : 0 < b.re) (hbc : b.re < c.re) (hz : 1 - z ∈ slitPlane) :
    eulerIntegral a b c z = eulerIntegral b a c z := by
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (analyticOnNhd_eulerIntegral_right a hb hbc)
    (analyticOnNhd_eulerIntegral_right b ha hac) (fun w hw ↦ ?_) hz
  rw [Metric.mem_ball, dist_zero_right] at hw
  rw [← regularizedGaussHGFun_eq_eulerIntegral a hb hbc hw,
    ← regularizedGaussHGFun_eq_eulerIntegral b ha hac hw,
    regularizedGaussHGFun_symm]

end ComplexCutPlane

end Complex

namespace Real

/-! ### 2. Real Cut-Plane Hypergeometric Function on `(-∞, 1)` -/

section RealCutPlane

/-- Real-valued analytic continuation of Gauss's ordinary hypergeometric function
`₂F₁(a, b; c; x)` to `x < 1` via `Complex.Gamma c * Complex.eulerIntegral`. -/
def hypergeometric2F1 (a b c x : ℝ) : ℝ :=
  (Complex.Gamma (c : ℂ) * Complex.eulerIntegral (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re

/-- Definitional unfolding of `Real.hypergeometric2F1`. -/
theorem hypergeometric2F1_def (a b c x : ℝ) :
    hypergeometric2F1 a b c x =
      (Complex.Gamma (c : ℂ) * Complex.eulerIntegral (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)).re :=
  rfl

/-- Coincidence with the power series `ordinaryHypergeometric a b c x` on `|x| < 1` when
`0 < b < c`. -/
theorem hypergeometric2F1_eq_ordinaryHypergeometric {a b c x : ℝ} (hx : |x| < 1)
    (hb : 0 < b) (hbc : b < c) :
    hypergeometric2F1 a b c x = ordinaryHypergeometric a b c x := by
  have hzc : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hbc' : (b : ℂ).re < (c : ℂ).re := by simpa using hbc
  have h := Complex.Gamma_mul_eulerIntegral_eq_ordinaryHypergeometric (a := (a : ℂ)) hzc hb' hbc'
  have hcast : ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((ordinaryHypergeometric a b c x : ℝ) : ℂ) := by
    simp only [ordinaryHypergeometric, FormalMultilinearSeries.sum,
      ordinaryHypergeometricSeries_apply_eq', smul_eq_mul, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hpoch : ∀ y : ℝ, Polynomial.eval (y : ℂ) (ascPochhammer ℂ n) =
        ((Polynomial.eval y (ascPochhammer ℝ n) : ℝ) : ℂ) := by
      intro y
      induction n with
      | zero => simp
      | succ n ih => simp [ascPochhammer_succ_right, ih]
    rw [hpoch a, hpoch b, hpoch c]
    push_cast
    ring
  rw [hypergeometric2F1_def, h, hcast, Complex.ofReal_re]

/-- **Real Euler Beta integral representation on `(-∞, 1)`**: for `x < 1`,
`Real.hypergeometric2F1 a b c x =`
`Γ(c) / (Γ(b) * Γ(c - b)) * ∫ t in 0..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a)`.
-/
theorem hypergeometric2F1_eq_euler_integral (a b c : ℝ) {x : ℝ} (hx : x < 1) :
    hypergeometric2F1 a b c x =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) := by
  rw [hypergeometric2F1_def, Complex.eulerIntegral_def, ← mul_assoc, ← div_eq_mul_inv,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((b : ℂ) - 1) * (1 - (t : ℂ)) ^ ((c : ℂ) - (b : ℂ) - 1) *
        (1 - (x : ℂ) * (t : ℂ)) ^ (-(a : ℂ)))
      (fun t : ℝ ↦ ((t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - x * t) ^ (-a) : ℝ) : ℂ))
      (Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1xt : 0 < 1 - x * t := by nlinarith [ht.1, ht.2]
    have h1 : (t : ℂ) ^ ((b : ℂ) - 1) = ((t ^ (b - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow ht.1.le]; push_cast; rfl
    have h2 : (1 - (t : ℂ)) ^ ((c : ℂ) - (b : ℂ) - 1) =
        (((1 - t) ^ (c - b - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow h1t.le]; push_cast; rfl
    have h3 : (1 - (x : ℂ) * (t : ℂ)) ^ (-(a : ℂ)) = (((1 - x * t) ^ (-a) : ℝ) : ℂ) := by
      have heq : (1 : ℂ) - (x : ℂ) * (t : ℂ) = ((1 - x * t : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.ofReal_cpow h1xt.le]; push_cast; rfl
    rw [h1, h2, h3]; push_cast; rfl
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_complex_ofReal]
  have hΓ : (Complex.Gamma (c : ℂ) / (Complex.Gamma (b : ℂ) * Complex.Gamma ((c : ℂ) - (b : ℂ)))) =
      ((Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) : ℝ) : ℂ) := by
    rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_sub, Complex.Gamma_ofReal]
    push_cast; rfl
  rw [hΓ, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Upper-parameter symmetry on `(-∞, 1)`**: for `0 < a < c`, `0 < b < c`, and `x < 1`,
`Real.hypergeometric2F1 a b c x = Real.hypergeometric2F1 b a c x`. -/
theorem hypergeometric2F1_symm {a b c x : ℝ} (ha : 0 < a) (hac : a < c) (hb : 0 < b) (hbc : b < c)
    (hx : x < 1) :
    hypergeometric2F1 a b c x = hypergeometric2F1 b a c x := by
  have hz : (1 : ℂ) - (x : ℂ) ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hx)
  rw [hypergeometric2F1_def, hypergeometric2F1_def,
    Complex.eulerIntegral_symm (by simpa using ha) (by simpa using hac)
      (by simpa using hb) (by simpa using hbc) hz]

/-- **Left boundary limit of `Real.hypergeometric2F1` at `x = 1`**: when `0 < b < c` and
`0 < c - a - b`, `Real.hypergeometric2F1 a b c x` tends to
`Γ(c) * Γ(c - a - b) / (Γ(c - a) * Γ(c - b))` as `x → 1⁻`. -/
theorem tendsto_hypergeometric2F1_one_left {a b c : ℝ} (hb : 0 < b) (hbc : b < c)
    (hcab : 0 < c - a - b) :
    Tendsto (hypergeometric2F1 a b c) (𝓝[<] 1)
      (𝓝 (Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)))) := by
  have habc : ((a : ℂ) + (b : ℂ)).re < (c : ℂ).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hofReal : Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[<] 1) (𝓝[Metric.ball (0 : ℂ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2
  have hlim := ((Complex.tendsto_regularizedGaussHGFun_nhdsWithin_ball_one habc).comp hofReal)
    |>.const_mul (Complex.Gamma (c : ℂ))
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hval :
      (Complex.Gamma (c : ℂ) *
        (Complex.Gamma ((c : ℂ) - (a : ℂ) - (b : ℂ)) /
          (Complex.Gamma ((c : ℂ) - (a : ℂ)) * Complex.Gamma ((c : ℂ) - (b : ℂ))))).re =
        Real.Gamma c * Real.Gamma (c - a - b) / (Real.Gamma (c - a) * Real.Gamma (c - b)) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re,
      mul_div_assoc']
  rw [hval] at hre
  refine hre.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have hnorm : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  have hb' : 0 < (b : ℂ).re := by simpa using hb
  have hbc' : (b : ℂ).re < (c : ℂ).re := by simpa using hbc
  simp only [Function.comp_apply, hypergeometric2F1_def,
    Complex.regularizedGaussHGFun_eq_eulerIntegral (a : ℂ) hb' hbc' hnorm]

/-- **Cut-plane evaluation witness at `x = -1` (outside the open unit disk)**:
`Real.hypergeometric2F1 1 1 2 (-1) = Real.log 2`. -/
theorem hypergeometric2F1_one_one_two_neg_one :
    hypergeometric2F1 1 1 2 (-1) = Real.log 2 := by
  rw [hypergeometric2F1_eq_euler_integral 1 1 2 (by norm_num)]
  have hG : Real.Gamma 2 / (Real.Gamma 1 * Real.Gamma (2 - 1)) = 1 := by
    norm_num [Real.Gamma_two, Real.Gamma_one]
  rw [hG, one_mul]
  have heq : EqOn
      (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((2 : ℝ) - 1 - 1) * (1 - (-1) * t) ^ (-(1 : ℝ)))
      (fun t : ℝ ↦ (t + 1)⁻¹) (Ioc (0 : ℝ) 1) := by
    intro t _
    dsimp only
    have h211 : (2 : ℝ) - 1 - 1 = 0 := by norm_num
    simp only [sub_self, h211, Real.rpow_zero, one_mul, neg_mul, sub_neg_eq_add, Real.rpow_neg_one,
      add_comm]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc heq,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) ((t + 1)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hpos : 0 < t + 1 := by linarith [ht.1]
    simpa using ((hasDerivAt_id t).add_const (1 : ℝ)).log hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Continuous.continuousOn (by fun_prop)).inv₀ fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; linarith [ht.1]).intervalIntegrable]
  norm_num

/-- **Boundary sharpness witness at `x → 1⁻`**:
`Real.hypergeometric2F1 1 1 3 x` tends to `2` as `x → 1⁻` (whereas at `c = 2`, `c - a - b = 0`
diverges logarithmically). -/
theorem tendsto_hypergeometric2F1_one_one_three_one_left :
    Tendsto (hypergeometric2F1 1 1 3) (𝓝[<] 1) (𝓝 2) := by
  have h := tendsto_hypergeometric2F1_one_left (a := 1) (b := 1) (c := 3)
    zero_lt_one (by norm_num) (by norm_num)
  have hval : Real.Gamma 3 * Real.Gamma (3 - 1 - 1) / (Real.Gamma (3 - 1) * Real.Gamma (3 - 1)) =
      2 := by
    norm_num [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one, Real.Gamma_two, Real.Gamma_one]
  rwa [hval] at h

end RealCutPlane

end Real
