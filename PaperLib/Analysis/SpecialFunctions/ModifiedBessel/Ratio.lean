module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Modified Bessel Ratio and Its Analytic Inverse

Real-analytic theory of the modified Bessel ratio `A_ν(κ) = I_{ν + 1}(κ) / I_ν(κ)`, its
desingularized even quotient `A_ν(κ) / κ`, its inverse `A_ν⁻¹(r)` on `(-1, 1)`, and the
desingularized inverse quotient `A_ν⁻¹(r) / r` (which for `ν = n / 2 - 1` governs the
concentration parameter of the von Mises–Fisher distribution on `S^{n - 1}`).

## Main declarations

* `Real.besselIRatioDiv`, `Real.besselIRatio`, `Real.besselIRatioInv`, `Real.besselIRatioInvDiv`:
  the even quotient `A_ν(κ) / κ`, the real-analytic extension `A_ν(κ)` to all `κ : ℝ`, its global
  inverse `A_ν⁻¹(r)`, and the desingularized inverse quotient `A_ν⁻¹(r) / r`.
* `Real.besselIRatioDiv_neg`, `Real.besselIRatio_neg`, `Real.besselIRatio_zero`,
  `Real.besselIRatioDiv_zero_of_Gamma_ne_zero`, `Real.besselIRatioDiv_zero`,
  `Real.besselIRatio_eq_div`, `Real.besselIRatioDiv_eq_div`, `Real.besselIRatioDiv_pos`,
  `Real.besselIRatio_pos`, `Real.besselIRatio_nonneg`: parity, origin values, ratio identity, and
  positivity for `-1 < ν`.
* `Real.analyticAt_besselIRatioDiv`, `Real.analyticOnNhd_besselIRatioDiv`,
  `Real.analyticAt_besselIRatio`, `Real.analyticOnNhd_besselIRatio`,
  `Real.contDiff_besselIRatioDiv`, `Real.contDiff_besselIRatio`,
  `Real.continuous_besselIRatioDiv`, `Real.continuous_besselIRatio`,
  `Real.hasDerivAt_besselIRatio`, `Real.hasDerivAt_besselIRatio_zero`,
  `Real.deriv_besselIRatio_zero`, `Real.tendsto_besselIRatio_div_self_zero`,
  `Real.besselIRatio_sub_linear_isBigO`: global real analyticity, Riccati ODE, and cubic
  small-argument expansion.
* `Real.besselIRatio_neg_one_half`, `Real.besselIRatio_eq_poisson_integral`,
  `Real.abs_besselIRatio_lt_one`, `Real.besselIRatio_lt_one`, `Real.deriv_besselIRatio_pos`,
  `Real.strictMono_besselIRatio`, `Real.tendsto_besselIRatio_atTop`,
  `Real.tendsto_besselIRatio_atBot`, `Real.range_besselIRatio`,
  `Real.image_besselIRatio_Ici_zero`: half-integer base case `tanh`, Poisson integral ratio,
  strict variance positivity, strict monotonicity, asymptotics, and exact range `(-1, 1)` for
  `-1 / 2 ≤ ν`.
* `Real.besselIRatioInv_besselIRatio`, `Real.besselIRatio_besselIRatioInv`,
  `Real.besselIRatioInv_zero`, `Real.besselIRatioInv_neg`, `Real.besselIRatioInv_pos`,
  `Real.besselIRatioInv_nonneg`, `Real.strictMonoOn_besselIRatioInv`,
  `Real.strictMonoOn_besselIRatioInv_Ico`, `Real.analyticAt_besselIRatioInv`,
  `Real.analyticOnNhd_besselIRatioInv`, `Real.continuousOn_besselIRatioInv`,
  `Real.hasDerivAt_besselIRatioInv_zero`, `Real.deriv_besselIRatioInv_zero`,
  `Real.tendsto_besselIRatioInv_nhdsLT_one`: analytic inverse API on `(-1, 1)`.
* `Real.besselIRatioInvDiv_zero`, `Real.besselIRatioInvDiv_of_ne_zero`,
  `Real.mul_besselIRatioInvDiv`, `Real.besselIRatioInvDiv_neg`, `Real.besselIRatioInvDiv_pos`,
  `Real.analyticOnNhd_besselIRatioInvDiv`, `Real.tendsto_besselIRatioInvDiv_nhdsLT_one`:
  desingularized inverse quotient API on `(-1, 1)`.
* `Real.besselIRatioInv_neg_one_half`, `Real.besselIRatio_one_half_one_mem_Ioo`,
  `Real.besselIRatio_neg_three_halves_one_neg`, `Real.besselIRatioDiv_neg_three_halves_one_neg`:
  concrete `artanh` and `ν = 1 / 2` witnesses and sharpness witness at `ν = -3 / 2`.

## References

* Yikun Zhang, Yen-Chi Chen, *The EM Perspective of Directional Mean Shift Algorithm*,
  arXiv:2101.10058 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Real

/-! ### Definitions and basic algebraic properties -/

/-- The desingularized even quotient `A_ν(κ) / κ` of the modified Bessel ratio, given globally on
`ℝ` by `(1 / 2) * ₀F̃₁(-; ν + 2; (κ / 2)^2) / ₀F̃₁(-; ν + 1; (κ / 2)^2)`. -/
@[pp_nodot]
def besselIRatioDiv (ν κ : ℝ) : ℝ :=
  (1 / 2) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re /
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re

/-- The real-analytic extension to all `κ : ℝ` of the modified Bessel ratio
`A_ν(κ) = I_{ν + 1}(κ) / I_ν(κ)`, defined as `κ * besselIRatioDiv ν κ`. -/
@[pp_nodot]
def besselIRatio (ν κ : ℝ) : ℝ :=
  κ * besselIRatioDiv ν κ

/-- The inverse of `besselIRatio ν`, mapping `(-1, 1)` bijectively onto `ℝ` when `-1 / 2 ≤ ν`. -/
@[pp_nodot]
def besselIRatioInv (ν r : ℝ) : ℝ :=
  Function.invFun (besselIRatio ν) r

/-- The desingularized inverse quotient `A_ν⁻¹(r) / r`, extended continuously at `r = 0` by
`2 * (ν + 1)`. -/
@[pp_nodot]
def besselIRatioInvDiv (ν r : ℝ) : ℝ :=
  if r = 0 then 2 * (ν + 1) else besselIRatioInv ν r / r

/-- Unfolds `Real.besselIRatioDiv`. -/
theorem besselIRatioDiv_def (ν κ : ℝ) :
    besselIRatioDiv ν κ =
      (1 / 2) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re /
        (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re := by rfl

/-- Unfolds `Real.besselIRatio`. -/
theorem besselIRatio_def (ν κ : ℝ) : besselIRatio ν κ = κ * besselIRatioDiv ν κ := by rfl

/-- Unfolds `Real.besselIRatioInv`. -/
theorem besselIRatioInv_def (ν r : ℝ) :
    besselIRatioInv ν r = Function.invFun (besselIRatio ν) r := by rfl

/-- Unfolds `Real.besselIRatioInvDiv`. -/
theorem besselIRatioInvDiv_def (ν r : ℝ) :
    besselIRatioInvDiv ν r = if r = 0 then 2 * (ν + 1) else besselIRatioInv ν r / r := by rfl

@[simp, grind =]
theorem besselIRatioDiv_neg (ν κ : ℝ) : besselIRatioDiv ν (-κ) = besselIRatioDiv ν κ := by
  simp [besselIRatioDiv_def, neg_div]

@[simp, grind =]
theorem besselIRatio_neg (ν κ : ℝ) : besselIRatio ν (-κ) = -besselIRatio ν κ := by
  simp [besselIRatio_def]

@[simp, grind =]
theorem besselIRatio_zero (ν : ℝ) : besselIRatio ν 0 = 0 := by
  simp [besselIRatio_def]

/-- Origin evaluation `besselIRatioDiv ν 0 = (2 * (ν + 1))⁻¹` whenever `Γ(ν + 1) ≠ 0`. -/
theorem besselIRatioDiv_zero_of_Gamma_ne_zero {ν : ℝ} (hΓ : Gamma (ν + 1) ≠ 0) :
    besselIRatioDiv ν 0 = (2 * (ν + 1))⁻¹ := by
  have hν1 : ν + 1 ≠ 0 := by
    intro h0
    rw [h0, Gamma_zero] at hΓ
    exact hΓ rfl
  have hzero : ((0 / 2 : ℝ) ^ 2 : ℝ) = 0 := by norm_num
  rw [besselIRatioDiv_def, hzero, Complex.ofReal_zero,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re,
    show ν + 2 = (ν + 1) + 1 by ring, Gamma_add_one hν1]
  field_simp [hΓ, hν1]

/-- Origin evaluation `besselIRatioDiv ν 0 = (2 * (ν + 1))⁻¹` for `-1 < ν`. -/
theorem besselIRatioDiv_zero {ν : ℝ} (hν : -1 < ν) :
    besselIRatioDiv ν 0 = (2 * (ν + 1))⁻¹ :=
  besselIRatioDiv_zero_of_Gamma_ne_zero (Gamma_pos_of_pos (by linarith)).ne'

/-- For `0 < κ`, `besselIRatio ν κ` coincides with `I_{ν + 1}(κ) / I_ν(κ)`. -/
theorem besselIRatio_eq_div (ν : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    besselIRatio ν κ = besselI (ν + 1) κ / besselI ν κ := by
  have hκ2 : 0 < κ / 2 := half_pos hκ
  have hpow : (κ / 2) ^ (ν + 1) = (κ / 2) ^ ν * (κ / 2) := by
    rw [rpow_add hκ2, rpow_one]
  rw [besselI_eq_rpow_mul, besselI_eq_rpow_mul, hpow,
    show ν + 1 + 1 = ν + 2 by ring, mul_assoc,
    mul_div_mul_left _ _ (rpow_pos_of_pos hκ2 ν).ne', besselIRatio_def, besselIRatioDiv_def]
  ring

/-- For `κ ≠ 0`, `besselIRatioDiv ν κ = besselIRatio ν κ / κ`. -/
theorem besselIRatioDiv_eq_div (ν : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    besselIRatioDiv ν κ = besselIRatio ν κ / κ := by
  rw [besselIRatio_def, mul_div_cancel_left₀ _ hκ]

private lemma regularizedHGFun_zero_singleton_ofReal_re_pos {b y : ℝ} (hb : 0 < b) (hy : 0 ≤ y) :
    0 < (Complex.regularizedHGFun 0 {(b : ℂ)} (y : ℝ)).re := by
  have hterm (n : ℕ) : 0 ≤ y ^ n / (n ! * Gamma (b + n)) := by
    have hbn : 0 < b + (n : ℝ) := by linarith [n.cast_nonneg (α := ℝ)]
    have := Gamma_pos_of_pos hbn
    positivity
  have h0 : 0 < y ^ 0 / ((0 : ℕ)! * Gamma (b + (0 : ℕ))) := by
    have := Gamma_pos_of_pos hb
    simpa using inv_pos.mpr this
  exact hasSum_lt (f := 0) (i := 0) hterm h0 hasSum_zero
    (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re b y)

/-- For `-1 < ν` and every `κ : ℝ`, `0 < besselIRatioDiv ν κ`. -/
theorem besselIRatioDiv_pos {ν : ℝ} (hν : -1 < ν) (κ : ℝ) : 0 < besselIRatioDiv ν κ := by
  rw [besselIRatioDiv_def]
  have hnum := regularizedHGFun_zero_singleton_ofReal_re_pos (b := ν + 2) (by linarith)
    (sq_nonneg (κ / 2))
  have hden := regularizedHGFun_zero_singleton_ofReal_re_pos (b := ν + 1) (by linarith)
    (sq_nonneg (κ / 2))
  positivity

/-- For `-1 < ν` and `0 < κ`, `0 < besselIRatio ν κ`. -/
theorem besselIRatio_pos {ν κ : ℝ} (hν : -1 < ν) (hκ : 0 < κ) : 0 < besselIRatio ν κ :=
  mul_pos hκ (besselIRatioDiv_pos hν κ)

/-- For `-1 < ν` and `0 ≤ κ`, `0 ≤ besselIRatio ν κ`. -/
theorem besselIRatio_nonneg {ν κ : ℝ} (hν : -1 < ν) (hκ : 0 ≤ κ) : 0 ≤ besselIRatio ν κ :=
  mul_nonneg hκ (besselIRatioDiv_pos hν κ).le

/-! ### Real analyticity, Riccati differential equation, and small-argument expansion -/

private lemma analyticAt_regularizedHGFun_zero_singleton_re (b y : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (t : ℝ)).re) y := by
  have h1 : AnalyticAt ℝ (fun t : ℝ ↦ (t : ℂ)) y := Complex.ofRealCLM.analyticAt y
  have h2 : AnalyticAt ℝ (Complex.regularizedHGFun 0 {(b : ℂ)}) (y : ℂ) :=
    (Complex.analyticAt_regularizedHGFun_zero (y : ℂ)).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (h2.comp h1)

/-- For `-1 < ν`, `besselIRatioDiv ν` is real-analytic at every `κ : ℝ`. -/
@[fun_prop]
theorem analyticAt_besselIRatioDiv {ν : ℝ} (hν : -1 < ν) (κ : ℝ) :
    AnalyticAt ℝ (besselIRatioDiv ν) κ := by
  have hsq : AnalyticAt ℝ (fun x : ℝ ↦ (x / 2) ^ 2) κ :=
    (analyticAt_id.div analyticAt_const two_ne_zero).pow 2
  have hnum : AnalyticAt ℝ
      (fun x : ℝ ↦ (1 / 2 : ℝ) *
        (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re) κ :=
    analyticAt_const.mul ((analyticAt_regularizedHGFun_zero_singleton_re (ν + 2) _).comp hsq)
  have hden : AnalyticAt ℝ
      (fun x : ℝ ↦
        (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re) κ :=
    (analyticAt_regularizedHGFun_zero_singleton_re (ν + 1) _).comp hsq
  have hne : (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re ≠ 0 :=
    (regularizedHGFun_zero_singleton_ofReal_re_pos (by linarith) (sq_nonneg _)).ne'
  exact hnum.div hden hne

/-- For `-1 < ν`, `besselIRatioDiv ν` is real-analytic on all of `ℝ`. -/
@[fun_prop]
theorem analyticOnNhd_besselIRatioDiv {ν : ℝ} (hν : -1 < ν) :
    AnalyticOnNhd ℝ (besselIRatioDiv ν) univ :=
  fun κ _ ↦ analyticAt_besselIRatioDiv hν κ

/-- For `-1 < ν`, `besselIRatio ν` is real-analytic at every `κ : ℝ`. -/
@[fun_prop]
theorem analyticAt_besselIRatio {ν : ℝ} (hν : -1 < ν) (κ : ℝ) :
    AnalyticAt ℝ (besselIRatio ν) κ :=
  analyticAt_id.mul (analyticAt_besselIRatioDiv hν κ)

/-- For `-1 < ν`, `besselIRatio ν` is real-analytic on all of `ℝ`. -/
@[fun_prop]
theorem analyticOnNhd_besselIRatio {ν : ℝ} (hν : -1 < ν) :
    AnalyticOnNhd ℝ (besselIRatio ν) univ :=
  fun κ _ ↦ analyticAt_besselIRatio hν κ

/-- For `-1 < ν`, `besselIRatioDiv ν` is `ContDiff ℝ n` for every regularity `n`. -/
@[fun_prop]
theorem contDiff_besselIRatioDiv {ν : ℝ} (hν : -1 < ν) {n : WithTop ℕ∞} :
    ContDiff ℝ n (besselIRatioDiv ν) :=
  (analyticOnNhd_besselIRatioDiv hν).contDiff

/-- For `-1 < ν`, `besselIRatio ν` is `ContDiff ℝ n` for every regularity `n`. -/
@[fun_prop]
theorem contDiff_besselIRatio {ν : ℝ} (hν : -1 < ν) {n : WithTop ℕ∞} :
    ContDiff ℝ n (besselIRatio ν) :=
  (analyticOnNhd_besselIRatio hν).contDiff

/-- For `-1 < ν`, `besselIRatioDiv ν` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_besselIRatioDiv {ν : ℝ} (hν : -1 < ν) :
    Continuous (besselIRatioDiv ν) :=
  continuous_iff_continuousAt.mpr fun κ ↦ (analyticAt_besselIRatioDiv hν κ).continuousAt

/-- For `-1 < ν`, `besselIRatio ν` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_besselIRatio {ν : ℝ} (hν : -1 < ν) :
    Continuous (besselIRatio ν) :=
  continuous_iff_continuousAt.mpr fun κ ↦ (analyticAt_besselIRatio hν κ).continuousAt

private lemma hasDerivAt_besselIRatio_of_pos {ν κ : ℝ} (hν : -1 < ν) (hκ : 0 < κ) :
    HasDerivAt (besselIRatio ν)
      (1 - (2 * ν + 1) / κ * besselIRatio ν κ - besselIRatio ν κ ^ 2) κ := by
  have hI0 : HasDerivAt (besselI ν) (besselI (ν + 1) κ + ν / κ * besselI ν κ) κ :=
    hasDerivAt_besselI ν hκ.ne'
  have hI1 : HasDerivAt (besselI (ν + 1)) (besselI ν κ - (ν + 1) / κ * besselI (ν + 1) κ) κ := by
    have hrec := besselI_sub_besselI (ν + 1) hκ.ne'
    rw [add_sub_cancel_right] at hrec
    exact (hasDerivAt_besselI (ν + 1) hκ.ne').congr_deriv (by linear_combination -hrec)
  have hpos : besselI ν κ ≠ 0 := (besselI_pos hν hκ).ne'
  have hq := hI1.div hI0 hpos
  have hev : (fun x ↦ besselI (ν + 1) x / besselI ν x) =ᶠ[𝓝 κ] besselIRatio ν := by
    filter_upwards [eventually_gt_nhds hκ] with x hx
    exact (besselIRatio_eq_div ν hx).symm
  refine (hq.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [besselIRatio_eq_div ν hκ]
  field_simp [hκ.ne', hpos]
  ring

/-- **Riccati differential equation** for the modified Bessel ratio: for `-1 < ν` and `κ ≠ 0`,
`A_ν'(κ) = 1 - (2 * ν + 1) / κ * A_ν(κ) - A_ν(κ)^2`. -/
theorem hasDerivAt_besselIRatio {ν κ : ℝ} (hν : -1 < ν) (hκ : κ ≠ 0) :
    HasDerivAt (besselIRatio ν)
      (1 - (2 * ν + 1) / κ * besselIRatio ν κ - besselIRatio ν κ ^ 2) κ := by
  rcases hκ.lt_or_gt with hneg | hpos
  · have hpos' : 0 < -κ := neg_pos.mpr hneg
    have hd := ((hasDerivAt_besselIRatio_of_pos hν hpos').comp κ (hasDerivAt_neg κ)).neg
    have heq : (-besselIRatio ν ∘ Neg.neg) = besselIRatio ν := funext fun x ↦ by
      simp [Pi.neg_apply, besselIRatio_neg]
    rw [heq] at hd
    refine hd.congr_deriv ?_
    simp only [besselIRatio_neg]
    field_simp [hκ]
  · exact hasDerivAt_besselIRatio_of_pos hν hpos

/-- Derivative at the origin: for `-1 < ν`, `A_ν'(0) = (2 * (ν + 1))⁻¹`. -/
theorem hasDerivAt_besselIRatio_zero {ν : ℝ} (hν : -1 < ν) :
    HasDerivAt (besselIRatio ν) (2 * (ν + 1))⁻¹ 0 := by
  have hd :=
    (hasDerivAt_id' (0 : ℝ)).mul (analyticAt_besselIRatioDiv hν 0).differentiableAt.hasDerivAt
  have heq : ((fun x : ℝ ↦ x) * besselIRatioDiv ν) = besselIRatio ν := funext (besselIRatio_def ν)
  rw [heq] at hd
  simpa [besselIRatioDiv_zero hν] using hd

/-- Value of the derivative at `0`: for `-1 < ν`, `deriv (besselIRatio ν) 0 = (2 * (ν + 1))⁻¹`. -/
theorem deriv_besselIRatio_zero {ν : ℝ} (hν : -1 < ν) :
    deriv (besselIRatio ν) 0 = (2 * (ν + 1))⁻¹ :=
  (hasDerivAt_besselIRatio_zero hν).deriv

/-- Origin slope limit: for `-1 < ν`, `besselIRatio ν κ / κ → (2 * (ν + 1))⁻¹` as `κ → 0`, `κ ≠ 0`.
-/
theorem tendsto_besselIRatio_div_self_zero {ν : ℝ} (hν : -1 < ν) :
    Tendsto (fun κ : ℝ ↦ besselIRatio ν κ / κ) (𝓝[≠] 0) (𝓝 (2 * (ν + 1))⁻¹) := by
  have hcont : Tendsto (besselIRatioDiv ν) (𝓝[≠] 0) (𝓝 (2 * (ν + 1))⁻¹) := by
    rw [← besselIRatioDiv_zero hν]
    exact (continuous_besselIRatioDiv hν).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact besselIRatioDiv_eq_div ν hκ

/-- Cubic remainder estimate near `0`: for `-1 < ν`,
`A_ν(κ) - κ / (2 * (ν + 1)) = O(κ ^ 3)` as `κ → 0`. -/
theorem besselIRatio_sub_linear_isBigO {ν : ℝ} (hν : -1 < ν) :
    (fun κ : ℝ ↦ besselIRatio ν κ - κ / (2 * (ν + 1))) =O[𝓝 0] (fun κ : ℝ ↦ κ ^ 3) := by
  let g : ℝ → ℝ := fun y ↦
    (1 / 2) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} (y : ℝ)).re /
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} (y : ℝ)).re
  have hg_an : AnalyticAt ℝ g 0 :=
    (analyticAt_const.mul (analyticAt_regularizedHGFun_zero_singleton_re (ν + 2) 0)).div
      (analyticAt_regularizedHGFun_zero_singleton_re (ν + 1) 0)
      (regularizedHGFun_zero_singleton_ofReal_re_pos (by linarith) le_rfl).ne'
  have hgo : (fun y : ℝ ↦ g y - g 0) =O[𝓝 0] (fun y : ℝ ↦ y) := by
    simpa [sub_zero] using hg_an.differentiableAt.hasDerivAt.isBigO_sub
  have hsq_tend : Tendsto (fun κ : ℝ ↦ (κ / 2) ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun κ : ℝ ↦ (κ / 2) ^ 2).tendsto 0
  have hdiv_sq : (fun κ : ℝ ↦ (κ / 2) ^ 2) =O[𝓝 0] (fun κ : ℝ ↦ κ ^ 2) :=
    isBigO_of_le (𝓝 0) fun κ ↦ by
      rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg κ]
  have hmul := (isBigO_refl (fun κ : ℝ ↦ κ) (𝓝 0)).mul ((hgo.comp_tendsto hsq_tend).trans hdiv_sq)
  have hg0 : g 0 = (2 * (ν + 1))⁻¹ := by
    have hzero : ((0 / 2 : ℝ) ^ 2 : ℝ) = 0 := by norm_num
    rw [← besselIRatioDiv_zero hν, besselIRatioDiv_def, hzero]
  refine hmul.congr (fun κ ↦ ?_) (fun κ ↦ by ring)
  rw [besselIRatio_def, besselIRatioDiv_def, hg0, div_eq_mul_inv]
  dsimp only [Function.comp_apply, g]
  ring

/-! ### Half-integer base case, Poisson integral ratio, monotonicity, and asymptotics -/

/-- Base case `ν = -1 / 2`: `A_{-1/2}(κ) = tanh κ` for every real `κ`. -/
theorem besselIRatio_neg_one_half (κ : ℝ) : besselIRatio (-1 / 2) κ = tanh κ := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · have hpos' : 0 < -κ := neg_pos.mpr hneg
    have h := besselIRatio_eq_div (-1 / 2) hpos'
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, besselI_one_half hpos', besselI_neg_one_half hpos',
      mul_div_mul_left _ _ (sqrt_pos.mpr (by positivity)).ne', ← tanh_eq_sinh_div_cosh,
      besselIRatio_neg, tanh_neg] at h
    linarith
  · simp
  · rw [besselIRatio_eq_div (-1 / 2) hpos, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      besselI_one_half hpos, besselI_neg_one_half hpos,
      mul_div_mul_left _ _ (sqrt_pos.mpr (by positivity)).ne', ← tanh_eq_sinh_div_cosh]

private def poissonMoment (ν : ℝ) (k : ℕ) (κ : ℝ) : ℝ :=
  ∫ s in Ioo (-1 : ℝ) 1, s ^ k * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2)

private lemma integrableOn_poissonWeight {ν : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).1
    (intervalIntegrable_poissonBesselI hν 0)
  simpa using h

private lemma integrableOn_poissonMoment {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) (κ : ℝ) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
  have hw := integrableOn_poissonWeight hν
  refine (hw.const_mul (exp |κ|)).mono'
    (((by fun_prop : Continuous fun s : ℝ ↦ s ^ k * exp (κ * s)).aestronglyMeasurable).mul
      hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hw_nn : 0 ≤ (1 - s ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [hs.1, hs.2]) _
  have hs_le : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
  have hks : κ * s ≤ |κ| := calc
    κ * s ≤ |κ * s| := le_abs_self _
    _ = |κ| * |s| := abs_mul κ s
    _ ≤ |κ| * 1 := mul_le_mul_of_nonneg_left hs_le (abs_nonneg κ)
    _ = |κ| := mul_one _
  rw [norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (exp_pos _), abs_of_nonneg hw_nn]
  calc |s| ^ k * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2)
      ≤ 1 * exp |κ| * (1 - s ^ 2) ^ (ν - 1 / 2) := by
        gcongr
        exact pow_le_one₀ (abs_nonneg s) hs_le
    _ = exp |κ| * (1 - s ^ 2) ^ (ν - 1 / 2) := by ring

private lemma setIntegral_Ioo_pos_of_continuousOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Ioo (-1) 1)) (hint : IntegrableOn f (Ioo (-1) 1))
    (hnn : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 ≤ f s) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (-1 : ℝ) 1)
    (hpos : 0 < f s₀) :
    0 < ∫ s in Ioo (-1 : ℝ) 1, f s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn)) hint]
  have hU_open : IsOpen (Ioo (-1 : ℝ) 1 ∩ f ⁻¹' Ioi 0) :=
    hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hU_pos : 0 < volume (Ioo (-1 : ℝ) 1 ∩ f ⁻¹' Ioi 0) :=
    hU_open.measure_pos volume ⟨s₀, hs₀, hpos⟩
  refine lt_of_lt_of_le hU_pos (measure_mono ?_)
  intro s ⟨hsI, hspos⟩
  exact ⟨ne_of_gt hspos, hsI⟩

private lemma continuousOn_poissonWeight (ν : ℝ) :
    ContinuousOn (fun s : ℝ ↦ (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) :=
  (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun s hs ↦
    Or.inl (by change 1 - s ^ 2 ≠ 0; nlinarith [hs.1, hs.2])

private lemma poissonMoment_zero_pos {ν : ℝ} (hν : -1 / 2 < ν) (κ : ℝ) :
    0 < poissonMoment ν 0 κ := by
  refine setIntegral_Ioo_pos_of_continuousOn
    (((by fun_prop : Continuous fun s : ℝ ↦ s ^ 0 * exp (κ * s)).continuousOn).mul
      (continuousOn_poissonWeight ν))
    (integrableOn_poissonMoment hν 0 κ)
    (fun s hs ↦ by
      have h1 : 0 ≤ (1 - s ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [hs.1, hs.2]) _
      positivity)
    (s₀ := 0) (by norm_num) (by simp)

private lemma hasDerivAt_poissonMoment {ν : ℝ} (hν : -1 / 2 < ν) (k : ℕ) (κ : ℝ) :
    HasDerivAt (poissonMoment ν k) (poissonMoment ν (k + 1) κ) κ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioo (-1 : ℝ) 1))
    (F := fun x s ↦ s ^ k * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
    (F' := fun x s ↦ s ^ (k + 1) * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
    (s := Ioo (κ - 1) (κ + 1)) (x₀ := κ)
    (bound := fun s ↦ exp (|κ| + 1) * (1 - s ^ 2) ^ (ν - 1 / 2))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x ↦ (integrableOn_poissonMoment hν k x).aestronglyMeasurable)
    (integrableOn_poissonMoment hν k κ)
    (integrableOn_poissonMoment hν (k + 1) κ).aestronglyMeasurable
    ?_ ((integrableOn_poissonWeight hν).const_mul (exp (|κ| + 1))) ?_
  · exact h.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs x hx
    have hw_nn : 0 ≤ (1 - s ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    have hs_le : |s| ≤ 1 := abs_le.mpr ⟨hs.1.le, hs.2.le⟩
    have hx_le : |x| ≤ |κ| + 1 := abs_le.mpr
      ⟨by linarith [neg_abs_le κ, hx.1], by linarith [le_abs_self κ, hx.2]⟩
    have hxs : x * s ≤ |κ| + 1 := calc
      x * s ≤ |x * s| := le_abs_self _
      _ = |x| * |s| := abs_mul x s
      _ ≤ (|κ| + 1) * 1 := mul_le_mul hx_le hs_le (abs_nonneg s) (by positivity)
      _ = |κ| + 1 := mul_one _
    rw [norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (exp_pos _), abs_of_nonneg hw_nn]
    calc |s| ^ (k + 1) * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)
        ≤ 1 * exp (|κ| + 1) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
          gcongr
          exact pow_le_one₀ (abs_nonneg s) hs_le
      _ = exp (|κ| + 1) * (1 - s ^ 2) ^ (ν - 1 / 2) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s _ x _
    have hexp : HasDerivAt (fun y : ℝ ↦ exp (y * s)) (exp (x * s) * s) x := by
      simpa using ((hasDerivAt_id' x).mul_const s).exp
    refine ((hexp.const_mul (s ^ k)).mul_const ((1 - s ^ 2) ^ (ν - 1 / 2))).congr_deriv ?_
    ring

private lemma poissonMoment_zero_neg (ν κ : ℝ) :
    poissonMoment ν 0 (-κ) = poissonMoment ν 0 κ := by
  unfold poissonMoment
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun s : ℝ ↦ exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
  simpa only [pow_zero, one_mul, neg_neg, mul_neg, neg_sq, neg_mul] using h

private lemma regularizedHGFun_eq_poissonMoment_of_pos {ν κ : ℝ} (hν : -1 / 2 < ν) (hκ : 0 < κ) :
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re =
      (Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 κ := by
  have h1 := besselI_eq_poisson_integral hν hκ
  rw [besselI_eq_rpow_mul] at h1
  have hpow : (κ / 2) ^ ν ≠ 0 := (rpow_pos_of_pos (half_pos hκ) ν).ne'
  have hint : ∫ s in (-1 : ℝ)..1, exp (-κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
      poissonMoment ν 0 κ := by
    have hsym := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun s : ℝ ↦ exp (-κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2))
    have hsym' : ∫ s in (-1 : ℝ)..1, exp (-κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
        ∫ s in (-1 : ℝ)..1, exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
      simpa only [neg_neg, neg_sq, mul_neg, neg_mul] using hsym.symm
    rw [hsym', intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    simp [poissonMoment]
  rw [hint] at h1
  have h1' : (κ / 2) ^ ν *
      (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re =
      (κ / 2) ^ ν * ((Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 κ) := by
    calc (κ / 2) ^ ν *
          (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re
        = (κ * 2⁻¹) ^ ν *
            (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ * 2⁻¹) ^ 2 : ℝ)).re := by
          simp [div_eq_mul_inv]
      _ = (κ * 2⁻¹) ^ ν / (Gamma (ν + 1 / 2) * sqrt π) * poissonMoment ν 0 κ := h1
      _ = (κ / 2) ^ ν * ((Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 κ) := by
          simp [div_eq_mul_inv, mul_assoc]
  exact mul_left_cancel₀ hpow h1'

private lemma regularizedHGFun_eq_poissonMoment {ν : ℝ} (hν : -1 / 2 < ν) (κ : ℝ) :
    (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re =
      (Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 κ := by
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · have h := regularizedHGFun_eq_poissonMoment_of_pos hν (neg_pos.mpr hneg)
    simpa [neg_div, poissonMoment_zero_neg] using h
  · have hL : Tendsto (fun x : ℝ ↦
        (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re) (𝓝[>] 0)
        (𝓝 (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((0 / 2 : ℝ) ^ 2 : ℝ)).re) :=
      ((Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
        (f := fun x : ℝ ↦ (ν + 1, (x / 2) ^ 2)) (by fun_prop)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hR : Tendsto (fun x : ℝ ↦ (Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 x) (𝓝[>] 0)
        (𝓝 ((Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 0)) :=
      (((hasDerivAt_poissonMoment hν 0 0).continuousAt.tendsto.const_mul _)).mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique hL (hR.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (regularizedHGFun_eq_poissonMoment_of_pos hν hx).symm
  · exact regularizedHGFun_eq_poissonMoment_of_pos hν hpos

private lemma besselIRatio_eq_poissonMoment_div {ν : ℝ} (hν : -1 / 2 < ν) (κ : ℝ) :
    besselIRatio ν κ = poissonMoment ν 1 κ / poissonMoment ν 0 κ := by
  have hdL : HasDerivAt
      (fun x : ℝ ↦ (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re)
      ((κ / 2) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re) κ := by
    have hq : HasDerivAt (fun x : ℝ ↦ (x / 2) ^ 2) (κ / 2) κ :=
      (((hasDerivAt_id' κ).div_const 2).pow 2).congr_deriv (by ring)
    have hF := (Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re (ν + 1)
      ((κ / 2) ^ 2)).comp κ hq
    refine hF.congr_deriv ?_
    have hcast : ((ν + 1 : ℝ) : ℂ) + 1 = ((ν + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, mul_comm]
  have hdR : HasDerivAt
      (fun x : ℝ ↦ (Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 x)
      ((Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 1 κ) κ :=
    (hasDerivAt_poissonMoment hν 0 κ).const_mul _
  have heq : (fun x : ℝ ↦ (Complex.regularizedHGFun 0 {((ν + 1 : ℝ) : ℂ)} ((x / 2) ^ 2 : ℝ)).re) =
      fun x : ℝ ↦ (Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 x :=
    funext (regularizedHGFun_eq_poissonMoment hν)
  rw [heq] at hdL
  have hnum : (κ / 2) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re =
      (Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 1 κ := hdL.unique hdR
  have hden := regularizedHGFun_eq_poissonMoment hν κ
  have hc : (Gamma (ν + 1 / 2) * sqrt π)⁻¹ ≠ 0 := by
    have hG := Gamma_pos_of_pos (by linarith : 0 < ν + 1 / 2)
    have hpi := sqrt_pos.mpr pi_pos
    positivity
  rw [besselIRatio_def, besselIRatioDiv_def, hden,
    show κ * ((1 / 2) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re /
      ((Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 κ)) =
      ((κ / 2) * (Complex.regularizedHGFun 0 {((ν + 2 : ℝ) : ℂ)} ((κ / 2) ^ 2 : ℝ)).re) /
      ((Gamma (ν + 1 / 2) * sqrt π)⁻¹ * poissonMoment ν 0 κ) by ring,
    hnum, mul_div_mul_left _ _ hc]

/-- **Poisson integral representation of the modified Bessel ratio**: for `-1 / 2 < ν` and every
real `κ`, `A_ν(κ)` equals the ratio of `∫ s in (-1)..1, s * exp (κ * s) * (1 - s^2)^(ν - 1/2)`
to `∫ s in (-1)..1, exp (κ * s) * (1 - s^2)^(ν - 1/2)`. -/
theorem besselIRatio_eq_poisson_integral {ν : ℝ} (hν : -1 / 2 < ν) (κ : ℝ) :
    besselIRatio ν κ =
      (∫ s in (-1 : ℝ)..1, s * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) /
        (∫ s in (-1 : ℝ)..1, exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) := by
  rw [besselIRatio_eq_poissonMoment_div hν κ,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
  simp [poissonMoment]

/-- Strict unit bound: for `-1 / 2 ≤ ν` and every real `κ`, `|besselIRatio ν κ| < 1`. -/
theorem abs_besselIRatio_lt_one {ν : ℝ} (hν : -1 / 2 ≤ ν) (κ : ℝ) :
    |besselIRatio ν κ| < 1 := by
  rcases hν.eq_or_lt with rfl | hlt
  · rw [besselIRatio_neg_one_half, tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (cosh_pos κ),
      div_lt_one (cosh_pos κ), abs_lt]
    constructor
    · rw [sinh_eq, cosh_eq]; linarith [exp_pos κ]
    · rw [sinh_eq, cosh_eq]; linarith [exp_pos (-κ)]
  · suffices h1 : ∀ x : ℝ, besselIRatio ν x < 1 by
      rw [abs_lt]
      exact ⟨by linarith [h1 (-κ), besselIRatio_neg ν κ], h1 κ⟩
    intro x
    rw [besselIRatio_eq_poissonMoment_div hlt x, div_lt_one (poissonMoment_zero_pos hlt x)]
    have hdiff : poissonMoment ν 0 x - poissonMoment ν 1 x =
        ∫ s in Ioo (-1 : ℝ) 1, (1 - s) * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
      unfold poissonMoment
      rw [← integral_sub (integrableOn_poissonMoment hlt 0 x) (integrableOn_poissonMoment hlt 1 x)]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      simp only [pow_zero, pow_one, one_mul]
      ring
    have hint_diff : IntegrableOn
        (fun s : ℝ ↦ (1 - s) * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
      have hs := (integrableOn_poissonMoment hlt 0 x).sub (integrableOn_poissonMoment hlt 1 x)
      refine hs.congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      change s ^ 0 * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) -
          s ^ 1 * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
        (1 - s) * exp (x * s) * (1 - s ^ 2) ^ (ν - 1 / 2)
      rw [pow_zero, pow_one, one_mul]
      ring
    have hpos : 0 < poissonMoment ν 0 x - poissonMoment ν 1 x := by
      rw [hdiff]
      refine setIntegral_Ioo_pos_of_continuousOn
        (((by fun_prop : Continuous fun s : ℝ ↦ (1 - s) * exp (x * s)).continuousOn).mul
          (continuousOn_poissonWeight ν))
        hint_diff
        (fun s hs ↦ by
          have h1s : 0 ≤ 1 - s := by linarith [hs.2]
          have hw : 0 ≤ (1 - s ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [hs.1, hs.2]) _
          positivity)
        (s₀ := 0) (by norm_num) (by simp)
    linarith

/-- Strict upper bound: for `-1 / 2 ≤ ν` and every real `κ`, `besselIRatio ν κ < 1`. -/
theorem besselIRatio_lt_one {ν : ℝ} (hν : -1 / 2 ≤ ν) (κ : ℝ) : besselIRatio ν κ < 1 :=
  (abs_lt.mp (abs_besselIRatio_lt_one hν κ)).2

/-- Strict positivity of the derivative: for `-1 / 2 ≤ ν` and every real `κ`,
`0 < deriv (besselIRatio ν) κ`. -/
theorem deriv_besselIRatio_pos {ν : ℝ} (hν : -1 / 2 ≤ ν) (κ : ℝ) :
    0 < deriv (besselIRatio ν) κ := by
  rcases hν.eq_or_lt with rfl | hlt
  · have heq : besselIRatio (-1 / 2) = tanh := funext besselIRatio_neg_one_half
    rw [heq]
    have hd : HasDerivAt tanh ((cosh κ ^ 2)⁻¹) κ := by
      have h : tanh = fun x ↦ sinh x / cosh x := funext tanh_eq_sinh_div_cosh
      rw [h]
      refine ((hasDerivAt_sinh κ).div (hasDerivAt_cosh κ) (cosh_pos κ).ne').congr_deriv ?_
      have hsq : cosh κ ^ 2 - sinh κ ^ 2 = 1 := cosh_sq_sub_sinh_sq κ
      field_simp [(cosh_pos κ).ne']
      linarith
    rw [hd.deriv]
    positivity
  · have hM0 : 0 < poissonMoment ν 0 κ := poissonMoment_zero_pos hlt κ
    have hd : HasDerivAt (besselIRatio ν)
        ((poissonMoment ν 2 κ * poissonMoment ν 0 κ - poissonMoment ν 1 κ ^ 2) /
          poissonMoment ν 0 κ ^ 2) κ := by
      have heq : besselIRatio ν = fun x ↦ poissonMoment ν 1 x / poissonMoment ν 0 x :=
        funext (besselIRatio_eq_poissonMoment_div hlt)
      rw [heq]
      refine ((hasDerivAt_poissonMoment hlt 1 κ).div
        (hasDerivAt_poissonMoment hlt 0 κ) hM0.ne').congr_deriv ?_
      ring
    rw [hd.deriv]
    refine div_pos ?_ (sq_pos_of_pos hM0)
    set μ : ℝ := poissonMoment ν 1 κ / poissonMoment ν 0 κ
    have hvar_eq :
        ∫ s in Ioo (-1 : ℝ) 1, (s - μ) ^ 2 * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2) =
          (poissonMoment ν 2 κ * poissonMoment ν 0 κ - poissonMoment ν 1 κ ^ 2) /
            poissonMoment ν 0 κ := by
      have hlin :
          (∫ s in Ioo (-1 : ℝ) 1, (s - μ) ^ 2 * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) =
            poissonMoment ν 2 κ - 2 * μ * poissonMoment ν 1 κ + μ ^ 2 * poissonMoment ν 0 κ := by
        have h1 := integrableOn_poissonMoment hlt 2 κ
        have h2 := (integrableOn_poissonMoment hlt 1 κ).const_mul (2 * μ)
        have h3 := (integrableOn_poissonMoment hlt 0 κ).const_mul (μ ^ 2)
        have hsub : ∫ a in Ioo (-1 : ℝ) 1,
            (a ^ 2 * exp (κ * a) * (1 - a ^ 2) ^ (ν - 1 / 2) -
              2 * μ * (a ^ 1 * exp (κ * a) * (1 - a ^ 2) ^ (ν - 1 / 2))) =
            poissonMoment ν 2 κ - 2 * μ * poissonMoment ν 1 κ := by
          unfold poissonMoment
          rw [← integral_const_mul]
          exact integral_sub h1 h2
        have hadd : ∫ a in Ioo (-1 : ℝ) 1,
            ((a ^ 2 * exp (κ * a) * (1 - a ^ 2) ^ (ν - 1 / 2) -
              2 * μ * (a ^ 1 * exp (κ * a) * (1 - a ^ 2) ^ (ν - 1 / 2))) +
              μ ^ 2 * (a ^ 0 * exp (κ * a) * (1 - a ^ 2) ^ (ν - 1 / 2))) =
            (poissonMoment ν 2 κ - 2 * μ * poissonMoment ν 1 κ) +
              μ ^ 2 * poissonMoment ν 0 κ := by
          rw [← hsub]
          unfold poissonMoment
          rw [← integral_const_mul]
          exact integral_add (h1.sub h2) h3
        rw [← hadd]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [pow_zero, pow_one, one_mul]
        ring
      rw [hlin]
      dsimp only [μ]
      field_simp [hM0.ne']
      ring
    have hint_var : IntegrableOn
        (fun s : ℝ ↦ (s - μ) ^ 2 * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2)) (Ioo (-1) 1) := by
      have h1 := integrableOn_poissonMoment hlt 2 κ
      have h2 := (integrableOn_poissonMoment hlt 1 κ).const_mul (2 * μ)
      have h3 := (integrableOn_poissonMoment hlt 0 κ).const_mul (μ ^ 2)
      refine ((h1.sub h2).add h3).congr_fun (fun s _ ↦ ?_) measurableSet_Ioo
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have hvar_pos :
        0 < ∫ s in Ioo (-1 : ℝ) 1, (s - μ) ^ 2 * exp (κ * s) * (1 - s ^ 2) ^ (ν - 1 / 2) := by
      let s₀ : ℝ := if μ = 0 then 1 / 2 else 0
      have hs₀_mem : s₀ ∈ Ioo (-1 : ℝ) 1 := by
        dsimp only [s₀]; split_ifs <;> norm_num
      have hs₀_ne : s₀ - μ ≠ 0 := by
        dsimp only [s₀]; split_ifs with hμ <;> [norm_num [hμ]; simp [hμ]]
      have hs₀_pos : 0 < (s₀ - μ) ^ 2 * exp (κ * s₀) * (1 - s₀ ^ 2) ^ (ν - 1 / 2) := by
        have h1 : 0 < 1 - s₀ ^ 2 := by nlinarith [hs₀_mem.1, hs₀_mem.2]
        have hsq : 0 < (s₀ - μ) ^ 2 := sq_pos_of_ne_zero hs₀_ne
        positivity
      exact setIntegral_Ioo_pos_of_continuousOn
        (((by fun_prop : Continuous fun s : ℝ ↦ (s - μ) ^ 2 * exp (κ * s)).continuousOn).mul
          (continuousOn_poissonWeight ν))
        hint_var
        (fun s hs ↦ by
          have hw : 0 ≤ (1 - s ^ 2) ^ (ν - 1 / 2) := rpow_nonneg (by nlinarith [hs.1, hs.2]) _
          positivity)
        hs₀_mem hs₀_pos
    rw [hvar_eq] at hvar_pos
    exact (div_pos_iff_of_pos_right hM0).mp hvar_pos

/-- Strict monotonicity: for `-1 / 2 ≤ ν`, `besselIRatio ν` is strictly increasing on `ℝ`. -/
theorem strictMono_besselIRatio {ν : ℝ} (hν : -1 / 2 ≤ ν) : StrictMono (besselIRatio ν) :=
  strictMono_of_deriv_pos fun κ ↦ deriv_besselIRatio_pos hν κ

/-- Positive infinity limit: for every real `ν`, `besselIRatio ν κ → 1` as `κ → +∞`. -/
theorem tendsto_besselIRatio_atTop (ν : ℝ) : Tendsto (besselIRatio ν) atTop (𝓝 1) := by
  have h1 := tendsto_sqrt_mul_exp_neg_mul_besselI (ν + 1)
  have h0 := tendsto_sqrt_mul_exp_neg_mul_besselI ν
  have hdiv : Tendsto (fun x : ℝ ↦
      (sqrt (2 * π * x) * exp (-x) * besselI (ν + 1) x) /
        (sqrt (2 * π * x) * exp (-x) * besselI ν x)) atTop (𝓝 1) := by
    simpa [Pi.div_def] using h1.div h0 one_ne_zero
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hfac : sqrt (2 * π * x) * exp (-x) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hfac, besselIRatio_eq_div ν hx]

/-- Negative infinity limit: for every real `ν`, `besselIRatio ν κ → -1` as `κ → -∞`. -/
theorem tendsto_besselIRatio_atBot (ν : ℝ) : Tendsto (besselIRatio ν) atBot (𝓝 (-1)) := by
  have h := ((tendsto_besselIRatio_atTop ν).comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x ↦ ?_
  simp [besselIRatio_neg]

/-- Exact range: for `-1 / 2 ≤ ν`, `Set.range (besselIRatio ν) = Set.Ioo (-1) 1`. -/
theorem range_besselIRatio {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    range (besselIRatio ν) = Ioo (-1) 1 := by
  ext r
  constructor
  · rintro ⟨κ, rfl⟩
    exact abs_lt.mp (abs_besselIRatio_lt_one hν κ)
  · rintro ⟨hr1, hr2⟩
    obtain ⟨a, ha⟩ := eventually_atBot.mp
      ((tendsto_besselIRatio_atBot ν).eventually (Iio_mem_nhds hr1))
    obtain ⟨b, hb⟩ := eventually_atTop.mp
      ((tendsto_besselIRatio_atTop ν).eventually (Ioi_mem_nhds hr2))
    have hab : a ≤ max a b := le_max_left a b
    have hcont : ContinuousOn (besselIRatio ν) (Icc a (max a b)) :=
      (continuous_besselIRatio (by linarith)).continuousOn
    have hfa : besselIRatio ν a ≤ r := (ha a le_rfl).le
    have hfb : r ≤ besselIRatio ν (max a b) := (hb (max a b) (le_max_right a b)).le
    obtain ⟨κ, _, hκ⟩ := intermediate_value_Icc hab hcont ⟨hfa, hfb⟩
    exact ⟨κ, hκ⟩

/-- Image of `[0, ∞)`: for `-1 / 2 ≤ ν`, `besselIRatio ν '' Set.Ici 0 = Set.Ico 0 1`. -/
theorem image_besselIRatio_Ici_zero {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    besselIRatio ν '' Ici 0 = Ico 0 1 := by
  ext r
  constructor
  · rintro ⟨κ, hκ, rfl⟩
    exact ⟨besselIRatio_nonneg (by linarith) hκ, besselIRatio_lt_one hν κ⟩
  · rintro ⟨hr0, hr1⟩
    have hmem : r ∈ range (besselIRatio ν) := by
      rw [range_besselIRatio hν]
      exact ⟨by linarith, hr1⟩
    obtain ⟨κ, rfl⟩ := hmem
    refine ⟨κ, ?_, rfl⟩
    have h0 : besselIRatio ν 0 ≤ besselIRatio ν κ := by simpa using hr0
    exact (strictMono_besselIRatio hν).le_iff_le.mp h0

/-! ### Analytic inverse `besselIRatioInv` and quotient `besselIRatioInvDiv` -/

/-- Left inverse identity: for `-1 / 2 ≤ ν` and every `κ : ℝ`,
`besselIRatioInv ν (besselIRatio ν κ) = κ`. -/
theorem besselIRatioInv_besselIRatio {ν : ℝ} (hν : -1 / 2 ≤ ν) (κ : ℝ) :
    besselIRatioInv ν (besselIRatio ν κ) = κ :=
  Function.leftInverse_invFun (strictMono_besselIRatio hν).injective κ

/-- Right inverse identity: for `-1 / 2 ≤ ν` and `r ∈ (-1, 1)`,
`besselIRatio ν (besselIRatioInv ν r) = r`. -/
theorem besselIRatio_besselIRatioInv {ν r : ℝ} (hν : -1 / 2 ≤ ν) (hr : r ∈ Ioo (-1) 1) :
    besselIRatio ν (besselIRatioInv ν r) = r := by
  have hmem : r ∈ range (besselIRatio ν) := by rwa [range_besselIRatio hν]
  exact Function.invFun_eq hmem

@[simp, grind =]
theorem besselIRatioInv_zero {ν : ℝ} (hν : -1 / 2 ≤ ν) : besselIRatioInv ν 0 = 0 := by
  calc besselIRatioInv ν 0 = besselIRatioInv ν (besselIRatio ν 0) := by simp
    _ = 0 := besselIRatioInv_besselIRatio hν 0

/-- Oddness of `besselIRatioInv ν` on `(-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem besselIRatioInv_neg {ν r : ℝ} (hν : -1 / 2 ≤ ν) (hr : r ∈ Ioo (-1) 1) :
    besselIRatioInv ν (-r) = -besselIRatioInv ν r := by
  have hneg : -r ∈ Ioo (-1) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  apply (strictMono_besselIRatio hν).injective
  rw [besselIRatio_besselIRatioInv hν hneg, besselIRatio_neg, besselIRatio_besselIRatioInv hν hr]

/-- Strict positivity of `besselIRatioInv ν` on `(0, 1)` for `-1 / 2 ≤ ν`. -/
theorem besselIRatioInv_pos {ν r : ℝ} (hν : -1 / 2 ≤ ν) (hr : r ∈ Ioo 0 1) :
    0 < besselIRatioInv ν r := by
  have hr' : r ∈ Ioo (-1) 1 := ⟨by linarith [hr.1], hr.2⟩
  refine (strictMono_besselIRatio hν).lt_iff_lt.mp ?_
  rw [besselIRatio_zero, besselIRatio_besselIRatioInv hν hr']
  exact hr.1

/-- Nonnegativity of `besselIRatioInv ν` on `[0, 1)` for `-1 / 2 ≤ ν`. -/
theorem besselIRatioInv_nonneg {ν r : ℝ} (hν : -1 / 2 ≤ ν) (hr : r ∈ Ico 0 1) :
    0 ≤ besselIRatioInv ν r := by
  rcases hr.1.eq_or_lt with rfl | hpos
  · simp [besselIRatioInv_zero hν]
  · exact (besselIRatioInv_pos hν ⟨hpos, hr.2⟩).le

/-- Strict monotonicity of `besselIRatioInv ν` on `(-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem strictMonoOn_besselIRatioInv {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    StrictMonoOn (besselIRatioInv ν) (Ioo (-1) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  refine (strictMono_besselIRatio hν).lt_iff_lt.mp ?_
  rw [besselIRatio_besselIRatioInv hν hr₁, besselIRatio_besselIRatioInv hν hr₂]
  exact hlt

/-- Strict monotonicity of `besselIRatioInv ν` on `[0, 1)` for `-1 / 2 ≤ ν`. -/
theorem strictMonoOn_besselIRatioInv_Ico {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    StrictMonoOn (besselIRatioInv ν) (Ico 0 1) :=
  (strictMonoOn_besselIRatioInv hν).mono fun _ hr ↦ ⟨by linarith [hr.1], hr.2⟩

/-- Real analyticity of `besselIRatioInv ν` at every `r ∈ (-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem analyticAt_besselIRatioInv {ν r : ℝ} (hν : -1 / 2 ≤ ν) (hr : r ∈ Ioo (-1) 1) :
    AnalyticAt ℝ (besselIRatioInv ν) r := by
  set κ := besselIRatioInv ν r
  have hκ : besselIRatio ν κ = r := besselIRatio_besselIRatioInv hν hr
  have hf : AnalyticAt ℝ (besselIRatio ν) κ := analyticAt_besselIRatio (by linarith) κ
  have hf' : deriv (besselIRatio ν) κ ≠ 0 := (deriv_besselIRatio_pos hν κ).ne'
  have hloc := hf.analyticAt_localInverse hf'
  rw [hκ] at hloc
  refine hloc.congr ?_
  have hright := hf.hasStrictDerivAt.eventually_right_inverse (f' := deriv (besselIRatio ν) κ) hf'
  rw [hκ] at hright
  filter_upwards [hright] with y hy
  exact (besselIRatioInv_besselIRatio hν _).symm.trans (congrArg (besselIRatioInv ν) hy)

/-- Real analyticity of `besselIRatioInv ν` on `(-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem analyticOnNhd_besselIRatioInv {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    AnalyticOnNhd ℝ (besselIRatioInv ν) (Ioo (-1) 1) :=
  fun _ hr ↦ analyticAt_besselIRatioInv hν hr

/-- Continuity of `besselIRatioInv ν` on `(-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem continuousOn_besselIRatioInv {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    ContinuousOn (besselIRatioInv ν) (Ioo (-1) 1) :=
  (analyticOnNhd_besselIRatioInv hν).continuousOn

/-- Derivative of `besselIRatioInv ν` at `0`: for `-1 / 2 ≤ ν`,
`HasDerivAt (besselIRatioInv ν) (2 * (ν + 1)) 0`. -/
theorem hasDerivAt_besselIRatioInv_zero {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    HasDerivAt (besselIRatioInv ν) (2 * (ν + 1)) 0 := by
  have hdiff : DifferentiableAt ℝ (besselIRatioInv ν) 0 :=
    (analyticAt_besselIRatioInv hν (by norm_num)).differentiableAt
  have hd_comp : HasDerivAt (fun r ↦ besselIRatio ν (besselIRatioInv ν r))
      ((2 * (ν + 1))⁻¹ * deriv (besselIRatioInv ν) 0) 0 := by
    have h0 : besselIRatioInv ν 0 = 0 := besselIRatioInv_zero hν
    have hf := hasDerivAt_besselIRatio_zero (by linarith : -1 < ν)
    rw [← h0] at hf
    exact hf.comp 0 hdiff.hasDerivAt
  have hev : (fun r ↦ besselIRatio ν (besselIRatioInv ν r)) =ᶠ[𝓝 (0 : ℝ)] id := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    exact besselIRatio_besselIRatioInv hν hr
  have h1 : (2 * (ν + 1))⁻¹ * deriv (besselIRatioInv ν) 0 = 1 :=
    (hd_comp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id' 0)
  have hν1 : 2 * (ν + 1) ≠ 0 := by linarith
  have hval : deriv (besselIRatioInv ν) 0 = 2 * (ν + 1) := by
    calc deriv (besselIRatioInv ν) 0
        = (2 * (ν + 1)) * ((2 * (ν + 1))⁻¹ * deriv (besselIRatioInv ν) 0) := by
          rw [← mul_assoc, mul_inv_cancel₀ hν1, one_mul]
      _ = 2 * (ν + 1) := by rw [h1, mul_one]
  simpa [hval] using hdiff.hasDerivAt

/-- Value of the derivative of `besselIRatioInv ν` at `0`:
`deriv (besselIRatioInv ν) 0 = 2 * (ν + 1)`. -/
theorem deriv_besselIRatioInv_zero {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    deriv (besselIRatioInv ν) 0 = 2 * (ν + 1) :=
  (hasDerivAt_besselIRatioInv_zero hν).deriv

/-- Left-hand blowup at `1`: for `-1 / 2 ≤ ν`, `besselIRatioInv ν r → +∞` as `r → 1⁻`. -/
theorem tendsto_besselIRatioInv_nhdsLT_one {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    Tendsto (besselIRatioInv ν) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro M
  have hlt : besselIRatio ν M < 1 := besselIRatio_lt_one hν M
  have hgt : -1 < besselIRatio ν M := (abs_lt.mp (abs_besselIRatio_lt_one hν M)).1
  have hmem : Ioo (besselIRatio ν M) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hlt
  filter_upwards [hmem] with r hr
  have hr_Ioo : r ∈ Ioo (-1) 1 := ⟨hgt.trans hr.1, hr.2⟩
  have hlt' : besselIRatio ν M < besselIRatio ν (besselIRatioInv ν r) := by
    rw [besselIRatio_besselIRatioInv hν hr_Ioo]
    exact hr.1
  exact ((strictMono_besselIRatio hν).lt_iff_lt.mp hlt').le

@[simp, grind =]
theorem besselIRatioInvDiv_zero (ν : ℝ) : besselIRatioInvDiv ν 0 = 2 * (ν + 1) := by
  simp [besselIRatioInvDiv_def]

/-- Evaluation of `besselIRatioInvDiv` away from `0`. -/
theorem besselIRatioInvDiv_of_ne_zero (ν : ℝ) {r : ℝ} (hr : r ≠ 0) :
    besselIRatioInvDiv ν r = besselIRatioInv ν r / r := by
  simp [besselIRatioInvDiv_def, hr]

/-- Multiplication identity `r * besselIRatioInvDiv ν r = besselIRatioInv ν r` for `-1 / 2 ≤ ν`. -/
theorem mul_besselIRatioInvDiv {ν : ℝ} (hν : -1 / 2 ≤ ν) (r : ℝ) :
    r * besselIRatioInvDiv ν r = besselIRatioInv ν r := by
  by_cases hr : r = 0
  · subst hr; simp [besselIRatioInv_zero hν]
  · rw [besselIRatioInvDiv_of_ne_zero ν hr, mul_div_cancel₀ _ hr]

/-- Evenness of `besselIRatioInvDiv ν` on `(-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem besselIRatioInvDiv_neg {ν r : ℝ} (hν : -1 / 2 ≤ ν) (hr : r ∈ Ioo (-1) 1) :
    besselIRatioInvDiv ν (-r) = besselIRatioInvDiv ν r := by
  by_cases hr0 : r = 0
  · subst hr0; simp
  · rw [besselIRatioInvDiv_of_ne_zero ν (neg_ne_zero.mpr hr0),
      besselIRatioInvDiv_of_ne_zero ν hr0, besselIRatioInv_neg hν hr, neg_div_neg_eq]

/-- Strict positivity of `besselIRatioInvDiv ν` on `(-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem besselIRatioInvDiv_pos {ν r : ℝ} (hν : -1 / 2 ≤ ν) (hr : r ∈ Ioo (-1) 1) :
    0 < besselIRatioInvDiv ν r := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [← besselIRatioInvDiv_neg hν hr, besselIRatioInvDiv_of_ne_zero ν (neg_pos.mpr hneg).ne']
    exact div_pos (besselIRatioInv_pos hν ⟨neg_pos.mpr hneg, by linarith [hr.1]⟩) (neg_pos.mpr hneg)
  · rw [besselIRatioInvDiv_zero]; linarith
  · rw [besselIRatioInvDiv_of_ne_zero ν hpos.ne']
    exact div_pos (besselIRatioInv_pos hν ⟨hpos, hr.2⟩) hpos

/-- Real analyticity of `besselIRatioInvDiv ν` on `(-1, 1)` for `-1 / 2 ≤ ν`. -/
theorem analyticOnNhd_besselIRatioInvDiv {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    AnalyticOnNhd ℝ (besselIRatioInvDiv ν) (Ioo (-1) 1) := by
  intro r hr
  by_cases hr0 : r = 0
  · subst hr0
    obtain ⟨p, hp⟩ := analyticAt_besselIRatioInv hν hr
    have hds : AnalyticAt ℝ (dslope (besselIRatioInv ν) 0) 0 :=
      ⟨FormalMultilinearSeries.fslope p, hp.dslope_fslope⟩
    have heq : dslope (besselIRatioInv ν) 0 = besselIRatioInvDiv ν := by
      ext x
      by_cases hx : x = 0
      · subst hx
        simp [dslope_same, deriv_besselIRatioInv_zero hν, besselIRatioInvDiv_zero]
      · simp [dslope_of_ne _ hx, slope, besselIRatioInv_zero hν,
          besselIRatioInvDiv_of_ne_zero ν hx, div_eq_inv_mul]
    rwa [heq] at hds
  · have hdiv : AnalyticAt ℝ (fun x ↦ besselIRatioInv ν x / x) r :=
      (analyticAt_besselIRatioInv hν hr).div analyticAt_id hr0
    refine hdiv.congr ?_
    filter_upwards [eventually_ne_nhds hr0] with x hx
    exact (besselIRatioInvDiv_of_ne_zero ν hx).symm

/-- Left-hand blowup at `1`: for `-1 / 2 ≤ ν`, `besselIRatioInvDiv ν r → +∞` as `r → 1⁻`. -/
theorem tendsto_besselIRatioInvDiv_nhdsLT_one {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    Tendsto (besselIRatioInvDiv ν) (𝓝[<] 1) atTop := by
  have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun r : ℝ ↦ besselIRatioInv ν r * r⁻¹) (𝓝[<] 1) atTop :=
    (tendsto_besselIRatioInv_nhdsLT_one hν).atTop_mul_pos zero_lt_one hinv
  refine hmul.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  rw [besselIRatioInvDiv_of_ne_zero ν hr.1.ne', div_eq_mul_inv]

/-! ### Concrete and sharpness witnesses -/

/-- Exact inverse witness at `ν = -1 / 2`: `besselIRatioInv (-1 / 2) r = artanh r` for
`r ∈ (-1, 1)`. -/
theorem besselIRatioInv_neg_one_half {r : ℝ} (hr : r ∈ Ioo (-1) 1) :
    besselIRatioInv (-1 / 2) r = artanh r := by
  apply (strictMono_besselIRatio (le_refl (-1 / 2 : ℝ))).injective
  rw [besselIRatio_besselIRatioInv (le_refl (-1 / 2 : ℝ)) hr, besselIRatio_neg_one_half,
    tanh_artanh hr]

/-- Concrete witness at `ν = 1 / 2`: `0 < besselIRatio (1 / 2) 1` and
`besselIRatio (1 / 2) 1 < 1`. -/
theorem besselIRatio_one_half_one_mem_Ioo :
    0 < besselIRatio (1 / 2) 1 ∧ besselIRatio (1 / 2) 1 < 1 :=
  ⟨besselIRatio_pos (by norm_num) zero_lt_one, besselIRatio_lt_one (by norm_num) 1⟩

/-- Sharpness witness for `-1 < ν`: at `ν = -3 / 2` and `κ = 1`, `besselIRatio (-3 / 2) 1 < 0`. -/
theorem besselIRatio_neg_three_halves_one_neg : besselIRatio (-3 / 2) 1 < 0 := by
  rw [besselIRatio_eq_div (-3 / 2) zero_lt_one, show (-3 / 2 : ℝ) + 1 = -1 / 2 by ring]
  exact div_neg_of_pos_of_neg (besselI_pos (by norm_num) zero_lt_one)
    besselI_neg_three_halves_one_neg

/-- Sharpness witness for `-1 < ν`: at `ν = -3 / 2` and `κ = 1`,
`besselIRatioDiv (-3 / 2) 1 < 0`. -/
theorem besselIRatioDiv_neg_three_halves_one_neg : besselIRatioDiv (-3 / 2) 1 < 0 := by
  have h := besselIRatio_neg_three_halves_one_neg
  rwa [besselIRatio_def, one_mul] at h

end Real

end
