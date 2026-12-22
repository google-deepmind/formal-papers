module

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev Weight Hilbert Transforms and Principal-Value Moments

Cauchy principal-value and moment evaluations for Chebyshev weights on `[-1, 1]` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`Complex.chebyshevWeightInv` (`tendsto_pv_inv_sqrt_one_sub_sq`),
`Complex.chebyshevSqrtWeight`, `Complex.chebyshevPolyWeight`, `Complex.chebyshevMoment`,
interval localization (`Complex.hilbertTransformPV_eq_pv_Icc`), polynomial evaluations, and
`Complex.hilbertTransformPV_cubic_chebyshev_deriv`.

## References

* Matvei Fedin, Kirill Gubarev, Andrey Morozov, *Limits of the inverse scattering problem*,
  arXiv:2608.13105 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Real Interval

namespace Complex

section InverseChebyshevWeight

/-- Inverse Chebyshev weight `(1 - ρ ^ 2) ^ (-1 / 2)` on `(-1, 1)`, extended by `0` outside. -/
noncomputable def chebyshevWeightInv (ρ : ℝ) : ℝ :=
  if |ρ| < 1 then (Real.sqrt (1 - ρ ^ 2))⁻¹ else 0

/-- Definitional formula for `Complex.chebyshevWeightInv`. -/
theorem chebyshevWeightInv_def :
    chebyshevWeightInv = fun ρ : ℝ ↦ if |ρ| < 1 then (Real.sqrt (1 - ρ ^ 2))⁻¹ else 0 := by rfl

/-- Pointwise evaluation formula for `Complex.chebyshevWeightInv`. -/
@[simp] theorem chebyshevWeightInv_apply (ρ : ℝ) :
    chebyshevWeightInv ρ = if |ρ| < 1 then (Real.sqrt (1 - ρ ^ 2))⁻¹ else 0 := by rfl

/-- On `(-1, 1)`, `Complex.chebyshevWeightInv` equals `(Real.sqrt (1 - ρ ^ 2))⁻¹`. -/
theorem chebyshevWeightInv_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) :
    chebyshevWeightInv ρ = (Real.sqrt (1 - ρ ^ 2))⁻¹ := by simp [hρ]

/-- Outside `(-1, 1)`, `Complex.chebyshevWeightInv` vanishes. -/
theorem chebyshevWeightInv_of_one_le_abs {ρ : ℝ} (hρ : 1 ≤ |ρ|) :
    chebyshevWeightInv ρ = 0 := by simp [not_lt.mpr hρ]

/-- `Complex.chebyshevWeightInv` is nonnegative everywhere. -/
theorem chebyshevWeightInv_nonneg (ρ : ℝ) : 0 ≤ chebyshevWeightInv ρ := by
  by_cases hρ : |ρ| < 1
  · rw [chebyshevWeightInv_of_abs_lt_one hρ]; positivity
  · rw [chebyshevWeightInv_of_one_le_abs (not_lt.mp hρ)]

/-- `(Real.sqrt (1 - ρ ^ 2))⁻¹` is interval integrable on `[-1, 1]`. -/
theorem intervalIntegrable_inv_sqrt_one_sub_sq :
    IntervalIntegrable (fun ρ : ℝ ↦ (Real.sqrt (1 - ρ ^ 2))⁻¹) volume (-1) 1 := by
  refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
    Real.continuous_arcsin.continuousOn (fun ρ hρ ↦ ?_) (fun ρ _ ↦ by positivity)
  have hmem : ρ ∈ Ioo (-1 : ℝ) 1 := by simpa [min_eq_left, max_eq_right] using hρ
  simpa [one_div] using Real.hasDerivAt_arcsin hmem.1.ne' hmem.2.ne

/-- `Complex.chebyshevWeightInv` is interval integrable on `[-1, 1]`. -/
theorem intervalIntegrable_chebyshevWeightInv :
    IntervalIntegrable chebyshevWeightInv volume (-1) 1 := by
  refine intervalIntegrable_inv_sqrt_one_sub_sq.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with ρ hρ
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hρ
  by_cases h1 : ρ = 1 <;> [simp [h1]; exact (chebyshevWeightInv_of_abs_lt_one
    (abs_lt.mpr ⟨hρ.1, lt_of_le_of_ne hρ.2 h1⟩)).symm]

private lemma intervalIntegrable_subIcc {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume a b :=
  hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc ha hb)

private lemma hasCompactSupport_of_Icc {f : ℝ → ℝ} (hf : ∀ ρ : ℝ, 1 < |ρ| → f ρ = 0) :
    HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) fun _ hρ ↦
    by_contra fun hm ↦ Function.mem_support.mp hρ (hf _ (not_le.mp (hm ∘ abs_le.mp)))

private noncomputable def pvIcc (f : ℝ → ℝ) (t δ : ℝ) : ℝ :=
  (∫ ρ in (-1 : ℝ)..(t - δ), f ρ) + ∫ ρ in (t + δ)..(1 : ℝ), f ρ

private lemma nhdsGT_min_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Ioo (0 : ℝ) (min (t + 1) (1 - t)) ∈ 𝓝[>] 0 :=
  Ioo_mem_nhdsGT (lt_min (by linarith [ht.1]) (by linarith [ht.2]))

private lemma pvIcc_congr_Ioo {f g : ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < min (t + 1) (1 - t)) (hfg : ∀ ρ ∈ Ioo (-1 : ℝ) 1, ρ ≠ t → f ρ = g ρ) :
    pvIcc f t δ = pvIcc g t δ := by
  have hlt1 : (-1 : ℝ) < t - δ := by linarith [hδ1.trans_le (min_le_left _ _)]
  have hlt2 : t + δ < 1 := by linarith [hδ1.trans_le (min_le_right _ _)]
  simp only [pvIcc]; congr 1 <;>
  · rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦
      hfg ρ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩ (by linarith [hρ.1, hρ.2])

private lemma pvIcc_add {f g : ℝ → ℝ} {t δ : ℝ} (hfL : IntervalIntegrable f volume (-1) (t - δ))
    (hfR : IntervalIntegrable f volume (t + δ) 1) (hgL : IntervalIntegrable g volume (-1) (t - δ))
    (hgR : IntervalIntegrable g volume (t + δ) 1) :
    pvIcc f t δ + pvIcc g t δ = pvIcc (fun ρ ↦ f ρ + g ρ) t δ := by
  simp only [pvIcc]; rw [add_add_add_comm,
    ← intervalIntegral.integral_add hfL hgL, ← intervalIntegral.integral_add hfR hgR]

private lemma pvIcc_const_mul (c : ℝ) (f : ℝ → ℝ) (t δ : ℝ) :
    c * pvIcc f t δ = pvIcc (fun ρ ↦ c * f ρ) t δ := by
  simp only [pvIcc, mul_add, intervalIntegral.integral_const_mul]

private noncomputable def invChebyshevKernel (t ρ : ℝ) : ℝ :=
  Real.log ((1 - t * ρ + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - ρ ^ 2)) / |t - ρ|) /
    Real.sqrt (1 - t ^ 2)

private lemma one_sub_mul_add_sqrt_pos {t ρ : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    0 < 1 - t * ρ + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - ρ ^ 2) := by
  have htr : |t * ρ| < 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hρ)
      (abs_nonneg t)).trans_lt ((mul_one |t|).trans_lt (abs_lt.mpr ht))
  linarith [sub_pos.mpr (abs_lt.mp htr).2,
    (by positivity : 0 ≤ Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - ρ ^ 2))]

private lemma continuous_chebNum (t : ℝ) :
    Continuous (fun ρ : ℝ ↦ 1 - t * ρ + Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - ρ ^ 2)) :=
  (continuous_const.sub (continuous_const.mul continuous_id)).add
    (continuous_const.mul (continuous_const.sub (continuous_id.pow 2)).sqrt)

private lemma hasDerivAt_invChebyshevKernel {t ρ : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (hne : ρ ≠ t) :
    HasDerivAt (invChebyshevKernel t) (((t - ρ) * Real.sqrt (1 - ρ ^ 2))⁻¹) ρ := by
  let st := Real.sqrt (1 - t ^ 2); let sρ := Real.sqrt (1 - ρ ^ 2)
  have ht2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsρ : 0 < sρ := Real.sqrt_pos.mpr hρ2
  let N : ℝ → ℝ := fun x ↦ 1 - t * x + st * Real.sqrt (1 - x ^ 2)
  have hNpos : 0 < N ρ := one_sub_mul_add_sqrt_pos ht ⟨hρ.1.le, hρ.2.le⟩
  have hsqd : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * ρ) ρ := by
    simpa using ((hasDerivAt_pow 2 ρ).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hsρd := (hsqd.sqrt hρ2.ne').congr_deriv (show (-2 * ρ) / (2 * sρ) = -ρ / sρ by field_simp)
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 - t * x) (-t) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul t).const_sub (1 : ℝ)
  have hlogabs : HasDerivAt (fun x ↦ Real.log |t - x|) (-(t - ρ)⁻¹) ρ := by
    simpa only [Real.log_abs] using ((by simpa using (hasDerivAt_id ρ).const_sub t :
      HasDerivAt (fun x ↦ t - x) (-1) ρ).log (sub_ne_zero.mpr hne.symm)).congr_deriv (by ring)
  have hev : (fun x ↦ (Real.log (N x) - Real.log |t - x|) / st) =ᶠ[𝓝 ρ]
      invChebyshevKernel t := by
    filter_upwards [(isOpen_Ioo.inter isOpen_ne).mem_nhds ⟨hρ, hne⟩] with x ⟨hx, hxne⟩
    simp only [invChebyshevKernel, N, st]
    rw [Real.log_div (one_sub_mul_add_sqrt_pos ht ⟨hx.1.le, hx.2.le⟩).ne'
      (abs_ne_zero.mpr (sub_ne_zero.mpr hxne.symm))]
  refine (((hlin.fun_add (hsρd.const_mul st)).log hNpos.ne').fun_sub hlogabs).div_const st
    |>.congr_of_eventuallyEq hev.symm |>.congr_deriv ?_
  have htr : t - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have halg : (-t + st * (-ρ / sρ)) / N ρ - -(t - ρ)⁻¹ = st / ((t - ρ) * sρ) := by
    field_simp [hNpos.ne', hsρ.ne', htr]; dsimp only [N]
    linear_combination sρ * (Real.sq_sqrt ht2.le).symm + st * Real.sq_sqrt hρ2.le
  rw [halg]; change st / ((t - ρ) * sρ) / st = ((t - ρ) * sρ)⁻¹
  rw [div_div, mul_comm ((t - ρ) * sρ) st, ← div_div,
    div_self (Real.sqrt_pos.mpr ht2).ne', one_div]

private lemma intervalIntegrable_inv_mul_sqrt (t : ℝ) {a b : ℝ}
    (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) (ht : t ∉ Icc a b) :
    IntervalIntegrable (fun ρ : ℝ ↦ ((t - ρ) * Real.sqrt (1 - ρ ^ 2))⁻¹) volume a b := by
  have hc : ContinuousOn (fun ρ : ℝ ↦ (t - ρ)⁻¹) (uIcc a b) :=
    ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun ρ hρ ↦ by
      rw [uIcc_of_le hab] at hρ; exact sub_ne_zero.mpr fun hEq ↦ ht (hEq ▸ hρ)
  exact ((intervalIntegrable_subIcc intervalIntegrable_inv_sqrt_one_sub_sq
    ha hab hb).continuousOn_mul hc).congr_ae (ae_of_all _ fun ρ ↦ by simp [mul_comm])

/-- Cauchy principal value of the inverse Chebyshev kernel vanishes on `(-1, 1)`. -/
theorem tendsto_pv_inv_sqrt_one_sub_sq {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦ (∫ ρ in (-1 : ℝ)..(t - δ), ((t - ρ) * Real.sqrt (1 - ρ ^ 2))⁻¹) +
      ∫ ρ in (t + δ)..(1 : ℝ), ((t - ρ) * Real.sqrt (1 - ρ ^ 2))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have h0 := (one_sub_mul_add_sqrt_pos ht ⟨ht.1.le, ht.2.le⟩).ne'
  have hc1 := (((continuous_chebNum t).comp (continuous_const.sub continuous_id)).continuousAt
    (x := 0)).log (by simpa using h0)
  have hc2 := (((continuous_chebNum t).comp (continuous_const.add continuous_id)).continuousAt
    (x := 0)).log (by simpa using h0)
  have hEnd : ∀ x ∈ Icc (-1 : ℝ) 1, x ≠ t → ContinuousAt (invChebyshevKernel t) x :=
    fun x hx hxt ↦ by
      have hd : |t - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hxt.symm)
      exact (((continuous_chebNum t).continuousAt.div (continuous_abs.comp
        (continuous_const.sub continuous_id)).continuousAt hd).log
          (div_ne_zero (one_sub_mul_add_sqrt_pos ht hx).ne' hd)).div_const _
  refine Tendsto.congr' ?_ (by simpa using ((hc1.sub hc2).div_const
    (Real.sqrt (1 - t ^ 2))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  filter_upwards [nhdsGT_min_mem ht] with δ hδ
  have hδ0 : 0 < δ := hδ.1
  have htdL : t - δ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hδ.2.trans_le (min_le_left _ _)], by linarith [ht.2]⟩
  have htdR : t + δ ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1], by linarith [hδ.2.trans_le (min_le_right _ _)]⟩
  have hneg1 : invChebyshevKernel t (-1) = 0 := by
    have hp : 0 < t + 1 := by linarith [ht.1]
    simp [invChebyshevKernel, abs_of_pos hp, show 1 + t = t + 1 by ring, div_self hp.ne']
  have hone1 : invChebyshevKernel t 1 = 0 := by
    have hp : 0 < 1 - t := by linarith [ht.2]
    simp only [invChebyshevKernel, mul_one, one_pow, sub_self, Real.sqrt_zero, mul_zero, add_zero]
    rw [abs_sub_comm, abs_of_pos hp, div_self hp.ne', Real.log_one, zero_div]
  have hL := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto htdL.1
    (fun ρ hρ ↦ hasDerivAt_invChebyshevKernel ht ⟨hρ.1, hρ.2.trans htdL.2⟩ (by linarith [hρ.2]))
    (intervalIntegrable_inv_mul_sqrt t le_rfl htdL.2.le htdL.1.le (fun h ↦ by linarith [h.2]))
    ((hEnd (-1) ⟨le_rfl, by norm_num⟩ (by linarith [ht.1])).tendsto.mono_left
      nhdsWithin_le_nhds |>.trans (by rw [hneg1]))
    ((hasDerivAt_invChebyshevKernel ht htdL (by linarith)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
  have hR := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto htdR.2
    (fun ρ hρ ↦ hasDerivAt_invChebyshevKernel ht ⟨htdR.1.trans hρ.1, hρ.2⟩ (by linarith [hρ.1]))
    (intervalIntegrable_inv_mul_sqrt t htdR.1.le le_rfl htdR.2.le (fun h ↦ by linarith [h.1]))
    ((hasDerivAt_invChebyshevKernel ht htdR (by linarith)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds)
    ((hEnd 1 ⟨by norm_num, le_rfl⟩ (by linarith [ht.2])).tendsto.mono_left
      nhdsWithin_le_nhds |>.trans (by rw [hone1]))
  rw [hL, hR]; simp only [invChebyshevKernel, show t - (t - δ) = δ by ring, abs_of_pos hδ0,
    show t - (t + δ) = -δ by ring, abs_neg,
    Real.log_div (one_sub_mul_add_sqrt_pos ht ⟨htdL.1.le, htdL.2.le⟩).ne' hδ0.ne',
    Real.log_div (one_sub_mul_add_sqrt_pos ht ⟨htdR.1.le, htdR.2.le⟩).ne' hδ0.ne']; ring

/-- Same principal-value vanishing limit written in terms of `Complex.chebyshevWeightInv`. -/
theorem tendsto_pv_chebyshevWeightInv {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦ (∫ ρ in (-1 : ℝ)..(t - δ), chebyshevWeightInv ρ / (t - ρ)) +
      ∫ ρ in (t + δ)..(1 : ℝ), chebyshevWeightInv ρ / (t - ρ)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_pv_inv_sqrt_one_sub_sq ht).congr' ?_
  filter_upwards [nhdsGT_min_mem ht] with δ hδ
  exact pvIcc_congr_Ioo hδ.1 hδ.2 fun ρ hρ _ ↦ by
    rw [chebyshevWeightInv_of_abs_lt_one (abs_lt.mpr hρ), div_eq_inv_mul, mul_inv, mul_comm]

end InverseChebyshevWeight

section ChebyshevMomentsAndLocalization

/-- Semicircle Chebyshev weight `√(1 - ρ ^ 2)` on `[-1, 1]`, extended by `0` outside. -/
noncomputable def chebyshevSqrtWeight (ρ : ℝ) : ℝ :=
  if |ρ| ≤ 1 then Real.sqrt (1 - ρ ^ 2) else 0

/-- Definitional formula for `Complex.chebyshevSqrtWeight`. -/
theorem chebyshevSqrtWeight_def :
    chebyshevSqrtWeight = fun ρ : ℝ ↦ if |ρ| ≤ 1 then Real.sqrt (1 - ρ ^ 2) else 0 := by rfl

/-- Pointwise evaluation formula for `Complex.chebyshevSqrtWeight`. -/
@[simp] theorem chebyshevSqrtWeight_apply (ρ : ℝ) :
    chebyshevSqrtWeight ρ = if |ρ| ≤ 1 then Real.sqrt (1 - ρ ^ 2) else 0 := by rfl

/-- Everywhere on `ℝ`, `Complex.chebyshevSqrtWeight ρ` equals `Real.sqrt (1 - ρ ^ 2)`. -/
theorem chebyshevSqrtWeight_eq_sqrt (ρ : ℝ) : chebyshevSqrtWeight ρ = Real.sqrt (1 - ρ ^ 2) := by
  by_cases hρ : |ρ| ≤ 1
  · simp [hρ]
  · have hsq : 1 < ρ ^ 2 := by rw [← sq_abs]; nlinarith [lt_of_not_ge hρ, abs_nonneg ρ]
    simp [hρ, Real.sqrt_eq_zero_of_nonpos (by linarith : 1 - ρ ^ 2 ≤ 0)]

/-- On `[-1, 1]`, `Complex.chebyshevSqrtWeight` equals `Real.sqrt (1 - ρ ^ 2)`. -/
theorem chebyshevSqrtWeight_of_abs_le {ρ : ℝ} (_ : |ρ| ≤ 1) :
    chebyshevSqrtWeight ρ = Real.sqrt (1 - ρ ^ 2) := chebyshevSqrtWeight_eq_sqrt ρ

/-- Outside `[-1, 1]`, `Complex.chebyshevSqrtWeight` vanishes. -/
theorem chebyshevSqrtWeight_of_one_lt_abs {ρ : ℝ} (hρ : 1 < |ρ|) :
    chebyshevSqrtWeight ρ = 0 := by simp [not_le.mpr hρ]

/-- `Complex.chebyshevSqrtWeight` is continuous on `ℝ`. -/
theorem continuous_chebyshevSqrtWeight : Continuous chebyshevSqrtWeight := by
  rw [show chebyshevSqrtWeight = fun ρ : ℝ ↦ Real.sqrt (1 - ρ ^ 2) from
    funext chebyshevSqrtWeight_eq_sqrt]
  exact (continuous_const.sub (continuous_id.pow 2)).sqrt

/-- `Complex.chebyshevSqrtWeight` is compactly supported in `[-1, 1]`. -/
theorem hasCompactSupport_chebyshevSqrtWeight : HasCompactSupport chebyshevSqrtWeight :=
  hasCompactSupport_of_Icc fun _ ↦ chebyshevSqrtWeight_of_one_lt_abs

/-- Polynomial-weighted semicircle function `p(ρ) √(1 - ρ ^ 2)` on `[-1, 1]`, `0` outside. -/
noncomputable def chebyshevPolyWeight (p : Polynomial ℝ) (ρ : ℝ) : ℝ :=
  if |ρ| ≤ 1 then p.eval ρ * Real.sqrt (1 - ρ ^ 2) else 0

/-- Definitional formula for `Complex.chebyshevPolyWeight`. -/
theorem chebyshevPolyWeight_def :
    chebyshevPolyWeight = fun p : Polynomial ℝ ↦ fun ρ : ℝ ↦
      if |ρ| ≤ 1 then p.eval ρ * Real.sqrt (1 - ρ ^ 2) else 0 := by rfl

/-- Pointwise evaluation formula for `Complex.chebyshevPolyWeight`. -/
@[simp] theorem chebyshevPolyWeight_apply (p : Polynomial ℝ) (ρ : ℝ) :
    chebyshevPolyWeight p ρ = if |ρ| ≤ 1 then p.eval ρ * Real.sqrt (1 - ρ ^ 2) else 0 := by rfl

/-- Everywhere on `ℝ`, `Complex.chebyshevPolyWeight p ρ` equals `p.eval ρ * √(1 - ρ ^ 2)`. -/
theorem chebyshevPolyWeight_eq_mul_sqrt (p : Polynomial ℝ) (ρ : ℝ) :
    chebyshevPolyWeight p ρ = p.eval ρ * Real.sqrt (1 - ρ ^ 2) := by
  by_cases hρ : |ρ| ≤ 1
  · simp [hρ]
  · simp [hρ, ← chebyshevSqrtWeight_eq_sqrt]

/-- For `p = 1`, `Complex.chebyshevPolyWeight 1` equals `Complex.chebyshevSqrtWeight`. -/
theorem chebyshevPolyWeight_one : chebyshevPolyWeight 1 = chebyshevSqrtWeight := by
  ext ρ; rw [chebyshevPolyWeight_eq_mul_sqrt, chebyshevSqrtWeight_eq_sqrt]; simp

/-- Outside `[-1, 1]`, `Complex.chebyshevPolyWeight` vanishes. -/
theorem chebyshevPolyWeight_of_one_lt_abs (p : Polynomial ℝ) {ρ : ℝ} (hρ : 1 < |ρ|) :
    chebyshevPolyWeight p ρ = 0 := by simp [not_le.mpr hρ]

/-- `Complex.chebyshevPolyWeight` is additive in the polynomial. -/
theorem chebyshevPolyWeight_add (p q : Polynomial ℝ) (ρ : ℝ) :
    chebyshevPolyWeight (p + q) ρ = chebyshevPolyWeight p ρ + chebyshevPolyWeight q ρ := by
  simp only [chebyshevPolyWeight_eq_mul_sqrt, Polynomial.eval_add, add_mul]

/-- `Complex.chebyshevPolyWeight` respects scalar multiplication in the polynomial. -/
theorem chebyshevPolyWeight_smul (c : ℝ) (p : Polynomial ℝ) (ρ : ℝ) :
    chebyshevPolyWeight (c • p) ρ = c * chebyshevPolyWeight p ρ := by
  simp only [chebyshevPolyWeight_eq_mul_sqrt, Polynomial.eval_smul, smul_eq_mul, mul_assoc]

/-- `Complex.chebyshevPolyWeight p` is continuous on `ℝ`. -/
theorem continuous_chebyshevPolyWeight (p : Polynomial ℝ) :
    Continuous (chebyshevPolyWeight p) := by
  rw [show chebyshevPolyWeight p = fun ρ : ℝ ↦ p.eval ρ * Real.sqrt (1 - ρ ^ 2) from
    funext (chebyshevPolyWeight_eq_mul_sqrt p)]
  exact p.continuous.mul (continuous_const.sub (continuous_id.pow 2)).sqrt

/-- `Complex.chebyshevPolyWeight p` is compactly supported in `[-1, 1]`. -/
theorem hasCompactSupport_chebyshevPolyWeight (p : Polynomial ℝ) :
    HasCompactSupport (chebyshevPolyWeight p) :=
  hasCompactSupport_of_Icc fun _ ↦ chebyshevPolyWeight_of_one_lt_abs p

/-- The `k`-th moment `M k = ∫ ρ in (-1)..1, ρ ^ k * √(1 - ρ ^ 2)`. -/
noncomputable def chebyshevMoment (k : ℕ) : ℝ :=
  ∫ ρ in (-1 : ℝ)..1, ρ ^ k * Real.sqrt (1 - ρ ^ 2)

/-- Definitional formula for `Complex.chebyshevMoment`. -/
theorem chebyshevMoment_def :
    chebyshevMoment = fun k : ℕ ↦ ∫ ρ in (-1 : ℝ)..1, ρ ^ k * Real.sqrt (1 - ρ ^ 2) := by rfl

/-- Pointwise evaluation formula for `Complex.chebyshevMoment`. -/
@[simp] theorem chebyshevMoment_apply (k : ℕ) :
    chebyshevMoment k = ∫ ρ in (-1 : ℝ)..1, ρ ^ k * Real.sqrt (1 - ρ ^ 2) := by rfl

/-- Trigonometric substitution `ρ = sin θ` for `Complex.chebyshevMoment`. -/
theorem chebyshevMoment_eq_sin_integral (k : ℕ) :
    chebyshevMoment k =
      ∫ θ in -(Real.pi / 2)..(Real.pi / 2), Real.sin θ ^ k * Real.cos θ ^ 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv (fun θ _ ↦ Real.hasDerivAt_sin θ)
    Real.continuousOn_cos (g := fun x : ℝ ↦ x ^ k * Real.sqrt (1 - x ^ 2))
    ((continuous_pow k).mul ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).sub
      (continuous_id.pow 2)).sqrt) (a := -(Real.pi / 2)) (b := Real.pi / 2)
  rw [Real.sin_neg, Real.sin_pi_div_two] at hsub
  rw [chebyshevMoment_apply, ← hsub]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
  rw [uIoc_of_le (neg_le_self (half_pos Real.pi_pos).le), mem_Ioc] at hθ
  dsimp only [Function.comp_apply]
  rw [← Real.cos_eq_sqrt_one_sub_sin_sq hθ.1.le hθ.2, pow_two, mul_assoc]

/-- Every odd Chebyshev semicircle moment vanishes. -/
theorem chebyshevMoment_odd (m : ℕ) : chebyshevMoment (2 * m + 1) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun ρ : ℝ ↦ ρ ^ (2 * m + 1) * Real.sqrt (1 - ρ ^ 2))
  norm_num at hcomp
  have hneg : chebyshevMoment (2 * m + 1) = -chebyshevMoment (2 * m + 1) := by
    rw [chebyshevMoment_apply]; conv_lhs => rw [← hcomp]
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ρ _ ↦ by rw [Odd.neg_pow ⟨m, rfl⟩]; ring
  linarith

/-- Zeroth Chebyshev semicircle moment: `M 0 = π / 2`. -/
theorem chebyshevMoment_zero : chebyshevMoment 0 = Real.pi / 2 := by
  simpa [chebyshevMoment_apply] using integral_sqrt_one_sub_sq

/-- First Chebyshev semicircle moment: `M 1 = 0`. -/
theorem chebyshevMoment_one : chebyshevMoment 1 = 0 := chebyshevMoment_odd 0

/-- Moment recurrence `M (k + 2) = ((k + 1) / (k + 4)) * M k`. -/
theorem chebyshevMoment_add_two (k : ℕ) :
    chebyshevMoment (k + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 4) * chebyshevMoment k := by
  let I : ℕ → ℝ := fun j ↦ ∫ θ in -(Real.pi / 2)..(Real.pi / 2), Real.sin θ ^ j
  have hrec : ∀ j : ℕ, I (j + 2) = ((j : ℝ) + 1) / ((j : ℝ) + 2) * I j := fun j ↦ by
    dsimp only [I]; rw [integral_sin_pow]; simp [Real.cos_neg, Real.cos_pi_div_two]
  have hM2 : ∀ j : ℕ, chebyshevMoment j = 1 / ((j : ℝ) + 2) * I j := fun j ↦ by
    have hsub : chebyshevMoment j = I j - I (j + 2) := by
      rw [chebyshevMoment_eq_sin_integral]; dsimp only [I]
      have hs : ∫ θ in -(Real.pi / 2)..(Real.pi / 2), (Real.sin ^ j - Real.sin ^ (j + 2)) θ =
          I j - I (j + 2) := intervalIntegral.integral_sub
        ((Real.continuous_sin.pow j).intervalIntegrable _ _)
        ((Real.continuous_sin.pow (j + 2)).intervalIntegrable _ _)
      rw [← hs]
      exact intervalIntegral.integral_congr fun θ _ ↦ by
        simp only [Pi.sub_apply, Pi.pow_apply, Real.cos_sq', mul_sub, mul_one, ← pow_add]
    rw [hsub, hrec j]; field_simp [show (j : ℝ) + 2 ≠ 0 by positivity]; ring
  rw [hM2 (k + 2), hrec k, hM2 k]; push_cast
  field_simp [show (k : ℝ) + 2 ≠ 0 by positivity, show (k : ℝ) + 4 ≠ 0 by positivity]; ring

/-- Second Chebyshev semicircle moment: `M 2 = π / 8`. -/
theorem chebyshevMoment_two : chebyshevMoment 2 = Real.pi / 8 := by
  rw [show (2 : ℕ) = 0 + 2 from rfl, chebyshevMoment_add_two 0, chebyshevMoment_zero]; ring

/-- Third Chebyshev semicircle moment: `M 3 = 0`. -/
theorem chebyshevMoment_three : chebyshevMoment 3 = 0 := chebyshevMoment_odd 1

/-- Fourth Chebyshev semicircle moment: `M 4 = π / 16`. -/
theorem chebyshevMoment_four : chebyshevMoment 4 = Real.pi / 16 := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, chebyshevMoment_add_two 2, chebyshevMoment_two]; ring

private lemma setIntegral_cauchy_trunc_eq_Icc {u : ℝ → ℂ}
    (hsupp : ∀ ρ : ℝ, 1 < |ρ| → u ρ = 0) (hint : IntervalIntegrable u volume (-1) 1)
    {t δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < min (t + 1) (1 - t)) :
    (∫ ρ in {ρ : ℝ | δ ≤ |t - ρ|}, u ρ / ((t - ρ : ℝ) : ℂ)) =
      (∫ ρ in (-1 : ℝ)..(t - δ), u ρ / ((t - ρ : ℝ) : ℂ)) +
        ∫ ρ in (t + δ)..(1 : ℝ), u ρ / ((t - ρ : ℝ) : ℂ) := by
  have hlt1 : (-1 : ℝ) < t - δ := by linarith [hδ1.trans_le (min_le_left _ _)]
  have hlt2 : t + δ < 1 := by linarith [hδ1.trans_le (min_le_right _ _)]
  let f : ℝ → ℂ := fun ρ ↦ u ρ / ((t - ρ : ℝ) : ℂ)
  have hint_sub : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → a ≤ b → t ∉ Icc a b →
      IntegrableOn f (Icc a b) := fun a b ha hb hab htn ↦ by
    have hcont : ContinuousOn (fun ρ : ℝ ↦ ((t - ρ : ℝ) : ℂ)⁻¹) (uIcc a b) := by
      refine ContinuousOn.inv₀ (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).continuousOn fun ρ hρ ↦ ?_
      rw [uIcc_of_le hab] at hρ
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun hEq ↦ htn (hEq ▸ hρ))
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (((hint.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Icc_subset_Icc ha hb)).continuousOn_mul hcont).congr_ae
      (Filter.Eventually.of_forall fun ρ ↦ by simp [f, div_eq_mul_inv, mul_comm]))
  have hTmeas : MeasurableSet {ρ : ℝ | δ ≤ |t - ρ|} := measurableSet_le measurable_const
    (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hsub : Icc (-1) (t - δ) ∪ Icc (t + δ) 1 ⊆ {ρ : ℝ | δ ≤ |t - ρ|} := by
    rintro ρ (⟨_, _⟩ | ⟨_, _⟩) <;> simp only [mem_ofPred_eq, le_abs] <;>
      [left; right] <;> linarith
  have hdiff : ∀ ρ ∈ {ρ : ℝ | δ ≤ |t - ρ|} \ (Icc (-1) (t - δ) ∪ Icc (t + δ) 1),
      f ρ = 0 := by
    rintro ρ ⟨hρT, hρn⟩; simp only [mem_ofPred_eq, le_abs] at hρT
    exact (by simp [f, hsupp ρ (by
      by_contra hle; rw [not_lt, abs_le] at hle; apply hρn
      rcases hρT with h | h <;> [left; right] <;> constructor <;> linarith)] : f ρ = 0)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hTmeas hsub hdiff,
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1])
      measurableSet_Icc
      (hint_sub (-1) (t - δ) le_rfl (by linarith [hlt2]) hlt1.le fun h ↦ by linarith [h.2])
      (hint_sub (t + δ) 1 (by linarith [hlt1]) le_rfl hlt2.le fun h ↦ by linarith [h.1]),
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hlt1.le, intervalIntegral.integral_of_le hlt2.le]

/-- Localization of `Complex.hilbertTransformPV` to `[-1, 1]` for functions supported in
`[-1, 1]`. -/
theorem hilbertTransformPV_eq_pv_Icc {u : ℝ → ℂ} (hsupp : ∀ ρ : ℝ, 1 < |ρ| → u ρ = 0)
    (hint : IntervalIntegrable u volume (-1) 1) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV u t =
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦
        (Real.pi : ℂ)⁻¹ *
          ((∫ ρ in (-1 : ℝ)..(t - δ), u ρ / ((t - ρ : ℝ) : ℂ)) +
            ∫ ρ in (t + δ)..(1 : ℝ), u ρ / ((t - ρ : ℝ) : ℂ)) := by
  rw [hilbertTransformPV_def]
  have hev : (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
      ∫ ρ in {ρ : ℝ | δ ≤ |t - ρ|}, u ρ / ((t - ρ : ℝ) : ℂ)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ((∫ ρ in (-1 : ℝ)..(t - δ), u ρ / ((t - ρ : ℝ) : ℂ)) +
          ∫ ρ in (t + δ)..(1 : ℝ), u ρ / ((t - ρ : ℝ) : ℂ)) := by
    filter_upwards [nhdsGT_min_mem ht] with δ hδ
    rw [setIntegral_cauchy_trunc_eq_Icc hsupp hint hδ.1 hδ.2]
  simp only [limUnder, Filter.map_congr hev]

/-- Evaluation of `Complex.hilbertTransformPV` from a `[-1, 1]` symmetric Cauchy limit. -/
theorem hilbertTransformPV_of_tendsto_pv_Icc {u : ℝ → ℝ}
    (hsupp : ∀ ρ : ℝ, 1 < |ρ| → u ρ = 0) (hint : IntervalIntegrable u volume (-1) 1)
    {t L : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1)
    (hlim : Tendsto (fun δ : ℝ ↦ Real.pi⁻¹ *
      ((∫ ρ in (-1 : ℝ)..(t - δ), u ρ / (t - ρ)) +
        ∫ ρ in (t + δ)..(1 : ℝ), u ρ / (t - ρ))) (𝓝[>] 0) (𝓝 L)) :
    hilbertTransformPV (fun ρ ↦ (u ρ : ℂ)) t = (L : ℂ) := by
  have hintC : IntervalIntegrable (fun ρ ↦ (u ρ : ℂ)) volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hint ⊢
    exact Complex.ofRealCLM.integrable_comp hint
  rw [hilbertTransformPV_eq_pv_Icc (fun ρ hρ ↦ by simp [hsupp ρ hρ]) hintC ht]
  refine (Tendsto.congr (fun δ ↦ ?_)
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim)).limUnder_eq
  simp only [Function.comp_apply, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_add,
    ← intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_sub]

end ChebyshevMomentsAndLocalization

section ChebyshevHilbertTransform

private lemma tendsto_compl_intervalIntegral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦ pvIcc f t δ) (𝓝[>] 0) (𝓝 (∫ ρ in (-1 : ℝ)..1, f ρ)) := by
  have hprim : ContinuousOn (fun u ↦ ∫ ρ in (-1 : ℝ)..u, f ρ) (Icc (-1) 1) := by
    rw [← uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp hf)
  have hct := hprim.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hid : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ (by
    simpa using (hct.tendsto.comp (by simpa [sub_zero] using hid.const_sub t)).add
      (tendsto_const_nhds.sub (hct.tendsto.comp (by simpa [add_zero] using hid.const_add t))))
  filter_upwards [nhdsGT_min_mem ht] with δ hδ
  have hlt2 : t + δ < 1 := by linarith [hδ.2.trans_le (min_le_right _ _)]
  dsimp only [pvIcc]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_subIcc hf le_rfl (by linarith [ht.1, hδ.1]) hlt2.le)
    (intervalIntegrable_subIcc hf (by linarith [ht.1, hδ.1]) hlt2.le le_rfl)]

private lemma tendsto_pv_Icc_chebyshevWeight_zero {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦ Real.pi⁻¹ * pvIcc (fun ρ ↦ Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ)
      (𝓝[>] 0) (𝓝 t) := by
  let g : ℝ → ℝ := fun ρ ↦ (t + ρ) * (Real.sqrt (1 - ρ ^ 2))⁻¹
  have hg_int : IntervalIntegrable g volume (-1) 1 :=
    intervalIntegrable_inv_sqrt_one_sub_sq.continuousOn_mul
      (continuous_const.add continuous_id : Continuous fun ρ : ℝ ↦ t + ρ).continuousOn
  have hg_val : ∫ ρ in (-1 : ℝ)..1, g ρ = Real.pi * t := by
    have hint2 : IntervalIntegrable (fun ρ : ℝ ↦ ρ * (Real.sqrt (1 - ρ ^ 2))⁻¹) volume (-1) 1 :=
      intervalIntegrable_inv_sqrt_one_sub_sq.continuousOn_mul continuous_id.continuousOn
    have hI1 : (∫ ρ in (-1 : ℝ)..1, (Real.sqrt (1 - ρ ^ 2))⁻¹) = Real.pi := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := Real.arcsin)
        (by norm_num : (-1 : ℝ) < 1)
        (fun ρ hρ ↦ by simpa [one_div] using Real.hasDerivAt_arcsin hρ.1.ne' hρ.2.ne)
        intervalIntegrable_inv_sqrt_one_sub_sq
        (Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Real.continuous_arcsin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
        Real.arcsin_neg, Real.arcsin_one]; ring
    have hcomp := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun ρ : ℝ ↦ ρ * (Real.sqrt (1 - ρ ^ 2))⁻¹)
    norm_num at hcomp
    have hsplit : (∫ ρ in (-1 : ℝ)..1, g ρ) =
        t * Real.pi + ∫ ρ in (-1 : ℝ)..1, ρ * (Real.sqrt (1 - ρ ^ 2))⁻¹ := by
      rw [← hI1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        (intervalIntegrable_inv_sqrt_one_sub_sq.const_mul t) hint2]
      exact intervalIntegral.integral_congr fun ρ _ ↦ by dsimp only [g]; ring
    rw [hsplit]; linarith [hcomp]
  have hmain : Tendsto (fun δ : ℝ ↦ Real.pi⁻¹ *
      ((1 - t ^ 2) * pvIcc (fun ρ ↦ ((t - ρ) * Real.sqrt (1 - ρ ^ 2))⁻¹) t δ + pvIcc g t δ))
      (𝓝[>] 0) (𝓝 t) := by
    have hp := (((tendsto_pv_inv_sqrt_one_sub_sq ht).const_mul (1 - t ^ 2)).add
      (by simpa [hg_val] using tendsto_compl_intervalIntegral hg_int ht)).const_mul Real.pi⁻¹
    simpa [pvIcc, mul_zero, zero_add, inv_mul_cancel_left₀ Real.pi_ne_zero] using hp
  refine hmain.congr' ?_
  filter_upwards [nhdsGT_min_mem ht] with δ hδ
  have hlt1 : (-1 : ℝ) < t - δ := by linarith [hδ.2.trans_le (min_le_left _ _)]
  have hlt2 : t + δ < 1 := by linarith [hδ.2.trans_le (min_le_right _ _)]
  rw [pvIcc_const_mul, pvIcc_add
    ((intervalIntegrable_inv_mul_sqrt t le_rfl (by linarith [ht.2, hδ.1]) hlt1.le
      fun h ↦ by linarith [h.2, hδ.1]).const_mul _)
    ((intervalIntegrable_inv_mul_sqrt t (by linarith [ht.1, hδ.1]) le_rfl hlt2.le
      fun h ↦ by linarith [h.1, hδ.1]).const_mul _)
    (intervalIntegrable_subIcc hg_int le_rfl hlt1.le (by linarith [ht.2, hδ.1]))
    (intervalIntegrable_subIcc hg_int (by linarith [ht.1, hδ.1]) hlt2.le le_rfl)]
  congr 1; exact pvIcc_congr_Ioo hδ.1 hδ.2 fun ρ hρ hne ↦ by
    have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
    dsimp only [g]; field_simp [(Real.sqrt_pos.mpr hρ2).ne', sub_ne_zero.mpr hne.symm]
    linear_combination -(Real.sq_sqrt hρ2.le)

/-- Principal-value Hilbert transform of the semicircle Chebyshev weight on `(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevWeight_zero {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevSqrtWeight ρ : ℂ)) t = (t : ℂ) :=
  hilbertTransformPV_of_tendsto_pv_Icc (fun _ hρ ↦ chebyshevSqrtWeight_of_one_lt_abs hρ)
    (continuous_chebyshevSqrtWeight.intervalIntegrable (-1) 1) ht
    ((tendsto_pv_Icc_chebyshevWeight_zero ht).congr fun _ ↦ by
      simp only [pvIcc, chebyshevSqrtWeight_eq_sqrt])

private noncomputable def chebyshevHilbertVal : ℕ → ℝ → ℝ
  | 0, t => t
  | k + 1, t => t * chebyshevHilbertVal k t - Real.pi⁻¹ * chebyshevMoment k

private lemma intervalIntegrable_poly_div (r : Polynomial ℝ) (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (htn : t ∉ Icc a b) :
    IntervalIntegrable (fun ρ : ℝ ↦ r.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) volume a b := by
  refine ((r.continuous.mul
    (continuous_const.sub (continuous_id.pow 2)).sqrt).continuousOn.div
    (continuous_const.sub continuous_id).continuousOn fun ρ hρ ↦ ?_).intervalIntegrable
  rw [uIcc_of_le hab] at hρ; change t - ρ ≠ 0; exact sub_ne_zero.mpr fun hEq ↦ htn (hEq ▸ hρ)

private lemma hilbertTransformPV_poly_eq_of_tendsto (r : Polynomial ℝ) {t L : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hlim : Tendsto
      (fun δ : ℝ ↦ Real.pi⁻¹ * pvIcc (fun ρ ↦ r.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ)
      (𝓝[>] 0) (𝓝 L)) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight r ρ : ℂ)) t = (L : ℂ) :=
  hilbertTransformPV_of_tendsto_pv_Icc (fun _ hρ ↦ chebyshevPolyWeight_of_one_lt_abs r hρ)
    ((continuous_chebyshevPolyWeight r).intervalIntegrable (-1) 1) ht
    (hlim.congr fun _ ↦ by simp only [pvIcc, chebyshevPolyWeight_eq_mul_sqrt])

private lemma tendsto_pv_Icc_X_pow (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    Tendsto
      (fun δ : ℝ ↦ Real.pi⁻¹ * pvIcc (fun ρ ↦ ρ ^ k * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ)
      (𝓝[>] 0) (𝓝 (chebyshevHilbertVal k t)) := by
  induction k with
  | zero => simpa [chebyshevHilbertVal] using tendsto_pv_Icc_chebyshevWeight_zero ht
  | succ k ih =>
    let fk : ℝ → ℝ := fun ρ ↦ ρ ^ k * Real.sqrt (1 - ρ ^ 2)
    have hfk_cont : Continuous fk :=
      (continuous_pow k).mul (continuous_const.sub (continuous_id.pow 2)).sqrt
    refine ((ih.const_mul t).sub ((tendsto_compl_intervalIntegral
      (hfk_cont.intervalIntegrable (-1) 1) ht).const_mul Real.pi⁻¹)).congr' ?_
    filter_upwards [nhdsGT_min_mem ht] with δ hδ
    have hlt1 : (-1 : ℝ) < t - δ := by linarith [hδ.2.trans_le (min_le_left _ _)]
    have hlt2 : t + δ < 1 := by linarith [hδ.2.trans_le (min_le_right _ _)]
    change t * (Real.pi⁻¹ * pvIcc (fun ρ ↦ fk ρ / (t - ρ)) t δ) - Real.pi⁻¹ * pvIcc fk t δ = _
    rw [mul_left_comm t Real.pi⁻¹, ← mul_sub, pvIcc_const_mul, pvIcc, pvIcc, pvIcc,
      add_sub_add_comm, ← intervalIntegral.integral_sub
        (((intervalIntegrable_poly_div (Polynomial.X ^ k) t hlt1.le
          (fun h ↦ by linarith [h.2, hδ.1])).congr_ae
            (ae_of_all _ fun ρ ↦ by simp [fk])).const_mul t)
        (hfk_cont.intervalIntegrable _ _),
      ← intervalIntegral.integral_sub
        (((intervalIntegrable_poly_div (Polynomial.X ^ k) t hlt2.le
          (fun h ↦ by linarith [h.1, hδ.1])).congr_ae
            (ae_of_all _ fun ρ ↦ by simp [fk])).const_mul t)
        (hfk_cont.intervalIntegrable _ _)]
    congr 1; exact pvIcc_congr_Ioo hδ.1 hδ.2 fun ρ _ hne ↦ by
      dsimp only [fk]; rw [pow_succ']; field_simp [sub_ne_zero.mpr hne.symm]; ring

private lemma hilbertTransformPV_chebyshevPolyWeight_X_pow (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (Polynomial.X ^ k) ρ : ℂ)) t =
      (chebyshevHilbertVal k t : ℂ) :=
  hilbertTransformPV_poly_eq_of_tendsto (Polynomial.X ^ k) ht
    ((tendsto_pv_Icc_X_pow k ht).congr fun _ ↦ by
      simp only [pvIcc, Polynomial.eval_pow, Polynomial.eval_X])

/-- Recurrence for the principal-value Hilbert transform of monomial Chebyshev weights on
`(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevPolyWeight_succ (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (Polynomial.X ^ (k + 1)) ρ : ℂ)) t =
      (t : ℂ) * hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (Polynomial.X ^ k) ρ : ℂ)) t -
        ((Real.pi⁻¹ * chebyshevMoment k : ℝ) : ℂ) := by
  rw [hilbertTransformPV_chebyshevPolyWeight_X_pow (k + 1) ht,
    hilbertTransformPV_chebyshevPolyWeight_X_pow k ht]
  simp only [chebyshevHilbertVal]; push_cast; ring

private lemma pv_Icc_poly_add (p q : Polynomial ℝ) {t δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < min (t + 1) (1 - t)) :
    Real.pi⁻¹ * pvIcc (fun ρ ↦ p.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ +
      Real.pi⁻¹ * pvIcc (fun ρ ↦ q.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ =
      Real.pi⁻¹ * pvIcc (fun ρ ↦ (p + q).eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ := by
  have hlt1 : (-1 : ℝ) < t - δ := by linarith [hδ1.trans_le (min_le_left _ _)]
  have hlt2 : t + δ < 1 := by linarith [hδ1.trans_le (min_le_right _ _)]
  rw [← mul_add, pvIcc_add
    (intervalIntegrable_poly_div p t hlt1.le (fun h ↦ by linarith [h.2]))
    (intervalIntegrable_poly_div p t hlt2.le (fun h ↦ by linarith [h.1]))
    (intervalIntegrable_poly_div q t hlt1.le (fun h ↦ by linarith [h.2]))
    (intervalIntegrable_poly_div q t hlt2.le (fun h ↦ by linarith [h.1]))]
  congr 1; simp only [pvIcc]
  congr 1 <;> refine intervalIntegral.integral_congr fun ρ _ ↦ by rw [Polynomial.eval_add]; ring

private lemma pv_Icc_poly_smul (c : ℝ) (p : Polynomial ℝ) (t δ : ℝ) :
    c * (Real.pi⁻¹ * pvIcc (fun ρ ↦ p.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ) =
      Real.pi⁻¹ * pvIcc (fun ρ ↦ (c • p).eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ := by
  rw [mul_left_comm c Real.pi⁻¹, pvIcc_const_mul]; congr 1; simp only [pvIcc]
  congr 1 <;> refine intervalIntegral.integral_congr fun ρ _ ↦ by
    rw [Polynomial.eval_smul, smul_eq_mul]; ring

private lemma exists_tendsto_pv_Icc_poly (p : Polynomial ℝ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ L : ℝ, Tendsto
      (fun δ : ℝ ↦ Real.pi⁻¹ * pvIcc (fun ρ ↦ p.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) t δ)
      (𝓝[>] 0) (𝓝 L) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨Lp, hLp⟩ := hp; obtain ⟨Lq, hLq⟩ := hq
    refine ⟨Lp + Lq, (hLp.add hLq).congr' ?_⟩
    filter_upwards [nhdsGT_min_mem ht] with δ hδ
    exact pv_Icc_poly_add p q hδ.1 hδ.2
  | monomial n a =>
    refine ⟨a * chebyshevHilbertVal n t,
      ((tendsto_pv_Icc_X_pow n ht).const_mul a).congr fun δ ↦ ?_⟩
    have hm : Polynomial.monomial n a = a • Polynomial.X ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [hm]; simpa using pv_Icc_poly_smul a (Polynomial.X ^ n) t δ

/-- For any real polynomial `p` and `t ∈ (-1, 1)`, the `[-1, 1]` symmetric Cauchy principal-value
integral converges as `δ → 0⁺` to `(hilbertTransformPV ... t).re`, and the imaginary part
vanishes. -/
theorem tendsto_pv_chebyshevPolyWeight (p : Polynomial ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto
      (fun δ : ℝ ↦ Real.pi⁻¹ *
        ((∫ ρ in (-1 : ℝ)..(t - δ), p.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) +
          ∫ ρ in (t + δ)..(1 : ℝ), p.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)))
      (𝓝[>] 0)
      (𝓝 (hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight p ρ : ℂ)) t).re) ∧
      (hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight p ρ : ℂ)) t).im = 0 := by
  obtain ⟨L, hL⟩ := exists_tendsto_pv_Icc_poly p ht
  rw [hilbertTransformPV_poly_eq_of_tendsto p ht hL, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨hL, rfl⟩

/-- Real part of `Complex.hilbertTransformPV` on `Complex.chebyshevPolyWeight` equals the
`[-1, 1]` symmetric principal-value limit. -/
theorem hilbertTransformPV_chebyshevPolyWeight_re_eq_pv_Icc (p : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight p ρ : ℂ)) t).re =
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ ↦ Real.pi⁻¹ *
        ((∫ ρ in (-1 : ℝ)..(t - δ), p.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) +
          ∫ ρ in (t + δ)..(1 : ℝ), p.eval ρ * Real.sqrt (1 - ρ ^ 2) / (t - ρ)) :=
  (tendsto_pv_chebyshevPolyWeight p ht).1.limUnder_eq.symm

/-- Additivity of `Complex.hilbertTransformPV` on polynomial Chebyshev weights on `(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevPolyWeight_add (p q : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (p + q) ρ : ℂ)) t =
      hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight p ρ : ℂ)) t +
        hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight q ρ : ℂ)) t := by
  have hp := tendsto_pv_chebyshevPolyWeight p ht; have hq := tendsto_pv_chebyshevPolyWeight q ht
  have hpq := hilbertTransformPV_poly_eq_of_tendsto (p + q) ht ((hp.1.add hq.1).congr' (by
    filter_upwards [nhdsGT_min_mem ht] with δ hδ; exact pv_Icc_poly_add p q hδ.1 hδ.2))
  rw [hpq]; exact Complex.ext (by rw [Complex.ofReal_re, Complex.add_re])
    (by rw [Complex.ofReal_im, Complex.add_im, hp.2, hq.2, add_zero])

/-- Scalar homogeneity of `Complex.hilbertTransformPV` on polynomial Chebyshev weights on
`(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevPolyWeight_smul (c : ℝ) (p : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (c • p) ρ : ℂ)) t =
      (c : ℂ) * hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight p ρ : ℂ)) t := by
  have hp := tendsto_pv_chebyshevPolyWeight p ht
  have hcp := hilbertTransformPV_poly_eq_of_tendsto (c • p) ht
    ((hp.1.const_mul c).congr fun δ ↦ pv_Icc_poly_smul c p t δ)
  rw [hcp]; exact Complex.ext
    (by rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring)
    (by rw [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hp.2]; ring)

/-- Negation equivariance of `Complex.hilbertTransformPV` on polynomial Chebyshev weights. -/
theorem hilbertTransformPV_chebyshevPolyWeight_neg (p : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (-p) ρ : ℂ)) t =
      -hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight p ρ : ℂ)) t := by
  have h := hilbertTransformPV_chebyshevPolyWeight_smul (-1 : ℝ) p ht
  rw [neg_one_smul] at h; simpa using h

/-- Subtraction compatibility of `Complex.hilbertTransformPV` on polynomial Chebyshev weights. -/
theorem hilbertTransformPV_chebyshevPolyWeight_sub (p q : Polynomial ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (p - q) ρ : ℂ)) t =
      hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight p ρ : ℂ)) t -
        hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight q ρ : ℂ)) t := by
  rw [sub_eq_add_neg, hilbertTransformPV_chebyshevPolyWeight_add p (-q) ht,
    hilbertTransformPV_chebyshevPolyWeight_neg q ht, sub_eq_add_neg]

/-- Principal-value Hilbert transform of `ρ √(1 - ρ ^ 2)` on `(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevPolyWeight_one {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight Polynomial.X ρ : ℂ)) t =
      ((t ^ 2 - 1 / 2 : ℝ) : ℂ) := by
  rw [← pow_one Polynomial.X, hilbertTransformPV_chebyshevPolyWeight_succ 0 ht, pow_zero,
    chebyshevPolyWeight_one, hilbertTransformPV_chebyshevWeight_zero ht, chebyshevMoment_zero]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Principal-value Hilbert transform of `ρ ^ 2 √(1 - ρ ^ 2)` on `(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevPolyWeight_two {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (Polynomial.X ^ 2) ρ : ℂ)) t =
      ((t ^ 3 - (1 / 2 : ℝ) * t : ℝ) : ℂ) := by
  rw [hilbertTransformPV_chebyshevPolyWeight_succ 1 ht, pow_one,
    hilbertTransformPV_chebyshevPolyWeight_one ht, chebyshevMoment_one]; push_cast; ring

/-- Principal-value Hilbert transform of `ρ ^ 3 √(1 - ρ ^ 2)` on `(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevPolyWeight_three {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (Polynomial.X ^ 3) ρ : ℂ)) t =
      ((t ^ 4 - (1 / 2 : ℝ) * t ^ 2 - 1 / 8 : ℝ) : ℂ) := by
  rw [hilbertTransformPV_chebyshevPolyWeight_succ 2 ht,
    hilbertTransformPV_chebyshevPolyWeight_two ht, chebyshevMoment_two]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Principal-value Hilbert transform of `ρ ^ 4 √(1 - ρ ^ 2)` on `(-1, 1)`. -/
theorem hilbertTransformPV_chebyshevPolyWeight_four {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ (chebyshevPolyWeight (Polynomial.X ^ 4) ρ : ℂ)) t =
      ((t ^ 5 - (1 / 2 : ℝ) * t ^ 3 - (1 / 8 : ℝ) * t : ℝ) : ℂ) := by
  rw [hilbertTransformPV_chebyshevPolyWeight_succ 3 ht,
    hilbertTransformPV_chebyshevPolyWeight_three ht, chebyshevMoment_three]; push_cast; ring

/-- Cubic-weighted Chebyshev potential `ρ ^ 3 (1 - ρ ^ 2) ^ (3 / 2)` on `[-1, 1]`, `0` outside. -/
noncomputable def cubicChebyshevPotential (ρ : ℝ) : ℝ :=
  if |ρ| ≤ 1 then ρ ^ 3 * (1 - ρ ^ 2) ^ (3 / 2 : ℝ) else 0

/-- Definitional formula for `Complex.cubicChebyshevPotential`. -/
theorem cubicChebyshevPotential_def :
    cubicChebyshevPotential =
      fun ρ : ℝ ↦ if |ρ| ≤ 1 then ρ ^ 3 * (1 - ρ ^ 2) ^ (3 / 2 : ℝ) else 0 := by rfl

/-- Pointwise evaluation formula for `Complex.cubicChebyshevPotential`. -/
@[simp] theorem cubicChebyshevPotential_apply (ρ : ℝ) :
    cubicChebyshevPotential ρ =
      if |ρ| ≤ 1 then ρ ^ 3 * (1 - ρ ^ 2) ^ (3 / 2 : ℝ) else 0 := by rfl

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by norm_num), zero_mul]
  · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, Real.rpow_one,
      Real.sqrt_eq_rpow]

/-- On `(-1, 1)`, `Complex.cubicChebyshevPotential` has derivative
`3 * ρ ^ 2 * (1 - 2 * ρ ^ 2) * √(1 - ρ ^ 2)`. -/
theorem hasDerivAt_cubicChebyshevPotential_of_mem_Ioo {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt cubicChebyshevPotential
      (3 * ρ ^ 2 * (1 - 2 * ρ ^ 2) * Real.sqrt (1 - ρ ^ 2)) ρ := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hsqd : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * ρ) ρ := by
    simpa using ((hasDerivAt_pow 2 ρ).const_sub (1 : ℝ)).congr_deriv (by ring)
  have hprod := (((by simpa using hasDerivAt_pow 3 ρ :
    HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * ρ ^ 2) ρ).mul hsqd).mul
    ((hsqd.sqrt hρ2.ne').congr_deriv (show (-2 * ρ) / (2 * Real.sqrt (1 - ρ ^ 2)) =
      -ρ / Real.sqrt (1 - ρ ^ 2) by field_simp)))
  have hev : cubicChebyshevPotential =ᶠ[𝓝 ρ]
      fun x : ℝ ↦ x ^ 3 * (1 - x ^ 2) * Real.sqrt (1 - x ^ 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hρ] with x hx
    rw [cubicChebyshevPotential_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (abs_lt.mpr hx).le h),
      rpow_three_halves_eq_mul_sqrt (by nlinarith [hx.1, hx.2]), mul_assoc]
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.mul_apply]; field_simp [(Real.sqrt_pos.mpr hρ2).ne']
  ring_nf; rw [Real.sq_sqrt hρ2.le]; ring

/-- Outside `[-1, 1]`, `Complex.cubicChebyshevPotential` vanishes near `ρ` with derivative `0`. -/
theorem hasDerivAt_cubicChebyshevPotential_of_one_lt_abs {ρ : ℝ} (hρ : 1 < |ρ|) :
    HasDerivAt cubicChebyshevPotential 0 ρ :=
  (hasDerivAt_const ρ (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hρ] with x hx
    simp [not_le.mpr hx]

/-- Everywhere on `ℝ`, `Complex.cubicChebyshevPotential` is differentiable with derivative
`Complex.chebyshevPolyWeight (3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4)`. -/
theorem hasDerivAt_cubicChebyshevPotential (ρ : ℝ) :
    HasDerivAt cubicChebyshevPotential
      (chebyshevPolyWeight (3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4) ρ) ρ := by
  have hpoly : ∀ x : ℝ, chebyshevPolyWeight (3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4) x =
      3 * x ^ 2 * (1 - 2 * x ^ 2) * Real.sqrt (1 - x ^ 2) := fun x ↦ by
    rw [chebyshevPolyWeight_eq_mul_sqrt]; congr 1; simp; ring
  rcases lt_trichotomy |ρ| 1 with hlt | heq | hgt
  · rw [hpoly]; exact hasDerivAt_cubicChebyshevPotential_of_mem_Ioo (abs_lt.mp hlt)
  · have hρ2 : 1 - ρ ^ 2 = 0 := by rw [← sq_abs, heq]; norm_num
    rw [hpoly, hρ2, Real.sqrt_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero,
      Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < (c / 4) ^ 2)] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hsq_lt : Real.sqrt |h| ≤ c / 4 := by
      simpa [Real.sqrt_sq (by positivity : 0 ≤ c / 4)] using
        (Real.sqrt_lt_sqrt (abs_nonneg h) hh).le
    rw [show cubicChebyshevPotential ρ = 0 by simp [heq.le, hρ2], sub_zero, smul_zero, sub_zero,
      Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hmem : |ρ + h| ≤ 1
    · have hle1 : 0 ≤ 1 - (ρ + h) ^ 2 := by have := abs_le.mp hmem; nlinarith
      have hsq : ρ ^ 2 = 1 := by rw [← sq_abs, heq]; norm_num
      have h2 : -2 * ρ * h ≤ 2 * |h| := (le_abs_self _).trans_eq
        (by rw [abs_mul, abs_mul (-2) ρ, abs_neg, abs_two, heq, mul_one])
      have hgap : 1 - (ρ + h) ^ 2 ≤ 2 * |h| := by
        have h1 : 1 - (ρ + h) ^ 2 = -2 * ρ * h - h ^ 2 := by linear_combination -hsq
        linarith [sq_nonneg h]
      have hsqrt : Real.sqrt (1 - (ρ + h) ^ 2) ≤ 2 * Real.sqrt |h| :=
        (Real.sqrt_le_sqrt (by linarith [abs_nonneg h] : 1 - (ρ + h) ^ 2 ≤ 2 ^ 2 * |h|)).trans_eq
          (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two])
      rw [cubicChebyshevPotential_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn),
        rpow_three_halves_eq_mul_sqrt hle1, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg hle1, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |ρ + h| ^ 3 * ((1 - (ρ + h) ^ 2) * Real.sqrt (1 - (ρ + h) ^ 2))
            ≤ 1 * ((2 * |h|) * (2 * Real.sqrt |h|)) := by
              gcongr; exact pow_le_one₀ (abs_nonneg _) hmem
        _ ≤ c * |h| := by nlinarith [hsq_lt, abs_nonneg h]
    · rw [cubicChebyshevPotential_apply, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hmem),
        abs_zero]; positivity
  · rw [chebyshevPolyWeight_of_one_lt_abs _ hgt]
    exact hasDerivAt_cubicChebyshevPotential_of_one_lt_abs hgt

/-- Global derivative of `Complex.cubicChebyshevPotential`. -/
theorem deriv_cubicChebyshevPotential :
    deriv cubicChebyshevPotential =
      chebyshevPolyWeight (3 * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4) := by
  ext ρ; exact (hasDerivAt_cubicChebyshevPotential ρ).deriv

/-- Principal-value Hilbert transform of `deriv Complex.cubicChebyshevPotential` on `(-1, 1)`. -/
theorem hilbertTransformPV_deriv_cubicChebyshevPotential {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV (fun ρ ↦ ((deriv cubicChebyshevPotential ρ : ℝ) : ℂ)) t =
      ((-6 * t ^ 5 + 6 * t ^ 3 - (3 / 4 : ℝ) * t : ℝ) : ℂ) := by
  rw [deriv_cubicChebyshevPotential,
    show (3 : Polynomial ℝ) * Polynomial.X ^ 2 - 6 * Polynomial.X ^ 4 =
      (3 : ℝ) • Polynomial.X ^ 2 - (6 : ℝ) • Polynomial.X ^ 4 by
        ext n; simp [Polynomial.smul_eq_C_mul],
    hilbertTransformPV_chebyshevPolyWeight_sub _ _ ht,
    hilbertTransformPV_chebyshevPolyWeight_smul 3 _ ht,
    hilbertTransformPV_chebyshevPolyWeight_smul 6 _ ht,
    hilbertTransformPV_chebyshevPolyWeight_two ht,
    hilbertTransformPV_chebyshevPolyWeight_four ht]
  push_cast; ring

/-- Principal-value Hilbert transform of the derivative of
`ρ ↦ if |ρ| ≤ 1 then ρ ^ 3 * (1 - ρ ^ 2) ^ (3 / 2 : ℝ) else 0` on `(-1, 1)`. -/
theorem hilbertTransformPV_cubic_chebyshev_deriv {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    hilbertTransformPV
      (fun ρ : ℝ ↦
        ((deriv (fun r : ℝ ↦ if |r| ≤ 1 then r ^ 3 * (1 - r ^ 2) ^ (3 / 2 : ℝ) else 0) ρ :
          ℝ) : ℂ)) t =
      ((-6 * t ^ 5 + 6 * t ^ 3 - (3 / 4 : ℝ) * t : ℝ) : ℂ) := by
  rw [← cubicChebyshevPotential_def]; exact hilbertTransformPV_deriv_cubicChebyshevPotential ht

end ChebyshevHilbertTransform

end Complex
