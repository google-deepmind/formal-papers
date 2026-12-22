module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Schläfli Integral Representation, Riccati Comparison, and Van der Corput Bounds

Positivity of `Real.besselJ` on `(0, ν]`, Riccati Lyapunov exponential decay away from the turning
point `x = ν`, first- and second-derivative van der Corput oscillatory cosine integral bounds,
and Schläfli's integral representation of `Real.besselJ` for positive real orders `ν > 0` and
arguments `x > 0`, together with its oscillatory cosine approximation error bound.

All results are proved under standard Lean axioms without auxiliary axioms.

## Main declarations

* `Real.besselJ_pos_on_Ioc`: strict positivity `0 < J_ν(x)` for `ν > 0` and `x ∈ (0, ν]`.
* `Real.besselJ_le_besselJ_self`: exponential decay bound relative to `J_ν(ν)` on `(0, ν]`.
* `Real.abs_integral_cos_le_of_deriv`: first-derivative van der Corput cosine integral bound.
* `Real.abs_integral_cos_le_of_deriv2`: second-derivative van der Corput cosine integral bound.
* `Real.schlaefliIntegral`, `Real.schlaefliIntegral_def`: Schläfli integral expression.
* `Real.besselJ_eq_schlaefli`: Schläfli's integral representation `J_ν(x) = schlaefliIntegral ν x`
  for `ν > 0` and `x > 0`.
* `Real.abs_besselJ_sub_integral_cos_le`: uniform tail estimate between `J_ν(x)` and its
  finite oscillatory integral `(1 / π) ∫_0^π cos(x sin θ - ν θ) dθ`.

## References

* Mohamed Jebalia, Abderrazek Karoui, *A Stable Jacobi polynomials based least squares
  regression estimator associated with an ANOVA decomposition model*, arXiv:2208.02891 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Real

/-! ### Positivity on `(0, ν]` -/

private lemma besselJ_pos_of_lt_first_zero {ν x : ℝ} (hν : -1 < ν) (hx0 : 0 < x)
    (hx1 : x < besselJOrderZero ν 1) : 0 < besselJ ν x := by
  have hne : ∀ y ∈ Ioc 0 x, besselJ ν y ≠ 0 := by
    intro y hy hy0
    obtain ⟨m, hm, rfl⟩ := (besselJ_eq_zero_iff_exists_besselJOrderZero hν hy.1).mp hy0
    have hle : besselJOrderZero ν 1 ≤ besselJOrderZero ν m :=
      (strictMono_besselJOrderZero hν).monotone hm
    linarith [hy.2]
  have hlim : Tendsto (fun y : ℝ ↦ y ^ (-ν) * besselJ ν y) (𝓝[>] 0)
      (𝓝 (2 ^ ν * Gamma (ν + 1))⁻¹) := PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν
  have hpos_lim : 0 < (2 ^ ν * Gamma (ν + 1))⁻¹ :=
    inv_pos.mpr (mul_pos (rpow_pos_of_pos zero_lt_two ν) (Gamma_pos_of_pos (by linarith)))
  have hev_pos : ∀ᶠ y in 𝓝[>] 0, 0 < y ^ (-ν) * besselJ ν y :=
    hlim.eventually (Ioi_mem_nhds hpos_lim)
  obtain ⟨y, hy_pos, hy_mem⟩ := (hev_pos.and (Ioo_mem_nhdsGT hx0)).exists
  have hy_Jpos : 0 < besselJ ν y :=
    pos_of_mul_pos_right hy_pos (rpow_pos_of_pos hy_mem.1 (-ν)).le
  by_contra! hle
  have hx_lt : besselJ ν x < 0 := lt_of_le_of_ne hle (hne x ⟨hx0, le_rfl⟩)
  have hcont : ContinuousOn (besselJ ν) (Icc y x) := fun z hz ↦
    (hasDerivAt_besselJ ν (hy_mem.1.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy_mem.2.le hcont ⟨hx_lt.le, hy_Jpos.le⟩
  exact hne z ⟨hy_mem.1.trans_le hz.1, hz.2⟩ hz0

/-- Strict positivity `0 < J_ν(x)` for every order `ν > 0` and every `x ∈ (0, ν]`. -/
theorem besselJ_pos_on_Ioc {ν x : ℝ} (hν : 0 < ν) (hx : x ∈ Set.Ioc 0 ν) : 0 < besselJ ν x := by
  have hlt : ν < besselJOrderZero ν 1 := by
    have hsq : ν ^ 2 < ((1 : ℕ) - 1 / 4 : ℝ) ^ 2 + ν ^ 2 := by norm_num
    have h1 : ν < √(((1 : ℕ) - 1 / 4 : ℝ) ^ 2 + ν ^ 2) := by
      nth_rw 1 [← sqrt_sq hν.le]
      exact sqrt_lt_sqrt (sq_nonneg ν) hsq
    exact h1.trans_le (sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero hν.le le_rfl)
  exact besselJ_pos_of_lt_first_zero (by linarith) hx.1 (hx.2.trans_lt hlt)

/-! ### Riccati Lyapunov monotonicity and turning-point comparison on `(0, ν]` -/

private lemma hasDerivAt_deriv_besselJ_of_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) x) x := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 x] fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2 := by
    filter_upwards [eventually_gt_nhds hx] with y hy using deriv_besselJ_eq_sub_div ν hy
  have hd : HasDerivAt (fun y ↦ (besselJ (ν - 1) y - besselJ (ν + 1) y) / 2)
      (((besselJ ((ν - 1) - 1) x - besselJ ((ν - 1) + 1) x) / 2 -
        (besselJ ((ν + 1) - 1) x - besselJ ((ν + 1) + 1) x) / 2) / 2) x :=
    ((hasDerivAt_besselJ_div (ν - 1) hx).sub (hasDerivAt_besselJ_div (ν + 1) hx)).div_const 2
  have hd' := hd.congr_of_eventuallyEq hev
  simpa only [hd'.deriv] using hd'

private def riccatiLyapunov (ν t : ℝ) : ℝ :=
  (t * deriv (besselJ ν) t) ^ 2 - (ν ^ 2 - t ^ 2) * besselJ ν t ^ 2

private lemma hasDerivAt_riccatiLyapunov (ν : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (riccatiLyapunov ν) (2 * t * besselJ ν t ^ 2) t := by
  have hJ : HasDerivAt (besselJ ν) (deriv (besselJ ν) t) t :=
    (hasDerivAt_besselJ ν ht).differentiableAt.hasDerivAt
  have hJ' : HasDerivAt (deriv (besselJ ν)) (deriv (deriv (besselJ ν)) t) t :=
    hasDerivAt_deriv_besselJ_of_pos ν ht
  have htJ' : HasDerivAt (fun y : ℝ ↦ y * deriv (besselJ ν) y)
      (1 * deriv (besselJ ν) t + t * deriv (deriv (besselJ ν)) t) t :=
    (hasDerivAt_id t).mul hJ'
  have h1 : HasDerivAt (fun y : ℝ ↦ (y * deriv (besselJ ν) y) ^ 2)
      (2 * (t * deriv (besselJ ν) t) * (1 * deriv (besselJ ν) t +
        t * deriv (deriv (besselJ ν)) t)) t :=
    (htJ'.fun_pow 2).congr_deriv (by ring)
  have hcoef : HasDerivAt (fun y : ℝ ↦ ν ^ 2 - y ^ 2) (-(2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_sub (ν ^ 2))
  have hJ2 : HasDerivAt (fun y : ℝ ↦ besselJ ν y ^ 2)
      (2 * besselJ ν t * deriv (besselJ ν) t) t := by
    simpa [mul_comm] using (hJ.fun_pow 2).congr_deriv (by ring)
  have h2 := hcoef.mul hJ2
  have hode := sq_mul_deriv_deriv_besselJ_add ν ht
  refine (h1.sub h2).congr_deriv ?_
  linear_combination 2 * deriv (besselJ ν) t * hode

private lemma tendsto_besselJ_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (besselJ ν) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have h0 := ((continuous_id.rpow_const fun _ ↦ Or.inr hν.le).continuousAt
      (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [id_eq, zero_rpow hν.ne'] using h0
  have hlim := hpow.mul (PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν)
  rw [zero_mul] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  rw [← mul_assoc, ← rpow_add ht, add_neg_cancel, rpow_zero, one_mul]

private lemma tendsto_mul_deriv_besselJ_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ ↦ t * deriv (besselJ ν) t) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h := ((tendsto_besselJ_nhdsGT_zero hν).const_mul ν).sub
    (hid.mul (tendsto_besselJ_nhdsGT_zero (by linarith : 0 < ν + 1)))
  rw [mul_zero, zero_mul, sub_zero] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  dsimp only; rw [deriv_besselJ ν ht]; field_simp [ht.ne']

private lemma tendsto_riccatiLyapunov_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (riccatiLyapunov ν) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcoef : Tendsto (fun t : ℝ ↦ ν ^ 2 - t ^ 2) (𝓝[>] 0) (𝓝 (ν ^ 2)) := by
    simpa only [zero_pow two_ne_zero, sub_zero] using
      (tendsto_const_nhds (x := ν ^ 2)).sub (hid.pow 2)
  change Tendsto (fun t : ℝ ↦ (t * deriv (besselJ ν) t) ^ 2 - (ν ^ 2 - t ^ 2) * besselJ ν t ^ 2)
      (𝓝[>] 0) (𝓝 0)
  simpa only [zero_pow two_ne_zero, mul_zero, sub_zero] using
    ((tendsto_mul_deriv_besselJ_nhdsGT_zero hν).pow 2).sub
      (hcoef.mul ((tendsto_besselJ_nhdsGT_zero hν).pow 2))

private lemma riccatiLyapunov_pos_on_Ioc {ν : ℝ} (hν : 0 < ν) :
    ∀ t ∈ Ioc 0 ν, 0 < riccatiLyapunov ν t := by
  have hstrict : StrictMonoOn (riccatiLyapunov ν) (Ioc 0 ν) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ν)
      (fun t ht ↦ (hasDerivAt_riccatiLyapunov ν ht.1).continuousAt.continuousWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_riccatiLyapunov ν ht.1).deriv]
    have hJ := besselJ_pos_on_Ioc hν ⟨ht.1, ht.2.le⟩
    exact mul_pos (mul_pos zero_lt_two ht.1) (sq_pos_of_pos hJ)
  have hnn : ∀ t ∈ Ioc 0 ν, 0 ≤ riccatiLyapunov ν t := fun t ht ↦ by
    refine le_of_tendsto (tendsto_riccatiLyapunov_nhdsGT_zero hν) ?_
    filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
    exact (hstrict ⟨hs.1, hs.2.le.trans ht.2⟩ ht hs.2).le
  intro t ht
  have ht2 : t / 2 ∈ Ioc 0 ν := ⟨half_pos ht.1, by linarith [ht.1, ht.2]⟩
  exact lt_of_le_of_lt (hnn (t / 2) ht2) (hstrict ht2 ht (half_lt_self ht.1))

private lemma deriv_besselJ_pos_on_Ioc {ν : ℝ} (hν : 0 < ν) :
    ∀ t ∈ Ioc 0 ν, 0 < deriv (besselJ ν) t := by
  have hne : ∀ t ∈ Ioc 0 ν, deriv (besselJ ν) t ≠ 0 := fun t ht h0 ↦ by
    have hpos := riccatiLyapunov_pos_on_Ioc hν t ht
    have hle : riccatiLyapunov ν t ≤ 0 := by
      dsimp [riccatiLyapunov]; rw [h0, mul_zero, zero_pow two_ne_zero, zero_sub]
      exact neg_nonpos.mpr (mul_nonneg (by nlinarith [ht.1, ht.2]) (sq_nonneg _))
    linarith
  have hlim : Tendsto (fun t : ℝ ↦
      ν * (t ^ (-ν) * besselJ ν t) - t ^ 2 * (t ^ (-(ν + 1)) * besselJ (ν + 1) t))
      (𝓝[>] 0) (𝓝 (ν * (2 ^ ν * Gamma (ν + 1))⁻¹)) := by
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h' := ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [zero_pow two_ne_zero] at h'
    simpa only [zero_mul, sub_zero] using
      ((PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν).const_mul ν).sub
        (ht2.mul (PaperLib.Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (ν + 1)))
  have hlim_pos : 0 < ν * (2 ^ ν * Gamma (ν + 1))⁻¹ :=
    mul_pos hν (inv_pos.mpr (mul_pos (rpow_pos_of_pos zero_lt_two ν)
      (Gamma_pos_of_pos (by linarith))))
  have hev := hlim.eventually (Ioi_mem_nhds hlim_pos)
  intro t ht
  obtain ⟨y, hy_pos, hy_mem⟩ := (hev.and (Ioo_mem_nhdsGT ht.1)).exists
  have hy_dpos : 0 < deriv (besselJ ν) y := by
    have hp : y ^ (-ν) * y = y ^ 2 * y ^ (-(ν + 1)) := by
      rw [show y ^ 2 = y ^ (2 : ℝ) by norm_cast, ← rpow_add hy_mem.1]
      nth_rw 2 [← rpow_one y]; rw [← rpow_add hy_mem.1]; congr 1; ring
    have hmul : y ^ (-ν) * (y * deriv (besselJ ν) y) =
        ν * (y ^ (-ν) * besselJ ν y) - y ^ 2 * (y ^ (-(ν + 1)) * besselJ (ν + 1) y) := by
      rw [deriv_besselJ ν hy_mem.1]
      calc y ^ (-ν) * (y * (ν / y * besselJ ν y - besselJ (ν + 1) y))
          = ν * (y ^ (-ν) * besselJ ν y) - (y ^ (-ν) * y) * besselJ (ν + 1) y := by
              field_simp [hy_mem.1.ne']
        _ = ν * (y ^ (-ν) * besselJ ν y) - y ^ 2 * (y ^ (-(ν + 1)) * besselJ (ν + 1) y) := by
              rw [hp]; ring
    exact pos_of_mul_pos_right (pos_of_mul_pos_right (hmul ▸ hy_pos)
      (rpow_pos_of_pos hy_mem.1 (-ν)).le) hy_mem.1.le
  by_contra! hle
  have ht_lt : deriv (besselJ ν) t < 0 := lt_of_le_of_ne hle (hne t ht)
  have hcont : ContinuousOn (deriv (besselJ ν)) (Icc y t) := fun z hz ↦
    (hasDerivAt_deriv_besselJ_of_pos ν (hy_mem.1.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy_mem.2.le hcont ⟨ht_lt.le, hy_dpos.le⟩
  exact hne z ⟨hy_mem.1.trans_le hz.1, hz.2.trans ht.2⟩ hz0

private lemma hasDerivAt_log_besselJ_add_rpow {ν t : ℝ} (hν : 0 < ν) (ht0 : 0 < t)
    (htν : t < ν) :
    HasDerivAt (fun y : ℝ ↦ log (besselJ ν y) + (2 / 3 : ℝ) * (ν - y) ^ (3 / 2 : ℝ) / √ν)
      (deriv (besselJ ν) t / besselJ ν t - √(ν - t) / √ν) t := by
  have hd1 := (hasDerivAt_besselJ ν ht0).differentiableAt.hasDerivAt.log
    (besselJ_pos_on_Ioc hν ⟨ht0, htν.le⟩).ne'
  have hsub : HasDerivAt (fun y : ℝ ↦ ν - y) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub ν
  have hd2 : HasDerivAt (fun y ↦ (2 / 3 : ℝ) * (ν - y) ^ (3 / 2 : ℝ) / √ν)
      (-√(ν - t) / √ν) t := by
    refine (((hsub.rpow_const (Or.inl (sub_pos.mpr htν).ne')).const_mul
      (2 / 3 : ℝ)).div_const √ν).congr_deriv ?_
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by ring, ← sqrt_eq_rpow]; ring
  exact (hd1.add hd2).congr_deriv (by ring)

/-- Exponential decay away from the turning point `x = ν`: for `ν ≥ 1` and `x ∈ (0, ν]`,
`J_ν(x) ≤ J_ν(ν) * exp(-2 / 3 * (ν - x)^(3 / 2) / √ν)`. -/
theorem besselJ_le_besselJ_self {ν x : ℝ} (hν : 1 ≤ ν) (hx : x ∈ Set.Ioc 0 ν) :
    besselJ ν x ≤ besselJ ν ν * exp (-(2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / √ν) := by
  have hν0 : 0 < ν := by linarith
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp [sub_self, zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  let h : ℝ → ℝ := fun t ↦ log (besselJ ν t) + (2 / 3 : ℝ) * (ν - t) ^ (3 / 2 : ℝ) / √ν
  have hcont_log : ContinuousOn (fun t ↦ log (besselJ ν t)) (Icc x ν) :=
    ContinuousOn.log (fun t ht ↦
      (hasDerivAt_besselJ ν (hx.1.trans_le ht.1)).continuousAt.continuousWithinAt)
      fun t ht ↦ (besselJ_pos_on_Ioc hν0 ⟨hx.1.trans_le ht.1, ht.2⟩).ne'
  have hcont_pow :
      ContinuousOn (fun t : ℝ ↦ (2 / 3 : ℝ) * (ν - t) ^ (3 / 2 : ℝ) / √ν) (Icc x ν) :=
    (continuousOn_const.mul ((continuous_const.sub continuous_id).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).continuousOn).div_const _
  have hmono : MonotoneOn h (Icc x ν) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x ν) (hcont_log.add hcont_pow)
      (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      exact (hasDerivAt_log_besselJ_add_rpow hν0 (hx.1.trans ht.1)
        ht.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht0 : 0 < t := hx.1.trans ht.1
      have hJ := besselJ_pos_on_Ioc hν0 ⟨ht0, ht.2.le⟩
      have hdJ := deriv_besselJ_pos_on_Ioc hν0 t ⟨ht0, ht.2.le⟩
      rw [(hasDerivAt_log_besselJ_add_rpow hν0 ht0 ht.2).deriv]
      have hE := riccatiLyapunov_pos_on_Ioc hν0 t ⟨ht0, ht.2.le⟩
      have hsq : (ν ^ 2 - t ^ 2) * besselJ ν t ^ 2 ≤ (t * deriv (besselJ ν) t) ^ 2 := by
        dsimp [riccatiLyapunov] at hE; linarith
      have h1 : t ^ 2 * (ν - t) ≤ ν * (ν ^ 2 - t ^ 2) := by
        rw [← sub_nonneg, show ν * (ν ^ 2 - t ^ 2) - t ^ 2 * (ν - t) =
          (ν - t) * (ν * (ν + t) - t ^ 2) by ring]
        exact mul_nonneg (sub_nonneg.mpr ht.2.le) (by nlinarith [ht0, ht.2])
      have hcmp : t ^ 2 * ((ν - t) * besselJ ν t ^ 2) ≤ t ^ 2 * (ν * deriv (besselJ ν) t ^ 2) :=
        calc t ^ 2 * ((ν - t) * besselJ ν t ^ 2)
            = (t ^ 2 * (ν - t)) * besselJ ν t ^ 2 := by ring
          _ ≤ (ν * (ν ^ 2 - t ^ 2)) * besselJ ν t ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ ≤ ν * (t * deriv (besselJ ν) t) ^ 2 := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hν0.le
          _ = t ^ 2 * (ν * deriv (besselJ ν) t ^ 2) := by ring
      have hsqrt_le : √(ν - t) * besselJ ν t ≤ √ν * deriv (besselJ ν) t := by
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [mul_pow, mul_pow, sq_sqrt (sub_nonneg.mpr ht.2.le), sq_sqrt hν0.le]
        exact le_of_mul_le_mul_left hcmp (sq_pos_of_pos ht0)
      have hdiv : √(ν - t) / √ν ≤ deriv (besselJ ν) t / besselJ ν t := by
        rw [div_le_div_iff₀ (sqrt_pos.mpr hν0) hJ]; linarith
      linarith
  have hx_le := hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  dsimp only [h] at hx_le
  rw [sub_self, zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, zero_div, add_zero] at hx_le
  have hexp := exp_le_exp.mpr (by
    linarith [show -(2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / √ν =
      -((2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / √ν) by ring] :
      log (besselJ ν x) ≤ log (besselJ ν ν) + (-(2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / √ν))
  rwa [exp_add, exp_log (besselJ_pos_on_Ioc hν0 hx),
    exp_log (besselJ_pos_on_Ioc hν0 ⟨hν0, le_rfl⟩)] at hexp

/-! ### Van der Corput oscillatory integral estimates -/

/-- First-derivative van der Corput bound for cosine oscillatory integrals: if `φ'` has monotone
or antitone sign on `[a, b]` via `φ''` and satisfies `c ≤ |φ' θ|` (`0 < c`) throughout `[a, b]`,
then `|∫ θ in a..b, cos (φ θ)| ≤ 4 / c`. -/
theorem abs_integral_cos_le_of_deriv {φ φ' φ'' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 < c)
    (hφ : ∀ θ ∈ Set.Icc a b, HasDerivAt φ (φ' θ) θ)
    (hφ' : ∀ θ ∈ Set.Icc a b, HasDerivAt φ' (φ'' θ) θ)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hbd : ∀ θ ∈ Set.Icc a b, c ≤ |φ' θ|)
    (hsign : (∀ θ ∈ Set.Icc a b, φ'' θ ≤ 0) ∨ (∀ θ ∈ Set.Icc a b, 0 ≤ φ'' θ)) :
    |∫ θ in a..b, cos (φ θ)| ≤ 4 / c := by
  let u : ℝ → ℝ := fun θ ↦ sin (φ θ)
  let u' : ℝ → ℝ := fun θ ↦ cos (φ θ) * φ' θ
  let v : ℝ → ℝ := fun θ ↦ (φ' θ)⁻¹
  let v' : ℝ → ℝ := fun θ ↦ -(φ'' θ) / (φ' θ) ^ 2
  have hφ_cont : ContinuousOn φ (Icc a b) := fun θ hθ ↦ (hφ θ hθ).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun θ hθ ↦
    (hφ' θ hθ).continuousAt.continuousWithinAt
  have hφ'_ne : ∀ θ ∈ Icc a b, φ' θ ≠ 0 := fun θ hθ h0 ↦ by
    have h1 := hc.trans_le (hbd θ hθ); rw [h0, abs_zero] at h1; exact lt_irrefl 0 h1
  have hu_deriv : ∀ θ ∈ uIcc a b, HasDerivAt u (u' θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le hab] at hθ; exact (hφ θ hθ).sin
  have hv_deriv : ∀ θ ∈ uIcc a b, HasDerivAt v (v' θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le hab] at hθ; exact (hφ' θ hθ).inv (hφ'_ne θ hθ)
  have hu'_int : IntervalIntegrable u' MeasureTheory.volume a b :=
    ((continuous_cos.comp_continuousOn hφ_cont).mul hφ'_cont).intervalIntegrable_of_Icc hab
  have hv'_int : IntervalIntegrable v' MeasureTheory.volume a b :=
    (hφ''_cont.neg.div (hφ'_cont.pow 2) fun θ hθ ↦
      pow_ne_zero 2 (hφ'_ne θ hθ)).intervalIntegrable_of_Icc hab
  have hcongr : ∫ θ in a..b, cos (φ θ) = ∫ θ in a..b, v θ * u' θ :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le hab] at hθ; dsimp only [v, u']; field_simp [hφ'_ne θ hθ]
  rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul hv_deriv hu_deriv hv'_int hu'_int]
  have hv_bd : ∀ θ ∈ Icc a b, |v θ| ≤ c⁻¹ := fun θ hθ ↦ by
    dsimp only [v]; rw [abs_inv]; exact inv_anti₀ hc (hbd θ hθ)
  have hbdry : |v b * u b - v a * u a| ≤ 2 / c := by
    have ha := hv_bd a (left_mem_Icc.mpr hab)
    have hb := hv_bd b (right_mem_Icc.mpr hab)
    calc |v b * u b - v a * u a| ≤ |v b| * |sin (φ b)| + |v a| * |sin (φ a)| := by
          simpa only [u, abs_mul] using abs_sub (v b * u b) (v a * u a)
      _ ≤ c⁻¹ * 1 + c⁻¹ * 1 := add_le_add
          (mul_le_mul hb (abs_sin_le_one _) (abs_nonneg _) (inv_nonneg.mpr hc.le))
          (mul_le_mul ha (abs_sin_le_one _) (abs_nonneg _) (inv_nonneg.mpr hc.le))
      _ = 2 / c := by ring
  have hint_le : |∫ θ in a..b, v' θ * u θ| ≤ ∫ θ in a..b, |v' θ| := by
    have hv'u_int : IntervalIntegrable (fun θ ↦ v' θ * u θ) MeasureTheory.volume a b :=
      hv'_int.mul_continuousOn
        (continuous_sin.comp_continuousOn (hφ_cont.mono (by rw [uIcc_of_le hab])))
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
      (intervalIntegral.integral_mono_on hab hv'u_int.abs hv'_int.abs fun θ _ ↦ ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have hint_v' : ∫ θ in a..b, |v' θ| ≤ 2 / c := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hv_deriv hv'_int
    have hdiff_bd : |v b - v a| ≤ 2 / c :=
      (abs_sub _ _).trans ((add_le_add (hv_bd b (right_mem_Icc.mpr hab))
        (hv_bd a (left_mem_Icc.mpr hab))).trans_eq (by ring))
    rcases hsign with hneg | hpos
    · have hcongr_abs : ∫ θ in a..b, |v' θ| = ∫ θ in a..b, v' θ :=
        intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le hab] at hθ
          exact abs_of_nonneg (div_nonneg (neg_nonneg.mpr (hneg θ hθ)) (sq_nonneg _))
      rw [hcongr_abs, hftc]; exact (le_abs_self _).trans hdiff_bd
    · have hcongr_abs : ∫ θ in a..b, |v' θ| = -∫ θ in a..b, v' θ := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun θ hθ ↦ by
          rw [uIcc_of_le hab] at hθ
          exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos θ hθ))
            (sq_nonneg _))
      rw [hcongr_abs, hftc, neg_sub]; rw [abs_sub_comm] at hdiff_bd
      exact (le_abs_self _).trans hdiff_bd
  calc |v b * u b - v a * u a - ∫ θ in a..b, v' θ * u θ|
      ≤ |v b * u b - v a * u a| + |∫ θ in a..b, v' θ * u θ| := abs_sub _ _
    _ ≤ 2 / c + 2 / c := add_le_add hbdry (hint_le.trans hint_v')
    _ = 4 / c := by ring

private lemma abs_integral_cos_le_of_deriv2_nonpos {φ φ' φ'' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 < c)
    (hφ : ∀ θ ∈ Icc a b, HasDerivAt φ (φ' θ) θ)
    (hφ' : ∀ θ ∈ Icc a b, HasDerivAt φ' (φ'' θ) θ)
    (hφ''_cont : ContinuousOn φ'' (Icc a b))
    (hbd : ∀ θ ∈ Icc a b, φ'' θ ≤ -c) :
    |∫ θ in a..b, cos (φ θ)| ≤ 10 / √c := by
  have hφ_cont : ContinuousOn φ (Icc a b) := fun θ hθ ↦ (hφ θ hθ).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun θ hθ ↦
    (hφ' θ hθ).continuousAt.continuousWithinAt
  have hslope : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → φ' v - φ' u ≤ -c * (v - u) := by
    intro u v hau huv hvb
    rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ' φ'' hlt
      (hφ'_cont.mono (Icc_subset_Icc hau hvb))
      fun ξ hξ ↦ hφ' ξ ⟨hau.trans hξ.1.le, hξ.2.le.trans hvb⟩
    have hle := hbd ξ ⟨hau.trans hξ.1.le, hξ.2.le.trans hvb⟩
    rwa [hξeq, div_le_iff₀ (sub_pos.mpr hlt)] at hle
  have hanti : AntitoneOn φ' (Icc a b) := fun u hu v hv huv ↦ by
    have hs := hslope hu.1 huv hv.2; linarith [mul_nonneg hc.le (sub_nonneg.mpr huv)]
  have hcos_int : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun θ ↦ cos (φ θ)) MeasureTheory.volume u v := fun hau huv hvb ↦
    (continuous_cos.comp_continuousOn (hφ_cont.mono (Icc_subset_Icc hau hvb))
      ).intervalIntegrable_of_Icc huv
  have hlen_bd : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → |∫ θ in u..v, cos (φ θ)| ≤ v - u :=
    fun hau huv hvb ↦ by
      have h1 := intervalIntegral.abs_integral_le_integral_abs
        (μ := MeasureTheory.volume) (f := fun θ ↦ cos (φ θ)) huv
      have h2 := intervalIntegral.integral_mono_on huv
        (hcos_int hau huv hvb).abs intervalIntegrable_const fun θ _ ↦ abs_cos_le_one (φ θ)
      simpa [intervalIntegral.integral_const, smul_eq_mul, huv] using h1.trans h2
  let M : ℝ := √c
  have hM : 0 < M := sqrt_pos.mpr hc
  have hM2 : M ^ 2 = c := sq_sqrt hc.le
  have hsub1 : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → (∀ θ ∈ Icc u v, M ≤ |φ' θ|) →
      |∫ θ in u..v, cos (φ θ)| ≤ 4 / M := fun hau huv hvb hbd' ↦
    abs_integral_cos_le_of_deriv huv hM
      (fun θ hθ ↦ hφ θ ⟨hau.trans hθ.1, hθ.2.trans hvb⟩)
      (fun θ hθ ↦ hφ' θ ⟨hau.trans hθ.1, hθ.2.trans hvb⟩)
      (hφ''_cont.mono (Icc_subset_Icc hau hvb)) hbd'
      (Or.inl fun θ hθ ↦ (hbd θ ⟨hau.trans hθ.1, hθ.2.trans hvb⟩).trans (by linarith))
  by_cases htop : M ≤ φ' b
  · refine (hsub1 le_rfl hab le_rfl fun θ hθ ↦ ?_).trans (by gcongr; norm_num)
    exact (htop.trans (hanti hθ (right_mem_Icc.mpr hab) hθ.2)).trans (le_abs_self _)
  push Not at htop
  by_cases hbot : φ' a ≤ -M
  · refine (hsub1 le_rfl hab le_rfl fun θ hθ ↦ ?_).trans (by gcongr; norm_num)
    exact (by linarith [(hanti (left_mem_Icc.mpr hab) hθ hθ.1).trans hbot] :
      M ≤ -φ' θ).trans (neg_le_abs _)
  push Not at hbot
  have ht1 : ∃ t₁ ∈ Icc a b,
      |∫ θ in a..t₁, cos (φ θ)| ≤ 4 / M ∧ -M < φ' t₁ ∧ φ' t₁ ≤ M := by
    by_cases haM : φ' a ≤ M
    · refine ⟨a, left_mem_Icc.mpr hab, ?_, hbot, haM⟩
      simp only [intervalIntegral.integral_same, abs_zero]; positivity
    push Not at haM
    obtain ⟨t₁, ht1_mem, ht1_eq⟩ := intermediate_value_Icc' hab hφ'_cont ⟨htop.le, haM.le⟩
    refine ⟨t₁, ht1_mem, hsub1 le_rfl ht1_mem.1 ht1_mem.2 fun θ hθ ↦
      (ht1_eq ▸ hanti ⟨hθ.1, hθ.2.trans ht1_mem.2⟩ ht1_mem hθ.2).trans (le_abs_self _),
      by linarith, ht1_eq.le⟩
  obtain ⟨t₁, ht1_mem, hI1, ht1_gt, ht1_le⟩ := ht1
  have ht2 : ∃ t₂ ∈ Icc t₁ b,
      |∫ θ in t₁..t₂, cos (φ θ)| ≤ 2 / M ∧ |∫ θ in t₂..b, cos (φ θ)| ≤ 4 / M := by
    by_cases hbM : -M ≤ φ' b
    · refine ⟨b, right_mem_Icc.mpr ht1_mem.2, ?_,
        by simp only [intervalIntegral.integral_same, abs_zero]; positivity⟩
      have hs := hslope ht1_mem.1 ht1_mem.2 le_rfl
      refine (hlen_bd ht1_mem.1 ht1_mem.2 le_rfl).trans ?_
      rw [le_div_iff₀ hM]
      exact le_of_mul_le_mul_left (by nlinarith [hM2] : M * ((b - t₁) * M) ≤ M * 2) hM
    push Not at hbM
    obtain ⟨t₂, ht2_mem, ht2_eq⟩ := intermediate_value_Icc' ht1_mem.2
      (hφ'_cont.mono (Icc_subset_Icc ht1_mem.1 le_rfl)) ⟨hbM.le, ht1_gt.le⟩
    refine ⟨t₂, ht2_mem, ?_, hsub1 (ht1_mem.1.trans ht2_mem.1) ht2_mem.2 le_rfl fun θ hθ ↦ ?_⟩
    · have hs := hslope ht1_mem.1 ht2_mem.1 ht2_mem.2
      refine (hlen_bd ht1_mem.1 ht2_mem.1 ht2_mem.2).trans ?_
      rw [le_div_iff₀ hM]
      exact le_of_mul_le_mul_left (by nlinarith [hM2] : M * ((t₂ - t₁) * M) ≤ M * 2) hM
    · have hle : φ' θ ≤ -M := ht2_eq ▸ hanti ⟨ht1_mem.1.trans ht2_mem.1, ht2_mem.2⟩
        ⟨ht1_mem.1.trans (ht2_mem.1.trans hθ.1), hθ.2⟩ hθ.1
      exact (by linarith : M ≤ -φ' θ).trans (neg_le_abs _)
  obtain ⟨t₂, ht2_mem, hI2, hI3⟩ := ht2
  have hadd1 := intervalIntegral.integral_add_adjacent_intervals
    (hcos_int le_rfl ht1_mem.1 ht1_mem.2) (hcos_int ht1_mem.1 ht1_mem.2 le_rfl)
  have hadd2 := intervalIntegral.integral_add_adjacent_intervals
    (hcos_int ht1_mem.1 ht2_mem.1 ht2_mem.2)
    (hcos_int (ht1_mem.1.trans ht2_mem.1) ht2_mem.2 le_rfl)
  calc |∫ θ in a..b, cos (φ θ)|
      = |(∫ θ in a..t₁, cos (φ θ)) +
          ((∫ θ in t₁..t₂, cos (φ θ)) + ∫ θ in t₂..b, cos (φ θ))| := by rw [hadd2, hadd1]
    _ ≤ |∫ θ in a..t₁, cos (φ θ)| +
          (|∫ θ in t₁..t₂, cos (φ θ)| + |∫ θ in t₂..b, cos (φ θ)|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ 4 / M + (2 / M + 4 / M) := add_le_add hI1 (add_le_add hI2 hI3)
    _ = 10 / √c := by ring

/-- Second-derivative van der Corput bound for cosine oscillatory integrals: if `φ''` is
continuous on `[a, b]` and `c ≤ |φ'' θ|` (`0 < c`) throughout `[a, b]`, then
`|∫ θ in a..b, cos (φ θ)| ≤ 10 / √c`. -/
theorem abs_integral_cos_le_of_deriv2 {φ φ' φ'' : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hc : 0 < c)
    (hφ : ∀ θ ∈ Set.Icc a b, HasDerivAt φ (φ' θ) θ)
    (hφ' : ∀ θ ∈ Set.Icc a b, HasDerivAt φ' (φ'' θ) θ)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc a b))
    (hbd : ∀ θ ∈ Set.Icc a b, c ≤ |φ'' θ|) :
    |∫ θ in a..b, cos (φ θ)| ≤ 10 / √c := by
  rcases le_or_gt (φ'' a) 0 with ha | ha
  · refine abs_integral_cos_le_of_deriv2_nonpos hab hc hφ hφ' hφ''_cont fun θ hθ ↦ ?_
    have hneg : φ'' θ < 0 := by
      by_contra! hnn
      obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc hθ.1
        (hφ''_cont.mono (Icc_subset_Icc le_rfl hθ.2)) ⟨ha, hnn⟩
      have hξ_mem : ξ ∈ Icc a b := ⟨hξ.1, hξ.2.trans hθ.2⟩
      have h0 := hbd ξ hξ_mem
      rw [hξ0, abs_zero] at h0
      linarith
    have hbd_θ := hbd θ hθ
    rw [abs_of_neg hneg] at hbd_θ
    linarith
  · have hpos : ∀ θ ∈ Icc a b, c ≤ φ'' θ := fun θ hθ ↦ by
      have hgt : 0 < φ'' θ := by
        by_contra! hle
        obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_Icc' hθ.1
          (hφ''_cont.mono (Icc_subset_Icc le_rfl hθ.2)) ⟨hle, ha.le⟩
        have hξ_mem : ξ ∈ Icc a b := ⟨hξ.1, hξ.2.trans hθ.2⟩
        have h0 := hbd ξ hξ_mem
        rw [hξ0, abs_zero] at h0
        linarith
      have hbd_θ := hbd θ hθ
      rwa [abs_of_pos hgt] at hbd_θ
    have hres := abs_integral_cos_le_of_deriv2_nonpos (φ := fun θ ↦ -φ θ)
      (φ' := fun θ ↦ -φ' θ) (φ'' := fun θ ↦ -φ'' θ) hab hc
      (fun θ hθ ↦ (hφ θ hθ).neg) (fun θ hθ ↦ (hφ' θ hθ).neg) hφ''_cont.neg
      fun θ hθ ↦ by linarith [hpos θ hθ]
    simpa only [cos_neg] using hres

/-! ### Schläfli integral representation -/

/-- Schläfli's integral expression for the Bessel function `J_ν(x)` for real order `ν` and
argument `x`:
`(1 / π) ∫_0^π cos(x sin θ - ν θ) dθ - (sin(ν π) / π) ∫_0^∞ exp(-x sinh t - ν t) dt`. -/
def schlaefliIntegral (ν x : ℝ) : ℝ :=
  (1 / π) * (∫ θ in (0 : ℝ)..π, cos (x * sin θ - ν * θ)) -
    (sin (ν * π) / π) * ∫ t in Set.Ioi (0 : ℝ), exp (-x * sinh t - ν * t)

/-- Unfolding formula for `Real.schlaefliIntegral`. -/
theorem schlaefliIntegral_def (ν x : ℝ) :
    schlaefliIntegral ν x =
      (1 / π) * (∫ θ in (0 : ℝ)..π, cos (x * sin θ - ν * θ)) -
        (sin (ν * π) / π) * ∫ t in Set.Ioi (0 : ℝ), exp (-x * sinh t - ν * t) := by rfl

private def schlaefliOsc (ν x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, cos (x * sin θ - ν * θ)

private def schlaefliOscDeriv (ν x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, -(sin θ * sin (x * sin θ - ν * θ))

private def schlaefliOscDeriv2 (ν x : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, -(sin θ ^ 2 * cos (x * sin θ - ν * θ))

private def schlaefliTail (ν x : ℝ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), exp (-x * sinh t - ν * t)

private def schlaefliTailDeriv (ν x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), -sinh t * exp (-x * sinh t - ν * t)

private def schlaefliTailDeriv2 (ν x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), sinh t ^ 2 * exp (-x * sinh t - ν * t)

private lemma const_of_hasDerivAt_zero {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ∀ x ∈ D, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) : f x = f y := by
  have hcont : ContinuousOn f D := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior D) := fun z hz ↦
    (hf z (interior_subset hz)).differentiableAt.differentiableWithinAt
  have h0 : ∀ z ∈ interior D, deriv f z = 0 := fun z hz ↦ (hf z (interior_subset hz)).deriv
  have hmono := monotoneOn_of_deriv_nonneg hD hcont hdiff fun z hz ↦ (h0 z hz).ge
  have hanti := antitoneOn_of_deriv_nonpos hD hcont hdiff fun z hz ↦ (h0 z hz).le
  rcases le_total x y with hle | hle
  · exact le_antisymm (hmono hx hy hle) (hanti hx hy hle)
  · exact le_antisymm (hanti hy hx hle) (hmono hy hx hle)

private lemma abs_integral_zero_pi_le_pi {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bd : ∀ θ ∈ Icc 0 π, |f θ| ≤ 1) : |∫ θ in (0 : ℝ)..π, f θ| ≤ π := by
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
    (f := f) pi_pos.le
  have h2 := intervalIntegral.integral_mono_on pi_pos.le (hf_cont.intervalIntegrable 0 π).abs
    (intervalIntegrable_const (μ := MeasureTheory.volume)) fun θ hθ ↦ hf_bd θ hθ
  simpa [intervalIntegral.integral_const, smul_eq_mul, pi_pos.le] using h1.trans h2

private lemma hasDerivAt_schlaefliOsc (ν x₀ : ℝ) :
    HasDerivAt (schlaefliOsc ν) (schlaefliOscDeriv ν x₀) x₀ := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict (Ioc 0 π))
    (F := fun x θ ↦ cos (x * sin θ - ν * θ))
    (F' := fun x θ ↦ -(sin θ * sin (x * sin θ - ν * θ))) (bound := fun _ ↦ (1 : ℝ)) univ_mem
    (Filter.Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun θ ↦ cos (x * sin θ - ν * θ)).aestronglyMeasurable)
    (by fun_prop : Continuous fun θ ↦ cos (x₀ * sin θ - ν * θ)).integrableOn_Ioc
    (by fun_prop : Continuous fun θ ↦ -(sin θ * sin (x₀ * sin θ - ν * θ))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ x _ ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)).trans (abs_sin_le_one _))
    continuous_const.integrableOn_Ioc
    (Filter.Eventually.of_forall fun θ x _ ↦
      ((by simpa using ((hasDerivAt_id x).mul_const (sin θ)).sub_const (ν * θ) :
        HasDerivAt (fun y : ℝ ↦ y * sin θ - ν * θ) (sin θ) x).cos).congr_deriv (by ring))
  refine (hd.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [schlaefliOsc, intervalIntegral.integral_of_le pi_pos.le]
  · rw [schlaefliOscDeriv, intervalIntegral.integral_of_le pi_pos.le]

private lemma hasDerivAt_schlaefliOscDeriv (ν x₀ : ℝ) :
    HasDerivAt (schlaefliOscDeriv ν) (schlaefliOscDeriv2 ν x₀) x₀ := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict (Ioc 0 π))
    (F := fun x θ ↦ -(sin θ * sin (x * sin θ - ν * θ)))
    (F' := fun x θ ↦ -(sin θ ^ 2 * cos (x * sin θ - ν * θ))) (bound := fun _ ↦ (1 : ℝ)) univ_mem
    (Filter.Eventually.of_forall fun x ↦ (by fun_prop : Continuous fun θ ↦
      -(sin θ * sin (x * sin θ - ν * θ))).aestronglyMeasurable)
    (by fun_prop : Continuous fun θ ↦ -(sin θ * sin (x₀ * sin θ - ν * θ))).integrableOn_Ioc
    (by fun_prop : Continuous fun θ ↦
      -(sin θ ^ 2 * cos (x₀ * sin θ - ν * θ))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ x _ ↦ by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_pow]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ))).trans (abs_cos_le_one _))
    continuous_const.integrableOn_Ioc
    (Filter.Eventually.of_forall fun θ x _ ↦
      (((by simpa using ((hasDerivAt_id x).mul_const (sin θ)).sub_const (ν * θ) :
        HasDerivAt (fun y : ℝ ↦ y * sin θ - ν * θ) (sin θ) x).sin.const_mul
          (sin θ)).fun_neg).congr_deriv (by ring))
  refine (hd.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [schlaefliOscDeriv, intervalIntegral.integral_of_le pi_pos.le]
  · rw [schlaefliOscDeriv2, intervalIntegral.integral_of_le pi_pos.le]

private lemma schlaefliOsc_ode (ν x : ℝ) :
    x ^ 2 * schlaefliOscDeriv2 ν x + x * schlaefliOscDeriv ν x +
      (x ^ 2 - ν ^ 2) * schlaefliOsc ν x = (x - ν) * sin (ν * π) := by
  let g' : ℝ → ℝ := fun θ ↦ (-x * sin θ) * sin (x * sin θ - ν * θ) +
    (x * cos θ + ν) * (cos (x * sin θ - ν * θ) * (x * cos θ - ν))
  have hg : ∀ θ ∈ uIcc 0 π,
      HasDerivAt (fun θ ↦ (x * cos θ + ν) * sin (x * sin θ - ν * θ)) (g' θ) θ := fun θ _ ↦
    ((((hasDerivAt_cos θ).const_mul x).add_const ν).fun_mul
      (((hasDerivAt_sin θ).const_mul x).fun_sub ((hasDerivAt_id' θ).const_mul ν)).sin).congr_deriv
      (by dsimp only [g']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
    ((by fun_prop : Continuous g').intervalIntegrable 0 π)
  have hgeval : (x * cos π + ν) * sin (x * sin π - ν * π) -
      (x * cos 0 + ν) * sin (x * sin 0 - ν * 0) = (x - ν) * sin (ν * π) := by
    simp [cos_pi, sin_pi, sin_zero, cos_zero, sin_neg]; ring
  have hi0 : IntervalIntegrable (fun θ ↦ cos (x * sin θ - ν * θ)) MeasureTheory.volume 0 π :=
    (by fun_prop : Continuous fun θ ↦ cos (x * sin θ - ν * θ)).intervalIntegrable 0 π
  have hi1 : IntervalIntegrable (fun θ ↦ -(sin θ * sin (x * sin θ - ν * θ)))
      MeasureTheory.volume 0 π :=
    (by fun_prop : Continuous fun θ ↦ -(sin θ * sin (x * sin θ - ν * θ))).intervalIntegrable 0 π
  have hi2 : IntervalIntegrable (fun θ ↦ -(sin θ ^ 2 * cos (x * sin θ - ν * θ)))
      MeasureTheory.volume 0 π :=
    (by fun_prop : Continuous fun θ ↦
      -(sin θ ^ 2 * cos (x * sin θ - ν * θ))).intervalIntegrable 0 π
  have heq : g' = fun θ ↦ x ^ 2 * -(sin θ ^ 2 * cos (x * sin θ - ν * θ)) +
      x * -(sin θ * sin (x * sin θ - ν * θ)) + (x ^ 2 - ν ^ 2) * cos (x * sin θ - ν * θ) := by
    ext θ; dsimp only [g']; linear_combination (x ^ 2 * cos (x * sin θ - ν * θ)) * (cos_sq' θ)
  rw [heq, intervalIntegral.integral_add ((hi2.const_mul _).add (hi1.const_mul _))
      (hi0.const_mul _),
    intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  dsimp only [schlaefliOsc, schlaefliOscDeriv, schlaefliOscDeriv2]; exact hftc.trans hgeval

private lemma self_le_sinh_of_nonneg {t : ℝ} (ht : 0 ≤ t) : t ≤ sinh t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp
  · exact (not_le.mp fun h ↦ ht0.not_ge (sinh_le_self_iff.mp h)).le

private lemma sinh_pow_mul_exp_neg_le {k : ℕ} (hk : k ≤ 2) {a x ν t : ℝ} (ha : 0 < a)
    (hax : a ≤ x) (hν : 0 ≤ ν) (ht : 0 ≤ t) :
    sinh t ^ k * exp (-x * sinh t - ν * t) ≤ (16 / a ^ k) * exp (-(a / 2) * t) := by
  have hs : 0 ≤ sinh t := sinh_nonneg_iff.mpr ht
  have hexp1 : exp (-x * sinh t - ν * t) ≤ exp (-a * sinh t) := exp_le_exp.mpr (by nlinarith)
  have hexp2 : exp (-(a / 2) * sinh t) ≤ exp (-(a / 2) * t) :=
    exp_le_exp.mpr (by nlinarith [self_le_sinh_of_nonneg ht])
  let u : ℝ := a / 4 * sinh t
  have hu : 0 ≤ u := by positivity
  have hu_le : u ^ k ≤ exp (a / 2 * sinh t) := by
    have he1 : u ≤ exp u := by linarith [add_one_le_exp u]
    have he2 : exp (a / 2 * sinh t) = exp u ^ 2 := by rw [sq, ← exp_add]; congr 1; dsimp [u]; ring
    rw [he2]
    interval_cases k
    · simpa using one_le_pow₀ (n := 2) (one_le_exp hu)
    · simpa using he1.trans (le_self_pow₀ (one_le_exp hu) two_ne_zero)
    · exact pow_le_pow_left₀ hu he1 2
  have h4 : (4 / a) ^ k ≤ 16 / a ^ k := by
    rw [div_pow]; refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha.le k)
    interval_cases k <;> norm_num
  have hle : (a / 4) ^ k * (sinh t ^ k * exp (-a * sinh t)) ≤ exp (-(a / 2) * sinh t) :=
    calc (a / 4) ^ k * (sinh t ^ k * exp (-a * sinh t))
        = u ^ k * exp (-a * sinh t) := by dsimp only [u]; rw [mul_pow]; ring
      _ ≤ exp (a / 2 * sinh t) * exp (-a * sinh t) :=
          mul_le_mul_of_nonneg_right hu_le (exp_pos _).le
      _ = exp (-(a / 2) * sinh t) := by rw [← exp_add]; congr 1; ring
  have hk_le : sinh t ^ k * exp (-a * sinh t) ≤ (16 / a ^ k) * exp (-(a / 2) * sinh t) :=
    calc sinh t ^ k * exp (-a * sinh t)
        = (4 / a) ^ k * ((a / 4) ^ k * (sinh t ^ k * exp (-a * sinh t))) := by
            rw [← mul_assoc, ← mul_pow, show (4 / a) * (a / 4) = 1 by field_simp [ha.ne'],
              one_pow, one_mul]
      _ ≤ (4 / a) ^ k * exp (-(a / 2) * sinh t) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (16 / a ^ k) * exp (-(a / 2) * sinh t) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hexp1 (pow_nonneg hs k)).trans
    (hk_le.trans (mul_le_mul_of_nonneg_left hexp2 (by positivity)))

private lemma integrableOn_schlaefliTailPow {k : ℕ} (hk : k ≤ 2) {ν x : ℝ} (hν : 0 ≤ ν)
    (hx : 0 < x) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ sinh t ^ k * exp (-x * sinh t - ν * t)) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (by linarith : -(x / 2) < 0) 0).const_mul (16 / x ^ k)).mono'
    (by fun_prop : Continuous fun t : ℝ ↦
      sinh t ^ k * exp (-x * sinh t - ν * t)).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (sinh_nonneg_iff.mpr ht.le) k)
    (exp_pos _).le)]
  exact sinh_pow_mul_exp_neg_le hk hx le_rfl hν ht.le

private lemma exp_mul_exp_neg_sinh_le {x : ℝ} (hx : 0 < x) {t : ℝ} (ht : 0 ≤ t) :
    exp t * exp (-x * sinh t) ≤ exp (x / 2) * (4 / x) * exp (-(x / 4) * t) := by
  have hsinh_lb : (exp t - 1) / 2 ≤ sinh t := by
    rw [sinh_eq]; linarith [exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  have hexp_ub : exp (-x * sinh t) ≤ exp (x / 2) * exp (-(x / 2) * exp t) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by nlinarith)
  have h1 : x / 4 * exp t ≤ exp (x / 4 * exp t) := by linarith [add_one_le_exp (x / 4 * exp t)]
  have h2 : x / 4 * (exp t * exp (-(x / 4) * exp t)) ≤ 1 := by
    have heq : exp (x / 4 * exp t) * exp (-(x / 4) * exp t) = 1 := by
      rw [← exp_add, show x / 4 * exp t + -(x / 4) * exp t = 0 by ring, exp_zero]
    nlinarith [exp_pos (-(x / 4) * exp t)]
  have h3 : exp t * exp (-(x / 4) * exp t) ≤ 4 / x :=
    calc exp t * exp (-(x / 4) * exp t)
        = (4 / x) * (x / 4 * (exp t * exp (-(x / 4) * exp t))) := by field_simp [hx.ne']
      _ ≤ (4 / x) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 4 / x := mul_one _
  have h4 : exp (-(x / 4) * exp t) ≤ exp (-(x / 4) * t) :=
    exp_le_exp.mpr (by nlinarith [add_one_le_exp t, hx, ht])
  have hsplit : exp (-(x / 2) * exp t) = exp (-(x / 4) * exp t) * exp (-(x / 4) * exp t) := by
    rw [← exp_add]; congr 1; ring
  calc exp t * exp (-x * sinh t)
      ≤ exp t * (exp (x / 2) * exp (-(x / 2) * exp t)) :=
        mul_le_mul_of_nonneg_left hexp_ub (exp_pos _).le
    _ = exp (x / 2) * ((exp t * exp (-(x / 4) * exp t)) * exp (-(x / 4) * exp t)) := by
        rw [hsplit]; ring
    _ ≤ exp (x / 2) * ((4 / x) * exp (-(x / 4) * t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h3 h4 (exp_pos _).le (by positivity)) (exp_pos _).le
    _ = exp (x / 2) * (4 / x) * exp (-(x / 4) * t) := by ring

private lemma hasDerivAt_schlaefliTail {ν x₀ : ℝ} (hν : 0 < ν) (hx₀ : 0 < x₀) :
    HasDerivAt (schlaefliTail ν) (schlaefliTailDeriv ν x₀) x₀ := by
  let a : ℝ := x₀ / 2
  have ha : 0 < a := half_pos hx₀
  have hi0 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ exp (-x₀ * sinh t - ν * t)) (Ioi 0) :=
    (integrableOn_schlaefliTailPow (k := 0) (by omega) hν.le hx₀).congr_fun
      (fun t _ ↦ by simp) measurableSet_Ioi
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi a)
    (μ := MeasureTheory.volume.restrict (Ioi 0))
    (F := fun x t ↦ exp (-x * sinh t - ν * t))
    (F' := fun x t ↦ -sinh t * exp (-x * sinh t - ν * t))
    (bound := fun t ↦ (16 / a ^ 1) * exp (-(a / 2) * t)) (Ioi_mem_nhds (half_lt_self hx₀))
    (Filter.Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun t ↦ exp (-x * sinh t - ν * t)).aestronglyMeasurable)
    hi0
    (by fun_prop : Continuous fun t ↦ -sinh t * exp (-x₀ * sinh t - ν * t)).aestronglyMeasurable
    (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        x (hx : a < x)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sinh_nonneg_iff.mpr ht.le),
        abs_of_pos (exp_pos _)]
      simpa using sinh_pow_mul_exp_neg_le (k := 1) (by omega) ha hx.le hν.le ht.le)
    ((integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul (16 / a ^ 1))
    (Filter.Eventually.of_forall fun t x _ ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ -y * sinh t - ν * t) (-sinh t) x := by
        simpa using (((hasDerivAt_id x).neg).mul_const (sinh t)).sub_const (ν * t)
      exact hl.exp.congr_deriv (by ring))).2

private lemma hasDerivAt_schlaefliTailDeriv {ν x₀ : ℝ} (hν : 0 < ν) (hx₀ : 0 < x₀) :
    HasDerivAt (schlaefliTailDeriv ν) (schlaefliTailDeriv2 ν x₀) x₀ := by
  let a : ℝ := x₀ / 2
  have ha : 0 < a := half_pos hx₀
  have hi1 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ -sinh t * exp (-x₀ * sinh t - ν * t)) (Ioi 0) :=
    ((integrableOn_schlaefliTailPow (k := 1) (by omega) hν.le hx₀).neg).congr_fun
      (fun t _ ↦ by simp only [Pi.neg_apply, pow_one]; ring) measurableSet_Ioi
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioi a)
    (μ := MeasureTheory.volume.restrict (Ioi 0))
    (F := fun x t ↦ -sinh t * exp (-x * sinh t - ν * t))
    (F' := fun x t ↦ sinh t ^ 2 * exp (-x * sinh t - ν * t))
    (bound := fun t ↦ (16 / a ^ 2) * exp (-(a / 2) * t)) (Ioi_mem_nhds (half_lt_self hx₀))
    (Filter.Eventually.of_forall fun x ↦
      (by fun_prop : Continuous fun t ↦ -sinh t * exp (-x * sinh t - ν * t)).aestronglyMeasurable)
    hi1 (by fun_prop : Continuous fun t ↦ sinh t ^ 2 * exp (-x₀ * sinh t - ν * t)
      ).aestronglyMeasurable
    (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
        x (hx : a < x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (exp_pos _)]
      exact sinh_pow_mul_exp_neg_le (k := 2) (by omega) ha hx.le hν.le ht.le)
    ((integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul (16 / a ^ 2))
    (Filter.Eventually.of_forall fun t x _ ↦ by
      have hl : HasDerivAt (fun y : ℝ ↦ -y * sinh t - ν * t) (-sinh t) x := by
        simpa using (((hasDerivAt_id x).neg).mul_const (sinh t)).sub_const (ν * t)
      exact (hl.exp.const_mul (-sinh t)).congr_deriv (by ring))).2

private lemma schlaefliTail_ode {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    x ^ 2 * schlaefliTailDeriv2 ν x + x * schlaefliTailDeriv ν x +
      (x ^ 2 - ν ^ 2) * schlaefliTail ν x = x - ν := by
  let h : ℝ → ℝ := fun t ↦ -(x * cosh t - ν) * exp (-x * sinh t - ν * t)
  let f2 : ℝ → ℝ := fun t ↦ sinh t ^ 2 * exp (-x * sinh t - ν * t)
  let f1 : ℝ → ℝ := fun t ↦ -sinh t * exp (-x * sinh t - ν * t)
  let f0 : ℝ → ℝ := fun t ↦ exp (-x * sinh t - ν * t)
  let h' : ℝ → ℝ := fun t ↦ x ^ 2 * f2 t + x * f1 t + (x ^ 2 - ν ^ 2) * f0 t
  have hh : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h (h' t) t := fun t _ ↦ by
    have h1 := (((hasDerivAt_cosh t).const_mul x).sub_const ν).fun_neg
    have hl := ((hasDerivAt_sinh t).const_mul (-x)).fun_sub ((hasDerivAt_id' t).const_mul ν)
    refine (h1.fun_mul hl.exp).congr_deriv ?_
    dsimp only [h', f2, f1, f0]
    linear_combination (x ^ 2 * exp (-x * sinh t - ν * t)) * (cosh_sq t)
  have hi0 : MeasureTheory.IntegrableOn f0 (Ioi 0) :=
    (integrableOn_schlaefliTailPow (k := 0) (by omega) hν.le hx).congr_fun
      (fun t _ ↦ by simp [f0]) measurableSet_Ioi
  have hi1 : MeasureTheory.IntegrableOn f1 (Ioi 0) :=
    ((integrableOn_schlaefliTailPow (k := 1) (by omega) hν.le hx).neg).congr_fun
      (fun t _ ↦ by simp [f1]) measurableSet_Ioi
  have hi2 := integrableOn_schlaefliTailPow (k := 2) (by omega) hν.le hx
  have hh'_int : MeasureTheory.IntegrableOn h' (Ioi 0) :=
    ((hi2.const_mul _).fun_add (hi1.const_mul _)).fun_add (hi0.const_mul _)
  have hlim : Tendsto h atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ (x + ν) * (exp (x / 2) * (4 / x) * exp (-(x / 4) * t)))
        atTop (𝓝 0) := by
      have h0 := tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(x / 4) < 0))
      simpa using (h0.const_mul (exp (x / 2) * (4 / x))).const_mul (x + ν)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_lim)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t (ht : 0 ≤ t)
    dsimp only [h]; rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (exp_pos _)]
    have hcosh : cosh t ≤ exp t := by
      rw [cosh_eq]; linarith [exp_le_exp.mpr (by linarith : -t ≤ t)]
    have hcoeff : |x * cosh t - ν| ≤ (x + ν) * exp t := by
      rw [abs_le]; constructor <;> nlinarith [hcosh, one_le_exp ht, cosh_pos t, hx, hν]
    calc |x * cosh t - ν| * exp (-x * sinh t - ν * t)
        ≤ (x + ν) * exp t * exp (-x * sinh t) := mul_le_mul hcoeff
          (exp_le_exp.mpr (by nlinarith [hν, ht])) (exp_pos _).le (by positivity)
      _ ≤ (x + ν) * (exp (x / 2) * (4 / x) * exp (-(x / 4) * t)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (exp_mul_exp_neg_sinh_le hx ht)
            (by positivity)
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hh hh'_int hlim
  have hh0 : h 0 = -(x - ν) := by simp [h, cosh_zero, sinh_zero]
  have hint_comb : ∫ t in Ioi (0 : ℝ), h' t = x ^ 2 * schlaefliTailDeriv2 ν x +
      x * schlaefliTailDeriv ν x + (x ^ 2 - ν ^ 2) * schlaefliTail ν x := by
    rw [MeasureTheory.integral_add ((hi2.const_mul _).fun_add (hi1.const_mul _))
        (hi0.const_mul _),
      MeasureTheory.integral_add (hi2.const_mul _) (hi1.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul]; rfl
  linarith [hftc, hh0, hint_comb]

private lemma hasDerivAt_schlaefliIntegral {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    HasDerivAt (schlaefliIntegral ν)
      ((1 / π) * schlaefliOscDeriv ν x - (sin (ν * π) / π) * schlaefliTailDeriv ν x) x :=
  ((hasDerivAt_schlaefliOsc ν x).const_mul (1 / π)).fun_sub
    ((hasDerivAt_schlaefliTail hν hx).const_mul (sin (ν * π) / π))

private lemma hasDerivAt_deriv_schlaefliIntegral {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    HasDerivAt (deriv (schlaefliIntegral ν))
      ((1 / π) * schlaefliOscDeriv2 ν x - (sin (ν * π) / π) * schlaefliTailDeriv2 ν x) x :=
  (((hasDerivAt_schlaefliOscDeriv ν x).const_mul (1 / π)).fun_sub
    ((hasDerivAt_schlaefliTailDeriv hν hx).const_mul (sin (ν * π) / π))).congr_of_eventuallyEq
    (by filter_upwards [eventually_gt_nhds hx] with y hy
        exact (hasDerivAt_schlaefliIntegral hν hy).deriv)

private lemma schlaefliIntegral_ode {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    x ^ 2 * deriv (deriv (schlaefliIntegral ν)) x +
      x * deriv (schlaefliIntegral ν) x + (x ^ 2 - ν ^ 2) * schlaefliIntegral ν x = 0 := by
  rw [(hasDerivAt_schlaefliIntegral hν hx).deriv,
    (hasDerivAt_deriv_schlaefliIntegral hν hx).deriv, schlaefliIntegral_def]
  have h1 := schlaefliOsc_ode ν x; have h2 := schlaefliTail_ode hν hx
  change x ^ 2 * ((1 / π) * schlaefliOscDeriv2 ν x -
      (sin (ν * π) / π) * schlaefliTailDeriv2 ν x) +
    x * ((1 / π) * schlaefliOscDeriv ν x - (sin (ν * π) / π) * schlaefliTailDeriv ν x) +
    (x ^ 2 - ν ^ 2) * ((1 / π) * schlaefliOsc ν x -
      (sin (ν * π) / π) * schlaefliTail ν x) = 0
  linear_combination (1 / π) * h1 - (sin (ν * π) / π) * h2

private lemma abs_schlaefliTail_le {ν x : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    |schlaefliTail ν x| ≤ 1 / (x + ν) := by
  dsimp only [schlaefliTail]
  have hpos : 0 < x + ν := by linarith
  rw [abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (exp_pos _).le)]
  have hdom := integrableOn_exp_mul_Ioi (by linarith : -(x + ν) < 0) 0
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ ↦ exp (-x * sinh t - ν * t)) (Ioi 0) := by
    refine hdom.mono' (by fun_prop : Continuous fun t : ℝ ↦
      exp (-x * sinh t - ν * t)).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp]
    nlinarith [self_le_sinh_of_nonneg ht.le, hx]
  have hmono : ∫ t in Ioi (0 : ℝ), exp (-x * sinh t - ν * t) ≤
      ∫ t in Ioi (0 : ℝ), exp (-(x + ν) * t) :=
    MeasureTheory.setIntegral_mono_on hint hdom measurableSet_Ioi fun t (ht : 0 < t) ↦
      exp_le_exp.mpr (by nlinarith [self_le_sinh_of_nonneg ht.le, hx])
  have hval : ∫ t in Ioi (0 : ℝ), exp (-(x + ν) * t) = 1 / (x + ν) := by
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s ↦ -exp (-(x + ν) * s) / (x + ν)) (exp (-(x + ν) * t)) t :=
      fun t _ ↦ ((by simpa using (hasDerivAt_id t).const_mul (-(x + ν)) :
        HasDerivAt (fun s ↦ -(x + ν) * s) (-(x + ν)) t).exp.neg.div_const
          (x + ν)).congr_deriv (by field_simp [hpos.ne'])
    have hlim : Tendsto (fun s : ℝ ↦ -exp (-(x + ν) * s) / (x + ν)) atTop (𝓝 0) := by
      have h0 := tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(x + ν) < 0))
      simpa using (h0.neg).div_const (x + ν)
    simpa [zero_div, sub_zero, neg_div] using
      MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hdom hlim
  linarith

private lemma abs_mul_schlaefliTailDeriv_le {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    |x * schlaefliTailDeriv ν x| ≤ 1 := by
  have heq : x * schlaefliTailDeriv ν x =
      -∫ t in Ioi (0 : ℝ), x * sinh t * exp (-x * sinh t - ν * t) := by
    dsimp only [schlaefliTailDeriv]
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  rw [heq, abs_neg, abs_of_nonneg (MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    fun t (ht : 0 < t) ↦
      mul_nonneg (mul_nonneg hx.le (sinh_nonneg_iff.mpr ht.le)) (exp_pos _).le)]
  have hi1 : MeasureTheory.IntegrableOn
      (fun t : ℝ ↦ x * sinh t * exp (-x * sinh t - ν * t)) (Ioi 0) :=
    MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_schlaefliTailPow (k := 1) (by omega) hν.le hx).const_mul x)
      (fun t _ ↦ by simp only [pow_one]; ring) measurableSet_Ioi
  have hlim_exp : Tendsto (fun s : ℝ ↦ -exp (-x * sinh s)) atTop (𝓝 0) := by
    have hexp : Tendsto (fun s : ℝ ↦ exp (-x * sinh s)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -x < 0))))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s (hs : 0 ≤ s)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (by dsimp only [id]; nlinarith [self_le_sinh_of_nonneg hs, hx])
    simpa using hexp.neg
  have hi2 : MeasureTheory.IntegrableOn (fun t : ℝ ↦ x * cosh t * exp (-x * sinh t)) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(x / 4) < 0) 0).const_mul
        (x * exp (x / 2) * (4 / x))).mono'
      (by fun_prop : Continuous fun t : ℝ ↦
        x * cosh t * exp (-x * sinh t)).aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hch : cosh t ≤ exp t := by
      rw [cosh_eq]; linarith [exp_le_exp.mpr (by linarith : -t ≤ t)]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hx.le (cosh_pos t).le)
      (exp_pos _).le)]
    calc x * cosh t * exp (-x * sinh t)
        ≤ x * (exp t * exp (-x * sinh t)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hch (exp_pos _).le) hx.le
      _ ≤ x * (exp (x / 2) * (4 / x) * exp (-(x / 4) * t)) :=
          mul_le_mul_of_nonneg_left (exp_mul_exp_neg_sinh_le hx ht.le) hx.le
      _ = x * exp (x / 2) * (4 / x) * exp (-(x / 4) * t) := by ring
  have hcosh_val : ∫ t in Ioi (0 : ℝ), x * cosh t * exp (-x * sinh t) = 1 := by
    have hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s ↦ -exp (-x * sinh s)) (x * cosh t * exp (-x * sinh t)) t := fun t _ ↦
      ((hasDerivAt_sinh t).const_mul (-x)).exp.neg.congr_deriv (by ring)
    simpa [sinh_zero] using MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hd hi2 hlim_exp
  have hmono : ∫ t in Ioi (0 : ℝ), x * sinh t * exp (-x * sinh t - ν * t) ≤
      ∫ t in Ioi (0 : ℝ), x * cosh t * exp (-x * sinh t) :=
    MeasureTheory.setIntegral_mono_on hi1 hi2 measurableSet_Ioi fun t (ht : 0 < t) ↦ by
      have hsc : sinh t ≤ cosh t := by rw [sinh_eq, cosh_eq]; linarith [exp_pos (-t)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsc hx.le)
        (exp_le_exp.mpr (by nlinarith [hν, ht])) (exp_pos _).le (mul_nonneg hx.le (cosh_pos t).le)
  linarith

private lemma schlaefliIntegral_eq_const_mul_besselJ {ν : ℝ} (hν : 0 < ν) :
    ∃ c : ℝ, ∀ x : ℝ, 0 < x → schlaefliIntegral ν x = c * besselJ ν x := by
  let F : ℝ → ℝ := schlaefliIntegral ν
  let W : ℝ → ℝ := fun x ↦ x * (besselJ ν x * deriv F x - deriv (besselJ ν) x * F x)
  have hF_d : ∀ x : ℝ, 0 < x → HasDerivAt F (deriv F x) x := fun x hx ↦
    (hasDerivAt_schlaefliIntegral hν hx).differentiableAt.hasDerivAt
  have hF_d2 : ∀ x : ℝ, 0 < x → HasDerivAt (deriv F) (deriv (deriv F) x) x := fun x hx ↦
    (hasDerivAt_deriv_schlaefliIntegral hν hx).differentiableAt.hasDerivAt
  have hW_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt W 0 x := fun x (hx : 0 < x) ↦ by
    have hJ := (hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt
    refine ((hasDerivAt_id' x).fun_mul ((hJ.fun_mul (hF_d2 x hx)).fun_sub
      ((hasDerivAt_deriv_besselJ_of_pos ν hx).fun_mul (hF_d x hx)))).congr_deriv ?_
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero hx.ne' <| by
      linear_combination besselJ ν x * schlaefliIntegral_ode hν hx -
        F x * sq_mul_deriv_deriv_besselJ_add ν hx
  have hW_lim : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have hosc : ∀ x : ℝ, |schlaefliOsc ν x| ≤ π := fun x ↦
      abs_integral_zero_pi_le_pi (by fun_prop) fun _ _ ↦ abs_cos_le_one _
    have hoscd : ∀ x : ℝ, |schlaefliOscDeriv ν x| ≤ π := fun x ↦
      abs_integral_zero_pi_le_pi (by fun_prop) fun θ _ ↦ by
        rw [abs_neg, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one θ)).trans (abs_sin_le_one _)
    have hF_bd : ∀ x : ℝ, 0 < x → |F x| ≤ 1 + 1 / (π * ν) := fun x hx ↦ by
      dsimp only [F, schlaefliIntegral]
      have h1 : |(1 / π) * schlaefliOsc ν x| ≤ 1 := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr pi_pos)]
        exact (mul_le_mul_of_nonneg_left (hosc x) (by positivity)).trans_eq
          (one_div_mul_cancel pi_pos.ne')
      have h2 : |(sin (ν * π) / π) * schlaefliTail ν x| ≤ 1 / (π * ν) := by
        rw [abs_mul, abs_div, abs_of_pos pi_pos, show 1 / (π * ν) = 1 / π * (1 / ν) by ring]
        exact mul_le_mul (div_le_div_of_nonneg_right (abs_sin_le_one _) pi_pos.le)
          ((abs_schlaefliTail_le hν hx.le).trans (by gcongr; linarith)) (abs_nonneg _)
          (by positivity)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hxF_bd : ∀ x : ℝ, 0 < x → |x * deriv F x| ≤ x + 1 / π := fun x hx ↦ by
      rw [(hasDerivAt_schlaefliIntegral hν hx).deriv,
        show x * ((1 / π) * schlaefliOscDeriv ν x - (sin (ν * π) / π) * schlaefliTailDeriv ν x) =
          (1 / π) * (x * schlaefliOscDeriv ν x) -
            (sin (ν * π) / π) * (x * schlaefliTailDeriv ν x) by ring]
      have h1 : |(1 / π) * (x * schlaefliOscDeriv ν x)| ≤ x := by
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr pi_pos), abs_of_pos hx]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hoscd x) hx.le)
          (by positivity)).trans_eq (by field_simp [pi_pos.ne'])
      have h2 : |(sin (ν * π) / π) * (x * schlaefliTailDeriv ν x)| ≤ 1 / π := by
        rw [abs_mul, abs_div, abs_of_pos pi_pos]
        exact (mul_le_mul (div_le_div_of_nonneg_right (abs_sin_le_one _) pi_pos.le)
          (abs_mul_schlaefliTailDeriv_le hν hx) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have hsum : Tendsto (fun x : ℝ ↦ (1 + 1 / π) * |besselJ ν x| +
        (1 + 1 / (π * ν)) * |x * deriv (besselJ ν) x|) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((tendsto_besselJ_nhdsGT_zero hν).abs.const_mul (1 + 1 / π)).add
        ((tendsto_mul_deriv_besselJ_nhdsGT_zero hν).abs.const_mul (1 + 1 / (π * ν)))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    rw [Real.norm_eq_abs, show W x = besselJ ν x * (x * deriv F x) -
        (x * deriv (besselJ ν) x) * F x by dsimp only [W]; ring]
    calc |besselJ ν x * (x * deriv F x) - (x * deriv (besselJ ν) x) * F x|
        ≤ |besselJ ν x| * |x * deriv F x| + |x * deriv (besselJ ν) x| * |F x| := by
          rw [← abs_mul (besselJ ν x), ← abs_mul (x * deriv (besselJ ν) x)]; exact abs_sub _ _
      _ ≤ (1 + 1 / π) * |besselJ ν x| + (1 + 1 / (π * ν)) * |x * deriv (besselJ ν) x| := by
          nlinarith [hxF_bd x hx.1, hF_bd x hx.1, hx.2, abs_nonneg (besselJ ν x),
            abs_nonneg (x * deriv (besselJ ν) x)]
  have hW_zero : ∀ x : ℝ, 0 < x → W x = 0 := fun x hx ↦ tendsto_const_nhds_iff.mp
    (hW_lim.congr' (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦
      const_of_hasDerivAt_zero (convex_Ioi 0) hW_deriv hy hx))
  let c : ℝ := F (ν / 2) / besselJ ν (ν / 2)
  refine ⟨c, ?_⟩
  have hIoc : ∀ x ∈ Ioc 0 ν, F x = c * besselJ ν x := fun x hx ↦ by
    have hQ : ∀ z ∈ Ioc 0 ν, HasDerivAt (fun t ↦ F t / besselJ ν t) 0 z := fun z hz ↦ by
      refine ((hF_d z hz.1).fun_div (hasDerivAt_besselJ ν hz.1).differentiableAt.hasDerivAt
        (besselJ_pos_on_Ioc hν hz).ne').congr_deriv ?_
      have hw : z * (besselJ ν z * deriv F z - deriv (besselJ ν) z * F z) = 0 := hW_zero z hz.1
      have hnum : besselJ ν z * deriv F z - deriv (besselJ ν) z * F z = 0 :=
        (mul_eq_zero.mp hw).resolve_left hz.1.ne'
      rw [show deriv F z * besselJ ν z - F z * deriv (besselJ ν) z =
        besselJ ν z * deriv F z - deriv (besselJ ν) z * F z by ring, hnum, zero_div]
    exact (div_eq_iff (besselJ_pos_on_Ioc hν hx).ne').mp
      (const_of_hasDerivAt_zero (convex_Ioc 0 ν) hQ hx ⟨half_pos hν, by linarith⟩)
  let y : ℝ → ℝ := fun x ↦ F x - c * besselJ ν x
  let E : ℝ → ℝ := fun x ↦ y x ^ 2 + deriv y x ^ 2
  let H : ℝ → ℝ := fun x ↦ exp (-4 * x) * E x
  have hy_deriv : ∀ x : ℝ, 0 < x → HasDerivAt y (deriv F x - c * deriv (besselJ ν) x) x :=
    fun x hx ↦ (hF_d x hx).fun_sub
      (((hasDerivAt_besselJ ν hx).differentiableAt.hasDerivAt).const_mul c)
  have hy'_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (deriv y) (deriv (deriv F) x - c * deriv (deriv (besselJ ν)) x) x :=
    fun x hx ↦ ((hF_d2 x hx).fun_sub ((hasDerivAt_deriv_besselJ_of_pos ν hx).const_mul c)
      ).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hx] with z hz; exact (hy_deriv z hz).deriv)
  have hH_deriv : ∀ x ∈ Ici (ν / 2), HasDerivAt H
      (exp (-4 * x) * (-(2 / x) * deriv y x ^ 2 + 2 * (ν ^ 2 / x ^ 2) * y x * deriv y x -
        4 * E x)) x := fun x (hx : ν / 2 ≤ x) ↦ by
    have hx0 : 0 < x := lt_of_lt_of_le (half_pos hν) hx
    have hE := ((hy_deriv x hx0).differentiableAt.hasDerivAt.fun_pow 2).fun_add
      ((hy'_deriv x hx0).differentiableAt.hasDerivAt.fun_pow 2)
    have hexp : HasDerivAt (fun z : ℝ ↦ exp (-4 * z)) (-4 * exp (-4 * x)) x :=
      (((hasDerivAt_id' x).const_mul (-4 : ℝ)).exp).congr_deriv (by ring)
    refine (hexp.fun_mul hE).congr_deriv ?_
    have hode_y : x ^ 2 * deriv (deriv y) x + x * deriv y x + (x ^ 2 - ν ^ 2) * y x = 0 := by
      rw [(hy'_deriv x hx0).deriv, (hy_deriv x hx0).deriv]
      linear_combination schlaefliIntegral_ode hν hx0 - c * sq_mul_deriv_deriv_besselJ_add ν hx0
    have hderiv_eq : deriv (deriv y) x = -(1 / x) * deriv y x - (1 - ν ^ 2 / x ^ 2) * y x := by
      field_simp [hx0.ne']; linarith [hode_y]
    rw [hderiv_eq]; dsimp only [E]; field_simp [hx0.ne']; ring
  have hH_anti : AntitoneOn H (Ici (ν / 2)) := antitoneOn_of_deriv_nonpos (convex_Ici (ν / 2))
    (fun x hx ↦ (hH_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hH_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Ici] at hx; rw [(hH_deriv x hx.le).deriv]
      have hx0 : 0 < x := lt_of_lt_of_le (half_pos hν) hx.le
      have hK : ν ^ 2 / x ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (sq_pos_of_pos hx0)]; nlinarith [hx.le, hν]
      have hxy : 2 * (ν ^ 2 / x ^ 2) * y x * deriv y x ≤ 4 * (y x ^ 2 + deriv y x ^ 2) := by
        nlinarith [sq_nonneg (y x - deriv y x), sq_nonneg (y x + deriv y x),
          show (0 : ℝ) ≤ ν ^ 2 / x ^ 2 by positivity, hK]
      refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
      dsimp only [E]; nlinarith [show (0 : ℝ) ≤ 2 / x * deriv y x ^ 2 by positivity]
  have hE0 : E (ν / 2) = 0 := by
    have hy0 : y (ν / 2) = 0 := by
      dsimp only [y]; linarith [hIoc (ν / 2) ⟨half_pos hν, by linarith⟩]
    have hy'0 : deriv y (ν / 2) = 0 := by
      have hev : y =ᶠ[𝓝 (ν / 2)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds (half_pos hν) (by linarith : ν / 2 < ν)] with z hz
        dsimp only [y]; linarith [hIoc z ⟨hz.1, hz.2.le⟩]
      rw [hev.deriv_eq, deriv_const']
    simp [E, hy0, hy'0]
  intro x hx
  rcases le_or_gt x ν with hle | hgt
  · exact hIoc x ⟨hx, hle⟩
  · have hHle := hH_anti (mem_Ici.mpr le_rfl) (by linarith : ν / 2 ≤ x) (by linarith)
    have hHx : H x = 0 := le_antisymm (hHle.trans_eq (by simp [H, hE0]))
      (mul_nonneg (exp_pos _).le (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hEx : E x = 0 := (mul_eq_zero.mp hHx).resolve_left (exp_pos _).ne'
    have hyx : y x = 0 := by nlinarith [sq_nonneg (y x), sq_nonneg (deriv y x), hEx]
    dsimp only [y] at hyx; linarith

private lemma integral_cos_split {φ : ℝ → ℝ} {p a b q : ℝ} (hφ : Continuous φ) :
    ∫ θ in p..q, cos (φ θ) =
      (∫ θ in p..a, cos (φ θ)) + ((∫ θ in a..b, cos (φ θ)) + ∫ θ in b..q, cos (φ θ)) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun θ ↦ cos (φ θ)) MeasureTheory.volume u v :=
    fun u v ↦ (continuous_cos.comp hφ).intervalIntegrable u v
  rw [intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b q),
    intervalIntegral.integral_add_adjacent_intervals (hint p a) (hint a q)]

private lemma abs_one_sub_cos_sub_half_sq_le (t : ℝ) :
    |1 - cos t - t ^ 2 / 2| ≤ t ^ 4 / 24 := by
  have h1 : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
    have h := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring, cos_sq' (t / 2)] at h
    linarith
  have hfac : 1 - cos t - t ^ 2 / 2 =
      -2 * (t / 2 - sin (t / 2)) * (t / 2 + sin (t / 2)) := by rw [h1]; ring
  have hsub : |t / 2 - sin (t / 2)| ≤ |t| ^ 3 / 48 := by
    refine (abs_sub_sin_le (t / 2)).trans_eq ?_
    rw [abs_div, abs_two]; ring
  have hadd : |t / 2 + sin (t / 2)| ≤ |t| := by
    calc |t / 2 + sin (t / 2)| ≤ |t / 2| + |sin (t / 2)| := abs_add_le _ _
      _ ≤ |t / 2| + |t / 2| := add_le_add le_rfl (abs_sin_le_abs (x := t / 2))
      _ = |t| := by rw [abs_div, abs_two]; ring
  rw [hfac, abs_mul, abs_mul, abs_neg, abs_two]
  calc 2 * |t / 2 - sin (t / 2)| * |t / 2 + sin (t / 2)|
      ≤ 2 * (|t| ^ 3 / 48) * |t| :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsub zero_le_two) hadd (abs_nonneg _)
          (by positivity)
    _ = t ^ 4 / 24 := by
        have h4 : |t| ^ 4 = t ^ 4 := by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
        rw [← h4]; ring

private lemma abs_outer_cos_le {x δ c μ α : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ π / 2)
    (hx0 : 0 < x) (hc : 0 < c) (hbd : c ≤ (2 / π) * x * δ - |μ|) :
    |∫ t in δ..(π / 2), cos (x * cos t - μ * t - α)| ≤ 4 / c := by
  let φ : ℝ → ℝ := fun t ↦ x * cos t - μ * t - α
  let φ' : ℝ → ℝ := fun t ↦ -x * sin t - μ
  let φ'' : ℝ → ℝ := fun t ↦ -x * cos t
  have hsin_lb : (2 / π) * δ ≤ sin δ := by
    have h := TauCeti.le_pi_div_two_mul_sin hδ0.le hδpi
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]; linarith
  refine abs_integral_cos_le_of_deriv hδpi hc
    (fun t _ ↦ ((((hasDerivAt_cos t).const_mul x).fun_sub
      ((hasDerivAt_id' t).const_mul μ)).sub_const α).congr_deriv (by ring))
    (fun t _ ↦ (((hasDerivAt_sin t).const_mul (-x)).sub_const μ).congr_deriv (by ring))
    (by fun_prop : Continuous φ'').continuousOn
    (fun t ht ↦ ?_) (Or.inl fun t ht ↦ ?_)
  · have hst : sin δ ≤ sin t := sin_le_sin_of_le_of_le_pi_div_two (by linarith) ht.2 ht.1
    have hxs : (2 / π) * x * δ ≤ x * sin t := by
      calc (2 / π) * x * δ = x * ((2 / π) * δ) := by ring
        _ ≤ x * sin δ := mul_le_mul_of_nonneg_left hsin_lb hx0.le
        _ ≤ x * sin t := mul_le_mul_of_nonneg_left hst hx0.le
    have hxs_nn : 0 ≤ x * sin t := mul_nonneg hx0.le
      (sin_nonneg_of_nonneg_of_le_pi (hδ0.le.trans ht.1) (ht.2.trans (by linarith [pi_pos])))
    have habs : x * sin t - |μ| ≤ |-x * sin t - μ| := by
      calc x * sin t - |μ| = |x * sin t| - |-μ| := by rw [abs_of_nonneg hxs_nn, abs_neg]
        _ ≤ |x * sin t - (-μ)| := abs_sub_abs_le_abs_sub _ _
        _ = |-x * sin t - μ| := by rw [← abs_neg (-x * sin t - μ)]; congr 1; ring
    exact (hbd.trans (by linarith)).trans habs
  · have hcos : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, hδ0], ht.2⟩
    dsimp only [φ'']; nlinarith

private lemma tendsto_sqrt_mul_schlaefliIntegral_sub (ν : ℝ) (hν : 0 < ν) :
    Tendsto (fun x : ℝ ↦ √x * schlaefliIntegral ν x - √(2 / π) * cos (hankelPhase ν x))
      atTop (𝓝 0) := by
  let δ : ℝ → ℝ := fun x ↦ x ^ (-(2 / 5 : ℝ))
  let u : ℝ → ℝ := fun x ↦ x ^ (1 / 10 : ℝ) / √π
  let f₁ : ℝ → ℝ := fun x ↦ √x * ((1 / π) * schlaefliOsc ν x) - √(2 / π) * cos (hankelPhase ν x)
  let f₂ : ℝ → ℝ := fun x ↦ √x * ((sin (ν * π) / π) * schlaefliTail ν x)
  have hu_lim : Tendsto u atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).atTop_div_const (sqrt_pos.mpr pi_pos)
  have hfc : Tendsto (fun x : ℝ ↦ |fresnelC (u x) - 1 / 2|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, abs_zero] using
      ((tendsto_fresnelC_atTop.comp hu_lim).sub_const (1 / 2 : ℝ)).abs
  have hfs : Tendsto (fun x : ℝ ↦ |fresnelS (u x) - 1 / 2|) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, abs_zero] using
      ((tendsto_fresnelS_atTop.comp hu_lim).sub_const (1 / 2 : ℝ)).abs
  have hbound_lim : Tendsto (fun x : ℝ ↦
      8 * x ^ (-(1 / 10 : ℝ)) + (1 / (12 * π)) * x ^ (-(1 / 2 : ℝ)) +
        (2 * |ν| / π) * x ^ (-(3 / 10 : ℝ)) +
        (2 / √π) * (|fresnelC (u x) - 1 / 2| + |fresnelS (u x) - 1 / 2|)) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10)).const_mul 8
    have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / (12 * π))
    have h3 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul (2 * |ν| / π)
    simpa only [mul_zero, add_zero] using
      ((h1.add h2).add h3).add ((hfc.add hfs).const_mul (2 / √π))
  have hf1_lim : Tendsto f₁ atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound_lim)
    have hrp : ∀ᶠ x : ℝ in atTop, π * |ν| + 1 ≤ x ^ (3 / 5 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).eventually_ge_atTop (π * |ν| + 1)
    filter_upwards [eventually_ge_atTop (1 : ℝ), hrp] with x hx1 hxr
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hδ0 : 0 < δ x := rpow_pos_of_pos hx0 _
    have hδpi : δ x ≤ π / 2 := (rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)).trans
      (by linarith [pi_gt_three])
    let φ : ℝ → ℝ := fun t ↦ x * cos t - ν * (t + π / 2)
    let ψ : ℝ → ℝ := fun t ↦ x - ν * π / 2 - x * t ^ 2 / 2
    have hosc_eq : schlaefliOsc ν x = ∫ t in (-(π / 2))..(π / 2), cos (φ t) := by
      have hsh := intervalIntegral.integral_comp_add_right
        (fun θ ↦ cos (x * sin θ - ν * θ)) (π / 2) (a := -(π / 2)) (b := π / 2)
      rw [show -(π / 2) + π / 2 = 0 by ring, show π / 2 + π / 2 = π by ring] at hsh
      rw [schlaefliOsc, ← hsh]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [sin_add_pi_div_two]
    have hc_pos : 0 < (1 / π) * x ^ (3 / 5 : ℝ) := by positivity
    have hxδ_pow : x * δ x = x ^ (3 / 5 : ℝ) := by
      dsimp only [δ]; nth_rw 1 [← rpow_one x]; rw [← rpow_add hx0]; congr 1; norm_num
    have hbd_c : (1 / π) * x ^ (3 / 5 : ℝ) ≤ (2 / π) * x * δ x - |ν| := by
      have hmul : π * (|ν| + π⁻¹) ≤ x ^ (3 / 5 : ℝ) := by field_simp [pi_pos.ne']; linarith
      have hle : |ν| + 1 / π ≤ (1 / π) * x ^ (3 / 5 : ℝ) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀' pi_pos]; exact hmul
      rw [show (2 / π) * x * δ x = 2 * ((1 / π) * (x * δ x)) by ring, hxδ_pow]
      linarith [one_div_pos.mpr pi_pos]
    have hdiv_eq : 4 / ((1 / π) * x ^ (3 / 5 : ℝ)) = 4 * π * x ^ (-(3 / 5 : ℝ)) := by
      rw [rpow_neg hx0.le]; field_simp [pi_pos.ne']
    have houter : |∫ t in (-(π / 2))..(-(δ x)), cos (φ t)| ≤ 4 * π * x ^ (-(3 / 5 : ℝ)) ∧
        |∫ t in (δ x)..(π / 2), cos (φ t)| ≤ 4 * π * x ^ (-(3 / 5 : ℝ)) := by
      constructor
      · rw [← intervalIntegral.integral_comp_neg (a := δ x) (b := π / 2) fun t ↦ cos (φ t)]
        refine (le_of_eq_of_le (congrArg (|·|) (intervalIntegral.integral_congr fun t _ ↦ ?_))
          (abs_outer_cos_le (μ := -ν) (α := ν * π / 2) hδ0 hδpi hx0 hc_pos
            (by simpa [abs_neg] using hbd_c))).trans hdiv_eq.le
        dsimp only [φ]; rw [cos_neg]; congr 1; ring
      · refine (le_of_eq_of_le (congrArg (|·|) (intervalIntegral.integral_congr fun t _ ↦ ?_))
          (abs_outer_cos_le (α := ν * π / 2) hδ0 hδpi hx0 hc_pos hbd_c)).trans hdiv_eq.le
        dsimp only [φ]; congr 1; ring
    have hIM_err : |(∫ t in (-(δ x))..(δ x), cos (φ t)) - ∫ t in (-(δ x))..(δ x), cos (ψ t)| ≤
        x⁻¹ / 12 + 2 * |ν| * x ^ (-(4 / 5 : ℝ)) := by
      have hiφ : IntervalIntegrable (fun t ↦ cos (φ t)) MeasureTheory.volume (-δ x) (δ x) :=
        (continuous_cos.comp (by fun_prop : Continuous φ)).intervalIntegrable _ _
      have hiψ : IntervalIntegrable (fun t ↦ cos (ψ t)) MeasureTheory.volume (-δ x) (δ x) :=
        (continuous_cos.comp (by fun_prop : Continuous ψ)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_sub hiφ hiψ]
      let B : ℝ := x * δ x ^ 4 / 24 + |ν| * δ x
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
        (f := fun t ↦ cos (φ t) - cos (ψ t)) (by linarith : -δ x ≤ δ x)
      have h2 := intervalIntegral.integral_mono_on (by linarith : -δ x ≤ δ x)
        (hiφ.sub hiψ).abs (intervalIntegrable_const (μ := MeasureTheory.volume) (c := B))
        fun t ht ↦ by
          have htm : |t| ≤ δ x := abs_le.mpr ht
          have ht4 : t ^ 4 ≤ δ x ^ 4 := by
            rw [show t ^ 4 = |t| ^ 4 by rw [show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring]
            exact pow_le_pow_left₀ (abs_nonneg _) htm 4
          calc |cos (φ t) - cos (ψ t)| ≤ |φ t - ψ t| := abs_cos_sub_cos_le _ _
            _ = |-(x * (1 - cos t - t ^ 2 / 2)) - ν * t| := by
                congr 1; dsimp only [φ, ψ]; ring
            _ ≤ |x * (1 - cos t - t ^ 2 / 2)| + |ν * t| := by
                rw [sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg, abs_neg])
            _ ≤ x * (t ^ 4 / 24) + |ν| * |t| := by
                rw [abs_mul, abs_mul, abs_of_pos hx0]
                exact add_le_add (mul_le_mul_of_nonneg_left (abs_one_sub_cos_sub_half_sq_le t)
                  hx0.le) le_rfl
            _ ≤ B := by dsimp only [B]; nlinarith [ht4, htm, hx0, abs_nonneg ν]
      have hpow5 : x * δ x ^ 5 = x⁻¹ := by
        dsimp only [δ]; rw [← rpow_natCast, ← rpow_mul hx0.le]
        nth_rw 1 [← rpow_one x]; rw [← rpow_add hx0, show (1 : ℝ) + -(2 / 5) * (5 : ℕ) = -1 by
          norm_num, rpow_neg_one]
      have hpow2 : δ x ^ 2 = x ^ (-(4 / 5 : ℝ)) := by
        dsimp only [δ]; rw [← rpow_natCast, ← rpow_mul hx0.le]; congr 1; norm_num
      refine (h1.trans h2).trans_eq ?_
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      calc (δ x - -δ x) * B = (x * δ x ^ 5) / 12 + 2 * |ν| * (δ x ^ 2) := by dsimp only [B]; ring
        _ = x⁻¹ / 12 + 2 * |ν| * x ^ (-(4 / 5 : ℝ)) := by rw [hpow5, hpow2]
    have hfresnel : √x * (1 / π) * (∫ t in (-(δ x))..(δ x), cos (ψ t)) =
        (2 / √π) * (cos (x - ν * π / 2) * fresnelC (u x) +
          sin (x - ν * π / 2) * fresnelS (u x)) := by
      let a : ℝ := √(x / 2)
      have ha : 0 < a := sqrt_pos.mpr (half_pos hx0)
      have hau : a * δ x * √(2 / π) = u x := by
        dsimp only [a, δ, u]
        rw [mul_right_comm (√(x / 2)), ← sqrt_mul (half_pos hx0).le,
          show x / 2 * (2 / π) = x / π by ring, sqrt_div hx0.le, sqrt_eq_rpow,
          div_mul_eq_mul_div, ← rpow_add hx0]; congr 2; norm_num
      have hap : a⁻¹ * √(π / 2) = √(π / x) := by
        dsimp only [a]; rw [← sqrt_inv, ← sqrt_mul (by positivity), inv_div]; congr 1; ring
      have heq_ψ : (fun t ↦ cos (ψ t)) = fun t ↦
          cos (x - ν * π / 2) * cos ((a * t) ^ 2) + sin (x - ν * π / 2) * sin ((a * t) ^ 2) := by
        ext t; dsimp only [ψ]
        rw [show x - ν * π / 2 - x * t ^ 2 / 2 = (x - ν * π / 2) - (a * t) ^ 2 by
          rw [mul_pow, sq_sqrt (half_pos hx0).le]; ring, cos_sub]
      have hci : IntervalIntegrable (fun t ↦ cos ((a * t) ^ 2)) MeasureTheory.volume
          (-δ x) (δ x) :=
        (by fun_prop : Continuous fun t ↦ cos ((a * t) ^ 2)).intervalIntegrable _ _
      have hsi : IntervalIntegrable (fun t ↦ sin ((a * t) ^ 2)) MeasureTheory.volume
          (-δ x) (δ x) :=
        (by fun_prop : Continuous fun t ↦ sin ((a * t) ^ 2)).intervalIntegrable _ _
      have hic : ∫ t in (-(δ x))..(δ x), cos ((a * t) ^ 2) = 2 * √(π / x) * fresnelC (u x) := by
        rw [intervalIntegral.integral_comp_mul_left (fun y ↦ cos (y ^ 2)) ha.ne',
          intervalIntegral_cos_sq_eq, mul_neg,
          show -(a * δ x) * √(2 / π) = -(a * δ x * √(2 / π)) by ring,
          fresnelC_neg, sub_neg_eq_add, smul_eq_mul, hau]
        linear_combination 2 * fresnelC (u x) * hap
      have his : ∫ t in (-(δ x))..(δ x), sin ((a * t) ^ 2) = 2 * √(π / x) * fresnelS (u x) := by
        rw [intervalIntegral.integral_comp_mul_left (fun y ↦ sin (y ^ 2)) ha.ne',
          intervalIntegral_sin_sq_eq, mul_neg,
          show -(a * δ x) * √(2 / π) = -(a * δ x * √(2 / π)) by ring,
          fresnelS_neg, sub_neg_eq_add, smul_eq_mul, hau]
        linear_combination 2 * fresnelS (u x) * hap
      rw [heq_ψ, intervalIntegral.integral_add (hci.const_mul _) (hsi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hic, his]
      have hfac : √x * (1 / π) * (2 * √(π / x)) = 2 / √π := by
        rw [sqrt_div pi_pos.le]; field_simp [pi_pos.ne', (sqrt_pos.mpr hx0).ne',
          (sqrt_pos.mpr pi_pos).ne']; rw [sq_sqrt pi_pos.le]
      rw [← hfac]; ring
    have hphase_eq : √(2 / π) * cos (hankelPhase ν x) =
        (2 / √π) * (cos (x - ν * π / 2) * (1 / 2) + sin (x - ν * π / 2) * (1 / 2)) := by
      rw [hankelPhase_def, show x - ν * π / 2 - π / 4 = (x - ν * π / 2) - π / 4 by ring,
        cos_sub, cos_pi_div_four, sin_pi_div_four, sqrt_div zero_le_two]
      field_simp [(sqrt_pos.mpr pi_pos).ne']; rw [sq_sqrt zero_le_two]
    let I_out : ℝ := (∫ t in (-(π / 2))..(-(δ x)), cos (φ t)) + ∫ t in (δ x)..(π / 2), cos (φ t)
    let I_mid : ℝ := (∫ t in (-(δ x))..(δ x), cos (φ t)) - ∫ t in (-(δ x))..(δ x), cos (ψ t)
    let I_fr : ℝ := √x * (1 / π) * (∫ t in (-(δ x))..(δ x), cos (ψ t)) -
      √(2 / π) * cos (hankelPhase ν x)
    have hsplit : schlaefliOsc ν x =
        I_out + (∫ t in (-(δ x))..(δ x), cos (φ t)) := by
      rw [hosc_eq, integral_cos_split (a := -(δ x)) (b := δ x) (by fun_prop : Continuous φ)]
      dsimp only [I_out]; ring
    have hf1_eq : f₁ x = √x * (1 / π) * I_out + √x * (1 / π) * I_mid + I_fr := by
      dsimp only [f₁, I_mid, I_fr]; rw [hsplit]; ring
    have ht1 : |√x * (1 / π) * I_out| ≤ 8 * x ^ (-(1 / 10 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc √x * (1 / π) * |I_out|
          ≤ √x * (1 / π) * (4 * π * x ^ (-(3 / 5 : ℝ)) + 4 * π * x ^ (-(3 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add houter.1 houter.2))
              (by positivity)
        _ = 8 * (x ^ (1 / 2 : ℝ) * x ^ (-(3 / 5 : ℝ))) := by
            rw [sqrt_eq_rpow]; field_simp [pi_pos.ne']; ring
        _ = 8 * x ^ (-(1 / 10 : ℝ)) := by rw [← rpow_add hx0]; congr 2; norm_num
    have ht2 : |√x * (1 / π) * I_mid| ≤
        (1 / (12 * π)) * x ^ (-(1 / 2 : ℝ)) + (2 * |ν| / π) * x ^ (-(3 / 10 : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc √x * (1 / π) * |I_mid|
          ≤ √x * (1 / π) * (x⁻¹ / 12 + 2 * |ν| * x ^ (-(4 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left hIM_err (by positivity)
        _ = (1 / (12 * π)) * (x ^ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) +
              (2 * |ν| / π) * (x ^ (1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
            rw [← rpow_neg_one x, ← sqrt_eq_rpow]; ring
        _ = (1 / (12 * π)) * x ^ (-(1 / 2 : ℝ)) + (2 * |ν| / π) * x ^ (-(3 / 10 : ℝ)) := by
            rw [← rpow_add hx0, ← rpow_add hx0]; congr 2 <;> norm_num
    have ht3 : |I_fr| ≤ (2 / √π) * (|fresnelC (u x) - 1 / 2| + |fresnelS (u x) - 1 / 2|) := by
      dsimp only [I_fr]; rw [hfresnel, hphase_eq, show (2 / √π) * (cos (x - ν * π / 2) *
          fresnelC (u x) + sin (x - ν * π / 2) * fresnelS (u x)) - (2 / √π) *
          (cos (x - ν * π / 2) * (1 / 2) + sin (x - ν * π / 2) * (1 / 2)) =
          (2 / √π) * (cos (x - ν * π / 2) * (fresnelC (u x) - 1 / 2) +
          sin (x - ν * π / 2) * (fresnelS (u x) - 1 / 2)) by ring, abs_mul, abs_of_nonneg
          (by positivity)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
      · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)
      · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)
    rw [Real.norm_eq_abs, hf1_eq]
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ht1 ht2))
      ht3)).trans_eq (by ring)
  have hf2_lim : Tendsto f₂ atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (1 / π))))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    dsimp only [f₂]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_mul, abs_div,
      abs_of_pos pi_pos]
    calc √x * (|sin (ν * π)| / π * |schlaefliTail ν x|)
        ≤ √x * (1 / π * (1 / (x + ν))) := mul_le_mul_of_nonneg_left (mul_le_mul
          (div_le_div_of_nonneg_right (abs_sin_le_one _) pi_pos.le)
          (abs_schlaefliTail_le hν hx0.le) (abs_nonneg _) (by positivity)) (sqrt_nonneg _)
      _ ≤ √x * (1 / π * (1 / x)) := by gcongr; linarith
      _ = (1 / π) * x ^ (-(1 / 2 : ℝ)) := by
          rw [one_div x, ← rpow_neg_one x, sqrt_eq_rpow, mul_comm (x ^ (1 / 2 : ℝ)),
            mul_assoc (1 / π), ← rpow_add hx0]
          congr 2; norm_num
  simpa only [sub_zero] using (hf1_lim.sub hf2_lim).congr fun x ↦ by
    dsimp only [f₁, f₂, schlaefliOsc, schlaefliTail]; rw [schlaefliIntegral_def]; ring

/-- Schläfli's integral representation `J_ν(x) = schlaefliIntegral ν x` for all real `ν > 0`
and `x > 0`. -/
theorem besselJ_eq_schlaefli {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselJ ν x = schlaefliIntegral ν x := by
  obtain ⟨c, hc⟩ := schlaefliIntegral_eq_const_mul_besselJ hν
  obtain ⟨C, _, hC⟩ := exists_abs_besselJ_sub_hankelCosApprox_le (by linarith : -1 / 2 < ν) 1
  let xs : ℕ → ℝ := fun k ↦ 2 * π * ((k : ℝ) + 1) + ν * π / 2 + π / 4
  have hxs_atTop : Tendsto xs atTop atTop :=
    (((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).const_mul_atTop
      (by positivity : 0 < 2 * π)).atTop_add
      (tendsto_const_nhds (x := ν * π / 2 + π / 4))).congr fun k ↦ by dsimp only [xs]; ring
  have hxs_ge1 : ∀ k : ℕ, 1 ≤ xs k := fun k ↦ by
    dsimp only [xs]; have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith [pi_gt_three, hν]
  have hphase : ∀ k : ℕ, hankelPhase ν (xs k) = ((k + 1 : ℕ) : ℝ) * (2 * π) := fun k ↦ by
    dsimp only [xs]; rw [hankelPhase_def]; push_cast; ring
  have happrox : ∀ k : ℕ, hankelCosApprox ν 1 (xs k) = √(2 / (π * xs k)) := fun k ↦ by
    have hcos := cos_nat_mul_two_pi (k + 1)
    have hsin : sin (((k + 1 : ℕ) : ℝ) * (2 * π)) = 0 := by
      nlinarith [sin_sq_add_cos_sq (((k + 1 : ℕ) : ℝ) * (2 * π)), hcos]
    rw [hankelCosApprox_def, hphase k, hcos, hsin, hankelEvenPoly_def, Finset.range_one,
      Finset.sum_singleton, pow_zero, pow_zero, hankelCoeff_zero, inv_one, mul_one, mul_one,
      mul_one, zero_mul, sub_zero, mul_one]
  have hJ_lim : Tendsto (fun k : ℕ ↦ √(xs k) * besselJ ν (xs k)) atTop (𝓝 √(2 / π)) := by
    have h0 : Tendsto (fun k : ℕ ↦ √(xs k) * besselJ ν (xs k) - √(2 / π)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun k ↦ ?_) (by simpa only [mul_zero] using
          (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp hxs_atTop).const_mul C)))
      have hx0 : 0 < xs k := zero_lt_one.trans_le (hxs_ge1 k)
      have hsq : √(xs k) * √(2 / (π * xs k)) = √(2 / π) := by
        rw [← sqrt_mul hx0.le]; congr 1; field_simp [hx0.ne']
      rw [Real.norm_eq_abs, ← hsq, ← happrox k, ← mul_sub, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      calc √(xs k) * |besselJ ν (xs k) - hankelCosApprox ν 1 (xs k)|
          ≤ √(xs k) * (C * xs k ^ (-(2 * ((1 : ℕ) : ℝ) + 1 / 2))) :=
            mul_le_mul_of_nonneg_left (hC (xs k) (hxs_ge1 k)) (sqrt_nonneg _)
        _ = C * (xs k ^ (1 / 2 : ℝ) * xs k ^ (-(5 / 2 : ℝ))) := by
            rw [sqrt_eq_rpow, Nat.cast_one]; ring_nf
        _ = C * xs k ^ (-(2 : ℝ)) := by rw [← rpow_add hx0]; congr 2; norm_num
    simpa only [sub_add_cancel, zero_add] using h0.add_const √(2 / π)
  have hS_lim :
      Tendsto (fun k : ℕ ↦ √(xs k) * schlaefliIntegral ν (xs k)) atTop (𝓝 √(2 / π)) := by
    have h := (tendsto_sqrt_mul_schlaefliIntegral_sub ν hν).comp hxs_atTop
    have heq : (fun k : ℕ ↦ √(xs k) * schlaefliIntegral ν (xs k) - √(2 / π)) =
        (fun x ↦ √x * schlaefliIntegral ν x - √(2 / π) * cos (hankelPhase ν x)) ∘ xs := by
      ext k; simp only [Function.comp_apply, hphase k, cos_nat_mul_two_pi, mul_one]
    rw [← heq] at h
    simpa only [sub_add_cancel, zero_add] using h.add_const √(2 / π)
  have hc_lim : Tendsto (fun k : ℕ ↦ √(xs k) * schlaefliIntegral ν (xs k)) atTop
      (𝓝 (c * √(2 / π))) :=
    (hJ_lim.const_mul c).congr fun k ↦ by
      rw [hc (xs k) (zero_lt_one.trans_le (hxs_ge1 k))]; ring
  have hc1 : c = 1 := mul_right_cancel₀ (sqrt_pos.mpr (by positivity : 0 < 2 / π)).ne'
    (by linarith [tendsto_nhds_unique hc_lim hS_lim])
  rw [hc x hx, hc1, one_mul]

/-- Tail estimate bounding the difference between `Real.besselJ ν x` and its finite oscillatory
integral `(1 / π) ∫_0^π cos(x sin θ - ν θ) dθ` for `ν > 0` and `x > 0`. -/
theorem abs_besselJ_sub_integral_cos_le {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    |besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (x * sin θ - ν * θ)| ≤
      1 / (π * (x + ν)) := by
  rw [besselJ_eq_schlaefli hν hx]
  have hdiff : schlaefliIntegral ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (x * sin θ - ν * θ) =
      -(sin (ν * π) / π * schlaefliTail ν x) := by
    rw [schlaefliIntegral_def]
    dsimp only [schlaefliTail]
    ring
  rw [hdiff, abs_neg, abs_mul, abs_div, abs_of_pos pi_pos, ← one_div_mul_one_div]
  exact mul_le_mul (div_le_div_of_nonneg_right (abs_sin_le_one _) pi_pos.le)
    (abs_schlaefliTail_le hν hx.le) (abs_nonneg _) (by positivity)

end Real

end
