module

public import PaperLib.Analysis.SpecialFunctions.BesselSecondKind
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Basic

import PaperLib.Analysis.CompletelyMonotone.StieltjesBoundary
import PaperLib.Analysis.CylinderFunction.Hankel
import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexRatio
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.UpperLogContinuity
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Laplace

/-!
# Ismail's (1977) Stieltjes and Twofold Laplace Representations for `K_ν / K_{ν+1}`

This module proves Ismail's (1977) Stieltjes representation and twofold Laplace representation
for `x ↦ K_ν(√x) / (√x * K_{ν + 1}(√x))` (`-1 ≤ ν`, `0 < x`) using the slit-plane Pick
property and Stieltjes–Perron boundary density recovery, together with the exact half-integer
base case `ν = -1 / 2` and the sharpness witness at `ν = -2`.

## Main declarations

* `Real.ismailStieltjesDensity`, `Real.ismailStieltjesDensity_def`,
  `Real.ismailStieltjesDensity_pos`: the spectral density
  `ψ_ν(ξ) = (2 / π^2) * ξ⁻¹ * (J_{ν + 1}(√ξ)^2 + Y_{ν + 1}(√ξ)^2)⁻¹` and its strict
  positivity for `ξ > 0`.
* `Real.integrableOn_ismailStieltjesDensity_div_add`,
  `Real.besselK_div_sqrt_mul_besselK_add_one_eq_integral`: Ismail's Stieltjes integral identity
  for `-1 ≤ ν` and `0 < x`.
* `Real.representsLaplaceOnIoi_ismailStieltjes`,
  `Real.integral_exp_neg_mul_ismail_laplace`: Ismail's iterated Laplace representation for
  `-1 ≤ ν` and `0 < x`.
* `Real.besselK_neg_one_half_div_sqrt_mul_besselK_one_half`,
  `Real.tendsto_mul_besselK_neg_two_div_sqrt_nhdsGT_zero`: exact half-integer base case at
  `ν = -1 / 2` and pole sharpness witness at `ν = -2`.

## References

* Thorsten Prustel, Martin Meier-Schellersheim, *Note on an integral expression for the average
  lifetime of the bound state in 2D*, arXiv:1210.1265 (2012) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Real

/-! ### Spectral density definition and positivity -/

/-- Spectral Stieltjes density in Ismail's (1977) representation of
`K_ν(√x) / (√x * K_{ν + 1}(√x))`:
`ψ_ν(ξ) = (2 / π^2) * ξ⁻¹ * (J_{ν + 1}(√ξ)^2 + Y_{ν + 1}(√ξ)^2)⁻¹`. -/
def ismailStieltjesDensity (ν ξ : ℝ) : ℝ :=
  2 / π ^ 2 * ξ⁻¹ * (besselJ (ν + 1) (sqrt ξ) ^ 2 + besselY (ν + 1) (sqrt ξ) ^ 2)⁻¹

/-- Unfolding formula for `Real.ismailStieltjesDensity`. -/
theorem ismailStieltjesDensity_def (ν ξ : ℝ) :
    ismailStieltjesDensity ν ξ =
      2 / π ^ 2 * ξ⁻¹ *
        (besselJ (ν + 1) (sqrt ξ) ^ 2 + besselY (ν + 1) (sqrt ξ) ^ 2)⁻¹ := by
  rfl

private lemma besselJ_sq_add_besselY_sq_pos (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < besselJ μ r ^ 2 + besselY μ r ^ 2 := by
  have hwron := besselJ_mul_besselY_sub μ hr
  by_contra hle
  push Not at hle
  have h0 : besselJ μ r ^ 2 + besselY μ r ^ 2 = 0 :=
    le_antisymm hle (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hJ : besselJ μ r = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hY : besselY μ r = 0 := sq_eq_zero_iff.mp (by nlinarith)
  rw [hJ, hY, zero_mul, mul_zero, sub_zero] at hwron
  exact (div_ne_zero (by norm_num) (mul_pos Real.pi_pos hr).ne') hwron.symm

/-- Strict positivity of `Real.ismailStieltjesDensity ν ξ` for all `ν : ℝ` and `ξ > 0` via
Lommel's Wronskian. -/
theorem ismailStieltjesDensity_pos (ν : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    0 < ismailStieltjesDensity ν ξ := by
  have hsq := besselJ_sq_add_besselY_sq_pos (ν + 1) (sqrt_pos.mpr hξ)
  rw [ismailStieltjesDensity_def]
  positivity

/-! ### Auxiliary branch-cut and asymptotic lemmas -/

private lemma cpow_half_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ ((1 / 2 : ℝ) : ℂ)).re := by
  rw [show ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) by push_cast; norm_num, Complex.cpow_inv_two_re]
  refine sqrt_pos.mpr (div_pos ?_ zero_lt_two)
  rcases Complex.mem_slitPlane_iff.mp hz with hre | him
  · linarith [norm_nonneg z]
  · have hlt : |z.re| < ‖z‖ := by
      have hsq : |z.re| ^ 2 < ‖z‖ ^ 2 := by
        rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_pos_of_ne_zero him]
      nlinarith [norm_nonneg z, abs_nonneg z.re]
    linarith [neg_abs_le z.re]

private lemma cpow_half_im_pos {z : ℂ} (hz : 0 < z.im) :
    0 < (z ^ ((1 / 2 : ℝ) : ℂ)).im := by
  rw [show ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) by push_cast; norm_num,
    Complex.cpow_inv_two_im_eq_sqrt hz.le]
  refine sqrt_pos.mpr (div_pos ?_ zero_lt_two)
  have hlt : |z.re| < ‖z‖ := by
    have hsq : |z.re| ^ 2 < ‖z‖ ^ 2 := by
      rw [sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_pos_of_pos hz]
    nlinarith [norm_nonneg z, abs_nonneg z.re]
  linarith [le_abs_self z.re]

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = z := by
  rw [show ((1 / 2 : ℝ) : ℂ) = ((OfNat.ofNat 2 : ℂ)⁻¹) by push_cast; norm_num]
  exact Complex.cpow_ofNat_inv_pow z 2

private lemma cpow_half_ofReal_neg {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (-(ξ : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) = Complex.I * (sqrt ξ : ℂ) := by
  rw [show ((1 / 2 : ℝ) : ℂ) = (2⁻¹ : ℂ) by push_cast; norm_num]
  apply Complex.ext
  · rw [Complex.cpow_inv_two_re]
    simp [abs_of_nonneg hξ]
  · rw [Complex.cpow_inv_two_im_eq_sqrt (by simp)]
    simp [abs_of_nonneg hξ]

private lemma tendsto_mul_besselK_div_besselK_add_one_nhdsGT_zero {ν : ℝ} (hν : -1 ≤ ν) :
    Tendsto (fun t : ℝ ↦ t * (besselK ν (sqrt t) / (sqrt t * besselK (ν + 1) (sqrt t))))
      (𝓝[>] 0) (𝓝 0) := by
  have hsqrt : Tendsto sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ sqrt_pos.mpr ht⟩
  suffices h : Tendsto (fun r : ℝ ↦ r * besselK ν r / besselK (ν + 1) r) (𝓝[>] 0) (𝓝 0) by
    refine (h.comp hsqrt).congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
    dsimp only [Function.comp_apply]
    have hs : 0 < sqrt t := sqrt_pos.mpr ht
    field_simp [hs.ne', (besselK_pos (ν + 1) hs).ne']
    rw [sq_sqrt ht.le]
    ring
  rcases eq_or_lt_of_le hν with rfl | hgt
  · have hK1 : Tendsto (fun r : ℝ ↦ r * besselK (-1) r) (𝓝[>] 0) (𝓝 1) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 - r * besselK 1 r) (𝓝[>] 0) (𝓝 0) := by
        have hdom : Tendsto (fun r : ℝ ↦ 2 * r ^ 2 * log (1 / r) + r ^ 3) (𝓝[>] 0) (𝓝 0) := by
          have hl : Tendsto (fun r : ℝ ↦ r ^ 2 * log r) (𝓝[>] 0) (𝓝 0) := by
            simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_two |>.congr'
              (eventually_nhdsWithin_of_forall fun r hr ↦ by rw [rpow_two]; ring)
          have hl' : Tendsto (fun r : ℝ ↦ 2 * r ^ 2 * log (1 / r)) (𝓝[>] 0) (𝓝 0) := by
            simpa using (hl.const_mul (-2)).congr'
              (eventually_nhdsWithin_of_forall fun r _ ↦ by ring)
          have hr3 : Tendsto (fun r : ℝ ↦ r ^ 3) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun r : ℝ ↦ r ^ 3) := continuous_pow 3
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using hl'.add hr3
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
        have hb := PaperLib.Real.one_sub_mul_besselK_one_bounds hr.1 hr.2
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2
      have h1' : Tendsto (fun r : ℝ ↦ r * besselK 1 r) (𝓝[>] 0) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := 1)).sub h1
      simpa [besselK_neg_left] using h1'
    have hK0 : Tendsto (fun r : ℝ ↦ besselK (-1 + 1) r) (𝓝[>] 0) atTop := by
      have hadd := PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero
      have hlog : Tendsto (fun r : ℝ ↦ -log (r / 2)) (𝓝[>] 0) atTop := by
        have hhalf : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr
            ⟨by simpa using ((continuous_id : Continuous fun r : ℝ ↦ r).div_const 2).tendsto 0
                |>.mono_left nhdsWithin_le_nhds,
              eventually_nhdsWithin_of_forall fun _ hr ↦ half_pos hr⟩
        exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hhalf)
      have hsum := hadd.add_atTop hlog
      simpa [show (-1 + 1 : ℝ) = 0 by ring] using hsum
    simpa using hK1.div_atTop hK0
  · rcases lt_trichotomy ν 0 with hlt0 | rfl | hgt0
    · have hKν := (tendsto_rpow_mul_besselK_nhdsGT_zero (neg_pos.mpr hlt0)).congr'
        (eventually_nhdsWithin_of_forall fun r _ ↦ by rw [besselK_neg_left])
      have hKν1 := tendsto_rpow_mul_besselK_nhdsGT_zero (by linarith : 0 < ν + 1)
      have hpow : Tendsto (fun r : ℝ ↦ r ^ (2 * ν + 2)) (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_rpow (by linarith : 2 * ν + 2 ≠ 0)] using
          ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ 2 * ν + 2)).tendsto
            0).mono_left nhdsWithin_le_nhds
      have hden_ne : (2 : ℝ) ^ (ν + 1 - 1) * Gamma (ν + 1) ≠ 0 :=
        (mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos (by linarith))).ne'
      have hlim : Tendsto (fun r : ℝ ↦ r * besselK ν r / besselK (ν + 1) r) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (hpow.mul hKν).div hKν1 hden_ne
        simp only [zero_mul, zero_div] at h0
        refine h0.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
        dsimp only [Pi.div_apply]
        have hp : r ^ (2 * ν + 2) * r ^ (-ν) = r * r ^ (ν + 1) := by
          calc r ^ (2 * ν + 2) * r ^ (-ν) = r ^ (1 + (ν + 1)) := by
                rw [← rpow_add hr]; congr 1; ring
            _ = r * r ^ (ν + 1) := by rw [rpow_add hr, rpow_one]
        have hmul : r ^ (2 * ν + 2) * (r ^ (-ν) * besselK ν r) = r * r ^ (ν + 1) * besselK ν r := by
          rw [← mul_assoc, hp]
        rw [hmul]
        field_simp [(rpow_pos_of_pos hr (ν + 1)).ne', (besselK_pos (ν + 1) hr).ne']
      exact hlim
    · have hK0 : Tendsto (fun r : ℝ ↦ r * besselK 0 r) (𝓝[>] 0) (𝓝 0) := by
        have hadd := PaperLib.Real.tendsto_besselK_zero_add_log_nhdsGT_zero
        have hlin :
            Tendsto (fun r : ℝ ↦ r * (besselK 0 r + log (r / 2))) (𝓝[>] 0) (𝓝 0) := by
          simpa using (((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).mul hadd)
        have hlog : Tendsto (fun r : ℝ ↦ r * log (r / 2)) (𝓝[>] 0) (𝓝 0) := by
          have hhalf : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨by simpa using ((continuous_id : Continuous fun r : ℝ ↦ r).div_const 2).tendsto 0
                  |>.mono_left nhdsWithin_le_nhds,
                eventually_nhdsWithin_of_forall fun _ hr ↦ half_pos hr⟩
          simpa using ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hhalf).const_mul 2
            |>.congr' (eventually_nhdsWithin_of_forall fun r _ ↦ by
              dsimp only [Function.comp_apply]; rw [rpow_one]; ring)
        simpa using (hlin.sub hlog).congr' (Eventually.of_forall fun r ↦ by ring)
      have hK1 : Tendsto (fun r : ℝ ↦ r * besselK (0 + 1) r) (𝓝[>] 0) (𝓝 1) := by
        simpa [Gamma_one] using tendsto_rpow_mul_besselK_nhdsGT_zero zero_lt_one
      have hpow : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
        continuous_id.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      simpa using ((hpow.mul hK0).div hK1 one_ne_zero).congr'
        (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ by
          dsimp only [Pi.div_apply]
          field_simp [hr.ne']
          ring_nf)
    · have hKν := tendsto_rpow_mul_besselK_nhdsGT_zero hgt0
      have hKν1 := tendsto_rpow_mul_besselK_nhdsGT_zero (by linarith : 0 < ν + 1)
      have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun r : ℝ ↦ r ^ 2) := continuous_pow 2
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h0 := (hr2.mul hKν).div hKν1 (by positivity)
      simp only [zero_mul, zero_div] at h0
      refine h0.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ ?_)
      dsimp only [Pi.div_apply]
      have hp : r ^ (ν + 1) = r * r ^ ν := by
        rw [rpow_add hr, rpow_one]; ring
      rw [hp]
      field_simp [hr.ne', (rpow_pos_of_pos hr ν).ne', (besselK_pos (ν + 1) hr).ne']

private lemma tendsto_besselK_div_sqrt_atTop (ν : ℝ) :
    Tendsto (fun t : ℝ ↦ besselK ν (sqrt t) / (sqrt t * besselK (ν + 1) (sqrt t)))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
      le_trans (le_max_left _ _) (le_sqrt_of_sq_le hx)⟩
  have h1 := (tendsto_sqrt_mul_exp_mul_besselK ν).comp hsqrt
  have h2 := (tendsto_sqrt_mul_exp_mul_besselK (ν + 1)).comp hsqrt
  have hq := h1.div h2 one_ne_zero
  rw [div_one] at hq
  have hratio : Tendsto (fun t : ℝ ↦ besselK ν (sqrt t) / besselK (ν + 1) (sqrt t))
      atTop (𝓝 1) := by
    refine hq.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t (ht : 0 < t)
    dsimp only [Pi.div_apply, Function.comp_apply]
    have hfac : sqrt (2 * sqrt t / π) * exp (sqrt t) ≠ 0 := by positivity
    field_simp [hfac]
  have hinv : Tendsto (fun t : ℝ ↦ (sqrt t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  simpa [div_eq_mul_inv] using (hratio.mul hinv).congr'
    (Eventually.of_forall fun t ↦ by ring)

/-! ### Core Stieltjes–Perron assembly for Ismail's theorem -/

private lemma continuousOn_ismailStieltjesDensity (ν : ℝ) :
    ContinuousOn (ismailStieltjesDensity ν) (Ioi 0) := by
  have hJ_cont : ContinuousOn (fun ξ : ℝ ↦ besselJ (ν + 1) (sqrt ξ)) (Ioi 0) := by
    have hc : ContinuousOn (fun ξ : ℝ ↦
        Complex.besselJ ((ν + 1 : ℝ) : ℂ) ((sqrt ξ : ℝ) : ℂ)) (Ioi 0) := by
      refine Complex.continuousOn_besselJ_slitPlane.comp
        (continuousOn_const.prodMk (Complex.continuous_ofReal.comp continuous_sqrt).continuousOn)
        fun ξ (hξ : 0 < ξ) ↦ ⟨mem_univ _, Complex.ofReal_mem_slitPlane.mpr (sqrt_pos.mpr hξ)⟩
    exact (Complex.continuous_re.comp_continuousOn hc).congr
      fun ξ _ ↦ (besselJ_eq_re (ν + 1) (sqrt ξ)).symm
  have hY_cont : ContinuousOn (fun ξ : ℝ ↦ besselY (ν + 1) (sqrt ξ)) (Ioi 0) :=
    (contDiffOn_besselY_Ioi (ν + 1)).continuousOn.comp continuous_sqrt.continuousOn
      fun _ hξ ↦ sqrt_pos.mpr hξ
  rw [show ismailStieltjesDensity ν = fun ξ ↦
      2 / π ^ 2 * ξ⁻¹ * (besselJ (ν + 1) (sqrt ξ) ^ 2 + besselY (ν + 1) (sqrt ξ) ^ 2)⁻¹ from
    funext fun ξ ↦ ismailStieltjesDensity_def ν ξ]
  refine (continuousOn_const.mul (continuousOn_id.inv₀ fun _ hx ↦ (mem_Ioi.mp hx).ne')).mul
    (((hJ_cont.pow 2).add (hY_cont.pow 2)).inv₀ fun ξ (hξ : 0 < ξ) ↦
      (besselJ_sq_add_besselY_sq_pos (ν + 1) (sqrt_pos.mpr hξ)).ne')

private lemma ismailStieltjes_main (ν : ℝ) (hν : -1 ≤ ν) :
    let ψ : ℝ → ℝ := ismailStieltjesDensity ν
    let f : ℝ → ℝ := fun t ↦ besselK ν (sqrt t) / (sqrt t * besselK (ν + 1) (sqrt t))
    let μ₀ : Measure ℝ≥0 :=
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun ξ ↦ ENNReal.ofReal (ψ ξ))).map
        Real.toNNReal
    TauCeti.RepresentsStieltjes μ₀ 0 0 f ∧
      (∀ t : ℝ, 0 < t → IntegrableOn (fun ξ : ℝ ↦ ψ ξ / (t + ξ)) (Ioi 0)) ∧
      (∀ t : ℝ, 0 < t → f t = ∫ ξ in Ioi (0 : ℝ), ψ ξ / (t + ξ)) := by
  intro ψ f μ₀
  let F : ℂ → ℂ := fun z ↦
    Complex.besselK ν (z ^ ((1 / 2 : ℝ) : ℂ)) /
      (z ^ ((1 / 2 : ℝ) : ℂ) * Complex.besselK (ν + 1) (z ^ ((1 / 2 : ℝ) : ℂ)))
  have hF : AnalyticOnNhd ℂ F Complex.slitPlane := by
    intro z hz
    have hre : 0 < (z ^ ((1 / 2 : ℝ) : ℂ)).re := cpow_half_re_pos hz
    have hw0 : z ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hpow : AnalyticAt ℂ (fun w : ℂ ↦ w ^ ((1 / 2 : ℝ) : ℂ)) z :=
      AnalyticAt.cpow analyticAt_id analyticAt_const hz
    have hnum : AnalyticAt ℂ (fun w ↦ Complex.besselK ν (w ^ ((1 / 2 : ℝ) : ℂ))) z :=
      (Complex.analyticAt_besselK ν hre).comp (f := fun w : ℂ ↦ w ^ ((1 / 2 : ℝ) : ℂ)) hpow
    have hden : AnalyticAt ℂ (fun w ↦ w ^ ((1 / 2 : ℝ) : ℂ) *
        Complex.besselK (ν + 1) (w ^ ((1 / 2 : ℝ) : ℂ))) z :=
      hpow.mul ((Complex.analyticAt_besselK (ν + 1) hre).comp
        (f := fun w : ℂ ↦ w ^ ((1 / 2 : ℝ) : ℂ)) hpow)
    exact hnum.div hden (mul_ne_zero hw0 (Complex.besselK_ne_zero (ν + 1) hre))
  have hFf : ∀ t : ℝ, 0 < t → F (t : ℂ) = f t := by
    intro t ht
    have hsq : (t : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (sqrt t : ℂ) := by
      rw [← Complex.ofReal_cpow ht.le, sqrt_eq_rpow]
    dsimp [F, f]
    rw [hsq, Complex.besselK_ofReal, Complex.besselK_ofReal]
    push_cast; rfl
  have hpick : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet, 0 ≤ (z * F z).im := by
    intro z hz
    have hzs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
    have hre : 0 < (z ^ ((1 / 2 : ℝ) : ℂ)).re := cpow_half_re_pos hzs
    have him : 0 < (z ^ ((1 / 2 : ℝ) : ℂ)).im := cpow_half_im_pos hz
    have hsq : (z ^ ((1 / 2 : ℝ) : ℂ)) ^ 2 = z := cpow_half_sq z
    dsimp [F]
    have hrew : z * (Complex.besselK ν (z ^ ((1 / 2 : ℝ) : ℂ)) /
        (z ^ ((1 / 2 : ℝ) : ℂ) * Complex.besselK (ν + 1) (z ^ ((1 / 2 : ℝ) : ℂ)))) =
        (z ^ ((1 / 2 : ℝ) : ℂ)) * Complex.besselK ν (z ^ ((1 / 2 : ℝ) : ℂ)) /
          Complex.besselK (ν + 1) (z ^ ((1 / 2 : ℝ) : ℂ)) := by
      have hw0 : z ^ ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0
        rw [h0, Complex.zero_re] at hre
        exact lt_irrefl 0 hre
      conv_lhs => arg 1; rw [← hsq]
      field_simp [hw0, Complex.besselK_ne_zero (ν + 1) hre]
    rw [hrew]
    exact (Complex.im_mul_besselK_div_besselK_add_one_pos ν hre him).le
  have hf_nn : ∀ t : ℝ, 0 < t → 0 ≤ f t := fun t ht ↦ by
    dsimp [f]; exact div_nonneg (besselK_pos ν (sqrt_pos.mpr ht)).le
      (mul_pos (sqrt_pos.mpr ht) (besselK_pos (ν + 1) (sqrt_pos.mpr ht))).le
  have hψ_cont : ContinuousOn ψ (Ioi 0) := continuousOn_ismailStieltjesDensity ν
  have hψ_nn : ∀ ξ : ℝ, 0 < ξ → 0 ≤ ψ ξ := fun ξ hξ ↦ (ismailStieltjesDensity_pos ν hξ).le
  let g : ℂ → ℂ := fun z ↦ -Complex.I * z ^ ((1 / 2 : ℝ) : ℂ)
  let H : ℂ → ℂ := fun z ↦
    Complex.hankelH2 (ν : ℂ) (g z) / (g z * Complex.hankelH2 ((ν + 1 : ℝ) : ℂ) (g z))
  let W : Set ℂ :=
    {w ∈ Complex.slitPlane | Complex.hankelH2 ((ν + 1 : ℝ) : ℂ) w ≠ 0}
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro w₀ ⟨hw₀_s, hw₀_ne⟩
    have hcont_at : ContinuousAt (Complex.hankelH2 ((ν + 1 : ℝ) : ℂ)) w₀ :=
      (Complex.analyticOnNhd_hankelH2 ((ν + 1 : ℝ) : ℂ)).continuousOn.continuousAt
        (Complex.isOpen_slitPlane.mem_nhds hw₀_s)
    have hev : ∀ᶠ w in 𝓝 w₀, w ∈ W :=
      Filter.Eventually.and (Complex.isOpen_slitPlane.mem_nhds hw₀_s)
        (hcont_at.eventually_ne hw₀_ne)
    exact Metric.mem_nhds_iff.mp hev
  have hg_cont : ContinuousOn g {z : ℂ | 0 ≤ z.im} :=
    continuousOn_const.mul (TauCeti.continuousOn_cpow_const_im_nonneg (by norm_num))
  have hH_cont : ContinuousOn H {z : ℂ | 0 ≤ z.im ∧ g z ∈ W} := by
    let U : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ g z ∈ W}
    have hgU : ContinuousOn g U := hg_cont.mono fun _ hz ↦ hz.1
    have hH1 : ContinuousOn (fun z : ℂ ↦ Complex.hankelH2 (ν : ℂ) (g z)) U :=
      (Complex.analyticOnNhd_hankelH2 (ν : ℂ)).continuousOn.comp hgU fun _ hz ↦ hz.2.1
    have hH2 : ContinuousOn (fun z : ℂ ↦ Complex.hankelH2 ((ν + 1 : ℝ) : ℂ) (g z)) U :=
      (Complex.analyticOnNhd_hankelH2 ((ν + 1 : ℝ) : ℂ)).continuousOn.comp hgU fun _ hz ↦ hz.2.1
    refine hH1.div (hgU.mul hH2) ?_
    rintro z ⟨_, hzg⟩
    exact mul_ne_zero (Complex.slitPlane_ne_zero hzg.1) hzg.2
  have hF_eq_H : ∀ z : ℂ, 0 < z.im → F z = H z := by
    intro z hz
    have hzs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
    have hw_re : 0 < (z ^ ((1 / 2 : ℝ) : ℂ)).re := cpow_half_re_pos hzs
    have hw_im : 0 < (z ^ ((1 / 2 : ℝ) : ℂ)).im := cpow_half_im_pos hz
    set w : ℂ := z ^ ((1 / 2 : ℝ) : ℂ)
    have hK1 := Complex.besselK_eq_neg_pi_div_two_mul_I_mul_hankelH2 ν hw_re hw_im
    have hK2 := Complex.besselK_eq_neg_pi_div_two_mul_I_mul_hankelH2 (ν + 1) hw_re hw_im
    have hK2_ne : Complex.besselK (ν + 1) w ≠ 0 := Complex.besselK_ne_zero (ν + 1) hw_re
    have hH2_ne : Complex.hankelH2 ((ν + 1 : ℝ) : ℂ) (-Complex.I * w) ≠ 0 := by
      intro h0
      have h0' : Complex.hankelH2 ((ν : ℂ) + 1) (-Complex.I * w) = 0 := by
        simpa [Complex.ofReal_add, Complex.ofReal_one] using h0
      rw [show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring, h0', mul_zero] at hK2
      exact hK2_ne hK2
    have hexp_ratio :
        Complex.exp (-Complex.I * Real.pi * (ν : ℂ) / 2) /
          Complex.exp (-Complex.I * Real.pi * ((ν + 1 : ℝ) : ℂ) / 2) = Complex.I := by
      rw [← Complex.exp_sub,
        show -Complex.I * Real.pi * (ν : ℂ) / 2 -
          -Complex.I * Real.pi * ((ν + 1 : ℝ) : ℂ) / 2 = Real.pi / 2 * Complex.I by
            push_cast; ring,
        Complex.exp_pi_div_two_mul_I]
    have hpf : -(Real.pi * Complex.I / 2) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw_re
      exact lt_irrefl 0 hw_re
    dsimp [F, H, g]
    rw [hK1, hK2, show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring]
    have hcancel :
        (-(Real.pi * Complex.I / 2) * Complex.exp (-Complex.I * Real.pi * (ν : ℂ) / 2) *
          Complex.hankelH2 (ν : ℂ) (-Complex.I * w)) /
          (w * (-(Real.pi * Complex.I / 2) *
            Complex.exp (-Complex.I * Real.pi * ((ν : ℂ) + 1) / 2) *
            Complex.hankelH2 ((ν : ℂ) + 1) (-Complex.I * w))) =
          Complex.hankelH2 (ν : ℂ) (-Complex.I * w) /
            ((-Complex.I * w) * Complex.hankelH2 ((ν : ℂ) + 1) (-Complex.I * w)) := by
      have hexp' :
          Complex.exp (-Complex.I * Real.pi * (ν : ℂ) / 2) =
            Complex.I * Complex.exp (-Complex.I * Real.pi * ((ν : ℂ) + 1) / 2) := by
        have h1 := hexp_ratio
        push_cast at h1
        exact (div_eq_iff (Complex.exp_ne_zero _)).mp h1
      have hI_neg : Complex.I * (-Complex.I * w) = w := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      rw [hexp']
      have hden_ne : (-Complex.I * w) *
          Complex.hankelH2 ((ν : ℂ) + 1) (-Complex.I * w) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hw_ne) ?_
        simpa [show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; ring] using hH2_ne
      field_simp [hpf, Complex.exp_ne_zero _, hw_ne, hden_ne]
      rw [show w = Complex.I * (-Complex.I * w) from hI_neg.symm]
      ring_nf
      rw [Complex.I_sq]
      ring
    exact hcancel
  have hg_neg : ∀ {ξ : ℝ}, 0 < ξ → g (-(ξ : ℂ)) = (sqrt ξ : ℂ) ∧ g (-(ξ : ℂ)) ∈ W := by
    intro ξ hξ
    have hg0 : g (-(ξ : ℂ)) = (sqrt ξ : ℂ) := by
      dsimp [g]
      rw [cpow_half_ofReal_neg hξ.le, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    have hsx : 0 < sqrt ξ := sqrt_pos.mpr hξ
    have hH2_ne : Complex.hankelH2 ((ν + 1 : ℝ) : ℂ) (sqrt ξ : ℂ) ≠ 0 := by
      rw [Complex.hankelH2_eq ((ν + 1 : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hsx.ne'),
        ← ofReal_besselJ_of_pos (ν + 1) hsx, ← ofReal_besselY_of_pos (ν + 1) hsx]
      intro h0
      have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, one_mul, mul_zero, zero_sub, zero_add, neg_eq_zero,
        Complex.zero_im] at him
      have hpos := besselJ_sq_add_besselY_sq_pos (ν + 1) hsx
      rw [hre, him] at hpos
      nlinarith
    exact ⟨hg0, hg0.symm ▸ ⟨Complex.ofReal_mem_slitPlane.mpr hsx, hH2_ne⟩⟩
  have hH_neg_im : ∀ {ξ : ℝ}, 0 < ξ → (H (-(ξ : ℂ))).im = -Real.pi * ψ ξ := by
    intro ξ hξ
    have hsx : 0 < sqrt ξ := sqrt_pos.mpr hξ
    have hg0 := (hg_neg hξ).1
    dsimp [H]
    rw [hg0, Complex.hankelH2_eq (ν : ℂ) (Complex.ofReal_ne_zero.mpr hsx.ne'),
      Complex.hankelH2_eq ((ν + 1 : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr hsx.ne'),
      ← ofReal_besselJ_of_pos ν hsx, ← ofReal_besselY_of_pos ν hsx,
      ← ofReal_besselJ_of_pos (ν + 1) hsx, ← ofReal_besselY_of_pos (ν + 1) hsx]
    set J0 : ℝ := besselJ ν (sqrt ξ)
    set Y0 : ℝ := besselY ν (sqrt ξ)
    set J1 : ℝ := besselJ (ν + 1) (sqrt ξ)
    set Y1 : ℝ := besselY (ν + 1) (sqrt ξ)
    have hden_re : ((sqrt ξ : ℂ) * ((J1 : ℂ) - Complex.I * (Y1 : ℂ))).re = sqrt ξ * J1 := by
      simp
    have hden_im : ((sqrt ξ : ℂ) * ((J1 : ℂ) - Complex.I * (Y1 : ℂ))).im = -(sqrt ξ * Y1) := by
      simp
    have hnsq : Complex.normSq ((sqrt ξ : ℂ) * ((J1 : ℂ) - Complex.I * (Y1 : ℂ))) =
        ξ * (J1 ^ 2 + Y1 ^ 2) := by
      rw [Complex.normSq_apply, hden_re, hden_im]
      calc sqrt ξ * J1 * (sqrt ξ * J1) + -(sqrt ξ * Y1) * -(sqrt ξ * Y1)
          = (sqrt ξ) ^ 2 * (J1 ^ 2 + Y1 ^ 2) := by ring
        _ = ξ * (J1 ^ 2 + Y1 ^ 2) := by rw [sq_sqrt hξ.le]
    rw [Complex.div_im, hden_re, hden_im, hnsq]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.sub_im, Complex.mul_im, one_mul,
      zero_sub]
    have hwron := besselJ_mul_besselY_sub ν hsx
    have hdiv : -(0 + Y0) * (sqrt ξ * J1) / (ξ * (J1 ^ 2 + Y1 ^ 2)) -
        J0 * -(sqrt ξ * Y1) / (ξ * (J1 ^ 2 + Y1 ^ 2)) =
        (sqrt ξ * (J0 * Y1 - J1 * Y0)) / (ξ * (J1 ^ 2 + Y1 ^ 2)) := by ring
    rw [hdiv]
    have hwron' : J0 * Y1 - J1 * Y0 = -2 / (Real.pi * sqrt ξ) := hwron
    rw [hwron']
    dsimp only [ψ, J1, Y1]
    rw [ismailStieltjesDensity_def]
    have hsq_pos : 0 < besselJ (ν + 1) (sqrt ξ) ^ 2 + besselY (ν + 1) (sqrt ξ) ^ 2 :=
      besselJ_sq_add_besselY_sq_pos (ν + 1) hsx
    field_simp [hsx.ne', Real.pi_ne_zero, hξ.ne', hsq_pos.ne']
  have hbdy_pt : ∀ ξ : ℝ, 0 < ξ →
      Tendsto (fun η : ℝ ↦ (F (-(ξ : ℂ) + (η : ℂ) * Complex.I)).im) (𝓝[>] 0)
        (𝓝 (-Real.pi * ψ ξ)) := by
    intro ξ hξ
    have hnhds : {z : ℂ | 0 ≤ z.im ∧ g z ∈ W} ∈ 𝓝[ {z : ℂ | 0 ≤ z.im} ] (-(ξ : ℂ)) := by
      refine nhdsWithin_mono _ (fun _ h ↦ h) ?_
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      have hopen_pre := (hg_cont (-(ξ : ℂ)) (by simp)).preimage_mem_nhdsWithin
        (hW_open.mem_nhds (hg_neg hξ).2)
      obtain ⟨U, hU, hUW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hopen_pre
      exact ⟨U, hU, fun z hz ↦ ⟨hz.2, hUW hz⟩⟩
    have hcont_at : ContinuousWithinAt H {z : ℂ | 0 ≤ z.im} (-(ξ : ℂ)) :=
      (hH_cont (-(ξ : ℂ)) ⟨by simp, (hg_neg hξ).2⟩).mono_of_mem_nhdsWithin hnhds
    have hpath : Tendsto (fun η : ℝ ↦ -(ξ : ℂ) + (η : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝[{z : ℂ | 0 ≤ z.im}] (-(ξ : ℂ))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous fun η : ℝ ↦ -(ξ : ℂ) + (η : ℂ) * Complex.I := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by simp [hη.le]
    have hlim_H := (Complex.continuous_im.tendsto (H (-(ξ : ℂ)))).comp
      (hcont_at.tendsto.comp hpath)
    rw [hH_neg_im hξ] at hlim_H
    exact hlim_H.congr' (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ by
      dsimp only [Function.comp_apply]
      rw [hF_eq_H _ (by simpa using hη)])
  have hbdy_bd : ∀ a b : ℝ, 0 < a → a < b → ∃ M η₀ : ℝ, 0 < η₀ ∧
      ∀ ξ ∈ Icc a b, ∀ η ∈ Ioo 0 η₀, ‖F (-(ξ : ℂ) + (η : ℂ) * Complex.I)‖ ≤ M := by
    intro a b ha hab
    have hloc : ∀ ξ : ℝ, ∃ δ : ℝ, 0 < δ ∧
        (ξ ∈ Icc a b → ∀ z : ℂ, 0 ≤ z.im → dist z (-(ξ : ℂ)) < δ → g z ∈ W) := by
      intro ξ
      by_cases hξ : ξ ∈ Icc a b
      · have hpre := (hg_cont (-(ξ : ℂ)) (by simp)).preimage_mem_nhdsWithin
          (hW_open.mem_nhds (hg_neg (ha.trans_le hξ.1)).2)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hpre
        exact ⟨δ, hδ, fun _ z hz1 hz2 ↦ hball ⟨hz2, hz1⟩⟩
      · exact ⟨1, zero_lt_one, fun h ↦ absurd h hξ⟩
    choose δ hδ_pos hδ_mem using hloc
    have hcov : Icc a b ⊆ ⋃ ξ ∈ Icc a b, Metric.ball ξ (δ ξ / 2) :=
      fun ξ hξ ↦ mem_iUnion₂.mpr ⟨ξ, hξ, Metric.mem_ball_self (half_pos (hδ_pos ξ))⟩
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := isCompact_Icc.elim_finite_subcover_image
      (fun ξ _ ↦ Metric.isOpen_ball) hcov
    let s : Finset ℝ := ht_fin.toFinset
    have hs_ne : s.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov ⟨le_rfl, hab.le⟩) with ⟨ξ, hξ, _⟩
      exact ⟨ξ, ht_fin.mem_toFinset.mpr hξ⟩
    set η₀ : ℝ := min 1 ((s.inf' hs_ne fun ξ ↦ δ ξ / 2))
    have hη₀ : 0 < η₀ := by
      refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro ξ _
      exact half_pos (hδ_pos ξ)
    let rect : ℝ × ℝ → ℂ := fun p ↦ -(p.1 : ℂ) + (p.2 : ℂ) * Complex.I
    let K : Set ℂ := rect '' (Icc a b ×ˢ Icc 0 η₀)
    have hrect_cont : Continuous rect := by fun_prop
    have hK_comp : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hrect_cont
    have hK_sub : K ⊆ {z : ℂ | 0 ≤ z.im ∧ g z ∈ W} := by
      rintro z ⟨⟨ξ, η⟩, ⟨hξ, (hη0 : 0 ≤ η), (hη1 : η ≤ η₀)⟩, rfl⟩
      refine ⟨by dsimp [rect]; simp [hη0], ?_⟩
      rcases mem_iUnion₂.mp (ht_cov hξ) with ⟨ξ₀, hξ₀t, hξ_ball⟩
      have hξ₀_mem : ξ₀ ∈ Icc a b := ht_sub hξ₀t
      have hξ₀s : ξ₀ ∈ s := ht_fin.mem_toFinset.mpr hξ₀t
      have hdist : dist (-(ξ : ℂ) + (η : ℂ) * Complex.I) (-(ξ₀ : ℂ)) < δ ξ₀ := by
        have hrew : (-(ξ : ℂ) + (η : ℂ) * Complex.I) - (-(ξ₀ : ℂ)) =
            ((ξ₀ - ξ : ℝ) : ℂ) + (η : ℂ) * Complex.I := by push_cast; ring
        rw [Complex.dist_eq, hrew]
        calc ‖((ξ₀ - ξ : ℝ) : ℂ) + (η : ℂ) * Complex.I‖
            ≤ ‖((ξ₀ - ξ : ℝ) : ℂ)‖ + ‖(η : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |ξ - ξ₀| + η := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, norm_mul, Complex.norm_I,
                mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]
          _ < δ ξ₀ / 2 + δ ξ₀ / 2 := by
              have h1 : |ξ - ξ₀| < δ ξ₀ / 2 := Metric.mem_ball.mp hξ_ball
              have h2 : η₀ ≤ δ ξ₀ / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hξ₀s)
              linarith
          _ = δ ξ₀ := add_halves _
      exact hδ_mem ξ₀ hξ₀_mem (-(ξ : ℂ) + (η : ℂ) * Complex.I) (by simp [hη0]) hdist
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
    refine ⟨M, η₀, hη₀, fun ξ hξ η hη ↦ ?_⟩
    rw [hF_eq_H _ (by simpa using hη.1)]
    exact hM _ ⟨⟨ξ, η⟩, ⟨hξ, hη.1.le, hη.2.le⟩, rfl⟩
  exact representsStieltjes_withDensity_of_analyticOnNhd_slitPlane hF hFf hpick hf_nn
    (tendsto_mul_besselK_div_besselK_add_one_nhdsGT_zero hν)
    (tendsto_besselK_div_sqrt_atTop ν) hψ_cont hψ_nn hbdy_pt hbdy_bd

/-! ### Public Ismail Stieltjes, Laplace, and sharpness theorems -/

/-- Integrability of Ismail's Stieltjes kernel `ξ ↦ ψ_ν(ξ) / (x + ξ)` on `(0, ∞)` for
`-1 ≤ ν` and `0 < x`. -/
theorem integrableOn_ismailStieltjesDensity_div_add {ν : ℝ} (hν : -1 ≤ ν) {x : ℝ}
    (hx : 0 < x) :
    IntegrableOn (fun ξ : ℝ ↦ ismailStieltjesDensity ν ξ / (x + ξ)) (Ioi 0) :=
  (ismailStieltjes_main ν hν).2.1 x hx

/-- **Ismail's (1977) Stieltjes representation**: for every `-1 ≤ ν` and `0 < x`,
`K_ν(√x) / (√x * K_{ν + 1}(√x)) = ∫ ξ in Ioi 0, ismailStieltjesDensity ν ξ / (x + ξ)`. -/
theorem besselK_div_sqrt_mul_besselK_add_one_eq_integral {ν : ℝ} (hν : -1 ≤ ν) {x : ℝ}
    (hx : 0 < x) :
    besselK ν (sqrt x) / (sqrt x * besselK (ν + 1) (sqrt x)) =
      ∫ ξ in Ioi (0 : ℝ), ismailStieltjesDensity ν ξ / (x + ξ) :=
  (ismailStieltjes_main ν hν).2.2 x hx

/-- **Ismail's (1977) inner Laplace representation**: for `-1 ≤ ν`, the spectral density
measure `ψ_ν(ξ) dξ` represents `u ↦ ∫ ξ in Ioi 0, exp (-(u * ξ)) * ψ_ν(ξ)` as a Laplace
transform on `(0, ∞)`, with convergent Laplace integrals for all `u > 0`. -/
theorem representsLaplaceOnIoi_ismailStieltjes {ν : ℝ} (hν : -1 ≤ ν) :
    let μ₀ : Measure ℝ≥0 :=
      ((volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun ξ ↦ ENNReal.ofReal (ismailStieltjesDensity ν ξ))).map Real.toNNReal
    let g : ℝ → ℝ :=
      fun u ↦ ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * ismailStieltjesDensity ν ξ
    (∀ u : ℝ, 0 < u →
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-(u * ξ)) * ismailStieltjesDensity ν ξ) (Ioi 0)) ∧
      TauCeti.RepresentsLaplaceOnIoi μ₀ g := by
  intro μ₀ g
  classical
  have hmain := ismailStieltjes_main ν hν
  have hμ₀_wt : Integrable TauCeti.stieltjesWeight μ₀ := hmain.1.integrable_weight
  let ψ₀ : ℝ → ℝ := Set.piecewise (Ioi 0) (ismailStieltjesDensity ν) 0
  have hψ₀_meas : Measurable ψ₀ :=
    (continuousOn_ismailStieltjesDensity ν).measurable_piecewise continuousOn_const
      measurableSet_Ioi
  have hν_meas : Measurable (fun ξ : ℝ ↦ ENNReal.ofReal (ψ₀ ξ)) := hψ₀_meas.ennreal_ofReal
  have hμ₀_eq : μ₀ = ((volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun ξ ↦ ENNReal.ofReal (ψ₀ ξ))).map Real.toNNReal := by
    refine congrArg (Measure.map Real.toNNReal) (withDensity_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    simp [ψ₀, hξ]
  have hexp_int : ∀ u : ℝ, 0 < u →
      Integrable (fun p : ℝ≥0 ↦ Real.exp (-(u * (p : ℝ)))) μ₀ :=
    fun u hu ↦ TauCeti.integrable_exp_neg_mul_of_integrable_stieltjesWeight hμ₀_wt hu
  have hint_oi : ∀ u : ℝ, 0 < u →
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-(u * ξ)) * ismailStieltjesDensity ν ξ) (Ioi 0) := by
    intro u hu
    have hi := hexp_int u hu
    rw [hμ₀_eq, integrable_map_measure (by fun_prop : Continuous fun p : ℝ≥0 ↦
        Real.exp (-(u * (p : ℝ)))).aestronglyMeasurable
        continuous_real_toNNReal.measurable.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hν_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
    dsimp only [Function.comp_apply]
    simp only [ψ₀, Set.piecewise, mem_Ioi.mpr hξ, ↓reduceIte]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (ismailStieltjesDensity_pos ν hξ).le,
      Real.coe_toNNReal ξ hξ.le]
    ring
  refine ⟨hint_oi, TauCeti.representsLaplaceOnIoi_iff.mpr ⟨hexp_int, fun u hu ↦ ?_⟩⟩
  rw [TauCeti.laplaceTransform_apply, hμ₀_eq,
    integral_map continuous_real_toNNReal.measurable.aemeasurable
      (by fun_prop : Continuous fun p : ℝ≥0 ↦
        Real.exp (-(u * (p : ℝ)))).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hν_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  dsimp [g]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
  simp only [ψ₀, Set.piecewise, mem_Ioi.mpr hξ, ↓reduceIte]
  rw [ENNReal.toReal_ofReal (ismailStieltjesDensity_pos ν hξ).le, max_eq_left hξ.le]
  ring

/-- **Ismail's (1977) iterated Laplace identity**: for `-1 ≤ ν` and `0 < x`,
`K_ν(√x) / (√x * K_{ν + 1}(√x))` is the Laplace transform at `x` of the Laplace transform of
`ismailStieltjesDensity ν`. -/
theorem integral_exp_neg_mul_ismail_laplace {ν : ℝ} (hν : -1 ≤ ν) {x : ℝ} (hx : 0 < x) :
    let g : ℝ → ℝ :=
      fun u ↦ ∫ ξ in Ioi (0 : ℝ), Real.exp (-(u * ξ)) * ismailStieltjesDensity ν ξ
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * u)) * g u) (Ioi 0) ∧
      besselK ν (sqrt x) / (sqrt x * besselK (ν + 1) (sqrt x)) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * g u := by
  intro g
  have hmain := ismailStieltjes_main ν hν
  have hlap := (representsLaplaceOnIoi_ismailStieltjes hν).2
  have hker := TauCeti.integrable_inv_add hmain.1.integrable_weight hx
  refine ⟨hlap.integrableOn_exp_neg_mul_mul hx hker, ?_⟩
  rw [hlap.integral_exp_neg_mul_mul hx hker, hmain.1.eq_div_add_add_integral_inv_add hx]
  simp only [NNReal.coe_zero, zero_div, zero_add]

/-! ### Exact half-integer base case and threshold sharpness witness -/

/-- Exact half-integer base case at `ν = -1 / 2`: for every `x > 0`,
`K_{-1 / 2}(√x) / (√x * K_{1 / 2}(√x)) = 1 / √x`. -/
theorem besselK_neg_one_half_div_sqrt_mul_besselK_one_half {x : ℝ} (hx : 0 < x) :
    besselK (-1 / 2) (sqrt x) / (sqrt x * besselK (-1 / 2 + 1) (sqrt x)) = 1 / sqrt x := by
  have hsx : 0 < sqrt x := sqrt_pos.mpr hx
  have hK : 0 < besselK (1 / 2) (sqrt x) := besselK_pos (1 / 2) hsx
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring, besselK_neg_left]
  field_simp [hsx.ne', hK.ne']

/-- Sharpness witness below `ν = -1`: at `ν = -2`, `x * K_{-2}(√x) / (√x * K_{-1}(√x)) → 2`
as `x → 0⁺`, exhibiting a nonzero pole residue `2 / x` absent when `ν ≥ -1`. -/
theorem tendsto_mul_besselK_neg_two_div_sqrt_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦
      x * (besselK (-2) (sqrt x) / (sqrt x * besselK (-2 + 1) (sqrt x)))) (𝓝[>] 0) (𝓝 2) := by
  have hsqrt : Tendsto sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ sqrt_pos.mpr ht⟩
  have hK2 : Tendsto (fun r : ℝ ↦ r ^ (2 : ℕ) * besselK 2 r) (𝓝[>] 0) (𝓝 2) := by
    have h := tendsto_rpow_mul_besselK_nhdsGT_zero (by norm_num : (0 : ℝ) < 2)
    norm_num [Gamma_two] at h
    exact h
  have hK1 : Tendsto (fun r : ℝ ↦ r * besselK 1 r) (𝓝[>] 0) (𝓝 1) := by
    have h := tendsto_rpow_mul_besselK_nhdsGT_zero one_pos
    norm_num [Gamma_one] at h
    exact h
  have hq : Tendsto (fun r : ℝ ↦
      (r ^ (2 : ℕ) * besselK 2 r) / (r * besselK 1 r)) (𝓝[>] 0) (𝓝 (2 / 1)) :=
    hK2.div hK1 one_ne_zero
  rw [div_one] at hq
  refine (hq.comp hsqrt).congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hsx : 0 < sqrt x := sqrt_pos.mpr hx
  rw [sq_sqrt hx.le, show (-2 : ℝ) + 1 = -1 by ring,
    show (-2 : ℝ) = -(2 : ℝ) by ring, show (-1 : ℝ) = -(1 : ℝ) by ring,
    besselK_neg_left, besselK_neg_left]
  field_simp [hsx.ne', (besselK_pos 1 hsx).ne']

end Real

end
