/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PatlakKellerSegel.MildSolution

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import TauCeti.MeasureTheory.Integral.RieszPotential.FiniteMeasure

/-!
# Symmetrized Heat-Drift Kernel and Joint Flux Continuity for 2D Patlak–Keller–Segel

This module establishes the analytical kernel and continuity estimates underlying Dongyi Wei's
heat-regularization monotonicity inequality for nonnegative mild solutions of the two-dimensional
parabolic–elliptic Patlak–Keller–Segel system on `EuclideanSpace ℝ (Fin 2)`:

1. Hardy–Littlewood–Sobolev $L^{4/3} \to L^4$ chemotactic flux integrability and $L^1$ bounds
   from the planar Riesz potential.
2. Planar Gaussian heat-kernel gradient $L^1$ estimates, odd vanishing, and semigroup derivative
   convolution identities.
3. Wei's symmetrized heat-drift kernel
   $$K_\sigma(u, v) = \frac{\langle p_\sigma(u)\,u - p_\sigma(v)\,v, u - v \rangle}{\|u - v\|^2}$$
   ($u \neq v$), its uniform bound $|K_\sigma(u, v)| \le (2\pi\sigma)^{-1}$, flux
   symmetrization, and Wei's sharp pointwise lower bound.
4. Joint spacetime continuity of the heat-divergence chemotactic flux
   `(\tau, \sigma, x) ↦ heatDivConvolution \sigma (n \tau • chemotacticGrad (n \tau)) x`
   along nonnegative weak-$L^1$ / Kato mild solutions.

## Main definitions

* `PaperLib.PatlakKellerSegel.symmHeatDriftKernel`: Wei's symmetrized planar heat-drift kernel
  $K_\sigma(u, v)$ on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.PatlakKellerSegel.exists_hls_planarDrift_bound`: uniform $L^{4/3} \to L^4$
  Hardy–Littlewood–Sobolev bound on the planar chemotactic flux `f • chemotacticGrad f`.
* `PaperLib.PatlakKellerSegel.integral_norm_fderiv_heatKernel_le`,
  `PaperLib.PatlakKellerSegel.integral_fderiv_heatKernel_apply_eq_zero`,
  `PaperLib.PatlakKellerSegel.integral_heatKernel_mul_fderiv_heatKernel`: planar heat-kernel
  gradient $L^1$ bound, odd vanishing, and semigroup convolution identity.
* `PaperLib.PatlakKellerSegel.abs_symmHeatDriftKernel_le`,
  `PaperLib.PatlakKellerSegel.heatDivConvolution_eq_symmHeatDriftKernel_integral`,
  `PaperLib.PatlakKellerSegel.wei_symmHeatDriftKernel_lower_bound`,
  `PaperLib.PatlakKellerSegel.measurable_symmHeatDriftKernel_sub`: uniform bound, symmetrization
  identity, Wei's pointwise lower bound, and measurability of `symmHeatDriftKernel`.
* `PaperLib.PatlakKellerSegel.continuousOn_heatDivConvolution_joint`: joint continuity of the
  heat-divergence chemotactic flux along nonnegative 2D Patlak–Keller–Segel mild solutions.

## References

* Dongyi Wei, *Global well-posedness and blow-up for the 2-D Patlak–Keller–Segel equation*,
  *J. Funct. Anal.* **274** (2018), no. 2, 388–401, DOI: `10.1016/j.jfa.2017.10.019`.
* Olga A. Ladyženskaja, Vsevolod A. Solonnikov, and Nina N. Ural'ceva,
  *Linear and Quasi-linear Equations of Parabolic Type*, Amer. Math. Soc., 1968,
  DOI: `10.1090/mmono/023`.
* Patrick Maheux, *Upper bounds for the blow-up time of the 2-D parabolic-elliptic
  Patlak-Keller-Segel model of chemotaxis*, arXiv:2306.07076 (2023) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

namespace PaperLib.PatlakKellerSegel

open Filter _root_.MeasureTheory Module _root_.PatlakKellerSegel Real Set Topology TauCeti
open scoped Convolution ENNReal NNReal

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev μ2 : Measure (E2 × E2) := volume.prod volume

/-! ### 1. Hardy–Littlewood–Sobolev $L^{4/3} \to L^4$ Flux Estimates -/

section HLSFlux

open scoped InnerProductSpace

private lemma eNorm_planarDriftKernel_le (u : E2) :
    ‖planarDriftKernel u‖ₑ ≤ ENNReal.ofReal (2 * π)⁻¹ * ‖u‖ₑ⁻¹ := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [← ofReal_norm, norm_planarDriftKernel hu, mul_inv,
      ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)),
      ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr hu), ofReal_norm]

/-- **Hardy–Littlewood–Sobolev planar chemotactic flux bound:** there exists a universal
constant `C ≥ 0` such that for every `f ∈ L^{4/3}(ℝ²)`, the pairwise drift integrand
`(f y * f w) • planarDriftKernel (y - w)` is integrable on `ℝ² × ℝ²` and the `L¹` norm of the
chemotactic flux `f • chemotacticGrad f` is controlled by `C * ‖f‖_{L^{4/3}}²`. -/
theorem exists_hls_planarDrift_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ), MemLp f ((4 : ℝ≥0∞) / 3) volume →
      Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (f p.1 * f p.2) • planarDriftKernel (p.1 - p.2)) (volume.prod volume) ∧
      (Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y • chemotacticGrad f y) →
        ∫ y : EuclideanSpace ℝ (Fin 2), ‖f y • chemotacticGrad f y‖ ≤
          C * (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal ^ 2) := by
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (E := E2) (F := ℝ)
    (volume : Measure E2) one_pos (p := (4 / 3 : ℝ≥0)) (q := (4 : ℝ≥0)) (by norm_num)
    (by rw [hdim]; norm_num)
  refine ⟨(2 * π)⁻¹ * (C₀ : ℝ), by positivity, fun f hf ↦ ?_⟩
  set R : E2 → ℝ≥0∞ := TauCeti.rieszPotential (volume : Measure E2) 1 f
  set L43 : ℝ≥0∞ := eLpNorm f ((4 : ℝ≥0∞) / 3) volume
  have hfm := hf.aestronglyMeasurable; have hfe := hfm.eNorm
  have hkern : AEMeasurable (fun p : E2 × E2 ↦ ‖p.1 - p.2‖ₑ⁻¹ * ‖f p.2‖ₑ) μ2 :=
    ((continuous_eNorm.comp (continuous_fst.sub continuous_snd)).measurable.inv).aemeasurable.mul
      hfe.comp_snd
  have hreq (x : E2) : R x = ∫⁻ y : E2, ‖x - y‖ₑ⁻¹ * ‖f y‖ₑ := by
    rw [show R x = TauCeti.rieszPotential (volume : Measure E2) 1 f x from rfl,
      TauCeti.rieszPotential_def, hdim]; norm_num [ENNReal.rpow_neg_one]
  have hrm : AEMeasurable R volume :=
    (show R = fun x ↦ ∫⁻ y : E2, ‖x - y‖ₑ⁻¹ * ‖f y‖ₑ from funext hreq) ▸
      hkern.lintegral_prod_right'
  have h43 : (((4 / 3 : ℝ≥0) : ℝ≥0∞)) = (4 : ℝ≥0∞) / 3 := by
    rw [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0)]; rfl
  have hlint_prod :
      ∫⁻ p : E2 × E2, ‖p.1 - p.2‖ₑ⁻¹ * (‖f p.1‖ₑ * ‖f p.2‖ₑ) ∂μ2 ≤ (C₀ : ℝ≥0∞) * L43 ^ 2 := by
    rw [show (fun p : E2 × E2 ↦ ‖p.1 - p.2‖ₑ⁻¹ * (‖f p.1‖ₑ * ‖f p.2‖ₑ)) =
        fun p ↦ ‖f p.1‖ₑ * (‖p.1 - p.2‖ₑ⁻¹ * ‖f p.2‖ₑ) from funext fun _ ↦ by ring,
      lintegral_prod (fun p ↦ ‖f p.1‖ₑ * (‖p.1 - p.2‖ₑ⁻¹ * ‖f p.2‖ₑ)) (hfe.comp_fst.mul hkern)]
    have hinner (x : E2) : ∫⁻ y : E2, ‖f x‖ₑ * (‖x - y‖ₑ⁻¹ * ‖f y‖ₑ) = ‖f x‖ₑ * R x := by
      rw [lintegral_const_mul' _ _ eNorm_ne_top, hreq]
    simp_rw [hinner]
    have hlhs : (∫⁻ x : E2, ‖f x‖ₑ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) = L43 := by
      rw [show L43 = eLpNorm f ((4 : ℝ≥0∞) / 3) volume from rfl,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
          (ENNReal.div_ne_top (by norm_num) (by norm_num)) hfm,
        show ((4 : ℝ≥0∞) / 3).toReal = (4 / 3 : ℝ) by rw [← h43, ENNReal.coe_toReal]; norm_num]
    have hrhs : (∫⁻ x : E2, R x ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) =
        eLpNorm R ((4 : ℝ≥0) : ℝ≥0∞) volume := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hrm.aestronglyMeasurable]
      simp
    calc ∫⁻ x : E2, ‖f x‖ₑ * R x
        ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq _ (p := 4 / 3) (q := 4)
          (by rw [Real.holderConjugate_iff]; norm_num) hfe hrm
      _ = L43 * eLpNorm R ((4 : ℝ≥0) : ℝ≥0∞) volume := by rw [hlhs, hrhs]
      _ ≤ L43 * ((C₀ : ℝ≥0∞) * L43) := by gcongr; simpa only [h43] using hC₀ f
      _ = (C₀ : ℝ≥0∞) * L43 ^ 2 := by ring
  have hpair_lint :
      ∫⁻ p : E2 × E2, ‖(f p.1 * f p.2) • planarDriftKernel (p.1 - p.2)‖ₑ ∂μ2 ≤
        ENNReal.ofReal (2 * π)⁻¹ * ((C₀ : ℝ≥0∞) * L43 ^ 2) := by
    calc _ ≤ ∫⁻ p : E2 × E2, ENNReal.ofReal (2 * π)⁻¹ * (‖p.1 - p.2‖ₑ⁻¹ * (‖f p.1‖ₑ * ‖f p.2‖ₑ))
            ∂μ2 := lintegral_mono fun p ↦ by
          rw [eNorm_smul, eNorm_mul]
          exact (mul_le_mul_right (eNorm_planarDriftKernel_le (p.1 - p.2)) _).trans_eq (by ring)
      _ = ENNReal.ofReal (2 * π)⁻¹ *
            ∫⁻ p : E2 × E2, ‖p.1 - p.2‖ₑ⁻¹ * (‖f p.1‖ₑ * ‖f p.2‖ₑ) ∂μ2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have hfin : ENNReal.ofReal (2 * π)⁻¹ * ((C₀ : ℝ≥0∞) * L43 ^ 2) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top hf.eLpNorm_lt_top))
  have hint : Integrable (fun p : E2 × E2 ↦ (f p.1 * f p.2) • planarDriftKernel (p.1 - p.2)) μ2 :=
    ⟨(hfm.comp_fst.mul hfm.comp_snd).smul
      (measurable_planarDriftKernel.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable,
      hpair_lint.trans_lt hfin⟩
  refine ⟨hint, fun hflux ↦ ?_⟩
  have hreal := ENNReal.toReal_mono hfin.ne hpair_lint
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,
    ENNReal.toReal_pow] at hreal
  calc ∫ y : E2, ‖f y • chemotacticGrad f y‖
      ≤ ∫ y : E2, ∫ w : E2, ‖(f y * f w) • planarDriftKernel (y - w)‖ :=
        integral_mono hflux.norm hint.norm.integral_prod_left fun y ↦ by
          rw [chemotacticGrad_def, norm_smul]
          refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (norm_nonneg _)).trans_eq ?_
          rw [← integral_const_mul]; congr 1; ext w; rw [norm_smul, norm_smul, norm_mul, mul_assoc]
    _ = ∫ p : E2 × E2, ‖(f p.1 * f p.2) • planarDriftKernel (p.1 - p.2)‖ ∂μ2 :=
        (integral_prod _ hint.norm).symm
    _ ≤ (2 * π)⁻¹ * (C₀ : ℝ) * L43.toReal ^ 2 := by linarith

end HLSFlux

/-! ### 2. Heat-Kernel Gradient $L^1$ Bound, Odd Vanishing, and Semigroup Derivative -/

section HeatKernelGrad

open scoped InnerProductSpace

private lemma mul_exp_neg_sq_div_four_le_one' (u : ℝ) : u * exp (-(u ^ 2 / 4)) ≤ 1 := by
  by_cases hu : u ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hu (exp_pos _).le).trans zero_le_one
  · push Not at hu; rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
    linarith [sq_nonneg (u - 2), add_one_le_exp (u ^ 2 / 4)]

/-- Continuity of the spatial Fréchet derivative of the planar Gaussian heat kernel
`heatKernel σ` for `σ > 0`. -/
theorem continuous_fderiv_heatKernel_planar {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fderiv ℝ (heatKernel σ : EuclideanSpace ℝ (Fin 2) → ℝ)) := by
  rw [show fderiv ℝ (heatKernel σ : E2 → ℝ) =
      fun w ↦ (-(2 * σ)⁻¹ * heatKernel σ w) • innerSL ℝ w from funext (fderiv_heatKernel hσ)]
  exact (continuous_const.mul (contDiff_heatKernel (k := ⊤) σ).continuous).smul
    (innerSL ℝ).continuous

/-- Explicit formula for the two-dimensional Gaussian heat kernel on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem heatKernel_apply_planar (σ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    heatKernel σ w = (4 * π * σ)⁻¹ * exp (-‖w‖ ^ 2 / (4 * σ)) := by
  have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
  rw [heatKernel_apply, hdim]; norm_num [rpow_neg_one]

/-- **`L¹` gradient bound for the planar heat kernel:** for `σ > 0`, the spatial Fréchet
derivative of `heatKernel σ` is integrable with
`∫ ‖fderiv ℝ (heatKernel σ) w‖ ≤ √2 * σ ^ (-1/2)`. -/
theorem integral_norm_fderiv_heatKernel_le {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖fderiv ℝ (heatKernel σ) w‖) ∧
    ∫ w : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ (heatKernel σ) w‖ ≤ √2 * σ ^ (-(1 / 2 : ℝ)) := by
  have h2σ : 0 < 2 * σ := by positivity
  have hpt (w : E2) : ‖fderiv ℝ (heatKernel σ) w‖ ≤ (σ⁻¹ * √(2 * σ)) * heatKernel (2 * σ) w := by
    rw [norm_fderiv_heatKernel hσ w, heatKernel_apply_planar, heatKernel_apply_planar]
    have hexp : -‖w‖ ^ 2 / (4 * σ) =
        -((‖w‖ / √(2 * σ)) ^ 2 / 4) + (-‖w‖ ^ 2 / (4 * (2 * σ))) := by
      rw [div_pow, sq_sqrt h2σ.le]; ring
    have hrb : ‖w‖ * exp (-((‖w‖ / √(2 * σ)) ^ 2 / 4)) ≤ √(2 * σ) :=
      (show ‖w‖ * exp (-((‖w‖ / √(2 * σ)) ^ 2 / 4)) =
          √(2 * σ) * ((‖w‖ / √(2 * σ)) * exp (-((‖w‖ / √(2 * σ)) ^ 2 / 4))) by field_simp).symm ▸
        (mul_le_mul_of_nonneg_left (mul_exp_neg_sq_div_four_le_one' _) (sqrt_pos.2 h2σ).le).trans_eq
          (mul_one _)
    calc (2 * σ)⁻¹ * ‖w‖ * ((4 * π * σ)⁻¹ * exp (-‖w‖ ^ 2 / (4 * σ)))
        = (σ⁻¹ * (4 * π * (2 * σ))⁻¹) *
            (‖w‖ * exp (-((‖w‖ / √(2 * σ)) ^ 2 / 4))) * exp (-‖w‖ ^ 2 / (4 * (2 * σ))) := by
            rw [hexp, exp_add]; ring
      _ ≤ (σ⁻¹ * (4 * π * (2 * σ))⁻¹) * √(2 * σ) * exp (-‖w‖ ^ 2 / (4 * (2 * σ))) := by gcongr
      _ = _ := by ring
  have hint := (memLp_one_iff_integrable.mp (memLp_fderiv_heatKernel hσ le_rfl)).norm
  refine ⟨hint, (integral_mono hint ((integrable_heatKernel h2σ).const_mul _) hpt).trans_eq ?_⟩
  rw [integral_const_mul, integral_heatKernel h2σ, mul_one, sqrt_mul zero_le_two,
    rpow_neg hσ.le, ← sqrt_eq_rpow]
  have hsq : √σ ≠ 0 := (sqrt_pos.2 hσ).ne'; have hσne : σ ≠ 0 := hσ.ne'
  field_simp; rw [sq_sqrt hσ.le]

/-- Oddness vanishing of the directional integral of the planar heat-kernel gradient:
`∫ w, fderiv ℝ (heatKernel σ) w v = 0` for all `σ > 0` and `v : ℝ²`. -/
theorem integral_fderiv_heatKernel_apply_eq_zero {σ : ℝ} (hσ : 0 < σ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ w : EuclideanSpace ℝ (Fin 2), fderiv ℝ (heatKernel σ) w v = 0 := by
  have hodd (w : E2) : fderiv ℝ (heatKernel σ) (-w) v = -(fderiv ℝ (heatKernel σ) w v) := by
    rw [fderiv_heatKernel_apply hσ, fderiv_heatKernel_apply hσ, heatKernel_neg, inner_neg_left]
    ring
  have heq : ∫ w : E2, fderiv ℝ (heatKernel σ) w v = -(∫ w : E2, fderiv ℝ (heatKernel σ) w v) := by
    calc ∫ w : E2, fderiv ℝ (heatKernel σ) w v
        = ∫ w : E2, fderiv ℝ (heatKernel σ) (-w) v :=
          (integral_neg_eq_self (fun w ↦ fderiv ℝ (heatKernel σ) w v) volume).symm
      _ = ∫ w : E2, -(fderiv ℝ (heatKernel σ) w v) := by simp_rw [hodd]
      _ = -(∫ w : E2, fderiv ℝ (heatKernel σ) w v) := integral_neg _
  linarith

/-- **Heat-semigroup gradient convolution identity:** convolving `heatKernel a` with the
directional derivative `fderiv ℝ (heatKernel b) (· - y) v` yields
`fderiv ℝ (heatKernel (a + b)) (z - y) v`. -/
theorem integral_heatKernel_mul_fderiv_heatKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (z y v : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), heatKernel a (z - x) * fderiv ℝ (heatKernel b) (x - y) v =
      fderiv ℝ (heatKernel (a + b)) (z - y) v := by
  set w₀ : E2 := z - y
  set F : E2 → E2 → ℝ := fun w u ↦ heatKernel a u * heatKernel b (w - u)
  set F' : E2 → E2 → E2 →L[ℝ] ℝ := fun w u ↦ heatKernel a u • fderiv ℝ (heatKernel b) (w - u)
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume :=
    Filter.Eventually.of_forall fun _ ↦ ((contDiff_heatKernel (k := ⊤) a).continuous.mul
      ((contDiff_heatKernel (k := ⊤) b).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable
  have hF_int : Integrable (F w₀) volume :=
    ((integrable_heatKernel ha).norm.mul_const
      ((4 * π * b) ^ (-(Module.finrank ℝ E2 : ℝ) / 2))).mono' hF_meas.self_of_nhds
      (ae_of_all _ fun _ ↦ by
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hb _).le]
        exact mul_le_mul_of_nonneg_left (heatKernel_le hb _) (norm_nonneg _))
  have hF'_meas : AEStronglyMeasurable (F' w₀) volume :=
    ((contDiff_heatKernel (k := ⊤) a).continuous.smul ((continuous_fderiv_heatKernel_planar hb).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂volume, ∀ w ∈ (Set.univ : Set E2),
      ‖F' w u‖ ≤ heatKernel a u * (4 * π * b ^ (3 / 2 : ℝ))⁻¹ := ae_of_all _ fun u w _ ↦ by
    dsimp only [F']; rw [norm_smul, Real.norm_of_nonneg (heatKernel_pos ha u).le]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_heatKernel_le hb (w - u)) (heatKernel_pos ha u).le
  have h_diff : ∀ᵐ u ∂volume, ∀ w ∈ (Set.univ : Set E2),
      HasFDerivAt (fun w' ↦ F w' u) (F' w u) w := ae_of_all _ fun u w _ ↦ by
    have hsub : HasFDerivAt (fun w' : E2 ↦ w' - u) (ContinuousLinearMap.id ℝ E2) w :=
      (hasFDerivAt_id w).sub_const u
    have hd := hasFDerivAt_heatKernel hb (w - u); rw [← hd.fderiv] at hd
    have hcomp : HasFDerivAt (fun w' : E2 ↦ heatKernel b (w' - u))
        ((fderiv ℝ (heatKernel b) (w - u)).comp (ContinuousLinearMap.id ℝ E2)) w := hd.comp w hsub
    simpa only [F, F', ContinuousLinearMap.comp_id] using hcomp.const_mul (heatKernel a u)
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas h_bound ((integrable_heatKernel ha).mul_const _) h_diff
  rw [show (fun w : E2 ↦ ∫ u : E2, F w u) = heatKernel (a + b) from funext fun w ↦ by
    have h1 := congrFun (heatKernel_convolution_heatKernel (E := E2) ha hb) w
    rw [convolution_lsmul] at h1; simpa only [F, smul_eq_mul] using h1] at hfd
  have hF'_int : Integrable (F' w₀) volume :=
    ((integrable_heatKernel ha).mul_const _).mono' hF'_meas (h_bound.mono fun u hu ↦ hu w₀ trivial)
  have heval := congrArg (fun L : E2 →L[ℝ] ℝ ↦ L v) hfd.fderiv
  rw [ContinuousLinearMap.integral_apply hF'_int v] at heval; rw [heval]
  have hsub_int : ∫ x : E2, heatKernel a (z - x) * fderiv ℝ (heatKernel b) (x - y) v =
      ∫ u : E2, heatKernel a u * fderiv ℝ (heatKernel b) (w₀ - u) v := by
    rw [show (fun x : E2 ↦ heatKernel a (z - x) * fderiv ℝ (heatKernel b) (x - y) v) =
        fun x ↦ heatKernel a (z - x) * fderiv ℝ (heatKernel b) (w₀ - (z - x)) v from
          funext fun x ↦ by rw [show w₀ - (z - x) = x - y by dsimp only [w₀]; abel]]
    exact integral_sub_left_eq_self
      (fun u ↦ heatKernel a u * fderiv ℝ (heatKernel b) (w₀ - u) v) volume z
  simpa only [F', smul_apply, smul_eq_mul] using hsub_int

end HeatKernelGrad

/-! ### 3. Symmetrized Kernel, Uniform Bound, Symmetrization, and Wei's Lower Bound -/

section SymmKernel

open scoped InnerProductSpace

/-- **Wei's symmetrized planar heat-drift kernel**
`K_σ(u, v) = ⟪p_σ(u) • u - p_σ(v) • v, u - v⟫ / ‖u - v‖²` for `u ≠ v` and `0` on the diagonal
`u = v`. -/
def symmHeatDriftKernel (σ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if u = v then 0 else ⟪heatKernel σ u • u - heatKernel σ v • v, u - v⟫_ℝ / ‖u - v‖ ^ 2

/-- **Uniform bound for the symmetrized heat-drift kernel:**
`|symmHeatDriftKernel σ u v| ≤ (2 * π * σ)⁻¹` for all `σ > 0` and `u, v : ℝ²`. -/
theorem abs_symmHeatDriftKernel_le {σ : ℝ} (hσ : 0 < σ) (u v : EuclideanSpace ℝ (Fin 2)) :
    |symmHeatDriftKernel σ u v| ≤ (2 * π * σ)⁻¹ := by
  unfold symmHeatDriftKernel; split_ifs with huv
  · rw [abs_zero]; positivity
  · set g : E2 → E2 := fun x ↦ heatKernel σ x • x
    have hdg (x : E2) : HasFDerivAt g (heatKernel σ x • ContinuousLinearMap.id ℝ E2 +
        (fderiv ℝ (heatKernel σ) x).smulRight x) x := by
      have hd := hasFDerivAt_heatKernel hσ x; rw [← hd.fderiv] at hd
      exact hd.smul (hasFDerivAt_id x)
    have hbound (x : E2) : ‖fderiv ℝ g x‖ ≤ (2 * π * σ)⁻¹ := by
      rw [(hdg x).fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        ContinuousLinearMap.id_apply]
      have h1 : ‖heatKernel σ x • w + (fderiv ℝ (heatKernel σ) x w) • x‖ ≤
          ((2 * σ)⁻¹ * ‖x‖ ^ 2 * heatKernel σ x + heatKernel σ x) * ‖w‖ := by
        calc _ ≤ ‖heatKernel σ x • w‖ + ‖(fderiv ℝ (heatKernel σ) x w) • x‖ := norm_add_le _ _
          _ = heatKernel σ x * ‖w‖ + ‖fderiv ℝ (heatKernel σ) x w‖ * ‖x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (heatKernel_pos hσ x).le]
          _ ≤ heatKernel σ x * ‖w‖ + (‖fderiv ℝ (heatKernel σ) x‖ * ‖w‖) * ‖x‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = _ := by rw [norm_fderiv_heatKernel hσ x]; ring
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
      set a : ℝ := ‖x‖ ^ 2 / (4 * σ)
      have hexp : (2 * a + 1) * exp (-a) ≤ 2 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos a)]; linarith [add_one_le_exp a]
      rw [heatKernel_apply_planar]; have hσne : σ ≠ 0 := hσ.ne'; have hπ : π ≠ 0 := pi_ne_zero
      rw [show (2 * σ)⁻¹ * ‖x‖ ^ 2 * ((4 * π * σ)⁻¹ * exp (-‖x‖ ^ 2 / (4 * σ))) +
          (4 * π * σ)⁻¹ * exp (-‖x‖ ^ 2 / (4 * σ)) = (4 * π * σ)⁻¹ * ((2 * a + 1) * exp (-a)) by
        dsimp only [a]; rw [neg_div]; field_simp; ring]
      exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by field_simp; ring)
    have hmvt : ‖g u - g v‖ ≤ (2 * π * σ)⁻¹ * ‖u - v‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (x := v) (y := u)
        (fun x _ ↦ (hdg x).differentiableAt) (fun x _ ↦ hbound x) trivial trivial
    have huv_pos : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    rw [abs_div, abs_of_pos (sq_pos_of_pos huv_pos)]
    calc _ ≤ (‖g u - g v‖ * ‖u - v‖) / ‖u - v‖ ^ 2 := by gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ ((2 * π * σ)⁻¹ * ‖u - v‖ * ‖u - v‖) / ‖u - v‖ ^ 2 := by gcongr
      _ = (2 * π * σ)⁻¹ := by have hne : ‖u - v‖ ≠ 0 := huv_pos.ne'; field_simp

/-- **Symmetrization of the heat-divergence chemotactic flux:** expresses
`heatDivConvolution σ (f • chemotacticGrad f) x` as a double integral against Wei's symmetrized
heat-drift kernel `symmHeatDriftKernel σ (p.1 - x) (p.2 - x)`. -/
theorem heatDivConvolution_eq_symmHeatDriftKernel_integral {σ : ℝ} (hσ : 0 < σ)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hpair : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (f p.1 * f p.2) • planarDriftKernel (p.1 - p.2)) (volume.prod volume))
    (hdrift : ∀ᵐ y ∂volume,
      Integrable fun w : EuclideanSpace ℝ (Fin 2) ↦ f w • planarDriftKernel (y - w))
    (x : EuclideanSpace ℝ (Fin 2)) :
    heatDivConvolution σ (fun y ↦ f y • chemotacticGrad f y) x =
      -(8 * π * σ)⁻¹ * ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        symmHeatDriftKernel σ (p.1 - x) (p.2 - x) * (f p.1 * f p.2) ∂(volume.prod volume) := by
  set K : E2 × E2 → ℝ := fun p ↦
    fderiv ℝ (heatKernel σ) (x - p.1) ((f p.1 * f p.2) • planarDriftKernel (p.1 - p.2))
  have hK_int : Integrable K μ2 :=
    (hpair.norm.const_mul ((4 * π * σ ^ (3 / 2 : ℝ))⁻¹)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable₂
        ((continuous_fderiv_heatKernel_planar hσ).comp
          (continuous_const.sub continuous_fst)).aestronglyMeasurable hpair.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_heatKernel_le hσ (x - p.1)) (norm_nonneg _)))
  have hH_eq_K : heatDivConvolution σ (fun y ↦ f y • chemotacticGrad f y) x = ∫ p, K p ∂μ2 := by
    rw [heatDivConvolution_def, integral_prod _ hK_int]
    refine integral_congr_ae (hdrift.mono fun y hy ↦ ?_)
    have hsmul : Integrable (fun w : E2 ↦ f y • (f w • planarDriftKernel (y - w))) volume :=
      hy.smul (f y)
    have hcomm := (fderiv ℝ (heatKernel σ) (x - y)).integral_comp_comm hsmul
    rw [integral_smul] at hcomm; simpa only [K, chemotacticGrad_def, mul_smul] using hcomm.symm
  have havg : ∀ p : E2 × E2, (K p + (K ∘ Prod.swap) p) / 2 =
      -(8 * π * σ)⁻¹ * (symmHeatDriftKernel σ (p.1 - x) (p.2 - x) * (f p.1 * f p.2)) := by
    rintro ⟨y, w⟩; simp only [K, Function.comp_apply, Prod.swap_prod_mk]
    by_cases hyw : y = w
    · subst hyw; simp [symmHeatDriftKernel]
    · have hne : y - x ≠ w - x := fun h ↦ hyw (sub_left_injective h)
      have hpi : π ≠ 0 := pi_ne_zero; have hσne : σ ≠ 0 := hσ.ne'
      have ht1 : fderiv ℝ (heatKernel σ) (x - y) ((f y * f w) • planarDriftKernel (y - w)) =
          -(4 * π * σ)⁻¹ * (f y * f w) *
            (⟪heatKernel σ (y - x) • (y - x), y - w⟫_ℝ / ‖y - w‖ ^ 2) := by
        rw [fderiv_heatKernel_apply hσ, planarDriftKernel_def, show x - y = -(y - x) by abel,
          heatKernel_neg, inner_neg_left, smul_smul, inner_smul_right, inner_smul_left]
        simp only [conj_trivial]; field_simp; ring
      have ht2 : fderiv ℝ (heatKernel σ) (x - w) ((f w * f y) • planarDriftKernel (w - y)) =
          -(4 * π * σ)⁻¹ * (f y * f w) *
            (-(⟪heatKernel σ (w - x) • (w - x), y - w⟫_ℝ / ‖y - w‖ ^ 2)) := by
        rw [fderiv_heatKernel_apply hσ, planarDriftKernel_def, show x - w = -(w - x) by abel,
          heatKernel_neg, inner_neg_left, smul_smul, inner_smul_right, inner_smul_left,
          show w - y = -(y - w) by abel, norm_neg, inner_neg_right]
        simp only [conj_trivial]; field_simp; ring
      rw [ht1, ht2, symmHeatDriftKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        show (y - x) - (w - x) = y - w by abel, inner_sub_left]; field_simp; ring
  have hsum : ∫ p, K p ∂μ2 = ∫ p, (K p + (K ∘ Prod.swap) p) / 2 ∂μ2 := by
    rw [integral_div, integral_add hK_int hK_int.swap,
      show ∫ p, (K ∘ Prod.swap) p ∂μ2 = ∫ p, K p ∂μ2 from by
        rw [integral_prod _ hK_int.swap, integral_prod_symm _ hK_int]; rfl]; ring
  rw [hH_eq_K, hsum]; simp_rw [havg]; rw [integral_const_mul]

private lemma mul_one_sub_exp_neg_le {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    b * (1 - exp (-a)) ≤ a * (1 - exp (-b)) := by
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · simp
  · have hapos : 0 < a := hbpos.trans_le hba
    have hderiv : ∀ t ∈ interior (Set.Ioi (0 : ℝ)), HasDerivAt (fun x : ℝ ↦ (1 - exp (-x)) / x)
        ((exp (-t) * (t + 1) - 1) / t ^ 2) t := fun t ht ↦ by
      rw [interior_Ioi] at ht
      exact ((((hasDerivAt_id t).neg.exp).const_sub (1 : ℝ)).congr_deriv
        (by simp only [Pi.neg_apply, id_eq]; ring)).div (hasDerivAt_id t) ht.ne'
        |>.congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)
    have hanti : AntitoneOn (fun t : ℝ ↦ (1 - exp (-t)) / t) (Set.Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        ((continuous_const.sub (continuous_exp.comp continuous_neg)).continuousOn.div
          continuousOn_id (fun _ ht ↦ ne_of_gt ht))
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [(hderiv t ht).deriv]
          refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg t)
          have h2 := mul_le_mul_of_nonneg_left (show t + 1 ≤ exp t by linarith [add_one_le_exp t])
            (exp_pos (-t)).le
          rw [← exp_add, neg_add_cancel, exp_zero] at h2; linarith
    have hle := hanti hbpos hapos hba; rw [div_le_div_iff₀ hapos hbpos] at hle; linarith

/-- **Wei's sharp pointwise lower bound on the symmetrized heat-drift kernel**
(D. Wei, *J. Funct. Anal.* **274** (2018), Proposition 3.1, p. 397):
for all `σ > 0` and distinct `u ≠ v` in `ℝ²`,
`(3 / 2) * (heatKernel σ u + heatKernel σ v) - (2 * π * σ)⁻¹ ≤ symmHeatDriftKernel σ u v`. -/
theorem wei_symmHeatDriftKernel_lower_bound {σ : ℝ} (hσ : 0 < σ)
    {u v : EuclideanSpace ℝ (Fin 2)} (huv : u ≠ v) :
    3 / 2 * (heatKernel σ u + heatKernel σ v) - (2 * π * σ)⁻¹ ≤ symmHeatDriftKernel σ u v := by
  set a : ℝ := ‖u‖ ^ 2 / (4 * σ); set b : ℝ := ‖v‖ ^ 2 / (4 * σ)
  have hident (α β : ℝ) : ⟪α • u - β • v, u - v⟫_ℝ / ‖u - v‖ ^ 2 =
      (α + β) / 2 + (α - β) / 2 * ((‖u‖ ^ 2 - ‖v‖ ^ 2) / ‖u - v‖ ^ 2) := by
    have hinner : ⟪α • u - β • v, u - v⟫_ℝ = α * ‖u‖ ^ 2 - (α + β) * ⟪u, v⟫_ℝ + β * ‖v‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_comm v u]; simp only [conj_trivial]; ring
    have hne : ‖u - v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv))
    rw [hinner, div_eq_iff hne, add_mul ((α + β) / 2), mul_assoc, div_mul_cancel₀ _ hne,
      norm_sub_sq_real u v]
    ring
  have hcore (x y : E2) (_ : x ≠ y) (hyx : ‖y‖ ≤ ‖x‖) :
      3 / 2 * (exp (-(‖x‖ ^ 2 / (4 * σ))) + exp (-(‖y‖ ^ 2 / (4 * σ)))) - 2 ≤
        (exp (-(‖x‖ ^ 2 / (4 * σ))) + exp (-(‖y‖ ^ 2 / (4 * σ)))) / 2 +
          (exp (-(‖x‖ ^ 2 / (4 * σ))) - exp (-(‖y‖ ^ 2 / (4 * σ)))) / 2 *
            ((‖x‖ ^ 2 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2) := by
    set ax : ℝ := ‖x‖ ^ 2 / (4 * σ); set ay : ℝ := ‖y‖ ^ 2 / (4 * σ)
    rcases eq_or_lt_of_le hyx with hyeq | hylt
    · rw [show ‖x‖ ^ 2 - ‖y‖ ^ 2 = 0 by rw [hyeq, sub_self], zero_div, mul_zero, add_zero,
        ← show ax = ay by dsimp only [ax, ay]; rw [hyeq]]
      linarith [exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ ax))]
    · have hsub : 0 < ‖x‖ - ‖y‖ := sub_pos.mpr hylt
      have hay_lt : ay < ax := by dsimp only [ax, ay]; gcongr
      have hnum : 0 < ‖x‖ ^ 2 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
      have hdiff : 0 < ax - ay := sub_pos.mpr hay_lt
      have hratio : (‖x‖ ^ 2 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2 ≤ 2 * (ax + ay) / (ax - ay) := by
        have hsne : ‖x‖ - ‖y‖ ≠ 0 := hsub.ne'; have hnne : ‖x‖ ^ 2 - ‖y‖ ^ 2 ≠ 0 := hnum.ne'
        have hσne : σ ≠ 0 := hσ.ne'; have hdne : ax - ay ≠ 0 := hdiff.ne'
        calc (‖x‖ ^ 2 - ‖y‖ ^ 2) / ‖x - y‖ ^ 2
            ≤ (‖x‖ ^ 2 - ‖y‖ ^ 2) / (‖x‖ - ‖y‖) ^ 2 := div_le_div_of_nonneg_left hnum.le
              (sq_pos_of_pos hsub) (pow_le_pow_left₀ hsub.le (norm_sub_norm_le x y) 2)
          _ = (‖x‖ + ‖y‖) ^ 2 / (‖x‖ ^ 2 - ‖y‖ ^ 2) := by field_simp; ring
          _ ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) / (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
              gcongr; nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
          _ = 2 * (ax + ay) / (ax - ay) := by dsimp only [ax, ay] at hdne ⊢; field_simp
      have hmul := mul_le_mul_of_nonpos_left hratio
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (exp_le_exp.mpr (neg_le_neg hay_lt.le)))
          zero_le_two)
      have hkey := mul_one_sub_exp_neg_le (show 0 ≤ ay by positivity) hay_lt.le
      have halg : 3 / 2 * (exp (-ax) + exp (-ay)) - 2 ≤ (exp (-ax) + exp (-ay)) / 2 +
          (exp (-ax) - exp (-ay)) / 2 * (2 * (ax + ay) / (ax - ay)) := by
        rw [← sub_nonneg, show (exp (-ax) + exp (-ay)) / 2 +
            (exp (-ax) - exp (-ay)) / 2 * (2 * (ax + ay) / (ax - ay)) -
            (3 / 2 * (exp (-ax) + exp (-ay)) - 2) =
            2 * (ax * (1 - exp (-ay)) - ay * (1 - exp (-ax))) / (ax - ay) by
          have hdne : ax - ay ≠ 0 := hdiff.ne'; field_simp; ring]
        exact div_nonneg (by linarith) hdiff.le
      exact halg.trans (add_le_add_right hmul _)
  have hscalar : 3 / 2 * (exp (-a) + exp (-b)) - 2 ≤ (exp (-a) + exp (-b)) / 2 +
      (exp (-a) - exp (-b)) / 2 * ((‖u‖ ^ 2 - ‖v‖ ^ 2) / ‖u - v‖ ^ 2) := by
    rcases le_total ‖v‖ ‖u‖ with hvu | huv'
    · exact hcore u v huv hvu
    · have h := hcore v u huv.symm huv'
      have hsymm : (exp (-b) - exp (-a)) / 2 * ((‖v‖ ^ 2 - ‖u‖ ^ 2) / ‖v - u‖ ^ 2) =
          (exp (-a) - exp (-b)) / 2 * ((‖u‖ ^ 2 - ‖v‖ ^ 2) / ‖u - v‖ ^ 2) := by
        rw [norm_sub_rev v u]; ring
      dsimp only [a, b] at hsymm ⊢; linarith
  rw [symmHeatDriftKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h huv),
    heatKernel_apply_planar, heatKernel_apply_planar, neg_div, neg_div]
  have hpull :
      ⟪((4 * π * σ)⁻¹ * exp (-a)) • u - ((4 * π * σ)⁻¹ * exp (-b)) • v, u - v⟫_ℝ / ‖u - v‖ ^ 2 =
        (4 * π * σ)⁻¹ * (⟪exp (-a) • u - exp (-b) • v, u - v⟫_ℝ / ‖u - v‖ ^ 2) := by
    rw [mul_smul, mul_smul, ← smul_sub, inner_smul_left]; simp only [conj_trivial]; ring
  have hlhs : 3 / 2 * ((4 * π * σ)⁻¹ * exp (-a) + (4 * π * σ)⁻¹ * exp (-b)) - (2 * π * σ)⁻¹ =
      (4 * π * σ)⁻¹ * (3 / 2 * (exp (-a) + exp (-b)) - 2) := by
    have hπ : π ≠ 0 := pi_ne_zero; have hσne : σ ≠ 0 := hσ.ne'; field_simp; ring
  rw [hpull, hident (exp (-a)) (exp (-b)), hlhs]
  exact mul_le_mul_of_nonneg_left hscalar (by positivity)

end SymmKernel

/-! ### 4. Diagonal Strip Bound, Weak-$L^1$ Product Continuity, and Joint Continuity -/

section JointContinuity

open scoped InnerProductSpace

private lemma ae_nonneg_mul_prod {f : E2 → ℝ} (hf : 0 ≤ᵐ[volume] f) :
    ∀ᵐ p : E2 × E2 ∂μ2, 0 ≤ f p.1 * f p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf,
    Measure.quasiMeasurePreserving_snd.ae hf] with _ h1 h2
  exact mul_nonneg h1 h2

private lemma integrable_mul_prod_of_bounded {f : E2 → ℝ} (hf : Integrable f) (φ : E2 × E2 → ℝ)
    (hφ_meas : AEStronglyMeasurable φ μ2) (B : ℝ) (hφ_bd : ∀ p : E2 × E2, |φ p| ≤ B) :
    Integrable (fun p : E2 × E2 ↦ φ p * (f p.1 * f p.2)) μ2 := by
  have hprod : Integrable (fun p : E2 × E2 ↦ f p.1 * f p.2) μ2 := hf.mul_prod hf
  refine (hprod.norm.const_mul B).mono' (hφ_meas.mul hprod.aestronglyMeasurable)
    (ae_of_all _ fun p ↦ ?_)
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hφ_bd p) (norm_nonneg _)

private lemma abs_sub_integral_prod_le {f : E2 → ℝ} (hf_int : Integrable f)
    (hf_nn : 0 ≤ᵐ[volume] f) {φ₁ φ₂ : E2 × E2 → ℝ}
    (h1 : Integrable (fun p : E2 × E2 ↦ φ₁ p * (f p.1 * f p.2)) μ2)
    (h2 : Integrable (fun p : E2 × E2 ↦ φ₂ p * (f p.1 * f p.2)) μ2)
    {η : ℝ} (hdiff : ∀ p : E2 × E2, |φ₁ p - φ₂ p| ≤ η) :
    |∫ p, φ₁ p * (f p.1 * f p.2) ∂μ2 - ∫ p, φ₂ p * (f p.1 * f p.2) ∂μ2| ≤
      η * (∫ x : E2, f x) ^ 2 := by
  rw [← integral_sub h1 h2, show (fun p : E2 × E2 ↦
      φ₁ p * (f p.1 * f p.2) - φ₂ p * (f p.1 * f p.2)) =
      fun p ↦ (φ₁ p - φ₂ p) * (f p.1 * f p.2) from funext fun _ ↦ by ring]
  have hle : ∫ p, ‖(φ₁ p - φ₂ p) * (f p.1 * f p.2)‖ ∂μ2 ≤ ∫ p, η * (f p.1 * f p.2) ∂μ2 := by
    refine integral_mono_ae ((h1.sub h2).norm.congr (ae_of_all _ fun _ ↦ by simp [sub_mul]))
      ((hf_int.mul_prod hf_int).const_mul η) ?_
    filter_upwards [ae_nonneg_mul_prod hf_nn] with p hp
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (hdiff p) hp
  exact (abs_integral_le_integral_abs.trans hle).trans_eq
    (by rw [integral_const_mul, integral_prod_mul, sq])

/-- One-step `(4/3, 4)` Hölder estimate on `{‖y - w‖ ≤ r}`. -/
private lemma lintegral_indicator_diag_le {f : E2 → ℝ} (hf : MemLp f ((4 : ℝ≥0∞) / 3) volume)
    (r : ℝ) :
    ∫⁻ p, {p : E2 × E2 | ‖p.1 - p.2‖ ≤ r}.indicator (fun p ↦ ‖f p.1‖ₑ * ‖f p.2‖ₑ) p ∂μ2 ≤
      (∫⁻ y : E2, ‖f y‖ₑ) *
        (eLpNorm f ((4 : ℝ≥0∞) / 3) volume *
          (volume (Metric.closedBall (0 : E2) r)) ^ (1 / 4 : ℝ)) := by
  set D : Set (E2 × E2) := {p : E2 × E2 | ‖p.1 - p.2‖ ≤ r}
  have hD_meas : MeasurableSet D :=
    (isClosed_le (continuous_norm.comp (continuous_fst.sub continuous_snd))
      continuous_const).measurableSet
  have hfm := hf.aestronglyMeasurable.eNorm
  have hL43 : (∫⁻ w : E2, ‖f w‖ₑ ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3 : ℝ)) =
      eLpNorm f ((4 : ℝ≥0∞) / 3) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num)
      (ENNReal.div_ne_top (by norm_num) (by norm_num)) hf.aestronglyMeasurable,
      show ((4 : ℝ≥0∞) / 3).toReal = (4 / 3 : ℝ) by rw [ENNReal.toReal_div]; norm_num]
  have hrew : D.indicator (fun p : E2 × E2 ↦ ‖f p.1‖ₑ * ‖f p.2‖ₑ) =
      fun p ↦ ‖f p.1‖ₑ * (‖f p.2‖ₑ * D.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) := funext fun p ↦ by
    by_cases hp : p ∈ D <;> simp [hp]
  rw [hrew, lintegral_prod (fun p ↦ ‖f p.1‖ₑ * (‖f p.2‖ₑ * D.indicator (fun _ ↦ 1) p))
    (hfm.comp_fst.mul (hfm.comp_snd.mul (measurable_const.indicator hD_meas).aemeasurable))]
  refine (lintegral_mono fun y : E2 ↦ ?_).trans_eq (lintegral_mul_const'' _ hfm)
  dsimp only
  rw [lintegral_const_mul' _ _ eNorm_ne_top]; refine mul_le_mul_right ?_ _
  have hind (w : E2) : D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (y, w) =
      (Metric.closedBall y r).indicator (fun _ ↦ 1) w := by
    have hiff : w ∈ Metric.closedBall y r ↔ ‖y - w‖ ≤ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    by_cases hw : ‖y - w‖ ≤ r
    · rw [Set.indicator_of_mem (show (y, w) ∈ D from hw), Set.indicator_of_mem (hiff.mpr hw)]
    · rw [Set.indicator_of_notMem (show (y, w) ∉ D from hw),
        Set.indicator_of_notMem (mt hiff.mp hw)]
  simp_rw [hind]
  have hvol : ∫⁻ w : E2, ((Metric.closedBall y r).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) ^ (4 : ℝ) =
      volume (Metric.closedBall (0 : E2) r) := by
    rw [show (fun w : E2 ↦ ((Metric.closedBall y r).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) ^ (4 : ℝ)) =
        (Metric.closedBall y r).indicator (fun _ ↦ 1) from funext fun w ↦ by
          by_cases hw : w ∈ Metric.closedBall y r <;> simp [hw],
      lintegral_indicator measurableSet_closedBall, setLIntegral_one,
      Measure.addHaar_closedBall_center volume y r]
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq _ (p := 4 / 3) (q := 4)
    (by rw [Real.holderConjugate_iff]; norm_num) hfm
    (measurable_const.indicator measurableSet_closedBall).aemeasurable).trans_eq
      (by rw [hL43, hvol])

private lemma continuousOn_integral_prod_c0 {T : ℝ} {n : ℝ → E2 → ℝ}
    (hwc : IsWeaklyContinuousL1On T n) (hnn : ∀ t ∈ Set.Ico 0 T, 0 ≤ᵐ[volume] n t)
    {ψ : E2 × E2 → ℝ} (hψ_cont : Continuous ψ)
    (hψ_van : ∀ ε > 0, ∃ R > 0, ∀ y w : E2, R < ‖y‖ ∨ R < ‖w‖ → |ψ (y, w)| ≤ ε) :
    ContinuousOn (fun t ↦ ∫ p, ψ p * (n t p.1 * n t p.2) ∂μ2) (Set.Ico 0 T) := by
  obtain ⟨Bψ, hBψ⟩ : ∃ B : ℝ, ∀ p : E2 × E2, |ψ p| ≤ B := by
    obtain ⟨R₁, _, hR₁⟩ := hψ_van 1 one_pos
    obtain ⟨B₁, hB₁⟩ := ((isCompact_closedBall (0 : E2) R₁).prod
      (isCompact_closedBall (0 : E2) R₁)).exists_bound_of_continuousOn hψ_cont.continuousOn
    refine ⟨max 1 B₁, fun p ↦ ?_⟩
    by_cases hp : p ∈ Metric.closedBall (0 : E2) R₁ ×ˢ Metric.closedBall (0 : E2) R₁
    · exact (hB₁ p hp).trans (le_max_right _ _)
    · simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, not_and_or, not_le] at hp
      exact (hR₁ p.1 p.2 hp).trans (le_max_left _ _)
  set G : (E2 × E2 → ℝ) → ℝ → ℝ := fun φ t ↦ ∫ p, φ p * (n t p.1 * n t p.2) ∂μ2
  intro t₀ ht₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  set M₀ : ℝ := max (∫ x : E2, n t₀ x) 0 + 1; have hM₀_pos : 0 < M₀ := by positivity
  obtain ⟨δ_m, hδ_m_pos, hδ_m⟩ :=
    (Metric.continuousWithinAt_iff.mp (hwc.continuousOn_integral t₀ ht₀)) 1 one_pos
  set η : ℝ := ε / (4 * M₀ ^ 2); have hη_pos : 0 < η := by positivity
  obtain ⟨R, _, hR⟩ := hψ_van η hη_pos; set K : Set E2 := Metric.closedBall (0 : E2) R
  have hK_comp : IsCompact K := isCompact_closedBall (0 : E2) R
  obtain ⟨ρ, hρ_pos, hρ⟩ := (Metric.uniformContinuousOn_iff.mp
    ((hK_comp.prod hK_comp).uniformContinuousOn_of_continuous hψ_cont.continuousOn)) η hη_pos
  obtain ⟨t_cov, ht_cov⟩ := hK_comp.elim_finite_subcover (fun c : K ↦ Metric.ball (c : E2) ρ)
    (fun _ ↦ Metric.isOpen_ball) (fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hρ_pos⟩)
  set L : List K := t_cov.toList; set m : ℕ := L.length
  set c : Fin m → E2 := fun i ↦ (L.get i : E2)
  have hK_sub : K ⊆ ⋃ i : Fin m, Metric.ball (c i) ρ := fun x hx ↦ by
    obtain ⟨c₀, hc₀, hxb⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc₀)
    exact Set.mem_iUnion.mpr ⟨i, hxb⟩
  set A : Fin m → Set E2 := fun i ↦
    (K ∩ Metric.ball (c i) ρ) \ ⋃ (j : Fin m) (_ : j < i), Metric.ball (c j) ρ
  have hA_meas (i : Fin m) : MeasurableSet (A i) := (measurableSet_closedBall.inter
    measurableSet_ball).diff (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_ball)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1.2⟩)
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1.2⟩)
  have hA_cover : ∀ x ∈ K, ∃ i : Fin m, x ∈ A i := fun x hx ↦ by
    classical
    have hex : ∃ k : ℕ, ∃ hk : k < m, x ∈ Metric.ball (c ⟨k, hk⟩) ρ := by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hK_sub hx); exact ⟨i.val, i.isLt, hi⟩
    obtain ⟨hk₀, hball⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, hk₀⟩, ⟨hx, hball⟩, ?_⟩; simp only [Set.mem_iUnion, not_exists]
    exact fun j hj hmemj ↦ Nat.find_min hex (show j.val < Nat.find hex from hj) ⟨j.isLt, hmemj⟩
  set ind : Fin m → E2 → ℝ := fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ))
  set ψ_app : E2 × E2 → ℝ := fun p ↦
    ∑ k : Fin m × Fin m, ψ (c k.1, c k.2) * ind k.1 p.1 * ind k.2 p.2
  have hψ_app_err : ∀ p : E2 × E2, |ψ p - ψ_app p| ≤ η := by
    rintro ⟨y, w⟩; by_cases hmem : y ∈ K ∧ w ∈ K
    · obtain ⟨i₀, hi₀⟩ := hA_cover y hmem.1; obtain ⟨j₀, hj₀⟩ := hA_cover w hmem.2
      rw [show ψ_app (y, w) = ψ (c i₀, c j₀) by
        dsimp only [ψ_app, ind]; rw [Finset.sum_eq_single (i₀, j₀)]
        · simp [Set.indicator_of_mem hi₀, Set.indicator_of_mem hj₀]
        · intro ⟨i, j⟩ _ hne; by_cases hi : i = i₀
          · subst hi; have hj : j ≠ j₀ := fun h ↦ hne (by rw [h])
            simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj hj.symm) hj₀)]
          · simp [Set.indicator_of_notMem (Set.disjoint_left.mp (hA_disj (Ne.symm hi)) hi₀)]
        · intro h; exact absurd (Finset.mem_univ _) h]
      exact (hρ (y, w) hmem (c i₀, c j₀) ⟨(L.get i₀).property, (L.get j₀).property⟩ (by
        rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball.mp hi₀.1.2,
          Metric.mem_ball.mp hj₀.1.2⟩)).le
    · rw [show ψ_app (y, w) = 0 from Finset.sum_eq_zero fun k _ ↦ by
        rcases not_and_or.mp hmem with hy | hw
        · simp [ind, Set.indicator_of_notMem (fun h : y ∈ A k.1 ↦ hy h.1.1)]
        · simp [ind, Set.indicator_of_notMem (fun h : w ∈ A k.2 ↦ hw h.1.1)], sub_zero]
      rcases not_and_or.mp hmem with hy | hw
      · exact hR y w (Or.inl (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy))
      · exact hR y w (Or.inr (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hw))
  have hmeas_app : Measurable ψ_app := Finset.measurable_sum _ fun k _ ↦
    (measurable_const.mul ((measurable_const.indicator (hA_meas k.1)).comp measurable_fst)).mul
      ((measurable_const.indicator (hA_meas k.2)).comp measurable_snd)
  have happ_eq : ∀ t ∈ Set.Ico 0 T, G ψ_app t = ∑ k : Fin m × Fin m,
      ψ (c k.1, c k.2) * (∫ y : E2, n t y * ind k.1 y) * (∫ w : E2, n t w * ind k.2 w) := by
    intro t ht
    have hfac_int (i : Fin m) : Integrable (fun y : E2 ↦ n t y * ind i y) volume := by
      rw [show (fun y : E2 ↦ n t y * ind i y) = (A i).indicator (n t) from funext fun y ↦ by
        by_cases hy : y ∈ A i <;> simp [ind, hy]]; exact (hwc.1 t ht).indicator (hA_meas i)
    set term : Fin m × Fin m → E2 × E2 → ℝ := fun k p ↦
      ψ (c k.1, c k.2) * ((n t p.1 * ind k.1 p.1) * (n t p.2 * ind k.2 p.2))
    have hterm_int (k : Fin m × Fin m) : Integrable (term k) μ2 :=
      ((hfac_int k.1).mul_prod (hfac_int k.2)).const_mul _
    have hsum_int : ∀ s : Finset (Fin m × Fin m), Integrable (fun p ↦ ∑ k ∈ s, term k p) μ2 ∧
        ∫ p, (∑ k ∈ s, term k p) ∂μ2 = ∑ k ∈ s, ∫ p, term k p ∂μ2 := fun s ↦ by
      classical
      refine Finset.induction_on s ⟨by simp, by simp⟩ fun a s' ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hterm_int a).add ih.1, by rw [integral_add (hterm_int a) ih.1, ih.2]⟩
    dsimp only [G]
    rw [show (fun p : E2 × E2 ↦ ψ_app p * (n t p.1 * n t p.2)) = fun p ↦ ∑ k, term k p from
      funext fun p ↦ by
        dsimp only [ψ_app, term]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      (hsum_int Finset.univ).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [term]
    rw [integral_const_mul, integral_prod_mul (fun y ↦ n t y * ind k.1 y)
      (fun w ↦ n t w * ind k.2 w), mul_assoc]
  have happ_cont : ContinuousOn (G ψ_app) (Set.Ico 0 T) := by
    refine ContinuousOn.congr ?_ happ_eq
    have hfac (i : Fin m) : ContinuousOn (fun t ↦ ∫ y : E2, n t y * ind i y) (Set.Ico 0 T) :=
      hwc.2 _ (memLp_top_of_bound (aestronglyMeasurable_const.indicator (hA_meas i)) 1
        (ae_of_all _ fun y ↦ by by_cases hy : y ∈ A i <;> simp [ind, hy]))
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin m × Fin m))
      (by simpa using continuousOn_const) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((continuousOn_const.mul (hfac a.1)).mul (hfac a.2)).add ih
  obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ :=
    (Metric.continuousWithinAt_iff.mp (happ_cont t₀ ht₀)) (ε / 2) (half_pos hε)
  refine ⟨min δ_m δ_a, lt_min hδ_m_pos hδ_a_pos, fun t ht hdist ↦ ?_⟩
  have herr (s : ℝ) (hs : s ∈ Set.Ico 0 T) (hds : dist s t₀ < δ_m) :
      |G ψ s - G ψ_app s| ≤ η * M₀ ^ 2 := by
    have hmass_s : ∫ x : E2, n s x ≤ M₀ := by
      have hd := hδ_m hs hds; rw [Real.dist_eq, abs_lt] at hd
      dsimp only [M₀]; linarith [le_max_left (∫ x : E2, n t₀ x) 0]
    have h1 := integrable_mul_prod_of_bounded (hwc.1 s hs) ψ hψ_cont.aestronglyMeasurable Bψ hBψ
    have h2 := integrable_mul_prod_of_bounded (hwc.1 s hs) ψ_app hmeas_app.aestronglyMeasurable
      (Bψ + η) fun p ↦ by
        linarith [abs_sub_abs_le_abs_sub (ψ_app p) (ψ p), abs_sub_comm (ψ p) (ψ_app p),
          hψ_app_err p, hBψ p]
    have hmass_nn : 0 ≤ ∫ x : E2, n s x := integral_nonneg_of_ae (hnn s hs)
    exact (abs_sub_integral_prod_le (hwc.1 s hs) (hnn s hs) h1 h2 hψ_app_err).trans (by gcongr)
  have he1 := herr t ht (hdist.trans_le (min_le_left _ _))
  have he0 := herr t₀ ht₀ (by simpa using hδ_m_pos)
  have ha := hδ_a ht (hdist.trans_le (min_le_right _ _)); rw [Real.dist_eq] at ha ⊢
  have h2η : 2 * (η * M₀ ^ 2) = ε / 2 := by
    dsimp only [η]; field_simp; ring
  have h1 := abs_sub_le (G ψ t) (G ψ_app t) (G ψ t₀)
  have h2 := abs_sub_le (G ψ_app t) (G ψ_app t₀) (G ψ t₀)
  rw [abs_sub_comm (G ψ_app t₀) (G ψ t₀)] at h2; linarith

private def diagCutoff (δ r : ℝ) : ℝ := min 1 (max 0 (r / δ - 1))

private lemma continuous_diagCutoff (δ : ℝ) : Continuous (diagCutoff δ) :=
  continuous_const.min (continuous_const.max ((continuous_id.div_const δ).sub continuous_const))

private lemma diagCutoff_eq_zero_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ δ) :
    diagCutoff δ r = 0 := by
  simp [diagCutoff, max_eq_left (sub_nonpos.mpr ((div_le_one hδ).mpr hr))]

private lemma diagCutoff_eq_one_of_le {δ r : ℝ} (hδ : 0 < δ) (hr : 2 * δ ≤ r) :
    diagCutoff δ r = 1 := by
  have h1 : 1 ≤ r / δ - 1 := by
    rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hδ]; linarith
  simp [diagCutoff, max_eq_right (zero_le_one.trans h1), min_eq_left h1]

private lemma abs_diagCutoff_le_one (δ r : ℝ) : |diagCutoff δ r| ≤ 1 := by
  rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]; exact min_le_left _ _

private lemma abs_one_sub_diagCutoff_le (δ r : ℝ) : |1 - diagCutoff δ r| ≤ 1 := by
  have h0 : 0 ≤ diagCutoff δ r := le_min zero_le_one (le_max_left _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]; linarith

private lemma continuousOn_cutoff_symmHeatDriftKernel {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn
      (fun q : (ℝ × E2) × (E2 × E2) ↦
        diagCutoff δ ‖q.2.1 - q.2.2‖ * symmHeatDriftKernel q.1.1 (q.2.1 - q.1.2) (q.2.2 - q.1.2))
      ((Set.Ioi 0 ×ˢ Set.univ) ×ˢ Set.univ) := by
  have hhk_cont : ContinuousOn (fun p : ℝ × E2 ↦ heatKernel p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
    refine ContinuousOn.congr ?_ fun p _ ↦ heatKernel_apply_planar p.1 p.2
    refine ((continuous_const.mul continuous_fst).continuousOn.inv₀
        fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E2)) ↦
          mul_ne_zero (by positivity) hp.1.ne').mul
      (continuous_exp.comp_continuousOn <|
        ((continuous_norm.comp continuous_snd).pow 2).neg.continuousOn.div
          (continuous_const.mul continuous_fst).continuousOn
          fun _ (hp : _ ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E2)) ↦
            mul_ne_zero (by positivity) hp.1.ne')
  intro q₀ hq₀; refine ContinuousAt.continuousWithinAt ?_
  by_cases hclose : ‖q₀.2.1 - q₀.2.2‖ < δ
  · have hopen : IsOpen {q : (ℝ × E2) × (E2 × E2) | ‖q.2.1 - q.2.2‖ < δ} :=
      isOpen_lt (continuous_norm.comp ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd))) continuous_const
    have hev : (fun q : (ℝ × E2) × (E2 × E2) ↦
          diagCutoff δ ‖q.2.1 - q.2.2‖ *
            symmHeatDriftKernel q.1.1 (q.2.1 - q.1.2) (q.2.2 - q.1.2)) =ᶠ[𝓝 q₀]
        0 := by
      filter_upwards [hopen.mem_nhds hclose] with q hq; simp [diagCutoff_eq_zero_of_le hδ hq.le]
    exact continuousAt_const.congr hev.symm
  · push Not at hclose
    have hpos : 0 < ‖q₀.2.1 - q₀.2.2‖ := hδ.trans_le hclose
    have hopen : IsOpen {q : (ℝ × E2) × (E2 × E2) | 0 < q.1.1 ∧ 0 < ‖q.2.1 - q.2.2‖} :=
      (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
        (isOpen_lt continuous_const (continuous_norm.comp ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd))))
    have hcont_g (f : (ℝ × E2) × (E2 × E2) → E2) (hf : Continuous f) :
        ContinuousAt (fun q : (ℝ × E2) × (E2 × E2) ↦ heatKernel q.1.1 (f q) • f q) q₀ :=
      (ContinuousAt.comp (g := fun p : ℝ × E2 ↦ heatKernel p.1 p.2)
        (f := fun q : (ℝ × E2) × (E2 × E2) ↦ (q.1.1, f q)) (x := q₀)
        (hhk_cont.continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hq₀.1.1, trivial⟩))
        ((continuous_fst.comp continuous_fst).prodMk hf).continuousAt).smul hf.continuousAt
    have hcut : ContinuousAt (fun q : (ℝ × E2) × (E2 × E2) ↦ diagCutoff δ ‖q.2.1 - q.2.2‖) q₀ :=
      ((continuous_diagCutoff δ).comp (continuous_norm.comp
        ((continuous_fst.comp continuous_snd).sub
          (continuous_snd.comp continuous_snd)))).continuousAt
    have hg1 := hcont_g (fun q ↦ q.2.1 - q.1.2)
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_fst))
    have hg2 := hcont_g (fun q ↦ q.2.2 - q.1.2)
      ((continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst))
    have hdiff : ContinuousAt (fun q : (ℝ × E2) × (E2 × E2) ↦ q.2.1 - q.2.2) q₀ :=
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).continuousAt
    have hden : ContinuousAt (fun q : (ℝ × E2) × (E2 × E2) ↦ ‖q.2.1 - q.2.2‖ ^ 2) q₀ :=
      ((continuous_norm.comp ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd))).pow 2).continuousAt
    refine (hcut.mul (((hg1.sub hg2).inner hdiff).div hden (pow_ne_zero 2 hpos.ne'))).congr ?_
    filter_upwards [hopen.mem_nhds ⟨hq₀.1.1, hpos⟩] with q hq
    have hne : q.2.1 - q.1.2 ≠ q.2.2 - q.1.2 := fun h ↦ by
      have h0 : ‖q.2.1 - q.2.2‖ = 0 := by rw [sub_eq_zero.mpr (sub_left_injective h), norm_zero]
      linarith [hq.2]
    simp only [Pi.mul_apply, Pi.div_apply, Pi.sub_apply, symmHeatDriftKernel,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      show (q.2.1 - q.1.2) - (q.2.2 - q.1.2) = q.2.1 - q.2.2 by abel]

private lemma uniform_vanish_cutoff_symmHeatDriftKernel {δ σ_lo σ_hi : ℝ} (hδ : 0 < δ)
    (hσ_lo : 0 < σ_lo)
    (hσ_le : σ_lo ≤ σ_hi) (x₀ : E2) :
    ∀ ε > 0, ∃ R > 0, ∀ σ ∈ Set.Icc σ_lo σ_hi, ∀ x ∈ Metric.closedBall x₀ 1,
      ∀ y w : E2, R < ‖y‖ ∨ R < ‖w‖ →
        |diagCutoff δ ‖y - w‖ * symmHeatDriftKernel σ (y - x) (w - x)| ≤ ε := by
  have hσ_hi : 0 < σ_hi := hσ_lo.trans_le hσ_le
  set C₁ : ℝ := (4 * π * σ_lo)⁻¹ * (1 + 8 * σ_hi); have hC₁_pos : 0 < C₁ := by positivity
  have hux (σ : ℝ) (hσ : σ ∈ Set.Icc σ_lo σ_hi) (u : E2) :
      heatKernel σ u * ‖u‖ ≤ C₁ / (1 + ‖u‖) := by
    have hσpos : 0 < σ := hσ_lo.trans_le hσ.1
    rw [heatKernel_apply_planar, le_div_iff₀ (by positivity)]
    have hpoly : ‖u‖ * (1 + ‖u‖) ≤ (1 + 8 * σ_hi) * (1 + ‖u‖ ^ 2 / (4 * σ_hi)) := by
      rw [show (1 + 8 * σ_hi) * (1 + ‖u‖ ^ 2 / (4 * σ_hi)) =
          1 + 8 * σ_hi + 2 * ‖u‖ ^ 2 + ‖u‖ ^ 2 / (4 * σ_hi) by field_simp; ring]
      nlinarith [sq_nonneg (‖u‖ - 1 / 2), show (0 : ℝ) ≤ ‖u‖ ^ 2 / (4 * σ_hi) by positivity]
    have hexp_le : exp (-‖u‖ ^ 2 / (4 * σ)) ≤ (1 + ‖u‖ ^ 2 / (4 * σ_hi))⁻¹ := by
      have h1 : exp (-‖u‖ ^ 2 / (4 * σ)) ≤ exp (-‖u‖ ^ 2 / (4 * σ_hi)) := by
        refine exp_le_exp.mpr ?_; rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hσ.2])
      refine h1.trans ?_; rw [neg_div, exp_neg]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (‖u‖ ^ 2 / (4 * σ_hi))])
    have hprod : ‖u‖ * (1 + ‖u‖) * exp (-‖u‖ ^ 2 / (4 * σ)) ≤ 1 + 8 * σ_hi :=
      (mul_le_mul hpoly hexp_le (exp_pos _).le (by positivity)).trans_eq
        (by rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one])
    calc (4 * π * σ)⁻¹ * exp (-‖u‖ ^ 2 / (4 * σ)) * ‖u‖ * (1 + ‖u‖)
        = (4 * π * σ)⁻¹ * (‖u‖ * (1 + ‖u‖) * exp (-‖u‖ ^ 2 / (4 * σ))) := by ring
      _ ≤ (4 * π * σ_lo)⁻¹ * (1 + 8 * σ_hi) :=
          mul_le_mul (by gcongr; exact hσ.1) hprod (by positivity) (by positivity)
  intro ε hε
  set R₁ : ℝ := 4 * C₁ / ε; set R₂ : ℝ := 2 * (‖x₀‖ + 1 + 2 * C₁ / (δ * ε))
  set R : ℝ := max (max R₁ R₂) (2 * (‖x₀‖ + 2))
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : 0 < 2 * (‖x₀‖ + 2)) (le_max_right _ _)
  refine ⟨R, hR_pos, fun σ hσ x hx y w hout ↦ ?_⟩
  by_cases hclose : ‖y - w‖ ≤ δ
  · rw [diagCutoff_eq_zero_of_le hδ hclose, zero_mul, abs_zero]; exact hε.le
  · push Not at hclose
    have hne : y - x ≠ w - x := fun h ↦ by
      have h0 : ‖y - w‖ = 0 := by rw [sub_eq_zero.mpr (sub_left_injective h), norm_zero]
      linarith
    have hnorm_symm : |diagCutoff δ ‖y - w‖ * symmHeatDriftKernel σ (y - x) (w - x)| ≤
        (heatKernel σ (y - x) * ‖y - x‖ + heatKernel σ (w - x) * ‖w - x‖) / ‖y - w‖ := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_right (abs_diagCutoff_le_one δ _) (abs_nonneg _)).trans ?_
      rw [one_mul, symmHeatDriftKernel, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        show (y - x) - (w - x) = y - w by abel, abs_div,
        abs_of_pos (sq_pos_of_pos (hδ.trans hclose))]
      have hcs : |⟪heatKernel σ (y - x) • (y - x) - heatKernel σ (w - x) • (w - x), y - w⟫_ℝ| ≤
          (heatKernel σ (y - x) * ‖y - x‖ + heatKernel σ (w - x) * ‖w - x‖) * ‖y - w‖ := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (heatKernel_pos (hσ_lo.trans_le hσ.1) _).le,
          Real.norm_of_nonneg (heatKernel_pos (hσ_lo.trans_le hσ.1) _).le]
      calc _ ≤ (heatKernel σ (y - x) * ‖y - x‖ + heatKernel σ (w - x) * ‖w - x‖) * ‖y - w‖ /
              ‖y - w‖ ^ 2 := by gcongr
        _ = _ := by have hne' : ‖y - w‖ ≠ 0 := (hδ.trans hclose).ne'; field_simp
    refine hnorm_symm.trans ?_
    have hx_le : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have hd : ‖x - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa [sub_add_cancel] using norm_add_le (x - x₀) x₀
      linarith
    have hboth (a b : E2) (ha : R < ‖a‖) (hab : δ < ‖a - b‖) :
        (heatKernel σ (a - x) * ‖a - x‖ + heatKernel σ (b - x) * ‖b - x‖) / ‖a - b‖ ≤ ε := by
      by_cases hb : ‖b‖ ≤ R / 2
      · have hba := (hux σ hσ (a - x)).trans
          (div_le_self hC₁_pos.le (by linarith [norm_nonneg (a - x)]))
        have hbb := (hux σ hσ (b - x)).trans
          (div_le_self hC₁_pos.le (by linarith [norm_nonneg (b - x)]))
        calc _ ≤ (C₁ + C₁) / (R / 2) := div_le_div₀ (by positivity) (add_le_add hba hbb)
                (by positivity) (by linarith [norm_sub_norm_le a b])
          _ = 4 * C₁ / R := by ring
          _ ≤ 4 * C₁ / R₁ := div_le_div_of_nonneg_left (by positivity) (by positivity)
                ((le_max_left R₁ R₂).trans (le_max_left _ _))
          _ = ε := by dsimp only [R₁]; field_simp
      · push Not at hb
        set M1 : ℝ := 1 + (R / 2 - (‖x₀‖ + 1))
        have hM1_pos : 0 < M1 := by
          have hR3 : 2 * (‖x₀‖ + 2) ≤ R := le_max_right _ _; dsimp only [M1]; linarith
        have hM1_ge : 2 * C₁ / (δ * ε) ≤ M1 := by
          have hR2 : R₂ ≤ R := (le_max_right R₁ R₂).trans (le_max_left _ _)
          dsimp only [R₂, M1] at hR2 ⊢; linarith
        have hda := (hux σ hσ (a - x)).trans (div_le_div_of_nonneg_left hC₁_pos.le hM1_pos
          (by dsimp only [M1]; linarith [norm_sub_norm_le a x]))
        have hdb := (hux σ hσ (b - x)).trans (div_le_div_of_nonneg_left hC₁_pos.le hM1_pos
          (by dsimp only [M1]; linarith [norm_sub_norm_le b x]))
        have hnum_le : heatKernel σ (a - x) * ‖a - x‖ + heatKernel σ (b - x) * ‖b - x‖ ≤ δ * ε := by
          calc _ ≤ C₁ / M1 + C₁ / M1 := add_le_add hda hdb
            _ = (2 * C₁) / M1 := by ring
            _ ≤ (2 * C₁) / (2 * C₁ / (δ * ε)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hM1_ge
            _ = δ * ε := by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (by positivity)]
        exact (div_le_div₀ (by positivity) hnum_le hδ hab.le).trans_eq (by field_simp)
    rcases hout with hy | hw
    · exact hboth y w hy hclose
    · rw [add_comm, norm_sub_rev y w]; exact hboth w y hw (by rwa [norm_sub_rev])

/-- Joint measurability of the shifted symmetrized heat-drift kernel
`(y, w) ↦ symmHeatDriftKernel σ (y - x) (w - x)` on `ℝ² × ℝ²`. -/
theorem measurable_symmHeatDriftKernel_sub {σ : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      symmHeatDriftKernel σ (p.1 - x) (p.2 - x)) := by
  unfold symmHeatDriftKernel
  refine Measurable.ite (isClosed_eq (continuous_fst.sub continuous_const)
    (continuous_snd.sub continuous_const)).measurableSet measurable_const ?_
  have hhk : Continuous (fun u : E2 ↦ heatKernel σ u • u) :=
    (contDiff_heatKernel (k := ⊤) σ).continuous.smul continuous_id
  exact ((((hhk.comp (continuous_fst.sub continuous_const)).sub
    (hhk.comp (continuous_snd.sub continuous_const))).inner
    ((continuous_fst.sub continuous_const).sub
      (continuous_snd.sub continuous_const))).measurable).div
    (((continuous_norm.comp ((continuous_fst.sub continuous_const).sub
      (continuous_snd.sub continuous_const))).pow 2).measurable)

private lemma integrable_cutoff_symmHeatDriftKernel {σ δ : ℝ} (hσ : 0 < σ) {f : E2 → ℝ}
    (hf : Integrable f) (x : E2) :
    Integrable (fun p : E2 × E2 ↦
      (diagCutoff δ ‖p.1 - p.2‖ * symmHeatDriftKernel σ (p.1 - x) (p.2 - x)) *
        (f p.1 * f p.2)) μ2 :=
  integrable_mul_prod_of_bounded hf
    (fun p : E2 × E2 ↦ diagCutoff δ ‖p.1 - p.2‖ * symmHeatDriftKernel σ (p.1 - x) (p.2 - x))
    (((continuous_diagCutoff δ).comp (continuous_norm.comp
      (continuous_fst.sub continuous_snd))).measurable.mul
        (measurable_symmHeatDriftKernel_sub x)).aestronglyMeasurable (2 * π * σ)⁻¹ fun _ ↦ by
      rw [abs_mul]
      exact (mul_le_mul (abs_diagCutoff_le_one δ _) (abs_symmHeatDriftKernel_le hσ _ _)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma abs_symmHeatDriftKernel_cutoff_err_le {σ σ_lo δ : ℝ} (hσ_lo : 0 < σ_lo)
    (hσ_ge : σ_lo ≤ σ)
    (hδ : 0 < δ) {f : E2 → ℝ} (hf_int : Integrable f) (hf_nn : 0 ≤ᵐ[volume] f)
    (hf_mem : MemLp f ((4 : ℝ≥0∞) / 3) volume) (x : E2) :
    |∫ p, symmHeatDriftKernel σ (p.1 - x) (p.2 - x) * (f p.1 * f p.2) ∂μ2 -
      ∫ p, (diagCutoff δ ‖p.1 - p.2‖ * symmHeatDriftKernel σ (p.1 - x) (p.2 - x)) *
        (f p.1 * f p.2) ∂μ2| ≤
      (2 * π * σ_lo)⁻¹ * ((∫ y : E2, f y) * (eLpNorm f ((4 : ℝ≥0∞) / 3) volume).toReal *
        ((volume (Metric.ball (0 : E2) 1)).toReal ^ (1 / 4 : ℝ) * √(2 * δ))) := by
  have hσ : 0 < σ := hσ_lo.trans_le hσ_ge
  have hInt1 := integrable_mul_prod_of_bounded hf_int
    (fun p : E2 × E2 ↦ symmHeatDriftKernel σ (p.1 - x) (p.2 - x))
    (measurable_symmHeatDriftKernel_sub x).aestronglyMeasurable (2 * π * σ)⁻¹
    (fun p ↦ abs_symmHeatDriftKernel_le hσ _ _)
  have hInt2 := integrable_cutoff_symmHeatDriftKernel (δ := δ) hσ hf_int x
  rw [← integral_sub hInt1 hInt2]
  have hsub_eq : (fun p : E2 × E2 ↦ symmHeatDriftKernel σ (p.1 - x) (p.2 - x) * (f p.1 * f p.2) -
        diagCutoff δ ‖p.1 - p.2‖ * symmHeatDriftKernel σ (p.1 - x) (p.2 - x) * (f p.1 * f p.2)) =
      fun p ↦ (1 - diagCutoff δ ‖p.1 - p.2‖) * symmHeatDriftKernel σ (p.1 - x) (p.2 - x) *
        (f p.1 * f p.2) := funext fun _ ↦ by ring
  rw [hsub_eq]
  have hInt_diff : Integrable (fun p : E2 × E2 ↦ (1 - diagCutoff δ ‖p.1 - p.2‖) *
      symmHeatDriftKernel σ (p.1 - x) (p.2 - x) * (f p.1 * f p.2)) μ2 := hsub_eq ▸ hInt1.sub hInt2
  have hdiag_le : ∫⁻ p, ‖(1 - diagCutoff δ ‖p.1 - p.2‖) *
      symmHeatDriftKernel σ (p.1 - x) (p.2 - x) *
        (f p.1 * f p.2)‖ₑ ∂μ2 ≤ ENNReal.ofReal (2 * π * σ_lo)⁻¹ * ((∫⁻ y : E2, ‖f y‖ₑ) *
      (eLpNorm f ((4 : ℝ≥0∞) / 3) volume * (volume (Metric.closedBall (0 : E2) (2 * δ))) ^
        (1 / 4 : ℝ))) := by
    calc _ ≤ ∫⁻ p, ENNReal.ofReal (2 * π * σ_lo)⁻¹ *
            {p : E2 × E2 | ‖p.1 - p.2‖ ≤ 2 * δ}.indicator (fun p ↦ ‖f p.1‖ₑ * ‖f p.2‖ₑ) p ∂μ2 :=
          lintegral_mono fun p ↦ by
            by_cases hp : ‖p.1 - p.2‖ ≤ 2 * δ
            · rw [Set.indicator_of_mem (show p ∈ {p : E2 × E2 | ‖p.1 - p.2‖ ≤ 2 * δ} from hp),
                eNorm_mul, eNorm_mul, eNorm_mul]
              refine mul_le_mul_left ?_ _
              rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_; rw [Real.norm_eq_abs, Real.norm_eq_abs]
              calc |1 - diagCutoff δ ‖p.1 - p.2‖| * |symmHeatDriftKernel σ (p.1 - x) (p.2 - x)|
                  ≤ 1 * (2 * π * σ)⁻¹ := mul_le_mul (abs_one_sub_diagCutoff_le δ _)
                    (abs_symmHeatDriftKernel_le hσ _ _) (abs_nonneg _) zero_le_one
                _ = (2 * π * σ)⁻¹ := one_mul _
                _ ≤ (2 * π * σ_lo)⁻¹ := by gcongr
            · push Not at hp
              rw [diagCutoff_eq_one_of_le hδ hp.le, sub_self, zero_mul, zero_mul, eNorm_zero]
              exact bot_le
      _ = ENNReal.ofReal (2 * π * σ_lo)⁻¹ *
            ∫⁻ p, {p : E2 × E2 | ‖p.1 - p.2‖ ≤ 2 * δ}.indicator
              (fun p ↦ ‖f p.1‖ₑ * ‖f p.2‖ₑ) p ∂μ2 := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact lintegral_indicator_diag_le hf_mem (2 * δ)
  have hvol_eq : volume (Metric.closedBall (0 : E2) (2 * δ)) =
      ENNReal.ofReal ((2 * δ) ^ 2) * volume (Metric.ball (0 : E2) 1) := by
    have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
    simpa [hdim] using Measure.addHaar_closedBall (volume : Measure E2) (0 : E2)
      (r := 2 * δ) (by positivity)
  have hrhs_ne : ENNReal.ofReal (2 * π * σ_lo)⁻¹ * ((∫⁻ y : E2, ‖f y‖ₑ) *
      (eLpNorm f ((4 : ℝ≥0∞) / 3) volume * (volume (Metric.closedBall (0 : E2) (2 * δ))) ^
        (1 / 4 : ℝ))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top <| ENNReal.mul_ne_top hf_int.2.ne <|
      ENNReal.mul_ne_top hf_mem.eLpNorm_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne).ne
  have hreal := ENNReal.toReal_mono hrhs_ne hdiag_le
  have hnorm_f : ∫ y : E2, ‖f y‖ = ∫ y : E2, f y :=
    integral_congr_ae (hf_nn.mono fun _ hy ↦ Real.norm_of_nonneg hy)
  have h2δ_pow : ((2 * δ) ^ 2) ^ (1 / 4 : ℝ) = √(2 * δ) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity : (0 : ℝ) ≤ 2 * δ), sqrt_eq_rpow]; norm_num
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hInt_diff,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf_int, hnorm_f,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hf_nn), ← ENNReal.toReal_rpow, hvol_eq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.mul_rpow (sq_nonneg _) ENNReal.toReal_nonneg, h2δ_pow] at hreal
  exact abs_integral_le_integral_abs.trans (hreal.trans_eq (by ring))

private lemma exists_unif_cutoff_symmHeatDriftKernel_le {δ σ₀ : ℝ} (hδ : 0 < δ)
    (hσ₀ : 0 < σ₀) (x₀ : E2)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > 0, ∀ σ ∈ Set.Icc (σ₀ / 2) (2 * σ₀), ∀ x ∈ Metric.closedBall x₀ 1,
      dist (σ, x) (σ₀, x₀) < ρ → ∀ p : E2 × E2,
        |diagCutoff δ ‖p.1 - p.2‖ * symmHeatDriftKernel σ (p.1 - x) (p.2 - x) -
          diagCutoff δ ‖p.1 - p.2‖ * symmHeatDriftKernel σ₀ (p.1 - x₀) (p.2 - x₀)| ≤ η := by
  have hσ_lo : 0 < σ₀ / 2 := half_pos hσ₀
  obtain ⟨R, _, hR⟩ := uniform_vanish_cutoff_symmHeatDriftKernel hδ hσ_lo
    (σ_hi := 2 * σ₀) (by linarith)
    x₀ (η / 2) (half_pos hη)
  set K_par : Set (ℝ × E2) := Set.Icc (σ₀ / 2) (2 * σ₀) ×ˢ Metric.closedBall x₀ 1
  set K_sp : Set (E2 × E2) := Metric.closedBall (0 : E2) R ×ˢ Metric.closedBall (0 : E2) R
  have hsub : K_par ×ˢ K_sp ⊆ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ×ˢ Set.univ := fun _ hq ↦
    ⟨⟨hσ_lo.trans_le hq.1.1.1, trivial⟩, trivial⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := (Metric.uniformContinuousOn_iff.mp <|
    ((isCompact_Icc.prod (isCompact_closedBall x₀ 1)).prod
      ((isCompact_closedBall (0 : E2) R).prod (isCompact_closedBall (0 : E2) R))
    ).uniformContinuousOn_of_continuous
      ((continuousOn_cutoff_symmHeatDriftKernel hδ).mono hsub)) η hη
  refine ⟨ρ, hρ_pos, fun σ hσ x hx hdist p ↦ ?_⟩
  by_cases hp : p ∈ K_sp
  · have hres := hρ ((σ, x), p) ⟨⟨hσ, hx⟩, hp⟩
      ((σ₀, x₀), p) ⟨⟨⟨by linarith, by linarith⟩, Metric.mem_closedBall_self zero_le_one⟩, hp⟩
      (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist)
    rw [Real.dist_eq] at hres; exact hres.le
  · simp only [K_sp, Set.mem_prod, Metric.mem_closedBall, dist_zero_right, not_and_or, not_le] at hp
    exact (abs_sub _ _).trans (by
      linarith [hR σ hσ x hx p.1 p.2 hp,
        hR σ₀ ⟨by linarith, by linarith⟩ x₀ (Metric.mem_closedBall_self zero_le_one) p.1 p.2 hp])

/-- **Joint continuity of the heat-divergence chemotactic flux:** for any nonnegative 2D
Patlak–Keller–Segel mild solution `n` on `[0, T)`, the map
`(τ, σ, x) ↦ heatDivConvolution σ (n τ • chemotacticGrad (n τ)) x` is jointly continuous on
`(0, T) × (0, ∞) × ℝ²`. -/
theorem continuousOn_heatDivConvolution_joint {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ℝ}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hsol : IsNonnegTwoDPKSMildSolutionOn n₀ T n) :
    ContinuousOn
      (fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) ↦
        heatDivConvolution q.1.2 (fun y ↦ n q.1.1 y • chemotacticGrad (n q.1.1) y) q.2)
      ((Set.Ioo 0 T ×ˢ Set.Ioi 0) ×ˢ Set.univ) := by
  obtain ⟨_, _, hC_hls⟩ := exists_hls_planarDrift_bound
  rcases hsol with ⟨⟨_, hwc, _, hmem, ⟨C₀, _, hC₀⟩, hflux, _⟩, hnn⟩
  have hopen : IsOpen ((Set.Ioo (0 : ℝ) T ×ˢ Set.Ioi (0 : ℝ)) ×ˢ (Set.univ : Set E2)) :=
    (isOpen_Ioo.prod isOpen_Ioi).prod isOpen_univ
  intro q₀ hq₀; refine ContinuousAt.continuousWithinAt ?_
  rcases q₀ with ⟨⟨τ₀, σ₀⟩, x₀⟩
  have hτ₀_pos : 0 < τ₀ := hq₀.1.1.1; have hτ₀_lt : τ₀ < T := hq₀.1.1.2
  have hσ₀_pos : 0 < σ₀ := hq₀.1.2
  set I : (ℝ × ℝ) × E2 → ℝ := fun q ↦
    ∫ p, symmHeatDriftKernel q.1.2 (p.1 - q.2) (p.2 - q.2) * (n q.1.1 p.1 * n q.1.1 p.2) ∂μ2
  have hH_ev : (fun q : (ℝ × ℝ) × E2 ↦
        heatDivConvolution q.1.2 (fun y ↦ n q.1.1 y • chemotacticGrad (n q.1.1) y) q.2) =ᶠ[
          𝓝 ((τ₀, σ₀), x₀)] fun q ↦ -(8 * π * q.1.2)⁻¹ * I q := by
    have hmem_nhds : ((Set.Ioo 0 T ×ˢ Set.Ioi 0) ×ˢ (Set.univ : Set E2)) ∈ 𝓝 ((τ₀, σ₀), x₀) :=
      hopen.mem_nhds (x := ((τ₀, σ₀), x₀)) hq₀
    filter_upwards [hmem_nhds] with q hq
    exact heatDivConvolution_eq_symmHeatDriftKernel_integral hq.1.2
      (hC_hls (n q.1.1) (hmem q.1.1 hq.1.1)).1 (hflux q.1.1 hq.1.1).1 q.2
  have hpref : ContinuousAt (fun q : (ℝ × ℝ) × E2 ↦ -(8 * π * q.1.2)⁻¹) ((τ₀, σ₀), x₀) := by
    have hmul : ContinuousAt (fun q : (ℝ × ℝ) × E2 ↦ 8 * π * q.1.2) ((τ₀, σ₀), x₀) :=
      (continuous_const.mul (continuous_snd.comp continuous_fst)).continuousAt
    exact (hmul.inv₀ (by positivity)).neg
  suffices hI_cont : ContinuousAt I ((τ₀, σ₀), x₀) by exact (hpref.mul hI_cont).congr hH_ev.symm
  set a : ℝ := τ₀ / 2; set b : ℝ := (τ₀ + T) / 2
  have ha_pos : 0 < a := by positivity
  have hb_lt_T : b < T := by dsimp only [b]; linarith
  have hIcc_sub : Set.Icc a b ⊆ Set.Ico 0 T := fun _ hτ ↦
    ⟨ha_pos.le.trans hτ.1, hτ.2.trans_lt hb_lt_T⟩
  obtain ⟨M_bd, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hwc.continuousOn_integral.mono hIcc_sub)
  set M : ℝ := max M_bd 0 + 1; have hM_pos : 0 < M := by positivity
  have hmass_le (τ : ℝ) (hτ : τ ∈ Set.Icc a b) : ∫ x : E2, n τ x ≤ M := by
    have h1 := hM_bd τ hτ; rw [Real.norm_eq_abs] at h1
    dsimp only [M]; linarith [le_abs_self (∫ x : E2, n τ x), le_max_left M_bd 0]
  set L : ℝ := C₀ * a ^ (-(1 / 4 : ℝ))
  have hLp_le (τ : ℝ) (hτ : τ ∈ Set.Icc a b) :
      (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal ≤ L := by
    have h2 := (mul_le_mul_of_nonneg_right (rpow_le_rpow ha_pos.le hτ.1 (by norm_num))
      ENNReal.toReal_nonneg).trans (hC₀ τ ⟨ha_pos.trans_le hτ.1, hτ.2.trans_lt hb_lt_T⟩)
    calc (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal
        = a ^ (-(1 / 4 : ℝ)) * (a ^ (1 / 4 : ℝ) *
            (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal) := by
          rw [← mul_assoc, ← rpow_add ha_pos]; norm_num
      _ ≤ a ^ (-(1 / 4 : ℝ)) * C₀ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = L := mul_comm _ _
  have hV_open : IsOpen ((Set.Ioo a b ×ˢ Set.Ioo (σ₀ / 2) (2 * σ₀)) ×ˢ Metric.ball x₀ 1) :=
    (isOpen_Ioo.prod isOpen_Ioo).prod Metric.isOpen_ball
  have hq₀_V : ((τ₀, σ₀), x₀) ∈ (Set.Ioo a b ×ˢ Set.Ioo (σ₀ / 2) (2 * σ₀)) ×ˢ Metric.ball x₀ 1 :=
    ⟨⟨⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩, ⟨by linarith, by linarith⟩⟩,
      Metric.mem_ball_self one_pos⟩
  rw [Metric.continuousAt_iff]; intro ε hε
  set c_v : ℝ := (volume (Metric.ball (0 : E2) 1)).toReal ^ (1 / 4 : ℝ)
  set C_d : ℝ := (2 * π * (σ₀ / 2))⁻¹ * (M * L * c_v) + 1
  have hC_d_pos : 0 < C_d := by positivity
  set δ : ℝ := (ε / (4 * C_d)) ^ 2 / 2; have hδ_pos : 0 < δ := by positivity
  have hsqrt_2δ : √(2 * δ) = ε / (4 * C_d) := by
    dsimp only [δ]; rw [mul_div_cancel₀ _ two_ne_zero, sqrt_sq (by positivity)]
  set ψ : ℝ → E2 → E2 × E2 → ℝ := fun σ x p ↦
    diagCutoff δ ‖p.1 - p.2‖ * symmHeatDriftKernel σ (p.1 - x) (p.2 - x)
  have hI_err : ∀ q ∈ (Set.Ioo a b ×ˢ Set.Ioo (σ₀ / 2) (2 * σ₀)) ×ˢ Metric.ball x₀ 1,
      |I q - ∫ p, ψ q.1.2 q.2 p * (n q.1.1 p.1 * n q.1.1 p.2) ∂μ2| < ε / 4 := by
    rintro ⟨⟨τ, σ⟩, x⟩ hq
    have hτ_Icc : τ ∈ Set.Icc a b := ⟨hq.1.1.1.le, hq.1.1.2.le⟩
    have h1 := abs_symmHeatDriftKernel_cutoff_err_le (half_pos hσ₀_pos) hq.1.2.1.le hδ_pos
      (hwc.1 τ (hIcc_sub hτ_Icc)) (hnn τ (hIcc_sub hτ_Icc))
      (hmem τ ⟨ha_pos.trans hq.1.1.1, hq.1.1.2.trans hb_lt_T⟩) x
    have hml : (∫ y : E2, n τ y) * (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal ≤ M * L :=
      mul_le_mul (hmass_le τ hτ_Icc) (hLp_le τ hτ_Icc) ENNReal.toReal_nonneg hM_pos.le
    have hcoef_lt : (2 * π * (σ₀ / 2))⁻¹ * ((∫ y : E2, n τ y) *
        (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal * c_v) < C_d := by
      have hle : (2 * π * (σ₀ / 2))⁻¹ * ((∫ y : E2, n τ y) *
          (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal * c_v) ≤
          (2 * π * (σ₀ / 2))⁻¹ * (M * L * c_v) := by gcongr
      dsimp only [C_d]; linarith
    have h2 : (2 * π * (σ₀ / 2))⁻¹ * ((∫ y : E2, n τ y) *
        (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal * (c_v * √(2 * δ))) < C_d * √(2 * δ) := by
      rw [show (2 * π * (σ₀ / 2))⁻¹ * ((∫ y : E2, n τ y) *
          (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal * (c_v * √(2 * δ))) =
        (2 * π * (σ₀ / 2))⁻¹ * ((∫ y : E2, n τ y) *
          (eLpNorm (n τ) ((4 : ℝ≥0∞) / 3) volume).toReal * c_v) * √(2 * δ) by ring]
      exact mul_lt_mul_of_pos_right hcoef_lt (sqrt_pos.2 (by positivity))
    have h3 : C_d * √(2 * δ) = ε / 4 := by
      rw [hsqrt_2δ]; have hne : C_d ≠ 0 := hC_d_pos.ne'; field_simp
    exact h1.trans_lt (by linarith)
  set η_u : ℝ := ε / (4 * M ^ 2)
  obtain ⟨ρ_u, hρ_u_pos, hunif_ψ⟩ := exists_unif_cutoff_symmHeatDriftKernel_le hδ_pos hσ₀_pos x₀
    (show 0 < η_u by positivity)
  have hψ₀_cont : Continuous (ψ σ₀ x₀) := continuous_iff_continuousAt.mpr fun p ↦ by
    have hmem_p : ((Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E2)) ×ˢ (Set.univ : Set (E2 × E2))) ∈
        𝓝 ((σ₀, x₀), p) :=
      ((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ).mem_nhds ⟨⟨hσ₀_pos, trivial⟩, trivial⟩
    exact ((continuousOn_cutoff_symmHeatDriftKernel hδ_pos).continuousAt hmem_p).comp
      (f := fun p' : E2 × E2 ↦ ((σ₀, x₀), p')) (continuous_const.prodMk continuous_id).continuousAt
  have hψ₀_van : ∀ ε' > 0, ∃ R > 0, ∀ y w : E2, R < ‖y‖ ∨ R < ‖w‖ → |ψ σ₀ x₀ (y, w)| ≤ ε' := by
    intro ε' hε'
    obtain ⟨R, hRpos, hR⟩ := uniform_vanish_cutoff_symmHeatDriftKernel hδ_pos (half_pos hσ₀_pos)
      (σ_hi := 2 * σ₀) (by linarith) x₀ ε' hε'
    exact ⟨R, hRpos, hR σ₀ ⟨by linarith, by linarith⟩ x₀ (Metric.mem_closedBall_self zero_le_one)⟩
  obtain ⟨δ_τ, hδ_τ_pos, hδ_τ⟩ := (Metric.continuousWithinAt_iff.mp
    (continuousOn_integral_prod_c0 hwc hnn hψ₀_cont hψ₀_van τ₀ ⟨hτ₀_pos.le, hτ₀_lt⟩))
    (ε / 4) (by positivity)
  obtain ⟨r_V, hr_V_pos, hr_V⟩ := Metric.isOpen_iff.mp hV_open ((τ₀, σ₀), x₀) hq₀_V
  refine ⟨min (min r_V ρ_u) δ_τ, lt_min (lt_min hr_V_pos hρ_u_pos) hδ_τ_pos, fun q hq_dist ↦ ?_⟩
  rcases q with ⟨⟨τ, σ⟩, x⟩
  have hq_V := hr_V (hq_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hτ_Icc : τ ∈ Set.Icc a b := ⟨hq_V.1.1.1.le, hq_V.1.1.2.le⟩
  have hσ_Icc : σ ∈ Set.Icc (σ₀ / 2) (2 * σ₀) := ⟨hq_V.1.2.1.le, hq_V.1.2.2.le⟩
  have hdist_σx : dist (σ, x) (σ₀, x₀) < ρ_u := by
    have hlt := hq_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hlt
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨hlt.1.2, hlt.2⟩
  have hdist_τ : dist τ τ₀ < δ_τ := by
    have hlt := hq_dist.trans_le (min_le_right _ _)
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hlt; exact hlt.1.1
  have herr_q := hI_err ((τ, σ), x) hq_V; have herr_0 := hI_err ((τ₀, σ₀), x₀) hq₀_V
  have hτ_diff := hδ_τ (hIcc_sub hτ_Icc) hdist_τ; rw [Real.dist_eq] at hτ_diff
  have hpar_diff : |∫ p, ψ σ x p * (n τ p.1 * n τ p.2) ∂μ2 -
      ∫ p, ψ σ₀ x₀ p * (n τ p.1 * n τ p.2) ∂μ2| ≤ ε / 4 := by
    have hmass_nn : 0 ≤ ∫ y : E2, n τ y := integral_nonneg_of_ae (hnn τ (hIcc_sub hτ_Icc))
    calc _ ≤ η_u * (∫ y : E2, n τ y) ^ 2 :=
          abs_sub_integral_prod_le (hwc.1 τ (hIcc_sub hτ_Icc)) (hnn τ (hIcc_sub hτ_Icc))
            (integrable_cutoff_symmHeatDriftKernel ((half_pos hσ₀_pos).trans_le hσ_Icc.1)
              (hwc.1 τ (hIcc_sub hτ_Icc)) x)
            (integrable_cutoff_symmHeatDriftKernel hσ₀_pos (hwc.1 τ (hIcc_sub hτ_Icc)) x₀)
            (hunif_ψ σ hσ_Icc x (Metric.ball_subset_closedBall hq_V.2) hdist_σx)
      _ ≤ η_u * M ^ 2 := by gcongr; exact hmass_le τ hτ_Icc
      _ = ε / 4 := by
        dsimp only [η_u]; field_simp
  rw [Real.dist_eq]
  set x1 := I ((τ, σ), x)
  set x2 := ∫ p, ψ σ x p * (n τ p.1 * n τ p.2) ∂μ2
  set x3 := ∫ p, ψ σ₀ x₀ p * (n τ p.1 * n τ p.2) ∂μ2
  set x4 := ∫ p, ψ σ₀ x₀ p * (n τ₀ p.1 * n τ₀ p.2) ∂μ2
  set x5 := I ((τ₀, σ₀), x₀)
  have h1 := abs_sub_le x1 x2 x5; have h2 := abs_sub_le x2 x3 x5; have h3 := abs_sub_le x3 x4 x5
  rw [abs_sub_comm x4 x5] at h3; linarith

end JointContinuity
/-- Non-degenerate witness verifying Wei's pointwise lower and uniform upper bounds on
`symmHeatDriftKernel` at two distinct points in `ℝ²`. -/
example :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let v : EuclideanSpace ℝ (Fin 2) := 0
    3 / 2 * (heatKernel 1 u + heatKernel 1 v) - (2 * π * 1)⁻¹ ≤ symmHeatDriftKernel 1 u v ∧
    |symmHeatDriftKernel 1 u v| ≤ (2 * π * 1)⁻¹ := by
  have huv : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp at h0
  exact ⟨wei_symmHeatDriftKernel_lower_bound one_pos huv, abs_symmHeatDriftKernel_le one_pos _ _⟩

end PaperLib.PatlakKellerSegel

end
