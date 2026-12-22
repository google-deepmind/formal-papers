module

public import PaperLib.Analysis.Fourier.BeurlingSampling.PaleyWienerLp

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.RealIdentity

/-!
# Zero Division and Linearly Damped Sinc Windows in $L^1$ Paley–Wiener Spaces

This module develops two algebraic-analytic operations on the $L^1$ Paley–Wiener space
$\mathrm{PW}_B^1$ ($B > 0$):
1. **Division by a real zero (`Real.exists_isPaleyWienerLp_div_sub`)**:
   If $g \in \mathrm{PW}_B^1$ has entire representative vanishing at $a \in \mathbb{R}$,
   integrating its spectral density $F \in L^1([-B, B])$ via Fubini's theorem produces an explicit
   continuous $L^1([-B, B])$ spectral density for $z \mapsto g(z) / (z - a) \in \mathrm{PW}_B^1$.
2. **Rational zero replacement (`Real.exists_isPaleyWienerLp_replace_zero`)**:
   Replacing a real zero $z_0$ of $g \in \mathrm{PW}_B^1$ by an arbitrary real point $x_0$ yields
   $g' \in \mathrm{PW}_B^1$ with $g'(z) = \frac{z - x_0}{z - z_0} g(z)$ for $z \ne z_0$.
3. **Linearly damped $\mathrm{sinc}^2$ windows
   (`Real.exists_isPaleyWienerLp_mul_linear_sinc_sq`)**:
   Modulating $\mathrm{sinc}(\pi \frac{\delta}{2} x) \in \mathrm{PW}_{\delta/4}^1$ by
   $e^{\pm i\pi(\delta/2)x}$ places
   $(1 - z / x_0)\,\mathrm{sinc}(\pi \frac{\delta}{2} z)^2 \in \mathrm{PW}_{\delta/2}^1$.

## Main declarations

* `Real.exists_isPaleyWienerLp_div_sub`: division of $g \in \mathrm{PW}_B^1$ by $(z - a)$ at a
  real zero $a \in \mathbb{R}$.
* `Real.exists_isPaleyWienerLp_replace_zero`: rational zero replacement
  $g(z) \mapsto \frac{z - x_0}{z - z_0} g(z)$ in $\mathrm{PW}_B^1$.
* `Real.exists_isPaleyWienerLp_mul_linear_sinc_sq`: membership of
  $(1 - z / x_0)\,\mathrm{sinc}(\pi \frac{\delta}{2} z)^2$ in $\mathrm{PW}_{\delta/2}^1$.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal FourierTransform SchwartzMap

namespace Real

/-! ### 1. Zero Division and Rational Zero Replacement in `PW_B^1` -/

section ZeroReplacement

private def distOfIntegrable (F : ℝ → ℂ) (hF : Integrable F volume) :
    TemperedDistribution ℝ ℂ :=
  FourierTransform.fourier ((hF.toL1 F : Lp ℂ 1 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ))

private lemma distOfIntegrable_apply {F : ℝ → ℂ} (hF : Integrable F volume) (φ : 𝓢(ℝ, ℂ)) :
    distOfIntegrable F hF φ = ∫ x : ℝ, (𝓕 φ) x * F x := by
  dsimp only [distOfIntegrable]
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hF.coeFn_toL1.mono fun x hx ↦ ?_)
  simp only [hx, smul_eq_mul]

/-- Dividing an element of `PW_B^1` (`0 < B`) by `(z - a)` at a real zero `a : ℝ` remains in
`PW_B^1`. -/
theorem exists_isPaleyWienerLp_div_sub {B : ℝ} (hB : 0 < B)
    {g : TemperedDistribution ℝ ℂ} (hg : IsPaleyWienerLp B 1 g) (a : ℝ)
    (ha : paleyWienerRep B 1 g (a : ℂ) = 0) :
    ∃ q : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 q ∧
      ∀ z : ℂ, paleyWienerRep B 1 g z = (z - (a : ℂ)) * paleyWienerRep B 1 q z := by
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hg
  have hF1 : Integrable F volume := memLp_one_iff_integrable.mp hFp
  let φ₀ : ℝ → ℂ := fun t ↦ F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ))
  have hφ₀_int : Integrable φ₀ volume := by
    refine (hF1.norm).mono' (hF1.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  have hφ₀_zero : ∫ t in (-B)..B, φ₀ t = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    have h1 := paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf (a : ℂ)
    rw [ha] at h1
    exact h1.symm
  let H : ℝ → ℂ := (Icc (-B) B).indicator fun ξ : ℝ ↦
    (2 * Real.pi * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)) *
      ∫ t in (-B)..ξ, φ₀ t
  have hH_cont_on : Continuous fun ξ : ℝ ↦
      (2 * Real.pi * Complex.I) * Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)) *
        ∫ t in (-B)..ξ, φ₀ t := by
    refine (continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).mul ?_
    exact intervalIntegral.continuous_primitive (fun _ _ ↦ hφ₀_int.intervalIntegrable) (-B)
  have hH1 : Integrable H volume :=
    (hH_cont_on.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hHsupp : ∀ᵐ ξ ∂volume, B < |ξ| → H ξ = 0 := .of_forall fun ξ hlt ↦ by
    apply Set.indicator_of_notMem
    intro hmem
    exact not_le_of_gt hlt (abs_le.mpr hmem)
  let q : TemperedDistribution ℝ ℂ := distOfIntegrable H hH1
  have hq : IsPaleyWienerLp B 1 q :=
    ⟨H, memLp_one_iff_integrable.mpr hH1, hHsupp, distOfIntegrable_apply hH1⟩
  refine ⟨q, hq, ?_⟩
  have hreal : ∀ x : ℝ,
      paleyWienerRep B 1 g (x : ℂ) = ((x : ℂ) - (a : ℂ)) * paleyWienerRep B 1 q (x : ℂ) := by
    intro x
    rcases eq_or_ne x a with rfl | hxa
    · simp [ha]
    · have hxa_c : (x : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hxa
      rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hH1) hHsupp
          (distOfIntegrable_apply hH1) (x : ℂ),
        paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf (x : ℂ)]
      conv_rhs =>
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
      have hcongr : EqOn
          (fun ξ : ℝ ↦ H ξ * Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)))
          (fun ξ : ℝ ↦ ∫ t in (-B)..ξ,
            φ₀ t * ((2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ))))
          (Set.uIcc (-B) B) := fun ξ hξ ↦ by
        rw [Set.uIcc_of_le (by linarith : -B ≤ B)] at hξ
        dsimp only [H]
        rw [Set.indicator_of_mem hξ,
          mul_comm _ (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ))),
          ← mul_assoc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        dsimp only [φ₀]
        have hexp : Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
              ((2 * Real.pi * Complex.I) *
                Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ))) *
              (F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ)))
            = (F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ))) *
                ((2 * Real.pi * Complex.I) *
                  (Complex.exp (-2 * Real.pi * Complex.I * (ξ : ℂ) * (x : ℂ)) *
                    Complex.exp (2 * Real.pi * Complex.I * (ξ : ℂ) * (a : ℂ)))) := by ring
          _ = (F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ))) *
                ((2 * Real.pi * Complex.I) *
                  Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ))) := by
              rw [hexp]
      rw [intervalIntegral.integral_congr hcongr]
      let K : ℝ × ℝ → ℂ := fun p ↦
        (Ioo (-B) p.1).indicator (fun t ↦
          φ₀ t * ((2 * Real.pi * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (p.1 : ℂ)))) p.2
      have hK_int : Integrable K
          ((volume.restrict (Ioc (-B) B)).prod (volume.restrict (Ioc (-B) B))) := by
        let M_exp : ℝ := 2 * Real.pi
        have hdom : Integrable (fun p : ℝ × ℝ ↦ M_exp * ‖φ₀ p.2‖)
            ((volume.restrict (Ioc (-B) B)).prod (volume.restrict (Ioc (-B) B))) :=
          ((integrable_const M_exp).mul_prod hφ₀_int.integrableOn.norm)
        have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (-B) p.1} := by
          have heq : {p : ℝ × ℝ | p.2 ∈ Ioo (-B) p.1} =
              {p : ℝ × ℝ | -B < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1} := by
            ext p; simp [mem_Ioo]
          rw [heq]
          exact (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_fst)
        have hK_eq : K = {p : ℝ × ℝ | p.2 ∈ Ioo (-B) p.1}.indicator fun p : ℝ × ℝ ↦
            φ₀ p.2 * ((2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (p.1 : ℂ))) := by
          ext ⟨ξ, t⟩
          simp [K, Set.indicator_apply]
        have hcont : Continuous fun p : ℝ × ℝ ↦
            (2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (p.1 : ℂ)) := by
          fun_prop
        have hnorm2pi : ‖(2 : ℂ) * Real.pi * Complex.I‖ = 2 * Real.pi := by
          rw [norm_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_ofNat,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg Real.pi_pos.le]
        refine hdom.mono' (hK_eq ▸ ((hφ₀_int.integrableOn.aestronglyMeasurable.comp_snd.mul
          hcont.aestronglyMeasurable).indicator hmeas_set))
          (.of_forall fun p ↦ ?_)
        dsimp only [K, M_exp]
        by_cases hp : p.2 ∈ Ioo (-B) p.1
        · rw [Set.indicator_of_mem hp, norm_mul, norm_mul, norm_mul, hnorm2pi]
          have hnorm_e :
              ‖Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (p.1 : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]
            have hre : (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (p.1 : ℂ)).re = 0 := by
              simp [Complex.mul_re, Complex.mul_im]
            rw [hre, Real.exp_zero]
          rw [hnorm_e, mul_one, mul_comm]
        · rw [Set.indicator_of_notMem hp, norm_zero]
          exact mul_nonneg (by positivity) (norm_nonneg _)
      have hswap : ∫ ξ in (-B)..B, (∫ t in (-B)..ξ,
          φ₀ t * ((2 * Real.pi * Complex.I) *
            Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ)))) =
          ∫ t in (-B)..B, (∫ ξ in t..B,
            φ₀ t * ((2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ)))) := by
        rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
        have hlhs : ∫ ξ in Ioc (-B) B, ∫ t in (-B)..ξ,
            φ₀ t * ((2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ))) =
            ∫ ξ in Ioc (-B) B, ∫ t in Ioc (-B) B, K (ξ, t) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
          rw [intervalIntegral.integral_of_le hξ.1.le, integral_Ioc_eq_integral_Ioo,
            ← integral_indicator (μ := volume) measurableSet_Ioo,
            ← integral_indicator (μ := volume) measurableSet_Ioc]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          by_cases ht : t ∈ Ioo (-B) ξ
          · have htB : t ∈ Ioc (-B) B := ⟨ht.1, ht.2.le.trans hξ.2⟩
            simp [K, Set.indicator_of_mem ht, Set.indicator_of_mem htB]
          · by_cases htB : t ∈ Ioc (-B) B
            · simp [K, Set.indicator_of_notMem ht, Set.indicator_of_mem htB]
            · simp [K, Set.indicator_of_notMem ht, Set.indicator_of_notMem htB]
        have hrhs : ∫ t in (-B)..B, (∫ ξ in t..B,
            φ₀ t * ((2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ)))) =
            ∫ t in Ioc (-B) B, ∫ ξ in Ioc (-B) B, K (ξ, t) := by
          rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          rw [intervalIntegral.integral_of_le ht.2,
            ← integral_indicator (μ := volume) measurableSet_Ioc,
            ← integral_indicator (μ := volume) measurableSet_Ioc]
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          by_cases hξt : ξ ∈ Ioc t B
          · have hξB : ξ ∈ Ioc (-B) B := ⟨ht.1.trans hξt.1, hξt.2⟩
            have htξ : t ∈ Ioo (-B) ξ := ⟨ht.1, hξt.1⟩
            simp [K, Set.indicator_of_mem hξt, Set.indicator_of_mem hξB, Set.indicator_of_mem htξ]
          · by_cases hξB : ξ ∈ Ioc (-B) B
            · have htξ : t ∉ Ioo (-B) ξ := fun h ↦ hξt ⟨h.2, hξB.2⟩
              simp [K, Set.indicator_of_notMem hξt, Set.indicator_of_mem hξB,
                Set.indicator_of_notMem htξ]
            · simp [K, Set.indicator_of_notMem hξt, Set.indicator_of_notMem hξB]
        rw [hlhs, hrhs]
        exact MeasureTheory.integral_integral_swap hK_int
      rw [hswap]
      have hinner : EqOn
          (fun t : ℝ ↦ ∫ ξ in t..B,
            φ₀ t * ((2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ))))
          (fun t : ℝ ↦ (((x : ℂ) - (a : ℂ))⁻¹) *
            (F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) -
              φ₀ t * Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (B : ℂ))))
          (Set.uIcc (-B) B) := fun t ht ↦ by
        rw [Set.uIcc_of_le (by linarith : -B ≤ B)] at ht
        dsimp only
        rw [intervalIntegral.integral_const_mul]
        let P : ℝ → ℂ := fun ξ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ)) /
            ((a - x : ℝ) : ℂ)
        have hax_ne : ((a - x : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hxa))
        have hP : ∀ ξ ∈ Set.uIcc t B, HasDerivAt P
            ((2 * Real.pi * Complex.I) *
              Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (ξ : ℂ))) ξ := fun ξ _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (s : ℂ))
              (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ)) ξ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul
              (2 * (Real.pi : ℂ) * Complex.I * ((a - x : ℝ) : ℂ))
          convert hlin.cexp.div_const ((a - x : ℝ) : ℂ) using 1
          field_simp [hax_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        dsimp only [P, φ₀]
        have hexp_prod : Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (t : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        have hinv_neg : (((a - x : ℝ) : ℂ))⁻¹ = -(((x : ℂ) - (a : ℂ))⁻¹) := by
          have hsub_eq : ((a - x : ℝ) : ℂ) = -((x : ℂ) - (a : ℂ)) := by push_cast; ring
          rw [hsub_eq, inv_neg]
        calc F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (B : ℂ)) /
                  ((a - x : ℝ) : ℂ) -
                Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (t : ℂ)) /
                  ((a - x : ℝ) : ℂ))
            = (((a - x : ℝ) : ℂ))⁻¹ *
                (F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (B : ℂ)) -
                F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (t : ℂ))) := by
              ring
          _ = (((x : ℂ) - (a : ℂ))⁻¹) *
                (F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)) -
                F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (a : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (B : ℂ))) := by
              rw [hinv_neg, mul_assoc (F t), mul_assoc (F t), hexp_prod]
              ring
      rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_const_mul]
      have hint_term1 : IntervalIntegrable
          (fun t : ℝ ↦ F t * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x : ℂ)))
          volume (-B) B := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -B ≤ B)]
        exact ((hF1.integrableOn (s := Icc (-B) B)).mul_continuousOn
          (by fun_prop) isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hint_term2 : IntervalIntegrable
          (fun t : ℝ ↦ φ₀ t * Complex.exp (2 * Real.pi * Complex.I * ((a - x : ℝ) : ℂ) * (B : ℂ)))
          volume (-B) B :=
        hφ₀_int.intervalIntegrable.mul_const _
      rw [intervalIntegral.integral_sub hint_term1 hint_term2, intervalIntegral.integral_mul_const,
        hφ₀_zero, zero_mul, sub_zero, ← mul_assoc, mul_inv_cancel₀ hxa_c, one_mul,
        intervalIntegral.integral_of_le (by linarith : -B ≤ B), ← integral_Icc_eq_integral_Ioc]
  exact fun z ↦ congrFun (Differentiable.eq_of_ofReal_eq
    (differentiable_paleyWienerRep B 1 g)
    ((differentiable_id.sub_const _).mul (differentiable_paleyWienerRep B 1 q)) hreal) z

/-- Rational zero replacement in `PW_B^1`: if `g ∈ PW_B^1` (`0 < B`) vanishes at `z₀ : ℝ`, then
for any `x₀ : ℝ` there exists `g' ∈ PW_B^1` whose entire representative equals
`((z - x₀) / (z - z₀)) * paleyWienerRep B 1 g z` for `z ≠ z₀` and vanishes at `x₀`. -/
theorem exists_isPaleyWienerLp_replace_zero {B : ℝ} (hB : 0 < B)
    {g : TemperedDistribution ℝ ℂ} (hg : IsPaleyWienerLp B 1 g) (z₀ x₀ : ℝ)
    (hz₀ : paleyWienerRep B 1 g (z₀ : ℂ) = 0) :
    ∃ g' : TemperedDistribution ℝ ℂ, IsPaleyWienerLp B 1 g' ∧
      (∀ z : ℂ, z ≠ (z₀ : ℂ) →
        paleyWienerRep B 1 g' z =
          ((z - (x₀ : ℂ)) / (z - (z₀ : ℂ))) * paleyWienerRep B 1 g z) ∧
      (z₀ ≠ 0 → paleyWienerRep B 1 g' 0 = ((x₀ / z₀ : ℝ) : ℂ) * paleyWienerRep B 1 g 0) ∧
      paleyWienerRep B 1 g' (x₀ : ℂ) = 0 := by
  obtain ⟨q, hq, hq_eq⟩ := exists_isPaleyWienerLp_div_sub hB hg z₀ hz₀
  let c : ℂ := ((z₀ - x₀ : ℝ) : ℂ)
  refine ⟨g + c • q, hg.add le_rfl (hq.smul c), fun z hzne ↦ ?_, fun hz₀0 ↦ ?_, ?_⟩
  · have hsub : z - (z₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
    rw [paleyWienerRep_add le_rfl hg (hq.smul c) z, paleyWienerRep_smul le_rfl c hq z, hq_eq z]
    dsimp only [c]
    push_cast
    field_simp [hsub]
    ring
  · have hz₀c : (z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz₀0
    rw [paleyWienerRep_add le_rfl hg (hq.smul c) 0, paleyWienerRep_smul le_rfl c hq 0, hq_eq 0]
    dsimp only [c]
    push_cast
    field_simp [hz₀c]
    ring
  · rw [paleyWienerRep_add le_rfl hg (hq.smul c) (x₀ : ℂ),
      paleyWienerRep_smul le_rfl c hq (x₀ : ℂ), hq_eq (x₀ : ℂ)]
    dsimp only [c]
    push_cast
    ring

end ZeroReplacement

/-! ### 2. Linearly Damped `sinc²` Windows in `PW_{δ/2}^1` -/

section LinearSincSq

/-- For `0 < δ` and `x₀ ≠ 0`, there exists `g ∈ PW_{δ / 2}^1` whose entire representative restricts
on `ℝ` to `x ↦ ((1 - x / x₀) * Real.sinc (Real.pi * (δ / 2) * x) ^ 2 : ℂ)`. -/
theorem exists_isPaleyWienerLp_mul_linear_sinc_sq {δ : ℝ} (hδ : 0 < δ) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    ∃ g : TemperedDistribution ℝ ℂ, IsPaleyWienerLp (δ / 2) 1 g ∧
      ∀ x : ℝ, paleyWienerRep (δ / 2) 1 g (x : ℂ) =
        (((1 - x / x₀) * Real.sinc (Real.pi * (δ / 2) * x) ^ 2 : ℝ) : ℂ) := by
  have hb : 0 < δ / 2 := half_pos hδ
  obtain ⟨s, hs, hs_real, _⟩ := exists_isPaleyWienerLp_sinc_shift hb 0
  have hs4 : IsPaleyWienerLp (δ / 4) 1 s := by
    rwa [show (δ / 2) / 2 = δ / 4 by ring] at hs
  obtain ⟨F, hFp, hFsupp, hFf⟩ := hs4
  have hF1 : Integrable F volume := memLp_one_iff_integrable.mp hFp
  have hF_rep : ∀ x : ℝ, paleyWienerRep (δ / 4) 1 s (x : ℂ) =
      (Real.sinc (Real.pi * (δ / 2) * x) : ℂ) := fun x ↦ by
    have h1 := hs_real x
    rw [show (δ / 2) / 2 = δ / 4 by ring, sub_zero] at h1
    exact h1
  let F_plus : ℝ → ℂ := fun ξ ↦ F (ξ + δ / 4)
  let F_minus : ℝ → ℂ := fun ξ ↦ F (ξ - δ / 4)
  have hFp_int : Integrable F_plus volume := hF1.comp_add_right (δ / 4)
  have hFm_int : Integrable F_minus volume := hF1.comp_add_right (-(δ / 4))
  have hFp_supp : ∀ᵐ ξ ∂volume, δ / 2 < |ξ| → F_plus ξ = 0 := by
    have hqmp := (MeasureTheory.measurePreserving_add_right volume (δ / 4)).quasiMeasurePreserving
    filter_upwards [hqmp.ae hFsupp] with ξ hξ hlt
    have hlt' : δ / 4 < |ξ + δ / 4| := by
      rcases abs_cases ξ with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [abs_of_pos (by linarith)]; linarith
      · have hneg : ξ < -(δ / 2) := by linarith
        rw [abs_of_neg (by linarith)]; linarith
    exact hξ hlt'
  have hFm_supp : ∀ᵐ ξ ∂volume, δ / 2 < |ξ| → F_minus ξ = 0 := by
    have hqmp :=
      (MeasureTheory.measurePreserving_add_right volume (-(δ / 4))).quasiMeasurePreserving
    filter_upwards [hqmp.ae hFsupp] with ξ hξ hlt
    have hlt' : δ / 4 < |ξ + -(δ / 4)| := by
      rcases abs_cases ξ with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hpos : δ / 2 < ξ := by linarith
        rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    exact hξ hlt'
  let s_plus : TemperedDistribution ℝ ℂ := distOfIntegrable F_plus hFp_int
  let s_minus : TemperedDistribution ℝ ℂ := distOfIntegrable F_minus hFm_int
  have hs_plus : IsPaleyWienerLp (δ / 2) 1 s_plus :=
    ⟨F_plus, memLp_one_iff_integrable.mpr hFp_int, hFp_supp, distOfIntegrable_apply hFp_int⟩
  have hs_minus : IsPaleyWienerLp (δ / 2) 1 s_minus :=
    ⟨F_minus, memLp_one_iff_integrable.mpr hFm_int, hFm_supp, distOfIntegrable_apply hFm_int⟩
  have hrep_plus : ∀ x : ℝ, paleyWienerRep (δ / 2) 1 s_plus (x : ℂ) =
      Complex.exp (Real.pi * Complex.I * ((δ / 2 : ℝ) : ℂ) * (x : ℂ)) *
        (Real.sinc (Real.pi * (δ / 2) * x) : ℂ) := fun x ↦ by
    rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hFp_int) hFp_supp
        (distOfIntegrable_apply hFp_int) (x : ℂ),
      setIntegral_eq_integral_of_ae_compl_eq_zero]
    · have hsub : ∫ v : ℝ, F (v + δ / 4) *
          Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (x : ℂ)) =
          ∫ u : ℝ, F u *
            Complex.exp (-2 * Real.pi * Complex.I * ((u - δ / 4 : ℝ) : ℂ) * (x : ℂ)) := by
        simpa [sub_add_cancel] using MeasureTheory.integral_add_right_eq_self (μ := volume)
          (fun u : ℝ ↦ F u *
            Complex.exp (-2 * Real.pi * Complex.I * ((u - δ / 4 : ℝ) : ℂ) * (x : ℂ))) (δ / 4)
      rw [hsub, ← hF_rep x, paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf (x : ℂ),
        setIntegral_eq_integral_of_ae_compl_eq_zero, ← integral_const_mul]
      · refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc (F u), ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · filter_upwards [hFsupp] with u hu hnot
        rw [mem_Icc, ← abs_le] at hnot
        simp [hu (lt_of_not_ge hnot)]
    · filter_upwards [hFp_supp] with ξ hξ hnot
      rw [mem_Icc, ← abs_le] at hnot
      simp [hξ (lt_of_not_ge hnot)]
  have hrep_minus : ∀ x : ℝ, paleyWienerRep (δ / 2) 1 s_minus (x : ℂ) =
      Complex.exp (-Real.pi * Complex.I * ((δ / 2 : ℝ) : ℂ) * (x : ℂ)) *
        (Real.sinc (Real.pi * (δ / 2) * x) : ℂ) := fun x ↦ by
    rw [paleyWienerRep_eq_integral le_rfl (memLp_one_iff_integrable.mpr hFm_int) hFm_supp
        (distOfIntegrable_apply hFm_int) (x : ℂ),
      setIntegral_eq_integral_of_ae_compl_eq_zero]
    · have hsub : ∫ v : ℝ, F (v - δ / 4) *
          Complex.exp (-2 * Real.pi * Complex.I * (v : ℂ) * (x : ℂ)) =
          ∫ u : ℝ, F u *
            Complex.exp (-2 * Real.pi * Complex.I * ((u + δ / 4 : ℝ) : ℂ) * (x : ℂ)) := by
        have h1 := MeasureTheory.integral_add_right_eq_self (μ := volume)
          (fun u : ℝ ↦ F u *
            Complex.exp (-2 * Real.pi * Complex.I * ((u + δ / 4 : ℝ) : ℂ) * (x : ℂ))) (-(δ / 4))
        simpa [sub_eq_add_neg, add_assoc] using h1
      rw [hsub, ← hF_rep x, paleyWienerRep_eq_integral le_rfl hFp hFsupp hFf (x : ℂ),
        setIntegral_eq_integral_of_ae_compl_eq_zero, ← integral_const_mul]
      · refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc (F u), ← Complex.exp_add]
        congr 2
        push_cast
        ring
      · filter_upwards [hFsupp] with u hu hnot
        rw [mem_Icc, ← abs_le] at hnot
        simp [hu (lt_of_not_ge hnot)]
    · filter_upwards [hFm_supp] with ξ hξ hnot
      rw [mem_Icc, ← abs_le] at hnot
      simp [hξ (lt_of_not_ge hnot)]
  obtain ⟨s_sq, hs_sq, hs_sq_eq⟩ := exists_isPaleyWienerLp_mul
    (by positivity : (0 : ℝ) ≤ δ / 4) (by positivity : (0 : ℝ) ≤ δ / 4)
    ⟨F, hFp, hFsupp, hFf⟩ ⟨F, hFp, hFsupp, hFf⟩
  rw [show δ / 4 + δ / 4 = δ / 2 by ring] at hs_sq hs_sq_eq
  let c₀ : ℂ := ((2 * Complex.I * Real.pi * ((δ / 2 : ℝ) : ℂ) * (x₀ : ℂ))⁻¹)
  let g : TemperedDistribution ℝ ℂ := s_sq - c₀ • (s_plus - s_minus)
  refine ⟨g, hs_sq.sub le_rfl ((hs_plus.sub le_rfl hs_minus).smul c₀), fun x ↦ ?_⟩
  dsimp only [g]
  rw [paleyWienerRep_sub le_rfl hs_sq ((hs_plus.sub le_rfl hs_minus).smul c₀) (x : ℂ),
    paleyWienerRep_smul le_rfl c₀ (hs_plus.sub le_rfl hs_minus) (x : ℂ),
    paleyWienerRep_sub le_rfl hs_plus hs_minus (x : ℂ),
    hs_sq_eq (x : ℂ), hF_rep x, hrep_plus x, hrep_minus x]
  set u : ℝ := Real.pi * (δ / 2) * x
  have harg1 : Real.pi * Complex.I * ((δ / 2 : ℝ) : ℂ) * (x : ℂ) = (u : ℂ) * Complex.I := by
    dsimp only [u]; push_cast; ring
  have harg2 : -Real.pi * Complex.I * ((δ / 2 : ℝ) : ℂ) * (x : ℂ) = ((-u : ℝ) : ℂ) * Complex.I := by
    dsimp only [u]; push_cast; ring
  rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  have hdiff : (Complex.cos u + Complex.sin u * Complex.I) -
      (Complex.cos u + -Complex.sin u * Complex.I) = 2 * Complex.I * (Real.sin u : ℂ) := by
    push_cast; ring
  rw [← sub_mul, hdiff]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [u, Real.sinc_zero]
  · have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hb.ne') hx
    rw [Real.sinc_of_ne_zero hu]
    dsimp only [c₀, u]
    push_cast
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hb.ne', hx₀, hx]

end LinearSincSq

end Real
