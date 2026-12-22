module

public import PaperLib.Analysis.EllipticGamma.HyperbolicGamma
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import PaperLib.Analysis.EllipticGamma.HyperbolicBetaPinching
import PaperLib.Analysis.EllipticGamma.HyperbolicBetaProportionality
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Hyperbolic Askey–Wilson Beta Integral

This module formalizes and proves the four-parameter hyperbolic Askey–Wilson beta integral of
Ruijsenaars (2003), Stokman (2005), and Sarkissian–Spiridonov (2020) on
`EllipticGamma.hyperbolicGamma` and `EllipticGamma.hyperbolicGammaPM` from
`PaperLib.Analysis.EllipticGamma.HyperbolicGamma`.

For $\omega_1, \omega_2 \in \mathbb{C}$ with $\mathrm{Im}(\omega_1/\omega_2) > 0$,
$\mathrm{Re}(\omega_1), \mathrm{Re}(\omega_2) > 0$, and $a_0, \dots, a_3 \in \mathbb{C}$ with
$\mathrm{Re}(a_j) > 0$ and $\mathrm{Re}((\sum a_j - \omega_1 - \omega_2)/(\omega_1\omega_2)) < 0$,
away from denominator `TauCeti.qPochhammerInf` zeros of the right-hand side,
$$\int_{-\infty}^{\infty}
  \frac{\prod_{j=0}^3 G(a_j + i t \mid \omega_1, \omega_2)
        G(a_j - i t \mid \omega_1, \omega_2)}
       {G_{\pm}(2 i t \mid \omega_1, \omega_2)} \,
  \frac{dt}{2 (\omega_1 \omega_2)^{1/2}}
  = \frac{\prod_{0 \le j < k \le 3} G(a_j + a_k \mid \omega_1, \omega_2)}
         {G\bigl(\sum_{j=0}^3 a_j \mid \omega_1, \omega_2\bigr)}.$$

All theorems in this module, including `EllipticGamma.hyperbolicAskeyWilson_integral`, are proved
unconditionally under standard Lean axioms by combining the meromorphic continuation
(`HyperbolicGammaAnalytic`), period difference equations (`HyperbolicBetaDifference`),
doubly-periodic Liouville proportionality (`HyperbolicBetaProportionality`), and pole-pinching
normalization (`HyperbolicBetaPinching`).

## Main declarations

* `EllipticGamma.hyperbolicAskeyWilsonIntegrand`, `_def`, `_apply`, `_neg`, `_eq_contour`
* `EllipticGamma.hyperbolicAskeyWilsonRHS`, `_def`
* `EllipticGamma.hyperbolicAskeyWilson_integral`
* `EllipticGamma.integral_hyperbolicAskeyWilsonIntegrand_eq_two_mul_Ioi`,
  `EllipticGamma.hyperbolicAskeyWilsonIntegrand_scale`,
  `EllipticGamma.integral_hyperbolicAskeyWilsonIntegrand_scale`,
  `EllipticGamma.hyperbolicAskeyWilsonRHS_scale`,
  `EllipticGamma.hyperbolicAskeyWilsonRHS_ne_zero_of_hypotheses`,
  `EllipticGamma.exists_hyperbolicAskeyWilson_hypotheses`,
  `EllipticGamma.not_hyperbolicAskeyWilson_of_decay_violated`

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex
open scoped Real

namespace EllipticGamma

open PaperLib.EllipticGamma

/-! ### Integrand and closed-form right-hand side -/

section IntegrandAndRHS

/-- Integrand of the hyperbolic Askey–Wilson beta integral along $z = i t$ ($t \in \mathbb{R}$),
including the normalization $1 / (2 (\omega_1 \omega_2)^{1/2})$. -/
noncomputable def hyperbolicAskeyWilsonIntegrand (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (t : ℝ) : ℂ :=
  ((∏ j : Fin 4, hyperbolicGamma (a j + Complex.I * (t : ℂ)) ω₁ ω₂ *
      hyperbolicGamma (a j - Complex.I * (t : ℂ)) ω₁ ω₂) /
    hyperbolicGammaPM (2 * (Complex.I * (t : ℂ))) ω₁ ω₂) / (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ))

/-- Unapplied defining formula for `hyperbolicAskeyWilsonIntegrand`. -/
theorem hyperbolicAskeyWilsonIntegrand_def (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a = fun t : ℝ ↦
      ((∏ j : Fin 4, hyperbolicGamma (a j + Complex.I * (t : ℂ)) ω₁ ω₂ *
          hyperbolicGamma (a j - Complex.I * (t : ℂ)) ω₁ ω₂) /
        hyperbolicGammaPM (2 * (Complex.I * (t : ℂ))) ω₁ ω₂) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by rfl

/-- Pointwise evaluation formula for `hyperbolicAskeyWilsonIntegrand`. -/
@[simp, grind =]
theorem hyperbolicAskeyWilsonIntegrand_apply (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (t : ℝ) :
    hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t =
      ((∏ j : Fin 4, hyperbolicGamma (a j + Complex.I * (t : ℂ)) ω₁ ω₂ *
          hyperbolicGamma (a j - Complex.I * (t : ℂ)) ω₁ ω₂) /
        hyperbolicGammaPM (2 * (Complex.I * (t : ℂ))) ω₁ ω₂) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) := by rfl

/-- Evenness of `hyperbolicAskeyWilsonIntegrand` in the real integration variable `t`. -/
theorem hyperbolicAskeyWilsonIntegrand_neg (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (t : ℝ) :
    hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a (-t) = hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t := by
  simp only [hyperbolicAskeyWilsonIntegrand_apply, Complex.ofReal_neg]
  rw [Finset.prod_congr rfl fun j _ ↦ by
      rw [show a j + Complex.I * -(t : ℂ) = a j - Complex.I * (t : ℂ) by ring,
        show a j - Complex.I * -(t : ℂ) = a j + Complex.I * (t : ℂ) by ring, mul_comm],
    show 2 * (Complex.I * -(t : ℂ)) = -(2 * (Complex.I * (t : ℂ))) by ring,
    hyperbolicGammaPM_neg]

/-- Contour-parameterization identity matching $dz / (2 i (\omega_1 \omega_2)^{1/2})$ along
$z = i t$ ($dz = i\,dt$) whenever $\omega_1 \ne 0$ and $\omega_2 \ne 0$. -/
theorem hyperbolicAskeyWilsonIntegrand_eq_contour
    {ω₁ ω₂ : ℂ} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) (a : Fin 4 → ℂ) (t : ℝ) :
    (Complex.I / (2 * Complex.I * (ω₁ * ω₂) ^ (1 / 2 : ℂ))) *
        ((∏ j : Fin 4, hyperbolicGamma (a j + Complex.I * (t : ℂ)) ω₁ ω₂ *
            hyperbolicGamma (a j - Complex.I * (t : ℂ)) ω₁ ω₂) /
          hyperbolicGammaPM (2 * (Complex.I * (t : ℂ))) ω₁ ω₂) =
      hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t := by
  rw [hyperbolicAskeyWilsonIntegrand_apply]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero hω₁ hω₂)), Complex.I_ne_zero]

/-- Closed-form right-hand side of the hyperbolic Askey–Wilson beta integral:
$\frac{\prod_{0 \le j < k \le 3} G(a_j + a_k \mid \omega_1, \omega_2)}
      {G\bigl(\sum_{j=0}^3 a_j \mid \omega_1, \omega_2\bigr)}$. -/
noncomputable def hyperbolicAskeyWilsonRHS (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) : ℂ :=
  (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, hyperbolicGamma (a j + a k) ω₁ ω₂) /
    hyperbolicGamma (∑ j : Fin 4, a j) ω₁ ω₂

/-- Defining formula for `hyperbolicAskeyWilsonRHS`. -/
theorem hyperbolicAskeyWilsonRHS_def (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    hyperbolicAskeyWilsonRHS ω₁ ω₂ a =
      (∏ j : Fin 4, ∏ k ∈ Finset.Ioi j, hyperbolicGamma (a j + a k) ω₁ ω₂) /
        hyperbolicGamma (∑ j : Fin 4, a j) ω₁ ω₂ := by rfl

end IntegrandAndRHS

/-! ### Hyperbolic Askey–Wilson beta integral -/

section BetaIntegral

/-- **Hyperbolic Askey–Wilson beta integral** (Stokman 2005, *Adv. Math.* 190(1), 119–160;
Ruijsenaars 2003, *Commun. Math. Phys.* 243, 413–448; Sarkissian–Spiridonov 2020,
*SIGMA* 16, 074): for `0 < (ω₁ / ω₂).im`, `0 < ω₁.re`, `0 < ω₂.re`, `∀ j, 0 < (a j).re`,
under the balancing condition `((∑ j, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0` and away from
denominator `qPochhammerInf` zeros of the right-hand side, the imaginary-axis integral equals
`hyperbolicAskeyWilsonRHS ω₁ ω₂ a`. -/
theorem hyperbolicAskeyWilson_integral
    {ω₁ ω₂ : ℂ} {a : Fin 4 → ℂ}
    (hω_im : 0 < (ω₁ / ω₂).im)
    (hω₁_re : 0 < ω₁.re) (hω₂_re : 0 < ω₂.re)
    (ha : ∀ j : Fin 4, 0 < (a j).re)
    (hbal : ((∑ j : Fin 4, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (a j + a k) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0) :
    (∫ t : ℝ, hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t) =
      hyperbolicAskeyWilsonRHS ω₁ ω₂ a := by
  obtain ⟨C, hC⟩ := exists_const_hyperbolicBetaIntegralVal_eq_mul_rhs hω_im hω₁_re hω₂_re
  have hC1 : C = 1 := const_eq_one_of_hyperbolicBeta_proportional hω_im hω₁_re hω₂_re
    (fun b hb hbbal ↦ by
      simpa only [hyperbolicBetaIntegralVal_def, hyperbolicBetaKernel_apply,
        hyperbolicBetaRHS_def] using hC b hb hbbal)
  have hmain : hyperbolicBetaIntegralVal ω₁ ω₂ a = hyperbolicBetaRHS ω₁ ω₂ a := by
    simpa [hC1] using hC a ha hbal
  have hae_pos : ∀ j : Fin 4, ∀ᵐ t : ℝ,
      hyperbolicGammaMer (a j + Complex.I * (t : ℂ)) ω₁ ω₂ =
        hyperbolicGamma (a j + Complex.I * (t : ℂ)) ω₁ ω₂ := fun j ↦
    hyperbolicGammaMer_eq_hyperbolicGamma_ae_vertical hω_im (a j)
  have hae_neg : ∀ j : Fin 4, ∀ᵐ t : ℝ,
      hyperbolicGammaMer (a j - Complex.I * (t : ℂ)) ω₁ ω₂ =
        hyperbolicGamma (a j - Complex.I * (t : ℂ)) ω₁ ω₂ := fun j ↦ by
    filter_upwards [hyperbolicGammaMer_eq_hyperbolicGamma_ae_line hω_im (a j)
      (neg_ne_zero.mpr Complex.I_ne_zero)] with t ht
    simpa [sub_eq_add_neg, neg_mul] using ht
  have hae_2p : ∀ᵐ t : ℝ,
      hyperbolicGammaMer (2 * (Complex.I * (t : ℂ))) ω₁ ω₂ =
        hyperbolicGamma (2 * (Complex.I * (t : ℂ))) ω₁ ω₂ := by
    filter_upwards [hyperbolicGammaMer_eq_hyperbolicGamma_ae_line hω_im 0
      (mul_ne_zero two_ne_zero Complex.I_ne_zero)] with t ht
    simpa [mul_assoc] using ht
  have hae_2m : ∀ᵐ t : ℝ,
      hyperbolicGammaMer (-(2 * (Complex.I * (t : ℂ)))) ω₁ ω₂ =
        hyperbolicGamma (-(2 * (Complex.I * (t : ℂ)))) ω₁ ω₂ := by
    filter_upwards [hyperbolicGammaMer_eq_hyperbolicGamma_ae_line hω_im 0
      (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Complex.I_ne_zero))] with t ht
    simpa [mul_assoc, neg_mul] using ht
  have hae_ne0 : ∀ᵐ t : ℝ, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hint_eq : (∫ t : ℝ, hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t) =
      hyperbolicBetaIntegralVal ω₁ ω₂ a := by
    rw [hyperbolicBetaIntegralVal_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_all_iff.mpr hae_pos, MeasureTheory.ae_all_iff.mpr hae_neg,
      hae_2p, hae_2m, hae_ne0] with t hpos hneg h2p h2m ht0
    have h2it_ne : 2 * (Complex.I * (t : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht0))
    have hrefl_p : hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
        hyperbolicGammaMer (2 * (Complex.I * (t : ℂ))) ω₁ ω₂ = 1 :=
      hyperbolicGammaMer_reflection hω_im
        (not_mem_hyperbolicGammaPoles_of_re_nonneg_of_ne_zero hω₁_re hω₂_re (by simp) h2it_ne)
        (not_mem_hyperbolicGammaZeros_of_re_lt hω₁_re hω₂_re (by simp; linarith))
    have hrefl_m : hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
        hyperbolicGammaMer (-(2 * (Complex.I * (t : ℂ)))) ω₁ ω₂ = 1 := by
      simpa [sub_neg_eq_add] using hyperbolicGammaMer_reflection hω_im
        (not_mem_hyperbolicGammaPoles_of_re_nonneg_of_ne_zero hω₁_re hω₂_re (by simp)
          (neg_ne_zero.mpr h2it_ne))
        (not_mem_hyperbolicGammaZeros_of_re_lt hω₁_re hω₂_re (by simp; linarith))
    have hpm_inv : hyperbolicGammaMer (ω₁ + ω₂ - 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
        hyperbolicGammaMer (ω₁ + ω₂ + 2 * (Complex.I * (t : ℂ))) ω₁ ω₂ =
        (hyperbolicGammaPM (2 * (Complex.I * (t : ℂ))) ω₁ ω₂)⁻¹ := by
      rw [hyperbolicGammaPM_def, ← h2p, ← h2m, eq_inv_of_mul_eq_one_left hrefl_p,
        eq_inv_of_mul_eq_one_left hrefl_m, mul_inv]
    rw [hyperbolicAskeyWilsonIntegrand_apply, hyperbolicBetaKernel_apply, mul_assoc, hpm_inv,
      ← div_eq_mul_inv]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← hpos j, ← hneg j]
  have hrhs_eq : hyperbolicBetaRHS ω₁ ω₂ a = hyperbolicAskeyWilsonRHS ω₁ ω₂ a := by
    rw [hyperbolicBetaRHS_def, hyperbolicAskeyWilsonRHS_def]
    have hGsum_ne : hyperbolicGamma (∑ j : Fin 4, a j) ω₁ ω₂ ≠ 0 :=
      hyperbolicGamma_ne_zero hden_sum₂ hden_sum₁
    have hsum_re : 0 < (∑ j : Fin 4, a j).re := by
      rw [Complex.re_sum]
      exact Finset.sum_pos (fun j _ ↦ ha j) ⟨0, Finset.mem_univ _⟩
    have hrefl_sum : hyperbolicGammaMer (ω₁ + ω₂ - ∑ j : Fin 4, a j) ω₁ ω₂ *
        hyperbolicGamma (∑ j : Fin 4, a j) ω₁ ω₂ = 1 := by
      rw [← hyperbolicGammaMer_eq_hyperbolicGamma hden_sum₁]
      exact hyperbolicGammaMer_reflection hω_im
        (not_mem_hyperbolicGammaPoles_of_re_pos hω₁_re hω₂_re hsum_re)
        (sub_not_mem_hyperbolicGammaPoles_iff.mp
          (not_mem_hyperbolicGammaPoles_of_re_div_mul_pos hω₁_re hω₂_re (by
            rw [show (ω₁ + ω₂ - ∑ j : Fin 4, a j) / (ω₁ * ω₂) =
              -((∑ j : Fin 4, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)) by ring, Complex.neg_re]
            linarith)))
    rw [eq_div_of_mul_eq hGsum_ne hrefl_sum, mul_one_div,
      Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k hk ↦
        hyperbolicGammaMer_eq_hyperbolicGamma (hden_pair j k (Finset.mem_Ioi.mp hk))]
  exact hint_eq.trans (hmain.trans hrhs_eq)

end BetaIntegral

/-! ### Parity, scaling, nonvanishing, and joint non-vacuity -/

section PropertiesAndNonvacuity

private lemma integrable_of_even_integrableOn_Ioi {f : ℝ → ℂ} (heven : ∀ t : ℝ, f (-t) = f t)
    (hf : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ))) : MeasureTheory.Integrable f := by
  have hcomp := ((MeasureTheory.Measure.measurePreserving_neg
    (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hf
  have hIio : MeasureTheory.IntegrableOn f (Set.Iio (0 : ℝ)) := by
    rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) by ext t; simp] at hcomp
    rwa [show (f ∘ Neg.neg) = f from funext heven] at hcomp
  simpa [Set.Iic_union_Ioi] using
    ((integrableOn_Iic_iff_integrableOn_Iio (b := (0 : ℝ))).mpr hIio).union hf

/-- Reflection reduction of the hyperbolic Askey–Wilson integral to twice the positive
half-line integral `Set.Ioi 0`, proved unconditionally from integrand evenness. -/
theorem integral_hyperbolicAskeyWilsonIntegrand_eq_two_mul_Ioi (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    (∫ t : ℝ, hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t) =
      2 * ∫ t in Set.Ioi (0 : ℝ), hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t := by
  set f := hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a
  have heven := hyperbolicAskeyWilsonIntegrand_neg ω₁ ω₂ a
  by_cases hfIoi : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ))
  · have hf := integrable_of_even_integrableOn_Ioi heven hfIoi
    have hIic : (∫ t in Set.Iic (0 : ℝ), f t) = ∫ t in Set.Ioi (0 : ℝ), f t :=
      (MeasureTheory.setIntegral_congr_fun measurableSet_Iic fun t _ ↦ (heven t).symm).trans
        (by rw [integral_comp_neg_Iic, neg_zero])
    have hadd := MeasureTheory.integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hf
    rw [Set.compl_Ioi, hIic] at hadd; rw [← hadd]; ring
  · rw [MeasureTheory.integral_undef (fun hf ↦ hfIoi hf.integrableOn),
      MeasureTheory.integral_undef hfIoi, mul_zero]

private lemma sq_mul_cpow_half {c : ℝ} (hc : 0 < c) (z : ℂ) :
    (((c ^ 2 : ℝ) : ℂ) * z) ^ (1 / 2 : ℂ) = (c : ℂ) * z ^ (1 / 2 : ℂ) := by
  by_cases hz : z = 0; · simp [hz]
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc2.ne') hz),
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hc2 hz, add_mul, Complex.exp_add,
    show (Real.log (c ^ 2) : ℂ) * (1 / 2 : ℂ) = (Real.log c : ℂ) by
      rw [Real.log_pow]; push_cast; ring, ← Complex.ofReal_exp, Real.exp_log hc]

/-- Pointwise scaling law of `hyperbolicAskeyWilsonIntegrand` under positive real `c > 0`. -/
theorem hyperbolicAskeyWilsonIntegrand_scale {c : ℝ} (hc : 0 < c)
    (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) (t : ℝ) :
    hyperbolicAskeyWilsonIntegrand ((c : ℂ) * ω₁) ((c : ℂ) * ω₂)
        (fun j ↦ (c : ℂ) * a j) (c * t) =
      (c : ℂ)⁻¹ * hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t := by
  have hc₀ : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  simp only [hyperbolicAskeyWilsonIntegrand_apply, Complex.ofReal_mul]
  rw [Finset.prod_congr rfl (fun j _ ↦ by
      rw [show (c : ℂ) * a j + Complex.I * ((c : ℂ) * (t : ℂ)) =
            (c : ℂ) * (a j + Complex.I * (t : ℂ)) by ring,
        show (c : ℂ) * a j - Complex.I * ((c : ℂ) * (t : ℂ)) =
            (c : ℂ) * (a j - Complex.I * (t : ℂ)) by ring,
        hyperbolicGamma_scale hc₀, hyperbolicGamma_scale hc₀]),
    show 2 * (Complex.I * ((c : ℂ) * (t : ℂ))) =
      (c : ℂ) * (2 * (Complex.I * (t : ℂ))) by ring, hyperbolicGammaPM_scale hc₀,
    show ((c : ℂ) * ω₁) * ((c : ℂ) * ω₂) = ((c ^ 2 : ℝ) : ℂ) * (ω₁ * ω₂) by push_cast; ring,
    sq_mul_cpow_half hc (ω₁ * ω₂)]
  ring

/-- Positive real scaling invariance of the full real-line integral of
`hyperbolicAskeyWilsonIntegrand`. -/
theorem integral_hyperbolicAskeyWilsonIntegrand_scale {c : ℝ} (hc : 0 < c)
    (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    (∫ t : ℝ, hyperbolicAskeyWilsonIntegrand ((c : ℂ) * ω₁) ((c : ℂ) * ω₂)
        (fun j ↦ (c : ℂ) * a j) t) = ∫ t : ℝ, hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t := by
  set g := hyperbolicAskeyWilsonIntegrand ((c : ℂ) * ω₁) ((c : ℂ) * ω₂) (fun j ↦ (c : ℂ) * a j)
  have h1 : (∫ t : ℝ, g (c * t)) = (c : ℂ)⁻¹ * ∫ t : ℝ, g t := by
    rw [MeasureTheory.Measure.integral_comp_mul_left g c, abs_inv, abs_of_pos hc, real_smul,
      Complex.ofReal_inv]
  have h2 : (∫ t : ℝ, g (c * t)) =
      (c : ℂ)⁻¹ * ∫ t : ℝ, hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t := by
    rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
      (hyperbolicAskeyWilsonIntegrand_scale hc ω₁ ω₂ a)), MeasureTheory.integral_const_mul]
  exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')) (h1.symm.trans h2)

/-- Scaling invariance of `hyperbolicAskeyWilsonRHS` under nonzero complex rescaling `c ≠ 0`. -/
theorem hyperbolicAskeyWilsonRHS_scale {c : ℂ} (hc : c ≠ 0) (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ) :
    hyperbolicAskeyWilsonRHS (c * ω₁) (c * ω₂) (fun j ↦ c * a j) =
      hyperbolicAskeyWilsonRHS ω₁ ω₂ a := by
  rw [hyperbolicAskeyWilsonRHS_def, hyperbolicAskeyWilsonRHS_def,
    Finset.prod_congr rfl (fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ by
      rw [← mul_add, hyperbolicGamma_scale hc]),
    show (∑ j : Fin 4, c * a j) = c * ∑ j : Fin 4, a j by rw [Finset.mul_sum],
    hyperbolicGamma_scale hc]

/-- Nonvanishing of `hyperbolicAskeyWilsonRHS` whenever the numerator `qPochhammerInf` factors of
`a j + a k` (`j < k`), their denominator `qPochhammerInf` factors, and both factors of
`hyperbolicGamma (∑ j, a j) ω₁ ω₂` are nonzero. -/
theorem hyperbolicAskeyWilsonRHS_ne_zero_of_hypotheses {ω₁ ω₂ : ℂ} {a : Fin 4 → ℂ}
    (hnum_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (a j + a k) / ω₂) *
          Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
        (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0)
    (hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (a j + a k) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0)
    (hden_sum₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0) :
    hyperbolicAskeyWilsonRHS ω₁ ω₂ a ≠ 0 := by
  rw [hyperbolicAskeyWilsonRHS_def]
  refine div_ne_zero ?_ (hyperbolicGamma_ne_zero hden_sum₂ hden_sum₁)
  rw [Finset.prod_ne_zero_iff]; intro j _; rw [Finset.prod_ne_zero_iff]; intro k hk
  exact hyperbolicGamma_ne_zero (hnum_pair j k (Finset.mem_Ioi.mp hk))
    (hden_pair j k (Finset.mem_Ioi.mp hk))

private lemma one_add_I_div_one_sub_I : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
  rw [div_eq_iff (by norm_num [Complex.ext_iff]), mul_sub, mul_one, Complex.I_mul_I]; ring

private lemma norm_exp_q_witness :
    ‖Complex.exp (2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I))‖ < 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 + Complex.I) / (1 - Complex.I) =
      -((2 * Real.pi : ℝ) : ℂ) by
    rw [mul_div_assoc, one_add_I_div_one_sub_I]; push_cast; ring_nf; simp [Complex.I_sq],
    Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

private lemma norm_exp_qt_witness :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (1 - Complex.I) / (1 + Complex.I))‖ < 1 := by
  have hdiv : (1 - Complex.I) / (1 + Complex.I) = -Complex.I := by
    rw [div_eq_iff (by norm_num [Complex.ext_iff]), mul_add, mul_one, neg_mul, Complex.I_mul_I]
    ring
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 - Complex.I) / (1 + Complex.I) =
      -((2 * Real.pi : ℝ) : ℂ) by
    rw [mul_div_assoc, hdiv]; push_cast; ring_nf; simp [Complex.I_sq],
    Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Real.exp_lt_one_iff]
  linarith [Real.pi_pos]

private lemma neg_two_pi_I_div_one_add_I_re (z : ℂ) :
    (-2 * (Real.pi : ℂ) * Complex.I * z / (1 + Complex.I)).re = Real.pi * (z.im - z.re) := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * z / (1 + Complex.I) = -((Real.pi : ℂ) * z *
    (1 + Complex.I)) by rw [div_eq_iff (by norm_num [Complex.ext_iff])]; ring_nf; simp]
  simp [Complex.mul_re]; ring

private lemma neg_two_pi_I_div_one_sub_I_add_q_re (z : ℂ) :
    (-2 * (Real.pi : ℂ) * Complex.I * z / (1 - Complex.I) +
        2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I)).re =
      Real.pi * (z.re + z.im - 2) := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * z / (1 - Complex.I) = (Real.pi : ℂ) * z *
      (1 - Complex.I) by rw [div_eq_iff (by norm_num [Complex.ext_iff])]; ring_nf; simp,
    show 2 * (Real.pi : ℂ) * Complex.I * (1 + Complex.I) / (1 - Complex.I) = -((2 * Real.pi : ℝ) :
      ℂ) by rw [mul_div_assoc, one_add_I_div_one_sub_I]; push_cast; ring_nf; simp [Complex.I_sq]]
  simp [Complex.add_re, Complex.mul_re]; ring

private lemma qPoch_qt_ne_zero_of_im_lt_re {z : ℂ} (hz : z.im < z.re) :
    TauCeti.qPochhammerInf (Complex.exp (-2 * Real.pi * Complex.I * z / (1 + Complex.I)))
      (Complex.exp (-2 * Real.pi * Complex.I * (1 - Complex.I) / (1 + Complex.I))) ≠ 0 := by
  apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one norm_exp_qt_witness
  rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_two_pi_I_div_one_add_I_re]
  nlinarith [Real.pi_pos]

private lemma qPoch_q_ne_zero_of_re_add_im_lt_two {z : ℂ} (hz : z.re + z.im < 2) :
    TauCeti.qPochhammerInf (Complex.exp (-2 * Real.pi * Complex.I * z / (1 - Complex.I)) *
        Complex.exp (2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I)))
      (Complex.exp (2 * Real.pi * Complex.I * (1 + Complex.I) / (1 - Complex.I))) ≠ 0 := by
  apply TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one norm_exp_q_witness
  rw [← Complex.exp_add, Complex.norm_exp, Real.exp_lt_one_iff,
    neg_two_pi_I_div_one_sub_I_add_q_re]; nlinarith [Real.pi_pos]

/-- Joint non-vacuity witness for `hyperbolicAskeyWilson_integral`: the parameters
$\omega_1 = 1 + i$, $\omega_2 = 1 - i$, and $a_j = 1/4$ satisfy every hypothesis of
`hyperbolicAskeyWilson_integral` as well as `hyperbolicAskeyWilsonRHS ω₁ ω₂ a ≠ 0`, proved
strictly under standard Lean axioms. -/
theorem exists_hyperbolicAskeyWilson_hypotheses :
    ∃ (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ),
      0 < (ω₁ / ω₂).im ∧ 0 < ω₁.re ∧ 0 < ω₂.re ∧ (∀ j : Fin 4, 0 < (a j).re) ∧
      ((∑ j : Fin 4, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0 ∧
      (∀ j k : Fin 4, j < k →
        TauCeti.qPochhammerInf
          (Complex.exp (-2 * Real.pi * Complex.I * (a j + a k) / ω₁))
          (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) ∧
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 ∧
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₂) *
          Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
        (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0 ∧
      hyperbolicAskeyWilsonRHS ω₁ ω₂ a ≠ 0 := by
  refine ⟨1 + Complex.I, 1 - Complex.I, fun _ ↦ (1 / 4 : ℂ), ?_, by norm_num, by norm_num,
    fun _ ↦ by norm_num, ?_, fun _ _ _ ↦ qPoch_qt_ne_zero_of_im_lt_re (by norm_num),
    qPoch_qt_ne_zero_of_im_lt_re (by simp), qPoch_q_ne_zero_of_re_add_im_lt_two (by simp), ?_⟩
  · rw [one_add_I_div_one_sub_I, Complex.I_im]; exact zero_lt_one
  · have hsum : ∑ _j : Fin 4, (1 / 4 : ℂ) = 1 := by simp
    have hprod : (1 + Complex.I) * (1 - Complex.I) = 2 := by ring_nf; norm_num [Complex.I_sq]
    rw [hsum, show (1 : ℂ) - (1 + Complex.I + (1 - Complex.I)) = -1 by ring, hprod]; norm_num
  · exact hyperbolicAskeyWilsonRHS_ne_zero_of_hypotheses
      (fun _ _ _ ↦ qPoch_q_ne_zero_of_re_add_im_lt_two (by norm_num))
      (fun _ _ _ ↦ qPoch_qt_ne_zero_of_im_lt_re (by norm_num))
      (qPoch_qt_ne_zero_of_im_lt_re (by simp))
      (qPoch_q_ne_zero_of_re_add_im_lt_two (by simp))

end PropertiesAndNonvacuity

/-! ### Hypothesis sharpness when the balancing condition fails -/

section SharpnessCounterexample

private lemma two_mul_norm_sin (w : ℂ) :
    2 * ‖Complex.sin w‖ = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ := by
  have h : ‖(2 : ℂ) * Complex.sin w‖ =
      ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I‖ := by
    rw [Complex.two_sin w]
  simpa [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] using h

private lemma norm_sin_le_exp_abs_im (w : ℂ) :
    ‖Complex.sin w‖ ≤ (Real.exp |w.im| + Real.exp (-|w.im|)) / 2 := by
  have h2 := two_mul_norm_sin w
  have hle : ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ ≤
      Real.exp |w.im| + Real.exp (-|w.im|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, Complex.norm_exp, show (-w * Complex.I).re = w.im by simp,
      show (w * Complex.I).re = -w.im by simp]
    cases abs_choice w.im with | inl h => rw [h] | inr h => rw [h, neg_neg, add_comm]
  linarith

private lemma exp_abs_im_sub_le_norm_sin (w : ℂ) :
    (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 ≤ ‖Complex.sin w‖ := by
  have h2 := two_mul_norm_sin w
  have habs : Real.exp |w.im| - Real.exp (-|w.im|) ≤ |Real.exp w.im - Real.exp (-w.im)| := by
    cases le_total 0 w.im with
    | inl h =>
      rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    | inr h =>
      rw [abs_of_nonpos h, neg_neg, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  have hle : |Real.exp w.im - Real.exp (-w.im)| ≤
      ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ := by
    rw [show |Real.exp w.im - Real.exp (-w.im)| =
        |‖Complex.exp (-w * Complex.I)‖ - ‖Complex.exp (w * Complex.I)‖| by
      rw [Complex.norm_exp, Complex.norm_exp, show (-w * Complex.I).re = w.im by simp,
        show (w * Complex.I).re = -w.im by simp]]
    exact abs_norm_sub_norm_le _ _
  linarith [habs.trans hle]

private lemma sin_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Complex.sin w ≠ 0 := by
  intro h0
  linarith [exp_abs_im_sub_le_norm_sin w,
    show (0 : ℝ) < (Real.exp |w.im| - Real.exp (-|w.im|)) / 2 by
      linarith [Real.exp_lt_exp.mpr (by linarith [abs_pos.mpr hw] : -|w.im| < |w.im|)],
    show ‖Complex.sin w‖ = 0 by rw [h0, norm_zero]]

private lemma sin_ne_zero_of_exp_neg_two_im_ne_one {z : ℂ}
    (hz : Complex.exp (-2 * z * Complex.I) ≠ 1) : Complex.sin z ≠ 0 := by
  intro h0; have h0' : 2 * Complex.sin z = 0 := by rw [h0, mul_zero]
  rw [Complex.two_sin] at h0'
  have hzero : Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I) = 0 := by
    simpa [mul_assoc, Complex.I_mul_I] using congrArg (· * (-Complex.I)) h0'
  exact hz (by rw [show -2 * z * Complex.I = -z * Complex.I - z * Complex.I by ring,
    Complex.exp_sub, sub_eq_zero.mp hzero, div_self (Complex.exp_ne_zero _)])

private lemma hyperbolicGamma_add_two_I (w : ℂ)
    (hw : Complex.exp (-2 * Real.pi * Complex.I * (w - (1 - Complex.I)) / (1 + Complex.I)) ≠ 1) :
    hyperbolicGamma (w + 2 * Complex.I) (1 + Complex.I) (1 - Complex.I) =
      (-Complex.sin (Real.pi * w / (1 - Complex.I)) /
        Complex.sin (Real.pi * (w - (1 - Complex.I)) / (1 + Complex.I))) *
        hyperbolicGamma w (1 + Complex.I) (1 - Complex.I) := by
  have hω : 0 < ((1 + Complex.I) / (1 - Complex.I)).im := by
    rw [one_add_I_div_one_sub_I, Complex.I_im]; exact zero_lt_one
  have h1pI : (1 + Complex.I) ≠ 0 := by norm_num [Complex.ext_iff]
  have hshift2 := hyperbolicGamma_add_omega₂ hω (by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (w + 2 * Complex.I) / (1 + Complex.I) =
      -2 * Real.pi * Complex.I * (w - (1 - Complex.I)) / (1 + Complex.I) +
        -(2 * Real.pi * Complex.I) by field_simp [h1pI]; ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]; exact hw)
  have hsin_ne : Complex.sin (Real.pi * (w - (1 - Complex.I)) / (1 + Complex.I)) ≠ 0 :=
    sin_ne_zero_of_exp_neg_two_im_ne_one (by convert hw using 2; ring)
  rw [show (w + 2 * Complex.I) + (1 - Complex.I) = w + (1 + Complex.I) by ring,
    hyperbolicGamma_add_omega₁ w hω,
    show Complex.sin (Real.pi * (w + 2 * Complex.I) / (1 + Complex.I)) =
      -Complex.sin (Real.pi * (w - (1 - Complex.I)) / (1 + Complex.I)) by
      rw [show (Real.pi : ℂ) * (w + 2 * Complex.I) / (1 + Complex.I) =
        Real.pi * (w - (1 - Complex.I)) / (1 + Complex.I) + Real.pi by field_simp [h1pI]; ring,
        Complex.sin_add_pi]] at hshift2
  have hdiv : hyperbolicGamma (w + 2 * Complex.I) (1 + Complex.I) (1 - Complex.I) =
      (2 * Complex.sin (Real.pi * w / (1 - Complex.I)) *
        hyperbolicGamma w (1 + Complex.I) (1 - Complex.I)) /
      (2 * -Complex.sin (Real.pi * (w - (1 - Complex.I)) / (1 + Complex.I))) :=
    eq_div_of_mul_eq (by simp [hsin_ne]) ((mul_comm _ _).trans hshift2.symm)
  rw [hdiv]; field_simp [hsin_ne]

private lemma hyperbolicGamma_sub_two_I (w : ℂ)
    (hw₁ : Complex.exp (-2 * Real.pi * Complex.I * w / (1 + Complex.I)) ≠ 1)
    (hw₂ : Complex.sin (Real.pi * (w - (1 + Complex.I)) / (1 - Complex.I)) ≠ 0) :
    hyperbolicGamma (w - 2 * Complex.I) (1 + Complex.I) (1 - Complex.I) =
      (-Complex.sin (Real.pi * w / (1 + Complex.I)) /
        Complex.sin (Real.pi * (w - (1 + Complex.I)) / (1 - Complex.I))) *
        hyperbolicGamma w (1 + Complex.I) (1 - Complex.I) := by
  have h1pI : (1 + Complex.I) ≠ 0 := by norm_num [Complex.ext_iff]
  have h1mI : (1 - Complex.I) ≠ 0 := by norm_num [Complex.ext_iff]
  have hplus := hyperbolicGamma_add_two_I (w - 2 * Complex.I) (by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((w - 2 * Complex.I) - (1 - Complex.I)) /
          (1 + Complex.I) =
        -2 * Real.pi * Complex.I * w / (1 + Complex.I) + 2 * Real.pi * Complex.I by
          field_simp [h1pI]; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact hw₁)
  rw [show (w - 2 * Complex.I) + 2 * Complex.I = w by ring,
    show Complex.sin (Real.pi * (w - 2 * Complex.I) / (1 - Complex.I)) =
      -Complex.sin (Real.pi * (w - (1 + Complex.I)) / (1 - Complex.I)) by
      rw [show (Real.pi : ℂ) * (w - 2 * Complex.I) / (1 - Complex.I) =
        Real.pi * (w - (1 + Complex.I)) / (1 - Complex.I) + Real.pi by field_simp [h1mI]; ring,
        Complex.sin_add_pi],
    show Complex.sin (Real.pi * ((w - 2 * Complex.I) - (1 - Complex.I)) / (1 + Complex.I)) =
      -Complex.sin (Real.pi * w / (1 + Complex.I)) by
      rw [show (Real.pi : ℂ) * ((w - 2 * Complex.I) - (1 - Complex.I)) / (1 + Complex.I) =
        Real.pi * w / (1 + Complex.I) - Real.pi by field_simp [h1pI]; ring,
        Complex.sin_sub_pi],
    neg_neg, div_neg, ← neg_div] at hplus
  have hsin_w_ne : Complex.sin (Real.pi * w / (1 + Complex.I)) ≠ 0 :=
    sin_ne_zero_of_exp_neg_two_im_ne_one (by convert hw₁ using 2; ring)
  rw [eq_div_of_mul_eq (div_ne_zero (neg_ne_zero.mpr hw₂) hsin_w_ne)
    ((mul_comm _ _).trans hplus.symm)]
  field_simp [hw₂, hsin_w_ne]

private lemma norm_sin_ratio_ge_half {u v : ℂ} (huv : |u.im| = |v.im|) (hu : 1 ≤ |u.im|) :
    (1 / 2 : ℝ) ≤ ‖Complex.sin u‖ / ‖Complex.sin v‖ := by
  have hv_pos : 0 < ‖Complex.sin v‖ :=
    norm_pos_iff.mpr (sin_ne_zero_of_im_ne_zero fun h0 ↦ by rw [h0, abs_zero] at huv; linarith)
  have hlow := exp_abs_im_sub_le_norm_sin u
  have hup := norm_sin_le_exp_abs_im v; rw [← huv] at hup
  have hexp_pos : 0 < Real.exp |u.im| := Real.exp_pos _
  have hlt : Real.exp (-2 : ℝ) ≤ (1 / 3 : ℝ) := by
    have hed := Real.exp_neg_one_lt_d9
    rw [show (-2 : ℝ) = -1 + -1 by ring, Real.exp_add]; nlinarith [Real.exp_pos (-1 : ℝ)]
  have hexp1 : Real.exp (-2 * |u.im|) ≤ 1 / 3 := (Real.exp_le_exp.mpr (by linarith)).trans hlt
  have hle3 : 3 * Real.exp (-|u.im|) ≤ Real.exp |u.im| := by
    rw [show Real.exp (-|u.im|) = Real.exp |u.im| * Real.exp (-2 * |u.im|) by
      rw [← Real.exp_add]; congr 1; ring]; nlinarith
  rw [le_div_iff₀ hv_pos]; linarith

private lemma norm_sin_ratio_le_two_mul_exp_neg_pi {u v : ℂ}
    (hdiff : |v.im| = |u.im| + Real.pi) (hu : 1 / 2 ≤ |u.im|) :
    ‖Complex.sin u‖ / ‖Complex.sin v‖ ≤ 2 * Real.exp (-Real.pi) := by
  have hv_pos : 0 < ‖Complex.sin v‖ := norm_pos_iff.mpr (sin_ne_zero_of_im_ne_zero
    fun h0 ↦ by rw [h0, abs_zero] at hdiff; linarith [Real.pi_pos])
  have hup := norm_sin_le_exp_abs_im u
  have hlow := exp_abs_im_sub_le_norm_sin v; rw [hdiff] at hlow
  have hlt2 : Real.exp (-2 : ℝ) ≤ 0.14 := by
    have he := Real.exp_neg_one_lt_d9
    rw [show (-2 : ℝ) = -1 + -1 by ring, Real.exp_add]; nlinarith [Real.exp_pos (-1 : ℝ)]
  have heu : Real.exp (-2 * |u.im|) ≤ 0.3678794412 :=
    (Real.exp_le_exp.mpr (by linarith)).trans Real.exp_neg_one_lt_d9.le
  have hev : Real.exp (-2 * (|u.im| + Real.pi)) ≤ 0.14 :=
    (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])).trans hlt2
  have hprod : Real.exp |u.im| + Real.exp (-|u.im|) ≤
      2 * Real.exp (-Real.pi) *
        (Real.exp (|u.im| + Real.pi) - Real.exp (-(|u.im| + Real.pi))) := by
    have hmul_pos : 0 < Real.exp |u.im| := Real.exp_pos _
    rw [mul_sub, mul_assoc (2 : ℝ), show Real.exp (-Real.pi) * Real.exp (|u.im| + Real.pi) =
        Real.exp |u.im| by rw [← Real.exp_add]; congr 1; ring,
      mul_assoc (2 : ℝ), show Real.exp (-Real.pi) * Real.exp (-(|u.im| + Real.pi)) =
        Real.exp |u.im| * Real.exp (-2 * (|u.im| + Real.pi)) by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      show Real.exp (-|u.im|) = Real.exp |u.im| * Real.exp (-2 * |u.im|) by
        rw [← Real.exp_add]; congr 1; ring]
    nlinarith
  rw [div_le_iff₀ hv_pos]; nlinarith [Real.exp_pos (-Real.pi)]

private lemma im_pi_div_one_sub_I (z : ℂ) :
    ((Real.pi : ℂ) * z / (1 - Complex.I)).im = Real.pi * (z.re + z.im) / 2 := by
  rw [show (Real.pi : ℂ) * z / (1 - Complex.I) = (Real.pi : ℂ) * z * (1 + Complex.I) / 2 by
    rw [div_eq_div_iff (by norm_num [Complex.ext_iff]) (by norm_num)]
    ring_nf; simp [Complex.I_sq]; ring]
  simp [Complex.div_ofNat_im, Complex.mul_im]; ring

private lemma im_pi_div_one_add_I (z : ℂ) :
    ((Real.pi : ℂ) * z / (1 + Complex.I)).im = Real.pi * (z.im - z.re) / 2 := by
  rw [show (Real.pi : ℂ) * z / (1 + Complex.I) = (Real.pi : ℂ) * z * (1 - Complex.I) / 2 by
    rw [div_eq_div_iff (by norm_num [Complex.ext_iff]) (by norm_num)]
    ring_nf; simp [Complex.I_sq]; ring]
  simp [Complex.div_ofNat_im, Complex.mul_im]; ring

private lemma cexp_qt_ne_one_of_im_ne_re {z : ℂ} (hz : z.im ≠ z.re) :
    Complex.exp (-2 * Real.pi * Complex.I * z / (1 + Complex.I)) ≠ 1 := by
  intro h1; have hn := congrArg norm h1
  rw [Complex.norm_exp, norm_one, Real.exp_eq_one_iff, neg_two_pi_I_div_one_add_I_re] at hn
  rcases mul_eq_zero.mp hn with hpi | hsub
  · linarith [Real.pi_pos]
  · exact hz (sub_eq_zero.mp hsub)

private lemma q_pos_shift_bound {r : ℝ} (hr : 1 / 4 ≤ r) :
    let q := -Complex.sin (Real.pi * (2 * (Complex.I * (r : ℂ))) / (1 - Complex.I)) /
        Complex.sin (Real.pi * (2 * (Complex.I * (r : ℂ)) - (1 - Complex.I)) / (1 + Complex.I))
    q ≠ 0 ∧ ‖q‖ ≤ 2 * Real.exp (-Real.pi) := by
  intro q; have hpi3 := Real.pi_gt_three
  have hu : ((Real.pi : ℂ) * (2 * (Complex.I * (r : ℂ))) / (1 - Complex.I)).im = Real.pi * r := by
    rw [im_pi_div_one_sub_I]; simp; ring
  have hv : ((Real.pi : ℂ) * (2 * (Complex.I * (r : ℂ)) - (1 - Complex.I)) /
      (1 + Complex.I)).im = Real.pi * (r + 1) := by rw [im_pi_div_one_add_I]; simp; ring
  refine ⟨div_ne_zero (neg_ne_zero.mpr (sin_ne_zero_of_im_ne_zero (by rw [hu]; positivity)))
    (sin_ne_zero_of_im_ne_zero (by rw [hv]; positivity)), ?_⟩
  simp only [q, norm_div, norm_neg]
  exact norm_sin_ratio_le_two_mul_exp_neg_pi
    (by rw [hu, hv, abs_of_pos (by positivity), abs_of_pos (by positivity)]; ring)
    (by rw [hu, abs_of_pos (by positivity)]; nlinarith [Real.pi_pos])

private lemma q_neg_shift_bound {r : ℝ} (hr : 1 / 4 ≤ r) :
    let q := -Complex.sin (Real.pi * -(2 * (Complex.I * (r : ℂ))) / (1 + Complex.I)) /
        Complex.sin (Real.pi * (-(2 * (Complex.I * (r : ℂ))) - (1 + Complex.I)) / (1 - Complex.I))
    q ≠ 0 ∧ ‖q‖ ≤ 2 * Real.exp (-Real.pi) := by
  intro q; have hpi3 := Real.pi_gt_three
  have hu : ((Real.pi : ℂ) * -(2 * (Complex.I * (r : ℂ))) / (1 + Complex.I)).im =
      -(Real.pi * r) := by rw [im_pi_div_one_add_I]; simp; ring
  have hv : ((Real.pi : ℂ) * (-(2 * (Complex.I * (r : ℂ))) - (1 + Complex.I)) /
      (1 - Complex.I)).im = -(Real.pi * (r + 1)) := by rw [im_pi_div_one_sub_I]; simp; ring
  refine ⟨div_ne_zero
    (neg_ne_zero.mpr (sin_ne_zero_of_im_ne_zero (by rw [hu]; nlinarith [Real.pi_pos])))
    (sin_ne_zero_of_im_ne_zero (by rw [hv]; nlinarith [Real.pi_pos])), ?_⟩
  simp only [q, norm_div, norm_neg]
  exact norm_sin_ratio_le_two_mul_exp_neg_pi (by rw [hu, hv, abs_neg, abs_neg,
    abs_of_pos (by positivity), abs_of_pos (by positivity)]; ring)
    (by rw [hu, abs_neg, abs_of_pos (by positivity)]; nlinarith [Real.pi_pos])

private lemma integrand_shift_two_norm {s : ℝ} (hs : 1 / 4 ≤ s) :
    2 * ‖hyperbolicAskeyWilsonIntegrand (1 + Complex.I) (1 - Complex.I)
        (fun _ ↦ 1 - Complex.I) s‖ ≤
      ‖hyperbolicAskeyWilsonIntegrand (1 + Complex.I) (1 - Complex.I)
        (fun _ ↦ 1 - Complex.I) (s + 2)‖ := by
  set ω₁ : ℂ := 1 + Complex.I; set ω₂ : ℂ := 1 - Complex.I
  set a : Fin 4 → ℂ := fun _ ↦ 1 - Complex.I; set f := hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a
  by_cases hf0 : f s = 0; · rw [hf0, norm_zero, mul_zero]; exact norm_nonneg _
  have hden_s_ne : hyperbolicGammaPM (2 * (Complex.I * (s : ℂ))) ω₁ ω₂ ≠ 0 := fun h0 ↦
    hf0 (by simp [f, hyperbolicAskeyWilsonIntegrand_apply, h0])
  have hgp := hyperbolicGamma_add_two_I (1 - Complex.I + Complex.I * (s : ℂ)) (by
    rw [show 1 - Complex.I + Complex.I * (s : ℂ) - (1 - Complex.I) = Complex.I * (s : ℂ) by ring]
    exact cexp_qt_ne_one_of_im_ne_re (by simp; linarith))
  have hgm := hyperbolicGamma_sub_two_I (1 - Complex.I - Complex.I * (s : ℂ))
    (cexp_qt_ne_one_of_im_ne_re (by simp; linarith))
    (sin_ne_zero_of_im_ne_zero (by rw [im_pi_div_one_sub_I]; simp; nlinarith [Real.pi_pos]))
  set rp : ℂ := -Complex.sin (Real.pi * (1 - Complex.I + Complex.I * (s : ℂ)) / ω₂) /
      Complex.sin (Real.pi * (1 - Complex.I + Complex.I * (s : ℂ) - ω₂) / ω₁)
  set rm : ℂ := -Complex.sin (Real.pi * (1 - Complex.I - Complex.I * (s : ℂ)) / ω₁) /
      Complex.sin (Real.pi * ((1 - Complex.I - Complex.I * (s : ℂ)) - ω₁) / ω₂)
  have hnum_eq : (∏ j : Fin 4, hyperbolicGamma (a j + Complex.I * ((s + 2 : ℝ) : ℂ)) ω₁ ω₂ *
        hyperbolicGamma (a j - Complex.I * ((s + 2 : ℝ) : ℂ)) ω₁ ω₂) = (rp * rm) ^ 4 *
      ∏ j : Fin 4, hyperbolicGamma (a j + Complex.I * (s : ℂ)) ω₁ ω₂ *
        hyperbolicGamma (a j - Complex.I * (s : ℂ)) ω₁ ω₂ := by
    simp only [a, Finset.prod_const, Finset.card_fin]
    rw [show 1 - Complex.I + Complex.I * ((s + 2 : ℝ) : ℂ) =
        (1 - Complex.I + Complex.I * (s : ℂ)) + 2 * Complex.I by push_cast; ring,
      show 1 - Complex.I - Complex.I * ((s + 2 : ℝ) : ℂ) =
        (1 - Complex.I - Complex.I * (s : ℂ)) - 2 * Complex.I by push_cast; ring, hgp, hgm]
    ring
  set q1 : ℂ := -Complex.sin (Real.pi * (2 * (Complex.I * (s : ℂ))) / ω₂) /
      Complex.sin (Real.pi * (2 * (Complex.I * (s : ℂ)) - ω₂) / ω₁)
  set q2 : ℂ := -Complex.sin (Real.pi * (2 * (Complex.I * ((s + 1 : ℝ) : ℂ))) / ω₂) /
      Complex.sin (Real.pi * (2 * (Complex.I * ((s + 1 : ℝ) : ℂ)) - ω₂) / ω₁)
  set q3 : ℂ := -Complex.sin (Real.pi * -(2 * (Complex.I * (s : ℂ))) / ω₁) /
      Complex.sin (Real.pi * (-(2 * (Complex.I * (s : ℂ))) - ω₁) / ω₂)
  set q4 : ℂ := -Complex.sin (Real.pi * -(2 * (Complex.I * ((s + 1 : ℝ) : ℂ))) / ω₁) /
      Complex.sin (Real.pi * (-(2 * (Complex.I * ((s + 1 : ℝ) : ℂ))) - ω₁) / ω₂)
  have hd_eq : hyperbolicGammaPM (2 * (Complex.I * ((s + 2 : ℝ) : ℂ))) ω₁ ω₂ =
      (q1 * q2 * q3 * q4) * hyperbolicGammaPM (2 * (Complex.I * (s : ℂ))) ω₁ ω₂ := by
    rw [hyperbolicGammaPM_def, hyperbolicGammaPM_def, show 2 * (Complex.I * ((s + 2 : ℝ) : ℂ)) =
        (2 * (Complex.I * (s : ℂ)) + 2 * Complex.I) + 2 * Complex.I by push_cast; ring,
      show -(2 * (Complex.I * (s : ℂ)) + 2 * Complex.I + 2 * Complex.I) =
        (-(2 * (Complex.I * (s : ℂ))) - 2 * Complex.I) - 2 * Complex.I by ring,
      hyperbolicGamma_add_two_I _ (cexp_qt_ne_one_of_im_ne_re (by simp; linarith)),
      hyperbolicGamma_add_two_I _ (cexp_qt_ne_one_of_im_ne_re (by simp; linarith)),
      hyperbolicGamma_sub_two_I _ (cexp_qt_ne_one_of_im_ne_re (by simp; linarith))
        (sin_ne_zero_of_im_ne_zero (by rw [im_pi_div_one_sub_I]; simp; nlinarith [Real.pi_pos])),
      hyperbolicGamma_sub_two_I _ (cexp_qt_ne_one_of_im_ne_re (by simp; linarith))
        (sin_ne_zero_of_im_ne_zero (by rw [im_pi_div_one_sub_I]; simp; nlinarith [Real.pi_pos])),
      ← show 2 * (Complex.I * ((s + 1 : ℝ) : ℂ)) =
        2 * (Complex.I * (s : ℂ)) + 2 * Complex.I by push_cast; ring,
      ← show -(2 * (Complex.I * ((s + 1 : ℝ) : ℂ))) =
        -(2 * (Complex.I * (s : ℂ))) - 2 * Complex.I by push_cast; ring]
    ring
  obtain ⟨hq1_ne, hq1_le⟩ := q_pos_shift_bound hs
  obtain ⟨hq2_ne, hq2_le⟩ := q_pos_shift_bound (by linarith : 1 / 4 ≤ s + 1)
  obtain ⟨hq3_ne, hq3_le⟩ := q_neg_shift_bound hs
  obtain ⟨hq4_ne, hq4_le⟩ := q_neg_shift_bound (by linarith : 1 / 4 ≤ s + 1)
  have hq_ne : q1 * q2 * q3 * q4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq1_ne hq2_ne) hq3_ne) hq4_ne
  have hf_eq : f (s + 2) = ((rp * rm) ^ 4 / (q1 * q2 * q3 * q4)) * f s := by
    simp only [f, hyperbolicAskeyWilsonIntegrand_apply]; rw [hnum_eq, hd_eq]
    field_simp [hden_s_ne, hq_ne]
  have hrp_eq_one : ‖rp‖ = 1 := by
    have hsin_eq : Complex.sin (Real.pi * (1 - Complex.I + Complex.I * (s : ℂ)) / ω₂) =
        starRingEnd ℂ
          (Complex.sin (Real.pi * (1 - Complex.I + Complex.I * (s : ℂ) - ω₂) / ω₁)) := by
      rw [show (Real.pi : ℂ) * (1 - Complex.I + Complex.I * (s : ℂ)) / ω₂ = (Real.pi : ℂ) -
          starRingEnd ℂ (Real.pi * (1 - Complex.I + Complex.I * (s : ℂ) - ω₂) / ω₁) by
        simp only [ω₁, ω₂, map_div₀, map_mul, map_sub, map_add, map_one, Complex.conj_I,
          Complex.conj_ofReal]
        rw [eq_sub_iff_add_eq, show (1 : ℂ) + -Complex.I = 1 - Complex.I by ring, ← add_div,
          div_eq_iff (by norm_num [Complex.ext_iff])]; ring,
        Complex.sin_pi_sub, Complex.sin_conj]
    simp only [rp, norm_div, norm_neg, hsin_eq, Complex.norm_conj]
    exact div_self (norm_ne_zero_iff.mpr (sin_ne_zero_of_im_ne_zero
      (by rw [im_pi_div_one_add_I]; simp [ω₂]; nlinarith [Real.pi_pos])))
  have hrm_ge : (1 / 2 : ℝ) ≤ ‖rm‖ := by
    simp only [rm, norm_div, norm_neg]
    refine norm_sin_ratio_ge_half (by rw [im_pi_div_one_add_I, im_pi_div_one_sub_I]; simp [ω₁]) ?_
    rw [im_pi_div_one_add_I, show (1 - Complex.I - Complex.I * (s : ℂ)).im -
        (1 - Complex.I - Complex.I * (s : ℂ)).re = -(s + 2) by simp; ring,
      abs_of_nonpos (by nlinarith [Real.pi_pos])]; nlinarith [Real.pi_gt_three]
  have hq_prod_le : ‖q1 * q2 * q3 * q4‖ ≤ 16 * Real.exp (-4 * Real.pi) := by
    rw [norm_mul, norm_mul, norm_mul, show 16 * Real.exp (-4 * Real.pi) =
        (2 * Real.exp (-Real.pi)) ^ 4 by rw [mul_pow, ← Real.exp_natCast_mul]; norm_num]
    linarith [mul_le_mul (mul_le_mul hq1_le hq2_le (norm_nonneg _) (by positivity))
      (mul_le_mul hq3_le hq4_le (norm_nonneg _) (by positivity)) (by positivity) (by positivity),
      show (2 * Real.exp (-Real.pi)) * (2 * Real.exp (-Real.pi)) *
        ((2 * Real.exp (-Real.pi)) * (2 * Real.exp (-Real.pi))) =
        (2 * Real.exp (-Real.pi)) ^ 4 by ring]
  have hnum_ge : (1 / 16 : ℝ) ≤ ‖(rp * rm) ^ 4‖ := by
    rw [norm_pow, norm_mul, hrp_eq_one, one_mul]
    linarith [pow_le_pow_left₀ (by norm_num) hrm_ge 4, show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
  have hexp_12 : (4096 : ℝ) ≤ Real.exp (4 * Real.pi) := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      have hmul := mul_lt_mul_of_pos_right Real.exp_neg_one_lt_half (Real.exp_pos 1)
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero 1)] at hmul; linarith
    have hpow := pow_le_pow_left₀ (by norm_num) he2 12
    rw [← Real.exp_natCast_mul] at hpow; norm_num at hpow
    exact hpow.trans (Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three]))
  have hratio_ge : 2 ≤ ‖(rp * rm) ^ 4 / (q1 * q2 * q3 * q4)‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hq_ne)]
    have hinv : 16 * Real.exp (-4 * Real.pi) * Real.exp (4 * Real.pi) = 16 := by
      rw [mul_assoc, ← Real.exp_add]; simp
    nlinarith [hq_prod_le, hexp_12, hinv, Real.exp_pos (-4 * Real.pi)]
  rw [hf_eq, norm_mul]; exact mul_le_mul_of_nonneg_right hratio_ge (norm_nonneg _)

private lemma continuousOn_hyperbolicGamma_witness {z : ℝ → ℂ} {K : Set ℝ} (hz : Continuous z)
    (hden : ∀ t ∈ K,
      TauCeti.qPochhammerInf (Complex.exp (-2 * Real.pi * Complex.I * z t / (1 + Complex.I)))
        (Complex.exp (-2 * Real.pi * Complex.I * (1 - Complex.I) / (1 + Complex.I))) ≠ 0) :
    ContinuousOn (fun t : ℝ ↦ hyperbolicGamma (z t) (1 + Complex.I) (1 - Complex.I)) K := by
  have hB : Continuous fun t : ℝ ↦ bernoulliTwoTwo (z t) (1 + Complex.I) (1 - Complex.I) := by
    simp_rw [bernoulliTwoTwo_def]
    exact (((hz.pow 2).sub (hz.mul continuous_const)).div_const _).add continuous_const
  simp_rw [hyperbolicGamma_def]
  refine ((Complex.continuous_exp.comp (continuous_const.mul hB)).mul
    ((TauCeti.continuous_qPochhammerInf_left norm_exp_q_witness).comp
      ((Complex.continuous_exp.comp ((continuous_const.mul hz).div_const _)).mul
        continuous_const))).continuousOn.div
    ((TauCeti.continuous_qPochhammerInf_left norm_exp_qt_witness).comp
      (Complex.continuous_exp.comp ((continuous_const.mul hz).div_const _))).continuousOn hden

private lemma witness_integrand_lower_bound_Icc :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      c ≤ ‖hyperbolicAskeyWilsonIntegrand (1 + Complex.I) (1 - Complex.I)
        (fun _ ↦ 1 - Complex.I) t‖ := by
  set ω₁ : ℂ := 1 + Complex.I; set ω₂ : ℂ := 1 - Complex.I
  set a : Fin 4 → ℂ := fun _ ↦ 1 - Complex.I; set K : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4)
  set f := hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a
  have hden_pos : ∀ t ∈ K, TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (1 - Complex.I + Complex.I * (t : ℂ)) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 :=
    fun _ ht ↦ qPoch_qt_ne_zero_of_im_lt_re (by simp; linarith [ht.2])
  have hden_neg : ∀ t ∈ K, TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (1 - Complex.I - Complex.I * (t : ℂ)) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 :=
    fun _ ht ↦ qPoch_qt_ne_zero_of_im_lt_re (by simp; linarith [ht.1])
  have hden_2p : ∀ t ∈ K, TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (2 * (Complex.I * (t : ℂ))) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 := fun t ht ↦ by
    apply TauCeti.qPochhammerInf_ne_zero norm_exp_qt_witness; intro k h1
    have hnorm := congrArg norm h1
    rw [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp, norm_one,
      show (-2 * (Real.pi : ℂ) * Complex.I * (2 * (Complex.I * (t : ℂ))) / ω₁).re =
        2 * Real.pi * t by rw [neg_two_pi_I_div_one_add_I_re]; simp; ring,
      show (-2 * (Real.pi : ℂ) * Complex.I * ω₂ / ω₁).re = -2 * Real.pi by
        rw [neg_two_pi_I_div_one_add_I_re]; simp [ω₂]; ring,
      ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_eq_one_iff] at hnorm
    have htk : t = (k : ℝ) := by
      rcases mul_eq_zero.mp (show 2 * Real.pi * (t - k) = 0 by linarith) with hpi | _ <;>
        linarith [Real.pi_pos]
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num at htk; linarith [ht.1]
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
      linarith [ht.2]
  have hden_2m : ∀ t ∈ K, TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * -(2 * (Complex.I * (t : ℂ))) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 :=
    fun _ ht ↦ qPoch_qt_ne_zero_of_im_lt_re (by simp; linarith [ht.1])
  have hgPM_ne : ∀ t ∈ K, hyperbolicGammaPM (2 * (Complex.I * (t : ℂ))) ω₁ ω₂ ≠ 0 := fun t ht ↦ by
    rw [hyperbolicGammaPM_def]; exact mul_ne_zero
      (hyperbolicGamma_ne_zero (qPoch_q_ne_zero_of_re_add_im_lt_two (by simp; linarith [ht.2]))
        (hden_2p t ht))
      (hyperbolicGamma_ne_zero (qPoch_q_ne_zero_of_re_add_im_lt_two (by simp; linarith [ht.1]))
        (hden_2m t ht))
  have hf_ne : ∀ t ∈ K, f t ≠ 0 := fun t ht ↦ by
    simp only [f, hyperbolicAskeyWilsonIntegrand_apply]
    refine div_ne_zero (div_ne_zero ?_ (hgPM_ne t ht)) (mul_ne_zero (by norm_num)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl (mul_ne_zero
        (by norm_num [ω₁, Complex.ext_iff]) (by norm_num [ω₂, Complex.ext_iff])))))
    rw [Finset.prod_ne_zero_iff]; intro _ _; exact mul_ne_zero
      (hyperbolicGamma_ne_zero
        (qPoch_q_ne_zero_of_re_add_im_lt_two (by simp [a]; linarith [ht.2])) (hden_pos t ht))
      (hyperbolicGamma_ne_zero
        (qPoch_q_ne_zero_of_re_add_im_lt_two (by simp [a]; linarith [ht.1])) (hden_neg t ht))
  have hc_f : ContinuousOn f K := by
    rw [show f = fun t : ℝ ↦ ((hyperbolicGamma (1 - Complex.I + Complex.I * (t : ℂ)) ω₁ ω₂ *
          hyperbolicGamma (1 - Complex.I - Complex.I * (t : ℂ)) ω₁ ω₂) ^ 4 /
        (hyperbolicGamma (2 * (Complex.I * (t : ℂ))) ω₁ ω₂ *
          hyperbolicGamma (-(2 * (Complex.I * (t : ℂ)))) ω₁ ω₂)) /
        (2 * (ω₁ * ω₂) ^ (1 / 2 : ℂ)) from funext fun t ↦ by
      simp only [f, hyperbolicAskeyWilsonIntegrand_apply, a, hyperbolicGammaPM_def,
        Finset.prod_const, Finset.card_fin]]
    refine (((continuousOn_hyperbolicGamma_witness
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)) hden_pos).mul
      (continuousOn_hyperbolicGamma_witness
        (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)) hden_neg)).pow 4
      |>.div ((continuousOn_hyperbolicGamma_witness
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)) hden_2p).mul
      (continuousOn_hyperbolicGamma_witness
        (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal)).neg hden_2m))
      fun t ht ↦ by simpa [Pi.mul_apply, ← hyperbolicGammaPM_def] using hgPM_ne t ht).div_const _
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩ : K.Nonempty) hc_f.norm
  exact ⟨‖f t₀‖, norm_pos_iff.mpr (hf_ne t₀ ht₀), fun t ht ↦ hmin ht⟩

/-- **Sharpness of the balancing condition (`hbal`)**: at $\omega_1 = 1 + i$, $\omega_2 = 1 - i$,
and $a_j = 1 - i$, every other hypothesis of `hyperbolicAskeyWilson_integral` holds and
`hyperbolicAskeyWilsonRHS ω₁ ω₂ a ≠ 0`, yet the balancing condition fails, the integrand is not
integrable on $\mathbb{R}$, and the integral identity fails (`0 ≠ RHS`), proved strictly under
standard Lean axioms. -/
theorem not_hyperbolicAskeyWilson_of_decay_violated :
    ∃ (ω₁ ω₂ : ℂ) (a : Fin 4 → ℂ),
      0 < (ω₁ / ω₂).im ∧ 0 < ω₁.re ∧ 0 < ω₂.re ∧ (∀ j : Fin 4, 0 < (a j).re) ∧
      (∀ j k : Fin 4, j < k →
        TauCeti.qPochhammerInf
          (Complex.exp (-2 * Real.pi * Complex.I * (a j + a k) / ω₁))
          (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0) ∧
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 ∧
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₂) *
          Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
        (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0 ∧
      ¬ (((∑ j : Fin 4, a j - (ω₁ + ω₂)) / (ω₁ * ω₂)).re < 0) ∧
      hyperbolicAskeyWilsonRHS ω₁ ω₂ a ≠ 0 ∧
      ¬ MeasureTheory.Integrable (hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a) ∧
      (∫ t : ℝ, hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t) ≠
        hyperbolicAskeyWilsonRHS ω₁ ω₂ a := by
  set ω₁ : ℂ := 1 + Complex.I; set ω₂ : ℂ := 1 - Complex.I
  set a : Fin 4 → ℂ := fun _ ↦ 1 - Complex.I
  have hden_pair : ∀ j k : Fin 4, j < k →
      TauCeti.qPochhammerInf
        (Complex.exp (-2 * Real.pi * Complex.I * (a j + a k) / ω₁))
        (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 :=
    fun _ _ _ ↦ qPoch_qt_ne_zero_of_im_lt_re (by simp [a]; norm_num)
  have hden_sum₁ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₁))
      (Complex.exp (-2 * Real.pi * Complex.I * ω₂ / ω₁)) ≠ 0 :=
    qPoch_qt_ne_zero_of_im_lt_re (by simp [a, Finset.sum_const])
  have hden_sum₂ : TauCeti.qPochhammerInf
      (Complex.exp (-2 * Real.pi * Complex.I * (∑ j : Fin 4, a j) / ω₂) *
        Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂))
      (Complex.exp (2 * Real.pi * Complex.I * ω₁ / ω₂)) ≠ 0 :=
    qPoch_q_ne_zero_of_re_add_im_lt_two (by simp [a, Finset.sum_const])
  have hrhs : hyperbolicAskeyWilsonRHS ω₁ ω₂ a ≠ 0 :=
    hyperbolicAskeyWilsonRHS_ne_zero_of_hypotheses
      (fun _ _ _ ↦ qPoch_q_ne_zero_of_re_add_im_lt_two (by simp [a]))
      hden_pair hden_sum₁ hden_sum₂
  have hnotint : ¬ MeasureTheory.Integrable (hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a) := by
    intro hf; obtain ⟨c, hc_pos, hc_bd⟩ := witness_integrand_lower_bound_Icc
    have hshift_bd : ∀ n : ℕ, ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
        c ≤ ‖hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a (t + 2 * (n : ℝ))‖ := by
      intro n; induction n with
      | zero => intro t ht; simpa only [Nat.cast_zero, mul_zero, add_zero] using hc_bd t ht
      | succ n ih =>
        intro t ht
        have hstep := integrand_shift_two_norm (s := t + 2 * (n : ℝ))
          (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
        rw [show t + 2 * ((n + 1 : ℕ) : ℝ) = (t + 2 * (n : ℝ)) + 2 by push_cast; ring]
        linarith [ih t ht, hstep]
    set M : ℝ := ∫ t : ℝ, ‖hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t‖
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (c / 2))
    let I : ℕ → Set ℝ := fun n ↦ Set.Icc (2 * (n : ℝ) + 1 / 4) (2 * (n : ℝ) + 3 / 4)
    have hdisj : (Finset.range N : Set ℕ).Pairwise (Function.onFun Disjoint I) := by
      intro m _ n _ hmn; rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
      rcases lt_or_gt_of_ne hmn with hlt | hlt
      · linarith [(by exact_mod_cast hlt : (m : ℝ) + 1 ≤ n), hxm.2, hxn.1]
      · linarith [(by exact_mod_cast hlt : (n : ℝ) + 1 ≤ m), hxn.2, hxm.1]
    have hterm_ge : ∀ n : ℕ,
        c / 2 ≤ ∫ t in I n, ‖hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t‖ := fun n ↦ by
      have hmono := MeasureTheory.setIntegral_mono_on (MeasureTheory.integrableOn_const (C := c)
        (hs := (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top :
          MeasureTheory.volume (I n) < ⊤).ne)) hf.norm.integrableOn measurableSet_Icc
        fun x hx ↦ by
          rw [show x = (x - 2 * (n : ℝ)) + 2 * (n : ℝ) by ring]
          exact hshift_bd n (x - 2 * (n : ℝ)) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hmono; linarith
    have hsum_le : (∑ n ∈ Finset.range N,
        ∫ t in I n, ‖hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t‖) ≤ M := by
      rw [← MeasureTheory.integral_biUnion_finset (Finset.range N)
        (fun _ _ ↦ measurableSet_Icc) hdisj (fun _ _ ↦ hf.norm.integrableOn)]
      exact MeasureTheory.setIntegral_le_integral hf.norm
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    linarith [(div_lt_iff₀ (by linarith)).mp hN, show (N : ℝ) * (c / 2) ≤
      ∑ n ∈ Finset.range N, ∫ t in I n, ‖hyperbolicAskeyWilsonIntegrand ω₁ ω₂ a t‖ by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.range N) fun n _ ↦ hterm_ge n]
  refine ⟨ω₁, ω₂, a, by rw [one_add_I_div_one_sub_I, Complex.I_im]; exact zero_lt_one,
    by norm_num [ω₁], by norm_num [ω₂], fun _ ↦ by norm_num [a], hden_pair, hden_sum₁,
    hden_sum₂, ?_, hrhs, hnotint,
    by rw [MeasureTheory.integral_undef hnotint]; exact hrhs.symm⟩
  have hprod : (1 + Complex.I) * (1 - Complex.I) = 2 := by ring_nf; norm_num [Complex.I_sq]
  rw [show ∑ _j : Fin 4, (1 - Complex.I) = 4 - 4 * Complex.I by simp [Finset.sum_const],
    show (4 - 4 * Complex.I) - (ω₁ + ω₂) = 2 - 4 * Complex.I by simp [ω₁, ω₂]; ring,
    show ω₁ * ω₂ = 2 from hprod]; norm_num

end SharpnessCounterexample

end EllipticGamma
