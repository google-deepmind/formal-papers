module

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrder
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.MellinTransform.Plancherel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Mellin, Laplace–Mellin, and Ramanujan–Barnes Integrals for Kontorovich–Lebedev Theory

This module develops reusable Mellin, Laplace–Mellin, and Ramanujan–Barnes Gamma-product
integrals needed for Kontorovich–Lebedev index transforms and Jones summability in Lean with
standard axioms:

1. **Complex Mellin and Laplace–Mellin transforms of Macdonald's function**:
   integrability and closed-form evaluation of `∫ x in Ioi 0, besselKImag τ x * x ^ (s - 1)`
   for `0 < s.re` (`PaperLib.Real.integrableOn_besselKImag_mul_cpow`,
   `PaperLib.Real.integral_besselKImag_mul_cpow`), the Gamma-product representation
   (`PaperLib.Complex.Gamma_add_I_mul_Gamma_sub_I_eq_integral`), the complex Laplace–Mellin
   transform (`PaperLib.Real.integrableOn_exp_neg_mul_besselKImag_mul_cpow`,
   `PaperLib.Real.integral_exp_neg_mul_besselKImag_mul_cpow`), and the real-order Laplace–Mellin
   transform (`PaperLib.Real.integrableOn_exp_neg_mul_besselK_mul_rpow`,
   `PaperLib.Real.integral_exp_neg_mul_besselK_mul_rpow`).
2. **Ramanujan–Barnes hyperbolic-cosine Gamma-product integrals and arbitrary-order parameter
   derivatives**: integrability with arbitrary polynomial and hyperbolic weights
   (`PaperLib.Complex.integrableOn_pow_mul_cosh_mul_Gamma_mul_Gamma`,
   `PaperLib.Complex.integrableOn_pow_mul_sinh_mul_Gamma_mul_Gamma`), Ramanujan's cosine-hyperbolic
   identity (`PaperLib.Complex.integral_cosh_mul_Gamma_mul_Gamma`), the first sine-hyperbolic
   parameter derivative (`PaperLib.Complex.integral_mul_sinh_mul_Gamma_mul_Gamma`), all-order even
   and odd parameter derivatives on `(-π / 2, π / 2)`
   (`PaperLib.Complex.mul_integral_pow_two_mul_cosh_mul_Gamma_mul_Gamma`,
   `PaperLib.Complex.mul_integral_pow_two_mul_add_one_sinh_mul_Gamma_mul_Gamma`), and concrete
   evaluation and boundary-sharpness witnesses
   (`PaperLib.Complex.integral_Gamma_one_half_add_I_mul_sub_I`,
   `PaperLib.Complex.not_integrableOn_cosh_pi_mul_Gamma_one_half`).

## Main declarations

* `PaperLib.Real.integrableOn_besselKImag_mul_cpow`,
  `PaperLib.Real.integral_besselKImag_mul_cpow`
* `PaperLib.Complex.Gamma_add_I_mul_Gamma_sub_I_eq_integral`
* `PaperLib.Real.integrableOn_exp_neg_mul_besselKImag_mul_cpow`,
  `PaperLib.Real.integral_exp_neg_mul_besselKImag_mul_cpow`
* `PaperLib.Real.integrableOn_exp_neg_mul_besselK_mul_rpow`,
  `PaperLib.Real.integral_exp_neg_mul_besselK_mul_rpow`
* `PaperLib.Complex.integrableOn_pow_mul_cosh_mul_Gamma_mul_Gamma`,
  `PaperLib.Complex.integrableOn_pow_mul_sinh_mul_Gamma_mul_Gamma`
* `PaperLib.Complex.integral_cosh_mul_Gamma_mul_Gamma`,
  `PaperLib.Complex.integral_mul_sinh_mul_Gamma_mul_Gamma`
* `PaperLib.Complex.mul_integral_pow_two_mul_cosh_mul_Gamma_mul_Gamma`,
  `PaperLib.Complex.mul_integral_pow_two_mul_add_one_sinh_mul_Gamma_mul_Gamma`
* `PaperLib.Complex.integral_Gamma_one_half_add_I_mul_sub_I`,
  `PaperLib.Complex.not_integrableOn_cosh_pi_mul_Gamma_one_half`

## References

* S. Yakubovich, *Upper bounds and asymptotic expansion for Macdonald's function and the
  summability of the Kontorovich-Lebedev integrals*, arXiv:2211.03435 (2022) (source licensed
  under CC0 1.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory Metric
open scoped Topology Real

/-! ### Auxiliary exponential, hyperbolic, and Beta-integral identities -/

private lemma two_cpow_ne_zero (z : ℂ) : (2 : ℂ) ^ z ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]; simp

private lemma ofReal_pos_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (r : ℂ) ^ z = Complex.exp (z * (Real.log r : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le,
    mul_comm]

private lemma one_div_ofReal_cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (1 / (r : ℂ)) ^ z = (r : ℂ) ^ (-z) := by
  have harg : (r : ℂ).arg ≠ π := by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne
  rw [one_div, Complex.inv_cpow _ _ harg, Complex.cpow_neg]

private lemma integrableOn_exp_neg_mul_Ioi_of_pos {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun
    (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi

private lemma real_cosh_le_exp_abs (u : ℝ) : Real.cosh u ≤ Real.exp |u| := by
  rw [Real.cosh_eq]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_le_exp.mpr (by linarith : -u ≤ u)]
  · rw [abs_of_neg hu]; linarith [Real.exp_le_exp.mpr (by linarith : u ≤ -u)]

private lemma abs_real_sinh_le_exp_abs (u : ℝ) : |Real.sinh u| ≤ Real.exp |u| := by
  have hsq : Real.sinh u ^ 2 ≤ Real.cosh u ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  have hle : |Real.sinh u| ≤ Real.cosh u := by
    simpa [abs_of_pos (Real.cosh_pos u)] using sq_le_sq.mp hsq
  exact hle.trans (real_cosh_le_exp_abs u)

private lemma integral_univ_eq_integral_Ioi_add_neg {f : ℝ → ℂ} (hf : Integrable f) :
    ∫ t : ℝ, f t = ∫ t in Ioi (0 : ℝ), (f t + f (-t)) := by
  have hneg : IntegrableOn (fun t ↦ f (-t)) (Ioi 0) := hf.comp_neg.integrableOn
  have hIic : ∫ t in Iic (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f (-t) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf.integrableOn hf.integrableOn,
    hIic, add_comm, integral_add hf.integrableOn hneg]

private def logisticChart (t : ℝ) : ℝ := Real.exp (2 * t) / (1 + Real.exp (2 * t))

private def logisticChartDeriv (t : ℝ) : ℝ := 2 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2

private lemma logisticChart_pos (t : ℝ) : 0 < logisticChart t :=
  div_pos (Real.exp_pos _) (by positivity)

private lemma one_sub_logisticChart (t : ℝ) : 1 - logisticChart t = (1 + Real.exp (2 * t))⁻¹ := by
  dsimp [logisticChart]; field_simp; ring

private lemma logisticChartDeriv_pos (t : ℝ) : 0 < logisticChartDeriv t := by
  dsimp [logisticChartDeriv]; positivity

private lemma logisticChart_image_univ : logisticChart '' (univ : Set ℝ) = Ioo 0 1 := by
  ext u; simp only [mem_image, mem_univ, true_and, mem_Ioo]
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ ⟨logisticChart_pos t,
      sub_pos.mp ((one_sub_logisticChart t).symm ▸ by positivity)⟩,
    fun ⟨hu0, hu1⟩ ↦ ⟨Real.log (u / (1 - u)) / 2, ?_⟩⟩
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  dsimp [logisticChart]
  rw [show 2 * (Real.log (u / (1 - u)) / 2) = Real.log (u / (1 - u)) by ring,
    Real.exp_log (div_pos hu0 h1u)]
  field_simp [h1u.ne']; ring

private lemma hasDerivWithinAt_logisticChart (t : ℝ) :
    HasDerivWithinAt logisticChart (logisticChartDeriv t) univ t := by
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (2 * Real.exp (2 * t)) t :=
    ((hasDerivAt_id' t).const_mul (2 : ℝ)).exp.congr_deriv (by ring)
  exact (he.div ((hasDerivAt_const t (1 : ℝ)).add he)
    (by dsimp; positivity)).hasDerivWithinAt.congr_deriv (by dsimp [logisticChartDeriv]; ring)

private lemma injOn_logisticChart : InjOn logisticChart univ := by
  intro t₁ _ t₂ _ h
  have h1 := congrArg (1 - ·) h
  rw [one_sub_logisticChart, one_sub_logisticChart, inv_inj] at h1
  linarith [Real.exp_injective (by linarith : Real.exp (2 * t₁) = Real.exp (2 * t₂))]

private lemma logisticChart_jacobian_eq (w z : ℂ) (t : ℝ) :
    |logisticChartDeriv t| • ((2 : ℂ) ^ (w - 1) *
        ((logisticChart t : ℂ) ^ ((w + z) / 2 - 1) *
          (1 - (logisticChart t : ℂ)) ^ ((w - z) / 2 - 1))) =
      (Real.cosh t : ℂ) ^ (-w) * Complex.exp (z * t) := by
  set D : ℝ := 1 + Real.exp (2 * t)
  have hD : 0 < D := by positivity
  have hcosh_log : Real.log (Real.cosh t) = Real.log D - t - Real.log 2 := by
    have h2c : 2 * Real.cosh t = D / Real.exp t := by
      dsimp [D]; rw [Real.cosh_eq, show 2 * t = t + t by ring, Real.exp_add]
      field_simp [(Real.exp_pos t).ne']
      have h0 : Real.exp t * Real.exp (-t) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination h0
    have hlog := congrArg Real.log h2c
    rw [Real.log_mul two_pos.ne' (Real.cosh_pos t).ne',
      Real.log_div hD.ne' (Real.exp_pos t).ne', Real.log_exp] at hlog
    linarith
  have hd_c : ((logisticChartDeriv t : ℝ) : ℂ) =
      Complex.exp ((Real.log 2 : ℂ) + 2 * (t : ℂ) - 2 * (Real.log D : ℂ)) := by
    rw [← Complex.cpow_one ((logisticChartDeriv t : ℝ) : ℂ),
      ofReal_pos_cpow (logisticChartDeriv_pos t), one_mul]
    congr 1; dsimp [logisticChartDeriv]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul two_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow]
    push_cast; ring
  have h2_c : (2 : ℂ) ^ (w - 1) = Complex.exp ((w - 1) * (Real.log 2 : ℂ)) := by
    simpa using ofReal_pos_cpow two_pos (w - 1)
  rw [abs_of_pos (logisticChartDeriv_pos t), Complex.real_smul, hd_c, h2_c,
    ofReal_pos_cpow (logisticChart_pos t),
    show (1 - (logisticChart t : ℂ)) = (((1 - logisticChart t) : ℝ) : ℂ) by push_cast; rfl,
    ofReal_pos_cpow (by rw [one_sub_logisticChart]; positivity),
    ofReal_pos_cpow (Real.cosh_pos t) (-w),
    show Real.log (logisticChart t) = 2 * t - Real.log D by
      dsimp [logisticChart, D]; rw [Real.log_div (Real.exp_pos _).ne' hD.ne', Real.log_exp],
    one_sub_logisticChart, Real.log_inv,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; rw [hcosh_log]; push_cast; ring

private lemma integrable_cosh_cpow_neg_mul_cexp {w z : ℂ} (hwz : |z.re| < w.re) :
    Integrable (fun t : ℝ ↦ (Real.cosh t : ℂ) ^ (-w) * Complex.exp (z * t)) := by
  have ha : 0 < ((w + z) / 2).re := by simp; linarith [(abs_lt.mp hwz).1]
  have hb : 0 < ((w - z) / 2).re := by simp; linarith [(abs_lt.mp hwz).2]
  have hbeta : IntegrableOn (fun u : ℝ ↦ (2 : ℂ) ^ (w - 1) *
      ((u : ℂ) ^ ((w + z) / 2 - 1) * (1 - (u : ℂ)) ^ ((w - z) / 2 - 1))) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent ha hb)).const_mul ((2 : ℂ) ^ (w - 1))
  rw [← logisticChart_image_univ, integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun t _ ↦ hasDerivWithinAt_logisticChart t) injOn_logisticChart] at hbeta
  exact integrableOn_univ.mp
    (hbeta.congr_fun (fun t _ ↦ logisticChart_jacobian_eq w z t) MeasurableSet.univ)

private lemma integral_univ_cosh_cpow_neg_mul_cexp (w z : ℂ) :
    ∫ t : ℝ, (Real.cosh t : ℂ) ^ (-w) * Complex.exp (z * t) =
      (2 : ℂ) ^ (w - 1) * Complex.betaIntegral ((w + z) / 2) ((w - z) / 2) := by
  have hsub := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ ↦ hasDerivWithinAt_logisticChart t) injOn_logisticChart
    (fun u : ℝ ↦ (2 : ℂ) ^ (w - 1) *
      ((u : ℂ) ^ (((w + z) / 2) - 1) * (1 - (u : ℂ)) ^ (((w - z) / 2) - 1)))
  rw [logisticChart_image_univ, integral_const_mul,
    setIntegral_congr_fun MeasurableSet.univ (fun t _ ↦ logisticChart_jacobian_eq w z t),
    setIntegral_univ] at hsub
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  exact hsub.symm

private lemma integral_Ioi_cosh_cpow_neg_mul_even {w z : ℂ} (hwz : |z.re| < w.re) :
    ∫ t in Ioi (0 : ℝ),
        (Real.cosh t : ℂ) ^ (-w) * ((Complex.exp (z * t) + Complex.exp (-z * t)) / 2) =
      (2 : ℂ) ^ (w - 2) * Complex.betaIntegral ((w + z) / 2) ((w - z) / 2) := by
  have hfold := integral_univ_eq_integral_Ioi_add_neg (integrable_cosh_cpow_neg_mul_cexp hwz)
  have hpair : ∫ t in Ioi (0 : ℝ), ((Real.cosh t : ℂ) ^ (-w) * Complex.exp (z * t) +
        (Real.cosh (-t) : ℂ) ^ (-w) * Complex.exp (z * (-t : ℝ))) =
      2 * ∫ t in Ioi (0 : ℝ),
        (Real.cosh t : ℂ) ^ (-w) * ((Complex.exp (z * t) + Complex.exp (-z * t)) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [Real.cosh_neg, Complex.ofReal_neg, mul_neg, neg_mul]
    ring
  have h2w : (2 : ℂ) ^ (w - 1) = 2 * (2 : ℂ) ^ (w - 2) := by
    conv_lhs => rw [show w - 1 = 1 + (w - 2) by ring, Complex.cpow_add _ _ two_ne_zero,
      Complex.cpow_one]
  rw [integral_univ_cosh_cpow_neg_mul_cexp w z, hpair, h2w, mul_assoc] at hfold
  exact mul_left_cancel₀ (two_ne_zero' ℂ) hfold.symm

/-! ### Complex Mellin and Laplace–Mellin transforms of Macdonald's function -/

namespace PaperLib.Real

open _root_.Real

section MellinMacdonald

/-- Integrability of the complex Mellin integrand `x ↦ K_{i τ}(x) * x ^ (s - 1)` on `(0, ∞)`
for `0 < s.re`. -/
theorem integrableOn_besselKImag_mul_cpow {s : ℂ} (hs : 0 < s.re) (τ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (besselKImag τ x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
  have hc1 := Complex.continuous_ofReal.continuousOn.comp (continuousOn_besselKImag_Ioi τ)
    (mapsTo_image _ _)
  have hc2 : ContinuousOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (Ioi 0) :=
    continuousOn_of_forall_continuousAt fun x hx ↦
      Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx))
  refine ((integrableOn_rpow_mul_besselK (ν := 0) (s := s.re) (by simpa using hs)).congr_fun
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mono'
    ((hc1.mul hc2).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.sub_re, Complex.one_re]
  exact mul_le_mul_of_nonneg_right (abs_besselKImag_le_besselK_zero τ hx) (rpow_nonneg hx.le _)

private lemma integral_exp_neg_mul_schlaefli_mul_cpow {a ν : ℝ} {s : ℂ} {k : ℝ → ℝ}
    (ha : 0 ≤ a) (hν : |ν| < s.re) (hk_meas : Measurable k)
    (hk_bound : ∀ t : ℝ, |k t| ≤ cosh (ν * t)) :
    (∫ x in Ioi (0 : ℝ),
        ((exp (-a * x) * ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * k t : ℝ) : ℂ) *
          (x : ℂ) ^ (s - 1)) =
      Complex.Gamma s * ∫ t in Ioi (0 : ℝ), ((a + cosh t : ℝ) : ℂ) ^ (-s) * (k t : ℂ) := by
  have hs : 0 < s.re := (abs_nonneg ν).trans_lt hν
  let B : ℝ → ℝ → ℝ := fun x t ↦ x ^ (s.re - 1) * (exp (-x * cosh t) * cosh (ν * t))
  have hB : Integrable (Function.uncurry B)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff (Measurable.aestronglyMeasurable (by fun_prop))]
    refine ⟨?_, (integrableOn_rpow_mul_besselK hν).congr_fun (fun x (_ : 0 < x) ↦ ?_)
      measurableSet_Ioi⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact (integrableOn_exp_neg_mul_cosh_mul_cosh ν hx).const_mul (x ^ (s.re - 1))
    · dsimp only [Function.uncurry_apply_pair, B]
      rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ Real.norm_of_nonneg (by positivity),
        integral_const_mul, ← besselK_def]
  let F : ℝ → ℝ → ℂ := fun x t ↦ ((exp (-x * (a + cosh t)) * k t : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hx : AEStronglyMeasurable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx))) measurableSet_Ioi
    have hxt : Measurable (Function.uncurry fun x t : ℝ ↦
        ((exp (-x * (a + cosh t)) * k t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp (measurable_fst.neg.mul (measurable_const.add
          (Real.continuous_cosh.measurable.comp measurable_snd)))).mul
            (hk_meas.comp measurable_snd))
    exact hxt.aestronglyMeasurable.mul hx.comp_fst
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine hB.mono' hF_meas ?_
    have hmem : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
        (volume.restrict (Ioi (0 : ℝ)))), 0 < p.1 := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using .of_forall fun _ ↦ hx
    filter_upwards [hmem] with p (hx : 0 < p.1)
    change ‖F p.1 p.2‖ ≤ B p.1 p.2
    dsimp only [F, B]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _),
      Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re, mul_comm _ (p.1 ^ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (exp_le_exp.mpr (by nlinarith)) (hk_bound p.2) (abs_nonneg _) (exp_pos _).le)
      (rpow_nonneg hx.le _)
  have hswap := integral_integral_swap hF_int
  have hlhs : (∫ x in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F x t) = ∫ x in Ioi (0 : ℝ),
      ((exp (-a * x) * ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * k t : ℝ) : ℂ) *
        (x : ℂ) ^ (s - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hfac : (fun t : ℝ ↦ F x t) = fun t ↦
        (((exp (-a * x) * (exp (-x * cosh t) * k t) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) := by
      ext t; dsimp only [F]
      rw [show -x * (a + cosh t) = -a * x + -x * cosh t by ring, exp_add, mul_assoc]
    rw [hfac, integral_mul_const, integral_complex_ofReal, integral_const_mul]
  have hrhs : (∫ t in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), F x t) =
      Complex.Gamma s * ∫ t in Ioi (0 : ℝ), ((a + cosh t : ℝ) : ℂ) ^ (-s) * (k t : ℂ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hac : 0 < a + cosh t := add_pos_of_nonneg_of_pos ha (cosh_pos t)
    have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hac
    rw [one_div_ofReal_cpow hac] at hgam
    have hfac : (fun x : ℝ ↦ F x t) = fun x : ℝ ↦
        ((x : ℂ) ^ (s - 1) * Complex.exp (-(((a + cosh t : ℝ) : ℂ) * (x : ℂ)))) * (k t : ℂ) := by
      ext x; dsimp only [F]; push_cast; ring_nf
    rw [hfac, integral_mul_const, hgam]; ring
  rw [← hlhs, hswap, hrhs]

private lemma cos_eq_cexp_even (τ t : ℝ) :
    (cos (τ * t) : ℂ) =
      (Complex.exp ((Complex.I * τ) * t) + Complex.exp (-(Complex.I * τ) * t)) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]
  congr 1; congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring

/-- **Complex Mellin transform of `K_{i τ}`**: for `0 < s.re` and `τ : ℝ`,
`∫ x in Ioi 0, K_{i τ}(x) * x ^ (s - 1) = 2 ^ (s - 2) * Γ((s + i τ) / 2) * Γ((s - i τ) / 2)`. -/
theorem integral_besselKImag_mul_cpow {s : ℂ} (hs : 0 < s.re) (τ : ℝ) :
    ∫ x in Ioi (0 : ℝ), (besselKImag τ x : ℂ) * (x : ℂ) ^ (s - 1) =
      (2 : ℂ) ^ (s - 2) * Complex.Gamma ((s + Complex.I * τ) / 2) *
        Complex.Gamma ((s - Complex.I * τ) / 2) := by
  have hfub := integral_exp_neg_mul_schlaefli_mul_cpow (a := 0) (ν := 0) (s := s)
    (k := fun t ↦ cos (τ * t)) le_rfl (by simpa using hs) (by fun_prop)
    (fun t ↦ by simpa [cosh_zero] using abs_cos_le_one (τ * t))
  simp only [neg_zero, zero_mul, exp_zero, one_mul, zero_add, ← besselKImag_def] at hfub
  have hcos_int : ∫ t in Ioi (0 : ℝ), (cosh t : ℂ) ^ (-s) * (cos (τ * t) : ℂ) =
      (2 : ℂ) ^ (s - 2) * Complex.betaIntegral ((s + Complex.I * τ) / 2)
        ((s - Complex.I * τ) / 2) :=
    (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [cos_eq_cexp_even (τ := τ)]).trans
      (integral_Ioi_cosh_cpow_neg_mul_even (w := s) (z := Complex.I * τ) (by simpa using hs))
  rw [hfub, hcos_int]
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := (s + Complex.I * τ) / 2) (t := (s - Complex.I * τ) / 2)
    (by simp; linarith) (by simp; linarith)
  rw [show (s + Complex.I * τ) / 2 + (s - Complex.I * τ) / 2 = s by ring] at hbeta
  linear_combination -(2 : ℂ) ^ (s - 2) * hbeta

/-- Integrability of the Laplace–Mellin integrand `x ↦ exp (-x) * K_{i τ}(x) * x ^ (s - 1)`
on `(0, ∞)` for `0 < s.re`. -/
theorem integrableOn_exp_neg_mul_besselKImag_mul_cpow {s : ℂ} (hs : 0 < s.re) (τ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (exp (-x) * besselKImag τ x : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 0) := by
  have h1 : ContinuousOn (fun x : ℝ ↦ (exp (-x) : ℂ) * (besselKImag τ x : ℂ)) (Ioi 0) :=
    ((Complex.continuous_ofReal.comp (continuous_exp.comp continuous_neg)).continuousOn).mul
      (Complex.continuous_ofReal.continuousOn.comp (continuousOn_besselKImag_Ioi τ)
        (mapsTo_image _ _))
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ((exp (-x) : ℂ) * (besselKImag τ x : ℂ)) * (x : ℂ) ^ (s - 1))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (h1.mul (continuousOn_of_forall_continuousAt fun x hx ↦
      Complex.continuousAt_ofReal_cpow_const x (s - 1) (Or.inr (ne_of_gt hx)))).aestronglyMeasurable
      measurableSet_Ioi
  refine (integrableOn_besselKImag_mul_cpow hs τ).norm.mono' (by simpa using hmeas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _),
    mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))

private lemma one_add_cosh_cpow_neg (s : ℂ) (t : ℝ) :
    ((1 + cosh t : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (cosh (t / 2) : ℂ) ^ (-2 * s) := by
  have hc_pos : 0 < cosh (t / 2) := cosh_pos (t / 2)
  have h1c_pos : 0 < 1 + cosh t := by linarith [cosh_pos t]
  have h1c_eq : 1 + cosh t = 2 * cosh (t / 2) ^ 2 := by
    rw [cosh_eq (t / 2), cosh_eq t]
    have h1 : exp (t / 2) ^ 2 = exp t := by rw [sq, ← exp_add]; ring_nf
    have h2 : exp (-(t / 2)) ^ 2 = exp (-t) := by rw [sq, ← exp_add]; ring_nf
    have h3 : exp (t / 2) * exp (-(t / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination -(h1 + h2 + 2 * h3) / 2
  have h2_c : (2 : ℂ) ^ (-s) = Complex.exp ((-s) * (log 2 : ℂ)) := by
    simpa using ofReal_pos_cpow two_pos (-s)
  rw [ofReal_pos_cpow h1c_pos (-s), h2_c, ofReal_pos_cpow hc_pos (-2 * s), ← Complex.exp_add,
    h1c_eq, log_mul two_pos.ne' (pow_ne_zero 2 hc_pos.ne'), log_pow]
  congr 1; push_cast; ring

private lemma integral_Ioi_one_add_cosh_cpow_neg_mul_even {s z : ℂ} (hsz : |z.re| < s.re) :
    Complex.Gamma s * (∫ t in Ioi (0 : ℝ), ((1 + cosh t : ℝ) : ℂ) ^ (-s) *
        ((Complex.exp (z * t) + Complex.exp (-z * t)) / 2)) =
      (2 : ℂ) ^ (-s) * (sqrt π : ℂ) * Complex.Gamma (s + z) * Complex.Gamma (s - z) /
        Complex.Gamma (s + 1 / 2) := by
  have hs : 0 < s.re := (abs_nonneg z.re).trans_lt hsz
  have hcomp := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ (cosh u : ℂ) ^ (-(2 * s)) *
      ((Complex.exp ((2 * z) * u) + Complex.exp (-(2 * z) * u)) / 2)) 0 (half_pos one_pos)
  rw [mul_zero, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_inv,
    Complex.real_smul, Complex.ofReal_ofNat] at hcomp
  have hcongr : ∫ t in Ioi (0 : ℝ), ((1 + cosh t : ℝ) : ℂ) ^ (-s) *
        ((Complex.exp (z * t) + Complex.exp (-z * t)) / 2) =
      (2 : ℂ) ^ (-s) * ∫ t in Ioi (0 : ℝ), (cosh (2⁻¹ * t) : ℂ) ^ (-(2 * s)) *
        ((Complex.exp ((2 * z) * ((2⁻¹ * t : ℝ) : ℂ)) +
          Complex.exp (-(2 * z) * ((2⁻¹ * t : ℝ) : ℂ))) / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [one_add_cosh_cpow_neg, show t / 2 = 2⁻¹ * t by ring, show -(2 * s) = -2 * s by ring,
      mul_assoc]
    congr 2; push_cast; congr 1; congr 1 <;> [congr 1; congr 1] <;> ring
  have heven := integral_Ioi_cosh_cpow_neg_mul_even (w := 2 * s) (z := 2 * z)
    (by simp [abs_mul]; linarith)
  rw [show (2 * s + 2 * z) / 2 = s + z by ring, show (2 * s - 2 * z) / 2 = s - z by ring] at heven
  rw [hcongr, hcomp, heven]
  have hp : 0 < (s + z).re := by simp; linarith [(abs_lt.mp hsz).1]
  have hm : 0 < (s - z).re := by simp; linarith [(abs_lt.mp hsz).2]
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hp hm
  rw [show (s + z) + (s - z) = 2 * s by ring] at hbeta
  have hdup := Complex.Gamma_mul_Gamma_add_half s
  have hG2s : Complex.Gamma (2 * s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa using mul_pos two_pos hs)
  have hGh : Complex.Gamma (s + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2pow : (2 : ℂ) ^ (-s) * 2 * (2 : ℂ) ^ (2 * s - 2) * (2 : ℂ) ^ (1 - 2 * s) =
      (2 : ℂ) ^ (-s) := by
    nth_rw 2 [← Complex.cpow_one (2 : ℂ)]
    rw [← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero,
      ← Complex.cpow_add _ _ two_ne_zero]
    congr 1; ring
  rw [eq_div_iff hGh]
  refine mul_left_cancel₀ hG2s ?_
  calc Complex.Gamma (2 * s) * (Complex.Gamma s * ((2 : ℂ) ^ (-s) *
          (2 * ((2 : ℂ) ^ (2 * s - 2) * Complex.betaIntegral (s + z) (s - z)))) *
          Complex.Gamma (s + 1 / 2))
      = (Complex.Gamma s * Complex.Gamma (s + 1 / 2)) *
          (Complex.Gamma (2 * s) * Complex.betaIntegral (s + z) (s - z)) *
          ((2 : ℂ) ^ (-s) * 2 * (2 : ℂ) ^ (2 * s - 2)) := by ring
    _ = (Complex.Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s) * (sqrt π : ℂ)) *
          (Complex.Gamma (s + z) * Complex.Gamma (s - z)) *
          ((2 : ℂ) ^ (-s) * 2 * (2 : ℂ) ^ (2 * s - 2)) := by rw [hdup, ← hbeta]
    _ = Complex.Gamma (2 * s) *
          (((2 : ℂ) ^ (-s) * 2 * (2 : ℂ) ^ (2 * s - 2) * (2 : ℂ) ^ (1 - 2 * s)) *
            (sqrt π : ℂ) * Complex.Gamma (s + z) * Complex.Gamma (s - z)) := by ring
    _ = Complex.Gamma (2 * s) * ((2 : ℂ) ^ (-s) * (sqrt π : ℂ) * Complex.Gamma (s + z) *
          Complex.Gamma (s - z)) := by rw [h2pow]

/-- **Laplace–Mellin transform of `K_{i τ}`**: for `0 < s.re` and `τ : ℝ`,
`∫ x in Ioi 0, exp (-x) * K_{i τ}(x) * x ^ (s - 1) =
  2 ^ (-s) * √π * Γ(s + i τ) * Γ(s - i τ) / Γ(s + 1 / 2)`. -/
theorem integral_exp_neg_mul_besselKImag_mul_cpow {s : ℂ} (hs : 0 < s.re) (τ : ℝ) :
    ∫ x in Ioi (0 : ℝ), (exp (-x) * besselKImag τ x : ℂ) * (x : ℂ) ^ (s - 1) =
      (2 : ℂ) ^ (-s) * (sqrt π : ℂ) * Complex.Gamma (s + Complex.I * τ) *
        Complex.Gamma (s - Complex.I * τ) / Complex.Gamma (s + 1 / 2) := by
  have hfub := integral_exp_neg_mul_schlaefli_mul_cpow (a := 1) (ν := 0) (s := s)
    (k := fun t ↦ cos (τ * t)) zero_le_one (by simpa using hs) (by fun_prop)
    (fun t ↦ by simpa [cosh_zero] using abs_cos_le_one (τ * t))
  simp only [neg_one_mul, ← besselKImag_def, Complex.ofReal_mul] at hfub
  rw [hfub, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [cos_eq_cexp_even]]
  exact integral_Ioi_one_add_cosh_cpow_neg_mul_even (by simpa using hs)

/-- Integrability of the real-order Laplace–Mellin integrand
`x ↦ exp (-x) * K_ν(x) * x ^ (s - 1)` on `(0, ∞)` for `|ν| < s`. -/
theorem integrableOn_exp_neg_mul_besselK_mul_rpow {ν s : ℝ} (h : |ν| < s) :
    IntegrableOn (fun x : ℝ ↦ exp (-x) * besselK ν x * x ^ (s - 1)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ exp (-x) * besselK ν x * x ^ (s - 1))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((continuous_exp.comp continuous_neg).continuousOn.mul
      (contDiffOn_besselK_Ioi ν).continuousOn).mul
      (continuousOn_of_forall_continuousAt fun x hx ↦
        continuousAt_rpow_const x (s - 1) (Or.inl hx.ne'))).aestronglyMeasurable measurableSet_Ioi
  refine ((integrableOn_rpow_mul_besselK h).congr_fun
      (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le (besselK_pos ν hx).le)
    (rpow_nonneg hx.le _)), mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (besselK_pos ν hx).le (rpow_nonneg hx.le _))
    (exp_le_one_iff.mpr (by linarith))

/-- **Real-order Laplace–Mellin transform of `K_ν`**: for `|ν| < s`,
`∫ x in Ioi 0, exp (-x) * K_ν(x) * x ^ (s - 1) =
  2 ^ (-s) * √π * Γ(s + ν) * Γ(s - ν) / Γ(s + 1 / 2)`. -/
theorem integral_exp_neg_mul_besselK_mul_rpow {ν s : ℝ} (h : |ν| < s) :
    ∫ x in Ioi (0 : ℝ), exp (-x) * besselK ν x * x ^ (s - 1) =
      (2 : ℝ) ^ (-s) * sqrt π * Gamma (s + ν) * Gamma (s - ν) / Gamma (s + 1 / 2) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have hlhs : (∫ x in Ioi (0 : ℝ), ((exp (-x) * besselK ν x * x ^ (s - 1) : ℝ) : ℂ)) =
      ∫ x in Ioi (0 : ℝ),
        ((exp (-1 * x) * ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) * cosh (ν * t) : ℝ) : ℂ) *
          (x : ℂ) ^ ((s : ℂ) - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [← besselK_def, neg_one_mul, Complex.ofReal_mul, Complex.ofReal_cpow hx.le,
        Complex.ofReal_sub, Complex.ofReal_one]
  have hfub := integral_exp_neg_mul_schlaefli_mul_cpow (a := 1) (ν := ν) (s := (s : ℂ))
    (k := fun t ↦ cosh (ν * t)) zero_le_one (by simpa using h) (by fun_prop)
    (fun t ↦ (abs_of_pos (cosh_pos (ν * t))).le)
  have hcosh_even : ∀ t : ℝ, (cosh (ν * t) : ℂ) =
      (Complex.exp ((ν : ℂ) * t) + Complex.exp (-(ν : ℂ) * t)) / 2 := fun t ↦ by
    rw [Complex.ofReal_cosh, Complex.cosh]; push_cast; rw [neg_mul]
  rw [hlhs, hfub, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [hcosh_even],
    integral_Ioi_one_add_cosh_cpow_neg_mul_even (by simpa using h)]
  have h2cast : (((2 : ℝ) ^ (-s) : ℝ) : ℂ) = (2 : ℂ) ^ (-(s : ℂ)) := by
    rw [Complex.ofReal_cpow zero_le_two]; push_cast; rfl
  push_cast [h2cast, Complex.Gamma_ofReal]
  congr 2 <;> (rw [← Complex.Gamma_ofReal]; push_cast; rfl)

end MellinMacdonald

end PaperLib.Real

/-! ### Ramanujan–Barnes hyperbolic Gamma-product integrals and parameter derivatives -/

namespace PaperLib.Complex

open _root_.Complex

/-- Representation of `Γ(s + i τ) * Γ(s - i τ)` as a scaled Mellin integral of `K_{2 i τ}`:
for `0 < s.re` and `τ : ℝ`,
`Γ(s + i τ) * Γ(s - i τ) = 2 ^ (2 * (1 - s)) * ∫ x in Ioi 0, K_{2 i τ}(x) * x ^ (2 * s - 1)`. -/
theorem Gamma_add_I_mul_Gamma_sub_I_eq_integral {s : ℂ} (hs : 0 < s.re) (τ : ℝ) :
    Gamma (s + I * τ) * Gamma (s - I * τ) =
      (2 : ℂ) ^ (2 * (1 - s)) * ∫ x in Ioi (0 : ℝ), (Real.besselKImag (2 * τ) x : ℂ) *
        (x : ℂ) ^ (2 * s - 1) := by
  have hm := Real.integral_besselKImag_mul_cpow (s := 2 * s) (by simpa using mul_pos two_pos hs)
    (2 * τ)
  rw [show (2 * s + I * (2 * τ : ℝ)) / 2 = s + I * τ by push_cast; ring,
    show (2 * s - I * (2 * τ : ℝ)) / 2 = s - I * τ by push_cast; ring] at hm
  rw [hm]
  have h2pow : (2 : ℂ) ^ (2 * (1 - s)) * (2 : ℂ) ^ (2 * s - 2) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, show 2 * (1 - s) + (2 * s - 2) = 0 by ring, cpow_zero]
  linear_combination -Gamma (s + I * τ) * Gamma (s - I * τ) * h2pow

section RamanujanBarnes

private lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Gamma z :=
  differentiableAt_Gamma z fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp only [neg_re, natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma integrableOn_one_add_rpow_mul_exp_neg_Ioi {Q δ : ℝ} (hQ : 0 ≤ Q) (hδ : 0 < δ) :
    IntegrableOn (fun τ : ℝ ↦ (1 + τ) ^ Q * Real.exp (-δ * τ)) (Ioi 0) := by
  have hdom : IntegrableOn
      (fun τ : ℝ ↦ (2 : ℝ) ^ Q * Real.exp (-δ * τ) + (2 : ℝ) ^ Q * (τ ^ Q * Real.exp (-δ * τ)))
      (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi_of_pos hδ).const_mul ((2 : ℝ) ^ Q)).add
      (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := Q + 1) (by linarith) hδ).congr_fun
        (fun τ _ ↦ by rw [add_sub_cancel_right, neg_mul]) measurableSet_Ioi).const_mul
          ((2 : ℝ) ^ Q))
  have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ (1 + τ) ^ Q * Real.exp (-δ * τ))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn
      fun _ _ ↦ Or.inr hQ).mul
        (Continuous.continuousOn (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1τ : (1 + τ) ^ Q ≤ (2 : ℝ) ^ Q * (1 + τ ^ Q) := by
    rcases le_or_gt τ 1 with hle | hgt
    · exact (Real.rpow_le_rpow (by positivity) (by linarith) hQ).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [Real.rpow_nonneg hτ.le Q]))
    · exact (Real.rpow_le_rpow (by positivity) (by linarith : 1 + τ ≤ 2 * τ) hQ).trans
        ((Real.mul_rpow zero_le_two hτ.le).trans_le (by gcongr; linarith))
  calc (1 + τ) ^ Q * Real.exp (-δ * τ)
      ≤ (2 : ℝ) ^ Q * (1 + τ ^ Q) * Real.exp (-δ * τ) :=
        mul_le_mul_of_nonneg_right h1τ (Real.exp_pos _).le
    _ = (2 : ℝ) ^ Q * Real.exp (-δ * τ) + (2 : ℝ) ^ Q * (τ ^ Q * Real.exp (-δ * τ)) := by ring

private lemma exists_uniform_Gamma_mul_Gamma_bound {a₀ a₁ M : ℝ}
    (ha₀ : 0 < a₀) (ha : a₀ ≤ a₁) (hM : 0 ≤ M) :
    ∃ C > 0, ∃ Q ≥ (0 : ℝ), ∀ s : ℂ, s.re ∈ Icc a₀ a₁ → |s.im| ≤ M → ∀ τ : ℝ, 0 ≤ τ →
      ‖Gamma (s + I * τ) * Gamma (s - I * τ)‖ ≤ C * (1 + τ) ^ Q * Real.exp (-π * τ) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_vertical_strip_Gamma_bounds a₀ a₁
  set P : ℝ := max 0 (a₁ - 1 / 2)
  have hP : 0 ≤ P := le_max_left _ _
  let Ks : Set ℂ := Complex.equivRealProdCLM.symm '' (Icc a₀ a₁ ×ˢ Icc (-M) M)
  let K : Set (ℂ × ℝ) := Ks ×ˢ Icc 0 (M + 1)
  have hK_comp : IsCompact K :=
    ((isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous).prod
      isCompact_Icc
  have hK_ne : K.Nonempty :=
    ⟨(Complex.equivRealProdCLM.symm (a₀, 0), 0),
      ⟨⟨(a₀, 0), ⟨left_mem_Icc.mpr ha, ⟨by linarith, by linarith⟩⟩, rfl⟩, ⟨le_rfl, by linarith⟩⟩⟩
  let g : ℂ × ℝ → ℝ := fun p ↦ ‖Gamma (p.1 + I * p.2) * Gamma (p.1 - I * p.2)‖
  have hg_cont : ContinuousOn g K := by
    refine ContinuousOn.norm (ContinuousOn.mul ?_ ?_) <;> intro p hp <;>
      rcases hp.1 with ⟨⟨x, y⟩, hxy, hpeq⟩
    · have hp1 : p.1.re = x := by rw [← hpeq]; simp
      have hre : 0 < (p.1 + I * p.2).re := by simp [hp1]; linarith [hxy.1.1]
      exact ((differentiableAt_Gamma_of_re_pos hre).continuousAt.comp
        (f := fun q : ℂ × ℝ ↦ q.1 + I * q.2) (by fun_prop)).continuousWithinAt
    · have hp1 : p.1.re = x := by rw [← hpeq]; simp
      have hre : 0 < (p.1 - I * p.2).re := by simp [hp1]; linarith [hxy.1.1]
      exact ((differentiableAt_Gamma_of_re_pos hre).continuousAt.comp
        (f := fun q : ℂ × ℝ ↦ q.1 - I * q.2) (by fun_prop)).continuousWithinAt
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
  set C_comp : ℝ := max 1 (g p_max) * Real.exp (π * (M + 1))
  set C_tail : ℝ := c₂ ^ 2 * (2 : ℝ) ^ (2 * P)
  refine ⟨max C_comp C_tail, by positivity, 2 * P, by positivity, fun s hs_re hs_im τ hτ ↦ ?_⟩
  rcases le_or_gt τ (M + 1) with hle | hgt
  · have hsK : s ∈ Ks := ⟨(s.re, s.im), ⟨hs_re, abs_le.mp hs_im⟩, by apply Complex.ext <;> simp⟩
    have h1 : g (s, τ) ≤ max 1 (g p_max) := (hp_max ⟨hsK, ⟨hτ, hle⟩⟩).trans (le_max_right _ _)
    have hexp : 1 ≤ Real.exp (π * (M + 1)) * Real.exp (-π * τ) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [Real.pi_pos])
    have hrpow : 1 ≤ (1 + τ) ^ (2 * P) := Real.one_le_rpow (by linarith) (by positivity)
    calc ‖Gamma (s + I * τ) * Gamma (s - I * τ)‖
        ≤ max 1 (g p_max) * (Real.exp (π * (M + 1)) * Real.exp (-π * τ)) * (1 + τ) ^ (2 * P) :=
          (le_mul_of_one_le_right (by positivity) hexp |>.trans' h1).trans
            (le_mul_of_one_le_right (by positivity) hrpow)
      _ = C_comp * (1 + τ) ^ (2 * P) * Real.exp (-π * τ) := by dsimp [C_comp]; ring
      _ ≤ max C_comp C_tail * (1 + τ) ^ (2 * P) * Real.exp (-π * τ) := by
          gcongr; exact le_max_left _ _
  · have him := abs_le.mp hs_im
    have habs1 : |s.im + τ| = s.im + τ := abs_of_pos (by linarith)
    have habs2 : |s.im - τ| = τ - s.im := by rw [abs_of_neg (by linarith)]; ring
    have hs_plus : s + I * τ = (s.re : ℂ) + ((s.im + τ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hs_minus : s - I * τ = (s.re : ℂ) + ((s.im - τ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hb1 := (hst s.re hs_re (s.im + τ) (by linarith)).2
    have hb2 := (hst s.re hs_re (s.im - τ) (by linarith)).2
    have hpow_le : ∀ u : ℝ, 1 ≤ u → u ≤ 2 * (1 + τ) → u ^ (s.re - 1 / 2) ≤ (2 * (1 + τ)) ^ P :=
      fun u hu1 hu2 ↦ (Real.rpow_le_rpow_of_exponent_le hu1
        ((sub_le_sub_right hs_re.2 (1 / 2)).trans (le_max_right _ _))).trans
          (Real.rpow_le_rpow (by positivity) hu2 hP)
    have hp1 := hpow_le |s.im + τ| (by linarith) (by linarith)
    have hp2 := hpow_le |s.im - τ| (by linarith) (by linarith)
    rw [norm_mul, hs_plus, hs_minus]
    calc ‖Gamma ((s.re : ℂ) + ((s.im + τ : ℝ) : ℂ) * I)‖ *
          ‖Gamma ((s.re : ℂ) + ((s.im - τ : ℝ) : ℂ) * I)‖
        ≤ (c₂ * |s.im + τ| ^ (s.re - 1 / 2) * Real.exp (-π * |s.im + τ| / 2)) *
            (c₂ * |s.im - τ| ^ (s.re - 1 / 2) * Real.exp (-π * |s.im - τ| / 2)) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ ≤ (c₂ * (2 * (1 + τ)) ^ P * Real.exp (-π * |s.im + τ| / 2)) *
            (c₂ * (2 * (1 + τ)) ^ P * Real.exp (-π * |s.im - τ| / 2)) := by gcongr
      _ = C_tail * (1 + τ) ^ (2 * P) * Real.exp (-π * τ) := by
          dsimp [C_tail]
          have h2p : (2 * (1 + τ)) ^ P * (2 * (1 + τ)) ^ P =
              (2 : ℝ) ^ (2 * P) * (1 + τ) ^ (2 * P) := by
            rw [Real.mul_rpow zero_le_two (by positivity), mul_mul_mul_comm,
              ← Real.rpow_add two_pos, ← Real.rpow_add (by positivity), two_mul]
          have hexp_sum : Real.exp (-π * |s.im + τ| / 2) * Real.exp (-π * |s.im - τ| / 2) =
              Real.exp (-π * τ) := by
            rw [← Real.exp_add, habs1, habs2]; congr 1; ring
          linear_combination c₂ ^ 2 * Real.exp (-π * τ) * h2p +
            c₂ ^ 2 * ((2 * (1 + τ)) ^ P * (2 * (1 + τ)) ^ P) * hexp_sum
      _ ≤ max C_comp C_tail * (1 + τ) ^ (2 * P) * Real.exp (-π * τ) := by
          gcongr; exact le_max_right _ _

private lemma continuous_Gamma_add_I {s : ℂ} (hs : 0 < s.re) :
    Continuous (fun τ : ℝ ↦ Gamma (s + I * τ)) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    (differentiableAt_Gamma_of_re_pos (z := s + I * τ) (by simpa using hs)).continuousAt.comp
      (f := fun t : ℝ ↦ s + I * t) (by fun_prop)

private lemma continuous_Gamma_sub_I {s : ℂ} (hs : 0 < s.re) :
    Continuous (fun τ : ℝ ↦ Gamma (s - I * τ)) :=
  continuous_iff_continuousAt.mpr fun τ ↦
    (differentiableAt_Gamma_of_re_pos (z := s - I * τ) (by simpa using hs)).continuousAt.comp
      (f := fun t : ℝ ↦ s - I * t) (by fun_prop)

/-- Integrability of `τ ↦ τ ^ k * cosh (b * τ) * Γ(s + i τ) * Γ(s - i τ)` on `(0, ∞)`
whenever `0 < s.re` and `|b| < π`. -/
theorem integrableOn_pow_mul_cosh_mul_Gamma_mul_Gamma (k : ℕ) {s : ℂ} {b : ℝ}
    (hs : 0 < s.re) (hb : |b| < π) :
    IntegrableOn (fun τ : ℝ ↦ (τ : ℂ) ^ k * (Real.cosh (b * τ) : ℂ) *
      Gamma (s + I * τ) * Gamma (s - I * τ)) (Ioi 0) := by
  obtain ⟨C, _, Q, _, hbound⟩ := exists_uniform_Gamma_mul_Gamma_bound
    (a₀ := s.re) (a₁ := s.re) (M := |s.im|) hs le_rfl (abs_nonneg _)
  have hcont := (((by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) ^ k * (Real.cosh (b * τ) : ℂ)).mul
    (continuous_Gamma_add_I hs)).mul (continuous_Gamma_sub_I hs))
  refine ((integrableOn_one_add_rpow_mul_exp_neg_Ioi (Q := Q + k) (by positivity)
    (sub_pos.mpr hb)).const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [mul_assoc (_ * _), norm_mul, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hτ, abs_of_pos (Real.cosh_pos _)]
  have hτk : τ ^ k ≤ (1 + τ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hτ.le (by linarith) k
  have hch : Real.cosh (b * τ) ≤ Real.exp (|b| * τ) := by
    simpa [abs_mul, abs_of_pos hτ] using real_cosh_le_exp_abs (b * τ)
  calc (τ ^ k * Real.cosh (b * τ)) * ‖Gamma (s + I * τ) * Gamma (s - I * τ)‖
      ≤ ((1 + τ) ^ (k : ℝ) * Real.exp (|b| * τ)) * (C * (1 + τ) ^ Q * Real.exp (-π * τ)) :=
        mul_le_mul (mul_le_mul hτk hch (Real.cosh_pos _).le (by positivity))
          (hbound s ⟨le_rfl, le_rfl⟩ le_rfl τ hτ.le) (norm_nonneg _) (by positivity)
    _ = C * (((1 + τ) ^ Q * (1 + τ) ^ (k : ℝ)) *
          (Real.exp (|b| * τ) * Real.exp (-π * τ))) := by ring
    _ = C * ((1 + τ) ^ (Q + k) * Real.exp (-(π - |b|) * τ)) := by
        rw [← Real.rpow_add (by positivity), ← Real.exp_add]; congr 3; ring

/-- Integrability of `τ ↦ τ ^ k * sinh (b * τ) * Γ(s + i τ) * Γ(s - i τ)` on `(0, ∞)`
whenever `0 < s.re` and `|b| < π`. -/
theorem integrableOn_pow_mul_sinh_mul_Gamma_mul_Gamma (k : ℕ) {s : ℂ} {b : ℝ}
    (hs : 0 < s.re) (hb : |b| < π) :
    IntegrableOn (fun τ : ℝ ↦ (τ : ℂ) ^ k * (Real.sinh (b * τ) : ℂ) *
      Gamma (s + I * τ) * Gamma (s - I * τ)) (Ioi 0) := by
  have hcont := (((by fun_prop : Continuous fun τ : ℝ ↦ (τ : ℂ) ^ k * (Real.sinh (b * τ) : ℂ)).mul
    (continuous_Gamma_add_I hs)).mul (continuous_Gamma_sub_I hs))
  refine (integrableOn_pow_mul_cosh_mul_Gamma_mul_Gamma k hs hb).norm.mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
  have hsq : Real.sinh (b * τ) ^ 2 ≤ Real.cosh (b * τ) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (b * τ)]
  have hle : |Real.sinh (b * τ)| ≤ Real.cosh (b * τ) := by
    simpa [abs_of_pos (Real.cosh_pos _)] using sq_le_sq.mp hsq
  simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  gcongr

private lemma integral_cpow_mul_cexp_neg_mul_Ioi {c z : ℂ} (hc : 0 < c.re) (hz : 0 < z.re) :
    ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (z - 1) * exp (-c * t) = c ^ (-z) * Gamma z := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let G : ℂ → ℂ := fun w ↦ ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (z - 1) * exp (-w * t)
  let H : ℂ → ℂ := fun w ↦ w ^ (-z) * Gamma z
  have hG_diff : DifferentiableOn ℂ G U := by
    intro w₀ (hw₀ : 0 < w₀.re)
    set r : ℝ := w₀.re / 2
    have hr : 0 < r := half_pos hw₀
    let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (z - 1) * exp (-w * t)
    let F' : ℂ → ℝ → ℂ := fun w t ↦ -(t : ℂ) * ((t : ℂ) ^ (z - 1) * exp (-w * t))
    let bound : ℝ → ℝ := fun t ↦ t ^ ((z.re + 1) - 1) * Real.exp (-(r * t))
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) :=
      .of_forall fun w ↦ ContinuousOn.aestronglyMeasurable
        ((continuousOn_of_forall_continuousAt fun t ht ↦
          Complex.continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (ne_of_gt ht))).mul
          (by fun_prop)) measurableSet_Ioi
    have hF_int : IntegrableOn (F w₀) (Ioi 0) := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hz hw₀).mono' hF_meas.self_of_nhds ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp only [F]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_exp, re_mul_ofReal,
        neg_re, neg_mul]
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Ioi 0)) :=
      ContinuousOn.aestronglyMeasurable ((continuous_ofReal.neg.continuousOn).mul
        ((continuousOn_of_forall_continuousAt fun t ht ↦
          Complex.continuousAt_ofReal_cpow_const t (z - 1) (Or.inr (ne_of_gt ht))).mul
            (by fun_prop))) measurableSet_Ioi
    have h_bound : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ ball w₀ r, ‖F' w t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w hw
      have hdist := (abs_re_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.mp hw)
      have hw_re : r < w.re := by
        rw [sub_re] at hdist; dsimp [r] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
      dsimp only [F', bound]
      rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht.le, norm_mul,
        norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re, norm_exp, re_mul_ofReal, neg_re,
        ← mul_assoc]
      have htpow : t * t ^ (z.re - 1) = t ^ ((z.re + 1) - 1) := by
        nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring
      rw [htpow]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_nonneg ht.le _)
    have h_diff : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ w ∈ ball w₀ r,
        HasDerivAt (F · t) (F' w t) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
      exact (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp.const_mul
        ((t : ℂ) ^ (z - 1))).congr_deriv (by dsimp [F']; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr) hF_meas hF_int
      hF'_meas h_bound (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) hr)
      h_diff).2.differentiableAt.differentiableWithinAt
  have hH_diff : DifferentiableOn ℂ H U := fun w (hw : 0 < w.re) ↦
    ((differentiableAt_id.cpow_const (mem_slitPlane_iff.mpr (Or.inl hw))).mul_const
      (Gamma z)).differentiableWithinAt
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), G w = H w := by
    have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
        eventually_nhdsWithin_iff.mpr (.of_forall fun _ hx ↦ ofReal_ne_one.mpr hx)⟩
    refine hmap.frequently (((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently)
    filter_upwards [eventually_gt_nhds zero_lt_one] with x hx
    have hreal := integral_cpow_mul_exp_neg_mul_Ioi hz hx
    rw [one_div_ofReal_cpow hx] at hreal
    simpa [G, H, neg_mul] using hreal
  exact (hG_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hH_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp [U] : (1 : ℂ) ∈ U) hfreq hc

private lemma integral_cosh_mul_Gamma_mul_Gamma_ofReal {σ b : ℝ} (hσ : 0 < σ) (hb : |b| < π) :
    ∫ τ in Ioi (0 : ℝ),
        (Real.cosh (b * τ) : ℂ) * Gamma ((σ : ℂ) + I * τ) * Gamma ((σ : ℂ) - I * τ) =
      π * Gamma (2 * (σ : ℂ)) / (2 : ℂ) ^ (2 * (σ : ℂ)) *
        (Real.cos (b / 2) : ℂ) ^ (-2 * (σ : ℂ)) := by
  set θ : ℝ := b / 2
  have hθ : θ ∈ Ioo (-π / 2) (π / 2) :=
    ⟨by dsimp [θ]; linarith [(abs_lt.mp hb).1], by dsimp [θ]; linarith [(abs_lt.mp hb).2]⟩
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  let α : ℂ := exp (-I * θ)
  let β : ℂ := exp (I * θ)
  have hα_re : α.re = Real.cos θ := by
    have : -I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [show α = exp (-I * θ) from rfl, this, exp_mul_I]; simp [cos_ofReal_re, sin_ofReal_im]
  have hβ_re : β.re = Real.cos θ := by
    rw [show β = exp ((θ : ℂ) * I) by dsimp [β]; ring_nf, exp_mul_I]
    simp [cos_ofReal_re, sin_ofReal_im]
  let f : ℝ → ℂ := fun t ↦ exp (-α * t)
  let g : ℝ → ℂ := fun t ↦ exp (-β * t)
  have hmellin_exp : ∀ (c : ℂ), c.re = Real.cos θ →
      MellinConvergent (fun t : ℝ ↦ exp (-c * t)) σ ∧
        MemLp (fun t : ℝ ↦ exp (-c * t)) 2 (mellinMeasure σ) := fun c hc_re ↦ by
    have hc_pos : 0 < c.re := hc_re ▸ hcos
    have hmeas1 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ ((σ : ℂ) - 1) • exp (-c * t))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuousOn_of_forall_continuousAt fun t ht ↦
        Complex.continuousAt_ofReal_cpow_const t ((σ : ℂ) - 1) (Or.inr (ne_of_gt ht))).smul
          (by fun_prop : Continuous fun t : ℝ ↦ exp (-c * t)).continuousOn).aestronglyMeasurable
            measurableSet_Ioi
    refine ⟨(TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hσ hc_pos).mono' hmeas1 ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      rw [smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht, sub_re, ofReal_re, one_re,
        norm_exp, re_mul_ofReal, neg_re, neg_mul]
    · have hmeas2 : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (σ - 1 / 2) • exp (-c * t))
          (volume.restrict (Ioi (0 : ℝ))) :=
        (measurable_id.pow_const (σ - 1 / 2)).aestronglyMeasurable.smul
          (by fun_prop : Continuous fun t : ℝ ↦ exp (-c * t)).aestronglyMeasurable
      rw [memLp_two_mellinMeasure_iff_rpow_smul, memLp_two_iff_integrable_sq_norm hmeas2]
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2 * σ) (r := 2 * c.re)
        (by positivity) (by positivity)).congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), norm_exp, re_mul_ofReal,
        neg_re, mul_pow, ← Real.rpow_natCast (t ^ _) 2, ← Real.rpow_mul ht.le,
        ← Real.exp_natCast_mul]
      congr 2 <;> ring
  obtain ⟨hf₁, hf₂⟩ := hmellin_exp α hα_re
  obtain ⟨hg₁, hg₂⟩ := hmellin_exp β hβ_re
  have hw_sub_re : (2 * (σ : ℂ)).re - σ = σ := by simp; ring
  have hw_sub_c : (2 * (σ : ℂ)).re - (σ : ℂ) = (σ : ℂ) := by
    rw [← ofReal_sub, hw_sub_re]
  have hg₁' : MellinConvergent g ((2 * (σ : ℂ)).re - (σ : ℂ)) := hw_sub_c.symm ▸ hg₁
  have hg₂' : MemLp g 2 (mellinMeasure ((2 * (σ : ℂ)).re - σ)) := hw_sub_re.symm ▸ hg₂
  have hparseval := integral_cpow_mul_eq_mellin_parseval (f := f) (g := g)
    (w := 2 * (σ : ℂ)) (σ := σ) hf₁ hf₂ hg₁' hg₂'
  have hlhs : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (2 * (σ : ℂ) - 1) * f t * g t) =
      Gamma (2 * (σ : ℂ)) / (2 : ℂ) ^ (2 * (σ : ℂ)) * (Real.cos θ : ℂ) ^ (-2 * (σ : ℂ)) := by
    have hsum_αβ : α + β = ((2 * Real.cos θ : ℝ) : ℂ) := by
      have h1 : α = exp (((-θ : ℝ) : ℂ) * I) := congrArg exp (by push_cast; ring)
      have h2 : β = exp ((θ : ℂ) * I) := congrArg exp (by ring)
      rw [h1, h2, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_cos, ← ofReal_sin, ← ofReal_sin,
        Real.cos_neg, Real.sin_neg, ofReal_neg]; push_cast; ring
    have hfge : (fun t : ℝ ↦ (t : ℂ) ^ (2 * (σ : ℂ) - 1) * f t * g t) = fun t : ℝ ↦
        (t : ℂ) ^ (2 * (σ : ℂ) - 1) * exp (-(((2 * Real.cos θ : ℝ) : ℂ) * (t : ℂ))) := by
      ext t; dsimp [f, g]; rw [mul_assoc, ← exp_add, ← hsum_αβ]; congr 2; ring
    rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ congrFun hfge t,
      integral_cpow_mul_exp_neg_mul_Ioi (by simpa using mul_pos two_pos hσ) (by positivity),
      one_div_ofReal_cpow (by positivity), ofReal_pos_cpow (by positivity),
      Real.log_mul two_pos.ne' hcos.ne']
    have h2c : (2 : ℂ) ^ (2 * (σ : ℂ)) = exp ((2 * (σ : ℂ)) * (Real.log 2 : ℂ)) := by
      simpa using ofReal_pos_cpow two_pos (2 * (σ : ℂ))
    rw [h2c, ofReal_pos_cpow hcos]; push_cast
    rw [show -(2 * (σ : ℂ)) * ((Real.log 2 : ℂ) + (Real.log (Real.cos θ) : ℂ)) =
        -((2 * (σ : ℂ)) * (Real.log 2 : ℂ)) + (-2 * (σ : ℂ)) * (Real.log (Real.cos θ) : ℂ) by ring,
      exp_add, exp_neg]
    field_simp [exp_ne_zero (2 * (σ : ℂ) * (Real.log 2 : ℂ))]
  have hrhs_integrand : ∀ y : ℝ,
      mellin f ((σ : ℂ) + y * I) * mellin g (2 * (σ : ℂ) - ((σ : ℂ) + y * I)) =
        exp (-(b * y : ℝ)) * Gamma ((σ : ℂ) + I * y) * Gamma ((σ : ℂ) - I * y) := fun y ↦ by
    have hf_y : mellin f ((σ : ℂ) + y * I) =
        exp (I * θ * ((σ : ℂ) + y * I)) * Gamma ((σ : ℂ) + y * I) := by
      rw [mellin]
      have h1 := integral_cpow_mul_cexp_neg_mul_Ioi (c := α) (z := (σ : ℂ) + y * I)
        (hα_re ▸ hcos) (by simpa using hσ)
      rwa [cpow_def_of_ne_zero (exp_ne_zero _),
        log_exp (by simp; linarith [hθ.2, Real.pi_pos]) (by simp; linarith [hθ.1, Real.pi_pos]),
        show -I * (θ : ℂ) * -((σ : ℂ) + y * I) = I * θ * ((σ : ℂ) + y * I) by ring] at h1
    have hg_y : mellin g (2 * (σ : ℂ) - ((σ : ℂ) + y * I)) =
        exp (-I * θ * ((σ : ℂ) - y * I)) * Gamma ((σ : ℂ) - y * I) := by
      rw [show 2 * (σ : ℂ) - ((σ : ℂ) + y * I) = (σ : ℂ) - y * I by ring, mellin]
      have h1 := integral_cpow_mul_cexp_neg_mul_Ioi (c := β) (z := (σ : ℂ) - y * I)
        (hβ_re ▸ hcos) (by simpa using hσ)
      rwa [cpow_def_of_ne_zero (exp_ne_zero _),
        log_exp (by simp; linarith [hθ.1, Real.pi_pos]) (by simp; linarith [hθ.2, Real.pi_pos]),
        show I * (θ : ℂ) * -((σ : ℂ) - y * I) = -I * θ * ((σ : ℂ) - y * I) by ring] at h1
    rw [hf_y, hg_y, show (y : ℂ) * I = I * y from mul_comm _ _]
    have hexp_mul : exp (I * θ * ((σ : ℂ) + I * y)) * exp (-I * θ * ((σ : ℂ) - I * y)) =
        exp (-(b * y : ℝ)) := by
      rw [← exp_add, show (θ : ℂ) = (b : ℂ) / 2 by dsimp [θ]; push_cast; rfl]
      congr 1; push_cast; linear_combination ((b : ℂ) * y) * I_sq
    linear_combination Gamma ((σ : ℂ) + I * y) * Gamma ((σ : ℂ) - I * y) * hexp_mul
  have hint_prod := (integrable_mellin_mul_mellin_sub (f := f) (g := g) (w := 2 * (σ : ℂ))
    (σ := σ) hf₁ hf₂ hg₁' hg₂').congr (Eventually.of_forall hrhs_integrand)
  have hrhs_fold : (∫ y : ℝ, mellin f ((σ : ℂ) + y * I) *
        mellin g (2 * (σ : ℂ) - ((σ : ℂ) + y * I))) =
      2 * ∫ τ in Ioi (0 : ℝ),
        (Real.cosh (b * τ) : ℂ) * Gamma ((σ : ℂ) + I * τ) * Gamma ((σ : ℂ) - I * τ) := by
    rw [integral_congr_ae (Eventually.of_forall hrhs_integrand),
      integral_univ_eq_integral_Ioi_add_neg hint_prod, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hc : (2 : ℂ) * (Real.cosh (b * y) : ℂ) =
        exp ((b * y : ℝ) : ℂ) + exp (-((b * y : ℝ) : ℂ)) := by rw [ofReal_cosh, Complex.cosh]; ring
    rw [show (-((b * -y : ℝ) : ℂ)) = ((b * y : ℝ) : ℂ) by push_cast; ring, ofReal_neg,
      show (σ : ℂ) + I * -(y : ℂ) = (σ : ℂ) - I * y by ring,
      show (σ : ℂ) - I * -(y : ℂ) = (σ : ℂ) + I * y by ring]
    linear_combination -Gamma ((σ : ℂ) + I * y) * Gamma ((σ : ℂ) - I * y) * hc
  rw [hlhs, hrhs_fold] at hparseval
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2ne : (2 : ℂ) ^ (2 * (σ : ℂ)) ≠ 0 := two_cpow_ne_zero _
  field_simp [hpi, h2ne] at hparseval ⊢
  rw [show -(2 * (σ : ℂ)) = -2 * (σ : ℂ) by ring] at hparseval ⊢
  linear_combination -hparseval

private lemma differentiableOn_integral_cosh_mul_Gamma_mul_Gamma {b : ℝ} (hb : |b| < π) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ τ in Ioi (0 : ℝ),
        (Real.cosh (b * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ))
      {s : ℂ | 0 < s.re} := by
  intro s₀ (hs₀ : 0 < s₀.re)
  set δ : ℝ := s₀.re / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨C, _, Q, hQ, hbound⟩ := exists_uniform_Gamma_mul_Gamma_bound
    (a₀ := s₀.re / 2) (a₁ := s₀.re + 2 * δ) (M := |s₀.im| + 2 * δ)
    (half_pos hs₀) (by linarith) (by positivity)
  let F : ℂ → ℝ → ℂ := fun s τ ↦
    (Real.cosh (b * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ)
  have hF_diff : ∀ (τ : ℝ) (s : ℂ), 0 < s.re → DifferentiableAt ℂ (F · τ) s := fun τ s hs ↦
    (((differentiableAt_const _).mul ((differentiableAt_Gamma_of_re_pos (by simpa using hs)).comp s
      (differentiableAt_id.add (differentiableAt_const _)))).mul
      ((differentiableAt_Gamma_of_re_pos (by simpa using hs)).comp s
        (differentiableAt_id.sub (differentiableAt_const _))))
  have hball_box : ∀ z ∈ closedBall s₀ (2 * δ),
      z.re ∈ Icc (s₀.re / 2) (s₀.re + 2 * δ) ∧ |z.im| ≤ |s₀.im| + 2 * δ := fun z hz ↦ by
    have hre := (abs_re_le_norm (z - s₀)).trans (mem_closedBall_iff_norm.mp hz)
    have him := (abs_im_le_norm (z - s₀)).trans (mem_closedBall_iff_norm.mp hz)
    rw [sub_re] at hre; rw [sub_im] at him
    refine ⟨⟨by dsimp [δ] at hre ⊢; linarith [(abs_le.mp hre).1],
      by linarith [(abs_le.mp hre).2]⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith [(abs_le.mp him).1, (abs_le.mp him).2, neg_abs_le s₀.im, le_abs_self s₀.im]
  have hF_bound : ∀ τ : ℝ, 0 < τ → ∀ z ∈ closedBall s₀ (2 * δ),
      ‖F z τ‖ ≤ C * ((1 + τ) ^ Q * Real.exp (-(π - |b|) * τ)) := fun τ hτ z hz ↦ by
    obtain ⟨hz_re, hz_im⟩ := hball_box z hz
    dsimp only [F]
    rw [mul_assoc, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    have hch : Real.cosh (b * τ) ≤ Real.exp (|b| * τ) := by
      simpa [abs_mul, abs_of_pos hτ] using real_cosh_le_exp_abs (b * τ)
    calc Real.cosh (b * τ) * ‖Gamma (z + I * τ) * Gamma (z - I * τ)‖
        ≤ Real.exp (|b| * τ) * (C * (1 + τ) ^ Q * Real.exp (-π * τ)) :=
          mul_le_mul hch (hbound z hz_re hz_im τ hτ.le) (norm_nonneg _) (Real.exp_pos _).le
      _ = C * ((1 + τ) ^ Q * (Real.exp (|b| * τ) * Real.exp (-π * τ))) := by ring
      _ = C * ((1 + τ) ^ Q * Real.exp (-(π - |b|) * τ)) := by rw [← Real.exp_add]; congr 3; ring
  have hderiv_bound : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ ball s₀ δ,
      ‖deriv (F · τ) s‖ ≤ (C / δ) * ((1 + τ) ^ Q * Real.exp (-(π - |b|) * τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) s hs
    have hsub : closedBall s δ ⊆ closedBall s₀ (2 * δ) := fun z hz ↦ by
      rw [mem_closedBall] at hz ⊢; linarith [dist_triangle z s s₀, mem_ball.mp hs]
    have hdc : DiffContOnCl ℂ (F · τ) (ball s δ) := DifferentiableOn.diffContOnCl fun z hz ↦ by
      rw [closure_ball s hδ.ne'] at hz
      exact (hF_diff τ z (lt_of_lt_of_le (half_pos hs₀)
        (hball_box z (hsub hz)).1.1)).differentiableWithinAt
    simpa [mul_div_right_comm] using norm_deriv_le_of_forall_mem_sphere_norm_le hδ hdc
      fun z hz ↦ hF_bound τ hτ z (hsub (sphere_subset_closedBall hz))
  have hcont_F : ∀ s : ℂ, 0 < s.re → Continuous (F s) := fun s hs_re ↦
    (((by fun_prop : Continuous fun τ : ℝ ↦ (Real.cosh (b * τ) : ℂ)).mul
      (continuous_Gamma_add_I hs_re)).mul (continuous_Gamma_sub_I hs_re))
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Ioi 0)) := by
    filter_upwards [ball_mem_nhds s₀ hδ] with s hs
    have hs_re := lt_of_lt_of_le (half_pos hs₀)
      (hball_box s (ball_subset_closedBall (ball_subset_ball (by linarith) hs))).1.1
    exact (hcont_F s hs_re).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun τ : ℝ ↦ deriv (F · τ) s₀)
      (volume.restrict (Ioi 0)) := by
    let seq : ℕ → ℝ → ℂ := fun n τ ↦
      (((n + 1 : ℕ) : ℝ) : ℂ) * (F (s₀ + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) τ - F s₀ τ)
    have hseq_meas : ∀ n : ℕ, AEStronglyMeasurable (seq n) (volume.restrict (Ioi 0)) := fun n ↦
      (continuous_const.mul ((hcont_F _ (by
        rw [add_re, ofReal_re]
        linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity])).sub
        (hcont_F s₀ hs₀))).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hseq_meas (.of_forall fun τ ↦ ?_)
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hF_diff τ s₀ hs₀).hasDerivAt
    have hinv : Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦
        ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))))
      have hreal : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa only [Function.comp_def, ofReal_zero] using (continuous_ofReal.tendsto 0).comp hreal
    exact (hslope.comp hinv).congr fun n ↦ by
      simp only [seq, Function.comp_apply, smul_eq_mul, ← ofReal_inv, inv_inv]
  have h_diff : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ∀ s ∈ ball s₀ δ,
      HasDerivAt (F · τ) (deriv (F · τ) s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ s hs
    exact (hF_diff τ s (lt_of_lt_of_le (half_pos hs₀)
      (hball_box s (ball_subset_closedBall (ball_subset_ball (by linarith) hs))).1.1)).hasDerivAt
  have hF_int : IntegrableOn (F s₀) (Ioi 0) :=
    (integrableOn_pow_mul_cosh_mul_Gamma_mul_Gamma 0 hs₀ hb).congr_fun
      (fun τ _ ↦ by dsimp [F]; rw [pow_zero, one_mul]) measurableSet_Ioi
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ hδ)
    hF_meas hF_int hF'_meas hderiv_bound
    ((integrableOn_one_add_rpow_mul_exp_neg_Ioi hQ (sub_pos.mpr hb)).const_mul (C / δ))
    h_diff).2.differentiableAt.differentiableWithinAt

/-- **Ramanujan's hyperbolic-cosine Gamma-product integral**: for `0 < s.re` and `|b| < π`,
`∫ τ in Ioi 0, cosh (b * τ) * Γ(s + i τ) * Γ(s - i τ) =
  π * Γ(2 * s) / 2 ^ (2 * s) * cos (b / 2) ^ (-2 * s)`. -/
theorem integral_cosh_mul_Gamma_mul_Gamma {s : ℂ} {b : ℝ} (hs : 0 < s.re) (hb : |b| < π) :
    ∫ τ in Ioi (0 : ℝ),
        (Real.cosh (b * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ) =
      π * Gamma (2 * s) / (2 : ℂ) ^ (2 * s) * (Real.cos (b / 2) : ℂ) ^ (-2 * s) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let f : ℂ → ℂ := fun z ↦
    ∫ τ in Ioi (0 : ℝ), (Real.cosh (b * τ) : ℂ) * Gamma (z + I * τ) * Gamma (z - I * τ)
  let g : ℂ → ℂ := fun z ↦
    π * Gamma (2 * z) / (2 : ℂ) ^ (2 * z) * (Real.cos (b / 2) : ℂ) ^ (-2 * z)
  have hcos_pos : 0 < Real.cos (b / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hb).1], by linarith [(abs_lt.mp hb).2]⟩
  have hg_diff : DifferentiableOn ℂ g U := fun z (hz : 0 < z.re) ↦ by
    have hd1 := (differentiableAt_const (π : ℂ)).mul
      ((differentiableAt_Gamma_of_re_pos (by simpa using mul_pos two_pos hz)).comp z
        ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id))
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ) ^ (2 * w)) z :=
      ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).const_cpow
        (Or.inl two_ne_zero)
    have hd3 : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.cos (b / 2) : ℂ) ^ (-2 * w)) z :=
      ((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hcos_pos.ne'))
    exact ((hd1.div hd2 (two_cpow_ne_zero _)).mul hd3).differentiableWithinAt
  have hmap : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (.of_forall fun _ hx ↦ ofReal_ne_one.mpr hx)⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), f z = g z :=
    hmap.frequently (((Eventually.filter_mono nhdsWithin_le_nhds)
      ((eventually_gt_nhds zero_lt_one).mono fun σ hσ ↦
        integral_cosh_mul_Gamma_mul_Gamma_ofReal hσ hb)).frequently)
  exact ((differentiableOn_integral_cosh_mul_Gamma_mul_Gamma hb).analyticOnNhd
    hU_open).eqOn_of_preconnected_of_frequently_eq (hg_diff.analyticOnNhd hU_open)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) hfreq hs

private def hypTrig (p : Bool) (x : ℝ) : ℝ := if p then Real.sinh x else Real.cosh x

private lemma hasDerivAt_hypTrig (p : Bool) (x : ℝ) :
    HasDerivAt (hypTrig p) (hypTrig (!p) x) x := by
  cases p <;> [exact Real.hasDerivAt_cosh x; exact Real.hasDerivAt_sinh x]

private lemma abs_hypTrig_le_exp_abs (p : Bool) (x : ℝ) : |hypTrig p x| ≤ Real.exp |x| := by
  cases p
  · simpa [hypTrig, abs_of_pos (Real.cosh_pos x)] using real_cosh_le_exp_abs x
  · exact abs_real_sinh_le_exp_abs x

private lemma continuous_hypTrig (p : Bool) : Continuous (hypTrig p) := by
  cases p <;> [exact Real.continuous_cosh; exact Real.continuous_sinh]

private lemma integrableOn_pow_mul_hypTrig_mul_Gamma_mul_Gamma (k : ℕ) (p : Bool) {s : ℂ} {b : ℝ}
    (hs : 0 < s.re) (hb : |b| < π) :
    IntegrableOn (fun τ : ℝ ↦ (τ : ℂ) ^ k * (hypTrig p (b * τ) : ℂ) *
      Gamma (s + I * τ) * Gamma (s - I * τ)) (Ioi 0) := by
  cases p <;> [exact integrableOn_pow_mul_cosh_mul_Gamma_mul_Gamma k hs hb;
    exact integrableOn_pow_mul_sinh_mul_Gamma_mul_Gamma k hs hb]

private lemma hasDerivAt_integral_pow_mul_hypTrig_mul_Gamma_mul_Gamma (k : ℕ) (p : Bool)
    {s : ℂ} {b₀ : ℝ} (hs : 0 < s.re) (hb₀ : |b₀| < π) :
    HasDerivAt
      (fun b : ℝ ↦ ∫ τ in Ioi (0 : ℝ),
        ((τ : ℂ) ^ k * (hypTrig p (b * τ) : ℂ)) * Gamma (s + I * τ) * Gamma (s - I * τ))
      (∫ τ in Ioi (0 : ℝ),
        ((τ : ℂ) ^ (k + 1) * (hypTrig (!p) (b₀ * τ) : ℂ)) *
          Gamma (s + I * τ) * Gamma (s - I * τ)) b₀ := by
  set B : ℝ := (|b₀| + π) / 2
  have hb₀_B : |b₀| < B := by dsimp [B]; linarith [Real.pi_pos]
  have hB_abs : |B| < π := by rw [abs_of_nonneg (by dsimp [B]; positivity)]; dsimp [B]; linarith
  let F : ℝ → ℝ → ℂ := fun b τ ↦
    ((τ : ℂ) ^ k * (hypTrig p (b * τ) : ℂ)) * Gamma (s + I * τ) * Gamma (s - I * τ)
  let F' : ℝ → ℝ → ℂ := fun b τ ↦
    ((τ : ℂ) ^ (k + 1) * (hypTrig (!p) (b * τ) : ℂ)) * Gamma (s + I * τ) * Gamma (s - I * τ)
  let bound : ℝ → ℝ := fun τ ↦
    2 * ‖(τ : ℂ) ^ (k + 1) * (Real.cosh (B * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ)‖
  have hcont_F : ∀ (q : Bool) (j : ℕ) (b : ℝ), Continuous (fun τ : ℝ ↦
      ((τ : ℂ) ^ j * (hypTrig q (b * τ) : ℂ)) * Gamma (s + I * τ) * Gamma (s - I * τ)) :=
    fun q j b ↦ ((((continuous_ofReal.pow j).mul (continuous_ofReal.comp
      ((continuous_hypTrig q).comp (continuous_const.mul continuous_id)))).mul
        (continuous_Gamma_add_I hs)).mul (continuous_Gamma_sub_I hs))
  have h_bound : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ∀ b ∈ Ioo (-B) B, ‖F' b τ‖ ≤ bound τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) b hb
    dsimp only [F', bound]
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
    have h1 : |hypTrig (!p) (b * τ)| ≤ 2 * Real.cosh (B * τ) :=
      (abs_hypTrig_le_exp_abs (!p) (b * τ)).trans <|
        (by rw [abs_mul, abs_of_pos hτ] : Real.exp |b * τ| = Real.exp (|b| * τ)).trans_le <|
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hb.1.le, hb.2.le⟩)
          hτ.le)).trans (by rw [Real.cosh_eq]; linarith [Real.exp_pos (-(B * τ))])
    calc (‖(τ : ℂ) ^ (k + 1)‖ * |hypTrig (!p) (b * τ)|) *
          ‖Gamma (s + I * τ)‖ * ‖Gamma (s - I * τ)‖
        ≤ (‖(τ : ℂ) ^ (k + 1)‖ * (2 * Real.cosh (B * τ))) *
            ‖Gamma (s + I * τ)‖ * ‖Gamma (s - I * τ)‖ := by gcongr
      _ = 2 * (‖(τ : ℂ) ^ (k + 1)‖ * Real.cosh (B * τ) *
            ‖Gamma (s + I * τ)‖ * ‖Gamma (s - I * τ)‖) := by ring
  have h_diff : ∀ᵐ τ ∂volume.restrict (Ioi (0 : ℝ)), ∀ b ∈ Ioo (-B) B,
      HasDerivAt (F · τ) (F' b τ) b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ b _
    have hd1 : HasDerivAt (fun x : ℝ ↦ x * τ) τ b :=
      ((hasDerivAt_id' b).mul_const τ).congr_deriv (one_mul τ)
    have hd1' : HasDerivAt (hypTrig p ∘ fun x : ℝ ↦ x * τ) (hypTrig (!p) (b * τ) * τ) b :=
      HasDerivAt.comp b (hasDerivAt_hypTrig p (b * τ)) hd1
    exact ((((hd1'.ofReal_comp).const_mul ((τ : ℂ) ^ k)).mul_const (Gamma (s + I * τ))).mul_const
      (Gamma (s - I * τ))).congr_deriv (by dsimp [F']; push_cast; rw [pow_succ]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ⟨(abs_lt.mp hb₀_B).1, (abs_lt.mp hb₀_B).2⟩)
    (.of_forall fun b ↦ (hcont_F p k b).aestronglyMeasurable)
    (integrableOn_pow_mul_hypTrig_mul_Gamma_mul_Gamma k p hs hb₀)
    (hcont_F (!p) (k + 1) b₀).aestronglyMeasurable h_bound
    ((integrableOn_pow_mul_cosh_mul_Gamma_mul_Gamma (k + 1) hs hB_abs).norm.const_mul 2)
    h_diff).2

/-- **First parameter derivative of Ramanujan's integral**: for `0 < s.re` and `|b| < π`,
`∫ τ in Ioi 0, τ * sinh (b * τ) * Γ(s + i τ) * Γ(s - i τ) =
  π * Γ(2 * s + 1) / 2 ^ (2 * s + 1) * cos (b / 2) ^ (-2 * s - 1) * sin (b / 2)`. -/
theorem integral_mul_sinh_mul_Gamma_mul_Gamma {s : ℂ} {b : ℝ}
    (hs : 0 < s.re) (hb : |b| < π) :
    ∫ τ in Ioi (0 : ℝ),
        (τ : ℂ) * (Real.sinh (b * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ) =
      π * Gamma (2 * s + 1) / (2 : ℂ) ^ (2 * s + 1) *
        (Real.cos (b / 2) : ℂ) ^ (-2 * s - 1) * (Real.sin (b / 2) : ℂ) := by
  have hd_int : HasDerivAt
      (fun u : ℝ ↦ ∫ τ in Ioi (0 : ℝ),
        (Real.cosh (u * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ))
      (∫ τ in Ioi (0 : ℝ),
        (τ : ℂ) * (Real.sinh (b * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ)) b := by
    simpa [hypTrig] using hasDerivAt_integral_pow_mul_hypTrig_mul_Gamma_mul_Gamma 0 false hs hb
  have hb_mem : b ∈ Ioo (-π) π := ⟨(abs_lt.mp hb).1, (abs_lt.mp hb).2⟩
  have hcos : 0 < Real.cos (b / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hb_mem.1], by linarith [hb_mem.2]⟩
  have hev_eq : (fun u : ℝ ↦ ∫ τ in Ioi (0 : ℝ),
      (Real.cosh (u * τ) : ℂ) * Gamma (s + I * τ) * Gamma (s - I * τ)) =ᶠ[𝓝 b]
      fun u ↦ (π * Gamma (2 * s) / (2 : ℂ) ^ (2 * s)) *
        exp ((-2 * s) * (Real.log (Real.cos (u / 2)) : ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hb_mem] with u hu
    have hu_cos : 0 < Real.cos (u / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [integral_cosh_mul_Gamma_mul_Gamma hs (abs_lt.mpr hu), ofReal_pos_cpow hu_cos (-2 * s)]
  have hd_half : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) b :=
    ((hasDerivAt_id' b).div_const 2).congr_deriv (by ring)
  have hd_cos : HasDerivAt (Real.cos ∘ fun u : ℝ ↦ u / 2) (-Real.sin (b / 2) * (1 / 2)) b :=
    (Real.hasDerivAt_cos (b / 2)).comp b hd_half
  have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (Real.cos (u / 2)))
      ((-Real.sin (b / 2) * (1 / 2)) / Real.cos (b / 2)) b := hd_cos.log hcos.ne'
  have hd_rhs := (((hd_log.ofReal_comp.const_mul (-2 * s)).cexp).const_mul
    (π * Gamma (2 * s) / (2 : ℂ) ^ (2 * s))).congr_of_eventuallyEq hev_eq
  rw [hd_int.unique hd_rhs, ← ofReal_pos_cpow hcos (-2 * s)]
  have hs_ne : 2 * s ≠ 0 := mul_ne_zero two_ne_zero fun h ↦ hs.ne' (by simp [h])
  have hc_ne : (Real.cos (b / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hcos.ne'
  have hcpow_sub : (Real.cos (b / 2) : ℂ) ^ (-2 * s - 1) =
      (Real.cos (b / 2) : ℂ) ^ (-2 * s) / (Real.cos (b / 2) : ℂ) := by
    rw [sub_eq_add_neg, cpow_add _ _ hc_ne, cpow_neg_one, ← div_eq_mul_inv]
  have h2p : (2 : ℂ) ^ (2 * s + 1) = (2 : ℂ) ^ (2 * s) * 2 := by
    rw [cpow_add _ _ two_ne_zero, cpow_one]
  rw [Gamma_add_one (2 * s) hs_ne, h2p, hcpow_sub]
  push_cast
  field_simp [hc_ne, two_cpow_ne_zero (2 * s)]

private def iterParity : ℕ → Bool
  | 0 => false
  | k + 1 => !(iterParity k)

private lemma iterParity_two_mul (n : ℕ) : iterParity (2 * n) = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, show 2 * n + 2 = (2 * n + 1) + 1 by omega]; simp [iterParity, ih]

private lemma iterParity_two_mul_add_one (n : ℕ) : iterParity (2 * n + 1) = true := by
  simp [iterParity, iterParity_two_mul]

private lemma mul_integral_pow_hypTrig_eq_iteratedDeriv (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ∀ a ∈ Ioo (-π / 2) (π / 2),
      ((2 : ℂ) ^ (-s) * Real.sqrt π / Gamma (s + 1 / 2)) *
          ∫ τ in Ioi (0 : ℝ),
            ((τ : ℂ) ^ k * (hypTrig (iterParity k) ((π / 2 + a) * τ) : ℂ)) *
              Gamma (s + I * τ) * Gamma (s - I * τ) =
        (π / 2 : ℂ) * Gamma s *
          iteratedDeriv k (fun u : ℝ ↦ ((1 - Real.sin u : ℝ) : ℂ) ^ (-s)) a := by
  let C_s : ℂ := (2 : ℂ) ^ (-s) * Real.sqrt π / Gamma (s + 1 / 2)
  let c : ℂ := (π / 2 : ℂ) * Gamma s
  let Φ : ℝ → ℂ := fun u ↦ ((1 - Real.sin u : ℝ) : ℂ) ^ (-s)
  let Jg : ℕ → ℝ → ℂ := fun m b ↦ ∫ τ in Ioi (0 : ℝ),
    ((τ : ℂ) ^ m * (hypTrig (iterParity m) (b * τ) : ℂ)) * Gamma (s + I * τ) * Gamma (s - I * τ)
  let J : ℕ → ℝ → ℂ := fun m ↦ Jg m ∘ fun u ↦ π / 2 + u
  have hJ_deriv : ∀ (m : ℕ), ∀ u ∈ Ioo (-π / 2) (π / 2), HasDerivAt (J m) (J (m + 1) u) u := by
    intro m u hu
    have hb_abs : |π / 2 + u| < π := by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
    have hd_b : HasDerivAt (Jg m) (Jg (m + 1) (π / 2 + u)) (π / 2 + u) :=
      hasDerivAt_integral_pow_mul_hypTrig_mul_Gamma_mul_Gamma m (iterParity m) hs hb_abs
    have hd_shift : HasDerivAt (fun v : ℝ ↦ π / 2 + v) 1 u :=
      ((hasDerivAt_id' u).const_add (π / 2)).congr_deriv (by ring)
    exact (HasDerivAt.scomp u hd_b hd_shift).congr_deriv (one_smul ℝ _)
  induction k with
  | zero =>
    intro a ha
    change C_s * J 0 a = c * iteratedDeriv 0 Φ a
    rw [iteratedDeriv_zero]
    have hb_abs : |π / 2 + a| < π := by rw [abs_of_pos (by linarith [ha.1])]; linarith [ha.2]
    have hJ0 : J 0 a = π * Gamma (2 * s) / (2 : ℂ) ^ (2 * s) *
        (Real.cos ((π / 2 + a) / 2) : ℂ) ^ (-2 * s) := by
      dsimp only [J, Jg, Function.comp_apply, iterParity, hypTrig]; simp only [pow_zero, one_mul]
      exact integral_cosh_mul_Gamma_mul_Gamma hs hb_abs
    set θ : ℝ := (π / 2 + a) / 2
    have hθ_cos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by dsimp [θ]; linarith [ha.1, Real.pi_pos],
        by dsimp [θ]; linarith [ha.2]⟩
    have h1sin_eq : 1 - Real.sin a = 2 * Real.cos θ ^ 2 := by
      have hc2 := Real.cos_two_mul θ
      rw [show 2 * θ = a + π / 2 by dsimp [θ]; ring, Real.cos_add_pi_div_two] at hc2; linarith
    have h1sin_pos : 0 < 1 - Real.sin a := by rw [h1sin_eq]; positivity
    have hΦ_eq : Φ a = (2 : ℂ) ^ (-s) * (Real.cos θ : ℂ) ^ (-2 * s) := by
      have h2_c : (2 : ℂ) ^ (-s) = exp ((-s) * (Real.log 2 : ℂ)) := by
        simpa using ofReal_pos_cpow two_pos (-s)
      dsimp only [Φ]
      rw [ofReal_pos_cpow h1sin_pos (-s), h2_c, ofReal_pos_cpow hθ_cos (-2 * s), ← exp_add,
        h1sin_eq, Real.log_mul two_pos.ne' (pow_ne_zero 2 hθ_cos.ne'), Real.log_pow]
      congr 1; push_cast; ring
    have hdup := Gamma_mul_Gamma_add_half s
    have hGh : Gamma (s + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have h2ne : (2 : ℂ) ^ (2 * s) ≠ 0 := two_cpow_ne_zero _
    have h2pow : (2 : ℂ) ^ (1 - 2 * s) * (2 : ℂ) ^ (2 * s) = 2 := by
      rw [← cpow_add _ _ two_ne_zero, show 1 - 2 * s + 2 * s = 1 by ring, cpow_one]
    dsimp only [C_s, c]
    rw [hJ0, hΦ_eq, ← mul_assoc, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_iff (mul_ne_zero hGh h2ne)]
    calc (2 : ℂ) ^ (-s) * (Real.sqrt π : ℂ) * (π * Gamma (2 * s)) * (Real.cos θ : ℂ) ^ (-2 * s)
        = (π / 2 : ℂ) * ((Gamma (2 * s) * (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt π : ℂ)) *
            (2 : ℂ) ^ (2 * s)) * ((2 : ℂ) ^ (-s) * (Real.cos θ : ℂ) ^ (-2 * s)) := by
          linear_combination -(π / 2 : ℂ) * Gamma (2 * s) * (Real.sqrt π : ℂ) *
            (2 : ℂ) ^ (-s) * (Real.cos θ : ℂ) ^ (-2 * s) * h2pow
      _ = (π / 2 : ℂ) * Gamma s * ((2 : ℂ) ^ (-s) * (Real.cos θ : ℂ) ^ (-2 * s)) *
            (Gamma (s + 1 / 2) * (2 : ℂ) ^ (2 * s)) := by rw [← hdup]; ring
  | succ k ih =>
    intro a ha
    change C_s * J (k + 1) a = c * iteratedDeriv (k + 1) Φ a
    have hc_ne : c ≠ 0 := mul_ne_zero
      (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) two_ne_zero) (Gamma_ne_zero_of_re_pos hs)
    have hev : iteratedDeriv k Φ =ᶠ[𝓝 a] fun u ↦ c⁻¹ * (C_s * J k u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu
      have hku : C_s * J k u = c * iteratedDeriv k Φ u := ih u hu
      rw [hku, inv_mul_cancel_left₀ hc_ne]
    have hd_iter := (((hJ_deriv k a ha).const_mul C_s).const_mul c⁻¹).congr_of_eventuallyEq hev
    rw [iteratedDeriv_succ, hd_iter.deriv, mul_inv_cancel_left₀ hc_ne]

/-- **Even-order parameter derivatives of Ramanujan's hyperbolic integral**: for `n : ℕ`,
`0 < s.re`, and `a ∈ (-π / 2, π / 2)`,
`(2 ^ (-s) * √π / Γ(s + 1 / 2)) * ∫ τ in Ioi 0,
  (τ ^ (2 * n) * cosh ((π / 2 + a) * τ)) * Γ(s + i τ) * Γ(s - i τ) =
  (π / 2) * Γ(s) * iteratedDeriv (2 * n) (fun u ↦ (1 - sin u) ^ (-s)) a`. -/
theorem mul_integral_pow_two_mul_cosh_mul_Gamma_mul_Gamma (n : ℕ) {s : ℂ} {a : ℝ}
    (hs : 0 < s.re) (ha : a ∈ Ioo (-π / 2) (π / 2)) :
    ((2 : ℂ) ^ (-s) * Real.sqrt π / Gamma (s + 1 / 2)) *
        ∫ τ in Ioi (0 : ℝ),
          ((τ : ℂ) ^ (2 * n) * Real.cosh ((π / 2 + a) * τ)) *
            Gamma (s + I * τ) * Gamma (s - I * τ) =
      (π / 2 : ℂ) * Gamma s *
        iteratedDeriv (2 * n) (fun u : ℝ ↦ ((1 - Real.sin u : ℝ) : ℂ) ^ (-s)) a := by
  simpa [iterParity_two_mul, hypTrig] using
    mul_integral_pow_hypTrig_eq_iteratedDeriv (2 * n) hs a ha

/-- **Odd-order parameter derivatives of Ramanujan's hyperbolic integral**: for `n : ℕ`,
`0 < s.re`, and `a ∈ (-π / 2, π / 2)`,
`(2 ^ (-s) * √π / Γ(s + 1 / 2)) * ∫ τ in Ioi 0,
  (τ ^ (2 * n + 1) * sinh ((π / 2 + a) * τ)) * Γ(s + i τ) * Γ(s - i τ) =
  (π / 2) * Γ(s) * iteratedDeriv (2 * n + 1) (fun u ↦ (1 - sin u) ^ (-s)) a`. -/
theorem mul_integral_pow_two_mul_add_one_sinh_mul_Gamma_mul_Gamma (n : ℕ) {s : ℂ} {a : ℝ}
    (hs : 0 < s.re) (ha : a ∈ Ioo (-π / 2) (π / 2)) :
    ((2 : ℂ) ^ (-s) * Real.sqrt π / Gamma (s + 1 / 2)) *
        ∫ τ in Ioi (0 : ℝ),
          ((τ : ℂ) ^ (2 * n + 1) * Real.sinh ((π / 2 + a) * τ)) *
            Gamma (s + I * τ) * Gamma (s - I * τ) =
      (π / 2 : ℂ) * Gamma s *
        iteratedDeriv (2 * n + 1) (fun u : ℝ ↦ ((1 - Real.sin u : ℝ) : ℂ) ^ (-s)) a := by
  simpa [iterParity_two_mul_add_one, hypTrig] using
    mul_integral_pow_hypTrig_eq_iteratedDeriv (2 * n + 1) hs a ha

/-- Concrete Ramanujan evaluation witness at `s = 1 / 2` and `b = 0`:
`∫ τ in Ioi 0, Γ(1 / 2 + i τ) * Γ(1 / 2 - i τ) = π / 2`. -/
theorem integral_Gamma_one_half_add_I_mul_sub_I :
    ∫ τ in Ioi (0 : ℝ), Gamma (1 / 2 + I * τ) * Gamma (1 / 2 - I * τ) = (π / 2 : ℂ) := by
  have h := integral_cosh_mul_Gamma_mul_Gamma (s := (1 / 2 : ℂ)) (b := 0)
    (by norm_num) (by simpa using Real.pi_pos)
  simpa [Real.cosh_zero, Real.cos_zero, Gamma_one] using h

/-- Sharpness witness at the strip boundary `|b| = π`: for `s = 1 / 2` and `b = π`,
`τ ↦ cosh (π * τ) * Γ(1 / 2 + i τ) * Γ(1 / 2 - i τ)` equals the nonzero constant `π` on `(0, ∞)`
and is therefore not Lebesgue integrable on `(0, ∞)`. -/
theorem not_integrableOn_cosh_pi_mul_Gamma_one_half :
    ¬ IntegrableOn (fun τ : ℝ ↦ (Real.cosh (π * τ) : ℂ) *
      Gamma (1 / 2 + I * τ) * Gamma (1 / 2 - I * τ)) (Ioi 0) := by
  intro hint
  have hconst : IntegrableOn (fun _ : ℝ ↦ (π : ℂ)) (Ioi (0 : ℝ)) := by
    refine hint.congr_fun (fun τ _ ↦ ?_) measurableSet_Ioi
    have hrefl := Gamma_mul_Gamma_one_sub (1 / 2 + I * τ)
    rw [show (1 : ℂ) - (1 / 2 + I * τ) = 1 / 2 - I * τ by ring,
      show (π : ℂ) * (1 / 2 + I * τ) = ((π * τ : ℝ) : ℂ) * I + π / 2 by push_cast; ring,
      sin_add_pi_div_two, cos_mul_I, ← ofReal_cosh] at hrefl
    have hc0 : (Real.cosh (π * τ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    dsimp only; rw [mul_assoc, hrefl, mul_div_cancel₀ _ hc0]
  rcases (integrable_const_iff_eNorm (c := (π : ℂ)) (μ := volume.restrict (Ioi (0 : ℝ)))
      (by finiteness)).mp hconst with h0 | hvol
  · simp [Real.pi_ne_zero] at h0
  · have hlt := hvol.measure_univ_lt_top
    rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hlt
    exact lt_irrefl _ hlt

end RamanujanBarnes

end PaperLib.Complex

end
