module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Malmsten's Formula, Kummer's Fourier Sine Integral, and the Glaisher–Kinkelin Constant

Classical integral and Fourier identities for `Real.log ∘ Real.Gamma`, the regularized
hyperbolic-trigonometric log-Gamma integral, the Glaisher–Kinkelin constant, and even
Laplace–logarithm integrals on `ℝ`.

## Main declarations

* `Real.integrableOn_malmsten_Ioi`, `Real.log_Gamma_eq_malmsten_integral`: Malmsten's formula.
* `Real.intervalIntegrable_log_Gamma`, `Real.intervalIntegrable_sin_mul_log_Gamma`,
  `Real.integral_sin_two_pi_mul_log_Gamma`, `Real.integral_sin_two_pi_mul_log_Gamma_ratio`:
  Kummer's Fourier sine integral on `[0, 1]`.
* `Real.hyperbolicLogGammaIntegral`, `Real.hyperbolicLogGammaIntegral_def`,
  `Real.integrableOn_hyperbolicLogGammaIntegrand`, `Real.hyperbolicLogGammaIntegral_sin_eq`:
  exact hyperbolic-trigonometric log-Gamma integral at rational sine arguments.
* `Real.glaisherKinkelinConstant`, `Real.glaisherKinkelinConstant_def`,
  `Real.glaisherKinkelinConstant_pos`, `Real.log_glaisherKinkelinConstant`,
  `Real.twelve_mul_log_glaisherKinkelinConstant_eq`,
  `Real.hasSum_log_div_sq_eq_neg_deriv_riemannZeta_two`, `Real.integral_mul_log_Gamma_half_ratio`,
  `Real.integral_log_Gamma_half_ratio`, `Real.two_mul_integral_log_Gamma_half_ratio`:
  Glaisher–Kinkelin constant and half-interval log-Gamma ratio integrals.
* `Real.integral_exp_neg_mul_abs_mul_log_abs`,
  `Real.integral_sq_mul_exp_neg_mul_abs_mul_log_abs`: even Laplace–log integrals on `ℝ`.

## References

* Robert Reynolds, *Extended Watson-Harkins Sum*, arXiv:2302.01907 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set Topology
open scoped Nat

namespace Real
/-! ### Shared integral helpers -/
private lemma one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - exp (-t) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

private lemma sin_two_pi_nat (n : ℕ) : sin (2 * π * (n : ℝ)) = 0 := by
  rw [show 2 * π * (n : ℝ) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring]; exact sin_nat_mul_pi (2 * n)

private lemma cos_two_pi_nat (n : ℕ) : cos (2 * π * (n : ℝ)) = 1 := by
  rw [show 2 * π * (n : ℝ) = ((2 * n : ℕ) : ℝ) * π by push_cast; ring, cos_nat_mul_pi, pow_mul]
  norm_num

private lemma hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun α : ℝ ↦ cos (ω * α)) (-sin (ω * x) * ω) x := by
  simpa using ((hasDerivAt_id x).const_mul ω).cos

private lemma hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun α : ℝ ↦ sin (ω * α)) (cos (ω * x) * ω) x := by
  simpa using ((hasDerivAt_id x).const_mul ω).sin

private lemma integral_sin_mul_eq {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    ∫ α in a..b, sin (ω * α) = (cos (ω * a) - cos (ω * b)) / ω := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun α _ ↦ ((hasDerivAt_cos_mul ω α).fun_neg.div_const ω).congr_deriv (by field_simp [hω]))
    ((by fun_prop : Continuous fun α : ℝ ↦ sin (ω * α)).intervalIntegrable a b)]; ring

private lemma euler_kernel_abs_le {t : ℝ} (ht : 0 < t) :
    |(1 / (1 - exp (-t)) - 1 / t) * exp (-t)| ≤ exp (-t) := by
  have hden := one_sub_exp_neg_pos ht
  have hle1 : 1 - exp (-t) ≤ t := by linarith [add_one_le_exp (-t)]
  have hle2 : t * exp (-t) ≤ 1 - exp (-t) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_nonneg (-t))
    rw [← exp_add, add_neg_cancel, exp_zero, add_mul, one_mul] at h; linarith
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hden hle1))
    (exp_nonneg _))]
  refine mul_le_of_le_one_left (exp_nonneg _) ?_
  rw [div_sub_div _ _ hden.ne' ht.ne', one_mul, mul_one, div_le_one (mul_pos hden ht)]; nlinarith

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ exp (-r * t)) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr).congr_fun
    (fun _ _ ↦ by simp [neg_mul]) measurableSet_Ioi

private lemma integrableOn_exp_neg_Ioi : IntegrableOn (fun t : ℝ ↦ exp (-t)) (Ioi 0) :=
  (integrableOn_exp_neg_mul_Ioi zero_lt_one).congr_fun (fun _ _ ↦ by simp) measurableSet_Ioi

private lemma ae_prod_Ioc_Ioi {a b : ℝ} :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))),
      p.1 ∈ Ioc a b ∧ p.2 ∈ Ioi (0 : ℝ) := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioi)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using ⟨hu, ht⟩

private lemma ii_sub {f : ℝ → ℝ} {a b c d : ℝ} (h : IntervalIntegrable f volume a b)
    (hab : a ≤ b) (hcd : c ≤ d) (hac : a ≤ c) (hdb : d ≤ b) : IntervalIntegrable f volume c d :=
  h.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le hab]; exact Icc_subset_Icc hac hdb)

private lemma integrableOn_mul_bdd {f g : ℝ → ℝ} {s : Set ℝ} (hf : IntegrableOn f s)
    (hg : AEStronglyMeasurable g (volume.restrict s)) (hb : ∀ᵐ x ∂volume.restrict s, |g x| ≤ 1) :
    IntegrableOn (fun x ↦ g x * f x) s :=
  Integrable.mono hf (hg.mul hf.aestronglyMeasurable) (hb.mono fun _ hx ↦ by
    simp only [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx)

private lemma tendsto_intervalIntegral_inv_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..ε⁻¹, f t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), f t)) := by
  have hbot : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((intervalIntegral.continuousOn_primitive_Icc
      ((hf.mono_set Ioc_subset_Ioi_self).congr_set_ae Ioc_ae_eq_Icc.symm)).continuousWithinAt
      (left_mem_Icc.mpr zero_le_one)).tendsto
    simp only [Icc_self, integral_singleton, Measure.real_def, Real.volume_singleton,
      ENNReal.toReal_zero, zero_smul] at ht
    exact ((ht.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT zero_lt_one))).congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [intervalIntegral.integral_of_le hε.le, integral_Icc_eq_integral_Ioc])
  simpa using ((intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_inv_nhdsGT_zero).sub hbot).congr'
    (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
        have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le).mpr
          (hf.mono_set Ioc_subset_Ioi_self)
        have h2 := (intervalIntegrable_iff_integrableOn_Ioc_of_le
          (hε1.le.trans ((one_le_inv₀ hε0).mpr hε1.le))).mpr (hf.mono_set fun _ hx ↦ hε0.trans hx.1)
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2])

/-! ### Part 1: Malmsten's integral formula for `log (Gamma x)` -/

private lemma integrableOn_digamma_kernel_prod {a b : ℝ} (ha : 0 < a) :
    Integrable (fun p : ℝ × ℝ ↦ exp (-p.2) / p.2 - exp (-p.1 * p.2) / (1 - exp (-p.2)))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
  let c : ℝ := min a 1; let d : ℝ := max b 1
  refine ((integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioc a b) ≠ ⊤)).mul_prod
    (integrableOn_exp_neg_Ioi.add (integrableOn_exp_sub_exp_div_one_sub_exp_Ioi
      (lt_min ha zero_lt_one) (zero_lt_one.trans_le (le_max_right b 1))))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_prod_Ioc_Ioi.mono fun ⟨u, t⟩ ⟨⟨hua, hub⟩, (ht : 0 < t)⟩ ↦ by
      simp only [one_mul, Real.norm_eq_abs]; have hden := one_sub_exp_neg_pos ht
      rw [show exp (-t) / t - exp (-u * t) / (1 - exp (-t)) =
          -((1 / (1 - exp (-t)) - 1 / t) * exp (-t)) + (exp (-t) - exp (-u * t)) / (1 - exp (-t))
          by ring]
      have hcu : c ≤ u := (min_le_left a 1).trans hua.le
      have hud : u ≤ d := hub.trans (le_max_left b 1)
      have hc1 : c ≤ 1 := min_le_right a 1; have h1d : 1 ≤ d := le_max_right b 1
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact euler_kernel_abs_le ht) ?_)
      rw [abs_div, abs_of_pos hden]; refine div_le_div_of_nonneg_right (abs_le.mpr ?_) hden.le
      constructor <;> linarith [exp_le_exp.mpr (by nlinarith : -d * t ≤ -u * t),
        exp_le_exp.mpr (by nlinarith : -u * t ≤ -c * t),
        exp_le_exp.mpr (by nlinarith : -d * t ≤ -t), exp_le_exp.mpr (by nlinarith : -t ≤ -c * t)])

private lemma integral_digamma_kernel_Ioc {a b t : ℝ} (hab : a ≤ b) (ht : 0 < t) :
    ∫ u in Ioc a b, (exp (-t) / t - exp (-u * t) / (1 - exp (-t))) =
      ((b - a) * exp (-t) + (exp (-b * t) - exp (-a * t)) / (1 - exp (-t))) / t := by
  have hden := (one_sub_exp_neg_pos ht).ne'
  rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ (((hasDerivAt_id u).mul_const (exp (-t) / t)).add
      ((by simpa [neg_mul] using ((hasDerivAt_id u).mul_const t).neg.exp :
        HasDerivAt (fun u : ℝ ↦ exp (-u * t)) (exp (-u * t) * (-t)) u).div_const
        (t * (1 - exp (-t))))).congr_deriv (by field_simp [ht.ne', hden]; ring))
    ((by fun_prop : Continuous fun u : ℝ ↦ exp (-t) / t - exp (-u * t) / (1 - exp (-t))
      ).intervalIntegrable a b)]
  dsimp only [Pi.add_apply, id_eq]; field_simp [ht.ne', hden]; ring

/-- Integrability of Malmsten's integrand
`t ↦ ((x - 1) * exp (-t) + (exp (-x * t) - exp (-t)) / (1 - exp (-t))) / t` on `(0, ∞)`
for `x > 0`. -/
theorem integrableOn_malmsten_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn
      (fun t : ℝ ↦ ((x - 1) * exp (-t) + (exp (-x * t) - exp (-t)) / (1 - exp (-t))) / t)
      (Set.Ioi 0) := by
  let a := min x 1; let b := max x 1; have hab : a ≤ b := (min_le_left x 1).trans (le_max_left x 1)
  have hinner : IntegrableOn
      (fun t : ℝ ↦ ∫ u in Ioc a b, (exp (-t) / t - exp (-u * t) / (1 - exp (-t))))
      (Set.Ioi 0) :=
    (integrableOn_digamma_kernel_prod (b := b) (lt_min hx zero_lt_one)).integral_prod_right
  rcases le_total 1 x with h1x | hx1
  · exact hinner.congr_fun (fun t ht ↦ by
      change ∫ u in Ioc a b, (exp (-t) / t - exp (-u * t) / (1 - exp (-t))) = _
      rw [integral_digamma_kernel_Ioc hab ht]; dsimp only [a, b]
      rw [min_eq_right h1x, max_eq_left h1x, neg_one_mul]) measurableSet_Ioi
  · exact hinner.neg.congr_fun (fun t ht ↦ by
      change -(∫ u in Ioc a b, (exp (-t) / t - exp (-u * t) / (1 - exp (-t)))) = _
      rw [integral_digamma_kernel_Ioc hab ht]; dsimp only [a, b]
      rw [min_eq_left hx1, max_eq_right hx1, neg_one_mul]; ring) measurableSet_Ioi

/-- **Malmsten's integral formula** for `Real.log (Real.Gamma x)` (`x > 0`):
`log (Γ x) = ∫_{t > 0} ((x - 1) * e^{-t} + (e^{-x t} - e^{-t}) / (1 - e^{-t})) / t dt`. -/
theorem log_Gamma_eq_malmsten_integral {x : ℝ} (hx : 0 < x) :
    log (Gamma x) = ∫ t in Set.Ioi (0 : ℝ),
      ((x - 1) * exp (-t) + (exp (-x * t) - exp (-t)) / (1 - exp (-t))) / t := by
  have hpos_mem : ∀ u ∈ uIcc (1 : ℝ) x, 0 < u := fun _ hu ↦ by
    rcases le_total 1 x with h | h
    · exact zero_lt_one.trans_le (uIcc_of_le h ▸ hu).1
    · exact hx.trans_le (uIcc_of_ge h ▸ hu).1
  have hftc : ∫ u in (1 : ℝ)..x, digamma u = log (Gamma x) := by
    have hcd : ContinuousOn digamma (Ioi 0) := by
      simpa [funext polygamma_zero] using (contDiffOn_polygamma_Ioi 0).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ log (Gamma y))
        (fun u hu ↦ hasDerivAt_log_Gamma fun m ↦ by
          linarith [hpos_mem u hu, Nat.cast_nonneg (α := ℝ) m])
        (hcd.mono fun u hu ↦ hpos_mem u hu).intervalIntegrable, Gamma_one, log_one, sub_zero]
  have hswap {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      ∫ u in a..b, digamma u = ∫ t in Ioi (0 : ℝ),
        ((b - a) * exp (-t) + (exp (-b * t) - exp (-a * t)) / (1 - exp (-t))) / t := by
    rw [intervalIntegral.integral_of_le hab,
      setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ digamma_eq_integral_Ioi (ha.trans hu.1),
      integral_integral_swap (integrableOn_digamma_kernel_prod (b := b) ha)]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ integral_digamma_kernel_Ioc hab ht
  rw [← hftc]; rcases le_total 1 x with h1x | hx1
  · simpa [neg_one_mul] using hswap zero_lt_one h1x
  · rw [intervalIntegral.integral_symm, hswap hx hx1, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      change -(((1 - x) * exp (-t) + (exp (-1 * t) - exp (-x * t)) / (1 - exp (-t))) / t) = _
      rw [neg_one_mul]; ring

/-! ### Part 2: Kummer's Fourier sine integral of `log ∘ Gamma` -/

private lemma continuousOn_log_Gamma_Ioi : ContinuousOn (fun y : ℝ ↦ log (Gamma y)) (Ioi 0) :=
  fun y (hy : 0 < y) ↦ ((differentiableAt_Gamma fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.log
      (Gamma_pos_of_pos hy).ne').continuousWithinAt

/-- `α ↦ Real.log (Real.Gamma α)` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_log_Gamma :
    IntervalIntegrable (fun α : ℝ ↦ log (Gamma α)) volume 0 1 := by
  have hcont : ContinuousOn (fun α : ℝ ↦ log (Gamma (α + 1))) (uIcc (0 : ℝ) 1) :=
    continuousOn_log_Gamma_Ioi.comp (continuous_id.add continuous_const).continuousOn fun α hα ↦ by
      rw [uIcc_of_le zero_le_one] at hα; exact mem_Ioi.mpr (by linarith [hα.1])
  exact (hcont.intervalIntegrable.sub intervalIntegral.intervalIntegrable_log').congr_ae
    ((ae_restrict_mem measurableSet_uIoc).mono fun α hα ↦ by
      rw [uIoc_of_le zero_le_one] at hα; change log (Gamma (α + 1)) - log α = log (Gamma α)
      rw [Gamma_add_one hα.1.ne', log_mul hα.1.ne' (Gamma_pos_of_pos hα.1).ne']; ring)

/-- For every `p : ℕ`, `α ↦ sin (2 * π * p * α) * log (Gamma α)` is interval-integrable on
`[0, 1]`. -/
theorem intervalIntegrable_sin_mul_log_Gamma (p : ℕ) :
    IntervalIntegrable (fun α : ℝ ↦ sin (2 * π * (p : ℝ) * α) * log (Gamma α)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr (integrableOn_mul_bdd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp intervalIntegrable_log_Gamma)
    (by fun_prop : Continuous fun α : ℝ ↦ sin (2 * π * (p : ℝ) * α)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ abs_sin_le_one _))

private lemma integrableOn_malmsten_prod :
    Integrable (fun p : ℝ × ℝ ↦
        ((p.1 - 1) * exp (-p.2) + (exp (-p.1 * p.2) - exp (-p.2)) / (1 - exp (-p.2))) / p.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1); let ν := volume.restrict (Ioi (0 : ℝ))
  let T1 : ℝ × ℝ → ℝ := fun p ↦ -(p.1 - 1) * ((1 / (1 - exp (-p.2)) - 1 / p.2) * exp (-p.2))
  let T2 : ℝ × ℝ → ℝ := fun p ↦
    (exp (-p.1 * p.2) - exp (-p.2) - (1 - p.1) * p.2 * exp (-p.2)) / (p.2 * (1 - exp (-p.2)))
  have hT2_pt {α t : ℝ} (ht : 0 < t) : 0 ≤ T2 (α, t) := by
    refine div_nonneg ?_ (mul_pos ht (one_sub_exp_neg_pos ht)).le
    have hmul := mul_le_mul_of_nonneg_right (add_one_le_exp ((1 - α) * t)) (exp_nonneg (-t))
    rw [← exp_add, show (1 - α) * t + -t = -α * t by ring] at hmul; linarith
  have hT1 : Integrable T1 (μ.prod ν) :=
    ((by fun_prop : Continuous fun α : ℝ ↦ -(α - 1)).integrableOn_Ioc).mul_prod
      integrableOn_euler_kernel_Ioi
  have hT2 : Integrable T2 (μ.prod ν) := by
    refine ⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_prod_Ioc_Ioi.mono fun ⟨_, _⟩ ⟨_, ht⟩ ↦ hT2_pt ht),
      lintegral_prod _ (by fun_prop)]
    have hα_int : Integrable (fun α : ℝ ↦ log (Gamma α) + (α - 1) * eulerMascheroniConstant) μ :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegrable_log_Gamma).add
        ((by fun_prop : Continuous fun α : ℝ ↦ (α - 1) * eulerMascheroniConstant).integrableOn_Ioc)
    rw [setLIntegral_congr_fun measurableSet_Ioc
      (g := fun α ↦ ENNReal.ofReal (log (Gamma α) + (α - 1) * eulerMascheroniConstant))
      fun α hα ↦ by
        have hmal := integrableOn_malmsten_Ioi hα.1
        have heul := integrableOn_euler_kernel_Ioi.const_mul (-(α - 1))
        have hsub_eq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
            (((α - 1) * exp (-t) + (exp (-α * t) - exp (-t)) / (1 - exp (-t))) / t) -
              (-(α - 1) * ((1 / (1 - exp (-t)) - 1 / t) * exp (-t))) = T2 (α, t) := by
          have hden := (one_sub_exp_neg_pos ht).ne'; dsimp [T2]; field_simp [ht.ne', hden]; ring
        rw [← ofReal_integral_eq_lintegral_ofReal
            ((hmal.sub heul).congr_fun hsub_eq measurableSet_Ioi)
            ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ hT2_pt ht),
          ← setIntegral_congr_fun measurableSet_Ioi hsub_eq, integral_sub hmal heul,
          ← log_Gamma_eq_malmsten_integral hα.1, integral_const_mul,
          ← eulerMascheroniConstant_eq_integral]; congr 1; ring]
    exact lt_of_le_of_lt (lintegral_mono fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)) hα_int.2
  exact (hT1.add hT2).congr (ae_prod_Ioc_Ioi.mono fun ⟨α, t⟩ ⟨_, (ht : 0 < t)⟩ ↦ by
    have hden := (one_sub_exp_neg_pos ht).ne'; dsimp [T1, T2]; field_simp [ht.ne', hden]; ring)

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ log t * exp (-t)) (Ioi 0) := by
  have hm : Measurable fun t : ℝ ↦ log t * exp (-t) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · exact Integrable.mono ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log') hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, _⟩ ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht0.le)))
  · exact (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num)
      zero_lt_one).congr_fun (g := fun t : ℝ ↦ t * exp (-t))
      (fun _ _ ↦ by simp [show (2 : ℝ) - 1 = 1 by norm_num])
      measurableSet_Ioi).mono_set (Ioi_subset_Ioi zero_le_one)).mono' hm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht1 : 1 < t) ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (log_nonneg ht1.le),
          abs_of_pos (exp_pos _)]
        exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos (zero_lt_one.trans ht1)).trans
          (by linarith)) (exp_nonneg _))

private lemma integrableOn_inv_one_add_sq_sub_exp_neg_div :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 + t ^ 2) - exp (-t)) / t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤) (C := (2 : ℝ))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ⟨ht0, ht1⟩ ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0, abs_le]
        have hpos : 0 < 1 + t ^ 2 := by positivity
        have h1 : 1 - 1 / (1 + t ^ 2) ≤ t := by
          rw [show 1 - 1 / (1 + t ^ 2) = t ^ 2 / (1 + t ^ 2) by field_simp [hpos.ne']; ring]
          exact (div_le_iff₀ hpos).mpr (by nlinarith)
        have h3 : 0 ≤ 1 - 1 / (1 + t ^ 2) :=
          sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) hpos.le)
        constructor <;> linarith [add_one_le_exp (-t), (one_sub_exp_neg_pos ht0).le])
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).add
      (integrableOn_exp_neg_Ioi.mono_set (Ioi_subset_Ioi zero_le_one))).mono'
      (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht1 : 1 < t) ↦ by
        have ht0 : 0 < t := zero_lt_one.trans ht1; have hpos : 0 < 1 + t ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
        have htri : |1 / (1 + t ^ 2) - exp (-t)| ≤ 1 / (1 + t ^ 2) + exp (-t) :=
          (abs_sub _ _).trans_eq
            (by rw [abs_of_pos (div_pos zero_lt_one hpos), abs_of_pos (exp_pos _)])
        exact ((div_le_div_of_nonneg_right htri ht0.le).trans_eq (show (1 / (1 + t ^ 2) + exp (-t))
          / t = 1 / (t * (1 + t ^ 2)) + exp (-t) / t by field_simp [ht0.ne', hpos.ne'])).trans
          (add_le_add (show 1 / (t * (1 + t ^ 2)) ≤ t ^ (-2 : ℝ) by
            rw [rpow_neg ht0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, ← one_div]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith))
            (div_le_self (exp_nonneg _) ht1.le)))

private lemma integral_inv_one_add_sq_sub_exp_neg_div :
    ∫ t in Ioi (0 : ℝ), (1 / (1 + t ^ 2) - exp (-t)) / t = eulerMascheroniConstant := by
  have hinv_d (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 / (1 + x ^ 2)) (-(2 * t) / (1 + t ^ 2) ^ 2) t :=
    (((hasDerivAt_pow 2 t).const_add (1 : ℝ)).fun_inv (by positivity)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [one_div]) |>.congr_deriv (by ring)
  have hibp (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
      ∫ t in ε..ε⁻¹, (1 / (1 + t ^ 2) - exp (-t)) / t =
        (1 / (1 + (ε⁻¹) ^ 2) - exp (-ε⁻¹)) * log ε⁻¹ -
          (1 / (1 + ε ^ 2) - exp (-ε)) * log ε - ∫ t in ε..ε⁻¹, log t * exp (-t) := by
    have hle : ε ≤ ε⁻¹ := hε1.trans ((one_le_inv₀ hε0).mpr hε1)
    have hpos : ∀ t ∈ uIcc ε ε⁻¹, 0 < t := fun _ ht ↦ hε0.trans_le (uIcc_of_le hle ▸ ht).1
    have hpos' : ∀ s ∈ uIcc ε⁻¹ ε, 0 < s := fun _ hs ↦ hε0.trans_le (uIcc_of_ge hle ▸ hs).1
    have hsymm : ∫ t in ε..ε⁻¹, 2 * t * log t / (1 + t ^ 2) ^ 2 = 0 := by
      have hcomp := intervalIntegral.integral_comp_mul_deriv'
        (a := ε⁻¹) (b := ε) (f := fun s : ℝ ↦ s⁻¹) (f' := fun s : ℝ ↦ -(s ^ 2)⁻¹)
        (g := fun t : ℝ ↦ 2 * t * log t / (1 + t ^ 2) ^ 2)
        (fun s hs ↦ hasDerivAt_inv (hpos' s hs).ne')
        (fun s hs ↦ by have := hpos' s hs; fun_prop (disch := positivity))
        (fun _ ⟨s, hs, hy⟩ ↦ by subst hy; have := hpos' s hs; fun_prop (disch := positivity))
      rw [inv_inv, intervalIntegral.integral_symm,
        intervalIntegral.integral_congr (g := fun s : ℝ ↦ 2 * s * log s / (1 + s ^ 2) ^ 2)
          fun s hs ↦ by
            have hs0 := hpos s hs; simp only [Function.comp_apply, log_inv]
            field_simp [hs0.ne']; ring] at hcomp; linarith
    have hci {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) : IntervalIntegrable f volume ε ε⁻¹ :=
      (hf.mono fun t ht ↦ hpos t ht).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (1 / (1 + t ^ 2) - exp (-t)) * log t)
      (f' := fun t : ℝ ↦
        (1 / (1 + t ^ 2) - exp (-t)) / t - 2 * t * log t / (1 + t ^ 2) ^ 2 + log t * exp (-t))
      (fun t ht ↦ (((hinv_d t).fun_sub (by simpa using (hasDerivAt_neg t).exp)).mul
        (hasDerivAt_log (hpos t ht).ne')).congr_deriv (by ring))
      (hci fun t (ht : 0 < t) ↦ by fun_prop (disch := positivity))
    have hc1 := hci (f := fun t : ℝ ↦ (1 / (1 + t ^ 2) - exp (-t)) / t) fun _ (ht : 0 < _) ↦ by
      fun_prop (disch := positivity)
    have hc2 := hci (f := fun t : ℝ ↦ 2 * t * log t / (1 + t ^ 2) ^ 2) fun _ (ht : 0 < _) ↦ by
      fun_prop (disch := positivity)
    rw [intervalIntegral.integral_add (hc1.sub hc2)
      (hci (f := fun t : ℝ ↦ log t * exp (-t)) fun _ (ht : 0 < _) ↦ by
        fun_prop (disch := positivity)),
      intervalIntegral.integral_sub hc1 hc2, hsymm, sub_zero] at hftc; linarith
  have hlogx : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0) := by
    simpa [rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hlim_zero : Tendsto (fun ε : ℝ ↦ (1 / (1 + ε ^ 2) - exp (-ε)) * log ε) (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ ↦ ε * log ε) (𝓝[>] 0) (𝓝 0) :=
      (by simpa using (hlogx.comp tendsto_inv_nhdsGT_zero).neg :
        Tendsto (fun ε : ℝ ↦ -(log ε⁻¹ / ε⁻¹)) (𝓝[>] 0) (𝓝 0)).congr' (by
          filter_upwards [self_mem_nhdsWithin] with ε _; simp only [log_inv, div_inv_eq_mul]; ring)
    have hq : Tendsto (fun ε : ℝ ↦ (1 / (1 + ε ^ 2) - exp (-ε)) / ε) (𝓝[>] 0) (𝓝 1) :=
      (((hinv_d 0).fun_sub (by simpa using (hasDerivAt_neg (0 : ℝ)).exp)).congr_deriv
        (by norm_num)).tendsto_slope_zero_right.congr' (by
          filter_upwards [self_mem_nhdsWithin] with ε _; simp [div_eq_inv_mul])
    simpa [mul_zero] using (hq.mul hmul).congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); field_simp [hε.ne'])
  have hlim_top :
      Tendsto (fun ε : ℝ ↦ (1 / (1 + (ε⁻¹) ^ 2) - exp (-ε⁻¹)) * log ε⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have ha : Tendsto (fun x : ℝ ↦ x / (1 + x ^ 2)) atTop (𝓝 0) :=
      squeeze_zero_norm' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← one_div,
          div_le_div_iff₀ (by positivity) hx]; nlinarith) tendsto_inv_atTop_zero
    exact (by simpa [sub_self, zero_mul] using
      ((ha.sub (by simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).mul hlogx).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; field_simp [hx.ne']) :
      Tendsto (fun x : ℝ ↦ (1 / (1 + x ^ 2) - exp (-x)) * log x) atTop (𝓝 0)).comp
      tendsto_inv_nhdsGT_zero
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ (1 / (1 + (ε⁻¹) ^ 2) - exp (-ε⁻¹)) * log ε⁻¹ -
      (1 / (1 + ε ^ 2) - exp (-ε)) * log ε - ∫ t in ε..ε⁻¹, log t * exp (-t))
      (𝓝[>] 0) (𝓝 (-(∫ t in Ioi (0 : ℝ), log t * exp (-t)))) := by
    simpa using (hlim_top.sub hlim_zero).sub
      (tendsto_intervalIntegral_inv_Ioi integrableOn_log_mul_exp_neg_Ioi)
  rw [eulerMascheroniConstant_eq_neg_integral_log]
  refine tendsto_nhds_unique
    (tendsto_intervalIntegral_inv_Ioi integrableOn_inv_one_add_sq_sub_exp_neg_div)
    (hlim_rhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩ using (hibp ε hε0 hε1.le).symm

/-- **Kummer's Fourier sine integral** of `Real.log ∘ Real.Gamma`: for every natural number
`p ≥ 1`,
`∫ α in 0..1, sin (2 * π * p * α) * log (Γ α) = (γ + log (2 * π * p)) / (2 * π * p)`. -/
theorem integral_sin_two_pi_mul_log_Gamma {p : ℕ} (hp : 1 ≤ p) :
    ∫ α in (0 : ℝ)..1, sin (2 * π * (p : ℝ) * α) * log (Gamma α) =
      (eulerMascheroniConstant + log (2 * π * (p : ℝ))) / (2 * π * (p : ℝ)) := by
  set ω : ℝ := 2 * π * (p : ℝ); have hω : 0 < ω := by positivity
  have hsin_ω : sin ω = 0 := sin_two_pi_nat p; have hcos_ω : cos ω = 1 := cos_two_pi_nat p
  let K : ℝ → ℝ → ℝ := fun α t ↦
    ((α - 1) * exp (-t) + (exp (-α * t) - exp (-t)) / (1 - exp (-t))) / t
  have hprod : Integrable (fun q : ℝ × ℝ ↦ sin (ω * q.1) * K q.1 q.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    integrableOn_malmsten_prod.mono (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun _ ↦ by
        simp only [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _))
  have hinner (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ∫ α in Ioc (0 : ℝ) 1, sin (ω * α) * K α t =
        ω⁻¹ * ((1 / (1 + (t / ω) ^ 2) - exp (-t)) / t) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hden := (one_sub_exp_neg_pos ht).ne'; have hpos : 0 < t ^ 2 + ω ^ 2 := by positivity
    have hpos2 : 0 < 1 + (t / ω) ^ 2 := by positivity
    have hc {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
      hf.intervalIntegrable 0 1
    have hi1 : ∫ α in (0 : ℝ)..1, (α - 1) * sin (ω * α) = -1 / ω := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun α : ℝ ↦ -(α - 1) * cos (ω * α) / ω + sin (ω * α) / ω ^ 2)
        (fun α _ ↦ (((((hasDerivAt_id α).sub_const 1).fun_neg.mul
          (hasDerivAt_cos_mul ω α)).div_const ω).add
          ((hasDerivAt_sin_mul ω α).div_const (ω ^ 2))).congr_deriv
          (by dsimp; field_simp [hω.ne']; ring)) (hc (by fun_prop))]
      simp [hsin_ω, hcos_ω]; ring
    have hi3 : ∫ α in (0 : ℝ)..1, exp (-α * t) * sin (ω * α) =
        ω * (1 - exp (-t)) / (t ^ 2 + ω ^ 2) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun α : ℝ ↦ -exp (-α * t) * (t * sin (ω * α) + ω * cos (ω * α)) / (t ^ 2 + ω ^ 2))
        (fun α _ ↦ (((((by simpa [neg_mul] using ((hasDerivAt_id α).mul_const t).neg.exp :
            HasDerivAt (fun α : ℝ ↦ exp (-α * t)) (exp (-α * t) * (-t)) α).fun_neg).congr_deriv
            (by ring) : HasDerivAt (fun α : ℝ ↦ -exp (-α * t)) (exp (-α * t) * t) α).mul
          (((hasDerivAt_sin_mul ω α).const_mul t).fun_add
            ((hasDerivAt_cos_mul ω α).const_mul ω))).div_const (t ^ 2 + ω ^ 2)).congr_deriv
          (by field_simp [hpos.ne']; ring)) (hc (by fun_prop))]
      simp [hsin_ω, hcos_ω]; ring
    rw [show ∫ α in (0 : ℝ)..1, sin (ω * α) * K α t =
          (exp (-t) / t) * (∫ α in (0 : ℝ)..1, (α - 1) * sin (ω * α)) +
          (1 / (t * (1 - exp (-t)))) * (∫ α in (0 : ℝ)..1, exp (-α * t) * sin (ω * α)) -
          (exp (-t) / (t * (1 - exp (-t)))) * (∫ α in (0 : ℝ)..1, sin (ω * α)) by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hc (by fun_prop)) (hc (by fun_prop)),
          ← intervalIntegral.integral_sub (hc (by fun_prop)) (hc (by fun_prop))]
        exact intervalIntegral.integral_congr fun _ _ ↦ by
          dsimp [K]; field_simp [ht.ne', hden]; ring,
      hi1, hi3, integral_sin_mul_eq hω.ne', mul_zero, cos_zero, mul_one, hcos_ω]
    field_simp [ht.ne', hω.ne', hden, hpos.ne', hpos2.ne']; ring
  have hfrull_int : IntegrableOn (fun t : ℝ ↦ (1 / (1 + (t / ω) ^ 2) - 1 / (1 + t ^ 2)) / t)
      (Ioi 0) :=
    ((IntegrableOn.congr_fun (hprod.integral_prod_right.const_mul ω)
      (g := fun t : ℝ ↦ (1 / (1 + (t / ω) ^ 2) - exp (-t)) / t) (fun t ht ↦ by
        dsimp; rw [hinner t ht, ← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul])
      measurableSet_Ioi).sub integrableOn_inv_one_add_sq_sub_exp_neg_div).congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hfrull : ∫ t in Ioi (0 : ℝ), (1 / (1 + (t / ω) ^ 2) - 1 / (1 + t ^ 2)) / t = log ω := by
    have hcf : Continuous fun u : ℝ ↦ 1 / (1 + u ^ 2) :=
      continuous_const.div (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦
          t⁻¹ • (1 / (1 + (ω⁻¹ * t) ^ 2) - 1 / (1 + (1 * t) ^ 2)))
        fun _ _ ↦ by simp [smul_eq_mul, div_eq_inv_mul, mul_comm],
      Frullani.integral_Ioi_eq (hcf.continuousOn.locallyIntegrableOn measurableSet_Ioi)
        (inv_pos.mpr hω) zero_lt_one (by simpa using (hcf.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left atTop (1 : ℝ) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))))
        (hfrull_int.congr_fun (fun _ _ ↦ by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
          measurableSet_Ioi), div_inv_eq_mul, one_mul, sub_zero, smul_eq_mul, mul_one]
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc
      (g := fun α : ℝ ↦ ∫ t in Ioi (0 : ℝ), sin (ω * α) * K α t)
      (fun α hα ↦ by dsimp [K]; rw [log_Gamma_eq_malmsten_integral hα.1, integral_const_mul]),
    integral_integral_swap hprod, setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_const_mul, show ∫ t in Ioi (0 : ℝ), (1 / (1 + (t / ω) ^ 2) - exp (-t)) / t =
      (∫ t in Ioi (0 : ℝ), (1 / (1 + (t / ω) ^ 2) - 1 / (1 + t ^ 2)) / t) +
      ∫ t in Ioi (0 : ℝ), (1 / (1 + t ^ 2) - exp (-t)) / t by
        rw [← integral_add hfrull_int integrableOn_inv_one_add_sq_sub_exp_neg_div]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring,
    hfrull, integral_inv_one_add_sq_sub_exp_neg_div]; ring

/-- Odd-ratio form of Kummer's Fourier sine integral: for `p ≥ 1`,
`∫ α in 0..1, sin (2 * π * p * α) * log (Γ α / Γ (1 - α)) = (γ + log (2 * π * p)) / (π * p)`. -/
theorem integral_sin_two_pi_mul_log_Gamma_ratio {p : ℕ} (hp : 1 ≤ p) :
    ∫ α in (0 : ℝ)..1, sin (2 * π * (p : ℝ) * α) * log (Gamma α / Gamma (1 - α)) =
      (eulerMascheroniConstant + log (2 * π * (p : ℝ))) / (π * (p : ℝ)) := by
  set ω : ℝ := 2 * π * (p : ℝ)
  have hsin (α : ℝ) : sin (ω * (1 - α)) = -sin (ω * α) := by
    rw [show ω * (1 - α) = ω - ω * α by ring, sin_sub, sin_two_pi_nat p, cos_two_pi_nat p]; ring
  have hsymm : ∫ α in (0 : ℝ)..1, sin (ω * α) * log (Gamma (1 - α)) =
      -(∫ α in (0 : ℝ)..1, sin (ω * α) * log (Gamma α)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun α : ℝ ↦ sin (ω * α) * log (Gamma α)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at h; rw [← h, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun α _ ↦ by rw [hsin α]; ring
  have hint2 : IntervalIntegrable (fun α : ℝ ↦ sin (ω * α) * log (Gamma (1 - α))) volume 0 1 := by
    have hc := (intervalIntegrable_sin_mul_log_Gamma p).comp_sub_left 1
    simp only [sub_zero, sub_self] at hc
    exact hc.symm.neg.congr_ae (ae_of_all _ fun α ↦ by
      change -(sin (ω * (1 - α)) * log (Gamma (1 - α))) = _; rw [hsin α]; ring)
  rw [show ∫ α in (0 : ℝ)..1, sin (ω * α) * log (Gamma α / Gamma (1 - α)) =
      (∫ α in (0 : ℝ)..1, sin (ω * α) * log (Gamma α)) -
        ∫ α in (0 : ℝ)..1, sin (ω * α) * log (Gamma (1 - α)) by
      rw [← intervalIntegral.integral_sub (intervalIntegrable_sin_mul_log_Gamma p) hint2]
      exact intervalIntegral.integral_congr_ae (ae_of_all _ fun α hα ↦ by
        rw [uIoc_of_le zero_le_one] at hα
        rcases eq_or_lt_of_le hα.2 with rfl | h1
        · simp [ω, sin_two_pi_nat p]
        · rw [log_div (Gamma_pos_of_pos hα.1).ne' (Gamma_pos_of_pos (sub_pos.mpr h1)).ne']; ring),
    hsymm, sub_neg_eq_add, integral_sin_two_pi_mul_log_Gamma hp]; ring
/-! ### Part 3: Exact hyperbolic-trigonometric log-Gamma integral -/

/-- The regularized hyperbolic-trigonometric integral
`I(m) = ∫_{ω > 0} ((sinh(ω/2)^2 + m^2)⁻¹ - m⁻² + ω² / (4 m⁴)) / (ω sinh(ω/2)^2) dω`. -/
def hyperbolicLogGammaIntegral (m : ℝ) : ℝ :=
  ∫ ω in Set.Ioi (0 : ℝ),
    (1 / (sinh (ω / 2) ^ 2 + m ^ 2) - 1 / m ^ 2 + ω ^ 2 / (4 * m ^ 4)) / (ω * sinh (ω / 2) ^ 2)

/-- Unfolding lemma for `Real.hyperbolicLogGammaIntegral`. -/
theorem hyperbolicLogGammaIntegral_def (m : ℝ) :
    hyperbolicLogGammaIntegral m =
      ∫ ω in Set.Ioi (0 : ℝ),
        (1 / (sinh (ω / 2) ^ 2 + m ^ 2) - 1 / m ^ 2 + ω ^ 2 / (4 * m ^ 4)) /
          (ω * sinh (ω / 2) ^ 2) := rfl

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < sinh x := by
  rw [sinh_eq]; linarith [exp_lt_exp.mpr (by linarith : -x < x)]

private lemma cos_eq_one_sub_two_mul_sin_half_sq (θ : ℝ) : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
  have := cos_two_mul' (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
  linarith [sin_sq_add_cos_sq (θ / 2)]

private lemma four_mul_sinh_half_sq {ω : ℝ} :
    4 * sinh (ω / 2) ^ 2 = (1 - exp (-ω)) ^ 2 / exp (-ω) := by
  rw [sinh_eq, show exp (ω / 2) - exp (-(ω / 2)) = exp (ω / 2) * (1 - exp (-ω)) by
      rw [mul_sub, mul_one, ← exp_add]; congr 2; ring, div_pow, mul_pow]
  have h1 : exp (ω / 2) ^ 2 * exp (-ω) = 1 := by
    rw [sq, ← exp_add, ← exp_add, show ω / 2 + ω / 2 + -ω = 0 by ring, exp_zero]
  field_simp [(exp_pos (-ω)).ne']; linear_combination 4 * (1 - exp (-ω)) ^ 2 * h1

private lemma hyperbolic_k1_integrable_and_eq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun ω : ℝ ↦ ω / (4 * sinh (ω / 2) ^ 2) - exp (-c * ω) / ω) (Ioi 0) ∧
      ∫ ω in Ioi (0 : ℝ), (ω / (4 * sinh (ω / 2) ^ 2) - exp (-c * ω) / ω) =
        1 + eulerMascheroniConstant + log c := by
  let g : ℝ → ℝ := fun ω ↦ (ω - (1 - exp (-ω))) * exp (-ω) / (1 - exp (-ω)) ^ 2
  let F : ℝ → ℝ := fun ω ↦ if ω = 0 then -1 else -ω * exp (-ω) / (1 - exp (-ω))
  have hF_zero : Tendsto (fun ω : ℝ ↦ -ω * exp (-ω) / (1 - exp (-ω))) (𝓝[>] 0) (𝓝 (-1)) := by
    have hq : Tendsto (fun ω : ℝ ↦ (1 - exp (-ω)) / ω) (𝓝[>] 0) (𝓝 1) :=
      ((by simpa using ((hasDerivAt_neg (0 : ℝ)).exp.const_sub (1 : ℝ)) :
        HasDerivAt (fun ω : ℝ ↦ 1 - exp (-ω)) 1 0).tendsto_slope_zero_right).congr'
        (by filter_upwards [self_mem_nhdsWithin] with ω _; simp [div_eq_inv_mul])
    simpa [div_one] using (((by simpa [Function.comp_def] using
      ((continuous_exp.comp continuous_neg).tendsto 0).mono_left nhdsWithin_le_nhds :
      Tendsto (fun ω : ℝ ↦ exp (-ω)) (𝓝[>] 0) (𝓝 1)).neg).div hq one_ne_zero).congr' (by
        filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
        simp only [Pi.div_apply]; field_simp [hω.ne'])
  have hF_cont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, show F 0 = -1 by simp [F], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε; rcases Metric.tendsto_nhdsWithin_nhds.mp hF_zero ε hε with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun ω hω hd ↦ ?_⟩
    rcases eq_or_lt_of_le hω with rfl | hpos; · simp [F, hε]
    · simpa [F, hpos.ne'] using h hpos hd
  have hF_deriv : ∀ ω ∈ Ioi (0 : ℝ), HasDerivAt F (g ω) ω := fun ω (hω : 0 < ω) ↦ by
    have hden := (one_sub_exp_neg_pos hω).ne'
    exact ((((hasDerivAt_neg ω).mul (by simpa using (hasDerivAt_neg ω).exp)).congr_deriv
      (by ring) : HasDerivAt (fun t : ℝ ↦ -t * exp (-t)) ((-1 + ω) * exp (-ω)) ω).fun_div
        (by simpa using ((hasDerivAt_neg ω).exp.const_sub (1 : ℝ)) :
          HasDerivAt (fun t : ℝ ↦ 1 - exp (-t)) (exp (-ω)) ω) hden |>.congr_deriv
        (by dsimp [g]; field_simp [hden]; ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hω) fun t ht ↦ by simp [F, ne_of_gt ht])
  have hg_nn : ∀ ω ∈ Ioi (0 : ℝ), 0 ≤ g ω := fun ω (hω : 0 < ω) ↦
    div_nonneg (mul_nonneg (by linarith [add_one_le_exp (-ω)]) (exp_nonneg _)) (sq_nonneg _)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    simpa [zero_div] using (((by simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).neg :
      Tendsto (fun ω : ℝ ↦ -ω * exp (-ω)) atTop (𝓝 0)).div
      (by simpa using tendsto_const_nhds.sub (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot) :
        Tendsto (fun ω : ℝ ↦ 1 - exp (-ω)) atTop (𝓝 1)) one_ne_zero)).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω; simp [F, Pi.div_apply, hω.ne'])
  have hg_int := integrableOn_Ioi_deriv_of_nonneg hF_cont hF_deriv hg_nn hF_top
  have hfrull_int : IntegrableOn (fun ω : ℝ ↦ (exp (-ω) - exp (-c * ω)) / ω) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤) (C := 1 + c)).mono'
        (Measurable.aestronglyMeasurable (by fun_prop))
        ((ae_restrict_mem measurableSet_Ioc).mono fun ω ⟨hω0, _⟩ ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hω0, div_le_iff₀ hω0, abs_le]
          have h4 : 0 ≤ 1 - exp (-c * ω) := by
            simpa [neg_mul] using (one_sub_exp_neg_pos (mul_pos hc hω0)).le
          constructor <;> linarith [add_one_le_exp (-ω), add_one_le_exp (-c * ω),
            (one_sub_exp_neg_pos hω0).le])
    · refine ((integrableOn_exp_neg_Ioi.add (integrableOn_exp_neg_mul_Ioi hc)).mono_set
        (Ioi_subset_Ioi zero_le_one)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        ((ae_restrict_mem measurableSet_Ioi).mono fun ω (hω1 : 1 < ω) ↦ by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans hω1)]
          exact (div_le_self (abs_nonneg _) hω1.le).trans
            ((abs_sub _ _).trans_eq (by rw [abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)]; rfl)))
  have hfrull_val : ∫ ω in Ioi (0 : ℝ), (exp (-ω) - exp (-c * ω)) / ω = log c := by
    have hcf : Continuous fun u : ℝ ↦ exp (-u) := continuous_exp.comp continuous_neg
    rw [setIntegral_congr_fun measurableSet_Ioi
        (g := fun ω : ℝ ↦ ω⁻¹ • (exp (-(1 * ω)) - exp (-(c * ω))))
        fun _ _ ↦ by simp [smul_eq_mul, div_eq_inv_mul, mul_comm],
      Frullani.integral_Ioi_eq (hcf.continuousOn.locallyIntegrableOn measurableSet_Ioi)
        zero_lt_one hc (by simpa using (hcf.tendsto 0).mono_left nhdsWithin_le_nhds)
        (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
        (hfrull_int.congr_fun (fun _ _ ↦ by simp [smul_eq_mul, div_eq_inv_mul, mul_comm])
          measurableSet_Ioi), div_one, sub_zero, smul_eq_mul, mul_one]
  have heq_pt : ∀ ω ∈ Ioi (0 : ℝ),
      g ω + (1 / (1 - exp (-ω)) - 1 / ω) * exp (-ω) + (exp (-ω) - exp (-c * ω)) / ω =
        ω / (4 * sinh (ω / 2) ^ 2) - exp (-c * ω) / ω := fun ω (hω : 0 < ω) ↦ by
    have hden := (one_sub_exp_neg_pos hω).ne'
    rw [four_mul_sinh_half_sq]; dsimp [g]; field_simp [hω.ne', hden, (exp_pos (-ω)).ne']; ring
  have hge : IntegrableOn (fun ω : ℝ ↦ g ω + (1 / (1 - exp (-ω)) - 1 / ω) * exp (-ω)) (Ioi 0) :=
    hg_int.add integrableOn_euler_kernel_Ioi
  refine ⟨(hge.add hfrull_int).congr_fun heq_pt measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq_pt, integral_add hge hfrull_int,
    integral_add hg_int integrableOn_euler_kernel_Ioi,
    integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hg_nn hF_top,
    ← eulerMascheroniConstant_eq_integral, hfrull_val]; simp [F]

private lemma integrableOn_hyperbolic_k2 {m c : ℝ} (hm : m ≠ 0) (hc : 0 < c) :
    IntegrableOn (fun ω : ℝ ↦ (1 / (sinh (ω / 2) ^ 2 + m ^ 2) - exp (-c * ω) / m ^ 2) / ω)
      (Ioi 0) := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_ne_zero hm
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)
      (C := 3 / m ^ 4 + c / m ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioc).mono fun ω ⟨hω0, hω1⟩ ↦ by
        have hden : 0 < sinh (ω / 2) ^ 2 + m ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hω0,
          show 1 / (sinh (ω / 2) ^ 2 + m ^ 2) - exp (-c * ω) / m ^ 2 =
            -sinh (ω / 2) ^ 2 / (m ^ 2 * (sinh (ω / 2) ^ 2 + m ^ 2)) + (1 - exp (-c * ω)) / m ^ 2
            by field_simp [hm2.ne', hden.ne']; ring]
        have hsinh_le : sinh (ω / 2) ^ 2 ≤ 3 * ω := by
          have hexp : exp (ω / 2) ≤ 3 :=
            (exp_le_exp.mpr (by linarith : ω / 2 ≤ 1)).trans (by linarith [exp_one_lt_d9])
          have hs : sinh (ω / 2) ≤ 3 / 2 * ω := by
            rw [sinh_eq, show exp (ω / 2) - exp (-(ω / 2)) = exp (ω / 2) * (1 - exp (-ω)) by
              rw [mul_sub, mul_one, ← exp_add]; congr 2; ring]
            nlinarith [exp_pos (ω / 2), add_one_le_exp (-ω), (one_sub_exp_neg_pos hω0).le]
          nlinarith [(sinh_pos_of_pos (by linarith : 0 < ω / 2)).le]
        have h1 : |-sinh (ω / 2) ^ 2 / (m ^ 2 * (sinh (ω / 2) ^ 2 + m ^ 2))| ≤ 3 * ω / m ^ 4 := by
          rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (mul_pos hm2 hden)]
          exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (by nlinarith [sq_nonneg (sinh (ω / 2))])).trans
            (div_le_div_of_nonneg_right hsinh_le (by positivity))
        have h2 : |(1 - exp (-c * ω)) / m ^ 2| ≤ c * ω / m ^ 2 := by
          have hnn : 0 ≤ 1 - exp (-c * ω) := by
            simpa [neg_mul] using (one_sub_exp_neg_pos (mul_pos hc hω0)).le
          rw [abs_div, abs_of_nonneg hnn, abs_of_pos hm2]
          exact div_le_div_of_nonneg_right (by linarith [add_one_le_exp (-c * ω)]) hm2.le
        exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h1 h2))
          hω0.le).trans_eq (by field_simp [hω0.ne', hm]))
  · refine (((integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul
        16).add (IntegrableOn.mono_set ((integrableOn_exp_neg_mul_Ioi hc).div_const (m ^ 2))
        (Ioi_subset_Ioi zero_le_one))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_mem measurableSet_Ioi).mono fun ω (hω1 : 1 < ω) ↦ by
        have hω0 : 0 < ω := zero_lt_one.trans hω1
        have hden : 0 < sinh (ω / 2) ^ 2 + m ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hω0]
        have hsinh_ge : ω / 4 ≤ sinh (ω / 2) := by
          rw [sinh_eq]
          linarith [add_one_le_exp (ω / 2), exp_le_one_iff.mpr (by linarith : -(ω / 2) ≤ 0)]
        have htri : |1 / (sinh (ω / 2) ^ 2 + m ^ 2) - exp (-c * ω) / m ^ 2| ≤
            1 / (sinh (ω / 2) ^ 2 + m ^ 2) + exp (-c * ω) / m ^ 2 := (abs_sub _ _).trans_eq (by
          rw [abs_of_pos (div_pos zero_lt_one hden), abs_of_pos (div_pos (exp_pos _) hm2)])
        have hb1 : 1 / (ω * (sinh (ω / 2) ^ 2 + m ^ 2)) ≤ 16 * ω ^ (-3 : ℝ) := by
          rw [rpow_neg hω0.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast,
            ← div_eq_mul_inv, div_le_div_iff₀ (mul_pos hω0 hden) (by positivity)]
          nlinarith [sq_nonneg ω, hm2, sq_nonneg (sinh (ω / 2) - ω / 4)]
        exact ((div_le_div_of_nonneg_right htri hω0.le).trans_eq (by
          field_simp [hω0.ne', hden.ne', hm2.ne'])).trans
          (add_le_add hb1 (div_le_self (div_nonneg (exp_nonneg _) hm2.le) hω1.le)))

/-- Integrability of the integrand of `Real.hyperbolicLogGammaIntegral m` on `(0, ∞)` for
`m ≠ 0`. -/
theorem integrableOn_hyperbolicLogGammaIntegrand {m : ℝ} (hm : m ≠ 0) :
    IntegrableOn (fun ω : ℝ ↦
        (1 / (sinh (ω / 2) ^ 2 + m ^ 2) - 1 / m ^ 2 + ω ^ 2 / (4 * m ^ 4)) /
          (ω * sinh (ω / 2) ^ 2)) (Set.Ioi 0) :=
  IntegrableOn.congr_fun
    (((hyperbolic_k1_integrable_and_eq zero_lt_one).1.const_mul (1 / m ^ 4)).sub
      ((integrableOn_hyperbolic_k2 hm zero_lt_one).const_mul (1 / m ^ 2)))
    (fun ω (hω : 0 < ω) ↦ by
      have hsh : sinh (ω / 2) ≠ 0 := (sinh_pos_of_pos (by linarith)).ne'
      have hden : sinh (ω / 2) ^ 2 + m ^ 2 ≠ 0 := by positivity
      dsimp; field_simp [hω.ne', hsh, hden, hm]; ring) measurableSet_Ioi

private lemma trig_root_props {P p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < P) :
    let θ : ℝ := π * (p : ℝ) / (P : ℝ)
    let z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    0 < θ ∧ θ < π ∧ z ≠ 1 ∧ z ^ (2 * P) = 1 := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Nat.zero_lt_of_lt hp2)
  have hPc : ((P : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hθ0 : 0 < π * (p : ℝ) / (P : ℝ) := by positivity
  have hθpi : π * (p : ℝ) / (P : ℝ) < π :=
    (div_lt_iff₀ hP).mpr (mul_lt_mul_of_pos_left (by exact_mod_cast hp2) pi_pos)
  refine ⟨hθ0, hθpi, fun h ↦ ?_, ?_⟩
  · have him := congr_arg Complex.im h; rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact (sin_pos_of_pos_of_lt_pi hθ0 hθpi).ne' him
  · rw [← Complex.exp_natCast_mul, show ((2 * P : ℕ) : ℂ) * (((π * (p : ℝ) / (P : ℝ) : ℝ) : ℂ) *
        Complex.I) = ((p : ℤ) : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; field_simp [hPc],
      Complex.exp_eq_one_iff]; exact ⟨p, rfl⟩

private lemma exp_pow_im {θ : ℝ} (a : ℕ) :
    (Complex.exp ((θ : ℂ) * Complex.I) ^ a).im = sin ((a : ℝ) * θ) := by
  rw [← Complex.exp_natCast_mul, show (a : ℂ) * ((θ : ℂ) * Complex.I) =
      (((a : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

private lemma sum_sin_mul_eq_zero {P p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < P) :
    ∑ a ∈ Finset.range (2 * P), sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ)) = 0 := by
  obtain ⟨_, _, hz1, hzN⟩ := trig_root_props hp1 hp2; set θ : ℝ := π * (p : ℝ) / (P : ℝ)
  have him := congr_arg Complex.im (by rw [geom_sum_eq hz1, hzN, sub_self, zero_div] :
    ∑ a ∈ Finset.range (2 * P), Complex.exp ((θ : ℂ) * Complex.I) ^ a = 0)
  simp only [Complex.im_sum, Complex.zero_im, exp_pow_im] at him
  convert him using 2 with a; congr 1; dsimp [θ]; ring

private lemma sum_weighted_sin_eq {P p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < P) :
    ∑ a ∈ Finset.range (2 * P),
      sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ)) * ((a : ℝ) / (2 * (P : ℝ)) - 1) =
      -sin (π * (p : ℝ) / (P : ℝ)) / (4 * sin (π * (p : ℝ) / (2 * (P : ℝ))) ^ 2) := by
  obtain ⟨_, _, hz1, hzN⟩ := trig_root_props hp1 hp2
  set θ : ℝ := π * (p : ℝ) / (P : ℝ); set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hP : (0 : ℝ) < P := by exact_mod_cast (Nat.zero_lt_of_lt hp2)
  have hmul_sum : ∀ n : ℕ, (1 - z) * (∑ a ∈ Finset.range n, (a : ℂ) * z ^ a) =
      (∑ a ∈ Finset.range n, z ^ a) - 1 - ((n : ℂ) - 1) * z ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]; push_cast; ring
  have him := congr_arg Complex.im (show ∑ a ∈ Finset.range (2 * P), (a : ℂ) * z ^ a =
      -((2 * P : ℕ) : ℂ) / (1 - z) by
    rw [eq_div_iff (sub_ne_zero.mpr hz1.symm), mul_comm, hmul_sum, geom_sum_eq hz1, hzN]; ring)
  rw [Complex.im_sum, Finset.sum_congr rfl (g := fun a : ℕ ↦ (a : ℝ) * sin ((a : ℝ) * θ))
      fun a _ ↦ by rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
        exp_pow_im],
    show (-((2 * P : ℕ) : ℂ) / (1 - z)).im = -(2 * (P : ℝ)) * sin θ / (4 * sin (θ / 2) ^ 2) by
      rw [Complex.div_im, Complex.normSq_apply]
      simp only [z, Complex.neg_re, Complex.neg_im, Complex.natCast_re, Complex.natCast_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, ← sq, zero_sub]
      rw [show (1 - cos θ) ^ 2 + (-sin θ) ^ 2 = 4 * sin (θ / 2) ^ 2 by
        nlinarith [cos_eq_one_sub_two_mul_sin_half_sq θ, sin_sq_add_cos_sq θ]]; push_cast; ring]
    at him
  rw [show ∑ a ∈ Finset.range (2 * P),
        sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ)) * ((a : ℝ) / (2 * (P : ℝ)) - 1) =
        (1 / (2 * (P : ℝ))) * (∑ a ∈ Finset.range (2 * P), (a : ℝ) * sin ((a : ℝ) * θ)) -
        ∑ a ∈ Finset.range (2 * P), sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ)) by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [show (a : ℝ) * θ = π * (p : ℝ) * (a : ℝ) / (P : ℝ) by dsimp [θ]; ring]; ring,
    him, sum_sin_mul_eq_zero hp1 hp2, sub_zero,
    show θ / 2 = π * (p : ℝ) / (2 * (P : ℝ)) by dsimp [θ]; ring]; field_simp [hP.ne']

private lemma sum_sin_mul_exp_eq {P p : ℕ} (hp1 : 1 ≤ p) (hp2 : p < P) {ω : ℝ} (hω : 0 < ω) :
    ∑ a ∈ Finset.range (2 * P),
      sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ)) * exp (-(a : ℝ) * ω) =
      (1 - exp (-((2 * P : ℕ) : ℝ) * ω)) * sin (π * (p : ℝ) / (P : ℝ)) /
        (4 * (sinh (ω / 2) ^ 2 + sin (π * (p : ℝ) / (2 * (P : ℝ))) ^ 2)) := by
  obtain ⟨_, _, _, hzN⟩ := trig_root_props hp1 hp2; set θ : ℝ := π * (p : ℝ) / (P : ℝ)
  set w : ℂ := ((exp (-ω) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw1 : w ≠ 1 := fun h ↦ by
    have hnorm : ‖w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _),
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact exp_lt_one_iff.mpr (neg_lt_zero.mpr hω)
    rw [h, norm_one] at hnorm; exact lt_irrefl 1 hnorm
  have him := congr_arg Complex.im (show ∑ a ∈ Finset.range (2 * P), w ^ a =
      (((1 - exp (-((2 * P : ℕ) : ℝ) * ω)) : ℝ) : ℂ) / (1 - w) by
    rw [geom_sum_eq hw1, show w ^ (2 * P) = ((exp (-((2 * P : ℕ) : ℝ) * ω) : ℝ) : ℂ) by
        rw [mul_pow, hzN, mul_one, ← Complex.ofReal_pow, ← exp_natCast_mul]; congr 2; ring,
      Complex.ofReal_sub, Complex.ofReal_one,
      show ((exp (-((2 * P : ℕ) : ℝ) * ω) : ℝ) : ℂ) - 1 =
        -(1 - ((exp (-((2 * P : ℕ) : ℝ) * ω) : ℝ) : ℂ)) by ring,
      show w - 1 = -(1 - w) by ring, neg_div_neg_eq])
  rw [Complex.im_sum, Finset.sum_congr rfl
      (g := fun a : ℕ ↦ sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ)) * exp (-(a : ℝ) * ω)) fun a _ ↦ by
        rw [mul_pow, ← Complex.ofReal_pow, ← exp_natCast_mul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, exp_pow_im, zero_mul, add_zero, mul_comm,
          show (a : ℝ) * θ = π * (p : ℝ) * (a : ℝ) / (P : ℝ) by dsimp [θ]; ring,
          show (a : ℝ) * -ω = -(a : ℝ) * ω by ring],
    Complex.div_im, Complex.normSq_apply] at him
  simp only [w, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← sq, zero_mul, sub_zero,
    add_zero, zero_sub] at him
  rw [show (1 - exp (-ω) * cos θ) ^ 2 + (-(exp (-ω) * sin θ)) ^ 2 =
        4 * exp (-ω) * (sinh (ω / 2) ^ 2 + sin (θ / 2) ^ 2) by
      have he : 4 * exp (-ω) * sinh (ω / 2) ^ 2 = (1 - exp (-ω)) ^ 2 := by
        rw [mul_assoc, mul_comm (exp (-ω)), ← mul_assoc, four_mul_sinh_half_sq,
          div_mul_cancel₀ _ (exp_pos _).ne']
      nlinarith [cos_eq_one_sub_two_mul_sin_half_sq θ, sin_sq_add_cos_sq θ, sq_nonneg (exp (-ω))],
    show θ / 2 = π * (p : ℝ) / (2 * (P : ℝ)) by dsimp [θ]; ring] at him
  have hden : 4 * (sinh (ω / 2) ^ 2 + sin (π * (p : ℝ) / (2 * (P : ℝ))) ^ 2) ≠ 0 := by
    have : 0 < sinh (ω / 2) := sinh_pos_of_pos (by linarith); positivity
  rw [him]; field_simp [(exp_pos (-ω)).ne', hden]; ring

/-- **Exact evaluation of the hyperbolic-trigonometric log-Gamma integral** at rational sine
arguments `m = sin (π * p / (2 * P))` (`2 ≤ P`, `1 ≤ p < P`). -/
theorem hyperbolicLogGammaIntegral_sin_eq {P p : ℕ} (hP : 2 ≤ P) (hp1 : 1 ≤ p) (hp2 : p < P) :
    hyperbolicLogGammaIntegral (sin (π * (p : ℝ) / (2 * (P : ℝ)))) =
      (1 + eulerMascheroniConstant + log (2 * (P : ℝ))) /
          sin (π * (p : ℝ) / (2 * (P : ℝ))) ^ 4 -
        4 / sin (π * (p : ℝ) / (2 * (P : ℝ))) ^ 2 * ∑ a ∈ Finset.Icc 1 (2 * P - 1),
          (sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ)) / sin (π * (p : ℝ) / (P : ℝ))) *
            log (Gamma ((a : ℝ) / (2 * (P : ℝ)))) := by
  set m : ℝ := sin (π * (p : ℝ) / (2 * (P : ℝ))); set θ : ℝ := π * (p : ℝ) / (P : ℝ)
  set N : ℝ := 2 * (P : ℝ); let S : ℕ → ℝ := fun a ↦ sin (π * (p : ℝ) * (a : ℝ) / (P : ℝ))
  have hPpos : (0 : ℝ) < P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hP)
  have hNpos : 0 < N := by positivity
  obtain ⟨hθ0, hθpi, _, _⟩ := trig_root_props hp1 hp2
  have hsin_θ : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθpi
  have hm_pos : 0 < m := sin_pos_of_pos_of_lt_pi (by positivity) (by
    rw [div_lt_iff₀ hNpos]
    nlinarith [mul_lt_mul_of_pos_left (by exact_mod_cast hp2 : (p : ℝ) < P) pi_pos, pi_pos, hPpos])
  have hsum_logG : ∑ a ∈ Finset.Icc 1 (2 * P - 1), (S a / sin θ) * log (Gamma ((a : ℝ) / N)) =
      (1 / 4) * ∫ ω in Ioi (0 : ℝ),
        (1 / (sinh (ω / 2) ^ 2 + m ^ 2) - exp (-N * ω) / m ^ 2) / ω := by
    have ha_pos : ∀ a ∈ Finset.Icc 1 (2 * P - 1), (0 : ℝ) < (a : ℝ) / N := fun _ ha ↦
      div_pos (lt_of_lt_of_le zero_lt_one (by exact_mod_cast (Finset.mem_Icc.mp ha).1)) hNpos
    rw [Finset.sum_congr rfl (g := fun a : ℕ ↦ ∫ t in Ioi (0 : ℝ), (S a / sin θ) *
          ((((a : ℝ) / N - 1) * exp (-t) + (exp (-((a : ℝ) / N) * t) - exp (-t)) /
            (1 - exp (-t))) / t))
        fun a ha ↦ by rw [log_Gamma_eq_malmsten_integral (ha_pos a ha), integral_const_mul],
      ← integral_finsetSum _ fun a ha ↦ (integrableOn_malmsten_Ioi (ha_pos a ha)).const_mul _,
      setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦
        (1 / (4 * t)) * (1 / (sinh (t / (2 * N)) ^ 2 + m ^ 2) - exp (-t) / m ^ 2))
        fun t (ht : 0 < t) ↦ by
          have hden := (one_sub_exp_neg_pos ht).ne'
          have hrange (f : ℕ → ℝ) :
              ∑ a ∈ Finset.Icc 1 (2 * P - 1), S a * f a =
                ∑ a ∈ Finset.range (2 * P), S a * f a := by
            rw [show Finset.Icc 1 (2 * P - 1) = (Finset.range (2 * P)).erase 0 by
                  ext a; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega,
              ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < 2 * P))]; simp [S]
          rw [show ∑ a ∈ Finset.Icc 1 (2 * P - 1), (S a / sin θ) * ((((a : ℝ) / N - 1) * exp (-t) +
                (exp (-((a : ℝ) / N) * t) - exp (-t)) / (1 - exp (-t))) / t) =
              (exp (-t) / (t * sin θ)) * (∑ a ∈ Finset.range (2 * P), S a * ((a : ℝ) / N - 1)) +
              (1 / (t * (1 - exp (-t)) * sin θ)) * (∑ a ∈ Finset.range (2 * P),
                S a * exp (-(a : ℝ) * (t / N))) -
              (exp (-t) / (t * (1 - exp (-t)) * sin θ)) * (∑ a ∈ Finset.range (2 * P), S a) by
              rw [← hrange (fun a ↦ (a : ℝ) / N - 1), ← hrange (fun a ↦ exp (-(a : ℝ) * (t / N))),
                show ∑ a ∈ Finset.range (2 * P), S a = ∑ a ∈ Finset.Icc 1 (2 * P - 1), S a * 1 by
                  simpa using (hrange (fun _ ↦ (1 : ℝ))).symm,
                Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ ↦ by
                rw [show -(a : ℝ) * (t / N) = -((a : ℝ) / N) * t by ring]
                field_simp [ht.ne', hden, hsin_θ.ne']; ring,
            sum_weighted_sin_eq hp1 hp2, sum_sin_mul_exp_eq hp1 hp2 (div_pos ht hNpos),
            sum_sin_mul_eq_zero hp1 hp2, mul_zero, sub_zero,
            show -((2 * P : ℕ) : ℝ) * (t / N) = -t by dsimp [N]; push_cast; field_simp [hPpos.ne'],
            show t / N / 2 = t / (2 * N) by ring]
          have hden2 : 0 < sinh (t / (2 * N)) ^ 2 + m ^ 2 := by positivity
          dsimp only [θ, m, N] at hsin_θ hm_pos hden2 ⊢
          field_simp [ht.ne', hden, hsin_θ.ne', hm_pos.ne', hden2.ne']; ring]
    let G t := (1 / (4 * t)) * (1 / (sinh (t / (2 * N)) ^ 2 + m ^ 2) - exp (-t) / m ^ 2)
    have hchg := integral_comp_mul_left_Ioi G 0 hNpos; simp only [mul_zero, smul_eq_mul] at hchg
    rw [show ∫ t in Ioi (0 : ℝ), G t = N * ∫ ω in Ioi (0 : ℝ), G (N * ω) by
        rw [hchg, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul],
      ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ by
      dsimp [G]; rw [show N * ω / (2 * N) = ω / 2 by field_simp [hNpos.ne'], neg_mul]
      field_simp [hNpos.ne', hω.ne', hm_pos.ne']
  have hk1 := hyperbolic_k1_integrable_and_eq hNpos
  rw [hyperbolicLogGammaIntegral_def, hsum_logG,
    show ∫ ω in Ioi (0 : ℝ),
        (1 / (sinh (ω / 2) ^ 2 + m ^ 2) - 1 / m ^ 2 + ω ^ 2 / (4 * m ^ 4)) /
          (ω * sinh (ω / 2) ^ 2) =
        (1 / m ^ 4) * (∫ ω in Ioi (0 : ℝ), (ω / (4 * sinh (ω / 2) ^ 2) - exp (-N * ω) / ω)) -
        (1 / m ^ 2) * (∫ ω in Ioi (0 : ℝ),
          (1 / (sinh (ω / 2) ^ 2 + m ^ 2) - exp (-N * ω) / m ^ 2) / ω) by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hk1.1.const_mul _)
        ((integrableOn_hyperbolic_k2 hm_pos.ne' hNpos).const_mul _)]
      exact setIntegral_congr_fun measurableSet_Ioi fun ω (hω : 0 < ω) ↦ by
        have hsh : sinh (ω / 2) ≠ 0 := (sinh_pos_of_pos (by linarith)).ne'
        have hden : sinh (ω / 2) ^ 2 + m ^ 2 ≠ 0 := by positivity
        field_simp [hω.ne', hsh, hden, hm_pos.ne']; ring, hk1.2]; ring
/-! ### Part 4: Glaisher–Kinkelin constant and half-interval log-Gamma ratio integrals -/

/-- The **Glaisher–Kinkelin constant** `A = exp (1 / 12 - Re (ζ' (-1)))`. -/
def glaisherKinkelinConstant : ℝ := exp (1 / 12 - (deriv riemannZeta (-1 : ℂ)).re)

/-- Unfolding lemma for `Real.glaisherKinkelinConstant`. -/
theorem glaisherKinkelinConstant_def :
    glaisherKinkelinConstant = exp (1 / 12 - (deriv riemannZeta (-1 : ℂ)).re) := rfl

/-- `Real.glaisherKinkelinConstant` is strictly positive. -/
theorem glaisherKinkelinConstant_pos : 0 < glaisherKinkelinConstant := exp_pos _

/-- `Real.log Real.glaisherKinkelinConstant = 1 / 12 - (deriv riemannZeta (-1)).re`. -/
@[simp] theorem log_glaisherKinkelinConstant :
    log glaisherKinkelinConstant = 1 / 12 - (deriv riemannZeta (-1 : ℂ)).re := log_exp _

/-- Functional-equation relation for the Glaisher–Kinkelin constant:
`12 * log A = γ + log (2 * π) - (6 / π ^ 2) * Re (ζ' (2))`. -/
theorem twelve_mul_log_glaisherKinkelinConstant_eq :
    12 * log glaisherKinkelinConstant =
      eulerMascheroniConstant + log (2 * π) - 6 / π ^ 2 * (deriv riemannZeta (2 : ℂ)).re := by
  have hev : (fun s : ℂ ↦ riemannZeta (1 - s)) =ᶠ[𝓝 (2 : ℂ)] fun s : ℂ ↦
      2 * ((2 * (π : ℂ)) ^ (-s)) * Complex.Gamma s * Complex.cos ((π : ℂ) * s / 2) *
        riemannZeta s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s (hs : 1 < s.re)
    exact riemannZeta_one_sub (fun n h ↦ by
      have hre := congr_arg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n])
      (fun h ↦ by simp [h] at hs)
  have hd_lhs : HasDerivAt (fun s : ℂ ↦ riemannZeta (1 - s)) (-deriv riemannZeta (-1 : ℂ)) 2 := by
    simpa [Function.comp_def] using (show HasDerivAt riemannZeta (deriv riemannZeta (-1 : ℂ))
      ((1 : ℂ) - 2) by rw [show (1 : ℂ) - 2 = (-1 : ℂ) by norm_num]
                       exact (differentiableAt_riemannZeta (by norm_num)).hasDerivAt).comp (2 : ℂ)
      ((hasDerivAt_id (2 : ℂ)).const_sub 1)
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hd_a : HasDerivAt (fun s : ℂ ↦ 2 * ((2 * (π : ℂ)) ^ (-s)))
      (-((log (2 * π) : ℝ) : ℂ) / (2 * (π : ℂ) ^ 2)) 2 :=
    (((hasDerivAt_neg (2 : ℂ)).const_cpow (Or.inl (by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'))).const_mul (2 : ℂ)).congr_deriv (by
        rw [show (2 * (π : ℂ)) = (((2 * π : ℝ) : ℂ)) by push_cast; rfl,
          ← Complex.ofReal_log (by positivity), Complex.cpow_neg,
          show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        push_cast; field_simp [hpi_ne])
  have hd_b : HasDerivAt Complex.Gamma (((1 - eulerMascheroniConstant : ℝ) : ℂ)) 2 :=
    (Complex.differentiableAt_Gamma 2 fun m h ↦ by
      have := congr_arg Complex.re h; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m]).hasDerivAt.congr_deriv (by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.deriv_Gamma_ofReal (fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]),
          show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, deriv_Gamma_nat 1]
        simp [harmonic_succ]; ring)
  have hd_c : HasDerivAt (fun s : ℂ ↦ Complex.cos ((π : ℂ) * s / 2)) 0 2 :=
    ((HasDerivAt.comp (h := fun s : ℂ ↦ (π : ℂ) * s / 2) (2 : ℂ)
      (Complex.hasDerivAt_cos ((π : ℂ) * 2 / 2))
      (by simpa using ((hasDerivAt_id (2 : ℂ)).const_mul (π : ℂ)).div_const (2 : ℂ))
      ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by rw [show (π : ℂ) * 2 / 2 = (π : ℂ) by ring, Complex.sin_pi]; ring)
  have heq := hd_lhs.unique ((((hd_a.mul hd_b).mul hd_c).mul
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt).congr_of_eventuallyEq hev)
  simp only [Pi.mul_apply, riemannZeta_two,
    show 2 * ((2 * (π : ℂ)) ^ (-(2 : ℂ))) = 1 / (2 * (π : ℂ) ^ 2) by
      rw [Complex.cpow_neg, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      field_simp [hpi_ne],
    show Complex.Gamma (2 : ℂ) = 1 by
      rw [show (2 : ℂ) = ((1 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]; simp,
    show Complex.cos ((π : ℂ) * 2 / 2) = -1 by
      rw [show (π : ℂ) * 2 / 2 = (π : ℂ) by ring, Complex.cos_pi]] at heq
  have hre2 := congr_arg Complex.re (show -deriv riemannZeta (-1 : ℂ) =
      (((log (2 * π) + eulerMascheroniConstant - 1 : ℝ) : ℂ) / 12) -
        deriv riemannZeta (2 : ℂ) / (2 * (π : ℂ) ^ 2) by
    rw [heq]; push_cast; field_simp [hpi_ne]; ring)
  rw [Complex.neg_re, Complex.sub_re, show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num,
    show 2 * (π : ℂ) ^ 2 = (((2 * π ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
    Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.ofReal_re] at hre2
  rw [log_glaisherKinkelinConstant]; field_simp [pi_ne_zero] at hre2 ⊢; linarith

/-- Series representation of `-Re (ζ' (2))`:
`HasSum (fun n : ℕ ↦ log (n + 1) / (n + 1) ^ 2) (-(deriv riemannZeta 2).re)`. -/
theorem hasSum_log_div_sq_eq_neg_deriv_riemannZeta_two :
    HasSum (fun n : ℕ ↦ log ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2)
      (-(deriv riemannZeta (2 : ℂ)).re) := by
  have hlt : LSeries.abscissaOfAbsConv 1 < (2 : ℂ).re := by
    rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast (by norm_num : (1 : ℝ) < 2)
  have hs_c : HasSum (fun n : ℕ ↦ LSeries.term (LSeries.logMul 1) (2 : ℂ) n)
      (-deriv riemannZeta (2 : ℂ)) := by
    have h1 := (LSeriesSummable_logMul_of_lt_re hlt).LSeriesHasSum
    rwa [show LSeries (LSeries.logMul 1) (2 : ℂ) = -deriv riemannZeta (2 : ℂ) by
      rw [← Filter.EventuallyEq.deriv_eq (by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs using LSeries_one_eq_riemannZeta hs),
        LSeries_deriv hlt, neg_neg]] at h1
  have hs_shift := (hasSum_nat_add_iff' 1).mpr
    (by simpa [Complex.neg_re] using Complex.reCLM.hasSum hs_c)
  simp only [Finset.sum_range_one, LSeries.term_zero, Complex.zero_re, sub_zero] at hs_shift
  exact hs_shift.congr_fun fun n ↦ by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), LSeries.logMul, Pi.one_apply, mul_one,
      show (((n + 1 : ℕ) : ℂ)) = (((((n : ℝ) + 1 : ℝ)) : ℂ)) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num,
      Complex.cpow_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.ofReal_re]

private lemma odd_real_parseval_inner {f g : ℝ → ℝ}
    (hf : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hg : MemLp (fun x : ℝ ↦ (g x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)))
    (hf_odd : ∀ x ∈ Ioo (0 : ℝ) 1, f (1 - x) = -f x)
    (hg_odd : ∀ x ∈ Ioo (0 : ℝ) 1, g (1 - x) = -g x) :
    HasSum (fun p : ℕ ↦
        2 * (∫ x in (0 : ℝ)..1, sin (2 * π * ((p : ℝ) + 1) * x) * f x) *
          (∫ x in (0 : ℝ)..1, sin (2 * π * ((p : ℝ) + 1) * x) * g x))
      (∫ x in (0 : ℝ)..1, f x * g x) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have to_L1 {h : ℝ → ℝ} (hh : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ) : IntegrableOn h (Ioc 0 1) :=
    (Complex.reCLM.integrable_comp (hh.integrable one_le_two)).congr (ae_of_all _ fun _ ↦ rfl)
  have mul_bdd_int {h b : ℝ → ℝ} (hh : IntegrableOn h (Ioc 0 1)) (hb : Continuous b)
      (hle : ∀ x, |b x| ≤ 1) : IntervalIntegrable (fun x : ℝ ↦ b x * h x) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_mul_bdd hh hb.aestronglyMeasurable (ae_of_all _ hle))
  have to_c {h : ℝ → ℝ} (hh : IntervalIntegrable h volume 0 1) :
      IntervalIntegrable (fun x : ℝ ↦ (h x : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (Complex.ofRealCLM.integrable_comp
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hh))
  have hparseval_odd {h : ℝ → ℝ} (hh : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ)
      (hodd : ∀ x ∈ Ioo (0 : ℝ) 1, h (1 - x) = -h x) :
      HasSum (fun p : ℕ ↦ 2 * (∫ x in (0 : ℝ)..1, sin (2 * π * ((p : ℝ) + 1) * x) * h x) ^ 2)
        (∫ x in (0 : ℝ)..1, h x ^ 2) := by
    have hcoeff (n : ℤ) : ‖AddCircle.fourierCoeffOn zero_lt_one (fun x : ℝ ↦ (h x : ℂ)) n‖ ^ 2 =
        (∫ x in (0 : ℝ)..1, sin (2 * π * (n : ℝ) * x) * h x) ^ 2 := by
      rw [AddCircle.fourierCoeffOn_eq_integral]; simp only [sub_zero, div_one, one_smul]
      have hcos_int := mul_bdd_int (to_L1 hh) (by fun_prop) fun x ↦ abs_cos_le_one (2 * π * n * x)
      have hsin_int := mul_bdd_int (to_L1 hh) (by fun_prop) fun x ↦ abs_sin_le_one (2 * π * n * x)
      have h1c := Complex.ofRealCLM.intervalIntegral_comp_comm hcos_int
      have h2c := Complex.ofRealCLM.intervalIntegral_comp_comm hsin_int.neg
      simp only [Complex.ofRealCLM_apply, Pi.neg_apply] at h1c h2c
      have hcos_zero : ∫ x in (0 : ℝ)..1, cos (2 * π * (n : ℝ) * x) * h x = 0 := by
        have hc := intervalIntegral.integral_comp_sub_left
          (fun x : ℝ ↦ cos (2 * π * (n : ℝ) * x) * h x) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
        simp only [sub_zero, sub_self] at hc
        rw [show ∫ x in (0 : ℝ)..1, cos (2 * π * (n : ℝ) * (1 - x)) * h (1 - x) =
            -(∫ x in (0 : ℝ)..1, cos (2 * π * (n : ℝ) * x) * h x) by
          rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
            integral_Ioc_eq_integral_Ioo]
          exact setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
            rw [show cos (2 * π * (n : ℝ) * (1 - x)) = cos (2 * π * (n : ℝ) * x) by
                rw [show 2 * π * (n : ℝ) * (1 - x) =
                  ((2 * n : ℤ) : ℝ) * π - 2 * π * (n : ℝ) * x by push_cast; ring,
                  cos_sub, cos_int_mul_pi, sin_int_mul_pi, zpow_mul]; norm_num, hodd x hx]; ring]
          at hc; linarith
      rw [intervalIntegral.integral_congr (g := fun x : ℝ ↦
            (((cos (2 * π * (n : ℝ) * x) * h x : ℝ) : ℂ) +
              ((-(sin (2 * π * (n : ℝ) * x) * h x) : ℝ) : ℂ) * Complex.I)) fun x _ ↦ by
            rw [smul_eq_mul, AddCircle.fourier_coe_apply, sub_zero, Complex.ofReal_one, div_one,
              show 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) =
                ((-(2 * π * (n : ℝ) * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.exp_ofReal_mul_I, cos_neg, sin_neg]; push_cast; ring,
        intervalIntegral.integral_add (to_c hcos_int)
          ((to_c (h := fun x : ℝ ↦ -(sin (2 * π * (n : ℝ) * x) * h x)) hsin_int.neg).mul_const
            Complex.I),
        intervalIntegral.integral_mul_const, h1c, h2c, intervalIntegral.integral_neg, hcos_zero,
        Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_neg, sq_abs]
    have hps := AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one hh
    simp only [sub_zero, inv_one, one_smul] at hps
    have hnat := (hasSum_nat_add_iff' 1).mpr ((show ∫ x in (0 : ℝ)..1, ‖(h x : ℂ)‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, h x ^ 2 from intervalIntegral.integral_congr fun _ _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]) ▸ hps.congr_fun fun n ↦
          (hcoeff n).symm).nat_add_neg
    simp only [Finset.sum_range_one, Nat.cast_zero, Int.cast_zero, neg_zero, mul_zero, zero_mul,
      sin_zero, intervalIntegral.integral_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sub_zero] at hnat
    exact hnat.congr_fun fun p ↦ by
      rw [Int.cast_neg, show ∫ x in (0 : ℝ)..1, sin (2 * π * (-((p + 1 : ℕ) : ℤ) : ℝ) * x) * h x =
          -(∫ x in (0 : ℝ)..1, sin (2 * π * ((p : ℝ) + 1) * x) * h x) by
          rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ ↦ by
            push_cast
            rw [show 2 * π * (-((p : ℝ) + 1)) * x = -(2 * π * ((p : ℝ) + 1) * x) by ring, sin_neg]
            ring, neg_sq]; push_cast; ring
  have hadd_lp : MemLp (fun x : ℝ ↦ ((f x + g x : ℝ) : ℂ)) 2 μ :=
    (hf.add hg).ae_eq (ae_of_all _ fun _ ↦ by simp)
  have hsub_lp : MemLp (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) 2 μ :=
    (hf.sub hg).ae_eq (ae_of_all _ fun _ ↦ by simp)
  have to_sq {h : ℝ → ℝ} (hh : MemLp (fun x : ℝ ↦ (h x : ℂ)) 2 μ) :
      IntervalIntegrable (fun x : ℝ ↦ h x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((hh.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by
        dsimp; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]))
  have hpol := ((hparseval_odd hadd_lp fun x hx ↦ by rw [hf_odd x hx, hg_odd x hx]; ring).sub
    (hparseval_odd hsub_lp fun x hx ↦ by rw [hf_odd x hx, hg_odd x hx]; ring)).div_const 4
  rw [show ((∫ x in (0 : ℝ)..1, (f x + g x) ^ 2) - ∫ x in (0 : ℝ)..1, (f x - g x) ^ 2) / 4 =
      ∫ x in (0 : ℝ)..1, f x * g x by
        rw [← intervalIntegral.integral_sub (to_sq hadd_lp) (to_sq hsub_lp),
          ← intervalIntegral.integral_div]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hpol
  exact hpol.congr_fun fun p ↦ by
    set ω : ℝ := 2 * π * ((p : ℝ) + 1)
    have hsf := mul_bdd_int (to_L1 hf) (by fun_prop) fun x ↦ abs_sin_le_one (ω * x)
    have hsg := mul_bdd_int (to_L1 hg) (by fun_prop) fun x ↦ abs_sin_le_one (ω * x)
    rw [show ∫ x in (0 : ℝ)..1, sin (ω * x) * (f x + g x) =
        (∫ x in (0 : ℝ)..1, sin (ω * x) * f x) + ∫ x in (0 : ℝ)..1, sin (ω * x) * g x by
          rw [← intervalIntegral.integral_add hsf hsg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring,
      show ∫ x in (0 : ℝ)..1, sin (ω * x) * (f x - g x) =
        (∫ x in (0 : ℝ)..1, sin (ω * x) * f x) - ∫ x in (0 : ℝ)..1, sin (ω * x) * g x by
          rw [← intervalIntegral.integral_sub hsf hsg]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring]; ring

private lemma memLp_log_Gamma_ratio_Ioc :
    MemLp (fun α : ℝ ↦ ((log (Gamma α / Gamma (1 - α)) : ℝ) : ℂ)) 2
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hlog_L2 : MemLp (fun α : ℝ ↦ log α) 2 μ := by
    rw [memLp_two_iff_integrable_sq measurable_log.aestronglyMeasurable]
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))).const_mul
      16).mono' (measurable_log.pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun α ⟨hα0, hα1⟩ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hlog_le : -log α ≤ 4 * α ^ (-1 / 4 : ℝ) := by
          have h1 := (log_le_sub_one_of_pos (inv_pos.mpr (rpow_pos_of_pos hα0 (1 / 4)))).trans
            (by linarith : _ ≤ (α ^ (1 / 4 : ℝ))⁻¹)
          rw [log_inv, log_rpow hα0, ← rpow_neg hα0.le] at h1; linarith
        exact (by nlinarith [log_nonpos hα0.le hα1] :
          log α ^ 2 ≤ (4 * α ^ (-1 / 4 : ℝ)) ^ 2).trans_eq
          (by rw [mul_pow, ← rpow_natCast (α ^ (-1 / 4 : ℝ)), ← rpow_mul hα0.le]; norm_num))
  have hlogG_L2 : MemLp (fun α : ℝ ↦ log (Gamma α)) 2 μ := by
    have hcont : ContinuousOn (fun α : ℝ ↦ log (Gamma (α + 1))) (Icc (0 : ℝ) 1) :=
      continuousOn_log_Gamma_Ioi.comp (continuous_id.add continuous_const).continuousOn
        fun α hα ↦ mem_Ioi.mpr (by linarith [hα.1])
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    exact ((MemLp.of_bound ((hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc) C ((ae_restrict_mem measurableSet_Ioc).mono fun α hα ↦
        hC α (Ioc_subset_Icc_self hα))).sub hlog_L2).ae_eq
      ((ae_restrict_mem measurableSet_Ioc).mono fun α ⟨hα0, _⟩ ↦ by
        dsimp; rw [Gamma_add_one hα0.ne', log_mul hα0.ne' (Gamma_pos_of_pos hα0).ne']; ring)
  have hlogG1_L2 : MemLp (fun α : ℝ ↦ log (Gamma (1 - α))) 2 μ := by
    rw [memLp_two_iff_integrable_sq (by
      dsimp [μ]; rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact (continuousOn_log_Gamma_Ioi.comp (continuous_const.sub continuous_id).continuousOn
        fun α (hα : α ∈ Ioo (0 : ℝ) 1) ↦ mem_Ioi.mpr (sub_pos.mpr hα.2)).aestronglyMeasurable
        measurableSet_Ioo)]
    have hcomp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((memLp_two_iff_integrable_sq hlogG_L2.aestronglyMeasurable).mp hlogG_L2)).comp_sub_left 1
    simp only [sub_zero, sub_self] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hcomp.symm
  exact Complex.ofRealCLM.comp_memLp' ((hlogG_L2.sub hlogG1_L2).ae_eq
    ((show ∀ᵐ α ∂μ, α ∈ Ioo (0 : ℝ) 1 by
      dsimp [μ]; rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo).mono fun α ⟨hα0, hα1⟩ ↦ by
      change log (Gamma α) - log (Gamma (1 - α)) = log (Gamma α / Gamma (1 - α))
      rw [log_div (Gamma_pos_of_pos hα0).ne' (Gamma_pos_of_pos (sub_pos.mpr hα1)).ne']))

private lemma integrableOn_log_Gamma_ratio_Ioc :
    IntegrableOn (fun α : ℝ ↦ log (Gamma α / Gamma (1 - α))) (Ioc 0 1) :=
  (Complex.reCLM.integrable_comp (memLp_log_Gamma_ratio_Ioc.integrable one_le_two)).congr
    (ae_of_all _ fun _ ↦ rfl)

private lemma hasSum_kummer_series :
    HasSum (fun p : ℕ ↦ (eulerMascheroniConstant + log (2 * π * ((p : ℝ) + 1))) / ((p : ℝ) + 1) ^ 2)
      (2 * π ^ 2 * log glaisherKinkelinConstant) := by
  have hz2 : HasSum (fun p : ℕ ↦ (1 : ℝ) / ((p : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    exact h.congr_fun fun _ ↦ by push_cast; rfl
  have hsum := (hz2.mul_left (eulerMascheroniConstant + log (2 * π))).add
    hasSum_log_div_sq_eq_neg_deriv_riemannZeta_two
  rw [show (eulerMascheroniConstant + log (2 * π)) * (π ^ 2 / 6) +
      -(deriv riemannZeta (2 : ℂ)).re = 2 * π ^ 2 * log glaisherKinkelinConstant by
        have h12 := twelve_mul_log_glaisherKinkelinConstant_eq
        field_simp [pi_ne_zero] at h12 ⊢; linarith] at hsum
  exact hsum.congr_fun fun _ ↦ by rw [log_mul (by positivity) (by positivity)]; ring

/-- Exact evaluation of the weighted half-interval log-Gamma ratio integral:
`∫ x in 0..1, x * log (Γ ((1 + x) / 2) / Γ ((1 - x) / 2)) = -4 * log A`. -/
theorem integral_mul_log_Gamma_half_ratio :
    ∫ x in (0 : ℝ)..1, x * log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2)) =
      -4 * log glaisherKinkelinConstant := by
  let f : ℝ → ℝ := fun α ↦ log (Gamma α / Gamma (1 - α)); let g : ℝ → ℝ := fun α ↦ 1 - 2 * α
  have hf_odd : ∀ α ∈ Ioo (0 : ℝ) 1, f (1 - α) = -f α := fun _ _ ↦ by
    dsimp [f]; rw [sub_sub_cancel, ← inv_div, log_inv]
  have hg_L2 : MemLp (fun α : ℝ ↦ (g α : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound
      (Complex.ofRealCLM.continuous.comp (by fun_prop : Continuous g)).aestronglyMeasurable 1
      ((ae_restrict_mem measurableSet_Ioc).mono fun α ⟨hα0, hα1⟩ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; dsimp [g]
        exact abs_le.mpr ⟨by linarith, by linarith⟩)
  have hg_coeff (p : ℕ) :
      ∫ α in (0 : ℝ)..1, sin (2 * π * ((p : ℝ) + 1) * α) * g α = 1 / (π * ((p : ℝ) + 1)) := by
    set ω : ℝ := 2 * π * ((p : ℝ) + 1); have hω : 0 < ω := by positivity
    have hω_nat : ω = 2 * π * ((p + 1 : ℕ) : ℝ) := by dsimp [ω]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun α : ℝ ↦ -(1 - 2 * α) * cos (ω * α) / ω - 2 * sin (ω * α) / ω ^ 2)
      (fun α _ ↦ (((((((hasDerivAt_id α).const_mul 2).const_sub 1).fun_neg.congr_deriv (by ring) :
            HasDerivAt (fun α : ℝ ↦ -(1 - 2 * α)) 2 α).mul
          (hasDerivAt_cos_mul ω α)).div_const ω).fun_sub
        (((hasDerivAt_sin_mul ω α).const_mul 2).div_const (ω ^ 2))).congr_deriv
        (by dsimp [g]; field_simp [hω.ne']; ring))
      ((by fun_prop : Continuous fun α : ℝ ↦ sin (ω * α) * g α).intervalIntegrable 0 1)]
    simp only [mul_one, mul_zero, hω_nat, sin_two_pi_nat, cos_two_pi_nat, sin_zero, cos_zero]
    push_cast; field_simp [pi_ne_zero]; ring
  have hinner_eq : ∫ α in (0 : ℝ)..1, f α * g α = 4 * log glaisherKinkelinConstant :=
    ((odd_real_parseval_inner memLp_log_Gamma_ratio_Ioc hg_L2 hf_odd fun _ _ ↦ by
      dsimp [g]; ring).unique ((hasSum_kummer_series.mul_left (2 / π ^ 2)).congr_fun fun p ↦ by
        rw [hg_coeff p, show ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) by push_cast; rfl,
          integral_sin_two_pi_mul_log_Gamma_ratio (Nat.succ_pos p)]
        push_cast; field_simp [pi_ne_zero])).trans (by field_simp [pi_ne_zero]; ring)
  have hchg : ∫ α in (0 : ℝ)..1, f α * g α =
      -(∫ x in (0 : ℝ)..1, x * log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2))) := by
    let h : ℝ → ℝ := fun x ↦ x * log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2))
    have hc := intervalIntegral.integral_comp_sub_mul h (a := (0 : ℝ)) (b := 1) (c := (2 : ℝ))
      (by norm_num : (2 : ℝ) ≠ 0) (1 : ℝ)
    rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num, show (1 : ℝ) - 2 * 0 = 1 by norm_num,
      smul_eq_mul] at hc
    have hint_h : IntervalIntegrable h volume (-1) 1 := by
      have hc1 := (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (integrableOn_mul_bdd integrableOn_log_Gamma_ratio_Ioc
          (by fun_prop : Continuous g).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioc).mono fun α ⟨hα0, hα1⟩ ↦
            abs_le.mpr ⟨by linarith, by linarith⟩))).neg.comp_mul_left
        (c := (1 / 2 : ℝ))).comp_sub_left (1 : ℝ)
      rw [show (1 : ℝ) - 1 / (1 / 2) = -1 by norm_num,
        show (1 : ℝ) - 0 / (1 / 2) = 1 by norm_num] at hc1
      exact hc1.symm.congr_ae (ae_of_all _ fun x ↦ by
        dsimp [f, g, h]; rw [show 1 / 2 * (1 - x) = (1 - x) / 2 by ring,
          show 1 - (1 - x) / 2 = (1 + x) / 2 by ring, ← inv_div (Gamma _), log_inv]; ring)
    have h1 : ∫ x in (-1 : ℝ)..0, h x = ∫ x in (0 : ℝ)..1, h x := by
      have hc2 := intervalIntegral.integral_comp_neg h (a := (-1 : ℝ)) (b := 0)
      simp only [neg_neg, neg_zero] at hc2; rw [← hc2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp [h]; rw [← inv_div (Gamma _), log_inv]; ring_nf
    rw [show ∫ α in (0 : ℝ)..1, f α * g α = -(∫ α in (0 : ℝ)..1, h (1 - 2 * α)) by
        rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun α _ ↦ by
          dsimp [f, g, h]; rw [show (1 + (1 - 2 * α)) / 2 = 1 - α by ring,
            show (1 - (1 - 2 * α)) / 2 = α by ring, ← inv_div, log_inv]; ring,
      hc, ← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
        (ii_sub hint_h (by norm_num) (by norm_num) le_rfl (by norm_num))
        (ii_sub hint_h (by norm_num) zero_le_one (by norm_num) le_rfl), h1]; ring
  linarith

private lemma measurable_step_half :
    Measurable fun α : ℝ ↦ if α < 1 / 2 then (1 : ℝ) else if 1 / 2 < α then -1 else 0 :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma integral_mul_step_half {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc 0 1))
    (hodd : ∀ α ∈ Ioo (0 : ℝ) 1, f (1 - α) = -f α) :
    ∫ α in (0 : ℝ)..1, f α * (if α < 1 / 2 then (1 : ℝ) else if 1 / 2 < α then -1 else 0) =
      2 * ∫ α in (0 : ℝ)..(1 / 2 : ℝ), f α := by
  let g : ℝ → ℝ := fun α ↦ if α < 1 / 2 then 1 else if 1 / 2 < α then -1 else 0
  have hfg : IntervalIntegrable (fun α : ℝ ↦ f α * g α) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_mul_bdd hf measurable_step_half.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num))).congr_ae
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have h1 : ∫ α in (0 : ℝ)..(1 / 2 : ℝ), f α * g α = ∫ α in (0 : ℝ)..(1 / 2 : ℝ), f α := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hα ↦ by
      dsimp [g]; split_ifs <;> [ring; linarith [hα.2]; linarith [hα.2]]
  have h2a : ∫ α in (1 / 2 : ℝ)..1, f α * g α = -(∫ α in (1 / 2 : ℝ)..1, f α) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ hα ↦ by
      dsimp [g]; split_ifs <;> [linarith [hα.1]; ring; linarith [hα.1]]
  have h2b : ∫ α in (1 / 2 : ℝ)..1, f α = -(∫ α in (0 : ℝ)..(1 / 2 : ℝ), f α) := by
    have hc := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_zero] at hc
    rw [← hc, ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun α hα ↦ hodd α ⟨hα.1, by linarith [hα.2]⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
    (ii_sub hfg zero_le_one (by norm_num) le_rfl (by norm_num))
    (ii_sub hfg zero_le_one (by norm_num) (by norm_num) le_rfl), h1, h2a, h2b]; ring

private lemma hasSum_odd_subseries {u : ℕ → ℝ} {S E : ℝ} (hu : HasSum u S)
    (hodd : HasSum (fun k : ℕ ↦ u (2 * k + 1)) E) :
    HasSum (fun p : ℕ ↦ (1 - (-1 : ℝ) ^ (p + 1)) * u p) (2 * (S - E)) := by
  have hs_e : Summable fun k : ℕ ↦ u (2 * k) :=
    hu.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have he : HasSum (fun k : ℕ ↦ u (2 * k)) (S - E) :=
    (show ∑' k, u (2 * k) = S - E by
      linarith [hu.unique (HasSum.even_add_odd (f := u) hs_e.hasSum hodd)]) ▸ hs_e.hasSum
  have he2 : HasSum (fun k : ℕ ↦ (1 - (-1 : ℝ) ^ (2 * k + 1)) * u (2 * k)) (2 * (S - E)) :=
    (he.mul_left 2).congr_fun fun k ↦ by rw [pow_succ, pow_mul]; norm_num
  have ho0 : HasSum (fun k : ℕ ↦ (1 - (-1 : ℝ) ^ (2 * k + 1 + 1)) * u (2 * k + 1)) 0 :=
    (hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun k ↦ by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
  have hall := HasSum.even_add_odd (f := fun p : ℕ ↦ (1 - (-1 : ℝ) ^ (p + 1)) * u p) he2 ho0
  rwa [add_zero] at hall

private lemma hasSum_odd_kummer_series :
    HasSum (fun p : ℕ ↦ (1 - (-1 : ℝ) ^ (p + 1)) *
        ((eulerMascheroniConstant + log (2 * π * ((p : ℝ) + 1))) / ((p : ℝ) + 1) ^ 2))
      (3 * (2 * π ^ 2 * log glaisherKinkelinConstant) / 2 - π ^ 2 / 12 * log 2) := by
  let u : ℕ → ℝ := fun p ↦
    (eulerMascheroniConstant + log (2 * π * ((p : ℝ) + 1))) / ((p : ℝ) + 1) ^ 2
  have hz2 : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at h
    exact h.congr_fun fun _ ↦ by push_cast; rfl
  have hodd : HasSum (fun k : ℕ ↦ u (2 * k + 1))
      (1 / 4 * (2 * π ^ 2 * log glaisherKinkelinConstant) + log 2 / 4 * (π ^ 2 / 6)) :=
    ((hasSum_kummer_series.mul_left (1 / 4 : ℝ)).add (hz2.mul_left (log 2 / 4))).congr_fun
      fun k ↦ by
        dsimp [u]; push_cast
        rw [show 2 * π * (2 * (k : ℝ) + 1 + 1) = 2 * (2 * π * ((k : ℝ) + 1)) by ring,
          log_mul (by norm_num) (by positivity)]
        field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
  have hs := hasSum_odd_subseries hasSum_kummer_series hodd
  rw [show 2 * (2 * π ^ 2 * log glaisherKinkelinConstant -
      (1 / 4 * (2 * π ^ 2 * log glaisherKinkelinConstant) + log 2 / 4 * (π ^ 2 / 6))) =
      3 * (2 * π ^ 2 * log glaisherKinkelinConstant) / 2 - π ^ 2 / 12 * log 2 by ring] at hs
  exact hs

/-- Exact evaluation of the half-interval log-Gamma ratio integral:
`∫ x in 0..1, log (Γ ((1 + x) / 2) / Γ ((1 - x) / 2)) = log 2 / 6 - 6 * log A`. -/
theorem integral_log_Gamma_half_ratio :
    ∫ x in (0 : ℝ)..1, log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2)) =
      log 2 / 6 - 6 * log glaisherKinkelinConstant := by
  let f : ℝ → ℝ := fun α ↦ log (Gamma α / Gamma (1 - α))
  let g : ℝ → ℝ := fun α ↦ if α < 1 / 2 then 1 else if 1 / 2 < α then -1 else 0
  have hf_odd : ∀ α ∈ Ioo (0 : ℝ) 1, f (1 - α) = -f α := fun _ _ ↦ by
    dsimp [f]; rw [sub_sub_cancel, ← inv_div, log_inv]
  have hg_L2 : MemLp (fun α : ℝ ↦ (g α : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) :=
    MemLp.of_bound
      (Complex.ofRealCLM.continuous.measurable.comp measurable_step_half).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; dsimp [g]; split_ifs <;> norm_num)
  have hg_coeff (p : ℕ) :
      ∫ α in (0 : ℝ)..1, sin (2 * π * ((p : ℝ) + 1) * α) * g α =
        (1 - (-1 : ℝ) ^ (p + 1)) / (π * ((p : ℝ) + 1)) := by
    set ω : ℝ := 2 * π * ((p : ℝ) + 1); have hω : 0 < ω := by positivity
    rw [integral_mul_step_half ((by fun_prop : Continuous fun α : ℝ ↦ sin (ω * α)).integrableOn_Ioc)
        fun α _ ↦ by
          rw [show ω * (1 - α) = 2 * π * ((p + 1 : ℕ) : ℝ) - ω * α by dsimp [ω]; push_cast; ring,
            sin_sub, sin_two_pi_nat, cos_two_pi_nat]; ring,
      integral_sin_mul_eq hω.ne', mul_zero, cos_zero,
      show ω * (1 / 2) = ((p + 1 : ℕ) : ℝ) * π by dsimp [ω]; push_cast; ring, cos_nat_mul_pi]
    dsimp [ω]; field_simp [pi_ne_zero]
  have hinner_eq : ∫ α in (0 : ℝ)..1, f α * g α = 6 * log glaisherKinkelinConstant - log 2 / 6 := by
    have hmul := hasSum_odd_kummer_series.mul_left (2 / π ^ 2)
    rw [show (2 / π ^ 2) * (3 * (2 * π ^ 2 * log glaisherKinkelinConstant) / 2 -
        π ^ 2 / 12 * log 2) = 6 * log glaisherKinkelinConstant - log 2 / 6 by
      field_simp [pi_ne_zero]; ring] at hmul
    exact (odd_real_parseval_inner memLp_log_Gamma_ratio_Ioc hg_L2 hf_odd fun _ _ ↦ by
      dsimp [g]; split_ifs <;> linarith).unique (hmul.congr_fun fun p ↦ by
        rw [hg_coeff p, show ((p : ℝ) + 1) = ((p + 1 : ℕ) : ℝ) by push_cast; rfl,
          integral_sin_two_pi_mul_log_Gamma_ratio (Nat.succ_pos p)]
        push_cast; field_simp [pi_ne_zero])
  have hchg : ∫ α in (0 : ℝ)..1, f α * g α =
      -(∫ x in (0 : ℝ)..1, log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2))) := by
    have hc := intervalIntegral.integral_comp_sub_mul f (a := (0 : ℝ)) (b := 1) (c := (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) - 1 / 2 * 1 = 0 by norm_num,
      show (1 / 2 : ℝ) - 1 / 2 * 0 = 1 / 2 by norm_num, smul_eq_mul] at hc
    rw [integral_mul_step_half integrableOn_log_Gamma_ratio_Ioc hf_odd,
      show ∫ x in (0 : ℝ)..1, log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2)) =
        -(∫ x in (0 : ℝ)..1, f (1 / 2 - 1 / 2 * x)) by
        rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun x _ ↦ by
          dsimp [f]; rw [show 1 / 2 - 1 / 2 * x = (1 - x) / 2 by ring,
            show 1 - (1 - x) / 2 = (1 + x) / 2 by ring, ← inv_div, log_inv], hc]; ring
  linarith

/-- Twice the half-interval log-Gamma ratio integral:
`2 * ∫ x in 0..1, log (Γ ((1 + x) / 2) / Γ ((1 - x) / 2)) = log 2 / 3 - 12 * log A`. -/
theorem two_mul_integral_log_Gamma_half_ratio :
    2 * ∫ x in (0 : ℝ)..1, log (Gamma ((1 + x) / 2) / Gamma ((1 - x) / 2)) =
      log 2 / 3 - 12 * log glaisherKinkelinConstant := by rw [integral_log_Gamma_half_ratio]; ring

/-! ### Part 5: Even Laplace–logarithm integrals on `ℝ` -/

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (heven : ∀ x : ℝ, f (-x) = f x)
    (hint : IntegrableOn f (Ioi 0)) : ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hint_all : Integrable f := by
    have hint_neg : IntegrableOn f (Iio 0) :=
      ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        (MeasurableEquiv.neg ℝ).measurableEmbedding).mp (by
          rw [show (fun x : ℝ ↦ -x) ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp]
          exact hint.congr_fun (fun x _ ↦ (heven x).symm) measurableSet_Ioi)
    rw [← integrableOn_univ, show (univ : Set ℝ) = Ioi 0 ∪ (Ioi 0)ᶜ from (union_compl_self _).symm,
      compl_Ioi]; exact hint.union (hint_neg.congr_set_ae Iio_ae_eq_Iic.symm)
  have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f); rw [neg_zero] at hneg
  rw [← integral_add_compl measurableSet_Ioi hint_all, compl_Ioi, ← hneg,
    setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x]; ring

private lemma integral_pow_mul_exp_neg_mul_abs_mul_log_abs (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, |x| ^ k * exp (-c * |x|) * log |x| =
      2 / c ^ (k + 1) * ((∫ u in Ioi (0 : ℝ), u ^ k * exp (-u) * log u) -
        log c * ∫ u in Ioi (0 : ℝ), u ^ k * exp (-u)) := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ k * exp (-u) * log u) (Ioi 0) := by
    have hm : Measurable fun u : ℝ ↦ u ^ k * exp (-u) * log u := by fun_prop
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; refine IntegrableOn.union ?_ ?_
    · exact Integrable.mono (integrableOn_log_mul_exp_neg_Ioi.mono_set Ioc_subset_Ioi_self)
        hm.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun u ⟨hu0, hu1⟩ ↦ by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0.le k),
            abs_of_pos (exp_pos _), mul_comm |log u|, mul_assoc]
          exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu0.le hu1))
    · exact (((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 2) (by positivity)
        zero_lt_one).congr_fun (g := fun u : ℝ ↦ u ^ (k + 1) * exp (-u)) (fun _ _ ↦ by
          dsimp; rw [show (k : ℝ) + 2 - 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
            rpow_natCast, one_mul]) measurableSet_Ioi).mono_set
        (Ioi_subset_Ioi zero_le_one)).mono' hm.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu1 : 1 < u) ↦ by
          have hu0 : 0 < u := zero_lt_one.trans hu1
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu0.le k),
            abs_of_pos (exp_pos _), abs_of_nonneg (log_nonneg hu1.le)]
          exact (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hu0).trans (by linarith))
            (by positivity)).trans_eq (by rw [pow_succ]; ring))
  have h2 : IntegrableOn (fun u : ℝ ↦ u ^ k * exp (-u)) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity)
      zero_lt_one).congr_fun (fun u _ ↦ by
        dsimp; rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring, rpow_natCast, one_mul]) measurableSet_Ioi
  let ψ : ℝ → ℝ := fun u ↦ (c ^ k)⁻¹ * (u ^ k * exp (-u) * (log u - log c))
  have hpt : ∀ x ∈ Ioi (0 : ℝ), |x| ^ k * exp (-c * |x|) * log |x| = ψ (c * x) := fun x hx ↦ by
    dsimp [ψ]; rw [abs_of_pos hx, log_mul hc.ne' hx.ne', neg_mul, mul_pow]
    field_simp [hc.ne']; ring
  rw [integral_even_eq_two_mul_Ioi (fun _ ↦ by simp [abs_neg])
      (((integrableOn_Ioi_comp_mul_left_iff ψ 0 hc).mpr (by
        simpa using IntegrableOn.congr_fun ((h1.sub (h2.const_mul (log c))).const_mul (c ^ k)⁻¹)
          (fun _ _ ↦ by dsimp [ψ]; ring) measurableSet_Ioi)).congr_fun
        (fun x hx ↦ (hpt x hx).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioi hpt]
  have hchg := integral_comp_mul_left_Ioi ψ 0 hc; simp only [mul_zero, smul_eq_mul] at hchg
  rw [hchg, integral_const_mul,
    show ∫ u in Ioi (0 : ℝ), u ^ k * exp (-u) * (log u - log c) =
      (∫ u in Ioi (0 : ℝ), u ^ k * exp (-u) * log u) -
        log c * ∫ u in Ioi (0 : ℝ), u ^ k * exp (-u) by
      rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul (log c))]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring, pow_succ]
  field_simp [hc.ne']

/-- Even Laplace–logarithm integral on `ℝ`: for every `c > 0`,
`∫ x : ℝ, exp (-c * |x|) * log |x| = -2 * (γ + log c) / c`. -/
theorem integral_exp_neg_mul_abs_mul_log_abs {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, exp (-c * |x|) * log |x| = -2 * (eulerMascheroniConstant + log c) / c := by
  have h0 := integral_pow_mul_exp_neg_mul_abs_mul_log_abs 0 hc
  simp only [pow_zero, one_mul, zero_add, pow_one] at h0
  rw [h0, show ∫ u in Ioi (0 : ℝ), exp (-u) = 1 by
      simpa [Gamma_one] using (Gamma_eq_integral zero_lt_one).symm,
    show ∫ u in Ioi (0 : ℝ), exp (-u) * log u = -eulerMascheroniConstant by
      rw [eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _]; ring

/-- Even quadratic Laplace–logarithm integral on `ℝ`: for every `c > 0`,
`∫ x : ℝ, x ^ 2 * exp (-c * |x|) * log |x| = 4 * (3 / 2 - γ - log c) / c ^ 3`. -/
theorem integral_sq_mul_exp_neg_mul_abs_mul_log_abs {c : ℝ} (hc : 0 < c) :
    ∫ x : ℝ, x ^ 2 * exp (-c * |x|) * log |x| =
      4 * (3 / 2 - eulerMascheroniConstant - log c) / c ^ 3 := by
  have h2 := integral_pow_mul_exp_neg_mul_abs_mul_log_abs 2 hc; simp only [sq_abs] at h2
  have hG3 : ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-u) = 2 := by
    have h := Gamma_eq_integral (by norm_num : (0 : ℝ) < 3)
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Gamma_nat_eq_factorial] at h
    norm_num at h; rw [h]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  have hdG3 : ∫ u in Ioi (0 : ℝ), u ^ 2 * exp (-u) * log u = 3 - 2 * eulerMascheroniConstant := by
    have h := (hasDerivAt_Gamma_of_pos (by norm_num : (0 : ℝ) < 3)).deriv
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, deriv_Gamma_nat 2] at h
    simp only [Nat.factorial_two, Nat.cast_ofNat, harmonic_succ, harmonic_zero] at h; norm_num at h
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
      show u ^ 2 * exp (-u) * log u = u ^ 2 * (log u * exp (-u)) by ring, ← h]; ring
  rw [h2, hdG3, hG3]; ring
/-! ### Part 6: Concrete non-vacuity witnesses -/

/-- Non-vacuity witness for `Real.hyperbolicLogGammaIntegral_sin_eq` at `P = 2, p = 1`. -/
theorem hyperbolicLogGammaIntegral_sin_pi_div_four :
    hyperbolicLogGammaIntegral (sin (π / 4)) =
      (1 + eulerMascheroniConstant + log 4) / sin (π / 4) ^ 4 -
        4 / sin (π / 4) ^ 2 * (log (Gamma (1 / 4)) - log (Gamma (3 / 4))) := by
  have h := hyperbolicLogGammaIntegral_sin_eq (P := 2) (p := 1) le_rfl le_rfl (by decide)
  rw [show 2 * 2 - 1 = 3 by decide, Finset.sum_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton] at h
  push_cast at h
  rw [show π * 1 / (2 * 2) = π / 4 by ring, show π * 1 / 2 = π / 2 by ring,
    show π * 1 * 1 / 2 = π / 2 by ring, show π * 1 * 2 / 2 = π by ring,
    show π * 1 * 3 / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two, sin_pi,
    show (2 : ℝ) * 2 = 4 by norm_num] at h; simpa [sub_eq_add_neg] using h

/-- `Real.glaisherKinkelinConstant` is nonzero. -/
theorem glaisherKinkelinConstant_ne_zero : glaisherKinkelinConstant ≠ 0 :=
  glaisherKinkelinConstant_pos.ne'
end Real
