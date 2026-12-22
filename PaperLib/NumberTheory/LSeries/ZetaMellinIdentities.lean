/-
Copyright (c) 2026 PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import TauCeti.NumberTheory.LSeries.DirichletEulerLog

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.SumCoeff
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.Mertens.Basic
import TauCeti.NumberTheory.Mertens.CofinalCutoff
import TauCeti.NumberTheory.Mertens.EulerProductBound
import TauCeti.NumberTheory.Mertens.Rescaling
import TauCeti.NumberTheory.Mertens.ThetaTransfer
import TauCeti.NumberTheory.Mertens.Totient

/-!
# Mellin-Transform and Dirichlet-Series Identities for `riemannZeta₁`

This module collects the reusable Mellin-transform differentiation, integration-by-parts,
Dirichlet-series/Perron identities, rectangle uniqueness, and local singularity contradiction
lemmas for the completed entire zeta factor $\zeta_1(s) = 1 + (s - 1)\zeta_0(s)$ used in the
unconditional Landau-style proof of Robin's oscillation theorem under `¬ RiemannHypothesis`.

## Main Results

- `PaperLib.LSeries.hasDerivAt_integral_Ioc_mul_cpow_neg`: entireness and derivative formula for
  finite-interval Mellin integrals $\int_1^{X_1} g(t)\,t^{-s}\,dt$ of bounded measurable functions.
- `PaperLib.LSeries.hasDerivAt_integral_Ioi_bounded_mul_cpow_neg`: differentiation under the
  integral sign on $\mathrm{Re} s > 1$ for upper-tail Mellin integrals of bounded measurable
  functions.
- `PaperLib.LSeries.mul_integral_log_log_cpow_neg`: integration by parts for
  $(s - 1) \int_{X_1}^\infty (\log\log t)\,t^{-s}\,dt$.
- `PaperLib.LSeries.tendsto_sub_one_mul_mellin_of_le_div_log`: vanishing of
  $(\sigma - 1) \int_{X_1}^\infty h(t)\,t^{-\sigma}\,dt$ as $\sigma \to 1^+$ when
  $|h(t)| \le B / \log t$.
- `PaperLib.LSeries.LSeries_eulerLogCoeff_eq_mul_integral`,
  `PaperLib.LSeries.hasDerivAt_LSeries_eulerLogCoeff`, and
  `PaperLib.LSeries.integral_Ioi_psi_sub_id_mul_cpow`: Mellin-integral representations of
  $\log\zeta(s)$ and $\int_1^\infty (\psi(t) - t)\,t^{-(s+1)}\,dt$ in terms of
  $\zeta_1'(s) / \zeta_1(s)$.
- `PaperLib.LSeries.exists_eps_riemannZeta₁_ne_zero_on_rect`: zero-free open rectangle around
  $[b, 2]$ for $\zeta_1$.
- `PaperLib.LSeries.eqOn_rect_of_hasDerivAt_eq`: uniqueness of primitives on open rectangles.
- `PaperLib.LSeries.false_of_second_deriv_identity`: local power-series contradiction from a
  double-pole identity for an entire function $f$ vanishing at $\rho_0 \ne 0$.

## References

- E. C. Titchmarsh (1986), *The Theory of the Riemann Zeta-Function*, 2nd ed. (revised by
  D. R. Heath-Brown), Oxford University Press, ISBN `0-19-853369-1`, Chapter III.
- G. Tenenbaum (2015), *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed.,
  Graduate Studies in Mathematics 163, AMS, Chapter II.1, DOI `10.1090/gsm/163`.
-/

public section

open Filter Finset MeasureTheory Set Topology Complex
open scoped ArithmeticFunction.vonMangoldt ComplexOrder

namespace PaperLib.LSeries

/-- Weighted von Mangoldt partial sum `∑_{2 ≤ n ≤ ⌊x⌋} Λ(n) / (n * log n)`. -/
@[expose] noncomputable def vonMangoldtLogSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ))

/-- Logarithmic derivative `deriv riemannZeta₁ s / riemannZeta₁ s` of the entire completion
`riemannZeta₁`. -/
@[expose] noncomputable def zetaOneLogDeriv (s : ℂ) : ℂ :=
  deriv riemannZeta₁ s / riemannZeta₁ s

/-- Definitional unfolding of `PaperLib.LSeries.zetaOneLogDeriv`. -/
theorem zetaOneLogDeriv_def (s : ℂ) :
    zetaOneLogDeriv s = deriv riemannZeta₁ s / riemannZeta₁ s := rfl

theorem monotone_vonMangoldtLogSum : Monotone vonMangoldtLogSum := by
  intro x y hxy
  unfold vonMangoldtLogSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun n hn _ ↦ ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog)

theorem vonMangoldtLogSum_nonneg (x : ℝ) : 0 ≤ vonMangoldtLogSum x := by
  unfold vonMangoldtLogSum
  refine Finset.sum_nonneg fun n hn ↦ ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))

private lemma norm_ofReal_cpow_eq {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ z‖ = t ^ z.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht z

/-- Differentiation under the integral sign on a finite interval `(1, X₁]` for a bounded
measurable function `g : ℝ → ℝ`: `s ↦ ∫ t in Ioc 1 X₁, (g t : ℂ) * t ^ (-s)` is entire. -/
theorem hasDerivAt_integral_Ioc_mul_cpow_neg {X₁ M : ℝ} {g : ℝ → ℝ}
    (hX₁ : 1 ≤ X₁) (hM : 0 ≤ M)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 1 X₁)))
    (hg_bdd : ∀ t ∈ Set.Ioc 1 X₁, |g t| ≤ M) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in Set.Ioc 1 X₁, (g t : ℂ) * (t : ℂ) ^ (-z))
      (-(∫ t in Set.Ioc 1 X₁, (g t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-s))) s := by
  set μ := volume.restrict (Set.Ioc 1 X₁)
  set F : ℂ → ℝ → ℂ := fun z t ↦ (g t : ℂ) * (t : ℂ) ^ (-z)
  set F' : ℂ → ℝ → ℂ := fun z t ↦ -((g t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-z))
  set B : ℝ := M * Real.log X₁ * max 1 (X₁ ^ (1 - s.re))
  have hmeas_z : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦ by
    have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (g t : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas
    have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-z)) μ :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
        Or.inl (by simpa using (zero_lt_one.trans (Set.mem_Ioc.mp ht).1))).aestronglyMeasurable
        measurableSet_Ioc
    exact hm1.mul hm2
  have hint_s : Integrable (F s) μ := by
    have hconst : Integrable (fun _ : ℝ ↦ M * max 1 (X₁ ^ (-s.re))) μ :=
      integrableOn_const (by simp)
    refine hconst.mono' (hmeas_z s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1 : 1 < t := (Set.mem_Ioc.mp ht).1
    have htX : t ≤ X₁ := (Set.mem_Ioc.mp ht).2
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq ht0, neg_re]
    have hrpow : t ^ (-s.re) ≤ max 1 (X₁ ^ (-s.re)) := by
      by_cases hneg : 0 ≤ -s.re
      · exact (Real.rpow_le_rpow ht0.le htX hneg).trans (le_max_right _ _)
      · push Not at hneg
        exact (Real.rpow_le_one_of_one_le_of_nonpos ht1.le hneg.le).trans (le_max_left _ _)
    exact mul_le_mul (hg_bdd t ht) hrpow (Real.rpow_nonneg ht0.le _) hM
  have hmeas_F' : AEStronglyMeasurable (F' s) μ := by
    have hm1 := hmeas_z s
    have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ)) μ :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
    refine (hm1.mul hm2).neg.congr ?_
    filter_upwards with t
    simp only [Pi.neg_apply, Pi.mul_apply, F, F']
    ring
  have hint_B : Integrable (fun _ : ℝ ↦ B) μ := integrableOn_const (by simp)
  have hderiv_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball s 1) (x₀ := s) (bound := fun _ : ℝ ↦ B) (μ := μ)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    (Filter.Eventually.of_forall hmeas_z) hint_s hmeas_F'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      have ht1 : 1 < t := (Set.mem_Ioc.mp ht).1
      have htX : t ≤ X₁ := (Set.mem_Ioc.mp ht).2
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hre : s.re - 1 ≤ z.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have := (Complex.abs_re_le_norm (z - s)).trans hz.le
        rw [sub_re] at this
        linarith [(abs_le.mp this).1]
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hlog_le : Real.log t ≤ Real.log X₁ := Real.log_le_log ht0 htX
      have hrpow : t ^ (-z.re) ≤ max 1 (X₁ ^ (1 - s.re)) := by
        have h1 : t ^ (-z.re) ≤ t ^ (1 - s.re) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
        refine h1.trans ?_
        by_cases hpos : 0 ≤ 1 - s.re
        · exact (Real.rpow_le_rpow ht0.le htX hpos).trans (le_max_right _ _)
        · push Not at hpos
          exact (Real.rpow_le_one_of_one_le_of_nonpos ht1.le hpos.le).trans (le_max_left _ _)
      dsimp only [F', B]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn, norm_ofReal_cpow_eq ht0, neg_re]
      exact mul_le_mul (mul_le_mul (hg_bdd t ht) hlog_le hlog_nn hM) hrpow
        (Real.rpow_nonneg ht0.le _) (mul_nonneg hM (Real.log_nonneg hX₁)))
    hint_B
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z _
      have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioc.mp ht).1
      have hcpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-w))
          ((t : ℂ) ^ (-z) * Complex.log (t : ℂ) * (-1)) z := by
        have h1 := HasDerivAt.const_cpow (c := (t : ℂ)) (f := fun w : ℂ ↦ -w)
          (f' := -1) (x := z) (hasDerivAt_neg z) (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1
      have hmul := hcpow.const_mul (g t : ℂ)
      convert hmul using 1
      dsimp only [F']
      rw [Complex.ofReal_log ht0.le]
      ring)
  simpa [F, F', integral_neg] using hderiv_pair.2

/-- Differentiation under the integral sign on `(X₁, ∞)` for a bounded measurable `g : ℝ → ℝ`
at any `s` with `1 < s.re`. -/
theorem hasDerivAt_integral_Ioi_bounded_mul_cpow_neg {X₁ M : ℝ} {g : ℝ → ℝ}
    (hX₁ : 1 ≤ X₁) (hM : 0 ≤ M)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi X₁)))
    (hg_bdd : ∀ t ∈ Set.Ioi X₁, |g t| ≤ M) {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun z : ℂ ↦ ∫ t in Set.Ioi X₁, (g t : ℂ) * (t : ℂ) ^ (-z))
      (-(∫ t in Set.Ioi X₁, (g t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-s))) s := by
  set μ := volume.restrict (Set.Ioi X₁)
  set F : ℂ → ℝ → ℂ := fun z t ↦ (g t : ℂ) * (t : ℂ) ^ (-z)
  set F' : ℂ → ℝ → ℂ := fun z t ↦ -((g t : ℂ) * (Real.log t : ℂ) * (t : ℂ) ^ (-z))
  set δ : ℝ := (s.re - 1) / 4
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set σ₁ : ℝ := 1 + δ
  have hX₁_pos : 0 < X₁ := lt_of_lt_of_le zero_lt_one hX₁
  have hmeas_z : ∀ z : ℂ, AEStronglyMeasurable (F z) μ := fun z ↦ by
    have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (g t : ℂ)) μ :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas
    have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-z)) μ :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
        Or.inl (by
          simpa using (lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)))
      ).aestronglyMeasurable measurableSet_Ioi
    exact hm1.mul hm2
  have hint_rpow : Integrable (fun t : ℝ ↦ t ^ (-σ₁)) μ :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hX₁_pos
  have hint_s : Integrable (F s) μ := by
    refine (hint_rpow.const_mul M).mono' (hmeas_z s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq ht0, neg_re]
    exact mul_le_mul (hg_bdd t ht)
      (Real.rpow_le_rpow_of_exponent_le ht1 (by dsimp only [σ₁, δ]; linarith))
      (Real.rpow_nonneg ht0.le _) hM
  have hmeas_F' : AEStronglyMeasurable (F' s) μ := by
    have hm1 := hmeas_z s
    have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ)) μ :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).aestronglyMeasurable
    refine (hm1.mul hm2).neg.congr ?_
    filter_upwards with t
    simp only [Pi.neg_apply, Pi.mul_apply, F, F']
    ring
  have hderiv_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Metric.ball s δ) (x₀ := s) (bound := fun t : ℝ ↦ (M / δ) * t ^ (-σ₁)) (μ := μ)
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    (Filter.Eventually.of_forall hmeas_z) hint_s hmeas_F'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have ht1 : 1 ≤ t := hX₁.trans (Set.mem_Ioi.mp ht).le
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
      have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hzre : σ₁ + δ ≤ z.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have := (Complex.abs_re_le_norm (z - s)).trans hz.le
        rw [sub_re] at this
        dsimp only [σ₁, δ] at this ⊢
        linarith [(abs_le.mp this).1]
      have hlog_le : Real.log t ≤ t ^ δ / δ := by
        have h1 : δ * Real.log t ≤ Real.exp (δ * Real.log t) := by
          linarith [Real.add_one_le_exp (δ * Real.log t)]
        rw [mul_comm, ← Real.rpow_def_of_pos ht0] at h1
        exact (le_div_iff₀ hδ).mpr (by linarith)
      have hpow : t ^ (-z.re) ≤ t ^ (-δ) * t ^ (-σ₁) := by
        rw [← Real.rpow_add ht0]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have hmul_pow : (t ^ δ / δ) * (t ^ (-δ) * t ^ (-σ₁)) = δ⁻¹ * t ^ (-σ₁) := by
        have hcancel : t ^ δ * t ^ (-δ) = 1 := by
          rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
        calc (t ^ δ / δ) * (t ^ (-δ) * t ^ (-σ₁))
            = δ⁻¹ * (t ^ δ * t ^ (-δ)) * t ^ (-σ₁) := by ring
          _ = δ⁻¹ * t ^ (-σ₁) := by rw [hcancel, mul_one]
      dsimp only [F']
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hlog_nn, norm_ofReal_cpow_eq ht0, neg_re]
      calc |g t| * Real.log t * t ^ (-z.re)
          ≤ M * (t ^ δ / δ) * (t ^ (-δ) * t ^ (-σ₁)) :=
            mul_le_mul (mul_le_mul (hg_bdd t ht) hlog_le hlog_nn hM) hpow
              (Real.rpow_nonneg ht0.le _) (by positivity)
        _ = M * ((t ^ δ / δ) * (t ^ (-δ) * t ^ (-σ₁))) := by ring
        _ = M / δ * t ^ (-σ₁) := by rw [hmul_pow]; ring)
    (hint_rpow.const_mul (M / δ))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one (hX₁.trans (Set.mem_Ioi.mp ht).le)
      have hcpow : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-w))
          ((t : ℂ) ^ (-z) * Complex.log (t : ℂ) * (-1)) z := by
        have h1 := HasDerivAt.const_cpow (c := (t : ℂ)) (f := fun w : ℂ ↦ -w)
          (f' := -1) (x := z) (hasDerivAt_neg z) (Or.inl (Complex.ofReal_ne_zero.mpr ht0.ne'))
        simpa [mul_comm, mul_left_comm, mul_assoc] using h1
      have hmul := hcpow.const_mul (g t : ℂ)
      convert hmul using 1
      dsimp only [F']
      rw [Complex.ofReal_log ht0.le]
      ring)
  simpa [F, F', integral_neg] using hderiv_pair.2

/-- Integration by parts for `(s - 1) * ∫_{X₁}^∞ log(log t) * t^(-s) dt` on `1 < s.re`:
it equals `X₁^(1 - s) * log(log X₁) + ∫_{X₁}^∞ (log t)⁻¹ * t^(-s) dt`. -/
theorem mul_integral_log_log_cpow_neg {X₁ : ℝ} (hX₁ : 10 ≤ X₁) {s : ℂ} (hs : 1 < s.re) :
    (s - 1) * (∫ t in Set.Ioi X₁, (Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) =
      (X₁ : ℂ) ^ (1 - s) * (Real.log (Real.log X₁) : ℂ) +
        ∫ t in Set.Ioi X₁, (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s) := by
  have hX₁_pos : 0 < X₁ := by linarith
  have hX₁_gt_e : Real.exp 1 < X₁ := by linarith [Real.exp_one_lt_d9]
  have hlogX₁_gt1 : 1 < Real.log X₁ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hX₁_gt_e
  have h1s_ne : (1 : ℂ) - s ≠ 0 := by
    intro h0
    have := congr_arg Complex.re h0
    simp only [sub_re, one_re, zero_re] at this
    linarith
  set δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hint_ll : IntegrableOn (fun t : ℝ ↦ (Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s))
      (Set.Ioi X₁) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 + δ))) (Set.Ioi X₁) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hX₁_pos
    refine (hrpow.const_mul (1 / δ)).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log (Real.log t) : ℂ))
          (volume.restrict (Set.Ioi X₁)) :=
        (Complex.continuous_ofReal.measurable.comp
          (Real.measurable_log.comp Real.measurable_log)).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-s))
          (volume.restrict (Set.Ioi X₁)) :=
        (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
          Or.inl (by simpa using (hX₁_pos.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
          measurableSet_Ioi
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htX : X₁ < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := hX₁_pos.trans htX
      have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
      have hll_nn : 0 ≤ Real.log (Real.log t) := Real.log_nonneg hlogt.le
      have hll_le : Real.log (Real.log t) ≤ Real.log t :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogt)).trans (by linarith)
      have hlog_le : Real.log t ≤ t ^ δ / δ := by
        have h1 : δ * Real.log t ≤ Real.exp (δ * Real.log t) := by
          linarith [Real.add_one_le_exp (δ * Real.log t)]
        rw [mul_comm, ← Real.rpow_def_of_pos ht0] at h1
        exact (le_div_iff₀ hδ).mpr (by linarith)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hll_nn, norm_ofReal_cpow_eq ht0, neg_re]
      have hpow : t ^ (-s.re) = t ^ (-δ) * t ^ (-(1 + δ)) := by
        rw [← Real.rpow_add ht0]; congr 1; dsimp only [δ]; ring
      rw [hpow]
      have hcancel : (t ^ δ / δ) * (t ^ (-δ) * t ^ (-(1 + δ))) = 1 / δ * t ^ (-(1 + δ)) := by
        have hc : t ^ δ * t ^ (-δ) = 1 := by
          rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero]
        calc (t ^ δ / δ) * (t ^ (-δ) * t ^ (-(1 + δ)))
            = (1 / δ) * (t ^ δ * t ^ (-δ)) * t ^ (-(1 + δ)) := by ring
          _ = 1 / δ * t ^ (-(1 + δ)) := by rw [hc, mul_one]
      calc Real.log (Real.log t) * (t ^ (-δ) * t ^ (-(1 + δ)))
          ≤ (t ^ δ / δ) * (t ^ (-δ) * t ^ (-(1 + δ))) :=
            mul_le_mul_of_nonneg_right (hll_le.trans hlog_le) (by positivity)
        _ = 1 / δ * t ^ (-(1 + δ)) := hcancel
  have hint_inv : IntegrableOn (fun t : ℝ ↦ (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s)) (Set.Ioi X₁) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re)) (Set.Ioi X₁) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hX₁_pos
    refine hrpow.mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (Real.log t : ℂ)⁻¹)
          (volume.restrict (Set.Ioi X₁)) :=
        ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).inv).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-s))
          (volume.restrict (Set.Ioi X₁)) :=
        (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
          Or.inl (by simpa using (hX₁_pos.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
          measurableSet_Ioi
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htX : X₁ < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := hX₁_pos.trans htX
      have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
      rw [norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (zero_lt_one.trans hlogt).le, norm_ofReal_cpow_eq ht0, neg_re]
      have hinv1 : (Real.log t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlogt.le
      calc (Real.log t)⁻¹ * t ^ (-s.re) ≤ 1 * t ^ (-s.re) :=
            mul_le_mul_of_nonneg_right hinv1 (Real.rpow_nonneg ht0.le _)
        _ = t ^ (-s.re) := one_mul _
  set G : ℝ → ℂ := fun t ↦ -(Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (1 - s)
  have hint_comb : IntegrableOn (fun t : ℝ ↦
      (s - 1) * ((Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) -
        (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s)) (Set.Ioi X₁) :=
    (hint_ll.const_mul (s - 1)).sub hint_inv
  have hFTC : ∀ T : ℝ, X₁ ≤ T →
      (∫ t in X₁..T, ((s - 1) * ((Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) -
          (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s))) = G T - G X₁ := by
    intro T hT
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · rw [Set.uIcc_of_le hT] at ht
      have ht0 : 0 < t := hX₁_pos.trans_le ht.1
      have hlogt : 1 < Real.log t := hlogX₁_gt1.trans_le (Real.log_le_log hX₁_pos ht.1)
      have hlogt_pos : 0 < Real.log t := zero_lt_one.trans hlogt
      have hd1 : HasDerivAt (fun u : ℝ ↦ -(Real.log (Real.log u) : ℂ))
          (-(((Real.log t)⁻¹ * t⁻¹ : ℝ) : ℂ)) t := by
        have hreal : HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) ((Real.log t)⁻¹ * t⁻¹) t := by
          have := (Real.hasDerivAt_log hlogt_pos.ne').comp t (Real.hasDerivAt_log ht0.ne')
          simpa [Function.comp_def, div_eq_mul_inv] using this
        exact hreal.ofReal_comp.neg
      have hd2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ (1 - s))
          ((1 - s) * (t : ℂ) ^ (-s)) t := by
        have h := hasDerivAt_ofReal_cpow_const ht0.ne' h1s_ne
        simpa [sub_sub_cancel_left] using h
      have hprod := hd1.mul hd2
      convert hprod using 1
      have ht_pow : (t : ℂ) ^ (1 - s) = (t : ℂ) * (t : ℂ) ^ (-s) := by
        have := Complex.cpow_add 1 (-s) (Complex.ofReal_ne_zero.mpr ht0.ne')
        simpa [sub_eq_add_neg] using this
      rw [ht_pow]
      push_cast
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      field_simp [htne]
      ring
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        (hint_comb.mono_set Set.Ioc_subset_Ioi_self)
  have hlim_int : Tendsto (fun T : ℝ ↦
      ∫ t in X₁..T, ((s - 1) * ((Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) -
        (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s))) atTop
      (𝓝 (∫ t in Set.Ioi X₁, ((s - 1) * ((Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) -
        (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s)))) :=
    intervalIntegral_tendsto_integral_Ioi X₁ hint_comb tendsto_id
  have hlim_G : Tendsto (fun T : ℝ ↦ G T - G X₁) atTop (𝓝 (0 - G X₁)) := by
    refine Tendsto.sub_const ?_ (G X₁)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_rpow_neg_atTop hδ).const_mul (1 / δ))
    filter_upwards [eventually_gt_atTop X₁] with T hT
    have hT0 : 0 < T := hX₁_pos.trans hT
    have hlogT : 1 < Real.log T := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos hT)
    have hll_le : Real.log (Real.log T) ≤ T ^ δ / δ := by
      have h1 : Real.log (Real.log T) ≤ Real.log T :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogT)).trans (by linarith)
      have h2 : δ * Real.log T ≤ Real.exp (δ * Real.log T) := by
        linarith [Real.add_one_le_exp (δ * Real.log T)]
      rw [mul_comm, ← Real.rpow_def_of_pos hT0] at h2
      exact h1.trans ((le_div_iff₀ hδ).mpr (by linarith))
    dsimp only [G]
    rw [norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg hlogT.le), norm_ofReal_cpow_eq hT0, sub_re, one_re]
    have hpow : T ^ δ * T ^ (1 - s.re) = T ^ (-δ) := by
      rw [← Real.rpow_add hT0]; congr 1; dsimp only [δ]; ring
    calc Real.log (Real.log T) * T ^ (1 - s.re)
        ≤ (T ^ δ / δ) * T ^ (1 - s.re) :=
          mul_le_mul_of_nonneg_right hll_le (Real.rpow_nonneg hT0.le _)
      _ = (1 / δ) * (T ^ δ * T ^ (1 - s.re)) := by ring
      _ = (1 / δ) * T ^ (-δ) := by rw [hpow]
      _ = δ⁻¹ * T ^ (-δ) := by rw [one_div]
  have heq : (∫ t in Set.Ioi X₁, ((s - 1) * ((Real.log (Real.log t) : ℂ) * (t : ℂ) ^ (-s)) -
      (Real.log t : ℂ)⁻¹ * (t : ℂ) ^ (-s))) = 0 - G X₁ :=
    tendsto_nhds_unique hlim_int (hlim_G.congr' (by
      filter_upwards [eventually_ge_atTop X₁] with T hT
      exact (hFTC T hT).symm))
  rw [integral_sub (hint_ll.const_mul (s - 1)) hint_inv, integral_const_mul] at heq
  dsimp only [G] at heq
  linear_combination heq

/-- If `|h t| ≤ B / log t` on `(X₁, ∞)` with `X₁ ≥ 10`, then
`(σ - 1) * ∫_{X₁}^∞ h(t) t^(-σ) dt → 0` as `σ → 1⁺`. -/
theorem tendsto_sub_one_mul_mellin_of_le_div_log {X₁ B : ℝ} {h : ℝ → ℝ}
    (hX₁ : 10 ≤ X₁) (hB : 0 < B)
    (hmeas : AEStronglyMeasurable h (volume.restrict (Set.Ioi X₁)))
    (hbdd : ∀ t : ℝ, X₁ ≤ t → |h t| ≤ B / Real.log t) :
    Tendsto (fun σ : ℝ ↦ ((σ : ℂ) - 1) *
        ∫ t in Set.Ioi X₁, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 0) := by
  have hX₁_pos : 0 < X₁ := by linarith
  have hX₁_gt_e : Real.exp 1 < X₁ := by linarith [Real.exp_one_lt_d9]
  have hlogX₁_gt1 : 1 < Real.log X₁ := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hX₁_gt_e
  rw [Metric.tendsto_nhds]
  intro ε hε
  set T : ℝ := max X₁ (Real.exp (2 * B / ε))
  have hXT : X₁ ≤ T := le_max_left _ _
  have hT_pos : 0 < T := hX₁_pos.trans_le hXT
  have hlogT_ge : 2 * B / ε ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right X₁ _)
  set η : ℝ := ε / (2 * (B * (T - X₁) + 1))
  have hη : 0 < η := by
    have : 0 ≤ B * (T - X₁) := mul_nonneg hB.le (by linarith)
    positivity
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + η by linarith)] with σ hσ
  rcases hσ with ⟨hσ1, hση⟩
  rw [dist_zero_right, norm_mul]
  have hσsub : ‖(σ : ℂ) - 1‖ = σ - 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [hσsub]
  have hint_all : IntegrableOn (fun t : ℝ ↦ (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))) (Set.Ioi X₁) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-σ)) (Set.Ioi X₁) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hX₁_pos
    refine (hrpow.const_mul B).mono' ?_ ?_
    · have hm1 := Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas
      have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-(σ : ℂ)))
          (volume.restrict (Set.Ioi X₁)) :=
        (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
          Or.inl (by simpa using (hX₁_pos.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
          measurableSet_Ioi
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htX : X₁ < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := hX₁_pos.trans htX
      have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq ht0, neg_re, ofReal_re]
      exact mul_le_mul_of_nonneg_right ((hbdd t htX.le).trans (div_le_self hB.le hlogt.le))
        (Real.rpow_nonneg ht0.le _)
  have hunion : Set.Ioi X₁ = Set.Ioc X₁ T ∪ Set.Ioi T := (Set.Ioc_union_Ioi_eq_Ioi hXT).symm
  have hdisj : Disjoint (Set.Ioc X₁ T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
  have hint_1 : IntegrableOn (fun t : ℝ ↦ (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))) (Set.Ioc X₁ T) :=
    hint_all.mono_set Set.Ioc_subset_Ioi_self
  have hint_2 : IntegrableOn (fun t : ℝ ↦ (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))) (Set.Ioi T) :=
    hint_all.mono_set (Set.Ioi_subset_Ioi hXT)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_1 hint_2]
  have hnorm1 : ‖∫ t in Set.Ioc X₁ T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))‖ ≤ B * (T - X₁) := by
    calc ‖∫ t in Set.Ioc X₁ T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))‖
        ≤ ∫ t in Set.Ioc X₁ T, ‖(h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Set.Ioc X₁ T, B := by
          refine setIntegral_mono_on hint_1.norm (integrableOn_const (by simp)) measurableSet_Ioc
            fun t ht ↦ ?_
          have htX : X₁ < t := ht.1
          have ht0 : 0 < t := hX₁_pos.trans htX
          have hlogt : 1 < Real.log t := hlogX₁_gt1.trans (Real.log_lt_log hX₁_pos htX)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq ht0, neg_re,
            ofReal_re]
          calc |h t| * t ^ (-σ) ≤ B * 1 :=
                mul_le_mul ((hbdd t htX.le).trans (div_le_self hB.le hlogt.le))
                  (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
                  (Real.rpow_nonneg ht0.le _) hB.le
            _ = B := mul_one B
      _ = B * (T - X₁) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hXT, mul_comm]
  have hnorm2 : ‖∫ t in Set.Ioi T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))‖ ≤
      (ε / 2) / (σ - 1) := by
    have hrpow_T : IntegrableOn (fun t : ℝ ↦ (ε / 2) * t ^ (-σ)) (Set.Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hT_pos).const_mul (ε / 2)
    calc ‖∫ t in Set.Ioi T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))‖
        ≤ ∫ t in Set.Ioi T, ‖(h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi T, (ε / 2) * t ^ (-σ) := by
          refine setIntegral_mono_on hint_2.norm hrpow_T measurableSet_Ioi fun t ht ↦ ?_
          have htT : T < t := Set.mem_Ioi.mp ht
          have ht0 : 0 < t := hT_pos.trans htT
          have hlogt : 2 * B / ε ≤ Real.log t :=
            hlogT_ge.trans (Real.log_le_log hT_pos htT.le)
          have hlogt_pos : 0 < Real.log t := lt_of_lt_of_le (by positivity) hlogt
          have hht : |h t| ≤ ε / 2 := (hbdd t (hXT.trans htT.le)).trans (by
            rw [div_le_iff₀ hlogt_pos]
            have := (div_le_iff₀ hε).mp hlogt
            linarith)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ofReal_cpow_eq ht0, neg_re,
            ofReal_re]
          exact mul_le_mul_of_nonneg_right hht (Real.rpow_nonneg ht0.le _)
      _ = (ε / 2) * (T ^ (1 - σ) / (σ - 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hT_pos]
          congr 1
          have hsub : -σ + 1 = -(σ - 1) := by ring
          have hsub2 : 1 - σ = -(σ - 1) := by ring
          rw [hsub, hsub2, div_neg, neg_div, neg_neg]
      _ ≤ (ε / 2) / (σ - 1) := by
          have hTpow : T ^ (1 - σ) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          have := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hTpow (by linarith : 0 ≤ σ - 1))
            (by positivity : 0 ≤ ε / 2)
          simpa [div_eq_mul_inv, mul_assoc] using this
  have htri := norm_add_le
    (∫ t in Set.Ioc X₁ T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ)))
    (∫ t in Set.Ioi T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ)))
  have h1 : (σ - 1) * (B * (T - X₁)) < ε / 2 := by
    have hlt : σ - 1 < η := by linarith
    have hnn : 0 ≤ B * (T - X₁) := mul_nonneg hB.le (by linarith)
    calc (σ - 1) * (B * (T - X₁))
        < η * (B * (T - X₁) + 1) := by nlinarith
      _ = ε / 2 := by
          dsimp only [η]
          field_simp [show 0 < B * (T - X₁) + 1 by linarith]
  have h2 : (σ - 1) * ((ε / 2) / (σ - 1)) = ε / 2 := mul_div_cancel₀ _ (by linarith)
  calc (σ - 1) * ‖(∫ t in Set.Ioc X₁ T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))) +
        ∫ t in Set.Ioi T, (h t : ℂ) * (t : ℂ) ^ (-(σ : ℂ))‖
      ≤ (σ - 1) * (B * (T - X₁) + (ε / 2) / (σ - 1)) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add hnorm1 hnorm2)) (by linarith)
    _ < ε := by nlinarith

/-- On `1 < s.re`, the logarithmic derivative of `riemannZeta` equals
`-(s - 1)⁻¹ + zetaOneLogDeriv s`. -/
theorem deriv_riemannZeta_div_eq {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s / riemannZeta s = -(s - 1)⁻¹ + zetaOneLogDeriv s := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hz_eq := riemannZeta_eq_inv_sub_mul hs1
  have hz1_ne : riemannZeta₁ s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hz_eq
    exact hz_ne hz_eq
  rw [deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hs1, hz_eq, zetaOneLogDeriv]
  field_simp [hsub, hz1_ne]

/-- Integrability of `vonMangoldtLogSum t * t ^ (-s)` on `(1, ∞)` for `1 < s.re`. -/
theorem integrableOn_vonMangoldtLogSum_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s)) (Set.Ioi 1) := by
  obtain ⟨CM, hCM⟩ :=
    TauCeti.exists_abs_sum_Icc_vonMangoldt_div_mul_log_sub_log_log_sub_le
  set δ : ℝ := (s.re - 1) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set K : ℝ := |CM| + |Real.eulerMascheroniConstant| + 1 / δ + 10
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(1 + δ)) (by linarith) zero_lt_one).const_mul
    K).mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp
      monotone_vonMangoldtLogSum.measurable).aestronglyMeasurable).mul
      ((Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
        Or.inl (by simpa using (zero_lt_one.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
        measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (vonMangoldtLogSum_nonneg t),
      norm_ofReal_cpow_eq ht0, neg_re]
    have hvm_le : vonMangoldtLogSum t ≤ K * t ^ δ := by
      by_cases ht3 : t < 3
      · have hfl : ⌊t⌋₊ ≤ 2 :=
          Nat.lt_succ_iff.mp ((Nat.floor_lt ht0.le).mpr (by push_cast; linarith))
        have hsub : Finset.Icc 2 ⌊t⌋₊ ⊆ {2} := fun k hk ↦ by
          simp only [Finset.mem_Icc, Finset.mem_singleton] at hk ⊢; omega
        have h2 : vonMangoldtLogSum t ≤ Λ 2 / ((2 : ℝ) * Real.log 2) := by
          unfold vonMangoldtLogSum
          calc ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, Λ n / ((n : ℝ) * Real.log (n : ℝ))
              ≤ ∑ n ∈ ({2} : Finset ℕ), Λ n / ((n : ℝ) * Real.log (n : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ by
                  simp only [Finset.mem_singleton] at hn; subst hn
                  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
                    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
            _ = Λ 2 / ((2 : ℝ) * Real.log 2) := by simp
        have h2val : Λ 2 / ((2 : ℝ) * Real.log 2) = 1 / 2 := by
          rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          push_cast
          field_simp [hlog2]
        have htd : (1 : ℝ) ≤ t ^ δ := Real.one_le_rpow ht1.le hδ.le
        have hK1 : (1 : ℝ) ≤ K := by
          dsimp only [K]
          have : 0 ≤ |CM| + |Real.eulerMascheroniConstant| + 1 / δ := by positivity
          linarith
        linarith [mul_le_mul_of_nonneg_left htd (by linarith : 0 ≤ K)]
      · push Not at ht3
        have hlogt : 1 < Real.log t := by
          have : Real.exp 1 < t := by linarith [Real.exp_one_lt_d9]
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
        have hM := (abs_le.mp (hCM t (by linarith))).2
        have hll_le : Real.log (Real.log t) ≤ t ^ δ / δ := by
          have h1 : Real.log (Real.log t) ≤ Real.log t :=
            (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogt)).trans (by linarith)
          have h2 : δ * Real.log t ≤ Real.exp (δ * Real.log t) := by
            linarith [Real.add_one_le_exp (δ * Real.log t)]
          rw [mul_comm, ← Real.rpow_def_of_pos ht0] at h2
          exact h1.trans ((le_div_iff₀ hδ).mpr (by linarith))
        have hCM_le : CM / Real.log t ≤ |CM| :=
          (div_le_div_of_nonneg_right (le_abs_self CM) (zero_lt_one.trans hlogt).le).trans
            (div_le_self (abs_nonneg CM) hlogt.le)
        have htd : (1 : ℝ) ≤ t ^ δ := Real.one_le_rpow ht1.le hδ.le
        have hvm0 : vonMangoldtLogSum t ≤
            |CM| + |Real.eulerMascheroniConstant| + (1 / δ) * t ^ δ := by
          have : t ^ δ / δ = (1 / δ) * t ^ δ := by ring
          unfold vonMangoldtLogSum
          linarith [le_abs_self Real.eulerMascheroniConstant]
        have h1 : (|CM| + |Real.eulerMascheroniConstant|) * 1 ≤
            (|CM| + |Real.eulerMascheroniConstant|) * t ^ δ :=
          mul_le_mul_of_nonneg_left htd (by positivity)
        dsimp only [K]
        nlinarith
    have hpow : t ^ δ * t ^ (-s.re) = t ^ (-(1 + δ)) := by
      rw [← Real.rpow_add ht0]; congr 1; dsimp only [δ]; ring
    calc vonMangoldtLogSum t * t ^ (-s.re)
        ≤ (K * t ^ δ) * t ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hvm_le (Real.rpow_nonneg ht0.le _)
      _ = K * (t ^ δ * t ^ (-s.re)) := by ring
      _ = K * t ^ (-(1 + δ)) := by rw [hpow]

/-- The Dirichlet series `LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff` equals
`(s - 1) * ∫ t in Ioi 1, vonMangoldtLogSum t * t ^ (-s)` for `1 < s.re`. -/
theorem LSeries_eulerLogCoeff_eq_mul_integral {s : ℂ} (hs : 1 < s.re) :
    LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s =
      (s - 1) * ∫ t in Set.Ioi (1 : ℝ), (vonMangoldtLogSum t : ℂ) * (t : ℂ) ^ (-s) := by
  set f : ℕ → ℝ := fun n ↦ Λ n / ((n : ℝ) * Real.log (n : ℝ))
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    dsimp only [f]
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))))
  set r : ℝ := min ((s.re - 1) / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
  have hr_lt : r < (s - 1).re := by
    rw [sub_re, one_re]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ r := by
    obtain ⟨CM, hCM⟩ :=
      TauCeti.exists_abs_sum_Icc_vonMangoldt_div_mul_log_sub_log_log_sub_le
    refine Asymptotics.IsBigO.of_bound (|CM| + |Real.eulerMascheroniConstant| + 1 / r + 1) ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hsum_eq : ∑ k ∈ Finset.Icc 1 n, f k = vonMangoldtLogSum (n : ℝ) := by
      unfold vonMangoldtLogSum
      rw [Nat.floor_natCast, ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n),
        Finset.sum_insert (by simp)]
      simp [f]
    rw [hsum_eq, Real.norm_of_nonneg (vonMangoldtLogSum_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)]
    have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
      have : Real.exp 1 < (n : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
    have hM := hCM (n : ℝ) (by linarith)
    rw [Nat.floor_natCast] at hM
    have hll_le : Real.log (Real.log (n : ℝ)) ≤ (n : ℝ) ^ r / r := by
      have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans hlogn_gt1)).trans (by linarith)
      have h2 : r * Real.log (n : ℝ) ≤ Real.exp (r * Real.log (n : ℝ)) := by
        linarith [Real.add_one_le_exp (r * Real.log (n : ℝ))]
      rw [mul_comm, ← Real.rpow_def_of_pos hn_pos] at h2
      exact h1.trans ((le_div_iff₀ hr_pos).mpr (by linarith))
    have hnr_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ r := Real.one_le_rpow (by linarith) hr_pos.le
    have hupper := (abs_le.mp hM).2
    have hCM_le : CM / Real.log (n : ℝ) ≤ |CM| :=
      (div_le_div_of_nonneg_right (le_abs_self CM) (zero_lt_one.trans hlogn_gt1).le).trans
        (div_le_self (abs_nonneg CM) hlogn_gt1.le)
    have hgamma_le : Real.eulerMascheroniConstant ≤ |Real.eulerMascheroniConstant| :=
      le_abs_self _
    have hvm : vonMangoldtLogSum (n : ℝ) ≤
        |CM| + |Real.eulerMascheroniConstant| + (n : ℝ) ^ r / r := by
      unfold vonMangoldtLogSum
      rw [Nat.floor_natCast]
      linarith
    have h1 : (|CM| + |Real.eulerMascheroniConstant|) * 1 ≤
        (|CM| + |Real.eulerMascheroniConstant|) * (n : ℝ) ^ r :=
      mul_le_mul_of_nonneg_left hnr_ge1 (by positivity)
    have h2 : (n : ℝ) ^ r / r = (1 / r) * (n : ℝ) ^ r := by ring
    nlinarith
  have hLS := LSeries_eq_mul_integral_of_nonneg f hr_pos.le hr_lt hO hf_nn
  have hLHS : LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff s =
      LSeries (fun n : ℕ ↦ (f n : ℂ)) (s - 1) := by
    unfold LSeries
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [LSeries.term, f]
    simp only [LSeries.term_of_ne_zero hn0, DirichletCharacter.eulerLogCoeff_apply,
      f, MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
    have hcpow : (n : ℂ) ^ (s - 1) * (n : ℂ) = (n : ℂ) ^ s := by
      have := Complex.cpow_add (s - 1) 1 (Nat.cast_ne_zero.mpr hn0)
      simpa [sub_add_cancel] using this.symm
    push_cast
    rw [← hcpow]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hpow_ne : (n : ℂ) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn_ne)
    field_simp [hn_ne, hpow_ne]
  rw [hLHS, hLS]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using (Set.mem_Ioi.mp ht).le)
  have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (f k : ℂ)) = (vonMangoldtLogSum t : ℂ) := by
    unfold vonMangoldtLogSum
    rw [← Finset.insert_Icc_add_one_left_eq_Icc ht1, Finset.sum_insert (by simp)]
    simp [f]
  rw [hsum, sub_add_cancel]

/-- Derivative of `LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff` on `1 < s.re`:
it equals `-(s - 1)⁻¹ + zetaOneLogDeriv s`. -/
theorem hasDerivAt_LSeries_eulerLogCoeff {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff)
      (-(s - 1)⁻¹ + zetaOneLogDeriv s) s := by
  set L : ℂ → ℂ := LSeries (1 : DirichletCharacter ℂ 1).eulerLogCoeff
  have hLdiff : DifferentiableAt ℂ L s :=
    (DirichletCharacter.differentiableOn_LSeries_eulerLogCoeff (χ := (1 : DirichletCharacter ℂ 1))
      ).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hexp_eq : (fun z : ℂ ↦ Complex.exp (L z)) =ᶠ[𝓝 s] riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    simpa [L, DirichletCharacter.LFunction_modOne_eq] using
      DirichletCharacter.exp_LSeries_eulerLogCoeff (χ := (1 : DirichletCharacter ℂ 1)) hz
  have hd_lhs : HasDerivAt (fun z : ℂ ↦ Complex.exp (L z)) (Complex.exp (L s) * deriv L s) s := by
    simpa [mul_comm] using hLdiff.hasDerivAt.cexp
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hd_rhs : HasDerivAt riemannZeta (deriv riemannZeta s) s :=
    (differentiableAt_riemannZeta hs1).hasDerivAt
  have hderiv_eq : Complex.exp (L s) * deriv L s = deriv riemannZeta s :=
    (hd_lhs.congr_of_eventuallyEq hexp_eq.symm).unique hd_rhs
  have hexp_s : Complex.exp (L s) = riemannZeta s := hexp_eq.self_of_nhds
  rw [hexp_s] at hderiv_eq
  have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hL' : deriv L s = -(s - 1)⁻¹ + zetaOneLogDeriv s := by
    rw [← deriv_riemannZeta_div_eq hs, ← hderiv_eq, mul_div_cancel_left₀ _ hz_ne]
  rw [← hL']
  exact hLdiff.hasDerivAt

/-- On `1 < s.re`, the integral `∫ t in Ioi 1, (ψ(t) - t) * t^(-(s + 1)) dt` equals
`-(s⁻¹ * zetaOneLogDeriv s + s⁻¹)`. -/
theorem integral_Ioi_psi_sub_id_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      -(s⁻¹ * zetaOneLogDeriv s + s⁻¹) := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hsum_psi : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, Λ k = Chebyshev.psi (n : ℝ) := fun n ↦ by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast,
      ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le n), Finset.sum_insert (by simp)]
    simp
  have hO_psi : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [hsum_psi n, Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Real.rpow_one,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hLpsi := LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) zero_le_one hs hO_psi
    (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hpsi_int : (∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      (s - 1)⁻¹ * s⁻¹ - s⁻¹ * zetaOneLogDeriv s := by
    have hcongr : (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (Λ k : ℂ)) *
        (t : ℂ) ^ (-(s + 1))) =
        ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Chebyshev.psi_eq_sum_Icc, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
        Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
      push_cast
      rfl
    rw [hcongr] at hLpsi
    have hLval : LSeries (fun n ↦ (Λ n : ℂ)) s = (s - 1)⁻¹ - zetaOneLogDeriv s := by
      have h1 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
      rw [neg_div, deriv_riemannZeta_div_eq hs] at h1
      exact h1.trans (by ring)
    rw [hLval] at hLpsi
    have := congr_arg (s⁻¹ * ·) hLpsi
    simp only [inv_mul_cancel_left₀ hs0] at this
    rw [← this]
    ring
  have hid_int : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) = (s - 1)⁻¹ := by
    have hcongr : (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
      have := Complex.cpow_add 1 (-(s + 1)) (Complex.ofReal_ne_zero.mpr ht0.ne')
      simpa [show (1 : ℂ) + -(s + 1) = -s by ring] using this.symm
    rw [hcongr, integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one, Complex.ofReal_one,
      Complex.one_cpow]
    have hsub : -s + 1 = -(s - 1) := by ring
    rw [hsub, div_neg, neg_div, neg_neg, one_div]
  have hint_psi : IntegrableOn (fun t : ℝ ↦ (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) := by
    have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine (hrpow.const_mul (Real.log 4 + 4)).mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ (Chebyshev.psi t : ℂ))
          (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.measurable.comp
          Chebyshev.psi_mono.measurable).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
          (volume.restrict (Set.Ioi 1)) :=
        (Complex.continuous_ofReal.continuousOn.cpow_const fun t ht ↦
          Or.inl (by simpa using (zero_lt_one.trans (Set.mem_Ioi.mp ht)))).aestronglyMeasurable
          measurableSet_Ioi
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Chebyshev.psi_nonneg t),
        norm_ofReal_cpow_eq ht0, neg_re, add_re, one_re]
      have hpow : t * t ^ (-(s.re + 1)) = t ^ (-s.re) := by
        have := Real.rpow_add ht0 1 (-(s.re + 1))
        simpa [show (1 : ℝ) + -(s.re + 1) = -s.re by ring] using this.symm
      calc Chebyshev.psi t * t ^ (-(s.re + 1))
          ≤ ((Real.log 4 + 4) * t) * t ^ (-(s.re + 1)) :=
            mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht0.le)
              (Real.rpow_nonneg ht0.le _)
        _ = (Real.log 4 + 4) * (t * t ^ (-(s.re + 1))) := by ring
        _ = (Real.log 4 + 4) * t ^ (-s.re) := by rw [hpow]
  have hint_id : IntegrableOn (fun t : ℝ ↦ (t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
    have h := integrableOn_Ioi_cpow_of_lt (a := -s) (by simpa using hs) zero_lt_one
    refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := zero_lt_one.trans (Set.mem_Ioi.mp ht)
    have := Complex.cpow_add 1 (-(s + 1)) (Complex.ofReal_ne_zero.mpr ht0.ne')
    simpa [show (1 : ℂ) + -(s + 1) = -s by ring] using this
  have hsub_eq : (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) *
      (t : ℂ) ^ (-(s + 1))) =
      (∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (-(s + 1))) -
        ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    rw [← integral_sub hint_psi hint_id]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    push_cast
    ring
  rw [hsub_eq, hpsi_int, hid_int]
  have hsub_ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs0, hsub_ne]
  ring

/-- `riemannZeta₁ (σ : ℂ) ≠ 0` for every real `σ > 0`. -/
theorem riemannZeta₁_ofReal_ne_zero {σ : ℝ} (hσ : 0 < σ) :
    riemannZeta₁ (σ : ℂ) ≠ 0 := by
  rcases lt_trichotomy σ 1 with hlt | rfl | hgt
  · have hζ_ne : riemannZeta (σ : ℂ) ≠ 0 := (TauCeti.riemannZeta_lt_zero hσ hlt).ne
    have hσ1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hlt.ne
    rw [riemannZeta_eq_inv_sub_mul hσ1] at hζ_ne
    exact right_ne_zero_of_mul hζ_ne
  · simp
  · have hζ_ne : riemannZeta (σ : ℂ) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simpa using hgt.le)
    have hσ1 : (σ : ℂ) ≠ 1 := by exact_mod_cast hgt.ne'
    rw [riemannZeta_eq_inv_sub_mul hσ1] at hζ_ne
    exact right_ne_zero_of_mul hζ_ne

/-- Compactness of `[b, 2]`: for any `b > 0`, there exists `ε > 0` such that `riemannZeta₁`
has no zeros on `{s | b < s.re ∧ s.re < 2 ∧ |s.im| < ε}`. -/
theorem exists_eps_riemannZeta₁_ne_zero_on_rect {b : ℝ} (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℂ, b < s.re → s.re < 2 → |s.im| < ε → riemannZeta₁ s ≠ 0 := by
  set K : Set ℂ := Complex.ofReal '' Set.Icc b 2
  have hK_cpt : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  set U : Set ℂ := {s : ℂ | riemannZeta₁ s ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage differentiable_riemannZeta₁.continuous
  have hKU : K ⊆ U := by
    rintro _ ⟨σ, ⟨hσb, _⟩, rfl⟩
    exact riemannZeta₁_ofReal_ne_zero (hb.trans_le hσb)
  obtain ⟨r, hr, hball⟩ := hK_cpt.exists_thickening_subset_open hU_open hKU
  refine ⟨r, hr, fun s hbs hs2 him ↦ ?_⟩
  apply hball
  rw [Metric.mem_thickening_iff]
  refine ⟨(s.re : ℂ), ⟨s.re, ⟨hbs.le, hs2.le⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : s - (s.re : ℂ) = (s.im : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hsub, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact him

/-- If two functions on an open axis-aligned rectangle `R` have the same derivative on `R` and
agree at `z₀ ∈ R`, then they agree throughout `R`. -/
theorem eqOn_rect_of_hasDerivAt_eq {a b c d : ℝ} {f g f' : ℂ → ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d})
    (h0 : f z₀ = g z₀)
    (hf : ∀ z ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}, HasDerivAt f (f' z) z)
    (hg : ∀ z ∈ {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}, HasDerivAt g (f' z) z) :
    Set.EqOn f g {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d} := by
  set R : Set ℂ := {z : ℂ | a < z.re ∧ z.re < b ∧ c < z.im ∧ z.im < d}
  have hR_open : IsOpen R :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  have hR_conv : Convex ℝ R := by
    intro x hx y hy u v hu hv huv
    rcases hx with ⟨hxa, hxb, hxc, hxd⟩
    rcases hy with ⟨hya, hyb, hyc, hyd⟩
    simp only [R, Set.mem_ofPred, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_im, mul_im, add_zero]
    rcases hu.eq_or_lt with rfl | hu'
    · have hv1 : v = 1 := by linarith
      subst hv1
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have ha : u * a + v * a = a := by rw [← add_mul, huv, one_mul]
      have hb : u * b + v * b = b := by rw [← add_mul, huv, one_mul]
      have hc : u * c + v * c = c := by rw [← add_mul, huv, one_mul]
      have hd : u * d + v * d = d := by rw [← add_mul, huv, one_mul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hdiffC : DifferentiableOn ℂ (fun z ↦ f z - g z) R := fun z hz ↦
    ((hf z hz).sub (hg z hz)).differentiableAt.differentiableWithinAt
  have hdiffR : DifferentiableOn ℝ (fun z ↦ f z - g z) R := hdiffC.restrictScalars ℝ
  have hzero : ∀ z ∈ R, fderivWithin ℝ (fun w ↦ f w - g w) R z = 0 := fun z hz ↦ by
    have hd : HasDerivAt (fun w ↦ f w - g w) 0 z := by
      have hsub := HasDerivAt.fun_sub (hf z hz) (hg z hz)
      simpa using hsub
    have hfR : HasFDerivAt (fun w ↦ f w - g w) (0 : ℂ →L[ℝ] ℂ) z := by
      have := hd.hasFDerivAt.restrictScalars ℝ
      simpa using this
    rw [fderivWithin_of_isOpen hR_open hz, hfR.fderiv]
  intro z hz
  have hconst := hR_conv.is_const_of_fderivWithin_eq_zero hdiffR hzero hz hz₀
  exact sub_eq_zero.mp (hconst.trans (sub_eq_zero.mpr h0))

/-- Local power-series singularity contradiction: if `f : ℂ → ℂ` is entire, `f ρ₀ = 0`, `f` is not
identically zero near `ρ₀`, `ρ₀ ≠ 0`, and
`s^2 * f(s)^2 * J(s) = -s * (f''(s)*f(s) - (f'(s))^2) + (s + 1) * f'(s) * f(s)`
`+ s^2 * f(s)^2 * E(s)`
holds on a neighborhood of `ρ₀` with `J, E` continuous at `ρ₀`, then `False`. -/
theorem false_of_second_deriv_identity {f J E : ℂ → ℂ} {ρ₀ : ℂ}
    (hf : Differentiable ℂ f) (hρ₀_ne : ρ₀ ≠ 0) (hfρ₀ : f ρ₀ = 0)
    (hf_not_zero : ¬ ∀ᶠ s in 𝓝 ρ₀, f s = 0)
    (hJ_cont : ContinuousAt J ρ₀) (hE_cont : ContinuousAt E ρ₀)
    (hid : ∀ᶠ s in 𝓝 ρ₀,
      s ^ 2 * f s ^ 2 * J s =
        -s * (deriv (deriv f) s * f s - deriv f s ^ 2) +
          (s + 1) * deriv f s * f s + s ^ 2 * f s ^ 2 * E s) :
    False := by
  have hf_an : AnalyticAt ℂ f ρ₀ := hf.analyticAt ρ₀
  obtain ⟨m, g, hg_an, hg_ne, hfeq_ev⟩ :=
    (hf_an.exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hf_not_zero
  have hfeq : ∀ᶠ s in 𝓝 ρ₀, f s = (s - ρ₀) ^ m * g s := by
    filter_upwards [hfeq_ev] with s hs
    simpa [smul_eq_mul] using hs
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0 := hfeq.self_of_nhds
    rw [hm_eq, pow_zero, one_mul] at h0
    exact hg_ne (h0.symm.trans hfρ₀)
  obtain ⟨r, hr, hg_on⟩ := Metric.mem_nhds_iff.mp hg_an.eventually_analyticAt
  have hg'_an : AnalyticAt ℂ (deriv g) ρ₀ := hg_an.deriv
  have hg''_an : AnalyticAt ℂ (deriv (deriv g)) ρ₀ := hg'_an.deriv
  have hpow_gen : ∀ n : ℕ, ∀ z : ℂ,
      HasDerivAt (fun w : ℂ ↦ (w - ρ₀) ^ n) ((n : ℂ) * (z - ρ₀) ^ (n - 1)) z := by
    intro n z
    induction n with
    | zero => simpa using hasDerivAt_const z (1 : ℂ)
    | succ k ih =>
      have h1 : HasDerivAt (fun w : ℂ ↦ (w - ρ₀) ^ k * (w - ρ₀))
          ((k : ℂ) * (z - ρ₀) ^ (k - 1) * (z - ρ₀) + (z - ρ₀) ^ k * 1) z :=
        ih.fun_mul ((hasDerivAt_id' z).sub_const ρ₀)
      simp_rw [← pow_succ] at h1
      convert h1 using 1
      cases k with
      | zero => simp
      | succ j => push_cast; rw [pow_succ]; ring
  have hderiv1 : ∀ᶠ s in 𝓝 ρ₀,
      deriv f s = (m : ℂ) * (s - ρ₀) ^ (m - 1) * g s + (s - ρ₀) ^ m * deriv g s := by
    filter_upwards [hfeq.eventually_nhds,
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hfs hs
    have hgs : DifferentiableAt ℂ g s := (hg_on hs).differentiableAt
    have hmul := (hpow_gen m s).fun_mul hgs.hasDerivAt
    have hfs_eq : f =ᶠ[𝓝 s] fun z ↦ (z - ρ₀) ^ m * g z := hfs
    rw [hfs_eq.deriv_eq, hmul.deriv]
  have hderiv2 : ∀ᶠ s in 𝓝 ρ₀,
      deriv (deriv f) s =
        (m : ℂ) * ((m - 1 : ℕ) : ℂ) * (s - ρ₀) ^ (m - 2) * g s +
          2 * (m : ℂ) * (s - ρ₀) ^ (m - 1) * deriv g s +
          (s - ρ₀) ^ m * deriv (deriv g) s := by
    filter_upwards [hderiv1.eventually_nhds,
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with s hs1 hs
    have hgs : DifferentiableAt ℂ g s := (hg_on hs).differentiableAt
    have hg's : DifferentiableAt ℂ (deriv g) s := (hg_on hs).deriv.differentiableAt
    have hp1 : HasDerivAt (fun z : ℂ ↦ (z - ρ₀) ^ (m - 1))
        (((m - 1 : ℕ) : ℂ) * (s - ρ₀) ^ (m - 2)) s := by
      simpa only [Nat.sub_sub] using hpow_gen (m - 1) s
    have hd_sum := ((hp1.const_mul (m : ℂ)).fun_mul hgs.hasDerivAt).fun_add
      ((hpow_gen m s).fun_mul hg's.hasDerivAt)
    have hs1_eq : deriv f =ᶠ[𝓝 s]
        fun z ↦ (m : ℂ) * (z - ρ₀) ^ (m - 1) * g z + (z - ρ₀) ^ m * deriv g z := hs1
    rw [hs1_eq.deriv_eq, hd_sum.deriv]
    ring
  have hlim_zero : Tendsto (fun s : ℂ ↦
      -s * (deriv (deriv f) s * f s - deriv f s ^ 2) / (s - ρ₀) ^ (2 * m - 2))
      (𝓝[≠] ρ₀) (𝓝 0) := by
    have hLHS_lim : Tendsto (fun s : ℂ ↦
        s ^ 2 * (s - ρ₀) ^ 2 * g s ^ 2 * (J s - E s) -
          (s + 1) * (s - ρ₀) * ((m : ℂ) * g s + (s - ρ₀) * deriv g s) * g s)
        (𝓝[≠] ρ₀) (𝓝 0) := by
      have hcont : ContinuousAt (fun s : ℂ ↦
          s ^ 2 * (s - ρ₀) ^ 2 * g s ^ 2 * (J s - E s) -
            (s + 1) * (s - ρ₀) * ((m : ℂ) * g s + (s - ρ₀) * deriv g s) * g s) ρ₀ := by
        have h1 : ContinuousAt g ρ₀ := hg_an.continuousAt
        have h2 : ContinuousAt (deriv g) ρ₀ := hg'_an.continuousAt
        fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hLHS_lim.congr' ?_
    filter_upwards [hid.filter_mono nhdsWithin_le_nhds, hfeq.filter_mono nhdsWithin_le_nhds,
      hderiv1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs_id hs_f hs_d1 hs_ne
    have hu : s - ρ₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have hupow : (s - ρ₀) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ hu
    have hpow_m : (s - ρ₀) ^ m = (s - ρ₀) ^ (m - 1) * (s - ρ₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hpow_2m : (s - ρ₀) ^ (m - 1) * (s - ρ₀) ^ (m - 1) = (s - ρ₀) ^ (2 * m - 2) := by
      rw [← pow_add]; congr 1; omega
    have hrearr : -s * (deriv (deriv f) s * f s - deriv f s ^ 2) =
        s ^ 2 * f s ^ 2 * (J s - E s) - (s + 1) * deriv f s * f s := by
      linear_combination -hs_id
    rw [hrearr, hs_f, hs_d1, hpow_m]
    have h1 : ((s - ρ₀) ^ (m - 1) * (s - ρ₀) * g s) ^ 2 =
        (s - ρ₀) ^ (2 * m - 2) * ((s - ρ₀) ^ 2 * g s ^ 2) := by
      calc ((s - ρ₀) ^ (m - 1) * (s - ρ₀) * g s) ^ 2
          = ((s - ρ₀) ^ (m - 1) * (s - ρ₀) ^ (m - 1)) * ((s - ρ₀) ^ 2 * g s ^ 2) := by ring
        _ = (s - ρ₀) ^ (2 * m - 2) * ((s - ρ₀) ^ 2 * g s ^ 2) := by rw [hpow_2m]
    have h2 : ((m : ℂ) * (s - ρ₀) ^ (m - 1) * g s +
          (s - ρ₀) ^ (m - 1) * (s - ρ₀) * deriv g s) *
        ((s - ρ₀) ^ (m - 1) * (s - ρ₀) * g s) =
        (s - ρ₀) ^ (2 * m - 2) * ((s - ρ₀) * ((m : ℂ) * g s + (s - ρ₀) * deriv g s) * g s) := by
      calc ((m : ℂ) * (s - ρ₀) ^ (m - 1) * g s +
              (s - ρ₀) ^ (m - 1) * (s - ρ₀) * deriv g s) *
            ((s - ρ₀) ^ (m - 1) * (s - ρ₀) * g s)
          = ((s - ρ₀) ^ (m - 1) * (s - ρ₀) ^ (m - 1)) *
              ((s - ρ₀) * ((m : ℂ) * g s + (s - ρ₀) * deriv g s) * g s) := by ring
        _ = (s - ρ₀) ^ (2 * m - 2) *
              ((s - ρ₀) * ((m : ℂ) * g s + (s - ρ₀) * deriv g s) * g s) := by rw [hpow_2m]
    rw [h1]
    rw [show (s + 1) * ((m : ℂ) * (s - ρ₀) ^ (m - 1) * g s +
          (s - ρ₀) ^ (m - 1) * (s - ρ₀) * deriv g s) *
          ((s - ρ₀) ^ (m - 1) * (s - ρ₀) * g s) =
        (s + 1) * (((m : ℂ) * (s - ρ₀) ^ (m - 1) * g s +
          (s - ρ₀) ^ (m - 1) * (s - ρ₀) * deriv g s) *
          ((s - ρ₀) ^ (m - 1) * (s - ρ₀) * g s)) by ring, h2]
    field_simp [hupow]
  have hlim_nz : Tendsto (fun s : ℂ ↦
      -s * (deriv (deriv f) s * f s - deriv f s ^ 2) / (s - ρ₀) ^ (2 * m - 2))
      (𝓝[≠] ρ₀) (𝓝 ((m : ℂ) * ρ₀ * g ρ₀ ^ 2)) := by
    set Q : ℂ → ℂ := fun s ↦
      -s * (((m : ℂ) * ((m - 1 : ℕ) : ℂ) * g s + 2 * (m : ℂ) * (s - ρ₀) * deriv g s +
        (s - ρ₀) ^ 2 * deriv (deriv g) s) * g s -
        ((m : ℂ) * g s + (s - ρ₀) * deriv g s) ^ 2)
    have hQ_lim : Tendsto Q (𝓝[≠] ρ₀) (𝓝 ((m : ℂ) * ρ₀ * g ρ₀ ^ 2)) := by
      have hcont : ContinuousAt Q ρ₀ := by
        have h1 : ContinuousAt g ρ₀ := hg_an.continuousAt
        have h2 : ContinuousAt (deriv g) ρ₀ := hg'_an.continuousAt
        have h3 : ContinuousAt (deriv (deriv g)) ρ₀ := hg''_an.continuousAt
        dsimp only [Q]
        fun_prop
      have hQ0 : Q ρ₀ = (m : ℂ) * ρ₀ * g ρ₀ ^ 2 := by
        dsimp only [Q]
        rw [Nat.cast_sub hm_pos, Nat.cast_one]
        ring
      rw [← hQ0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine hQ_lim.congr' ?_
    filter_upwards [hfeq.filter_mono nhdsWithin_le_nhds,
      hderiv1.filter_mono nhdsWithin_le_nhds,
      hderiv2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs_f hs_d1 hs_d2 hs_ne
    have hu : s - ρ₀ ≠ 0 := sub_ne_zero.mpr hs_ne
    have hupow : (s - ρ₀) ^ (2 * m - 2) ≠ 0 := pow_ne_zero _ hu
    have hpow_m : (s - ρ₀) ^ m = (s - ρ₀) ^ (m - 1) * (s - ρ₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    have hpow_2m : (s - ρ₀) ^ (m - 1) * (s - ρ₀) ^ (m - 1) = (s - ρ₀) ^ (2 * m - 2) := by
      rw [← pow_add]; congr 1; omega
    have hterm_m2 : (m : ℂ) * ((m - 1 : ℕ) : ℂ) * (s - ρ₀) ^ (m - 2) * (s - ρ₀) ^ m =
        (m : ℂ) * ((m - 1 : ℕ) : ℂ) * (s - ρ₀) ^ (2 * m - 2) := by
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · rw [mul_assoc, ← pow_add, show m - 2 + m = 2 * m - 2 by omega]
    rw [hs_f, hs_d1, hs_d2]
    dsimp only [Q]
    rw [eq_div_iff hupow]
    have hpart1 :
        ((m : ℂ) * ((m - 1 : ℕ) : ℂ) * (s - ρ₀) ^ (m - 2) * g s +
            2 * (m : ℂ) * (s - ρ₀) ^ (m - 1) * deriv g s +
            (s - ρ₀) ^ m * deriv (deriv g) s) * ((s - ρ₀) ^ m * g s) =
        (((m : ℂ) * ((m - 1 : ℕ) : ℂ) * g s + 2 * (m : ℂ) * (s - ρ₀) * deriv g s +
            (s - ρ₀) ^ 2 * deriv (deriv g) s) * g s) * (s - ρ₀) ^ (2 * m - 2) := by
      have ha : (m : ℂ) * ((m - 1 : ℕ) : ℂ) * (s - ρ₀) ^ (m - 2) * g s * ((s - ρ₀) ^ m * g s) =
          ((m : ℂ) * ((m - 1 : ℕ) : ℂ) * (s - ρ₀) ^ (m - 2) * (s - ρ₀) ^ m) * (g s * g s) := by
        ring
      have hb : 2 * (m : ℂ) * (s - ρ₀) ^ (m - 1) * deriv g s * ((s - ρ₀) ^ m * g s) =
          2 * (m : ℂ) * ((s - ρ₀) ^ (m - 1) * (s - ρ₀) ^ (m - 1)) *
            ((s - ρ₀) * deriv g s * g s) := by
        rw [hpow_m]; ring
      have hc : (s - ρ₀) ^ m * deriv (deriv g) s * ((s - ρ₀) ^ m * g s) =
          ((s - ρ₀) ^ (m - 1) * (s - ρ₀) ^ (m - 1)) *
            ((s - ρ₀) ^ 2 * deriv (deriv g) s * g s) := by
        rw [hpow_m]; ring
      rw [add_mul, add_mul, ha, hb, hc, hterm_m2, hpow_2m]
      ring
    have hpart2 :
        ((m : ℂ) * (s - ρ₀) ^ (m - 1) * g s + (s - ρ₀) ^ m * deriv g s) ^ 2 =
        ((m : ℂ) * g s + (s - ρ₀) * deriv g s) ^ 2 * (s - ρ₀) ^ (2 * m - 2) := by
      calc ((m : ℂ) * (s - ρ₀) ^ (m - 1) * g s + (s - ρ₀) ^ m * deriv g s) ^ 2
          = ((s - ρ₀) ^ (m - 1) * (s - ρ₀) ^ (m - 1)) *
              ((m : ℂ) * g s + (s - ρ₀) * deriv g s) ^ 2 := by rw [hpow_m]; ring
        _ = ((m : ℂ) * g s + (s - ρ₀) * deriv g s) ^ 2 * (s - ρ₀) ^ (2 * m - 2) := by
            rw [hpow_2m]; ring
    rw [hpart1, hpart2]
    ring
  have hzero_eq : (0 : ℂ) = (m : ℂ) * ρ₀ * g ρ₀ ^ 2 :=
    tendsto_nhds_unique hlim_zero hlim_nz
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprod_ne : (m : ℂ) * ρ₀ * g ρ₀ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm_ne hρ₀_ne) (pow_ne_zero 2 hg_ne)
  exact hprod_ne hzero_eq.symm

end PaperLib.LSeries
