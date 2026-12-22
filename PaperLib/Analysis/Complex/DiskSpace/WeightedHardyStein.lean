/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.ConcentricHardyStein

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hardy--Stein Kernel and Membership Criterion for Weighted Bergman Spaces $A_\alpha^p(\mathbb{D})$

Defines the radial Hardy--Stein kernel
$K_\alpha(\rho) = \int_\rho^1 2 r (1 - r^2)^\alpha \log(r/\rho)\,\mathrm{d}r$ with its integration
by parts formula and sharp two-sided comparison against $(\log(1/\rho))^{\alpha + 2}$ near
$\partial\mathbb{D}$, establishes the exact `ℝ≥0∞` weighted Bergman Hardy--Stein identity on
`Complex.weightedDiskAreaMeasure α`, and deduces the Hardy--Stein membership criterion for
`Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$).

## Main declarations

* `Complex.hardySteinKernel`, `Complex.hardySteinKernel_eq_div_integral`,
  `Complex.hardySteinKernel_nonneg`, `Complex.hardySteinKernel_le`,
  `Complex.le_hardySteinKernel`:
  the radial Hardy--Stein kernel $K_\alpha(\rho)$, integration by parts formula, and two-sided
  asymptotic bounds in terms of $(\log(1/\rho))^{\alpha + 2}$ near $\partial\mathbb{D}$.
* `Complex.lintegral_weightedDiskAreaMeasure_eq_hardySteinKernel`:
  exact `ℝ≥0∞` Hardy--Stein identity on `Complex.weightedDiskAreaMeasure α`.
* `Complex.memLp_weightedDiskAreaMeasure_iff_integrable_hardyStein`,
  `Complex.DiskWeightedBergmanSpace.integrable_hardyStein`:
  the Hardy--Stein membership criterion: for holomorphic `f` on
  `Metric.ball (0: ℂ) 1`, $1 \le p$, and $-1 < \alpha$, `f ∈ A_\alpha^p(\mathbb{D})` iff
  `z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (α + 2)` is integrable against
  `Complex.diskAreaMeasure`.

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Complex

section HardyStein

/-- The radial Hardy--Stein kernel
$K_\alpha(\rho) = \int_\rho^1 2 r (1 - r^2)^\alpha \log(r / \rho)\,\mathrm{d}r$
for $\alpha, \rho \in \mathbb{R}$. -/
def hardySteinKernel (α ρ : ℝ) : ℝ :=
  ∫ r in Ioo ρ 1, 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ)

/-- Definitional expansion of `Complex.hardySteinKernel`. -/
theorem hardySteinKernel_def (α ρ : ℝ) :
    hardySteinKernel α ρ = ∫ r in Ioo ρ 1, 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ) :=
  rfl

/-- `Complex.hardySteinKernel α ρ` vanishes whenever `1 ≤ ρ`. -/
@[simp, grind =]
theorem hardySteinKernel_of_one_le (α : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    hardySteinKernel α ρ = 0 := by
  rw [hardySteinKernel_def, Ioo_eq_empty (not_lt.mpr hρ), setIntegral_empty]

private lemma integrableOn_radial_weight {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) (Ioo (0 : ℝ) 1) volume := by
  have hmeas : Measurable (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α) :=
    (continuous_const.mul continuous_id).measurable.mul
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ r in Ioo (0 : ℝ) 1, ‖2 * r * (1 - r ^ 2) ^ α‖ₑ =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) :=
    setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
      Real.eNorm_of_nonneg (mul_nonneg (by linarith [hr.1])
        (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α))
  rw [heq, setLIntegral_two_mul_r_mul_one_sub_sq_rpow hα]
  exact ENNReal.ofReal_lt_top

/-- Integrability of the radial Hardy--Stein kernel integrand on `Ioo ρ 1` for `-1 < α` and
`0 < ρ < 1`. -/
theorem integrableOn_hardySteinKernel {α ρ : ℝ} (hα : -1 < α) (hρ0 : 0 < ρ) (_hρ1 : ρ < 1) :
    IntegrableOn (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ))
      (Ioo ρ 1) volume := by
  have hsub : Ioo ρ 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left hρ0.le
  have hmeas_prod : Measurable (fun r : ℝ ↦ 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ)) :=
    ((continuous_const.mul continuous_id).measurable.mul
      ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)).mul
      (Real.measurable_log.comp (measurable_id.div measurable_const))
  refine (((integrableOn_radial_weight hα).mono_set hsub).mul_const (Real.log (1 / ρ))).mono'
    hmeas_prod.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hr_pos : 0 < r := hρ0.trans hr.1
  have h1r : 0 ≤ 1 - r ^ 2 := by nlinarith [hr_pos, hr.2]
  have hlog_nn : 0 ≤ Real.log (r / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hr.1.le)
  have hlog_le : Real.log (r / ρ) ≤ Real.log (1 / ρ) :=
    Real.log_le_log (div_pos hr_pos hρ0) (div_le_div_of_nonneg_right hr.2.le hρ0.le)
  have hnn : 0 ≤ 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ) :=
    mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h1r α)) hlog_nn
  rw [Real.norm_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by positivity) (Real.rpow_nonneg h1r α))

private lemma tendsto_setIntegral_Ioo_exhaust {g : ℝ → ℝ} {ρ : ℝ}
    (hg : IntegrableOn g (Ioo ρ 1) volume) {Rseq : ℕ → ℝ}
    (hR_mem : ∀ n : ℕ, Rseq n ∈ Ioo ρ 1) (hR_tend : Tendsto Rseq atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ ∫ r in Ioo ρ (Rseq n), g r) atTop (𝓝 (∫ r in Ioo ρ 1, g r)) := by
  rw [← integral_indicator measurableSet_Ioo]
  simp_rw [← integral_indicator measurableSet_Ioo]
  have hint_full : Integrable ((Ioo ρ 1).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg
  refine tendsto_integral_of_dominated_convergence
    (fun r ↦ ‖(Ioo ρ 1).indicator g r‖)
    (fun n ↦ ?_) hint_full.norm (fun n ↦ Eventually.of_forall fun r ↦ ?_)
    (Eventually.of_forall fun r ↦ ?_)
  · exact ((hg.mono_set (Ioo_subset_Ioo_right (hR_mem n).2.le)).integrable_indicator
      measurableSet_Ioo).aestronglyMeasurable
  · by_cases hr : r ∈ Ioo ρ (Rseq n)
    · have hr' : r ∈ Ioo ρ 1 := ⟨hr.1, hr.2.trans (hR_mem n).2⟩
      rw [indicator_of_mem hr, indicator_of_mem hr']
    · rw [indicator_of_notMem hr, norm_zero]; exact norm_nonneg _
  · by_cases hr : r ∈ Ioo ρ 1
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hR_tend).1 r hr.2)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hr' : r ∈ Ioo ρ (Rseq n) := ⟨hr.1, hN n hn⟩
      rw [indicator_of_mem hr', indicator_of_mem hr]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hnot : r ∉ Ioo ρ (Rseq n) := fun h ↦ hr ⟨h.1, h.2.trans (hR_mem n).2⟩
      rw [indicator_of_notMem hnot, indicator_of_notMem hr]

private lemma continuousOn_one_sub_sq_rpow_div {α ρ : ℝ} (hα : -1 < α) (hρ0 : 0 < ρ) :
    ContinuousOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) / r) (Icc ρ 1) :=
  ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun _ _ ↦
    Or.inr (by linarith : 0 ≤ α + 1)).div continuousOn_id fun r hr ↦ (hρ0.trans_le hr.1).ne'

private lemma integrableOn_one_sub_sq_rpow_div {α ρ : ℝ} (hα : -1 < α) (hρ0 : 0 < ρ) :
    IntegrableOn (fun r : ℝ ↦ (1 - r ^ 2) ^ (α + 1) / r) (Ioo ρ 1) volume :=
  ((continuousOn_one_sub_sq_rpow_div hα hρ0).integrableOn_compact isCompact_Icc).mono_set
    Ioo_subset_Icc_self

/-- Integration by parts identity for `Complex.hardySteinKernel`: for `-1 < α` and `0 < ρ < 1`,
$$K_\alpha(\rho) = \frac{1}{\alpha + 1} \int_\rho^1 \frac{(1 - r^2)^{\alpha + 1}}{r}\,\mathrm{d}r.$$
-/
theorem hardySteinKernel_eq_div_integral {α ρ : ℝ} (hα : -1 < α) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    hardySteinKernel α ρ =
      (α + 1)⁻¹ * ∫ r in Ioo ρ 1, (1 - r ^ 2) ^ (α + 1) / r := by
  have hα1 : 0 < α + 1 := by linarith
  have hrhs_cont := continuousOn_one_sub_sq_rpow_div hα hρ0
  have hrhs_int := integrableOn_one_sub_sq_rpow_div hα hρ0
  have hR_eq : ∀ R ∈ Ioo ρ 1,
      ∫ r in Ioo ρ R, 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ) =
        -((1 - R ^ 2) ^ (α + 1) / (α + 1)) * Real.log (R / ρ) +
          (α + 1)⁻¹ * ∫ r in Ioo ρ R, (1 - r ^ 2) ^ (α + 1) / r := by
    intro R ⟨hρR, hR1⟩
    let G : ℝ → ℝ := fun r ↦ -((1 - r ^ 2) ^ (α + 1) / (α + 1)) * Real.log (r / ρ)
    let g₁ : ℝ → ℝ := fun r ↦ 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ)
    let g₂ : ℝ → ℝ := fun r ↦ (α + 1)⁻¹ * ((1 - r ^ 2) ^ (α + 1) / r)
    have hderiv : ∀ r ∈ uIcc ρ R, HasDerivAt G (g₁ r - g₂ r) r := by
      intro r hr
      rw [uIcc_of_le hρR.le] at hr
      have hr_pos : 0 < r := hρ0.trans_le hr.1
      have h1r_pos : 0 < 1 - r ^ 2 := by nlinarith [hr_pos, hr.2, hR1]
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r := by
        simpa using (hasDerivAt_pow 2 r).const_sub (1 : ℝ)
      have hpow : HasDerivAt (fun x : ℝ ↦ -((1 - x ^ 2) ^ (α + 1) / (α + 1)))
          (2 * r * (1 - r ^ 2) ^ α) r := by
        have hp1 := ((hsub.rpow_const (p := α + 1) (Or.inl h1r_pos.ne')).div_const (α + 1)).neg
        refine hp1.congr_deriv ?_
        rw [show α + 1 - 1 = α by ring]; field_simp [hα1.ne']
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / ρ)) r⁻¹ r := by
        have hd := ((hasDerivAt_id' r).div_const ρ).log (div_pos hr_pos hρ0).ne'
        refine hd.congr_deriv ?_
        field_simp [hρ0.ne', hr_pos.ne']
      refine (hpow.mul hlog).congr_deriv ?_
      dsimp only [g₁, g₂]
      field_simp [hα1.ne', hr_pos.ne']; ring
    have hg₁_cont : ContinuousOn g₁ (Icc ρ R) :=
      (((continuous_const.mul continuous_id).continuousOn.mul
        ((continuous_const.sub (continuous_pow 2)).continuousOn.rpow_const fun r hr ↦
          Or.inl (by nlinarith [hρ0.trans_le hr.1, hr.2, hR1] : 0 < 1 - r ^ 2).ne')).mul
        (Real.continuousOn_log.comp (continuousOn_id.div_const ρ) fun r hr ↦
          (div_pos (hρ0.trans_le hr.1) hρ0).ne'))
    have hg₂_cont : ContinuousOn g₂ (Icc ρ R) :=
      continuousOn_const.mul (hrhs_cont.mono (Icc_subset_Icc_right hR1.le))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hg₁_cont.sub hg₂_cont).intervalIntegrable_of_Icc hρR.le)
    rw [intervalIntegral.integral_sub (hg₁_cont.intervalIntegrable_of_Icc hρR.le)
      (hg₂_cont.intervalIntegrable_of_Icc hρR.le)] at hftc
    have hGρ : G ρ = 0 := by simp [G, div_self hρ0.ne']
    rw [hGρ, sub_zero] at hftc
    have hIoo₁ : ∫ r in Ioo ρ R, g₁ r = ∫ r in ρ..R, g₁ r := by
      rw [intervalIntegral.integral_of_le hρR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hIoo₂ : (α + 1)⁻¹ * ∫ r in Ioo ρ R, (1 - r ^ 2) ^ (α + 1) / r = ∫ r in ρ..R, g₂ r := by
      rw [intervalIntegral.integral_of_le hρR.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
    rw [hIoo₁, hIoo₂]; dsimp only [G] at hftc; linarith
  let Rseq : ℕ → ℝ := fun n ↦ 1 - (1 - ρ) / ((n : ℝ) + 2)
  have hR_mem : ∀ n : ℕ, Rseq n ∈ Ioo ρ 1 := fun n ↦ by
    dsimp only [Rseq]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨by linarith [div_lt_self (sub_pos.mpr hρ1) (by linarith : (1 : ℝ) < (n : ℝ) + 2)],
      by linarith [div_pos (sub_pos.mpr hρ1) hn]⟩
  have hR_tend : Tendsto Rseq atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 - ρ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa [Rseq] using tendsto_const_nhds.sub h0
  have hlhs_tend : Tendsto
      (fun n : ℕ ↦ ∫ r in Ioo ρ (Rseq n), 2 * r * (1 - r ^ 2) ^ α * Real.log (r / ρ))
      atTop (𝓝 (hardySteinKernel α ρ)) :=
    tendsto_setIntegral_Ioo_exhaust (integrableOn_hardySteinKernel hα hρ0 hρ1) hR_mem hR_tend
  have hrhs_int_tend := tendsto_setIntegral_Ioo_exhaust hrhs_int hR_mem hR_tend
  have hbnd_tend : Tendsto
      (fun n : ℕ ↦ -((1 - (Rseq n) ^ 2) ^ (α + 1) / (α + 1)) * Real.log (Rseq n / ρ))
      atTop (𝓝 0) := by
    have hc1 : Continuous (fun x : ℝ ↦ -((1 - x ^ 2) ^ (α + 1) / (α + 1))) :=
      (((continuous_const.sub (continuous_pow 2)).rpow_const fun _ ↦ Or.inr hα1.le).div_const
        _).neg
    have ht1 : Tendsto (fun n : ℕ ↦ -((1 - (Rseq n) ^ 2) ^ (α + 1) / (α + 1))) atTop (𝓝 0) := by
      have hcomp := (hc1.tendsto 1).comp hR_tend
      simp only [one_pow, sub_self, Real.zero_rpow hα1.ne', zero_div, neg_zero] at hcomp
      exact hcomp
    have ht2 : Tendsto (fun n : ℕ ↦ Real.log (Rseq n / ρ)) atTop (𝓝 (Real.log (1 / ρ))) :=
      (Real.continuousAt_log (one_div_pos.mpr hρ0).ne').tendsto.comp (hR_tend.div_const ρ)
    simpa using ht1.mul ht2
  have hrhs_tend := hbnd_tend.add (hrhs_int_tend.const_mul (α + 1)⁻¹)
  rw [zero_add] at hrhs_tend
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun n ↦ (hR_eq (Rseq n) (hR_mem n)).symm)

/-- Nonnegativity of `Complex.hardySteinKernel` for `0 < ρ`. -/
theorem hardySteinKernel_nonneg {α ρ : ℝ} (hρ0 : 0 < ρ) :
    0 ≤ hardySteinKernel α ρ := by
  by_cases hρ1 : ρ < 1
  · rw [hardySteinKernel_def]
    refine setIntegral_nonneg measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := hρ0.trans hr.1
    exact mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg (by nlinarith [hr_pos, hr.2]) α))
      (Real.log_nonneg ((one_le_div hρ0).mpr hr.1.le))
  · simp [not_lt.mp hρ1]

private lemma integral_Ioo_one_sub_rpow {ρ β : ℝ} (hρ1 : ρ < 1) (hβ : 0 < β) :
    ∫ r in Ioo ρ 1, (1 - r) ^ β = (1 - ρ) ^ (β + 1) / (β + 1) := by
  have hβ1 : 0 < β + 1 := by linarith
  let F : ℝ → ℝ := fun r ↦ -((1 - r) ^ (β + 1) / (β + 1))
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ β) (Icc ρ 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr hβ.le
  have hderiv : ∀ r ∈ uIcc ρ 1, HasDerivAt F ((1 - r) ^ β) r := by
    intro r hr
    rw [uIcc_of_le hρ1.le] at hr
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1 : ℝ) r := by
      simpa using (hasDerivAt_id' r).const_sub (1 : ℝ)
    by_cases hr1 : r = 1
    · subst hr1
      have hrp := (hlin.rpow_const (p := β + 1) (Or.inr (by linarith))).div_const (β + 1)
      refine hrp.neg.congr_deriv ?_
      simp [Real.zero_rpow hβ.ne', add_sub_cancel_right]
    · have hpos : 0 < 1 - r := by linarith [hr.2, Ne.lt_of_le hr1 hr.2]
      have hrp := (hlin.rpow_const (p := β + 1) (Or.inl hpos.ne')).div_const (β + 1)
      refine hrp.neg.congr_deriv ?_
      rw [add_sub_cancel_right]; field_simp [hβ1.ne']
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hρ1.le)]
  simp [F, Real.zero_rpow hβ1.ne']

/-- **Upper bound on `Complex.hardySteinKernel` near the boundary (`1 / 3 ≤ ρ < 1`).**
For `-1 < α` and `1 / 3 ≤ ρ < 1`,
$$K_\alpha(\rho) \le \frac{3 \cdot 2^{\alpha + 1}}{(\alpha + 1)(\alpha + 2)}
  \left(\log\frac{1}{\rho}\right)^{\alpha + 2}.$$ -/
theorem hardySteinKernel_le {α ρ : ℝ} (hα : -1 < α) (hρ_lo : 1 / 3 ≤ ρ) (hρ1 : ρ < 1) :
    hardySteinKernel α ρ ≤
      (3 * (2 : ℝ) ^ (α + 1)) / ((α + 1) * (α + 2)) * Real.log (1 / ρ) ^ (α + 2) := by
  have hρ0 : 0 < ρ := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  rw [hardySteinKernel_eq_div_integral hα hρ0 hρ1]
  have hrhs_int := integrableOn_one_sub_sq_rpow_div hα hρ0
  have hbase_int : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α + 1)) (Ioo ρ 1) volume :=
    (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
      Or.inr hα1.le).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hpt : ∀ r ∈ Ioo ρ 1,
      (1 - r ^ 2) ^ (α + 1) / r ≤ 3 * (2 : ℝ) ^ (α + 1) * (1 - r) ^ (α + 1) := by
    intro r ⟨hρr, hr1⟩
    have hr_pos : 0 < r := hρ0.trans hρr
    have hpow : (1 - r ^ 2) ^ (α + 1) ≤ (2 * (1 - r)) ^ (α + 1) :=
      Real.rpow_le_rpow (by nlinarith) (by nlinarith) hα1.le
    rw [Real.mul_rpow zero_le_two (by linarith)] at hpow
    have hinv : r⁻¹ ≤ 3 := by rw [inv_le_comm₀ hr_pos (by norm_num)]; linarith
    calc (1 - r ^ 2) ^ (α + 1) / r = r⁻¹ * (1 - r ^ 2) ^ (α + 1) := div_eq_inv_mul _ _
      _ ≤ 3 * ((2 : ℝ) ^ (α + 1) * (1 - r) ^ (α + 1)) :=
          mul_le_mul hinv hpow (Real.rpow_nonneg (by nlinarith) _) (by norm_num)
      _ = 3 * (2 : ℝ) ^ (α + 1) * (1 - r) ^ (α + 1) := by ring
  have h1mρ_le_log : 1 - ρ ≤ Real.log (1 / ρ) := by
    have h1 := Real.log_le_sub_one_of_pos hρ0
    have h2 : Real.log (1 / ρ) = -Real.log ρ := by rw [one_div, Real.log_inv]
    linarith
  calc (α + 1)⁻¹ * ∫ r in Ioo ρ 1, (1 - r ^ 2) ^ (α + 1) / r
      ≤ (α + 1)⁻¹ * ∫ r in Ioo ρ 1, 3 * (2 : ℝ) ^ (α + 1) * (1 - r) ^ (α + 1) :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hrhs_int (hbase_int.const_mul _) measurableSet_Ioo hpt)
          (inv_nonneg.mpr hα1.le)
    _ = (3 * (2 : ℝ) ^ (α + 1)) / ((α + 1) * (α + 2)) * (1 - ρ) ^ (α + 2) := by
        rw [integral_const_mul, integral_Ioo_one_sub_rpow hρ1 hα1, show α + 1 + 1 = α + 2 by ring]
        field_simp [hα1.ne', hα2.ne']
    _ ≤ (3 * (2 : ℝ) ^ (α + 1)) / ((α + 1) * (α + 2)) * Real.log (1 / ρ) ^ (α + 2) := by
        gcongr

/-- **Lower bound on `Complex.hardySteinKernel` near the boundary (`1 / 3 ≤ ρ < 1`).**
For `-1 < α` and `1 / 3 ≤ ρ < 1`,
$$\frac{3^{-(\alpha + 2)}}{(\alpha + 1)(\alpha + 2)}
  \left(\log\frac{1}{\rho}\right)^{\alpha + 2} \le K_\alpha(\rho).$$ -/
theorem le_hardySteinKernel {α ρ : ℝ} (hα : -1 < α) (hρ_lo : 1 / 3 ≤ ρ) (hρ1 : ρ < 1) :
    (3 : ℝ) ^ (-(α + 2)) / ((α + 1) * (α + 2)) * Real.log (1 / ρ) ^ (α + 2) ≤
      hardySteinKernel α ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hα1 : 0 < α + 1 := by linarith
  have hα2 : 0 < α + 2 := by linarith
  rw [hardySteinKernel_eq_div_integral hα hρ0 hρ1]
  have hrhs_int := integrableOn_one_sub_sq_rpow_div hα hρ0
  have hmin_int : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (α + 1)) (Ioo ρ 1) volume :=
    (((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦
      Or.inr hα1.le).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hpt : ∀ r ∈ Ioo ρ 1, (1 - r) ^ (α + 1) ≤ (1 - r ^ 2) ^ (α + 1) / r := fun r ⟨hρr, hr1⟩ ↦
    (Real.rpow_le_rpow (by linarith) (by nlinarith [hρ0.trans hρr]) hα1.le).trans
      (le_div_self (Real.rpow_nonneg (by nlinarith [hρ0.trans hρr]) _) (hρ0.trans hρr) hr1.le)
  have hlog_div_le : Real.log (1 / ρ) / 3 ≤ 1 - ρ := by
    have h1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hρ0)
    have h2 : 1 / ρ - 1 = (1 - ρ) / ρ := by field_simp [hρ0.ne']
    have h3 : (1 - ρ) / ρ ≤ 3 * (1 - ρ) := by
      rw [div_eq_mul_inv]
      have hinv : ρ⁻¹ ≤ 3 := by rw [inv_le_comm₀ hρ0 (by norm_num)]; linarith
      exact (mul_le_mul_of_nonneg_left hinv (by linarith)).trans_eq (by ring)
    linarith
  have hlog_nn : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1.le)
  calc (3 : ℝ) ^ (-(α + 2)) / ((α + 1) * (α + 2)) * Real.log (1 / ρ) ^ (α + 2)
      = (α + 1)⁻¹ * ((Real.log (1 / ρ) / 3) ^ (α + 2) / (α + 2)) := by
          rw [Real.div_rpow hlog_nn (by norm_num), Real.rpow_neg (by norm_num)]
          field_simp [hα1.ne', hα2.ne']
    _ ≤ (α + 1)⁻¹ * ((1 - ρ) ^ (α + 2) / (α + 2)) := by gcongr
    _ = (α + 1)⁻¹ * ∫ r in Ioo ρ 1, (1 - r) ^ (α + 1) := by
          rw [integral_Ioo_one_sub_rpow hρ1 hα1, show α + 1 + 1 = α + 2 by ring]
    _ ≤ (α + 1)⁻¹ * ∫ r in Ioo ρ 1, (1 - r ^ 2) ^ (α + 1) / r :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hmin_int hrhs_int measurableSet_Ioo hpt)
            (inv_nonneg.mpr hα1.le)

private lemma lintegral_theta_circleAverage_hardyStein {f₀ : ℂ → ℂ}
    (hf₀_diff : DifferentiableOn ℂ f₀ (ball (0 : ℂ) 1)) {p α r : ℝ}
    (hp : 1 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖f₀ (circleMap 0 r θ)‖ₑ ^ p =
      ENNReal.ofReal π *
        (ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * ‖f₀ 0‖ ^ p) +
          ENNReal.ofReal (p ^ 2 / 2) *
            ∫⁻ z in ball (0 : ℂ) r,
              ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α *
                (‖f₀ z‖ ^ (p - 2) * ‖deriv f₀ z‖ ^ 2 * Real.log (r / ‖z‖)))
              ∂diskAreaMeasure) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ ↦ by
    rw [circleMap_zero, norm_mul, Complex.norm_of_nonneg hr0.le, norm_exp_ofReal_mul_I, mul_one]
  have hcm_cont : Continuous (fun θ : ℝ ↦ ‖f₀ (circleMap 0 r θ)‖ ^ p) := by
    have hc : Continuous (fun θ : ℝ ↦ f₀ (circleMap 0 r θ)) :=
      hf₀_diff.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
        rw [mem_ball_zero_iff, hcm_norm θ]; exact hr1
    exact hc.norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hθ_lint : ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖f₀ (circleMap 0 r θ)‖ₑ ^ p =
      ENNReal.ofReal
        ((1 - r ^ 2) ^ α * (2 * π * Real.circleAverage (fun z ↦ ‖f₀ z‖ ^ p) 0 r)) := by
    have h1r_nn : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
    have hcongr : ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖f₀ (circleMap 0 r θ)‖ₑ ^ p =
        ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ((1 - r ^ 2) ^ α * ‖f₀ (circleMap 0 r θ)‖ ^ p) :=
      setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
        rw [hcm_norm θ, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
          ← ENNReal.ofReal_mul h1r_nn]
    have hcm_int : IntegrableOn (fun θ : ℝ ↦ (1 - r ^ 2) ^ α * ‖f₀ (circleMap 0 r θ)‖ ^ p)
        (Ioo (-π) π) volume :=
      (((continuous_const.mul hcm_cont).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hcm_int
      (Eventually.of_forall fun θ ↦ mul_nonneg h1r_nn (Real.rpow_nonneg (norm_nonneg _) _)),
      integral_const_mul]
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖f₀ (circleMap 0 r θ)‖ ^ p) (2 * π) :=
      fun θ ↦ by dsimp only; rw [periodic_circleMap 0 r θ]
    have hshift := hper.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, zero_add] at hshift
    have hIoo_eq : ∫ θ in Ioo (-π) π, ‖f₀ (circleMap 0 r θ)‖ ^ p =
        2 * π * Real.circleAverage (fun z ↦ ‖f₀ z‖ ^ p) 0 r := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        hshift, Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    rw [hIoo_eq]
  rw [hθ_lint, ← ENNReal.ofReal_mul hr0.le]
  have hhs := circleAverage_norm_rpow_sub_eq hf₀_diff hp hr0 hr1
  have havg_eq : Real.circleAverage (fun z ↦ ‖f₀ z‖ ^ p) 0 r =
      ‖f₀ 0‖ ^ p + (p ^ 2 / 2) * ∫ z in ball (0 : ℂ) r,
        ‖f₀ z‖ ^ (p - 2) * ‖deriv f₀ z‖ ^ 2 * Real.log (r / ‖z‖) ∂diskAreaMeasure := by
    linarith
  have hint_ball_nn : 0 ≤ ∫ z in ball (0 : ℂ) r,
      ‖f₀ z‖ ^ (p - 2) * ‖deriv f₀ z‖ ^ 2 * Real.log (r / ‖z‖) ∂diskAreaMeasure :=
    setIntegral_nonneg isOpen_ball.measurableSet fun z hz ↦ by
      by_cases hz0 : z = 0
      · subst hz0; simp
      · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
          (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hz0)).mpr
            (mem_ball_zero_iff.mp hz).le))
  have h1r_nn : 0 ≤ (1 - r ^ 2) ^ α := Real.rpow_nonneg (by nlinarith) α
  have h2r_nn : 0 ≤ 2 * r * (1 - r ^ 2) ^ α := mul_nonneg (by positivity) h1r_nn
  have halg : r * ((1 - r ^ 2) ^ α * (2 * π * Real.circleAverage (fun z ↦ ‖f₀ z‖ ^ p) 0 r)) =
      π * (2 * r * (1 - r ^ 2) ^ α * ‖f₀ 0‖ ^ p +
        (p ^ 2 / 2) * (2 * r * (1 - r ^ 2) ^ α *
          ∫ z in ball (0 : ℂ) r,
            ‖f₀ z‖ ^ (p - 2) * ‖deriv f₀ z‖ ^ 2 * Real.log (r / ‖z‖) ∂diskAreaMeasure)) := by
    rw [havg_eq]; ring
  rw [halg, ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_add (mul_nonneg h2r_nn (Real.rpow_nonneg (norm_nonneg _) _))
      (mul_nonneg (by positivity) (mul_nonneg h2r_nn hint_ball_nn)),
    ENNReal.ofReal_mul (show 0 ≤ p ^ 2 / 2 by positivity)]
  congr 3
  rw [← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_hardyStein_ball hf₀_diff hp hr0 hr1).const_mul (2 * r * (1 - r ^ 2) ^ α))
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ by
        by_cases hz0 : z = 0
        · subst hz0; simp
        · exact mul_nonneg h2r_nn
            (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
              (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hz0)).mpr
                (mem_ball_zero_iff.mp hz).le))))]

private lemma lintegral_swap_hardySteinKernel {f₀ : ℂ → ℂ} {p α : ℝ} (hα : -1 < α)
    (H : ℝ → ℂ → ℝ≥0∞)
    (hH_def : H = fun r z ↦ (ball (0 : ℂ) r).indicator
      (fun w ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α *
        (‖f₀ w‖ ^ (p - 2) * ‖deriv f₀ w‖ ^ 2 * Real.log (r / ‖w‖)))) z)
    (hH_meas : Measurable (Function.uncurry H)) :
    ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ z, H r z ∂diskAreaMeasure =
      ∫⁻ z, ENNReal.ofReal (‖f₀ z‖ ^ (p - 2) * ‖deriv f₀ z‖ ^ 2 *
        hardySteinKernel α ‖z‖) ∂diskAreaMeasure := by
  subst hH_def
  rw [lintegral_lintegral_swap hH_meas.aemeasurable]
  refine lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ ?_)
  dsimp only
  by_cases hz0 : z = 0
  · subst hz0
    have h0 : ∀ r ∈ Ioo (0 : ℝ) 1, (ball (0 : ℂ) r).indicator
        (fun w ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α *
          (‖f₀ w‖ ^ (p - 2) * ‖deriv f₀ w‖ ^ 2 * Real.log (r / ‖w‖)))) 0 = 0 :=
      fun r hr ↦ by simp [hr.1]
    rw [setLIntegral_congr_fun measurableSet_Ioo h0, lintegral_zero]
    have hk0 : hardySteinKernel α 0 = 0 := by simp [hardySteinKernel_def]
    rw [norm_zero, hk0, mul_zero, ENNReal.ofReal_zero]
  · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hzn_lt1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    let c : ℝ := ‖f₀ z‖ ^ (p - 2) * ‖deriv f₀ z‖ ^ 2
    have hc_nn : 0 ≤ c := mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)
    have hz_eval : ∫⁻ r in Ioo (0 : ℝ) 1, (ball (0 : ℂ) r).indicator
        (fun w ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α *
          (‖f₀ w‖ ^ (p - 2) * ‖deriv f₀ w‖ ^ 2 * Real.log (r / ‖w‖)))) z =
        ∫⁻ r in Ioo ‖z‖ 1,
          ENNReal.ofReal (c * (2 * r * (1 - r ^ 2) ^ α * Real.log (r / ‖z‖))) := by
      have hinter : Ioo ‖z‖ 1 ∩ Ioo (0 : ℝ) 1 = Ioo ‖z‖ 1 :=
        inter_eq_left.mpr (Ioo_subset_Ioo_left hzn_pos.le)
      rw [← hinter, ← setLIntegral_indicator measurableSet_Ioo]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      by_cases hzr : ‖z‖ < r
      · have hmem : r ∈ Ioo ‖z‖ 1 := ⟨hzr, hr.2⟩
        have hzball : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hzr
        rw [indicator_of_mem hmem, indicator_of_mem hzball]
        congr 1; dsimp only [c]; ring
      · have hnotmem : r ∉ Ioo ‖z‖ 1 := fun hm ↦ hzr hm.1
        have hnotball : z ∉ ball (0 : ℂ) r := fun hb ↦ hzr (mem_ball_zero_iff.mp hb)
        rw [indicator_of_notMem hnotmem, indicator_of_notMem hnotball]
    have hker_int : IntegrableOn
        (fun r : ℝ ↦ c * (2 * r * (1 - r ^ 2) ^ α * Real.log (r / ‖z‖))) (Ioo ‖z‖ 1) volume :=
      (integrableOn_hardySteinKernel hα hzn_pos hzn_lt1).const_mul c
    rw [hz_eval, ← ofReal_integral_eq_lintegral_ofReal hker_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by
        have hr_pos : 0 < r := hzn_pos.trans hr.1
        exact mul_nonneg hc_nn (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by nlinarith [hr_pos, hr.2]) α))
          (Real.log_nonneg ((one_le_div hzn_pos).mpr hr.1.le)))),
      integral_const_mul, ← hardySteinKernel_def]

/-- **Exact `ℝ≥0∞` Hardy--Stein identity on `weightedDiskAreaMeasure α`.**
For any holomorphic function `f : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1`, `1 ≤ p`, and `-1 < α`,
$$\int_{\mathbb{D}} \|f(z)\|_e^p\,\mathrm{d}A_\alpha(z)
  = \frac{1}{\alpha + 1} \|f(0)\|_e^p + \frac{p^2}{2} \int_{\mathbb{D}}
    \|f(z)\|_e^{p - 2} \|f'(z)\|_e^2 K_\alpha(\|z\|)\,\mathrm{d}A(z).$$ -/
theorem lintegral_weightedDiskAreaMeasure_eq_hardySteinKernel {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α) :
    ∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ENNReal.ofReal (1 / (α + 1)) * ‖f 0‖ₑ ^ p +
        ENNReal.ofReal (p ^ 2 / 2) *
          ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 *
            hardySteinKernel α ‖z‖) ∂diskAreaMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let f₀ : ℂ → ℂ := (ball (0 : ℂ) 1).indicator f
  have hf₀_diff : DifferentiableOn ℂ f₀ (ball (0 : ℂ) 1) :=
    hf.congr fun _ hz ↦ indicator_of_mem hz f
  have hf₀_meas : Measurable f₀ := by
    classical
    have hm := hf.continuousOn.measurable_piecewise (g := 0) continuousOn_const
      isOpen_ball.measurableSet
    rwa [piecewise_eq_indicator] at hm
  have hderiv_eq : EqOn (deriv f₀) (deriv f) (ball (0 : ℂ) 1) := fun z hz ↦ by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact indicator_of_mem hw f
  have hlhs_congr : ∫⁻ z, ‖f z‖ₑ ^ p ∂weightedDiskAreaMeasure α =
      ∫⁻ z, ‖f₀ z‖ₑ ^ p ∂weightedDiskAreaMeasure α :=
    lintegral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by simp [f₀, hz])
  have hrhs_congr :
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 *
          hardySteinKernel α ‖z‖) ∂diskAreaMeasure =
        ∫⁻ z, ENNReal.ofReal (‖f₀ z‖ ^ (p - 2) * ‖deriv f₀ z‖ ^ 2 *
          hardySteinKernel α ‖z‖) ∂diskAreaMeasure :=
    lintegral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun z hz ↦ by
      simp [f₀, hz, hderiv_eq hz])
  have hf0_zero : f 0 = f₀ 0 := by simp [f₀, mem_ball_self zero_lt_one]
  rw [hlhs_congr, hrhs_congr, hf0_zero]
  have hw_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α)) :=
    ((continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const α).ennreal_ofReal
  have hg_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * ‖f₀ z‖ₑ ^ p) :=
    hw_meas.mul (hf₀_meas.eNorm.pow_const p)
  rw [weightedDiskAreaMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hw_meas.aemeasurable
    (hf₀_meas.eNorm.pow_const p).aemeasurable]
  change ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α) * ‖f₀ z‖ₑ ^ p ∂diskAreaMeasure = _
  rw [lintegral_diskAreaMeasure_eq_polar _ hg_meas]
  let H : ℝ → ℂ → ℝ≥0∞ := fun r z ↦
    (ball (0 : ℂ) r).indicator
      (fun w ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α *
        (‖f₀ w‖ ^ (p - 2) * ‖deriv f₀ w‖ ^ 2 * Real.log (r / ‖w‖)))) z
  have hH_meas : Measurable (Function.uncurry H) := by
    have hset_open : IsOpen {p : ℝ × ℂ | ‖p.2‖ < p.1} :=
      isOpen_lt (continuous_norm.comp continuous_snd) continuous_fst
    have hfun_meas : Measurable (fun q : ℝ × ℂ ↦
        ENNReal.ofReal (2 * q.1 * (1 - q.1 ^ 2) ^ α *
          (‖f₀ q.2‖ ^ (p - 2) * ‖deriv f₀ q.2‖ ^ 2 * Real.log (q.1 / ‖q.2‖)))) :=
      ((((measurable_const.mul measurable_fst).mul
        ((measurable_const.sub (measurable_fst.pow_const 2)).pow_const α)).mul
        ((((hf₀_meas.comp measurable_snd).norm.pow_const (p - 2)).mul
          (((measurable_deriv f₀).comp measurable_snd).norm.pow_const 2)).mul
          (Real.measurable_log.comp
            (measurable_fst.div (continuous_norm.measurable.comp measurable_snd))))).ennreal_ofReal)
    have heq_H : Function.uncurry H = {p : ℝ × ℂ | ‖p.2‖ < p.1}.indicator (fun q : ℝ × ℂ ↦
        ENNReal.ofReal (2 * q.1 * (1 - q.1 ^ 2) ^ α *
          (‖f₀ q.2‖ ^ (p - 2) * ‖deriv f₀ q.2‖ ^ 2 * Real.log (q.1 / ‖q.2‖)))) := by
      funext ⟨r, z⟩
      by_cases h : ‖z‖ < r <;> simp [Function.uncurry, H, h]
    rw [heq_H]
    exact hfun_meas.indicator hset_open.measurableSet
  have hinner_meas : Measurable (fun r : ℝ ↦ ∫⁻ z, H r z ∂diskAreaMeasure) :=
    hH_meas.lintegral_prod_right'
  have hlhs_step :
      ENNReal.ofReal π⁻¹ * ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖f₀ (circleMap 0 r θ)‖ₑ ^ p =
        (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * ‖f₀ 0‖ ^ p)) +
          ENNReal.ofReal (p ^ 2 / 2) *
            ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ z, H r z ∂diskAreaMeasure := by
    have hcongr_r : ∫⁻ r in Ioo (0 : ℝ) 1,
          ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
            ENNReal.ofReal ((1 - ‖circleMap 0 r θ‖ ^ 2) ^ α) * ‖f₀ (circleMap 0 r θ)‖ₑ ^ p =
        ENNReal.ofReal π *
          ∫⁻ r in Ioo (0 : ℝ) 1,
            (ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * ‖f₀ 0‖ ^ p) +
              ENNReal.ofReal (p ^ 2 / 2) * ∫⁻ z, H r z ∂diskAreaMeasure) := by
      have hm_sum : Measurable (fun r : ℝ ↦
          ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * ‖f₀ 0‖ ^ p) +
            ENNReal.ofReal (p ^ 2 / 2) * ∫⁻ z, H r z ∂diskAreaMeasure) :=
        ((((continuous_const.mul continuous_id).measurable.mul
          ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)).mul
          measurable_const).ennreal_ofReal).add (measurable_const.mul hinner_meas)
      rw [← lintegral_const_mul _ hm_sum]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      rw [lintegral_theta_circleAverage_hardyStein hf₀_diff hp hr.1 hr.2]
      congr 3
      exact (lintegral_indicator isOpen_ball.measurableSet _).symm
    have hm_rhs2 : Measurable (fun r : ℝ ↦
        ENNReal.ofReal (p ^ 2 / 2) * ∫⁻ z, H r z ∂diskAreaMeasure) :=
      measurable_const.mul hinner_meas
    rw [hcongr_r, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr Real.pi_pos).le,
      inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul,
      lintegral_add_right _ hm_rhs2, lintegral_const_mul _ hinner_meas]
  rw [hlhs_step]
  have hfirst : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * ‖f₀ 0‖ ^ p) =
      ENNReal.ofReal (1 / (α + 1)) * ‖f₀ 0‖ₑ ^ p := by
    have hcongr1 : ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α * ‖f₀ 0‖ ^ p) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α) * ‖f₀ 0‖ₑ ^ p :=
      setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
        have hnn : 0 ≤ 2 * r * (1 - r ^ 2) ^ α :=
          mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)
        rw [ENNReal.ofReal_mul hnn, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hm_w : Measurable (fun r : ℝ ↦ ENNReal.ofReal (2 * r * (1 - r ^ 2) ^ α)) :=
      (((continuous_const.mul continuous_id).measurable.mul
        ((continuous_const.sub (continuous_pow 2)).measurable.pow_const α)).ennreal_ofReal)
    rw [hcongr1, lintegral_mul_const _ hm_w, setLIntegral_two_mul_r_mul_one_sub_sq_rpow hα, one_div]
  rw [hfirst, lintegral_swap_hardySteinKernel hα H rfl hH_meas]

private lemma lintegral_hardySteinKernel_in_lt_top {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α)
    (hne0_disk : ∀ᵐ z ∂diskAreaMeasure, z ≠ 0) :
    ∫⁻ z in ball (0 : ℂ) (1 / 2),
      ENNReal.ofReal (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * hardySteinKernel α ‖z‖)
      ∂diskAreaMeasure < ∞ := by
  have hα1 : 0 < α + 1 := by linarith
  have hfull_w := integrableOn_radial_weight hα
  have hfull_eq : ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α = (α + 1)⁻¹ := by
    have hl := setLIntegral_two_mul_r_mul_one_sub_sq_rpow hα
    have hof := ofReal_integral_eq_lintegral_ofReal hfull_w
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α))
    rw [hl] at hof
    have h_int_nn : 0 ≤ ∫ r in Ioo (0 : ℝ) 1, 2 * r * (1 - r ^ 2) ^ α :=
      setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α)
    have hto := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal h_int_nn, ENNReal.toReal_ofReal (inv_nonneg.mpr hα1.le)] at hto
  have hker_bound : ∀ z ∈ ball (0 : ℂ) (1 / 2), z ≠ 0 →
      hardySteinKernel α ‖z‖ ≤ (α + 1)⁻¹ * Real.log (1 / ‖z‖) := fun z hz hz0 ↦ by
    have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hρ1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz).trans (by norm_num)
    rw [hardySteinKernel_def]
    have hbase_int := hfull_w.mono_set (Ioo_subset_Ioo_left hρ0.le)
    have hmono := setIntegral_mono_on (integrableOn_hardySteinKernel hα hρ0 hρ1)
      (hbase_int.mul_const (Real.log (1 / ‖z‖))) measurableSet_Ioo fun r hr ↦ by
        have hr_pos : 0 < r := hρ0.trans hr.1
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hr_pos hρ0) (div_le_div_of_nonneg_right hr.2.le hρ0.le))
          (mul_nonneg (by positivity) (Real.rpow_nonneg (by nlinarith [hr_pos, hr.2]) α))
    rw [integral_mul_const] at hmono
    have hmass_le : ∫ r in Ioo ‖z‖ 1, 2 * r * (1 - r ^ 2) ^ α ≤ (α + 1)⁻¹ :=
      (setIntegral_mono_set hfull_w
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          mul_nonneg (by linarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) α))
        (Eventually.of_forall (Ioo_subset_Ioo_left hρ0.le))).trans_eq hfull_eq
    exact hmono.trans (mul_le_mul_of_nonneg_right hmass_le
      (Real.log_nonneg ((one_le_div hρ0).mpr hρ1.le)))
  have hint1 := integrableOn_hardyStein_rpow_ball hf hp zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hint1_disk : IntegrableOn
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (1 : ℝ))
      (ball (0 : ℂ) (1 / 2)) diskAreaMeasure := by
    rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
      Measure.restrict_restrict isOpen_ball.measurableSet,
      inter_eq_left.mpr (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))]
    exact hint1.smul_measure ENNReal.ofReal_ne_top
  have hle_in : ∫⁻ z in ball (0 : ℂ) (1 / 2),
      ENNReal.ofReal (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * hardySteinKernel α ‖z‖)
      ∂diskAreaMeasure ≤
      ENNReal.ofReal (α + 1)⁻¹ *
        ∫⁻ z in ball (0 : ℂ) (1 / 2), ‖‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 *
          Real.log (1 / ‖z‖) ^ (1 : ℝ)‖ₑ ∂diskAreaMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' isOpen_ball.measurableSet ?_
    filter_upwards [hne0_disk] with z hz0 hz_in
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα1.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hρ0 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hρ1 : ‖z‖ < 1 := (mem_ball_zero_iff.mp hz_in).trans (by norm_num)
    have hlog_nn : 0 ≤ Real.log (1 / ‖z‖) := Real.log_nonneg ((one_le_div hρ0).mpr hρ1.le)
    have hrhs_nn : 0 ≤ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (1 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
        (Real.rpow_nonneg hlog_nn _)
    rw [Real.norm_of_nonneg hrhs_nn, Real.rpow_one]
    calc ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * hardySteinKernel α ‖z‖
        ≤ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * ((α + 1)⁻¹ * Real.log (1 / ‖z‖)) :=
          mul_le_mul_of_nonneg_left (hker_bound z hz_in hz0)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      _ = (α + 1)⁻¹ * (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖)) := by ring
  exact hle_in.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hint1_disk.2)

/-- **Weighted Bergman Hardy--Stein Membership Criterion**.
Let `f : ℂ → ℂ` be holomorphic on `Metric.ball (0 : ℂ) 1`, with `1 ≤ p` and `-1 < α`. Then `f`
belongs to $L^p(\mathbb{D}, \mathrm{d}A_\alpha)$
(`MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α)`) if and only if the Hardy--Stein
integrand
$$z \mapsto \|f(z)\|^{p - 2} \|f'(z)\|^2 \left(\log\frac{1}{\|z\|}\right)^{\alpha + 2}$$
is integrable with respect to `Complex.diskAreaMeasure`. -/
theorem memLp_weightedDiskAreaMeasure_iff_integrable_hardyStein {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {p α : ℝ} (hp : 1 ≤ p) (hα : -1 < α) :
    MemLp f (ENNReal.ofReal p) (weightedDiskAreaMeasure α) ↔
      Integrable
        (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (α + 2))
        diskAreaMeasure := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hα2 : 0 < α + 2 := by linarith
  have hf_meas : AEStronglyMeasurable f (weightedDiskAreaMeasure α) :=
    aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn hf.continuousOn
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hp_ne0,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf_meas,
    ENNReal.toReal_ofReal hp0.le, one_div,
    ENNReal.rpow_lt_top_iff_of_pos (inv_pos.mpr hp0),
    lintegral_weightedDiskAreaMeasure_eq_hardySteinKernel hf hp hα,
    ENNReal.add_lt_top]
  have hterm0_lt : ENNReal.ofReal (1 / (α + 1)) * ‖f 0‖ₑ ^ p < ∞ := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [and_iff_right hterm0_lt, ENNReal.mul_lt_top_iff]
  have hp2_pos : 0 < ENNReal.ofReal (p ^ 2 / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  have hker_lt_iff :
      (ENNReal.ofReal (p ^ 2 / 2) < ∞ ∧
        ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 *
          hardySteinKernel α ‖z‖) ∂diskAreaMeasure < ∞) ∨
      ENNReal.ofReal (p ^ 2 / 2) = 0 ∨
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 *
          hardySteinKernel α ‖z‖) ∂diskAreaMeasure = 0 ↔
      ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 *
          hardySteinKernel α ‖z‖) ∂diskAreaMeasure < ∞ := by
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨ENNReal.ofReal_lt_top, h⟩⟩
    rcases h with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hp2_pos.ne'
    · rw [h0]; exact ENNReal.zero_lt_top
  rw [hker_lt_iff]
  let A_in : Set ℂ := ball (0 : ℂ) (1 / 2)
  let A_out : Set ℂ := A_inᶜ
  have hA_meas : MeasurableSet A_in := isOpen_ball.measurableSet
  let I_ker : ℂ → ℝ := fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * hardySteinKernel α ‖z‖
  let I_log : ℂ → ℝ := fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (α + 2)
  have hI_log_asm : AEStronglyMeasurable I_log diskAreaMeasure := by
    rw [diskAreaMeasure_def]
    exact (aestronglyMeasurable_hardyStein_fun hf p
      ((Real.measurable_log.comp (measurable_const.div continuous_norm.measurable)).pow_const
        (α + 2)) Subset.rfl isOpen_ball.measurableSet).smul_measure _
  have hne0_disk : ∀ᵐ z ∂diskAreaMeasure, z ≠ 0 := by
    rw [ae_iff, diskAreaMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' isOpen_ball.measurableSet]
    have hsub : {z : ℂ | ¬z ≠ 0} ∩ ball (0 : ℂ) 1 ⊆ {(0 : ℂ)} := fun z hz ↦ by simpa using hz.1
    rw [measure_mono_null hsub (measure_singleton 0), mul_zero]
  have hI_log_nn : ∀ᵐ z ∂diskAreaMeasure, 0 ≤ I_log z := by
    filter_upwards [ae_mem_ball_diskAreaMeasure, hne0_disk] with z hz hz0
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      (Real.rpow_nonneg (Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hz0)).mpr
        (mem_ball_zero_iff.mp hz).le)) _)
  have hint_iff_lint : Integrable I_log diskAreaMeasure ↔
      ∫⁻ z, ENNReal.ofReal (I_log z) ∂diskAreaMeasure < ∞ := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨hI_log_asm, ?_⟩⟩
    · have hcongr : ∫⁻ z, ENNReal.ofReal (I_log z) ∂diskAreaMeasure =
          ∫⁻ z, ‖I_log z‖ₑ ∂diskAreaMeasure :=
        lintegral_congr_ae (hI_log_nn.mono fun z hz ↦ (Real.eNorm_of_nonneg hz).symm)
      rw [hcongr]; exact h.2
    · rw [HasFiniteIntegral]
      have hcongr : ∫⁻ z, ‖I_log z‖ₑ ∂diskAreaMeasure =
          ∫⁻ z, ENNReal.ofReal (I_log z) ∂diskAreaMeasure :=
        lintegral_congr_ae (hI_log_nn.mono fun z hz ↦ Real.eNorm_of_nonneg hz)
      rwa [hcongr]
  rw [hint_iff_lint]
  have hsplit_ker : ∫⁻ z, ENNReal.ofReal (I_ker z) ∂diskAreaMeasure =
      (∫⁻ z in A_in, ENNReal.ofReal (I_ker z) ∂diskAreaMeasure) +
      (∫⁻ z in A_out, ENNReal.ofReal (I_ker z) ∂diskAreaMeasure) :=
    (lintegral_add_compl _ hA_meas).symm
  have hsplit_log : ∫⁻ z, ENNReal.ofReal (I_log z) ∂diskAreaMeasure =
      (∫⁻ z in A_in, ENNReal.ofReal (I_log z) ∂diskAreaMeasure) +
      (∫⁻ z in A_out, ENNReal.ofReal (I_log z) ∂diskAreaMeasure) :=
    (lintegral_add_compl _ hA_meas).symm
  have hlog_in_lt : ∫⁻ z in A_in, ENNReal.ofReal (I_log z) ∂diskAreaMeasure < ∞ := by
    have hint_vol := integrableOn_hardyStein_rpow_ball hf hp hα2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hint_disk : IntegrableOn I_log A_in diskAreaMeasure := by
      rw [IntegrableOn, diskAreaMeasure_def, Measure.restrict_smul,
        Measure.restrict_restrict hA_meas,
        inter_eq_left.mpr (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))]
      exact hint_vol.smul_measure ENNReal.ofReal_ne_top
    have hle_norm : ∀ z : ℂ, ENNReal.ofReal (I_log z) ≤ ‖I_log z‖ₑ := fun z ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (lintegral_mono hle_norm).trans_lt hint_disk.2
  have hker_in_lt := lintegral_hardySteinKernel_in_lt_top hf hp hα hne0_disk
  let C_up : ℝ := (3 * (2 : ℝ) ^ (α + 1)) / ((α + 1) * (α + 2))
  let C_dn : ℝ := (3 : ℝ) ^ (-(α + 2)) / ((α + 1) * (α + 2))
  have hα1 : 0 < α + 1 := by linarith
  have hC_up_pos : 0 < C_up := by dsimp [C_up]; positivity
  have hC_dn_pos : 0 < C_dn := by dsimp [C_dn]; positivity
  have hout_le : ∫⁻ z in A_out, ENNReal.ofReal (I_ker z) ∂diskAreaMeasure ≤
      ENNReal.ofReal C_up * ∫⁻ z in A_out, ENNReal.ofReal (I_log z) ∂diskAreaMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hA_meas.compl ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hzB hz_out
    have hρ_lo : 1 / 3 ≤ ‖z‖ := by
      have hhalf : 1 / 2 ≤ ‖z‖ := not_lt.mp fun hlt ↦ hz_out (mem_ball_zero_iff.mpr hlt)
      linarith
    have hρ1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hzB
    rw [← ENNReal.ofReal_mul hC_up_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk := hardySteinKernel_le hα hρ_lo hρ1
    calc I_ker z = ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * hardySteinKernel α ‖z‖ := rfl
      _ ≤ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * (C_up * Real.log (1 / ‖z‖) ^ (α + 2)) :=
          mul_le_mul_of_nonneg_left hk
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      _ = C_up * I_log z := by dsimp [I_log]; ring
  have hout_ge : ∫⁻ z in A_out, ENNReal.ofReal (I_log z) ∂diskAreaMeasure ≤
      ENNReal.ofReal C_dn⁻¹ * ∫⁻ z in A_out, ENNReal.ofReal (I_ker z) ∂diskAreaMeasure := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hA_meas.compl ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hzB hz_out
    have hρ_lo : 1 / 3 ≤ ‖z‖ := by
      have hhalf : 1 / 2 ≤ ‖z‖ := not_lt.mp fun hlt ↦ hz_out (mem_ball_zero_iff.mpr hlt)
      linarith
    have hρ1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hzB
    rw [← ENNReal.ofReal_mul (inv_pos.mpr hC_dn_pos).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hk := le_hardySteinKernel hα hρ_lo hρ1
    have hk' : Real.log (1 / ‖z‖) ^ (α + 2) ≤ C_dn⁻¹ * hardySteinKernel α ‖z‖ := by
      have hm := mul_le_mul_of_nonneg_left hk (inv_pos.mpr hC_dn_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hC_dn_pos.ne', one_mul] at hm
    calc I_log z = ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (α + 2) := rfl
      _ ≤ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * (C_dn⁻¹ * hardySteinKernel α ‖z‖) :=
          mul_le_mul_of_nonneg_left hk'
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))
      _ = C_dn⁻¹ * I_ker z := by dsimp [I_ker]; ring
  rw [hsplit_ker, hsplit_log, ENNReal.add_lt_top, ENNReal.add_lt_top,
    and_iff_right hker_in_lt, and_iff_right hlog_in_lt]
  exact ⟨fun h ↦ hout_ge.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h ↦ hout_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

/-- For any element `f : DiskWeightedBergmanSpace p α` ($1 \le p$, $-1 < \alpha$), its Hardy--Stein
integrand `z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (α + 2)` is integrable
against `Complex.diskAreaMeasure`. -/
theorem DiskWeightedBergmanSpace.integrable_hardyStein {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (f : DiskWeightedBergmanSpace p α) :
    Integrable
      (fun z ↦ ‖f z‖ ^ (p - 2) * ‖deriv f z‖ ^ 2 * Real.log (1 / ‖z‖) ^ (α + 2))
      diskAreaMeasure :=
  (memLp_weightedDiskAreaMeasure_iff_integrable_hardyStein f.differentiableOn
    (Fact.out : 1 ≤ p) (Fact.out : -1 < α)).mp f.memLp

end HardyStein

end Complex
