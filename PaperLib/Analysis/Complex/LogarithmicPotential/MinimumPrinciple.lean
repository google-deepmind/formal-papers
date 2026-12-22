/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Subharmonic

import PaperLib.Analysis.Complex.LogarithmicPotential.PlanarPotential
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Measure.ResolventTransform
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion

/-!
# Strict Minimum Principle for Logarithmic Potentials Outside Closed Contact Sets

Asymptotics at infinity for logarithmic potentials of compactly supported finite Borel measures on
`ℝ`, Stieltjes–resolvent uniqueness via harmonic inversion at infinity, connectedness of `ℂ \ F`
for proper subsets `F ⊂ ℝ`, global continuity under compact bounded-density domination,
subharmonicity of `-U^\mu` and `U^\nu - U^\mu` for continuous logarithmic potentials, and the
strict minimum principle for `U^\mu - U^\nu` outside closed proper contact sets `F ⊂ ℝ`.

## Main declarations

* `PaperLib.MeasureTheory.tendsto_logPotential_add_measureReal_mul_log_cocompact`:
  `U^\rho(z) + \rho(\mathbb{R}) \log |z| → 0` at infinity for compactly supported finite
  measures on `ℝ`.
* `PaperLib.MeasureTheory.tendsto_logPotential_sub_cocompact`: `U^\nu(z) - U^\mu(z) → 0` at
  infinity for equal-mass compactly supported finite measures on `ℝ`.
* `PaperLib.MeasureTheory.exists_pos_logPotential_sub`: distinct equal-mass compactly supported
  finite measures satisfy `0 < U^\nu(z) - U^\mu(z)` at some `z : ℂ`.
* `PaperLib.MeasureTheory.isPreconnected_compl_ofReal_image`: preconnectedness of `ℂ \ F` for
  every proper subset `F ⊂ ℝ`.
* `PaperLib.MeasureTheory.subharmonicOn_neg_logPotential_of_continuous`,
  `PaperLib.MeasureTheory.subharmonicOn_logPotential_sub_of_continuous_of_le_compl`:
  subharmonicity of `-U^\mu` on `ℂ` and of `U^\nu - U^\mu` on `ℂ \ F` for compactly supported
  finite measures with continuous logarithmic potentials.
* `PaperLib.MeasureTheory.continuous_logPotential_of_le_smul_volume_restrict`: global continuity
  of `U^\mu` on `ℂ` for measures dominated by a scalar multiple of Lebesgue measure on a compact
  set `K ⊆ ℝ`.
* `PaperLib.MeasureTheory.exists_isMinOn_logPotential_sub_of_continuous_of_le_compl`,
  `PaperLib.MeasureTheory.nonempty_and_sInf_lt_logPotential_sub_of_continuous_of_le_compl`:
  attained-minimum and infimum forms of the strict minimum principle for compactly supported finite
  measures with continuous logarithmic potentials.
* `PaperLib.MeasureTheory.exists_isMinOn_logPotential_sub_of_le_compl`,
  `PaperLib.MeasureTheory.nonempty_and_sInf_lt_logPotential_sub_of_le_compl`: attained-minimum and
  infimum forms of the strict minimum principle for compactly supported measures with bounded
  Lebesgue density.

All results are proved under standard Lean axioms.

## References

* Arno B. J. Kuijlaars, *Extremal polynomials on the $n$-grid*, arXiv:2301.01591 (2023) (source
  licensed under CC BY 4.0).
-/

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.Probability
  Topology
open scoped BigOperators ENNReal NNReal Real

namespace PaperLib.MeasureTheory

public section

/-! ### Part 1: Asymptotics at infinity -/

private lemma integrable_neg_log_norm_sub_of_notMem_compact {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {K : Set ℝ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0) {z : ℂ} (hz : z ∉ Complex.ofReal '' K) :
    Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) ρ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) K := fun t ht ↦
    (((ContinuousAt.norm (by fun_prop) : ContinuousAt (fun s : ℝ ↦ ‖z - (s : ℂ)‖) t).log
      (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz ⟨t, ht, h.symm⟩)).ne').neg).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
    -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.mpr hρ] with t ht using hC t ht

/-- For any finite Borel measure `ρ` supported on a compact set `K ⊆ ℝ`,
`logPotential ρ z + ρ.real Set.univ * Real.log ‖z‖ → 0` along `cocompact ℂ`. -/
theorem tendsto_logPotential_add_measureReal_mul_log_cocompact {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] {K : Set ℝ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0) :
    Tendsto (fun z : ℂ ↦ logPotential ρ z + ρ.real Set.univ * Real.log ‖z‖)
      (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hKR : ∀ t ∈ K, |t| ≤ R := fun t ht ↦ by
    have := hR₀ t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left R₀ 1)
  have h_log_tend : Tendsto (fun z : ℂ ↦
      ρ.real Set.univ * max |Real.log (1 - R * ‖z‖⁻¹)| |Real.log (1 + R * ‖z‖⁻¹)|)
      (cocompact ℂ) (𝓝 0) := by
    have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have hinv : Tendsto (fun z : ℂ ↦ R * ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm)
    have hsub1 : Tendsto (fun z : ℂ ↦ 1 - R * ‖z‖⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hadd1 : Tendsto (fun z : ℂ ↦ 1 + R * ‖z‖⁻¹) (cocompact ℂ) (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    have h1 : Tendsto (fun z : ℂ ↦ |Real.log (1 - R * ‖z‖⁻¹)|) (cocompact ℂ) (𝓝 0) := by
      have ht := (Real.continuousAt_log one_ne_zero).abs.tendsto.comp hsub1
      simpa [Function.comp_def] using ht
    have h2 : Tendsto (fun z : ℂ ↦ |Real.log (1 + R * ‖z‖⁻¹)|) (cocompact ℂ) (𝓝 0) := by
      have ht := (Real.continuousAt_log one_ne_zero).abs.tendsto.comp hadd1
      simpa [Function.comp_def] using ht
    simpa using tendsto_const_nhds.mul (h1.max h2)
  have h_bd : ∀ᶠ z : ℂ in cocompact ℂ,
      ‖logPotential ρ z + ρ.real Set.univ * Real.log ‖z‖‖ ≤
        ρ.real Set.univ * max |Real.log (1 - R * ‖z‖⁻¹)| |Real.log (1 + R * ‖z‖⁻¹)| := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (2 * R))]
      with z hz
    have hzR : R < ‖z‖ := by linarith
    have hz_pos : 0 < ‖z‖ := hR_pos.trans hzR
    have hz_notK : z ∉ Complex.ofReal '' K := fun ⟨t, ht, htz⟩ ↦ by
      have htn : ‖z‖ ≤ R := by
        rw [← htz, Complex.norm_real, Real.norm_eq_abs]; exact hKR t ht
      linarith
    let δ : ℝ := max |Real.log (1 - R * ‖z‖⁻¹)| |Real.log (1 + R * ‖z‖⁻¹)|
    have hint_log : Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) ρ :=
      integrable_neg_log_norm_sub_of_notMem_compact hK hρ hz_notK
    have heq : logPotential ρ z + ρ.real Set.univ * Real.log ‖z‖ =
        ∫ t : ℝ, (Real.log ‖z‖ - Real.log ‖z - (t : ℂ)‖) ∂ρ := by
      have hint_sum := integral_add (integrable_const (Real.log ‖z‖)) hint_log
      simp only [logPotential_def, integral_const, smul_eq_mul] at hint_sum ⊢
      have hsub : ∫ t : ℝ, (Real.log ‖z‖ - Real.log ‖z - (t : ℂ)‖) ∂ρ =
          ∫ t : ℝ, (Real.log ‖z‖ + -Real.log ‖z - (t : ℂ)‖) ∂ρ :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [hsub, hint_sum]
      ring
    have hint_sub : Integrable (fun t : ℝ ↦ Real.log ‖z‖ - Real.log ‖z - (t : ℂ)‖) ρ :=
      ((integrable_const (Real.log ‖z‖)).add hint_log).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring)
    rw [heq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hconst : ∫ _t : ℝ, δ ∂ρ = ρ.real Set.univ * δ := by simp [smul_eq_mul, mul_comm]
    rw [← hconst]
    refine integral_mono_ae hint_sub.norm (integrable_const δ) ?_
    filter_upwards [mem_ae_iff.mpr hρ] with t ht
    have htn : ‖(t : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hKR t ht
    have hlo_ratio : 1 - R * ‖z‖⁻¹ ≤ ‖z - (t : ℂ)‖ / ‖z‖ := by
      calc 1 - R * ‖z‖⁻¹ = (‖z‖ - R) / ‖z‖ := by field_simp [hz_pos.ne']
        _ ≤ ‖z - (t : ℂ)‖ / ‖z‖ :=
            div_le_div_of_nonneg_right (by linarith [norm_sub_norm_le z (t : ℂ)]) hz_pos.le
    have hhi_ratio : ‖z - (t : ℂ)‖ / ‖z‖ ≤ 1 + R * ‖z‖⁻¹ := by
      rw [div_le_iff₀ hz_pos, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hz_pos.ne', mul_one]
      exact (norm_sub_le z (t : ℂ)).trans (by linarith)
    have hpos1 : 0 < 1 - R * ‖z‖⁻¹ := by
      rw [sub_pos, show R * ‖z‖⁻¹ = R / ‖z‖ by ring, div_lt_one hz_pos]
      exact hzR
    have hnorm_sub_pos : 0 < ‖z - (t : ℂ)‖ :=
      lt_of_lt_of_le (by linarith) (norm_sub_norm_le z (t : ℂ))
    have hlog_eq : Real.log ‖z‖ - Real.log ‖z - (t : ℂ)‖ =
        -Real.log (‖z - (t : ℂ)‖ / ‖z‖) := by
      rw [Real.log_div hnorm_sub_pos.ne' hz_pos.ne']; ring
    rw [Real.norm_eq_abs, hlog_eq, abs_neg, abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : Real.log (1 - R * ‖z‖⁻¹) ≤ Real.log (‖z - (t : ℂ)‖ / ‖z‖) :=
        Real.log_le_log hpos1 hlo_ratio
      linarith [neg_abs_le (Real.log (1 - R * ‖z‖⁻¹)),
        le_max_left |Real.log (1 - R * ‖z‖⁻¹)| |Real.log (1 + R * ‖z‖⁻¹)|]
    · have h2 : Real.log (‖z - (t : ℂ)‖ / ‖z‖) ≤ Real.log (1 + R * ‖z‖⁻¹) :=
        Real.log_le_log (lt_of_lt_of_le hpos1 hlo_ratio) hhi_ratio
      linarith [le_abs_self (Real.log (1 + R * ‖z‖⁻¹)),
        le_max_right |Real.log (1 - R * ‖z‖⁻¹)| |Real.log (1 + R * ‖z‖⁻¹)|]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h_bd h_log_tend

/-- When `μ` and `ν` are compactly supported finite Borel measures on `ℝ` with equal total mass,
`logPotential ν z - logPotential μ z → 0` along `cocompact ℂ`. -/
theorem tendsto_logPotential_sub_cocompact {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Kμ Kν : Set ℝ}
    (hKμ : IsCompact Kμ) (hKν : IsCompact Kν) (hμ : μ Kμᶜ = 0) (hν : ν Kνᶜ = 0)
    (hmass : μ Set.univ = ν Set.univ) :
    Tendsto (fun z : ℂ ↦ logPotential ν z - logPotential μ z) (cocompact ℂ) (𝓝 0) := by
  have hmass_real : μ.real Set.univ = ν.real Set.univ := by simp [measureReal_def, hmass]
  have hsub := (tendsto_logPotential_add_measureReal_mul_log_cocompact hKν hν).sub
    (tendsto_logPotential_add_measureReal_mul_log_cocompact hKμ hμ)
  rw [sub_self] at hsub
  refine hsub.congr fun z ↦ ?_
  rw [hmass_real]
  ring

/-! ### Part 2: Stieltjes–resolvent uniqueness and positivity of potential differences -/

private lemma neg_log_norm_sub_eq_half_log (x y t : ℝ) :
    -Real.log ‖((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)‖ =
      -(1 / 2 : ℝ) * Real.log ((x - t) ^ 2 + y ^ 2) := by
  have hnsq : ‖((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)‖ ^ 2 = (x - t) ^ 2 + y ^ 2 := by
    have hre : (((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)).re = x - t := by simp
    have him : (((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)).im = y := by simp
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
  have hlog2 : Real.log ((x - t) ^ 2 + y ^ 2) =
      2 * Real.log ‖((x : ℂ) + (y : ℂ) * Complex.I) - (t : ℂ)‖ := by
    rw [← hnsq, Real.log_pow]
    norm_num
  rw [hlog2]
  ring

private lemma hasDerivAt_logPotential_re {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {K : Set ℝ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun x : ℝ ↦ logPotential ρ ((x : ℂ) + (y₀ : ℂ) * Complex.I))
      (resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).re x₀ := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ -(1 / 2 : ℝ) * Real.log ((x - t) ^ 2 + y₀ ^ 2)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ (t - x) / ((t - x) ^ 2 + y₀ ^ 2)
  have hF_eq (x : ℝ) : logPotential ρ ((x : ℂ) + (y₀ : ℂ) * Complex.I) = ∫ t : ℝ, F x t ∂ρ := by
    rw [logPotential_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x y₀ t)
  have hz₀_notK : ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) ∉ Complex.ofReal '' K := fun ⟨t, _, heq⟩ ↦ by
    have h := congrArg Complex.im heq
    simp at h
    exact hy₀.ne' h.symm
  have hint0 : Integrable (fun t : ℝ ↦ F x₀ t) ρ :=
    (integrable_neg_log_norm_sub_of_notMem_compact hK hρ hz₀_notK).congr
      (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x₀ y₀ t)
  have hbound : ∀ᵐ t : ℝ ∂ρ, ∀ x ∈ ball x₀ 1, ‖F' x t‖ ≤ y₀⁻¹ := by
    refine Eventually.of_forall fun t x _ ↦ ?_
    have hden_pos : 0 < (t - x) ^ 2 + y₀ ^ 2 := by positivity
    have hle_sum : |t - x| * y₀ ≤ (t - x) ^ 2 + y₀ ^ 2 := by
      have hsq : 0 ≤ (|t - x| - y₀) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (t - x), abs_nonneg (t - x), hy₀]
    dsimp only [F']
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc |t - x| = |t - x| * y₀ * y₀⁻¹ := by field_simp [hy₀.ne']
      _ ≤ ((t - x) ^ 2 + y₀ ^ 2) * y₀⁻¹ := mul_le_mul_of_nonneg_right hle_sum (by positivity)
      _ = y₀⁻¹ * ((t - x) ^ 2 + y₀ ^ 2) := by ring
  have hdiff : ∀ᵐ t : ℝ ∂ρ, ∀ x ∈ ball x₀ 1, HasDerivAt (F · t) (F' x t) x := by
    refine Eventually.of_forall fun t x _ ↦ ?_
    have hden_pos : 0 < (x - t) ^ 2 + y₀ ^ 2 := by positivity
    have hg := (((hasDerivAt_id x).sub_const t).pow 2).add_const (y₀ ^ 2)
    have hlog := (hg.log hden_pos.ne').const_mul (-(1 / 2 : ℝ))
    refine hlog.congr_deriv ?_
    dsimp only [F', Pi.pow_apply, id_eq]
    rw [show (x - t) ^ 2 + y₀ ^ 2 = (t - x) ^ 2 + y₀ ^ 2 by ring,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
    have hden' : (t - x) ^ 2 + y₀ ^ 2 ≠ 0 := by positivity
    field_simp [hden']
    ring
  have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ F' x₀ t) ρ :=
    (Continuous.div (by fun_prop : Continuous fun t : ℝ ↦ t - x₀)
      (by fun_prop : Continuous fun t : ℝ ↦ (t - x₀) ^ 2 + y₀ ^ 2)
      (fun t ↦ by positivity)).aestronglyMeasurable
  have hderiv : HasDerivAt (fun x : ℝ ↦ ∫ t : ℝ, F x t ∂ρ) (∫ t : ℝ, F' x₀ t ∂ρ) x₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ ↦ y₀⁻¹) (ball_mem_nhds x₀ zero_lt_one)
      (Eventually.of_forall fun x ↦ (Continuous.aestronglyMeasurable
        (continuous_const.mul (Continuous.log (by fun_prop) fun t ↦ by positivity))))
      hint0 hF'_meas hbound (integrable_const y₀⁻¹) hdiff).2
  have hres_re : (resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).re =
      ∫ t : ℝ, F' x₀ t ∂ρ := by
    let z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * Complex.I
    have hint_res : Integrable (resolvent (R := ℝ) z₀) ρ :=
      integrable_resolvent_of_im_ne_zero (by simp [z₀, hy₀.ne'])
    rw [resolventTransform_apply]
    change RCLike.re (∫ t : ℝ, resolvent (R := ℝ) z₀ t ∂ρ) = ∫ t : ℝ, F' x₀ t ∂ρ
    rw [← integral_re hint_res]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hre : (algebraMap ℝ ℂ t - z₀).re = t - x₀ := by simp [z₀]
    have him : (algebraMap ℝ ℂ t - z₀).im = -y₀ := by simp [z₀]
    have hnsq : Complex.normSq (algebraMap ℝ ℂ t - z₀) = (t - x₀) ^ 2 + y₀ ^ 2 := by
      rw [Complex.normSq_apply, hre, him, sq, sq]; ring
    change (resolvent (R := ℝ) z₀ t).re = F' x₀ t
    rw [resolvent, Ring.inverse_eq_inv', Complex.inv_re, hre, hnsq]
  rw [hres_re]
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hF_eq)

private lemma hasDerivAt_logPotential_im {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {K : Set ℝ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0) {x₀ y₀ : ℝ} (hy₀ : 0 < y₀) :
    HasDerivAt (fun y : ℝ ↦ logPotential ρ ((x₀ : ℂ) + (y : ℂ) * Complex.I))
      (-(resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).im) y₀ := by
  let G : ℝ → ℝ → ℝ := fun y t ↦ -(1 / 2 : ℝ) * Real.log ((x₀ - t) ^ 2 + y ^ 2)
  let G' : ℝ → ℝ → ℝ := fun y t ↦ -(y / ((t - x₀) ^ 2 + y ^ 2))
  have hG_eq : ∀ y : ℝ, logPotential ρ ((x₀ : ℂ) + (y : ℂ) * Complex.I) = ∫ t : ℝ, G y t ∂ρ := by
    intro y
    rw [logPotential_def]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x₀ y t)
  have hz₀_notK : ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I) ∉ Complex.ofReal '' K := fun ⟨t, _, heq⟩ ↦ by
    have h := congrArg Complex.im heq
    simp at h
    exact hy₀.ne' h.symm
  have hint0 : Integrable (fun t : ℝ ↦ G y₀ t) ρ :=
    (integrable_neg_log_norm_sub_of_notMem_compact hK hρ hz₀_notK).congr
      (Eventually.of_forall fun t ↦ neg_log_norm_sub_eq_half_log x₀ y₀ t)
  have hF_meas : ∀ᶠ (y : ℝ) in 𝓝 y₀, AEStronglyMeasurable (G y) ρ := by
    filter_upwards [ball_mem_nhds y₀ (half_pos hy₀)] with y hy
    have hy_pos : 0 < y := by rw [mem_ball, Real.dist_eq, abs_lt] at hy; linarith
    exact (continuous_const.mul (Continuous.log (by fun_prop)
      fun t ↦ by positivity)).aestronglyMeasurable
  have hbound : ∀ᵐ t : ℝ ∂ρ, ∀ y ∈ ball y₀ (y₀ / 2), ‖G' y t‖ ≤ (y₀ / 2)⁻¹ := by
    refine Eventually.of_forall fun t y hy ↦ ?_
    have hy_gt : y₀ / 2 < y := by rw [mem_ball, Real.dist_eq, abs_lt] at hy; linarith
    have hy_pos : 0 < y := (half_pos hy₀).trans hy_gt
    have hden_pos : 0 < (t - x₀) ^ 2 + y ^ 2 := by positivity
    dsimp only [G']
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hy_pos, abs_of_pos hden_pos]
    calc y / ((t - x₀) ^ 2 + y ^ 2)
        ≤ y / y ^ 2 := div_le_div_of_nonneg_left hy_pos.le (sq_pos_of_pos hy_pos)
          (by linarith [sq_nonneg (t - x₀)])
      _ = y⁻¹ := by rw [sq, div_mul_cancel_left₀ hy_pos.ne']
      _ ≤ (y₀ / 2)⁻¹ := inv_anti₀ (half_pos hy₀) hy_gt.le
  have hdiff : ∀ᵐ t : ℝ ∂ρ, ∀ y ∈ ball y₀ (y₀ / 2), HasDerivAt (G · t) (G' y t) y := by
    refine Eventually.of_forall fun t y hy ↦ ?_
    have hy_pos : 0 < y := by rw [mem_ball, Real.dist_eq, abs_lt] at hy; linarith
    have hden_pos : 0 < (x₀ - t) ^ 2 + y ^ 2 := by positivity
    have hg := (hasDerivAt_const y ((x₀ - t) ^ 2)).add ((hasDerivAt_id y).pow 2)
    have hlog := (hg.log hden_pos.ne').const_mul (-(1 / 2 : ℝ))
    refine hlog.congr_deriv ?_
    dsimp only [G', Pi.add_apply, Pi.pow_apply, id_eq]
    rw [show (x₀ - t) ^ 2 + y ^ 2 = (t - x₀) ^ 2 + y ^ 2 by ring,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
    have hden' : (t - x₀) ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp [hden']
    ring
  have hG'_meas : AEStronglyMeasurable (fun t : ℝ ↦ G' y₀ t) ρ :=
    (Continuous.neg (Continuous.div continuous_const
      (by fun_prop : Continuous fun t : ℝ ↦ (t - x₀) ^ 2 + y₀ ^ 2)
      (fun t ↦ by positivity))).aestronglyMeasurable
  have hderiv : HasDerivAt (fun y : ℝ ↦ ∫ t : ℝ, G y t ∂ρ) (∫ t : ℝ, G' y₀ t ∂ρ) y₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G')
      (bound := fun _ ↦ (y₀ / 2)⁻¹) (ball_mem_nhds y₀ (half_pos hy₀)) hF_meas hint0
      hG'_meas hbound (integrable_const (y₀ / 2)⁻¹) hdiff).2
  have hres_im : -(resolventTransform ρ ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I)).im =
      ∫ t : ℝ, G' y₀ t ∂ρ := by
    rw [im_resolventTransform, ← integral_neg]
    have hre : ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I).re = x₀ := by simp
    have him : ((x₀ : ℂ) + (y₀ : ℂ) * Complex.I).im = y₀ := by simp
    rw [hre, him]
  rw [hres_im]
  exact hderiv.congr_of_eventuallyEq (Eventually.of_forall hG_eq)

private lemma harmonicOnNhd_integral_log_one_sub_mul {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {K : Set ℝ} (hρ : ρ Kᶜ = 0) {R : ℝ} (hR : 0 < R) (hKR : ∀ t ∈ K, |t| ≤ R) :
    HarmonicOnNhd (fun w : ℂ ↦ ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ρ) (ball (0 : ℂ) R⁻¹) := by
  have hlow {θ : ℝ} (hθ : θ ≤ 1) {w : ℂ} (hw : ‖w‖ ≤ θ * R⁻¹) {t : ℝ} (ht : t ∈ K) :
      1 - θ ≤ ‖1 - (t : ℂ) * w‖ ∧ ‖1 - (t : ℂ) * w‖ ≤ 2 := by
    have htR : ‖(t : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hKR t ht
    have htw : ‖(t : ℂ) * w‖ ≤ θ := by
      calc ‖(t : ℂ) * w‖ = ‖(t : ℂ)‖ * ‖w‖ := norm_mul _ _
        _ ≤ R * (θ * R⁻¹) := mul_le_mul htR hw (norm_nonneg w) hR.le
        _ = θ := by field_simp [hR.ne']
    exact ⟨by linarith [norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w), show ‖(1 : ℂ)‖ = 1 by simp],
      by linarith [norm_sub_le (1 : ℂ) ((t : ℂ) * w), show ‖(1 : ℂ)‖ = 1 by simp]⟩
  have hbd_val {θ : ℝ} (h1θ : 0 < 1 - θ) {w : ℂ} (hw : ‖w‖ ≤ θ * R⁻¹) {t : ℝ} (ht : t ∈ K) :
      ‖Real.log ‖1 - (t : ℂ) * w‖‖ ≤ max |Real.log (1 - θ)| |Real.log 2| := by
    obtain ⟨hl, hu⟩ := hlow (by linarith) hw ht
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [Real.log_le_log h1θ hl, neg_abs_le (Real.log (1 - θ)),
        le_max_left |Real.log (1 - θ)| |Real.log 2|],
      by linarith [Real.log_le_log (h1θ.trans_le hl) hu, le_abs_self (Real.log 2),
        le_max_right |Real.log (1 - θ)| |Real.log 2|]⟩
  have hcont : ContinuousOn (fun w : ℂ ↦ ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ρ)
      (ball (0 : ℂ) R⁻¹) := by
    intro w₀ hw₀
    rw [mem_ball, dist_zero_right] at hw₀
    let r : ℝ := (R⁻¹ - ‖w₀‖) / 2
    let θ : ℝ := (1 + R * ‖w₀‖) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hw₀)
    have hRw₀ : R * ‖w₀‖ < 1 := by
      calc R * ‖w₀‖ < R * R⁻¹ := mul_lt_mul_of_pos_left hw₀ hR
        _ = 1 := mul_inv_cancel₀ hR.ne'
    have h1θ : 0 < 1 - θ := by dsimp [θ]; linarith
    have hθR : θ * R⁻¹ = (R⁻¹ + ‖w₀‖) / 2 := by dsimp [θ]; field_simp [hR.ne']
    let M : ℝ := max |Real.log (1 - θ)| |Real.log 2|
    refine (continuousAt_of_dominated (bound := fun _ ↦ M)
      (Eventually.of_forall fun w ↦ (by fun_prop : Measurable fun t : ℝ ↦
        Real.log ‖1 - (t : ℂ) * w‖).aestronglyMeasurable) ?_ (integrable_const M) ?_
      ).continuousWithinAt
    · filter_upwards [closedBall_mem_nhds w₀ hr] with w hw
      filter_upwards [mem_ae_iff.mpr hρ] with t ht
      have hwn : ‖w‖ ≤ θ * R⁻¹ := by
        rw [hθR]
        rw [mem_closedBall, dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ (R⁻¹ + ‖w₀‖) / 2 := by dsimp [r] at hw; linarith
      exact hbd_val h1θ hwn ht
    · filter_upwards [mem_ae_iff.mpr hρ] with t ht
      have hw₀_le : ‖w₀‖ ≤ θ * R⁻¹ := by rw [hθR]; linarith
      obtain ⟨hl, _⟩ := hlow (by linarith) hw₀_le ht
      exact (ContinuousAt.norm (by fun_prop) : ContinuousAt
        (fun w : ℂ ↦ ‖1 - (t : ℂ) * w‖) w₀).log (h1θ.trans_le hl).ne'
  refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) isOpen_ball hcont
    fun w₀ hw₀ ↦ ?_
  rw [mem_ball, dist_zero_right] at hw₀
  let r : ℝ := (R⁻¹ - ‖w₀‖) / 2
  let θ : ℝ := (1 + R * ‖w₀‖) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hw₀)
  have hRw₀ : R * ‖w₀‖ < 1 := by
    calc R * ‖w₀‖ < R * R⁻¹ := mul_lt_mul_of_pos_left hw₀ hR
      _ = 1 := mul_inv_cancel₀ hR.ne'
  have h1θ : 0 < 1 - θ := by dsimp [θ]; linarith
  have hθR : θ * R⁻¹ = (R⁻¹ + ‖w₀‖) / 2 := by dsimp [θ]; field_simp [hR.ne']
  let M : ℝ := max |Real.log (1 - θ)| |Real.log 2|
  refine Eventually.frequently ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with q hq
  have hpos_vol : 0 < volume.real (ball w₀ q) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume w₀ hq.1).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hpos_vol.ne']
  have hball_R : ∀ w ∈ closedBall w₀ q, ‖w‖ ≤ θ * R⁻¹ := fun w hw ↦ by
    rw [hθR]
    rw [mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
      _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ (R⁻¹ + ‖w₀‖) / 2 := by dsimp [r] at hq; linarith [hq.2]
  have hint_ker (w : ℂ) (hw : ‖w‖ ≤ θ * R⁻¹) :
      Integrable (fun t : ℝ ↦ Real.log ‖1 - (t : ℂ) * w‖) ρ := by
    refine Integrable.of_bound (by fun_prop : Measurable fun t : ℝ ↦
      Real.log ‖1 - (t : ℂ) * w‖).aestronglyMeasurable M ?_
    filter_upwards [mem_ae_iff.mpr hρ] with t ht using hbd_val h1θ hw ht
  have : IsFiniteMeasure (volume.restrict (ball w₀ q)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas_prod : AEStronglyMeasurable (fun p : ℂ × ℝ ↦ Real.log ‖1 - (p.2 : ℂ) * p.1‖)
      ((volume.restrict (ball w₀ q)).prod ρ) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ ↦ Real.log ‖1 - (p.2 : ℂ) * p.1‖).aestronglyMeasurable
  have hint_prod : Integrable (fun p : ℂ × ℝ ↦ Real.log ‖1 - (p.2 : ℂ) * p.1‖)
      ((volume.restrict (ball w₀ q)).prod ρ) := by
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hint_ker y (hball_R y (ball_subset_closedBall hy))
    · refine Integrable.of_bound hmeas_prod.norm.integral_prod_right' (M * ρ.real Set.univ) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint_y := hint_ker y (hball_R y (ball_subset_closedBall hy))
      calc ∫ t : ℝ, ‖Real.log ‖1 - (t : ℂ) * y‖‖ ∂ρ
          ≤ ∫ _t : ℝ, M ∂ρ := by
            refine integral_mono_ae hint_y.norm (integrable_const M) ?_
            filter_upwards [mem_ae_iff.mpr hρ] with t ht
            exact hbd_val h1θ (hball_R y (ball_subset_closedBall hy)) ht
        _ = M * ρ.real Set.univ := by simp [smul_eq_mul, mul_comm]
  calc ∫ y in ball w₀ q, (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * y‖ ∂ρ) ∂volume
      = ∫ t : ℝ, (∫ y in ball w₀ q, Real.log ‖1 - (t : ℂ) * y‖ ∂volume) ∂ρ :=
        integral_integral_swap hint_prod
    _ = ∫ t : ℝ, (volume.real (ball w₀ q) * Real.log ‖1 - (t : ℂ) * w₀‖) ∂ρ := by
        refine integral_congr_ae ?_
        filter_upwards [mem_ae_iff.mpr hρ] with t ht
        have hharm : HarmonicOnNhd (fun y : ℂ ↦ Real.log ‖1 - (t : ℂ) * y‖) (closedBall w₀ q) := by
          intro y hy
          obtain ⟨hl, _⟩ := hlow (by linarith) (hball_R y hy) ht
          have hne : (1 : ℂ) - (t : ℂ) * y ≠ 0 := norm_pos_iff.mp (h1θ.trans_le hl)
          exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).harmonicAt_log_norm hne
        have havg := hharm.setAverage_ball_eq hq.1 (μ := volume)
        rw [setAverage_eq, smul_eq_mul] at havg
        exact (inv_mul_eq_iff_eq_mul₀ hpos_vol.ne').mp havg
    _ = volume.real (ball w₀ q) * ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w₀‖ ∂ρ :=
        integral_const_mul _ _

/-- If `μ` and `ν` are distinct equal-mass compactly supported finite Borel measures on `ℝ`, then
`logPotential ν - logPotential μ` takes a strictly positive value somewhere in `ℂ`. -/
theorem exists_pos_logPotential_sub {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Kμ Kν : Set ℝ}
    (hKμ : IsCompact Kμ) (hKν : IsCompact Kν) (hμ : μ Kμᶜ = 0) (hν : ν Kνᶜ = 0)
    (hmass : μ Set.univ = ν Set.univ) (hne : μ ≠ ν) :
    ∃ z : ℂ, 0 < logPotential ν z - logPotential μ z := by
  by_contra hno
  push Not at hno
  let K : Set ℝ := Kμ ∪ Kν
  have hK : IsCompact K := hKμ.union hKν
  have hμK : μ Kᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hμ
  have hνK : ν Kᶜ = 0 := measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) hν
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hKR : ∀ t ∈ K, |t| ≤ R := fun t ht ↦ by
    have := hR₀ t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left R₀ 1)
  let v : ℂ → ℝ := fun w ↦
    (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂μ) - (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ν)
  have hv_harm : HarmonicOnNhd v (ball (0 : ℂ) R⁻¹) :=
    (harmonicOnNhd_integral_log_one_sub_mul hμK hR_pos hKR).sub
      (harmonicOnNhd_integral_log_one_sub_mul hνK hR_pos hKR)
  have hv0 : v 0 = 0 := by simp [v]
  have hmass_real : μ.real Set.univ = ν.real Set.univ := by simp [measureReal_def, hmass]
  have hv_inv {w : ℂ} (hw_ball : w ∈ ball (0 : ℂ) R⁻¹) (hw0 : w ≠ 0) :
      v w = logPotential ν w⁻¹ - logPotential μ w⁻¹ := by
    rw [mem_ball, dist_zero_right] at hw_ball
    have hwinv_gt : R < ‖w⁻¹‖ := by
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hmul : R * ‖w‖ < 1 := by
        calc R * ‖w‖ < R * R⁻¹ := mul_lt_mul_of_pos_left hw_ball hR_pos
          _ = 1 := mul_inv_cancel₀ hR_pos.ne'
      rw [norm_inv]
      calc R = (R * ‖w‖) * ‖w‖⁻¹ := by field_simp [hw_pos.ne']
        _ < 1 * ‖w‖⁻¹ := mul_lt_mul_of_pos_right hmul (inv_pos.mpr hw_pos)
        _ = ‖w‖⁻¹ := one_mul _
    have hwinv_notK : w⁻¹ ∉ Complex.ofReal '' K := fun ⟨t, ht, htz⟩ ↦ by
      have htn : ‖w⁻¹‖ ≤ R := by rw [← htz, Complex.norm_real, Real.norm_eq_abs]; exact hKR t ht
      linarith
    have hsplit (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρK : ρ Kᶜ = 0) :
        ∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ρ =
          ρ.real Set.univ * Real.log ‖w‖ - logPotential ρ w⁻¹ := by
      have hneg_eq : -logPotential ρ w⁻¹ = ∫ t : ℝ, Real.log ‖w⁻¹ - (t : ℂ)‖ ∂ρ := by
        rw [logPotential_def, ← integral_neg]; simp_rw [neg_neg]
      have hae : (fun t : ℝ ↦ Real.log ‖1 - (t : ℂ) * w‖) =ᵐ[ρ]
          fun t : ℝ ↦ Real.log ‖w‖ + Real.log ‖w⁻¹ - (t : ℂ)‖ := by
        filter_upwards [mem_ae_iff.mpr hρK] with t ht
        have htR : ‖(t : ℂ)‖ ≤ R := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hKR t ht
        have hne_w : w⁻¹ - (t : ℂ) ≠ 0 := fun h ↦ by
          have : ‖w⁻¹‖ = ‖(t : ℂ)‖ := congrArg norm (sub_eq_zero.mp h)
          linarith
        have hfac : (1 : ℂ) - (t : ℂ) * w = w * (w⁻¹ - (t : ℂ)) := by
          rw [mul_sub, mul_inv_cancel₀ hw0, mul_comm (t : ℂ) w]
        rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hw0) (norm_ne_zero_iff.mpr hne_w)]
      have hint_w : Integrable (fun _ : ℝ ↦ Real.log ‖w‖) ρ := integrable_const _
      have hint_ker : Integrable (fun t : ℝ ↦ Real.log ‖w⁻¹ - (t : ℂ)‖) ρ :=
        (integrable_neg_log_norm_sub_of_notMem_compact hK hρK hwinv_notK).neg.congr
          (Eventually.of_forall fun _ ↦ neg_neg _)
      rw [integral_congr_ae hae, integral_add hint_w hint_ker, integral_const, smul_eq_mul,
        ← hneg_eq]
      ring
    rw [show v w = (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂μ) -
        (∫ t : ℝ, Real.log ‖1 - (t : ℂ) * w‖ ∂ν) from rfl, hsplit μ hμK, hsplit ν hνK, hmass_real]
    ring
  have hv_max : IsMaxOn v (ball (0 : ℂ) R⁻¹) 0 := by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    rw [hv0]
    by_cases hw0 : w = 0
    · rw [hw0, hv0]
    · rw [hv_inv hw hw0]; exact hno w⁻¹
  have hv_zero : EqOn v (Function.const ℂ (v 0)) (ball (0 : ℂ) R⁻¹) :=
    TauCeti.eqOn_const_of_harmonicOnNhd_of_isMaxOn_of_isOpen isOpen_ball
      (mem_ball_self (inv_pos.mpr hR_pos)) (convex_ball 0 R⁻¹).isPreconnected hv_harm hv_max
  let z₀ : ℂ := ((2 * R : ℝ) : ℂ) * Complex.I
  have hu_ball : ∀ z ∈ ball z₀ (R / 2), logPotential ν z - logPotential μ z = 0 := by
    intro z hz
    have hz_ball : ‖z - z₀‖ < R / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have hzn : (3 / 2 : ℝ) * R < ‖z‖ := by
      have htri : ‖z₀‖ - ‖z - z₀‖ ≤ ‖z‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le z₀ (z₀ - z)
      have hz₀n : ‖z₀‖ = 2 * R := by
        simp [z₀, abs_of_pos hR_pos]
      linarith
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hinv_ball : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
      rw [mem_ball, dist_zero_right, norm_inv]
      exact inv_strictAnti₀ hR_pos (by linarith)
    have h := hv_zero hinv_ball
    rw [hv0, Function.const_apply, hv_inv hinv_ball (inv_ne_zero hz0), inv_inv] at h
    exact h
  have hres_ball : ∀ z ∈ ball z₀ (R / 2), resolventTransform ν z = resolventTransform μ z := by
    intro z hz
    have hz_ball : ‖z - z₀‖ < R / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    have hzim : 0 < z.im := by
      have him : |(z - z₀).im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm _
      have him' : |z.im - 2 * R| ≤ ‖z - z₀‖ := by simpa [z₀] using him
      linarith [(abs_le.mp (him'.trans hz_ball.le)).1]
    have hz_re_im : (z.re : ℂ) + (z.im : ℂ) * Complex.I ∈ ball z₀ (R / 2) := by
      rwa [Complex.re_add_im]
    have hre_ev : (fun x : ℝ ↦ logPotential ν ((x : ℂ) + (z.im : ℂ) * Complex.I) -
        logPotential μ ((x : ℂ) + (z.im : ℂ) * Complex.I)) =ᶠ[𝓝 z.re] 0 := by
      have hcont_line : Continuous (fun x : ℝ ↦ (x : ℂ) + (z.im : ℂ) * Complex.I) := by fun_prop
      have hpre := hcont_line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz_re_im)
      filter_upwards [hpre] with x hx
      exact hu_ball _ hx
    have hre_deriv0 : HasDerivAt (fun x : ℝ ↦
        logPotential ν ((x : ℂ) + (z.im : ℂ) * Complex.I) -
          logPotential μ ((x : ℂ) + (z.im : ℂ) * Complex.I)) 0 z.re :=
      (hasDerivAt_const z.re (0 : ℝ)).congr_of_eventuallyEq hre_ev
    have hre_deriv := (hasDerivAt_logPotential_re (x₀ := z.re) hKν hν hzim).sub
      (hasDerivAt_logPotential_re (x₀ := z.re) hKμ hμ hzim)
    have hre_eq : (resolventTransform ν z).re = (resolventTransform μ z).re := by
      have hd := hre_deriv.unique hre_deriv0
      rw [Complex.re_add_im] at hd
      linarith
    have him_ev : (fun y : ℝ ↦ logPotential ν ((z.re : ℂ) + (y : ℂ) * Complex.I) -
        logPotential μ ((z.re : ℂ) + (y : ℂ) * Complex.I)) =ᶠ[𝓝 z.im] 0 := by
      have hcont_line : Continuous (fun y : ℝ ↦ (z.re : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      have hpre := hcont_line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz_re_im)
      filter_upwards [hpre] with y hy
      exact hu_ball _ hy
    have him_deriv0 : HasDerivAt (fun y : ℝ ↦
        logPotential ν ((z.re : ℂ) + (y : ℂ) * Complex.I) -
          logPotential μ ((z.re : ℂ) + (y : ℂ) * Complex.I)) 0 z.im :=
      (hasDerivAt_const z.im (0 : ℝ)).congr_of_eventuallyEq him_ev
    have him_deriv := (hasDerivAt_logPotential_im (x₀ := z.re) (y₀ := z.im) hKν hν hzim).sub
      (hasDerivAt_logPotential_im (x₀ := z.re) (y₀ := z.im) hKμ hμ hzim)
    have him_eq : (resolventTransform ν z).im = (resolventTransform μ z).im := by
      have hd := him_deriv.unique him_deriv0
      rw [Complex.re_add_im] at hd
      linarith
    exact Complex.ext hre_eq him_eq
  let UHP : Set ℂ := {z : ℂ | 0 < z.im}
  have hUHP_conn : IsPreconnected UHP := (convex_halfSpace_im_gt 0).isPreconnected
  have han_ρ (ρ : Measure ℝ) [IsFiniteMeasure ρ] : AnalyticOnNhd ℂ (resolventTransform ρ) UHP := by
    refine (isOpen_lt continuous_const Complex.continuous_im).analyticOn_iff_analyticOnNhd.mp
      (analyticOn_resolventTransform.mono ?_)
    rintro z hz ⟨t, _, heq⟩
    have : z.im = 0 := by rw [← heq]; simp
    exact hz.ne' this
  have hmem_z₀ : z₀ ∈ UHP := by simp [UHP, z₀, hR_pos]
  have hev_eq : resolventTransform ν =ᶠ[𝓝 z₀] resolventTransform μ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball z₀ (R / 2), ball_mem_nhds _ (half_pos hR_pos), hres_ball⟩
  have heq_on := (han_ρ ν).eqOn_of_preconnected_of_eventuallyEq (han_ρ μ) hUHP_conn hmem_z₀ hev_eq
  exact hne (Measure.ext_of_resolventTransform fun z hz ↦ (heq_on hz).symm)

/-! ### Part 3: Preconnectedness of `ℂ \ F` for proper subsets `F ⊂ ℝ` -/

/-- For any proper subset `F ⊂ ℝ`, `(Complex.ofReal '' F)ᶜ` is preconnected in `ℂ`. -/
theorem isPreconnected_compl_ofReal_image {F : Set ℝ} (hF : F ≠ Set.univ) :
    IsPreconnected (Complex.ofReal '' F)ᶜ := by
  obtain ⟨x₀, hx₀⟩ : Fᶜ.Nonempty := Set.nonempty_compl.mpr hF
  let Ω : Set ℂ := (Complex.ofReal '' F)ᶜ
  let H_pos : Set ℂ := {w : ℂ | 0 < w.im}
  let H_neg : Set ℂ := {w : ℂ | w.im < 0}
  let L₀ : Set ℂ := {w : ℂ | w.re = x₀}
  have hL₀_conv : Convex ℝ L₀ := by
    intro a ha b hb u v _ _ huv
    dsimp only [L₀] at ha hb ⊢
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rw [ha, hb]
    linear_combination x₀ * huv
  let C₀ : Set ℂ := (H_pos ∪ L₀) ∪ H_neg
  have hC₀_conn : IsPreconnected C₀ := by
    have h1 : IsPreconnected (H_pos ∪ L₀) :=
      (convex_halfSpace_im_gt 0).isPreconnected.union'
        ⟨(x₀ : ℂ) + Complex.I, by simp [H_pos], by simp [L₀]⟩
        hL₀_conv.isPreconnected
    exact h1.union' ⟨(x₀ : ℂ) - Complex.I, Or.inr (by simp [L₀]), by simp [H_neg]⟩
      (convex_halfSpace_im_lt 0).isPreconnected
  have hC₀_sub : C₀ ⊆ Ω := by
    rintro w ((hw | hw) | hw) ⟨t, ht, heq⟩
    · rw [← heq] at hw; simp [H_pos] at hw
    · rw [← heq] at hw
      simp only [L₀, Set.mem_ofPred_eq, Complex.ofReal_re] at hw
      exact hx₀ (hw ▸ ht)
    · rw [← heq] at hw; simp [H_neg] at hw
  let ray : ℂ → Set ℂ := fun z ↦ {w : ℂ | w.re = z.re ∧ 0 ≤ w.im}
  have hray_conv (z : ℂ) : Convex ℝ (ray z) := by
    intro a ha b hb u v hu hv huv
    dsimp only [ray] at ha hb ⊢
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    exact ⟨by rw [ha.1, hb.1]; linear_combination z.re * huv, by nlinarith [ha.2, hb.2]⟩
  let T : Ω → Set ℂ := fun z ↦ if z.val.im = 0 then C₀ ∪ ray z.val else C₀
  have hT_conn (z : Ω) : IsPreconnected (T z) := by
    by_cases him : z.val.im = 0
    · simp only [T, him, ↓reduceIte]
      refine hC₀_conn.union' ⟨z.val + Complex.I, Or.inl (Or.inl (by simp [H_pos, him])), ?_⟩
        (hray_conv z.val).isPreconnected
      simp [ray, him]
    · simp only [T, him, ↓reduceIte]; exact hC₀_conn
  have h_inter : ((x₀ : ℂ) + Complex.I) ∈ ⋂ z : Ω, T z := by
    rw [Set.mem_iInter]
    intro z
    by_cases him : z.val.im = 0
    · simp only [T, him, ↓reduceIte]; exact Or.inl (Or.inl (Or.inl (by simp [H_pos])))
    · simp only [T, him, ↓reduceIte]; exact Or.inl (Or.inl (by simp [H_pos]))
  have h_eq : Ω = ⋃ z : Ω, T z := by
    refine Set.Subset.antisymm (fun w hw ↦ Set.mem_iUnion.mpr ?_) (Set.iUnion_subset fun z ↦ ?_)
    · rcases lt_trichotomy w.im 0 with hlt | heq | hgt
      · have him : w.im ≠ 0 := hlt.ne
        exact ⟨⟨w, hw⟩, by simp [T, him, C₀, H_neg, hlt]⟩
      · exact ⟨⟨w, hw⟩, by
          simp only [T, heq, ↓reduceIte]
          exact Or.inr ⟨rfl, le_of_eq heq.symm⟩⟩
      · have him : w.im ≠ 0 := hgt.ne'
        exact ⟨⟨w, hw⟩, by simp [T, him, C₀, H_pos, hgt]⟩
    · by_cases him : z.val.im = 0
      · simp only [T, him, ↓reduceIte]
        refine Set.union_subset hC₀_sub fun w ⟨hre, him_w⟩ hmem ↦ ?_
        rcases eq_or_lt_of_le him_w with h0 | hpos
        · exact z.property (by rwa [show z.val = w from Complex.ext hre.symm (him.trans h0)])
        · rcases hmem with ⟨t, _, heq⟩; rw [← heq] at hpos; simp at hpos
      · simp only [T, him, ↓reduceIte]; exact hC₀_sub
  change IsPreconnected Ω
  rw [h_eq]
  exact isPreconnected_iUnion ⟨_, h_inter⟩ hT_conn

/-! ### Part 4: Subharmonicity of continuous potentials and compact bounded-density continuity -/

private lemma nullSingletonClass_and_integrable_of_continuous_logPotential {ρ : Measure ℝ}
    [IsFiniteMeasure ρ] {K : Set ℝ} (hK : IsCompact K) (hρ : ρ Kᶜ = 0)
    (hcont : Continuous (logPotential ρ)) :
    NullSingletonClass ρ ∧ ∀ z : ℂ, Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) ρ := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 1
  have hKR : ∀ t ∈ K, |t| ≤ R := fun t ht ↦ by
    have := hR₀ t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left R₀ 1)
  have h_real (x₀ : ℝ) :
      ρ {x₀} = 0 ∧ Integrable (fun t : ℝ ↦ -Real.log ‖(x₀ : ℂ) - (t : ℂ)‖) ρ := by
    let zseq : ℕ → ℂ := fun n ↦ (x₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I
    let L : ℝ := |x₀| + R + 2
    have hL_gt : 1 < L := by dsimp [L]; linarith [abs_nonneg x₀, le_max_right R₀ 1]
    have hlogL_pos : 0 < Real.log L := Real.log_pos hL_gt
    let f : ℕ → ℝ → ℝ := fun n t ↦ -Real.log ‖zseq n - (t : ℂ)‖ + Real.log L
    have hz_notK (n : ℕ) : zseq n ∉ Complex.ofReal '' K := fun ⟨t, _, heq⟩ ↦ by
      have h := congrArg Complex.im heq
      simp only [zseq, Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add] at h
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
    have hf_int (n : ℕ) : Integrable (f n) ρ :=
      (integrable_neg_log_norm_sub_of_notMem_compact hK hρ (hz_notK n)).add (integrable_const _)
    have hf_nonneg (n : ℕ) : ∀ t ∈ K, 0 ≤ f n t := fun t ht ↦ by
      have hdist : ‖zseq n - (t : ℂ)‖ ≤ L := by
        have hinv : (((n : ℝ) + 1)⁻¹ : ℝ) ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        calc ‖zseq n - (t : ℂ)‖
            ≤ ‖(x₀ : ℂ)‖ + ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I‖ + ‖(t : ℂ)‖ := by
              calc ‖((x₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) - (t : ℂ)‖
                  ≤ ‖(x₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I‖ + ‖(t : ℂ)‖ :=
                    norm_sub_le _ _
                _ ≤ (‖(x₀ : ℂ)‖ + ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I‖) + ‖(t : ℂ)‖ :=
                    add_le_add (norm_add_le _ _) le_rfl
          _ ≤ |x₀| + 1 + R := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_real,
                Complex.norm_I, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
              linarith [hKR t ht]
          _ ≤ L := by dsimp [L]; linarith
      have hpos : 0 < ‖zseq n - (t : ℂ)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz_notK n ⟨t, ht, h.symm⟩)
      dsimp only [f]
      linarith [Real.log_le_log hpos hdist]
    have hf_int_eq (n : ℕ) : ∫ t : ℝ, f n t ∂ρ =
        logPotential ρ (zseq n) + ρ.real Set.univ * Real.log L := by
      dsimp only [f]
      rw [integral_add (integrable_neg_log_norm_sub_of_notMem_compact hK hρ (hz_notK n))
        (integrable_const _), ← logPotential_def, integral_const, smul_eq_mul]
    have hz_tend : Tendsto zseq atTop (𝓝 (x₀ : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp hreal).mul_const Complex.I
      simpa [zseq] using tendsto_const_nhds.add h0
    have hpot_tend : Tendsto (fun n ↦ logPotential ρ (zseq n)) atTop
        (𝓝 (logPotential ρ (x₀ : ℂ))) :=
      (hcont.tendsto (x₀ : ℂ)).comp hz_tend
    obtain ⟨N, hN⟩ := (eventually_atTop.mp (hpot_tend.eventually
      (Iio_mem_nhds (lt_add_one (logPotential ρ (x₀ : ℂ))))))
    let B : ℝ := (logPotential ρ (x₀ : ℂ) + 1) + ρ.real Set.univ * Real.log L
    have hf_int_le (n : ℕ) (hn : N ≤ n) : ∫ t : ℝ, f n t ∂ρ ≤ B := by
      rw [hf_int_eq]
      have := hN n hn
      dsimp only [B]
      linarith
    have hzero : ρ {x₀} = 0 := by
      by_contra hne0
      have hpos_r : 0 < ρ.real {x₀} :=
        ENNReal.toReal_pos hne0 (measure_ne_top ρ _)
      have hlog_tend : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) + Real.log L) atTop atTop :=
        (Real.tendsto_log_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_add tendsto_const_nhds
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (hlog_tend.eventually (eventually_gt_atTop (B / ρ.real {x₀})))
      let n : ℕ := max N M
      have h_le : ∫ t in ({x₀} : Set ℝ), f n t ∂ρ ≤ ∫ t : ℝ, f n t ∂ρ :=
        setIntegral_le_integral (hf_int n) (by
          filter_upwards [mem_ae_iff.mpr hρ] with t ht using hf_nonneg n t ht)
      have h_sing : ∫ t in ({x₀} : Set ℝ), f n t ∂ρ =
          ρ.real {x₀} * (Real.log ((n : ℝ) + 1) + Real.log L) := by
        rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
          ← measureReal_def]
        congr 1
        dsimp only [f, zseq]
        have hsub : (x₀ : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I - (x₀ : ℂ) =
            ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) * Complex.I := by ring
        rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹), Real.log_inv, neg_neg]
      have h1 : B < ρ.real {x₀} * (Real.log ((n : ℝ) + 1) + Real.log L) := by
        have hgt := hM n (le_max_right N M)
        exact (div_lt_iff₀ hpos_r).mp hgt |>.trans_eq (mul_comm _ _)
      have h2 := hf_int_le n (le_max_left N M)
      linarith
    refine ⟨hzero, ?_⟩
    let g : ℝ → ℝ := fun t ↦ -Real.log ‖(x₀ : ℂ) - (t : ℂ)‖ + Real.log L
    have hae_K : ∀ᵐ t : ℝ ∂ρ, t ∈ K := mem_ae_iff.mpr hρ
    have hae_ne_x₀ : ∀ᵐ t : ℝ ∂ρ, t ≠ x₀ := ae_iff.mpr (by simpa using hzero)
    have hae_K_ne : ∀ᵐ t : ℝ ∂ρ, t ∈ K ∧ t ≠ x₀ := hae_K.and hae_ne_x₀
    have hnorm_sq (n : ℕ) (t : ℝ) :
        ‖zseq n - (t : ℂ)‖ ^ 2 = (x₀ - t) ^ 2 + (((n : ℝ) + 1)⁻¹) ^ 2 := by
      have hre : (zseq n - (t : ℂ)).re = x₀ - t := by
        simp only [zseq, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
      have him : (zseq n - (t : ℂ)).im = ((n : ℝ) + 1)⁻¹ := by
        simp only [zseq, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add,
          sub_zero]
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him, sq, sq]
    have hmono : ∀ᵐ t : ℝ ∂ρ, Monotone (fun n ↦ ENNReal.ofReal (f n t)) := by
      filter_upwards [hae_K_ne] with t ⟨ht, _⟩ m n hmn
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [f]
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      have hnsq_le : ‖zseq n - (t : ℂ)‖ ^ 2 ≤ ‖zseq m - (t : ℂ)‖ ^ 2 := by
        rw [hnorm_sq, hnorm_sq]
        have hsq : (((n : ℝ) + 1)⁻¹) ^ 2 ≤ (((m : ℝ) + 1)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv 2
        linarith
      have hnorm_le : ‖zseq n - (t : ℂ)‖ ≤ ‖zseq m - (t : ℂ)‖ := by
        nlinarith [norm_nonneg (zseq n - (t : ℂ)), norm_nonneg (zseq m - (t : ℂ))]
      have hpos_n : 0 < ‖zseq n - (t : ℂ)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hz_notK n ⟨t, ht, h.symm⟩)
      linarith [Real.log_le_log hpos_n hnorm_le]
    have htend_ae : ∀ᵐ t : ℝ ∂ρ,
        Tendsto (fun n ↦ ENNReal.ofReal (f n t)) atTop (𝓝 (ENNReal.ofReal (g t))) := by
      filter_upwards [hae_K_ne] with t ⟨_, hne⟩
      have hpos : 0 < ‖(x₀ : ℂ) - (t : ℂ)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (Complex.ofReal_injective h.symm))
      have hnorm_tend : Tendsto (fun n ↦ ‖zseq n - (t : ℂ)‖) atTop (𝓝 ‖(x₀ : ℂ) - (t : ℂ)‖) :=
        (hz_tend.sub tendsto_const_nhds).norm
      have hf_tend : Tendsto (fun n ↦ f n t) atTop (𝓝 (g t)) :=
        ((Real.continuousAt_log hpos.ne').tendsto.comp hnorm_tend).neg.add tendsto_const_nhds
      exact (ENNReal.continuous_ofReal.tendsto (g t)).comp hf_tend
    have hf_meas (n : ℕ) : AEMeasurable (fun t ↦ ENNReal.ofReal (f n t)) ρ :=
      (by fun_prop : Measurable fun t : ℝ ↦ ENNReal.ofReal (f n t)).aemeasurable
    have hlint_tend := lintegral_tendsto_of_tendsto_of_monotone hf_meas hmono htend_ae
    have hlint_le : ∀ n ≥ N, ∫⁻ t : ℝ, ENNReal.ofReal (f n t) ∂ρ ≤ ENNReal.ofReal B := fun n hn ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n) (by
        filter_upwards [mem_ae_iff.mpr hρ] with t ht using hf_nonneg n t ht)]
      exact ENNReal.ofReal_le_ofReal (hf_int_le n hn)
    have hlint_g_le : ∫⁻ t : ℝ, ENNReal.ofReal (g t) ∂ρ ≤ ENNReal.ofReal B :=
      le_of_tendsto hlint_tend (eventually_atTop.mpr ⟨N, hlint_le⟩)
    have hg_nonneg : ∀ᵐ t : ℝ ∂ρ, 0 ≤ g t := by
      filter_upwards [hae_K_ne] with t ⟨ht, hne⟩
      have hpos : 0 < ‖(x₀ : ℂ) - (t : ℂ)‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hne (Complex.ofReal_injective h.symm))
      have hdist : ‖(x₀ : ℂ) - (t : ℂ)‖ ≤ L := by
        calc ‖(x₀ : ℂ) - (t : ℂ)‖ ≤ ‖(x₀ : ℂ)‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
          _ ≤ |x₀| + R := by
              rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
              linarith [hKR t ht]
          _ ≤ L := by dsimp [L]; linarith
      dsimp only [g]
      linarith [Real.log_le_log hpos hdist]
    have hg_int : Integrable g ρ := by
      refine ⟨(by fun_prop : Measurable g).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hcongr : ∫⁻ t : ℝ, ‖g t‖ₑ ∂ρ = ∫⁻ t : ℝ, ENNReal.ofReal (g t) ∂ρ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg_nonneg] with t ht
        rw [Real.eNorm_eq_ofReal ht]
      rw [hcongr]
      exact hlint_g_le.trans_lt ENNReal.ofReal_lt_top
    exact (hg_int.sub (integrable_const (Real.log L))).congr
      (Eventually.of_forall fun t ↦ by simp [g])
  refine ⟨⟨fun x₀ ↦ (h_real x₀).1⟩, fun z ↦ ?_⟩
  rcases eq_or_ne z.im 0 with him | him
  · have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hz]
    exact (h_real z.re).2
  · refine integrable_neg_log_norm_sub_of_notMem_compact hK hρ fun ⟨t, _, heq⟩ ↦ ?_
    have h := congrArg Complex.im heq
    simp only [Complex.ofReal_im] at h
    exact him h.symm

private lemma log_norm_sub_le_setAverage_ball {z₀ a : ℂ} (hza : z₀ ≠ a) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.log ‖z₀ - a‖ ≤ ⨍ y in ball z₀ ρ, Real.log ‖y - a‖ ∂volume := by
  have hxi : a - z₀ ≠ 0 := sub_ne_zero.mpr hza.symm
  have h1 := log_norm_le_logNormBallAvg hρ hxi
  rw [logNormBallAvg_def, norm_sub_rev] at h1
  refine h1.trans_eq ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hmp := measurePreserving_add_right (volume : Measure ℂ) z₀
  have hpre : (fun ζ : ℂ ↦ ζ + z₀) ⁻¹' ball z₀ ρ = ball (0 : ℂ) ρ := by
    ext ζ; simp [Metric.mem_ball, dist_eq_norm]
  have hvol : volume.real (ball (0 : ℂ) ρ) = volume.real (ball z₀ ρ) := by
    simp only [measureReal_def]
    congr 1
    rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
  rw [hvol]
  congr 1
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_right_eq_self (fun y : ℂ ↦ (ball z₀ ρ).indicator (fun w ↦ Real.log ‖w - a‖) y)
      z₀]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  dsimp only
  by_cases hζ : ζ ∈ ball (0 : ℂ) ρ
  · have hζ' : ζ + z₀ ∈ ball z₀ ρ := by rwa [← hpre] at hζ
    rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ']
    congr 2
    ring
  · have hζ' : ζ + z₀ ∉ ball z₀ ρ := fun hm ↦ hζ (by rwa [← hpre])
    rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ']

/-- Subharmonicity of `-logPotential μ` on `ℂ` for any compactly supported finite Borel measure
`μ` on `ℝ` whose logarithmic potential is continuous on `ℂ`. -/
theorem subharmonicOn_neg_logPotential_of_continuous {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hcont : Continuous (logPotential μ)) :
    TauCeti.SubharmonicOn (fun z : ℂ ↦ -logPotential μ z) Set.univ := by
  obtain ⟨hns, hint⟩ := nullSingletonClass_and_integrable_of_continuous_logPotential hK hμ hcont
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 1
  have hKR : ∀ t ∈ K, |t| ≤ R := fun t ht ↦ by
    have := hR₀ t ht
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left R₀ 1)
  refine ⟨hcont.neg.continuousOn, fun z₀ _ ↦ ?_⟩
  refine Eventually.frequently ?_
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hpos_vol : 0 < volume.real (ball z₀ ρ) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume z₀ hρ).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos_vol]
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ ρ).exists_bound_of_continuousOn hcont.continuousOn
  let L : ℝ := ‖z₀‖ + ρ + R + 1
  have hL_ge : 1 ≤ L := by dsimp [L]; linarith [norm_nonneg z₀, hρ.le, le_max_right R₀ 1]
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge
  let M : ℝ := M₀ + 2 * Real.log L * μ.real Set.univ
  have : IsFiniteMeasure (volume.restrict (ball z₀ ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hmeas_prod : AEStronglyMeasurable (fun p : ℂ × ℝ ↦ Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (ball z₀ ρ)).prod μ) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ ↦
      Real.log ‖p.1 - (p.2 : ℂ)‖).aestronglyMeasurable
  have hint_prod : Integrable (fun p : ℂ × ℝ ↦ Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict (ball z₀ ρ)).prod μ) := by
    rw [integrable_prod_iff hmeas_prod]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y _
      exact (hint y).neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)
    · refine Integrable.of_bound hmeas_prod.norm.integral_prod_right' M ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hy_cb : y ∈ closedBall z₀ ρ := ball_subset_closedBall hy
      have hyn : ‖y‖ ≤ ‖z₀‖ + ρ := by
        rw [mem_closedBall, dist_eq_norm] at hy_cb
        calc ‖y‖ = ‖(y - z₀) + z₀‖ := by ring_nf
          _ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + ρ := by linarith
      have hae_ne_y : ∀ᵐ t : ℝ ∂μ, y ≠ (t : ℂ) := by
        rcases eq_or_ne y.im 0 with him | him
        · have hyz : (y.re : ℂ) = y := Complex.ext rfl (by simp [him])
          filter_upwards [Measure.ae_ne μ y.re] with t hne heq
          exact hne (Complex.ofReal_injective (heq.symm.trans hyz.symm))
        · exact Eventually.of_forall fun t heq ↦ him (by rw [heq]; simp)
      have hle_ae : ∀ᵐ t : ℝ ∂μ,
          ‖Real.log ‖y - (t : ℂ)‖‖ ≤ -Real.log ‖y - (t : ℂ)‖ + 2 * Real.log L := by
        filter_upwards [mem_ae_iff.mpr hμ, hae_ne_y] with t ht hne
        have hpos : 0 < ‖y - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hdist : ‖y - (t : ℂ)‖ ≤ L := by
          calc ‖y - (t : ℂ)‖ ≤ ‖y‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖z₀‖ + ρ + R := by
                rw [Complex.norm_real, Real.norm_eq_abs]; linarith [hKR t ht]
            _ ≤ L := by dsimp [L]; linarith
        have hlog_le : Real.log ‖y - (t : ℂ)‖ ≤ Real.log L := Real.log_le_log hpos hdist
        rw [Real.norm_eq_abs]
        rcases le_or_gt (Real.log ‖y - (t : ℂ)‖) 0 with hneg | hpos_l
        · rw [abs_of_nonpos hneg]; linarith
        · rw [abs_of_pos hpos_l]; linarith
      calc ∫ t : ℝ, ‖Real.log ‖y - (t : ℂ)‖‖ ∂μ
          ≤ ∫ t : ℝ, (-Real.log ‖y - (t : ℂ)‖ + 2 * Real.log L) ∂μ :=
            integral_mono_ae ((hint y).neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)).norm
              ((hint y).add (integrable_const _)) hle_ae
        _ = logPotential μ y + 2 * Real.log L * μ.real Set.univ := by
            rw [integral_add (hint y) (integrable_const _), ← logPotential_def, integral_const,
              smul_eq_mul, mul_comm (μ.real Set.univ)]
        _ ≤ M := by
            have hM₀_y : logPotential μ y ≤ M₀ :=
              (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ y hy_cb)
            dsimp only [M]
            linarith
  have hneg_eq (w : ℂ) : -logPotential μ w = ∫ t : ℝ, Real.log ‖w - (t : ℂ)‖ ∂μ := by
    rw [logPotential_def, ← integral_neg]; simp_rw [neg_neg]
  have hae_z₀ : ∀ᵐ t : ℝ ∂μ, z₀ ≠ (t : ℂ) := by
    rcases eq_or_ne z₀.im 0 with him | him
    · have hz : (z₀.re : ℂ) = z₀ := Complex.ext rfl (by simp [him])
      filter_upwards [Measure.ae_ne μ z₀.re] with t hne heq
      exact hne (Complex.ofReal_injective (heq.symm.trans hz.symm))
    · exact Eventually.of_forall fun t heq ↦ him (by rw [heq]; simp)
  have hint_left : Integrable (fun t : ℝ ↦ volume.real (ball z₀ ρ) * Real.log ‖z₀ - (t : ℂ)‖) μ :=
    ((hint z₀).neg.congr (Eventually.of_forall fun _ ↦ neg_neg _)).const_mul _
  have hint_right : Integrable (fun t : ℝ ↦ ∫ y in ball z₀ ρ, Real.log ‖y - (t : ℂ)‖ ∂volume) μ :=
    hint_prod.integral_prod_right
  calc volume.real (ball z₀ ρ) * -logPotential μ z₀
      = ∫ t : ℝ, (volume.real (ball z₀ ρ) * Real.log ‖z₀ - (t : ℂ)‖) ∂μ := by
        rw [hneg_eq, ← integral_const_mul]
    _ ≤ ∫ t : ℝ, (∫ y in ball z₀ ρ, Real.log ‖y - (t : ℂ)‖ ∂volume) ∂μ := by
        refine integral_mono_ae hint_left hint_right ?_
        filter_upwards [hae_z₀] with t hne
        have havg := log_norm_sub_le_setAverage_ball hne hρ
        rwa [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos_vol] at havg
    _ = ∫ y in ball z₀ ρ, (∫ t : ℝ, Real.log ‖y - (t : ℂ)‖ ∂μ) ∂volume :=
        (integral_integral_swap hint_prod).symm
    _ = ∫ y in ball z₀ ρ, -logPotential μ y ∂volume := by
        simp_rw [← hneg_eq]

private lemma continuous_logPotential_of_le_of_continuous {η μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hcont : Continuous (logPotential μ))
    (hη : η ≤ μ) : Continuous (logPotential η) := by
  obtain ⟨hns_μ, hint_μ⟩ := nullSingletonClass_and_integrable_of_continuous_logPotential hK hμ hcont
  let η' : Measure ℝ := μ - η
  have hη' : η' ≤ μ := Measure.sub_le
  have : IsFiniteMeasure η := isFiniteMeasure_of_le μ hη
  have : IsFiniteMeasure η' := isFiniteMeasure_of_le μ hη'
  have hadd : η + η' = μ := by
    rw [add_comm]
    exact Measure.sub_add_cancel_of_le hη
  have hpot_sum (z : ℂ) : logPotential η z + logPotential η' z = logPotential μ z := by
    rw [logPotential_def, logPotential_def, logPotential_def,
      ← integral_add_measure ((hint_μ z).mono_measure hη) ((hint_μ z).mono_measure hη'), hadd]
  have hlsc {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ_le : ρ ≤ μ) :
      LowerSemicontinuous (logPotential ρ) := by
    have hρK : ρ Kᶜ = 0 := le_antisymm ((hρ_le _).trans_eq hμ) bot_le
    have hL := lowerSemicontinuous_extLogPotential hK hρK
    have hext (z : ℂ) : extLogPotential ρ z = (logPotential ρ z : EReal) := by
      have hna : ∀ᵐ t : ℝ ∂ρ, z ≠ (t : ℂ) := by
        rcases eq_or_ne z.im 0 with him | him
        · have hz : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
          have hzero : ρ {z.re} = 0 :=
            le_antisymm ((hρ_le {z.re}).trans_eq (measure_singleton z.re)) bot_le
          have hae_ne : ∀ᵐ t : ℝ ∂ρ, t ≠ z.re := ae_iff.mpr (by simpa using hzero)
          filter_upwards [hae_ne] with t ht heq
          exact ht (Complex.ofReal_injective (heq.symm.trans hz.symm))
        · exact Eventually.of_forall fun t heq ↦ him (by rw [heq]; simp)
      exact extLogPotential_eq_coe_logPotential_of_integrable hK hρK hna
        ((hint_μ z).mono_measure hρ_le)
    rw [lowerSemicontinuous_iff_isOpen_preimage] at hL ⊢
    intro a
    have hset : (logPotential ρ) ⁻¹' Ioi a = (extLogPotential ρ) ⁻¹' Ioi (a : EReal) := by
      ext z
      simp [hext z]
    rw [hset]
    exact hL (a : EReal)
  have husc : UpperSemicontinuous (logPotential η) := by
    have heq : logPotential η = fun z : ℂ ↦ logPotential μ z - logPotential η' z := by
      ext z; linarith [hpot_sum z]
    rw [heq]
    have h1 : UpperSemicontinuous (fun z : ℂ ↦ logPotential μ z) := hcont.upperSemicontinuous
    have h2 : UpperSemicontinuous (fun z : ℂ ↦ -logPotential η' z) := (hlsc hη').neg
    simpa only [sub_eq_add_neg] using h1.add h2
  exact continuous_iff_lower_upperSemicontinuous.mpr ⟨hlsc hη, husc⟩

/-- Subharmonicity of `logPotential ν - logPotential μ` on `(Complex.ofReal '' F)ᶜ` when `μ, ν`
are compactly supported finite Borel measures on `ℝ` with continuous logarithmic potentials,
`F ⊆ ℝ` is closed, and `ν A ≤ μ A` for every Borel set `A ⊆ Fᶜ`. -/
theorem subharmonicOn_logPotential_sub_of_continuous_of_le_compl {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Kμ Kν F : Set ℝ}
    (hKμ : IsCompact Kμ) (hKν : IsCompact Kν) (hμ : μ Kμᶜ = 0) (hν : ν Kνᶜ = 0)
    (hcont_μ : Continuous (logPotential μ)) (hcont_ν : Continuous (logPotential ν))
    (hF : IsClosed F) (hle : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → A ⊆ Fᶜ → ν A ≤ μ A) :
    TauCeti.SubharmonicOn (fun z : ℂ ↦ logPotential ν z - logPotential μ z)
      (Complex.ofReal '' F)ᶜ := by
  obtain ⟨_, hint_μ⟩ := nullSingletonClass_and_integrable_of_continuous_logPotential hKμ hμ hcont_μ
  obtain ⟨_, hint_ν⟩ := nullSingletonClass_and_integrable_of_continuous_logPotential hKν hν hcont_ν
  let K : Set ℝ := Kμ ∪ Kν
  have hK : IsCompact K := hKμ.union hKν
  let KF : Set ℝ := F ∩ K
  have hKF : IsCompact KF := hK.of_isClosed_subset (hF.inter hK.isClosed) Set.inter_subset_right
  have hopen : IsOpen (Complex.ofReal '' KF)ᶜ :=
    (hKF.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have hΩ_sub : (Complex.ofReal '' F)ᶜ ⊆ (Complex.ofReal '' KF)ᶜ := fun z hz ⟨t, ht, heq⟩ ↦
    hz ⟨t, ht.1, heq⟩
  let μ_F : Measure ℝ := μ.restrict F
  let ν_F : Measure ℝ := ν.restrict F
  let μ_C : Measure ℝ := μ.restrict Fᶜ
  let ν_C : Measure ℝ := ν.restrict Fᶜ
  let η : Measure ℝ := μ_C - ν_C
  have hμF_le : μ_F ≤ μ := Measure.restrict_le_self
  have hνF_le : ν_F ≤ ν := Measure.restrict_le_self
  have hμC_le : μ_C ≤ μ := Measure.restrict_le_self
  have hνC_le : ν_C ≤ ν := Measure.restrict_le_self
  have hνC_le_μC : ν_C ≤ μ_C := (restrict_compl_le_iff hF.measurableSet).mpr hle
  have hη_le : η ≤ μ := Measure.sub_le.trans hμC_le
  have : IsFiniteMeasure μ_F := isFiniteMeasure_of_le μ hμF_le
  have : IsFiniteMeasure ν_F := isFiniteMeasure_of_le ν hνF_le
  have : IsFiniteMeasure μ_C := isFiniteMeasure_of_le μ hμC_le
  have : IsFiniteMeasure ν_C := isFiniteMeasure_of_le ν hνC_le
  have : IsFiniteMeasure η := isFiniteMeasure_of_le μ hη_le
  have hμF_supp : μ_F KFᶜ = 0 := by
    rw [Measure.restrict_apply hKF.measurableSet.compl]
    have hsub : KFᶜ ∩ F ⊆ Kμᶜ := fun t ⟨h1, h2⟩ h3 ↦ h1 ⟨h2, Or.inl h3⟩
    exact measure_mono_null hsub hμ
  have hνF_supp : ν_F KFᶜ = 0 := by
    rw [Measure.restrict_apply hKF.measurableSet.compl]
    have hsub : KFᶜ ∩ F ⊆ Kνᶜ := fun t ⟨h1, h2⟩ h3 ↦ h1 ⟨h2, Or.inr h3⟩
    exact measure_mono_null hsub hν
  have hη_supp : η Kμᶜ = 0 := le_antisymm ((hη_le _).trans_eq hμ) bot_le
  have hharm : HarmonicOnNhd (fun z : ℂ ↦ logPotential ν_F z - logPotential μ_F z)
      (Complex.ofReal '' KF)ᶜ :=
    (harmonicOnNhd_logPotential_compl hKF hνF_supp).sub
      (harmonicOnNhd_logPotential_compl hKF hμF_supp)
  have hcont_η : Continuous (logPotential η) :=
    continuous_logPotential_of_le_of_continuous hKμ hμ hcont_μ hη_le
  have hsub_all : TauCeti.SubharmonicOn (fun z : ℂ ↦ -logPotential η z) Set.univ :=
    subharmonicOn_neg_logPotential_of_continuous hKμ hη_supp hcont_η
  have hsub_C : TauCeti.SubharmonicOn
      (fun z : ℂ ↦ -logPotential η z + (logPotential ν_F z - logPotential μ_F z))
      (Complex.ofReal '' KF)ᶜ := by
    have hdiff := (hsub_all.mono (Set.subset_univ _)).sub_harmonicOnNhd hharm.neg hopen
    refine hdiff.congr hopen fun z _ ↦ ?_
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  have hF_img : Complex.ofReal '' F = (Complex.im ⁻¹' {(0 : ℝ)}) ∩ (Complex.re ⁻¹' F) := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨him, hre⟩; exact ⟨z.re, hre, Complex.ext rfl him.symm⟩
  have hΩ_open : IsOpen (Complex.ofReal '' F)ᶜ := by
    rw [hF_img]
    exact ((isClosed_singleton.preimage Complex.continuous_im).inter
      (hF.preimage Complex.continuous_re)).isOpen_compl
  have hη_add : η + ν_C = μ_C := Measure.sub_add_cancel_of_le hνC_le_μC
  have hμ_decomp : μ_F + μ_C = μ := Measure.restrict_add_restrict_compl hF.measurableSet
  have hν_decomp : ν_F + ν_C = ν := Measure.restrict_add_restrict_compl hF.measurableSet
  refine (hsub_C.mono hΩ_sub).congr hΩ_open fun z _ ↦ ?_
  have h1 : logPotential η z + logPotential ν_C z = logPotential μ_C z := by
    simp_rw [logPotential_def]
    rw [← integral_add_measure ((hint_μ z).mono_measure hη_le) ((hint_ν z).mono_measure hνC_le),
      hη_add]
  have h2 : logPotential μ_F z + logPotential μ_C z = logPotential μ z := by
    simp_rw [logPotential_def]
    rw [← integral_add_measure ((hint_μ z).mono_measure hμF_le) ((hint_μ z).mono_measure hμC_le),
      hμ_decomp]
  have h3 : logPotential ν_F z + logPotential ν_C z = logPotential ν z := by
    simp_rw [logPotential_def]
    rw [← integral_add_measure ((hint_ν z).mono_measure hνF_le) ((hint_ν z).mono_measure hνC_le),
      hν_decomp]
  linarith

/-- Global continuity of `logPotential μ` on `ℂ` for any Borel measure `μ` dominated by a scalar
multiple of Lebesgue measure restricted to a compact set `K ⊆ ℝ`. -/
theorem continuous_logPotential_of_le_smul_volume_restrict {μ : Measure ℝ} {c : ℝ≥0}
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ ≤ (c : ℝ≥0∞) • volume.restrict K) :
    Continuous (logPotential μ) := by
  have : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt (hμ Set.univ) ?_⟩
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hK.measure_lt_top
  have hns : NullSingletonClass μ := by
    refine ⟨fun t ↦ le_antisymm ((hμ {t}).trans_eq ?_) bot_le⟩
    rw [_root_.smul_apply, Measure.restrict_apply (measurableSet_singleton t),
      measure_mono_null Set.inter_subset_left (measure_singleton (μ := volume) t), smul_zero]
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hK_sub : K ⊆ Icc (-R) R := fun t ht ↦ by
    have := hR₀ t ht
    rw [Real.norm_eq_abs] at this
    exact abs_le.mp (this.trans (le_max_left R₀ 1))
  have hμ_Icc : μ ≤ (c : ℝ≥0∞) • volume.restrict (Icc (-R) R) := by
    refine hμ.trans fun s ↦ ?_
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_mono hK_sub le_rfl s) (c : ℝ≥0∞)
  let φ : ℝ → ℝ := fun t ↦ R⁻¹ * t
  have hφ_meas : Measurable φ := measurable_const.mul measurable_id
  let μScaled : Measure ℝ := μ.map φ
  let c' : ℝ≥0 := c * (2 * R).toNNReal
  have hμScaled_le : μScaled ≤ (c' : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1 := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.map_apply hφ_meas hs]
    have hpre_Icc : φ ⁻¹' (s ∩ Icc (-1 : ℝ) 1) = φ ⁻¹' s ∩ Icc (-R) R := by
      ext t
      simp only [φ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
      refine and_congr_right fun _ ↦ ?_
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith [mul_inv_cancel₀ hR_pos.ne'], by nlinarith [mul_inv_cancel₀ hR_pos.ne']⟩
      · rintro ⟨h1, h2⟩
        have hinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
        exact ⟨by nlinarith [mul_inv_cancel₀ hR_pos.ne'], by nlinarith [mul_inv_cancel₀ hR_pos.ne']⟩
    calc μ (φ ⁻¹' s)
        ≤ ((c : ℝ≥0∞) • volume.restrict (Icc (-R) R)) (φ ⁻¹' s) := hμ_Icc _
      _ = (c : ℝ≥0∞) * volume (φ ⁻¹' s ∩ Icc (-R) R) := by
          rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply (hφ_meas hs)]
      _ = (c : ℝ≥0∞) * volume (φ ⁻¹' (s ∩ Icc (-1 : ℝ) 1)) := by rw [hpre_Icc]
      _ = (c : ℝ≥0∞) * (ENNReal.ofReal R * volume (s ∩ Icc (-1 : ℝ) 1)) := by
          rw [Real.volume_preimage_mul_left (inv_ne_zero hR_pos.ne'), inv_inv,
            abs_of_pos hR_pos]
      _ = ((c' : ℝ≥0∞) • uniformMeasure (-1 : ℝ) 1) s := by
          rw [_root_.smul_apply, uniformMeasure_neg_one_one_eq_smul_Icc, _root_.smul_apply,
            Measure.restrict_apply hs, smul_eq_mul, smul_eq_mul]
          have h2R : (c : ℝ≥0∞) * ENNReal.ofReal R = (c' : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := by
            dsimp only [c']
            rw [ENNReal.coe_mul, mul_assoc]
            congr 1
            rw [show (((2 * R).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * R) from rfl,
              ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
              show ENNReal.ofReal (2 : ℝ) = 2 by norm_num, mul_comm (2 : ℝ≥0∞), mul_assoc,
              ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
          rw [← mul_assoc, h2R, mul_assoc]
  have hpot_eq : ∀ z : ℂ,
      logPotential μ z =
        logPotential μScaled (z / (R : ℂ)) - μ.real Set.univ * Real.log R := fun z ↦ by
    have hint_map : Integrable (fun u : ℝ ↦ -Real.log ‖z / (R : ℂ) - (u : ℂ)‖) μScaled :=
      integrable_neg_log_norm_sub_of_le_smul_uniformMeasure hμScaled_le (z / (R : ℂ))
    have hint_comp : Integrable (fun t : ℝ ↦ -Real.log ‖z / (R : ℂ) - ((φ t : ℝ) : ℂ)‖) μ :=
      (integrable_map_measure hint_map.aestronglyMeasurable hφ_meas.aemeasurable).mp hint_map
    have hmap_int : logPotential μScaled (z / (R : ℂ)) =
        ∫ t : ℝ, -Real.log ‖z / (R : ℂ) - ((φ t : ℝ) : ℂ)‖ ∂μ := by
      rw [logPotential_def, integral_map hφ_meas.aemeasurable hint_map.aestronglyMeasurable]
    have hae_ne : ∀ᵐ t : ℝ ∂μ, z ≠ (t : ℂ) := by
      rcases eq_or_ne z.im 0 with him | him
      · have hz : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
        filter_upwards [Measure.ae_ne μ z.re] with t hne heq
        exact hne (Complex.ofReal_injective (heq.symm.trans hz.symm))
      · exact Eventually.of_forall fun t heq ↦ him (by rw [heq]; simp)
    have hae_eq : (fun t : ℝ ↦ -Real.log ‖z / (R : ℂ) - ((φ t : ℝ) : ℂ)‖) =ᵐ[μ]
        fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖ + Real.log R := by
      filter_upwards [hae_ne] with t hne
      have hdiv : z / (R : ℂ) - ((φ t : ℝ) : ℂ) = (z - (t : ℂ)) / (R : ℂ) := by
        dsimp only [φ]
        rw [Complex.ofReal_mul, Complex.ofReal_inv]
        have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
        field_simp [hRc]
      rw [hdiv, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
        Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) hR_pos.ne']
      ring
    have hint_log : Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) μ :=
      ((hint_comp.congr hae_eq).sub (integrable_const (Real.log R))).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply, add_sub_cancel_right])
    rw [hmap_int, integral_congr_ae hae_eq, integral_add hint_log (integrable_const _),
      ← logPotential_def, integral_const, smul_eq_mul]
    ring
  have heq_fn : logPotential μ =
      fun z : ℂ ↦ logPotential μScaled (z / (R : ℂ)) - μ.real Set.univ * Real.log R :=
    funext hpot_eq
  rw [heq_fn]
  exact ((continuous_logPotential_of_le_smul_uniformMeasure hμScaled_le).comp
    (continuous_id.div_const (R : ℂ))).sub continuous_const

/-! ### Part 5: Strict minimum principle outside closed proper contact sets -/

/-- **Strict minimum principle on `ℂ \ F`** (continuous-potential, attained-minimum form):
for distinct equal-mass compactly supported finite Borel measures `μ, ν` on `ℝ` with continuous
logarithmic potentials, if `F ⊂ ℝ` is a proper closed set outside which `ν ≤ μ`, then `F` is
nonempty and `logPotential μ - logPotential ν` attains its minimum on `F` at a point strictly below
every value on `(Complex.ofReal '' F)ᶜ`. -/
theorem exists_isMinOn_logPotential_sub_of_continuous_of_le_compl {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Kμ Kν F : Set ℝ}
    (hKμ : IsCompact Kμ) (hKν : IsCompact Kν) (hμ : μ Kμᶜ = 0) (hν : ν Kνᶜ = 0)
    (hcont_μ : Continuous (logPotential μ)) (hcont_ν : Continuous (logPotential ν))
    (hne : μ ≠ ν) (hmass : μ Set.univ = ν Set.univ)
    (hF : IsClosed F) (hFne : F ≠ Set.univ)
    (hle : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → A ⊆ Fᶜ → ν A ≤ μ A) :
    F.Nonempty ∧ ∃ x₀ ∈ F,
      IsMinOn (fun x : ℝ ↦ logPotential μ x - logPotential ν x) F x₀ ∧
        ∀ z : ℂ, z ∉ Complex.ofReal '' F →
          logPotential μ x₀ - logPotential ν x₀ < logPotential μ z - logPotential ν z := by
  let u : ℂ → ℝ := fun z ↦ logPotential ν z - logPotential μ z
  have hu_cont : Continuous u := hcont_ν.sub hcont_μ
  have hu_sub : TauCeti.SubharmonicOn u (Complex.ofReal '' F)ᶜ :=
    subharmonicOn_logPotential_sub_of_continuous_of_le_compl hKμ hKν hμ hν hcont_μ hcont_ν hF hle
  obtain ⟨z₁, hz₁⟩ := exists_pos_logPotential_sub hKμ hKν hμ hν hmass hne
  have htend : Tendsto u (cocompact ℂ) (𝓝 0) :=
    tendsto_logPotential_sub_cocompact hKμ hKν hμ hν hmass
  obtain ⟨K₀, hK₀, hK₀_bd⟩ := (hasBasis_cocompact.tendsto_left_iff.mp htend)
    (Iio (u z₁)) (Iio_mem_nhds hz₁)
  obtain ⟨R, hR⟩ := (hK₀.union (isCompact_singleton (x := z₁))).isBounded.exists_norm_le
  have hz₁_mem : z₁ ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]; exact hR z₁ (Or.inr rfl)
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨z₁, hz₁_mem⟩ hu_cont.continuousOn
  have hzmax_univ : IsMaxOn u Set.univ zmax := fun z _ ↦ by
    by_cases hz_cb : z ∈ closedBall (0 : ℂ) R
    · exact hzmax hz_cb
    · have hz_not_K₀ : z ∉ K₀ := fun hK ↦ hz_cb (by
        rw [mem_closedBall, dist_zero_right]; exact hR z (Or.inl hK))
      exact (le_of_lt (hK₀_bd hz_not_K₀)).trans (hzmax hz₁_mem)
  have hM_pos : 0 < u zmax := hz₁.trans_le (hzmax hz₁_mem)
  let Ω : Set ℂ := (Complex.ofReal '' F)ᶜ
  have hF_img : Complex.ofReal '' F = (Complex.im ⁻¹' {(0 : ℝ)}) ∩ (Complex.re ⁻¹' F) := by
    ext z
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨him, hre⟩; exact ⟨z.re, hre, Complex.ext rfl him.symm⟩
  have hΩ_open : IsOpen Ω := by
    dsimp only [Ω]
    rw [hF_img]
    exact ((isClosed_singleton.preimage Complex.continuous_im).inter
      (hF.preimage Complex.continuous_re)).isOpen_compl
  have hΩ_conn : IsPreconnected Ω := isPreconnected_compl_ofReal_image hFne
  let S₁ : Set ℂ := Ω ∩ {z : ℂ | u zmax ≤ u z}
  let S₂ : Set ℂ := Ω ∩ {z : ℂ | u z < u zmax}
  have hS₂_open : IsOpen S₂ := hΩ_open.inter (isOpen_lt hu_cont continuous_const)
  have hS₁_open : IsOpen S₁ := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwΩ, hwu⟩
    have hw_eq : u w = u zmax := le_antisymm (hzmax_univ (mem_univ w)) hwu
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ_open w hwΩ
    obtain ⟨ρ, hρ_sub, hρ_pos, hρ_lt⟩ :=
      ((hu_sub.frequently_le_setAverage w hwΩ).and_eventually (Ioo_mem_nhdsGT hr)).exists
    have hB_sub : ball w ρ ⊆ Ω := (ball_subset_ball hρ_lt.le).trans hrΩ
    have hB_pos : volume (ball w ρ) ≠ 0 := (measure_ball_pos volume w hρ_pos).ne'
    have hB_top : volume (ball w ρ) ≠ ⊤ := measure_ball_lt_top.ne
    have hB_pos_r : 0 < volume.real (ball w ρ) := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hB_pos hB_top
    have hint_u : IntegrableOn u (ball w ρ) volume :=
      (hu_cont.continuousOn.integrableOn_compact (isCompact_closedBall w ρ)).mono_set
        ball_subset_closedBall
    have hint_c : IntegrableOn (fun _ : ℂ ↦ u zmax) (ball w ρ) volume := integrableOn_const hB_top
    have hle_ae : u ≤ᵐ[volume.restrict (ball w ρ)] fun _ ↦ u zmax :=
      ae_of_all _ fun y ↦ hzmax_univ (mem_univ y)
    have hint_ge : ∫ _ in ball w ρ, u zmax ∂volume ≤ ∫ y in ball w ρ, u y ∂volume := by
      rw [setIntegral_const, smul_eq_mul, ← hw_eq]
      rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hB_pos_r] at hρ_sub
      exact hρ_sub
    have hae : u =ᵐ[volume.restrict (ball w ρ)] fun _ ↦ u zmax :=
      (integral_eq_iff_of_ae_le hint_u hint_c hle_ae).mp
        (le_antisymm (integral_mono_ae hint_u hint_c hle_ae) hint_ge)
    have hBall_eq := Measure.eqOn_open_of_ae_eq hae isOpen_ball hu_cont.continuousOn
      continuousOn_const
    refine mem_of_superset (ball_mem_nhds w hρ_pos) fun y hy ↦ ⟨hB_sub hy, (hBall_eq hy).ge⟩
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun z ⟨_, h1⟩ ⟨_, h2⟩ ↦
    not_lt_of_ge (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2)
  have hcov : Ω ⊆ S₁ ∪ S₂ := fun z hz ↦ by
    rcases lt_or_ge (u z) (u zmax) with h | h
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨hz, h⟩
  have hnot_S₁ : ¬ Ω ⊆ S₁ := by
    intro hsub
    obtain ⟨K₁, hK₁, hK₁_bd⟩ := (hasBasis_cocompact.tendsto_left_iff.mp htend)
      (Iio (u zmax / 2)) (Iio_mem_nhds (half_pos hM_pos))
    obtain ⟨R₁, hR₁⟩ := hK₁.isBounded.exists_norm_le
    let r₁ : ℝ := max R₁ 0 + 1
    have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [le_max_right R₁ 0]
    let w : ℂ := (r₁ : ℂ) * Complex.I
    have hwn : r₁ ≤ ‖w‖ := by
      simp [w, abs_of_pos hr₁_pos]
    have hw_not_K₁ : w ∉ K₁ := fun hmem ↦ by
      have := hR₁ w hmem
      dsimp only [r₁] at hwn
      linarith [le_max_left R₁ 0]
    have hw_Omega : w ∈ Ω := fun ⟨t, _, heq⟩ ↦ by
      have h := congrArg Complex.im heq
      simp [w] at h
      linarith
    have hwu_lt : u w < u zmax / 2 := Set.mem_Iio.mp (hK₁_bd hw_not_K₁)
    have hwu_ge : u zmax ≤ u w := Set.mem_ofPred_eq.mp (hsub hw_Omega).2
    linarith
  have hS₂ : Ω ⊆ S₂ := (hΩ_conn.subset_or_subset hS₁_open hS₂_open hdisj hcov).resolve_left hnot_S₁
  have hzmax_not_Omega : zmax ∉ Ω := fun hmem ↦ lt_irrefl _ (Set.mem_ofPred_eq.mp (hS₂ hmem).2)
  rw [Set.notMem_compl_iff] at hzmax_not_Omega
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hzmax_not_Omega
  refine ⟨⟨x₀, hx₀⟩, x₀, hx₀, fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · have hmax_x : u (x : ℂ) ≤ u zmax := Set.mem_ofPred_eq.mp (hzmax_univ (mem_univ (x : ℂ)))
    rw [← hx₀_eq] at hmax_x
    dsimp only [u] at hmax_x
    change logPotential μ (x₀ : ℂ) - logPotential ν (x₀ : ℂ) ≤
      logPotential μ (x : ℂ) - logPotential ν (x : ℂ)
    linarith
  · have hz_lt : u z < u zmax := Set.mem_ofPred_eq.mp (hS₂ hz).2
    rw [← hx₀_eq] at hz_lt
    dsimp only [u] at hz_lt
    linarith

/-- **Strict minimum principle on `ℂ \ F`** (continuous-potential, infimum form):
under the hypotheses of `exists_isMinOn_logPotential_sub_of_continuous_of_le_compl`, `F` is
nonempty and `sInf ((fun x : ℝ ↦ logPotential μ x - logPotential ν x) '' F)` is strictly less than
`logPotential μ z - logPotential ν z` for every `z ∉ Complex.ofReal '' F`. -/
theorem nonempty_and_sInf_lt_logPotential_sub_of_continuous_of_le_compl {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {Kμ Kν F : Set ℝ}
    (hKμ : IsCompact Kμ) (hKν : IsCompact Kν) (hμ : μ Kμᶜ = 0) (hν : ν Kνᶜ = 0)
    (hcont_μ : Continuous (logPotential μ)) (hcont_ν : Continuous (logPotential ν))
    (hne : μ ≠ ν) (hmass : μ Set.univ = ν Set.univ)
    (hF : IsClosed F) (hFne : F ≠ Set.univ)
    (hle : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → A ⊆ Fᶜ → ν A ≤ μ A) :
    F.Nonempty ∧ ∀ z : ℂ, z ∉ Complex.ofReal '' F →
      sInf ((fun x : ℝ ↦ logPotential μ (x : ℂ) - logPotential ν (x : ℂ)) '' F) <
        logPotential μ z - logPotential ν z := by
  obtain ⟨hFne', x₀, hx₀, hx₀_min, hstrict⟩ :=
    exists_isMinOn_logPotential_sub_of_continuous_of_le_compl
      hKμ hKν hμ hν hcont_μ hcont_ν hne hmass hF hFne hle
  refine ⟨hFne', fun z hz ↦ ?_⟩
  have hle_sInf :
      sInf ((fun x : ℝ ↦ logPotential μ (x : ℂ) - logPotential ν (x : ℂ)) '' F) ≤
        logPotential μ (x₀ : ℂ) - logPotential ν (x₀ : ℂ) :=
    csInf_le ⟨logPotential μ (x₀ : ℂ) - logPotential ν (x₀ : ℂ), by
      rintro _ ⟨x, hx, rfl⟩; exact hx₀_min hx⟩ ⟨x₀, hx₀, rfl⟩
  exact hle_sInf.trans_lt (hstrict z hz)

/-- **Strict minimum principle on `ℂ \ F`** (bounded-density, attained-minimum form):
for distinct equal-mass Borel measures `μ, ν` dominated by scalar multiples of Lebesgue measure on
compact sets `Kμ, Kν ⊆ ℝ`, if `F ⊂ ℝ` is a proper closed set outside which `ν ≤ μ`, then `F` is
nonempty and `logPotential μ - logPotential ν` attains its minimum on `F` at a point strictly below
every value on `(Complex.ofReal '' F)ᶜ`. -/
theorem exists_isMinOn_logPotential_sub_of_le_compl {μ ν : Measure ℝ} {c₁ c₂ : ℝ≥0}
    {Kμ Kν F : Set ℝ} (hKμ : IsCompact Kμ) (hKν : IsCompact Kν)
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • volume.restrict Kμ)
    (hν : ν ≤ (c₂ : ℝ≥0∞) • volume.restrict Kν)
    (hne : μ ≠ ν) (hmass : μ Set.univ = ν Set.univ)
    (hF : IsClosed F) (hFne : F ≠ Set.univ)
    (hle : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → A ⊆ Fᶜ → ν A ≤ μ A) :
    F.Nonempty ∧ ∃ x₀ ∈ F,
      IsMinOn (fun x : ℝ ↦ logPotential μ x - logPotential ν x) F x₀ ∧
        ∀ z : ℂ, z ∉ Complex.ofReal '' F →
          logPotential μ x₀ - logPotential ν x₀ < logPotential μ z - logPotential ν z := by
  have : IsFiniteMeasure μ := by
    refine ⟨lt_of_le_of_lt (hμ Set.univ) ?_⟩
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hKμ.measure_lt_top
  have : IsFiniteMeasure ν := by
    refine ⟨lt_of_le_of_lt (hν Set.univ) ?_⟩
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hKν.measure_lt_top
  have hμK : μ Kμᶜ = 0 := by
    refine le_antisymm ((hμ _).trans_eq ?_) bot_le
    rw [_root_.smul_apply, Measure.restrict_apply hKμ.measurableSet.compl, Set.compl_inter_self,
      measure_empty, smul_zero]
  have hνK : ν Kνᶜ = 0 := by
    refine le_antisymm ((hν _).trans_eq ?_) bot_le
    rw [_root_.smul_apply, Measure.restrict_apply hKν.measurableSet.compl, Set.compl_inter_self,
      measure_empty, smul_zero]
  exact exists_isMinOn_logPotential_sub_of_continuous_of_le_compl hKμ hKν hμK hνK
    (continuous_logPotential_of_le_smul_volume_restrict hKμ hμ)
    (continuous_logPotential_of_le_smul_volume_restrict hKν hν)
    hne hmass hF hFne hle

/-- **Strict minimum principle on `ℂ \ F`** (bounded-density, infimum form):
for distinct equal-mass Borel measures `μ, ν` dominated by scalar multiples of Lebesgue measure on
compact sets `Kμ, Kν ⊆ ℝ`, if `F ⊂ ℝ` is a proper closed set outside which `ν ≤ μ`, then `F` is
nonempty and `sInf ((fun x : ℝ ↦ logPotential μ x - logPotential ν x) '' F)` is strictly less than
`logPotential μ z - logPotential ν z` for every `z ∉ Complex.ofReal '' F`. -/
theorem nonempty_and_sInf_lt_logPotential_sub_of_le_compl {μ ν : Measure ℝ} {c₁ c₂ : ℝ≥0}
    {Kμ Kν F : Set ℝ} (hKμ : IsCompact Kμ) (hKν : IsCompact Kν)
    (hμ : μ ≤ (c₁ : ℝ≥0∞) • volume.restrict Kμ)
    (hν : ν ≤ (c₂ : ℝ≥0∞) • volume.restrict Kν)
    (hne : μ ≠ ν) (hmass : μ Set.univ = ν Set.univ)
    (hF : IsClosed F) (hFne : F ≠ Set.univ)
    (hle : ∀ ⦃A : Set ℝ⦄, MeasurableSet A → A ⊆ Fᶜ → ν A ≤ μ A) :
    F.Nonempty ∧ ∀ z : ℂ, z ∉ Complex.ofReal '' F →
      sInf ((fun x : ℝ ↦ logPotential μ (x : ℂ) - logPotential ν (x : ℂ)) '' F) <
        logPotential μ z - logPotential ν z := by
  obtain ⟨hFne', x₀, hx₀, hx₀_min, hstrict⟩ :=
    exists_isMinOn_logPotential_sub_of_le_compl hKμ hKν hμ hν hne hmass hF hFne hle
  refine ⟨hFne', fun z hz ↦ ?_⟩
  have hle_sInf :
      sInf ((fun x : ℝ ↦ logPotential μ (x : ℂ) - logPotential ν (x : ℂ)) '' F) ≤
        logPotential μ (x₀ : ℂ) - logPotential ν (x₀ : ℂ) :=
    csInf_le ⟨logPotential μ (x₀ : ℂ) - logPotential ν (x₀ : ℂ), by
      rintro _ ⟨x, hx, rfl⟩; exact hx₀_min hx⟩ ⟨x₀, hx₀, rfl⟩
  exact hle_sInf.trans_lt (hstrict z hz)

end

end PaperLib.MeasureTheory
