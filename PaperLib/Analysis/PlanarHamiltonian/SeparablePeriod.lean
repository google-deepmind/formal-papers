/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.LogisticWell
public import PaperLib.Analysis.PlanarHamiltonian.PlanarRotation
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Separable Planar Hamiltonian Period Maps, Schaaf's Criterion, and Periodic Orbits

Reusable theory for separable planar Hamiltonian systems `x' = -s * G'(y)`, `y' = s * F'(x)`
(`s ∈ {-1, 1}`) with energy `F(x) + G(y) = E` around a center `(x₀, y₀)`: periodic quadrature
`ODE.separablePeriod`, exact energy derivative `ODE.separablePeriodDeriv`, small-oscillation limit
`ODE.tendsto_separablePeriod_zero`, Schaaf's fourth-order monotonicity criterion, explicit periodic
orbits with least period and `TauCeti.flowOfLipschitz` bridge, degree/rotation-number
characterization, and harmonic, pendulum, and logistic witnesses.

## Main declarations

* `ODE.separablePeriod`, `ODE.separablePeriodDeriv`, `ODE.separablePeriod_pos`,
  `ODE.hasDerivAt_separablePeriod`, `ODE.tendsto_separablePeriod_zero`,
  `ODE.separablePeriod_hasDerivAt_pos`, `ODE.separablePeriod_strictMonoOn`,
  `ODE.separablePeriod_hasDerivAt_neg`, `ODE.separablePeriod_strictAntiOn`,
  `ODE.separablePeriod_strictMonoOn_shifted`, `ODE.isHamiltonianWell_of_deriv2_pos`,
  `ODE.schaaf_chiconeNumerator_pos`, `ODE.schaaf_chiconeNumerator_neg`,
  `ODE.schaaf_separablePeriod_strictMonoOn`.
* `ODE.separableAngleTime`, `ODE.separableAngleInv`, `ODE.separableOrbitAngle`,
  `ODE.separablePeriodicOrbit`, `ODE.hasDerivAt_separablePeriodicOrbit`,
  `ODE.separablePeriodicOrbit_periodic`, `ODE.separablePeriodicOrbit_least_period`,
  `ODE.separablePeriodicOrbit_eq_flowOfLipschitz`, `ODE.separablePeriodicOrbit_polarLift_rotation`,
  `ODE.separablePeriod_harmonicOscillator`, `ODE.separablePeriod_pendulum_strictMonoOn`,
  `ODE.separablePeriod_logistic_strictMonoOn`.

## References

* Marina Pireddu, *Chaotic dynamics in the presence of medical malpractice litigation: A
  topological proof via linked twist maps for two evolutionary game theoretic contexts*,
  arXiv:2012.02835 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal unitInterval

namespace ODE

/-! ### Section 1: Separable period integral, derivative formula, and center limit -/

/-- Period of a closed level curve `F(x) + G(y) = E` of a separable planar Hamiltonian system:
`(1 / 2) * ∫ θ in 0..(2 * π), g₁'(√E cos θ) * g₂'(√E sin θ)`. -/
noncomputable def separablePeriod (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) *
      chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ)

theorem separablePeriod_def (F F' F'' G G' G'' : ℝ → ℝ) (x_lo x_hi x₀ y_lo y_hi y₀ : ℝ) :
    separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ = fun E ↦
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) *
          chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ) := rfl

@[simp, grind =] theorem separablePeriod_apply (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E : ℝ) :
    separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) *
          chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ) := rfl

/-- Explicit derivative `T'(E)` of `separablePeriod` with respect to energy `E > 0`. -/
noncomputable def separablePeriodDeriv (F F' F'' F''' G G' G'' G''' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E : ℝ) : ℝ :=
  (1 / (4 * Real.sqrt E)) *
    ((∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        (chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) -
          chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀ (-Real.sqrt E * Real.cos θ)) *
        Real.cos θ * chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ)) +
      ∫ θ in (0 : ℝ)..Real.pi,
        chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) *
          (chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ) -
            chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀ (-Real.sqrt E * Real.sin θ)) *
          Real.sin θ)

theorem separablePeriodDeriv_def (F F' F'' F''' G G' G'' G''' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ : ℝ) :
    separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ = fun E ↦
      (1 / (4 * Real.sqrt E)) *
        ((∫ θ in (-Real.pi / 2)..(Real.pi / 2),
            (chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) -
              chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀ (-Real.sqrt E * Real.cos θ)) *
            Real.cos θ * chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ)) +
          ∫ θ in (0 : ℝ)..Real.pi,
            chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) *
              (chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ) -
                chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀
                  (-Real.sqrt E * Real.sin θ)) * Real.sin θ) := rfl

@[simp, grind =] theorem separablePeriodDeriv_apply (F F' F'' F''' G G' G'' G''' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E : ℝ) :
    separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ E =
      (1 / (4 * Real.sqrt E)) *
        ((∫ θ in (-Real.pi / 2)..(Real.pi / 2),
            (chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) -
              chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀ (-Real.sqrt E * Real.cos θ)) *
            Real.cos θ * chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ)) +
          ∫ θ in (0 : ℝ)..Real.pi,
            chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) *
              (chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ) -
                chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀
                  (-Real.sqrt E * Real.sin θ)) * Real.sin θ) := rfl

private lemma mul_cos_mem_Icc {s r₂ : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ r₂) (θ : ℝ) :
    s * Real.cos θ ∈ Icc (-r₂) r₂ :=
  ⟨by nlinarith [Real.neg_one_le_cos θ], by nlinarith [Real.cos_le_one θ]⟩

private lemma mul_sin_mem_Icc' {s r₂ : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ r₂) (θ : ℝ) :
    s * Real.sin θ ∈ Icc (-r₂) r₂ :=
  ⟨by nlinarith [Real.neg_one_le_sin θ], by nlinarith [Real.sin_le_one θ]⟩

private lemma abs_mul_cos_lt {s r : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) (θ : ℝ) :
    |s * Real.cos θ| < r := by
  rw [abs_mul, abs_of_nonneg hs0]
  exact (mul_le_of_le_one_right hs0 (Real.abs_cos_le_one θ)).trans_lt hsr

private lemma abs_mul_sin_lt {s r : ℝ} (hs0 : 0 ≤ s) (hsr : s < r) (θ : ℝ) :
    |s * Real.sin θ| < r := by
  rw [abs_mul, abs_of_nonneg hs0]
  exact (mul_le_of_le_one_right hs0 (Real.abs_sin_le_one θ)).trans_lt hsr

private lemma mem_well_radius_left (E₁ E₂ : ℝ) {s : ℝ} (hs : |s| < Real.sqrt (min E₁ E₂)) :
    s ∈ Ioo (-Real.sqrt E₁) (Real.sqrt E₁) :=
  ⟨by linarith [(abs_lt.mp hs).1, Real.sqrt_le_sqrt (min_le_left E₁ E₂)],
    (abs_lt.mp hs).2.trans_le (Real.sqrt_le_sqrt (min_le_left E₁ E₂))⟩

private lemma mem_well_radius_right (E₁ E₂ : ℝ) {s : ℝ} (hs : |s| < Real.sqrt (min E₁ E₂)) :
    s ∈ Ioo (-Real.sqrt E₂) (Real.sqrt E₂) :=
  ⟨by linarith [(abs_lt.mp hs).1, Real.sqrt_le_sqrt (min_le_right E₁ E₂)],
    (abs_lt.mp hs).2.trans_le (Real.sqrt_le_sqrt (min_le_right E₁ E₂))⟩

private lemma integral_pos_of_pos_on_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hpos : ∀ θ ∈ Ioo a b, 0 < f θ) :
    0 < ∫ θ in a..b, f θ := by
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hint : IntegrableOn f (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hcont.intervalIntegrable_of_Icc hab.le)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ; exact (hpos θ hθ).le)
    hint).mpr ?_
  exact (by simp [hab] : 0 < volume (Ioo a b)).trans_le
    (measure_mono fun θ hθ ↦ ⟨(hpos θ hθ).ne', hθ⟩)

section SeparablePeriodTheory

variable {F F' F'' F''' G G' G'' G''' : ℝ → ℝ} {x_lo x_hi x₀ E_F y_lo y_hi y₀ E_G : ℝ}
  (hwF : IsHamiltonianWell F F' F'' F''' x_lo x_hi x₀ E_F)
  (hwG : IsHamiltonianWell G G' G'' G''' y_lo y_hi y₀ E_G)
include hwF hwG

/-- Positivity of `separablePeriod` for every energy `E ∈ (0, min E_F E_G)`. -/
theorem separablePeriod_pos {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    0 < separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E := by
  set r := Real.sqrt E; set r_m := Real.sqrt (min E_F E_G)
  have hr : 0 < r := Real.sqrt_pos.mpr hE.1
  have hr_lt : r < r_m := Real.sqrt_lt_sqrt hE.1.le hE.2
  have hcont : Continuous (fun θ ↦ chiconeInvDeriv F F' F'' x_lo x_hi x₀ (r * Real.cos θ) *
      chiconeInvDeriv G G' G'' y_lo y_hi y₀ (r * Real.sin θ)) :=
    ((continuousOn_chiconeInvDeriv hwF).comp_continuous (continuous_const.mul Real.continuous_cos)
      fun θ ↦ mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt θ)).mul
      ((continuousOn_chiconeInvDeriv hwG).comp_continuous (continuous_const.mul Real.continuous_sin)
        fun θ ↦ mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt θ))
  rw [separablePeriod_apply]
  refine mul_pos (by norm_num) (integral_pos_of_pos_on_Ioo (by positivity) hcont.continuousOn ?_)
  intro θ _
  exact mul_pos
    (chiconeInvDeriv_pos hwF (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt θ)))
    (chiconeInvDeriv_pos hwG (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt θ)))

/-- Differentiability of `separablePeriod` on `E ∈ (0, min E_F E_G)`, yielding
`separablePeriodDeriv`. -/
theorem hasDerivAt_separablePeriod {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    HasDerivAt (fun E' ↦ separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E')
      (separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ E) E := by
  set r := Real.sqrt E; set r_m := Real.sqrt (min E_F E_G)
  have hr : r ∈ Ioo 0 r_m := ⟨Real.sqrt_pos.mpr hE.1, Real.sqrt_lt_sqrt hE.1.le hE.2⟩
  set g₁' := chiconeInvDeriv F F' F'' x_lo x_hi x₀
  set g₁'' := chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀
  set g₂' := chiconeInvDeriv G G' G'' y_lo y_hi y₀
  set g₂'' := chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀
  let r₁ := r / 2; let r₂ := (r + r_m) / 2
  have hr₁ : 0 < r₁ := half_pos hr.1
  have hr_mem : r ∈ Ioo r₁ r₂ := ⟨by dsimp [r₁]; linarith [hr.1], by dsimp [r₂]; linarith [hr.2]⟩
  have hr₂_lt : r₂ < r_m := by dsimp [r₂]; linarith [hr.2]
  have hsubF : Icc (-r₂) r₂ ⊆ Ioo (-Real.sqrt E_F) (Real.sqrt E_F) := fun u hu ↦
    mem_well_radius_left E_F E_G (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hsubG : Icc (-r₂) r₂ ⊆ Ioo (-Real.sqrt E_G) (Real.sqrt E_G) := fun u hu ↦
    mem_well_radius_right E_F E_G (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hg₁'_c := (continuousOn_chiconeInvDeriv hwF).mono hsubF
  have hg₁''_c := (continuousOn_chiconeInvSecondDeriv hwF).mono hsubF
  have hg₂'_c := (continuousOn_chiconeInvDeriv hwG).mono hsubG
  have hg₂''_c := (continuousOn_chiconeInvSecondDeriv hwG).mono hsubG
  obtain ⟨M₁', hM₁'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁'_c
  obtain ⟨M₁'', hM₁''⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁''_c
  obtain ⟨M₂', hM₂'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂'_c
  obtain ⟨M₂'', hM₂''⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂''_c
  let Φ : ℝ → ℝ → ℝ := fun s θ ↦ g₁' (s * Real.cos θ) * g₂' (s * Real.sin θ)
  let Φ' : ℝ → ℝ → ℝ := fun s θ ↦ g₁'' (s * Real.cos θ) * Real.cos θ * g₂' (s * Real.sin θ) +
    g₁' (s * Real.cos θ) * (g₂'' (s * Real.sin θ) * Real.sin θ)
  have hΦ_cont : ∀ {s : ℝ}, 0 ≤ s → s ≤ r₂ → Continuous (Φ s) := fun hs0 hs2 ↦
    (hg₁'_c.comp_continuous (continuous_const.mul Real.continuous_cos)
      (mul_cos_mem_Icc hs0 hs2)).mul
      (hg₂'_c.comp_continuous (continuous_const.mul Real.continuous_sin)
        (mul_sin_mem_Icc' hs0 hs2))
  have hΦ'_cont : Continuous (Φ' r) :=
    (((hg₁''_c.comp_continuous (continuous_const.mul Real.continuous_cos)
      (mul_cos_mem_Icc hr.1.le hr_mem.2.le)).mul Real.continuous_cos).mul
      (hg₂'_c.comp_continuous (continuous_const.mul Real.continuous_sin)
        (mul_sin_mem_Icc' hr.1.le hr_mem.2.le))).add
      ((hg₁'_c.comp_continuous (continuous_const.mul Real.continuous_cos)
        (mul_cos_mem_Icc hr.1.le hr_mem.2.le)).mul
        ((hg₂''_c.comp_continuous (continuous_const.mul Real.continuous_sin)
          (mul_sin_mem_Icc' hr.1.le hr_mem.2.le)).mul Real.continuous_sin))
  have h_meas : ∀ᶠ s in 𝓝 r, AEStronglyMeasurable (Φ s)
      (volume.restrict (uIoc 0 (2 * Real.pi))) := by
    filter_upwards [Ioo_mem_nhds hr_mem.1 hr_mem.2] with s hs
    exact (hΦ_cont (hr₁.trans hs.1).le hs.2.le).continuousOn.aestronglyMeasurable
      measurableSet_uIoc
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) → ∀ s ∈ Ioo r₁ r₂,
      ‖Φ' s θ‖ ≤ max M₁'' 0 * max M₂' 0 + max M₁' 0 * max M₂'' 0 :=
    Eventually.of_forall fun θ _ s hs ↦ by
      have hs0 := (hr₁.trans hs.1).le
      have hb1'' := (hM₁'' _ (mul_cos_mem_Icc hs0 hs.2.le θ)).trans (le_max_left M₁'' 0)
      have hb2' := (hM₂' _ (mul_sin_mem_Icc' hs0 hs.2.le θ)).trans (le_max_left M₂' 0)
      have hb1' := (hM₁' _ (mul_cos_mem_Icc hs0 hs.2.le θ)).trans (le_max_left M₁' 0)
      have hb2'' := (hM₂'' _ (mul_sin_mem_Icc' hs0 hs.2.le θ)).trans (le_max_left M₂'' 0)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.cos θ)]
        exact mul_le_mul ((mul_le_mul hb1'' (Real.abs_cos_le_one θ) (abs_nonneg _)
          (le_max_right M₁'' 0)).trans_eq (mul_one _)) hb2' (norm_nonneg _) (le_max_right M₁'' 0)
      · rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.sin θ)]
        exact mul_le_mul hb1' ((mul_le_mul hb2'' (Real.abs_sin_le_one θ) (abs_nonneg _)
          (le_max_right M₂'' 0)).trans_eq (mul_one _)) (by positivity) (le_max_right M₁' 0)
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ uIoc 0 (2 * Real.pi) → ∀ s ∈ Ioo r₁ r₂,
      HasDerivAt (fun x ↦ Φ x θ) (Φ' s θ) s := Eventually.of_forall fun θ _ s hs ↦
    ((hasDerivAt_chiconeInvDeriv hwF (hsubF (mul_cos_mem_Icc (hr₁.trans hs.1).le hs.2.le θ))).comp
      s (by simpa using (hasDerivAt_id s).mul_const (Real.cos θ))).mul
      ((hasDerivAt_chiconeInvDeriv hwG
        (hsubG (mul_sin_mem_Icc' (hr₁.trans hs.1).le hs.2.le θ))).comp s
        (by simpa using (hasDerivAt_id s).mul_const (Real.sin θ)))
  obtain ⟨_, hd⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds hr_mem.1 hr_mem.2) h_meas
    ((hΦ_cont hr.1.le hr_mem.2.le).intervalIntegrable 0 (2 * Real.pi))
    hΦ'_cont.aestronglyMeasurable h_bound intervalIntegrable_const h_diff
  let p₁ : ℝ → ℝ := fun θ ↦ g₁'' (r * Real.cos θ) * Real.cos θ * g₂' (r * Real.sin θ)
  let p₂ : ℝ → ℝ := fun θ ↦ g₁' (r * Real.cos θ) * g₂'' (r * Real.sin θ) * Real.sin θ
  have hp₁_cont : Continuous p₁ :=
    ((hg₁''_c.comp_continuous (continuous_const.mul Real.continuous_cos)
      (mul_cos_mem_Icc hr.1.le hr_mem.2.le)).mul Real.continuous_cos).mul
      (hg₂'_c.comp_continuous (continuous_const.mul Real.continuous_sin)
        (mul_sin_mem_Icc' hr.1.le hr_mem.2.le))
  have hp₂_cont : Continuous p₂ :=
    ((hg₁'_c.comp_continuous (continuous_const.mul Real.continuous_cos)
      (mul_cos_mem_Icc hr.1.le hr_mem.2.le)).mul
      (hg₂''_c.comp_continuous (continuous_const.mul Real.continuous_sin)
        (mul_sin_mem_Icc' hr.1.le hr_mem.2.le))).mul Real.continuous_sin
  have hp₁_per : Function.Periodic p₁ (2 * Real.pi) := fun θ ↦ by
    dsimp [p₁]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hp₁_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), p₁ θ = ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
      (g₁'' (r * Real.cos θ) - g₁'' (-r * Real.cos θ)) * Real.cos θ * g₂' (r * Real.sin θ) := by
    have hshift := hp₁_per.intervalIntegral_add_eq (-Real.pi / 2) 0
    rw [zero_add, show -Real.pi / 2 + 2 * Real.pi = 3 * Real.pi / 2 by ring] at hshift
    rw [← hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hp₁_cont.intervalIntegrable (-Real.pi / 2) (Real.pi / 2))
      (hp₁_cont.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
    have hcomp := intervalIntegral.integral_comp_sub_left p₁ Real.pi
      (a := -Real.pi / 2) (b := Real.pi / 2)
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      show Real.pi - -Real.pi / 2 = 3 * Real.pi / 2 by ring] at hcomp
    have hp₁_sub : Continuous fun θ ↦ p₁ (Real.pi - θ) :=
      hp₁_cont.comp (continuous_const.sub continuous_id)
    rw [← hcomp, ← intervalIntegral.integral_add (hp₁_cont.intervalIntegrable _ _ (μ := volume))
      (hp₁_sub.intervalIntegrable _ _ (μ := volume))]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [Pi.add_apply, p₁]
    rw [Real.cos_pi_sub, Real.sin_pi_sub, show r * -Real.cos θ = -r * Real.cos θ by ring]; ring
  have hp₂_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), p₂ θ = ∫ θ in (0 : ℝ)..Real.pi,
      g₁' (r * Real.cos θ) * (g₂'' (r * Real.sin θ) - g₂'' (-r * Real.sin θ)) * Real.sin θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hp₂_cont.intervalIntegrable 0 Real.pi)
      (hp₂_cont.intervalIntegrable Real.pi (2 * Real.pi))]
    have hcomp := intervalIntegral.integral_comp_sub_left p₂ (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hcomp
    have hp₂_sub : Continuous fun θ ↦ p₂ (2 * Real.pi - θ) :=
      hp₂_cont.comp (continuous_const.sub continuous_id)
    rw [← hcomp, ← intervalIntegral.integral_add
      (hp₂_cont.intervalIntegrable 0 Real.pi (μ := volume))
      (hp₂_sub.intervalIntegrable 0 Real.pi (μ := volume))]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [Pi.add_apply, p₂]
    rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub, show r * -Real.sin θ = -r * Real.sin θ by ring]
    ring
  have hd_s : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ s θ)
      ((1 / 2 : ℝ) * ((∫ θ in (0 : ℝ)..(2 * Real.pi), p₁ θ) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), p₂ θ)) r := by
    refine (hd.const_mul (1 / 2 : ℝ)).congr_deriv ?_; congr 1
    rw [← intervalIntegral.integral_add (hp₁_cont.intervalIntegrable 0 (2 * Real.pi) (μ := volume))
      (hp₂_cont.intervalIntegrable 0 (2 * Real.pi) (μ := volume))]
    exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp only [Pi.add_apply, Φ', p₁, p₂]; ring
  refine ((hd_s.comp E (Real.hasDerivAt_sqrt hE.1.ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds hE.1 hE.2] with E' _; rfl
  · rw [separablePeriodDeriv_apply, ← hp₁_eq, ← hp₂_eq]; ring

/-- Small-oscillation limit of the separable period function as `E → 0⁺`:
`separablePeriod ... E → 2 * π / √(F''(x₀) * G''(y₀))`. -/
theorem tendsto_separablePeriod_zero :
    Tendsto (fun E ↦ separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
      (𝓝[>] 0) (𝓝 (2 * Real.pi / Real.sqrt (F'' x₀ * G'' y₀))) := by
  set r_m := Real.sqrt (min E_F E_G)
  have hr_m : 0 < r_m := Real.sqrt_pos.mpr (lt_min hwF.E_max_pos hwG.E_max_pos)
  let r₀ := r_m / 2
  set g₁' := chiconeInvDeriv F F' F'' x_lo x_hi x₀
  set g₂' := chiconeInvDeriv G G' G'' y_lo y_hi y₀
  have hsubF : Icc (-r₀) r₀ ⊆ Ioo (-Real.sqrt E_F) (Real.sqrt E_F) := fun u hu ↦
    mem_well_radius_left E_F E_G (abs_lt.mpr ⟨by dsimp [r₀] at hu; linarith [hu.1],
      by dsimp [r₀] at hu; linarith [hu.2]⟩)
  have hsubG : Icc (-r₀) r₀ ⊆ Ioo (-Real.sqrt E_G) (Real.sqrt E_G) := fun u hu ↦
    mem_well_radius_right E_F E_G (abs_lt.mpr ⟨by dsimp [r₀] at hu; linarith [hu.1],
      by dsimp [r₀] at hu; linarith [hu.2]⟩)
  have hg₁_c := (continuousOn_chiconeInvDeriv hwF).mono hsubF
  have hg₂_c := (continuousOn_chiconeInvDeriv hwG).mono hsubG
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁_c
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂_c
  have hg₁_at0 := (continuousOn_chiconeInvDeriv hwF).continuousAt (Ioo_mem_nhds
    (neg_neg_of_pos (Real.sqrt_pos.mpr hwF.E_max_pos)) (Real.sqrt_pos.mpr hwF.E_max_pos))
  have hg₂_at0 := (continuousOn_chiconeInvDeriv hwG).continuousAt (Ioo_mem_nhds
    (neg_neg_of_pos (Real.sqrt_pos.mpr hwG.E_max_pos)) (Real.sqrt_pos.mpr hwG.E_max_pos))
  have hint_lim : Tendsto (fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      g₁' (r * Real.cos θ) * g₂' (r * Real.sin θ)) (𝓝[>] 0)
      (𝓝 (∫ _ in (0 : ℝ)..(2 * Real.pi), g₁' 0 * g₂' 0)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ max M₁ 0 * max M₂ 0) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr_m)] with r hr
      exact ((hg₁_c.comp_continuous (continuous_const.mul Real.continuous_cos)
        (mul_cos_mem_Icc hr.1.le hr.2.le)).mul
        (hg₂_c.comp_continuous (continuous_const.mul Real.continuous_sin)
          (mul_sin_mem_Icc' hr.1.le hr.2.le))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hr_m)] with r hr
      refine Eventually.of_forall fun θ _ ↦ ?_
      rw [norm_mul]
      exact mul_le_mul ((hM₁ _ (mul_cos_mem_Icc hr.1.le hr.2.le θ)).trans (le_max_left M₁ 0))
        ((hM₂ _ (mul_sin_mem_Icc' hr.1.le hr.2.le θ)).trans (le_max_left M₂ 0))
        (norm_nonneg _) (le_max_right M₁ 0)
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hc : Tendsto (fun r : ℝ ↦ r * Real.cos θ) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Continuous.tendsto (by fun_prop : Continuous fun r : ℝ ↦ r * Real.cos θ) 0
          ).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hs : Tendsto (fun r : ℝ ↦ r * Real.sin θ) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Continuous.tendsto (by fun_prop : Continuous fun r : ℝ ↦ r * Real.sin θ) 0
          ).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact (hg₁_at0.tendsto.comp hc).mul (hg₂_at0.tendsto.comp hs)
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt
      (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (by filter_upwards [self_mem_nhdsWithin] with E (hE : 0 < E); exact Real.sqrt_pos.mpr hE)
  have hval : (1 / 2 : ℝ) * ∫ _ in (0 : ℝ)..(2 * Real.pi), g₁' 0 * g₂' 0 =
      2 * Real.pi / Real.sqrt (F'' x₀ * G'' y₀) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    simp only [g₁', g₂', chiconeInvDeriv_apply, ↓reduceIte, Real.sqrt_div two_pos.le,
      Real.sqrt_mul hwF.deriv2_center_pos.le]
    have hsq2 := Real.mul_self_sqrt two_pos.le
    have hF2 : 0 < Real.sqrt (F'' x₀) := Real.sqrt_pos.mpr hwF.deriv2_center_pos
    have hG2 : 0 < Real.sqrt (G'' y₀) := Real.sqrt_pos.mpr hwG.deriv2_center_pos
    field_simp [hF2.ne', hG2.ne']; linarith
  rw [← hval]
  exact ((hint_lim.const_mul (1 / 2 : ℝ)).comp hsqrt_tend).congr fun _ ↦ rfl

private lemma separablePeriodDeriv_sign_aux {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmonoF : s = 1 → StrictMonoOn (chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀)
      (Ioo (-Real.sqrt E_F) (Real.sqrt E_F)))
    (hantiF : s = -1 → StrictAntiOn (chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀)
      (Ioo (-Real.sqrt E_F) (Real.sqrt E_F)))
    (hmonoG : s = 1 → StrictMonoOn (chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀)
      (Ioo (-Real.sqrt E_G) (Real.sqrt E_G)))
    (hantiG : s = -1 → StrictAntiOn (chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀)
      (Ioo (-Real.sqrt E_G) (Real.sqrt E_G)))
    {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    0 < s * separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ E := by
  set r := Real.sqrt E; set r_m := Real.sqrt (min E_F E_G)
  have hr : 0 < r := Real.sqrt_pos.mpr hE.1
  have hr_lt : r < r_m := Real.sqrt_lt_sqrt hE.1.le hE.2
  set g₁' := chiconeInvDeriv F F' F'' x_lo x_hi x₀
  set g₁'' := chiconeInvSecondDeriv F F' F'' F''' x_lo x_hi x₀
  set g₂' := chiconeInvDeriv G G' G'' y_lo y_hi y₀
  set g₂'' := chiconeInvSecondDeriv G G' G'' G''' y_lo y_hi y₀
  have hc₁ : Continuous (fun θ ↦ s * (g₁'' (r * Real.cos θ) - g₁'' (-r * Real.cos θ)) *
      Real.cos θ * g₂' (r * Real.sin θ)) := by
    have h1 := (continuousOn_chiconeInvSecondDeriv hwF).comp_continuous
      (by fun_prop : Continuous fun θ : ℝ ↦ r * Real.cos θ)
      fun θ ↦ mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt θ)
    have h2 := (continuousOn_chiconeInvSecondDeriv hwF).comp_continuous
      (by fun_prop : Continuous fun θ : ℝ ↦ -r * Real.cos θ) fun θ ↦ mem_well_radius_left E_F E_G
        (by rw [neg_mul, abs_neg]; exact abs_mul_cos_lt hr.le hr_lt θ)
    have h3 := (continuousOn_chiconeInvDeriv hwG).comp_continuous
      (by fun_prop : Continuous fun θ : ℝ ↦ r * Real.sin θ)
      fun θ ↦ mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt θ)
    exact ((continuous_const.mul (h1.sub h2)).mul Real.continuous_cos).mul h3
  have hc₂ : Continuous (fun θ ↦ g₁' (r * Real.cos θ) *
      (s * (g₂'' (r * Real.sin θ) - g₂'' (-r * Real.sin θ))) * Real.sin θ) := by
    have h1 := (continuousOn_chiconeInvDeriv hwF).comp_continuous
      (by fun_prop : Continuous fun θ : ℝ ↦ r * Real.cos θ)
      fun θ ↦ mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt θ)
    have h2 := (continuousOn_chiconeInvSecondDeriv hwG).comp_continuous
      (by fun_prop : Continuous fun θ : ℝ ↦ r * Real.sin θ)
      fun θ ↦ mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt θ)
    have h3 := (continuousOn_chiconeInvSecondDeriv hwG).comp_continuous
      (by fun_prop : Continuous fun θ : ℝ ↦ -r * Real.sin θ)
      fun θ ↦ mem_well_radius_right E_F E_G
        (by rw [neg_mul, abs_neg]; exact abs_mul_sin_lt hr.le hr_lt θ)
    exact (h1.mul (continuous_const.mul (h2.sub h3))).mul Real.continuous_sin
  rw [separablePeriodDeriv_apply, show ∀ c a b : ℝ, s * (c * (a + b)) = c * (s * a + s * b) by
    intros; ring, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (fun θ _ ↦ by ring : ∀ θ ∈ uIcc (-Real.pi / 2) (Real.pi / 2),
      s * ((g₁'' (r * Real.cos θ) - g₁'' (-r * Real.cos θ)) * Real.cos θ * g₂' (r * Real.sin θ)) =
        s * (g₁'' (r * Real.cos θ) - g₁'' (-r * Real.cos θ)) * Real.cos θ * g₂' (r * Real.sin θ)),
    intervalIntegral.integral_congr (fun θ _ ↦ by ring : ∀ θ ∈ uIcc (0 : ℝ) Real.pi,
      s * (g₁' (r * Real.cos θ) * (g₂'' (r * Real.sin θ) - g₂'' (-r * Real.sin θ)) * Real.sin θ) =
        g₁' (r * Real.cos θ) * (s * (g₂'' (r * Real.sin θ) - g₂'' (-r * Real.sin θ))) *
          Real.sin θ)]
  refine mul_pos (by positivity) (add_pos
    (integral_pos_of_pos_on_Ioo (by linarith [Real.pi_pos]) hc₁.continuousOn fun θ hθ ↦ ?_)
    (integral_pos_of_pos_on_Ioo Real.pi_pos hc₂.continuousOn fun θ hθ ↦ ?_))
  · have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have hm1 : -r * Real.cos θ ∈ Ioo (-Real.sqrt E_F) (Real.sqrt E_F) :=
      mem_well_radius_left E_F E_G (by rw [neg_mul, abs_neg]; exact abs_mul_cos_lt hr.le hr_lt θ)
    have hm2 := mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt θ)
    have hdiff : 0 < s * (g₁'' (r * Real.cos θ) - g₁'' (-r * Real.cos θ)) := by
      rcases hs with rfl | rfl
      · simpa using sub_pos.mpr (hmonoF rfl hm1 hm2 (by nlinarith))
      · have := hantiF rfl hm1 hm2 (by nlinarith); nlinarith
    exact mul_pos (mul_pos hdiff hcos)
      (chiconeInvDeriv_pos hwG (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt θ)))
  · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hm1 : -r * Real.sin θ ∈ Ioo (-Real.sqrt E_G) (Real.sqrt E_G) :=
      mem_well_radius_right E_F E_G (by rw [neg_mul, abs_neg]; exact abs_mul_sin_lt hr.le hr_lt θ)
    have hm2 := mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt θ)
    have hdiff : 0 < s * (g₂'' (r * Real.sin θ) - g₂'' (-r * Real.sin θ)) := by
      rcases hs with rfl | rfl
      · simpa using sub_pos.mpr (hmonoG rfl hm1 hm2 (by nlinarith))
      · have := hantiG rfl hm1 hm2 (by nlinarith); nlinarith
    exact mul_pos (mul_pos
      (chiconeInvDeriv_pos hwF (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt θ)))
      hdiff) hsin

/-- Positive-numerator criterion for separable Hamiltonian period functions (derivative form). -/
theorem separablePeriod_hasDerivAt_pos
    (hnumF : ∀ x ∈ Ioo x_lo x_hi, x ≠ x₀ → 0 < chiconeNumerator F F' F'' F''' x)
    (hnumG : ∀ y ∈ Ioo y_lo y_hi, y ≠ y₀ → 0 < chiconeNumerator G G' G'' G''' y)
    {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    HasDerivAt (fun E' ↦ separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E')
      (separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ E) E ∧
      0 < separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ E := by
  refine ⟨hasDerivAt_separablePeriod hwF hwG hE, ?_⟩
  simpa using separablePeriodDeriv_sign_aux hwF hwG (s := 1) (Or.inl rfl)
    (fun _ ↦ strictMonoOn_chiconeInvSecondDeriv hwF hnumF) (fun h ↦ by norm_num at h)
    (fun _ ↦ strictMonoOn_chiconeInvSecondDeriv hwG hnumG) (fun h ↦ by norm_num at h) hE

/-- Strict monotonicity of `separablePeriod` on `(0, min E_F E_G)` when `chiconeNumerator > 0`
off the centers of both wells. -/
theorem separablePeriod_strictMonoOn
    (hnumF : ∀ x ∈ Ioo x_lo x_hi, x ≠ x₀ → 0 < chiconeNumerator F F' F'' F''' x)
    (hnumG : ∀ y ∈ Ioo y_lo y_hi, y ≠ y₀ → 0 < chiconeNumerator G G' G'' G''' y) :
    StrictMonoOn (fun E ↦ separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
      (Ioo 0 (min E_F E_G)) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 (min E_F E_G))
    (fun _ hE ↦
      (separablePeriod_hasDerivAt_pos hwF hwG hnumF hnumG hE).1.continuousAt.continuousWithinAt)
    fun _ hE ↦ by
      rw [interior_Ioo] at hE
      obtain ⟨hd, hp⟩ := separablePeriod_hasDerivAt_pos hwF hwG hnumF hnumG hE; rwa [hd.deriv]

/-- Dual negative-numerator criterion for separable Hamiltonian period functions. -/
theorem separablePeriod_hasDerivAt_neg
    (hnumF : ∀ x ∈ Ioo x_lo x_hi, x ≠ x₀ → chiconeNumerator F F' F'' F''' x < 0)
    (hnumG : ∀ y ∈ Ioo y_lo y_hi, y ≠ y₀ → chiconeNumerator G G' G'' G''' y < 0)
    {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    HasDerivAt (fun E' ↦ separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E')
      (separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ E) E ∧
      separablePeriodDeriv F F' F'' F''' G G' G'' G''' x_lo x_hi x₀ y_lo y_hi y₀ E < 0 := by
  refine ⟨hasDerivAt_separablePeriod hwF hwG hE, ?_⟩
  have h := separablePeriodDeriv_sign_aux hwF hwG (s := -1) (Or.inr rfl)
    (fun h ↦ by norm_num at h) (fun _ ↦ strictAntiOn_chiconeInvSecondDeriv hwF hnumF)
    (fun h ↦ by norm_num at h) (fun _ ↦ strictAntiOn_chiconeInvSecondDeriv hwG hnumG) hE
  linarith

/-- Dual strict antitonicity of `separablePeriod` on `(0, min E_F E_G)` when `chiconeNumerator < 0`
off the centers of both wells. -/
theorem separablePeriod_strictAntiOn
    (hnumF : ∀ x ∈ Ioo x_lo x_hi, x ≠ x₀ → chiconeNumerator F F' F'' F''' x < 0)
    (hnumG : ∀ y ∈ Ioo y_lo y_hi, y ≠ y₀ → chiconeNumerator G G' G'' G''' y < 0) :
    StrictAntiOn (fun E ↦ separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
      (Ioo 0 (min E_F E_G)) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 (min E_F E_G))
    (fun _ hE ↦
      (separablePeriod_hasDerivAt_neg hwF hwG hnumF hnumG hE).1.continuousAt.continuousWithinAt)
    fun _ hE ↦ by
      rw [interior_Ioo] at hE
      obtain ⟨hd, hn⟩ := separablePeriod_hasDerivAt_neg hwF hwG hnumF hnumG hE; rwa [hd.deriv]

end SeparablePeriodTheory

/-- Shifted-energy strict monotonicity of `separablePeriod` for unnormalized potentials `V₁, V₂`
with minima at `x₀, y₀` and well energy caps `E_F, E_G`. -/
theorem separablePeriod_strictMonoOn_shifted
    {V₁ V₁' V₁'' V₁''' V₂ V₂' V₂'' V₂''' : ℝ → ℝ}
    {x_lo x_hi x₀ E_F y_lo y_hi y₀ E_G : ℝ}
    (hw₁ : IsHamiltonianWell (fun x ↦ V₁ x - V₁ x₀) V₁' V₁'' V₁''' x_lo x_hi x₀ (E_F - V₁ x₀))
    (hw₂ : IsHamiltonianWell (fun y ↦ V₂ y - V₂ y₀) V₂' V₂'' V₂''' y_lo y_hi y₀ (E_G - V₂ y₀))
    (hnum₁ : ∀ x ∈ Ioo x_lo x_hi, x ≠ x₀ →
      0 < chiconeNumerator (fun t ↦ V₁ t - V₁ x₀) V₁' V₁'' V₁''' x)
    (hnum₂ : ∀ y ∈ Ioo y_lo y_hi, y ≠ y₀ →
      0 < chiconeNumerator (fun t ↦ V₂ t - V₂ y₀) V₂' V₂'' V₂''' y) :
    StrictMonoOn
      (fun E ↦ separablePeriod (fun x ↦ V₁ x - V₁ x₀) V₁' V₁'' (fun y ↦ V₂ y - V₂ y₀) V₂' V₂''
        x_lo x_hi x₀ y_lo y_hi y₀ (E - (V₁ x₀ + V₂ y₀)))
      (Ioo (V₁ x₀ + V₂ y₀) (V₁ x₀ + V₂ y₀ + min (E_F - V₁ x₀) (E_G - V₂ y₀))) := by
  have hmono := separablePeriod_strictMonoOn hw₁ hw₂ hnum₁ hnum₂
  intro E₁ hE₁ E₂ hE₂ hlt
  exact hmono ⟨sub_pos.mpr hE₁.1, by linarith [hE₁.2]⟩
    ⟨sub_pos.mpr hE₂.1, by linarith [hE₂.2]⟩ (by linarith)

/-! ### Section 2: Schaaf's fourth-order criterion -/

/-- Packaging of `IsHamiltonianWell` from strict convexity `W'' > 0` on `(v_lo, v_hi)` together
with turning-point existence. -/
theorem isHamiltonianWell_of_deriv2_pos {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ E_max : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hE : 0 < E_max)
    (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W (W' v) v)
    (hW' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' v) v)
    (hW'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' v) v)
    (hW''' : ContinuousOn W''' (Ioo v_lo v_hi))
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hleft : ∀ E ∈ Ioo 0 E_max, ∃ y ∈ Ioo v_lo v₀, W y = E)
    (hright : ∀ E ∈ Ioo 0 E_max, ∃ z ∈ Ioo v₀ v_hi, W z = E) :
    IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max := by
  have hmono : StrictMonoOn W' (Ioo v_lo v_hi) := strictMonoOn_of_deriv_pos
    (convex_Ioo v_lo v_hi) (fun v hv ↦ (hW' v hv).continuousAt.continuousWithinAt) fun v hv ↦ by
      rw [interior_Ioo] at hv; rw [(hW' v hv).deriv]; exact hW''_pos v hv
  refine ⟨hlo, hhi, hE, hW0, hW'0, hW''_pos v₀ ⟨hlo, hhi⟩, hW, hW', hW'', hW''',
    fun v hv ↦ hW'0 ▸ hmono ⟨hv.1, hv.2.trans hhi⟩ ⟨hlo, hhi⟩ hv.2,
    fun v hv ↦ hW'0 ▸ hmono ⟨hlo, hhi⟩ ⟨hlo.trans hv.1, hv.2⟩ hv.1, hleft, hright⟩

private lemma hasDerivAt_schaafAux {W W' W'' W''' W'''' : ℝ → ℝ} {v : ℝ}
    (hW : HasDerivAt W (W' v) v) (hW' : HasDerivAt W' (W'' v) v)
    (hW'' : HasDerivAt W'' (W''' v) v) (hW''' : HasDerivAt W''' (W'''' v) v)
    (hW''_pos : 0 < W'' v) :
    HasDerivAt (fun x ↦ (W'' x) ^ (-(5 / 3 : ℝ)) * chiconeNumerator W W' W'' W''' x)
      ((W'' v) ^ (-(8 / 3 : ℝ)) * ((2 / 3 : ℝ) * W v * W' v *
        (5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v))) v := by
  have hnum : HasDerivAt (chiconeNumerator W W' W'' W''')
      (10 * W v * W'' v * W''' v - 5 * (W' v) ^ 2 * W''' v - 2 * W v * W' v * W'''' v) v := by
    have h1 := ((hW.const_mul 6).mul (hW''.pow 2)).sub (((hW'.pow 2).const_mul 3).mul hW'')
    have h2 := h1.sub (((hW.const_mul 2).mul hW').mul hW''')
    refine (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (chiconeNumerator_apply _ _ _ _ _).symm)).congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    simp only [Nat.add_one_sub_one, pow_one]; ring
  have hpow : HasDerivAt (fun x ↦ (W'' x) ^ (-(5 / 3 : ℝ)))
      (-(5 / 3 : ℝ) * (W'' v) ^ (-(8 / 3 : ℝ)) * W''' v) v := by
    refine ((Real.hasDerivAt_rpow_const (p := -(5 / 3 : ℝ)) (Or.inl hW''_pos.ne')).comp v
      hW'').congr_deriv ?_
    rw [show -(5 / 3 : ℝ) - 1 = -(8 / 3 : ℝ) by norm_num]
  have hrpow : (W'' v) ^ (-(5 / 3 : ℝ)) = W'' v * (W'' v) ^ (-(8 / 3 : ℝ)) := by
    calc (W'' v) ^ (-(5 / 3 : ℝ)) = (W'' v) ^ ((1 : ℝ) + -(8 / 3 : ℝ)) := by norm_num
      _ = (W'' v) ^ (1 : ℝ) * (W'' v) ^ (-(8 / 3 : ℝ)) := Real.rpow_add hW''_pos _ _
      _ = W'' v * (W'' v) ^ (-(8 / 3 : ℝ)) := by rw [Real.rpow_one]
  refine (hpow.mul hnum).congr_deriv ?_
  rw [hrpow, chiconeNumerator_apply]; ring

private lemma schaaf_sign_aux {W W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v₀ s : ℝ}
    (hs : s = 1 ∨ s = -1) (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W (W' v) v)
    (hW' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' v) v)
    (hW'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' v) v)
    (hW''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' v) v)
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, 0 < s * (5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v)) :
    (∀ v ∈ Ioo v_lo v₀, W' v < 0) ∧ (∀ v ∈ Ioo v₀ v_hi, 0 < W' v) ∧
      ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → 0 < s * chiconeNumerator W W' W'' W''' v := by
  have hmono : StrictMonoOn W' (Ioo v_lo v_hi) := strictMonoOn_of_deriv_pos (convex_Ioo v_lo v_hi)
    (fun v hv ↦ (hW' v hv).continuousAt.continuousWithinAt) fun v hv ↦ by
      rw [interior_Ioo] at hv; rw [(hW' v hv).deriv]; exact hW''_pos v hv
  have hneg : ∀ v ∈ Ioo v_lo v₀, W' v < 0 := fun v hv ↦
    hW'0 ▸ hmono ⟨hv.1, hv.2.trans hhi⟩ ⟨hlo, hhi⟩ hv.2
  have hpos : ∀ v ∈ Ioo v₀ v_hi, 0 < W' v := fun v hv ↦
    hW'0 ▸ hmono ⟨hlo, hhi⟩ ⟨hlo.trans hv.1, hv.2⟩ hv.1
  have hW_pos : ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → 0 < W v := fun v hv hne ↦ by
    have hL : StrictAntiOn W (Ioc v_lo v₀) := strictAntiOn_of_deriv_neg (convex_Ioc v_lo v₀)
      (fun u hu ↦ (hW u ⟨hu.1, hu.2.trans_lt hhi⟩).continuousAt.continuousWithinAt) fun u hu ↦ by
        rw [interior_Ioc] at hu; rw [(hW u ⟨hu.1, hu.2.trans hhi⟩).deriv]; exact hneg u hu
    have hR : StrictMonoOn W (Ico v₀ v_hi) := strictMonoOn_of_deriv_pos (convex_Ico v₀ v_hi)
      (fun u hu ↦ (hW u ⟨hlo.trans_le hu.1, hu.2⟩).continuousAt.continuousWithinAt) fun u hu ↦ by
        rw [interior_Ico] at hu; rw [(hW u ⟨hlo.trans hu.1, hu.2⟩).deriv]; exact hpos u hu
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hW0 ▸ hL ⟨hv.1, hlt.le⟩ ⟨hlo, le_rfl⟩ hlt
    · exact hW0 ▸ hR ⟨le_rfl, hhi⟩ ⟨hgt.le, hv.2⟩ hgt
  let φ : ℝ → ℝ := fun v ↦ s * ((W'' v) ^ (-(5 / 3 : ℝ)) * chiconeNumerator W W' W'' W''' v)
  have hφ_der : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt φ
      ((W'' v) ^ (-(8 / 3 : ℝ)) * ((2 / 3 : ℝ) * W v * W' v *
        (s * (5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v)))) v := fun v hv ↦ by
    refine ((hasDerivAt_schaafAux (hW v hv) (hW' v hv) (hW'' v hv) (hW''' v hv)
      (hW''_pos v hv)).const_mul s).congr_deriv ?_; ring
  have hφ0 : φ v₀ = 0 := by simp [φ, chiconeNumerator_apply, hW0, hW'0]
  have hφ_anti : StrictAntiOn φ (Ioc v_lo v₀) := strictAntiOn_of_deriv_neg (convex_Ioc v_lo v₀)
    (fun v hv ↦ (hφ_der v ⟨hv.1, hv.2.trans_lt hhi⟩).continuousAt.continuousWithinAt) fun v hv ↦ by
      rw [interior_Ioc] at hv; have hvm : v ∈ Ioo v_lo v_hi := ⟨hv.1, hv.2.trans hhi⟩
      rw [(hφ_der v hvm).deriv]
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (hW''_pos v hvm) _)
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
          (mul_pos (by norm_num) (hW_pos v hvm hv.2.ne)) (hneg v hv)) (hschaaf v hvm))
  have hφ_mono : StrictMonoOn φ (Ico v₀ v_hi) := strictMonoOn_of_deriv_pos (convex_Ico v₀ v_hi)
    (fun v hv ↦ (hφ_der v ⟨hlo.trans_le hv.1, hv.2⟩).continuousAt.continuousWithinAt) fun v hv ↦ by
      rw [interior_Ico] at hv; have hvm : v ∈ Ioo v_lo v_hi := ⟨hlo.trans hv.1, hv.2⟩
      rw [(hφ_der v hvm).deriv]
      exact mul_pos (Real.rpow_pos_of_pos (hW''_pos v hvm) _)
        (mul_pos (mul_pos (mul_pos (by norm_num) (hW_pos v hvm hv.1.ne')) (hpos v hv))
          (hschaaf v hvm))
  refine ⟨hneg, hpos, fun v hv hne ↦ ?_⟩
  have hφ_pos : 0 < φ v := (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ hφ0 ▸ hφ_anti ⟨hv.1, hlt.le⟩ ⟨hlo, le_rfl⟩ hlt)
    (fun hgt ↦ hφ0 ▸ hφ_mono ⟨le_rfl, hhi⟩ ⟨hgt.le, hv.2⟩ hgt)
  rw [show φ v = (W'' v) ^ (-(5 / 3 : ℝ)) * (s * chiconeNumerator W W' W'' W''' v) by
    dsimp [φ]; ring] at hφ_pos
  rcases hs with rfl | rfl <;> exact pos_of_mul_pos_right hφ_pos
    (Real.rpow_pos_of_pos (hW''_pos v hv) _).le

/-- **Schaaf's Fourth-Order Criterion (Positive Case)**: on a `C⁴` well interval `(v_lo, v_hi)`
around `v₀` with `W(v₀) = W'(v₀) = 0`, `W'' > 0`, and `5 * (W''')^2 - 3 * W'' * W'''' > 0`,
`W'` changes sign across `v₀` and `chiconeNumerator W W' W'' W''' v > 0` off `v₀`. -/
theorem schaaf_chiconeNumerator_pos {W W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v₀ : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W (W' v) v)
    (hW' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' v) v)
    (hW'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' v) v)
    (hW''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' v) v)
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, 0 < 5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v) :
    (∀ v ∈ Ioo v_lo v₀, W' v < 0) ∧ (∀ v ∈ Ioo v₀ v_hi, 0 < W' v) ∧
      ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → 0 < chiconeNumerator W W' W'' W''' v := by
  simpa using schaaf_sign_aux (s := 1) (Or.inl rfl) hlo hhi hW0 hW'0 hW hW' hW'' hW''' hW''_pos
    fun v hv ↦ by simpa using hschaaf v hv

/-- Dual negative Schaaf criterion: when `5 * (W''')^2 - 3 * W'' * W'''' < 0` on `(v_lo, v_hi)`,
`chiconeNumerator W W' W'' W''' v < 0` for all `v ∈ (v_lo, v_hi) \ {v₀}`. -/
theorem schaaf_chiconeNumerator_neg {W W' W'' W''' W'''' : ℝ → ℝ} {v_lo v_hi v₀ : ℝ}
    (hlo : v_lo < v₀) (hhi : v₀ < v_hi) (hW0 : W v₀ = 0) (hW'0 : W' v₀ = 0)
    (hW : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W (W' v) v)
    (hW' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W' (W'' v) v)
    (hW'' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W'' (W''' v) v)
    (hW''' : ∀ v ∈ Ioo v_lo v_hi, HasDerivAt W''' (W'''' v) v)
    (hW''_pos : ∀ v ∈ Ioo v_lo v_hi, 0 < W'' v)
    (hschaaf : ∀ v ∈ Ioo v_lo v_hi, 5 * (W''' v) ^ 2 - 3 * W'' v * W'''' v < 0) :
    (∀ v ∈ Ioo v_lo v₀, W' v < 0) ∧ (∀ v ∈ Ioo v₀ v_hi, 0 < W' v) ∧
      ∀ v ∈ Ioo v_lo v_hi, v ≠ v₀ → chiconeNumerator W W' W'' W''' v < 0 := by
  simpa using schaaf_sign_aux (s := -1) (Or.inr rfl) hlo hhi hW0 hW'0 hW hW' hW'' hW''' hW''_pos
    fun v hv ↦ by simpa using hschaaf v hv

/-- **Schaaf's Separable Period Monotonicity Theorem**: if `F` and `G` form `C⁴` potential wells
with `F'' > 0`, `G'' > 0`, `5 * (F''')^2 - 3 * F'' * F'''' > 0`, and
`5 * (G''')^2 - 3 * G'' * G'''' > 0`, then `separablePeriod` is strictly increasing on
`(0, min E_F E_G)`. -/
theorem schaaf_separablePeriod_strictMonoOn
    {F F' F'' F''' F'''' G G' G'' G''' G'''' : ℝ → ℝ}
    {x_lo x_hi x₀ E_F y_lo y_hi y₀ E_G : ℝ}
    (hwF : IsHamiltonianWell F F' F'' F''' x_lo x_hi x₀ E_F)
    (hwG : IsHamiltonianWell G G' G'' G''' y_lo y_hi y₀ E_G)
    (hF''' : ∀ x ∈ Ioo x_lo x_hi, HasDerivAt F''' (F'''' x) x)
    (hF''_pos : ∀ x ∈ Ioo x_lo x_hi, 0 < F'' x)
    (hschaafF : ∀ x ∈ Ioo x_lo x_hi, 0 < 5 * (F''' x) ^ 2 - 3 * F'' x * F'''' x)
    (hG''' : ∀ y ∈ Ioo y_lo y_hi, HasDerivAt G''' (G'''' y) y)
    (hG''_pos : ∀ y ∈ Ioo y_lo y_hi, 0 < G'' y)
    (hschaafG : ∀ y ∈ Ioo y_lo y_hi, 0 < 5 * (G''' y) ^ 2 - 3 * G'' y * G'''' y) :
    StrictMonoOn (fun E ↦ separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
      (Ioo 0 (min E_F E_G)) :=
  separablePeriod_strictMonoOn hwF hwG
    (schaaf_chiconeNumerator_pos hwF.v_lo_lt hwF.v₀_lt hwF.pot_center hwF.deriv1_center
      hwF.hasDerivAt_pot hwF.hasDerivAt_deriv1 hwF.hasDerivAt_deriv2 hF''' hF''_pos hschaafF).2.2
    (schaaf_chiconeNumerator_pos hwG.v_lo_lt hwG.v₀_lt hwG.pot_center hwG.deriv1_center
      hwG.hasDerivAt_pot hwG.hasDerivAt_deriv1 hwG.hasDerivAt_deriv2 hG''' hG''_pos hschaafG).2.2

/-! ### Section 3: Angular quadrature, explicit periodic orbits, flow and rotation bridges -/

/-- Angular quadrature time map `Φ_E(Θ) = (1 / 2) * ∫ φ in 0..Θ, g₁'(√E cos φ) * g₂'(√E sin φ)`.
-/
noncomputable def separableAngleTime (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E θ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..θ,
    chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos φ) *
      chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin φ)

theorem separableAngleTime_def (F F' F'' G G' G'' : ℝ → ℝ) (x_lo x_hi x₀ y_lo y_hi y₀ E : ℝ) :
    separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E = fun θ ↦
      (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..θ,
        chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos φ) *
          chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin φ) := rfl

@[simp, grind =] theorem separableAngleTime_apply (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E θ : ℝ) :
    separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ =
      (1 / 2 : ℝ) * ∫ φ in (0 : ℝ)..θ,
        chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos φ) *
          chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin φ) := rfl

/-- Inverse `Θ_E : ℝ → ℝ` of `separableAngleTime ... E`. -/
noncomputable def separableAngleInv (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E t : ℝ) : ℝ := by
  classical
  exact if h : ∃ θ : ℝ, separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ = t
    then Classical.choose h else 0

theorem separableAngleInv_def (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E t : ℝ)
    [Decidable (∃ θ : ℝ, separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ = t)] :
    separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E t =
      if h : ∃ θ : ℝ, separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ = t
        then Classical.choose h else 0 := by
  dsimp only [separableAngleInv]; convert rfl

/-- Angular coordinate `θ(t)` along the separable periodic orbit starting at `(xᵢ, yᵢ)` with
orientation `s ∈ {-1, 1}`. -/
noncomputable def separableOrbitAngle (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t : ℝ) : ℝ :=
  separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
    (separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
      (Complex.arg ((chiconeCoord F x₀ xᵢ : ℂ) + (chiconeCoord G y₀ yᵢ : ℂ) * Complex.I)) + s * t)

theorem separableOrbitAngle_def (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ : ℝ) :
    separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ = fun t ↦
      separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
        (separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
          (Complex.arg ((chiconeCoord F x₀ xᵢ : ℂ) + (chiconeCoord G y₀ yᵢ : ℂ) * Complex.I)) +
          s * t) := rfl

@[simp, grind =] theorem separableOrbitAngle_apply (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t : ℝ) :
    separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t =
      separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
        (separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
          (Complex.arg ((chiconeCoord F x₀ xᵢ : ℂ) + (chiconeCoord G y₀ yᵢ : ℂ) * Complex.I)) +
          s * t) := rfl

/-- Explicit global periodic orbit `(x(t), y(t))` of `x' = s * (-G'(y))`, `y' = s * F'(x)`
starting at `(xᵢ, yᵢ)` on level `F(xᵢ) + G(yᵢ) = E`. -/
noncomputable def separablePeriodicOrbit (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t : ℝ) : ℝ × ℝ :=
  (chiconeInv F x_lo x_hi x₀ (Real.sqrt E * Real.cos
      (separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t)),
    chiconeInv G y_lo y_hi y₀ (Real.sqrt E * Real.sin
      (separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t)))

theorem separablePeriodicOrbit_def (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ : ℝ) :
    separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ = fun t ↦
      (chiconeInv F x_lo x_hi x₀ (Real.sqrt E * Real.cos
          (separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t)),
        chiconeInv G y_lo y_hi y₀ (Real.sqrt E * Real.sin
          (separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t))) := rfl

@[simp, grind =] theorem separablePeriodicOrbit_apply (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t : ℝ) :
    separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t =
      (chiconeInv F x_lo x_hi x₀ (Real.sqrt E * Real.cos
          (separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t)),
        chiconeInv G y_lo y_hi y₀ (Real.sqrt E * Real.sin
          (separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t))) := rfl

theorem separableAngleTime_zero (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E : ℝ) :
    separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E 0 = 0 := by
  simp [separableAngleTime_apply]

theorem separableAngleTime_two_pi (F F' F'' G G' G'' : ℝ → ℝ)
    (x_lo x_hi x₀ y_lo y_hi y₀ E : ℝ) :
    separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E (2 * Real.pi) =
      separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E := rfl

private lemma chiconeInv_deriv_mul_potDeriv {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ E_max u : ℝ}
    (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_max)
    (hu : u ∈ Ioo (-Real.sqrt E_max) (Real.sqrt E_max)) :
    W' (chiconeInv W v_lo v_hi v₀ u) * chiconeInvDeriv W W' W'' v_lo v_hi v₀ u = 2 * u := by
  have hc := ((hw.hasDerivAt_pot _ (chiconeInv_mem_Ioo hw hu)).comp u
    (hasDerivAt_chiconeInv hw hu)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun s hs ↦ (chiconeInv_sq hw hs).symm)
  exact hc.unique (by simpa using (hasDerivAt_id u).fun_pow 2)

section OrbitTheory

variable {F F' F'' F''' G G' G'' G''' : ℝ → ℝ} {x_lo x_hi x₀ E_F y_lo y_hi y₀ E_G : ℝ}
  (hwF : IsHamiltonianWell F F' F'' F''' x_lo x_hi x₀ E_F)
  (hwG : IsHamiltonianWell G G' G'' G''' y_lo y_hi y₀ E_G)
include hwF hwG

private lemma angleIntegrand_cont {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    Continuous (fun φ ↦ chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos φ) *
      chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin φ)) := by
  have hr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE.1
  have hr_lt : Real.sqrt E < Real.sqrt (min E_F E_G) := Real.sqrt_lt_sqrt hE.1.le hE.2
  exact ((continuousOn_chiconeInvDeriv hwF).comp_continuous
      (continuous_const.mul Real.continuous_cos)
      fun φ ↦ mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt φ)).mul
    ((continuousOn_chiconeInvDeriv hwG).comp_continuous
      (continuous_const.mul Real.continuous_sin)
      fun φ ↦ mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt φ))

private lemma angleIntegrand_pos {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (φ : ℝ) :
    0 < chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos φ) *
      chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin φ) := by
  have hr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE.1
  have hr_lt : Real.sqrt E < Real.sqrt (min E_F E_G) := Real.sqrt_lt_sqrt hE.1.le hE.2
  exact mul_pos
    (chiconeInvDeriv_pos hwF (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt φ)))
    (chiconeInvDeriv_pos hwG (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt φ)))

theorem hasDerivAt_separableAngleTime {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (θ : ℝ) :
    HasDerivAt (separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
      ((1 / 2 : ℝ) * (chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos θ) *
        chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin θ))) θ :=
  ((intervalIntegral.integral_hasDerivAt_right
    ((angleIntegrand_cont hwF hwG hE).intervalIntegrable 0 θ)
    ((angleIntegrand_cont hwF hwG hE).stronglyMeasurableAtFilter volume (𝓝 θ))
    (angleIntegrand_cont hwF hwG hE).continuousAt).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (separableAngleTime_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm)

theorem strictMono_separableAngleTime {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    StrictMono (separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) :=
  strictMono_of_deriv_pos fun θ ↦ by
    rw [(hasDerivAt_separableAngleTime hwF hwG hE θ).deriv]
    exact mul_pos (by norm_num) (angleIntegrand_pos hwF hwG hE θ)

theorem separableAngleTime_add_zsmul_two_pi {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (k : ℤ) (θ : ℝ) :
    separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E (θ + k * (2 * Real.pi)) =
      separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ +
        k * separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E := by
  let h := fun φ ↦ chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos φ) *
    chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin φ)
  have hper : Function.Periodic h (2 * Real.pi) := fun φ ↦ by
    dsimp [h]; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hc := angleIntegrand_cont hwF hwG hE
  rw [separableAngleTime_apply, separableAngleTime_apply, separablePeriod_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 θ)
      (hc.intervalIntegrable θ (θ + k * (2 * Real.pi))),
    show θ + k * (2 * Real.pi) = θ + k • (2 * Real.pi) by simp [zsmul_eq_mul],
    hper.intervalIntegral_add_zsmul_eq k θ fun _ _ ↦ hc.intervalIntegrable _ _,
    hper.intervalIntegral_add_eq θ 0, zero_add, zsmul_eq_mul]
  ring

theorem separableAngleTime_add_two_pi {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (θ : ℝ) :
    separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E (θ + 2 * Real.pi) =
      separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ +
        separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E := by
  simpa using separableAngleTime_add_zsmul_two_pi hwF hwG hE 1 θ

theorem existsUnique_separableAngleTime_eq {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    ∃! θ : ℝ, separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ = t := by
  set Φ := separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
  set τ := separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
  have hτ : 0 < τ := separablePeriod_pos hwF hwG hE
  have hcont : Continuous Φ := continuous_iff_continuousAt.mpr fun θ ↦
    (hasDerivAt_separableAngleTime hwF hwG hE θ).continuousAt
  let k : ℤ := Int.floor (t / τ)
  have hk1 : (k : ℝ) * τ ≤ t := (le_div_iff₀ hτ).mp (Int.floor_le (t / τ))
  have hk2 : t ≤ ((k + 1 : ℤ) : ℝ) * τ := by
    have := (div_lt_iff₀ hτ).mp (Int.lt_floor_add_one (t / τ)); push_cast at this ⊢; exact this.le
  have hΦk1 : Φ (k * (2 * Real.pi)) = (k : ℝ) * τ := by
    simpa [Φ, τ] using separableAngleTime_add_zsmul_two_pi hwF hwG hE k 0
  have hΦk2 : Φ (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) = ((k + 1 : ℤ) : ℝ) * τ := by
    simpa [Φ, τ] using separableAngleTime_add_zsmul_two_pi hwF hwG hE (k + 1) 0
  have hle : (k : ℝ) * (2 * Real.pi) ≤ ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast; nlinarith [Real.pi_pos]
  have hmem : t ∈ Icc (Φ (k * (2 * Real.pi))) (Φ (((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) :=
    ⟨by rw [hΦk1]; exact hk1, by rw [hΦk2]; exact hk2⟩
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc hle (hcont.continuousOn.mono (subset_univ _)) hmem
  exact ⟨θ, hθ, fun θ' hθ' ↦
    (strictMono_separableAngleTime hwF hwG hE).injective (hθ'.trans hθ.symm)⟩

theorem separableAngleTime_separableAngleInv {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (t : ℝ) : separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
      (separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E t) = t := by
  classical
  have hex : ∃ θ, separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ = t :=
    let ⟨θ, hθ, _⟩ := existsUnique_separableAngleTime_eq hwF hwG hE t; ⟨θ, hθ⟩
  rw [separableAngleInv_def]; simp only [hex, ↓reduceDIte]; exact Classical.choose_spec hex

theorem separableAngleInv_separableAngleTime {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (θ : ℝ) : separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
      (separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ) = θ :=
  (strictMono_separableAngleTime hwF hwG hE).injective
    (separableAngleTime_separableAngleInv hwF hwG hE _)

theorem strictMono_separableAngleInv {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    StrictMono (separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) :=
  fun _ _ hlt ↦ (strictMono_separableAngleTime hwF hwG hE).lt_iff_lt.mp (by
    rwa [separableAngleTime_separableAngleInv hwF hwG hE,
      separableAngleTime_separableAngleInv hwF hwG hE])

theorem continuous_separableAngleInv {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    Continuous (separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) :=
  continuousOn_univ.mp <| strictMono_inv_continuousOn
    ((strictMono_separableAngleTime hwF hwG hE).strictMonoOn (s := univ))
    (fun _ _ ↦ mem_univ _) (fun t _ ↦ separableAngleTime_separableAngleInv hwF hwG hE t)
    convex_univ

theorem separableAngleInv_add_period {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
        (t + separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) =
      separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E t + 2 * Real.pi := by
  apply (strictMono_separableAngleTime hwF hwG hE).injective
  rw [separableAngleTime_separableAngleInv hwF hwG hE, separableAngleTime_add_two_pi hwF hwG hE,
    separableAngleTime_separableAngleInv hwF hwG hE]

theorem separableAngleInv_sub_period {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
        (t - separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) =
      separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E t - 2 * Real.pi := by
  have h := separableAngleInv_add_period hwF hwG hE
    (t - separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
  rw [sub_add_cancel] at h; linarith

theorem hasDerivAt_separableAngleInv {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    HasDerivAt (separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
      (2 / (chiconeInvDeriv F F' F'' x_lo x_hi x₀ (Real.sqrt E * Real.cos
          (separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E t)) *
        chiconeInvDeriv G G' G'' y_lo y_hi y₀ (Real.sqrt E * Real.sin
          (separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E t)))) t := by
  set θ := separableAngleInv F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E t
  have hpos := mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (angleIntegrand_pos hwF hwG hE θ)
  refine ((hasDerivAt_separableAngleTime hwF hwG hE θ).of_local_left_inverse
    (continuous_separableAngleInv hwF hwG hE).continuousAt hpos.ne' (Eventually.of_forall fun s ↦
      separableAngleTime_separableAngleInv hwF hwG hE s)).congr_deriv ?_
  field_simp [hpos.ne']

theorem separableOrbitAngle_zero {E : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (s xᵢ yᵢ : ℝ) :
    separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ 0 =
      Complex.arg ((chiconeCoord F x₀ xᵢ : ℂ) + (chiconeCoord G y₀ yᵢ : ℂ) * Complex.I) := by
  simp only [separableOrbitAngle_apply, mul_zero, add_zero,
    separableAngleInv_separableAngleTime hwF hwG hE]

theorem separableOrbitAngle_add_period {E s : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (hs : s = 1 ∨ s = -1) (xᵢ yᵢ t : ℝ) :
    separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
        (t + separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) =
      separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t +
        s * (2 * Real.pi) := by
  simp only [separableOrbitAngle_apply]
  rcases hs with rfl | rfl
  · simp only [one_mul, ← add_assoc]
    exact separableAngleInv_add_period hwF hwG hE _
  · rw [show ∀ a b : ℝ, a + -1 * (t + b) = (a + -1 * t) - b by intros; ring,
      separableAngleInv_sub_period hwF hwG hE]; ring

private lemma initialAngle_coords {E xᵢ yᵢ : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (hxᵢ : xᵢ ∈ Ioo x_lo x_hi) (hyᵢ : yᵢ ∈ Ioo y_lo y_hi) (hlevel : F xᵢ + G yᵢ = E) :
    let θᵢ := Complex.arg ((chiconeCoord F x₀ xᵢ : ℂ) + (chiconeCoord G y₀ yᵢ : ℂ) * Complex.I)
    Real.sqrt E * Real.cos θᵢ = chiconeCoord F x₀ xᵢ ∧
      Real.sqrt E * Real.sin θᵢ = chiconeCoord G y₀ yᵢ := by
  set uᵢ := chiconeCoord F x₀ xᵢ; set wᵢ := chiconeCoord G y₀ yᵢ
  set z : ℂ := (uᵢ : ℂ) + (wᵢ : ℂ) * Complex.I
  have hnorm : ‖z‖ = Real.sqrt E := by
    have hnsq : ‖z‖ ^ 2 = E := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, chiconeCoord_sq hwF hxᵢ,
        chiconeCoord_sq hwG hyᵢ, hlevel]
    rw [← hnsq, Real.sqrt_sq (norm_nonneg z)]
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith [Real.sqrt_pos.mpr hE.1]
  have hc := Complex.cos_arg hz0; have hs := Complex.sin_arg z
  simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, hnorm] at hc hs
  have hrpos : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE.1).ne'
  exact ⟨by rw [hc, mul_div_cancel₀ _ hrpos], by rw [hs, mul_div_cancel₀ _ hrpos]⟩

/-- Initial condition `(x(0), y(0)) = (xᵢ, yᵢ)` of `separablePeriodicOrbit`. -/
theorem separablePeriodicOrbit_zero {E s xᵢ yᵢ : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (hxᵢ : xᵢ ∈ Ioo x_lo x_hi) (hyᵢ : yᵢ ∈ Ioo y_lo y_hi) (hlevel : F xᵢ + G yᵢ = E) :
    separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ 0 = (xᵢ, yᵢ) := by
  obtain ⟨hc, hs⟩ := initialAngle_coords hwF hwG hE hxᵢ hyᵢ hlevel
  have hF_sq : (chiconeCoord F x₀ xᵢ) ^ 2 < E_F := by
    rw [chiconeCoord_sq hwF hxᵢ]; linarith [hwG.pot_nonneg hyᵢ, hE.2, min_le_left E_F E_G]
  have hG_sq : (chiconeCoord G y₀ yᵢ) ^ 2 < E_G := by
    rw [chiconeCoord_sq hwG hyᵢ]; linarith [hwF.pot_nonneg hxᵢ, hE.2, min_le_right E_F E_G]
  have hu_mem : chiconeCoord F x₀ xᵢ ∈ Ioo (-Real.sqrt E_F) (Real.sqrt E_F) :=
    abs_lt.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hF_sq)
  have hw_mem : chiconeCoord G y₀ yᵢ ∈ Ioo (-Real.sqrt E_G) (Real.sqrt E_G) :=
    abs_lt.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hG_sq)
  simp only [separablePeriodicOrbit_apply, separableOrbitAngle_zero hwF hwG hE, hc, hs]
  exact Prod.ext (chiconeInv_eq_of_coord_eq hwF hu_mem hxᵢ rfl)
    (chiconeInv_eq_of_coord_eq hwG hw_mem hyᵢ rfl)

/-- Well-domain membership `x(t) ∈ (x_lo, x_hi)` and `y(t) ∈ (y_lo, y_hi)` along
`separablePeriodicOrbit`. -/
theorem separablePeriodicOrbit_mem {E s xᵢ yᵢ : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t).1 ∈
        Ioo x_lo x_hi ∧
      (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t).2 ∈
        Ioo y_lo y_hi := by
  have hr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE.1
  have hr_lt : Real.sqrt E < Real.sqrt (min E_F E_G) := Real.sqrt_lt_sqrt hE.1.le hE.2
  simp only [separablePeriodicOrbit_apply]
  exact ⟨chiconeInv_mem_Ioo hwF (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt _)),
    chiconeInv_mem_Ioo hwG (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt _))⟩

/-- Energy conservation `F(x(t)) + G(y(t)) = E` along `separablePeriodicOrbit`. -/
theorem separablePeriodicOrbit_energy {E s xᵢ yᵢ : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    F (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t).1 +
      G (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t).2 = E := by
  have hr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE.1
  have hr_lt : Real.sqrt E < Real.sqrt (min E_F E_G) := Real.sqrt_lt_sqrt hE.1.le hE.2
  set θ := separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t
  rw [separablePeriodicOrbit_apply]
  rw [chiconeInv_sq hwF (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt θ)),
    chiconeInv_sq hwG (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt θ))]
  calc (Real.sqrt E * Real.cos θ) ^ 2 + (Real.sqrt E * Real.sin θ) ^ 2
      = Real.sqrt E ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = E := by rw [Real.cos_sq_add_sin_sq, Real.sq_sqrt hE.1.le, mul_one]

/-- Every point of `separablePeriodicOrbit` at energy `E > 0` avoids the center `(x₀, y₀)`. -/
theorem separablePeriodicOrbit_ne_center {E s xᵢ yᵢ : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (t : ℝ) :
    separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t ≠ (x₀, y₀) := by
  intro heq
  have h := separablePeriodicOrbit_energy hwF hwG hE (s := s) (xᵢ := xᵢ) (yᵢ := yᵢ) t
  rw [heq] at h; dsimp at h
  rw [hwF.pot_center, hwG.pot_center, zero_add] at h
  linarith [hE.1]

/-- Global ODE verification: `separablePeriodicOrbit` solves `x'(t) = s * (-G'(y(t)))` and
`y'(t) = s * F'(x(t))` everywhere on `ℝ`. -/
theorem hasDerivAt_separablePeriodicOrbit {E s xᵢ yᵢ : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    let γ := separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
    HasDerivAt (fun u ↦ (γ u).1) (s * (-G' (γ t).2)) t ∧
      HasDerivAt (fun u ↦ (γ u).2) (s * F' (γ t).1) t := by
  set r := Real.sqrt E; have hr : 0 < r := Real.sqrt_pos.mpr hE.1
  have hr_lt : r < Real.sqrt (min E_F E_G) := Real.sqrt_lt_sqrt hE.1.le hE.2
  set θ₀ := Complex.arg ((chiconeCoord F x₀ xᵢ : ℂ) + (chiconeCoord G y₀ yᵢ : ℂ) * Complex.I)
  set t₀ := separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E θ₀
  set θ := separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
  have hlin : HasDerivAt (fun u ↦ t₀ + s * u) s t := by
    simpa using ((hasDerivAt_id t).const_mul s).const_add t₀
  have hθ_deriv : HasDerivAt θ
      (2 * s / (chiconeInvDeriv F F' F'' x_lo x_hi x₀ (r * Real.cos (θ t)) *
        chiconeInvDeriv G G' G'' y_lo y_hi y₀ (r * Real.sin (θ t)))) t := by
    refine ((hasDerivAt_separableAngleInv hwF hwG hE (t₀ + s * t)).comp t hlin).congr_deriv ?_
    simp only [θ, separableOrbitAngle_apply, t₀, θ₀]; ring
  have hu_mem := mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt (θ t))
  have hw_mem := mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt (θ t))
  have hg₁_pos := (chiconeInvDeriv_pos hwF hu_mem).ne'
  have hg₂_pos := (chiconeInvDeriv_pos hwG hw_mem).ne'
  have hx_base := (hasDerivAt_chiconeInv hwF hu_mem).comp t
    (((Real.hasDerivAt_cos (θ t)).comp t hθ_deriv).const_mul r)
  have hy_base := (hasDerivAt_chiconeInv hwG hw_mem).comp t
    (((Real.hasDerivAt_sin (θ t)).comp t hθ_deriv).const_mul r)
  refine ⟨hx_base.congr_deriv ?_, hy_base.congr_deriv ?_⟩
  · change chiconeInvDeriv F F' F'' x_lo x_hi x₀ (r * Real.cos (θ t)) *
      (r * (-Real.sin (θ t) * (2 * s / (chiconeInvDeriv F F' F'' x_lo x_hi x₀ (r * Real.cos (θ t)) *
        chiconeInvDeriv G G' G'' y_lo y_hi y₀ (r * Real.sin (θ t)))))) =
      s * (-G' (chiconeInv G y_lo y_hi y₀ (r * Real.sin (θ t))))
    have hG_eq : G' (chiconeInv G y_lo y_hi y₀ (r * Real.sin (θ t))) =
        2 * (r * Real.sin (θ t)) / chiconeInvDeriv G G' G'' y_lo y_hi y₀ (r * Real.sin (θ t)) := by
      field_simp [hg₂_pos]; linarith [chiconeInv_deriv_mul_potDeriv hwG hw_mem]
    rw [hG_eq]; field_simp [hg₁_pos, hg₂_pos]
  · change chiconeInvDeriv G G' G'' y_lo y_hi y₀ (r * Real.sin (θ t)) *
      (r * (Real.cos (θ t) * (2 * s / (chiconeInvDeriv F F' F'' x_lo x_hi x₀ (r * Real.cos (θ t)) *
        chiconeInvDeriv G G' G'' y_lo y_hi y₀ (r * Real.sin (θ t)))))) =
      s * F' (chiconeInv F x_lo x_hi x₀ (r * Real.cos (θ t)))
    have hF_eq : F' (chiconeInv F x_lo x_hi x₀ (r * Real.cos (θ t))) =
        2 * (r * Real.cos (θ t)) / chiconeInvDeriv F F' F'' x_lo x_hi x₀ (r * Real.cos (θ t)) := by
      field_simp [hg₁_pos]; linarith [chiconeInv_deriv_mul_potDeriv hwF hu_mem]
    rw [hF_eq]; field_simp [hg₁_pos, hg₂_pos]

/-- Periodicity of `separablePeriodicOrbit` with period `separablePeriod`. -/
theorem separablePeriodicOrbit_periodic {E s : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (hs : s = 1 ∨ s = -1) (xᵢ yᵢ : ℝ) :
    Function.Periodic
      (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ)
      (separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) := fun t ↦ by
  simp only [separablePeriodicOrbit_apply, separableOrbitAngle_add_period hwF hwG hE hs]
  rcases hs with rfl | rfl
  · simp only [one_mul, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [show ∀ α : ℝ, α + -1 * (2 * Real.pi) = α - 2 * Real.pi by intro; ring,
      Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- Least positive period property: `separablePeriod` is the minimal positive period of
`separablePeriodicOrbit`, and every positive period is a positive integer multiple of it. -/
theorem separablePeriodicOrbit_least_period {E s xᵢ yᵢ P : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G))
    (hs : s = 1 ∨ s = -1) (hP : 0 < P)
    (hper : Function.Periodic
      (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ) P) :
    separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E ≤ P ∧
      ∃ n : ℕ, 0 < n ∧ P = n * separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E := by
  set τ := separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
  have hτ : 0 < τ := separablePeriod_pos hwF hwG hE
  set θ := separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
  have h0 := hper 0; rw [zero_add] at h0
  have hr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE.1
  have hr_lt : Real.sqrt E < Real.sqrt (min E_F E_G) := Real.sqrt_lt_sqrt hE.1.le hE.2
  have hcos : Real.cos (θ P) = Real.cos (θ 0) := mul_left_cancel₀ hr.ne'
    ((strictMonoOn_chiconeInv hwF).injOn
      (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt (θ P)))
      (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt (θ 0))) (congrArg Prod.fst h0))
  have hsin : Real.sin (θ P) = Real.sin (θ 0) := mul_left_cancel₀ hr.ne'
    ((strictMonoOn_chiconeInv hwG).injOn
      (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt (θ P)))
      (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt (θ 0))) (congrArg Prod.snd h0))
  have hexp : Circle.exp (θ P) = Circle.exp (θ 0) := Circle.ext (by
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hcos, hsin])
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hexp
  have hΦ := congrArg (separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E) hk
  rw [separableAngleTime_add_zsmul_two_pi hwF hwG hE k (θ 0)] at hΦ
  have hΦ_P : separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E (θ P) =
      separableAngleTime F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E (θ 0) + s * P := by
    dsimp only [θ]
    rw [separableOrbitAngle_apply, separableOrbitAngle_apply,
      separableAngleTime_separableAngleInv hwF hwG hE,
      separableAngleTime_separableAngleInv hwF hwG hE]
    ring
  rw [hΦ_P] at hΦ
  have hsP : s * P = k * τ := by linarith
  set m : ℤ := if s = 1 then k else -k
  have hPm : P = (m : ℝ) * τ := by
    rcases hs with rfl | rfl
    · simp only [m, ↓reduceIte]; linarith
    · simp only [m, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg]; linarith
  have hm_pos : 0 < m := by
    by_contra hle; push Not at hle; have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle; nlinarith
  have hm_cast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
  exact ⟨by rw [hPm]; nlinarith, m.toNat, by omega, by rw [hPm, hm_cast]⟩

/-- Generalized flow bridge: any globally Lipschitz planar vector field `v` agreeing with
`(s * (-G' y), s * F' x)` on `(x_lo, x_hi) × (y_lo, y_hi)` generates `separablePeriodicOrbit`
as its flow orbit starting at `(xᵢ, yᵢ)`. -/
theorem separablePeriodicOrbit_eq_flowOfLipschitz_of_eqOn {E s xᵢ yᵢ : ℝ}
    (hE : E ∈ Ioo 0 (min E_F E_G)) (hxᵢ : xᵢ ∈ Ioo x_lo x_hi) (hyᵢ : yᵢ ∈ Ioo y_lo y_hi)
    (hlevel : F xᵢ + G yᵢ = E) {K : ℝ≥0} {v : ℝ × ℝ → ℝ × ℝ} (hv : LipschitzWith K v)
    (hv_eq : ∀ x ∈ Ioo x_lo x_hi, ∀ y ∈ Ioo y_lo y_hi, v (x, y) = (s * (-G' y), s * F' x))
    (t : ℝ) :
    TauCeti.flowOfLipschitz v hv t (xᵢ, yᵢ) =
      separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t := by
  set γ := separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
  have hder : ∀ u, HasDerivAt γ (v (γ u)) u := fun u ↦ by
    obtain ⟨hx, hy⟩ := hasDerivAt_separablePeriodicOrbit hwF hwG hE u
    obtain ⟨hmx, hmy⟩ := separablePeriodicOrbit_mem hwF hwG hE u
    rw [hv_eq (γ u).1 hmx (γ u).2 hmy]
    exact hx.prodMk hy
  have hflow := TauCeti.eq_flowOfLipschitz hv hder t
  have h0 := separablePeriodicOrbit_zero hwF hwG hE hxᵢ hyᵢ hlevel (s := s)
  dsimp only [γ] at hflow; rw [h0] at hflow
  exact hflow.symm

/-- Flow bridge for `v p = (s * (-G' p.2), s * F' p.1)`: if `v` is globally `K`-Lipschitz,
`TauCeti.flowOfLipschitz v hv t (xᵢ, yᵢ)` coincides with `separablePeriodicOrbit`. -/
theorem separablePeriodicOrbit_eq_flowOfLipschitz {E s xᵢ yᵢ : ℝ}
    (hE : E ∈ Ioo 0 (min E_F E_G)) (hxᵢ : xᵢ ∈ Ioo x_lo x_hi) (hyᵢ : yᵢ ∈ Ioo y_lo y_hi)
    (hlevel : F xᵢ + G yᵢ = E) {K : ℝ≥0}
    (hv : LipschitzWith K (fun p : ℝ × ℝ ↦ (s * (-G' p.2), s * F' p.1))) (t : ℝ) :
    TauCeti.flowOfLipschitz (fun p : ℝ × ℝ ↦ (s * (-G' p.2), s * F' p.1)) hv t (xᵢ, yᵢ) =
      separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ t :=
  separablePeriodicOrbit_eq_flowOfLipschitz_of_eqOn hwF hwG hE hxᵢ hyᵢ hlevel hv
    (fun _ _ _ _ ↦ rfl) t

/-- Radial force positivity `(x(t) - x₀) * F'(x(t)) + (y(t) - y₀) * G'(y(t)) > 0` along
`separablePeriodicOrbit`. -/
theorem separablePeriodicOrbit_radial_force_pos {E s xᵢ yᵢ : ℝ}
    (hE : E ∈ Ioo 0 (min E_F E_G)) (t : ℝ) :
    let γ := separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
    0 < ((γ t).1 - x₀) * F' (γ t).1 + ((γ t).2 - y₀) * G' (γ t).2 := by
  obtain ⟨hx, hy⟩ := separablePeriodicOrbit_mem hwF hwG hE (s := s) (xᵢ := xᵢ) (yᵢ := yᵢ) t
  have hne := separablePeriodicOrbit_ne_center hwF hwG hE (s := s) (xᵢ := xᵢ) (yᵢ := yᵢ) t
  have hterm : ∀ {W W' W'' W''' : ℝ → ℝ} {a b c E_w v : ℝ},
      IsHamiltonianWell W W' W'' W''' a b c E_w → v ∈ Ioo a b →
      0 ≤ (v - c) * W' v ∧ (v ≠ c → 0 < (v - c) * W' v) :=
    fun {W W' W'' W''' a b c E_w v} hw hv ↦ by
    rcases lt_trichotomy v c with h | h | h
    · have hp := mul_pos_of_neg_of_neg (sub_neg.mpr h) (hw.deriv1_neg _ ⟨hv.1, h⟩)
      exact ⟨hp.le, fun _ ↦ hp⟩
    · rw [h, sub_self, zero_mul]; exact ⟨le_rfl, fun h0 ↦ (h0 rfl).elim⟩
    · have hp := mul_pos (sub_pos.mpr h) (hw.deriv1_pos _ ⟨h, hv.2⟩)
      exact ⟨hp.le, fun _ ↦ hp⟩
  rcases not_and_or.mp (mt (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2) hne) with h1 | h2
  · exact add_pos_of_pos_of_nonneg ((hterm hwF hx).2 h1) (hterm hwG hy).1
  · exact add_pos_of_nonneg_of_pos (hterm hwF hx).1 ((hterm hwG hy).2 h2)

/-- Continuity of `separablePeriodicOrbit` on `ℝ`. -/
theorem continuous_separablePeriodicOrbit {E s xᵢ yᵢ : ℝ} (hE : E ∈ Ioo 0 (min E_F E_G)) :
    Continuous (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ) :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((hasDerivAt_separablePeriodicOrbit hwF hwG hE t).1.continuousAt.prodMk
      (hasDerivAt_separablePeriodicOrbit hwF hwG hE t).2.continuousAt).congr
      (Eventually.of_forall fun _ ↦ Prod.mk.eta.symm)

/-- The period loop of `separablePeriodicOrbit` around `(x₀, y₀)` has `Circle.degree = 1`
when `s = 1` and `Circle.degree = -1` when `s = -1`. -/
theorem degree_periodCircleLoop_separablePeriodicOrbit {E s xᵢ yᵢ : ℝ}
    (hE : E ∈ Ioo 0 (min E_F E_G)) (hs : s = 1 ∨ s = -1) :
    Circle.degree (periodCircleLoop
        (separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ)
        (x₀, y₀) (separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E)
        (continuous_separablePeriodicOrbit hwF hwG hE)
        (separablePeriodicOrbit_periodic hwF hwG hE hs xᵢ yᵢ)
        (separablePeriodicOrbit_ne_center hwF hwG hE)) =
      if s = 1 then 1 else -1 := by
  set γ := separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
  set τ := separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
  set θ := separableOrbitAngle F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
  have hγ : Continuous γ := continuous_separablePeriodicOrbit hwF hwG hE
  have hθ_cont : Continuous θ := (continuous_separableAngleInv hwF hwG hE).comp
    (continuous_const.add (continuous_const.mul continuous_id))
  set p : I → ℝ × ℝ := fun u ↦ γ (u * τ) - (x₀, y₀)
  set q : I → ℝ × ℝ := fun u ↦ (Real.sqrt E * Real.cos (θ (u * τ)),
    Real.sqrt E * Real.sin (θ (u * τ)))
  have hr : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE.1
  have hr_lt : Real.sqrt E < Real.sqrt (min E_F E_G) := Real.sqrt_lt_sqrt hE.1.le hE.2
  have hq0 : ∀ u : I, q u ≠ 0 := fun u h0 ↦ by
    have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
    dsimp [q] at h1 h2
    have hsum : (Real.sqrt E * Real.cos (θ (u * τ))) ^ 2 +
        (Real.sqrt E * Real.sin (θ (u * τ))) ^ 2 = 0 := by rw [h1, h2]; ring
    have hE0 : E = 0 := by
      calc E = Real.sqrt E ^ 2 * (Real.cos (θ (u * τ)) ^ 2 + Real.sin (θ (u * τ)) ^ 2) := by
            rw [Real.cos_sq_add_sin_sq, Real.sq_sqrt hE.1.le, mul_one]
        _ = 0 := by linear_combination hsum
    linarith [hE.1]
  have hsignCoord : ∀ {W W' W'' W''' : ℝ → ℝ} {v_lo v_hi v₀ E_w u : ℝ}
      (hw : IsHamiltonianWell W W' W'' W''' v_lo v_hi v₀ E_w)
      (hu : u ∈ Ioo (-Real.sqrt E_w) (Real.sqrt E_w)),
      0 ≤ (chiconeInv W v_lo v_hi v₀ u - v₀) * u := fun {_ _ _ _ _ _ _ _ u} hw hu ↦ by
    have h0 : (0 : ℝ) ∈ Ioo (-Real.sqrt _) (Real.sqrt _) :=
      ⟨neg_neg_of_pos (Real.sqrt_pos.mpr hw.E_max_pos), Real.sqrt_pos.mpr hw.E_max_pos⟩
    have hm := strictMonoOn_chiconeInv hw
    rcases lt_trichotomy u 0 with h | rfl | h
    · have hlt := (hm.lt_iff_lt hu h0).mpr h
      rw [chiconeInv_zero hw] at hlt
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) h.le
    · simp
    · have hgt := (hm.lt_iff_lt h0 hu).mpr h
      rw [chiconeInv_zero hw] at hgt
      exact mul_nonneg (sub_nonneg.mpr hgt.le) h.le
  have hsignF : ∀ u : I, 0 ≤ (p u).1 * (q u).1 := fun u ↦ by
    have h := hsignCoord hwF
      (mem_well_radius_left E_F E_G (abs_mul_cos_lt hr.le hr_lt (θ (u * τ))))
    change 0 ≤ ((separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
        (↑u * τ)).1 - x₀) * (Real.sqrt E * Real.cos (θ (↑u * τ)))
    rwa [separablePeriodicOrbit_apply]
  have hsignG : ∀ u : I, 0 ≤ (p u).2 * (q u).2 := fun u ↦ by
    have h := hsignCoord hwG
      (mem_well_radius_right E_F E_G (abs_mul_sin_lt hr.le hr_lt (θ (u * τ))))
    change 0 ≤ ((separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
        (↑u * τ)).2 - y₀) * (Real.sqrt E * Real.sin (θ (↑u * τ)))
    rwa [separablePeriodicOrbit_apply]
  have hq_per : q 0 = q 1 := by
    have hsh := separableOrbitAngle_add_period hwF hwG hE hs xᵢ yᵢ 0
    rw [zero_add] at hsh
    change θ τ = θ 0 + s * (2 * Real.pi) at hsh
    change (Real.sqrt E * Real.cos (θ ((0 : ℝ) * τ)),
        Real.sqrt E * Real.sin (θ ((0 : ℝ) * τ))) =
      (Real.sqrt E * Real.cos (θ ((1 : ℝ) * τ)), Real.sqrt E * Real.sin (θ ((1 : ℝ) * τ)))
    rw [zero_mul, one_mul, hsh]
    rcases hs with rfl | rfl
    · simp only [one_mul, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · rw [show ∀ α : ℝ, α + -1 * (2 * Real.pi) = α - 2 * Real.pi by intro; ring,
        Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hp_cont : Continuous p :=
    (hγ.comp (continuous_subtypeVal.mul continuous_const)).sub continuous_const
  have hq_cont : Continuous q :=
    (continuous_const.mul (Real.continuous_cos.comp
      (hθ_cont.comp (continuous_subtypeVal.mul continuous_const)))).prodMk
      (continuous_const.mul (Real.continuous_sin.comp
        (hθ_cont.comp (continuous_subtypeVal.mul continuous_const))))
  have hp_per : p 0 = p 1 := by
    change γ ((0 : ℝ) * τ) - (x₀, y₀) = γ ((1 : ℝ) * τ) - (x₀, y₀)
    rw [zero_mul, one_mul, ← zero_add τ]
    exact congrArg (fun z ↦ z - (x₀, y₀))
      (separablePeriodicOrbit_periodic hwF hwG hE hs xᵢ yᵢ 0).symm
  have hp0 : ∀ u, p u ≠ 0 := fun u ↦ sub_ne_zero.mpr (separablePeriodicOrbit_ne_center hwF hwG hE _)
  have hdeg := circleDegree_eq_of_coord_sign hp_cont hq_cont hp_per hq_per hp0 hq0 hsignF hsignG
  have heq_p : Circle.degree (periodCircleLoop γ (x₀, y₀) τ hγ
      (separablePeriodicOrbit_periodic hwF hwG hE hs xᵢ yᵢ)
      (separablePeriodicOrbit_ne_center hwF hwG hE)) =
      Circle.degree ⟨⟨fun u ↦ unitCircleOfProd (p u), continuous_iff_continuousAt.mpr fun u ↦
        (continuousAt_unitCircleOfProd (hp0 u)).comp hp_cont.continuousAt⟩, rfl,
        by simp [hp_per]⟩ :=
    Circle.degree_congr _ _ fun u ↦ rfl
  rw [heq_p, hdeg]
  refine Circle.degree_eq_of_sub_eq _ (θ := fun u : I ↦ θ (u * τ))
    (hθ_cont.comp (continuous_subtypeVal.mul continuous_const)) (fun u ↦ ?_) ?_
  · refine (exp_eq_unitCircleOfProd_iff (hq0 u) _).mpr ?_
    have hnorm : Real.sqrt ((q u).1 ^ 2 + (q u).2 ^ 2) = Real.sqrt E := by
      dsimp [q]
      rw [show (Real.sqrt E * Real.cos (θ (u * τ))) ^ 2 +
          (Real.sqrt E * Real.sin (θ (u * τ))) ^ 2 = Real.sqrt E ^ 2 by
        linear_combination Real.sqrt E ^ 2 * Real.cos_sq_add_sin_sq (θ (u * τ)),
        Real.sqrt_sq hr.le]
    rw [hnorm]; exact ⟨rfl, rfl⟩
  · simp only [Set.Icc.coe_one, one_mul, Set.Icc.coe_zero, zero_mul]
    have hsh := separableOrbitAngle_add_period hwF hwG hE hs xᵢ yᵢ 0
    rw [zero_add] at hsh
    change θ τ = θ 0 + s * (2 * Real.pi) at hsh
    rw [hsh]
    rcases hs with rfl | rfl
    · simp
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg, Int.cast_one]; ring

/-- Rotation-number equivalences for any continuous polar angle lift `ψ` of `separablePeriodicOrbit`
around `(x₀, y₀)`. -/
theorem separablePeriodicOrbit_polarLift_rotation {E s xᵢ yᵢ : ℝ}
    (hE : E ∈ Ioo 0 (min E_F E_G)) (hs : s = 1 ∨ s = -1)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hlift : ∀ t,
      let γ := separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
      (γ t - (x₀, y₀)).1 = Real.sqrt ((γ t - (x₀, y₀)).1 ^ 2 + (γ t - (x₀, y₀)).2 ^ 2) *
          Real.cos (ψ t) ∧
        (γ t - (x₀, y₀)).2 = Real.sqrt ((γ t - (x₀, y₀)).1 ^ 2 + (γ t - (x₀, y₀)).2 ^ 2) *
          Real.sin (ψ t)) :
    let τ := separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
    (s = 1 → ∀ (t : ℝ) (n : ℕ),
      ((ψ t - ψ 0) / (2 * Real.pi) < n ↔ t < n * τ) ∧
      ((ψ t - ψ 0) / (2 * Real.pi) = n ↔ t = n * τ) ∧
      (n < (ψ t - ψ 0) / (2 * Real.pi) ↔ n * τ < t)) ∧
    (s = -1 → ∀ (t : ℝ) (n : ℕ),
      ((ψ 0 - ψ t) / (2 * Real.pi) < n ↔ t < n * τ) ∧
      ((ψ 0 - ψ t) / (2 * Real.pi) = n ↔ t = n * τ) ∧
      (n < (ψ 0 - ψ t) / (2 * Real.pi) ↔ n * τ < t)) := by
  set γ := separablePeriodicOrbit F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E s xᵢ yᵢ
  set τ := separablePeriod F F' F'' G G' G'' x_lo x_hi x₀ y_lo y_hi y₀ E
  have hγ : Continuous γ := continuous_separablePeriodicOrbit hwF hwG hE
  have hper := separablePeriodicOrbit_periodic hwF hwG hE hs xᵢ yᵢ
  have havoid : ∀ t, γ t ≠ (x₀, y₀) := separablePeriodicOrbit_ne_center hwF hwG hE
  have hdeg := degree_periodCircleLoop_separablePeriodicOrbit hwF hwG hE hs (xᵢ := xᵢ) (yᵢ := yᵢ)
  have hshift := fun t ↦ polarLift_add_period_eq hγ hper havoid hψ hlift t
  have hcross : ∀ t, (γ t - (x₀, y₀)).1 * (s * F' (γ t).1) -
      (γ t - (x₀, y₀)).2 * (s * (-G' (γ t).2)) =
      s * (((γ t).1 - x₀) * F' (γ t).1 + ((γ t).2 - y₀) * G' (γ t).2) := fun _ ↦ by dsimp; ring
  refine ⟨fun hs1 t n ↦ ?_, fun hsm1 t n ↦ ?_⟩
  · have hmono := polarLift_strictMono_of_cross_pos
      (fun u ↦ (hasDerivAt_separablePeriodicOrbit hwF hwG hE u).1.prodMk
        (hasDerivAt_separablePeriodicOrbit hwF hwG hE u).2) havoid hψ hlift fun u ↦ by
      rw [hcross u, hs1, one_mul]; exact separablePeriodicOrbit_radial_force_pos hwF hwG hE u
    have hsh : ∀ u, ψ (u + τ) = ψ u + 2 * Real.pi := fun u ↦ by
      have h := hshift u; rw [hdeg, hs1] at h
      simp only [↓reduceIte, Int.cast_one, one_mul] at h; exact h
    exact ⟨rotation_lt_nat_iff hmono hsh t n, rotation_eq_nat_iff hmono hsh t n,
      rotation_gt_nat_iff hmono hsh t n⟩
  · have hanti := polarLift_strictAnti_of_cross_neg
      (fun u ↦ (hasDerivAt_separablePeriodicOrbit hwF hwG hE u).1.prodMk
        (hasDerivAt_separablePeriodicOrbit hwF hwG hE u).2) havoid hψ hlift fun u ↦ by
      rw [hcross u, hsm1, neg_one_mul, neg_lt_zero]
      exact separablePeriodicOrbit_radial_force_pos hwF hwG hE u
    have hsh : ∀ u, ψ (u + τ) = ψ u - 2 * Real.pi := fun u ↦ by
      have h := hshift u; rw [hdeg, hsm1] at h
      simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, Int.cast_neg, Int.cast_one] at h
      linarith
    exact ⟨rotation_anti_lt_nat_iff hanti hsh t n, rotation_anti_eq_nat_iff hanti hsh t n,
      rotation_anti_gt_nat_iff hanti hsh t n⟩

end OrbitTheory

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

/-- **Witness 1 (Isochronous Sharpness)**: for the separable harmonic oscillator
`F(x) = x ^ 2 / 2`, `G(y) = y ^ 2 / 2` (where Schaaf's fourth-order discriminant vanishes
identically), `separablePeriod` is constant and equals `2 * π` for every `E > 0`. -/
theorem separablePeriod_harmonicOscillator {E : ℝ} (hE : 0 < E) :
    separablePeriod (fun x ↦ x ^ 2 / 2) (fun x ↦ x) (fun _ ↦ 1)
      (fun y ↦ y ^ 2 / 2) (fun y ↦ y) (fun _ ↦ 1)
      (-Real.sqrt (2 * (E + 1))) (Real.sqrt (2 * (E + 1))) 0
      (-Real.sqrt (2 * (E + 1))) (Real.sqrt (2 * (E + 1))) 0 E = 2 * Real.pi := by
  set v_hi := Real.sqrt (2 * (E + 1))
  have hR : 0 < v_hi := Real.sqrt_pos.mpr (by linarith)
  have hw : IsHamiltonianWell (fun v ↦ v ^ 2 / 2) (fun v ↦ v) (fun _ ↦ 1) (fun _ ↦ 0)
      (-v_hi) v_hi 0 (E + 1) :=
    isHamiltonianWell_of_deriv2_pos (by linarith) hR (by linarith) (by ring) rfl
      (fun v _ ↦ (((hasDerivAt_id v).fun_pow 2).div_const 2).congr_deriv (by dsimp; ring))
      (fun v _ ↦ hasDerivAt_id v) (fun v _ ↦ hasDerivAt_const v 1) continuousOn_const
      (fun _ _ ↦ zero_lt_one)
      (fun d hd ↦ ⟨-Real.sqrt (2 * d), ⟨neg_lt_neg (Real.sqrt_lt_sqrt (by linarith [hd.1])
        (by linarith [hd.2])), neg_neg_of_pos (Real.sqrt_pos.mpr (by linarith [hd.1]))⟩,
        by rw [neg_sq, Real.sq_sqrt (by linarith [hd.1])]; ring⟩)
      (fun d hd ↦ ⟨Real.sqrt (2 * d), ⟨Real.sqrt_pos.mpr (by linarith [hd.1]),
        Real.sqrt_lt_sqrt (by linarith [hd.1]) (by linarith [hd.2])⟩,
        by rw [Real.sq_sqrt (by linarith [hd.1])]; ring⟩)
  have hgu : ∀ u ∈ Ioo (-Real.sqrt (E + 1)) (Real.sqrt (E + 1)),
      chiconeInvDeriv (fun v ↦ v ^ 2 / 2) (fun v ↦ v) (fun _ ↦ 1) (-v_hi) v_hi 0 u =
        Real.sqrt 2 := fun u hu ↦ by
    have hmem_v : Real.sqrt 2 * u ∈ Ioo (-v_hi) v_hi := by
      rw [show v_hi = Real.sqrt 2 * Real.sqrt (E + 1) from Real.sqrt_mul two_pos.le _]
      exact ⟨by nlinarith [hu.1, Real.sqrt_pos.mpr two_pos],
        by nlinarith [hu.2, Real.sqrt_pos.mpr two_pos]⟩
    have hinv : chiconeInv (fun v ↦ v ^ 2 / 2) (-v_hi) v_hi 0 u = Real.sqrt 2 * u := by
      refine chiconeInv_eq_of_coord_eq hw hu hmem_v ?_
      rw [chiconeCoord_apply, show (Real.sqrt 2 * u) ^ 2 / 2 = u ^ 2 by
        rw [mul_pow, Real.sq_sqrt two_pos.le, mul_div_cancel_left₀ _ two_ne_zero],
        Real.sqrt_sq_eq_abs]
      rcases lt_trichotomy u 0 with hlt | rfl | hgt
      · simp [mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr two_pos) hlt, abs_of_neg hlt]
      · simp
      · simp [(mul_pos (Real.sqrt_pos.mpr two_pos) hgt).not_gt, abs_of_pos hgt]
    rw [chiconeInvDeriv_apply]; split_ifs with hu0
    · simp
    · rw [hinv]; field_simp [hu0, (Real.sqrt_pos.mpr two_pos).ne']
      linarith [Real.mul_self_sqrt two_pos.le]
  have hrE : Real.sqrt E < Real.sqrt (E + 1) := Real.sqrt_lt_sqrt hE.le (by linarith)
  have hrE_pos : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE
  rw [separablePeriod_apply, intervalIntegral.integral_congr (fun θ _ ↦ by
    rw [hgu _ ⟨by nlinarith [Real.neg_one_le_cos θ, hrE, hrE_pos.le],
        by nlinarith [Real.cos_le_one θ, hrE, hrE_pos.le]⟩,
      hgu _ ⟨by nlinarith [Real.neg_one_le_sin θ, hrE, hrE_pos.le],
        by nlinarith [Real.sin_le_one θ, hrE, hrE_pos.le]⟩,
      Real.mul_self_sqrt two_pos.le] : ∀ θ ∈ uIcc 0 (2 * Real.pi),
        chiconeInvDeriv (fun x ↦ x ^ 2 / 2) (fun x ↦ x) (fun _ ↦ 1) (-v_hi) v_hi 0
          (Real.sqrt E * Real.cos θ) * chiconeInvDeriv (fun y ↦ y ^ 2 / 2) (fun y ↦ y) (fun _ ↦ 1)
          (-v_hi) v_hi 0 (Real.sqrt E * Real.sin θ) = 2),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- **Witness 2 (Separable Pendulum)**: the separable double-pendulum Hamiltonian
`F(x) = 1 - cos x`, `G(y) = 1 - cos y` has strictly increasing `separablePeriod` on `E ∈ (0, 2)`. -/
theorem separablePeriod_pendulum_strictMonoOn :
    StrictMonoOn (fun E ↦ separablePeriod (fun x ↦ 1 - Real.cos x) Real.sin Real.cos
      (fun y ↦ 1 - Real.cos y) Real.sin Real.cos
      (-Real.pi) Real.pi 0 (-Real.pi) Real.pi 0 E) (Ioo 0 2) := by
  simpa using separablePeriod_strictMonoOn isHamiltonianWell_pendulum isHamiltonianWell_pendulum
    (fun _ hx hne ↦ chiconeNumerator_pendulum_pos hx hne)
    (fun _ hy hne ↦ chiconeNumerator_pendulum_pos hy hne)

/-- **Witness 3 (Separable Logistic System via Schaaf's Criterion)**: for any two logistic wells
with `aᵢ, rᵢ, Kᵢ > 0`, `0 < bᵢ < aᵢ * Kᵢ`, and any `E_max > 0`, there exist trapping boxes
`(x_lo, x_hi) × (y_lo, y_hi)` on which `separablePeriod` is strictly increasing on `(0, E_max)`. -/
theorem separablePeriod_logistic_strictMonoOn
    {a₁ r₁ K₁ b₁ a₂ r₂ K₂ b₂ E_max : ℝ}
    (ha₁ : 0 < a₁) (hr₁ : 0 < r₁) (hK₁ : 0 < K₁) (hb₁ : 0 < b₁) (hbaK₁ : b₁ < a₁ * K₁)
    (ha₂ : 0 < a₂) (hr₂ : 0 < r₂) (hK₂ : 0 < K₂) (hb₂ : 0 < b₂) (hbaK₂ : b₂ < a₂ * K₂)
    (hE : 0 < E_max) :
    ∃ x_lo x_hi y_lo y_hi : ℝ,
      x_lo < logisticCenter a₁ r₁ K₁ b₁ ∧ logisticCenter a₁ r₁ K₁ b₁ < x_hi ∧
      y_lo < logisticCenter a₂ r₂ K₂ b₂ ∧ logisticCenter a₂ r₂ K₂ b₂ < y_hi ∧
      StrictMonoOn (fun E ↦ separablePeriod
          (logisticWell a₁ r₁ K₁ b₁) (logisticWellDeriv a₁ r₁ K₁ b₁)
          (logisticWellSecondDeriv a₁ r₁ K₁)
          (logisticWell a₂ r₂ K₂ b₂) (logisticWellDeriv a₂ r₂ K₂ b₂)
          (logisticWellSecondDeriv a₂ r₂ K₂)
          x_lo x_hi (logisticCenter a₁ r₁ K₁ b₁) y_lo y_hi (logisticCenter a₂ r₂ K₂ b₂) E)
        (Ioo 0 E_max) := by
  obtain ⟨x_lo, x_hi, hx_lo, hx_hi, _, _, hw₁⟩ :=
    isHamiltonianWell_logisticWell ha₁ hr₁ hK₁ hb₁ hbaK₁ hE
  obtain ⟨y_lo, y_hi, hy_lo, hy_hi, _, _, hw₂⟩ :=
    isHamiltonianWell_logisticWell ha₂ hr₂ hK₂ hb₂ hbaK₂ hE
  refine ⟨x_lo, x_hi, y_lo, y_hi, hx_lo, hx_hi, hy_lo, hy_hi, ?_⟩
  have hpos₂ : ∀ a r K : ℝ, 0 < a → 0 < r → 0 < K → ∀ z, 0 < logisticWellSecondDeriv a r K z :=
    fun a r K ha hr hK z ↦ by
      rw [logisticWellSecondDeriv_apply]; obtain ⟨hp0, hp1⟩ := logisticSigmoid_mem_Ioo r z
      exact mul_pos (mul_pos (mul_pos (mul_pos ha hr) hK) hp0) (sub_pos.mpr hp1)
  simpa only [min_self] using schaaf_separablePeriod_strictMonoOn hw₁ hw₂
    (fun x _ ↦ hasDerivAt_logisticWellThirdDeriv a₁ r₁ K₁ x) (fun x _ ↦ hpos₂ _ _ _ ha₁ hr₁ hK₁ x)
    (fun x _ ↦ schaaf_logistic_discriminant_pos ha₁.ne' hr₁.ne' hK₁.ne' x)
    (fun y _ ↦ hasDerivAt_logisticWellThirdDeriv a₂ r₂ K₂ y) (fun y _ ↦ hpos₂ _ _ _ ha₂ hr₂ hK₂ y)
    (fun y _ ↦ schaaf_logistic_discriminant_pos ha₂.ne' hr₂.ne' hK₂.ne' y)

end ODE
