/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Foundations of 1D Bistable Nonlinearities and Damped Second-Order Traveling-Wave ODEs

This module develops the foundational infrastructure for one-dimensional bistable nonlinearities
`f ∈ C¹([0, 1])` and the damped second-order traveling-wave ODE `-u'' - c u' = f(u)`, built
directly on `TauCeti.Analysis.ODE.GlobalSolution` (`ODE.globalSolution`) and two-sided Grönwall
estimates (`TauCeti.Analysis.ODE.Gronwall.TwoSided`).

## Main declarations

* `ODE.IsCompactIntervalBistable`, `ODE.isCompactIntervalBistable_def`,
  `ODE.isCompactIntervalBistable_iff`, `ODE.IsCompactIntervalBistable.neg_of_mem_Ioo_left`,
  `ODE.IsCompactIntervalBistable.pos_of_mem_Ioo_right`.
* `ODE.alleeCubic`, `ODE.integral_alleeCubic`, `ODE.isCompactIntervalBistable_alleeCubic`,
  `ODE.huxleyWave`, `ODE.isUnitIntervalTravelingWave_huxleyWave`.
* `ODE.compactBistableExt`, `ODE.contDiff_compactBistableExt`,
  `ODE.exists_lipschitzWith_compactBistableExt`.
* `ODE.IsAlleeBistableNonlinearity`,
  `ODE.isCompactIntervalBistable_of_isAlleeBistableNonlinearity`,
  `ODE.isAlleeBistableNonlinearity_compactBistableExt`,
  `ODE.isAlleeBistableNonlinearity_alleeCubic`.
* `ODE.dampedPlanarField`, `ODE.lipschitzWith_dampedPlanarField`, `ODE.dampedGlobalFlow`,
  `ODE.IsDampedSecondOrderSolution`, `ODE.IsDampedSecondOrderSolutionOn`,
  `ODE.isDampedSecondOrderSolution_iff_exists_planar`,
  `ODE.contDiff_two_of_isDampedSecondOrderSolution`,
  `ODE.eq_of_isDampedSecondOrderSolution`,
  `ODE.dist_pair_le_gronwallBound_of_isDampedSecondOrderSolution`,
  `ODE.tendstoUniformlyOn_of_isDampedSecondOrderSolution`.
* `ODE.dampedPotential`, `ODE.strictAntiOn_dampedPotential`, `ODE.strictMonoOn_dampedPotential`,
  `ODE.dampedMechanicalEnergy`, `ODE.hasDerivAt_dampedMechanicalEnergy`,
  `ODE.dampedMechanicalEnergy_sub_eq`, `ODE.antitone_dampedMechanicalEnergy`,
  `ODE.dampedMechanicalEnergy_lt_of_deriv_ne_zero`,
  `ODE.dampedMechanicalEnergy_eq_const_of_zero`,
  `ODE.dampedMechanicalEnergy_nonpos_of_tendsto_zero`.
* `ODE.IsUnitIntervalTravelingWave`,
  `ODE.IsUnitIntervalTravelingWave.speed_neg_iff_integral_pos`,
  `ODE.IsUnitIntervalTravelingWave.speed_pos_iff_integral_neg`,
  `ODE.exists_bistable_witness_and_counterexample`,
  `ODE.exists_travelingWave_witness_and_counterexamples`.

## References

* Daria Bolbot, Dimitrios Mitsotakis, Athanasios E. Tzavaras, *Dispersive shocks in
  diffusive-dispersive approximations of elasticity and quantum-hydrodynamics*, arXiv:2301.00197
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped NNReal

noncomputable section

namespace ODE

/-! ### 1. Compact-Interval Bistable Nonlinearities -/

section CompactIntervalBistable

/-- A function `f : ℝ → ℝ` is a **compact-interval bistable nonlinearity** with unstable
threshold `η ∈ (0, 1)` if `f ∈ C¹([0, 1])`, its zeros in `[0, 1]` are `{0, η, 1}`, and its
derivatives within `[0, 1]` satisfy `f'(0) < 0`, `f'(η) > 0`, and `f'(1) < 0`. -/
def IsCompactIntervalBistable (f : ℝ → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ η < 1 ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, f u = 0 ↔ u = 0 ∨ u = η ∨ u = 1) ∧
    derivWithin f (Icc 0 1) 0 < 0 ∧ 0 < derivWithin f (Icc 0 1) η ∧
    derivWithin f (Icc 0 1) 1 < 0

/-- Explicit defining equation for `ODE.IsCompactIntervalBistable`. -/
theorem isCompactIntervalBistable_def (f : ℝ → ℝ) (η : ℝ) :
    IsCompactIntervalBistable f η =
      (0 < η ∧ η < 1 ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, f u = 0 ↔ u = 0 ∨ u = η ∨ u = 1) ∧
        derivWithin f (Icc 0 1) 0 < 0 ∧ 0 < derivWithin f (Icc 0 1) η ∧
        derivWithin f (Icc 0 1) 1 < 0) := rfl

@[simp, grind =]
theorem isCompactIntervalBistable_iff {f : ℝ → ℝ} {η : ℝ} :
    IsCompactIntervalBistable f η ↔
      0 < η ∧ η < 1 ∧ ContDiffOn ℝ 1 f (Icc 0 1) ∧
        (∀ u ∈ Icc (0 : ℝ) 1, f u = 0 ↔ u = 0 ∨ u = η ∨ u = 1) ∧
        derivWithin f (Icc 0 1) 0 < 0 ∧ 0 < derivWithin f (Icc 0 1) η ∧
        derivWithin f (Icc 0 1) 1 < 0 := Iff.rfl

namespace IsCompactIntervalBistable

variable {f g : ℝ → ℝ} {η : ℝ}

theorem eta_pos (hf : IsCompactIntervalBistable f η) : 0 < η := hf.1
theorem eta_lt_one (hf : IsCompactIntervalBistable f η) : η < 1 := hf.2.1
theorem eta_mem_Ioo (hf : IsCompactIntervalBistable f η) : η ∈ Ioo 0 1 := ⟨hf.1, hf.2.1⟩
theorem contDiffOn (hf : IsCompactIntervalBistable f η) : ContDiffOn ℝ 1 f (Icc 0 1) := hf.2.2.1
theorem continuousOn (hf : IsCompactIntervalBistable f η) : ContinuousOn f (Icc 0 1) :=
  hf.contDiffOn.continuousOn
theorem eq_zero_iff (hf : IsCompactIntervalBistable f η) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    f u = 0 ↔ u = 0 ∨ u = η ∨ u = 1 := hf.2.2.2.1 u hu
theorem zero_eq_zero (hf : IsCompactIntervalBistable f η) : f 0 = 0 :=
  (hf.eq_zero_iff (left_mem_Icc.mpr zero_le_one)).mpr (Or.inl rfl)
theorem eta_eq_zero (hf : IsCompactIntervalBistable f η) : f η = 0 :=
  (hf.eq_zero_iff ⟨hf.eta_pos.le, hf.eta_lt_one.le⟩).mpr (Or.inr (Or.inl rfl))
theorem one_eq_zero (hf : IsCompactIntervalBistable f η) : f 1 = 0 :=
  (hf.eq_zero_iff (right_mem_Icc.mpr zero_le_one)).mpr (Or.inr (Or.inr rfl))
theorem deriv_neg_at_zero (hf : IsCompactIntervalBistable f η) :
    derivWithin f (Icc 0 1) 0 < 0 := hf.2.2.2.2.1
theorem derivWithin_eta_pos (hf : IsCompactIntervalBistable f η) :
    0 < derivWithin f (Icc 0 1) η := hf.2.2.2.2.2.1
theorem deriv_neg_at_one (hf : IsCompactIntervalBistable f η) :
    derivWithin f (Icc 0 1) 1 < 0 := hf.2.2.2.2.2.2

/-- The two-sided derivative `deriv f η` at the interior threshold `η ∈ (0, 1)` is positive. -/
theorem deriv_pos_at_eta (hf : IsCompactIntervalBistable f η) : 0 < deriv f η := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hf.eta_pos hf.eta_lt_one)]
  exact hf.derivWithin_eta_pos

/-- Transfer `IsCompactIntervalBistable` across functions agreeing on `[0, 1]`. -/
theorem congr (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    IsCompactIntervalBistable f η ↔ IsCompactIntervalBistable g η := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) x = derivWithin g (Icc 0 1) x :=
    fun x hx ↦ derivWithin_congr hfg (hfg hx)
  have mp : ∀ {a b : ℝ → ℝ}, EqOn a b (Icc 0 1) →
      (∀ x ∈ Icc 0 1, derivWithin a (Icc 0 1) x = derivWithin b (Icc 0 1) x) →
      IsCompactIntervalBistable a η → IsCompactIntervalBistable b η := by
    rintro a b hab hda ⟨h0, h1, hcd, hz, hd0, hdη, hd1⟩
    exact ⟨h0, h1, hcd.congr hab.symm, fun u hu ↦ by rw [← hab hu]; exact hz u hu,
      by rwa [← hda 0 (left_mem_Icc.mpr zero_le_one)],
      by rwa [← hda η ⟨h0.le, h1.le⟩], by rwa [← hda 1 (right_mem_Icc.mpr zero_le_one)]⟩
  exact ⟨mp hfg hd, mp hfg.symm fun x hx ↦ (hd x hx).symm⟩

private lemma sign_on_Ioo_of_seed {f : ℝ → ℝ} {a b : ℝ} (hcont : ContinuousOn f (Icc a b))
    (hno0 : ∀ z ∈ Ioo a b, f z ≠ 0) (hseed : ∃ t ∈ Ioo a b, f t < 0) :
    ∀ u ∈ Ioo a b, f u < 0 := by
  obtain ⟨t, ht_mem, hft⟩ := hseed; intro u hu; by_contra hnot
  obtain ⟨z, hz, hfz⟩ := isPreconnected_Ioo.intermediate_value ht_mem hu
    (hcont.mono Ioo_subset_Icc_self)
    ⟨hft.le, (lt_of_le_of_ne (not_lt.mp hnot) (hno0 u hu).symm).le⟩
  exact hno0 z hz hfz

/-- `f` is strictly negative on `(0, η)`. -/
theorem neg_of_mem_Ioo_left (hf : IsCompactIntervalBistable f η) {u : ℝ} (hu : u ∈ Ioo 0 η) :
    f u < 0 := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hf.contDiffOn.differentiableOn one_ne_zero) 0
      (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
  have hneg_ev : ∀ᶠ t in 𝓝[Ioo 0 η] 0, slope f 0 t < 0 :=
    (hslope.mono_left (nhdsWithin_mono 0 fun x (hx : x ∈ Ioo 0 η) ↦
      ⟨⟨hx.1.le, hx.2.le.trans hf.eta_lt_one.le⟩, ne_of_gt hx.1⟩)).eventually
      (Iio_mem_nhds hf.deriv_neg_at_zero)
  have hne : (𝓝[Ioo 0 η] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hf.eta_pos)]
    exact left_mem_Icc.mpr hf.eta_pos.le
  obtain ⟨t, ht_slope, ht_mem⟩ := (hneg_ev.and self_mem_nhdsWithin).exists
  have hft_neg : f t < 0 := by
    rw [slope_def_field, sub_zero, hf.zero_eq_zero, sub_zero] at ht_slope
    exact (div_neg_iff.mp ht_slope).elim (fun h ↦ absurd ht_mem.1 h.2.not_gt) (fun h ↦ h.1)
  exact sign_on_Ioo_of_seed (hf.continuousOn.mono (Icc_subset_Icc_right hf.eta_lt_one.le))
    (fun z hz hfz ↦ by
      rcases (hf.eq_zero_iff ⟨hz.1.le, hz.2.le.trans hf.eta_lt_one.le⟩).mp hfz with h | h | h
      · exact absurd h (ne_of_gt hz.1)
      · exact absurd h (ne_of_lt hz.2)
      · linarith [hz.2, hf.eta_lt_one]) ⟨t, ht_mem, hft_neg⟩ u hu

/-- `f` is strictly positive on `(η, 1)`. -/
theorem pos_of_mem_Ioo_right (hf : IsCompactIntervalBistable f η) {u : ℝ} (hu : u ∈ Ioo η 1) :
    0 < f u := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp
    ((hf.contDiffOn.differentiableOn one_ne_zero) η
      ⟨hf.eta_pos.le, hf.eta_lt_one.le⟩).hasDerivWithinAt
  have hpos_ev : ∀ᶠ t in 𝓝[Ioo η 1] η, 0 < slope f η t :=
    (hslope.mono_left (nhdsWithin_mono η fun x (hx : x ∈ Ioo η 1) ↦
      ⟨⟨hf.eta_pos.le.trans hx.1.le, hx.2.le⟩, ne_of_gt hx.1⟩)).eventually
      (Ioi_mem_nhds hf.derivWithin_eta_pos)
  have hne : (𝓝[Ioo η 1] η).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (ne_of_lt hf.eta_lt_one)]
    exact left_mem_Icc.mpr hf.eta_lt_one.le
  obtain ⟨t, ht_slope, ht_mem⟩ := (hpos_ev.and self_mem_nhdsWithin).exists
  have hft_pos : 0 < f t := by
    rw [slope_def_field, hf.eta_eq_zero, sub_zero] at ht_slope
    exact (div_pos_iff.mp ht_slope).elim (fun h ↦ h.1)
      (fun h ↦ absurd (sub_pos.mpr ht_mem.1) h.2.not_gt)
  simpa using sign_on_Ioo_of_seed (hf.continuousOn.neg.mono (Icc_subset_Icc_left hf.eta_pos.le))
    (fun z hz hfz ↦ by
      have hfz' : f z = 0 := by simpa using hfz
      rcases (hf.eq_zero_iff ⟨hf.eta_pos.le.trans hz.1.le, hz.2.le⟩).mp hfz' with h | h | h
      · linarith [hz.1, hf.eta_pos]
      · exact absurd h (ne_of_gt hz.1)
      · exact absurd h (ne_of_lt hz.2)) ⟨t, ht_mem, by simpa using hft_pos⟩ u hu

/-- `f` is nonpositive on `[0, η]`. -/
theorem nonpos_of_mem_Icc_left (hf : IsCompactIntervalBistable f η) {u : ℝ}
    (hu : u ∈ Icc 0 η) : f u ≤ 0 := by
  rcases eq_or_lt_of_le hu.1 with rfl | h0; · exact hf.zero_eq_zero.le
  rcases eq_or_lt_of_le hu.2 with rfl | h1; · exact hf.eta_eq_zero.le
  exact (hf.neg_of_mem_Ioo_left ⟨h0, h1⟩).le

/-- `f` is nonnegative on `[η, 1]`. -/
theorem nonneg_of_mem_Icc_right (hf : IsCompactIntervalBistable f η) {u : ℝ}
    (hu : u ∈ Icc η 1) : 0 ≤ f u := by
  rcases eq_or_lt_of_le hu.1 with rfl | h0; · exact hf.eta_eq_zero.ge
  rcases eq_or_lt_of_le hu.2 with rfl | h1; · exact hf.one_eq_zero.ge
  exact (hf.pos_of_mem_Ioo_right ⟨h0, h1⟩).le

end IsCompactIntervalBistable
end CompactIntervalBistable

/-! ### 2. Allee Cubic Benchmark and Exact Huxley Traveling Wave -/

section AlleeCubicAndHuxley

/-- The standard Allee-effect cubic bistable nonlinearity `u ↦ u * (u - η) * (1 - u)`. -/
def alleeCubic (η u : ℝ) : ℝ := u * (u - η) * (1 - u)

/-- Function-level defining equation for `ODE.alleeCubic`. -/
theorem alleeCubic_def (η : ℝ) : alleeCubic η = fun u ↦ u * (u - η) * (1 - u) := rfl

@[simp, grind =]
theorem alleeCubic_apply (η u : ℝ) : alleeCubic η u = u * (u - η) * (1 - u) := rfl

/-- `alleeCubic η` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_alleeCubic (η : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (alleeCubic η) := by
  unfold alleeCubic; fun_prop

/-- Explicit derivative of `alleeCubic η` at every `u : ℝ`. -/
theorem hasDerivAt_alleeCubic (η u : ℝ) :
    HasDerivAt (alleeCubic η) (-3 * u ^ 2 + 2 * (1 + η) * u - η) u := by
  have h : alleeCubic η = fun x : ℝ ↦ -x ^ 3 + (1 + η) * x ^ 2 - η * x := by
    ext x; simp only [alleeCubic_apply]; ring
  rw [h]
  exact ((((hasDerivAt_pow 3 u).neg).add ((hasDerivAt_pow 2 u).const_mul (1 + η))).sub
    ((hasDerivAt_id u).const_mul η)).congr_deriv (by ring)

/-- Pointwise formula for `deriv (alleeCubic η)`. -/
theorem deriv_alleeCubic (η u : ℝ) :
    deriv (alleeCubic η) u = -3 * u ^ 2 + 2 * (1 + η) * u - η :=
  (hasDerivAt_alleeCubic η u).deriv

/-- For every `η ∈ (0, 1)`, `alleeCubic η` is a compact-interval bistable nonlinearity. -/
theorem isCompactIntervalBistable_alleeCubic {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    IsCompactIntervalBistable (alleeCubic η) η := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (alleeCubic η) (Icc 0 1) x = -3 * x ^ 2 + 2 * (1 + η) * x - η := fun x hx ↦
    ((hasDerivAt_alleeCubic η x).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨h0, h1, (contDiff_alleeCubic η).contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro u _; simp only [alleeCubic_apply, mul_eq_zero, sub_eq_zero]
    exact ⟨fun h ↦ by rcases h with (rfl | rfl) | h <;> [left; right; right] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr (by linarith),
      fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
  · rw [hd 0 (left_mem_Icc.mpr zero_le_one)]; linarith
  · rw [hd η ⟨h0.le, h1.le⟩]; nlinarith
  · rw [hd 1 (right_mem_Icc.mpr zero_le_one)]; linarith

/-- Explicit integral of the Allee cubic: `∫₀¹ u (u - η) (1 - u) du = (1 - 2 η) / 12`. -/
theorem integral_alleeCubic (η : ℝ) :
    ∫ u in (0 : ℝ)..1, alleeCubic η u = (1 - 2 * η) / 12 := by
  let F : ℝ → ℝ := fun u ↦ -u ^ 4 / 4 + (1 + η) * u ^ 3 / 3 - η * u ^ 2 / 2
  have hF : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (alleeCubic η u) u := fun u _ ↦ by
    have h1 := ((hasDerivAt_pow 4 u).neg.div_const 4).congr_deriv
      (by ring : -(4 * u ^ 3) / 4 = -u ^ 3)
    have h2 := (((hasDerivAt_pow 3 u).const_mul (1 + η)).div_const 3).congr_deriv
      (by ring : (1 + η) * (3 * u ^ 2) / 3 = (1 + η) * u ^ 2)
    have h3 := (((hasDerivAt_pow 2 u).const_mul η).div_const 2).congr_deriv
      (by ring : η * (2 * u ^ 1) / 2 = η * u)
    exact ((h1.add h2).sub h3).congr_deriv (by simp only [alleeCubic_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((contDiff_alleeCubic η (n := 1)).continuous.intervalIntegrable 0 1)]
  dsimp [F]; ring

/-- The exact Huxley traveling-wave profile `s ↦ (1 + exp (-s / √2))⁻¹`. -/
def huxleyWave (s : ℝ) : ℝ := (1 + Real.exp (-s / Real.sqrt 2))⁻¹

/-- Function-level defining equation for `ODE.huxleyWave`. -/
theorem huxleyWave_def : huxleyWave = fun s ↦ (1 + Real.exp (-s / Real.sqrt 2))⁻¹ := rfl

@[simp, grind =]
theorem huxleyWave_apply (s : ℝ) : huxleyWave s = (1 + Real.exp (-s / Real.sqrt 2))⁻¹ := rfl

/-- The Huxley traveling wave satisfies `huxleyWave 0 = 1 / 2`. -/
theorem huxleyWave_zero : huxleyWave 0 = 1 / 2 := by
  simp only [huxleyWave_apply, neg_zero, zero_div, Real.exp_zero]; norm_num

/-- `huxleyWave` takes values strictly inside `(0, 1)`. -/
theorem huxleyWave_mem_Ioo (s : ℝ) : huxleyWave s ∈ Ioo (0 : ℝ) 1 := by
  have he : 0 < Real.exp (-s / Real.sqrt 2) := Real.exp_pos _
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

/-- Exact first-order autonomous logistic identity satisfied by `huxleyWave`:
`U' = U (1 - U) / √2`. -/
theorem hasDerivAt_huxleyWave (s : ℝ) :
    HasDerivAt huxleyWave (huxleyWave s * (1 - huxleyWave s) / Real.sqrt 2) s := by
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hden : 1 + Real.exp (-s / Real.sqrt 2) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / Real.sqrt 2))
      (Real.exp (-s / Real.sqrt 2) * (-1 / Real.sqrt 2)) s := by
    simpa [mul_comm] using (((hasDerivAt_id s).neg.div_const (Real.sqrt 2)).congr_deriv
      (by ring : -1 / Real.sqrt 2 = -1 / Real.sqrt 2)).exp
  refine ((hexp.const_add (1 : ℝ)).inv hden).congr_deriv ?_
  rw [huxleyWave_apply]; set e := Real.exp (-s / Real.sqrt 2); field_simp [hden, hsq]; ring

/-- Pointwise formula for `deriv huxleyWave`. -/
theorem deriv_huxleyWave (s : ℝ) :
    deriv huxleyWave s = huxleyWave s * (1 - huxleyWave s) / Real.sqrt 2 :=
  (hasDerivAt_huxleyWave s).deriv

/-- `deriv huxleyWave` is strictly positive everywhere. -/
theorem deriv_huxleyWave_pos (s : ℝ) : 0 < deriv huxleyWave s := by
  rw [deriv_huxleyWave]; have hm := huxleyWave_mem_Ioo s
  exact div_pos (mul_pos hm.1 (sub_pos.mpr hm.2)) (Real.sqrt_pos.mpr two_pos)

/-- `huxleyWave` is strictly increasing on `ℝ`. -/
theorem strictMono_huxleyWave : StrictMono huxleyWave :=
  strictMono_of_deriv_pos deriv_huxleyWave_pos

/-- Exact second derivative of `huxleyWave`: `U'' = U (1 - U) (1 - 2 U) / 2`. -/
theorem hasDerivAt_deriv_huxleyWave (s : ℝ) :
    HasDerivAt (deriv huxleyWave)
      (huxleyWave s * (1 - huxleyWave s) * (1 - 2 * huxleyWave s) / 2) s := by
  rw [show deriv huxleyWave = fun x ↦ huxleyWave x * (1 - huxleyWave x) / Real.sqrt 2 from
    funext deriv_huxleyWave]
  have h1 := hasDerivAt_huxleyWave s
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsq0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  convert (h1.mul (h1.const_sub 1)).div_const (Real.sqrt 2) using 1
  field_simp [hsq0]; rw [hsq]; ring

/-- `huxleyWave s → 0` as `s → -∞`. -/
theorem tendsto_huxleyWave_atBot : Tendsto huxleyWave atBot (𝓝 0) := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have h1 : Tendsto (fun s : ℝ ↦ -s / Real.sqrt 2) atBot atTop := by
    simpa [div_eq_mul_inv] using tendsto_neg_atBot_atTop.atTop_mul_const hc
  exact (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
    (Real.tendsto_exp_atTop.comp h1))).congr fun _ ↦ rfl

/-- `huxleyWave s → 1` as `s → +∞`. -/
theorem tendsto_huxleyWave_atTop : Tendsto huxleyWave atTop (𝓝 1) := by
  have hc : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have h1 : Tendsto (fun s : ℝ ↦ -s / Real.sqrt 2) atTop atBot := by
    simpa [div_eq_mul_inv] using tendsto_neg_atTop_atBot.atBot_mul_const hc
  have h2 : Tendsto (fun s : ℝ ↦ 1 + Real.exp (-s / Real.sqrt 2)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp h1)
  simpa [huxleyWave_def] using h2.inv₀ one_ne_zero

end AlleeCubicAndHuxley

/-! ### 3. Canonical `C¹(ℝ)` Globally Lipschitz Extension -/

section CompactBistableExt

/-- Canonical affine `C¹(ℝ)` extension of a function `f` outside `[0, 1]`, matching its
one-sided derivatives within `[0, 1]` at `0` and `1`. -/
def compactBistableExt (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then f 0 + derivWithin f (Icc 0 1) 0 * u
  else if u ≤ 1 then f u
  else f 1 + derivWithin f (Icc 0 1) 1 * (u - 1)

/-- Function-level defining equation for `ODE.compactBistableExt`. -/
theorem compactBistableExt_def (f : ℝ → ℝ) :
    compactBistableExt f = fun u ↦
      if u < 0 then f 0 + derivWithin f (Icc 0 1) 0 * u
      else if u ≤ 1 then f u
      else f 1 + derivWithin f (Icc 0 1) 1 * (u - 1) := rfl

theorem compactBistableExt_of_neg (f : ℝ → ℝ) {u : ℝ} (hu : u < 0) :
    compactBistableExt f u = f 0 + derivWithin f (Icc 0 1) 0 * u := by simp [compactBistableExt, hu]
theorem compactBistableExt_eq_of_mem_Icc (f : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    compactBistableExt f u = f u := by simp [compactBistableExt, not_lt.mpr hu.1, hu.2]
theorem compactBistableExt_of_gt_one (f : ℝ → ℝ) {u : ℝ} (hu : 1 < u) :
    compactBistableExt f u = f 1 + derivWithin f (Icc 0 1) 1 * (u - 1) := by
  simp [compactBistableExt, show ¬ u < 0 by linarith, not_le.mpr hu]
theorem compactBistableExt_of_nonpos (f : ℝ → ℝ) {u : ℝ} (hu : u ≤ 0) :
    compactBistableExt f u = f 0 + derivWithin f (Icc 0 1) 0 * u := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp [compactBistableExt_eq_of_mem_Icc f (left_mem_Icc.mpr zero_le_one)]
  · exact compactBistableExt_of_neg f hlt
theorem compactBistableExt_of_one_le (f : ℝ → ℝ) {u : ℝ} (hu : 1 ≤ u) :
    compactBistableExt f u = f 1 + derivWithin f (Icc 0 1) 1 * (u - 1) := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp [compactBistableExt_eq_of_mem_Icc f (right_mem_Icc.mpr zero_le_one)]
  · exact compactBistableExt_of_gt_one f hlt

/-- For any `f ∈ C¹([0, 1])`, `compactBistableExt f` is differentiable at every `u ∈ ℝ` with
derivative `derivWithin f (Icc 0 1) (projIcc 0 1 zero_le_one u)`. -/
theorem hasDerivAt_compactBistableExt {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    (u : ℝ) :
    HasDerivAt (compactBistableExt f)
      (derivWithin f (Icc 0 1) (projIcc 0 1 zero_le_one u)) u := by
  have hdiff := hf.differentiableOn one_ne_zero
  have haf0 : ∀ x, HasDerivAt (fun t : ℝ ↦ f 0 + derivWithin f (Icc 0 1) 0 * t)
      (derivWithin f (Icc 0 1) 0) x := fun x ↦
    (((hasDerivAt_id x).const_mul _).const_add _).congr_deriv (by simp)
  have haf1 : ∀ x, HasDerivAt (fun t : ℝ ↦ f 1 + derivWithin f (Icc 0 1) 1 * (t - 1))
      (derivWithin f (Icc 0 1) 1) x := fun x ↦
    ((((hasDerivAt_id x).sub_const 1).const_mul _).const_add _).congr_deriv (by simp)
  by_cases hneg : u < 0
  · rw [show (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = 0 from
      congrArg Subtype.val (projIcc_of_le_left zero_le_one hneg.le)]
    exact (haf0 u).congr_of_eventuallyEq
      (eventually_of_mem (Iio_mem_nhds hneg) fun _ hx ↦ compactBistableExt_of_neg f hx)
  · by_cases hgt : 1 < u
    · rw [show (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = 1 from
        congrArg Subtype.val (projIcc_of_right_le zero_le_one hgt.le)]
      exact (haf1 u).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hgt) fun _ hx ↦ compactBistableExt_of_gt_one f hx)
    · have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨not_lt.mp hneg, not_lt.mp hgt⟩
      rw [show (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = u from
        congrArg Subtype.val (projIcc_of_mem zero_le_one hu_mem)]
      rcases eq_or_lt_of_le hu_mem.1 with rfl | h0
      · have hL : HasDerivWithinAt (compactBistableExt f) (derivWithin f (Icc 0 1) 0) (Iic 0) 0 :=
          (haf0 0).hasDerivWithinAt.congr (fun _ hx ↦ compactBistableExt_of_nonpos f hx)
            (compactBistableExt_of_nonpos f le_rfl)
        have hR : HasDerivWithinAt (compactBistableExt f) (derivWithin f (Icc 0 1) 0) (Ici 0) 0 :=
          ((hdiff 0 (left_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.congr
            (fun _ hx ↦ compactBistableExt_eq_of_mem_Icc f hx)
            (compactBistableExt_eq_of_mem_Icc f
              (left_mem_Icc.mpr zero_le_one))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
        simpa [Iic_union_Ici] using hL.union hR
      · rcases eq_or_lt_of_le hu_mem.2 with rfl | h1
        · have hL : HasDerivWithinAt (compactBistableExt f)
              (derivWithin f (Icc 0 1) 1) (Iic 1) 1 :=
            ((hdiff 1 (right_mem_Icc.mpr zero_le_one)).hasDerivWithinAt.congr
              (fun _ hx ↦ compactBistableExt_eq_of_mem_Icc f hx)
              (compactBistableExt_eq_of_mem_Icc f
                (right_mem_Icc.mpr zero_le_one))).mono_of_mem_nhdsWithin
                (Icc_mem_nhdsLE zero_lt_one)
          have hR : HasDerivWithinAt (compactBistableExt f)
              (derivWithin f (Icc 0 1) 1) (Ici 1) 1 :=
            (haf1 1).hasDerivWithinAt.congr (fun _ hx ↦ compactBistableExt_of_one_le f hx)
              (compactBistableExt_of_one_le f le_rfl)
          simpa [Iic_union_Ici] using hL.union hR
        · exact ((hdiff u hu_mem).hasDerivWithinAt.congr
            (fun _ hx ↦ compactBistableExt_eq_of_mem_Icc f hx)
            (compactBistableExt_eq_of_mem_Icc f hu_mem)).hasDerivAt (Icc_mem_nhds h0 h1)

/-- Closed-form derivative of `compactBistableExt f` via `Set.projIcc`. -/
theorem deriv_compactBistableExt {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (u : ℝ) :
    deriv (compactBistableExt f) u = derivWithin f (Icc 0 1) (projIcc 0 1 zero_le_one u) :=
  (hasDerivAt_compactBistableExt hf u).deriv

/-- On `[0, 1]`, `deriv (compactBistableExt f)` agrees with `derivWithin f (Icc 0 1)`. -/
theorem deriv_compactBistableExt_of_mem_Icc {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    deriv (compactBistableExt f) u = derivWithin f (Icc 0 1) u := by
  rw [deriv_compactBistableExt hf u, projIcc_of_mem zero_le_one hu]

/-- `compactBistableExt f` is globally `C¹` on `ℝ` whenever `f ∈ C¹([0, 1])`. -/
theorem contDiff_compactBistableExt {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ContDiff ℝ 1 (compactBistableExt f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_compactBistableExt hf u).differentiableAt, ?_⟩
  have hcont_d : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  rw [show deriv (compactBistableExt f) =
      fun u ↦ derivWithin f (Icc 0 1) (projIcc 0 1 zero_le_one u) from
    funext (deriv_compactBistableExt hf)]
  exact hcont_d.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun u ↦ (projIcc 0 1 zero_le_one u).property)

/-- `compactBistableExt f` is globally Lipschitz on `ℝ` whenever `f ∈ C¹([0, 1])`. -/
theorem exists_lipschitzWith_compactBistableExt {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) :
    ∃ K : ℝ≥0, LipschitzWith K (compactBistableExt f) := by
  have hcont_d : ContinuousOn (derivWithin f (Icc 0 1)) (Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_d
  refine ⟨⟨max C 0, le_max_right C 0⟩, lipschitzWith_of_nnNorm_deriv_le
    (fun u ↦ (hasDerivAt_compactBistableExt hf u).differentiableAt) fun u ↦ ?_⟩
  change ‖deriv (compactBistableExt f) u‖ ≤ max C 0
  rw [deriv_compactBistableExt hf u]
  exact (hC _ (projIcc 0 1 zero_le_one u).property).trans (le_max_left C 0)

theorem compactBistableExt_pos_of_neg {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) {u : ℝ} (hu : u < 0) :
    0 < compactBistableExt f u := by
  rw [compactBistableExt_of_neg f hu, hf.zero_eq_zero, zero_add]
  exact mul_pos_of_neg_of_neg hf.deriv_neg_at_zero hu

theorem compactBistableExt_neg_of_gt_one {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) {u : ℝ} (hu : 1 < u) :
    compactBistableExt f u < 0 := by
  rw [compactBistableExt_of_gt_one f hu, hf.one_eq_zero, zero_add]
  exact mul_neg_of_neg_of_pos hf.deriv_neg_at_one (sub_pos.mpr hu)

end CompactBistableExt

/-! ### 4. Global Allee Bistable Nonlinearities -/

section AlleeBistableNonlinearity

/-- A function `f : ℝ → ℝ` is a **global Allee bistable nonlinearity** with unstable threshold
`η ∈ (0, 1)` if `f ∈ C¹(ℝ)`, its zeros are `0, η, 1`, it is strictly positive on `(-∞, 0)` and
`(η, 1)`, strictly negative on `(0, η)` and `(1, ∞)`, and satisfies `f'(0) < 0`, `f'(η) > 0`, and
`f'(1) < 0`. Global Lipschitz continuity is kept separate so both `alleeCubic η` and
`compactBistableExt f` satisfy this predicate. -/
def IsAlleeBistableNonlinearity (f : ℝ → ℝ) (η : ℝ) : Prop :=
  0 < η ∧ η < 1 ∧ ContDiff ℝ 1 f ∧
    f 0 = 0 ∧ f η = 0 ∧ f 1 = 0 ∧
    (∀ u < 0, 0 < f u) ∧ (∀ u ∈ Ioo 0 η, f u < 0) ∧
    (∀ u ∈ Ioo η 1, 0 < f u) ∧ (∀ u > 1, f u < 0) ∧
    deriv f 0 < 0 ∧ 0 < deriv f η ∧ deriv f 1 < 0

/-- Explicit defining equation for `ODE.IsAlleeBistableNonlinearity`. -/
theorem isAlleeBistableNonlinearity_def (f : ℝ → ℝ) (η : ℝ) :
    IsAlleeBistableNonlinearity f η =
      (0 < η ∧ η < 1 ∧ ContDiff ℝ 1 f ∧ f 0 = 0 ∧ f η = 0 ∧ f 1 = 0 ∧
        (∀ u < 0, 0 < f u) ∧ (∀ u ∈ Ioo 0 η, f u < 0) ∧
        (∀ u ∈ Ioo η 1, 0 < f u) ∧ (∀ u > 1, f u < 0) ∧
        deriv f 0 < 0 ∧ 0 < deriv f η ∧ deriv f 1 < 0) := rfl

@[simp, grind =]
theorem isAlleeBistableNonlinearity_iff {f : ℝ → ℝ} {η : ℝ} :
    IsAlleeBistableNonlinearity f η ↔
      0 < η ∧ η < 1 ∧ ContDiff ℝ 1 f ∧ f 0 = 0 ∧ f η = 0 ∧ f 1 = 0 ∧
      (∀ u < 0, 0 < f u) ∧ (∀ u ∈ Ioo 0 η, f u < 0) ∧
      (∀ u ∈ Ioo η 1, 0 < f u) ∧ (∀ u > 1, f u < 0) ∧
      deriv f 0 < 0 ∧ 0 < deriv f η ∧ deriv f 1 < 0 := Iff.rfl

/-- Every zero of a global Allee bistable nonlinearity on `ℝ` is one of `0`, `η`, or `1`. -/
theorem IsAlleeBistableNonlinearity.eq_zero_iff {f : ℝ → ℝ} {η : ℝ}
    (hf : IsAlleeBistableNonlinearity f η) (u : ℝ) : f u = 0 ↔ u = 0 ∨ u = η ∨ u = 1 := by
  obtain ⟨_, _, _, h0, hη, h1, hneg, hl, hr, hgt, _, _, _⟩ := hf
  refine ⟨fun hfu ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
  rcases lt_trichotomy u 0 with h | rfl | h; · exact absurd hfu (hneg u h).ne'
  · exact Or.inl rfl
  · rcases lt_trichotomy u η with h' | rfl | h'; · exact absurd hfu (hl u ⟨h, h'⟩).ne
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy u 1 with h'' | rfl | h''
      · exact absurd hfu (hr u ⟨h', h''⟩).ne'
      · exact Or.inr (Or.inr rfl)
      · exact absurd hfu (hgt u h'').ne

/-- Restricting a global Allee bistable nonlinearity to `[0, 1]` gives a compact-interval
bistable nonlinearity. -/
theorem isCompactIntervalBistable_of_isAlleeBistableNonlinearity {f : ℝ → ℝ} {η : ℝ}
    (hf : IsAlleeBistableNonlinearity f η) : IsCompactIntervalBistable f η := by
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, derivWithin f (Icc 0 1) x = deriv f x := fun x hx ↦
    ((hf.2.2.1.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨hf.1, hf.2.1, hf.2.2.1.contDiffOn, fun u _ ↦ hf.eq_zero_iff u, ?_, ?_, ?_⟩
  · rw [hd 0 (left_mem_Icc.mpr zero_le_one)]; exact hf.2.2.2.2.2.2.2.2.2.2.1
  · rw [hd η ⟨hf.1.le, hf.2.1.le⟩]; exact hf.2.2.2.2.2.2.2.2.2.2.2.1
  · rw [hd 1 (right_mem_Icc.mpr zero_le_one)]; exact hf.2.2.2.2.2.2.2.2.2.2.2.2

/-- The canonical affine extension `compactBistableExt f` of any compact-interval bistable
nonlinearity is a global Allee bistable nonlinearity. -/
theorem isAlleeBistableNonlinearity_compactBistableExt {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) :
    IsAlleeBistableNonlinearity (compactBistableExt f) η := by
  refine ⟨hf.eta_pos, hf.eta_lt_one, contDiff_compactBistableExt hf.contDiffOn, ?_, ?_, ?_,
    fun u hu ↦ compactBistableExt_pos_of_neg hf hu, ?_, ?_,
    fun u hu ↦ compactBistableExt_neg_of_gt_one hf hu, ?_, ?_, ?_⟩
  · rw [compactBistableExt_eq_of_mem_Icc f (left_mem_Icc.mpr zero_le_one)]; exact hf.zero_eq_zero
  · rw [compactBistableExt_eq_of_mem_Icc f ⟨hf.eta_pos.le, hf.eta_lt_one.le⟩]
    exact hf.eta_eq_zero
  · rw [compactBistableExt_eq_of_mem_Icc f (right_mem_Icc.mpr zero_le_one)]; exact hf.one_eq_zero
  · intro u hu
    rw [compactBistableExt_eq_of_mem_Icc f ⟨hu.1.le, hu.2.le.trans hf.eta_lt_one.le⟩]
    exact hf.neg_of_mem_Ioo_left hu
  · intro u hu
    rw [compactBistableExt_eq_of_mem_Icc f ⟨hf.eta_pos.le.trans hu.1.le, hu.2.le⟩]
    exact hf.pos_of_mem_Ioo_right hu
  · rw [deriv_compactBistableExt_of_mem_Icc hf.contDiffOn (left_mem_Icc.mpr zero_le_one)]
    exact hf.deriv_neg_at_zero
  · rw [deriv_compactBistableExt_of_mem_Icc hf.contDiffOn ⟨hf.eta_pos.le, hf.eta_lt_one.le⟩]
    exact hf.derivWithin_eta_pos
  · rw [deriv_compactBistableExt_of_mem_Icc hf.contDiffOn (right_mem_Icc.mpr zero_le_one)]
    exact hf.deriv_neg_at_one

/-- For every `η ∈ (0, 1)`, the cubic `alleeCubic η` is a global Allee bistable nonlinearity. -/
theorem isAlleeBistableNonlinearity_alleeCubic {η : ℝ} (h0 : 0 < η) (h1 : η < 1) :
    IsAlleeBistableNonlinearity (alleeCubic η) η := by
  refine ⟨h0, h1, contDiff_alleeCubic η, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun u hu ↦ mul_pos (mul_pos_of_neg_of_neg hu (by linarith)) (by linarith)
  · exact fun u hu ↦
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu.1 (sub_neg.mpr hu.2)) (by linarith [hu.2])
  · exact fun u hu ↦ mul_pos (mul_pos (lt_trans h0 hu.1) (sub_pos.mpr hu.1)) (sub_pos.mpr hu.2)
  · exact fun u hu ↦ mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (sub_neg.mpr hu)
  · rw [deriv_alleeCubic]; linarith
  · rw [deriv_alleeCubic]; nlinarith
  · rw [deriv_alleeCubic]; linarith

end AlleeBistableNonlinearity

/-! ### 5. Planar Vector Field, Global Flow, and Damped Second-Order ODE -/

section PlanarODE

/-- The first-order planar vector field `(u, v) ↦ (v, -c * v - f u)` corresponding to the damped
second-order equation `-u'' - c u' = f(u)`. -/
def dampedPlanarField (f : ℝ → ℝ) (c : ℝ) : (ℝ × ℝ) → (ℝ × ℝ) :=
  fun p ↦ (p.2, -c * p.2 - f p.1)

/-- Function-level defining equation for `ODE.dampedPlanarField`. -/
theorem dampedPlanarField_def (f : ℝ → ℝ) (c : ℝ) :
    dampedPlanarField f c = fun p ↦ (p.2, -c * p.2 - f p.1) := rfl

@[simp, grind =]
theorem dampedPlanarField_apply (f : ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) :
    dampedPlanarField f c p = (p.2, -c * p.2 - f p.1) := rfl

/-- If `f` is globally `K`-Lipschitz, then `dampedPlanarField f c` is globally Lipschitz on
`ℝ × ℝ` (with the product sup-norm) with constant `max 1 (‖c‖₊ + K)`. -/
theorem lipschitzWith_dampedPlanarField {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (c : ℝ) : LipschitzWith (max 1 (‖c‖₊ + K)) (dampedPlanarField f c) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq]
  simp only [dampedPlanarField_apply, NNReal.coe_max, NNReal.coe_one, NNReal.coe_add, coe_nnNorm,
    Real.norm_eq_abs]
  have hp1 : dist p.1 q.1 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_left _ _
  have hp2 : dist p.2 q.2 ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_max_right _ _
  have hM : (0 : ℝ) ≤ max (dist p.1 q.1) (dist p.2 q.2) := le_trans dist_nonneg hp1
  refine max_le (hp2.trans ?_) ?_
  · simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (|c| + K)) hM
  have h2 : dist (-c * p.2 - f p.1) (-c * q.2 - f q.1) ≤
      |c| * dist p.2 q.2 + K * dist p.1 q.1 := by
    rw [Real.dist_eq, show (-c * p.2 - f p.1) - (-c * q.2 - f q.1) =
        (-c) * (p.2 - q.2) - (f p.1 - f q.1) by ring]
    calc _ ≤ |(-c) * (p.2 - q.2)| + |f p.1 - f q.1| := abs_sub _ _
      _ = |c| * dist p.2 q.2 + dist (f p.1) (f q.1) := by
        rw [abs_mul, abs_neg, Real.dist_eq, Real.dist_eq]
      _ ≤ |c| * dist p.2 q.2 + K * dist p.1 q.1 := add_le_add le_rfl (hf.dist_le_mul p.1 q.1)
  calc _ ≤ |c| * max (dist p.1 q.1) (dist p.2 q.2) +
          (K : ℝ) * max (dist p.1 q.1) (dist p.2 q.2) :=
        h2.trans (add_le_add (mul_le_mul_of_nonneg_left hp2 (abs_nonneg c))
          (mul_le_mul_of_nonneg_left hp1 K.coe_nonneg))
    _ = (|c| + K) * max (dist p.1 q.1) (dist p.2 q.2) := by ring
    _ ≤ max 1 (|c| + K) * max (dist p.1 q.1) (dist p.2 q.2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hM

/-- The global autonomous flow of the damped planar vector field `dampedPlanarField f c`, built
directly on `ODE.globalSolution` from `TauCeti.Analysis.ODE.GlobalSolution`. -/
def dampedGlobalFlow (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) (c : ℝ)
    (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  ODE.globalSolution (dampedPlanarField f c) (lipschitzWith_dampedPlanarField hf c) p s

/-- Function-level defining equation for `ODE.dampedGlobalFlow`. -/
theorem dampedGlobalFlow_def (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) (c : ℝ)
    (p : ℝ × ℝ) : dampedGlobalFlow f hf c p =
      ODE.globalSolution (dampedPlanarField f c) (lipschitzWith_dampedPlanarField hf c) p := rfl
@[simp] theorem dampedGlobalFlow_zero (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) (c : ℝ)
    (p : ℝ × ℝ) : dampedGlobalFlow f hf c p 0 = p := ODE.globalSolution_zero _ _ p
/-- `dampedGlobalFlow` does not depend on the choice of Lipschitz constant for `f`. -/
theorem dampedGlobalFlow_congr (f : ℝ → ℝ) {K K' : ℝ≥0} (hf : LipschitzWith K f)
    (hf' : LipschitzWith K' f) (c : ℝ) (p : ℝ × ℝ) :
    dampedGlobalFlow f hf c p = dampedGlobalFlow f hf' c p := ODE.globalSolution_congr _ _ _ p
/-- Group flow law for `dampedGlobalFlow`. -/
theorem dampedGlobalFlow_add (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) (c : ℝ)
    (p : ℝ × ℝ) (s t : ℝ) : dampedGlobalFlow f hf c p (s + t) =
      dampedGlobalFlow f hf c (dampedGlobalFlow f hf c p s) t :=
  ODE.globalSolution_add _ _ p s t
/-- Every trajectory of `dampedGlobalFlow` solves `γ' = dampedPlanarField f c ∘ γ`. -/
theorem hasDerivAt_dampedGlobalFlow (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (c : ℝ) (p : ℝ × ℝ) (s : ℝ) : HasDerivAt (dampedGlobalFlow f hf c p)
      (dampedPlanarField f c (dampedGlobalFlow f hf c p s)) s :=
  ODE.hasDerivAt_globalSolution _ _ p s
/-- Joint continuity of `dampedGlobalFlow` in time and initial phase-plane point. -/
theorem continuous_dampedGlobalFlow (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (c : ℝ) : Continuous fun q : ℝ × (ℝ × ℝ) ↦ dampedGlobalFlow f hf c q.2 q.1 :=
  ODE.continuous_globalSolution _ _
/-- Exponential separation bound for two trajectories of `dampedGlobalFlow`. -/
theorem dist_dampedGlobalFlow_le (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f) (c : ℝ)
    (p q : ℝ × ℝ) (s : ℝ) :
    dist (dampedGlobalFlow f hf c p s) (dampedGlobalFlow f hf c q s) ≤
      dist p q * Real.exp ((max 1 (‖c‖₊ + K) : ℝ≥0) * |s|) :=
  ODE.dist_globalSolution_le _ _ p q s

/-- A global classical solution of the damped second-order ODE `-u'' - c u' = f(u)` on `ℝ`. -/
def IsDampedSecondOrderSolution (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, HasDerivAt u (deriv u s) s ∧ HasDerivAt (deriv u) (-c * deriv u s - f (u s)) s

/-- Explicit defining equation for `ODE.IsDampedSecondOrderSolution`. -/
theorem isDampedSecondOrderSolution_def (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    IsDampedSecondOrderSolution f c u = (∀ s : ℝ, HasDerivAt u (deriv u s) s ∧
      HasDerivAt (deriv u) (-c * deriv u s - f (u s)) s) := rfl
@[simp, grind =]
theorem isDampedSecondOrderSolution_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    IsDampedSecondOrderSolution f c u ↔ ∀ s : ℝ, HasDerivAt u (deriv u s) s ∧
      HasDerivAt (deriv u) (-c * deriv u s - f (u s)) s := Iff.rfl

/-- A classical solution of `-u'' - c u' = f(u)` on a subset `S ⊆ ℝ` (with two-sided
derivatives at every `s ∈ S`). -/
def IsDampedSecondOrderSolutionOn (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, HasDerivAt u (deriv u s) s ∧ HasDerivAt (deriv u) (-c * deriv u s - f (u s)) s

/-- Explicit defining equation for `ODE.IsDampedSecondOrderSolutionOn`. -/
theorem isDampedSecondOrderSolutionOn_def (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) (S : Set ℝ) :
    IsDampedSecondOrderSolutionOn f c u S =
      (∀ s ∈ S, HasDerivAt u (deriv u s) s ∧ HasDerivAt (deriv u) (-c * deriv u s - f (u s)) s) :=
  rfl
@[simp, grind =]
theorem isDampedSecondOrderSolutionOn_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} {S : Set ℝ} :
    IsDampedSecondOrderSolutionOn f c u S ↔ ∀ s ∈ S, HasDerivAt u (deriv u s) s ∧
      HasDerivAt (deriv u) (-c * deriv u s - f (u s)) s := Iff.rfl
theorem isDampedSecondOrderSolutionOn_univ_iff {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ} :
    IsDampedSecondOrderSolutionOn f c u univ ↔ IsDampedSecondOrderSolution f c u := by simp
theorem IsDampedSecondOrderSolutionOn.mono {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    {S T : Set ℝ} (h : IsDampedSecondOrderSolutionOn f c u T) (hST : S ⊆ T) :
    IsDampedSecondOrderSolutionOn f c u S := fun s hs ↦ h s (hST hs)

namespace IsDampedSecondOrderSolution

variable {f g : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}

theorem on (hu : IsDampedSecondOrderSolution f c u) (S : Set ℝ) :
    IsDampedSecondOrderSolutionOn f c u S := fun s _ ↦ hu s
theorem hasDerivAt (hu : IsDampedSecondOrderSolution f c u) (s : ℝ) :
    HasDerivAt u (deriv u s) s := (hu s).1
theorem hasDerivAt_deriv (hu : IsDampedSecondOrderSolution f c u) (s : ℝ) :
    HasDerivAt (deriv u) (-c * deriv u s - f (u s)) s := (hu s).2
theorem differentiable (hu : IsDampedSecondOrderSolution f c u) : Differentiable ℝ u :=
  fun s ↦ (hu.hasDerivAt s).differentiableAt
theorem differentiable_deriv (hu : IsDampedSecondOrderSolution f c u) :
    Differentiable ℝ (deriv u) := fun s ↦ (hu.hasDerivAt_deriv s).differentiableAt
theorem continuous (hu : IsDampedSecondOrderSolution f c u) : Continuous u :=
  hu.differentiable.continuous
theorem continuous_deriv (hu : IsDampedSecondOrderSolution f c u) : Continuous (deriv u) :=
  hu.differentiable_deriv.continuous
theorem deriv_deriv_eq (hu : IsDampedSecondOrderSolution f c u) (s : ℝ) :
    deriv (deriv u) s = -c * deriv u s - f (u s) := (hu.hasDerivAt_deriv s).deriv
theorem eq_second_order (hu : IsDampedSecondOrderSolution f c u) (s : ℝ) :
    -deriv (deriv u) s - c * deriv u s = f (u s) := by linarith [hu.deriv_deriv_eq s]

/-- Translation invariance of autonomous damped second-order solutions. -/
theorem translate (hu : IsDampedSecondOrderSolution f c u) (τ : ℝ) :
    IsDampedSecondOrderSolution f c (fun s ↦ u (s + τ)) := by
  have hd : ∀ s, HasDerivAt (fun x ↦ u (x + τ)) (deriv u (s + τ)) s := fun s ↦ by
    simpa [Function.comp_def] using (hu.hasDerivAt (s + τ)).comp s ((hasDerivAt_id s).add_const τ)
  have hdeq : deriv (fun x ↦ u (x + τ)) = fun x ↦ deriv u (x + τ) :=
    funext fun s ↦ (hd s).deriv
  intro s; refine ⟨by rw [hdeq]; exact hd s, ?_⟩; rw [hdeq]
  simpa [Function.comp_def] using
    (hu.hasDerivAt_deriv (s + τ)).comp s ((hasDerivAt_id s).add_const τ)

/-- Congruence of `IsDampedSecondOrderSolution` when `f` and `g` agree on a set containing the
range of `u`. -/
theorem congr_of_mem (hu : IsDampedSecondOrderSolution f c u) {S : Set ℝ}
    (hS : ∀ s, u s ∈ S) (hfg : EqOn f g S) :
    IsDampedSecondOrderSolution g c u := fun s ↦
  ⟨hu.hasDerivAt s, by rw [← hfg (hS s)]; exact hu.hasDerivAt_deriv s⟩

end IsDampedSecondOrderSolution

/-- A constant function `u ≡ u₀` solves `-u'' - c u' = f(u)` whenever `f u₀ = 0`. -/
theorem isDampedSecondOrderSolution_const {f : ℝ → ℝ} (c : ℝ) {u₀ : ℝ}
    (h0 : f u₀ = 0) : IsDampedSecondOrderSolution f c (fun _ ↦ u₀) := by
  intro s
  rw [show deriv (fun _ : ℝ ↦ u₀) = fun _ ↦ 0 from funext fun x ↦ deriv_const x u₀]
  exact ⟨hasDerivAt_const s u₀, by simpa [h0] using hasDerivAt_const s (0 : ℝ)⟩

/-- Equivalence between a damped second-order scalar solution and a first-order planar
trajectory of `dampedPlanarField f c`. -/
theorem isDampedSecondOrderSolution_iff_exists_planar (f : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    IsDampedSecondOrderSolution f c u ↔ ∃ γ : ℝ → ℝ × ℝ, (∀ s, (γ s).1 = u s) ∧
      ∀ s, HasDerivAt γ (dampedPlanarField f c (γ s)) s := by
  refine ⟨fun hu ↦ ⟨fun s ↦ (u s, deriv u s), fun _ ↦ rfl,
      fun s ↦ (hu.hasDerivAt s).prodMk (hu.hasDerivAt_deriv s)⟩, ?_⟩
  rintro ⟨γ, h1, hγ⟩
  have hdu : ∀ s, HasDerivAt u (γ s).2 s := fun s ↦
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (hγ s)).congr_of_eventuallyEq (.of_forall fun t ↦ (h1 t).symm)
  have hdeq : deriv u = fun s ↦ (γ s).2 := funext fun s ↦ (hdu s).deriv
  intro s; refine ⟨by rw [hdeq]; exact hdu s, ?_⟩; rw [hdeq]
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (hγ s)).congr_deriv (by simp [h1 s])

/-- The first coordinate of `dampedGlobalFlow` solves `-u'' - c u' = f(u)`, with derivative
given by the second coordinate. -/
theorem deriv_dampedGlobalFlow_fst (f : ℝ → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    (c : ℝ) (p : ℝ × ℝ) (s : ℝ) :
    deriv (fun t ↦ (dampedGlobalFlow f hf c p t).1) s = (dampedGlobalFlow f hf c p s).2 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_dampedGlobalFlow f hf c p s)).deriv
theorem isDampedSecondOrderSolution_dampedGlobalFlow_fst (f : ℝ → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : ℝ) (p : ℝ × ℝ) :
    IsDampedSecondOrderSolution f c (fun s ↦ (dampedGlobalFlow f hf c p s).1) :=
  (isDampedSecondOrderSolution_iff_exists_planar f c _).mpr
    ⟨dampedGlobalFlow f hf c p, fun _ ↦ rfl, hasDerivAt_dampedGlobalFlow f hf c p⟩

/-- If `f` is continuous on a set `S` containing the range of a damped second-order solution `u`,
then `u` is twice continuously differentiable (`ContDiff ℝ 2`). -/
theorem contDiff_two_of_isDampedSecondOrderSolution_of_continuousOn {f : ℝ → ℝ} {c : ℝ}
    {u : ℝ → ℝ} {S : Set ℝ} (hf : ContinuousOn f S)
    (hu : IsDampedSecondOrderSolution f c u) (huS : ∀ s, u s ∈ S) : ContDiff ℝ 2 u := by
  have h2 : ContDiff ℝ 1 (deriv u) := by
    rw [contDiff_one_iff_deriv]; refine ⟨hu.differentiable_deriv, ?_⟩
    rw [show deriv (deriv u) = fun s ↦ -c * deriv u s - f (u s) from funext hu.deriv_deriv_eq]
    exact (continuous_const.mul hu.continuous_deriv).sub (hf.comp_continuous hu.continuous huS)
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hu.differentiable, fun h ↦ absurd h (by simp), h2⟩

/-- If `f` is continuous on `ℝ`, every damped second-order solution `u` is `C²(ℝ)`. -/
theorem contDiff_two_of_isDampedSecondOrderSolution {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsDampedSecondOrderSolution f c u) : ContDiff ℝ 2 u :=
  contDiff_two_of_isDampedSecondOrderSolution_of_continuousOn hf.continuousOn hu
    (fun _ ↦ mem_univ _)

/-- **Uniqueness of initial value problems** for globally Lipschitz `f`, derived directly from
`ODE.eq_globalSolution`. -/
theorem eq_of_isDampedSecondOrderSolution {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {c : ℝ} {u₁ u₂ : ℝ → ℝ} (hu₁ : IsDampedSecondOrderSolution f c u₁)
    (hu₂ : IsDampedSecondOrderSolution f c u₂) {s₀ : ℝ}
    (h0 : u₁ s₀ = u₂ s₀) (h1 : deriv u₁ s₀ = deriv u₂ s₀) : u₁ = u₂ := by
  let v₁ := fun t ↦ u₁ (t + s₀); let v₂ := fun t ↦ u₂ (t + s₀)
  have hv₁ := hu₁.translate s₀; have hv₂ := hu₂.translate s₀
  let γ₁ : ℝ → ℝ × ℝ := fun t ↦ (v₁ t, deriv v₁ t)
  let γ₂ : ℝ → ℝ × ℝ := fun t ↦ (v₂ t, deriv v₂ t)
  have hdv₁0 : deriv v₁ 0 = deriv u₁ s₀ :=
    (by simpa [v₁, Function.comp_def] using
      (hu₁.hasDerivAt (0 + s₀)).comp 0 ((hasDerivAt_id (0 : ℝ)).add_const s₀) :
      HasDerivAt v₁ (deriv u₁ s₀) 0).deriv
  have hdv₂0 : deriv v₂ 0 = deriv u₂ s₀ :=
    (by simpa [v₂, Function.comp_def] using
      (hu₂.hasDerivAt (0 + s₀)).comp 0 ((hasDerivAt_id (0 : ℝ)).add_const s₀) :
      HasDerivAt v₂ (deriv u₂ s₀) 0).deriv
  have heq₁ := ODE.eq_globalSolution _ (lipschitzWith_dampedPlanarField hf c)
    (fun t ↦ (hv₁.hasDerivAt t).prodMk (hv₁.hasDerivAt_deriv t))
  have heq₂ := ODE.eq_globalSolution _ (lipschitzWith_dampedPlanarField hf c)
    (fun t ↦ (hv₂.hasDerivAt t).prodMk (hv₂.hasDerivAt_deriv t))
  have h0' : (v₁ 0, deriv v₁ 0) = (v₂ 0, deriv v₂ 0) :=
    Prod.ext (by simpa [v₁, v₂] using h0) (by simp only [hdv₁0, hdv₂0, h1])
  have hγ : γ₁ = γ₂ := heq₁.trans (by rw [h0']; exact heq₂.symm)
  ext s; simpa [γ₁, γ₂, v₁, v₂] using congrArg Prod.fst (congrFun hγ (s - s₀))

/-- **Uniqueness of initial value problems** for `[0, 1]`-valued solutions when
`f ∈ C¹([0, 1])`, obtained by passing to `compactBistableExt f`. -/
theorem eq_of_isDampedSecondOrderSolution_of_mem_Icc {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 1)) {c : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsDampedSecondOrderSolution f c u₁) (hu₂ : IsDampedSecondOrderSolution f c u₂)
    (h1_mem : ∀ s, u₁ s ∈ Icc (0 : ℝ) 1) (h2_mem : ∀ s, u₂ s ∈ Icc (0 : ℝ) 1)
    {s₀ : ℝ} (h0 : u₁ s₀ = u₂ s₀) (h1 : deriv u₁ s₀ = deriv u₂ s₀) : u₁ = u₂ := by
  obtain ⟨K, hK⟩ := exists_lipschitzWith_compactBistableExt hf
  have hfg : EqOn f (compactBistableExt f) (Icc (0 : ℝ) 1) :=
    fun u hu ↦ (compactBistableExt_eq_of_mem_Icc f hu).symm
  exact eq_of_isDampedSecondOrderSolution hK (hu₁.congr_of_mem h1_mem hfg)
    (hu₂.congr_of_mem h2_mem hfg) h0 h1

/-- Existence and uniqueness of a global solution to `-u'' - c u' = f(u)` with prescribed
initial data `(u(s₀), u'(s₀)) = (u₀, v₀)` for globally Lipschitz `f`. -/
theorem exists_unique_isDampedSecondOrderSolution {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c s₀ u₀ v₀ : ℝ) :
    ∃! u : ℝ → ℝ, IsDampedSecondOrderSolution f c u ∧ u s₀ = u₀ ∧ deriv u s₀ = v₀ := by
  let u : ℝ → ℝ := fun s ↦ (dampedGlobalFlow f hf c (u₀, v₀) (s - s₀)).1
  have hu_sol : IsDampedSecondOrderSolution f c u := by
    simpa [u, sub_eq_add_neg] using
      (isDampedSecondOrderSolution_dampedGlobalFlow_fst f hf c (u₀, v₀)).translate (-s₀)
  have hdu0 : deriv u s₀ = v₀ := by
    have hfst : HasDerivAt (fun t ↦ (dampedGlobalFlow f hf c (u₀, v₀) t).1)
        (dampedGlobalFlow f hf c (u₀, v₀) (s₀ - s₀)).2 (s₀ - s₀) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (s₀ - s₀)
        (hasDerivAt_dampedGlobalFlow f hf c (u₀, v₀) (s₀ - s₀))
    have hd : HasDerivAt u v₀ s₀ := by
      have hc := hfst.comp (h := fun x : ℝ ↦ x - s₀) s₀ ((hasDerivAt_id s₀).sub_const s₀)
      simpa [u, Function.comp_def] using hc
    exact hd.deriv
  refine ⟨u, ⟨hu_sol, by simp [u], hdu0⟩, fun w ⟨hw, hw0, hdw0⟩ ↦
    eq_of_isDampedSecondOrderSolution hf hw hu_sol (hw0.trans (by simp [u]))
      (hdw0.trans hdu0.symm)⟩

/-- Quantitative two-sided Grönwall comparison between two damped second-order solutions with
possibly different damping parameters `c` and `c'`, valid on `[a, b]` from any reference time
`s₀ ∈ [a, b]`. Built directly on `TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le`. -/
theorem dist_pair_le_gronwallBound_of_isDampedSecondOrderSolution
    {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) {c c' a b s₀ M : ℝ}
    {u v : ℝ → ℝ} (hs₀ : s₀ ∈ Icc a b)
    (hu : IsDampedSecondOrderSolutionOn f c u (Icc a b))
    (hv : IsDampedSecondOrderSolutionOn f c' v (Icc a b))
    (hM : ∀ s ∈ Icc a b, |deriv u s| ≤ M) : ∀ s ∈ Icc a b,
      ‖(v s - u s, deriv v s - deriv u s)‖ ≤ gronwallBound
        ‖(v s₀ - u s₀, deriv v s₀ - deriv u s₀)‖
        (max 1 (|c'| + K)) (|c' - c| * M) |s - s₀| := by
  let γ : ℝ → ℝ × ℝ := fun s ↦ (v s - u s, deriv v s - deriv u s)
  let γ' : ℝ → ℝ × ℝ := fun s ↦
    (deriv v s - deriv u s, (-c' * deriv v s - f (v s)) - (-c * deriv u s - f (u s)))
  have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt γ (γ' s) (Icc a b) s := fun s hs ↦
    (((hv s hs).1.sub (hu s hs).1).hasDerivWithinAt).prodMk
      (((hv s hs).2.sub (hu s hs).2).hasDerivWithinAt)
  have hbound : ∀ s ∈ Icc a b,
      ‖γ' s‖ ≤ max 1 (|c'| + K) * ‖γ s‖ + |c' - c| * M := fun s hs ↦ by
    have hMnn : 0 ≤ M := (abs_nonneg (deriv u s)).trans (hM s hs)
    have hgnn : 0 ≤ ‖γ s‖ := norm_nonneg _
    rw [Prod.norm_def]; apply max_le
    · calc ‖(γ' s).1‖ = ‖deriv v s - deriv u s‖ := rfl
        _ ≤ 1 * ‖γ s‖ := by rw [one_mul]; exact le_max_right _ _
        _ ≤ max 1 (|c'| + K) * ‖γ s‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) hgnn
        _ ≤ max 1 (|c'| + K) * ‖γ s‖ + |c' - c| * M := le_add_of_nonneg_right (by positivity)
    · change |(-c' * deriv v s - f (v s)) - (-c * deriv u s - f (u s))| ≤ _
      rw [show (-c' * deriv v s - f (v s)) - (-c * deriv u s - f (u s)) =
          (-c') * (deriv v s - deriv u s) - (c' - c) * deriv u s - (f (v s) - f (u s)) by ring]
      have htri : |(-c') * (deriv v s - deriv u s) - (c' - c) * deriv u s -
          (f (v s) - f (u s))| ≤ |c'| * |deriv v s - deriv u s| +
          |c' - c| * |deriv u s| + |f (v s) - f (u s)| := by
        calc _ ≤ |(-c') * (deriv v s - deriv u s) - (c' - c) * deriv u s| +
              |f (v s) - f (u s)| := abs_sub _ _
          _ ≤ |(-c') * (deriv v s - deriv u s)| + |(c' - c) * deriv u s| +
              |f (v s) - f (u s)| := add_le_add (abs_sub _ _) le_rfl
          _ = _ := by rw [abs_mul, abs_neg, abs_mul]
      have hfLip : |f (v s) - f (u s)| ≤ (K : ℝ) * |v s - u s| := by
        simpa [Real.dist_eq] using hf.dist_le_mul (v s) (u s)
      calc _ ≤ |c'| * ‖γ s‖ + |c' - c| * M + (K : ℝ) * ‖γ s‖ :=
            htri.trans (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg c'))
              (mul_le_mul_of_nonneg_left (hM s hs) (abs_nonneg (c' - c))))
              (hfLip.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) K.coe_nonneg)))
        _ = (|c'| + K) * ‖γ s‖ + |c' - c| * M := by ring
        _ ≤ max 1 (|c'| + K) * ‖γ s‖ + |c' - c| * M :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hgnn) le_rfl
  exact TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le hs₀ hderiv le_rfl hbound

private lemma gronwallBound_le_of_le_K_le_x {δ K₁ K₂ ε x₁ x₂ : ℝ} (hδ : 0 ≤ δ) (hK₁ : 0 < K₁)
    (hK : K₁ ≤ K₂) (hε : 0 ≤ ε) (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    gronwallBound δ K₁ ε x₁ ≤ gronwallBound δ K₂ ε x₂ := by
  have hK₂ : 0 < K₂ := hK₁.trans_le hK; have hx₂ : 0 ≤ x₂ := hx₁.trans hx
  refine (gronwallBound_mono hδ hε hK₁.le hx).trans ?_
  rw [gronwallBound_of_K_ne_0 hK₁.ne', gronwallBound_of_K_ne_0 hK₂.ne']
  refine add_le_add (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK hx₂)) hδ) ?_
  have hphi : ∀ K : ℝ, 0 < K → (Real.exp (K * x₂) - 1) / K =
      ∫ t in (0 : ℝ)..x₂, Real.exp (K * t) := fun K hKpos ↦ by
    have hder : ∀ t ∈ uIcc (0 : ℝ) x₂,
        HasDerivAt (fun r ↦ Real.exp (K * r) / K) (Real.exp (K * t)) t := fun t _ ↦
      ((((hasDerivAt_id t).const_mul K).exp).div_const K).congr_deriv
        (by simp [mul_comm, mul_div_cancel_left₀ _ hKpos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).intervalIntegrable 0 x₂),
      mul_zero, Real.exp_zero]; ring
  have hrem : (Real.exp (K₁ * x₂) - 1) / K₁ ≤ (Real.exp (K₂ * x₂) - 1) / K₂ := by
    rw [hphi K₁ hK₁, hphi K₂ hK₂]
    exact intervalIntegral.integral_mono_on hx₂
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x₂)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x₂)
      fun t ht ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK ht.1)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hrem hε

/-- **Continuous dependence on compact intervals**: for a globally Lipschitz `f`, if a family of
damped second-order solutions `(uᵢ, cᵢ)` converges to `(u, c)` in initial position, initial
velocity, and damping parameter along a filter `l`, then `uᵢ → u` and `deriv uᵢ → deriv u`
uniformly on every compact interval `[a, b]`. -/
theorem tendstoUniformlyOn_of_isDampedSecondOrderSolution {ι : Type*} {l : Filter ι}
    {f : ℝ → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {c : ℝ} {c_seq : ι → ℝ} {u : ℝ → ℝ} {u_seq : ι → ℝ → ℝ} {s₀ a b : ℝ}
    (hu : IsDampedSecondOrderSolution f c u)
    (hu_seq : ∀ᶠ i in l, IsDampedSecondOrderSolution f (c_seq i) (u_seq i))
    (hc : Tendsto c_seq l (𝓝 c))
    (h0 : Tendsto (fun i ↦ u_seq i s₀) l (𝓝 (u s₀)))
    (h1 : Tendsto (fun i ↦ deriv (u_seq i) s₀) l (𝓝 (deriv u s₀))) :
    TendstoUniformlyOn u_seq u l (Icc a b) ∧
      TendstoUniformlyOn (fun i ↦ deriv (u_seq i)) (deriv u) l (Icc a b) := by
  let A : ℝ := min a s₀; let B : ℝ := max b s₀
  have hAB_sub : Icc a b ⊆ Icc A B := fun s hs ↦
    ⟨(min_le_left a s₀).trans hs.1, hs.2.trans (le_max_left b s₀)⟩
  have hs₀_mem : s₀ ∈ Icc A B := ⟨min_le_right a s₀, le_max_right b s₀⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuous_deriv.continuousOn (s := Icc A B))
  let M : ℝ := max M₀ 0
  have hM : ∀ s ∈ Icc A B, |deriv u s| ≤ M := fun s hs ↦
    (by simpa [Real.norm_eq_abs] using hM₀ s hs : |deriv u s| ≤ M₀).trans (le_max_left M₀ 0)
  let L : ℝ := max 1 (|c| + 1 + K)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ι → ℝ := fun i ↦ ‖(u_seq i s₀ - u s₀, deriv (u_seq i) s₀ - deriv u s₀)‖
  let ε : ι → ℝ := fun i ↦ |c_seq i - c| * M
  have hδ_zero : Tendsto δ l (𝓝 0) := by
    have hpair : Tendsto (fun i ↦ (u_seq i s₀ - u s₀, deriv (u_seq i) s₀ - deriv u s₀))
        l (𝓝 (0, 0)) := by
      simpa only [sub_self] using (h0.sub (tendsto_const_nhds (x := u s₀))).prodMk_nhds
        (h1.sub (tendsto_const_nhds (x := deriv u s₀)))
    simpa [δ] using hpair.norm
  have hε_zero : Tendsto ε l (𝓝 0) := by
    have hcd : Tendsto (fun i ↦ |c_seq i - c|) l (𝓝 |c - c|) := (hc.sub tendsto_const_nhds).abs
    rw [sub_self, abs_zero] at hcd; simpa [ε] using hcd.mul_const M
  let E_bound : ι → ℝ := fun i ↦
    δ i * Real.exp (L * (B - A)) + (ε i / L) * (Real.exp (L * (B - A)) - 1)
  have hE_zero : Tendsto E_bound l (𝓝 0) := by
    simpa [E_bound] using (by simpa using hδ_zero.mul_const (Real.exp (L * (B - A))) :
        Tendsto (fun i ↦ δ i * Real.exp (L * (B - A))) l (𝓝 0)).add
      (by simpa using (hε_zero.div_const L).mul_const (Real.exp (L * (B - A)) - 1) :
        Tendsto (fun i ↦ (ε i / L) * (Real.exp (L * (B - A)) - 1)) l (𝓝 0))
  have hc_bdd : ∀ᶠ i in l, |c_seq i| ≤ |c| + 1 := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds c zero_lt_one)] with i hi
    have hdist : |c_seq i - c| < 1 := by simpa [Real.dist_eq] using hi
    linarith [abs_sub_abs_le_abs_sub (c_seq i) c]
  have hmain : ∀ r > 0, ∀ᶠ i in l, ∀ s ∈ Icc a b,
      ‖(u_seq i s - u s, deriv (u_seq i) s - deriv u s)‖ < r := fun r hr ↦ by
    filter_upwards [hu_seq, hc_bdd, hE_zero.eventually (Iio_mem_nhds hr)] with i hi hci hEi s hs
    have hs_AB : s ∈ Icc A B := hAB_sub hs
    have hgr := dist_pair_le_gronwallBound_of_isDampedSecondOrderSolution hf hs₀_mem
      (hu.on (Icc A B)) (hi.on (Icc A B)) hM s hs_AB
    have hK_le : max 1 (|c_seq i| + K) ≤ L := max_le (le_max_left 1 (|c| + 1 + K))
      ((add_le_add_left hci (K : ℝ)).trans (le_max_right 1 (|c| + 1 + K)))
    have htime : |s - s₀| ≤ B - A := by
      rw [abs_le]; constructor <;> linarith [hs_AB.1, hs_AB.2, hs₀_mem.1, hs₀_mem.2]
    have hgr_mono := gronwallBound_le_of_le_K_le_x (ε := ε i) (norm_nonneg _ : 0 ≤ δ i)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hK_le (by positivity) (abs_nonneg _) htime
    have heqL :=
      congrFun (gronwallBound_of_K_ne_0 (δ := δ i) (ε := ε i) hL_pos.ne') (B - A)
    exact (hgr.trans (hgr_mono.trans_eq heqL)).trans_lt hEi
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformlyOn_iff]
  exact ⟨fun r hr ↦ (hmain r hr).mono fun i hi s hs ↦ by
      rw [dist_comm, Real.dist_eq]; exact lt_of_le_of_lt (le_max_left _ _) (hi s hs),
    fun r hr ↦ (hmain r hr).mono fun i hi s hs ↦ by
      rw [dist_comm, Real.dist_eq]; exact lt_of_le_of_lt (le_max_right _ _) (hi s hs)⟩

end PlanarODE

/-! ### 6. Potential and Mechanical Energy -/

section PotentialAndEnergy

/-- The potential `F(u) = ∫₀ᵘ f(s) ds` associated to a nonlinearity `f : ℝ → ℝ`. -/
def dampedPotential (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, f s
/-- Function-level defining equation for `ODE.dampedPotential`. -/
theorem dampedPotential_def (f : ℝ → ℝ) :
    dampedPotential f = fun u ↦ ∫ s in (0 : ℝ)..u, f s := rfl
@[simp, grind =]
theorem dampedPotential_zero (f : ℝ → ℝ) : dampedPotential f 0 = 0 := by simp [dampedPotential]
/-- For continuous `f : ℝ → ℝ`, `dampedPotential f` is continuous on `ℝ`. -/
theorem continuous_dampedPotential {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (dampedPotential f) :=
  intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) 0

/-- For `f` continuous on `[0, 1]`, `dampedPotential f` is continuous on `[0, 1]`. -/
theorem continuousOn_dampedPotential {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    ContinuousOn (dampedPotential f) (Icc 0 1) := by
  have h1 : ∀ a b : ℝ, a ∈ Icc 0 1 → b ∈ Icc 0 1 → IntervalIntegrable f volume a b :=
    fun a b ha hb ↦ (hf.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro ε hε
  let C : ℝ := max M 0 + 1; have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun y hy hxy ↦ ?_⟩
  have h_sub : dampedPotential f y - dampedPotential f x = ∫ t in x..y, f t := by
    simp only [dampedPotential]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (h1 0 x (left_mem_Icc.mpr zero_le_one) hx) (h1 x y hx hy)]
  have hlip : ‖dampedPotential f y - dampedPotential f x‖ ≤ max M 0 * |y - x| := by
    rw [h_sub]
    simpa [Real.norm_eq_abs, abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
      fun t ht ↦ (hM t (uIcc_subset_Icc hx hy (uIoc_subset_uIcc ht))).trans (le_max_left M 0)
  rw [dist_eq_norm]
  calc ‖dampedPotential f y - dampedPotential f x‖ ≤ max M 0 * |y - x| := hlip
    _ ≤ C * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (by simpa [Real.dist_eq] using hxy) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Fundamental Theorem of Calculus for `dampedPotential f` when `f` is continuous on `ℝ`. -/
theorem hasDerivAt_dampedPotential {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) :
    HasDerivAt (dampedPotential f) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 u)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

/-- Fundamental Theorem of Calculus for `dampedPotential f` at interior points `u ∈ (0, 1)` when
`f` is continuous on `[0, 1]`. -/
theorem hasDerivAt_dampedPotential_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (dampedPotential f) (f u) u :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one)
      ⟨hu.1.le, hu.2.le⟩)).intervalIntegrable)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
    (hf.continuousAt (Icc_mem_nhds hu.1 hu.2))

/-- For a compact-interval bistable nonlinearity `f`, `dampedPotential f` is strictly decreasing
on `[0, η]`. -/
theorem strictAntiOn_dampedPotential {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) :
    StrictAntiOn (dampedPotential f) (Icc 0 η) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 η)
    ((continuousOn_dampedPotential hf.continuousOn).mono
      (Icc_subset_Icc_right hf.eta_lt_one.le)) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_dampedPotential_of_continuousOn hf.continuousOn
    ⟨hu.1, hu.2.trans hf.eta_lt_one⟩).deriv]
  exact hf.neg_of_mem_Ioo_left hu

/-- For a compact-interval bistable nonlinearity `f`, `dampedPotential f` is strictly increasing
on `[η, 1]`. -/
theorem strictMonoOn_dampedPotential {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) :
    StrictMonoOn (dampedPotential f) (Icc η 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc η 1)
    ((continuousOn_dampedPotential hf.continuousOn).mono
      (Icc_subset_Icc_left hf.eta_pos.le)) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_dampedPotential_of_continuousOn hf.continuousOn
    ⟨hf.eta_pos.trans hu.1, hu.2⟩).deriv]
  exact hf.pos_of_mem_Ioo_right hu

/-- For a compact-interval bistable nonlinearity `f`, `dampedPotential f u < 0` on `(0, η]`. -/
theorem dampedPotential_lt_zero {f : ℝ → ℝ} {η : ℝ} (hf : IsCompactIntervalBistable f η)
    {u : ℝ} (hu : u ∈ Ioc 0 η) : dampedPotential f u < 0 := by
  rw [← dampedPotential_zero f]
  exact strictAntiOn_dampedPotential hf (left_mem_Icc.mpr hf.eta_pos.le) ⟨hu.1.le, hu.2⟩ hu.1

/-- The potential `dampedPotential f` attains its unique global minimum on `[0, 1]` at `η`. -/
theorem dampedPotential_min_at_eta {f : ℝ → ℝ} {η : ℝ}
    (hf : IsCompactIntervalBistable f η) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    dampedPotential f η ≤ dampedPotential f u := by
  rcases le_total u η with hle | hge
  · exact (strictAntiOn_dampedPotential hf).antitoneOn ⟨hu.1, hle⟩
      (right_mem_Icc.mpr hf.eta_pos.le) hle
  · exact (strictMonoOn_dampedPotential hf).monotoneOn
      (left_mem_Icc.mpr hf.eta_lt_one.le) ⟨hge, hu.2⟩ hge

/-- Explicit total potential of the Allee cubic: `F(1) = (1 - 2 η) / 12`. -/
theorem dampedPotential_alleeCubic_one (η : ℝ) :
    dampedPotential (alleeCubic η) 1 = (1 - 2 * η) / 12 := integral_alleeCubic η

/-- The mechanical energy `E(u, v) = v² / 2 + ∫₀ᵘ f(s) ds` of the damped second-order ODE
`-u'' - c u' = f(u)`. -/
def dampedMechanicalEnergy (f : ℝ → ℝ) (u v : ℝ) : ℝ := v ^ 2 / 2 + dampedPotential f u

/-- Explicit defining equation for `ODE.dampedMechanicalEnergy`. -/
theorem dampedMechanicalEnergy_def (f : ℝ → ℝ) (u v : ℝ) :
    dampedMechanicalEnergy f u v = v ^ 2 / 2 + dampedPotential f u := rfl
@[simp, grind =]
theorem dampedMechanicalEnergy_zero_zero (f : ℝ → ℝ) : dampedMechanicalEnergy f 0 0 = 0 := by
  simp [dampedMechanicalEnergy]

private lemma hasDerivAt_half_sq_deriv {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : IsDampedSecondOrderSolution f c u) (s : ℝ) :
    HasDerivAt (fun t ↦ (deriv u t) ^ 2 / 2) (deriv u s * (-c * deriv u s - f (u s))) s :=
  (((hu.hasDerivAt_deriv s).pow 2).div_const 2).congr_deriv (by ring)

/-- Energy dissipation derivative along a solution `u` whose values stay in `(0, 1)`, assuming
only `ContinuousOn f (Icc 0 1)`: `d/ds E(u(s), u'(s)) = -c * (u'(s))²`. -/
theorem hasDerivAt_dampedMechanicalEnergy_of_continuousOn {f : ℝ → ℝ} {c : ℝ}
    {u : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hu : IsDampedSecondOrderSolution f c u)
    {s : ℝ} (hs : u s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ dampedMechanicalEnergy f (u t) (deriv u t))
      (-c * (deriv u s) ^ 2) s :=
  ((hasDerivAt_half_sq_deriv hu s).add
    ((hasDerivAt_dampedPotential_of_continuousOn hf hs).comp s (hu.hasDerivAt s))).congr_deriv
      (by ring)

/-- Energy dissipation derivative along any solution `u` for globally continuous `f`:
`d/ds E(u(s), u'(s)) = -c * (u'(s))²`. -/
theorem hasDerivAt_dampedMechanicalEnergy {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsDampedSecondOrderSolution f c u) (s : ℝ) :
    HasDerivAt (fun t ↦ dampedMechanicalEnergy f (u t) (deriv u t))
      (-c * (deriv u s) ^ 2) s :=
  ((hasDerivAt_half_sq_deriv hu s).add
    ((hasDerivAt_dampedPotential hf (u s)).comp s (hu.hasDerivAt s))).congr_deriv (by ring)

private lemma energy_sub_of_hasDerivAt {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hu : IsDampedSecondOrderSolution f c u)
    (hd : ∀ s, HasDerivAt (fun t ↦ dampedMechanicalEnergy f (u t) (deriv u t))
      (-c * (deriv u s) ^ 2) s) (s₁ s₂ : ℝ) :
    dampedMechanicalEnergy f (u s₂) (deriv u s₂) -
        dampedMechanicalEnergy f (u s₁) (deriv u s₁) =
      -c * ∫ s in s₁..s₂, (deriv u s) ^ 2 := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    ((continuous_const.mul (hu.continuous_deriv.pow 2)).intervalIntegrable s₁ s₂)
  rw [← hint, intervalIntegral.integral_const_mul]

/-- Exact integrated energy dissipation identity for `(0, 1)`-valued solutions when
`ContinuousOn f (Icc 0 1)`. -/
theorem dampedMechanicalEnergy_sub_eq_of_continuousOn {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hu : IsDampedSecondOrderSolution f c u)
    (hu_mem : ∀ s, u s ∈ Ioo (0 : ℝ) 1) (s₁ s₂ : ℝ) :
    dampedMechanicalEnergy f (u s₂) (deriv u s₂) -
        dampedMechanicalEnergy f (u s₁) (deriv u s₁) =
      -c * ∫ s in s₁..s₂, (deriv u s) ^ 2 :=
  energy_sub_of_hasDerivAt hu
    (fun s ↦ hasDerivAt_dampedMechanicalEnergy_of_continuousOn hf hu (hu_mem s)) s₁ s₂

/-- Exact integrated energy dissipation identity:
`E(u(s₂), u'(s₂)) - E(u(s₁), u'(s₁)) = -c ∫_{s₁}^{s₂} (u'(s))² ds`. -/
theorem dampedMechanicalEnergy_sub_eq {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsDampedSecondOrderSolution f c u) (s₁ s₂ : ℝ) :
    dampedMechanicalEnergy f (u s₂) (deriv u s₂) -
        dampedMechanicalEnergy f (u s₁) (deriv u s₁) =
      -c * ∫ s in s₁..s₂, (deriv u s) ^ 2 :=
  energy_sub_of_hasDerivAt hu (hasDerivAt_dampedMechanicalEnergy hf hu) s₁ s₂

/-- When `0 ≤ c`, mechanical energy is antitone (nonincreasing) along every solution. -/
theorem antitone_dampedMechanicalEnergy {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hc : 0 ≤ c) (hu : IsDampedSecondOrderSolution f c u) :
    Antitone (fun s ↦ dampedMechanicalEnergy f (u s) (deriv u s)) := fun s₁ s₂ hle ↦ by
  have h := dampedMechanicalEnergy_sub_eq hf hu s₁ s₂
  have hpos : 0 ≤ ∫ s in s₁..s₂, (deriv u s) ^ 2 :=
    intervalIntegral.integral_nonneg hle (fun s _ ↦ sq_nonneg (deriv u s))
  nlinarith

/-- When `0 < c`, mechanical energy decreases strictly on `[s₁, s₂]` whenever `u'` does not
vanish identically on `[s₁, s₂]`. -/
theorem dampedMechanicalEnergy_lt_of_deriv_ne_zero {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hc : 0 < c) (hu : IsDampedSecondOrderSolution f c u)
    {s₁ s₂ s : ℝ} (hlt : s₁ < s₂) (hs : s ∈ Icc s₁ s₂) (hdu : deriv u s ≠ 0) :
    dampedMechanicalEnergy f (u s₂) (deriv u s₂) <
      dampedMechanicalEnergy f (u s₁) (deriv u s₁) := by
  have hsub := dampedMechanicalEnergy_sub_eq hf hu s₁ s₂
  have hpos : 0 < ∫ t in s₁..s₂, (deriv u t) ^ 2 :=
    intervalIntegral.integral_pos hlt (hu.continuous_deriv.pow 2).continuousOn
      (fun t _ ↦ sq_nonneg (deriv u t)) ⟨s, hs, sq_pos_of_ne_zero hdu⟩
  nlinarith

/-- For undamped dynamics (`c = 0`), mechanical energy is conserved along every solution. -/
theorem dampedMechanicalEnergy_eq_const_of_zero {f : ℝ → ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hu : IsDampedSecondOrderSolution f 0 u) (s₁ s₂ : ℝ) :
    dampedMechanicalEnergy f (u s₂) (deriv u s₂) =
      dampedMechanicalEnergy f (u s₁) (deriv u s₁) := by
  have h := dampedMechanicalEnergy_sub_eq hf hu s₁ s₂
  linarith [zero_mul (∫ s in s₁..s₂, (deriv u s) ^ 2)]

private lemma exists_seq_unit_mvt_deriv_tendsto_zero {u : ℝ → ℝ} {L : ℝ} {a : ℕ → ℝ}
    {F : Filter ℝ} (hu : Differentiable ℝ u) (ha : Tendsto a atTop F)
    (ha1 : Tendsto (fun n ↦ a n + 1) atTop F) (hlim : Tendsto u F (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, (∀ n, a n ≤ ξ n ∧ ξ n ≤ a n + 1) ∧
      Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  have hseq : ∀ n : ℕ, ∃ ξ ∈ Ioo (a n) (a n + 1), deriv u ξ = u (a n + 1) - u (a n) :=
    fun n ↦ by
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u (by linarith : a n < a n + 1)
        hu.continuous.continuousOn hu.differentiableOn
      exact ⟨ξ, hξ, by simpa [show a n + 1 - a n = 1 by ring] using hslope⟩
  choose ξ hξ_mem hξ_deriv using hseq
  refine ⟨ξ, fun n ↦ ⟨(hξ_mem n).1.le, (hξ_mem n).2.le⟩, ?_⟩
  simpa using ((hlim.comp ha1).sub (hlim.comp ha)).congr fun n ↦ (hξ_deriv n).symm

private lemma exists_seq_deriv_tendsto_zero_of_atBot {u : ℝ → ℝ} {L : ℝ}
    (hu : Differentiable ℝ u) (hlim : Tendsto u atBot (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atBot ∧ Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  have hneg1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hneg : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1) + 1) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_seq_unit_mvt_deriv_tendsto_zero hu hneg1 hneg hlim
  exact ⟨ξ, tendsto_atBot_mono (fun n ↦ (hξ_mem n).2) hneg, hξ_d⟩

private lemma exists_seq_deriv_tendsto_zero_of_atTop {u : ℝ → ℝ} {L : ℝ}
    (hu : Differentiable ℝ u) (hlim : Tendsto u atTop (𝓝 L)) :
    ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧ Tendsto (fun n ↦ deriv u (ξ n)) atTop (𝓝 0) := by
  have hpos : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpos1 := hpos.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  obtain ⟨ξ, hξ_mem, hξ_d⟩ := exists_seq_unit_mvt_deriv_tendsto_zero hu hpos hpos1 hlim
  exact ⟨ξ, tendsto_atTop_mono (fun n ↦ (hξ_mem n).1) hpos, hξ_d⟩

/-- If `0 ≤ c` and a damped second-order solution `u` converges to `0` as `s → -∞`, then its
mechanical energy is nonpositive everywhere. -/
theorem dampedMechanicalEnergy_nonpos_of_tendsto_zero {f : ℝ → ℝ} {c : ℝ} {u : ℝ → ℝ}
    (hf : Continuous f) (hc : 0 ≤ c) (hu : IsDampedSecondOrderSolution f c u)
    (hlim : Tendsto u atBot (𝓝 0)) (s : ℝ) :
    dampedMechanicalEnergy f (u s) (deriv u s) ≤ 0 := by
  obtain ⟨ξ, hξ_bot, hξ_deriv⟩ := exists_seq_deriv_tendsto_zero_of_atBot hu.differentiable hlim
  have hE_lim : Tendsto (fun n ↦ dampedMechanicalEnergy f (u (ξ n)) (deriv u (ξ n)))
      atTop (𝓝 0) := by
    have hkin := (hξ_deriv.pow 2).div_const 2
    have hpot := ((continuous_dampedPotential hf).continuousAt.tendsto).comp (hlim.comp hξ_bot)
    simpa [dampedMechanicalEnergy] using hkin.add hpot
  exact ge_of_tendsto hE_lim ((hξ_bot.eventually (Iic_mem_atBot s)).mono fun n hn ↦
    antitone_dampedMechanicalEnergy hf hc hu hn)

end PotentialAndEnergy

/-! ### 7. Traveling-Wave Profiles, Speed-Sign Criterion, and Witnesses -/

section TravelingWaves

/-- A **unit-interval traveling wave** `(c, U)` for a nonlinearity `f : ℝ → ℝ` is a global
solution of `-U'' - c U' = f(U)` taking values strictly in `(0, 1)` with boundary limits
`U(-∞) = 0` and `U(+∞) = 1`. -/
def IsUnitIntervalTravelingWave (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) : Prop :=
  IsDampedSecondOrderSolution f c U ∧ (∀ s : ℝ, U s ∈ Ioo (0 : ℝ) 1) ∧
    Tendsto U atBot (𝓝 0) ∧ Tendsto U atTop (𝓝 1)

/-- Explicit defining equation for `ODE.IsUnitIntervalTravelingWave`. -/
theorem isUnitIntervalTravelingWave_def (f : ℝ → ℝ) (c : ℝ) (U : ℝ → ℝ) :
    IsUnitIntervalTravelingWave f c U =
      (IsDampedSecondOrderSolution f c U ∧ (∀ s : ℝ, U s ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto U atBot (𝓝 0) ∧ Tendsto U atTop (𝓝 1)) := rfl

@[simp, grind =]
theorem isUnitIntervalTravelingWave_iff {f : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ} :
    IsUnitIntervalTravelingWave f c U ↔
      IsDampedSecondOrderSolution f c U ∧ (∀ s : ℝ, U s ∈ Ioo (0 : ℝ) 1) ∧
        Tendsto U atBot (𝓝 0) ∧ Tendsto U atTop (𝓝 1) := Iff.rfl

namespace IsUnitIntervalTravelingWave

variable {f g : ℝ → ℝ} {c : ℝ} {U : ℝ → ℝ}

/-- Spatial translation preserves unit-interval traveling waves. -/
theorem translate (hU : IsUnitIntervalTravelingWave f c U) (τ : ℝ) :
    IsUnitIntervalTravelingWave f c (fun s ↦ U (s + τ)) :=
  ⟨hU.1.translate τ, fun s ↦ hU.2.1 (s + τ),
    hU.2.2.1.comp (tendsto_id.atBot_add tendsto_const_nhds),
    hU.2.2.2.comp (tendsto_id.atTop_add tendsto_const_nhds)⟩

/-- Congruence of `IsUnitIntervalTravelingWave` when `f` and `g` agree on `(0, 1)`. -/
theorem congr_of_eqOn (hU : IsUnitIntervalTravelingWave f c U)
    (hfg : EqOn f g (Ioo (0 : ℝ) 1)) : IsUnitIntervalTravelingWave g c U :=
  ⟨hU.1.congr_of_mem hU.2.1 hfg, hU.2.1, hU.2.2.1, hU.2.2.2⟩

private lemma exists_interval_deriv_sq_pos (hU : IsUnitIntervalTravelingWave f c U) :
    ∃ a b : ℝ, a < b ∧ 0 < ∫ s in a..b, (deriv U s) ^ 2 := by
  obtain ⟨s₁, hs₁⟩ :=
    (hU.2.2.1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨s₂, hs₂⟩ :=
    ((hU.2.2.2.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).and
      (Ioi_mem_atTop s₁)).exists
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope U hs₂.2
    hU.1.continuous.continuousOn hU.1.differentiable.differentiableOn
  have hd_ne : deriv U ξ ≠ 0 := by
    rw [hslope]; exact ne_of_gt (div_pos (by linarith [hs₁, hs₂.1]) (sub_pos.mpr hs₂.2))
  exact ⟨s₁, s₂, hs₂.2, intervalIntegral.integral_pos hs₂.2
    (hU.1.continuous_deriv.pow 2).continuousOn (fun t _ ↦ sq_nonneg (deriv U t))
    ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, sq_pos_of_ne_zero hd_ne⟩⟩

private lemma energy_tendsto_endpoints (hf : ContinuousOn f (Icc 0 1))
    (hU : IsUnitIntervalTravelingWave f c U) :
    ∃ (ξ ζ : ℕ → ℝ), Tendsto ξ atTop atBot ∧ Tendsto ζ atTop atTop ∧
      Tendsto (fun n ↦ dampedMechanicalEnergy f (U (ξ n)) (deriv U (ξ n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dampedMechanicalEnergy f (U (ζ n)) (deriv U (ζ n))) atTop
        (𝓝 (dampedPotential f 1)) := by
  obtain ⟨ξ, hξ_bot, hξ_deriv⟩ :=
    exists_seq_deriv_tendsto_zero_of_atBot hU.1.differentiable hU.2.2.1
  obtain ⟨ζ, hζ_top, hζ_deriv⟩ :=
    exists_seq_deriv_tendsto_zero_of_atTop hU.1.differentiable hU.2.2.2
  have hFcont := continuousOn_dampedPotential hf
  refine ⟨ξ, ζ, hξ_bot, hζ_top, ?_, ?_⟩
  · simpa [dampedMechanicalEnergy] using ((hξ_deriv.pow 2).div_const 2).add
      ((hFcont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hU.2.2.1.comp hξ_bot)
          (.of_forall fun n ↦ ⟨(hU.2.1 _).1.le, (hU.2.1 _).2.le⟩)))
  · simpa [dampedMechanicalEnergy] using ((hζ_deriv.pow 2).div_const 2).add
      ((hFcont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hU.2.2.2.comp hζ_top)
          (.of_forall fun n ↦ ⟨(hU.2.1 _).1.le, (hU.2.1 _).2.le⟩)))

private lemma integral_sq_ge_of_mem {u : ℝ → ℝ} (hu : Continuous u) {a b x y : ℝ}
    (hx : x ≤ a) (hy : b ≤ y) : ∫ s in a..b, (u s) ^ 2 ≤ ∫ s in x..y, (u s) ^ 2 := by
  have hc : Continuous (fun s ↦ (u s) ^ 2) := hu.pow 2
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) x a) (hc.intervalIntegrable (μ := volume) a b)).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) x b) (hc.intervalIntegrable (μ := volume) b y)).symm
  have h1 := intervalIntegral.integral_nonneg (μ := volume) hx
    (fun s (_ : s ∈ Icc x a) ↦ sq_nonneg (u s))
  have h2 := intervalIntegral.integral_nonneg (μ := volume) hy
    (fun s (_ : s ∈ Icc b y) ↦ sq_nonneg (u s))
  linarith

private lemma energy_diff_limit_ineq (hf : ContinuousOn f (Icc 0 1))
    (hU : IsUnitIntervalTravelingWave f c U) :
    ∃ a b : ℝ, 0 < ∫ s in a..b, (deriv U s) ^ 2 ∧
      (0 ≤ c → dampedPotential f 1 ≤ -c * ∫ s in a..b, (deriv U s) ^ 2) ∧
      (c ≤ 0 → -c * ∫ s in a..b, (deriv U s) ^ 2 ≤ dampedPotential f 1) := by
  obtain ⟨a, b, _, hIab⟩ := hU.exists_interval_deriv_sq_pos
  obtain ⟨ξ, ζ, hξ_bot, hζ_top, hE_left, hE_right⟩ := hU.energy_tendsto_endpoints hf
  have hdiff_lim : Tendsto (fun n ↦ dampedMechanicalEnergy f (U (ζ n)) (deriv U (ζ n)) -
      dampedMechanicalEnergy f (U (ξ n)) (deriv U (ξ n))) atTop (𝓝 (dampedPotential f 1)) := by
    simpa using hE_right.sub hE_left
  refine ⟨a, b, hIab, fun hc ↦ le_of_tendsto hdiff_lim ?_, fun hc ↦ ge_of_tendsto hdiff_lim ?_⟩ <;>
    filter_upwards [hξ_bot.eventually (Iic_mem_atBot a), hζ_top.eventually (Ici_mem_atTop b)]
      with n hna hnb <;>
    rw [dampedMechanicalEnergy_sub_eq_of_continuousOn hf hU.1 hU.2.1 (ξ n) (ζ n)]
  · exact mul_le_mul_of_nonpos_left
      (integral_sq_ge_of_mem hU.1.continuous_deriv hna hnb) (by linarith)
  · exact mul_le_mul_of_nonneg_left
      (integral_sq_ge_of_mem hU.1.continuous_deriv hna hnb) (by linarith)

/-- Exact sign law linking the speed `c` of a unit-interval traveling wave to `∫₀¹ f(u) du`:
`0 < c` implies `∫₀¹ f < 0`. -/
theorem integral_neg_of_pos_speed (hf : ContinuousOn f (Icc 0 1))
    (hU : IsUnitIntervalTravelingWave f c U) (hc : 0 < c) : ∫ u in (0 : ℝ)..1, f u < 0 := by
  obtain ⟨_, _, hIab, hle, _⟩ := energy_diff_limit_ineq hf hU
  exact lt_of_le_of_lt (hle hc.le) (by nlinarith)

/-- Exact sign law: `c < 0` implies `0 < ∫₀¹ f`. -/
theorem integral_pos_of_neg_speed (hf : ContinuousOn f (Icc 0 1))
    (hU : IsUnitIntervalTravelingWave f c U) (hc : c < 0) : 0 < ∫ u in (0 : ℝ)..1, f u := by
  obtain ⟨_, _, hIab, _, hge⟩ := energy_diff_limit_ineq hf hU
  exact lt_of_lt_of_le (by nlinarith) (hge hc.le)

/-- Exact sign law: `c = 0` implies `∫₀¹ f = 0`. -/
theorem integral_eq_zero_of_zero_speed (hf : ContinuousOn f (Icc 0 1))
    (hU : IsUnitIntervalTravelingWave f 0 U) : ∫ u in (0 : ℝ)..1, f u = 0 := by
  obtain ⟨_, _, _, hle, hge⟩ := energy_diff_limit_ineq hf hU
  have h1 : dampedPotential f 1 ≤ 0 := by simpa using hle le_rfl
  have h2 : 0 ≤ dampedPotential f 1 := by simpa using hge le_rfl
  exact le_antisymm h1 h2

/-- Full equivalence: a traveling wave is invading (`c < 0`) iff `∫₀¹ f > 0`. -/
theorem speed_neg_iff_integral_pos (hf : ContinuousOn f (Icc 0 1))
    (hU : IsUnitIntervalTravelingWave f c U) : c < 0 ↔ 0 < ∫ u in (0 : ℝ)..1, f u := by
  refine ⟨hU.integral_pos_of_neg_speed hf, fun hint ↦ ?_⟩
  rcases lt_trichotomy c 0 with h | rfl | h; · exact h
  · exact absurd (hU.integral_eq_zero_of_zero_speed hf) hint.ne'
  · exact absurd (hU.integral_neg_of_pos_speed hf h) (not_lt.mpr hint.le)

/-- Full equivalence: a traveling wave is extinguishing (`0 < c`) iff `∫₀¹ f < 0`. -/
theorem speed_pos_iff_integral_neg (hf : ContinuousOn f (Icc 0 1))
    (hU : IsUnitIntervalTravelingWave f c U) : 0 < c ↔ ∫ u in (0 : ℝ)..1, f u < 0 := by
  refine ⟨hU.integral_neg_of_pos_speed hf, fun hint ↦ ?_⟩
  rcases lt_trichotomy c 0 with h | rfl | h
  · exact absurd (hU.integral_pos_of_neg_speed hf h) (not_lt.mpr hint.le)
  · exact absurd (hU.integral_eq_zero_of_zero_speed hf) hint.ne
  · exact h

end IsUnitIntervalTravelingWave

/-- **Exact Huxley traveling-wave witness**: for every `η : ℝ`, `huxleyWave` is a unit-interval
traveling wave for `alleeCubic η` with wave speed `c = √2 * (η - 1 / 2)`. -/
theorem isUnitIntervalTravelingWave_huxleyWave (η : ℝ) :
    IsUnitIntervalTravelingWave (alleeCubic η) (Real.sqrt 2 * (η - 1 / 2)) huxleyWave := by
  refine ⟨fun s ↦ ⟨?_, ?_⟩, huxleyWave_mem_Ioo,
    tendsto_huxleyWave_atBot, tendsto_huxleyWave_atTop⟩
  · rw [deriv_huxleyWave]; exact hasDerivAt_huxleyWave s
  · convert hasDerivAt_deriv_huxleyWave s using 1
    rw [deriv_huxleyWave, alleeCubic_apply]
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hsq]; ring

/-! ### Non-Vacuity and Negative Witnesses -/

/-- Positive and negative witnesses for `IsCompactIntervalBistable` and
`IsAlleeBistableNonlinearity` on `ℝ → ℝ`. -/
theorem exists_bistable_witness_and_counterexample :
    (∃ f η, IsCompactIntervalBistable f η ∧ IsAlleeBistableNonlinearity f η) ∧
      (∃ f η, ¬ IsCompactIntervalBistable f η ∧ ¬ IsAlleeBistableNonlinearity f η) ∧
      (∃ f η, f 0 = 0 ∧ f η = 0 ∧ f 1 = 0 ∧ 0 < η ∧ η < 1 ∧
        ¬ IsCompactIntervalBistable f η) := by
  refine ⟨⟨alleeCubic (1 / 2), 1 / 2,
      isCompactIntervalBistable_alleeCubic (by norm_num) (by norm_num),
      isAlleeBistableNonlinearity_alleeCubic (by norm_num) (by norm_num)⟩,
    ⟨fun _ ↦ 0, 1 / 2, ?_, ?_⟩,
    ⟨fun u ↦ -alleeCubic (1 / 2) u, 1 / 2, by simp, by simp, by simp,
      by norm_num, by norm_num, ?_⟩⟩
  · intro h; have := h.deriv_neg_at_zero
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = Function.const ℝ (0 : ℝ) from rfl,
      derivWithin_const] at this
    exact lt_irrefl 0 this
  · intro h; have := h.2.2.2.2.2.2.2.2.2.2.1; rw [deriv_const] at this; exact lt_irrefl 0 this
  · intro h; have hneg := h.deriv_neg_at_zero
    have hh : HasDerivWithinAt (fun u ↦ -alleeCubic (1 / 2) u)
        (-(-3 * (0 : ℝ) ^ 2 + 2 * (1 + 1 / 2) * 0 - 1 / 2)) (Icc 0 1) 0 :=
      ((hasDerivAt_alleeCubic (1 / 2) 0).neg).hasDerivWithinAt
    rw [hh.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))] at hneg
    norm_num at hneg

/-- Positive and negative witnesses for `IsUnitIntervalTravelingWave`. -/
theorem exists_travelingWave_witness_and_counterexamples :
    IsUnitIntervalTravelingWave (alleeCubic (1 / 4)) (Real.sqrt 2 * (1 / 4 - 1 / 2)) huxleyWave ∧
      ¬ IsUnitIntervalTravelingWave (alleeCubic (1 / 4)) 0 (fun _ ↦ 0) ∧
      (∀ U : ℝ → ℝ, ¬ IsUnitIntervalTravelingWave (alleeCubic (1 / 4)) 0 U) ∧
      ¬ IsUnitIntervalTravelingWave (alleeCubic (1 / 2)) 0 (fun s ↦ 1 - huxleyWave s) := by
  refine ⟨isUnitIntervalTravelingWave_huxleyWave (1 / 4), fun h ↦ lt_irrefl 0 (h.2.1 0).1,
    fun U hU ↦ ?_, fun h ↦ ?_⟩
  · have hz := hU.integral_eq_zero_of_zero_speed
      (contDiff_alleeCubic (1 / 4) (n := 1)).continuous.continuousOn
    rw [integral_alleeCubic] at hz; norm_num at hz
  · have hlim : Tendsto (fun s ↦ 1 - huxleyWave s) atBot (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_huxleyWave_atBot
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique h.2.2.1 (by simpa using hlim)
    norm_num at h01

end TravelingWaves

end ODE
