/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Spherical Coordinate Integration by Parts

This module develops the one-dimensional signed-coordinate marginal density on Euclidean unit
spheres (`d ≥ 2`), hemisphere symmetry identities, and dimension-shifting integration by parts from
dimension `d` to dimension `d + 2`.

## Main declarations

* `ProbabilityTheory.map_inner_uniformSphereMeasure_eq_withDensity`,
  `ProbabilityTheory.ae_mem_Ioo_inner_uniformSphereMeasure`,
  `ProbabilityTheory.integrable_inner_uniformSphereMeasure_iff_Ioo`,
  `ProbabilityTheory.integral_inner_uniformSphereMeasure_eq_Ioo`,
  `ProbabilityTheory.integral_inner_uniformSphereMeasure_eq_zero`,
  `ProbabilityTheory.measure_pos_inner_uniformSphereMeasure`,
  `ProbabilityTheory.measureReal_pos_inner_uniformSphereMeasure`: Lebesgue density of signed
  sphere coordinates on `(-1, 1)` and antipodal symmetry.
* `ProbabilityTheory.integrable_mul_inner_uniformSphereMeasure_of_hasDerivAt`,
  `ProbabilityTheory.integral_mul_inner_uniformSphereMeasure_of_hasDerivAt`,
  `ProbabilityTheory.integrable_mul_inner_uniformSphereMeasure_of_contDiffOn`,
  `ProbabilityTheory.integral_mul_inner_uniformSphereMeasure_of_contDiffOn`,
  `ProbabilityTheory.HasLaw.integrable_mul_inner_of_hasDerivAt`,
  `ProbabilityTheory.HasLaw.integral_mul_inner_of_hasDerivAt`,
  `ProbabilityTheory.HasLaw.integral_mul_inner_of_contDiffOn`: dimension-shifting integration by
  parts from dimension `d` to dimension `d + 2`.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Spherical Coordinate Density and Antipodal Symmetry -/

section CoordinateDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma sphereCoordNormConst_pos {d : ℕ} (hd : 2 ≤ d) :
    0 < Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  exact div_pos
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

private lemma two_rpow_mul_beta_self_eq_gamma_div (d : ℕ) :
    (2 : ℝ) ^ ((d : ℝ) - 2) *
      beta (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2) =
      Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  have hexp : (d : ℝ) - 2 = 2 * (((d : ℝ) - 1) / 2) - 1 := by ring
  rw [hexp, ← beta_one_half_left_eq_two_rpow_mul_beta_self (((d : ℝ) - 1) / 2), beta,
    Real.Gamma_one_half_eq]
  have hsum : (1 : ℝ) / 2 + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 := by ring
  rw [hsum]

private lemma affineDensity_betaPDF_eq_indicator {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    TauCeti.Probability.affineDensity (-1) 2
      (betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) x =
      ENNReal.ofReal ((Ioo (-1 : ℝ) 1).indicator (fun y ↦
        (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2))⁻¹ *
          (1 - y ^ 2) ^ (((d : ℝ) - 3) / 2)) x) := by
  let a : ℝ := ((d : ℝ) - 1) / 2
  have ha : 0 < a := by
    dsimp [a]
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  rw [TauCeti.Probability.affineDensity_apply, betaPDF]
  have habs : |(2 : ℝ)|⁻¹ = (2 : ℝ)⁻¹ := by norm_num
  rw [habs, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  have harg : (x - -1) / 2 = (x + 1) / 2 := by ring
  rw [harg]
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · have hy : (x + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [indicator_of_mem hx, betaPDFReal, ite_eq_left ⟨hy.1, hy.2⟩]
    have h1x : 1 - (x + 1) / 2 = (1 - x) / 2 := by ring
    have hprod : ((x + 1) / 2) ^ (a - 1) * ((1 - x) / 2) ^ (a - 1) =
        ((1 - x ^ 2) / 4) ^ (a - 1) := by
      rw [← Real.mul_rpow hy.1.le (by linarith [hx.2])]
      congr 1
      ring
    have hdiv4 : ((1 - x ^ 2) / 4) ^ (a - 1) =
        (1 - x ^ 2) ^ (a - 1) / (2 : ℝ) ^ ((d : ℝ) - 3) := by
      have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      rw [Real.div_rpow h1x2 (by norm_num)]
      congr 1
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h4, ← Real.rpow_mul (by norm_num)]
      congr 1
      dsimp [a]
      ring
    have ha1 : a - 1 = ((d : ℝ) - 3) / 2 := by dsimp [a]; ring
    rw [h1x, mul_assoc (1 / beta a a), hprod, hdiv4, ha1,
      ← two_rpow_mul_beta_self_eq_gamma_div d]
    have hpow2 : (2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 3) = (2 : ℝ) ^ ((d : ℝ) - 2) := by
      calc (2 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 3)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 3) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + ((d : ℝ) - 3)) := (Real.rpow_add two_pos _ _).symm
        _ = (2 : ℝ) ^ ((d : ℝ) - 2) := by congr 1; ring
    have hb_ne : beta a a ≠ 0 := (beta_pos ha ha).ne'
    have h2_ne : (2 : ℝ) ^ ((d : ℝ) - 3) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    dsimp [a] at hb_ne ⊢
    field_simp [hb_ne, h2_ne]
    rw [← hpow2]
    ring
  · have hy : ¬ (0 < (x + 1) / 2 ∧ (x + 1) / 2 < 1) := by
      intro h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_notMem hx, betaPDFReal, ite_eq_right hy, mul_zero]

/-- In dimension `d ≥ 2`, the pushforward of `uniformSphereMeasure E` under inner product with a
unit vector `e` has Lebesgue density `(√π Γ((d - 1)/2) / Γ(d/2))⁻¹ * (1 - x^2)^((d - 3)/2)` on
`Set.Ioo (-1) 1`. -/
theorem map_inner_uniformSphereMeasure_eq_withDensity {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) {e : E} (he : ‖e‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure E).map
      (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ) =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity fun x ↦
        ENNReal.ofReal ((Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) /
          Real.Gamma ((d : ℝ) / 2))⁻¹ * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
  have hd' : 2 ≤ Module.finrank ℝ E := hE ▸ hd
  rw [TauCeti.Probability.map_inner_uniformSphereMeasure hd' e, hE, he]
  have hfun : (fun x : ℝ ↦ (1 : ℝ) * (-1 + 2 * x)) = fun x : ℝ ↦ -1 + 2 * x := by
    ext x; ring
  rw [hfun, betaMeasure,
    TauCeti.Probability.map_affine_withDensity_volume _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hcongr : TauCeti.Probability.affineDensity (-1) 2
      (betaPDF (((d : ℝ) - 1) / 2) (((d : ℝ) - 1) / 2)) =
      (Ioo (-1 : ℝ) 1).indicator fun x ↦
        ENNReal.ofReal ((Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) /
          Real.Gamma ((d : ℝ) / 2))⁻¹ * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    ext x
    rw [affineDensity_betaPDF_eq_indicator hd x]
    by_cases hx : x ∈ Ioo (-1 : ℝ) 1 <;> simp [hx]
  rw [hcongr, withDensity_indicator measurableSet_Ioo]

/-- In dimension at least `2`, the inner product of a uniform sphere point with any unit vector
lies in `Set.Ioo (-1) 1` almost everywhere. -/
theorem ae_mem_Ioo_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) :
    ∀ᵐ (u : sphere (0 : E) 1) ∂TauCeti.Probability.uniformSphereMeasure E,
      ⟪e, (u : E)⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := by
  have hmeas : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ) := by fun_prop
  have hvol : (volume.restrict (Ioo (-1 : ℝ) 1)) (Ioo (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
  have hnull : ((TauCeti.Probability.uniformSphereMeasure E).map
      (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ)) (Ioo (-1 : ℝ) 1)ᶜ = 0 := by
    rw [map_inner_uniformSphereMeasure_eq_withDensity hd rfl he]
    exact withDensity_absolutelyContinuous _ _ hvol
  rw [Measure.map_apply hmeas measurableSet_Ioo.compl] at hnull
  rwa [ae_iff]

/-- Integrability of `u ↦ g ⟪e, u⟫_ℝ` under `uniformSphereMeasure E` (`d ≥ 2`, `‖e‖ = 1`) is
equivalent to Lebesgue integrability of `x ↦ g x * (1 - x ^ 2) ^ ((d - 3) / 2)` on `(-1, 1)`. -/
theorem integrable_inner_uniformSphereMeasure_iff_Ioo {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) {e : E} (he : ‖e‖ = 1) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    Integrable (fun u : sphere (0 : E) 1 ↦ g ⟪e, (u : E)⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E) ↔
      IntegrableOn (fun x ↦ g x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1) volume := by
  let c : ℝ := (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2))⁻¹
  have hc : 0 < c := inv_pos.mpr (sphereCoordNormConst_pos hd)
  let ρ : ℝ → ℝ := fun x ↦ c * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)
  have hρ_meas : Measurable ρ := by unfold ρ; fun_prop
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg hc.le (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)
  have hmap := map_inner_uniformSphereMeasure_eq_withDensity hd hE he
  have hg_map : AEStronglyMeasurable g
      ((TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ)) := by
    rw [hmap]
    exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  change Integrable (g ∘ fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ) _ ↔ _
  rw [← integrable_map_measure hg_map (by fun_prop), hmap,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hρ_meas.aemeasurable hρ_nn]
  simp only [ρ, smul_eq_mul, IntegrableOn]
  have heq : (fun x : ℝ ↦ c * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) * g x) =
      fun x : ℝ ↦ c * (g x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    ext x; ring
  rw [heq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne')]

/-- Explicit Lebesgue integral formula for `u ↦ g ⟪e, u⟫_ℝ` on `sphere (0 : E) 1` (`d ≥ 2`,
`‖e‖ = 1`) over `Set.Ioo (-1) 1`. -/
theorem integral_inner_uniformSphereMeasure_eq_Ioo {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) {e : E} (he : ‖e‖ = 1) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ∫ u : sphere (0 : E) 1, g ⟪e, (u : E)⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E =
      (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2))⁻¹ *
        ∫ x in Ioo (-1 : ℝ) 1, g x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  let c : ℝ := (Real.sqrt Real.pi * Real.Gamma (((d : ℝ) - 1) / 2) / Real.Gamma ((d : ℝ) / 2))⁻¹
  have hc : 0 < c := inv_pos.mpr (sphereCoordNormConst_pos hd)
  let ρ : ℝ → ℝ := fun x ↦ c * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)
  have hρ_meas : Measurable ρ := by unfold ρ; fun_prop
  have hρ_nn : 0 ≤ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg hc.le (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)
  have hmap := map_inner_uniformSphereMeasure_eq_withDensity hd hE he
  have hg_map : AEStronglyMeasurable g
      ((TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ)) := by
    rw [hmap]
    exact hg.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← integral_map (by fun_prop) hg_map, hmap,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hρ_meas.aemeasurable hρ_nn]
  simp only [ρ, smul_eq_mul]
  have heq : (fun x : ℝ ↦ c * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) * g x) =
      fun x : ℝ ↦ c * (g x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) := by
    ext x; ring
  rw [heq, integral_const_mul]

/-- Every linear observable on the unit sphere has mean zero under `uniformSphereMeasure E`. -/
theorem integral_inner_uniformSphereMeasure_eq_zero (e : E) :
    ∫ u : sphere (0 : E) 1, ⟪e, (u : E)⟫_ℝ ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
  rw [integral_inner ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable le_rfl),
    TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right]

/-- By antipodal symmetry and atomlessness of the coordinate marginal (`d ≥ 2`, `‖e‖ = 1`), the
open hemisphere `{u | 0 < ⟪e, u⟫_ℝ}` has measure `ENNReal.ofReal (1 / 2)`. -/
theorem measure_pos_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) :
    TauCeti.Probability.uniformSphereMeasure E
      {u : sphere (0 : E) 1 | 0 < ⟪e, (u : E)⟫_ℝ} = ENNReal.ofReal (1 / 2) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hd)
  let μ := TauCeti.Probability.uniformSphereMeasure E
  let Spos : Set (sphere (0 : E) 1) := {u | 0 < ⟪e, (u : E)⟫_ℝ}
  let Sneg : Set (sphere (0 : E) 1) := {u | ⟪e, (u : E)⟫_ℝ < 0}
  let Szero : Set (sphere (0 : E) 1) := {u | ⟪e, (u : E)⟫_ℝ = 0}
  have hmeas_inner : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ) := by fun_prop
  have hm_pos : MeasurableSet Spos := measurableSet_Ioi.preimage hmeas_inner
  have hm_neg : MeasurableSet Sneg := measurableSet_Iio.preimage hmeas_inner
  have hm_zero : MeasurableSet Szero := (measurableSet_singleton 0).preimage hmeas_inner
  have hsym : μ Sneg = μ Spos := by
    let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
    let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun x hx ↦ by simpa using hx
    have hg : Measurable g := f.continuous.measurable.subtype_map _
    have hmap : μ.map g = μ := f.map_uniformSphereMeasure
    have hpre : g ⁻¹' Spos = Sneg := by
      ext u
      change 0 < ⟪e, - (u : E)⟫_ℝ ↔ ⟪e, (u : E)⟫_ℝ < 0
      rw [inner_neg_right, Left.neg_pos_iff]
    rw [← hpre, ← Measure.map_apply hg hm_pos, hmap]
  have hzero : μ Szero = 0 := by
    change μ ((fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ) ⁻¹' {0}) = 0
    rw [← Measure.map_apply hmeas_inner (measurableSet_singleton 0),
      map_inner_uniformSphereMeasure_eq_withDensity hd rfl he]
    have hvol0 : (volume.restrict (Ioo (-1 : ℝ) 1)) {(0 : ℝ)} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton 0)
    exact withDensity_absolutelyContinuous _ _ hvol0
  have hdisj1 : Disjoint Spos (Sneg ∪ Szero) := by
    rw [Set.disjoint_left]
    intro u hpos hnz
    have hpos' : 0 < ⟪e, (u : E)⟫_ℝ := hpos
    rcases hnz with hneg | hz
    · exact lt_asymm hpos' hneg
    · exact hpos'.ne' hz
  have hdisj2 : Disjoint Sneg Szero := by
    rw [Set.disjoint_left]
    intro u hneg hz
    exact (hneg : ⟪e, (u : E)⟫_ℝ < 0).ne hz
  have huniv : Spos ∪ (Sneg ∪ Szero) = Set.univ := by
    ext u
    simp only [Spos, Sneg, Szero, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_trichotomy ⟪e, (u : E)⟫_ℝ 0 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  have hsum : μ Spos + μ Spos = 1 := by
    have h1 : (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    rw [← huniv, measure_union hdisj1 (MeasurableSet.union hm_neg hm_zero),
      measure_union hdisj2 hm_zero, hsym, hzero, add_zero] at h1
    exact h1.symm
  have htoReal : (μ Spos).toReal = 1 / 2 := by
    have htr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add (measure_ne_top μ Spos) (measure_ne_top μ Spos),
      ENNReal.toReal_one] at htr
    linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ Spos), htoReal]

/-- Real-valued hemisphere mass `(uniformSphereMeasure E).real {u | 0 < ⟪e, u⟫_ℝ} = 1 / 2`. -/
theorem measureReal_pos_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) :
    (TauCeti.Probability.uniformSphereMeasure E).real
      {u : sphere (0 : E) 1 | 0 < ⟪e, (u : E)⟫_ℝ} = 1 / 2 := by
  rw [Measure.real, measure_pos_inner_uniformSphereMeasure hd he,
    ENNReal.toReal_ofReal (by norm_num)]

end CoordinateDensity

/-! ### 2. Dimension-Shifting Integration by Parts -/

section IntegrationByParts

private lemma hasDerivAt_sphereWeight {d : ℕ} (hd : 2 ≤ d) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ -(1 / ((d : ℝ) - 1)) * (1 - y ^ 2) ^ (((d : ℝ) - 1) / 2))
      (x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) x := by
  have hx2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have h2 := h1.rpow_const (p := ((d : ℝ) - 1) / 2) (Or.inl hx2.ne')
  convert h2.const_mul (-(1 / ((d : ℝ) - 1))) using 1
  have hexp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
  rw [hexp]
  field_simp [hd1]

private lemma integrableOn_Ioo_mul_one_sub_sq_rpow {d : ℕ} (hd : 2 ≤ d) :
    IntegrableOn (fun x : ℝ ↦ x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1) volume := by
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  have hbase := TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := ((d : ℝ) - 1) / 2) ha
  have hexp : ((d : ℝ) - 1) / 2 - 1 = ((d : ℝ) - 3) / 2 := by ring
  rw [hexp] at hbase
  refine hbase.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have hnn : 0 ≤ (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) :=
    Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_left hnn hx_abs

private lemma integral_Ioo_mul_one_sub_sq_rpow_of_pos {d : ℕ} (hd : 2 ≤ d) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∫ x in Ioo y 1, x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) =
      (1 / ((d : ℝ) - 1)) * (1 - y ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  have ha : 0 < ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  let W : ℝ → ℝ := fun x ↦ -(1 / ((d : ℝ) - 1)) * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)
  have hW_cont : Continuous W :=
    continuous_const.mul ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ha.le))
  have hW1 : W 1 = 0 := by
    dsimp [W]
    rw [one_pow, sub_self, Real.zero_rpow ha.ne', mul_zero]
  have hint : IntervalIntegrable (fun x : ℝ ↦ x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      volume y 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.2.le]
    exact (integrableOn_Ioo_mul_one_sub_sq_rpow hd).mono_set
      (Ioo_subset_Ioo_left (by linarith [hy.1]))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hy.2
    (fun x hx ↦ hasDerivAt_sphereWeight hd ⟨by linarith [hy.1, hx.1], hx.2⟩) hint
    hW_cont.continuousAt.continuousWithinAt
    hW_cont.continuousAt.continuousWithinAt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.2.le, hftc, hW1,
    zero_sub]
  dsimp [W]
  ring

private lemma integrableOn_Ioo_zero_one_of_hasDerivAt {d : ℕ} (hd : 2 ≤ d) {g g' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt g (g' x) x)
    (hint' : IntegrableOn (fun x ↦ g' x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2))
      (Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn (fun x ↦ g x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Ioo (0 : ℝ) 1) volume := by
  have hg_cont : ContinuousOn g (Ioo (-1 : ℝ) 1) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ g x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((hg_cont.mono (Ioo_subset_Ioo_left (by norm_num))).mul continuousOn_id).mul ?_
    refine ContinuousOn.rpow_const (by fun_prop) fun x hx ↦ Or.inl ?_
    exact (by nlinarith [hx.1, hx.2] : (0 : ℝ) < 1 - x ^ 2).ne'
  have hg'_eq_deriv : ∀ y ∈ Ioo (-1 : ℝ) 1, g' y = deriv g y :=
    fun y hy ↦ (hderiv y hy).deriv.symm
  have hint_sub : ∀ x ∈ Ioo (0 : ℝ) 1, IntervalIntegrable g' volume 0 x := by
    intro x hx
    have hsub : Ioc (0 : ℝ) x ⊆ Ioo (-1 : ℝ) 1 :=
      fun y hy ↦ ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx.2⟩
    have hw_int : IntervalIntegrable
        (fun y : ℝ ↦ g' y * (1 - y ^ 2) ^ (((d : ℝ) - 1) / 2)) volume 0 x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1.le).mpr (hint'.mono_set hsub)
    have hinv_cont : ContinuousOn
        (fun y : ℝ ↦ (1 - y ^ 2) ^ (-(((d : ℝ) - 1) / 2))) (uIcc 0 x) := by
      rw [uIcc_of_le hx.1.le]
      refine ContinuousOn.rpow_const (by fun_prop) fun y hy ↦ Or.inl ?_
      have hy1 : y < 1 := lt_of_le_of_lt hy.2 hx.2
      have hy0 : -1 < y := by linarith [hy.1]
      exact (by nlinarith : (0 : ℝ) < 1 - y ^ 2).ne'
    refine (hw_int.mul_continuousOn hinv_cont).congr ?_
    intro y hy
    rw [uIoc_of_le hx.1.le] at hy
    have hy1 : y < 1 := lt_of_le_of_lt hy.2 hx.2
    have hpos : 0 < 1 - y ^ 2 := by nlinarith [hy.1]
    dsimp only
    rw [mul_assoc, ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
  have habs_bound : ∀ x ∈ Ioo (0 : ℝ) 1,
      |g x| ≤ |g 0| + ∫ y in Ioo (0 : ℝ) x, |deriv g y| := by
    intro x hx
    have hftc : ∫ y in (0 : ℝ)..x, g' y = g x - g 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ (hint_sub x hx)
      intro y hy
      rw [uIcc_of_le hx.1.le] at hy
      exact hderiv y ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hx.2⟩
    have hgx : g x = g 0 + ∫ y in (0 : ℝ)..x, g' y := by linarith
    rw [hgx]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
    calc |∫ y in Ioo (0 : ℝ) x, g' y|
        = ‖∫ y in Ioo (0 : ℝ) x, g' y‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in Ioo (0 : ℝ) x, ‖g' y‖ := norm_integral_le_integral_norm _
      _ = ∫ y in Ioo (0 : ℝ) x, |deriv g y| := by
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        rw [Real.norm_eq_abs, hg'_eq_deriv y ⟨by linarith [hy.1], lt_trans hy.2 hx.2⟩]
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  let w : ℝ → ℝ := fun x ↦ x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)
  have hw_meas : Measurable w := by unfold w; fun_prop
  have hw_int : IntegrableOn w (Ioo (0 : ℝ) 1) volume :=
    (integrableOn_Ioo_mul_one_sub_sq_rpow hd).mono_set (Ioo_subset_Ioo_left (by norm_num))
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let K : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
    if y < x then ENNReal.ofReal |deriv g y| * ENNReal.ofReal (w x) else 0
  have hK_meas : Measurable (Function.uncurry K) := by
    refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
    exact (((measurable_deriv (𝕜 := ℝ) g).norm.ennreal_ofReal).comp measurable_snd).mul
      (hw_meas.ennreal_ofReal.comp measurable_fst)
  have hbound_pt : ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖g x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)‖ₑ ≤
        ENNReal.ofReal (|g 0| * w x) + ∫⁻ y, K x y ∂μ₀ := by
    intro x hx
    have hw_nn : 0 ≤ w x :=
      mul_nonneg hx.1.le (Real.rpow_nonneg (by nlinarith [hx.1, hx.2]) _)
    rw [Real.eNorm_eq_ofReal_abs, show g x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) = g x * w x by
      dsimp [w]; ring, abs_mul, abs_of_nonneg hw_nn]
    have hle : |g x| * w x ≤ |g 0| * w x + (∫ y in Ioo (0 : ℝ) x, |deriv g y|) * w x := by
      nlinarith [habs_bound x hx]
    refine (ENNReal.ofReal_le_ofReal hle).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) hw_nn)
      (mul_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) hw_nn)]
    gcongr
    have hint_abs : IntegrableOn (fun y ↦ |deriv g y|) (Ioo (0 : ℝ) x) volume := by
      have hi : IntegrableOn g' (Ioo (0 : ℝ) x) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.1.le).mp (hint_sub x hx))
      exact IntegrableOn.congr_fun hi.norm (fun y hy ↦ by
        rw [Real.norm_eq_abs, hg'_eq_deriv y ⟨by linarith [hy.1], lt_trans hy.2 hx.2⟩])
        measurableSet_Ioo
    have hm_dg :
        AEMeasurable (fun y ↦ ENNReal.ofReal |deriv g y|) (volume.restrict (Ioo (0 : ℝ) x)) :=
      ((continuous_abs.measurable.comp (measurable_deriv (𝕜 := ℝ) g)).ennreal_ofReal).aemeasurable
    rw [ENNReal.ofReal_mul' hw_nn,
      ofReal_integral_eq_lintegral_ofReal hint_abs (ae_of_all _ fun _ ↦ abs_nonneg _),
      ← lintegral_mul_const'' (ENNReal.ofReal (w x)) hm_dg]
    have hsub : Ioo (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hx.2.le
    rw [← inter_eq_left.mpr hsub, ← Measure.restrict_restrict measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    by_cases hyx : y < x
    · simp [K, hyx, hy.1]
    · simp [K, hyx]
  have hle_lint : ∫⁻ x, ‖g x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)‖ₑ ∂μ₀ ≤
      (∫⁻ x, ENNReal.ofReal (|g 0| * w x) ∂μ₀) + ∫⁻ x, ∫⁻ y, K x y ∂μ₀ ∂μ₀ := by
    rw [← lintegral_add_left (hw_meas.const_mul _).ennreal_ofReal]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hbound_pt x hx
  refine lt_of_le_of_lt hle_lint (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · have h1 := (hw_int.const_mul |g 0|).2
    rw [HasFiniteIntegral] at h1
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h1
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · rw [lintegral_lintegral_swap (μ := μ₀) (ν := μ₀) hK_meas.aemeasurable]
    have dinner : ∀ y ∈ Ioo (0 : ℝ) 1,
        ∫⁻ x, K x y ∂μ₀ =
          ENNReal.ofReal ((1 / ((d : ℝ) - 1)) *
            |g' y * (1 - y ^ 2) ^ (((d : ℝ) - 1) / 2)|) := by
      intro y hy
      have hK_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
          K x y = (Ioo y 1).indicator
            (fun z ↦ ENNReal.ofReal |deriv g y| * ENNReal.ofReal (w z)) x := by
        intro x hx
        by_cases hyx : y < x
        · simp [K, hyx, hx.2]
        · simp [K, hyx]
      rw [setLIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ hK_eq x hx),
        lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo]
      have hinter : Ioo y 1 ∩ Ioo (0 : ℝ) 1 = Ioo y 1 :=
        inter_eq_left.mpr (Ioo_subset_Ioo_left hy.1.le)
      rw [hinter, lintegral_const_mul _ hw_meas.ennreal_ofReal]
      have hw_y : IntegrableOn w (Ioo y 1) volume :=
        hw_int.mono_set (Ioo_subset_Ioo_left hy.1.le)
      have hw_nn_ae : 0 ≤ᵐ[volume.restrict (Ioo y 1)] w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        exact mul_nonneg (lt_trans hy.1 hz.1).le
          (Real.rpow_nonneg (by nlinarith [hy.1, hz.1, hz.2]) _)
      rw [← ofReal_integral_eq_lintegral_ofReal hw_y hw_nn_ae,
        integral_Ioo_mul_one_sub_sq_rpow_of_pos hd hy,
        ← hg'_eq_deriv y ⟨by linarith [hy.1], hy.2⟩,
        ← ENNReal.ofReal_mul (abs_nonneg _)]
      congr 1
      have hpos : 0 ≤ (1 - y ^ 2) ^ (((d : ℝ) - 1) / 2) :=
        Real.rpow_nonneg (by nlinarith [hy.1, hy.2]) _
      rw [abs_mul, abs_of_nonneg hpos]
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioo (fun y hy ↦ dinner y hy)]
    have hint_dom :=
      (hint'.mono_set (Ioo_subset_Ioo_left (by norm_num : (-1 : ℝ) ≤ 0))).norm.const_mul
        (1 / ((d : ℝ) - 1))
    have hfin := hint_dom.2
    rw [HasFiniteIntegral] at hfin
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
    rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

private lemma integrableOn_Ioo_of_hasDerivAt {d : ℕ} (hd : 2 ≤ d) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint' : IntegrableOn (fun x ↦ f' x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2))
      (Ioo (-1 : ℝ) 1) volume) :
    IntegrableOn (fun x ↦ f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Ioo (-1 : ℝ) 1) volume := by
  have hpos : IntegrableOn (fun x ↦ f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Ioo (0 : ℝ) 1) volume :=
    integrableOn_Ioo_zero_one_of_hasDerivAt hd hderiv hint'
  have hderiv_neg : ∀ x ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun y ↦ f (-y)) (-f' (-x)) x := by
    intro x hx
    have hnx : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [Function.comp_def, mul_neg_one] using (hderiv (-x) hnx).comp x (hasDerivAt_neg x)
  have hint'_neg : IntegrableOn
      (fun x ↦ (-f' (-x)) * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2))
      (Ioo (-1 : ℝ) 1) volume := by
    have himg : (Neg.neg '' Ioo (-1 : ℝ) 1) = Ioo (-1 : ℝ) 1 := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      · intro hx; exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg x⟩
    have hcomp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
      (fun x ↦ f' x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2))).mp (himg ▸ hint')
    refine hcomp.neg.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    simp [abs_neg, abs_one, even_two.neg_pow, neg_mul]
  have hneg_pos := integrableOn_Ioo_zero_one_of_hasDerivAt hd hderiv_neg hint'_neg
  have hneg : IntegrableOn (fun x ↦ f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Ioo (-1 : ℝ) 0) volume := by
    have himg : (Neg.neg '' Ioo (0 : ℝ) 1) = Ioo (-1 : ℝ) 0 := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      · intro hx; exact ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, neg_neg x⟩
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
    refine hneg_pos.neg.congr_fun (fun x _ ↦ ?_) measurableSet_Ioo
    simp only [Pi.neg_apply, abs_neg, abs_one, smul_eq_mul, one_mul, even_two.neg_pow]
    ring
  have hpos_Ico : IntegrableOn (fun x ↦ f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Ico (0 : ℝ) 1) volume :=
    hpos.congr_set_ae Ioo_ae_eq_Ico.symm
  have hunion : Ioo (-1 : ℝ) 0 ∪ Ico 0 1 = Ioo (-1 : ℝ) 1 :=
    Ioo_union_Ico_eq_Ioo (by norm_num) zero_le_one
  rw [← hunion]
  exact hneg.union hpos_Ico

private lemma integral_Ioo_mul_eq_div_sub_one_of_hasDerivAt {d : ℕ} (hd : 2 ≤ d) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hlim_top : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[<] 1) (𝓝 0))
    (hlim_bot : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[>] (-1)) (𝓝 0))
    (hint' : IntegrableOn (fun x ↦ f' x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2))
      (Ioo (-1 : ℝ) 1) volume) :
    ∫ x in Ioo (-1 : ℝ) 1, f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) =
      (1 / ((d : ℝ) - 1)) *
        ∫ x in Ioo (-1 : ℝ) 1, f' x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2) := by
  have hint_lhs : IntegrableOn (fun x ↦ f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Ioo (-1 : ℝ) 1) volume :=
    integrableOn_Ioo_of_hasDerivAt hd hderiv hint'
  let H : ℝ → ℝ := fun x ↦ -(1 / ((d : ℝ) - 1)) * (f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2))
  let H' : ℝ → ℝ := fun x ↦
    -(1 / ((d : ℝ) - 1)) * (f' x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) +
      f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2)
  have hH_deriv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt H (H' x) x := by
    intro x hx
    have hW := hasDerivAt_sphereWeight hd hx
    have hmul := (hderiv x hx).mul hW
    convert hmul using 1
    · ext y; dsimp [H]; ring
    · dsimp [H']; ring
  have hH'_int : IntervalIntegrable H' volume (-1) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact (hint'.const_mul _).add hint_lhs
  have hH_bot : Tendsto H (𝓝[>] (-1)) (𝓝 0) := by
    simpa [H] using hlim_bot.const_mul (-(1 / ((d : ℝ) - 1)))
  have hH_top : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    simpa [H] using hlim_top.const_mul (-(1 / ((d : ℝ) - 1)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (by norm_num : (-1 : ℝ) < 1) hH_deriv hH'_int hH_bot hH_top
  rw [sub_zero, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo] at hftc
  have hadd : ∫ x in Ioo (-1 : ℝ) 1, H' x =
      -(1 / ((d : ℝ) - 1)) *
        (∫ x in Ioo (-1 : ℝ) 1, f' x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) +
        ∫ x in Ioo (-1 : ℝ) 1, f x * x * (1 - x ^ 2) ^ (((d : ℝ) - 3) / 2) := by
    dsimp [H']
    rw [integral_add (hint'.const_mul _) hint_lhs, integral_const_mul]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']

/-- **Dimension-shifting integrability**: if `f` has derivative `f'` on `(-1, 1)` and
`w ↦ f' ⟪e', w⟫_ℝ` is integrable on the `(d + 2)`-dimensional unit sphere, then
`u ↦ f ⟪e, u⟫_ℝ * ⟪e, u⟫_ℝ` is integrable on the `d`-dimensional unit sphere (`d ≥ 2`). -/
theorem integrable_mul_inner_uniformSphereMeasure_of_hasDerivAt {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) (hE' : Module.finrank ℝ E' = d + 2)
    {e : E} (he : ‖e‖ = 1) {e' : E'} (he' : ‖e'‖ = 1) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint' : Integrable (fun w : sphere (0 : E') 1 ↦ f' ⟪e', (w : E')⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E')) :
    Integrable (fun u : sphere (0 : E) 1 ↦ f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  have hd' : 2 ≤ d + 2 := by omega
  have hf'_ae : AEStronglyMeasurable f' (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine (measurable_deriv (𝕜 := ℝ) f).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hderiv x hx).deriv
  have hint'_Ioo : IntegrableOn
      (fun x ↦ f' x * (1 - x ^ 2) ^ ((((d + 2 : ℕ) : ℝ) - 3) / 2))
      (Ioo (-1 : ℝ) 1) volume :=
    (integrable_inner_uniformSphereMeasure_iff_Ioo hd' hE' he' hf'_ae).mp hint'
  have hexp : (((d + 2 : ℕ) : ℝ) - 3) / 2 = ((d : ℝ) - 1) / 2 := by push_cast; ring
  rw [hexp] at hint'_Ioo
  have hint_Ioo := integrableOn_Ioo_of_hasDerivAt hd hderiv hint'_Ioo
  have hf_ae : AEStronglyMeasurable (fun x : ℝ ↦ f x * x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ((ContinuousOn.mul (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      continuousOn_id).aestronglyMeasurable measurableSet_Ioo)
  exact (integrable_inner_uniformSphereMeasure_iff_Ioo hd hE he hf_ae).mpr hint_Ioo

/-- **Dimension-shifting integration by parts**: relates
`∫ u, f ⟪e, u⟫_ℝ * ⟪e, u⟫_ℝ ∂uniformSphereMeasure E` in dimension `d ≥ 2` to
`(1 / d) * ∫ w, f' ⟪e', w⟫_ℝ ∂uniformSphereMeasure E'` in dimension `d + 2`. -/
theorem integral_mul_inner_uniformSphereMeasure_of_hasDerivAt {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) (hE' : Module.finrank ℝ E' = d + 2)
    {e : E} (he : ‖e‖ = 1) {e' : E'} (he' : ‖e'‖ = 1) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hlim_top : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[<] 1) (𝓝 0))
    (hlim_bot : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[>] (-1)) (𝓝 0))
    (hint' : Integrable (fun w : sphere (0 : E') 1 ↦ f' ⟪e', (w : E')⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E')) :
    ∫ u : sphere (0 : E) 1, f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure E =
      (1 / (d : ℝ)) * ∫ w : sphere (0 : E') 1, f' ⟪e', (w : E')⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E' := by
  have hd' : 2 ≤ d + 2 := by omega
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hf'_ae : AEStronglyMeasurable f' (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine (measurable_deriv (𝕜 := ℝ) f).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hderiv x hx).deriv
  have hf_ae : AEStronglyMeasurable (fun x : ℝ ↦ f x * x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    ((ContinuousOn.mul (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      continuousOn_id).aestronglyMeasurable measurableSet_Ioo)
  have hint'_Ioo : IntegrableOn
      (fun x ↦ f' x * (1 - x ^ 2) ^ ((((d + 2 : ℕ) : ℝ) - 3) / 2))
      (Ioo (-1 : ℝ) 1) volume :=
    (integrable_inner_uniformSphereMeasure_iff_Ioo hd' hE' he' hf'_ae).mp hint'
  have hexp3 : (((d + 2 : ℕ) : ℝ) - 3) / 2 = ((d : ℝ) - 1) / 2 := by push_cast; ring
  rw [hexp3] at hint'_Ioo
  rw [integral_inner_uniformSphereMeasure_eq_Ioo hd hE he hf_ae,
    integral_inner_uniformSphereMeasure_eq_Ioo hd' hE' he' hf'_ae,
    hexp3, integral_Ioo_mul_eq_div_sub_one_of_hasDerivAt hd hderiv hlim_top hlim_bot hint'_Ioo]
  have h1 : (((d + 2 : ℕ) : ℝ) - 1) / 2 = ((d : ℝ) - 1) / 2 + 1 := by push_cast; ring
  have h2 : ((d + 2 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 := by push_cast; ring
  have hg1_pos : 0 < ((d : ℝ) - 1) / 2 := by linarith
  have hg2_pos : 0 < (d : ℝ) / 2 := by linarith
  rw [h1, h2, Real.Gamma_add_one hg1_pos.ne', Real.Gamma_add_one hg2_pos.ne']
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hg1_ne : Real.Gamma (((d : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hg1_pos).ne'
  have hg2_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hg2_pos).ne'
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := by linarith
  field_simp [hpi_ne, hg1_ne, hg2_ne, hd1_ne, hd_ne]

/-- Integrability of `u ↦ f ⟪e, u⟫_ℝ * ⟪e, u⟫_ℝ` for `C^1` functions on `[-1, 1]`. -/
theorem integrable_mul_inner_uniformSphereMeasure_of_contDiffOn (hd : 2 ≤ Module.finrank ℝ E)
    {e : E} (he : ‖e‖ = 1) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-1 : ℝ) 1)) :
    Integrable (fun u : sphere (0 : E) 1 ↦ f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hmeas_inner : Measurable (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ) := by fun_prop
  have hIoo_ae : ∀ᵐ (u : sphere (0 : E) 1) ∂TauCeti.Probability.uniformSphereMeasure E,
      ⟪e, (u : E)⟫_ℝ ∈ Ioo (-1 : ℝ) 1 :=
    ae_mem_Ioo_inner_uniformSphereMeasure hd he
  have hcont_ext : ContinuousOn
      (fun x : ℝ ↦ (Ioo (-1 : ℝ) 1).indicator (fun y ↦ f y * y) x) (Ioo (-1 : ℝ) 1) := by
    refine ContinuousOn.congr (f := fun y : ℝ ↦ f y * y)
      ((hf.continuousOn.mono Ioo_subset_Icc_self).mul continuousOn_id) ?_
    intro x hx
    exact indicator_of_mem hx (fun y ↦ f y * y)
  have hf_meas_Ioo : AEStronglyMeasurable
      (fun x : ℝ ↦ (Ioo (-1 : ℝ) 1).indicator (fun y ↦ f y * y) x)
      (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    hcont_ext.aestronglyMeasurable measurableSet_Ioo
  have hmap := map_inner_uniformSphereMeasure_eq_withDensity hd rfl he
  have hf_map : AEStronglyMeasurable
      (fun x : ℝ ↦ (Ioo (-1 : ℝ) 1).indicator (fun y ↦ f y * y) x)
      ((TauCeti.Probability.uniformSphereMeasure E).map
        (fun u : sphere (0 : E) 1 ↦ ⟪e, (u : E)⟫_ℝ)) := by
    rw [hmap]
    exact hf_meas_Ioo.mono_ac (withDensity_absolutelyContinuous _ _)
  have hmeas_comp : AEStronglyMeasurable
      (fun u : sphere (0 : E) 1 ↦ f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E) := by
    refine (hf_map.comp_measurable hmeas_inner).congr ?_
    filter_upwards [hIoo_ae] with u hu
    exact indicator_of_mem hu (fun y ↦ f y * y)
  refine Integrable.of_bound hmeas_comp C ?_
  filter_upwards [hIoo_ae] with u hu
  rw [norm_mul, Real.norm_eq_abs (⟪e, (u : E)⟫_ℝ)]
  exact (mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨hu.1.le, hu.2.le⟩)).trans
    (hC _ ⟨hu.1.le, hu.2.le⟩)

/-- **Smooth dimension-shifting integration by parts**: for `f` `C^1` on `[-1, 1]`,
`∫ u, f ⟪e, u⟫_ℝ * ⟪e, u⟫_ℝ ∂μ_E = (1 / d) * ∫ w, deriv f ⟪e', w⟫_ℝ ∂μ_{E'}`. -/
theorem integral_mul_inner_uniformSphereMeasure_of_contDiffOn {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) (hE' : Module.finrank ℝ E' = d + 2)
    {e : E} (he : ‖e‖ = 1) {e' : E'} (he' : ‖e'‖ = 1) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc (-1 : ℝ) 1)) :
    ∫ u : sphere (0 : E) 1, f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ
      ∂TauCeti.Probability.uniformSphereMeasure E =
      (1 / (d : ℝ)) * ∫ w : sphere (0 : E') 1, deriv f ⟪e', (w : E')⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E' := by
  have hd_cast : (2 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
  have ha : 0 < ((d : ℝ) - 1) / 2 := by linarith
  have hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (deriv f x) x := fun x hx ↦
    ((hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)).differentiableAt one_ne_zero).hasDerivAt
  have hrpow_cont : Continuous (fun x : ℝ ↦ (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr ha.le
  have hlim_top : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[<] 1) (𝓝 0) := by
    have hf1 : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := by
      refine (hf.continuousOn 1 (right_mem_Icc.mpr (by norm_num))).tendsto.mono_left ?_
      rw [nhdsWithin_le_iff]
      exact Icc_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)
    have hr1 : Tendsto (fun x : ℝ ↦ (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[<] 1) (𝓝 0) := by
      have hz : (1 - (1 : ℝ) ^ 2) ^ (((d : ℝ) - 1) / 2) = 0 := by
        rw [one_pow, sub_self, Real.zero_rpow ha.ne']
      exact hz ▸ hrpow_cont.continuousAt.continuousWithinAt
    simpa using hf1.mul hr1
  have hlim_bot :
      Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[>] (-1)) (𝓝 0) := by
    have hf1 : Tendsto f (𝓝[>] (-1)) (𝓝 (f (-1))) := by
      refine (hf.continuousOn (-1) (left_mem_Icc.mpr (by norm_num))).tendsto.mono_left ?_
      rw [nhdsWithin_le_iff]
      exact Icc_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)
    have hr1 : Tendsto (fun x : ℝ ↦ (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[>] (-1)) (𝓝 0) := by
      have hz : (1 - (-1 : ℝ) ^ 2) ^ (((d : ℝ) - 1) / 2) = 0 := by
        rw [even_two.neg_pow, one_pow, sub_self, Real.zero_rpow ha.ne']
      exact hz ▸ hrpow_cont.continuousAt.continuousWithinAt
    simpa using hf1.mul hr1
  have hint' : Integrable (fun w : sphere (0 : E') 1 ↦ deriv f ⟪e', (w : E')⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E') := by
    have hcdw : ContinuousOn (derivWithin f (Icc (-1 : ℝ) 1)) (Icc (-1 : ℝ) 1) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcdw
    have hm : Measurable (fun w : sphere (0 : E') 1 ↦ deriv f ⟪e', (w : E')⟫_ℝ) :=
      (measurable_deriv (𝕜 := ℝ) f).comp (by fun_prop)
    have hd'_ge : 2 ≤ Module.finrank ℝ E' := by omega
    refine Integrable.of_bound hm.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_Ioo_inner_uniformSphereMeasure hd'_ge he'] with w hw
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hw.1 hw.2)]
    exact hC _ ⟨hw.1.le, hw.2.le⟩
  exact integral_mul_inner_uniformSphereMeasure_of_hasDerivAt hd hE hE' he he'
    hderiv hlim_top hlim_bot hint'

section HasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → sphere (0 : E) 1}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {ξ' : Ω' → sphere (0 : E') 1}

/-- Random-variable (`HasLaw`) form of dimension-shifting coordinate integrability. -/
theorem HasLaw.integrable_mul_inner_of_hasDerivAt {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) (hE' : Module.finrank ℝ E' = d + 2)
    {e : E} (he : ‖e‖ = 1) {e' : E'} (he' : ‖e'‖ = 1)
    (hξ : HasLaw ξ (TauCeti.Probability.uniformSphereMeasure E) P)
    (hξ' : HasLaw ξ' (TauCeti.Probability.uniformSphereMeasure E') P')
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hint' : Integrable (fun ω' ↦ f' ⟪e', (ξ' ω' : E')⟫_ℝ) P') :
    Integrable (fun ω ↦ f ⟪e, (ξ ω : E)⟫_ℝ * ⟪e, (ξ ω : E)⟫_ℝ) P := by
  have hd'_ge : 2 ≤ Module.finrank ℝ E' := by omega
  have hae_E' : ∀ᵐ (w : sphere (0 : E') 1) ∂P'.map ξ', ⟪e', (w : E')⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := by
    rw [hξ'.map_eq]
    exact ae_mem_Ioo_inner_uniformSphereMeasure hd'_ge he'
  have hae_P' : ∀ᵐ ω' ∂P', ⟪e', (ξ' ω' : E')⟫_ℝ ∈ Ioo (-1 : ℝ) 1 :=
    ae_of_ae_map hξ'.aemeasurable hae_E'
  have hint'_deriv_P' : Integrable (fun ω' ↦ deriv f ⟪e', (ξ' ω' : E')⟫_ℝ) P' := by
    refine hint'.congr ?_
    filter_upwards [hae_P'] with ω' hω'
    exact (hderiv _ hω').deriv.symm
  have hm_deriv : Measurable (fun w : sphere (0 : E') 1 ↦ deriv f ⟪e', (w : E')⟫_ℝ) :=
    (measurable_deriv (𝕜 := ℝ) f).comp (by fun_prop)
  have hint'_deriv_E' : Integrable (fun w : sphere (0 : E') 1 ↦ deriv f ⟪e', (w : E')⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E') := by
    rw [← hξ'.map_eq]
    exact (integrable_map_measure hm_deriv.aestronglyMeasurable hξ'.aemeasurable).mpr hint'_deriv_P'
  have hint'_E' : Integrable (fun w : sphere (0 : E') 1 ↦ f' ⟪e', (w : E')⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E') := by
    refine hint'_deriv_E'.congr ?_
    filter_upwards [ae_mem_Ioo_inner_uniformSphereMeasure hd'_ge he'] with w hw
    exact (hderiv _ hw).deriv
  have hint_E := integrable_mul_inner_uniformSphereMeasure_of_hasDerivAt hd hE hE' he he'
    hderiv hint'_E'
  rw [← hξ.map_eq] at hint_E
  change Integrable ((fun u : sphere (0 : E) 1 ↦ f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ) ∘ ξ) P
  exact hint_E.comp_aemeasurable hξ.aemeasurable

/-- Random-variable (`HasLaw`) form of dimension-shifting integration by parts. -/
theorem HasLaw.integral_mul_inner_of_hasDerivAt {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) (hE' : Module.finrank ℝ E' = d + 2)
    {e : E} (he : ‖e‖ = 1) {e' : E'} (he' : ‖e'‖ = 1)
    (hξ : HasLaw ξ (TauCeti.Probability.uniformSphereMeasure E) P)
    (hξ' : HasLaw ξ' (TauCeti.Probability.uniformSphereMeasure E') P')
    {f f' : ℝ → ℝ} (hderiv : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (f' x) x)
    (hlim_top : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[<] 1) (𝓝 0))
    (hlim_bot : Tendsto (fun x ↦ f x * (1 - x ^ 2) ^ (((d : ℝ) - 1) / 2)) (𝓝[>] (-1)) (𝓝 0))
    (hint' : Integrable (fun ω' ↦ f' ⟪e', (ξ' ω' : E')⟫_ℝ) P') :
    ∫ ω, f ⟪e, (ξ ω : E)⟫_ℝ * ⟪e, (ξ ω : E)⟫_ℝ ∂P =
      (1 / (d : ℝ)) * ∫ ω', f' ⟪e', (ξ' ω' : E')⟫_ℝ ∂P' := by
  have hd'_ge : 2 ≤ Module.finrank ℝ E' := by omega
  have hae_E' : ∀ᵐ (w : sphere (0 : E') 1) ∂P'.map ξ', ⟪e', (w : E')⟫_ℝ ∈ Ioo (-1 : ℝ) 1 := by
    rw [hξ'.map_eq]
    exact ae_mem_Ioo_inner_uniformSphereMeasure hd'_ge he'
  have hae_P' : ∀ᵐ ω' ∂P', ⟪e', (ξ' ω' : E')⟫_ℝ ∈ Ioo (-1 : ℝ) 1 :=
    ae_of_ae_map hξ'.aemeasurable hae_E'
  have hint'_deriv_P' : Integrable (fun ω' ↦ deriv f ⟪e', (ξ' ω' : E')⟫_ℝ) P' := by
    refine hint'.congr ?_
    filter_upwards [hae_P'] with ω' hω'
    exact (hderiv _ hω').deriv.symm
  have hm_deriv : Measurable (fun w : sphere (0 : E') 1 ↦ deriv f ⟪e', (w : E')⟫_ℝ) :=
    (measurable_deriv (𝕜 := ℝ) f).comp (by fun_prop)
  have hint'_deriv_E' : Integrable (fun w : sphere (0 : E') 1 ↦ deriv f ⟪e', (w : E')⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E') := by
    rw [← hξ'.map_eq]
    exact (integrable_map_measure hm_deriv.aestronglyMeasurable hξ'.aemeasurable).mpr hint'_deriv_P'
  have hint'_E' : Integrable (fun w : sphere (0 : E') 1 ↦ f' ⟪e', (w : E')⟫_ℝ)
      (TauCeti.Probability.uniformSphereMeasure E') := by
    refine hint'_deriv_E'.congr ?_
    filter_upwards [ae_mem_Ioo_inner_uniformSphereMeasure hd'_ge he'] with w hw
    exact (hderiv _ hw).deriv
  have hint_E := integrable_mul_inner_uniformSphereMeasure_of_hasDerivAt hd hE hE' he he'
    hderiv hint'_E'
  have hLHS : ∫ ω, f ⟪e, (ξ ω : E)⟫_ℝ * ⟪e, (ξ ω : E)⟫_ℝ ∂P =
      ∫ u : sphere (0 : E) 1, f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hsm : AEStronglyMeasurable
        (fun u : sphere (0 : E) 1 ↦ f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ) (P.map ξ) := by
      rw [hξ.map_eq]
      exact hint_E.aestronglyMeasurable
    rw [← hξ.map_eq, integral_map hξ.aemeasurable hsm]
  have hRHS : ∫ ω', f' ⟪e', (ξ' ω' : E')⟫_ℝ ∂P' =
      ∫ w : sphere (0 : E') 1, f' ⟪e', (w : E')⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E' := by
    have hc1 : ∫ ω', f' ⟪e', (ξ' ω' : E')⟫_ℝ ∂P' =
        ∫ ω', deriv f ⟪e', (ξ' ω' : E')⟫_ℝ ∂P' := by
      refine integral_congr_ae ?_
      filter_upwards [hae_P'] with ω' hω'
      exact (hderiv _ hω').deriv.symm
    have hc2 : ∫ w : sphere (0 : E') 1, deriv f ⟪e', (w : E')⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E' =
        ∫ w : sphere (0 : E') 1, f' ⟪e', (w : E')⟫_ℝ
          ∂TauCeti.Probability.uniformSphereMeasure E' := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_inner_uniformSphereMeasure hd'_ge he'] with w hw
      exact (hderiv _ hw).deriv
    rw [hc1, ← hc2, ← hξ'.map_eq, integral_map hξ'.aemeasurable hm_deriv.aestronglyMeasurable]
  rw [hLHS, hRHS]
  exact integral_mul_inner_uniformSphereMeasure_of_hasDerivAt hd hE hE' he he'
    hderiv hlim_top hlim_bot hint'_E'

/-- Smooth `C^1` random-variable (`HasLaw`) corollary of dimension-shifting integration by parts. -/
theorem HasLaw.integral_mul_inner_of_contDiffOn {d : ℕ} (hd : 2 ≤ d)
    (hE : Module.finrank ℝ E = d) (hE' : Module.finrank ℝ E' = d + 2)
    {e : E} (he : ‖e‖ = 1) {e' : E'} (he' : ‖e'‖ = 1)
    (hξ : HasLaw ξ (TauCeti.Probability.uniformSphereMeasure E) P)
    (hξ' : HasLaw ξ' (TauCeti.Probability.uniformSphereMeasure E') P')
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-1 : ℝ) 1)) :
    ∫ ω, f ⟪e, (ξ ω : E)⟫_ℝ * ⟪e, (ξ ω : E)⟫_ℝ ∂P =
      (1 / (d : ℝ)) * ∫ ω', deriv f ⟪e', (ξ' ω' : E')⟫_ℝ ∂P' := by
  have hd_ge : 2 ≤ Module.finrank ℝ E := hE ▸ hd
  have hint_E := integrable_mul_inner_uniformSphereMeasure_of_contDiffOn hd_ge he hf
  have hLHS : ∫ ω, f ⟪e, (ξ ω : E)⟫_ℝ * ⟪e, (ξ ω : E)⟫_ℝ ∂P =
      ∫ u : sphere (0 : E) 1, f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E := by
    have hsm : AEStronglyMeasurable
        (fun u : sphere (0 : E) 1 ↦ f ⟪e, (u : E)⟫_ℝ * ⟪e, (u : E)⟫_ℝ) (P.map ξ) := by
      rw [hξ.map_eq]
      exact hint_E.aestronglyMeasurable
    rw [← hξ.map_eq, integral_map hξ.aemeasurable hsm]
  have hm_deriv : Measurable (fun w : sphere (0 : E') 1 ↦ deriv f ⟪e', (w : E')⟫_ℝ) :=
    (measurable_deriv (𝕜 := ℝ) f).comp (by fun_prop)
  have hRHS : ∫ ω', deriv f ⟪e', (ξ' ω' : E')⟫_ℝ ∂P' =
      ∫ w : sphere (0 : E') 1, deriv f ⟪e', (w : E')⟫_ℝ
        ∂TauCeti.Probability.uniformSphereMeasure E' := by
    rw [← hξ'.map_eq, integral_map hξ'.aemeasurable hm_deriv.aestronglyMeasurable]
  rw [hLHS, hRHS]
  exact integral_mul_inner_uniformSphereMeasure_of_contDiffOn hd hE hE' he he' hf

end HasLaw

end IntegrationByParts

end ProbabilityTheory
