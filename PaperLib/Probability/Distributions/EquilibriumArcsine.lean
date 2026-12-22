/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Probability.Distributions.Arcsine.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Moments.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Moments.Values

/-!
# Equilibrium Arcsine Measure and Monotone-Polynomial Weak Convergence

The equilibrium (Chebyshev) arcsine distribution on `[-1, 1]` normalizes Mathlib's Chebyshev `T`
orthogonality measure `Polynomial.Chebyshev.measureT` by its total mass `π`. Its Lebesgue density
on `(-1, 1)` is `x ↦ (π * √(1 - x ^ 2))⁻¹`, and it is the affine pushforward of
`TauCeti.Probability.arcsineMeasure` on `[0, 1]` under `t ↦ 2 * t - 1`.

This module develops three reusable components:
1. **Equilibrium arcsine density, probability measure, and affine bridge**: density bounds,
   `IsProbabilityMeasure` on `ℝ` and on `Set.Icc (-1 : ℝ) 1`, weighted Lebesgue presentation,
   interval- and cosine-integral transfers, polynomial integrability, and the affine pushforward
   from `TauCeti.Probability.arcsineMeasure`.
2. **Exact Wallis and trigonometric moments**: even moments `(2 * k).choose k / 2 ^ (2 * k)`, odd
   moments `0`, interval-integral parity formula, half-period Wallis cosine integral on
   `[0, π / 2]`, shifted moments `∫ (1 + x) ^ k = (2 * k).choose k / 2 ^ k`, and `k = 0, 1, 2`
   witnesses.
3. **Monotone-polynomial Stone–Weierstrass weak convergence on `[r, s]`**: density of
   `Algebra.adjoin ℝ {polyContMapIcc Q r s}` in `C(Set.Icc r s, ℝ)` whenever `Q` is injective on
   `[r, s]` (e.g. strictly monotone or antitone), submodule span by powers of `Q`, weak convergence
   of finite and probability measures on compact spaces, `Set.Icc r s`, and `ℝ` from `Q`-moment
   convergence (with automatic total-mass control from `k = 0`), and a sharpness witness
   (`Q = X ^ 2` on `[-1, 1]`).

## Main declarations

- `ProbabilityTheory.equilibriumArcsineDensity`, `ProbabilityTheory.equilibriumArcsineMeasure`,
  `ProbabilityTheory.equilibriumArcsineProbMeasure`,
  `ProbabilityTheory.equilibriumArcsineMeasureIcc`,
  `ProbabilityTheory.equilibriumArcsineProbMeasureIcc`
- `ProbabilityTheory.equilibriumArcsineMeasure_eq_withDensity`,
  `ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_inv_pi_mul`,
  `ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_intervalIntegral`,
  `ProbabilityTheory.integral_equilibriumArcsineMeasure_eq_integral_cos`,
  `ProbabilityTheory.equilibriumArcsineMeasure_eq_map_arcsineMeasure`
- `ProbabilityTheory.integral_cos_pow_two_mul_pi`,
  `ProbabilityTheory.integral_cos_pow_two_mul_half_pi`,
  `ProbabilityTheory.integral_pow_two_mul_equilibriumArcsineMeasure`,
  `ProbabilityTheory.integral_pow_two_mul_add_one_equilibriumArcsineMeasure`,
  `ProbabilityTheory.integral_pow_equilibriumArcsineMeasure_intervalIntegral`,
  `ProbabilityTheory.integral_one_add_pow_equilibriumArcsineMeasure`
- `ProbabilityTheory.polyContMapIcc`, `ProbabilityTheory.polyPowerSubalgebraIcc`,
  `ProbabilityTheory.polyPowerSubalgebraIcc_separatesPoints`,
  `ProbabilityTheory.topologicalClosure_polyPowerSubalgebraIcc_eq_top`,
  `ProbabilityTheory.mem_polyPowerSubalgebraIcc_eq_span`
- `ProbabilityTheory.tendsto_integral_of_tendsto_integral_pow_compact`,
  `ProbabilityTheory.tendsto_integral_continuousMap_of_tendsto_integral_poly_pow_Icc`,
  `ProbabilityTheory.tendsto_integral_of_tendsto_integral_poly_pow_Icc`,
  `ProbabilityTheory.tendsto_integral_bcf_of_tendsto_integral_poly_pow_Icc`,
  `ProbabilityTheory.tendsto_finiteMeasure_of_tendsto_integral_poly_pow_Icc`,
  `ProbabilityTheory.tendsto_probabilityMeasure_of_tendsto_integral_poly_pow_Icc`,
  `ProbabilityTheory.tendsto_finiteMeasureIcc_of_tendsto_integral_poly_pow`,
  `ProbabilityTheory.tendsto_probabilityMeasureIcc_of_tendsto_integral_poly_pow`,
  `ProbabilityTheory.exists_not_injOn_same_poly_moments_not_tendsto`
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped BigOperators ENNReal NNReal Polynomial Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Private `comap` / `map` bridge for measures supported on `Set.Icc r s` -/

private lemma map_comap_val_of_compl_Icc_eq_zero {r s : ℝ} {ν : Measure ℝ}
    (hν : ν (Set.Icc r s)ᶜ = 0) :
    (Measure.comap (Subtype.val : Set.Icc r s → ℝ) ν).map Subtype.val = ν := by
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_Icc (a := r) (b := s))
  ext t ht
  rw [Measure.map_apply hemb.measurable ht,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun u hu ↦ hemb.measurableSet_image.mpr hu) _ (hemb.measurable ht),
    Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have hzero : ν (t \ Set.Icc r s) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl t (Set.Icc r s)) hν
  have hdisj : Disjoint (t ∩ Set.Icc r s) (t \ Set.Icc r s) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.2
  rw [← add_zero (ν (t ∩ Set.Icc r s)), ← hzero,
    ← measure_union hdisj (ht.diff measurableSet_Icc), Set.inter_union_sdiff]

private lemma integral_comap_val_of_compl_Icc_eq_zero {r s : ℝ} {ν : Measure ℝ}
    (hν : ν (Set.Icc r s)ᶜ = 0) (f : ℝ → ℝ) :
    ∫ x : Set.Icc r s, f x.val ∂(Measure.comap (Subtype.val : Set.Icc r s → ℝ) ν) =
      ∫ x, f x ∂ν := by
  have hemb := MeasurableEmbedding.subtypeVal (measurableSet_Icc (a := r) (b := s))
  conv_rhs => rw [← map_comap_val_of_compl_Icc_eq_zero hν]
  exact (hemb.integral_map f).symm

private lemma isFiniteMeasure_comap_val {r s : ℝ} (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (Measure.comap (Subtype.val : Set.Icc r s → ℝ) ν) where
  measure_univ_lt_top := by
    have hemb := MeasurableEmbedding.subtypeVal (measurableSet_Icc (a := r) (b := s))
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun u hu ↦ hemb.measurableSet_image.mpr hu) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe]
    exact measure_lt_top ν (Set.Icc r s)

/-! ### Equilibrium arcsine density and measure on `[-1, 1]` -/

/-- The equilibrium (Chebyshev) arcsine density `(π * √(1 - x ^ 2))⁻¹` on `ℝ`. Because
`Real.sqrt` returns `0` on nonpositive reals and `0⁻¹ = 0`, it is strictly positive on `(-1, 1)`
and vanishes for `|x| ≥ 1`. -/
noncomputable def equilibriumArcsineDensity (x : ℝ) : ℝ :=
  (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹

/-- Unfolding formula for `equilibriumArcsineDensity`. -/
lemma equilibriumArcsineDensity_def (x : ℝ) :
    equilibriumArcsineDensity x = (Real.pi * Real.sqrt (1 - x ^ 2))⁻¹ := rfl

/-- Pointwise factorization separating `π⁻¹` from the Chebyshev weight `√(1 - x ^ 2)⁻¹`. -/
theorem equilibriumArcsineDensity_eq_inv_pi_mul_sqrt_inv (x : ℝ) :
    equilibriumArcsineDensity x = Real.pi⁻¹ * Real.sqrt (1 - x ^ 2)⁻¹ := by
  rw [equilibriumArcsineDensity_def, mul_inv, Real.sqrt_inv]

/-- The equilibrium arcsine density is everywhere nonnegative. -/
theorem equilibriumArcsineDensity_nonneg (x : ℝ) : 0 ≤ equilibriumArcsineDensity x :=
  inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))

/-- The equilibrium arcsine density is strictly positive on `(-1, 1)`. -/
theorem equilibriumArcsineDensity_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < equilibriumArcsineDensity x :=
  inv_pos.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])))

/-- The totalized equilibrium arcsine density vanishes for `|x| ≥ 1`. -/
theorem equilibriumArcsineDensity_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    equilibriumArcsineDensity x = 0 := by
  have hsq : 1 - x ^ 2 ≤ 0 := by
    have : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
    linarith
  rw [equilibriumArcsineDensity_def, Real.sqrt_eq_zero_of_nonpos hsq, mul_zero, inv_zero]

@[simp, grind =] lemma equilibriumArcsineDensity_zero : equilibriumArcsineDensity 0 = Real.pi⁻¹ :=
  by simp [equilibriumArcsineDensity_def]

@[simp, grind =] lemma equilibriumArcsineDensity_one : equilibriumArcsineDensity 1 = 0 := by
  simp [equilibriumArcsineDensity_def]

@[simp, grind =] lemma equilibriumArcsineDensity_neg (x : ℝ) :
    equilibriumArcsineDensity (-x) = equilibriumArcsineDensity x := by
  simp [equilibriumArcsineDensity_def]

/-- Endpoint value of `equilibriumArcsineDensity` at `-1`. -/
lemma equilibriumArcsineDensity_neg_one : equilibriumArcsineDensity (-1) = 0 := by
  simp [equilibriumArcsineDensity_neg]

/-- The equilibrium arcsine density is Borel measurable. -/
theorem measurable_equilibriumArcsineDensity : Measurable equilibriumArcsineDensity := by
  unfold equilibriumArcsineDensity; fun_prop

/-- The equilibrium arcsine probability measure on `[-1, 1]`, normalizing
`Polynomial.Chebyshev.measureT` by its total mass `π`. -/
noncomputable def equilibriumArcsineMeasure : Measure ℝ :=
  (ENNReal.ofReal Real.pi)⁻¹ • Polynomial.Chebyshev.measureT

/-- Unfolding formula for `equilibriumArcsineMeasure`. -/
lemma equilibriumArcsineMeasure_def :
    equilibriumArcsineMeasure = (ENNReal.ofReal Real.pi)⁻¹ • Polynomial.Chebyshev.measureT := rfl

/-- The equilibrium arcsine measure is a probability measure on `ℝ`. -/
noncomputable instance isProbabilityMeasure_equilibriumArcsineMeasure :
    IsProbabilityMeasure equilibriumArcsineMeasure where
  measure_univ := by
    rw [equilibriumArcsineMeasure_def, smul_apply, smul_eq_mul, TauCeti.chebyshevMeasureT_univ]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top

/-- The equilibrium arcsine measure is concentrated almost everywhere on `[-1, 1]`. -/
theorem ae_mem_Icc_equilibriumArcsineMeasure :
    ∀ᵐ x ∂equilibriumArcsineMeasure, x ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 : Polynomial.Chebyshev.measureT (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
    ae_iff.mp TauCeti.ae_mem_Icc_measureT
  rw [ae_iff, equilibriumArcsineMeasure_def, smul_apply, smul_eq_mul]
  change (ENNReal.ofReal Real.pi)⁻¹ * Polynomial.Chebyshev.measureT (Set.Icc (-1 : ℝ) 1)ᶜ = 0
  rw [h0, mul_zero]

/-- The complement of `[-1, 1]` has equilibrium arcsine measure zero. -/
@[simp, grind =] theorem equilibriumArcsineMeasure_compl_Icc :
    equilibriumArcsineMeasure (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
  ae_iff.mp ae_mem_Icc_equilibriumArcsineMeasure

/-- The closed interval `[-1, 1]` carries full unit mass. -/
@[simp, grind =] theorem equilibriumArcsineMeasure_Icc :
    equilibriumArcsineMeasure (Set.Icc (-1 : ℝ) 1) = 1 := by
  have h := measure_add_measure_compl (μ := equilibriumArcsineMeasure)
    (s := Set.Icc (-1 : ℝ) 1) measurableSet_Icc
  rw [equilibriumArcsineMeasure_compl_Icc, add_zero, measure_univ] at h
  exact h

/-- Weighted Lebesgue presentation of `equilibriumArcsineMeasure` on `(-1, 1]`. -/
theorem equilibriumArcsineMeasure_eq_withDensity :
    equilibriumArcsineMeasure = (volume.restrict (Set.Ioc (-1 : ℝ) 1)).withDensity
      fun x ↦ ENNReal.ofReal (equilibriumArcsineDensity x) := by
  have hmeas : Measurable fun x : ℝ ↦ ENNReal.ofReal √(1 - x ^ 2)⁻¹ :=
    TauCeti.measurable_chebyshevWeight.ennreal_ofReal
  rw [equilibriumArcsineMeasure_def, TauCeti.chebyshevMeasureT_eq_withDensity,
    ← withDensity_smul (ENNReal.ofReal Real.pi)⁻¹ hmeas]
  congr 1; ext x
  rw [Pi.smul_apply, smul_eq_mul, equilibriumArcsineDensity_eq_inv_pi_mul_sqrt_inv,
    ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), ENNReal.ofReal_inv_of_pos Real.pi_pos]

/-- Integration against `equilibriumArcsineMeasure` scales Chebyshev `measureT` integration by
`π⁻¹`. -/
theorem integral_equilibriumArcsineMeasure_eq_inv_pi_mul (f : ℝ → ℝ) :
    ∫ x, f x ∂equilibriumArcsineMeasure = Real.pi⁻¹ * ∫ x, f x ∂Polynomial.Chebyshev.measureT := by
  rw [equilibriumArcsineMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]

/-- Interval-integral transfer identity for `equilibriumArcsineMeasure`. -/
theorem integral_equilibriumArcsineMeasure_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x, f x ∂equilibriumArcsineMeasure =
      ∫ x in (-1 : ℝ)..1, f x * equilibriumArcsineDensity x := by
  rw [integral_equilibriumArcsineMeasure_eq_inv_pi_mul, Polynomial.Chebyshev.integral_measureT,
    ← intervalIntegral.integral_const_mul]
  congr 1; ext x; rw [equilibriumArcsineDensity_eq_inv_pi_mul_sqrt_inv]; ring

/-- Trigonometric change-of-variables formula `x = cos θ` for `equilibriumArcsineMeasure`. -/
theorem integral_equilibriumArcsineMeasure_eq_integral_cos (f : ℝ → ℝ) :
    ∫ x, f x ∂equilibriumArcsineMeasure = Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) := by
  rw [integral_equilibriumArcsineMeasure_eq_inv_pi_mul,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]

/-- Every function continuous on `[-1, 1]` is integrable against `equilibriumArcsineMeasure`. -/
theorem integrable_equilibriumArcsineMeasure_of_continuousOn {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-1 : ℝ) 1)) : Integrable f equilibriumArcsineMeasure := by
  rw [equilibriumArcsineMeasure_def]
  exact (Polynomial.Chebyshev.integrable_measureT hf).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')

/-- Every monomial `x ↦ x ^ k` is integrable against `equilibriumArcsineMeasure`. -/
theorem integrable_pow_equilibriumArcsineMeasure (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) equilibriumArcsineMeasure := by
  rw [equilibriumArcsineMeasure_def]
  exact (TauCeti.integrable_pow_measureT k).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')

/-- Every real polynomial evaluation is integrable against `equilibriumArcsineMeasure`. -/
theorem integrable_eval_equilibriumArcsineMeasure (q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ q.eval x) equilibriumArcsineMeasure := by
  rw [equilibriumArcsineMeasure_def]
  exact (TauCeti.integrable_eval_measureT q).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')

/-- Bundled `ProbabilityMeasure ℝ` corresponding to `equilibriumArcsineMeasure`. -/
noncomputable def equilibriumArcsineProbMeasure : ProbabilityMeasure ℝ :=
  ⟨equilibriumArcsineMeasure, isProbabilityMeasure_equilibriumArcsineMeasure⟩

@[simp, grind =] lemma coe_equilibriumArcsineProbMeasure :
    (equilibriumArcsineProbMeasure : Measure ℝ) = equilibriumArcsineMeasure := rfl

/-- Pullback of `equilibriumArcsineMeasure` to the compact subtype `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def equilibriumArcsineMeasureIcc : Measure (Set.Icc (-1 : ℝ) 1) :=
  Measure.comap Subtype.val equilibriumArcsineMeasure

/-- Unfolding formula for `equilibriumArcsineMeasureIcc`. -/
lemma equilibriumArcsineMeasureIcc_def :
    equilibriumArcsineMeasureIcc = Measure.comap Subtype.val equilibriumArcsineMeasure := rfl

/-- `equilibriumArcsineMeasureIcc` is a probability measure on `Set.Icc (-1 : ℝ) 1`. -/
noncomputable instance isProbabilityMeasure_equilibriumArcsineMeasureIcc :
    IsProbabilityMeasure equilibriumArcsineMeasureIcc where
  measure_univ := by
    rw [equilibriumArcsineMeasureIcc_def,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtypeVal measurableSet_Icc).measurableSet_image.mpr hs)
        _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe, equilibriumArcsineMeasure_Icc]

/-- Pushing `equilibriumArcsineMeasureIcc` forward along `Subtype.val` recovers
`equilibriumArcsineMeasure`. -/
@[simp, grind =] theorem map_val_equilibriumArcsineMeasureIcc :
    equilibriumArcsineMeasureIcc.map Subtype.val = equilibriumArcsineMeasure :=
  map_comap_val_of_compl_Icc_eq_zero equilibriumArcsineMeasure_compl_Icc

/-- Integral transfer between `equilibriumArcsineMeasureIcc` and `equilibriumArcsineMeasure`. -/
theorem integral_comp_val_equilibriumArcsineMeasureIcc (f : ℝ → ℝ) :
    ∫ x : Set.Icc (-1 : ℝ) 1, f x.val ∂equilibriumArcsineMeasureIcc =
      ∫ x, f x ∂equilibriumArcsineMeasure :=
  integral_comap_val_of_compl_Icc_eq_zero equilibriumArcsineMeasure_compl_Icc f

/-- Bundled `ProbabilityMeasure (Set.Icc (-1 : ℝ) 1)` for `equilibriumArcsineMeasureIcc`. -/
noncomputable def equilibriumArcsineProbMeasureIcc : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1) :=
  ⟨equilibriumArcsineMeasureIcc, isProbabilityMeasure_equilibriumArcsineMeasureIcc⟩

@[simp, grind =] lemma coe_equilibriumArcsineProbMeasureIcc :
    (equilibriumArcsineProbMeasureIcc : Measure (Set.Icc (-1 : ℝ) 1)) =
      equilibriumArcsineMeasureIcc := rfl

/-- Affine pushforward bridge: `equilibriumArcsineMeasure` on `[-1, 1]` is the pushforward of
`TauCeti.Probability.arcsineMeasure` on `[0, 1]` under `t ↦ 2 * t - 1`. -/
theorem equilibriumArcsineMeasure_eq_map_arcsineMeasure :
    equilibriumArcsineMeasure = TauCeti.Probability.arcsineMeasure.map (fun t : ℝ ↦ 2 * t - 1) := by
  have hmeas : Measurable (fun t : ℝ ↦ 2 * t - 1) := by fun_prop
  have : IsFiniteMeasure (TauCeti.Probability.arcsineMeasure.map (fun t : ℝ ↦ 2 * t - 1)) :=
    Measure.isFiniteMeasure_map _ _
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_map hmeas.aemeasurable f.continuous.aestronglyMeasurable,
    TauCeti.Probability.arcsineMeasure_eq_betaMeasure,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (by norm_num) (by norm_num)]
  have hbeta : ProbabilityTheory.beta (1 / 2) (1 / 2) = Real.pi := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq]; norm_num
    rw [Real.mul_self_sqrt Real.pi_pos.le]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hkernel : Set.EqOn
      (fun t : ℝ ↦ (t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) • f (2 * t - 1))
      (fun t : ℝ ↦ 2 * (f (2 * t - 1) * Real.sqrt (1 - (2 * t - 1) ^ 2)⁻¹))
      (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have hprod : 1 - (2 * t - 1) ^ 2 = 4 * (t * (1 - t)) := by ring
    have hpow : t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1) =
        (Real.sqrt (t * (1 - t)))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht0.le,
        Real.rpow_neg ht1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← mul_inv,
        ← Real.sqrt_mul ht0.le]
    dsimp only
    rw [smul_eq_mul, hpow, hprod, Real.sqrt_inv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      hsqrt4, mul_inv]; ring
  rw [hbeta, one_div, smul_eq_mul, setIntegral_congr_fun measurableSet_Ioo hkernel,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_sub (fun x ↦ f x * Real.sqrt (1 - x ^ 2)⁻¹)
      (by norm_num : (2 : ℝ) ≠ 0) 1,
    integral_equilibriumArcsineMeasure_eq_inv_pi_mul, Polynomial.Chebyshev.integral_measureT]
  norm_num [smul_eq_mul]; ring

/-! ### Exact Wallis and trigonometric moments -/

/-- The Wallis cosine integral on `[0, π]`:
`∫ θ in 0..π, cos θ ^ (2 * k) = π * (2 * k).choose k / 2 ^ (2 * k)`. -/
theorem integral_cos_pow_two_mul_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) =
      Real.pi * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * (k + 1)) =
        ((2 * k + 1 : ℝ) / (2 * k + 2)) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_cos_pow]
      simp [Real.sin_pi, Real.sin_zero]
    have hcb : ((k : ℝ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * ((2 * k).choose k : ℝ) := by
      simpa only [Nat.centralBinom_eq_two_mul_choose, Nat.cast_add, Nat.cast_one] using
        (by exact_mod_cast Nat.succ_mul_centralBinom_succ k :
          ((k + 1 : ℕ) : ℝ) * (Nat.centralBinom (k + 1) : ℝ) =
            2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ))
    have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; ring
    rw [hrec, ih, hpow]
    have h1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    field_simp; nlinarith [hcb]

/-- Even moments of `equilibriumArcsineMeasure`:
`∫ x, x ^ (2 * k) ∂equilibriumArcsineMeasure = (2 * k).choose k / 2 ^ (2 * k)`. -/
theorem integral_pow_two_mul_equilibriumArcsineMeasure (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂equilibriumArcsineMeasure = ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
  rw [integral_equilibriumArcsineMeasure_eq_integral_cos, integral_cos_pow_two_mul_pi]
  field_simp [Real.pi_pos.ne']

/-- Odd moments of `equilibriumArcsineMeasure` vanish identically. -/
@[simp] theorem integral_pow_two_mul_add_one_equilibriumArcsineMeasure (k : ℕ) :
    ∫ x, x ^ (2 * k + 1) ∂equilibriumArcsineMeasure = 0 := by
  rw [integral_equilibriumArcsineMeasure_eq_integral_cos]
  have hzero : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ (2 * k + 1) = 0 := by
    simpa [Real.sin_zero, Real.sin_pi] using
      integral_sin_pow_mul_cos_pow_odd (a := (0 : ℝ)) (b := Real.pi) 0 k
  rw [hzero, mul_zero]

/-- Interval-integral moment formula for `equilibriumArcsineMeasure` across all `l : ℕ`. -/
theorem integral_pow_equilibriumArcsineMeasure_intervalIntegral (l : ℕ) :
    ∫ x in (-1 : ℝ)..1, x ^ l * equilibriumArcsineDensity x =
      if Even l then (l.choose (l / 2) : ℝ) / (2 : ℝ) ^ l else 0 := by
  rw [← integral_equilibriumArcsineMeasure_eq_intervalIntegral]
  rcases l.even_or_odd' with ⟨k, rfl | rfl⟩
  · simp only [even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
    exact integral_pow_two_mul_equilibriumArcsineMeasure k
  · simp only [Nat.not_even_two_mul_add_one, ↓reduceIte]
    exact integral_pow_two_mul_add_one_equilibriumArcsineMeasure k

/-- Half-period Wallis cosine integral:
`(2 ^ (k + 1) / π) * ∫ ξ in 0..(π / 2), cos ξ ^ (2 * k) = (2 * k).choose k / 2 ^ k`. -/
theorem integral_cos_pow_two_mul_half_pi (k : ℕ) :
    (2 : ℝ) ^ (k + 1) / Real.pi * ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ξ ^ (2 * k) =
      ((2 * k).choose k : ℝ) / (2 : ℝ) ^ k := by
  have hcont : Continuous (fun θ : ℝ ↦ Real.cos θ ^ (2 * k)) := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hcont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  have hsym : ∫ θ in (Real.pi / 2)..Real.pi, Real.cos θ ^ (2 * k) =
      ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ξ ^ (2 * k) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.cos θ ^ (2 * k)) Real.pi (a := (0 : ℝ)) (b := Real.pi / 2)
    have hcos : ∀ θ : ℝ, Real.cos (Real.pi - θ) ^ (2 * k) = Real.cos θ ^ (2 * k) := fun θ ↦ by
      rw [Real.cos_pi_sub, (even_two_mul k).neg_pow]
    simp_rw [hcos] at hsub
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at hsub
    exact hsub.symm
  have hfull : 2 * ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ξ ^ (2 * k) =
      Real.pi * ((2 * k).choose k : ℝ) / (2 : ℝ) ^ (2 * k) := by
    rw [← integral_cos_pow_two_mul_pi k, ← hsplit, hsym, two_mul]
  have hhalf : ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ξ ^ (2 * k) =
      Real.pi * ((2 * k).choose k : ℝ) / (2 * (2 : ℝ) ^ (2 * k)) := by
    rw [div_mul_eq_div_div_swap, ← hfull]; ring
  have hpow : (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [two_mul, pow_add]
  rw [hhalf, hpow, pow_succ]; field_simp [Real.pi_pos.ne']

/-- Shifted polynomial moments of `equilibriumArcsineMeasure`:
`∫ x, (1 + x) ^ k ∂equilibriumArcsineMeasure = (2 * k).choose k / 2 ^ k`. -/
theorem integral_one_add_pow_equilibriumArcsineMeasure (k : ℕ) :
    ∫ x, (1 + x) ^ k ∂equilibriumArcsineMeasure = ((2 * k).choose k : ℝ) / (2 : ℝ) ^ k := by
  rw [integral_equilibriumArcsineMeasure_eq_integral_cos]
  have hhalf : ∀ θ : ℝ, (1 + Real.cos θ) ^ k = (2 : ℝ) ^ k * Real.cos (θ / 2) ^ (2 * k) := by
    intro θ
    have h1 : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h; linarith
    rw [h1, mul_pow, ← pow_mul, mul_comm 2 k]
  simp_rw [hhalf]
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_div (fun ξ : ℝ ↦ Real.cos ξ ^ (2 * k))
    (by norm_num : (2 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := Real.pi)
  rw [zero_div] at hsub
  rw [hsub, smul_eq_mul]
  calc
    Real.pi⁻¹ * ((2 : ℝ) ^ k * (2 * ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ξ ^ (2 * k)))
        = (2 : ℝ) ^ (k + 1) / Real.pi *
            ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ξ ^ (2 * k) := by rw [pow_succ]; ring
    _ = ((2 * k).choose k : ℝ) / (2 : ℝ) ^ k := integral_cos_pow_two_mul_half_pi k

/-! #### Concrete moment witnesses (`k = 0, 1, 2`) -/

/-- The mean of `equilibriumArcsineMeasure` is `0`. -/
@[simp] theorem integral_id_equilibriumArcsineMeasure :
    ∫ x, x ∂equilibriumArcsineMeasure = 0 := by
  simpa using integral_pow_two_mul_add_one_equilibriumArcsineMeasure 0

/-- The second raw moment (and variance) of `equilibriumArcsineMeasure` is `1 / 2`. -/
theorem integral_sq_equilibriumArcsineMeasure :
    ∫ x, x ^ 2 ∂equilibriumArcsineMeasure = 1 / 2 := by
  have h := integral_pow_two_mul_equilibriumArcsineMeasure 1; norm_num [Nat.choose] at h; exact h

/-- The fourth raw moment of `equilibriumArcsineMeasure` is `3 / 8`. -/
theorem integral_pow_four_equilibriumArcsineMeasure :
    ∫ x, x ^ 4 ∂equilibriumArcsineMeasure = 3 / 8 := by
  have h := integral_pow_two_mul_equilibriumArcsineMeasure 2; norm_num [Nat.choose] at h; exact h

/-- Explicit small-degree witnesses (`k = 0, 1, 2`) for shifted `(1 + x) ^ k` moments and the
half-period Wallis cosine integral. -/
theorem equilibriumArcsine_moment_witnesses :
    (∫ x, (1 + x) ^ 0 ∂equilibriumArcsineMeasure = 1) ∧
    (∫ x, (1 + x) ^ 1 ∂equilibriumArcsineMeasure = 1) ∧
    (∫ x, (1 + x) ^ 2 ∂equilibriumArcsineMeasure = 3 / 2) ∧
    ((2 : ℝ) ^ 3 / Real.pi * ∫ ξ in (0 : ℝ)..(Real.pi / 2), Real.cos ξ ^ 4 = 3 / 2) := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · have h := integral_one_add_pow_equilibriumArcsineMeasure 1
    simp only [pow_one]; norm_num [Nat.choose] at h; exact h
  · have h := integral_one_add_pow_equilibriumArcsineMeasure 2; norm_num [Nat.choose] at h; exact h
  · have h := integral_cos_pow_two_mul_half_pi 2
    rw [show (2 : ℝ) ^ 3 = 8 by norm_num]; norm_num [Nat.choose] at h; exact h

/-! ### Monotone-polynomial Stone–Weierstrass weak convergence on `[r, s]` -/

/-- The continuous function on `Set.Icc r s` obtained by restricting `Q : ℝ[X]`. -/
def polyContMapIcc (Q : ℝ[X]) (r s : ℝ) : C(Set.Icc r s, ℝ) :=
  ⟨fun x ↦ Q.eval x.val, Q.continuous.comp continuous_subtypeVal⟩

@[simp, grind =] lemma polyContMapIcc_apply (Q : ℝ[X]) (r s : ℝ) (x : Set.Icc r s) :
    polyContMapIcc Q r s x = Q.eval x.val := rfl

/-- Pointwise evaluation of nonnegative powers of `polyContMapIcc Q r s`. -/
lemma polyContMapIcc_pow_apply (Q : ℝ[X]) (r s : ℝ) (k : ℕ) (x : Set.Icc r s) :
    ((polyContMapIcc Q r s) ^ k) x = Q.eval x.val ^ k := by
  simp [polyContMapIcc_apply]

/-- The `ℝ`-subalgebra of `C(Set.Icc r s, ℝ)` generated by the restriction of `Q : ℝ[X]`. -/
def polyPowerSubalgebraIcc (Q : ℝ[X]) (r s : ℝ) : Subalgebra ℝ C(Set.Icc r s, ℝ) :=
  Algebra.adjoin ℝ {polyContMapIcc Q r s}

/-- Unfolding formula for `polyPowerSubalgebraIcc`. -/
lemma polyPowerSubalgebraIcc_def (Q : ℝ[X]) (r s : ℝ) :
    polyPowerSubalgebraIcc Q r s = Algebra.adjoin ℝ {polyContMapIcc Q r s} := rfl

/-- `polyContMapIcc Q r s` belongs to the subalgebra it generates. -/
lemma polyContMapIcc_mem_polyPowerSubalgebraIcc (Q : ℝ[X]) (r s : ℝ) :
    polyContMapIcc Q r s ∈ polyPowerSubalgebraIcc Q r s :=
  Algebra.subset_adjoin (Set.mem_singleton _)

/-- Every nonnegative integer power of `polyContMapIcc Q r s` belongs to
`polyPowerSubalgebraIcc Q r s`. -/
lemma polyContMapIcc_pow_mem_polyPowerSubalgebraIcc (Q : ℝ[X]) (r s : ℝ) (k : ℕ) :
    (polyContMapIcc Q r s) ^ k ∈ polyPowerSubalgebraIcc Q r s :=
  pow_mem (polyContMapIcc_mem_polyPowerSubalgebraIcc Q r s) k

/-- If `Q` is injective on `[r, s]`, then `polyPowerSubalgebraIcc Q r s` separates points of
`Set.Icc r s`. -/
theorem polyPowerSubalgebraIcc_separatesPoints {Q : ℝ[X]} {r s : ℝ}
    (hQ : Set.InjOn Q.eval (Set.Icc r s)) :
    (polyPowerSubalgebraIcc Q r s).SeparatesPoints := fun x y hxy ↦
  ⟨polyContMapIcc Q r s,
    ⟨polyContMapIcc Q r s, polyContMapIcc_mem_polyPowerSubalgebraIcc Q r s, rfl⟩,
    fun heq ↦ hxy (Subtype.ext (hQ x.property y.property heq))⟩

/-- Strictly increasing polynomials on `[r, s]` generate point-separating subalgebras. -/
theorem polyPowerSubalgebraIcc_separatesPoints_of_strictMonoOn {Q : ℝ[X]} {r s : ℝ}
    (hQ : StrictMonoOn Q.eval (Set.Icc r s)) :
    (polyPowerSubalgebraIcc Q r s).SeparatesPoints :=
  polyPowerSubalgebraIcc_separatesPoints hQ.injOn

/-- Strictly decreasing polynomials on `[r, s]` generate point-separating subalgebras. -/
theorem polyPowerSubalgebraIcc_separatesPoints_of_strictAntiOn {Q : ℝ[X]} {r s : ℝ}
    (hQ : StrictAntiOn Q.eval (Set.Icc r s)) :
    (polyPowerSubalgebraIcc Q r s).SeparatesPoints :=
  polyPowerSubalgebraIcc_separatesPoints hQ.injOn

/-- **Stone–Weierstrass density for injective polynomials on `[r, s]`**: if `Q` is injective on
`[r, s]`, then the subalgebra generated by `Q` is dense in `C(Set.Icc r s, ℝ)`. -/
theorem topologicalClosure_polyPowerSubalgebraIcc_eq_top {Q : ℝ[X]} {r s : ℝ}
    (hQ : Set.InjOn Q.eval (Set.Icc r s)) :
    (polyPowerSubalgebraIcc Q r s).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (polyPowerSubalgebraIcc Q r s) (polyPowerSubalgebraIcc_separatesPoints hQ)

/-- The underlying `ℝ`-submodule of `polyPowerSubalgebraIcc Q r s` is the linear span of the
nonnegative integer powers of `polyContMapIcc Q r s`. -/
theorem mem_polyPowerSubalgebraIcc_eq_span (Q : ℝ[X]) (r s : ℝ) :
    (polyPowerSubalgebraIcc Q r s).toSubmodule =
      Submodule.span ℝ (Set.range fun k : ℕ ↦ (polyContMapIcc Q r s) ^ k) := by
  rw [polyPowerSubalgebraIcc_def, Algebra.adjoin_eq_span]
  congr 1; ext g
  simp only [SetLike.mem_coe, Set.mem_range]
  rw [show Submonoid.closure {polyContMapIcc Q r s} = Submonoid.powers (polyContMapIcc Q r s) from
    (Submonoid.powers_eq_closure _).symm, Submonoid.mem_powers_iff]

section CompactWeakConvergence

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]
variable {ι : Type*} {l : Filter ι}

private lemma integrable_continuousMap_of_compact (μ : Measure X) [IsFiniteMeasure μ]
    (f : C(X, ℝ)) : Integrable f μ :=
  (BoundedContinuousFunction.mkOfCompact f).integrable μ

private lemma tendsto_integral_aeval_of_tendsto_integral_pow
    {μs : ι → Measure X} {μ : Measure X} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    {q : C(X, ℝ)}
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, q x ^ k ∂(μs i)) l (𝓝 (∫ x, q x ^ k ∂μ)))
    (P : ℝ[X]) :
    Tendsto (fun i ↦ ∫ x, Polynomial.aeval q P x ∂(μs i)) l
      (𝓝 (∫ x, Polynomial.aeval q P x ∂μ)) := by
  have heq (ν : Measure X) [IsFiniteMeasure ν] :
      ∫ x, Polynomial.aeval q P x ∂ν =
        ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ∫ x, q x ^ k ∂ν := by
    have hfun : (fun x ↦ Polynomial.aeval q P x) =
        fun x ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * q x ^ k := by
      ext x; rw [Polynomial.aeval_continuousMap_apply, Polynomial.eval_eq_sum_range]
    rw [hfun, integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    · intro k _; exact (integrable_continuousMap_of_compact ν (q ^ k)).const_mul (P.coeff k)
  simp_rw [heq]
  exact tendsto_finsetSum _ fun k _ ↦ (h k).const_mul (P.coeff k)

/-- **Compact Stone–Weierstrass moment convergence**: if `q : C(X, ℝ)` is injective on a compact
measurable space `X` (`[OpensMeasurableSpace X]`), and finite measures `μs i` satisfy
`∫ (q x) ^ k ∂(μs i) → ∫ (q x) ^ k ∂μ` for all `k : ℕ`, then `∫ f x ∂(μs i) → ∫ f x ∂μ` for every
`f : C(X, ℝ)`. The uniform total-mass bound follows automatically from `k = 0`. -/
theorem tendsto_integral_of_tendsto_integral_pow_compact
    {μs : ι → Measure X} {μ : Measure X} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    {q : C(X, ℝ)} (hq : Function.Injective q)
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, q x ^ k ∂(μs i)) l (𝓝 (∫ x, q x ^ k ∂μ)))
    (f : C(X, ℝ)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)) := by
  have hsep : (Algebra.adjoin ℝ ({q} : Set C(X, ℝ))).SeparatesPoints := fun x y hxy ↦
    ⟨q, ⟨q, Algebra.subset_adjoin (Set.mem_singleton _), rfl⟩, fun heq ↦ hxy (hq heq)⟩
  have hdense : (Algebra.adjoin ℝ ({q} : Set C(X, ℝ))).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  have hmass : Tendsto (fun i ↦ (μs i).real Set.univ) l (𝓝 (μ.real Set.univ)) := by
    simpa [pow_zero] using h 0
  rw [Metric.tendsto_nhds]; intro ε hε
  set M : ℝ := μ.real Set.univ + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos
  set δ : ℝ := ε / (3 * M)
  have hδ : 0 < δ := by positivity
  have hmem : f ∈ closure (Algebra.adjoin ℝ ({q} : Set C(X, ℝ)) : Set C(X, ℝ)) :=
    show f ∈ (Algebra.adjoin ℝ ({q} : Set C(X, ℝ))).topologicalClosure by rw [hdense]; trivial
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  have hrange : g ∈ (Polynomial.aeval (R := ℝ) q).range := by
    rwa [← Algebra.adjoin_singleton_eq_range_aeval]
  obtain ⟨P, rfl⟩ := hrange
  have hdiff : ∀ x : X, |f x - Polynomial.aeval q P x| ≤ δ := fun x ↦
    (ContinuousMap.norm_coe_le_norm (f - Polynomial.aeval q P) x).trans
      ((dist_eq_norm f _ ▸ hdist).le)
  have hbound (ν : Measure X) [IsFiniteMeasure ν] (hνM : ν.real Set.univ < M) :
      |∫ x, f x ∂ν - ∫ x, Polynomial.aeval q P x ∂ν| < ε / 3 := by
    rw [← integral_sub (integrable_continuousMap_of_compact ν f)
      (integrable_continuousMap_of_compact ν (Polynomial.aeval q P))]
    calc
      |∫ x, (f x - Polynomial.aeval q P x) ∂ν|
          ≤ ∫ x, |f x - Polynomial.aeval q P x| ∂ν := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun x ↦ f x - Polynomial.aeval q P x)
      _ ≤ ∫ _x : X, δ ∂ν := integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const δ) (Filter.Eventually.of_forall hdiff)
      _ = δ * ν.real Set.univ := by simp [mul_comm]
      _ < δ * M := mul_lt_mul_of_pos_left hνM hδ
      _ = ε / 3 := by dsimp [δ]; field_simp [hM.ne']
  have hμ_err := hbound μ (lt_add_one _)
  have hP := Metric.tendsto_nhds.mp (tendsto_integral_aeval_of_tendsto_integral_pow h P)
    (ε / 3) (by positivity)
  filter_upwards [hP, hmass.eventually_lt_const (lt_add_one _)] with i hiP hiM
  have hi_err := hbound (μs i) hiM
  rw [Real.dist_eq] at hiP ⊢
  have h1 := abs_sub_le (∫ x, f x ∂(μs i)) (∫ x, Polynomial.aeval q P x ∂(μs i)) (∫ x, f x ∂μ)
  have h2 := abs_sub_le (∫ x, Polynomial.aeval q P x ∂(μs i))
    (∫ x, Polynomial.aeval q P x ∂μ) (∫ x, f x ∂μ)
  rw [abs_sub_comm (∫ x, Polynomial.aeval q P x ∂μ) (∫ x, f x ∂μ)] at h2
  linarith

end CompactWeakConvergence

section IntervalWeakConvergence

variable {ι : Type*} {l : Filter ι} {r s : ℝ} {Q : ℝ[X]}

/-- Weak convergence of integrals of continuous functions `g : C(Set.Icc r s, ℝ)` for finite
measures on `Set.Icc r s` from `Q`-moment convergence. -/
theorem tendsto_integral_continuousMap_of_tendsto_integral_poly_pow_Icc
    (hQ : Set.InjOn Q.eval (Set.Icc r s))
    {νs : ι → Measure (Set.Icc r s)} {ν : Measure (Set.Icc r s)}
    [∀ i, IsFiniteMeasure (νs i)] [IsFiniteMeasure ν]
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(νs i)) l
      (𝓝 (∫ x : Set.Icc r s, Q.eval x.val ^ k ∂ν)))
    (g : C(Set.Icc r s, ℝ)) :
    Tendsto (fun i ↦ ∫ x : Set.Icc r s, g x ∂(νs i)) l (𝓝 (∫ x : Set.Icc r s, g x ∂ν)) :=
  tendsto_integral_of_tendsto_integral_pow_compact (q := polyContMapIcc Q r s)
    (fun x y hxy ↦ Subtype.ext (hQ x.property y.property hxy)) h g

/-- Weak convergence of `FiniteMeasure (Set.Icc r s)` from `Q`-moment convergence. -/
theorem tendsto_finiteMeasureIcc_of_tendsto_integral_poly_pow
    (hQ : Set.InjOn Q.eval (Set.Icc r s))
    {νs : ι → FiniteMeasure (Set.Icc r s)} {ν : FiniteMeasure (Set.Icc r s)}
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(νs i : Measure _)) l
      (𝓝 (∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(ν : Measure _)))) :
    Tendsto νs l (𝓝 ν) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    tendsto_integral_continuousMap_of_tendsto_integral_poly_pow_Icc hQ h f.toContinuousMap

/-- Weak convergence of `ProbabilityMeasure (Set.Icc r s)` from `Q`-moment convergence. -/
theorem tendsto_probabilityMeasureIcc_of_tendsto_integral_poly_pow
    (hQ : Set.InjOn Q.eval (Set.Icc r s))
    {νs : ι → ProbabilityMeasure (Set.Icc r s)} {ν : ProbabilityMeasure (Set.Icc r s)}
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(νs i : Measure _)) l
      (𝓝 (∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(ν : Measure _)))) :
    Tendsto νs l (𝓝 ν) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    tendsto_integral_continuousMap_of_tendsto_integral_poly_pow_Icc hQ h f.toContinuousMap

/-- **Monotone-polynomial weak convergence for measures on `ℝ` supported on `[r, s]`**: if finite
measures `μs i` and `μ` on `ℝ` are supported on `Set.Icc r s` (eventually for `μs`), `Q : ℝ[X]` is
injective on `Set.Icc r s`, and `∫ x, (Q.eval x) ^ k ∂(μs i) → ∫ x, (Q.eval x) ^ k ∂μ` for every
`k : ℕ`, then `∫ x, f x ∂(μs i) → ∫ x, f x ∂μ` for every `f : ℝ → ℝ` continuous on `Set.Icc r s`. -/
theorem tendsto_integral_of_tendsto_integral_poly_pow_Icc
    (hQ : Set.InjOn Q.eval (Set.Icc r s))
    {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (hμs : ∀ᶠ i in l, (μs i) (Set.Icc r s)ᶜ = 0) (hμ : μ (Set.Icc r s)ᶜ = 0)
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, Q.eval x ^ k ∂(μs i)) l (𝓝 (∫ x, Q.eval x ^ k ∂μ)))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc r s)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)) := by
  let νs : ι → Measure (Set.Icc r s) := fun i ↦ Measure.comap Subtype.val (μs i)
  let ν : Measure (Set.Icc r s) := Measure.comap Subtype.val μ
  have : ∀ i, IsFiniteMeasure (νs i) := fun i ↦ isFiniteMeasure_comap_val (μs i)
  have : IsFiniteMeasure ν := isFiniteMeasure_comap_val μ
  have hν : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(νs i)) l
      (𝓝 (∫ x : Set.Icc r s, Q.eval x.val ^ k ∂ν)) := fun k ↦ by
    change Tendsto (fun i ↦ ∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(Measure.comap Subtype.val (μs i)))
      l (𝓝 (∫ x : Set.Icc r s, Q.eval x.val ^ k ∂(Measure.comap Subtype.val μ)))
    rw [integral_comap_val_of_compl_Icc_eq_zero hμ (fun x ↦ Q.eval x ^ k)]
    refine (h k).congr' ?_
    filter_upwards [hμs] with i hi
    exact (integral_comap_val_of_compl_Icc_eq_zero hi (fun x ↦ Q.eval x ^ k)).symm
  let g : C(Set.Icc r s, ℝ) := ⟨fun x ↦ f x.val, hf.domRestrict⟩
  have hg := tendsto_integral_continuousMap_of_tendsto_integral_poly_pow_Icc hQ hν g
  rw [show ∫ x : Set.Icc r s, g x ∂ν = ∫ x, f x ∂μ from
    integral_comap_val_of_compl_Icc_eq_zero hμ f] at hg
  refine hg.congr' ?_
  filter_upwards [hμs] with i hi
  exact integral_comap_val_of_compl_Icc_eq_zero hi f

/-- Specialization of `tendsto_integral_of_tendsto_integral_poly_pow_Icc` to bounded continuous
functions `f : ℝ →ᵇ ℝ`. -/
theorem tendsto_integral_bcf_of_tendsto_integral_poly_pow_Icc
    (hQ : Set.InjOn Q.eval (Set.Icc r s))
    {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (hμs : ∀ᶠ i in l, (μs i) (Set.Icc r s)ᶜ = 0) (hμ : μ (Set.Icc r s)ᶜ = 0)
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, Q.eval x ^ k ∂(μs i)) l (𝓝 (∫ x, Q.eval x ^ k ∂μ)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_tendsto_integral_poly_pow_Icc hQ hμs hμ h f.continuous.continuousOn

/-- Weak convergence of `FiniteMeasure ℝ` supported on `Set.Icc r s` from `Q`-moment convergence. -/
theorem tendsto_finiteMeasure_of_tendsto_integral_poly_pow_Icc
    (hQ : Set.InjOn Q.eval (Set.Icc r s))
    {μs : ι → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Icc r s)ᶜ = 0)
    (hμ : (μ : Measure ℝ) (Set.Icc r s)ᶜ = 0)
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, Q.eval x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, Q.eval x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    tendsto_integral_bcf_of_tendsto_integral_poly_pow_Icc hQ hμs hμ h f

/-- Weak convergence of `ProbabilityMeasure ℝ` supported on `Set.Icc r s` from `Q`-moment
convergence. -/
theorem tendsto_probabilityMeasure_of_tendsto_integral_poly_pow_Icc
    (hQ : Set.InjOn Q.eval (Set.Icc r s))
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ᶠ i in l, (μs i : Measure ℝ) (Set.Icc r s)ᶜ = 0)
    (hμ : (μ : Measure ℝ) (Set.Icc r s)ᶜ = 0)
    (h : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x, Q.eval x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x, Q.eval x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦
    tendsto_integral_bcf_of_tendsto_integral_poly_pow_Icc hQ hμs hμ h f

end IntervalWeakConvergence

/-- **Sharpness witness**: injectivity of `Q` on `[r, s]` cannot be omitted. Taking `Q = X ^ 2`
on `[-1, 1]`, the constant sequence `μs n = δ₁` and limit `μ = δ₋₁` are probability measures
supported on `[-1, 1]` with identical `Q`-moments (`1`) for every `k : ℕ`, yet `μs` does not
converge weakly to `μ`. -/
theorem exists_not_injOn_same_poly_moments_not_tendsto :
    ∃ (Q : ℝ[X]) (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ),
      ¬ Set.InjOn Q.eval (Set.Icc (-1 : ℝ) 1) ∧
      (∀ n, (μs n : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0) ∧
      (μ : Measure ℝ) (Set.Icc (-1 : ℝ) 1)ᶜ = 0 ∧
      (∀ k : ℕ, Tendsto (fun n ↦ ∫ x, Q.eval x ^ k ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x, Q.eval x ^ k ∂(μ : Measure ℝ)))) ∧
      ¬ Tendsto μs atTop (𝓝 μ) := by
  let Q : ℝ[X] := X ^ 2
  let δ1 : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, inferInstance⟩
  let δm1 : ProbabilityMeasure ℝ := ⟨Measure.dirac (-1), inferInstance⟩
  refine ⟨Q, fun _ ↦ δ1, δm1, ?_, ?_, ?_, ?_, ?_⟩
  · intro hinj
    have := hinj (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1)
      (by norm_num : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) (by simp [Q])
    norm_num at this
  · intro _; simp [δ1, Measure.dirac_apply' (1 : ℝ) measurableSet_Icc.compl]
  · simp [δm1, Measure.dirac_apply' (-1 : ℝ) measurableSet_Icc.compl]
  · intro k; simp [δ1, δm1, Q]
  · intro hlim
    have heq : δ1 = δm1 := tendsto_nhds_unique tendsto_const_nhds hlim
    have hval := congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {(1 : ℝ)}) heq
    rw [show (δ1 : Measure ℝ) {(1 : ℝ)} = 1 by simp [δ1],
      show (δm1 : Measure ℝ) {(1 : ℝ)} = 0 by
        simp [δm1, Measure.dirac_apply' _ (measurableSet_singleton _),
          show (-1 : ℝ) ∉ ({1} : Set ℝ) by norm_num]] at hval
    exact one_ne_zero hval

end ProbabilityTheory
