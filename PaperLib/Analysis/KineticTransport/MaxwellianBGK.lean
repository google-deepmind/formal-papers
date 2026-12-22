/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Parametric Maxwellian Equilibria, Moment Projection, and BGK Collision Theory

Parametric $d$-dimensional Maxwellian velocity distributions `maxwellian`, exact Gaussian
integrability and velocity moments up to third order on `EuclideanSpace ℝ (Fin d)`, the
hydrodynamic moment projection `velMoments` (`velDensity`, `velMeanVelocity`, `velTemperature`),
the parallel-axis temperature identity, the projection--lifting inverse `velMoments_maxwellian`,
the Bhatnagar--Gross--Krook (BGK) relaxation operator `bgkOperator` with mass, momentum, and
kinetic-energy conservation, the BGK Boltzmann H-theorem `integral_bgkOperator_mul_log_le_zero`,
equilibrium characterization, Chapman--Enskog moment preservation, and concrete 3D witnesses.

## Main declarations

- Parametric Maxwellian: `maxwellian`, `maxwellian_def`, `maxwellian_apply`,
  `maxwellian_zero_density`, `maxwellian_nonneg`, `maxwellian_pos`, `maxwellian_at_mean`,
  `continuous_maxwellian`.
- Gaussian integrability and velocity moments: `integrable_maxwellian`,
  `integrable_smul_maxwellian`, `integrable_norm_sq_mul_maxwellian`,
  `integrable_sub_norm_sq_mul_maxwellian`, `integrable_coord_mul_maxwellian`,
  `integrable_coord_mul_coord_mul_maxwellian`, `integrable_coord_mul_norm_sq_mul_maxwellian`,
  `integral_maxwellian`, `integral_sub_smul_maxwellian`, `integral_smul_maxwellian`,
  `integral_coord_mul_maxwellian`, `integral_sub_norm_sq_mul_maxwellian`,
  `integral_norm_sq_mul_maxwellian`, `integral_coord_mul_coord_mul_maxwellian`,
  `integral_coord_mul_norm_sq_mul_maxwellian`, `integral_smul_norm_sq_mul_maxwellian`.
- Moment projection and Maxwellian lifting: `velDensity`, `velDensity_def`, `velDensity_apply`,
  `velMeanVelocity`, `velMeanVelocity_def`, `velMeanVelocity_apply`, `velTemperature`,
  `velTemperature_def`, `velTemperature_apply`, `velMoments`, `velMoments_def`, `velMoments_apply`,
  `integral_sub_norm_sq_mul_eq`, `velTemperature_eq_of_ne_zero`, `velDensity_maxwellian`,
  `velMeanVelocity_maxwellian`, `velTemperature_maxwellian`, `velMoments_maxwellian`,
  `associatedMaxwellian`, `associatedMaxwellian_def`, `associatedMaxwellian_apply`,
  `velMoments_associatedMaxwellian`, `associatedMaxwellian_maxwellian`,
  `associatedMaxwellian_idempotent`.
- BGK collision operator, conservation, H-theorem, and Chapman--Enskog expansion:
  `bgkOperator`, `bgkOperator_def`, `bgkOperator_apply`, `bgkOperator_zero_tau`,
  `integral_bgkOperator_eq_zero`, `integral_smul_bgkOperator_eq_zero`,
  `integral_norm_sq_mul_bgkOperator_eq_zero`, `sub_mul_log_div_nonpos`,
  `sub_mul_log_div_eq_zero_iff`, `log_maxwellian_eq`, `integrable_bgkOperator_mul_log_maxwellian`,
  `integral_bgkOperator_mul_log_maxwellian_eq_zero`, `integral_bgkOperator_mul_log_le_zero`,
  `bgkOperator_eq_zero_iff`, `bgkOperator_maxwellian`, `chapmanEnskogApprox`,
  `chapmanEnskogApprox_def`, `chapmanEnskogApprox_apply`, `chapmanEnskogApprox_zero_order`,
  `velMoments_chapmanEnskogApprox`.
- Non-vacuity and sharpness witnesses: `equilibriumWitnessVel`, `equilibriumWitnessState`,
  `velMoments_equilibriumWitnessState`, `bgkOperator_equilibriumWitnessState`, `twoBeamMixture`,
  `velDensity_twoBeamMixture`, `velMeanVelocity_twoBeamMixture`, `velTemperature_twoBeamMixture`,
  `velMoments_twoBeamMixture`, `bgkOperator_twoBeamMixture_ne_zero`,
  `bgkOperator_twoBeamMixture_zero_tau`, `velMoments_maxwellian_zero_temp`.

## References

* Tino Laidin, Thomas Rey, *A Parareal in time numerical method for the collisional Vlasov
  equation in the hyperbolic scaling*, arXiv:2502.02704 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace KineticTransport

/-! ### 1. Parametric $d$-dimensional Maxwellian equilibrium -/

section MaxwellianDef

/-- The parametric $d$-dimensional Maxwellian equilibrium with density `ρ`, mean velocity `u`, and
temperature `θ`: `M_{ρ,u,θ}(v) = ρ / (2 π θ)^{d/2} * exp (-‖v - u‖^2 / (2 θ))`. -/
def maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ))

/-- Function-level unfolding lemma for `maxwellian`. -/
theorem maxwellian_def (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    maxwellian d ρ u θ = fun v ↦
      ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) :=
  rfl

/-- Pointwise evaluation lemma for `maxwellian`. -/
@[simp, grind =]
theorem maxwellian_apply (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    maxwellian d ρ u θ v =
      ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2) * Real.exp (-‖v - u‖ ^ 2 / (2 * θ)) :=
  rfl

/-- A Maxwellian with zero density vanishes identically. -/
@[grind =]
theorem maxwellian_zero_density (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : maxwellian d 0 u θ v = 0 := by
  simp [maxwellian_apply]

/-- Nonnegativity of `maxwellian` for nonnegative density `ρ ≥ 0` and positive temperature
`θ > 0`. -/
theorem maxwellian_nonneg (d : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ maxwellian d ρ u θ v := by
  rw [maxwellian_apply]
  positivity

/-- Strict positivity of `maxwellian` for positive density `ρ > 0` and positive temperature
`θ > 0`. -/
theorem maxwellian_pos (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (v : EuclideanSpace ℝ (Fin d)) :
    0 < maxwellian d ρ u θ v := by
  rw [maxwellian_apply]
  positivity

/-- Value of `maxwellian` at the mean velocity `v = u`. -/
@[grind =]
theorem maxwellian_at_mean (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    maxwellian d ρ u θ u = ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by
  simp [maxwellian_apply]

/-- Continuity of `maxwellian d ρ u θ` in velocity for any nonzero temperature `θ ≠ 0`. -/
theorem continuous_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : θ ≠ 0) : Continuous (maxwellian d ρ u θ) := by
  rw [maxwellian_def]
  refine Continuous.mul continuous_const (Real.continuous_exp.comp ?_)
  exact ((continuous_id.sub continuous_const).norm.pow 2).neg.div
    continuous_const (fun _ ↦ mul_ne_zero two_ne_zero hθ)

end MaxwellianDef

/-! ### 2. Exact Gaussian integrability and velocity moments -/

section GaussianMoments

private lemma sum_smul_single_apply {d : ℕ} (c : Fin d → ℝ) (j : Fin d) :
    (∑ i : Fin d, c i • EuclideanSpace.single i (1 : ℝ)) j = c j := by
  simp [Pi.single_apply]

private lemma smul_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    r • v = ∑ i : Fin d, (v i * r) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  rw [sum_smul_single_apply, PiLp.smul_apply, smul_eq_mul, mul_comm]

private lemma integral_add₄ {d : ℕ} {f₁ f₂ f₃ f₄ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    ∫ v, f₁ v + f₂ v + f₃ v + f₄ v =
      (∫ v, f₁ v) + (∫ v, f₂ v) + (∫ v, f₃ v) + (∫ v, f₄ v) := by
  have h₁₂ : Integrable (fun v ↦ f₁ v + f₂ v) := h₁.add h₂
  have h₁₂₃ : Integrable (fun v ↦ f₁ v + f₂ v + f₃ v) := h₁₂.add h₃
  rw [integral_add h₁₂₃ h₄, integral_add h₁₂ h₃, integral_add h₁ h₂]

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hk).congr_fun
      (fun x _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  have hIoi' : IntegrableOn (fun x : ℝ ↦ (-1 : ℝ) ^ k * (x ^ k * Real.exp (-b * x ^ 2))) (Ioi 0) :=
    hIoi.const_mul ((-1 : ℝ) ^ k)
  exact hIoi'.congr_fun (fun x _ ↦ by dsimp only; ring_nf) measurableSet_Ioi

private lemma integrable_pow_mul_exp_neg_sq_div {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-x ^ 2 / (2 * θ))) := by
  have hb : 0 < (2 * θ)⁻¹ := inv_pos.mpr (mul_pos two_pos hθ)
  refine (integrable_pow_mul_exp_neg_mul_sq hb k).congr (Eventually.of_forall fun x ↦ ?_)
  ring_nf

private lemma integral_exp_neg_sq_div {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, Real.exp (-x ^ 2 / (2 * θ)) = √(2 * Real.pi * θ) := by
  have h := integral_gaussian (2 * θ)⁻¹
  rw [show (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * θ))) =
      fun x ↦ Real.exp (-(2 * θ)⁻¹ * x ^ 2) by ext x; ring_nf, h]
  congr 1
  field_simp

private lemma integral_odd_pow_mul_exp_neg_sq_div (θ : ℝ) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-x ^ 2 / (2 * θ)) = 0 := by
  have h := integral_neg_eq_self
    (fun x : ℝ ↦ x ^ (2 * m + 1) * Real.exp (-x ^ 2 / (2 * θ))) volume
  have hneg : (fun x : ℝ ↦ (-x) ^ (2 * m + 1) * Real.exp (-(-x) ^ 2 / (2 * θ))) =
      fun x : ℝ ↦ -(x ^ (2 * m + 1) * Real.exp (-x ^ 2 / (2 * θ))) := by
    ext x
    rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩, neg_sq]
    ring
  rw [hneg, integral_neg] at h
  linarith

private lemma integral_sq_mul_exp_neg_sq_div {θ : ℝ} (hθ : 0 < θ) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / (2 * θ)) = θ * √(2 * Real.pi * θ) := by
  have h0 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * θ))) := by
    simpa using integrable_pow_mul_exp_neg_sq_div hθ 0
  have h1 : Integrable (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / (2 * θ))) := by
    simpa using integrable_pow_mul_exp_neg_sq_div hθ 1
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2 / (2 * θ))) :=
    integrable_pow_mul_exp_neg_sq_div hθ 2
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t * Real.exp (-t ^ 2 / (2 * θ)))
      (Real.exp (-x ^ 2 / (2 * θ)) - θ⁻¹ * (x ^ 2 * Real.exp (-x ^ 2 / (2 * θ)))) x := by
    intro x
    have hd := (hasDerivAt_id x).mul (((hasDerivAt_pow 2 x).neg.div_const (2 * θ)).exp)
    refine hd.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hθ.ne']
    ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (h0.sub (h2.const_mul θ⁻¹)) h1
  rw [integral_sub h0 (h2.const_mul θ⁻¹), integral_const_mul, integral_exp_neg_sq_div hθ] at hzero
  have hθ0 : θ ≠ 0 := hθ.ne'
  field_simp at hzero ⊢
  linarith

private def gaussianMonomial {d : ℕ} (θ : ℝ) (p : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, (v k) ^ (p k) * Real.exp (-(v k) ^ 2 / (2 * θ))

private lemma gaussianMonomial_eq_mul_exp {d : ℕ} (θ : ℝ) (p : Fin d → ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gaussianMonomial θ p v =
      (∏ k : Fin d, (v k) ^ (p k)) * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
  rw [gaussianMonomial, Finset.prod_mul_distrib]
  congr 1
  rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div]

private lemma gaussianMonomial_zero {d : ℕ} (θ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    gaussianMonomial θ 0 v = Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
  simp [gaussianMonomial_eq_mul_exp]

private lemma prod_pow_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) (a : ℕ) :
    (∏ k : Fin d, (v k) ^ ((Pi.single i a : Fin d → ℕ) k)) = (v i) ^ a := by
  rw [Finset.prod_eq_single (f := fun k : Fin d ↦ (v k) ^ ((Pi.single i a : Fin d → ℕ) k))
    i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), Pi.single_eq_same]

private lemma gaussianMonomial_single {d : ℕ} (θ : ℝ) (i : Fin d) (a : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gaussianMonomial θ (Pi.single i a) v = (v i) ^ a * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
  rw [gaussianMonomial_eq_mul_exp, prod_pow_single]

private lemma gaussianMonomial_single_add_single {d : ℕ} (θ : ℝ) (i j : Fin d) (a b : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    gaussianMonomial θ (Pi.single i a + Pi.single j b) v =
      (v i) ^ a * (v j) ^ b * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
  rw [gaussianMonomial_eq_mul_exp]
  have hprod : (∏ k : Fin d, (v k) ^ ((Pi.single i a + Pi.single j b : Fin d → ℕ) k)) =
      (v i) ^ a * (v j) ^ b := by
    simp_rw [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_single]
  rw [hprod]

private lemma integrable_gaussianMonomial {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (p : Fin d → ℕ) :
    Integrable (gaussianMonomial θ p) := by
  let g : (Fin d → ℝ) → ℝ :=
    fun x ↦ ∏ k : Fin d, (x k) ^ (p k) * Real.exp (-(x k) ^ 2 / (2 * θ))
  have hg : Integrable g :=
    Integrable.fintype_prod fun k ↦ integrable_pow_mul_exp_neg_sq_div hθ (p k)
  exact ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr hg

private lemma integral_gaussianMonomial {d : ℕ} (θ : ℝ) (p : Fin d → ℕ) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ p v =
      ∏ k : Fin d, ∫ x : ℝ, x ^ (p k) * Real.exp (-x ^ 2 / (2 * θ)) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun x : Fin d → ℝ ↦ ∏ k : Fin d, (x k) ^ (p k) * Real.exp (-(x k) ^ 2 / (2 * θ)))
  change ∫ v : EuclideanSpace ℝ (Fin d),
    (fun x : Fin d → ℝ ↦ ∏ k : Fin d, (x k) ^ (p k) * Real.exp (-(x k) ^ 2 / (2 * θ)))
      ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v) = _
  rw [hmp]
  exact MeasureTheory.integral_fintype_prod_volume_eq_prod
    (fun k (x : ℝ) ↦ x ^ (p k) * Real.exp (-x ^ 2 / (2 * θ)))

private lemma normFactor_eq_prod {d : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    (2 * Real.pi * θ) ^ ((d : ℝ) / 2) = ∏ _ : Fin d, √(2 * Real.pi * θ) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

private lemma integral_gaussianMonomial_zero {d : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ 0 v =
      (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by
  rw [integral_gaussianMonomial θ, normFactor_eq_prod hθ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simpa using integral_exp_neg_sq_div hθ

private lemma integral_gaussianMonomial_eq_zero_of_odd {d : ℕ} (θ : ℝ)
    (p : Fin d → ℕ) (i : Fin d) (m : ℕ) (hp : p i = 2 * m + 1) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ p v = 0 := by
  rw [integral_gaussianMonomial θ]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [hp]
  exact integral_odd_pow_mul_exp_neg_sq_div θ m

private lemma integral_gaussianMonomial_single_two {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (i : Fin d) :
    ∫ v : EuclideanSpace ℝ (Fin d), gaussianMonomial θ (Pi.single i 2) v =
      θ * (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by
  rw [integral_gaussianMonomial θ, normFactor_eq_prod hθ,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.single_eq_same, integral_sq_mul_exp_neg_sq_div hθ]
  rw [mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  simp [Pi.single_eq_of_ne hki, integral_exp_neg_sq_div hθ]

private lemma integrable_iff_add_right {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (F : EuclideanSpace ℝ (Fin d) → E) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable F ↔ Integrable (fun v ↦ F (v + u)) :=
  ((measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) u).integrable_comp_emb
    (Homeomorph.addRight u).measurableEmbedding).symm

private lemma maxwellian_add_mean (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    maxwellian d ρ u θ (v + u) =
      (ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)) * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
  simp [maxwellian_apply]

/-- Integrability of `maxwellian d ρ u θ` on `EuclideanSpace ℝ (Fin d)` for `θ > 0`. -/
theorem integrable_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) : Integrable (maxwellian d ρ u θ) := by
  rw [integrable_iff_add_right _ u]
  simp_rw [maxwellian_add_mean, ← gaussianMonomial_zero θ]
  exact (integrable_gaussianMonomial hθ 0).const_mul _

/-- Integrability of `v ↦ v i * maxwellian d ρ u θ v` on `EuclideanSpace ℝ (Fin d)`
for `θ > 0`. -/
theorem integrable_coord_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (i : Fin d) :
    Integrable (fun v ↦ v i * maxwellian d ρ u θ v) := by
  rw [integrable_iff_add_right _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (v + u) i * maxwellian d ρ u θ (v + u)) =
      fun v ↦ c * gaussianMonomial θ (Pi.single i 1) v +
        (u i * c) * gaussianMonomial θ 0 v := by
    ext v
    rw [PiLp.add_apply, maxwellian_add_mean, gaussianMonomial_single, gaussianMonomial_zero,
      pow_one]
    ring
  rw [heq]
  exact ((integrable_gaussianMonomial hθ (Pi.single i 1)).const_mul c).add
    ((integrable_gaussianMonomial hθ (0 : Fin d → ℕ)).const_mul (u i * c))

/-- Integrability of `v ↦ maxwellian d ρ u θ v • v` on `EuclideanSpace ℝ (Fin d)` for `θ > 0`. -/
theorem integrable_smul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun v ↦ maxwellian d ρ u θ v • v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ maxwellian d ρ u θ v • v) =
      fun v ↦ ∑ i : Fin d, (v i * maxwellian d ρ u θ v) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun v ↦ smul_eq_sum_single v (maxwellian d ρ u θ v)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_mul_maxwellian d ρ u hθ i).smul_const _

/-- Integrability of `v ↦ ‖v - u‖ ^ 2 * maxwellian d ρ u θ v` on `EuclideanSpace ℝ (Fin d)`
for `θ > 0`. -/
theorem integrable_sub_norm_sq_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun v ↦ ‖v - u‖ ^ 2 * maxwellian d ρ u θ v) := by
  rw [integrable_iff_add_right _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖(v + u) - u‖ ^ 2 * maxwellian d ρ u θ (v + u)) =
      fun v ↦ ∑ i : Fin d, c * gaussianMonomial θ (Pi.single i 2) v := by
    ext v
    rw [add_sub_cancel_right, maxwellian_add_mean]
    simp_rw [gaussianMonomial_single]
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_gaussianMonomial hθ (Pi.single i 2)).const_mul c

/-- Integrability of `v ↦ ‖v‖ ^ 2 * maxwellian d ρ u θ v` on `EuclideanSpace ℝ (Fin d)`
for `θ > 0`. -/
theorem integrable_norm_sq_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * maxwellian d ρ u θ v) := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * maxwellian d ρ u θ v) =
      fun v ↦ ‖v - u‖ ^ 2 * maxwellian d ρ u θ v +
        2 * ∑ i : Fin d, u i * (v i * maxwellian d ρ u θ v) -
        ‖u‖ ^ 2 * maxwellian d ρ u θ v := by
    ext v
    have hsq : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪v, u⟫_ℝ - ‖u‖ ^ 2 := by
      have h := norm_sub_sq_real v u
      linarith
    rw [hsq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  refine ((integrable_sub_norm_sq_mul_maxwellian d ρ u hθ).add ?_).sub
    ((integrable_maxwellian d ρ u hθ).const_mul _)
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_mul_maxwellian d ρ u hθ i).const_mul (u i)).const_mul 2

/-- Integrability of `v ↦ v i * v j * maxwellian d ρ u θ v` on `EuclideanSpace ℝ (Fin d)`
for `θ > 0`. -/
theorem integrable_coord_mul_coord_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (i j : Fin d) :
    Integrable (fun v ↦ v i * v j * maxwellian d ρ u θ v) := by
  rw [integrable_iff_add_right _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (v + u) i * (v + u) j * maxwellian d ρ u θ (v + u)) =
      fun v ↦ c * gaussianMonomial θ (Pi.single i 1 + Pi.single j 1) v +
        (u i * c) * gaussianMonomial θ (Pi.single j 1) v +
        (u j * c) * gaussianMonomial θ (Pi.single i 1) v +
        (u i * u j * c) * gaussianMonomial θ 0 v := by
    ext v
    rw [PiLp.add_apply, PiLp.add_apply, maxwellian_add_mean, gaussianMonomial_single_add_single,
      gaussianMonomial_single, gaussianMonomial_single, gaussianMonomial_zero, pow_one, pow_one]
    ring
  rw [heq]
  exact ((((integrable_gaussianMonomial hθ (Pi.single i 1 + Pi.single j 1)).const_mul c).add
    ((integrable_gaussianMonomial hθ (Pi.single j 1)).const_mul (u i * c))).add
    ((integrable_gaussianMonomial hθ (Pi.single i 1)).const_mul (u j * c))).add
    ((integrable_gaussianMonomial hθ (0 : Fin d → ℕ)).const_mul (u i * u j * c))

/-- Integrability of `v ↦ v i * ‖v‖ ^ 2 * maxwellian d ρ u θ v` on `EuclideanSpace ℝ (Fin d)`
for `θ > 0`. -/
theorem integrable_coord_mul_norm_sq_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (i : Fin d) :
    Integrable (fun v ↦ v i * ‖v‖ ^ 2 * maxwellian d ρ u θ v) := by
  rw [integrable_iff_add_right _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (v + u) i * ‖v + u‖ ^ 2 * maxwellian d ρ u θ (v + u)) =
      fun v ↦ ∑ j : Fin d, ((c * gaussianMonomial θ (Pi.single i 1 + Pi.single j 2) v +
        (2 * u j * c) * gaussianMonomial θ (Pi.single i 1 + Pi.single j 1) v +
        ((u j) ^ 2 * c) * gaussianMonomial θ (Pi.single i 1) v +
        (u i * c) * gaussianMonomial θ (Pi.single j 2) v) +
        ((2 * u i * u j * c) * gaussianMonomial θ (Pi.single j 1) v +
        (u i * (u j) ^ 2 * c) * gaussianMonomial θ 0 v)) := by
    ext v
    rw [PiLp.add_apply, EuclideanSpace.real_norm_sq_eq, maxwellian_add_mean, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.add_apply, gaussianMonomial_single_add_single, gaussianMonomial_single_add_single,
      gaussianMonomial_single, gaussianMonomial_single, gaussianMonomial_single,
      gaussianMonomial_zero, pow_one]
    ring
  rw [heq]
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have i1 := (integrable_gaussianMonomial hθ (Pi.single i 1 + Pi.single j 2)).const_mul c
  have i2 := (integrable_gaussianMonomial hθ (Pi.single i 1 + Pi.single j 1)).const_mul
    (2 * u j * c)
  have i3 := (integrable_gaussianMonomial hθ (Pi.single i 1)).const_mul ((u j) ^ 2 * c)
  have i4 := (integrable_gaussianMonomial hθ (Pi.single j 2)).const_mul (u i * c)
  have i5 := (integrable_gaussianMonomial hθ (Pi.single j 1)).const_mul (2 * u i * u j * c)
  have i6 := (integrable_gaussianMonomial hθ (0 : Fin d → ℕ)).const_mul (u i * (u j) ^ 2 * c)
  exact (((i1.add i2).add i3).add i4).add (i5.add i6)

/-- Total mass of `maxwellian d ρ u θ` equals `ρ` for `θ > 0`. -/
theorem integral_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) : ∫ v, maxwellian d ρ u θ v = ρ := by
  rw [← integral_add_right_eq_self _ u]
  simp_rw [maxwellian_add_mean, ← gaussianMonomial_zero θ, integral_const_mul,
    integral_gaussianMonomial_zero hθ]
  have hpos : (0 : ℝ) < (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by positivity
  exact div_mul_cancel₀ ρ hpos.ne'

/-- First centered velocity moment `∫ v, maxwellian d ρ u θ v • (v - u) = 0` for `θ > 0`. -/
theorem integral_sub_smul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) : ∫ v, maxwellian d ρ u θ v • (v - u) = 0 := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ maxwellian d ρ u θ v • (v - u)) =
      fun v ↦ ∑ i : Fin d, ((v - u) i * maxwellian d ρ u θ v) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun v ↦ smul_eq_sum_single (v - u) (maxwellian d ρ u θ v)
  have h0_pt : ∀ (i : Fin d) (v : EuclideanSpace ℝ (Fin d)),
      ((v + u) - u) i * maxwellian d ρ u θ (v + u) =
        (ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)) * gaussianMonomial θ (Pi.single i 1) v := by
    intro i v
    rw [add_sub_cancel_right, maxwellian_add_mean, gaussianMonomial_single, pow_one]
    ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ ?_]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_smul_const, ← integral_add_right_eq_self _ u]
    simp_rw [h0_pt i]
    rw [integral_const_mul,
      integral_gaussianMonomial_eq_zero_of_odd θ (Pi.single i 1) i 0 (by simp)]
    simp
  · rw [integrable_iff_add_right _ u]
    simp_rw [h0_pt i]
    exact ((integrable_gaussianMonomial hθ (Pi.single i 1)).const_mul _).smul_const _

/-- First coordinate velocity moment `∫ v, v i * maxwellian d ρ u θ v = ρ * u i` for `θ > 0`. -/
theorem integral_coord_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (i : Fin d) :
    ∫ v, v i * maxwellian d ρ u θ v = ρ * u i := by
  rw [← integral_add_right_eq_self _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (v + u) i * maxwellian d ρ u θ (v + u)) =
      fun v ↦ c * gaussianMonomial θ (Pi.single i 1) v +
        (u i * c) * gaussianMonomial θ 0 v := by
    ext v
    rw [PiLp.add_apply, maxwellian_add_mean, gaussianMonomial_single, gaussianMonomial_zero,
      pow_one]
    ring
  rw [heq, integral_add ((integrable_gaussianMonomial hθ (Pi.single i 1)).const_mul c)
    ((integrable_gaussianMonomial hθ (0 : Fin d → ℕ)).const_mul (u i * c)), integral_const_mul,
    integral_const_mul, integral_gaussianMonomial_eq_zero_of_odd θ (Pi.single i 1) i 0 (by simp),
    integral_gaussianMonomial_zero hθ]
  have hpos : (0 : ℝ) < (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by positivity
  simp only [mul_zero, zero_add, c]
  field_simp [hpos.ne']

/-- First vector velocity moment `∫ v, maxwellian d ρ u θ v • v = ρ • u` for `θ > 0`. -/
theorem integral_smul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) : ∫ v, maxwellian d ρ u θ v • v = ρ • u := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ maxwellian d ρ u θ v • v) =
      fun v ↦ ∑ i : Fin d, (v i * maxwellian d ρ u θ v) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun v ↦ smul_eq_sum_single v (maxwellian d ρ u θ v)
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_mul_maxwellian d ρ u hθ i).smul_const _]
  simp_rw [integral_smul_const]
  ext j
  rw [sum_smul_single_apply, integral_coord_mul_maxwellian d ρ u hθ j, PiLp.smul_apply, smul_eq_mul]

/-- Second centered velocity moment `∫ v, ‖v - u‖ ^ 2 * maxwellian d ρ u θ v = d * ρ * θ`
for `θ > 0`. -/
theorem integral_sub_norm_sq_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ v, ‖v - u‖ ^ 2 * maxwellian d ρ u θ v = (d : ℝ) * ρ * θ := by
  rw [← integral_add_right_eq_self _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖(v + u) - u‖ ^ 2 * maxwellian d ρ u θ (v + u)) =
      fun v ↦ ∑ i : Fin d, c * gaussianMonomial θ (Pi.single i 2) v := by
    ext v
    rw [add_sub_cancel_right, maxwellian_add_mean]
    simp_rw [gaussianMonomial_single]
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_gaussianMonomial hθ (Pi.single i 2)).const_mul c]
  simp_rw [integral_const_mul, integral_gaussianMonomial_single_two hθ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by positivity
  simp only [c]
  field_simp [hpos.ne']

/-- Second uncentered velocity moment `∫ v, ‖v‖ ^ 2 * maxwellian d ρ u θ v = ρ * (‖u‖ ^ 2 + d * θ)`
for `θ > 0`. -/
theorem integral_norm_sq_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ v, ‖v‖ ^ 2 * maxwellian d ρ u θ v = ρ * (‖u‖ ^ 2 + (d : ℝ) * θ) := by
  let f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ‖v - u‖ ^ 2 * maxwellian d ρ u θ v
  let f2 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v ↦ 2 * ∑ i : Fin d, u i * (v i * maxwellian d ρ u θ v)
  let f3 : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ‖u‖ ^ 2 * maxwellian d ρ u θ v
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * maxwellian d ρ u θ v) =
      fun v ↦ f1 v + f2 v - f3 v := by
    ext v
    have hsq : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * ⟪v, u⟫_ℝ - ‖u‖ ^ 2 := by
      have h := norm_sub_sq_real v u
      linarith
    dsimp only [f1, f2, f3]
    rw [hsq, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hf1 : Integrable f1 := integrable_sub_norm_sq_mul_maxwellian d ρ u hθ
  have hf2 : Integrable f2 :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_mul_maxwellian d ρ u hθ i).const_mul (u i)).const_mul 2
  have hf12 : Integrable (fun v ↦ f1 v + f2 v) := hf1.add hf2
  have hf3 : Integrable f3 := (integrable_maxwellian d ρ u hθ).const_mul _
  rw [heq, integral_sub hf12 hf3, integral_add hf1 hf2]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      (integrable_coord_mul_maxwellian d ρ u hθ i).const_mul (u i),
    integral_const_mul]
  simp_rw [integral_const_mul, integral_coord_mul_maxwellian d ρ u hθ]
  have hux : ∀ x : Fin d, u x * (ρ * u x) = ρ * (u x) ^ 2 := fun x ↦ by ring
  rw [integral_sub_norm_sq_mul_maxwellian d ρ u hθ, integral_maxwellian d ρ u hθ]
  simp_rw [hux]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- Second coordinate-product velocity moment
`∫ v, v i * v j * maxwellian d ρ u θ v = ρ * (u i * u j) + if i = j then ρ * θ else 0`
for `θ > 0`. -/
theorem integral_coord_mul_coord_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (i j : Fin d) :
    ∫ v, v i * v j * maxwellian d ρ u θ v =
      ρ * (u i * u j) + if i = j then ρ * θ else 0 := by
  rw [← integral_add_right_eq_self _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (v + u) i * (v + u) j * maxwellian d ρ u θ (v + u)) =
      fun v ↦ c * gaussianMonomial θ (Pi.single i 1 + Pi.single j 1) v +
        (u i * c) * gaussianMonomial θ (Pi.single j 1) v +
        (u j * c) * gaussianMonomial θ (Pi.single i 1) v +
        (u i * u j * c) * gaussianMonomial θ 0 v := by
    ext v
    rw [PiLp.add_apply, PiLp.add_apply, maxwellian_add_mean, gaussianMonomial_single_add_single,
      gaussianMonomial_single, gaussianMonomial_single, gaussianMonomial_zero, pow_one, pow_one]
    ring
  have h1 := (integrable_gaussianMonomial hθ (Pi.single i 1 + Pi.single j 1)).const_mul c
  have h2 := (integrable_gaussianMonomial hθ (Pi.single j 1)).const_mul (u i * c)
  have h3 := (integrable_gaussianMonomial hθ (Pi.single i 1)).const_mul (u j * c)
  have h4 := (integrable_gaussianMonomial hθ (0 : Fin d → ℕ)).const_mul (u i * u j * c)
  rw [heq, integral_add₄ h1 h2 h3 h4, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_gaussianMonomial_eq_zero_of_odd θ (Pi.single j 1) j 0 (by simp),
    integral_gaussianMonomial_eq_zero_of_odd θ (Pi.single i 1) i 0 (by simp),
    integral_gaussianMonomial_zero hθ]
  have hpos : (0 : ℝ) < (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by positivity
  have hpos_ne : (2 * Real.pi * θ) ^ ((d : ℝ) / 2) ≠ 0 := hpos.ne'
  by_cases hij : i = j
  · subst hij
    rw [← Pi.single_add, integral_gaussianMonomial_single_two hθ i]
    simp only [↓reduceIte, mul_zero, add_zero, c]
    field_simp
    ring
  · have hp : (Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) i = 2 * 0 + 1 := by
      simp [Ne.symm hij]
    rw [integral_gaussianMonomial_eq_zero_of_odd θ _ i 0 hp]
    simp only [hij, ↓reduceIte, mul_zero, zero_add, add_zero, c]
    field_simp

/-- Third coordinate-norm-squared velocity moment
`∫ v, v i * ‖v‖ ^ 2 * maxwellian d ρ u θ v = (ρ * (‖u‖ ^ 2 + d * θ) + 2 * ρ * θ) * u i`
for `θ > 0`. -/
theorem integral_coord_mul_norm_sq_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (i : Fin d) :
    ∫ v, v i * ‖v‖ ^ 2 * maxwellian d ρ u θ v =
      (ρ * (‖u‖ ^ 2 + (d : ℝ) * θ) + 2 * ρ * θ) * u i := by
  rw [← integral_add_right_eq_self _ u]
  set c : ℝ := ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)
  let term1 (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
    c * gaussianMonomial θ (Pi.single i 1 + Pi.single j 2) v +
      (2 * u j * c) * gaussianMonomial θ (Pi.single i 1 + Pi.single j 1) v +
      ((u j) ^ 2 * c) * gaussianMonomial θ (Pi.single i 1) v +
      (u i * c) * gaussianMonomial θ (Pi.single j 2) v
  let term2 (j : Fin d) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (2 * u i * u j * c) * gaussianMonomial θ (Pi.single j 1) v +
      (u i * (u j) ^ 2 * c) * gaussianMonomial θ 0 v
  have h1 : ∀ j : Fin d, Integrable (fun v ↦
      c * gaussianMonomial θ (Pi.single i 1 + Pi.single j 2) v) := fun j ↦
    (integrable_gaussianMonomial hθ (Pi.single i 1 + Pi.single j 2)).const_mul c
  have h2 : ∀ j : Fin d, Integrable (fun v ↦
      (2 * u j * c) * gaussianMonomial θ (Pi.single i 1 + Pi.single j 1) v) := fun j ↦
    (integrable_gaussianMonomial hθ (Pi.single i 1 + Pi.single j 1)).const_mul (2 * u j * c)
  have h3 : ∀ j : Fin d, Integrable (fun v ↦
      ((u j) ^ 2 * c) * gaussianMonomial θ (Pi.single i 1) v) := fun j ↦
    (integrable_gaussianMonomial hθ (Pi.single i 1)).const_mul ((u j) ^ 2 * c)
  have h4 : ∀ j : Fin d, Integrable (fun v ↦
      (u i * c) * gaussianMonomial θ (Pi.single j 2) v) := fun j ↦
    (integrable_gaussianMonomial hθ (Pi.single j 2)).const_mul (u i * c)
  have h5 : ∀ j : Fin d, Integrable (fun v ↦
      (2 * u i * u j * c) * gaussianMonomial θ (Pi.single j 1) v) := fun j ↦
    (integrable_gaussianMonomial hθ (Pi.single j 1)).const_mul (2 * u i * u j * c)
  have h6 : ∀ j : Fin d, Integrable (fun v ↦
      (u i * (u j) ^ 2 * c) * gaussianMonomial θ 0 v) := fun j ↦
    (integrable_gaussianMonomial hθ (0 : Fin d → ℕ)).const_mul (u i * (u j) ^ 2 * c)
  have hterm1 : ∀ j : Fin d, Integrable (term1 j) := fun j ↦
    (((h1 j).add (h2 j)).add (h3 j)).add (h4 j)
  have hterm2 : ∀ j : Fin d, Integrable (term2 j) := fun j ↦
    (h5 j).add (h6 j)
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦
        (v + u) i * ‖v + u‖ ^ 2 * maxwellian d ρ u θ (v + u)) =
      fun v ↦ ∑ j : Fin d, (term1 j v + term2 j v) := by
    ext v
    rw [PiLp.add_apply, EuclideanSpace.real_norm_sq_eq, maxwellian_add_mean, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term1, term2]
    rw [PiLp.add_apply, gaussianMonomial_single_add_single, gaussianMonomial_single_add_single,
      gaussianMonomial_single, gaussianMonomial_single, gaussianMonomial_single,
      gaussianMonomial_zero, pow_one]
    ring
  rw [heq, integral_finsetSum Finset.univ fun j _ ↦ ?_]
  swap
  · exact (hterm1 j).add (hterm2 j)
  have hpos : (0 : ℝ) < (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by positivity
  have hpos_ne : (2 * Real.pi * θ) ^ ((d : ℝ) / 2) ≠ 0 := hpos.ne'
  have hterm_val : ∀ j : Fin d, ∫ v, term1 j v + term2 j v =
      (if i = j then 2 * ρ * θ * u i else 0) + u i * ρ * θ + u i * (u j) ^ 2 * ρ := by
    intro j
    rw [integral_add (hterm1 j) (hterm2 j)]
    dsimp only [term1, term2]
    rw [integral_add₄ (h1 j) (h2 j) (h3 j) (h4 j), integral_add (h5 j) (h6 j)]
    simp only [integral_const_mul, integral_gaussianMonomial_single_two hθ,
      integral_gaussianMonomial_zero hθ]
    rw [integral_gaussianMonomial_eq_zero_of_odd θ (Pi.single i 1) i 0 (by simp),
      integral_gaussianMonomial_eq_zero_of_odd θ (Pi.single j 1) j 0 (by simp)]
    have h12 : ∫ v, gaussianMonomial θ (Pi.single i 1 + Pi.single j 2) v = 0 := by
      by_cases hij : i = j
      · subst hij
        exact integral_gaussianMonomial_eq_zero_of_odd θ _ i 1 (by simp)
      · exact integral_gaussianMonomial_eq_zero_of_odd θ _ i 0 (by simp [Ne.symm hij])
    rw [h12]
    by_cases hij : i = j
    · subst hij
      rw [← Pi.single_add, integral_gaussianMonomial_single_two hθ i]
      simp only [↓reduceIte, mul_zero, zero_add, add_zero, c]
      field_simp
    · have hp : (Pi.single i 1 + Pi.single j 1 : Fin d → ℕ) i = 2 * 0 + 1 := by
        simp [Ne.symm hij]
      rw [integral_gaussianMonomial_eq_zero_of_odd θ _ i 0 hp]
      simp only [hij, ↓reduceIte, mul_zero, zero_add, add_zero, c]
      field_simp
  have hux : ∀ x : Fin d, u i * (u x) ^ 2 * ρ = (u i * ρ) * (u x) ^ 2 := fun x ↦ by ring
  simp_rw [hterm_val, Finset.sum_add_distrib, hux]
  rw [Finset.sum_ite_eq Finset.univ i, ite_eq_left (Finset.mem_univ _), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  ring

/-- Third vector velocity moment
`∫ v, (‖v‖ ^ 2 * maxwellian d ρ u θ v) • v = (ρ * (‖u‖ ^ 2 + d * θ) + 2 * ρ * θ) • u`
for `θ > 0`. -/
theorem integral_smul_norm_sq_mul_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) :
    ∫ v, (‖v‖ ^ 2 * maxwellian d ρ u θ v) • v =
      (ρ * (‖u‖ ^ 2 + (d : ℝ) * θ) + 2 * ρ * θ) • u := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ (‖v‖ ^ 2 * maxwellian d ρ u θ v) • v) =
      fun v ↦ ∑ i : Fin d,
        (v i * ‖v‖ ^ 2 * maxwellian d ρ u θ v) • EuclideanSpace.single i (1 : ℝ) := by
    ext v j
    rw [smul_eq_sum_single]
    simp [mul_comm, mul_assoc]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦
    (integrable_coord_mul_norm_sq_mul_maxwellian d ρ u hθ i).smul_const _]
  simp_rw [integral_smul_const]
  ext j
  rw [sum_smul_single_apply, integral_coord_mul_norm_sq_mul_maxwellian d ρ u hθ j,
    PiLp.smul_apply, smul_eq_mul]

end GaussianMoments

/-! ### 3. Hydrodynamic moment projection and Maxwellian lifting -/

section MomentProjection

/-- Hydrodynamic mass density `ρ[f] = ∫ v, f v` of a velocity distribution `f`. -/
def velDensity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∫ v, f v

/-- Unfolding lemma for `velDensity`. -/
theorem velDensity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velDensity f = ∫ v, f v := rfl

/-- Pointwise evaluation lemma for `velDensity`. -/
@[simp, grind =]
theorem velDensity_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velDensity f = ∫ v, f v := rfl

/-- Hydrodynamic mean velocity `u[f] = (ρ[f])⁻¹ • ∫ v, f v • v` of a velocity distribution `f`. -/
def velMeanVelocity {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (velDensity f)⁻¹ • ∫ v, f v • v

/-- Unfolding lemma for `velMeanVelocity`. -/
theorem velMeanVelocity_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velMeanVelocity f = (velDensity f)⁻¹ • ∫ v, f v • v := rfl

/-- Pointwise evaluation lemma for `velMeanVelocity`. -/
@[simp, grind =]
theorem velMeanVelocity_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velMeanVelocity f = (velDensity f)⁻¹ • ∫ v, f v • v := rfl

/-- Hydrodynamic temperature `θ[f] = (d * ρ[f])⁻¹ * ∫ v, ‖v - u[f]‖ ^ 2 * f v` of a velocity
distribution `f` in dimension `d`. -/
def velTemperature (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ((d : ℝ) * velDensity f)⁻¹ * ∫ v, ‖v - velMeanVelocity f‖ ^ 2 * f v

/-- Unfolding lemma for `velTemperature`. -/
theorem velTemperature_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velTemperature d f = ((d : ℝ) * velDensity f)⁻¹ * ∫ v, ‖v - velMeanVelocity f‖ ^ 2 * f v :=
  rfl

/-- Pointwise evaluation lemma for `velTemperature`. -/
@[simp, grind =]
theorem velTemperature_apply (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velTemperature d f = ((d : ℝ) * velDensity f)⁻¹ * ∫ v, ‖v - velMeanVelocity f‖ ^ 2 * f v :=
  rfl

/-- Triple of hydrodynamic moments `(ρ[f], u[f], θ[f])` of a velocity distribution `f`. -/
def velMoments (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ℝ × EuclideanSpace ℝ (Fin d) × ℝ :=
  (velDensity f, velMeanVelocity f, velTemperature d f)

/-- Unfolding lemma for `velMoments`. -/
theorem velMoments_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velMoments d f = (velDensity f, velMeanVelocity f, velTemperature d f) := rfl

/-- Pointwise evaluation lemma for `velMoments`. -/
@[simp, grind =]
theorem velMoments_apply (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    velMoments d f = (velDensity f, velMeanVelocity f, velTemperature d f) := rfl

/-- Parallel-axis identity for the second velocity moment around an arbitrary reference velocity
`u : EuclideanSpace ℝ (Fin d)`. -/
theorem integral_sub_norm_sq_mul_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hvf : Integrable (fun v ↦ f v • v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ v, ‖v - u‖ ^ 2 * f v =
      (∫ v, ‖v‖ ^ 2 * f v) - 2 * ⟪∫ v, f v • v, u⟫_ℝ + ‖u‖ ^ 2 * ∫ v, f v := by
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2 * f v) =
      fun v ↦ ‖v‖ ^ 2 * f v - 2 * (innerSL ℝ u) (f v • v) + ‖u‖ ^ 2 * f v := by
    ext v
    rw [norm_sub_sq_real v u, innerSL_apply_apply, inner_smul_right, real_inner_comm u v]
    ring
  have hlin : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (innerSL ℝ u) (f v • v)) :=
    (innerSL ℝ u).integrable_comp hvf
  have hsub : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ‖v‖ ^ 2 * f v - 2 * (innerSL ℝ u) (f v • v)) :=
    hv2f.sub (hlin.const_mul 2)
  rw [heq, integral_add hsub (hf.const_mul _),
    integral_sub hv2f (hlin.const_mul 2), integral_const_mul, integral_const_mul,
    (innerSL ℝ u).integral_comp_comm hvf, innerSL_apply_apply, real_inner_comm]

/-- Parallel-axis formula for the hydrodynamic temperature `velTemperature d f` when
`velDensity f ≠ 0`. -/
theorem velTemperature_eq_of_ne_zero {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hvf : Integrable (fun v ↦ f v • v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hρ : velDensity f ≠ 0) :
    velTemperature d f =
      ((d : ℝ) * velDensity f)⁻¹ * (∫ v, ‖v‖ ^ 2 * f v) -
        (d : ℝ)⁻¹ * ‖velMeanVelocity f‖ ^ 2 := by
  rw [velTemperature_apply, integral_sub_norm_sq_mul_eq hf hvf hv2f (velMeanVelocity f)]
  have hmom : ∫ v, f v • v = velDensity f • velMeanVelocity f := by
    rw [velMeanVelocity_apply, smul_smul, mul_inv_cancel₀ hρ, one_smul]
  rw [hmom, inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [conj_trivial]
  change ((d : ℝ) * velDensity f)⁻¹ *
      ((∫ v, ‖v‖ ^ 2 * f v) - 2 * (velDensity f * ‖velMeanVelocity f‖ ^ 2) +
        ‖velMeanVelocity f‖ ^ 2 * velDensity f) =
    ((d : ℝ) * velDensity f)⁻¹ * (∫ v, ‖v‖ ^ 2 * f v) -
      (d : ℝ)⁻¹ * ‖velMeanVelocity f‖ ^ 2
  by_cases hd : (d : ℝ) = 0
  · simp [hd]
  · field_simp [hd, hρ]
    ring

private lemma integral_norm_sq_mul_eq_of_velMoments {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f) (hvf : Integrable (fun v ↦ f v • v))
    (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hρ : velDensity f ≠ 0) :
    ∫ v, ‖v‖ ^ 2 * f v =
      velDensity f * (‖velMeanVelocity f‖ ^ 2 + (d : ℝ) * velTemperature d f) := by
  have hT := velTemperature_eq_of_ne_zero hf hvf hv2f hρ
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0, hρ] at hT ⊢
  linarith

/-- Hydrodynamic density of `maxwellian d ρ u θ` equals `ρ` for `θ > 0`. -/
theorem velDensity_maxwellian (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) : velDensity (maxwellian d ρ u θ) = ρ :=
  integral_maxwellian d ρ u hθ

/-- Hydrodynamic mean velocity of `maxwellian d ρ u θ` equals `u` for `ρ ≠ 0` and `θ > 0`. -/
theorem velMeanVelocity_maxwellian (d : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) :
    velMeanVelocity (maxwellian d ρ u θ) = u := by
  rw [velMeanVelocity_apply, velDensity_maxwellian d ρ u hθ, integral_smul_maxwellian d ρ u hθ,
    smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Hydrodynamic temperature of `maxwellian d ρ u θ` equals `θ` for `d > 0`, `ρ ≠ 0`, and
`θ > 0`. -/
theorem velTemperature_maxwellian {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) :
    velTemperature d (maxwellian d ρ u θ) = θ := by
  rw [velTemperature_apply, velDensity_maxwellian d ρ u hθ, velMeanVelocity_maxwellian d hρ u hθ,
    integral_sub_norm_sq_mul_maxwellian d ρ u hθ]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0, hρ]

/-- **Projection--lifting inverse**: extracting the hydrodynamic moments of `maxwellian d ρ u θ`
recovers `(ρ, u, θ)` for `d > 0`, `ρ ≠ 0`, and `θ > 0`. -/
theorem velMoments_maxwellian {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) :
    velMoments d (maxwellian d ρ u θ) = (ρ, u, θ) := by
  rw [velMoments_apply, velDensity_maxwellian d ρ u hθ, velMeanVelocity_maxwellian d hρ u hθ,
    velTemperature_maxwellian hd hρ u hθ]

/-- The local Maxwellian `M[f]` associated to a velocity distribution `f`, having the same
hydrodynamic density, mean velocity, and temperature as `f`. -/
def associatedMaxwellian (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  maxwellian d (velDensity f) (velMeanVelocity f) (velTemperature d f)

/-- Function-level unfolding lemma for `associatedMaxwellian`. -/
theorem associatedMaxwellian_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    associatedMaxwellian d f =
      maxwellian d (velDensity f) (velMeanVelocity f) (velTemperature d f) :=
  rfl

/-- Pointwise evaluation lemma for `associatedMaxwellian`. -/
@[simp, grind =]
theorem associatedMaxwellian_apply (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    associatedMaxwellian d f v =
      maxwellian d (velDensity f) (velMeanVelocity f) (velTemperature d f) v :=
  rfl

/-- Moment preservation of `associatedMaxwellian`: `M[f]` has the same hydrodynamic moments as `f`
whenever `d > 0`, `velDensity f ≠ 0`, and `velTemperature d f > 0`. -/
theorem velMoments_associatedMaxwellian {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : velDensity f ≠ 0)
    (hθ : 0 < velTemperature d f) :
    velMoments d (associatedMaxwellian d f) = velMoments d f := by
  rw [associatedMaxwellian_def, velMoments_maxwellian hd hρ (velMeanVelocity f) hθ,
    velMoments_apply]

/-- Every non-degenerate Maxwellian is its own associated Maxwellian. -/
theorem associatedMaxwellian_maxwellian {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) :
    associatedMaxwellian d (maxwellian d ρ u θ) = maxwellian d ρ u θ := by
  rw [associatedMaxwellian_def, velDensity_maxwellian d ρ u hθ,
    velMeanVelocity_maxwellian d hρ u hθ, velTemperature_maxwellian hd hρ u hθ]

/-- Idempotence of the local Maxwellian projection `M[M[f]] = M[f]`. -/
theorem associatedMaxwellian_idempotent {d : ℕ} (hd : 0 < d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : velDensity f ≠ 0)
    (hθ : 0 < velTemperature d f) :
    associatedMaxwellian d (associatedMaxwellian d f) = associatedMaxwellian d f :=
  associatedMaxwellian_maxwellian hd hρ (velMeanVelocity f) hθ

end MomentProjection

/-! ### 4. BGK collision operator, conservation laws, Boltzmann H-theorem, and Chapman--Enskog -/

section BGKCollision

/-- The Bhatnagar--Gross--Krook (BGK) relaxation collision operator
`Q_BGK(f)(v) = (τ / ε) * (M[f](v) - f(v))`. -/
def bgkOperator (d : ℕ) (τ ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (τ / ε) * (associatedMaxwellian d f v - f v)

/-- Function-level unfolding lemma for `bgkOperator`. -/
theorem bgkOperator_def (d : ℕ) (τ ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkOperator d τ ε f = fun v ↦ (τ / ε) * (associatedMaxwellian d f v - f v) :=
  rfl

/-- Pointwise evaluation lemma for `bgkOperator`. -/
@[simp, grind =]
theorem bgkOperator_apply (d : ℕ) (τ ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    bgkOperator d τ ε f v = (τ / ε) * (associatedMaxwellian d f v - f v) :=
  rfl

/-- The BGK operator vanishes when the relaxation rate `τ` is zero. -/
@[simp, grind =]
theorem bgkOperator_zero_tau (d : ℕ) (ε : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkOperator d 0 ε f = 0 := by
  ext v
  simp [bgkOperator_apply]

private lemma integrable_smul_bgkOperator {d : ℕ} (τ ε : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hvf : Integrable (fun v ↦ f v • v)) (hθ : 0 < velTemperature d f) :
    Integrable (fun v ↦ bgkOperator d τ ε f v • v) := by
  have hM : Integrable (fun v ↦ associatedMaxwellian d f v • v) :=
    integrable_smul_maxwellian d (velDensity f) (velMeanVelocity f) hθ
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ bgkOperator d τ ε f v • v) =
      fun v ↦ (τ / ε) • (associatedMaxwellian d f v • v - f v • v) := by
    ext v
    rw [bgkOperator_apply, mul_smul, sub_smul, smul_sub]
  rw [heq]
  exact (hM.sub hvf).smul (τ / ε)

private lemma integrable_norm_sq_mul_bgkOperator {d : ℕ} (τ ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hθ : 0 < velTemperature d f) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * bgkOperator d τ ε f v) := by
  have hM : Integrable (fun v ↦ ‖v‖ ^ 2 * associatedMaxwellian d f v) :=
    integrable_norm_sq_mul_maxwellian d (velDensity f) (velMeanVelocity f) hθ
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * bgkOperator d τ ε f v) =
      fun v ↦ (τ / ε) * (‖v‖ ^ 2 * associatedMaxwellian d f v - ‖v‖ ^ 2 * f v) := by
    ext v
    rw [bgkOperator_apply]
    ring
  rw [heq]
  exact (hM.sub hv2f).const_mul (τ / ε)

/-- **BGK mass conservation**: `∫ v, Q_BGK(f)(v) = 0` whenever `f` is integrable and
`velTemperature d f > 0`. -/
theorem integral_bgkOperator_eq_zero {d : ℕ} (τ ε : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f) (hθ : 0 < velTemperature d f) :
    ∫ v, bgkOperator d τ ε f v = 0 := by
  have hM : Integrable (associatedMaxwellian d f) :=
    integrable_maxwellian d (velDensity f) (velMeanVelocity f) hθ
  simp_rw [bgkOperator_apply]
  rw [integral_const_mul, integral_sub hM hf, associatedMaxwellian_def,
    integral_maxwellian d (velDensity f) (velMeanVelocity f) hθ, velDensity_apply, sub_self,
    mul_zero]

/-- **BGK momentum conservation**: `∫ v, Q_BGK(f)(v) • v = 0` whenever `v ↦ f v • v` is
integrable, `velDensity f ≠ 0`, and `velTemperature d f > 0`. -/
theorem integral_smul_bgkOperator_eq_zero {d : ℕ} (τ ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hvf : Integrable (fun v ↦ f v • v))
    (hρ : velDensity f ≠ 0) (hθ : 0 < velTemperature d f) :
    ∫ v, bgkOperator d τ ε f v • v = 0 := by
  have hM : Integrable (fun v ↦ associatedMaxwellian d f v • v) :=
    integrable_smul_maxwellian d (velDensity f) (velMeanVelocity f) hθ
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ bgkOperator d τ ε f v • v) =
      fun v ↦ (τ / ε) • (associatedMaxwellian d f v • v - f v • v) := by
    ext v
    rw [bgkOperator_apply, mul_smul, sub_smul, smul_sub]
  rw [heq, integral_smul, integral_sub hM hvf, associatedMaxwellian_def,
    integral_smul_maxwellian d (velDensity f) (velMeanVelocity f) hθ, velMeanVelocity_apply,
    smul_smul, mul_inv_cancel₀ hρ, one_smul, sub_self, smul_zero]

/-- **BGK kinetic-energy conservation**: `∫ v, ‖v‖ ^ 2 * Q_BGK(f)(v) = 0` whenever `d > 0`,
`f`, `v ↦ f v • v`, and `v ↦ ‖v‖ ^ 2 * f v` are integrable, `velDensity f ≠ 0`, and
`velTemperature d f > 0`. -/
theorem integral_norm_sq_mul_bgkOperator_eq_zero {d : ℕ} (τ ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 0 < d) (hf : Integrable f)
    (hvf : Integrable (fun v ↦ f v • v)) (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hρ : velDensity f ≠ 0) (hθ : 0 < velTemperature d f) :
    ∫ v, ‖v‖ ^ 2 * bgkOperator d τ ε f v = 0 := by
  have hM : Integrable (fun v ↦ ‖v‖ ^ 2 * associatedMaxwellian d f v) :=
    integrable_norm_sq_mul_maxwellian d (velDensity f) (velMeanVelocity f) hθ
  have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 2 * bgkOperator d τ ε f v) =
      fun v ↦ (τ / ε) * (‖v‖ ^ 2 * associatedMaxwellian d f v - ‖v‖ ^ 2 * f v) := by
    ext v
    rw [bgkOperator_apply]
    ring
  rw [heq, integral_const_mul, integral_sub hM hv2f, associatedMaxwellian_def,
    integral_norm_sq_mul_maxwellian d (velDensity f) (velMeanVelocity f) hθ,
    integral_norm_sq_mul_eq_of_velMoments hd hf hvf hv2f hρ, sub_self, mul_zero]

/-- Elementary logarithmic entropy inequality `(a - b) * log (b / a) ≤ 0` for positive reals
`a, b > 0`. -/
theorem sub_mul_log_div_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (b / a) ≤ 0 := by
  rcases le_total a b with hab | hba
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab)
      (Real.log_nonneg ((one_le_div ha).mpr hab))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba)
      (Real.log_nonpos (div_pos hb ha).le ((div_le_one ha).mpr hba))

/-- Equality characterization in `(a - b) * log (b / a) = 0` for positive reals `a, b > 0`. -/
theorem sub_mul_log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (b / a) = 0 ↔ a = b := by
  rw [mul_eq_zero, sub_eq_zero, Real.log_eq_zero]
  have hdiv_pos : 0 < b / a := div_pos hb ha
  have hdiv_one : b / a = 1 ↔ a = b := by
    rw [div_eq_one_iff_eq ha.ne', eq_comm]
  constructor
  · rintro (rfl | h | h | h)
    · rfl
    · linarith
    · exact hdiv_one.mp h
    · linarith
  · rintro rfl
    exact Or.inl rfl

/-- Logarithmic expansion of a positive Maxwellian into collision invariants `1`, `v`, and
`‖v‖ ^ 2`. -/
theorem log_maxwellian_eq (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (u : EuclideanSpace ℝ (Fin d))
    {θ : ℝ} (hθ : 0 < θ) (v : EuclideanSpace ℝ (Fin d)) :
    Real.log (maxwellian d ρ u θ v) =
      (Real.log (ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2)) - ‖u‖ ^ 2 / (2 * θ)) +
        ⟪v, θ⁻¹ • u⟫_ℝ - (2 * θ)⁻¹ * ‖v‖ ^ 2 := by
  have hc : 0 < ρ / (2 * Real.pi * θ) ^ ((d : ℝ) / 2) := by positivity
  rw [maxwellian_apply, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp,
    norm_sub_sq_real v u, inner_smul_right]
  have hθ0 : θ ≠ 0 := hθ.ne'
  field_simp
  ring

private lemma bgkOperator_mul_log_maxwellian_eq {d : ℕ} (τ ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : 0 < velDensity f) (hθ : 0 < velTemperature d f) :
    (fun v ↦ bgkOperator d τ ε f v * Real.log (associatedMaxwellian d f v)) =
      fun v ↦ (Real.log (velDensity f / (2 * Real.pi * velTemperature d f) ^ ((d : ℝ) / 2)) -
          ‖velMeanVelocity f‖ ^ 2 / (2 * velTemperature d f)) * bgkOperator d τ ε f v +
        (innerSL ℝ ((velTemperature d f)⁻¹ • velMeanVelocity f)) (bgkOperator d τ ε f v • v) -
        (2 * velTemperature d f)⁻¹ * (‖v‖ ^ 2 * bgkOperator d τ ε f v) := by
  ext v
  rw [associatedMaxwellian_apply, log_maxwellian_eq d hρ (velMeanVelocity f) hθ v,
    innerSL_apply_apply]
  simp_rw [real_inner_smul_right, real_inner_smul_left]
  rw [real_inner_comm (velMeanVelocity f) v]
  ring

/-- Integrability of `v ↦ bgkOperator d τ ε f v * log (associatedMaxwellian d f v)`. -/
theorem integrable_bgkOperator_mul_log_maxwellian {d : ℕ} (τ ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f)
    (hvf : Integrable (fun v ↦ f v • v)) (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hρ : 0 < velDensity f) (hθ : 0 < velTemperature d f) :
    Integrable (fun v ↦ bgkOperator d τ ε f v * Real.log (associatedMaxwellian d f v)) := by
  let c₀ : ℝ := Real.log (velDensity f / (2 * Real.pi * velTemperature d f) ^ ((d : ℝ) / 2)) -
    ‖velMeanVelocity f‖ ^ 2 / (2 * velTemperature d f)
  let c₁ : EuclideanSpace ℝ (Fin d) := (velTemperature d f)⁻¹ • velMeanVelocity f
  let c₂ : ℝ := (2 * velTemperature d f)⁻¹
  have h0 : Integrable (fun v ↦ c₀ * bgkOperator d τ ε f v) :=
    (((integrable_maxwellian d (velDensity f) (velMeanVelocity f) hθ).sub hf).const_mul
      (τ / ε)).const_mul c₀
  have h1 : Integrable (fun v ↦ (innerSL ℝ c₁) (bgkOperator d τ ε f v • v)) :=
    (innerSL ℝ c₁).integrable_comp (integrable_smul_bgkOperator τ ε hvf hθ)
  have h2 : Integrable (fun v ↦ c₂ * (‖v‖ ^ 2 * bgkOperator d τ ε f v)) :=
    (integrable_norm_sq_mul_bgkOperator τ ε hv2f hθ).const_mul c₂
  rw [bgkOperator_mul_log_maxwellian_eq τ ε hρ hθ]
  exact (h0.add h1).sub h2

/-- Orthogonality of the BGK collision operator against `log (associatedMaxwellian d f)`:
`∫ v, bgkOperator d τ ε f v * log (associatedMaxwellian d f v) = 0`. -/
theorem integral_bgkOperator_mul_log_maxwellian_eq_zero {d : ℕ} (τ ε : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 0 < d) (hf : Integrable f)
    (hvf : Integrable (fun v ↦ f v • v)) (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hρ : 0 < velDensity f) (hθ : 0 < velTemperature d f) :
    ∫ v, bgkOperator d τ ε f v * Real.log (associatedMaxwellian d f v) = 0 := by
  let c₀ : ℝ := Real.log (velDensity f / (2 * Real.pi * velTemperature d f) ^ ((d : ℝ) / 2)) -
    ‖velMeanVelocity f‖ ^ 2 / (2 * velTemperature d f)
  let c₁ : EuclideanSpace ℝ (Fin d) := (velTemperature d f)⁻¹ • velMeanVelocity f
  let c₂ : ℝ := (2 * velTemperature d f)⁻¹
  have h0 : Integrable (fun v ↦ c₀ * bgkOperator d τ ε f v) :=
    (((integrable_maxwellian d (velDensity f) (velMeanVelocity f) hθ).sub hf).const_mul
      (τ / ε)).const_mul c₀
  have hsmul : Integrable (fun v ↦ bgkOperator d τ ε f v • v) :=
    integrable_smul_bgkOperator τ ε hvf hθ
  have h1 : Integrable (fun v ↦ (innerSL ℝ c₁) (bgkOperator d τ ε f v • v)) :=
    (innerSL ℝ c₁).integrable_comp hsmul
  have h01 : Integrable (fun v ↦
      c₀ * bgkOperator d τ ε f v + (innerSL ℝ c₁) (bgkOperator d τ ε f v • v)) :=
    h0.add h1
  have h2 : Integrable (fun v ↦ c₂ * (‖v‖ ^ 2 * bgkOperator d τ ε f v)) :=
    (integrable_norm_sq_mul_bgkOperator τ ε hv2f hθ).const_mul c₂
  rw [bgkOperator_mul_log_maxwellian_eq τ ε hρ hθ, integral_sub h01 h2, integral_add h0 h1,
    integral_const_mul, (innerSL ℝ c₁).integral_comp_comm hsmul, integral_const_mul,
    integral_bgkOperator_eq_zero τ ε hf hθ,
    integral_smul_bgkOperator_eq_zero τ ε hvf hρ.ne' hθ,
    integral_norm_sq_mul_bgkOperator_eq_zero τ ε hd hf hvf hv2f hρ.ne' hθ]
  simp

/-- **BGK Boltzmann H-Theorem**: for nonnegative relaxation rate `τ ≥ 0`, positive Knudsen scale
`ε > 0`, and positive distribution `f > 0` with finite positive density and temperature and finite
entropy production integrals, `∫ v, bgkOperator d τ ε f v * Real.log (f v) ≤ 0`. -/
theorem integral_bgkOperator_mul_log_le_zero {d : ℕ} {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 0 < d) (hρ : 0 < velDensity f)
    (hθ : 0 < velTemperature d f) (hf_pos : ∀ v, 0 < f v) (hf : Integrable f)
    (hvf : Integrable (fun v ↦ f v • v)) (hv2f : Integrable (fun v ↦ ‖v‖ ^ 2 * f v))
    (hMlog : Integrable (fun v ↦ associatedMaxwellian d f v * Real.log (f v)))
    (hflog : Integrable (fun v ↦ f v * Real.log (f v))) :
    ∫ v, bgkOperator d τ ε f v * Real.log (f v) ≤ 0 := by
  have hf_int : Integrable (fun v ↦ bgkOperator d τ ε f v * Real.log (f v)) := by
    have heq : (fun v ↦ bgkOperator d τ ε f v * Real.log (f v)) =
        fun v ↦ (τ / ε) * (associatedMaxwellian d f v * Real.log (f v) - f v * Real.log (f v)) := by
      ext v
      rw [bgkOperator_apply]
      ring
    rw [heq]
    exact (hMlog.sub hflog).const_mul (τ / ε)
  have hMlogM_int :
      Integrable (fun v ↦ bgkOperator d τ ε f v * Real.log (associatedMaxwellian d f v)) :=
    integrable_bgkOperator_mul_log_maxwellian τ ε hf hvf hv2f hρ hθ
  have hpt : ∀ v, bgkOperator d τ ε f v * Real.log (f v) -
      bgkOperator d τ ε f v * Real.log (associatedMaxwellian d f v) ≤ 0 := by
    intro v
    have hM_pos : 0 < associatedMaxwellian d f v :=
      maxwellian_pos d hρ (velMeanVelocity f) hθ v
    have hsub : bgkOperator d τ ε f v * Real.log (f v) -
        bgkOperator d τ ε f v * Real.log (associatedMaxwellian d f v) =
        (τ / ε) * ((associatedMaxwellian d f v - f v) *
          Real.log (f v / associatedMaxwellian d f v)) := by
      rw [bgkOperator_apply, Real.log_div (hf_pos v).ne' hM_pos.ne']
      ring
    rw [hsub]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hτ hε.le)
      (sub_mul_log_div_nonpos hM_pos (hf_pos v))
  have hint_diff : ∫ v, (bgkOperator d τ ε f v * Real.log (f v) -
      bgkOperator d τ ε f v * Real.log (associatedMaxwellian d f v)) ≤ 0 :=
    integral_nonpos hpt
  rw [integral_sub hf_int hMlogM_int,
    integral_bgkOperator_mul_log_maxwellian_eq_zero τ ε hd hf hvf hv2f hρ hθ, sub_zero] at hint_diff
  exact hint_diff

/-- **BGK equilibrium characterization**: for `τ ≠ 0` and `ε ≠ 0`, `bgkOperator d τ ε f = 0` if
and only if `f = associatedMaxwellian d f`. -/
theorem bgkOperator_eq_zero_iff {d : ℕ} {τ ε : ℝ} (hτ : τ ≠ 0) (hε : ε ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    bgkOperator d τ ε f = 0 ↔ f = associatedMaxwellian d f := by
  simp_rw [funext_iff, Pi.zero_apply, bgkOperator_apply, mul_eq_zero,
    div_eq_zero_iff, hτ, hε, false_or, sub_eq_zero, eq_comm]

/-- Every non-degenerate Maxwellian is an equilibrium of the BGK collision operator. -/
theorem bgkOperator_maxwellian {d : ℕ} (hd : 0 < d) (τ ε : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) :
    bgkOperator d τ ε (maxwellian d ρ u θ) = 0 := by
  ext v
  rw [Pi.zero_apply, bgkOperator_apply, associatedMaxwellian_maxwellian hd hρ u hθ, sub_self,
    mul_zero]

/-- Truncated Chapman--Enskog expansion of order `L` around `maxwellian d ρ u θ` with Knudsen
parameter `ε` and fluctuation coefficients `g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ`. -/
def chapmanEnskogApprox (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ ε : ℝ) (L : ℕ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  maxwellian d ρ u θ v + ∑ l ∈ Finset.Icc 1 L, ε ^ l * g l v

/-- Function-level unfolding lemma for `chapmanEnskogApprox`. -/
theorem chapmanEnskogApprox_def (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ ε : ℝ) (L : ℕ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    chapmanEnskogApprox d ρ u θ ε L g =
      fun v ↦ maxwellian d ρ u θ v + ∑ l ∈ Finset.Icc 1 L, ε ^ l * g l v :=
  rfl

/-- Pointwise evaluation lemma for `chapmanEnskogApprox`. -/
@[simp, grind =]
theorem chapmanEnskogApprox_apply (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ ε : ℝ) (L : ℕ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    chapmanEnskogApprox d ρ u θ ε L g v =
      maxwellian d ρ u θ v + ∑ l ∈ Finset.Icc 1 L, ε ^ l * g l v :=
  rfl

/-- Zeroth-order Chapman--Enskog truncation reduces to the leading Maxwellian. -/
@[simp, grind =]
theorem chapmanEnskogApprox_zero_order (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (θ ε : ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) :
    chapmanEnskogApprox d ρ u θ ε 0 g = maxwellian d ρ u θ := by
  ext v
  simp [chapmanEnskogApprox_apply]

/-- **Chapman--Enskog moment preservation**: if the higher-order fluctuations `g l` for
`1 ≤ l ≤ L` have zero mass, zero momentum, and zero kinetic-energy moments, then
`chapmanEnskogApprox d ρ u θ ε L g` has exact hydrodynamic moments `(ρ, u, θ)`. -/
theorem velMoments_chapmanEnskogApprox {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : ρ ≠ 0)
    (u : EuclideanSpace ℝ (Fin d)) {θ : ℝ} (hθ : 0 < θ) (ε : ℝ) (L : ℕ)
    (g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hg_int : ∀ l ∈ Finset.Icc 1 L, Integrable (g l))
    (hvg_int : ∀ l ∈ Finset.Icc 1 L, Integrable (fun v ↦ g l v • v))
    (hv2g_int : ∀ l ∈ Finset.Icc 1 L, Integrable (fun v ↦ ‖v‖ ^ 2 * g l v))
    (hg_mass : ∀ l ∈ Finset.Icc 1 L, ∫ v, g l v = 0)
    (hg_mom : ∀ l ∈ Finset.Icc 1 L, ∫ v, g l v • v = 0)
    (hg_energy : ∀ l ∈ Finset.Icc 1 L, ∫ v, ‖v‖ ^ 2 * g l v = 0) :
    velMoments d (chapmanEnskogApprox d ρ u θ ε L g) = (ρ, u, θ) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := chapmanEnskogApprox d ρ u θ ε L g
  let M : EuclideanSpace ℝ (Fin d) → ℝ := maxwellian d ρ u θ
  have hdens : velDensity f = ρ := by
    rw [velDensity_apply]
    dsimp only [f]
    have hsum_int : Integrable (fun v ↦ ∑ l ∈ Finset.Icc 1 L, ε ^ l * g l v) :=
      integrable_finsetSum (Finset.Icc 1 L) fun l hl ↦ (hg_int l hl).const_mul (ε ^ l)
    rw [chapmanEnskogApprox_def, integral_add (integrable_maxwellian d ρ u hθ) hsum_int,
      integral_maxwellian d ρ u hθ,
      integral_finsetSum (Finset.Icc 1 L) fun l hl ↦ (hg_int l hl).const_mul (ε ^ l)]
    have hsum0 : ∑ l ∈ Finset.Icc 1 L, ∫ v, ε ^ l * g l v = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by rw [integral_const_mul, hg_mass l hl, mul_zero]
    rw [hsum0, add_zero]
  have hvel : velMeanVelocity f = u := by
    rw [velMeanVelocity_apply, hdens]
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ f v • v) =
        fun v ↦ M v • v + ∑ l ∈ Finset.Icc 1 L, ε ^ l • (g l v • v) := by
      ext v
      dsimp only [f, M]
      rw [chapmanEnskogApprox_apply, add_smul, Finset.sum_smul]
      simp_rw [smul_smul]
    have hsum_int : Integrable (fun v ↦ ∑ l ∈ Finset.Icc 1 L, ε ^ l • (g l v • v)) :=
      integrable_finsetSum (Finset.Icc 1 L) fun l hl ↦ (hvg_int l hl).smul (ε ^ l)
    rw [heq, integral_add (integrable_smul_maxwellian d ρ u hθ) hsum_int,
      integral_smul_maxwellian d ρ u hθ, integral_finsetSum (Finset.Icc 1 L) fun l hl ↦ ?_]
    · have hsum0 : ∑ l ∈ Finset.Icc 1 L, ∫ v, ε ^ l • (g l v • v) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by rw [integral_smul, hg_mom l hl, smul_zero]
      rw [hsum0, add_zero, smul_smul, inv_mul_cancel₀ hρ, one_smul]
    · exact (hvg_int l hl).smul (ε ^ l)
  have htemp : velTemperature d f = θ := by
    rw [velTemperature_apply, hdens, hvel]
    have hsub_int : ∀ l ∈ Finset.Icc 1 L, Integrable (fun v ↦ ‖v - u‖ ^ 2 * g l v) := by
      intro l hl
      have heq_l : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2 * g l v) =
          fun v ↦ ‖v‖ ^ 2 * g l v - 2 * (innerSL ℝ u) (g l v • v) + ‖u‖ ^ 2 * g l v := by
        ext v
        rw [norm_sub_sq_real v u, innerSL_apply_apply, inner_smul_right, real_inner_comm u v]
        ring
      rw [heq_l]
      exact ((hv2g_int l hl).sub (((innerSL ℝ u).integrable_comp (hvg_int l hl)).const_mul 2)).add
        ((hg_int l hl).const_mul _)
    have heq : (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v - u‖ ^ 2 * f v) =
        fun v ↦ ‖v - u‖ ^ 2 * M v + ∑ l ∈ Finset.Icc 1 L, ε ^ l * (‖v - u‖ ^ 2 * g l v) := by
      ext v
      dsimp only [f, M]
      rw [chapmanEnskogApprox_apply, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hsum_int : Integrable (fun v ↦ ∑ l ∈ Finset.Icc 1 L, ε ^ l * (‖v - u‖ ^ 2 * g l v)) :=
      integrable_finsetSum (Finset.Icc 1 L) fun l hl ↦ (hsub_int l hl).const_mul (ε ^ l)
    rw [heq, integral_add (integrable_sub_norm_sq_mul_maxwellian d ρ u hθ) hsum_int,
      integral_sub_norm_sq_mul_maxwellian d ρ u hθ,
      integral_finsetSum (Finset.Icc 1 L) fun l hl ↦ ?_]
    · have hsum0 : ∑ l ∈ Finset.Icc 1 L, ∫ v, ε ^ l * (‖v - u‖ ^ 2 * g l v) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [integral_const_mul,
          integral_sub_norm_sq_mul_eq (hg_int l hl) (hvg_int l hl) (hv2g_int l hl) u,
          hg_energy l hl, hg_mom l hl, hg_mass l hl]
        simp
      rw [hsum0, add_zero]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      field_simp [hd0, hρ]
    · exact (hsub_int l hl).const_mul (ε ^ l)
  rw [velMoments_apply, hdens, hvel, htemp]

end BGKCollision

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Standard first coordinate basis velocity `e₀ = (1, 0, 0)` in `ℝ³`. -/
def equilibriumWitnessVel : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)

/-- Concrete 3D equilibrium Maxwellian state with density `1`, mean velocity `(1, 0, 0)`, and
temperature `1`. -/
def equilibriumWitnessState : EuclideanSpace ℝ (Fin 3) → ℝ :=
  maxwellian 3 1 equilibriumWitnessVel 1

/-- Non-vacuity witness: the 3D equilibrium state `equilibriumWitnessState` has exact moments
`(1, (1, 0, 0), 1)`. -/
theorem velMoments_equilibriumWitnessState :
    velMoments 3 equilibriumWitnessState = (1, equilibriumWitnessVel, 1) :=
  velMoments_maxwellian (by norm_num) one_ne_zero equilibriumWitnessVel one_pos

/-- Non-vacuity witness: the 3D equilibrium state `equilibriumWitnessState` lies in the kernel of
the BGK collision operator. -/
theorem bgkOperator_equilibriumWitnessState :
    bgkOperator 3 1 1 equilibriumWitnessState = 0 :=
  bgkOperator_maxwellian (by norm_num) 1 1 one_ne_zero equilibriumWitnessVel one_pos

/-- Concrete 3D non-equilibrium two-beam Maxwellian mixture
`M_{1, e₀, 1} + M_{1, -e₀, 1}`. -/
def twoBeamMixture : EuclideanSpace ℝ (Fin 3) → ℝ :=
  maxwellian 3 1 (EuclideanSpace.single 0 (1 : ℝ)) 1 +
    maxwellian 3 1 (-EuclideanSpace.single 0 (1 : ℝ)) 1

private lemma norm_sq_single_zero :
    ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = (1 : ℝ) := by
  rw [PiLp.norm_single]
  norm_num

/-- Exact hydrodynamic density `2` of the 3D two-beam mixture `twoBeamMixture`. -/
theorem velDensity_twoBeamMixture : velDensity twoBeamMixture = 2 := by
  have h1 := integrable_maxwellian 3 1 (EuclideanSpace.single 0 (1 : ℝ)) one_pos
  have h2 := integrable_maxwellian 3 1 (-EuclideanSpace.single 0 (1 : ℝ)) one_pos
  rw [velDensity_apply, twoBeamMixture, Pi.add_def, integral_add h1 h2,
    integral_maxwellian 3 1 _ one_pos, integral_maxwellian 3 1 _ one_pos]
  norm_num

/-- Exact hydrodynamic mean velocity `0` of the 3D two-beam mixture `twoBeamMixture`. -/
theorem velMeanVelocity_twoBeamMixture : velMeanVelocity twoBeamMixture = 0 := by
  have h1 := integrable_smul_maxwellian 3 1 (EuclideanSpace.single 0 (1 : ℝ)) one_pos
  have h2 := integrable_smul_maxwellian 3 1 (-EuclideanSpace.single 0 (1 : ℝ)) one_pos
  rw [velMeanVelocity_apply, velDensity_twoBeamMixture]
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ twoBeamMixture v • v) =
      fun v ↦ maxwellian 3 1 (EuclideanSpace.single 0 (1 : ℝ)) 1 v • v +
        maxwellian 3 1 (-EuclideanSpace.single 0 (1 : ℝ)) 1 v • v := by
    ext v
    simp [twoBeamMixture, add_smul]
  rw [heq, integral_add h1 h2, integral_smul_maxwellian 3 1 _ one_pos,
    integral_smul_maxwellian 3 1 _ one_pos]
  simp

/-- Exact hydrodynamic temperature `4 / 3` of the 3D two-beam mixture `twoBeamMixture`. -/
theorem velTemperature_twoBeamMixture : velTemperature 3 twoBeamMixture = 4 / 3 := by
  have h1 := integrable_norm_sq_mul_maxwellian 3 1 (EuclideanSpace.single 0 (1 : ℝ)) one_pos
  have h2 := integrable_norm_sq_mul_maxwellian 3 1 (-EuclideanSpace.single 0 (1 : ℝ)) one_pos
  rw [velTemperature_apply, velDensity_twoBeamMixture, velMeanVelocity_twoBeamMixture]
  have heq : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - (0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 *
        twoBeamMixture v) =
      fun v ↦ ‖v‖ ^ 2 * maxwellian 3 1 (EuclideanSpace.single 0 (1 : ℝ)) 1 v +
        ‖v‖ ^ 2 * maxwellian 3 1 (-EuclideanSpace.single 0 (1 : ℝ)) 1 v := by
    ext v
    simp [twoBeamMixture, mul_add]
  rw [heq, integral_add h1 h2, integral_norm_sq_mul_maxwellian 3 1 _ one_pos,
    integral_norm_sq_mul_maxwellian 3 1 _ one_pos, norm_neg, norm_sq_single_zero]
  norm_num

/-- Exact hydrodynamic moments `(2, 0, 4 / 3)` of the 3D two-beam mixture `twoBeamMixture`. -/
theorem velMoments_twoBeamMixture : velMoments 3 twoBeamMixture = (2, 0, 4 / 3) := by
  rw [velMoments_apply, velDensity_twoBeamMixture, velMeanVelocity_twoBeamMixture,
    velTemperature_twoBeamMixture]

/-- Non-equilibrium witness: the 3D two-beam mixture `twoBeamMixture` has nonzero BGK collision
operator `bgkOperator 3 1 1 twoBeamMixture ≠ 0`. -/
theorem bgkOperator_twoBeamMixture_ne_zero : bgkOperator 3 1 1 twoBeamMixture ≠ 0 := by
  intro hzero
  have hval := congr_fun hzero 0
  rw [Pi.zero_apply, bgkOperator_apply, div_one, one_mul, sub_eq_zero] at hval
  rw [associatedMaxwellian_apply, velDensity_twoBeamMixture, velMeanVelocity_twoBeamMixture,
    velTemperature_twoBeamMixture, maxwellian_apply] at hval
  have hmix0 : twoBeamMixture 0 =
      (2 : ℝ) / (2 * Real.pi * 1) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [twoBeamMixture, Pi.add_apply, maxwellian_apply, maxwellian_apply]
    simp_rw [zero_sub, norm_neg, norm_sq_single_zero]
    rw [show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num]
    ring_nf
  rw [hmix0] at hval
  have hexp_ge : (5 / 4 : ℝ) ^ 4 ≤ Real.exp 1 := by
    have h1 := Real.add_one_le_exp (1 / 4 : ℝ)
    have hpow : ((1 / 4 : ℝ) + 1) ^ 4 ≤ (Real.exp (1 / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1 4
    rw [← Real.exp_natCast_mul] at hpow
    norm_num at hpow ⊢
    exact hpow
  have hexp_lt : Real.exp (-(1 / 2 : ℝ)) < (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
    have hsq_lt : (Real.exp (-(1 / 2 : ℝ))) ^ 2 < ((3 / 4 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.rpow_natCast ((3 / 4 : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
      rw [Real.exp_neg]
      have h64 : (64 / 27 : ℝ) < Real.exp 1 := lt_of_lt_of_le (by norm_num) hexp_ge
      calc (Real.exp 1)⁻¹ < (64 / 27 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) h64
        _ = 27 / 64 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (3 / 2 : ℝ) := by positivity
  have hM0 : (2 : ℝ) / (2 * Real.pi * (4 / 3)) ^ (3 / 2 : ℝ) *
        Real.exp (-‖(0 : EuclideanSpace ℝ (Fin 3)) - 0‖ ^ 2 / (2 * (4 / 3))) =
      ((2 : ℝ) / (2 * Real.pi) ^ (3 / 2 : ℝ)) * (3 / 4 : ℝ) ^ (3 / 2 : ℝ) := by
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [Real.mul_rpow (by positivity) (by positivity), ← div_div,
      div_eq_mul_inv _ ((4 / 3 : ℝ) ^ (3 / 2 : ℝ)), ← Real.inv_rpow (by positivity),
      show (4 / 3 : ℝ)⁻¹ = 3 / 4 by norm_num]
  have hf0 : (2 : ℝ) / (2 * Real.pi * 1) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) =
      ((2 : ℝ) / (2 * Real.pi) ^ (3 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) := by
    norm_num
  rw [show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num] at hval
  rw [hM0, hf0] at hval
  have hlt : ((2 : ℝ) / (2 * Real.pi) ^ (3 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) <
      ((2 : ℝ) / (2 * Real.pi) ^ (3 / 2 : ℝ)) * (3 / 4 : ℝ) ^ (3 / 2 : ℝ) :=
    mul_lt_mul_of_pos_left hexp_lt (by positivity)
  linarith

/-- Sharpness witness for `τ ≠ 0` in `bgkOperator_eq_zero_iff`: at `τ = 0`,
`bgkOperator 3 0 1 twoBeamMixture = 0` even though `twoBeamMixture` is not a Maxwellian. -/
theorem bgkOperator_twoBeamMixture_zero_tau : bgkOperator 3 0 1 twoBeamMixture = 0 :=
  bgkOperator_zero_tau 3 1 twoBeamMixture

/-- Sharpness witness for `0 < θ` in `velMoments_maxwellian`: at temperature `θ = 0`,
`maxwellian 3 1 0 0` vanishes identically and therefore has moments `(0, 0, 0) ≠ (1, 0, 0)`. -/
theorem velMoments_maxwellian_zero_temp :
    velMoments 3 (maxwellian 3 1 (0 : EuclideanSpace ℝ (Fin 3)) 0) = (0, 0, 0) := by
  have hzero : maxwellian 3 1 (0 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    ext v
    simp [maxwellian_apply]
  rw [hzero]
  simp [velMoments_apply]

end Witnesses

end KineticTransport
