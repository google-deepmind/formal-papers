module

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unitary
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.OfRepresentation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Unitary Spectral Measures, Koopman Angle Measures, and Filtered Spectral Densities

This module develops the projection-valued spectral measure and Fourier–angle measure theory of
unitary operators and invertible measure-preserving Koopman operators:

1. **Unitary projection-valued spectral measure on $S^1$**:
   - `MeasureTheory.unitaryCircleRep`: continuous functional calculus `⋆`-algebra homomorphism
     `C(Metric.sphere (0 : ℂ) 1, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)` via `cfcHomSuperset` and
     `spectrum.subset_circle_of_unitary`.
   - `MeasureTheory.unitarySpectralPVM`: the associated `TauCeti.ProjValMeasure` on
     `Metric.sphere (0 : ℂ) 1`, recovering `U`, `U ^ n`, and integer powers
     `(((⟨U, hU⟩ : unitary _) ^ k : unitary _) : H →L[ℂ] H)`, with probability diagonal measures on
     unit vectors and exact moment formulas `MeasureTheory.inner_unitary_pow_left` and
     `MeasureTheory.inner_unitary_pow_right`.
2. **Koopman spectral measure and angle measure on $(-\pi, \pi]$**:
   - `MeasureTheory.koopmanSpectralPVM`, `MeasureTheory.koopmanScalarMeasure`,
     `MeasureTheory.circleArg`, `MeasureTheory.koopmanAnglePVM`, and
     `MeasureTheory.koopmanAngleMeasure`, together with probability normalization on unit `L²`
     observables and vanishing mass off `Set.Ioc (-Real.pi) Real.pi`.
   - `MeasureTheory.koopmanAngleFourierCoeff`: Fourier coefficients on `ℝ`, conjugate symmetry
     `MeasureTheory.koopmanAngleFourierCoeff_neg`, and the exact autocorrelation identity
     `MeasureTheory.koopmanAngleFourierCoeff_koopmanAngleMeasure` linking the `n`-th Fourier
     coefficient of `koopmanAngleMeasure` to `(2 * Real.pi)⁻¹ * ⟪koopmanL2ZPow ... n φ, φ⟫_ℂ`.
3. **Filtered spectral density approximation**:
   - `MeasureTheory.spectralDensityApprox`: symmetric truncated Fourier sum weighted by `filt`.
   - `MeasureTheory.spectralDensityApprox_im_eq_zero`: real-valuedness when `filt` is even and
     `a (-n) = star (a n)`.
   - `MeasureTheory.intervalIntegral_spectralDensityApprox`: exact mass integral over
     `(-Real.pi)..Real.pi` equal to `(2 * Real.pi : ℂ) * (filt 0 : ℂ) * a 0`.
4. **Concrete spectral witnesses**:
   - Irrational circle rotation by `√2` on `AddCircle (1 : ℝ)` at `φ = fourierLp 2 1`: exact Dirac
     collapse `MeasureTheory.irrationalRotation_koopmanScalarMeasure_fourierLp_one` and explicit
     Fourier coefficients `MeasureTheory.irrationalRotation_koopmanAngleFourierCoeff_fourierLp_one`.
   - Negative non-even filter counterexample
     `MeasureTheory.exists_nonEven_filter_spectralDensityApprox_im_ne_zero`.

## Main declarations

- `MeasureTheory.unitaryCircleRep`, `MeasureTheory.unitarySpectralPVM`,
  `MeasureTheory.unitarySpectralPVM_integral_id`, `MeasureTheory.unitarySpectralPVM_integral_pow`,
  `MeasureTheory.unitarySpectralPVM_integral_zpow`,
  `MeasureTheory.isProbabilityMeasure_unitarySpectralPVM_diag`,
  `MeasureTheory.inner_unitary_pow_left`, `MeasureTheory.inner_unitary_pow_right`,
  `MeasureTheory.inner_unitary_zpow_left`, `MeasureTheory.inner_unitary_zpow_right`.
- `MeasureTheory.koopmanSpectralPVM`, `MeasureTheory.koopmanScalarMeasure`,
  `MeasureTheory.isProbabilityMeasure_koopmanScalarMeasure`, `MeasureTheory.circleArg`,
  `MeasureTheory.measurable_circleArg`, `MeasureTheory.circleArg_mem_Ioc`,
  `MeasureTheory.exp_I_mul_circleArg`, `MeasureTheory.koopmanAnglePVM`,
  `MeasureTheory.koopmanAngleMeasure`, `MeasureTheory.isProbabilityMeasure_koopmanAngleMeasure`,
  `MeasureTheory.koopmanAngleMeasure_compl_Ioc`, `MeasureTheory.koopmanAngleFourierCoeff`,
  `MeasureTheory.koopmanAngleFourierCoeff_neg`,
  `MeasureTheory.koopmanAngleFourierCoeff_koopmanAngleMeasure`,
  `MeasureTheory.koopmanAngleFourierCoeff_koopmanAngleMeasure_ofNat`.
- `MeasureTheory.spectralDensityApprox`, `MeasureTheory.spectralDensityApprox_conj_eq`,
  `MeasureTheory.spectralDensityApprox_im_eq_zero`,
  `MeasureTheory.intervalIntegral_spectralDensityApprox`,
  `MeasureTheory.intervalIntegral_spectralDensityApprox_koopmanAngle`.
- `MeasureTheory.irrationalRotation_koopmanScalarMeasure_fourierLp_one`,
  `MeasureTheory.irrationalRotation_koopmanAngleMeasure_fourierLp_one`,
  `MeasureTheory.irrationalRotation_koopmanAngleFourierCoeff_fourierLp_one`,
  `MeasureTheory.exists_nonEven_filter_spectralDensityApprox_im_ne_zero`,
  `MeasureTheory.heavisideFilter_spectralDensityApprox_im_eq_one`.

## References

* Maria Bou-Sakr-El-Tayar, Jason J. Bramburger, Matthew J. Colbrook, *Weighted Birkhoff Averages
  Accelerate Data-Driven Methods*, arXiv:2511.17772 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. Unitary projection-valued spectral measure on `Metric.sphere (0 : ℂ) 1` -/

section UnitarySpectralPVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma sphere_coe_ne_zero (z : Metric.sphere (0 : ℂ) 1) : (z : ℂ) ≠ 0 := by
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)

private lemma sphere_coe_inv_eq_star (z : Metric.sphere (0 : ℂ) 1) :
    (z : ℂ)⁻¹ = star (z : ℂ) := by
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm, one_pow, inv_one, Complex.ofReal_one,
    mul_one, Complex.star_def]

private noncomputable def circleIdMap : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

private noncomputable def circleZPowMap (k : ℤ) : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtypeVal.zpow₀ k fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩

/-- The continuous functional calculus `⋆`-algebra representation of a unitary operator
`U : H →L[ℂ] H` on `C(Metric.sphere (0 : ℂ) 1, ℂ)`, built directly from `cfcHomSuperset` and
`spectrum.subset_circle_of_unitary`. -/
noncomputable def unitaryCircleRep (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    C(Metric.sphere (0 : ℂ) 1, ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  cfcHomSuperset (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hU).1
    (spectrum.subset_circle_of_unitary hU)

/-- Definitional unfolding of `MeasureTheory.unitaryCircleRep`. -/
lemma unitaryCircleRep_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitaryCircleRep U hU =
      cfcHomSuperset (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hU).1
        (spectrum.subset_circle_of_unitary hU) :=
  rfl

/-- `MeasureTheory.unitaryCircleRep U hU` maps the inclusion `Subtype.val` to `U`. -/
@[simp, grind =]
theorem unitaryCircleRep_id (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitaryCircleRep U hU ⟨Subtype.val, continuous_subtypeVal⟩ = U :=
  cfcHomSuperset_id (unitary_iff_isStarNormal_and_spectrum_subset_unitary.mp hU).1
    (spectrum.subset_circle_of_unitary hU)

/-- `MeasureTheory.unitaryCircleRep U hU` maps `z ↦ (z : ℂ) ^ n` to `U ^ n`. -/
theorem unitaryCircleRep_pow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) :
    unitaryCircleRep U hU ⟨fun z ↦ (z : ℂ) ^ n, continuous_subtypeVal.pow n⟩ = U ^ n := by
  have hfun : (⟨fun z ↦ (z : ℂ) ^ n, continuous_subtypeVal.pow n⟩ :
      C(Metric.sphere (0 : ℂ) 1, ℂ)) = circleIdMap ^ n := by
    ext z
    simp [circleIdMap]
  rw [hfun, map_pow, circleIdMap, unitaryCircleRep_id]

/-- `MeasureTheory.unitaryCircleRep U hU` maps `z ↦ star (z : ℂ)` to `star U`. -/
theorem unitaryCircleRep_star (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitaryCircleRep U hU
      ⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtypeVal⟩ = star U := by
  have hfun : (⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtypeVal⟩ :
      C(Metric.sphere (0 : ℂ) 1, ℂ)) = star circleIdMap := by
    ext z
    simp [circleIdMap]
  rw [hfun, map_star, circleIdMap, unitaryCircleRep_id]

/-- `MeasureTheory.unitaryCircleRep U hU` maps `z ↦ (z : ℂ) ^ k` (`k : ℤ`) to the `k`-th
unitary power `(((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H)`. -/
theorem unitaryCircleRep_zpow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) :
    unitaryCircleRep U hU
      ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtypeVal.zpow₀ k fun z ↦
        Or.inl (norm_ne_zero_iff.mp
            (by rw [mem_sphere_zero_iff_norm.mp z.property]; exact one_ne_zero))⟩ =
      (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  induction k using Int.induction_on with
  | zero =>
    have h1 : (⟨fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ (0 : ℤ),
        continuous_subtypeVal.zpow₀ 0 fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩ :
        C(Metric.sphere (0 : ℂ) 1, ℂ)) = 1 := by
      ext z
      simp
    rw [h1, map_one, zpow_zero, OneMemClass.coe_one, ContinuousLinearMap.one_def]
  | succ n _ =>
    rw [← Nat.cast_succ, zpow_natCast, SubmonoidClass.coe_pow]
    simpa only [zpow_natCast] using unitaryCircleRep_pow U hU (n + 1)
  | pred n _ =>
    have hneg : (-(n : ℤ) - 1) = -((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg]
    have hfun : (⟨fun z : Metric.sphere (0 : ℂ) 1 ↦ (z : ℂ) ^ (-((n + 1 : ℕ) : ℤ)),
        continuous_subtypeVal.zpow₀ _ fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩ :
        C(Metric.sphere (0 : ℂ) 1, ℂ)) =
        (⟨fun z ↦ star (z : ℂ), continuous_star.comp continuous_subtypeVal⟩ :
          C(Metric.sphere (0 : ℂ) 1, ℂ)) ^ (n + 1) := by
      ext z
      simp only [ContinuousMap.coe_mk, FunLike.coe_pow, Pi.pow_apply, zpow_neg,
        zpow_natCast]
      rw [← inv_pow, sphere_coe_inv_eq_star]
    rw [hfun, map_pow, unitaryCircleRep_star, zpow_neg, zpow_natCast, ← Unitary.star_eq_inv,
      Unitary.coe_star, SubmonoidClass.coe_pow, star_pow]

/-- The **projection-valued spectral measure** on `Metric.sphere (0 : ℂ) 1` associated with a
unitary operator `U : H →L[ℂ] H`. -/
noncomputable def unitarySpectralPVM (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    ProjValMeasure (Metric.sphere (0 : ℂ) 1) H :=
  ProjValMeasure.ofRepresentation (unitaryCircleRep U hU)

/-- Definitional unfolding of `MeasureTheory.unitarySpectralPVM`. -/
lemma unitarySpectralPVM_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitarySpectralPVM U hU = ProjValMeasure.ofRepresentation (unitaryCircleRep U hU) :=
  rfl

/-- Diagonal measures of `MeasureTheory.unitarySpectralPVM` coincide with the representation
diagonal measures of `MeasureTheory.unitaryCircleRep`. -/
lemma unitarySpectralPVM_diag (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    (unitarySpectralPVM U hU).diag ξ = (unitaryCircleRep U hU).representationDiagMeasure ξ :=
  ProjValMeasure.ofRepresentation_diag (unitaryCircleRep U hU) ξ

/-- On any unit vector `‖ξ‖ = 1`, the diagonal scalar measure of `MeasureTheory.unitarySpectralPVM`
is a probability measure. -/
theorem isProbabilityMeasure_unitarySpectralPVM_diag (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {ξ : H} (hξ : ‖ξ‖ = 1) :
    IsProbabilityMeasure ((unitarySpectralPVM U hU).diag ξ) :=
  ⟨by rw [(unitarySpectralPVM U hU).diag_univ ξ, ← ofReal_norm, hξ, ENNReal.ofReal_one, one_pow]⟩

/-- Integrating a continuous function on `Metric.sphere (0 : ℂ) 1` against
`MeasureTheory.unitarySpectralPVM U hU` recovers `MeasureTheory.unitaryCircleRep U hU`. -/
theorem unitarySpectralPVM_integral_continuous (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (f : C(Metric.sphere (0 : ℂ) 1, ℂ)) :
    (unitarySpectralPVM U hU).integral (BoundedBorelFunction.ofContinuousMap f) =
      unitaryCircleRep U hU f :=
  ProjValMeasure.integral_ofRepresentation_ofContinuousMap (unitaryCircleRep U hU) f

/-- Integrating the inclusion `Subtype.val` against `MeasureTheory.unitarySpectralPVM U hU`
recovers `U`. -/
theorem unitarySpectralPVM_integral_id (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    (unitarySpectralPVM U hU).integral
      (BoundedBorelFunction.ofContinuousMap ⟨Subtype.val, continuous_subtypeVal⟩) = U :=
  (unitarySpectralPVM_integral_continuous U hU _).trans (unitaryCircleRep_id U hU)

/-- Integrating `z ↦ (z : ℂ) ^ n` against `MeasureTheory.unitarySpectralPVM U hU` recovers
`U ^ n`. -/
theorem unitarySpectralPVM_integral_pow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) :
    (unitarySpectralPVM U hU).integral
      (BoundedBorelFunction.ofContinuousMap ⟨fun z ↦ (z : ℂ) ^ n, continuous_subtypeVal.pow n⟩) =
      U ^ n :=
  (unitarySpectralPVM_integral_continuous U hU _).trans (unitaryCircleRep_pow U hU n)

/-- Integrating `z ↦ (z : ℂ) ^ k` (`k : ℤ`) against `MeasureTheory.unitarySpectralPVM U hU`
recovers `(((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H)`. -/
theorem unitarySpectralPVM_integral_zpow (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) :
    (unitarySpectralPVM U hU).integral
      (BoundedBorelFunction.ofContinuousMap
        ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtypeVal.zpow₀ k fun z ↦
          Or.inl (norm_ne_zero_iff.mp
            (by rw [mem_sphere_zero_iff_norm.mp z.property]; exact one_ne_zero))⟩) =
      (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) :=
  (unitarySpectralPVM_integral_continuous U hU _).trans (unitaryCircleRep_zpow U hU k)

/-- Moment identity in the second slot: `⟪ξ, (U ^ n) ξ⟫_ℂ = ∫ z, (z : ℂ) ^ n ∂(diag ξ)`. -/
theorem inner_unitary_pow_right (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) (ξ : H) :
    ⟪ξ, (U ^ n) ξ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ n ∂((unitarySpectralPVM U hU).diag ξ) := by
  have h := (unitarySpectralPVM U hU).integral_diag_eq_inner_integral
    (BoundedBorelFunction.ofContinuousMap ⟨fun z ↦ (z : ℂ) ^ n, continuous_subtypeVal.pow n⟩) ξ
  rw [unitarySpectralPVM_integral_pow] at h
  simp only [BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk] at h
  exact h.symm

/-- Moment identity in the first slot: `⟪(U ^ n) ξ, ξ⟫_ℂ = ∫ z, star (z : ℂ) ^ n ∂(diag ξ)`. -/
theorem inner_unitary_pow_left (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (n : ℕ) (ξ : H) :
    ⟪(U ^ n) ξ, ξ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, star (z : ℂ) ^ n ∂((unitarySpectralPVM U hU).diag ξ) := by
  rw [← inner_conj_symm ((U ^ n) ξ) ξ, inner_unitary_pow_right U hU n ξ, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp

/-- Integer-power moment identity in the second slot:
`⟪ξ, ((⟨U, hU⟩ : unitary _) ^ k : H →L[ℂ] H) ξ⟫_ℂ = ∫ z, (z : ℂ) ^ k ∂(diag ξ)`. -/
theorem inner_unitary_zpow_right (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) (ξ : H) :
    ⟪ξ, (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂((unitarySpectralPVM U hU).diag ξ) := by
  have h := (unitarySpectralPVM U hU).integral_diag_eq_inner_integral
    (BoundedBorelFunction.ofContinuousMap (circleZPowMap k)) ξ
  have hint :
      (unitarySpectralPVM U hU).integral (BoundedBorelFunction.ofContinuousMap (circleZPowMap k)) =
        (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) :=
    unitarySpectralPVM_integral_zpow U hU k
  rw [hint] at h
  simp only [BoundedBorelFunction.ofContinuousMap_apply, circleZPowMap,
    ContinuousMap.coe_mk] at h
  exact h.symm

/-- Integer-power moment identity in the first slot:
`⟪((⟨U, hU⟩ : unitary _) ^ k : H →L[ℂ] H) ξ, ξ⟫_ℂ = ∫ z, star (z : ℂ) ^ k ∂(diag ξ)`. -/
theorem inner_unitary_zpow_left (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (k : ℤ) (ξ : H) :
    ⟪(((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ, ξ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, star (z : ℂ) ^ k ∂((unitarySpectralPVM U hU).diag ξ) := by
  rw [← inner_conj_symm _ ξ, inner_unitary_zpow_right U hU k ξ, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp

end UnitarySpectralPVM

/-! ### 2. Koopman spectral measure and angle measure on `(-π, π]` -/

section KoopmanSpectralMeasure

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The projection-valued spectral measure on `Metric.sphere (0 : ℂ) 1` of the unitary Koopman
operator `koopmanL2CLM f hf` for an a.e.-invertible measure-preserving pair `(f, g)`. -/
noncomputable def koopmanSpectralPVM {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    ProjValMeasure (Metric.sphere (0 : ℂ) 1) (Lp ℂ 2 μ) :=
  unitarySpectralPVM (koopmanL2CLM f hf) (koopmanL2CLM_mem_unitary hf hg hfg)

/-- Definitional unfolding of `MeasureTheory.koopmanSpectralPVM`. -/
lemma koopmanSpectralPVM_def {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    koopmanSpectralPVM hf hg hfg =
      unitarySpectralPVM (koopmanL2CLM f hf) (koopmanL2CLM_mem_unitary hf hg hfg) :=
  rfl

/-- The **scalar Koopman spectral measure** on `Metric.sphere (0 : ℂ) 1` attached to an observable
`φ : Lp ℂ 2 μ`. -/
noncomputable def koopmanScalarMeasure {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    Measure (Metric.sphere (0 : ℂ) 1) :=
  (koopmanSpectralPVM hf hg hfg).diag φ

/-- Definitional unfolding of `MeasureTheory.koopmanScalarMeasure`. -/
lemma koopmanScalarMeasure_def {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanScalarMeasure hf hg hfg φ = (koopmanSpectralPVM hf hg hfg).diag φ :=
  rfl

/-- Total mass of `MeasureTheory.koopmanScalarMeasure` equals `‖φ‖ₑ ^ 2`. -/
theorem koopmanScalarMeasure_univ {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanScalarMeasure hf hg hfg φ Set.univ = ‖φ‖ₑ ^ 2 :=
  (koopmanSpectralPVM hf hg hfg).diag_univ φ

/-- For any unit observable `‖φ‖ = 1`, `MeasureTheory.koopmanScalarMeasure` is a probability
measure on `Metric.sphere (0 : ℂ) 1`. -/
theorem isProbabilityMeasure_koopmanScalarMeasure {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) {φ : Lp ℂ 2 μ} (hφ : ‖φ‖ = 1) :
    IsProbabilityMeasure (koopmanScalarMeasure hf hg hfg φ) :=
  isProbabilityMeasure_unitarySpectralPVM_diag _ _ hφ

/-- Spectral moment formula in the first slot for `koopmanL2CLM f hf ^ n`. -/
theorem inner_koopmanL2CLM_pow_left_eq_integral {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℕ) (φ : Lp ℂ 2 μ) :
    ⟪(koopmanL2CLM f hf ^ n) φ, φ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, star (z : ℂ) ^ n ∂(koopmanScalarMeasure hf hg hfg φ) :=
  inner_unitary_pow_left (koopmanL2CLM f hf) (koopmanL2CLM_mem_unitary hf hg hfg) n φ

/-- Spectral moment formula in the second slot for `koopmanL2CLM f hf ^ n`. -/
theorem inner_koopmanL2CLM_pow_right_eq_integral {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (n : ℕ) (φ : Lp ℂ 2 μ) :
    ⟪φ, (koopmanL2CLM f hf ^ n) φ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ n ∂(koopmanScalarMeasure hf hg hfg φ) :=
  inner_unitary_pow_right (koopmanL2CLM f hf) (koopmanL2CLM_mem_unitary hf hg hfg) n φ

/-- Integer-power spectral moment formula in the first slot for `MeasureTheory.koopmanL2ZPow`. -/
theorem inner_koopmanL2ZPow_left_eq_integral {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (k : ℤ) (φ : Lp ℂ 2 μ) :
    ⟪(koopmanL2ZPow hf hg hfg k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ, φ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, star (z : ℂ) ^ k ∂(koopmanScalarMeasure hf hg hfg φ) :=
  inner_unitary_zpow_left (koopmanL2CLM f hf) (koopmanL2CLM_mem_unitary hf hg hfg) k φ

/-- Integer-power spectral moment formula in the second slot for `MeasureTheory.koopmanL2ZPow`. -/
theorem inner_koopmanL2ZPow_right_eq_integral {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (k : ℤ) (φ : Lp ℂ 2 μ) :
    ⟪φ, (koopmanL2ZPow hf hg hfg k : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ⟫_ℂ =
      ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂(koopmanScalarMeasure hf hg hfg φ) :=
  inner_unitary_zpow_right (koopmanL2CLM f hf) (koopmanL2CLM_mem_unitary hf hg hfg) k φ

/-- The principal-branch argument map `z ↦ Complex.arg z.1` from `Metric.sphere (0 : ℂ) 1` into
`(-π, π] ⊆ ℝ`. -/
noncomputable def circleArg (z : Metric.sphere (0 : ℂ) 1) : ℝ :=
  Complex.arg z.val

/-- Definitional unfolding of `MeasureTheory.circleArg`. -/
lemma circleArg_def (z : Metric.sphere (0 : ℂ) 1) : circleArg z = Complex.arg z.val :=
  rfl

/-- `MeasureTheory.circleArg` is Borel measurable. -/
@[fun_prop]
theorem measurable_circleArg : Measurable circleArg :=
  Complex.measurable_arg.comp continuous_subtypeVal.measurable

/-- Every value of `MeasureTheory.circleArg` lies in `Set.Ioc (-Real.pi) Real.pi`. -/
theorem circleArg_mem_Ioc (z : Metric.sphere (0 : ℂ) 1) :
    circleArg z ∈ Set.Ioc (-Real.pi) Real.pi :=
  Complex.arg_mem_Ioc z.val

/-- Exponential reconstruction on the unit circle: `Complex.exp (Complex.I * circleArg z) = z.1`.
-/
@[simp]
theorem exp_I_mul_circleArg (z : Metric.sphere (0 : ℂ) 1) :
    Complex.exp (Complex.I * (circleArg z : ℂ)) = z.val := by
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have h := Complex.norm_mul_exp_arg_mul_I z.val
  rw [hnorm, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

/-- The Koopman projection-valued spectral measure transported to `ℝ` via
`MeasureTheory.circleArg`. -/
noncomputable def koopmanAnglePVM {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    ProjValMeasure ℝ (Lp ℂ 2 μ) :=
  (koopmanSpectralPVM hf hg hfg).map circleArg measurable_circleArg

/-- Definitional unfolding of `MeasureTheory.koopmanAnglePVM`. -/
lemma koopmanAnglePVM_def {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) :
    koopmanAnglePVM hf hg hfg = (koopmanSpectralPVM hf hg hfg).map circleArg measurable_circleArg :=
  rfl

/-- The **Koopman spectral angle measure** on `ℝ` (supported in `(-π, π]`) attached to an
observable `φ : Lp ℂ 2 μ`. -/
noncomputable def koopmanAngleMeasure {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) : Measure ℝ :=
  Measure.map circleArg (koopmanScalarMeasure hf hg hfg φ)

/-- Definitional unfolding of `MeasureTheory.koopmanAngleMeasure`. -/
lemma koopmanAngleMeasure_def {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanAngleMeasure hf hg hfg φ = Measure.map circleArg (koopmanScalarMeasure hf hg hfg φ) :=
  rfl

/-- Diagonal measures of `MeasureTheory.koopmanAnglePVM` coincide with
`MeasureTheory.koopmanAngleMeasure`. -/
lemma koopmanAnglePVM_diag {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    (koopmanAnglePVM hf hg hfg).diag φ = koopmanAngleMeasure hf hg hfg φ :=
  ProjValMeasure.map_diag (koopmanSpectralPVM hf hg hfg) circleArg measurable_circleArg φ

/-- For any unit observable `‖φ‖ = 1`, `MeasureTheory.koopmanAngleMeasure` is a probability measure
on `ℝ`. -/
theorem isProbabilityMeasure_koopmanAngleMeasure {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) {φ : Lp ℂ 2 μ} (hφ : ‖φ‖ = 1) :
    IsProbabilityMeasure (koopmanAngleMeasure hf hg hfg φ) := by
  have : IsProbabilityMeasure (koopmanScalarMeasure hf hg hfg φ) :=
    isProbabilityMeasure_koopmanScalarMeasure hf hg hfg hφ
  rw [koopmanAngleMeasure_def]
  infer_instance

/-- `MeasureTheory.koopmanAngleMeasure` assigns zero measure outside `Set.Ioc (-Real.pi) Real.pi`.
-/
@[simp]
theorem koopmanAngleMeasure_compl_Ioc {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanAngleMeasure hf hg hfg φ (Set.Ioc (-Real.pi) Real.pi)ᶜ = 0 := by
  rw [koopmanAngleMeasure_def, Measure.map_apply measurable_circleArg measurableSet_Ioc.compl]
  have hpre : circleArg ⁻¹' (Set.Ioc (-Real.pi) Real.pi)ᶜ = ∅ := by
    ext z
    simp [circleArg_mem_Ioc z]
  rw [hpre, measure_empty]

/-- The measure of `Set.Ioc (-Real.pi) Real.pi` under `MeasureTheory.koopmanAngleMeasure` equals
the total mass. -/
theorem koopmanAngleMeasure_Ioc {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) :
    koopmanAngleMeasure hf hg hfg φ (Set.Ioc (-Real.pi) Real.pi) =
      koopmanAngleMeasure hf hg hfg φ Set.univ := by
  have hcompl := koopmanAngleMeasure_compl_Ioc hf hg hfg φ
  have : IsFiniteMeasure (koopmanScalarMeasure hf hg hfg φ) := by
    rw [koopmanScalarMeasure_def]
    infer_instance
  have : IsFiniteMeasure (koopmanAngleMeasure hf hg hfg φ) := by
    rw [koopmanAngleMeasure_def]
    exact Measure.isFiniteMeasure_map _ circleArg
  rw [measure_compl measurableSet_Ioc (measure_ne_top _ _)] at hcompl
  have hle : koopmanAngleMeasure hf hg hfg φ (Set.Ioc (-Real.pi) Real.pi) ≤
      koopmanAngleMeasure hf hg hfg φ Set.univ := measure_mono (Set.subset_univ _)
  exact le_antisymm hle (tsub_eq_zero_iff_le.mp hcompl)

/-- The `n`-th Fourier coefficient `(2π)⁻¹ ∫ exp (-i n θ) dξ_meas` of a measure `ξ_meas` on `ℝ`.
-/
noncomputable def koopmanAngleFourierCoeff (ξ_meas : Measure ℝ) (n : ℤ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ : ℝ, Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) ∂ξ_meas

/-- Definitional unfolding of `MeasureTheory.koopmanAngleFourierCoeff`. -/
lemma koopmanAngleFourierCoeff_def (ξ_meas : Measure ℝ) (n : ℤ) :
    koopmanAngleFourierCoeff ξ_meas n =
      (2 * Real.pi : ℂ)⁻¹ * ∫ θ : ℝ, Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) ∂ξ_meas :=
  rfl

/-- Conjugate symmetry of Fourier coefficients: `a_{-n} = star (a_n)` for any measure `ξ_meas` on
`ℝ`. -/
theorem koopmanAngleFourierCoeff_neg (ξ_meas : Measure ℝ) (n : ℤ) :
    koopmanAngleFourierCoeff ξ_meas (-n) = star (koopmanAngleFourierCoeff ξ_meas n) := by
  rw [koopmanAngleFourierCoeff_def, koopmanAngleFourierCoeff_def, Complex.star_def, map_mul]
  have hpi : (starRingEnd ℂ) (2 * (Real.pi : ℂ))⁻¹ = (2 * (Real.pi : ℂ))⁻¹ := by
    rw [map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]
  rw [hpi, ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← Complex.exp_conj]
  simp [Complex.conj_I]

/-- **Exact Fourier coefficient theorem**: the `n`-th Fourier coefficient of
`MeasureTheory.koopmanAngleMeasure hf hg hfg φ` equals
`(2 * Real.pi : ℂ)⁻¹ * ⟪koopmanL2ZPow hf hg hfg n φ, φ⟫_ℂ`. -/
theorem koopmanAngleFourierCoeff_koopmanAngleMeasure {f g : X → X} (hf : MeasurePreserving f μ μ)
    (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id) (φ : Lp ℂ 2 μ) (n : ℤ) :
    koopmanAngleFourierCoeff (koopmanAngleMeasure hf hg hfg φ) n =
      (2 * Real.pi : ℂ)⁻¹ *
        ⟪(koopmanL2ZPow hf hg hfg n : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) φ, φ⟫_ℂ := by
  rw [koopmanAngleFourierCoeff_def, koopmanAngleMeasure_def,
    inner_koopmanL2ZPow_left_eq_integral hf hg hfg n φ]
  congr 1
  have hcont : Continuous fun θ : ℝ ↦ Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    fun_prop
  rw [integral_map measurable_circleArg.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [show (-Complex.I * (n : ℂ) * (circleArg z : ℂ)) =
      ((-n : ℤ) : ℂ) * (Complex.I * (circleArg z : ℂ)) by push_cast; ring,
    Complex.exp_intCast_mul, exp_I_mul_circleArg, zpow_neg, ← inv_zpow, sphere_coe_inv_eq_star]

/-- For nonnegative `n : ℕ`, the `n`-th Fourier coefficient of
`MeasureTheory.koopmanAngleMeasure hf hg hfg φ` equals the lag-`n` correlation integral
`(2 * Real.pi : ℂ)⁻¹ * ∫ x, (φ : X → ℂ) x * star ((φ : X → ℂ) (f^[n] x)) ∂μ`. -/
theorem koopmanAngleFourierCoeff_koopmanAngleMeasure_ofNat {f g : X → X}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ) (hfg : f ∘ g =ᵐ[μ] id)
    (φ : Lp ℂ 2 μ) (n : ℕ) :
    koopmanAngleFourierCoeff (koopmanAngleMeasure hf hg hfg φ) (n : ℤ) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ x, (φ : X → ℂ) x * star ((φ : X → ℂ) (f^[n] x)) ∂μ := by
  rw [koopmanAngleFourierCoeff_koopmanAngleMeasure hf hg hfg φ n,
    coe_koopmanL2ZPow_ofNat hf hg hfg n, inner_koopmanL2CLM_pow_self_left f hf n φ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)

end KoopmanSpectralMeasure

/-! ### 3. Filtered spectral density approximation -/

section FilteredSpectralDensity

/-- **Filtered spectral density approximation** of order `M : ℕ` for a filter kernel `filt : ℝ → ℝ`
and Fourier sequence `a : ℤ → ℂ`, evaluated at angle `θ : ℝ`. -/
noncomputable def spectralDensityApprox (filt : ℝ → ℝ) (a : ℤ → ℂ) (M : ℕ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
    (filt ((n : ℝ) / M) : ℂ) * a n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))

/-- Definitional unfolding of `MeasureTheory.spectralDensityApprox`. -/
lemma spectralDensityApprox_def (filt : ℝ → ℝ) (a : ℤ → ℂ) (M : ℕ) (θ : ℝ) :
    spectralDensityApprox filt a M θ =
      ∑ n ∈ Finset.Icc (-(M : ℤ)) M,
        (filt ((n : ℝ) / M) : ℂ) * a n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) :=
  rfl

/-- Under an even filter `filt (-x) = filt x` and conjugate-symmetric coefficients
`a (-n) = star (a n)`, `MeasureTheory.spectralDensityApprox` is invariant under complex
conjugation. -/
theorem spectralDensityApprox_conj_eq {filt : ℝ → ℝ} (hfilt : ∀ x, filt (-x) = filt x)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, a (-n) = star (a n)) (M : ℕ) (θ : ℝ) :
    star (spectralDensityApprox filt a M θ) = spectralDensityApprox filt a M θ := by
  rw [spectralDensityApprox_def, star_sum]
  refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun n hn ↦ ⟨-n, ?_, neg_neg n⟩) (fun n _ ↦ ?_)
  · simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨neg_le_neg hn.2, neg_le.mp hn.1⟩
  · simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨neg_le_neg hn.2, neg_le.mp hn.1⟩
  · have hha : (starRingEnd ℂ) (a n) = a (-n) := (ha n).symm
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, hha, ← Complex.exp_conj]
    have harg : (starRingEnd ℂ) (Complex.I * (n : ℂ) * (θ : ℂ)) =
        Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) := by
      simp only [map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, Int.cast_neg]
      ring
    have hfilt_arg : filt ((((-n : ℤ) : ℝ) / (M : ℝ))) = filt ((n : ℝ) / M) := by
      rw [Int.cast_neg, neg_div, hfilt]
    rw [harg, hfilt_arg]
    ring

/-- Under an even filter and conjugate-symmetric coefficients, `MeasureTheory.spectralDensityApprox`
is purely real (`im = 0`). -/
theorem spectralDensityApprox_im_eq_zero {filt : ℝ → ℝ} (hfilt : ∀ x, filt (-x) = filt x)
    {a : ℤ → ℂ} (ha : ∀ n : ℤ, a (-n) = star (a n)) (M : ℕ) (θ : ℝ) :
    (spectralDensityApprox filt a M θ).im = 0 :=
  Complex.conj_eq_iff_im.mp (spectralDensityApprox_conj_eq hfilt ha M θ)

private lemma intervalIntegral_exp_I_int_mul (n : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · have hcn : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hint := integral_exp_mul_complex (a := -Real.pi) (b := Real.pi) hcn
    have hexp_eq : Complex.exp (Complex.I * (n : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [show Complex.I * (n : ℂ) * (Real.pi : ℂ) =
          Complex.I * (n : ℂ) * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hint, hexp_eq, sub_self, zero_div]

/-- Exact integral of `MeasureTheory.spectralDensityApprox` over `(-π, π]`: all nonzero Fourier
modes integrate to `0`, leaving `(2 * Real.pi : ℂ) * (filt 0 : ℂ) * a 0`. -/
theorem intervalIntegral_spectralDensityApprox (filt : ℝ → ℝ) (a : ℤ → ℂ) (M : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, spectralDensityApprox filt a M θ =
      (2 * Real.pi : ℂ) * (filt 0 : ℂ) * a 0 := by
  simp_rw [spectralDensityApprox_def]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  have hterm : ∀ n ∈ Finset.Icc (-(M : ℤ)) M,
      ∫ θ in (-Real.pi)..Real.pi,
        (filt ((n : ℝ) / M) : ℂ) * a n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) * (filt 0 : ℂ) * a 0 else 0 := fun n _ ↦ by
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_I_int_mul]
    split_ifs with hn
    · subst hn
      simp only [Int.cast_zero, zero_div]
      ring
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M :=
    Finset.mem_Icc.mpr ⟨neg_nonpos.mpr (Nat.cast_nonneg M), Nat.cast_nonneg M⟩
  simp [h0]

/-- Mass integral of the filtered spectral density built from `koopmanAngleFourierCoeff` of
`koopmanAngleMeasure` equals `(filt 0 : ℂ) * (‖φ‖ ^ 2 : ℂ)`. -/
theorem intervalIntegral_spectralDensityApprox_koopmanAngle {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → X} (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hfg : f ∘ g =ᵐ[μ] id) (filt : ℝ → ℝ) (M : ℕ) (φ : Lp ℂ 2 μ) :
    ∫ θ in (-Real.pi)..Real.pi,
      spectralDensityApprox filt
        (koopmanAngleFourierCoeff (koopmanAngleMeasure hf hg hfg φ)) M θ =
      (filt 0 : ℂ) * (‖φ‖ ^ 2 : ℂ) := by
  rw [intervalIntegral_spectralDensityApprox, koopmanAngleFourierCoeff_koopmanAngleMeasure,
    koopmanL2ZPow_zero, OneMemClass.coe_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  calc
    (2 * (Real.pi : ℂ)) * (filt 0 : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * (‖φ‖ ^ 2 : ℂ)) =
        ((2 * (Real.pi : ℂ)) * (2 * (Real.pi : ℂ))⁻¹) * ((filt 0 : ℂ) * (‖φ‖ ^ 2 : ℂ)) := by
      ring
    _ = (filt 0 : ℂ) * (‖φ‖ ^ 2 : ℂ) := by rw [mul_inv_cancel₀ h2pi, one_mul]

end FilteredSpectralDensity

/-! ### 4. Concrete spectral witnesses -/

section Witnesses

private lemma norm_fourier_one (z : AddCircle (1 : ℝ)) : ‖@AddCircle.fourier 1 1 z‖ = 1 := by
  rw [AddCircle.fourier_one]
  exact Circle.norm_coe _

private lemma norm_fourierLp_one :
    ‖AddCircle.fourierLp (T := (1 : ℝ)) 2 (1 : ℤ)‖ = 1 :=
  (AddCircle.orthonormal_fourier (T := 1)).1 (1 : ℤ)

/-- **Dirac collapse witness for irrational circle rotation**: for rotation by `√2` on
`(AddCircle (1 : ℝ), AddCircle.haarAddCircle)` and the first Fourier mode `fourierLp 2 1`, the
scalar Koopman spectral measure is the Dirac mass at `fourier 1 a`. -/
theorem irrationalRotation_koopmanScalarMeasure_fourierLp_one
    (hf : MeasurePreserving (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    (hg : MeasurePreserving (-((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    (hfg : (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·) ∘
      (-((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·) =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
      id) :
    koopmanScalarMeasure hf hg hfg (AddCircle.fourierLp (T := 1) 2 1) =
      Measure.dirac ⟨@AddCircle.fourier 1 1 ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)),
        mem_sphere_zero_iff_norm.mpr (by rw [AddCircle.fourier_one]; exact Circle.norm_coe _)⟩ := by
  let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  let z₁ : Metric.sphere (0 : ℂ) 1 :=
    ⟨@AddCircle.fourier 1 1 a, mem_sphere_zero_iff_norm.mpr (norm_fourier_one a)⟩
  let ν := koopmanScalarMeasure hf hg hfg (AddCircle.fourierLp (T := 1) 2 1)
  have hprob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_koopmanScalarMeasure hf hg hfg norm_fourierLp_one
  let U := koopmanL2CLM (a + ·) hf
  have hU := koopmanL2CLM_mem_unitary hf hg hfg
  let gmap : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ (z : ℂ) - z₁.val, continuous_subtypeVal.sub continuous_const⟩
  have hint0 : ∫ z : Metric.sphere (0 : ℂ) 1, ‖(z : ℂ) - z₁.val‖ ^ 2 ∂ν = 0 := by
    have hsq := (unitarySpectralPVM U hU).norm_sq_integral_apply
      (BoundedBorelFunction.ofContinuousMap gmap) (AddCircle.fourierLp (T := 1) 2 1)
    simp only [BoundedBorelFunction.ofContinuousMap_apply, gmap, ContinuousMap.coe_mk] at hsq
    have hint_op :
        (unitarySpectralPVM U hU).integral (BoundedBorelFunction.ofContinuousMap gmap) =
          U - z₁.val • ContinuousLinearMap.id ℂ
            (Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) := by
      rw [unitarySpectralPVM_integral_continuous]
      have hgmap : gmap = circleIdMap - algebraMap ℂ C(Metric.sphere (0 : ℂ) 1, ℂ) z₁.val := by
        ext z
        simp [gmap, circleIdMap]
      rw [hgmap, map_sub, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, circleIdMap,
        unitaryCircleRep_id, ContinuousLinearMap.one_def]
    obtain ⟨_, heig, _, _⟩ := irrationalRotation_koopmanL2CLM_fourier_one
    have hzero_vec : (unitarySpectralPVM U hU).integral
        (BoundedBorelFunction.ofContinuousMap gmap) (AddCircle.fourierLp (T := 1) 2 1) = 0 := by
      rw [hint_op, sub_apply, smul_apply, ContinuousLinearMap.id_apply]
      exact sub_eq_zero.mpr heig
    rw [hzero_vec, norm_zero, sq, mul_zero] at hsq
    exact hsq.symm
  have hint_nonneg : Integrable (fun z : Metric.sphere (0 : ℂ) 1 ↦ ‖(z : ℂ) - z₁.val‖ ^ 2) ν := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop
  have hae : ∀ᵐ z ∂ν, z = z₁ := by
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun z ↦ sq_nonneg _) hint_nonneg).mp hint0
    refine hae0.mono fun z hz ↦ ?_
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz)))
  have hae_null : ν {z | ¬ z = z₁} = 0 := ae_iff.mp hae
  refine Measure.ext fun B hB ↦ ?_
  by_cases hz₁ : z₁ ∈ B
  · have hsub : Bᶜ ⊆ {z | ¬ z = z₁} := fun z (hz : z ∉ B) (hzeq : z = z₁) ↦ hz (hzeq ▸ hz₁)
    have hBc : ν Bᶜ = 0 := measure_mono_null hsub hae_null
    have hcompl := measure_compl hB (measure_ne_top ν B)
    rw [hBc, measure_univ] at hcompl
    have hB1 : ν B = 1 :=
      le_antisymm ((measure_mono (Set.subset_univ B)).trans_eq measure_univ)
        (tsub_eq_zero_iff_le.mp hcompl.symm)
    rw [hB1, Measure.dirac_apply' _ hB, Set.indicator_of_mem hz₁, Pi.one_apply]
  · have hsub : B ⊆ {z | ¬ z = z₁} := fun z (hz : z ∈ B) (hzeq : z = z₁) ↦ hz₁ (hzeq ▸ hz)
    have hB0 : ν B = 0 := measure_mono_null hsub hae_null
    rw [hB0, Measure.dirac_apply' _ hB, Set.indicator_of_notMem hz₁]

/-- The Koopman angle measure of `fourierLp 2 1` under irrational rotation by `√2` is the Dirac
measure at `circleArg ⟨@fourier 1 1 a, ...⟩`. -/
theorem irrationalRotation_koopmanAngleMeasure_fourierLp_one
    (hf : MeasurePreserving (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    (hg : MeasurePreserving (-((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    (hfg : (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·) ∘
      (-((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·) =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
      id) :
    koopmanAngleMeasure hf hg hfg (AddCircle.fourierLp (T := 1) 2 1) =
      Measure.dirac (circleArg ⟨@AddCircle.fourier 1 1 ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)),
        mem_sphere_zero_iff_norm.mpr
            (by rw [AddCircle.fourier_one]; exact Circle.norm_coe _)⟩) := by
  rw [koopmanAngleMeasure_def, irrationalRotation_koopmanScalarMeasure_fourierLp_one hf hg hfg,
    Measure.map_dirac' measurable_circleArg]

/-- Exact evaluation of the `n`-th Fourier coefficient of the Koopman angle measure of
`fourierLp 2 1` under irrational rotation by `√2`. -/
theorem irrationalRotation_koopmanAngleFourierCoeff_fourierLp_one
    (hf : MeasurePreserving (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    (hg : MeasurePreserving (-((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·)
      (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩))
    (hfg : (((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·) ∘
      (-((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ)) + ·) =ᵐ[@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩]
      id) (n : ℤ) :
    koopmanAngleFourierCoeff (koopmanAngleMeasure hf hg hfg (AddCircle.fourierLp (T := 1) 2 1)) n =
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * Real.sqrt 2) := by
  let a : AddCircle (1 : ℝ) := ((Real.sqrt 2 : ℝ) : AddCircle (1 : ℝ))
  let z₁ : Metric.sphere (0 : ℂ) 1 :=
    ⟨@AddCircle.fourier 1 1 a, mem_sphere_zero_iff_norm.mpr (norm_fourier_one a)⟩
  rw [irrationalRotation_koopmanAngleMeasure_fourierLp_one hf hg hfg,
    koopmanAngleFourierCoeff_def, integral_dirac,
    show (-Complex.I * (n : ℂ) * (circleArg z₁ : ℂ)) =
      ((-n : ℤ) : ℂ) * (Complex.I * (circleArg z₁ : ℂ)) by push_cast; ring,
    Complex.exp_intCast_mul, exp_I_mul_circleArg]
  have hfour : (@AddCircle.fourier 1 1 a) = Complex.exp (2 * Real.pi * Complex.I * Real.sqrt 2) :=
    by
    dsimp [a]
    simpa [div_one] using @AddCircle.fourier_coe_apply 1 1 (Real.sqrt 2)
  change (2 * (Real.pi : ℂ))⁻¹ * (@AddCircle.fourier 1 1 a) ^ (-n) = _
  rw [hfour, ← Complex.exp_intCast_mul]
  congr 2
  push_cast
  ring

/-- **Sharpness counterexample for non-even filters**: when the filter `filt` fails evenness,
`MeasureTheory.spectralDensityApprox filt a M θ` need not be real even when `a (-n) = star (a n)`.
-/
theorem heavisideFilter_spectralDensityApprox_im_eq_one :
    let filt : ℝ → ℝ := fun x ↦ if 0 ≤ x then 1 else 0
    let a : ℤ → ℂ := fun _ ↦ 1
    filt (-1) ≠ filt 1 ∧
      (∀ n : ℤ, a (-n) = star (a n)) ∧
      (spectralDensityApprox filt a 1 (Real.pi / 2)).im = 1 := by
  intro filt a
  refine ⟨by norm_num [filt], fun _ ↦ by simp [a], ?_⟩
  have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} := by decide
  rw [spectralDensityApprox_def, hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hm1 : filt ((((-1 : ℤ) : ℝ) / (1 : ℕ))) = 0 := by norm_num [filt]
  have h0 : filt ((((0 : ℤ) : ℝ) / (1 : ℕ))) = 1 := by norm_num [filt]
  have hp1 : filt ((((1 : ℤ) : ℝ) / (1 : ℕ))) = 1 := by norm_num [filt]
  have hexp : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat]
    simpa [mul_comm] using Complex.exp_pi_div_two_mul_I
  rw [hm1, h0, hp1]
  simp only [a, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, Int.cast_one,
    Complex.ofReal_zero, Complex.ofReal_one, zero_mul, zero_add, one_mul, mul_one]
  rw [hexp]
  simp

/-- Existential witness that non-even filters can break real-valuedness of
`MeasureTheory.spectralDensityApprox`. -/
theorem exists_nonEven_filter_spectralDensityApprox_im_ne_zero :
    ∃ (filt : ℝ → ℝ) (a : ℤ → ℂ) (M : ℕ) (θ : ℝ),
      (∀ n : ℤ, a (-n) = star (a n)) ∧ (spectralDensityApprox filt a M θ).im ≠ 0 := by
  obtain ⟨_, ha, him⟩ := heavisideFilter_spectralDensityApprox_im_eq_one
  exact ⟨fun x ↦ if 0 ≤ x then 1 else 0, fun _ ↦ 1, 1, Real.pi / 2, ha, by simp [him]⟩

end Witnesses

end MeasureTheory
