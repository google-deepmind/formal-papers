/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Normalized Measures, Polar Integration, and Sphere Moments on the Complex Unit Ball

This module develops the measure-theoretic foundations of function theory on the complex unit ball
`B_n = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1` and its boundary sphere
`S_n = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1`:

* The normalized Lebesgue volume probability measure `Complex.unitBallVolume` (`dv`) on `B_n`,
  its unitary invariance, and integral/integrability transfer lemmas.
* The normalized unitary-invariant surface probability measure `Complex.unitSphereMeasure` (`dσ`)
  on `S_n`, transitive unitary action moving any vector onto the first coordinate axis, and
  circular phase-rotation invariance.
* Polar-coordinate integration formulas on `B_n` for nonnegative measurable functions, Bochner
  integrable vector-valued functions, and radial functions.
* The family of weighted Bergman probability measures `Complex.weightedBallVolume` (`dv_β`,
  `β > -1`) with normalizing constant `Complex.weightedBallNormConst`, together with the weak
  boundary limit `dv_β → dσ` as `β → -1⁺` for continuous functions and uniformly convergent
  families on the closed unit ball.
* Coordinate monomial orthogonality and exact even moments
  `∫ ξ, ‖ξ 0‖ ^ (2 * k) ∂(unitSphereMeasure n) = k! (n - 1)! / (k + n - 1)!` on `S_n`.

## Main declarations

* `Complex.unitBallVolume`, `Complex.unitBallVolume_def`, `Complex.unitBallVolume_apply_univ`,
  `Complex.isProbabilityMeasure_unitBallVolume`, `Complex.instIsProbabilityMeasureUnitBallVolume`,
  `Complex.ae_mem_ball_unitBallVolume`, `Complex.ae_norm_lt_one_unitBallVolume`,
  `Complex.lintegral_unitBallVolume_eq`, `Complex.integral_unitBallVolume_eq`,
  `Complex.integrable_unitBallVolume_iff`,
  `Complex.measurePreserving_unitBallVolume_linearIsometryEquiv`.
* `Complex.unitSphereMeasure`, `Complex.unitSphereMeasure_def`,
  `Complex.unitSphereMeasure_apply_univ`, `Complex.instIsProbabilityMeasureUnitSphereMeasure`,
  `Complex.sphereLinearIsometryMap`, `Complex.sphereLinearIsometryMap_coe`,
  `Complex.measurePreserving_unitSphereMeasure_linearIsometryEquiv`,
  `Complex.integral_unitSphereMeasure_linearIsometryEquiv`,
  `Complex.lintegral_unitSphereMeasure_linearIsometryEquiv`,
  `Complex.exists_linearIsometryEquiv_map_eq_norm_smul_single`,
  `Complex.integral_unitSphereMeasure_smul_unit`.
* `Complex.lintegral_unitBallVolume_eq_polar`, `Complex.integral_unitBallVolume_eq_polar`,
  `Complex.integral_unitBallVolume_radial`.
* `Complex.weightedBallNormConst`, `Complex.weightedBallNormConst_def`,
  `Complex.weightedBallNormConst_pos`, `Complex.weightedBallVolume`,
  `Complex.weightedBallVolume_def`, `Complex.weightedBallVolume_apply_univ`,
  `Complex.isProbabilityMeasure_weightedBallVolume`, `Complex.lintegral_weightedBallVolume_eq`,
  `Complex.integral_weightedBallVolume_eq`, `Complex.integrable_weightedBallVolume_iff`,
  `Complex.tendsto_integral_weightedBallVolume_to_sphere`,
  `Complex.tendsto_integral_weightedBallVolume_uniform_to_sphere`.
* `Complex.integral_unitSphereMeasure_coord_pow_mul_conj_eq_zero`,
  `Complex.integral_unitSphereMeasure_norm_coord_pow`,
  `Complex.integral_unitSphereMeasure_norm_coord_pow_eq_gamma`.

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### Private dimensional, linear-isometry, and volume helpers -/

private noncomputable def toRealLinearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (U : E ≃ₗᵢ[ℂ] F) :
    E ≃ₗᵢ[ℝ] F where
  toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
  norm_map' := U.norm_map

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  have h := Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))
  rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h
  exact h.symm

private lemma nontrivial_euclideanSpace_complex (n : ℕ) [NeZero n] :
    Nontrivial (EuclideanSpace ℂ (Fin n)) := by
  refine ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v 0) h
  simp at h0

private lemma volume_ball_complex_eq (n : ℕ) [NeZero n] (r : ℝ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 r) =
      ENNReal.ofReal r ^ (2 * n) * ENNReal.ofReal (Real.pi ^ n / (n.factorial : ℝ)) := by
  have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
  have hdim := finrank_real_euclideanSpace_complex n
  simpa [hdim] using
    InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℂ (Fin n)) hdim 0 r

private lemma volume_unitBall_complex_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1) =
      ENNReal.ofReal (Real.pi ^ n / (n.factorial : ℝ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · let e : EuclideanSpace ℂ (Fin 0) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
        left_inv := fun x ↦ Subsingleton.elim _ _, right_inv := fun x ↦ Subsingleton.elim _ _,
        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp,
        norm_map' := fun x ↦ by rw [Subsingleton.elim x 0]; simp }
    have hball : ball (0 : EuclideanSpace ℂ (Fin 0)) 1 = univ := by
      ext x; simp [Subsingleton.elim x 0]
    have hvol : (volume : Measure (EuclideanSpace ℂ (Fin 0))) univ = 1 := by
      have hmp := e.measurePreserving
      have huniv : (volume : Measure (EuclideanSpace ℝ (Fin 0))) univ = 1 := by
        rw [volume_euclideanSpace_eq_dirac]; simp
      rw [← hmp.map_eq, Measure.map_apply e.continuous.measurable MeasurableSet.univ,
        preimage_univ] at huniv
      exact huniv
    simp [hball, hvol]
  · have _ : NeZero n := ⟨hn⟩
    simpa using volume_ball_complex_eq n 1

private lemma volume_unitBall_complex_ne_zero (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1) ≠ 0 := by
  rw [volume_unitBall_complex_eq]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

private lemma volume_unitBall_complex_ne_top (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1) ≠ ⊤ := by
  rw [volume_unitBall_complex_eq]
  exact ENNReal.ofReal_ne_top

private lemma volume_unitBall_complex_real_eq (n : ℕ) :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 1) =
      Real.pi ^ n / (n.factorial : ℝ) := by
  rw [Measure.real_def, volume_unitBall_complex_eq, ENNReal.toReal_ofReal (by positivity)]

private lemma toSphere_complex_univ_eq (n : ℕ) [NeZero n] :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere univ =
      (2 * n : ℝ≥0∞) * (volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1) := by
  have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
  rw [Measure.toSphere_apply_univ, finrank_real_euclideanSpace_complex]
  push_cast
  rfl

private lemma toSphere_complex_real_univ_eq (n : ℕ) [NeZero n] :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere.real univ =
      (2 * (n : ℝ)) * (volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 1) := by
  have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
  rw [Measure.toSphere_real_apply_univ, finrank_real_euclideanSpace_complex]
  push_cast
  rfl

private lemma toSphere_complex_univ_ne_zero (n : ℕ) [NeZero n] :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere univ ≠ 0 := by
  rw [toSphere_complex_univ_eq]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne n)))
    (volume_unitBall_complex_ne_zero n)

private lemma toSphere_complex_univ_ne_top (n : ℕ) [NeZero n] :
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere univ ≠ ⊤ := by
  rw [toSphere_complex_univ_eq]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top n))
    (volume_unitBall_complex_ne_top n)

/-! ### 1. Normalized volume measure `dv` on the complex unit ball -/

section UnitBallVolume

/-- The normalized Lebesgue volume probability measure `dv` on the open unit ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
noncomputable def unitBallVolume (n : ℕ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  ((volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1))⁻¹ • volume.restrict (ball 0 1)

/-- Defining formula for `Complex.unitBallVolume`. -/
theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1))⁻¹ •
        volume.restrict (ball 0 1) := by
  rfl

/-- `Complex.unitBallVolume n` assigns total mass `1` to `Set.univ`. -/
theorem unitBallVolume_apply_univ (n : ℕ) : unitBallVolume n univ = 1 := by
  rw [unitBallVolume_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (volume_unitBall_complex_ne_zero n)
    (volume_unitBall_complex_ne_top n)

/-- `Complex.unitBallVolume n` is a probability measure. -/
theorem isProbabilityMeasure_unitBallVolume (n : ℕ) :
    IsProbabilityMeasure (unitBallVolume n) :=
  ⟨unitBallVolume_apply_univ n⟩

/-- `IsProbabilityMeasure` instance for `Complex.unitBallVolume`. -/
instance instIsProbabilityMeasureUnitBallVolume {n : ℕ} :
    IsProbabilityMeasure (unitBallVolume n) :=
  isProbabilityMeasure_unitBallVolume n

/-- Almost every point with respect to `Complex.unitBallVolume n` lies in the open unit ball. -/
theorem ae_mem_ball_unitBallVolume (n : ℕ) :
    ∀ᵐ u ∂(unitBallVolume n), u ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  rw [unitBallVolume_def, ae_iff, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball]
  have hempty : {u : EuclideanSpace ℂ (Fin n) | ¬ u ∈ ball 0 1} ∩ ball 0 1 = ∅ := by
    ext u; simp
  rw [hempty, measure_empty, mul_zero]

/-- Almost every point with respect to `Complex.unitBallVolume n` has norm strictly less than `1`.
-/
theorem ae_norm_lt_one_unitBallVolume (n : ℕ) :
    ∀ᵐ u ∂(unitBallVolume n), ‖u‖ < 1 := by
  filter_upwards [ae_mem_ball_unitBallVolume n] with u hu
  simpa [mem_ball_zero_iff] using hu

/-- Lower Lebesgue integration with respect to `Complex.unitBallVolume n`. -/
theorem lintegral_unitBallVolume_eq {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ u, f u ∂(unitBallVolume n) =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1))⁻¹ *
        ∫⁻ u in ball 0 1, f u := by
  rw [unitBallVolume_def, lintegral_smul_measure, smul_eq_mul]

/-- Bochner integration with respect to `Complex.unitBallVolume n`. -/
theorem integral_unitBallVolume_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℂ (Fin n) → F) :
    ∫ u, f u ∂(unitBallVolume n) =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).real (ball 0 1))⁻¹ •
        ∫ u in ball 0 1, f u := by
  rw [unitBallVolume_def, integral_smul_measure, ENNReal.toReal_inv, Measure.real_def]

/-- Integrability with respect to `Complex.unitBallVolume n` is equivalent to integrability on the
open unit ball with respect to Lebesgue measure. -/
theorem integrable_unitBallVolume_iff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℂ (Fin n) → F} :
    Integrable f (unitBallVolume n) ↔ IntegrableOn f (ball 0 1) volume := by
  rw [unitBallVolume_def, integrable_smul_measure]
  · rfl
  · exact ENNReal.inv_ne_zero.mpr (volume_unitBall_complex_ne_top n)
  · exact ENNReal.inv_ne_top.mpr (volume_unitBall_complex_ne_zero n)

/-- Every complex linear isometry equivalence preserves `Complex.unitBallVolume n`. -/
theorem measurePreserving_unitBallVolume_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    MeasurePreserving U (unitBallVolume n) (unitBallVolume n) := by
  let Uℝ := toRealLinearIsometryEquiv U
  have hpre : Uℝ ⁻¹' ball (0 : EuclideanSpace ℂ (Fin n)) 1 = ball 0 1 := by
    ext x; simp [Uℝ, toRealLinearIsometryEquiv]
  have hrest :
      MeasurePreserving U ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict (ball 0 1))
        (volume.restrict (ball 0 1)) := by
    refine ⟨U.continuous.measurable, ?_⟩
    have hmap := Uℝ.measurePreserving.restrict_preimage_emb Uℝ.toHomeomorph.measurableEmbedding
      (ball 0 1)
    rw [hpre] at hmap
    exact hmap.map_eq
  rw [unitBallVolume_def]
  exact hrest.smul_measure _

end UnitBallVolume

/-! ### 2. Normalized rotation-invariant surface measure `dσ` on the unit sphere -/

section UnitSphereMeasure

/-- The normalized rotation-invariant surface probability measure `dσ` on the unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1`. -/
noncomputable def unitSphereMeasure (n : ℕ) :
    Measure (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
  ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere

/-- Defining formula for `Complex.unitSphereMeasure`. -/
theorem unitSphereMeasure_def (n : ℕ) :
    unitSphereMeasure n =
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  rfl

/-- `Complex.unitSphereMeasure n` assigns total mass `1` to `Set.univ` for `n ≠ 0`. -/
theorem unitSphereMeasure_apply_univ (n : ℕ) [NeZero n] :
    unitSphereMeasure n univ = 1 := by
  rw [unitSphereMeasure_def, smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (toSphere_complex_univ_ne_zero n)
    (toSphere_complex_univ_ne_top n)

/-- `IsProbabilityMeasure` instance for `Complex.unitSphereMeasure` when `n ≠ 0`. -/
instance instIsProbabilityMeasureUnitSphereMeasure {n : ℕ} [NeZero n] :
    IsProbabilityMeasure (unitSphereMeasure n) :=
  ⟨unitSphereMeasure_apply_univ n⟩

/-- The restriction of a complex linear isometry equivalence of `EuclideanSpace ℂ (Fin n)` to the
unit sphere. -/
def sphereLinearIsometryMap {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  Subtype.map U fun x hx ↦ by simpa using hx

/-- Coercing `Complex.sphereLinearIsometryMap U ξ` back to `EuclideanSpace ℂ (Fin n)` yields
`U ξ`. -/
@[simp]
theorem sphereLinearIsometryMap_coe {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (sphereLinearIsometryMap U ξ : EuclideanSpace ℂ (Fin n)) = U ξ := by
  rfl

private noncomputable def sphereLinearIsometryHomeomorph {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 where
  toFun := sphereLinearIsometryMap U
  invFun := sphereLinearIsometryMap U.symm
  left_inv ξ := by ext; simp
  right_inv ξ := by ext; simp
  continuous_toFun := U.continuous.subtype_map _
  continuous_invFun := U.symm.continuous.subtype_map _

/-- Every complex linear isometry equivalence preserves `Complex.unitSphereMeasure n`. -/
theorem measurePreserving_unitSphereMeasure_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    MeasurePreserving (sphereLinearIsometryMap U) (unitSphereMeasure n) (unitSphereMeasure n) := by
  let Uℝ := toRealLinearIsometryEquiv U
  have hmp_toSphere :
      MeasurePreserving (sphereLinearIsometryMap U)
        (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere
        (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
    refine ⟨U.continuous.measurable.subtype_map _, ?_⟩
    have hmap := LinearIsometryEquiv.map_toSphere Uℝ (volume : Measure (EuclideanSpace ℂ (Fin n)))
    rw [Uℝ.measurePreserving.map_eq] at hmap
    exact hmap
  rw [unitSphereMeasure_def]
  exact hmp_toSphere.smul_measure _

/-- Bochner integrals against `Complex.unitSphereMeasure n` are invariant under complex linear
isometry equivalences. -/
theorem integral_unitSphereMeasure_linearIsometryEquiv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (f : EuclideanSpace ℂ (Fin n) → F) :
    ∫ ξ, f (U (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
      ∫ ξ, f ξ ∂(unitSphereMeasure n) := by
  have hemb := (sphereLinearIsometryHomeomorph U).measurableEmbedding
  simpa [sphereLinearIsometryMap_coe] using
    (measurePreserving_unitSphereMeasure_linearIsometryEquiv U).integral_comp hemb
      (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ξ)

/-- Lower Lebesgue integrals against `Complex.unitSphereMeasure n` are invariant under complex
linear isometry equivalences. -/
theorem lintegral_unitSphereMeasure_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ ξ, f (U (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
      ∫⁻ ξ, f ξ ∂(unitSphereMeasure n) := by
  have hemb := (sphereLinearIsometryHomeomorph U).measurableEmbedding
  simpa [sphereLinearIsometryMap_coe] using
    (measurePreserving_unitSphereMeasure_linearIsometryEquiv U).lintegral_comp_emb hemb
      (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ f ξ)

/-- For any vector `w ∈ EuclideanSpace ℂ (Fin n)` (`n ≠ 0`), there is a complex linear isometry
equivalence mapping `w` to `(‖w‖ : ℂ) • EuclideanSpace.single 0 1`. -/
theorem exists_linearIsometryEquiv_map_eq_norm_smul_single {n : ℕ} [NeZero n]
    (w : EuclideanSpace ℂ (Fin n)) :
    ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      U w = (‖w‖ : ℂ) • EuclideanSpace.single 0 1 := by
  by_cases hw : w = 0
  · exact ⟨LinearIsometryEquiv.refl ℂ _, by simp [hw]⟩
  · set e₀ : EuclideanSpace ℂ (Fin n) := ((‖w‖ : ℂ)⁻¹) • w
    have hnorm_w : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, hnorm_w]
    have hv : Orthonormal ℂ (({0} : Set (Fin n)).domRestrict fun _ : Fin n ↦ e₀) := by
      refine ⟨fun _ ↦ he₀, fun i j hij ↦ ?_⟩
      exact absurd (Subtype.ext (by rw [mem_singleton_iff.mp i.property,
        mem_singleton_iff.mp j.property])) hij
    obtain ⟨b, hb⟩ :=
      hv.exists_orthonormalBasis_extension_of_card_eq (finrank_euclideanSpace (𝕜 := ℂ))
    refine ⟨b.repr, ?_⟩
    have hw_eq : w = (‖w‖ : ℂ) • b 0 := by
      rw [hb 0 (mem_singleton 0), smul_smul,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_w), one_smul]
    conv_lhs => rw [hw_eq]
    rw [map_smul, b.repr_self]

/-- Bochner integrals against `Complex.unitSphereMeasure n` are invariant under multiplication by
any unimodular complex scalar `ζ` (`‖ζ‖ = 1`). -/
theorem integral_unitSphereMeasure_smul_unit {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (f : EuclideanSpace ℂ (Fin n) → F) :
    ∫ ξ, f (ζ • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) =
      ∫ ξ, f ξ ∂(unitSphereMeasure n) := by
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun x ↦ ζ • x
      invFun := fun x ↦ ζ⁻¹ • x
      left_inv := fun x ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hζ0, one_smul]
      right_inv := fun x ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hζ0, one_smul]
      map_add' := fun x y ↦ smul_add ζ x y
      map_smul' := fun c x ↦ smul_comm ζ c x
      norm_map' := fun x ↦ by change ‖ζ • x‖ = ‖x‖; rw [norm_smul, hζ, one_mul] }
  exact integral_unitSphereMeasure_linearIsometryEquiv U f

end UnitSphereMeasure

/-! ### 3. Polar integration on `B_n` -/

section PolarIntegration

/-- Polar-coordinate lower Lebesgue integration on the complex unit ball `B_n` (`n ≠ 0`). -/
theorem lintegral_unitBallVolume_eq_polar {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂(unitBallVolume n) =
      ∫⁻ r in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * (n : ℝ) * r ^ (2 * n - 1)) *
          ∫⁻ ξ, f (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) := by
  have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
  let g : EuclideanSpace ℂ (Fin n) → ℝ≥0∞ := (ball (0 : EuclideanSpace ℂ (Fin n)) 1).indicator f
  have hg : Measurable g := hf.indicator measurableSet_ball
  have hpol :
      ∫⁻ u in ball (0 : EuclideanSpace ℂ (Fin n)) 1, f u =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n - 1)) *
          ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            f (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere := by
    calc ∫⁻ u in ball (0 : EuclideanSpace ℂ (Fin n)) 1, f u
        = ∫⁻ u, g u ∂volume := (lintegral_indicator measurableSet_ball f).symm
      _ = ∫⁻ u : ({0}ᶜ : Set (EuclideanSpace ℂ (Fin n))), g u ∂(volume.comap Subtype.val) := by
          rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
      _ = ∫⁻ p : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 × Ioi (0 : ℝ),
            g ((p.2 : ℝ) • (p.1 : EuclideanSpace ℂ (Fin n)))
            ∂((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere.prod
              (Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1))) := by
          rw [← (volume : Measure (EuclideanSpace ℂ (Fin n)))
            |>.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
            (homeomorphUnitSphereProd (EuclideanSpace ℂ (Fin n))).measurableEmbedding]
          exact lintegral_congr fun x ↦
            (congrArg g (TauCeti.homeomorphUnitSphereProd_snd_smul_fst x)).symm
      _ = ∫⁻ r : Ioi (0 : ℝ),
            ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              g ((r : ℝ) • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere
            ∂(Measure.volumeIoiPow (2 * n - 1)) := by
          have hm : Measurable fun p : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 × Ioi (0 : ℝ) ↦
              (p.2 : ℝ) • (p.1 : EuclideanSpace ℂ (Fin n)) := by fun_prop
          rw [finrank_real_euclideanSpace_complex]
          exact lintegral_prod_symm _ (hg.comp hm).aemeasurable
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n - 1)) *
            ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              g (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere :=
          TauCeti.lintegral_volumeIoiPow (2 * n - 1)
            (fun r ↦ ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              g (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere)
      _ = ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (2 * n - 1)) *
            ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
              f (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere := by
          have hinner : ∀ r ∈ Ioi (0 : ℝ),
              ENNReal.ofReal (r ^ (2 * n - 1)) *
                  ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
                    g (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere =
                (Iio (1 : ℝ)).indicator (fun r ↦ ENNReal.ofReal (r ^ (2 * n - 1)) *
                  ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
                    f (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere) r := by
            intro r hr
            have hmem : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
                r • (ξ : EuclideanSpace ℂ (Fin n)) ∈ ball 0 1 ↔ r < 1 := fun ξ ↦ by
              rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
                Real.norm_of_nonneg (mem_Ioi.mp hr).le]
            by_cases hr1 : r < 1
            · rw [indicator_of_mem (mem_Iio.mpr hr1)]
              congr 1
              exact lintegral_congr fun ξ ↦ indicator_of_mem ((hmem ξ).mpr hr1) f
            · rw [indicator_of_notMem (by simpa using hr1)]
              have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
                  g (r • (ξ : EuclideanSpace ℂ (Fin n))) = 0 := fun ξ ↦
                indicator_of_notMem ((not_congr (hmem ξ)).mpr hr1) f
              simp [hpt]
          rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
            lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
            inter_comm, Ioi_inter_Iio]
  rw [lintegral_unitBallVolume_eq, hpol, ← lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (volume_unitBall_complex_ne_zero n))]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  have h2n0 : (2 * n : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have h2ntop : (2 * n : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.natCast_ne_top n)
  have h2n : ENNReal.ofReal (2 * (n : ℝ)) = (2 * n : ℝ≥0∞) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  set I : ℝ≥0∞ :=
    ∫⁻ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      f (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere
  rw [unitSphereMeasure_def, lintegral_smul_measure, smul_eq_mul, toSphere_complex_univ_eq,
    ENNReal.mul_inv (Or.inl h2n0) (Or.inl h2ntop), ENNReal.ofReal_mul (by positivity), h2n]
  calc ((volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1))⁻¹ *
        (ENNReal.ofReal (r ^ (2 * n - 1)) * I)
      = ENNReal.ofReal (r ^ (2 * n - 1)) *
          (((2 * n : ℝ≥0∞) * (2 * n : ℝ≥0∞)⁻¹) *
            ((volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1))⁻¹ * I) := by
        rw [ENNReal.mul_inv_cancel h2n0 h2ntop, one_mul]; ring
    _ = (2 * n : ℝ≥0∞) * ENNReal.ofReal (r ^ (2 * n - 1)) *
          ((2 * n : ℝ≥0∞)⁻¹ *
            ((volume : Measure (EuclideanSpace ℂ (Fin n))) (ball 0 1))⁻¹ * I) := by
        ring

/-- Polar-coordinate Bochner integration on the complex unit ball `B_n` (`n ≠ 0`). -/
theorem integral_unitBallVolume_eq_polar {n : ℕ} [NeZero n] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℂ (Fin n) → F}
    (hf : Integrable f (unitBallVolume n)) :
    ∫ u, f u ∂(unitBallVolume n) =
      ∫ r in Ioo (0 : ℝ) 1, (2 * (n : ℝ) * r ^ (2 * n - 1)) •
        ∫ ξ, f (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n) := by
  have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
  have hpol := TauCeti.setIntegral_ball_zero_eq_integral_Ioo (integrable_unitBallVolume_iff.mp hf)
  rw [finrank_real_euclideanSpace_complex] at hpol
  rw [integral_unitBallVolume_eq, hpol, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  rw [unitSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
    toSphere_complex_real_univ_eq, mul_inv, smul_smul, smul_smul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  congr 1
  field_simp [hn]

/-- Radial integration formula on the complex unit ball `B_n` (`n ≠ 0`). -/
theorem integral_unitBallVolume_radial {n : ℕ} [NeZero n] {g : ℝ → ℝ}
    (hg : IntegrableOn (fun r ↦ 2 * (n : ℝ) * r ^ (2 * n - 1) * g r) (Ioo 0 1) volume) :
    ∫ u, g ‖u‖ ∂(unitBallVolume n) =
      ∫ r in Ioo (0 : ℝ) 1, 2 * (n : ℝ) * r ^ (2 * n - 1) * g r := by
  have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hrad : IntegrableOn (fun r ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1) • g r)
      (Ioo 0 1) volume := by
    rw [finrank_real_euclideanSpace_complex]
    refine IntegrableOn.congr_fun (hg.const_mul (2 * (n : ℝ))⁻¹) (fun r _ ↦ ?_) measurableSet_Ioo
    simp only [smul_eq_mul]
    field_simp [hn]
  have hint : Integrable (fun u : EuclideanSpace ℂ (Fin n) ↦ g ‖u‖) (unitBallVolume n) :=
    integrable_unitBallVolume_iff.mpr ((integrableOn_fun_norm_addHaar (μ := volume)).mpr hrad)
  rw [integral_unitBallVolume_eq_polar hint]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hnorm : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ = r := fun ξ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]
  simp only [hnorm, integral_const, Measure.real_def, unitSphereMeasure_apply_univ,
    ENNReal.toReal_one, smul_eq_mul, one_mul]

end PolarIntegration

/-! ### 4. Weighted Bergman volume measures `dv_β` and boundary weak limit -/

section WeightedBallVolume

private lemma ofReal_beta_integrand {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : 0 ≤ 1 - t) :
    (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) =
      ((t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ) := by
  have h1 : (t : ℂ) ^ ((a : ℂ) - 1) = ((t ^ (a - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow ht0]
  have h2 : (1 - (t : ℂ)) ^ ((b : ℂ) - 1) = (((1 - t) ^ (b - 1) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.ofReal_cpow ht1]
  rw [h1, h2, Complex.ofReal_mul]

private lemma integrableOn_Ioo_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) volume := by
  have hIoo : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) (Ioo 0 1) volume :=
    (Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
      (by simpa using ha) (by simpa using hb)).1.mono_set Ioo_subset_Ioc_self
  refine IntegrableOn.congr_fun (Complex.reCLM.integrable_comp hIoo) (fun t ht ↦ ?_)
    measurableSet_Ioo
  simp [Complex.reCLM_apply, ofReal_beta_integrand ht.1.le (sub_nonneg.mpr ht.2.le)]

private lemma integral_Ioo_rpow_mul_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hIoo : IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)) (Ioo 0 1) volume :=
    (Complex.betaIntegral_convergent (u := (a : ℂ)) (v := (b : ℂ))
      (by simpa using ha) (by simpa using hb)).1.mono_set Ioo_subset_Ioc_self
  have hre_eq :
      ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) =
        (∫ t in Ioo (0 : ℝ) 1,
          (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1)).re := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hIoo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp [Complex.reCLM_apply, ofReal_beta_integrand ht.1.le (sub_nonneg.mpr ht.2.le)]
  have hbeta :
      ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((a : ℂ) - 1) * (1 - (t : ℂ)) ^ ((b : ℂ) - 1) =
        Complex.betaIntegral (a : ℂ) (b : ℂ) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rfl
  rw [hre_eq, hbeta, Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ)
      (by simpa using ha) (by simpa using hb),
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  norm_cast

private lemma sq_image_Ioo_zero_one :
    (fun r : ℝ ↦ r ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext t
  simp only [mem_image, mem_Ioo]
  refine ⟨fun ⟨r, ⟨hr0, hr1⟩, h⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
  exact ⟨Real.sqrt t, ⟨Real.sqrt_pos.mpr ht0, by rw [Real.sqrt_lt' (by norm_num)]; simpa using ht1⟩,
    Real.sq_sqrt ht0.le⟩

private lemma beta_sq_sub_pointwise {a b r : ℝ} (hr0 : 0 < r) :
    |2 * r| • ((r ^ 2) ^ (a - 1) * (1 - r ^ 2) ^ (b - 1)) =
      2 * r ^ (2 * a - 1) * (1 - r ^ 2) ^ (b - 1) := by
  have hpow : (r ^ 2) ^ (a - 1) = r ^ (2 * (a - 1)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; norm_cast
  have hpow2 : r * r ^ (2 * (a - 1)) = r ^ (2 * a - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one r]
    rw [← Real.rpow_add hr0]
    congr 1; ring
  rw [smul_eq_mul, abs_of_pos (by linarith : 0 < 2 * r), hpow]
  calc 2 * r * (r ^ (2 * (a - 1)) * (1 - r ^ 2) ^ (b - 1))
      = 2 * (r * r ^ (2 * (a - 1))) * (1 - r ^ 2) ^ (b - 1) := by ring
    _ = 2 * r ^ (2 * a - 1) * (1 - r ^ 2) ^ (b - 1) := by rw [hpow2]

private lemma integrableOn_Ioo_two_mul_rpow_mul_one_sub_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun r : ℝ ↦ 2 * r ^ (2 * a - 1) * (1 - r ^ 2) ^ (b - 1)) (Ioo 0 1) volume := by
  have hint := integrableOn_Ioo_rpow_mul_one_sub_rpow ha hb
  rw [← sq_image_Ioo_zero_one] at hint
  have hsub := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by nlinarith [hr₁.1, hr₂.1])
    (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))).mp hint
  exact IntegrableOn.congr_fun hsub (fun r hr ↦ beta_sq_sub_pointwise hr.1) measurableSet_Ioo

private lemma integral_Ioo_two_mul_rpow_mul_one_sub_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 * a - 1) * (1 - r ^ 2) ^ (b - 1) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Ioo 0 1) r :=
    fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r ^ 2) (Ioo (0 : ℝ) 1) :=
    fun r₁ hr₁ r₂ hr₂ h ↦ by nlinarith [hr₁.1, hr₂.1]
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1))
  rw [sq_image_Ioo_zero_one, integral_Ioo_rpow_mul_one_sub_rpow ha hb] at heq
  rw [heq]
  exact setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ (beta_sq_sub_pointwise hr.1).symm

/-- The normalizing constant `c_{n,β} = Γ(n + β + 1) / (Γ(n + 1) Γ(β + 1))` for the weighted
Bergman volume measure `dv_β` on `B_n`. -/
noncomputable def weightedBallNormConst (n : ℕ) (β : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) + β + 1) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 1))

/-- Defining formula for `Complex.weightedBallNormConst`. -/
theorem weightedBallNormConst_def (n : ℕ) (β : ℝ) :
    weightedBallNormConst n β =
      Real.Gamma ((n : ℝ) + β + 1) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 1)) := by
  rfl

/-- `Complex.weightedBallNormConst n β` is strictly positive whenever `-1 < β`. -/
theorem weightedBallNormConst_pos (n : ℕ) {β : ℝ} (hβ : -1 < β) :
    0 < weightedBallNormConst n β := by
  rw [weightedBallNormConst_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h1 : 0 < Real.Gamma ((n : ℝ) + β + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma ((n : ℝ) + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- The weighted Bergman volume measure `dv_β(u) = c_{n,β} (1 - ‖u‖²) ^ β dv(u)` on `B_n`. -/
noncomputable def weightedBallVolume (n : ℕ) (β : ℝ) : Measure (EuclideanSpace ℂ (Fin n)) :=
  (unitBallVolume n).withDensity
    (fun u ↦ ENNReal.ofReal (weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β))

/-- Defining formula for `Complex.weightedBallVolume`. -/
theorem weightedBallVolume_def (n : ℕ) (β : ℝ) :
    weightedBallVolume n β =
      (unitBallVolume n).withDensity
        (fun u ↦ ENNReal.ofReal (weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β)) := by
  rfl

private lemma measurable_weightedBallDensity (n : ℕ) (β : ℝ) :
    Measurable (fun u : EuclideanSpace ℂ (Fin n) ↦
      ENNReal.ofReal (weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β)) :=
  Measurable.ennreal_ofReal (measurable_const.mul
    ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const β))

private lemma rpow_two_mul_nat_sub_one (n : ℕ) [NeZero n] (r : ℝ) :
    r ^ (2 * (n : ℝ) - 1) = r ^ (2 * n - 1 : ℕ) := by
  have hn : n ≠ 0 := NeZero.ne n
  rw [← Real.rpow_natCast]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
  push_cast
  rfl

private lemma integrableOn_weightedRadialDensity (n : ℕ) [NeZero n] {β : ℝ} (hβ : -1 < β) :
    IntegrableOn
      (fun r : ℝ ↦ 2 * (n : ℝ) * r ^ (2 * n - 1) *
        (weightedBallNormConst n β * (1 - r ^ 2) ^ β))
      (Ioo 0 1) volume := by
  have hbeta := (integrableOn_Ioo_two_mul_rpow_mul_one_sub_sq
    (Nat.cast_pos.mpr (NeZero.pos n)) (by linarith : 0 < β + 1)).const_mul
    ((n : ℝ) * weightedBallNormConst n β)
  refine IntegrableOn.congr_fun hbeta (fun r _ ↦ ?_) measurableSet_Ioo
  rw [add_sub_cancel_right, rpow_two_mul_nat_sub_one n r]
  ring

private lemma integral_Ioo_weightedRadialDensity (n : ℕ) [NeZero n] {β : ℝ} (hβ : -1 < β) :
    ∫ r in Ioo (0 : ℝ) 1,
        2 * (n : ℝ) * r ^ (2 * n - 1) * (weightedBallNormConst n β * (1 - r ^ 2) ^ β) = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hβ_pos : 0 < β + 1 := by linarith
  have hcongr :
      ∫ r in Ioo (0 : ℝ) 1,
          2 * (n : ℝ) * r ^ (2 * n - 1) * (weightedBallNormConst n β * (1 - r ^ 2) ^ β) =
        ((n : ℝ) * weightedBallNormConst n β) *
          ∫ r in Ioo (0 : ℝ) 1, 2 * r ^ (2 * (n : ℝ) - 1) * (1 - r ^ 2) ^ (β + 1 - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    rw [add_sub_cancel_right, rpow_two_mul_nat_sub_one n r]
    ring
  rw [hcongr, integral_Ioo_two_mul_rpow_mul_one_sub_sq hn_pos hβ_pos, weightedBallNormConst_def,
    show (n : ℝ) + (β + 1) = (n : ℝ) + β + 1 by ring, Real.Gamma_add_one hn_pos.ne']
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  have hGβ : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos hβ_pos).ne'
  have hGs : Real.Gamma ((n : ℝ) + β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hn_pos.ne', hGn, hGβ, hGs]

/-- For every `β > -1`, `Complex.weightedBallVolume n β` assigns total mass `1` to `Set.univ`. -/
theorem weightedBallVolume_apply_univ (n : ℕ) {β : ℝ} (hβ : -1 < β) :
    weightedBallVolume n β univ = 1 := by
  rw [weightedBallVolume_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rcases eq_or_ne n 0 with rfl | hn
  · have hconst : weightedBallNormConst 0 β = 1 := by
      rw [weightedBallNormConst_def]
      have hGβ : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      simp [Real.Gamma_one, hGβ]
    have hpt : ∀ u : EuclideanSpace ℂ (Fin 0),
        ENNReal.ofReal (weightedBallNormConst 0 β * (1 - ‖u‖ ^ 2) ^ β) = 1 := fun u ↦ by
      rw [Subsingleton.elim u 0]; simp [hconst]
    simp [hpt]
  · have _ : NeZero n := ⟨hn⟩
    have _ : Nontrivial (EuclideanSpace ℂ (Fin n)) := nontrivial_euclideanSpace_complex n
    have hrad := integrableOn_weightedRadialDensity n hβ
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hint_rad :
        IntegrableOn
          (fun r : ℝ ↦ r ^ (Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) - 1) •
            (weightedBallNormConst n β * (1 - r ^ 2) ^ β))
          (Ioo 0 1) volume := by
      rw [finrank_real_euclideanSpace_complex]
      refine IntegrableOn.congr_fun (hrad.const_mul (2 * (n : ℝ))⁻¹) (fun r _ ↦ ?_)
        measurableSet_Ioo
      simp only [smul_eq_mul]
      field_simp [hn']
    have hint : Integrable (fun u : EuclideanSpace ℂ (Fin n) ↦
        weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) (unitBallVolume n) :=
      integrable_unitBallVolume_iff.mpr ((integrableOn_fun_norm_addHaar (μ := volume)).mpr hint_rad)
    have hnonneg :
        ∀ᵐ u ∂(unitBallVolume n), 0 ≤ weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β := by
      filter_upwards [ae_norm_lt_one_unitBallVolume n] with u hu
      exact mul_nonneg (weightedBallNormConst_pos n hβ).le
        (Real.rpow_nonneg (by nlinarith [norm_nonneg u]) β)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      integral_unitBallVolume_radial hrad, integral_Ioo_weightedRadialDensity n hβ,
      ENNReal.ofReal_one]

/-- For every `β > -1`, `Complex.weightedBallVolume n β` is a probability measure. -/
theorem isProbabilityMeasure_weightedBallVolume (n : ℕ) {β : ℝ} (hβ : -1 < β) :
    IsProbabilityMeasure (weightedBallVolume n β) :=
  ⟨weightedBallVolume_apply_univ n hβ⟩

/-- Lower Lebesgue integration with respect to `Complex.weightedBallVolume n β`. -/
theorem lintegral_weightedBallVolume_eq {n : ℕ} (β : ℝ)
    (f : EuclideanSpace ℂ (Fin n) → ℝ≥0∞) :
    ∫⁻ u, f u ∂(weightedBallVolume n β) =
      ∫⁻ u, ENNReal.ofReal (weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) * f u
        ∂(unitBallVolume n) := by
  rw [weightedBallVolume_def,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_weightedBallDensity n β) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- Bochner integration with respect to `Complex.weightedBallVolume n β` (`β > -1`). -/
theorem integral_weightedBallVolume_eq {n : ℕ} {β : ℝ} (hβ : -1 < β) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℂ (Fin n) → F) :
    ∫ u, f u ∂(weightedBallVolume n β) =
      ∫ u, (weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • f u ∂(unitBallVolume n) := by
  rw [weightedBallVolume_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_weightedBallDensity n β)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_norm_lt_one_unitBallVolume n] with u hu
  rw [ENNReal.toReal_ofReal (mul_nonneg (weightedBallNormConst_pos n hβ).le
    (Real.rpow_nonneg (by nlinarith [norm_nonneg u]) β))]

/-- Integrability with respect to `Complex.weightedBallVolume n β` (`β > -1`). -/
theorem integrable_weightedBallVolume_iff {n : ℕ} {β : ℝ} (hβ : -1 < β) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : EuclideanSpace ℂ (Fin n) → F} :
    Integrable f (weightedBallVolume n β) ↔
      Integrable (fun u ↦ (weightedBallNormConst n β * (1 - ‖u‖ ^ 2) ^ β) • f u)
        (unitBallVolume n) := by
  rw [weightedBallVolume_def,
    integrable_withDensity_iff_integrable_smul' (measurable_weightedBallDensity n β)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_norm_lt_one_unitBallVolume n] with u hu
  rw [ENNReal.toReal_ofReal (mul_nonneg (weightedBallNormConst_pos n hβ).le
    (Real.rpow_nonneg (by nlinarith [norm_nonneg u]) β))]

private lemma tendsto_weightedBallNormConst_zero (n : ℕ) [NeZero n] :
    Tendsto (fun β : ℝ ↦ weightedBallNormConst n β) (nhdsWithin (-1 : ℝ) (Ioi (-1))) (nhds 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have heq :
      ∀ᶠ β in nhdsWithin (-1 : ℝ) (Ioi (-1)),
        weightedBallNormConst n β =
          (β + 1) * Real.Gamma ((n : ℝ) + β + 1) /
            (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 2)) := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hβ1 : β + 1 ≠ 0 := by linarith [mem_Ioi.mp hβ]
    rw [weightedBallNormConst_def, show β + 2 = (β + 1) + 1 by ring, Real.Gamma_add_one hβ1]
    field_simp [hβ1]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hcont1 : ContinuousAt (fun β : ℝ ↦ Real.Gamma ((n : ℝ) + β + 1)) (-1) := by
    have hdiff : DifferentiableAt ℝ Real.Gamma ((n : ℝ) + (-1) + 1) :=
      Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ContinuousAt.comp (g := Real.Gamma) (f := fun β : ℝ ↦ (n : ℝ) + β + 1)
      hdiff.continuousAt (by fun_prop)
  have hcont2 : ContinuousAt (fun β : ℝ ↦ Real.Gamma (β + 2)) (-1) := by
    have hdiff : DifferentiableAt ℝ Real.Gamma ((-1 : ℝ) + 2) :=
      Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ContinuousAt.comp (g := Real.Gamma) (f := fun β : ℝ ↦ β + 2)
      hdiff.continuousAt (by fun_prop)
  have hden : Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((-1 : ℝ) + 2) ≠ 0 :=
    mul_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hlim :
      Tendsto
        (fun β : ℝ ↦ (β + 1) * Real.Gamma ((n : ℝ) + β + 1) /
          (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (β + 2)))
        (nhds (-1 : ℝ))
        (nhds (((-1 : ℝ) + 1) * Real.Gamma ((n : ℝ) + (-1) + 1) /
          (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((-1 : ℝ) + 2)))) :=
    (((continuous_id.add (continuous_const (y := (1 : ℝ)))).continuousAt.tendsto).mul
      hcont1.tendsto).div (tendsto_const_nhds.mul hcont2.tendsto) hden
  rw [show ((-1 : ℝ) + 1) * Real.Gamma ((n : ℝ) + (-1) + 1) /
      (Real.Gamma ((n : ℝ) + 1) * Real.Gamma ((-1 : ℝ) + 2)) = 0 by ring] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

private lemma continuousOn_sphereAvg {n : ℕ} {F : EuclideanSpace ℂ (Fin n) → ℝ}
    (hF : ContinuousOn F (closedBall 0 1)) :
    ContinuousOn
      (fun r : ℝ ↦ ∫ ξ, F (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n))
      (Icc 0 1) := by
  have hc :=
    ContinuousOn.integral_toSphere_smul (μ := (volume : Measure (EuclideanSpace ℂ (Fin n)))) hF
  have hEq :
      (fun r : ℝ ↦ ∫ ξ, F (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n)) =
        fun r : ℝ ↦ ((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere.real univ)⁻¹ *
          ∫ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            F (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂volume.toSphere := by
    ext r
    rw [unitSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
      smul_eq_mul]
  rw [hEq]
  exact continuousOn_const.mul hc

private lemma integrable_weightedBallVolume_of_continuousOn {n : ℕ} {β : ℝ} (hβ : -1 < β)
    {F : EuclideanSpace ℂ (Fin n) → ℝ} (hF : ContinuousOn F (closedBall 0 1)) :
    Integrable F (weightedBallVolume n β) := by
  have _ : IsProbabilityMeasure (weightedBallVolume n β) :=
    isProbabilityMeasure_weightedBallVolume n hβ
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).exists_bound_of_continuousOn hF
  have hmeas : AEStronglyMeasurable F (weightedBallVolume n β) := by
    have h1 : AEStronglyMeasurable F
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).restrict (ball 0 1)) :=
      (hF.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
    rw [weightedBallVolume_def]
    exact (by rw [unitBallVolume_def]; exact h1.smul_measure _ :
      AEStronglyMeasurable F (unitBallVolume n)).mono_ac (withDensity_absolutelyContinuous _ _)
  refine Integrable.mono' (integrable_const C) hmeas ?_
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_mem_ball_unitBallVolume n)]
    with u hu
  exact hC u (ball_subset_closedBall hu)

private lemma weightedRadialDensity_tail_le {n : ℕ} [NeZero n] {β δ : ℝ}
    (hβ : -1 < β) (hβ0 : β < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∫ r in Ioc (0 : ℝ) (1 - δ),
        2 * (n : ℝ) * r ^ (2 * n - 1) * (weightedBallNormConst n β * (1 - r ^ 2) ^ β) ≤
      weightedBallNormConst n β * (1 - (1 - δ) ^ 2)⁻¹ := by
  set cδ : ℝ := 1 - (1 - δ) ^ 2
  have hcδ_pos : 0 < cδ := by nlinarith
  have hcδ_le_one : cδ ≤ 1 := by nlinarith
  have hw_Ioc : IntegrableOn
      (fun r : ℝ ↦ 2 * (n : ℝ) * r ^ (2 * n - 1) * (weightedBallNormConst n β * (1 - r ^ 2) ^ β))
      (Ioc 0 (1 - δ)) volume :=
    (integrableOn_weightedRadialDensity n hβ).mono_set
      (fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩)
  have hpoly_int : IntegrableOn
      (fun r : ℝ ↦ weightedBallNormConst n β * cδ⁻¹ * (2 * (n : ℝ) * r ^ (2 * n - 1)))
      (Ioc 0 (1 - δ)) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono :
      ∫ r in Ioc (0 : ℝ) (1 - δ),
          2 * (n : ℝ) * r ^ (2 * n - 1) * (weightedBallNormConst n β * (1 - r ^ 2) ^ β) ≤
        ∫ r in Ioc (0 : ℝ) (1 - δ),
          weightedBallNormConst n β * cδ⁻¹ * (2 * (n : ℝ) * r ^ (2 * n - 1)) := by
    refine setIntegral_mono_on hw_Ioc hpoly_int measurableSet_Ioc fun r hr ↦ ?_
    have hrpow : (1 - r ^ 2) ^ β ≤ cδ⁻¹ :=
      calc (1 - r ^ 2) ^ β ≤ cδ ^ β :=
            Real.rpow_le_rpow_of_nonpos hcδ_pos (by dsimp [cδ]; nlinarith [hr.1, hr.2]) hβ0.le
        _ ≤ cδ ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hcδ_pos hcδ_le_one hβ.le
        _ = cδ⁻¹ := Real.rpow_neg_one cδ
    have hf : 0 ≤ 2 * (n : ℝ) * r ^ (2 * n - 1) * weightedBallNormConst n β := by
      have hc := weightedBallNormConst_pos n hβ
      have hr0 : 0 ≤ r := hr.1.le
      positivity
    calc 2 * (n : ℝ) * r ^ (2 * n - 1) * (weightedBallNormConst n β * (1 - r ^ 2) ^ β)
        = (2 * (n : ℝ) * r ^ (2 * n - 1) * weightedBallNormConst n β) * (1 - r ^ 2) ^ β := by ring
      _ ≤ (2 * (n : ℝ) * r ^ (2 * n - 1) * weightedBallNormConst n β) * cδ⁻¹ :=
          mul_le_mul_of_nonneg_left hrpow hf
      _ = weightedBallNormConst n β * cδ⁻¹ * (2 * (n : ℝ) * r ^ (2 * n - 1)) := by ring
  have hpoly_eval :
      ∫ r in Ioc (0 : ℝ) (1 - δ), 2 * (n : ℝ) * r ^ (2 * n - 1) = (1 - δ) ^ (2 * n) := by
    have hn0 : n ≠ 0 := NeZero.ne n
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 1 - δ),
      intervalIntegral.integral_const_mul, integral_pow]
    have h2n_eq : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring
    rw [show (2 * n - 1 : ℕ) + 1 = 2 * n by omega, zero_pow (by omega), sub_zero, h2n_eq]
    field_simp [hn']
  rw [integral_const_mul, hpoly_eval] at hmono
  have hc_pos := weightedBallNormConst_pos n hβ
  calc _ ≤ weightedBallNormConst n β * cδ⁻¹ * (1 - δ) ^ (2 * n) := hmono
    _ ≤ weightedBallNormConst n β * cδ⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by linarith) (by linarith)) (by positivity)
    _ = weightedBallNormConst n β * cδ⁻¹ := mul_one _

/-- Boundary weak limit of the weighted Bergman volume measures: for any function `F` continuous on
the closed unit ball `closedBall 0 1` (`n ≠ 0`),
`∫ u, F u ∂(weightedBallVolume n β) → ∫ ξ, F ξ ∂(unitSphereMeasure n)` as `β → -1⁺`. -/
theorem tendsto_integral_weightedBallVolume_to_sphere {n : ℕ} [NeZero n]
    {F : EuclideanSpace ℂ (Fin n) → ℝ} (hF : ContinuousOn F (closedBall 0 1)) :
    Tendsto (fun β ↦ ∫ u, F u ∂(weightedBallVolume n β))
      (nhdsWithin (-1 : ℝ) (Ioi (-1)))
      (nhds (∫ ξ, F ξ ∂(unitSphereMeasure n))) := by
  let g : ℝ → ℝ := fun r ↦ ∫ ξ, F (r • (ξ : EuclideanSpace ℂ (Fin n))) ∂(unitSphereMeasure n)
  have hg_cont : ContinuousOn g (Icc 0 1) := continuousOn_sphereAvg hF
  have hg1 : g 1 = ∫ ξ, F ξ ∂(unitSphereMeasure n) := by simp [g]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg_cont.sub (continuousOn_const (c := g 1)))
  set M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM_bound : ∀ r ∈ Icc (0 : ℝ) 1, |g r - g 1| ≤ M := fun r hr ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ r hr) (le_max_left M₀ 1)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousWithinAt_iff.mp (hg_cont 1 (right_mem_Icc.mpr zero_le_one))
      (ε / 2) (half_pos hε)
  set δ : ℝ := min (δ₀ / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  set cδ : ℝ := 1 - (1 - δ) ^ 2
  have hcδ_pos : 0 < cδ := by nlinarith
  have hc_lim := (Metric.tendsto_nhds.mp (tendsto_weightedBallNormConst_zero n))
    (ε * cδ / (2 * M)) (by positivity)
  have hIio0 : Iio (0 : ℝ) ∈ nhdsWithin (-1 : ℝ) (Ioi (-1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  filter_upwards [self_mem_nhdsWithin, hIio0, hc_lim] with β hβ_gt hβ_lt0 hc_small
  have hβ : -1 < β := mem_Ioi.mp hβ_gt
  have hβ0 : β < 0 := mem_Iio.mp hβ_lt0
  have _ : IsProbabilityMeasure (weightedBallVolume n β) :=
    isProbabilityMeasure_weightedBallVolume n hβ
  have hintF := integrable_weightedBallVolume_of_continuousOn hβ hF
  have hint_sub : Integrable (fun u ↦ F u - g 1) (weightedBallVolume n β) :=
    hintF.sub (integrable_const (g 1))
  have hdist_eq :
      dist (∫ u, F u ∂(weightedBallVolume n β)) (∫ ξ, F ξ ∂(unitSphereMeasure n)) =
        |∫ u, (F u - g 1) ∂(weightedBallVolume n β)| := by
    rw [Real.dist_eq, ← hg1, integral_sub hintF (integrable_const (g 1)), integral_const,
      Measure.real_def, weightedBallVolume_apply_univ n hβ, ENNReal.toReal_one, one_smul]
  let w : ℝ → ℝ := fun r ↦
    2 * (n : ℝ) * r ^ (2 * n - 1) * (weightedBallNormConst n β * (1 - r ^ 2) ^ β)
  have hw_nonneg : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r := fun r hr ↦ by
    have hr0 : 0 ≤ r := hr.1.le
    have hc := weightedBallNormConst_pos n hβ
    have hrpow : 0 ≤ (1 - r ^ 2) ^ β := Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) β
    positivity
  have hw_int : IntegrableOn w (Ioo 0 1) volume := integrableOn_weightedRadialDensity n hβ
  have hpol_eq :
      ∫ u, (F u - g 1) ∂(weightedBallVolume n β) = ∫ r in Ioo (0 : ℝ) 1, w r * (g r - g 1) := by
    rw [integral_weightedBallVolume_eq hβ,
      integral_unitBallVolume_eq_polar ((integrable_weightedBallVolume_iff hβ).mp hint_sub)]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hnorm : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖r • (ξ : EuclideanSpace ℂ (Fin n))‖ = r := fun ξ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere ξ, mul_one, Real.norm_of_nonneg hr.1.le]
    have hF_sphere : Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
        F (r • (ξ : EuclideanSpace ℂ (Fin n)))) (unitSphereMeasure n) :=
      (hF.comp_continuous ((continuous_const (y := r)).smul continuous_subtypeVal) fun ξ ↦ by
        rw [mem_closedBall_zero_iff]; simpa [hnorm ξ] using hr.2.le).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [smul_eq_mul, hnorm, integral_const_mul,
      integral_sub hF_sphere (integrable_const (g 1)), integral_const, Measure.real_def,
      unitSphereMeasure_apply_univ, ENNReal.toReal_one]
    dsimp only [w, g]; ring
  have hbound_fn : ∀ r ∈ Ioo (0 : ℝ) 1,
      ‖w r * (g r - g 1)‖ ≤
        (Ioc (0 : ℝ) (1 - δ)).indicator (fun r ↦ M * w r) r + (ε / 2) * w r := by
    intro r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg r hr)]
    by_cases hr_le : r ≤ 1 - δ
    · rw [indicator_of_mem (show r ∈ Ioc (0 : ℝ) (1 - δ) from ⟨hr.1, hr_le⟩)]
      linarith [mul_le_mul_of_nonneg_left (hM_bound r (Ioo_subset_Icc_self hr)) (hw_nonneg r hr),
        mul_nonneg (half_pos hε).le (hw_nonneg r hr)]
    · rw [indicator_of_notMem (by simp [hr_le]), zero_add]
      push Not at hr_le
      have hg_small : |g r - g 1| < ε / 2 := by
        simpa [Real.dist_eq] using hδ₀ (Ioo_subset_Icc_self hr)
          (by rw [Real.dist_eq, abs_of_neg (by linarith [hr.2])]; linarith)
      linarith [mul_le_mul_of_nonneg_left hg_small.le (hw_nonneg r hr)]
  have hint_ind :
      IntegrableOn ((Ioc (0 : ℝ) (1 - δ)).indicator (fun r ↦ M * w r)) (Ioo 0 1) volume :=
    (hw_int.const_mul M).indicator measurableSet_Ioc
  have hint_rhs := hint_ind.add (hw_int.const_mul (ε / 2))
  have hint_wg : IntegrableOn (fun r ↦ w r * (g r - g 1)) (Ioo 0 1) volume :=
    hint_rhs.mono' (hw_int.aestronglyMeasurable.mul
      (((hg_cont.sub continuousOn_const).mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; exact hbound_fn r hr)
  have htail_lt :
      ∫ r in Ioo (0 : ℝ) 1, (Ioc (0 : ℝ) (1 - δ)).indicator (fun r ↦ M * w r) r < ε / 2 := by
    have hsub_eq : Ioo (0 : ℝ) 1 ∩ Ioc 0 (1 - δ) = Ioc 0 (1 - δ) :=
      inter_eq_right.mpr fun r hr ↦ ⟨hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩
    rw [setIntegral_indicator measurableSet_Ioc, hsub_eq, integral_const_mul]
    have hc_lt : weightedBallNormConst n β < ε * cδ / (2 * M) := by
      simpa [Real.dist_eq, abs_of_pos (weightedBallNormConst_pos n hβ)] using hc_small
    calc M * ∫ r in Ioc (0 : ℝ) (1 - δ), w r
        ≤ M * (weightedBallNormConst n β * cδ⁻¹) :=
          mul_le_mul_of_nonneg_left (weightedRadialDensity_tail_le hβ hβ0 hδ_pos hδ_lt_one)
            hM_pos.le
      _ < M * (ε * cδ / (2 * M) * cδ⁻¹) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hc_lt (inv_pos.mpr hcδ_pos)) hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne', hcδ_pos.ne']
  rw [hdist_eq, hpol_eq]
  calc |∫ r in Ioo (0 : ℝ) 1, w r * (g r - g 1)|
      ≤ ∫ r in Ioo (0 : ℝ) 1, ‖w r * (g r - g 1)‖ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ r in Ioo (0 : ℝ) 1,
          ((Ioc (0 : ℝ) (1 - δ)).indicator (fun r ↦ M * w r) r + (ε / 2) * w r) :=
        setIntegral_mono_on hint_wg.norm hint_rhs measurableSet_Ioo hbound_fn
    _ = (∫ r in Ioo (0 : ℝ) 1, (Ioc (0 : ℝ) (1 - δ)).indicator (fun r ↦ M * w r) r) + ε / 2 := by
        rw [integral_add hint_ind (hw_int.const_mul (ε / 2)), integral_const_mul,
          integral_Ioo_weightedRadialDensity n hβ, mul_one]
    _ < ε / 2 + ε / 2 := add_lt_add_left htail_lt (ε / 2)
    _ = ε := add_halves ε

/-- Boundary weak limit for a uniformly convergent family of continuous functions on the closed
unit ball: if `F β → G` uniformly on `closedBall 0 1` as `β → -1⁺`, then
`∫ u, F β u ∂(weightedBallVolume n β) → ∫ ξ, G ξ ∂(unitSphereMeasure n)`. -/
theorem tendsto_integral_weightedBallVolume_uniform_to_sphere {n : ℕ} [NeZero n]
    {F : ℝ → EuclideanSpace ℂ (Fin n) → ℝ} {G : EuclideanSpace ℂ (Fin n) → ℝ}
    (hG : ContinuousOn G (closedBall 0 1))
    (hF_cont : ∀ᶠ β in nhdsWithin (-1 : ℝ) (Ioi (-1)), ContinuousOn (F β) (closedBall 0 1))
    (hF_unif : TendstoUniformlyOn F G (nhdsWithin (-1 : ℝ) (Ioi (-1))) (closedBall 0 1)) :
    Tendsto (fun β ↦ ∫ u, F β u ∂(weightedBallVolume n β))
      (nhdsWithin (-1 : ℝ) (Ioi (-1)))
      (nhds (∫ ξ, G ξ ∂(unitSphereMeasure n))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hG_lim := (Metric.tendsto_nhds.mp (tendsto_integral_weightedBallVolume_to_sphere hG))
    (ε / 2) (half_pos hε)
  have hUnif := (Metric.tendstoUniformlyOn_iff.mp hF_unif) (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin, hF_cont, hG_lim, hUnif] with β hβ_gt hFβ hGβ hUβ
  have hβ : -1 < β := mem_Ioi.mp hβ_gt
  have _ : IsProbabilityMeasure (weightedBallVolume n β) :=
    isProbabilityMeasure_weightedBallVolume n hβ
  have hintF := integrable_weightedBallVolume_of_continuousOn hβ hFβ
  have hintG := integrable_weightedBallVolume_of_continuousOn hβ hG
  have hdiff :
      dist (∫ u, F β u ∂(weightedBallVolume n β)) (∫ u, G u ∂(weightedBallVolume n β)) ≤
        ε / 2 := by
    rw [Real.dist_eq, ← integral_sub hintF hintG]
    have hae : ∀ᵐ u ∂(weightedBallVolume n β), ‖F β u - G u‖ ≤ ε / 2 := by
      filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le (ae_mem_ball_unitBallVolume n)]
        with u hu
      have h := hUβ u (ball_subset_closedBall hu)
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h.le
    calc |∫ u, (F β u - G u) ∂(weightedBallVolume n β)|
        ≤ ∫ u, ‖F β u - G u‖ ∂(weightedBallVolume n β) :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ _, (ε / 2) ∂(weightedBallVolume n β) :=
          integral_mono_ae (hintF.sub hintG).norm (integrable_const (ε / 2)) hae
      _ = ε / 2 := by
          rw [integral_const, Measure.real_def, weightedBallVolume_apply_univ n hβ,
            ENNReal.toReal_one, one_smul]
  calc dist (∫ u, F β u ∂(weightedBallVolume n β)) (∫ ξ, G ξ ∂(unitSphereMeasure n))
      ≤ dist (∫ u, F β u ∂(weightedBallVolume n β)) (∫ u, G u ∂(weightedBallVolume n β)) +
          dist (∫ u, G u ∂(weightedBallVolume n β)) (∫ ξ, G ξ ∂(unitSphereMeasure n)) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff hGβ
    _ = ε := add_halves ε

end WeightedBallVolume

/-! ### 5. Coordinate orthogonality and exact moments on `S_n` -/

section SphereMoments

/-- Distinct powers of the first coordinate are orthogonal in `L²(S_n, dσ)`: for `j ≠ k`,
`∫ ξ, (ξ 0) ^ j * star ((ξ 0) ^ k) ∂(unitSphereMeasure n) = 0`. -/
theorem integral_unitSphereMeasure_coord_pow_mul_conj_eq_zero (n : ℕ) [NeZero n]
    {j k : ℕ} (hjk : j ≠ k) :
    ∫ ξ, ((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j * star (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ k)
        ∂(unitSphereMeasure n) = 0 := by
  set m : ℕ := (j - k) + (k - j)
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set ζ : ℂ := Complex.exp (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hζ_pow : ζ ^ m = -1 := by
    dsimp only [ζ]
    rw [← exp_natCast_mul]
    have hexp : (m : ℂ) * (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [hm_ne]
    rw [hexp, Complex.exp_pi_mul_I]
  have hζ_mul_star : ζ * star ζ = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hζ_norm] using Complex.mul_conj ζ
  have hfactor : ζ ^ j * star (ζ ^ k) = -1 := by
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · rw [show k = j + m by omega, pow_add, star_mul, ← mul_assoc, mul_comm (ζ ^ j),
        mul_assoc, star_pow ζ j, ← mul_pow, hζ_mul_star, one_pow, mul_one, hζ_pow]
      simp
    · rw [show j = k + m by omega, pow_add, mul_right_comm, star_pow, ← mul_pow, hζ_mul_star,
        one_pow, one_mul, hζ_pow]
  set I : ℂ := ∫ ξ, ((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ j *
    star (((ξ : EuclideanSpace ℂ (Fin n)) 0) ^ k) ∂(unitSphereMeasure n)
  have hrot := integral_unitSphereMeasure_smul_unit (n := n) hζ_norm
    (fun v : EuclideanSpace ℂ (Fin n) ↦ (v 0) ^ j * star ((v 0) ^ k))
  have hsimp :
      ∫ ξ, ((ζ • (ξ : EuclideanSpace ℂ (Fin n))) 0) ^ j *
          star (((ζ • (ξ : EuclideanSpace ℂ (Fin n))) 0) ^ k) ∂(unitSphereMeasure n) =
        (ζ ^ j * star (ζ ^ k)) * I := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, star_mul]
    ring
  rw [hsimp, hfactor, neg_one_mul] at hrot
  change -I = I at hrot
  have h2 : (2 : ℂ) * I = 0 := by linear_combination -hrot
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private noncomputable def splitFirstCoordEquiv (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × EuclideanSpace ℂ (Fin m)) where
  toFun u := WithLp.toLp 2 (u 0, WithLp.toLp 2 fun i : Fin m ↦ u i.succ)
  invFun p := WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (fun i : Fin m ↦ (WithLp.ofLp p).2 i))
  left_inv u := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  right_inv p := by
    apply WithLp.ofLp_injective
    ext
    · simp
    · simp
  map_add' u v := by
    apply WithLp.ofLp_injective
    ext
    · simp
    · simp
  map_smul' c u := by
    apply WithLp.ofLp_injective
    ext
    · simp
    · simp
  norm_map' u := by
    dsimp only
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp

private lemma integral_complex_unitBall_norm_pow_mul_sub_sq (k m : ℕ) :
    ∫ z in ball (0 : ℂ) 1, ‖z‖ ^ (2 * k) * (1 - ‖z‖ ^ 2) ^ m =
      Real.pi * ((k.factorial : ℝ) * (m.factorial : ℝ) / ((k + m + 1).factorial : ℝ)) := by
  let e1 : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] ℂ :=
    { toFun := fun v ↦ v 0, invFun := fun z ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ z),
      left_inv := fun v ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      norm_map' := fun v ↦ by
        change ‖v 0‖ = ‖v‖
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp }
  let e1ℝ := toRealLinearIsometryEquiv e1
  have heq_C :
      ∫ z in ball (0 : ℂ) 1, ‖z‖ ^ (2 * k) * (1 - ‖z‖ ^ 2) ^ m =
        ∫ v in ball (0 : EuclideanSpace ℂ (Fin 1)) 1, ‖v‖ ^ (2 * k) * (1 - ‖v‖ ^ 2) ^ m := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← e1ℝ.measurePreserving.integral_comp e1ℝ.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hnv : ‖e1ℝ v‖ = ‖v‖ := e1ℝ.norm_map v
    by_cases hv : v ∈ ball (0 : EuclideanSpace ℂ (Fin 1)) 1
    · simp [indicator_of_mem hv, indicator_of_mem (show e1ℝ v ∈ ball (0 : ℂ) 1 by
        simpa [mem_ball_zero_iff, hnv] using hv), hnv]
    · simp [indicator_of_notMem hv, indicator_of_notMem (show e1ℝ v ∉ ball (0 : ℂ) 1 by
        simpa [mem_ball_zero_iff, hnv] using hv)]
  have hrad_int : IntegrableOn
      (fun r : ℝ ↦ 2 * ((1 : ℕ) : ℝ) * r ^ (2 * 1 - 1) * (r ^ (2 * k) * (1 - r ^ 2) ^ m))
      (Ioo 0 1) volume :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h1 := integral_unitBallVolume_eq (n := 1)
    (fun v : EuclideanSpace ℂ (Fin 1) ↦ ‖v‖ ^ (2 * k) * (1 - ‖v‖ ^ 2) ^ m)
  rw [volume_unitBall_complex_real_eq, smul_eq_mul,
    integral_unitBallVolume_radial (g := fun r ↦ r ^ (2 * k) * (1 - r ^ 2) ^ m)
      (n := 1) hrad_int] at h1
  have hball1 :
      ∫ v in ball (0 : EuclideanSpace ℂ (Fin 1)) 1, ‖v‖ ^ (2 * k) * (1 - ‖v‖ ^ 2) ^ m =
        Real.pi * ∫ r in Ioo (0 : ℝ) 1,
          2 * (1 : ℝ) * r ^ (2 * 1 - 1) * (r ^ (2 * k) * (1 - r ^ 2) ^ m) := by
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    rw [h1]; field_simp [hpi]
  rw [heq_C, hball1]
  congr 1
  have hcongr :
      ∫ r in Ioo (0 : ℝ) 1,
          2 * (1 : ℝ) * r ^ (2 * 1 - 1) * (r ^ (2 * k) * (1 - r ^ 2) ^ m) =
        ∫ r in Ioo (0 : ℝ) 1,
          2 * r ^ (2 * ((k : ℝ) + 1) - 1) * (1 - r ^ 2) ^ (((m : ℝ) + 1) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    have hpow1 : r ^ (2 * ((k : ℝ) + 1) - 1) = r ^ (2 * k + 1 : ℕ) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    rw [hpow1, add_sub_cancel_right, Real.rpow_natCast]; ring
  rw [hcongr, integral_Ioo_two_mul_rpow_mul_one_sub_sq
      (a := (k : ℝ) + 1) (b := (m : ℝ) + 1) (by positivity) (by positivity),
    Real.Gamma_nat_eq_factorial k, Real.Gamma_nat_eq_factorial m,
    show ((k : ℝ) + 1) + ((m : ℝ) + 1) = ((k + m + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + m + 1)]

private lemma integral_unitBallVolume_norm_coord_pow_succ (m : ℕ) [NeZero m] (k : ℕ) :
    ∫ u : EuclideanSpace ℂ (Fin (m + 1)), ‖u 0‖ ^ (2 * k) ∂(unitBallVolume (m + 1)) =
      (((m + 1).factorial : ℝ) * (k.factorial : ℝ)) / ((k + m + 1).factorial : ℝ) := by
  let eℝ := toRealLinearIsometryEquiv (splitFirstCoordEquiv m)
  let e : EuclideanSpace ℂ (Fin (m + 1)) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin m) :=
    eℝ.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℂ × EuclideanSpace ℂ (Fin m))).symm
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (WithLp.volume_preserving_ofLp ℂ (EuclideanSpace ℂ (Fin m))).comp eℝ.measurePreserving
  have hnorm_e : ∀ u : EuclideanSpace ℂ (Fin (m + 1)),
      ‖u‖ ^ 2 = ‖(e u).1‖ ^ 2 + ‖(e u).2‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    change ‖u 0‖ ^ 2 + ∑ i : Fin m, ‖u i.succ‖ ^ 2 =
      ‖u 0‖ ^ 2 + ‖(WithLp.toLp 2 fun i : Fin m ↦ u i.succ : EuclideanSpace ℂ (Fin m))‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq]
  let S : Set (ℂ × EuclideanSpace ℂ (Fin m)) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}
  have hpre : e ⁻¹' S = ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1 := by
    ext u
    simp only [mem_preimage, S, mem_ofPred_eq, mem_ball_zero_iff, ← hnorm_e]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg u], fun h ↦ by nlinarith [norm_nonneg u]⟩
  have hball_int : Integrable ((ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1).indicator
      (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u 0‖ ^ (2 * k))) volume :=
    (((Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hcongr_ind : ∀ u : EuclideanSpace ℂ (Fin (m + 1)),
      S.indicator (fun p : ℂ × EuclideanSpace ℂ (Fin m) ↦ ‖p.1‖ ^ (2 * k)) (e u) =
        (ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1).indicator
          (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u 0‖ ^ (2 * k)) u := fun u ↦ by
    by_cases hu : u ∈ ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1
    · rw [indicator_of_mem hu, indicator_of_mem (by rwa [← hpre] at hu)]; rfl
    · rw [indicator_of_notMem hu, indicator_of_notMem (by rwa [← hpre] at hu)]
  have hS_int : Integrable
      (S.indicator (fun p : ℂ × EuclideanSpace ℂ (Fin m) ↦ ‖p.1‖ ^ (2 * k)))
      (volume.prod volume) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mp
      (hball_int.congr (ae_of_all _ fun u ↦ (hcongr_ind u).symm))
  have hfubini :
      ∫ u in ball (0 : EuclideanSpace ℂ (Fin (m + 1))) 1, ‖u 0‖ ^ (2 * k) =
        (Real.pi ^ m / (m.factorial : ℝ)) *
          ∫ z in ball (0 : ℂ) 1, ‖z‖ ^ (2 * k) * (1 - ‖z‖ ^ 2) ^ m := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_congr_ae (ae_of_all _ hcongr_ind),
      he_mp.integral_comp e.measurableEmbedding, integral_prod _ hS_int,
      ← integral_indicator measurableSet_ball, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hz]
      have hz1 : 0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
      set R : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
      have hslice :
          (fun w : EuclideanSpace ℂ (Fin m) ↦
            S.indicator (fun p : ℂ × EuclideanSpace ℂ (Fin m) ↦ ‖p.1‖ ^ (2 * k)) (z, w)) =
          (ball (0 : EuclideanSpace ℂ (Fin m)) R).indicator (fun _ ↦ ‖z‖ ^ (2 * k)) := by
        ext w
        have hmem : (z, w) ∈ S ↔ w ∈ ball (0 : EuclideanSpace ℂ (Fin m)) R := by
          simp only [S, mem_ofPred_eq, mem_ball_zero_iff]
          have hR2 : R ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt hz1.le
          exact ⟨fun h ↦ by nlinarith [norm_nonneg w, Real.sqrt_nonneg (1 - ‖z‖ ^ 2)],
            fun h ↦ by nlinarith [norm_nonneg w, Real.sqrt_nonneg (1 - ‖z‖ ^ 2)]⟩
        by_cases hw : w ∈ ball (0 : EuclideanSpace ℂ (Fin m)) R
        · rw [indicator_of_mem (hmem.mpr hw), indicator_of_mem hw]
        · rw [indicator_of_notMem (mt hmem.mp hw), indicator_of_notMem hw]
      rw [hslice, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        Measure.real_def, volume_ball_complex_eq m R, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (by positivity),
        pow_mul, Real.sq_sqrt hz1.le]
      ring
    · rw [indicator_of_notMem hz, mul_zero]
      have hz_ge : 1 ≤ ‖z‖ ^ 2 := by rw [mem_ball_zero_iff, not_lt] at hz; nlinarith
      have hzero : ∀ w : EuclideanSpace ℂ (Fin m),
          S.indicator (fun p : ℂ × EuclideanSpace ℂ (Fin m) ↦ ‖p.1‖ ^ (2 * k)) (z, w) = 0 :=
        fun w ↦ indicator_of_notMem
          (by simp only [S, mem_ofPred_eq, not_lt]; nlinarith [sq_nonneg ‖w‖]) _
      simp [hzero]
  rw [integral_unitBallVolume_eq, smul_eq_mul, volume_unitBall_complex_real_eq, hfubini,
    integral_complex_unitBall_norm_pow_mul_sub_sq k m, pow_succ]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hm_f : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_f : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hkm_f : ((k + m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpi, hm_f, hm1_f, hkm_f]

/-- Exact even coordinate moments on the complex unit sphere `S_n` (`n ≠ 0`):
`∫ ξ, ‖ξ 0‖ ^ (2 * k) ∂(unitSphereMeasure n) = k! (n - 1)! / (k + n - 1)!`. -/
theorem integral_unitSphereMeasure_norm_coord_pow (n : ℕ) [NeZero n] (k : ℕ) :
    ∫ ξ, ‖(ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (2 * k) ∂(unitSphereMeasure n) =
      ((k.factorial : ℝ) * ((n - 1).factorial : ℝ)) / ((k + n - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rcases eq_or_ne m 0 with rfl | hm
  · have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin 1)) 1,
        ‖(ξ : EuclideanSpace ℂ (Fin 1)) 0‖ ^ (2 * k) = 1 := fun ξ ↦ by
      have hsq : ‖(ξ : EuclideanSpace ℂ (Fin 1)) 0‖ ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (ξ : EuclideanSpace ℂ (Fin 1))
        rw [norm_eq_of_mem_sphere ξ, one_pow] at h
        simpa using h.symm
      rw [pow_mul, hsq, one_pow]
    have hk_f : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [hpt, Measure.real_def, hk_f]
  · have _ : NeZero m := ⟨hm⟩
    have hint_ubv :
        Integrable (fun u : EuclideanSpace ℂ (Fin (m + 1)) ↦ ‖u 0‖ ^ (2 * k))
          (unitBallVolume (m + 1)) :=
      integrable_unitBallVolume_iff.mpr
        (((Continuous.continuousOn (by fun_prop)).integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (m + 1))) 1)).mono_set
          ball_subset_closedBall)
    have hpol := integral_unitBallVolume_eq_polar hint_ubv
    have hpull :
        ∫ r in Ioo (0 : ℝ) 1, (2 * ((m + 1 : ℕ) : ℝ) * r ^ (2 * (m + 1) - 1)) •
            ∫ ξ, ‖(r • (ξ : EuclideanSpace ℂ (Fin (m + 1)))) 0‖ ^ (2 * k)
              ∂(unitSphereMeasure (m + 1)) =
          (∫ r in Ioo (0 : ℝ) 1, 2 * ((m + 1 : ℕ) : ℝ) * r ^ (2 * (m + 1) + 2 * k - 1)) *
            ∫ ξ, ‖(ξ : EuclideanSpace ℂ (Fin (m + 1))) 0‖ ^ (2 * k)
              ∂(unitSphereMeasure (m + 1)) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hcoord : ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1,
          ‖(r • (ξ : EuclideanSpace ℂ (Fin (m + 1)))) 0‖ ^ (2 * k) =
            r ^ (2 * k) * ‖(ξ : EuclideanSpace ℂ (Fin (m + 1))) 0‖ ^ (2 * k) := fun ξ ↦ by
        simp only [PiLp.smul_apply, norm_smul, Real.norm_of_nonneg hr.1.le, mul_pow]
      simp only [smul_eq_mul, hcoord, integral_const_mul]
      rw [← mul_assoc, mul_assoc (2 * ((m + 1 : ℕ) : ℝ)), ← pow_add,
        show 2 * (m + 1) - 1 + 2 * k = 2 * (m + 1) + 2 * k - 1 by omega]
    have hrad_eval :
        ∫ r in Ioo (0 : ℝ) 1, 2 * ((m + 1 : ℕ) : ℝ) * r ^ (2 * (m + 1) + 2 * k - 1) =
          ((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + (k : ℝ)) := by
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul, integral_pow]
      have hden : ((2 * (m + 1) + 2 * k - 1 : ℕ) : ℝ) + 1 =
          2 * (((m + 1 : ℕ) : ℝ) + (k : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1) + 2 * k)]; push_cast; ring
      have hpos : (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ≠ 0 := by positivity
      rw [one_pow, zero_pow (by omega), sub_zero, hden]
      field_simp [hpos]
    rw [hpull, hrad_eval, integral_unitBallVolume_norm_coord_pow_succ m k] at hpol
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsum_ne : (((m + 1 : ℕ) : ℝ) + (k : ℝ)) ≠ 0 := by positivity
    have hkm_f : ((k + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsolve :
        ∫ ξ, ‖(ξ : EuclideanSpace ℂ (Fin (m + 1))) 0‖ ^ (2 * k) ∂(unitSphereMeasure (m + 1)) =
          ((((m + 1 : ℕ) : ℝ) + (k : ℝ)) / ((m + 1 : ℕ) : ℝ)) *
            ((((m + 1).factorial : ℝ) * (k.factorial : ℝ)) / ((k + m + 1).factorial : ℝ)) := by
      have h := congrArg (fun x : ℝ ↦ ((((m + 1 : ℕ) : ℝ) + (k : ℝ)) / ((m + 1 : ℕ) : ℝ)) * x)
        hpol.symm
      dsimp only at h
      rw [← mul_assoc] at h
      have hcancel :
          ((((m + 1 : ℕ) : ℝ) + (k : ℝ)) / ((m + 1 : ℕ) : ℝ)) *
            (((m + 1 : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) + (k : ℝ))) = 1 := by
        field_simp [hm1_ne, hsum_ne]
      rwa [hcancel, one_mul] at h
    rw [show m + 1 - 1 = m by omega, show k + (m + 1) - 1 = k + m by omega, hsolve,
      Nat.factorial_succ m, Nat.factorial_succ (k + m)]
    push_cast
    field_simp [hm1_ne, hsum_ne, hkm_f]
    ring

/-- Gamma-function form of the exact even coordinate moments on the complex unit sphere `S_n`
(`n ≠ 0`). -/
theorem integral_unitSphereMeasure_norm_coord_pow_eq_gamma (n : ℕ) [NeZero n] (k : ℕ) :
    ∫ ξ, ‖(ξ : EuclideanSpace ℂ (Fin n)) 0‖ ^ (2 * k) ∂(unitSphereMeasure n) =
      Real.Gamma (k + 1) * Real.Gamma n / Real.Gamma (k + n) := by
  rw [integral_unitSphereMeasure_norm_coord_pow n k]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [show m + 1 - 1 = m by omega, show k + (m + 1) - 1 = k + m by omega,
    Real.Gamma_nat_eq_factorial k,
    show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial m,
    show (k : ℝ) + ((m : ℝ) + 1) = ((k + m : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial (k + m)]

end SphereMoments

end Complex
