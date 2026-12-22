/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolarHarmonic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Geometry.Euclidean.Circle

import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Planar Unit-Circle Fourier Analysis and Phase-Modulated Harmonic Bases

Develops the normalized arc-length surface measure on
`S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, its measure-preserving identifications with
`(-π, π]`, `(0, 2π]`, and `(2π) • AddCircle.haarAddCircle`, and the standard and phase-modulated
Fourier orthonormal Hilbert bases of `L²(S¹)` under standard Lean axioms.

## Main declarations

- `InnerProductSpace.orthonormalBasisOneI_repr_symm_polarUnitVec`,
  `InnerProductSpace.planarArg`, `InnerProductSpace.polarUnitSphere`,
  `InnerProductSpace.circleSphereHomeomorph_coe_eq_polarUnitSphere`,
  `InnerProductSpace.polarUnitSphere_planarArg`,
  `InnerProductSpace.circleSphereHomeomorph_symm_apply`: principal polar angle, angular unit-circle
  parametrization, and bridges with `Complex.orthonormalBasisOneI` and
  `TauCeti.circleSphereHomeomorph`.
- `MeasureTheory.unitCircleMeasure`,
  `MeasureTheory.unitCircleMeasure_univ`, `MeasureTheory.unitCircleMeasure_real_univ`,
  `MeasureTheory.map_circleSphereHomeomorph_smul_haarAddCircle`,
  `MeasureTheory.measurePreserving_circleSphereHomeomorph`,
  `MeasureTheory.measurePreserving_circleSphereHomeomorph_symm`,
  `MeasureTheory.map_polarUnitSphere_restrict_Ioc`,
  `MeasureTheory.map_polarUnitSphere_restrict_Ioc_neg_pi_pi`,
  `MeasureTheory.map_polarUnitSphere_restrict_Ioc_zero_two_pi`,
  `MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral`,
  `MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral_neg_pi_pi`,
  `MeasureTheory.integral_unitCircleMeasure_eq_intervalIntegral_zero_two_pi`,
  `MeasureTheory.integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi`,
  `MeasureTheory.integrable_unitCircleMeasure_iff_intervalIntegrable`,
  `MeasureTheory.integrable_unitCircleMeasure_iff_intervalIntegrable_zero_two_pi`,
  `MeasureTheory.measurePreserving_neg_unitCircleMeasure`: planar unit-circle arc-length measure,
  pushforward identities, interval-integral reductions, and antipodal invariance.
- `MeasureTheory.planarAngularMode`, `MeasureTheory.circleFourierFun`,
  `MeasureTheory.circleFourierFun_eq_zpow`, `MeasureTheory.continuous_circleFourierFun`,
  `MeasureTheory.circleFourierFun_polarUnitSphere`, `MeasureTheory.circleFourierFun_neg_mode`,
  `MeasureTheory.circleFourierFun_antipodal`, `MeasureTheory.norm_circleFourierFun`,
  `MeasureTheory.circleFourierFun_zero`, `MeasureTheory.modulatedCircleFourierFun`,
  `MeasureTheory.continuous_modulatedCircleFourierFun`,
  `MeasureTheory.modulatedCircleFourierFun_antipodal`,
  `MeasureTheory.norm_modulatedCircleFourierFun`: planar angular modes and standard /
  phase-modulated circle Fourier harmonics.
- `MeasureTheory.addCircleL2ToUnitCircleL2`, `MeasureTheory.circleFourierBasis`,
  `MeasureTheory.coeFn_circleFourierBasis`, `MeasureTheory.circleFourierBasis_repr_apply`,
  `MeasureTheory.modulatedCircleFourierBasis`,
  `MeasureTheory.coeFn_modulatedCircleFourierBasis`,
  `MeasureTheory.modulatedCircleFourierBasis_repr_apply`,
  `MeasureTheory.norm_circleFourierBasis_zero`: unitary `L²` pullback, standard and phase-modulated
  Fourier Hilbert bases of `L²(S¹)`, coefficient formulas, and zero-mode benchmark.

## References

* Nuutti Hyvönen, Lisa Schätzle, *Direct reconstruction for acoustic inverse Born scattering*,
  arXiv:2606.05977 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. Polar Angle and Unit-Circle Parametrization -/

namespace InnerProductSpace

/-- Evaluates `Complex.orthonormalBasisOneI.repr.symm` on the polar unit radial vector
`polarUnitVec θ`. -/
@[simp, grind =] theorem orthonormalBasisOneI_repr_symm_polarUnitVec (θ : ℝ) :
    Complex.orthonormalBasisOneI.repr.symm (polarUnitVec θ) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, polarUnitVec_apply, polarUnitVec_apply,
    Complex.exp_mul_I]
  simp

/-- Principal polar angle `arg (x₀ + x₁ * I) ∈ (-π, π]` of `x : EuclideanSpace ℝ (Fin 2)`. -/
def planarArg (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (Complex.orthonormalBasisOneI.repr.symm x)

/-- Definitional unfolding of `InnerProductSpace.planarArg`. -/
theorem planarArg_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarArg x = Complex.arg (Complex.orthonormalBasisOneI.repr.symm x) := by rfl

/-- Borel measurability of `planarArg`. -/
@[fun_prop] theorem measurable_planarArg : Measurable planarArg :=
  Complex.measurable_arg.comp Complex.orthonormalBasisOneI.repr.symm.continuous.measurable

/-- Positive radial scaling leaves the planar polar angle unchanged. -/
theorem planarArg_smul_of_pos {r : ℝ} (hr : 0 < r) (x : EuclideanSpace ℝ (Fin 2)) :
    planarArg (r • x) = planarArg x := by
  rw [planarArg_def, map_smul, Complex.real_smul, Complex.arg_ofReal_mul hr, planarArg_def]

/-- Parametrization `θ ↦ (cos θ, sin θ)` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def polarUnitSphere (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨polarUnitVec θ, by simp⟩

/-- Definitional unfolding of `InnerProductSpace.polarUnitSphere`. -/
theorem polarUnitSphere_def (θ : ℝ) : polarUnitSphere θ = ⟨polarUnitVec θ, by simp⟩ := by rfl

@[simp, grind =] theorem coe_polarUnitSphere (θ : ℝ) :
    (polarUnitSphere θ : EuclideanSpace ℝ (Fin 2)) = polarUnitVec θ := by rfl

/-- `2π`-periodicity of `polarUnitSphere`. -/
theorem polarUnitSphere_periodic : Function.Periodic polarUnitSphere (2 * Real.pi) := fun θ ↦ by
  apply Subtype.ext; ext i; fin_cases i <;> simp [polarUnitSphere_def, polarUnitVec_apply]

@[simp, grind =]
theorem polarUnitSphere_add_two_pi (θ : ℝ) :
    polarUnitSphere (θ + 2 * Real.pi) = polarUnitSphere θ := polarUnitSphere_periodic θ

/-- Shifting the angle by `π` maps `polarUnitSphere θ` to its antipode `-polarUnitSphere θ`. -/
theorem polarUnitSphere_add_pi (θ : ℝ) :
    polarUnitSphere (θ + Real.pi) = -polarUnitSphere θ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [polarUnitSphere_def, polarUnitVec_apply]

/-- Continuity of `polarUnitSphere`. -/
@[fun_prop]
theorem continuous_polarUnitSphere : Continuous polarUnitSphere :=
  (contDiff_polarUnitVec (n := 1)).continuous.subtype_mk _

/-- Evaluates `TauCeti.circleSphereHomeomorph` on a real angle as `polarUnitSphere θ`. -/
@[simp, grind =]
theorem circleSphereHomeomorph_coe_eq_polarUnitSphere (θ : ℝ) :
    TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) = polarUnitSphere θ := by
  apply Subtype.ext
  rw [TauCeti.circleSphereHomeomorph_coe, coe_polarUnitSphere, polarUnitVec_def]

/-- Recovering a unit vector on `S¹` from its principal polar angle `planarArg`. -/
@[simp, grind =]
theorem polarUnitSphere_planarArg (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    polarUnitSphere (planarArg (u : EuclideanSpace ℝ (Fin 2))) = u := by
  apply Subtype.ext; apply Complex.orthonormalBasisOneI.repr.symm.injective
  rw [coe_polarUnitSphere, orthonormalBasisOneI_repr_symm_polarUnitVec, planarArg_def]
  have hnorm : ‖Complex.orthonormalBasisOneI.repr.symm (u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp u.property
  have hexp := Complex.norm_mul_exp_arg_mul_I
    (Complex.orthonormalBasisOneI.repr.symm (u : EuclideanSpace ℝ (Fin 2)))
  rwa [hnorm, Complex.ofReal_one, one_mul] at hexp

/-- The inverse of `TauCeti.circleSphereHomeomorph` computes the principal polar angle modulo `2π`.
-/
@[simp, grind =]
theorem circleSphereHomeomorph_symm_apply
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    TauCeti.circleSphereHomeomorph.symm u =
      (planarArg (u : EuclideanSpace ℝ (Fin 2)) : AddCircle (2 * Real.pi)) := by
  apply TauCeti.circleSphereHomeomorph.injective; simp

end InnerProductSpace

/-! ### 2. Arc-Length Measure on `S¹` and Interval-Integral Bridges -/

namespace MeasureTheory

local instance instFactTwoPiPosCircleFourier : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Normalized arc-length surface measure on the planar unit circle
`S¹ = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, defined as `(volume).toSphere`. -/
def unitCircleMeasure : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere

/-- Definitional unfolding of `MeasureTheory.unitCircleMeasure`. -/
theorem unitCircleMeasure_def :
    unitCircleMeasure = (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by rfl

/-- `unitCircleMeasure` is a finite measure on `S¹`. -/
instance instIsFiniteMeasureUnitCircleMeasure : IsFiniteMeasure unitCircleMeasure :=
  inferInstanceAs (IsFiniteMeasure (volume : Measure E2).toSphere)

/-- `unitCircleMeasure` is σ-finite. -/
instance instSigmaFiniteUnitCircleMeasure : SigmaFinite unitCircleMeasure := inferInstance

/-- `unitCircleMeasure` is s-finite. -/
instance instSFiniteUnitCircleMeasure : SFinite unitCircleMeasure := inferInstance

/-- Total arc-length measure of the planar unit circle `S¹` in `ℝ≥0∞` equals `2π`. -/
@[simp, grind =]
theorem unitCircleMeasure_univ :
    unitCircleMeasure Set.univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [unitCircleMeasure_def, TauCeti.toSphere_volume_apply_univ]
  simp [Real.Gamma_one]

/-- Total real-valued arc-length measure of the planar unit circle `S¹` equals `2π`. -/
@[simp, grind =]
theorem unitCircleMeasure_real_univ : unitCircleMeasure.real Set.univ = 2 * Real.pi := by
  rw [Measure.real, unitCircleMeasure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Pushforward of `(2π) • AddCircle.haarAddCircle` on `AddCircle (2π)` under
`TauCeti.circleSphereHomeomorph` equals `unitCircleMeasure`. -/
theorem map_circleSphereHomeomorph_smul_haarAddCircle :
    Measure.map TauCeti.circleSphereHomeomorph
      (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) = unitCircleMeasure := by
  rw [Measure.map_smul, TauCeti.Probability.map_circleSphereHomeomorph_haarAddCircle,
    TauCeti.Probability.uniformSphereMeasure_def, ← unitCircleMeasure_def, unitCircleMeasure_univ,
    smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  exact TauCeti.circleSphereHomeomorph.continuous.measurable.aemeasurable

/-- `TauCeti.circleSphereHomeomorph` is measure-preserving from `(2π) • AddCircle.haarAddCircle` to
`unitCircleMeasure`. -/
theorem measurePreserving_circleSphereHomeomorph :
    MeasurePreserving TauCeti.circleSphereHomeomorph
      (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) unitCircleMeasure :=
  ⟨TauCeti.circleSphereHomeomorph.continuous.measurable,
    map_circleSphereHomeomorph_smul_haarAddCircle⟩

/-- `TauCeti.circleSphereHomeomorph.symm` is measure-preserving from `unitCircleMeasure` to
`(2π) • AddCircle.haarAddCircle`. -/
theorem measurePreserving_circleSphereHomeomorph_symm :
    MeasurePreserving TauCeti.circleSphereHomeomorph.symm
      unitCircleMeasure (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) :=
  (show MeasurePreserving TauCeti.circleSphereHomeomorph.toMeasurableEquiv
      (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) unitCircleMeasure from
    ⟨TauCeti.circleSphereHomeomorph.toMeasurableEquiv.measurable,
      map_circleSphereHomeomorph_smul_haarAddCircle⟩).symm

private theorem map_polarUnitSphere_restrict_Ioc_eq_map_addCircle (a : ℝ) :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc a (a + 2 * Real.pi))) =
      Measure.map TauCeti.circleSphereHomeomorph
        (volume : Measure (AddCircle (2 * Real.pi))) := by
  have hcomp : InnerProductSpace.polarUnitSphere =
      TauCeti.circleSphereHomeomorph ∘ ((↑) : ℝ → AddCircle (2 * Real.pi)) :=
    funext fun θ ↦ (InnerProductSpace.circleSphereHomeomorph_coe_eq_polarUnitSphere θ).symm
  rw [hcomp, ← Measure.map_map TauCeti.circleSphereHomeomorph.continuous.measurable
    AddCircle.measurable_mk', (AddCircle.measurePreserving_mk (2 * Real.pi) a).map_eq]

/-- Pushforward of Lebesgue measure on `(a, a + 2π]` under `polarUnitSphere` equals
`unitCircleMeasure` for every `a : ℝ`. -/
theorem map_polarUnitSphere_restrict_Ioc (a : ℝ) :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc a (a + 2 * Real.pi))) =
      unitCircleMeasure := by
  rw [map_polarUnitSphere_restrict_Ioc_eq_map_addCircle a,
    AddCircle.volume_eq_smul_haarAddCircle, map_circleSphereHomeomorph_smul_haarAddCircle]

/-- Pushforward of Lebesgue measure on `(-π, π]` under `polarUnitSphere` equals
`unitCircleMeasure`. -/
theorem map_polarUnitSphere_restrict_Ioc_neg_pi_pi :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc (-Real.pi) Real.pi)) =
      unitCircleMeasure := by
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    map_polarUnitSphere_restrict_Ioc (-Real.pi)

/-- Pushforward of Lebesgue measure on `(0, 2π]` under `polarUnitSphere` equals
`unitCircleMeasure`. -/
theorem map_polarUnitSphere_restrict_Ioc_zero_two_pi :
    Measure.map InnerProductSpace.polarUnitSphere (volume.restrict (Ioc 0 (2 * Real.pi))) =
      unitCircleMeasure := by simpa using map_polarUnitSphere_restrict_Ioc 0

/-- Integrating any Banach-valued function over `unitCircleMeasure` reduces to the interval
integral over `a .. a + 2π` along `polarUnitSphere`. -/
theorem integral_unitCircleMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : ℝ) (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    ∫ u, f u ∂unitCircleMeasure =
      ∫ θ in a..a + 2 * Real.pi, f (InnerProductSpace.polarUnitSphere θ) := by
  let e := TauCeti.circleSphereHomeomorph.toMeasurableEquiv
  have hmap : Measure.map e (volume : Measure (AddCircle (2 * Real.pi))) = unitCircleMeasure := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact map_circleSphereHomeomorph_smul_haarAddCircle
  rw [← hmap, e.measurableEmbedding.integral_map]
  change ∫ b : AddCircle (2 * Real.pi), f (TauCeti.circleSphereHomeomorph b) = _
  rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) a]
  simp only [InnerProductSpace.circleSphereHomeomorph_coe_eq_polarUnitSphere]

/-- Integrating over `unitCircleMeasure` equals the interval integral over `-π .. π` along
`polarUnitSphere`. -/
theorem integral_unitCircleMeasure_eq_intervalIntegral_neg_pi_pi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    ∫ u, f u ∂unitCircleMeasure =
      ∫ θ in -Real.pi..Real.pi, f (InnerProductSpace.polarUnitSphere θ) := by
  have h := integral_unitCircleMeasure_eq_intervalIntegral (-Real.pi) f
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h

/-- Integrating over `unitCircleMeasure` equals the interval integral over `0 .. 2π` along
`polarUnitSphere`. -/
theorem integral_unitCircleMeasure_eq_intervalIntegral_zero_two_pi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E) :
    ∫ u, f u ∂unitCircleMeasure =
      ∫ θ in (0 : ℝ)..2 * Real.pi, f (InnerProductSpace.polarUnitSphere θ) := by
  simpa using integral_unitCircleMeasure_eq_intervalIntegral 0 f

/-- Integrability with respect to `unitCircleMeasure` is equivalent to `IntervalIntegrable` on
`a .. a + 2π` along `polarUnitSphere`. -/
theorem integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi {E : Type*}
    [NormedAddCommGroup E] (a : ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E} :
    Integrable f unitCircleMeasure ↔
      IntervalIntegrable (fun θ ↦ f (InnerProductSpace.polarUnitSphere θ)) volume a
        (a + 2 * Real.pi) := by
  let eIoc : Ioc a (a + 2 * Real.pi) ≃ᵐ S1 :=
    (AddCircle.measurableEquivIoc (2 * Real.pi) a).symm.trans
      TauCeti.circleSphereHomeomorph.toMeasurableEquiv
  have hmap_sub : Measure.map (AddCircle.measurableEquivIoc (2 * Real.pi) a).symm
      (Measure.comap Subtype.val volume) = (volume : Measure (AddCircle (2 * Real.pi))) := by
    have heq : ⇑(AddCircle.measurableEquivIoc (2 * Real.pi) a) =
        AddCircle.equivIoc (2 * Real.pi) a := rfl
    have hmp' : MeasurePreserving (AddCircle.measurableEquivIoc (2 * Real.pi) a)
        volume (Measure.comap Subtype.val volume) := by
      rw [heq]; exact AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := a)
    exact hmp'.symm.map_eq
  have hmap_e : Measure.map eIoc (Measure.comap Subtype.val volume) = unitCircleMeasure := by
    rw [MeasurableEquiv.coe_trans, ← Measure.map_map
      TauCeti.circleSphereHomeomorph.toMeasurableEquiv.measurable
      (AddCircle.measurableEquivIoc (2 * Real.pi) a).symm.measurable, hmap_sub,
      AddCircle.volume_eq_smul_haarAddCircle]
    exact map_circleSphereHomeomorph_smul_haarAddCircle
  rw [← hmap_e, eIoc.measurableEmbedding.integrable_map_iff,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]),
    integrableOn_iff_comap_subtypeVal measurableSet_Ioc]
  refine integrable_congr (Eventually.of_forall fun x ↦ ?_)
  change f (TauCeti.circleSphereHomeomorph (x.val : AddCircle (2 * Real.pi))) =
    f (InnerProductSpace.polarUnitSphere x.val)
  rw [InnerProductSpace.circleSphereHomeomorph_coe_eq_polarUnitSphere]

/-- Integrability with respect to `unitCircleMeasure` is equivalent to `IntervalIntegrable` on
`-π .. π` along `polarUnitSphere`. -/
theorem integrable_unitCircleMeasure_iff_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E} :
    Integrable f unitCircleMeasure ↔
      IntervalIntegrable (fun θ ↦ f (InnerProductSpace.polarUnitSphere θ)) volume
        (-Real.pi) Real.pi := by
  have h := integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi (-Real.pi) (f := f)
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h

/-- Integrability with respect to `unitCircleMeasure` is equivalent to `IntervalIntegrable` on
`0 .. 2π` along `polarUnitSphere`. -/
theorem integrable_unitCircleMeasure_iff_intervalIntegrable_zero_two_pi {E : Type*}
    [NormedAddCommGroup E] {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → E} :
    Integrable f unitCircleMeasure ↔
      IntervalIntegrable (fun θ ↦ f (InnerProductSpace.polarUnitSphere θ)) volume
        0 (2 * Real.pi) := by
  simpa using integrable_unitCircleMeasure_iff_intervalIntegrable_add_two_pi 0 (f := f)

/-- Antipodal negation `u ↦ -u` on `S¹` preserves `unitCircleMeasure`. -/
theorem measurePreserving_neg_unitCircleMeasure :
    MeasurePreserving Neg.neg unitCircleMeasure unitCircleMeasure := by
  let f : E2 ≃ₗᵢ[ℝ] E2 := LinearIsometryEquiv.neg ℝ
  have hmap := f.map_toSphere (volume : Measure E2)
  rw [f.measurePreserving.map_eq, ← unitCircleMeasure_def] at hmap
  have hfun : (Subtype.map f fun x hx ↦ by simpa using hx : S1 → S1) = Neg.neg := by ext u i; rfl
  rw [hfun] at hmap
  exact ⟨continuous_neg.measurable, hmap⟩

/-! ### 3. Planar Angular Modes and Phase-Modulated Circle Fourier Modes -/

/-- Normalized `m`-th angular Fourier mode `x ↦ exp (I * m * planarArg x) / √(2π)` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarAngularMode (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (Complex.I * (m : ℂ) * (InnerProductSpace.planarArg x : ℂ)) /
    Real.sqrt (2 * Real.pi)

/-- Definitional unfolding of `MeasureTheory.planarAngularMode`. -/
theorem planarAngularMode_def (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarAngularMode m x =
      Complex.exp (Complex.I * (m : ℂ) * (InnerProductSpace.planarArg x : ℂ)) /
        Real.sqrt (2 * Real.pi) := by rfl

/-- Borel measurability of `planarAngularMode m`. -/
@[fun_prop]
theorem measurable_planarAngularMode (m : ℤ) : Measurable (planarAngularMode m) := by
  rw [funext (planarAngularMode_def m)]
  exact (Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      InnerProductSpace.measurable_planarArg))).div_const _

/-- Positive radial scaling leaves `planarAngularMode m` invariant. -/
theorem planarAngularMode_smul_of_pos (m : ℤ) {r : ℝ} (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarAngularMode m (r • x) = planarAngularMode m x := by
  rw [planarAngularMode_def, InnerProductSpace.planarArg_smul_of_pos hr, planarAngularMode_def]

/-- Norm of `planarAngularMode m x` equals `(√(2π))⁻¹` for every `x` in the plane. -/
@[simp, grind =]
theorem norm_planarAngularMode (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarAngularMode m x‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [planarAngularMode_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show Complex.I * (m : ℂ) * (InnerProductSpace.planarArg x : ℂ) =
      (((m : ℝ) * InnerProductSpace.planarArg x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_div]

/-- Conjugating `planarAngularMode m` negates the angular frequency `m`. -/
theorem planarAngularMode_neg_mode (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    planarAngularMode (-m) x = conj (planarAngularMode m x) := by
  rw [planarAngularMode_def, planarAngularMode_def, map_div₀, Complex.conj_ofReal,
    ← Complex.exp_conj]
  congr 2; simp [Int.cast_neg]

/-- Normalized `m`-th Fourier mode `u ↦ exp (I * m * planarArg u) / √(2π)` on the planar unit
circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def circleFourierFun (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℂ :=
  planarAngularMode m (u : EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `MeasureTheory.circleFourierFun`. -/
theorem circleFourierFun_def (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun m u = planarAngularMode m (u : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- On `S¹`, `circleFourierFun m u` agrees everywhere with the integer power
`(Complex.orthonormalBasisOneI.repr.symm u) ^ m / √(2π)` without any branch-cut discontinuity. -/
theorem circleFourierFun_eq_zpow (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun m u =
      (Complex.orthonormalBasisOneI.repr.symm (u : EuclideanSpace ℝ (Fin 2))) ^ m /
        Real.sqrt (2 * Real.pi) := by
  rw [circleFourierFun_def, planarAngularMode_def, InnerProductSpace.planarArg_def]
  set z : ℂ := Complex.orthonormalBasisOneI.repr.symm (u : E2)
  have hz_norm : ‖z‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp u.property
  have hexp : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z; rwa [hz_norm, Complex.ofReal_one, one_mul] at h
  rw [show Complex.I * (m : ℂ) * (Complex.arg z : ℂ) =
    (m : ℂ) * ((Complex.arg z : ℂ) * Complex.I) by ring, Complex.exp_intCast_mul, hexp]

/-- Continuity of `circleFourierFun m` on the planar unit circle `S¹`. -/
@[fun_prop] theorem continuous_circleFourierFun (m : ℤ) : Continuous (circleFourierFun m) := by
  rw [funext (circleFourierFun_eq_zpow m)]
  have hcont : Continuous (fun u : S1 ↦ Complex.orthonormalBasisOneI.repr.symm (u : E2)) :=
    Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtypeVal
  refine (hcont.zpow₀ m fun u ↦ Or.inl fun hu ↦ ?_).div_const _
  have h1 : ‖Complex.orthonormalBasisOneI.repr.symm (u : E2)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp u.property
  simp [hu] at h1

/-- Evaluates `circleFourierFun m` at `polarUnitSphere θ` for every real angle `θ : ℝ`. -/
@[simp, grind =] theorem circleFourierFun_polarUnitSphere (m : ℤ) (θ : ℝ) :
    circleFourierFun m (InnerProductSpace.polarUnitSphere θ) =
      Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) / Real.sqrt (2 * Real.pi) := by
  rw [circleFourierFun_eq_zpow, InnerProductSpace.coe_polarUnitSphere,
    InnerProductSpace.orthonormalBasisOneI_repr_symm_polarUnitVec, ← Complex.exp_intCast_mul]
  congr 2; ring

/-- Negating the frequency index `m` conjugates `circleFourierFun m`. -/
theorem circleFourierFun_neg_mode (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun (-m) u = conj (circleFourierFun m u) := planarAngularMode_neg_mode m (u : E2)

/-- Antipodal parity of `circleFourierFun m` on `S¹`: `e_m(-u) = (-1)^m e_m(u)`. -/
theorem circleFourierFun_antipodal (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun m (-u) = (-1 : ℂ) ^ m * circleFourierFun m u := by
  rw [circleFourierFun_eq_zpow, circleFourierFun_eq_zpow]
  have hneg : Complex.orthonormalBasisOneI.repr.symm ((-u : S1) : E2) =
      (-1 : ℂ) * Complex.orthonormalBasisOneI.repr.symm (u : E2) := by
    change Complex.orthonormalBasisOneI.repr.symm (-(u : E2)) = _
    rw [map_neg, neg_one_mul]
  rw [hneg, mul_zpow, mul_div_assoc]

/-- Pointwise modulus of `circleFourierFun m` on `S¹` equals `(√(2π))⁻¹`. -/
@[simp, grind =] theorem norm_circleFourierFun (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖circleFourierFun m u‖ = (Real.sqrt (2 * Real.pi))⁻¹ := norm_planarAngularMode m (u : E2)

/-- The zero-frequency mode `circleFourierFun 0` is the constant `(√(2π))⁻¹`. -/
@[simp, grind =] theorem circleFourierFun_zero
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circleFourierFun 0 u = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ) := by
  rw [circleFourierFun_eq_zpow, zpow_zero, one_div, Complex.ofReal_inv]

/-- Phase-modulated `m`-th Fourier mode `u ↦ exp (-I * κ * ⟪c, u⟫) * circleFourierFun m u` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
def modulatedCircleFourierFun (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℂ :=
  Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
    circleFourierFun m u

/-- Definitional unfolding of `MeasureTheory.modulatedCircleFourierFun`. -/
theorem modulatedCircleFourierFun_def (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun κ c m u =
      Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ : ℂ)) *
        circleFourierFun m u := by rfl

@[simp, grind =] theorem modulatedCircleFourierFun_zero_wavenumber (c : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun 0 c m u = circleFourierFun m u := by
  simp [modulatedCircleFourierFun_def]

@[simp, grind =] theorem modulatedCircleFourierFun_zero_center (κ : ℝ) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun κ 0 m u = circleFourierFun m u := by
  simp [modulatedCircleFourierFun_def]

/-- Continuity of `modulatedCircleFourierFun κ c m` on `S¹`. -/
@[fun_prop] theorem continuous_modulatedCircleFourierFun (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) : Continuous (modulatedCircleFourierFun κ c m) := by
  rw [funext (modulatedCircleFourierFun_def κ c m)]
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_subtypeVal)))).mul (continuous_circleFourierFun m)

/-- Antipodal transformation of `modulatedCircleFourierFun`: negating the direction `u` flips the
center `c` to `-c` and multiplies by `(-1)^m`. -/
theorem modulatedCircleFourierFun_antipodal (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    modulatedCircleFourierFun κ c m (-u) =
      (-1 : ℂ) ^ m * modulatedCircleFourierFun κ (-c) m u := by
  rw [modulatedCircleFourierFun_def, modulatedCircleFourierFun_def, circleFourierFun_antipodal]
  have hinner : ⟪c, ((-u : S1) : E2)⟫_ℝ = ⟪-c, (u : E2)⟫_ℝ := by simp
  rw [hinner]; ring

/-- Pointwise modulus of `modulatedCircleFourierFun κ c m` on `S¹` equals `(√(2π))⁻¹`. -/
@[simp, grind =] theorem norm_modulatedCircleFourierFun (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (m : ℤ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖modulatedCircleFourierFun κ c m u‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [modulatedCircleFourierFun_def, norm_mul, norm_circleFourierFun,
    show -Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) =
      ((-κ * ⟪c, (u : E2)⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### 4. Orthonormal Hilbert Bases of `L²(S¹)` -/

private lemma map_hilbertBasis_apply {ι 𝕜 G₁ G₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup G₁] [InnerProductSpace 𝕜 G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace 𝕜 G₂]
    (b : HilbertBasis ι 𝕜 G₁) (U : G₁ ≃ₗᵢ[𝕜] G₂) (i : ι) :
    HilbertBasis.ofRepr (U.symm.trans b.repr) i = U (b i) := by
  classical
  change U (b.repr.symm (lp.single 2 i (1 : 𝕜))) = U (b i)
  rw [b.repr_symm_single]

private lemma ae_eq_smul_haarAddCircle_iff {α : Type*} {f g : AddCircle (2 * Real.pi) → α} :
    f =ᵐ[ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle] g ↔
      f =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)] g := by
  have hc : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  simp only [Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

private lemma memLp_unitCircle_of_haarAddCircle
    {f : AddCircle (2 * Real.pi) → ℂ} (hf : MemLp f 2 AddCircle.haarAddCircle) :
    MemLp (fun u ↦ ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
      f (TauCeti.circleSphereHomeomorph.symm u)) 2 unitCircleMeasure := by
  have hvol : MemLp f 2 (volume : Measure (AddCircle (2 * Real.pi))) := hf.of_haarAddCircle
  rw [AddCircle.volume_eq_smul_haarAddCircle] at hvol
  exact (hvol.comp_measurePreserving measurePreserving_circleSphereHomeomorph_symm).const_mul _

private lemma memLp_haarAddCircle_of_unitCircle {g : S1 → ℂ} (hg : MemLp g 2 unitCircleMeasure) :
    MemLp (fun θ ↦ (Real.sqrt (2 * Real.pi) : ℂ) *
      g (TauCeti.circleSphereHomeomorph θ)) 2 AddCircle.haarAddCircle := by
  have hcomp := (hg.comp_measurePreserving measurePreserving_circleSphereHomeomorph).const_mul
    (Real.sqrt (2 * Real.pi) : ℂ)
  rw [← AddCircle.volume_eq_smul_haarAddCircle] at hcomp
  exact hcomp.haarAddCircle

private def addCircleL2LinearEquiv :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≃ₗ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toFun f := (memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).toLp _
  invFun g := (memLp_haarAddCircle_of_unitCircle (Lp.memLp g)).toLp _
  map_add' f₁ f₂ := by
    apply Lp.ext
    have hcomp := measurePreserving_circleSphereHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
      (ae_eq_smul_haarAddCircle_iff.mpr (Lp.coeFn_add f₁ f₂))
    filter_upwards [(memLp_unitCircle_of_haarAddCircle (Lp.memLp (f₁ + f₂))).coeFn_toLp,
      Lp.coeFn_add (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₁)).toLp
        (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₂)).toLp,
      (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₁)).coeFn_toLp,
      (memLp_unitCircle_of_haarAddCircle (Lp.memLp f₂)).coeFn_toLp, hcomp] with u hs ha h₁ h₂ hc
    dsimp only [Function.comp_def, Pi.add_apply] at ha hc ⊢
    rw [hs, ha, h₁, h₂, hc, mul_add]
  map_smul' c f := by
    apply Lp.ext
    have hcomp := measurePreserving_circleSphereHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
      (ae_eq_smul_haarAddCircle_iff.mpr (Lp.coeFn_smul c f))
    filter_upwards [(memLp_unitCircle_of_haarAddCircle (Lp.memLp (c • f))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).toLp _),
      (memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).coeFn_toLp, hcomp] with u hcs hs hf hc
    dsimp only [RingHom.id_apply, Function.comp_def, Pi.smul_apply, smul_eq_mul] at hs hc ⊢
    rw [hcs, hs, hf, hc]; ring
  left_inv f := by
    apply Lp.ext
    have h₁ := (memLp_haarAddCircle_of_unitCircle
      (Lp.memLp ((memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).toLp _))).coeFn_toLp
    have h₂ := ae_eq_smul_haarAddCircle_iff.mp
      (measurePreserving_circleSphereHomeomorph.quasiMeasurePreserving.ae_eq_comp
        (memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).coeFn_toLp)
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    filter_upwards [h₁, h₂] with θ ha hb
    dsimp only [Function.comp_def] at hb
    rw [TauCeti.circleSphereHomeomorph.symm_apply_apply] at hb
    rw [ha, hb, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  right_inv g := by
    apply Lp.ext
    have h₁ := (memLp_unitCircle_of_haarAddCircle
      (Lp.memLp ((memLp_haarAddCircle_of_unitCircle (Lp.memLp g)).toLp _))).coeFn_toLp
    have h₂ := measurePreserving_circleSphereHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
      (ae_eq_smul_haarAddCircle_iff.mpr
        (memLp_haarAddCircle_of_unitCircle (Lp.memLp g)).coeFn_toLp)
    have hne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    filter_upwards [h₁, h₂] with u ha hb
    dsimp only [Function.comp_def] at hb
    rw [TauCeti.circleSphereHomeomorph.apply_symm_apply] at hb
    rw [ha, hb, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Unitary `LinearIsometryEquiv` transporting `Lp ℂ 2 (AddCircle.haarAddCircle (T := 2π))` onto
`Lp ℂ 2 unitCircleMeasure` via pullback along `TauCeti.circleSphereHomeomorph.symm` and scaling by
`(√(2π))⁻¹`. -/
def addCircleL2ToUnitCircleL2 :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ≃ₗᵢ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toLinearEquiv := addCircleL2LinearEquiv
  norm_map' f := by
    change ‖addCircleL2LinearEquiv f‖ = ‖f‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg f),
      norm_sq_eq_re_inner (𝕜 := ℂ) (addCircleL2LinearEquiv f), norm_sq_eq_re_inner (𝕜 := ℂ) f]
    congr 1; rw [L2.inner_def, L2.inner_def]
    have hcongr : ∫ u, ⟪(addCircleL2LinearEquiv f) u, (addCircleL2LinearEquiv f) u⟫_ℂ
        ∂unitCircleMeasure =
        ∫ u, (2 * Real.pi : ℂ)⁻¹ *
          ⟪f (TauCeti.circleSphereHomeomorph.symm u),
            f (TauCeti.circleSphereHomeomorph.symm u)⟫_ℂ ∂unitCircleMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_unitCircle_of_haarAddCircle (Lp.memLp f)).coeFn_toLp] with u hu
      have hu' : (addCircleL2LinearEquiv f) u = ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
          f (TauCeti.circleSphereHomeomorph.symm u) := hu
      have hsq : ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) =
          (2 * Real.pi : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]; push_cast; rfl
      rw [hu']
      simp only [RCLike.inner_apply, map_mul, Complex.conj_inv, Complex.conj_ofReal]
      calc ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              f (TauCeti.circleSphereHomeomorph.symm u)) *
            ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ *
              conj (f (TauCeti.circleSphereHomeomorph.symm u)))
          = ((Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹) *
              (f (TauCeti.circleSphereHomeomorph.symm u) *
                conj (f (TauCeti.circleSphereHomeomorph.symm u))) := by ring
        _ = (2 * Real.pi : ℂ)⁻¹ *
              (f (TauCeti.circleSphereHomeomorph.symm u) *
                conj (f (TauCeti.circleSphereHomeomorph.symm u))) := by rw [hsq]
    have hint_comp := measurePreserving_circleSphereHomeomorph_symm.integral_comp
      TauCeti.circleSphereHomeomorph.symm.toMeasurableEquiv.measurableEmbedding
      (fun θ ↦ ⟪f θ, f θ⟫_ℂ)
    rw [hcongr, integral_const_mul, hint_comp,
      ← AddCircle.volume_eq_smul_haarAddCircle, AddCircle.integral_haarAddCircle,
      Complex.real_smul]
    push_cast; ring

/-- Standard orthonormal Fourier basis `(e_m)_{m ∈ ℤ}` of `L²(S¹)`, transported from
`fourierBasis` on `AddCircle (2π)` via `addCircleL2ToUnitCircleL2`. -/
def circleFourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 unitCircleMeasure) :=
  HilbertBasis.ofRepr (addCircleL2ToUnitCircleL2.symm.trans AddCircle.fourierBasis.repr)

/-- Definitional unfolding of `MeasureTheory.circleFourierBasis`. -/
theorem circleFourierBasis_def :
    circleFourierBasis =
      HilbertBasis.ofRepr (addCircleL2ToUnitCircleL2.symm.trans AddCircle.fourierBasis.repr) := by
        rfl

/-- Almost-everywhere evaluation of `circleFourierBasis m` as `circleFourierFun m`. -/
theorem coeFn_circleFourierBasis (m : ℤ) :
    ⇑(circleFourierBasis m) =ᵐ[unitCircleMeasure] circleFourierFun m := by
  rw [circleFourierBasis_def, map_hilbertBasis_apply]
  have h₁ := (memLp_unitCircle_of_haarAddCircle
    (Lp.memLp (AddCircle.fourierBasis (T := 2 * Real.pi) m))).coeFn_toLp
  have hfb : ⇑(AddCircle.fourierBasis (T := 2 * Real.pi) m) =ᵐ[AddCircle.haarAddCircle]
      AddCircle.fourier (T := 2 * Real.pi) m := by
    simpa only [AddCircle.coe_fourierBasis] using AddCircle.coeFn_fourierLp (T := 2 * Real.pi) 2 m
  have h₂ := measurePreserving_circleSphereHomeomorph_symm.quasiMeasurePreserving.ae_eq_comp
    (ae_eq_smul_haarAddCircle_iff.mpr hfb)
  filter_upwards [h₁, h₂] with u ha hb
  dsimp only [Function.comp_def] at hb
  have ha' : (addCircleL2ToUnitCircleL2 (AddCircle.fourierBasis m)) u =
      ((Real.sqrt (2 * Real.pi) : ℂ))⁻¹ *
        (AddCircle.fourierBasis (T :=
          2 * Real.pi) m) (TauCeti.circleSphereHomeomorph.symm u) :=
    ha
  rw [ha', hb, InnerProductSpace.circleSphereHomeomorph_symm_apply, AddCircle.fourier_coe_apply,
    circleFourierFun_def, planarAngularMode_def, div_eq_mul_inv, mul_comm]
  congr 2; push_cast; field_simp [Real.two_pi_pos.ne']

/-- Fourier coefficient formula for `circleFourierBasis.repr`. -/
theorem circleFourierBasis_repr_apply (f : Lp ℂ 2 unitCircleMeasure) (m : ℤ) :
    circleFourierBasis.repr f m = ∫ u, conj (circleFourierFun m u) * f u ∂unitCircleMeasure := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  exact integral_congr_ae ((coeFn_circleFourierBasis m).mono fun _ hu ↦ by simp [hu, mul_comm])

private def phaseModulationFun (κ : ℝ) (c : E2) (u : S1) : ℂ :=
  Complex.exp (-Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ))

private lemma continuous_phaseModulationFun (κ : ℝ) (c : E2) :
    Continuous (phaseModulationFun κ c) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.inner continuous_subtypeVal)))

private lemma norm_phaseModulationFun (κ : ℝ) (c : E2) (u : S1) :
    ‖phaseModulationFun κ c u‖ = 1 := by
  rw [phaseModulationFun, show -Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) =
    ((-κ * ⟪c, (u : E2)⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma phaseModulationFun_mul_neg (κ : ℝ) (c : E2) (u : S1) :
    phaseModulationFun (-κ) c u * phaseModulationFun κ c u = 1 := by
  rw [phaseModulationFun, phaseModulationFun, ← Complex.exp_add]
  have h0 : -Complex.I * ((-κ : ℝ) : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) +
      -Complex.I * (κ : ℂ) * (⟪c, (u : E2)⟫_ℝ : ℂ) = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero]

private lemma memLp_phaseModulation_mul (κ : ℝ) (c : E2) {f : S1 → ℂ}
    (hf : MemLp f 2 unitCircleMeasure) :
    MemLp (fun u ↦ phaseModulationFun κ c u * f u) 2 unitCircleMeasure :=
  hf.norm.mono'
    ((continuous_phaseModulationFun κ c).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by simp [norm_phaseModulationFun])

private def phaseModulationLinearEquiv (κ : ℝ) (c : E2) :
    Lp ℂ 2 unitCircleMeasure ≃ₗ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toFun f := (memLp_phaseModulation_mul κ c (Lp.memLp f)).toLp _
  invFun g := (memLp_phaseModulation_mul (-κ) c (Lp.memLp g)).toLp _
  map_add' f₁ f₂ := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp (f₁ + f₂))).coeFn_toLp,
      Lp.coeFn_add (memLp_phaseModulation_mul κ c (Lp.memLp f₁)).toLp
        (memLp_phaseModulation_mul κ c (Lp.memLp f₂)).toLp,
      (memLp_phaseModulation_mul κ c (Lp.memLp f₁)).coeFn_toLp,
      (memLp_phaseModulation_mul κ c (Lp.memLp f₂)).coeFn_toLp,
      Lp.coeFn_add f₁ f₂] with u hsum hadd h₁ h₂ hf
    dsimp only [Pi.add_apply] at hadd hf ⊢; rw [hsum, hadd, h₁, h₂, hf, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp (a • f))).coeFn_toLp,
      Lp.coeFn_smul a ((memLp_phaseModulation_mul κ c (Lp.memLp f)).toLp _),
      (memLp_phaseModulation_mul κ c (Lp.memLp f)).coeFn_toLp,
      Lp.coeFn_smul a f] with u ha hs hf hfa
    dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hs hfa ⊢
    rw [ha, hs, hf, hfa]; ring
  left_inv f := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul (-κ) c
      (Lp.memLp ((memLp_phaseModulation_mul κ c (Lp.memLp f)).toLp _))).coeFn_toLp,
      (memLp_phaseModulation_mul κ c (Lp.memLp f)).coeFn_toLp] with u h₁ h₂
    rw [h₁, h₂, ← mul_assoc, phaseModulationFun_mul_neg, one_mul]
  right_inv g := by
    apply Lp.ext
    filter_upwards [(memLp_phaseModulation_mul κ c
      (Lp.memLp ((memLp_phaseModulation_mul (-κ) c (Lp.memLp g)).toLp _))).coeFn_toLp,
      (memLp_phaseModulation_mul (-κ) c (Lp.memLp g)).coeFn_toLp] with u h₁ h₂
    rw [h₁, h₂, ← mul_assoc, mul_comm (phaseModulationFun κ c u), phaseModulationFun_mul_neg,
      one_mul]

private def phaseModulationL2Equiv (κ : ℝ) (c : E2) :
    Lp ℂ 2 unitCircleMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 unitCircleMeasure where
  toLinearEquiv := phaseModulationLinearEquiv κ c
  norm_map' f := by
    change ‖phaseModulationLinearEquiv κ c f‖ = ‖f‖
    rw [Lp.norm_def (phaseModulationLinearEquiv κ c f), Lp.norm_def f]; congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp f)).coeFn_toLp] with u hu
    have hu' : (phaseModulationLinearEquiv κ c f) u = phaseModulationFun κ c u * f u := hu
    rw [hu', norm_mul, norm_phaseModulationFun, one_mul]

/-- Phase-modulated orthonormal Fourier basis `(e^c_m)_{m ∈ ℤ}` of `L²(S¹)`. -/
def modulatedCircleFourierBasis (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 unitCircleMeasure) :=
  HilbertBasis.ofRepr ((phaseModulationL2Equiv κ c).symm.trans circleFourierBasis.repr)

/-- Almost-everywhere evaluation of `modulatedCircleFourierBasis κ c m` as
`modulatedCircleFourierFun κ c m`. -/
theorem coeFn_modulatedCircleFourierBasis (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    ⇑(modulatedCircleFourierBasis κ c m) =ᵐ[unitCircleMeasure]
      modulatedCircleFourierFun κ c m := by
  rw [modulatedCircleFourierBasis, map_hilbertBasis_apply]
  filter_upwards [(memLp_phaseModulation_mul κ c (Lp.memLp (circleFourierBasis m))).coeFn_toLp,
    coeFn_circleFourierBasis m] with u h₁ h₂
  have h₁' : (phaseModulationL2Equiv κ c (circleFourierBasis m)) u =
      phaseModulationFun κ c u * (circleFourierBasis m) u := h₁
  rw [h₁', h₂, modulatedCircleFourierFun_def, phaseModulationFun]

/-- Expansion coefficient formula for `modulatedCircleFourierBasis κ c`. -/
theorem modulatedCircleFourierBasis_repr_apply (κ : ℝ) (c : EuclideanSpace ℝ (Fin 2))
    (f : Lp ℂ 2 unitCircleMeasure) (m : ℤ) :
    (modulatedCircleFourierBasis κ c).repr f m =
      ∫ u, conj (modulatedCircleFourierFun κ c m u) * f u ∂unitCircleMeasure := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  exact integral_congr_ae ((coeFn_modulatedCircleFourierBasis κ c m).mono fun _ hu ↦
    by simp [hu, mul_comm])

/-- Positive benchmark: `circleFourierBasis 0` in `L²(S¹)` has unit `L²` norm and equals
`(√(2π))⁻¹` almost everywhere. -/
theorem norm_circleFourierBasis_zero :
    ‖circleFourierBasis 0‖ = 1 ∧
      (∀ᵐ u ∂unitCircleMeasure, circleFourierBasis 0 u = ((Real.sqrt (2 * Real.pi))⁻¹ : ℝ)) :=
  ⟨circleFourierBasis.orthonormal.1 0,
    (coeFn_circleFourierBasis 0).mono fun _ hu ↦ hu.trans (circleFourierFun_zero _)⟩

end MeasureTheory
