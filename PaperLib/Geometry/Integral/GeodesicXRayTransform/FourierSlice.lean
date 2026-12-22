module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Parallel Line X-Ray Projection and the Hyperplane Fourier Slice Theorem

On a real inner product space `E`, subtracting the component along a vector `v` defines the
orthogonal hyperplane projection
`PaperLib.Geometry.Integral.GeodesicXRayTransform.orthogonalHyperplaneProj v z = z - ⟪z, v⟫_ℝ • v`.
Integrating a Banach-space-valued function `f : E → F` along lines `(y : E) + t • v` parameterized
by transverse basepoints `y : (ℝ ∙ v)ᗮ` defines the parallel line X-ray projection
`PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj v f`.

When `E` is finite-dimensional and `‖v‖ = 1`, orthogonal line coordinates preserve product Lebesgue
measure (`TauCeti.measurePreserving_orthogonalLineEquiv`), so
`PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj v f` is integrable on
`(ℝ ∙ v)ᗮ` whenever `f` is integrable on `E`, with total integral `∫ x, f x`, and its Fourier
integral along `(ℝ ∙ v)ᗮ` equals the restriction of `𝓕 f` to `(ℝ ∙ v)ᗮ`
(`PaperLib.Geometry.Integral.GeodesicXRayTransform.fourier_parallelXRayProj_eq`). Combining
distributional Fourier inversion on `L¹` (`MeasureTheory.Lp.ae_eq_fourierInv_of_fourier_eq`) with
continuity of `𝓕 f` and positivity of the spherical surface measure
`MeasureTheory.Measure.toSphere` on open sets shows that in dimension `2 ≤ Module.finrank ℝ E`,
any integrable function whose parallel X-ray projections vanish for sphere-almost-every direction
vanishes almost everywhere on `E`.

## Main declarations

All declarations below live in `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`:

* `orthogonalHyperplaneProj`: projection `z ↦ z - ⟪z, v⟫_ℝ • v`, with
  `orthogonalHyperplaneProj_def`, `orthogonalHyperplaneProj_apply`,
  `orthogonalHyperplaneProj_mem_orthogonal`, `orthogonalHyperplaneProj_self`,
  `orthogonalHyperplaneProj_eq_self_of_mem_orthogonal`, `orthogonalHyperplaneProj_add_smul`,
  `norm_sq_orthogonalHyperplaneProj_add_sq_inner`, and `continuous_orthogonalHyperplaneProj`.
* `exists_unit_orthogonal_of_two_le_finrank`: existence of a unit vector orthogonal to any given
  vector when `2 ≤ Module.finrank ℝ E`.
* `parallelXRayProj`: parallel line X-ray projection `y ↦ ∫ t : ℝ, f ((y : E) + t • v)` on
  `(ℝ ∙ v)ᗮ`, with `parallelXRayProj_def`, `parallelXRayProj_apply`, `parallelXRayProj_zero`,
  `parallelXRayProj_neg`, `parallelXRayProj_smul`, `parallelXRayProj_eq_zero_of_antisymm`,
  `integrable_parallelXRayProj`, and `integral_parallelXRayProj`.
* `fourier_parallelXRayProj_eq`, `fourier_parallelXRayProj_apply`: the hyperplane Fourier slice
  theorem identifying the `(ℝ ∙ v)ᗮ`-Fourier integral of `parallelXRayProj v f` with `𝓕 f`
  restricted to `(ℝ ∙ v)ᗮ`.
* `ae_eq_zero_of_integrable_of_fourier_eq_zero`, `ae_eq_zero_of_integrable_of_fourier_eq_zero'`:
  `L¹` Fourier uniqueness on a finite-dimensional real inner product space.
* `ae_eq_zero_of_parallelXRayProj_ae_eq_zero`, `ae_eq_zero_of_parallelXRayProj_ae_eq_zero_real`:
  uniqueness of an integrable function from its parallel X-ray projections in
  `Measure.toSphere volume`-almost every unit direction when `2 ≤ Module.finrank ℝ E`.
* `parallelXRayProj_indicator_unitDisk_zero`,
  `exists_integrable_parallelXRayProj_eq_zero_and_not_ae_eq_zero`: positive and negative witnesses
  on `EuclideanSpace ℝ (Fin 2)`.

## References

* F. Natterer, *The Mathematics of Computerized Tomography*, SIAM, 2001.
* S. Helgason, *Integral Geometry and Radon Transforms*, Springer, 2010.
* K. T. Smith, D. C. Solmon, and S. L. Wagner, *Practical and mathematical aspects of the problem
  of reconstructing objects from radiographs*, Bull. Amer. Math. Soc. **83** (1977), 1227–1270.
-/

public noncomputable section

open MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace PaperLib.Geometry.Integral.GeodesicXRayTransform

/-! ### Orthogonal Hyperplane Projection -/

section OrthogonalHyperplaneProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projection of `z` along `v` onto `(ℝ ∙ v)ᗮ`, given by `z - ⟪z, v⟫_ℝ • v` when `‖v‖ = 1`. -/
@[expose] def orthogonalHyperplaneProj (v z : E) : E :=
  z - ⟪z, v⟫_ℝ • v

/-- Definitional formula for
`PaperLib.Geometry.Integral.GeodesicXRayTransform.orthogonalHyperplaneProj`. -/
theorem orthogonalHyperplaneProj_def (v : E) :
    orthogonalHyperplaneProj v = fun z ↦ z - ⟪z, v⟫_ℝ • v :=
  (rfl)

@[simp, grind =]
theorem orthogonalHyperplaneProj_apply (v z : E) :
    orthogonalHyperplaneProj v z = z - ⟪z, v⟫_ℝ • v :=
  (rfl)

/-- For a unit vector `v`, `orthogonalHyperplaneProj v z` lies in `(ℝ ∙ v)ᗮ`. -/
theorem orthogonalHyperplaneProj_mem_orthogonal {v : E} (hv : ‖v‖ = 1) (z : E) :
    orthogonalHyperplaneProj v z ∈ (ℝ ∙ v)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, orthogonalHyperplaneProj_apply,
    inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hv]
  simp

/-- Projecting a unit vector `v` onto `(ℝ ∙ v)ᗮ` gives `0`. -/
@[simp high]
theorem orthogonalHyperplaneProj_self {v : E} (hv : ‖v‖ = 1) :
    orthogonalHyperplaneProj v v = 0 := by
  simp [hv]

/-- Vectors already in `(ℝ ∙ v)ᗮ` are fixed by `orthogonalHyperplaneProj v`. -/
theorem orthogonalHyperplaneProj_eq_self_of_mem_orthogonal {v y : E} (hy : y ∈ (ℝ ∙ v)ᗮ) :
    orthogonalHyperplaneProj v y = y := by
  have hy0 : ⟪y, v⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy
  simp [hy0]

/-- Translating `z` along a unit vector `v` leaves `orthogonalHyperplaneProj v z` unchanged. -/
theorem orthogonalHyperplaneProj_add_smul {v : E} (hv : ‖v‖ = 1) (z : E) (t : ℝ) :
    orthogonalHyperplaneProj v (z + t • v) = orthogonalHyperplaneProj v z := by
  simp only [orthogonalHyperplaneProj_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one, add_smul]
  abel

/-- Pythagorean decomposition `‖orthogonalHyperplaneProj v z‖ ^ 2 + ⟪z, v⟫_ℝ ^ 2 = ‖z‖ ^ 2` for a
unit vector `v`. -/
theorem norm_sq_orthogonalHyperplaneProj_add_sq_inner {v : E} (hv : ‖v‖ = 1) (z : E) :
    ‖orthogonalHyperplaneProj v z‖ ^ 2 + ⟪z, v⟫_ℝ ^ 2 = ‖z‖ ^ 2 := by
  let y : (ℝ ∙ v)ᗮ := ⟨orthogonalHyperplaneProj v z, orthogonalHyperplaneProj_mem_orthogonal hv z⟩
  have hz : (y : E) + ⟪z, v⟫_ℝ • v = z := sub_add_cancel z (⟪z, v⟫_ℝ • v)
  have hsq := TauCeti.norm_add_smul_sq v hv y ⟪z, v⟫_ℝ
  rw [hz] at hsq
  exact hsq.symm

/-- Joint continuity of `(v, z) ↦ orthogonalHyperplaneProj v z`. -/
theorem continuous_orthogonalHyperplaneProj :
    Continuous fun p : E × E ↦ orthogonalHyperplaneProj p.1 p.2 := by
  simp only [orthogonalHyperplaneProj_apply]
  fun_prop

/-- In a real inner product space of dimension at least `2`, every vector `ξ` admits a unit vector
orthogonal to `ξ`. -/
theorem exists_unit_orthogonal_of_two_le_finrank [FiniteDimensional ℝ E]
    (hd : 2 ≤ Module.finrank ℝ E) (ξ : E) :
    ∃ v : E, ‖v‖ = 1 ∧ ⟪ξ, v⟫_ℝ = 0 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
  have hspan : Module.finrank ℝ (ℝ ∙ ξ) ≤ 1 := by
    simpa using finrank_span_le_card ({ξ} : Set E)
  have hpos : 0 < Module.finrank ℝ (ℝ ∙ ξ)ᗮ := by omega
  have hnt : Nontrivial (ℝ ∙ ξ)ᗮ := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ ξ)ᗮ)
  have hwE : (w : E) ≠ 0 := by simpa using hw
  refine ⟨‖(w : E)‖⁻¹ • (w : E), norm_smul_inv_norm hwE, ?_⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((ℝ ∙ ξ)ᗮ.smul_mem ‖(w : E)‖⁻¹ w.property)

end OrthogonalHyperplaneProj

/-! ### Parallel Line X-Ray Projection -/

section ParallelXRayProj

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parallel line X-ray projection of `f : E → F` along `v`, integrating `f` over each affine
line `(y : E) + ℝ • v` indexed by `y : (ℝ ∙ v)ᗮ`. -/
@[expose] def parallelXRayProj (v : E) (f : E → F) (y : (ℝ ∙ v)ᗮ) : F :=
  ∫ t : ℝ, f ((y : E) + t • v)

/-- Definitional formula for
`PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj`. -/
theorem parallelXRayProj_def (v : E) (f : E → F) :
    parallelXRayProj v f = fun y : (ℝ ∙ v)ᗮ ↦ ∫ t : ℝ, f ((y : E) + t • v) :=
  (rfl)

@[simp, grind =]
theorem parallelXRayProj_apply (v : E) (f : E → F) (y : (ℝ ∙ v)ᗮ) :
    parallelXRayProj v f y = ∫ t : ℝ, f ((y : E) + t • v) :=
  (rfl)

@[simp]
theorem parallelXRayProj_zero (v : E) :
    parallelXRayProj v (0 : E → F) = 0 := by
  ext y
  simp

/-- Negation commutes with
`PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj`. -/
theorem parallelXRayProj_neg (v : E) (f : E → F) :
    parallelXRayProj v (-f) = -parallelXRayProj v f := by
  ext y
  simp [integral_neg]

/-- Scalar multiplication commutes with
`PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj`. -/
theorem parallelXRayProj_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] [SMulCommClass ℝ 𝕜 F] (v : E) (c : 𝕜) (f : E → F) :
    parallelXRayProj v (c • f) = c • parallelXRayProj v f := by
  ext y
  simp [integral_smul]

/-- Any function odd under reflection `t ↦ -t` along lines parallel to `v` has vanishing parallel
X-ray projection in direction `v`. -/
theorem parallelXRayProj_eq_zero_of_antisymm (v : E) {f : E → F}
    (hf : ∀ (y : (ℝ ∙ v)ᗮ) (t : ℝ), f ((y : E) + (-t) • v) = -f ((y : E) + t • v)) :
    parallelXRayProj v f = 0 := by
  ext y
  have hneg : parallelXRayProj v f y = -parallelXRayProj v f y := by
    calc
      parallelXRayProj v f y = ∫ t : ℝ, f ((y : E) + (-t) • v) := by
        symm
        exact integral_neg_eq_self (fun t : ℝ ↦ f ((y : E) + t • v)) volume
      _ = ∫ t : ℝ, -f ((y : E) + t • v) := by simp_rw [hf y]
      _ = -parallelXRayProj v f y := by rw [integral_neg, parallelXRayProj_apply]
  have htwo : (2 : ℝ) • parallelXRayProj v f y = 0 := by
    rw [two_smul]
    nth_rw 2 [hneg]
    exact add_neg_cancel _
  simpa using congrArg ((2⁻¹ : ℝ) • ·) htwo

section FiniteDimensional

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Fubini integrability for `PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj`:
if `f` is integrable on `E` and `‖v‖ = 1`, then `parallelXRayProj v f` is integrable on
`(ℝ ∙ v)ᗮ`. -/
theorem integrable_parallelXRayProj {v : E} (hv : ‖v‖ = 1) {f : E → F} (hf : Integrable f volume) :
    Integrable (parallelXRayProj v f) volume := by
  have hprod : Integrable (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ f (TauCeti.orthogonalLineEquiv v hv p))
      (volume.prod volume) :=
    (TauCeti.measurePreserving_orthogonalLineEquiv v hv).integrable_comp_of_integrable hf
  rw [parallelXRayProj_def]
  simpa only [TauCeti.orthogonalLineEquiv_apply] using hprod.integral_prod_left

/-- Cavalieri-Fubini identity for
`PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj`: integrating
`parallelXRayProj v f` over `(ℝ ∙ v)ᗮ` recovers `∫ x : E, f x` when `‖v‖ = 1` and `f` is
integrable. -/
theorem integral_parallelXRayProj {v : E} (hv : ‖v‖ = 1) {f : E → F} (hf : Integrable f volume) :
    ∫ y : (ℝ ∙ v)ᗮ, parallelXRayProj v f y = ∫ x : E, f x := by
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv v hv
  have hprod : Integrable (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ f (TauCeti.orthogonalLineEquiv v hv p))
      (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hf
  rw [← hmp.integral_comp (TauCeti.orthogonalLineEquiv v hv).toHomeomorph.measurableEmbedding f,
    integral_prod _ hprod]
  simp only [TauCeti.orthogonalLineEquiv_apply, parallelXRayProj_apply]

end FiniteDimensional

end ParallelXRayProj

/-! ### Hyperplane Fourier Slice Theorem and Uniqueness -/

section FourierSlice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Hyperplane Fourier slice theorem**: for an integrable function `f : E → F`, a unit vector
`v : E`, and a frequency `ξ : (ℝ ∙ v)ᗮ`, the Fourier integral of `parallelXRayProj v f` on
`(ℝ ∙ v)ᗮ` at `ξ` equals `𝓕 f (ξ : E)`. -/
theorem fourier_parallelXRayProj_eq {f : E → F} (hf : Integrable f volume) {v : E} (hv : ‖v‖ = 1)
    (ξ : (ℝ ∙ v)ᗮ) :
    ∫ y : (ℝ ∙ v)ᗮ, Real.fourierChar (-⟪(y : E), (ξ : E)⟫_ℝ) • parallelXRayProj v f y =
      𝓕 f (ξ : E) := by
  have hξ : ⟪v, (ξ : E)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp ξ.property
  have hg : Integrable (fun x : E ↦ Real.fourierChar (-⟪x, (ξ : E)⟫_ℝ) • f x) volume :=
    (Real.fourierIntegral_convergent_iff (ξ : E)).mpr hf
  rw [Real.fourier_eq, ← integral_parallelXRayProj hv hg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hphase (t : ℝ) : ⟪(y : E) + t • v, (ξ : E)⟫_ℝ = ⟪(y : E), (ξ : E)⟫_ℝ := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hξ, mul_zero, add_zero]
  simp only [parallelXRayProj_apply, hphase, Circle.smul_def, integral_smul]

/-- Operator form of the hyperplane Fourier slice theorem: `𝓕 (parallelXRayProj v f) ξ = 𝓕 f ξ`
for `ξ : (ℝ ∙ v)ᗮ`. -/
theorem fourier_parallelXRayProj_apply {f : E → F} (hf : Integrable f volume) {v : E}
    (hv : ‖v‖ = 1) (ξ : (ℝ ∙ v)ᗮ) :
    𝓕 (parallelXRayProj v f) ξ = 𝓕 f (ξ : E) := by
  rw [Real.fourier_eq]
  simpa only [Submodule.coe_inner] using fourier_parallelXRayProj_eq hf hv ξ

variable [CompleteSpace F]

/-- **Uniqueness of the `L¹` Fourier transform**: if `f : E → F` is integrable and `𝓕 f ξ = 0` for
every `ξ : E`, then `f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_integrable_of_fourier_eq_zero {f : E → F} (hf : Integrable f volume)
    (hF : ∀ ξ : E, 𝓕 f ξ = 0) :
    f =ᵐ[volume] 0 := by
  have hf1 : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf
  let u : Lp F 1 (volume : Measure E) := hf1.toLp f
  have hdist : 𝓕 (u : 𝓢'(E, F)) = ((0 : Lp F 1 (volume : Measure E)) : 𝓢'(E, F)) := by
    ext φ
    rw [Lp.fourier_toTemperedDistribution_apply u hf hf1.coeFn_toLp φ,
      Lp.toTemperedDistribution_zero, zero_apply]
    simp [hF]
  have hu0 : (u : E → F) =ᵐ[volume] 𝓕⁻ ((0 : Lp F 1 (volume : Measure E)) : E → F) :=
    Lp.ae_eq_fourierInv_of_fourier_eq hdist
  have hinv0 : 𝓕⁻ ((0 : Lp F 1 (volume : Measure E)) : E → F) = 0 := by
    ext x
    rw [(Real.fourierInv_congr_ae (Lp.coeFn_zero F 1 (volume : Measure E))) x, Real.fourierInv_eq]
    simp
  exact hf1.coeFn_toLp.symm.trans (hu0.trans (by rw [hinv0]))

/-- Function-equality variant of
`PaperLib.Geometry.Integral.GeodesicXRayTransform.ae_eq_zero_of_integrable_of_fourier_eq_zero`. -/
theorem ae_eq_zero_of_integrable_of_fourier_eq_zero' {f : E → F} (hf : Integrable f volume)
    (hF : 𝓕 f = 0) :
    f =ᵐ[volume] 0 :=
  ae_eq_zero_of_integrable_of_fourier_eq_zero hf (congrFun hF)

/-- **Parallel X-ray uniqueness on `L¹`**: in dimension `2 ≤ Module.finrank ℝ E`, if `f : E → F` is
integrable and `parallelXRayProj (v : E) f =ᵐ[volume] 0` for `Measure.toSphere volume`-almost every
unit vector `v`, then `f =ᵐ[volume] 0`. -/
theorem ae_eq_zero_of_parallelXRayProj_ae_eq_zero (hd : 2 ≤ Module.finrank ℝ E) {f : E → F}
    (hf : Integrable f volume)
    (hproj : ∀ᵐ v : Metric.sphere (0 : E) 1 ∂Measure.toSphere volume,
      parallelXRayProj (v : E) f =ᵐ[volume] 0) :
    f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integrable_of_fourier_eq_zero hf fun ξ ↦ ?_
  let g : Metric.sphere (0 : E) 1 → F := fun v ↦ 𝓕 f (orthogonalHyperplaneProj (v : E) ξ)
  have hg_cont : Continuous g :=
    hf.continuous_fourier.comp
      (continuous_orthogonalHyperplaneProj.comp (continuous_subtypeVal.prodMk continuous_const))
  have hg_ae : g =ᵐ[Measure.toSphere (volume : Measure E)] 0 := by
    filter_upwards [hproj] with v hv_ae
    have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    let η : (ℝ ∙ (v : E))ᗮ :=
      ⟨orthogonalHyperplaneProj (v : E) ξ, orthogonalHyperplaneProj_mem_orthogonal hv ξ⟩
    change 𝓕 f (η : E) = 0
    rw [← fourier_parallelXRayProj_eq hf hv η]
    refine integral_eq_zero_of_ae (hv_ae.mono fun y hy ↦ ?_)
    have hy0 : parallelXRayProj (v : E) f y = 0 := hy
    change Real.fourierChar (-⟪(y : E), (η : E)⟫_ℝ) • parallelXRayProj (v : E) f y = 0
    rw [hy0, smul_zero]
  have hg_eq : g = 0 := (hg_cont.ae_eq_iff_eq (Measure.toSphere volume) continuous_zero).mp hg_ae
  obtain ⟨v₀, hv₀, hξv₀⟩ := exists_unit_orthogonal_of_two_le_finrank hd ξ
  have hv₀_mem : v₀ ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hv₀
  have heval : g ⟨v₀, hv₀_mem⟩ = 0 := congrFun hg_eq ⟨v₀, hv₀_mem⟩
  have hproj_eq : orthogonalHyperplaneProj v₀ ξ = ξ :=
    orthogonalHyperplaneProj_eq_self_of_mem_orthogonal
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hξv₀)
  dsimp only [g] at heval
  rwa [hproj_eq] at heval

end FourierSlice

section RealUniqueness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Real-valued specialization of
`PaperLib.Geometry.Integral.GeodesicXRayTransform.ae_eq_zero_of_parallelXRayProj_ae_eq_zero`: in
dimension `2 ≤ Module.finrank ℝ E`, an integrable real-valued function whose parallel X-ray
projections vanish in `Measure.toSphere volume`-almost every unit direction vanishes almost
everywhere on `E`. -/
theorem ae_eq_zero_of_parallelXRayProj_ae_eq_zero_real (hd : 2 ≤ Module.finrank ℝ E) {f : E → ℝ}
    (hf : Integrable f volume)
    (hproj : ∀ᵐ v : Metric.sphere (0 : E) 1 ∂Measure.toSphere volume,
      parallelXRayProj (v : E) f =ᵐ[volume] 0) :
    f =ᵐ[volume] 0 := by
  let fC : E → ℂ := fun x ↦ (f x : ℂ)
  have hfC : Integrable fC volume := Complex.ofRealCLM.integrable_comp hf
  have hprojC : ∀ᵐ v : Metric.sphere (0 : E) 1 ∂Measure.toSphere volume,
      parallelXRayProj (v : E) fC =ᵐ[volume] 0 := by
    filter_upwards [hproj] with v hv_ae
    filter_upwards [hv_ae] with y hy
    have hlin : parallelXRayProj (v : E) fC y = Complex.ofReal (parallelXRayProj (v : E) f y) := by
      simp only [parallelXRayProj_apply, fC, integral_complex_ofReal]
    have hy0 : parallelXRayProj (v : E) f y = 0 := hy
    change parallelXRayProj (v : E) fC y = 0
    rw [hlin, hy0, Complex.ofReal_zero]
  filter_upwards [ae_eq_zero_of_parallelXRayProj_ae_eq_zero hd hfC hprojC] with x hx
  exact Complex.ofReal_eq_zero.mp hx

end RealUniqueness

/-! ### Non-Vacuity Witnesses on the Euclidean Plane -/

section EuclideanWitnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: the parallel X-ray projection of the indicator
function of the open unit disk along `EuclideanSpace.single 0 1` at the origin equals the diameter
`2`. -/
theorem parallelXRayProj_indicator_unitDisk_zero :
    parallelXRayProj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ ↦ (1 : ℝ)) 0 = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hmem_iff (t : ℝ) : t • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
      t ∈ Set.Ioo (-1 : ℝ) 1 := by
    simp [Metric.mem_ball, dist_zero_right, norm_smul, he₀, abs_lt]
  have hind : (fun t : ℝ ↦
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ ↦ (1 : ℝ)) (t • e₀)) =
      (Set.Ioo (-1 : ℝ) 1).indicator fun _ ↦ (1 : ℝ) := by
    ext t
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · have hmem : t • e₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := (hmem_iff t).mpr ht
      simp [ht, hmem]
    · have hmem : t • e₀ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := mt (hmem_iff t).mp ht
      simp [ht, hmem]
  rw [parallelXRayProj_apply]
  simp only [Submodule.coe_zero, zero_add]
  change ∫ t : ℝ,
    ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator fun _ ↦ (1 : ℝ)) (t • e₀) = 2
  rw [hind, integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo]
  norm_num

/-- Negative single-direction witness on `EuclideanSpace ℝ (Fin 2)`: there exists an integrable
function supported on the open unit disk that is nonzero on a set of positive measure inside
`Metric.ball 0 1`, yet has identically zero parallel X-ray projection along
`EuclideanSpace.single 0 1`. Thus vanishing of `parallelXRayProj v f` in one direction does not
imply `f =ᵐ[volume] 0`. -/
theorem exists_integrable_parallelXRayProj_eq_zero_and_not_ae_eq_zero :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      Integrable f volume ∧
      (∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ≠ 0) ∧
      parallelXRayProj (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) f = 0 ∧
      ¬ (f =ᵐ[volume] 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := B.indicator fun z ↦ ⟪z, e₀⟫_ℝ
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_closedBall 0 1
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact ((continuous_id.inner continuous_const).continuousOn.integrableOn_compact hK).mono_set
      Metric.ball_subset_closedBall
  have hodd (y : (ℝ ∙ e₀)ᗮ) (t : ℝ) : f ((y : EuclideanSpace ℝ (Fin 2)) + (-t) • e₀) =
      -f ((y : EuclideanSpace ℝ (Fin 2)) + t • e₀) := by
    have hnorm : ‖(y : EuclideanSpace ℝ (Fin 2)) + (-t) • e₀‖ =
        ‖(y : EuclideanSpace ℝ (Fin 2)) + t • e₀‖ := by
      have hsq : ‖(y : EuclideanSpace ℝ (Fin 2)) + (-t) • e₀‖ ^ 2 =
          ‖(y : EuclideanSpace ℝ (Fin 2)) + t • e₀‖ ^ 2 := by
        rw [TauCeti.norm_add_smul_sq e₀ he₀ y (-t), TauCeti.norm_add_smul_sq e₀ he₀ y t, neg_sq]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    have hmem : (y : EuclideanSpace ℝ (Fin 2)) + (-t) • e₀ ∈ B ↔
        (y : EuclideanSpace ℝ (Fin 2)) + t • e₀ ∈ B := by
      simp only [B, Metric.mem_ball, dist_zero_right, hnorm]
    have hy0 : ⟪(y : EuclideanSpace ℝ (Fin 2)), e₀⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
    by_cases htB : (y : EuclideanSpace ℝ (Fin 2)) + t • e₀ ∈ B
    · have hntB : (y : EuclideanSpace ℝ (Fin 2)) + (-t) • e₀ ∈ B := hmem.mpr htB
      dsimp only [f]
      rw [Set.indicator_of_mem hntB, Set.indicator_of_mem htB]
      simp [inner_add_left, inner_smul_left, hy0, he₀]
    · have hntB : (y : EuclideanSpace ℝ (Fin 2)) + (-t) • e₀ ∉ B := mt hmem.mp htB
      dsimp only [f]
      rw [Set.indicator_of_notMem hntB, Set.indicator_of_notMem htB, neg_zero]
  let x₀ : EuclideanSpace ℝ (Fin 2) := (2⁻¹ : ℝ) • e₀
  have hx₀B : x₀ ∈ B := by
    simp [B, x₀, Metric.mem_ball, dist_zero_right, norm_smul, he₀]
    norm_num
  have hx₀_inner : 0 < ⟪x₀, e₀⟫_ℝ := by
    simp [x₀, inner_smul_left, he₀]
  have hnot_ae : ¬ (f =ᵐ[volume] 0) := by
    intro hae
    let U : Set (EuclideanSpace ℝ (Fin 2)) := B ∩ {z | 0 < ⟪z, e₀⟫_ℝ}
    have hU_open : IsOpen U :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨x₀, hx₀B, hx₀_inner⟩
    have hU_zero : volume U = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae)
      have hz_pos : 0 < f z := by simpa [f, hz.1] using hz.2
      exact ne_of_gt hz_pos
    exact hU_pos.ne' hU_zero
  refine ⟨f, hf_int, ⟨x₀, hx₀B, ?_⟩, parallelXRayProj_eq_zero_of_antisymm e₀ hodd, hnot_ae⟩
  have hfx₀ : 0 < f x₀ := by simpa [f, hx₀B] using hx₀_inner
  exact ne_of_gt hfx₀

end EuclideanWitnesses

end PaperLib.Geometry.Integral.GeodesicXRayTransform
