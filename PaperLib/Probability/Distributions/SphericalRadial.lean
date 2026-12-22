module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Spherical-Radial Decomposition of Standard and Multivariate Gaussian Measures

Every standard Gaussian vector on a nontrivial finite-dimensional real inner product space `E` of
dimension `d ≥ 1` admits a spherical-radial decomposition `X = R • Θ`, where the direction
`Θ` is uniformly distributed on the unit sphere `Metric.sphere (0 : E) 1`
(`TauCeti.Probability.uniformSphereMeasure E`), the radius `R` follows the chi law
`TauCeti.Probability.chiMeasure d 1`, and `Θ` and `R` are independent. Pushing forward along an
arbitrary (possibly singular or rectangular) affine map `z ↦ μ + L z` (`L : Matrix κ ι ℝ`) gives
the exact spherical-radial formula for `ProbabilityTheory.multivariateGaussian μ (L * Lᵀ)`
without requiring invertibility or square shape of `L`.

## Main declarations

* `ProbabilityTheory.chiPDFReal_one_eq_div`, `ProbabilityTheory.chiPDFReal_one_finrank_pos`:
  explicit power-exponential formula and strict positivity of the unit-scale chi density on
  `(0, ∞)`.
* `ProbabilityTheory.integrable_chiMeasure_finrank_iff`,
  `ProbabilityTheory.integral_chiMeasure_finrank_eq_Ioi`: transfer of integrability and Bochner
  integrals against `chiMeasure (Module.finrank ℝ E) 1` to weighted Lebesgue integrals on `(0, ∞)`.
* `ProbabilityTheory.stdGaussian_eq_map_uniformSphere_chi`,
  `ProbabilityTheory.lintegral_stdGaussian_eq_uniformSphere_chi`,
  `ProbabilityTheory.integrable_stdGaussian_iff_uniformSphere_chi`,
  `ProbabilityTheory.integral_stdGaussian_eq_uniformSphere_chi`,
  `ProbabilityTheory.measureReal_stdGaussian_eq_uniformSphere_chi`,
  `ProbabilityTheory.measureReal_stdGaussian_eq_uniformSphere_chi_indicator`:
  measure, `lintegral`, integrability, Bochner integral, and event-probability spherical-radial
  decompositions for `stdGaussian E`.
* `ProbabilityTheory.multivariateGaussian_mul_transpose_eq_map_stdGaussian`,
  `ProbabilityTheory.multivariateGaussian_mul_transpose_eq_map_uniformSphere_chi`,
  `ProbabilityTheory.lintegral_multivariateGaussian_mul_transpose_eq`,
  `ProbabilityTheory.integrable_multivariateGaussian_mul_transpose_iff`,
  `ProbabilityTheory.integral_multivariateGaussian_mul_transpose_eq`,
  `ProbabilityTheory.measureReal_multivariateGaussian_mul_transpose_eq`,
  `ProbabilityTheory.measureReal_multivariateGaussian_mul_transpose_eq_indicator`:
  spherical-radial factorizations and event-probability formulas for
  `multivariateGaussian μ (L * Lᵀ)` with arbitrary rectangular or singular `L : Matrix κ ι ℝ`.
* `ProbabilityTheory.chiPDFReal_one_one_eq_two_mul_gaussianPDFReal`: half-normal density
  identification in dimension one.
* `ProbabilityTheory.sphericalRadial_fin_two_witness`,
  `ProbabilityTheory.sphericalRadial_fin_zero_sharpness`: positive witness on
  `EuclideanSpace ℝ (Fin 2)` (singular `L`) and dimension-zero sharpness witness on `Fin 0`.

## References

* Gonzalo Contador, Pedro Pérez-Aros, Emilio Vilches, *Differentiability and Approximation of
  Probability Functions under Gaussian Mixture Models*, arXiv:2411.02721 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Real Set
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace ProbabilityTheory

/-! ### 1. Unit-Scale Chi Density and Radial Integration -/

section ChiRadial

/-- For positive degree `k` and positive radius `r`, the unit-scale chi density equals
`(2 ^ (k / 2 - 1) * Γ(k / 2))⁻¹ * r ^ (k - 1) * exp (-r ^ 2 / 2)`. -/
theorem chiPDFReal_one_eq_div {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    TauCeti.Probability.chiPDFReal k 1 r =
      1 / ((2 : ℝ) ^ (k / 2 - 1) * Real.Gamma (k / 2)) * r ^ (k - 1) * Real.exp (-r ^ 2 / 2) := by
  rw [TauCeti.Probability.chiPDFReal_of_pos hk one_pos hr, div_one, div_one,
    show (1 : ℝ) - k / 2 = -(k / 2 - 1) by ring, Real.rpow_neg two_pos.le]
  have h2 : (2 : ℝ) ^ (k / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hG : Real.Gamma (k / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hk)).ne'
  field_simp

/-- On a nontrivial finite-dimensional real inner product space `E`, the unit-scale chi density
of degree `Module.finrank ℝ E` is strictly positive on `(0, ∞)`. -/
theorem chiPDFReal_one_finrank_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {r : ℝ} (hr : 0 < r) :
    0 < TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r :=
  (TauCeti.Probability.chiPDFReal_pos_iff (Nat.cast_pos.mpr Module.finrank_pos) one_pos).mpr hr

/-- A function `g : ℝ → F` is integrable with respect to `chiMeasure (Module.finrank ℝ E) 1` on a
nontrivial finite-dimensional real inner product space `E` if and only if
`r ↦ chiPDFReal (Module.finrank ℝ E) 1 r • g r` is integrable on `(0, ∞)` with respect to
Lebesgue measure. -/
theorem integrable_chiMeasure_finrank_iff {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} :
    Integrable g (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1) ↔
      IntegrableOn (fun r ↦ TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r • g r)
        (Ioi (0 : ℝ)) := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [TauCeti.Probability.chiMeasure_eq_withDensity hd]
  have hpdf : TauCeti.Probability.chiPDF (↑(Module.finrank ℝ E)) 1 =
      fun r ↦ ENNReal.ofReal (TauCeti.Probability.chiPDFReal (↑(Module.finrank ℝ E)) 1 r) :=
    funext (TauCeti.Probability.chiPDF_eq_ofReal _ 1)
  rw [hpdf]
  rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (TauCeti.Probability.measurable_chiPDFReal _ 1).aemeasurable
    (Filter.Eventually.of_forall (TauCeti.Probability.chiPDFReal_nonneg _ 1))]
  have hind : (fun r : ℝ ↦ TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r • g r) =
      (Ioi (0 : ℝ)).indicator
        (fun r ↦ TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r • g r) := by
    ext r
    by_cases hr : 0 < r
    · simp [hr]
    · simp [hr, TauCeti.Probability.chiPDFReal_of_nonpos (not_lt.mp hr)]
  rw [← integrable_indicator_iff measurableSet_Ioi, ← hind]

/-- Integration against `chiMeasure (Module.finrank ℝ E) 1` equals Lebesgue integration on
`(0, ∞)` weighted by `chiPDFReal (Module.finrank ℝ E) 1`. -/
theorem integral_chiMeasure_finrank_eq_Ioi {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ r, g r ∂TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1 =
      ∫ r in Ioi (0 : ℝ), TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r • g r := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  rw [TauCeti.Probability.chiMeasure_eq_withDensity hd]
  have hpdf : TauCeti.Probability.chiPDF (↑(Module.finrank ℝ E)) 1 =
      fun r ↦ ENNReal.ofReal (TauCeti.Probability.chiPDFReal (↑(Module.finrank ℝ E)) 1 r) :=
    funext (TauCeti.Probability.chiPDF_eq_ofReal _ 1)
  rw [hpdf]
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal
    (TauCeti.Probability.measurable_chiPDFReal _ 1).aemeasurable
    (Filter.Eventually.of_forall (TauCeti.Probability.chiPDFReal_nonneg _ 1)) g]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr ↦ ?_).symm
  have hrle : r ≤ 0 := not_lt.mp hr
  rw [TauCeti.Probability.chiPDFReal_of_nonpos hrle, zero_smul]

end ChiRadial

/-! ### 2. Spherical-Radial Decomposition of Standard Gaussian Measures -/

section StdGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma exists_mem_unitSphere : Nonempty (sphere (0 : E) 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  exact ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩⟩

/-- **Spherical-radial decomposition of the standard Gaussian measure.** On a nontrivial
finite-dimensional real inner product space `E`, `stdGaussian E` is the pushforward under
`(v, r) ↦ r • (v : E)` of the product measure `uniformSphereMeasure E × chiMeasure (finrank ℝ E) 1`.
-/
theorem stdGaussian_eq_map_uniformSphere_chi :
    stdGaussian E =
      ((TauCeti.Probability.uniformSphereMeasure E).prod
        (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)).map
          (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) := by
  obtain ⟨e⟩ := exists_mem_unitSphere (E := E)
  rw [← TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e,
    Measure.map_map (by fun_prop)
      ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm)]
  have hcomp :
      (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) ∘
          (fun x : E ↦ (TauCeti.sphereDirection e x, ‖x‖)) = id := by
    ext x
    exact TauCeti.norm_smul_sphereDirection e x
  rw [hcomp, Measure.map_id]

/-- Extended nonnegative integration (`lintegral`) against `stdGaussian E` in spherical-radial
coordinates. -/
theorem lintegral_stdGaussian_eq_uniformSphere_chi {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂stdGaussian E =
      ∫⁻ v : sphere (0 : E) 1,
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r) *
            f (r • (v : E)))
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have := TauCeti.Probability.isProbabilityMeasure_chiMeasure hd.le one_pos
  have hmap : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) := by fun_prop
  have hcomp_meas :
      AEMeasurable (fun p : sphere (0 : E) 1 × ℝ ↦ f (p.2 • (p.1 : E)))
        ((TauCeti.Probability.uniformSphereMeasure E).prod
          (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) :=
    (hf.comp hmap).aemeasurable
  rw [stdGaussian_eq_map_uniformSphere_chi, lintegral_map hf hmap]
  rw [lintegral_prod _ hcomp_meas]
  refine lintegral_congr fun v ↦ ?_
  have hgv : AEMeasurable (fun r : ℝ ↦ f (r • (v : E))) volume :=
    (hf.comp (measurable_id.smul measurable_const)).aemeasurable
  have hwd : ∫⁻ y : ℝ, f ((v, y).2 • ((v, y).1 : E))
      ∂volume.withDensity (TauCeti.Probability.chiPDF (↑(Module.finrank ℝ E)) 1) =
      ∫⁻ r : ℝ,
        TauCeti.Probability.chiPDF (↑(Module.finrank ℝ E)) 1 r * f (r • (v : E)) :=
    lintegral_withDensity_eq_lintegral_mul₀
      (TauCeti.Probability.measurable_chiPDF _ 1).aemeasurable hgv
  rw [TauCeti.Probability.chiMeasure_eq_withDensity hd, hwd]
  have hf_eq :
      (fun r ↦ TauCeti.Probability.chiPDF (↑(Module.finrank ℝ E)) 1 r * f (r • (v : E))) =
        (Ioi (0 : ℝ)).indicator
          (fun r ↦ ENNReal.ofReal (TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r) *
            f (r • (v : E))) := by
    ext r
    rw [TauCeti.Probability.chiPDF_eq_ofReal]
    by_cases hr : 0 < r
    · simp [hr]
    · simp [hr, TauCeti.Probability.chiPDFReal_of_nonpos (not_lt.mp hr)]
  rw [hf_eq, lintegral_indicator measurableSet_Ioi]

/-- A function is integrable with respect to `stdGaussian E` if and only if its pullback
`(v, r) ↦ f (r • (v : E))` is integrable with respect to
`uniformSphereMeasure E × chiMeasure (finrank ℝ E) 1`. -/
theorem integrable_stdGaussian_iff_uniformSphere_chi {F : Type*} [NormedAddCommGroup F]
    {f : E → F} (hf : AEStronglyMeasurable f (stdGaussian E)) :
    Integrable f (stdGaussian E) ↔
      Integrable (fun p : sphere (0 : E) 1 × ℝ ↦ f (p.2 • (p.1 : E)))
        ((TauCeti.Probability.uniformSphereMeasure E).prod
          (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) := by
  have hmap : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) := by fun_prop
  have hcomp :
      Integrable f (((TauCeti.Probability.uniformSphereMeasure E).prod
          (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)).map
            (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E))) ↔
        Integrable (f ∘ fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E))
          ((TauCeti.Probability.uniformSphereMeasure E).prod
            (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) :=
    integrable_map_measure (stdGaussian_eq_map_uniformSphere_chi (E := E) ▸ hf) hmap.aemeasurable
  simpa [stdGaussian_eq_map_uniformSphere_chi (E := E), Function.comp_def] using hcomp

/-- Bochner integration against `stdGaussian E` in spherical-radial coordinates:
`∫ x, f x ∂stdGaussian E = ∫ v ∈ S, (∫ r > 0, χ_d(r) • f (r • v) ∂dr) ∂u(v)`. -/
theorem integral_stdGaussian_eq_uniformSphere_chi {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} (hf : Integrable f (stdGaussian E)) :
    ∫ x, f x ∂stdGaussian E =
      ∫ v : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ),
          TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r • f (r • (v : E)))
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hd : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  have := TauCeti.Probability.isProbabilityMeasure_chiMeasure hd one_pos
  have hmap : Measurable (fun p : sphere (0 : E) 1 × ℝ ↦ p.2 • (p.1 : E)) := by fun_prop
  have hf_prod :
      Integrable (fun p : sphere (0 : E) 1 × ℝ ↦ f (p.2 • (p.1 : E)))
        ((TauCeti.Probability.uniformSphereMeasure E).prod
          (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) :=
    (integrable_stdGaussian_iff_uniformSphere_chi hf.aestronglyMeasurable).mp hf
  have hint :
      ∫ x, f x ∂stdGaussian E =
        ∫ p : sphere (0 : E) 1 × ℝ, f (p.2 • (p.1 : E))
          ∂((TauCeti.Probability.uniformSphereMeasure E).prod
            (TauCeti.Probability.chiMeasure (Module.finrank ℝ E) 1)) := by
    nth_rw 1 [stdGaussian_eq_map_uniformSphere_chi]
    exact integral_map hmap.aemeasurable
      (stdGaussian_eq_map_uniformSphere_chi (E := E) ▸ hf.aestronglyMeasurable)
  rw [hint, integral_prod _ hf_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  exact integral_chiMeasure_finrank_eq_Ioi fun r ↦ f (r • (v : E))

/-- Probability of a measurable event `s ⊆ E` under `stdGaussian E` in indicator-integral form. -/
theorem measureReal_stdGaussian_eq_uniformSphere_chi_indicator {s : Set E}
    (hs : MeasurableSet s) :
    (stdGaussian E).real s =
      ∫ v : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ),
          TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r *
            s.indicator (fun _ ↦ (1 : ℝ)) (r • (v : E)))
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hint : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) (stdGaussian E) :=
    (integrable_indicator_iff hs).mpr integrableOn_const
  have hsrd := integral_stdGaussian_eq_uniformSphere_chi hint
  rw [← integral_indicator_one hs]
  simpa only [Pi.one_def, smul_eq_mul] using hsrd

/-- Probability of a measurable event `s ⊆ E` under `stdGaussian E` as the spherical integral of
the radial chi integral over `{r > 0 | r • v ∈ s}`. -/
theorem measureReal_stdGaussian_eq_uniformSphere_chi {s : Set E} (hs : MeasurableSet s) :
    (stdGaussian E).real s =
      ∫ v : sphere (0 : E) 1,
        (∫ r in Ioi (0 : ℝ) ∩ {r : ℝ | r • (v : E) ∈ s},
          TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [measureReal_stdGaussian_eq_uniformSphere_chi_indicator hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hpre : MeasurableSet {r : ℝ | r • (v : E) ∈ s} :=
    ((continuous_id.smul continuous_const).measurable hs)
  have hfun :
      (fun r : ℝ ↦
          TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1 r *
            s.indicator (fun _ ↦ (1 : ℝ)) (r • (v : E))) =
        {r : ℝ | r • (v : E) ∈ s}.indicator
          (TauCeti.Probability.chiPDFReal (Module.finrank ℝ E) 1) := by
    ext r
    by_cases hr : r • (v : E) ∈ s <;> simp [hr]
  rw [hfun, setIntegral_indicator hpre]

end StdGaussian

/-! ### 3. Multivariate Gaussian `multivariateGaussian μ (L * Lᵀ)` Spherical-Radial Form -/

section MultivariateGaussian

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- An arbitrary (possibly rectangular or singular) matrix factor `L : Matrix κ ι ℝ` represents
`multivariateGaussian μ (L * Lᵀ)` as the affine pushforward of `stdGaussian (EuclideanSpace ℝ ι)`
under `z ↦ μ + L.toEuclideanLin z`. -/
theorem multivariateGaussian_mul_transpose_eq_map_stdGaussian (μ : EuclideanSpace ℝ κ)
    (L : Matrix κ ι ℝ) :
    multivariateGaussian μ (L * Lᵀ) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ μ + L.toEuclideanLin z) := by
  have h := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one L μ
  simp only [multivariateGaussian_zero_one, map_zero, zero_add, Matrix.mul_one] at h
  rw [← h]
  congr 1
  ext z
  exact add_comm _ _

variable [Nonempty ι]

/-- **Spherical-radial decomposition of a factorized multivariate Gaussian law.** For any
mean `μ : EuclideanSpace ℝ κ` and factor matrix `L : Matrix κ ι ℝ` (`Nonempty ι`),
`multivariateGaussian μ (L * Lᵀ)` is the pushforward under `(v, r) ↦ μ + r • L.toEuclideanLin v`
of `uniformSphereMeasure (EuclideanSpace ℝ ι) × chiMeasure (Fintype.card ι) 1`. -/
theorem multivariateGaussian_mul_transpose_eq_map_uniformSphere_chi (μ : EuclideanSpace ℝ κ)
    (L : Matrix κ ι ℝ) :
    multivariateGaussian μ (L * Lᵀ) =
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
        (TauCeti.Probability.chiMeasure (Fintype.card ι) 1)).map
          (fun p : sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦
            μ + p.2 • L.toEuclideanLin (p.1 : EuclideanSpace ℝ ι)) := by
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  rw [multivariateGaussian_mul_transpose_eq_map_stdGaussian,
    stdGaussian_eq_map_uniformSphere_chi, finrank_euclideanSpace]
  have h1 :
      Measurable (fun z : EuclideanSpace ℝ ι ↦ μ + L.toEuclideanLin z) := by fun_prop
  have h2 :
      Measurable (fun p : sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦
        p.2 • (p.1 : EuclideanSpace ℝ ι)) := by fun_prop
  rw [Measure.map_map h1 h2]
  congr 1
  ext p
  simp only [Function.comp_apply, map_smul]

/-- Extended nonnegative integration (`lintegral`) against `multivariateGaussian μ (L * Lᵀ)` in
spherical-radial coordinates. -/
theorem lintegral_multivariateGaussian_mul_transpose_eq (μ : EuclideanSpace ℝ κ) (L : Matrix κ ι ℝ)
    {f : EuclideanSpace ℝ κ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂multivariateGaussian μ (L * Lᵀ) =
      ∫⁻ v : sphere (0 : EuclideanSpace ℝ ι) 1,
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (TauCeti.Probability.chiPDFReal (Fintype.card ι) 1 r) *
            f (μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  rw [multivariateGaussian_mul_transpose_eq_map_stdGaussian, lintegral_map hf (by fun_prop)]
  rw [lintegral_stdGaussian_eq_uniformSphere_chi (f := fun a ↦ f (μ + L.toEuclideanLin a))
    (hf.comp (by fun_prop)), finrank_euclideanSpace]
  refine lintegral_congr fun v ↦ lintegral_congr fun r ↦ ?_
  simp [map_smul]

/-- A function is integrable with respect to `multivariateGaussian μ (L * Lᵀ)` if and only if
its spherical-radial pullback `(v, r) ↦ f (μ + r • L.toEuclideanLin v)` is integrable with
respect to `uniformSphereMeasure (EuclideanSpace ℝ ι) × chiMeasure (Fintype.card ι) 1`. -/
theorem integrable_multivariateGaussian_mul_transpose_iff (μ : EuclideanSpace ℝ κ)
    (L : Matrix κ ι ℝ) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ κ → F}
    (hf : AEStronglyMeasurable f (multivariateGaussian μ (L * Lᵀ))) :
    Integrable f (multivariateGaussian μ (L * Lᵀ)) ↔
      Integrable (fun p : sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦
          f (μ + p.2 • L.toEuclideanLin (p.1 : EuclideanSpace ℝ ι)))
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
          (TauCeti.Probability.chiMeasure (Fintype.card ι) 1)) := by
  have hmap :
      Measurable (fun p : sphere (0 : EuclideanSpace ℝ ι) 1 × ℝ ↦
        μ + p.2 • L.toEuclideanLin (p.1 : EuclideanSpace ℝ ι)) := by fun_prop
  have hcomp :=
    integrable_map_measure
      (multivariateGaussian_mul_transpose_eq_map_uniformSphere_chi μ L ▸ hf) hmap.aemeasurable
  simpa [multivariateGaussian_mul_transpose_eq_map_uniformSphere_chi μ L,
    Function.comp_def] using hcomp

/-- Bochner integration against `multivariateGaussian μ (L * Lᵀ)` in spherical-radial
coordinates. -/
theorem integral_multivariateGaussian_mul_transpose_eq (μ : EuclideanSpace ℝ κ)
    (L : Matrix κ ι ℝ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ κ → F} (hf : Integrable f (multivariateGaussian μ (L * Lᵀ))) :
    ∫ x, f x ∂multivariateGaussian μ (L * Lᵀ) =
      ∫ v : sphere (0 : EuclideanSpace ℝ ι) 1,
        (∫ r in Ioi (0 : ℝ),
          TauCeti.Probability.chiPDFReal (Fintype.card ι) 1 r •
            f (μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  have haf : Measurable (fun z : EuclideanSpace ℝ ι ↦ μ + L.toEuclideanLin z) := by fun_prop
  have hf_std : Integrable (fun z : EuclideanSpace ℝ ι ↦ f (μ + L.toEuclideanLin z))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [multivariateGaussian_mul_transpose_eq_map_stdGaussian] at hf
    exact (integrable_map_measure hf.aestronglyMeasurable haf.aemeasurable).mp hf
  have h_eq :
      ∫ x, f x ∂multivariateGaussian μ (L * Lᵀ) =
        ∫ z, f (μ + L.toEuclideanLin z) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    nth_rw 1 [multivariateGaussian_mul_transpose_eq_map_stdGaussian]
    exact integral_map haf.aemeasurable
      (multivariateGaussian_mul_transpose_eq_map_stdGaussian μ L ▸ hf.aestronglyMeasurable)
  rw [h_eq, integral_stdGaussian_eq_uniformSphere_chi hf_std, finrank_euclideanSpace]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ setIntegral_congr_fun
    measurableSet_Ioi fun r _ ↦ ?_)
  simp [map_smul]

/-- Probability of a measurable event `s` under `multivariateGaussian μ (L * Lᵀ)` in
indicator-integral spherical-radial form. -/
theorem measureReal_multivariateGaussian_mul_transpose_eq_indicator (μ : EuclideanSpace ℝ κ)
    (L : Matrix κ ι ℝ) {s : Set (EuclideanSpace ℝ κ)} (hs : MeasurableSet s) :
    (multivariateGaussian μ (L * Lᵀ)).real s =
      ∫ v : sphere (0 : EuclideanSpace ℝ ι) 1,
        (∫ r in Ioi (0 : ℝ),
          TauCeti.Probability.chiPDFReal (Fintype.card ι) 1 r *
            s.indicator (fun _ ↦ (1 : ℝ)) (μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  have hint : Integrable (s.indicator (fun _ ↦ (1 : ℝ))) (multivariateGaussian μ (L * Lᵀ)) :=
    (integrable_indicator_iff hs).mpr integrableOn_const
  have hsrd := integral_multivariateGaussian_mul_transpose_eq μ L hint
  rw [← integral_indicator_one hs]
  simpa only [Pi.one_def, smul_eq_mul] using hsrd

/-- Probability of a measurable event `s` under `multivariateGaussian μ (L * Lᵀ)` as the
spherical integral of the radial chi integral over `{r > 0 | μ + r • L v ∈ s}`. -/
theorem measureReal_multivariateGaussian_mul_transpose_eq (μ : EuclideanSpace ℝ κ)
    (L : Matrix κ ι ℝ) {s : Set (EuclideanSpace ℝ κ)} (hs : MeasurableSet s) :
    (multivariateGaussian μ (L * Lᵀ)).real s =
      ∫ v : sphere (0 : EuclideanSpace ℝ ι) 1,
        (∫ r in Ioi (0 : ℝ) ∩ {r : ℝ | μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι) ∈ s},
          TauCeti.Probability.chiPDFReal (Fintype.card ι) 1 r)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  rw [measureReal_multivariateGaussian_mul_transpose_eq_indicator μ L hs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hm :
      Measurable (fun r : ℝ ↦ μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι)) := by fun_prop
  have hpre :
      MeasurableSet {r : ℝ | μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι) ∈ s} := hm hs
  have hfun :
      (fun r : ℝ ↦
          TauCeti.Probability.chiPDFReal (Fintype.card ι) 1 r *
            s.indicator (fun _ ↦ (1 : ℝ)) (μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι))) =
        {r : ℝ | μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι) ∈ s}.indicator
          (TauCeti.Probability.chiPDFReal (Fintype.card ι) 1) := by
    ext r
    by_cases hr : μ + r • L.toEuclideanLin (v : EuclideanSpace ℝ ι) ∈ s <;> simp [hr]
  rw [hfun, setIntegral_indicator hpre]

end MultivariateGaussian

/-! ### 4. Dimension-One Half-Normal Specialization and Witnesses -/

section Witnesses

/-- In dimension one on `(0, ∞)`, the unit-scale chi density equals twice the standard normal
density (the half-normal density). -/
theorem chiPDFReal_one_one_eq_two_mul_gaussianPDFReal {r : ℝ} (hr : 0 < r) :
    TauCeti.Probability.chiPDFReal 1 1 r = 2 * gaussianPDFReal 0 1 r := by
  rw [chiPDFReal_one_eq_div one_pos hr, gaussianPDFReal]
  norm_num [Real.Gamma_one_half_eq]
  rw [show ((2 : ℝ) ^ (-(1 / 2 : ℝ))) = (√2)⁻¹ by
    rw [Real.rpow_neg two_pos.le, Real.sqrt_eq_rpow]]
  rw [inv_inv]
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  calc (Real.sqrt Real.pi)⁻¹ * √2 * Real.exp (-r ^ 2 / 2)
      = (Real.sqrt Real.pi)⁻¹ * (√2 * √2 * (√2)⁻¹) * Real.exp (-r ^ 2 / 2) := by
          rw [mul_assoc √2 √2 (√2)⁻¹, mul_inv_cancel₀ hs2, mul_one]
    _ = 2 * ((Real.sqrt Real.pi)⁻¹ * (√2)⁻¹ * Real.exp (-r ^ 2 / 2)) := by
          rw [hsq2]; ring

/-- Active non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: both the standard identity covariance
`1` and the singular rank-one matrix `L * Lᵀ` with `L = diag(1, 0)` satisfy the spherical-radial
decomposition, with `∫ ‖x‖² ∂stdGaussian = 2` and singular Gaussian half-space probability formula.
-/
theorem sphericalRadial_fin_two_witness :
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
      (∫ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (∫ r in Ioi (0 : ℝ),
            TauCeti.Probability.chiPDFReal 2 1 r * ‖r • (v : EuclideanSpace ℝ (Fin 2))‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 2) ∧
        (multivariateGaussian 0 (L * Lᵀ)).real {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} =
          ∫ v : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (∫ r in Ioi (0 : ℝ) ∩
                {r : ℝ | 0 ≤ (r • L.toEuclideanLin (v : EuclideanSpace ℝ (Fin 2))) 0},
              TauCeti.Probability.chiPDFReal 2 1 r)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · have hmem : MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := IsGaussian.memLp_two_id
    have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hmem
    have h_srd := integral_stdGaussian_eq_uniformSphere_chi hint_sq
    simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, smul_eq_mul] at h_srd
    rw [← h_srd]
    have hmap : ∫ y : ℝ, y ∂((stdGaussian (EuclideanSpace ℝ (Fin 2))).map (fun x ↦ ‖x‖ ^ 2)) =
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) :=
      integral_map (by fun_prop) aestronglyMeasurable_id
    rw [← hmap, TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin,
      TauCeti.Probability.integral_id_chiSquaredMeasure (by norm_num)]
    norm_num
  · let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).measurableSet
    have hrew := measureReal_multivariateGaussian_mul_transpose_eq
      (0 : EuclideanSpace ℝ (Fin 2)) L hs
    simp only [Fintype.card_fin, Nat.cast_ofNat, zero_add, Set.mem_ofPred_eq] at hrew
    exact hrew

/-- Dimension-zero sharpness witness: on `EuclideanSpace ℝ (Fin 0)`, `stdGaussian` is a
probability measure (the Dirac mass at `0`), whereas the unit sphere is empty and
`uniformSphereMeasure` is the zero measure, so the spherical-radial integral vanishes identically.
-/
theorem sphericalRadial_fin_zero_sharpness :
    Subsingleton (EuclideanSpace ℝ (Fin 0)) ∧
      (stdGaussian (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 ∧
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 0)) = 0 ∧
      (∫ v : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1,
          (∫ r in Ioi (0 : ℝ),
            TauCeti.Probability.chiPDFReal 0 1 r *
              ‖r • (v : EuclideanSpace ℝ (Fin 0))‖ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 0))) = 0 := by
  have hsub : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
  have hzero : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 0)) = 0 :=
    Subsingleton.elim _ _
  refine ⟨hsub, measure_univ, hzero, ?_⟩
  rw [hzero, integral_zero_measure]

end Witnesses

end ProbabilityTheory
