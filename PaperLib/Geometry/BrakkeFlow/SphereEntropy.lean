module

public import PaperLib.Geometry.GeometricFlowsMinMax.VarifoldMonotonicity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Colding–Minicozzi Entropy, Stone's Sphere Entropy, and Generic Self-Shrinkers

This module formalizes the measure-theoretic and varifold-theoretic Gaussian `F`-functional in
`ℝ≥0∞`, Colding–Minicozzi entropy with its invariance and Euclidean product properties, Stone's
exact sphere entropy sequence and strict monotonicity, and the class of generic self-shrinkers
`S_n^{gen}` in `ℝ^{n+1}`:

1. **Measure and varifold entropy**: `measureGaussianArea`, `measureEntropy`, `gaussianAreaENNReal`,
   `coldingMinicozziEntropy`, bridge to `gaussianAreaFunctional`, invariance under translations,
   linear isometries, parabolic dilations, and Euclidean product stabilization
   (`measureEntropy_prod_volume`), and unit entropy of flat `k`-planes.
2. **Stone's sphere entropy**: `sphereEntropy` (`sphereEntropy 0 = 2`,
   `sphereEntropy 1 = √(2π / e)`, `sphereEntropy 2 = 4 / e`), sharp numerical bounds
   (`sphereEntropy 2 < 3/2 < sphereEntropy 1 < 2`, `√2 < sphereEntropy j` for `1 ≤ j`), and
   strict antitonicity (`strictAnti_sphereEntropy`).
3. **Generic self-shrinkers**: `standardShrinkerCylinder` and `IsGenericShrinkerSet`, closure
   under linear isometries, topological closedness, origin exclusion, and witnesses.

## Main declarations

- `MeasureTheory.measureGaussianArea`, `MeasureTheory.measureEntropy`,
  `MeasureTheory.gaussianAreaENNReal`, `MeasureTheory.coldingMinicozziEntropy`
- `MeasureTheory.measureEntropy_map_add`, `MeasureTheory.measureEntropy_map_linearIsometryEquiv`,
  `MeasureTheory.measureEntropy_smul_map_smul`, `MeasureTheory.measureEntropy_prod_volume`,
  `MeasureTheory.coldingMinicozziEntropy_flatPlaneVarifold`
- `MeasureTheory.sphereEntropy`, `MeasureTheory.sphereEntropy_one`,
  `MeasureTheory.sphereEntropy_two`, `MeasureTheory.strictAntiOn_sphereEntropy`,
  `MeasureTheory.strictAnti_sphereEntropy`, `MeasureTheory.sqrt_two_lt_sphereEntropy`
- `MeasureTheory.standardShrinkerCylinder`, `MeasureTheory.IsGenericShrinkerSet`,
  `MeasureTheory.IsGenericShrinkerSet.image_linearIsometryEquiv`,
  `MeasureTheory.IsGenericShrinkerSet.isClosed`, `MeasureTheory.zero_notMem_of_isGenericShrinkerSet`

## References

* Otis Chodosh, Christos Mantoulidis, Felix Schulze, *Mean curvature flow with generic
  low-entropy initial data II*, arXiv:2309.03856 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Metric Module Topology
open scoped InnerProductSpace ENNReal NNReal Nat

namespace MeasureTheory

/-! ### Measure-Level and Varifold-Level Gaussian `F`-Functional and Entropy -/

section MeasureGaussianAreaAndEntropy
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
/-- Measure-level Gaussian `k`-area functional `F^k_{x₀, σ}(μ)` in `ℝ≥0∞`. -/
noncomputable def measureGaussianArea (k : ℕ) (x₀ : E) (σ : ℝ) (μ : Measure E) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi * σ) ^ (-(k : ℝ) / 2)) *
    ∫⁻ x, ENNReal.ofReal (gaussianVarifoldWeight x₀ σ x) ∂μ

/-- Definitional unfolding of `MeasureTheory.measureGaussianArea`. -/
theorem measureGaussianArea_def (k : ℕ) (x₀ : E) (σ : ℝ) (μ : Measure E) :
    measureGaussianArea k x₀ σ μ =
      ENNReal.ofReal ((4 * Real.pi * σ) ^ (-(k : ℝ) / 2)) *
        ∫⁻ x, ENNReal.ofReal (gaussianVarifoldWeight x₀ σ x) ∂μ := rfl

/-- The Gaussian `k`-area functional of the zero measure is `0`. -/
@[simp, grind =] theorem measureGaussianArea_zero (k : ℕ) (x₀ : E) (σ : ℝ) :
    measureGaussianArea k x₀ σ (0 : Measure E) = 0 := by simp [measureGaussianArea_def]

/-- Additivity of `measureGaussianArea` in the measure argument. -/
@[simp, grind =] theorem measureGaussianArea_add (k : ℕ) (x₀ : E) (σ : ℝ) (μ ν : Measure E) :
    measureGaussianArea k x₀ σ (μ + ν) =
      measureGaussianArea k x₀ σ μ + measureGaussianArea k x₀ σ ν := by
  simp only [measureGaussianArea_def, lintegral_add_measure, mul_add]

/-- Positive homogeneity of `measureGaussianArea` under `ℝ≥0∞` scalar multiplication. -/
@[simp, grind =] theorem measureGaussianArea_smul (k : ℕ) (x₀ : E) (σ : ℝ) (c : ℝ≥0∞)
    (μ : Measure E) :
    measureGaussianArea k x₀ σ (c • μ) = c * measureGaussianArea k x₀ σ μ := by
  simp only [measureGaussianArea_def, lintegral_smul_measure]; ring

/-- Monotonicity of `measureGaussianArea` in the measure `μ`. -/
theorem measureGaussianArea_mono {k : ℕ} {x₀ : E} {σ : ℝ} {μ ν : Measure E} (hμν : μ ≤ ν) :
    measureGaussianArea k x₀ σ μ ≤ measureGaussianArea k x₀ σ ν := by
  rw [measureGaussianArea_def, measureGaussianArea_def]; gcongr

/-- Measure-level Colding–Minicozzi `k`-entropy `λ_k(μ) = sup_{x₀ ∈ E, σ > 0} F^k_{x₀, σ}(μ)`. -/
noncomputable def measureEntropy (k : ℕ) (μ : Measure E) : ℝ≥0∞ :=
  ⨆ (x₀ : E) (σ : ℝ) (_ : 0 < σ), measureGaussianArea k x₀ σ μ

/-- Definitional unfolding of `MeasureTheory.measureEntropy`. -/
theorem measureEntropy_def (k : ℕ) (μ : Measure E) :
    measureEntropy k μ = ⨆ (x₀ : E) (σ : ℝ) (_ : 0 < σ), measureGaussianArea k x₀ σ μ := rfl

/-- For `0 < σ`, `measureGaussianArea k x₀ σ μ` is bounded above by `measureEntropy k μ`. -/
theorem measureGaussianArea_le_measureEntropy {k : ℕ} {x₀ : E} {σ : ℝ} (hσ : 0 < σ)
    (μ : Measure E) : measureGaussianArea k x₀ σ μ ≤ measureEntropy k μ :=
  le_iSup₂_of_le x₀ σ (le_iSup (fun _ : 0 < σ ↦ measureGaussianArea k x₀ σ μ) hσ)

/-- The Colding–Minicozzi `k`-entropy of the zero measure is `0`. -/
@[simp, grind =] theorem measureEntropy_zero (k : ℕ) :
    measureEntropy k (0 : Measure E) = 0 := by simp [measureEntropy_def]

/-- Positive homogeneity of `measureEntropy` under `ℝ≥0∞` scalar multiplication. -/
@[simp, grind =] theorem measureEntropy_smul (k : ℕ) (c : ℝ≥0∞) (μ : Measure E) :
    measureEntropy k (c • μ) = c * measureEntropy k μ := by
  simp only [measureEntropy_def, measureGaussianArea_smul]
  rw [ENNReal.mul_iSup]; congr 1; ext x₀; rw [ENNReal.mul_iSup]; congr 1; ext σ
  rw [ENNReal.mul_iSup]

/-- Monotonicity of `measureEntropy` in the measure `μ`. -/
theorem measureEntropy_mono {k : ℕ} {μ ν : Measure E} (hμν : μ ≤ ν) :
    measureEntropy k μ ≤ measureEntropy k ν :=
  iSup_mono fun _ ↦ iSup_mono fun _ ↦ iSup_mono fun _ ↦ measureGaussianArea_mono hμν

/-- Subadditivity of `measureEntropy` under measure addition. -/
theorem measureEntropy_add_le (k : ℕ) (μ ν : Measure E) :
    measureEntropy k (μ + ν) ≤ measureEntropy k μ + measureEntropy k ν := by
  refine iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ ?_
  rw [measureGaussianArea_add]
  exact add_le_add (measureGaussianArea_le_measureEntropy hσ μ)
    (measureGaussianArea_le_measureEntropy hσ ν)

end MeasureGaussianAreaAndEntropy

section VarifoldGaussianAreaAndEntropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]
/-- Varifold Gaussian `k`-area functional `F^k_{x₀, σ}(V)` in `ℝ≥0∞`. -/
noncomputable def gaussianAreaENNReal (k : ℕ) (x₀ : E) (σ : ℝ)
    (V : Measure (E × (E →L[ℝ] E))) : ℝ≥0∞ :=
  measureGaussianArea k x₀ σ (varifoldWeight k V)

/-- Colding–Minicozzi entropy `λ_k(V) = λ_k(‖V‖)` of a `k`-varifold `V` in `ℝ≥0∞`. -/
noncomputable def coldingMinicozziEntropy (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) : ℝ≥0∞ :=
  measureEntropy k (varifoldWeight k V)

/-- Definitional unfolding of `MeasureTheory.gaussianAreaENNReal`. -/
theorem gaussianAreaENNReal_def (k : ℕ) (x₀ : E) (σ : ℝ) (V : Measure (E × (E →L[ℝ] E))) :
    gaussianAreaENNReal k x₀ σ V = measureGaussianArea k x₀ σ (varifoldWeight k V) := rfl

/-- Definitional unfolding of `MeasureTheory.coldingMinicozziEntropy`. -/
theorem coldingMinicozziEntropy_def (k : ℕ) (V : Measure (E × (E →L[ℝ] E))) :
    coldingMinicozziEntropy k V = measureEntropy k (varifoldWeight k V) := rfl

/-- The varifold Gaussian `k`-area functional of the zero varifold is `0`. -/
@[simp, grind =] theorem gaussianAreaENNReal_zero (k : ℕ) (x₀ : E) (σ : ℝ) :
    gaussianAreaENNReal k x₀ σ (0 : Measure (E × (E →L[ℝ] E))) = 0 := by
  simp [gaussianAreaENNReal_def]

/-- Additivity of `gaussianAreaENNReal` in the varifold argument. -/
@[simp, grind =] theorem gaussianAreaENNReal_add (k : ℕ) (x₀ : E) (σ : ℝ)
    (V₁ V₂ : Measure (E × (E →L[ℝ] E))) :
    gaussianAreaENNReal k x₀ σ (V₁ + V₂) =
      gaussianAreaENNReal k x₀ σ V₁ + gaussianAreaENNReal k x₀ σ V₂ := by
  simp [gaussianAreaENNReal_def]

/-- Positive homogeneity of `gaussianAreaENNReal` under `ℝ≥0` scalar multiplication. -/
@[simp, grind =] theorem gaussianAreaENNReal_smul (k : ℕ) (x₀ : E) (σ : ℝ) (c : ℝ≥0)
    (V : Measure (E × (E →L[ℝ] E))) :
    gaussianAreaENNReal k x₀ σ (c • V) = (c : ℝ≥0∞) * gaussianAreaENNReal k x₀ σ V := by
  rw [gaussianAreaENNReal_def, varifoldWeight_smul, ENNReal.smul_def, measureGaussianArea_smul,
    gaussianAreaENNReal_def]

private lemma varifoldWeight_mono {k : ℕ} {V₁ V₂ : Measure (E × (E →L[ℝ] E))} (hV : V₁ ≤ V₂) :
    varifoldWeight k V₁ ≤ varifoldWeight k V₂ :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [varifoldWeight_apply _ hs, varifoldWeight_apply _ hs]; exact hV _

/-- Monotonicity of `gaussianAreaENNReal` in the varifold `V`. -/
theorem gaussianAreaENNReal_mono {k : ℕ} {x₀ : E} {σ : ℝ} {V₁ V₂ : Measure (E × (E →L[ℝ] E))}
    (hV : V₁ ≤ V₂) : gaussianAreaENNReal k x₀ σ V₁ ≤ gaussianAreaENNReal k x₀ σ V₂ :=
  measureGaussianArea_mono (varifoldWeight_mono hV)

/-- For `0 < σ`, `gaussianAreaENNReal k x₀ σ V ≤ coldingMinicozziEntropy k V`. -/
theorem gaussianAreaENNReal_le_coldingMinicozziEntropy {k : ℕ} {x₀ : E} {σ : ℝ} (hσ : 0 < σ)
    (V : Measure (E × (E →L[ℝ] E))) :
    gaussianAreaENNReal k x₀ σ V ≤ coldingMinicozziEntropy k V :=
  measureGaussianArea_le_measureEntropy hσ (varifoldWeight k V)

/-- The Colding–Minicozzi `k`-entropy of the zero varifold is `0`. -/
@[simp, grind =] theorem coldingMinicozziEntropy_zero (k : ℕ) :
    coldingMinicozziEntropy k (0 : Measure (E × (E →L[ℝ] E))) = 0 := by
  simp [coldingMinicozziEntropy_def]

/-- Positive homogeneity of `coldingMinicozziEntropy` under `ℝ≥0` scalar multiplication. -/
@[simp, grind =] theorem coldingMinicozziEntropy_smul (k : ℕ) (c : ℝ≥0)
    (V : Measure (E × (E →L[ℝ] E))) :
    coldingMinicozziEntropy k (c • V) = (c : ℝ≥0∞) * coldingMinicozziEntropy k V := by
  rw [coldingMinicozziEntropy_def, varifoldWeight_smul, ENNReal.smul_def, measureEntropy_smul,
    coldingMinicozziEntropy_def]

/-- Monotonicity of `coldingMinicozziEntropy` in the varifold `V`. -/
theorem coldingMinicozziEntropy_mono {k : ℕ} {V₁ V₂ : Measure (E × (E →L[ℝ] E))} (hV : V₁ ≤ V₂) :
    coldingMinicozziEntropy k V₁ ≤ coldingMinicozziEntropy k V₂ :=
  measureEntropy_mono (varifoldWeight_mono hV)

/-- Bridge between `gaussianAreaENNReal` and `ENNReal.ofReal (gaussianAreaFunctional ...)`
under `0 < σ` and integrability of `gaussianVarifoldWeight x₀ σ` against `varifoldWeight k V`. -/
theorem gaussianAreaENNReal_eq_ofReal_gaussianAreaFunctional {k : ℕ} {x₀ : E} {σ : ℝ}
    (hσ : 0 < σ) {V : Measure (E × (E →L[ℝ] E))}
    (hint : Integrable (gaussianVarifoldWeight x₀ σ) (varifoldWeight k V)) :
    gaussianAreaENNReal k x₀ σ V = ENNReal.ofReal (gaussianAreaFunctional k x₀ σ V) := by
  rw [gaussianAreaENNReal_def, measureGaussianArea_def, gaussianAreaFunctional_def,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ gaussianVarifoldWeight_nonneg _ _ _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]

end VarifoldGaussianAreaAndEntropy

section MeasureEntropyInvariance
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
/-- Translation identity for `measureGaussianArea`. -/
theorem measureGaussianArea_map_add (k : ℕ) (x₀ z₀ : E) (σ : ℝ) (μ : Measure E) :
    measureGaussianArea k x₀ σ (μ.map (· + z₀)) = measureGaussianArea k (x₀ - z₀) σ μ := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (gaussianVarifoldWeight x₀ σ x) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianVarifoldWeight x₀ σ).measurable
  rw [measureGaussianArea_def, measureGaussianArea_def,
    lintegral_map hm (by fun_prop : Measurable fun x : E ↦ x + z₀)]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  simp only [gaussianVarifoldWeight_apply, show x + z₀ - x₀ = x - (x₀ - z₀) by abel]

/-- Translation invariance of `measureEntropy`. -/
theorem measureEntropy_map_add (k : ℕ) (z₀ : E) (μ : Measure E) :
    measureEntropy k (μ.map (· + z₀)) = measureEntropy k μ := by
  refine le_antisymm (iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
    rw [measureGaussianArea_map_add]; exact measureGaussianArea_le_measureEntropy hσ μ)
    (iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
      simpa using (measureGaussianArea_map_add k (x₀ + z₀) z₀ σ μ).symm.trans_le
        (measureGaussianArea_le_measureEntropy hσ (μ.map (· + z₀))))

section LinearIsometryAndDilation
variable [NormedSpace ℝ E]
/-- Linear isometry transformation of `measureGaussianArea`. -/
theorem measureGaussianArea_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] (k : ℕ) (O : E ≃ₗᵢ[ℝ] F) (y₀ : F)
    (σ : ℝ) (μ : Measure E) :
    measureGaussianArea k y₀ σ (μ.map O) = measureGaussianArea k (O.symm y₀) σ μ := by
  have hm : Measurable fun x ↦ ENNReal.ofReal (gaussianVarifoldWeight y₀ σ x) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianVarifoldWeight y₀ σ).measurable
  rw [measureGaussianArea_def, measureGaussianArea_def, lintegral_map hm O.continuous.measurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have hnorm : ‖O x - y₀‖ = ‖x - O.symm y₀‖ := by
    nth_rw 1 [← O.apply_symm_apply y₀]; rw [← map_sub, O.norm_map]
  simp only [gaussianVarifoldWeight_apply, hnorm]

/-- Linear isometry invariance of `measureEntropy`. -/
theorem measureEntropy_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] (k : ℕ) (O : E ≃ₗᵢ[ℝ] F)
    (μ : Measure E) :
    measureEntropy k (μ.map O) = measureEntropy k μ := by
  refine le_antisymm (iSup_le fun y₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
    rw [measureGaussianArea_map_linearIsometryEquiv]
    exact measureGaussianArea_le_measureEntropy hσ μ)
    (iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
      simpa using (measureGaussianArea_map_linearIsometryEquiv k O (O x₀) σ μ).symm.trans_le
        (measureGaussianArea_le_measureEntropy hσ (μ.map O)))

/-- Parabolic scaling law for `measureGaussianArea` (`0 < c`, `0 < σ`). -/
theorem measureGaussianArea_smul_map_smul (k : ℕ) {c : ℝ} (hc : 0 < c) (x₀ : E) {σ : ℝ}
    (hσ : 0 < σ) (μ : Measure E) :
    measureGaussianArea k x₀ σ (ENNReal.ofReal (c ^ k) • μ.map (c • ·)) =
      measureGaussianArea k (c⁻¹ • x₀) (σ / c ^ 2) μ := by
  have hpref : (4 * Real.pi * σ) ^ (-(k : ℝ) / 2) * c ^ k =
      (4 * Real.pi * (σ / c ^ 2)) ^ (-(k : ℝ) / 2) := by
    have hc2 : (c ^ 2) ^ (-(k : ℝ) / 2) = (c ^ k)⁻¹ := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le,
        show ((2 : ℕ) : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by push_cast; ring,
        Real.rpow_neg hc.le, Real.rpow_natCast]
    rw [show 4 * Real.pi * (σ / c ^ 2) = (4 * Real.pi * σ) / c ^ 2 by ring,
      Real.div_rpow (by positivity) (by positivity), hc2, div_inv_eq_mul]
  have hwt (x : E) : gaussianVarifoldWeight x₀ σ (c • x) =
      gaussianVarifoldWeight (c⁻¹ • x₀) (σ / c ^ 2) x := by
    have hnorm : ‖c • x - x₀‖ ^ 2 = c ^ 2 * ‖x - c⁻¹ • x₀‖ ^ 2 := by
      rw [show c • x - x₀ = c • (x - c⁻¹ • x₀) by rw [smul_sub, smul_inv_smul₀ hc.ne'],
        norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
    rw [gaussianVarifoldWeight_apply, gaussianVarifoldWeight_apply, hnorm]
    congr 1; field_simp [hc.ne', hσ.ne']
  have hm : Measurable fun x ↦ ENNReal.ofReal (gaussianVarifoldWeight x₀ σ x) :=
    ENNReal.measurable_ofReal.comp (continuous_gaussianVarifoldWeight x₀ σ).measurable
  rw [measureGaussianArea_smul, measureGaussianArea_def, measureGaussianArea_def,
    lintegral_map hm (continuous_const_smul c).measurable,
    ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hc.le k), mul_comm (c ^ k), hpref]
  congr 1
  exact lintegral_congr fun x ↦ by simp only [hwt]

/-- Parabolic dilation invariance of `measureEntropy` (`0 < c`). -/
theorem measureEntropy_smul_map_smul (k : ℕ) {c : ℝ} (hc : 0 < c) (μ : Measure E) :
    measureEntropy k (ENNReal.ofReal (c ^ k) • μ.map (c • ·)) = measureEntropy k μ := by
  refine le_antisymm (iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
    rw [measureGaussianArea_smul_map_smul k hc x₀ hσ μ]
    exact measureGaussianArea_le_measureEntropy (div_pos hσ (pow_pos hc 2)) μ)
    (iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
      have hσc : 0 < σ * c ^ 2 := mul_pos hσ (pow_pos hc 2)
      have heq := (measureGaussianArea_smul_map_smul k hc (c • x₀) hσc μ).symm
      rw [inv_smul_smul₀ hc.ne', mul_div_cancel_right₀ _ (pow_ne_zero 2 hc.ne')] at heq
      exact heq.trans_le (measureGaussianArea_le_measureEntropy hσc _))

end LinearIsometryAndDilation
/-- Product formula for `measureGaussianArea` under taking a product with Lebesgue volume on
`EuclideanSpace ℝ (Fin ℓ)` (`0 < σ`). -/
theorem measureGaussianArea_prod_volume (k ℓ : ℕ)
    (z₀ : WithLp 2 (E × EuclideanSpace ℝ (Fin ℓ))) {σ : ℝ} (hσ : 0 < σ) (μ : Measure E) :
    measureGaussianArea (k + ℓ) z₀ σ
        ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin ℓ)))).map (WithLp.equiv 2 _).symm) =
      measureGaussianArea k z₀.fst σ μ := by
  let F := EuclideanSpace ℝ (Fin ℓ)
  have hgauss_eq :
      ∫ y : F, gaussianVarifoldWeight z₀.snd σ y = (4 * Real.pi * σ) ^ ((ℓ : ℝ) / 2) := by
    have h0 : ∫ y : F, Real.exp (-(4 * σ)⁻¹ * ‖y‖ ^ 2) = (4 * Real.pi * σ) ^ ((ℓ : ℝ) / 2) := by
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity : 0 < (4 * σ)⁻¹),
        finrank_euclideanSpace_fin]
      congr 1; field_simp [hσ.ne']
    rw [← h0,
      ← integral_sub_right_eq_self (fun y : F ↦ Real.exp (-(4 * σ)⁻¹ * ‖y‖ ^ 2)) z₀.snd]
    congr 1 with y
    rw [gaussianVarifoldWeight_apply]; congr 1; ring
  have hint_gauss : Integrable (gaussianVarifoldWeight z₀.snd σ) (volume : Measure F) := by
    by_contra hnot
    have h0 := integral_undef hnot
    rw [hgauss_eq] at h0
    exact (Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * σ) _).ne' h0
  have hlint_gauss : ∫⁻ y : F, ENNReal.ofReal (gaussianVarifoldWeight z₀.snd σ y) ∂volume =
      ENNReal.ofReal ((4 * Real.pi * σ) ^ ((ℓ : ℝ) / 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_gauss
      (Eventually.of_forall fun _ ↦ gaussianVarifoldWeight_nonneg _ _ _), hgauss_eq]
  have hpt (p : E × F) :
      ENNReal.ofReal (gaussianVarifoldWeight z₀ σ (WithLp.toLp 2 p)) =
        ENNReal.ofReal (gaussianVarifoldWeight z₀.fst σ p.1) *
          ENNReal.ofReal (gaussianVarifoldWeight z₀.snd σ p.2) := by
    have hnorm : ‖WithLp.toLp 2 p - z₀‖ ^ 2 = ‖p.1 - z₀.fst‖ ^ 2 + ‖p.2 - z₀.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 p - z₀)
    rw [gaussianVarifoldWeight_apply, gaussianVarifoldWeight_apply, gaussianVarifoldWeight_apply,
      hnorm, show -(‖p.1 - z₀.fst‖ ^ 2 + ‖p.2 - z₀.snd‖ ^ 2) / (4 * σ) =
        -‖p.1 - z₀.fst‖ ^ 2 / (4 * σ) + -‖p.2 - z₀.snd‖ ^ 2 / (4 * σ) by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hm1 : Measurable fun x : E ↦
      ENNReal.ofReal (gaussianVarifoldWeight z₀.fst σ x) := by fun_prop
  have hm2 : Measurable fun y : F ↦
      ENNReal.ofReal (gaussianVarifoldWeight z₀.snd σ y) := by fun_prop
  have hm_z : Measurable fun z : WithLp 2 (E × F) ↦
      ENNReal.ofReal (gaussianVarifoldWeight z₀ σ z) := by fun_prop
  have hpref : (4 * Real.pi * σ) ^ (-((k + ℓ : ℕ) : ℝ) / 2) *
      (4 * Real.pi * σ) ^ ((ℓ : ℝ) / 2) = (4 * Real.pi * σ) ^ (-(k : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi * σ)]; congr 1; push_cast; ring
  rw [measureGaussianArea_def, measureGaussianArea_def, WithLp.equiv_symm_apply,
    lintegral_map hm_z (WithLp.measurable_toLp 2 (E × F))]
  simp_rw [hpt]
  rw [lintegral_prod _ (by fun_prop : AEMeasurable (fun p : E × F ↦
    ENNReal.ofReal (gaussianVarifoldWeight z₀.fst σ p.1) *
      ENNReal.ofReal (gaussianVarifoldWeight z₀.snd σ p.2)) (μ.prod volume))]
  simp_rw [lintegral_const_mul _ hm2]
  rw [lintegral_mul_const _ hm1, hlint_gauss, mul_comm (∫⁻ x, _ ∂μ), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _), hpref]

/-- Euclidean product stabilization of Colding–Minicozzi measure entropy:
taking a product with Lebesgue volume on `EuclideanSpace ℝ (Fin ℓ)` leaves `measureEntropy`
invariant when shifting dimension `k ↦ k + ℓ`. -/
theorem measureEntropy_prod_volume (k ℓ : ℕ) (μ : Measure E) :
    measureEntropy (k + ℓ)
        ((μ.prod (volume : Measure (EuclideanSpace ℝ (Fin ℓ)))).map (WithLp.equiv 2 _).symm) =
      measureEntropy k μ := by
  let μp := (μ.prod (volume : Measure (EuclideanSpace ℝ (Fin ℓ)))).map (WithLp.equiv 2 _).symm
  refine le_antisymm (iSup_le fun z₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
    rw [measureGaussianArea_prod_volume k ℓ z₀ hσ μ]
    exact measureGaussianArea_le_measureEntropy hσ μ)
    (iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ by
      let z₀ : WithLp 2 (E × EuclideanSpace ℝ (Fin ℓ)) := (WithLp.equiv 2 _).symm (x₀, 0)
      exact (measureGaussianArea_prod_volume k ℓ z₀ hσ μ).symm.trans_le
        (measureGaussianArea_le_measureEntropy hσ μp))

end MeasureEntropyInvariance

section FlatPlaneEntropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma integrable_gaussianVarifoldWeight_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) (x₀ : E) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussianVarifoldWeight x₀ σ) (varifoldWeight k (flatPlaneVarifold k W)) := by
  by_contra hnot
  have h0 : gaussianAreaFunctional k x₀ σ (flatPlaneVarifold k W) = 0 := by
    rw [gaussianAreaFunctional_def, integral_undef hnot, mul_zero]
  rw [gaussianAreaFunctional_flatPlaneVarifold W hW x₀ hσ] at h0
  exact (Real.exp_pos _).ne' h0

/-- Every flat `k`-plane varifold has Colding–Minicozzi `k`-entropy equal to `1`. -/
theorem coldingMinicozziEntropy_flatPlaneVarifold {k : ℕ} (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W = k) :
    coldingMinicozziEntropy k (flatPlaneVarifold k W) = 1 := by
  refine le_antisymm (by
    rw [coldingMinicozziEntropy_def, measureEntropy_def]
    refine iSup_le fun x₀ ↦ iSup_le fun σ ↦ iSup_le fun hσ ↦ ?_
    have hint := integrable_gaussianVarifoldWeight_flatPlaneVarifold W hW x₀ hσ
    rw [← gaussianAreaENNReal_def, gaussianAreaENNReal_eq_ofReal_gaussianAreaFunctional hσ hint]
    exact ENNReal.ofReal_le_one.mpr (gaussianAreaFunctional_flatPlaneVarifold_le_one W hW x₀ hσ))
    (by
      have hint0 := integrable_gaussianVarifoldWeight_flatPlaneVarifold W hW 0 one_pos
      have h1 : (1 : ℝ≥0∞) = gaussianAreaENNReal k 0 1 (flatPlaneVarifold k W) := by
        rw [gaussianAreaENNReal_eq_ofReal_gaussianAreaFunctional one_pos hint0,
          (gaussianAreaFunctional_flatPlaneVarifold_eq_one_iff W hW 0 one_pos).mpr W.zero_mem,
          ENNReal.ofReal_one]
      exact h1 ▸ gaussianAreaENNReal_le_coldingMinicozziEntropy one_pos _)

end FlatPlaneEntropy

/-! ### Stone's Sphere Entropy Formula and Strict Monotonicity -/

section StoneSphereEntropy
/-- Stone's exact Colding–Minicozzi entropy `Λ_j = λ_j(S^j(√(2j)))` of the unit-shrinker
`j`-sphere (`sphereEntropy 0 = 2`, and for `j ≥ 1`, `2 √π / Γ((j+1)/2) * (j / (2e))^(j/2)`). -/
noncomputable def sphereEntropy (j : ℕ) : ℝ :=
  if j = 0 then 2
  else 2 * Real.sqrt Real.pi / Real.Gamma (((j : ℝ) + 1) / 2) *
    ((j : ℝ) / (2 * Real.exp 1)) ^ ((j : ℝ) / 2)

/-- Definitional unfolding of `MeasureTheory.sphereEntropy`. -/
theorem sphereEntropy_def (j : ℕ) :
    sphereEntropy j =
      if j = 0 then 2
      else 2 * Real.sqrt Real.pi / Real.Gamma (((j : ℝ) + 1) / 2) *
        ((j : ℝ) / (2 * Real.exp 1)) ^ ((j : ℝ) / 2) := rfl

/-- In dimension `j = 0`, `sphereEntropy 0 = 2`. -/
@[simp, grind =] theorem sphereEntropy_zero : sphereEntropy 0 = 2 := by simp [sphereEntropy_def]

/-- Positivity `0 < sphereEntropy j` for every `j : ℕ`. -/
theorem sphereEntropy_pos (j : ℕ) : 0 < sphereEntropy j := by
  rw [sphereEntropy_def]; split_ifs with hj
  · positivity
  · have : (0 : ℝ) < j := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
    have : 0 < Real.Gamma (((j : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity

/-- Exact entropy of the circle `S^1`: `sphereEntropy 1 = √(2π / e)`. -/
theorem sphereEntropy_one : sphereEntropy 1 = Real.sqrt (2 * Real.pi / Real.exp 1) := by
  rw [sphereEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero)]
  norm_num only [Nat.cast_one]
  rw [Real.Gamma_one, div_one, ← Real.sqrt_eq_rpow,
    show 2 * Real.sqrt Real.pi * Real.sqrt (1 / (2 * Real.exp 1)) =
      Real.sqrt (2 ^ 2 * Real.pi * (1 / (2 * Real.exp 1))) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]]
  congr 1; ring

/-- Exact entropy of the 2-sphere `S^2`: `sphereEntropy 2 = 4 / e`. -/
theorem sphereEntropy_two : sphereEntropy 2 = 4 / Real.exp 1 := by
  rw [sphereEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by norm_num))]
  norm_num only [Nat.cast_ofNat]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    Real.rpow_one]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]
  ring

/-- `sphereEntropy 1 < 2`. -/
theorem sphereEntropy_one_lt_two : sphereEntropy 1 < 2 := by
  rw [sphereEntropy_one, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (Real.exp_pos 1)]
  nlinarith [Real.pi_lt_d2, Real.exp_one_gt_d9]

/-- `(3 : ℝ) / 2 < sphereEntropy 1`. -/
theorem three_halves_lt_sphereEntropy_one : (3 : ℝ) / 2 < sphereEntropy 1 := by
  rw [sphereEntropy_one, Real.lt_sqrt (by norm_num), lt_div_iff₀ (Real.exp_pos 1)]
  nlinarith [Real.pi_gt_d2, Real.exp_one_lt_d9]

/-- `sphereEntropy 2 < 3 / 2`. -/
theorem sphereEntropy_two_lt_three_halves : sphereEntropy 2 < (3 : ℝ) / 2 := by
  rw [sphereEntropy_two, div_lt_iff₀ (Real.exp_pos 1)]
  nlinarith [Real.exp_one_gt_d9]

private lemma stirlingSeq_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Stirling.stirlingSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact Stirling.stirlingSeq'_pos m

private lemma tendsto_log_stirlingSeq_sub (n : ℕ) :
    Tendsto (fun N : ℕ ↦
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)))
      atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
  tendsto_const_nhds.sub
    ((Real.continuousAt_log (Real.sqrt_ne_zero'.mpr Real.pi_pos)).tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
        ((tendsto_add_atTop_nat n).congr fun _ ↦ add_comm _ _)))

private lemma tendsto_inv_add_div_atTop {a b : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ a * ((k + N : ℕ) : ℝ) + b) atTop atTop :=
  ((tendsto_const_mul_atTop_of_pos ha).mpr ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    ((tendsto_add_atTop_nat k).congr fun _ ↦ add_comm _ _))).atTop_add tendsto_const_nhds

private lemma log_stirlingSeq_sdiff_lower {k : ℕ} (hk : 1 ≤ k) :
    1 / (12 * (k : ℝ) + 1) - 1 / (12 * ((k + 1 : ℕ) : ℝ) + 1) <
      Real.log (Stirling.stirlingSeq k) - Real.log (Stirling.stirlingSeq (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m
  have h0 : 1 / (3 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
      Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) := by
    have hle := sum_le_hasSum {0} (fun _ _ ↦ by positivity) hsum
    rw [Finset.sum_singleton, zero_add, pow_one] at hle
    exact le_trans (le_of_eq (by field_simp; ring)) hle
  have hgap : 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 2 : ℕ) : ℝ) + 1) <
      1 / (3 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (0 : ℝ) < 12 * ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < 12 * ((m + 2 : ℕ) : ℝ) + 1 := by positivity
    have h3 : (0 : ℝ) < 3 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    rw [div_sub_div _ _ h1.ne' h2.ne', div_lt_div_iff₀ (mul_pos h1 h2) h3]
    push_cast; nlinarith
  exact lt_of_lt_of_le hgap h0

private lemma stirlingSeq_ratio_gt {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) < Real.log (Stirling.stirlingSeq n / Real.sqrt Real.pi) := by
  have h1 := log_stirlingSeq_sdiff_lower hn
  have htail (N : ℕ) :
      1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((n + 1 + N : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq (n + 1)) - Real.log (Stirling.stirlingSeq (n + 1 + N)) := by
    have hsum := Finset.sum_le_sum (s := Finset.range N)
      (f := fun j ↦ 1 / (12 * ((n + 1 + j : ℕ) : ℝ) + 1) -
        1 / (12 * ((n + 1 + (j + 1) : ℕ) : ℝ) + 1))
      (g := fun j ↦ Real.log (Stirling.stirlingSeq (n + 1 + j)) -
        Real.log (Stirling.stirlingSeq (n + 1 + (j + 1))))
      fun j (_ : j ∈ Finset.range N) ↦ by
        rw [show n + 1 + (j + 1) = (n + 1 + j) + 1 by omega]
        exact (log_stirlingSeq_sdiff_lower (by omega : 1 ≤ n + 1 + j)).le
    rw [Finset.sum_range_sub' (fun j ↦ 1 / (12 * ((n + 1 + j : ℕ) : ℝ) + 1)) N,
      Finset.sum_range_sub' (fun j ↦ Real.log (Stirling.stirlingSeq (n + 1 + j))) N] at hsum
    simpa using hsum
  have hlim_lhs : Tendsto (fun N : ℕ ↦
      1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((n + 1 + N : ℕ) : ℝ) + 1)) atTop
      (𝓝 (1 / (12 * ((n + 1 : ℕ) : ℝ) + 1))) := by
    nth_rw 2 [← sub_zero (1 / (12 * ((n + 1 : ℕ) : ℝ) + 1))]
    exact tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_inv_add_div_atTop (by norm_num) (n + 1)))
  have htail_lim := le_of_tendsto_of_tendsto hlim_lhs (tendsto_log_stirlingSeq_sub (n + 1))
    (Eventually.of_forall htail)
  rw [Real.log_div (stirlingSeq_pos_of_pos hn).ne' (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  linarith

private lemma stirlingSeq_ratio_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n / Real.sqrt Real.pi) ≤ 1 / (12 * (n : ℝ)) := by
  have hbound (N : ℕ) :
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + N : ℕ) : ℝ)) := by
    let f : ℕ → ℝ := fun j ↦ Real.log (Stirling.stirlingSeq (n + j))
    let g : ℕ → ℝ := fun j ↦ 1 / (12 * ((n + j : ℕ) : ℝ))
    have hstep (j : ℕ) : f j - f (j + 1) ≤ g j - g (j + 1) := by
      refine (Stirling.log_stirlingSeq_sdiff_le (n + j)).trans ?_
      have hp1 : (0 : ℝ) < (n + j : ℕ) := Nat.cast_pos.mpr (by omega)
      have hp2 : (0 : ℝ) < (n + j + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      simp only [g, Nat.cast_add]; rw [div_sub_div _ _ (by positivity) (by positivity)]
      exact le_of_eq (by field_simp [hp1.ne', hp2.ne']; ring)
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hstep j
    rw [Finset.sum_range_sub' f N, Finset.sum_range_sub' g N] at hsum
    simpa [f, g] using hsum
  have hlim_rhs : Tendsto (fun N : ℕ ↦
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n + N : ℕ) : ℝ))) atTop (𝓝 (1 / (12 * (n : ℝ)))) := by
    nth_rw 2 [← sub_zero (1 / (12 * (n : ℝ)))]
    exact tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (by simpa using tendsto_inv_add_div_atTop (a := (12 : ℝ)) (b := 0) (by norm_num) n))
  rw [Real.log_div (stirlingSeq_pos_of_pos hn).ne' (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
  exact le_of_tendsto_of_tendsto (tendsto_log_stirlingSeq_sub n) hlim_rhs
    (Eventually.of_forall hbound)

private lemma log_sphereEntropy_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Real.log (sphereEntropy (2 * m)) =
      Real.log (Real.sqrt 2) + Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) -
        Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h2m_ne : 2 * (k + 1) ≠ 0 := by omega
  have hGamma : Real.Gamma ((((2 * (k + 1) : ℕ) : ℝ) + 1) / 2) =
      ((2 * (k + 1)) ! : ℝ) * Real.sqrt Real.pi / (4 ^ (k + 1) * ((k + 1)! : ℝ)) := by
    rw [show (((2 * (k + 1) : ℕ) : ℝ) + 1) / 2 = ((k + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      Real.Gamma_nat_add_half (k + 1)]
    have hfac : (2 * (k + 1))! = 2 ^ (k + 1) * (k + 1)! * (2 * (k + 1) - 1)‼ := by
      have h1 := Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
      have h2 := Nat.doubleFactorial_two_mul (k + 1)
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at h1
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h1, h2]
    have hfacR : ((2 * (k + 1))! : ℝ) =
        2 ^ (k + 1) * ((k + 1)! : ℝ) * ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) := by exact_mod_cast hfac
    rw [hfacR, show (4 : ℝ) ^ (k + 1) = (2 ^ (k + 1)) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]]
    field_simp
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hst1 := stirlingSeq_pos_of_pos (by omega : 1 ≤ k + 1)
  have hst2 := stirlingSeq_pos_of_pos (by omega : 1 ≤ 2 * (k + 1))
  have hlog2m : Real.log (((2 * (k + 1) : ℕ) : ℝ) / Real.exp 1) =
      Real.log 2 + Real.log (((k + 1 : ℕ) : ℝ) / Real.exp 1) := by
    rw [show ((2 * (k + 1) : ℕ) : ℝ) / Real.exp 1 = 2 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) by
      push_cast; ring, Real.log_mul (by norm_num) (by positivity)]
  have hlog2_2m : Real.log (2 * ((2 * (k + 1) : ℕ) : ℝ)) =
      Real.log 2 + Real.log (2 * ((k + 1 : ℕ) : ℝ)) := by
    rw [show 2 * ((2 * (k + 1) : ℕ) : ℝ) = 2 * (2 * ((k + 1 : ℕ) : ℝ)) by push_cast; ring,
      Real.log_mul (by norm_num) (by positivity)]
  rw [sphereEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h2m_ne), hGamma,
    show (((2 * (k + 1) : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (((2 * (k + 1) : ℕ) : ℝ) / 2) =
      (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) by
      rw [show (((2 * (k + 1) : ℕ) : ℝ) / 2) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]; congr 1; push_cast; ring,
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hpi.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_div hst1.ne' hpi.ne', Real.log_div hst2.ne' hpi.ne',
    Stirling.log_stirlingSeq_formula (k + 1), Stirling.log_stirlingSeq_formula (2 * (k + 1)),
    hlog2m, hlog2_2m, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

private lemma log_sphereEntropy_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Real.log (sphereEntropy (2 * m - 1)) =
      Real.log (Real.sqrt 2) - Real.log (Stirling.stirlingSeq m / Real.sqrt Real.pi) + 1 / 2 -
        ((m : ℝ) - 1 / 2) * Real.log (1 + 1 / (2 * (m : ℝ) - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hj_ne : 2 * (k + 1) - 1 ≠ 0 := by omega
  have hj_eq : ((2 * (k + 1) - 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hGamma : Real.Gamma ((((2 * (k + 1) - 1 : ℕ) : ℝ) + 1) / 2) = (k ! : ℝ) := by
    rw [hj_eq, show (2 * ((k + 1 : ℕ) : ℝ) - 1 + 1) / 2 = (k : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial k]
  have hfac : (k ! : ℝ) = ((k + 1)! : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h2m1_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    linarith
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hst1 := stirlingSeq_pos_of_pos (by omega : 1 ≤ k + 1)
  have hdiv : (2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * Real.exp 1) =
      (1 + 1 / (2 * ((k + 1 : ℕ) : ℝ) - 1))⁻¹ * (((k + 1 : ℕ) : ℝ) / Real.exp 1) := by
    field_simp [h2m1_pos.ne', hm_pos.ne']; ring
  rw [sphereEntropy_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hj_ne), hGamma, hfac, hj_eq,
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hpi.ne',
    Real.log_div (by positivity) hm_pos.ne', Real.log_rpow (by positivity), hdiv,
    Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_div hst1.ne' hpi.ne',
    Stirling.log_stirlingSeq_formula (k + 1), Real.log_mul (by norm_num) hm_pos.ne',
    Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

private lemma hasDerivAt_log_one_add {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦ Real.log (1 + v)) (1 / (1 + u)) u := by
  simpa [Function.comp_def, one_div] using
    (Real.hasDerivAt_log (by linarith : (0 : ℝ) < 1 + u).ne').comp u ((hasDerivAt_id u).const_add 1)

private lemma nonneg_on_Ici_of_hasDerivAt {g g' : ℝ → ℝ} (hcont : ContinuousOn g (Ici 0))
    (hderiv : ∀ u > 0, HasDerivAt g (g' u) u) (hnonneg : ∀ u > 0, 0 ≤ g' u)
    (h0 : g 0 = 0) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (fun u hu ↦ (hderiv u (by rw [interior_Ici] at hu; exact hu)).hasDerivWithinAt)
      (fun u hu ↦ hnonneg u (by rw [interior_Ici] at hu; exact hu))
  simpa [h0] using hmono (mem_Ici.mpr le_rfl) ht ht

private lemma log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  have hg := nonneg_on_Ici_of_hasDerivAt
    (g := fun u ↦ u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u))
    (g' := fun u ↦ 1 - u + u ^ 2 - 1 / (1 + u))
    (ContinuousOn.sub (by fun_prop) (Real.continuousOn_log.comp
      (continuous_const.add continuous_id).continuousOn fun u hu ↦ by
        simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢; linarith))
    (fun u hu ↦ by
      have hd1 : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2 + v ^ 3 / 3) (1 - u + u ^ 2) u :=
        (((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 3 u).div_const 3)).congr_deriv (by ring)
      exact hd1.sub (hasDerivAt_log_one_add hu))
    (fun u hu ↦ by
      have hu1 : 0 < 1 + u := by linarith
      rw [show 1 - u + u ^ 2 - 1 / (1 + u) = u ^ 3 / (1 + u) by field_simp [hu1.ne']; ring]
      positivity)
    (by simp) ht
  linarith

private lemma quartic_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 ≤ Real.log (1 + t) := by
  have hg := nonneg_on_Ici_of_hasDerivAt
    (g := fun u ↦ Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4))
    (g' := fun u ↦ 1 / (1 + u) - (1 - u + u ^ 2 - u ^ 3))
    (ContinuousOn.sub (Real.continuousOn_log.comp
      (continuous_const.add continuous_id).continuousOn fun u hu ↦ by
        simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢; linarith)
      (by fun_prop))
    (fun u hu ↦ by
      have hd2 : HasDerivAt (fun v : ℝ ↦ v - v ^ 2 / 2 + v ^ 3 / 3 - v ^ 4 / 4)
          (1 - u + u ^ 2 - u ^ 3) u :=
        ((((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).add
          ((hasDerivAt_pow 3 u).div_const 3)).sub
          ((hasDerivAt_pow 4 u).div_const 4)).congr_deriv (by ring)
      exact (hasDerivAt_log_one_add hu).sub hd2)
    (fun u hu ↦ by
      have hu1 : 0 < 1 + u := by linarith
      rw [show 1 / (1 + u) - (1 - u + u ^ 2 - u ^ 3) = u ^ 4 / (1 + u) by
        field_simp [hu1.ne']; ring]
      positivity)
    (by simp) ht
  linarith

private lemma sphereEntropy_two_mul_lt_pred {m : ℕ} (hm : 1 ≤ m) :
    sphereEntropy (2 * m) < sphereEntropy (2 * m - 1) := by
  by_cases hm1 : m = 1
  · subst hm1
    exact sphereEntropy_two_lt_three_halves.trans three_halves_lt_sphereEntropy_one
  have hm2 : 2 ≤ m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  rw [← Real.log_lt_log_iff (sphereEntropy_pos _) (sphereEntropy_pos _),
    log_sphereEntropy_two_mul hm, log_sphereEntropy_two_mul_sub_one hm]
  have hs1 := stirlingSeq_ratio_le hm
  have hs2 : 1 / (24 * (m : ℝ) + 1) <
      Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) := by
    simpa [Nat.cast_mul, mul_assoc, show (12 : ℝ) * (2 * (m : ℝ)) = 24 * (m : ℝ) by ring] using
      stirlingSeq_ratio_gt (by omega : 1 ≤ 2 * m)
  set t : ℝ := 1 / (2 * (m : ℝ) - 1)
  have hcubic := log_one_add_le_cubic (show 0 ≤ t by positivity)
  have hrhs_bound :
      1 / 2 - ((m : ℝ) - 1 / 2) * (t - t ^ 2 / 2 + t ^ 3 / 3) ≤
        1 / 2 - ((m : ℝ) - 1 / 2) * Real.log (1 + t) := by
    have : (0 : ℝ) < (m : ℝ) - 1 / 2 := by linarith
    nlinarith
  have hpoly : 2 * (1 / (12 * (m : ℝ))) - 1 / (24 * (m : ℝ) + 1) <
      1 / 2 - ((m : ℝ) - 1 / 2) * (t - t ^ 2 / 2 + t ^ 3 / 3) := by
    have ht_eq : (m : ℝ) - 1 / 2 = 1 / (2 * t) := by dsimp only [t]; field_simp [h2m1_pos.ne']
    rw [ht_eq, show 1 / 2 - 1 / (2 * t) * (t - t ^ 2 / 2 + t ^ 3 / 3) =
      t / 4 - t ^ 2 / 6 by field_simp [show t ≠ 0 by positivity]; ring]
    have hdiff : (t / 4 - t ^ 2 / 6) - (2 * (1 / (12 * (m : ℝ))) - 1 / (24 * (m : ℝ) + 1)) =
        (22 * (m : ℝ) ^ 2 - 33 * (m : ℝ) - 2) /
          (12 * (m : ℝ) * (24 * (m : ℝ) + 1) * (2 * (m : ℝ) - 1) ^ 2) := by
      dsimp only [t]; field_simp [h2m1_pos.ne']; ring
    linarith [div_pos (show 0 < 22 * (m : ℝ) ^ 2 - 33 * (m : ℝ) - 2 by nlinarith)
      (show 0 < 12 * (m : ℝ) * (24 * (m : ℝ) + 1) * (2 * (m : ℝ) - 1) ^ 2 by positivity)]
  linarith

private lemma sphereEntropy_two_mul_add_one_lt {m : ℕ} (hm : 1 ≤ m) :
    sphereEntropy (2 * m + 1) < sphereEntropy (2 * m) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  rw [← Real.log_lt_log_iff (sphereEntropy_pos _) (sphereEntropy_pos _),
    log_sphereEntropy_two_mul hm, show 2 * m + 1 = 2 * (m + 1) - 1 by omega,
    log_sphereEntropy_two_mul_sub_one (by omega)]
  have hcast : ((m + 1 : ℕ) : ℝ) - 1 / 2 = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hcast2 : 2 * ((m + 1 : ℕ) : ℝ) - 1 = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hcast, hcast2]
  have hs_m := stirlingSeq_ratio_gt hm
  have hs_m1 : 1 / (12 * (m : ℝ) + 13) <
      Real.log (Stirling.stirlingSeq (m + 1) / Real.sqrt Real.pi) := by
    simpa [Nat.cast_add, Nat.cast_one, show (12 : ℝ) * ((m : ℝ) + 1) + 1 =
      12 * (m : ℝ) + 13 by ring] using stirlingSeq_ratio_gt (by omega : 1 ≤ m + 1)
  have hs_2m : Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) ≤
      1 / (24 * (m : ℝ)) := by
    simpa [Nat.cast_mul, mul_assoc, show (12 : ℝ) * (2 * (m : ℝ)) = 24 * (m : ℝ) by ring] using
      stirlingSeq_ratio_le (by omega : 1 ≤ 2 * m)
  set u : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hquartic := quartic_le_log_one_add (show 0 ≤ u by positivity)
  have hlhs_bound : 1 / 2 - ((m : ℝ) + 1 / 2) * Real.log (1 + u) ≤
      1 / 2 - ((m : ℝ) + 1 / 2) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) := by
    nlinarith
  have hpoly : 1 / 2 - ((m : ℝ) + 1 / 2) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) <
      1 / (12 * (m : ℝ) + 1) + 1 / (12 * (m : ℝ) + 13) - 1 / (24 * (m : ℝ)) := by
    have hu_eq : (m : ℝ) + 1 / 2 = 1 / (2 * u) := by dsimp only [u]; field_simp [h2m1_pos.ne']
    rw [hu_eq, show 1 / 2 - 1 / (2 * u) * (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4) =
      u / 4 - u ^ 2 / 6 + u ^ 3 / 8 by field_simp [show u ≠ 0 by positivity]; ring]
    let t : ℝ := (m : ℝ) - 1
    have ht0 : 0 ≤ t := sub_nonneg.mpr hmR
    have hdiff : (1 / (12 * (m : ℝ) + 1) + 1 / (12 * (m : ℝ) + 13) - 1 / (24 * (m : ℝ))) -
        (u / 4 - u ^ 2 / 6 + u ^ 3 / 8) =
        (1224 + 3617 * t + 3740 * t ^ 2 + 1552 * t ^ 3 + 192 * t ^ 4) /
          (24 * (m : ℝ) * (12 * (m : ℝ) + 1) * (12 * (m : ℝ) + 13) * (2 * (m : ℝ) + 1) ^ 3) := by
      dsimp only [t, u]; field_simp [h2m1_pos.ne']; ring
    linarith [div_pos
      (show 0 < 1224 + 3617 * t + 3740 * t ^ 2 + 1552 * t ^ 3 + 192 * t ^ 4 by positivity)
      (show 0 < 24 * (m : ℝ) * (12 * (m : ℝ) + 1) * (12 * (m : ℝ) + 13) *
        (2 * (m : ℝ) + 1) ^ 3 by positivity)]
  linarith

/-- Stone's step inequality: `sphereEntropy (j + 1) < sphereEntropy j` for every `1 ≤ j`. -/
theorem sphereEntropy_succ_lt {j : ℕ} (hj : 1 ≤ j) :
    sphereEntropy (j + 1) < sphereEntropy j := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 1 ≤ m := by omega
    simpa [two_mul] using sphereEntropy_two_mul_add_one_lt hm
  · have hm : 1 ≤ m + 1 := by omega
    simpa [show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using sphereEntropy_two_mul_lt_pred hm

/-- Stone's strict monotonicity of sphere entropy on `{j : ℕ | 1 ≤ j}`. -/
theorem strictAntiOn_sphereEntropy : StrictAntiOn sphereEntropy {j : ℕ | 1 ≤ j} := by
  intro a ha b hb hab
  have hle : ∀ d : ℕ, 1 ≤ a → sphereEntropy (a + d + 1) < sphereEntropy a := by
    intro d ha1
    induction d with
    | zero => simpa using sphereEntropy_succ_lt ha1
    | succ d ih => exact (sphereEntropy_succ_lt (by omega : 1 ≤ a + d + 1)).trans ih
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  exact hle d ha

/-- Stone's strict monotonicity of `sphereEntropy` on all `ℕ`. -/
theorem strictAnti_sphereEntropy : StrictAnti sphereEntropy := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  cases j with
  | zero => simpa using sphereEntropy_one_lt_two
  | succ k => exact sphereEntropy_succ_lt (by omega)

private lemma sqrt_two_lt_sphereEntropy_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Real.sqrt 2 < sphereEntropy (2 * m) := by
  rw [← Real.log_lt_log_iff (Real.sqrt_pos.mpr (by norm_num)) (sphereEntropy_pos _),
    log_sphereEntropy_two_mul hm]
  have hs1 := stirlingSeq_ratio_gt hm
  have hs2 : Real.log (Stirling.stirlingSeq (2 * m) / Real.sqrt Real.pi) ≤
      1 / (24 * (m : ℝ)) := by
    simpa [Nat.cast_mul, mul_assoc, show (12 : ℝ) * (2 * (m : ℝ)) = 24 * (m : ℝ) by ring] using
      stirlingSeq_ratio_le (by omega : 1 ≤ 2 * m)
  have hgap : (1 : ℝ) / (24 * (m : ℝ)) ≤ 1 / (12 * (m : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]
  linarith

/-- Strict lower bound `√2 < sphereEntropy j` for every `1 ≤ j`. -/
theorem sqrt_two_lt_sphereEntropy {j : ℕ} (hj : 1 ≤ j) : Real.sqrt 2 < sphereEntropy j := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa [two_mul] using sqrt_two_lt_sphereEntropy_two_mul (by omega : 1 ≤ m)
  · exact (sqrt_two_lt_sphereEntropy_two_mul (by omega : 1 ≤ m + 1)).trans
      (strictAnti_sphereEntropy (by omega : 2 * m + 1 < 2 * (m + 1)))

/-- Strict lower bound `1 < sphereEntropy j` for every `j : ℕ`. -/
theorem one_lt_sphereEntropy (j : ℕ) : 1 < sphereEntropy j := by
  cases j with
  | zero => simp
  | succ k =>
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    exact h1.trans (sqrt_two_lt_sphereEntropy (by omega))

end StoneSphereEntropy

/-! ### Generic Self-Shrinkers `S_n^{gen}` -/

section GenericShrinkers
/-- Standard self-shrinking cylinder `S^j(√(2j)) × ℝ^{n - j}` in
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def standardShrinkerCylinder (n j : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ∑ i : Fin (n + 1), (if i.val ≤ j then x i ^ 2 else 0) = 2 * (j : ℝ)}

/-- A subset `S ⊆ EuclideanSpace ℝ (Fin (n + 1))` belongs to the class `S_n^{gen}` of generic
self-shrinkers if it is isometric (via a linear isometry equivalence) to a standard cylinder
`standardShrinkerCylinder n j` for some `1 ≤ j ≤ n`. -/
def IsGenericShrinkerSet (n : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ (j : ℕ), 1 ≤ j ∧ j ≤ n ∧
    ∃ O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      S = O '' standardShrinkerCylinder n j

/-- Definitional unfolding of `MeasureTheory.standardShrinkerCylinder`. -/
theorem standardShrinkerCylinder_def (n j : ℕ) :
    standardShrinkerCylinder n j =
      {x : EuclideanSpace ℝ (Fin (n + 1)) |
        ∑ i : Fin (n + 1), (if i.val ≤ j then x i ^ 2 else 0) = 2 * (j : ℝ)} := rfl

/-- Membership criterion for `standardShrinkerCylinder n j`. -/
@[simp, grind =] theorem mem_standardShrinkerCylinder_iff (n j : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ standardShrinkerCylinder n j ↔
      ∑ i : Fin (n + 1), (if i.val ≤ j then x i ^ 2 else 0) = 2 * (j : ℝ) := Iff.rfl

/-- Every `standardShrinkerCylinder n j` is closed in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isClosed_standardShrinkerCylinder (n j : ℕ) :
    IsClosed (standardShrinkerCylinder n j) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      ∑ i : Fin (n + 1), (if i.val ≤ j then x i ^ 2 else 0) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∑ i : Fin (n + 1), (if i.val ≤ j then x i ^ 2 else 0)) =
        fun x ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j), x i ^ 2 from
      funext fun x ↦ by simp [Finset.sum_filter]]
    fun_prop
  exact isClosed_singleton.preimage hcont

/-- Characterization of `IsGenericShrinkerSet n S` via linear isometries of standard cylinders. -/
@[simp, grind =] theorem isGenericShrinkerSet_iff (n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IsGenericShrinkerSet n S ↔ ∃ (j : ℕ), 1 ≤ j ∧ j ≤ n ∧
      ∃ O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
        S = O '' standardShrinkerCylinder n j := Iff.rfl

/-- Every standard shrinker cylinder `standardShrinkerCylinder n j` with `1 ≤ j ≤ n` is a
generic self-shrinker set. -/
theorem isGenericShrinkerSet_standardShrinkerCylinder {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    IsGenericShrinkerSet n (standardShrinkerCylinder n j) :=
  ⟨j, hj1, hjn, LinearIsometryEquiv.refl ℝ _, by simp⟩

/-- Closure of `IsGenericShrinkerSet n` under linear isometry equivalences. -/
theorem IsGenericShrinkerSet.image_linearIsometryEquiv {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hS : IsGenericShrinkerSet n S)
    (O : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    IsGenericShrinkerSet n (O '' S) := by
  rcases hS with ⟨j, hj1, hjn, O', rfl⟩
  exact ⟨j, hj1, hjn, O'.trans O, by ext y; simp⟩

/-- Every generic self-shrinker set is topologically closed. -/
theorem IsGenericShrinkerSet.isClosed {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : IsGenericShrinkerSet n S) : IsClosed S := by
  rcases hS with ⟨j, _, _, O, rfl⟩
  exact O.toHomeomorph.isClosed_image.mpr (isClosed_standardShrinkerCylinder n j)

/-- The origin `0` does not lie on any generic self-shrinker set. -/
theorem zero_notMem_of_isGenericShrinkerSet {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : IsGenericShrinkerSet n S) : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∉ S := by
  rcases hS with ⟨j, hj1, _, O, rfl⟩
  rintro ⟨x, hx, hx0⟩
  have hx_zero : x = 0 := by simpa using congrArg O.symm hx0
  rw [hx_zero, mem_standardShrinkerCylinder_iff] at hx
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    ite_self, Finset.sum_const_zero] at hx
  linarith [show (0 : ℝ) < 2 * (j : ℝ) by positivity]

/-- Positive witness: `S^1(√2) × ℝ` in `ℝ^3` (`standardShrinkerCylinder 2 1`) is generic. -/
theorem isGenericShrinkerSet_cylinder_two_one :
    IsGenericShrinkerSet 2 (standardShrinkerCylinder 2 1) :=
  isGenericShrinkerSet_standardShrinkerCylinder (by norm_num) (by norm_num)

/-- Positive witness: `S^2(2)` in `ℝ^3` (`standardShrinkerCylinder 2 2`) is generic. -/
theorem isGenericShrinkerSet_cylinder_two_two :
    IsGenericShrinkerSet 2 (standardShrinkerCylinder 2 2) :=
  isGenericShrinkerSet_standardShrinkerCylinder (by norm_num) (by norm_num)

/-- Negative witness: any coordinate hyperplane `{x | x 0 = 0}` contains `0` and is therefore not
a generic self-shrinker set. -/
theorem not_isGenericShrinkerSet_hyperplane (n : ℕ) :
    ¬ IsGenericShrinkerSet n {x : EuclideanSpace ℝ (Fin (n + 1)) | x 0 = 0} := fun h ↦
  zero_notMem_of_isGenericShrinkerSet h (by simp)

end GenericShrinkers

end MeasureTheory

end
