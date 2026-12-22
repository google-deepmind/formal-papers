module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.VonMisesFisher.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Fisher–Bingham and Complex Bingham Distributions on Unit Spheres

This module develops the canonical probability theory for real Fisher–Bingham and Bingham
distributions on finite-dimensional Euclidean unit spheres, the polar spherical density of
positive-definite Gaussian squared norms, and complex Bingham normalizing constants on complex unit
spheres:

1. **Fisher–Bingham and Bingham distributions (`fisherBinghamConst`, `fisherBinghamMeasure`,
   `binghamConst`, `binghamMeasure`)**: exponential-quadratic tilts on
   `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`, normalizing constants against unnormalized surface
   Hausdorff measure `(volume : Measure (EuclideanSpace ℝ ι)).toSphere`, probability normalization,
   diagonal shift invariance, and linear isometry invariance.
2. **Polar density of positive-definite Gaussian squared norms (`gaussianNormSqPDFReal`,
   `multivariateGaussian_map_norm_sq_eq_withDensity`)**: for `A.PosDef` and `[Nonempty ι]`, the
   squared norm `‖Y‖ ^ 2` of `Y ~ N(m, (2⁻¹) • A⁻¹)` has continuous Lebesgue density on `(0, ∞)`
   proportional to `s ^ (d / 2 - 1) * fisherBinghamConst (s • A) ((2 * √s) • A m)`.
3. **Complex Bingham normalizing constants (`complexSphereSurfaceMeasure`, `complexBinghamConst`,
   `complexBinghamConst_diagonal_eq_real`)**: reduction of diagonal complex Bingham constants on
   `Metric.sphere (0 : EuclideanSpace ℂ ι) 1` to doubled-multiplicity real Bingham constants on
   `EuclideanSpace ℝ (ι × Fin 2)`.
4. **Nontrivial concrete witnesses**: positive `Fin 2` evaluation and shift check, `Fin 1` complex
   Bingham closed form `2 * π * exp (-θ)`, and `Fin 4` centered Bingham surface area `2 * π ^ 2`.

## Main declarations

* `ProbabilityTheory.fisherBinghamWeight`, `ProbabilityTheory.fisherBinghamConst`,
  `ProbabilityTheory.binghamConst`, `ProbabilityTheory.fisherBinghamMeasure`,
  `ProbabilityTheory.binghamMeasure`
* `ProbabilityTheory.fisherBinghamConst_add_smul_one`,
  `ProbabilityTheory.fisherBinghamMeasure_add_smul_one`,
  `ProbabilityTheory.fisherBinghamConst_linearIsometryEquiv`,
  `ProbabilityTheory.fisherBinghamConst_diagonal_equiv`
* `ProbabilityTheory.gaussianNormSqPDFReal`,
  `ProbabilityTheory.continuousOn_gaussianNormSqPDFReal_Ioi`,
  `ProbabilityTheory.multivariateGaussian_map_norm_sq_eq_withDensity`,
  `ProbabilityTheory.hasPDF_norm_sq_multivariateGaussian`
* `ProbabilityTheory.complexSphereSurfaceMeasure`, `ProbabilityTheory.complexBinghamConst`,
  `ProbabilityTheory.complexBinghamConst_diagonal_eq_real`
* `ProbabilityTheory.fisherBinghamConst_fin_two_pos`,
  `ProbabilityTheory.complexBinghamConst_fin_one_eq`, `ProbabilityTheory.binghamConst_fin_four_zero`

## References

* K. V. Mardia and P. E. Jupp, *Directional Statistics*, Wiley, 2000, Section 9.3.3.
* J. T. Kent, "The complex Bingham distribution and shape analysis", *J. Roy. Statist. Soc.
  Ser. B* 56 (1994), 285–299.
* A. Kume and A. T. A. Wood, "Saddlepoint approximations for the Bingham and Fisher–Bingham
  normalising constants", *Biometrika* 92 (2005), 465–476.
* Alfred Kume, Tomonari Sei, Andrew T. A. Wood, *A branch cut approach to the probability
  density and distribution functions of a linear combination of central and non-central
  Chi-square random variables*, arXiv:2305.07434 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Real Set
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder ComplexConjugate

namespace ProbabilityTheory

/-! ### 1. Fisher–Bingham and Bingham Normalizing Constants and Measures -/

section FisherBinghamCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  ext i
  simp

/-- Log-density exponent `-⟪x, A x⟫ + ⟪γ, x⟫` of the Fisher–Bingham distribution on
`EuclideanSpace ℝ ι`. -/
def fisherBinghamWeight (A : Matrix ι ι ℝ) (γ x : EuclideanSpace ℝ ι) : ℝ :=
  -⟪x, A.toEuclideanLin x⟫_ℝ + ⟪γ, x⟫_ℝ

theorem fisherBinghamWeight_def (A : Matrix ι ι ℝ) (γ x : EuclideanSpace ℝ ι) :
    fisherBinghamWeight A γ x = -⟪x, A.toEuclideanLin x⟫_ℝ + ⟪γ, x⟫_ℝ := by
  rw [fisherBinghamWeight]

@[continuity, fun_prop]
lemma continuous_fisherBinghamWeight (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) :
    Continuous (fisherBinghamWeight A γ) := by
  unfold fisherBinghamWeight
  fun_prop

/-- Normalizing constant of the Fisher–Bingham distribution with quadratic parameter matrix `A`
and linear tilt vector `γ` with respect to unnormalized surface Hausdorff measure
`(volume : Measure (EuclideanSpace ℝ ι)).toSphere`. -/
def fisherBinghamConst (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
    Real.exp (fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι))
    ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere

theorem fisherBinghamConst_def (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) :
    fisherBinghamConst A γ =
      ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
        Real.exp (fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι))
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
  rw [fisherBinghamConst]

/-- Normalizing constant of the centered Bingham distribution with parameter matrix `A`. -/
def binghamConst (A : Matrix ι ι ℝ) : ℝ :=
  fisherBinghamConst A 0

theorem binghamConst_def (A : Matrix ι ι ℝ) : binghamConst A = fisherBinghamConst A 0 := by
  rw [binghamConst]

/-- Fisher–Bingham probability distribution on `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`, defined
as an exponential tilt of `TauCeti.Probability.uniformSphereMeasure`. -/
def fisherBinghamMeasure (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) :
    Measure (sphere (0 : EuclideanSpace ℝ ι) 1) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).tilted
    fun x ↦ fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι)

theorem fisherBinghamMeasure_def (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) :
    fisherBinghamMeasure A γ =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).tilted
        fun x ↦ fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι) := by
  rw [fisherBinghamMeasure]

/-- Bingham probability distribution on `Metric.sphere (0 : EuclideanSpace ℝ ι) 1`. -/
def binghamMeasure (A : Matrix ι ι ℝ) : Measure (sphere (0 : EuclideanSpace ℝ ι) 1) :=
  fisherBinghamMeasure A 0

theorem binghamMeasure_def (A : Matrix ι ι ℝ) :
    binghamMeasure A = fisherBinghamMeasure A 0 := by
  rw [binghamMeasure]

/-- With `A = 0`, the Fisher–Bingham law coincides with the von Mises–Fisher law. -/
@[simp]
theorem fisherBinghamMeasure_zero_left (γ : EuclideanSpace ℝ ι) :
    fisherBinghamMeasure (0 : Matrix ι ι ℝ) γ =
      TauCeti.Probability.vonMisesFisherNaturalMeasure γ := by
  rw [fisherBinghamMeasure_def, TauCeti.Probability.vonMisesFisherNaturalMeasure_def]
  congr 1
  funext x
  simp [fisherBinghamWeight]

/-- With `A = 0`, the Bingham law is the uniform sphere law. -/
@[simp]
theorem binghamMeasure_zero :
    binghamMeasure (0 : Matrix ι ι ℝ) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  simp [binghamMeasure_def]

/-- The Fisher–Bingham exponential weight is integrable against `uniformSphereMeasure`. -/
lemma integrable_exp_fisherBinghamWeight_uniformSphereMeasure (A : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) :
    Integrable (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        Real.exp (fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
  have hcont : Continuous (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      Real.exp (fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι))) := by
    unfold fisherBinghamWeight
    fun_prop
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ ι) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The Fisher–Bingham exponential weight is integrable against unnormalized `(volume).toSphere`. -/
lemma integrable_exp_fisherBinghamWeight_toSphere (A : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) :
    Integrable (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        Real.exp (fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι)))
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
  have hcont : Continuous (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      Real.exp (fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι))) := by
    unfold fisherBinghamWeight
    fun_prop
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ ι) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1)
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
    constructor
    rw [TauCeti.toSphere_volume_apply_univ]
    exact ENNReal.ofReal_lt_top
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- For nonempty index type `ι`, `fisherBinghamMeasure A γ` is a probability measure. -/
instance isProbabilityMeasure_fisherBinghamMeasure [Nonempty ι] (A : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (fisherBinghamMeasure A γ) :=
  isProbabilityMeasure_tilted (integrable_exp_fisherBinghamWeight_uniformSphereMeasure A γ)

/-- `fisherBinghamConst` is always nonnegative. -/
theorem fisherBinghamConst_nonneg (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) :
    0 ≤ fisherBinghamConst A γ := by
  rw [fisherBinghamConst_def]
  exact integral_nonneg fun x ↦ (Real.exp_pos _).le

/-- When `ι` is nonempty, `fisherBinghamConst A γ` is strictly positive. -/
theorem fisherBinghamConst_pos [Nonempty ι] (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) :
    0 < fisherBinghamConst A γ := by
  rw [fisherBinghamConst_def]
  have : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  have : NeZero (volume : Measure (EuclideanSpace ℝ ι)).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  exact MeasureTheory.integral_exp_pos
    (integrable_exp_fisherBinghamWeight_toSphere A γ)

/-- At `A = 0` and `γ = 0`, `fisherBinghamConst 0 0` equals the sphere surface area. -/
@[simp]
theorem fisherBinghamConst_zero :
    fisherBinghamConst (0 : Matrix ι ι ℝ) 0 =
      ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal := by
  rw [fisherBinghamConst_def]
  simp [fisherBinghamWeight, Measure.real]

/-- At `A = 0`, `binghamConst 0` equals the sphere surface area. -/
@[simp]
theorem binghamConst_zero :
    binghamConst (0 : Matrix ι ι ℝ) =
      ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal := by
  simp [binghamConst_def]

/-- Relation between `fisherBinghamConst` and the integral against `uniformSphereMeasure`. -/
theorem fisherBinghamConst_eq_surfaceArea_mul_uniform (A : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) :
    fisherBinghamConst A γ =
      ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal *
        ∫ x : sphere (0 : EuclideanSpace ℝ ι) 1,
          Real.exp (fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have : Subsingleton (EuclideanSpace ℝ ι) := inferInstance
    have hzero₁ : (volume : Measure (EuclideanSpace ℝ ι)).toSphere = 0 := Subsingleton.elim _ _
    have hzero₂ : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) = 0 :=
      Subsingleton.elim _ _
    simp [fisherBinghamConst_def, hzero₁]
  · rw [fisherBinghamConst_def, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv]
    have hpos : 0 < ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal :=
      ENNReal.toReal_pos
        (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)
    field_simp [hpos.ne']

/-- Shifting the matrix parameter by `c • 1` scales `fisherBinghamConst` by `Real.exp (-c)`. -/
theorem fisherBinghamConst_add_smul_one (A : Matrix ι ι ℝ) (γ : EuclideanSpace ℝ ι) (c : ℝ) :
    fisherBinghamConst (A + c • (1 : Matrix ι ι ℝ)) γ =
      Real.exp (-c) * fisherBinghamConst A γ := by
  rw [fisherBinghamConst_def, fisherBinghamConst_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hx : ‖(x : EuclideanSpace ℝ ι)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hxx : ⟪(x : EuclideanSpace ℝ ι), (x : EuclideanSpace ℝ ι)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hwt : fisherBinghamWeight (A + c • (1 : Matrix ι ι ℝ)) γ (x : EuclideanSpace ℝ ι) =
      -c + fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι) := by
    simp only [fisherBinghamWeight, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, inner_add_right, inner_smul_right, hxx]
    ring
  dsimp only
  rw [hwt, Real.exp_add]

/-- Shifting the matrix parameter by `c • 1` scales `binghamConst` by `Real.exp (-c)`. -/
theorem binghamConst_add_smul_one (A : Matrix ι ι ℝ) (c : ℝ) :
    binghamConst (A + c • (1 : Matrix ι ι ℝ)) = Real.exp (-c) * binghamConst A := by
  simpa [binghamConst_def] using fisherBinghamConst_add_smul_one A 0 c

/-- Shifting the matrix parameter by `c • 1` leaves `fisherBinghamMeasure` invariant. -/
theorem fisherBinghamMeasure_add_smul_one (A : Matrix ι ι ℝ)
    (γ : EuclideanSpace ℝ ι) (c : ℝ) :
    fisherBinghamMeasure (A + c • (1 : Matrix ι ι ℝ)) γ = fisherBinghamMeasure A γ := by
  rw [fisherBinghamMeasure_def, fisherBinghamMeasure_def]
  have hwt : (fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      fisherBinghamWeight (A + c • (1 : Matrix ι ι ℝ)) γ (x : EuclideanSpace ℝ ι)) =
      fun x : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        (-c) + fisherBinghamWeight A γ (x : EuclideanSpace ℝ ι) := by
    funext x
    have hx : ‖(x : EuclideanSpace ℝ ι)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    have hxx : ⟪(x : EuclideanSpace ℝ ι), (x : EuclideanSpace ℝ ι)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hx, one_pow]
    simp only [fisherBinghamWeight, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, inner_add_right, inner_smul_right, hxx]
    ring
  rw [hwt]
  rw [Measure.tilted, Measure.tilted]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hden : (∫ y : sphere (0 : EuclideanSpace ℝ ι) 1,
      Real.exp ((-c) + fisherBinghamWeight A γ (y : EuclideanSpace ℝ ι))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      Real.exp (-c) * ∫ y : sphere (0 : EuclideanSpace ℝ ι) 1,
        Real.exp (fisherBinghamWeight A γ (y : EuclideanSpace ℝ ι))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
    simp_rw [Real.exp_add]
    exact integral_const_mul _ _
  dsimp only
  rw [hden, Real.exp_add, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Invariance of `fisherBinghamConst` under a linear isometry equivalence `U` between index
spaces: `fisherBinghamConst A γ` equals the rotated Fisher–Bingham constant when pulling back along
`U`. -/
theorem fisherBinghamConst_linearIsometryEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (A : Matrix κ κ ℝ)
    (γ : EuclideanSpace ℝ κ) (B : Matrix ι ι ℝ) (hB : ∀ x : EuclideanSpace ℝ ι,
      ⟪x, B.toEuclideanLin x⟫_ℝ = ⟪U x, A.toEuclideanLin (U x)⟫_ℝ) :
    fisherBinghamConst B (U.symm γ) = fisherBinghamConst A γ := by
  rw [fisherBinghamConst_eq_surfaceArea_mul_uniform, fisherBinghamConst_eq_surfaceArea_mul_uniform]
  have hdim : Fintype.card ι = Fintype.card κ := by
    simpa [finrank_euclideanSpace] using U.toLinearEquiv.finrank_eq
  rw [TauCeti.toSphere_volume_apply_univ, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace, finrank_euclideanSpace, hdim]
  congr 1
  let g : sphere (0 : EuclideanSpace ℝ ι) 1 → sphere (0 : EuclideanSpace ℝ κ) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hg : Measurable g := U.continuous.measurable.subtype_map _
  rw [← U.map_uniformSphereMeasure]
  rw [integral_map hg.aemeasurable]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hinner : ⟪U.symm γ, (x : EuclideanSpace ℝ ι)⟫_ℝ =
        ⟪γ, U (x : EuclideanSpace ℝ ι)⟫_ℝ := by
      calc ⟪U.symm γ, (x : EuclideanSpace ℝ ι)⟫_ℝ
          = ⟪U (U.symm γ), U (x : EuclideanSpace ℝ ι)⟫_ℝ := (U.inner_map_map _ _).symm
        _ = ⟪γ, U (x : EuclideanSpace ℝ ι)⟫_ℝ := by simp
    simp [fisherBinghamWeight, g, hB, hinner]
  · have hcont : Continuous (fun y : sphere (0 : EuclideanSpace ℝ κ) 1 ↦
        Real.exp (fisherBinghamWeight A γ (y : EuclideanSpace ℝ κ))) := by
      unfold fisherBinghamWeight
      fun_prop
    exact hcont.aestronglyMeasurable

/-- Coordinate-permutation invariance for diagonal Fisher–Bingham constants. -/
theorem fisherBinghamConst_diagonal_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (θ : κ → ℝ) (γ : κ → ℝ) :
    fisherBinghamConst (Matrix.diagonal (θ ∘ e)) (WithLp.toLp 2 (γ ∘ e)) =
      fisherBinghamConst (Matrix.diagonal θ) (WithLp.toLp 2 γ) := by
  let U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hγ : U.symm (WithLp.toLp 2 γ) = WithLp.toLp 2 (γ ∘ e) := by
    ext i
    simp [U, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply,
      Equiv.piCongrLeft']
  have hB : ∀ x : EuclideanSpace ℝ ι,
      ⟪x, (Matrix.diagonal (θ ∘ e)).toEuclideanLin x⟫_ℝ =
        ⟪U x, (Matrix.diagonal θ).toEuclideanLin (U x)⟫_ℝ := by
    intro x
    conv_lhs => rw [real_inner_comm]
    conv_rhs => rw [real_inner_comm]
    have h1 := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) (θ ∘ e) x
    have h2 := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ) θ (U x)
    simp only [RCLike.re_to_real] at h1 h2
    change ⟪(Matrix.diagonal (θ ∘ e)).toEuclideanLin x, x⟫_ℝ =
      ∑ i : ι, ‖x i‖ ^ 2 * (θ ∘ e) i at h1
    change ⟪(Matrix.diagonal θ).toEuclideanLin (U x), U x⟫_ℝ =
      ∑ k : κ, ‖(U x) k‖ ^ 2 * θ k at h2
    rw [h1, h2]
    refine Fintype.sum_equiv e _ _ fun i ↦ ?_
    simp [U, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [← hγ]
  exact fisherBinghamConst_linearIsometryEquiv U (Matrix.diagonal θ) (WithLp.toLp 2 γ)
    (Matrix.diagonal (θ ∘ e)) hB

end FisherBinghamCore

/-! ### 2. Polar Density of Positive-Definite Gaussian Squared Norms -/

section GaussianNormSq

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real-valued Lebesgue probability density of `‖Y‖ ^ 2` for `Y ~ N(m, (2⁻¹) • A⁻¹)` on
`EuclideanSpace ℝ ι`, vanishing when `¬ A.PosDef`, `s ≤ 0`, or `IsEmpty ι`. -/
def gaussianNormSqPDFReal (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) (s : ℝ) : ℝ := by
  classical
  exact if A.PosDef ∧ 0 < s ∧ Nonempty ι then
    (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
      Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
      s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
      fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
  else 0

theorem gaussianNormSqPDFReal_def (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) (s : ℝ) :
    gaussianNormSqPDFReal A m s = by
      classical
      exact if A.PosDef ∧ 0 < s ∧ Nonempty ι then
        (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
          Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
          s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
          fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
      else 0 := by
  rw [gaussianNormSqPDFReal]

@[simp]
theorem gaussianNormSqPDFReal_of_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (m : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    gaussianNormSqPDFReal A m s =
      (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
        Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
        s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
        fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m) := by
  classical
  rw [gaussianNormSqPDFReal_def]
  simp [hA, hs, ‹Nonempty ι›]

@[simp]
theorem gaussianNormSqPDFReal_of_nonpos (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι)
    {s : ℝ} (hs : s ≤ 0) :
    gaussianNormSqPDFReal A m s = 0 := by
  classical
  rw [gaussianNormSqPDFReal_def]
  simp [not_lt_of_ge hs]

theorem gaussianNormSqPDFReal_nonneg (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) (s : ℝ) :
    0 ≤ gaussianNormSqPDFReal A m s := by
  classical
  rw [gaussianNormSqPDFReal_def]
  split_ifs with h
  · rcases h with ⟨_, hs, _⟩
    have hpi : 0 ≤ Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) :=
      Real.rpow_nonneg Real.pi_pos.le _
    have hs_pow : 0 ≤ s ^ ((Fintype.card ι : ℝ) / 2 - 1) :=
      Real.rpow_nonneg hs.le _
    have hfb := fisherBinghamConst_nonneg (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
    positivity
  · exact le_rfl

theorem gaussianNormSqPDFReal_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (m : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s) :
    0 < gaussianNormSqPDFReal A m s := by
  rw [gaussianNormSqPDFReal_of_pos hA m hs]
  have hsqrt : 0 < Real.sqrt A.det := Real.sqrt_pos.mpr hA.det_pos
  have hfb : 0 < fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m) :=
    fisherBinghamConst_pos _ _
  have hpi : 0 < Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- The radial Fisher–Bingham family `s ↦ fisherBinghamConst (s • A) ((2 * √s) • A m)` is
continuous on `ℝ`. -/
lemma continuous_fisherBinghamConst_radial (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    Continuous fun s : ℝ ↦
      fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m) := by
  simp_rw [fisherBinghamConst_def]
  have hrew : (Function.uncurry fun (s : ℝ) (x : sphere (0 : EuclideanSpace ℝ ι) 1) ↦
      Real.exp (fisherBinghamWeight (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
        (x : EuclideanSpace ℝ ι))) =
      fun p : ℝ × sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        Real.exp (-p.1 * ⟪(p.2 : EuclideanSpace ℝ ι),
          A.toEuclideanLin (p.2 : EuclideanSpace ℝ ι)⟫_ℝ +
          (2 * Real.sqrt p.1) * ⟪A.toEuclideanLin m, (p.2 : EuclideanSpace ℝ ι)⟫_ℝ) := by
    funext ⟨s, x⟩
    simp only [Function.uncurry_apply_pair, fisherBinghamWeight, map_smul, LinearMap.smul_apply,
      inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    congr 1
    ring
  have hcomp : ContinuousOn (Function.uncurry fun (s : ℝ)
      (x : sphere (0 : EuclideanSpace ℝ ι) 1) ↦
        Real.exp (fisherBinghamWeight (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
          (x : EuclideanSpace ℝ ι))) (Set.univ ×ˢ Set.univ) := by
    rw [hrew]
    refine Continuous.continuousOn ?_
    fun_prop
  have hcompact : IsCompact (Set.univ : Set (sphere (0 : EuclideanSpace ℝ ι) 1)) := by
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ ι) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1)
    exact isCompact_univ
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
    constructor
    rw [TauCeti.toSphere_volume_apply_univ]
    exact ENNReal.ofReal_lt_top
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support hcompact hcomp fun _ _ _ hx ↦
    absurd (Set.mem_univ _) hx

/-- Continuity of `gaussianNormSqPDFReal A m` on `(0, ∞)`. -/
theorem continuousOn_gaussianNormSqPDFReal_Ioi (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    ContinuousOn (gaussianNormSqPDFReal A m) (Ioi 0) := by
  classical
  by_cases h : A.PosDef ∧ Nonempty ι
  · have hEq : Set.EqOn (gaussianNormSqPDFReal A m)
        (fun s : ℝ ↦
          (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
            Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
            s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
            fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)) (Ioi 0) := by
      intro s hs
      have : Nonempty ι := h.2
      exact gaussianNormSqPDFReal_of_pos h.1 m hs
    refine ContinuousOn.congr ?_ hEq
    refine ((continuousOn_const.mul ?_).mul
      (continuous_fisherBinghamConst_radial A m).continuousOn)
    exact continuousOn_id.rpow_const fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'
  · have hEq : Set.EqOn (gaussianNormSqPDFReal A m) 0 (Ioi 0) := by
      intro s _
      rw [gaussianNormSqPDFReal_def]
      split_ifs with h'
      · exact absurd ⟨h'.1, h'.2.2⟩ h
      · rfl
    exact continuousOn_const.congr hEq

/-- Measurability of `gaussianNormSqPDFReal A m`. -/
@[fun_prop]
theorem measurable_gaussianNormSqPDFReal (A : Matrix ι ι ℝ) (m : EuclideanSpace ℝ ι) :
    Measurable (gaussianNormSqPDFReal A m) := by
  classical
  have hfn : gaussianNormSqPDFReal A m =
      fun s : ℝ ↦ if A.PosDef ∧ 0 < s ∧ Nonempty ι then
        (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
          Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
          s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
          fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
      else 0 := by
    funext s
    exact gaussianNormSqPDFReal_def A m s
  rw [hfn]
  by_cases h : A.PosDef ∧ Nonempty ι
  · have hstep : (fun s : ℝ ↦ if A.PosDef ∧ 0 < s ∧ Nonempty ι then
        (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
          Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
          s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
          fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
        else 0) =
        fun s : ℝ ↦ if 0 < s then
          (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
            Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
            s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
            fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
        else 0 := by
      funext s
      simp [h.1, h.2]
    rw [hstep]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hcont := (continuous_fisherBinghamConst_radial A m).measurable
    fun_prop
  · have hzero : (fun s : ℝ ↦ if A.PosDef ∧ 0 < s ∧ Nonempty ι then
        (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
          Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
          s ^ ((Fintype.card ι : ℝ) / 2 - 1) *
          fisherBinghamConst (s • A) ((2 * Real.sqrt s) • A.toEuclideanLin m)
        else 0) = 0 := by
      funext s
      split_ifs with h'
      · exact absurd ⟨h'.1, h'.2.2⟩ h
      · rfl
    rw [hzero]
    exact measurable_const

private lemma inv_half_smul_inv {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ((2 : ℝ)⁻¹ • A⁻¹)⁻¹ = (2 : ℝ) • A := by
  have hA_unit : IsUnit A.det := IsUnit.mk0 _ hA.det_pos.ne'
  have hmul : ((2 : ℝ)⁻¹ • A⁻¹) * ((2 : ℝ) • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul,
      Matrix.nonsing_inv_mul A hA_unit]
  exact Matrix.inv_eq_right_inv hmul

private lemma quad_polar_identity {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (m u : EuclideanSpace ℝ ι) (r : ℝ) :
    -⟪r • u - m, ((2 : ℝ) • A).toEuclideanLin (r • u - m)⟫_ℝ / 2 =
      -⟪m, A.toEuclideanLin m⟫_ℝ +
        fisherBinghamWeight (r ^ 2 • A) ((2 * r) • A.toEuclideanLin m) u := by
  have hsymm : ⟪u, A.toEuclideanLin m⟫_ℝ = ⟪A.toEuclideanLin m, u⟫_ℝ :=
    real_inner_comm _ _
  have hadj : ⟪m, A.toEuclideanLin u⟫_ℝ = ⟪A.toEuclideanLin m, u⟫_ℝ := by
    have hHerm := hA.isHermitian
    have heq : A.toEuclideanLin.adjoint = A.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hHerm.eq]
    calc ⟪m, A.toEuclideanLin u⟫_ℝ
        = ⟪A.toEuclideanLin.adjoint m, u⟫_ℝ := (LinearMap.adjoint_inner_left _ _ _).symm
      _ = ⟪A.toEuclideanLin m, u⟫_ℝ := by rw [heq]
  have h2A : ((2 : ℝ) • A).toEuclideanLin = (2 : ℝ) • A.toEuclideanLin :=
    map_smul Matrix.toEuclideanLin (2 : ℝ) A
  rw [h2A]
  simp only [fisherBinghamWeight, map_sub, map_smul, LinearMap.smul_apply,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, hadj, hsymm]
  ring

/-- **Polar density of positive-definite Gaussian squared norms**: for `A.PosDef` and
`[Nonempty ι]`, the squared Euclidean norm `‖Y‖ ^ 2` of `Y ~ N(m, (2⁻¹) • A⁻¹)` has Lebesgue
density `gaussianNormSqPDFReal A m`. -/
theorem multivariateGaussian_map_norm_sq_eq_withDensity [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m ((2 : ℝ)⁻¹ • A⁻¹)).map (fun y ↦ ‖y‖ ^ 2) =
      volume.withDensity fun s ↦ ENNReal.ofReal (gaussianNormSqPDFReal A m s) := by
  have hS : ((2 : ℝ)⁻¹ • A⁻¹).PosDef := hA.inv.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have hS_inv : ((2 : ℝ)⁻¹ • A⁻¹)⁻¹ = (2 : ℝ) • A := inv_half_smul_inv hA
  have hdetS : ((2 : ℝ)⁻¹ • A⁻¹).det ^ (-(1 : ℝ) / 2) =
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt A.det := by
    rw [Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', Real.mul_rpow
      (pow_nonneg (by positivity) _) (inv_nonneg.mpr hA.det_pos.le)]
    have hpow1 : ((2 : ℝ)⁻¹ ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) =
        (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_eq_one_div, one_div,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1
      ring
    have hpow2 : (A.det⁻¹) ^ (-(1 : ℝ) / 2) = Real.sqrt A.det := by
      rw [Real.inv_rpow hA.det_pos.le, ← Real.rpow_neg hA.det_pos.le, Real.sqrt_eq_rpow]
      congr 1
      ring
    rw [hpow1, hpow2]
  have hconst_pi : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
      (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) =
      Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) := by
    rw [Real.mul_rpow two_pos.le Real.pi_pos.le]
    have h2 : (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero]
    calc (2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) *
          Real.pi ^ (-(Fintype.card ι : ℝ) / 2) * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)
        = ((2 : ℝ) ^ (-(Fintype.card ι : ℝ) / 2) * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) *
            Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) := by rw [neg_div]; ring
      _ = Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) := by rw [h2, one_mul]
  ext B hB
  have hB' : MeasurableSet ((fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ⁻¹' B) :=
    hB.preimage (by fun_prop)
  rw [Measure.map_apply (by fun_prop) hB,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
    withDensity_apply _ hB',
    ← lintegral_indicator hB',
    withDensity_apply _ hB, ← lintegral_indicator hB]
  let φ : EuclideanSpace ℝ ι → ℝ≥0∞ :=
    ((fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ⁻¹' B).indicator
      (TauCeti.Probability.multivariateGaussianPDF m ((2 : ℝ)⁻¹ • A⁻¹))
  have hφ : Measurable φ :=
    (TauCeti.Probability.measurable_multivariateGaussianPDF m _).indicator hB'
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hφ]
  have hswap :
      (∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1,
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) * φ (r • (u : _)))
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere) =
      ∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1,
          ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * φ (r • (u : _))
        ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
    have : SigmaFinite (volume : Measure (EuclideanSpace ℝ ι)).toSphere := by
      have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ ι)).toSphere :=
        ⟨by rw [TauCeti.toSphere_volume_apply_univ]; exact ENNReal.ofReal_lt_top⟩
      infer_instance
    rw [lintegral_lintegral_swap]
    · simp only [finrank_euclideanSpace]
    · have hmeas_unc : Measurable (Function.uncurry fun
          (u : sphere (0 : EuclideanSpace ℝ ι) 1) (r : ℝ) ↦
            ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ ι) - 1)) *
              φ (r • (u : EuclideanSpace ℝ ι))) := by
        refine Measurable.mul ?_ (hφ.comp ?_)
        · fun_prop
        · exact measurable_snd.smul (measurable_subtypeVal.comp measurable_fst)
      exact hmeas_unc.aemeasurable
  rw [hswap]
  have hsqrt_img : Real.sqrt '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact Real.sqrt_pos.mpr hs
    · intro hr
      exact ⟨r ^ 2, sq_pos_of_pos hr, Real.sqrt_sq hr.le⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt s)) (Ioi 0) s :=
    fun s hs ↦ (Real.hasDerivAt_sqrt (mem_Ioi.mp hs).ne').hasDerivWithinAt
  have hinj : InjOn Real.sqrt (Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    have hsq := congrArg (· ^ 2) hab
    simpa [Real.sq_sqrt (mem_Ioi.mp ha).le, Real.sq_sqrt (mem_Ioi.mp hb).le] using hsq
  have hjacobian := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (s := Ioi (0 : ℝ)) measurableSet_Ioi hderiv hinj
    (fun r : ℝ ↦ ∫⁻ u : sphere (0 : EuclideanSpace ℝ ι) 1,
      ENNReal.ofReal (r ^ (Fintype.card ι - 1)) * φ (r • (u : _))
      ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere)
  rw [hsqrt_img] at hjacobian
  rw [hjacobian]
  have hrhs_eq :
      (∫⁻ s, B.indicator (fun t ↦ ENNReal.ofReal (gaussianNormSqPDFReal A m t)) s) =
      ∫⁻ s in Ioi (0 : ℝ),
        B.indicator (fun t ↦ ENNReal.ofReal (gaussianNormSqPDFReal A m t)) s := by
    rw [← setLIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      lintegral_union measurableSet_Ioi (by simp)]
    have hzero : ∫⁻ s in Iic (0 : ℝ),
        B.indicator (fun t ↦ ENNReal.ofReal (gaussianNormSqPDFReal A m t)) s = 0 := by
      rw [setLIntegral_eq_zero_iff' measurableSet_Iic (by fun_prop)]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      by_cases hsB : s ∈ B
      · simp [Set.indicator_of_mem hsB, gaussianNormSqPDFReal_of_nonpos A m hs]
      · simp [Set.indicator_of_notMem hsB]
    rw [hzero, zero_add]
  rw [hrhs_eq]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs0 : 0 < s := mem_Ioi.mp hs
  have hderiv_nonneg : 0 ≤ 1 / (2 * Real.sqrt s) := by positivity
  rw [abs_of_nonneg hderiv_nonneg, ← lintegral_const_mul _ (by fun_prop)]
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hpow_fac : (Real.sqrt s) ^ (Fintype.card ι - 1) * (1 / (2 * Real.sqrt s)) =
      2⁻¹ * s ^ ((Fintype.card ι : ℝ) / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (s ^ (1 / 2 : ℝ)), ← Real.rpow_mul hs0.le,
      Nat.cast_sub hcard, Nat.cast_one]
    have h1 : 1 / (2 * s ^ (1 / 2 : ℝ)) = 2⁻¹ * s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hs0.le, one_div, mul_inv, mul_comm (2 : ℝ)⁻¹]
    rw [h1, ← mul_assoc, mul_comm _ (2 : ℝ)⁻¹, mul_assoc, ← Real.rpow_add hs0]
    congr 2
    ring
  by_cases hsB : s ∈ B
  · simp only [Set.indicator_of_mem hsB]
    have hinner_fn : (fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
        ENNReal.ofReal (1 / (2 * Real.sqrt s)) *
          (ENNReal.ofReal ((Real.sqrt s) ^ (Fintype.card ι - 1)) * φ ((Real.sqrt s) • (u : _)))) =
        fun u : sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          ENNReal.ofReal ((Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
            Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) * s ^ ((Fintype.card ι : ℝ) / 2 - 1)) *
            ENNReal.ofReal (Real.exp (fisherBinghamWeight (s • A)
              ((2 * Real.sqrt s) • A.toEuclideanLin m) (u : EuclideanSpace ℝ ι))) := by
      funext u
      have hu_norm : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hmem : (Real.sqrt s) • (u : EuclideanSpace ℝ ι) ∈
          (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ⁻¹' B := by
        simp only [Set.mem_preimage, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr hs0), hu_norm, mul_one, Real.sq_sqrt hs0.le]
        exact hsB
      simp only [φ, Set.indicator_of_mem hmem, TauCeti.Probability.multivariateGaussianPDF_def,
        TauCeti.Probability.multivariateGaussianPDFReal_def, hS_inv, hdetS]
      rw [quad_polar_identity hA m (u : EuclideanSpace ℝ ι) (Real.sqrt s),
        Real.sq_sqrt hs0.le, Real.exp_add]
      rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg s) _),
        ← ENNReal.ofReal_mul hderiv_nonneg, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc (1 / (2 * Real.sqrt s)) * ((Real.sqrt s) ^ (Fintype.card ι - 1) *
              ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
                ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt A.det) *
                (Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) *
                  Real.exp (fisherBinghamWeight (s • A)
                    ((2 * Real.sqrt s) • A.toEuclideanLin m) (u : EuclideanSpace ℝ ι)))))
          = ((Real.sqrt s) ^ (Fintype.card ι - 1) * (1 / (2 * Real.sqrt s))) *
              (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
                (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)) * Real.sqrt A.det *
                Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ)) *
              Real.exp (fisherBinghamWeight (s • A)
                ((2 * Real.sqrt s) • A.toEuclideanLin m) (u : EuclideanSpace ℝ ι)) := by ring
        _ = (2⁻¹ * s ^ ((Fintype.card ι : ℝ) / 2 - 1)) *
              (Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) * Real.sqrt A.det *
                Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ)) *
              Real.exp (fisherBinghamWeight (s • A)
                ((2 * Real.sqrt s) • A.toEuclideanLin m) (u : EuclideanSpace ℝ ι)) := by
            rw [hpow_fac, hconst_pi]
        _ = ((Real.pi ^ (-((Fintype.card ι : ℝ) / 2)) / 2) * Real.sqrt A.det *
                Real.exp (-⟪m, A.toEuclideanLin m⟫_ℝ) * s ^ ((Fintype.card ι : ℝ) / 2 - 1)) *
              Real.exp (fisherBinghamWeight (s • A)
                ((2 * Real.sqrt s) • A.toEuclideanLin m) (u : EuclideanSpace ℝ ι)) := by ring
    rw [hinner_fn, lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_fisherBinghamWeight_toSphere _ _)
        (Filter.Eventually.of_forall fun u ↦ (Real.exp_pos _).le),
      ← fisherBinghamConst_def, ← ENNReal.ofReal_mul (by positivity),
      gaussianNormSqPDFReal_of_pos hA m hs0]
  · simp only [Set.indicator_of_notMem hsB]
    refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun u ↦ ?_)
    have hu_norm : ‖(u : EuclideanSpace ℝ ι)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hnmem : (Real.sqrt s) • (u : EuclideanSpace ℝ ι) ∉
        (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) ⁻¹' B := by
      simp only [Set.mem_preimage, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hs0), hu_norm, mul_one, Real.sq_sqrt hs0.le]
      exact hsB
    simp [φ, Set.indicator_of_notMem hnmem]

/-- A random vector with law `N(m, (2⁻¹) • A⁻¹)` has squared norm admitting a Lebesgue PDF. -/
theorem hasPDF_norm_sq_multivariateGaussian [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (m : EuclideanSpace ℝ ι) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (multivariateGaussian m ((2 : ℝ)⁻¹ • A⁻¹)) P) :
    HasPDF (fun ω ↦ ‖Y ω‖ ^ 2) P volume := by
  refine HasLaw.hasPDF ?_ (measurable_gaussianNormSqPDFReal A m).ennreal_ofReal.aemeasurable
  rw [← multivariateGaussian_map_norm_sq_eq_withDensity hA m]
  have hm : Measurable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) := by fun_prop
  exact (HasLaw.mk hm.aemeasurable rfl).fun_comp hY

end GaussianNormSq

/-! ### 3. Complex Bingham Normalizing Constants -/

section ComplexBingham

/-- Isometric `ℝ`-linear equivalence identifying `EuclideanSpace ℂ ι` with
`EuclideanSpace ℝ (ι × Fin 2)` via real and imaginary parts. -/
def complexToRealEuclidean (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι × Fin 2) where
  toFun z := WithLp.toLp 2 fun p : ι × Fin 2 ↦ if p.2 = 0 then (z p.1).re else (z p.1).im
  invFun y := WithLp.toLp 2 fun i : ι ↦ ⟨y (i, 0), y (i, 1)⟩
  map_add' z₁ z₂ := by
    ext ⟨i, k⟩
    fin_cases k <;> simp
  map_smul' c z := by
    ext ⟨i, k⟩
    fin_cases k <;> simp [Complex.real_smul]
  left_inv z := by
    ext i
    simp
  right_inv y := by
    ext ⟨i, k⟩
    fin_cases k <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_two]
    change (z.ofLp i).re ^ 2 + (z.ofLp i).im ^ 2 = ‖z.ofLp i‖ ^ 2
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring

/-- Unnormalized surface Hausdorff measure on the complex unit sphere
`Metric.sphere (0 : EuclideanSpace ℂ ι) 1`, transported from `(volume).toSphere` on
`EuclideanSpace ℝ (ι × Fin 2)`. -/
def complexSphereSurfaceMeasure (ι : Type*) [Fintype ι] :
    Measure (sphere (0 : EuclideanSpace ℂ ι) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (ι × Fin 2))).toSphere).map
    (Subtype.map (complexToRealEuclidean ι).symm fun _ hx ↦ by simpa using hx)

theorem complexSphereSurfaceMeasure_def (ι : Type*) [Fintype ι] :
    complexSphereSurfaceMeasure ι =
      ((volume : Measure (EuclideanSpace ℝ (ι × Fin 2))).toSphere).map
        (Subtype.map (complexToRealEuclidean ι).symm fun _ hx ↦ by simpa using hx) := by
  rw [complexSphereSurfaceMeasure]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalizing constant of the complex Bingham distribution on
`Metric.sphere (0 : EuclideanSpace ℂ ι) 1` with matrix parameter `A : Matrix ι ι ℂ`. -/
def complexBinghamConst (A : Matrix ι ι ℂ) : ℝ :=
  ∫ z : sphere (0 : EuclideanSpace ℂ ι) 1,
    Real.exp (-RCLike.re ⟪(z : EuclideanSpace ℂ ι), A.toEuclideanLin (z : EuclideanSpace ℂ ι)⟫_ℂ)
    ∂complexSphereSurfaceMeasure ι

theorem complexBinghamConst_def (A : Matrix ι ι ℂ) :
    complexBinghamConst A =
      ∫ z : sphere (0 : EuclideanSpace ℂ ι) 1,
        Real.exp (-RCLike.re ⟪(z : EuclideanSpace ℂ ι),
          A.toEuclideanLin (z : EuclideanSpace ℂ ι)⟫_ℂ)
        ∂complexSphereSurfaceMeasure ι := by
  rw [complexBinghamConst]

/-- For real diagonal parameters `θ : ι → ℝ`, the complex Bingham normalizing constant on
`Metric.sphere (0 : EuclideanSpace ℂ ι) 1` equals the real Bingham normalizing constant on
`EuclideanSpace ℝ (ι × Fin 2)` with each `θ i` appearing with multiplicity two. -/
theorem complexBinghamConst_diagonal_eq_real (θ : ι → ℝ) :
    complexBinghamConst (Matrix.diagonal fun i ↦ (θ i : ℂ)) =
      binghamConst (Matrix.diagonal fun p : ι × Fin 2 ↦ θ p.1) := by
  rw [complexBinghamConst_def, binghamConst_def, fisherBinghamConst_def,
    complexSphereSurfaceMeasure_def]
  let g : sphere (0 : EuclideanSpace ℝ (ι × Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ ι) 1 :=
    Subtype.map (complexToRealEuclidean ι).symm fun _ hx ↦ by simpa using hx
  have hg : Measurable g := (complexToRealEuclidean ι).symm.continuous.measurable.subtype_map _
  have hcont : Continuous fun z : sphere (0 : EuclideanSpace ℂ ι) 1 ↦
      Real.exp (-RCLike.re ⟪(z : EuclideanSpace ℂ ι),
        (Matrix.diagonal fun i ↦ (θ i : ℂ)).toEuclideanLin (z : EuclideanSpace ℂ ι)⟫_ℂ) := by
    have hlin : Continuous fun z : EuclideanSpace ℂ ι ↦
        (Matrix.diagonal fun i ↦ (θ i : ℂ)).toEuclideanLin z :=
      LinearMap.continuous_of_finiteDimensional _
    fun_prop
  rw [integral_map hg.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hre_symm : RCLike.re ⟪(g x : EuclideanSpace ℂ ι),
      (Matrix.diagonal fun i ↦ (θ i : ℂ)).toEuclideanLin (g x : EuclideanSpace ℂ ι)⟫_ℂ =
      RCLike.re ⟪(Matrix.diagonal fun i ↦ (θ i : ℂ)).toEuclideanLin (g x : EuclideanSpace ℂ ι),
        (g x : EuclideanSpace ℂ ι)⟫_ℂ := by
    conv_lhs => rw [← inner_conj_symm]
    simp only [RCLike.re_to_complex, Complex.conj_re]
  have hre_c := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℂ) θ
    (g x : EuclideanSpace ℂ ι)
  change RCLike.re ⟪(Matrix.diagonal fun i ↦ (θ i : ℂ)).toEuclideanLin (g x : EuclideanSpace ℂ ι),
    (g x : EuclideanSpace ℂ ι)⟫_ℂ =
    ∑ i : ι, ‖(g x : EuclideanSpace ℂ ι) i‖ ^ 2 * θ i at hre_c
  have hre_r := Matrix.re_inner_toEuclideanLin_diagonal_apply_self (𝕜 := ℝ)
    (fun p : ι × Fin 2 ↦ θ p.1) (x : EuclideanSpace ℝ (ι × Fin 2))
  simp only [RCLike.re_to_real] at hre_r
  change ⟪(Matrix.diagonal fun p : ι × Fin 2 ↦ θ p.1).toEuclideanLin (x : EuclideanSpace ℝ _),
    (x : EuclideanSpace ℝ _)⟫_ℝ =
    ∑ p : ι × Fin 2, ‖(x : EuclideanSpace ℝ (ι × Fin 2)) p‖ ^ 2 * θ p.1 at hre_r
  simp only [fisherBinghamWeight, inner_zero_left, add_zero]
  rw [real_inner_comm, hre_symm, hre_c, hre_r]
  congr 2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : ‖(g x : EuclideanSpace ℂ ι) i‖ ^ 2 =
      ‖(x : EuclideanSpace ℝ (ι × Fin 2)) (i, 0)‖ ^ 2 +
        ‖(x : EuclideanSpace ℝ (ι × Fin 2)) (i, 1)‖ ^ 2 := by
    have hgi : (g x : EuclideanSpace ℂ ι) i =
        ⟨(x : EuclideanSpace ℝ (ι × Fin 2)) (i, 0),
          (x : EuclideanSpace ℝ (ι × Fin 2)) (i, 1)⟩ := rfl
    rw [hgi, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm, Fin.sum_univ_two]
  ring

end ComplexBingham

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Positive non-degenerate Fisher–Bingham normalizing constant on `Fin 2`. -/
theorem fisherBinghamConst_fin_two_pos :
    0 < fisherBinghamConst (Matrix.diagonal ![1, 2]) (WithLp.toLp 2 ![1, -1]) :=
  fisherBinghamConst_pos _ _

/-- Closed-form complex Bingham constant on the unit circle `S¹ ⊆ ℂ¹`. -/
theorem complexBinghamConst_fin_one_eq (θ : ℝ) :
    complexBinghamConst (Matrix.diagonal fun _ : Fin 1 ↦ (θ : ℂ)) =
      2 * Real.pi * Real.exp (-θ) := by
  rw [complexBinghamConst_diagonal_eq_real]
  have hdiag : (Matrix.diagonal fun p : Fin 1 × Fin 2 ↦ θ) =
      (0 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ) + θ • 1 := by
    ext p q
    by_cases hpq : p = q <;> simp [hpq]
  rw [hdiag, binghamConst_add_smul_one, binghamConst_zero, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace]
  have hcard : Fintype.card (Fin 1 × Fin 2) = 2 := by decide
  rw [hcard, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

/-- Exact `Fin 4` centered Bingham surface area `2 * π ^ 2`. -/
theorem binghamConst_fin_four_zero :
    binghamConst (0 : Matrix (Fin 4) (Fin 4) ℝ) = 2 * Real.pi ^ 2 := by
  rw [binghamConst_zero, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num

end Witnesses

end ProbabilityTheory
