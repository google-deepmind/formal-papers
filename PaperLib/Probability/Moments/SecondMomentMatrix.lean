module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Cross-Covariance, Gaussian Higher Moments, and Conditional Covariance Matrices

Reusable second- and fourth-order matrix moment theory on `EuclideanSpace ℝ ι`, extending
`TauCeti.Probability.Moments.Covariance` (`TauCeti.covMatrix`) and
`TauCeti.Probability.Distributions.Gaussian.MixedMoments`:

1. **Cross-covariance and second-moment matrices**: `secondMomentMatrix`, `crossSecondMomentMatrix`,
   `crossCovMatrix`, bridges to `TauCeti.covMatrix (μ.map X)`, parallel-axis (Steiner) identities,
   bilinear trace expansions, real inner-product centering, block PSD, matrix Cauchy–Schwarz, and
   the `ℓ²` operator-norm contraction bound (`‖C‖ ≤ 1` when `1 - S_X, 1 - S_Y` are PSD).
2. **Gaussian fourth-moment and quadratic-form variance identities**: mean, second moment, and
   variance of `g ↦ ⟪g, A.toEuclideanLin g⟫_ℝ` under `stdGaussian (EuclideanSpace ℝ ι)` via
   Isserlis' formula (`tr(Aᵀ A) + tr(A²)`, `2 * tr(A * A)` for symmetric `A`,
   `Var[‖g‖²] = 2 * card ι`), plus `E[(∑ i, u i * v i)²] = m` and
   `E[(∑ i, u i * v i)⁴] = 9 * m + 3 * m * (m - 1)` for independent standard Gaussians.
3. **Conditional covariance and the law of total covariance**: `condCovMatrix`, symmetry,
   `m`-measurability, orthogonality against zero-conditional-mean vectors, almost-sure PSD via
   rational density, law of total (cross-)covariance, and Loewner monotonicity.
4. **Non-vacuity and sharpness witnesses**: strict Loewner gap on `Fin 2` with `m = ⊥`, explicit
   `m = 1` (`9`) and `m = 2` (`24`) fourth-moment evaluations, and `‖C‖ = 1` under `stdGaussian`.

## Main declarations

- `secondMomentMatrix`, `crossSecondMomentMatrix`, `crossCovMatrix`,
  `crossCovMatrix_self_eq_covMatrix_map`, `secondMomentMatrix_eq_covMatrix_add_outer`,
  `crossSecondMomentMatrix_eq_crossCovMatrix_add_outer`
- `dotProduct_crossSecondMomentMatrix_mulVec`,
  `integral_inner_toEuclideanLin_eq_trace_crossSecondMoment`, `integral_norm_mulVec_sq`,
  `integral_norm_mulVec_sub_sq`, `integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered`
- `posSemidef_secondMomentMatrix`, `posSemidef_fromBlocks_secondMoment`,
  `abs_dotProduct_crossSecondMomentMatrix_mulVec_le`,
  `l2_opNorm_crossSecondMoment_le_of_quad_le`, `l2_opNorm_crossSecondMoment_le_one`
- `integral_quadraticForm_stdGaussian`, `integral_quadraticForm_sq_stdGaussian`,
  `variance_quadraticForm_stdGaussian_eq`, `variance_quadraticForm_stdGaussian`,
  `integral_norm_sq_stdGaussian`, `variance_norm_sq_stdGaussian`,
  `integral_norm_pow_four_stdGaussian`, `integral_sum_mul_sq_of_indep_stdGaussian`,
  `integral_sum_mul_pow_four_of_indep_stdGaussian`
- `condCovMatrix`, `posSemidef_condCovMatrix_ae`,
  `crossSecondMomentMatrix_eq_zero_of_condExp_eq_zero`,
  `law_of_total_crossCovariance`, `law_of_total_covariance`, `posSemidef_covMatrix_sub_condExp`
- `exists_strict_loewner_gap_covMatrix_condExp`, `integral_sum_mul_pow_four_stdGaussian_one`,
  `integral_sum_mul_pow_four_stdGaussian_two`, `l2_opNorm_crossSecondMoment_stdGaussian_eq_one`

## References

* Amirhossein Taghvaei, Bamdad Hosseini, *An Optimal Transport Formulation of Bayes' Law for
  Nonlinear Filtering Algorithms*, arXiv:2203.11869 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Matrix WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator Nat NNReal

namespace ProbabilityTheory

/-! ### Section 1: Cross-covariance and second-moment matrices -/

section SecondMomentDefs

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Raw second-moment matrix `(i, j) ↦ ∫ ω, X ω i * X ω j ∂μ` of a random vector `X`. -/
def secondMomentMatrix (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  fun i j ↦ ∫ ω, X ω i * X ω j ∂μ

theorem secondMomentMatrix_def (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    secondMomentMatrix μ X = fun i j ↦ ∫ ω, X ω i * X ω j ∂μ := rfl

@[simp, grind =]
theorem secondMomentMatrix_apply (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) (i j : ι) :
    secondMomentMatrix μ X i j = ∫ ω, X ω i * X ω j ∂μ := rfl

/-- Raw cross-second-moment matrix `(i, j) ↦ ∫ ω, X ω i * Y ω j ∂μ` of `X` and `Y`. -/
def crossSecondMomentMatrix (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  fun i j ↦ ∫ ω, X ω i * Y ω j ∂μ

theorem crossSecondMomentMatrix_def (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) :
    crossSecondMomentMatrix μ X Y = fun i j ↦ ∫ ω, X ω i * Y ω j ∂μ := rfl

@[simp, grind =]
theorem crossSecondMomentMatrix_apply (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) (i : ι) (j : κ) :
    crossSecondMomentMatrix μ X Y i j = ∫ ω, X ω i * Y ω j ∂μ := rfl

/-- Cross-covariance matrix `(i, j) ↦ cov[X_i, Y_j; μ]` of `X` and `Y`. -/
def crossCovMatrix (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; μ]

theorem crossCovMatrix_def (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) :
    crossCovMatrix μ X Y = fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; μ] := rfl

@[simp, grind =]
theorem crossCovMatrix_apply (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) (i : ι) (j : κ) :
    crossCovMatrix μ X Y i j = cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; μ] := rfl

theorem secondMomentMatrix_eq_crossSecondMomentMatrix_self (μ : Measure Ω)
    (X : Ω → EuclideanSpace ℝ ι) : secondMomentMatrix μ X = crossSecondMomentMatrix μ X X := rfl

@[simp]
theorem crossSecondMomentMatrix_transpose (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) :
    (crossSecondMomentMatrix μ X Y)ᵀ = crossSecondMomentMatrix μ Y X := by
  ext j i; simp only [transpose_apply, crossSecondMomentMatrix_apply, mul_comm]

@[simp]
theorem secondMomentMatrix_transpose (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    (secondMomentMatrix μ X)ᵀ = secondMomentMatrix μ X := crossSecondMomentMatrix_transpose μ X X

/-- A raw second-moment matrix is Hermitian (symmetric over `ℝ`). -/
theorem isHermitian_secondMomentMatrix (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    (secondMomentMatrix μ X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (secondMomentMatrix_transpose μ X)

@[simp]
theorem crossCovMatrix_transpose (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι)
    (Y : Ω → EuclideanSpace ℝ κ) : (crossCovMatrix μ X Y)ᵀ = crossCovMatrix μ Y X := by
  ext j i; simp only [transpose_apply, crossCovMatrix_apply, covariance_comm]

@[simp]
theorem secondMomentMatrix_zero (μ : Measure Ω) :
    secondMomentMatrix μ (0 : Ω → EuclideanSpace ℝ ι) = 0 := by ext i j; simp

@[simp]
theorem crossSecondMomentMatrix_zero_left (μ : Measure Ω) (Y : Ω → EuclideanSpace ℝ κ) :
    crossSecondMomentMatrix μ (0 : Ω → EuclideanSpace ℝ ι) Y = 0 := by ext i j; simp

@[simp]
theorem crossSecondMomentMatrix_zero_right (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ ι) :
    crossSecondMomentMatrix μ X (0 : Ω → EuclideanSpace ℝ κ) = 0 := by ext i j; simp

/-- Almost-everywhere equal random vectors have the same cross-second-moment matrix. -/
theorem crossSecondMomentMatrix_congr_ae {μ : Measure Ω}
    {X X' : Ω → EuclideanSpace ℝ ι} {Y Y' : Ω → EuclideanSpace ℝ κ}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    crossSecondMomentMatrix μ X Y = crossSecondMomentMatrix μ X' Y' := by
  ext i j; exact integral_congr_ae (by filter_upwards [hX, hY] with ω h1 h2; rw [h1, h2])

theorem secondMomentMatrix_congr_ae {μ : Measure Ω} {X X' : Ω → EuclideanSpace ℝ ι}
    (hX : X =ᵐ[μ] X') : secondMomentMatrix μ X = secondMomentMatrix μ X' :=
  crossSecondMomentMatrix_congr_ae hX hX

theorem crossCovMatrix_congr_ae {μ : Measure Ω}
    {X X' : Ω → EuclideanSpace ℝ ι} {Y Y' : Ω → EuclideanSpace ℝ κ}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') : crossCovMatrix μ X Y = crossCovMatrix μ X' Y' := by
  ext i j
  exact TauCeti.covariance_congr_ae
    (by filter_upwards [hX] with ω hω; exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hω)
    (by filter_upwards [hY] with ω hω; exact congrArg (fun v : EuclideanSpace ℝ κ ↦ v j) hω)

private lemma memLp_coord [Fintype ι] {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (i : ι) : MemLp (fun ω ↦ X ω i) 2 μ := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

private lemma integrable_coord_mul [Fintype ι] [Fintype κ] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (i : ι) (j : κ) :
    Integrable (fun ω ↦ X ω i * Y ω j) μ := (memLp_coord hX i).integrable_mul (memLp_coord hY j)

private lemma memLp_dotProduct [Fintype ι] {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : MemLp X 2 μ) (u : ι → ℝ) : MemLp (fun ω ↦ u ⬝ᵥ (X ω).ofLp) 2 μ := by
  have h := (innerSL ℝ (toLp 2 u)).comp_memLp' hX
  rwa [show (⇑(innerSL ℝ (toLp 2 u)) ∘ X) = fun ω ↦ u ⬝ᵥ (X ω).ofLp from
    funext fun ω ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]] at h

/-- The self cross-covariance matrix agrees with `TauCeti.covMatrix (μ.map X)`. -/
theorem crossCovMatrix_self_eq_covMatrix_map [Finite ι] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : AEMeasurable X μ) :
    crossCovMatrix μ X X = TauCeti.covMatrix (μ.map X) := by
  have := Fintype.ofFinite ι; ext i j
  rw [crossCovMatrix_apply, TauCeti.covMatrix_apply]
  exact (covariance_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable hX).symm

/-- Parallel-axis (Steiner) identity: `E[X Yᵀ] = Cov(X, Y) + E[X] E[Y]ᵀ`. -/
theorem crossSecondMomentMatrix_eq_crossCovMatrix_add_outer [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossSecondMomentMatrix μ X Y =
      crossCovMatrix μ X Y + Matrix.vecMulVec (∫ ω, X ω ∂μ).ofLp (∫ ω, Y ω ∂μ).ofLp := by
  ext i j
  have hmX : (∫ ω, X ω ∂μ).ofLp i = ∫ ω, (X ω).ofLp i ∂μ := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hX.integrable one_le_two)).symm
  have hmY : (∫ ω, Y ω ∂μ).ofLp j = ∫ ω, (Y ω).ofLp j ∂μ := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hY.integrable one_le_two)).symm
  simp only [crossSecondMomentMatrix_apply, Matrix.add_apply, crossCovMatrix_apply,
    Matrix.vecMulVec_apply, covariance_eq_sub (memLp_coord hX i) (memLp_coord hY j), hmX, hmY]
  change ∫ ω, X ω i * Y ω j ∂μ = (∫ ω, X ω i * Y ω j ∂μ) - _ + _; ring

/-- Parallel-axis (Steiner) identity: `E[X Xᵀ] = Cov(X) + E[X] E[X]ᵀ`. -/
theorem secondMomentMatrix_eq_covMatrix_add_outer [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    secondMomentMatrix μ X =
      TauCeti.covMatrix (μ.map X) + Matrix.vecMulVec (∫ ω, X ω ∂μ).ofLp (∫ ω, X ω ∂μ).ofLp := by
  rw [secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    crossSecondMomentMatrix_eq_crossCovMatrix_add_outer hX hX,
    crossCovMatrix_self_eq_covMatrix_map hX.aestronglyMeasurable.aemeasurable]

end SecondMomentDefs

/-! ### Bilinear trace expansions, centering, and operator-norm bounds -/

section BilinearAndBounds

variable {Ω ι κ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma dotProduct_ofLp_self {α : Type*} [Fintype α] (x : EuclideanSpace ℝ α) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

/-- Bilinear form evaluation of the cross-second-moment matrix against `u` and `v`. -/
theorem dotProduct_crossSecondMomentMatrix_mulVec [Fintype ι] [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (u : ι → ℝ) (v : κ → ℝ) :
    u ⬝ᵥ crossSecondMomentMatrix μ X Y *ᵥ v =
      ∫ ω, (u ⬝ᵥ (X ω).ofLp) * (v ⬝ᵥ (Y ω).ofLp) ∂μ := by
  have hint (p : ι × κ) : Integrable (fun ω ↦ u p.1 * v p.2 * (X ω p.1 * Y ω p.2)) μ :=
    (integrable_coord_mul hX hY p.1 p.2).const_mul _
  have hpt (ω : Ω) : (u ⬝ᵥ (X ω).ofLp) * (v ⬝ᵥ (Y ω).ofLp) =
      ∑ p : ι × κ, u p.1 * v p.2 * (X ω p.1 * Y ω p.2) := by
    simp only [Fintype.sum_prod_type, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt, integral_finsetSum _ fun p _ ↦ hint p, integral_const_mul]
  simp only [Fintype.sum_prod_type, dotProduct, mulVec, crossSecondMomentMatrix_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form evaluation of the raw second-moment matrix. -/
theorem dotProduct_secondMomentMatrix_mulVec [Fintype ι]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (u : ι → ℝ) :
    u ⬝ᵥ secondMomentMatrix μ X *ᵥ u = ∫ ω, (u ⬝ᵥ (X ω).ofLp) ^ 2 ∂μ := by
  simpa only [secondMomentMatrix_eq_crossSecondMomentMatrix_self, sq] using
    dotProduct_crossSecondMomentMatrix_mulVec hX hX u u

private lemma dotProduct_crossSecondMoment_symm [Fintype ι] [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (u : ι → ℝ) (v : κ → ℝ) :
    v ⬝ᵥ crossSecondMomentMatrix μ Y X *ᵥ u = u ⬝ᵥ crossSecondMomentMatrix μ X Y *ᵥ v := by
  rw [dotProduct_crossSecondMomentMatrix_mulVec hY hX v u,
    dotProduct_crossSecondMomentMatrix_mulVec hX hY u v]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Expected inner product of linear images of two square-integrable random vectors as a trace. -/
theorem integral_inner_toEuclideanLin_eq_trace_crossSecondMoment
    [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (L : Matrix τ ι ℝ) (M : Matrix τ κ ℝ) :
    ∫ ω, ⟪L.toEuclideanLin (X ω), M.toEuclideanLin (Y ω)⟫_ℝ ∂μ =
      (Lᵀ * M * crossSecondMomentMatrix μ Y X).trace := by
  have hint (p : ι × κ × τ) :
      Integrable (fun ω ↦ L p.2.2 p.1 * M p.2.2 p.2.1 * (Y ω p.2.1 * X ω p.1)) μ :=
    (integrable_coord_mul hY hX p.2.1 p.1).const_mul _
  have hpt (ω : Ω) : ⟪L.toEuclideanLin (X ω), M.toEuclideanLin (Y ω)⟫_ℝ =
      ∑ p : ι × κ × τ, L p.2.2 p.1 * M p.2.2 p.2.1 * (Y ω p.2.1 * X ω p.1) := by
    simp only [Fintype.sum_prod_type, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    calc
      ∑ t, (∑ k, M t k * Y ω k) * (∑ i, L t i * X ω i)
          = ∑ t, ∑ i, ∑ k, L t i * M t k * (Y ω k * X ω i) :=
            Finset.sum_congr rfl fun t _ ↦ by
              rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i, ∑ t, ∑ k, L t i * M t k * (Y ω k * X ω i) := Finset.sum_comm
      _ = ∑ i, ∑ k, ∑ t, L t i * M t k * (Y ω k * X ω i) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [hpt, integral_finsetSum _ fun p _ ↦ hint p, integral_const_mul]
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, crossSecondMomentMatrix_apply, Finset.sum_mul]

/-- Expected squared norm of a linear image of a square-integrable random vector as a trace. -/
theorem integral_norm_mulVec_sq [Fintype ι] [Fintype τ] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (L : Matrix τ ι ℝ) :
    ∫ ω, ‖L.toEuclideanLin (X ω)‖ ^ 2 ∂μ = (Lᵀ * L * secondMomentMatrix μ X).trace := by
  simpa only [real_inner_self_eq_norm_sq, secondMomentMatrix_eq_crossSecondMomentMatrix_self] using
    integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hX hX L L

/-- Expected squared distance between linear images of two square-integrable random vectors
expressed via traces of their second-moment and cross-second-moment matrices. -/
theorem integral_norm_mulVec_sub_sq [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (L : Matrix τ ι ℝ) (M : Matrix τ κ ℝ) :
    ∫ ω, ‖L.toEuclideanLin (X ω) - M.toEuclideanLin (Y ω)‖ ^ 2 ∂μ =
      (Lᵀ * L * secondMomentMatrix μ X).trace + (Mᵀ * M * secondMomentMatrix μ Y).trace -
        2 * (Lᵀ * M * crossSecondMomentMatrix μ Y X).trace := by
  have hLX : MemLp (fun ω ↦ L.toEuclideanLin (X ω)) 2 μ :=
    L.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  have hMY : MemLp (fun ω ↦ M.toEuclideanLin (Y ω)) 2 μ :=
    M.toEuclideanLin.toContinuousLinearMap.comp_memLp' hY
  have h1 : Integrable (fun ω ↦ ‖L.toEuclideanLin (X ω)‖ ^ 2) μ := hLX.norm.integrable_sq
  have h2 : Integrable (fun ω ↦ ‖M.toEuclideanLin (Y ω)‖ ^ 2) μ := hMY.norm.integrable_sq
  have h12 : Integrable (fun ω ↦ 2 * ⟪L.toEuclideanLin (X ω), M.toEuclideanLin (Y ω)⟫_ℝ) μ :=
    ((hLX.norm.integrable_mul hMY.norm).mono'
      (hLX.aestronglyMeasurable.inner hMY.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)).const_mul 2
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦ norm_sub_sq_real _ _),
    integral_add (f := fun ω ↦ ‖L.toEuclideanLin (X ω)‖ ^ 2 -
      2 * ⟪L.toEuclideanLin (X ω), M.toEuclideanLin (Y ω)⟫_ℝ) (h1.sub h12) h2,
    integral_sub h1 h12, integral_const_mul, integral_norm_mulVec_sq hX L,
    integral_norm_mulVec_sq hY M,
    integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hX hY L M]
  ring

/-- Centering identity in any complete real inner product space: on a probability space,
`E[‖X - Y‖²] = ‖E[X] - E[Y]‖² + E[‖(X - E[X]) - (Y - E[Y])‖²]`. -/
theorem integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure μ] {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂μ =
      ‖(∫ ω, X ω ∂μ) - (∫ ω, Y ω ∂μ)‖ ^ 2 +
        ∫ ω, ‖(X ω - ∫ ω', X ω' ∂μ) - (Y ω - ∫ ω', Y ω' ∂μ)‖ ^ 2 ∂μ := by
  set mX := ∫ ω, X ω ∂μ; set mY := ∫ ω, Y ω ∂μ
  set Z : Ω → E := fun ω ↦ (X ω - mX) - (Y ω - mY)
  have hZ : MemLp Z 2 μ := (hX.sub (memLp_const mX)).sub (hY.sub (memLp_const mY))
  have hZ1 : Integrable Z μ := hZ.integrable one_le_two
  have hZsq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := hZ.norm.integrable_sq
  have hlin : Integrable (fun ω ↦ 2 * ⟪Z ω, mX - mY⟫_ℝ) μ :=
    (hZ1.inner_const (mX - mY)).const_mul 2
  have hZmean : ∫ ω, Z ω ∂μ = 0 := by
    have hc (f : Ω → E) (hf : Integrable f μ) : ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ∂μ = 0 := by
      rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    change ∫ ω, ((X ω - mX) - (Y ω - mY)) ∂μ = 0
    rw [integral_sub (f := fun ω ↦ X ω - mX) (g := fun ω ↦ Y ω - mY)
      ((hX.integrable one_le_two).sub (integrable_const _))
      ((hY.integrable one_le_two).sub (integrable_const _)),
      hc X (hX.integrable one_le_two), hc Y (hY.integrable one_le_two), sub_self]
  have hcross : ∫ ω, ⟪Z ω, mX - mY⟫_ℝ ∂μ = 0 := by
    simp_rw [real_inner_comm (mX - mY)]; rw [integral_inner hZ1, hZmean, inner_zero_right]
  have hpt (ω : Ω) : ‖X ω - Y ω‖ ^ 2 =
      (‖Z ω‖ ^ 2 + 2 * ⟪Z ω, mX - mY⟫_ℝ) + ‖mX - mY‖ ^ 2 := by
    rw [show X ω - Y ω = Z ω + (mX - mY) by simp only [Z]; abel, norm_add_sq_real]
  rw [integral_congr_ae (Eventually.of_forall hpt),
    integral_add (f := fun ω ↦ ‖Z ω‖ ^ 2 + 2 * ⟪Z ω, mX - mY⟫_ℝ) (hZsq.add hlin)
      (integrable_const _), integral_add hZsq hlin, integral_const_mul, hcross, integral_const,
    probReal_univ, one_smul]
  ring

/-- The raw second-moment matrix of any square-integrable random vector is PSD. -/
theorem posSemidef_secondMomentMatrix [Fintype ι]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) : (secondMomentMatrix μ X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_secondMomentMatrix μ X) fun u ↦ ?_
  simp only [star_trivial]; rw [dotProduct_secondMomentMatrix_mulVec hX u]
  exact integral_nonneg fun _ ↦ sq_nonneg _

private lemma star_dotProduct_fromBlocks_mulVec [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (C : Matrix κ ι ℝ) (D : Matrix κ κ ℝ) (z : ι ⊕ κ → ℝ) :
    star z ⬝ᵥ Matrix.fromBlocks A B C D *ᵥ z =
      (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inl) ⬝ᵥ B *ᵥ (z ∘ Sum.inr) +
        (z ∘ Sum.inr) ⬝ᵥ C *ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
  simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Function.comp_apply, mul_add,
    Finset.sum_add_distrib]; ring

/-- The joint `2 × 2` block second-moment matrix of `X` and `Y` is positive semidefinite. -/
theorem posSemidef_fromBlocks_secondMoment [Fintype ι] [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (Matrix.fromBlocks (secondMomentMatrix μ X) (crossSecondMomentMatrix μ X Y)
      (crossSecondMomentMatrix μ Y X) (secondMomentMatrix μ Y)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      secondMomentMatrix_transpose, secondMomentMatrix_transpose,
      crossSecondMomentMatrix_transpose, crossSecondMomentMatrix_transpose]
  · set u : ι → ℝ := z ∘ Sum.inl; set v : κ → ℝ := z ∘ Sum.inr
    have huX : Integrable (fun ω ↦ (u ⬝ᵥ (X ω).ofLp) ^ 2) μ := (memLp_dotProduct hX u).integrable_sq
    have hvY : Integrable (fun ω ↦ (v ⬝ᵥ (Y ω).ofLp) ^ 2) μ := (memLp_dotProduct hY v).integrable_sq
    have huv : Integrable (fun ω ↦ 2 * ((u ⬝ᵥ (X ω).ofLp) * (v ⬝ᵥ (Y ω).ofLp))) μ :=
      ((memLp_dotProduct hX u).integrable_mul (memLp_dotProduct hY v) :
        Integrable (fun ω ↦ (u ⬝ᵥ (X ω).ofLp) * (v ⬝ᵥ (Y ω).ofLp)) μ).const_mul 2
    rw [star_dotProduct_fromBlocks_mulVec, dotProduct_crossSecondMoment_symm hX hY u v,
      dotProduct_secondMomentMatrix_mulVec hX u, dotProduct_secondMomentMatrix_mulVec hY v,
      dotProduct_crossSecondMomentMatrix_mulVec hX hY u v]
    have hnn : 0 ≤ ∫ ω, (u ⬝ᵥ (X ω).ofLp + v ⬝ᵥ (Y ω).ofLp) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsq (ω : Ω) : (u ⬝ᵥ (X ω).ofLp + v ⬝ᵥ (Y ω).ofLp) ^ 2 =
        ((u ⬝ᵥ (X ω).ofLp) ^ 2 + 2 * ((u ⬝ᵥ (X ω).ofLp) * (v ⬝ᵥ (Y ω).ofLp))) +
          (v ⬝ᵥ (Y ω).ofLp) ^ 2 := by ring
    rw [integral_congr_ae (Eventually.of_forall hsq),
      integral_add (f := fun ω ↦ (u ⬝ᵥ (X ω).ofLp) ^ 2 +
        2 * ((u ⬝ᵥ (X ω).ofLp) * (v ⬝ᵥ (Y ω).ofLp))) (huX.add huv) hvY,
      integral_add (f := fun ω ↦ (u ⬝ᵥ (X ω).ofLp) ^ 2) huX huv, integral_const_mul] at hnn
    linarith

private lemma abs_le_sqrt_mul_sqrt_of_quad_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (h : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c) : |b| ≤ √a * √c := by
  have hsq : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb0 : b = 0 := by
        by_contra hb
        have := h (-(c + 1) / (2 * b))
        rw [show (-(c + 1) / (2 * b)) ^ 2 * 0 + 2 * (-(c + 1) / (2 * b)) * b + c = -1 by
          field_simp [hb]; ring] at this; linarith
      simp [hb0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hmin := h (-b / a)
      rw [show (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a by
        field_simp [ha0]; ring, div_nonneg_iff] at hmin
      rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

/-- Matrix Cauchy–Schwarz inequality for `crossSecondMomentMatrix μ X Y`. -/
theorem abs_dotProduct_crossSecondMomentMatrix_mulVec_le [Fintype ι] [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (u : ι → ℝ) (v : κ → ℝ) :
    |u ⬝ᵥ crossSecondMomentMatrix μ X Y *ᵥ v| ≤
      √(u ⬝ᵥ secondMomentMatrix μ X *ᵥ u) * √(v ⬝ᵥ secondMomentMatrix μ Y *ᵥ v) := by
  have ha : 0 ≤ u ⬝ᵥ secondMomentMatrix μ X *ᵥ u := by
    simpa only [star_trivial] using (posSemidef_secondMomentMatrix hX).dotProduct_mulVec_nonneg u
  refine abs_le_sqrt_mul_sqrt_of_quad_nonneg ha fun t ↦ ?_
  have hq := (posSemidef_fromBlocks_secondMoment hX hY).dotProduct_mulVec_nonneg
    (Sum.elim (t • u) v)
  rw [star_dotProduct_fromBlocks_mulVec,
    show Sum.elim (t • u) v ∘ Sum.inl = t • u from funext fun _ ↦ rfl,
    show Sum.elim (t • u) v ∘ Sum.inr = v from funext fun _ ↦ rfl,
    smul_dotProduct, mulVec_smul, dotProduct_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_crossSecondMoment_symm hX hY u v] at hq
  linarith

/-- Operator-norm bound on `crossSecondMomentMatrix μ X Y` from marginal quadratic bounds. -/
theorem l2_opNorm_crossSecondMoment_le_of_quad_le [Fintype ι] [Fintype κ] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) {cX cY : ℝ} (hcX : 0 ≤ cX) (hcY : 0 ≤ cY)
    (hSX : ∀ u : ι → ℝ, u ⬝ᵥ secondMomentMatrix μ X *ᵥ u ≤ cX * (u ⬝ᵥ u))
    (hSY : ∀ v : κ → ℝ, v ⬝ᵥ secondMomentMatrix μ Y *ᵥ v ≤ cY * (v ⬝ᵥ v)) :
    ‖crossSecondMomentMatrix μ X Y‖ ≤ √cX * √cY := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w : EuclideanSpace ℝ ι := (crossSecondMomentMatrix μ X Y).toEuclideanLin v
  change ‖w‖ ≤ √cX * √cY * ‖v‖
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hcs := abs_dotProduct_crossSecondMomentMatrix_mulVec_le hX hY w.ofLp v.ofLp
    rw [show w.ofLp ⬝ᵥ crossSecondMomentMatrix μ X Y *ᵥ v.ofLp = ‖w‖ ^ 2 from
      dotProduct_ofLp_self w, abs_of_nonneg (sq_nonneg ‖w‖)] at hcs
    have h1 := (Real.sqrt_le_sqrt (hSX w.ofLp)).trans_eq (by
      rw [dotProduct_ofLp_self w, Real.sqrt_mul hcX, Real.sqrt_sq (norm_nonneg w)])
    have h2 := (Real.sqrt_le_sqrt (hSY v.ofLp)).trans_eq (by
      rw [dotProduct_ofLp_self v, Real.sqrt_mul hcY, Real.sqrt_sq (norm_nonneg v)])
    exact le_of_mul_le_mul_left (by
      calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq ‖w‖).symm
        _ ≤ (√cX * ‖w‖) * (√cY * ‖v‖) :=
            hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity))
        _ = ‖w‖ * (√cX * √cY * ‖v‖) := by ring) (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw))

private lemma dotProduct_mulVec_le_of_one_sub_posSemidef {α : Type*} [Fintype α] [DecidableEq α]
    {S : Matrix α α ℝ} (hS : (1 - S).PosSemidef) (u : α → ℝ) :
    u ⬝ᵥ S *ᵥ u ≤ 1 * (u ⬝ᵥ u) := by
  have h := hS.dotProduct_mulVec_nonneg u
  simp only [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub] at h; linarith

/-- Contraction bound in `ℓ²` operator norm: if `1 - S_X` and `1 - S_Y` are positive semidefinite,
then `‖crossSecondMomentMatrix μ X Y‖ ≤ 1`. -/
theorem l2_opNorm_crossSecondMoment_le_one [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hSX : (1 - secondMomentMatrix μ X).PosSemidef)
    (hSY : (1 - secondMomentMatrix μ Y).PosSemidef) :
    ‖crossSecondMomentMatrix μ X Y‖ ≤ 1 := by
  simpa using l2_opNorm_crossSecondMoment_le_of_quad_le hX hY zero_le_one zero_le_one
    (dotProduct_mulVec_le_of_one_sub_posSemidef hSX)
    (dotProduct_mulVec_le_of_one_sub_posSemidef hSY)

end BilinearAndBounds

/-! ### Section 2: Gaussian fourth-moment and quadratic-form variance identities -/

section GaussianQuadraticForms

variable {ι : Type*} [Fintype ι]

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) from rfl,
    show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) from rfl,
    ← ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1; norm_num

private lemma quadForm_eq_double_sum [DecidableEq ι] (A : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι) : ⟪g, A.toEuclideanLin g⟫_ℝ = ∑ i, ∑ j, A i j * (g i * g j) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma memLp_coord_stdGaussian (k : ι) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun g : EuclideanSpace ℝ ι ↦ g k) p (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa only [EuclideanSpace.coe_proj] using
    IsGaussian.memLp_dual (stdGaussian (EuclideanSpace ℝ ι))
      (EuclideanSpace.proj (𝕜 := ℝ) k) p hp

private lemma covMatrix_stdGaussian [DecidableEq ι] :
    TauCeti.covMatrix (stdGaussian (EuclideanSpace ℝ ι)) = 1 := by
  rw [← multivariateGaussian_zero_one]
  ext i j
  rw [TauCeti.covMatrix_apply]
  exact covariance_eval_multivariateGaussian Matrix.PosSemidef.one i j

/-- Mean of a quadratic form `g ↦ ⟪g, A.toEuclideanLin g⟫_ℝ` under `stdGaussian`, for an
arbitrary (not necessarily symmetric) matrix `A`. -/
theorem integral_quadraticForm_stdGaussian [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∫ g : EuclideanSpace ℝ ι, ⟪g, A.toEuclideanLin g⟫_ℝ ∂stdGaussian (EuclideanSpace ℝ ι) =
      A.trace := by
  have h := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
    (stdGaussian (EuclideanSpace ℝ ι)) IsGaussian.memLp_two_id A
  simp only [integral_id_stdGaussian, sub_zero, covMatrix_stdGaussian, Matrix.mul_one] at h
  simpa only [real_inner_comm] using h

/-- Second raw moment of a quadratic form `g ↦ ⟪g, A.toEuclideanLin g⟫_ℝ` under
`stdGaussian (EuclideanSpace ℝ ι)`, via Isserlis' fourth-moment formula. -/
theorem integral_quadraticForm_sq_stdGaussian [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∫ g : EuclideanSpace ℝ ι, ⟪g, A.toEuclideanLin g⟫_ℝ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      A.trace ^ 2 + (Aᵀ * A).trace + (A * A).trace := by
  have := holderTriple_four_four_two
  have hpair (i j : ι) : MemLp (fun g : EuclideanSpace ℝ ι ↦ g i * g j) 2
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (memLp_coord_stdGaussian i 4 (by simp)).mul (memLp_coord_stdGaussian j 4 (by simp))
  have hint (p : (ι × ι) × (ι × ι)) : Integrable (fun g : EuclideanSpace ℝ ι ↦
      A p.1.1 p.1.2 * A p.2.1 p.2.2 * (g p.1.1 * g p.1.2 * g p.2.1 * g p.2.2))
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    (((hpair p.1.1 p.1.2).integrable_mul (hpair p.2.1 p.2.2)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)).const_mul _
  have hpt (g : EuclideanSpace ℝ ι) : ⟪g, A.toEuclideanLin g⟫_ℝ ^ 2 =
      ∑ p : (ι × ι) × (ι × ι),
        A p.1.1 p.1.2 * A p.2.1 p.2.2 * (g p.1.1 * g p.1.2 * g p.2.1 * g p.2.2) := by
    simp only [Fintype.sum_prod_type]
    rw [quadForm_eq_double_sum, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hisserlis (i j k l : ι) :
      ∫ g : EuclideanSpace ℝ ι, g i * g j * g k * g l ∂stdGaussian (EuclideanSpace ℝ ι) =
        (1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l +
          (1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l +
          (1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k := by
    rw [← multivariateGaussian_zero_one]
    exact TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian
      Matrix.PosSemidef.one i j k l
  simp_rw [hpt, integral_finsetSum _ fun p _ ↦ hint p, integral_const_mul, hisserlis,
    Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i, ∑ j, ∑ k, ∑ l,
      A i j * A k l * ((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l)) = A.trace ^ 2 := by
    simp_rw [show ∀ i j k l : ι,
      A i j * A k l * ((1 : Matrix ι ι ℝ) i j * (1 : Matrix ι ι ℝ) k l) =
        (A i j * (1 : Matrix ι ι ℝ) i j) * (A k l * (1 : Matrix ι ι ℝ) k l) from
      fun _ _ _ _ ↦ by ring, ← Finset.mul_sum, ← Finset.sum_mul]
    simp [Matrix.one_apply, Matrix.trace, Matrix.diag_apply, sq]
  have h2 : (∑ i, ∑ j, ∑ k, ∑ l,
      A i j * A k l * ((1 : Matrix ι ι ℝ) i k * (1 : Matrix ι ι ℝ) j l)) = (Aᵀ * A).trace := by
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  have h3 : (∑ i, ∑ j, ∑ k, ∑ l,
      A i j * A k l * ((1 : Matrix ι ι ℝ) i l * (1 : Matrix ι ι ℝ) j k)) = (A * A).trace := by
    simp [Matrix.one_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [h1, h2, h3]

/-- General variance formula for a quadratic form under `stdGaussian` without symmetry:
`Var[⟪g, A g⟫] = tr(Aᵀ A) + tr(A²)`. -/
theorem variance_quadraticForm_stdGaussian_eq [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Var[fun g : EuclideanSpace ℝ ι ↦ ⟪g, A.toEuclideanLin g⟫_ℝ;
      stdGaussian (EuclideanSpace ℝ ι)] = (Aᵀ * A).trace + (A * A).trace := by
  have hmem : MemLp (fun g : EuclideanSpace ℝ ι ↦ ⟪g, A.toEuclideanLin g⟫_ℝ) 2
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    have := holderTriple_four_four_two
    rw [show (fun g : EuclideanSpace ℝ ι ↦ ⟪g, A.toEuclideanLin g⟫_ℝ) =
        fun g ↦ ∑ i, ∑ j, A i j * (g i * g j) from funext (quadForm_eq_double_sum A)]
    exact memLp_finsetSum _ fun i _ ↦ memLp_finsetSum _ fun j _ ↦
      ((memLp_coord_stdGaussian i 4 (by simp)).mul
        (memLp_coord_stdGaussian j 4 (by simp))).const_mul _
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply, integral_quadraticForm_sq_stdGaussian,
    integral_quadraticForm_stdGaussian]; ring

/-- Variance of a symmetric quadratic form under `stdGaussian`: `Var[⟪g, A g⟫] = 2 * tr(A * A)`. -/
theorem variance_quadraticForm_stdGaussian [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) :
    Var[fun g : EuclideanSpace ℝ ι ↦ ⟪g, A.toEuclideanLin g⟫_ℝ;
      stdGaussian (EuclideanSpace ℝ ι)] = 2 * (A * A).trace := by
  rw [variance_quadraticForm_stdGaussian_eq, Matrix.isHermitian_iff_isSymm.mp hA]; ring

/-- Expected squared Euclidean norm of a standard Gaussian vector equals the dimension. -/
theorem integral_norm_sq_stdGaussian :
    ∫ g : EuclideanSpace ℝ ι, ‖g‖ ^ 2 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (Fintype.card ι : ℝ) := by
  classical
  simpa [real_inner_self_eq_norm_sq] using integral_quadraticForm_stdGaussian (ι := ι) 1

/-- Variance of the squared Euclidean norm of a standard Gaussian vector equals `2 * card ι`. -/
theorem variance_norm_sq_stdGaussian :
    Var[fun g : EuclideanSpace ℝ ι ↦ ‖g‖ ^ 2; stdGaussian (EuclideanSpace ℝ ι)] =
      2 * (Fintype.card ι : ℝ) := by
  classical
  simpa [real_inner_self_eq_norm_sq] using
    variance_quadraticForm_stdGaussian (ι := ι) (A := 1) Matrix.isHermitian_one

/-- Fourth moment of the Euclidean norm of a standard Gaussian vector:
`E[‖g‖⁴] = (card ι)² + 2 * card ι`. -/
theorem integral_norm_pow_four_stdGaussian :
    ∫ g : EuclideanSpace ℝ ι, ‖g‖ ^ 4 ∂stdGaussian (EuclideanSpace ℝ ι) =
      (Fintype.card ι : ℝ) ^ 2 + 2 * (Fintype.card ι : ℝ) := by
  classical
  have h := integral_quadraticForm_sq_stdGaussian (ι := ι) 1
  simp_rw [show ∀ g : EuclideanSpace ℝ ι, ⟪g, (1 : Matrix ι ι ℝ).toEuclideanLin g⟫_ℝ ^ 2 =
      ‖g‖ ^ 4 from fun g ↦ by
        rw [show (1 : Matrix ι ι ℝ).toEuclideanLin g = g from by
          ext i; simp [Matrix.toEuclideanLin], real_inner_self_eq_norm_sq]; ring] at h
  simp only [Matrix.trace_one, Matrix.transpose_one, Matrix.one_mul] at h; linarith

end GaussianQuadraticForms

section IndepGaussianInnerProduct

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integral_inner_even_pow_stdGaussian {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin m), ⟪y, x⟫_ℝ ^ (2 * k) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) =
      (‖y‖ ^ 2) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) := by
  have h := IsGaussian.integral_pow_two_mul_sub_dual (stdGaussian (EuclideanSpace ℝ (Fin m)))
    (innerSL ℝ y) k
  simp only [id_eq, integral_id_stdGaussian, sub_zero, innerSL_apply_apply] at h
  have hcov : covarianceBilinDual (stdGaussian (EuclideanSpace ℝ (Fin m)))
      (innerSL ℝ y) (innerSL ℝ y) = ‖y‖ ^ 2 := by
    rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id, variance_dual_stdGaussian]
    exact congrArg (· ^ 2) ((InnerProductSpace.toDualMap ℝ _).norm_map y)
  rwa [hcov] at h

private lemma integral_sum_mul_even_pow_of_indep_stdGaussian {m : ℕ} [IsProbabilityMeasure μ]
    {u v : Ω → Fin m → ℝ} (huv : IndepFun u v μ)
    (hu : HasLaw u (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) μ)
    (hv : HasLaw v (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) μ) (k : ℕ) :
    ∫ ω, (∑ i : Fin m, u ω i * v ω i) ^ (2 * k) ∂μ =
      ((2 * k - 1 : ℕ)‼ : ℝ) *
        ∫ y : EuclideanSpace ℝ (Fin m), (‖y‖ ^ 2) ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  set γ : Measure (EuclideanSpace ℝ (Fin m)) := stdGaussian (EuclideanSpace ℝ (Fin m))
  have htoLp : Measurable (toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) := by fun_prop
  have hprod_map : μ.map (fun ω ↦ (toLp 2 (u ω), toLp 2 (v ω))) = γ.prod γ := by
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable).mp huv
    rw [hu.map_eq, hv.map_eq] at hmap
    change μ.map ((Prod.map (toLp 2) (toLp 2)) ∘ (fun ω ↦ (u ω, v ω))) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (htoLp.prodMap htoLp).aemeasurable
      (hu.aemeasurable.prodMk hv.aemeasurable), hmap, ← Measure.map_prod_map _ _ htoLp htoLp,
      map_pi_eq_stdGaussian]
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ⟪p.2, p.1⟫_ℝ ^ (2 * k)) :=
    (continuous_inner.comp (continuous_snd.prodMk continuous_fst)).pow (2 * k)
  have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ↦
      ⟪p.2, p.1⟫_ℝ ^ (2 * k)) (γ.prod γ) := by
    have hnorm : Integrable (fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ (2 * k)) γ := by
      by_cases hk : k = 0
      · subst hk; simp
      · simpa [id_eq] using (IsGaussian.memLp_id γ ((2 * k : ℕ) : ℝ≥0∞)
          (ENNReal.natCast_ne_top _)).integrable_norm_pow (by positivity : 2 * k ≠ 0)
    refine (hnorm.mul_prod hnorm).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Even.pow_nonneg (even_two_mul k) _)]
    calc ⟪p.2, p.1⟫_ℝ ^ (2 * k) = |⟪p.2, p.1⟫_ℝ| ^ (2 * k) := by rw [pow_mul, ← sq_abs, ← pow_mul]
      _ ≤ (‖p.2‖ * ‖p.1‖) ^ (2 * k) :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p.2 p.1) _
      _ = ‖p.1‖ ^ (2 * k) * ‖p.2‖ ^ (2 * k) := by rw [mul_pow, mul_comm]
  have hpair : AEMeasurable (fun ω ↦ (toLp 2 (u ω), toLp 2 (v ω))) μ :=
    (htoLp.prodMap htoLp).comp_aemeasurable (hu.aemeasurable.prodMk hv.aemeasurable)
  calc
    ∫ ω, (∑ i : Fin m, u ω i * v ω i) ^ (2 * k) ∂μ
        = ∫ ω, ⟪toLp 2 (v ω), toLp 2 (u ω)⟫_ℝ ^ (2 * k) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [PiLp.inner_apply])
    _ = ∫ p, ⟪p.2, p.1⟫_ℝ ^ (2 * k) ∂(γ.prod γ) := by
          rw [← hprod_map, integral_map hpair hcont.aestronglyMeasurable]
    _ = ∫ y, (‖y‖ ^ 2) ^ k * ((2 * k - 1 : ℕ)‼ : ℝ) ∂γ := by
          rw [integral_prod_symm _ hint_prod]
          exact integral_congr_ae (Eventually.of_forall fun y ↦
            integral_inner_even_pow_stdGaussian y k)
    _ = ((2 * k - 1 : ℕ)‼ : ℝ) * ∫ y, (‖y‖ ^ 2) ^ k ∂γ := by rw [integral_mul_const, mul_comm]

/-- Second moment of the inner product of two independent standard real Gaussian vectors:
`E[(∑ i, u i * v i)²] = m`. -/
theorem integral_sum_mul_sq_of_indep_stdGaussian {m : ℕ} [IsProbabilityMeasure μ]
    {u v : Ω → Fin m → ℝ} (huv : IndepFun u v μ)
    (hu : HasLaw u (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) μ)
    (hv : HasLaw v (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) μ) :
    ∫ ω, (∑ i : Fin m, u ω i * v ω i) ^ 2 ∂μ = (m : ℝ) := by
  have h := integral_sum_mul_even_pow_of_indep_stdGaussian huv hu hv 1
  simp only [mul_one, pow_one] at h
  rw [h, integral_norm_sq_stdGaussian]; simp [Nat.doubleFactorial]

/-- Fourth moment of the inner product of two independent standard real Gaussian vectors:
`E[(∑ i, u i * v i)⁴] = 9 * m + 3 * m * (m - 1)` (`= 3 * m² + 6 * m`). -/
theorem integral_sum_mul_pow_four_of_indep_stdGaussian {m : ℕ} [IsProbabilityMeasure μ]
    {u v : Ω → Fin m → ℝ} (huv : IndepFun u v μ)
    (hu : HasLaw u (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) μ)
    (hv : HasLaw v (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) μ) :
    ∫ ω, (∑ i : Fin m, u ω i * v ω i) ^ 4 ∂μ =
      9 * (m : ℝ) + 3 * (m : ℝ) * ((m : ℝ) - 1) := by
  have h := integral_sum_mul_even_pow_of_indep_stdGaussian huv hu hv 2
  have hdf : (2 * 2 - 1 : ℕ)‼ = 3 := by norm_num [Nat.doubleFactorial]
  rw [show 2 * 2 = 4 from rfl, hdf,
    show (fun y : EuclideanSpace ℝ (Fin m) ↦ (‖y‖ ^ 2) ^ 2) = fun y ↦ ‖y‖ ^ 4 from
      funext fun y ↦ by ring, integral_norm_pow_four_stdGaussian] at h
  simp only [Nat.cast_ofNat, Fintype.card_fin] at h; linarith

end IndepGaussianInnerProduct

/-! ### Section 3: Conditional covariance and the law of total covariance -/

section ConditionalCovariance

variable {Ω ι κ : Type*} {m m₀ : MeasurableSpace Ω}

/-- Conditional covariance matrix of `X` and `Y` given a sub-σ-algebra `m`:
`(ω, i, j) ↦ μ[(X_i - μ[X_i | m]) * (Y_j - μ[Y_j | m]) | m] ω`. -/
def condCovMatrix (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) : Ω → Matrix ι κ ℝ :=
  fun ω i j ↦ μ[fun ω' ↦ (X ω' i - μ[fun z ↦ X z i | m] ω') *
      (Y ω' j - μ[fun z ↦ Y z j | m] ω') | m] ω

theorem condCovMatrix_def (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) :
    condCovMatrix μ m X Y = fun ω i j ↦ μ[fun ω' ↦ (X ω' i - μ[fun z ↦ X z i | m] ω') *
        (Y ω' j - μ[fun z ↦ Y z j | m] ω') | m] ω := rfl

@[simp, grind =]
theorem condCovMatrix_apply (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (ω : Ω) (i : ι) (j : κ) :
    condCovMatrix μ m X Y ω i j = μ[fun ω' ↦ (X ω' i - μ[fun z ↦ X z i | m] ω') *
        (Y ω' j - μ[fun z ↦ Y z j | m] ω') | m] ω := rfl

@[simp]
theorem condCovMatrix_transpose (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) (ω : Ω) :
    (condCovMatrix μ m X Y ω)ᵀ = condCovMatrix μ m Y X ω := by
  ext j i; simp only [transpose_apply, condCovMatrix_apply]
  rw [show (fun ω' ↦ (X ω' i - μ[fun z ↦ X z i | m] ω') * (Y ω' j - μ[fun z ↦ Y z j | m] ω')) =
      (fun ω' ↦ (Y ω' j - μ[fun z ↦ Y z j | m] ω') * (X ω' i - μ[fun z ↦ X z i | m] ω'))
      from funext fun _ ↦ mul_comm _ _]

/-- The self conditional covariance matrix is symmetric (Hermitian) at every `ω`. -/
theorem isHermitian_condCovMatrix (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ ι) (ω : Ω) : (condCovMatrix μ m X X ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (condCovMatrix_transpose μ m X X ω)

/-- The conditional covariance matrix `condCovMatrix μ m X Y` is `m`-measurable. -/
theorem measurable_condCovMatrix (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → EuclideanSpace ℝ ι) (Y : Ω → EuclideanSpace ℝ κ) :
    Measurable[m] (condCovMatrix μ m X Y) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    (stronglyMeasurable_condExp (m := m)).measurable

private lemma condExp_coord_ae_eq [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) (i : ι) :
    (fun ω ↦ μ[X | m] ω i) =ᵐ[μ] μ[fun z ↦ X z i | m] :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_condExp_comm (m := m) (hX.integrable one_le_two)

/-- Orthogonality of an `m`-a.e.-strongly measurable square-integrable vector against a
zero-conditional-mean square-integrable vector: `crossSecondMomentMatrix μ X Y = 0`. -/
theorem crossSecondMomentMatrix_eq_zero_of_condExp_eq_zero [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hXm : AEStronglyMeasurable[m] X μ) (hY0 : μ[Y | m] =ᵐ[μ] 0) :
    crossSecondMomentMatrix μ X Y = 0 := by
  ext i j; simp only [crossSecondMomentMatrix_apply, Matrix.zero_apply]
  have hXim := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hXm
  have hYj0 : μ[fun ω ↦ Y ω j | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_coord_ae_eq (m := m) hY j, hY0] with ω h1 h2; rw [← h1, h2]; rfl
  calc
    ∫ ω, X ω i * Y ω j ∂μ = ∫ ω, μ[fun ω' ↦ X ω' i * Y ω' j | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, X ω i * μ[fun ω' ↦ Y ω' j | m] ω ∂μ :=
          integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hXim
            (integrable_coord_mul hX hY i j) ((memLp_coord hY j).integrable one_le_two))
    _ = 0 := by
          have h0 : (fun ω ↦ X ω i * μ[fun ω' ↦ Y ω' j | m] ω) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
            filter_upwards [hYj0] with ω hω; rw [hω, Pi.zero_apply, mul_zero]
          rw [integral_congr_ae h0, integral_zero]

/-- Symmetric orthogonality: if `Y` is `m`-a.e.-strongly measurable and `μ[X | m] =ᵐ[μ] 0`, then
`crossSecondMomentMatrix μ X Y = 0`. -/
theorem crossSecondMomentMatrix_eq_zero_of_condExp_eq_zero_left [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hYm : AEStronglyMeasurable[m] Y μ) (hX0 : μ[X | m] =ᵐ[μ] 0) :
    crossSecondMomentMatrix μ X Y = 0 := by
  rw [← crossSecondMomentMatrix_transpose μ Y X,
    crossSecondMomentMatrix_eq_zero_of_condExp_eq_zero hm hY hX hYm hX0, Matrix.transpose_zero]

private lemma posSemidef_of_rat_nonneg [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hq : ∀ q : ι → ℚ, 0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ A *ᵥ (fun i ↦ (q i : ℝ))) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ ?_
  simp only [star_trivial]
  have hclosed : IsClosed {v : ι → ℝ | 0 ≤ v ⬝ᵥ A *ᵥ v} :=
    isClosed_le continuous_const (by simp only [dotProduct, Matrix.mulVec]; fun_prop)
  exact (hclosed.closure_subset_iff.mpr (by rintro _ ⟨q, rfl⟩; exact hq q))
    ((DenseRange.piMap fun _ ↦ Rat.denseRange_cast) x)

/-- Almost-sure positive semidefiniteness of the conditional covariance matrix for any
square-integrable random vector. -/
theorem posSemidef_condCovMatrix_ae [Fintype ι] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    ∀ᵐ ω ∂μ, (condCovMatrix μ m X X ω).PosSemidef := by
  let r : ι → Ω → ℝ := fun i ω ↦ X ω i - μ[fun z ↦ X z i | m] ω
  have hres (i : ι) : MemLp (r i) 2 μ :=
    (memLp_coord hX i).sub ((memLp_coord hX i).condExp one_le_two)
  have hrat_ae (q : ι → ℚ) : ∀ᵐ ω ∂μ,
      0 ≤ (fun i ↦ (q i : ℝ)) ⬝ᵥ condCovMatrix μ m X X ω *ᵥ (fun i ↦ (q i : ℝ)) := by
    set v : ι → ℝ := fun i ↦ (q i : ℝ)
    let term (p : ι × ι) : Ω → ℝ := (v p.1 * v p.2) • (fun ω' ↦ r p.1 ω' * r p.2 ω')
    have hsum_fn : (fun ω' ↦ (∑ i, v i * r i ω') ^ 2) = ∑ p : ι × ι, term p := by
      funext ω'; simp only [Finset.sum_apply, term, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hnn : ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ (∑ i, v i * r i ω') ^ 2 | m] ω :=
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hce_sum := condExp_finsetSum (μ := μ) (m := m) (s := (Finset.univ : Finset (ι × ι)))
      (f := term) (fun p _ ↦ ((hres p.1).integrable_mul (hres p.2)).smul (v p.1 * v p.2))
    have hce_smul (p : ι × ι) := condExp_smul (μ := μ) (v p.1 * v p.2)
      (fun ω' ↦ r p.1 ω' * r p.2 ω') m
    filter_upwards [hnn, hce_sum, ae_all_iff.mpr hce_smul] with ω hω_nn hω_sum hω_smul
    rw [hsum_fn] at hω_nn; rw [hω_sum] at hω_nn
    simp only [Finset.sum_apply, Fintype.sum_prod_type] at hω_nn
    have hdot : v ⬝ᵥ condCovMatrix μ m X X ω *ᵥ v = ∑ i, ∑ j, μ[term (i, j) | m] ω := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hs := hω_smul (i, j); simp only [Pi.smul_apply, smul_eq_mul] at hs
      change v i * (condCovMatrix μ m X X ω i j * v j) = μ[term (i, j) | m] ω
      rw [show term (i, j) = (v i * v j) • (fun ω' ↦ r i ω' * r j ω') from rfl, hs]
      change v i * (condCovMatrix μ m X X ω i j * v j) =
        v i * v j * condCovMatrix μ m X X ω i j; ring
    rw [hdot]; exact hω_nn
  filter_upwards [ae_all_iff.mpr hrat_ae] with ω hω
  exact posSemidef_of_rat_nonneg (isHermitian_condCovMatrix μ m X ω) hω

/-- Entrywise expectation of `condCovMatrix μ m X Y` equals the cross-second-moment matrix of
the conditional residuals `X - μ[X | m]` and `Y - μ[Y | m]`. -/
theorem integral_condCovMatrix_eq_crossSecondMoment_residual [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Matrix.of (fun i j ↦ ∫ ω, condCovMatrix μ m X Y ω i j ∂μ) =
      crossSecondMomentMatrix μ (X - μ[X | m]) (Y - μ[Y | m]) := by
  ext i j; rw [Matrix.of_apply, crossSecondMomentMatrix_apply]
  rw [show ∫ ω, condCovMatrix μ m X Y ω i j ∂μ =
      ∫ ω, (X ω i - μ[fun z ↦ X z i | m] ω) * (Y ω j - μ[fun z ↦ Y z j | m] ω) ∂μ from
    integral_condExp hm]
  refine integral_congr_ae ?_
  filter_upwards [condExp_coord_ae_eq (m := m) hX i, condExp_coord_ae_eq (m := m) hY j] with ω h1 h2
  simp only [Pi.sub_apply, PiLp.sub_apply, h1, h2]

private lemma condExp_sub_condExp_ae_zero [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ m₀) {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    μ[X - μ[X | m] | m] =ᵐ[μ] 0 := by
  have hmX : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have h1 := condExp_sub (hX.integrable one_le_two) (hmX.integrable one_le_two) m
  have h2 := condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp (hmX.integrable one_le_two)
  filter_upwards [h1] with ω hω; rw [hω, Pi.sub_apply, congrFun h2 ω, sub_self]; rfl

/-- Law of total cross-covariance: on a probability space, `Cov(X, Y)` decomposes into the
expectation of `condCovMatrix μ m X Y` plus `Cov(E[X | m], E[Y | m])`. -/
theorem law_of_total_crossCovariance [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ X Y =
      Matrix.of (fun i j ↦ ∫ ω, condCovMatrix μ m X Y ω i j ∂μ) +
        crossCovMatrix μ (μ[X | m]) (μ[Y | m]) := by
  have hmX : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  have hmY : MemLp (μ[Y | m]) 2 μ := hY.condExp one_le_two
  have hresX := hX.sub hmX; have hresY := hY.sub hmY
  have horth1 := crossSecondMomentMatrix_eq_zero_of_condExp_eq_zero hm hmX hresY
    stronglyMeasurable_condExp.aestronglyMeasurable (condExp_sub_condExp_ae_zero hm hY)
  have horth2 := crossSecondMomentMatrix_eq_zero_of_condExp_eq_zero_left hm hresX hmY
    stronglyMeasurable_condExp.aestronglyMeasurable (condExp_sub_condExp_ae_zero hm hX)
  have hdecomp : crossSecondMomentMatrix μ X Y =
      crossSecondMomentMatrix μ (X - μ[X | m]) (Y - μ[Y | m]) +
        crossSecondMomentMatrix μ (μ[X | m]) (μ[Y | m]) := by
    ext i j
    have h1 := integrable_coord_mul hresX hresY i j
    have h2 := integrable_coord_mul hresX hmY i j
    have h3 := integrable_coord_mul hmX hresY i j
    have h4 := integrable_coord_mul hmX hmY i j
    have hpt (ω : Ω) : X ω i * Y ω j =
        ((X - μ[X | m]) ω i * (Y - μ[Y | m]) ω j + (X - μ[X | m]) ω i * μ[Y | m] ω j) +
        (μ[X | m] ω i * (Y - μ[Y | m]) ω j + μ[X | m] ω i * μ[Y | m] ω j) := by
      simp only [Pi.sub_apply, PiLp.sub_apply]; ring
    simp only [crossSecondMomentMatrix_apply, Matrix.add_apply]
    rw [integral_congr_ae (Eventually.of_forall hpt),
      integral_add (f := fun ω ↦ (X - μ[X | m]) ω i * (Y - μ[Y | m]) ω j +
          (X - μ[X | m]) ω i * μ[Y | m] ω j)
        (g := fun ω ↦ μ[X | m] ω i * (Y - μ[Y | m]) ω j + μ[X | m] ω i * μ[Y | m] ω j)
        (h1.add h2) (h3.add h4),
      integral_add h1 h2, integral_add h3 h4,
      show ∫ ω, (X - μ[X | m]) ω i * μ[Y | m] ω j ∂μ = 0 from congrFun (congrFun horth2 i) j,
      show ∫ ω, μ[X | m] ω i * (Y - μ[Y | m]) ω j ∂μ = 0 from congrFun (congrFun horth1 i) j,
      add_zero, zero_add]
  have hpar1 := crossSecondMomentMatrix_eq_crossCovMatrix_add_outer hX hY
  have hpar2 := crossSecondMomentMatrix_eq_crossCovMatrix_add_outer hmX hmY
  rw [integral_condExp hm, integral_condExp hm] at hpar2
  rw [integral_condCovMatrix_eq_crossSecondMoment_residual hm hX hY]
  ext i j
  have hd := congrFun (congrFun hdecomp i) j
  have hp1 := congrFun (congrFun hpar1 i) j
  have hp2 := congrFun (congrFun hpar2 i) j
  simp only [Matrix.add_apply] at hd hp1 hp2 ⊢; linarith

/-- **Law of total covariance** (Eve's law):
`Cov(X) = E[Cov(X | m)] + Cov(E[X | m])`. -/
theorem law_of_total_covariance [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    TauCeti.covMatrix (μ.map X) =
      Matrix.of (fun i j ↦ ∫ ω, condCovMatrix μ m X X ω i j ∂μ) +
        TauCeti.covMatrix (μ.map (μ[X | m])) := by
  have hmX : MemLp (μ[X | m]) 2 μ := hX.condExp one_le_two
  rw [← crossCovMatrix_self_eq_covMatrix_map hX.aestronglyMeasurable.aemeasurable,
    ← crossCovMatrix_self_eq_covMatrix_map hmX.aestronglyMeasurable.aemeasurable]
  exact law_of_total_crossCovariance hm hX hX

/-- Loewner monotonicity of covariance under conditional expectation:
`Cov(X) - Cov(E[X | m])` is positive semidefinite. -/
theorem posSemidef_covMatrix_sub_condExp [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ) :
    (TauCeti.covMatrix (μ.map X) - TauCeti.covMatrix (μ.map (μ[X | m]))).PosSemidef := by
  rw [show TauCeti.covMatrix (μ.map X) - TauCeti.covMatrix (μ.map (μ[X | m])) =
      secondMomentMatrix μ (X - μ[X | m]) by
    rw [law_of_total_covariance hm hX, add_sub_cancel_right,
      integral_condCovMatrix_eq_crossSecondMoment_residual hm hX hX]; rfl]
  exact posSemidef_secondMomentMatrix (hX.sub (hX.condExp one_le_two))

end ConditionalCovariance

/-! ### Section 4: Non-vacuity and sharpness witnesses -/

section Witnesses

private def uniformFinTwoMeasure : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance isProbabilityMeasure_uniformFinTwo :
    IsProbabilityMeasure uniformFinTwoMeasure where
  measure_univ := by
    simp only [uniformFinTwoMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two

private lemma integral_uniformFinTwo (f : Fin 2 → ℝ) :
    ∫ ω, f ω ∂uniformFinTwoMeasure = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : Fin 2)) := ⟨by simp⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : Fin 2)) := ⟨by simp⟩
  rw [uniformFinTwoMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- Concrete nontrivial witness showing strict Loewner gap under conditioning on `Fin 2` with
`EuclideanSpace ℝ (Fin 2)` and `m = ⊥`: `Cov(E[X | ⊥]) = 0 ≠ Cov(X)`. -/
theorem exists_strict_loewner_gap_covMatrix_condExp :
    ∃ (μ : Measure (Fin 2)) (X : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧ MemLp X 2 μ ∧
        (TauCeti.covMatrix (μ.map X) - TauCeti.covMatrix (μ.map (μ[X | ⊥]))).PosSemidef ∧
        TauCeti.covMatrix (μ.map (μ[X | ⊥])) ≠ TauCeti.covMatrix (μ.map X) := by
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun ω ↦
    toLp 2 (fun i : Fin 2 ↦ if i = 0 then (if ω = 0 then (1 : ℝ) else -1) else 0)
  have hX : MemLp X 2 uniformFinTwoMeasure := MemLp.of_discrete
  refine ⟨uniformFinTwoMeasure, X, inferInstance, hX,
    posSemidef_covMatrix_sub_condExp bot_le hX, fun heq ↦ ?_⟩
  have hmeanX : ∫ ω, X ω ∂uniformFinTwoMeasure = 0 := by
    ext i
    rw [show (∫ ω, X ω ∂uniformFinTwoMeasure) i = ∫ ω, X ω i ∂uniformFinTwoMeasure from
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hX.integrable one_le_two)).symm,
      integral_uniformFinTwo]
    fin_cases i <;> simp [X]
  have h00_left : TauCeti.covMatrix (uniformFinTwoMeasure.map (uniformFinTwoMeasure[X | ⊥])) 0 0 =
      0 := by
    rw [show uniformFinTwoMeasure[X | ⊥] = 0 by rw [condExp_bot, hmeanX]; rfl,
      ← crossCovMatrix_self_eq_covMatrix_map (by fun_prop)]; simp
  have h00_right : TauCeti.covMatrix (uniformFinTwoMeasure.map X) 0 0 = 1 := by
    rw [← crossCovMatrix_self_eq_covMatrix_map (by fun_prop), crossCovMatrix_apply,
      covariance_eq_sub (memLp_coord hX 0) (memLp_coord hX 0)]
    have h1 : ∫ ω, X ω 0 ∂uniformFinTwoMeasure = 0 := by rw [integral_uniformFinTwo]; simp [X]
    have h2 : ∫ ω, X ω 0 * X ω 0 ∂uniformFinTwoMeasure = 1 := by
      rw [integral_uniformFinTwo]; simp [X]; norm_num
    change (∫ ω, X ω 0 * X ω 0 ∂uniformFinTwoMeasure) - _ * _ = 1; rw [h1, h2]; norm_num
  have h00 := congrFun (congrFun heq 0) 0; linarith

private lemma integral_sum_mul_pow_four_pi (m : ℕ) :
    let γ : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    ∫ p : (Fin m → ℝ) × (Fin m → ℝ), (∑ i : Fin m, p.1 i * p.2 i) ^ 4 ∂(γ.prod γ) =
      9 * (m : ℝ) + 3 * (m : ℝ) * ((m : ℝ) - 1) := by
  dsimp only; set γ : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  exact integral_sum_mul_pow_four_of_indep_stdGaussian
    ((indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr (by simp [Measure.map_fst_prod, Measure.map_snd_prod]))
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod, γ]⟩
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod, γ]⟩

/-- Concrete evaluation at `m = 1`: `E[(u₀ v₀)⁴] = 9`. -/
theorem integral_sum_mul_pow_four_stdGaussian_one :
    let γ₁ : Measure (Fin 1 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), (∑ i : Fin 1, p.1 i * p.2 i) ^ 4 ∂(γ₁.prod γ₁) = 9 := by
  dsimp only; rw [integral_sum_mul_pow_four_pi 1]; norm_num

/-- Concrete evaluation at `m = 2`: `E[(u₀ v₀ + u₁ v₁)⁴] = 24`. -/
theorem integral_sum_mul_pow_four_stdGaussian_two :
    let γ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    ∫ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), (∑ i : Fin 2, p.1 i * p.2 i) ^ 4 ∂(γ₂.prod γ₂) = 24 := by
  dsimp only; rw [integral_sum_mul_pow_four_pi 2]; norm_num

/-- Sharpness witness for `l2_opNorm_crossSecondMoment_le_one`: under `stdGaussian` on
`EuclideanSpace ℝ (Fin 2)`, the second-moment matrix is `1` with `ℓ²` operator norm `1`. -/
theorem l2_opNorm_crossSecondMoment_stdGaussian_eq_one :
    ‖crossSecondMomentMatrix (stdGaussian (EuclideanSpace ℝ (Fin 2))) id id‖ = 1 := by
  have heq : crossSecondMomentMatrix (stdGaussian (EuclideanSpace ℝ (Fin 2))) id id = 1 := by
    rw [← secondMomentMatrix_eq_crossSecondMomentMatrix_self,
      secondMomentMatrix_eq_covMatrix_add_outer IsGaussian.memLp_two_id, Measure.map_id]
    simp only [id_eq, integral_id_stdGaussian, covMatrix_stdGaussian]
    ext i j; simp
  rw [heq]; exact norm_one

end Witnesses

end ProbabilityTheory
