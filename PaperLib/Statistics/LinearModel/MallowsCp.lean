module

public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Independence.Integration

/-!
# Generalized Mallows' $C_p$ Criterion for Linear Estimators

Unbiased risk estimation theory for general linear mean estimators $\hat{\mu} = B y$ under a
weighted quadratic loss $\|z\|_M^2 = z^{\mathsf{T}} M z$ on `ι → ℝ` (`[Fintype ι]`). Classical
Mallows' $C_p$ targets unweighted least-squares projection estimators ($M = 1$,
$B^{\mathsf{T}} = B$, $B^2 = B$); extending the penalty to
$\hat{\sigma}^2\,\mathrm{tr}(M(B + B^{\mathsf{T}}))$ (which simplifies to
$2\hat{\sigma}^2\,\mathrm{tr}(M B)$ whenever $M$ is symmetric) yields an exact finite-sample
unbiased estimator of out-of-sample predictive risk $\mathbb{E}[\|\widetilde{Y} - B Y\|_M^2]$ for
arbitrary linear smoothers, ridge estimators, and weighted least-squares projections under
isotropic observation covariance $\sigma^2 I_{\iota}$.

## Main declarations

- `ProbabilityTheory.quadLoss`: weighted quadratic loss form `z ⬝ᵥ (M *ᵥ z)` on `ι → ℝ`, with
  `quadLoss_def`, `quadLoss_eq_sum`, `quadLoss_zero_right`, `quadLoss_zero_left`, `quadLoss_neg`,
  `quadLoss_sub_comm`, `quadLoss_smul`, `quadLoss_transpose`, `quadLoss_mulVec`,
  `quadLoss_diagonal`, `quadLoss_one`, `quadLoss_nonneg_of_posSemidef`,
  `quadLoss_pos_of_posDef`, and `quadLoss_eq_zero_iff_of_posDef`.
- `ProbabilityTheory.mallowsCp`: generalized Mallows' $C_p$ criterion
  `quadLoss M (B *ᵥ y - y) + sigmaSqHat * Matrix.trace (M * (B + Bᵀ))`, with `mallowsCp_def`,
  `mallowsCp_eq_of_isSymm`, `mallowsCp_one`, and Pythagorean orthogonal-projection specialization
  `mallowsCp_one_of_isSymm_of_mul_self_eq`.
- `ProbabilityTheory.trace_sub_trace_one_sub_add_trace_eq`,
  `ProbabilityTheory.trace_sub_trace_one_sub_add_trace_eq_two_mul_of_isSymm`: exact algebraic trace
  cancellation identities relating `M.trace`, `((1 - B)ᵀ * M * (1 - B)).trace`, and
  `(B * Bᵀ * M).trace` to `(M * (B + Bᵀ)).trace` and `2 * (M * B).trace`.
- `ProbabilityTheory.integrable_quadLoss`,
  `ProbabilityTheory.integral_quadLoss_eq_trace_secondMoment_transpose`,
  `ProbabilityTheory.integral_quadLoss_eq_trace_secondMoment`,
  `ProbabilityTheory.integral_quadLoss_eq_add_trace_covariance`,
  `ProbabilityTheory.integral_quadLoss_eq_trace_covariance_of_integral_eq_zero`: $L^2$
  integrability and covariance-trace expectation identities for random quadratic forms.
- `ProbabilityTheory.HasIsotropicCov`: second-order isotropic mean-covariance predicate
  ($Y_i \in L^2(P)$, $\mathbb{E}[Y_i] = \mu_i$, and
  $\mathbb{E}[(Y_i - \mu_i)(Y_j - \mu_j)] = \sigma^2 \delta_{ij}$), with `hasIsotropicCov_def`,
  `hasIsotropicCov_iff`, `hasIsotropicCov_iff_covariance`, and `HasIsotropicCov.sigmaSq_nonneg`.
- `ProbabilityTheory.integral_quadLoss_mulVec_sub_self`,
  `ProbabilityTheory.integral_quadLoss_sub_mulVec_mean`,
  `ProbabilityTheory.integral_quadLoss_indep_sub_mulVec`,
  `ProbabilityTheory.integral_quadLoss_indep_sub_mulVec_eq_residual_add`,
  `ProbabilityTheory.integral_quadLoss_indep_sub_mulVec_eq_residual_add_two_mul_of_isSymm`: exact
  expectations of in-sample residual loss, estimation MSE, and out-of-sample predictive MSE.
- `ProbabilityTheory.integrable_mallowsCp`,
  `ProbabilityTheory.integrable_quadLoss_indep_sub_mulVec`,
  `ProbabilityTheory.integral_mallowsCp_eq`,
  `ProbabilityTheory.mallowsCp_unbiased_of_isSymm`,
  `ProbabilityTheory.mallowsCp_unbiased_of_posDef`: integrability and exact unbiasedness of
  generalized Mallows' $C_p$ under arbitrary, symmetric (`M.IsSymm`), and positive-definite
  (`M.PosDef`) weight matrices.

## References

* Takeru Matsuda, Yuji Nakatsukasa, *Polynomial approximation of noisy functions*,
  arXiv:2410.02317 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

/-! ### Part 1: Weighted Quadratic Loss and Generalized Mallows' $C_p$ Functional -/

section QuadLoss

variable {ι κ : Type*} [Fintype ι]

/-- The quadratic loss form $\|z\|_M^2 = z^{\mathsf{T}} M z = z \cdot (M z)$ induced by a weight
matrix `M : Matrix ι ι ℝ` on `ι → ℝ`. -/
@[expose]
def quadLoss (M : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  dotProduct z (M *ᵥ z)

lemma quadLoss_def (M : Matrix ι ι ℝ) (z : ι → ℝ) :
    quadLoss M z = dotProduct z (M *ᵥ z) := rfl

/-- Coordinate double-sum expansion $\|z\|_M^2 = \sum_{i, j \in \iota} z_i M_{i, j} z_j$. -/
theorem quadLoss_eq_sum (M : Matrix ι ι ℝ) (z : ι → ℝ) :
    quadLoss M z = ∑ i : ι, ∑ j : ι, z i * M i j * z j := by
  simp only [quadLoss_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

@[simp, grind =]
lemma quadLoss_zero_right (M : Matrix ι ι ℝ) : quadLoss M 0 = 0 := by simp [quadLoss_def]

@[simp, grind =]
lemma quadLoss_zero_left (z : ι → ℝ) : quadLoss (0 : Matrix ι ι ℝ) z = 0 := by simp [quadLoss_def]

@[simp, grind =]
lemma quadLoss_neg (M : Matrix ι ι ℝ) (z : ι → ℝ) : quadLoss M (-z) = quadLoss M z := by
  simp [quadLoss_def, Matrix.mulVec_neg]

/-- Sign-reversal symmetry of quadratic differences $\|u - v\|_M^2 = \|v - u\|_M^2$. -/
theorem quadLoss_sub_comm (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    quadLoss M (u - v) = quadLoss M (v - u) := by
  rw [← neg_sub v u, quadLoss_neg]

@[simp, grind =]
lemma quadLoss_smul (M : Matrix ι ι ℝ) (c : ℝ) (z : ι → ℝ) :
    quadLoss M (c • z) = c ^ 2 * quadLoss M z := by
  simp only [quadLoss_def, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Transposing the weight matrix leaves the quadratic form unchanged:
$\|z\|_{M^{\mathsf{T}}}^2 = \|z\|_M^2$. -/
theorem quadLoss_transpose (M : Matrix ι ι ℝ) (z : ι → ℝ) :
    quadLoss Mᵀ z = quadLoss M z := by
  rw [quadLoss_def, quadLoss_def, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm]

/-- Bilinear expansion of `quadLoss M (u + v)` for an arbitrary weight matrix `M`. -/
theorem quadLoss_add (M : Matrix ι ι ℝ) (u v : ι → ℝ) :
    quadLoss M (u + v) =
      quadLoss M u + dotProduct u (M *ᵥ v) + dotProduct v (M *ᵥ u) + quadLoss M v := by
  simp only [quadLoss_def, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- Pullback of `quadLoss` along a linear map `A : Matrix ι κ ℝ`:
$\|A v\|_M^2 = \|v\|_{A^{\mathsf{T}} M A}^2$. -/
theorem quadLoss_mulVec [Fintype κ] (M : Matrix ι ι ℝ) (A : Matrix ι κ ℝ) (v : κ → ℝ) :
    quadLoss M (A *ᵥ v) = quadLoss (Aᵀ * M * A) v := by
  calc
    quadLoss M (A *ᵥ v) = dotProduct (M *ᵥ (A *ᵥ v)) (A *ᵥ v) := by
      rw [quadLoss_def, dotProduct_comm]
    _ = dotProduct (Aᵀ *ᵥ (M *ᵥ (A *ᵥ v))) v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.transpose_transpose A, Matrix.vecMul_transpose,
        Matrix.transpose_transpose]
    _ = dotProduct v ((Aᵀ * M * A) *ᵥ v) := by
      rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = quadLoss (Aᵀ * M * A) v := rfl

/-- Nonnegativity of the quadratic loss `0 ≤ quadLoss M z` when `M` is positive semidefinite. -/
theorem quadLoss_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (z : ι → ℝ) :
    0 ≤ quadLoss M z := by
  simpa [quadLoss_def] using hM.dotProduct_mulVec_nonneg z

/-- Strict positivity `0 < quadLoss M z` on nonzero vectors `z ≠ 0` when `M` is positive
definite. -/
theorem quadLoss_pos_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) {z : ι → ℝ} (hz : z ≠ 0) :
    0 < quadLoss M z := by
  simpa [quadLoss_def] using hM.dotProduct_mulVec_pos hz

/-- Under positive definiteness of `M`, `quadLoss M z = 0` holds if and only if `z = 0`. -/
theorem quadLoss_eq_zero_iff_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) (z : ι → ℝ) :
    quadLoss M z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun hz ↦ by simp [hz]⟩
  by_contra hz
  exact (quadLoss_pos_of_posDef hM hz).ne' h

@[simp, grind =]
theorem quadLoss_diagonal [DecidableEq ι] (d : ι → ℝ) (z : ι → ℝ) :
    quadLoss (Matrix.diagonal d) z = ∑ i : ι, d i * z i ^ 2 := by
  simp only [quadLoss_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp, grind =]
theorem quadLoss_one [DecidableEq ι] (z : ι → ℝ) :
    quadLoss (1 : Matrix ι ι ℝ) z = ∑ i : ι, z i ^ 2 := by
  simp [quadLoss_def, dotProduct, sq]

end QuadLoss

section MallowsCpDefs

variable {ι : Type*} [Fintype ι]

/-- Generalized Mallows' $C_p$ criterion
$C_p(M, B, \hat{\sigma}^2; y) = \|B y - y\|_M^2 +
\hat{\sigma}^2\,\mathrm{tr}(M(B + B^{\mathsf{T}}))$
for a linear estimator $\hat{\mu} = B y$, weight matrix `M : Matrix ι ι ℝ`, and noise variance
estimate `sigmaSqHat : ℝ`. -/
@[expose]
def mallowsCp (M B : Matrix ι ι ℝ) (sigmaSqHat : ℝ) (y : ι → ℝ) : ℝ :=
  quadLoss M (B *ᵥ y - y) + sigmaSqHat * Matrix.trace (M * (B + Bᵀ))

lemma mallowsCp_def (M B : Matrix ι ι ℝ) (sigmaSqHat : ℝ) (y : ι → ℝ) :
    mallowsCp M B sigmaSqHat y =
      quadLoss M (B *ᵥ y - y) + sigmaSqHat * Matrix.trace (M * (B + Bᵀ)) := rfl

@[simp, grind =]
lemma mallowsCp_zero_left (B : Matrix ι ι ℝ) (sigmaSqHat : ℝ) (y : ι → ℝ) :
    mallowsCp (0 : Matrix ι ι ℝ) B sigmaSqHat y = 0 := by simp [mallowsCp_def]

@[simp, grind =]
lemma mallowsCp_zero_estimator (M : Matrix ι ι ℝ) (sigmaSqHat : ℝ) (y : ι → ℝ) :
    mallowsCp M (0 : Matrix ι ι ℝ) sigmaSqHat y = quadLoss M y := by simp [mallowsCp_def]

/-- For a symmetric weight matrix `M` (`M.IsSymm`), `Matrix.trace (M * (B + Bᵀ))` simplifies to
`2 * Matrix.trace (M * B)`. -/
theorem trace_mul_add_transpose_eq_two_mul_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (B : Matrix ι ι ℝ) :
    Matrix.trace (M * (B + Bᵀ)) = 2 * Matrix.trace (M * B) := by
  have htr : Matrix.trace (M * Bᵀ) = Matrix.trace (M * B) := by
    calc
      Matrix.trace (M * Bᵀ) = Matrix.trace (M * Bᵀ)ᵀ := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (B * Mᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Matrix.trace (B * M) := by rw [hM.eq]
      _ = Matrix.trace (M * B) := Matrix.trace_mul_comm B M
  rw [mul_add, Matrix.trace_add, htr, two_mul]

/-- When `M` is symmetric (`M.IsSymm`), generalized Mallows' $C_p$ reduces to
$\|B y - y\|_M^2 + 2\hat{\sigma}^2\,\mathrm{tr}(M B)$. -/
theorem mallowsCp_eq_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) (B : Matrix ι ι ℝ)
    (sigmaSqHat : ℝ) (y : ι → ℝ) :
    mallowsCp M B sigmaSqHat y =
      quadLoss M (B *ᵥ y - y) + 2 * sigmaSqHat * Matrix.trace (M * B) := by
  rw [mallowsCp_def, trace_mul_add_transpose_eq_two_mul_of_isSymm hM B]
  ring

/-- Unweighted ($M = 1$) specialization of Mallows' $C_p$:
$C_p(1, B, \hat{\sigma}^2; y) =
\sum_{i \in \iota} ((B y)_i - y_i)^2 + 2\hat{\sigma}^2\,\mathrm{tr}(B)$. -/
theorem mallowsCp_one [DecidableEq ι] (B : Matrix ι ι ℝ) (sigmaSqHat : ℝ) (y : ι → ℝ) :
    mallowsCp (1 : Matrix ι ι ℝ) B sigmaSqHat y =
      (∑ i : ι, ((B *ᵥ y) i - y i) ^ 2) + 2 * sigmaSqHat * B.trace := by
  rw [mallowsCp_eq_of_isSymm Matrix.isSymm_one, one_mul, quadLoss_one]
  simp

/-- Symmetric idempotent (orthogonal-projection) specialization of unweighted Mallows' $C_p$: when
`M = 1`, `B.IsSymm`, and `B * B = B`, the residual norm decomposes orthogonally so
$C_p(1, B, \hat{\sigma}^2; y) =
\sum_i y_i^2 - \sum_i (B y)_i^2 + 2\hat{\sigma}^2\,\mathrm{tr}(B)$. -/
theorem mallowsCp_one_of_isSymm_of_mul_self_eq [DecidableEq ι] {B : Matrix ι ι ℝ}
    (hB_symm : B.IsSymm) (hB_idem : B * B = B) (sigmaSqHat : ℝ) (y : ι → ℝ) :
    mallowsCp (1 : Matrix ι ι ℝ) B sigmaSqHat y =
      (∑ i : ι, y i ^ 2) - (∑ i : ι, (B *ᵥ y) i ^ 2) + 2 * sigmaSqHat * B.trace := by
  rw [mallowsCp_one]
  have hproj : dotProduct (B *ᵥ y) (B *ᵥ y) = dotProduct (B *ᵥ y) y := by
    calc
      dotProduct (B *ᵥ y) (B *ᵥ y) = dotProduct ((B *ᵥ y) ᵥ* B) y :=
        Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct ((B *ᵥ y) ᵥ* Bᵀ) y := by rw [hB_symm.eq]
      _ = dotProduct ((B * B) *ᵥ y) y := by rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct (B *ᵥ y) y := by rw [hB_idem]
  have hexp : (∑ i : ι, ((B *ᵥ y) i - y i) ^ 2) =
      dotProduct (B *ᵥ y) (B *ᵥ y) - 2 * dotProduct (B *ᵥ y) y + dotProduct y y := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp, ← hproj]
  simp only [dotProduct, sq]
  ring

/-- Fundamental algebraic trace identity for Mallows' $C_p$: for arbitrary matrices
`M B : Matrix ι ι ℝ`,
$\mathrm{tr}(M) - \mathrm{tr}((1 - B)^{\mathsf{T}} M (1 - B)) + \mathrm{tr}(B B^{\mathsf{T}} M)
= \mathrm{tr}(M(B + B^{\mathsf{T}}))$. -/
theorem trace_sub_trace_one_sub_add_trace_eq [DecidableEq ι] (M B : Matrix ι ι ℝ) :
    Matrix.trace M - Matrix.trace ((1 - B)ᵀ * M * (1 - B)) + Matrix.trace (B * Bᵀ * M) =
      Matrix.trace (M * (B + Bᵀ)) := by
  have hexp : (1 - B)ᵀ * M * (1 - B) = M - M * B - Bᵀ * M + Bᵀ * M * B := by
    rw [Matrix.transpose_sub, Matrix.transpose_one]
    noncomm_ring
  have hcyc₁ : Matrix.trace (Bᵀ * M) = Matrix.trace (M * Bᵀ) := Matrix.trace_mul_comm Bᵀ M
  have hcyc₂ : Matrix.trace (Bᵀ * M * B) = Matrix.trace (B * Bᵀ * M) := by
    rw [Matrix.trace_mul_comm (Bᵀ * M) B, Matrix.mul_assoc]
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcyc₁, hcyc₂, mul_add,
    Matrix.trace_add]
  ring

/-- Symmetric specialization of the Mallows' $C_p$ trace identity: when `M.IsSymm`,
$\mathrm{tr}(M) - \mathrm{tr}((1 - B)^{\mathsf{T}} M (1 - B)) + \mathrm{tr}(B B^{\mathsf{T}} M)
= 2\,\mathrm{tr}(M B)$. -/
theorem trace_sub_trace_one_sub_add_trace_eq_two_mul_of_isSymm [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (B : Matrix ι ι ℝ) :
    Matrix.trace M - Matrix.trace ((1 - B)ᵀ * M * (1 - B)) + Matrix.trace (B * Bᵀ * M) =
      2 * Matrix.trace (M * B) := by
  rw [trace_sub_trace_one_sub_add_trace_eq, trace_mul_add_transpose_eq_two_mul_of_isSymm hM]

end MallowsCpDefs

/-! ### Part 2: Quadratic-Form Expectations and Isotropic Covariance -/

section SecondMomentTrace

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- If every coordinate `fun ω ↦ Z ω i` belongs to `L²(P)`, then the random quadratic form
`fun ω ↦ quadLoss M (Z ω)` is Bochner integrable for every `M : Matrix ι ι ℝ`. -/
theorem integrable_quadLoss {Z : Ω → ι → ℝ} (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P)
    (M : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ quadLoss M (Z ω)) P := by
  have heq : (fun ω ↦ quadLoss M (Z ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (Z ω i * Z ω j) := by
    ext ω
    rw [quadLoss_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((hZ i).integrable_mul (hZ j)).const_mul (M i j)

/-- Second-moment trace identity with `Mᵀ`: if `∀ i, MemLp (fun ω ↦ Z ω i) 2 P` and
`S i j = ∫ ω, Z ω i * Z ω j ∂P`, then `∫ ω, quadLoss M (Z ω) ∂P = Matrix.trace (S * Mᵀ)`. -/
theorem integral_quadLoss_eq_trace_secondMoment_transpose {Z : Ω → ι → ℝ}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) {S : Matrix ι ι ℝ}
    (hS : ∀ i j, S i j = ∫ ω, Z ω i * Z ω j ∂P) (M : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (Z ω) ∂P = Matrix.trace (S * Mᵀ) := by
  have hint : ∀ i j, Integrable (fun ω ↦ M i j * (Z ω i * Z ω j)) P :=
    fun i j ↦ ((hZ i).integrable_mul (hZ j)).const_mul (M i j)
  have heq : (fun ω ↦ quadLoss M (Z ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (Z ω i * Z ω j) := by
    ext ω
    rw [quadLoss_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← hS i j, mul_comm]

/-- Unconditional second-moment trace identity: since the second-moment matrix
`S i j = ∫ ω, Z ω i * Z ω j ∂P` is symmetric, `∫ ω, quadLoss M (Z ω) ∂P = Matrix.trace (S * M)`
holds for every (not necessarily symmetric) `M : Matrix ι ι ℝ`. -/
theorem integral_quadLoss_eq_trace_secondMoment {Z : Ω → ι → ℝ}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) {S : Matrix ι ι ℝ}
    (hS : ∀ i j, S i j = ∫ ω, Z ω i * Z ω j ∂P) (M : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (Z ω) ∂P = Matrix.trace (S * M) := by
  rw [integral_quadLoss_eq_trace_secondMoment_transpose hZ hS M]
  have hS_symm : S.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, hS j i, hS i j]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ mul_comm (Z ω j) (Z ω i))
  calc
    Matrix.trace (S * Mᵀ) = Matrix.trace (S * Mᵀ)ᵀ := (Matrix.trace_transpose _).symm
    _ = Matrix.trace (M * Sᵀ) := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = Matrix.trace (M * S) := by rw [hS_symm.eq]
    _ = Matrix.trace (S * M) := Matrix.trace_mul_comm M S

/-- Mean-covariance decomposition of a quadratic form on a probability space: if
`∀ i, MemLp (fun ω ↦ Z ω i) 2 P` and `covMat i j = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]`, then
$\mathbb{E}[\|Z\|_M^2] = \|\mathbb{E}[Z]\|_M^2 + \mathrm{tr}(\Sigma M)$. -/
theorem integral_quadLoss_eq_add_trace_covariance [IsProbabilityMeasure P] {Z : Ω → ι → ℝ}
    (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P) {covMat : Matrix ι ι ℝ}
    (hcov : ∀ i j, covMat i j = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]) (M : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (Z ω) ∂P =
      quadLoss M (fun i ↦ ∫ ω, Z ω i ∂P) + Matrix.trace (covMat * M) := by
  let S : Matrix ι ι ℝ := fun i j ↦ ∫ ω, Z ω i * Z ω j ∂P
  rw [integral_quadLoss_eq_trace_secondMoment hZ (S := S) (fun _ _ ↦ rfl) M]
  have hS : ∀ i j, S i j = covMat i j + (∫ ω, Z ω i ∂P) * ∫ ω, Z ω j ∂P := by
    intro i j
    rw [hcov i j, covariance_eq_sub (hZ i) (hZ j)]
    simp [S]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hS, quadLoss_eq_sum]
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Mean-zero covariance trace lemma: on a probability space, if `∀ i, MemLp (fun ω ↦ Z ω i) 2 P`,
`∀ i, ∫ ω, Z ω i ∂P = 0`, and `covMat i j = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]`, then
`∫ ω, quadLoss M (Z ω) ∂P = Matrix.trace (covMat * M)`. -/
theorem integral_quadLoss_eq_trace_covariance_of_integral_eq_zero [IsProbabilityMeasure P]
    {Z : Ω → ι → ℝ} (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 P)
    (hZ0 : ∀ i, ∫ ω, Z ω i ∂P = 0) {covMat : Matrix ι ι ℝ}
    (hcov : ∀ i j, covMat i j = cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P]) (M : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (Z ω) ∂P = Matrix.trace (covMat * M) := by
  have hmean : (fun i ↦ ∫ ω, Z ω i ∂P) = 0 := funext hZ0
  rw [integral_quadLoss_eq_add_trace_covariance hZ hcov M, hmean, quadLoss_zero_right, zero_add]

private theorem memLp_mulVec {Z : Ω → ι → ℝ} (hZ : ∀ j, MemLp (fun ω ↦ Z ω j) 2 P)
    (A : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun ω ↦ (A *ᵥ Z ω) i) 2 P := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum Finset.univ fun j _ ↦ (hZ j).const_mul (A i j)

private theorem integral_mulVec_eq_zero [IsProbabilityMeasure P] {Z : Ω → ι → ℝ}
    (hZ : ∀ j, MemLp (fun ω ↦ Z ω j) 2 P) (hZ0 : ∀ j, ∫ ω, Z ω j ∂P = 0)
    (A : Matrix ι ι ℝ) (i : ι) :
    ∫ ω, (A *ᵥ Z ω) i ∂P = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum _ fun j _ ↦ ((hZ j).integrable one_le_two).const_mul (A i j)]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hZ0 j, mul_zero]

/-- Orthogonal quadratic-form additivity in `L²(P)`: if `∫ U_i * V_j = 0` for all `i, j`, both
bilinear cross-terms vanish and `∫ quadLoss M (U + V) = ∫ quadLoss M U + ∫ quadLoss M V`. -/
private theorem integral_quadLoss_add_of_orthog (M : Matrix ι ι ℝ) {U V : Ω → ι → ℝ}
    (hU : ∀ i, MemLp (fun ω ↦ U ω i) 2 P) (hV : ∀ j, MemLp (fun ω ↦ V ω j) 2 P)
    (horth : ∀ i j, ∫ ω, U ω i * V ω j ∂P = 0) :
    ∫ ω, quadLoss M (U ω + V ω) ∂P =
      (∫ ω, quadLoss M (U ω) ∂P) + ∫ ω, quadLoss M (V ω) ∂P := by
  have hcross : ∀ A B : Ω → ι → ℝ, (∀ i, MemLp (fun ω ↦ A ω i) 2 P) →
      (∀ j, MemLp (fun ω ↦ B ω j) 2 P) → (∀ i j, ∫ ω, A ω i * B ω j ∂P = 0) →
      Integrable (fun ω ↦ dotProduct (A ω) (M *ᵥ B ω)) P ∧
        ∫ ω, dotProduct (A ω) (M *ᵥ B ω) ∂P = 0 := by
    intro A B hA hB hAB
    have hint : ∀ i j, Integrable (fun ω ↦ M i j * (A ω i * B ω j)) P :=
      fun i j ↦ ((hA i).integrable_mul (hB j)).const_mul (M i j)
    have hexp : (fun ω ↦ dotProduct (A ω) (M *ᵥ B ω)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (A ω i * B ω j) := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    refine ⟨hexp ▸ integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j, ?_⟩
    rw [hexp, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hAB i j, mul_zero]
  obtain ⟨hc₁_int, hc₁_eq⟩ := hcross U V hU hV horth
  obtain ⟨hc₂_int, hc₂_eq⟩ := hcross V U hV hU fun i j ↦ by
    simpa only [mul_comm (V _ i)] using horth j i
  have hU_int := integrable_quadLoss hU M
  have hV_int := integrable_quadLoss hV M
  calc
    ∫ ω, quadLoss M (U ω + V ω) ∂P =
        ∫ ω, ((quadLoss M (U ω) + dotProduct (U ω) (M *ᵥ V ω) + dotProduct (V ω) (M *ᵥ U ω)) +
          quadLoss M (V ω)) ∂P := by
      congr 1 with ω; exact quadLoss_add M (U ω) (V ω)
    _ = (∫ ω, (quadLoss M (U ω) + dotProduct (U ω) (M *ᵥ V ω) + dotProduct (V ω) (M *ᵥ U ω)) ∂P) +
          ∫ ω, quadLoss M (V ω) ∂P :=
      integral_add
        (f := fun ω ↦ quadLoss M (U ω) + dotProduct (U ω) (M *ᵥ V ω) + dotProduct (V ω) (M *ᵥ U ω))
        (g := fun ω ↦ quadLoss M (V ω)) ((hU_int.add hc₁_int).add hc₂_int) hV_int
    _ = (∫ ω, quadLoss M (U ω) ∂P) + ∫ ω, quadLoss M (V ω) ∂P := by
      rw [integral_add (f := fun ω ↦ quadLoss M (U ω) + dotProduct (U ω) (M *ᵥ V ω))
          (g := fun ω ↦ dotProduct (V ω) (M *ᵥ U ω)) (hU_int.add hc₁_int) hc₂_int,
        integral_add (f := fun ω ↦ quadLoss M (U ω)) (g := fun ω ↦ dotProduct (U ω) (M *ᵥ V ω))
          hU_int hc₁_int, hc₁_eq, hc₂_eq, add_zero, add_zero]

private theorem integral_quadLoss_const_add [IsProbabilityMeasure P] (M : Matrix ι ι ℝ)
    (u : ι → ℝ) {W : Ω → ι → ℝ} (hW_mem : ∀ i, MemLp (fun ω ↦ W ω i) 2 P)
    (hW_zero : ∀ i, ∫ ω, W ω i ∂P = 0) :
    ∫ ω, quadLoss M (u + W ω) ∂P = quadLoss M u + ∫ ω, quadLoss M (W ω) ∂P := by
  rw [integral_quadLoss_add_of_orthog M (U := fun _ ↦ u) (fun i ↦ memLp_const (u i)) hW_mem
    (fun i j ↦ by rw [integral_const_mul, hW_zero j, mul_zero]),
    integral_const, probReal_univ, one_smul]

end SecondMomentTrace

section IsotropicCov

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]

/-- Second-order isotropic mean-covariance predicate for a random vector `Y : Ω → ι → ℝ` under
measure `P`: each coordinate lies in `L²(P)`, has mean `μ i`, and centered cross-moments
$\int (Y_i - \mu_i)(Y_j - \mu_j)\,\mathrm{d}P = \sigma^2 \delta_{ij}$. -/
@[expose]
def HasIsotropicCov (Y : Ω → ι → ℝ) (μ : ι → ℝ) (sigmaSq : ℝ) (P : Measure Ω) : Prop :=
  (∀ i, MemLp (fun ω ↦ Y ω i) 2 P) ∧
    (∀ i, ∫ ω, Y ω i ∂P = μ i) ∧
    (∀ i j, ∫ ω, (Y ω i - μ i) * (Y ω j - μ j) ∂P = if i = j then sigmaSq else 0)

lemma hasIsotropicCov_def (Y : Ω → ι → ℝ) (μ : ι → ℝ) (sigmaSq : ℝ) (P : Measure Ω) :
    HasIsotropicCov Y μ sigmaSq P =
      ((∀ i, MemLp (fun ω ↦ Y ω i) 2 P) ∧
        (∀ i, ∫ ω, Y ω i ∂P = μ i) ∧
        (∀ i j, ∫ ω, (Y ω i - μ i) * (Y ω j - μ j) ∂P = if i = j then sigmaSq else 0)) := rfl

lemma hasIsotropicCov_iff {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω} :
    HasIsotropicCov Y μ sigmaSq P ↔
      (∀ i, MemLp (fun ω ↦ Y ω i) 2 P) ∧
        (∀ i, ∫ ω, Y ω i ∂P = μ i) ∧
        (∀ i j, ∫ ω, (Y ω i - μ i) * (Y ω j - μ j) ∂P = if i = j then sigmaSq else 0) :=
  Iff.rfl

/-- Reformulation of `HasIsotropicCov` in terms of `ProbabilityTheory.covariance`. -/
theorem hasIsotropicCov_iff_covariance {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω} :
    HasIsotropicCov Y μ sigmaSq P ↔
      (∀ i, MemLp (fun ω ↦ Y ω i) 2 P) ∧
        (∀ i, ∫ ω, Y ω i ∂P = μ i) ∧
        (∀ i j, cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] = if i = j then sigmaSq else 0) := by
  rw [hasIsotropicCov_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hmean ↦ forall₂_congr fun i j ↦ ?_
  simp [covariance, hmean i, hmean j]

namespace HasIsotropicCov

lemma memLp {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω}
    (h : HasIsotropicCov Y μ sigmaSq P) (i : ι) : MemLp (fun ω ↦ Y ω i) 2 P := h.1 i

lemma integral_eq {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω}
    (h : HasIsotropicCov Y μ sigmaSq P) (i : ι) : ∫ ω, Y ω i ∂P = μ i := h.2.1 i

lemma integral_centered_mul_eq {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω}
    (h : HasIsotropicCov Y μ sigmaSq P) (i j : ι) :
    ∫ ω, (Y ω i - μ i) * (Y ω j - μ j) ∂P = if i = j then sigmaSq else 0 := h.2.2 i j

lemma covariance_eq {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω}
    (h : HasIsotropicCov Y μ sigmaSq P) (i j : ι) :
    cov[fun ω ↦ Y ω i, fun ω ↦ Y ω j; P] = if i = j then sigmaSq else 0 :=
  (hasIsotropicCov_iff_covariance.mp h).2.2 i j

/-- When `ι` is nonempty, the isotropic variance parameter `sigmaSq` is nonnegative. -/
theorem sigmaSq_nonneg [Nonempty ι] {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω}
    (h : HasIsotropicCov Y μ sigmaSq P) : 0 ≤ sigmaSq := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hdiag := h.integral_centered_mul_eq i₀ i₀
  simp only [↓reduceIte] at hdiag
  rw [← hdiag]
  exact integral_nonneg fun ω ↦ mul_self_nonneg (Y ω i₀ - μ i₀)

lemma memLp_sub_mean {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (h : HasIsotropicCov Y μ sigmaSq P) (i : ι) :
    MemLp (fun ω ↦ Y ω i - μ i) 2 P :=
  (HasIsotropicCov.memLp h i).sub (memLp_const (μ i))

lemma integral_sub_mean_eq_zero {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (h : HasIsotropicCov Y μ sigmaSq P) (i : ι) :
    ∫ ω, (Y ω i - μ i) ∂P = 0 := by
  rw [integral_sub ((HasIsotropicCov.memLp h i).integrable one_le_two) (integrable_const (μ i)),
    HasIsotropicCov.integral_eq h i, integral_const, probReal_univ, one_smul, sub_self]

end HasIsotropicCov

end IsotropicCov

/-! ### Part 3: Risk Expectation Identities and Generalized Mallows' $C_p$ Unbiasedness -/

section RiskIntegrability

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}

/-- Integrability of the in-sample residual quadratic loss `fun ω ↦ quadLoss M (B *ᵥ Y ω - Y ω)`
under `HasIsotropicCov Y μ sigmaSq P`. -/
theorem integrable_quadLoss_mulVec_sub_self {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (M B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ quadLoss M (B *ᵥ Y ω - Y ω)) P :=
  integrable_quadLoss
    (fun i ↦ (memLp_mulVec (HasIsotropicCov.memLp hY) B i).sub (HasIsotropicCov.memLp hY i)) M

/-- Integrability of the out-of-sample predictive loss `fun ω ↦ quadLoss M (Y_tilde ω - B *ᵥ Y ω)`
when `Y` and `Y_tilde` have coordinatewise second moments. -/
theorem integrable_quadLoss_indep_sub_mulVec {Y Y_tilde : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (hY_tilde : HasIsotropicCov Y_tilde μ sigmaSq P)
    (M B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ quadLoss M (Y_tilde ω - B *ᵥ Y ω)) P :=
  integrable_quadLoss
    (fun i ↦ (HasIsotropicCov.memLp hY_tilde i).sub
      (memLp_mulVec (HasIsotropicCov.memLp hY) B i)) M

/-- Integrability of `fun ω ↦ mallowsCp M B (sigmaSqHat ω) (Y ω)` whenever `Y` has isotropic
second moments and `sigmaSqHat` is integrable. -/
theorem integrable_mallowsCp {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} {sigmaSqHat : Ω → ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (hsigma_int : Integrable sigmaSqHat P)
    (M B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ mallowsCp M B (sigmaSqHat ω) (Y ω)) P :=
  (integrable_quadLoss_mulVec_sub_self hY M B).add
    (hsigma_int.mul_const (Matrix.trace (M * (B + Bᵀ))))

end RiskIntegrability

section RiskIdentities

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem integral_quadLoss_centered_eq_trace {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (A : Matrix ι ι ℝ) :
    ∫ ω, quadLoss A (Y ω - μ) ∂P = sigmaSq * A.trace := by
  let S : Matrix ι ι ℝ := sigmaSq • (1 : Matrix ι ι ℝ)
  have hmem : ∀ i, MemLp (fun ω ↦ (Y ω - μ) i) 2 P :=
    fun i ↦ HasIsotropicCov.memLp_sub_mean hY i
  have hS : ∀ i j, S i j = ∫ ω, (Y ω - μ) i * (Y ω - μ) j ∂P := by
    intro i j
    simp only [Pi.sub_apply]
    rw [HasIsotropicCov.integral_centered_mul_eq hY i j]
    simp [S, Matrix.one_apply]
  rw [integral_quadLoss_eq_trace_secondMoment hmem hS A]
  simp [S]

/-- **In-sample residual risk identity**: under `HasIsotropicCov Y μ sigmaSq P`, for every weight
matrix `M : Matrix ι ι ℝ` and linear estimator matrix `B : Matrix ι ι ℝ`,
$\mathbb{E}[\|B Y - Y\|_M^2]
= \|\mu - B\mu\|_M^2 + \sigma^2\,\mathrm{tr}((1 - B)^{\mathsf{T}} M (1 - B))$. -/
theorem integral_quadLoss_mulVec_sub_self {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (M B : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (B *ᵥ Y ω - Y ω) ∂P =
      quadLoss M (μ - B *ᵥ μ) + sigmaSq * Matrix.trace ((1 - B)ᵀ * M * (1 - B)) := by
  have hrewrite : (fun ω ↦ quadLoss M (B *ᵥ Y ω - Y ω)) =
      fun ω ↦ quadLoss M ((μ - B *ᵥ μ) + (1 - B) *ᵥ (Y ω - μ)) := by
    ext ω
    rw [quadLoss_sub_comm]
    congr 1; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    ring
  have hZ_mem : ∀ j, MemLp (fun ω ↦ (Y ω - μ) j) 2 P :=
    fun j ↦ HasIsotropicCov.memLp_sub_mean hY j
  have hZ_zero : ∀ j, ∫ ω, (Y ω - μ) j ∂P = 0 :=
    fun j ↦ HasIsotropicCov.integral_sub_mean_eq_zero hY j
  rw [hrewrite, integral_quadLoss_const_add M (μ - B *ᵥ μ)
    (memLp_mulVec hZ_mem (1 - B)) (integral_mulVec_eq_zero hZ_mem hZ_zero (1 - B))]
  congr 1
  simp_rw [quadLoss_mulVec M (1 - B)]
  exact integral_quadLoss_centered_eq_trace hY ((1 - B)ᵀ * M * (1 - B))

/-- Integrability of the estimation error `fun ω ↦ quadLoss M (μ - B *ᵥ Y ω)` under
`HasIsotropicCov Y μ sigmaSq P`. -/
theorem integrable_quadLoss_sub_mulVec_mean {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (M B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ quadLoss M (μ - B *ᵥ Y ω)) P :=
  integrable_quadLoss
    (fun i ↦ (memLp_const (μ i)).sub (memLp_mulVec (HasIsotropicCov.memLp hY) B i)) M

/-- **Estimation MSE identity (bias-variance decomposition)**: under
`HasIsotropicCov Y μ sigmaSq P`, for every weight matrix `M : Matrix ι ι ℝ` and linear estimator
matrix `B : Matrix ι ι ℝ`,
$\mathbb{E}[\|\mu - B Y\|_M^2] = \|\mu - B\mu\|_M^2 + \sigma^2\,\mathrm{tr}(B B^{\mathsf{T}} M)$. -/
theorem integral_quadLoss_sub_mulVec_mean {Y : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (M B : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (μ - B *ᵥ Y ω) ∂P =
      quadLoss M (μ - B *ᵥ μ) + sigmaSq * Matrix.trace (B * Bᵀ * M) := by
  have hrewrite : (fun ω ↦ quadLoss M (μ - B *ᵥ Y ω)) =
      fun ω ↦ quadLoss M ((μ - B *ᵥ μ) + (-B) *ᵥ (Y ω - μ)) := by
    ext ω; congr 1; ext i
    simp only [Pi.add_apply, Pi.sub_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec_sub]
    ring
  have hZ_mem : ∀ j, MemLp (fun ω ↦ (Y ω - μ) j) 2 P :=
    fun j ↦ HasIsotropicCov.memLp_sub_mean hY j
  have hZ_zero : ∀ j, ∫ ω, (Y ω - μ) j ∂P = 0 :=
    fun j ↦ HasIsotropicCov.integral_sub_mean_eq_zero hY j
  rw [hrewrite, integral_quadLoss_const_add M (μ - B *ᵥ μ)
    (memLp_mulVec hZ_mem (-B)) (integral_mulVec_eq_zero hZ_mem hZ_zero (-B))]
  congr 1
  have hneg : (fun ω ↦ quadLoss M ((-B) *ᵥ (Y ω - μ))) =
      fun ω ↦ quadLoss (Bᵀ * M * B) (Y ω - μ) := by
    ext ω; rw [Matrix.neg_mulVec, quadLoss_neg, quadLoss_mulVec]
  rw [hneg, integral_quadLoss_centered_eq_trace hY (Bᵀ * M * B),
    Matrix.trace_mul_comm (Bᵀ * M) B, Matrix.mul_assoc]

/-- **Out-of-sample predictive MSE decomposition**: for an independent isotropic copy `Y_tilde`
(`IndepFun Y Y_tilde P`, `HasIsotropicCov Y_tilde μ sigmaSq P`),
$\mathbb{E}[\|\widetilde{Y} - B Y\|_M^2] =
\sigma^2\,\mathrm{tr}(M) + \mathbb{E}[\|\mu - B Y\|_M^2]$. -/
theorem integral_quadLoss_indep_sub_mulVec {Y Y_tilde : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    (hY : HasIsotropicCov Y μ sigmaSq P) (hY_tilde : HasIsotropicCov Y_tilde μ sigmaSq P)
    (hindep : IndepFun Y Y_tilde P) (M B : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P =
      sigmaSq * M.trace + ∫ ω, quadLoss M (μ - B *ᵥ Y ω) ∂P := by
  let U : Ω → ι → ℝ := fun ω ↦ Y_tilde ω - μ
  let V : Ω → ι → ℝ := fun ω ↦ μ - B *ᵥ Y ω
  have hU_mem : ∀ i, MemLp (fun ω ↦ U ω i) 2 P :=
    fun i ↦ HasIsotropicCov.memLp_sub_mean hY_tilde i
  have hV_mem : ∀ j, MemLp (fun ω ↦ V ω j) 2 P :=
    fun j ↦ (memLp_const (μ j)).sub (memLp_mulVec (HasIsotropicCov.memLp hY) B j)
  have horth : ∀ i j, ∫ ω, U ω i * V ω j ∂P = 0 := by
    intro i j
    have hmV : Measurable (fun y : ι → ℝ ↦ μ j - ∑ k : ι, B j k * y k) :=
      measurable_const.sub
        (Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k))
    have hind : IndepFun (fun ω ↦ U ω i) (fun ω ↦ V ω j) P :=
      (hindep.comp hmV ((measurable_pi_apply i).sub measurable_const)).symm
    change ∫ ω, ((fun ω' ↦ U ω' i) * (fun ω' ↦ V ω' j)) ω ∂P = 0
    rw [hind.integral_mul_eq_mul_integral (hU_mem i).aestronglyMeasurable
      (hV_mem j).aestronglyMeasurable]
    simp only [U, Pi.sub_apply]
    rw [HasIsotropicCov.integral_sub_mean_eq_zero hY_tilde i, zero_mul]
  have hsplit : (fun ω ↦ quadLoss M (Y_tilde ω - B *ᵥ Y ω)) =
      fun ω ↦ quadLoss M (U ω + V ω) := by
    ext ω; congr 1; ext i; simp only [U, V, Pi.add_apply, Pi.sub_apply]; ring
  rw [hsplit, integral_quadLoss_add_of_orthog M hU_mem hV_mem horth,
    integral_quadLoss_centered_eq_trace hY_tilde M]

/-- **Out-of-sample predictive risk via in-sample residual risk**: for independent isotropic
vectors `Y` and `Y_tilde`,
$\mathbb{E}[\|\widetilde{Y} - B Y\|_M^2]
= \mathbb{E}[\|B Y - Y\|_M^2] + \sigma^2\,\mathrm{tr}(M(B + B^{\mathsf{T}}))$. -/
theorem integral_quadLoss_indep_sub_mulVec_eq_residual_add {Y Y_tilde : Ω → ι → ℝ} {μ : ι → ℝ}
    {sigmaSq : ℝ} (hY : HasIsotropicCov Y μ sigmaSq P)
    (hY_tilde : HasIsotropicCov Y_tilde μ sigmaSq P) (hindep : IndepFun Y Y_tilde P)
    (M B : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P =
      (∫ ω, quadLoss M (B *ᵥ Y ω - Y ω) ∂P) + sigmaSq * Matrix.trace (M * (B + Bᵀ)) := by
  rw [integral_quadLoss_indep_sub_mulVec hY hY_tilde hindep M B,
    integral_quadLoss_sub_mulVec_mean hY M B, integral_quadLoss_mulVec_sub_self hY M B,
    ← trace_sub_trace_one_sub_add_trace_eq M B]
  ring

/-- Symmetric specialization of out-of-sample predictive risk: when `M.IsSymm`,
$\mathbb{E}[\|\widetilde{Y} - B Y\|_M^2]
= \mathbb{E}[\|B Y - Y\|_M^2] + 2\sigma^2\,\mathrm{tr}(M B)$. -/
theorem integral_quadLoss_indep_sub_mulVec_eq_residual_add_two_mul_of_isSymm
    {Y Y_tilde : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ} (hY : HasIsotropicCov Y μ sigmaSq P)
    (hY_tilde : HasIsotropicCov Y_tilde μ sigmaSq P) (hindep : IndepFun Y Y_tilde P)
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (B : Matrix ι ι ℝ) :
    ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P =
      (∫ ω, quadLoss M (B *ᵥ Y ω - Y ω) ∂P) + 2 * sigmaSq * Matrix.trace (M * B) := by
  rw [integral_quadLoss_indep_sub_mulVec_eq_residual_add hY hY_tilde hindep M B,
    trace_mul_add_transpose_eq_two_mul_of_isSymm hM B]
  ring

/-- **Unconditional Generalized Mallows' $C_p$ Unbiasedness**: for any weight matrix
`M : Matrix ι ι ℝ`, any linear estimator matrix `B : Matrix ι ι ℝ`, independent isotropic
vectors `Y, Y_tilde : Ω → ι → ℝ`, and any integrable unbiased noise-variance estimator
`sigmaSqHat : Ω → ℝ` (`∫ ω, sigmaSqHat ω ∂P = sigmaSq`),
$\mathbb{E}[C_p(M, B, \hat{\sigma}^2; Y)] = \mathbb{E}[\|\widetilde{Y} - B Y\|_M^2]$. -/
theorem integral_mallowsCp_eq {Y Y_tilde : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    {sigmaSqHat : Ω → ℝ} (hY : HasIsotropicCov Y μ sigmaSq P)
    (hY_tilde : HasIsotropicCov Y_tilde μ sigmaSq P) (hindep : IndepFun Y Y_tilde P)
    (hsigma_int : Integrable sigmaSqHat P) (hsigma_eq : ∫ ω, sigmaSqHat ω ∂P = sigmaSq)
    (M B : Matrix ι ι ℝ) :
    ∫ ω, mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P =
      ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P := by
  simp only [mallowsCp_def]
  rw [integral_add (integrable_quadLoss_mulVec_sub_self hY M B)
      (hsigma_int.mul_const (Matrix.trace (M * (B + Bᵀ)))),
    integral_mul_const, hsigma_eq,
    integral_quadLoss_indep_sub_mulVec_eq_residual_add hY hY_tilde hindep M B]

/-- **Generalized Mallows' $C_p$ Unbiasedness for Symmetric Weight Matrices (`M.IsSymm`)**:
packages integrability of $C_p$ and out-of-sample predictive loss together with exact unbiasedness
of both `mallowsCp` and its symmetric `2 * sigmaSqHat ω * (M * B).trace` form. -/
theorem mallowsCp_unbiased_of_isSymm {Y Y_tilde : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    {sigmaSqHat : Ω → ℝ} (hY : HasIsotropicCov Y μ sigmaSq P)
    (hY_tilde : HasIsotropicCov Y_tilde μ sigmaSq P) (hindep : IndepFun Y Y_tilde P)
    (hsigma_int : Integrable sigmaSqHat P) (hsigma_eq : ∫ ω, sigmaSqHat ω ∂P = sigmaSq)
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ mallowsCp M B (sigmaSqHat ω) (Y ω)) P ∧
      Integrable (fun ω ↦ quadLoss M (Y_tilde ω - B *ᵥ Y ω)) P ∧
      ∫ ω, mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P =
        ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ∧
      ∫ ω, (quadLoss M (B *ᵥ Y ω - Y ω) + 2 * sigmaSqHat ω * Matrix.trace (M * B)) ∂P =
        ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P := by
  refine ⟨integrable_mallowsCp hY hsigma_int M B,
    integrable_quadLoss_indep_sub_mulVec hY hY_tilde M B,
    integral_mallowsCp_eq hY hY_tilde hindep hsigma_int hsigma_eq M B, ?_⟩
  simp_rw [← mallowsCp_eq_of_isSymm hM B _ _]
  exact integral_mallowsCp_eq hY hY_tilde hindep hsigma_int hsigma_eq M B

/-- **Generalized Mallows' $C_p$ Unbiasedness for Positive-Definite Weight Matrices (`M.PosDef`)**:
under Mallows' positive-definite loss hypothesis `M.PosDef`, `mallowsCp` and its symmetric
`2 * sigmaSqHat ω * (M * B).trace` form are integrable unbiased estimators of the nonnegative
out-of-sample predictive risk `∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ≥ 0`. -/
theorem mallowsCp_unbiased_of_posDef {Y Y_tilde : Ω → ι → ℝ} {μ : ι → ℝ} {sigmaSq : ℝ}
    {sigmaSqHat : Ω → ℝ} (hY : HasIsotropicCov Y μ sigmaSq P)
    (hY_tilde : HasIsotropicCov Y_tilde μ sigmaSq P) (hindep : IndepFun Y Y_tilde P)
    (hsigma_int : Integrable sigmaSqHat P) (hsigma_eq : ∫ ω, sigmaSqHat ω ∂P = sigmaSq)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ mallowsCp M B (sigmaSqHat ω) (Y ω)) P ∧
      Integrable (fun ω ↦ quadLoss M (Y_tilde ω - B *ᵥ Y ω)) P ∧
      ∫ ω, mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P =
        ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ∧
      ∫ ω, (quadLoss M (B *ᵥ Y ω - Y ω) + 2 * sigmaSqHat ω * Matrix.trace (M * B)) ∂P =
        ∫ ω, quadLoss M (Y_tilde ω - B *ᵥ Y ω) ∂P ∧
      0 ≤ ∫ ω, mallowsCp M B (sigmaSqHat ω) (Y ω) ∂P := by
  have hM_symm : M.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hM.isHermitian
  obtain ⟨hint₁, hint₂, heq₁, heq₂⟩ :=
    mallowsCp_unbiased_of_isSymm hY hY_tilde hindep hsigma_int hsigma_eq hM_symm B
  refine ⟨hint₁, hint₂, heq₁, heq₂, ?_⟩
  rw [heq₁]
  exact integral_nonneg fun ω ↦ quadLoss_nonneg_of_posSemidef hM.posSemidef _

end RiskIdentities

end ProbabilityTheory
