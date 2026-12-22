module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Matrix-Weighted Means, Variance, and Bakry--Émery Curvature

This module defines matrix-weighted total mass, means, and variances for vector-valued functions
on Euclidean domains `Ω ⊆ EuclideanSpace ℝ (Fin n)` with matrix-valued weights
`M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ` (equipped with the Euclidean operator
norm `Matrix.Norms.L2Operator`), together with coordinate partial derivatives, the matrix
Bakry--Émery curvature tensor, and the Kronecker block metric.

## Main declarations

- `ProbabilityTheory.matrixWeightTotal`, `ProbabilityTheory.matrixWeightedMean`,
  `ProbabilityTheory.matrixWeightedVar`: total matrix mass $\mathcal{Z}_M = \int_\Omega M$,
  matrix-weighted mean $\bar{f}_M = \mathcal{Z}_M^{-1} \int_\Omega M f$, and matrix-weighted
  variance $\mathrm{Var}_M(f) = \int_\Omega (f - \bar{f}_M)^{\mathsf{T}} M (f - \bar{f}_M)$.
- `ProbabilityTheory.partialDerivMatrix`, `ProbabilityTheory.secondPartialDerivMatrix`,
  `ProbabilityTheory.matrixCurvatureBlock`, `ProbabilityTheory.matrixOfBlocks`,
  `ProbabilityTheory.matrixCurvature`, `ProbabilityTheory.matrixBlockMetric`: coordinate partial
  Fréchet derivatives of `M`, the $(i, j)$ Bakry--Émery curvature block
  $(\partial_i M) M^{-1} (\partial_j M) - \partial_{ij} M$, block-matrix assembly on
  `Fin n × Fin d`, the matrix Bakry--Émery curvature tensor $\mathcal{K}_M(g)$, and the Kronecker
  block metric $I_n \otimes M(g)$.
- `ProbabilityTheory.matrixOfBlocks_add`, `ProbabilityTheory.matrixOfBlocks_sub`,
  `ProbabilityTheory.matrixOfBlocks_smul`, `ProbabilityTheory.isHermitian_matrixOfBlocks`,
  `ProbabilityTheory.dotProduct_matrixOfBlocks_mulVec`,
  `ProbabilityTheory.matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg`,
  `ProbabilityTheory.dotProduct_kronecker_one_left_mulVec`,
  `ProbabilityTheory.dotProduct_kronecker_one_right_mulVec`,
  `ProbabilityTheory.kronecker_one_right_eq_matrixOfBlocks`,
  `ProbabilityTheory.kronecker_one_left_eq_matrixOfBlocks`: algebraic, symmetry, and quadratic-form
  identities for block matrices and Kronecker products with the identity.
- `ProbabilityTheory.posDef_matrixWeightTotal`: strict positive definiteness of the total matrix
  mass for continuous positive-definite weights on nonempty open sets.
- `ProbabilityTheory.integrableOn_mulVec_of_posSemidef`: integrability of `g ↦ M g *ᵥ f g` from
  integrability of `M` and of the quadratic form `g ↦ f g ⬝ᵥ (M g *ᵥ f g)`.
- `ProbabilityTheory.matrixWeightedVar_nonneg`, `ProbabilityTheory.matrixWeightedVar_eq_sub`:
  nonnegativity of the matrix-weighted variance for positive-semidefinite weights and the variance
  decomposition identity $\mathrm{Var}_M(f) = \int_\Omega f^{\mathsf{T}} M f -
  \bar{f}_M^{\mathsf{T}} \mathcal{Z}_M \bar{f}_M$.

## References

* Nikhil Bansal, Yunbum Kook, *A simpler proof of the Matrix Spencer Theorem*, arXiv:2609.16100
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Matrix-Weighted Total Mass, Mean, and Variance -/

/-- The total matrix mass `∫ g in Ω, M g` of a matrix-valued weight `M` on `Ω`. -/
noncomputable def matrixWeightTotal {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Matrix (Fin d) (Fin d) ℝ :=
  ∫ g in Ω, M g

/-- Definitional equation for `ProbabilityTheory.matrixWeightTotal`. -/
theorem matrixWeightTotal_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    matrixWeightTotal M Ω = ∫ g in Ω, M g :=
  rfl

/-- The matrix-weighted mean `(∫ g in Ω, M g)⁻¹ *ᵥ ∫ g in Ω, M g *ᵥ f g` of `f` on `Ω`. -/
noncomputable def matrixWeightedMean {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) : Fin d → ℝ :=
  (matrixWeightTotal M Ω)⁻¹ *ᵥ ∫ g in Ω, M g *ᵥ f g

/-- Definitional equation for `ProbabilityTheory.matrixWeightedMean`. -/
theorem matrixWeightedMean_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) :
    matrixWeightedMean M Ω f = (matrixWeightTotal M Ω)⁻¹ *ᵥ ∫ g in Ω, M g *ᵥ f g :=
  rfl

/-- The matrix-weighted variance `∫ g in Ω, (f g - mean) ⬝ᵥ (M g *ᵥ (f g - mean))` of `f` on
`Ω`. -/
noncomputable def matrixWeightedVar {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) : ℝ :=
  ∫ g in Ω, (f g - matrixWeightedMean M Ω f) ⬝ᵥ (M g *ᵥ (f g - matrixWeightedMean M Ω f))

/-- Definitional equation for `ProbabilityTheory.matrixWeightedVar`. -/
theorem matrixWeightedVar_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ) :
    matrixWeightedVar M Ω f =
      ∫ g in Ω, (f g - matrixWeightedMean M Ω f) ⬝ᵥ (M g *ᵥ (f g - matrixWeightedMean M Ω f)) :=
  rfl

/-! ### 2. Partial Derivatives, Bakry--Émery Curvature Tensor, and Block Metric -/

/-- The `i`-th partial Fréchet derivative `fderiv ℝ M g (EuclideanSpace.single i 1)` of a matrix
field `M` at `g`. -/
noncomputable def partialDerivMatrix {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (i : Fin n) (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin d) (Fin d) ℝ :=
  fderiv ℝ M g (EuclideanSpace.single i 1)

/-- Definitional equation for `ProbabilityTheory.partialDerivMatrix`. -/
theorem partialDerivMatrix_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (i : Fin n) (g : EuclideanSpace ℝ (Fin n)) :
    partialDerivMatrix M i g = fderiv ℝ M g (EuclideanSpace.single i 1) :=
  rfl

/-- The `(i, j)`-th second partial Fréchet derivative
`fderiv ℝ (fderiv ℝ M) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)` of a matrix
field `M` at `g`. -/
noncomputable def secondPartialDerivMatrix {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin n) (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin d) (Fin d) ℝ :=
  fderiv ℝ (fderiv ℝ M) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional equation for `ProbabilityTheory.secondPartialDerivMatrix`. -/
theorem secondPartialDerivMatrix_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin n) (g : EuclideanSpace ℝ (Fin n)) :
    secondPartialDerivMatrix M i j g =
      fderiv ℝ (fderiv ℝ M) g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- The `(i, j)`-th `d × d` block
`partialDerivMatrix M i g * (M g)⁻¹ * partialDerivMatrix M j g - secondPartialDerivMatrix M i j g`
of the matrix Bakry--Émery curvature tensor at `g`. -/
noncomputable def matrixCurvatureBlock {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  partialDerivMatrix M i g * (M g)⁻¹ * partialDerivMatrix M j g -
    secondPartialDerivMatrix M i j g

/-- Definitional equation for `ProbabilityTheory.matrixCurvatureBlock`. -/
theorem matrixCurvatureBlock_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    matrixCurvatureBlock M g i j =
      partialDerivMatrix M i g * (M g)⁻¹ * partialDerivMatrix M j g -
        secondPartialDerivMatrix M i j g :=
  rfl

/-- Assemble an `n × n` family of `d × d` matrices into a single `(n * d) × (n * d)` matrix
indexed by `Fin n × Fin d`. -/
def matrixOfBlocks {n d : ℕ} (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Definitional equation for `ProbabilityTheory.matrixOfBlocks`. -/
theorem matrixOfBlocks_def {n d : ℕ} (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    matrixOfBlocks B = Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2 :=
  rfl

/-- Entry evaluation of `ProbabilityTheory.matrixOfBlocks`. -/
@[simp, grind =]
theorem matrixOfBlocks_apply {n d : ℕ} (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ)
    (p q : Fin n × Fin d) :
    matrixOfBlocks B p q = B p.1 q.1 p.2 q.2 :=
  rfl

/-- The matrix Bakry--Émery curvature tensor `matrixOfBlocks (matrixCurvatureBlock M g)` of `M`
at `g`. -/
noncomputable def matrixCurvature {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  matrixOfBlocks (matrixCurvatureBlock M g)

/-- Definitional equation for `ProbabilityTheory.matrixCurvature`. -/
theorem matrixCurvature_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    matrixCurvature M g = matrixOfBlocks (matrixCurvatureBlock M g) :=
  rfl

/-- Entry evaluation of `ProbabilityTheory.matrixCurvature`. -/
@[simp]
theorem matrixCurvature_apply {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (p q : Fin n × Fin d) :
    matrixCurvature M g p q = matrixCurvatureBlock M g p.1 q.1 p.2 q.2 :=
  rfl

/-- The Kronecker block metric `(1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M g` associated with `M`
at `g`. -/
def matrixBlockMetric {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M g

/-- Definitional equation for `ProbabilityTheory.matrixBlockMetric`. -/
theorem matrixBlockMetric_def {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    matrixBlockMetric M g = (1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ M g :=
  rfl

/-- Entry evaluation of `ProbabilityTheory.matrixBlockMetric`. -/
@[simp]
theorem matrixBlockMetric_apply {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (p q : Fin n × Fin d) :
    matrixBlockMetric M g p q = if p.1 = q.1 then M g p.2 q.2 else 0 := by
  rw [matrixBlockMetric_def]
  simp [Matrix.one_apply]

/-! ### 3. Block Matrix and Kronecker Quadratic-Form Algebra -/

/-- Block-matrix assembly commutes with entrywise addition of blocks. -/
@[simp]
theorem matrixOfBlocks_add {n d : ℕ} (B₁ B₂ : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    matrixOfBlocks (fun i j ↦ B₁ i j + B₂ i j) = matrixOfBlocks B₁ + matrixOfBlocks B₂ := by
  ext p q
  simp

/-- Block-matrix assembly commutes with entrywise subtraction of blocks. -/
@[simp]
theorem matrixOfBlocks_sub {n d : ℕ} (B₁ B₂ : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    matrixOfBlocks (fun i j ↦ B₁ i j - B₂ i j) = matrixOfBlocks B₁ - matrixOfBlocks B₂ := by
  ext p q
  simp

/-- Block-matrix assembly commutes with scalar multiplication of blocks. -/
@[simp]
theorem matrixOfBlocks_smul {n d : ℕ} (c : ℝ) (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    matrixOfBlocks (fun i j ↦ c • B i j) = c • matrixOfBlocks B := by
  ext p q
  simp

/-- A block matrix `matrixOfBlocks B` is Hermitian whenever `(B i j)ᴴ = B j i` for all block
indices `i, j`. -/
theorem isHermitian_matrixOfBlocks {n d : ℕ} {B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, (B i j)ᴴ = B j i) : (matrixOfBlocks B).IsHermitian := by
  ext p q
  simpa [Matrix.conjTranspose_apply] using congr_fun₂ (hB q.1 p.1) p.2 q.2

/-- Quadratic form of `matrixOfBlocks B` evaluated on a block vector `Function.uncurry u`. -/
theorem dotProduct_matrixOfBlocks_mulVec {n d : ℕ}
    (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) (u : Fin n → Fin d → ℝ) :
    Function.uncurry u ⬝ᵥ (matrixOfBlocks B *ᵥ Function.uncurry u) =
      ∑ i, ∑ j, u i ⬝ᵥ (B i j *ᵥ u j) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Function.uncurry_apply_pair,
    matrixOfBlocks_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

/-- A Hermitian block matrix `matrixOfBlocks B` is positive semidefinite if its block quadratic
form `∑ i, ∑ j, u i ⬝ᵥ (B i j *ᵥ u j)` is nonnegative for every `u : Fin n → Fin d → ℝ`. -/
theorem matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg {n d : ℕ}
    {B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hHerm : (matrixOfBlocks B).IsHermitian)
    (hNonneg : ∀ u : Fin n → Fin d → ℝ, 0 ≤ ∑ i, ∑ j, u i ⬝ᵥ (B i j *ᵥ u j)) :
    (matrixOfBlocks B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
  have hz : z = Function.uncurry (fun i a ↦ z (i, a)) := rfl
  rw [star_trivial, hz, dotProduct_matrixOfBlocks_mulVec]
  exact hNonneg (fun i a ↦ z (i, a))

/-- Express `C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)` as a block matrix with diagonal-multiple
blocks `C i j • 1`. -/
theorem kronecker_one_right_eq_matrixOfBlocks {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) :
    (C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      matrixOfBlocks (fun i j ↦ C i j • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext p q
  simp [Matrix.one_apply]

/-- Express `(1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A` as a block-diagonal matrix with blocks `A`. -/
theorem kronecker_one_left_eq_matrixOfBlocks {n d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) =
      matrixOfBlocks (fun i j ↦ if i = j then A else 0) := by
  ext p q
  simp only [kroneckerMap_apply, matrixOfBlocks_apply]
  rw [apply_ite (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M p.2 q.2)]
  simp [Matrix.one_apply]

/-- Quadratic form of `(1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A` on a block vector
`Function.uncurry u`. -/
theorem dotProduct_kronecker_one_left_mulVec {n d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (u : Fin n → Fin d → ℝ) :
    Function.uncurry u ⬝ᵥ (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ A) *ᵥ Function.uncurry u) =
      ∑ i, u i ⬝ᵥ (A *ᵥ u i) := by
  rw [kronecker_one_left_eq_matrixOfBlocks, dotProduct_matrixOfBlocks_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

/-- Quadratic form of `C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)` on a block vector
`Function.uncurry u`. -/
theorem dotProduct_kronecker_one_right_mulVec {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → Fin d → ℝ) :
    Function.uncurry u ⬝ᵥ ((C ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ Function.uncurry u) =
      ∑ i, ∑ j, C i j * (u i ⬝ᵥ u j) := by
  rw [kronecker_one_right_eq_matrixOfBlocks, dotProduct_matrixOfBlocks_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### 4. Positivity of Total Matrix Mass and Variance Identities -/

private noncomputable def entryCLM (d : ℕ) (a b : Fin d) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun A ↦ by
      change ‖A a b‖ ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm A a b

@[simp]
private lemma entryCLM_apply (d : ℕ) (a b : Fin d) (A : Matrix (Fin d) (Fin d) ℝ) :
    entryCLM d a b A = A a b :=
  rfl

private noncomputable def dotCLM (d : ℕ) (u : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ u ⬝ᵥ v
      map_add' := fun v w ↦ dotProduct_add u v w
      map_smul' := fun c v ↦ dotProduct_smul c u v }
    (Fintype.card (Fin d) * ‖u‖) fun v ↦ by
      change |u ⬝ᵥ v| ≤ Fintype.card (Fin d) * ‖u‖ * ‖v‖
      simp only [dotProduct]
      calc |∑ i : Fin d, u i * v i|
          ≤ ∑ i : Fin d, |u i * v i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, ‖u i‖ * ‖v i‖ := by simp [abs_mul]
        _ ≤ ∑ _i : Fin d, ‖u‖ * ‖v‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (norm_nonneg _) (norm_nonneg _)
        _ = Fintype.card (Fin d) * ‖u‖ * ‖v‖ := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

@[simp]
private lemma dotCLM_apply (d : ℕ) (u v : Fin d → ℝ) : dotCLM d u v = u ⬝ᵥ v :=
  rfl

private noncomputable def quadCLM (d : ℕ) (u : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ u ⬝ᵥ (A *ᵥ u)
      map_add' := fun A B ↦ by rw [add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [smul_mulVec, dotProduct_smul] }
    ((Fintype.card (Fin d) : ℝ) ^ 2 * ‖u‖ ^ 2) fun A ↦ by
      change |u ⬝ᵥ (A *ᵥ u)| ≤ (Fintype.card (Fin d) : ℝ) ^ 2 * ‖u‖ ^ 2 * ‖A‖
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      calc |∑ a : Fin d, ∑ b : Fin d, u a * (A a b * u b)|
          ≤ ∑ a : Fin d, |∑ b : Fin d, u a * (A a b * u b)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a : Fin d, ∑ b : Fin d, |u a * (A a b * u b)| :=
            Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a : Fin d, ∑ b : Fin d, ‖u a‖ * (‖A a b‖ * ‖u b‖) := by
            simp [abs_mul]
        _ ≤ ∑ _a : Fin d, ∑ _b : Fin d, ‖u‖ * (‖A‖ * ‖u‖) := by
            refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
            refine mul_le_mul (norm_le_pi_norm u a)
              (mul_le_mul (Matrix.norm_apply_le_l2_opNorm A a b) (norm_le_pi_norm u b)
                (norm_nonneg _) (norm_nonneg _))
              (by positivity) (norm_nonneg _)
        _ = (Fintype.card (Fin d) : ℝ) ^ 2 * ‖u‖ ^ 2 * ‖A‖ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring

@[simp]
private lemma quadCLM_apply (d : ℕ) (u : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    quadCLM d u A = u ⬝ᵥ (A *ᵥ u) :=
  rfl

private lemma dotProduct_mulVec_comm_of_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (u v : Fin d → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have h := hA.star_dotProduct_mulVec_comm u v
  simpa using h

private lemma abs_dotProduct_mulVec_le_of_posSemidef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (u v : Fin d → ℝ) :
    |u ⬝ᵥ (A *ᵥ v)| ≤ (u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v)) / 2 := by
  have hcomm : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) :=
    dotProduct_mulVec_comm_of_isHermitian hA.isHermitian v u
  have hsub : 0 ≤ (u - v) ⬝ᵥ (A *ᵥ (u - v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u - v)
  have hadd : 0 ≤ (u + v) ⬝ᵥ (A *ᵥ (u + v)) := by
    simpa using hA.dotProduct_mulVec_nonneg (u + v)
  have hsub' : (u - v) ⬝ᵥ (A *ᵥ (u - v)) =
      u ⬝ᵥ (A *ᵥ u) - 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
    ring
  have hadd' : (u + v) ⬝ᵥ (A *ᵥ (u + v)) =
      u ⬝ᵥ (A *ᵥ u) + 2 * (u ⬝ᵥ (A *ᵥ v)) + v ⬝ᵥ (A *ᵥ v) := by
    simp only [mulVec_add, add_dotProduct, dotProduct_add, hcomm]
    ring
  rw [abs_le]
  constructor <;> linarith

private lemma aemeasurable_matrix_of_integrableOn {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hInt : IntegrableOn M Ω volume) :
    AEMeasurable M (volume.restrict Ω) := by
  refine aemeasurable_pi_iff.mpr fun a ↦ aemeasurable_pi_iff.mpr fun b ↦ ?_
  exact ((entryCLM d a b).continuous.comp_aestronglyMeasurable
    hInt.aestronglyMeasurable).aemeasurable

private lemma ae_posSemidef_of_forall_mem {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hInt : IntegrableOn M Ω volume)
    (hPSD : ∀ g ∈ Ω, (M g).PosSemidef) :
    ∀ᵐ g ∂(volume.restrict Ω), (M g).PosSemidef := by
  have hMeas : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef} :=
    isClosed_setOfPred_posSemidef.measurableSet
  have hNull : NullMeasurableSet (M ⁻¹' {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef})
      (volume.restrict Ω) :=
    (aemeasurable_matrix_of_integrableOn hInt).nullMeasurable hMeas
  rw [ae_iff]
  have hCompl : {g | ¬ (M g).PosSemidef} =
      (M ⁻¹' {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef})ᶜ := rfl
  rw [hCompl, Measure.restrict_apply₀ hNull.compl]
  have hEmpty : (M ⁻¹' {A : Matrix (Fin d) (Fin d) ℝ | A.PosSemidef})ᶜ ∩ Ω = ∅ := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hg
    exact hnot (hPSD g hg)
  rw [hEmpty, measure_empty]

private lemma ae_posDef_of_forall_mem {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hInt : IntegrableOn M Ω volume)
    (hPos : ∀ g ∈ Ω, (M g).PosDef) :
    ∀ᵐ g ∂(volume.restrict Ω), (M g).PosDef := by
  have hMeas : MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | A.PosDef} :=
    TauCeti.measurableSet_setOfPred_posDef
  have hNull : NullMeasurableSet (M ⁻¹' {A : Matrix (Fin d) (Fin d) ℝ | A.PosDef})
      (volume.restrict Ω) :=
    (aemeasurable_matrix_of_integrableOn hInt).nullMeasurable hMeas
  rw [ae_iff]
  have hCompl : {g | ¬ (M g).PosDef} =
      (M ⁻¹' {A : Matrix (Fin d) (Fin d) ℝ | A.PosDef})ᶜ := rfl
  rw [hCompl, Measure.restrict_apply₀ hNull.compl]
  have hEmpty : (M ⁻¹' {A : Matrix (Fin d) (Fin d) ℝ | A.PosDef})ᶜ ∩ Ω = ∅ := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hnot hg
    exact hnot (hPos g hg)
  rw [hEmpty, measure_empty]

private lemma isHermitian_matrixWeightTotal_of_ae {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hInt : IntegrableOn M Ω volume)
    (hae : ∀ᵐ g ∂(volume.restrict Ω), (M g).IsHermitian) :
    (matrixWeightTotal M Ω).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, star_trivial, matrixWeightTotal_def]
  have h1 := (entryCLM d b a).integral_comp_comm hInt
  have h2 := (entryCLM d a b).integral_comp_comm hInt
  simp only [entryCLM_apply] at h1 h2
  rw [← h1, ← h2]
  refine integral_congr_ae ?_
  filter_upwards [hae] with g hg
  simpa [Matrix.conjTranspose_apply] using congr_fun₂ hg a b

/-- The total matrix mass `matrixWeightTotal M Ω` is positive definite when `Ω` is nonempty and
open and `M` is continuous, integrable on `Ω`, and pointwise positive definite on `Ω`. -/
theorem posDef_matrixWeightTotal {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (hΩ_ne : Ω.Nonempty) (hΩ_open : IsOpen Ω) (hCont : ContinuousOn M Ω)
    (hInt : IntegrableOn M Ω volume) (hPos : ∀ g ∈ Ω, (M g).PosDef) :
    (matrixWeightTotal M Ω).PosDef := by
  have haeHerm : ∀ᵐ g ∂(volume.restrict Ω), (M g).IsHermitian :=
    (ae_posDef_of_forall_mem hInt hPos).mono fun _ hg ↦ hg.isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_matrixWeightTotal_of_ae hInt haeHerm) fun x hx ↦ ?_
  have hcomm := (quadCLM d x).integral_comp_comm hInt
  simp only [quadCLM_apply] at hcomm
  rw [star_trivial, matrixWeightTotal_def, ← hcomm]
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ x ⬝ᵥ (M g *ᵥ x)
  have hφ_int : IntegrableOn φ Ω volume := (quadCLM d x).integrable_comp hInt
  have hφ_nonneg : 0 ≤ᵐ[volume.restrict Ω] φ := by
    refine ae_restrict_of_forall_mem hΩ_open.measurableSet fun g hg ↦ ?_
    simpa [φ] using (hPos g hg).dotProduct_mulVec_pos hx |>.le
  obtain ⟨g₀, hg₀⟩ := hΩ_ne
  have hg₀_pos : 0 < φ g₀ := by simpa [φ] using (hPos g₀ hg₀).dotProduct_mulVec_pos hx
  have hφ_contAt : ContinuousAt φ g₀ :=
    ((quadCLM d x).continuous.continuousOn.comp hCont (Set.mapsTo_image M Ω)).continuousAt
      (hΩ_open.mem_nhds hg₀)
  have hnhds : Ω ∩ {g | φ g₀ / 2 < φ g} ∈ nhds g₀ :=
    Filter.inter_mem (hΩ_open.mem_nhds hg₀)
      (hφ_contAt.eventually (eventually_gt_nhds (half_lt_self hg₀_pos)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hball_sub : Metric.ball g₀ r ⊆ Function.support φ ∩ Ω := by
    intro g hg
    obtain ⟨hgΩ, hglt⟩ := hr_sub hg
    exact ⟨ne_of_gt ((half_pos hg₀_pos).trans hglt), hgΩ⟩
  have hmeas_pos : 0 < volume (Function.support φ ∩ Ω) :=
    lt_of_lt_of_le (Metric.measure_ball_pos volume g₀ hr_pos) (measure_mono hball_sub)
  exact (setIntegral_pos_iff_support_of_nonneg_ae hφ_nonneg hφ_int).mpr hmeas_pos

/-- If `M` is integrable on `Ω` and pointwise positive semidefinite on `Ω`, and `f` is
a.e.-strongly measurable with `g ↦ f g ⬝ᵥ (M g *ᵥ f g)` integrable on `Ω`, then
`g ↦ M g *ᵥ f g` is integrable on `Ω`. -/
theorem integrableOn_mulVec_of_posSemidef {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ)
    (hIntM : IntegrableOn M Ω volume)
    (hPSD : ∀ g ∈ Ω, (M g).PosSemidef)
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hIntQuad : IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume) :
    IntegrableOn (fun g ↦ M g *ᵥ f g) Ω volume := by
  rw [IntegrableOn, integrable_pi_iff]
  intro a
  have hMeas : AEStronglyMeasurable (fun g ↦ (M g *ᵥ f g) a) (volume.restrict Ω) := by
    simp_rw [Matrix.mulVec, dotProduct]
    refine Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d))
      fun b _ ↦ ?_
    have hMab : AEStronglyMeasurable (fun g ↦ M g a b) (volume.restrict Ω) :=
      (entryCLM d a b).continuous.comp_aestronglyMeasurable hIntM.aestronglyMeasurable
    have hfb : AEStronglyMeasurable (fun g ↦ f g b) (volume.restrict Ω) :=
      (continuous_apply b).comp_aestronglyMeasurable hf
    exact hMab.mul hfb
  have hMaa : Integrable (fun g ↦ M g a a) (volume.restrict Ω) :=
    (entryCLM d a a).integrable_comp hIntM
  have hDom : Integrable (fun g ↦ (M g a a + f g ⬝ᵥ (M g *ᵥ f g)) / 2)
      (volume.restrict Ω) :=
    (hMaa.add hIntQuad).div_const 2
  refine hDom.mono hMeas ?_
  filter_upwards [ae_posSemidef_of_forall_mem hIntM hPSD] with g hgPSD
  have hcs := abs_dotProduct_mulVec_le_of_posSemidef hgPSD (Pi.single a (1 : ℝ)) (f g)
  have h1 : (Pi.single a (1 : ℝ)) ⬝ᵥ (M g *ᵥ f g) = (M g *ᵥ f g) a := by
    simp [dotProduct, Pi.single_apply]
  have h2 : (Pi.single a (1 : ℝ)) ⬝ᵥ (M g *ᵥ Pi.single a (1 : ℝ)) = M g a a := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [h1, h2] at hcs
  rw [Real.norm_eq_abs]
  exact hcs.trans (le_abs_self _)

/-- The matrix-weighted variance `matrixWeightedVar M Ω f` is nonnegative whenever `M` is
pointwise positive semidefinite on `Ω`. -/
theorem matrixWeightedVar_nonneg {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ)
    (hPSD : ∀ g ∈ Ω, (M g).PosSemidef) :
    0 ≤ matrixWeightedVar M Ω f := by
  rw [matrixWeightedVar_def]
  set φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g ↦ (f g - matrixWeightedMean M Ω f) ⬝ᵥ (M g *ᵥ (f g - matrixWeightedMean M Ω f))
  by_cases hInt : Integrable φ (volume.restrict Ω)
  · have hNull : NullMeasurableSet {g | 0 ≤ φ g} (volume.restrict Ω) :=
      hInt.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ici
    have hae : 0 ≤ᵐ[volume.restrict Ω] φ := by
      rw [Filter.EventuallyLE, ae_iff]
      have hCompl : {g | ¬ (0 : EuclideanSpace ℝ (Fin n) → ℝ) g ≤ φ g} = {g | 0 ≤ φ g}ᶜ := rfl
      rw [hCompl, Measure.restrict_apply₀ hNull.compl]
      have hEmpty : {g | 0 ≤ φ g}ᶜ ∩ Ω = ∅ := by
        ext g
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hnot hg
        exact hnot ((hPSD g hg).dotProduct_mulVec_nonneg (f g - matrixWeightedMean M Ω f))
      rw [hEmpty, measure_empty]
    exact integral_nonneg_of_ae hae
  · rw [integral_undef hInt]

private lemma matrixWeightTotal_mulVec_matrixWeightedMean {n d : ℕ}
    {M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ}
    (hIntM : IntegrableOn M Ω volume)
    (hPos : ∀ g ∈ Ω, (M g).PosDef) :
    matrixWeightTotal M Ω *ᵥ matrixWeightedMean M Ω f = ∫ g in Ω, M g *ᵥ f g := by
  rw [matrixWeightedMean_def, mulVec_mulVec]
  by_cases hμ : (volume.restrict Ω) Set.univ = 0
  · have hzero : volume.restrict Ω = 0 := Measure.measure_univ_eq_zero.mp hμ
    simp [hzero]
  · have haePos : ∀ᵐ g ∂(volume.restrict Ω), (M g).PosDef := ae_posDef_of_forall_mem hIntM hPos
    have haeHerm : ∀ᵐ g ∂(volume.restrict Ω), (M g).IsHermitian :=
      haePos.mono fun _ hg ↦ hg.isHermitian
    have hZ_pos : (matrixWeightTotal M Ω).PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (isHermitian_matrixWeightTotal_of_ae hIntM haeHerm) fun x hx ↦ ?_
      have hcomm := (quadCLM d x).integral_comp_comm hIntM
      simp only [quadCLM_apply] at hcomm
      rw [star_trivial, matrixWeightTotal_def, ← hcomm]
      set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun g ↦ x ⬝ᵥ (M g *ᵥ x)
      have hφ_int : Integrable φ (volume.restrict Ω) := (quadCLM d x).integrable_comp hIntM
      have hφ_nonneg : 0 ≤ᵐ[volume.restrict Ω] φ :=
        haePos.mono fun g hg ↦ (hg.dotProduct_mulVec_pos hx).le
      have hφ_ne : ∀ᵐ g ∂(volume.restrict Ω), φ g ≠ 0 :=
        haePos.mono fun g hg ↦ ne_of_gt (hg.dotProduct_mulVec_pos hx)
      have hsupp_compl : (volume.restrict Ω) (Function.support φ)ᶜ = 0 :=
        ae_iff.mp hφ_ne
      have hsupp_pos : 0 < (volume.restrict Ω) (Function.support φ) := by
        by_contra! hle
        have hle0 : (volume.restrict Ω) (Function.support φ) = 0 := le_antisymm hle bot_le
        have huniv0 : (volume.restrict Ω) Set.univ = 0 := by
          refine le_antisymm ?_ bot_le
          calc (volume.restrict Ω) Set.univ
              ≤ (volume.restrict Ω) (Function.support φ) +
                  (volume.restrict Ω) (Function.support φ)ᶜ := by
                rw [← Set.union_compl_self (Function.support φ)]
                exact measure_union_le _ _
            _ = 0 := by rw [hle0, hsupp_compl, zero_add]
        exact hμ huniv0
      exact (integral_pos_iff_support_of_nonneg_ae hφ_nonneg hφ_int).mpr hsupp_pos
    rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hZ_pos.det_pos.ne'), one_mulVec]

/-- Variance decomposition identity for the matrix-weighted variance:
`matrixWeightedVar M Ω f = (∫ g in Ω, f g ⬝ᵥ (M g *ᵥ f g)) - mean ⬝ᵥ (Z *ᵥ mean)`. -/
theorem matrixWeightedVar_eq_sub {n d : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin d) (Fin d) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → Fin d → ℝ)
    (hIntM : IntegrableOn M Ω volume)
    (hPos : ∀ g ∈ Ω, (M g).PosDef)
    (hf : AEStronglyMeasurable f (volume.restrict Ω))
    (hIntQuad : IntegrableOn (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g)) Ω volume) :
    matrixWeightedVar M Ω f =
      (∫ g in Ω, f g ⬝ᵥ (M g *ᵥ f g)) -
        matrixWeightedMean M Ω f ⬝ᵥ (matrixWeightTotal M Ω *ᵥ matrixWeightedMean M Ω f) := by
  set m := matrixWeightedMean M Ω f
  have hPSD : ∀ g ∈ Ω, (M g).PosSemidef := fun g hg ↦ (hPos g hg).posSemidef
  have hIntMf : Integrable (fun g ↦ M g *ᵥ f g) (volume.restrict Ω) :=
    integrableOn_mulVec_of_posSemidef M Ω f hIntM hPSD hf hIntQuad
  have hInt_mMf : Integrable (fun g ↦ m ⬝ᵥ (M g *ᵥ f g)) (volume.restrict Ω) :=
    (dotCLM d m).integrable_comp hIntMf
  have hInt_mMm : Integrable (fun g ↦ m ⬝ᵥ (M g *ᵥ m)) (volume.restrict Ω) :=
    (quadCLM d m).integrable_comp hIntM
  have haeHerm : ∀ᵐ g ∂(volume.restrict Ω), (M g).IsHermitian :=
    (ae_posDef_of_forall_mem hIntM hPos).mono fun _ hg ↦ hg.isHermitian
  have hcongr :
      (fun g ↦ (f g - m) ⬝ᵥ (M g *ᵥ (f g - m))) =ᵐ[volume.restrict Ω]
        fun g ↦ f g ⬝ᵥ (M g *ᵥ f g) - 2 * (m ⬝ᵥ (M g *ᵥ f g)) + m ⬝ᵥ (M g *ᵥ m) := by
    filter_upwards [haeHerm] with g hg
    have hcomm : f g ⬝ᵥ (M g *ᵥ m) = m ⬝ᵥ (M g *ᵥ f g) :=
      dotProduct_mulVec_comm_of_isHermitian hg (f g) m
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm]
    ring
  have hcomm1 := (dotCLM d m).integral_comp_comm hIntMf
  have hcomm2 := (quadCLM d m).integral_comp_comm hIntM
  simp only [dotCLM_apply, quadCLM_apply] at hcomm1 hcomm2
  have hInt12 : Integrable (fun g ↦ f g ⬝ᵥ (M g *ᵥ f g) - 2 * (m ⬝ᵥ (M g *ᵥ f g)))
      (volume.restrict Ω) :=
    hIntQuad.sub (hInt_mMf.const_mul 2)
  rw [matrixWeightedVar_def]
  calc ∫ g in Ω, (f g - m) ⬝ᵥ (M g *ᵥ (f g - m))
      = ∫ g in Ω, (f g ⬝ᵥ (M g *ᵥ f g) - 2 * (m ⬝ᵥ (M g *ᵥ f g)) + m ⬝ᵥ (M g *ᵥ m)) :=
        integral_congr_ae hcongr
    _ = (∫ g in Ω, f g ⬝ᵥ (M g *ᵥ f g)) - 2 * (∫ g in Ω, m ⬝ᵥ (M g *ᵥ f g)) +
          ∫ g in Ω, m ⬝ᵥ (M g *ᵥ m) := by
        rw [integral_add hInt12 hInt_mMm, integral_sub hIntQuad (hInt_mMf.const_mul 2),
          integral_const_mul]
    _ = (∫ g in Ω, f g ⬝ᵥ (M g *ᵥ f g)) - 2 * (m ⬝ᵥ ∫ g in Ω, M g *ᵥ f g) +
          m ⬝ᵥ (matrixWeightTotal M Ω *ᵥ m) := by
        rw [hcomm1, hcomm2, matrixWeightTotal_def]
    _ = (∫ g in Ω, f g ⬝ᵥ (M g *ᵥ f g)) - m ⬝ᵥ (matrixWeightTotal M Ω *ᵥ m) := by
        rw [← matrixWeightTotal_mulVec_matrixWeightedMean hIntM hPos]
        ring

end ProbabilityTheory
