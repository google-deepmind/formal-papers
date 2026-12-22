module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.MatrixNormal.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Matrix Ensembles, Sudakov–Fernique Comparison, and the Gordon–Chevet Inequality

Standard and scaled real Gaussian matrix ensembles on `TauCeti.Probability.matrixNormalMeasure`,
multivariate Gaussian integration by parts, the finite-index Sudakov–Fernique Gaussian comparison
theorem, the Gordon–Chevet operator-norm expectation bound, and non-vacuity / boundary witnesses.

## Main declarations

* `TauCeti.Probability.stdGaussianMatrix`, `TauCeti.Probability.scaledGaussianMatrix`,
  `TauCeti.Probability.scaledGaussianMatrix_eq_matrixNormalMeasure`,
  `TauCeti.Probability.map_vec_stdGaussianMatrix`,
  `TauCeti.Probability.map_transpose_stdGaussianMatrix`,
  `TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix`,
  `TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix`,
  `TauCeti.Probability.measurePreserving_toEuclidean_stdGaussianMatrix`,
  `TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix`,
  `TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix`,
  `TauCeti.Probability.measurePreserving_mul_right_stdGaussianMatrix`,
  `TauCeti.Probability.measurePreserving_splitRows_stdGaussianMatrix`,
  `TauCeti.Probability.indepFun_splitRows_stdGaussianMatrix`.
* `TauCeti.Probability.integral_mul_transpose_stdGaussianMatrix`,
  `TauCeti.Probability.integral_dotProduct_mul_transpose_mulVec_stdGaussianMatrix`,
  `TauCeti.Probability.variance_dotProduct_mul_transpose_mulVec_stdGaussianMatrix`,
  `TauCeti.Probability.integral_dotProduct_mul_transpose_mulVec_scaledGaussianMatrix`,
  `TauCeti.Probability.variance_dotProduct_mul_transpose_mulVec_scaledGaussianMatrix`,
  `TauCeti.Probability.integral_dotProduct_mul_transpose_mulVec_sketch`,
  `TauCeti.Probability.variance_dotProduct_mul_transpose_mulVec_sketch`.
* `TauCeti.Probability.integral_eval_mul_eq_integral_deriv_pi_gaussianReal`,
  `TauCeti.Probability.integral_sup'_le_of_sq_sub_le_pi_gaussianReal`.
* `TauCeti.Probability.integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace`,
  `TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_le`.
* `TauCeti.Probability.integral_opNorm_stdGaussianMatrix_one_one`,
  `TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_zero_left`,
  `TauCeti.Probability.integral_opNorm_mul_mul_stdGaussianMatrix_zero_right`,
  `TauCeti.Probability.exists_fin_two_gaussian_sketch_witness`.

## References

* Jirong Yi, Anh Duc Le, Tianming Wang, Xiaodong Wu, Weiyu Xu, *Outlier Detection using
  Generative Models with Theoretical Performance Guarantees*, arXiv:1810.11335 (2018) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators Kronecker Matrix NNReal RealInnerProductSpace

namespace TauCeti.Probability

/-! ### 1. Standard and scaled Gaussian matrix ensembles -/

section GaussianMatrixEnsemble

/-- The standard real Gaussian `m × n` matrix law (`matrixNormalMeasure 0 1 1`). -/
def stdGaussianMatrix (m n : ℕ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  matrixNormalMeasure 0 1 1

/-- Definitional unfolding of `stdGaussianMatrix`. -/
theorem stdGaussianMatrix_def (m n : ℕ) :
    stdGaussianMatrix m n = matrixNormalMeasure 0 1 1 := by rfl

/-- Every standard Gaussian matrix law is a probability measure. -/
instance isProbabilityMeasure_stdGaussianMatrix (m n : ℕ) :
    IsProbabilityMeasure (stdGaussianMatrix m n) :=
  isProbabilityMeasure_matrixNormalMeasure 0 1 1

/-- The scaled real Gaussian `m × n` matrix law obtained by pushing `stdGaussianMatrix m n`
forward under `G ↦ σ • G`. -/
def scaledGaussianMatrix (m n : ℕ) (σ : ℝ) : Measure (Matrix (Fin m) (Fin n) ℝ) :=
  (stdGaussianMatrix m n).map (fun G ↦ σ • G)

/-- Definitional unfolding of `scaledGaussianMatrix`. -/
theorem scaledGaussianMatrix_def (m n : ℕ) (σ : ℝ) :
    scaledGaussianMatrix m n σ = (stdGaussianMatrix m n).map (fun G ↦ σ • G) := by rfl

/-- Every scaled Gaussian matrix law is a probability measure. -/
instance isProbabilityMeasure_scaledGaussianMatrix (m n : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (scaledGaussianMatrix m n σ) := by
  rw [scaledGaussianMatrix_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul σ).measurable.aemeasurable).mpr inferInstance

/-- Scaling by `1` recovers `stdGaussianMatrix`. -/
@[simp] theorem scaledGaussianMatrix_one (m n : ℕ) :
    scaledGaussianMatrix m n 1 = stdGaussianMatrix m n := by simp [scaledGaussianMatrix_def]

/-- Scaling by `0` produces the Dirac mass at the zero matrix. -/
@[simp] theorem scaledGaussianMatrix_zero (m n : ℕ) :
    scaledGaussianMatrix m n 0 = Measure.dirac 0 := by simp [scaledGaussianMatrix_def]

/-- The scaled Gaussian matrix law coincides with `matrixNormalMeasure 0 (σ ^ 2 • 1) 1`. -/
theorem scaledGaussianMatrix_eq_matrixNormalMeasure (m n : ℕ) (σ : ℝ) :
    scaledGaussianMatrix m n σ =
      matrixNormalMeasure 0 ((σ ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) 1 := by
  let Iₘ : Matrix (Fin m) (Fin m) ℝ := 1; let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  have hfn : (fun G : Matrix (Fin m) (Fin n) ℝ ↦ σ • G) =
      fun G ↦ (σ • Iₘ) * G * Iₙ + 0 := by funext G; simp [Iₘ, Iₙ, Matrix.smul_mul]
  rw [scaledGaussianMatrix_def, stdGaussianMatrix_def, hfn,
    map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one
      (σ • Iₘ) Iₙ 0]
  simp [Iₘ, Iₙ, smul_smul, sq]

/-- Negating the scale parameter leaves `scaledGaussianMatrix` unchanged. -/
@[simp] theorem scaledGaussianMatrix_neg (m n : ℕ) (σ : ℝ) :
    scaledGaussianMatrix m n (-σ) = scaledGaussianMatrix m n σ := by
  simp [scaledGaussianMatrix_eq_matrixNormalMeasure]

/-- Column-stacking vectorization of `stdGaussianMatrix m n` is `stdGaussian`. -/
@[simp] theorem map_vec_stdGaussianMatrix (m n : ℕ) :
    (stdGaussianMatrix m n).map (fun G ↦ WithLp.toLp 2 G.vec) =
      stdGaussian (EuclideanSpace ℝ (Fin n × Fin m)) := by
  rw [stdGaussianMatrix_def,
    map_vec_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one,
    Matrix.one_kronecker_one, Matrix.vec_zero, WithLp.toLp_zero, multivariateGaussian_zero_one]

/-- The transpose of a standard Gaussian `m × n` matrix is a standard Gaussian `n × m` matrix. -/
@[simp] theorem map_transpose_stdGaussianMatrix (m n : ℕ) :
    (stdGaussianMatrix m n).map Matrix.transpose = stdGaussianMatrix n m := by
  simp [stdGaussianMatrix_def]

/-- Reading matrix entries on `Fin m × Fin n` pushes `stdGaussianMatrix m n` to the product of
standard real Gaussians. -/
theorem measurePreserving_entry_stdGaussianMatrix (m n : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ G p.1 p.2)
      (stdGaussianMatrix m n) (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) := by
  have hpi : (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1).map
      (fun x ↦ WithLp.toLp 2 (fun q : Fin n × Fin m ↦ x q.swap)) =
      stdGaussian (EuclideanSpace ℝ (Fin n × Fin m)) := by
    have hsw := measurePreserving_piCongrLeft
      (fun _ : Fin n × Fin m ↦ gaussianReal 0 1) (Equiv.prodComm (Fin m) (Fin n))
    change ((Measure.pi fun _ ↦ gaussianReal 0 1).map (WithLp.toLp 2 ∘
      MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (Equiv.prodComm (Fin m) (Fin n)))) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), hsw.map_eq, map_pi_eq_stdGaussian]
  have hmeas : Measurable (fun G : Matrix (Fin m) (Fin n) ℝ ↦ fun p : Fin m × Fin n ↦ G p.1 p.2) :=
    measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
  refine ⟨hmeas, ?_⟩
  have hsymm : stdGaussianMatrix m n = (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1).map
      (fun x ↦ Matrix.of fun i j ↦ x (i, j)) := by
    rw [stdGaussianMatrix_def,
      matrixNormalMeasure_of_posSemidef 0 Matrix.PosSemidef.one Matrix.PosSemidef.one,
      Matrix.one_kronecker_one, Matrix.vec_zero, WithLp.toLp_zero, multivariateGaussian_zero_one,
      ← hpi, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
    congr 1; funext x; ext i j; simp
  rw [hsymm, Measure.map_map hmeas (by fun_prop)]; simp [Function.comp_def]

/-- Constructing a matrix from i.i.d. standard Gaussian entries on `Fin m × Fin n` yields
`stdGaussianMatrix m n`. -/
theorem measurePreserving_of_pi_stdGaussianMatrix (m n : ℕ) :
    MeasurePreserving (fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j))
      (Measure.pi fun _ : Fin m × Fin n ↦ gaussianReal 0 1) (stdGaussianMatrix m n) :=
  (measurePreserving_entry_stdGaussianMatrix m n).symm
    { toFun := fun G p ↦ G p.1 p.2, invFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      left_inv := fun G ↦ by ext i j; rfl, right_inv := fun x ↦ by ext ⟨i, j⟩; rfl
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
      measurable_invFun := by
        change Measurable fun x : Fin m × Fin n → ℝ ↦ Matrix.of fun i j ↦ x (i, j); fun_prop }

/-- Identifying `Matrix (Fin m) (Fin n) ℝ` with `EuclideanSpace ℝ (Fin m × Fin n)` carries
`stdGaussianMatrix m n` to `stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))`. -/
theorem measurePreserving_toEuclidean_stdGaussianMatrix (m n : ℕ) :
    MeasurePreserving
      (fun G : Matrix (Fin m) (Fin n) ℝ ↦ WithLp.toLp 2 fun p : Fin m × Fin n ↦ G p.1 p.2)
      (stdGaussianMatrix m n) (stdGaussian (EuclideanSpace ℝ (Fin m × Fin n))) :=
  MeasurePreserving.comp ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    (measurePreserving_entry_stdGaussianMatrix m n)

/-- **Left isometric / orthogonal invariance.** If `Qᵀ * Q = 1`, then `G ↦ Qᵀ * G` pushes
`stdGaussianMatrix m n` forward to `stdGaussianMatrix k n`. -/
theorem measurePreserving_transpose_mul_stdGaussianMatrix {m k n : ℕ}
    {Q : Matrix (Fin m) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Qᵀ * G)
      (stdGaussianMatrix m n) (stdGaussianMatrix k n) := by
  refine ⟨(continuous_const.matrix_mul continuous_id).measurable, ?_⟩
  let Iₙ : Matrix (Fin n) (Fin n) ℝ := 1
  rw [show (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Qᵀ * G) = fun G ↦ Qᵀ * G * Iₙ + 0 by
      funext G; simp [Iₙ], stdGaussianMatrix_def, stdGaussianMatrix_def,
    map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one Qᵀ Iₙ 0]
  simp [Iₙ, hQ]

/-- **Left orthogonal invariance (square form).** If `Qᵀ * Q = 1`, then `G ↦ Q * G` preserves
`stdGaussianMatrix m n`. -/
theorem measurePreserving_mul_left_stdGaussianMatrix {m n : ℕ}
    {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ * Q = 1) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ Q * G)
      (stdGaussianMatrix m n) (stdGaussianMatrix m n) := by
  simpa using measurePreserving_transpose_mul_stdGaussianMatrix (n := n) (Q := Qᵀ)
    (by simpa using mul_eq_one_comm.mp hQ)

/-- **Right isometric / orthogonal invariance.** If `Rᵀ * R = 1`, then `G ↦ G * R` pushes
`stdGaussianMatrix m n` forward to `stdGaussianMatrix m k`. -/
theorem measurePreserving_mul_right_stdGaussianMatrix {m n k : ℕ}
    {R : Matrix (Fin n) (Fin k) ℝ} (hR : Rᵀ * R = 1) :
    MeasurePreserving (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G * R)
      (stdGaussianMatrix m n) (stdGaussianMatrix m k) := by
  refine ⟨(continuous_id.matrix_mul continuous_const).measurable, ?_⟩
  let Iₘ : Matrix (Fin m) (Fin m) ℝ := 1
  rw [show (fun G : Matrix (Fin m) (Fin n) ℝ ↦ G * R) = fun G ↦ Iₘ * G * R + 0 by
      funext G; simp [Iₘ], stdGaussianMatrix_def, stdGaussianMatrix_def,
    map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one Iₘ R 0]
  simp [Iₘ, hR]

/-- **Row-block splitting.** Splitting an `(m₁ + m₂) × n` standard Gaussian matrix into top `m₁ × n`
and bottom `m₂ × n` row blocks yields `(stdGaussianMatrix m₁ n).prod (stdGaussianMatrix m₂ n)`. -/
theorem measurePreserving_splitRows_stdGaussianMatrix (m₁ m₂ n : ℕ) :
    MeasurePreserving (fun G : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ ↦
        (G.submatrix (Fin.castAdd m₂) id, G.submatrix (Fin.natAdd m₁) id))
      (stdGaussianMatrix (m₁ + m₂) n) ((stdGaussianMatrix m₁ n).prod (stdGaussianMatrix m₂ n)) := by
  let e : (Fin m₁ × Fin n) ⊕ (Fin m₂ × Fin n) ≃ Fin (m₁ + m₂) × Fin n :=
    (Equiv.sumProdDistrib (Fin m₁) (Fin m₂) (Fin n)).symm.trans
      (finSumFinEquiv.prodCongr (Equiv.refl (Fin n)))
  have hcomp := ((measurePreserving_of_pi_stdGaussianMatrix m₁ n).prod
      (measurePreserving_of_pi_stdGaussianMatrix m₂ n)).comp
    ((measurePreserving_sumPiEquivProdPi (fun _ ↦ gaussianReal 0 1)).comp
      (((measurePreserving_piCongrLeft (fun _ ↦ gaussianReal 0 1) e).symm
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)).comp
        (measurePreserving_entry_stdGaussianMatrix (m₁ + m₂) n)))
  convert hcomp using 1; funext G; refine Prod.ext ?_ ?_ <;> ext i j <;>
    simp [e, MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_symm_apply]

/-- The top `m₁ × n` and bottom `m₂ × n` row blocks of a standard Gaussian matrix are
independent. -/
theorem indepFun_splitRows_stdGaussianMatrix (m₁ m₂ n : ℕ) :
    IndepFun (fun G : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ ↦ G.submatrix (Fin.castAdd m₂) id)
      (fun G : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ ↦ G.submatrix (Fin.natAdd m₁) id)
      (stdGaussianMatrix (m₁ + m₂) n) := by
  have hmp := measurePreserving_splitRows_stdGaussianMatrix m₁ m₂ n
  have hm₁ : Measurable (fun G : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ ↦
      G.submatrix (Fin.castAdd m₂) id) := measurable_fst.comp hmp.measurable
  have hm₂ : Measurable (fun G : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ ↦
      G.submatrix (Fin.natAdd m₁) id) := measurable_snd.comp hmp.measurable
  have h1 : (stdGaussianMatrix (m₁ + m₂) n).map (fun G ↦ G.submatrix (Fin.castAdd m₂) id) =
      stdGaussianMatrix m₁ n := (measurePreserving_fst.comp hmp).map_eq
  have h2 : (stdGaussianMatrix (m₁ + m₂) n).map (fun G ↦ G.submatrix (Fin.natAdd m₁) id) =
      stdGaussianMatrix m₂ n := (measurePreserving_snd.comp hmp).map_eq
  rw [indepFun_iff_map_prod_eq_prod_map_map hm₁.aemeasurable hm₂.aemeasurable,
    hmp.map_eq, h1, h2]

/-! ### 2. Quadratic-form expectation and variance for Gaussian sketch matrices -/

private lemma memLp_apply_stdGaussianMatrix_two (m k : ℕ) (i : Fin m) (r : Fin k) :
    MemLp (fun G : Matrix (Fin m) (Fin k) ℝ ↦ G i r) 2 (stdGaussianMatrix m k) := by
  simpa [stdGaussianMatrix_def] using memLp_apply_matrixNormalMeasure 0 1 1 i r 2

private lemma dotProduct_smul_mul_transpose_mulVec {m k : ℕ} (σ : ℝ) (x : Fin m → ℝ)
    (G : Matrix (Fin m) (Fin k) ℝ) :
    x ⬝ᵥ (((σ • G) * (σ • G)ᵀ) *ᵥ x) = σ ^ 2 * (x ⬝ᵥ ((G * Gᵀ) *ᵥ x)) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, sq]

/-- Entrywise expectation of the Gram matrix `G * Gᵀ`: `𝔼[(G * Gᵀ)_{ij}] = k · δ_{ij}`. -/
theorem integral_mul_transpose_stdGaussianMatrix (m k : ℕ) (i j : Fin m) :
    ∫ G, (G * Gᵀ) i j ∂(stdGaussianMatrix m k) =
      (k : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  have hint (r : Fin k) : Integrable (fun G : Matrix (Fin m) (Fin k) ℝ ↦ G i r * G j r)
      (stdGaussianMatrix m k) :=
    (memLp_apply_stdGaussianMatrix_two m k i r).integrable_mul
      (memLp_apply_stdGaussianMatrix_two m k j r)
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
  rw [integral_finsetSum Finset.univ fun r _ ↦ hint r]
  have hterm (r : Fin k) : ∫ G, G i r * G j r ∂(stdGaussianMatrix m k) =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
    have hcov := covariance_matrixNormalMeasure (0 : Matrix (Fin m) (Fin k) ℝ)
      Matrix.PosSemidef.one Matrix.PosSemidef.one i j r r
    rw [← stdGaussianMatrix_def, covariance_eq_sub (memLp_apply_stdGaussianMatrix_two m k i r)
      (memLp_apply_stdGaussianMatrix_two m k j r), stdGaussianMatrix_def,
      integral_apply_matrixNormalMeasure, integral_apply_matrixNormalMeasure] at hcov
    simpa [stdGaussianMatrix_def] using hcov
  simp [hterm]

/-- Expectation of `x ⬝ᵥ ((G * Gᵀ) *ᵥ x)` under `stdGaussianMatrix m k`: `𝔼[xᵀ G Gᵀ x] = k ‖x‖²`. -/
theorem integral_dotProduct_mul_transpose_mulVec_stdGaussianMatrix (m k : ℕ) (x : Fin m → ℝ) :
    ∫ G, x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ∂(stdGaussianMatrix m k) = (k : ℝ) * (x ⬝ᵥ x) := by
  have hquad (G : Matrix (Fin m) (Fin k) ℝ) :
      x ⬝ᵥ ((G * Gᵀ) *ᵥ x) = ∑ i : Fin m, ∑ j : Fin m, (x i * x j) * (G * Gᵀ) i j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin m) : Integrable (fun G : Matrix (Fin m) (Fin k) ℝ ↦ (G * Gᵀ) i j)
      (stdGaussianMatrix m k) := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    exact integrable_finsetSum Finset.univ fun r _ ↦
      (memLp_apply_stdGaussianMatrix_two m k i r).integrable_mul
        (memLp_apply_stdGaussianMatrix_two m k j r)
  simp_rw [hquad]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (x i * x j)]
  have hrow (i : Fin m) : ∫ G, (∑ j : Fin m, x i * x j * (G * Gᵀ) i j) ∂(stdGaussianMatrix m k) =
      (k : ℝ) * (x i * x i) := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul (x i * x j)]
    simp_rw [integral_const_mul, integral_mul_transpose_stdGaussianMatrix, Matrix.one_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
  simp_rw [hrow, ← Finset.mul_sum]; rfl

private lemma memLp_sq_gaussianReal_zero_one : MemLp (fun t : ℝ ↦ t ^ 2) 2 (gaussianReal 0 1) := by
  have h4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) := memLp_id_gaussianReal 4
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal (by norm_num [Real.holderTriple_iff])
  simpa [sq] using h4.fun_mul h4

private lemma variance_sq_gaussianReal_zero_one : Var[fun t : ℝ ↦ t ^ 2; gaussianReal 0 1] = 2 := by
  rw [variance_eq_sub memLp_sq_gaussianReal_zero_one]
  have h4 : ∫ t, (t ^ 2) ^ 2 ∂gaussianReal 0 1 = 3 := by
    have h := integral_sub_pow_four_gaussianReal 0 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h
    exact (integral_congr_ae (ae_of_all _ fun t ↦ by ring)).trans h
  have h2 : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
  simp only [Pi.pow_apply, h4, h2]; norm_num

/-- Variance of `x ⬝ᵥ ((G * Gᵀ) *ᵥ x)` under `stdGaussianMatrix m k`: `Var[xᵀ G Gᵀ x] = 2k‖x‖⁴`. -/
theorem variance_dotProduct_mul_transpose_mulVec_stdGaussianMatrix (m k : ℕ) (x : Fin m → ℝ) :
    Var[fun G ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x); stdGaussianMatrix m k] = 2 * (k : ℝ) * (x ⬝ᵥ x) ^ 2 := by
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  let A : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ i ↦ x i
  have hAA : A * Aᵀ = (x ⬝ᵥ x) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply, dotProduct]
  have hmap : (stdGaussianMatrix m k).map (fun G ↦ A * G) =
      scaledGaussianMatrix 1 k (√(x ⬝ᵥ x)) := by
    let Iₖ : Matrix (Fin k) (Fin k) ℝ := 1
    rw [show (fun G : Matrix (Fin m) (Fin k) ℝ ↦ A * G) = fun G ↦ A * G * Iₖ + 0 by
        funext G; simp [Iₖ], stdGaussianMatrix_def,
      map_mul_mul_add_matrixNormalMeasure 0 Matrix.PosSemidef.one Matrix.PosSemidef.one A Iₖ 0,
      scaledGaussianMatrix_eq_matrixNormalMeasure, Real.sq_sqrt hxx]
    simp [Iₖ, hAA]
  let q : Matrix (Fin 1) (Fin k) ℝ → ℝ := fun H ↦ ∑ r : Fin k, (H 0 r) ^ 2
  have hcomp : (fun G : Matrix (Fin m) (Fin k) ℝ ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x)) =
      q ∘ fun G ↦ A * G := by
    funext G
    have h1 : x ⬝ᵥ ((G * Gᵀ) *ᵥ x) = ∑ r : Fin k, ∑ i : Fin m, ∑ j : Fin m,
        x i * G i r * (x j * G j r) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      trans ∑ j : Fin m, ∑ r : Fin k, ∑ i : Fin m, x i * G i r * (x j * G j r)
      · exact Finset.sum_congr rfl fun j _ ↦
          (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring).trans
            Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
    rw [h1]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [sq, A, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hq_meas : Measurable q :=
    Finset.measurable_sum Finset.univ fun r _ ↦
      (Matrix.measurable_apply (i := 0) (j := r)).pow_const 2
  have hA_meas : Measurable (fun G : Matrix (Fin m) (Fin k) ℝ ↦ A * G) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hscale : q ∘ (fun H : Matrix (Fin 1) (Fin k) ℝ ↦ √(x ⬝ᵥ x) • H) =
      fun H ↦ (x ⬝ᵥ x) * q H := by
    funext H; simp [q, mul_pow, Real.sq_sqrt hxx, Finset.mul_sum]
  rw [hcomp, ← variance_map hq_meas.aemeasurable hA_meas.aemeasurable, hmap,
    scaledGaussianMatrix_def,
    variance_map hq_meas.aemeasurable (continuous_const_smul _).measurable.aemeasurable,
    hscale, variance_const_mul]
  have he_mp : MeasurePreserving (fun H : Matrix (Fin 1) (Fin k) ℝ ↦ fun r : Fin k ↦ H 0 r)
      (stdGaussianMatrix 1 k) (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
    ((measurePreserving_piCongrLeft (fun _ : Fin k ↦ gaussianReal 0 1)
        (Equiv.uniqueProd (Fin k) (Fin 1))).comp
      (measurePreserving_entry_stdGaussianMatrix 1 k)).congr (by fun_prop) (ae_of_all _ fun H ↦ by
        funext r; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply])
  have hsum_meas : Measurable (fun z : Fin k → ℝ ↦ ∑ r : Fin k, z r ^ 2) :=
    Finset.measurable_sum Finset.univ fun r _ ↦ (measurable_pi_apply r).pow_const 2
  change (x ⬝ᵥ x) ^ 2 * Var[(fun z : Fin k → ℝ ↦ ∑ r : Fin k, z r ^ 2) ∘
      (fun H : Matrix (Fin 1) (Fin k) ℝ ↦ fun r : Fin k ↦ H 0 r); stdGaussianMatrix 1 k] = _
  rw [← variance_map hsum_meas.aemeasurable he_mp.measurable.aemeasurable, he_mp.map_eq,
    show (fun z : Fin k → ℝ ↦ ∑ r : Fin k, z r ^ 2) =
      ∑ r : Fin k, fun z : Fin k → ℝ ↦ z r ^ 2 by funext z; simp,
    variance_sum_pi (X := fun _ (t : ℝ) ↦ t ^ 2) (fun _ ↦ memLp_sq_gaussianReal_zero_one)]
  simp [variance_sq_gaussianReal_zero_one]; ring

/-- Expectation of `x ⬝ᵥ ((G * Gᵀ) *ᵥ x)` under `scaledGaussianMatrix m k σ`: `σ² k ‖x‖²`. -/
theorem integral_dotProduct_mul_transpose_mulVec_scaledGaussianMatrix
    (m k : ℕ) (σ : ℝ) (x : Fin m → ℝ) :
    ∫ G, x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ∂(scaledGaussianMatrix m k σ) = σ ^ 2 * (k : ℝ) * (x ⬝ᵥ x) := by
  have hcont : Continuous (fun G : Matrix (Fin m) (Fin k) ℝ ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  rw [scaledGaussianMatrix_def,
    integral_map (continuous_const_smul σ).measurable.aemeasurable hcont.aestronglyMeasurable]
  simp_rw [dotProduct_smul_mul_transpose_mulVec, integral_const_mul,
    integral_dotProduct_mul_transpose_mulVec_stdGaussianMatrix]; ring

/-- Variance of `x ⬝ᵥ ((G * Gᵀ) *ᵥ x)` under `scaledGaussianMatrix m k σ`: `2 σ⁴ k ‖x‖⁴`. -/
theorem variance_dotProduct_mul_transpose_mulVec_scaledGaussianMatrix
    (m k : ℕ) (σ : ℝ) (x : Fin m → ℝ) :
    Var[fun G ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x); scaledGaussianMatrix m k σ] =
      2 * σ ^ 4 * (k : ℝ) * (x ⬝ᵥ x) ^ 2 := by
  have hq_meas : Measurable (fun G : Matrix (Fin m) (Fin k) ℝ ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
  rw [scaledGaussianMatrix_def,
    variance_map hq_meas.aemeasurable (continuous_const_smul σ).measurable.aemeasurable,
    show (fun G : Matrix (Fin m) (Fin k) ℝ ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x)) ∘ (σ • ·) =
      fun G ↦ σ ^ 2 * (x ⬝ᵥ ((G * Gᵀ) *ᵥ x)) by
        funext G; exact dotProduct_smul_mul_transpose_mulVec σ x G,
    variance_const_mul, variance_dotProduct_mul_transpose_mulVec_stdGaussianMatrix]; ring

/-- **Unbiased Gaussian sketch expectation.** For `k ≠ 0` and `G ~ scaledGaussianMatrix m k (√k)⁻¹`,
`𝔼[xᵀ G Gᵀ x] = ‖x‖²`. -/
theorem integral_dotProduct_mul_transpose_mulVec_sketch {k : ℕ} (hk : k ≠ 0) (m : ℕ)
    (x : Fin m → ℝ) :
    ∫ G, x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ∂(scaledGaussianMatrix m k (√(k : ℝ))⁻¹) = x ⬝ᵥ x := by
  rw [integral_dotProduct_mul_transpose_mulVec_scaledGaussianMatrix, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg k)]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk; field_simp

/-- **Gaussian sketch variance.** For `k ≠ 0` and `G ~ scaledGaussianMatrix m k (√k)⁻¹`,
`Var[xᵀ G Gᵀ x] = (2 / k) ‖x‖⁴`. -/
theorem variance_dotProduct_mul_transpose_mulVec_sketch {k : ℕ} (hk : k ≠ 0) (m : ℕ)
    (x : Fin m → ℝ) :
    Var[fun G ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x); scaledGaussianMatrix m k (√(k : ℝ))⁻¹] =
      (2 / (k : ℝ)) * (x ⬝ᵥ x) ^ 2 := by
  rw [variance_dotProduct_mul_transpose_mulVec_scaledGaussianMatrix, inv_pow,
    show (√(k : ℝ)) ^ 4 = ((√(k : ℝ)) ^ 2) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk; field_simp

end GaussianMatrixEnsemble

/-! ### 3. Multivariate Gaussian integration by parts and Sudakov–Fernique comparison -/

section SudakovFernique

/-- **Coordinate Gaussian integration by parts on `ℝ^ι`.** If `f, g : (ι → ℝ) → ℝ` are continuous
and bounded with `∂_{x_a} f = g`, then `𝔼[x a * f x] = 𝔼[g x]` under standard i.i.d. Gaussians. -/
theorem integral_eval_mul_eq_integral_deriv_pi_gaussianReal
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) {f g : (ι → ℝ) → ℝ} {M B : ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bdd : ∀ x, |f x| ≤ M) (hg_bdd : ∀ x, |g x| ≤ B)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ f (Function.update x a s))
      (g (Function.update x a t)) t) :
    ∫ x, x a * f x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      ∫ x, g x ∂(Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  set γ : Measure ℝ := gaussianReal 0 1; set μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ γ
  have hmp : MeasurePreserving (fun q : (ι → ℝ) × ℝ ↦ Function.update q.1 a q.2) (μ.prod γ) μ :=
    TauCeti.measurePreserving_update_prod_pi (fun _ : ι ↦ γ) a
  have hLHS_int : Integrable (fun q : (ι → ℝ) × ℝ ↦ q.2 * f (Function.update q.1 a q.2))
      (μ.prod γ) :=
    (((integrable_abs_gaussianReal 0 1).comp_snd (μ := μ)).const_mul M).mono'
      (continuous_snd.mul (hf_cont.comp
        (continuous_fst.update a continuous_snd))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))
  have hRHS_int :
      Integrable (fun q : (ι → ℝ) × ℝ ↦ g (Function.update q.1 a q.2)) (μ.prod γ) :=
    (integrable_const B).mono'
      (hg_cont.comp (continuous_fst.update a continuous_snd)).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  have hxf_cont : Continuous (fun x : ι → ℝ ↦ x a * f x) := (continuous_apply a).mul hf_cont
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hxf_cont.aestronglyMeasurable,
    integral_map hmp.measurable.aemeasurable hg_cont.aestronglyMeasurable]
  simp only [Function.update_self]
  rw [integral_prod _ hLHS_int, integral_prod _ hRHS_int]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  have hder_eq : deriv (fun s : ℝ ↦ f (Function.update x a s)) =
      fun t ↦ g (Function.update x a t) := funext fun t ↦ (hderiv x t).deriv
  have hslice_xf : Integrable (fun t : ℝ ↦ t * f (Function.update x a t)) γ :=
    ((integrable_abs_gaussianReal 0 1).const_mul M).mono'
      (continuous_id.mul (hf_cont.comp
        (continuous_const.update a continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _))
  have hslice_g : Integrable (deriv (fun s : ℝ ↦ f (Function.update x a s))) γ := by
    rw [hder_eq]
    exact (integrable_const B).mono'
      (hg_cont.comp (continuous_const.update a continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _)
  rw [integral_mul_eq_integral_deriv_gaussianReal (fun s ↦ f (Function.update x a s))
    (fun t ↦ (hderiv x t).differentiableAt) hslice_xf hslice_g, hder_eq]

private lemma continuous_sum_univ {α I : Type*} [TopologicalSpace α] [Fintype I]
    {f : I → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : I, f i x := by
  classical
  exact Finset.induction (by simp only [Finset.sum_empty]; exact continuous_const)
    (fun a s ha ih ↦ by simp only [Finset.sum_insert ha]; exact (hf a).add ih) Finset.univ

private def softmax {I : Type*} [Fintype I] (β : ℝ) (z : I → ℝ) : ℝ :=
  β⁻¹ * Real.log (∑ i : I, Real.exp (β * z i))

private def softmaxWeight {I : Type*} [Fintype I] (β : ℝ) (z : I → ℝ) (i : I) : ℝ :=
  Real.exp (β * z i) / ∑ j : I, Real.exp (β * z j)

private lemma sum_exp_pos {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ) :
    0 < ∑ i : I, Real.exp (β * z i) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

private lemma softmaxWeight_nonneg {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i : I) : 0 ≤ softmaxWeight β z i := div_nonneg (Real.exp_pos _).le (sum_exp_pos β z).le

private lemma softmaxWeight_le_one {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i : I) : softmaxWeight β z i ≤ 1 :=
  (div_le_one (sum_exp_pos β z)).mpr (Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))

private lemma softmaxWeight_mul_le_one {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ)
    (i k : I) : softmaxWeight β z i * softmaxWeight β z k ≤ 1 :=
  (mul_le_of_le_one_left (softmaxWeight_nonneg β z k) (softmaxWeight_le_one β z i)).trans
    (softmaxWeight_le_one β z k)

private lemma sum_softmaxWeight {I : Type*} [Fintype I] [Nonempty I] (β : ℝ) (z : I → ℝ) :
    ∑ i : I, softmaxWeight β z i = 1 := by
  simp only [softmaxWeight, ← Finset.sum_div]; exact div_self (sum_exp_pos β z).ne'

private lemma sup'_le_softmax {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (z : I → ℝ) : Finset.univ.sup' Finset.univ_nonempty z ≤ softmax β z := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hlog : β * z i₀ ≤ Real.log (∑ i : I, Real.exp (β * z i)) := by
    rw [← Real.log_exp (β * z i₀)]
    exact Real.log_le_log (Real.exp_pos _) (Finset.single_le_sum (f := fun j ↦ Real.exp (β * z j))
      (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
  rw [hi₀, softmax, mul_comm β⁻¹]; exact (le_mul_inv_iff₀ hβ).mpr (by linarith)

private lemma softmax_le_sup'_add {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    (z : I → ℝ) :
    softmax β z ≤ Finset.univ.sup' Finset.univ_nonempty z + β⁻¹ * Real.log (Fintype.card I) := by
  set M := Finset.univ.sup' Finset.univ_nonempty z
  have hsum : ∑ i : I, Real.exp (β * z i) ≤ (Fintype.card I : ℝ) * Real.exp (β * M) := by
    calc ∑ i : I, Real.exp (β * z i) ≤ ∑ _ : I, Real.exp (β * M) := Finset.sum_le_sum fun i _ ↦
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (Finset.le_sup' z (Finset.mem_univ i)) hβ.le)
      _ = (Fintype.card I : ℝ) * Real.exp (β * M) := by simp
  have hcard : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (∑ i : I, Real.exp (β * z i)) ≤ Real.log (Fintype.card I) + β * M :=
    (Real.log_le_log (sum_exp_pos β z) hsum).trans_eq <| by
      rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [softmax]
  calc β⁻¹ * Real.log (∑ i : I, Real.exp (β * z i)) ≤ β⁻¹ * (Real.log (Fintype.card I) + β * M) :=
        mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ.le)
    _ = M + β⁻¹ * Real.log (Fintype.card I) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul, add_comm]

private lemma hasDerivAt_softmax {I : Type*} [Fintype I] [Nonempty I] {β : ℝ} (hβ : 0 < β)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ i, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun s ↦ softmax β fun i ↦ f i s)
      (∑ i : I, softmaxWeight β (fun j ↦ f j t) i * f' i) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : I, Real.exp (β * f i s))
      (∑ i : I, Real.exp (β * f i t) * (β * f' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (Real.hasDerivAt_exp _).comp t ((hf i).const_mul β)
  have hlog := (hsum.log (sum_exp_pos β (fun j ↦ f j t)).ne').const_mul β⁻¹
  have hval : β⁻¹ * ((∑ i : I, Real.exp (β * f i t) * (β * f' i)) /
        ∑ i : I, Real.exp (β * f i t)) =
      ∑ i : I, softmaxWeight β (fun j ↦ f j t) i * f' i := by
    simp only [softmaxWeight, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; have hβne : β ≠ 0 := hβ.ne'; field_simp
  exact hval ▸ hlog

private lemma hasDerivAt_softmaxWeight {I : Type*} [Fintype I] [Nonempty I] (β : ℝ)
    {f : I → ℝ → ℝ} {f' : I → ℝ} {t : ℝ} (hf : ∀ j, HasDerivAt (f j) (f' j) t) (i : I) :
    HasDerivAt (fun s ↦ softmaxWeight β (fun j ↦ f j s) i)
      (β * softmaxWeight β (fun j ↦ f j t) i *
        (f' i - ∑ k : I, softmaxWeight β (fun j ↦ f j t) k * f' k)) t := by
  have hnum : HasDerivAt (fun s ↦ Real.exp (β * f i s)) (Real.exp (β * f i t) * (β * f' i)) t :=
    (Real.hasDerivAt_exp _).comp t ((hf i).const_mul β)
  have hden : HasDerivAt (fun s ↦ ∑ k : I, Real.exp (β * f k s))
      (∑ k : I, Real.exp (β * f k t) * (β * f' k)) t :=
    HasDerivAt.fun_sum fun k _ ↦ (Real.hasDerivAt_exp _).comp t ((hf k).const_mul β)
  have hS : ∑ k : I, Real.exp (β * f k t) ≠ 0 := (sum_exp_pos β (fun j ↦ f j t)).ne'
  have hval : (Real.exp (β * f i t) * (β * f' i) * ∑ k : I, Real.exp (β * f k t) -
        Real.exp (β * f i t) * ∑ k : I, Real.exp (β * f k t) * (β * f' k)) /
        (∑ k : I, Real.exp (β * f k t)) ^ 2 =
      β * softmaxWeight β (fun j ↦ f j t) i *
        (f' i - ∑ k : I, softmaxWeight β (fun j ↦ f j t) k * f' k) := by
    rw [show ∑ k : I, Real.exp (β * f k t) * (β * f' k) =
        β * ∑ k : I, Real.exp (β * f k t) * f' k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, sub_div]
    simp only [softmaxWeight, mul_sub]; congr 1
    · field_simp
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by field_simp
  exact hval ▸ hnum.fun_div hden hS

private lemma sum_weighted_sq_sub_identity {I ι : Type*} [Fintype I] [Fintype ι]
    (w : I → ℝ) (hw : ∑ k : I, w k = 1) (C : I → ι → ℝ) :
    ∑ i : I, ∑ a : ι, C i a * (w i * C i a - ∑ k : I, w i * w k * C k a) =
      (1 / 2) * ∑ i : I, ∑ k : I, w i * w k * ∑ a : ι, (C i a - C k a) ^ 2 := by
  have hswap : ∑ i : I, ∑ k : I, w i * w k * ∑ a : ι, (C i a - C k a) ^ 2 =
      ∑ a : ι, ∑ i : I, ∑ k : I, w i * w k * (C i a - C k a) ^ 2 := by
    trans ∑ i : I, ∑ a : ι, ∑ k : I, w i * w k * (C i a - C k a) ^ 2
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
    · exact Finset.sum_comm
  rw [hswap, Finset.mul_sum, Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hexp (i k : I) : w i * w k * (C i a - C k a) ^ 2 =
      (w i * w k * C i a ^ 2 + w i * w k * C k a ^ 2) - 2 * (w i * w k * C i a * C k a) := by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : I, ∑ k : I, w i * w k * C i a ^ 2 = ∑ i : I, w i * C i a ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [show ∑ k : I, w i * w k * C i a ^ 2 = w i * C i a ^ 2 * ∑ k : I, w k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, hw, mul_one]
  have h2 : ∑ i : I, ∑ k : I, w i * w k * C k a ^ 2 = ∑ k : I, w k * C k a ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show ∑ i : I, w i * w k * C k a ^ 2 = w k * C k a ^ 2 * ∑ i : I, w i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hw, mul_one]
  rw [h1, h2, show (1 / 2 : ℝ) * (∑ i : I, w i * C i a ^ 2 + ∑ k : I, w k * C k a ^ 2 -
      2 * ∑ i : I, ∑ k : I, w i * w k * C i a * C k a) =
      ∑ i : I, w i * C i a ^ 2 - ∑ i : I, ∑ k : I, w i * w k * C i a * C k a by ring,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_sub, Finset.mul_sum]
  exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)

private lemma integrable_abs_eval_pi_gaussianReal {ι : Type*} [Fintype ι] (a : ι) :
    Integrable (fun x : ι → ℝ ↦ |x a|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) :=
  ((measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) a).integrable_comp
    (integrable_abs_gaussianReal 0 1).aestronglyMeasurable).mpr (integrable_abs_gaussianReal 0 1)

private lemma integrable_abs_linear_pi_gaussianReal {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ |∑ a : ι, c a * x a|)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun a _ ↦
      (integrable_abs_eval_pi_gaussianReal a).const_mul |c a|).mono'
    (by fun_prop : Continuous _).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)

private lemma abs_softmaxWeight_sub_sum_le {I : Type*} [Fintype I] [Nonempty I]
    (β : ℝ) (z : I → ℝ) (i : I) (c : I → ℝ) :
    |softmaxWeight β z i * c i - ∑ k : I, softmaxWeight β z i * softmaxWeight β z k * c k| ≤
      |c i| + ∑ k : I, |c k| := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (softmaxWeight_nonneg β z i)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_le_one β z i)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (softmaxWeight_nonneg β z i),
      abs_of_nonneg (softmaxWeight_nonneg β z k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_mul_le_one β z i k)

private lemma abs_unit_comb_le {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * x + b * y| ≤ |x| + |y| := by
  calc |a * x + b * y| ≤ |a| * |x| + |b| * |y| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    _ ≤ 1 * |x| + 1 * |y| := by gcongr
    _ = |x| + |y| := by ring

private lemma integral_softmax_ibp_factor {I ι : Type*} [Fintype I] [Nonempty I] [Fintype ι]
    (C : I → ι → ℝ) (y : I → ℝ) (s β : ℝ) :
    let μ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
    let Z : (ι → ℝ) → I → ℝ := fun g j ↦ s * (∑ a : ι, C j a * g a) + y j
    ∫ g, (∑ i : I, ∑ a : ι, C i a * (g a * softmaxWeight β (Z g) i)) ∂μ =
      ∫ g, (1 / 2) * s * β * ∑ i : I, ∑ k : I,
        softmaxWeight β (Z g) i * softmaxWeight β (Z g) k *
          ∑ a : ι, (C i a - C k a) ^ 2 ∂μ := by
  classical
  intro μ Z
  have hw_cont (i : I) : Continuous (fun g : ι → ℝ ↦ softmaxWeight β (Z g) i) :=
    (by dsimp [Z]; fun_prop : Continuous fun g ↦ Real.exp (β * Z g i)).div
      (by dsimp [Z]; fun_prop) fun g ↦ (sum_exp_pos _ _).ne'
  have hfib (i : I) (a : ι) :
      Integrable (fun g : ι → ℝ ↦ C i a * (g a * softmaxWeight β (Z g) i)) μ :=
    ((integrable_abs_eval_pi_gaussianReal a).mono'
      ((continuous_apply a).mul (hw_cont i)).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        dsimp only [Pi.mul_apply]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeight_le_one _ _ _))).const_mul _
  have haux_cont (a : ι) (i : I) (c : ℝ) :
      Continuous (fun g : ι → ℝ ↦ c * (softmaxWeight β (Z g) i * C i a -
        ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a)) :=
    continuous_const.mul (((hw_cont i).mul continuous_const).sub
      (continuous_sum_univ fun k ↦ ((hw_cont i).mul (hw_cont k)).mul continuous_const))
  have haux_int (a : ι) (i : I) (c : ℝ) :
      Integrable (fun g : ι → ℝ ↦ c * (softmaxWeight β (Z g) i * C i a -
        ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a)) μ :=
    (integrable_const (|c| * (|C i a| + ∑ k : I, |C k a|))).mono'
      (haux_cont a i c).aestronglyMeasurable (ae_of_all _ fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_softmaxWeight_sub_sum_le β (Z g) i (fun k ↦ C k a)) (abs_nonneg _))
  have hIBP (i : I) (a : ι) : ∫ g, g a * softmaxWeight β (Z g) i ∂μ =
      ∫ g, (s * β) * (softmaxWeight β (Z g) i * C i a -
        ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) ∂μ := by
    refine integral_eval_mul_eq_integral_deriv_pi_gaussianReal a
      (M := 1) (B := |s * β| * (|C i a| + ∑ k : I, |C k a|))
      (hw_cont i) (haux_cont a i (s * β))
      (fun g ↦ by
        rw [abs_of_nonneg (softmaxWeight_nonneg _ _ _)]; exact softmaxWeight_le_one _ _ _)
      (fun g ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_softmaxWeight_sub_sum_le β (Z g) i (fun k ↦ C k a)) (abs_nonneg _)) (fun g t ↦ ?_)
    have hZ_der (j : I) : HasDerivAt (fun u ↦ Z (Function.update g a u) j) (s * C j a) t := by
      have hdecomp (u : ℝ) : ∑ a' : ι, C j a' * Function.update g a u a' =
          C j a * u + ∑ a' ∈ Finset.univ.erase a, C j a' * g a' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Function.update_self]
        exact congrArg _ (Finset.sum_congr rfl fun a' ha' ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase ha')])
      have hsum : HasDerivAt (fun u ↦ ∑ a' : ι, C j a' * Function.update g a u a') (C j a) t := by
        simp_rw [hdecomp]
        simpa using ((hasDerivAt_id t).const_mul (C j a)).add_const
          (∑ a' ∈ Finset.univ.erase a, C j a' * g a')
      exact (hsum.const_mul s).add_const (y j)
    convert hasDerivAt_softmaxWeight β hZ_der i using 1; simp only [mul_sub, Finset.mul_sum]
    exact congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦ hfib i a]
  calc ∑ i : I, ∫ g, ∑ a : ι, C i a * (g a * softmaxWeight β (Z g) i) ∂μ
      = ∑ i : I, ∑ a : ι, ∫ g, (s * β * C i a) * (softmaxWeight β (Z g) i * C i a -
          ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun a _ ↦ hfib i a]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_const_mul, hIBP i a, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    _ = ∫ g, ∑ i : I, ∑ a : ι, (s * β * C i a) * (softmaxWeight β (Z g) i * C i a -
          ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) ∂μ := by
        rw [integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun a _ ↦ haux_int a i (s * β * C i a)]
        exact Finset.sum_congr rfl fun i _ ↦
          (integral_finsetSum Finset.univ fun a _ ↦ haux_int a i (s * β * C i a)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun g ↦ by
        dsimp only
        rw [show ∑ i : I, ∑ a : ι, (s * β * C i a) * (softmaxWeight β (Z g) i * C i a -
              ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) =
            (s * β) * ∑ i : I, ∑ a : ι, C i a * (softmaxWeight β (Z g) i * C i a -
              ∑ k : I, softmaxWeight β (Z g) i * softmaxWeight β (Z g) k * C k a) by
            simp only [Finset.mul_sum, mul_assoc],
          sum_weighted_sq_sub_identity (softmaxWeight β (Z g)) (sum_softmaxWeight _ _) C]; ring)

private lemma integral_softmax_le_of_sq_sub_le
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hcomp : ∀ i j : I, ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ b : ι₂, (B i b - B j b) ^ 2)
    {β : ℝ} (hβ : 0 < β) :
    ∫ g, softmax β (fun i ↦ ∑ a : ι₁, A i a * g a) ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, softmax β (fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  classical
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  let X : I → (ι₁ → ℝ) → ℝ := fun i g ↦ ∑ a : ι₁, A i a * g a
  let Y : I → (ι₂ → ℝ) → ℝ := fun i h ↦ ∑ b : ι₂, B i b * h b
  let Z : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → I → ℝ :=
    fun θ p i ↦ Real.cos θ * X i p.1 + Real.sin θ * Y i p.2
  let φ : ℝ → ℝ := fun θ ↦ ∫ p, softmax β (Z θ p) ∂(μ₁.prod μ₂)
  have hsoft_cont (θ : ℝ) : Continuous (fun p ↦ softmax β (Z θ p)) :=
    continuous_const.mul (Continuous.log (by dsimp [Z, X, Y]; fun_prop)
      fun p ↦ (sum_exp_pos _ _).ne')
  have hw_cont (θ : ℝ) (i : I) : Continuous (fun p ↦ softmaxWeight β (Z θ p) i) :=
    (by dsimp [Z, X, Y]; fun_prop : Continuous fun p ↦ Real.exp (β * Z θ p i)).div
      (by dsimp [Z, X, Y]; fun_prop) fun p ↦ (sum_exp_pos _ _).ne'
  have hbound_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
      ∑ i : I, (|X i p.1| + |Y i p.2|)) (μ₁.prod μ₂) :=
    integrable_finsetSum Finset.univ fun i _ ↦
      ((integrable_abs_linear_pi_gaussianReal (A i)).comp_fst (ν := μ₂)).add
        ((integrable_abs_linear_pi_gaussianReal (B i)).comp_snd (μ := μ₁))
  have hF_int (θ : ℝ) : Integrable (fun p ↦ softmax β (Z θ p)) (μ₁.prod μ₂) := by
    have hC : 0 ≤ β⁻¹ * Real.log (Fintype.card I) := mul_nonneg (inv_nonneg.mpr hβ.le)
      (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    refine (hbound_int.add (integrable_const (β⁻¹ * Real.log (Fintype.card I)))).mono'
      (hsoft_cont θ).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (Z θ p)
    have hM : |Finset.univ.sup' Finset.univ_nonempty (Z θ p)| ≤
        ∑ i : I, (|X i p.1| + |Y i p.2|) := by
      rw [hi₀]; exact (abs_unit_comb_le (Real.abs_cos_le_one θ) (Real.abs_sin_le_one θ)).trans
        (Finset.single_le_sum (f := fun i ↦ |X i p.1| + |Y i p.2|)
          (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i₀))
    constructor <;> linarith [sup'_le_softmax hβ (Z θ p), softmax_le_sup'_add hβ (Z θ p),
      (abs_le.mp hM).1, (abs_le.mp hM).2]
  let F' : ℝ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun θ p ↦
    ∑ i : I, softmaxWeight β (Z θ p) i * (-Real.sin θ * X i p.1 + Real.cos θ * Y i p.2)
  have hderiv_φ (θ : ℝ) : HasDerivAt φ (∫ p, F' θ p ∂(μ₁.prod μ₂)) θ := by
    have hF'_cont : Continuous (F' θ) :=
      continuous_sum_univ fun i ↦ (hw_cont θ i).mul (by dsimp [X, Y]; fun_prop)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun t ↦ (hsoft_cont t).aestronglyMeasurable)
      (hF_int θ) hF'_cont.aestronglyMeasurable (ae_of_all _ fun p t _ ↦ ?_) hbound_int
      (ae_of_all _ fun p t _ ↦ hasDerivAt_softmax hβ fun i ↦
        ((Real.hasDerivAt_cos t).mul_const (X i p.1)).add
          ((Real.hasDerivAt_sin t).mul_const (Y i p.2)))).2
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (softmaxWeight_nonneg β (Z t p) i)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_le_one β (Z t p) i)).trans
      (abs_unit_comb_le (by rw [abs_neg]; exact Real.abs_sin_le_one t) (Real.abs_cos_le_one t))
  have hderiv_nonneg (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) : 0 ≤ deriv φ θ := by
    rw [(hderiv_φ θ).deriv]
    have hquad_int (d : I → I → ℝ) : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeight β (Z θ p) i * softmaxWeight β (Z θ p) k * d i k) (μ₁.prod μ₂) := by
      refine (integrable_const (|(1 / 2) * Real.sin θ * Real.cos θ * β| *
        ∑ i : I, ∑ k : I, |d i k|)).mono'
        (continuous_const.mul (continuous_sum_univ fun i ↦ continuous_sum_univ fun k ↦
          ((hw_cont θ i).mul (hw_cont θ k)).mul continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun k _ ↦ ?_) (abs_nonneg _)
      rw [abs_mul, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _),
        abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (softmaxWeight_mul_le_one _ _ _ _)
    have hY_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * softmaxWeight β (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (((integrable_abs_eval_pi_gaussianReal b).comp_snd (μ := μ₁)).mono'
          (((continuous_apply b).comp continuous_snd).mul (hw_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
            exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeight_le_one _ _ _))).const_mul _
    have hX_sum_int : Integrable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
        ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * softmaxWeight β (Z θ p) i)) (μ₁.prod μ₂) :=
      integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        (((integrable_abs_eval_pi_gaussianReal a).comp_fst (ν := μ₂)).mono'
          (((continuous_apply a).comp continuous_fst).mul (hw_cont θ i)).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            dsimp only [Pi.mul_apply, Function.comp_apply]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (softmaxWeight_nonneg _ _ _)]
            exact mul_le_of_le_one_right (abs_nonneg _) (softmaxWeight_le_one _ _ _))).const_mul _
    have hF'_eq (p : (ι₁ → ℝ) × (ι₂ → ℝ)) : F' θ p =
        (Real.cos θ * ∑ i : I, ∑ b : ι₂, B i b * (p.2 b * softmaxWeight β (Z θ p) i)) -
        Real.sin θ * ∑ i : I, ∑ a : ι₁, A i a * (p.1 a * softmaxWeight β (Z θ p) i) := by
      dsimp only [F', X, Y]; simp only [Finset.mul_sum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [mul_add, Finset.mul_sum]; rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ ↦ by ring)
        (Finset.sum_congr rfl fun a _ ↦ by ring)
    have hY_part : Real.cos θ * ∫ p, ∑ i : I, ∑ b : ι₂,
          B i b * (p.2 b * softmaxWeight β (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeight β (Z θ p) i * softmaxWeight β (Z θ p) k *
            ∑ b : ι₂, (B i b - B k b) ^ 2 ∂(μ₁.prod μ₂) := by
      rw [integral_prod _ hY_sum_int, ← integral_const_mul,
        integral_prod _ (hquad_int fun i k ↦ ∑ b : ι₂, (B i b - B k b) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
      have hibp := integral_softmax_ibp_factor B (fun j ↦ Real.cos θ * X j g) (Real.sin θ) β
      have hZeq (h : ι₂ → ℝ) :
          (fun j ↦ Real.sin θ * (∑ b : ι₂, B j b * h b) + Real.cos θ * X j g) = Z θ (g, h) := by
        funext j; simp [Z, Y, add_comm]
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun h ↦ by ring)
    have hX_part : Real.sin θ * ∫ p, ∑ i : I, ∑ a : ι₁,
          A i a * (p.1 a * softmaxWeight β (Z θ p) i) ∂(μ₁.prod μ₂) =
        ∫ p, (1 / 2) * Real.sin θ * Real.cos θ * β * ∑ i : I, ∑ k : I,
          softmaxWeight β (Z θ p) i * softmaxWeight β (Z θ p) k *
            ∑ a : ι₁, (A i a - A k a) ^ 2 ∂(μ₁.prod μ₂) := by
      rw [integral_prod_symm _ hX_sum_int, ← integral_const_mul,
        integral_prod_symm _ (hquad_int fun i k ↦ ∑ a : ι₁, (A i a - A k a) ^ 2)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_); dsimp only
      have hibp := integral_softmax_ibp_factor A (fun j ↦ Real.sin θ * Y j h) (Real.cos θ) β
      have hZeq (g : ι₁ → ℝ) :
          (fun j ↦ Real.cos θ * (∑ a : ι₁, A j a * g a) + Real.sin θ * Y j h) = Z θ (g, h) := rfl
      simp_rw [hZeq] at hibp; rw [hibp, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun g ↦ by ring)
    simp_rw [hF'_eq]
    rw [integral_sub (hY_sum_int.const_mul _) (hX_sum_int.const_mul _),
      integral_const_mul, integral_const_mul, hY_part, hX_part,
      ← integral_sub (hquad_int fun i k ↦ ∑ b : ι₂, (B i b - B k b) ^ 2)
        (hquad_int fun i k ↦ ∑ a : ι₁, (A i a - A k a) ^ 2)]
    refine integral_nonneg fun p ↦ ?_; change 0 ≤ _ - _; rw [sub_nonneg]
    have hsin : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (hcomp i k)
        (mul_nonneg (softmaxWeight_nonneg _ _ _) (softmaxWeight_nonneg _ _ _))) (by positivity)
  have hmono : MonotoneOn φ (Set.Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun θ _ ↦ (hderiv_φ θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ (hderiv_φ θ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ hderiv_nonneg θ (interior_subset hθ))
  have h0le := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
  have hφ0 : φ 0 = ∫ g, softmax β (fun i ↦ X i g) ∂μ₁ := by
    dsimp only [φ, Z]; simp only [Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    rw [integral_prod _ (by simpa [Z] using hF_int 0)]; simp [integral_const]
  have hφpi : φ (Real.pi / 2) = ∫ h, softmax β (fun i ↦ Y i h) ∂μ₂ := by
    dsimp only [φ, Z]
    simp only [Real.cos_pi_div_two, zero_mul, Real.sin_pi_div_two, one_mul, zero_add]
    rw [integral_prod_symm _ (by simpa [Z] using hF_int (Real.pi / 2))]; simp [integral_const]
  rwa [hφ0, hφpi] at h0le

private lemma integrable_sup'_linear_pi_gaussianReal {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] (C : I → ι → ℝ) :
    Integrable (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_abs_linear_pi_gaussianReal (C i)).mono'
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ by fun_prop).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : I ↦ ∑ a : ι, C i a * x a)
  rw [hi₀]; exact Finset.single_le_sum (f := fun i ↦ |∑ a : ι, C i a * x a|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)

private lemma integrable_softmax_linear_pi_gaussianReal {I ι : Type*} [Fintype I] [Nonempty I]
    [Fintype ι] (C : I → ι → ℝ) {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ι → ℝ ↦ softmax β fun i ↦ ∑ a : ι, C i a * x a)
      (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have hc : 0 ≤ Real.log (Fintype.card I) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  refine (((integrable_sup'_linear_pi_gaussianReal C).abs).add
      (integrable_const (β⁻¹ * Real.log (Fintype.card I)))).mono'
    (continuous_const.mul (Continuous.log (by fun_prop) fun _ ↦
      (sum_exp_pos _ _).ne')).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]; simp only [Pi.add_apply]
  constructor <;> linarith [sup'_le_softmax hβ (fun i ↦ ∑ a : ι, C i a * x a),
    softmax_le_sup'_add hβ (fun i ↦ ∑ a : ι, C i a * x a),
    neg_abs_le (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a),
    le_abs_self (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι, C i a * x a),
    mul_nonneg (inv_nonneg.mpr hβ.le) hc]

/-- **Sudakov–Fernique Gaussian comparison theorem (finite index set).** If every pair `(i, j)`
satisfies `∑ a, (A i a - A j a) ^ 2 ≤ ∑ b, (B i b - B j b) ^ 2`, then
`𝔼[sup_i ∑_a A i a g_a] ≤ 𝔼[sup_i ∑_b B i b h_b]`. -/
theorem integral_sup'_le_of_sq_sub_le_pi_gaussianReal
    {I ι₁ ι₂ : Type*} [Fintype I] [Nonempty I] [Fintype ι₁] [Fintype ι₂]
    (A : I → ι₁ → ℝ) (B : I → ι₂ → ℝ)
    (hcomp : ∀ i j : I, ∑ a : ι₁, (A i a - A j a) ^ 2 ≤ ∑ b : ι₂, (B i b - B j b) ^ 2) :
    ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ a : ι₁, A i a * g a)
        ∂(Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) ≤
      ∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b)
        ∂(Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) := by
  set μ₁ : Measure (ι₁ → ℝ) := Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1
  set μ₂ : Measure (ι₂ → ℝ) := Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1
  have hsupX_int := integrable_sup'_linear_pi_gaussianReal A
  have hsupY_int := integrable_sup'_linear_pi_gaussianReal B
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set c : ℝ := Real.log (Fintype.card I)
  have hc : 0 ≤ c := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  set β : ℝ := (c + 1) / ε; have hβ : 0 < β := div_pos (by linarith) hε
  have h1 := integral_mono hsupX_int (integrable_softmax_linear_pi_gaussianReal A hβ) fun _ ↦
    sup'_le_softmax hβ _
  have h2 : ∫ h, softmax β (fun i ↦ ∑ b : ι₂, B i b * h b) ∂μ₂ ≤
      (∫ h, (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b) ∂μ₂) +
        β⁻¹ * c := by
    calc ∫ h, softmax β (fun i ↦ ∑ b : ι₂, B i b * h b) ∂μ₂
        ≤ ∫ h, ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ∑ b : ι₂, B i b * h b) +
            β⁻¹ * c) ∂μ₂ := integral_mono (integrable_softmax_linear_pi_gaussianReal B hβ)
          (hsupY_int.add (integrable_const _)) fun _ ↦ softmax_le_sup'_add hβ _
      _ = _ := by
          rw [integral_add hsupY_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hβc : β⁻¹ * c ≤ ε := by
    rw [show β⁻¹ * c = ε * (c / (c + 1)) by dsimp only [β]; field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).mpr (by linarith))
  linarith [integral_softmax_le_of_sq_sub_le A B hcomp hβ]

end SudakovFernique

/-! ### 4. Gordon–Chevet operator-norm expectation bound -/

section GordonChevet

private lemma memLp_linear_pi_gaussianReal_two {q : ℕ} (c : Fin q → ℝ) :
    MemLp (fun g : Fin q → ℝ ↦ ∑ j : Fin q, c j * g j) 2
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) :=
  memLp_finsetSum (Finset.univ : Finset (Fin q)) fun j _ ↦
    ((memLp_id_gaussianReal 2).const_mul (c j)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j)

private lemma memLp_norm_toEuclideanLin_pi_gaussianReal {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) :
    MemLp (fun g : Fin q → ℝ ↦ ‖M.toEuclideanLin (WithLp.toLp 2 g)‖) 2
      (Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) := by
  have hf_cont : Continuous (fun g : Fin q → ℝ ↦ ‖M.toEuclideanLin (WithLp.toLp 2 g)‖) := by
    change Continuous fun g : Fin q → ℝ ↦
      ‖M.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 g)‖; fun_prop
  refine (memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable).mpr ?_
  refine (integrable_finsetSum Finset.univ fun i : Fin p ↦ fun _ ↦
      (memLp_linear_pi_gaussianReal_two (fun j ↦ M i j)).integrable_sq).congr
    (ae_of_all _ fun g ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **Gaussian Euclidean-norm expectation bound.** For `M : Matrix (Fin p) (Fin q) ℝ`,
`𝔼[‖M g‖₂] ≤ √tr(Mᵀ M)` under the standard Gaussian product measure on `Fin q → ℝ`. -/
theorem integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) :
    ∫ g, ‖M.toEuclideanLin (WithLp.toLp 2 g)‖
        ∂(Measure.pi fun _ : Fin q ↦ gaussianReal 0 1) ≤ √(Mᵀ * M).trace := by
  set μ : Measure (Fin q → ℝ) := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1
  let f : (Fin q → ℝ) → ℝ := fun g ↦ ‖M.toEuclideanLin (WithLp.toLp 2 g)‖
  have hf_sq (g : Fin q → ℝ) : f g ^ 2 = ∑ i : Fin p, (∑ j : Fin q, M i j * g j) ^ 2 := by
    dsimp only [f]; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hvar := variance_nonneg f μ
  rw [variance_eq_sub (memLp_norm_toEuclideanLin_pi_gaussianReal M)] at hvar
  have hrow (i : Fin p) : ∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ = ∑ j : Fin q, M i j ^ 2 := by
    have hterm_int (j : Fin q) : Integrable (fun g : Fin q → ℝ ↦ M i j * g j) μ :=
      (((memLp_id_gaussianReal 2).const_mul (M i j)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j)).integrable one_le_two
    have hmean : ∫ g, (∑ j : Fin q, M i j * g j) ∂μ = 0 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hmp := measurePreserving_eval (fun _ : Fin q ↦ gaussianReal 0 1) j
      have heval : ∫ g : Fin q → ℝ, g j ∂μ = 0 := by
        have h := integral_map (μ := Measure.pi fun _ : Fin q ↦ gaussianReal 0 1)
          (f := fun t : ℝ ↦ t) hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable
        rw [hmp.map_eq, integral_id_gaussianReal] at h
        exact h.symm
      rw [integral_const_mul, heval, mul_zero]
    have hvar_i : Var[fun g : Fin q → ℝ ↦ ∑ j : Fin q, M i j * g j; μ] =
        ∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ := by
      rw [variance_eq_sub (memLp_linear_pi_gaussianReal_two (fun j ↦ M i j))]
      change (∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ) -
        (∫ g, (∑ j : Fin q, M i j * g j) ∂μ) ^ 2 = _
      rw [hmean]; ring
    rw [← hvar_i, show (fun g : Fin q → ℝ ↦ ∑ j : Fin q, M i j * g j) =
        ∑ j : Fin q, fun g : Fin q → ℝ ↦ M i j * g j by funext g; simp,
      variance_sum_pi (X := fun j (t : ℝ) ↦ M i j * t)
        (fun j ↦ (memLp_id_gaussianReal 2).const_mul (M i j))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Var[fun t : ℝ ↦ M i j * (id t); gaussianReal 0 1] = M i j ^ 2
    rw [variance_const_mul, variance_id_gaussianReal, NNReal.coe_one, mul_one]
  have hsq_eq : ∫ g, f g ^ 2 ∂μ = (Mᵀ * M).trace := by
    simp_rw [hf_sq]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      (memLp_linear_pi_gaussianReal_two (fun j ↦ M i j)).integrable_sq]
    calc ∑ i : Fin p, ∫ g, (∑ j : Fin q, M i j * g j) ^ 2 ∂μ
        = ∑ i : Fin p, ∑ j : Fin q, M i j ^ 2 := Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = ∑ j : Fin q, ∑ i : Fin p, M i j ^ 2 := Finset.sum_comm
      _ = (Mᵀ * M).trace := by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
  exact Real.le_sqrt_of_sq_le
    ((by simpa only [Pi.pow_apply, sub_nonneg] using hvar : (∫ g, f g ∂μ) ^ 2 ≤ _).trans_eq hsq_eq)

private lemma opNorm_toEuclideanLin_le_sum_abs {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  calc ‖A.toEuclideanLin.toContinuousLinearMap v‖ = √(∑ i : Fin p, |(A *ᵥ v.ofLp) i| ^ 2) := by
        change ‖A.toEuclideanLin v‖ = _; rw [EuclideanSpace.norm_eq]; simp [Matrix.toLpLin_apply]
    _ ≤ ∑ i : Fin p, |(A *ᵥ v.ofLp) i| :=
        (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)).trans_eq
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    _ ≤ ∑ i : Fin p, ∑ j : Fin q, |A i j| * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
          (abs_nonneg _)
    _ = (∑ i : Fin p, ∑ j : Fin q, |A i j|) * ‖v‖ := by simp_rw [← Finset.sum_mul]

private lemma gordon_chevet_sq_sub_le {r k : ℕ} (x₁ x₂ : Fin r → ℝ) (y₁ y₂ : Fin k → ℝ) :
    ∑ q : Fin r × Fin k, (x₁ q.1 * y₁ q.2 - x₂ q.1 * y₂ q.2) ^ 2 ≤
      ∑ s : Fin r ⊕ Fin k,
        (Sum.elim (fun a ↦ ‖WithLp.toLp 2 y₁‖ * x₁ a) (fun b ↦ ‖WithLp.toLp 2 x₁‖ * y₁ b) s -
          Sum.elim (fun a ↦ ‖WithLp.toLp 2 y₂‖ * x₂ a) (fun b ↦ ‖WithLp.toLp 2 x₂‖ * y₂ b) s) ^
          2 := by
  let nx₁ := ‖WithLp.toLp 2 x₁‖; let nx₂ := ‖WithLp.toLp 2 x₂‖
  let ny₁ := ‖WithLp.toLp 2 y₁‖; let ny₂ := ‖WithLp.toLp 2 y₂‖
  have hsq {d : ℕ} (v : Fin d → ℝ) : ∑ i : Fin d, v i ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hlin {d : ℕ} (c₁ c₂ : ℝ) (v₁ v₂ : Fin d → ℝ) :
      ∑ i : Fin d, (c₁ * v₁ i - c₂ * v₂ i) ^ 2 =
        c₁ ^ 2 * ‖WithLp.toLp 2 v₁‖ ^ 2 + c₂ ^ 2 * ‖WithLp.toLp 2 v₂‖ ^ 2 -
          2 * c₁ * c₂ * ∑ i : Fin d, v₁ i * v₂ i := by
    have hexp (i : Fin d) : (c₁ * v₁ i - c₂ * v₂ i) ^ 2 =
        c₁ ^ 2 * v₁ i ^ 2 + c₂ ^ 2 * v₂ i ^ 2 - (2 * c₁ * c₂) * (v₁ i * v₂ i) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq]
  have hix : ∑ a : Fin r, x₁ a * x₂ a ≤ nx₁ * nx₂ := by
    simpa [nx₁, nx₂, PiLp.inner_apply, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂)
  have hiy : ∑ b : Fin k, y₁ b * y₂ b ≤ ny₁ * ny₂ := by
    simpa [ny₁, ny₂, PiLp.inner_apply, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 y₁) (WithLp.toLp 2 y₂)
  set ix := ∑ a : Fin r, x₁ a * x₂ a; set iy := ∑ b : Fin k, y₁ b * y₂ b
  have hLHS : ∑ q : Fin r × Fin k, (x₁ q.1 * y₁ q.2 - x₂ q.1 * y₂ q.2) ^ 2 =
      nx₁ ^ 2 * ny₁ ^ 2 + nx₂ ^ 2 * ny₂ ^ 2 - 2 * ix * iy := by
    rw [Fintype.sum_prod_type]
    have hexp (a : Fin r) (b : Fin k) : (x₁ a * y₁ b - x₂ a * y₂ b) ^ 2 =
        x₁ a ^ 2 * y₁ b ^ 2 + x₂ a ^ 2 * y₂ b ^ 2 - 2 * (x₁ a * x₂ a * (y₁ b * y₂ b)) := by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hsq]; ring
  have hRHS : ∑ s : Fin r ⊕ Fin k, (Sum.elim (fun a ↦ ny₁ * x₁ a) (fun b ↦ nx₁ * y₁ b) s -
        Sum.elim (fun a ↦ ny₂ * x₂ a) (fun b ↦ nx₂ * y₂ b) s) ^ 2 =
      2 * nx₁ ^ 2 * ny₁ ^ 2 + 2 * nx₂ ^ 2 * ny₂ ^ 2 -
        2 * ny₁ * ny₂ * ix - 2 * nx₁ * nx₂ * iy := by
    rw [Fintype.sum_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr, hlin]; ring
  rw [hLHS, hRHS]
  have hnonneg : 0 ≤ (nx₁ * ny₁ - nx₂ * ny₂) ^ 2 + 2 * (nx₁ * nx₂ - ix) * (ny₁ * ny₂ - iy) :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hix)) (sub_nonneg.mpr hiy))
  linarith

private lemma inner_mul_mul_toEuclideanLin {m r k n : ℕ} (S : Matrix (Fin m) (Fin r) ℝ)
    (G : Matrix (Fin r) (Fin k) ℝ) (T : Matrix (Fin k) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, (S * G * T).toEuclideanLin v⟫ =
      ∑ q : Fin r × Fin k, (Sᵀ *ᵥ u.ofLp) q.1 * (T *ᵥ v.ofLp) q.2 * G q.1 q.2 := by
  have hadj : ⟪u, (S * G * T).toEuclideanLin v⟫ =
      ⟪Sᵀ.toEuclideanLin u, G.toEuclideanLin (T.toEuclideanLin v)⟫ := by
    rw [show (S * G * T).toEuclideanLin v = S.toEuclideanLin (G.toEuclideanLin (T.toEuclideanLin v))
        by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
      ← Matrix.conjTranspose_eq_transpose_of_trivial S,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hadj, PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.toLpLin_apply, RCLike.inner_apply, conj_trivial]
  change (∑ b : Fin k, G a b * (T *ᵥ v.ofLp) b) * (Sᵀ *ᵥ u.ofLp) a = _
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring

open scoped Matrix.Norms.L2Operator in
private lemma opNorm_transpose_toEuclideanLin {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  have h := Matrix.l2_opNorm_conjTranspose M
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h; exact h

private lemma sum_transpose_mulVec_mul_le {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (hu : ‖u‖ = 1) (g : Fin q → ℝ) :
    ∑ a : Fin q, (Mᵀ *ᵥ u.ofLp) a * g a ≤ ‖M.toEuclideanLin (WithLp.toLp 2 g)‖ := by
  have hadj : ⟪Mᵀ.toEuclideanLin u, WithLp.toLp 2 g⟫ = ⟪u, M.toEuclideanLin (WithLp.toLp 2 g)⟫ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  have hinner : ∑ a : Fin q, (Mᵀ *ᵥ u.ofLp) a * g a = ⟪u, M.toEuclideanLin (WithLp.toLp 2 g)⟫ := by
    rw [← hadj, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [Matrix.toLpLin_apply, mul_comm]
  rw [hinner]; exact (real_inner_le_norm _ _).trans_eq (by rw [hu, one_mul])

private lemma exists_symm_finset_isCover_sphere {d : ℕ} (hd : 0 < d) {η : ℝ≥0} (hη0 : 0 < η) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin d)),
      (U : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) U ∧
      U.Nonempty ∧ ∀ u ∈ U, -u ∈ U := by
  classical
  obtain ⟨U₀, hsub, hcov, _⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hη0.ne'
  refine ⟨U₀ ∪ U₀.image (-·), ?_, hcov.mono fun u hu ↦ Finset.mem_coe.mpr
      (Finset.mem_union_left _ hu), ?_, ?_⟩
  · intro u hu; simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hu
    rcases hu with hu | ⟨u', hu', rfl⟩
    · exact hsub hu
    · simpa [Metric.mem_sphere] using hsub hu'
  · obtain ⟨u, hu, _⟩ := hcov.exists_norm_sub_le
      (by simp : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈ Metric.sphere 0 1)
    exact ⟨u, Finset.mem_union_left _ hu⟩
  · intro u hu; simp only [Finset.mem_union, Finset.mem_image] at hu ⊢
    rcases hu with hu | ⟨u', hu', rfl⟩
    · exact Or.inr ⟨u, hu, rfl⟩
    · exact Or.inl (by simpa using hu')

/-- **Gordon–Chevet operator-norm expectation bound.** For any `S : Matrix (Fin m) (Fin r) ℝ` and
`T : Matrix (Fin k) (Fin n) ℝ`, under `G ~ stdGaussianMatrix r k`,
`𝔼 ‖S G T‖₂ ≤ ‖S‖₂ √tr(Tᵀ T) + √tr(Sᵀ S) ‖T‖₂`. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_le {m r k n : ℕ}
    (S : Matrix (Fin m) (Fin r) ℝ) (T : Matrix (Fin k) (Fin n) ℝ) :
    ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix r k) ≤
      ‖S.toEuclideanLin.toContinuousLinearMap‖ * √(Tᵀ * T).trace +
        √(Sᵀ * S).trace * ‖T.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  have hRHS_nonneg : 0 ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ * √(Tᵀ * T).trace +
      √(Sᵀ * S).trace * ‖T.toEuclideanLin.toContinuousLinearMap‖ := by positivity
  by_cases hm : m = 0
  · subst hm
    have hz (G : Matrix (Fin r) (Fin k) ℝ) : ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ =
        0 := by rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
      ext v i; exact Fin.elim0 i, norm_zero]
    simp_rw [hz]; rw [integral_zero]; exact hRHS_nonneg
  by_cases hn : n = 0
  · subst hn
    have hz (G : Matrix (Fin r) (Fin k) ℝ) : ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ =
        0 := by rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
      ext v i; simp [Subsingleton.elim v 0], norm_zero]
    simp_rw [hz]; rw [integral_zero]; exact hRHS_nonneg
  set μG := stdGaussianMatrix r k
  set f : Matrix (Fin r) (Fin k) ℝ → ℝ := fun G ↦ ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖
  have hf_cont : Continuous f := by
    let φ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
    exact continuous_norm.comp ((LinearMap.continuous_of_finiteDimensional φ).comp
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const))
  have hf_int : Integrable f μG := by
    have hdom : Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦
        ‖S.toEuclideanLin.toContinuousLinearMap‖ * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
          ∑ a : Fin r, ∑ b : Fin k, |G a b|) μG :=
      (integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        ((memLp_apply_matrixNormalMeasure 0 1 1 a b 1).integrable le_rfl).abs).const_mul _
    refine hdom.mono' hf_cont.aestronglyMeasurable (ae_of_all _ fun G ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    open scoped Matrix.Norms.L2Operator in
    calc f G ≤ ‖S * G‖ * ‖T‖ := Matrix.l2_opNorm_mul (S * G) T
      _ ≤ (‖S‖ * ‖G‖) * ‖T‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul S G) (norm_nonneg T)
      _ = ‖S‖ * ‖T‖ * ‖G‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (opNorm_toEuclideanLin_le_sum_abs G) (by positivity)
  have hnet_bound (η : ℝ≥0) (hη0 : 0 < η) (hη : η < (1 / 2 : ℝ≥0)) :
      (1 - 2 * (η : ℝ)) * ∫ G, f G ∂μG ≤
        ‖S.toEuclideanLin.toContinuousLinearMap‖ * √(Tᵀ * T).trace +
          √(Sᵀ * S).trace * ‖T.toEuclideanLin.toContinuousLinearMap‖ := by
    obtain ⟨U, hU_sub, hU_cov, hU_ne, hU_symm⟩ :=
      exists_symm_finset_isCover_sphere (Nat.pos_of_ne_zero hm) hη0
    obtain ⟨V, hV_sub, hV_cov, hV_ne, _⟩ :=
      exists_symm_finset_isCover_sphere (Nat.pos_of_ne_zero hn) hη0
    let I := ↥(U ×ˢ V); have : Nonempty I := (hU_ne.product hV_ne).coe_sort
    let xVec : I → Fin r → ℝ := fun p ↦ Sᵀ *ᵥ p.val.1.ofLp
    let yVec : I → Fin k → ℝ := fun p ↦ T *ᵥ p.val.2.ofLp
    let A : I → Fin r × Fin k → ℝ := fun p q ↦ xVec p q.1 * yVec p q.2
    let B : I → Fin r ⊕ Fin k → ℝ := fun p s ↦
      Sum.elim (fun a ↦ ‖WithLp.toLp 2 (yVec p)‖ * xVec p a)
        (fun b ↦ ‖WithLp.toLp 2 (xVec p)‖ * yVec p b) s
    have hpt (G : Matrix (Fin r) (Fin k) ℝ) : (1 - 2 * (η : ℝ)) * f G ≤
        Finset.univ.sup' Finset.univ_nonempty
          fun p : I ↦ ∑ q : Fin r × Fin k, A p q * G q.1 q.2 := by
      set M : ℝ := Finset.univ.sup' Finset.univ_nonempty
        fun p : I ↦ ∑ q : Fin r × Fin k, A p q * G q.1 q.2
      have hle_M (u : EuclideanSpace ℝ (Fin m)) (hu : u ∈ U)
          (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ V) : ⟪u, (S * G * T).toEuclideanLin v⟫ ≤ M := by
        rw [inner_mul_mul_toEuclideanLin S G T u v]
        exact Finset.le_sup' (f := fun p : I ↦ ∑ q : Fin r × Fin k, A p q * G q.1 q.2)
          (Finset.mem_univ (⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩⟩ : I))
      have hM_abs : ∀ v ∈ (V : Set _), ∀ u ∈ (U : Set _),
          |⟪u, (S * G * T).toEuclideanLin.toContinuousLinearMap v⟫| ≤ M := by
        intro v hv u hu; refine abs_le.mpr ⟨?_, hle_M u hu v hv⟩
        change -M ≤ ⟪u, (S * G * T).toEuclideanLin v⟫
        have hneg := inner_neg_left (𝕜 := ℝ) u ((S * G * T).toEuclideanLin v)
        linarith [hneg, hle_M (-u) (hU_symm u hu) v hv]
      have hM0 : 0 ≤ M := by
        obtain ⟨u, hu⟩ := hU_ne; obtain ⟨v, hv⟩ := hV_ne
        exact (abs_nonneg _).trans (hM_abs v hv u hu)
      have hden : 0 < 1 - 2 * (η : ℝ) := by
        have : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
        linarith
      exact (le_inv_mul_iff₀ hden).mp (ContinuousLinearMap.opNorm_le_of_isCover_sphere
        (S * G * T).toEuclideanLin.toContinuousLinearMap hη hM0
        (hU_sub.trans Metric.sphere_subset_closedBall) hM_abs hV_cov hU_cov)
    have hmpG := measurePreserving_entry_stdGaussianMatrix r k
    have hcontX : Continuous (fun g : Fin r × Fin k → ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ q : Fin r × Fin k, A p q * g q) :=
      Continuous.finset_sup'_apply Finset.univ_nonempty fun p _ ↦ by fun_prop
    have hsupG_int : Integrable (fun G : Matrix (Fin r) (Fin k) ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ q : Fin r × Fin k, A p q * G q.1 q.2) μG :=
      (hmpG.integrable_comp hcontX.aestronglyMeasurable).mpr
        (integrable_sup'_linear_pi_gaussianReal A)
    have hstep1 : (1 - 2 * (η : ℝ)) * ∫ G, f G ∂μG ≤
        ∫ g, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ q : Fin r × Fin k, A p q * g q)
          ∂(Measure.pi fun _ : Fin r × Fin k ↦ gaussianReal 0 1) := by
      rw [← integral_const_mul]
      refine (integral_mono (hf_int.const_mul _) hsupG_int hpt).trans_eq ?_
      rw [← hmpG.map_eq, integral_map hmpG.measurable.aemeasurable hcontX.aestronglyMeasurable]
    have hSF := integral_sup'_le_of_sq_sub_le_pi_gaussianReal A B
      (fun p₁ p₂ ↦ gordon_chevet_sq_sub_le (xVec p₁) (xVec p₂) (yVec p₁) (yVec p₂))
    set μS : Measure (Fin r ⊕ Fin k → ℝ) := Measure.pi fun _ : Fin r ⊕ Fin k ↦ gaussianReal 0 1
    let gOf : (Fin r ⊕ Fin k → ℝ) → Fin r → ℝ := fun z a ↦ z (Sum.inl a)
    let hOf : (Fin r ⊕ Fin k → ℝ) → Fin k → ℝ := fun z b ↦ z (Sum.inr b)
    have hY_pt (z : Fin r ⊕ Fin k → ℝ) :
        (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦ ∑ s : Fin r ⊕ Fin k, B p s * z s) ≤
          ‖T.toEuclideanLin.toContinuousLinearMap‖ * ‖S.toEuclideanLin (WithLp.toLp 2 (gOf z))‖ +
            ‖S.toEuclideanLin.toContinuousLinearMap‖ *
              ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 (hOf z))‖ := by
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      have hu : ‖p.val.1‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hU_sub (Finset.mem_product.mp p.property).1)
      have hv : ‖p.val.2‖ = 1 :=
        mem_sphere_zero_iff_norm.mp (hV_sub (Finset.mem_product.mp p.property).2)
      rw [Fintype.sum_sum_type]; simp only [B, Sum.elim_inl, Sum.elim_inr]
      have hny : ‖WithLp.toLp 2 (yVec p)‖ ≤ ‖T.toEuclideanLin.toContinuousLinearMap‖ := by
        simpa [hv, yVec, Matrix.toLpLin_apply] using
          T.toEuclideanLin.toContinuousLinearMap.le_opNorm p.val.2
      have hnx : ‖WithLp.toLp 2 (xVec p)‖ ≤ ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
        simpa [hu, xVec, Matrix.toLpLin_apply, opNorm_transpose_toEuclideanLin S] using
          Sᵀ.toEuclideanLin.toContinuousLinearMap.le_opNorm p.val.1
      refine add_le_add ?_ ?_
      · calc ∑ a : Fin r, ‖WithLp.toLp 2 (yVec p)‖ * xVec p a * z (Sum.inl a)
            = ‖WithLp.toLp 2 (yVec p)‖ * ∑ a : Fin r, xVec p a * gOf z a := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
          _ ≤ ‖WithLp.toLp 2 (yVec p)‖ * ‖S.toEuclideanLin (WithLp.toLp 2 (gOf z))‖ :=
              mul_le_mul_of_nonneg_left (sum_transpose_mulVec_mul_le S p.val.1 hu (gOf z))
                (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hny (norm_nonneg _)
      · calc ∑ b : Fin k, ‖WithLp.toLp 2 (xVec p)‖ * yVec p b * z (Sum.inr b)
            = ‖WithLp.toLp 2 (xVec p)‖ * ∑ b : Fin k, yVec p b * hOf z b := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
          _ ≤ ‖WithLp.toLp 2 (xVec p)‖ * ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 (hOf z))‖ :=
              mul_le_mul_of_nonneg_left
                (by simpa [yVec] using sum_transpose_mulVec_mul_le Tᵀ p.val.2 hv (hOf z))
                (norm_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_right hnx (norm_nonneg _)
    have hmp_g : MeasurePreserving gOf μS (Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) :=
      measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi _)
    have hmp_h : MeasurePreserving hOf μS (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) :=
      measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi _)
    have hSg_int := (memLp_norm_toEuclideanLin_pi_gaussianReal S).integrable one_le_two
    have hTh_int := (memLp_norm_toEuclideanLin_pi_gaussianReal Tᵀ).integrable one_le_two
    have hSg_comp : Integrable (fun z ↦ ‖S.toEuclideanLin (WithLp.toLp 2 (gOf z))‖) μS :=
      ((memLp_norm_toEuclideanLin_pi_gaussianReal S).comp_measurePreserving hmp_g).integrable
        one_le_two
    have hTh_comp : Integrable (fun z ↦ ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 (hOf z))‖) μS :=
      ((memLp_norm_toEuclideanLin_pi_gaussianReal Tᵀ).comp_measurePreserving hmp_h).integrable
        one_le_two
    have hSg_eq : ∫ z, ‖S.toEuclideanLin (WithLp.toLp 2 (gOf z))‖ ∂μS =
        ∫ g, ‖S.toEuclideanLin (WithLp.toLp 2 g)‖
          ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1) := by
      have h := integral_map hmp_g.measurable.aemeasurable
        (hmp_g.map_eq.symm ▸ hSg_int.aestronglyMeasurable)
      rw [hmp_g.map_eq] at h; exact h.symm
    have hTh_eq : ∫ z, ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 (hOf z))‖ ∂μS =
        ∫ h, ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 h)‖
          ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
      have h := integral_map hmp_h.measurable.aemeasurable
        (hmp_h.map_eq.symm ▸ hTh_int.aestronglyMeasurable)
      rw [hmp_h.map_eq] at h; exact h.symm
    have hstep2 : ∫ z, (Finset.univ.sup' Finset.univ_nonempty fun p : I ↦
          ∑ s : Fin r ⊕ Fin k, B p s * z s) ∂μS ≤
        ‖T.toEuclideanLin.toContinuousLinearMap‖ * √(Sᵀ * S).trace +
          ‖S.toEuclideanLin.toContinuousLinearMap‖ * √(Tᵀ * T).trace := by
      calc _ ≤ ∫ z, (‖T.toEuclideanLin.toContinuousLinearMap‖ *
                ‖S.toEuclideanLin (WithLp.toLp 2 (gOf z))‖ +
              ‖S.toEuclideanLin.toContinuousLinearMap‖ *
                ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 (hOf z))‖) ∂μS :=
            integral_mono (integrable_sup'_linear_pi_gaussianReal B)
              ((hSg_comp.const_mul _).add (hTh_comp.const_mul _)) hY_pt
        _ = ‖T.toEuclideanLin.toContinuousLinearMap‖ * (∫ g, ‖S.toEuclideanLin (WithLp.toLp 2 g)‖
              ∂(Measure.pi fun _ : Fin r ↦ gaussianReal 0 1)) +
            ‖S.toEuclideanLin.toContinuousLinearMap‖ * (∫ h, ‖Tᵀ.toEuclideanLin (WithLp.toLp 2 h)‖
              ∂(Measure.pi fun _ : Fin k ↦ gaussianReal 0 1)) := by
            rw [integral_add (hSg_comp.const_mul _) (hTh_comp.const_mul _),
              integral_const_mul, integral_const_mul, hSg_eq, hTh_eq]
        _ ≤ ‖T.toEuclideanLin.toContinuousLinearMap‖ * √(Sᵀ * S).trace +
            ‖S.toEuclideanLin.toContinuousLinearMap‖ * √(Tᵀᵀ * Tᵀ).trace := by
            gcongr
            · exact integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace S
            · exact integral_norm_toEuclideanLin_pi_gaussianReal_le_sqrt_trace Tᵀ
        _ = _ := by rw [Matrix.transpose_transpose, Matrix.trace_mul_comm T Tᵀ]
    linarith [hstep1, hSF, hstep2]
  have hLHS_nonneg : 0 ≤ ∫ G, f G ∂μG := integral_nonneg fun _ ↦ norm_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ≥0 := ⟨min (1 / 4) (ε / (2 * (∫ G, f G ∂μG) + 1)), by positivity⟩
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hη : η < (1 / 2 : ℝ≥0) := (min_le_left (1 / 4 : ℝ) _).trans_lt (by norm_num)
  have h2η : 2 * (η : ℝ) * ∫ G, f G ∂μG ≤ ε := by
    have hpos : 0 < 2 * (∫ G, f G ∂μG) + 1 := by linarith
    have hη_le : (η : ℝ) ≤ ε / (2 * (∫ G, f G ∂μG) + 1) := min_le_right _ _
    calc 2 * (η : ℝ) * ∫ G, f G ∂μG ≤ 2 * (ε / (2 * (∫ G, f G ∂μG) + 1)) * ∫ G, f G ∂μG := by
          gcongr
      _ = ε * ((2 * ∫ G, f G ∂μG) / (2 * (∫ G, f G ∂μG) + 1)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr (by linarith)) hε.le
      _ = ε := mul_one ε
  linarith [hnet_bound η hη0 hη]

end GordonChevet

/-! ### 5. Non-vacuity and boundary witnesses -/

section Witnesses

/-- **Non-vacuity witness (`1 × 1` Gordon–Chevet).** For `S = 1, T = 1` on `Fin 1`, the expected
operator norm is `√(2 / π)`, while the Gordon–Chevet upper bound is `2`. -/
theorem integral_opNorm_stdGaussianMatrix_one_one :
    ∫ G, ‖((1 : Matrix (Fin 1) (Fin 1) ℝ) * G * 1).toEuclideanLin.toContinuousLinearMap‖
        ∂(stdGaussianMatrix 1 1) = √(2 / Real.pi) ∧
      ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ *
          √((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1).trace +
        √((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1).trace *
          ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 2 := by
  have hnorm_one (G : Matrix (Fin 1) (Fin 1) ℝ) :
      ‖((1 : Matrix (Fin 1) (Fin 1) ℝ) * G * 1).toEuclideanLin.toContinuousLinearMap‖ =
        |G 0 0| := by
    simp only [one_mul, mul_one]
    have hdiag : G = Matrix.diagonal (fun _ : Fin 1 ↦ G 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp
    open scoped Matrix.Norms.L2Operator in
    calc ‖G.toEuclideanLin.toContinuousLinearMap‖ = ‖Matrix.diagonal (fun _ : Fin 1 ↦ G 0 0)‖ := by
          rw [← hdiag]; rfl
      _ = ‖(fun _ : Fin 1 ↦ G 0 0)‖ := Matrix.l2_opNorm_diagonal _
      _ = |G 0 0| := by simp [Pi.norm_def]
  have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    simpa [one_mul, mul_one] using hnorm_one 1
  have htr : ((1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1).trace = 1 := by simp [Matrix.trace]
  refine ⟨?_, by rw [h1, htr]; norm_num⟩; simp_rw [hnorm_one]
  have hmap : (stdGaussianMatrix 1 1).map (fun G : Matrix (Fin 1) (Fin 1) ℝ ↦ G 0 0) =
      gaussianReal 0 1 := by
    simpa [stdGaussianMatrix_def] using map_apply_matrixNormalMeasure
      (0 : Matrix (Fin 1) (Fin 1) ℝ) Matrix.PosSemidef.one Matrix.PosSemidef.one 0 0
  rw [← integral_map (Matrix.measurable_apply (i := 0) (j := 0)).aemeasurable (by fun_prop), hmap]
  simpa using integral_abs_gaussianReal 1

/-- **Boundary witness (`m = 0`).** Expected operator norm of `S * G * T` vanishes when `m = 0`. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_zero_left {r k n : ℕ}
    (S : Matrix (Fin 0) (Fin r) ℝ) (T : Matrix (Fin k) (Fin n) ℝ) :
    ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix r k) = 0 := by
  have hz (G : Matrix (Fin r) (Fin k) ℝ) : ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ =
      0 := by rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
    ext v i; exact Fin.elim0 i, norm_zero]
  simp_rw [hz]; simp

/-- **Boundary witness (`n = 0`).** Expected operator norm of `S * G * T` vanishes when `n = 0`. -/
theorem integral_opNorm_mul_mul_stdGaussianMatrix_zero_right {m r k : ℕ}
    (S : Matrix (Fin m) (Fin r) ℝ) (T : Matrix (Fin k) (Fin 0) ℝ) :
    ∫ G, ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ ∂(stdGaussianMatrix r k) = 0 := by
  have hz (G : Matrix (Fin r) (Fin k) ℝ) : ‖(S * G * T).toEuclideanLin.toContinuousLinearMap‖ =
      0 := by rw [show (S * G * T).toEuclideanLin.toContinuousLinearMap = 0 by
    ext v i; simp [Subsingleton.elim v 0], norm_zero]
  simp_rw [hz]; simp

/-- **Nontrivial Gaussian sketch witness on `Fin 2`.** For `x = ![1, 0]` and `k = 2`, the
`(√2)⁻¹`-scaled Gaussian sketch has expectation `1` and variance `1`. -/
theorem exists_fin_two_gaussian_sketch_witness :
    ∃ x : Fin 2 → ℝ, x ⬝ᵥ x = 1 ∧
      ∫ G, x ⬝ᵥ ((G * Gᵀ) *ᵥ x) ∂(scaledGaussianMatrix 2 2 (√(2 : ℝ))⁻¹) = 1 ∧
      Var[fun G ↦ x ⬝ᵥ ((G * Gᵀ) *ᵥ x); scaledGaussianMatrix 2 2 (√(2 : ℝ))⁻¹] = 1 := by
  refine ⟨![1, 0], by simp [dotProduct], ?_, ?_⟩
  · simpa [dotProduct] using
      integral_dotProduct_mul_transpose_mulVec_sketch (k := 2) (by decide) 2 ![1, 0]
  · simpa [dotProduct] using
      variance_dotProduct_mul_transpose_mulVec_sketch (k := 2) (by decide) 2 ![1, 0]

end Witnesses

end TauCeti.Probability
