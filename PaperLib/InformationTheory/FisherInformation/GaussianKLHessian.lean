module

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Gaussian Fisher Information Matrix and KL-Divergence Hessian

This module establishes the reparameterization integral identity for multivariate Gaussian
distributions, defines the multivariate Gaussian Fisher information matrix for a general
parameterized family of means and covariances, proves its symmetry and positive semidefiniteness,
and identifies it with the Hessian of the Kullback--Leibler divergence
`θ ↦ D_KL(𝒩(μ(θ), S(θ)) ‖ 𝒩(μ(θ₀), S(θ₀)))` at the base parameter `θ₀`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
over universe-polymorphic finite index types `{ι κ : Type*}`. Calculus statements on matrix-valued
maps use Mathlib's `L∞` operator norm (`open scoped Matrix.Norms.Operator`), matching
`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`.

## Main results

* `InformationTheory.integral_multivariateGaussian_cholesky`: reparameterization identity expressing
  integration against `𝒩(μ, L Lᵀ)` as integration of `ε ↦ f (L ε + μ)` against `𝒩(0, I)`.
* `InformationTheory.gaussianFisherMatrix`: the Gaussian Fisher information matrix
  `F_{i j} = ⟪dμ i, S⁻¹ (dμ j)⟫ + 2⁻¹ * tr(S⁻¹ (dS i) S⁻¹ (dS j))`, together with
  `gaussianFisherMatrix_def`, `gaussianFisherMatrix_apply`, `gaussianFisherMatrix_isSymm`,
  `gaussianFisherMatrix_quadraticForm_eq`, `gaussianFisherMatrix_quadraticForm_nonneg`, and
  `gaussianFisherMatrix_posSemidef`.
* `InformationTheory.hasDerivAt_toReal_klDiv_multivariateGaussian_of_posDef` and
  `InformationTheory.hasDerivAt_toReal_klDiv_multivariateGaussian_self`: first derivative along a
  smooth curve of multivariate Gaussians, vanishing at the reference distribution.
* `InformationTheory.hasDerivAt_deriv_toReal_klDiv_multivariateGaussian_self`: second derivative
  along a curve at the reference distribution equals the Gaussian Fisher quadratic form.
* `InformationTheory.hasFDerivAt_toReal_klDiv_multivariateGaussian_self`: vanishing of the first
  Fréchet derivative at the base parameter over an arbitrary real normed space.
* `InformationTheory.hasDerivAt_partial_toReal_klDiv_multivariateGaussian_self` and
  `InformationTheory.hasDerivAt_deriv_toReal_klDiv_multivariateGaussian_dir`: mixed second partial
  derivatives and second directional derivatives at the base parameter recover the entries and
  quadratic form of `gaussianFisherMatrix`.

## References

* Shourya Bose, Yu Zhang, *Load Restoration in Islanded Microgrids: Formulation and Solution
  Strategies*, arXiv:2111.02054 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix RealInnerProductSpace

namespace InformationTheory

section Reparameterization

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Gaussian reparameterization identity**: integrating a function against the multivariate
Gaussian `𝒩(μ, L Lᵀ)` equals integrating `ε ↦ f (L ε + μ)` against the standard multivariate
Gaussian `𝒩(0, I)`. -/
theorem integral_multivariateGaussian_cholesky (μ : EuclideanSpace ℝ ι) (L : Matrix ι ι ℝ)
    (f : EuclideanSpace ℝ ι → E)
    (hf : AEStronglyMeasurable f (multivariateGaussian μ (L * Lᵀ))) :
    ∫ a, f a ∂(multivariateGaussian μ (L * Lᵀ)) =
      ∫ ε, f (L.toEuclideanLin ε + μ) ∂(multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
  have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ)).map
      (fun ε ↦ L.toEuclideanLin ε + μ) = multivariateGaussian μ (L * Lᵀ) := by
    simpa [Matrix.mul_one] using
      TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ ι)
        (Matrix.PosSemidef.one (n := ι) (R := ℝ)) L μ
  have hmeas : AEMeasurable (fun ε : EuclideanSpace ℝ ι ↦ L.toEuclideanLin ε + μ)
      (multivariateGaussian 0 (1 : Matrix ι ι ℝ)) := by
    have hcont : Continuous (fun ε : EuclideanSpace ℝ ι ↦ L.toEuclideanLin ε + μ) :=
      (L.toEuclideanLin.continuous_of_finiteDimensional).add continuous_const
    exact hcont.measurable.aemeasurable
  rw [← hmap] at hf ⊢
  exact MeasureTheory.integral_map hmeas hf

end Reparameterization

section FisherMatrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- The **Gaussian Fisher information matrix** at covariance `S` with mean derivatives `dμ` and
covariance derivatives `dS`:
$$F_{i j} = \langle d\mu_i, S^{-1} d\mu_j \rangle
  + \frac{1}{2}\mathrm{tr}(S^{-1} dS_i S^{-1} dS_j).$$ -/
noncomputable def gaussianFisherMatrix (S : Matrix ι ι ℝ)
    (dμ : κ → EuclideanSpace ℝ ι) (dS : κ → Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    ⟪dμ i, S⁻¹.toEuclideanLin (dμ j)⟫ + (2 : ℝ)⁻¹ * (S⁻¹ * dS i * S⁻¹ * dS j).trace

/-- Definitional expansion of `gaussianFisherMatrix`. -/
theorem gaussianFisherMatrix_def (S : Matrix ι ι ℝ)
    (dμ : κ → EuclideanSpace ℝ ι) (dS : κ → Matrix ι ι ℝ) :
    gaussianFisherMatrix S dμ dS =
      Matrix.of fun i j ↦
        ⟪dμ i, S⁻¹.toEuclideanLin (dμ j)⟫ + (2 : ℝ)⁻¹ * (S⁻¹ * dS i * S⁻¹ * dS j).trace := by
  rfl

/-- Entry formula for `gaussianFisherMatrix`. -/
@[simp]
theorem gaussianFisherMatrix_apply (S : Matrix ι ι ℝ)
    (dμ : κ → EuclideanSpace ℝ ι) (dS : κ → Matrix ι ι ℝ) (i j : κ) :
    gaussianFisherMatrix S dμ dS i j =
      ⟪dμ i, S⁻¹.toEuclideanLin (dμ j)⟫ + (2 : ℝ)⁻¹ * (S⁻¹ * dS i * S⁻¹ * dS j).trace := by
  rfl

private theorem inner_toEuclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫ = ⟪y, A.toEuclideanLin x⟫ := by
  rw [real_inner_comm]
  have h1 : ⟪A.toEuclideanLin y, x⟫ = ∑ i, (A.toEuclideanLin y).ofLp i * x.ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have h2 : ⟪y, A.toEuclideanLin x⟫ = ∑ i, y.ofLp i * (A.toEuclideanLin x).ofLp i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [h1, h2]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := congrFun (congrFun hA.eq i) j
  rw [hij]
  ring

/-- The Gaussian Fisher information matrix is symmetric whenever `S` is symmetric. -/
theorem gaussianFisherMatrix_isSymm {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (dμ : κ → EuclideanSpace ℝ ι) (dS : κ → Matrix ι ι ℝ) :
    (gaussianFisherMatrix S dμ dS).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, gaussianFisherMatrix_apply]
  have hSinv : S⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS.eq]
  rw [inner_toEuclideanLin_symm hSinv (dμ j) (dμ i)]
  congr 2
  calc
    (S⁻¹ * dS j * S⁻¹ * dS i).trace
        = ((S⁻¹ * dS j) * (S⁻¹ * dS i)).trace := by simp [Matrix.mul_assoc]
    _ = ((S⁻¹ * dS i) * (S⁻¹ * dS j)).trace := Matrix.trace_mul_comm _ _
    _ = (S⁻¹ * dS i * S⁻¹ * dS j).trace := by simp [Matrix.mul_assoc]

/-- The Gaussian Fisher information matrix is Hermitian whenever `S` is symmetric. -/
theorem gaussianFisherMatrix_isHermitian {S : Matrix ι ι ℝ} (hS : S.IsSymm)
    (dμ : κ → EuclideanSpace ℝ ι) (dS : κ → Matrix ι ι ℝ) :
    (gaussianFisherMatrix S dμ dS).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (gaussianFisherMatrix_isSymm hS dμ dS).eq

private theorem gaussianFisherMatrix_finset_sum_eq (S : Matrix ι ι ℝ)
    (dμ : κ → EuclideanSpace ℝ ι) (dS : κ → Matrix ι ι ℝ) (s : Finset κ) (w : κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, w i * gaussianFisherMatrix S dμ dS i j * w j =
      ⟪∑ i ∈ s, w i • dμ i, S⁻¹.toEuclideanLin (∑ j ∈ s, w j • dμ j)⟫ +
        (2 : ℝ)⁻¹ * (S⁻¹ * (∑ i ∈ s, w i • dS i) * S⁻¹ * (∑ j ∈ s, w j • dS j)).trace := by
  have h1 : ⟪∑ i ∈ s, w i • dμ i, S⁻¹.toEuclideanLin (∑ j ∈ s, w j • dμ j)⟫ =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * ⟪dμ i, S⁻¹.toEuclideanLin (dμ j)⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have h2 : (S⁻¹ * (∑ i ∈ s, w i • dS i) * S⁻¹ * (∑ j ∈ s, w j • dS j)).trace =
      ∑ i ∈ s, ∑ j ∈ s, w i * w j * (S⁻¹ * dS i * S⁻¹ * dS j).trace := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2]
  simp only [gaussianFisherMatrix_apply, Finset.mul_sum]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Quadratic-form expansion of the Gaussian Fisher information matrix. -/
theorem gaussianFisherMatrix_quadraticForm_eq [Fintype κ] (S : Matrix ι ι ℝ)
    (dμ : κ → EuclideanSpace ℝ ι) (dS : κ → Matrix ι ι ℝ) (w : κ → ℝ) :
    w ⬝ᵥ (gaussianFisherMatrix S dμ dS *ᵥ w) =
      ⟪∑ i, w i • dμ i, S⁻¹.toEuclideanLin (∑ j, w j • dμ j)⟫ +
        (2 : ℝ)⁻¹ * (S⁻¹ * (∑ i, w i • dS i) * S⁻¹ * (∑ j, w j • dS j)).trace := by
  rw [← gaussianFisherMatrix_finset_sum_eq S dμ dS Finset.univ w]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

omit [DecidableEq ι] in
private theorem trace_mul_self_nonneg_of_isSymm {B : Matrix ι ι ℝ} (hB : B.IsSymm) :
    0 ≤ (B * B).trace := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hij : B j i = B i j := congrFun (congrFun hB.eq i) j
  rw [hij]
  exact mul_self_nonneg (B i j)

open scoped MatrixOrder in
private theorem gaussianFisherMatrix_finset_sum_nonneg {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (dμ : κ → EuclideanSpace ℝ ι) {dS : κ → Matrix ι ι ℝ}
    (hdS : ∀ i, (dS i).IsSymm) (s : Finset κ) (w : κ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * gaussianFisherMatrix S dμ dS i j * w j := by
  rw [gaussianFisherMatrix_finset_sum_eq]
  set vμ : EuclideanSpace ℝ ι := ∑ i ∈ s, w i • dμ i
  set vS : Matrix ι ι ℝ := ∑ i ∈ s, w i • dS i
  have hterm1 : 0 ≤ ⟪vμ, S⁻¹.toEuclideanLin vμ⟫ := by
    have hq : 0 ≤ star vμ.ofLp ⬝ᵥ (S⁻¹ *ᵥ vμ.ofLp) :=
      hS.inv.posSemidef.dotProduct_mulVec_nonneg vμ.ofLp
    have heq : ⟪vμ, S⁻¹.toEuclideanLin vμ⟫ = star vμ.ofLp ⬝ᵥ (S⁻¹ *ᵥ vμ.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]
    rw [heq]
    exact hq
  have hvS_symm : vS.IsSymm := by
    ext a b
    simp only [vS, Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : dS i b a = dS i a b := congrFun (congrFun (hdS i).eq a) b
    rw [hij]
  have hvS_herm : vS.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hvS_symm.eq
  have hB_herm : (CFC.sqrt S⁻¹ * vS * CFC.sqrt S⁻¹).IsHermitian :=
    Matrix.isHermitian_sqrt_mul_mul_sqrt S⁻¹ hvS_herm
  have hB_symm : (CFC.sqrt S⁻¹ * vS * CFC.sqrt S⁻¹).IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB_herm.eq
  have htr : (S⁻¹ * vS * S⁻¹ * vS).trace =
      ((CFC.sqrt S⁻¹ * vS * CFC.sqrt S⁻¹) * (CFC.sqrt S⁻¹ * vS * CFC.sqrt S⁻¹)).trace := by
    rw [hS.inv.posSemidef.trace_sqrt_mul_mul_sqrt_mul_self vS]
    calc
      (S⁻¹ * vS * S⁻¹ * vS).trace
          = (S⁻¹ * (vS * S⁻¹ * vS)).trace := by simp [Matrix.mul_assoc]
      _ = (vS * S⁻¹ * vS * S⁻¹).trace := Matrix.trace_mul_comm _ _
  have hterm2 : 0 ≤ (2 : ℝ)⁻¹ * (S⁻¹ * vS * S⁻¹ * vS).trace := by
    rw [htr]
    exact mul_nonneg (by positivity) (trace_mul_self_nonneg_of_isSymm hB_symm)
  exact add_nonneg hterm1 hterm2

/-- The quadratic form of the Gaussian Fisher information matrix is nonnegative when `S` is
positive definite and each covariance derivative `dS i` is symmetric. -/
theorem gaussianFisherMatrix_quadraticForm_nonneg [Fintype κ] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (dμ : κ → EuclideanSpace ℝ ι) {dS : κ → Matrix ι ι ℝ}
    (hdS : ∀ i, (dS i).IsSymm) (w : κ → ℝ) :
    0 ≤ w ⬝ᵥ (gaussianFisherMatrix S dμ dS *ᵥ w) := by
  have h := gaussianFisherMatrix_finset_sum_nonneg hS dμ hdS Finset.univ w
  have heq : w ⬝ᵥ (gaussianFisherMatrix S dμ dS *ᵥ w) =
      ∑ i ∈ Finset.univ, ∑ j ∈ Finset.univ, w i * gaussianFisherMatrix S dμ dS i j * w j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  exact h

/-- The Gaussian Fisher information matrix is positive semidefinite when `S` is positive definite
and each covariance derivative `dS i` is symmetric. -/
theorem gaussianFisherMatrix_posSemidef {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (dμ : κ → EuclideanSpace ℝ ι) {dS : κ → Matrix ι ι ℝ}
    (hdS : ∀ i, (dS i).IsSymm) :
    (gaussianFisherMatrix S dμ dS).PosSemidef := by
  have hS_symm : S.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.isHermitian.eq
  refine ⟨gaussianFisherMatrix_isHermitian hS_symm dμ dS, fun x ↦ ?_⟩
  have h := gaussianFisherMatrix_finset_sum_nonneg hS dμ hdS x.support x
  simpa [Finsupp.sum, star_trivial, mul_assoc] using h

end FisherMatrix

section KLCalculus

open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def traceCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
  ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩

omit [DecidableEq ι] in
private lemma traceCLM_apply (A : Matrix ι ι ℝ) : traceCLM A = A.trace := rfl

private noncomputable def mulLeftTraceCLM (A : Matrix ι ι ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  (traceCLM (ι := ι)).comp (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A)

private lemma mulLeftTraceCLM_apply (A H : Matrix ι ι ℝ) :
    mulLeftTraceCLM A H = (A * H).trace := rfl

private theorem hasDerivAt_log_det_comp {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hSpos : (S t₀).PosDef) (hS : HasDerivAt S S' t₀) :
    HasDerivAt (fun t ↦ Real.log (S t).det) (((S t₀)⁻¹ * S').trace) t₀ := by
  have hdet_pos : 0 < (S t₀).det := hSpos.det_pos
  have hdet_ne : (S t₀).det ≠ 0 := hdet_pos.ne'
  have hdet_unit : IsUnit (S t₀).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hdet : HasDerivAt (fun t ↦ (S t).det) ((S t₀).det * ((S t₀)⁻¹ * S').trace) t₀ := by
    have h := (Matrix.hasFDerivAt_det hdet_unit).comp_hasDerivAt t₀ hS
    refine h.congr_deriv ?_
    rfl
  have hlog := hdet.log hdet_ne
  refine hlog.congr_deriv ?_
  field_simp [hdet_ne]

private theorem hasDerivAt_matrix_inv {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hSpos : (S t₀).PosDef) (hS : HasDerivAt S S' t₀) :
    HasDerivAt (fun t ↦ (S t)⁻¹) (-(S t₀)⁻¹ * S' * (S t₀)⁻¹) t₀ := by
  have hunit : IsUnit (S t₀) :=
    (Matrix.isUnit_iff_isUnit_det (S t₀)).mpr (isUnit_iff_ne_zero.mpr hSpos.det_pos.ne')
  let u : (Matrix ι ι ℝ)ˣ := hunit.unit
  have hu : (u : Matrix ι ι ℝ) = S t₀ := IsUnit.unit_spec hunit
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t₀ hS hu
  have hfun : Ring.inverse ∘ S = fun t : ℝ ↦ (S t)⁻¹ := by
    ext t a b
    exact congrFun (congrFun (Matrix.nonsing_inv_eq_ringInverse (S t)).symm a) b
  rw [hfun] at hi
  refine hi.congr_deriv ?_
  simp [Matrix.nonsing_inv_eq_ringInverse, hu, neg_mul, Matrix.mul_assoc]

private theorem hasDerivAt_quadratic_sub {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    (μ₀ : EuclideanSpace ℝ ι) {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι} {t₀ : ℝ}
    (hμ : HasDerivAt μ μ' t₀) :
    HasDerivAt (fun t ↦ ⟪μ₀ - μ t, S₀⁻¹.toEuclideanLin (μ₀ - μ t)⟫)
      (-2 * ⟪μ', S₀⁻¹.toEuclideanLin (μ₀ - μ t₀)⟫) t₀ := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    S₀⁻¹.toEuclideanLin.toContinuousLinearMap
  have hsub : HasDerivAt (fun t ↦ μ₀ - μ t) (-μ') t₀ := hμ.const_sub μ₀
  have hT : HasDerivAt (fun t ↦ T (μ₀ - μ t)) (T (-μ')) t₀ :=
    T.hasFDerivAt.comp_hasDerivAt t₀ hsub
  have hinner := hsub.inner ℝ hT
  have hS₀_symm : S₀.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS₀.isHermitian.eq
  have hS₀inv_symm : S₀⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hS₀_symm.eq]
  refine hinner.congr_deriv ?_
  have hTeq : ∀ v, T v = S₀⁻¹.toEuclideanLin v := fun _ ↦ rfl
  simp only [hTeq, map_neg, inner_neg_right, inner_neg_left]
  rw [inner_toEuclideanLin_symm hS₀inv_symm (μ₀ - μ t₀) μ']
  ring

private theorem hasDerivAt_klExpr {μ₀ : EuclideanSpace ℝ ι} {S₀ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosDef) {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι}
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hSt₀ : (S t₀).PosDef) (hμ : HasDerivAt μ μ' t₀) (hS : HasDerivAt S S' t₀) :
    HasDerivAt
      (fun t ↦ 2⁻¹ * (Real.log S₀.det - Real.log (S t).det - (Fintype.card ι : ℝ) +
        (S₀⁻¹ * S t).trace + ⟪μ₀ - μ t, S₀⁻¹.toEuclideanLin (μ₀ - μ t)⟫))
      (2⁻¹ * ((S₀⁻¹ * S').trace - ((S t₀)⁻¹ * S').trace -
        2 * ⟪μ', S₀⁻¹.toEuclideanLin (μ₀ - μ t₀)⟫)) t₀ := by
  have h1 : HasDerivAt (fun t ↦ Real.log S₀.det - Real.log (S t).det)
      (-((S t₀)⁻¹ * S').trace) t₀ :=
    (hasDerivAt_log_det_comp hSt₀ hS).const_sub (Real.log S₀.det)
  have h2 : HasDerivAt (fun t ↦ Real.log S₀.det - Real.log (S t).det - (Fintype.card ι : ℝ))
      (-((S t₀)⁻¹ * S').trace) t₀ :=
    h1.sub_const (Fintype.card ι : ℝ)
  have h3 : HasDerivAt (fun t ↦ (S₀⁻¹ * S t).trace) ((S₀⁻¹ * S').trace) t₀ :=
    (mulLeftTraceCLM S₀⁻¹).hasFDerivAt.comp_hasDerivAt t₀ hS
  have h4 := hasDerivAt_quadratic_sub hS₀ μ₀ hμ
  have hsum := ((h2.add h3).add h4).const_mul (2 : ℝ)⁻¹
  refine hsum.congr_deriv ?_
  ring

/-- **First derivative of multivariate Gaussian KL divergence along a curve.**
If `S₀` is positive definite and `S t` is positive definite in a neighborhood of `t₀`, then
`t ↦ D_KL(𝒩(μ t, S t) ‖ 𝒩(μ₀, S₀))` is differentiable at `t₀` with derivative
`2⁻¹ * (tr(S₀⁻¹ S') - tr((S t₀)⁻¹ S') - 2 ⟪μ', S₀⁻¹ (μ₀ - μ t₀)⟫)`. -/
theorem hasDerivAt_toReal_klDiv_multivariateGaussian_of_posDef
    (μ₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι}
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hS_ev : ∀ᶠ t in 𝓝 t₀, (S t).PosDef)
    (hμ : HasDerivAt μ μ' t₀) (hS : HasDerivAt S S' t₀) :
    HasDerivAt
      (fun t ↦ (klDiv (multivariateGaussian (μ t) (S t))
        (multivariateGaussian μ₀ S₀)).toReal)
      (2⁻¹ * ((S₀⁻¹ * S').trace - ((S t₀)⁻¹ * S').trace -
        2 * ⟪μ', S₀⁻¹.toEuclideanLin (μ₀ - μ t₀)⟫)) t₀ := by
  have hSt₀ : (S t₀).PosDef := hS_ev.self_of_nhds
  have hbase := hasDerivAt_klExpr (μ₀ := μ₀) hS₀ hSt₀ hμ hS
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [hS_ev] with t ht
  rw [toReal_klDiv_multivariateGaussian (μ t) μ₀ ht hS₀,
    Real.log_div hS₀.det_pos.ne' ht.det_pos.ne']

/-- **Vanishing of the first derivative at the reference Gaussian.**
When `μ t₀ = μ₀` and `S t₀ = S₀`, the first derivative of `t ↦ D_KL(𝒩(μ t, S t) ‖ 𝒩(μ₀, S₀))`
at `t₀` is `0`. -/
theorem hasDerivAt_toReal_klDiv_multivariateGaussian_self
    {μ₀ : EuclideanSpace ℝ ι} {S₀ : Matrix ι ι ℝ}
    {μ : ℝ → EuclideanSpace ℝ ι} {μ' : EuclideanSpace ℝ ι}
    {S : ℝ → Matrix ι ι ℝ} {S' : Matrix ι ι ℝ} {t₀ : ℝ}
    (hμ₀ : μ t₀ = μ₀) (hS₀_eq : S t₀ = S₀)
    (hS_ev : ∀ᶠ t in 𝓝 t₀, (S t).PosDef)
    (hμ : HasDerivAt μ μ' t₀) (hS : HasDerivAt S S' t₀) :
    HasDerivAt
      (fun t ↦ (klDiv (multivariateGaussian (μ t) (S t))
        (multivariateGaussian μ₀ S₀)).toReal) 0 t₀ := by
  have hS₀ : S₀.PosDef := hS₀_eq ▸ hS_ev.self_of_nhds
  have h := hasDerivAt_toReal_klDiv_multivariateGaussian_of_posDef μ₀ hS₀ hS_ev hμ hS
  refine h.congr_deriv ?_
  simp [hμ₀, hS₀_eq]

/-- Differentiating the explicit first-derivative expression of Gaussian KL divergence along an
outer curve `(μ, S)` coupled with direction fields `(pμ, pS)` at a reference point `(μ₀, S₀)`. -/
private theorem hasDerivAt_firstDerivExpr_self
    {μ₀ : EuclideanSpace ℝ ι} {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef)
    {μ : ℝ → EuclideanSpace ℝ ι} {vμ : EuclideanSpace ℝ ι}
    {S : ℝ → Matrix ι ι ℝ} {vS : Matrix ι ι ℝ}
    {pμ : ℝ → EuclideanSpace ℝ ι} {pS : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hμ₀ : μ t₀ = μ₀) (hS₀_eq : S t₀ = S₀)
    (hμ : HasDerivAt μ vμ t₀) (hS : HasDerivAt S vS t₀)
    (hpμ : DifferentiableAt ℝ pμ t₀) (hpS : DifferentiableAt ℝ pS t₀) :
    HasDerivAt
      (fun t ↦ 2⁻¹ * ((S₀⁻¹ * pS t).trace - ((S t)⁻¹ * pS t).trace -
        2 * ⟪pμ t, S₀⁻¹.toEuclideanLin (μ₀ - μ t)⟫))
      (⟪pμ t₀, S₀⁻¹.toEuclideanLin vμ⟫ +
        (2 : ℝ)⁻¹ * (S₀⁻¹ * pS t₀ * S₀⁻¹ * vS).trace) t₀ := by
  have hSt₀ : (S t₀).PosDef := hS₀_eq ▸ hS₀
  have hpμ' : HasDerivAt pμ (deriv pμ t₀) t₀ := hpμ.hasDerivAt
  have hpS' : HasDerivAt pS (deriv pS t₀) t₀ := hpS.hasDerivAt
  have hinv : HasDerivAt (fun t ↦ (S t)⁻¹) (-(S t₀)⁻¹ * vS * (S t₀)⁻¹) t₀ :=
    hasDerivAt_matrix_inv hSt₀ hS
  have hmul : HasDerivAt (fun t ↦ (S t)⁻¹ * pS t)
      ((-(S t₀)⁻¹ * vS * (S t₀)⁻¹) * pS t₀ + (S t₀)⁻¹ * deriv pS t₀) t₀ :=
    hinv.mul hpS'
  have htr1 : HasDerivAt (fun t ↦ (S₀⁻¹ * pS t).trace) ((S₀⁻¹ * deriv pS t₀).trace) t₀ :=
    (mulLeftTraceCLM S₀⁻¹).hasFDerivAt.comp_hasDerivAt t₀ hpS'
  have htr2 : HasDerivAt (fun t ↦ ((S t)⁻¹ * pS t).trace)
      (((-(S t₀)⁻¹ * vS * (S t₀)⁻¹) * pS t₀ + (S t₀)⁻¹ * deriv pS t₀).trace) t₀ :=
    (traceCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt t₀ hmul
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    S₀⁻¹.toEuclideanLin.toContinuousLinearMap
  have hsub : HasDerivAt (fun t ↦ T (μ₀ - μ t)) (T (-vμ)) t₀ :=
    T.hasFDerivAt.comp_hasDerivAt t₀ (hμ.const_sub μ₀)
  have hinner : HasDerivAt (fun t ↦ ⟪pμ t, S₀⁻¹.toEuclideanLin (μ₀ - μ t)⟫)
      (⟪pμ t₀, T (-vμ)⟫ + ⟪deriv pμ t₀, T (μ₀ - μ t₀)⟫) t₀ :=
    hpμ'.inner ℝ hsub
  have hall := ((htr1.sub htr2).sub (hinner.const_mul 2)).const_mul (2 : ℝ)⁻¹
  refine hall.congr_deriv ?_
  have hTeq : ∀ x, T x = S₀⁻¹.toEuclideanLin x := fun _ ↦ rfl
  simp only [hTeq, hμ₀, hS₀_eq, sub_self, map_zero, inner_zero_right, add_zero, map_neg,
    inner_neg_right, Matrix.trace_add, neg_mul, Matrix.trace_neg]
  have hcycle : (S₀⁻¹ * vS * S₀⁻¹ * pS t₀).trace = (S₀⁻¹ * pS t₀ * S₀⁻¹ * vS).trace := by
    calc
      (S₀⁻¹ * vS * S₀⁻¹ * pS t₀).trace
          = ((S₀⁻¹ * vS) * (S₀⁻¹ * pS t₀)).trace := by simp [Matrix.mul_assoc]
      _ = ((S₀⁻¹ * pS t₀) * (S₀⁻¹ * vS)).trace := Matrix.trace_mul_comm _ _
      _ = (S₀⁻¹ * pS t₀ * S₀⁻¹ * vS).trace := by simp [Matrix.mul_assoc]
  rw [hcycle]
  ring

/-- **Second derivative of multivariate Gaussian KL divergence along a curve.**
At a point `t₀` where `μ t₀ = μ₀` and `S t₀ = S₀`, the second derivative of
`t ↦ D_KL(𝒩(μ t, S t) ‖ 𝒩(μ₀, S₀))` equals the Gaussian Fisher quadratic form
`⟪μ' t₀, S₀⁻¹ (μ' t₀)⟫ + 2⁻¹ * tr(S₀⁻¹ (S' t₀) S₀⁻¹ (S' t₀))`. -/
theorem hasDerivAt_deriv_toReal_klDiv_multivariateGaussian_self
    {μ₀ : EuclideanSpace ℝ ι} {S₀ : Matrix ι ι ℝ}
    {μ μ' : ℝ → EuclideanSpace ℝ ι} {S S' : ℝ → Matrix ι ι ℝ} {t₀ : ℝ}
    (hμ₀ : μ t₀ = μ₀) (hS₀_eq : S t₀ = S₀)
    (hS_ev : ∀ᶠ t in 𝓝 t₀, (S t).PosDef)
    (hμ : ∀ᶠ t in 𝓝 t₀, HasDerivAt μ (μ' t) t)
    (hS : ∀ᶠ t in 𝓝 t₀, HasDerivAt S (S' t) t)
    (hμ'' : DifferentiableAt ℝ μ' t₀) (hS'' : DifferentiableAt ℝ S' t₀) :
    HasDerivAt
      (fun t ↦ deriv (fun s ↦ (klDiv (multivariateGaussian (μ s) (S s))
        (multivariateGaussian μ₀ S₀)).toReal) t)
      (⟪μ' t₀, S₀⁻¹.toEuclideanLin (μ' t₀)⟫ +
        (2 : ℝ)⁻¹ * (S₀⁻¹ * S' t₀ * S₀⁻¹ * S' t₀).trace) t₀ := by
  have hS₀ : S₀.PosDef := hS₀_eq ▸ hS_ev.self_of_nhds
  have hbase := hasDerivAt_firstDerivExpr_self hS₀ hμ₀ hS₀_eq
    hμ.self_of_nhds hS.self_of_nhds hμ'' hS''
  refine hbase.congr_of_eventuallyEq ?_
  have hS_nhds : ∀ᶠ t in 𝓝 t₀, ∀ᶠ s in 𝓝 t, (S s).PosDef := hS_ev.eventually_nhds
  filter_upwards [hS_nhds, hμ, hS] with t ht_ev hμt hSt
  exact (hasDerivAt_toReal_klDiv_multivariateGaussian_of_posDef μ₀ hS₀ ht_ev hμt hSt).deriv

/-- **Vanishing of the first Fréchet derivative at the base parameter.**
For a parameterized family `(μ, S)` over any real normed space `E` differentiable at `θ₀` with
`S θ` positive definite near `θ₀`, the map `θ ↦ D_KL(𝒩(μ θ, S θ) ‖ 𝒩(μ θ₀, S θ₀))` has Fréchet
derivative `0` at `θ₀`. -/
theorem hasFDerivAt_toReal_klDiv_multivariateGaussian_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : E → EuclideanSpace ℝ ι} {dμ : E →L[ℝ] EuclideanSpace ℝ ι}
    {S : E → Matrix ι ι ℝ} {dS : E →L[ℝ] Matrix ι ι ℝ} {θ₀ : E}
    (hS_ev : ∀ᶠ θ in 𝓝 θ₀, (S θ).PosDef)
    (hμ : HasFDerivAt μ dμ θ₀) (hS : HasFDerivAt S dS θ₀) :
    HasFDerivAt
      (fun θ ↦ (klDiv (multivariateGaussian (μ θ) (S θ))
        (multivariateGaussian (μ θ₀) (S θ₀))).toReal)
      (0 : E →L[ℝ] ℝ) θ₀ := by
  have hS₀ : (S θ₀).PosDef := hS_ev.self_of_nhds
  have hdet_ne : (S θ₀).det ≠ 0 := hS₀.det_pos.ne'
  have hdet_unit : IsUnit (S θ₀).det := isUnit_iff_ne_zero.mpr hdet_ne
  have hdet : HasFDerivAt (fun θ ↦ (S θ).det)
      (((S θ₀).det • mulLeftTraceCLM (S θ₀)⁻¹).comp dS) θ₀ := by
    have h := (Matrix.hasFDerivAt_det hdet_unit).comp θ₀ hS
    refine h.congr_fderiv ?_
    ext v
    rfl
  have hlog : HasFDerivAt (fun θ ↦ Real.log (S θ).det)
      ((mulLeftTraceCLM (S θ₀)⁻¹).comp dS) θ₀ := by
    have h := hdet.log hdet_ne
    refine h.congr_fderiv ?_
    ext v
    simp [mulLeftTraceCLM_apply]
    field_simp [hdet_ne]
  have h1 : HasFDerivAt (fun θ ↦ Real.log (S θ₀).det - Real.log (S θ).det - (Fintype.card ι : ℝ))
      (-((mulLeftTraceCLM (S θ₀)⁻¹).comp dS)) θ₀ := by
    have h1a := (hasFDerivAt_const (Real.log (S θ₀).det) θ₀).sub hlog
    have h1b := h1a.sub (hasFDerivAt_const (Fintype.card ι : ℝ) θ₀)
    refine h1b.congr_fderiv ?_
    ext v
    simp
  have h2 : HasFDerivAt (fun θ ↦ ((S θ₀)⁻¹ * S θ).trace)
      ((mulLeftTraceCLM (S θ₀)⁻¹).comp dS) θ₀ :=
    (mulLeftTraceCLM (S θ₀)⁻¹).hasFDerivAt.comp θ₀ hS
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (S θ₀)⁻¹.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun θ ↦ μ θ₀ - μ θ) (-dμ) θ₀ := by
    have h := (hasFDerivAt_const (μ θ₀) θ₀).sub hμ
    refine h.congr_fderiv ?_
    ext v
    simp
  have hT : HasFDerivAt (fun θ ↦ T (μ θ₀ - μ θ)) (T.comp (-dμ)) θ₀ :=
    T.hasFDerivAt.comp θ₀ hsub
  have hquad : HasFDerivAt (fun θ ↦ ⟪μ θ₀ - μ θ, (S θ₀)⁻¹.toEuclideanLin (μ θ₀ - μ θ)⟫)
      (0 : E →L[ℝ] ℝ) θ₀ := by
    have h := hsub.inner ℝ hT
    refine h.congr_fderiv ?_
    ext v
    simp [T]
  have hall := ((h1.add h2).add hquad).const_mul (2 : ℝ)⁻¹
  have hzero : HasFDerivAt
      (fun θ ↦ 2⁻¹ * (Real.log (S θ₀).det - Real.log (S θ).det - (Fintype.card ι : ℝ) +
        ((S θ₀)⁻¹ * S θ).trace + ⟪μ θ₀ - μ θ, (S θ₀)⁻¹.toEuclideanLin (μ θ₀ - μ θ)⟫))
      (0 : E →L[ℝ] ℝ) θ₀ := by
    refine hall.congr_fderiv ?_
    ext v
    simp
  refine hzero.congr_of_eventuallyEq ?_
  filter_upwards [hS_ev] with θ hθ
  rw [toReal_klDiv_multivariateGaussian (μ θ) (μ θ₀) hθ hS₀,
    Real.log_div hS₀.det_pos.ne' hθ.det_pos.ne']

/-- **Mixed second partial derivatives recover the Gaussian Fisher information matrix.**
For a parameter `θ : κ → ℝ`, the `(i, j)` mixed second partial derivative of
`θ ↦ D_KL(𝒩(μ θ, S θ) ‖ 𝒩(μ θ₀, S θ₀))` at `θ₀` equals `gaussianFisherMatrix (S θ₀) dμ dS i j`. -/
theorem hasDerivAt_partial_toReal_klDiv_multivariateGaussian_self
    {κ : Type*} [DecidableEq κ]
    {μ : (κ → ℝ) → EuclideanSpace ℝ ι} {S : (κ → ℝ) → Matrix ι ι ℝ} {θ₀ : κ → ℝ}
    {dμ : κ → EuclideanSpace ℝ ι} {dS : κ → Matrix ι ι ℝ}
    {pμ : ℝ → EuclideanSpace ℝ ι} {pS : ℝ → Matrix ι ι ℝ} {i j : κ}
    (hS_ev : ∀ᶠ θ in 𝓝 θ₀, (S θ).PosDef)
    (hμ_i : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ μ (θ₀ + s • Pi.single j 1 + t • Pi.single i 1)) (pμ s) 0)
    (hS_i : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ S (θ₀ + s • Pi.single j 1 + t • Pi.single i 1)) (pS s) 0)
    (hpμ0 : pμ 0 = dμ i) (hpS0 : pS 0 = dS i)
    (hpμ_diff : DifferentiableAt ℝ pμ 0) (hpS_diff : DifferentiableAt ℝ pS 0)
    (hμ_j : HasDerivAt (fun s : ℝ ↦ μ (θ₀ + s • Pi.single j 1)) (dμ j) 0)
    (hS_j : HasDerivAt (fun s : ℝ ↦ S (θ₀ + s • Pi.single j 1)) (dS j) 0) :
    HasDerivAt
      (fun s : ℝ ↦ deriv (fun t : ℝ ↦
        (klDiv (multivariateGaussian
          (μ (θ₀ + s • Pi.single j 1 + t • Pi.single i 1))
          (S (θ₀ + s • Pi.single j 1 + t • Pi.single i 1)))
          (multivariateGaussian (μ θ₀) (S θ₀))).toReal) 0)
      (gaussianFisherMatrix (S θ₀) dμ dS i j) 0 := by
  have hS₀ : (S θ₀).PosDef := hS_ev.self_of_nhds
  have hbase := hasDerivAt_firstDerivExpr_self (μ₀ := μ θ₀) (S₀ := S θ₀) hS₀
    (μ := fun s : ℝ ↦ μ (θ₀ + s • Pi.single j 1)) (S := fun s : ℝ ↦ S (θ₀ + s • Pi.single j 1))
    (pμ := pμ) (pS := pS) (by simp) (by simp) hμ_j hS_j hpμ_diff hpS_diff
  rw [hpμ0, hpS0] at hbase
  have hbase' : HasDerivAt
      (fun s : ℝ ↦ 2⁻¹ * (((S θ₀)⁻¹ * pS s).trace - ((S (θ₀ + s • Pi.single j 1))⁻¹ * pS s).trace -
        2 * ⟪pμ s, (S θ₀)⁻¹.toEuclideanLin (μ θ₀ - μ (θ₀ + s • Pi.single j 1))⟫))
      (gaussianFisherMatrix (S θ₀) dμ dS i j) 0 := by
    simpa [gaussianFisherMatrix_apply] using hbase
  refine hbase'.congr_of_eventuallyEq ?_
  have hcont_j : ContinuousAt (fun s : ℝ ↦ θ₀ + s • Pi.single j (1 : ℝ)) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hS_s_nhds : ∀ᶠ s in 𝓝 (0 : ℝ),
      ∀ᶠ t in 𝓝 (0 : ℝ), (S (θ₀ + s • Pi.single j 1 + t • Pi.single i 1)).PosDef := by
    have hnhds : ∀ᶠ θ in 𝓝 θ₀, ∀ᶠ θ' in 𝓝 θ, (S θ').PosDef := hS_ev.eventually_nhds
    have hs : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ θ' in 𝓝 (θ₀ + s • Pi.single j (1 : ℝ)), (S θ').PosDef := by
      have h0 : θ₀ + (0 : ℝ) • Pi.single j (1 : ℝ) = θ₀ := by simp
      exact hcont_j.eventually (h0.symm ▸ hnhds)
    filter_upwards [hs] with s hs_ev
    have hcont_i : ContinuousAt
        (fun t : ℝ ↦ θ₀ + s • Pi.single j (1 : ℝ) + t • Pi.single i (1 : ℝ)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have h0' : θ₀ + s • Pi.single j (1 : ℝ) + (0 : ℝ) • Pi.single i (1 : ℝ) =
        θ₀ + s • Pi.single j (1 : ℝ) := by simp
    exact hcont_i.eventually (h0'.symm ▸ hs_ev)
  filter_upwards [hS_s_nhds, hμ_i, hS_i] with s hs_ev hμs hSs
  have hderiv :=
    hasDerivAt_toReal_klDiv_multivariateGaussian_of_posDef (μ θ₀) hS₀ hs_ev hμs hSs
  simpa using hderiv.deriv

/-- **Second directional derivative recovers the Gaussian Fisher quadratic form.**
Along any direction `w : κ → ℝ`, the second derivative of
`t ↦ D_KL(𝒩(μ (θ₀ + t • w), S (θ₀ + t • w)) ‖ 𝒩(μ θ₀, S θ₀))` at `0` equals
`w ⬝ᵥ (gaussianFisherMatrix (S θ₀) dμ dS *ᵥ w)`. -/
theorem hasDerivAt_deriv_toReal_klDiv_multivariateGaussian_dir
    {κ : Type*} [Fintype κ]
    {μ : (κ → ℝ) → EuclideanSpace ℝ ι} {S : (κ → ℝ) → Matrix ι ι ℝ} {θ₀ : κ → ℝ}
    {dμ : κ → EuclideanSpace ℝ ι} {dS : κ → Matrix ι ι ℝ} (w : κ → ℝ)
    {μ' : ℝ → EuclideanSpace ℝ ι} {S' : ℝ → Matrix ι ι ℝ}
    (hS_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (S (θ₀ + t • w)).PosDef)
    (hμ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ μ (θ₀ + s • w)) (μ' t) t)
    (hS : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ S (θ₀ + s • w)) (S' t) t)
    (hμ0 : μ' 0 = ∑ i, w i • dμ i) (hS0 : S' 0 = ∑ i, w i • dS i)
    (hμ'' : DifferentiableAt ℝ μ' 0) (hS'' : DifferentiableAt ℝ S' 0) :
    HasDerivAt
      (fun t : ℝ ↦ deriv (fun s : ℝ ↦
        (klDiv (multivariateGaussian (μ (θ₀ + s • w)) (S (θ₀ + s • w)))
          (multivariateGaussian (μ θ₀) (S θ₀))).toReal) t)
      (w ⬝ᵥ (gaussianFisherMatrix (S θ₀) dμ dS *ᵥ w)) 0 := by
  rw [gaussianFisherMatrix_quadraticForm_eq]
  have h := hasDerivAt_deriv_toReal_klDiv_multivariateGaussian_self (μ₀ := μ θ₀) (S₀ := S θ₀)
    (μ := fun s : ℝ ↦ μ (θ₀ + s • w)) (S := fun s : ℝ ↦ S (θ₀ + s • w))
    (by simp) (by simp) hS_ev hμ hS hμ'' hS''
  simpa [hμ0, hS0] using h

end KLCalculus

end InformationTheory
