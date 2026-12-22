module

public import PaperLib.Analysis.EllipticCriticalSet.Basic
public import PaperLib.Analysis.EllipticCriticalSet.Doubling
public import PaperLib.Analysis.EllipticCriticalSet.HarmonicPinching
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.InteriorLp
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.Caccioppoli.Divergence
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.CurvedBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Line
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Morrey
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import TauCeti.Analysis.PDE.Regularity.FrozenCoefficient
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Adapted Coordinates, Interior Schauder Estimates, and Harmonic Approximation

1. **Matrix square root**: `ellipticSqrt`, `ellipticSqrtCLM`, algebraic/norm/coercivity bounds,
   Lipschitz continuity `norm_ellipticSqrtCLM_sub_le`, and Hölder operator-norm bound
   `norm_toEuclideanCLM_sub_le_of_hasHolderMatrixBound`.
2. **Adapted coordinates**: `adaptedMatrix`, normalization at `0`, uniform ellipticity
   ($\lambda^2$), scaled Hölder bound, and weak-solution pullback
   `isWeakDivFormSolutionOn_adapted`.
3. **Unit-scale regularity and harmonic approximation**: Sobolev bridge
   `exists_w1p_of_isWeakDivFormSolutionOn`, Caccioppoli and $C^{1,\alpha}$ Schauder bounds
   `exists_unit_c1alpha_bound`, and harmonic approximation `exists_harmonic_approx_unit`.
-/

@[expose] public section

section EllipticMatrixSqrt

open Matrix Finset
open scoped MatrixOrder InnerProductSpace

variable {d : ℕ}

/-- Positive semidefinite matrix square root $A^{1/2}$ defined via `CFC.sqrt`. -/
noncomputable def ellipticSqrt (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt A

/-- Definitional equality for `ellipticSqrt`. -/
theorem ellipticSqrt_def (A : Matrix (Fin d) (Fin d) ℝ) :
    ellipticSqrt A = CFC.sqrt A := by rfl

/-- The square root of the identity matrix is the identity matrix. -/
@[simp] theorem ellipticSqrt_one : ellipticSqrt (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  rw [ellipticSqrt_def, CFC.sqrt_one]

/-- Continuous linear map on `EuclideanSpace ℝ (Fin d)` induced by `ellipticSqrt B`. -/
noncomputable def ellipticSqrtCLM (B : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt B)

/-- Definitional equality for `ellipticSqrtCLM`. -/
theorem ellipticSqrtCLM_def (B : Matrix (Fin d) (Fin d) ℝ) :
    ellipticSqrtCLM B = Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt B) := by rfl

/-- Application formula for `ellipticSqrtCLM`. -/
@[simp] theorem ellipticSqrtCLM_apply (B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ellipticSqrtCLM B v = (ellipticSqrt B).toEuclideanLin v := by
  rw [ellipticSqrtCLM_def, Matrix.toEuclideanCLM_apply]

/-- `ellipticSqrtCLM` of the identity matrix is the identity continuous linear map. -/
@[simp] theorem ellipticSqrtCLM_one :
    ellipticSqrtCLM (1 : Matrix (Fin d) (Fin d) ℝ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext v i; simp [ellipticSqrtCLM_def]

private lemma sum_quad_eq_toQuadraticForm' (B : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑ i, ∑ j, B i j * ξ i * ξ j) = B.toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanCLM_eq_toQuadraticForm' (B : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B v⟫_ℝ = B.toQuadraticForm' v := by
  rw [Matrix.toEuclideanCLM_apply, Matrix.toQuadraticForm'_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [Matrix.toLpLin_apply]

private lemma isHermitian_of_isSymm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) :
    B.IsHermitian := by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma posDef_of_isSymm_lower {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    B.PosDef := by
  refine Matrix.PosDef.of_toQuadraticForm' hB fun x hx ↦ ?_
  have hx' : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.2 (by simpa using hx)
  nlinarith only [hlow (WithLp.toLp 2 x), hlam, sq_pos_of_pos hx']

private lemma inner_sum_smul_orthonormal
    (e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (a b : Fin d → ℝ) :
    ⟪∑ i, a i • e i, ∑ j, b j • e j⟫_ℝ = ∑ i, a i * b i := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  have hdiag : ∀ j, ⟪a i • e i, b j • e j⟫_ℝ =
      if i = j then a i * b i else 0 := fun j ↦ by
    rw [inner_smul_left, inner_smul_right]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        e.orthonormal.1 i, one_pow, mul_one]
    · simp only [hij, ite_false, e.orthonormal.2 hij, mul_zero]
  simp_rw [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma toEuclideanCLM_apply_eigenvectorBasis {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (i : Fin d) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i := by
  ext k
  simpa [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply] using
    congrFun (hM.mulVec_eigenvectorBasis i) k

private lemma toEuclideanCLM_apply_eigen_sum {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M v =
      ∑ i, (hM.eigenvalues i * ⟪hM.eigenvectorBasis i, v⟫_ℝ) •
        hM.eigenvectorBasis i := by
  conv_lhs => rw [← hM.eigenvectorBasis.sum_repr' v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, toEuclideanCLM_apply_eigenvectorBasis hM i, smul_smul, mul_comm]

/-- `ellipticSqrt B` is always symmetric (real Hermitian positive semidefinite). -/
theorem ellipticSqrt_isSymm (B : Matrix (Fin d) (Fin d) ℝ) : (ellipticSqrt B).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian.eq

/-- Squaring `ellipticSqrt B` recovers `B` for symmetric lower-elliptic `B`. -/
theorem ellipticSqrt_mul_self {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    ellipticSqrt B * ellipticSqrt B = B :=
  CFC.sqrt_mul_sqrt_self B (posDef_of_isSymm_lower hB hlam hlow).posSemidef.nonneg

/-- `ellipticSqrt B` has nonzero determinant for symmetric lower-elliptic `B`. -/
theorem ellipticSqrt_det_ne_zero {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    (ellipticSqrt B).det ≠ 0 := by
  have hpd := posDef_of_isSymm_lower hB hlam hlow
  rw [show (ellipticSqrt B).det = Real.sqrt B.det by
    simpa [ellipticSqrt_def] using hpd.posSemidef.det_sqrt]
  exact (Real.sqrt_pos.2 hpd.det_pos).ne'

/-- The inverse `(ellipticSqrt B)⁻¹` is symmetric for every matrix `B`. -/
theorem ellipticSqrt_inv_isSymm (B : Matrix (Fin d) (Fin d) ℝ) :
    (ellipticSqrt B)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (ellipticSqrt_isSymm B).eq]

/-- Right inverse identity `ellipticSqrt B * (ellipticSqrt B)⁻¹ = 1`. -/
theorem ellipticSqrt_mul_inv {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    ellipticSqrt B * (ellipticSqrt B)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ellipticSqrt_det_ne_zero hB hlam hlow))

/-- Left inverse identity `(ellipticSqrt B)⁻¹ * ellipticSqrt B = 1`. -/
theorem ellipticSqrt_inv_mul {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    (ellipticSqrt B)⁻¹ * ellipticSqrt B = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ellipticSqrt_det_ne_zero hB hlam hlow))

/-- Operator right-inverse identity for `ellipticSqrtCLM`. -/
theorem ellipticSqrtCLM_comp_inv {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    (ellipticSqrtCLM B).comp
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt B)⁻¹) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ellipticSqrtCLM_def]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
      (ellipticSqrt_det_ne_zero hB hlam hlow) v

/-- Operator left-inverse identity for `ellipticSqrtCLM`. -/
theorem inv_comp_ellipticSqrtCLM {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt B)⁻¹).comp
        (ellipticSqrtCLM B) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :=
  ContinuousLinearMap.ext fun v ↦ by
    have h : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        ((ellipticSqrt B)⁻¹ * ellipticSqrt B) v = v := by
      rw [ellipticSqrt_inv_mul hB hlam hlow, map_one, one_apply_eq_self]
    simpa [ellipticSqrtCLM_def, map_mul, mul_apply_eq_comp] using h

/-- Squared Euclidean norm identity `‖ellipticSqrtCLM B v‖ ^ 2 = B.toQuadraticForm' v`. -/
theorem norm_ellipticSqrtCLM_sq {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖ellipticSqrtCLM B v‖ ^ 2 = B.toQuadraticForm' v := by
  have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin (ellipticSqrt B) 1 v
  rw [ellipticSqrtCLM_apply, ← real_inner_self_eq_norm_sq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, (ellipticSqrt_isSymm B).eq,
    ellipticSqrt_mul_self hB hlam hlow, Matrix.toQuadraticForm'_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h1

/-- Lower norm bound `√lam * ‖v‖ ≤ ‖ellipticSqrtCLM B v‖`. -/
theorem sqrt_mul_norm_le_ellipticSqrtCLM {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt lam * ‖v‖ ≤ ‖ellipticSqrtCLM B v‖ := by
  have hsq : (Real.sqrt lam * ‖v‖) ^ 2 ≤ ‖ellipticSqrtCLM B v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlam.le, norm_ellipticSqrtCLM_sq hB hlam hlow]; exact hlow v
  nlinarith only [hsq, mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg v),
    norm_nonneg (ellipticSqrtCLM B v)]

/-- Upper norm bound `‖ellipticSqrtCLM B v‖ ≤ (√lam)⁻¹ * ‖v‖`. -/
theorem norm_ellipticSqrtCLM_le_inv_sqrt_mul {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ)
    (hupp : ∀ ξ : EuclideanSpace ℝ (Fin d), B.toQuadraticForm' ξ ≤ lam⁻¹ * ‖ξ‖ ^ 2)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖ellipticSqrtCLM B v‖ ≤ (Real.sqrt lam)⁻¹ * ‖v‖ := by
  have hsq : ‖ellipticSqrtCLM B v‖ ^ 2 ≤ ((Real.sqrt lam)⁻¹ * ‖v‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le, norm_ellipticSqrtCLM_sq hB hlam hlow]
    exact hupp v
  nlinarith only [hsq, mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg lam)) (norm_nonneg v),
    norm_nonneg (ellipticSqrtCLM B v)]

/-- Coercivity lower bound `√lam * ‖v‖ ^ 2 ≤ ⟪v, ellipticSqrtCLM B v⟫_ℝ`. -/
theorem sqrt_mul_norm_sq_le_inner_ellipticSqrtCLM {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt lam * ‖v‖ ^ 2 ≤ ⟪v, ellipticSqrtCLM B v⟫_ℝ := by
  have hP_psd : (ellipticSqrt B).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)
  have hP_herm : (ellipticSqrt B).IsHermitian := hP_psd.isHermitian
  let e := hP_herm.eigenvectorBasis
  have hμ_ge : ∀ i, Real.sqrt lam ≤ hP_herm.eigenvalues i := fun i ↦ by
    have he_norm : ‖e i‖ = 1 := e.orthonormal.1 i
    have hsq : hP_herm.eigenvalues i ^ 2 = B.toQuadraticForm' (e i) := by
      have h1 := norm_ellipticSqrtCLM_sq hB hlam hlow (e i)
      rw [ellipticSqrtCLM_def, toEuclideanCLM_apply_eigenvectorBasis hP_herm i, norm_smul,
        Real.norm_eq_abs, he_norm, mul_one, sq_abs] at h1
      exact h1
    exact Real.sqrt_le_iff.2 ⟨hP_psd.eigenvalues_nonneg i,
      by simpa [he_norm, ← hsq] using hlow (e i)⟩
  have hinner : ⟪v, ellipticSqrtCLM B v⟫_ℝ =
      ∑ i, hP_herm.eigenvalues i * ⟪e i, v⟫_ℝ ^ 2 := by
    have h1 := inner_sum_smul_orthonormal e (fun i ↦ ⟪e i, v⟫_ℝ)
      (fun i ↦ hP_herm.eigenvalues i * ⟪e i, v⟫_ℝ)
    rw [e.sum_repr' v, ← toEuclideanCLM_apply_eigen_sum hP_herm v,
      ← ellipticSqrtCLM_def] at h1
    rw [h1]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnorm_sq : ‖v‖ ^ 2 = ∑ i, ⟪e i, v⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (e.sum_sq_norm_inner_right v).symm
  rw [hinner, hnorm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ_ge i) (sq_nonneg _)

/-- Upper norm bound for the inverse square root operator:
`‖toEuclideanCLM (ellipticSqrt B)⁻¹ v‖ ≤ (√lam)⁻¹ * ‖v‖`. -/
theorem norm_toEuclideanCLM_ellipticSqrt_inv_apply_le {B : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt B)⁻¹ v‖ ≤
      (Real.sqrt lam)⁻¹ * ‖v‖ := by
  let w := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt B)⁻¹ v
  have hPw : ellipticSqrtCLM B w = v :=
    DFunLike.congr_fun (ellipticSqrtCLM_comp_inv hB hlam hlow) v
  have hlb := sqrt_mul_norm_le_ellipticSqrtCLM hB hlam hlow w
  rw [hPw] at hlb
  rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hlam)]
  exact hlb

/-- Operator norm bound `‖toEuclideanCLM (ellipticSqrt B)⁻¹‖ ≤ (√lam)⁻¹`. -/
theorem norm_toEuclideanCLM_ellipticSqrt_inv_le {B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hB : B.IsSymm) (hlam : 0 < lam)
    (hlow : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (ellipticSqrt B)⁻¹‖ ≤
      (Real.sqrt lam)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg lam))
    (norm_toEuclideanCLM_ellipticSqrt_inv_apply_le hB hlam hlow)

private lemma opNorm_toEuclideanCLM_le_of_isSymm_eigenvalues {D : Matrix (Fin d) (Fin d) ℝ}
    {C : ℝ} (hD : D.IsSymm) (hC : 0 ≤ C)
    (heig : ∀ i, |(isHermitian_of_isSymm hD).eigenvalues i| ≤ C) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) D‖ ≤ C := by
  let hH := isHermitian_of_isSymm hD; let e := hH.eigenvectorBasis
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) D
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  have hDv : ‖T v‖ ^ 2 = ∑ i, (hH.eigenvalues i * ⟪e i, v⟫_ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, toEuclideanCLM_apply_eigen_sum hH v,
      inner_sum_smul_orthonormal e]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hv : ‖v‖ ^ 2 = ∑ i, ⟪e i, v⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using (e.sum_sq_norm_inner_right v).symm
  have hsq : ‖T v‖ ^ 2 ≤ (C * ‖v‖) ^ 2 := by
    rw [hDv, mul_pow, hv, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, ← sq_abs (hH.eigenvalues i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (heig i) 2) (sq_nonneg _)
  nlinarith only [hsq, mul_nonneg hC (norm_nonneg v), norm_nonneg (T v)]

/-- **Lipschitz continuity of the positive-definite matrix square root**:
for symmetric matrices $A, B$ with lower quadratic bound $\lambda \|\xi\|^2$ ($\lambda > 0$),
$\|A^{1/2} - B^{1/2}\|_{\mathrm{op}} \le (2 \sqrt{\lambda})^{-1} \|A - B\|_{\mathrm{op}}$. -/
theorem norm_ellipticSqrtCLM_sub_le {A B : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (hlam : 0 < lam)
    (hA_low : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hB_low : ∀ ξ : EuclideanSpace ℝ (Fin d), lam * ‖ξ‖ ^ 2 ≤ B.toQuadraticForm' ξ) :
    ‖ellipticSqrtCLM A - ellipticSqrtCLM B‖ ≤
      (2 * Real.sqrt lam)⁻¹ *
        ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A - B)‖ := by
  let P := ellipticSqrt A; let Q := ellipticSqrt B; let D := P - Q
  let toCLM := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  have hD_symm : D.IsSymm := (ellipticSqrt_isSymm A).sub (ellipticSqrt_isSymm B)
  rw [show ellipticSqrtCLM A - ellipticSqrtCLM B = toCLM D by
    rw [ellipticSqrtCLM_def, ellipticSqrtCLM_def, map_sub]]
  have hPDQ : P * D + D * Q = A - B := by
    dsimp only [D]; rw [mul_sub, sub_mul, sub_add_sub_cancel,
      ellipticSqrt_mul_self hA hlam hA_low, ellipticSqrt_mul_self hB hlam hB_low]
  have hsq_pos : 0 < 2 * Real.sqrt lam := mul_pos two_pos (Real.sqrt_pos.mpr hlam)
  refine opNorm_toEuclideanCLM_le_of_isSymm_eigenvalues hD_symm (by positivity) fun i ↦ ?_
  let hH := isHermitian_of_isSymm hD_symm
  let v := hH.eigenvectorBasis i; let μ := hH.eigenvalues i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hDv : toCLM D v = μ • v := toEuclideanCLM_apply_eigenvectorBasis hH i
  have hD_adj : (toCLM D).adjoint = toCLM D := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hD_symm.eq]
  have hinner_eq : ⟪v, toCLM (A - B) v⟫_ℝ =
      μ * (⟪v, ellipticSqrtCLM A v⟫_ℝ + ⟪v, ellipticSqrtCLM B v⟫_ℝ) := by
    rw [← hPDQ, map_add, map_mul, map_mul, add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      inner_add_right, hDv, map_smul, inner_smul_right]
    have h2 : ⟪v, toCLM D (toCLM Q v)⟫_ℝ = μ * ⟪v, ellipticSqrtCLM B v⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hD_adj, hDv, inner_smul_left]
      simp [ellipticSqrtCLM_def, toCLM, Q]
    rw [h2, ← ellipticSqrtCLM_def]; ring
  have hPv_lb : Real.sqrt lam ≤ ⟪v, ellipticSqrtCLM A v⟫_ℝ := by
    simpa [hv_norm] using sqrt_mul_norm_sq_le_inner_ellipticSqrtCLM hA hlam hA_low v
  have hQv_lb : Real.sqrt lam ≤ ⟪v, ellipticSqrtCLM B v⟫_ℝ := by
    simpa [hv_norm] using sqrt_mul_norm_sq_le_inner_ellipticSqrtCLM hB hlam hB_low v
  have hsum_ge : 2 * Real.sqrt lam ≤
      ⟪v, ellipticSqrtCLM A v⟫_ℝ + ⟪v, ellipticSqrtCLM B v⟫_ℝ := by
    linarith only [hPv_lb, hQv_lb]
  have habs_le : |μ| * (⟪v, ellipticSqrtCLM A v⟫_ℝ + ⟪v, ellipticSqrtCLM B v⟫_ℝ) ≤
      ‖toCLM (A - B)‖ := by
    calc |μ| * (⟪v, ellipticSqrtCLM A v⟫_ℝ + ⟪v, ellipticSqrtCLM B v⟫_ℝ)
        = |⟪v, toCLM (A - B) v⟫_ℝ| := by
          rw [hinner_eq, abs_mul, abs_of_nonneg (hsq_pos.le.trans hsum_ge)]
      _ ≤ ‖v‖ * ‖toCLM (A - B) v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖toCLM (A - B)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ = ‖toCLM (A - B)‖ := by rw [hv_norm]; ring
  rw [inv_mul_eq_div, le_div_iff₀' hsq_pos]
  exact (mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg μ)).trans (by linarith only [habs_le])

/-- Entrywise Hölder bound implies Euclidean operator norm Hölder bound with factor `d`:
`‖toEuclideanCLM (A x - A y)‖ ≤ d * M * ‖x - y‖ ^ α`. -/
theorem norm_toEuclideanCLM_sub_le_of_hasHolderMatrixBound {α M : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hM : HasHolderMatrixBound α M A U)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A x - A y)‖ ≤
      (d : ℝ) * M * ‖x - y‖ ^ α := by
  let K : ℝ := M * ‖x - y‖ ^ α
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (A x - A y)
  have hM0 : 0 ≤ M := hM.2.2.1
  have hK : 0 ≤ K := mul_nonneg hM0 (Real.rpow_nonneg (norm_nonneg _) α)
  have hentry : ∀ i j, |(A x - A y) i j| ≤ K := fun i j ↦ by
    simpa [K, dist_eq_norm] using hM.2.2.2 x hx y hy i j
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hsum_v : (∑ j : Fin d, v j ^ 2) = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  have hsq : ‖T v‖ ^ 2 ≤ ((d : ℝ) * K * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hrow (i : Fin d) : ‖T v i‖ ^ 2 ≤ (d : ℝ) * K ^ 2 * ‖v‖ ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, Matrix.toEuclideanCLM_apply_apply]
      have hC : (∑ j : Fin d, (A x - A y) i j ^ 2) ≤ (d : ℝ) * K ^ 2 :=
        (Finset.sum_le_sum (g := fun _ : Fin d ↦ K ^ 2) fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hentry i j) 2).trans_eq (by simp)
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
        (by rw [hsum_v]; exact mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp; ring)
  have hfin : ‖T v‖ ≤ (d : ℝ) * K * ‖v‖ := by
    nlinarith only [hsq, mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hK) (norm_nonneg v),
      norm_nonneg (T v)]
  simpa only [K, mul_assoc] using hfin

end EllipticMatrixSqrt

section AdaptedCoordinates

open Matrix MeasureTheory Metric Set Finset
open scoped ContDiff Gradient InnerProductSpace

variable {d : ℕ}

/-- Adapted-coordinate coefficient matrix field
$\tilde{A}_{z, s}(y) = A(z)^{-1/2} A(z + s A(z)^{1/2} y) A(z)^{-1/2}$. -/
noncomputable def adaptedMatrix
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (ellipticSqrt (A z))⁻¹ * A (z + s • ellipticSqrtCLM (A z) y) * (ellipticSqrt (A z))⁻¹

/-- Definitional equality for `adaptedMatrix`. -/
theorem adaptedMatrix_def
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    adaptedMatrix A z s y =
      (ellipticSqrt (A z))⁻¹ * A (z + s • ellipticSqrtCLM (A z) y) *
        (ellipticSqrt (A z))⁻¹ := by rfl

private lemma isUniformlyEllipticMatrixField_toQuadraticForm' {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hA : IsUniformlyEllipticMatrixField lam A U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (ξ : EuclideanSpace ℝ (Fin d)) :
    lam * ‖ξ‖ ^ 2 ≤ (A x).toQuadraticForm' ξ ∧
      (A x).toQuadraticForm' ξ ≤ lam⁻¹ * ‖ξ‖ ^ 2 := by
  rw [← sum_quad_eq_toQuadraticForm']
  exact (isUniformlyEllipticMatrixField_iff.mp hA).2.2.2 x hx ξ

/-- At the origin, the adapted coefficient matrix equals the identity matrix `1`. -/
theorem adaptedMatrix_zero {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)} (s : ℝ)
    (hA : IsUniformlyEllipticMatrixField lam A U) (hz : z ∈ U) :
    adaptedMatrix A z s 0 = 1 := by
  have hA' := isUniformlyEllipticMatrixField_iff.mp hA
  have hsymm : (A z).IsSymm := hA'.2.2.1 z hz
  have hlow (ξ : EuclideanSpace ℝ (Fin d)) :=
    (isUniformlyEllipticMatrixField_toQuadraticForm' hA hz ξ).1
  rw [adaptedMatrix_def, map_zero, smul_zero, add_zero]
  conv_lhs => arg 1; arg 2; rw [← ellipticSqrt_mul_self hsymm hA'.1 hlow]
  rw [← Matrix.mul_assoc, ellipticSqrt_inv_mul hsymm hA'.1 hlow, one_mul,
    ellipticSqrt_mul_inv hsymm hA'.1 hlow]

/-- Adapted-coordinate pullback preserves uniform ellipticity with constant `lam ^ 2`. -/
theorem isUniformlyEllipticMatrixField_adaptedMatrix {lam s : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    (hA : IsUniformlyEllipticMatrixField lam A U) (hz : z ∈ U)
    (hmaps : MapsTo (fun y ↦ z + s • ellipticSqrtCLM (A z) y) V U) :
    IsUniformlyEllipticMatrixField (lam ^ 2) (adaptedMatrix A z s) V := by
  have hA' := isUniformlyEllipticMatrixField_iff.mp hA
  have hlam : 0 < lam := hA'.1; have hsymm_z : (A z).IsSymm := hA'.2.2.1 z hz
  have hlow_z (ξ : EuclideanSpace ℝ (Fin d)) :=
    (isUniformlyEllipticMatrixField_toQuadraticForm' hA hz ξ).1
  have hupp_z (ξ : EuclideanSpace ℝ (Fin d)) :=
    (isUniformlyEllipticMatrixField_toQuadraticForm' hA hz ξ).2
  let Q := (ellipticSqrt (A z))⁻¹
  have hQ_symm : Q.IsSymm := ellipticSqrt_inv_isSymm (A z)
  have hQh : Qᴴ = Q := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hQ_symm.eq
  rw [isUniformlyEllipticMatrixField_iff]
  refine ⟨sq_pos_of_pos hlam, by nlinarith only [hlam, hA'.2.1], fun y hy ↦ ?_,
    fun y hy ξ ↦ ?_⟩
  · rw [adaptedMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      hQ_symm.eq, (hA'.2.2.1 _ (hmaps hy)).eq, Matrix.mul_assoc]
  · rw [sum_quad_eq_toQuadraticForm', ← inner_toEuclideanCLM_eq_toQuadraticForm',
      adaptedMatrix_def]
    let w := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) Q ξ
    have hquad := Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose Q
      (A (z + s • ellipticSqrtCLM (A z) y)) ξ ξ
    rw [hQh] at hquad; rw [hquad, inner_toEuclideanCLM_eq_toQuadraticForm']
    obtain ⟨hw_lo, hw_hi⟩ := isUniformlyEllipticMatrixField_toQuadraticForm' hA (hmaps hy) w
    have hw_lo_n : Real.sqrt lam * ‖ξ‖ ≤ ‖w‖ := by
      have hPw : ellipticSqrtCLM (A z) w = ξ :=
        DFunLike.congr_fun (ellipticSqrtCLM_comp_inv hsymm_z hlam hlow_z) ξ
      have h := norm_ellipticSqrtCLM_le_inv_sqrt_mul hsymm_z hlam hlow_z hupp_z w
      rw [hPw] at h
      have hm := mul_le_mul_of_nonneg_left h (Real.sqrt_pos.mpr hlam).le
      rwa [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hlam).ne', one_mul] at hm
    have hw_sq_lo : lam * ‖ξ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      simpa [mul_pow, Real.sq_sqrt hlam.le] using
        pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg lam) (norm_nonneg ξ)) hw_lo_n 2
    have hw_sq_hi : ‖w‖ ^ 2 ≤ lam⁻¹ * ‖ξ‖ ^ 2 := by
      simpa [mul_pow, inv_pow, Real.sq_sqrt hlam.le] using pow_le_pow_left₀ (norm_nonneg w)
        (norm_toEuclideanCLM_ellipticSqrt_inv_apply_le hsymm_z hlam hlow_z ξ) 2
    refine ⟨(by ring : lam ^ 2 * ‖ξ‖ ^ 2 = lam * (lam * ‖ξ‖ ^ 2)) ▸
        (mul_le_mul_of_nonneg_left hw_sq_lo hlam.le).trans hw_lo,
      hw_hi.trans ((mul_le_mul_of_nonneg_left hw_sq_hi (inv_nonneg.mpr hlam.le)).trans_eq
        (by rw [← inv_pow]; ring))⟩

/-- Entrywise Hölder bound for the adapted-coordinate matrix `adaptedMatrix A z s`. -/
theorem hasHolderMatrixBound_adaptedMatrix {lam α M s : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} {z : EuclideanSpace ℝ (Fin d)}
    (hA : IsUniformlyEllipticMatrixField lam A U) (hz : z ∈ U)
    (hM : HasHolderMatrixBound α M A U) (hs : 0 < s)
    (hmaps : MapsTo (fun y ↦ z + s • ellipticSqrtCLM (A z) y) V U) :
    HasHolderMatrixBound α ((d : ℝ) * lam⁻¹ * (Real.sqrt lam)⁻¹ ^ α * M * s ^ α)
      (adaptedMatrix A z s) V := by
  have hA' := isUniformlyEllipticMatrixField_iff.mp hA
  have hM' := hasHolderMatrixBound_iff.mp hM
  have hlam : 0 < lam := hA'.1; have hM0 : 0 ≤ M := hM'.2.2.1
  have hsymm_z : (A z).IsSymm := hA'.2.2.1 z hz
  have hlow_z (ξ : EuclideanSpace ℝ (Fin d)) :=
    (isUniformlyEllipticMatrixField_toQuadraticForm' hA hz ξ).1
  have hupp_z (ξ : EuclideanSpace ℝ (Fin d)) :=
    (isUniformlyEllipticMatrixField_toQuadraticForm' hA hz ξ).2
  let Q := (ellipticSqrt (A z))⁻¹; let toCLM := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  have hQh : Qᴴ = Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact (ellipticSqrt_inv_isSymm (A z)).eq
  rw [hasHolderMatrixBound_iff]
  refine ⟨hM'.1, hM'.2.1, by positivity, fun y₁ hy₁ y₂ hy₂ i j ↦ ?_⟩
  let x₁ := z + s • ellipticSqrtCLM (A z) y₁; let x₂ := z + s • ellipticSqrtCLM (A z) y₂
  have hdiff : adaptedMatrix A z s y₁ - adaptedMatrix A z s y₂ = Q * (A x₁ - A x₂) * Q := by
    simp only [adaptedMatrix_def, Q, x₁, x₂, Matrix.mul_sub, Matrix.sub_mul]
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j 1
  have hentry_eq : adaptedMatrix A z s y₁ i j - adaptedMatrix A z s y₂ i j =
      ⟪toCLM Q ei, toCLM (A x₁ - A x₂) (toCLM Q ej)⟫_ℝ := by
    have h1 := Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose Q (A x₁ - A x₂) ei ej
    rw [hQh, ← hdiff] at h1
    rw [← h1, EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul,
      Matrix.toEuclideanCLM_apply_apply]; simp [ej]
  have hQei : ‖toCLM Q ei‖ ≤ (Real.sqrt lam)⁻¹ := by
    simpa [toCLM, ei] using norm_toEuclideanCLM_ellipticSqrt_inv_apply_le hsymm_z hlam hlow_z ei
  have hQej : ‖toCLM Q ej‖ ≤ (Real.sqrt lam)⁻¹ := by
    simpa [toCLM, ej] using norm_toEuclideanCLM_ellipticSqrt_inv_apply_le hsymm_z hlam hlow_z ej
  have hC_op := norm_toEuclideanCLM_sub_le_of_hasHolderMatrixBound hM (hmaps hy₁) (hmaps hy₂)
  have hxdiff : ‖x₁ - x₂‖ ≤ s * (Real.sqrt lam)⁻¹ * dist y₁ y₂ := by
    rw [show x₁ - x₂ = s • ellipticSqrtCLM (A z) (y₁ - y₂) by
        simp only [x₁, x₂, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub],
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_ellipticSqrtCLM_le_inv_sqrt_mul hsymm_z hlam hlow_z hupp_z (y₁ - y₂)) hs.le
  have hrpow : ‖x₁ - x₂‖ ^ α ≤
      s ^ α * (Real.sqrt lam)⁻¹ ^ α * dist y₁ y₂ ^ α :=
    (Real.rpow_le_rpow (norm_nonneg _) hxdiff hM'.1.le).trans_eq (by
      rw [Real.mul_rpow (by positivity) dist_nonneg, Real.mul_rpow hs.le (by positivity)])
  have hinv_sq : (Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹ = lam⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hlam.le]
  calc |adaptedMatrix A z s y₁ i j - adaptedMatrix A z s y₂ i j|
      = |⟪toCLM Q ei, toCLM (A x₁ - A x₂) (toCLM Q ej)⟫_ℝ| := by rw [hentry_eq]
    _ ≤ ‖toCLM Q ei‖ * (‖toCLM (A x₁ - A x₂)‖ * ‖toCLM Q ej‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ ≤ (Real.sqrt lam)⁻¹ * (((d : ℝ) * M * ‖x₁ - x₂‖ ^ α) *
          (Real.sqrt lam)⁻¹) := by gcongr
    _ = (d : ℝ) * ((Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹) *
          M * ‖x₁ - x₂‖ ^ α := by ring
    _ = (d : ℝ) * lam⁻¹ * M * ‖x₁ - x₂‖ ^ α := by rw [hinv_sq]
    _ ≤ (d : ℝ) * lam⁻¹ * M * (s ^ α * (Real.sqrt lam)⁻¹ ^ α * dist y₁ y₂ ^ α) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ = (d : ℝ) * lam⁻¹ * (Real.sqrt lam)⁻¹ ^ α *
          M * s ^ α * dist y₁ y₂ ^ α := by ring

private lemma integral_comp_continuousLinearEquiv
    (e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ y, g (e y)) = |(LinearMap.det (e.toLinearMap))⁻¹| * ∫ x, g x := by
  have hdet : LinearMap.det e.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  let em := e.toHomeomorph.toMeasurableEquiv
  have hmap : Measure.map em volume =
      ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| • volume := by
    simpa [em] using Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume) hdet
  have h1 := integral_map_equiv (μ := volume) em g
  change (∫ y, g y ∂Measure.map em volume) = ∫ x, g (e x) at h1
  rw [← h1, hmap, integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma gradient_comp_add_smul_symmCLM
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {z y : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hf : DifferentiableAt ℝ f (z + s • L y)) (hL : L.adjoint = L) :
    ∇ (fun w ↦ f (z + s • L w)) y = s • L (∇ f (z + s • L y)) := by
  have hcomp : HasFDerivAt (fun w ↦ f (z + s • L w))
      ((fderiv ℝ f (z + s • L y)).comp (s • L)) y :=
    hf.hasFDerivAt.comp y ((L.hasFDerivAt.const_smul s).const_add z)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_gradient_left, hcomp.fderiv, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
    smul_eq_mul, ← inner_gradient_left, ← ContinuousLinearMap.adjoint_inner_left, hL,
    inner_smul_left]
  simp

/-- Pullback of `IsWeakDivFormSolutionOn` into the $A(z)^{1/2}$-adapted coordinates
$y \mapsto z + s A(z)^{1/2} y$ ($s > 0$). -/
theorem isWeakDivFormSolutionOn_adapted {lam s : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U V : Set (EuclideanSpace ℝ (Fin d))}
    {z : EuclideanSpace ℝ (Fin d)}
    (hsol : IsWeakDivFormSolutionOn A u U)
    (hA : IsUniformlyEllipticMatrixField lam A U) (hz : z ∈ U) (hs : 0 < s)
    (hV : IsOpen V) (hmaps : MapsTo (fun y ↦ z + s • ellipticSqrtCLM (A z) y) V U) :
    IsWeakDivFormSolutionOn (adaptedMatrix A z s)
      (fun y ↦ u (z + s • ellipticSqrtCLM (A z) y)) V := by
  have hA' := isUniformlyEllipticMatrixField_iff.mp hA
  have hlam : 0 < lam := hA'.1; have hsymm_z : (A z).IsSymm := hA'.2.2.1 z hz
  have hlow_z (ξ : EuclideanSpace ℝ (Fin d)) :=
    (isUniformlyEllipticMatrixField_toQuadraticForm' hA hz ξ).1
  let P := ellipticSqrt (A z); let Q := P⁻¹
  let toCLM := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  let e := P.toEuclideanCLE (ellipticSqrt_det_ne_zero hsymm_z hlam hlow_z)
  let Φ (y : EuclideanSpace ℝ (Fin d)) := z + s • ellipticSqrtCLM (A z) y
  let Φinv (x : EuclideanSpace ℝ (Fin d)) := s⁻¹ • toCLM Q (x - z)
  have hP_adj : (ellipticSqrtCLM (A z)).adjoint = ellipticSqrtCLM (A z) := by
    rw [ellipticSqrtCLM_def, Matrix.adjoint_toEuclideanCLM,
      Matrix.conjTranspose_eq_transpose_of_trivial, (ellipticSqrt_isSymm (A z)).eq]
  have hQh : Qᴴ = Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact (ellipticSqrt_inv_isSymm (A z)).eq
  have hPQ (w) : ellipticSqrtCLM (A z) (toCLM Q w) = w :=
    DFunLike.congr_fun (ellipticSqrtCLM_comp_inv hsymm_z hlam hlow_z) w
  have hQP (w) : toCLM Q (ellipticSqrtCLM (A z) w) = w :=
    DFunLike.congr_fun (inv_comp_ellipticSqrtCLM hsymm_z hlam hlow_z) w
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    (contDiff_const (c := z)).add ((contDiff_const (c := s)).smul (ellipticSqrtCLM (A z)).contDiff)
  have hΦinv_cd : ContDiff ℝ (⊤ : ℕ∞) Φinv :=
    (contDiff_const (c := s⁻¹)).smul
      ((toCLM Q).contDiff.comp (contDiff_id.sub (contDiff_const (c := z))))
  let hHomeo : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := Φ, invFun := Φinv
      left_inv := fun y ↦ by
        simp only [Φ, Φinv, add_sub_cancel_left, map_smul, hQP, inv_smul_smul₀ hs.ne']
      right_inv := fun x ↦ by
        simp only [Φ, Φinv, map_smul, hPQ, smul_inv_smul₀ hs.ne', add_sub_cancel]
      continuous_toFun := hΦ_cd.continuous, continuous_invFun := hΦinv_cd.continuous }
  rw [isWeakDivFormSolutionOn_iff_matrixBilinearForm] at hsol ⊢
  refine ⟨hV, hsol.2.1.comp (hΦ_cd.of_le (by simp)).contDiffOn hmaps,
    fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := ψ ∘ Φinv
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hψ_cd.comp hΦinv_cd
  have hpre : tsupport φ ⊆ hHomeo '' tsupport ψ :=
    closure_minimal (fun x hx ↦ ⟨Φinv x, subset_tsupport ψ hx, hHomeo.right_inv x⟩)
      (hHomeo.isClosedMap _ (isClosed_tsupport ψ))
  have hφ_tsupp : tsupport φ ⊆ U := hpre.trans ((image_mono hψ_sub).trans hmaps.image_subset)
  let G (x : EuclideanSpace ℝ (Fin d)) :=
    TauCeti.PDE.matrixBilinearForm (A x) (∇ φ x) (∇ u x)
  have hV_eq : (∫ y in V, TauCeti.PDE.matrixBilinearForm (adaptedMatrix A z s y)
      (∇ ψ y) (∇ (fun w ↦ u (Φ w)) y)) = ∫ y, s ^ 2 * G (Φ y) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ tsupport ψ
      · have hdu := (hsol.2.1.contDiffAt
          (hsol.1.mem_nhds (hmaps (hψ_sub hy)))).differentiableAt one_ne_zero
        have hgψ : ∇ ψ y = s • ellipticSqrtCLM (A z) (∇ φ (Φ y)) := by
          conv_lhs => rw [show ψ = fun w ↦ φ (Φ w) from
            funext fun w ↦ (congrArg ψ (hHomeo.left_inv w)).symm]
          exact gradient_comp_add_smul_symmCLM ((hφ_cd.differentiable (by simp)) (Φ y)) hP_adj
        have hbil (M : Matrix (Fin d) (Fin d) ℝ) (η ξ : EuclideanSpace ℝ (Fin d)) :
            TauCeti.PDE.matrixBilinearForm M η ξ = ⟪η, toCLM M ξ⟫_ℝ := by
          rw [TauCeti.PDE.matrixBilinearForm_apply, Matrix.toEuclideanCLM_apply,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp [Matrix.toLpLin_apply]
        dsimp only; rw [hbil, adaptedMatrix_def]
        have hconj := Matrix.inner_toEuclideanCLM_mul_mul_conjTranspose Q (A (Φ y))
          (∇ ψ y) (∇ (fun w ↦ u (Φ w)) y)
        rw [hQh] at hconj
        rw [hconj, gradient_comp_add_smul_symmCLM hdu hP_adj, hgψ, map_smul, map_smul, hQP, hQP,
          map_smul, inner_smul_left, inner_smul_right, ← hbil]
        simp only [RCLike.conj_to_real]; dsimp only [G]; ring
      · have hΦy : Φ y ∉ tsupport φ := fun hm ↦ by
          obtain ⟨w, hw, hw_eq⟩ := hpre hm; exact hy (hHomeo.injective hw_eq ▸ hw)
        simp [G, TauCeti.gradient_of_notMem_tsupport hy, TauCeti.gradient_of_notMem_tsupport hΦy]
    · intro y hyV; simp [TauCeti.gradient_of_notMem_tsupport fun hm ↦ hyV (hψ_sub hm)]
  have hΦ_eq (y) : Φ y = z + e (s • y) := by
    simp only [Φ, e, P, Matrix.toEuclideanCLE_apply, ← Matrix.toEuclideanCLM_apply,
      ellipticSqrtCLM_def, map_smul]
  have hG_U : (∫ x, G x) = ∫ x in U, G x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [G, TauCeti.gradient_of_notMem_tsupport fun hm ↦ hx (hφ_tsupp hm)]).symm
  rw [hV_eq, integral_const_mul]; simp_rw [hΦ_eq]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun w ↦ G (z + e w)) s (hR := hs.le),
    smul_eq_mul, integral_comp_continuousLinearEquiv e (fun w ↦ G (z + w)),
    integral_add_left_eq_self G z, hG_U,
    hsol.2.2 φ hφ_cd (hψ_cs.comp_homeomorph hHomeo.symm) hφ_tsupp]; ring

end AdaptedCoordinates

section UnitScaleRegularityAndApproximation

open MeasureTheory Metric Set TopologicalSpace InnerProductSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions Gradient Laplacian NNReal InnerProductSpace

variable {d : ℕ}

private lemma gradient_add_const_eq (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    ∇ (fun x ↦ f x + c) = ∇ f := by
  funext x
  have hfd : fderiv ℝ (fun y ↦ f y + c) x = fderiv ℝ f x := by simp
  exact ext_inner_right ℝ fun u ↦ by rw [inner_gradient_left, inner_gradient_left, hfd]

private lemma aestronglyMeasurable_matrix_of_continuousOn
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) U) (hVU : V ⊆ U) (hVm : MeasurableSet V) :
    AEStronglyMeasurable A (volume.restrict V) :=
  ContinuousOn.aestronglyMeasurable (β := Fin d → Fin d → ℝ)
    ((continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hA i j).mono hVU) hVm

private lemma mul_add_sqrt_inv {V a b : ℝ} (hV : 0 < V) :
    V * a + Real.sqrt V * b = V * (a + (Real.sqrt V)⁻¹ * b) := by
  have h1 : V * (Real.sqrt V)⁻¹ = Real.sqrt V := by
    calc V * (Real.sqrt V)⁻¹ = Real.sqrt V * Real.sqrt V * (Real.sqrt V)⁻¹ := by
          rw [Real.mul_self_sqrt hV.le]
      _ = Real.sqrt V := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hV).ne' (Real.sqrt V)
  rw [mul_add, ← mul_assoc, h1]

private lemma continuousOn_gradient_of_sol {A : EuclideanSpace ℝ (Fin d) → Matrix _ _ ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hsol : IsWeakDivFormSolutionOn A v (ball 0 10)) :
    ContinuousOn (∇ v) (ball 0 10) :=
  (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
    ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)

/-- Bridge from `IsWeakDivFormSolutionOn` to `TauCeti.W1p` on a compactly contained open subset:
produces a `W^{1,2}(B)` representative with matching value, gradient, and homogeneous energy
orthogonality against test functions `𝓓(B, ℝ)` and all of `W^{1,2}_0(B)`. -/
theorem exists_w1p_of_isWeakDivFormSolutionOn {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} {U K : Set (EuclideanSpace ℝ (Fin d))}
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    (hsol : IsWeakDivFormSolutionOn A v U)
    (hA_ell : IsUniformlyEllipticMatrixField lam A U)
    (hA_cont : ∀ i j, ContinuousOn (fun x ↦ A x i j) U)
    (hK : IsCompact K) (hBK : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ K) (hKU : K ⊆ U) :
    ∃ u : W1p volume B 2,
      W1p.value u =ᵐ[volume.restrict B] v ∧
      W1p.gradient u =ᵐ[volume.restrict B] ∇ v ∧
      (∀ φ : 𝓓(B, ℝ), energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume B 2 φ) = 0) ∧
      (∀ w : W1p0 volume B 2, energyFormH1 A 0 0 u (w : W1p volume B 2) = 0) := by
  have hsol' := isWeakDivFormSolutionOn_iff_matrixBilinearForm.mp hsol
  obtain ⟨u, hu_val, hu_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := B) (p := 2) hsol'.1 hsol'.2.1 hK hBK hKU
  have hBU : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ U := hBK.trans hKU
  have htest (φ : 𝓓(B, ℝ)) :
      energyFormH1 A 0 0 u (W1p.ofTestFunctionₗ volume B 2 φ) = 0 := by
    rw [energyFormH1_zero_zero_eq_setIntegral]
    have hcongr : ∫ x in B, matrixBilinearForm (A x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) x) (W1p.gradient u x) =
        ∫ x in B, matrixBilinearForm (A x) (∇ (⇑φ) x) (∇ v x) :=
      integral_congr_ae <| by
        filter_upwards [hu_grad, gradientTestFunctionLp_apply_ae (mu := volume) 2 φ]
          with x hx hφx
        rw [W1p.gradient_ofTestFunctionₗ, hφx, hx]
    rw [hcongr,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)],
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun hm ↦ hx (hBU (φ.tsupport_subset hm))]]
    exact hsol'.2.2 φ φ.contDiff φ.hasCompactSupport (φ.tsupport_subset.trans hBU)
  have hA_ell_B := hA_ell.uniformlyEllipticOn.mono_set hBU
  have hcoeff : MemLp (fun x ↦ energyIntegrand (A x) 0 0) ⊤ (volume.restrict B) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0) (inv_nonneg.mpr hA_ell_B.pos.le)
      (aestronglyMeasurable_matrix_of_continuousOn hA_cont hBU B.isOpen.measurableSet)
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun x hx η ξ ↦ hA_ell_B.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  have hw1p0 : ∀ w : W1p0 volume B 2, energyFormH1 A 0 0 u (w : W1p volume B 2) = 0 := by
    let L : W1p volume B 2 →L[ℝ] ℝ := energyFormH1L hcoeff u
    have hL : ∀ w, L w = energyFormH1 A 0 0 u w := fun w ↦ by
      simp only [L, energyFormH1L_apply, Pi.zero_def]
    have hsub : (w1p0Submodule volume B 2 : Set (W1p volume B 2)) ⊆ {w | L w = 0} :=
      w1p0Submodule_subset_of_isClosed (isClosed_eq L.continuous continuous_const) fun φ ↦ by
        simpa only [mem_ofPred_eq, hL] using htest φ
    exact fun w ↦ by simpa only [mem_ofPred_eq, hL] using hsub w.property
  exact ⟨u, hu_val, hu_grad, htest, hw1p0⟩

private lemma setIntegral_norm_le_sqrt_measureReal_mul_sqrt {F : Type*}
    [NormedAddCommGroup F] {s : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → F} (hs : volume s ≠ ⊤)
    (hf1 : IntegrableOn (fun x ↦ ‖f x‖) s volume)
    (hf2 : IntegrableOn (fun x ↦ ‖f x‖ ^ 2) s volume) :
    (∫ x in s, ‖f x‖) ≤
      Real.sqrt (volume.real s) * Real.sqrt (∫ x in s, ‖f x‖ ^ 2) := by
  have hI1 : 0 ≤ ∫ x in s, ‖f x‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have hI2 : 0 ≤ ∫ x in s, ‖f x‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hV : 0 ≤ volume.real s := measureReal_nonneg
  have hsq : (∫ x in s, ‖f x‖) ^ 2 ≤ volume.real s * ∫ x in s, ‖f x‖ ^ 2 := by
    by_cases hV0 : volume.real s = 0
    · have hms : volume s = 0 := by
        rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hV0; exact hV0.resolve_right hs
      simp [Measure.restrict_eq_zero.mpr hms]
    · have hVpos : 0 < volume.real s := lt_of_le_of_ne hV (Ne.symm hV0)
      let t := (∫ x in s, ‖f x‖) / volume.real s
      have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ t ^ 2) s volume :=
        integrableOn_const hs
      have hcross := hf1.const_mul (2 * t)
      have hsub : IntegrableOn (fun x ↦ ‖f x‖ ^ 2 - 2 * t * ‖f x‖) s volume :=
        hf2.sub hcross
      have hquad : 0 ≤ ∫ x in s, (‖f x‖ - t) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun x ↦ (‖f x‖ - t) ^ 2) =
          fun x ↦ (‖f x‖ ^ 2 - 2 * t * ‖f x‖) + t ^ 2 := funext fun x ↦ by ring
      rw [hexp, integral_add hsub hconst, integral_sub hf2 hcross,
        integral_const_mul, setIntegral_const, smul_eq_mul] at hquad
      have ht_eq : 2 * t * (∫ x in s, ‖f x‖) - volume.real s * t ^ 2 =
          (∫ x in s, ‖f x‖) ^ 2 / volume.real s := by
        dsimp only [t]; field_simp [hVpos.ne']; ring
      have hdiv : (∫ x in s, ‖f x‖) ^ 2 / volume.real s ≤ ∫ x in s, ‖f x‖ ^ 2 := by
        linarith only [hquad, ht_eq]
      rw [mul_comm]; exact (div_le_iff₀ hVpos).mp hdiv
  have hrhs_sq : (Real.sqrt (volume.real s) * Real.sqrt (∫ x in s, ‖f x‖ ^ 2)) ^ 2 =
      volume.real s * ∫ x in s, ‖f x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hV, Real.sq_sqrt hI2]
  nlinarith only [hsq, hrhs_sq, hI1,
    mul_nonneg (Real.sqrt_nonneg (volume.real s)) (Real.sqrt_nonneg (∫ x in s, ‖f x‖ ^ 2))]

private lemma norm_le_of_holder_and_l2 {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin (n + 1)) → F} {y : EuclideanSpace ℝ (Fin (n + 1))}
    {β L E₀ ε : ℝ} (hβ : 0 < β) (hL : 0 ≤ L) (hE₀ : 0 ≤ E₀) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hf_cont : ContinuousOn f (ball y 1))
    (hhol : ∀ z ∈ ball y 1, ‖f y - f z‖ ≤ L * ‖y - z‖ ^ β)
    (hl2 : ∫ z in ball y 1, ‖f z‖ ^ 2 ≤ (E₀ * ε) ^ 2) :
    ‖f y‖ ≤
      (L + (Real.sqrt (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)))⁻¹ * E₀) *
        ε ^ (2 * β / (((n + 1 : ℕ) : ℝ) + 2 * β)) := by
  let vol1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hvol1_pos : 0 < vol1 :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hfbdd : ∀ z ∈ ball y 1, ‖f z‖ ≤ ‖f y‖ + L := fun z hz ↦ by
    have hlt : ‖y - z‖ ≤ 1 := by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hz).le
    have h1 : ‖f y - f z‖ ≤ L := (hhol z hz).trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hlt hβ.le) hL).trans_eq
        (by rw [Real.one_rpow, mul_one]))
    have htri := norm_sub_norm_le (f z) (f y); rw [norm_sub_rev] at htri
    linarith only [h1, htri]
  have hint_ball : ∀ r : ℝ, r ≤ 1 → IntegrableOn (fun z ↦ ‖f z‖) (ball y r) volume ∧
      IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (ball y r) volume := fun r hr ↦ by
    have hsub := ball_subset_ball (x := y) hr
    refine ⟨IntegrableOn.of_bound measure_ball_lt_top
        ((hf_cont.mono hsub).norm.aestronglyMeasurable measurableSet_ball) (‖f y‖ + L) ?_,
      IntegrableOn.of_bound measure_ball_lt_top
        (((hf_cont.mono hsub).norm.pow 2).aestronglyMeasurable measurableSet_ball)
        ((‖f y‖ + L) ^ 2) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_eq_abs, abs_norm]; exact hfbdd z (hsub hz)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfbdd z (hsub hz)) 2
  have hexp_pos : 0 < 2 * β / (((n + 1 : ℕ) : ℝ) + 2 * β) := by positivity
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · have hzero : (∫ z in ball y 1, ‖f z‖ ^ 2) = 0 :=
      le_antisymm (by simpa using hl2) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ sq_nonneg ‖f z‖) (hint_ball 1 le_rfl).2).mp hzero
    have hfy0 : f y = 0 := Measure.eqOn_open_of_ae_eq
      (hae.mono fun z hz ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
      isOpen_ball hf_cont continuousOn_const (mem_ball_self zero_lt_one)
    rw [hfy0, norm_zero, Real.zero_rpow hexp_pos.ne', mul_zero]
  · let r : ℝ := ε ^ (2 / (((n + 1 : ℕ) : ℝ) + 2 * β))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hε_pos _
    have hr_le1 : r ≤ 1 := Real.rpow_le_one hε0 hε1 (by positivity)
    have hsub : ball y r ⊆ ball y 1 := ball_subset_ball hr_le1
    have hpw : ∀ z ∈ ball y r, ‖f y‖ ≤ L * r ^ β + ‖f z‖ := fun z hz ↦ by
      have hdist : ‖y - z‖ ≤ r := by
        rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hz).le
      have h1 := (hhol z (hsub hz)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hβ.le) hL)
      linarith only [h1, norm_le_norm_sub_add (f y) (f z)]
    have hVr_pos : 0 < volume.real (ball y r) :=
      ENNReal.toReal_pos (measure_ball_pos volume y hr_pos).ne' measure_ball_lt_top.ne
    have hVr_eq : volume.real (ball y r) = vol1 * r ^ (n + 1) := by
      rw [Measure.real, Measure.addHaar_ball (μ := volume) y hr_pos.le, ENNReal.toReal_mul,
        finrank_euclideanSpace_fin, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _), mul_comm]; rfl
    have hadd_r : IntegrableOn (fun z ↦ L * r ^ β + ‖f z‖) (ball y r) volume :=
      (integrableOn_const measure_ball_lt_top.ne).add (hint_ball r hr_le1).1
    have hint_mono := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hadd_r
      measurableSet_ball hpw
    rw [setIntegral_const, smul_eq_mul,
      integral_add (integrableOn_const measure_ball_lt_top.ne) (hint_ball r hr_le1).1,
      setIntegral_const, smul_eq_mul] at hint_mono
    have hl2_r : ∫ z in ball y r, ‖f z‖ ^ 2 ≤ (E₀ * ε) ^ 2 :=
      (setIntegral_mono_set (hint_ball 1 le_rfl).2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset).trans hl2
    have hI1_le : ∫ z in ball y r, ‖f z‖ ≤
        Real.sqrt (volume.real (ball y r)) * (E₀ * ε) :=
      (setIntegral_norm_le_sqrt_measureReal_mul_sqrt measure_ball_lt_top.ne
        (hint_ball r hr_le1).1 (hint_ball r hr_le1).2).trans
        (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hl2_r).trans_eq (Real.sqrt_sq (mul_nonneg hE₀ hε0)))
          (Real.sqrt_nonneg _))
    have hdiv : ‖f y‖ ≤
        L * r ^ β + (Real.sqrt (volume.real (ball y r)))⁻¹ * (E₀ * ε) :=
      le_of_mul_le_mul_left
        (by rw [← mul_add_sqrt_inv hVr_pos]; linarith only [hint_mono, hI1_le]) hVr_pos
    have hrβ : r ^ β = ε ^ (2 * β / (((n + 1 : ℕ) : ℝ) + 2 * β)) := by
      dsimp only [r]; rw [← Real.rpow_mul hε0]; congr 1; ring
    have hsqrt_Vr : (Real.sqrt (volume.real (ball y r)))⁻¹ * ε =
        (Real.sqrt vol1)⁻¹ * ε ^ (2 * β / (((n + 1 : ℕ) : ℝ) + 2 * β)) := by
      have hdenom_ne : ((n + 1 : ℕ) : ℝ) + 2 * β ≠ 0 := by positivity
      have hrd : Real.sqrt (r ^ (n + 1)) =
          ε ^ (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 2 * β)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast r (n + 1), ← Real.rpow_mul hr_pos.le]
        dsimp only [r]; rw [← Real.rpow_mul hε0]; congr 1; ring
      rw [hVr_eq, Real.sqrt_mul hvol1_pos.le, hrd, mul_inv, mul_assoc, ← Real.rpow_neg hε0]
      congr 1
      conv_lhs => arg 2; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε_pos]; congr 1; field_simp [hdenom_ne]; ring
    calc ‖f y‖ ≤ L * r ^ β + E₀ * ((Real.sqrt (volume.real (ball y r)))⁻¹ * ε) := by
          linarith only [hdiv]
      _ = (L + (Real.sqrt vol1)⁻¹ * E₀) *
            ε ^ (2 * β / (((n + 1 : ℕ) : ℝ) + 2 * β)) := by rw [hrβ, hsqrt_Vr]; ring

private lemma exists_unit_c1alpha_bound_ball9 {n : ℕ} {lam₁ α K₀ : ℝ}
    (hlam : 0 < lam₁) (hα0 : 0 < α) (hα1 : α < 1) (hK₀ : 0 ≤ K₀) :
    ∃ C_sch : ℝ, 0 < C_sch ∧
      ∀ (A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
        IsUniformlyEllipticMatrixField lam₁ A (ball 0 10) →
        HasHolderMatrixBound α K₀ A (ball 0 10) →
        IsWeakDivFormSolutionOn A v (ball 0 10) →
        IntegrableOn (fun w ↦ (v w - v 0) ^ 2) (ball 0 10) volume →
        let S := Real.sqrt (∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 10,
          (v w - v 0) ^ 2)
        (∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), ‖∇ v w‖ ^ 2 ≤
          C_sch ^ 2 * S ^ 2) ∧
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
          ‖∇ v y‖ ≤ C_sch * S) ∧
        (∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
          ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
            ‖∇ v y₁ - ∇ v y₂‖ ≤ C_sch * S * ‖y₁ - y₂‖ ^ α) := by
  obtain ⟨C_cac, hC_cac_pos, hC_cac⟩ :=
    exists_setIntegral_ball_norm_gradient_sq_le_divergence (ι := Fin (n + 1))
  let αNN : ℝ≥0 := ⟨α, hα0.le⟩; let K₀NN : ℝ≥0 := ⟨K₀, hK₀⟩
  let KaNN : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) ^ 2 * K₀NN
  let M_sch : ℝ := (KaNN : ℝ) * (1 / 4 : ℝ) ^ (αNN : ℝ)
  obtain ⟨C_sc, hC_sc_nn, hC_sc⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) (α := αNN) (NNReal.coe_pos.mp hα0) (NNReal.coe_lt_one.mp hα1)
      (lam := lam₁) (Lam := lam₁⁻¹) (M := M_sch)
  let C₁ : ℝ := Real.sqrt (2 * ((2 * lam₁⁻¹ / lam₁) ^ 2 + 1)) * (4 * C_cac)
  let C₂ : ℝ := C_sc * (1 / 4 : ℝ) ^ (-(((n : ℝ) + 1) / 2 + α)) * C₁
  let V₉ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9)
  have hV₉_pos : 0 < V₉ :=
    ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
  let C_sch : ℝ := max 1 (max C₁ (max C₂ (C₂ * (18 : ℝ) ^ α + C₁ / Real.sqrt V₉)))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  refine ⟨C_sch, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun A v hA_ell hA_hol hsol hv_int ↦ ?_⟩
  intro S
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  let v₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun w ↦ v w - v 0
  have hv₀_sol : IsWeakDivFormSolutionOn A v₀ (ball 0 10) := by
    simpa [v₀, sub_eq_add_neg] using hsol.add_const (-v 0)
  have hgv₀ : ∇ v₀ = ∇ v := by
    simpa only [v₀, sub_eq_add_neg] using gradient_add_const_eq v (-v 0)
  let B39 : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 (39 / 4), isOpen_ball⟩
  obtain ⟨u39, hu39_val, hu39_grad, -, hu39_w1p0⟩ :=
    exists_w1p_of_isWeakDivFormSolutionOn (B := B39) hv₀_sol hA_ell hA_hol.continuousOn_entry
      (isCompact_closedBall 0 (39 / 4)) ball_subset_closedBall
      (closedBall_subset_ball (by norm_num))
  have hcacc := hC_cac (mu := volume) (Omega := B39) (a := A) (lam := lam₁) (Lam := lam₁⁻¹)
    (F := 0) (u := u39) (x₀ := 0) (r := 19 / 2) (R := 39 / 4)
    (hA_ell.uniformlyEllipticOn.mono_set (ball_subset_ball (by norm_num)))
    (aestronglyMeasurable_matrix_of_continuousOn hA_hol.continuousOn_entry
      (ball_subset_ball (by norm_num)) B39.isOpen.measurableSet)
    MemLp.zero (fun w ↦ by simpa using hu39_w1p0 w) (by norm_num) subset_rfl
  have hgrad_19 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2),
      ‖∇ v x‖ ^ 2 ≤ C₁ ^ 2 * S ^ 2 := by
    have hlhs : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2),
        ‖W1p.gradient u39 x‖ ^ 2 =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), ‖∇ v x‖ ^ 2 :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num))
        (hu39_grad.mono fun x hx ↦ by dsimp only; rw [hx, hgv₀]))
    have hrhs_v : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (39 / 4), W1p.value u39 x ^ 2 =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (39 / 4), (v x - v 0) ^ 2 :=
      integral_congr_ae (hu39_val.mono fun x hx ↦ by dsimp only; rw [hx])
    have hmono39 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (39 / 4),
        (v x - v 0) ^ 2 ≤ S ^ 2 := by
      rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact setIntegral_mono_set hv_int (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ball_subset_ball (by norm_num)).eventuallySubset
    have hC₁_sq : 2 * ((2 * lam₁⁻¹ / lam₁) ^ 2 + 1) * (C_cac / (39 / 4 - 19 / 2)) ^ 2 =
        C₁ ^ 2 := by dsimp only [C₁]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hlhs, hrhs_v, hC₁_sq] at hcacc
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero, mul_zero,
      add_zero] at hcacc
    exact hcacc.trans (mul_le_mul_of_nonneg_left hmono39 (sq_nonneg C₁))
  let B19 : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 (19 / 2), isOpen_ball⟩
  obtain ⟨u19, -, hu19_grad, hu19_test, -⟩ :=
    exists_w1p_of_isWeakDivFormSolutionOn (B := B19) hsol hA_ell hA_hol.continuousOn_entry
      (isCompact_closedBall 0 (19 / 2)) ball_subset_closedBall
      (closedBall_subset_ball (by norm_num))
  have hthick_sub_B19 :
      thickening (1 / 4) (closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9) ⊆
        (B19 : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    change x ∈ ball 0 (19 / 2); rw [mem_ball]
    linarith only [dist_triangle x y 0, hxy, mem_closedBall.mp hy]
  have hsch := hC_sc (Omega := B19) (u := u19) (a := A) (G := 0) (Ka := KaNN) (KG := 0)
    (S := closedBall 0 9) (R := 1 / 4)
    (hA_ell.uniformlyEllipticOn.mono_set (closedBall_subset_ball (by norm_num)))
    ((hA_hol.holderOnWith_matrixBilinearForm (α := αNN) (M := K₀NN)).mono
      (hthick_sub_B19.trans (ball_subset_ball (by norm_num))))
    (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) le_rfl
    (fun φ ↦ by simpa using hu19_test φ) (by norm_num) hthick_sub_B19
  have hgrad_norm : ‖W1p.gradient u19‖ ≤ C₁ * S := by
    have hsq : ‖W1p.gradient u19‖ ^ 2 ≤ (C₁ * S) ^ 2 := by
      have heq : ∫ x in B19, ‖W1p.gradient u19 x‖ ^ 2 =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), ‖∇ v x‖ ^ 2 :=
        integral_congr_ae (hu19_grad.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, heq, mul_pow]; exact hgrad_19
    nlinarith only [hsq, norm_nonneg (W1p.gradient u19), mul_nonneg hC₁_nn hS_nn]
  have hgv_cont := continuousOn_gradient_of_sol hsol
  have hpr_eq : EqOn (TauCeti.MeasureTheory.preciseRepresentative volume
      (W1p.gradient u19 : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
      (∇ v) (ball 0 (19 / 2)) := by
    have : IsFiniteMeasure (volume.restrict (B19 : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_ball
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp (W1p.gradient u19)).integrable one_le_two))
      hu19_grad (hgv_cont.mono (ball_subset_ball (by norm_num)))
  have hgrad_hol : ∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
      ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
        ‖∇ v y₁ - ∇ v y₂‖ ≤ C₂ * S * ‖y₁ - y₂‖ ^ α := by
    intro y₁ hy₁ y₂ hy₂
    have hdist := holderOnWith_iff_dist_le.mp hsch y₁ hy₁ y₂ hy₂
    rw [hpr_eq (closedBall_subset_ball (by norm_num) hy₁),
      hpr_eq (closedBall_subset_ball (by norm_num) hy₂), dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (by positivity)] at hdist
    have hconst_le : C_sc * ((0 : ℝ≥0) +
        (1 / 4 : ℝ) ^ (-(((n : ℝ) + 1) / 2 + αNN)) * ‖W1p.gradient u19‖) ≤ C₂ * S := by
      dsimp only [C₂, αNN]; rw [NNReal.coe_zero, zero_add]
      calc C_sc * ((1 / 4 : ℝ) ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u19‖)
          ≤ C_sc * ((1 / 4 : ℝ) ^ (-(((n : ℝ) + 1) / 2 + α)) * (C₁ * S)) := by gcongr
        _ = C_sc * (1 / 4 : ℝ) ^ (-(((n : ℝ) + 1) / 2 + α)) * C₁ * S := by ring
    exact hdist.trans
      (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg (norm_nonneg _) α))
  have hgrad_linf : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
      ‖∇ v y‖ ≤ (C₂ * (18 : ℝ) ^ α + C₁ / Real.sqrt V₉) * S := fun y hy ↦ by
    have hsub9_10 : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9 ⊆ ball 0 10 :=
      closedBall_subset_ball (by norm_num)
    have hint_g1 : IntegrableOn (fun w ↦ ‖∇ v w‖) (ball 0 9) volume :=
      ((hgv_cont.mono hsub9_10).norm.integrableOn_compact (isCompact_closedBall 0 9)).mono_set
        ball_subset_closedBall
    have hint_g2 : IntegrableOn (fun w ↦ ‖∇ v w‖ ^ 2) (ball 0 9) volume :=
      (((hgv_cont.mono hsub9_10).norm.pow 2).integrableOn_compact
        (isCompact_closedBall 0 9)).mono_set ball_subset_closedBall
    have hpw : ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
        ‖∇ v y‖ ≤ C₂ * (18 : ℝ) ^ α * S + ‖∇ v w‖ := fun w hw ↦ by
      have hyw : ‖y - w‖ ≤ 18 := by
        linarith only [norm_sub_le y w, mem_closedBall_zero_iff.mp hy,
          (mem_ball_zero_iff.mp hw).le]
      have h1 : ‖∇ v y - ∇ v w‖ ≤ C₂ * (18 : ℝ) ^ α * S :=
        (hgrad_hol y hy w (ball_subset_closedBall hw)).trans
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hyw hα0.le)
            (mul_nonneg hC₂_nn hS_nn)).trans_eq (by ring))
      linarith only [h1, norm_le_norm_sub_add (∇ v y) (∇ v w)]
    have hadd_9 : IntegrableOn (fun w ↦ C₂ * (18 : ℝ) ^ α * S + ‖∇ v w‖)
        (ball 0 9) volume := (integrableOn_const measure_ball_lt_top.ne).add hint_g1
    have hint_mono := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hadd_9
      measurableSet_ball hpw
    rw [setIntegral_const, smul_eq_mul,
      integral_add (integrableOn_const measure_ball_lt_top.ne) hint_g1,
      setIntegral_const, smul_eq_mul] at hint_mono
    have hl2_9 : ∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9, ‖∇ v w‖ ^ 2 ≤
        (C₁ * S) ^ 2 := by
      have hint19 : IntegrableOn (fun w ↦ ‖∇ v w‖ ^ 2) (ball 0 (19 / 2)) volume :=
        (((hgv_cont.mono (closedBall_subset_ball (by norm_num))).norm.pow 2).integrableOn_compact
          (isCompact_closedBall 0 (19 / 2))).mono_set ball_subset_closedBall
      exact ((setIntegral_mono_set hint19 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ball_subset_ball (by norm_num)).eventuallySubset).trans hgrad_19).trans_eq (by ring)
    have hI1_le : ∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9, ‖∇ v w‖ ≤
        Real.sqrt V₉ * (C₁ * S) :=
      (setIntegral_norm_le_sqrt_measureReal_mul_sqrt measure_ball_lt_top.ne hint_g1
        hint_g2).trans (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hl2_9).trans_eq (Real.sqrt_sq (mul_nonneg hC₁_nn hS_nn)))
          (Real.sqrt_nonneg _))
    refine le_of_mul_le_mul_left ?_ hV₉_pos
    have hrew : V₉ * ((C₂ * (18 : ℝ) ^ α + C₁ / Real.sqrt V₉) * S) =
        V₉ * (C₂ * (18 : ℝ) ^ α * S) + Real.sqrt V₉ * (C₁ * S) := by
      rw [mul_add_sqrt_inv hV₉_pos]; congr 1; rw [div_eq_mul_inv]; ring
    rw [hrew]; linarith only [hint_mono, hI1_le]
  refine ⟨hgrad_19.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hC₁_nn ((le_max_left _ _).trans (le_max_right _ _)) 2) (sq_nonneg S)),
    fun y hy ↦ (hgrad_linf y hy).trans (mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hS_nn),
    fun y₁ hy₁ y₂ hy₂ ↦ (hgrad_hol y₁ hy₁ y₂ hy₂).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hS_nn)
        (Real.rpow_nonneg (norm_nonneg _) α))⟩

/-- **Unit-scale Caccioppoli and interior $C^{1,\alpha}$ Schauder estimate**:
for $d \ge 2$, $\lambda_1 \in (0, 1]$, $\alpha \in (0, 1)$, and $K_0 \ge 0$, there exists
$C_{\mathrm{sch}} > 0$ controlling the $H^1(B_9)$, $C^1(\overline{B_8})$,
$C^{1,\alpha}(\overline{B_8})$, and $L^\infty(\overline{B_8})$ norms of any weak solution $v$
of $\mathrm{div}(A \nabla v) = 0$ on $B_{10}(0)$ by
$S = (\int_{B_{10}} (v - v(0))^2)^{1/2}$. -/
theorem exists_unit_c1alpha_bound (hd : 2 ≤ d)
    {lam₁ α K₀ : ℝ} (hlam : 0 < lam₁) (hlam1 : lam₁ ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hK₀ : 0 ≤ K₀) :
    ∃ C_sch : ℝ, 0 < C_sch ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (v : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam₁ A (ball 0 10) →
        HasHolderMatrixBound α K₀ A (ball 0 10) →
        IsWeakDivFormSolutionOn A v (ball 0 10) →
        IntegrableOn (fun w ↦ (v w - v 0) ^ 2) (ball 0 10) volume →
        let S : ℝ := Real.sqrt
          (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 10, (v w - v 0) ^ 2)
        (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 9, ‖∇ v w‖ ^ 2 ≤
          C_sch ^ 2 * S ^ 2) ∧
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 8, ‖∇ v y‖ ≤ C_sch * S) ∧
        (∀ y₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 8,
          ∀ y₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 8,
            ‖∇ v y₁ - ∇ v y₂‖ ≤ C_sch * S * ‖y₁ - y₂‖ ^ α) ∧
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 8,
          |v y - v 0| ≤ 8 * C_sch * S) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have h1pos : (0 : ℝ) < 1 := lt_of_lt_of_le hlam hlam1
  obtain ⟨C_sch, hC_sch_pos, hbound⟩ :=
    exists_unit_c1alpha_bound_ball9 (n := n) hlam hα0 hα1 hK₀
  refine ⟨C_sch, lt_of_le_of_lt (by linarith only [h1pos]) hC_sch_pos,
    fun A v hA_ell hA_hol hsol hv_int ↦ ?_⟩
  obtain ⟨hH1, hLinf, hHol⟩ := hbound A v hA_ell hA_hol hsol hv_int
  intro S
  have hgv_cont := continuousOn_gradient_of_sol hsol
  have hint19 : IntegrableOn (fun w ↦ ‖∇ v w‖ ^ 2) (ball 0 (19 / 2)) volume :=
    (((hgv_cont.mono (closedBall_subset_ball (by norm_num))).norm.pow 2).integrableOn_compact
      (isCompact_closedBall 0 (19 / 2))).mono_set ball_subset_closedBall
  have hsub89 : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 8 ⊆ closedBall 0 9 :=
    closedBall_subset_closedBall (by norm_num)
  refine ⟨(setIntegral_mono_set hint19 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (ball_subset_ball (by norm_num)).eventuallySubset).trans hH1,
    fun y hy ↦ hLinf y (hsub89 hy),
    fun y₁ hy₁ y₂ hy₂ ↦ hHol y₁ (hsub89 hy₁) y₂ (hsub89 hy₂), fun y hy ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.contDiffAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num) hz))).differentiableAt
      one_ne_zero)
    (fun z hz ↦ by rw [← norm_gradient_eq_norm_fderiv]; exact hLinf z (hsub89 hz))
    (convex_closedBall 0 8) (mem_closedBall_self (by norm_num)) hy
  rw [Real.norm_eq_abs, sub_zero] at hmvt
  exact hmvt.trans ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy)
    (mul_nonneg hC_sch_pos.le (Real.sqrt_nonneg _))).trans_eq (by ring))

private lemma exists_frozen_harmonic_ball19 {n : ℕ} {lam₁ α ε C_sch S : ℝ}
    (hlam : 0 < lam₁) (hα0 : 0 < α) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hC_sch : 0 < C_sch) (hS : 0 ≤ S)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hA0 : A 0 = 1) (hA_ell : IsUniformlyEllipticMatrixField lam₁ A (ball 0 10))
    (hA_hol : HasHolderMatrixBound α ε A (ball 0 10))
    (hsol : IsWeakDivFormSolutionOn A v (ball 0 10))
    (hH1_v : ∫ w in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), ‖∇ v w‖ ^ 2 ≤
      C_sch ^ 2 * S ^ 2) :
    let C_grad := lam₁⁻¹ * (19 / 2 : ℝ) ^ α * ((n + 1 : ℕ) : ℝ) ^ 2 * C_sch
    ∃ h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      HarmonicOnNhd h₀ (ball 0 (19 / 2)) ∧
      ContDiffOn ℝ ∞ h₀ (ball 0 (19 / 2)) ∧
      IntegrableOn (∇ h₀) (ball 0 (19 / 2)) volume ∧
      IntegrableOn (fun x ↦ (v x - h₀ x) ^ 2) (ball 0 (19 / 2)) volume ∧
      IntegrableOn (fun x ↦ ‖∇ v x - ∇ h₀ x‖ ^ 2) (ball 0 (19 / 2)) volume ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), (v x - h₀ x) ^ 2 ≤
        (19 * C_grad * ε * S) ^ 2) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2),
        ‖∇ v x - ∇ h₀ x‖ ^ 2 ≤ (C_grad * ε * S) ^ 2) ∧
      (∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), ‖∇ h₀ x‖ ≤
        Real.sqrt (volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2))) *
          (C_sch + C_grad) * S) := by
  intro C_grad
  let B19 : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball 0 (19 / 2), isOpen_ball⟩
  obtain ⟨u19, hu19_val, hu19_grad, hu19_test, -⟩ :=
    exists_w1p_of_isWeakDivFormSolutionOn (B := B19) hsol hA_ell hA_hol.continuousOn_entry
      (isCompact_closedBall 0 (19 / 2)) ball_subset_closedBall
      (closedBall_subset_ball (by norm_num))
  let αNN : ℝ≥0 := ⟨α, hα0.le⟩
  let εNN : ℝ≥0 := ⟨ε, hε0⟩
  let KaNN : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) ^ 2 * εNN
  obtain ⟨w, huw_mem, hw_eq, hw_est⟩ :=
    (hA_ell.uniformlyEllipticOn).exists_sub_mem_w1p0Submodule_mul_norm_gradient_sub_le
      (Omega := B19) (B := B19) (G := 0) (f := 0) (x₀ := 0) (r := 19 / 2)
      (α := αNN) (Ka := KaNN) (KG := 0)
      (mem_ball_self (by norm_num)) (NNReal.coe_pos.mp hα0)
      ((hA_hol.holderOnWith_matrixBilinearForm (α := αNN) (M := εNN)).mono
        (ball_subset_ball (by norm_num)))
      (HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp) le_rfl subset_rfl
      (u := u19) (fun φ ↦ by simpa using hu19_test φ) MemLp.zero
  rw [W1p.restrictL_self] at huw_mem hw_est
  rw [hA0] at hw_eq
  have h1_coerc (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ dotProduct ξ (Matrix.mulVec (1 : Matrix _ _ ℝ) ξ) := by
    have h1 := toQuadraticForm'_one (n := Fin (n + 1)) ξ
    rw [Matrix.toQuadraticForm'_apply] at h1; rw [h1, one_mul]
  obtain ⟨h₀, hh₀_cd, hw_val, hw_grad, hh₀_div⟩ :=
    UniformlyEllipticOn.exists_contDiffOn_ae_eq_and_divMatrixGradient_eq_zero
      (Omega := B19) (A := 1) zero_lt_one h1_coerc hw_eq
  have hh₀_harm : HarmonicOnNhd h₀ (ball 0 (19 / 2)) := fun x hx ↦ by
    refine ⟨(hh₀_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hx), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    have hh₀_2 : ContDiffOn ℝ 2 h₀ B19 := hh₀_cd.of_le (by simp)
    have hΔ : Δ h₀ z = divMatrixGradient (fun _ ↦ 1) h₀ z := by
      rw [divMatrixGradient_eq_sum_fderiv_fderiv_apply hh₀_2 hz,
        laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
          (((hh₀_2.fderiv_of_isOpen isOpen_ball (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz))]
      simp [Matrix.one_apply]
    rw [hΔ, hh₀_div z hz, Pi.zero_apply]
  have hu19_norm : ‖W1p.gradient u19‖ ≤ C_sch * S := by
    have hsq : ‖W1p.gradient u19‖ ^ 2 ≤ (C_sch * S) ^ 2 := by
      have heq : ∫ x in B19, ‖W1p.gradient u19 x‖ ^ 2 =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), ‖∇ v x‖ ^ 2 :=
        integral_congr_ae (hu19_grad.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, heq, mul_pow]
      exact hH1_v
    nlinarith only [hsq, norm_nonneg (W1p.gradient u19), mul_nonneg hC_sch.le hS]
  have hgrad_diff_norm : ‖W1p.gradient (u19 - w)‖ ≤ C_grad * ε * S := by
    have hKa_coe : (KaNN : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 2 * ε := by
      dsimp only [KaNN, εNN]; push_cast; rfl
    have hest : lam₁ * ‖W1p.gradient (u19 - w)‖ ≤
        (19 / 2 : ℝ) ^ α * (((n + 1 : ℕ) : ℝ) ^ 2 * ε * ‖W1p.gradient u19‖) :=
      hw_est.trans_eq (by
        simp only [NNReal.coe_zero, zero_mul, add_zero, MemLp.toLp_zero, norm_zero, mul_zero,
          hKa_coe]
        rfl)
    have h1 := hest.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu19_norm (by positivity)) (by positivity))
    have hm := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hm
    exact hm.trans_eq (by dsimp only [C_grad]; ring)
  have hval_diff_norm : ‖W1p.value (u19 - w)‖ ≤ 19 * C_grad * ε * S := by
    have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (c := 0) (R := 19 / 2) subset_rfl huw_mem
    rw [show 2 * (19 / 2 : ℝ) = 19 by norm_num] at hpoinc
    exact hpoinc.trans
      ((mul_le_mul_of_nonneg_left hgrad_diff_norm (by norm_num)).trans_eq (by ring))
  have hsub_grad_ae : W1p.gradient (u19 - w) =ᵐ[volume.restrict (ball 0 (19 / 2))]
      fun x ↦ ∇ v x - ∇ h₀ x := by
    filter_upwards [W1p.gradient_sub_ae u19 w, hu19_grad, hw_grad] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hsub_val_ae : W1p.value (u19 - w) =ᵐ[volume.restrict (ball 0 (19 / 2))]
      fun x ↦ v x - h₀ x := by
    filter_upwards [W1p.value_sub_ae u19 w, hu19_val, hw_val] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have : IsFiniteMeasure (volume.restrict (B19 : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgh₀_int : IntegrableOn (∇ h₀) (ball 0 (19 / 2)) volume :=
    ((Lp.memLp (W1p.gradient w)).integrable one_le_two).congr hw_grad
  refine ⟨h₀, hh₀_harm, hh₀_cd, hgh₀_int,
    ((Lp.memLp (W1p.value (u19 - w))).ae_eq hsub_val_ae).integrable_sq,
    ((Lp.memLp (W1p.gradient (u19 - w))).ae_eq hsub_grad_ae).norm.integrable_sq, ?_, ?_, ?_⟩
  · have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), (v x - h₀ x) ^ 2 =
        ∫ x in B19, W1p.value (u19 - w) x ^ 2 :=
      (integral_congr_ae (hsub_val_ae.mono fun x hx ↦ by rw [hx])).symm
    rw [heq, W1p.integral_value_sq_eq_norm_value_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hval_diff_norm 2
  · have heq : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2),
        ‖∇ v x - ∇ h₀ x‖ ^ 2 = ∫ x in B19, ‖W1p.gradient (u19 - w) x‖ ^ 2 :=
      (integral_congr_ae (hsub_grad_ae.mono fun x hx ↦ by rw [hx])).symm
    rw [heq, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hgrad_diff_norm 2
  · have hC_grad_nn : 0 ≤ C_grad := by positivity
    have hnorm_w : ‖W1p.gradient w‖ ≤ (C_sch + C_grad) * S := by
      rw [show W1p.gradient w = W1p.gradient u19 - W1p.gradient (u19 - w) by
        rw [map_sub, sub_sub_cancel]]
      calc ‖W1p.gradient u19 - W1p.gradient (u19 - w)‖
          ≤ ‖W1p.gradient u19‖ + ‖W1p.gradient (u19 - w)‖ := norm_sub_le _ _
        _ ≤ C_sch * S + C_grad * ε * S := add_le_add hu19_norm hgrad_diff_norm
        _ ≤ C_sch * S + C_grad * 1 * S := by gcongr
        _ = (C_sch + C_grad) * S := by ring
    have heq_w : ∫ z in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2),
        ‖∇ h₀ z‖ ^ 2 = ‖W1p.gradient w‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      exact (integral_congr_ae (hw_grad.mono fun z hz ↦ by rw [hz])).symm
    have hcs := setIntegral_norm_le_sqrt_measureReal_mul_sqrt measure_ball_lt_top.ne
      hgh₀_int.norm ((Lp.memLp (W1p.gradient w)).ae_eq hw_grad).norm.integrable_sq
    rw [heq_w, Real.sqrt_sq (norm_nonneg _)] at hcs
    exact hcs.trans ((mul_le_mul_of_nonneg_left hnorm_w (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- **Frozen-coefficient harmonic approximation at unit scale**:
for $d \ge 2$, $\lambda_1 \in (0, 1]$, and $\alpha \in (0, 1)$, there exists $C_{\mathrm{ap}} > 0$
such that whenever $A(0) = I_d$, $A$ is $\lambda_1$-elliptic and $\alpha$-Hölder with constant
$\varepsilon \in [0, 1]$ on $B_{10}(0)$, and $v$ solves $\mathrm{div}(A \nabla v) = 0$ weakly on
$B_{10}(0)$ with $v - v(0) \in L^2(B_{10}(0))$, there exists a harmonic function $h$ on $B_9(0)$
with $h(0) = v(0)$ satisfying quantitative $L^2(B_9)$, $H^1(B_9)$, $L^\infty(\overline{B_8})$,
and $C^1(\overline{B_7})$ error bounds in powers of $\varepsilon$ times
$S = (\int_{B_{10}} (v - v(0))^2)^{1/2}$. -/
theorem exists_harmonic_approx_unit (hd : 2 ≤ d)
    {lam₁ α : ℝ} (hlam : 0 < lam₁) (hlam1 : lam₁ ≤ 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C_ap : ℝ, 0 < C_ap ∧
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 →
        ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (v : EuclideanSpace ℝ (Fin d) → ℝ),
          A 0 = 1 →
          IsUniformlyEllipticMatrixField lam₁ A (ball 0 10) →
          HasHolderMatrixBound α ε A (ball 0 10) →
          IsWeakDivFormSolutionOn A v (ball 0 10) →
          IntegrableOn (fun w ↦ (v w - v 0) ^ 2) (ball 0 10) volume →
          let S : ℝ := Real.sqrt
            (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 10, (v w - v 0) ^ 2)
          ∃ h : EuclideanSpace ℝ (Fin d) → ℝ,
            HarmonicOnNhd h (ball 0 9) ∧
            h 0 = v 0 ∧
            (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 9, (v w - h w) ^ 2 ≤
              C_ap ^ 2 * ε ^ (4 / ((d : ℝ) + 2)) * S ^ 2) ∧
            (∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) 9, ‖∇ v w - ∇ h w‖ ^ 2 ≤
              C_ap ^ 2 * ε ^ 2 * S ^ 2) ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 8,
              |v y - h y| ≤ C_ap * ε ^ (2 / ((d : ℝ) + 2)) * S) ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) 7,
              ‖∇ v y - ∇ h y‖ ≤ C_ap * ε ^ (2 * α / ((d : ℝ) + 2 * α)) * S) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨C_sch, hC_sch_pos, hsch_all⟩ :=
    exists_unit_c1alpha_bound_ball9 (n := n) hlam hα0 hα1 (K₀ := 1) zero_le_one
  obtain ⟨C_h2, hC_h2⟩ :=
    exists_norm_and_norm_fderiv_le_integral_norm_of_harmonicOnNhd
      (E := EuclideanSpace ℝ (Fin (n + 1))) (F := EuclideanSpace ℝ (Fin (n + 1)))
      (μ := volume) 0 (r := 9) (R := 19 / 2) (by norm_num)
  let vol1 : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  let V₉ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9)
  let V₁₉ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2))
  let C_grad : ℝ := lam₁⁻¹ * (19 / 2 : ℝ) ^ α * ((n + 1 : ℕ) : ℝ) ^ 2 * C_sch
  let C_hgrad : ℝ := (C_h2 : ℝ) * Real.sqrt V₁₉ * (C_sch + C_grad)
  let C_v0 : ℝ := (C_sch + C_hgrad) + (Real.sqrt vol1)⁻¹ * (19 * C_grad)
  let C_g0 : ℝ := (C_sch + C_hgrad) + (Real.sqrt vol1)⁻¹ * C_grad
  let C_l2 : ℝ := Real.sqrt (2 * (19 * C_grad) ^ 2 + 2 * V₉ * C_v0 ^ 2)
  let C_ap : ℝ := max 1 (max C_grad (max (2 * C_v0) (max C_g0 C_l2)))
  have hC_grad_nn : 0 ≤ C_grad := by positivity
  have hC_hgrad_nn : 0 ≤ C_hgrad := by positivity
  have hC_v0_nn : 0 ≤ C_v0 := by positivity
  refine ⟨C_ap, lt_of_lt_of_le (lt_of_lt_of_le hlam hlam1) (le_max_left _ _),
    fun {ε} hε0 hε1 A v hA0 hA_ell hA_hol hsol hv_int ↦ ?_⟩
  intro S
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  obtain ⟨hH1_v, hLinf_v, hHol_v⟩ := hsch_all A v hA_ell (hA_hol.mono_const hε1) hsol hv_int
  obtain ⟨h₀, hh₀_harm, hh₀_cd, hgh₀_int, hint_vdiff19, hint_gdiff19,
      hval_diff_l2, hgrad_diff_l2, hgh₀_l1⟩ :=
    exists_frozen_harmonic_ball19 hlam hα0 hε0 hε1 hC_sch_pos hS_nn
      hA0 hA_ell hA_hol hsol hH1_v
  have hgh₀_bd : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
      ‖∇ h₀ x‖ ≤ C_hgrad * S ∧ ‖fderiv ℝ (∇ h₀) x‖ ≤ C_hgrad * S := by
    intro x hx
    obtain ⟨hb1, hb2⟩ := hC_h2 hh₀_harm.gradient hgh₀_int x hx
    have hm : (C_h2 : ℝ) * ∫ z in ball 0 (19 / 2), ‖∇ h₀ z‖ ≤ C_hgrad * S :=
      (mul_le_mul_of_nonneg_left hgh₀_l1 C_h2.val_nonneg).trans_eq
        (by dsimp only [C_hgrad, C_grad, V₁₉]; rw [← mul_assoc, ← mul_assoc]; rfl)
    exact ⟨hb1.trans hm, hb2.trans hm⟩
  have hgv_cont := continuousOn_gradient_of_sol hsol
  have hsub9_19 : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 9 ⊆ ball 0 (19 / 2) :=
    closedBall_subset_ball (by norm_num)
  have hsub19_10 : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2) ⊆ ball 0 10 :=
    ball_subset_ball (by norm_num)
  have hby9_of {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ closedBall 0 8) :
      ball y 1 ⊆ closedBall 0 9 := fun z hz ↦ by
    rw [mem_closedBall]; linarith only [dist_triangle z y 0, mem_ball.mp hz, mem_closedBall.mp hy]
  have hv_h0_linf : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 8,
      |v y - h₀ y| ≤ C_v0 * ε ^ (2 / (((n + 1 : ℕ) : ℝ) + 2)) * S := fun y hy ↦ by
    have hby9 := hby9_of hy; have hby19 := hby9.trans hsub9_19
    have hcont : ContinuousOn (fun z ↦ v z - h₀ z) (ball y 1) :=
      ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn.mono
        (hby19.trans hsub19_10)).sub (hh₀_harm.continuousOn.mono hby19)
    have hhol (z) (hz : z ∈ ball y 1) :
        ‖(v y - h₀ y) - (v z - h₀ z)‖ ≤
          ((C_sch + C_hgrad) * S) * ‖y - z‖ ^ (1 : ℝ) := by
      have hdv (w) (hw : w ∈ ball y 1) : DifferentiableAt ℝ v w :=
        ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.contDiffAt
          (isOpen_ball.mem_nhds (hsub19_10 (hby19 hw)))).differentiableAt one_ne_zero
      have hdh (w) (hw : w ∈ ball y 1) : DifferentiableAt ℝ h₀ w :=
        ((hh₀_cd.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (hby19 hw))).differentiableAt
          one_ne_zero
      have hfd (w) (hw : w ∈ ball y 1) :
          ‖fderiv ℝ (fun t ↦ v t - h₀ t) w‖ ≤ (C_sch + C_hgrad) * S := by
        rw [← norm_gradient_eq_norm_fderiv, show (fun t ↦ v t - h₀ t) = v - h₀ from rfl,
          TauCeti.gradient_sub (hdv w hw) (hdh w hw)]
        exact (norm_sub_le _ _).trans
          ((add_le_add (hLinf_v w (hby9 hw)) (hgh₀_bd w (hby9 hw)).1).trans_eq (by ring))
      simpa only [Real.rpow_one, Pi.sub_apply] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hdv w hw).sub (hdh w hw)) hfd (convex_ball y 1) hz
        (mem_ball_self zero_lt_one)
    have hl2_y : ∫ z in ball y 1, ‖v z - h₀ z‖ ^ 2 ≤ ((19 * C_grad * S) * ε) ^ 2 := by
      have heq : ∫ z in ball y 1, ‖v z - h₀ z‖ ^ 2 =
          ∫ z in ball y 1, (v z - h₀ z) ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
          dsimp only; rw [Real.norm_eq_abs, sq_abs])
      rw [heq]
      exact (setIntegral_mono_set hint_vdiff19 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hby19.eventuallySubset).trans (hval_diff_l2.trans_eq (by ring))
    have hstep := norm_le_of_holder_and_l2 (f := fun z ↦ v z - h₀ z) (y := y) (β := 1)
      (L := (C_sch + C_hgrad) * S) (E₀ := 19 * C_grad * S) (ε := ε)
      zero_lt_one (by positivity) (by positivity) hε0 hε1 hcont hhol hl2_y
    rw [Real.norm_eq_abs] at hstep
    exact hstep.trans_eq (by dsimp only [C_v0, vol1]; ring_nf)
  have hgv_h0_linf : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 7,
      ‖∇ v y - ∇ h₀ y‖ ≤
        C_g0 * ε ^ (2 * α / (((n + 1 : ℕ) : ℝ) + 2 * α)) * S := fun y hy ↦ by
    have hby9 := hby9_of (closedBall_subset_closedBall (by norm_num) hy)
    have hby19 := hby9.trans hsub9_19
    have hcont : ContinuousOn (fun z ↦ ∇ v z - ∇ h₀ z) (ball y 1) :=
      (hgv_cont.mono (hby19.trans hsub19_10)).sub (hh₀_harm.gradient.continuousOn.mono hby19)
    have hhol (z) (hz : z ∈ ball y 1) :
        ‖(∇ v y - ∇ h₀ y) - (∇ v z - ∇ h₀ z)‖ ≤
          ((C_sch + C_hgrad) * S) * ‖y - z‖ ^ α := by
      have h1 := hHol_v y (hby9 (mem_ball_self zero_lt_one)) z (hby9 hz)
      have h2_lip := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦ (hh₀_harm.gradient w (hby19 hw)).1.differentiableAt (by norm_num))
        (fun w hw ↦ (hgh₀_bd w (hby9 hw)).2) (convex_ball y 1) hz (mem_ball_self zero_lt_one)
      have hyz_rpow : ‖y - z‖ ≤ ‖y - z‖ ^ α := by
        rcases eq_or_lt_of_le (norm_nonneg (y - z)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hα0.ne']
        · conv_lhs => rw [← Real.rpow_one ‖y - z‖]
          exact Real.rpow_le_rpow_of_exponent_ge hpos
            (by rw [← dist_eq_norm, dist_comm]; exact (mem_ball.mp hz).le) hα1.le
      have h2 := h2_lip.trans (mul_le_mul_of_nonneg_left hyz_rpow (mul_nonneg hC_hgrad_nn hS_nn))
      rw [show (∇ v y - ∇ h₀ y) - (∇ v z - ∇ h₀ z) =
        (∇ v y - ∇ v z) - (∇ h₀ y - ∇ h₀ z) by abel]
      exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    have hl2_y : ∫ z in ball y 1, ‖∇ v z - ∇ h₀ z‖ ^ 2 ≤ ((C_grad * S) * ε) ^ 2 :=
      (setIntegral_mono_set hint_gdiff19 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        hby19.eventuallySubset).trans (hgrad_diff_l2.trans_eq (by ring))
    exact (norm_le_of_holder_and_l2 (f := fun z ↦ ∇ v z - ∇ h₀ z) (y := y) (β := α)
      (L := (C_sch + C_hgrad) * S) (E₀ := C_grad * S) (ε := ε)
      hα0 (by positivity) (by positivity) hε0 hε1 hcont hhol hl2_y).trans_eq
      (by dsimp only [C_g0, vol1]; ring_nf)
  let h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ h₀ x + (v 0 - h₀ 0)
  have hgh_eq : ∇ h = ∇ h₀ := gradient_add_const_eq h₀ (v 0 - h₀ 0)
  have h0_err := hv_h0_linf 0 (mem_closedBall_self (by norm_num))
  refine ⟨h, (hh₀_harm.mono (ball_subset_ball (by norm_num))).add (harmonicOnNhd_const _),
    by dsimp only [h]; ring, ?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hε_pow : ε ^ 2 ≤ ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) := by
      rcases eq_or_lt_of_le hε0 with rfl | hε_pos
      · rw [zero_pow two_ne_zero, Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_natCast ε 2]
        have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
        exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1
          ((div_le_iff₀ (by positivity)).mpr (by norm_num; linarith only [hd2]))
    have hsq_rpow : (ε ^ (2 / (((n + 1 : ℕ) : ℝ) + 2))) ^ 2 =
        ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε0]; congr 1; push_cast; ring
    have hint_vh0_9 : IntegrableOn (fun x ↦ (v x - h₀ x) ^ 2) (ball 0 9) volume :=
      hint_vdiff19.mono_set (ball_subset_ball (by norm_num))
    have hint_vh_9 : IntegrableOn (fun x ↦ (v x - h x) ^ 2) (ball 0 9) volume :=
      ((((isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn.mono
        (hsub9_19.trans hsub19_10)).sub
        ((hh₀_harm.continuousOn.mono hsub9_19).add continuousOn_const)).pow 2
          |>.integrableOn_compact (isCompact_closedBall 0 9)).mono_set ball_subset_closedBall
    have hadd_sq : IntegrableOn (fun x ↦ 2 * (v x - h₀ x) ^ 2 + 2 * (v 0 - h₀ 0) ^ 2) (ball 0 9)
        volume := (hint_vh0_9.const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)
    have hmono := setIntegral_mono_on hint_vh_9 hadd_sq measurableSet_ball fun x _ ↦ by
      rw [show v x - h x = (v x - h₀ x) - (v 0 - h₀ 0) by dsimp only [h]; ring]
      nlinarith only [sq_nonneg ((v x - h₀ x) + (v 0 - h₀ 0))]
    rw [integral_add (hint_vh0_9.const_mul 2) (integrableOn_const measure_ball_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
    have hterm1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9, (v x - h₀ x) ^ 2 ≤
        (19 * C_grad) ^ 2 * ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) * S ^ 2 := by
      calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9, (v x - h₀ x) ^ 2
          ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (19 / 2), (v x - h₀ x) ^ 2 :=
            setIntegral_mono_set hint_vdiff19 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
              (ball_subset_ball (by norm_num)).eventuallySubset
        _ ≤ (19 * C_grad) ^ 2 * ε ^ 2 * S ^ 2 := hval_diff_l2.trans_eq (by ring)
        _ ≤ (19 * C_grad) ^ 2 * ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) * S ^ 2 := by gcongr
    have hterm2 : (v 0 - h₀ 0) ^ 2 ≤ C_v0 ^ 2 * ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) * S ^ 2 := by
      rw [← sq_abs (v 0 - h₀ 0)]
      exact (pow_le_pow_left₀ (abs_nonneg _) h0_err 2).trans_eq (by rw [← hsq_rpow]; ring)
    have hC_l2_le : C_l2 ≤ C_ap := (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9, (v x - h x) ^ 2
        ≤ 2 * ((19 * C_grad) ^ 2 * ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) * S ^ 2) +
            V₉ * (2 * (C_v0 ^ 2 * ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) * S ^ 2)) := by
          dsimp only [V₉]; linarith only [hmono, mul_le_mul_of_nonneg_left hterm1 zero_le_two,
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm2 zero_le_two)
              (measureReal_nonneg (μ := volume) (s := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9))]
      _ = C_l2 ^ 2 * ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) * S ^ 2 := by
          rw [show C_l2 ^ 2 = 2 * (19 * C_grad) ^ 2 + 2 * V₉ * C_v0 ^ 2 from
            Real.sq_sqrt (by positivity)]; ring
      _ ≤ C_ap ^ 2 * ε ^ (4 / (((n + 1 : ℕ) : ℝ) + 2)) * S ^ 2 := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hC_l2_le 2; gcongr
  · rw [hgh_eq]
    have h1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 9,
        ‖∇ v x - ∇ h₀ x‖ ^ 2 ≤ C_grad ^ 2 * ε ^ 2 * S ^ 2 :=
      (setIntegral_mono_set hint_gdiff19 (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ball_subset_ball (by norm_num)).eventuallySubset).trans (hgrad_diff_l2.trans_eq (by ring))
    have hC_grad_le : C_grad ≤ C_ap := (le_max_left _ _).trans (le_max_right _ _)
    have hsq := pow_le_pow_left₀ hC_grad_nn hC_grad_le 2
    exact h1.trans (by gcongr)
  · have h2Cv0_le : 2 * C_v0 ≤ C_ap :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    rw [show v y - h y = (v y - h₀ y) - (v 0 - h₀ 0) by dsimp only [h]; ring]
    calc |(v y - h₀ y) - (v 0 - h₀ 0)| ≤ |v y - h₀ y| + |v 0 - h₀ 0| := abs_sub _ _
      _ ≤ (2 * C_v0) * ε ^ (2 / (((n + 1 : ℕ) : ℝ) + 2)) * S :=
          (add_le_add (hv_h0_linf y hy) h0_err).trans_eq (by ring)
      _ ≤ C_ap * ε ^ (2 / (((n + 1 : ℕ) : ℝ) + 2)) * S := by gcongr
  · have hC_g0_le : C_g0 ≤ C_ap := (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
    rw [hgh_eq]; exact (hgv_h0_linf y hy).trans (by gcongr)

end UnitScaleRegularityAndApproximation
