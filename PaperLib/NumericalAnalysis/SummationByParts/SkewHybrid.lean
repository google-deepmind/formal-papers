module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Skew-Hybridized Summation-by-Parts Operators

Reusable matrix infrastructure for skew-hybridized summation-by-parts (SBP) operators
combining volume and surface quadrature nodes on a reference element (Chan 2019; Thomas & Lombard
1979; Kopriva 2006), directly on canonical Mathlib matrix and function types:

1. **Quadrature mass matrix and projection** (
 ): `volumeMassMatrix` (`isSymm_volumeMassMatrix`,
   `posSemidef_volumeMassMatrix`, `posDef_volumeMassMatrix`, `isUnit_volumeMassMatrix`), `quadProj`
   with `quadProj_mul_vandermonde` ($P^v V^v = I$), `faceExtrapolate`, `volumeIntDiff`,
   `combinedVandermonde`, and `surfaceNormalQuad`.
2. **Skew-hybridized SBP operator and IBP** (
 ): `skewHybridSBP`, `skewHybridSBPOp`, unconditional SBP
   identities `skewHybridSBP_add_transpose` and `skewHybridSBPOp_add_transpose`
   ($Q + Q^T = \mathrm{diag}(0, B^f)$), and discrete IBP (`discrete_ibp_skewHybrid`,
   `combinedVandermonde_transpose_mul_skewHybridSBP_add_transpose`, `discrete_ibp_skewHybridSBPOp`).
3. **Exactness for constants and discrete GCL** (
 ): `IsExactForConstants`,
   `isExactForConstants_skewHybridSBP_iff`, `isExactForConstants_skewHybridSBP_of`,
   `metricBlockDiag`, `IsDiscreteGCL` (`isDiscreteGCL_iff_diagonal_mulVec`,
   `isDiscreteGCL_skewHybrid_iff_metricBlockDiag`), `isDiscreteGCL_const`, and
   `consistentFaceMetric_extrapolate`.
4. **Non-vacuity and sharpness witnesses**: 2-node
   under-integrated midpoint-like operator on $[-1, 1]$ (`midpointSkewHybridOp`) verifying
   $M^v > 0$, $P^v V^v = I$, generalized SBP, exactness for constants, and inexactness on
   $\xi^2$, plus negative sharpness witness `not_skewHybridSBP_sbp_of_nonSymm`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `volumeMassMatrix`, `isSymm_volumeMassMatrix`,
  `posSemidef_volumeMassMatrix`, `posDef_volumeMassMatrix`, `isUnit_volumeMassMatrix`, `quadProj`,
  `quadProj_mul_vandermonde`, `quadProj_mul_vandermonde_of_pos`, `quadProj_mulVec_vandermonde`,
  `faceExtrapolate`, `faceExtrapolate_mul_vandermonde`, `volumeIntDiff`, `combinedVandermonde`,
  `combinedVandermonde_mulVec`, `surfaceNormalQuad`, `surfaceNormalQuad_eq_diagonal`,
  `isSymm_surfaceNormalQuad`, `skewHybridSBP`, `skewHybridSBP_mulVec`, `skewHybridSBPOp`,
  `skewHybridSBP_add_transpose`, `skewHybridSBPOp_add_transpose`, `discrete_ibp_skewHybrid`,
  `combinedVandermonde_transpose_mul_skewHybridSBP_add_transpose`, `discrete_ibp_skewHybridSBPOp`,
  `IsExactForConstants`, `isExactForConstants_skewHybridSBP_iff`,
  `isExactForConstants_skewHybridSBP_of`, `metricBlockDiag`, `metricBlockDiag_eq_diagonal`,
  `metricBlockDiag_mulVec_one`, `IsDiscreteGCL`, `isDiscreteGCL_iff_diagonal_mulVec`,
  `isDiscreteGCL_skewHybrid_iff_metricBlockDiag`, `isDiscreteGCL_const`,
  `consistentFaceMetric_extrapolate`, `midpointVolNodes`, `midpointVolWeights`,
  `midpointVolJacobian`, `refIntervalFaceNormals`, `refIntervalFaceWeights`,
  `refIntervalFaceJacobian`, `midpointVolVandermonde`, `refIntervalFaceVandermonde`,
  `linearPolyDiffMatrix`, `midpointSkewHybridOp`, `midpoint_volumeMassMatrix_eq`,
  `posDef_midpoint_volumeMassMatrix`, `midpoint_quadProj_mul_vandermonde`,
  `midpoint_skewHybridSBPOp_add_transpose`, `isExactForConstants_midpointSkewHybridOp`,
  `midpoint_quadrature_inexact_sq`, `not_skewHybridSBP_sbp_of_nonSymm`.

## References

* Maciej Waruszewski, Jeremy E. Kozdon, Lucas C. Wilcox, Thomas H. Gibson, Francis X. Giraldo,
  *Entropy Stable Discontinuous Galerkin Methods for Balance Laws in Non-Conservative Form:
  Applications to the Euler Equations with Gravity*, arXiv:2110.15920 (2021) (source licensed
  under CC0 1.0).
-/

@[expose] public section

namespace NumericalAnalysis.SummationByParts

open scoped Matrix

/-! ### 1. Quadrature-Based Volume Mass Matrix, Projection, and Element Operators -/

section QuadratureOperators

/-- Quadrature-based volume mass matrix $M^v = (V^v)^T W^v J^v V^v \in \mathbb{R}^{N_p \times N_p}$
approximating physical-space inner products on the reference element. -/
def volumeMassMatrix {nv np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (wv jv : Fin nv → ℝ) : Matrix (Fin np) (Fin np) ℝ :=
  Vvᵀ * Matrix.diagonal wv * Matrix.diagonal jv * Vv

theorem volumeMassMatrix_def {nv np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv jv : Fin nv → ℝ) :
    volumeMassMatrix Vv wv jv = Vvᵀ * Matrix.diagonal wv * Matrix.diagonal jv * Vv := rfl

/-- Factorization $M^v = (V^v)^T \mathrm{diag}(w^v \odot J^v) V^v$. -/
theorem volumeMassMatrix_eq_transpose_mul_diagonal_mul {nv np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv jv : Fin nv → ℝ) :
    volumeMassMatrix Vv wv jv = Vvᵀ * Matrix.diagonal (fun n ↦ wv n * jv n) * Vv := by
  rw [volumeMassMatrix_def, Matrix.mul_assoc (Vvᵀ), Matrix.diagonal_mul_diagonal]

@[simp, grind =]
theorem volumeMassMatrix_apply {nv np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (wv jv : Fin nv → ℝ) (i k : Fin np) :
    volumeMassMatrix Vv wv jv i k = ∑ n : Fin nv, wv n * jv n * Vv n i * Vv n k := by
  rw [volumeMassMatrix_eq_transpose_mul_diagonal_mul, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.diagonal_mul]
  ring

/-- The quadrature-based volume mass matrix $M^v$ is always symmetric. -/
theorem isSymm_volumeMassMatrix {nv np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (wv jv : Fin nv → ℝ) : (volumeMassMatrix Vv wv jv).IsSymm := by
  rw [Matrix.IsSymm, volumeMassMatrix_eq_transpose_mul_diagonal_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The quadrature-based volume mass matrix $M^v$ is positive semidefinite whenever every
combined quadrature weight $w^v_n J^v_n \ge 0$. -/
theorem posSemidef_volumeMassMatrix {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hwj : ∀ n, 0 ≤ wv n * jv n) :
    (volumeMassMatrix Vv wv jv).PosSemidef := by
  rw [volumeMassMatrix_eq_transpose_mul_diagonal_mul]
  have hdiag : (Matrix.diagonal (fun n ↦ wv n * jv n)).PosSemidef :=
    Matrix.PosSemidef.diagonal hwj
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hdiag.conjTranspose_mul_mul_same Vv

/-- The quadrature-based volume mass matrix $M^v$ is positive definite whenever every combined
quadrature weight $w^v_n J^v_n > 0$ and the volume Vandermonde matrix $V^v$ has trivial kernel. -/
theorem posDef_volumeMassMatrix {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hwj : ∀ n, 0 < wv n * jv n)
    (hVv : Function.Injective Vv.mulVec) :
    (volumeMassMatrix Vv wv jv).PosDef := by
  rw [volumeMassMatrix_eq_transpose_mul_diagonal_mul]
  have hdiag : (Matrix.diagonal (fun n ↦ wv n * jv n)).PosDef :=
    Matrix.PosDef.diagonal hwj
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same hVv

/-- Under positive combined weights $w^v_n J^v_n > 0$ and injective $V^v$, the volume mass matrix
$M^v$ is invertible. -/
theorem isUnit_volumeMassMatrix {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hwj : ∀ n, 0 < wv n * jv n)
    (hVv : Function.Injective Vv.mulVec) :
    IsUnit (volumeMassMatrix Vv wv jv) :=
  (posDef_volumeMassMatrix hwj hVv).isUnit

/-- Quadrature-based $L^2$ projection operator
$P^v = (M^v)^{-1} (V^v)^T J^v W^v \in \mathbb{R}^{N_p \times N_q^v}$. -/
noncomputable def quadProj {nv np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (wv jv : Fin nv → ℝ) : Matrix (Fin np) (Fin nv) ℝ :=
  (volumeMassMatrix Vv wv jv)⁻¹ * Vvᵀ * Matrix.diagonal jv * Matrix.diagonal wv

theorem quadProj_def {nv np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv jv : Fin nv → ℝ) :
    quadProj Vv wv jv =
      (volumeMassMatrix Vv wv jv)⁻¹ * Vvᵀ * Matrix.diagonal jv * Matrix.diagonal wv := rfl

@[simp, grind =]
theorem quadProj_apply {nv np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv jv : Fin nv → ℝ)
    (m : Fin np) (n : Fin nv) :
    quadProj Vv wv jv m n =
      ∑ k : Fin np, (volumeMassMatrix Vv wv jv)⁻¹ m k * Vv n k * jv n * wv n := by
  rw [quadProj_def, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.mul_apply,
    Finset.sum_mul, Finset.sum_mul]
  simp_rw [Matrix.transpose_apply]

/-- Exact modal recovery $P^v V^v = I$ whenever the volume mass matrix $M^v$ is invertible. -/
theorem quadProj_mul_vandermonde {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hM : IsUnit (volumeMassMatrix Vv wv jv)) :
    quadProj Vv wv jv * Vv = 1 := by
  have hdiag : Matrix.diagonal jv * Matrix.diagonal wv =
      Matrix.diagonal wv * Matrix.diagonal jv := by
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    ext n
    exact mul_comm (jv n) (wv n)
  calc
    quadProj Vv wv jv * Vv
      = (volumeMassMatrix Vv wv jv)⁻¹ *
          (Vvᵀ * (Matrix.diagonal jv * Matrix.diagonal wv) * Vv) := by
          simp only [quadProj_def, Matrix.mul_assoc]
    _ = (volumeMassMatrix Vv wv jv)⁻¹ * volumeMassMatrix Vv wv jv := by
          rw [hdiag, volumeMassMatrix_def]
          simp only [Matrix.mul_assoc]
    _ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)

/-- Exact modal recovery $P^v V^v = I$ under positive combined weights $w^v_n J^v_n > 0$ and
injective $V^v$. -/
theorem quadProj_mul_vandermonde_of_pos {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hwj : ∀ n, 0 < wv n * jv n)
    (hVv : Function.Injective Vv.mulVec) :
    quadProj Vv wv jv * Vv = 1 :=
  quadProj_mul_vandermonde (isUnit_volumeMassMatrix hwj hVv)

/-- Vector form $P^v (V^v \vec{p}) = \vec{p}$ of modal recovery when $M^v$ is invertible. -/
theorem quadProj_mulVec_vandermonde {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hM : IsUnit (volumeMassMatrix Vv wv jv)) (p : Fin np → ℝ) :
    quadProj Vv wv jv *ᵥ (Vv *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec, quadProj_mul_vandermonde hM, Matrix.one_mulVec]

/-- Face extrapolation operator $E^v = V^f P^v \in \mathbb{R}^{N_q^f \times N_q^v}$ mapping volume
quadrature values to surface quadrature values. -/
def faceExtrapolate {nf np nv : ℕ} (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (Pv : Matrix (Fin np) (Fin nv) ℝ) : Matrix (Fin nf) (Fin nv) ℝ := Vf * Pv

theorem faceExtrapolate_def {nf np nv : ℕ} (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (Pv : Matrix (Fin np) (Fin nv) ℝ) : faceExtrapolate Vf Pv = Vf * Pv := rfl

@[simp, grind =] theorem faceExtrapolate_apply {nf np nv : ℕ} (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (Pv : Matrix (Fin np) (Fin nv) ℝ) (i : Fin nf) (j : Fin nv) :
    faceExtrapolate Vf Pv i j = ∑ k : Fin np, Vf i k * Pv k j := by
  rw [faceExtrapolate_def, Matrix.mul_apply]

/-- When $P^v V^v = I$, face extrapolation reproduces $V^f$ on modal vectors: $E^v V^v = V^f$. -/
theorem faceExtrapolate_mul_vandermonde {nf np nv : ℕ} {Vf : Matrix (Fin nf) (Fin np) ℝ}
    {Pv : Matrix (Fin np) (Fin nv) ℝ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    (hPv : Pv * Vv = 1) : faceExtrapolate Vf Pv * Vv = Vf := by
  rw [faceExtrapolate_def, Matrix.mul_assoc, hPv, Matrix.mul_one]

/-- Quadrature-based volume integrated differentiation operator
$Q^v = W^v V^v D^N P^v \in \mathbb{R}^{N_q^v \times N_q^v}$. -/
def volumeIntDiff {nv np : ℕ} (wv : Fin nv → ℝ) (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (Pv : Matrix (Fin np) (Fin nv) ℝ) :
    Matrix (Fin nv) (Fin nv) ℝ :=
  Matrix.diagonal wv * Vv * Dn * Pv

theorem volumeIntDiff_def {nv np : ℕ} (wv : Fin nv → ℝ) (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (Pv : Matrix (Fin np) (Fin nv) ℝ) :
    volumeIntDiff wv Vv Dn Pv = Matrix.diagonal wv * Vv * Dn * Pv := rfl

@[simp, grind =]
theorem volumeIntDiff_apply {nv np : ℕ} (wv : Fin nv → ℝ) (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (Pv : Matrix (Fin np) (Fin nv) ℝ) (i j : Fin nv) :
    volumeIntDiff wv Vv Dn Pv i j =
      wv i * ∑ k : Fin np, ∑ m : Fin np, Vv i k * Dn k m * Pv m j := by
  rw [volumeIntDiff_def, Matrix.mul_assoc (Matrix.diagonal wv),
    Matrix.mul_assoc (Matrix.diagonal wv), Matrix.diagonal_mul, Matrix.mul_apply]
  congr 1
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- Combined quadrature Vandermonde matrix $V = [V^v;\, V^f] \in
\mathbb{R}^{(N_q^v + N_q^f) \times N_p}$ interpolating expansion coefficients to both volume and
surface quadrature points. -/
def combinedVandermonde {nv nf np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (Vf : Matrix (Fin nf) (Fin np) ℝ) : Matrix (Fin nv ⊕ Fin nf) (Fin np) ℝ :=
  Matrix.fromRows Vv Vf

theorem combinedVandermonde_def {nv nf np : ℕ} (Vv : Matrix (Fin nv) (Fin np) ℝ)
    (Vf : Matrix (Fin nf) (Fin np) ℝ) :
    combinedVandermonde Vv Vf = Matrix.fromRows Vv Vf := rfl

@[simp, grind =] theorem combinedVandermonde_apply_inl {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ) (i : Fin nv) (j : Fin np) :
    combinedVandermonde Vv Vf (Sum.inl i) j = Vv i j := rfl

@[simp, grind =] theorem combinedVandermonde_apply_inr {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ) (i : Fin nf) (j : Fin np) :
    combinedVandermonde Vv Vf (Sum.inr i) j = Vf i j := rfl

@[simp, grind =] theorem combinedVandermonde_mulVec {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ) (p : Fin np → ℝ) :
    combinedVandermonde Vv Vf *ᵥ p = Sum.elim (Vv *ᵥ p) (Vf *ᵥ p) :=
  Matrix.fromRows_mulVec Vv Vf p

/-- Reference normal-weighted surface quadrature matrix
$B^f = W^f \hat{N}^f \hat{J}^f \in \mathbb{R}^{N_q^f \times N_q^f}$. -/
def surfaceNormalQuad {nf : ℕ} (wf nRef jfRef : Fin nf → ℝ) : Matrix (Fin nf) (Fin nf) ℝ :=
  Matrix.diagonal wf * Matrix.diagonal nRef * Matrix.diagonal jfRef

theorem surfaceNormalQuad_def {nf : ℕ} (wf nRef jfRef : Fin nf → ℝ) :
    surfaceNormalQuad wf nRef jfRef =
      Matrix.diagonal wf * Matrix.diagonal nRef * Matrix.diagonal jfRef := rfl

/-- Diagonal representation $B^f = \mathrm{diag}(w^f \odot \hat{n}^f \odot \hat{J}^f)$. -/
theorem surfaceNormalQuad_eq_diagonal {nf : ℕ} (wf nRef jfRef : Fin nf → ℝ) :
    surfaceNormalQuad wf nRef jfRef = Matrix.diagonal (fun i ↦ wf i * nRef i * jfRef i) := by
  rw [surfaceNormalQuad_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]

@[simp, grind =] theorem surfaceNormalQuad_apply {nf : ℕ} (wf nRef jfRef : Fin nf → ℝ)
    (i j : Fin nf) :
    surfaceNormalQuad wf nRef jfRef i j = if i = j then wf i * nRef i * jfRef i else 0 := by
  rw [surfaceNormalQuad_eq_diagonal, Matrix.diagonal_apply]

/-- The surface normal-weighted quadrature matrix $B^f$ is always symmetric. -/
theorem isSymm_surfaceNormalQuad {nf : ℕ} (wf nRef jfRef : Fin nf → ℝ) :
    (surfaceNormalQuad wf nRef jfRef).IsSymm := by
  rw [surfaceNormalQuad_eq_diagonal]
  exact Matrix.isSymm_diagonal _

end QuadratureOperators

/-! ### 2. Skew-Hybridized SBP Operator and Chan's Generalized SBP Property -/

section SkewHybridOperator

/-- Skew-hybridized summation-by-parts (SBP) matrix
$Q = \frac{1}{2} \begin{bmatrix} Q^v - (Q^v)^T & (E^v)^T B^f \\ -B^f E^v & B^f \end{bmatrix}$
acting on combined volume and surface quadrature values. -/
noncomputable def skewHybridSBP {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Bf : Matrix (Fin nf) (Fin nf) ℝ) :
    Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ :=
  (2⁻¹ : ℝ) • Matrix.fromBlocks (Qv - Qvᵀ) (Evᵀ * Bf) (-(Bf * Ev)) Bf

theorem skewHybridSBP_def {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Bf : Matrix (Fin nf) (Fin nf) ℝ) :
    skewHybridSBP Qv Ev Bf =
      (2⁻¹ : ℝ) • Matrix.fromBlocks (Qv - Qvᵀ) (Evᵀ * Bf) (-(Bf * Ev)) Bf := rfl

@[simp, grind =] theorem skewHybridSBP_apply₁₁ {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Bf : Matrix (Fin nf) (Fin nf) ℝ) (i j : Fin nv) :
    skewHybridSBP Qv Ev Bf (Sum.inl i) (Sum.inl j) = 2⁻¹ * (Qv i j - Qv j i) := rfl

@[simp, grind =] theorem skewHybridSBP_apply₁₂ {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Bf : Matrix (Fin nf) (Fin nf) ℝ) (i : Fin nv) (j : Fin nf) :
    skewHybridSBP Qv Ev Bf (Sum.inl i) (Sum.inr j) = 2⁻¹ * (Evᵀ * Bf) i j := rfl

@[simp, grind =] theorem skewHybridSBP_apply₂₁ {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Bf : Matrix (Fin nf) (Fin nf) ℝ) (i : Fin nf) (j : Fin nv) :
    skewHybridSBP Qv Ev Bf (Sum.inr i) (Sum.inl j) = -(2⁻¹ * (Bf * Ev) i j) := by
  simp [skewHybridSBP_def]

@[simp, grind =] theorem skewHybridSBP_apply₂₂ {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Bf : Matrix (Fin nf) (Fin nf) ℝ) (i j : Fin nf) :
    skewHybridSBP Qv Ev Bf (Sum.inr i) (Sum.inr j) = 2⁻¹ * Bf i j := rfl

/-- Action of `skewHybridSBP Qv Ev Bf` on a block vector `Sum.elim xv xf`. -/
theorem skewHybridSBP_mulVec {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Bf : Matrix (Fin nf) (Fin nf) ℝ)
    (xv : Fin nv → ℝ) (xf : Fin nf → ℝ) :
    skewHybridSBP Qv Ev Bf *ᵥ Sum.elim xv xf =
      (2⁻¹ : ℝ) • Sum.elim ((Qv - Qvᵀ) *ᵥ xv + (Evᵀ * Bf) *ᵥ xf)
        (-(Bf * Ev) *ᵥ xv + Bf *ᵥ xf) := by
  rw [skewHybridSBP_def, Matrix.smul_mulVec, Matrix.fromBlocks_mulVec]
  rfl

/-- Full quadrature-projected skew-hybridized SBP operator built directly from Vandermonde,
quadrature, Jacobian, differentiation, and reference normal data. -/
noncomputable def skewHybridSBPOp {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv : Fin nv → ℝ) (wf : Fin nf → ℝ) (jv : Fin nv → ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (nRef jfRef : Fin nf → ℝ) :
    Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ :=
  let Pv := quadProj Vv wv jv
  skewHybridSBP (volumeIntDiff wv Vv Dn Pv) (faceExtrapolate Vf Pv)
    (surfaceNormalQuad wf nRef jfRef)

theorem skewHybridSBPOp_def {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv : Fin nv → ℝ) (wf : Fin nf → ℝ) (jv : Fin nv → ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (nRef jfRef : Fin nf → ℝ) :
    skewHybridSBPOp Vv Vf wv wf jv Dn nRef jfRef =
      skewHybridSBP (volumeIntDiff wv Vv Dn (quadProj Vv wv jv))
        (faceExtrapolate Vf (quadProj Vv wv jv)) (surfaceNormalQuad wf nRef jfRef) := rfl

@[simp, grind =]
theorem skewHybridSBPOp_apply {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv : Fin nv → ℝ) (wf : Fin nf → ℝ) (jv : Fin nv → ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (nRef jfRef : Fin nf → ℝ)
    (i j : Fin nv ⊕ Fin nf) :
    skewHybridSBPOp Vv Vf wv wf jv Dn nRef jfRef i j =
      skewHybridSBP (volumeIntDiff wv Vv Dn (quadProj Vv wv jv))
        (faceExtrapolate Vf (quadProj Vv wv jv)) (surfaceNormalQuad wf nRef jfRef) i j := rfl

/-- **Chan's generalized SBP identity**: for any symmetric surface matrix $B^f$, the
skew-hybridized operator satisfies $Q + Q^T = \mathrm{diag}(0, B^f)$. -/
theorem skewHybridSBP_add_transpose {nv nf : ℕ} (Qv : Matrix (Fin nv) (Fin nv) ℝ)
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) {Bf : Matrix (Fin nf) (Fin nf) ℝ} (hBf : Bf.IsSymm) :
    skewHybridSBP Qv Ev Bf + (skewHybridSBP Qv Ev Bf)ᵀ = Matrix.fromBlocks 0 0 0 Bf := by
  have hBfT : Bfᵀ = Bf := hBf.eq
  rw [skewHybridSBP_def, Matrix.transpose_smul, ← smul_add, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
  have h11 : (2⁻¹ : ℝ) • (Qv - Qvᵀ + (Qv - Qvᵀ)ᵀ) = 0 := by
    rw [Matrix.transpose_sub, Matrix.transpose_transpose]
    ext i j
    simp
  have h12 : (2⁻¹ : ℝ) • (Evᵀ * Bf + (-(Bf * Ev))ᵀ) = 0 := by
    rw [Matrix.transpose_neg, Matrix.transpose_mul, hBfT, add_neg_cancel, smul_zero]
  have h21 : (2⁻¹ : ℝ) • (-(Bf * Ev) + (Evᵀ * Bf)ᵀ) = 0 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hBfT, neg_add_cancel, smul_zero]
  have h22 : (2⁻¹ : ℝ) • (Bf + Bfᵀ) = Bf := by
    rw [hBfT]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [h11, h12, h21, h22]

/-- Unconditional generalized SBP property for `skewHybridSBPOp`, holding for arbitrary volume and
surface quadrature rules without any quadrature-accuracy assumption. -/
theorem skewHybridSBPOp_add_transpose {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv : Fin nv → ℝ) (wf : Fin nf → ℝ) (jv : Fin nv → ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (nRef jfRef : Fin nf → ℝ) :
    skewHybridSBPOp Vv Vf wv wf jv Dn nRef jfRef +
        (skewHybridSBPOp Vv Vf wv wf jv Dn nRef jfRef)ᵀ =
      Matrix.fromBlocks 0 0 0 (surfaceNormalQuad wf nRef jfRef) :=
  skewHybridSBP_add_transpose _ _ (isSymm_surfaceNormalQuad wf nRef jfRef)

/-- Discrete integration-by-parts bilinear identity on modal vectors:
$(V \vec{p})^T (Q + Q^T) (V \vec{q}) = (V^f \vec{p})^T B^f (V^f \vec{q})$. -/
theorem discrete_ibp_skewHybrid {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (Qv : Matrix (Fin nv) (Fin nv) ℝ) (Ev : Matrix (Fin nf) (Fin nv) ℝ)
    {Bf : Matrix (Fin nf) (Fin nf) ℝ} (hBf : Bf.IsSymm) (p q : Fin np → ℝ) :
    (combinedVandermonde Vv Vf *ᵥ p) ⬝ᵥ
        ((skewHybridSBP Qv Ev Bf + (skewHybridSBP Qv Ev Bf)ᵀ) *ᵥ
          (combinedVandermonde Vv Vf *ᵥ q)) =
      (Vf *ᵥ p) ⬝ᵥ (Bf *ᵥ (Vf *ᵥ q)) := by
  rw [skewHybridSBP_add_transpose Qv Ev hBf, combinedVandermonde_mulVec,
    combinedVandermonde_mulVec, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero,
    zero_add, Matrix.dotProduct_block, dotProduct_zero]

/-- Matrix-product discrete integration-by-parts identity:
$V^T (Q + Q^T) V = (V^f)^T B^f V^f$. -/
theorem combinedVandermonde_transpose_mul_skewHybridSBP_add_transpose {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (Qv : Matrix (Fin nv) (Fin nv) ℝ) (Ev : Matrix (Fin nf) (Fin nv) ℝ)
    {Bf : Matrix (Fin nf) (Fin nf) ℝ} (hBf : Bf.IsSymm) :
    (combinedVandermonde Vv Vf)ᵀ *
        (skewHybridSBP Qv Ev Bf + (skewHybridSBP Qv Ev Bf)ᵀ) *
        combinedVandermonde Vv Vf =
      Vfᵀ * Bf * Vf := by
  rw [skewHybridSBP_add_transpose Qv Ev hBf, combinedVandermonde_def, Matrix.transpose_fromRows,
    Matrix.fromCols_mul_fromBlocks]
  simp only [Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add]

/-- Unconditional discrete integration-by-parts bilinear identity specialized to
`skewHybridSBPOp`. -/
theorem discrete_ibp_skewHybridSBPOp {nv nf np : ℕ}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv : Fin nv → ℝ) (wf : Fin nf → ℝ) (jv : Fin nv → ℝ)
    (Dn : Matrix (Fin np) (Fin np) ℝ) (nRef jfRef : Fin nf → ℝ)
    (p q : Fin np → ℝ) :
    (combinedVandermonde Vv Vf *ᵥ p) ⬝ᵥ
        ((skewHybridSBPOp Vv Vf wv wf jv Dn nRef jfRef +
          (skewHybridSBPOp Vv Vf wv wf jv Dn nRef jfRef)ᵀ) *ᵥ
          (combinedVandermonde Vv Vf *ᵥ q)) =
      (Vf *ᵥ p) ⬝ᵥ (surfaceNormalQuad wf nRef jfRef *ᵥ (Vf *ᵥ q)) :=
  discrete_ibp_skewHybrid Vv Vf _ _ (isSymm_surfaceNormalQuad wf nRef jfRef) p q

end SkewHybridOperator

/-! ### 3. Exactness for Constants and Discrete Geometric Conservation Law -/

section ExactnessAndGCL

/-- Consistency predicate asserting that a matrix differentiation operator annihilates constant
vectors: $Q \vec{1} = \vec{0}$. -/
def IsExactForConstants {n : Type*} [Fintype n] (Q : Matrix n n ℝ) : Prop :=
  Q *ᵥ (fun _ ↦ 1) = 0

theorem isExactForConstants_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    IsExactForConstants Q = (Q *ᵥ (fun _ ↦ 1) = 0) := rfl

@[simp, grind =] theorem isExactForConstants_iff {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    IsExactForConstants Q ↔ Q *ᵥ (fun _ ↦ 1) = 0 := Iff.rfl

/-- An operator exact for constants annihilates the constant all-ones vector. -/
theorem IsExactForConstants.mulVec_one {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (h : IsExactForConstants Q) : Q *ᵥ (fun _ ↦ 1) = 0 := h

/-- Exactness for constants of a skew-hybridized operator `skewHybridSBP Qv Ev Bf` in terms of
its volume and surface blocks. -/
theorem isExactForConstants_skewHybridSBP_iff {nv nf : ℕ}
    (Qv : Matrix (Fin nv) (Fin nv) ℝ) (Ev : Matrix (Fin nf) (Fin nv) ℝ)
    (Bf : Matrix (Fin nf) (Fin nf) ℝ) :
    IsExactForConstants (skewHybridSBP Qv Ev Bf) ↔
      (Qv - Qvᵀ) *ᵥ (fun _ ↦ 1) + Evᵀ *ᵥ (Bf *ᵥ (fun _ ↦ 1)) = 0 ∧
        Bf *ᵥ (Ev *ᵥ (fun _ ↦ 1)) = Bf *ᵥ (fun _ ↦ 1) := by
  have hone : (fun _ : Fin nv ⊕ Fin nf ↦ (1 : ℝ)) = Sum.elim (fun _ ↦ 1) (fun _ ↦ 1) := by
    ext (i | i) <;> rfl
  rw [isExactForConstants_iff, hone, skewHybridSBP_mulVec,
    smul_eq_zero_iff_right (by norm_num : (2⁻¹ : ℝ) ≠ 0)]
  simp only [Matrix.mulVec_mulVec, Matrix.neg_mulVec]
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · simpa using congr_fun h (Sum.inl i)
    · have hi := congr_fun h (Sum.inr i)
      simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi
      linarith
  · rintro ⟨h1, h2⟩
    ext (i | i)
    · simpa using congr_fun h1 i
    · have hi := congr_fun h2 i
      simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
      linarith

/-- Sufficient condition for exactness for constants: the volume skew-symmetric part balances
the extrapolated boundary integral and $E^v \vec{1} = \vec{1}$. -/
theorem isExactForConstants_skewHybridSBP_of {nv nf : ℕ}
    {Qv : Matrix (Fin nv) (Fin nv) ℝ} {Ev : Matrix (Fin nf) (Fin nv) ℝ}
    {Bf : Matrix (Fin nf) (Fin nf) ℝ}
    (hVol : (Qv - Qvᵀ) *ᵥ (fun _ ↦ 1) + Evᵀ *ᵥ (Bf *ᵥ (fun _ ↦ 1)) = 0)
    (hFace : Ev *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) :
    IsExactForConstants (skewHybridSBP Qv Ev Bf) :=
  (isExactForConstants_skewHybridSBP_iff Qv Ev Bf).mpr ⟨hVol, by rw [hFace]⟩

/-- Combined block-diagonal metric matrix
$G_{jk} = \mathrm{diag}(G^v_{jk}, G^f_{jk}) \in
\mathbb{R}^{(N_q^v + N_q^f) \times (N_q^v + N_q^f)}$. -/
def metricBlockDiag {nv nf : ℕ} (Gv : Fin nv → ℝ) (Gf : Fin nf → ℝ) :
    Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal Gv) 0 0 (Matrix.diagonal Gf)

theorem metricBlockDiag_def {nv nf : ℕ} (Gv : Fin nv → ℝ) (Gf : Fin nf → ℝ) :
    metricBlockDiag Gv Gf =
      Matrix.fromBlocks (Matrix.diagonal Gv) 0 0 (Matrix.diagonal Gf) := rfl

/-- Diagonal matrix representation `metricBlockDiag Gv Gf = Matrix.diagonal (Sum.elim Gv Gf)`. -/
theorem metricBlockDiag_eq_diagonal {nv nf : ℕ} (Gv : Fin nv → ℝ) (Gf : Fin nf → ℝ) :
    metricBlockDiag Gv Gf = Matrix.diagonal (Sum.elim Gv Gf) :=
  Matrix.fromBlocks_diagonal Gv Gf

@[simp, grind =] theorem metricBlockDiag_apply {nv nf : ℕ} (Gv : Fin nv → ℝ) (Gf : Fin nf → ℝ)
    (i j : Fin nv ⊕ Fin nf) :
    metricBlockDiag Gv Gf i j = if i = j then Sum.elim Gv Gf i else 0 := by
  rw [metricBlockDiag_eq_diagonal, Matrix.diagonal_apply]

private lemma diagonal_mulVec_one {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    Matrix.diagonal d *ᵥ (fun _ ↦ 1) = d := by
  ext i
  rw [Matrix.mulVec_diagonal, mul_one]

/-- Action of `metricBlockDiag Gv Gf` on the constant all-ones vector. -/
theorem metricBlockDiag_mulVec_one {nv nf : ℕ} (Gv : Fin nv → ℝ) (Gf : Fin nf → ℝ) :
    metricBlockDiag Gv Gf *ᵥ (fun _ ↦ 1) = Sum.elim Gv Gf := by
  rw [metricBlockDiag_eq_diagonal, diagonal_mulVec_one]

/-- Discrete geometric conservation law (GCL): $\sum_{k=1}^d Q_k G_{jk} \vec{1} = \vec{0}$ for
every physical coordinate $j$. -/
def IsDiscreteGCL {d : ℕ} {n : Type*} [Fintype n]
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ) : Prop :=
  ∀ j : Fin d, ∑ k : Fin d, Q k *ᵥ (G j k) = 0

theorem isDiscreteGCL_def {d : ℕ} {n : Type*} [Fintype n]
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ) :
    IsDiscreteGCL Q G = (∀ j : Fin d, ∑ k : Fin d, Q k *ᵥ (G j k) = 0) := rfl

@[simp, grind =] theorem isDiscreteGCL_iff {d : ℕ} {n : Type*} [Fintype n]
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ) :
    IsDiscreteGCL Q G ↔ ∀ j : Fin d, ∑ k : Fin d, Q k *ᵥ (G j k) = 0 := Iff.rfl

/-- Matrix-action equivalence for the discrete GCL:
$\sum_k Q_k (\mathrm{diag}(G_{jk}) \vec{1}) = \vec{0}$. -/
theorem isDiscreteGCL_iff_diagonal_mulVec {d : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ) :
    IsDiscreteGCL Q G ↔
      ∀ j : Fin d, ∑ k : Fin d, Q k *ᵥ (Matrix.diagonal (G j k) *ᵥ (fun _ ↦ 1)) = 0 := by
  simp_rw [diagonal_mulVec_one]
  rfl

/-- Skew-hybridized block-diagonal equivalence for the discrete GCL:
$\sum_k Q_k (G_{jk} \vec{1}) = \vec{0}$ with $G_{jk} = \mathrm{diag}(G^v_{jk}, G^f_{jk})$. -/
theorem isDiscreteGCL_skewHybrid_iff_metricBlockDiag {d nv nf : ℕ}
    (Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ)
    (Gv : Fin d → Fin d → Fin nv → ℝ) (Gf : Fin d → Fin d → Fin nf → ℝ) :
    IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) ↔
      ∀ j : Fin d, ∑ k : Fin d, Q k *ᵥ (metricBlockDiag (Gv j k) (Gf j k) *ᵥ (fun _ ↦ 1)) = 0 := by
  simp_rw [metricBlockDiag_mulVec_one]
  rfl

/-- Spatially constant metric fields automatically satisfy the discrete GCL whenever every
directional operator $Q_k$ is exact for constants. -/
theorem isDiscreteGCL_const {d : ℕ} {n : Type*} [Fintype n]
    {Q : Fin d → Matrix n n ℝ} (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (c : Fin d → Fin d → ℝ) :
    IsDiscreteGCL Q (fun j k _ ↦ c j k) := by
  intro j
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hsmul : (fun _ : n ↦ c j k) = c j k • (fun _ : n ↦ (1 : ℝ)) := by
    ext
    simp
  change Q k *ᵥ (fun _ : n ↦ c j k) = 0
  rw [hsmul, Matrix.mulVec_smul, (hQ k).mulVec_one, smul_zero]

/-- Consistent surface metric extrapolation $G^f = E^v G^v$ yields combined metric vector
`Sum.elim Gv (Ev *ᵥ Gv)` when applied to $\vec{1}$. -/
theorem consistentFaceMetric_extrapolate {nv nf : ℕ}
    (Ev : Matrix (Fin nf) (Fin nv) ℝ) (Gv : Fin nv → ℝ) (Gf : Fin nf → ℝ)
    (hGf : Gf = Ev *ᵥ Gv) :
    metricBlockDiag Gv Gf *ᵥ (fun _ ↦ 1) = Sum.elim Gv (Ev *ᵥ Gv) := by
  rw [metricBlockDiag_mulVec_one, hGf]

end ExactnessAndGCL

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Midpoint-like under-integrated two-point volume nodes $[-1/2, 1/2]$ on $[-1, 1]$. -/
noncomputable def midpointVolNodes : Fin 2 → ℝ := ![-2⁻¹, 2⁻¹]

theorem midpointVolNodes_def : midpointVolNodes = ![-2⁻¹, 2⁻¹] := rfl

@[simp, grind =] theorem midpointVolNodes_apply (i : Fin 2) :
    midpointVolNodes i = if i = 0 then -2⁻¹ else 2⁻¹ := by fin_cases i <;> rfl

/-- Unit volume quadrature weights $[1, 1]$ on $[-1, 1]$ matching total length $2$. -/
def midpointVolWeights : Fin 2 → ℝ := fun _ ↦ 1

theorem midpointVolWeights_def : midpointVolWeights = fun _ ↦ 1 := rfl

@[simp, grind =] theorem midpointVolWeights_apply (i : Fin 2) : midpointVolWeights i = 1 := rfl

/-- Unit volume Jacobian $[1, 1]$ on the reference interval $[-1, 1]$. -/
def midpointVolJacobian : Fin 2 → ℝ := fun _ ↦ 1

theorem midpointVolJacobian_def : midpointVolJacobian = fun _ ↦ 1 := rfl

@[simp, grind =] theorem midpointVolJacobian_apply (i : Fin 2) : midpointVolJacobian i = 1 := rfl

/-- Outward reference unit normals $[-1, 1]$ at the endpoints $\{-1, 1\}$ of $[-1, 1]$. -/
def refIntervalFaceNormals : Fin 2 → ℝ := ![-1, 1]

theorem refIntervalFaceNormals_def : refIntervalFaceNormals = ![-1, 1] := rfl

@[simp, grind =] theorem refIntervalFaceNormals_apply (i : Fin 2) :
    refIntervalFaceNormals i = if i = 0 then -1 else 1 := by fin_cases i <;> rfl

/-- Unit surface quadrature weights $[1, 1]$ at the endpoints $\{-1, 1\}$. -/
def refIntervalFaceWeights : Fin 2 → ℝ := fun _ ↦ 1

theorem refIntervalFaceWeights_def : refIntervalFaceWeights = fun _ ↦ 1 := rfl

@[simp, grind =] theorem refIntervalFaceWeights_apply (i : Fin 2) :
    refIntervalFaceWeights i = 1 := rfl

/-- Unit reference face Jacobian $[1, 1]$ at the endpoints $\{-1, 1\}$. -/
def refIntervalFaceJacobian : Fin 2 → ℝ := fun _ ↦ 1

theorem refIntervalFaceJacobian_def : refIntervalFaceJacobian = fun _ ↦ 1 := rfl

@[simp, grind =] theorem refIntervalFaceJacobian_apply (i : Fin 2) :
    refIntervalFaceJacobian i = 1 := rfl

/-- Volume Vandermonde matrix in basis $\{1, \xi\}$ at `midpointVolNodes`. -/
noncomputable def midpointVolVandermonde : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun n m ↦ if m = 0 then 1 else midpointVolNodes n

theorem midpointVolVandermonde_def :
    midpointVolVandermonde = Matrix.of fun n m ↦ if m = 0 then 1 else midpointVolNodes n := rfl

@[simp, grind =] theorem midpointVolVandermonde_apply (n m : Fin 2) :
    midpointVolVandermonde n m = if m = 0 then 1 else midpointVolNodes n := rfl

/-- Surface Vandermonde matrix in basis $\{1, \xi\}$ at the endpoints $\{-1, 1\}$. -/
def refIntervalFaceVandermonde : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun n m ↦ if m = 0 then 1 else if n = 0 then -1 else 1

theorem refIntervalFaceVandermonde_def :
    refIntervalFaceVandermonde =
      Matrix.of fun n m ↦ if m = 0 then 1 else if n = 0 then -1 else 1 := rfl

@[simp, grind =] theorem refIntervalFaceVandermonde_apply (n m : Fin 2) :
    refIntervalFaceVandermonde n m = if m = 0 then 1 else if n = 0 then -1 else 1 := rfl

/-- Modal differentiation matrix in basis $\{1, \xi\}$ mapping $c_0 + c_1 \xi \mapsto c_1$. -/
def linearPolyDiffMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

theorem linearPolyDiffMatrix_def :
    linearPolyDiffMatrix = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0 := rfl

@[simp, grind =] theorem linearPolyDiffMatrix_apply (i j : Fin 2) :
    linearPolyDiffMatrix i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Concrete non-collocated, under-integrated 2-node skew-hybridized SBP operator on $[-1, 1]$. -/
noncomputable def midpointSkewHybridOp : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  skewHybridSBPOp midpointVolVandermonde refIntervalFaceVandermonde
    midpointVolWeights refIntervalFaceWeights midpointVolJacobian
    linearPolyDiffMatrix refIntervalFaceNormals refIntervalFaceJacobian

theorem midpointSkewHybridOp_def :
    midpointSkewHybridOp =
      skewHybridSBPOp midpointVolVandermonde refIntervalFaceVandermonde
        midpointVolWeights refIntervalFaceWeights midpointVolJacobian
        linearPolyDiffMatrix refIntervalFaceNormals refIntervalFaceJacobian := rfl

@[simp, grind =] theorem midpointSkewHybridOp_apply (i j : Fin 2 ⊕ Fin 2) :
    midpointSkewHybridOp i j =
      skewHybridSBPOp midpointVolVandermonde refIntervalFaceVandermonde
        midpointVolWeights refIntervalFaceWeights midpointVolJacobian
        linearPolyDiffMatrix refIntervalFaceNormals refIntervalFaceJacobian i j := rfl

/-- The volume mass matrix of the 2-node midpoint-like rule is $\mathrm{diag}(2, 1/2)$. -/
theorem midpoint_volumeMassMatrix_eq :
    volumeMassMatrix midpointVolVandermonde midpointVolWeights midpointVolJacobian =
      Matrix.diagonal ![2, 2⁻¹] := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_two]
  norm_num

/-- Non-vacuity witness: the volume mass matrix of the 2-node midpoint-like rule is positive
definite. -/
theorem posDef_midpoint_volumeMassMatrix :
    (volumeMassMatrix midpointVolVandermonde midpointVolWeights midpointVolJacobian).PosDef := by
  rw [midpoint_volumeMassMatrix_eq]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> norm_num

/-- Non-vacuity witness: modal recovery $P^v V^v = I$ holds for the 2-node midpoint-like rule. -/
theorem midpoint_quadProj_mul_vandermonde :
    quadProj midpointVolVandermonde midpointVolWeights midpointVolJacobian *
      midpointVolVandermonde = 1 :=
  quadProj_mul_vandermonde posDef_midpoint_volumeMassMatrix.isUnit

/-- Non-vacuity witness: `midpointSkewHybridOp` satisfies the generalized SBP identity
$Q + Q^T = \mathrm{diag}(0, B^f)$. -/
theorem midpoint_skewHybridSBPOp_add_transpose :
    midpointSkewHybridOp + midpointSkewHybridOpᵀ =
      Matrix.fromBlocks 0 0 0
        (surfaceNormalQuad refIntervalFaceWeights refIntervalFaceNormals
          refIntervalFaceJacobian) :=
  skewHybridSBPOp_add_transpose _ _ _ _ _ _ _ _

private lemma midpoint_volumeMassMatrix_inv_eq :
    (volumeMassMatrix midpointVolVandermonde midpointVolWeights midpointVolJacobian)⁻¹ =
      Matrix.diagonal ![2⁻¹, 2] := by
  rw [midpoint_volumeMassMatrix_eq]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Non-vacuity witness: `midpointSkewHybridOp` is exact for constants ($Q \vec{1} = \vec{0}$). -/
theorem isExactForConstants_midpointSkewHybridOp :
    IsExactForConstants midpointSkewHybridOp := by
  rw [midpointSkewHybridOp_def, skewHybridSBPOp_def]
  refine isExactForConstants_skewHybridSBP_of ?_ ?_
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.transpose_apply, midpoint_volumeMassMatrix_inv_eq]
    norm_num
  · ext i
    fin_cases i <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, midpoint_volumeMassMatrix_inv_eq];
       norm_num)

/-- Under-integration witness: the 2-node rule `midpointVolNodes`, `midpointVolWeights` integrates
$\xi \mapsto \xi^2$ to $1/2 \ne 2/3 = \int_{-1}^1 \xi^2\,d\xi$. -/
theorem midpoint_quadrature_inexact_sq :
    ∑ n : Fin 2, midpointVolWeights n * (midpointVolNodes n) ^ 2 = 2⁻¹ ∧
      ∑ n : Fin 2, midpointVolWeights n * (midpointVolNodes n) ^ 2 ≠ 2 / 3 := by
  have hval : ∑ n : Fin 2, midpointVolWeights n * (midpointVolNodes n) ^ 2 = 2⁻¹ := by
    simp only [Fin.sum_univ_two, midpointVolWeights_apply, midpointVolNodes_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Sharpness counterexample: dropping symmetry of $B^f$ breaks the generalized SBP identity
$Q + Q^T = \mathrm{diag}(0, B^f)$ even when $Q^v = 0$ and $E^v = 0$. -/
theorem not_skewHybridSBP_sbp_of_nonSymm (nv : ℕ) :
    skewHybridSBP (0 : Matrix (Fin nv) (Fin nv) ℝ) 0
          (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0) +
        (skewHybridSBP (0 : Matrix (Fin nv) (Fin nv) ℝ) 0
          (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0))ᵀ ≠
      Matrix.fromBlocks 0 0 0
        (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0) := by
  intro h
  have h01 := congr_fun (congr_fun h (Sum.inr 0)) (Sum.inr 1)
  simp at h01

end Witnesses

end NumericalAnalysis.SummationByParts
