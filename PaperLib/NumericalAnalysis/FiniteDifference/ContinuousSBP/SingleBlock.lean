module

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.Star.Real

/-!
# Continuous Curvilinear Summation-by-Parts Operators on a Single Block

Reusable mathematical infrastructure for continuous summation-by-parts (SBP) finite-difference and
Gauss–Lobatto–Legendre (GLL) collocation operators on a single two-dimensional curvilinear
quadrilateral block with index grid `Fin m × Fin m`:

1. **1D SBP operators and endpoint vectors**:
   `IsFirstDerivSBP` (`H * D₁ + D₁ᵀ * H = sbpBoundaryOp m`), bridges from `IsFSBPOperator` and
   reference/physical GLL operators (`isFirstDerivSBP_gll`, `isFirstDerivSBP_gllPhys`), endpoint
   vectors `leftBoundaryVec` and `rightBoundaryVec`, and rank-two outer-product identity
   `sbpBoundaryOp_eq_outer`.
2. **2D Kronecker tensor-product operators**:
   directional differentiation matrices `tensorDξ` (`tensorDξ_def`), `tensorDη` (`tensorDη_def`),
   directional quadrature norms `tensorHξ` (`tensorHξ_def`), `tensorHη` (`tensorHη_def`),
   `tensorHξ_mul_tensorHη`, explicit face extraction matrices `faceWest`, `faceEast`, `faceSouth`,
   `faceNorth` (with reindexed Kronecker-product characterizations), 2D SBP identities
   `tensorHξ_mul_tensorDξ_add_of_sbp` and `tensorHη_mul_tensorDη_add_of_sbp`, and transverse
   commutativity identities.
3. **Line-by-line variable-coefficient second derivatives**:
   `lineSecondDerivXi` and `lineSecondDerivEta`, with exact factorizations
   `lineSecondDerivXi_eq` and `lineSecondDerivEta_eq`.
4. **Curvilinear metrics, physical operators, and discrete Green's first identity**
:
   metric derivatives `metricXξ` (`metricXξ_def`), `metricXη` (`metricXη_def`), `metricYξ`
   (`metricYξ_def`), `metricYη` (`metricYη_def`), Jacobian `metricJacobian`, contravariant
   coefficients `metricAlpha1`, `metricBeta`, `metricAlpha2`, boundary scales `boundaryScale1`,
   `boundaryScale2`, physical derivatives `physDx`, `physDy`, curvilinear Laplacian `physLaplacian`,
   diagonal volume norm `physVolumeNorm` (`physVolumeNorm_posDef`), face quadrature norms
   `faceNormWest`–`faceNormNorth`, outward normal derivatives `normalDerivWest`–`normalDerivNorth`,
   pure-data bundle `CurvilinearBlock`, and the single-block discrete Green's first identity
   `curvilinear_discrete_greens_first`.
5. **Non-vacuity and sharpness witnesses**:
   non-affine `P = 2` (`m = 3`) GLL bilinear quadrilateral `(ξ, η) ↦ (ξ + (1/10) * ξ * η, η)`
   with positive Jacobian at all 9 nodes instantiating `curvilinear_discrete_greens_first`, plus
   a reflected-grid negative Jacobian counterexample failing `PosDef` and a zero-matrix
   `IsFirstDerivSBP` counterexample.

## Main declarations

- `PaperLib.NumericalAnalysis.SummationByParts`: `IsFirstDerivSBP`,
  `IsFSBPOperator.isFirstDerivSBP`, `isFirstDerivSBP_gll`, `isFirstDerivSBP_gllPhys`,
  `isFirstDerivSBP_massMatrix1D_gllPhys`, `leftBoundaryVec`, `rightBoundaryVec`,
  `sbpBoundaryOp_eq_outer`, `tensorDξ`, `tensorDη`, `tensorHξ`, `tensorHη`, `faceWest`,
  `faceEast`, `faceSouth`, `faceNorth`, `tensorHξ_mul_tensorDξ_add_of_sbp`,
  `tensorHη_mul_tensorDη_add_of_sbp`, `lineSecondDerivXi`, `lineSecondDerivEta`,
  `lineSecondDerivXi_eq`, `lineSecondDerivEta_eq`, `metricXξ`, `metricXη`, `metricYξ`,
  `metricYη`, `metricJacobian`, `metricAlpha1`, `metricBeta`, `metricAlpha2`, `boundaryScale1`,
  `boundaryScale2`, `physDx`, `physDy`, `physLaplacian`, `physVolumeNorm`,
  `physVolumeNorm_posDef`, `faceNormWest`, `faceNormEast`, `faceNormSouth`, `faceNormNorth`,
  `normalDerivWest`, `normalDerivEast`, `normalDerivSouth`, `normalDerivNorth`,
  `CurvilinearBlock`, `curvilinear_discrete_greens_first`.

## References

- M. Svärd and J. Nordström, *Review of summation-by-parts schemes for initial–boundary-value
  problems*, J. Comput. Phys. **268** (2014), 17–38, DOI `10.1016/j.jcp.2014.02.031`.
- D. C. Del Rey Fernández, J. E. Hicken, and D. W. Zingg, *Review of summation-by-parts operators
  with simultaneous approximation terms for the numerical solution of partial differential
  equations*, Comput. & Fluids **95** (2014), 171–196, DOI `10.1016/j.compfluid.2014.02.016`.
- J. E. Hicken, D. C. Del Rey Fernández, and D. W. Zingg, *Multidimensional summation-by-parts
  operators: general theory and application to simplex elements*, SIAM J. Sci. Comput. **38**
  (2016), no. 4, A1935–A1958, DOI `10.1137/15m1038360`.
* Gustav Eriksson, *Efficient discretization of the Laplacian on complex geometries*,
  arXiv:2404.09050 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumericalAnalysis.SummationByParts

open _root_.NumericalAnalysis _root_.NumericalAnalysis.SummationByParts
open scoped Kronecker Matrix

/-! ### 1. 1D First-Derivative SBP Operators and Endpoint Vectors -/

section FirstDerivSBP

/-- First-derivative summation-by-parts (SBP) matrix property:
`H * D₁ + D₁ᵀ * H = sbpBoundaryOp m` for norm matrix `H` and differentiation matrix `D₁`. -/
@[expose] def IsFirstDerivSBP {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  H * D₁ + D₁ᵀ * H = sbpBoundaryOp m
theorem isFirstDerivSBP_def {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) :
    IsFirstDerivSBP H D₁ = (H * D₁ + D₁ᵀ * H = sbpBoundaryOp m) := rfl
@[simp, grind =] theorem isFirstDerivSBP_iff {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) :
    IsFirstDerivSBP H D₁ ↔ H * D₁ + D₁ᵀ * H = sbpBoundaryOp m := Iff.rfl

/-- Every diagonal-norm `IsFSBPOperator` satisfies `IsFirstDerivSBP (Matrix.diagonal p) D`. -/
theorem IsFSBPOperator.isFirstDerivSBP {N : ℕ} {F : Submodule ℝ (ℝ → ℝ)} {x p : Fin N → ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} (h : IsFSBPOperator F x p D) :
    IsFirstDerivSBP (Matrix.diagonal p) D := by
  rw [isFirstDerivSBP_iff]; have hsbp := h.sbp_eq
  rw [stiffnessMatrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose] at hsbp; exact hsbp

/-- Scaling invariance of `IsFirstDerivSBP`: scaling `H` by `c ≠ 0` and `D₁` by `c⁻¹`. -/
theorem IsFirstDerivSBP.scale {m : ℕ} {H D₁ : Matrix (Fin m) (Fin m) ℝ}
    (h : IsFirstDerivSBP H D₁) {c : ℝ} (hc : c ≠ 0) :
    IsFirstDerivSBP (c • H) (c⁻¹ • D₁) := by
  rw [isFirstDerivSBP_iff] at h ⊢
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hc, one_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact h

/-- Reference Gauss–Lobatto–Legendre operators satisfy `IsFirstDerivSBP` for all `1 ≤ P`. -/
theorem isFirstDerivSBP_gll {P : ℕ} (hP : 1 ≤ P) :
    IsFirstDerivSBP (Matrix.diagonal (DiscontinuousGalerkin.gllRefWeights P)) (gllDiffMatrix P) :=
  IsFSBPOperator.isFirstDerivSBP (isFSBPOperator_gll hP)

/-- Physical Gauss–Lobatto–Legendre operators on `[a, b]` (`a < b`) satisfy `IsFirstDerivSBP`
with physical diagonal quadrature weights `((b - a) / 2) * gllRefWeights P i`. -/
theorem isFirstDerivSBP_gllPhys {P : ℕ} {a b : ℝ} (hP : 1 ≤ P) (hab : a < b) :
    IsFirstDerivSBP
      (Matrix.diagonal (fun i ↦ ((b - a) / 2) * DiscontinuousGalerkin.gllRefWeights P i))
      (DiscontinuousGalerkin.diffMatrix1D (DiscontinuousGalerkin.gllPhysNodes a b P)) := by
  have hdt : (b - a) / 2 ≠ 0 := by linarith
  have hnodes : DiscontinuousGalerkin.gllPhysNodes a b P =
      fun k ↦ (a + b) / 2 + ((b - a) / 2) * gllRefNodes P k := by
    ext k; simp only [gllRefNodes_apply, DiscontinuousGalerkin.gllPhysNodes_apply,
      DiscontinuousGalerkin.affineFromUnit_apply]; ring
  have hdiff : DiscontinuousGalerkin.diffMatrix1D (DiscontinuousGalerkin.gllPhysNodes a b P) =
      ((b - a) / 2)⁻¹ • gllDiffMatrix P := by
    rw [hnodes, gllDiffMatrix_def]
    exact DiscontinuousGalerkin.diffMatrix1D_affine (gllRefNodes P) hdt
  have hdiag : Matrix.diagonal (fun i ↦ ((b - a) / 2) * DiscontinuousGalerkin.gllRefWeights P i) =
      ((b - a) / 2) • Matrix.diagonal (DiscontinuousGalerkin.gllRefWeights P) := by
    ext i j; simp [Matrix.diagonal_apply]
  rw [hdiff, hdiag]; exact (isFirstDerivSBP_gll hP).scale hdt

/-- Physical `IsFirstDerivSBP` stated in terms of `DiscontinuousGalerkin.massMatrix1D`. -/
theorem isFirstDerivSBP_massMatrix1D_gllPhys {P : ℕ} {a b : ℝ} (hP : 1 ≤ P) (hab : a < b) :
    IsFirstDerivSBP
      (DiscontinuousGalerkin.massMatrix1D (b - a) (DiscontinuousGalerkin.gllRefWeights P))
      (DiscontinuousGalerkin.diffMatrix1D (DiscontinuousGalerkin.gllPhysNodes a b P)) := by
  rw [DiscontinuousGalerkin.massMatrix1D_eq_diagonal]; exact isFirstDerivSBP_gllPhys hP hab

/-- Left endpoint basis vector `e_l ∈ ℝ^m` selecting node `0`. -/
@[expose] def leftBoundaryVec (m : ℕ) : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 else 0
theorem leftBoundaryVec_def (m : ℕ) :
    leftBoundaryVec m = fun i ↦ if i.val = 0 then 1 else 0 := rfl
@[simp, grind =] theorem leftBoundaryVec_apply (m : ℕ) (i : Fin m) :
    leftBoundaryVec m i = if i.val = 0 then 1 else 0 := rfl

/-- Right endpoint basis vector `e_r ∈ ℝ^m` selecting node `m - 1`. -/
@[expose] def rightBoundaryVec (m : ℕ) : Fin m → ℝ := fun i ↦ if i.val = m - 1 then 1 else 0
theorem rightBoundaryVec_def (m : ℕ) :
    rightBoundaryVec m = fun i ↦ if i.val = m - 1 then 1 else 0 := rfl
@[simp, grind =] theorem rightBoundaryVec_apply (m : ℕ) (i : Fin m) :
    rightBoundaryVec m i = if i.val = m - 1 then 1 else 0 := rfl

/-- Row `0` of `boundaryRestriction m` equals `leftBoundaryVec m`. -/
theorem boundaryRestriction_row_zero (m : ℕ) :
    boundaryRestriction m 0 = leftBoundaryVec m := by ext j; simp [boundaryRestriction_apply]

/-- Row `1` of `boundaryRestriction m` equals `rightBoundaryVec m`. -/
theorem boundaryRestriction_row_one (m : ℕ) :
    boundaryRestriction m 1 = rightBoundaryVec m := by ext j; simp [boundaryRestriction_apply]

/-- Dot product with `leftBoundaryVec m` extracts `u ⟨0, hm⟩` for `0 < m`. -/
theorem dotProduct_leftBoundaryVec {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) :
    leftBoundaryVec m ⬝ᵥ u = u ⟨0, hm⟩ := by
  rw [dotProduct, Finset.sum_eq_single ⟨0, hm⟩] <;> simp +contextual [Fin.ext_iff]

/-- Dot product with `rightBoundaryVec m` extracts `u ⟨m - 1, _⟩` for `0 < m`. -/
theorem dotProduct_rightBoundaryVec {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ) :
    rightBoundaryVec m ⬝ᵥ u = u ⟨m - 1, by omega⟩ := by
  rw [dotProduct, Finset.sum_eq_single ⟨m - 1, by omega⟩] <;> simp +contextual [Fin.ext_iff]

/-- Rank-two outer-product identity for `2 ≤ m`:
`sbpBoundaryOp m = -(e_l e_lᵀ) + e_r e_rᵀ`. -/
theorem sbpBoundaryOp_eq_outer {m : ℕ} (hm : 2 ≤ m) :
    sbpBoundaryOp m =
      -(Matrix.vecMulVec (leftBoundaryVec m) (leftBoundaryVec m)) +
        Matrix.vecMulVec (rightBoundaryVec m) (rightBoundaryVec m) := by
  ext i j; have hm0 : m - 1 ≠ 0 := by omega
  rw [sbpBoundaryOp_apply_of_two_le hm, Matrix.add_apply, Matrix.neg_apply,
    Matrix.vecMulVec_apply, Matrix.vecMulVec_apply, leftBoundaryVec_apply,
    leftBoundaryVec_apply, rightBoundaryVec_apply, rightBoundaryVec_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i.val = 0
    · simp [hi0, hm0.symm]
    · by_cases him : i.val = m - 1 <;> simp [hi0, him, hm0]
  · have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte]
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · exact absurd (hi0.trans hj0.symm) hval
      · simp [hi0, hj0, hm0.symm]
    · by_cases him : i.val = m - 1
      · by_cases hjm : j.val = m - 1
        · exact absurd (him.trans hjm.symm) hval
        · simp [him, hjm, hm0]
      · simp [hi0, him]

end FirstDerivSBP

/-! ### 2. 2D Kronecker Tensor-Product Operators and Face Extraction Matrices -/

section TensorOperators

/-- Two-dimensional tensor-product differentiation operator along `ξ`: `D₁ ⊗ₖ I`. -/
@[expose] def tensorDξ {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := D₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
theorem tensorDξ_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    tensorDξ D₁ = D₁ ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := rfl
@[simp, grind =] theorem tensorDξ_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (ij kl : Fin m × Fin m) : tensorDξ D₁ ij kl = if ij.2 = kl.2 then D₁ ij.1 kl.1 else 0 := by
  rw [tensorDξ_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Action of `tensorDξ D₁` on a 2D grid vector along `ξ`-lines. -/
theorem tensorDξ_mulVec {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) :
    (tensorDξ D₁ *ᵥ u) ij = ∑ k : Fin m, D₁ ij.1 k * u (k, ij.2) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single ij.2] <;>
    first | exact Finset.sum_congr rfl fun k _ ↦ by simp |
      (intro l _ hl; exact Finset.sum_eq_zero fun k _ ↦ by simp [hl.symm]) |
      (intro hmem; exact absurd (Finset.mem_univ _) hmem)

/-- Transpose of `tensorDξ D₁` equals `tensorDξ D₁ᵀ`. -/
theorem tensorDξ_transpose {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    (tensorDξ D₁)ᵀ = tensorDξ D₁ᵀ := by ext ij kl; simp [eq_comm]

/-- Two-dimensional tensor-product differentiation operator along `η`: `I ⊗ₖ D₁`. -/
@[expose] def tensorDη {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ D₁
theorem tensorDη_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    tensorDη D₁ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ D₁ := rfl
@[simp, grind =] theorem tensorDη_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (ij kl : Fin m × Fin m) : tensorDη D₁ ij kl = if ij.1 = kl.1 then D₁ ij.2 kl.2 else 0 := by
  rw [tensorDη_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Action of `tensorDη D₁` on a 2D grid vector along `η`-lines. -/
theorem tensorDη_mulVec {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (u : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) :
    (tensorDη D₁ *ᵥ u) ij = ∑ l : Fin m, D₁ ij.2 l * u (ij.1, l) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single ij.1] <;>
    first | exact Finset.sum_congr rfl fun l _ ↦ by simp |
      (intro k _ hk; exact Finset.sum_eq_zero fun l _ ↦ by simp [hk.symm]) |
      (intro hmem; exact absurd (Finset.mem_univ _) hmem)

/-- Transpose of `tensorDη D₁` equals `tensorDη D₁ᵀ`. -/
theorem tensorDη_transpose {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    (tensorDη D₁)ᵀ = tensorDη D₁ᵀ := by ext ij kl; simp [eq_comm]

/-- Two-dimensional tensor-product norm matrix along `ξ`: `H ⊗ₖ I`. -/
@[expose] def tensorHξ {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := H ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)
theorem tensorHξ_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    tensorHξ H = H ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := rfl
@[simp, grind =] theorem tensorHξ_apply {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (ij kl : Fin m × Fin m) : tensorHξ H ij kl = if ij.2 = kl.2 then H ij.1 kl.1 else 0 := by
  rw [tensorHξ_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Diagonal form of `tensorHξ (Matrix.diagonal ω)`. -/
theorem tensorHξ_diagonal {m : ℕ} (ω : Fin m → ℝ) :
    tensorHξ (Matrix.diagonal ω) = Matrix.diagonal (fun ij : Fin m × Fin m ↦ ω ij.1) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [tensorHξ_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs with hjl hik <;> simp_all

/-- Transpose of `tensorHξ H` equals `tensorHξ Hᵀ`. -/
theorem tensorHξ_transpose {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (tensorHξ H)ᵀ = tensorHξ Hᵀ := by ext ij kl; simp [eq_comm]

/-- Two-dimensional tensor-product norm matrix along `η`: `I ⊗ₖ H`. -/
@[expose] def tensorHη {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ H
theorem tensorHη_def {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    tensorHη H = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ H := rfl
@[simp, grind =] theorem tensorHη_apply {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (ij kl : Fin m × Fin m) : tensorHη H ij kl = if ij.1 = kl.1 then H ij.2 kl.2 else 0 := by
  rw [tensorHη_def, Matrix.kronecker_apply, Matrix.one_apply]; split_ifs <;> simp

/-- Diagonal form of `tensorHη (Matrix.diagonal ω)`. -/
theorem tensorHη_diagonal {m : ℕ} (ω : Fin m → ℝ) :
    tensorHη (Matrix.diagonal ω) = Matrix.diagonal (fun ij : Fin m × Fin m ↦ ω ij.2) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [tensorHη_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs with hik hjl <;> simp_all

/-- Transpose of `tensorHη H` equals `tensorHη Hᵀ`. -/
theorem tensorHη_transpose {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    (tensorHη H)ᵀ = tensorHη Hᵀ := by ext ij kl; simp [eq_comm]

/-- Product of `tensorHξ H` and `tensorHη H'` equals `H ⊗ₖ H'`. -/
theorem tensorHξ_mul_tensorHη {m : ℕ} (H H' : Matrix (Fin m) (Fin m) ℝ) :
    tensorHξ H * tensorHη H' = H ⊗ₖ H' := by
  rw [tensorHξ_def, tensorHη_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Commutativity of `tensorHξ H` and `tensorHη H'`. -/
theorem tensorHξ_comm_tensorHη {m : ℕ} (H H' : Matrix (Fin m) (Fin m) ℝ) :
    tensorHξ H * tensorHη H' = tensorHη H' * tensorHξ H := by
  rw [tensorHξ_mul_tensorHη, tensorHη_def, tensorHξ_def, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- Commutativity of `tensorHη H` and `tensorDξ D₁`. -/
theorem tensorHη_comm_tensorDξ {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) :
    tensorHη H * tensorDξ D₁ = tensorDξ D₁ * tensorHη H := by
  rw [tensorHη_def, tensorDξ_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- Commutativity of `tensorHξ H` and `tensorDη D₁`. -/
theorem tensorHξ_comm_tensorDη {m : ℕ} (H D₁ : Matrix (Fin m) (Fin m) ℝ) :
    tensorHξ H * tensorDη D₁ = tensorDη D₁ * tensorHξ H := by
  rw [tensorHξ_def, tensorDη_def, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Equivalence `Fin 1 × Fin m ≃ Fin m` used to reindex Kronecker face operators. -/
@[expose] def finOneProdEquiv (m : ℕ) : Fin 1 × Fin m ≃ Fin m where
  toFun p := p.2
  invFun j := (0, j)
  left_inv p := Prod.ext (Fin.eq_zero p.1).symm rfl
  right_inv _ := rfl
@[simp, grind =] theorem finOneProdEquiv_apply (m : ℕ) (p : Fin 1 × Fin m) :
    finOneProdEquiv m p = p.2 := rfl
@[simp, grind =] theorem finOneProdEquiv_symm_apply (m : ℕ) (j : Fin m) :
    (finOneProdEquiv m).symm j = (0, j) := rfl

/-- Equivalence `Fin m × Fin 1 ≃ Fin m` used to reindex Kronecker face operators. -/
@[expose] def prodFinOneEquiv (m : ℕ) : Fin m × Fin 1 ≃ Fin m where
  toFun p := p.1
  invFun i := (i, 0)
  left_inv p := Prod.ext rfl (Fin.eq_zero p.2).symm
  right_inv _ := rfl
@[simp, grind =] theorem prodFinOneEquiv_apply (m : ℕ) (p : Fin m × Fin 1) :
    prodFinOneEquiv m p = p.1 := rfl
@[simp, grind =] theorem prodFinOneEquiv_symm_apply (m : ℕ) (i : Fin m) :
    (prodFinOneEquiv m).symm i = (i, 0) := rfl

/-- West face (`ξ = -1`, node `i = 0`) extraction matrix `Fin m → Fin m × Fin m → ℝ`. -/
@[expose] def faceWest (m : ℕ) : Matrix (Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun j kl ↦ if j = kl.2 ∧ kl.1.val = 0 then 1 else 0
theorem faceWest_def (m : ℕ) :
    faceWest m = Matrix.of fun j kl ↦ if j = kl.2 ∧ kl.1.val = 0 then 1 else 0 := rfl
@[simp, grind =] theorem faceWest_apply (m : ℕ) (j : Fin m) (kl : Fin m × Fin m) :
    faceWest m j kl = if j = kl.2 ∧ kl.1.val = 0 then 1 else 0 := rfl

/-- East face (`ξ = 1`, node `i = m - 1`) extraction matrix `Fin m → Fin m × Fin m → ℝ`. -/
@[expose] def faceEast (m : ℕ) : Matrix (Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun j kl ↦ if j = kl.2 ∧ kl.1.val = m - 1 then 1 else 0
theorem faceEast_def (m : ℕ) :
    faceEast m = Matrix.of fun j kl ↦ if j = kl.2 ∧ kl.1.val = m - 1 then 1 else 0 := rfl
@[simp, grind =] theorem faceEast_apply (m : ℕ) (j : Fin m) (kl : Fin m × Fin m) :
    faceEast m j kl = if j = kl.2 ∧ kl.1.val = m - 1 then 1 else 0 := rfl

/-- South face (`η = -1`, node `j = 0`) extraction matrix `Fin m → Fin m × Fin m → ℝ`. -/
@[expose] def faceSouth (m : ℕ) : Matrix (Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun i kl ↦ if i = kl.1 ∧ kl.2.val = 0 then 1 else 0
theorem faceSouth_def (m : ℕ) :
    faceSouth m = Matrix.of fun i kl ↦ if i = kl.1 ∧ kl.2.val = 0 then 1 else 0 := rfl
@[simp, grind =] theorem faceSouth_apply (m : ℕ) (i : Fin m) (kl : Fin m × Fin m) :
    faceSouth m i kl = if i = kl.1 ∧ kl.2.val = 0 then 1 else 0 := rfl

/-- North face (`η = 1`, node `j = m - 1`) extraction matrix `Fin m → Fin m × Fin m → ℝ`. -/
@[expose] def faceNorth (m : ℕ) : Matrix (Fin m) (Fin m × Fin m) ℝ :=
  Matrix.of fun i kl ↦ if i = kl.1 ∧ kl.2.val = m - 1 then 1 else 0
theorem faceNorth_def (m : ℕ) :
    faceNorth m = Matrix.of fun i kl ↦ if i = kl.1 ∧ kl.2.val = m - 1 then 1 else 0 := rfl
@[simp, grind =] theorem faceNorth_apply (m : ℕ) (i : Fin m) (kl : Fin m × Fin m) :
    faceNorth m i kl = if i = kl.1 ∧ kl.2.val = m - 1 then 1 else 0 := rfl

/-- Reindexed Kronecker-product characterization of `faceWest m` as `e_lᵀ ⊗ₖ I`. -/
theorem faceWest_eq_kronecker (m : ℕ) :
    faceWest m = Matrix.reindex (finOneProdEquiv m) (Equiv.refl (Fin m × Fin m))
      (Matrix.replicateRow (Fin 1) (leftBoundaryVec m) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  ext j ⟨k, l⟩; simp [faceWest_apply, Matrix.one_apply]
  by_cases hjl : j = l <;> by_cases hk : k.val = 0 <;> simp [hjl, hk]

/-- Reindexed Kronecker-product characterization of `faceEast m` as `e_rᵀ ⊗ₖ I`. -/
theorem faceEast_eq_kronecker (m : ℕ) :
    faceEast m = Matrix.reindex (finOneProdEquiv m) (Equiv.refl (Fin m × Fin m))
      (Matrix.replicateRow (Fin 1) (rightBoundaryVec m) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  ext j ⟨k, l⟩; simp [faceEast_apply, Matrix.one_apply]
  by_cases hjl : j = l <;> by_cases hk : k.val = m - 1 <;> simp [hjl, hk]

/-- Reindexed Kronecker-product characterization of `faceSouth m` as `I ⊗ₖ e_lᵀ`. -/
theorem faceSouth_eq_kronecker (m : ℕ) :
    faceSouth m = Matrix.reindex (prodFinOneEquiv m) (Equiv.refl (Fin m × Fin m))
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (leftBoundaryVec m)) := by
  ext i ⟨k, l⟩; simp [faceSouth_apply, Matrix.one_apply]
  by_cases hik : i = k <;> by_cases hl : l.val = 0 <;> simp [hik, hl]

/-- Reindexed Kronecker-product characterization of `faceNorth m` as `I ⊗ₖ e_rᵀ`. -/
theorem faceNorth_eq_kronecker (m : ℕ) :
    faceNorth m = Matrix.reindex (prodFinOneEquiv m) (Equiv.refl (Fin m × Fin m))
      ((1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (rightBoundaryVec m)) := by
  ext i ⟨k, l⟩; simp [faceNorth_apply, Matrix.one_apply]
  by_cases hik : i = k <;> by_cases hl : l.val = m - 1 <;> simp [hik, hl]

private lemma faceXi_mulVec {m : ℕ} {c : ℕ} (hc : c < m) (u : Fin m × Fin m → ℝ) (j : Fin m) :
    (Matrix.of (fun (j' : Fin m) (kl : Fin m × Fin m) ↦
        if j' = kl.2 ∧ kl.1.val = c then (1 : ℝ) else 0) *ᵥ u) j = u (⟨c, hc⟩, j) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro k _ hk; simp [Fin.val_ne_of_ne hk]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma faceEta_mulVec {m : ℕ} {c : ℕ} (hc : c < m) (u : Fin m × Fin m → ℝ) (i : Fin m) :
    (Matrix.of (fun (i' : Fin m) (kl : Fin m × Fin m) ↦
        if i' = kl.1 ∧ kl.2.val = c then (1 : ℝ) else 0) *ᵥ u) i = u (i, ⟨c, hc⟩) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro l _ hl; simp [Fin.val_ne_of_ne hl]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Action of `faceWest m` on a 2D grid vector restricts to `i = 0`. -/
theorem faceWest_mulVec {m : ℕ} (hm : 0 < m) (u : Fin m × Fin m → ℝ) (j : Fin m) :
    (faceWest m *ᵥ u) j = u (⟨0, hm⟩, j) := faceXi_mulVec hm u j

/-- Action of `faceEast m` on a 2D grid vector restricts to `i = m - 1`. -/
theorem faceEast_mulVec {m : ℕ} (hm : 0 < m) (u : Fin m × Fin m → ℝ) (j : Fin m) :
    (faceEast m *ᵥ u) j = u (⟨m - 1, by omega⟩, j) := faceXi_mulVec (by omega) u j

/-- Action of `faceSouth m` on a 2D grid vector restricts to `j = 0`. -/
theorem faceSouth_mulVec {m : ℕ} (hm : 0 < m) (u : Fin m × Fin m → ℝ) (i : Fin m) :
    (faceSouth m *ᵥ u) i = u (i, ⟨0, hm⟩) := faceEta_mulVec hm u i

/-- Action of `faceNorth m` on a 2D grid vector restricts to `j = m - 1`. -/
theorem faceNorth_mulVec {m : ℕ} (hm : 0 < m) (u : Fin m × Fin m → ℝ) (i : Fin m) :
    (faceNorth m *ᵥ u) i = u (i, ⟨m - 1, by omega⟩) := faceEta_mulVec (by omega) u i

private lemma faceXi_transpose_mul_faceXi {m : ℕ} (c : ℕ) (v : Fin m → ℝ)
    (hv : ∀ i : Fin m, v i = if i.val = c then 1 else 0) :
    (Matrix.of fun (j : Fin m) (kl : Fin m × Fin m) ↦
        if j = kl.2 ∧ kl.1.val = c then (1 : ℝ) else 0)ᵀ *
      Matrix.of (fun (j : Fin m) (kl : Fin m × Fin m) ↦
        if j = kl.2 ∧ kl.1.val = c then (1 : ℝ) else 0) =
      Matrix.vecMulVec v v ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply, hv, Matrix.one_apply, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hjl : j = l <;> by_cases hi : i.val = c <;> by_cases hk : k.val =
      c <;> simp [hjl, hi, hk]

private lemma faceEta_transpose_mul_faceEta {m : ℕ} (c : ℕ) (v : Fin m → ℝ)
    (hv : ∀ i : Fin m, v i = if i.val = c then 1 else 0) :
    (Matrix.of fun (i : Fin m) (kl : Fin m × Fin m) ↦
        if i = kl.1 ∧ kl.2.val = c then (1 : ℝ) else 0)ᵀ *
      Matrix.of (fun (i : Fin m) (kl : Fin m × Fin m) ↦
        if i = kl.1 ∧ kl.2.val = c then (1 : ℝ) else 0) =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.vecMulVec v v := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.kronecker_apply,
    Matrix.vecMulVec_apply, hv, Matrix.one_apply, ite_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hik : i = k <;> by_cases hj : j.val = c <;> by_cases hl : l.val =
      c <;> simp [hik, hj, hl]

private lemma faceWest_transpose_mul_faceWest (m : ℕ) : (faceWest m)ᵀ * faceWest m =
    Matrix.vecMulVec (leftBoundaryVec m) (leftBoundaryVec m) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℝ) :=
  faceXi_transpose_mul_faceXi 0 (leftBoundaryVec m) (leftBoundaryVec_apply m)

private lemma faceEast_transpose_mul_faceEast (m : ℕ) : (faceEast m)ᵀ * faceEast m =
    Matrix.vecMulVec (rightBoundaryVec m) (rightBoundaryVec m) ⊗ₖ
      (1 : Matrix (Fin m) (Fin m) ℝ) :=
  faceXi_transpose_mul_faceXi (m - 1) (rightBoundaryVec m) (rightBoundaryVec_apply m)

private lemma faceSouth_transpose_mul_faceSouth (m : ℕ) : (faceSouth m)ᵀ * faceSouth m =
    (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ Matrix.vecMulVec (leftBoundaryVec m) (leftBoundaryVec m) :=
  faceEta_transpose_mul_faceEta 0 (leftBoundaryVec m) (leftBoundaryVec_apply m)

private lemma faceNorth_transpose_mul_faceNorth (m : ℕ) : (faceNorth m)ᵀ * faceNorth m =
    (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ
      Matrix.vecMulVec (rightBoundaryVec m) (rightBoundaryVec m) :=
  faceEta_transpose_mul_faceEta (m - 1) (rightBoundaryVec m) (rightBoundaryVec_apply m)

/-- Two-dimensional SBP identity in the `ξ`-direction for `2 ≤ m`:
`H_ξ D_ξ + D_ξᵀ H_ξ = -E_wᵀ E_w + E_eᵀ E_e`. -/
theorem tensorHξ_mul_tensorDξ_add_of_sbp {m : ℕ} {ω : Fin m → ℝ}
    {D₁ : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hsbp : IsFirstDerivSBP (Matrix.diagonal ω) D₁) :
    tensorHξ (Matrix.diagonal ω) * tensorDξ D₁ +
        (tensorDξ D₁)ᵀ * tensorHξ (Matrix.diagonal ω) =
      -(faceWest m)ᵀ * faceWest m + (faceEast m)ᵀ * faceEast m := by
  have h1 : tensorHξ (Matrix.diagonal ω) * tensorDξ D₁ =
      (Matrix.diagonal ω * D₁) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [tensorHξ_def, tensorDξ_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h2 : (tensorDξ D₁)ᵀ * tensorHξ (Matrix.diagonal ω) =
      (D₁ᵀ * Matrix.diagonal ω) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [tensorDξ_transpose, tensorDξ_def, tensorHξ_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [h1, h2, ← Matrix.add_kronecker, hsbp, sbpBoundaryOp_eq_outer hm, Matrix.add_kronecker,
    Matrix.neg_mul, faceWest_transpose_mul_faceWest, faceEast_transpose_mul_faceEast]
  ext ij kl; simp

/-- Two-dimensional SBP identity in the `η`-direction for `2 ≤ m`:
`H_η D_η + D_ηᵀ H_η = -E_sᵀ E_s + E_nᵀ E_n`. -/
theorem tensorHη_mul_tensorDη_add_of_sbp {m : ℕ} {ω : Fin m → ℝ}
    {D₁ : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hsbp : IsFirstDerivSBP (Matrix.diagonal ω) D₁) :
    tensorHη (Matrix.diagonal ω) * tensorDη D₁ +
        (tensorDη D₁)ᵀ * tensorHη (Matrix.diagonal ω) =
      -(faceSouth m)ᵀ * faceSouth m + (faceNorth m)ᵀ * faceNorth m := by
  have h1 : tensorHη (Matrix.diagonal ω) * tensorDη D₁ =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (Matrix.diagonal ω * D₁) := by
    rw [tensorHη_def, tensorDη_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have h2 : (tensorDη D₁)ᵀ * tensorHη (Matrix.diagonal ω) =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ (D₁ᵀ * Matrix.diagonal ω) := by
    rw [tensorDη_transpose, tensorDη_def, tensorHη_def, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [h1, h2, ← Matrix.kronecker_add, hsbp, sbpBoundaryOp_eq_outer hm, Matrix.kronecker_add,
    Matrix.neg_mul, faceSouth_transpose_mul_faceSouth, faceNorth_transpose_mul_faceNorth]
  ext ij kl; simp

private lemma faceXi_mul_tensorHη {m : ℕ} (c : ℕ) (H : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.of fun (j : Fin m) (kl : Fin m × Fin m) ↦
        if j = kl.2 ∧ kl.1.val = c then (1 : ℝ) else 0) * tensorHη H =
      H * Matrix.of fun (j : Fin m) (kl : Fin m × Fin m) ↦
        if j = kl.2 ∧ kl.1.val = c then (1 : ℝ) else 0 := by
  ext j ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single j, Finset.sum_eq_single l]
    · by_cases hk : k.val = c <;> simp [hk]
    · intro r _ hr; simp [hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma faceEta_mul_tensorHξ {m : ℕ} (c : ℕ) (H : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.of fun (i : Fin m) (kl : Fin m × Fin m) ↦
        if i = kl.1 ∧ kl.2.val = c then (1 : ℝ) else 0) * tensorHξ H =
      H * Matrix.of fun (i : Fin m) (kl : Fin m × Fin m) ↦
        if i = kl.1 ∧ kl.2.val = c then (1 : ℝ) else 0 := by
  ext i ⟨k, l⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single i, Finset.sum_eq_single k]
    · by_cases hl : l.val = c <;> simp [hl]
    · intro r _ hr; simp [hr]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro a _ ha; simp [ha.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro b _ hb; exact Finset.sum_eq_zero fun a _ ↦ by simp [hb]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Commutation of West face extraction with `η`-norm operators: `E_w H_η = H E_w`. -/
theorem faceWest_mul_tensorHη {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    faceWest m * tensorHη H = H * faceWest m := faceXi_mul_tensorHη 0 H

/-- Commutation of East face extraction with `η`-norm operators: `E_e H_η = H E_e`. -/
theorem faceEast_mul_tensorHη {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    faceEast m * tensorHη H = H * faceEast m := faceXi_mul_tensorHη (m - 1) H

/-- Commutation of South face extraction with `ξ`-norm operators: `E_s H_ξ = H E_s`. -/
theorem faceSouth_mul_tensorHξ {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    faceSouth m * tensorHξ H = H * faceSouth m := faceEta_mul_tensorHξ 0 H

/-- Commutation of North face extraction with `ξ`-norm operators: `E_n H_ξ = H E_n`. -/
theorem faceNorth_mul_tensorHξ {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) :
    faceNorth m * tensorHξ H = H * faceNorth m := faceEta_mul_tensorHξ (m - 1) H

/-- Commutation of West face extraction with `D_η`: `E_w D_η = D₁ E_w`. -/
theorem faceWest_mul_tensorDη {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    faceWest m * tensorDη D₁ = D₁ * faceWest m := faceWest_mul_tensorHη D₁

/-- Commutation of East face extraction with `D_η`: `E_e D_η = D₁ E_e`. -/
theorem faceEast_mul_tensorDη {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    faceEast m * tensorDη D₁ = D₁ * faceEast m := faceEast_mul_tensorHη D₁

/-- Commutation of South face extraction with `D_ξ`: `E_s D_ξ = D₁ E_s`. -/
theorem faceSouth_mul_tensorDξ {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    faceSouth m * tensorDξ D₁ = D₁ * faceSouth m := faceSouth_mul_tensorHξ D₁

/-- Commutation of North face extraction with `D_ξ`: `E_n D_ξ = D₁ E_n`. -/
theorem faceNorth_mul_tensorDξ {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) :
    faceNorth m * tensorDξ D₁ = D₁ * faceNorth m := faceNorth_mul_tensorHξ D₁

end TensorOperators

/-! ### 3. Line-by-Line Variable-Coefficient Second Derivatives -/

section LineSecondDeriv

/-- Line-by-line variable-coefficient second derivative in `ξ`: along each fixed `η`-line `j`,
applies `D₁ * Matrix.diagonal (fun k ↦ b (k, j)) * D₁`. -/
@[expose] def lineSecondDerivXi {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m × Fin m → ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := Matrix.of fun ij kl ↦
  if ij.2 = kl.2 then (D₁ * Matrix.diagonal (fun r ↦ b (r, ij.2)) * D₁) ij.1 kl.1 else 0
theorem lineSecondDerivXi_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m × Fin m → ℝ) :
    lineSecondDerivXi D₁ b = Matrix.of fun ij kl ↦
      if ij.2 = kl.2 then (D₁ * Matrix.diagonal (fun r ↦ b (r, ij.2)) * D₁) ij.1 kl.1 else 0 := rfl
@[simp, grind =] theorem lineSecondDerivXi_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m × Fin m → ℝ) (ij kl : Fin m × Fin m) : lineSecondDerivXi D₁ b ij kl =
    if ij.2 = kl.2 then (D₁ * Matrix.diagonal (fun r ↦ b (r, ij.2)) * D₁) ij.1 kl.1 else 0 := rfl

/-- Line-by-line variable-coefficient second derivative in `η`: along each fixed `ξ`-line `i`,
applies `D₁ * Matrix.diagonal (fun s ↦ b (i, s)) * D₁`. -/
@[expose] def lineSecondDerivEta {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m × Fin m → ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := Matrix.of fun ij kl ↦
  if ij.1 = kl.1 then (D₁ * Matrix.diagonal (fun s ↦ b (ij.1, s)) * D₁) ij.2 kl.2 else 0
theorem lineSecondDerivEta_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m × Fin m → ℝ) :
    lineSecondDerivEta D₁ b = Matrix.of fun ij kl ↦
      if ij.1 = kl.1 then (D₁ * Matrix.diagonal (fun s ↦ b (ij.1, s)) * D₁) ij.2 kl.2 else 0 := rfl
@[simp, grind =] theorem lineSecondDerivEta_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m × Fin m → ℝ) (ij kl : Fin m × Fin m) : lineSecondDerivEta D₁ b ij kl =
    if ij.1 = kl.1 then (D₁ * Matrix.diagonal (fun s ↦ b (ij.1, s)) * D₁) ij.2 kl.2 else 0 := rfl

/-- Factorization of `lineSecondDerivXi D₁ b` as `D_ξ * diag(b) * D_ξ`. -/
theorem lineSecondDerivXi_eq {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m × Fin m → ℝ) :
    lineSecondDerivXi D₁ b = tensorDξ D₁ * Matrix.diagonal b * tensorDξ D₁ := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [lineSecondDerivXi_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, tensorDξ_apply]; symm
  rw [Fintype.sum_prod_type_right, Finset.sum_eq_single j]
  · by_cases hjl : j = l
    · subst hjl; simp
    · simp [hjl]
  · intro s _ hs; exact Finset.sum_eq_zero fun r _ ↦ by simp [hs.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Factorization of `lineSecondDerivEta D₁ b` as `D_η * diag(b) * D_η`. -/
theorem lineSecondDerivEta_eq {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (b : Fin m × Fin m → ℝ) :
    lineSecondDerivEta D₁ b = tensorDη D₁ * Matrix.diagonal b * tensorDη D₁ := by
  ext ⟨i, j⟩ ⟨k, l⟩; rw [lineSecondDerivEta_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, tensorDη_apply]; symm
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [hr.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

end LineSecondDeriv

/-! ### 4. Curvilinear Metrics, Operators, and Single-Block Green's First Identity -/

section CurvilinearBlock

/-- Discrete metric derivative `X_ξ = D_ξ x`. -/
@[expose] def metricXξ {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x : Fin m × Fin m → ℝ) :
    Fin m × Fin m → ℝ := tensorDξ D₁ *ᵥ x
theorem metricXξ_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x : Fin m × Fin m → ℝ) :
    metricXξ D₁ x = tensorDξ D₁ *ᵥ x := rfl
@[grind =] theorem metricXξ_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x : Fin m × Fin m → ℝ)
    (ij : Fin m × Fin m) : metricXξ D₁ x ij = (tensorDξ D₁ *ᵥ x) ij := rfl

/-- Discrete metric derivative `X_η = D_η x`. -/
@[expose] def metricXη {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x : Fin m × Fin m → ℝ) :
    Fin m × Fin m → ℝ := tensorDη D₁ *ᵥ x
theorem metricXη_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x : Fin m × Fin m → ℝ) :
    metricXη D₁ x = tensorDη D₁ *ᵥ x := rfl
@[grind =] theorem metricXη_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x : Fin m × Fin m → ℝ)
    (ij : Fin m × Fin m) : metricXη D₁ x ij = (tensorDη D₁ *ᵥ x) ij := rfl

/-- Discrete metric derivative `Y_ξ = D_ξ y`. -/
@[expose] def metricYξ {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m × Fin m → ℝ) :
    Fin m × Fin m → ℝ := tensorDξ D₁ *ᵥ y
theorem metricYξ_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m × Fin m → ℝ) :
    metricYξ D₁ y = tensorDξ D₁ *ᵥ y := rfl
@[grind =] theorem metricYξ_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m × Fin m → ℝ)
    (ij : Fin m × Fin m) : metricYξ D₁ y ij = (tensorDξ D₁ *ᵥ y) ij := rfl

/-- Discrete metric derivative `Y_η = D_η y`. -/
@[expose] def metricYη {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m × Fin m → ℝ) :
    Fin m × Fin m → ℝ := tensorDη D₁ *ᵥ y
theorem metricYη_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m × Fin m → ℝ) :
    metricYη D₁ y = tensorDη D₁ *ᵥ y := rfl
@[grind =] theorem metricYη_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (y : Fin m × Fin m → ℝ)
    (ij : Fin m × Fin m) : metricYη D₁ y ij = (tensorDη D₁ *ᵥ y) ij := rfl

/-- Discrete coordinate Jacobian determinant `J = X_ξ Y_η - X_η Y_ξ`. -/
@[expose] def metricJacobian {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    Fin m × Fin m → ℝ :=
  fun ij ↦ metricXξ D₁ x ij * metricYη D₁ y ij - metricXη D₁ x ij * metricYξ D₁ y ij
theorem metricJacobian_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    metricJacobian D₁ x y = fun ij ↦
      metricXξ D₁ x ij * metricYη D₁ y ij - metricXη D₁ x ij * metricYξ D₁ y ij := rfl
@[simp, grind =] theorem metricJacobian_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) : metricJacobian D₁ x y ij =
    metricXξ D₁ x ij * metricYη D₁ y ij - metricXη D₁ x ij * metricYξ D₁ y ij := rfl

/-- Contravariant metric coefficient `α₁ = (X_η ^ 2 + Y_η ^ 2) / J`. -/
@[expose] noncomputable def metricAlpha1 {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Fin m × Fin m → ℝ :=
  fun ij ↦ ((metricXη D₁ x ij) ^ 2 + (metricYη D₁ y ij) ^ 2) / metricJacobian D₁ x y ij
theorem metricAlpha1_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    metricAlpha1 D₁ x y = fun ij ↦
      ((metricXη D₁ x ij) ^ 2 + (metricYη D₁ y ij) ^ 2) / metricJacobian D₁ x y ij := rfl
@[grind =] theorem metricAlpha1_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) : metricAlpha1 D₁ x y ij =
    ((metricXη D₁ x ij) ^ 2 + (metricYη D₁ y ij) ^ 2) / metricJacobian D₁ x y ij := rfl

/-- Off-diagonal contravariant metric coefficient `β = -(X_ξ X_η + Y_ξ Y_η) / J`. -/
@[expose] noncomputable def metricBeta {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Fin m × Fin m → ℝ :=
  fun ij ↦ -((metricXξ D₁ x ij * metricXη D₁ x ij + metricYξ D₁ y ij * metricYη D₁ y ij) /
    metricJacobian D₁ x y ij)
theorem metricBeta_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    metricBeta D₁ x y = fun ij ↦
      -((metricXξ D₁ x ij * metricXη D₁ x ij + metricYξ D₁ y ij * metricYη D₁ y ij) /
        metricJacobian D₁ x y ij) := rfl
@[grind =] theorem metricBeta_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) : metricBeta D₁ x y ij =
    -((metricXξ D₁ x ij * metricXη D₁ x ij + metricYξ D₁ y ij * metricYη D₁ y ij) /
      metricJacobian D₁ x y ij) := rfl

/-- Contravariant metric coefficient `α₂ = (X_ξ ^ 2 + Y_ξ ^ 2) / J`. -/
@[expose] noncomputable def metricAlpha2 {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Fin m × Fin m → ℝ :=
  fun ij ↦ ((metricXξ D₁ x ij) ^ 2 + (metricYξ D₁ y ij) ^ 2) / metricJacobian D₁ x y ij
theorem metricAlpha2_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    metricAlpha2 D₁ x y = fun ij ↦
      ((metricXξ D₁ x ij) ^ 2 + (metricYξ D₁ y ij) ^ 2) / metricJacobian D₁ x y ij := rfl
@[grind =] theorem metricAlpha2_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) : metricAlpha2 D₁ x y ij =
    ((metricXξ D₁ x ij) ^ 2 + (metricYξ D₁ y ij) ^ 2) / metricJacobian D₁ x y ij := rfl

/-- Tangential boundary metric scale `W₁ = √(X_ξ ^ 2 + Y_ξ ^ 2)` along constant-`η` faces. -/
@[expose] noncomputable def boundaryScale1 {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Fin m × Fin m → ℝ :=
  fun ij ↦ Real.sqrt ((metricXξ D₁ x ij) ^ 2 + (metricYξ D₁ y ij) ^ 2)
theorem boundaryScale1_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    boundaryScale1 D₁ x y = fun ij ↦
      Real.sqrt ((metricXξ D₁ x ij) ^ 2 + (metricYξ D₁ y ij) ^ 2) := rfl
@[simp, grind =] theorem boundaryScale1_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) :
    boundaryScale1 D₁ x y ij = Real.sqrt ((metricXξ D₁ x ij) ^ 2 + (metricYξ D₁ y ij) ^ 2) := rfl

/-- Tangential boundary metric scale `W₂ = √(X_η ^ 2 + Y_η ^ 2)` along constant-`ξ` faces. -/
@[expose] noncomputable def boundaryScale2 {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Fin m × Fin m → ℝ :=
  fun ij ↦ Real.sqrt ((metricXη D₁ x ij) ^ 2 + (metricYη D₁ y ij) ^ 2)
theorem boundaryScale2_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    boundaryScale2 D₁ x y = fun ij ↦
      Real.sqrt ((metricXη D₁ x ij) ^ 2 + (metricYη D₁ y ij) ^ 2) := rfl
@[simp, grind =] theorem boundaryScale2_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij : Fin m × Fin m) :
    boundaryScale2 D₁ x y ij = Real.sqrt ((metricXη D₁ x ij) ^ 2 + (metricYη D₁ y ij) ^ 2) := rfl

/-- Strict positivity of `boundaryScale1` whenever the Jacobian is nonzero. -/
theorem boundaryScale1_pos_of_jacobian_ne_zero {m : ℕ} {D₁ : Matrix (Fin m) (Fin m) ℝ}
    {x y : Fin m × Fin m → ℝ} {ij : Fin m × Fin m} (hJ : metricJacobian D₁ x y ij ≠ 0) :
    0 < boundaryScale1 D₁ x y ij := by
  rw [boundaryScale1_apply, Real.sqrt_pos]; by_contra hle
  have hsq : (metricXξ D₁ x ij) ^ 2 + (metricYξ D₁ y ij) ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle) (by positivity)
  exact hJ (by rw [metricJacobian_apply, show metricXξ D₁ x ij = 0 by nlinarith [hsq],
    show metricYξ D₁ y ij = 0 by nlinarith [hsq]]; ring)

/-- Strict positivity of `boundaryScale2` whenever the Jacobian is nonzero. -/
theorem boundaryScale2_pos_of_jacobian_ne_zero {m : ℕ} {D₁ : Matrix (Fin m) (Fin m) ℝ}
    {x y : Fin m × Fin m → ℝ} {ij : Fin m × Fin m} (hJ : metricJacobian D₁ x y ij ≠ 0) :
    0 < boundaryScale2 D₁ x y ij := by
  rw [boundaryScale2_apply, Real.sqrt_pos]; by_contra hle
  have hsq : (metricXη D₁ x ij) ^ 2 + (metricYη D₁ y ij) ^ 2 = 0 :=
    le_antisymm (not_lt.mp hle) (by positivity)
  exact hJ (by rw [metricJacobian_apply, show metricXη D₁ x ij = 0 by nlinarith [hsq],
    show metricYη D₁ y ij = 0 by nlinarith [hsq]]; ring)

/-- Physical `x`-derivative matrix `D_x = J⁻¹ (Y_η D_ξ - Y_ξ D_η)`. -/
@[expose] noncomputable def physDx {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.diagonal (fun ij ↦ (metricJacobian D₁ x y ij)⁻¹) *
    (Matrix.diagonal (metricYη D₁ y) * tensorDξ D₁ - Matrix.diagonal (metricYξ D₁ y) * tensorDη D₁)
theorem physDx_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    physDx D₁ x y = Matrix.diagonal (fun ij ↦ (metricJacobian D₁ x y ij)⁻¹) *
      (Matrix.diagonal (metricYη D₁ y) * tensorDξ D₁ -
        Matrix.diagonal (metricYξ D₁ y) * tensorDη D₁) := rfl
@[grind =] theorem physDx_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij kl : Fin m × Fin m) : physDx D₁ x y ij kl =
    (metricJacobian D₁ x y ij)⁻¹ *
      (metricYη D₁ y ij * tensorDξ D₁ ij kl - metricYξ D₁ y ij * tensorDη D₁ ij kl) := by
  rw [physDx_def, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]

/-- Nodal evaluation of `physDx D₁ x y *ᵥ u`. -/
theorem physDx_mulVec {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y u : Fin m × Fin m → ℝ)
    (ij : Fin m × Fin m) : (physDx D₁ x y *ᵥ u) ij = (metricJacobian D₁ x y ij)⁻¹ *
    (metricYη D₁ y ij * (tensorDξ D₁ *ᵥ u) ij - metricYξ D₁ y ij * (tensorDη D₁ *ᵥ u) ij) := by
  rw [physDx_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.sub_mulVec,
    Pi.sub_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]

/-- Physical `y`-derivative matrix `D_y = J⁻¹ (X_ξ D_η - X_η D_ξ)`. -/
@[expose] noncomputable def physDy {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.diagonal (fun ij ↦ (metricJacobian D₁ x y ij)⁻¹) *
    (Matrix.diagonal (metricXξ D₁ x) * tensorDη D₁ - Matrix.diagonal (metricXη D₁ x) * tensorDξ D₁)
theorem physDy_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    physDy D₁ x y = Matrix.diagonal (fun ij ↦ (metricJacobian D₁ x y ij)⁻¹) *
      (Matrix.diagonal (metricXξ D₁ x) * tensorDη D₁ -
        Matrix.diagonal (metricXη D₁ x) * tensorDξ D₁) := rfl
@[grind =] theorem physDy_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij kl : Fin m × Fin m) : physDy D₁ x y ij kl =
    (metricJacobian D₁ x y ij)⁻¹ *
      (metricXξ D₁ x ij * tensorDη D₁ ij kl - metricXη D₁ x ij * tensorDξ D₁ ij kl) := by
  rw [physDy_def, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.diagonal_mul]

/-- Nodal evaluation of `physDy D₁ x y *ᵥ u`. -/
theorem physDy_mulVec {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y u : Fin m × Fin m → ℝ)
    (ij : Fin m × Fin m) : (physDy D₁ x y *ᵥ u) ij = (metricJacobian D₁ x y ij)⁻¹ *
    (metricXξ D₁ x ij * (tensorDη D₁ *ᵥ u) ij - metricXη D₁ x ij * (tensorDξ D₁ *ᵥ u) ij) := by
  rw [physDy_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.sub_mulVec,
    Pi.sub_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]

/-- Physical `x`-derivative of `x` equals `1` when the Jacobian is nonzero. -/
theorem physDx_mulVec_x {m : ℕ} {D₁ : Matrix (Fin m) (Fin m) ℝ} {x y : Fin m × Fin m → ℝ}
    (hJ : ∀ ij, metricJacobian D₁ x y ij ≠ 0) : physDx D₁ x y *ᵥ x = fun _ ↦ 1 := by
  ext ij; rw [physDx_mulVec, ← metricXξ_def, ← metricXη_def]
  rw [show metricYη D₁ y ij * metricXξ D₁ x ij - metricYξ D₁ y ij * metricXη D₁ x ij =
    metricJacobian D₁ x y ij by rw [metricJacobian_apply]; ring, inv_mul_cancel₀ (hJ ij)]

/-- Physical `x`-derivative of `y` vanishes identically. -/
theorem physDx_mulVec_y {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    physDx D₁ x y *ᵥ y = 0 := by
  ext ij; rw [physDx_mulVec, ← metricYξ_def, ← metricYη_def]
  simp only [Pi.zero_apply, mul_comm (metricYη D₁ y ij), sub_self, mul_zero]

/-- Physical `y`-derivative of `x` vanishes identically. -/
theorem physDy_mulVec_x {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    physDy D₁ x y *ᵥ x = 0 := by
  ext ij; rw [physDy_mulVec, ← metricXξ_def, ← metricXη_def]
  simp only [Pi.zero_apply, mul_comm (metricXξ D₁ x ij), sub_self, mul_zero]

/-- Physical `y`-derivative of `y` equals `1` when the Jacobian is nonzero. -/
theorem physDy_mulVec_y {m : ℕ} {D₁ : Matrix (Fin m) (Fin m) ℝ} {x y : Fin m × Fin m → ℝ}
    (hJ : ∀ ij, metricJacobian D₁ x y ij ≠ 0) : physDy D₁ x y *ᵥ y = fun _ ↦ 1 := by
  ext ij; rw [physDy_mulVec, ← metricYξ_def, ← metricYη_def]
  rw [show metricXξ D₁ x ij * metricYη D₁ y ij - metricXη D₁ x ij * metricYξ D₁ y ij =
    metricJacobian D₁ x y ij from rfl, inv_mul_cancel₀ (hJ ij)]

/-- Curvilinear discrete Laplacian operator:
`J⁻¹ (D_ξ diag(α₁) D_ξ + D_ξ diag(β) D_η + D_η diag(β) D_ξ + D_η diag(α₂) D_η)`. -/
@[expose] noncomputable def physLaplacian {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.diagonal (fun ij ↦ (metricJacobian D₁ x y ij)⁻¹) *
    (lineSecondDerivXi D₁ (metricAlpha1 D₁ x y) +
      tensorDξ D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDη D₁ +
      tensorDη D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDξ D₁ +
      lineSecondDerivEta D₁ (metricAlpha2 D₁ x y))
theorem physLaplacian_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    physLaplacian D₁ x y = Matrix.diagonal (fun ij ↦ (metricJacobian D₁ x y ij)⁻¹) *
      (lineSecondDerivXi D₁ (metricAlpha1 D₁ x y) +
        tensorDξ D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDη D₁ +
        tensorDη D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDξ D₁ +
        lineSecondDerivEta D₁ (metricAlpha2 D₁ x y)) := rfl
@[grind =] theorem physLaplacian_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (ij kl : Fin m × Fin m) : physLaplacian D₁ x y ij kl =
    (metricJacobian D₁ x y ij)⁻¹ * (lineSecondDerivXi D₁ (metricAlpha1 D₁ x y) ij kl +
      (tensorDξ D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDη D₁) ij kl +
      (tensorDη D₁ * Matrix.diagonal (metricBeta D₁ x y) * tensorDξ D₁) ij kl +
      lineSecondDerivEta D₁ (metricAlpha2 D₁ x y) ij kl) := by
  rw [physLaplacian_def, Matrix.diagonal_mul]; simp only [Matrix.add_apply]

/-- Physical volume quadrature norm matrix `diag(ω_i ω_j J_{i,j})`. -/
@[expose] def physVolumeNorm {m : ℕ} (ω : Fin m → ℝ) (J : Fin m × Fin m → ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  Matrix.diagonal (fun ij ↦ ω ij.1 * ω ij.2 * J ij)
theorem physVolumeNorm_def {m : ℕ} (ω : Fin m → ℝ) (J : Fin m × Fin m → ℝ) :
    physVolumeNorm ω J = Matrix.diagonal (fun ij ↦ ω ij.1 * ω ij.2 * J ij) := rfl
@[simp, grind =] theorem physVolumeNorm_apply {m : ℕ} (ω : Fin m → ℝ) (J : Fin m × Fin m → ℝ)
    (ij kl : Fin m × Fin m) :
    physVolumeNorm ω J ij kl = if ij = kl then ω ij.1 * ω ij.2 * J ij else 0 := by
  rw [physVolumeNorm_def, Matrix.diagonal_apply]

/-- Factorization `physVolumeNorm ω J = tensorHξ (diag ω) * tensorHη (diag ω) * diag J`. -/
theorem physVolumeNorm_eq_kronecker {m : ℕ} (ω : Fin m → ℝ) (J : Fin m × Fin m → ℝ) :
    physVolumeNorm ω J =
      tensorHξ (Matrix.diagonal ω) * tensorHη (Matrix.diagonal ω) * Matrix.diagonal J := by
  rw [tensorHξ_mul_tensorHη, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul_diagonal]; rfl

/-- Symmetry of the physical volume norm matrix. -/
theorem physVolumeNorm_isSymm {m : ℕ} (ω : Fin m → ℝ) (J : Fin m × Fin m → ℝ) :
    (physVolumeNorm ω J).IsSymm := Matrix.isSymm_diagonal _

/-- Positive definiteness of `physVolumeNorm ω J` for positive weights and Jacobians. -/
theorem physVolumeNorm_posDef {m : ℕ} {ω : Fin m → ℝ} {J : Fin m × Fin m → ℝ}
    (hω : ∀ i, 0 < ω i) (hJ : ∀ ij, 0 < J ij) : (physVolumeNorm ω J).PosDef := by
  rw [physVolumeNorm_def, Matrix.posDef_diagonal_iff]
  exact fun ij ↦ mul_pos (mul_pos (hω ij.1) (hω ij.2)) (hJ ij)

/-- West face physical boundary quadrature norm matrix `diag(ω_j W₂(0, j))`. -/
@[expose] noncomputable def faceNormWest {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j ↦ ω j * (faceWest m *ᵥ boundaryScale2 D₁ x y) j)
theorem faceNormWest_def {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : faceNormWest ω D₁ x y =
    Matrix.diagonal (fun j ↦ ω j * (faceWest m *ᵥ boundaryScale2 D₁ x y) j) := rfl
@[simp, grind =] theorem faceNormWest_apply {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (j k : Fin m) : faceNormWest ω D₁ x y j k =
    if j = k then ω j * (faceWest m *ᵥ boundaryScale2 D₁ x y) j else 0 := by
  rw [faceNormWest_def, Matrix.diagonal_apply]

/-- East face physical boundary quadrature norm matrix `diag(ω_j W₂(m - 1, j))`. -/
@[expose] noncomputable def faceNormEast {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j ↦ ω j * (faceEast m *ᵥ boundaryScale2 D₁ x y) j)
theorem faceNormEast_def {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : faceNormEast ω D₁ x y =
    Matrix.diagonal (fun j ↦ ω j * (faceEast m *ᵥ boundaryScale2 D₁ x y) j) := rfl
@[simp, grind =] theorem faceNormEast_apply {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (j k : Fin m) : faceNormEast ω D₁ x y j k =
    if j = k then ω j * (faceEast m *ᵥ boundaryScale2 D₁ x y) j else 0 := by
  rw [faceNormEast_def, Matrix.diagonal_apply]

/-- South face physical boundary quadrature norm matrix `diag(ω_i W₁(i, 0))`. -/
@[expose] noncomputable def faceNormSouth {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ ω i * (faceSouth m *ᵥ boundaryScale1 D₁ x y) i)
theorem faceNormSouth_def {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : faceNormSouth ω D₁ x y =
    Matrix.diagonal (fun i ↦ ω i * (faceSouth m *ᵥ boundaryScale1 D₁ x y) i) := rfl
@[simp, grind =] theorem faceNormSouth_apply {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (i k : Fin m) : faceNormSouth ω D₁ x y i k =
    if i = k then ω i * (faceSouth m *ᵥ boundaryScale1 D₁ x y) i else 0 := by
  rw [faceNormSouth_def, Matrix.diagonal_apply]

/-- North face physical boundary quadrature norm matrix `diag(ω_i W₁(i, m - 1))`. -/
@[expose] noncomputable def faceNormNorth {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ ω i * (faceNorth m *ᵥ boundaryScale1 D₁ x y) i)
theorem faceNormNorth_def {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : faceNormNorth ω D₁ x y =
    Matrix.diagonal (fun i ↦ ω i * (faceNorth m *ᵥ boundaryScale1 D₁ x y) i) := rfl
@[simp, grind =] theorem faceNormNorth_apply {m : ℕ} (ω : Fin m → ℝ) (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (i k : Fin m) : faceNormNorth ω D₁ x y i k =
    if i = k then ω i * (faceNorth m *ᵥ boundaryScale1 D₁ x y) i else 0 := by
  rw [faceNormNorth_def, Matrix.diagonal_apply]

/-- West face outward normal derivative operator using unit normal `n_w = W₂⁻¹ (-Y_η, X_η)`. -/
@[expose] noncomputable def normalDerivWest {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ := faceWest m *
  (Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * (-metricYη D₁ y ij)) * physDx D₁ x y +
    Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * metricXη D₁ x ij) * physDy D₁ x y)
theorem normalDerivWest_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    normalDerivWest D₁ x y = faceWest m *
      (Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * (-metricYη D₁ y ij)) *
          physDx D₁ x y +
        Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * metricXη D₁ x ij) *
          physDy D₁ x y) := rfl
@[grind =] theorem normalDerivWest_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (j : Fin m) (kl : Fin m × Fin m) :
    normalDerivWest D₁ x y j kl = ∑ ab : Fin m × Fin m, faceWest m j ab *
      ((boundaryScale2 D₁ x y ab)⁻¹ * (-metricYη D₁ y ab) * physDx D₁ x y ab kl +
        (boundaryScale2 D₁ x y ab)⁻¹ * metricXη D₁ x ab * physDy D₁ x y ab kl) := by
  rw [normalDerivWest_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_; simp only [Matrix.add_apply, Matrix.diagonal_mul]

/-- East face outward normal derivative operator using unit normal `n_e = W₂⁻¹ (Y_η, -X_η)`. -/
@[expose] noncomputable def normalDerivEast {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ := faceEast m *
  (Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * metricYη D₁ y ij) * physDx D₁ x y +
    Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * (-metricXη D₁ x ij)) *
      physDy D₁ x y)
theorem normalDerivEast_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    normalDerivEast D₁ x y = faceEast m *
      (Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * metricYη D₁ y ij) *
          physDx D₁ x y +
        Matrix.diagonal (fun ij ↦ (boundaryScale2 D₁ x y ij)⁻¹ * (-metricXη D₁ x ij)) *
          physDy D₁ x y) := rfl
@[grind =] theorem normalDerivEast_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (j : Fin m) (kl : Fin m × Fin m) :
    normalDerivEast D₁ x y j kl = ∑ ab : Fin m × Fin m, faceEast m j ab *
      ((boundaryScale2 D₁ x y ab)⁻¹ * metricYη D₁ y ab * physDx D₁ x y ab kl +
        (boundaryScale2 D₁ x y ab)⁻¹ * (-metricXη D₁ x ab) * physDy D₁ x y ab kl) := by
  rw [normalDerivEast_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_; simp only [Matrix.add_apply, Matrix.diagonal_mul]

/-- South face outward normal derivative operator using unit normal `n_s = W₁⁻¹ (Y_ξ, -X_ξ)`. -/
@[expose] noncomputable def normalDerivSouth {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ := faceSouth m *
  (Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * metricYξ D₁ y ij) * physDx D₁ x y +
    Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * (-metricXξ D₁ x ij)) * physDy D₁ x y)
theorem normalDerivSouth_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    normalDerivSouth D₁ x y = faceSouth m *
      (Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * metricYξ D₁ y ij) *
          physDx D₁ x y +
        Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * (-metricXξ D₁ x ij)) *
          physDy D₁ x y) := rfl
@[grind =] theorem normalDerivSouth_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (i : Fin m) (kl : Fin m × Fin m) :
    normalDerivSouth D₁ x y i kl = ∑ ab : Fin m × Fin m, faceSouth m i ab *
      ((boundaryScale1 D₁ x y ab)⁻¹ * metricYξ D₁ y ab * physDx D₁ x y ab kl +
        (boundaryScale1 D₁ x y ab)⁻¹ * (-metricXξ D₁ x ab) * physDy D₁ x y ab kl) := by
  rw [normalDerivSouth_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_; simp only [Matrix.add_apply, Matrix.diagonal_mul]

/-- North face outward normal derivative operator using unit normal `n_n = W₁⁻¹ (-Y_ξ, X_ξ)`. -/
@[expose] noncomputable def normalDerivNorth {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ := faceNorth m *
  (Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * (-metricYξ D₁ y ij)) *
      physDx D₁ x y +
    Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * metricXξ D₁ x ij) * physDy D₁ x y)
theorem normalDerivNorth_def {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m × Fin m → ℝ) :
    normalDerivNorth D₁ x y = faceNorth m *
      (Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * (-metricYξ D₁ y ij)) *
          physDx D₁ x y +
        Matrix.diagonal (fun ij ↦ (boundaryScale1 D₁ x y ij)⁻¹ * metricXξ D₁ x ij) *
          physDy D₁ x y) := rfl
@[grind =] theorem normalDerivNorth_apply {m : ℕ} (D₁ : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m × Fin m → ℝ) (i : Fin m) (kl : Fin m × Fin m) :
    normalDerivNorth D₁ x y i kl = ∑ ab : Fin m × Fin m, faceNorth m i ab *
      ((boundaryScale1 D₁ x y ab)⁻¹ * (-metricYξ D₁ y ab) * physDx D₁ x y ab kl +
        (boundaryScale1 D₁ x y ab)⁻¹ * metricXξ D₁ x ab * physDy D₁ x y ab kl) := by
  rw [normalDerivNorth_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_; simp only [Matrix.add_apply, Matrix.diagonal_mul]

private lemma normalDerivWest_mulVec {m : ℕ} (hm : 0 < m)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y v : Fin m × Fin m → ℝ) (j : Fin m) :
    (normalDerivWest D₁ x y *ᵥ v) j =
      (boundaryScale2 D₁ x y (⟨0, hm⟩, j))⁻¹ * (-metricYη D₁ y (⟨0, hm⟩, j)) *
          (physDx D₁ x y *ᵥ v) (⟨0, hm⟩, j) +
        (boundaryScale2 D₁ x y (⟨0, hm⟩, j))⁻¹ * metricXη D₁ x (⟨0, hm⟩, j) *
          (physDy D₁ x y *ᵥ v) (⟨0, hm⟩, j) := by
  rw [normalDerivWest_def, ← Matrix.mulVec_mulVec, faceWest_mulVec hm, Matrix.add_mulVec,
    Pi.add_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]

private lemma normalDerivEast_mulVec {m : ℕ} (hm : 0 < m)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y v : Fin m × Fin m → ℝ) (j : Fin m) :
    (normalDerivEast D₁ x y *ᵥ v) j =
      (boundaryScale2 D₁ x y (⟨m - 1, by omega⟩, j))⁻¹ * metricYη D₁ y (⟨m - 1, by omega⟩, j) *
          (physDx D₁ x y *ᵥ v) (⟨m - 1, by omega⟩, j) +
        (boundaryScale2 D₁ x y (⟨m - 1, by omega⟩, j))⁻¹ *
            (-metricXη D₁ x (⟨m - 1, by omega⟩, j)) *
          (physDy D₁ x y *ᵥ v) (⟨m - 1, by omega⟩, j) := by
  rw [normalDerivEast_def, ← Matrix.mulVec_mulVec, faceEast_mulVec hm, Matrix.add_mulVec,
    Pi.add_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]

private lemma normalDerivSouth_mulVec {m : ℕ} (hm : 0 < m)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y v : Fin m × Fin m → ℝ) (i : Fin m) :
    (normalDerivSouth D₁ x y *ᵥ v) i =
      (boundaryScale1 D₁ x y (i, ⟨0, hm⟩))⁻¹ * metricYξ D₁ y (i, ⟨0, hm⟩) *
          (physDx D₁ x y *ᵥ v) (i, ⟨0, hm⟩) +
        (boundaryScale1 D₁ x y (i, ⟨0, hm⟩))⁻¹ * (-metricXξ D₁ x (i, ⟨0, hm⟩)) *
          (physDy D₁ x y *ᵥ v) (i, ⟨0, hm⟩) := by
  rw [normalDerivSouth_def, ← Matrix.mulVec_mulVec, faceSouth_mulVec hm, Matrix.add_mulVec,
    Pi.add_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]

private lemma normalDerivNorth_mulVec {m : ℕ} (hm : 0 < m)
    (D₁ : Matrix (Fin m) (Fin m) ℝ) (x y v : Fin m × Fin m → ℝ) (i : Fin m) :
    (normalDerivNorth D₁ x y *ᵥ v) i =
      (boundaryScale1 D₁ x y (i, ⟨m - 1, by omega⟩))⁻¹ *
          (-metricYξ D₁ y (i, ⟨m - 1, by omega⟩)) * (physDx D₁ x y *ᵥ v) (i, ⟨m - 1, by omega⟩) +
        (boundaryScale1 D₁ x y (i, ⟨m - 1, by omega⟩))⁻¹ * metricXξ D₁ x (i, ⟨m - 1, by omega⟩) *
          (physDy D₁ x y *ᵥ v) (i, ⟨m - 1, by omega⟩) := by
  rw [normalDerivNorth_def, ← Matrix.mulVec_mulVec, faceNorth_mulVec hm, Matrix.add_mulVec,
    Pi.add_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal,
    Matrix.mulVec_diagonal]

private lemma dotProduct_H2_sbp_mulVec {m : ℕ}
    {H₁ H₂ D : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ}
    {L R : Matrix (Fin m) (Fin m × Fin m) ℝ} {Hf : Matrix (Fin m) (Fin m) ℝ}
    (hsbp : H₁ * D + Dᵀ * H₁ = -Lᵀ * L + Rᵀ * R) (hH₂_symm : H₂ᵀ = H₂)
    (hHf_symm : Hfᵀ = Hf) (hH₁₂ : H₁ * H₂ = H₂ * H₁) (hH₂D : H₂ * D = D * H₂)
    (hLH₂ : L * H₂ = Hf * L) (hRH₂ : R * H₂ = Hf * R) (u w : Fin m × Fin m → ℝ) :
    u ⬝ᵥ ((H₁ * H₂ * D) *ᵥ w) =
      -((D *ᵥ u) ⬝ᵥ ((H₁ * H₂) *ᵥ w)) - (L *ᵥ u) ⬝ᵥ (Hf *ᵥ (L *ᵥ w)) +
        (R *ᵥ u) ⬝ᵥ (Hf *ᵥ (R *ᵥ w)) := by
  have hH₁D : H₁ * D = -Dᵀ * H₁ - Lᵀ * L + Rᵀ * R := by
    ext ij kl; have h := congr_fun (congr_fun hsbp ij) kl
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_mul, Matrix.neg_apply] at h ⊢
    linarith
  have hH₂_DT : H₂ * Dᵀ = Dᵀ * H₂ := by
    have h := congrArg Matrix.transpose hH₂D
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hH₂_symm] at h; exact h.symm
  have hH₂_L : H₂ * Lᵀ = Lᵀ * Hf := by
    have h := congrArg Matrix.transpose hLH₂
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hH₂_symm, hHf_symm] at h; exact h
  have hH₂_R : H₂ * Rᵀ = Rᵀ * Hf := by
    have h := congrArg Matrix.transpose hRH₂
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hH₂_symm, hHf_symm] at h; exact h
  have hmat : H₁ * H₂ * D = -(Dᵀ * (H₁ * H₂)) - Lᵀ * Hf * L + Rᵀ * Hf * R := by
    calc H₁ * H₂ * D = H₂ * (H₁ * D) := by rw [hH₁₂, Matrix.mul_assoc]
      _ = -(H₂ * Dᵀ * H₁) - (H₂ * Lᵀ) * L + (H₂ * Rᵀ) * R := by
          rw [hH₁D]; simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]
      _ = -(Dᵀ * (H₁ * H₂)) - Lᵀ * Hf * L + Rᵀ * Hf * R := by
          rw [hH₂_DT, Matrix.mul_assoc Dᵀ H₂ H₁, ← hH₁₂, hH₂_L, hH₂_R]
  have hF : ∀ (F : Matrix (Fin m) (Fin m × Fin m) ℝ) (v' : Fin m × Fin m → ℝ),
      u ⬝ᵥ ((Fᵀ * Hf * F) *ᵥ v') = (F *ᵥ u) ⬝ᵥ (Hf *ᵥ (F *ᵥ v')) := fun F v' ↦ by
    rw [Matrix.mul_assoc Fᵀ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hv1 : u ⬝ᵥ ((Dᵀ * (H₁ * H₂)) *ᵥ w) = (D *ᵥ u) ⬝ᵥ ((H₁ * H₂) *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hmat, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_neg, hF L w, hF R w, hv1]

private lemma dotProduct_H2_Dξ_mulVec {m : ℕ} {ω : Fin m → ℝ}
    {D₁ : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hsbp : IsFirstDerivSBP (Matrix.diagonal ω) D₁) (u w : Fin m × Fin m → ℝ) :
    u ⬝ᵥ ((tensorHξ (Matrix.diagonal ω) * tensorHη (Matrix.diagonal ω) * tensorDξ D₁) *ᵥ w) =
      -((tensorDξ D₁ *ᵥ u) ⬝ᵥ
          ((tensorHξ (Matrix.diagonal ω) * tensorHη (Matrix.diagonal ω)) *ᵥ w)) -
        (faceWest m *ᵥ u) ⬝ᵥ (Matrix.diagonal ω *ᵥ (faceWest m *ᵥ w)) +
        (faceEast m *ᵥ u) ⬝ᵥ (Matrix.diagonal ω *ᵥ (faceEast m *ᵥ w)) :=
  dotProduct_H2_sbp_mulVec (tensorHξ_mul_tensorDξ_add_of_sbp hm hsbp)
    (by rw [tensorHη_transpose, Matrix.diagonal_transpose]) (Matrix.diagonal_transpose ω)
    (tensorHξ_comm_tensorHη (Matrix.diagonal ω) (Matrix.diagonal ω))
    (tensorHη_comm_tensorDξ (Matrix.diagonal ω) D₁)
    (faceWest_mul_tensorHη (Matrix.diagonal ω)) (faceEast_mul_tensorHη (Matrix.diagonal ω)) u w

private lemma dotProduct_H2_Dη_mulVec {m : ℕ} {ω : Fin m → ℝ}
    {D₁ : Matrix (Fin m) (Fin m) ℝ} (hm : 2 ≤ m)
    (hsbp : IsFirstDerivSBP (Matrix.diagonal ω) D₁) (u w : Fin m × Fin m → ℝ) :
    u ⬝ᵥ ((tensorHξ (Matrix.diagonal ω) * tensorHη (Matrix.diagonal ω) * tensorDη D₁) *ᵥ w) =
      -((tensorDη D₁ *ᵥ u) ⬝ᵥ
          ((tensorHξ (Matrix.diagonal ω) * tensorHη (Matrix.diagonal ω)) *ᵥ w)) -
        (faceSouth m *ᵥ u) ⬝ᵥ (Matrix.diagonal ω *ᵥ (faceSouth m *ᵥ w)) +
        (faceNorth m *ᵥ u) ⬝ᵥ (Matrix.diagonal ω *ᵥ (faceNorth m *ᵥ w)) := by
  have h := dotProduct_H2_sbp_mulVec (tensorHη_mul_tensorDη_add_of_sbp hm hsbp)
    (by rw [tensorHξ_transpose, Matrix.diagonal_transpose]) (Matrix.diagonal_transpose ω)
    (tensorHξ_comm_tensorHη (Matrix.diagonal ω) (Matrix.diagonal ω)).symm
    (tensorHξ_comm_tensorDη (Matrix.diagonal ω) D₁)
    (faceSouth_mul_tensorHξ (Matrix.diagonal ω)) (faceNorth_mul_tensorHξ (Matrix.diagonal ω)) u w
  rwa [← tensorHξ_comm_tensorHη] at h

/-- **Single-block curvilinear discrete Green's first identity** (`2 ≤ m`):
for a diagonal 1D SBP operator `(diag ω, D₁)` and curvilinear coordinate map `(x, y)` with
positive Jacobian `J > 0` at every node,
`uᵀ (H_phys L_phys v) = -(D_x u)ᵀ H_phys (D_x v) - (D_y u)ᵀ H_phys (D_y v) + ∑_f trace_f`. -/
theorem curvilinear_discrete_greens_first {m : ℕ} {D₁ : Matrix (Fin m) (Fin m) ℝ}
    {ω : Fin m → ℝ} {x y : Fin m × Fin m → ℝ} (hm : 2 ≤ m)
    (hsbp : IsFirstDerivSBP (Matrix.diagonal ω) D₁)
    (hJ : ∀ ij, 0 < metricJacobian D₁ x y ij) (u v : Fin m × Fin m → ℝ) :
    u ⬝ᵥ (physVolumeNorm ω (metricJacobian D₁ x y) *ᵥ (physLaplacian D₁ x y *ᵥ v)) =
      -((physDx D₁ x y *ᵥ u) ⬝ᵥ
          (physVolumeNorm ω (metricJacobian D₁ x y) *ᵥ (physDx D₁ x y *ᵥ v))) -
        ((physDy D₁ x y *ᵥ u) ⬝ᵥ
          (physVolumeNorm ω (metricJacobian D₁ x y) *ᵥ (physDy D₁ x y *ᵥ v))) +
        ((faceWest m *ᵥ u) ⬝ᵥ (faceNormWest ω D₁ x y *ᵥ (normalDerivWest D₁ x y *ᵥ v)) +
          (faceEast m *ᵥ u) ⬝ᵥ (faceNormEast ω D₁ x y *ᵥ (normalDerivEast D₁ x y *ᵥ v)) +
          (faceSouth m *ᵥ u) ⬝ᵥ (faceNormSouth ω D₁ x y *ᵥ (normalDerivSouth D₁ x y *ᵥ v)) +
          (faceNorth m *ᵥ u) ⬝ᵥ (faceNormNorth ω D₁ x y *ᵥ (normalDerivNorth D₁ x y *ᵥ v))) := by
  have hm0 : 0 < m := by omega
  set J := metricJacobian D₁ x y; set α₁ := metricAlpha1 D₁ x y
  set β := metricBeta D₁ x y; set α₂ := metricAlpha2 D₁ x y
  set Hξ := tensorHξ (Matrix.diagonal ω); set Hη := tensorHη (Matrix.diagonal ω); set H2 := Hξ * Hη
  set Dξ := tensorDξ D₁; set Dη := tensorDη D₁
  have hH2_diag : H2 = Matrix.diagonal (fun ij : Fin m × Fin m ↦ ω ij.1 * ω ij.2) := by
    rw [show H2 = Hξ * Hη from rfl, show Hξ = tensorHξ (Matrix.diagonal ω) from rfl,
      show Hη = tensorHη (Matrix.diagonal ω) from rfl, tensorHξ_mul_tensorHη,
      Matrix.diagonal_kronecker_diagonal]
  have hJ_mul : Matrix.diagonal J * Matrix.diagonal (fun ij ↦ (J ij)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext ij kl
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · exact mul_inv_cancel₀ (hJ ij).ne'
    · rfl
  have hLHS_simp : physVolumeNorm ω J * physLaplacian D₁ x y =
      H2 * (Dξ * Matrix.diagonal α₁ * Dξ + Dξ * Matrix.diagonal β * Dη +
        Dη * Matrix.diagonal β * Dξ + Dη * Matrix.diagonal α₂ * Dη) := by
    rw [physVolumeNorm_eq_kronecker, physLaplacian_def, lineSecondDerivXi_eq,
      lineSecondDerivEta_eq, Matrix.mul_assoc H2 (Matrix.diagonal J),
      ← Matrix.mul_assoc (Matrix.diagonal J), hJ_mul, Matrix.one_mul]
  have hLHS_split : u ⬝ᵥ (physVolumeNorm ω J *ᵥ (physLaplacian D₁ x y *ᵥ v)) =
      u ⬝ᵥ ((H2 * Dξ) *ᵥ (Matrix.diagonal α₁ *ᵥ (Dξ *ᵥ v))) +
        u ⬝ᵥ ((H2 * Dξ) *ᵥ (Matrix.diagonal β *ᵥ (Dη *ᵥ v))) +
        u ⬝ᵥ ((H2 * Dη) *ᵥ (Matrix.diagonal β *ᵥ (Dξ *ᵥ v))) +
        u ⬝ᵥ ((H2 * Dη) *ᵥ (Matrix.diagonal α₂ *ᵥ (Dη *ᵥ v))) := by
    rw [Matrix.mulVec_mulVec, hLHS_simp]
    simp only [Matrix.mul_add, Matrix.add_mulVec, dotProduct_add, Matrix.mul_assoc,
      Matrix.mulVec_mulVec]
  rw [hLHS_split, dotProduct_H2_Dξ_mulVec hm hsbp, dotProduct_H2_Dξ_mulVec hm hsbp,
    dotProduct_H2_Dη_mulVec hm hsbp, dotProduct_H2_Dη_mulVec hm hsbp]
  have hvol : -((Dξ *ᵥ u) ⬝ᵥ (H2 *ᵥ (Matrix.diagonal α₁ *ᵥ (Dξ *ᵥ v)))) -
        (Dξ *ᵥ u) ⬝ᵥ (H2 *ᵥ (Matrix.diagonal β *ᵥ (Dη *ᵥ v))) -
        (Dη *ᵥ u) ⬝ᵥ (H2 *ᵥ (Matrix.diagonal β *ᵥ (Dξ *ᵥ v))) -
        (Dη *ᵥ u) ⬝ᵥ (H2 *ᵥ (Matrix.diagonal α₂ *ᵥ (Dη *ᵥ v))) =
      -((physDx D₁ x y *ᵥ u) ⬝ᵥ (physVolumeNorm ω J *ᵥ (physDx D₁ x y *ᵥ v))) -
        ((physDy D₁ x y *ᵥ u) ⬝ᵥ (physVolumeNorm ω J *ᵥ (physDy D₁ x y *ᵥ v))) := by
    simp only [dotProduct, hH2_diag, physVolumeNorm_def, Matrix.mulVec_diagonal,
      physDx_mulVec, physDy_mulVec, sub_eq_add_neg, ← neg_add, neg_inj, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hJne : J ij ≠ 0 := (hJ ij).ne'
    dsimp only [α₁, β, α₂, J]; rw [metricAlpha1_apply, metricBeta_apply, metricAlpha2_apply]
    field_simp [hJne]; ring
  have hwest : -((faceWest m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceWest m *ᵥ (Matrix.diagonal α₁ *ᵥ (Dξ *ᵥ v))))) -
        (faceWest m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceWest m *ᵥ (Matrix.diagonal β *ᵥ (Dη *ᵥ v)))) =
      (faceWest m *ᵥ u) ⬝ᵥ (faceNormWest ω D₁ x y *ᵥ (normalDerivWest D₁ x y *ᵥ v)) := by
    simp only [dotProduct, faceNormWest_def, Matrix.mulVec_diagonal, faceWest_mulVec hm0,
      normalDerivWest_mulVec hm0, physDx_mulVec, physDy_mulVec, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hJne : J (⟨0, hm0⟩, j) ≠ 0 := (hJ _).ne'
    have hWne : boundaryScale2 D₁ x y (⟨0, hm0⟩, j) ≠ 0 :=
      (boundaryScale2_pos_of_jacobian_ne_zero hJne).ne'
    dsimp only [α₁, β, J]; rw [metricAlpha1_apply, metricBeta_apply]; field_simp [hJne, hWne]; ring
  have heast : (faceEast m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceEast m *ᵥ (Matrix.diagonal α₁ *ᵥ (Dξ *ᵥ v)))) +
        (faceEast m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceEast m *ᵥ (Matrix.diagonal β *ᵥ (Dη *ᵥ v)))) =
      (faceEast m *ᵥ u) ⬝ᵥ (faceNormEast ω D₁ x y *ᵥ (normalDerivEast D₁ x y *ᵥ v)) := by
    simp only [dotProduct, faceNormEast_def, Matrix.mulVec_diagonal, faceEast_mulVec hm0,
      normalDerivEast_mulVec hm0, physDx_mulVec, physDy_mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hJne : J (⟨m - 1, by omega⟩, j) ≠ 0 := (hJ _).ne'
    have hWne : boundaryScale2 D₁ x y (⟨m - 1, by omega⟩, j) ≠ 0 :=
      (boundaryScale2_pos_of_jacobian_ne_zero hJne).ne'
    dsimp only [α₁, β, J]; rw [metricAlpha1_apply, metricBeta_apply]; field_simp [hJne, hWne]; ring
  have hsouth : -((faceSouth m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceSouth m *ᵥ (Matrix.diagonal β *ᵥ (Dξ *ᵥ v))))) -
        (faceSouth m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceSouth m *ᵥ (Matrix.diagonal α₂ *ᵥ (Dη *ᵥ v)))) =
      (faceSouth m *ᵥ u) ⬝ᵥ (faceNormSouth ω D₁ x y *ᵥ (normalDerivSouth D₁ x y *ᵥ v)) := by
    simp only [dotProduct, faceNormSouth_def, Matrix.mulVec_diagonal, faceSouth_mulVec hm0,
      normalDerivSouth_mulVec hm0, physDx_mulVec, physDy_mulVec, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hJne : J (i, ⟨0, hm0⟩) ≠ 0 := (hJ _).ne'
    have hWne : boundaryScale1 D₁ x y (i, ⟨0, hm0⟩) ≠ 0 :=
      (boundaryScale1_pos_of_jacobian_ne_zero hJne).ne'
    dsimp only [α₂, β, J]; rw [metricAlpha2_apply, metricBeta_apply]; field_simp [hJne, hWne]; ring
  have hnorth : (faceNorth m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceNorth m *ᵥ (Matrix.diagonal β *ᵥ (Dξ *ᵥ v)))) +
        (faceNorth m *ᵥ u) ⬝ᵥ
          (Matrix.diagonal ω *ᵥ (faceNorth m *ᵥ (Matrix.diagonal α₂ *ᵥ (Dη *ᵥ v)))) =
      (faceNorth m *ᵥ u) ⬝ᵥ (faceNormNorth ω D₁ x y *ᵥ (normalDerivNorth D₁ x y *ᵥ v)) := by
    simp only [dotProduct, faceNormNorth_def, Matrix.mulVec_diagonal, faceNorth_mulVec hm0,
      normalDerivNorth_mulVec hm0, physDx_mulVec, physDy_mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hJne : J (i, ⟨m - 1, by omega⟩) ≠ 0 := (hJ _).ne'
    have hWne : boundaryScale1 D₁ x y (i, ⟨m - 1, by omega⟩) ≠ 0 :=
      (boundaryScale1_pos_of_jacobian_ne_zero hJne).ne'
    dsimp only [α₂, β, J]; rw [metricAlpha2_apply, metricBeta_apply]; field_simp [hJne, hWne]; ring
  linarith [hvol, hwest, heast, hsouth, hnorth]

/-- Pure-data geometric and SBP operator bundle for a single curvilinear `m × m` block. -/
@[ext] structure CurvilinearBlock (m : ℕ) where
  /-- One-dimensional SBP differentiation matrix on `Fin m`. -/
  D₁ : Matrix (Fin m) (Fin m) ℝ
  /-- One-dimensional diagonal quadrature weights on `Fin m`. -/
  ω : Fin m → ℝ
  /-- Nodal `x`-coordinates on `Fin m × Fin m`. -/
  x : Fin m × Fin m → ℝ
  /-- Nodal `y`-coordinates on `Fin m × Fin m`. -/
  y : Fin m × Fin m → ℝ

/-- Jacobian determinant of a `CurvilinearBlock m`. -/
@[expose] def CurvilinearBlock.jacobian {m : ℕ} (B : CurvilinearBlock m) : Fin m × Fin m → ℝ :=
  metricJacobian B.D₁ B.x B.y
theorem CurvilinearBlock.jacobian_def {m : ℕ} (B : CurvilinearBlock m) :
    B.jacobian = metricJacobian B.D₁ B.x B.y := rfl
@[simp, grind =] theorem CurvilinearBlock.jacobian_apply {m : ℕ} (B : CurvilinearBlock m)
    (ij : Fin m × Fin m) : B.jacobian ij = metricJacobian B.D₁ B.x B.y ij := rfl

/-- Physical volume norm matrix of a `CurvilinearBlock m`. -/
@[expose] def CurvilinearBlock.volumeNorm {m : ℕ} (B : CurvilinearBlock m) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ := physVolumeNorm B.ω B.jacobian
theorem CurvilinearBlock.volumeNorm_def {m : ℕ} (B : CurvilinearBlock m) :
    B.volumeNorm = physVolumeNorm B.ω B.jacobian := rfl
@[simp, grind =] theorem CurvilinearBlock.volumeNorm_apply {m : ℕ} (B : CurvilinearBlock m)
    (ij kl : Fin m × Fin m) :
    B.volumeNorm ij kl = if ij = kl then B.ω ij.1 * B.ω ij.2 * B.jacobian ij else 0 :=
  physVolumeNorm_apply B.ω B.jacobian ij kl

/-- Positive definiteness of `B.volumeNorm` when all weights and Jacobians are positive. -/
theorem CurvilinearBlock.volumeNorm_posDef {m : ℕ} (B : CurvilinearBlock m)
    (hω : ∀ i, 0 < B.ω i) (hJ : ∀ ij, 0 < B.jacobian ij) : B.volumeNorm.PosDef :=
  physVolumeNorm_posDef hω hJ

/-- Discrete Green's first identity packaged on `CurvilinearBlock m`. -/
theorem CurvilinearBlock.discrete_greens_first {m : ℕ} (B : CurvilinearBlock m)
    (hm : 2 ≤ m) (hsbp : IsFirstDerivSBP (Matrix.diagonal B.ω) B.D₁)
    (hJ : ∀ ij, 0 < B.jacobian ij) (u v : Fin m × Fin m → ℝ) :
    u ⬝ᵥ (B.volumeNorm *ᵥ (physLaplacian B.D₁ B.x B.y *ᵥ v)) =
      -((physDx B.D₁ B.x B.y *ᵥ u) ⬝ᵥ (B.volumeNorm *ᵥ (physDx B.D₁ B.x B.y *ᵥ v))) -
        ((physDy B.D₁ B.x B.y *ᵥ u) ⬝ᵥ (B.volumeNorm *ᵥ (physDy B.D₁ B.x B.y *ᵥ v))) +
        ((faceWest m *ᵥ u) ⬝ᵥ
            (faceNormWest B.ω B.D₁ B.x B.y *ᵥ (normalDerivWest B.D₁ B.x B.y *ᵥ v)) +
          (faceEast m *ᵥ u) ⬝ᵥ
            (faceNormEast B.ω B.D₁ B.x B.y *ᵥ (normalDerivEast B.D₁ B.x B.y *ᵥ v)) +
          (faceSouth m *ᵥ u) ⬝ᵥ
            (faceNormSouth B.ω B.D₁ B.x B.y *ᵥ (normalDerivSouth B.D₁ B.x B.y *ᵥ v)) +
          (faceNorth m *ᵥ u) ⬝ᵥ
            (faceNormNorth B.ω B.D₁ B.x B.y *ᵥ (normalDerivNorth B.D₁ B.x B.y *ᵥ v))) :=
  curvilinear_discrete_greens_first hm hsbp hJ u v
end CurvilinearBlock

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/
section Witnesses
open scoped Polynomial

/-- Nodal `x`-coordinates for `(ξ, η) ↦ (ξ + (1/10) * ξ * η, η)` on the `P = 2` (`m = 3`) GLL
grid. -/
@[expose] noncomputable def shearedQuadX : Fin 3 × Fin 3 → ℝ :=
  fun ij ↦ gllRefNodes 2 ij.1 + (1 / 10 : ℝ) * gllRefNodes 2 ij.1 * gllRefNodes 2 ij.2
theorem shearedQuadX_def : shearedQuadX =
    fun ij ↦ gllRefNodes 2 ij.1 + (1 / 10 : ℝ) * gllRefNodes 2 ij.1 * gllRefNodes 2 ij.2 := rfl
@[simp, grind =] theorem shearedQuadX_apply (ij : Fin 3 × Fin 3) : shearedQuadX ij =
    gllRefNodes 2 ij.1 + (1 / 10 : ℝ) * gllRefNodes 2 ij.1 * gllRefNodes 2 ij.2 := rfl

/-- Nodal `y`-coordinates for `(ξ, η) ↦ (ξ + (1/10) * ξ * η, η)` on the `P = 2` (`m = 3`) GLL
grid. -/
@[expose] noncomputable def shearedQuadY : Fin 3 × Fin 3 → ℝ := fun ij ↦ gllRefNodes 2 ij.2
theorem shearedQuadY_def : shearedQuadY = fun ij ↦ gllRefNodes 2 ij.2 := rfl
@[simp, grind =] theorem shearedQuadY_apply (ij : Fin 3 × Fin 3) :
    shearedQuadY ij = gllRefNodes 2 ij.2 := rfl

/-- Concrete `P = 2` (`m = 3`) GLL `CurvilinearBlock` on the sheared bilinear quadrilateral. -/
@[expose] noncomputable def shearedQuadBlock : CurvilinearBlock 3 where
  D₁ := gllDiffMatrix 2; ω := DiscontinuousGalerkin.gllRefWeights 2
  x := shearedQuadX; y := shearedQuadY

private lemma gll2_mul_one : gllDiffMatrix 2 *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) = 0 := by
  have hm := gllDiffMatrix_mulVec_eval_poly (P := 2) (p := 1) (by simp)
  ext i; simpa using congr_fun hm i

private lemma gll2_mul_id : gllDiffMatrix 2 *ᵥ gllRefNodes 2 = fun _ ↦ (1 : ℝ) := by
  simpa using gllDiffMatrix_mulVec_eval_poly (P := 2) (p := Polynomial.X)
    (Polynomial.natDegree_X_le.trans (by decide))

/-- Exact `ξ`-derivative of `shearedQuadX`: `1 + (1 / 10) * gllRefNodes 2 ij.2`. -/
theorem metricXξ_shearedQuadX (ij : Fin 3 × Fin 3) :
    metricXξ (gllDiffMatrix 2) shearedQuadX ij = 1 + (1 / 10 : ℝ) * gllRefNodes 2 ij.2 := by
  rw [metricXξ_apply, tensorDξ_mulVec]
  have hid := congr_fun gll2_mul_id ij.1; simp only [Matrix.mulVec, dotProduct] at hid
  calc ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * shearedQuadX (k, ij.2)
      = (1 + (1 / 10 : ℝ) * gllRefNodes 2 ij.2) *
          ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * gllRefNodes 2 k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [shearedQuadX_apply]; ring
    _ = 1 + (1 / 10 : ℝ) * gllRefNodes 2 ij.2 := by rw [hid, mul_one]

/-- Exact `η`-derivative of `shearedQuadX`: `(1 / 10) * gllRefNodes 2 ij.1`. -/
theorem metricXη_shearedQuadX (ij : Fin 3 × Fin 3) :
    metricXη (gllDiffMatrix 2) shearedQuadX ij = (1 / 10 : ℝ) * gllRefNodes 2 ij.1 := by
  rw [metricXη_apply, tensorDη_mulVec]
  have h1 := congr_fun gll2_mul_one ij.2; have hid := congr_fun gll2_mul_id ij.2
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one] at h1 hid
  calc ∑ l : Fin 3, gllDiffMatrix 2 ij.2 l * shearedQuadX (ij.1, l)
      = gllRefNodes 2 ij.1 * (∑ l : Fin 3, gllDiffMatrix 2 ij.2 l) +
          (1 / 10 : ℝ) * gllRefNodes 2 ij.1 *
            (∑ l : Fin 3, gllDiffMatrix 2 ij.2 l * gllRefNodes 2 l) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_; simp only [shearedQuadX_apply]; ring
    _ = (1 / 10 : ℝ) * gllRefNodes 2 ij.1 := by rw [h1, hid]; ring

/-- Exact `ξ`-derivative of `shearedQuadY`: identically `0`. -/
theorem metricYξ_shearedQuadY (ij : Fin 3 × Fin 3) :
    metricYξ (gllDiffMatrix 2) shearedQuadY ij = 0 := by
  rw [metricYξ_apply, tensorDξ_mulVec]
  have h1 := congr_fun gll2_mul_one ij.1
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one] at h1
  calc ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * shearedQuadY (k, ij.2)
      = gllRefNodes 2 ij.2 * ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [shearedQuadY_apply]; ring
    _ = 0 := by rw [h1, mul_zero]

/-- Exact `η`-derivative of `shearedQuadY`: identically `1`. -/
theorem metricYη_shearedQuadY (ij : Fin 3 × Fin 3) :
    metricYη (gllDiffMatrix 2) shearedQuadY ij = 1 := by
  rw [metricYη_apply, tensorDη_mulVec]; exact congr_fun gll2_mul_id ij.2

/-- Exact Jacobian of the sheared bilinear quadrilateral at every node. -/
theorem metricJacobian_shearedQuad (ij : Fin 3 × Fin 3) :
    metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY ij =
      1 + (1 / 10 : ℝ) * gllRefNodes 2 ij.2 := by
  rw [metricJacobian_apply, metricXξ_shearedQuadX, metricXη_shearedQuadX,
    metricYξ_shearedQuadY, metricYη_shearedQuadY]; ring

/-- Non-vacuity witness: `metricJacobian` is strictly positive at all 9 GLL nodes. -/
theorem metricJacobian_shearedQuad_pos (ij : Fin 3 × Fin 3) :
    0 < metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY ij := by
  rw [metricJacobian_shearedQuad]; linarith [(gllRefNodes_mem_Icc 2 ij.2).1]

/-- The sheared quadrilateral witness is genuinely non-affine (`X_η ≠ 0` and spatially varying
Jacobian `J (0, 0) ≠ J (0, 2)`). -/
theorem shearedQuad_nonAffine :
    metricXη (gllDiffMatrix 2) shearedQuadX (0, 0) ≠ 0 ∧
      metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY (0, 0) ≠
        metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY (0, 2) := by
  have hlast : gllRefNodes 2 (2 : Fin 3) = 1 := gllRefNodes_last (P := 2) (by decide)
  rw [metricXη_shearedQuadX, metricJacobian_shearedQuad, metricJacobian_shearedQuad,
    gllRefNodes_zero 2, hlast]; constructor <;> norm_num

/-- Positive definiteness of the physical volume norm on the `P = 2` sheared GLL quadrilateral. -/
theorem physVolumeNorm_shearedQuad_posDef :
    (physVolumeNorm (DiscontinuousGalerkin.gllRefWeights 2)
      (metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY)).PosDef :=
  physVolumeNorm_posDef (DiscontinuousGalerkin.gllRefWeights_pos (by decide))
    metricJacobian_shearedQuad_pos

/-- Positive witness instantiating `curvilinear_discrete_greens_first` on the `P = 2` non-affine
sheared GLL quadrilateral. -/
theorem curvilinear_discrete_greens_first_shearedQuad (u v : Fin 3 × Fin 3 → ℝ) :
    u ⬝ᵥ (physVolumeNorm (DiscontinuousGalerkin.gllRefWeights 2)
        (metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY) *ᵥ
        (physLaplacian (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ v)) =
      -((physDx (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ u) ⬝ᵥ
          (physVolumeNorm (DiscontinuousGalerkin.gllRefWeights 2)
            (metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY) *ᵥ
            (physDx (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ v))) -
        ((physDy (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ u) ⬝ᵥ
          (physVolumeNorm (DiscontinuousGalerkin.gllRefWeights 2)
            (metricJacobian (gllDiffMatrix 2) shearedQuadX shearedQuadY) *ᵥ
            (physDy (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ v))) +
        ((faceWest 3 *ᵥ u) ⬝ᵥ (faceNormWest (DiscontinuousGalerkin.gllRefWeights 2)
              (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ
              (normalDerivWest (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ v)) +
          (faceEast 3 *ᵥ u) ⬝ᵥ (faceNormEast (DiscontinuousGalerkin.gllRefWeights 2)
              (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ
              (normalDerivEast (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ v)) +
          (faceSouth 3 *ᵥ u) ⬝ᵥ (faceNormSouth (DiscontinuousGalerkin.gllRefWeights 2)
              (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ
              (normalDerivSouth (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ v)) +
          (faceNorth 3 *ᵥ u) ⬝ᵥ (faceNormNorth (DiscontinuousGalerkin.gllRefWeights 2)
              (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ
              (normalDerivNorth (gllDiffMatrix 2) shearedQuadX shearedQuadY *ᵥ v))) :=
  curvilinear_discrete_greens_first (by decide) (isFirstDerivSBP_gll (by decide))
    metricJacobian_shearedQuad_pos u v

/-- Orientation-reversing reflected `P = 2` GLL grid `x(i, j) = -ξ_i`. -/
@[expose] noncomputable def reflectedGridX : Fin 3 × Fin 3 → ℝ := fun ij ↦ -gllRefNodes 2 ij.1
theorem reflectedGridX_def : reflectedGridX = fun ij ↦ -gllRefNodes 2 ij.1 := rfl
@[simp, grind =] theorem reflectedGridX_apply (ij : Fin 3 × Fin 3) :
    reflectedGridX ij = -gllRefNodes 2 ij.1 := rfl

/-- Orientation-reversing reflected `P = 2` GLL grid `y(i, j) = η_j`. -/
@[expose] noncomputable def reflectedGridY : Fin 3 × Fin 3 → ℝ := fun ij ↦ gllRefNodes 2 ij.2
theorem reflectedGridY_def : reflectedGridY = fun ij ↦ gllRefNodes 2 ij.2 := rfl
@[simp, grind =] theorem reflectedGridY_apply (ij : Fin 3 × Fin 3) :
    reflectedGridY ij = gllRefNodes 2 ij.2 := rfl

/-- The reflected grid has constant negative Jacobian `J = -1`. -/
theorem metricJacobian_reflectedGrid (ij : Fin 3 × Fin 3) :
    metricJacobian (gllDiffMatrix 2) reflectedGridX reflectedGridY ij = -1 := by
  have hxξ : metricXξ (gllDiffMatrix 2) reflectedGridX ij = -1 := by
    rw [metricXξ_apply, tensorDξ_mulVec]
    have hid := congr_fun gll2_mul_id ij.1; simp only [Matrix.mulVec, dotProduct] at hid
    calc ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * reflectedGridX (k, ij.2)
        = -(∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * gllRefNodes 2 k) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [reflectedGridX_apply]; ring
      _ = -1 := by rw [hid]
  have hxη : metricXη (gllDiffMatrix 2) reflectedGridX ij = 0 := by
    rw [metricXη_apply, tensorDη_mulVec]
    have h1 := congr_fun gll2_mul_one ij.2
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one] at h1
    calc ∑ l : Fin 3, gllDiffMatrix 2 ij.2 l * reflectedGridX (ij.1, l)
        = (-gllRefNodes 2 ij.1) * ∑ l : Fin 3, gllDiffMatrix 2 ij.2 l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [reflectedGridX_apply]; ring
      _ = 0 := by rw [h1, mul_zero]
  have hyξ : metricYξ (gllDiffMatrix 2) reflectedGridY ij = 0 := by
    rw [metricYξ_apply, tensorDξ_mulVec]
    have h1 := congr_fun gll2_mul_one ij.1
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, mul_one] at h1
    calc ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k * reflectedGridY (k, ij.2)
        = gllRefNodes 2 ij.2 * ∑ k : Fin 3, gllDiffMatrix 2 ij.1 k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [reflectedGridY_apply]; ring
      _ = 0 := by rw [h1, mul_zero]
  have hyη : metricYη (gllDiffMatrix 2) reflectedGridY ij = 1 := by
    rw [metricYη_apply, tensorDη_mulVec]; exact congr_fun gll2_mul_id ij.2
  rw [metricJacobian_apply, hxξ, hxη, hyξ, hyη]; ring

/-- Negative witness: the orientation-reversing reflected grid fails `PosDef` for
`physVolumeNorm`. -/
theorem not_posDef_physVolumeNorm_reflectedGrid :
    ¬ (physVolumeNorm (DiscontinuousGalerkin.gllRefWeights 2)
        (metricJacobian (gllDiffMatrix 2) reflectedGridX reflectedGridY)).PosDef := by
  intro hpos; rw [physVolumeNorm_def, Matrix.posDef_diagonal_iff] at hpos
  have h00 := hpos (0, 0); rw [metricJacobian_reflectedGrid] at h00
  have hw0 : 0 < DiscontinuousGalerkin.gllRefWeights 2 0 :=
    DiscontinuousGalerkin.gllRefWeights_pos (by decide) 0
  nlinarith [mul_pos hw0 hw0]

/-- Negative witness: replacing `gllDiffMatrix 2` by `0` violates `IsFirstDerivSBP`. -/
theorem not_isFirstDerivSBP_zero_gll :
    ¬ IsFirstDerivSBP (Matrix.diagonal (DiscontinuousGalerkin.gllRefWeights 2)) 0 := by
  intro h; rw [isFirstDerivSBP_iff] at h; have h00 := congr_fun (congr_fun h 0) 0
  have hsbp : sbpBoundaryOp 3 0 0 = -1 := sbpBoundaryOp_apply_zero_zero (N := 3) (by decide)
  simp [hsbp] at h00

end Witnesses
end PaperLib.NumericalAnalysis.SummationByParts
