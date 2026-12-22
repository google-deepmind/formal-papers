module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rectangular Conditioning, Perturbed QR Factors, and Least-Squares Perturbation

For rectangular matrices over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`) and full-column-rank Euclidean
least-squares problems over `ℝ`, this module develops:

1. **Rectangular Euclidean 2-norm condition number (`PaperLib.Matrix.rectCondNumber`)**:
   `κ₂(A) = ‖A‖_{2 → 2} * ‖A⁺‖_{2 → 2}` via `Matrix.pinv` and `Matrix.Norms.L2Operator`, with
   involution, conjugate-transpose, transpose, nonzero scalar, lower-bound (`A ≠ 0 → 1 ≤ κ₂(A)`),
   and square nonsingular (`PaperLib.Matrix.rectCondNumber A = A.l2CondNumber`) laws.
2. **Unitary-column isometries, thin QR conditioning, and singular-value formulas**:
   Euclidean action preservation `‖(Q * B) x‖ = ‖B x‖`, right conjugate-transpose norm invariance
   `‖B * Qᴴ‖ = ‖B‖`, unit norm bounds `‖Q‖ ≤ 1` (`= 1` on `[Nonempty n]`) and `‖Qᴴ‖ ≤ 1`,
   closed-form thin QR pseudoinverse and conditioning identities `A.pinv = R⁻¹ * Qᴴ`, `‖A‖ = ‖R‖`,
   `‖A.pinv‖ = ‖R⁻¹‖`, and `PaperLib.Matrix.rectCondNumber A = R.l2CondNumber`, and
   singular-value formulas `‖A.pinv‖ = (A.minSingularValue)⁻¹` and
   `PaperLib.Matrix.rectCondNumber A = ‖A‖ / A.minSingularValue`.
3. **Perturbed QR `R`-factor stability and semi-normal equations iteration matrix**:
   Frobenius-to-spectral perturbation transfer `‖E‖ ≤ √|n| * ε * ‖A‖`, perturbed Gram congruence via
   `PaperLib.Matrix.qrGramPerturbation`, invertibility and inverse-norm bounds
   `‖R_hat⁻¹‖ ≤ (1 / (1 - α)) * ‖R⁻¹‖` (`α < 1`) and `‖R_hat⁻¹‖ ≤ (1 + 2 * α) * ‖R⁻¹‖`
   (`2 * α + α ^ 2 < 1`), conditioned `R_hat` bounds, and similarity and contraction bounds for
   `PaperLib.Matrix.semiNormalIterMatrix`.
4. **Full-column-rank least-squares perturbation (Wedin) and quadratic conditioning sharpness**:
   Stewart's full-column-rank pseudoinverse bound, exact `(ΔA, Δb)` and relative `ε`-parametrized
   least-squares forward sensitivity bounds without `1 + ε` loss, zero-solution orthogonal-residual
   specializations, and a concrete `3 × 2` real witness attaining `κ₂(A)² * (‖r‖ / ‖A‖)`.

## Main declarations

- `PaperLib.Matrix.rectCondNumber`, `PaperLib.Matrix.one_le_rectCondNumber_of_ne_zero`,
  `PaperLib.Matrix.IsUnit.rectCondNumber_eq_l2CondNumber`.
- `PaperLib.Matrix.IsUnitaryCols.norm_mul_toEuclideanLin`,
  `PaperLib.Matrix.IsUnitaryCols.l2_opNorm_right_mul_conjTranspose`,
  `PaperLib.Matrix.IsUnitaryCols.l2_opNorm_le_one`,
  `PaperLib.Matrix.IsUnitaryCols.l2_opNorm_eq_one`,
  `PaperLib.Matrix.IsUnitaryCols.l2_opNorm_conjTranspose_le_one`,
  `PaperLib.Matrix.IsUnitaryCols.pinv_eq_inv_mul_conjTranspose`,
  `PaperLib.Matrix.IsUnitaryCols.thin_qr_conditioning`,
  `PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective`,
  `PaperLib.Matrix.rectCondNumber_eq_div_minSingularValue_of_mulVec_injective`.
- `PaperLib.Matrix.qrGramPerturbation`,
  `PaperLib.Matrix.transpose_mul_self_eq_mul_one_add_qrGramPerturbation_mul`,
  `PaperLib.Matrix.l2_opNorm_qrGramPerturbation_le_rectCondNumber`,
  `PaperLib.Matrix.isUnit_and_l2_opNorm_inv_le_of_perturbed_qr`,
  `PaperLib.Matrix.l2_opNorm_inv_le_one_add_two_mul_of_perturbed_qr`,
  `PaperLib.Matrix.l2CondNumber_le_of_perturbed_qr`,
  `PaperLib.Matrix.semiNormalIterMatrix`,
  `PaperLib.Matrix.semiNormalIterMatrix_eq_conj_one_sub_gram`,
  `PaperLib.Matrix.one_sub_transpose_mul_self_mul_inv_eq`,
  `PaperLib.Matrix.l2_opNorm_semiNormalIterMatrix_le`,
  `PaperLib.Matrix.l2_opNorm_semiNormalIterMatrix_le_of_lt_one`,
  `PaperLib.Matrix.l2_opNorm_semiNormalIterMatrix_le_of_quad_lt_one`.
- `PaperLib.Matrix.mulVec_injective_add_and_l2_opNorm_pinv_le`,
  `PaperLib.Matrix.norm_pinv_add_sub_le_of_mulVec_injective`,
  `PaperLib.Matrix.wedin_leastSquares_perturbation`,
  `PaperLib.Matrix.wedin_leastSquares_perturbation_of_transpose_mulVec_eq_zero`,
  `PaperLib.Matrix.wedin_leastSquares_matrix_perturbation_of_transpose_mulVec_eq_zero`,
  `PaperLib.Matrix.wedin_leastSquares_cond_sq_sharp_fin_three_two`.

## References

- Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  DOI `10.1137/1.9781611971484`.
- P.-Å. Wedin, *Perturbation theory for pseudo-inverses*, BIT 13 (1973),
  DOI `10.1007/bf01933494`.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University Press,
  2013, DOI `10.56021/9781421407944`.
- N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 2nd ed., SIAM, 2002,
  DOI `10.1137/1.9780898718027`.
* Erin Carson, Ieva Daužickaitė, *A comparison of mixed precision iterative refinement
  approaches for least-squares problems*, arXiv:2405.18363 (2024) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Rectangular Euclidean 2-norm condition number -/

private lemma pinv_smul {m n R : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] (c : R) (A : Matrix m n R) : (c • A).pinv = c⁻¹ • A.pinv := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ?_)
    have hL : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
      rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hR : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
      rw [_root_.Matrix.smul_mul, _root_.Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ⟨by rw [hL, _root_.Matrix.mul_smul, mul_pinv_mul_self],
      by rw [hR, _root_.Matrix.mul_smul, pinv_mul_self_mul_pinv],
      hL ▸ isHermitian_mul_pinv A, hR ▸ isHermitian_pinv_mul A⟩

section RectCondNumber

section Rectangular
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The *rectangular Euclidean 2-norm condition number* `‖A‖ * ‖A.pinv‖` of `A : Matrix m n 𝕜` with
respect to `Matrix.Norms.L2Operator` (evaluating to `0` when `A = 0`). -/
noncomputable def rectCondNumber (A : Matrix m n 𝕜) : ℝ := ‖A‖ * ‖A.pinv‖

/-- Definitional expansion of `PaperLib.Matrix.rectCondNumber`. -/
theorem rectCondNumber_def (A : Matrix m n 𝕜) : rectCondNumber A = ‖A‖ * ‖A.pinv‖ := by rfl

/-- The rectangular Euclidean condition number of the zero matrix is `0`. -/
@[simp, grind =] theorem rectCondNumber_zero : rectCondNumber (0 : Matrix m n 𝕜) = 0 := by
  simp [rectCondNumber_def]

/-- `PaperLib.Matrix.rectCondNumber` is unconditionally nonnegative. -/
theorem rectCondNumber_nonneg (A : Matrix m n 𝕜) : 0 ≤ rectCondNumber A :=
  mul_nonneg (norm_nonneg A) (norm_nonneg A.pinv)

/-- Taking the Moore–Penrose pseudoinverse preserves `PaperLib.Matrix.rectCondNumber`. -/
@[simp, grind =] theorem rectCondNumber_pinv (A : Matrix m n 𝕜) :
    rectCondNumber A.pinv = rectCondNumber A := by
  rw [rectCondNumber_def, rectCondNumber_def, pinv_pinv, mul_comm]

/-- Conjugate transposition preserves `PaperLib.Matrix.rectCondNumber`. -/
@[simp, grind =] theorem rectCondNumber_conjTranspose (A : Matrix m n 𝕜) :
    rectCondNumber Aᴴ = rectCondNumber A := by
  rw [rectCondNumber_def, rectCondNumber_def, pinv_conjTranspose, l2_opNorm_conjTranspose,
    l2_opNorm_conjTranspose]

/-- Scaling by any nonzero scalar `c : 𝕜` preserves `PaperLib.Matrix.rectCondNumber`. -/
theorem rectCondNumber_smul_of_ne_zero (A : Matrix m n 𝕜) {c : 𝕜} (hc : c ≠ 0) :
    rectCondNumber (c • A) = rectCondNumber A := by
  rw [rectCondNumber_def, rectCondNumber_def, pinv_smul, norm_smul, norm_smul, norm_inv]
  calc ‖c‖ * ‖A‖ * (‖c‖⁻¹ * ‖A.pinv‖) = (‖c‖ * ‖c‖⁻¹) * (‖A‖ * ‖A.pinv‖) := by ring
    _ = ‖A‖ * ‖A.pinv‖ := by rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Every nonzero rectangular matrix satisfies `1 ≤ rectCondNumber A`. -/
theorem one_le_rectCondNumber_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    1 ≤ rectCondNumber A := by
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  refine le_of_mul_le_mul_right ?_ hpos
  calc 1 * ‖A‖ = ‖A * A.pinv * A‖ := by rw [one_mul, mul_pinv_mul_self]
    _ ≤ (‖A‖ * ‖A.pinv‖) * ‖A‖ := (l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) hpos.le)
    _ = rectCondNumber A * ‖A‖ := by rw [rectCondNumber_def]
end Rectangular

/-- Over `ℝ`, matrix transposition preserves `PaperLib.Matrix.rectCondNumber`. -/
@[simp, grind =] theorem rectCondNumber_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    rectCondNumber Aᵀ = rectCondNumber A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using rectCondNumber_conjTranspose A

section Square
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- On `[Nonempty n]`, the identity matrix has `rectCondNumber = 1`. -/
@[simp, grind =] theorem rectCondNumber_one [Nonempty n] :
    rectCondNumber (1 : Matrix n n 𝕜) = 1 := by
  have hone : ‖(1 : Matrix n n 𝕜)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
  rw [rectCondNumber_def, pinv_one, hone, mul_one]

/-- On a square nonsingular matrix `A : Matrix n n 𝕜`, `A.pinv = A⁻¹` so
`rectCondNumber A = A.l2CondNumber`. -/
theorem IsUnit.rectCondNumber_eq_l2CondNumber {A : Matrix n n 𝕜} (hA : IsUnit A) :
    rectCondNumber A = A.l2CondNumber := by
  rw [rectCondNumber_def, l2CondNumber_def, _root_.Matrix.IsUnit.pinv_eq_inv hA]
end Square
end RectCondNumber

/-! ### 2. Unitary-column isometries, thin QR conditioning, and singular-value formulas -/

section UnitaryColsAlgebra

private lemma toEuclideanLin_mul_apply_aux {m n p 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n 𝕜) (B : Matrix n p 𝕜)
    (x : EuclideanSpace 𝕜 p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [_root_.Matrix.mulVec_mulVec])

private lemma norm_toEuclideanLin_le_opNorm {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ :=
  M.l2_opNorm_mulVec v.ofLp

/-- If `A = Q * R` over a commutative star-ring where `Q.IsUnitaryCols` and `IsUnit R`, then
`A.mulVec` is injective. -/
theorem IsUnitaryCols.mulVec_injective_of_eq_mul_of_isUnit {m n R₀ : Type*} [CommRing R₀]
    [StarRing R₀] [Fintype m] [Fintype n] [DecidableEq n] {A Q : Matrix m n R₀}
    {R : Matrix n n R₀} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R) :
    Function.Injective A.mulVec := fun x y hxy ↦ by
  subst hA
  have hdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hRx : R *ᵥ x = R *ᵥ y := hQ.mulVec_injective (by simpa only [mulVec_mulVec] using hxy)
  simpa only [mulVec_mulVec, nonsing_inv_mul R hdet, one_mulVec] using congrArg (R⁻¹ *ᵥ ·) hRx

/-- **Closed-form pseudoinverse of a thin unitary-column factorization**: over any star-ordered
field `K`, if `A = Q * R` with `Q.IsUnitaryCols` and `IsUnit R`, then `A.pinv = R⁻¹ * Qᴴ`. -/
theorem IsUnitaryCols.pinv_eq_inv_mul_conjTranspose {m n K : Type*} [Field K] [PartialOrder K]
    [StarRing K] [StarOrderedRing K] [Fintype m] [Fintype n] [DecidableEq n]
    {A Q : Matrix m n K} {R : Matrix n n K} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hA : A = Q * R) : A.pinv = R⁻¹ * Qᴴ := by
  subst hA
  have hdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ?_)
  have hL : (Q * R) * (R⁻¹ * Qᴴ) = Q * Qᴴ := by
    simp only [_root_.Matrix.mul_assoc]
    rw [← _root_.Matrix.mul_assoc R R⁻¹ Qᴴ, mul_nonsing_inv R hdet, _root_.Matrix.one_mul]
  have hR' : (R⁻¹ * Qᴴ) * (Q * R) = 1 := by
    calc (R⁻¹ * Qᴴ) * (Q * R) = R⁻¹ * (Qᴴ * Q) * R := by simp only [_root_.Matrix.mul_assoc]
      _ = 1 := by
        rw [isUnitaryCols_iff.mp hQ, _root_.Matrix.mul_one, nonsing_inv_mul R hdet]
  refine ⟨?_, by rw [hR', _root_.Matrix.one_mul], hL ▸ isHermitian_mul_conjTranspose_self Q,
    hR' ▸ isHermitian_one⟩
  rw [hL, _root_.Matrix.mul_assoc Q Qᴴ (Q * R), ← _root_.Matrix.mul_assoc Qᴴ Q R,
    isUnitaryCols_iff.mp hQ, _root_.Matrix.one_mul]

/-- Real specialization of `PaperLib.Matrix.IsUnitaryCols.pinv_eq_inv_mul_conjTranspose`:
`A.pinv = R⁻¹ * Qᵀ`. -/
theorem IsUnitaryCols.pinv_eq_inv_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {A Q : Matrix m n ℝ} {R : Matrix n n ℝ} (hQ : Q.IsUnitaryCols)
    (hR : IsUnit R) (hA : A = Q * R) : A.pinv = R⁻¹ * Qᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    IsUnitaryCols.pinv_eq_inv_mul_conjTranspose hQ hR hA
end UnitaryColsAlgebra

section UnitaryColsAndThinQRNorms

section Isometries
variable {m n p 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Isometric action preservation**: if `Q.IsUnitaryCols`, then
`‖(Q * B).toEuclideanLin x‖ = ‖B.toEuclideanLin x‖`. -/
theorem IsUnitaryCols.norm_mul_toEuclideanLin [Fintype p] [DecidableEq p] {Q : Matrix m n 𝕜}
    (hQ : Q.IsUnitaryCols) (B : Matrix n p 𝕜) (x : EuclideanSpace 𝕜 p) :
    ‖(Q * B).toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
  rw [toEuclideanLin_mul_apply_aux, hQ.norm_toEuclideanLin]

/-- **Right conjugate-transpose operator-norm invariance**: if `Q.IsUnitaryCols`, then
`‖B * Qᴴ‖ = ‖B‖`. -/
theorem IsUnitaryCols.l2_opNorm_right_mul_conjTranspose [Fintype p] [DecidableEq m]
    {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) (B : Matrix p n 𝕜) : ‖B * Qᴴ‖ = ‖B‖ := by
  classical
  calc ‖B * Qᴴ‖ = ‖Q * Bᴴ‖ := by
        rw [← l2_opNorm_conjTranspose (B * Qᴴ), conjTranspose_mul, conjTranspose_conjTranspose]
    _ = ‖B‖ := (hQ.l2_opNorm_mul Bᴴ).trans (l2_opNorm_conjTranspose B)

/-- Every unitary-column matrix `Q : Matrix m n 𝕜` satisfies `‖Q‖ ≤ 1`. -/
theorem IsUnitaryCols.l2_opNorm_le_one {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) : ‖Q‖ ≤ 1 := by
  simpa only [_root_.Matrix.mul_one] using
    (hQ.l2_opNorm_mul (1 : Matrix n n 𝕜)).trans_le _root_.Matrix.l2_opNorm_one_le

/-- On `[Nonempty n]`, every unitary-column matrix `Q : Matrix m n 𝕜` satisfies `‖Q‖ = 1`. -/
theorem IsUnitaryCols.l2_opNorm_eq_one [Nonempty n] {Q : Matrix m n 𝕜} (hQ : Q.IsUnitaryCols) :
    ‖Q‖ = 1 := by
  have hone : ‖(1 : Matrix n n 𝕜)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
  simpa only [_root_.Matrix.mul_one, hone] using hQ.l2_opNorm_mul (1 : Matrix n n 𝕜)

/-- If `Q : Matrix m n 𝕜` has unitary columns, then `‖Qᴴ‖ ≤ 1`. -/
theorem IsUnitaryCols.l2_opNorm_conjTranspose_le_one [DecidableEq m] {Q : Matrix m n 𝕜}
    (hQ : Q.IsUnitaryCols) : ‖Qᴴ‖ ≤ 1 :=
  (l2_opNorm_conjTranspose Q).trans_le (IsUnitaryCols.l2_opNorm_le_one hQ)

/-- If `A = Q * B` with `Q.IsUnitaryCols`, then `‖A‖ = ‖B‖`. -/
theorem IsUnitaryCols.l2_opNorm_eq_of_eq_mul [Fintype p] [DecidableEq p] {A : Matrix m p 𝕜}
    {Q : Matrix m n 𝕜} {B : Matrix n p 𝕜} (hQ : Q.IsUnitaryCols) (hA : A = Q * B) : ‖A‖ = ‖B‖ :=
  hA ▸ hQ.l2_opNorm_mul B

/-- If `A = Q * R` with `Q.IsUnitaryCols` and `IsUnit R`, then `‖A.pinv‖ = ‖R⁻¹‖`. -/
theorem IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit [DecidableEq m]
    {A Q : Matrix m n 𝕜} {R : Matrix n n 𝕜} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hA : A = Q * R) : ‖A.pinv‖ = ‖R⁻¹‖ := by
  rw [IsUnitaryCols.pinv_eq_inv_mul_conjTranspose hQ hR hA,
    IsUnitaryCols.l2_opNorm_right_mul_conjTranspose hQ]

/-- **Thin QR condition-number invariance**: if `A = Q * R` with `Q.IsUnitaryCols` and `IsUnit R`,
then `rectCondNumber A = R.l2CondNumber`. -/
theorem IsUnitaryCols.rectCondNumber_eq_l2CondNumber_of_eq_mul_of_isUnit [DecidableEq m]
    {A Q : Matrix m n 𝕜} {R : Matrix n n 𝕜} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hA : A = Q * R) : rectCondNumber A = R.l2CondNumber := by
  rw [rectCondNumber_def, l2CondNumber_def, IsUnitaryCols.l2_opNorm_eq_of_eq_mul hQ hA,
    IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hQ hR hA]

/-- **Thin QR conditioning summary**: for `A = Q * R` with `Q.IsUnitaryCols` and `IsUnit R`, `A` has
full column rank, `A.pinv = R⁻¹ * Qᴴ`, `‖A‖ = ‖R‖`, `‖A.pinv‖ = ‖R⁻¹‖`, and
`rectCondNumber A = R.l2CondNumber`. -/
theorem IsUnitaryCols.thin_qr_conditioning [DecidableEq m] {A Q : Matrix m n 𝕜}
    {R : Matrix n n 𝕜} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R) :
    Function.Injective A.mulVec ∧ A.pinv = R⁻¹ * Qᴴ ∧ ‖A‖ = ‖R‖ ∧ ‖A.pinv‖ = ‖R⁻¹‖ ∧
      rectCondNumber A = R.l2CondNumber :=
  ⟨IsUnitaryCols.mulVec_injective_of_eq_mul_of_isUnit hQ hR hA,
    IsUnitaryCols.pinv_eq_inv_mul_conjTranspose hQ hR hA,
    IsUnitaryCols.l2_opNorm_eq_of_eq_mul hQ hA,
    IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hQ hR hA,
    IsUnitaryCols.rectCondNumber_eq_l2CondNumber_of_eq_mul_of_isUnit hQ hR hA⟩
end Isometries

/-- Over `ℝ`, if `Q : Matrix m n ℝ` has unitary columns, then `‖Qᵀ‖ ≤ 1`. -/
theorem IsUnitaryCols.l2_opNorm_transpose_le_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Q.IsUnitaryCols) : ‖Qᵀ‖ ≤ 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    IsUnitaryCols.l2_opNorm_conjTranspose_le_one hQ

section SingularValuesPinv
variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- On `[Nonempty n]`, any full-column-rank matrix `A : Matrix m n 𝕜` has
`0 < A.minSingularValue`. -/
theorem minSingularValue_pos_of_mulVec_injective [Nonempty n] {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) : 0 < A.minSingularValue :=
  (A.minSingularValue_pos_iff).mpr ⟨‹Nonempty n›, fun _ _ hxy ↦
    WithLp.ofLp_injective 2 (hA (congrArg WithLp.ofLp hxy))⟩

variable [DecidableEq m]

private lemma pinv_toEuclideanLin_mem_orthogonal_ker (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 m) :
    A.pinv.toEuclideanLin y ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  have hpinv : A.pinv = Aᴴ * (A.pinvᴴ * A.pinv) := by
    rw [← _root_.Matrix.mul_assoc, ← conjTranspose_mul, (isHermitian_pinv_mul A).eq,
      pinv_mul_self_mul_pinv]
  rw [Submodule.mem_orthogonal]; intro z hz
  have hx : A.pinv.toEuclideanLin y = Aᴴ.toEuclideanLin ((A.pinvᴴ * A.pinv).toEuclideanLin y) := by
    conv_lhs => rw [hpinv]
    exact toEuclideanLin_mul_apply_aux Aᴴ (A.pinvᴴ * A.pinv) y
  rw [hx, toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    LinearMap.mem_ker.mp hz, inner_zero_left]

/-- **Spectral norm of the Moore–Penrose pseudoinverse**: `‖A.pinv‖ = (A.minPosSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minPosSingularValue (A : Matrix m n 𝕜) :
    ‖A.pinv‖ = (A.minPosSingularValue)⁻¹ := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hσ_pos : 0 < A.minPosSingularValue := minPosSingularValue_pos_iff.mpr hA
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hσ_pos.le) fun y ↦ ?_
      change ‖A.pinv.toEuclideanLin y‖ ≤ (A.minPosSingularValue)⁻¹ * ‖y‖
      have hpyth := norm_toEuclideanLin_sub_sq_eq_pinv A y 0
      simp only [map_zero, zero_sub, map_neg, norm_neg] at hpyth
      have hproj_le : ‖A.toEuclideanLin (A.pinv.toEuclideanLin y)‖ ≤ ‖y‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          (by linarith [sq_nonneg ‖(1 - A * A.pinv).toEuclideanLin y‖])
      rw [inv_mul_eq_div, le_div_iff₀' hσ_pos]
      exact (A.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker
        (pinv_toEuclideanLin_mem_orthogonal_ker A y)).trans hproj_le
    · have hrank_pos : 0 < A.rank := by
        rw [Nat.pos_iff_ne_zero, ne_eq, A.rank_eq_finrank_range_toEuclideanLin,
          Submodule.finrank_eq_zero, LinearMap.range_eq_bot, LinearEquiv.map_eq_zero_iff]
        exact hA
      have hlt : A.rank - 1 < Module.finrank 𝕜 (EuclideanSpace 𝕜 n) := by
        rw [finrank_euclideanSpace]
        exact Nat.lt_of_lt_of_le (Nat.sub_lt hrank_pos Nat.one_pos) A.rank_le_card_width
      let i₀ : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨A.rank - 1, hlt⟩
      let v : EuclideanSpace 𝕜 n := A.toEuclideanLin.rightSingularBasis i₀
      have hi₀_σ : A.toEuclideanLin.singularValues i₀ = A.minPosSingularValue := by
        rw [minPosSingularValue_def]
      have hAv_norm : ‖A.toEuclideanLin v‖ = A.minPosSingularValue :=
        (A.toEuclideanLin.norm_apply_rightSingularBasis i₀).trans hi₀_σ
      have hadj := A.toEuclideanLin.adjoint_comp_self_rightSingularBasis i₀
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.comp_apply, hi₀_σ] at hadj
      have hpinv_adj : (A.pinv * A) * Aᴴ = Aᴴ := by
        rw [(isHermitian_pinv_mul A).eq.symm, ← conjTranspose_mul, ← _root_.Matrix.mul_assoc,
          mul_pinv_mul_self]
      have hfix : A.pinv.toEuclideanLin (A.toEuclideanLin v) = v := by
        have h1 : (A.pinv * A).toEuclideanLin (Aᴴ.toEuclideanLin (A.toEuclideanLin v)) =
            Aᴴ.toEuclideanLin (A.toEuclideanLin v) := by
          rw [← toEuclideanLin_mul_apply_aux, hpinv_adj]
        rw [hadj, map_smul] at h1
        have h2 : (((A.minPosSingularValue ^ 2 : ℝ) : 𝕜)) ≠ 0 :=
          by exact_mod_cast (pow_pos hσ_pos 2).ne'
        exact toEuclideanLin_mul_apply_aux A.pinv A v ▸ smul_right_injective _ h2 h1
      refine (inv_le_iff_one_le_mul₀' hσ_pos).mpr ?_
      calc (1 : ℝ) = ‖A.pinv.toEuclideanLin (A.toEuclideanLin v)‖ := by
            rw [hfix, A.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one i₀]
        _ ≤ ‖A.pinv‖ * ‖A.toEuclideanLin v‖ := norm_toEuclideanLin_le_opNorm A.pinv _
        _ = A.minPosSingularValue * ‖A.pinv‖ := by rw [hAv_norm, mul_comm]

/-- For every rectangular matrix `A : Matrix m n 𝕜`,
`rectCondNumber A = ‖A‖ / A.minPosSingularValue`. -/
theorem rectCondNumber_eq_div_minPosSingularValue (A : Matrix m n 𝕜) :
    rectCondNumber A = ‖A‖ / A.minPosSingularValue := by
  rw [rectCondNumber_def, l2_opNorm_pinv_eq_inv_minPosSingularValue, div_eq_mul_inv]

/-- For any full-column-rank matrix `A : Matrix m n 𝕜`, `‖A.pinv‖ = (A.minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) : ‖A.pinv‖ = (A.minSingularValue)⁻¹ := by
  rw [l2_opNorm_pinv_eq_inv_minPosSingularValue,
    A.minPosSingularValue_eq_minSingularValue_of_injective fun _ _ hxy ↦
      WithLp.ofLp_injective 2 (hA (congrArg WithLp.ofLp hxy))]

/-- For any full-column-rank matrix `A : Matrix m n 𝕜`,
`rectCondNumber A = ‖A‖ / A.minSingularValue`. -/
theorem rectCondNumber_eq_div_minSingularValue_of_mulVec_injective {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) : rectCondNumber A = ‖A‖ / A.minSingularValue := by
  rw [rectCondNumber_def, l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective hA,
    div_eq_mul_inv]
end SingularValuesPinv
end UnitaryColsAndThinQRNorms

/-! ### 3. Perturbed QR `R`-factor stability and semi-normal equations iteration matrix -/

section PerturbedQRAlgebra
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The symmetric relative Gram perturbation matrix
`(Qᵀ * E * R⁻¹)ᵀ + Qᵀ * E * R⁻¹ + (E * R⁻¹)ᵀ * (E * R⁻¹)` governing `R_hatᵀ * R_hat`. -/
noncomputable def qrGramPerturbation (Q : Matrix m n ℝ) (R : Matrix n n ℝ)
    (E : Matrix m n ℝ) : Matrix n n ℝ :=
  (Qᵀ * E * R⁻¹)ᵀ + Qᵀ * E * R⁻¹ + (E * R⁻¹)ᵀ * (E * R⁻¹)

/-- Definitional expansion of `PaperLib.Matrix.qrGramPerturbation`. -/
theorem qrGramPerturbation_def (Q : Matrix m n ℝ) (R : Matrix n n ℝ) (E : Matrix m n ℝ) :
    qrGramPerturbation Q R E = (Qᵀ * E * R⁻¹)ᵀ + Qᵀ * E * R⁻¹ + (E * R⁻¹)ᵀ * (E * R⁻¹) := by rfl

/-- At zero perturbation `E = 0`, `qrGramPerturbation Q R 0 = 0`. -/
@[simp, grind =] theorem qrGramPerturbation_zero_right (Q : Matrix m n ℝ) (R : Matrix n n ℝ) :
    qrGramPerturbation Q R 0 = 0 := by simp [qrGramPerturbation_def]

/-- `qrGramPerturbation Q R E` is symmetric (`IsSymm`). -/
theorem isSymm_qrGramPerturbation (Q : Matrix m n ℝ) (R : Matrix n n ℝ) (E : Matrix m n ℝ) :
    (qrGramPerturbation Q R E).IsSymm := by
  rw [IsSymm, qrGramPerturbation_def, transpose_add, transpose_add, transpose_transpose]
  have hsq : ((E * R⁻¹)ᵀ * (E * R⁻¹))ᵀ = (E * R⁻¹)ᵀ * (E * R⁻¹) := by
    rw [transpose_mul, transpose_transpose]
  rw [hsq, add_comm (Qᵀ * E * R⁻¹)]

/-- **Exact perturbed QR Gram congruence**: if `A = Q * R` (`Q.IsUnitaryCols`, `IsUnit R`) and
`A + E = Q_tilde * R_hat` (`Q_tilde.IsUnitaryCols`), then
`R_hatᵀ * R_hat = Rᵀ * (1 + qrGramPerturbation Q R E) * R`. -/
theorem transpose_mul_self_eq_mul_one_add_qrGramPerturbation_mul
    {A E Q Q_tilde : Matrix m n ℝ} {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R)
    (hA : A = Q * R) (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) :
    R_hatᵀ * R_hat = Rᵀ * (1 + qrGramPerturbation Q R E) * R := by
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hRRinv : R⁻¹ * R = 1 := nonsing_inv_mul R hdetR
  have hRTRinvT : Rᵀ * (R⁻¹)ᵀ = 1 := by rw [← transpose_mul, hRRinv, transpose_one]
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ
  have hQtQt : Q_tildeᵀ * Q_tilde = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ_tilde
  have hlhs : R_hatᵀ * R_hat = Rᵀ * R + Rᵀ * Qᵀ * E + Eᵀ * Q * R + Eᵀ * E := by
    calc R_hatᵀ * R_hat = (Q_tilde * R_hat)ᵀ * (Q_tilde * R_hat) := by
            simp only [transpose_mul, _root_.Matrix.mul_assoc]
            rw [← _root_.Matrix.mul_assoc Q_tildeᵀ Q_tilde R_hat, hQtQt, _root_.Matrix.one_mul]
      _ = (Q * R + E)ᵀ * (Q * R + E) := by rw [← hAE, hA]
      _ = Rᵀ * (Qᵀ * Q) * R + Rᵀ * Qᵀ * E + Eᵀ * Q * R + Eᵀ * E := by
            simp only [transpose_add, transpose_mul, _root_.Matrix.add_mul, _root_.Matrix.mul_add,
              _root_.Matrix.mul_assoc]; abel
      _ = Rᵀ * R + Rᵀ * Qᵀ * E + Eᵀ * Q * R + Eᵀ * E := by rw [hQTQ, _root_.Matrix.mul_one]
  have h1 : Rᵀ * (Qᵀ * E * R⁻¹)ᵀ * R = Eᵀ * Q * R := by
    calc Rᵀ * (Qᵀ * E * R⁻¹)ᵀ * R = (Rᵀ * (R⁻¹)ᵀ) * Eᵀ * Q * R := by
            simp only [transpose_mul, transpose_transpose, _root_.Matrix.mul_assoc]
      _ = Eᵀ * Q * R := by rw [hRTRinvT, _root_.Matrix.one_mul]
  have h2 : Rᵀ * (Qᵀ * E * R⁻¹) * R = Rᵀ * Qᵀ * E := by
    simp only [_root_.Matrix.mul_assoc, hRRinv, _root_.Matrix.mul_one]
  have h3 : Rᵀ * ((E * R⁻¹)ᵀ * (E * R⁻¹)) * R = Eᵀ * E := by
    calc Rᵀ * ((E * R⁻¹)ᵀ * (E * R⁻¹)) * R = (Rᵀ * (R⁻¹)ᵀ) * Eᵀ * E * (R⁻¹ * R) := by
            simp only [transpose_mul, _root_.Matrix.mul_assoc]
      _ = Eᵀ * E := by
        rw [hRTRinvT, _root_.Matrix.one_mul, hRRinv, _root_.Matrix.mul_one]
  rw [hlhs, qrGramPerturbation_def]
  simp only [_root_.Matrix.mul_add, _root_.Matrix.add_mul, _root_.Matrix.mul_one, h1, h2, h3]
  abel

/-- The *semi-normal equations iteration matrix* `I - (R_hatᵀ * R_hat)⁻¹ * (Aᵀ * A)`. -/
noncomputable def semiNormalIterMatrix (A : Matrix m n ℝ) (R_hat : Matrix n n ℝ) : Matrix n n ℝ :=
  1 - (R_hatᵀ * R_hat)⁻¹ * (Aᵀ * A)

/-- Definitional expansion of `PaperLib.Matrix.semiNormalIterMatrix`. -/
theorem semiNormalIterMatrix_def (A : Matrix m n ℝ) (R_hat : Matrix n n ℝ) :
    semiNormalIterMatrix A R_hat = 1 - (R_hatᵀ * R_hat)⁻¹ * (Aᵀ * A) := by rfl

/-- At `A = 0`, `semiNormalIterMatrix 0 R_hat = 1`. -/
@[simp, grind =] theorem semiNormalIterMatrix_zero_left (R_hat : Matrix n n ℝ) :
    semiNormalIterMatrix (0 : Matrix m n ℝ) R_hat = 1 := by simp [semiNormalIterMatrix_def]

/-- **Similarity representation of `semiNormalIterMatrix`**: for `IsUnit R_hat` and
`Q_bar := A * R_hat⁻¹`, `semiNormalIterMatrix A R_hat = R_hat⁻¹ * (1 - Q_barᵀ * Q_bar) * R_hat`. -/
theorem semiNormalIterMatrix_eq_conj_one_sub_gram (A : Matrix m n ℝ) {R_hat : Matrix n n ℝ}
    (hR_hat : IsUnit R_hat) :
    semiNormalIterMatrix A R_hat = R_hat⁻¹ * (1 - (A * R_hat⁻¹)ᵀ * (A * R_hat⁻¹)) * R_hat := by
  have hdet : IsUnit R_hat.det := (isUnit_iff_isUnit_det R_hat).mp hR_hat
  have hinv_gram : (R_hatᵀ * R_hat)⁻¹ = R_hat⁻¹ * (R_hat⁻¹)ᵀ := by
    rw [_root_.Matrix.mul_inv_rev, transpose_nonsing_inv]
  symm
  calc R_hat⁻¹ * (1 - (A * R_hat⁻¹)ᵀ * (A * R_hat⁻¹)) * R_hat
      = R_hat⁻¹ * R_hat - (R_hat⁻¹ * (R_hat⁻¹)ᵀ) * (Aᵀ * A) * (R_hat⁻¹ * R_hat) := by
          simp only [_root_.Matrix.mul_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_one,
            transpose_mul, _root_.Matrix.mul_assoc]
    _ = semiNormalIterMatrix A R_hat := by
          rw [nonsing_inv_mul R_hat hdet, _root_.Matrix.mul_one, ← hinv_gram,
            semiNormalIterMatrix_def]

/-- **Preconditioned Gram-defect identity**: for `Q_bar := A * R_hat⁻¹`, `1 - Q_barᵀ * Q_bar =
  Q_tildeᵀ * E * R_hat⁻¹ + (R_hat⁻¹)ᵀ * Eᵀ * Q_tilde - (R_hat⁻¹)ᵀ * Eᵀ * E * R_hat⁻¹`. -/
theorem one_sub_transpose_mul_self_mul_inv_eq {A E Q_tilde : Matrix m n ℝ} {R_hat : Matrix n n ℝ}
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hR_hat : IsUnit R_hat) (hAE : A + E = Q_tilde * R_hat) :
    1 - (A * R_hat⁻¹)ᵀ * (A * R_hat⁻¹) =
      Q_tildeᵀ * E * R_hat⁻¹ + (R_hat⁻¹)ᵀ * Eᵀ * Q_tilde - (R_hat⁻¹)ᵀ * Eᵀ * E * R_hat⁻¹ := by
  have hdet : IsUnit R_hat.det := (isUnit_iff_isUnit_det R_hat).mp hR_hat
  have hQtQt : Q_tildeᵀ * Q_tilde = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ_tilde
  have hQbar : A * R_hat⁻¹ = Q_tilde - E * R_hat⁻¹ := eq_sub_of_add_eq <| by
    rw [← _root_.Matrix.add_mul, hAE, _root_.Matrix.mul_assoc, mul_nonsing_inv R_hat hdet,
      _root_.Matrix.mul_one]
  rw [hQbar]
  calc 1 - (Q_tilde - E * R_hat⁻¹)ᵀ * (Q_tilde - E * R_hat⁻¹)
      = 1 - (Q_tildeᵀ * Q_tilde - Q_tildeᵀ * (E * R_hat⁻¹) -
          (E * R_hat⁻¹)ᵀ * Q_tilde + (E * R_hat⁻¹)ᵀ * (E * R_hat⁻¹)) := by
          simp only [transpose_sub, _root_.Matrix.sub_mul, _root_.Matrix.mul_sub]; abel
    _ = Q_tildeᵀ * E * R_hat⁻¹ + (R_hat⁻¹)ᵀ * Eᵀ * Q_tilde - (R_hat⁻¹)ᵀ * Eᵀ * E * R_hat⁻¹ := by
          rw [hQtQt]; simp only [transpose_mul, _root_.Matrix.mul_assoc]; abel
end PerturbedQRAlgebra

section PerturbedQRNorms

private lemma isEmpty_of_mulVec_injective_of_eq_zero {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) (hA0 : A = 0) : IsEmpty n := by
  classical
  by_contra hne
  obtain ⟨j⟩ := not_isEmpty_iff.mp hne
  have hmul : A *ᵥ (Pi.single j 1 : n → ℝ) = A *ᵥ 0 := by rw [hA0, zero_mulVec, zero_mulVec]
  have h10 : (1 : ℝ) = 0 := by simpa using congrFun (hA hmul) j
  norm_num at h10

section NoDecidableEqRow
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Frobenius-to-spectral perturbation transfer**: `‖E‖ ≤ √|n| * ε * ‖A‖`. -/
theorem l2_opNorm_le_sqrt_card_mul_of_frobenius_le {A E : Matrix m n ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)) :
    ‖E‖ ≤ Real.sqrt (Fintype.card n) * ε * ‖A‖ := by
  have hE_frob : ‖E‖ ≤ Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul E).1
  have hA_frob : Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) ≤ Real.sqrt A.rank * ‖A‖ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).2
  have hrank : Real.sqrt A.rank ≤ Real.sqrt (Fintype.card n) :=
    Real.sqrt_le_sqrt (by exact_mod_cast A.rank_le_card_width)
  exact ((hE_frob.trans hE).trans (mul_le_mul_of_nonneg_left
    (hA_frob.trans (mul_le_mul_of_nonneg_right hrank (norm_nonneg A))) hε)).trans_eq (by ring)

/-- If `A + E = Q_tilde * R_hat` with `Q_tilde.IsUnitaryCols`, then `‖R_hat‖ = ‖A + E‖`. -/
theorem IsUnitaryCols.l2_opNorm_perturbed_r_eq {A E Q_tilde : Matrix m n ℝ}
    {R_hat : Matrix n n ℝ} (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) :
    ‖R_hat‖ = ‖A + E‖ := (IsUnitaryCols.l2_opNorm_eq_of_eq_mul hQ_tilde hAE).symm

/-- If `A + E = Q_tilde * R_hat` with `Q_tilde.IsUnitaryCols` and Frobenius perturbation `≤ ε`,
then `‖R_hat‖ ≤ (1 + √|n| * ε) * ‖A‖`. -/
theorem IsUnitaryCols.l2_opNorm_perturbed_r_le {A E Q_tilde : Matrix m n ℝ} {R_hat : Matrix n n ℝ}
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)) :
    ‖R_hat‖ ≤ (1 + Real.sqrt (Fintype.card n) * ε) * ‖A‖ := by
  rw [IsUnitaryCols.l2_opNorm_perturbed_r_eq hQ_tilde hAE]
  exact ((norm_add_le A E).trans (add_le_add le_rfl
    (l2_opNorm_le_sqrt_card_mul_of_frobenius_le hε hE))).trans_eq (by ring)

private lemma l2_opNorm_symm_gram_defect_le {U E : Matrix m n ℝ} (hU : U.IsUnitaryCols)
    (M : Matrix n n ℝ) :
    ‖(Uᵀ * E * M)ᵀ + Uᵀ * E * M‖ ≤ 2 * ‖E‖ * ‖M‖ ∧
      ‖(E * M)ᵀ * (E * M)‖ ≤ ‖E‖ ^ 2 * ‖M‖ ^ 2 := by
  classical
  let F : Matrix m n ℝ := E * M
  let G : Matrix n n ℝ := Uᵀ * E * M
  have hF : ‖F‖ ≤ ‖E‖ * ‖M‖ := l2_opNorm_mul E M
  have hG : ‖G‖ ≤ ‖E‖ * ‖M‖ := (congrArg norm (_root_.Matrix.mul_assoc Uᵀ E M)).trans_le <|
    ((l2_opNorm_mul Uᵀ F).trans (mul_le_mul (IsUnitaryCols.l2_opNorm_transpose_le_one hU) hF
      (norm_nonneg F) zero_le_one)).trans_eq (one_mul _)
  have hGT : ‖Gᵀ‖ = ‖G‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose G
  have hsq : ‖Fᵀ * F‖ = ‖F‖ ^ 2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial, sq] using l2_opNorm_conjTranspose_mul_self F
  exact ⟨(norm_add_le Gᵀ G).trans (by linarith [hGT, hG]),
    (hsq.trans_le (pow_le_pow_left₀ (norm_nonneg F) hF 2)).trans_eq (mul_pow _ _ 2)⟩

/-- Operator-norm bound `‖qrGramPerturbation Q R E‖ ≤ 2 * ‖E‖ * ‖R⁻¹‖ + ‖E‖ ^ 2 * ‖R⁻¹‖ ^ 2`. -/
theorem l2_opNorm_qrGramPerturbation_le {Q : Matrix m n ℝ} (hQ : Q.IsUnitaryCols)
    (R : Matrix n n ℝ) (E : Matrix m n ℝ) :
    ‖qrGramPerturbation Q R E‖ ≤ 2 * ‖E‖ * ‖R⁻¹‖ + ‖E‖ ^ 2 * ‖R⁻¹‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := l2_opNorm_symm_gram_defect_le hQ R⁻¹ (E := E)
  rw [qrGramPerturbation_def]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **Spectral-norm perturbed QR `R`-factor stability**: if `A = Q * R` (`Q.IsUnitaryCols`,
`IsUnit R`), `A + E = Q_tilde * R_hat` (`Q_tilde.IsUnitaryCols`), and `‖E‖ * ‖R⁻¹‖ < 1`, then
`IsUnit R_hat` and `‖R_hat⁻¹‖ ≤ (1 / (1 - ‖E‖ * ‖R⁻¹‖)) * ‖R⁻¹‖`. -/
theorem isUnit_and_l2_opNorm_inv_le_of_perturbed_qr_opNorm {A E Q Q_tilde : Matrix m n ℝ}
    {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) (hER : ‖E‖ * ‖R⁻¹‖ < 1) :
    IsUnit R_hat ∧ ‖R_hat⁻¹‖ ≤ (1 / (1 - ‖E‖ * ‖R⁻¹‖)) * ‖R⁻¹‖ := by
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hpos : 0 < 1 - ‖E‖ * ‖R⁻¹‖ := sub_pos.mpr hER
  have hcoerc (x : EuclideanSpace ℝ n) :
      (1 - ‖E‖ * ‖R⁻¹‖) * ‖R.toEuclideanLin x‖ ≤ ‖R_hat.toEuclideanLin x‖ := by
    have hRx : x = R⁻¹.toEuclideanLin (R.toEuclideanLin x) := by
      rw [← toEuclideanLin_mul_apply_aux, nonsing_inv_mul R hdetR]
      simp [toEuclideanLin, toLpLin_one]
    have hEx : ‖E.toEuclideanLin x‖ ≤ (‖E‖ * ‖R⁻¹‖) * ‖R.toEuclideanLin x‖ := by
      conv_lhs => rw [hRx]
      exact ((norm_toEuclideanLin_le_opNorm E _).trans (mul_le_mul_of_nonneg_left
        (norm_toEuclideanLin_le_opNorm R⁻¹ _) (norm_nonneg E))).trans_eq (by ring)
    have hQR : ‖R.toEuclideanLin x‖ = ‖A.toEuclideanLin x‖ := by
      rw [hA, IsUnitaryCols.norm_mul_toEuclideanLin hQ]
    have hQRhat : ‖R_hat.toEuclideanLin x‖ = ‖(A + E).toEuclideanLin x‖ := by
      rw [hAE, IsUnitaryCols.norm_mul_toEuclideanLin hQ_tilde]
    have htri : ‖A.toEuclideanLin x‖ ≤ ‖(A + E).toEuclideanLin x‖ + ‖E.toEuclideanLin x‖ :=
      (show A.toEuclideanLin x = (A + E).toEuclideanLin x - E.toEuclideanLin x by
        rw [map_add, LinearMap.add_apply, add_sub_cancel_right]) ▸ norm_sub_le _ _
    linarith
  have hunit : IsUnit R_hat := by
    refine mulVec_injective_iff_isUnit.mp fun u v huv ↦ ?_
    let x : EuclideanSpace ℝ n := WithLp.toLp 2 (u - v)
    have hx0 : R_hat.toEuclideanLin x = 0 :=
      WithLp.ofLp_injective 2 (by simp [x, toLpLin_apply, mulVec_sub, huv])
    have hle := hcoerc x; rw [hx0, norm_zero] at hle
    have hRuv : R *ᵥ (u - v) = 0 := congrArg WithLp.ofLp
      (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hle hpos) (norm_nonneg _)))
    have h0 : u - v = 0 := by
      simpa only [mulVec_mulVec, nonsing_inv_mul R hdetR, one_mulVec, mulVec_zero] using
        congrArg (R⁻¹ *ᵥ ·) hRuv
    exact sub_eq_zero.mp h0
  have hdetRhat : IsUnit R_hat.det := (isUnit_iff_isUnit_det R_hat).mp hunit
  refine ⟨hunit, ?_⟩; rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  change ‖R_hat⁻¹.toEuclideanLin z‖ ≤ (1 / (1 - ‖E‖ * ‖R⁻¹‖) * ‖R⁻¹‖) * ‖z‖
  let x : EuclideanSpace ℝ n := R_hat⁻¹.toEuclideanLin z
  have hRhatx : R_hat.toEuclideanLin x = z := by
    dsimp [x]; rw [← toEuclideanLin_mul_apply_aux, mul_nonsing_inv R_hat hdetRhat]
    simp [toEuclideanLin, toLpLin_one]
  have hx_le : ‖x‖ ≤ ‖R⁻¹‖ * ‖R.toEuclideanLin x‖ := by
    have h1 : R⁻¹.toEuclideanLin (R.toEuclideanLin x) = x := by
      rw [← toEuclideanLin_mul_apply_aux, nonsing_inv_mul R hdetR]
      simp [toEuclideanLin, toLpLin_one]
    conv_lhs => rw [← h1]
    exact norm_toEuclideanLin_le_opNorm R⁻¹ _
  rw [one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀' hpos]
  exact ((mul_le_mul_of_nonneg_left hx_le hpos.le).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left (hRhatx ▸ hcoerc x) (norm_nonneg R⁻¹))

/-- Preconditioned column-factor norm bound: `‖A * R_hat⁻¹‖ ≤ 1 + √|n| * ε * ‖A‖ * ‖R_hat⁻¹‖`. -/
theorem l2_opNorm_mul_inv_le_of_perturbed_qr {A E Q_tilde : Matrix m n ℝ} {R_hat : Matrix n n ℝ}
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hR_hat : IsUnit R_hat) (hAE : A + E = Q_tilde * R_hat)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)) :
    ‖A * R_hat⁻¹‖ ≤ 1 + Real.sqrt (Fintype.card n) * ε * ‖A‖ * ‖R_hat⁻¹‖ := by
  have hdet : IsUnit R_hat.det := (isUnit_iff_isUnit_det R_hat).mp hR_hat
  have hid : A * R_hat⁻¹ = Q_tilde - E * R_hat⁻¹ := eq_sub_of_add_eq <| by
    rw [← _root_.Matrix.add_mul, hAE, _root_.Matrix.mul_assoc, mul_nonsing_inv R_hat hdet,
      _root_.Matrix.mul_one]
  exact ((hid ▸ norm_sub_le _ _).trans (add_le_add (IsUnitaryCols.l2_opNorm_le_one hQ_tilde)
    ((l2_opNorm_mul E R_hat⁻¹).trans (mul_le_mul_of_nonneg_right
      (l2_opNorm_le_sqrt_card_mul_of_frobenius_le hε hE) (norm_nonneg R_hat⁻¹))))).trans_eq
    (by ring)

/-- **Spectral norm bound for the preconditioned Gram defect `1 - Q_barᵀ * Q_bar`**. -/
theorem l2_opNorm_one_sub_transpose_mul_self_mul_inv_le {A E Q_tilde : Matrix m n ℝ}
    {R_hat : Matrix n n ℝ} (hQ_tilde : Q_tilde.IsUnitaryCols) (hR_hat : IsUnit R_hat)
    (hAE : A + E = Q_tilde * R_hat) :
    ‖1 - (A * R_hat⁻¹)ᵀ * (A * R_hat⁻¹)‖ ≤ 2 * ‖E‖ * ‖R_hat⁻¹‖ + ‖E‖ ^ 2 * ‖R_hat⁻¹‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := l2_opNorm_symm_gram_defect_le hQ_tilde R_hat⁻¹ (E := E)
  have heq : Q_tildeᵀ * E * R_hat⁻¹ + (R_hat⁻¹)ᵀ * Eᵀ * Q_tilde - (R_hat⁻¹)ᵀ * Eᵀ * E * R_hat⁻¹ =
      ((Q_tildeᵀ * E * R_hat⁻¹)ᵀ + Q_tildeᵀ * E * R_hat⁻¹) - (E * R_hat⁻¹)ᵀ * (E * R_hat⁻¹) := by
    simp only [transpose_mul, transpose_transpose, _root_.Matrix.mul_assoc]
    rw [add_comm (Q_tildeᵀ * (E * R_hat⁻¹))]
  rw [one_sub_transpose_mul_self_mul_inv_eq hQ_tilde hR_hat hAE, heq]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- **Semi-normal equations iteration matrix bound** in terms of `‖E‖ * ‖R_hat⁻¹‖` and
`R_hat.l2CondNumber`. -/
theorem l2_opNorm_semiNormalIterMatrix_le {A E Q_tilde : Matrix m n ℝ} {R_hat : Matrix n n ℝ}
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hR_hat : IsUnit R_hat) (hAE : A + E = Q_tilde * R_hat) :
    ‖semiNormalIterMatrix A R_hat‖ ≤
      (2 * ‖E‖ * ‖R_hat⁻¹‖ + ‖E‖ ^ 2 * ‖R_hat⁻¹‖ ^ 2) * R_hat.l2CondNumber := by
  let D : Matrix n n ℝ := 1 - (A * R_hat⁻¹)ᵀ * (A * R_hat⁻¹)
  rw [semiNormalIterMatrix_eq_conj_one_sub_gram A hR_hat, l2CondNumber_def]
  exact (((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
    (norm_nonneg _))).trans_eq (by ring : (‖R_hat⁻¹‖ * ‖D‖) * ‖R_hat‖ =
      ‖D‖ * (‖R_hat‖ * ‖R_hat⁻¹‖))).trans <|
    mul_le_mul_of_nonneg_right (l2_opNorm_one_sub_transpose_mul_self_mul_inv_le hQ_tilde hR_hat hAE)
      (mul_nonneg (norm_nonneg R_hat) (norm_nonneg R_hat⁻¹))
end NoDecidableEqRow

section RectCondBounds
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Condition-number bound on `qrGramPerturbation Q R E` under Frobenius perturbation `≤ ε`. -/
theorem l2_opNorm_qrGramPerturbation_le_rectCondNumber {A E Q : Matrix m n ℝ} {R : Matrix n n ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)) :
    ‖qrGramPerturbation Q R E‖ ≤ 2 * Real.sqrt (Fintype.card n) * ε * rectCondNumber A +
      (Fintype.card n : ℝ) * ε ^ 2 * rectCondNumber A ^ 2 := by
  have hER : ‖E‖ * ‖R⁻¹‖ ≤ Real.sqrt (Fintype.card n) * ε * rectCondNumber A := by
    rw [← IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hQ hR hA, rectCondNumber_def]
    exact (mul_le_mul_of_nonneg_right (l2_opNorm_le_sqrt_card_mul_of_frobenius_le hε hE)
      (norm_nonneg A.pinv)).trans_eq (by ring)
  have hER2 : ‖E‖ ^ 2 * ‖R⁻¹‖ ^ 2 ≤ (Fintype.card n : ℝ) * ε ^ 2 * rectCondNumber A ^ 2 := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg E) (norm_nonneg R⁻¹)) hER 2).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
  exact (l2_opNorm_qrGramPerturbation_le hQ R E).trans (by linarith)

/-- **Perturbed QR `R`-factor invertibility and rational inverse bound (`α < 1`)**. -/
theorem isUnit_and_l2_opNorm_inv_le_of_perturbed_qr {A E Q Q_tilde : Matrix m n ℝ}
    {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2))
    (hα : Real.sqrt (Fintype.card n) * ε * rectCondNumber A < 1) :
    IsUnit R_hat ∧
      ‖R_hat⁻¹‖ ≤ (1 / (1 - Real.sqrt (Fintype.card n) * ε * rectCondNumber A)) * ‖R⁻¹‖ ∧
      ‖R_hat⁻¹‖ ≤ (1 / (1 - Real.sqrt (Fintype.card n) * ε * rectCondNumber A)) * ‖A.pinv‖ := by
  set α : ℝ := Real.sqrt (Fintype.card n) * ε * rectCondNumber A
  have hpinv : ‖A.pinv‖ = ‖R⁻¹‖ := IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hQ hR hA
  have hER_le : ‖E‖ * ‖R⁻¹‖ ≤ α := by
    rw [← hpinv]
    exact (mul_le_mul_of_nonneg_right (l2_opNorm_le_sqrt_card_mul_of_frobenius_le hε hE)
      (norm_nonneg A.pinv)).trans_eq (by simp only [α, rectCondNumber_def]; ring)
  obtain ⟨hunit, hinv⟩ := isUnit_and_l2_opNorm_inv_le_of_perturbed_qr_opNorm hQ hR hA hQ_tilde hAE
    (hER_le.trans_lt hα)
  have hbound : ‖R_hat⁻¹‖ ≤ (1 / (1 - α)) * ‖R⁻¹‖ :=
    hinv.trans (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (sub_pos.mpr hα) (sub_le_sub_left hER_le 1)) (norm_nonneg R⁻¹))
  exact ⟨hunit, hbound, hpinv ▸ hbound⟩

private lemma two_mul_add_sq_lt_one_bounds {α : ℝ} (hα_nn : 0 ≤ α) (hquad : 2 * α + α ^ 2 < 1) :
    α < 1 ∧ 1 / (1 - α) ≤ 1 + 2 * α ∧ (1 + α) * (1 + 2 * α) ≤ 1 + 4 * α := by
  have hlt1 : α < 1 := by nlinarith [sq_nonneg α]
  exact ⟨hlt1, (div_le_iff₀ (sub_pos.mpr hlt1)).mpr (by nlinarith), by nlinarith⟩

private lemma l2CondNumber_le_div_of_perturbed_qr_aux {A E Q Q_tilde : Matrix m n ℝ}
    {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2))
    (hα : Real.sqrt (Fintype.card n) * ε * rectCondNumber A < 1) :
    R_hat.l2CondNumber ≤ ((1 + Real.sqrt (Fintype.card n) * ε * rectCondNumber A) /
      (1 - Real.sqrt (Fintype.card n) * ε * rectCondNumber A)) * rectCondNumber A := by
  set α : ℝ := Real.sqrt (Fintype.card n) * ε * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (rectCondNumber_nonneg A)
  have hRhat_le : ‖R_hat‖ ≤ (1 + α) * ‖A‖ := by
    rcases eq_or_ne A 0 with hA0 | hAne
    · have : IsEmpty n := isEmpty_of_mulVec_injective_of_eq_zero
        (IsUnitaryCols.mulVec_injective_of_eq_mul_of_isUnit hQ hR hA) hA0
      have hE0 : ‖E‖ ≤ 0 := by
        simpa [Fintype.card_eq_zero, hA0] using l2_opNorm_le_sqrt_card_mul_of_frobenius_le hε hE
      have hRhat0 : ‖R_hat‖ = 0 := (IsUnitaryCols.l2_opNorm_perturbed_r_eq hQ_tilde hAE).trans
        (by rw [hA0, zero_add]; exact le_antisymm hE0 (norm_nonneg E))
      simp [hRhat0, hA0]
    · have hle_α : Real.sqrt (Fintype.card n) * ε ≤ α :=
        le_mul_of_one_le_right (mul_nonneg (Real.sqrt_nonneg _) hε)
          (one_le_rectCondNumber_of_ne_zero hAne)
      exact (IsUnitaryCols.l2_opNorm_perturbed_r_le hQ_tilde hAE hε hE).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A))
  obtain ⟨-, -, h2⟩ := isUnit_and_l2_opNorm_inv_le_of_perturbed_qr hQ hR hA hQ_tilde hAE hε hE hα
  rw [l2CondNumber_def, rectCondNumber_def]
  exact (mul_le_mul hRhat_le h2 (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg A))).trans_eq
    (by ring)

/-- **Linearized inverse bound (`2 * α + α ^ 2 < 1`)**: `IsUnit R_hat` and
`‖R_hat⁻¹‖ ≤ (1 + 2 * α) * ‖R⁻¹‖`. -/
theorem l2_opNorm_inv_le_one_add_two_mul_of_perturbed_qr {A E Q Q_tilde : Matrix m n ℝ}
    {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) +
      (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) ^ 2 < 1) :
    IsUnit R_hat ∧
      ‖R_hat⁻¹‖ ≤ (1 + 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A)) * ‖R⁻¹‖ := by
  obtain ⟨hlt1, hdiv, -⟩ := two_mul_add_sq_lt_one_bounds
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (rectCondNumber_nonneg A)) hquad
  obtain ⟨hunit, hinv, -⟩ :=
    isUnit_and_l2_opNorm_inv_le_of_perturbed_qr hQ hR hA hQ_tilde hAE hε hE hlt1
  exact ⟨hunit, hinv.trans (mul_le_mul_of_nonneg_right hdiv (norm_nonneg R⁻¹))⟩

/-- **Condition-number bound for `R_hat` (`2 * α + α ^ 2 < 1`)**:
`R_hat.l2CondNumber ≤ (1 + α) * (1 + 2 * α) * rectCondNumber A`. -/
theorem l2CondNumber_le_of_perturbed_qr {A E Q Q_tilde : Matrix m n ℝ} {R R_hat : Matrix n n ℝ}
    (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) +
      (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) ^ 2 < 1) :
    R_hat.l2CondNumber ≤ (1 + Real.sqrt (Fintype.card n) * ε * rectCondNumber A) *
      (1 + 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A)) * rectCondNumber A := by
  have hα_nn : 0 ≤ Real.sqrt (Fintype.card n) * ε * rectCondNumber A :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (rectCondNumber_nonneg A)
  obtain ⟨hlt1, hdiv, -⟩ := two_mul_add_sq_lt_one_bounds hα_nn hquad
  refine (l2CondNumber_le_div_of_perturbed_qr_aux hQ hR hA hQ_tilde hAE hε hE hlt1).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by linarith))
    (rectCondNumber_nonneg A)

/-- **Linearized `(1 + 4 * α)` condition-number bound for `R_hat` (`2 * α + α ^ 2 < 1`)**. -/
theorem l2CondNumber_le_one_add_four_mul_of_perturbed_qr {A E Q Q_tilde : Matrix m n ℝ}
    {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) +
      (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) ^ 2 < 1) :
    R_hat.l2CondNumber ≤
      (1 + 4 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A)) * rectCondNumber A := by
  obtain ⟨-, -, hprod⟩ := two_mul_add_sq_lt_one_bounds
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (rectCondNumber_nonneg A)) hquad
  exact (l2CondNumber_le_of_perturbed_qr hQ hR hA hQ_tilde hAE hε hE hquad).trans
    (mul_le_mul_of_nonneg_right hprod (rectCondNumber_nonneg A))

private lemma semiNormal_quad_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    2 * x + x ^ 2 ≤ 2 * y + y ^ 2 := by
  nlinarith [pow_le_pow_left₀ hx hxy 2]

/-- **Explicit `κ₂(A)²` bound on `semiNormalIterMatrix` (`α < 1`)**. -/
theorem l2_opNorm_semiNormalIterMatrix_le_of_lt_one {A E Q Q_tilde : Matrix m n ℝ}
    {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2))
    (hα : Real.sqrt (Fintype.card n) * ε * rectCondNumber A < 1) :
    ‖semiNormalIterMatrix A R_hat‖ ≤
      ((2 - Real.sqrt (Fintype.card n) * ε * rectCondNumber A) *
        (1 + Real.sqrt (Fintype.card n) * ε * rectCondNumber A) /
        (1 - Real.sqrt (Fintype.card n) * ε * rectCondNumber A) ^ 3) *
        Real.sqrt (Fintype.card n) * ε * rectCondNumber A ^ 2 := by
  set α : ℝ := Real.sqrt (Fintype.card n) * ε * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (rectCondNumber_nonneg A)
  have hden_pos : 0 < 1 - α := sub_pos.mpr hα
  obtain ⟨hunit, -, hinv_pinv⟩ :=
    isUnit_and_l2_opNorm_inv_le_of_perturbed_qr hQ hR hA hQ_tilde hAE hε hE hα
  have hERhat : ‖E‖ * ‖R_hat⁻¹‖ ≤ α / (1 - α) :=
    (mul_le_mul (l2_opNorm_le_sqrt_card_mul_of_frobenius_le hε hE) hinv_pinv
      (norm_nonneg R_hat⁻¹) (by positivity)).trans_eq (by simp only [α, rectCondNumber_def]; ring)
  have hquad_le : 2 * ‖E‖ * ‖R_hat⁻¹‖ + ‖E‖ ^ 2 * ‖R_hat⁻¹‖ ^ 2 ≤
      2 * (α / (1 - α)) + (α / (1 - α)) ^ 2 := by
    have hq := semiNormal_quad_mono (mul_nonneg (norm_nonneg E) (norm_nonneg R_hat⁻¹)) hERhat
    rw [mul_pow] at hq; linarith
  have hcond := l2CondNumber_le_div_of_perturbed_qr_aux hQ hR hA hQ_tilde hAE hε hE hα
  refine ((l2_opNorm_semiNormalIterMatrix_le hQ_tilde hunit hAE).trans
    (mul_le_mul hquad_le hcond R_hat.l2CondNumber_nonneg (by positivity))).trans_eq ?_
  have hden_ne : 1 - α ≠ 0 := hden_pos.ne'
  have hα_def : α * rectCondNumber A =
      Real.sqrt (Fintype.card n) * ε * rectCondNumber A ^ 2 := by simp only [α]; ring
  calc (2 * (α / (1 - α)) + (α / (1 - α)) ^ 2) * (((1 + α) / (1 - α)) * rectCondNumber A)
      = ((2 - α) * (1 + α) / (1 - α) ^ 3) * (α * rectCondNumber A) := by field_simp; ring
    _ = ((2 - α) * (1 + α) / (1 - α) ^ 3) *
          Real.sqrt (Fintype.card n) * ε * rectCondNumber A ^ 2 := by rw [hα_def]; ring

/-- **Explicit polynomial `κ₂(A)²` bound on `semiNormalIterMatrix` (`2 * α + α ^ 2 < 1`)**. -/
theorem l2_opNorm_semiNormalIterMatrix_le_of_quad_lt_one {A E Q Q_tilde : Matrix m n ℝ}
    {R R_hat : Matrix n n ℝ} (hQ : Q.IsUnitaryCols) (hR : IsUnit R) (hA : A = Q * R)
    (hQ_tilde : Q_tilde.IsUnitaryCols) (hAE : A + E = Q_tilde * R_hat) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : Real.sqrt (∑ i : m, ∑ j : n, (E i j) ^ 2) ≤
      ε * Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2))
    (hquad : 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) +
      (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) ^ 2 < 1) :
    ‖semiNormalIterMatrix A R_hat‖ ≤
      (2 + (Real.sqrt (Fintype.card n) * ε * rectCondNumber A) *
        (1 + 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A))) *
        (1 + Real.sqrt (Fintype.card n) * ε * rectCondNumber A) *
        (1 + 2 * (Real.sqrt (Fintype.card n) * ε * rectCondNumber A)) ^ 2 *
        Real.sqrt (Fintype.card n) * ε * rectCondNumber A ^ 2 := by
  set α : ℝ := Real.sqrt (Fintype.card n) * ε * rectCondNumber A
  have hα_nn : 0 ≤ α := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε) (rectCondNumber_nonneg A)
  obtain ⟨hunit, hinv_R⟩ :=
    l2_opNorm_inv_le_one_add_two_mul_of_perturbed_qr hQ hR hA hQ_tilde hAE hε hE hquad
  have hinv_pinv : ‖R_hat⁻¹‖ ≤ (1 + 2 * α) * ‖A.pinv‖ := by
    rwa [IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hQ hR hA]
  have hERhat : ‖E‖ * ‖R_hat⁻¹‖ ≤ α * (1 + 2 * α) :=
    (mul_le_mul (l2_opNorm_le_sqrt_card_mul_of_frobenius_le hε hE) hinv_pinv
      (norm_nonneg R_hat⁻¹) (by positivity)).trans_eq (by simp only [α, rectCondNumber_def]; ring)
  have hquad_le : 2 * ‖E‖ * ‖R_hat⁻¹‖ + ‖E‖ ^ 2 * ‖R_hat⁻¹‖ ^ 2 ≤
      2 * (α * (1 + 2 * α)) + (α * (1 + 2 * α)) ^ 2 := by
    have hq := semiNormal_quad_mono (mul_nonneg (norm_nonneg E) (norm_nonneg R_hat⁻¹)) hERhat
    rw [mul_pow] at hq; linarith
  have hcond := l2CondNumber_le_of_perturbed_qr hQ hR hA hQ_tilde hAE hε hE hquad
  refine ((l2_opNorm_semiNormalIterMatrix_le hQ_tilde hunit hAE).trans
    (mul_le_mul hquad_le hcond R_hat.l2CondNumber_nonneg (by positivity))).trans_eq ?_
  simp only [α]; ring
end RectCondBounds
end PerturbedQRNorms

/-! ### 4. Wedin full-column-rank least-squares perturbation and `3 × 2` sharpness witness -/

section WedinLeastSquares

private lemma l2_opNorm_one_add_transpose_mul_self_inv_le_one {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (K : Matrix m n ℝ) :
    ‖(1 + Kᵀ * K)⁻¹‖ ≤ 1 ∧ IsUnit (1 + Kᵀ * K) ∧ ((1 + Kᵀ * K)⁻¹)ᵀ = (1 + Kᵀ * K)⁻¹ := by
  classical
  let S : Matrix n n ℝ := 1 + Kᵀ * K
  have hS_pd : S.PosDef := (show S = Kᴴ * K + ((1 : ℝ) : ℝ) • 1 by
    simp [S, conjTranspose_eq_transpose_of_trivial, add_comm]) ▸
      posDef_conjTranspose_mul_self_add_smul_one K one_pos
  have hS_unit : IsUnit S := hS_pd.isUnit
  have hdetS : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS_unit
  have hSinv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [transpose_nonsing_inv, isHermitian_iff_isSymm.mp hS_pd.isHermitian]
  refine ⟨?_, hS_unit, hSinv_symm⟩
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  change ‖S⁻¹.toEuclideanLin y‖ ≤ 1 * ‖y‖; rw [one_mul]
  let z : EuclideanSpace ℝ n := S⁻¹.toEuclideanLin y
  by_cases hz : z = 0
  · change ‖z‖ ≤ ‖y‖; rw [hz, norm_zero]; exact norm_nonneg y
  · have hSz : S.toEuclideanLin z = y := by
      dsimp [z]; rw [← toEuclideanLin_mul_apply_aux, mul_nonsing_inv S hdetS]
      simp [toEuclideanLin, toLpLin_one]
    have hinner : ⟪z, y⟫_ℝ = ‖z‖ ^ 2 + ‖K.toEuclideanLin z‖ ^ 2 := by
      rw [← hSz]; change ⟪z, (1 + Kᵀ * K).toEuclideanLin z⟫_ℝ = _
      rw [map_add, LinearMap.add_apply, inner_add_right]
      have h1 : ⟪z, (1 : Matrix n n ℝ).toEuclideanLin z⟫_ℝ = ‖z‖ ^ 2 := by
        simp [toEuclideanLin, toLpLin_one]
      have h2 : ⟪z, (Kᵀ * K).toEuclideanLin z⟫_ℝ = ‖K.toEuclideanLin z‖ ^ 2 := by
        simpa only [conjTranspose_eq_transpose_of_trivial, _root_.Matrix.mul_one, toEuclideanLin,
          toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] using
          (K.inner_toEuclideanLin_toEuclideanLin (1 : Matrix m m ℝ) z).symm
      rw [h1, h2]
    exact le_of_mul_le_mul_right
      (by nlinarith [real_inner_le_norm z y, sq_nonneg ‖K.toEuclideanLin z‖] :
        ‖z‖ * ‖z‖ ≤ ‖y‖ * ‖z‖) (norm_pos_iff.mpr hz)

section CoreDecomposition
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma l2_opNorm_one_sub_mul_transpose_le_one {Q : Matrix m n ℝ} (hQ : Q.IsUnitaryCols) :
    ‖(1 : Matrix m m ℝ) - Q * Qᵀ‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  change ‖(1 - Q * Qᵀ).toEuclideanLin v‖ ≤ 1 * ‖v‖; rw [one_mul]
  have hproj : (1 - Q * Qᵀ).toEuclideanLin v = v - Q.toEuclideanLin (Qᵀ.toEuclideanLin v) := by
    rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply_aux]
    simp [toEuclideanLin, toLpLin_one]
  have hpyth : ‖v‖ ^ 2 =
      ‖Qᵀ.toEuclideanLin v‖ ^ 2 + ‖v - Q.toEuclideanLin (Qᵀ.toEuclideanLin v)‖ ^ 2 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.norm_sq_eq_add_norm_sq_sub_proj v
  rw [hproj]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖Qᵀ.toEuclideanLin v‖])

private lemma l2_opNorm_inv_add_one_mul_transpose_le_one {Q K : Matrix m n ℝ}
    (hQTQ : Qᵀ * Q = 1) (hQTK : Qᵀ * K = 0) :
    ‖(1 + Kᵀ * K)⁻¹ * (Q + K)ᵀ‖ ≤ 1 := by
  set S : Matrix n n ℝ := 1 + Kᵀ * K
  obtain ⟨hSinv_le, hS_unit, hSinv_symm⟩ := l2_opNorm_one_add_transpose_mul_self_inv_le_one K
  have hKTQ : Kᵀ * Q = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hQTK
  have hQKTQK : (Q + K)ᵀ * (Q + K) = S := by
    simp [S, transpose_add, _root_.Matrix.add_mul, _root_.Matrix.mul_add, hQTQ, hQTK, hKTQ]
  have hLLT : (S⁻¹ * (Q + K)ᵀ) * (S⁻¹ * (Q + K)ᵀ)ᵀ = S⁻¹ := by
    calc (S⁻¹ * (Q + K)ᵀ) * (S⁻¹ * (Q + K)ᵀ)ᵀ = S⁻¹ * ((Q + K)ᵀ * (Q + K)) * (S⁻¹)ᵀ := by
            simp only [transpose_mul, transpose_transpose, _root_.Matrix.mul_assoc]
      _ = S⁻¹ := by
            rw [hQKTQK, hSinv_symm, nonsing_inv_mul S ((isUnit_iff_isUnit_det S).mp hS_unit),
              _root_.Matrix.one_mul]
  have hLT_norm : ‖(S⁻¹ * (Q + K)ᵀ)ᵀ‖ = ‖S⁻¹ * (Q + K)ᵀ‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      l2_opNorm_conjTranspose (S⁻¹ * (Q + K)ᵀ)
  have hsq : ‖S⁻¹ * (Q + K)ᵀ‖ ^ 2 = ‖S⁻¹‖ := by
    rw [sq, ← hLT_norm]
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hLLT] using
      (l2_opNorm_conjTranspose_mul_self (S⁻¹ * (Q + K)ᵀ)ᵀ).symm
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp (hsq.trans_le hSinv_le)

private lemma wedin_core_factorization {A ΔA : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    (hΔA : ‖A.pinv‖ * ‖ΔA‖ < 1) :
    Function.Injective (A + ΔA).mulVec ∧ ‖(A + ΔA).pinv‖ ≤ ‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) ∧
      ∀ b : EuclideanSpace ℝ m,
        ‖(A + ΔA).pinv.toEuclideanLin (b - A.toEuclideanLin (A.pinv.toEuclideanLin b))‖ ≤
          (‖A.pinv‖ ^ 2 * ‖ΔA‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) ^ 2) *
            ‖b - A.toEuclideanLin (A.pinv.toEuclideanLin b)‖ := by
  obtain ⟨Q, R, hQ, -, hR, hAQR⟩ := exists_thin_polar_of_mulVec_injective hA
  have hdetR : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hnormPinv : ‖R⁻¹‖ = ‖A.pinv‖ :=
    (IsUnitaryCols.l2_opNorm_pinv_eq_of_eq_mul_of_isUnit hQ hR hAQR).symm
  have hAApinv : A * A.pinv = Q * Qᵀ := by
    rw [IsUnitaryCols.pinv_eq_inv_mul_transpose hQ hR hAQR, hAQR, _root_.Matrix.mul_assoc,
      ← _root_.Matrix.mul_assoc R R⁻¹ Qᵀ, mul_nonsing_inv R hdetR, _root_.Matrix.one_mul]
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hQ
  have hR_prod_le : ‖R⁻¹‖ * ‖Qᵀ * ΔA‖ ≤ ‖A.pinv‖ * ‖ΔA‖ := by
    rw [hnormPinv]
    exact mul_le_mul_of_nonneg_left (((l2_opNorm_mul Qᵀ ΔA).trans
      (mul_le_mul_of_nonneg_right (IsUnitaryCols.l2_opNorm_transpose_le_one hQ)
        (norm_nonneg ΔA))).trans_eq (one_mul _)) (norm_nonneg A.pinv)
  obtain ⟨hM_unit, hMinv_raw⟩ := isUnit_add_and_l2_opNorm_inv_le hR (hR_prod_le.trans_lt hΔA)
  set M : Matrix n n ℝ := R + Qᵀ * ΔA
  have hdetM : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM_unit
  have hMinv_le : ‖M⁻¹‖ ≤ ‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) := by
    refine hMinv_raw.trans ?_
    rw [hnormPinv] at hR_prod_le ⊢
    exact div_le_div_of_nonneg_left (norm_nonneg A.pinv) (sub_pos.mpr hΔA)
      (sub_le_sub_left hR_prod_le 1)
  let P_perp : Matrix m m ℝ := 1 - Q * Qᵀ
  have hQTP : Qᵀ * P_perp = 0 := by
    dsimp [P_perp]; rw [_root_.Matrix.mul_sub, _root_.Matrix.mul_one, ← _root_.Matrix.mul_assoc,
      hQTQ, _root_.Matrix.one_mul, sub_self]
  let K : Matrix m n ℝ := P_perp * ΔA * M⁻¹
  have hQTK : Qᵀ * K = 0 := by
    dsimp [K]; rw [← _root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc, hQTP,
      _root_.Matrix.zero_mul, _root_.Matrix.zero_mul]
  have hKTQ : Kᵀ * Q = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hQTK
  have hfac : A + ΔA = (Q + K) * M := by
    dsimp [K, P_perp, M]
    rw [_root_.Matrix.add_mul, _root_.Matrix.mul_assoc _ M⁻¹ M, nonsing_inv_mul M hdetM,
      _root_.Matrix.mul_one, _root_.Matrix.mul_add, _root_.Matrix.sub_mul, _root_.Matrix.one_mul,
      _root_.Matrix.mul_assoc Q Qᵀ ΔA, hAQR]; abel
  set S : Matrix n n ℝ := 1 + Kᵀ * K
  obtain ⟨hSinv_le, hS_unit, -⟩ := l2_opNorm_one_add_transpose_mul_self_inv_le_one K
  have hQKTQK : (Q + K)ᵀ * (Q + K) = S := by
    simp [S, transpose_add, _root_.Matrix.add_mul, _root_.Matrix.mul_add, hQTQ, hQTK, hKTQ]
  have hgram_add : (A + ΔA)ᵀ * (A + ΔA) = Mᵀ * S * M := by
    calc (A + ΔA)ᵀ * (A + ΔA) = Mᵀ * ((Q + K)ᵀ * (Q + K)) * M := by
            rw [hfac]; simp only [transpose_mul, _root_.Matrix.mul_assoc]
      _ = Mᵀ * S * M := by rw [hQKTQK]
  have hMT_unit : IsUnit Mᵀ := (isUnit_iff_isUnit_det Mᵀ).mpr (det_transpose M ▸ hdetM)
  have hinj_add : Function.Injective (A + ΔA).mulVec :=
    (isUnit_conjTranspose_mul_self_iff_mulVec_injective (A + ΔA)).mp
      (by simpa only [conjTranspose_eq_transpose_of_trivial, hgram_add] using
        (hMT_unit.mul hS_unit).mul hM_unit)
  have hpinv_add : (A + ΔA).pinv = M⁻¹ * (S⁻¹ * (Q + K)ᵀ) := by
    rw [pinv_eq_of_mulVec_injective hinj_add]
    simp only [conjTranspose_eq_transpose_of_trivial]
    rw [hgram_add, _root_.Matrix.mul_inv_rev, _root_.Matrix.mul_inv_rev, hfac, transpose_mul]
    calc M⁻¹ * (S⁻¹ * (Mᵀ)⁻¹) * (Mᵀ * (Q + K)ᵀ)
        = M⁻¹ * S⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) * (Q + K)ᵀ := by simp only [_root_.Matrix.mul_assoc]
      _ = M⁻¹ * (S⁻¹ * (Q + K)ᵀ) := by
          rw [nonsing_inv_mul Mᵀ ((isUnit_iff_isUnit_det Mᵀ).mp hMT_unit), _root_.Matrix.mul_one,
            _root_.Matrix.mul_assoc]
  have hpinv_add_le : ‖(A + ΔA).pinv‖ ≤ ‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) := by
    rw [hpinv_add]
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul hMinv_le
      (l2_opNorm_inv_add_one_mul_transpose_le_one hQTQ hQTK) (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _))
  have hK_le : ‖K‖ ≤ ‖ΔA‖ * (‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) := by
    dsimp [K]
    exact (((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
      (norm_nonneg _))).trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (l2_opNorm_one_sub_mul_transpose_le_one hQ) (norm_nonneg ΔA)) hMinv_le (norm_nonneg M⁻¹)
        (by positivity))).trans_eq (by ring)
  refine ⟨hinj_add, hpinv_add_le, fun b ↦ ?_⟩
  set r : EuclideanSpace ℝ m := b - A.toEuclideanLin (A.pinv.toEuclideanLin b)
  have hQTr : Qᵀ.toEuclideanLin r = 0 := by
    have hr_eq : r = P_perp.toEuclideanLin b := by
      dsimp [r, P_perp]; rw [map_sub, LinearMap.sub_apply, ← hAApinv, toEuclideanLin_mul_apply_aux]
      simp [toEuclideanLin, toLpLin_one]
    rw [hr_eq, ← toEuclideanLin_mul_apply_aux, hQTP, map_zero, LinearMap.zero_apply]
  have hact_r : (A + ΔA).pinv.toEuclideanLin r = (M⁻¹ * S⁻¹ * Kᵀ).toEuclideanLin r := by
    rw [hpinv_add, toEuclideanLin_mul_apply_aux, toEuclideanLin_mul_apply_aux, transpose_add,
      map_add, LinearMap.add_apply, hQTr, zero_add, ← toEuclideanLin_mul_apply_aux,
      ← toEuclideanLin_mul_apply_aux, _root_.Matrix.mul_assoc]
  have hKT_norm : ‖Kᵀ‖ = ‖K‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose K
  have hden_ne : 1 - ‖A.pinv‖ * ‖ΔA‖ ≠ 0 := (sub_pos.mpr hΔA).ne'
  rw [hact_r]
  calc ‖(M⁻¹ * S⁻¹ * Kᵀ).toEuclideanLin r‖ ≤ ((‖M⁻¹‖ * ‖S⁻¹‖) * ‖K‖) * ‖r‖ :=
        (norm_toEuclideanLin_le_opNorm _ r).trans <| mul_le_mul_of_nonneg_right
          ((l2_opNorm_mul _ _).trans (hKT_norm ▸ mul_le_mul_of_nonneg_right
            (l2_opNorm_mul _ _) (norm_nonneg Kᵀ))) (norm_nonneg r)
    _ ≤ (((‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) * 1) *
          (‖ΔA‖ * (‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)))) * ‖r‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hMinv_le hSinv_le (norm_nonneg _) (by positivity)) hK_le
            (norm_nonneg K) (by positivity)) (norm_nonneg r)
    _ = (‖A.pinv‖ ^ 2 * ‖ΔA‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) ^ 2) * ‖r‖ := by field_simp

/-- **Stewart's full-column-rank pseudoinverse stability**: if `Function.Injective A.mulVec` and
`‖A.pinv‖ * ‖ΔA‖ < 1`, then `Function.Injective (A + ΔA).mulVec` and
`‖(A + ΔA).pinv‖ ≤ ‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)`. -/
theorem mulVec_injective_add_and_l2_opNorm_pinv_le {A ΔA : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) (hΔA : ‖A.pinv‖ * ‖ΔA‖ < 1) :
    Function.Injective (A + ΔA).mulVec ∧ ‖(A + ΔA).pinv‖ ≤ ‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) :=
  ⟨(wedin_core_factorization hA hΔA).1, (wedin_core_factorization hA hΔA).2.1⟩

/-- If `Function.Injective A.mulVec` and `‖A.pinv‖ * ‖ΔA‖ < 1`, then
`(A + ΔA).pinv.toEuclideanLin (b + Δb)` is the unique least-squares minimizer of
`(A + ΔA, b + Δb)`. -/
theorem existsUnique_isLeastSquaresSol_add_of_opNorm_mul_lt_one {A ΔA : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) (hΔA : ‖A.pinv‖ * ‖ΔA‖ < 1) (b Δb : EuclideanSpace ℝ m) :
    (A + ΔA).IsLeastSquaresSol (b + Δb) ((A + ΔA).pinv.toEuclideanLin (b + Δb)) ∧
      ∀ y : EuclideanSpace ℝ n, (A + ΔA).IsLeastSquaresSol (b + Δb) y →
        y = (A + ΔA).pinv.toEuclideanLin (b + Δb) := by
  have hinj := (mulVec_injective_add_and_l2_opNorm_pinv_le hA hΔA).1
  refine ⟨isLeastSquaresSol_pinv (A + ΔA) (b + Δb), fun y hy ↦ ?_⟩
  have heq := isLeastSquaresSol_iff_toEuclideanLin_eq.mp hy
  rw [toEuclideanLin_mul_apply_aux] at heq
  exact WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp heq))

/-- **General `(ΔA, Δb)` Wedin least-squares forward sensitivity bound**. -/
theorem norm_pinv_add_sub_le_of_mulVec_injective {A ΔA : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) (hΔA : ‖A.pinv‖ * ‖ΔA‖ < 1) (b Δb : EuclideanSpace ℝ m) :
    let x := A.pinv.toEuclideanLin b
    let r := b - A.toEuclideanLin x
    ‖(A + ΔA).pinv.toEuclideanLin (b + Δb) - x‖ ≤ (‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) *
      (‖Δb‖ + ‖ΔA‖ * ‖x‖ + (‖A.pinv‖ * ‖ΔA‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) * ‖r‖) := by
  intro x r
  obtain ⟨hinj_add, hpinv_le, hr_bound⟩ := wedin_core_factorization hA hΔA
  have hleft_inv : (A + ΔA).pinv * (A + ΔA) = 1 := by
    have hunit : IsUnit ((A + ΔA)ᴴ * (A + ΔA)).det := (isUnit_iff_isUnit_det _).mp
      ((isUnit_conjTranspose_mul_self_iff_mulVec_injective (A + ΔA)).mpr hinj_add)
    rw [pinv_eq_of_mulVec_injective hinj_add, _root_.Matrix.mul_assoc,
      nonsing_inv_mul ((A + ΔA)ᴴ * (A + ΔA)) hunit]
  have hx_fix : (A + ΔA).pinv.toEuclideanLin ((A + ΔA).toEuclideanLin x) = x := by
    rw [← toEuclideanLin_mul_apply_aux, hleft_inv]; simp [toEuclideanLin, toLpLin_one]
  have hdiff : (A + ΔA).pinv.toEuclideanLin (b + Δb) - x =
      (A + ΔA).pinv.toEuclideanLin (Δb - ΔA.toEuclideanLin x) +
        (A + ΔA).pinv.toEuclideanLin r := by
    have hb_split : b + Δb = (A + ΔA).toEuclideanLin x + (Δb - ΔA.toEuclideanLin x) + r := by
      dsimp [r]; rw [map_add, LinearMap.add_apply]; abel
    rw [hb_split, map_add, map_add, hx_fix]; abel
  have hterm1 : ‖(A + ΔA).pinv.toEuclideanLin (Δb - ΔA.toEuclideanLin x)‖ ≤
      (‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) * (‖Δb‖ + ‖ΔA‖ * ‖x‖) :=
    (norm_toEuclideanLin_le_opNorm (A + ΔA).pinv _).trans <|
      mul_le_mul hpinv_le ((norm_sub_le _ _).trans (add_le_add le_rfl
        (norm_toEuclideanLin_le_opNorm ΔA x))) (norm_nonneg _)
        (div_nonneg (norm_nonneg _) (sub_pos.mpr hΔA).le)
  have hden_ne : 1 - ‖A.pinv‖ * ‖ΔA‖ ≠ 0 := (sub_pos.mpr hΔA).ne'
  calc ‖(A + ΔA).pinv.toEuclideanLin (b + Δb) - x‖
      ≤ (‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) * (‖Δb‖ + ‖ΔA‖ * ‖x‖) +
          (‖A.pinv‖ ^ 2 * ‖ΔA‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) ^ 2) * ‖r‖ :=
        (hdiff ▸ norm_add_le _ _).trans (add_le_add hterm1 (hr_bound b))
    _ = (‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) *
          (‖Δb‖ + ‖ΔA‖ * ‖x‖ + (‖A.pinv‖ * ‖ΔA‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) * ‖r‖) := by field_simp

/-- **Wedin full-column-rank least-squares perturbation theorem**: under `Function.Injective
A.mulVec`, `0 ≤ ε`, `‖ΔA‖ ≤ ε * ‖A‖`, `‖Δb‖ ≤ ε * ‖b‖`, and `ε * rectCondNumber A < 1`,
`A + ΔA` has full column rank, `x_hat = (A + ΔA).pinv.toEuclideanLin (b + Δb)` is the unique
least-squares minimizer, and `‖x_hat - x‖` satisfies the sharp Wedin forward sensitivity bound. -/
theorem wedin_leastSquares_perturbation {A ΔA : Matrix m n ℝ} (hA : Function.Injective A.mulVec)
    (b Δb : EuclideanSpace ℝ m) {ε : ℝ} (hε : 0 ≤ ε) (hΔA : ‖ΔA‖ ≤ ε * ‖A‖)
    (hΔb : ‖Δb‖ ≤ ε * ‖b‖) (hcond : ε * rectCondNumber A < 1) :
    let x := A.pinv.toEuclideanLin b
    let r := b - A.toEuclideanLin x
    let x_hat := (A + ΔA).pinv.toEuclideanLin (b + Δb)
    Function.Injective (A + ΔA).mulVec ∧
      ((A + ΔA).IsLeastSquaresSol (b + Δb) x_hat ∧
        ∀ y : EuclideanSpace ℝ n, (A + ΔA).IsLeastSquaresSol (b + Δb) y → y = x_hat) ∧
      ‖x_hat - x‖ ≤ (ε / (1 - ε * rectCondNumber A)) * (2 * rectCondNumber A * ‖x‖ +
        (rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A)) * (‖r‖ / ‖A‖)) := by
  intro x r x_hat
  have hprod_le : ‖A.pinv‖ * ‖ΔA‖ ≤ ε * rectCondNumber A :=
    (mul_le_mul_of_nonneg_left hΔA (norm_nonneg A.pinv)).trans_eq
      (by rw [rectCondNumber_def]; ring)
  have hprod_lt : ‖A.pinv‖ * ‖ΔA‖ < 1 := hprod_le.trans_lt hcond
  refine ⟨(mulVec_injective_add_and_l2_opNorm_pinv_le hA hprod_lt).1,
    existsUnique_isLeastSquaresSol_add_of_opNorm_mul_lt_one hA hprod_lt b Δb, ?_⟩
  rcases eq_or_ne A 0 with hA0 | hAne
  · have : IsEmpty n := isEmpty_of_mulVec_injective_of_eq_zero hA hA0
    rw [Subsingleton.elim x_hat x, sub_self, norm_zero, hA0, rectCondNumber_zero, norm_zero,
      div_zero]; simp
  · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    have hden_pos : 0 < 1 - ε * rectCondNumber A := sub_pos.mpr hcond
    have hden_le : 1 - ε * rectCondNumber A ≤ 1 - ‖A.pinv‖ * ‖ΔA‖ := sub_le_sub_left hprod_le 1
    have hb_le : ‖b‖ ≤ ‖A‖ * ‖x‖ + ‖r‖ :=
      ((show b = A.toEuclideanLin x + r by simp [r]) ▸ norm_add_le _ _).trans
        (add_le_add (norm_toEuclideanLin_le_opNorm A x) le_rfl)
    have hΔb_x : ‖Δb‖ + ‖ΔA‖ * ‖x‖ ≤ ε * (2 * ‖A‖ * ‖x‖ + ‖r‖) :=
      (add_le_add (hΔb.trans (mul_le_mul_of_nonneg_left hb_le hε))
        (mul_le_mul_of_nonneg_right hΔA (norm_nonneg x))).trans_eq (by ring)
    have hratio_r : (‖A.pinv‖ * ‖ΔA‖ / (1 - ‖A.pinv‖ * ‖ΔA‖)) * ‖r‖ ≤
        (ε * rectCondNumber A / (1 - ε * rectCondNumber A)) * ‖r‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div₀ (mul_nonneg hε (rectCondNumber_nonneg A)) hprod_le hden_pos hden_le)
        (norm_nonneg r)
    have hpref : ‖A.pinv‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) ≤ ‖A.pinv‖ / (1 - ε * rectCondNumber A) :=
      div_le_div_of_nonneg_left (norm_nonneg A.pinv) hden_pos hden_le
    have hgen := norm_pinv_add_sub_le_of_mulVec_injective hA hprod_lt b Δb
    dsimp only at hgen
    refine (hgen.trans (mul_le_mul hpref (add_le_add hΔb_x hratio_r) (by positivity)
      (div_nonneg (norm_nonneg A.pinv) hden_pos.le))).trans_eq ?_
    have hA_ne : ‖A‖ ≠ 0 := hA_pos.ne'
    have _hden_ne : 1 - ε * rectCondNumber A ≠ 0 := hden_pos.ne'
    rw [rectCondNumber_def]; field_simp; ring

/-- **Zero-solution specialization (`Aᵀ *ᵥ b = 0`) with right-hand-side perturbation**. -/
theorem wedin_leastSquares_perturbation_of_transpose_mulVec_eq_zero {A ΔA : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {b Δb : EuclideanSpace ℝ m} (hb_orth : Aᵀ *ᵥ b.ofLp = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hΔA : ‖ΔA‖ ≤ ε * ‖A‖) (hΔb : ‖Δb‖ ≤ ε * ‖b‖)
    (hcond : ε * rectCondNumber A < 1) :
    A.pinv.toEuclideanLin b = 0 ∧ ‖(A + ΔA).pinv.toEuclideanLin (b + Δb)‖ ≤
      (ε / (1 - ε * rectCondNumber A)) *
        (rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A)) * (‖b‖ / ‖A‖) := by
  have hx0 : A.pinv.toEuclideanLin b = 0 := by
    rw [pinv_eq_of_mulVec_injective hA, toEuclideanLin_mul_apply_aux,
      show Aᴴ.toEuclideanLin b = 0 from WithLp.ofLp_injective 2
        (by simpa [conjTranspose_eq_transpose_of_trivial] using hb_orth), map_zero]
  obtain ⟨-, -, hbound⟩ := wedin_leastSquares_perturbation hA b Δb hε hΔA hΔb hcond
  exact ⟨hx0, by simpa only [hx0, map_zero, sub_zero, norm_zero, mul_zero, zero_add, mul_assoc]
    using hbound⟩

/-- **Pure quadratic `κ₂(A)²` specialization (`Aᵀ *ᵥ b = 0`, `Δb = 0`)**. -/
theorem wedin_leastSquares_matrix_perturbation_of_transpose_mulVec_eq_zero {A ΔA : Matrix m n ℝ}
    (hA : Function.Injective A.mulVec) {b : EuclideanSpace ℝ m} (hb_orth : Aᵀ *ᵥ b.ofLp = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hΔA : ‖ΔA‖ ≤ ε * ‖A‖) (hcond : ε * rectCondNumber A < 1) :
    ‖(A + ΔA).pinv.toEuclideanLin b‖ ≤
      (ε / (1 - ε * rectCondNumber A) ^ 2) * rectCondNumber A ^ 2 * (‖b‖ / ‖A‖) := by
  have hprod_le : ‖A.pinv‖ * ‖ΔA‖ ≤ ε * rectCondNumber A :=
    (mul_le_mul_of_nonneg_left hΔA (norm_nonneg A.pinv)).trans_eq
      (by rw [rectCondNumber_def]; ring)
  have hprod_lt : ‖A.pinv‖ * ‖ΔA‖ < 1 := hprod_le.trans_lt hcond
  have hx0 : A.pinv.toEuclideanLin b = 0 :=
    (wedin_leastSquares_perturbation_of_transpose_mulVec_eq_zero hA (Δb := 0) hb_orth hε hΔA
      (by rw [norm_zero]; positivity) hcond).1
  rcases eq_or_ne A 0 with hA0 | hAne
  · have : IsEmpty n := isEmpty_of_mulVec_injective_of_eq_zero hA hA0
    rw [Subsingleton.elim ((A + ΔA).pinv.toEuclideanLin b) 0, norm_zero, hA0, rectCondNumber_zero,
      norm_zero, div_zero]; simp
  · have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
    have hden_pos : 0 < 1 - ε * rectCondNumber A := sub_pos.mpr hcond
    have hr_bound := (wedin_core_factorization hA hprod_lt).2.2 b
    rw [hx0, map_zero, sub_zero] at hr_bound
    have hcoef : ‖A.pinv‖ ^ 2 * ‖ΔA‖ / (1 - ‖A.pinv‖ * ‖ΔA‖) ^ 2 ≤
        (ε / (1 - ε * rectCondNumber A) ^ 2) * rectCondNumber A ^ 2 / ‖A‖ := by
      refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hΔA (sq_nonneg ‖A.pinv‖))
        (sq_pos_of_pos hden_pos)
        (pow_le_pow_left₀ hden_pos.le (sub_le_sub_left hprod_le 1) 2)).trans_eq ?_
      have hA_ne : ‖A‖ ≠ 0 := hA_pos.ne'
      have _hden_ne : 1 - ε * rectCondNumber A ≠ 0 := hden_pos.ne'
      rw [rectCondNumber_def]; field_simp
    exact (hr_bound.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg b))).trans_eq (by ring)
end CoreDecomposition

section SharpWitness

private lemma l2_opNorm_diagonal_fin_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ)‖ = max a b := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left ha)).mpr fun i ↦ ?_)
    (max_le ?_ ?_)
  · fin_cases i <;> simp [Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  · simpa [Real.norm_eq_abs, abs_of_nonneg ha] using norm_le_pi_norm ![a, b] 0
  · simpa [Real.norm_eq_abs, abs_of_nonneg hb] using norm_le_pi_norm ![a, b] 1

/-- **Sharp quadratic `κ₂(A)² * (‖r‖ / ‖A‖)` attainment on `Matrix (Fin 3) (Fin 2) ℝ`**:
for `1 < σ`, `0 < ρ`, `0 < ε`, and `ε * σ < 1`, padding `diag(σ, 1)` with a third zero row,
setting `r = (0, 0, ρ)ᵀ`, and placing `-ε * σ` in entry `(2, 1)` of `ΔA` attains
`‖(A + ΔA).pinv.toEuclideanLin r‖ = (ε / (1 + ε ^ 2 * σ ^ 2)) * rectCondNumber A ^ 2 *
  (‖r‖ / ‖A‖)`. -/
theorem wedin_leastSquares_cond_sq_sharp_fin_three_two {σ ρ ε : ℝ} (hσ : 1 < σ) (hρ : 0 < ρ)
    (hε : 0 < ε) (hεσ : ε * σ < 1) :
    let A : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
    let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, ρ]
    let ΔA : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![0, 0], ![0, 0], ![0, -ε * σ]]
    Function.Injective A.mulVec ∧ ‖A‖ = σ ∧ rectCondNumber A = σ ∧ Aᵀ *ᵥ r.ofLp = 0 ∧
      ‖r‖ = ρ ∧ ‖ΔA‖ = ε * ‖A‖ ∧ ε * rectCondNumber A < 1 ∧
      ‖(A + ΔA).pinv.toEuclideanLin r‖ =
        (ε / (1 + ε ^ 2 * σ ^ 2)) * rectCondNumber A ^ 2 * (‖r‖ / ‖A‖) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
  set r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, ρ]
  set ΔA : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![0, 0], ![0, 0], ![0, -ε * σ]]
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  let Q₀ : Matrix (Fin 3) (Fin 2) ℝ := _root_.Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![σ, 1]
  have hQ₀ : Q₀.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₀, _root_.Matrix.mul_apply, Fin.sum_univ_three]
  have hR₀_unit : IsUnit R₀ := R₀.isUnit_iff_isUnit_det.mpr
    ((show R₀.det = σ by simp [R₀, det_diagonal, Fin.prod_univ_two]) ▸ hσ_pos.ne'.isUnit)
  have hR₀_inv : R₀⁻¹ = diagonal ![σ⁻¹, 1] := _root_.Matrix.inv_eq_right_inv <| by
    rw [show R₀ = diagonal ![σ, 1] from rfl, diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![σ, 1] i) * (![σ⁻¹, 1] i)) = 1 := by
      funext i; fin_cases i <;> simp [mul_inv_cancel₀ hσ_pos.ne']
    rw [hmul]; rfl
  have hAQR : A = Q₀ * R₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q₀, R₀, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  have hnormR₀ : ‖R₀‖ = σ :=
    (l2_opNorm_diagonal_fin_two hσ_pos.le zero_le_one).trans (max_eq_left hσ.le)
  have hnormR₀_inv : ‖R₀⁻¹‖ = 1 := by
    rw [hR₀_inv, l2_opNorm_diagonal_fin_two (inv_nonneg.mpr hσ_pos.le) zero_le_one]
    exact max_eq_right (inv_le_one_of_one_le₀ hσ.le)
  obtain ⟨hinjA, -, hnormA_eq, -, hcondA_eq⟩ :=
    IsUnitaryCols.thin_qr_conditioning hQ₀ hR₀_unit hAQR
  have hnormA : ‖A‖ = σ := hnormA_eq.trans hnormR₀
  have hcondA : rectCondNumber A = σ := by
    rw [hcondA_eq, l2CondNumber_def, hnormR₀, hnormR₀_inv, mul_one]
  have hATr : Aᵀ *ᵥ r.ofLp = 0 := by
    ext j; fin_cases j <;> simp [A, r, mulVec, dotProduct, Fin.sum_univ_three]
  have hnorm_r : ‖r‖ = ρ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp [r, Real.norm_eq_abs, sq_abs, Real.sqrt_sq hρ.le]
  have hΔA_gram : ΔAᴴ * ΔA = diagonal ![0, (ε * σ) ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ΔA, _root_.Matrix.mul_apply, Fin.sum_univ_three]; ring
  have hnorm_ΔA : ‖ΔA‖ = ε * ‖A‖ := by
    have hpos_εσ : 0 < ε * σ := mul_pos hε hσ_pos
    have hsq : ‖ΔA‖ ^ 2 = (ε * σ) ^ 2 := by
      rw [sq, ← l2_opNorm_conjTranspose_mul_self, hΔA_gram,
        l2_opNorm_diagonal_fin_two le_rfl (sq_nonneg _), max_eq_right (sq_nonneg _)]
    rw [hnormA]; exact (sq_eq_sq₀ (norm_nonneg ΔA) hpos_εσ.le).mp hsq
  have hgram_pert : (A + ΔA)ᴴ * (A + ΔA) = diagonal ![σ ^ 2, 1 + ε ^ 2 * σ ^ 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, ΔA, _root_.Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hden_pos : 0 < 1 + ε ^ 2 * σ ^ 2 := by positivity
  have hgram_inv : ((A + ΔA)ᴴ * (A + ΔA))⁻¹ = diagonal ![(σ ^ 2)⁻¹, (1 + ε ^ 2 * σ ^ 2)⁻¹] := by
    rw [hgram_pert]; refine _root_.Matrix.inv_eq_right_inv ?_; rw [diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦
        (![σ ^ 2, 1 + ε ^ 2 * σ ^ 2] i) * (![(σ ^ 2)⁻¹, (1 + ε ^ 2 * σ ^ 2)⁻¹] i)) = 1 := by
      funext i; fin_cases i
      · simp [mul_inv_cancel₀ (sq_pos_of_pos hσ_pos).ne']
      · simp [mul_inv_cancel₀ hden_pos.ne']
    rw [hmul]; rfl
  have hinj_add : Function.Injective (A + ΔA).mulVec :=
    (wedin_leastSquares_perturbation hinjA r 0 hε.le hnorm_ΔA.le (by rw [norm_zero]; positivity)
      (hcondA ▸ hεσ)).1
  have hx_hat_eq : (A + ΔA).pinv.toEuclideanLin r =
      WithLp.toLp 2 ![0, -(ε * σ * ρ) / (1 + ε ^ 2 * σ ^ 2)] := by
    rw [pinv_eq_of_mulVec_injective hinj_add, hgram_inv, toEuclideanLin_mul_apply_aux]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, ΔA, r, toLpLin_apply, mulVec, dotProduct, div_eq_inv_mul]; ring
  have hnorm_xhat : ‖(A + ΔA).pinv.toEuclideanLin r‖ =
      (ε / (1 + ε ^ 2 * σ ^ 2)) * rectCondNumber A ^ 2 * (‖r‖ / ‖A‖) := by
    rw [hx_hat_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, hcondA, hnorm_r, hnormA]
    have hnn : 0 ≤ (ε * σ * ρ) / (1 + ε ^ 2 * σ ^ 2) := by positivity
    simp only [_root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one,
      _root_.Matrix.cons_val_fin_one, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs,
      sq_abs, neg_div, neg_sq, Real.sqrt_sq hnn]
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hden_ne : 1 + ε ^ 2 * σ ^ 2 ≠ 0 := hden_pos.ne'
    field_simp
  exact ⟨hinjA, hnormA, hcondA, hATr, hnorm_r, hnorm_ΔA, hcondA ▸ hεσ, hnorm_xhat⟩
end SharpWitness
end WedinLeastSquares
end PaperLib.Matrix
