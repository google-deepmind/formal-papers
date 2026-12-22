module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Pivoted Hessenberg Decompositions, Pseudoinverse Conditioning, and CMRH

Develops the rectangular Moore–Penrose spectral condition number, oblique pseudoinverse subspace
residual conditioning, rectangular unit lower-triangular matrices, Krylov shift and LU-to-Hessenberg
identities, pivoted Hessenberg decompositions, and the Changing Minimal Residual Method based on
the Hessenberg process (CMRH) inside `namespace Matrix`:

1. **Rectangular Moore–Penrose spectral condition number (`Matrix.pinvCondNumber`)**: definition
   `‖A‖ * ‖A.pinv‖` under `Matrix.Norms.L2Operator`, involutive and nonsingular identities,
   lower bound `1 ≤ A.pinvCondNumber` for `A ≠ 0`, thin-QR invariance
   `(Q * R).pinvCondNumber = R.l2CondNumber`, block-diagonal pseudoinverse and spectral-norm
   formulas (`Matrix.fromBlocks_zero_pinv`, `Matrix.l2_opNorm_fromBlocks_zero`), and the general
   subspace oblique pseudoinverse residual sandwich
   (`Matrix.norm_sub_toEuclideanLin_sandwich_pinvCondNumber`).
2. **Rectangular unit lower-triangular matrices, Hessenberg closure, and Krylov matrices
   (`Matrix.IsRectUnitLowerTriangular`, `Matrix.shiftRowZero`, `Matrix.krylovMatrix`)**: prefix
   stability, full column rank under row permutations (`Function.Injective L.mulVec` and
   `L.pinv * L = 1`), left/right upper-triangular product closure of `Matrix.IsRectUpperHessenberg`,
   downward shift matrix `Matrix.shiftRowZero`, Krylov matrix shift and column-span bridges to
   `Module.End.krylovSubspace`, and the exact LU-to-Hessenberg formula
   `H = U_succ * shiftRowZero * U_k⁻¹`.
3. **Pivoted Hessenberg decompositions and CMRH (`Matrix.IsHessenbergDecomp`)**: prefix restriction,
   invertible upper-triangular equivalence between `L` / `L.firstCols` and `krylovMatrix`,
   constructive pivoted and unpivoted one-step extensions (`Matrix.hessenbergStepCoeff`,
   `Matrix.hessenbergStepResidual`) with breakdown-free pivot existence whenever the step residual
   is nonzero, exact CMRH pseudoinverse residual reduction, and the Sadok–Heyouni CMRH–GMRES
   residual comparison sandwich.
4. **Concrete low-dimensional witnesses**: `Fin 3 × Fin 2` and `Fin 3 × Fin 3` real positive and
   negative witnesses for `IsRectUnitLowerTriangular`, `IsHessenbergDecomp` (with nontrivial row
   pivoting), and `pinvCondNumber`.

## Main declarations

- `Matrix.pinvCondNumber`, `Matrix.one_le_pinvCondNumber`, `Matrix.pinvCondNumber_eq_l2CondNumber`,
  `Matrix.IsUnitaryCols.pinv_mul_of_isUnit`, `Matrix.IsUnitaryCols.pinvCondNumber_mul_of_isUnit`,
  `Matrix.fromBlocks_zero_pinv`, `Matrix.mulVec_fromBlocks_zero_injective_iff`,
  `Matrix.l2_opNorm_fromBlocks_zero`, `Matrix.pinvCondNumber_fromBlocks_zero`,
  `Matrix.pinv_mul_self_of_mulVec_injective`,
  `Matrix.norm_sub_toEuclideanLin_sandwich_pinvCondNumber`,
  `Matrix.norm_sub_toEuclideanLin_sandwich_pinvCondNumber_zero`.
- `Matrix.IsRectUnitLowerTriangular`, `Matrix.IsRectUnitLowerTriangular.firstCols`,
  `Matrix.IsRectUnitLowerTriangular.mulVec_injective`,
  `Matrix.mulVec_injective_of_permMatrix_mul_isRectUnitLowerTriangular`,
  `Matrix.pinv_mul_self_of_permMatrix_mul_isRectUnitLowerTriangular`,
  `Matrix.IsUpperTriangular.mul_isRectUpperHessenberg`,
  `Matrix.IsRectUpperHessenberg.mul_isUpperTriangular`, `Matrix.shiftRowZero`,
  `Matrix.krylovMatrix`, `Matrix.krylovMatrix_mul_shiftRowZero`,
  `Matrix.range_mulVecLin_krylovMatrix`, `Matrix.range_toEuclideanLin_krylovMatrix`,
  `Matrix.eq_mul_shiftRowZero_mul_inv_of_krylovMatrix`.
- `Matrix.IsHessenbergDecomp`, `Matrix.IsHessenbergDecomp.prefix`,
  `Matrix.IsHessenbergDecomp.exists_krylovMatrix_eq_firstCols_mul`,
  `Matrix.IsHessenbergDecomp.range_firstCols_mulVecLin_eq_krylovSubspace`,
  `Matrix.hessenbergStepCoeff`, `Matrix.hessenbergStepResidual`,
  `Matrix.IsHessenbergDecomp.exists_step_pivoted`,
  `Matrix.IsHessenbergDecomp.exists_step_unpivoted`,
  `Matrix.IsHessenbergDecomp.linearResidual_eq`,
  `Matrix.IsHessenbergDecomp.pinv_toEuclideanLin_linearResidual_eq`,
  `Matrix.IsHessenbergDecomp.norm_pinv_toEuclideanLin_linearResidual_eq`,
  `Matrix.IsHessenbergDecomp.norm_linearResidual_sandwich_pinvCondNumber`.
- `Matrix.exists_isRectUnitLowerTriangular_and_not_fin_three_two`,
  `Matrix.exists_isHessenbergDecomp_and_not_fin_three`,
  `Matrix.exists_pinvCondNumber_gt_one_and_eq_one_fin_three_two`.

## References

* Ariana N. Brown, Julianne Chung, James G. Nagy, Malena Sabaté Landman, *Inner Product Free
  Krylov Methods for Large-Scale Inverse Problems*, arXiv:2409.05239 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix

/-! ### 1. Rectangular Moore–Penrose Condition Number and Subspace Oblique Residual Conditioning -/

section PinvFullColRank
variable {R m r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype r] [DecidableEq r]

/-- Over a star-ordered field, if `D : Matrix m r R` has injective `mulVec` (full column rank),
then `D.pinv * D = 1`. -/
theorem pinv_mul_self_of_mulVec_injective {D : Matrix m r R} (hD : Function.Injective D.mulVec) :
    D.pinv * D = 1 := by
  have hdet : IsUnit (Dᴴ * D).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective D).mpr hD)
  rw [pinv_eq_of_mulVec_injective hD, Matrix.mul_assoc, (Dᴴ * D).nonsing_inv_mul hdet]

end PinvFullColRank

section PinvCondNumber
open scoped Matrix.Norms.L2Operator

private lemma norm_toEuclideanLin_le_opNorm {𝕜 p q : Type*} [RCLike 𝕜] [Fintype p]
    [Fintype q] [DecidableEq q] (M : Matrix p q 𝕜) (x : EuclideanSpace 𝕜 q) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  ContinuousLinearMap.le_opNorm
    ((toEuclideanLin (𝕜 := 𝕜) (m := p) (n := q)).trans LinearMap.toContinuousLinearMap M) x

section Basic
variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The rectangular Moore–Penrose Euclidean spectral condition number
$\kappa_2^+(A) = \|A\|_2 \|A^+\|_2$ of `A : Matrix m n 𝕜`. -/
noncomputable def pinvCondNumber (A : Matrix m n 𝕜) : ℝ := ‖A‖ * ‖A.pinv‖

/-- Definitional expansion of `Matrix.pinvCondNumber`. -/
theorem pinvCondNumber_def (A : Matrix m n 𝕜) : A.pinvCondNumber = ‖A‖ * ‖A.pinv‖ := rfl

/-- The Moore–Penrose condition number of the zero matrix is `0`. -/
@[simp, grind =] theorem pinvCondNumber_zero : (0 : Matrix m n 𝕜).pinvCondNumber = 0 := by
  rw [pinvCondNumber_def, norm_zero, zero_mul]

/-- The Moore–Penrose condition number is unconditionally nonnegative. -/
theorem pinvCondNumber_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.pinvCondNumber :=
  mul_nonneg (norm_nonneg A) (norm_nonneg A.pinv)

/-- Every nonzero rectangular matrix `A : Matrix m n 𝕜` satisfies `1 ≤ A.pinvCondNumber`. -/
theorem one_le_pinvCondNumber {A : Matrix m n 𝕜} (hA : A ≠ 0) : 1 ≤ A.pinvCondNumber := by
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hmul : 1 * ‖A‖ ≤ A.pinvCondNumber * ‖A‖ := by
    calc 1 * ‖A‖ = ‖A * A.pinv * A‖ := by rw [one_mul, mul_pinv_mul_self]
      _ ≤ ‖A * A.pinv‖ * ‖A‖ := l2_opNorm_mul (A * A.pinv) A
      _ ≤ (‖A‖ * ‖A.pinv‖) * ‖A‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul A A.pinv) (norm_nonneg A)
      _ = A.pinvCondNumber * ‖A‖ := rfl
  exact le_of_mul_le_mul_right hmul hA_pos

/-- Conjugate transposition preserves `Matrix.pinvCondNumber`. -/
@[simp, grind =] theorem pinvCondNumber_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.pinvCondNumber = A.pinvCondNumber := by
  rw [pinvCondNumber_def, pinvCondNumber_def, pinv_conjTranspose, l2_opNorm_conjTranspose,
    l2_opNorm_conjTranspose]

/-- Taking the Moore–Penrose pseudoinverse preserves `Matrix.pinvCondNumber`. -/
@[simp, grind =] theorem pinvCondNumber_pinv (A : Matrix m n 𝕜) :
    A.pinv.pinvCondNumber = A.pinvCondNumber := by
  rw [pinvCondNumber_def, pinvCondNumber_def, pinv_pinv, mul_comm]

end Basic

section Square
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- On a nonempty index type, the identity matrix has `pinvCondNumber = 1`. -/
@[simp, grind =] theorem pinvCondNumber_one [Nonempty n] :
    (1 : Matrix n n 𝕜).pinvCondNumber = 1 := by
  have hone : ‖(1 : Matrix n n 𝕜)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
  rw [pinvCondNumber_def, pinv_one, hone, mul_one]

/-- For a nonsingular square matrix `A : Matrix n n 𝕜`, `A.pinvCondNumber` agrees with
`A.l2CondNumber`. -/
theorem pinvCondNumber_eq_l2CondNumber {A : Matrix n n 𝕜} (hA : IsUnit A) :
    A.pinvCondNumber = A.l2CondNumber := by
  rw [pinvCondNumber_def, l2CondNumber_def, IsUnit.pinv_eq_inv hA]

end Square

section ThinQR

/-- Over a commutative star ring, if `Q : Matrix m r R` has unitary columns and `R₀ : Matrix r r R`
is a unit, then `(Q * R₀).mulVec` is injective. -/
theorem IsUnitaryCols.mulVec_injective_mul_of_isUnit {R m r : Type*} [CommRing R] [StarRing R]
    [Fintype m] [Fintype r] [DecidableEq r] {Q : Matrix m r R} (hQ : Q.IsUnitaryCols)
    {R₀ : Matrix r r R} (hR₀ : IsUnit R₀) :
    Function.Injective (Q * R₀).mulVec := fun x y hxy ↦ by
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hxy
  have hxy' : R₀ *ᵥ x = R₀ *ᵥ y := hQ.mulVec_injective hxy
  obtain ⟨u, rfl⟩ := hR₀
  rw [← one_mulVec x, ← u.inv_mul, ← mulVec_mulVec, hxy', mulVec_mulVec, u.inv_mul, one_mulVec]

/-- Over a star-ordered field, if `Q : Matrix m r R` has unitary columns and `R₀ : Matrix r r R` is
a unit, then `(Q * R₀).pinv = R₀⁻¹ * Qᴴ`. -/
theorem IsUnitaryCols.pinv_mul_of_isUnit {R m r : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype r] [DecidableEq r] {Q : Matrix m r R}
    (hQ : Q.IsUnitaryCols) {R₀ : Matrix r r R} (hR₀ : IsUnit R₀) :
    (Q * R₀).pinv = R₀⁻¹ * Qᴴ := by
  have hdet : IsUnit R₀.det := (isUnit_iff_isUnit_det R₀).mp hR₀
  have hRR : R₀ * R₀⁻¹ = 1 := R₀.mul_nonsing_inv hdet
  have hR'R : R₀⁻¹ * R₀ = 1 := R₀.nonsing_inv_mul hdet
  have hQQ : Qᴴ * Q = 1 := isUnitaryCols_iff.mp hQ
  have hAG : (Q * R₀) * (R₀⁻¹ * Qᴴ) = Q * Qᴴ := by
    calc (Q * R₀) * (R₀⁻¹ * Qᴴ) = Q * (R₀ * R₀⁻¹) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᴴ := by rw [hRR, Matrix.mul_one]
  have hGA : (R₀⁻¹ * Qᴴ) * (Q * R₀) = 1 := by
    calc (R₀⁻¹ * Qᴴ) * (Q * R₀) = R₀⁻¹ * (Qᴴ * Q) * R₀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQQ, Matrix.mul_one, hR'R]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (Q * R₀) * (R₀⁻¹ * Qᴴ) * (Q * R₀)
        = Q * (Qᴴ * Q) * R₀ := by rw [hAG]; simp only [Matrix.mul_assoc]
      _ = Q * R₀ := by rw [hQQ, Matrix.mul_one]
  · rw [hGA, Matrix.one_mul]
  · rw [hAG]; exact isHermitian_mul_conjTranspose_self Q
  · rw [hGA]; exact isHermitian_one

/-- Right multiplication by `Qᴴ` for unitary-column `Q : Matrix m r 𝕜` preserves the Euclidean
spectral operator norm: `‖M * Qᴴ‖ = ‖M‖`. -/
theorem IsUnitaryCols.l2_opNorm_mul_conjTranspose {𝕜 l m r : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {Q : Matrix m r 𝕜} (hQ : Q.IsUnitaryCols) (M : Matrix l r 𝕜) :
    ‖M * Qᴴ‖ = ‖M‖ := by
  classical
  rw [← l2_opNorm_conjTranspose (M * Qᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    hQ.l2_opNorm_mul, l2_opNorm_conjTranspose]

/-- Thin-QR pseudoinverse spectral norm identity: if `Q.IsUnitaryCols` and `IsUnit R₀`, then
`‖(Q * R₀).pinv‖ = ‖R₀⁻¹‖`. -/
theorem IsUnitaryCols.l2_opNorm_pinv_mul_of_isUnit {𝕜 m r : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] {Q : Matrix m r 𝕜}
    (hQ : Q.IsUnitaryCols) {R₀ : Matrix r r 𝕜} (hR₀ : IsUnit R₀) :
    ‖(Q * R₀).pinv‖ = ‖R₀⁻¹‖ := by
  rw [hQ.pinv_mul_of_isUnit hR₀, hQ.l2_opNorm_mul_conjTranspose]

/-- **Thin-QR invariance of `pinvCondNumber`**: if `Q : Matrix m r 𝕜` has unitary columns and
`R₀ : Matrix r r 𝕜` is nonsingular, then `(Q * R₀).pinvCondNumber = R₀.l2CondNumber`. -/
theorem IsUnitaryCols.pinvCondNumber_mul_of_isUnit {𝕜 m r : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] {Q : Matrix m r 𝕜}
    (hQ : Q.IsUnitaryCols) {R₀ : Matrix r r 𝕜} (hR₀ : IsUnit R₀) :
    (Q * R₀).pinvCondNumber = R₀.l2CondNumber := by
  rw [pinvCondNumber_def, l2CondNumber_def, hQ.l2_opNorm_mul, hQ.l2_opNorm_pinv_mul_of_isUnit hR₀]

end ThinQR

section BlockDiagonal

/-- Over a star-ordered field, the Moore–Penrose pseudoinverse of a block-diagonal matrix
`fromBlocks D 0 0 L` is `fromBlocks D.pinv 0 0 L.pinv`. -/
theorem fromBlocks_zero_pinv {R m₁ n₁ m₂ n₂ : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (D : Matrix m₁ n₁ R) (L : Matrix m₂ n₂ R) :
    (fromBlocks D 0 0 L).pinv = fromBlocks D.pinv 0 0 L.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      mul_pinv_mul_self]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      pinv_mul_self_mul_pinv]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
      (isHermitian_mul_pinv D).eq, (isHermitian_mul_pinv L).eq]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_zero,
      (isHermitian_pinv_mul D).eq, (isHermitian_pinv_mul L).eq]

/-- Over any non-unital non-associative semiring, left-multiplying column vectors by a
block-diagonal matrix `fromBlocks D 0 0 L` is injective if and only if both `D.mulVec` and
`L.mulVec` are injective. -/
theorem mulVec_fromBlocks_zero_injective_iff {R m₁ n₁ m₂ n₂ : Type*} [NonUnitalNonAssocSemiring R]
    [Fintype n₁] [Fintype n₂] (D : Matrix m₁ n₁ R) (L : Matrix m₂ n₂ R) :
    Function.Injective (fromBlocks D 0 0 L).mulVec ↔
      Function.Injective D.mulVec ∧ Function.Injective L.mulVec := by
  refine ⟨fun h ↦ ⟨fun x₁ y₁ hxy ↦ ?_, fun x₂ y₂ hxy ↦ ?_⟩, fun ⟨hD, hL⟩ x y hxy ↦ ?_⟩
  · have heq : (fromBlocks D 0 0 L) *ᵥ Sum.elim x₁ 0 = (fromBlocks D 0 0 L) *ᵥ Sum.elim y₁ 0 := by
      simp [fromBlocks_mulVec, hxy]
    exact funext fun j ↦ congr_fun (h heq) (Sum.inl j)
  · have heq : (fromBlocks D 0 0 L) *ᵥ Sum.elim 0 x₂ = (fromBlocks D 0 0 L) *ᵥ Sum.elim 0 y₂ := by
      simp [fromBlocks_mulVec, hxy]
    exact funext fun j ↦ congr_fun (h heq) (Sum.inr j)
  · simp only [fromBlocks_mulVec, zero_mulVec, add_zero, zero_add] at hxy
    have h1 : D *ᵥ (x ∘ Sum.inl) = D *ᵥ (y ∘ Sum.inl) :=
      funext fun i ↦ congr_fun hxy (Sum.inl i)
    have h2 : L *ᵥ (x ∘ Sum.inr) = L *ᵥ (y ∘ Sum.inr) :=
      funext fun i ↦ congr_fun hxy (Sum.inr i)
    ext (j | j)
    · exact congr_fun (hD h1) j
    · exact congr_fun (hL h2) j

/-- The Euclidean spectral operator norm of a block-diagonal matrix `fromBlocks D 0 0 L` equals
`max ‖D‖ ‖L‖`. -/
theorem l2_opNorm_fromBlocks_zero {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    (D : Matrix m₁ n₁ 𝕜) (L : Matrix m₂ n₂ 𝕜) :
    ‖fromBlocks D 0 0 L‖ = max ‖D‖ ‖L‖ := by
  set M := fromBlocks D 0 0 L
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    let x₁ : EuclideanSpace 𝕜 n₁ := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
    let x₂ : EuclideanSpace 𝕜 n₂ := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
    have hx_sq : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]; rfl
    have hMx_sq : ‖M.toEuclideanLin x‖ ^ 2 =
        ‖D.toEuclideanLin x₁‖ ^ 2 + ‖L.toEuclideanLin x₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
      have hm : (M.toEuclideanLin x).ofLp = Sum.elim (D *ᵥ x₁.ofLp) (L *ᵥ x₂.ofLp) := by
        change M *ᵥ x.ofLp = _; simp [M, fromBlocks_mulVec, x₁, x₂]
      rw [hm]; rfl
    have hD_le : ‖D.toEuclideanLin x₁‖ ≤ max ‖D‖ ‖L‖ * ‖x₁‖ :=
      (norm_toEuclideanLin_le_opNorm D x₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left ‖D‖ ‖L‖) (norm_nonneg x₁))
    have hL_le : ‖L.toEuclideanLin x₂‖ ≤ max ‖D‖ ‖L‖ * ‖x₂‖ :=
      (norm_toEuclideanLin_le_opNorm L x₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right ‖D‖ ‖L‖) (norm_nonneg x₂))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    calc ‖((M.toEuclideanLin.toContinuousLinearMap) x)‖ ^ 2
        = ‖D.toEuclideanLin x₁‖ ^ 2 + ‖L.toEuclideanLin x₂‖ ^ 2 := hMx_sq
      _ ≤ (max ‖D‖ ‖L‖ * ‖x₁‖) ^ 2 + (max ‖D‖ ‖L‖ * ‖x₂‖) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (norm_nonneg _) hD_le 2)
            (pow_le_pow_left₀ (norm_nonneg _) hL_le 2)
      _ = (max ‖D‖ ‖L‖) ^ 2 * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) := by ring
      _ = (max ‖D‖ ‖L‖ * ‖x‖) ^ 2 := by rw [← hx_sq, mul_pow]
  · have hsub : M.submatrix Sum.inl Sum.inl = D := by ext i j; rfl
    exact hsub ▸ l2_opNorm_submatrix_le M Sum.inl_injective Sum.inl_injective
  · have hsub : M.submatrix Sum.inr Sum.inr = L := by ext i j; rfl
    exact hsub ▸ l2_opNorm_submatrix_le M Sum.inr_injective Sum.inr_injective

/-- Formula for `pinvCondNumber` on a block-diagonal matrix `fromBlocks D 0 0 L`. -/
theorem pinvCondNumber_fromBlocks_zero {𝕜 m₁ n₁ m₂ n₂ : Type*} [RCLike 𝕜]
    [Fintype m₁] [DecidableEq m₁] [Fintype n₁] [DecidableEq n₁]
    [Fintype m₂] [DecidableEq m₂] [Fintype n₂] [DecidableEq n₂]
    (D : Matrix m₁ n₁ 𝕜) (L : Matrix m₂ n₂ 𝕜) :
    (fromBlocks D 0 0 L).pinvCondNumber = max ‖D‖ ‖L‖ * max ‖D.pinv‖ ‖L.pinv‖ := by
  rw [pinvCondNumber_def, fromBlocks_zero_pinv, l2_opNorm_fromBlocks_zero,
    l2_opNorm_fromBlocks_zero]

end BlockDiagonal

section ObliqueSubspaceConditioning

/-- When `D : Matrix m r 𝕜` has full column rank (`Function.Injective D.mulVec`), `D.pinv` acts as
an exact left inverse of `D` on Euclidean spaces: `D.pinv.toEuclideanLin (D.toEuclideanLin u) = u`.
-/
theorem pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective {𝕜 m r : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] {D : Matrix m r 𝕜}
    (hD : Function.Injective D.mulVec) (u : EuclideanSpace 𝕜 r) :
    D.pinv.toEuclideanLin (D.toEuclideanLin u) = u := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    pinv_mul_self_of_mulVec_injective hD, toLpLin_one, LinearMap.id_apply]

/-- **General subspace oblique pseudoinverse residual sandwich**: if every affine residual
`b - A (x₀ + s)` (`s ∈ S`) lies in `LinearMap.range D.toEuclideanLin`, `sQR ∈ S` minimizes
`‖b - A (x₀ + s)‖` over `S`, and `sLU ∈ S` minimizes `‖D.pinv (b - A (x₀ + s))‖` over `S`, then
`‖b - A (x₀ + sQR)‖ ≤ ‖b - A (x₀ + sLU)‖ ≤ D.pinvCondNumber * ‖b - A (x₀ + sQR)‖`. -/
theorem norm_sub_toEuclideanLin_sandwich_pinvCondNumber {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m} {x₀ : EuclideanSpace 𝕜 n}
    {S : Submodule 𝕜 (EuclideanSpace 𝕜 n)} (D : Matrix m r 𝕜)
    (hrange : ∀ s ∈ S, b - A.toEuclideanLin (x₀ + s) ∈ LinearMap.range D.toEuclideanLin)
    {sQR sLU : EuclideanSpace 𝕜 n} (hsQR_mem : sQR ∈ S) (hsLU_mem : sLU ∈ S)
    (hsQR : ∀ s ∈ S, ‖b - A.toEuclideanLin (x₀ + sQR)‖ ≤ ‖b - A.toEuclideanLin (x₀ + s)‖)
    (hsLU : ∀ s ∈ S,
      ‖D.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + sLU))‖ ≤
        ‖D.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + s))‖) :
    ‖b - A.toEuclideanLin (x₀ + sQR)‖ ≤ ‖b - A.toEuclideanLin (x₀ + sLU)‖ ∧
      ‖b - A.toEuclideanLin (x₀ + sLU)‖ ≤
        D.pinvCondNumber * ‖b - A.toEuclideanLin (x₀ + sQR)‖ := by
  refine ⟨hsQR sLU hsLU_mem, ?_⟩
  obtain ⟨u, hu⟩ := hrange sLU hsLU_mem
  have hproj : D.toEuclideanLin (D.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + sLU))) =
      b - A.toEuclideanLin (x₀ + sLU) := by
    rw [← hu]
    calc D.toEuclideanLin (D.pinv.toEuclideanLin (D.toEuclideanLin u))
        = (D * D.pinv * D).toEuclideanLin u := by
            simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply, Matrix.mul_assoc]
      _ = D.toEuclideanLin u := by rw [mul_pinv_mul_self]
  calc ‖b - A.toEuclideanLin (x₀ + sLU)‖
      = ‖D.toEuclideanLin (D.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + sLU)))‖ := by
          rw [hproj]
    _ ≤ ‖D‖ * ‖D.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + sLU))‖ :=
          norm_toEuclideanLin_le_opNorm D _
    _ ≤ ‖D‖ * ‖D.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + sQR))‖ :=
          mul_le_mul_of_nonneg_left (hsLU sQR hsQR_mem) (norm_nonneg D)
    _ ≤ ‖D‖ * (‖D.pinv‖ * ‖b - A.toEuclideanLin (x₀ + sQR)‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_opNorm D.pinv _) (norm_nonneg D)
    _ = D.pinvCondNumber * ‖b - A.toEuclideanLin (x₀ + sQR)‖ := by
          rw [pinvCondNumber_def, mul_assoc]

/-- Homogeneous (`x₀ = 0`) specialization of `norm_sub_toEuclideanLin_sandwich_pinvCondNumber`
directly over `sQR, sLU ∈ S`. -/
theorem norm_sub_toEuclideanLin_sandwich_pinvCondNumber_zero {𝕜 m n r : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    {A : Matrix m n 𝕜} {b : EuclideanSpace 𝕜 m} {S : Submodule 𝕜 (EuclideanSpace 𝕜 n)}
    (D : Matrix m r 𝕜)
    (hrange : ∀ s ∈ S, b - A.toEuclideanLin s ∈ LinearMap.range D.toEuclideanLin)
    {sQR sLU : EuclideanSpace 𝕜 n} (hsQR_mem : sQR ∈ S) (hsLU_mem : sLU ∈ S)
    (hsQR : ∀ s ∈ S, ‖b - A.toEuclideanLin sQR‖ ≤ ‖b - A.toEuclideanLin s‖)
    (hsLU : ∀ s ∈ S,
      ‖D.pinv.toEuclideanLin (b - A.toEuclideanLin sLU)‖ ≤
        ‖D.pinv.toEuclideanLin (b - A.toEuclideanLin s)‖) :
    ‖b - A.toEuclideanLin sQR‖ ≤ ‖b - A.toEuclideanLin sLU‖ ∧
      ‖b - A.toEuclideanLin sLU‖ ≤ D.pinvCondNumber * ‖b - A.toEuclideanLin sQR‖ := by
  simpa only [zero_add] using norm_sub_toEuclideanLin_sandwich_pinvCondNumber (x₀ := 0) D
    (by simpa only [zero_add] using hrange) hsQR_mem hsLU_mem
    (by simpa only [zero_add] using hsQR) (by simpa only [zero_add] using hsLU)

end ObliqueSubspaceConditioning
end PinvCondNumber

/-! ### 2. Rectangular Unit Lower-Triangular Matrices, Hessenberg Closure, and Krylov Matrices -/

section RectUnitLowerTriangular
variable {R : Type*}

section Defs
variable [Zero R] [One R]

/-- A rectangular matrix `L : Matrix (Fin n) (Fin k) R` is *rectangular unit lower triangular* if
`L i j = 0` strictly above the main diagonal (`i < j`) and `L ⟨j, h⟩ j = 1` along the main
diagonal (`j < n`). -/
def IsRectUnitLowerTriangular {n k : ℕ} (L : Matrix (Fin n) (Fin k) R) : Prop :=
  (∀ (i : Fin n) (j : Fin k), (i : ℕ) < (j : ℕ) → L i j = 0) ∧
    ∀ (j : Fin k) (h : (j : ℕ) < n), L ⟨j, h⟩ j = 1

/-- Definitional expansion of `Matrix.IsRectUnitLowerTriangular`. -/
theorem isRectUnitLowerTriangular_def {n k : ℕ} (L : Matrix (Fin n) (Fin k) R) :
    L.IsRectUnitLowerTriangular ↔
      (∀ (i : Fin n) (j : Fin k), (i : ℕ) < (j : ℕ) → L i j = 0) ∧
        ∀ (j : Fin k) (h : (j : ℕ) < n), L ⟨j, h⟩ j = 1 := Iff.rfl

@[simp, grind =] theorem isRectUnitLowerTriangular_iff {n k : ℕ} {L : Matrix (Fin n) (Fin k) R} :
    L.IsRectUnitLowerTriangular ↔
      (∀ (i : Fin n) (j : Fin k), (i : ℕ) < (j : ℕ) → L i j = 0) ∧
        ∀ (j : Fin k) (h : (j : ℕ) < n), L ⟨j, h⟩ j = 1 := Iff.rfl

theorem IsRectUnitLowerTriangular.apply_of_lt {n k : ℕ} {L : Matrix (Fin n) (Fin k) R}
    (hL : L.IsRectUnitLowerTriangular) {i : Fin n} {j : Fin k} (hij : (i : ℕ) < (j : ℕ)) :
    L i j = 0 := hL.1 i j hij

theorem IsRectUnitLowerTriangular.apply_diag {n k : ℕ} {L : Matrix (Fin n) (Fin k) R}
    (hL : L.IsRectUnitLowerTriangular) (j : Fin k) (hj : (j : ℕ) < n) :
    L ⟨j, hj⟩ j = 1 := hL.2 j hj

/-- Every identity matrix on `Fin n` is rectangular unit lower triangular. -/
theorem isRectUnitLowerTriangular_one {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).IsRectUnitLowerTriangular :=
  ⟨fun _ _ hij ↦ Matrix.one_apply_ne (Fin.ne_of_lt hij), fun _ _ ↦ Matrix.one_apply_eq _⟩

/-- Restricting a rectangular unit lower-triangular matrix to its leading `j ≤ k` columns preserves
`IsRectUnitLowerTriangular`. -/
theorem IsRectUnitLowerTriangular.submatrix_castLE {n j k : ℕ} {L : Matrix (Fin n) (Fin k) R}
    (hL : L.IsRectUnitLowerTriangular) (hjk : j ≤ k) :
    (L.submatrix id (Fin.castLE hjk)).IsRectUnitLowerTriangular :=
  ⟨fun i c hic ↦ hL.1 i (Fin.castLE hjk c) hic, fun c hc ↦ hL.2 (Fin.castLE hjk c) hc⟩

/-- `Matrix.firstCols` preserves `Matrix.IsRectUnitLowerTriangular`. -/
theorem IsRectUnitLowerTriangular.firstCols {n k : ℕ} {L : Matrix (Fin n) (Fin (k + 1)) R}
    (hL : L.IsRectUnitLowerTriangular) : L.firstCols.IsRectUnitLowerTriangular := by
  refine ⟨fun i j hij ↦ ?_, fun j hj ↦ ?_⟩ <;> rw [firstCols_apply]
  · exact hL.1 i j.castSucc hij
  · exact hL.2 j.castSucc hj

end Defs

section RingInjective

/-- Over any ring, if `L : Matrix (Fin n) (Fin k) R` is rectangular unit lower triangular and
`k ≤ n`, then `L.mulVec` is injective. -/
theorem IsRectUnitLowerTriangular.mulVec_injective [Ring R] {n k : ℕ}
    {L : Matrix (Fin n) (Fin k) R} (hL : L.IsRectUnitLowerTriangular) (hkn : k ≤ n) :
    Function.Injective L.mulVec := fun x y hxy ↦ by
  have hz : L *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  suffices hall : ∀ (m : ℕ) (hm : m < k), (x - y) ⟨m, hm⟩ = 0 from
    sub_eq_zero.mp (funext fun ⟨m, hm⟩ ↦ hall m hm)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hmn : m < n := lt_of_lt_of_le hm hkn
    have hrow : ∑ j : Fin k, L ⟨m, hmn⟩ j * (x - y) j = 0 := congr_fun hz ⟨m, hmn⟩
    rw [Finset.sum_eq_single ⟨m, hm⟩] at hrow
    · rwa [hL.apply_diag ⟨m, hm⟩ hmn, one_mul] at hrow
    · intro j _ hjm
      rcases lt_trichotomy (j : ℕ) m with hlt | heq | hgt
      · rw [ih j.val hlt j.isLt, mul_zero]
      · exact False.elim (hjm (Fin.ext heq))
      · rw [hL.apply_of_lt hgt, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Over any ring, if `σ.permMatrix R * L` is rectangular unit lower triangular for some row
permutation `σ : Equiv.Perm (Fin n)` and `k ≤ n`, then `L.mulVec` is injective. -/
theorem mulVec_injective_of_permMatrix_mul_isRectUnitLowerTriangular [Ring R] {n k : ℕ}
    {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin k) R}
    (hL : (σ.permMatrix R * L).IsRectUnitLowerTriangular) (hkn : k ≤ n) :
    Function.Injective L.mulVec := fun x y hxy ↦
  hL.mulVec_injective hkn (by rw [← mulVec_mulVec, ← mulVec_mulVec, hxy])

/-- Over a star-ordered field, if `σ.permMatrix R * L` is rectangular unit lower triangular and
`k ≤ n`, then `L.pinv * L = 1`. -/
theorem pinv_mul_self_of_permMatrix_mul_isRectUnitLowerTriangular
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] {n k : ℕ}
    {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin k) R}
    (hL : (σ.permMatrix R * L).IsRectUnitLowerTriangular) (hkn : k ≤ n) :
    L.pinv * L = 1 :=
  pinv_mul_self_of_mulVec_injective
    (mulVec_injective_of_permMatrix_mul_isRectUnitLowerTriangular hL hkn)

end RingInjective
end RectUnitLowerTriangular

section HessenbergProductClosure
variable {R : Type*}

/-- Left-multiplying a rectangular upper-Hessenberg matrix by a square upper-triangular matrix
preserves `Matrix.IsRectUpperHessenberg`. -/
theorem IsUpperTriangular.mul_isRectUpperHessenberg [Semiring R] {k : ℕ}
    {W : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hW : W.IsUpperTriangular)
    {H : Matrix (Fin (k + 1)) (Fin k) R} (hH : H.IsRectUpperHessenberg) :
    (W * H).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]
  intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hli : l < i
  · rw [hW hli, zero_mul]
  · rw [isRectUpperHessenberg_iff.mp hH l j (by omega), mul_zero]

/-- Right-multiplying a rectangular upper-Hessenberg matrix by a square upper-triangular matrix
preserves `Matrix.IsRectUpperHessenberg`. -/
theorem IsRectUpperHessenberg.mul_isUpperTriangular [Semiring R] {k : ℕ}
    {H : Matrix (Fin (k + 1)) (Fin k) R} (hH : H.IsRectUpperHessenberg)
    {W : Matrix (Fin k) (Fin k) R} (hW : W.IsUpperTriangular) :
    (H * W).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]
  intro i j hij; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hjl : j < l
  · rw [hW hjl, mul_zero]
  · rw [isRectUpperHessenberg_iff.mp hH i l (by omega), zero_mul]

/-- The rectangular `(k + 1) × k` downward shift matrix `Z_k = [0; I_k]` with `1` on the first
subdiagonal `i = j + 1` and `0` elsewhere. -/
def shiftRowZero {k : ℕ} [Zero R] [One R] : Matrix (Fin (k + 1)) (Fin k) R :=
  Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional expansion of `Matrix.shiftRowZero`. -/
theorem shiftRowZero_def {k : ℕ} [Zero R] [One R] :
    (shiftRowZero : Matrix (Fin (k + 1)) (Fin k) R) =
      Matrix.of fun (i : Fin (k + 1)) (j : Fin k) ↦ if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

@[simp, grind =] theorem shiftRowZero_apply {k : ℕ} [Zero R] [One R]
    (i : Fin (k + 1)) (j : Fin k) :
    (shiftRowZero : Matrix (Fin (k + 1)) (Fin k) R) i j =
      if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := rfl

/-- `Matrix.shiftRowZero` satisfies `Matrix.IsRectUpperHessenberg`. -/
theorem isRectUpperHessenberg_shiftRowZero {k : ℕ} [Zero R] [One R] :
    (shiftRowZero : Matrix (Fin (k + 1)) (Fin k) R).IsRectUpperHessenberg := by
  rw [isRectUpperHessenberg_iff]; intro i j hij; simp only [shiftRowZero_apply, ite_eq_right_iff]
  omega

/-- Sandwiching `Matrix.shiftRowZero` between upper-triangular matrices yields a rectangular
upper-Hessenberg matrix. -/
theorem isRectUpperHessenberg_mul_shiftRowZero_mul [Semiring R] {k : ℕ}
    {U₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) R} {U₁ : Matrix (Fin k) (Fin k) R}
    (hU₂ : U₂.IsUpperTriangular) (hU₁ : U₁.IsUpperTriangular) :
    (U₂ * (shiftRowZero : Matrix (Fin (k + 1)) (Fin k) R) * U₁).IsRectUpperHessenberg :=
  (hU₂.mul_isRectUpperHessenberg isRectUpperHessenberg_shiftRowZero).mul_isUpperTriangular hU₁

end HessenbergProductClosure

section KrylovMatrix

section Semiring
variable {R : Type*} [Semiring R] {n : ℕ}

/-- The order-`k` *Krylov matrix* `K_k(A, v) = [v, A v, …, A^{k-1} v] : Matrix (Fin n) (Fin k) R`.
-/
def krylovMatrix (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (k : ℕ) :
    Matrix (Fin n) (Fin k) R :=
  Matrix.of fun (i : Fin n) (j : Fin k) ↦ ((A ^ (j : ℕ)) *ᵥ v) i

/-- Definitional expansion of `Matrix.krylovMatrix`. -/
theorem krylovMatrix_def (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (k : ℕ) :
    krylovMatrix A v k = Matrix.of fun (i : Fin n) (j : Fin k) ↦ ((A ^ (j : ℕ)) *ᵥ v) i := rfl

@[simp, grind =] theorem krylovMatrix_apply (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (k : ℕ) (i : Fin n) (j : Fin k) :
    krylovMatrix A v k i j = ((A ^ (j : ℕ)) *ᵥ v) i := rfl

@[simp, grind =] theorem krylovMatrix_zero_right (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    krylovMatrix A 0 k = 0 := by ext i j; simp

/-- Restricting `krylovMatrix A v (k + 1)` to its leading `k` columns yields `krylovMatrix A v k`.
-/
@[simp, grind =] theorem krylovMatrix_firstCols (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R)
    (k : ℕ) : (krylovMatrix A v (k + 1)).firstCols = krylovMatrix A v k := by ext i j; simp

/-- **Krylov shift identity**: `krylovMatrix A v (k + 1) * shiftRowZero = A * krylovMatrix A v k`.
-/
theorem krylovMatrix_mul_shiftRowZero (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (k : ℕ) :
    krylovMatrix A v (k + 1) * shiftRowZero = A * krylovMatrix A v k := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
  · have hmul : (A * krylovMatrix A v k) i j = (A *ᵥ ((A ^ (j : ℕ)) *ᵥ v)) i := by
      simp [Matrix.mul_apply, mulVec, dotProduct]
    rw [hmul, mulVec_mulVec, ← pow_succ']; simp
  · intro l _ hl
    have hne : (l : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ hl (Fin.ext h)
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end Semiring

section CommSemiring
variable {R : Type*} [CommSemiring R] {n : ℕ}

private lemma mulVecLin_pow_apply (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (j : ℕ) :
    ((A.mulVecLin : Module.End R (Fin n → R)) ^ j) v = (A ^ j) *ᵥ v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change A.mulVecLin (((A.mulVecLin : Module.End R (Fin n → R)) ^ j) v) = _
    rw [ih, mulVecLin_apply, mulVec_mulVec, ← pow_succ']

/-- **Krylov column-span bridge (`mulVecLin` form)**: over any commutative semiring, the range of
`(krylovMatrix A v k).mulVecLin` coincides with `Module.End.krylovSubspace A.mulVecLin v k`. -/
theorem range_mulVecLin_krylovMatrix (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) (k : ℕ) :
    LinearMap.range (krylovMatrix A v k).mulVecLin =
      Module.End.krylovSubspace A.mulVecLin v k := by
  rw [Matrix.range_mulVecLin, Module.End.krylovSubspace_def]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j.val, j.isLt, ?_⟩, fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, ?_⟩⟩
  · rw [mulVecLin_pow_apply, ← hj]; rfl
  · rw [← hx, mulVecLin_pow_apply]; rfl

end CommSemiring

section RCLikeEuclidean

/-- **Krylov column-span bridge (`toEuclideanLin` form)**: over `[RCLike 𝕜]`, the range of
`(krylovMatrix A v.ofLp k).toEuclideanLin` equals `Module.End.krylovSubspace A.toEuclideanLin v k`.
-/
theorem range_toEuclideanLin_krylovMatrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (v : EuclideanSpace 𝕜 (Fin n)) (k : ℕ) :
    LinearMap.range (krylovMatrix A v.ofLp k).toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin v k := by
  let e := (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm
  have hrange : LinearMap.range (krylovMatrix A v.ofLp k).toEuclideanLin =
      (LinearMap.range (krylovMatrix A v.ofLp k).mulVecLin).map e.toLinearMap := by
    have hcomp : (krylovMatrix A v.ofLp k).toEuclideanLin =
        e.toLinearMap ∘ₗ (krylovMatrix A v.ofLp k).mulVecLin ∘ₗ
          (WithLp.linearEquiv 2 𝕜 (Fin k → 𝕜)).toLinearMap := rfl
    rw [hcomp, LinearMap.range_comp, LinearEquiv.range_comp]
  rw [hrange, range_mulVecLin_krylovMatrix, Module.End.krylovSubspace_def,
    Module.End.krylovSubspace_def, Submodule.map_span, ← Set.image_comp]
  refine congrArg (fun f : ℕ → EuclideanSpace 𝕜 (Fin n) ↦ Submodule.span 𝕜 (f '' Set.Iio k))
    (funext fun j ↦ ?_)
  dsimp only [Function.comp_apply]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ']
    change e.toLinearMap (A.mulVecLin (((A.mulVecLin : Module.End 𝕜 (Fin n → 𝕜)) ^ j) v.ofLp)) =
      A.toEuclideanLin (((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 (Fin n))) ^ j) v)
    rw [← ih]; rfl

end RCLikeEuclidean

section LUShift
variable {R : Type*} [CommRing R] {n : ℕ}

private lemma mul_right_cancel_of_mulVec_injective {m p q : Type*} [Fintype p]
    {L : Matrix m p R} (hL : Function.Injective L.mulVec) {M₁ M₂ : Matrix p q R}
    (h : L * M₁ = L * M₂) : M₁ = M₂ := by
  ext i j
  have hcol : L *ᵥ (fun r ↦ M₁ r j) = L *ᵥ (fun r ↦ M₂ r j) :=
    funext fun s ↦ Matrix.ext_iff.mpr h s j
  exact congr_fun (hL hcol) i

/-- **LU-to-Hessenberg shift identity**: if `krylovMatrix A v k = L_k * U_k`,
`krylovMatrix A v (k + 1) = L_succ * U_succ`, `A * L_k = L_succ * H`, `L_succ.mulVec` is injective,
and `IsUnit U_k`, then `H = U_succ * shiftRowZero * U_k⁻¹`. -/
theorem eq_mul_shiftRowZero_mul_inv_of_krylovMatrix {k : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {v : Fin n → R} {L_k : Matrix (Fin n) (Fin k) R} {U_k : Matrix (Fin k) (Fin k) R}
    {L_succ : Matrix (Fin n) (Fin (k + 1)) R} {U_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    {H : Matrix (Fin (k + 1)) (Fin k) R}
    (hK : krylovMatrix A v k = L_k * U_k) (hK_succ : krylovMatrix A v (k + 1) = L_succ * U_succ)
    (hAL : A * L_k = L_succ * H) (hL_inj : Function.Injective L_succ.mulVec)
    (hU_unit : IsUnit U_k) :
    H = U_succ * shiftRowZero * U_k⁻¹ := by
  have hshift := krylovMatrix_mul_shiftRowZero A v k
  rw [hK_succ, hK, Matrix.mul_assoc L_succ U_succ shiftRowZero, ← Matrix.mul_assoc A L_k U_k,
    hAL, Matrix.mul_assoc L_succ H U_k] at hshift
  have hUH : U_succ * shiftRowZero = H * U_k := mul_right_cancel_of_mulVec_injective hL_inj hshift
  have hdet : IsUnit U_k.det := (isUnit_iff_isUnit_det U_k).mp hU_unit
  calc H = H * (U_k * U_k⁻¹) := by rw [U_k.mul_nonsing_inv hdet, Matrix.mul_one]
    _ = (H * U_k) * U_k⁻¹ := (Matrix.mul_assoc H U_k U_k⁻¹).symm
    _ = U_succ * shiftRowZero * U_k⁻¹ := by rw [hUH]

/-- When the factors `U_succ` and `U_k` in `eq_mul_shiftRowZero_mul_inv_of_krylovMatrix` are upper
triangular, the induced matrix `H` is automatically rectangular upper Hessenberg. -/
theorem isRectUpperHessenberg_of_krylovMatrix_lu {k : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {v : Fin n → R} {L_k : Matrix (Fin n) (Fin k) R} {U_k : Matrix (Fin k) (Fin k) R}
    {L_succ : Matrix (Fin n) (Fin (k + 1)) R} {U_succ : Matrix (Fin (k + 1)) (Fin (k + 1)) R}
    {H : Matrix (Fin (k + 1)) (Fin k) R}
    (hK : krylovMatrix A v k = L_k * U_k) (hK_succ : krylovMatrix A v (k + 1) = L_succ * U_succ)
    (hAL : A * L_k = L_succ * H) (hL_inj : Function.Injective L_succ.mulVec)
    (hU_unit : IsUnit U_k) (hU_succ_tri : U_succ.IsUpperTriangular)
    (hU_k_tri : U_k.IsUpperTriangular) :
    H.IsRectUpperHessenberg := by
  let _ : Invertible U_k := invertibleOfIsUnitDet U_k ((isUnit_iff_isUnit_det U_k).mp hU_unit)
  rw [eq_mul_shiftRowZero_mul_inv_of_krylovMatrix hK hK_succ hAL hL_inj hU_unit]
  exact isRectUpperHessenberg_mul_shiftRowZero_mul hU_succ_tri
    (blockTriangular_inv_of_blockTriangular hU_k_tri)

end LUShift
end KrylovMatrix

/-! ### 3. Pivoted Hessenberg Decompositions, Constructive Extension, and CMRH Reduction -/

section HessenbergDecomp

section RingDefs
variable {R : Type*} [Ring R] {n k : ℕ}

/-- A `k`-step *pivoted Hessenberg decomposition* of `A : Matrix (Fin n) (Fin n) R` starting from
`r₀ : Fin n → R` with initial scale `β : R`, row permutation `σ : Equiv.Perm (Fin n)`, oblique
basis `L : Matrix (Fin n) (Fin (k + 1)) R`, and matrix `H : Matrix (Fin (k + 1)) (Fin k) R`. -/
def IsHessenbergDecomp (A : Matrix (Fin n) (Fin n) R) (r₀ : Fin n → R) (β : R)
    (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin (k + 1)) R)
    (H : Matrix (Fin (k + 1)) (Fin k) R) : Prop :=
  (σ.permMatrix R * L).IsRectUnitLowerTriangular ∧
    H.IsRectUpperHessenberg ∧ A * L.firstCols = L * H ∧ r₀ = β • fun i ↦ L i 0

/-- Definitional expansion of `Matrix.IsHessenbergDecomp`. -/
theorem isHessenbergDecomp_def (A : Matrix (Fin n) (Fin n) R) (r₀ : Fin n → R) (β : R)
    (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin (k + 1)) R)
    (H : Matrix (Fin (k + 1)) (Fin k) R) :
    A.IsHessenbergDecomp r₀ β σ L H ↔
      (σ.permMatrix R * L).IsRectUnitLowerTriangular ∧
        H.IsRectUpperHessenberg ∧ A * L.firstCols = L * H ∧ r₀ = β • fun i ↦ L i 0 := Iff.rfl

@[simp, grind =] theorem isHessenbergDecomp_iff {A : Matrix (Fin n) (Fin n) R} {r₀ : Fin n → R}
    {β : R} {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) R}
    {H : Matrix (Fin (k + 1)) (Fin k) R} :
    A.IsHessenbergDecomp r₀ β σ L H ↔
      (σ.permMatrix R * L).IsRectUnitLowerTriangular ∧
        H.IsRectUpperHessenberg ∧ A * L.firstCols = L * H ∧ r₀ = β • fun i ↦ L i 0 := Iff.rfl

namespace IsHessenbergDecomp
section Projections
variable {A : Matrix (Fin n) (Fin n) R} {r₀ : Fin n → R} {β : R} {σ : Equiv.Perm (Fin n)}
  {L : Matrix (Fin n) (Fin (k + 1)) R} {H : Matrix (Fin (k + 1)) (Fin k) R}

theorem permMatrix_mul_isRectUnitLowerTriangular (h : A.IsHessenbergDecomp r₀ β σ L H) :
    (σ.permMatrix R * L).IsRectUnitLowerTriangular := h.1

theorem isRectUpperHessenberg (h : A.IsHessenbergDecomp r₀ β σ L H) :
    H.IsRectUpperHessenberg := h.2.1

theorem mul_firstCols_eq (h : A.IsHessenbergDecomp r₀ β σ L H) :
    A * L.firstCols = L * H := h.2.2.1

theorem r₀_eq (h : A.IsHessenbergDecomp r₀ β σ L H) :
    r₀ = β • fun i ↦ L i 0 := h.2.2.2

/-- When `k + 1 ≤ n`, the `(k + 1)`-column basis `L` of a `k`-step Hessenberg decomposition has
injective `mulVec`. -/
theorem mulVec_injective (h : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k + 1 ≤ n) :
    Function.Injective L.mulVec :=
  mulVec_injective_of_permMatrix_mul_isRectUnitLowerTriangular h.1 hkn

/-- When `k ≤ n`, the leading `k`-column basis `L.firstCols` of a `k`-step Hessenberg decomposition
has injective `mulVec`. -/
theorem mulVec_firstCols_injective (h : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k ≤ n) :
    Function.Injective L.firstCols.mulVec := by
  have hfirst : (σ.permMatrix R * L.firstCols).IsRectUnitLowerTriangular := by
    rw [mul_firstCols]; exact h.1.firstCols
  exact mulVec_injective_of_permMatrix_mul_isRectUnitLowerTriangular hfirst hkn

/-- **Prefix restriction of `IsHessenbergDecomp`**: restricting `L` to its leading `j + 1` columns
and `H` to its leading `(j + 1) × j` block (`j ≤ k`) yields a `j`-step pivoted Hessenberg
decomposition. -/
theorem «prefix» {j : ℕ} (h : A.IsHessenbergDecomp r₀ β σ L H) (hjk : j ≤ k) :
    A.IsHessenbergDecomp r₀ β σ
      (L.submatrix id (Fin.castLE (Nat.add_le_add_right hjk 1)))
      (H.submatrix (Fin.castLE (Nat.add_le_add_right hjk 1)) (Fin.castLE hjk)) := by
  have hjk1 : j + 1 ≤ k + 1 := Nat.add_le_add_right hjk 1
  set Lj := L.submatrix id (Fin.castLE hjk1)
  set Hj := H.submatrix (Fin.castLE hjk1) (Fin.castLE hjk)
  refine ⟨?_, ?_, ?_, h.2.2.2⟩
  · have hmul : σ.permMatrix R * Lj = (σ.permMatrix R * L).submatrix id (Fin.castLE hjk1) := by
      ext p c; simp [Lj, Matrix.mul_apply]
    rw [hmul]; exact h.1.submatrix_castLE hjk1
  · rw [isRectUpperHessenberg_iff]; intro r c hcr
    exact isRectUpperHessenberg_iff.mp h.2.1 (Fin.castLE hjk1 r) (Fin.castLE hjk c) hcr
  · ext p c
    have hlhs : (A * Lj.firstCols) p c = (A * L.firstCols) p (Fin.castLE hjk c) := by
      simp [Lj, Matrix.mul_apply]
    rw [hlhs, Matrix.ext_iff.mpr h.2.2.1 p (Fin.castLE hjk c), Matrix.mul_apply, Matrix.mul_apply]
    have hfilter : (Finset.univ : Finset (Fin (k + 1))).filter
        (fun x : Fin (k + 1) ↦ (x : ℕ) < j + 1) = Finset.univ.image (Fin.castLE hjk1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.isLt⟩
    rw [← Finset.sum_filter_of_ne (p := fun x : Fin (k + 1) ↦ (x : ℕ) < j + 1) (fun x _ hx ↦ by
      by_contra hge
      exact hx (by rw [isRectUpperHessenberg_iff.mp h.2.1 x (Fin.castLE hjk c)
        (by dsimp; omega), mul_zero])),
      hfilter, Finset.sum_image (fun _ _ _ _ e ↦ Fin.castLE_inj.mp e)]
    rfl

end Projections
end IsHessenbergDecomp
end RingDefs

section FieldKrylovAndStep
variable {K : Type*} [Field K] {n : ℕ}

/-- **Full `(k + 1)`-column Krylov upper-triangular factorization**: over a field `K`, if
`A.IsHessenbergDecomp r₀ β σ L H` holds with `β ≠ 0` and `∀ j : Fin k, H j.succ j ≠ 0`, then
`krylovMatrix A r₀ (k + 1) = L * U` for an invertible upper-triangular matrix `U`. -/
theorem IsHessenbergDecomp.exists_krylovMatrix_succ_eq_mul {k : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {r₀ : Fin n → K} {β : K} {σ : Equiv.Perm (Fin n)}
    {L : Matrix (Fin n) (Fin (k + 1)) K} {H : Matrix (Fin (k + 1)) (Fin k) K}
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0) :
    ∃ U : Matrix (Fin (k + 1)) (Fin (k + 1)) K,
      U.IsUpperTriangular ∧ IsUnit U ∧ krylovMatrix A r₀ (k + 1) = L * U := by
  induction k with
  | zero =>
    let U : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ β
    have hU_tri : U.IsUpperTriangular := fun i j hij ↦ by fin_cases i; fin_cases j; omega
    have hU_unit : IsUnit U := by rw [isUnit_iff_isUnit_det, det_fin_one]; exact hβ.isUnit
    refine ⟨U, hU_tri, hU_unit, ?_⟩
    ext i j; fin_cases j; simp [U, Matrix.mul_apply, h.r₀_eq, mul_comm]
  | succ k ih =>
    have hpre : A.IsHessenbergDecomp r₀ β σ L.firstCols
        (H.submatrix Fin.castSucc Fin.castSucc) := by
      convert h.prefix (Nat.le_succ k) using 1
      · ext i j; simp [firstCols_apply]; rfl
      · ext i j; rfl
    obtain ⟨U₀, hU₀_tri, hU₀_unit, hK₀⟩ := ih hpre fun j ↦ hsub j.castSucc
    let w : Fin (k + 2) → K := H *ᵥ (U₀.col (Fin.last k))
    let U : Matrix (Fin (k + 2)) (Fin (k + 2)) K :=
      Matrix.of fun i j ↦ Fin.lastCases (w i) (fun c ↦ Fin.lastCases 0 (fun r ↦ U₀ r c) i) j
    have hU_tri : U.IsUpperTriangular := by
      intro i j hij
      cases j using Fin.lastCases with
      | last => exact absurd hij (not_lt_of_ge (Fin.le_last i))
      | cast c =>
        cases i using Fin.lastCases with
        | last => simp [U]
        | cast r =>
          simp only [U, Matrix.of_apply, Fin.lastCases_castSucc]
          exact hU₀_tri (Fin.castSucc_lt_castSucc_iff.mp hij)
    have hU₀_det : U₀.det ≠ 0 := ((isUnit_iff_isUnit_det U₀).mp hU₀_unit).ne_zero
    have hU₀_last : U₀ (Fin.last k) (Fin.last k) ≠ 0 := by
      rw [det_of_isUpperTriangular hU₀_tri] at hU₀_det
      exact (Finset.prod_ne_zero_iff.mp hU₀_det) (Fin.last k) (Finset.mem_univ _)
    have hw_last : w (Fin.last (k + 1)) = H (Fin.last k).succ (Fin.last k) *
        U₀ (Fin.last k) (Fin.last k) := by
      change ∑ s : Fin (k + 1), H (Fin.last (k + 1)) s * U₀ s (Fin.last k) = _
      rw [Finset.sum_eq_single (Fin.last k)]
      · rfl
      · intro s _ hs
        have hslt : (s : ℕ) < k :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp s.isLt) fun e ↦ hs (Fin.ext e)
        rw [isRectUpperHessenberg_iff.mp h.isRectUpperHessenberg (Fin.last (k + 1)) s
          (by simp; omega), zero_mul]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    have hU_unit : IsUnit U := by
      rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hU_tri, Fin.prod_univ_castSucc]
      have hprod : (∏ r : Fin (k + 1), U r.castSucc r.castSucc) = U₀.det := by
        rw [det_of_isUpperTriangular hU₀_tri]
        exact Finset.prod_congr rfl fun r _ ↦ by simp [U]
      have hlast : U (Fin.last (k + 1)) (Fin.last (k + 1)) = w (Fin.last (k + 1)) := by simp [U]
      rw [hprod, hlast, hw_last]
      exact (mul_ne_zero hU₀_det (mul_ne_zero (hsub (Fin.last k)) hU₀_last)).isUnit
    refine ⟨U, hU_tri, hU_unit, ?_⟩
    ext i j
    cases j using Fin.lastCases with
    | last =>
      have hcol_prev : (A ^ k) *ᵥ r₀ = L.firstCols *ᵥ U₀.col (Fin.last k) := by
        ext p; simpa [Matrix.mul_apply, mulVec, dotProduct] using
          Matrix.ext_iff.mpr hK₀ p (Fin.last k)
      have hcol_next : (A ^ (k + 1)) *ᵥ r₀ = L *ᵥ w := by
        rw [pow_succ', ← mulVec_mulVec, hcol_prev, mulVec_mulVec, h.mul_firstCols_eq,
          ← mulVec_mulVec]
      simpa [U, Matrix.mul_apply, mulVec, dotProduct] using congr_fun hcol_next i
    | cast c =>
      calc krylovMatrix A r₀ (k + 2) i c.castSucc
          = (L.firstCols * U₀) i c := Matrix.ext_iff.mpr hK₀ i c
        _ = ∑ r : Fin (k + 1), L i r.castSucc * U₀ r c := by
            simp only [Matrix.mul_apply, firstCols_apply]
        _ = (∑ r : Fin (k + 1), L i r.castSucc * U r.castSucc c.castSucc) +
              L i (Fin.last (k + 1)) * U (Fin.last (k + 1)) c.castSucc := by simp [U]
        _ = (L * U) i c.castSucc := by
            conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_castSucc]

private lemma range_mulVecLin_eq_of_eq_mul_isUnit {p : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin p) K}
    {U : Matrix (Fin p) (Fin p) K} (hU : IsUnit U) (hM : M₁ = M₂ * U) :
    LinearMap.range M₂.mulVecLin = LinearMap.range M₁.mulVecLin := by
  have hdet : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  have hM₂ : M₂ = M₁ * U⁻¹ := by rw [hM, Matrix.mul_assoc, U.mul_nonsing_inv hdet, Matrix.mul_one]
  exact le_antisymm
    (hM₂ ▸ mulVecLin_mul M₁ U⁻¹ ▸ LinearMap.range_comp_le_range U⁻¹.mulVecLin M₁.mulVecLin)
    (hM ▸ mulVecLin_mul M₂ U ▸ LinearMap.range_comp_le_range U.mulVecLin M₂.mulVecLin)

section FixedK
variable {k : ℕ} {A : Matrix (Fin n) (Fin n) K} {r₀ : Fin n → K} {β : K}
  {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) K}
  {H : Matrix (Fin (k + 1)) (Fin k) K}

/-- **Leading `k`-column Krylov upper-triangular factorization**: under `β ≠ 0` and
`∀ j : Fin k, H j.succ j ≠ 0`, `krylovMatrix A r₀ k = L.firstCols * U` for an invertible
upper-triangular matrix `U : Matrix (Fin k) (Fin k) K`. -/
theorem IsHessenbergDecomp.exists_krylovMatrix_eq_firstCols_mul
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0) :
    ∃ U : Matrix (Fin k) (Fin k) K,
      U.IsUpperTriangular ∧ IsUnit U ∧ krylovMatrix A r₀ k = L.firstCols * U := by
  obtain ⟨U_succ, hU_tri, hU_unit, hK⟩ := h.exists_krylovMatrix_succ_eq_mul hβ hsub
  let U : Matrix (Fin k) (Fin k) K := U_succ.submatrix Fin.castSucc Fin.castSucc
  have htri : U.IsUpperTriangular := fun i j hij ↦ hU_tri (Fin.castSucc_lt_castSucc_iff.mpr hij)
  have hdet_ne : U_succ.det ≠ 0 := ((isUnit_iff_isUnit_det U_succ).mp hU_unit).ne_zero
  rw [det_of_isUpperTriangular hU_tri, Fin.prod_univ_castSucc] at hdet_ne
  have hunit : IsUnit U := by
    rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular htri]
    exact (left_ne_zero_of_mul hdet_ne).isUnit
  refine ⟨U, htri, hunit, ?_⟩
  rw [← krylovMatrix_firstCols, hK]; ext i j
  have hzero : U_succ (Fin.last k) j.castSucc = 0 := hU_tri j.castSucc_lt_last
  calc (L * U_succ).firstCols i j
      = ∑ x : Fin (k + 1), L i x * U_succ x j.castSucc := by
          rw [firstCols_apply, Matrix.mul_apply]
    _ = (∑ r : Fin k, L i r.castSucc * U_succ r.castSucc j.castSucc) +
          L i (Fin.last k) * U_succ (Fin.last k) j.castSucc := Fin.sum_univ_castSucc _
    _ = ∑ r : Fin k, L i r.castSucc * U_succ r.castSucc j.castSucc := by
          rw [hzero, mul_zero, add_zero]
    _ = (L.firstCols * U) i j := by
          simp only [U, Matrix.mul_apply, firstCols_apply, submatrix_apply]

/-- Under `β ≠ 0` and `∀ j : Fin k, H j.succ j ≠ 0`, the `(k + 1)`-column basis `L` spans
`Module.End.krylovSubspace A.mulVecLin r₀ (k + 1)`. -/
theorem IsHessenbergDecomp.range_mulVecLin_eq_krylovSubspace
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0) :
    LinearMap.range L.mulVecLin = Module.End.krylovSubspace A.mulVecLin r₀ (k + 1) := by
  obtain ⟨U, -, hU, hK⟩ := h.exists_krylovMatrix_succ_eq_mul hβ hsub
  rw [range_mulVecLin_eq_of_eq_mul_isUnit hU hK, range_mulVecLin_krylovMatrix]

/-- **Krylov column-span theorem for `IsHessenbergDecomp`**: under `β ≠ 0` and
`∀ j : Fin k, H j.succ j ≠ 0`, `LinearMap.range L.firstCols.mulVecLin` equals
`Module.End.krylovSubspace A.mulVecLin r₀ k`. -/
theorem IsHessenbergDecomp.range_firstCols_mulVecLin_eq_krylovSubspace
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0) :
    LinearMap.range L.firstCols.mulVecLin = Module.End.krylovSubspace A.mulVecLin r₀ k := by
  obtain ⟨U, -, hU, hK⟩ := h.exists_krylovMatrix_eq_firstCols_mul hβ hsub
  rw [range_mulVecLin_eq_of_eq_mul_isUnit hU hK, range_mulVecLin_krylovMatrix]

end FixedK

/-- Forward-substitution Hessenberg coefficient vector `h_k ∈ Fin (k + 1) → K` for extending a
`k`-step pivoted Hessenberg decomposition (`k + 1 ≤ n`). -/
noncomputable def hessenbergStepCoeff {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin (k + 1)) K) (hk : k + 1 ≤ n) :
    Fin (k + 1) → K :=
  ((σ.permMatrix K * L).submatrix (Fin.castLE hk) id)⁻¹ *ᵥ
    fun r : Fin (k + 1) ↦ (A *ᵥ L.col (Fin.last k)) (σ (Fin.castLE hk r))

/-- Definitional expansion of `Matrix.hessenbergStepCoeff`. -/
theorem hessenbergStepCoeff_def {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin (k + 1)) K) (hk : k + 1 ≤ n) :
    hessenbergStepCoeff A σ L hk =
      ((σ.permMatrix K * L).submatrix (Fin.castLE hk) id)⁻¹ *ᵥ
        fun r : Fin (k + 1) ↦ (A *ᵥ L.col (Fin.last k)) (σ (Fin.castLE hk r)) := rfl

/-- Step residual vector `w = A *ᵥ L.col (Fin.last k) - L *ᵥ hessenbergStepCoeff A σ L hk` for the
one-step pivoted Hessenberg process (`k + 1 ≤ n`). -/
noncomputable def hessenbergStepResidual {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin (k + 1)) K) (hk : k + 1 ≤ n) :
    Fin n → K :=
  A *ᵥ L.col (Fin.last k) - L *ᵥ hessenbergStepCoeff A σ L hk

/-- Definitional expansion of `Matrix.hessenbergStepResidual`. -/
theorem hessenbergStepResidual_def {k : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin (k + 1)) K) (hk : k + 1 ≤ n) :
    hessenbergStepResidual A σ L hk =
      A *ᵥ L.col (Fin.last k) - L *ᵥ hessenbergStepCoeff A σ L hk := rfl

private lemma permMatrix_mul_apply_fin {m : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin m) K) (i : Fin n) (j : Fin m) :
    (σ.permMatrix K * M) i j = M (σ i) j := by
  change (σ.permMatrix K *ᵥ fun r ↦ M r j) i = M (σ i) j
  rw [permMatrix_mulVec]; rfl

section StepExtension
variable {k : ℕ} {A : Matrix (Fin n) (Fin n) K} {r₀ : Fin n → K} {β : K}
  {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) K}
  {H : Matrix (Fin (k + 1)) (Fin k) K}

/-- The Hessenberg step residual `hessenbergStepResidual` vanishes on the first `k + 1` permuted
row indices `σ (Fin.castLE hk r)`. -/
theorem IsHessenbergDecomp.hessenbergStepResidual_perm_eq_zero
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hk : k + 1 ≤ n) (r : Fin (k + 1)) :
    hessenbergStepResidual A σ L hk (σ (Fin.castLE hk r)) = 0 := by
  set T : Matrix (Fin (k + 1)) (Fin (k + 1)) K :=
    (σ.permMatrix K * L).submatrix (Fin.castLE hk) id
  have hT_low : T.IsLowerTriangular := fun i j hij ↦ h.1.apply_of_lt (by simpa using hij)
  have hT_diag : ∀ i : Fin (k + 1), T i i = 1 := fun i ↦
    h.1.apply_diag i (lt_of_lt_of_le i.isLt hk)
  have hT_det : IsUnit T.det := by rw [det_of_isLowerTriangular T hT_low]; simp [hT_diag]
  have hTh : (T *ᵥ hessenbergStepCoeff A σ L hk) r =
      (A *ᵥ L.col (Fin.last k)) (σ (Fin.castLE hk r)) := by
    dsimp only [hessenbergStepCoeff]; rw [mulVec_mulVec, T.mul_nonsing_inv hT_det, one_mulVec]
  have hT_mulVec : (T *ᵥ hessenbergStepCoeff A σ L hk) r =
      (L *ᵥ hessenbergStepCoeff A σ L hk) (σ (Fin.castLE hk r)) := by
    simp only [T, mulVec, dotProduct, submatrix_apply, id_eq, permMatrix_mul_apply_fin]
  rw [hessenbergStepResidual_def, Pi.sub_apply, ← hT_mulVec, hTh, sub_self]

/-- **Breakdown-free pivot existence**: if `k + 1 < n` and `hessenbergStepResidual A σ L hk.le ≠ 0`,
there exists a pivot index `p : Fin n` with `k + 1 ≤ (p : ℕ)` and
`hessenbergStepResidual A σ L hk.le (σ p) ≠ 0`. -/
theorem IsHessenbergDecomp.exists_pivot_of_hessenbergStepResidual_ne_zero
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hk : k + 1 < n)
    (hw : hessenbergStepResidual A σ L hk.le ≠ 0) :
    ∃ p : Fin n, k + 1 ≤ (p : ℕ) ∧ hessenbergStepResidual A σ L hk.le (σ p) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  refine ⟨σ.symm i, ?_, by simpa using hi⟩
  by_contra hlt; push Not at hlt
  have hzero := h.hessenbergStepResidual_perm_eq_zero hk.le ⟨(σ.symm i : ℕ), hlt⟩
  have hcast : Fin.castLE hk.le ⟨(σ.symm i : ℕ), hlt⟩ = σ.symm i := Fin.ext rfl
  rw [hcast, Equiv.apply_symm_apply] at hzero; exact hi hzero

/-- **Constructive one-step pivoted extension of `IsHessenbergDecomp`**: when `k + 1 < n` and pivot
index `p : Fin n` (`k + 1 ≤ (p : ℕ)`) has `hessenbergStepResidual A σ L hk.le (σ p) ≠ 0`, swapping
`⟨k + 1, hk⟩` with `p` extends `(L, H)` to a `(k + 1)`-step pivoted Hessenberg decomposition with
nonzero bottom subdiagonal entry `hessenbergStepResidual A σ L hk.le (σ p)`. -/
theorem IsHessenbergDecomp.exists_step_pivoted
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hk : k + 1 < n) {p : Fin n} (hp : k + 1 ≤ (p : ℕ))
    (hpiv : hessenbergStepResidual A σ L hk.le (σ p) ≠ 0) :
    ∃ (L_ext : Matrix (Fin n) (Fin (k + 2)) K) (H_ext : Matrix (Fin (k + 2)) (Fin (k + 1)) K),
      L_ext.firstCols = L ∧
      H_ext.submatrix Fin.castSucc Fin.castSucc = H ∧
      H_ext (Fin.last k).succ (Fin.last k) = hessenbergStepResidual A σ L hk.le (σ p) ∧
      A.IsHessenbergDecomp r₀ β (σ * Equiv.swap ⟨k + 1, hk⟩ p) L_ext H_ext := by
  set w := hessenbergStepResidual A σ L hk.le
  set hcol := hessenbergStepCoeff A σ L hk.le
  set α := w (σ p)
  set σ' := σ * Equiv.swap ⟨k + 1, hk⟩ p
  let L_ext : Matrix (Fin n) (Fin (k + 2)) K :=
    Matrix.of fun i j ↦ Fin.lastCases (α⁻¹ * w i) (fun c ↦ L i c) j
  let H_ext : Matrix (Fin (k + 2)) (Fin (k + 1)) K :=
    Matrix.of fun i j ↦
      Fin.lastCases (Fin.lastCases α (fun r ↦ hcol r) i)
        (fun c ↦ Fin.lastCases 0 (fun r ↦ H r c) i) j
  have hswap_lt : ∀ i : Fin n, (i : ℕ) < k + 1 → σ' i = σ i := fun i hi ↦ by
    have h1 : i ≠ ⟨k + 1, hk⟩ := fun e ↦ by have := congrArg Fin.val e; dsimp at this; omega
    have h2 : i ≠ p := fun e ↦ by subst e; omega
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfirst : L_ext.firstCols = L := by ext i j; simp [L_ext]
  refine ⟨L_ext, H_ext, hfirst, by ext i j; simp [H_ext], by simp [H_ext], ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
    · rw [permMatrix_mul_apply_fin]
      cases j using Fin.lastCases with
      | last =>
        have hi : (i : ℕ) < k + 1 := by simpa using hij
        have hcast : i = Fin.castLE hk.le ⟨(i : ℕ), hi⟩ := Fin.ext rfl
        have hw0 : w (σ (Fin.castLE hk.le ⟨(i : ℕ), hi⟩)) = 0 :=
          h.hessenbergStepResidual_perm_eq_zero hk.le ⟨(i : ℕ), hi⟩
        simp only [L_ext, Matrix.of_apply, Fin.lastCases_last, hswap_lt i hi]
        rw [hcast, hw0, mul_zero]
      | cast c =>
        have hi : (i : ℕ) < k + 1 := lt_trans (by simpa using hij) c.isLt
        simp only [L_ext, Matrix.of_apply, Fin.lastCases_castSucc, hswap_lt i hi]
        rw [← permMatrix_mul_apply_fin σ L]
        exact h.1.apply_of_lt (by simpa using hij)
    · rw [permMatrix_mul_apply_fin]
      cases j using Fin.lastCases with
      | last =>
        have hidx : (⟨(Fin.last (k + 1) : ℕ), hj⟩ : Fin n) = ⟨k + 1, hk⟩ := Fin.ext rfl
        have hσ' : σ' ⟨k + 1, hk⟩ = σ p := by simp [σ', Equiv.Perm.mul_apply]
        simp only [L_ext, Matrix.of_apply, Fin.lastCases_last, hidx, hσ']
        exact inv_mul_cancel₀ hpiv
      | cast c =>
        simp only [L_ext, Matrix.of_apply, Fin.lastCases_castSucc,
          hswap_lt ⟨(c.castSucc : ℕ), hj⟩ c.isLt]
        rw [← permMatrix_mul_apply_fin σ L]
        exact h.1.apply_diag c hj
  · rw [isRectUpperHessenberg_iff]; intro i j hij
    cases j using Fin.lastCases with
    | last => have : (i : ℕ) ≤ k + 1 := Nat.lt_succ_iff.mp i.isLt; simp at hij; omega
    | cast c =>
      cases i using Fin.lastCases with
      | last => simp [H_ext]
      | cast r =>
        simp only [H_ext, Matrix.of_apply, Fin.lastCases_castSucc]
        exact isRectUpperHessenberg_iff.mp h.isRectUpperHessenberg r c (by simpa using hij)
  · rw [hfirst]; ext i j
    cases j using Fin.lastCases with
    | last =>
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [L_ext, H_ext, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
      have hαw : α⁻¹ * w i * α = w i := by
        rw [mul_assoc, mul_comm (w i) α, ← mul_assoc, inv_mul_cancel₀ hpiv, one_mul]
      have hsum : ∑ r : Fin (k + 1), L i r * hcol r = (L *ᵥ hcol) i := rfl
      have hlhs : ∑ x : Fin n, A i x * L x (Fin.last k) = (A *ᵥ L.col (Fin.last k)) i := rfl
      have hw_def : w i = (A *ᵥ L.col (Fin.last k)) i - (L *ᵥ hcol) i := rfl
      rw [hαw, hsum, hlhs, hw_def, add_sub_cancel]
    | cast c =>
      calc (A * L) i c.castSucc
          = (A * L.firstCols) i c := by simp [Matrix.mul_apply]
        _ = ∑ r : Fin (k + 1), L i r * H r c := by
            rw [Matrix.ext_iff.mpr h.mul_firstCols_eq i c, Matrix.mul_apply]
        _ = (∑ r : Fin (k + 1), L_ext i r.castSucc * H_ext r.castSucc c.castSucc) +
              L_ext i (Fin.last (k + 1)) * H_ext (Fin.last (k + 1)) c.castSucc := by
            simp [L_ext, H_ext]
        _ = (L_ext * H_ext) i c.castSucc := by
            conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · have hL0 : ∀ i, L_ext i 0 = L i 0 := fun i ↦ by
      change Fin.lastCases (α⁻¹ * w i) (fun c ↦ L i c) 0 = L i 0
      rw [← Fin.castSucc_zero, Fin.lastCases_castSucc]
    rw [h.r₀_eq]; ext i; simp [hL0]

/-- **Constructive one-step unpivoted extension of `IsHessenbergDecomp`**: when `k + 1 < n` and the
unpivoted entry `hessenbergStepResidual A σ L hk.le (σ ⟨k + 1, hk⟩)` is nonzero, `(L, H)` extends
to step `k + 1` with the same row permutation `σ`. -/
theorem IsHessenbergDecomp.exists_step_unpivoted
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hk : k + 1 < n)
    (hpiv : hessenbergStepResidual A σ L hk.le (σ ⟨k + 1, hk⟩) ≠ 0) :
    ∃ (L_ext : Matrix (Fin n) (Fin (k + 2)) K) (H_ext : Matrix (Fin (k + 2)) (Fin (k + 1)) K),
      L_ext.firstCols = L ∧
      H_ext.submatrix Fin.castSucc Fin.castSucc = H ∧
      H_ext (Fin.last k).succ (Fin.last k) =
        hessenbergStepResidual A σ L hk.le (σ ⟨k + 1, hk⟩) ∧
      A.IsHessenbergDecomp r₀ β σ L_ext H_ext := by
  have hswap : σ * Equiv.swap ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = σ := by ext x; simp
  obtain ⟨L_ext, H_ext, h1, h2, h3, h4⟩ :=
    h.exists_step_pivoted hk (le_rfl : k + 1 ≤ (⟨k + 1, hk⟩ : Fin n).val) hpiv
  exact ⟨L_ext, H_ext, h1, h2, h3, hswap ▸ h4⟩

end StepExtension
end FieldKrylovAndStep

section CMRHReduction
open scoped Matrix.Norms.L2Operator InnerProductSpace
variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- Euclidean Krylov column-span theorem for `IsHessenbergDecomp`: under `β ≠ 0` and
`∀ j : Fin k, H j.succ j ≠ 0`, `LinearMap.range L.firstCols.toEuclideanLin` equals
`Module.End.krylovSubspace A.toEuclideanLin r₀E k`. -/
theorem IsHessenbergDecomp.range_firstCols_toEuclideanLin_eq_krylovSubspace
    {A : Matrix (Fin n) (Fin n) 𝕜} {r₀E : EuclideanSpace 𝕜 (Fin n)} {β : 𝕜}
    {σ : Equiv.Perm (Fin n)} {L : Matrix (Fin n) (Fin (k + 1)) 𝕜}
    {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}
    (h : A.IsHessenbergDecomp r₀E.ofLp β σ L H) (hβ : β ≠ 0) (hsub : ∀ j : Fin k, H j.succ j ≠ 0) :
    LinearMap.range L.firstCols.toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin r₀E k := by
  let e := (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm
  have hfirst : LinearMap.range L.firstCols.toEuclideanLin =
      (LinearMap.range L.firstCols.mulVecLin).map e.toLinearMap := by
    have hcomp : L.firstCols.toEuclideanLin =
        e.toLinearMap ∘ₗ L.firstCols.mulVecLin ∘ₗ
          (WithLp.linearEquiv 2 𝕜 (Fin k → 𝕜)).toLinearMap := rfl
    rw [hcomp, LinearMap.range_comp, LinearEquiv.range_comp]
  have hkry : LinearMap.range (krylovMatrix A r₀E.ofLp k).toEuclideanLin =
      (LinearMap.range (krylovMatrix A r₀E.ofLp k).mulVecLin).map e.toLinearMap := by
    have hcomp : (krylovMatrix A r₀E.ofLp k).toEuclideanLin =
        e.toLinearMap ∘ₗ (krylovMatrix A r₀E.ofLp k).mulVecLin ∘ₗ
          (WithLp.linearEquiv 2 𝕜 (Fin k → 𝕜)).toLinearMap := rfl
    rw [hcomp, LinearMap.range_comp, LinearEquiv.range_comp]
  rw [hfirst, h.range_firstCols_mulVecLin_eq_krylovSubspace hβ hsub,
    ← range_mulVecLin_krylovMatrix, ← hkry, range_toEuclideanLin_krylovMatrix]

section ResidualIdentities
variable {A : Matrix (Fin n) (Fin n) 𝕜} {r₀ : Fin n → 𝕜} {β : 𝕜} {σ : Equiv.Perm (Fin n)}
  {L : Matrix (Fin n) (Fin (k + 1)) 𝕜} {H : Matrix (Fin (k + 1)) (Fin k) 𝕜}

/-- **Exact Hessenberg residual factorization**: for any `k`-step pivoted Hessenberg decomposition
and `(b - A.toEuclideanLin x₀).ofLp = r₀`,
`A.linearResidual b (x₀ + L.firstCols.toEuclideanLin y) = L.toEuclideanLin (β • e₀ - H y)`. -/
theorem IsHessenbergDecomp.linearResidual_eq (h : A.IsHessenbergDecomp r₀ β σ L H)
    {b x₀ : EuclideanSpace 𝕜 (Fin n)} (hr₀ : (b - A.toEuclideanLin x₀).ofLp = r₀)
    (y : EuclideanSpace 𝕜 (Fin k)) :
    A.linearResidual b (x₀ + L.firstCols.toEuclideanLin y) =
      L.toEuclideanLin (β • EuclideanSpace.single 0 1 - H.toEuclideanLin y) := by
  have hres₀ : b - A.toEuclideanLin x₀ =
      β • L.toEuclideanLin (EuclideanSpace.single 0 1) := by
    apply WithLp.ofLp_injective 2; rw [hr₀, h.r₀_eq]; ext i
    simp [toEuclideanLin, toLpLin_apply, EuclideanSpace.single]
  have hlin : A.toEuclideanLin (L.firstCols.toEuclideanLin y) =
      L.toEuclideanLin (H.toEuclideanLin y) := by
    have hcomp : (A * L.firstCols).toEuclideanLin y = (L * H).toEuclideanLin y := by
      rw [h.mul_firstCols_eq]
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hcomp
  rw [linearResidual_def, map_add, sub_add_eq_sub_sub, hres₀, hlin, map_sub, map_smul]

/-- **CMRH pseudoinverse residual reduction**: when `k + 1 ≤ n` and
`(b - A.toEuclideanLin x₀).ofLp = r₀`,
`L.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y)) =
β • EuclideanSpace.single 0 1 - H.toEuclideanLin y`. -/
theorem IsHessenbergDecomp.pinv_toEuclideanLin_linearResidual_eq
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k + 1 ≤ n)
    {b x₀ : EuclideanSpace 𝕜 (Fin n)} (hr₀ : (b - A.toEuclideanLin x₀).ofLp = r₀)
    (y : EuclideanSpace 𝕜 (Fin k)) :
    L.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y)) =
      β • EuclideanSpace.single 0 1 - H.toEuclideanLin y := by
  rw [← linearResidual_def, h.linearResidual_eq hr₀ y,
    pinv_toEuclideanLin_toEuclideanLin_of_mulVec_injective (h.mulVec_injective hkn)]

/-- **CMRH pseudoinverse residual norm identity**: when `k + 1 ≤ n` and
`(b - A.toEuclideanLin x₀).ofLp = r₀`,
`‖L.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y))‖ =
‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖`. -/
theorem IsHessenbergDecomp.norm_pinv_toEuclideanLin_linearResidual_eq
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k + 1 ≤ n)
    {b x₀ : EuclideanSpace 𝕜 (Fin n)} (hr₀ : (b - A.toEuclideanLin x₀).ofLp = r₀)
    (y : EuclideanSpace 𝕜 (Fin k)) :
    ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y))‖ =
      ‖β • EuclideanSpace.single 0 1 - H.toEuclideanLin y‖ :=
  congrArg norm (h.pinv_toEuclideanLin_linearResidual_eq hkn hr₀ y)

/-- **CMRH least-squares characterization**: when `k + 1 ≤ n`, minimizing
`‖L.pinv.toEuclideanLin (b - A (x₀ + L.firstCols y))‖` over `y` is equivalent to
`H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) y`. -/
theorem IsHessenbergDecomp.forall_norm_pinv_linearResidual_le_iff_isLeastSquaresSol
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k + 1 ≤ n)
    {b x₀ : EuclideanSpace 𝕜 (Fin n)} (hr₀ : (b - A.toEuclideanLin x₀).ofLp = r₀)
    (y : EuclideanSpace 𝕜 (Fin k)) :
    (∀ z : EuclideanSpace 𝕜 (Fin k),
      ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y))‖ ≤
        ‖L.pinv.toEuclideanLin (b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin z))‖) ↔
      H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) y := by
  simp only [h.norm_pinv_toEuclideanLin_linearResidual_eq hkn hr₀, isLeastSquaresSol_iff,
    norm_sub_rev]

/-- **Sadok–Heyouni CMRH–GMRES residual comparison sandwich**: when `k + 1 ≤ n`, if `yQR` minimizes
the true Euclidean residual norm `‖b - A (x₀ + L.firstCols y)‖` and `yLU` solves the CMRH
compressed least-squares problem `H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) yLU`, then
`‖b - A (x₀ + L.firstCols yQR)‖ ≤ ‖b - A (x₀ + L.firstCols yLU)‖ ≤
L.pinvCondNumber * ‖b - A (x₀ + L.firstCols yQR)‖`. -/
theorem IsHessenbergDecomp.norm_linearResidual_sandwich_pinvCondNumber
    (h : A.IsHessenbergDecomp r₀ β σ L H) (hkn : k + 1 ≤ n)
    {b x₀ : EuclideanSpace 𝕜 (Fin n)} (hr₀ : (b - A.toEuclideanLin x₀).ofLp = r₀)
    {yQR yLU : EuclideanSpace 𝕜 (Fin k)}
    (hyQR : ∀ y : EuclideanSpace 𝕜 (Fin k),
      ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin yQR)‖ ≤
        ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin y)‖)
    (hyLU : H.IsLeastSquaresSol (β • EuclideanSpace.single 0 1) yLU) :
    ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin yQR)‖ ≤
      ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin yLU)‖ ∧
      ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin yLU)‖ ≤
        L.pinvCondNumber * ‖b - A.toEuclideanLin (x₀ + L.firstCols.toEuclideanLin yQR)‖ := by
  let S : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)) := LinearMap.range L.firstCols.toEuclideanLin
  have hrange : ∀ s ∈ S, b - A.toEuclideanLin (x₀ + s) ∈ LinearMap.range L.toEuclideanLin := by
    rintro _ ⟨y, rfl⟩
    rw [← linearResidual_def]
    exact ⟨β • EuclideanSpace.single 0 1 - H.toEuclideanLin y, (h.linearResidual_eq hr₀ y).symm⟩
  have hyLU' := (h.forall_norm_pinv_linearResidual_le_iff_isLeastSquaresSol hkn hr₀ yLU).mpr hyLU
  exact norm_sub_toEuclideanLin_sandwich_pinvCondNumber (S := S) L hrange
    ⟨yQR, rfl⟩ ⟨yLU, rfl⟩ (by rintro _ ⟨y, rfl⟩; exact hyQR y)
    (by rintro _ ⟨y, rfl⟩; exact hyLU' y)

end ResidualIdentities
end CMRHReduction
end HessenbergDecomp

/-! ### 4. Concrete Low-Dimensional Positive and Negative Witnesses -/

section Witnesses
open scoped Matrix.Norms.L2Operator

/-- Concrete `Fin 3 × Fin 2` real positive and negative witnesses for
`Matrix.IsRectUnitLowerTriangular`. -/
theorem exists_isRectUnitLowerTriangular_and_not_fin_three_two :
    (∃ L : Matrix (Fin 3) (Fin 2) ℝ,
      L.IsRectUnitLowerTriangular ∧ L 1 0 ≠ 0 ∧ Function.Injective L.mulVec ∧ L.pinv * L = 1) ∧
    (∃ L : Matrix (Fin 3) (Fin 2) ℝ, L ≠ 0 ∧ ¬ L.IsRectUnitLowerTriangular) := by
  let L₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![2, 1], ![0, 1]]
  let L₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1], ![0, 0]]
  have hL₁ : L₁.IsRectUnitLowerTriangular := by
    refine ⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;> first | omega | simp [L₁]
    · fin_cases j <;> simp [L₁]
  refine ⟨⟨L₁, hL₁, by simp [L₁], hL₁.mulVec_injective (by decide),
    pinv_mul_self_of_mulVec_injective (hL₁.mulVec_injective (by decide))⟩,
    ⟨L₂, fun h0 ↦ by simpa [L₂] using congr_fun (congr_fun h0 0) 0, fun h ↦ ?_⟩⟩
  have h01 := h.apply_of_lt (i := 0) (j := 1) (by decide)
  norm_num [L₂] at h01

/-- Concrete `Fin 3` (`k = 1`) real positive and negative witnesses for `Matrix.IsHessenbergDecomp`
featuring a nontrivial row permutation `σ = Equiv.swap 0 1 ≠ 1`. -/
theorem exists_isHessenbergDecomp_and_not_fin_three :
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : Fin 3 → ℝ) (β : ℝ) (σ : Equiv.Perm (Fin 3))
        (L : Matrix (Fin 3) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 1) ℝ),
      σ ≠ 1 ∧ β ≠ 0 ∧ H 1 0 ≠ 0 ∧ ¬ L.IsRectUnitLowerTriangular ∧
      A.IsHessenbergDecomp r₀ β σ L H) ∧
    (∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (r₀ : Fin 3 → ℝ) (β : ℝ) (σ : Equiv.Perm (Fin 3))
        (L : Matrix (Fin 3) (Fin 2) ℝ) (H : Matrix (Fin 2) (Fin 1) ℝ),
      ¬ A.IsHessenbergDecomp r₀ β σ L H) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![(2 : ℝ), 0, 0], ![0, 1, 0], ![1, 0, 1]]
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let L : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 0], ![0, 1]]
  let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![2]]
  let r₀ : Fin 3 → ℝ := ![6, 3, 0]
  have hnotL : ¬ L.IsRectUnitLowerTriangular := fun h ↦ by
    have h01 := h.apply_of_lt (i := 0) (j := 1) (by decide)
    norm_num [L] at h01
  have hHD : A.IsHessenbergDecomp r₀ 3 σ L H := by
    refine ⟨⟨fun i j hij ↦ ?_, fun j _ ↦ ?_⟩, ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
        first | omega | simp [σ, L, Matrix.mul_apply]
    · fin_cases j <;> simp [σ, L, Matrix.mul_apply]
    · rw [isRectUpperHessenberg_iff]; intro i j hij; fin_cases j; fin_cases i <;> omega
    · ext i j; fin_cases j; fin_cases i
      all_goals simp [A, L, H, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
      norm_num
    · ext i; fin_cases i
      all_goals simp [r₀, L]
      norm_num
  have hσ_ne : σ ≠ 1 := fun h1 ↦ by
    have h0 : σ 0 = 0 := by rw [h1]; rfl
    exact (by decide : (1 : Fin 3) ≠ 0) h0
  exact ⟨⟨A, r₀, 3, σ, L, H, hσ_ne, by norm_num, by simp [H], hnotL, hHD⟩,
    ⟨A, r₀, 3, 1, L, H, fun h ↦ hnotL (by simpa using h.1)⟩⟩

/-- Concrete `Fin 3 × Fin 2` real rectangular witnesses for `Matrix.pinvCondNumber`, exhibiting
`M₁` with `M₁.pinvCondNumber = 2 > 1`, `M₂` with `M₂.pinvCondNumber = 1`, and
`(0).pinvCondNumber = 0`. -/
theorem exists_pinvCondNumber_gt_one_and_eq_one_fin_three_two :
    (∃ M₁ : Matrix (Fin 3) (Fin 2) ℝ, M₁.pinvCondNumber = 2 ∧ 1 < M₁.pinvCondNumber) ∧
    (∃ M₂ : Matrix (Fin 3) (Fin 2) ℝ, M₂ ≠ 0 ∧ M₂.pinvCondNumber = 1) ∧
    (0 : Matrix (Fin 3) (Fin 2) ℝ).pinvCondNumber = 0 := by
  let Q : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hdetR₁ : R₁.det = 2 := by simp [R₁, det_diagonal, Fin.prod_univ_two]
  have hunitR₁ : IsUnit R₁ :=
    R₁.isUnit_iff_isUnit_det.mpr (hdetR₁ ▸ (by norm_num : (2 : ℝ) ≠ 0).isUnit)
  have hR₁_inv : R₁⁻¹ = diagonal ![2⁻¹, 1] := Matrix.inv_eq_right_inv <| by
    rw [show R₁ = diagonal ![2, 1] from rfl, diagonal_mul_diagonal]
    have hmul : (fun i : Fin 2 ↦ (![(2 : ℝ), 1] i) * (![2⁻¹, 1] i)) = 1 := by
      funext i; fin_cases i <;> norm_num
    rw [hmul]; rfl
  have hnormR₁ : ‖R₁‖ = 2 := by
    rw [show R₁ = diagonal ![2, 1] from rfl, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![(2 : ℝ), 1] 0)
    fin_cases i <;> norm_num
  have hnormR₁_inv : ‖R₁⁻¹‖ = 1 := by
    rw [hR₁_inv, l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_)
      (by simpa using norm_le_pi_norm ![(2 : ℝ)⁻¹, 1] 1)
    fin_cases i <;> norm_num
  have hcond₁ : (Q * R₁).pinvCondNumber = 2 := by
    rw [hQ.pinvCondNumber_mul_of_isUnit hunitR₁, l2CondNumber_def, hnormR₁, hnormR₁_inv, mul_one]
  have hcond₂ : Q.pinvCondNumber = 1 := by
    have hQ1 : Q = Q * (1 : Matrix (Fin 2) (Fin 2) ℝ) := (Matrix.mul_one Q).symm
    rw [hQ1, hQ.pinvCondNumber_mul_of_isUnit isUnit_one, l2CondNumber_one]
  exact ⟨⟨Q * R₁, hcond₁, by linarith⟩,
    ⟨Q, fun h0 ↦ by simpa [Q] using congr_fun (congr_fun h0 0) 0, hcond₂⟩, pinvCondNumber_zero⟩

end Witnesses

end Matrix
