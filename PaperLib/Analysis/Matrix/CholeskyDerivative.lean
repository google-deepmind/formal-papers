module

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.LinearAlgebra.Matrix.Cholesky.Jacobian
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Cholesky

/-!
# Fréchet Differentiability and Derivative Norm Bounds for Cholesky Factorization

For square matrices over a finite linear order (`[Fintype ι] [LinearOrder ι]`, with `Fin p`
bridges to `TauCeti.cholesky`), this module develops the Fréchet differential calculus of the
Cholesky factorization and its sharp Frobenius directional-norm estimates under standard Lean
axioms, following Sun (1991) and Chang, Paige, and Stewart (1996):

1. **Lower-triangular half-diagonal Sylvester inverse (`Matrix.choleskySylvesterInv`)**:
   defined over any division ring `R`, keeping strictly lower-triangular entries and halving the
   diagonal, reconstructing symmetric `X` via `Φ(X) + Φ(X)ᵀ = X` (and Hermitian `X` over
   `[RCLike 𝕜]` via `Φ(X) + Φ(X)ᴴ = X`), solving `L * Yᵀ + Y * Lᵀ = H` uniquely among
   lower-triangular `Y`, and satisfying
   `2 * ‖Φ(X)‖_F ^ 2 = ‖X‖_F ^ 2 - (1 / 2) * ∑ i, ‖X i i‖ ^ 2` with sharp bound
   `‖Φ(X)‖_F ≤ (1 / √2) * ‖X‖_F` (attained iff `∀ i, X i i = 0`).
2. **Mixed Euclidean-operator / Frobenius norm submultiplicativity**:
   `‖A * B‖_F ≤ ‖A‖_2 * ‖B‖_F` and `‖A * B‖_F ≤ ‖A‖_F * ‖B‖_2` for rectangular matrices over
   `[RCLike 𝕜]`, together with `Matrix.toEuclideanCLM` and `Matrix.l2CondNumber` bridges.
3. **Fréchet differentiability of Cholesky factorization (`Matrix.symmCholesky`,
   `Matrix.choleskyFDeriv`)**: via `TauCeti.hasFDerivAt_choleskyReconstructionCoordinates`,
   `TauCeti.det_fderiv_choleskyReconstructionCoordinates`, the Banach inverse function theorem, and
   order-isomorphic reindexing from `Fin p`, `symmCholesky` is strictly Fréchet differentiable at
   every `M` with `hM : M.PosDef`, with directional derivative satisfying
   `‖D_L(H)‖_F ≤ (1 / √2) * √‖M‖_2 * ‖M⁻¹‖_2 * ‖H‖_F` (attained at `M = 1` on every nontrivial
   finite linear order, and in particular on `Fin 2`).

## Main declarations

- `Matrix.choleskySylvesterInv`, `Matrix.IsSymm.choleskySylvesterInv_add_transpose`,
  `Matrix.eq_choleskySylvesterInv_of_isLowerTriangular_add_transpose`,
  `Matrix.IsSymm.isLowerTriangular_and_add_transpose_eq_iff`,
  `Matrix.IsHermitian.choleskySylvesterInv_add_conjTranspose`,
  `Matrix.eq_choleskySylvesterInv_of_isLowerTriangular_add_conjTranspose`,
  `Matrix.IsPosDiagLowerTriangular.mul_choleskySylvesterInv_add_transpose`,
  `Matrix.IsSymm.two_mul_frobenius_norm_sq_choleskySylvesterInv_eq`,
  `Matrix.IsSymm.frobenius_norm_sq_choleskySylvesterInv_eq`,
  `Matrix.IsSymm.two_mul_frobenius_norm_sq_choleskySylvesterInv`,
  `Matrix.IsSymm.frobenius_norm_sq_choleskySylvesterInv`,
  `Matrix.IsSymm.frobenius_norm_choleskySylvesterInv_le`,
  `Matrix.IsSymm.frobenius_norm_choleskySylvesterInv_eq_iff`,
  `Matrix.IsHermitian.two_mul_frobenius_norm_sq_choleskySylvesterInv`,
  `Matrix.IsHermitian.frobenius_norm_sq_choleskySylvesterInv`,
  `Matrix.IsHermitian.frobenius_norm_choleskySylvesterInv_le`,
  `Matrix.IsHermitian.frobenius_norm_choleskySylvesterInv_eq_iff`.
- `Matrix.frobenius_norm_mul_le_l2_opNorm_mul`, `Matrix.frobenius_norm_mul_le_mul_l2_opNorm`,
  `Matrix.frobenius_norm_mul_le_norm_toEuclideanCLM_mul`,
  `Matrix.frobenius_norm_mul_le_mul_norm_toEuclideanCLM`,
  `Matrix.norm_toEuclideanCLM_le_frobenius_norm`, `Matrix.l2CondNumber_eq_norm_toEuclideanCLM_mul`.
- `Matrix.symmCholesky`, `Matrix.choleskyFDeriv`, `Matrix.posDef_mul_conjTranspose_self`,
  `Matrix.posDef_mul_transpose_self_of_isUnit`, `Matrix.PosDef.hasStrictFDerivAt_symmCholesky`,
  `Matrix.PosDef.hasFDerivAt_symmCholesky`, `Matrix.PosDef.norm_toEuclideanCLM_minimalCholesky`,
  `Matrix.PosDef.norm_toEuclideanCLM_minimalCholesky_inv_sq`,
  `Matrix.PosDef.frobenius_norm_choleskyFDeriv_apply_le`,
  `Matrix.exists_frobenius_norm_choleskyFDeriv_apply_eq`,
  `Matrix.frobenius_norm_choleskyFDeriv_apply_one_fin_two`.

## References

* Vladimir Druskin, Shari Moskow, Mikhail Zaslavsky, *Data generated internal solutions for the
  plasma wave equation: error bounds and numerical experiments in two dimensions*,
  arXiv:2608.04989 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace Matrix

/-! ### 1. Lower-Triangular Half-Diagonal Sylvester Inverse -/

section SylvesterInv

section Algebraic

variable {ι R : Type*} [LinearOrder ι] [DivisionRing R]

/-- The lower-triangular half-diagonal Sylvester inverse operator `Φ(X)`, keeping strictly
lower-triangular entries, halving diagonal entries, and zeroing strictly upper-triangular
entries. -/
def choleskySylvesterInv (X : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if j < i then X i j else if i = j then (1 / 2 : R) * X i i else 0

theorem choleskySylvesterInv_def (X : Matrix ι ι R) :
    choleskySylvesterInv X =
      Matrix.of fun i j ↦ if j < i then X i j else if i = j then (1 / 2 : R) * X i i else 0 := by
  rfl

@[simp, grind =]
theorem choleskySylvesterInv_apply (X : Matrix ι ι R) (i j : ι) :
    choleskySylvesterInv X i j =
      if j < i then X i j else if i = j then (1 / 2 : R) * X i i else 0 := by rfl

/-- `choleskySylvesterInv X` is always lower triangular. -/
theorem isLowerTriangular_choleskySylvesterInv (X : Matrix ι ι R) :
    (choleskySylvesterInv X).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := by simpa using hij
  rw [choleskySylvesterInv_apply]
  split_ifs with hji heq
  · exact absurd (hij'.trans hji) (lt_irrefl _)
  · exact absurd (heq ▸ hij') (lt_irrefl _)
  · rfl

@[simp]
theorem choleskySylvesterInv_zero : choleskySylvesterInv (0 : Matrix ι ι R) = 0 := by
  ext i j; simp [choleskySylvesterInv_apply]

theorem choleskySylvesterInv_add (X Y : Matrix ι ι R) :
    choleskySylvesterInv (X + Y) = choleskySylvesterInv X + choleskySylvesterInv Y := by
  ext i j
  rw [Matrix.add_apply, choleskySylvesterInv_apply, choleskySylvesterInv_apply,
    choleskySylvesterInv_apply]
  split_ifs <;> simp [Matrix.add_apply, mul_add]

theorem choleskySylvesterInv_neg (X : Matrix ι ι R) :
    choleskySylvesterInv (-X) = -choleskySylvesterInv X := by
  ext i j; rw [Matrix.neg_apply, choleskySylvesterInv_apply, choleskySylvesterInv_apply]
  split_ifs <;> simp [Matrix.neg_apply]

theorem choleskySylvesterInv_sub (X Y : Matrix ι ι R) :
    choleskySylvesterInv (X - Y) = choleskySylvesterInv X - choleskySylvesterInv Y := by
  rw [sub_eq_add_neg, choleskySylvesterInv_add, choleskySylvesterInv_neg, ← sub_eq_add_neg]

theorem choleskySylvesterInv_smul (c : R) (X : Matrix ι ι R) :
    choleskySylvesterInv (c • X) = c • choleskySylvesterInv X := by
  ext i j; rw [Matrix.smul_apply, choleskySylvesterInv_apply, choleskySylvesterInv_apply]
  have hcomm : (1 / 2 : R) * c = c * (1 / 2 : R) := by
    rw [one_div]; exact ((2 : ℕ).cast_commute c).inv_left₀.eq
  split_ifs
  · simp only [Matrix.smul_apply, smul_eq_mul]
  · simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hcomm]
  · simp only [smul_eq_mul, mul_zero]

/-- Reindexing by an order isomorphism commutes with `choleskySylvesterInv`. -/
theorem choleskySylvesterInv_submatrix {κ : Type*} [LinearOrder κ] (e : κ ≃o ι)
    (X : Matrix ι ι R) :
    (choleskySylvesterInv X).submatrix e e = choleskySylvesterInv (X.submatrix e e) := by
  ext i j
  simp only [submatrix_apply, choleskySylvesterInv_apply, OrderIso.lt_iff_lt, e.injective.eq_iff]

section CharZero

variable [CharZero R]

/-- For a symmetric matrix `X` over a characteristic-zero division ring,
`choleskySylvesterInv X + (choleskySylvesterInv X)ᵀ = X`. -/
theorem IsSymm.choleskySylvesterInv_add_transpose {X : Matrix ι ι R} (hX : X.IsSymm) :
    choleskySylvesterInv X + (choleskySylvesterInv X)ᵀ = X := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  ext i j
  rw [Matrix.add_apply, Matrix.transpose_apply, choleskySylvesterInv_apply,
    choleskySylvesterInv_apply]
  rcases lt_trichotomy j i with h | heq | h
  · simp [h, not_lt_of_gt h, h.ne]
  · subst j
    simp only [lt_irrefl, ↓reduceIte]
    rw [← add_mul, one_div, ← two_mul, mul_inv_cancel₀ h2, one_mul]
  · simp only [not_lt_of_gt h, h.ne, h, ↓reduceIte, zero_add]; exact hX.apply i j

/-- Any lower-triangular matrix `Y` satisfying `Y + Yᵀ = X` equals `choleskySylvesterInv X`. -/
theorem eq_choleskySylvesterInv_of_isLowerTriangular_add_transpose {X Y : Matrix ι ι R}
    (hY : Y.IsLowerTriangular) (hsum : Y + Yᵀ = X) :
    Y = choleskySylvesterInv X := by
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  ext i j
  have hij_sum : Y i j + Y j i = X i j := by
    simpa only [Matrix.add_apply, Matrix.transpose_apply] using
      congrArg (fun M : Matrix ι ι R ↦ M i j) hsum
  rw [choleskySylvesterInv_apply]
  rcases lt_trichotomy j i with h | heq | h
  · have hYji : Y j i = 0 := hY (by simpa using h)
    simp only [h, ↓reduceIte]; rw [← hij_sum, hYji, add_zero]
  · subst j
    simp only [lt_irrefl, ↓reduceIte]
    have h2Y : (2 : R) * Y i i = X i i := by simpa only [two_mul] using hij_sum
    rw [← h2Y, one_div, inv_mul_cancel_left₀ h2]
  · simp only [not_lt_of_gt h, h.ne, ↓reduceIte]; exact hY (by simpa using h)

/-- Characterization of `choleskySylvesterInv X` as the unique lower-triangular solution of
`Y + Yᵀ = X` when `X` is symmetric. -/
theorem IsSymm.isLowerTriangular_and_add_transpose_eq_iff {X Y : Matrix ι ι R} (hX : X.IsSymm) :
    Y.IsLowerTriangular ∧ Y + Yᵀ = X ↔ Y = choleskySylvesterInv X :=
  ⟨fun ⟨hY, hsum⟩ ↦ eq_choleskySylvesterInv_of_isLowerTriangular_add_transpose hY hsum,
    fun h ↦ h ▸ ⟨isLowerTriangular_choleskySylvesterInv X, hX.choleskySylvesterInv_add_transpose⟩⟩

end CharZero

/-- For a Hermitian matrix `X` over `[RCLike 𝕜]`,
`choleskySylvesterInv X + (choleskySylvesterInv X)ᴴ = X`. -/
theorem IsHermitian.choleskySylvesterInv_add_conjTranspose {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    choleskySylvesterInv X + (choleskySylvesterInv X)ᴴ = X := by
  ext i j
  rw [Matrix.add_apply, conjTranspose_apply, choleskySylvesterInv_apply,
    choleskySylvesterInv_apply]
  rcases lt_trichotomy j i with h | heq | h
  · simp [h, not_lt_of_gt h, h.ne]
  · subst j
    simp only [lt_irrefl, ↓reduceIte, star_mul', one_div, star_inv₀, star_ofNat]
    have hdiag : star (X i i) = X i i := hX.apply i i
    rw [hdiag]; ring
  · simp only [not_lt_of_gt h, h.ne, h, ↓reduceIte, zero_add]; exact hX.apply i j

/-- Any lower-triangular matrix `Y` with self-adjoint diagonal entries satisfying `Y + Yᴴ = X`
equals `choleskySylvesterInv X`. -/
theorem eq_choleskySylvesterInv_of_isLowerTriangular_add_conjTranspose {𝕜 : Type*} [RCLike 𝕜]
    {X Y : Matrix ι ι 𝕜} (hY : Y.IsLowerTriangular) (hdiag : ∀ i, IsSelfAdjoint (Y i i))
    (hsum : Y + Yᴴ = X) :
    Y = choleskySylvesterInv X := by
  ext i j
  have hij_sum : Y i j + star (Y j i) = X i j := by
    simpa only [Matrix.add_apply, conjTranspose_apply] using
      congrArg (fun M : Matrix ι ι 𝕜 ↦ M i j) hsum
  rw [choleskySylvesterInv_apply]
  rcases lt_trichotomy j i with h | heq | h
  · have hYji : Y j i = 0 := hY (by simpa using h)
    simp only [h, ↓reduceIte]; rw [← hij_sum, hYji, star_zero, add_zero]
  · subst j
    simp only [lt_irrefl, ↓reduceIte]
    have hYii : star (Y i i) = Y i i := hdiag i
    rw [hYii] at hij_sum
    linear_combination (1 / 2 : 𝕜) * hij_sum
  · simp only [not_lt_of_gt h, h.ne, ↓reduceIte]; exact hY (by simpa using h)

end Algebraic

section OrderedField

variable {ι R : Type*} [LinearOrder ι] [Field R]

/-- Congruence-Sylvester identity: for positive-diagonal lower-triangular `L` and symmetric `H`,
`Y = L * choleskySylvesterInv (L⁻¹ * H * (L⁻¹)ᵀ)` satisfies `L * Yᵀ + Y * Lᵀ = H`. -/
theorem IsPosDiagLowerTriangular.mul_choleskySylvesterInv_add_transpose [Fintype ι]
    [LinearOrder R] [IsStrictOrderedRing R] {L H : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) (hH : H.IsSymm) :
    L * (L * choleskySylvesterInv (L⁻¹ * H * (L⁻¹)ᵀ))ᵀ +
      (L * choleskySylvesterInv (L⁻¹ * H * (L⁻¹)ᵀ)) * Lᵀ = H := by
  let Z : Matrix ι ι R := L⁻¹ * H * (L⁻¹)ᵀ
  have hZ : Z.IsSymm := by
    dsimp only [Z]; rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hH.eq,
      Matrix.mul_assoc]
  have step1 : L * (L * choleskySylvesterInv Z)ᵀ + (L * choleskySylvesterInv Z) * Lᵀ =
      L * (choleskySylvesterInv Z + (choleskySylvesterInv Z)ᵀ) * Lᵀ := by
    rw [transpose_mul, add_comm, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  rw [step1, hZ.choleskySylvesterInv_add_transpose]; dsimp only [Z]
  calc
    L * (L⁻¹ * H * (L⁻¹)ᵀ) * Lᵀ = (L * L⁻¹) * H * ((L⁻¹)ᵀ * Lᵀ) := by simp only [Matrix.mul_assoc]
    _ = (L * L⁻¹) * H * (L * L⁻¹)ᵀ := by rw [transpose_mul]
    _ = H := by rw [mul_nonsing_inv L hL.isUnit_det, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Uniqueness for the congruence-Sylvester equation: if `L` is positive-diagonal lower triangular
and `Y` is lower triangular with `L * Yᵀ + Y * Lᵀ = H`, then
`Y = L * choleskySylvesterInv (L⁻¹ * H * (L⁻¹)ᵀ)`. -/
theorem IsPosDiagLowerTriangular.eq_mul_choleskySylvesterInv_of_add_transpose_eq [Fintype ι]
    [LinearOrder R] [IsStrictOrderedRing R] {L H Y : Matrix ι ι R}
    (hL : L.IsPosDiagLowerTriangular) (hY : Y.IsLowerTriangular) (hsum : L * Yᵀ + Y * Lᵀ = H) :
    Y = L * choleskySylvesterInv (L⁻¹ * H * (L⁻¹)ᵀ) := by
  have hLY : (L⁻¹ * Y).IsLowerTriangular := hL.inv.isLowerTriangular.mul hY
  have hW : L⁻¹ * Y + (L⁻¹ * Y)ᵀ = L⁻¹ * H * (L⁻¹)ᵀ := by
    rw [← hsum, Matrix.mul_add, Matrix.add_mul, transpose_mul]
    have h1 : L⁻¹ * (L * Yᵀ) * (L⁻¹)ᵀ = Yᵀ * (L⁻¹)ᵀ := by
      rw [← Matrix.mul_assoc L⁻¹ L, nonsing_inv_mul L hL.isUnit_det, Matrix.one_mul]
    have h2 : L⁻¹ * (Y * Lᵀ) * (L⁻¹)ᵀ = L⁻¹ * Y := by
      calc
        L⁻¹ * (Y * Lᵀ) * (L⁻¹)ᵀ = (L⁻¹ * Y) * (L⁻¹ * L)ᵀ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = L⁻¹ * Y := by rw [nonsing_inv_mul L hL.isUnit_det, transpose_one, Matrix.mul_one]
    rw [h1, h2, add_comm]
  rw [← Matrix.one_mul Y, ← mul_nonsing_inv L hL.isUnit_det, Matrix.mul_assoc,
    eq_choleskySylvesterInv_of_isLowerTriangular_add_transpose hLY hW]

end OrderedField

section FrobeniusNorm
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma frobenius_norm_transpose_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_comm]; rfl

private lemma two_mul_frobenius_norm_sq_choleskySylvesterInv_of_norm_eq {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [LinearOrder ι] {X : Matrix ι ι 𝕜} (hnorm : ∀ i j, ‖X j i‖ = ‖X i j‖) :
    2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2 : ℝ) * ∑ i, ‖X i i‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum]
  have h2sum : 2 * ∑ i : ι, ∑ j : ι, ‖choleskySylvesterInv X i j‖ ^ 2 =
      ∑ i : ι, ∑ j : ι,
        (‖choleskySylvesterInv X i j‖ ^ 2 + ‖choleskySylvesterInv X j i‖ ^ 2) := by
    calc
      2 * ∑ i : ι, ∑ j : ι, ‖choleskySylvesterInv X i j‖ ^ 2
        = (∑ i : ι, ∑ j : ι, ‖choleskySylvesterInv X i j‖ ^ 2) +
            ∑ j : ι, ∑ i : ι, ‖choleskySylvesterInv X j i‖ ^ 2 := by ring
      _ = (∑ i : ι, ∑ j : ι, ‖choleskySylvesterInv X i j‖ ^ 2) +
            ∑ i : ι, ∑ j : ι, ‖choleskySylvesterInv X j i‖ ^ 2 := by
            rw [Finset.sum_comm (f := fun j i ↦ ‖choleskySylvesterInv X j i‖ ^ 2)]
      _ = ∑ i : ι, ∑ j : ι,
            (‖choleskySylvesterInv X i j‖ ^ 2 + ‖choleskySylvesterInv X j i‖ ^ 2) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_distrib).symm
  rw [h2sum]
  have hrow : ∀ i : ι,
      ∑ j : ι, (‖choleskySylvesterInv X i j‖ ^ 2 + ‖choleskySylvesterInv X j i‖ ^ 2) =
        (∑ j : ι, ‖X i j‖ ^ 2) - (1 / 2 : ℝ) * ‖X i i‖ ^ 2 := fun i ↦ by
    have hpt : ∀ j : ι, ‖choleskySylvesterInv X i j‖ ^ 2 + ‖choleskySylvesterInv X j i‖ ^ 2 =
        ‖X i j‖ ^ 2 - if j = i then (1 / 2 : ℝ) * ‖X i i‖ ^ 2 else 0 := fun j ↦ by
      rw [choleskySylvesterInv_apply, choleskySylvesterInv_apply]
      rcases lt_trichotomy j i with h | heq | h
      · simp only [h, not_lt_of_gt h, h.ne, ↓reduceIte, norm_zero]; ring
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, norm_mul, norm_div, norm_one, RCLike.norm_ofNat]
        ring
      · simp only [not_lt_of_gt h, h, h.ne, h.ne', ↓reduceIte, norm_zero, hnorm i j]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib]; simp
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma frobenius_norm_sq_choleskySylvesterInv_of_two_mul {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [LinearOrder ι] {X : Matrix ι ι 𝕜}
    (hid : 2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2 : ℝ) * ∑ i, ‖X i i‖ ^ 2) :
    ‖choleskySylvesterInv X‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, if i = j then (1 / 2 : ℝ) * ‖X i j‖ ^ 2 else ‖X i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum X] at hid
  have hrow : ∀ i : ι,
      ∑ j : ι, (if i = j then (1 / 2 : ℝ) * ‖X i j‖ ^ 2 else ‖X i j‖ ^ 2) =
        (∑ j : ι, ‖X i j‖ ^ 2) - (1 / 2 : ℝ) * ‖X i i‖ ^ 2 := fun i ↦ by
    have hpt : ∀ j : ι, (if i = j then (1 / 2 : ℝ) * ‖X i j‖ ^ 2 else ‖X i j‖ ^ 2) =
        ‖X i j‖ ^ 2 - if j = i then (1 / 2 : ℝ) * ‖X i i‖ ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [Ne.symm hji, hji]
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib]; simp
  have hsum_eq : ∑ i : ι, ∑ j : ι, (if i = j then (1 / 2 : ℝ) * ‖X i j‖ ^ 2 else ‖X i j‖ ^ 2) =
      (∑ i : ι, ∑ j : ι, ‖X i j‖ ^ 2) - (1 / 2 : ℝ) * ∑ i : ι, ‖X i i‖ ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Exact Frobenius norm identity for `choleskySylvesterInv` on symmetric matrices over
`[RCLike 𝕜]`: `2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2) * ∑ i, ‖X i i‖ ^ 2`. -/
theorem IsSymm.two_mul_frobenius_norm_sq_choleskySylvesterInv_eq {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsSymm) :
    2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2 : ℝ) * ∑ i, ‖X i i‖ ^ 2 :=
  two_mul_frobenius_norm_sq_choleskySylvesterInv_of_norm_eq fun i j ↦ by rw [hX.apply i j]

/-- Entrywise weighted Frobenius norm formula for `choleskySylvesterInv` on symmetric matrices
over `[RCLike 𝕜]`. -/
theorem IsSymm.frobenius_norm_sq_choleskySylvesterInv_eq {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsSymm) :
    ‖choleskySylvesterInv X‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, if i = j then (1 / 2 : ℝ) * ‖X i j‖ ^ 2 else ‖X i j‖ ^ 2 :=
  frobenius_norm_sq_choleskySylvesterInv_of_two_mul
    hX.two_mul_frobenius_norm_sq_choleskySylvesterInv_eq

/-- Exact Frobenius norm identity for `choleskySylvesterInv` on symmetric real matrices:
`2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2) * ∑ i, (X i i) ^ 2`. -/
theorem IsSymm.two_mul_frobenius_norm_sq_choleskySylvesterInv {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2 : ℝ) * ∑ i, (X i i) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using hX.two_mul_frobenius_norm_sq_choleskySylvesterInv_eq

/-- Entrywise weighted Frobenius norm formula for `choleskySylvesterInv` on symmetric real
matrices. -/
theorem IsSymm.frobenius_norm_sq_choleskySylvesterInv {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    ‖choleskySylvesterInv X‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, if i = j then (1 / 2 : ℝ) * (X i j) ^ 2 else (X i j) ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using hX.frobenius_norm_sq_choleskySylvesterInv_eq

/-- Sharp Frobenius norm bound for `choleskySylvesterInv` on symmetric matrices:
`‖choleskySylvesterInv X‖ ≤ (1 / √2) * ‖X‖`. -/
theorem IsSymm.frobenius_norm_choleskySylvesterInv_le {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsSymm) :
    ‖choleskySylvesterInv X‖ ≤ (1 / Real.sqrt 2) * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith [hX.two_mul_frobenius_norm_sq_choleskySylvesterInv_eq,
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖X i i‖]

/-- Equality in `‖choleskySylvesterInv X‖ ≤ (1 / √2) * ‖X‖` holds for symmetric `X` if and only
if every diagonal entry of `X` vanishes. -/
theorem IsSymm.frobenius_norm_choleskySylvesterInv_eq_iff {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsSymm) :
    ‖choleskySylvesterInv X‖ = (1 / Real.sqrt 2) * ‖X‖ ↔ ∀ i, X i i = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]
  have hid := hX.two_mul_frobenius_norm_sq_choleskySylvesterInv_eq
  refine ⟨fun h i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sq_nonneg ‖X i i‖)).mp (by linarith) i (Finset.mem_univ i))), fun hdiag ↦ ?_⟩
  have hsum0 : ∑ i : ι, ‖X i i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdiag i, norm_zero, sq, mul_zero]
  linarith

/-- Exact Frobenius norm identity for `choleskySylvesterInv` on Hermitian matrices over
`[RCLike 𝕜]`: `2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2) * ∑ i, ‖X i i‖ ^ 2`. -/
theorem IsHermitian.two_mul_frobenius_norm_sq_choleskySylvesterInv {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    2 * ‖choleskySylvesterInv X‖ ^ 2 = ‖X‖ ^ 2 - (1 / 2 : ℝ) * ∑ i, ‖X i i‖ ^ 2 :=
  two_mul_frobenius_norm_sq_choleskySylvesterInv_of_norm_eq fun i j ↦ by
    rw [← hX.apply i j, norm_star]

/-- Entrywise weighted Frobenius norm formula for `choleskySylvesterInv` on Hermitian matrices
over `[RCLike 𝕜]`. -/
theorem IsHermitian.frobenius_norm_sq_choleskySylvesterInv {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    ‖choleskySylvesterInv X‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, ∑ j, if i = j then (1 / 2 : ℝ) * ‖X i j‖ ^ 2 else ‖X i j‖ ^ 2 :=
  frobenius_norm_sq_choleskySylvesterInv_of_two_mul
    hX.two_mul_frobenius_norm_sq_choleskySylvesterInv

/-- Sharp Frobenius norm bound for `choleskySylvesterInv` on Hermitian matrices:
`‖choleskySylvesterInv X‖ ≤ (1 / √2) * ‖X‖`. -/
theorem IsHermitian.frobenius_norm_choleskySylvesterInv_le {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    ‖choleskySylvesterInv X‖ ≤ (1 / Real.sqrt 2) * ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  linarith [hX.two_mul_frobenius_norm_sq_choleskySylvesterInv,
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖X i i‖]

/-- Equality in `‖choleskySylvesterInv X‖ ≤ (1 / √2) * ‖X‖` holds for Hermitian `X` if and only
if every diagonal entry of `X` vanishes. -/
theorem IsHermitian.frobenius_norm_choleskySylvesterInv_eq_iff {𝕜 : Type*} [RCLike 𝕜]
    {X : Matrix ι ι 𝕜} (hX : X.IsHermitian) :
    ‖choleskySylvesterInv X‖ = (1 / Real.sqrt 2) * ‖X‖ ↔ ∀ i, X i i = 0 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, div_pow, one_pow,
    Real.sq_sqrt (by norm_num)]
  have hid := hX.two_mul_frobenius_norm_sq_choleskySylvesterInv
  refine ⟨fun h i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ sq_nonneg ‖X i i‖)).mp (by linarith) i (Finset.mem_univ i))), fun hdiag ↦ ?_⟩
  have hsum0 : ∑ i : ι, ‖X i i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hdiag i, norm_zero, sq, mul_zero]
  linarith

end FrobeniusNorm
end SylvesterInv

/-! ### 2. Mixed Operator–Frobenius Submultiplicativity and `toEuclideanCLM` Bridges -/

section MixedNorms

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_nonneg_aux {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) : 0 ≤ ‖A‖ := norm_nonneg A

private lemma l2_opNorm_mulVec_aux {𝕜 l m : Type*} [RCLike 𝕜] [Fintype l] [Fintype m]
    [DecidableEq m] (A : Matrix l m 𝕜) (v : EuclideanSpace 𝕜 m) :
    ‖(EuclideanSpace.equiv l 𝕜).symm (A *ᵥ v)‖ ≤ ‖A‖ * ‖v‖ :=
  A.l2_opNorm_mulVec v

private lemma l2_opNorm_conjTranspose_aux {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix m n 𝕜) : ‖Bᴴ‖ = ‖B‖ :=
  l2_opNorm_conjTranspose B

private lemma l2_opNorm_toEuclideanCLM_aux {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι 𝕜) : ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ = ‖A‖ :=
  l2_opNorm_toEuclideanCLM A

private lemma norm_toEuclideanCLM_mul_conjTranspose_self {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (L : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (L * Lᴴ)‖ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) L‖ ^ 2 := by
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM, ← star_eq_conjTranspose,
    CStarRing.norm_self_mul_star, sq]

private lemma norm_toEuclideanCLM_conjTranspose_mul_self {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (B : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) (Bᴴ * B)‖ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) B‖ ^ 2 := by
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM, ← star_eq_conjTranspose,
    CStarRing.norm_star_mul_self, sq]

private lemma norm_toEuclideanCLM_conjTranspose {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) Aᴴ‖ = ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ := by
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM, l2_opNorm_conjTranspose]

end L2OpHelpers

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_col {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖A‖ ^ 2 = ∑ j : n, ∑ i : m, ‖A i j‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_sum_conj_mul, Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← RCLike.inner_apply', inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma frobenius_norm_conjTranspose_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) : ‖Aᴴ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_col, frobenius_norm_sq_eq_sum_col, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [conjTranspose_apply]

/-- Left Euclidean-operator / Frobenius submultiplicativity:
`‖A * B‖_F ≤ ‖A‖_2 * ‖B‖_F` for rectangular matrices over `[RCLike 𝕜]`. -/
theorem frobenius_norm_mul_le_l2_opNorm_mul {𝕜 l m n : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    ‖A * B‖ ≤ @Norm.norm (Matrix l m 𝕜) instL2OpNormedAddCommGroup.toNorm A * ‖B‖ := by
  let opA : ℝ := @Norm.norm (Matrix l m 𝕜) instL2OpNormedAddCommGroup.toNorm A
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (l2_opNorm_nonneg_aux A) (norm_nonneg _))).mp ?_
  rw [frobenius_norm_sq_eq_sum_col (A * B), mul_pow, frobenius_norm_sq_eq_sum_col B, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let v : EuclideanSpace 𝕜 m := (EuclideanSpace.equiv m 𝕜).symm (fun k ↦ B k j)
  have hv : ‖v‖ ^ 2 = ∑ k : m, ‖B k j‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; rfl
  have hAv : ‖(EuclideanSpace.equiv l 𝕜).symm (A *ᵥ v)‖ ^ 2 = ∑ i : l, ‖(A * B) i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [← hAv, ← hv, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec_aux A v) 2

/-- Right Frobenius / Euclidean-operator submultiplicativity:
`‖A * B‖_F ≤ ‖A‖_F * ‖B‖_2` for rectangular matrices over `[RCLike 𝕜]`. -/
theorem frobenius_norm_mul_le_mul_l2_opNorm {𝕜 l m n : Type*} [RCLike 𝕜]
    [Fintype l] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
  classical
  calc
    ‖A * B‖ = ‖Bᴴ * Aᴴ‖ := by rw [← frobenius_norm_conjTranspose_eq (A * B), conjTranspose_mul]
    _ ≤ @Norm.norm (Matrix n m 𝕜) instL2OpNormedAddCommGroup.toNorm Bᴴ * ‖Aᴴ‖ :=
          frobenius_norm_mul_le_l2_opNorm_mul Bᴴ Aᴴ
    _ = ‖A‖ * @Norm.norm (Matrix m n 𝕜) instL2OpNormedAddCommGroup.toNorm B := by
          rw [l2_opNorm_conjTranspose_aux B, frobenius_norm_conjTranspose_eq A, mul_comm]

/-- Left mixed submultiplicativity for square matrices via `Matrix.toEuclideanCLM`:
`‖A * B‖ ≤ ‖toEuclideanCLM A‖ * ‖B‖`. -/
theorem frobenius_norm_mul_le_norm_toEuclideanCLM_mul {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι 𝕜) :
    ‖A * B‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ * ‖B‖ := by
  rw [l2_opNorm_toEuclideanCLM_aux A]
  exact frobenius_norm_mul_le_l2_opNorm_mul A B

/-- Right mixed submultiplicativity for square matrices via `Matrix.toEuclideanCLM`:
`‖A * B‖ ≤ ‖A‖ * ‖toEuclideanCLM B‖`. -/
theorem frobenius_norm_mul_le_mul_norm_toEuclideanCLM {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι 𝕜) :
    ‖A * B‖ ≤ ‖A‖ * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) B‖ := by
  rw [l2_opNorm_toEuclideanCLM_aux B]
  exact frobenius_norm_mul_le_mul_l2_opNorm A B

/-- The Euclidean operator norm `‖toEuclideanCLM A‖` is bounded by the Frobenius norm `‖A‖`. -/
theorem norm_toEuclideanCLM_le_frobenius_norm {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ ≤ ‖A‖ := by
  refine (toEuclideanCLM (n := ι) (𝕜 := 𝕜) A).opNorm_le_bound (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    frobenius_norm_sq_eq_sum_col, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hentry : ‖(toEuclideanCLM (n := ι) (𝕜 := 𝕜) A x).ofLp i‖ ≤
      ∑ j : ι, ‖A i j‖ * ‖x.ofLp j‖ := by
    simpa only [ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, norm_mul] using
      norm_sum_le Finset.univ fun j ↦ A i j * x.ofLp j
  exact (pow_le_pow_left₀ (norm_nonneg _) hentry 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖))

/-- Representation of `Matrix.l2CondNumber` in terms of `Matrix.toEuclideanCLM`. -/
theorem l2CondNumber_eq_norm_toEuclideanCLM_mul {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜) :
    A.l2CondNumber =
      ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A‖ * ‖toEuclideanCLM (n := ι) (𝕜 := 𝕜) A⁻¹‖ := by
  rw [l2CondNumber_def, l2_opNorm_toEuclideanCLM_aux A, l2_opNorm_toEuclideanCLM_aux A⁻¹]

end MixedNorms

/-! ### 3. Fréchet Differentiability and Derivative Norm Bound for Cholesky Factorization -/

section CholeskyFDeriv

open scoped Matrix.Norms.Frobenius

private lemma half_add_transpose_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (1 / 2 : ℝ) • (A + Aᵀ) = A := by
  ext i j; rw [Matrix.smul_apply, Matrix.add_apply, hA.eq, smul_eq_mul]; ring

/-- For any invertible matrix `L` over `[RCLike 𝕜]`, the Gram matrix `L * Lᴴ` is positive
definite. -/
theorem posDef_mul_conjTranspose_self {𝕜 κ : Type*} [RCLike 𝕜] [Fintype κ] [DecidableEq κ]
    {L : Matrix κ κ 𝕜} (hL : IsUnit L) : (L * Lᴴ).PosDef := by
  have hdet : IsUnit L.det := L.isUnit_iff_isUnit_det.mp hL
  refine PosDef.of_dotProduct_mulVec_pos
    (by rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]) fun x hx ↦ ?_
  have hLx_ne : Lᴴ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    calc
      x = ((L⁻¹)ᴴ * Lᴴ) *ᵥ x := by
            rw [← conjTranspose_mul, mul_nonsing_inv L hdet, conjTranspose_one, one_mulVec]
      _ = (L⁻¹)ᴴ *ᵥ (Lᴴ *ᵥ x) := (mulVec_mulVec x _ _).symm
      _ = 0 := by rw [h0, mulVec_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hLx_ne
  have hquad : star x ⬝ᵥ ((L * Lᴴ) *ᵥ x) = star (Lᴴ *ᵥ x) ⬝ᵥ (Lᴴ *ᵥ x) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]
  rw [hquad, dotProduct]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · rw [Pi.star_apply, RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
    exact (RCLike.ofReal_nonneg (K := 𝕜)).mpr (sq_nonneg ‖(Lᴴ *ᵥ x) i‖)
  · rw [Pi.star_apply, RCLike.star_def, mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
    exact (RCLike.ofReal_pos (K := 𝕜)).mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk))

/-- For any invertible real square matrix `L`, the Gram matrix `L * Lᵀ` is positive definite. -/
theorem posDef_mul_transpose_self_of_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    {L : Matrix κ κ ℝ} (hL : IsUnit L) : (L * Lᵀ).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posDef_mul_conjTranspose_self hL

section Definitions

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Ambient extension of the Cholesky factorization on `Matrix ι ι ℝ`: maps `A` to the minimal
Cholesky factor of its symmetric part `(1 / 2) • (A + Aᵀ)` whenever that symmetric part is
positive definite, and to `0` otherwise. -/
def symmCholesky (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := by
  classical
  exact if h : ((1 / 2 : ℝ) • (A + Aᵀ)).PosDef then h.posSemidef.minimalCholesky else 0

theorem symmCholesky_def (A : Matrix ι ι ℝ) :
    symmCholesky A =
      @dite _ (((1 / 2 : ℝ) • (A + Aᵀ)).PosDef) (Classical.propDecidable _)
        (fun h ↦ h.posSemidef.minimalCholesky) (fun _ ↦ 0) := by rfl

/-- On any positive definite matrix `M`, `symmCholesky M` agrees with
`hM.posSemidef.minimalCholesky`. -/
@[simp]
theorem symmCholesky_of_posDef {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    symmCholesky M = hM.posSemidef.minimalCholesky := by
  have hsymm : M.IsSymm := by
    rw [IsSymm]
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
  have heq : (1 / 2 : ℝ) • (M + Mᵀ) = M := half_add_transpose_of_isSymm hsymm
  have hpos : ((1 / 2 : ℝ) • (M + Mᵀ)).PosDef := heq.symm ▸ hM
  rw [symmCholesky_def]; split_ifs
  exact PosSemidef.minimalCholesky_congr hpos.posSemidef hM.posSemidef heq

/-- On `Fin p`, `symmCholesky` on a bundled `A : TauCeti.PosDefMatrix p` coincides with
`(TauCeti.cholesky A).1`. -/
theorem symmCholesky_coe_posDefMatrix {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    symmCholesky (A.val : Matrix (Fin p) (Fin p) ℝ) = (TauCeti.cholesky A).val := by
  rw [symmCholesky_of_posDef A.property, PosSemidef.minimalCholesky_eq_tauCeti_cholesky A]

/-- The Fréchet derivative linear operator of `symmCholesky` at a positive definite matrix `M`
(`L = hM.posSemidef.minimalCholesky`), sending `H` to
`L * choleskySylvesterInv (L⁻¹ * ((1 / 2) • (H + Hᵀ)) * (L⁻¹)ᵀ)`. -/
def choleskyFDeriv {M : Matrix ι ι ℝ} (hM : M.PosDef) : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H ↦
        let L := hM.posSemidef.minimalCholesky
        L * choleskySylvesterInv (L⁻¹ * ((1 / 2 : ℝ) • (H + Hᵀ)) * (L⁻¹)ᵀ)
      map_add' := fun H₁ H₂ ↦ by
        dsimp only
        have hlin : (1 / 2 : ℝ) • ((H₁ + H₂) + (H₁ + H₂)ᵀ) =
            (1 / 2 : ℝ) • (H₁ + H₁ᵀ) + (1 / 2 : ℝ) • (H₂ + H₂ᵀ) := by
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
        rw [hlin, Matrix.mul_add, Matrix.add_mul, choleskySylvesterInv_add, Matrix.mul_add]
      map_smul' := fun c H ↦ by
        dsimp only
        have hlin : (1 / 2 : ℝ) • (c • H + (c • H)ᵀ) = c • ((1 / 2 : ℝ) • (H + Hᵀ)) := by
          rw [transpose_smul, ← smul_add, smul_comm]
        rw [hlin, Matrix.mul_smul, Matrix.smul_mul, choleskySylvesterInv_smul, Matrix.mul_smul,
          RingHom.id_apply] }

theorem choleskyFDeriv_def {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (choleskyFDeriv hM : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun H ↦
      hM.posSemidef.minimalCholesky *
        choleskySylvesterInv (hM.posSemidef.minimalCholesky⁻¹ *
          ((1 / 2 : ℝ) • (H + Hᵀ)) * (hM.posSemidef.minimalCholesky⁻¹)ᵀ) := by rfl

@[simp]
theorem choleskyFDeriv_apply {M : Matrix ι ι ℝ} (hM : M.PosDef) (H : Matrix ι ι ℝ) :
    choleskyFDeriv hM H =
      hM.posSemidef.minimalCholesky *
        choleskySylvesterInv (hM.posSemidef.minimalCholesky⁻¹ *
          ((1 / 2 : ℝ) • (H + Hᵀ)) * (hM.posSemidef.minimalCholesky⁻¹)ᵀ) := by rfl

/-- For a symmetric perturbation `H`, `choleskyFDeriv hM H` simplifies to
`L * choleskySylvesterInv (L⁻¹ * H * (L⁻¹)ᵀ)`. -/
theorem choleskyFDeriv_apply_of_isSymm {M H : Matrix ι ι ℝ} (hM : M.PosDef) (hH : H.IsSymm) :
    choleskyFDeriv hM H =
      hM.posSemidef.minimalCholesky *
        choleskySylvesterInv (hM.posSemidef.minimalCholesky⁻¹ * H *
          (hM.posSemidef.minimalCholesky⁻¹)ᵀ) := by
  rw [choleskyFDeriv_apply, half_add_transpose_of_isSymm hH]

/-- `choleskyFDeriv hM H` is lower triangular for every `H`. -/
theorem isLowerTriangular_choleskyFDeriv_apply {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (H : Matrix ι ι ℝ) : (choleskyFDeriv hM H).IsLowerTriangular :=
  (PosSemidef.minimalCholesky_isPosDiag_of_posDef hM).isLowerTriangular.mul
    (isLowerTriangular_choleskySylvesterInv _)

end Definitions

section FinCoordinates

private def choleskyInvCoords (p : ℕ) (y : TauCeti.lowerTriangle p → ℝ) :
    TauCeti.lowerTriangle p → ℝ := by
  classical
  let S := (TauCeti.symmetricLowerCoordinates p).symm y
  exact if hS : (S : Matrix (Fin p) (Fin p) ℝ).PosDef then
    TauCeti.choleskyLowerCoordinates p ⟨S, hS⟩
  else 0

private lemma contDiff_choleskyReconstructionCoordinates (p : ℕ) :
    ContDiff ℝ (1 : WithTop ℕ∞) (TauCeti.choleskyReconstructionCoordinates p) := by
  rw [contDiff_pi]; intro ij
  rw [show (fun x ↦ TauCeti.choleskyReconstructionCoordinates p x ij) = fun x ↦ ∑ k : Fin p,
      TauCeti.lowerTriangleMatrix p x ij.val.1 k * TauCeti.lowerTriangleMatrix p x ij.val.2 k from
    funext fun x ↦ TauCeti.choleskyReconstructionCoordinates_apply x ij]
  refine ContDiff.sum fun k _ ↦ ContDiff.mul ?_ ?_
  · exact (LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp
      ((LinearMap.proj ij.val.1).comp (TauCeti.lowerTriangleMatrix p)))).contDiff
  · exact (LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp
      ((LinearMap.proj ij.val.2).comp (TauCeti.lowerTriangleMatrix p)))).contDiff

private def fderivCholeskyEquiv {p : ℕ} {x : TauCeti.lowerTriangle p → ℝ}
    (hx : x ∈ TauCeti.posDiagLowerRegion p) :
    (TauCeti.lowerTriangle p → ℝ) ≃L[ℝ] (TauCeti.lowerTriangle p → ℝ) := by
  have hdet_pos : 0 < (TauCeti.fderivCholeskyReconstructionCoordinates p x).det := by
    rw [← TauCeti.fderiv_choleskyReconstructionCoordinates x,
      TauCeti.det_fderiv_choleskyReconstructionCoordinates x]
    exact mul_pos (by positivity)
      (Finset.prod_pos fun i _ ↦ pow_pos (((TauCeti.mem_posDiagLowerRegion p).mp hx) i) _)
  exact (LinearMap.equivOfDetNeZero
    (TauCeti.fderivCholeskyReconstructionCoordinates p x).toLinearMap
    hdet_pos.ne').toContinuousLinearEquiv

private lemma coe_fderivCholeskyEquiv {p : ℕ} {x : TauCeti.lowerTriangle p → ℝ}
    (hx : x ∈ TauCeti.posDiagLowerRegion p) :
    (fderivCholeskyEquiv hx :
      (TauCeti.lowerTriangle p → ℝ) →L[ℝ] (TauCeti.lowerTriangle p → ℝ)) =
      TauCeti.fderivCholeskyReconstructionCoordinates p x := by ext h ij; rfl

private lemma hasStrictFDerivAt_choleskyInvCoords {p : ℕ} (A : TauCeti.PosDefMatrix p) :
    HasStrictFDerivAt (choleskyInvCoords p)
      ((fderivCholeskyEquiv (TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A)).symm :
        (TauCeti.lowerTriangle p → ℝ) →L[ℝ] (TauCeti.lowerTriangle p → ℝ))
      (TauCeti.symmetricLowerCoordinates p A.val) := by
  let x₀ := TauCeti.choleskyLowerCoordinates p A
  have hx₀ := TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A
  have hstrict : HasStrictFDerivAt (TauCeti.choleskyReconstructionCoordinates p)
      (fderivCholeskyEquiv hx₀ :
        (TauCeti.lowerTriangle p → ℝ) →L[ℝ] (TauCeti.lowerTriangle p → ℝ)) x₀ := by
    rw [coe_fderivCholeskyEquiv hx₀]
    exact ((contDiff_choleskyReconstructionCoordinates p).contDiffAt (x := x₀)).hasStrictFDerivAt
      (TauCeti.hasFDerivAt_choleskyReconstructionCoordinates x₀) (by norm_num)
  have hleft : ∀ᶠ x in 𝓝 x₀,
      choleskyInvCoords p (TauCeti.choleskyReconstructionCoordinates p x) = x := by
    filter_upwards [(TauCeti.isOpen_posDiagLowerRegion p).mem_nhds hx₀] with x hx
    have hgram := (TauCeti.lowerTriangleGram_eq_symm_apply p x).symm
    have hpos := TauCeti.posDef_lowerTriangleGram p hx
    have hpos' : (((TauCeti.symmetricLowerCoordinates p).symm
        (TauCeti.choleskyReconstructionCoordinates p x) :
        selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ)) :
        Matrix (Fin p) (Fin p) ℝ).PosDef := hgram.symm ▸ hpos
    dsimp only [choleskyInvCoords]; split_ifs with hS
    · have hsub : (⟨(TauCeti.symmetricLowerCoordinates p).symm
          (TauCeti.choleskyReconstructionCoordinates p x), hS⟩ :
          TauCeti.PosDefMatrix p) = ⟨TauCeti.lowerTriangleGram p x, hpos⟩ := Subtype.ext hgram
      rw [hsub, TauCeti.choleskyLowerCoordinates_lowerTriangleGram p hx]
    · exact absurd hpos' hS
  have himg : TauCeti.choleskyReconstructionCoordinates p x₀ =
      TauCeti.symmetricLowerCoordinates p A.val := by
    rw [← TauCeti.symmetricLowerCoordinates_lowerTriangleGram p x₀,
      TauCeti.lowerTriangleGram_choleskyLowerCoordinates p A]
  simpa only [himg] using hstrict.to_local_left_inverse hleft

private lemma lowerTriangleMatrix_fderivCholeskyEquiv_symm {p : ℕ} (A : TauCeti.PosDefMatrix p)
    (v : TauCeti.lowerTriangle p → ℝ) :
    TauCeti.lowerTriangleMatrix p
      ((fderivCholeskyEquiv (TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A)).symm v) =
      (TauCeti.cholesky A).val *
        choleskySylvesterInv ((TauCeti.cholesky A).val⁻¹ *
          ((TauCeti.symmetricLowerCoordinates p).symm v : Matrix (Fin p) (Fin p) ℝ) *
          ((TauCeti.cholesky A).val⁻¹)ᵀ) := by
  let x₀ := TauCeti.choleskyLowerCoordinates p A
  have hx₀ := TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A
  let L : Matrix (Fin p) (Fin p) ℝ := (TauCeti.cholesky A).val
  have hL : L.IsPosDiagLowerTriangular := isPosDiagLowerTriangular_of_tauCeti (TauCeti.cholesky A)
  have hLx₀ : TauCeti.lowerTriangleMatrix p x₀ = L := by
    have hx₀_eq : x₀ = fun ij ↦ L ij.val.1 ij.val.2 :=
      funext (TauCeti.choleskyLowerCoordinates_apply p A)
    rw [hx₀_eq]; exact TauCeti.lowerTriangleMatrix_entries hL.isLowerTriangular
  let H : Matrix (Fin p) (Fin p) ℝ := ((TauCeti.symmetricLowerCoordinates p).symm v).val
  have hH : H.IsSymm := by
    simpa only [IsSymm] using selfAdjoint.transpose_coe
      ((TauCeti.symmetricLowerCoordinates p).symm v)
  let Y : Matrix (Fin p) (Fin p) ℝ := L * choleskySylvesterInv (L⁻¹ * H * (L⁻¹)ᵀ)
  let w : TauCeti.lowerTriangle p → ℝ := fun ij ↦ Y ij.val.1 ij.val.2
  have hw_mat : TauCeti.lowerTriangleMatrix p w = Y :=
    TauCeti.lowerTriangleMatrix_entries
      (hL.isLowerTriangular.mul (isLowerTriangular_choleskySylvesterInv _))
  have hfw : fderivCholeskyEquiv hx₀ w = v := by
    ext ij
    change TauCeti.fderivCholeskyReconstructionCoordinates p x₀ w ij = v ij
    rw [TauCeti.fderivCholeskyReconstructionCoordinates_apply, hLx₀, hw_mat,
      hL.mul_choleskySylvesterInv_add_transpose hH]
    exact TauCeti.coe_symmetricLowerCoordinates_symm_apply_of_ge p v ij.property
  rw [(fderivCholeskyEquiv hx₀).symm_apply_eq.mpr hfw.symm, hw_mat]

private def toLowerSymmCLM (p : ℕ) :
    Matrix (Fin p) (Fin p) ℝ →L[ℝ] (TauCeti.lowerTriangle p → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ij ↦ (1 / 2 : ℝ) * (A ij.val.1 ij.val.2 + A ij.val.2 ij.val.1)
      map_add' := fun A B ↦ by ext ij; simp only [Matrix.add_apply, Pi.add_apply]; ring
      map_smul' := fun c A ↦ by
        ext ij; simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

private lemma coe_symmetricLowerCoordinates_symm_toLowerSymmCLM {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) :
    (((TauCeti.symmetricLowerCoordinates p).symm (toLowerSymmCLM p A)) :
      Matrix (Fin p) (Fin p) ℝ) = (1 / 2 : ℝ) • (A + Aᵀ) := by
  ext i j; rw [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  by_cases h : j ≤ i
  · simpa [toLowerSymmCLM] using
      TauCeti.coe_symmetricLowerCoordinates_symm_apply_of_ge p (toLowerSymmCLM p A) h
  · rw [TauCeti.coe_symmetricLowerCoordinates_symm_apply_of_le p (toLowerSymmCLM p A)
      (le_of_not_ge h)]
    dsimp [toLowerSymmCLM]; ring

end FinCoordinates

section GeneralOrder

private lemma submatrix_mul_orderIso {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι]
    [LinearOrder κ] (M N : Matrix ι ι ℝ) (e : κ ≃o ι) :
    M.submatrix e e * N.submatrix e e = (M * N).submatrix e e := by
  simpa only [OrderIso.coe_toEquiv] using submatrix_mul_equiv M N e.toEquiv e.toEquiv e.toEquiv

private lemma posDef_submatrix_orderIso {ι κ : Type*} [Finite ι] [LinearOrder ι]
    [Finite κ] [LinearOrder κ] (e : κ ≃o ι) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (A.submatrix e e).PosDef := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  let L := hA.posSemidef.minimalCholesky
  have hLe : (L.submatrix e e).IsPosDiagLowerTriangular :=
    (PosSemidef.minimalCholesky_isPosDiag_of_posDef hA).submatrix e.strictMono
  have hgram : L.submatrix e e * (L.submatrix e e)ᵀ = A.submatrix e e := by
    rw [transpose_submatrix, submatrix_mul_orderIso L Lᵀ e,
      PosSemidef.minimalCholesky_mul_transpose]
  rw [← hgram]; exact posDef_mul_transpose_self_of_isUnit hLe.isUnit

private lemma posDef_submatrix_iff {ι κ : Type*} [Finite ι] [LinearOrder ι]
    [Finite κ] [LinearOrder κ] (e : κ ≃o ι) {A : Matrix ι ι ℝ} :
    (A.submatrix e e).PosDef ↔ A.PosDef := by
  refine ⟨fun hAe ↦ ?_, posDef_submatrix_orderIso e⟩
  have h := posDef_submatrix_orderIso e.symm hAe
  have heq : (A.submatrix e e).submatrix e.symm e.symm = A := by ext i j; simp
  rwa [heq] at h

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

private def reindexMatrixCLE {κ : Type*} (e : ι ≃ κ) :
    Matrix ι ι ℝ ≃L[ℝ] Matrix κ κ ℝ :=
  (Matrix.reindexLinearEquiv ℝ ℝ e e).toContinuousLinearEquiv

private lemma minimalCholesky_submatrix_orderIso {κ : Type*} [Fintype κ] [LinearOrder κ]
    (e : κ ≃o ι) {A : Matrix ι ι ℝ} (hA : A.PosDef) (hAe : (A.submatrix e e).PosDef) :
    hAe.posSemidef.minimalCholesky = hA.posSemidef.minimalCholesky.submatrix e e := by
  have hL : (hA.posSemidef.minimalCholesky.submatrix e e).IsPosDiagLowerTriangular :=
    (PosSemidef.minimalCholesky_isPosDiag_of_posDef hA).submatrix e.strictMono
  refine hAe.posSemidef.minimalCholesky_eq_of_isMinimal hL.isMinimalLowerTriangular ?_
  rw [transpose_submatrix, submatrix_mul_orderIso _ _ e, PosSemidef.minimalCholesky_mul_transpose]

private lemma submatrix_inv_orderIso {κ : Type*} [Fintype κ] [LinearOrder κ]
    (e : κ ≃o ι) {L : Matrix ι ι ℝ} (hL : IsUnit L) :
    (L.submatrix e e)⁻¹ = L⁻¹.submatrix e e := by
  refine Matrix.inv_eq_right_inv ?_
  rw [submatrix_mul_orderIso L L⁻¹ e, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL)]
  ext i j; simp [Matrix.one_apply, e.injective.eq_iff]

private lemma symmCholesky_eq_fin_comp (A : Matrix ι ι ℝ) :
    let p := Fintype.card ι
    let e : ι ≃o Fin p := (Fintype.orderIsoFinOfCardEq ι rfl).symm
    symmCholesky A =
      reindexMatrixCLE e.symm.toEquiv
        (LinearMap.toContinuousLinearMap (TauCeti.lowerTriangleMatrix p)
          (choleskyInvCoords p (toLowerSymmCLM p (reindexMatrixCLE e.toEquiv A)))) := by
  intro p e
  let S : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  have hSp_eq : (((TauCeti.symmetricLowerCoordinates p).symm
      (toLowerSymmCLM p (reindexMatrixCLE e.toEquiv A))) : Matrix (Fin p) (Fin p) ℝ) =
      S.submatrix e.symm e.symm := by
    rw [coe_symmetricLowerCoordinates_symm_toLowerSymmCLM]
    ext i j
    simp [S, reindexMatrixCLE, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]; ring
  by_cases hS : S.PosDef
  · have hSp : (S.submatrix e.symm e.symm).PosDef := (posDef_submatrix_iff e.symm).mpr hS
    have hSp' : (((TauCeti.symmetricLowerCoordinates p).symm
        (toLowerSymmCLM p (reindexMatrixCLE e.toEquiv A))) :
        Matrix (Fin p) (Fin p) ℝ).PosDef := hSp_eq.symm ▸ hSp
    rw [symmCholesky_def]; dsimp only [S] at hS; split_ifs
    dsimp only [choleskyInvCoords]; split_ifs with hSp₁
    swap; · exact absurd hSp' hSp₁
    let P : TauCeti.PosDefMatrix p :=
      ⟨(TauCeti.symmetricLowerCoordinates p).symm
        (toLowerSymmCLM p (reindexMatrixCLE e.toEquiv A)), hSp₁⟩
    have hchol : LinearMap.toContinuousLinearMap (TauCeti.lowerTriangleMatrix p)
        (TauCeti.choleskyLowerCoordinates p P) = (TauCeti.cholesky P).val := by
      have hL := isPosDiagLowerTriangular_of_tauCeti (TauCeti.cholesky P)
      change TauCeti.lowerTriangleMatrix p (TauCeti.choleskyLowerCoordinates p P) =
        (TauCeti.cholesky P).val
      rw [funext (TauCeti.choleskyLowerCoordinates_apply p P)]
      exact TauCeti.lowerTriangleMatrix_entries hL.isLowerTriangular
    rw [hchol, ← PosSemidef.minimalCholesky_eq_tauCeti_cholesky P,
      PosSemidef.minimalCholesky_congr P.property.posSemidef hSp.posSemidef hSp_eq,
      minimalCholesky_submatrix_orderIso e.symm hS hSp]
    ext i j; simp [reindexMatrixCLE]
  · have hnotSp : ¬ (S.submatrix e.symm e.symm).PosDef := mt (posDef_submatrix_iff e.symm).mp hS
    have hnotSp' : ¬ (((TauCeti.symmetricLowerCoordinates p).symm
        (toLowerSymmCLM p (reindexMatrixCLE e.toEquiv A))) :
        Matrix (Fin p) (Fin p) ℝ).PosDef := fun h ↦ hnotSp (hSp_eq ▸ h)
    rw [symmCholesky_def]; dsimp only [S] at hS; split_ifs
    dsimp only [choleskyInvCoords]; split_ifs with hSp₁
    · exact absurd hSp₁ hnotSp'
    · rw [map_zero, map_zero]

/-- **Strict Fréchet differentiability of Cholesky factorization**: at every symmetric positive
definite matrix `M : Matrix ι ι ℝ`, `symmCholesky` is strictly Fréchet differentiable with
derivative `choleskyFDeriv hM`. -/
theorem PosDef.hasStrictFDerivAt_symmCholesky {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    HasStrictFDerivAt symmCholesky (choleskyFDeriv hM) M := by
  let p := Fintype.card ι
  let e : ι ≃o Fin p := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  have hM_symm : M.IsSymm := by
    rw [IsSymm]
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
  have hMe_pos : (M.submatrix e.symm e.symm).PosDef := (posDef_submatrix_iff e.symm).mpr hM
  have hMe_sa : IsSelfAdjoint (M.submatrix e.symm e.symm) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      transpose_submatrix, hM_symm.eq]
  let A_p : TauCeti.PosDefMatrix p := ⟨⟨M.submatrix e.symm e.symm, hMe_sa⟩, hMe_pos⟩
  let inCLM : Matrix ι ι ℝ →L[ℝ] (TauCeti.lowerTriangle p → ℝ) :=
    (toLowerSymmCLM p).comp (reindexMatrixCLE e.toEquiv).toContinuousLinearMap
  let outCLM : (TauCeti.lowerTriangle p → ℝ) →L[ℝ] Matrix ι ι ℝ :=
    (reindexMatrixCLE e.symm.toEquiv).toContinuousLinearMap.comp
      (LinearMap.toContinuousLinearMap (TauCeti.lowerTriangleMatrix p))
  have hinM : inCLM M = TauCeti.symmetricLowerCoordinates p A_p.val := by
    apply (TauCeti.symmetricLowerCoordinates p).symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]; ext1
    change (((TauCeti.symmetricLowerCoordinates p).symm
      (toLowerSymmCLM p (M.submatrix e.symm e.symm))) : Matrix (Fin p) (Fin p) ℝ) =
      M.submatrix e.symm e.symm
    rw [coe_symmetricLowerCoordinates_symm_toLowerSymmCLM (M.submatrix e.symm e.symm),
      half_add_transpose_of_isSymm (by rw [IsSymm, transpose_submatrix, hM_symm.eq])]
  have hmid : HasStrictFDerivAt (choleskyInvCoords p)
      ((fderivCholeskyEquiv (TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A_p)).symm :
        (TauCeti.lowerTriangle p → ℝ) →L[ℝ] (TauCeti.lowerTriangle p → ℝ)) (inCLM M) := by
    rw [hinM]; exact hasStrictFDerivAt_choleskyInvCoords A_p
  have hcomp : HasStrictFDerivAt (fun A ↦ outCLM (choleskyInvCoords p (inCLM A)))
      (outCLM.comp
        (((fderivCholeskyEquiv
            (TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A_p)).symm :
          (TauCeti.lowerTriangle p → ℝ) →L[ℝ] (TauCeti.lowerTriangle p → ℝ)).comp inCLM)) M :=
    outCLM.hasStrictFDerivAt.comp M (hmid.comp M inCLM.hasStrictFDerivAt)
  have hfun_eq : symmCholesky = fun A ↦ outCLM (choleskyInvCoords p (inCLM A)) :=
    funext symmCholesky_eq_fin_comp
  have hderiv_eq : outCLM.comp
      (((fderivCholeskyEquiv
          (TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A_p)).symm :
        (TauCeti.lowerTriangle p → ℝ) →L[ℝ] (TauCeti.lowerTriangle p → ℝ)).comp inCLM) =
      choleskyFDeriv hM := by
    ext1 H
    change (TauCeti.lowerTriangleMatrix p
      ((fderivCholeskyEquiv
        (TauCeti.choleskyLowerCoordinates_mem_posDiagLowerRegion p A_p)).symm
        (toLowerSymmCLM p (H.submatrix e.symm e.symm)))).submatrix e e =
      choleskyFDeriv hM H
    rw [lowerTriangleMatrix_fderivCholeskyEquiv_symm A_p,
      coe_symmetricLowerCoordinates_symm_toLowerSymmCLM]
    have hLA :
        (TauCeti.cholesky A_p).val = hM.posSemidef.minimalCholesky.submatrix e.symm e.symm := by
      rw [← PosSemidef.minimalCholesky_eq_tauCeti_cholesky A_p]
      exact minimalCholesky_submatrix_orderIso e.symm hM hMe_pos
    let L := hM.posSemidef.minimalCholesky
    have hLinv : (L.submatrix e.symm e.symm)⁻¹ = L⁻¹.submatrix e.symm e.symm :=
      submatrix_inv_orderIso e.symm (PosSemidef.minimalCholesky_isPosDiag_of_posDef hM).isUnit
    have hHsymm_sub : (1 / 2 : ℝ) • (H.submatrix e.symm e.symm + (H.submatrix e.symm e.symm)ᵀ) =
        ((1 / 2 : ℝ) • (H + Hᵀ)).submatrix e.symm e.symm := by
      ext i j
      simp only [submatrix_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul]
    rw [hLA, hLinv, hHsymm_sub, transpose_submatrix,
      submatrix_mul_orderIso L⁻¹ ((1 / 2 : ℝ) • (H + Hᵀ)) e.symm,
      submatrix_mul_orderIso (L⁻¹ * ((1 / 2 : ℝ) • (H + Hᵀ))) (L⁻¹)ᵀ e.symm,
      ← choleskySylvesterInv_submatrix e.symm, submatrix_mul_orderIso L _ e.symm]
    ext a b; simp [L, choleskyFDeriv_apply]
  rwa [← hfun_eq, hderiv_eq] at hcomp

/-- **Fréchet differentiability of Cholesky factorization**: at every symmetric positive definite
matrix `M : Matrix ι ι ℝ`, `symmCholesky` has Fréchet derivative `choleskyFDeriv hM`. -/
theorem PosDef.hasFDerivAt_symmCholesky {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    HasFDerivAt symmCholesky (choleskyFDeriv hM) M :=
  hM.hasStrictFDerivAt_symmCholesky.hasFDerivAt

end GeneralOrder

section DerivativeNorm

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- For positive definite `M` with minimal Cholesky factor `L`,
`‖toEuclideanCLM L‖ = √‖toEuclideanCLM M‖`. -/
theorem PosDef.norm_toEuclideanCLM_minimalCholesky {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky‖ =
      Real.sqrt ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ := by
  let L := hM.posSemidef.minimalCholesky
  have hsq : ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ =
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ ^ 2 := by
    rw [← hM.posSemidef.minimalCholesky_mul_transpose, ← conjTranspose_eq_transpose_of_trivial]
    exact norm_toEuclideanCLM_mul_conjTranspose_self L
  rw [hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For positive definite `M` with minimal Cholesky factor `L`,
`‖toEuclideanCLM L⁻¹‖ ^ 2 = ‖toEuclideanCLM M⁻¹‖`. -/
theorem PosDef.norm_toEuclideanCLM_minimalCholesky_inv_sq {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) hM.posSemidef.minimalCholesky⁻¹‖ ^ 2 =
      ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ := by
  let L := hM.posSemidef.minimalCholesky
  have hMinv : M⁻¹ = (L⁻¹)ᴴ * L⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, ← hM.posSemidef.minimalCholesky_mul_transpose,
      Matrix.mul_inv_rev L Lᵀ, transpose_nonsing_inv]
  rw [hMinv, norm_toEuclideanCLM_conjTranspose_mul_self]

/-- Directional Frobenius norm bound for the Cholesky Fréchet derivative at `M`:
`‖choleskyFDeriv hM H‖ ≤ (1 / √2) * √‖M‖_2 * ‖M⁻¹‖_2 * ‖H‖_F`. -/
theorem PosDef.frobenius_norm_choleskyFDeriv_apply_le {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (H : Matrix ι ι ℝ) :
    ‖choleskyFDeriv hM H‖ ≤
      (1 / Real.sqrt 2) * Real.sqrt ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ *
        ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖H‖ := by
  let L := hM.posSemidef.minimalCholesky
  let S : Matrix ι ι ℝ := (1 / 2 : ℝ) • (H + Hᵀ)
  have hS_symm : S.IsSymm := by
    dsimp only [S]; rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm]
  have hS_norm : ‖S‖ ≤ ‖H‖ := by
    dsimp only [S]
    calc
      ‖(1 / 2 : ℝ) • (H + Hᵀ)‖ = (1 / 2 : ℝ) * ‖H + Hᵀ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖H‖ + ‖Hᵀ‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le H Hᵀ) (by norm_num)
      _ = ‖H‖ := by rw [frobenius_norm_transpose_eq]; ring
  have hZ_symm : (L⁻¹ * S * (L⁻¹)ᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS_symm.eq, Matrix.mul_assoc]
  have hZ_norm : ‖L⁻¹ * S * (L⁻¹)ᵀ‖ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖H‖ := by
    calc
      ‖L⁻¹ * S * (L⁻¹)ᵀ‖ ≤ ‖L⁻¹ * S‖ * ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (L⁻¹)ᵀ‖ :=
            frobenius_norm_mul_le_mul_norm_toEuclideanCLM (L⁻¹ * S) (L⁻¹)ᵀ
      _ ≤ (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L⁻¹‖ * ‖S‖) *
            ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L⁻¹‖ := by
            rw [← conjTranspose_eq_transpose_of_trivial, norm_toEuclideanCLM_conjTranspose]
            exact mul_le_mul_of_nonneg_right
              (frobenius_norm_mul_le_norm_toEuclideanCLM_mul L⁻¹ S) (norm_nonneg _)
      _ = ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖S‖ := by
            rw [← hM.norm_toEuclideanCLM_minimalCholesky_inv_sq]; ring
      _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖H‖ :=
            mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)
  rw [choleskyFDeriv_apply]
  calc
    ‖L * choleskySylvesterInv (L⁻¹ * S * (L⁻¹)ᵀ)‖
      ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ‖choleskySylvesterInv (L⁻¹ * S * (L⁻¹)ᵀ)‖ :=
          frobenius_norm_mul_le_norm_toEuclideanCLM_mul L _
    _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ * ((1 / Real.sqrt 2) * ‖L⁻¹ * S * (L⁻¹)ᵀ‖) :=
          mul_le_mul_of_nonneg_left hZ_symm.frobenius_norm_choleskySylvesterInv_le (norm_nonneg _)
    _ ≤ ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) L‖ *
          ((1 / Real.sqrt 2) * (‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖H‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hZ_norm (by positivity)) (norm_nonneg _)
    _ = (1 / Real.sqrt 2) * Real.sqrt ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M‖ *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) M⁻¹‖ * ‖H‖ := by
          rw [hM.norm_toEuclideanCLM_minimalCholesky]; ring

/-- **Sharpness of `PosDef.frobenius_norm_choleskyFDeriv_apply_le` for any nontrivial finite linear
order**: at the identity matrix `M = 1`, there exists a nonzero symmetric perturbation `H`
attaining equality `‖choleskyFDeriv PosDef.one H‖ = (1 / √2) * √‖1‖_2 * ‖1⁻¹‖_2 * ‖H‖_F = 1`. -/
theorem exists_frobenius_norm_choleskyFDeriv_apply_eq [Nontrivial ι] :
    ∃ H : Matrix ι ι ℝ, H.IsSymm ∧ H ≠ 0 ∧
      ‖choleskyFDeriv (PosDef.one : (1 : Matrix ι ι ℝ).PosDef) H‖ =
        (1 / Real.sqrt 2) *
          Real.sqrt ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)‖ *
          ‖toEuclideanCLM (n := ι) (𝕜 := ℝ) (1 : Matrix ι ι ℝ)⁻¹‖ * ‖H‖ ∧
      ‖choleskyFDeriv (PosDef.one : (1 : Matrix ι ι ℝ).PosDef) H‖ = 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  let h1 : (1 : Matrix ι ι ℝ).PosDef := PosDef.one
  let H : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0
  have hH_symm : H.IsSymm := by
    ext i j
    simp only [transpose_apply, H, Matrix.of_apply]
    by_cases h : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · have h' : (j = a ∧ i = b) ∨ (j = b ∧ i = a) := by tauto
      simp [h, h']
    · have h' : ¬ ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by tauto
      simp [h, h']
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have hab0 : H a b = 0 := by rw [h0]; rfl
    simp [H] at hab0
  have hH_diag : ∀ i, H i i = 0 := fun i ↦ by
    simp only [H, Matrix.of_apply]
    split_ifs with h
    · exfalso
      rcases h with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hab (h1'.symm.trans h2')
      · exact hab (h2'.symm.trans h1')
    · rfl
  have hH_norm : ‖H‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [frobenius_norm_sq_eq_sum, Real.sq_sqrt (by norm_num)]
    have hrow : ∀ i : ι, ∑ j : ι, ‖H i j‖ ^ 2 =
        (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0) := fun i ↦ by
      by_cases hia : i = a
      · subst i
        have hpt : ∀ j : ι, ‖H a j‖ ^ 2 = if j = b then (1 : ℝ) else 0 := fun j ↦ by
          by_cases hjb : j = b
          · subst j; simp [H]
          · simp [H, hjb, hab]
        rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
        simp [hab]
      · by_cases hib : i = b
        · subst i
          have hpt : ∀ j : ι, ‖H b j‖ ^ 2 = if j = a then (1 : ℝ) else 0 := fun j ↦ by
            by_cases hja : j = a
            · subst j; simp [H]
            · simp [H, hja, hab.symm]
          rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
          simp [hab.symm]
        · have hpt : ∀ j : ι, ‖H i j‖ ^ 2 = 0 := fun j ↦ by simp [H, hia, hib]
          rw [Finset.sum_congr rfl fun j _ ↦ hpt j]
          simp [hia, hib]
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib]
    simp; norm_num
  have hDH : choleskyFDeriv h1 H = choleskySylvesterInv H := by
    rw [choleskyFDeriv_apply_of_isSymm h1 hH_symm, PosSemidef.minimalCholesky_one _, inv_one,
      transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  have hDH_norm : ‖choleskyFDeriv h1 H‖ = 1 := by
    rw [hDH, hH_symm.frobenius_norm_choleskySylvesterInv_eq_iff.mpr hH_diag, hH_norm]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  refine ⟨H, hH_symm, hH_ne, ?_, hDH_norm⟩
  rw [hDH_norm, inv_one, map_one, norm_one, Real.sqrt_one, mul_one, mul_one, hH_norm]
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

/-- **Sharpness of `PosDef.frobenius_norm_choleskyFDeriv_apply_le` on `Fin 2`**: at the `2 × 2`
identity matrix `M = 1`, there exists a nonzero symmetric perturbation `H` attaining equality
`‖choleskyFDeriv PosDef.one H‖ = (1 / √2) * √‖1‖_2 * ‖1⁻¹‖_2 * ‖H‖_F = 1`. -/
theorem frobenius_norm_choleskyFDeriv_apply_one_fin_two :
    ∃ H : Matrix (Fin 2) (Fin 2) ℝ, H.IsSymm ∧ H ≠ 0 ∧
      ‖choleskyFDeriv (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef) H‖ =
        (1 / Real.sqrt 2) *
          Real.sqrt ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ *
          ‖toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ * ‖H‖ ∧
      ‖choleskyFDeriv (PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef) H‖ = 1 :=
  exists_frobenius_norm_choleskyFDeriv_apply_eq

end DerivativeNorm

end CholeskyFDeriv

end Matrix
