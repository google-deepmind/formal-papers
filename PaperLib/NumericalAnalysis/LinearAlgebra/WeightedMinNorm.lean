module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Weighted Minimum-Norm Solves, Gram Pseudoinverses, and KKT Saddle-Point Systems

This module develops Moore–Penrose pseudoinverse identities for Gram and block-zero matrices,
weighted minimum-norm constrained linear solves `(W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ d` and
`(W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ d` for symmetric positive-definite weights `W > 0`, Pythagorean
variational optimality over feasible affine subspaces `{p | C *ᵥ p = d}`, and the exact `2 × 2`
block KKT saddle-point characterization.

## Main declarations

- **Gram & block-zero pseudoinverse identities**:
  `Matrix.conjTranspose_mul_self_mul_pinv_mul_conjTranspose`,
  `Matrix.transpose_mul_self_mul_pinv_mul_transpose`,
  `Matrix.pinv_conjTranspose_mul_self_mul_conjTranspose`,
  `Matrix.pinv_transpose_mul_self_mul_transpose`,
  `Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose`,
  `Matrix.mul_pinv_conjTranspose_mul_self_mul_conjTranspose_eq_one`,
  `Matrix.mul_pinv_transpose_mul_self_mul_transpose`,
  `Matrix.mul_pinv_transpose_mul_self_mul_transpose_eq_one`,
  `Matrix.pinv_fromBlocks_zero`,
  `Matrix.mul_mul_pinv_mul_mulVec_of_mem_range`,
  `Matrix.mul_transpose_mul_pinv_mul_mulVec_eq_self_of_mulVec_injective`.
- **Weighted minimum-norm solves & variational optimality**:
  `Matrix.weightedMinNormSol`, `Matrix.weightedMinNormSolPinv`,
  `Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol`,
  `Matrix.mulVec_weightedMinNormSol`, `Matrix.mulVec_weightedMinNormSolPinv`,
  `Matrix.weightedNormSq_eq_weightedNormSq_weightedMinNormSolPinv_add`,
  `Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv`,
  `Matrix.eq_weightedMinNormSolPinv_iff_weightedNormSq_eq`,
  `Matrix.isLeast_half_norm_sq_weightedMinNormSolPinv`,
  `Matrix.eq_weightedMinNormSolPinv_iff_half_norm_sq_eq`.
- **KKT saddle-point equivalence**:
  `Matrix.isUnit_kktMatrix`, `Matrix.kkt_mulVec_iff`, `Matrix.existsUnique_kkt_mulVec`,
  `Matrix.kkt_primal_eq_weightedMinNormSol_of_zero`,
  `Matrix.kkt_primal_eq_weightedMinNormSol_iff`.
- **Concrete `Fin 2` witnesses**:
  `Matrix.kkt_primal_eq_weightedMinNormSol_fin_two_witness`,
  `Matrix.kkt_primal_ne_weightedMinNormSol_fin_two_witness`,
  `Matrix.weightedMinNormSolPinv_rank_deficient_fin_two_witness`.

## References

* Mohamed A. Shabara, Ossama Abdelkhalik, *On The Dynamics Of Variable-Shape Wave Energy
  Converters*, arXiv:2201.08942 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Moore–Penrose Gram & Block-Zero Pseudoinverse Identities -/

section StarOrderedGram

variable {R k m n p q : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

/-- Over a star-ordered field `R`, `(Cᴴ * C) * (Cᴴ * C).pinv * Cᴴ = Cᴴ` for any
`C : Matrix k n R`. -/
theorem conjTranspose_mul_self_mul_pinv_mul_conjTranspose [Fintype k] [Fintype n]
    (C : Matrix k n R) :
    (Cᴴ * C) * (Cᴴ * C).pinv * Cᴴ = Cᴴ := by
  let D : Matrix n k R := (Cᴴ * C) * (Cᴴ * C).pinv * Cᴴ - Cᴴ
  have hDC : D * C = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc ((Cᴴ * C) * (Cᴴ * C).pinv) Cᴴ C,
      mul_pinv_mul_self (Cᴴ * C), sub_self]
  have hCD : Cᴴ * Dᴴ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_zero] using congrArg Matrix.conjTranspose hDC
  have hDD : D * Dᴴ = 0 := by
    calc D * Dᴴ
        = (Cᴴ * C) * (Cᴴ * C).pinv * (Cᴴ * Dᴴ) - Cᴴ * Dᴴ := by
            rw [Matrix.sub_mul, Matrix.mul_assoc ((Cᴴ * C) * (Cᴴ * C).pinv) Cᴴ Dᴴ]
      _ = 0 := by rw [hCD, Matrix.mul_zero, sub_zero]
  have hDh : Dᴴ = 0 := conjTranspose_mul_self_eq_zero.mp (by simpa using hDD)
  have hD : D = 0 := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hDh
  exact sub_eq_zero.mp hD

/-- Over a star-ordered field `R`, `(Cᴴ * C).pinv * Cᴴ = C.pinv` for any `C : Matrix k n R`. -/
theorem pinv_conjTranspose_mul_self_mul_conjTranspose [Fintype k] [Fintype n]
    (C : Matrix k n R) :
    (Cᴴ * C).pinv * Cᴴ = C.pinv := by
  symm
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hpinvH : (Cᴴ * C).pinvᴴ = (Cᴴ * C).pinv := by
    rw [← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hright : C * (Cᴴ * C).pinv * (Cᴴ * C) = C := by
    have h := congrArg Matrix.conjTranspose
      (conjTranspose_mul_self_mul_pinv_mul_conjTranspose C)
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hpinvH, Matrix.mul_assoc] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_assoc] using hright
  · calc ((Cᴴ * C).pinv * Cᴴ) * C * ((Cᴴ * C).pinv * Cᴴ)
        = ((Cᴴ * C).pinv * (Cᴴ * C) * (Cᴴ * C).pinv) * Cᴴ := by simp only [Matrix.mul_assoc]
      _ = (Cᴴ * C).pinv * Cᴴ := by rw [pinv_mul_self_mul_pinv]
  · rw [← Matrix.mul_assoc]
    exact isHermitian_mul_mul_conjTranspose C (by rw [IsHermitian, hpinvH])
  · rw [Matrix.mul_assoc]
    exact isHermitian_pinv_mul (Cᴴ * C)

/-- Over a star-ordered field `R`, `C * (Cᴴ * C).pinv * Cᴴ = C * C.pinv` for any
`C : Matrix k n R`. -/
theorem mul_pinv_conjTranspose_mul_self_mul_conjTranspose [Fintype k] [Fintype n]
    (C : Matrix k n R) :
    C * (Cᴴ * C).pinv * Cᴴ = C * C.pinv := by
  rw [Matrix.mul_assoc, pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- If `Cᴴ.mulVec` is injective, then `C * (Cᴴ * C).pinv * Cᴴ = 1`. -/
theorem mul_pinv_conjTranspose_mul_self_mul_conjTranspose_eq_one [Fintype k] [DecidableEq k]
    [Fintype n] {C : Matrix k n R} (hC : Function.Injective Cᴴ.mulVec) :
    C * (Cᴴ * C).pinv * Cᴴ = 1 := by
  have hunit : IsUnit (C * Cᴴ) := by
    simpa only [conjTranspose_conjTranspose] using
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective Cᴴ).mpr hC
  have hvec : Function.Injective C.vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective C).mp hunit
  have hdet : IsUnit (C * Cᴴ).det := (isUnit_iff_isUnit_det _).mp hunit
  rw [mul_pinv_conjTranspose_mul_self_mul_conjTranspose, pinv_eq_of_vecMul_injective hvec,
    ← Matrix.mul_assoc, mul_nonsing_inv _ hdet]

/-- Block-zero pseudoinverse identity: `(fromBlocks M 0 0 0).pinv = fromBlocks M.pinv 0 0 0`. -/
theorem pinv_fromBlocks_zero [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (M : Matrix m n R) :
    (fromBlocks M (0 : Matrix m q R) (0 : Matrix p n R) (0 : Matrix p q R)).pinv =
      fromBlocks M.pinv (0 : Matrix n p R) (0 : Matrix q m R) (0 : Matrix q p R) := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, mul_pinv_mul_self]
  · simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      pinv_mul_self_mul_pinv]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, conjTranspose_zero,
      (isHermitian_mul_pinv M).eq]
  · rw [IsHermitian, fromBlocks_multiply, fromBlocks_conjTranspose]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, conjTranspose_zero,
      (isHermitian_pinv_mul M).eq]

end StarOrderedGram

section RealGram

open scoped MatrixOrder

variable {k n : Type*} [Fintype k] [Fintype n]

/-- Real transpose specialization: `(Cᵀ * C) * (Cᵀ * C).pinv * Cᵀ = Cᵀ`. -/
theorem transpose_mul_self_mul_pinv_mul_transpose (C : Matrix k n ℝ) :
    (Cᵀ * C) * (Cᵀ * C).pinv * Cᵀ = Cᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_self_mul_pinv_mul_conjTranspose C

/-- Real transpose specialization: `(Cᵀ * C).pinv * Cᵀ = C.pinv`. -/
theorem pinv_transpose_mul_self_mul_transpose (C : Matrix k n ℝ) :
    (Cᵀ * C).pinv * Cᵀ = C.pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_conjTranspose_mul_self_mul_conjTranspose C

/-- Real transpose specialization: `C * (Cᵀ * C).pinv * Cᵀ = C * C.pinv`. -/
theorem mul_pinv_transpose_mul_self_mul_transpose (C : Matrix k n ℝ) :
    C * (Cᵀ * C).pinv * Cᵀ = C * C.pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    mul_pinv_conjTranspose_mul_self_mul_conjTranspose C

/-- Over `ℝ`, if `Cᵀ.mulVec` is injective, then `C * (Cᵀ * C).pinv * Cᵀ = 1`. -/
theorem mul_pinv_transpose_mul_self_mul_transpose_eq_one [DecidableEq k] {C : Matrix k n ℝ}
    (hC : Function.Injective Cᵀ.mulVec) :
    C * (Cᵀ * C).pinv * Cᵀ = 1 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    mul_pinv_conjTranspose_mul_self_mul_conjTranspose_eq_one (C := C)
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hC)

/-- For real SPD `W : Matrix n n ℝ`, any `C : Matrix k n ℝ`, and any `v : n → ℝ`,
`((C * W * Cᵀ) * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ v) = C *ᵥ v`. -/
theorem mul_mul_pinv_mul_mulVec_of_mem_range {W : Matrix n n ℝ} (hW : W.PosDef)
    (C : Matrix k n ℝ) (v : n → ℝ) :
    ((C * W * Cᵀ) * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ v) = C *ᵥ v := by
  classical
  let Smat : Matrix n n ℝ := CFC.sqrt W
  have hS_unit : IsUnit Smat := hW.isStrictlyPositive.isUnit_cfcSqrt W
  have hS_det : IsUnit Smat.det := (isUnit_iff_isUnit_det _).mp hS_unit
  let Sinv : Matrix n n ℝ := Smat⁻¹
  have hSS : Smat * Sinv = 1 := Matrix.mul_nonsing_inv _ hS_det
  have hS_mul : Smat * Smatᵀ = W := hW.posSemidef.sqrt_mul_transpose_sqrt
  let A : Matrix k n ℝ := C * Smat
  have hAA : A * Aᵀ = C * W * Cᵀ := by
    calc A * Aᵀ
        = C * (Smat * Smatᵀ) * Cᵀ := by simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C * W * Cᵀ := by rw [hS_mul]
  have hproj : (A * Aᵀ) * (A * Aᵀ).pinv * A = A := by
    simpa only [Matrix.transpose_transpose] using transpose_mul_self_mul_pinv_mul_transpose Aᵀ
  calc ((C * W * Cᵀ) * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ v)
      = ((A * Aᵀ) * (A * Aᵀ).pinv) *ᵥ ((A * Sinv) *ᵥ v) := by
          rw [hAA, show A * Sinv = C by rw [Matrix.mul_assoc, hSS, Matrix.mul_one]]
    _ = ((A * Aᵀ) * (A * Aᵀ).pinv * A) *ᵥ (Sinv *ᵥ v) := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = (A * Sinv) *ᵥ v := by rw [hproj, mulVec_mulVec]
    _ = C *ᵥ v := by rw [Matrix.mul_assoc, hSS, Matrix.mul_one]

/-- For real SPD `W : Matrix n n ℝ`, `C : Matrix k n ℝ` with `Function.Injective C.mulVec`, and
any `v : n → ℝ`, `(W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ v) = v`. -/
theorem mul_transpose_mul_pinv_mul_mulVec_eq_self_of_mulVec_injective {W : Matrix n n ℝ}
    (hW : W.PosDef) {C : Matrix k n ℝ} (hC : Function.Injective C.mulVec) (v : n → ℝ) :
    (W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ v) = v := by
  classical
  let Smat : Matrix n n ℝ := CFC.sqrt W
  have hS_unit : IsUnit Smat := hW.isStrictlyPositive.isUnit_cfcSqrt W
  have hS_det : IsUnit Smat.det := (isUnit_iff_isUnit_det _).mp hS_unit
  let Sinv : Matrix n n ℝ := Smat⁻¹
  have hSS : Smat * Sinv = 1 := Matrix.mul_nonsing_inv _ hS_det
  have hS'S : Sinv * Smat = 1 := Matrix.nonsing_inv_mul _ hS_det
  have hS_mul : Smat * Smatᵀ = W := hW.posSemidef.sqrt_mul_transpose_sqrt
  have hS_inj : Function.Injective Smat.mulVec := by
    intro x y hxy
    have h := congrArg (Sinv *ᵥ ·) hxy
    simpa only [mulVec_mulVec, hS'S, one_mulVec] using h
  let A : Matrix k n ℝ := C * Smat
  have hA_inj : Function.Injective A.mulVec := by
    intro x y hxy
    exact hS_inj (hC (by simpa only [A, ← mulVec_mulVec] using hxy))
  have hAA : A * Aᵀ = C * W * Cᵀ := by
    calc A * Aᵀ
        = C * (Smat * Smatᵀ) * Cᵀ := by simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = C * W * Cᵀ := by rw [hS_mul]
  have hApinv : A.pinv = (Aᵀ * A)⁻¹ * Aᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_mulVec_injective hA_inj
  have hAtA_unit : IsUnit (Aᵀ * A) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA_inj
  have hApinv_mul : A.pinv * A = 1 := by
    rw [hApinv, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hAtA_unit)]
  have hAT_pinv : (A * Aᵀ).pinv * A = A.pinvᵀ := by
    have h1 := pinv_transpose_mul_self_mul_transpose Aᵀ
    have h2 : Aᵀ.pinv = A.pinvᵀ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A
    simpa only [Matrix.transpose_transpose, h2] using h1
  have hleft : Aᵀ * (A * Aᵀ).pinv * A = 1 := by
    rw [Matrix.mul_assoc, hAT_pinv, ← Matrix.transpose_mul, hApinv_mul, Matrix.transpose_one]
  calc (W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ v)
      = (Smat * (Aᵀ * (A * Aᵀ).pinv * A) * Sinv) *ᵥ v := by
          have hW_eq : W = Smat * Smatᵀ := hS_mul.symm
          have hC_eq : C = A * Sinv := by rw [Matrix.mul_assoc, hSS, Matrix.mul_one]
          have hAT : Smatᵀ * Cᵀ = Aᵀ := by simp [A, Matrix.transpose_mul]
          rw [← hAA, hW_eq, Matrix.mul_assoc Smat Smatᵀ Cᵀ, hAT, hC_eq]
          simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = v := by rw [hleft, Matrix.mul_one, hSS, one_mulVec]

end RealGram

/-! ### 2. Weighted Minimum-Norm Constrained Linear Solves -/

section WeightedMinNormDefs

variable {n k : Type*} [Fintype n] [Fintype k]

/-- Nonsingular-Gram weighted minimum-norm solve `(W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ d` for the
constrained linear system `C *ᵥ p = d`. -/
noncomputable def weightedMinNormSol [DecidableEq k] (W : Matrix n n ℝ) (C : Matrix k n ℝ)
    (d : k → ℝ) : n → ℝ :=
  (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ d

/-- Definitional formula for `Matrix.weightedMinNormSol`. -/
theorem weightedMinNormSol_def [DecidableEq k] (W : Matrix n n ℝ) (C : Matrix k n ℝ)
    (d : k → ℝ) :
    weightedMinNormSol W C d = (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ d := rfl

@[simp, grind =]
theorem weightedMinNormSol_zero [DecidableEq k] (W : Matrix n n ℝ) (C : Matrix k n ℝ) :
    weightedMinNormSol W C 0 = 0 := by
  simp [weightedMinNormSol]

@[simp, grind =]
theorem weightedMinNormSol_add [DecidableEq k] (W : Matrix n n ℝ) (C : Matrix k n ℝ)
    (d₁ d₂ : k → ℝ) :
    weightedMinNormSol W C (d₁ + d₂) = weightedMinNormSol W C d₁ + weightedMinNormSol W C d₂ := by
  simp [weightedMinNormSol, mulVec_add]

@[simp, grind =]
theorem weightedMinNormSol_smul [DecidableEq k] (W : Matrix n n ℝ) (C : Matrix k n ℝ)
    (a : ℝ) (d : k → ℝ) :
    weightedMinNormSol W C (a • d) = a • weightedMinNormSol W C d := by
  simp [weightedMinNormSol, mulVec_smul]

/-- Pseudoinverse weighted minimum-norm solve `(W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ d` for the
constrained linear system `C *ᵥ p = d`, valid without assuming invertibility of `C * W * Cᵀ`. -/
noncomputable def weightedMinNormSolPinv (W : Matrix n n ℝ) (C : Matrix k n ℝ)
    (d : k → ℝ) : n → ℝ :=
  (W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ d

/-- Definitional formula for `Matrix.weightedMinNormSolPinv`. -/
theorem weightedMinNormSolPinv_def (W : Matrix n n ℝ) (C : Matrix k n ℝ) (d : k → ℝ) :
    weightedMinNormSolPinv W C d = (W * Cᵀ * (C * W * Cᵀ).pinv) *ᵥ d := rfl

@[simp, grind =]
theorem weightedMinNormSolPinv_zero (W : Matrix n n ℝ) (C : Matrix k n ℝ) :
    weightedMinNormSolPinv W C 0 = 0 := by
  simp [weightedMinNormSolPinv]

@[simp, grind =]
theorem weightedMinNormSolPinv_add (W : Matrix n n ℝ) (C : Matrix k n ℝ) (d₁ d₂ : k → ℝ) :
    weightedMinNormSolPinv W C (d₁ + d₂) =
      weightedMinNormSolPinv W C d₁ + weightedMinNormSolPinv W C d₂ := by
  simp [weightedMinNormSolPinv, mulVec_add]

@[simp, grind =]
theorem weightedMinNormSolPinv_smul (W : Matrix n n ℝ) (C : Matrix k n ℝ) (a : ℝ)
    (d : k → ℝ) :
    weightedMinNormSolPinv W C (a • d) = a • weightedMinNormSolPinv W C d := by
  simp [weightedMinNormSolPinv, mulVec_smul]

/-- When `C * W * Cᵀ` is invertible, `weightedMinNormSolPinv` coincides with
`weightedMinNormSol`. -/
theorem weightedMinNormSolPinv_eq_weightedMinNormSol [DecidableEq k] {W : Matrix n n ℝ}
    {C : Matrix k n ℝ} (hCW : IsUnit (C * W * Cᵀ)) (d : k → ℝ) :
    weightedMinNormSolPinv W C d = weightedMinNormSol W C d := by
  rw [weightedMinNormSolPinv_def, weightedMinNormSol_def, IsUnit.pinv_eq_inv hCW]

end WeightedMinNormDefs

section ConstraintAndOptimality

variable {n k : Type*} [Fintype n] [Fintype k]

/-- When `C * W * Cᵀ` is invertible, `weightedMinNormSol W C d` satisfies `C *ᵥ p = d`. -/
theorem mulVec_weightedMinNormSol [DecidableEq k] {W : Matrix n n ℝ} {C : Matrix k n ℝ}
    (hCW : IsUnit (C * W * Cᵀ)) (d : k → ℝ) :
    C *ᵥ weightedMinNormSol W C d = d := by
  have hdet : IsUnit (C * W * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hCW
  rw [weightedMinNormSol_def, mulVec_mulVec, ← Matrix.mul_assoc C (W * Cᵀ),
    ← Matrix.mul_assoc C W Cᵀ, mul_nonsing_inv _ hdet, one_mulVec]

/-- When `W` is positive definite and `d` lies in the range of `C`,
`weightedMinNormSolPinv W C d` satisfies `C *ᵥ p = d` without assuming invertibility of
`C * W * Cᵀ`. -/
theorem mulVec_weightedMinNormSolPinv {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix k n ℝ}
    {d : k → ℝ} (hd : ∃ x : n → ℝ, C *ᵥ x = d) :
    C *ᵥ weightedMinNormSolPinv W C d = d := by
  obtain ⟨v, rfl⟩ := hd
  calc C *ᵥ weightedMinNormSolPinv W C (C *ᵥ v)
      = ((C * W * Cᵀ) * (C * W * Cᵀ).pinv) *ᵥ (C *ᵥ v) := by
          rw [weightedMinNormSolPinv_def, mulVec_mulVec]
          simp only [Matrix.mul_assoc]
    _ = C *ᵥ v := mul_mul_pinv_mul_mulVec_of_mem_range hW C v

private lemma dotProduct_inv_mulVec_weightedMinNormSolPinv_sub [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix k n ℝ} {d : k → ℝ}
    (hd : ∃ x : n → ℝ, C *ᵥ x = d) {p : n → ℝ} (hp : C *ᵥ p = d) :
    weightedMinNormSolPinv W C d ⬝ᵥ (W⁻¹ *ᵥ (p - weightedMinNormSolPinv W C d)) = 0 := by
  let pStar := weightedMinNormSolPinv W C d
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hWinv_symm : W⁻¹ᵀ = W⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW.inv.isHermitian.eq
  have hWinv_pStar : W⁻¹ *ᵥ pStar = Cᵀ *ᵥ ((C * W * Cᵀ).pinv *ᵥ d) := by
    dsimp [pStar]
    rw [weightedMinNormSolPinv_def, mulVec_mulVec,
      show W⁻¹ * (W * Cᵀ * (C * W * Cᵀ).pinv) =
          (W⁻¹ * W) * Cᵀ * (C * W * Cᵀ).pinv by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ hW_det, Matrix.one_mul, ← mulVec_mulVec]
  have hCp : C *ᵥ (p - pStar) = 0 := by
    rw [mulVec_sub, hp, mulVec_weightedMinNormSolPinv hW hd, sub_self]
  calc pStar ⬝ᵥ (W⁻¹ *ᵥ (p - pStar))
      = (p - pStar) ⬝ᵥ (W⁻¹ᵀ *ᵥ pStar) := by
          rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
    _ = (p - pStar) ⬝ᵥ (Cᵀ *ᵥ ((C * W * Cᵀ).pinv *ᵥ d)) := by
          rw [hWinv_symm, hWinv_pStar]
    _ = (C *ᵥ (p - pStar)) ⬝ᵥ ((C * W * Cᵀ).pinv *ᵥ d) := by
          rw [dotProduct_mulVec, vecMul_transpose]
    _ = 0 := by rw [hCp, zero_dotProduct]

/-- **Pythagorean weighted-norm decomposition.** For real SPD `W`, consistent `d`
(`∃ x, C *ᵥ x = d`), `p* = weightedMinNormSolPinv W C d`, and any feasible `p` (`C *ᵥ p = d`),
`p ⬝ᵥ (W⁻¹ *ᵥ p) = p* ⬝ᵥ (W⁻¹ *ᵥ p*) + (p - p*) ⬝ᵥ (W⁻¹ *ᵥ (p - p*))`. -/
theorem weightedNormSq_eq_weightedNormSq_weightedMinNormSolPinv_add [DecidableEq n]
    {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix k n ℝ} {d : k → ℝ}
    (hd : ∃ x : n → ℝ, C *ᵥ x = d) {p : n → ℝ} (hp : C *ᵥ p = d) :
    let pStar := weightedMinNormSolPinv W C d
    p ⬝ᵥ (W⁻¹ *ᵥ p) = pStar ⬝ᵥ (W⁻¹ *ᵥ pStar) + (p - pStar) ⬝ᵥ (W⁻¹ *ᵥ (p - pStar)) := by
  intro pStar
  have horth1 : pStar ⬝ᵥ (W⁻¹ *ᵥ (p - pStar)) = 0 :=
    dotProduct_inv_mulVec_weightedMinNormSolPinv_sub hW hd hp
  have hWinv_symm : W⁻¹ᵀ = W⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW.inv.isHermitian.eq
  have horth2 : (p - pStar) ⬝ᵥ (W⁻¹ *ᵥ pStar) = 0 := by
    calc (p - pStar) ⬝ᵥ (W⁻¹ *ᵥ pStar)
        = pStar ⬝ᵥ (W⁻¹ᵀ *ᵥ (p - pStar)) := by
            rw [dotProduct_mulVec, mulVec_transpose, dotProduct_comm]
      _ = 0 := by rw [hWinv_symm, horth1]
  have hp_eq : p = pStar + (p - pStar) := (add_sub_cancel pStar p).symm
  conv_lhs => rw [hp_eq]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, horth1, horth2,
    add_zero, zero_add]

/-- **Variational optimality (`IsLeast`).** For real SPD `W` and consistent `d`
(`∃ x, C *ᵥ x = d`), `p* = weightedMinNormSolPinv W C d` minimizes `p ⬝ᵥ (W⁻¹ *ᵥ p)` over the
feasible set `{p | C *ᵥ p = d}`. -/
theorem isLeast_weightedNormSq_weightedMinNormSolPinv [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) (C : Matrix k n ℝ) {d : k → ℝ} (hd : ∃ x : n → ℝ, C *ᵥ x = d) :
    let pStar := weightedMinNormSolPinv W C d
    IsLeast ((fun p ↦ p ⬝ᵥ (W⁻¹ *ᵥ p)) '' {p | C *ᵥ p = d}) (pStar ⬝ᵥ (W⁻¹ *ᵥ pStar)) := by
  intro pStar
  refine ⟨⟨pStar, mulVec_weightedMinNormSolPinv hW hd, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  rw [weightedNormSq_eq_weightedNormSq_weightedMinNormSolPinv_add hW hd hp]
  have hnonneg : 0 ≤ (p - pStar) ⬝ᵥ (W⁻¹ *ᵥ (p - pStar)) := by
    simpa using hW.inv.posSemidef.dotProduct_mulVec_nonneg (p - pStar)
  exact le_add_of_nonneg_right hnonneg

/-- **Uniqueness of the weighted minimum-norm minimizer.** Among feasible vectors `p`
(`C *ᵥ p = d`), `p ⬝ᵥ (W⁻¹ *ᵥ p) = p* ⬝ᵥ (W⁻¹ *ᵥ p*)` holds if and only if `p = p*`. -/
theorem eq_weightedMinNormSolPinv_iff_weightedNormSq_eq [DecidableEq n] {W : Matrix n n ℝ}
    (hW : W.PosDef) {C : Matrix k n ℝ} {d : k → ℝ} (hd : ∃ x : n → ℝ, C *ᵥ x = d)
    {p : n → ℝ} (hp : C *ᵥ p = d) :
    let pStar := weightedMinNormSolPinv W C d
    p ⬝ᵥ (W⁻¹ *ᵥ p) = pStar ⬝ᵥ (W⁻¹ *ᵥ pStar) ↔ p = pStar := by
  intro pStar
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdecomp := weightedNormSq_eq_weightedNormSq_weightedMinNormSolPinv_add hW hd hp
  dsimp only at hdecomp
  rw [heq] at hdecomp
  have hzero : (p - pStar) ⬝ᵥ (W⁻¹ *ᵥ (p - pStar)) = 0 := by linarith
  by_contra hne
  have hpos : 0 < (p - pStar) ⬝ᵥ (W⁻¹ *ᵥ (p - pStar)) := by
    simpa using hW.inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  exact hpos.ne' hzero

private lemma half_norm_sq_toLp_mulVec_eq {m : Type*} [Fintype m] [DecidableEq n]
    (B : Matrix m n ℝ) (hB : Function.Injective B.mulVec) (p : n → ℝ) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ p)‖ ^ 2 =
      (1 / 2 : ℝ) * (p ⬝ᵥ (((Bᵀ * B)⁻¹)⁻¹ *ᵥ p)) := by
  have hpos : (Bᵀ * B).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self B hB
  have hdet : IsUnit (Bᵀ * B).det := (isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hinv : ((Bᵀ * B)⁻¹)⁻¹ = Bᵀ * B := by
    refine Matrix.inv_eq_right_inv ?_
    exact Matrix.nonsing_inv_mul _ hdet
  have hnorm : ‖WithLp.toLp 2 (B *ᵥ p)‖ ^ 2 = (B *ᵥ p) ⬝ᵥ (B *ᵥ p) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [hnorm]
  congr 1
  calc (B *ᵥ p) ⬝ᵥ (B *ᵥ p)
      = (p ᵥ* Bᵀ) ⬝ᵥ (B *ᵥ p) := by rw [vecMul_transpose]
    _ = p ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ p)) := by rw [← dotProduct_mulVec]
    _ = p ⬝ᵥ ((Bᵀ * B) *ᵥ p) := by rw [mulVec_mulVec]
    _ = p ⬝ᵥ (((Bᵀ * B)⁻¹)⁻¹ *ᵥ p) := by rw [hinv]

/-- **Least-squares energy specialization.** For `B : Matrix m n ℝ` with
`Function.Injective B.mulVec`, `W = (Bᵀ * B)⁻¹`, and consistent `d`,
`p* = weightedMinNormSolPinv (Bᵀ * B)⁻¹ C d` minimizes `(1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ p)‖ ^ 2`
over `{p | C *ᵥ p = d}`. -/
theorem isLeast_half_norm_sq_weightedMinNormSolPinv {m : Type*} [Fintype m] [DecidableEq n]
    {B : Matrix m n ℝ} (hB : Function.Injective B.mulVec) (C : Matrix k n ℝ) {d : k → ℝ}
    (hd : ∃ x : n → ℝ, C *ᵥ x = d) :
    let pStar := weightedMinNormSolPinv (Bᵀ * B)⁻¹ C d
    IsLeast ((fun p ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ p)‖ ^ 2) '' {p | C *ᵥ p = d})
      ((1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ pStar)‖ ^ 2) := by
  intro pStar
  have hpos : (Bᵀ * B).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self B hB
  have hW : ((Bᵀ * B)⁻¹).PosDef := hpos.inv
  have hleast := isLeast_weightedNormSq_weightedMinNormSolPinv hW C hd
  refine ⟨⟨pStar, mulVec_weightedMinNormSolPinv hW hd, rfl⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  rw [half_norm_sq_toLp_mulVec_eq B hB p, half_norm_sq_toLp_mulVec_eq B hB pStar]
  exact mul_le_mul_of_nonneg_left (hleast.2 ⟨p, hp, rfl⟩) (by positivity)

/-- **Uniqueness for the least-squares energy specialization.** Among feasible `p` (`C *ᵥ p = d`),
`(1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ p)‖ ^ 2 = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ p*)‖ ^ 2`
holds if and only if `p = p*`. -/
theorem eq_weightedMinNormSolPinv_iff_half_norm_sq_eq {m : Type*} [Fintype m] [DecidableEq n]
    {B : Matrix m n ℝ} (hB : Function.Injective B.mulVec) {C : Matrix k n ℝ} {d : k → ℝ}
    (hd : ∃ x : n → ℝ, C *ᵥ x = d) {p : n → ℝ} (hp : C *ᵥ p = d) :
    let pStar := weightedMinNormSolPinv (Bᵀ * B)⁻¹ C d
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ p)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (B *ᵥ pStar)‖ ^ 2 ↔ p = pStar := by
  intro pStar
  have hpos : (Bᵀ * B).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self B hB
  have hW : ((Bᵀ * B)⁻¹).PosDef := hpos.inv
  rw [half_norm_sq_toLp_mulVec_eq B hB p, half_norm_sq_toLp_mulVec_eq B hB pStar]
  have hmul :
      (1 / 2 : ℝ) * (p ⬝ᵥ (((Bᵀ * B)⁻¹)⁻¹ *ᵥ p)) =
        (1 / 2 : ℝ) * (pStar ⬝ᵥ (((Bᵀ * B)⁻¹)⁻¹ *ᵥ pStar)) ↔
        p ⬝ᵥ (((Bᵀ * B)⁻¹)⁻¹ *ᵥ p) = pStar ⬝ᵥ (((Bᵀ * B)⁻¹)⁻¹ *ᵥ pStar) :=
    mul_right_inj' (by norm_num)
  exact hmul.trans (eq_weightedMinNormSolPinv_iff_weightedNormSq_eq hW hd hp)

end ConstraintAndOptimality

/-! ### 3. KKT Saddle-Point Equivalence -/

section KKTSaddlePoint

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

/-- For real SPD `W` and `C` with `IsUnit (C * W * Cᵀ)`, the `2 × 2` block KKT saddle-point matrix
`fromBlocks W⁻¹ Cᵀ C 0` is invertible. -/
theorem isUnit_kktMatrix {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix k n ℝ}
    (hCW : IsUnit (C * W * Cᵀ)) :
    IsUnit (fromBlocks W⁻¹ Cᵀ C (0 : Matrix k k ℝ)) := by
  have hWinv_unit : IsUnit W⁻¹ := isUnit_nonsing_inv_iff.mpr hW.isUnit
  let : Invertible W⁻¹ := hWinv_unit.invertible
  rw [isUnit_fromBlocks_iff_of_invertible₁₁]
  have hdetW : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hinv_inv : ⅟W⁻¹ = W := by
    rw [invOf_eq_nonsing_inv]
    exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hdetW)
  rw [hinv_inv, zero_sub]
  exact hCW.neg

/-- **Closed-form KKT saddle-point equivalence.** For real SPD `W` and `C` with
`IsUnit (C * W * Cᵀ)`, `(p, lam)` solves `fromBlocks W⁻¹ Cᵀ C 0 *ᵥ Sum.elim p lam = Sum.elim g d`
if and only if
`p = weightedMinNormSol W C d + W *ᵥ g - (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ (C *ᵥ (W *ᵥ g))` and
`lam = (C * W * Cᵀ)⁻¹ *ᵥ (C *ᵥ (W *ᵥ g) - d)`. -/
theorem kkt_mulVec_iff {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix k n ℝ}
    (hCW : IsUnit (C * W * Cᵀ)) (g : n → ℝ) (d : k → ℝ) (p : n → ℝ) (lam : k → ℝ) :
    fromBlocks W⁻¹ Cᵀ C (0 : Matrix k k ℝ) *ᵥ Sum.elim p lam = Sum.elim g d ↔
      p = weightedMinNormSol W C d + W *ᵥ g -
          (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ (C *ᵥ (W *ᵥ g)) ∧
        lam = (C * W * Cᵀ)⁻¹ *ᵥ (C *ᵥ (W *ᵥ g) - d) := by
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hCW_det : IsUnit (C * W * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hCW
  have hblock :
      fromBlocks W⁻¹ Cᵀ C (0 : Matrix k k ℝ) *ᵥ Sum.elim p lam = Sum.elim g d ↔
        W⁻¹ *ᵥ p + Cᵀ *ᵥ lam = g ∧ C *ᵥ p = d := by
    rw [fromBlocks_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero]
    exact ⟨fun h ↦ ⟨congrArg (fun f ↦ f ∘ Sum.inl) h, congrArg (fun f ↦ f ∘ Sum.inr) h⟩,
      fun ⟨h₁, h₂⟩ ↦ by ext (i | j) <;> simp [h₁, h₂]⟩
  have hfirst : W⁻¹ *ᵥ p + Cᵀ *ᵥ lam = g ↔ p = W *ᵥ g - (W * Cᵀ) *ᵥ lam := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congrArg (W *ᵥ ·) h
      rw [mulVec_add, mulVec_mulVec, mul_nonsing_inv _ hW_det, one_mulVec,
        mulVec_mulVec] at hmul
      exact eq_sub_of_add_eq hmul
    · rw [h, mulVec_sub, mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hW_det, one_mulVec,
        ← Matrix.mul_assoc, nonsing_inv_mul _ hW_det, Matrix.one_mul, sub_add_cancel]
  have hsecond (hp : p = W *ᵥ g - (W * Cᵀ) *ᵥ lam) :
      C *ᵥ p = d ↔ lam = (C * W * Cᵀ)⁻¹ *ᵥ (C *ᵥ (W *ᵥ g) - d) := by
    rw [hp, mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc C W Cᵀ,
      sub_eq_iff_eq_add, add_comm d, eq_comm, ← eq_sub_iff_add_eq]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hmul := congrArg ((C * W * Cᵀ)⁻¹ *ᵥ ·) h
      rw [mulVec_mulVec, nonsing_inv_mul _ hCW_det, one_mulVec] at hmul
      exact hmul
    · rw [h, mulVec_mulVec, mul_nonsing_inv _ hCW_det, one_mulVec]
  rw [hblock, hfirst]
  refine ⟨fun ⟨hp, hc⟩ ↦ ?_, fun ⟨hp, hlam⟩ ↦ ?_⟩
  · have hlam : lam = (C * W * Cᵀ)⁻¹ *ᵥ (C *ᵥ (W *ᵥ g) - d) := (hsecond hp).mp hc
    refine ⟨?_, hlam⟩
    rw [hp, hlam, weightedMinNormSol_def]
    simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
    abel
  · have hp' : p = W *ᵥ g - (W * Cᵀ) *ᵥ lam := by
      rw [hp, hlam, weightedMinNormSol_def]
      simp only [mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
      abel
    exact ⟨hp', (hsecond hp').mpr hlam⟩

/-- For real SPD `W` and `C` with `IsUnit (C * W * Cᵀ)`, the KKT system
`fromBlocks W⁻¹ Cᵀ C 0 *ᵥ z = Sum.elim g d` admits a unique solution `z : n ⊕ k → ℝ`. -/
theorem existsUnique_kkt_mulVec {W : Matrix n n ℝ} (hW : W.PosDef) {C : Matrix k n ℝ}
    (hCW : IsUnit (C * W * Cᵀ)) (g : n → ℝ) (d : k → ℝ) :
    ∃! z : n ⊕ k → ℝ, fromBlocks W⁻¹ Cᵀ C (0 : Matrix k k ℝ) *ᵥ z = Sum.elim g d := by
  let p₀ := weightedMinNormSol W C d + W *ᵥ g -
    (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ (C *ᵥ (W *ᵥ g))
  let lam₀ := (C * W * Cᵀ)⁻¹ *ᵥ (C *ᵥ (W *ᵥ g) - d)
  refine ⟨Sum.elim p₀ lam₀, (kkt_mulVec_iff hW hCW g d p₀ lam₀).mpr ⟨rfl, rfl⟩, fun z hz ↦ ?_⟩
  have hsum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := Sum.elim_comp_inl_inr z
  rw [← hsum] at hz
  obtain ⟨hp, hlam⟩ := (kkt_mulVec_iff hW hCW g d (z ∘ Sum.inl) (z ∘ Sum.inr)).mp hz
  rw [← hsum, hp, hlam]

/-- **KKT range characterization.** Under `hW : W.PosDef` and `hCW : IsUnit (C * W * Cᵀ)`, the
primal component `p` of a solution `(p, lam)` to `fromBlocks W⁻¹ Cᵀ C 0 *ᵥ Sum.elim p lam =
Sum.elim g d` equals `weightedMinNormSol W C d` if and only if `g ∈ range Cᵀ`, i.e.,
`∃ c : k → ℝ, Cᵀ *ᵥ c = g`. -/
theorem kkt_primal_eq_weightedMinNormSol_iff {W : Matrix n n ℝ} (hW : W.PosDef)
    {C : Matrix k n ℝ} (hCW : IsUnit (C * W * Cᵀ)) {g : n → ℝ} {d : k → ℝ}
    {p : n → ℝ} {lam : k → ℝ}
    (hkkt : fromBlocks W⁻¹ Cᵀ C (0 : Matrix k k ℝ) *ᵥ Sum.elim p lam = Sum.elim g d) :
    p = weightedMinNormSol W C d ↔ ∃ c : k → ℝ, Cᵀ *ᵥ c = g := by
  obtain ⟨hp, _⟩ := (kkt_mulVec_iff hW hCW g d p lam).mp hkkt
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det _).mp hW.isUnit
  have hCW_det : IsUnit (C * W * Cᵀ).det := (isUnit_iff_isUnit_det _).mp hCW
  rw [hp, add_sub_assoc, add_eq_left, sub_eq_zero]
  refine ⟨fun h ↦ ⟨(C * W * Cᵀ)⁻¹ *ᵥ (C *ᵥ (W *ᵥ g)), ?_⟩, ?_⟩
  · have hmul := congrArg (W⁻¹ *ᵥ ·) h
    rw [mulVec_mulVec, nonsing_inv_mul _ hW_det, one_mulVec, mulVec_mulVec,
      show W⁻¹ * (W * Cᵀ * (C * W * Cᵀ)⁻¹) = (W⁻¹ * W) * Cᵀ * (C * W * Cᵀ)⁻¹ by
        simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ hW_det, Matrix.one_mul, ← mulVec_mulVec] at hmul
    exact hmul.symm
  · rintro ⟨c, rfl⟩
    calc W *ᵥ (Cᵀ *ᵥ c)
        = (W * Cᵀ) *ᵥ c := by rw [mulVec_mulVec]
      _ = (W * Cᵀ * ((C * W * Cᵀ)⁻¹ * (C * W * Cᵀ))) *ᵥ c := by
            rw [nonsing_inv_mul _ hCW_det, Matrix.mul_one]
      _ = (W * Cᵀ * (C * W * Cᵀ)⁻¹) *ᵥ (C *ᵥ (W *ᵥ (Cᵀ *ᵥ c))) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- When `g = 0`, the unique KKT primal solution equals `weightedMinNormSol W C d`. -/
theorem kkt_primal_eq_weightedMinNormSol_of_zero {W : Matrix n n ℝ} (hW : W.PosDef)
    {C : Matrix k n ℝ} (hCW : IsUnit (C * W * Cᵀ)) {d : k → ℝ} {p : n → ℝ} {lam : k → ℝ}
    (hkkt : fromBlocks W⁻¹ Cᵀ C (0 : Matrix k k ℝ) *ᵥ Sum.elim p lam =
      Sum.elim (0 : n → ℝ) d) :
    p = weightedMinNormSol W C d :=
  (kkt_primal_eq_weightedMinNormSol_iff hW hCW hkkt).mpr ⟨0, mulVec_zero _⟩

end KKTSaddlePoint

/-! ### 4. Concrete `Fin 2` Witnesses -/

section Witnesses

private lemma finTwoDiag_posDef :
    (diagonal ![(1 : ℝ), 2]).PosDef :=
  posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma finTwoDiag_inv :
    (diagonal ![(1 : ℝ), 2])⁻¹ = diagonal ![1, (1 / 2 : ℝ)] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma finTwoRow_mul_diag_isUnit :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    IsUnit (C * W * Cᵀ) := by
  intro W C
  have h1 : C * W * Cᵀ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [W, C, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
  rw [h1]
  exact isUnit_one

/-- Concrete `Fin 2` KKT match witness with nonzero `g ∈ range Cᵀ`: for
`W = diagonal ![1, 2]`, `C = ![![1, 0]]`, `d = ![1]`, and `g = ![2, 0] = Cᵀ *ᵥ ![2]`, the unique
KKT primal solution equals `weightedMinNormSol W C d = ![1, 0]`. -/
theorem kkt_primal_eq_weightedMinNormSol_fin_two_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let d : Fin 1 → ℝ := ![1]
    let g : Fin 2 → ℝ := ![2, 0]
    let p : Fin 2 → ℝ := ![1, 0]
    let lam : Fin 1 → ℝ := ![1]
    W.PosDef ∧ IsUnit (C * W * Cᵀ) ∧ g ≠ 0 ∧ (∃ c : Fin 1 → ℝ, Cᵀ *ᵥ c = g) ∧
      fromBlocks W⁻¹ Cᵀ C (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Sum.elim p lam = Sum.elim g d ∧
      p = weightedMinNormSol W C d := by
  intro W C d g p lam
  have hW : W.PosDef := finTwoDiag_posDef
  have hCW : IsUnit (C * W * Cᵀ) := finTwoRow_mul_diag_isUnit
  have hg_ne : g ≠ 0 := fun h ↦ by simpa [g] using congrFun h 0
  have hg_range : ∃ c : Fin 1 → ℝ, Cᵀ *ᵥ c = g := by
    refine ⟨![2], ?_⟩
    ext i
    fin_cases i <;> simp [C, g, mulVec, dotProduct]
  have hkkt : fromBlocks W⁻¹ Cᵀ C (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Sum.elim p lam =
      Sum.elim g d := by
    rw [fromBlocks_mulVec, finTwoDiag_inv]
    ext (i | j)
    · fin_cases i
      · simp [C, p, lam, g, mulVec, dotProduct, Fin.sum_univ_two]
        norm_num
      · simp [C, p, lam, g, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j
      simp [C, p, d]
  exact ⟨hW, hCW, hg_ne, hg_range, hkkt,
    (kkt_primal_eq_weightedMinNormSol_iff hW hCW hkkt).mpr hg_range⟩

/-- Concrete `Fin 2` KKT separation witness with `g ∉ range Cᵀ`: for `W = diagonal ![1, 2]`,
`C = ![![1, 0]]`, `d = ![1]`, and `g = ![0, 1]`, the unique KKT primal solution `p = ![1, 2]`
differs strictly from `weightedMinNormSol W C d = ![1, 0]`. -/
theorem kkt_primal_ne_weightedMinNormSol_fin_two_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let d : Fin 1 → ℝ := ![1]
    let g : Fin 2 → ℝ := ![0, 1]
    let p : Fin 2 → ℝ := ![1, 2]
    let lam : Fin 1 → ℝ := ![-1]
    W.PosDef ∧ IsUnit (C * W * Cᵀ) ∧ ¬ (∃ c : Fin 1 → ℝ, Cᵀ *ᵥ c = g) ∧
      fromBlocks W⁻¹ Cᵀ C (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Sum.elim p lam = Sum.elim g d ∧
      p ≠ weightedMinNormSol W C d := by
  intro W C d g p lam
  have hW : W.PosDef := finTwoDiag_posDef
  have hCW : IsUnit (C * W * Cᵀ) := finTwoRow_mul_diag_isUnit
  have hg_not : ¬ (∃ c : Fin 1 → ℝ, Cᵀ *ᵥ c = g) := by
    rintro ⟨c, hc⟩
    have h1 := congrFun hc 1
    simp [C, g, mulVec, dotProduct] at h1
  have hkkt : fromBlocks W⁻¹ Cᵀ C (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ Sum.elim p lam =
      Sum.elim g d := by
    rw [fromBlocks_mulVec, finTwoDiag_inv]
    ext (i | j)
    · fin_cases i
      · simp [C, p, lam, g, mulVec, dotProduct, Fin.sum_univ_two]
      · simp [C, p, lam, g, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j
      simp [C, p, d]
  exact ⟨hW, hCW, hg_not, hkkt,
    fun h ↦ hg_not ((kkt_primal_eq_weightedMinNormSol_iff hW hCW hkkt).mp h)⟩

/-- Concrete rank-deficient `Fin 2` witness for `weightedMinNormSolPinv`: for
`W = diagonal ![1, 2]`, `C = ![![1, 0], ![0, 0]]`, and `d = ![1, 0]`, `C * W * Cᵀ` is not a unit,
yet `weightedMinNormSolPinv W C d` satisfies `C *ᵥ p = d` and minimizes `p ⬝ᵥ (W⁻¹ *ᵥ p)`. -/
theorem weightedMinNormSolPinv_rank_deficient_fin_two_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let d : Fin 2 → ℝ := ![1, 0]
    let pStar := weightedMinNormSolPinv W C d
    W.PosDef ∧ ¬ IsUnit (C * W * Cᵀ) ∧ (∃ x : Fin 2 → ℝ, C *ᵥ x = d) ∧
      C *ᵥ pStar = d ∧
      IsLeast ((fun p ↦ p ⬝ᵥ (W⁻¹ *ᵥ p)) '' {p | C *ᵥ p = d}) (pStar ⬝ᵥ (W⁻¹ *ᵥ pStar)) := by
  intro W C d pStar
  have hW : W.PosDef := finTwoDiag_posDef
  have hCW_not : ¬ IsUnit (C * W * Cᵀ) := by
    intro h
    have hdet := (isUnit_iff_isUnit_det _).mp h
    have hzero : (C * W * Cᵀ).det = 0 := by
      have hM : C * W * Cᵀ = Matrix.of ![![1, 0], ![0, 0]] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [W, C, Matrix.mul_apply, Matrix.vecMul_diagonal, Fin.sum_univ_two]
      rw [hM, det_fin_two]
      norm_num
    exact hdet.ne_zero hzero
  have hd : ∃ x : Fin 2 → ℝ, C *ᵥ x = d := by
    refine ⟨![1, 0], ?_⟩
    ext i
    fin_cases i <;> simp [C, d, mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨hW, hCW_not, hd, mulVec_weightedMinNormSolPinv hW hd,
    isLeast_weightedNormSq_weightedMinNormSolPinv hW C hd⟩

end Witnesses

end Matrix
