module

public import PaperLib.LinearAlgebra.Matrix.PseudoinverseProj
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Complementary Moore–Penrose Projectors, Loewner Bounds, and Measurability

Complementary orthogonal projection calculus for `1 - A.pinvProjLeft = 1 - A * A.pinv`, Loewner
order monotonicity and block bounds, left-unitary invariance, full-row-rank Gram pseudoinverse
identities, and Borel measurability of `Matrix.pinv`, `Matrix.pinvProjLeft`, and
`1 - Matrix.pinvProjLeft`:

1. **Complementary projector algebra**: Hermitian/symmetric structure, idempotence, mutual
   orthogonality `A.pinvProjLeft * (1 - A.pinvProjLeft) = 0`, and column/adjoint annihilation
   `(1 - A.pinvProjLeft) * A = 0` over any star-ordered field.
2. **Positive semidefiniteness and Loewner monotonicity (`[RCLike 𝕜]`)**:
   `A.pinvProjLeft.PosSemidef`, `(1 - A.pinvProjLeft).PosSemidef`, unit bounds `≤ 1`, right-factor
   Loewner monotonicity `(A * B).pinvProjLeft ≤ A.pinvProjLeft` and reverse monotonicity for
   `1 - A.pinvProjLeft`, and collapse under invertible or injective-`vecMul` right factors.
3. **Gram PD formulas, unitary left-action invariance, and `fromRows 1 F` block bounds**:
   explicit pseudoinverse and projector identities when `(A * Aᴴ).PosDef`, left-unitary invariance
   `(U * B).pinv = B.pinv * Uᴴ` and `1 - (U * B).pinvProjLeft = U * (1 - B.pinvProjLeft) * Uᴴ`,
   Frobenius invariance `‖U * B * Vᴴ‖ = ‖B‖`, closed-form formulas for
   `(fromRows 1 F).pinvProjLeft`, and the Loewner block bound
   `1 - (fromRows 1 F).pinvProjLeft ≤ fromBlocks (Fᴴ * F) (-Fᴴ) (-F) 1`.
4. **Borel measurability over `ℝ`**: measurability of `Matrix.pinv`, `Matrix.pinvProjLeft`, and
   `A ↦ 1 - A.pinvProjLeft` proved via the pointwise Tikhonov regularization limit
   `Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero`.
5. **Non-vacuity and strict separation witness (`Fin 2`)**: concrete witness verifying nontrivial
   complementary projectors and strict inequality in `one_sub_pinvProjLeft_fromRows_one_le`.

## Main declarations

* `Matrix.isHermitian_one_sub_pinvProjLeft`, `Matrix.isSymm_one_sub_pinvProjLeft`,
  `Matrix.conjTranspose_one_sub_pinvProjLeft`, `Matrix.transpose_one_sub_pinvProjLeft`,
  `Matrix.one_sub_pinvProjLeft_mul_self`, `Matrix.pinvProjLeft_mul_one_sub`,
  `Matrix.one_sub_pinvProjLeft_mul_pinvProjLeft`, `Matrix.one_sub_pinvProjLeft_mul`,
  `Matrix.conjTranspose_mul_one_sub_pinvProjLeft`, `Matrix.transpose_mul_one_sub_pinvProjLeft`.
* `Matrix.posSemidef_pinvProjLeft`, `Matrix.posSemidef_one_sub_pinvProjLeft`,
  `Matrix.pinvProjLeft_le_one`, `Matrix.one_sub_pinvProjLeft_le_one`, `Matrix.pinvProjLeft_mul_le`,
  `Matrix.one_sub_pinvProjLeft_le_mul`, `Matrix.pinvProjLeft_eq_of_isUnit_right`,
  `Matrix.pinvProjLeft_mul_eq_of_vecMul_injective`.
* `Matrix.pinv_eq_of_posDef_mul_conjTranspose`, `Matrix.pinv_unitary_mul_left`,
  `Matrix.pinvProjLeft_unitary_mul_left`, `Matrix.one_sub_pinvProjLeft_unitary_mul_left`,
  `Matrix.frobenius_norm_unitary_mul_left_right`, `Matrix.pinvProjLeft_fromRows_one`,
  `Matrix.one_sub_pinvProjLeft_fromRows_one`, `Matrix.one_sub_pinvProjLeft_fromRows_one_le`.
* `Matrix.measurable_pinv_real`, `Matrix.measurable_pinvProjLeft`,
  `Matrix.measurable_one_sub_pinvProjLeft`.
* `Matrix.exists_pinvProjComplement_witness_fin_two`.

## References

* Andreas Bock, Martin S. Andersen, *Preconditioner Design via the Bregman Divergence*,
  arXiv:2304.12162 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter
open scoped ComplexOrder MatrixOrder Topology

namespace Matrix

/-! ### 1. Algebraic API for `1 - A.pinvProjLeft` -/

section AlgebraicComplement

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- `1 - A.pinvProjLeft` is Hermitian. -/
theorem isHermitian_one_sub_pinvProjLeft [DecidableEq m] (A : Matrix m n R) :
    (1 - A.pinvProjLeft).IsHermitian :=
  isHermitian_one.sub (isHermitian_pinvProjLeft A)

/-- Over a trivial-star star-ordered field, `1 - A.pinvProjLeft` is symmetric. -/
theorem isSymm_one_sub_pinvProjLeft [DecidableEq m] [TrivialStar R] (A : Matrix m n R) :
    (1 - A.pinvProjLeft).IsSymm :=
  (isHermitian_one_sub_pinvProjLeft A).isSymm

/-- Conjugate transpose of `1 - A.pinvProjLeft`. -/
theorem conjTranspose_one_sub_pinvProjLeft [DecidableEq m] (A : Matrix m n R) :
    (1 - A.pinvProjLeft)ᴴ = 1 - A.pinvProjLeft :=
  (isHermitian_one_sub_pinvProjLeft A).eq

/-- Over a trivial-star star-ordered field, transpose of `1 - A.pinvProjLeft`. -/
theorem transpose_one_sub_pinvProjLeft [DecidableEq m] [TrivialStar R] (A : Matrix m n R) :
    (1 - A.pinvProjLeft)ᵀ = 1 - A.pinvProjLeft :=
  (isSymm_one_sub_pinvProjLeft A).eq

/-- Idempotence of the complementary projector `(1 - A.pinvProjLeft) * (1 - A.pinvProjLeft) =
1 - A.pinvProjLeft`. -/
theorem one_sub_pinvProjLeft_mul_self [DecidableEq m] (A : Matrix m n R) :
    (1 - A.pinvProjLeft) * (1 - A.pinvProjLeft) = 1 - A.pinvProjLeft := by
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, pinvProjLeft_mul_self, sub_self, sub_zero]

/-- Orthogonality `A.pinvProjLeft * (1 - A.pinvProjLeft) = 0`. -/
theorem pinvProjLeft_mul_one_sub [DecidableEq m] (A : Matrix m n R) :
    A.pinvProjLeft * (1 - A.pinvProjLeft) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, pinvProjLeft_mul_self, sub_self]

/-- Orthogonality `(1 - A.pinvProjLeft) * A.pinvProjLeft = 0`. -/
theorem one_sub_pinvProjLeft_mul_pinvProjLeft [DecidableEq m] (A : Matrix m n R) :
    (1 - A.pinvProjLeft) * A.pinvProjLeft = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, pinvProjLeft_mul_self, sub_self]

/-- Complementary projector annihilates columns of `A`: `(1 - A.pinvProjLeft) * A = 0`. -/
theorem one_sub_pinvProjLeft_mul [DecidableEq m] (A : Matrix m n R) :
    (1 - A.pinvProjLeft) * A = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, pinvProjLeft_mul, sub_self]

/-- Conjugate-transpose annihilation: `Aᴴ * (1 - A.pinvProjLeft) = 0`. -/
theorem conjTranspose_mul_one_sub_pinvProjLeft [DecidableEq m] (A : Matrix m n R) :
    Aᴴ * (1 - A.pinvProjLeft) = 0 := by
  have h := congrArg conjTranspose (one_sub_pinvProjLeft_mul A)
  simpa only [conjTranspose_mul, conjTranspose_one_sub_pinvProjLeft, conjTranspose_zero] using h

/-- Real transpose annihilation: `Aᵀ * (1 - A.pinvProjLeft) = 0`. -/
theorem transpose_mul_one_sub_pinvProjLeft [DecidableEq m] [TrivialStar R] (A : Matrix m n R) :
    Aᵀ * (1 - A.pinvProjLeft) = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_one_sub_pinvProjLeft A

end AlgebraicComplement

/-! ### 2. Positive Semidefiniteness and Loewner Monotonicity (`[RCLike 𝕜]`) -/

section LoewnerComplement

variable {𝕜 m n k : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- `A.pinvProjLeft` is positive semidefinite over `[RCLike 𝕜]`. -/
theorem posSemidef_pinvProjLeft (A : Matrix m n 𝕜) : A.pinvProjLeft.PosSemidef := by
  have h : A.pinvProjLeft = A.pinvProjLeftᴴ * A.pinvProjLeft := by
    rw [conjTranspose_pinvProjLeft, pinvProjLeft_mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self A.pinvProjLeft

/-- `1 - A.pinvProjLeft` is positive semidefinite over `[RCLike 𝕜]`. -/
theorem posSemidef_one_sub_pinvProjLeft [DecidableEq m] (A : Matrix m n 𝕜) :
    (1 - A.pinvProjLeft).PosSemidef := by
  have h : 1 - A.pinvProjLeft = (1 - A.pinvProjLeft)ᴴ * (1 - A.pinvProjLeft) := by
    rw [conjTranspose_one_sub_pinvProjLeft, one_sub_pinvProjLeft_mul_self]
  rw [h]
  exact posSemidef_conjTranspose_mul_self (1 - A.pinvProjLeft)

/-- Loewner upper bound `A.pinvProjLeft ≤ 1`. -/
theorem pinvProjLeft_le_one [DecidableEq m] (A : Matrix m n 𝕜) : A.pinvProjLeft ≤ 1 := by
  rw [Matrix.le_iff]
  exact posSemidef_one_sub_pinvProjLeft A

/-- Loewner upper bound `1 - A.pinvProjLeft ≤ 1`. -/
theorem one_sub_pinvProjLeft_le_one [DecidableEq m] (A : Matrix m n 𝕜) :
    1 - A.pinvProjLeft ≤ 1 := by
  rw [Matrix.le_iff, sub_sub_cancel]
  exact posSemidef_pinvProjLeft A

/-- Loewner monotonicity under right multiplication: `(A * B).pinvProjLeft ≤ A.pinvProjLeft`. -/
theorem pinvProjLeft_mul_le [Fintype k] (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    (A * B).pinvProjLeft ≤ A.pinvProjLeft := by
  have hPA : A.pinvProjLeft * (A * B).pinvProjLeft = (A * B).pinvProjLeft := by
    rw [pinvProjLeft_def (A * B), ← Matrix.mul_assoc, ← Matrix.mul_assoc, pinvProjLeft_mul]
  have hAP : (A * B).pinvProjLeft * A.pinvProjLeft = (A * B).pinvProjLeft := by
    simpa only [conjTranspose_mul, conjTranspose_pinvProjLeft] using congrArg conjTranspose hPA
  set D := A.pinvProjLeft - (A * B).pinvProjLeft
  have hdiff : D = Dᴴ * D := by
    dsimp [D]
    rw [conjTranspose_sub, conjTranspose_pinvProjLeft, conjTranspose_pinvProjLeft, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, pinvProjLeft_mul_self, pinvProjLeft_mul_self, hPA, hAP]
    abel
  rw [Matrix.le_iff]
  change D.PosSemidef
  rw [hdiff]
  exact posSemidef_conjTranspose_mul_self D

/-- Antitonicity of complementary range projectors under right multiplication:
`1 - A.pinvProjLeft ≤ 1 - (A * B).pinvProjLeft`. -/
theorem one_sub_pinvProjLeft_le_mul [DecidableEq m] [Fintype k]
    (A : Matrix m n 𝕜) (B : Matrix n k 𝕜) :
    1 - A.pinvProjLeft ≤ 1 - (A * B).pinvProjLeft :=
  sub_le_sub_left (pinvProjLeft_mul_le A B) 1

/-- Right-multiplication by an invertible square matrix preserves `A.pinvProjLeft`. -/
theorem pinvProjLeft_eq_of_isUnit_right [DecidableEq n] (A : Matrix m n 𝕜) {U : Matrix n n 𝕜}
    (hU : IsUnit U) : (A * U).pinvProjLeft = A.pinvProjLeft := by
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  refine le_antisymm (pinvProjLeft_mul_le A U) ?_
  have h := pinvProjLeft_mul_le (A * U) U⁻¹
  rwa [Matrix.mul_assoc, mul_nonsing_inv U hU_det, Matrix.mul_one] at h

/-- When `B.vecMul` is injective (full row rank), right-multiplying by `B` preserves
`A.pinvProjLeft`. -/
theorem pinvProjLeft_mul_eq_of_vecMul_injective [Fintype k] (A : Matrix m n 𝕜)
    {B : Matrix n k 𝕜} (hB : Function.Injective B.vecMul) :
    (A * B).pinvProjLeft = A.pinvProjLeft := by
  classical
  refine le_antisymm (pinvProjLeft_mul_le A B) ?_
  have hBB : B * B.pinv = 1 := by
    rw [pinv_eq_of_vecMul_injective hB]
    have hu : IsUnit (B * Bᴴ).det :=
      (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mpr hB)
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu]
  have h := pinvProjLeft_mul_le (A * B) B.pinv
  rwa [Matrix.mul_assoc, hBB, Matrix.mul_one] at h

end LoewnerComplement

/-! ### 3. Gram PD Formulas, Unitary Left Actions, and `fromRows 1 F` Bounds -/

section GramUnitaryAndFromRows

variable {𝕜 m m' n n' : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- If `A * Aᴴ` is positive definite, then `A.vecMul` is injective, `A.pinv = Aᴴ * (A * Aᴴ)⁻¹`,
`A.pinvProjLeft = 1`, and `A.pinvᴴ * A.pinv = (A * Aᴴ)⁻¹`. -/
theorem pinv_eq_of_posDef_mul_conjTranspose [DecidableEq m] {A : Matrix m n 𝕜}
    (hA : (A * Aᴴ).PosDef) :
    Function.Injective A.vecMul ∧
      A.pinv = Aᴴ * (A * Aᴴ)⁻¹ ∧
      A.pinvProjLeft = 1 ∧
      A.pinvᴴ * A.pinv = (A * Aᴴ)⁻¹ := by
  have hinj : Function.Injective A.vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mp hA.isUnit
  have hpinv : A.pinv = Aᴴ * (A * Aᴴ)⁻¹ := pinv_eq_of_vecMul_injective hinj
  have hunit : IsUnit (A * Aᴴ).det := (isUnit_iff_isUnit_det _).mp hA.isUnit
  have hleft : A.pinvProjLeft = 1 := by
    rw [pinvProjLeft_def, hpinv, ← Matrix.mul_assoc, mul_nonsing_inv _ hunit]
  have hgram : A.pinvᴴ * A.pinv = (A * Aᴴ)⁻¹ := by
    have hherm : ((A * Aᴴ)⁻¹)ᴴ = (A * Aᴴ)⁻¹ := hA.inv.isHermitian.eq
    rw [hpinv, conjTranspose_mul, conjTranspose_conjTranspose, hherm, Matrix.mul_assoc,
      ← Matrix.mul_assoc A, mul_nonsing_inv _ hunit, Matrix.mul_one]
  exact ⟨hinj, hpinv, hleft, hgram⟩

/-- Left multiplication by an isometric/unitary square factor `U` (`Uᴴ * U = 1`) transforms
`Matrix.pinv` via `(U * B).pinv = B.pinv * Uᴴ`. -/
theorem pinv_unitary_mul_left [Fintype m'] [DecidableEq m'] {U : Matrix m m' 𝕜}
    (hUhU : Uᴴ * U = 1) (B : Matrix m' n 𝕜) :
    (U * B).pinv = B.pinv * Uᴴ := by
  refine (IsMoorePenroseInverse.eq_pinv ⟨?_, ?_, ?_, ?_⟩).symm
  · calc (U * B) * (B.pinv * Uᴴ) * (U * B)
        = U * (B * B.pinv) * (Uᴴ * U) * B := by simp only [Matrix.mul_assoc]
      _ = U * B := by rw [hUhU, Matrix.mul_one, Matrix.mul_assoc, mul_pinv_mul_self]
  · calc (B.pinv * Uᴴ) * (U * B) * (B.pinv * Uᴴ)
        = B.pinv * (Uᴴ * U) * (B * B.pinv) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = B.pinv * Uᴴ := by
          rw [hUhU, Matrix.mul_one, ← Matrix.mul_assoc B.pinv B B.pinv, pinv_mul_self_mul_pinv]
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose]
    have hbp : (B * B.pinv)ᴴ = B * B.pinv := (isHermitian_mul_pinv B).eq
    calc U * B.pinvᴴ * (Bᴴ * Uᴴ)
        = U * (B.pinvᴴ * Bᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (U * B) * (B.pinv * Uᴴ) := by
          rw [← conjTranspose_mul, hbp]; simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUhU, Matrix.one_mul]
    exact (isHermitian_pinv_mul B).eq

/-- Left multiplication by a unitary factor `U` (`Uᴴ * U = 1`) conjugates `pinvProjLeft`:
`(U * B).pinvProjLeft = U * B.pinvProjLeft * Uᴴ`. -/
theorem pinvProjLeft_unitary_mul_left [Fintype m'] [DecidableEq m'] {U : Matrix m m' 𝕜}
    (hUhU : Uᴴ * U = 1) (B : Matrix m' n 𝕜) :
    (U * B).pinvProjLeft = U * B.pinvProjLeft * Uᴴ := by
  rw [pinvProjLeft_def, pinv_unitary_mul_left hUhU B, pinvProjLeft_def]
  simp only [Matrix.mul_assoc]

/-- Left multiplication by a unitary factor `U` (`Uᴴ * U = 1`, `U * Uᴴ = 1`) conjugates the
complementary projector: `1 - (U * B).pinvProjLeft = U * (1 - B.pinvProjLeft) * Uᴴ`. -/
theorem one_sub_pinvProjLeft_unitary_mul_left [Fintype m'] [DecidableEq m] [DecidableEq m']
    {U : Matrix m m' 𝕜} (hUhU : Uᴴ * U = 1) (hUUh : U * Uᴴ = 1) (B : Matrix m' n 𝕜) :
    1 - (U * B).pinvProjLeft = U * (1 - B.pinvProjLeft) * Uᴴ := by
  rw [pinvProjLeft_unitary_mul_left hUhU B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUUh]

open scoped Matrix.Norms.Frobenius in
/-- Left and right multiplication by isometric-column matrices preserves the Frobenius norm:
`‖U * B * Vᴴ‖ = ‖B‖` whenever `Uᴴ * U = 1` and `Vᴴ * V = 1`. -/
theorem frobenius_norm_unitary_mul_left_right [Fintype m'] [Fintype n']
    [DecidableEq m'] [DecidableEq n'] {U : Matrix m m' 𝕜} (hUhU : Uᴴ * U = 1)
    {V : Matrix n n' 𝕜} (hVhV : Vᴴ * V = 1) (B : Matrix m' n' 𝕜) :
    ‖U * B * Vᴴ‖ = ‖B‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hL : ((‖U * B * Vᴴ‖ ^ 2 : ℝ) : 𝕜) = ((U * B * Vᴴ)ᴴ * (U * B * Vᴴ)).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    simp [RCLike.ofReal_pow]
  have hR : ((‖B‖ ^ 2 : ℝ) : 𝕜) = (Bᴴ * B).trace := by
    rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    simp [RCLike.ofReal_pow]
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [hL, hR, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (V * (Bᴴ * Uᴴ) * (U * B * Vᴴ)).trace
      = (V * (Bᴴ * (Uᴴ * U) * B) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = ((Vᴴ * V) * (Bᴴ * B)).trace := by
        rw [hUhU, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc]
    _ = (Bᴴ * B).trace := by rw [hVhV, Matrix.one_mul]

/-- Closed-form formula for the left Moore–Penrose projector of the stacked matrix
`Z = fromRows 1 F`: `Z.pinvProjLeft = Z * (1 + Fᴴ * F)⁻¹ * Zᴴ`. -/
theorem pinvProjLeft_fromRows_one [DecidableEq n] (F : Matrix m n 𝕜) :
    (fromRows (1 : Matrix n n 𝕜) F).pinvProjLeft =
      fromRows (1 : Matrix n n 𝕜) F * (1 + Fᴴ * F)⁻¹ *
        (fromRows (1 : Matrix n n 𝕜) F)ᴴ := by
  set Z : Matrix (n ⊕ m) n 𝕜 := fromRows (1 : Matrix n n 𝕜) F
  have hZ_inj : Function.Injective Z.mulVec := fun x y hxy ↦ by
    ext i
    simpa [Z, mulVec, dotProduct, Matrix.one_apply] using congrFun hxy (Sum.inl i)
  have hgram : Zᴴ * Z = 1 + Fᴴ * F := by
    rw [show Z = fromRows (1 : Matrix n n 𝕜) F from rfl,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    simp
  rw [pinvProjLeft_def, pinv_eq_of_mulVec_injective hZ_inj, hgram, Matrix.mul_assoc]

/-- Exact complementary projector factorization for `Z = fromRows 1 F`:
`1 - Z.pinvProjLeft = W * (1 + F * Fᴴ)⁻¹ * Wᴴ` where `W = fromRows (-Fᴴ) 1`. -/
theorem one_sub_pinvProjLeft_fromRows_one [DecidableEq m] [DecidableEq n] (F : Matrix m n 𝕜) :
    1 - (fromRows (1 : Matrix n n 𝕜) F).pinvProjLeft =
      fromRows (-Fᴴ) (1 : Matrix m m 𝕜) * (1 + F * Fᴴ)⁻¹ *
        (fromRows (-Fᴴ) (1 : Matrix m m 𝕜))ᴴ := by
  set Z : Matrix (n ⊕ m) n 𝕜 := fromRows (1 : Matrix n n 𝕜) F
  set W : Matrix (n ⊕ m) m 𝕜 := fromRows (-Fᴴ) (1 : Matrix m m 𝕜)
  set G₁ : Matrix n n 𝕜 := 1 + Fᴴ * F
  set G₂ : Matrix m m 𝕜 := 1 + F * Fᴴ
  have hG₁_det : IsUnit G₁.det :=
    (isUnit_iff_isUnit_det G₁).mp
      (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self F)).isUnit
  have hG₂_det : IsUnit G₂.det :=
    (isUnit_iff_isUnit_det G₂).mp
      (PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose F)).isUnit
  set U : Matrix (n ⊕ m) (n ⊕ m) 𝕜 := fromCols Z W
  have hUhU : Uᴴ * U = fromBlocks G₁ 0 0 G₂ := by
    rw [show U = fromCols Z W from rfl, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromRows_mul_fromCols]
    simp [Z, W, G₁, G₂, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      fromCols_mul_fromRows, add_comm]
  have hU_left : (fromBlocks G₁⁻¹ 0 0 G₂⁻¹ * Uᴴ) * U = 1 := by
    rw [Matrix.mul_assoc, hUhU, fromBlocks_multiply]
    simp [nonsing_inv_mul G₁ hG₁_det, nonsing_inv_mul G₂ hG₂_det]
  have hU_right : U * (fromBlocks G₁⁻¹ 0 0 G₂⁻¹ * Uᴴ) = 1 :=
    _root_.mul_eq_one_comm.mp hU_left
  have hsum : Z * G₁⁻¹ * Zᴴ + W * G₂⁻¹ * Wᴴ = 1 := by
    have hexp : U * (fromBlocks G₁⁻¹ 0 0 G₂⁻¹ * Uᴴ) =
        Z * G₁⁻¹ * Zᴴ + W * G₂⁻¹ * Wᴴ := by
      dsimp [U]
      rw [← Matrix.mul_assoc, fromCols_mul_fromBlocks,
        conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
      simp [Matrix.mul_assoc]
    exact hexp.symm.trans hU_right
  rw [pinvProjLeft_fromRows_one]
  exact (eq_sub_of_add_eq' hsum).symm

/-- **Halko–Martinsson–Tropp block complementary projector bound**: for `Z = fromRows 1 F`,
`1 - Z.pinvProjLeft ≤ fromBlocks (Fᴴ * F) (-Fᴴ) (-F) 1`. -/
theorem one_sub_pinvProjLeft_fromRows_one_le [DecidableEq m] [DecidableEq n] (F : Matrix m n 𝕜) :
    1 - (fromRows (1 : Matrix n n 𝕜) F).pinvProjLeft ≤
      fromBlocks (Fᴴ * F) (-Fᴴ) (-F) (1 : Matrix m m 𝕜) := by
  set G₂ : Matrix m m 𝕜 := 1 + F * Fᴴ
  have hG₂ : G₂.PosDef := PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose F)
  let S : Matrix m m 𝕜 := (CFC.sqrt G₂)⁻¹
  have hsqrt_sq : CFC.sqrt G₂ * CFC.sqrt G₂ = G₂ :=
    CFC.sqrt_mul_sqrt_self G₂ hG₂.posSemidef.nonneg
  have hsqrt_unit : IsUnit (CFC.sqrt G₂).det := by
    obtain ⟨Y, hY⟩ := isUnit_iff_exists_inv.mp hG₂.isUnit
    exact (isUnit_iff_isUnit_det _).mp
      (isUnit_iff_exists_inv.mpr ⟨CFC.sqrt G₂ * Y, by rw [← Matrix.mul_assoc, hsqrt_sq, hY]⟩)
  have hS_herm : Sᴴ = S := by
    dsimp [S]
    rw [hG₂.posSemidef.inv_sqrt]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G₂⁻¹)).isHermitian.eq
  have hSS : S * S = G₂⁻¹ := by
    dsimp [S]
    rw [hG₂.posSemidef.inv_sqrt, CFC.sqrt_mul_sqrt_self _ hG₂.inv.posSemidef.nonneg]
  have hSG₂S : S * G₂ * S = 1 := by
    calc S * G₂ * S = (S * CFC.sqrt G₂) * (CFC.sqrt G₂ * S) := by
          conv_lhs => rw [← hsqrt_sq]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [nonsing_inv_mul _ hsqrt_unit, mul_nonsing_inv _ hsqrt_unit, Matrix.mul_one]
  have hinv_le : G₂⁻¹ ≤ 1 := by
    rw [Matrix.le_iff]
    have hdiff : (1 : Matrix m m 𝕜) - G₂⁻¹ = Sᴴ * (F * Fᴴ) * S := by
      rw [hS_herm, show F * Fᴴ = G₂ - 1 from by simp [G₂], Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, hSG₂S, hSS]
    rw [hdiff]
    exact (posSemidef_self_mul_conjTranspose F).conjTranspose_mul_mul_same S
  set W : Matrix (n ⊕ m) m 𝕜 := fromRows (-Fᴴ) (1 : Matrix m m 𝕜)
  have hWWh : W * Wᴴ = fromBlocks (Fᴴ * F) (-Fᴴ) (-F) (1 : Matrix m m 𝕜) := by
    dsimp [W]; rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols]; simp
  rw [one_sub_pinvProjLeft_fromRows_one, ← hWWh, Matrix.le_iff]
  have hdiff : W * Wᴴ - W * G₂⁻¹ * Wᴴ = W * (1 - G₂⁻¹) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hdiff]
  exact (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same W

end GramUnitaryAndFromRows

/-! ### 4. Borel Measurability of `Matrix.pinv` and Orthogonal Projectors -/

section Measurability

private lemma measurable_tikhonovMatrix_real {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (lam : ℝ) :
    Measurable fun A : Matrix m n ℝ ↦ A.tikhonovMatrix lam := by
  have hfun : (fun A : Matrix m n ℝ ↦ A.tikhonovMatrix lam) =
      fun A ↦ (Aᵀ * A + lam • (1 : Matrix n n ℝ))⁻¹ * Aᵀ := by
    funext A; simp [tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial]
  rw [hfun]
  have htr : Measurable (Matrix.transpose : Matrix m n ℝ → Matrix n m ℝ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hgram : Measurable fun A : Matrix m n ℝ ↦ Aᵀ * A :=
    TauCeti.measurable_matrix_mul.comp (htr.prodMk measurable_id)
  have hshift : Measurable fun A : Matrix m n ℝ ↦ Aᵀ * A + lam • (1 : Matrix n n ℝ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦
      (Matrix.measurable_apply.comp hgram).add measurable_const
  exact TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_inv.comp hshift).prodMk htr)

/-- **Borel measurability of the real Moore–Penrose pseudoinverse**:
`Matrix.pinv : Matrix m n ℝ → Matrix n m ℝ` is Borel measurable, proved as the pointwise limit of
Tikhonov regularizations `A.tikhonovMatrix (1 / (k + 1))`. -/
theorem measurable_pinv_real {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.pinv : Matrix m n ℝ → Matrix n m ℝ) := by
  classical
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  refine measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) (A : Matrix m n ℝ) ↦ A.tikhonovMatrix (1 / ((k : ℝ) + 1)) i j)
    (fun k ↦ Matrix.measurable_apply.comp (measurable_tikhonovMatrix_real (1 / ((k : ℝ) + 1))))
    (tendsto_pi_nhds.mpr fun A ↦ ?_)
  have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp
    (A.tendsto_tikhonovMatrix_nhdsWithin_zero.comp hseq)

/-- Borel measurability of the real left Moore–Penrose projector `Matrix.pinvProjLeft`. -/
theorem measurable_pinvProjLeft {m n : Type*} [Fintype m] [Fintype n] :
    Measurable (Matrix.pinvProjLeft : Matrix m n ℝ → Matrix m m ℝ) := by
  have hfun : (Matrix.pinvProjLeft : Matrix m n ℝ → Matrix m m ℝ) = fun A ↦ A * A.pinv :=
    funext pinvProjLeft_def
  rw [hfun]
  exact TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_pinv_real)

/-- Borel measurability of the real complementary projector `A ↦ 1 - A.pinvProjLeft`. -/
theorem measurable_one_sub_pinvProjLeft {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] :
    Measurable (fun A : Matrix m n ℝ ↦ 1 - A.pinvProjLeft) :=
  Measurable.of_eval_matrix _ fun _ _ ↦
    measurable_const.sub (Matrix.measurable_apply.comp measurable_pinvProjLeft)

end Measurability

/-! ### 5. Non-Vacuity and Strict Separation Witness on `Fin 2` -/

section Witnesses

/-- **Concrete `Fin 2` non-vacuity and strict separation witness**: for `A = !![1; 1]`,
`A.pinvProjLeft = !![1/2, 1/2; 1/2, 1/2]` and `1 - A.pinvProjLeft = !![1/2, -1/2; -1/2, 1/2]`
are nontrivial orthogonal complementary projectors; and for `F = ![![1]] : Matrix (Fin 1) (Fin 1)
ℝ`, the block Loewner bound `one_sub_pinvProjLeft_fromRows_one_le` holds strictly. -/
theorem exists_pinvProjComplement_witness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (F : Matrix (Fin 1) (Fin 1) ℝ),
      A.pinvProjLeft = Matrix.of ![![(1 : ℝ) / 2, 1 / 2], ![1 / 2, 1 / 2]] ∧
      1 - A.pinvProjLeft = Matrix.of ![![(1 : ℝ) / 2, -1 / 2], ![-1 / 2, 1 / 2]] ∧
      (1 - A.pinvProjLeft) * A = 0 ∧
      (1 - A.pinvProjLeft).PosSemidef ∧
      1 - A.pinvProjLeft ≤ 1 ∧
      1 - A.pinvProjLeft ≠ 0 ∧
      1 - (fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) F).pinvProjLeft <
        fromBlocks (Fᴴ * F) (-Fᴴ) (-F) (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  let F : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)]]
  have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i
    simpa [A, mulVec, dotProduct, Fin.sum_univ_one] using congrFun hxy 0
  have hgram_inv : (Aᴴ * A)⁻¹ = Matrix.of ![![(1 : ℝ) / 2]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hP : A.pinvProjLeft = Matrix.of ![![(1 : ℝ) / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    rw [pinvProjLeft_def, pinv_eq_of_mulVec_injective hA_inj, hgram_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.vecHead, Function.swap, Matrix.mul_apply]
  have hQ : 1 - A.pinvProjLeft = Matrix.of ![![(1 : ℝ) / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    rw [hP]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hne0 : 1 - A.pinvProjLeft ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hQ.symm.trans h0)
    norm_num at this
  have hF_inv : (1 + F * Fᴴ)⁻¹ = Matrix.of ![![(1 : ℝ) / 2]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [F, Matrix.vecHead, Function.swap, Matrix.mul_apply]; norm_num
  have hne_blk :
      1 - (fromRows (1 : Matrix (Fin 1) (Fin 1) ℝ) F).pinvProjLeft ≠
        fromBlocks (Fᴴ * F) (-Fᴴ) (-F) (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun heq ↦ by
    have h00 := congrArg (fun M ↦ M (Sum.inl 0) (Sum.inl 0)) heq
    rw [one_sub_pinvProjLeft_fromRows_one, hF_inv] at h00
    simp [F, Matrix.mul_apply, fromRows_apply_inl] at h00
  exact ⟨A, F, hP, hQ, one_sub_pinvProjLeft_mul A, posSemidef_one_sub_pinvProjLeft A,
    one_sub_pinvProjLeft_le_one A, hne0,
    lt_of_le_of_ne (one_sub_pinvProjLeft_fromRows_one_le F) hne_blk⟩

end Witnesses

end Matrix

end
