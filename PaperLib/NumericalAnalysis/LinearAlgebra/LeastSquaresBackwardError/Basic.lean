module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
import PaperLib.NumericalAnalysis.LinearAlgebra.UnitaryProcrustes
import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Variational Theory of Linear Least-Squares Backward Error

Variational characterization of the Frobenius-norm backward error for linear least-squares
problems `A * X ≈ B` over `ℝ` (`Matrix m n ℝ`, `Matrix m d ℝ`, `Matrix n d ℝ` with
`open scoped Matrix.Norms.Frobenius`):

1. **Consistent perturbation matrix (`Matrix.lsConsistentR`)**: for residual `R = B - A * X` and
   damping parameter `τ : ℝ` (`τ = θ⁻¹` for `θ > 0` and `τ = 0` for `θ = ∞`), the
   minimum-Frobenius-norm consistent perturbation
   `R_τ = (B - A * X) * (Matrix.fromRows X (-τ • 1)).pinv`, range consistency conditions
   (`τ ≠ 0` or `Function.Injective X.mulVec`), variational optimality over all `[E | F_tilde]`
   solving `(A + E) * X = B + τ • F_tilde`, and the Gram identity
   `R_τ * R_τᵀ = (B - A * X) * (τ ^ 2 • 1 + Xᵀ * X)⁻¹ * (B - A * X)ᵀ` for `τ ≠ 0`.
2. **Original least-squares backward error (`Matrix.lsBackwardErrorSq`,
   `Matrix.lsBackwardErrorInftySq`, `Matrix.lsBackwardError`)**: infimum of
   `‖Matrix.fromCols E (θ • F)‖ ^ 2` subject to the perturbed normal equations
   `(A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + F)` (and the `θ = ∞` limit with `F = 0`).
3. **Binary backward error (`Matrix.lsBinaryBackwardError`)**: the symmetric binary function
   `μ(A, R) = √(inf_Y (‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2))`, reformulations over
   arbitrary rectangular `Y : Matrix m (Fin k) ℝ` and orthogonal projectors `P` (`P.IsSymm` and
   `P * P = P`), symmetry `μ(A, R) = μ(R, A)`, zero identities, and Frobenius upper bounds.
4. **Sun's variational equivalence theorem**: exact equality
   `lsBackwardErrorSq A B X θ = lsBinaryBackwardError A (lsConsistentR A B X θ⁻¹) ^ 2` for `0 < θ`
   and `lsBackwardErrorInftySq A B X = lsBinaryBackwardError A (lsConsistentR A B X 0) ^ 2` under
   the range condition `LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
   LinearMap.range (Matrix.fromRows X (-τ • 1))ᵀ.mulVecLin`.

## Main declarations

- `Matrix.frobenius_norm_sq_eq_trace_mul_transpose`,
  `Matrix.frobenius_norm_sq_eq_trace_transpose_mul`, `Matrix.frobenius_norm_fromCols_sq`,
  `Matrix.frobenius_norm_fromRows_sq`, `Matrix.frobenius_norm_sq_eq_proj_add_compl`,
  `Matrix.frobenius_norm_sq_eq_mul_proj_add_compl`, `Matrix.isSymm_mul_pinv`,
  `Matrix.pinv_eq_self_of_isSymm_of_mul_self`.
- `Matrix.lsConsistentR`, `Matrix.lsConsistentR_def`, `Matrix.lsConsistentR_self`,
  `Matrix.lsConsistentR_zero_left`, `Matrix.range_transpose_mulVecLin_le_fromRows_of_ne_zero`,
  `Matrix.range_transpose_mulVecLin_le_fromRows_of_injective`,
  `Matrix.lsConsistentR_mul_fromRows_eq`, `Matrix.add_lsConsistentR_toCols₁_mul`,
  `Matrix.frobenius_norm_lsConsistentR_sq_eq_add`,
  `Matrix.isLeast_frobenius_norm_lsConsistentR_sq`, `Matrix.lsConsistentR_mul_transpose`.
- `Matrix.lsBackwardErrorSq`, `Matrix.lsBackwardErrorSq_def`, `Matrix.lsBackwardErrorSq_nonneg`,
  `Matrix.lsBackwardError`, `Matrix.lsBackwardError_def`, `Matrix.lsBackwardError_nonneg`,
  `Matrix.lsBackwardError_sq`, `Matrix.lsBackwardErrorInftySq`,
  `Matrix.lsBackwardErrorInftySq_def`, `Matrix.lsBackwardErrorInftySq_nonneg`,
  `Matrix.lsBackwardErrorInfty`, `Matrix.lsBackwardErrorInfty_def`,
  `Matrix.lsBackwardErrorInfty_nonneg`, `Matrix.lsBackwardErrorInfty_sq`.
- `Matrix.lsBinaryBackwardError`, `Matrix.lsBinaryBackwardError_def`,
  `Matrix.lsBinaryBackwardError_nonneg`, `Matrix.lsBinaryBackwardError_sq`,
  `Matrix.lsBinaryBackwardError_eq_sInf_general`, `Matrix.lsBinaryBackwardError_eq_sInf_proj`,
  `Matrix.lsBinaryBackwardError_comm`, `Matrix.lsBinaryBackwardError_zero_left`,
  `Matrix.lsBinaryBackwardError_zero_right`, `Matrix.lsBinaryBackwardError_le_frobenius`.
- `Matrix.lsBackwardErrorSq_eq_lsBinaryBackwardError_sq`,
  `Matrix.lsBackwardErrorSq_eq_lsBinaryBackwardError_sq_of_pos`,
  `Matrix.lsBackwardErrorInftySq_eq_lsBinaryBackwardError_sq`,
  `Matrix.lsBackwardErrorInftySq_eq_lsBinaryBackwardError_sq_of_injective`.

## References

* Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward
  Error*, arXiv:2605.09211 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Frobenius norm and orthogonal projector helpers -/

section FrobeniusProjectors

variable {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]

/-- Squared Frobenius norm of a real matrix `M` expressed as `(M * Mᵀ).trace`. -/
theorem frobenius_norm_sq_eq_trace_mul_transpose (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  have h1 : ‖M‖ ^ 2 = ⟪M, M⟫_ℝ := (inner_self_eq_norm_sq_to_K (𝕜 := ℝ) M).symm
  rw [h1, frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    trace_mul_comm]

/-- Squared Frobenius norm of a real matrix `M` expressed as `(Mᵀ * M).trace`. -/
theorem frobenius_norm_sq_eq_trace_transpose_mul (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose, trace_mul_comm]

private lemma frobenius_norm_sq_eq_sum {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    ‖M‖ ^ 2 = ∑ i : p, ∑ j : q, M i j ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_mul_transpose]
  simp [trace, Matrix.mul_apply, sq]

/-- Squared Frobenius norm of a column-partitioned matrix `Matrix.fromCols E F`. -/
theorem frobenius_norm_fromCols_sq (E : Matrix m n ℝ) (F : Matrix m k ℝ) :
    ‖Matrix.fromCols E F‖ ^ 2 = ‖E‖ ^ 2 + ‖F‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum (Matrix.fromCols E F), frobenius_norm_sq_eq_sum E,
    frobenius_norm_sq_eq_sum F, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Fintype.sum_sum_type]

/-- Squared Frobenius norm of a row-partitioned matrix `Matrix.fromRows E F`. -/
theorem frobenius_norm_fromRows_sq (E : Matrix n m ℝ) (F : Matrix k m ℝ) :
    ‖Matrix.fromRows E F‖ ^ 2 = ‖E‖ ^ 2 + ‖F‖ ^ 2 := by
  rw [← frobenius_norm_transpose, transpose_fromRows, frobenius_norm_fromCols_sq,
    frobenius_norm_transpose, frobenius_norm_transpose]

/-- Pythagorean Frobenius norm splitting under a left orthogonal projector `P`
(`P.IsSymm` and `P * P = P`). -/
theorem frobenius_norm_sq_eq_proj_add_compl [DecidableEq m]
    {P : Matrix m m ℝ} (hPs : P.IsSymm) (hPi : P * P = P) (W : Matrix m n ℝ) :
    ‖W‖ ^ 2 = ‖P * W‖ ^ 2 + ‖(1 - P) * W‖ ^ 2 := by
  have horth : ⟪P * W, (1 - P) * W⟫_ℝ = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, hPs.eq, Matrix.mul_assoc Wᵀ P ((1 - P) * W),
      ← Matrix.mul_assoc P (1 - P) W, Matrix.mul_sub, Matrix.mul_one, hPi, sub_self,
      Matrix.zero_mul, Matrix.mul_zero, trace_zero]
  conv_lhs =>
    rw [show W = P * W + (1 - P) * W by rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel]]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Pythagorean Frobenius norm splitting under a right orthogonal projector `Q`
(`Q.IsSymm` and `Q * Q = Q`). -/
theorem frobenius_norm_sq_eq_mul_proj_add_compl [DecidableEq n]
    {Q : Matrix n n ℝ} (hQs : Q.IsSymm) (hQi : Q * Q = Q) (W : Matrix m n ℝ) :
    ‖W‖ ^ 2 = ‖W * Q‖ ^ 2 + ‖W * (1 - Q)‖ ^ 2 := by
  have hQt : Qᵀ.IsSymm := hQs.transpose
  have hQti : Qᵀ * Qᵀ = Qᵀ := by rw [← transpose_mul, hQi]
  have h := frobenius_norm_sq_eq_proj_add_compl hQt hQti Wᵀ
  rw [frobenius_norm_transpose, ← transpose_mul, frobenius_norm_transpose,
    show (1 - Qᵀ) * Wᵀ = (W * (1 - Q))ᵀ by rw [transpose_mul, transpose_sub, transpose_one],
    frobenius_norm_transpose] at h
  exact h

/-- `Y * Y.pinv` is symmetric over `ℝ`. -/
theorem isSymm_mul_pinv (Y : Matrix m n ℝ) : (Y * Y.pinv).IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact (isHermitian_mul_pinv Y).eq

/-- `1 - Y * Y.pinv` is symmetric over `ℝ`. -/
theorem isSymm_one_sub_mul_pinv [DecidableEq m] (Y : Matrix m n ℝ) :
    (1 - Y * Y.pinv).IsSymm :=
  isSymm_one.sub (isSymm_mul_pinv Y)

/-- `(1 - Y * Y.pinv) * (1 - Y * Y.pinv) = 1 - Y * Y.pinv`. -/
theorem one_sub_mul_pinv_mul_self [DecidableEq m] (Y : Matrix m n ℝ) :
    (1 - Y * Y.pinv) * (1 - Y * Y.pinv) = 1 - Y * Y.pinv := by
  have hY : (Y * Y.pinv) * (Y * Y.pinv) = Y * Y.pinv := by
    rw [← Matrix.mul_assoc (Y * Y.pinv) Y Y.pinv, mul_pinv_mul_self]
  calc (1 - Y * Y.pinv) * (1 - Y * Y.pinv)
      = 1 - Y * Y.pinv - Y * Y.pinv + (Y * Y.pinv) * (Y * Y.pinv) := by noncomm_ring
    _ = 1 - Y * Y.pinv := by rw [hY]; abel

/-- Any symmetric idempotent real matrix `P` (`P.IsSymm` and `P * P = P`) is its own
Moore–Penrose pseudoinverse. -/
theorem pinv_eq_self_of_isSymm_of_mul_self {P : Matrix m m ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) : P.pinv = P := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hPi, hPi]
  · rw [hPi, hPi]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPi, hPs.eq]
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hPi, hPs.eq]

end FrobeniusProjectors

/-! ### 2. Consistent perturbation matrix `Matrix.lsConsistentR` -/

section ConsistentR

/-- Consistent minimum-Frobenius-norm perturbation matrix
`R_τ = (B - A * X) * (Matrix.fromRows X (-τ • 1)).pinv` for `A * X ≈ B` with damping `τ : ℝ`
(`τ = θ⁻¹` for `0 < θ` and `τ = 0` for `θ = ∞`). -/
noncomputable def lsConsistentR {m n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ) :
    Matrix m (n ⊕ d) ℝ :=
  (B - A * X) * (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ))).pinv

/-- Definitional expansion of `Matrix.lsConsistentR`. -/
theorem lsConsistentR_def {m n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ) :
    lsConsistentR A B X τ =
      (B - A * X) * (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ))).pinv := rfl

/-- When `B = A * X`, `Matrix.lsConsistentR` vanishes. -/
@[simp, grind =]
theorem lsConsistentR_self {m n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (X : Matrix n d ℝ) (τ : ℝ) :
    lsConsistentR A (A * X) X τ = 0 := by
  simp [lsConsistentR_def]

/-- When `A = 0`, `Matrix.lsConsistentR` simplifies to `B * (Matrix.fromRows X (-τ • 1)).pinv`. -/
@[simp, grind =]
theorem lsConsistentR_zero_left {m n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ) :
    lsConsistentR (0 : Matrix m n ℝ) B X τ =
      B * (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ))).pinv := by
  simp [lsConsistentR_def]

private lemma mul_pinv_mul_eq_self_of_range_transpose_le
    {m k d : Type*} [Fintype m] [Fintype k] [Fintype d]
    {R : Matrix m d ℝ} {C : Matrix k d ℝ}
    (hR : LinearMap.range Rᵀ.mulVecLin ≤ LinearMap.range Cᵀ.mulVecLin) :
    R * C.pinv * C = R := by
  classical
  have hT : Cᵀ * Cᵀ.pinv * Rᵀ = Rᵀ := by
    ext i j
    have hj : Rᵀ *ᵥ Pi.single j 1 ∈ LinearMap.range Cᵀ.mulVecLin :=
      hR ⟨Pi.single j 1, rfl⟩
    obtain ⟨v, hv⟩ := hj
    have hvec : (Cᵀ * Cᵀ.pinv) *ᵥ (Rᵀ *ᵥ Pi.single j 1) = Rᵀ *ᵥ Pi.single j 1 := by
      rw [← hv, mulVecLin_apply, mulVec_mulVec, mul_pinv_mul_self]
    have hmul : ((Cᵀ * Cᵀ.pinv * Rᵀ) *ᵥ Pi.single j 1) i = (Rᵀ *ᵥ Pi.single j 1) i := by
      rw [← mulVec_mulVec, hvec]
    simpa only [mulVec_single_one, col_apply] using hmul
  have hTt := congrArg Matrix.transpose hT
  have hpinvT : Cᵀ.pinvᵀ = C.pinv := by
    have h := congrArg Matrix.transpose (pinv_conjTranspose C)
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h
  simpa only [transpose_mul, transpose_transpose, hpinvT, Matrix.mul_assoc] using hTt

/-- When `τ ≠ 0`, the range condition
`LinearMap.range (B - A * X)ᵀ.mulVecLin ≤ LinearMap.range (Matrix.fromRows X (-τ • 1))ᵀ.mulVecLin`
holds unconditionally because `(Matrix.fromRows X (-τ • 1))ᵀ.mulVecLin` is surjective. -/
theorem range_transpose_mulVecLin_le_fromRows_of_ne_zero
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin := by
  intro w _
  refine ⟨Sum.elim (0 : n → ℝ) ((-τ⁻¹) • w), ?_⟩
  rw [mulVecLin_apply, transpose_fromRows, fromCols_mulVec_sumElim, mulVec_zero, zero_add,
    transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_smul,
    neg_mul_neg, mul_inv_cancel₀ hτ, one_smul]

/-- When `Function.Injective X.mulVec`, the range condition
`LinearMap.range (B - A * X)ᵀ.mulVecLin ≤ LinearMap.range (Matrix.fromRows X (-τ • 1))ᵀ.mulVecLin`
holds for every `τ : ℝ` (in particular `τ = 0`). -/
theorem range_transpose_mulVecLin_le_fromRows_of_injective
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) {X : Matrix n d ℝ}
    (hX : Function.Injective X.mulVec) (τ : ℝ) :
    LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin := by
  have hpos : (Xᵀ * X).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posDef_conjTranspose_mul_self_of_mulVec_injective hX
  have hdet : IsUnit (Xᵀ * X).det := (isUnit_iff_isUnit_det _).mp hpos.isUnit
  intro w _
  refine ⟨Sum.elim (X *ᵥ ((Xᵀ * X)⁻¹ *ᵥ w)) (0 : d → ℝ), ?_⟩
  rw [mulVecLin_apply, transpose_fromRows, fromCols_mulVec_sumElim, mulVec_zero,
    add_zero, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Under the range condition, `lsConsistentR A B X τ` is an exact right inverse factor for
`B - A * X` along `Matrix.fromRows X (-τ • 1)`. -/
theorem lsConsistentR_mul_fromRows_eq
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin) :
    lsConsistentR A B X τ * Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)) = B - A * X :=
  mul_pinv_mul_eq_self_of_range_transpose_le hR

/-- Splitting `lsConsistentR A B X τ` into column blocks `[E_* | F_tilde_*]` gives an exact
solution `(A + E_*) * X = B + τ • F_tilde_*` under the range condition. -/
theorem add_lsConsistentR_toCols₁_mul
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin) :
    let Rτ := lsConsistentR A B X τ
    (A + Rτ.toCols₁) * X = B + τ • Rτ.toCols₂ := by
  intro Rτ
  have hmul : Rτ * Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)) = B - A * X :=
    lsConsistentR_mul_fromRows_eq A B X τ hR
  have hsplit : Rτ * Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)) =
      Rτ.toCols₁ * X - τ • Rτ.toCols₂ := by
    conv_lhs => rw [← fromCols_toCols Rτ]
    rw [fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_one, sub_eq_add_neg, neg_smul]
  rw [hsplit] at hmul
  calc (A + Rτ.toCols₁) * X
      = A * X + Rτ.toCols₁ * X := Matrix.add_mul A Rτ.toCols₁ X
    _ = A * X + (B - A * X + τ • Rτ.toCols₂) := by rw [eq_add_of_sub_eq hmul]
    _ = B + τ • Rτ.toCols₂ := by abel

/-- Pythagorean Frobenius decomposition for any `[E | F_tilde]` solving
`(A + E) * X = B + τ • F_tilde`:
`‖fromCols E F_tilde‖ ^ 2 = ‖lsConsistentR A B X τ‖ ^ 2 +
‖fromCols E F_tilde - lsConsistentR A B X τ‖ ^ 2`. -/
theorem frobenius_norm_lsConsistentR_sq_eq_add
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ)
    {E : Matrix m n ℝ} {Ftilde : Matrix m d ℝ}
    (hEF : (A + E) * X = B + τ • Ftilde) :
    ‖Matrix.fromCols E Ftilde‖ ^ 2 =
      ‖lsConsistentR A B X τ‖ ^ 2 +
        ‖Matrix.fromCols E Ftilde - lsConsistentR A B X τ‖ ^ 2 := by
  classical
  let C : Matrix (n ⊕ d) d ℝ := Matrix.fromRows X (-τ • (1 : Matrix d d ℝ))
  let Z : Matrix m (n ⊕ d) ℝ := Matrix.fromCols E Ftilde
  have hZC : Z * C = B - A * X := by
    calc Z * C
        = E * X - τ • Ftilde := by
            rw [fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_one, sub_eq_add_neg, neg_smul]
      _ = (A + E) * X - A * X - τ • Ftilde := by rw [Matrix.add_mul]; abel
      _ = B + τ • Ftilde - A * X - τ • Ftilde := by rw [hEF]
      _ = B - A * X := by abel
  have hRτ_eq : lsConsistentR A B X τ = Z * (C * C.pinv) := by
    rw [lsConsistentR_def, ← hZC, Matrix.mul_assoc]
  have hsub_eq : Z - lsConsistentR A B X τ = Z * (1 - C * C.pinv) := by
    rw [hRτ_eq, Matrix.mul_sub, Matrix.mul_one]
  have hQ : (C * C.pinv).IsSymm ∧ (C * C.pinv) * (C * C.pinv) = C * C.pinv :=
    ⟨isSymm_mul_pinv C, by rw [← Matrix.mul_assoc (C * C.pinv) C C.pinv, mul_pinv_mul_self]⟩
  have hpyth := frobenius_norm_sq_eq_mul_proj_add_compl hQ.1 hQ.2 Z
  rwa [← hRτ_eq, ← hsub_eq] at hpyth

/-- **Minimum Frobenius norm characterization of `Matrix.lsConsistentR`**: under the range
condition, `‖lsConsistentR A B X τ‖ ^ 2` is the least squared Frobenius norm among all
`[E | F_tilde]` solving `(A + E) * X = B + τ • F_tilde`. -/
theorem isLeast_frobenius_norm_lsConsistentR_sq
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin) :
    IsLeast
      {v : ℝ | ∃ (E : Matrix m n ℝ) (Ftilde : Matrix m d ℝ),
        (A + E) * X = B + τ • Ftilde ∧ v = ‖Matrix.fromCols E Ftilde‖ ^ 2}
      (‖lsConsistentR A B X τ‖ ^ 2) := by
  refine ⟨⟨(lsConsistentR A B X τ).toCols₁, (lsConsistentR A B X τ).toCols₂,
    add_lsConsistentR_toCols₁_mul A B X τ hR, by rw [fromCols_toCols]⟩, ?_⟩
  rintro _ ⟨E, Ftilde, hEF, rfl⟩
  rw [frobenius_norm_lsConsistentR_sq_eq_add A B X τ hEF]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Every `[E | F_tilde]` solving `(A + E) * X = B + τ • F_tilde` satisfies
`‖lsConsistentR A B X τ‖ ≤ ‖Matrix.fromCols E F_tilde‖` under the range condition. -/
theorem frobenius_norm_lsConsistentR_le
    {m n d : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin)
    {E : Matrix m n ℝ} {Ftilde : Matrix m d ℝ}
    (hEF : (A + E) * X = B + τ • Ftilde) :
    ‖lsConsistentR A B X τ‖ ≤ ‖Matrix.fromCols E Ftilde‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((isLeast_frobenius_norm_lsConsistentR_sq A B X τ hR).2 ⟨E, Ftilde, hEF, rfl⟩)

/-- **Gram identity for `Matrix.lsConsistentR`**: when `τ ≠ 0`,
`lsConsistentR A B X τ * (lsConsistentR A B X τ)ᵀ =
(B - A * X) * (τ ^ 2 • 1 + Xᵀ * X)⁻¹ * (B - A * X)ᵀ`. -/
theorem lsConsistentR_mul_transpose
    {m n d : Type*} [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    lsConsistentR A B X τ * (lsConsistentR A B X τ)ᵀ =
      (B - A * X) * (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ * (B - A * X)ᵀ := by
  classical
  let C : Matrix (n ⊕ d) d ℝ := Matrix.fromRows X (-τ • (1 : Matrix d d ℝ))
  have hC_inj : Function.Injective C.mulVec := by
    intro u v huv
    have h2 : (-τ • (1 : Matrix d d ℝ)) *ᵥ u = (-τ • (1 : Matrix d d ℝ)) *ᵥ v := by
      ext j
      have hu := congrFun huv (Sum.inr j)
      simpa only [C, fromRows_mulVec, Sum.elim_inr] using hu
    simp only [smul_mulVec, one_mulVec] at h2
    exact smul_right_injective (d → ℝ) (neg_ne_zero.mpr hτ) h2
  have hCtC : Cᵀ * C = τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X := by
    rw [show Cᵀ = Matrix.fromCols Xᵀ (-τ • (1 : Matrix d d ℝ)) by
      rw [transpose_fromRows, transpose_smul, transpose_one],
      fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      smul_smul, neg_mul_neg, ← sq, add_comm]
  have hCpinv : C.pinv = (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ * Cᵀ := by
    have h := pinv_eq_of_mulVec_injective hC_inj
    simpa only [conjTranspose_eq_transpose_of_trivial, hCtC] using h
  have hpos : (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X).PosDef := by
    rw [← hCtC]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posDef_conjTranspose_mul_self_of_mulVec_injective hC_inj
  have hdet : IsUnit (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X).det :=
    (isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hMinvT : ((τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹)ᵀ =
      (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hpos.inv.isHermitian.eq
  have hpinv_mul_T : C.pinv * C.pinvᵀ = (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ := by
    calc C.pinv * C.pinvᵀ
        = ((τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ * Cᵀ) *
            ((τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ * Cᵀ)ᵀ := by rw [hCpinv]
      _ = (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ * (Cᵀ * C) *
            ((τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹)ᵀ := by
          rw [transpose_mul, transpose_transpose]
          simp only [Matrix.mul_assoc]
      _ = (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ := by
          rw [hCtC, nonsing_inv_mul _ hdet, Matrix.one_mul, hMinvT]
  calc lsConsistentR A B X τ * (lsConsistentR A B X τ)ᵀ
      = (B - A * X) * (C.pinv * C.pinvᵀ) * (B - A * X)ᵀ := by
        rw [lsConsistentR_def, transpose_mul]
        simp only [C, Matrix.mul_assoc]
    _ = (B - A * X) * (τ ^ 2 • (1 : Matrix d d ℝ) + Xᵀ * X)⁻¹ * (B - A * X)ᵀ := by
        rw [hpinv_mul_T]

end ConsistentR

/-! ### 3. Original least-squares backward error definitions -/

section BackwardErrorDefs

/-- Squared Frobenius-norm least-squares backward error at finite weight `θ : ℝ`:
`sInf {v | ∃ E F, (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + F) ∧ v = ‖fromCols E (θ • F)‖ ^ 2}`. -/
noncomputable def lsBackwardErrorSq {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
    (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + F) ∧ v = ‖Matrix.fromCols E (θ • F)‖ ^ 2}

/-- Definitional expansion of `Matrix.lsBackwardErrorSq`. -/
theorem lsBackwardErrorSq_def {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) :
    lsBackwardErrorSq A B X θ =
      sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + F) ∧
          v = ‖Matrix.fromCols E (θ • F)‖ ^ 2} := rfl

/-- Nonnegativity of `Matrix.lsBackwardErrorSq`. -/
theorem lsBackwardErrorSq_nonneg {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) :
    0 ≤ lsBackwardErrorSq A B X θ := by
  apply Real.sInf_nonneg
  rintro _ ⟨E, F, _, rfl⟩
  exact sq_nonneg _

/-- Frobenius-norm least-squares backward error `√(lsBackwardErrorSq A B X θ)` at weight `θ`. -/
noncomputable def lsBackwardError {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) : ℝ :=
  Real.sqrt (lsBackwardErrorSq A B X θ)

/-- Definitional expansion of `Matrix.lsBackwardError`. -/
theorem lsBackwardError_def {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) :
    lsBackwardError A B X θ = Real.sqrt (lsBackwardErrorSq A B X θ) := rfl

/-- Nonnegativity of `Matrix.lsBackwardError`. -/
theorem lsBackwardError_nonneg {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) :
    0 ≤ lsBackwardError A B X θ :=
  Real.sqrt_nonneg _

/-- Squaring `Matrix.lsBackwardError` recovers `Matrix.lsBackwardErrorSq`. -/
theorem lsBackwardError_sq {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (θ : ℝ) :
    lsBackwardError A B X θ ^ 2 = lsBackwardErrorSq A B X θ :=
  Real.sq_sqrt (lsBackwardErrorSq_nonneg A B X θ)

/-- At an exact least-squares solution `Aᵀ * A * X = Aᵀ * B`, `lsBackwardError` vanishes. -/
theorem lsBackwardError_of_normal_eq {m n d : Type*} [Fintype m] [Fintype n] [Fintype d]
    {A : Matrix m n ℝ} {B : Matrix m d ℝ}
    {X : Matrix n d ℝ} (hX : Aᵀ * A * X = Aᵀ * B) (θ : ℝ) :
    lsBackwardError A B X θ = 0 := by
  have hsq : lsBackwardErrorSq A B X θ = 0 := by
    apply le_antisymm _ (lsBackwardErrorSq_nonneg A B X θ)
    refine csInf_le ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩ ⟨0, 0, ?_, ?_⟩
    · simpa only [add_zero] using hX
    · simp
  rw [lsBackwardError_def, hsq, Real.sqrt_zero]

/-- Squared Frobenius-norm least-squares backward error at `θ = ∞` (unperturbed right-hand side
`F = 0`): `sInf {v | ∃ E, (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * B ∧ v = ‖E‖ ^ 2}`. -/
noncomputable def lsBackwardErrorInftySq {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) : ℝ :=
  sInf {v : ℝ | ∃ E : Matrix m n ℝ,
    (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * B ∧ v = ‖E‖ ^ 2}

/-- Definitional expansion of `Matrix.lsBackwardErrorInftySq`. -/
theorem lsBackwardErrorInftySq_def {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) :
    lsBackwardErrorInftySq A B X =
      sInf {v : ℝ | ∃ E : Matrix m n ℝ,
        (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * B ∧ v = ‖E‖ ^ 2} := rfl

/-- Nonnegativity of `Matrix.lsBackwardErrorInftySq`. -/
theorem lsBackwardErrorInftySq_nonneg {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) :
    0 ≤ lsBackwardErrorInftySq A B X := by
  apply Real.sInf_nonneg
  rintro _ ⟨E, _, rfl⟩
  exact sq_nonneg _

/-- Frobenius-norm least-squares backward error `√(lsBackwardErrorInftySq A B X)` at `θ = ∞`. -/
noncomputable def lsBackwardErrorInfty {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) : ℝ :=
  Real.sqrt (lsBackwardErrorInftySq A B X)

/-- Definitional expansion of `Matrix.lsBackwardErrorInfty`. -/
theorem lsBackwardErrorInfty_def {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) :
    lsBackwardErrorInfty A B X = Real.sqrt (lsBackwardErrorInftySq A B X) := rfl

/-- Nonnegativity of `Matrix.lsBackwardErrorInfty`. -/
theorem lsBackwardErrorInfty_nonneg {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) :
    0 ≤ lsBackwardErrorInfty A B X :=
  Real.sqrt_nonneg _

/-- Squaring `Matrix.lsBackwardErrorInfty` recovers `Matrix.lsBackwardErrorInftySq`. -/
theorem lsBackwardErrorInfty_sq {m n d : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) :
    lsBackwardErrorInfty A B X ^ 2 = lsBackwardErrorInftySq A B X :=
  Real.sq_sqrt (lsBackwardErrorInftySq_nonneg A B X)

end BackwardErrorDefs

/-! ### 4. Binary backward error and Sun's variational equivalence -/

section BinaryBackwardError

/-- Sun's binary backward error function
`μ(A, R) = √(inf_{Y : Matrix m m ℝ} (‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2))`. -/
noncomputable def lsBinaryBackwardError {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) : ℝ :=
  Real.sqrt (sInf {v : ℝ | ∃ Y : Matrix m m ℝ,
    v = ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2})

/-- Definitional formula for `Matrix.lsBinaryBackwardError`. -/
theorem lsBinaryBackwardError_def {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R =
      Real.sqrt (sInf {v : ℝ | ∃ Y : Matrix m m ℝ,
        v = ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2}) := rfl

/-- Nonnegativity of `Matrix.lsBinaryBackwardError`. -/
theorem lsBinaryBackwardError_nonneg {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    0 ≤ lsBinaryBackwardError A R :=
  Real.sqrt_nonneg _

private lemma lsBinaryBackwardError_sInf_nonneg {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    0 ≤ sInf {v : ℝ | ∃ Y : Matrix m m ℝ,
      v = ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2} := by
  apply Real.sInf_nonneg
  rintro _ ⟨Y, rfl⟩
  positivity

/-- Squaring `Matrix.lsBinaryBackwardError` recovers the underlying infimum. -/
theorem lsBinaryBackwardError_sq {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ^ 2 =
      sInf {v : ℝ | ∃ Y : Matrix m m ℝ,
        v = ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2} :=
  Real.sq_sqrt (lsBinaryBackwardError_sInf_nonneg A R)

/-- Reformulation of `lsBinaryBackwardError A R ^ 2` as an infimum over orthogonal projectors
`P : Matrix m m ℝ` (`P.IsSymm ∧ P * P = P`). -/
theorem lsBinaryBackwardError_sq_eq_sInf_proj {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ^ 2 =
      sInf {v : ℝ | ∃ P : Matrix m m ℝ,
        P.IsSymm ∧ P * P = P ∧ v = ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2} := by
  rw [lsBinaryBackwardError_sq]
  congr 1
  ext v
  constructor
  · rintro ⟨Y, rfl⟩
    exact ⟨Y * Y.pinv, isSymm_mul_pinv Y,
      by rw [← Matrix.mul_assoc (Y * Y.pinv) Y Y.pinv, mul_pinv_mul_self], rfl⟩
  · rintro ⟨P, hPs, hPi, rfl⟩
    refine ⟨P, ?_⟩
    rw [pinv_eq_self_of_isSymm_of_mul_self hPs hPi, hPi]

/-- Reformulation of `lsBinaryBackwardError A R` as the square root of an infimum over orthogonal
projectors `P : Matrix m m ℝ` (`P.IsSymm ∧ P * P = P`). -/
theorem lsBinaryBackwardError_eq_sInf_proj {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R =
      Real.sqrt (sInf {v : ℝ | ∃ P : Matrix m m ℝ,
        P.IsSymm ∧ P * P = P ∧ v = ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2}) := by
  rw [← lsBinaryBackwardError_sq_eq_sInf_proj, Real.sqrt_sq (lsBinaryBackwardError_nonneg A R)]

/-- Reformulation of `lsBinaryBackwardError A R ^ 2` over arbitrary rectangular matrices
`Y : Matrix m (Fin k) ℝ` (`k : ℕ`). -/
theorem lsBinaryBackwardError_sq_eq_sInf_general {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ^ 2 =
      sInf {v : ℝ | ∃ (k : ℕ) (Y : Matrix m (Fin k) ℝ),
        v = ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2} := by
  rw [lsBinaryBackwardError_sq_eq_sInf_proj]
  congr 1
  ext v
  constructor
  · rintro ⟨P, hPs, hPi, rfl⟩
    let e := Fintype.equivFin m
    let Y : Matrix m (Fin (Fintype.card m)) ℝ := P.submatrix id e.symm
    let Q : Matrix (Fin (Fintype.card m)) m ℝ := P.submatrix e.symm id
    have hYQ : Y * Q = P := by
      ext i j
      simp only [Y, Q, Matrix.mul_apply, submatrix_apply, id_eq]
      rw [Fintype.sum_equiv e.symm _ (fun x ↦ P i x * P x j) fun _ ↦ rfl]
      simpa only [Matrix.mul_apply] using congrFun (congrFun hPi i) j
    have hQY : Q * Y = (P * P).submatrix e.symm e.symm := by
      ext i j
      simp [Y, Q, Matrix.mul_apply]
    have hQpinv : Y.pinv = Q := by
      refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
      · rw [hYQ]
        ext i j
        simp only [Y, Matrix.mul_apply, submatrix_apply, id_eq]
        simpa only [Matrix.mul_apply] using congrFun (congrFun hPi i) (e.symm j)
      · rw [hQY, hPi]
        ext i j
        simp only [Q, Matrix.mul_apply, submatrix_apply, id_eq]
        rw [Fintype.sum_equiv e.symm _ (fun x ↦ P (e.symm i) x * P x j) fun _ ↦ rfl]
        simpa only [Matrix.mul_apply] using congrFun (congrFun hPi (e.symm i)) j
      · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hYQ, hPs.eq]
      · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hQY, hPi]
        ext i j
        simp only [transpose_apply, submatrix_apply]
        exact (hPs.apply (e.symm j) (e.symm i)).symm
    exact ⟨Fintype.card m, Y, by rw [hQpinv, hYQ]⟩
  · rintro ⟨k, Y, rfl⟩
    exact ⟨Y * Y.pinv, isSymm_mul_pinv Y,
      by rw [← Matrix.mul_assoc (Y * Y.pinv) Y Y.pinv, mul_pinv_mul_self], rfl⟩

/-- Reformulation of `lsBinaryBackwardError A R` over arbitrary rectangular matrices
`Y : Matrix m (Fin k) ℝ` (`k : ℕ`). -/
theorem lsBinaryBackwardError_eq_sInf_general {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R =
      Real.sqrt (sInf {v : ℝ | ∃ (k : ℕ) (Y : Matrix m (Fin k) ℝ),
        v = ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2}) := by
  rw [← lsBinaryBackwardError_sq_eq_sInf_general, Real.sqrt_sq (lsBinaryBackwardError_nonneg A R)]

/-- Upper bound on `lsBinaryBackwardError A R ^ 2` from any orthogonal projector `P`. -/
theorem lsBinaryBackwardError_sq_le_of_proj {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ)
    {P : Matrix m m ℝ} (hPs : P.IsSymm) (hPi : P * P = P) :
    lsBinaryBackwardError A R ^ 2 ≤ ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2 := by
  rw [lsBinaryBackwardError_sq_eq_sInf_proj]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ by positivity⟩ ⟨P, hPs, hPi, rfl⟩

/-- Upper bound on `lsBinaryBackwardError A R ^ 2` from any `Y : Matrix m k ℝ`. -/
theorem lsBinaryBackwardError_sq_le_of_pinv {m n d k : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [Fintype k]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) (Y : Matrix m k ℝ) :
    lsBinaryBackwardError A R ^ 2 ≤
      ‖Y * Y.pinv * A‖ ^ 2 + ‖(1 - Y * Y.pinv) * R‖ ^ 2 :=
  lsBinaryBackwardError_sq_le_of_proj A R (isSymm_mul_pinv Y)
    (by rw [← Matrix.mul_assoc (Y * Y.pinv) Y Y.pinv, mul_pinv_mul_self])

/-- **Symmetry of `Matrix.lsBinaryBackwardError`**: `μ(A, R) = μ(R, A)`. -/
theorem lsBinaryBackwardError_comm {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R = lsBinaryBackwardError R A := by
  have hsq : lsBinaryBackwardError A R ^ 2 = lsBinaryBackwardError R A ^ 2 := by
    rw [lsBinaryBackwardError_sq_eq_sInf_proj, lsBinaryBackwardError_sq_eq_sInf_proj]
    congr 1
    ext v
    constructor <;>
    · rintro ⟨P, hPs, hPi, rfl⟩
      refine ⟨1 - P, isSymm_one.sub hPs, ?_, ?_⟩
      · calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hPi]; abel
      · rw [sub_sub_cancel, add_comm]
  exact (sq_eq_sq₀ (lsBinaryBackwardError_nonneg A R)
    (lsBinaryBackwardError_nonneg R A)).mp hsq

/-- `lsBinaryBackwardError 0 R = 0`. -/
@[simp, grind =]
theorem lsBinaryBackwardError_zero_left {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (R : Matrix m d ℝ) :
    lsBinaryBackwardError (0 : Matrix m n ℝ) R = 0 := by
  have hle : lsBinaryBackwardError (0 : Matrix m n ℝ) R ^ 2 ≤ 0 := by
    have h := lsBinaryBackwardError_sq_le_of_proj (0 : Matrix m n ℝ) R isSymm_one (Matrix.one_mul 1)
    simpa only [Matrix.mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_self, Matrix.zero_mul, add_zero] using h
  have hsq : lsBinaryBackwardError (0 : Matrix m n ℝ) R ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg _)
  exact sq_eq_zero_iff.mp hsq

/-- `lsBinaryBackwardError A 0 = 0`. -/
@[simp, grind =]
theorem lsBinaryBackwardError_zero_right {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) :
    lsBinaryBackwardError A (0 : Matrix m d ℝ) = 0 := by
  rw [lsBinaryBackwardError_comm, lsBinaryBackwardError_zero_left]

/-- Frobenius upper bound `lsBinaryBackwardError A R ≤ ‖R‖`. -/
theorem lsBinaryBackwardError_le_frobenius {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ≤ ‖R‖ := by
  refine (sq_le_sq₀ (lsBinaryBackwardError_nonneg A R) (norm_nonneg R)).mp ?_
  have h := lsBinaryBackwardError_sq_le_of_proj A R isSymm_zero (Matrix.zero_mul 0)
  simpa only [Matrix.zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, Matrix.one_mul, zero_add] using h

/-- Frobenius upper bound `lsBinaryBackwardError A R ≤ ‖A‖`. -/
theorem lsBinaryBackwardError_le_frobenius_left {m n d : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ≤ ‖A‖ := by
  rw [lsBinaryBackwardError_comm]
  exact lsBinaryBackwardError_le_frobenius R A

private lemma toCols₁_mul {m k n d : Type*} [Fintype k]
    (M : Matrix m k ℝ) (N : Matrix k (n ⊕ d) ℝ) :
    (M * N).toCols₁ = M * N.toCols₁ := by
  ext i j
  simp [Matrix.mul_apply]

private lemma toCols₁_add {m n d : Type*} (M N : Matrix m (n ⊕ d) ℝ) :
    (M + N).toCols₁ = M.toCols₁ + N.toCols₁ := rfl

private lemma lsBackwardErrorParamSq_eq_lsBinaryBackwardError_sq
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) (τ : ℝ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-τ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin) :
    sInf {v : ℝ | ∃ (E : Matrix m n ℝ) (Ftilde : Matrix m d ℝ),
      (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + τ • Ftilde) ∧
        v = ‖Matrix.fromCols E Ftilde‖ ^ 2} =
      lsBinaryBackwardError A (lsConsistentR A B X τ) ^ 2 := by
  classical
  let Rτ := lsConsistentR A B X τ
  let C : Matrix (n ⊕ d) d ℝ := Matrix.fromRows X (-τ • (1 : Matrix d d ℝ))
  have hRτC : Rτ * C = B - A * X := lsConsistentR_mul_fromRows_eq A B X τ hR
  rw [lsBinaryBackwardError_sq_eq_sInf_proj]
  apply le_antisymm
  · refine le_csInf ⟨‖Rτ‖ ^ 2, 0, isSymm_zero, Matrix.zero_mul 0, by simp [Rτ]⟩ ?_
    rintro _ ⟨P, hPs, hPi, rfl⟩
    let Z : Matrix m (n ⊕ d) ℝ := P * Matrix.fromCols (-A) 0 + (1 - P) * Rτ
    let E : Matrix m n ℝ := Z.toCols₁
    let Ftilde : Matrix m d ℝ := Z.toCols₂
    have hZ_eq : Matrix.fromCols E Ftilde = Z := fromCols_toCols Z
    have hE : E = -(P * A) + (1 - P) * Rτ.toCols₁ := by
      dsimp [E, Z]
      rw [toCols₁_add, toCols₁_mul, toCols₁_mul, toCols₁_fromCols, Matrix.mul_neg]
    have hAE : A + E = (1 - P) * (A + Rτ.toCols₁) := by
      rw [hE, Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul]
      abel
    have hZsub : Z - Rτ = P * (Matrix.fromCols (-A) 0 - Rτ) := by
      rw [Matrix.mul_sub]
      simp only [Z, Matrix.sub_mul, Matrix.one_mul]
      abel
    have hnormEq : (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + τ • Ftilde) := by
      have hres : (A + E) * X - (B + τ • Ftilde) = (Z - Rτ) * C := by
        have hZC : Z * C = E * X - τ • Ftilde := by
          rw [← hZ_eq, fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_one,
            sub_eq_add_neg, neg_smul]
        rw [Matrix.sub_mul, hZC, hRτC, Matrix.add_mul]
        abel
      have hprod : (A + E)ᵀ * ((A + E) * X - (B + τ • Ftilde)) = 0 := by
        rw [hres, hAE, hZsub, transpose_mul, transpose_sub, transpose_one, hPs.eq]
        have h1P : (1 - P) * P = 0 := by
          rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
        calc (A + Rτ.toCols₁)ᵀ * (1 - P) * (P * (Matrix.fromCols (-A) 0 - Rτ) * C)
            = (A + Rτ.toCols₁)ᵀ * ((1 - P) * P) * ((Matrix.fromCols (-A) 0 - Rτ) * C) := by
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [h1P, Matrix.mul_zero, Matrix.zero_mul]
      rw [Matrix.mul_sub, sub_eq_zero] at hprod
      simpa only [Matrix.mul_assoc] using hprod
    have hnorm : ‖Matrix.fromCols E Ftilde‖ ^ 2 = ‖P * A‖ ^ 2 + ‖(1 - P) * Rτ‖ ^ 2 := by
      rw [hZ_eq]
      have hpyth := frobenius_norm_sq_eq_proj_add_compl hPs hPi Z
      have hPZ : P * Z = Matrix.fromCols (-(P * A)) 0 := by
        have hP1P : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPi, sub_self]
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hPi, ← Matrix.mul_assoc P (1 - P) Rτ,
          hP1P, Matrix.zero_mul, add_zero, mul_fromCols, Matrix.mul_neg, Matrix.mul_zero]
      have h1PZ : (1 - P) * Z = (1 - P) * Rτ := by
        have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
        have h1P2 : (1 - P) * (1 - P) = 1 - P := by
          calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
            _ = 1 - P := by rw [hPi]; abel
        rw [Matrix.mul_add, ← Matrix.mul_assoc (1 - P) P _, h1P, Matrix.zero_mul, zero_add,
          ← Matrix.mul_assoc (1 - P) (1 - P) Rτ, h1P2]
      rw [hPZ, h1PZ, frobenius_norm_fromCols_sq, norm_zero, norm_neg] at hpyth
      simpa using hpyth
    exact csInf_le ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩ ⟨E, Ftilde, hnormEq, hnorm.symm⟩
  · refine le_csInf ⟨‖Matrix.fromCols (-A) (-τ⁻¹ • B)‖ ^ 2, -A, -τ⁻¹ • B, by simp, rfl⟩ ?_
    rintro _ ⟨E, Ftilde, hnormEq, rfl⟩
    let M : Matrix m n ℝ := A + E
    let Q : Matrix m m ℝ := M * M.pinv
    let P : Matrix m m ℝ := 1 - Q
    have hQs : Q.IsSymm := isSymm_mul_pinv M
    have hQi : Q * Q = Q := by
      rw [← Matrix.mul_assoc (M * M.pinv) M M.pinv, mul_pinv_mul_self]
    have hPs : P.IsSymm := isSymm_one.sub hQs
    have hPi : P * P = P := by
      calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
        _ = 1 - Q := by rw [hQi]; abel
    have hPA : P * A = -(P * E) := by
      have hPM : P * M = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]
      have hadd : P * A + P * E = 0 := by rw [← Matrix.mul_add]; exact hPM
      exact eq_neg_of_add_eq_zero_left hadd
    let Z : Matrix m (n ⊕ d) ℝ := Matrix.fromCols E Ftilde
    have hMZC : Mᵀ * (Z - Rτ) * C = 0 := by
      have hZC : Z * C = E * X - τ • Ftilde := by
        rw [fromCols_mul_fromRows, Matrix.mul_smul, Matrix.mul_one, sub_eq_add_neg, neg_smul]
      calc Mᵀ * (Z - Rτ) * C
          = Mᵀ * ((Z - Rτ) * C) := by simp only [Matrix.mul_assoc]
        _ = Mᵀ * (Z * C - Rτ * C) := by rw [Matrix.sub_mul]
        _ = Mᵀ * (M * X - (B + τ • Ftilde)) := by
            rw [hZC, hRτC, Matrix.add_mul]
            congr 1
            abel
        _ = Mᵀ * M * X - Mᵀ * (B + τ • Ftilde) := by
            rw [Matrix.mul_sub, Matrix.mul_assoc]
        _ = 0 := sub_eq_zero.mpr hnormEq
    have hQRτ : Q * Rτ = Q * Z * (C * C.pinv) := by
      have hQZC : Q * (Z - Rτ) * C = 0 := by
        calc Q * (Z - Rτ) * C
            = Qᵀ * (Z - Rτ) * C := by rw [hQs.eq]
          _ = M.pinvᵀ * (Mᵀ * (Z - Rτ) * C) := by
              rw [transpose_mul]
              simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hMZC, Matrix.mul_zero]
      have hQeq : Q * Rτ * C = Q * Z * C := by
        rw [Matrix.mul_sub, Matrix.sub_mul] at hQZC
        exact (sub_eq_zero.mp hQZC).symm
      have hRτ_pinv : Rτ * C * C.pinv = Rτ := by
        rw [hRτC]
        rfl
      calc Q * Rτ
          = Q * (Rτ * C * C.pinv) := by rw [hRτ_pinv]
        _ = (Q * Rτ * C) * C.pinv := by simp only [Matrix.mul_assoc]
        _ = (Q * Z * C) * C.pinv := by rw [hQeq]
        _ = Q * Z * (C * C.pinv) := by simp only [Matrix.mul_assoc]
    have hCCs : (C * C.pinv).IsSymm := isSymm_mul_pinv C
    have hCCi : (C * C.pinv) * (C * C.pinv) = C * C.pinv := by
      rw [← Matrix.mul_assoc (C * C.pinv) C C.pinv, mul_pinv_mul_self]
    let Sproj : Set ℝ := {v : ℝ | ∃ P : Matrix m m ℝ,
      P.IsSymm ∧ P * P = P ∧ v = ‖P * A‖ ^ 2 + ‖(1 - P) * Rτ‖ ^ 2}
    have hle_proj : sInf Sproj ≤ ‖P * A‖ ^ 2 + ‖(1 - P) * Rτ‖ ^ 2 :=
      csInf_le (s := Sproj) ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ by positivity⟩ ⟨P, hPs, hPi, rfl⟩
    refine hle_proj.trans ?_
    have h1P : 1 - P = Q := sub_sub_cancel 1 Q
    rw [h1P, hPA, norm_neg, hQRτ]
    have hQZ_bound : ‖Q * Z * (C * C.pinv)‖ ^ 2 ≤ ‖Q * Z‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_mul_proj_add_compl hCCs hCCi (Q * Z)]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hQZ_split : ‖Q * Z‖ ^ 2 ≤ ‖Q * E‖ ^ 2 + ‖Ftilde‖ ^ 2 := by
      rw [show Q * Z = Matrix.fromCols (Q * E) (Q * Ftilde) from mul_fromCols Q E Ftilde,
        frobenius_norm_fromCols_sq]
      have hF := frobenius_norm_sq_eq_proj_add_compl hQs hQi Ftilde
      linarith [sq_nonneg ‖(1 - Q) * Ftilde‖]
    have hE_split : ‖P * E‖ ^ 2 + ‖Q * E‖ ^ 2 = ‖E‖ ^ 2 := by
      have hE := frobenius_norm_sq_eq_proj_add_compl hPs hPi E
      rw [h1P] at hE
      exact hE.symm
    rw [frobenius_norm_fromCols_sq]
    linarith

/-- **Sun's variational equivalence theorem (finite weight `0 < θ`)**: under the range condition
`LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
LinearMap.range (Matrix.fromRows X (-θ⁻¹ • 1))ᵀ.mulVecLin`,
`lsBackwardErrorSq A B X θ = lsBinaryBackwardError A (lsConsistentR A B X θ⁻¹) ^ 2`. -/
theorem lsBackwardErrorSq_eq_lsBinaryBackwardError_sq
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) {θ : ℝ} (hθ : 0 < θ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-θ⁻¹ • (1 : Matrix d d ℝ)))ᵀ.mulVecLin) :
    lsBackwardErrorSq A B X θ = lsBinaryBackwardError A (lsConsistentR A B X θ⁻¹) ^ 2 := by
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hset :
      {v : ℝ | ∃ (E : Matrix m n ℝ) (F : Matrix m d ℝ),
        (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + F) ∧
          v = ‖Matrix.fromCols E (θ • F)‖ ^ 2} =
      {v : ℝ | ∃ (E : Matrix m n ℝ) (Ftilde : Matrix m d ℝ),
        (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + θ⁻¹ • Ftilde) ∧
          v = ‖Matrix.fromCols E Ftilde‖ ^ 2} := by
    ext v
    constructor
    · rintro ⟨E, F, hEF, rfl⟩
      refine ⟨E, θ • F, ?_, rfl⟩
      rwa [smul_smul, inv_mul_cancel₀ hθ0, one_smul]
    · rintro ⟨E, Ftilde, hEF, rfl⟩
      refine ⟨E, θ⁻¹ • Ftilde, hEF, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ hθ0, one_smul]
  rw [lsBackwardErrorSq_def, hset]
  exact lsBackwardErrorParamSq_eq_lsBinaryBackwardError_sq A B X θ⁻¹ hR

/-- **Sun's variational equivalence theorem (unconditional for `0 < θ`)**: for every `0 < θ`,
`lsBackwardErrorSq A B X θ = lsBinaryBackwardError A (lsConsistentR A B X θ⁻¹) ^ 2`. -/
theorem lsBackwardErrorSq_eq_lsBinaryBackwardError_sq_of_pos
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) {θ : ℝ} (hθ : 0 < θ) :
    lsBackwardErrorSq A B X θ = lsBinaryBackwardError A (lsConsistentR A B X θ⁻¹) ^ 2 :=
  lsBackwardErrorSq_eq_lsBinaryBackwardError_sq A B X hθ
    (range_transpose_mulVecLin_le_fromRows_of_ne_zero A B X (inv_ne_zero hθ.ne'))

/-- **Sun's variational equivalence theorem in norm form (`0 < θ`)**:
`lsBackwardError A B X θ = lsBinaryBackwardError A (lsConsistentR A B X θ⁻¹)`. -/
theorem lsBackwardError_eq_lsBinaryBackwardError
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ) {θ : ℝ} (hθ : 0 < θ) :
    lsBackwardError A B X θ = lsBinaryBackwardError A (lsConsistentR A B X θ⁻¹) := by
  rw [lsBackwardError_def, lsBackwardErrorSq_eq_lsBinaryBackwardError_sq_of_pos A B X hθ,
    Real.sqrt_sq (lsBinaryBackwardError_nonneg _ _)]

/-- **Sun's variational equivalence theorem (`θ = ∞`)**: under the range condition
`LinearMap.range (B - A * X)ᵀ.mulVecLin ≤ LinearMap.range (Matrix.fromRows X 0)ᵀ.mulVecLin`,
`lsBackwardErrorInftySq A B X = lsBinaryBackwardError A (lsConsistentR A B X 0) ^ 2`. -/
theorem lsBackwardErrorInftySq_eq_lsBinaryBackwardError_sq
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (0 : Matrix d d ℝ))ᵀ.mulVecLin) :
    lsBackwardErrorInftySq A B X = lsBinaryBackwardError A (lsConsistentR A B X 0) ^ 2 := by
  have hR' : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (-(0 : ℝ) • (1 : Matrix d d ℝ)))ᵀ.mulVecLin := by
    simpa only [neg_zero, zero_smul] using hR
  rw [← lsBackwardErrorParamSq_eq_lsBinaryBackwardError_sq A B X 0 hR', lsBackwardErrorInftySq_def]
  let S : Set ℝ := {v : ℝ | ∃ E : Matrix m n ℝ,
    (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * B ∧ v = ‖E‖ ^ 2}
  let T : Set ℝ := {v : ℝ | ∃ (E : Matrix m n ℝ) (Ftilde : Matrix m d ℝ),
    (A + E)ᵀ * (A + E) * X = (A + E)ᵀ * (B + (0 : ℝ) • Ftilde) ∧
      v = ‖Matrix.fromCols E Ftilde‖ ^ 2}
  change sInf S = sInf T
  apply le_antisymm
  · refine le_csInf ⟨‖Matrix.fromCols (-A) 0‖ ^ 2, -A, 0, by simp, rfl⟩ ?_
    rintro _ ⟨E, Ftilde, hEF, rfl⟩
    simp only [zero_smul, add_zero] at hEF
    refine (csInf_le (s := S) ⟨0, fun _ ⟨_, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩ ⟨E, hEF, rfl⟩).trans ?_
    rw [frobenius_norm_fromCols_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine le_csInf ⟨‖-A‖ ^ 2, -A, by simp, rfl⟩ ?_
    rintro _ ⟨E, hE, rfl⟩
    refine csInf_le (s := T) ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ sq_nonneg _⟩ ⟨E, 0, ?_, ?_⟩
    · simpa only [zero_smul, add_zero] using hE
    · simp [frobenius_norm_fromCols_sq]

/-- **Sun's variational equivalence theorem (`θ = ∞`, full column rank `X`)**: when
`Function.Injective X.mulVec`,
`lsBackwardErrorInftySq A B X = lsBinaryBackwardError A (lsConsistentR A B X 0) ^ 2`. -/
theorem lsBackwardErrorInftySq_eq_lsBinaryBackwardError_sq_of_injective
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) {X : Matrix n d ℝ}
    (hX : Function.Injective X.mulVec) :
    lsBackwardErrorInftySq A B X = lsBinaryBackwardError A (lsConsistentR A B X 0) ^ 2 :=
  lsBackwardErrorInftySq_eq_lsBinaryBackwardError_sq A B X <| by
    simpa only [neg_zero, zero_smul] using
      range_transpose_mulVecLin_le_fromRows_of_injective A B hX 0

/-- **Sun's variational equivalence theorem in norm form (`θ = ∞`)**: under the range condition,
`lsBackwardErrorInfty A B X = lsBinaryBackwardError A (lsConsistentR A B X 0)`. -/
theorem lsBackwardErrorInfty_eq_lsBinaryBackwardError
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    (A : Matrix m n ℝ) (B : Matrix m d ℝ) (X : Matrix n d ℝ)
    (hR : LinearMap.range (B - A * X)ᵀ.mulVecLin ≤
      LinearMap.range (Matrix.fromRows X (0 : Matrix d d ℝ))ᵀ.mulVecLin) :
    lsBackwardErrorInfty A B X = lsBinaryBackwardError A (lsConsistentR A B X 0) := by
  rw [lsBackwardErrorInfty_def, lsBackwardErrorInftySq_eq_lsBinaryBackwardError_sq A B X hR,
    Real.sqrt_sq (lsBinaryBackwardError_nonneg _ _)]

end BinaryBackwardError

end Matrix
