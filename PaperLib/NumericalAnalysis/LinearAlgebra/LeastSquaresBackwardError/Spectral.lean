module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquaresBackwardError.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Spectral Theory and Continuity of Linear Least-Squares Binary Backward Error

Spectral characterization, orthogonal invariance, classical upper bounds, and continuity under
full-column-rank augmentation for the binary backward error `Matrix.lsBinaryBackwardError` over `ℝ`:

1. **Spectral trace-negative formula (`lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum`)**:
   `lsBinaryBackwardError A R ^ 2 =`
   `‖R‖ ^ 2 + ∑ i, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0`,
   explicit attainment by the orthogonal projector `Matrix.negEigProjector` onto the negative
   eigenspace of `A * Aᵀ - R * Rᵀ` (`Matrix.isLeast_lsBinaryBackwardError_negEigProjector`),
   right-orthonormal invariance (`Matrix.lsBinaryBackwardError_mul_right_of_mul_transpose_eq_one`,
   `Matrix.lsBinaryBackwardError_mul_left_of_mul_transpose_eq_one`), and the classical upper bounds
   (`‖R‖`, `‖A‖`, `√(‖A‖ ^ 2 + ‖(1 - A * A.pinv) * R‖ ^ 2)`, `‖R * R.pinv * A‖`, and
   `‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / ‖WithLp.toLp 2 r‖`).
2. **Continuity under augmentation (`Matrix.tendsto_lsBinaryBackwardError_perturb`)**:
   row-padding invariance `Matrix.lsBinaryBackwardError_fromRows_zero`, full-column-rank
   injectivity `Matrix.mulVec_fromCols_fromRows_perturb_injective` for `[A_ε | R_ε]` at `ε ≠ 0`,
   and convergence `lsBinaryBackwardError A_ε R_ε → lsBinaryBackwardError A R` as `ε → 0`.
3. **Concrete `Fin 2` witnesses (in `LeastSquaresBackwardError.Witnesses`)**:
   non-vacuity of Sun's equivalence, range-condition sharpness at `θ = ∞`, negative-eigenvalue
   attainment, counterexample to `μ(A, R) ≤ ‖(1 - A * A.pinv) * R‖`, and strict `1 < √2`
   separation between `karlsonWalden` and `lsBinaryBackwardError`.

## Main declarations

- `Matrix.isHermitian_sub_mul_transpose`, `Matrix.negEigProjector`,
  `Matrix.negEigProjector_def`, `Matrix.negEigProjector_isSymm`,
  `Matrix.negEigProjector_mul_self`,
  `Matrix.frobenius_norm_sq_add_compl_eq_trace`,
  `Matrix.frobenius_norm_sq_add_negEigSum_le`, `Matrix.frobenius_norm_negEigProjector_sq`,
  `Matrix.isLeast_lsBinaryBackwardError_negEigProjector`,
  `Matrix.lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum`,
  `Matrix.lsBinaryBackwardError_mul_right_of_mul_transpose_eq_one`,
  `Matrix.lsBinaryBackwardError_mul_left_of_mul_transpose_eq_one`,
  `Matrix.lsBinaryBackwardError_le_frobenius_right`,
  `Matrix.lsBinaryBackwardError_le_sqrt_frobenius_sq_add_compl_pinv`,
  `Matrix.lsBinaryBackwardError_le_pinv_mul`,
  `Matrix.lsBinaryBackwardError_replicateCol_le_div`.
- `Matrix.lsBinaryBackwardError_fromRows_zero`,
  `Matrix.mulVec_fromCols_fromRows_perturb_injective`,
  `Matrix.tendsto_lsBinaryBackwardError_perturb`.

## References

* Eric Hallman, *A Variational Equation and Lower Bound for the Linear Least-Squares Backward
  Error*, arXiv:2605.09211 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Matrix

/-! ### 1. Spectral trace-negative formula, invariance, and upper bounds -/

section SpectralFormula

/-- The symmetric matrix `A * Aᵀ - R * Rᵀ` governing the spectral characterization of
`Matrix.lsBinaryBackwardError A R`. -/
theorem isHermitian_sub_mul_transpose {m n d : Type*} [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    (A * Aᵀ - R * Rᵀ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_mul,
    transpose_transpose, transpose_mul, transpose_transpose]

/-- Orthogonal projector onto the negative eigenspace of `A * Aᵀ - R * Rᵀ`. -/
noncomputable def negEigProjector {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) : Matrix m m ℝ :=
  let hH := isHermitian_sub_mul_transpose A R
  let U : Matrix m m ℝ := hH.eigenvectorUnitary
  U * diagonal (fun i ↦ if hH.eigenvalues i < 0 then (1 : ℝ) else 0) * Uᵀ

/-- Definitional formula for `Matrix.negEigProjector`. -/
theorem negEigProjector_def {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    negEigProjector A R =
      let hH := isHermitian_sub_mul_transpose A R
      let U : Matrix m m ℝ := hH.eigenvectorUnitary
      U * diagonal (fun i ↦ if hH.eigenvalues i < 0 then (1 : ℝ) else 0) * Uᵀ := rfl

private lemma sub_mul_transpose_unitary_props {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    let hH := isHermitian_sub_mul_transpose A R
    let U : Matrix m m ℝ := hH.eigenvectorUnitary
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ A * Aᵀ - R * Rᵀ = U * diagonal hH.eigenvalues * Uᵀ := by
  intro hH U
  refine ⟨?_, ?_, ?_⟩
  · have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h
  · have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h
  · have h := hH.spectral_theorem
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using h

/-- `Matrix.negEigProjector A R` is symmetric. -/
theorem negEigProjector_isSymm {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    (negEigProjector A R).IsSymm := by
  rw [negEigProjector_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose,
    diagonal_transpose, Matrix.mul_assoc]

/-- `Matrix.negEigProjector A R` is idempotent. -/
theorem negEigProjector_mul_self {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    negEigProjector A R * negEigProjector A R = negEigProjector A R := by
  rw [negEigProjector_def]
  set hH := isHermitian_sub_mul_transpose A R
  let U : Matrix m m ℝ := hH.eigenvectorUnitary
  let D : Matrix m m ℝ := diagonal (fun i ↦ if hH.eigenvalues i < 0 then (1 : ℝ) else 0)
  obtain ⟨hUtU, _, _⟩ := sub_mul_transpose_unitary_props A R
  have hDD : D * D = D := by
    rw [diagonal_mul_diagonal]
    congr 1 with i
    split_ifs <;> simp
  calc (U * D * Uᵀ) * (U * D * Uᵀ)
      = U * D * (Uᵀ * U) * D * Uᵀ := by noncomm_ring
    _ = U * (D * D) * Uᵀ := by rw [hUtU]; noncomm_ring
    _ = U * D * Uᵀ := by rw [hDD]

/-- Trace identity for any orthogonal projector `P` (`P.IsSymm` and `P * P = P`):
`‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2 = ‖R‖ ^ 2 + (P * (A * Aᵀ - R * Rᵀ)).trace`. -/
theorem frobenius_norm_sq_add_compl_eq_trace {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ)
    {P : Matrix m m ℝ} (hPs : P.IsSymm) (hPi : P * P = P) :
    ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2 = ‖R‖ ^ 2 + (P * (A * Aᵀ - R * Rᵀ)).trace := by
  have hPA : ‖P * A‖ ^ 2 = (P * (A * Aᵀ)).trace := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose, transpose_mul, hPs.eq,
      Matrix.mul_assoc P A (Aᵀ * P), trace_mul_comm P (A * (Aᵀ * P)),
      Matrix.mul_assoc A (Aᵀ * P) P, Matrix.mul_assoc Aᵀ P P, hPi,
      trace_mul_comm A (Aᵀ * P), Matrix.mul_assoc Aᵀ P A,
      trace_mul_comm Aᵀ (P * A), ← Matrix.mul_assoc P A Aᵀ]
  have h1PR : ‖(1 - P) * R‖ ^ 2 = ‖R‖ ^ 2 - (P * (R * Rᵀ)).trace := by
    have h1Ps : (1 - P).IsSymm := isSymm_one.sub hPs
    have h1Pi : (1 - P) * (1 - P) = 1 - P := by
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hPi]; abel
    have h1 : ‖(1 - P) * R‖ ^ 2 = ((1 - P) * (R * Rᵀ)).trace := by
      rw [frobenius_norm_sq_eq_trace_mul_transpose, transpose_mul, h1Ps.eq,
        Matrix.mul_assoc (1 - P) R (Rᵀ * (1 - P)),
        trace_mul_comm (1 - P) (R * (Rᵀ * (1 - P))),
        Matrix.mul_assoc R (Rᵀ * (1 - P)) (1 - P),
        Matrix.mul_assoc Rᵀ (1 - P) (1 - P), h1Pi,
        trace_mul_comm R (Rᵀ * (1 - P)), Matrix.mul_assoc Rᵀ (1 - P) R,
        trace_mul_comm Rᵀ ((1 - P) * R), ← Matrix.mul_assoc (1 - P) R Rᵀ]
    rw [h1, Matrix.sub_mul, Matrix.one_mul, trace_sub,
      ← frobenius_norm_sq_eq_trace_mul_transpose R]
  rw [hPA, h1PR, Matrix.mul_sub, trace_sub]
  ring

private lemma diag_entry_nonneg_and_le_one_of_symm_idem {ι : Type*} [Fintype ι]
    {W : Matrix ι ι ℝ} (hWs : W.IsSymm) (hWi : W * W = W) (i : ι) :
    0 ≤ W i i ∧ W i i ≤ 1 := by
  have hdiag : W i i = ∑ j : ι, W i j ^ 2 := by
    have h := congrFun (congrFun hWi i) i
    rw [Matrix.mul_apply] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hWs.apply j i, sq]
  have hnonneg : 0 ≤ W i i := by
    rw [hdiag]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : W i i ^ 2 ≤ W i i := by
    conv_rhs => rw [hdiag]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (W i j)) (Finset.mem_univ i)
  refine ⟨hnonneg, ?_⟩
  nlinarith

private lemma trace_proj_mul_diagonal_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℝ} (hWs : W.IsSymm) (hWi : W * W = W) (lam : ι → ℝ) :
    ∑ i : ι, min (lam i) 0 ≤ (W * diagonal lam).trace := by
  have htr : (W * diagonal lam).trace = ∑ i : ι, W i i * lam i := by
    simp [trace, diag_apply, Matrix.mul_apply, diagonal_apply]
  rw [htr]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  obtain ⟨h0, h1⟩ := diag_entry_nonneg_and_le_one_of_symm_idem hWs hWi i
  rcases le_total 0 (lam i) with hpos | hneg
  · rw [min_eq_right hpos]
    exact mul_nonneg h0 hpos
  · rw [min_eq_left hneg]
    nlinarith

/-- For every orthogonal projector `P` (`P.IsSymm` and `P * P = P`),
`‖R‖ ^ 2 + ∑ i, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0 ≤
‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2`. -/
theorem frobenius_norm_sq_add_negEigSum_le {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ)
    {P : Matrix m m ℝ} (hPs : P.IsSymm) (hPi : P * P = P) :
    ‖R‖ ^ 2 + ∑ i : m, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0 ≤
      ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2 := by
  rw [frobenius_norm_sq_add_compl_eq_trace A R hPs hPi, add_le_add_iff_left]
  set hH := isHermitian_sub_mul_transpose A R
  let U : Matrix m m ℝ := hH.eigenvectorUnitary
  obtain ⟨_, hUUt, hspec⟩ := sub_mul_transpose_unitary_props A R
  let W : Matrix m m ℝ := Uᵀ * P * U
  have hWs : W.IsSymm := by
    dsimp [W]
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hPs.eq]
    noncomm_ring
  have hWi : W * W = W := by
    calc (Uᵀ * P * U) * (Uᵀ * P * U)
        = Uᵀ * P * (U * Uᵀ) * P * U := by noncomm_ring
      _ = Uᵀ * (P * P) * U := by rw [hUUt]; noncomm_ring
      _ = Uᵀ * P * U := by rw [hPi]
  have htr : (P * (A * Aᵀ - R * Rᵀ)).trace = (W * diagonal hH.eigenvalues).trace := by
    calc (P * (A * Aᵀ - R * Rᵀ)).trace
        = (P * (U * diagonal hH.eigenvalues * Uᵀ)).trace := by
            conv_lhs => rhs; rw [hspec]
      _ = ((P * U * diagonal hH.eigenvalues) * Uᵀ).trace := by
            congr 1; noncomm_ring
      _ = (Uᵀ * (P * U * diagonal hH.eigenvalues)).trace := trace_mul_comm _ _
      _ = (W * diagonal hH.eigenvalues).trace := by
            dsimp [W]; congr 1; noncomm_ring
  rw [htr]
  exact trace_proj_mul_diagonal_ge hWs hWi hH.eigenvalues

/-- `Matrix.negEigProjector A R` achieves the exact spectral trace-negative value
`‖R‖ ^ 2 + ∑ i, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0`. -/
theorem frobenius_norm_negEigProjector_sq {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    ‖negEigProjector A R * A‖ ^ 2 + ‖(1 - negEigProjector A R) * R‖ ^ 2 =
      ‖R‖ ^ 2 + ∑ i : m, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0 := by
  rw [frobenius_norm_sq_add_compl_eq_trace A R (negEigProjector_isSymm A R)
    (negEigProjector_mul_self A R)]
  congr 1
  set hH := isHermitian_sub_mul_transpose A R
  let U : Matrix m m ℝ := hH.eigenvectorUnitary
  let D : Matrix m m ℝ := diagonal (fun i ↦ if hH.eigenvalues i < 0 then (1 : ℝ) else 0)
  obtain ⟨hUtU, _, hspec⟩ := sub_mul_transpose_unitary_props A R
  calc (negEigProjector A R * (A * Aᵀ - R * Rᵀ)).trace
      = (negEigProjector A R * (U * diagonal hH.eigenvalues * Uᵀ)).trace := by
          conv_lhs => rhs; rw [hspec]
    _ = ((U * D * (Uᵀ * U) * diagonal hH.eigenvalues) * Uᵀ).trace := by
          rw [negEigProjector_def]
          congr 1
          noncomm_ring
    _ = (Uᵀ * (U * D * diagonal hH.eigenvalues)).trace := by
          rw [hUtU, Matrix.mul_one, trace_mul_comm]
    _ = (D * diagonal hH.eigenvalues).trace := by
          rw [← Matrix.mul_assoc Uᵀ (U * D) _, ← Matrix.mul_assoc Uᵀ U D, hUtU, Matrix.one_mul]
    _ = ∑ i : m, min (hH.eigenvalues i) 0 := by
          rw [diagonal_mul_diagonal]
          simp only [trace, diag_apply, diagonal_apply_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · rw [one_mul, min_eq_left hi.le]
          · rw [zero_mul, min_eq_right (not_lt.mp hi)]

/-- **Variational attainment**: `Matrix.negEigProjector A R` minimizes
`‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2` over all orthogonal projectors `P`. -/
theorem isLeast_lsBinaryBackwardError_negEigProjector {m n d : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    IsLeast
      {v : ℝ | ∃ P : Matrix m m ℝ,
        P.IsSymm ∧ P * P = P ∧ v = ‖P * A‖ ^ 2 + ‖(1 - P) * R‖ ^ 2}
      (‖negEigProjector A R * A‖ ^ 2 + ‖(1 - negEigProjector A R) * R‖ ^ 2) := by
  refine ⟨⟨negEigProjector A R, negEigProjector_isSymm A R, negEigProjector_mul_self A R, rfl⟩, ?_⟩
  rintro _ ⟨P, hPs, hPi, rfl⟩
  rw [frobenius_norm_negEigProjector_sq]
  exact frobenius_norm_sq_add_negEigSum_le A R hPs hPi

/-- **Spectral trace-negative formula (Sun 1996)**:
`lsBinaryBackwardError A R ^ 2 =
‖R‖ ^ 2 + ∑ i, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0`. -/
theorem lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ^ 2 =
      ‖R‖ ^ 2 + ∑ i : m, min ((isHermitian_sub_mul_transpose A R).eigenvalues i) 0 := by
  rw [lsBinaryBackwardError_sq_eq_sInf_proj,
    (isLeast_lsBinaryBackwardError_negEigProjector A R).csInf_eq,
    frobenius_norm_negEigProjector_sq]

/-- **Right-orthonormal invariance**: if `U : Matrix n k ℝ` satisfies `U * Uᵀ = 1`, then
`lsBinaryBackwardError (A * U) R = lsBinaryBackwardError A R`. -/
theorem lsBinaryBackwardError_mul_right_of_mul_transpose_eq_one
    {m n k d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    [Fintype k] [Fintype d]
    (A : Matrix m n ℝ) (U : Matrix n k ℝ) (hU : U * Uᵀ = 1) (R : Matrix m d ℝ) :
    lsBinaryBackwardError (A * U) R = lsBinaryBackwardError A R := by
  have hgram : (A * U) * (A * U)ᵀ - R * Rᵀ = A * Aᵀ - R * Rᵀ := by
    rw [transpose_mul, Matrix.mul_assoc A U (Uᵀ * Aᵀ), ← Matrix.mul_assoc U Uᵀ Aᵀ, hU,
      Matrix.one_mul]
  have hsq : lsBinaryBackwardError (A * U) R ^ 2 = lsBinaryBackwardError A R ^ 2 := by
    rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum,
      lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum]
    simp_rw [hgram]
  exact (sq_eq_sq₀ (lsBinaryBackwardError_nonneg _ _)
    (lsBinaryBackwardError_nonneg _ _)).mp hsq

/-- **Right-orthonormal invariance in the second argument**: if `V : Matrix d k ℝ` satisfies
`V * Vᵀ = 1`, then `lsBinaryBackwardError A (R * V) = lsBinaryBackwardError A R`. -/
theorem lsBinaryBackwardError_mul_left_of_mul_transpose_eq_one
    {m n d k : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d] [DecidableEq d]
    [Fintype k]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) (V : Matrix d k ℝ) (hV : V * Vᵀ = 1) :
    lsBinaryBackwardError A (R * V) = lsBinaryBackwardError A R := by
  rw [lsBinaryBackwardError_comm A (R * V),
    lsBinaryBackwardError_mul_right_of_mul_transpose_eq_one R V hV A,
    lsBinaryBackwardError_comm]

/-- First simple upper bound `lsBinaryBackwardError A R ≤ ‖R‖` (from `Y = 0`). -/
theorem lsBinaryBackwardError_le_frobenius_right
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ≤ ‖R‖ :=
  lsBinaryBackwardError_le_frobenius A R

/-- Second simple upper bound `lsBinaryBackwardError A R ≤ √(‖A‖ ^ 2 + ‖(1 - A * A.pinv) * R‖ ^ 2)`
(from `Y = A` in the variational definition of `lsBinaryBackwardError`). -/
theorem lsBinaryBackwardError_le_sqrt_frobenius_sq_add_compl_pinv
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ≤ Real.sqrt (‖A‖ ^ 2 + ‖(1 - A * A.pinv) * R‖ ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h := lsBinaryBackwardError_sq_le_of_pinv A R A
  rwa [mul_pinv_mul_self] at h

/-- Third simple upper bound `lsBinaryBackwardError A R ≤ ‖R * R.pinv * A‖`
(from `Y = R` in the variational definition of `lsBinaryBackwardError`). -/
theorem lsBinaryBackwardError_le_pinv_mul
    {m n d : Type*} [Fintype m] [DecidableEq m] [Fintype n] [Fintype d]
    (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError A R ≤ ‖R * R.pinv * A‖ := by
  refine (sq_le_sq₀ (lsBinaryBackwardError_nonneg A R) (norm_nonneg _)).mp ?_
  have h := lsBinaryBackwardError_sq_le_of_pinv A R R
  have hzero : (1 - R * R.pinv) * R = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, mul_pinv_mul_self, sub_self]
  simpa only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] using h

/-- Single-right-hand-side specialization of the third upper bound: for `r ≠ 0`,
`lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / ‖WithLp.toLp 2 r‖`. -/
theorem lsBinaryBackwardError_replicateCol_le_div
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℝ) {r : m → ℝ} (hr : r ≠ 0) :
    lsBinaryBackwardError A (Matrix.replicateCol (Fin 1) r) ≤
      ‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / ‖WithLp.toLp 2 r‖ := by
  let p : ℝ := ‖WithLp.toLp 2 r‖
  have hp : 0 < p := norm_pos_iff.mpr fun h0 ↦ hr (by simpa using congrArg WithLp.ofLp h0)
  have hp2 : p ^ 2 = ∑ i : m, r i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  let P : Matrix m m ℝ := (p ^ 2)⁻¹ • Matrix.vecMulVec r r
  have hPs : P.IsSymm := by
    rw [IsSymm, transpose_smul, transpose_vecMulVec]
  have hPi : P * P = P := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hvv : Matrix.vecMulVec r r * Matrix.vecMulVec r r = p ^ 2 • Matrix.vecMulVec r r := by
      ext i j
      simp only [Matrix.mul_apply]
      rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hp2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [vecMulVec_apply, vecMulVec_apply]; ring
    rw [hvv, smul_smul, mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hp).ne', mul_one]
  have h1PR : (1 - P) * Matrix.replicateCol (Fin 1) r = 0 := by
    ext i j
    have hPR : (P * Matrix.replicateCol (Fin 1) r) i j = r i := by
      simp only [P, Matrix.mul_apply, replicateCol_apply]
      calc ∑ k : m, ((p ^ 2)⁻¹ • Matrix.vecMulVec r r) i k * r k
          = ∑ k : m, ((p ^ 2)⁻¹ * r i) * r k ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ by
                rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; ring
        _ = ((p ^ 2)⁻¹ * r i) * ∑ k : m, r k ^ 2 := by rw [Finset.mul_sum]
        _ = r i := by
              rw [← hp2, mul_assoc, mul_comm (r i) (p ^ 2), ← mul_assoc,
                inv_mul_cancel₀ (sq_pos_of_pos hp).ne', one_mul]
    simp [Matrix.sub_mul, Matrix.one_mul, hPR]
  have hPA : ‖P * A‖ ^ 2 = (‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / p) ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose]
    have hPA_entry : ∀ i j, (P * A) i j = (p ^ 2)⁻¹ * r i * (Aᵀ *ᵥ r) j := by
      intro i j
      simp only [P, Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]; ring
    have hAtr2 : ‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ ^ 2 = ∑ j : n, (Aᵀ *ᵥ r) j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, hPA_entry]
    calc ∑ i : m, ∑ j : n, ((p ^ 2)⁻¹ * r i * (Aᵀ *ᵥ r) j) * ((p ^ 2)⁻¹ * r i * (Aᵀ *ᵥ r) j)
        = ∑ j : n, (∑ i : m, (p ^ 2)⁻¹ * (p ^ 2)⁻¹ * r i ^ 2) * (Aᵀ *ᵥ r) j ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (p ^ 2)⁻¹ * ‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ ^ 2 := by
            have hfactor : ∀ j : n, (∑ i : m, (p ^ 2)⁻¹ * (p ^ 2)⁻¹ * r i ^ 2) * (Aᵀ *ᵥ r) j ^ 2 =
                ((p ^ 2)⁻¹ * (p ^ 2)⁻¹ * ∑ i : m, r i ^ 2) * (Aᵀ *ᵥ r) j ^ 2 := fun j ↦ by
              rw [← Finset.mul_sum]
            simp_rw [hfactor]
            rw [← Finset.mul_sum, ← hp2, ← hAtr2, inv_mul_cancel_right₀ (sq_pos_of_pos hp).ne']
      _ = (‖WithLp.toLp 2 (Aᵀ *ᵥ r)‖ / p) ^ 2 := by ring
  refine (sq_le_sq₀ (lsBinaryBackwardError_nonneg _ _) (by positivity)).mp ?_
  have h := lsBinaryBackwardError_sq_le_of_proj A (Matrix.replicateCol (Fin 1) r) hPs hPi
  rw [h1PR, norm_zero, hPA] at h
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using h

end SpectralFormula

/-! ### 2. Continuity under full-column-rank augmentation -/

section ContinuityPerturb

/-- Padding `A` and `R` with zero rows leaves `Matrix.lsBinaryBackwardError` unchanged. -/
theorem lsBinaryBackwardError_fromRows_zero
    {m p n d : Type*} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
    [Fintype n] [Fintype d] (A : Matrix m n ℝ) (R : Matrix m d ℝ) :
    lsBinaryBackwardError (Matrix.fromRows A (0 : Matrix p n ℝ))
      (Matrix.fromRows R (0 : Matrix p d ℝ)) = lsBinaryBackwardError A R := by
  let A₀ : Matrix (m ⊕ p) n ℝ := Matrix.fromRows A 0
  let R₀ : Matrix (m ⊕ p) d ℝ := Matrix.fromRows R 0
  have hsq : lsBinaryBackwardError A₀ R₀ ^ 2 = lsBinaryBackwardError A R ^ 2 := by
    apply le_antisymm
    · let P : Matrix m m ℝ := negEigProjector A R
      have hPs : P.IsSymm := negEigProjector_isSymm A R
      have hPi : P * P = P := negEigProjector_mul_self A R
      let P₀ : Matrix (m ⊕ p) (m ⊕ p) ℝ := Matrix.fromBlocks P 0 0 0
      have hP₀s : P₀.IsSymm := by
        rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_zero, transpose_zero, hPs.eq]
      have hP₀i : P₀ * P₀ = P₀ := by
        simp only [P₀, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, hPi]
      have hP₀A : P₀ * A₀ = Matrix.fromRows (P * A) (0 : Matrix p n ℝ) := by
        ext (i | i) j <;> simp [P₀, A₀, Matrix.mul_apply, Fintype.sum_sum_type]
      have h1P₀R : (1 - P₀) * R₀ = Matrix.fromRows ((1 - P) * R) (0 : Matrix p d ℝ) := by
        have hP₀R : P₀ * R₀ = Matrix.fromRows (P * R) (0 : Matrix p d ℝ) := by
          ext (i | i) j <;> simp [P₀, R₀, Matrix.mul_apply, Fintype.sum_sum_type]
        rw [Matrix.sub_mul, Matrix.one_mul, hP₀R]
        ext (i | i) j <;> simp [R₀, Matrix.sub_mul, Matrix.one_mul]
      refine (lsBinaryBackwardError_sq_le_of_proj A₀ R₀ hP₀s hP₀i).trans ?_
      rw [hP₀A, h1P₀R, frobenius_norm_fromRows_sq, frobenius_norm_fromRows_sq]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      rw [frobenius_norm_negEigProjector_sq, lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum]
    · let Ptilde : Matrix (m ⊕ p) (m ⊕ p) ℝ := negEigProjector A₀ R₀
      have hPts : Ptilde.IsSymm := negEigProjector_isSymm A₀ R₀
      have hPti : Ptilde * Ptilde = Ptilde := negEigProjector_mul_self A₀ R₀
      have hmin : lsBinaryBackwardError A₀ R₀ ^ 2 =
          ‖Ptilde * A₀‖ ^ 2 + ‖(1 - Ptilde) * R₀‖ ^ 2 := by
        rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum,
          ← frobenius_norm_negEigProjector_sq A₀ R₀]
      rw [hmin, frobenius_norm_sq_add_compl_eq_trace A₀ R₀ hPts hPti]
      have hR₀ : ‖R₀‖ ^ 2 = ‖R‖ ^ 2 := by
        rw [frobenius_norm_fromRows_sq]
        simp
      set hH := isHermitian_sub_mul_transpose A R
      let U : Matrix m m ℝ := hH.eigenvectorUnitary
      obtain ⟨_, hUUt, hspec⟩ := sub_mul_transpose_unitary_props A R
      change U * Uᵀ = 1 at hUUt
      change A * Aᵀ - R * Rᵀ = U * diagonal hH.eigenvalues * Uᵀ at hspec
      let Utilde : Matrix (m ⊕ p) (m ⊕ p) ℝ := Matrix.fromBlocks U 0 0 1
      have hUtUt : Utilde * Utildeᵀ = 1 := by
        simp [Utilde, fromBlocks_transpose, fromBlocks_multiply, hUUt, ← fromBlocks_one]
      have hgram₀ : A₀ * A₀ᵀ - R₀ * R₀ᵀ =
          Utilde * diagonal (Sum.elim hH.eigenvalues (0 : p → ℝ)) * Utildeᵀ := by
        have hA₀ : A₀ * A₀ᵀ = Matrix.fromBlocks (A * Aᵀ) 0 0 0 := by
          ext (i | i) (j | j) <;> simp [A₀, Matrix.mul_apply]
        have hR₀m : R₀ * R₀ᵀ = Matrix.fromBlocks (R * Rᵀ) 0 0 0 := by
          ext (i | i) (j | j) <;> simp [R₀, Matrix.mul_apply]
        have hsub :
            Matrix.fromBlocks (A * Aᵀ) (0 : Matrix m p ℝ) (0 : Matrix p m ℝ)
              (0 : Matrix p p ℝ) -
            Matrix.fromBlocks (R * Rᵀ) (0 : Matrix m p ℝ) (0 : Matrix p m ℝ)
              (0 : Matrix p p ℝ) =
            Matrix.fromBlocks (A * Aᵀ - R * Rᵀ) (0 : Matrix m p ℝ) (0 : Matrix p m ℝ)
              (0 : Matrix p p ℝ) := by
          ext (i | i) (j | j) <;> simp
        have hdiag : diagonal (Sum.elim hH.eigenvalues (0 : p → ℝ)) =
            Matrix.fromBlocks (diagonal hH.eigenvalues) 0 0 0 := by
          ext (i | i) (j | j) <;> simp [diagonal_apply]
        rw [hA₀, hR₀m, hsub, hdiag]
        conv_lhs => rw [hspec]
        simp [Utilde, fromBlocks_transpose, fromBlocks_multiply]
      let W : Matrix (m ⊕ p) (m ⊕ p) ℝ := Utildeᵀ * Ptilde * Utilde
      have hWs : W.IsSymm := by
        dsimp [W]
        rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hPts.eq]
        noncomm_ring
      have hWi : W * W = W := by
        calc (Utildeᵀ * Ptilde * Utilde) * (Utildeᵀ * Ptilde * Utilde)
            = Utildeᵀ * Ptilde * (Utilde * Utildeᵀ) * Ptilde * Utilde := by noncomm_ring
          _ = Utildeᵀ * (Ptilde * Ptilde) * Utilde := by rw [hUtUt]; noncomm_ring
          _ = Utildeᵀ * Ptilde * Utilde := by rw [hPti]
      have htr : (Ptilde * (A₀ * A₀ᵀ - R₀ * R₀ᵀ)).trace =
          (W * diagonal (Sum.elim hH.eigenvalues (0 : p → ℝ))).trace := by
        calc (Ptilde * (A₀ * A₀ᵀ - R₀ * R₀ᵀ)).trace
            = (Ptilde * (Utilde * diagonal (Sum.elim hH.eigenvalues (0 : p → ℝ)) *
                Utildeᵀ)).trace := by rw [hgram₀]
          _ = ((Ptilde * Utilde *
                diagonal (Sum.elim hH.eigenvalues (0 : p → ℝ))) * Utildeᵀ).trace := by
                congr 1; noncomm_ring
          _ = (Utildeᵀ * (Ptilde * Utilde *
                diagonal (Sum.elim hH.eigenvalues (0 : p → ℝ)))).trace := trace_mul_comm _ _
          _ = (W * diagonal (Sum.elim hH.eigenvalues (0 : p → ℝ))).trace := by
                dsimp [W]; congr 1; noncomm_ring
      have hbound := trace_proj_mul_diagonal_ge hWs hWi (Sum.elim hH.eigenvalues (0 : p → ℝ))
      have hsum : ∑ k : m ⊕ p, min (Sum.elim hH.eigenvalues (0 : p → ℝ) k) 0 =
          ∑ i : m, min (hH.eigenvalues i) 0 := by
        simp [Fintype.sum_sum_type]
      rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum, hR₀, htr]
      linarith
  exact (sq_eq_sq₀ (lsBinaryBackwardError_nonneg _ _)
    (lsBinaryBackwardError_nonneg _ _)).mp hsq

/-- For `ε ≠ 0`, the augmented block matrix `[A_ε | R_ε]` has injective `mulVec`
(full column rank). -/
theorem mulVec_fromCols_fromRows_perturb_injective {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective
      (Matrix.fromCols
        (Matrix.fromRows A (Matrix.fromRows (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0))
        (Matrix.fromRows R (Matrix.fromRows 0 (ε • (1 : Matrix (Fin d) (Fin d) ℝ))))).mulVec := by
  intro u v huv
  have huv0 :
      Matrix.fromCols
        (Matrix.fromRows A (Matrix.fromRows (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0))
        (Matrix.fromRows R (Matrix.fromRows 0 (ε • (1 : Matrix (Fin d) (Fin d) ℝ)))) *ᵥ
        (u - v) = 0 := by
    rw [mulVec_sub, huv, sub_self]
  have hu1 : u ∘ Sum.inl = v ∘ Sum.inl := by
    ext j
    have h0 := congrFun huv0 (Sum.inr (Sum.inl j))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
      fromRows_apply_inl, fromRows_apply_inr, Matrix.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single j] at h0
    · simp only [Matrix.one_apply_eq, Matrix.zero_apply, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, mul_one, Pi.sub_apply, mul_eq_zero, hε, false_or,
        sub_eq_zero] at h0
      exact h0
    · intro a _ ha
      simp [Matrix.one_apply_ne ha.symm]
    · intro hjmem
      exact False.elim (hjmem (Finset.mem_univ j))
  have hu2 : u ∘ Sum.inr = v ∘ Sum.inr := by
    ext k
    have h0 := congrFun huv0 (Sum.inr (Sum.inr k))
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromCols_apply_inl, fromCols_apply_inr,
      fromRows_apply_inr, Matrix.smul_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single k] at h0
    · simp only [Matrix.one_apply_eq, Matrix.zero_apply, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add, mul_one, Pi.sub_apply, mul_eq_zero, hε, false_or,
        sub_eq_zero] at h0
      exact h0
    · intro b _ hb
      simp [Matrix.one_apply_ne hb.symm]
    · intro hkmem
      exact False.elim (hkmem (Finset.mem_univ k))
  ext (j | k)
  · exact congrFun hu1 j
  · exact congrFun hu2 k

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih

/-- **Continuity under full-column-rank augmentation**: as `ε → 0`,
`lsBinaryBackwardError (fromRows A (fromRows (ε • 1) 0)) (fromRows R (fromRows 0 (ε • 1))) →
lsBinaryBackwardError A R`. -/
theorem tendsto_lsBinaryBackwardError_perturb {m n d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (R : Matrix (Fin m) (Fin d) ℝ) :
    Tendsto
      (fun ε : ℝ ↦
        lsBinaryBackwardError
          (Matrix.fromRows A (Matrix.fromRows (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0))
          (Matrix.fromRows R (Matrix.fromRows 0 (ε • (1 : Matrix (Fin d) (Fin d) ℝ)))))
      (𝓝 0) (𝓝 (lsBinaryBackwardError A R)) := by
  let A₀ : Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin n) ℝ := Matrix.fromRows A 0
  let A₁ : Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin n) ℝ := Matrix.fromRows 0 (Matrix.fromRows 1 0)
  let R₀ : Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin d) ℝ := Matrix.fromRows R 0
  let R₁ : Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin d) ℝ := Matrix.fromRows 0 (Matrix.fromRows 0 1)
  let Aε : ℝ → Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin n) ℝ := fun ε ↦
    Matrix.fromRows A (Matrix.fromRows (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)
  let Rε : ℝ → Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin d) ℝ := fun ε ↦
    Matrix.fromRows R (Matrix.fromRows 0 (ε • (1 : Matrix (Fin d) (Fin d) ℝ)))
  have hA_aff : ∀ ε : ℝ, Aε ε = A₀ + ε • A₁ := fun ε ↦ by
    ext (i | (i | i)) j <;> simp [Aε, A₀, A₁]
  have hR_aff : ∀ ε : ℝ, Rε ε = R₀ + ε • R₁ := fun ε ↦ by
    ext (i | (i | i)) j <;> simp [Rε, R₀, R₁]
  have hcontR : Continuous Rε := by
    rw [show Rε = fun ε ↦ R₀ + ε • R₁ from funext hR_aff]
    exact continuous_const.add (continuous_id.smul continuous_const)
  let H : ℝ → Matrix (Fin m ⊕ (Fin n ⊕ Fin d)) (Fin m ⊕ (Fin n ⊕ Fin d)) ℝ := fun ε ↦
    Aε ε * (Aε ε)ᵀ - Rε ε * (Rε ε)ᵀ
  have hH_poly : H = fun ε : ℝ ↦
      (A₀ * A₀ᵀ - R₀ * R₀ᵀ) +
        ε • (A₀ * A₁ᵀ + A₁ * A₀ᵀ - R₀ * R₁ᵀ - R₁ * R₀ᵀ) +
        (ε ^ 2) • (A₁ * A₁ᵀ - R₁ * R₁ᵀ) := by
    ext ε i j
    simp only [H, hA_aff, hR_aff, transpose_add, transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcontH : Continuous H := by
    rw [hH_poly]
    exact (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_id.pow 2).smul continuous_const)
  let hH : ∀ ε : ℝ, (H ε).IsHermitian := fun ε ↦ isHermitian_sub_mul_transpose (Aε ε) (Rε ε)
  have hcontEig : Continuous (fun ε : ℝ ↦ (hH ε).eigenvalues) :=
    continuous_eigenvalues.comp (Continuous.subtype_mk hcontH hH)
  have hcontRsq : Continuous (fun ε : ℝ ↦ ‖Rε ε‖ ^ 2) := hcontR.norm.pow 2
  have hcontSq : Continuous (fun ε : ℝ ↦ lsBinaryBackwardError (Aε ε) (Rε ε) ^ 2) := by
    simp_rw [lsBinaryBackwardError_sq_eq_frobenius_add_negEigSum]
    refine hcontRsq.add (continuous_sum_univ fun i ↦ ?_)
    exact ((continuous_apply i).comp hcontEig).min continuous_const
  have hcontNorm : Continuous (fun ε : ℝ ↦ lsBinaryBackwardError (Aε ε) (Rε ε)) := by
    have h := Continuous.sqrt hcontSq
    simpa only [Real.sqrt_sq (lsBinaryBackwardError_nonneg _ _)] using h
  have h0 : lsBinaryBackwardError (Aε 0) (Rε 0) = lsBinaryBackwardError A R := by
    have hA0 : Aε 0 = Matrix.fromRows A (0 : Matrix (Fin n ⊕ Fin d) (Fin n) ℝ) := by
      ext (i | (i | i)) j <;> simp [Aε]
    have hR0 : Rε 0 = Matrix.fromRows R (0 : Matrix (Fin n ⊕ Fin d) (Fin d) ℝ) := by
      ext (i | (i | i)) j <;> simp [Rε]
    rw [hA0, hR0, lsBinaryBackwardError_fromRows_zero]
  simpa only [h0] using (hcontNorm.continuousAt (x := (0 : ℝ))).tendsto

end ContinuityPerturb

end Matrix
