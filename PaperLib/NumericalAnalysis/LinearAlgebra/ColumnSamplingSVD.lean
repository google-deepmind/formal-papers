module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Randomized Column-Sampling SVD and Drineas–Kannan–Mahoney Bounds

Deterministic perturbation theory and discrete sampling analysis of the Drineas–Kannan–Mahoney
(2006) column-sampling low-rank approximation algorithm (`LinearTimeSVD`) for real matrices
`A : Matrix m n ℝ` over general `[Fintype m] [Fintype n]`.

## Main declarations

- Frames & projection: `colSampleMatrix`, `colSampleLeftFrame`, `colSampleApprox`,
  `colSampleMatrix_mul_transpose`, `transpose_colSampleLeftFrame_mul_self`,
  `trace_colSampleLeftFrame_gram`, `colSampleApprox_eq_svd_form`, `rank_colSampleApprox_le`,
  `frobenius_norm_sub_proj_sq`.
- Perturbation bounds: `trace_transpose_mul_gram_mul_le_sum_sq_singularValues` (Ky Fan),
  `frobenius_norm_sub_proj_sq_le_add_two_sqrt`, `frobenius_norm_sub_proj_sq_le_truncatedSVD*`,
  `frobenius_norm_sub_proj_sq_le_of_rank_le`, `l2OpNorm_sub_proj_sq_le_add`,
  `sq_singularValues_le_add_l2OpNorm_gram_sub` (Weyl), `l2OpNorm_sub_proj_sq_le`.
- Sampling expectation & variance: `colSampleWeight`, `colSampleExpect`, `sum_colSampleWeight`,
  `colSampleExpect_gram_entry`, `colSampleExpect_gram_err_sq*`, `colSampleExpect_sqrt_le`,
  `exists_le_colSampleExpect`, `colSampleExpect_markov`,
  `exists_colSampleMatrix_gram_err_le_of_length_sq`.
- Witnesses: `colSample_witness_fin_two`, `colSampleExpect_gram_err_sq_id_fin_two`,
  `exists_colSampleLeftFrame_not_orthonormal_of_zero_sigma`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Column-sampled matrix, left singular frame, and low-rank projection -/

section Defs
variable {m n : Type*} {c k : ℕ}

section
variable (A : Matrix m n ℝ) (p : n → ℝ) (idx : Fin c → n)

/-- Scaled column-sampled matrix with entry `A i (idx t) / √(c * p (idx t))`. -/
noncomputable def colSampleMatrix : Matrix m (Fin c) ℝ :=
  Matrix.of fun i t ↦ A i (idx t) / Real.sqrt ((c : ℝ) * p (idx t))

/-- Definitional formula for `Matrix.colSampleMatrix`. -/
theorem colSampleMatrix_def : colSampleMatrix A p idx =
    Matrix.of fun i t ↦ A i (idx t) / Real.sqrt ((c : ℝ) * p (idx t)) := rfl

@[simp, grind =] theorem colSampleMatrix_apply (i : m) (t : Fin c) :
    colSampleMatrix A p idx i t = A i (idx t) / Real.sqrt ((c : ℝ) * p (idx t)) := rfl

@[simp, grind =] theorem colSampleMatrix_zero :
    colSampleMatrix (0 : Matrix m n ℝ) p idx = 0 := by ext i t; simp

/-- Entrywise expansion of `C * Cᵀ` whenever `∀ t, 0 ≤ p (idx t)`. -/
theorem colSampleMatrix_mul_transpose_apply (hp : ∀ t : Fin c, 0 ≤ p (idx t)) (i j : m) :
    (colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ) i j =
      ∑ t : Fin c, A i (idx t) * A j (idx t) / ((c : ℝ) * p (idx t)) := by
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [transpose_apply, colSampleMatrix_apply, colSampleMatrix_apply, div_mul_div_comm,
    Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg c) (hp t))]

/-- Matrix outer-product expansion of `C * Cᵀ` under `∀ t, 0 ≤ p (idx t)`. -/
theorem colSampleMatrix_mul_transpose (hp : ∀ t : Fin c, 0 ≤ p (idx t)) :
    colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ =
      ∑ t : Fin c, ((c : ℝ) * p (idx t))⁻¹ •
        vecMulVec (fun i ↦ A i (idx t)) (fun j ↦ A j (idx t)) := by
  ext i j; rw [colSampleMatrix_mul_transpose_apply A p idx hp i j, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [vecMulVec_apply, div_eq_inv_mul]

end

section
variable (C : Matrix m (Fin c) ℝ) (Y : Matrix (Fin c) (Fin k) ℝ) (σ : Fin k → ℝ)

/-- Left singular frame `H_{i, t} = (C * Y)_{i, t} / σ t` lifted from right singular vectors `Y`. -/
noncomputable def colSampleLeftFrame : Matrix m (Fin k) ℝ :=
  Matrix.of fun i t ↦ (C * Y) i t / σ t

/-- Definitional formula for `Matrix.colSampleLeftFrame`. -/
theorem colSampleLeftFrame_def :
    colSampleLeftFrame C Y σ = Matrix.of fun i t ↦ (C * Y) i t / σ t := rfl

@[simp, grind =] theorem colSampleLeftFrame_apply (i : m) (t : Fin k) :
    colSampleLeftFrame C Y σ i t = (C * Y) i t / σ t := rfl

/-- Diagonal-scaling form of `Matrix.colSampleLeftFrame`. -/
theorem colSampleLeftFrame_eq_mul_diagonal :
    colSampleLeftFrame C Y σ = C * Y * diagonal (fun t ↦ (σ t)⁻¹) := by
  ext i t; rw [colSampleLeftFrame_apply, mul_diagonal, div_eq_mul_inv]

@[simp, grind =] theorem colSampleLeftFrame_zero_left :
    colSampleLeftFrame (0 : Matrix m (Fin c) ℝ) Y σ = 0 := by ext i t; simp

@[simp, grind =] theorem colSampleLeftFrame_zero_right :
    colSampleLeftFrame C (0 : Matrix (Fin c) (Fin k) ℝ) σ = 0 := by ext i t; simp

end

/-- Rank-at-most-`k` orthogonal projection approximation `H * Hᵀ * A` induced by `H`. -/
def colSampleApprox [Fintype m] (H : Matrix m (Fin k) ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  H * Hᵀ * A

/-- Definitional formula for `Matrix.colSampleApprox`. -/
theorem colSampleApprox_def [Fintype m] (H : Matrix m (Fin k) ℝ) (A : Matrix m n ℝ) :
    colSampleApprox H A = H * Hᵀ * A := rfl

@[simp, grind =] theorem colSampleApprox_zero_left [Fintype m] (A : Matrix m n ℝ) :
    colSampleApprox (0 : Matrix m (Fin k) ℝ) A = 0 := by simp [colSampleApprox]

@[simp, grind =] theorem colSampleApprox_zero_right [Fintype m] (H : Matrix m (Fin k) ℝ) :
    colSampleApprox H (0 : Matrix m n ℝ) = 0 := by simp [colSampleApprox]

end Defs

section FrameProperties
variable {m : Type*} [Fintype m] {c k : ℕ}

private lemma diag_mul_inv {σ : Fin k → ℝ} (hσ : ∀ t, 0 < σ t) :
    diagonal σ * diagonal (fun t ↦ (σ t)⁻¹) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
  rw [diagonal_mul_diagonal]
  convert diagonal_one (n := Fin k) (α := ℝ) with t; exact mul_inv_cancel₀ (hσ t).ne'

private lemma diag_inv_mul_sq {σ : Fin k → ℝ} (hσ : ∀ t, 0 < σ t) :
    diagonal (fun t ↦ (σ t)⁻¹) * diagonal (fun t ↦ (σ t) ^ 2) = diagonal σ := by
  rw [diagonal_mul_diagonal]; congr 1; ext t; have := (hσ t).ne'; field_simp

private lemma proj_mul_self {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1) :
    (H * Hᵀ) * (H * Hᵀ) = H * Hᵀ := by
  rw [Matrix.mul_assoc H Hᵀ (H * Hᵀ), ← Matrix.mul_assoc Hᵀ H Hᵀ, hH, Matrix.one_mul]

section
variable (C : Matrix m (Fin c) ℝ) (Y : Matrix (Fin c) (Fin k) ℝ) (σ : Fin k → ℝ)

/-- Action of `Cᵀ` on `H = colSampleLeftFrame C Y σ`: `Cᵀ * H = Y * diagonal σ`. -/
theorem transpose_mul_colSampleLeftFrame (heig : Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2))
    (hσ : ∀ t, 0 < σ t) : Cᵀ * colSampleLeftFrame C Y σ = Y * diagonal σ := by
  rw [colSampleLeftFrame_eq_mul_diagonal, ← Matrix.mul_assoc Cᵀ (C * Y), ← Matrix.mul_assoc Cᵀ C Y,
    heig, Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2; ext t; have := (hσ t).ne'; field_simp

/-- Left eigenvector equation `C * Cᵀ * H = H * diagonal (fun t ↦ (σ t) ^ 2)`. -/
theorem mul_transpose_mul_colSampleLeftFrame (heig : Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2))
    (hσ : ∀ t, 0 < σ t) :
    C * Cᵀ * colSampleLeftFrame C Y σ =
      colSampleLeftFrame C Y σ * diagonal (fun t ↦ (σ t) ^ 2) := by
  rw [Matrix.mul_assoc C Cᵀ, transpose_mul_colSampleLeftFrame C Y σ heig hσ,
    colSampleLeftFrame_eq_mul_diagonal, Matrix.mul_assoc (C * Y), diag_inv_mul_sq hσ,
    Matrix.mul_assoc]

/-- **Orthonormality of lifted left frame:** `Hᵀ * H = 1` under `Yᵀ * Y = 1` and `∀ t, 0 < σ t`. -/
theorem transpose_colSampleLeftFrame_mul_self (hY : Yᵀ * Y = 1)
    (heig : Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2)) (hσ : ∀ t, 0 < σ t) :
    (colSampleLeftFrame C Y σ)ᵀ * colSampleLeftFrame C Y σ = 1 := by
  rw [colSampleLeftFrame_eq_mul_diagonal, transpose_mul, diagonal_transpose, transpose_mul]
  have h1 : Yᵀ * Cᵀ * (C * Y) = diagonal (fun t ↦ (σ t) ^ 2) := by
    rw [Matrix.mul_assoc Yᵀ Cᵀ, ← Matrix.mul_assoc Cᵀ C Y, heig, ← Matrix.mul_assoc, hY,
      Matrix.one_mul]
  have h2 : diagonal (fun t ↦ (σ t)⁻¹) * (Yᵀ * Cᵀ) * (C * Y * diagonal (fun t ↦ (σ t)⁻¹)) =
      diagonal (fun t ↦ (σ t)⁻¹) * (Yᵀ * Cᵀ * (C * Y)) * diagonal (fun t ↦ (σ t)⁻¹) := by
    simp only [Matrix.mul_assoc]
  rw [h2, h1, diag_inv_mul_sq hσ, diag_mul_inv hσ]

/-- Exact Rayleigh quotient matrix `Hᵀ * (C * Cᵀ) * H = diagonal (fun t ↦ (σ t) ^ 2)`. -/
theorem transpose_colSampleLeftFrame_mul_gram_mul_self (hY : Yᵀ * Y = 1)
    (heig : Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2)) (hσ : ∀ t, 0 < σ t) :
    (colSampleLeftFrame C Y σ)ᵀ * (C * Cᵀ) * colSampleLeftFrame C Y σ =
      diagonal (fun t ↦ (σ t) ^ 2) := by
  rw [Matrix.mul_assoc _ (C * Cᵀ), mul_transpose_mul_colSampleLeftFrame C Y σ heig hσ,
    ← Matrix.mul_assoc, transpose_colSampleLeftFrame_mul_self C Y σ hY heig hσ, Matrix.one_mul]

/-- Trace of the projected Gram matrix `Hᵀ * (C * Cᵀ) * H` equals `∑ t, (σ t) ^ 2`. -/
theorem trace_colSampleLeftFrame_gram (hY : Yᵀ * Y = 1)
    (heig : Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2)) (hσ : ∀ t, 0 < σ t) :
    ((colSampleLeftFrame C Y σ)ᵀ * (C * Cᵀ) * colSampleLeftFrame C Y σ).trace =
      ∑ t : Fin k, (σ t) ^ 2 := by
  rw [transpose_colSampleLeftFrame_mul_gram_mul_self C Y σ hY heig hσ, trace_diagonal]

end

/-- Explicit SVD-style factorization of `colSampleApprox H A` for any positive `σ : Fin k → ℝ`. -/
theorem colSampleApprox_eq_svd_form {n : Type*} (H : Matrix m (Fin k) ℝ) (A : Matrix m n ℝ)
    (σ : Fin k → ℝ) (hσ : ∀ t, 0 < σ t) :
    colSampleApprox H A = H * diagonal σ * (Aᵀ * H * diagonal (fun t ↦ (σ t)⁻¹))ᵀ := by
  rw [colSampleApprox_def, transpose_mul, diagonal_transpose, transpose_mul, transpose_transpose]
  calc H * Hᵀ * A = H * (diagonal σ * diagonal (fun t ↦ (σ t)⁻¹)) * Hᵀ * A := by
          rw [diag_mul_inv hσ, Matrix.mul_one]
    _ = H * diagonal σ * (diagonal (fun t ↦ (σ t)⁻¹) * (Hᵀ * A)) := by simp only [Matrix.mul_assoc]

/-- The projected approximation `H * Hᵀ * A` has matrix rank at most `k`. -/
theorem rank_colSampleApprox_le {n : Type*} [Finite n] (H : Matrix m (Fin k) ℝ)
    (A : Matrix m n ℝ) : (colSampleApprox H A).rank ≤ k := by
  classical
  rw [colSampleApprox_def, Matrix.mul_assoc]
  exact (rank_mul_le_left H (Hᵀ * A)).trans ((rank_le_card_width H).trans_eq (Fintype.card_fin k))

private lemma card_le_of_transpose_mul_self_eq_one {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1) :
    k ≤ Fintype.card m := by
  classical
  have h1 : (1 : Matrix (Fin k) (Fin k) ℝ).rank = k := by rw [rank_one, Fintype.card_fin]
  have h2 : (Hᵀ * H).rank ≤ H.rank := rank_mul_le_right Hᵀ H
  rw [hH, h1] at h2; exact h2.trans (rank_le_card_height H)

private lemma trace_proj_mul_eq (H : Matrix m (Fin k) ℝ) (M : Matrix m m ℝ) :
    (H * Hᵀ * M).trace = (Hᵀ * M * H).trace := by
  rw [Matrix.mul_assoc H Hᵀ M, trace_mul_comm H (Hᵀ * M), Matrix.mul_assoc]

section
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sq {n : Type*} [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (sq _).symm

private lemma frobenius_norm_sq_eq_trace_mul_transpose {n : Type*} [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, trace]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [diag_apply, Matrix.mul_apply, transpose_apply, sq]

/-- Squared Frobenius norm of `colSampleApprox H A` equals `(Hᵀ * (A * Aᵀ) * H).trace`. -/
theorem frobenius_norm_colSampleApprox_sq {n : Type*} [Fintype n] {H : Matrix m (Fin k) ℝ}
    (hH : Hᵀ * H = 1) (A : Matrix m n ℝ) :
    ‖colSampleApprox H A‖ ^ 2 = (Hᵀ * (A * Aᵀ) * H).trace := by
  let P : Matrix m m ℝ := H * Hᵀ
  have h1 : P * A * (P * A)ᵀ = P * (A * Aᵀ) * P := by
    rw [transpose_mul, show Pᵀ = P by simp [P]]; simp only [Matrix.mul_assoc]
  rw [frobenius_norm_sq_eq_trace_mul_transpose, colSampleApprox_def]
  change (P * A * (P * A)ᵀ).trace = _
  rw [h1, trace_mul_comm (P * (A * Aᵀ)) P, ← Matrix.mul_assoc, proj_mul_self hH]
  exact trace_proj_mul_eq H (A * Aᵀ)

/-- **Pythagorean residual identity:** `‖A - H * Hᵀ * A‖_F ^ 2 = ‖A‖_F ^ 2 - tr(Hᵀ A Aᵀ H)`. -/
theorem frobenius_norm_sub_proj_sq {n : Type*} [Fintype n] {H : Matrix m (Fin k) ℝ}
    (hH : Hᵀ * H = 1) (A : Matrix m n ℝ) :
    ‖A - H * Hᵀ * A‖ ^ 2 = ‖A‖ ^ 2 - (Hᵀ * (A * Aᵀ) * H).trace := by
  let P : Matrix m m ℝ := H * Hᵀ
  have hexp : (A - P * A) * (A - P * A)ᵀ =
      A * Aᵀ - P * (A * Aᵀ) - A * Aᵀ * P + P * (A * Aᵀ) * P := by
    rw [transpose_sub, transpose_mul, show Pᵀ = P by simp [P], Matrix.mul_sub, Matrix.sub_mul,
      Matrix.sub_mul]; simp only [Matrix.mul_assoc]; abel
  have htr2 : (P * (A * Aᵀ) * P).trace = (P * (A * Aᵀ)).trace := by
    rw [trace_mul_comm (P * (A * Aᵀ)) P, ← Matrix.mul_assoc, proj_mul_self hH]
  rw [frobenius_norm_sq_eq_trace_mul_transpose (A - H * Hᵀ * A),
    frobenius_norm_sq_eq_trace_mul_transpose A]
  change ((A - P * A) * (A - P * A)ᵀ).trace = _
  rw [hexp, trace_add, trace_sub, trace_sub, trace_mul_comm (A * Aᵀ) P, htr2,
    trace_proj_mul_eq H (A * Aᵀ)]; ring

/-- Pythagorean decomposition `‖A‖_F ^ 2 = ‖H * Hᵀ * A‖_F ^ 2 + ‖A - H * Hᵀ * A‖_F ^ 2`. -/
theorem frobenius_norm_sq_eq_proj_add_sub_proj {n : Type*} [Fintype n] {H : Matrix m (Fin k) ℝ}
    (hH : Hᵀ * H = 1) (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ‖colSampleApprox H A‖ ^ 2 + ‖A - colSampleApprox H A‖ ^ 2 := by
  rw [frobenius_norm_colSampleApprox_sq hH A, colSampleApprox_def, frobenius_norm_sub_proj_sq hH A]
  ring

end
end FrameProperties

/-! ### 2. Deterministic Drineas–Kannan–Mahoney perturbation bounds -/

section DeterministicBounds
variable {m n l : Type*} [Fintype m] [Fintype n] [Fintype l]

private lemma self_comp_adjoint_eq_mul_transpose [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℝ) :
    A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin = (A * Aᵀ).toEuclideanLin := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    ← toLpLin_mul_same 2 A Aᵀ]

private lemma colVec_orthonormal {k : ℕ} {U : Matrix m (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    Orthonormal ℝ (fun t : Fin k ↦ WithLp.toLp 2 (fun i : m ↦ U i t)) := by
  rw [orthonormal_iff_ite]; intro s t; rw [EuclideanSpace.inner_eq_star_dotProduct]
  have he := congr_fun₂ hU s t; rw [Matrix.mul_apply, Matrix.one_apply] at he
  simpa only [transpose_apply, dotProduct, star_trivial] using
    (Finset.sum_congr rfl fun i _ ↦ mul_comm (U i t) (U i s)).trans he

private lemma frame_weights_props {k : ℕ} {U : Matrix m (Fin k) ℝ} (hU : Uᵀ * U = 1)
    (b : OrthonormalBasis (Fin (Fintype.card m)) ℝ (EuclideanSpace ℝ m)) :
    let w : Fin (Fintype.card m) → ℝ := fun j ↦
      ∑ t : Fin k, ⟪b j, WithLp.toLp 2 (fun i : m ↦ U i t)⟫_ℝ ^ 2
    (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≤ 1) ∧ ∑ j : Fin (Fintype.card m), w j = k := by
  have horth := colVec_orthonormal hU
  refine ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, fun j ↦ ?_, ?_⟩
  · have hb := horth.sum_inner_products_le (s := Finset.univ) (b j)
    rw [b.norm_eq_one j, one_pow] at hb
    exact (Finset.sum_congr rfl fun t _ ↦ by
      rw [Real.norm_eq_abs, sq_abs, real_inner_comm]).trans_le hb
  · rw [Finset.sum_comm]
    have h1 : ∀ t : Fin k, ∑ j, ⟪b j, WithLp.toLp 2 (fun i ↦ U i t)⟫_ℝ ^ 2 = 1 := fun t ↦ by
      have hp := b.sum_sq_norm_inner_right (WithLp.toLp 2 (fun i ↦ U i t))
      simp only [Real.norm_eq_abs, sq_abs, horth.1 t, one_pow] at hp; exact hp
    simp [h1]

private lemma trace_gram_eq_eigen_sum [DecidableEq l] (C : Matrix m l ℝ) {k : ℕ}
    (U : Matrix m (Fin k) ℝ) :
    let hS := C.toEuclideanLin.isSymmetric_self_comp_adjoint
    let hm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
    (Uᵀ * (C * Cᵀ) * U).trace =
      ∑ j : Fin (Fintype.card m), hS.eigenvalues hm j *
        ∑ t : Fin k, ⟪hS.eigenvectorBasis hm j, WithLp.toLp 2 (fun i : m ↦ U i t)⟫_ℝ ^ 2 := by
  classical
  intro hS hm; let b := hS.eigenvectorBasis hm
  let u : Fin k → EuclideanSpace ℝ m := fun t ↦ WithLp.toLp 2 (fun i : m ↦ U i t)
  have htr : (Uᵀ * (C * Cᵀ) * U).trace = ∑ t : Fin k, ⟪u t, (C * Cᵀ).toEuclideanLin (u t)⟫_ℝ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [diag_apply, PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply',
      conj_trivial, mulVec, dotProduct, Matrix.mul_apply, transpose_apply, u, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hterm (t : Fin k) : ⟪u t, (C * Cᵀ).toEuclideanLin (u t)⟫_ℝ =
      ∑ j : Fin (Fintype.card m), hS.eigenvalues hm j * ⟪b j, u t⟫_ℝ ^ 2 := by
    rw [← self_comp_adjoint_eq_mul_transpose C]; conv_lhs => rhs; rw [(b.sum_repr' (u t)).symm]
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, hS.apply_eigenvectorBasis hm j, inner_smul_right, inner_smul_right,
      real_inner_comm (u t) (b j)]
    dsimp only [b]; simp only [RCLike.ofReal_real_eq_id, id_eq]; ring
  rw [htr]; simp_rw [hterm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

private lemma ky_fan_le {d k : ℕ} (hk : k ≤ d) (lam w : Fin d → ℝ) (hanti : Antitone lam)
    (hw_nn : ∀ j, 0 ≤ w j) (hw_le : ∀ j, w j ≤ 1) (hw_sum : ∑ j : Fin d, w j = k) :
    ∑ j : Fin d, lam j * w j ≤ ∑ t : Fin k, lam (Fin.castLE hk t) := by
  rcases hk.eq_or_lt with rfl | hk_lt
  · have hw1 (j : Fin k) : w j = 1 := by
      by_contra hne
      have hlt := Finset.sum_lt_sum (fun i _ ↦ hw_le i)
        ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hw_le j) hne⟩
      simp [hw_sum] at hlt
    simp [hw1]
  · let μ := lam ⟨k, hk_lt⟩
    let s₁ := Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k)
    let s₂ := Finset.univ.filter (fun j : Fin d ↦ k ≤ (j : ℕ))
    have hc : s₂ = s₁ᶜ := by ext j; simp [s₁, s₂, not_lt]
    have hcard : (s₁.card : ℝ) = k := by
      exact_mod_cast (by rw [Fin.card_filter_val_lt, min_eq_right hk] : s₁.card = k)
    have htop : ∑ t : Fin k, lam (Fin.castLE hk t) = ∑ j ∈ s₁, lam j :=
      Finset.sum_nbij (Fin.castLE hk) (fun _ _ ↦ by simp [s₁])
        (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)
        (fun j hj ↦ ⟨⟨j, by simpa [s₁] using hj⟩, Finset.mem_univ _, by ext; rfl⟩) (fun _ _ ↦ rfl)
    have hμw : μ * ∑ j ∈ s₁, w j + μ * ∑ j ∈ s₂, w j = μ * k := by
      rw [← mul_add, hc, Finset.sum_add_sum_compl, hw_sum]
    have hlw : ∑ j ∈ s₁, lam j * w j + ∑ j ∈ s₂, lam j * w j = ∑ j, lam j * w j := by
      rw [hc, Finset.sum_add_sum_compl]
    have h1 : 0 ≤ ∑ j ∈ s₁, (lam j - μ) * (1 - w j) := Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (sub_nonneg.mpr (hanti (show j ≤ ⟨k, hk_lt⟩ from le_of_lt (Finset.mem_filter.mp hj).2)))
      (sub_nonneg.mpr (hw_le j))
    have h2 : 0 ≤ ∑ j ∈ s₂, (μ - lam j) * w j := Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (sub_nonneg.mpr (hanti (show (⟨k, hk_lt⟩ : Fin d) ≤ j from (Finset.mem_filter.mp hj).2)))
      (hw_nn j)
    have e1 : ∑ j ∈ s₁, (lam j - μ) * (1 - w j) =
        ∑ j ∈ s₁, lam j - ∑ j ∈ s₁, lam j * w j - μ * (s₁.card : ℝ) + μ * ∑ j ∈ s₁, w j := by
      simp only [sub_mul, mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    have e2 : ∑ j ∈ s₂, (μ - lam j) * w j = μ * ∑ j ∈ s₂, w j - ∑ j ∈ s₂, lam j * w j := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [htop]; rw [hcard] at e1; linarith [h1, h2, e1, e2]

/-- **Ky Fan trace upper bound:** `(Uᵀ * (C * Cᵀ) * U).trace ≤ ∑ t : Fin k, σ_t(C) ^ 2`. -/
theorem trace_transpose_mul_gram_mul_le_sum_sq_singularValues [DecidableEq l] {k : ℕ}
    (C : Matrix m l ℝ) {U : Matrix m (Fin k) ℝ} (hU : Uᵀ * U = 1) :
    (Uᵀ * (C * Cᵀ) * U).trace ≤ ∑ t : Fin k, ((toEuclideanLin C).singularValues t) ^ 2 := by
  classical
  have hk : k ≤ Fintype.card m := card_le_of_transpose_mul_self_eq_one hU
  let hS := C.toEuclideanLin.isSymmetric_self_comp_adjoint
  let hm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  obtain ⟨hw_nn, hw_le, hw_sum⟩ := frame_weights_props hU (hS.eigenvectorBasis hm)
  have htop : ∑ t : Fin k, ((toEuclideanLin C).singularValues t) ^ 2 =
      ∑ t : Fin k, hS.eigenvalues hm (Fin.castLE hk t) := Finset.sum_congr rfl fun t _ ↦
    C.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hm
      (lt_of_lt_of_le t.isLt hk)
  rw [trace_gram_eq_eigen_sum C U, htop]
  exact ky_fan_le hk (hS.eigenvalues hm) _ (hS.eigenvalues_antitone hm) hw_nn hw_le hw_sum

section
open scoped Matrix.Norms.Frobenius

private lemma abs_trace_transpose_mul_mul_le {k : ℕ} {Q : Matrix m (Fin k) ℝ} (hQ : Qᵀ * Q = 1)
    (E : Matrix m m ℝ) : |(Qᵀ * E * Q).trace| ≤ Real.sqrt (k : ℝ) * ‖E‖ := by
  have hsq : ‖Q * Qᵀ‖ ^ 2 = (k : ℝ) := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose, transpose_mul, transpose_transpose,
      proj_mul_self hQ, trace_mul_comm Q Qᵀ, hQ, trace_one, Fintype.card_fin]
  have htr : (Qᵀ * E * Q).trace = ⟪Q * Qᵀ, E⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_transpose, trace_proj_mul_eq Q E]
  rw [htr, ← (by rw [← Real.sqrt_sq (norm_nonneg _), hsq] : ‖Q * Qᵀ‖ = Real.sqrt (k : ℝ))]
  exact abs_real_inner_le_norm (Q * Qᵀ) E

/-- **DKM Frobenius bound:** `‖A - H Hᵀ A‖_F² ≤ ‖A - U Uᵀ A‖_F² + 2√k ‖A Aᵀ - C Cᵀ‖_F`. -/
theorem frobenius_norm_sub_proj_sq_le_add_two_sqrt {k : ℕ} (A : Matrix m n ℝ) (C : Matrix m l ℝ)
    {H U : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1) (hU : Uᵀ * U = 1)
    (htrace : (Uᵀ * (C * Cᵀ) * U).trace ≤ (Hᵀ * (C * Cᵀ) * H).trace) :
    ‖A - H * Hᵀ * A‖ ^ 2 ≤ ‖A - U * Uᵀ * A‖ ^ 2 + 2 * Real.sqrt (k : ℝ) * ‖A * Aᵀ - C * Cᵀ‖ := by
  rw [frobenius_norm_sub_proj_sq hH A, frobenius_norm_sub_proj_sq hU A]
  set E : Matrix m m ℝ := A * Aᵀ - C * Cᵀ
  have hsplit (Q : Matrix m (Fin k) ℝ) :
      (Qᵀ * (A * Aᵀ) * Q).trace = (Qᵀ * (C * Cᵀ) * Q).trace + (Qᵀ * E * Q).trace := by
    rw [← trace_add, ← Matrix.add_mul, ← Matrix.mul_add]; simp [E]
  have hEU := (le_abs_self _).trans (abs_trace_transpose_mul_mul_le hU E)
  have hEH := (neg_le_abs _).trans (abs_trace_transpose_mul_mul_le hH E)
  rw [hsplit U, hsplit H]; linarith

private lemma exists_top_left_singular_frame [DecidableEq n] {k : ℕ} (A : Matrix m n ℝ)
    (hk : k ≤ Fintype.card m) :
    ∃ U : Matrix m (Fin k) ℝ, Uᵀ * U = 1 ∧ ‖A - U * Uᵀ * A‖ ^ 2 = ‖A - A.truncatedSVD k‖ ^ 2 := by
  classical
  let hS := A.toEuclideanLin.isSymmetric_self_comp_adjoint
  let hm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
  let b := hS.eigenvectorBasis hm
  let U : Matrix m (Fin k) ℝ := Matrix.of fun i t ↦ (b (Fin.castLE hk t)).ofLp i
  have hU : Uᵀ * U = 1 := by
    ext s t; rw [Matrix.mul_apply, Matrix.one_apply]
    have horth := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hk s) (Fin.castLE hk t)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [dotProduct, star_trivial, Fin.castLE_inj] at horth
    simpa only [transpose_apply, U, of_apply] using (Finset.sum_congr rfl fun i _ ↦
      mul_comm ((b (Fin.castLE hk s)).ofLp i) ((b (Fin.castLE hk t)).ofLp i)).trans horth
  refine ⟨U, hU, ?_⟩
  rw [frobenius_norm_sub_proj_sq hU A, A.frobenius_norm_sub_truncatedSVD_sq k]
  let σA := (toEuclideanLin A).singularValues
  have heig : (A * Aᵀ) * U = U * diagonal (fun t : Fin k ↦ (σA t) ^ 2) := by
    ext i t; rw [mul_diagonal, Matrix.mul_apply]
    have hval := congrArg (fun v : EuclideanSpace ℝ m ↦ v.ofLp i)
      ((LinearMap.congr_fun (self_comp_adjoint_eq_mul_transpose A) (b (Fin.castLE hk t))).symm.trans
        (hS.apply_eigenvectorBasis hm (Fin.castLE hk t)))
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at hval
    rw [show hS.eigenvalues hm (Fin.castLE hk t) = (σA t) ^ 2 from
      (A.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hm
        (lt_of_lt_of_le t.isLt hk)).symm] at hval
    simpa only [U, of_apply, b] using hval.trans (mul_comm _ _)
  have hU_tr : (Uᵀ * (A * Aᵀ) * U).trace = ∑ t : Fin k, (σA t) ^ 2 := by
    rw [Matrix.mul_assoc, heig, ← Matrix.mul_assoc, hU, Matrix.one_mul, trace_diagonal]
  let d := min (Fintype.card n) (Fintype.card m)
  have hA_sq : ‖A‖ ^ 2 = ∑ j : Fin d, (σA j) ^ 2 := by
    simpa only [truncatedSVD_zero, sub_zero, Nat.zero_le, Finset.filter_true] using
      A.frobenius_norm_sub_truncatedSVD_sq 0
  let sLT := Finset.univ.filter (fun j : Fin d ↦ (j : ℕ) < k)
  have hhead : ∑ t : Fin k, (σA t) ^ 2 = ∑ j ∈ sLT, (σA j) ^ 2 := by
    refine Finset.sum_bij_ne_zero (fun t _ ht ↦ ⟨t, ?_⟩) (fun _ _ _ ↦ by simp [sLT])
      (fun _ _ _ _ _ _ h ↦ by ext; simpa using congrArg Fin.val h)
      (fun j hj hne ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, hne, by ext; rfl⟩)
      (fun _ _ _ ↦ rfl)
    refine lt_min (lt_of_not_ge fun hge ↦ ht ?_) (lt_of_lt_of_le t.isLt hk)
    rw [show σA t = 0 by
      rw [show σA t = (toEuclideanLin A).singularValues t from rfl,
        LinearMap.singularValues_eq_zero_iff_le_finrank_range]
      exact (LinearMap.finrank_range_le _).trans (finrank_euclideanSpace.trans_le hge),
      zero_pow two_ne_zero]
  rw [hA_sq, hU_tr, hhead, show Finset.univ.filter (fun j : Fin d ↦ k ≤ (j : ℕ)) = sLTᶜ by
    ext j; simp [sLT, not_lt]]
  linarith [Finset.sum_add_sum_compl sLT (fun j : Fin d ↦ (σA j) ^ 2)]

/-- **Frobenius perturbation bound relative to `Matrix.truncatedSVD A k`.** -/
theorem frobenius_norm_sub_proj_sq_le_truncatedSVD [DecidableEq n] {k : ℕ}
    (A : Matrix m n ℝ) (C : Matrix m l ℝ) {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1)
    (htop : ∀ U : Matrix m (Fin k) ℝ, Uᵀ * U = 1 →
      (Uᵀ * (C * Cᵀ) * U).trace ≤ (Hᵀ * (C * Cᵀ) * H).trace) :
    ‖A - H * Hᵀ * A‖ ^ 2 ≤
      ‖A - A.truncatedSVD k‖ ^ 2 + 2 * Real.sqrt (k : ℝ) * ‖A * Aᵀ - C * Cᵀ‖ := by
  obtain ⟨U, hU, hU_eq⟩ :=
    exists_top_left_singular_frame A (card_le_of_transpose_mul_self_eq_one hH)
  rw [← hU_eq]; exact frobenius_norm_sub_proj_sq_le_add_two_sqrt A C hH hU (htop U hU)

/-- **Frobenius perturbation bound from top-`k` singular-value trace capture.** -/
theorem frobenius_norm_sub_proj_sq_le_truncatedSVD_of_trace_ge [DecidableEq n] [DecidableEq l]
    {k : ℕ} (A : Matrix m n ℝ) (C : Matrix m l ℝ) {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1)
    (htr : ∑ t : Fin k, ((toEuclideanLin C).singularValues t) ^ 2 ≤
      (Hᵀ * (C * Cᵀ) * H).trace) :
    ‖A - H * Hᵀ * A‖ ^ 2 ≤
      ‖A - A.truncatedSVD k‖ ^ 2 + 2 * Real.sqrt (k : ℝ) * ‖A * Aᵀ - C * Cᵀ‖ :=
  frobenius_norm_sub_proj_sq_le_truncatedSVD A C hH fun _ hU ↦
    (trace_transpose_mul_gram_mul_le_sum_sq_singularValues C hU).trans htr

/-- **Comparison against arbitrary rank-at-most-`k` matrices `D`.** -/
theorem frobenius_norm_sub_proj_sq_le_of_rank_le {k : ℕ} (A : Matrix m n ℝ) (C : Matrix m l ℝ)
    {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1)
    (htop : ∀ U : Matrix m (Fin k) ℝ, Uᵀ * U = 1 →
      (Uᵀ * (C * Cᵀ) * U).trace ≤ (Hᵀ * (C * Cᵀ) * H).trace)
    {D : Matrix m n ℝ} (hD : D.rank ≤ k) :
    ‖A - H * Hᵀ * A‖ ^ 2 ≤ ‖A - D‖ ^ 2 + 2 * Real.sqrt (k : ℝ) * ‖A * Aᵀ - C * Cᵀ‖ := by
  classical
  have hopt : ‖A - A.truncatedSVD k‖ ^ 2 ≤ ‖A - D‖ ^ 2 := by
    rw [A.frobenius_norm_sub_truncatedSVD_sq k]
    exact sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le A hD
  exact (frobenius_norm_sub_proj_sq_le_truncatedSVD A C hH htop).trans (by linarith)

end

section
open scoped Matrix.Norms.L2Operator
variable [DecidableEq m] [DecidableEq n] [DecidableEq l]

private lemma l2OpNorm_mul_transpose_self (B : Matrix m n ℝ) : ‖B * Bᵀ‖ = ‖B‖ ^ 2 := by
  have h := l2_opNorm_conjTranspose_mul_self Bᵀ
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at h
  rw [h, show ‖Bᵀ‖ = ‖B‖ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose B, sq]

private lemma l2OpNorm_one_sub_proj_le_one {k : ℕ} {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1) :
    ‖(1 : Matrix m m ℝ) - H * Hᵀ‖ ≤ 1 := by
  let Q : Matrix m m ℝ := 1 - H * Hᵀ
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      proj_mul_self hH]; abel
  have hsq : ‖Q‖ * ‖Q‖ = ‖Q‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self Q, conjTranspose_eq_transpose_of_trivial,
      show Qᵀ = Q by simp [Q], hQQ]
  nlinarith [norm_nonneg Q]

/-- **Spectral projection transfer:** `‖A - H Hᵀ A‖_2² ≤ ‖C - H Hᵀ C‖_2² + ‖A Aᵀ - C Cᵀ‖_2`. -/
theorem l2OpNorm_sub_proj_sq_le_add {k : ℕ} (A : Matrix m n ℝ) (C : Matrix m l ℝ)
    {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1) :
    ‖A - H * Hᵀ * A‖ ^ 2 ≤ ‖C - H * Hᵀ * C‖ ^ 2 + ‖A * Aᵀ - C * Cᵀ‖ := by
  let Q : Matrix m m ℝ := 1 - H * Hᵀ
  have hQ : ‖Q‖ ≤ 1 := l2OpNorm_one_sub_proj_le_one hH
  have hsub : ‖Q * (A * Aᵀ - C * Cᵀ) * Q‖ ≤ ‖A * Aᵀ - C * Cᵀ‖ := by
    have h1 := (l2_opNorm_mul (Q * (A * Aᵀ - C * Cᵀ)) Q).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_mul Q _) (norm_nonneg Q))
    nlinarith [mul_le_mul (mul_le_mul_of_nonneg_right hQ (norm_nonneg (A * Aᵀ - C * Cᵀ)))
      hQ (norm_nonneg Q) (by positivity)]
  have hA : ‖A - H * Hᵀ * A‖ ^ 2 = ‖Q * (A * Aᵀ) * Q‖ := by
    rw [show A - H * Hᵀ * A = Q * A by simp [Q, Matrix.sub_mul], ← l2OpNorm_mul_transpose_self,
      transpose_mul, show Qᵀ = Q by simp [Q]]; simp only [Matrix.mul_assoc]
  have hC : ‖C - H * Hᵀ * C‖ ^ 2 = ‖Q * (C * Cᵀ) * Q‖ := by
    rw [show C - H * Hᵀ * C = Q * C by simp [Q, Matrix.sub_mul], ← l2OpNorm_mul_transpose_self,
      transpose_mul, show Qᵀ = Q by simp [Q]]; simp only [Matrix.mul_assoc]
  rw [hA, hC, show Q * (A * Aᵀ) * Q = Q * (C * Cᵀ) * Q + Q * (A * Aᵀ - C * Cᵀ) * Q by
    rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Weyl singular-value-squared bound:** `σ_k(C) ^ 2 ≤ σ_k(A) ^ 2 + ‖A * Aᵀ - C * Cᵀ‖_2`. -/
theorem sq_singularValues_le_add_l2OpNorm_gram_sub (A : Matrix m n ℝ) (C : Matrix m l ℝ) (k : ℕ) :
    ((toEuclideanLin C).singularValues k) ^ 2 ≤
      ((toEuclideanLin A).singularValues k) ^ 2 + ‖A * Aᵀ - C * Cᵀ‖ := by
  by_cases hk : k < Fintype.card m
  · let hm : Module.finrank ℝ (EuclideanSpace ℝ m) = Fintype.card m := finrank_euclideanSpace
    rw [A.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hm hk,
      C.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint hm hk]
    have hweyl := LinearMap.IsSymmetric.abs_eigenvalues_sub_le_opNorm
      A.toEuclideanLin.isSymmetric_self_comp_adjoint
      C.toEuclideanLin.isSymmetric_self_comp_adjoint hm ⟨k, hk⟩
    have hdiff : LinearMap.toContinuousLinearMap
        (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin -
          C.toEuclideanLin ∘ₗ LinearMap.adjoint C.toEuclideanLin) =
        (toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A * Aᵀ - C * Cᵀ) := by
      ext x; rw [LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply,
        self_comp_adjoint_eq_mul_transpose A, self_comp_adjoint_eq_mul_transpose C]; simp [map_sub]
    rw [hdiff, ← l2_opNorm_def, abs_le] at hweyl; linarith
  · rw [LinearMap.singularValues_of_finrank_le_right _
      (by rw [finrank_euclideanSpace]; exact le_of_not_gt hk), zero_pow two_ne_zero]; positivity

/-- **Deterministic DKM spectral bound:** `‖A - H Hᵀ A‖_2² ≤ ‖A - A_k‖_2² + 2 ‖A Aᵀ - C Cᵀ‖_2`. -/
theorem l2OpNorm_sub_proj_sq_le {k : ℕ} (A : Matrix m n ℝ) (C : Matrix m l ℝ)
    {H : Matrix m (Fin k) ℝ} (hH : Hᵀ * H = 1) (hC : ‖C - H * Hᵀ * C‖ ≤ ‖C - C.truncatedSVD k‖) :
    ‖A - H * Hᵀ * A‖ ^ 2 ≤ ‖A - A.truncatedSVD k‖ ^ 2 + 2 * ‖A * Aᵀ - C * Cᵀ‖ := by
  have h1 := l2OpNorm_sub_proj_sq_le_add A C hH
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hC 2
  have h3 := sq_singularValues_le_add_l2OpNorm_gram_sub A C k
  rw [← A.l2_opNorm_sub_truncatedSVD k, ← C.l2_opNorm_sub_truncatedSVD k] at h3; linarith

end
end DeterministicBounds

/-! ### 3. Discrete column-sampling expectation, unbiasedness, variance, and sample existence -/

section SamplingWeight
variable {n : Type*} {c : ℕ}

/-- Product sampling weight `∏ t : Fin c, p (idx t)` of `c` i.i.d. column draws. -/
def colSampleWeight (p : n → ℝ) (idx : Fin c → n) : ℝ := ∏ t : Fin c, p (idx t)

/-- Definitional formula for `Matrix.colSampleWeight`. -/
theorem colSampleWeight_def (p : n → ℝ) (idx : Fin c → n) :
    colSampleWeight p idx = ∏ t : Fin c, p (idx t) := rfl

/-- Product sampling weights are nonnegative when `∀ j, 0 ≤ p j`. -/
theorem colSampleWeight_nonneg {p : n → ℝ} (hp : ∀ j : n, 0 ≤ p j) (idx : Fin c → n) :
    0 ≤ colSampleWeight p idx := Finset.prod_nonneg fun t _ ↦ hp (idx t)

/-- Product sampling weights are strictly positive when `∀ j, 0 < p j`. -/
theorem colSampleWeight_pos {p : n → ℝ} (hp : ∀ j : n, 0 < p j) (idx : Fin c → n) :
    0 < colSampleWeight p idx := Finset.prod_pos fun t _ ↦ hp (idx t)

end SamplingWeight

section SamplingExpectation
variable {n : Type*} [Fintype n] {c : ℕ}

/-- Sum of all product sampling weights over `Fin c → n` equals `(∑ j, p j) ^ c`. -/
theorem sum_colSampleWeight (p : n → ℝ) :
    ∑ idx : Fin c → n, colSampleWeight p idx = (∑ j : n, p j) ^ c := by
  classical
  simpa [colSampleWeight] using (Fintype.prod_sum fun (_ : Fin c) (j : n) ↦ p j).symm

/-- For a probability distribution (`∑ j, p j = 1`), the product weights sum to `1`. -/
theorem sum_colSampleWeight_eq_one {p : n → ℝ} (hsum : ∑ j : n, p j = 1) :
    ∑ idx : Fin c → n, colSampleWeight p idx = 1 := by rw [sum_colSampleWeight, hsum, one_pow]

/-- Discrete expectation `∑ idx : Fin c → n, colSampleWeight p idx * f idx`. -/
def colSampleExpect (p : n → ℝ) (f : (Fin c → n) → ℝ) : ℝ :=
  ∑ idx : Fin c → n, colSampleWeight p idx * f idx

/-- Definitional formula for `Matrix.colSampleExpect`. -/
theorem colSampleExpect_def (p : n → ℝ) (f : (Fin c → n) → ℝ) :
    colSampleExpect p f = ∑ idx : Fin c → n, colSampleWeight p idx * f idx := rfl

@[simp, grind =] theorem colSampleExpect_zero (p : n → ℝ) :
    colSampleExpect p (fun _ : Fin c → n ↦ (0 : ℝ)) = 0 := by simp [colSampleExpect]

/-- Expectation of a constant function under `colSampleExpect`. -/
theorem colSampleExpect_const (p : n → ℝ) (a : ℝ) :
    colSampleExpect p (fun _ : Fin c → n ↦ a) = (∑ j : n, p j) ^ c * a := by
  rw [colSampleExpect_def, ← Finset.sum_mul, sum_colSampleWeight]

/-- Expectation of a constant function when `∑ j, p j = 1`. -/
theorem colSampleExpect_const_of_sum_eq_one {p : n → ℝ} (hsum : ∑ j : n, p j = 1) (a : ℝ) :
    colSampleExpect p (fun _ : Fin c → n ↦ a) = a := by
  rw [colSampleExpect_const, hsum, one_pow, one_mul]

/-- Additivity of `Matrix.colSampleExpect`. -/
theorem colSampleExpect_add (p : n → ℝ) (f g : (Fin c → n) → ℝ) :
    colSampleExpect p (fun idx ↦ f idx + g idx) = colSampleExpect p f + colSampleExpect p g := by
  simp only [colSampleExpect_def, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `Matrix.colSampleExpect`. -/
theorem colSampleExpect_sub (p : n → ℝ) (f g : (Fin c → n) → ℝ) :
    colSampleExpect p (fun idx ↦ f idx - g idx) = colSampleExpect p f - colSampleExpect p g := by
  simp only [colSampleExpect_def, mul_sub, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `Matrix.colSampleExpect`. -/
theorem colSampleExpect_const_mul (p : n → ℝ) (a : ℝ) (f : (Fin c → n) → ℝ) :
    colSampleExpect p (fun idx ↦ a * f idx) = a * colSampleExpect p f := by
  rw [colSampleExpect_def, colSampleExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Finite-sum linearity of `Matrix.colSampleExpect`. -/
theorem colSampleExpect_sum {ι : Type*} (p : n → ℝ) (s : Finset ι) (F : ι → (Fin c → n) → ℝ) :
    colSampleExpect p (fun idx ↦ ∑ i ∈ s, F i idx) = ∑ i ∈ s, colSampleExpect p (F i) := by
  simp only [colSampleExpect_def, Finset.mul_sum]; exact Finset.sum_comm

/-- Nonnegativity of `Matrix.colSampleExpect` under nonnegative weights and integrand. -/
theorem colSampleExpect_nonneg {p : n → ℝ} (hp : ∀ j : n, 0 ≤ p j) {f : (Fin c → n) → ℝ}
    (hf : ∀ idx, 0 ≤ f idx) : 0 ≤ colSampleExpect p f :=
  Finset.sum_nonneg fun idx _ ↦ mul_nonneg (colSampleWeight_nonneg hp idx) (hf idx)

/-- Monotonicity of `Matrix.colSampleExpect` under nonnegative weights. -/
theorem colSampleExpect_mono {p : n → ℝ} (hp : ∀ j : n, 0 ≤ p j) {f g : (Fin c → n) → ℝ}
    (hfg : ∀ idx, f idx ≤ g idx) : colSampleExpect p f ≤ colSampleExpect p g :=
  Finset.sum_le_sum fun idx _ ↦ mul_le_mul_of_nonneg_left (hfg idx) (colSampleWeight_nonneg hp idx)

private lemma colSampleExpect_prod (p : n → ℝ) (g : Fin c → n → ℝ) :
    colSampleExpect p (fun idx ↦ ∏ u : Fin c, g u (idx u)) =
      ∏ u : Fin c, ∑ j : n, p j * g u j := by
  classical
  simpa only [colSampleExpect_def, colSampleWeight_def, ← Finset.prod_mul_distrib] using
    (Fintype.prod_sum fun u j ↦ p j * g u j).symm

private lemma prod_two {s t : Fin c} (hst : s ≠ t) {f : Fin c → ℝ}
    (hf : ∀ u, u ≠ s → u ≠ t → f u = 1) : ∏ u : Fin c, f u = f s * f t := by
  classical
  have ht : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ s),
    ← Finset.mul_prod_erase (Finset.univ.erase s) f ht,
    Finset.prod_eq_one fun u hu ↦
      hf u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)) (Finset.ne_of_mem_erase hu),
    mul_one]

/-- Single-coordinate marginalization: under `∑ j, p j = 1`, `E[g (idx t)] = ∑ j, p j * g j`. -/
theorem colSampleExpect_coord {p : n → ℝ} (hsum : ∑ j : n, p j = 1) (t : Fin c) (g : n → ℝ) :
    colSampleExpect p (fun idx : Fin c → n ↦ g (idx t)) = ∑ j : n, p j * g j := by
  classical
  let G : Fin c → n → ℝ := fun u j ↦ if u = t then g j else 1
  rw [show colSampleExpect p (fun idx ↦ g (idx t)) =
      colSampleExpect p (fun idx ↦ ∏ u, G u (idx u)) from
    Finset.sum_congr rfl fun idx _ ↦ by simp [G], colSampleExpect_prod]
  rw [Finset.prod_eq_single t (fun u _ hu ↦ by simp [G, hu, hsum]) (by simp)]; simp [G]

/-- Two-coordinate marginalization for distinct draws `s ≠ t`. -/
theorem colSampleExpect_coord_mul {p : n → ℝ} (hsum : ∑ j : n, p j = 1) {s t : Fin c}
    (hst : s ≠ t) (g h : n → ℝ) :
    colSampleExpect p (fun idx : Fin c → n ↦ g (idx s) * h (idx t)) =
      (∑ j : n, p j * g j) * (∑ j : n, p j * h j) := by
  classical
  let G : Fin c → n → ℝ := fun u j ↦ if u = s then g j else if u = t then h j else 1
  rw [show colSampleExpect p (fun idx ↦ g (idx s) * h (idx t)) =
      colSampleExpect p (fun idx ↦ ∏ u, G u (idx u)) from Finset.sum_congr rfl fun idx _ ↦ by
        dsimp only
        rw [prod_two hst (fun u hus hut ↦ by simp [G, hus, hut])]; simp [G, hst.symm],
    colSampleExpect_prod, prod_two hst (fun u hus hut ↦ by simp [G, hus, hut, hsum])]
  simp [G, hst.symm]

/-- **Cauchy–Schwarz / second-moment inequality:** `(E[f]) ^ 2 ≤ E[f ^ 2]`. -/
theorem colSampleExpect_sq_le {p : n → ℝ} (hp : ∀ j : n, 0 ≤ p j) (hsum : ∑ j : n, p j = 1)
    (f : (Fin c → n) → ℝ) :
    (colSampleExpect p f) ^ 2 ≤ colSampleExpect p (fun idx ↦ (f idx) ^ 2) := by
  let w (idx : Fin c → n) := colSampleWeight p idx
  have hnn (idx) : 0 ≤ w idx := colSampleWeight_nonneg hp idx
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin c → n))
    (fun idx ↦ Real.sqrt (w idx)) (fun idx ↦ Real.sqrt (w idx) * f idx)
  rw [show ∑ idx, Real.sqrt (w idx) * (Real.sqrt (w idx) * f idx) = colSampleExpect p f from
      Finset.sum_congr rfl fun idx _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hnn idx)],
    show ∑ idx, (Real.sqrt (w idx)) ^ 2 = 1 by
      simp_rw [Real.sq_sqrt (hnn _)]; exact sum_colSampleWeight_eq_one hsum,
    show ∑ idx, (Real.sqrt (w idx) * f idx) ^ 2 = colSampleExpect p (fun idx ↦ (f idx) ^ 2) from
      Finset.sum_congr rfl fun idx _ ↦ by rw [mul_pow, Real.sq_sqrt (hnn idx)],
    one_mul] at hcs
  exact hcs

/-- **Jensen's inequality for `Real.sqrt`:** `E[√g] ≤ √(E[g])` for nonnegative `g`. -/
theorem colSampleExpect_sqrt_le {p : n → ℝ} (hp : ∀ j : n, 0 ≤ p j) (hsum : ∑ j : n, p j = 1)
    {g : (Fin c → n) → ℝ} (hg : ∀ idx, 0 ≤ g idx) :
    colSampleExpect p (fun idx ↦ Real.sqrt (g idx)) ≤ Real.sqrt (colSampleExpect p g) := by
  have hsq := colSampleExpect_sq_le hp hsum (fun idx ↦ Real.sqrt (g idx))
  rw [show colSampleExpect p (fun idx ↦ (Real.sqrt (g idx)) ^ 2) = colSampleExpect p g from
    Finset.sum_congr rfl fun idx _ ↦ by dsimp only; rw [Real.sq_sqrt (hg idx)]] at hsq
  exact Real.le_sqrt_of_sq_le hsq

/-- **Pigeonhole sample existence:** `∃ idx, f idx ≤ colSampleExpect p f`. -/
theorem exists_le_colSampleExpect {p : n → ℝ} (hp : ∀ j : n, 0 ≤ p j) (hsum : ∑ j : n, p j = 1)
    (f : (Fin c → n) → ℝ) : ∃ idx : Fin c → n, f idx ≤ colSampleExpect p f := by
  by_contra h; push Not at h
  have ⟨idx₀, hidx₀⟩ : ∃ idx₀ : Fin c → n, 0 < colSampleWeight p idx₀ := by
    by_contra hall; push Not at hall
    linarith [sum_colSampleWeight_eq_one (c := c) hsum, Finset.sum_eq_zero (s := Finset.univ)
      fun idx _ ↦ le_antisymm (hall idx) (colSampleWeight_nonneg hp idx)]
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (fun idx _ ↦ mul_le_mul_of_nonneg_left (h idx).le (colSampleWeight_nonneg hp idx))
    ⟨idx₀, Finset.mem_univ idx₀, mul_lt_mul_of_pos_left (h idx₀) hidx₀⟩
  change colSampleExpect p (fun _ ↦ colSampleExpect p f) < colSampleExpect p f at hlt
  rw [colSampleExpect_const_of_sum_eq_one hsum] at hlt; exact lt_irrefl _ hlt

/-- **Markov's inequality:** total weight of samples with `t ≤ f idx` is at most `E[f] / t`. -/
theorem colSampleExpect_markov {p : n → ℝ} (hp : ∀ j : n, 0 ≤ p j) {f : (Fin c → n) → ℝ}
    (hf : ∀ idx, 0 ≤ f idx) {t : ℝ} (ht : 0 < t) :
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin c → n ↦ t ≤ f idx), colSampleWeight p idx ≤
      colSampleExpect p f / t := by
  classical
  rw [le_div_iff₀ ht, Finset.sum_mul]
  exact (Finset.sum_le_sum fun idx hidx ↦
    mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hidx).2 (colSampleWeight_nonneg hp idx)).trans
    (Finset.sum_le_univ_sum_of_nonneg fun idx ↦ mul_nonneg (colSampleWeight_nonneg hp idx) (hf idx))

/-- **Unbiasedness of the sampled Gram matrix:** `E[(C * Cᵀ) i j] = (A * Aᵀ) i j`. -/
theorem colSampleExpect_gram_entry {m : Type*} (hc : 0 < c) (A : Matrix m n ℝ) {p : n → ℝ}
    (hp : ∀ j : n, 0 < p j) (hsum : ∑ j : n, p j = 1) (i j : m) :
    colSampleExpect p (fun idx : Fin c → n ↦
        (colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ) i j) = (A * Aᵀ) i j := by
  let g (l : n) : ℝ := A i l * A j l / ((c : ℝ) * p l)
  have hcongr : colSampleExpect p (fun idx ↦
      (colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ) i j) =
      colSampleExpect p (fun idx ↦ ∑ t : Fin c, g (idx t)) := Finset.sum_congr rfl fun idx _ ↦ by
    dsimp only; rw [colSampleMatrix_mul_transpose_apply A p idx (fun t ↦ (hp (idx t)).le) i j]
  rw [hcongr, colSampleExpect_sum]
  have hterm (t : Fin c) : colSampleExpect p (fun idx ↦ g (idx t)) = (A * Aᵀ) i j / (c : ℝ) := by
    rw [colSampleExpect_coord hsum t g, Matrix.mul_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by
      have := (hp l).ne'; simp only [g, transpose_apply]; field_simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'; field_simp

/-- Exact entrywise Gram variance formula for `(A * Aᵀ - C * Cᵀ) i j`. -/
theorem colSampleExpect_gram_entry_err_sq {m : Type*} (hc : 0 < c) (A : Matrix m n ℝ)
    {p : n → ℝ} (hp : ∀ l : n, 0 < p l) (hsum : ∑ l : n, p l = 1) (i j : m) :
    colSampleExpect p (fun idx : Fin c → n ↦
        ((A * Aᵀ) i j - (colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ) i j) ^ 2) =
      (1 / (c : ℝ)) * ((∑ l : n, (A i l * A j l) ^ 2 / p l) - ((A * Aᵀ) i j) ^ 2) := by
  classical
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  let a : ℝ := (A * Aᵀ) i j
  let g (l : n) : ℝ := A i l * A j l / ((c : ℝ) * p l)
  let X (idx : Fin c → n) : ℝ := (colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ) i j
  have hmean : ∑ l : n, p l * g l = a / (c : ℝ) := by
    simp only [g, a, Matrix.mul_apply, transpose_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by have := (hp l).ne'; field_simp
  have hsq : ∑ l : n, p l * (g l * g l) = (1 / (c : ℝ) ^ 2) * ∑ l, (A i l * A j l) ^ 2 / p l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by have := (hp l).ne'; dsimp only [g]; field_simp
  have hrow (s : Fin c) : colSampleExpect p (fun idx ↦ ∑ t : Fin c, g (idx s) * g (idx t)) =
      (1 / (c : ℝ) ^ 2) * (∑ l, (A i l * A j l) ^ 2 / p l) + ((c : ℝ) - 1) * (a / (c : ℝ)) ^ 2 := by
    rw [colSampleExpect_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s),
      colSampleExpect_coord hsum s (fun l ↦ g l * g l), hsq]; congr 1
    rw [Finset.sum_congr rfl fun t ht ↦ by
        rw [colSampleExpect_coord_mul hsum (Finset.mem_erase.mp ht).1.symm g g, hmean, ← sq],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hc, Nat.cast_one]
  have hsecond : colSampleExpect p (fun idx ↦ (X idx) ^ 2) =
      (1 / (c : ℝ)) * (∑ l, (A i l * A j l) ^ 2 / p l) + (1 - 1 / (c : ℝ)) * a ^ 2 := by
    rw [show colSampleExpect p (fun idx ↦ (X idx) ^ 2) =
        colSampleExpect p (fun idx ↦ ∑ s : Fin c, ∑ t : Fin c, g (idx s) * g (idx t)) from
      Finset.sum_congr rfl fun idx _ ↦ by
        dsimp only [X]
        rw [colSampleMatrix_mul_transpose_apply A p idx (fun t ↦ (hp (idx t)).le) i j, sq,
          Finset.sum_mul_sum],
      colSampleExpect_sum]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hexp (idx) : (a - X idx) ^ 2 = a ^ 2 - (2 * a) * X idx + (X idx) ^ 2 := by ring
  change colSampleExpect p (fun idx ↦ (a - X idx) ^ 2) = _
  simp_rw [hexp]; rw [colSampleExpect_add, colSampleExpect_sub, colSampleExpect_const_mul,
    colSampleExpect_const_of_sum_eq_one hsum, colSampleExpect_gram_entry hc A hp hsum i j, hsecond]
  ring

section
variable {m : Type*} [Fintype m] (hc : 0 < c) (A : Matrix m n ℝ)
include hc
open scoped Matrix.Norms.Frobenius

/-- **Exact Frobenius Gram variance formula (Drineas–Kannan–Mahoney).** -/
theorem colSampleExpect_gram_err_sq {p : n → ℝ} (hp : ∀ j : n, 0 < p j) (hsum : ∑ j : n, p j = 1) :
    colSampleExpect p (fun idx : Fin c → n ↦
        ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖ ^ 2) =
      (1 / (c : ℝ)) * ((∑ j : n, (∑ i : m, A i j ^ 2) ^ 2 / p j) - ‖A * Aᵀ‖ ^ 2) := by
  have hnorm (idx : Fin c → n) :
      ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖ ^ 2 = ∑ i : m, ∑ j : m,
        ((A * Aᵀ) i j - (colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ) i j) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq]; rfl
  simp_rw [hnorm, colSampleExpect_sum, colSampleExpect_gram_entry_err_sq hc A hp hsum,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1; rw [frobenius_norm_sq_eq_sum_sq (A * Aᵀ)]; congr 1
  have hswap : ∑ i : m, ∑ j : m, ∑ l : n, (A i l * A j l) ^ 2 / p l =
      ∑ l : n, ∑ i : m, ∑ j : m, (A i l * A j l) ^ 2 / p l := by
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap]; exact Finset.sum_congr rfl fun _ _ ↦ by
    simp_rw [mul_pow, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, sq]

/-- General upper bound on expected squared Frobenius Gram error. -/
theorem colSampleExpect_gram_err_sq_le {p : n → ℝ} (hp : ∀ j : n, 0 < p j)
    (hsum : ∑ j : n, p j = 1) :
    colSampleExpect p (fun idx : Fin c → n ↦
        ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖ ^ 2) ≤
      (1 / (c : ℝ)) * ∑ j : n, (∑ i : m, A i j ^ 2) ^ 2 / p j := by
  rw [colSampleExpect_gram_err_sq hc A hp hsum]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

/-- **Uniform column-sampling variance bound** (`p j = 1 / |n|`). -/
theorem colSampleExpect_gram_err_sq_uniform_le [Nonempty n] :
    colSampleExpect (fun _ : n ↦ (Fintype.card n : ℝ)⁻¹) (fun idx : Fin c → n ↦
        ‖A * Aᵀ - colSampleMatrix A (fun _ : n ↦ (Fintype.card n : ℝ)⁻¹) idx *
          (colSampleMatrix A (fun _ : n ↦ (Fintype.card n : ℝ)⁻¹) idx)ᵀ‖ ^ 2) ≤
      ((Fintype.card n : ℝ) / (c : ℝ)) * ∑ j : n, (∑ i : m, A i j ^ 2) ^ 2 := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  refine (colSampleExpect_gram_err_sq_le hc A (fun _ ↦ inv_pos.mpr hcard)
    (by simp [hcard.ne'])).trans_eq ?_
  simp only [div_inv_eq_mul, ← Finset.sum_mul]; ring

/-- Uniform column-sampling variance bound in terms of `‖A‖_F ^ 4`. -/
theorem colSampleExpect_gram_err_sq_uniform_le_norm_pow_four [Nonempty n] :
    colSampleExpect (fun _ : n ↦ (Fintype.card n : ℝ)⁻¹) (fun idx : Fin c → n ↦
        ‖A * Aᵀ - colSampleMatrix A (fun _ : n ↦ (Fintype.card n : ℝ)⁻¹) idx *
          (colSampleMatrix A (fun _ : n ↦ (Fintype.card n : ℝ)⁻¹) idx)ᵀ‖ ^ 2) ≤
      ((Fintype.card n : ℝ) / (c : ℝ)) * ‖A‖ ^ 4 := by
  refine (colSampleExpect_gram_err_sq_uniform_le hc A).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    sq_nonneg _).trans_eq ?_
  rw [Finset.sum_comm, ← frobenius_norm_sq_eq_sum_sq A]; ring

section
variable {p : n → ℝ} (hp : ∀ j : n, 0 < p j) (hsum : ∑ j : n, p j = 1) {β : ℝ} (hβ : 0 < β)
  (hlen : ∀ j : n, β * (∑ i : m, A i j ^ 2) ≤ p j * ‖A‖ ^ 2)
include hp hsum hβ hlen

/-- **Length-squared (`β`-oversampled) variance bound:** `≤ (1 / (β * c)) * ‖A‖_F ^ 4`. -/
theorem colSampleExpect_gram_err_sq_le_of_length_sq :
    colSampleExpect p (fun idx : Fin c → n ↦
        ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖ ^ 2) ≤
      (1 / (β * (c : ℝ))) * ‖A‖ ^ 4 := by
  refine (colSampleExpect_gram_err_sq_le hc A hp hsum).trans ?_
  have hterm (j : n) :
      (∑ i : m, A i j ^ 2) ^ 2 / p j ≤ (1 / β) * ‖A‖ ^ 2 * (∑ i : m, A i j ^ 2) := by
    have h1 : β * (∑ i : m, A i j ^ 2) ^ 2 ≤ p j * ‖A‖ ^ 2 * (∑ i : m, A i j ^ 2) := by
      simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right (hlen j)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [div_le_iff₀ (hp j)]; have hβ0 : β ≠ 0 := hβ.ne'
    exact ((le_div_iff₀' hβ).mpr h1).trans_eq (by field_simp)
  have hsum_le : ∑ j : n, (∑ i : m, A i j ^ 2) ^ 2 / p j ≤ (1 / β) * ‖A‖ ^ 4 := by
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm, ← frobenius_norm_sq_eq_sum_sq A]; ring
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)

/-- **Expected Frobenius Gram error bound under `β`-oversampled length-squared sampling.** -/
theorem colSampleExpect_gram_err_le_of_length_sq :
    colSampleExpect p (fun idx : Fin c → n ↦
        ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖) ≤
      ‖A‖ ^ 2 / Real.sqrt (β * (c : ℝ)) := by
  let err (idx : Fin c → n) := ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖
  change colSampleExpect p err ≤ _
  rw [show colSampleExpect p err = colSampleExpect p (fun idx ↦ Real.sqrt (err idx ^ 2)) from
    Finset.sum_congr rfl fun idx _ ↦ by dsimp only; rw [Real.sqrt_sq (norm_nonneg _)]]
  refine (colSampleExpect_sqrt_le (fun j ↦ (hp j).le) hsum fun _ ↦ sq_nonneg _).trans ?_
  refine (Real.sqrt_le_sqrt
    (colSampleExpect_gram_err_sq_le_of_length_sq hc A hp hsum hβ hlen)).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), show ‖A‖ ^ 4 = (‖A‖ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _), one_div, Real.sqrt_inv, ← div_eq_inv_mul]

/-- **Pigeonhole existence:** there exists `idx` with `‖A Aᵀ - C Cᵀ‖_F ≤ ‖A‖_F² / √(β c)`. -/
theorem exists_colSampleMatrix_gram_err_le_of_length_sq :
    ∃ idx : Fin c → n,
      ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖ ≤
        ‖A‖ ^ 2 / Real.sqrt (β * (c : ℝ)) := by
  obtain ⟨idx, hidx⟩ := exists_le_colSampleExpect (fun j ↦ (hp j).le) hsum
    (fun idx : Fin c → n ↦ ‖A * Aᵀ - colSampleMatrix A p idx * (colSampleMatrix A p idx)ᵀ‖)
  exact ⟨idx, hidx.trans (colSampleExpect_gram_err_le_of_length_sq hc A hp hsum hβ hlen)⟩

end
end
end SamplingExpectation

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness on `I₂`: uniform `c = 2` sample recovers `C = I₂` and orthonormal `H`. -/
theorem colSample_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let p : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let C : Matrix (Fin 2) (Fin 2) ℝ := colSampleMatrix A p id
    let Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let H : Matrix (Fin 2) (Fin 1) ℝ := colSampleLeftFrame C Y σ
    A ≠ 0 ∧ C = 1 ∧ Yᵀ * Y = 1 ∧ Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2) ∧
      (∀ t, 0 < σ t) ∧ Hᵀ * H = 1 ∧ (Hᵀ * (C * Cᵀ) * H).trace = 1 ∧
      (colSampleApprox H A).rank ≤ 1 := by
  intro A p C Y σ H
  have hC : C = 1 := by
    ext i j; change (1 : Matrix (Fin 2) (Fin 2) ℝ) i j / Real.sqrt ((2 : ℝ) * (1 / 2)) = _; norm_num
  have hY : Yᵀ * Y = 1 := by ext i j; fin_cases i; fin_cases j; simp [Y, Matrix.mul_apply]
  have heig : Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2) := by
    rw [hC]; ext i j; fin_cases i <;> fin_cases j <;> simp [Y, σ, Matrix.mul_apply]
  have hσ : ∀ t : Fin 1, 0 < σ t := fun _ ↦ by norm_num [σ]
  exact ⟨fun h ↦ by have := congr_fun₂ h 0 0; simp [A] at this, hC, hY, heig, hσ,
    transpose_colSampleLeftFrame_mul_self C Y σ hY heig hσ,
    by simpa [σ] using trace_colSampleLeftFrame_gram C Y σ hY heig hσ,
    rank_colSampleApprox_le H A⟩

/-- Sharpness witness: dropping `∀ t, 0 < σ t` allows `Hᵀ * H ≠ 1` even with `C ≠ 0`. -/
theorem exists_colSampleLeftFrame_not_orthonormal_of_zero_sigma :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (Y : Matrix (Fin 2) (Fin 1) ℝ) (σ : Fin 1 → ℝ),
      C ≠ 0 ∧ Yᵀ * Y = 1 ∧ Cᵀ * C * Y = Y * diagonal (fun t ↦ (σ t) ^ 2) ∧
        (colSampleLeftFrame C Y σ)ᵀ * colSampleLeftFrame C Y σ ≠ 1 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let σ : Fin 1 → ℝ := fun _ ↦ 0
  refine ⟨C, Y, σ, fun h ↦ by have := congr_fun₂ h 0 0; simp [C] at this,
    by ext i j; fin_cases i; fin_cases j; simp [Y, Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [C, Y, σ, Matrix.mul_apply], fun h ↦ ?_⟩
  have h00 := congr_fun₂ h 0 0
  simp [colSampleLeftFrame_apply, C, Y, σ, Matrix.mul_apply] at h00

open scoped Matrix.Norms.Frobenius in
/-- Exact variance witness on `I₂` with `c = 1` uniform draw (`p = 1/2`): expected error is `2`. -/
theorem colSampleExpect_gram_err_sq_id_fin_two :
    colSampleExpect (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun idx : Fin 1 → Fin 2 ↦
        ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ -
          colSampleMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ (1 / 2 : ℝ)) idx *
            (colSampleMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ (1 / 2 : ℝ)) idx)ᵀ‖ ^ 2) =
      2 := by
  rw [colSampleExpect_gram_err_sq (c := 1) (by omega) (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (fun _ ↦ by norm_num) (by norm_num [Fin.sum_univ_two]), frobenius_norm_sq_eq_sum_sq]
  simp [Fin.sum_univ_two]; norm_num

end Witnesses

end Matrix
