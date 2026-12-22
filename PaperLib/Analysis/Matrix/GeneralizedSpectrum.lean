/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Analysis.Matrix.Loewner.Basic

/-!
# Generalized Matrix Pencil Spectra, Oblique Projectors, and Weighted Rank-One Bounds

For symmetric matrix pencils `(A, B)` with positive-definite metric matrix `B`, this module
develops generalized eigenpairs and `B`-orthonormal eigenbases, spectral inverse identities for
`A⁻¹`, general shifted pencils `(A + c • B)⁻¹`, and unit shifts `(A + B)⁻¹`, oblique
`B`-orthogonal subspace projectors and truncated spectral inverse formulas, selective eigenvalue
shifts via rank-one metric congruences, and sharp two-metric `W`-weighted Cauchy–Schwarz and
rank-one operator bounds. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Matrix.IsPencilEigenpair`: generalized right eigenpair `v ≠ 0 ∧ A *ᵥ v = d • (B *ᵥ v)`.
- `PaperLib.Matrix.IsPencilEigenbasis`: `B`-orthonormal simultaneous congruence diagonalization
  `Vᵀ * B * V = 1 ∧ Vᵀ * A * V = diagonal d`.
- `PaperLib.Matrix.IsHermitianPencilEigenbasis`: `B`-orthonormal simultaneous `*`-congruence
  diagonalization over `[RCLike 𝕜]`, `Pᴴ * B * P = 1 ∧ Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)`.
- `PaperLib.Matrix.IsHermitianPencilEigenbasis.minEigenvalue`,
  `PaperLib.Matrix.IsHermitianPencilEigenbasis.maxEigenvalue`: extremal generalized eigenvalues.
- `PaperLib.Matrix.pencilProjector`: oblique `B`-orthogonal subspace projector `Vr * Vrᵀ * B`.
- `PaperLib.Matrix.pencilRankOneUpdate`: rank-one metric congruence shift
  `δ • vecMulVec (B *ᵥ v) (B *ᵥ v)`.

## Main results

- **Generalized eigenpairs, eigenbases, and spectral inverses**:
  `PaperLib.Matrix.IsPencilEigenpair.smul`,
  `PaperLib.Matrix.IsPencilEigenpair.add_smul_right`,
  `PaperLib.Matrix.IsPencilEigenpair.eq_rayleigh_div`,
  `PaperLib.Matrix.IsPencilEigenpair.eq_rayleigh_div_of_posDef`,
  `PaperLib.Matrix.IsPencilEigenbasis.isUnit`,
  `PaperLib.Matrix.IsPencilEigenbasis.mul_eq_mul_diagonal`,
  `PaperLib.Matrix.IsPencilEigenbasis.eq_mul_diagonal_mul_transpose`,
  `PaperLib.Matrix.IsPencilEigenbasis.eq_sum_vecMulVec`,
  `PaperLib.Matrix.IsPencilEigenbasis.add_smul_right`,
  `PaperLib.Matrix.isPencilEigenbasis_iff_cols`,
  `PaperLib.Matrix.PosDef.exists_isPencilEigenbasis`,
  `PaperLib.Matrix.IsHermitianPencilEigenbasis.isUnit`,
  `PaperLib.Matrix.posDef_of_conjTranspose_mul_mul_eq_one`,
  `PaperLib.Matrix.IsHermitianPencilEigenbasis.mul_eq_mul_diagonal`,
  `PaperLib.Matrix.IsHermitianPencilEigenbasis.isPencilEigenpair`,
  `PaperLib.Matrix.PosDef.exists_isHermitianPencilEigenbasis`,
  `PaperLib.Matrix.IsPencilEigenbasis.inv_eq_mul_diagonal_mul_transpose_of_ne_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.inv_eq_sum_vecMulVec_of_ne_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.inv_add_smul_eq_mul_diagonal_mul_transpose_of_ne_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.inv_add_smul_eq_smul_inv_sub_sum_vecMulVec_of_ne_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.posDef_iff`,
  `PaperLib.Matrix.IsPencilEigenbasis.posDef_add_smul_iff`,
  `PaperLib.Matrix.posDef_iff_forall_isPencilEigenpair`,
  `PaperLib.Matrix.posDef_add_smul_iff_forall_isPencilEigenpair`,
  `PaperLib.Matrix.posDef_add_iff_forall_isPencilEigenpair`.
- **Oblique `B`-orthogonal projectors and truncated spectral inverses**:
  `PaperLib.Matrix.pencilProjector_mul_self`, `PaperLib.Matrix.pencilProjector_mulVec_col`,
  `PaperLib.Matrix.transpose_pencilProjector_mul_eq`,
  `PaperLib.Matrix.pencilProjector_mulVec_eq_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.transpose_submatrix_mul_mul_eq_one`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_eq_of_ne_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_eq`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_mulVec`,
  `PaperLib.Matrix.IsPencilEigenbasis.weightedNorm_pencilProjector_mul_inv_mulVec`,
  `PaperLib.Matrix.IsPencilEigenbasis.weightedNorm_sq_pencilProjector_mul_inv_mulVec`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_smul_eq_of_ne_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_smul_eq`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_eq`.
- **Rank-one `B`-orthogonal eigenvalue shifts**:
  `PaperLib.Matrix.isSymm_pencilRankOneUpdate`,
  `PaperLib.Matrix.add_pencilRankOneUpdate_mulVec_of_ortho`,
  `PaperLib.Matrix.add_pencilRankOneUpdate_mulVec_self`,
  `PaperLib.Matrix.add_pencilRankOneUpdate_mulVec_pair`,
  `PaperLib.Matrix.IsPencilEigenbasis.add_sum_pencilRankOneUpdate`,
  `PaperLib.Matrix.IsPencilEigenbasis.posDef_add_sum_pencilRankOneUpdate_iff`,
  `PaperLib.Matrix.IsPencilEigenbasis.posDef_add_sum_pencilRankOneUpdate_add_smul_iff`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq_of_ne_zero`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq_of_posDef`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq_inv`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_add_smul_eq`,
  `PaperLib.Matrix.IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq`.
- **Weighted Cauchy–Schwarz, rank-one bounds, and Loewner `1 ≤ W`**:
  `PaperLib.Matrix.PosDef.abs_dotProduct_le_weightedNorm_inv_mul_weightedNorm`,
  `PaperLib.Matrix.PosDef.abs_dotProduct_mulVec_inv_eq`,
  `PaperLib.Matrix.weightedNorm_vecMulVec_mulVec`,
  `PaperLib.Matrix.PosDef.weightedNorm_vecMulVec_mulVec_le`,
  `PaperLib.Matrix.PosDef.weightedNorm_vecMulVec_mulVec_inv_eq`,
  `PaperLib.Matrix.nonsing_inv_le_one_of_one_le`,
  `PaperLib.Matrix.dotProduct_inv_mulVec_le_of_one_le`,
  `PaperLib.Matrix.weightedNorm_inv_le_norm_of_one_le`,
  `PaperLib.Matrix.weightedNorm_inv_le_one_of_one_le`,
  `PaperLib.Matrix.weightedNorm_inv_one`,
  `PaperLib.Matrix.weightedNorm_vecMulVec_mulVec_le_of_one_le`.

## References

- Beresford N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM, 1998,
  doi:10.1137/1.9781611971163.
- Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed.,
  Johns Hopkins University Press, 2012, doi:10.56021/9781421407944.
- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed.,
  Cambridge University Press, 2012, doi:10.1017/cbo9781139020411.
- C. B. Moler and G. W. Stewart, *An Algorithm for Generalized Matrix Eigenvalue Problems*,
  SIAM J. Numer. Anal. **10** (1973), no. 2, 241–256, doi:10.1137/0710024.
- J. Kovač-Striko and K. Veselić, *Trace minimization and definiteness of symmetric pencils*,
  Linear Algebra Appl. **216** (1995), 139–158, doi:10.1016/0024-3795(93)00126-k.
* Joseph Hart, Bart van Bloemen Waanders, *Enabling hyper-differential sensitivity analysis for
  ill-posed inverse problems*, arXiv:2106.11813 (2021) (source licensed under CC BY 4.0).
-/

noncomputable section

open _root_.Matrix
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

namespace PaperLib.Matrix

/-! ### 1. Generalized Eigenpairs, `B`-Orthonormal Eigenbases, and Pencil Spectral Positivity -/

section PencilEigenpair

variable {n : Type*} [Fintype n]

/-- `IsPencilEigenpair A B d v` states that `v` is a nonzero generalized right eigenvector of the
matrix pencil `(A, B)` with generalized eigenvalue `d`, satisfying `A *ᵥ v = d • (B *ᵥ v)`. -/
@[expose]
public def IsPencilEigenpair {R : Type*} [Semiring R] (A B : Matrix n n R) (d : R)
    (v : n → R) : Prop :=
  v ≠ 0 ∧ A *ᵥ v = d • (B *ᵥ v)

/-- Unfolded definition of `PaperLib.Matrix.IsPencilEigenpair`. -/
public theorem isPencilEigenpair_def {R : Type*} [Semiring R] (A B : Matrix n n R) (d : R)
    (v : n → R) :
    IsPencilEigenpair A B d v = (v ≠ 0 ∧ A *ᵥ v = d • (B *ᵥ v)) := by rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsPencilEigenpair`. -/
@[grind =]
public theorem isPencilEigenpair_iff {R : Type*} [Semiring R] {A B : Matrix n n R} {d : R}
    {v : n → R} :
    IsPencilEigenpair A B d v ↔ v ≠ 0 ∧ A *ᵥ v = d • (B *ᵥ v) := by rfl

/-- Nonzero vector projection of `PaperLib.Matrix.IsPencilEigenpair`. -/
public theorem IsPencilEigenpair.ne_zero {R : Type*} [Semiring R] {A B : Matrix n n R} {d : R}
    {v : n → R} (h : IsPencilEigenpair A B d v) : v ≠ 0 := h.1

/-- Generalized eigenvalue equation projection of `PaperLib.Matrix.IsPencilEigenpair`. -/
public theorem IsPencilEigenpair.mulVec_eq {R : Type*} [Semiring R] {A B : Matrix n n R} {d : R}
    {v : n → R} (h : IsPencilEigenpair A B d v) : A *ᵥ v = d • (B *ᵥ v) := h.2

/-- Generalized eigenpairs are preserved under nonzero scalar multiplication of the eigenvector. -/
public theorem IsPencilEigenpair.smul {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {A B : Matrix n n R} {d : R} {v : n → R} (h : IsPencilEigenpair A B d v) {c : R}
    (hc : c ≠ 0) : IsPencilEigenpair A B d (c • v) := by
  refine ⟨fun h0 ↦ h.ne_zero (funext fun i ↦ ?_), ?_⟩
  · have hi := congr_fun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc
  · rw [mulVec_smul, mulVec_smul, h.mulVec_eq, smul_comm]

/-- Shifting `A` to `A + c • B` shifts every generalized eigenvalue of `(A, B)` from `d` to
`d + c`. -/
public theorem IsPencilEigenpair.add_smul_right {R : Type*} [CommSemiring R] {A B : Matrix n n R}
    {d : R} {v : n → R} (h : IsPencilEigenpair A B d v) (c : R) :
    IsPencilEigenpair (A + c • B) B (d + c) v :=
  ⟨h.ne_zero, by rw [add_mulVec, smul_mulVec, h.mulVec_eq, add_smul]⟩

/-- Shifting `A` to `A + B` shifts every generalized eigenvalue of `(A, B)` from `d` to `d + 1`. -/
public theorem IsPencilEigenpair.add_right {R : Type*} [Semiring R] {A B : Matrix n n R} {d : R}
    {v : n → R} (h : IsPencilEigenpair A B d v) : IsPencilEigenpair (A + B) B (d + 1) v :=
  ⟨h.ne_zero, by rw [add_mulVec, h.mulVec_eq, add_smul, one_smul]⟩

/-- **Rayleigh quotient identity over a field.** If `IsPencilEigenpair A B d v` and
`v ⬝ᵥ B *ᵥ v ≠ 0`, then `d = (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v)`. -/
public theorem IsPencilEigenpair.eq_rayleigh_div {K : Type*} [Field K] {A B : Matrix n n K} {d : K}
    {v : n → K} (h : IsPencilEigenpair A B d v) (hvB : v ⬝ᵥ B *ᵥ v ≠ 0) :
    d = (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v) := by
  rw [h.mulVec_eq, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ d hvB]

/-- **Rayleigh quotient identity for `B.PosDef` over `ℝ`.** -/
public theorem IsPencilEigenpair.eq_rayleigh_div_of_posDef {A B : Matrix n n ℝ} {d : ℝ} {v : n → ℝ}
    (h : IsPencilEigenpair A B d v) (hB : B.PosDef) :
    d = (v ⬝ᵥ A *ᵥ v) / (v ⬝ᵥ B *ᵥ v) :=
  h.eq_rayleigh_div (by simpa only [star_trivial] using (hB.dotProduct_mulVec_pos h.ne_zero).ne')

end PencilEigenpair

section PencilEigenbasisCommRing

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- `IsPencilEigenbasis A B V d` states that `V` simultaneously congruence-diagonalizes `(A, B)` as
`Vᵀ * B * V = 1` and `Vᵀ * A * V = diagonal d`. -/
public def IsPencilEigenbasis (A B V : Matrix n n R) (d : n → R) : Prop :=
  Vᵀ * B * V = 1 ∧ Vᵀ * A * V = diagonal d

/-- Unfolded definition of `PaperLib.Matrix.IsPencilEigenbasis`. -/
public theorem isPencilEigenbasis_def (A B V : Matrix n n R) (d : n → R) :
    IsPencilEigenbasis A B V d = (Vᵀ * B * V = 1 ∧ Vᵀ * A * V = diagonal d) := by rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsPencilEigenbasis`. -/
@[grind =]
public theorem isPencilEigenbasis_iff {A B V : Matrix n n R} {d : n → R} :
    IsPencilEigenbasis A B V d ↔ Vᵀ * B * V = 1 ∧ Vᵀ * A * V = diagonal d := by rfl

/-- Every `B`-orthonormal pencil eigenbasis matrix `V` is invertible. -/
public theorem IsPencilEigenbasis.isUnit {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) : IsUnit V := by
  have hdet := congrArg _root_.Matrix.det h.1
  rw [det_mul, det_mul, det_transpose, det_one] at hdet
  exact (isUnit_iff_isUnit_det V).mpr
    (IsUnit.of_mul_eq_one (B.det * V.det) (by linear_combination hdet))

/-- If `(A, B)` admits a `B`-orthonormal pencil eigenbasis, then `B` is invertible. -/
public theorem IsPencilEigenbasis.isUnit_right {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) : IsUnit B := by
  have hdet := congrArg _root_.Matrix.det h.1
  rw [det_mul, det_mul, det_transpose, det_one] at hdet
  exact (isUnit_iff_isUnit_det B).mpr
    (IsUnit.of_mul_eq_one (V.det * V.det) (by linear_combination hdet))

/-- Exact inverse factorization `B⁻¹ = V * Vᵀ` under `IsPencilEigenbasis A B V d`. -/
public theorem IsPencilEigenbasis.inv_right_eq {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) : B⁻¹ = V * Vᵀ := by
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp h.isUnit
  refine inv_eq_left_inv ?_
  calc (V * Vᵀ) * B
    _ = (V * (Vᵀ * B * V)) * V⁻¹ := by
        simp only [_root_.Matrix.mul_assoc, mul_nonsing_inv V hV_det, _root_.Matrix.mul_one]
    _ = 1 := by rw [h.1, _root_.Matrix.mul_one, mul_nonsing_inv V hV_det]

/-- Rank-one outer-product expansion `B⁻¹ = ∑ j, vecMulVec (fun i ↦ V i j) (fun i ↦ V i j)`. -/
public theorem IsPencilEigenbasis.inv_right_eq_sum_vecMulVec {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) :
    B⁻¹ = ∑ j : n, vecMulVec (fun i ↦ V i j) (fun i ↦ V i j) := by
  rw [h.inv_right_eq]; ext p q
  simp only [_root_.Matrix.mul_apply, _root_.Matrix.sum_apply, transpose_apply, vecMulVec_apply]

/-- Symmetry of `B` follows automatically from `IsPencilEigenbasis A B V d`. -/
public theorem IsPencilEigenbasis.isSymm_right {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) : B.IsSymm := by
  have hB_det : IsUnit B.det := (isUnit_iff_isUnit_det B).mp h.isUnit_right
  have hinv : B⁻¹.IsSymm := by rw [h.inv_right_eq, IsSymm, transpose_mul, transpose_transpose]
  rw [← nonsing_inv_nonsing_inv B hB_det, IsSymm, transpose_nonsing_inv, hinv.eq]

/-- Matrix generalized eigenvalue identity `A * V = B * V * diagonal d`. -/
public theorem IsPencilEigenbasis.mul_eq_mul_diagonal {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) : A * V = B * V * diagonal d := by
  have hVt_det : IsUnit Vᵀ.det := by
    simpa only [det_transpose] using (isUnit_iff_isUnit_det V).mp h.isUnit
  have hVt_inv : (Vᵀ)⁻¹ = B * V :=
    inv_eq_right_inv (by simpa only [_root_.Matrix.mul_assoc] using h.1)
  calc A * V
    _ = (Vᵀ)⁻¹ * (Vᵀ * A * V) := by
        simp only [← _root_.Matrix.mul_assoc, nonsing_inv_mul Vᵀ hVt_det, _root_.Matrix.one_mul]
    _ = B * V * diagonal d := by rw [hVt_inv, h.2, _root_.Matrix.mul_assoc]

/-- Exact spectral congruence factorization `A = B * V * diagonal d * Vᵀ * B`. -/
public theorem IsPencilEigenbasis.eq_mul_diagonal_mul_transpose {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) : A = B * V * diagonal d * Vᵀ * B := by
  have hB_det : IsUnit B.det := (isUnit_iff_isUnit_det B).mp h.isUnit_right
  have hVVB : V * Vᵀ * B = 1 := by rw [← h.inv_right_eq, nonsing_inv_mul B hB_det]
  calc A = (A * V) * Vᵀ * B := by
        conv_lhs =>
          rw [← _root_.Matrix.mul_one A, ← hVVB, ← _root_.Matrix.mul_assoc,
            ← _root_.Matrix.mul_assoc]
    _ = B * V * diagonal d * Vᵀ * B := by rw [h.mul_eq_mul_diagonal]

/-- Symmetry of `A` follows automatically from `IsPencilEigenbasis A B V d`. -/
public theorem IsPencilEigenbasis.isSymm_left {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) : A.IsSymm := by
  rw [h.eq_mul_diagonal_mul_transpose, IsSymm]
  simp only [transpose_mul, transpose_transpose, diagonal_transpose, h.isSymm_right.eq,
    _root_.Matrix.mul_assoc]

/-- Rank-one spectral expansion
`A = ∑ j, d j • vecMulVec (B *ᵥ fun i ↦ V i j) (B *ᵥ fun i ↦ V i j)`. -/
public theorem IsPencilEigenbasis.eq_sum_vecMulVec {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) :
    A = ∑ j : n, d j • vecMulVec (B *ᵥ fun i ↦ V i j) (B *ᵥ fun i ↦ V i j) := by
  rw [h.eq_mul_diagonal_mul_transpose]; ext p q
  have hL : ∀ j, (B * V) p j = (B *ᵥ fun i ↦ V i j) p := fun j ↦ by
    simp [_root_.Matrix.mul_apply, mulVec, dotProduct]
  have hR : ∀ j, (Vᵀ * B) j q = (B *ᵥ fun i ↦ V i j) q := fun j ↦ by
    conv_rhs => rw [← h.isSymm_right.eq]
    simp [_root_.Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [show B * V * diagonal d * Vᵀ * B = (B * V * diagonal d) * (Vᵀ * B) by
    simp only [_root_.Matrix.mul_assoc], _root_.Matrix.mul_apply, _root_.Matrix.sum_apply]
  simp only [mul_diagonal, hL, hR, _root_.Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Shifting `A` to `A + c • B` preserves the `B`-orthonormal eigenbasis `V` and shifts every
generalized eigenvalue from `d j` to `d j + c`. -/
public theorem IsPencilEigenbasis.add_smul_right {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) (c : R) :
    IsPencilEigenbasis (A + c • B) B V (fun j ↦ d j + c) := by
  refine ⟨h.1, ?_⟩
  rw [_root_.Matrix.mul_add, _root_.Matrix.add_mul, _root_.Matrix.mul_smul, _root_.Matrix.smul_mul,
    h.2, h.1, ← diagonal_one, ← diagonal_smul, diagonal_add]
  congr 1; ext j; simp

/-- Shifting `A` to `A + B` preserves the `B`-orthonormal eigenbasis `V` and shifts every
generalized eigenvalue from `d j` to `d j + 1`. -/
public theorem IsPencilEigenbasis.add_right {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) :
    IsPencilEigenbasis (A + B) B V (fun j ↦ d j + 1) := by
  simpa only [one_smul] using h.add_smul_right 1

/-- Linear-combination rank-one spectral expansion
`A + c • B = ∑ j, d j • vecMulVec (B *ᵥ fun i ↦ V i j) (B *ᵥ fun i ↦ V i j) + c • B`. -/
public theorem IsPencilEigenbasis.add_smul_eq_sum_vecMulVec_add_smul {A B V : Matrix n n R}
    {d : n → R} (h : IsPencilEigenbasis A B V d) (c : R) :
    A + c • B =
      (∑ j : n, d j • vecMulVec (B *ᵥ fun i ↦ V i j) (B *ᵥ fun i ↦ V i j)) + c • B := by
  rw [← h.eq_sum_vecMulVec]

/-- Shifted rank-one spectral expansion
`A + B = ∑ j, d j • vecMulVec (B *ᵥ fun i ↦ V i j) (B *ᵥ fun i ↦ V i j) + B`. -/
public theorem IsPencilEigenbasis.add_eq_sum_vecMulVec_add {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) :
    A + B = (∑ j : n, d j • vecMulVec (B *ᵥ fun i ↦ V i j) (B *ᵥ fun i ↦ V i j)) + B := by
  simpa only [one_smul] using h.add_smul_eq_sum_vecMulVec_add_smul 1

/-- Columnwise `B`-orthonormality `(fun i ↦ V i j) ⬝ᵥ B *ᵥ (fun i ↦ V i k) = if j = k then 1 else 0`
under `IsPencilEigenbasis A B V d`. -/
public theorem IsPencilEigenbasis.col_dotProduct_mulVec_col {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) (j k : n) :
    (fun i ↦ V i j) ⬝ᵥ B *ᵥ (fun i ↦ V i k) = if j = k then 1 else 0 := by
  have hentry := congr_fun₂ h.1 j k; rw [_root_.Matrix.mul_assoc, _root_.Matrix.one_apply] at hentry
  simpa only [_root_.Matrix.mul_apply, transpose_apply, mulVec, dotProduct] using hentry

/-- Unit `B`-norm `(fun i ↦ V i j) ⬝ᵥ B *ᵥ (fun i ↦ V i j) = 1` of each column of `V`. -/
public theorem IsPencilEigenbasis.col_dotProduct_mulVec_self {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) (j : n) : (fun i ↦ V i j) ⬝ᵥ B *ᵥ (fun i ↦ V i j) = 1 := by
  simpa using h.col_dotProduct_mulVec_col j j

/-- Pairwise `B`-orthogonality `(fun i ↦ V i j) ⬝ᵥ B *ᵥ (fun i ↦ V i k) = 0` for `j ≠ k`. -/
public theorem IsPencilEigenbasis.col_dotProduct_mulVec_eq_zero_of_ne {A B V : Matrix n n R}
    {d : n → R} (h : IsPencilEigenbasis A B V d) {j k : n} (hjk : j ≠ k) :
    (fun i ↦ V i j) ⬝ᵥ B *ᵥ (fun i ↦ V i k) = 0 := by
  simpa [hjk] using h.col_dotProduct_mulVec_col j k

/-- Columnwise generalized eigenvalue equation `A *ᵥ (fun i ↦ V i j) = d j • (B *ᵥ (fun i ↦ V i j))`
for each column of `V`. -/
public theorem IsPencilEigenbasis.mulVec_col {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) (j : n) :
    A *ᵥ (fun i ↦ V i j) = d j • (B *ᵥ (fun i ↦ V i j)) := by
  ext p; have hentry := congr_fun₂ h.mul_eq_mul_diagonal p j; rw [mul_diagonal] at hentry
  simpa only [_root_.Matrix.mul_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    mul_comm (d j)] using hentry

/-- Over any nontrivial commutative ring, every column of `V` is nonzero. -/
public theorem IsPencilEigenbasis.col_ne_zero [Nontrivial R] {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) (j : n) : (fun i ↦ V i j) ≠ 0 := fun hzero ↦ by
  have h1 := h.col_dotProduct_mulVec_self j; rw [hzero, zero_dotProduct] at h1; exact zero_ne_one h1

/-- Over any nontrivial commutative ring, each column `fun i ↦ V i j` of `V` forms a generalized
eigenpair `IsPencilEigenpair A B (d j) (fun i ↦ V i j)`. -/
public theorem IsPencilEigenbasis.isPencilEigenpair [Nontrivial R] {A B V : Matrix n n R}
    {d : n → R} (h : IsPencilEigenbasis A B V d) (j : n) :
    IsPencilEigenpair A B (d j) (fun i ↦ V i j) :=
  ⟨h.col_ne_zero j, h.mulVec_col j⟩

/-- **Columnwise converse criterion for `IsPencilEigenbasis`.** -/
public theorem isPencilEigenbasis_of_mulVec_cols {A B V : Matrix n n R} {d : n → R}
    (hVBV : Vᵀ * B * V = 1) (hcols : ∀ j, A *ᵥ (fun i ↦ V i j) = d j • (B *ᵥ (fun i ↦ V i j))) :
    IsPencilEigenbasis A B V d := by
  refine ⟨hVBV, ext fun k j ↦ ?_⟩
  have h1 : (Vᵀ * A * V) k j = (fun i ↦ V i k) ⬝ᵥ (A *ᵥ fun i ↦ V i j) := by
    rw [_root_.Matrix.mul_assoc]; simp [_root_.Matrix.mul_apply, mulVec, dotProduct]
  have h2 : (fun i ↦ V i k) ⬝ᵥ (B *ᵥ fun i ↦ V i j) = (1 : Matrix n n R) k j := by
    have hV := congr_fun₂ hVBV k j; rw [_root_.Matrix.mul_assoc] at hV
    simpa [_root_.Matrix.mul_apply, mulVec, dotProduct] using hV
  rw [h1, hcols j, dotProduct_smul, smul_eq_mul, h2, _root_.Matrix.one_apply, diagonal_apply]
  split_ifs with hkj <;> [subst hkj; skip] <;> ring

/-- **Columnwise equivalence for `IsPencilEigenbasis`.** -/
public theorem isPencilEigenbasis_iff_cols {A B V : Matrix n n R} {d : n → R} :
    IsPencilEigenbasis A B V d ↔
      Vᵀ * B * V = 1 ∧ ∀ j, A *ᵥ (fun i ↦ V i j) = d j • (B *ᵥ (fun i ↦ V i j)) :=
  ⟨fun h ↦ ⟨h.1, h.mulVec_col⟩, fun ⟨hVBV, hcols⟩ ↦ isPencilEigenbasis_of_mulVec_cols hVBV hcols⟩

end PencilEigenbasisCommRing

section PencilEigenbasisField

variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- **Canonical spectral inverse factorization over a field:** when `∀ j, d j ≠ 0`,
`A⁻¹ = V * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ`. -/
public theorem IsPencilEigenbasis.inv_eq_mul_diagonal_mul_transpose_of_ne_zero
    {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d) (hd : ∀ j, d j ≠ 0) :
    A⁻¹ = V * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ := by
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp h.isUnit
  have hdiag : diagonal (fun j ↦ (d j)⁻¹) * diagonal d = 1 := by
    rw [diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j <;> simp [hij, hd, _root_.Matrix.one_apply]
  refine inv_eq_left_inv ?_
  calc (V * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ) * A
    _ = (V * (diagonal (fun j ↦ (d j)⁻¹) * (Vᵀ * A * V))) * V⁻¹ := by
        simp only [_root_.Matrix.mul_assoc, mul_nonsing_inv V hV_det, _root_.Matrix.mul_one]
    _ = 1 := by rw [h.2, hdiag, _root_.Matrix.mul_one, mul_nonsing_inv V hV_det]

/-- **Canonical rank-one spectral inverse expansion over a field:** when `∀ j, d j ≠ 0`,
`A⁻¹ = ∑ j, (d j)⁻¹ • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j)`. -/
public theorem IsPencilEigenbasis.inv_eq_sum_vecMulVec_of_ne_zero
    {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d) (hd : ∀ j, d j ≠ 0) :
    A⁻¹ = ∑ j : n, (d j)⁻¹ • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j) := by
  rw [h.inv_eq_mul_diagonal_mul_transpose_of_ne_zero hd]; ext p q
  rw [_root_.Matrix.mul_apply, _root_.Matrix.sum_apply]
  simp only [mul_diagonal, transpose_apply, _root_.Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Shifted spectral inverse factorization over a field:** when `∀ j, d j + c ≠ 0`,
`(A + c • B)⁻¹ = V * diagonal (fun j ↦ (d j + c)⁻¹) * Vᵀ`. -/
public theorem IsPencilEigenbasis.inv_add_smul_eq_mul_diagonal_mul_transpose_of_ne_zero
    {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d) (c : K)
    (hd : ∀ j, d j + c ≠ 0) :
    (A + c • B)⁻¹ = V * diagonal (fun j ↦ (d j + c)⁻¹) * Vᵀ :=
  (h.add_smul_right c).inv_eq_mul_diagonal_mul_transpose_of_ne_zero hd

/-- **Woodbury-type shifted spectral inverse expansion over a field:** when `c ≠ 0` and
`∀ j, d j + c ≠ 0`,
`(A + c • B)⁻¹ = c⁻¹ • B⁻¹ - ∑ j, (d j / (c * (d j + c))) • vecMulVec v_j v_j`. -/
public theorem IsPencilEigenbasis.inv_add_smul_eq_smul_inv_sub_sum_vecMulVec_of_ne_zero
    {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d) {c : K} (hc : c ≠ 0)
    (hd : ∀ j, d j + c ≠ 0) :
    (A + c • B)⁻¹ =
      c⁻¹ • B⁻¹ -
        ∑ j : n, (d j / (c * (d j + c))) • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j) := by
  rw [(h.add_smul_right c).inv_eq_sum_vecMulVec_of_ne_zero hd, h.inv_right_eq_sum_vecMulVec]
  ext p q
  simp only [_root_.Matrix.sub_apply, _root_.Matrix.smul_apply, _root_.Matrix.sum_apply,
    vecMulVec_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : d j + c ≠ 0 := hd j
  rw [show (d j + c)⁻¹ = c⁻¹ - d j / (c * (d j + c)) by field_simp [hc, hj]; ring]; ring

/-- Over a field, when `∀ j, 1 + d j ≠ 0`, `(A + B)⁻¹ = V * diagonal (fun j ↦ (1 + d j)⁻¹) * Vᵀ`. -/
public theorem IsPencilEigenbasis.inv_add_eq_mul_diagonal_mul_transpose_of_ne_zero
    {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d)
    (hd : ∀ j, 1 + d j ≠ 0) :
    (A + B)⁻¹ = V * diagonal (fun j ↦ (1 + d j)⁻¹) * Vᵀ := by
  have hd' : ∀ j, d j + 1 ≠ 0 := fun j ↦ by rw [add_comm]; exact hd j
  simpa only [one_smul, add_comm (d _) (1 : K)] using
    h.inv_add_smul_eq_mul_diagonal_mul_transpose_of_ne_zero 1 hd'

/-- Over a field, when `∀ j, 1 + d j ≠ 0`,
`(A + B)⁻¹ = B⁻¹ - ∑ j, (d j / (1 + d j)) • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j)`. -/
public theorem IsPencilEigenbasis.inv_add_eq_inv_sub_sum_vecMulVec_of_ne_zero
    {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d)
    (hd : ∀ j, 1 + d j ≠ 0) :
    (A + B)⁻¹ = B⁻¹ - ∑ j : n, (d j / (1 + d j)) • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j) := by
  have hd' : ∀ j, d j + 1 ≠ 0 := fun j ↦ by rw [add_comm]; exact hd j
  simpa only [one_smul, inv_one, one_mul, add_comm (d _) (1 : K)] using
    h.inv_add_smul_eq_smul_inv_sub_sum_vecMulVec_of_ne_zero one_ne_zero hd'

end PencilEigenbasisField

section PencilEigenbasisReal

variable {n : Type*} [Fintype n]

section Decidable

variable [DecidableEq n]

/-- **Existence of a `B`-orthonormal pencil eigenbasis** for `B.PosDef` and `A.IsSymm`. -/
public theorem PosDef.exists_isPencilEigenbasis {A B : Matrix n n ℝ} (hB : B.PosDef)
    (hA : A.IsSymm) :
    ∃ (V : Matrix n n ℝ) (d : n → ℝ), IsPencilEigenbasis A B V d ∧ IsUnit V := by
  obtain ⟨V, d, hV, hVBV, hVAV⟩ := hB.exists_simultaneous_congruence_diag hA
  exact ⟨V, d, ⟨hVBV, hVAV⟩, hV⟩

/-- Over `ℝ`, `IsPencilEigenbasis A B V d` automatically implies `B.PosDef`. -/
public theorem IsPencilEigenbasis.posDef_right {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) : B.PosDef :=
  (posDef_iff_forall_pos_of_congruence_diag h.isUnit (by rw [h.1, diagonal_one])).mpr
    fun _ ↦ zero_lt_one

/-- Under `IsPencilEigenbasis A B V d` over `ℝ`, `A.PosDef ↔ ∀ j, 0 < d j`. -/
public theorem IsPencilEigenbasis.posDef_iff {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) : A.PosDef ↔ ∀ j, 0 < d j :=
  posDef_iff_forall_pos_of_congruence_diag h.isUnit h.2

/-- Under `IsPencilEigenbasis A B V d` over `ℝ`, `(A + c • B).PosDef ↔ ∀ j, -c < d j`. -/
public theorem IsPencilEigenbasis.posDef_add_smul_iff {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) (c : ℝ) :
    (A + c • B).PosDef ↔ ∀ j, -c < d j := by
  rw [(h.add_smul_right c).posDef_iff]
  exact forall_congr' fun j ↦ ⟨fun hj ↦ by linarith, fun hj ↦ by linarith⟩

/-- Under `IsPencilEigenbasis A B V d` over `ℝ`, `(A + B).PosDef ↔ ∀ j, -1 < d j`. -/
public theorem IsPencilEigenbasis.posDef_add_iff {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) : (A + B).PosDef ↔ ∀ j, -1 < d j := by
  simpa only [one_smul] using h.posDef_add_smul_iff 1

/-- Canonical spectral inverse `A⁻¹ = V * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ` under `A.PosDef`. -/
public theorem IsPencilEigenbasis.inv_eq_mul_diagonal_mul_transpose_of_posDef
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (hA : A.PosDef) :
    A⁻¹ = V * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ :=
  h.inv_eq_mul_diagonal_mul_transpose_of_ne_zero fun j ↦ (h.posDef_iff.mp hA j).ne'

/-- Canonical rank-one spectral inverse expansion of `A⁻¹` under `A.PosDef`. -/
public theorem IsPencilEigenbasis.inv_eq_sum_vecMulVec_of_posDef
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (hA : A.PosDef) :
    A⁻¹ = ∑ j : n, (d j)⁻¹ • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j) :=
  h.inv_eq_sum_vecMulVec_of_ne_zero fun j ↦ (h.posDef_iff.mp hA j).ne'

/-- Shifted spectral inverse `(A + c • B)⁻¹ = V * diagonal (fun j ↦ (d j + c)⁻¹) * Vᵀ` when
`∀ j, -c < d j`. -/
public theorem IsPencilEigenbasis.inv_add_smul_eq_mul_diagonal_mul_transpose
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (c : ℝ)
    (hd : ∀ j, -c < d j) :
    (A + c • B)⁻¹ = V * diagonal (fun j ↦ (d j + c)⁻¹) * Vᵀ :=
  h.inv_add_smul_eq_mul_diagonal_mul_transpose_of_ne_zero c fun j ↦ by linarith [hd j]

/-- Shifted spectral inverse `(A + c • B)⁻¹ = V * diagonal (fun j ↦ (d j + c)⁻¹) * Vᵀ` under
`(A + c • B).PosDef`. -/
public theorem IsPencilEigenbasis.inv_add_smul_eq_mul_diagonal_mul_transpose_of_posDef
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (c : ℝ)
    (hAcB : (A + c • B).PosDef) :
    (A + c • B)⁻¹ = V * diagonal (fun j ↦ (d j + c)⁻¹) * Vᵀ :=
  h.inv_add_smul_eq_mul_diagonal_mul_transpose c ((h.posDef_add_smul_iff c).mp hAcB)

/-- Spectral congruence inverse `(A + B)⁻¹ = V * diagonal (fun j ↦ (1 + d j)⁻¹) * Vᵀ` when
`∀ j, -1 < d j`. -/
public theorem IsPencilEigenbasis.inv_add_eq_mul_diagonal_mul_transpose {A B V : Matrix n n ℝ}
    {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (hd : ∀ j, -1 < d j) :
    (A + B)⁻¹ = V * diagonal (fun j ↦ (1 + d j)⁻¹) * Vᵀ :=
  h.inv_add_eq_mul_diagonal_mul_transpose_of_ne_zero fun j ↦ by linarith [hd j]

/-- Spectral congruence inverse `(A + B)⁻¹ = V * diagonal (fun j ↦ (1 + d j)⁻¹) * Vᵀ` under
`(A + B).PosDef`. -/
public theorem IsPencilEigenbasis.inv_add_eq_mul_diagonal_mul_transpose_of_posDef
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (hAB : (A + B).PosDef) :
    (A + B)⁻¹ = V * diagonal (fun j ↦ (1 + d j)⁻¹) * Vᵀ :=
  h.inv_add_eq_mul_diagonal_mul_transpose (h.posDef_add_iff.mp hAB)

/-- Woodbury-type spectral inverse expansion
`(A + B)⁻¹ = B⁻¹ - ∑ j, (d j / (1 + d j)) • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j)` when
`∀ j, -1 < d j`. -/
public theorem IsPencilEigenbasis.inv_add_eq_inv_sub_sum_vecMulVec {A B V : Matrix n n ℝ}
    {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (hd : ∀ j, -1 < d j) :
    (A + B)⁻¹ = B⁻¹ - ∑ j : n, (d j / (1 + d j)) • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j) :=
  h.inv_add_eq_inv_sub_sum_vecMulVec_of_ne_zero fun j ↦ by linarith [hd j]

/-- Woodbury-type spectral inverse expansion of `(A + B)⁻¹` under `(A + B).PosDef`. -/
public theorem IsPencilEigenbasis.inv_add_eq_inv_sub_sum_vecMulVec_of_posDef
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (hAB : (A + B).PosDef) :
    (A + B)⁻¹ = B⁻¹ - ∑ j : n, (d j / (1 + d j)) • vecMulVec (fun i ↦ V i j) (fun i ↦ V i j) :=
  h.inv_add_eq_inv_sub_sum_vecMulVec (h.posDef_add_iff.mp hAB)

end Decidable

/-- **Intrinsic generalized-eigenpair characterization of `A.PosDef`** for `B.PosDef` and
`A.IsSymm`. -/
public theorem posDef_iff_forall_isPencilEigenpair {A B : Matrix n n ℝ}
    (hB : B.PosDef) (hA : A.IsSymm) :
    A.PosDef ↔ ∀ (lam : ℝ) (v : n → ℝ), IsPencilEigenpair A B lam v → 0 < lam := by
  classical
  refine ⟨fun hApos lam v hv ↦ ?_, fun hall ↦ ?_⟩
  · have hposA : 0 < v ⬝ᵥ A *ᵥ v := by
      simpa only [star_trivial] using hApos.dotProduct_mulVec_pos hv.ne_zero
    have hposB : 0 < v ⬝ᵥ B *ᵥ v := by
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hv.ne_zero
    rw [hv.mulVec_eq, dotProduct_smul, smul_eq_mul] at hposA
    exact pos_of_mul_pos_left hposA hposB.le
  · obtain ⟨V, d, hVd, -⟩ := PosDef.exists_isPencilEigenbasis hB hA
    exact hVd.posDef_iff.mpr fun j ↦ hall (d j) (fun i ↦ V i j) (hVd.isPencilEigenpair j)

/-- **Intrinsic generalized-eigenpair characterization of `(A + c • B).PosDef`** for `B.PosDef`
and `A.IsSymm`. -/
public theorem posDef_add_smul_iff_forall_isPencilEigenpair {A B : Matrix n n ℝ}
    (hB : B.PosDef) (hA : A.IsSymm) (c : ℝ) :
    (A + c • B).PosDef ↔ ∀ (lam : ℝ) (v : n → ℝ), IsPencilEigenpair A B lam v → -c < lam := by
  have hB_symm : B.IsSymm := by
    simpa only [IsSymm, ← conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hAcB_symm : (A + c • B).IsSymm :=
    hA.add (by simpa only [IsSymm, transpose_smul] using congrArg (c • ·) hB_symm)
  rw [posDef_iff_forall_isPencilEigenpair hB hAcB_symm]
  refine ⟨fun hall lam v hv ↦ by linarith [hall (lam + c) v (hv.add_smul_right c)],
    fun hall lam v hv ↦ ?_⟩
  have hv0 : IsPencilEigenpair A B (lam + -c) v := by
    have h := hv.add_smul_right (-c)
    simpa only [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] using h
  linarith [hall (lam + -c) v hv0]

/-- **Intrinsic generalized-eigenpair characterization of `(A + B).PosDef`** for `B.PosDef` and
`A.IsSymm`. -/
public theorem posDef_add_iff_forall_isPencilEigenpair {A B : Matrix n n ℝ}
    (hB : B.PosDef) (hA : A.IsSymm) :
    (A + B).PosDef ↔ ∀ (lam : ℝ) (v : n → ℝ), IsPencilEigenpair A B lam v → -1 < lam := by
  simpa only [one_smul] using posDef_add_smul_iff_forall_isPencilEigenpair hB hA 1

end PencilEigenbasisReal

section HermitianPencilEigenbasis

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- `IsHermitianPencilEigenbasis A B P d` states that `P` simultaneously `*`-congruence
diagonalizes `(A, B)` over `[RCLike 𝕜]` as `Pᴴ * B * P = 1` and
`Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)`. -/
@[expose]
public def IsHermitianPencilEigenbasis [DecidableEq n] (A B P : Matrix n n 𝕜) (d : n → ℝ) :
    Prop :=
  Pᴴ * B * P = 1 ∧ Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)

public theorem isHermitianPencilEigenbasis_def [DecidableEq n] (A B P : Matrix n n 𝕜)
    (d : n → ℝ) :
    IsHermitianPencilEigenbasis A B P d =
      (Pᴴ * B * P = 1 ∧ Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d)) := by rfl

@[grind =]
public theorem isHermitianPencilEigenbasis_iff [DecidableEq n] {A B P : Matrix n n 𝕜}
    {d : n → ℝ} :
    IsHermitianPencilEigenbasis A B P d ↔
      Pᴴ * B * P = 1 ∧ Pᴴ * A * P = diagonal (RCLike.ofReal ∘ d) := by rfl

/-- Over `ℝ`, `IsHermitianPencilEigenbasis` coincides with `IsPencilEigenbasis`. -/
public theorem isHermitianPencilEigenbasis_real_iff [DecidableEq n]
    {A B P : Matrix n n ℝ} {d : n → ℝ} :
    IsHermitianPencilEigenbasis A B P d ↔ IsPencilEigenbasis A B P d := by
  simp only [isHermitianPencilEigenbasis_iff, isPencilEigenbasis_iff,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]

/-- Every `B`-orthonormal Hermitian pencil eigenbasis matrix `P` is invertible. -/
public theorem IsHermitianPencilEigenbasis.isUnit [DecidableEq n] {A B P : Matrix n n 𝕜}
    {d : n → ℝ} (h : IsHermitianPencilEigenbasis A B P d) : IsUnit P := by
  have hdet := congrArg _root_.Matrix.det h.1
  rw [det_mul, det_mul, det_conjTranspose, det_one] at hdet
  exact (isUnit_iff_isUnit_det P).mpr
    (IsUnit.of_mul_eq_one (star P.det * B.det) (by linear_combination hdet))

/-- Any matrix `B` over `[RCLike 𝕜]` satisfying `Pᴴ * B * P = 1` is positive definite. -/
public theorem posDef_of_conjTranspose_mul_mul_eq_one [DecidableEq n] {P B : Matrix n n 𝕜}
    (hPBP : Pᴴ * B * P = 1) : B.PosDef := by
  have hdet := congrArg _root_.Matrix.det hPBP
  rw [det_mul, det_mul, det_conjTranspose, det_one] at hdet
  have hP : IsUnit P := (isUnit_iff_isUnit_det P).mpr
    (IsUnit.of_mul_eq_one (star P.det * B.det) (by linear_combination hdet))
  exact (IsUnit.posDef_star_left_conjugate_iff hP).mp ((hPBP : star P * B * P = 1) ▸
    _root_.Matrix.PosDef.one)

/-- Over `[RCLike 𝕜]`, `IsHermitianPencilEigenbasis A B P d` implies `B.PosDef`. -/
public theorem IsHermitianPencilEigenbasis.posDef_right [DecidableEq n] {A B P : Matrix n n 𝕜}
    {d : n → ℝ} (h : IsHermitianPencilEigenbasis A B P d) : B.PosDef :=
  posDef_of_conjTranspose_mul_mul_eq_one h.1

/-- Matrix generalized eigenvalue equation `A * P = B * P * diagonal (RCLike.ofReal ∘ d)`. -/
public theorem IsHermitianPencilEigenbasis.mul_eq_mul_diagonal [DecidableEq n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (h : IsHermitianPencilEigenbasis A B P d) :
    A * P = B * P * diagonal (RCLike.ofReal ∘ d) := by
  have hPh_det : IsUnit Pᴴ.det :=
    (isUnit_iff_isUnit_det Pᴴ).mp ((isUnit_conjTranspose P).mpr h.isUnit)
  have hPh_inv : (Pᴴ)⁻¹ = B * P :=
    inv_eq_right_inv (by simpa only [_root_.Matrix.mul_assoc] using h.1)
  calc A * P = (Pᴴ)⁻¹ * (Pᴴ * A * P) := by
        simp only [← _root_.Matrix.mul_assoc, nonsing_inv_mul Pᴴ hPh_det, _root_.Matrix.one_mul]
    _ = B * P * diagonal (RCLike.ofReal ∘ d) := by rw [hPh_inv, h.2, _root_.Matrix.mul_assoc]

/-- Every column of `P` in `IsHermitianPencilEigenbasis A B P d` is nonzero. -/
public theorem IsHermitianPencilEigenbasis.col_ne_zero [DecidableEq n] {A B P : Matrix n n 𝕜}
    {d : n → ℝ} (h : IsHermitianPencilEigenbasis A B P d) (k : n) :
    (fun i ↦ P i k) ≠ 0 := fun h0 ↦ by
  have h1 := congr_fun₂ h.1 k k
  rw [_root_.Matrix.mul_apply, _root_.Matrix.one_apply_eq] at h1
  exact zero_ne_one ((Finset.sum_eq_zero fun j _ ↦ by
    have hj : P j k = 0 := congr_fun h0 j
    rw [hj, mul_zero]).symm.trans h1)

/-- Each column `fun i ↦ P i k` forms a generalized eigenpair
`IsPencilEigenpair A B (RCLike.ofReal (d k)) (fun i ↦ P i k)`. -/
public theorem IsHermitianPencilEigenbasis.isPencilEigenpair [DecidableEq n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (h : IsHermitianPencilEigenbasis A B P d) (k : n) :
    IsPencilEigenpair A B (RCLike.ofReal (d k)) (fun i ↦ P i k) := by
  refine ⟨h.col_ne_zero k, ?_⟩
  have hcol : (fun i ↦ P i k) = P *ᵥ Pi.single k 1 := by ext i; simp [mulVec_single]
  rw [hcol, mulVec_mulVec, h.mul_eq_mul_diagonal, _root_.Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec]
  have hdiag : diagonal (RCLike.ofReal ∘ d) *ᵥ Pi.single k (1 : 𝕜) =
      (RCLike.ofReal (d k) : 𝕜) • Pi.single k (1 : 𝕜) := by
    ext i; rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; by_cases hik : i = k <;> simp [hik]
  rw [hdiag, mulVec_smul, mulVec_smul, mulVec_mulVec]

/-- `B`-quadratic form expansion in `B`-orthonormal coordinates `P *ᵥ c`. -/
public theorem IsHermitianPencilEigenbasis.re_star_dotProduct_mulVec_right_mulVec [DecidableEq n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (h : IsHermitianPencilEigenbasis A B P d) (c : n → 𝕜) :
    RCLike.re (star (P *ᵥ c) ⬝ᵥ B *ᵥ (P *ᵥ c)) = ∑ k : n, ‖c k‖ ^ 2 := by
  have hq : star (P *ᵥ c) ⬝ᵥ B *ᵥ (P *ᵥ c) = star c ⬝ᵥ (Pᴴ * B * P) *ᵥ c := by
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hq, h.1, one_mulVec]
  simp only [dotProduct, Pi.star_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- `A`-quadratic form expansion in `B`-orthonormal coordinates `P *ᵥ c`. -/
public theorem IsHermitianPencilEigenbasis.re_star_dotProduct_mulVec_left_mulVec [DecidableEq n]
    {A B P : Matrix n n 𝕜} {d : n → ℝ} (h : IsHermitianPencilEigenbasis A B P d) (c : n → 𝕜) :
    RCLike.re (star (P *ᵥ c) ⬝ᵥ A *ᵥ (P *ᵥ c)) = ∑ k : n, d k * ‖c k‖ ^ 2 := by
  have hq : star (P *ᵥ c) ⬝ᵥ A *ᵥ (P *ᵥ c) = star c ⬝ᵥ (Pᴴ * A * P) *ᵥ c := by
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [hq, h.2]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc RCLike.re (star (c k) * (RCLike.ofReal (d k) * c k))
      = RCLike.re (RCLike.ofReal (d k) * (star (c k) * c k)) := by ring_nf
    _ = d k * RCLike.re (star (c k) * c k) := RCLike.re_ofReal_mul _ _
    _ = d k * ‖c k‖ ^ 2 := by
          rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- **Existence of a `B`-orthonormal Hermitian pencil eigenbasis** over `[RCLike 𝕜]`. -/
public theorem PosDef.exists_isHermitianPencilEigenbasis [DecidableEq n]
    {A B : Matrix n n 𝕜} (hB : B.PosDef) (hA : A.IsHermitian) :
    ∃ (P : Matrix n n 𝕜) (d : n → ℝ), IsHermitianPencilEigenbasis A B P d ∧ IsUnit P :=
  let ⟨P, d, hP, hPBP, hPAP⟩ := hB.exists_simultaneous_conjTranspose_congruence_diag hA
  ⟨P, d, ⟨hPBP, hPAP⟩, hP⟩

section ExtremalEigenvalues
variable [Nonempty n]

/-- Smallest generalized eigenvalue `min_{k ∈ n} d k` of a Hermitian pencil eigenbasis. -/
@[expose] public def IsHermitianPencilEigenbasis.minEigenvalue (d : n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty d

/-- Largest generalized eigenvalue `max_{k ∈ n} d k` of a Hermitian pencil eigenbasis. -/
@[expose] public def IsHermitianPencilEigenbasis.maxEigenvalue (d : n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty d

public theorem IsHermitianPencilEigenbasis.minEigenvalue_le (d : n → ℝ) (k : n) :
    IsHermitianPencilEigenbasis.minEigenvalue d ≤ d k := Finset.inf'_le d (Finset.mem_univ k)

public theorem IsHermitianPencilEigenbasis.le_maxEigenvalue (d : n → ℝ) (k : n) :
    d k ≤ IsHermitianPencilEigenbasis.maxEigenvalue d := Finset.le_sup' d (Finset.mem_univ k)

public theorem IsHermitianPencilEigenbasis.minEigenvalue_le_maxEigenvalue (d : n → ℝ) :
    IsHermitianPencilEigenbasis.minEigenvalue d ≤ IsHermitianPencilEigenbasis.maxEigenvalue d :=
  let ⟨_, hk⟩ := Finset.univ_nonempty (α := n)
  (Finset.inf'_le d hk).trans (Finset.le_sup' d hk)

end ExtremalEigenvalues
end HermitianPencilEigenbasis

/-! ### 2. Oblique `B`-Orthogonal Subspace Projectors and Truncated Spectral Inverses -/

section PencilProjectorSemiring

variable {n r R : Type*} [Semiring R] [Fintype n] [Fintype r]

/-- The oblique `B`-orthogonal subspace projector `Vr * Vrᵀ * B` onto the column space of
`Vr : Matrix n r R` with respect to `B : Matrix n n R`. -/
public def pencilProjector (B : Matrix n n R) (Vr : Matrix n r R) : Matrix n n R := Vr * Vrᵀ * B

/-- Unfolded definition of `PaperLib.Matrix.pencilProjector`. -/
public theorem pencilProjector_def (B : Matrix n n R) (Vr : Matrix n r R) :
    pencilProjector B Vr = Vr * Vrᵀ * B := by rfl

/-- Left-zero evaluation of `PaperLib.Matrix.pencilProjector`. -/
@[simp, grind =]
public theorem pencilProjector_zero_left (Vr : Matrix n r R) :
    pencilProjector (0 : Matrix n n R) Vr = 0 := by simp [pencilProjector_def]

/-- Right-zero evaluation of `PaperLib.Matrix.pencilProjector`. -/
@[simp, grind =]
public theorem pencilProjector_zero_right (B : Matrix n n R) :
    pencilProjector B (0 : Matrix n r R) = 0 := by simp [pencilProjector_def]

/-- Identity-metric evaluation of `PaperLib.Matrix.pencilProjector`. -/
@[simp, grind =]
public theorem pencilProjector_one_left [DecidableEq n] (Vr : Matrix n r R) :
    pencilProjector (1 : Matrix n n R) Vr = Vr * Vrᵀ := by simp [pencilProjector_def]

/-- **Idempotence of `pencilProjector B Vr`** when `Vrᵀ * B * Vr = 1`. -/
public theorem pencilProjector_mul_self [DecidableEq r] {B : Matrix n n R} {Vr : Matrix n r R}
    (hVr : Vrᵀ * B * Vr = 1) :
    pencilProjector B Vr * pencilProjector B Vr = pencilProjector B Vr := by
  calc pencilProjector B Vr * pencilProjector B Vr
    _ = Vr * (Vrᵀ * B * Vr) * Vrᵀ * B := by simp only [pencilProjector_def, _root_.Matrix.mul_assoc]
    _ = pencilProjector B Vr := by rw [hVr, _root_.Matrix.mul_one, pencilProjector_def]

/-- Right fixed-matrix identity `pencilProjector B Vr * Vr = Vr` when `Vrᵀ * B * Vr = 1`. -/
public theorem pencilProjector_mul_right [DecidableEq r] {B : Matrix n n R} {Vr : Matrix n r R}
    (hVr : Vrᵀ * B * Vr = 1) : pencilProjector B Vr * Vr = Vr := by
  rw [pencilProjector_def, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc,
    ← _root_.Matrix.mul_assoc Vrᵀ B Vr, hVr, _root_.Matrix.mul_one]

end PencilProjectorSemiring

section PencilProjectorCommSemiring

variable {n r R : Type*} [CommSemiring R] [Fintype n] [Fintype r]

/-- Action of `pencilProjector B Vr` on a vector `w` expanded over the columns of `Vr`. -/
public theorem pencilProjector_mulVec (B : Matrix n n R) (Vr : Matrix n r R) (w : n → R) :
    pencilProjector B Vr *ᵥ w =
      ∑ k : r, ((fun i ↦ Vr i k) ⬝ᵥ (B *ᵥ w)) • (fun i ↦ Vr i k) := by
  rw [pencilProjector_def, ← mulVec_mulVec, ← mulVec_mulVec]; ext p
  simp only [mulVec, dotProduct, transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **`B`-symmetry of `pencilProjector B Vr`:**
`(pencilProjector B Vr)ᵀ * B = B * pencilProjector B Vr`. -/
public theorem transpose_pencilProjector_mul_eq {B : Matrix n n R} (hB : B.IsSymm)
    (Vr : Matrix n r R) :
    (pencilProjector B Vr)ᵀ * B = B * pencilProjector B Vr := by
  simp only [pencilProjector_def, transpose_mul, transpose_transpose, hB.eq,
    _root_.Matrix.mul_assoc]

/-- **Column-fixing property of `pencilProjector B Vr`** when `Vrᵀ * B * Vr = 1`. -/
public theorem pencilProjector_mulVec_col [DecidableEq r] {B : Matrix n n R} {Vr : Matrix n r R}
    (hVr : Vrᵀ * B * Vr = 1) (k : r) :
    pencilProjector B Vr *ᵥ (fun i ↦ Vr i k) = fun i ↦ Vr i k := by
  ext p
  simpa only [_root_.Matrix.mul_apply, mulVec, dotProduct] using
    congr_fun₂ (pencilProjector_mul_right hVr) p k

/-- **Annihilation of `B`-orthogonal vectors** by `pencilProjector B Vr`. -/
public theorem pencilProjector_mulVec_eq_zero {B : Matrix n n R} {Vr : Matrix n r R} {w : n → R}
    (hw : ∀ k : r, (fun i ↦ Vr i k) ⬝ᵥ (B *ᵥ w) = 0) :
    pencilProjector B Vr *ᵥ w = 0 := by
  rw [pencilProjector_mulVec]; simp [hw]

end PencilProjectorCommSemiring

section TruncatedSpectralInverse

/-- Injectively selected eigenbasis columns `Vr = V.submatrix id e` satisfy `Vrᵀ * B * Vr = 1`. -/
public theorem IsPencilEigenbasis.transpose_submatrix_mul_mul_eq_one {n r R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] [DecidableEq r] {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) {e : r → n} (he : Function.Injective e) :
    (V.submatrix id e)ᵀ * B * V.submatrix id e = 1 := by
  ext k j
  have hentry : ((V.submatrix id e)ᵀ * B * V.submatrix id e) k j = (Vᵀ * B * V) (e k) (e j) := by
    simp [_root_.Matrix.mul_apply]
  rw [hentry, h.1, _root_.Matrix.one_apply, _root_.Matrix.one_apply]; simp [he.eq_iff]

variable {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]

/-- **Canonical truncated spectral inverse formula over a field:** when `∀ j, d j ≠ 0`,
projecting `A⁻¹` onto `Vr = V.submatrix id e` yields
`Vr * diagonal (fun k ↦ (d (e k))⁻¹) * Vrᵀ`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_eq_of_ne_zero {K : Type*} [Field K]
    [DecidableEq r] {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d)
    (hd : ∀ j, d j ≠ 0) (e : r → n) :
    pencilProjector B (V.submatrix id e) * A⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (d (e k))⁻¹) * (V.submatrix id e)ᵀ := by
  let Vr := V.submatrix id e
  have hcross : Vrᵀ * B * V = (1 : Matrix n n K).submatrix e id := by
    rw [← h.1]; ext k j; simp [Vr, _root_.Matrix.mul_apply]
  have hpull : (1 : Matrix n n K).submatrix e id * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ =
      diagonal (fun k ↦ (d (e k))⁻¹) * Vrᵀ := by
    ext k q; rw [_root_.Matrix.mul_apply, diagonal_mul]
    simp [Vr, mul_diagonal, _root_.Matrix.one_apply]
  calc pencilProjector B Vr * A⁻¹
    _ = Vr * (Vrᵀ * B * V) * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ := by
        rw [pencilProjector_def, h.inv_eq_mul_diagonal_mul_transpose_of_ne_zero hd]
        simp only [_root_.Matrix.mul_assoc]
    _ = Vr * ((1 : Matrix n n K).submatrix e id * diagonal (fun j ↦ (d j)⁻¹) * Vᵀ) := by
        rw [hcross]; simp only [_root_.Matrix.mul_assoc]
    _ = Vr * diagonal (fun k ↦ (d (e k))⁻¹) * Vrᵀ := by rw [hpull, _root_.Matrix.mul_assoc]

/-- **Canonical truncated spectral inverse formula** under `IsPencilEigenbasis A B V d` and
`A.PosDef`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_eq [DecidableEq r]
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hA : A.PosDef) (e : r → n) :
    pencilProjector B (V.submatrix id e) * A⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (d (e k))⁻¹) * (V.submatrix id e)ᵀ :=
  h.pencilProjector_mul_inv_eq_of_ne_zero (fun j ↦ (h.posDef_iff.mp hA j).ne') e

/-- **Vector expansion of the canonical truncated spectral inverse** under `A.PosDef`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hA : A.PosDef) (e : r → n) (w : n → ℝ) :
    (pencilProjector B (V.submatrix id e) * A⁻¹) *ᵥ w =
      ∑ k : r, (((fun i ↦ (V.submatrix id e) i k) ⬝ᵥ w) / d (e k)) •
        (fun i ↦ (V.submatrix id e) i k) := by
  classical
  rw [h.pencilProjector_mul_inv_eq hA e, _root_.Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hmid : diagonal (fun k ↦ (d (e k))⁻¹) *ᵥ ((V.submatrix id e)ᵀ *ᵥ w) =
      fun k ↦ (d (e k))⁻¹ * ((fun i ↦ (V.submatrix id e) i k) ⬝ᵥ w) := by
    ext k; rw [mulVec_diagonal]; rfl
  rw [hmid]; ext p
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_toEuclideanLin_ofLp (W : Matrix n n ℝ) (u : n → ℝ) :
    ⟪WithLp.toLp 2 u, W.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ = u ⬝ᵥ (W *ᵥ u) := by
  simpa only [toEuclideanCLM_apply] using
    inner_toEuclideanCLM W (WithLp.toLp 2 u) (WithLp.toLp 2 u)

/-- **Closed-form `W`-weighted norm of the canonical truncated spectral inverse** under
`A.PosDef`. -/
public theorem IsPencilEigenbasis.weightedNorm_pencilProjector_mul_inv_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hA : A.PosDef) (e : r → n) (W : Matrix n n ℝ) (w : n → ℝ) :
    _root_.Matrix.weightedNorm W
        (WithLp.toLp 2 ((pencilProjector B (V.submatrix id e) * A⁻¹) *ᵥ w)) =
      Real.sqrt (∑ k : r, ∑ j : r,
        (((fun m ↦ (V.submatrix id e) m j) ⬝ᵥ w) / d (e j)) *
        (((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ w) / d (e k)) *
        ((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ (W *ᵥ fun m ↦ (V.submatrix id e) m j))) := by
  rw [weightedNorm_def, inner_toEuclideanLin_ofLp, h.pencilProjector_mul_inv_mulVec hA e w]
  congr 1; rw [mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

/-- Squared `W`-weighted norm formula for `(pencilProjector B (V.submatrix id e) * A⁻¹) *ᵥ w`
when `A.PosDef` and `W.PosSemidef`. -/
public theorem IsPencilEigenbasis.weightedNorm_sq_pencilProjector_mul_inv_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hA : A.PosDef) (e : r → n) {W : Matrix n n ℝ} (hW : W.PosSemidef) (w : n → ℝ) :
    _root_.Matrix.weightedNorm W
        (WithLp.toLp 2 ((pencilProjector B (V.submatrix id e) * A⁻¹) *ᵥ w)) ^ 2 =
      ∑ k : r, ∑ j : r,
        (((fun m ↦ (V.submatrix id e) m j) ⬝ᵥ w) / d (e j)) *
        (((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ w) / d (e k)) *
        ((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ (W *ᵥ fun m ↦ (V.submatrix id e) m j)) := by
  rw [weightedNorm_sq_of_posSemidef hW, inner_toEuclideanLin_ofLp,
    h.pencilProjector_mul_inv_mulVec hA e w, mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_dotProduct, dotProduct_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

/-- **Shifted truncated spectral inverse formula over a field:** when `∀ j, d j + c ≠ 0`,
projecting `(A + c • B)⁻¹` onto `Vr = V.submatrix id e` yields
`Vr * diagonal (fun k ↦ (d (e k) + c)⁻¹) * Vrᵀ`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_smul_eq_of_ne_zero {K : Type*}
    [Field K] [DecidableEq r] {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d)
    (c : K) (hd : ∀ j, d j + c ≠ 0) (e : r → n) :
    pencilProjector B (V.submatrix id e) * (A + c • B)⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (d (e k) + c)⁻¹) * (V.submatrix id e)ᵀ :=
  (h.add_smul_right c).pencilProjector_mul_inv_eq_of_ne_zero hd e

/-- **Shifted truncated spectral inverse formula** under `(A + c • B).PosDef`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_smul_eq [DecidableEq r]
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (c : ℝ)
    (hAcB : (A + c • B).PosDef) (e : r → n) :
    pencilProjector B (V.submatrix id e) * (A + c • B)⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (d (e k) + c)⁻¹) * (V.submatrix id e)ᵀ :=
  (h.add_smul_right c).pencilProjector_mul_inv_eq hAcB e

/-- **Vector expansion of the shifted truncated spectral inverse** under `(A + c • B).PosDef`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_smul_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (c : ℝ)
    (hAcB : (A + c • B).PosDef) (e : r → n) (w : n → ℝ) :
    (pencilProjector B (V.submatrix id e) * (A + c • B)⁻¹) *ᵥ w =
      ∑ k : r, (((fun i ↦ (V.submatrix id e) i k) ⬝ᵥ w) / (d (e k) + c)) •
        (fun i ↦ (V.submatrix id e) i k) :=
  (h.add_smul_right c).pencilProjector_mul_inv_mulVec hAcB e w

/-- **Closed-form `W`-weighted norm of the shifted truncated spectral inverse** under
`(A + c • B).PosDef`. -/
public theorem IsPencilEigenbasis.weightedNorm_pencilProjector_mul_inv_add_smul_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (c : ℝ)
    (hAcB : (A + c • B).PosDef) (e : r → n) (W : Matrix n n ℝ) (w : n → ℝ) :
    _root_.Matrix.weightedNorm W
        (WithLp.toLp 2 ((pencilProjector B (V.submatrix id e) * (A + c • B)⁻¹) *ᵥ w)) =
      Real.sqrt (∑ k : r, ∑ j : r,
        (((fun m ↦ (V.submatrix id e) m j) ⬝ᵥ w) / (d (e j) + c)) *
        (((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ w) / (d (e k) + c)) *
        ((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ (W *ᵥ fun m ↦ (V.submatrix id e) m j))) :=
  (h.add_smul_right c).weightedNorm_pencilProjector_mul_inv_mulVec hAcB e W w

/-- Squared `W`-weighted norm formula for
`(pencilProjector B (V.submatrix id e) * (A + c • B)⁻¹) *ᵥ w` when `(A + c • B).PosDef` and
`W.PosSemidef`. -/
public theorem IsPencilEigenbasis.weightedNorm_sq_pencilProjector_mul_inv_add_smul_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (c : ℝ)
    (hAcB : (A + c • B).PosDef) (e : r → n) {W : Matrix n n ℝ} (hW : W.PosSemidef) (w : n → ℝ) :
    _root_.Matrix.weightedNorm W
        (WithLp.toLp 2 ((pencilProjector B (V.submatrix id e) * (A + c • B)⁻¹) *ᵥ w)) ^ 2 =
      ∑ k : r, ∑ j : r,
        (((fun m ↦ (V.submatrix id e) m j) ⬝ᵥ w) / (d (e j) + c)) *
        (((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ w) / (d (e k) + c)) *
        ((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ (W *ᵥ fun m ↦ (V.submatrix id e) m j)) :=
  (h.add_smul_right c).weightedNorm_sq_pencilProjector_mul_inv_mulVec hAcB e hW w

/-- Over a field, when `∀ j, 1 + d j ≠ 0`, projecting `(A + B)⁻¹` onto `Vr = V.submatrix id e`
yields `Vr * diagonal (fun k ↦ (1 + d (e k))⁻¹) * Vrᵀ`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_eq_of_ne_zero {K : Type*} [Field K]
    [DecidableEq r] {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d)
    (hd : ∀ j, 1 + d j ≠ 0) (e : r → n) :
    pencilProjector B (V.submatrix id e) * (A + B)⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (1 + d (e k))⁻¹) * (V.submatrix id e)ᵀ := by
  have hd' : ∀ j, d j + 1 ≠ 0 := fun j ↦ by rw [add_comm]; exact hd j
  simpa only [one_smul, add_comm (d _) (1 : K)] using
    h.pencilProjector_mul_inv_add_smul_eq_of_ne_zero 1 hd' e

/-- **Truncated spectral inverse formula** under `IsPencilEigenbasis A B V d` and
`(A + B).PosDef`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_eq [DecidableEq r]
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hAB : (A + B).PosDef) (e : r → n) :
    pencilProjector B (V.submatrix id e) * (A + B)⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (1 + d (e k))⁻¹) * (V.submatrix id e)ᵀ := by
  simpa only [one_smul, add_comm (d _) (1 : ℝ)] using
    h.pencilProjector_mul_inv_add_smul_eq 1 (by simpa only [one_smul] using hAB) e

/-- **Vector expansion of the unit-shifted truncated spectral inverse.** -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hAB : (A + B).PosDef) (e : r → n) (w : n → ℝ) :
    (pencilProjector B (V.submatrix id e) * (A + B)⁻¹) *ᵥ w =
      ∑ k : r, (((fun i ↦ (V.submatrix id e) i k) ⬝ᵥ w) / (1 + d (e k))) •
        (fun i ↦ (V.submatrix id e) i k) := by
  simpa only [one_smul, add_comm (d _) (1 : ℝ)] using
    h.pencilProjector_mul_inv_add_smul_mulVec 1 (by simpa only [one_smul] using hAB) e w

/-- **Closed-form `W`-weighted norm of the unit-shifted truncated spectral inverse.** -/
public theorem IsPencilEigenbasis.weightedNorm_pencilProjector_mul_inv_add_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hAB : (A + B).PosDef) (e : r → n) (W : Matrix n n ℝ) (w : n → ℝ) :
    _root_.Matrix.weightedNorm W
        (WithLp.toLp 2 ((pencilProjector B (V.submatrix id e) * (A + B)⁻¹) *ᵥ w)) =
      Real.sqrt (∑ k : r, ∑ j : r,
        (((fun m ↦ (V.submatrix id e) m j) ⬝ᵥ w) / (1 + d (e j))) *
        (((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ w) / (1 + d (e k))) *
        ((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ (W *ᵥ fun m ↦ (V.submatrix id e) m j))) := by
  simpa only [one_smul, add_comm (d _) (1 : ℝ)] using
    h.weightedNorm_pencilProjector_mul_inv_add_smul_mulVec 1
      (by simpa only [one_smul] using hAB) e W w

/-- Squared `W`-weighted norm formula for `(pencilProjector B (V.submatrix id e) * (A + B)⁻¹) *ᵥ w`
when `(A + B).PosDef` and `W.PosSemidef`. -/
public theorem IsPencilEigenbasis.weightedNorm_sq_pencilProjector_mul_inv_add_mulVec
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (hAB : (A + B).PosDef) (e : r → n) {W : Matrix n n ℝ} (hW : W.PosSemidef) (w : n → ℝ) :
    _root_.Matrix.weightedNorm W
        (WithLp.toLp 2 ((pencilProjector B (V.submatrix id e) * (A + B)⁻¹) *ᵥ w)) ^ 2 =
      ∑ k : r, ∑ j : r,
        (((fun m ↦ (V.submatrix id e) m j) ⬝ᵥ w) / (1 + d (e j))) *
        (((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ w) / (1 + d (e k))) *
        ((fun m ↦ (V.submatrix id e) m k) ⬝ᵥ (W *ᵥ fun m ↦ (V.submatrix id e) m j)) := by
  simpa only [one_smul, add_comm (d _) (1 : ℝ)] using
    h.weightedNorm_sq_pencilProjector_mul_inv_add_smul_mulVec 1
      (by simpa only [one_smul] using hAB) e hW w

end TruncatedSpectralInverse

/-! ### 3. Rank-One `B`-Orthogonal Eigenvalue Shift Updates -/

section RankOneShiftSemiring

variable {n R : Type*} [Semiring R] [Fintype n]

/-- Rank-one metric congruence shift `δ • vecMulVec (B *ᵥ v) (B *ᵥ v)` along mode `v : n → R`. -/
public def pencilRankOneUpdate (B : Matrix n n R) (v : n → R) (δ : R) : Matrix n n R :=
  δ • vecMulVec (B *ᵥ v) (B *ᵥ v)

/-- Unfolded definition of `PaperLib.Matrix.pencilRankOneUpdate`. -/
public theorem pencilRankOneUpdate_def (B : Matrix n n R) (v : n → R) (δ : R) :
    pencilRankOneUpdate B v δ = δ • vecMulVec (B *ᵥ v) (B *ᵥ v) := by rfl

/-- Entrywise evaluation of `PaperLib.Matrix.pencilRankOneUpdate`. -/
@[simp, grind =]
public theorem pencilRankOneUpdate_apply (B : Matrix n n R) (v : n → R) (δ : R) (i j : n) :
    pencilRankOneUpdate B v δ i j = δ * ((B *ᵥ v) i * (B *ᵥ v) j) := by
  simp [pencilRankOneUpdate_def, vecMulVec_apply]

/-- Zero-shift evaluation of `PaperLib.Matrix.pencilRankOneUpdate`. -/
@[simp, grind =]
public theorem pencilRankOneUpdate_zero (B : Matrix n n R) (v : n → R) :
    pencilRankOneUpdate B v 0 = 0 := by simp [pencilRankOneUpdate_def]

/-- Zero-vector evaluation of `PaperLib.Matrix.pencilRankOneUpdate`. -/
@[simp, grind =]
public theorem pencilRankOneUpdate_zero_vec (B : Matrix n n R) (δ : R) :
    pencilRankOneUpdate B 0 δ = 0 := by simp [pencilRankOneUpdate_def]

/-- Zero-metric evaluation of `PaperLib.Matrix.pencilRankOneUpdate`. -/
@[simp, grind =]
public theorem pencilRankOneUpdate_zero_left (v : n → R) (δ : R) :
    pencilRankOneUpdate (0 : Matrix n n R) v δ = 0 := by simp [pencilRankOneUpdate_def]

end RankOneShiftSemiring

section RankOneShiftCommSemiring

variable {n R : Type*} [CommSemiring R] [Fintype n]

/-- `pencilRankOneUpdate B v δ` is symmetric over any commutative semiring. -/
@[simp]
public theorem isSymm_pencilRankOneUpdate (B : Matrix n n R) (v : n → R) (δ : R) :
    (pencilRankOneUpdate B v δ).IsSymm := by ext i j; simp [mul_comm]

private lemma vecMulVec_mulVec_eq (u v x : n → R) : vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `pencilRankOneUpdate B v δ` on an arbitrary vector `w`. -/
public theorem pencilRankOneUpdate_mulVec (B : Matrix n n R) (v w : n → R) (δ : R) :
    pencilRankOneUpdate B v δ *ᵥ w = (δ * ((B *ᵥ v) ⬝ᵥ w)) • (B *ᵥ v) := by
  rw [pencilRankOneUpdate_def, smul_mulVec, vecMulVec_mulVec_eq, smul_smul]

/-- **Single-mode shift on a `B`-orthogonal mode.** -/
public theorem add_pencilRankOneUpdate_mulVec_of_ortho {A B : Matrix n n R} {v₁ v₂ : n → R} {d₂ : R}
    (δ : R) (hB : B.IsSymm) (hortho : v₁ ⬝ᵥ (B *ᵥ v₂) = 0) (hA₂ : A *ᵥ v₂ = d₂ • (B *ᵥ v₂)) :
    (A + pencilRankOneUpdate B v₁ δ) *ᵥ v₂ = d₂ • (B *ᵥ v₂) := by
  have hBv : (B *ᵥ v₁) ⬝ᵥ v₂ = v₁ ⬝ᵥ (B *ᵥ v₂) := by
    simp only [mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show B i j = B j i by simpa only [transpose_apply] using congr_fun₂ hB.eq j i]; ring
  rw [add_mulVec, hA₂, pencilRankOneUpdate_mulVec, hBv, hortho, mul_zero, zero_smul, add_zero]

/-- **Single-mode eigenvalue shift on a `B`-normalized mode.** -/
public theorem add_pencilRankOneUpdate_mulVec_self {A B : Matrix n n R} {v₁ : n → R} {d₁ : R}
    (δ : R) (hnorm : v₁ ⬝ᵥ (B *ᵥ v₁) = 1) (hA₁ : A *ᵥ v₁ = d₁ • (B *ᵥ v₁)) :
    (A + pencilRankOneUpdate B v₁ δ) *ᵥ v₁ = (d₁ + δ) • (B *ᵥ v₁) := by
  rw [add_mulVec, hA₁, pencilRankOneUpdate_mulVec, dotProduct_comm (B *ᵥ v₁) v₁, hnorm, mul_one,
    ← add_smul]

/-- **Combined single-mode shift theorem** on a `B`-normalized mode `v₁` and a `B`-orthogonal mode
`v₂`. -/
public theorem add_pencilRankOneUpdate_mulVec_pair {A B : Matrix n n R} {v₁ v₂ : n → R}
    {d₁ d₂ : R} (δ : R) (hB : B.IsSymm) (hnorm : v₁ ⬝ᵥ (B *ᵥ v₁) = 1)
    (hortho : v₁ ⬝ᵥ (B *ᵥ v₂) = 0) (hA₁ : A *ᵥ v₁ = d₁ • (B *ᵥ v₁))
    (hA₂ : A *ᵥ v₂ = d₂ • (B *ᵥ v₂)) :
    (A + pencilRankOneUpdate B v₁ δ) *ᵥ v₂ = d₂ • (B *ᵥ v₂) ∧
      (A + pencilRankOneUpdate B v₁ δ) *ᵥ v₁ = (d₁ + δ) • (B *ᵥ v₁) :=
  ⟨add_pencilRankOneUpdate_mulVec_of_ortho δ hB hortho hA₂,
    add_pencilRankOneUpdate_mulVec_self δ hnorm hA₁⟩

end RankOneShiftCommSemiring

section RankOneShiftEigenbasis

/-- For `0 ≤ δ` over `ℝ`, `pencilRankOneUpdate B v δ` is positive semidefinite. -/
public theorem posSemidef_pencilRankOneUpdate {n : Type*} [Fintype n] (B : Matrix n n ℝ)
    (v : n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : (pencilRankOneUpdate B v δ).PosSemidef := by
  rw [pencilRankOneUpdate_def]
  simpa only [star_trivial] using (posSemidef_vecMulVec_self_star (B *ᵥ v)).smul hδ

/-- **Multi-mode eigenvalue shift on `IsPencilEigenbasis A B V d`.** -/
public theorem IsPencilEigenbasis.add_sum_pencilRankOneUpdate {n R : Type*} [CommRing R]
    [Fintype n] [DecidableEq n] {A B V : Matrix n n R} {d : n → R}
    (h : IsPencilEigenbasis A B V d) (s : Finset n) (δ : n → R) :
    IsPencilEigenbasis
      (A + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i))
      B V (fun j ↦ if j ∈ s then d j + δ j else d j) := by
  refine isPencilEigenbasis_of_mulVec_cols h.1 fun j ↦ ?_
  rw [add_mulVec, h.mulVec_col j, sum_mulVec]
  have hterm : ∀ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i) *ᵥ (fun m ↦ V m j) =
      if i = j then δ j • (B *ᵥ fun m ↦ V m j) else 0 := fun i _ ↦ by
    rw [pencilRankOneUpdate_mulVec, dotProduct_comm, h.col_dotProduct_mulVec_col j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hj : j ∈ s <;> simp [hj, add_smul]

/-- **Canonical positive-definiteness criterion** for `A + ∑ i ∈ s, pencilRankOneUpdate ...` under
`IsPencilEigenbasis A B V d`. -/
public theorem IsPencilEigenbasis.posDef_add_sum_pencilRankOneUpdate_iff {n : Type*} [Fintype n]
    [DecidableEq n] {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (s : Finset n) (δ : n → ℝ) :
    (A + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)).PosDef ↔
      ∀ j, 0 < (if j ∈ s then d j + δ j else d j) :=
  (h.add_sum_pencilRankOneUpdate s δ).posDef_iff

/-- **Shifted positive-definiteness criterion** for
`A + (∑ i ∈ s, pencilRankOneUpdate ...) + c • B` under `IsPencilEigenbasis A B V d`. -/
public theorem IsPencilEigenbasis.posDef_add_sum_pencilRankOneUpdate_add_smul_iff {n : Type*}
    [Fintype n] [DecidableEq n] {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) (s : Finset n) (δ : n → ℝ) (c : ℝ) :
    (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + c • B).PosDef ↔
      ∀ j, -c < (if j ∈ s then d j + δ j else d j) :=
  (h.add_sum_pencilRankOneUpdate s δ).posDef_add_smul_iff c

/-- Positive-definiteness criterion for `A + (∑ i ∈ s, pencilRankOneUpdate ...) + B` under
`IsPencilEigenbasis A B V d`. -/
public theorem IsPencilEigenbasis.posDef_add_sum_pencilRankOneUpdate_add_iff {n : Type*} [Fintype n]
    [DecidableEq n] {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d)
    (s : Finset n) (δ : n → ℝ) :
    (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + B).PosDef ↔
      ∀ j, -1 < (if j ∈ s then d j + δ j else d j) := by
  simpa only [one_smul] using h.posDef_add_sum_pencilRankOneUpdate_add_smul_iff s δ 1

/-- **Canonical projected inverse formula over a field under complementary rank-one updates:**
when every shifted eigenvalue is nonzero and `∀ k, e k ∉ s`, projecting `(A + update)⁻¹` onto
`V.submatrix id e` depends only on the unshifted eigenvalues `d (e k)`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq_of_ne_zero
    {n r K : Type*} [Field K] [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {A B V : Matrix n n K} {d : n → K} (h : IsPencilEigenbasis A B V d) {s : Finset n}
    {δ : n → K} (hnd : ∀ j, (if j ∈ s then d j + δ j else d j) ≠ 0)
    {e : r → n} (he : ∀ k : r, e k ∉ s) :
    pencilProjector B (V.submatrix id e) *
        (A + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i))⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (d (e k))⁻¹) * (V.submatrix id e)ᵀ := by
  rw [(h.add_sum_pencilRankOneUpdate s δ).pencilProjector_mul_inv_eq_of_ne_zero hnd e]
  congr 2; ext k j; simp [he]

/-- **Canonical projected inverse formula under complementary rank-one stabilization** when
`(A + update).PosDef` and `∀ k, e k ∉ s`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq_of_posDef
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) {s : Finset n}
    {δ : n → ℝ} (hPos : (A + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)).PosDef)
    {e : r → n} (he : ∀ k : r, e k ∉ s) :
    pencilProjector B (V.submatrix id e) *
        (A + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i))⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (d (e k))⁻¹) * (V.submatrix id e)ᵀ :=
  h.pencilProjector_mul_inv_add_sum_update_eq_of_ne_zero
    (fun j ↦ ((h.posDef_add_sum_pencilRankOneUpdate_iff s δ).mp hPos j).ne') he

/-- **Invariance of the canonical truncated projected inverse** when both `A` and `A + update`
are positive definite and `∀ k, e k ∉ s`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq_inv
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) (hA : A.PosDef) {s : Finset n} {δ : n → ℝ}
    (hPos : (A + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)).PosDef)
    {e : r → n} (he : ∀ k : r, e k ∉ s) :
    pencilProjector B (V.submatrix id e) *
        (A + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i))⁻¹ =
      pencilProjector B (V.submatrix id e) * A⁻¹ := by
  classical
  rw [h.pencilProjector_mul_inv_add_sum_update_eq_of_posDef hPos he,
    h.pencilProjector_mul_inv_eq hA e]

/-- **Shifted projected inverse formula under complementary rank-one stabilization** for
`(A + update + c • B)⁻¹` when `(A + update + c • B).PosDef` and `∀ k, e k ∉ s`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_add_smul_eq
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
    {A B V : Matrix n n ℝ} {d : n → ℝ} (h : IsPencilEigenbasis A B V d) (c : ℝ) {s : Finset n}
    {δ : n → ℝ}
    (hPos : (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + c • B).PosDef)
    {e : r → n} (he : ∀ k : r, e k ∉ s) :
    pencilProjector B (V.submatrix id e) *
        (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + c • B)⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (d (e k) + c)⁻¹) * (V.submatrix id e)ᵀ := by
  have hPos' : ((A + c • B) + ∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)).PosDef := by
    rwa [add_right_comm]
  have hres := (h.add_smul_right c).pencilProjector_mul_inv_add_sum_update_eq_of_posDef hPos' he
  rwa [add_right_comm] at hres

/-- **Invariance of the shifted truncated projected inverse** when both `A + c • B` and
`A + update + c • B` are positive definite and `∀ k, e k ∉ s`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_add_smul_eq_inv_add_smul
    {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n] {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) (c : ℝ) (hAcB : (A + c • B).PosDef) {s : Finset n}
    {δ : n → ℝ}
    (hPos : (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + c • B).PosDef)
    {e : r → n} (he : ∀ k : r, e k ∉ s) :
    pencilProjector B (V.submatrix id e) *
        (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + c • B)⁻¹ =
      pencilProjector B (V.submatrix id e) * (A + c • B)⁻¹ := by
  classical
  rw [h.pencilProjector_mul_inv_add_sum_update_add_smul_eq c hPos he,
    h.pencilProjector_mul_inv_add_smul_eq c hAcB e]

/-- **Unit-shifted projected inverse formula under complementary rank-one stabilization**
(valid even when `A + B` is indefinite, provided `(A + update + B).PosDef` and `∀ k, e k ∉ s`). -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r] {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) {s : Finset n} {δ : n → ℝ}
    (hPos : (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + B).PosDef)
    {e : r → n} (he : ∀ k : r, e k ∉ s) :
    pencilProjector B (V.submatrix id e) *
        (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + B)⁻¹ =
      V.submatrix id e * diagonal (fun k ↦ (1 + d (e k))⁻¹) * (V.submatrix id e)ᵀ := by
  simpa only [one_smul, add_comm (d _) (1 : ℝ)] using
    h.pencilProjector_mul_inv_add_sum_update_add_smul_eq 1 (by simpa only [one_smul] using hPos) he

/-- **Invariance of the unit-shifted truncated projected inverse** when both `A + B` and
`A + update + B` are positive definite and `∀ k, e k ∉ s`. -/
public theorem IsPencilEigenbasis.pencilProjector_mul_inv_add_sum_update_eq_inv_add {n r : Type*}
    [Fintype n] [Fintype r] [DecidableEq n] {A B V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis A B V d) (hAB : (A + B).PosDef) {s : Finset n} {δ : n → ℝ}
    (hPos : (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + B).PosDef)
    {e : r → n} (he : ∀ k : r, e k ∉ s) :
    pencilProjector B (V.submatrix id e) *
        (A + (∑ i ∈ s, pencilRankOneUpdate B (fun m ↦ V m i) (δ i)) + B)⁻¹ =
      pencilProjector B (V.submatrix id e) * (A + B)⁻¹ := by
  simpa only [one_smul] using
    h.pencilProjector_mul_inv_add_sum_update_add_smul_eq_inv_add_smul 1
      (by simpa only [one_smul] using hAB) (by simpa only [one_smul] using hPos) he

end RankOneShiftEigenbasis

/-! ### 4. Weighted Dual Pairing and Exact `W`-Weighted Rank-One Operator Bound -/

private lemma posDef_of_loewner_one_le {n : Type*} [DecidableEq n] {W : Matrix n n ℝ}
    (hle : (1 : Matrix n n ℝ) ≤ W) : W.PosDef := by
  simpa only [add_sub_cancel] using
    (_root_.Matrix.PosDef.one (n := n) (R := ℝ)).add_posSemidef (_root_.Matrix.le_iff.mp hle)

section WeightedRankOne

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Exact `W`-weighted norm of a rank-one outer product action** for any matrix `W`:
`weightedNorm W ((vecMulVec u v) *ᵥ x) = |v ⬝ᵥ x| * weightedNorm W u`. -/
public theorem weightedNorm_vecMulVec_mulVec (W : Matrix n n ℝ) (u v x : n → ℝ) :
    _root_.Matrix.weightedNorm W (WithLp.toLp 2 (vecMulVec u v *ᵥ x)) =
      |v ⬝ᵥ x| * _root_.Matrix.weightedNorm W (WithLp.toLp 2 u) := by
  rw [show WithLp.toLp 2 (vecMulVec u v *ᵥ x) = (v ⬝ᵥ x) • WithLp.toLp 2 u by
    ext i; simp [vecMulVec_mulVec_eq], weightedNorm_smul]

/-- **Sharp `W`-weighted Cauchy–Schwarz inequality** for `W.PosDef`:
`|v ⬝ᵥ x| ≤ weightedNorm W⁻¹ v * weightedNorm W x`. -/
public theorem PosDef.abs_dotProduct_le_weightedNorm_inv_mul_weightedNorm {W : Matrix n n ℝ}
    (hW : W.PosDef) (v x : n → ℝ) :
    |v ⬝ᵥ x| ≤
      _root_.Matrix.weightedNorm W⁻¹ (WithLp.toLp 2 v) *
        _root_.Matrix.weightedNorm W (WithLp.toLp 2 x) := by
  let R : Matrix n n ℝ := CFC.sqrt W
  have hR_mul : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  have hR_det : IsUnit R.det := by
    have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW.isUnit
    rw [← hR_mul, det_mul] at hW_det
    exact isUnit_of_mul_isUnit_left hW_det
  have hR_symm : Rᵀ = R := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (_root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg W)).isHermitian.eq]
  have hR_sq : Rᵀ * R = W := by rw [hR_symm, hR_mul]
  have hRinv_sq : (R⁻¹)ᵀ * R⁻¹ = W⁻¹ := by
    rw [transpose_nonsing_inv, hR_symm]
    refine (inv_eq_left_inv ?_).symm
    rw [← hR_mul, _root_.Matrix.mul_assoc, ← _root_.Matrix.mul_assoc R⁻¹ R R,
      nonsing_inv_mul R hR_det, _root_.Matrix.one_mul, nonsing_inv_mul R hR_det]
  have hpair : v ⬝ᵥ x =
      ⟪R⁻¹.toEuclideanLin (WithLp.toLp 2 v), R.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_inner_transpose, hR_symm, ← mul_toEuclideanLin_apply,
      mul_nonsing_inv R hR_det]
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [hpair, weightedNorm_eq_norm_toEuclideanLin hRinv_sq,
    weightedNorm_eq_norm_toEuclideanLin hR_sq]
  exact abs_real_inner_le_norm _ _

/-- Isometric duality `weightedNorm W (W⁻¹ *ᵥ v) = weightedNorm W⁻¹ v` for `W.PosDef`. -/
public theorem PosDef.weightedNorm_mulVec_inv_eq {W : Matrix n n ℝ} (hW : W.PosDef) (v : n → ℝ) :
    _root_.Matrix.weightedNorm W (WithLp.toLp 2 (W⁻¹ *ᵥ v)) =
      _root_.Matrix.weightedNorm W⁻¹ (WithLp.toLp 2 v) := by
  have hW_det : IsUnit W.det := (isUnit_iff_isUnit_det W).mp hW.isUnit
  rw [weightedNorm_def, weightedNorm_def, inner_toEuclideanLin_ofLp, inner_toEuclideanLin_ofLp,
    mulVec_mulVec, mul_nonsing_inv W hW_det, one_mulVec, dotProduct_comm]

/-- **Attainment of equality in `W`-weighted Cauchy–Schwarz** at `x = W⁻¹ *ᵥ v`. -/
public theorem PosDef.abs_dotProduct_mulVec_inv_eq {W : Matrix n n ℝ} (hW : W.PosDef) (v : n → ℝ) :
    |v ⬝ᵥ (W⁻¹ *ᵥ v)| =
      _root_.Matrix.weightedNorm W⁻¹ (WithLp.toLp 2 v) *
        _root_.Matrix.weightedNorm W (WithLp.toLp 2 (W⁻¹ *ᵥ v)) := by
  have hnonneg : 0 ≤ v ⬝ᵥ (W⁻¹ *ᵥ v) := by
    simpa only [star_trivial] using hW.inv.posSemidef.dotProduct_mulVec_nonneg v
  rw [abs_of_nonneg hnonneg, PosDef.weightedNorm_mulVec_inv_eq hW v, ← sq,
    weightedNorm_sq_of_posSemidef hW.inv.posSemidef, inner_toEuclideanLin_ofLp]

/-- **Sharp `W`-weighted rank-one operator bound** for `W.PosDef`: `weightedNorm W` of
`(vecMulVec u v) *ᵥ x` is at most `weightedNorm W u * weightedNorm W⁻¹ v * weightedNorm W x`. -/
public theorem PosDef.weightedNorm_vecMulVec_mulVec_le {W : Matrix n n ℝ} (hW : W.PosDef)
    (u v x : n → ℝ) :
    _root_.Matrix.weightedNorm W (WithLp.toLp 2 (vecMulVec u v *ᵥ x)) ≤
      _root_.Matrix.weightedNorm W (WithLp.toLp 2 u) *
        _root_.Matrix.weightedNorm W⁻¹ (WithLp.toLp 2 v) *
        _root_.Matrix.weightedNorm W (WithLp.toLp 2 x) := by
  rw [weightedNorm_vecMulVec_mulVec]
  linarith [mul_le_mul_of_nonneg_right
    (PosDef.abs_dotProduct_le_weightedNorm_inv_mul_weightedNorm hW v x)
    (weightedNorm_nonneg W (WithLp.toLp 2 u))]

/-- **Attainment of equality in the `W`-weighted rank-one operator bound** at `x = W⁻¹ *ᵥ v`. -/
public theorem PosDef.weightedNorm_vecMulVec_mulVec_inv_eq {W : Matrix n n ℝ} (hW : W.PosDef)
    (u v : n → ℝ) :
    _root_.Matrix.weightedNorm W (WithLp.toLp 2 (vecMulVec u v *ᵥ (W⁻¹ *ᵥ v))) =
      _root_.Matrix.weightedNorm W (WithLp.toLp 2 u) *
        _root_.Matrix.weightedNorm W⁻¹ (WithLp.toLp 2 v) *
        _root_.Matrix.weightedNorm W (WithLp.toLp 2 (W⁻¹ *ᵥ v)) := by
  rw [weightedNorm_vecMulVec_mulVec, PosDef.abs_dotProduct_mulVec_inv_eq hW v]; ring

/-- **Loewner inverse bound under `1 ≤ W`**: if `(1 : Matrix n n ℝ) ≤ W`, then `W⁻¹ ≤ 1`. -/
public theorem nonsing_inv_le_one_of_one_le {W : Matrix n n ℝ} (hle : (1 : Matrix n n ℝ) ≤ W) :
    W⁻¹ ≤ (1 : Matrix n n ℝ) := by
  simpa only [inv_one] using (_root_.Matrix.PosDef.one (n := n) (R := ℝ)).inv_le_inv hle

/-- Quadratic-form bound `v ⬝ᵥ (W⁻¹ *ᵥ v) ≤ v ⬝ᵥ v` when `1 ≤ W` in the Loewner order. -/
public theorem dotProduct_inv_mulVec_le_of_one_le {W : Matrix n n ℝ} (hle : (1 : Matrix n n ℝ) ≤ W)
    (v : n → ℝ) : v ⬝ᵥ (W⁻¹ *ᵥ v) ≤ v ⬝ᵥ v := by
  have hpsd : (1 - W⁻¹).PosSemidef := _root_.Matrix.le_iff.mp (nonsing_inv_le_one_of_one_le hle)
  have hnonneg : 0 ≤ v ⬝ᵥ ((1 - W⁻¹) *ᵥ v) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub] at hnonneg; linarith

/-- Dual norm contraction `weightedNorm W⁻¹ x ≤ ‖x‖` when `1 ≤ W` in the Loewner order. -/
public theorem weightedNorm_inv_le_norm_of_one_le {W : Matrix n n ℝ} (hle : (1 : Matrix n n ℝ) ≤ W)
    (x : EuclideanSpace ℝ n) : _root_.Matrix.weightedNorm W⁻¹ x ≤ ‖x‖ := by
  have h1 : ⟪x, W⁻¹.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ (W⁻¹ *ᵥ x.ofLp) := by
    simpa only [toEuclideanCLM_apply] using inner_toEuclideanCLM W⁻¹ x x
  have h2 : ⟪x, (1 : Matrix n n ℝ).toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ x.ofLp := by
    simpa only [toEuclideanCLM_apply, one_mulVec] using
      inner_toEuclideanCLM (1 : Matrix n n ℝ) x x
  rw [← weightedNorm_one x, weightedNorm_def, weightedNorm_def, h1, h2]
  exact Real.sqrt_le_sqrt (dotProduct_inv_mulVec_le_of_one_le hle x.ofLp)

/-- For a Euclidean unit vector `‖x‖ = 1` and `1 ≤ W`, `weightedNorm W⁻¹ x ≤ 1`. -/
public theorem weightedNorm_inv_le_one_of_one_le {W : Matrix n n ℝ} (hle : (1 : Matrix n n ℝ) ≤ W)
    {x : EuclideanSpace ℝ n} (hx : ‖x‖ = 1) : _root_.Matrix.weightedNorm W⁻¹ x ≤ 1 :=
  (weightedNorm_inv_le_norm_of_one_le hle x).trans_eq hx

/-- At `W = 1`, `weightedNorm (1 : Matrix n n ℝ)⁻¹ x = ‖x‖` (in particular `= 1` when `‖x‖ = 1`). -/
public theorem weightedNorm_inv_one (x : EuclideanSpace ℝ n) :
    _root_.Matrix.weightedNorm (1 : Matrix n n ℝ)⁻¹ x = ‖x‖ := by
  rw [inv_one, weightedNorm_one]

/-- When `1 ≤ W`, `weightedNorm W ((vecMulVec u v) *ᵥ x)` is bounded by
`weightedNorm W u * ‖v‖₂ * weightedNorm W x`. -/
public theorem weightedNorm_vecMulVec_mulVec_le_of_one_le {W : Matrix n n ℝ}
    (hle : (1 : Matrix n n ℝ) ≤ W) (u v x : n → ℝ) :
    _root_.Matrix.weightedNorm W (WithLp.toLp 2 (vecMulVec u v *ᵥ x)) ≤
      _root_.Matrix.weightedNorm W (WithLp.toLp 2 u) * ‖WithLp.toLp 2 v‖ *
        _root_.Matrix.weightedNorm W (WithLp.toLp 2 x) := by
  refine (PosDef.weightedNorm_vecMulVec_mulVec_le (posDef_of_loewner_one_le hle) u v x).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (weightedNorm_nonneg W (WithLp.toLp 2 x))
  exact mul_le_mul_of_nonneg_left (weightedNorm_inv_le_norm_of_one_le hle (WithLp.toLp 2 v))
    (weightedNorm_nonneg W (WithLp.toLp 2 u))

end WeightedRankOne

/-! ### 5. Private Non-Vacuity Examples -/

section NonVacuity

example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 3]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    let V : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, (1 / 2 : ℝ)]
    let d : Fin 2 → ℝ := ![2, (3 / 4 : ℝ)]
    let e : Fin 1 → Fin 2 := fun _ ↦ 1
    B.PosDef ∧ A.PosDef ∧ IsPencilEigenbasis A B V d ∧
      pencilProjector B (V.submatrix id e) * A⁻¹ =
        V.submatrix id e * diagonal (fun k ↦ (d (e k))⁻¹) * (V.submatrix id e)ᵀ := by
  dsimp only
  have hB : (diagonal ![1, (4 : ℝ)]).PosDef :=
    _root_.Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA : (diagonal ![2, (3 : ℝ)]).PosDef :=
    _root_.Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hVd : IsPencilEigenbasis (diagonal ![2, (3 : ℝ)]) (diagonal ![1, (4 : ℝ)])
      (diagonal ![1, (1 / 2 : ℝ)]) ![2, (3 / 4 : ℝ)] :=
    isPencilEigenbasis_iff.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num,
      by ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num⟩
  exact ⟨hB, hA, hVd, hVd.pencilProjector_mul_inv_eq hA _⟩

example :
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
    let u : Fin 2 → ℝ := ![1, 0]
    let v : Fin 2 → ℝ := ![0, 1]
    let x : Fin 2 → ℝ := W⁻¹ *ᵥ v
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ W ∧
      _root_.Matrix.weightedNorm W (WithLp.toLp 2 (vecMulVec u v *ᵥ x)) =
        _root_.Matrix.weightedNorm W (WithLp.toLp 2 u) *
          _root_.Matrix.weightedNorm W⁻¹ (WithLp.toLp 2 v) *
          _root_.Matrix.weightedNorm W (WithLp.toLp 2 x) := by
  dsimp only
  set W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  have hle : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ W := by
    rw [_root_.Matrix.le_iff, show W - 1 = diagonal ![0, (3 : ℝ)] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [W]; norm_num]
    exact PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  exact ⟨hle, PosDef.weightedNorm_vecMulVec_mulVec_inv_eq (posDef_of_loewner_one_le hle) ![1, 0]
    ![0, 1]⟩

end NonVacuity

end PaperLib.Matrix
