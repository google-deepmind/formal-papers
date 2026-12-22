/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Realify

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Matrix-Valued Frobenius Least Squares, Real Stacking, and Box Projection

This module develops matrix-valued Frobenius Tikhonov regularization, complex-to-real block-column
stacking, and entrywise Frobenius box projection over `𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Block Frobenius identities (`Matrix.frobenius_norm_sq_fromCols`,
   `Matrix.frobenius_norm_sq_fromRows`)**: additivity of the squared Frobenius norm across
   horizontal and vertical block partitions.
2. **Complex-to-real block-column stacking (`Matrix.realStack`)**: stacking real and imaginary
   parts vertically via `Matrix.fromRows (X.map RCLike.re) (X.map RCLike.im)`, multiplication
   compatibility `(A * X).realStack = A.realify * X.realStack`, Frobenius norm preservation
   `‖X.realStack‖ ^ 2 = ‖X‖ ^ 2`, and Frobenius norm doubling `‖A.realify‖ ^ 2 = 2 * ‖A‖ ^ 2`.
3. **Matrix Frobenius Tikhonov regularization (`Matrix.frobeniusRidgeObj`,
   `Matrix.frobeniusRidgeSol`, `Matrix.frobeniusRidgeObj_sub_frobeniusRidgeSol`,
   `Matrix.isLeast_frobeniusRidgeObj`, `Matrix.frobeniusRidgeObj_eq_iff`)**: exact quadratic excess
   identities and unique global minimality for `‖A * X - B‖ ^ 2 + lam * ‖X - X₀‖ ^ 2`.
4. **Two-block right-multiplication Frobenius ridge regularization
   (`Matrix.frobeniusTwoBlockRightRidgeObj`, `Matrix.frobeniusTwoBlockRightRidgeSol`,
   `Matrix.frobeniusTwoBlockRightRidgeObj_sub_sol`, `Matrix.isLeast_frobeniusTwoBlockRightRidgeObj`,
   `Matrix.frobeniusTwoBlockRightRidgeObj_eq_iff`)**: exact quadratic excess and unique global
   minimality for `‖Y₁ - H * X₁‖ ^ 2 + ‖Y₂ - H * X₂‖ ^ 2 + gam * ‖H‖ ^ 2`.
5. **Entrywise Frobenius box projection (`Matrix.complexBoxClamp`)**: entrywise clamping of real and
   imaginary parts onto `[-B, B]` (`0 ≤ B`), variational characterization, and unique global
   Frobenius distance minimization on `{Z | ∀ i j, |(Z i j).re| ≤ B ∧ |(Z i j).im| ≤ B}`.

## Main declarations

- `Matrix.frobenius_norm_sq_fromCols`, `Matrix.frobenius_norm_sq_fromRows`: horizontal and vertical
  block Frobenius norm additivity.
- `Matrix.realStack`, `Matrix.realStack_mul`, `Matrix.frobenius_norm_sq_realStack`,
  `Matrix.frobenius_norm_sq_realify`: vertical real-imaginary matrix stacking and realification norm
  scaling.
- `Matrix.frobeniusRidgeObj`, `Matrix.frobeniusRidgeSol`,
  `Matrix.frobeniusRidgeObj_sub_frobeniusRidgeSol`, `Matrix.isLeast_frobeniusRidgeObj`,
  `Matrix.frobeniusRidgeObj_eq_iff`: matrix Frobenius ridge regularization.
- `Matrix.frobeniusTwoBlockRightRidgeObj`, `Matrix.frobeniusTwoBlockRightRidgeSol`,
  `Matrix.frobeniusTwoBlockRightRidgeObj_sub_sol`,
  `Matrix.isLeast_frobeniusTwoBlockRightRidgeObj`,
  `Matrix.frobeniusTwoBlockRightRidgeObj_eq_iff`: two-block right-multiplication ridge
  regularization.
- `Matrix.complexBoxClamp`, `Matrix.complexBoxClamp_mem`,
  `Matrix.isMinOn_frobenius_complexBoxClamp_iff`: unique Frobenius projection onto complex
  entrywise boxes.

## References

* Swati Bhattacharya, K. V. S. Hari, Yonina C. Eldar, *Unfolding for Joint Channel Estimation
  and Symbol Detection in MIMO Communication Systems*, arXiv:2308.08917 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Matrix

/-! ### Block and adjoint Frobenius identities -/

section BlockFrobenius

variable {𝕜 m m₁ m₂ n n₁ n₂ : Type*} [RCLike 𝕜]
  [Fintype m] [Fintype m₁] [Fintype m₂] [Fintype n] [Fintype n₁] [Fintype n₂]

private lemma frobenius_norm_sq_eq_sum_sq_norm (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- The squared Frobenius norm of a horizontal block matrix `Matrix.fromCols A B` equals
`‖A‖ ^ 2 + ‖B‖ ^ 2`. -/
@[simp, grind =]
theorem frobenius_norm_sq_fromCols (A : Matrix m n₁ 𝕜) (B : Matrix m n₂ 𝕜) :
    ‖fromCols A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq_norm, Fintype.sum_sum_type, fromCols_apply_inl,
    fromCols_apply_inr, Finset.sum_add_distrib]

/-- The squared Frobenius norm of a vertical block matrix `Matrix.fromRows A B` equals
`‖A‖ ^ 2 + ‖B‖ ^ 2`. -/
@[simp, grind =]
theorem frobenius_norm_sq_fromRows (A : Matrix m₁ n 𝕜) (B : Matrix m₂ n 𝕜) :
    ‖fromRows A B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq_norm, Fintype.sum_sum_type, fromRows_apply_inl,
    fromRows_apply_inr]

private lemma frobenius_inner_mul_left {p : Type*} [Fintype p]
    (U : Matrix m p 𝕜) (A : Matrix m n 𝕜) (V : Matrix n p 𝕜) :
    ⟪U, A * V⟫_𝕜 = ⟪Aᴴ * U, V⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end BlockFrobenius

/-! ### Complex-to-real block-column stacking and realification Frobenius norms -/

section RealStack

variable {𝕜 m n p : Type*} [RCLike 𝕜]

/-- Vertical stacking of the real and imaginary parts of a matrix `X : Matrix m n 𝕜` into
`Matrix (m ⊕ m) n ℝ`: `Matrix.fromRows (X.map RCLike.re) (X.map RCLike.im)`. -/
def realStack (X : Matrix m n 𝕜) : Matrix (m ⊕ m) n ℝ :=
  fromRows (X.map RCLike.re) (X.map RCLike.im)

/-- Definitional formula for `Matrix.realStack`. -/
theorem realStack_def (X : Matrix m n 𝕜) :
    X.realStack = fromRows (X.map RCLike.re) (X.map RCLike.im) := rfl

@[simp, grind =]
theorem realStack_apply_inl (X : Matrix m n 𝕜) (i : m) (j : n) :
    X.realStack (Sum.inl i) j = RCLike.re (X i j) := rfl

@[simp, grind =]
theorem realStack_apply_inr (X : Matrix m n 𝕜) (i : m) (j : n) :
    X.realStack (Sum.inr i) j = RCLike.im (X i j) := rfl

@[simp, grind =]
theorem realStack_zero : (0 : Matrix m n 𝕜).realStack = 0 := by
  ext a j
  rcases a with i | i <;> simp

@[simp, grind =]
theorem realStack_add (X Y : Matrix m n 𝕜) :
    (X + Y).realStack = X.realStack + Y.realStack := by
  ext a j
  rcases a with i | i <;> simp

@[simp, grind =]
theorem realStack_sub (X Y : Matrix m n 𝕜) :
    (X - Y).realStack = X.realStack - Y.realStack := by
  ext a j
  rcases a with i | i <;> simp

@[simp, grind =]
theorem realStack_smul (r : ℝ) (X : Matrix m n 𝕜) :
    (r • X).realStack = r • X.realStack := by
  ext a j
  rcases a with i | i <;> simp [RCLike.smul_re, RCLike.smul_im]

/-- Vertical real-imaginary stacking is injective. -/
theorem realStack_injective : Function.Injective (realStack (𝕜 := 𝕜) (m := m) (n := n)) := by
  intro X Y h
  ext i j
  apply RCLike.ext
  · simpa using congr_fun₂ h (Sum.inl i) j
  · simpa using congr_fun₂ h (Sum.inr i) j

@[simp]
theorem realStack_inj {X Y : Matrix m n 𝕜} : X.realStack = Y.realStack ↔ X = Y :=
  realStack_injective.eq_iff

/-- Multiplication compatibility between `Matrix.realify` and `Matrix.realStack`:
`(A * X).realStack = A.realify * X.realStack`. -/
@[simp, grind =]
theorem realStack_mul [Fintype n] (A : Matrix m n 𝕜) (X : Matrix n p 𝕜) :
    (A * X).realStack = A.realify * X.realStack := by
  ext a k
  rcases a with i | i <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, RCLike.mul_re, RCLike.mul_im,
      Finset.sum_sub_distrib, Finset.sum_add_distrib] <;> ring

/-- Vertical real-imaginary stacking preserves the squared Frobenius norm:
`‖X.realStack‖ ^ 2 = ‖X‖ ^ 2`. -/
@[simp, grind =]
theorem frobenius_norm_sq_realStack [Fintype m] [Fintype n] (X : Matrix m n 𝕜) :
    ‖X.realStack‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [realStack_def, frobenius_norm_sq_fromRows, frobenius_norm_sq_eq_sum_sq_norm,
    frobenius_norm_sq_eq_sum_sq_norm, frobenius_norm_sq_eq_sum_sq_norm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_apply, Real.norm_eq_abs, sq_abs]
  rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]
  ring

/-- Realification doubles the squared Frobenius norm:
`‖A.realify‖ ^ 2 = 2 * ‖A‖ ^ 2`. -/
@[simp, grind =]
theorem frobenius_norm_sq_realify [Fintype m] [Fintype n] (A : Matrix m n 𝕜) :
    ‖A.realify‖ ^ 2 = 2 * ‖A‖ ^ 2 := by
  have h1 : ‖A.realify‖ ^ 2 =
      ∑ a : m ⊕ m, ∑ b : n ⊕ n, ‖A.realify a b‖ ^ 2 :=
    frobenius_norm_sq_eq_sum_sq_norm A.realify
  have h2 : ‖A‖ ^ 2 =
      ∑ i : m, ∑ j : n, (RCLike.re (A i j) ^ 2 + RCLike.im (A i j) ^ 2) := by
    rw [frobenius_norm_sq_eq_sum_sq_norm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← RCLike.normSq_eq_def', RCLike.normSq_apply, sq, sq]
  rw [h1, h2]
  simp only [Fintype.sum_sum_type, realify_apply_inl_inl, realify_apply_inl_inr,
    realify_apply_inr_inl, realify_apply_inr_inr, Real.norm_eq_abs, sq_abs, neg_sq,
    Finset.sum_add_distrib, two_mul, add_left_comm, add_comm]

end RealStack

/-! ### Matrix-valued Frobenius Tikhonov regularization -/

section MatrixRidge

variable {𝕜 m n p : Type*} [RCLike 𝕜]

section Defs

variable [Fintype m] [Fintype n] [Fintype p]

/-- Matrix-valued Tikhonov/ridge objective
`‖A * X - B‖ ^ 2 + lam * ‖X - X₀‖ ^ 2` in the Frobenius norm. -/
noncomputable def frobeniusRidgeObj (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜)
    (lam : ℝ) (X : Matrix n p 𝕜) : ℝ :=
  ‖A * X - B‖ ^ 2 + lam * ‖X - X₀‖ ^ 2

/-- Definitional formula for `Matrix.frobeniusRidgeObj`. -/
theorem frobeniusRidgeObj_def (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜)
    (lam : ℝ) (X : Matrix n p 𝕜) :
    A.frobeniusRidgeObj B X₀ lam X = ‖A * X - B‖ ^ 2 + lam * ‖X - X₀‖ ^ 2 := rfl

@[simp, grind =]
theorem frobeniusRidgeObj_zero_param (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜)
    (X : Matrix n p 𝕜) :
    A.frobeniusRidgeObj B X₀ 0 X = ‖A * X - B‖ ^ 2 := by
  simp [frobeniusRidgeObj]

@[simp, grind =]
theorem frobeniusRidgeObj_self (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜)
    (lam : ℝ) :
    A.frobeniusRidgeObj B X₀ lam X₀ = ‖A * X₀ - B‖ ^ 2 := by
  simp [frobeniusRidgeObj]

end Defs

/-- Closed-form matrix Tikhonov/ridge solution
`(Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * B + (lam : 𝕜) • X₀)`. -/
noncomputable def frobeniusRidgeSol [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜) (lam : ℝ) : Matrix n p 𝕜 :=
  (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * B + (lam : 𝕜) • X₀)

/-- Definitional formula for `Matrix.frobeniusRidgeSol`. -/
theorem frobeniusRidgeSol_def [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜) (lam : ℝ) :
    A.frobeniusRidgeSol B X₀ lam =
      (Aᴴ * A + (lam : 𝕜) • 1)⁻¹ * (Aᴴ * B + (lam : 𝕜) • X₀) := rfl

@[simp, grind =]
theorem frobeniusRidgeSol_zero_matrix [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜) {lam : ℝ} (hlam : lam ≠ 0) :
    (0 : Matrix m n 𝕜).frobeniusRidgeSol B X₀ lam = X₀ := by
  have hne : (lam : 𝕜) ≠ 0 := by exact_mod_cast hlam
  have hinv : ((lam : 𝕜) • (1 : Matrix n n 𝕜))⁻¹ = (lam : 𝕜)⁻¹ • (1 : Matrix n n 𝕜) := by
    refine inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hne, one_smul]
  rw [frobeniusRidgeSol_def, conjTranspose_zero, Matrix.zero_mul, zero_add, Matrix.zero_mul,
    zero_add, hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

/-- Matrix normal equation for `Matrix.frobeniusRidgeSol`: for `0 < lam`,
`Aᴴ * (A * X_lam - B) + (lam : 𝕜) • (X_lam - X₀) = 0`. -/
theorem frobeniusRidgeSol_stationary_eq [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    let X_lam := A.frobeniusRidgeSol B X₀ lam
    Aᴴ * (A * X_lam - B) + (lam : 𝕜) • (X_lam - X₀) = 0 := by
  intro X_lam
  have hdetP : IsUnit (Aᴴ * A + (lam : 𝕜) • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one A hlam)
  have hmul : (Aᴴ * A + (lam : 𝕜) • 1) * X_lam = Aᴴ * B + (lam : 𝕜) • X₀ := by
    dsimp only [X_lam]
    rw [frobeniusRidgeSol_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hdetP, Matrix.one_mul]
  calc Aᴴ * (A * X_lam - B) + (lam : 𝕜) • (X_lam - X₀)
      = (Aᴴ * A + (lam : 𝕜) • 1) * X_lam - (Aᴴ * B + (lam : 𝕜) • X₀) := by
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
            smul_sub, Matrix.mul_assoc]
          abel
    _ = 0 := by rw [hmul, sub_self]

section Optimality

variable [Fintype m] [Fintype n] [DecidableEq n] [Fintype p]

/-- **Exact quadratic excess identity for matrix Frobenius ridge regularization.**
For `0 < lam`, setting `X_lam := A.frobeniusRidgeSol B X₀ lam`, every `X : Matrix n p 𝕜` satisfies
`A.frobeniusRidgeObj B X₀ lam X - A.frobeniusRidgeObj B X₀ lam X_lam =
  ‖A * (X - X_lam)‖ ^ 2 + lam * ‖X - X_lam‖ ^ 2`. -/
theorem frobeniusRidgeObj_sub_frobeniusRidgeSol (A : Matrix m n 𝕜) (B : Matrix m p 𝕜)
    (X₀ : Matrix n p 𝕜) {lam : ℝ} (hlam : 0 < lam) (X : Matrix n p 𝕜) :
    let X_lam := A.frobeniusRidgeSol B X₀ lam
    A.frobeniusRidgeObj B X₀ lam X - A.frobeniusRidgeObj B X₀ lam X_lam =
      ‖A * (X - X_lam)‖ ^ 2 + lam * ‖X - X_lam‖ ^ 2 := by
  intro X_lam
  set D := X - X_lam
  have hX : X = X_lam + D := (add_sub_cancel X_lam X).symm
  have hstat := frobeniusRidgeSol_stationary_eq A B X₀ hlam
  dsimp only at hstat
  have hre : RCLike.re ⟪A * X_lam - B, A * D⟫_𝕜 + lam * RCLike.re ⟪X_lam - X₀, D⟫_𝕜 = 0 := by
    have h0 : ⟪Aᴴ * (A * X_lam - B) + (lam : 𝕜) • (X_lam - X₀), D⟫_𝕜 = 0 := by
      rw [hstat, inner_zero_left]
    rw [inner_add_left, ← frobenius_inner_mul_left,
      frobenius_inner_smul_left (lam : 𝕜) (X_lam - X₀) D, RCLike.conj_ofReal] at h0
    have hre0 := congrArg RCLike.re h0
    simpa only [map_add, RCLike.re_ofReal_mul, map_zero] using hre0
  have h1 : ‖A * X - B‖ ^ 2 =
      ‖A * X_lam - B‖ ^ 2 + 2 * RCLike.re ⟪A * X_lam - B, A * D⟫_𝕜 + ‖A * D‖ ^ 2 := by
    have hsplit : A * X - B = (A * X_lam - B) + A * D := by
      rw [hX, Matrix.mul_add]
      abel
    rw [hsplit, norm_add_sq (𝕜 := 𝕜)]
  have h2 : ‖X - X₀‖ ^ 2 =
      ‖X_lam - X₀‖ ^ 2 + 2 * RCLike.re ⟪X_lam - X₀, D⟫_𝕜 + ‖D‖ ^ 2 := by
    have hsplit : X - X₀ = (X_lam - X₀) + D := by
      rw [hX]
      abel
    rw [hsplit, norm_add_sq (𝕜 := 𝕜)]
  dsimp only [frobeniusRidgeObj]
  rw [h1, h2]
  linarith

/-- For `0 < lam`, `A.frobeniusRidgeSol B X₀ lam` is a global Frobenius minimizer of
`A.frobeniusRidgeObj B X₀ lam`. -/
theorem isLeast_frobeniusRidgeObj (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜)
    {lam : ℝ} (hlam : 0 < lam) :
    IsLeast (Set.range (A.frobeniusRidgeObj B X₀ lam))
      (A.frobeniusRidgeObj B X₀ lam (A.frobeniusRidgeSol B X₀ lam)) := by
  refine ⟨⟨A.frobeniusRidgeSol B X₀ lam, rfl⟩, ?_⟩
  rintro _ ⟨X, rfl⟩
  have hid := frobeniusRidgeObj_sub_frobeniusRidgeSol A B X₀ hlam X
  dsimp only at hid
  have hnn : 0 ≤ ‖A * (X - A.frobeniusRidgeSol B X₀ lam)‖ ^ 2 +
      lam * ‖X - A.frobeniusRidgeSol B X₀ lam‖ ^ 2 := by positivity
  linarith

/-- **Unique global minimization of `Matrix.frobeniusRidgeObj`.** For `0 < lam`, a matrix `X`
attains the global minimum of `A.frobeniusRidgeObj B X₀ lam` if and only if
`X = A.frobeniusRidgeSol B X₀ lam`. -/
theorem frobeniusRidgeObj_eq_iff (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X₀ : Matrix n p 𝕜)
    {lam : ℝ} (hlam : 0 < lam) (X : Matrix n p 𝕜) :
    A.frobeniusRidgeObj B X₀ lam X =
        A.frobeniusRidgeObj B X₀ lam (A.frobeniusRidgeSol B X₀ lam) ↔
      X = A.frobeniusRidgeSol B X₀ lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (A.frobeniusRidgeObj B X₀ lam) h⟩
  have hid := frobeniusRidgeObj_sub_frobeniusRidgeSol A B X₀ hlam X
  dsimp only at hid
  rw [heq, sub_self] at hid
  have h1 : 0 ≤ ‖A * (X - A.frobeniusRidgeSol B X₀ lam)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖X - A.frobeniusRidgeSol B X₀ lam‖ ^ 2 := sq_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

end Optimality

end MatrixRidge

/-! ### Two-block right-multiplication Frobenius ridge regularization -/

section TwoBlockRightRidge

variable {𝕜 m n₁ n₂ p : Type*} [RCLike 𝕜]

/-- Two-block right-multiplication Frobenius ridge objective
`‖Y₁ - H * X₁‖ ^ 2 + ‖Y₂ - H * X₂‖ ^ 2 + gam * ‖H‖ ^ 2`. -/
noncomputable def frobeniusTwoBlockRightRidgeObj [Fintype m] [Fintype n₁] [Fintype n₂] [Fintype p]
    (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) (gam : ℝ) (H : Matrix m p 𝕜) : ℝ :=
  ‖Y₁ - H * X₁‖ ^ 2 + ‖Y₂ - H * X₂‖ ^ 2 + gam * ‖H‖ ^ 2

/-- Definitional formula for `Matrix.frobeniusTwoBlockRightRidgeObj`. -/
theorem frobeniusTwoBlockRightRidgeObj_def [Fintype m] [Fintype n₁] [Fintype n₂] [Fintype p]
    (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) (gam : ℝ) (H : Matrix m p 𝕜) :
    frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam H =
      ‖Y₁ - H * X₁‖ ^ 2 + ‖Y₂ - H * X₂‖ ^ 2 + gam * ‖H‖ ^ 2 := rfl

/-- Closed-form solution for the two-block right-multiplication Frobenius ridge problem:
`(Y₁ * X₁ᴴ + Y₂ * X₂ᴴ) * (X₁ * X₁ᴴ + X₂ * X₂ᴴ + (gam : 𝕜) • 1)⁻¹`. -/
noncomputable def frobeniusTwoBlockRightRidgeSol [Fintype n₁] [Fintype n₂] [Fintype p]
    [DecidableEq p] (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) (gam : ℝ) : Matrix m p 𝕜 :=
  (Y₁ * X₁ᴴ + Y₂ * X₂ᴴ) * (X₁ * X₁ᴴ + X₂ * X₂ᴴ + (gam : 𝕜) • 1)⁻¹

/-- Definitional formula for `Matrix.frobeniusTwoBlockRightRidgeSol`. -/
theorem frobeniusTwoBlockRightRidgeSol_def [Fintype n₁] [Fintype n₂] [Fintype p]
    [DecidableEq p] (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) (gam : ℝ) :
    frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam =
      (Y₁ * X₁ᴴ + Y₂ * X₂ᴴ) * (X₁ * X₁ᴴ + X₂ * X₂ᴴ + (gam : 𝕜) • 1)⁻¹ := rfl

@[simp, grind =]
theorem frobeniusTwoBlockRightRidgeSol_zero_right [Fintype n₁] [Fintype n₂] [Fintype p]
    [DecidableEq p] (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜) (gam : ℝ) :
    frobeniusTwoBlockRightRidgeSol Y₁ X₁ (0 : Matrix m n₂ 𝕜) (0 : Matrix p n₂ 𝕜) gam =
      Y₁ * X₁ᴴ * (X₁ * X₁ᴴ + (gam : 𝕜) • 1)⁻¹ := by
  simp [frobeniusTwoBlockRightRidgeSol_def]

section TwoBlockOptimality

variable [Fintype m] [Fintype n₁] [Fintype n₂] [Fintype p] [DecidableEq p]

omit [DecidableEq p] in
private lemma frobeniusTwoBlockRightRidgeObj_eq_ridgeObj (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) (gam : ℝ) (H : Matrix m p 𝕜) :
    frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam H =
      (fromRows X₁ᴴ X₂ᴴ).frobeniusRidgeObj (fromRows Y₁ᴴ Y₂ᴴ) 0 gam Hᴴ := by
  rw [frobeniusTwoBlockRightRidgeObj_def, frobeniusRidgeObj_def, sub_zero,
    frobenius_norm_conjTranspose H]
  have h1 : ‖Y₁ - H * X₁‖ = ‖X₁ᴴ * Hᴴ - Y₁ᴴ‖ := by
    rw [← frobenius_norm_conjTranspose (Y₁ - H * X₁), conjTranspose_sub, conjTranspose_mul,
      norm_sub_rev]
  have h2 : ‖Y₂ - H * X₂‖ = ‖X₂ᴴ * Hᴴ - Y₂ᴴ‖ := by
    rw [← frobenius_norm_conjTranspose (Y₂ - H * X₂), conjTranspose_sub, conjTranspose_mul,
      norm_sub_rev]
  have hblk : fromRows X₁ᴴ X₂ᴴ * Hᴴ - fromRows Y₁ᴴ Y₂ᴴ =
      fromRows (X₁ᴴ * Hᴴ - Y₁ᴴ) (X₂ᴴ * Hᴴ - Y₂ᴴ) := by
    ext a j
    rcases a with i | i <;> simp [Matrix.mul_apply]
  rw [h1, h2, hblk, frobenius_norm_sq_fromRows]

omit [Fintype m] in
private lemma frobeniusTwoBlockRightRidgeSol_eq_ridgeSol (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) (gam : ℝ) :
    (frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam)ᴴ =
      (fromRows X₁ᴴ X₂ᴴ).frobeniusRidgeSol (fromRows Y₁ᴴ Y₂ᴴ) 0 gam := by
  let A : Matrix (n₁ ⊕ n₂) p 𝕜 := fromRows X₁ᴴ X₂ᴴ
  let B : Matrix (n₁ ⊕ n₂) m 𝕜 := fromRows Y₁ᴴ Y₂ᴴ
  have hAA : Aᴴ * A = X₁ * X₁ᴴ + X₂ * X₂ᴴ := by
    ext i j
    simp [A, Matrix.mul_apply, Fintype.sum_sum_type]
  have hAB : Aᴴ * B = X₁ * Y₁ᴴ + X₂ * Y₂ᴴ := by
    ext i j
    simp [A, B, Matrix.mul_apply, Fintype.sum_sum_type]
  have hHerm : (X₁ * X₁ᴴ + X₂ * X₂ᴴ + (gam : 𝕜) • (1 : Matrix p p 𝕜)).IsHermitian := by
    have h1 : (X₁ * X₁ᴴ).IsHermitian := by
      simpa using isHermitian_conjTranspose_mul_self X₁ᴴ
    have h2 : (X₂ * X₂ᴴ).IsHermitian := by
      simpa using isHermitian_conjTranspose_mul_self X₂ᴴ
    have h3 : ((gam : 𝕜) • (1 : Matrix p p 𝕜)).IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, map_mul,
        RCLike.star_def, RCLike.conj_ofReal]
      split_ifs with h12 h21 <;> simp_all
    exact (h1.add h2).add h3
  rw [frobeniusTwoBlockRightRidgeSol_def, frobeniusRidgeSol_def, smul_zero, add_zero, hAA, hAB,
    conjTranspose_mul, conjTranspose_nonsing_inv, hHerm.eq, conjTranspose_add, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    add_comm (X₁ * Y₁ᴴ)]

/-- **Exact quadratic excess identity for two-block right-multiplication ridge regularization.**
For `0 < gam`, setting `H_gam := frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam`, every
`H : Matrix m p 𝕜` satisfies
`frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam H -
  frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam H_gam =
    ‖(H - H_gam) * X₁‖ ^ 2 + ‖(H - H_gam) * X₂‖ ^ 2 + gam * ‖H - H_gam‖ ^ 2`. -/
theorem frobeniusTwoBlockRightRidgeObj_sub_sol (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) {gam : ℝ} (hgam : 0 < gam) (H : Matrix m p 𝕜) :
    let H_gam := frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam
    frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam H -
        frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam H_gam =
      ‖(H - H_gam) * X₁‖ ^ 2 + ‖(H - H_gam) * X₂‖ ^ 2 + gam * ‖H - H_gam‖ ^ 2 := by
  intro H_gam
  rw [frobeniusTwoBlockRightRidgeObj_eq_ridgeObj Y₁ X₁ Y₂ X₂ gam H,
    frobeniusTwoBlockRightRidgeObj_eq_ridgeObj Y₁ X₁ Y₂ X₂ gam H_gam,
    frobeniusTwoBlockRightRidgeSol_eq_ridgeSol Y₁ X₁ Y₂ X₂ gam,
    frobeniusRidgeObj_sub_frobeniusRidgeSol _ _ _ hgam Hᴴ,
    ← frobeniusTwoBlockRightRidgeSol_eq_ridgeSol Y₁ X₁ Y₂ X₂ gam,
    ← conjTranspose_sub, frobenius_norm_conjTranspose (H - H_gam)]
  have hmul : fromRows X₁ᴴ X₂ᴴ * (H - H_gam)ᴴ =
      fromRows (((H - H_gam) * X₁)ᴴ) (((H - H_gam) * X₂)ᴴ) := by
    ext a j
    rcases a with i | i <;> simp [Matrix.mul_apply]
  rw [hmul, frobenius_norm_sq_fromRows, frobenius_norm_conjTranspose, frobenius_norm_conjTranspose]

/-- For `0 < gam`, `frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam` is a global minimizer of
`frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam`. -/
theorem isLeast_frobeniusTwoBlockRightRidgeObj (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) {gam : ℝ} (hgam : 0 < gam) :
    IsLeast (Set.range (frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam))
      (frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam
        (frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam)) := by
  refine ⟨⟨frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam, rfl⟩, ?_⟩
  rintro _ ⟨H, rfl⟩
  have hid := frobeniusTwoBlockRightRidgeObj_sub_sol Y₁ X₁ Y₂ X₂ hgam H
  dsimp only at hid
  have hnn : 0 ≤ ‖(H - frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam) * X₁‖ ^ 2 +
      ‖(H - frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam) * X₂‖ ^ 2 +
      gam * ‖H - frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam‖ ^ 2 := by positivity
  linarith

/-- **Unique global minimization of `Matrix.frobeniusTwoBlockRightRidgeObj`.** For `0 < gam`, a
matrix `H` attains the global minimum of `frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam` if and
only if `H = frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam`. -/
theorem frobeniusTwoBlockRightRidgeObj_eq_iff (Y₁ : Matrix m n₁ 𝕜) (X₁ : Matrix p n₁ 𝕜)
    (Y₂ : Matrix m n₂ 𝕜) (X₂ : Matrix p n₂ 𝕜) {gam : ℝ} (hgam : 0 < gam) (H : Matrix m p 𝕜) :
    frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam H =
        frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam
          (frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam) ↔
      H = frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg (frobeniusTwoBlockRightRidgeObj Y₁ X₁ Y₂ X₂ gam) h⟩
  have hid := frobeniusTwoBlockRightRidgeObj_sub_sol Y₁ X₁ Y₂ X₂ hgam H
  dsimp only at hid
  rw [heq, sub_self] at hid
  have h1 : 0 ≤ ‖(H - frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam) * X₁‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖(H - frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam) * X₂‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖H - frobeniusTwoBlockRightRidgeSol Y₁ X₁ Y₂ X₂ gam‖ ^ 2 := sq_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)))

end TwoBlockOptimality

end TwoBlockRightRidge

/-! ### Entrywise Frobenius box projection -/

section ComplexBoxProjection

variable {𝕜 m n : Type*} [RCLike 𝕜]

/-- Entrywise clamping of real and imaginary parts of `W : Matrix m n 𝕜` onto `[-B, B]`:
`(complexBoxClamp B W) i j = max (-B) (min B (re (W i j))) + max (-B) (min B (im (W i j))) * I`. -/
noncomputable def complexBoxClamp (B : ℝ) (W : Matrix m n 𝕜) : Matrix m n 𝕜 :=
  Matrix.of fun i j ↦
    ((max (-B) (min B (RCLike.re (W i j))) : ℝ) : 𝕜) +
      ((max (-B) (min B (RCLike.im (W i j))) : ℝ) : 𝕜) * (RCLike.I : 𝕜)

/-- Definitional formula for `Matrix.complexBoxClamp`. -/
theorem complexBoxClamp_def (B : ℝ) (W : Matrix m n 𝕜) :
    complexBoxClamp B W = Matrix.of fun i j ↦
      ((max (-B) (min B (RCLike.re (W i j))) : ℝ) : 𝕜) +
        ((max (-B) (min B (RCLike.im (W i j))) : ℝ) : 𝕜) * (RCLike.I : 𝕜) := rfl

@[simp, grind =]
theorem complexBoxClamp_re (B : ℝ) (W : Matrix m n 𝕜) (i : m) (j : n) :
    RCLike.re (complexBoxClamp B W i j) = max (-B) (min B (RCLike.re (W i j))) := by
  simp [complexBoxClamp, RCLike.mul_re]

@[simp, grind =]
theorem complexBoxClamp_im {B : ℝ} (hB : 0 ≤ B) (W : Matrix m n 𝕜) (i : m) (j : n) :
    RCLike.im (complexBoxClamp B W i j) = max (-B) (min B (RCLike.im (W i j))) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have him0 : RCLike.im (W i j) = 0 := RCLike.im_eq_zero hI _
    have hclamp : max (-B) (min B (0 : ℝ)) = 0 := by
      rw [min_eq_right hB, max_eq_right (neg_nonpos.mpr hB)]
    simp [complexBoxClamp, hI, him0, hclamp]
  · simp [complexBoxClamp, RCLike.mul_im, hI]

/-- Whenever `0 ≤ B`, `complexBoxClamp B W` belongs to the entrywise `[-B, B]` box. -/
theorem complexBoxClamp_mem {B : ℝ} (hB : 0 ≤ B) (W : Matrix m n 𝕜) :
    ∀ i j, |RCLike.re (complexBoxClamp B W i j)| ≤ B ∧
      |RCLike.im (complexBoxClamp B W i j)| ≤ B := by
  intro i j
  rw [complexBoxClamp_re, complexBoxClamp_im hB, abs_le, abs_le]
  exact ⟨⟨le_max_left (-B) _, max_le (by linarith) (min_le_left B _)⟩,
    ⟨le_max_left (-B) _, max_le (by linarith) (min_le_left B _)⟩⟩

/-- Every matrix already inside the entrywise `[-B, B]` box (`0 ≤ B`) is fixed by
`complexBoxClamp B`. -/
@[simp]
theorem complexBoxClamp_eq_self {B : ℝ} (hB : 0 ≤ B) {W : Matrix m n 𝕜}
    (hW : ∀ i j, |RCLike.re (W i j)| ≤ B ∧ |RCLike.im (W i j)| ≤ B) :
    complexBoxClamp B W = W := by
  ext i j
  obtain ⟨hre, him⟩ := abs_le.mp (hW i j).1, abs_le.mp (hW i j).2
  apply RCLike.ext
  · rw [complexBoxClamp_re, min_eq_right hre.2, max_eq_right hre.1]
  · rw [complexBoxClamp_im hB, min_eq_right him.2, max_eq_right him.1]

/-- **Unique global Frobenius projection onto an entrywise complex box.** For `0 ≤ B`,
`Z = complexBoxClamp B W` if and only if `Z` belongs to `{M | ∀ i j, |re(M i j)| ≤ B ∧
|im(M i j)| ≤ B}` and minimizes `M ↦ ‖M - W‖ ^ 2` on that box. -/
theorem isMinOn_frobenius_complexBoxClamp_iff [Fintype m] [Fintype n]
    {B : ℝ} (hB : 0 ≤ B) (W Z : Matrix m n 𝕜) :
    let box : Set (Matrix m n 𝕜) :=
      {M | ∀ i j, |RCLike.re (M i j)| ≤ B ∧ |RCLike.im (M i j)| ≤ B}
    (Z ∈ box ∧ IsMinOn (fun M ↦ ‖M - W‖ ^ 2) box Z) ↔ Z = complexBoxClamp B W := by
  intro box
  let l : (m ⊕ m) × n → ℝ := fun _ ↦ -B
  let u : (m ⊕ m) × n → ℝ := fun _ ↦ B
  have hlu : l ≤ u := fun _ ↦ by linarith
  let toVec : Matrix m n 𝕜 → ((m ⊕ m) × n → ℝ) := fun M p ↦ M.realStack p.1 p.2
  have hmem_iff : ∀ M : Matrix m n 𝕜, M ∈ box ↔ toVec M ∈ Set.Icc l u := by
    intro M
    simp only [box, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, Prod.forall, Sum.forall,
      toVec, l, u, realStack_apply_inl, realStack_apply_inr, abs_le]
    exact ⟨fun h ↦ ⟨⟨fun i j ↦ (h i j).1.1, fun i j ↦ (h i j).2.1⟩,
        ⟨fun i j ↦ (h i j).1.2, fun i j ↦ (h i j).2.2⟩⟩,
      fun h i j ↦ ⟨⟨h.1.1 i j, h.2.1 i j⟩, ⟨h.1.2 i j, h.2.2 i j⟩⟩⟩
  have hdist : ∀ M : Matrix m n 𝕜,
      ‖M - W‖ ^ 2 = (toVec M - toVec W) ⬝ᵥ (toVec M - toVec W) := by
    intro M
    rw [← frobenius_norm_sq_realStack (M - W), frobenius_norm_sq_eq_sum_sq_norm]
    simp only [dotProduct, Pi.sub_apply, toVec, realStack_sub, Matrix.sub_apply,
      Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    simp only [sq]
  have hclamp_vec : toVec (complexBoxClamp B W) = AugmentedLagrangian.clampBox l u (toVec W) := by
    ext ⟨a, j⟩
    rcases a with i | i
    · simp [toVec, AugmentedLagrangian.clampBox_apply, l, u, realStack_apply_inl]
    · simp [toVec, AugmentedLagrangian.clampBox_apply, l, u, realStack_apply_inr,
        complexBoxClamp_im hB]
  constructor
  · rintro ⟨hZ_box, hZ_min⟩
    have hZ_icc : toVec Z ∈ Set.Icc l u := (hmem_iff Z).mp hZ_box
    have hmin_vec : IsMinOn (fun q ↦ (q - toVec W) ⬝ᵥ (q - toVec W)) (Set.Icc l u) (toVec Z) := by
      rintro q hq
      let M : Matrix m n 𝕜 := Matrix.of fun i j ↦
        (q (Sum.inl i, j) : 𝕜) + (q (Sum.inr i, j) : 𝕜) * (RCLike.I : 𝕜)
      have hM_box : M ∈ box := by
        intro i j
        refine ⟨?_, ?_⟩
        · simp only [M, of_apply, map_add, RCLike.ofReal_re, RCLike.mul_re, RCLike.I_re,
            mul_zero, RCLike.ofReal_im, zero_mul, sub_zero, add_zero]
          exact abs_le.mpr ⟨hq.1 (Sum.inl i, j), hq.2 (Sum.inl i, j)⟩
        · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
          · simp [M, hI, hB]
          · simp only [M, of_apply, map_add, RCLike.ofReal_im, RCLike.mul_im,
              RCLike.ofReal_re, hI, mul_one, zero_mul, add_zero, zero_add]
            exact abs_le.mpr ⟨hq.1 (Sum.inr i, j), hq.2 (Sum.inr i, j)⟩
      have hM_le : (toVec M - toVec W) ⬝ᵥ (toVec M - toVec W) ≤
          (q - toVec W) ⬝ᵥ (q - toVec W) := by
        simp only [dotProduct, Pi.sub_apply, toVec, Fintype.sum_prod_type, Fintype.sum_sum_type,
          realStack_apply_inl, realStack_apply_inr]
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
          (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
        · simp [M, RCLike.mul_re]
        · rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
          · simp [M, hI, RCLike.im_eq_zero hI, mul_self_nonneg]
          · simp [M, RCLike.mul_im, hI]
      have hle : ‖Z - W‖ ^ 2 ≤ ‖M - W‖ ^ 2 := hZ_min hM_box
      rw [hdist Z, hdist M] at hle
      exact hle.trans hM_le
    have hvec_eq := (AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff hlu (toVec W) (toVec Z)).mp
      ⟨hZ_icc, hmin_vec⟩
    rw [← hclamp_vec] at hvec_eq
    exact realStack_injective (Matrix.ext fun a j ↦ congr_fun hvec_eq (a, j))
  · rintro rfl
    refine ⟨complexBoxClamp_mem hB W, fun M hM ↦ ?_⟩
    have hmin_vec := ((AugmentedLagrangian.isMinOn_dotProduct_sub_sq_iff hlu (toVec W)
      (toVec (complexBoxClamp B W))).mpr hclamp_vec).2 ((hmem_iff M).mp hM)
    simpa [hdist (complexBoxClamp B W), hdist M] using hmin_vec

end ComplexBoxProjection

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness for `Matrix.frobeniusRidgeObj`: on `Fin 2 × Fin 2` over `ℝ`, the diagonal
matrix `diag(2, 1)` with target `I₂`, prior `0`, and `lam = 1` attains its unique global Frobenius
minimum `7 / 10` at `diag(2 / 5, 1 / 2)`. -/
theorem exists_isLeast_frobeniusRidgeObj_fin_two :
    ∃ (A B X₀ X : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 0 ∧ X ≠ 0 ∧
      IsLeast (Set.range (A.frobeniusRidgeObj B X₀ 1)) (A.frobeniusRidgeObj B X₀ 1 X) ∧
      A.frobeniusRidgeObj B X₀ 1 X = 7 / 10 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 / 5, 1 / 2]
  have hsol : A.frobeniusRidgeSol B X₀ 1 = X := by
    have hinv : (Aᴴ * A + algebraMap ℝ ℝ 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
        Matrix.diagonal ![1 / 5, 1 / 2] := by
      refine inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply] <;> norm_num
    rw [frobeniusRidgeSol_def, hinv, smul_zero, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, X]; norm_num
  refine ⟨A, B, X₀, X, ?_, ?_, hsol ▸ isLeast_frobeniusRidgeObj A B X₀ zero_lt_one, ?_⟩
  · intro h0
    have h00 := congr_fun₂ h0 0 0
    simp [A] at h00
  · intro h0
    have h00 := congr_fun₂ h0 0 0
    simp [X] at h00
  · rw [frobeniusRidgeObj_def, sub_zero, one_mul, frobenius_norm_sq_eq_sum_sq_norm,
      frobenius_norm_sq_eq_sum_sq_norm]
    simp only [Fin.sum_univ_two, A, B, X, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    norm_num

/-- Negative sharpness witness for `Matrix.frobeniusRidgeObj`: for `lam = -2 < 0`, the objective
`‖I₂ * X - 0‖ ^ 2 + (-2) * ‖X - 0‖ ^ 2` is unbounded below and admits no global minimum on
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_not_isLeast_frobeniusRidgeObj_neg_param_fin_two :
    ∃ (A B X₀ : Matrix (Fin 2) (Fin 2) ℝ),
      ¬ ∃ m : ℝ, IsLeast (Set.range (A.frobeniusRidgeObj B X₀ (-2))) m := by
  refine ⟨1, 0, 0, ?_⟩
  rintro ⟨m, _, hm_le⟩
  let t : ℝ := |m| + 1
  let X : Matrix (Fin 2) (Fin 2) ℝ := t • 1
  have hle := hm_le ⟨X, rfl⟩
  have hval : (1 : Matrix (Fin 2) (Fin 2) ℝ).frobeniusRidgeObj 0 0 (-2) X = -2 * t ^ 2 := by
    rw [frobeniusRidgeObj_def, Matrix.one_mul, sub_zero]
    have hnorm : ‖X‖ ^ 2 = 2 * t ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq_norm]
      simp only [Fin.sum_univ_two, X, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      norm_num
      ring
    rw [hnorm]
    ring
  rw [hval] at hle
  have ht1 : 1 ≤ t := by simp [t, abs_nonneg]
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have hm_neg : -|m| ≤ m := neg_abs_le m
  have ht_eq : |m| = t - 1 := by simp [t]
  nlinarith

end Witnesses

end Matrix
