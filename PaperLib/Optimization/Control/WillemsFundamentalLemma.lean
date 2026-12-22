module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Hankel Matrices, Persistence of Excitation, and Willems' Fundamental Lemma

This module develops two-sided and natural-indexed block Hankel matrices, persistence of
excitation, Willems' fundamental lemma for controllable discrete-time linear time-invariant (LTI)
systems, data-driven trajectory and state-feedback parameterizations, and Moore–Penrose system
identification:

1. **Block Hankel matrices and Hankel windows**: `Dynamics.hankelMatrix` and single-depth
   `Dynamics.hankelWindow` for two-sided signals `ℤ → p → R`, zero-extension
   `Dynamics.extendByZeroNat`, natural-time `Dynamics.hankelMatrixNat` and
   `Dynamics.hankelWindowNat`, algebraic linearity and shift-index laws, and the LTI trajectory
   Hankel equations `Dynamics.hankelWindowNat_succ_eq` and
   `Dynamics.hankelWindowNat_succ_eq_fromCols_mul_fromRows`.
2. **Persistence of excitation**: `Dynamics.IsPersistentlyExciting` requiring `ℓ ≤ T + 1` and full
   row rank `Fintype.card p * ℓ` of `hankelMatrixNat z 0 ℓ (T + 1 - ℓ)`, existential column-count
   characterization `Dynamics.isPersistentlyExciting_iff_exists`, and necessary experiment length
   bounds `Dynamics.IsPersistentlyExciting.length_ge` and
   `Dynamics.IsPersistentlyExciting.length_ge_of_succ`.
3. **Willems' fundamental lemma and behavioral parameterization**: full row rank
   `Dynamics.willems_fundamental_lemma_rank` of the stacked input–state data matrix
   `Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)` via Cayley–Hamilton left
   nullspace annihilation, trajectory surjectivity
   `Dynamics.surjective_mulVec_fromRows_hankelWindow`, data-driven gain and state-feedback
   parameterizations `Dynamics.exists_gain_factorization`,
   `Dynamics.exists_stateFeedback_factorization`, and `Dynamics.exists_closedLoop_factorization`,
   and Moore–Penrose pseudoinverse system identification `Dynamics.fromRows_hankelWindow_mul_pinv`
   and `Dynamics.sysId_hankelWindow_mul_pinv` over `RCLike` fields.
4. **Non-vacuity and sharpness witnesses under standard Lean axioms**: minimal-horizon `T = 5`
   double-integrator witness `Dynamics.willems_doubleIntegrator_witness`, uncontrollability
   counterexample `Dynamics.not_willems_rank_of_not_isControllable`, and zero-signal
   non-excitation `Dynamics.not_isPersistentlyExciting_zero_signal`.

## Main declarations

- `Dynamics.hankelMatrix`, `Dynamics.hankelMatrix_def`, `Dynamics.hankelMatrix_apply`,
  `Dynamics.hankelMatrix_zero`, `Dynamics.hankelMatrix_add`, `Dynamics.hankelMatrix_smul`,
  `Dynamics.hankelMatrix_neg`, `Dynamics.hankelMatrix_sub`, `Dynamics.hankelMatrix_add_index`.
- `Dynamics.hankelWindow`, `Dynamics.hankelWindow_def`, `Dynamics.hankelWindow_apply`,
  `Dynamics.hankelWindow_eq_submatrix_hankelMatrix`, `Dynamics.hankelWindow_zero`,
  `Dynamics.hankelWindow_add`, `Dynamics.hankelWindow_smul`, `Dynamics.hankelWindow_neg`,
  `Dynamics.hankelWindow_sub`, `Dynamics.hankelWindow_add_index`.
- `Dynamics.extendByZeroNat`, `Dynamics.extendByZeroNat_def`, `Dynamics.extendByZeroNat_ofNat`,
  `Dynamics.extendByZeroNat_negSucc`, `Dynamics.hankelMatrixNat`, `Dynamics.hankelMatrixNat_def`,
  `Dynamics.hankelMatrixNat_apply`, `Dynamics.hankelWindowNat`, `Dynamics.hankelWindowNat_def`,
  `Dynamics.hankelWindowNat_apply`, `Dynamics.hankelWindowNat_eq_submatrix_hankelMatrixNat`.
- `Dynamics.hankelWindowNat_succ_eq`, `Dynamics.hankelWindowNat_succ_eq_fromCols_mul_fromRows`.
- `Dynamics.IsPersistentlyExciting`, `Dynamics.isPersistentlyExciting_def`,
  `Dynamics.isPersistentlyExciting_iff`, `Dynamics.isPersistentlyExciting_iff_exists`,
  `Dynamics.IsPersistentlyExciting.length_ge`, `Dynamics.IsPersistentlyExciting.length_ge_of_succ`,
  `Dynamics.IsPersistentlyExciting.vecMul_injective`.
- `Dynamics.willems_fundamental_lemma_rank`, `Dynamics.surjective_mulVec_fromRows_hankelWindow`,
  `Dynamics.exists_gain_factorization`, `Dynamics.exists_stateFeedback_factorization`,
  `Dynamics.exists_closedLoop_factorization`, `Dynamics.fromRows_hankelWindow_mul_pinv`,
  `Dynamics.sysId_hankelWindow_mul_pinv`.
- `Dynamics.willems_doubleIntegrator_witness`, `Dynamics.not_willems_rank_of_not_isControllable`,
  `Dynamics.not_isPersistentlyExciting_zero_signal`.
-/

@[expose] public section

open scoped Matrix

namespace Dynamics

/-! ### 1. Block Hankel matrices and Hankel windows -/

section BlockHankel

/-- Block Hankel matrix of depth `ℓ` and width `j` associated with a two-sided signal
`z : ℤ → p → R` starting at base index `i : ℤ`: the `(r, c)` entry is
`z (i + (r.1 : ℤ) + (c : ℤ)) r.2`. -/
def hankelMatrix {p R : Type*} (z : ℤ → p → R) (i : ℤ) (ℓ j : ℕ) :
    Matrix (Fin ℓ × p) (Fin j) R :=
  Matrix.of fun (r : Fin ℓ × p) (c : Fin j) ↦ z (i + (r.1 : ℤ) + (c : ℤ)) r.2

/-- Defining matrix expression for `Dynamics.hankelMatrix`. -/
theorem hankelMatrix_def {p R : Type*} (z : ℤ → p → R) (i : ℤ) (ℓ j : ℕ) :
    hankelMatrix z i ℓ j =
      Matrix.of fun (r : Fin ℓ × p) (c : Fin j) ↦ z (i + (r.1 : ℤ) + (c : ℤ)) r.2 :=
  rfl

/-- Entrywise evaluation of `Dynamics.hankelMatrix`:
`hankelMatrix z i ℓ j r c = z (i + (r.1 : ℤ) + (c : ℤ)) r.2`. -/
@[simp, grind =]
lemma hankelMatrix_apply {p R : Type*} (z : ℤ → p → R) (i : ℤ) (ℓ j : ℕ)
    (r : Fin ℓ × p) (c : Fin j) :
    hankelMatrix z i ℓ j r c = z (i + (r.1 : ℤ) + (c : ℤ)) r.2 :=
  rfl

/-- The block Hankel matrix of the identically zero signal vanishes. -/
@[simp]
lemma hankelMatrix_zero {p R : Type*} [Zero R] (i : ℤ) (ℓ j : ℕ) :
    hankelMatrix (0 : ℤ → p → R) i ℓ j = 0 := by
  ext r c
  simp

/-- Pointwise additivity of `Dynamics.hankelMatrix` in the signal argument. -/
theorem hankelMatrix_add {p R : Type*} [Add R] (z₁ z₂ : ℤ → p → R) (i : ℤ) (ℓ j : ℕ) :
    hankelMatrix (z₁ + z₂) i ℓ j = hankelMatrix z₁ i ℓ j + hankelMatrix z₂ i ℓ j := by
  ext r c
  simp

/-- Pointwise scalar homogeneity of `Dynamics.hankelMatrix` in the signal argument. -/
theorem hankelMatrix_smul {p S R : Type*} [SMul S R] (a : S) (z : ℤ → p → R) (i : ℤ) (ℓ j : ℕ) :
    hankelMatrix (a • z) i ℓ j = a • hankelMatrix z i ℓ j := by
  ext r c
  simp

/-- Pointwise negation of `Dynamics.hankelMatrix` in the signal argument. -/
theorem hankelMatrix_neg {p R : Type*} [Neg R] (z : ℤ → p → R) (i : ℤ) (ℓ j : ℕ) :
    hankelMatrix (-z) i ℓ j = -hankelMatrix z i ℓ j := by
  ext r c
  simp

/-- Pointwise subtraction of `Dynamics.hankelMatrix` in the signal argument. -/
theorem hankelMatrix_sub {p R : Type*} [Sub R] (z₁ z₂ : ℤ → p → R) (i : ℤ) (ℓ j : ℕ) :
    hankelMatrix (z₁ - z₂) i ℓ j = hankelMatrix z₁ i ℓ j - hankelMatrix z₂ i ℓ j := by
  ext r c
  simp

/-- Shifting the base index of `Dynamics.hankelMatrix` by `k : ℤ` is equivalent to shifting the
underlying signal by `+ k`. -/
theorem hankelMatrix_add_index {p R : Type*} (z : ℤ → p → R) (i k : ℤ) (ℓ j : ℕ) :
    hankelMatrix z (i + k) ℓ j = hankelMatrix (fun t ↦ z (t + k)) i ℓ j := by
  ext r c
  simp only [hankelMatrix_apply]
  rw [show i + k + (r.1 : ℤ) + (c : ℤ) = i + (r.1 : ℤ) + (c : ℤ) + k by abel]

/-- Single-depth (`ℓ = 1`) Hankel window `[z_i, z_{i+1}, ..., z_{i+j-1}]` of width `j` associated
with a two-sided signal `z : ℤ → p → R` starting at base index `i : ℤ`. -/
def hankelWindow {p R : Type*} (z : ℤ → p → R) (i : ℤ) (j : ℕ) : Matrix p (Fin j) R :=
  Matrix.of fun (s : p) (c : Fin j) ↦ z (i + (c : ℤ)) s

/-- Defining matrix expression for `Dynamics.hankelWindow`. -/
theorem hankelWindow_def {p R : Type*} (z : ℤ → p → R) (i : ℤ) (j : ℕ) :
    hankelWindow z i j = Matrix.of fun (s : p) (c : Fin j) ↦ z (i + (c : ℤ)) s :=
  rfl

/-- Entrywise evaluation of `Dynamics.hankelWindow`:
`hankelWindow z i j s c = z (i + (c : ℤ)) s`. -/
@[simp, grind =]
lemma hankelWindow_apply {p R : Type*} (z : ℤ → p → R) (i : ℤ) (j : ℕ) (s : p) (c : Fin j) :
    hankelWindow z i j s c = z (i + (c : ℤ)) s :=
  rfl

/-- `Dynamics.hankelWindow z i j` is the row-submatrix of `Dynamics.hankelMatrix z i 1 j` obtained
by restricting row index `Fin 1 × p` to block row `0`. -/
theorem hankelWindow_eq_submatrix_hankelMatrix {p R : Type*} (z : ℤ → p → R) (i : ℤ) (j : ℕ) :
    hankelWindow z i j =
      (hankelMatrix z i 1 j).submatrix (fun s : p ↦ ((0 : Fin 1), s)) id := by
  ext s c
  simp

/-- The Hankel window of the identically zero signal vanishes. -/
@[simp]
lemma hankelWindow_zero {p R : Type*} [Zero R] (i : ℤ) (j : ℕ) :
    hankelWindow (0 : ℤ → p → R) i j = 0 := by
  ext s c
  simp

/-- Pointwise additivity of `Dynamics.hankelWindow` in the signal argument. -/
theorem hankelWindow_add {p R : Type*} [Add R] (z₁ z₂ : ℤ → p → R) (i : ℤ) (j : ℕ) :
    hankelWindow (z₁ + z₂) i j = hankelWindow z₁ i j + hankelWindow z₂ i j := by
  ext s c
  simp

/-- Pointwise scalar homogeneity of `Dynamics.hankelWindow` in the signal argument. -/
theorem hankelWindow_smul {p S R : Type*} [SMul S R] (a : S) (z : ℤ → p → R) (i : ℤ) (j : ℕ) :
    hankelWindow (a • z) i j = a • hankelWindow z i j := by
  ext s c
  simp

/-- Pointwise negation of `Dynamics.hankelWindow` in the signal argument. -/
theorem hankelWindow_neg {p R : Type*} [Neg R] (z : ℤ → p → R) (i : ℤ) (j : ℕ) :
    hankelWindow (-z) i j = -hankelWindow z i j := by
  ext s c
  simp

/-- Pointwise subtraction of `Dynamics.hankelWindow` in the signal argument. -/
theorem hankelWindow_sub {p R : Type*} [Sub R] (z₁ z₂ : ℤ → p → R) (i : ℤ) (j : ℕ) :
    hankelWindow (z₁ - z₂) i j = hankelWindow z₁ i j - hankelWindow z₂ i j := by
  ext s c
  simp

/-- Shifting the base index of `Dynamics.hankelWindow` by `k : ℤ` is equivalent to shifting the
underlying signal by `+ k`. -/
theorem hankelWindow_add_index {p R : Type*} (z : ℤ → p → R) (i k : ℤ) (j : ℕ) :
    hankelWindow z (i + k) j = hankelWindow (fun t ↦ z (t + k)) i j := by
  ext s c
  simp only [hankelWindow_apply]
  rw [add_right_comm]

/-- Extends a natural-indexed signal `z : ℕ → p → R` to a two-sided signal `ℤ → p → R` by setting
negative-time samples to `0`. -/
def extendByZeroNat {p R : Type*} [Zero R] (z : ℕ → p → R) : ℤ → p → R
  | Int.ofNat k => z k
  | Int.negSucc _ => 0

/-- Pattern-matching characterization of `Dynamics.extendByZeroNat`. -/
theorem extendByZeroNat_def {p R : Type*} [Zero R] (z : ℕ → p → R) :
    extendByZeroNat z = fun t : ℤ ↦
      match t with
      | Int.ofNat k => z k
      | Int.negSucc _ => 0 :=
  rfl

/-- On nonnegative integer times `(k : ℤ)`, `Dynamics.extendByZeroNat z` evaluates to `z k`. -/
@[simp, grind =]
lemma extendByZeroNat_ofNat {p R : Type*} [Zero R] (z : ℕ → p → R) (k : ℕ) :
    extendByZeroNat z (k : ℤ) = z k :=
  rfl

/-- On negative integer times `Int.negSucc k`, `Dynamics.extendByZeroNat z` evaluates to `0`. -/
@[simp, grind =]
lemma extendByZeroNat_negSucc {p R : Type*} [Zero R] (z : ℕ → p → R) (k : ℕ) :
    extendByZeroNat z (Int.negSucc k) = 0 :=
  rfl

/-- Extending the zero natural-time signal yields the zero integer-time signal. -/
@[simp]
lemma extendByZeroNat_zero {p R : Type*} [Zero R] :
    extendByZeroNat (0 : ℕ → p → R) = 0 := by
  ext t s
  cases t <;> rfl

/-- Additivity of `Dynamics.extendByZeroNat`. -/
theorem extendByZeroNat_add {p R : Type*} [AddZeroClass R] (z₁ z₂ : ℕ → p → R) :
    extendByZeroNat (z₁ + z₂) = extendByZeroNat z₁ + extendByZeroNat z₂ := by
  ext t s
  cases t <;> simp

/-- Scalar homogeneity of `Dynamics.extendByZeroNat`. -/
theorem extendByZeroNat_smul {p S R : Type*} [Zero R] [SMulZeroClass S R]
    (a : S) (z : ℕ → p → R) :
    extendByZeroNat (a • z) = a • extendByZeroNat z := by
  ext t s
  cases t <;> simp

/-- Block Hankel matrix of depth `ℓ` and width `j` associated with a natural-indexed signal
`z : ℕ → p → R` starting at time step `i : ℕ`. -/
def hankelMatrixNat {p R : Type*} [Zero R] (z : ℕ → p → R) (i ℓ j : ℕ) :
    Matrix (Fin ℓ × p) (Fin j) R :=
  hankelMatrix (extendByZeroNat z) (i : ℤ) ℓ j

/-- Defining expression for `Dynamics.hankelMatrixNat`. -/
theorem hankelMatrixNat_def {p R : Type*} [Zero R] (z : ℕ → p → R) (i ℓ j : ℕ) :
    hankelMatrixNat z i ℓ j = hankelMatrix (extendByZeroNat z) (i : ℤ) ℓ j :=
  rfl

/-- Entrywise evaluation of `Dynamics.hankelMatrixNat`:
`hankelMatrixNat z i ℓ j r c = z (i + (r.1 : ℕ) + (c : ℕ)) r.2`. -/
@[simp, grind =]
lemma hankelMatrixNat_apply {p R : Type*} [Zero R] (z : ℕ → p → R) (i ℓ j : ℕ)
    (r : Fin ℓ × p) (c : Fin j) :
    hankelMatrixNat z i ℓ j r c = z (i + (r.1 : ℕ) + (c : ℕ)) r.2 := by
  rw [hankelMatrixNat, hankelMatrix_apply]
  norm_cast

/-- The natural-time block Hankel matrix of the zero signal vanishes. -/
@[simp]
lemma hankelMatrixNat_zero {p R : Type*} [Zero R] (i ℓ j : ℕ) :
    hankelMatrixNat (0 : ℕ → p → R) i ℓ j = 0 := by
  ext r c
  simp

/-- Pointwise additivity of `Dynamics.hankelMatrixNat`. -/
theorem hankelMatrixNat_add {p R : Type*} [AddZeroClass R] (z₁ z₂ : ℕ → p → R) (i ℓ j : ℕ) :
    hankelMatrixNat (z₁ + z₂) i ℓ j = hankelMatrixNat z₁ i ℓ j + hankelMatrixNat z₂ i ℓ j := by
  ext r c
  simp

/-- Pointwise scalar homogeneity of `Dynamics.hankelMatrixNat`. -/
theorem hankelMatrixNat_smul {p S R : Type*} [Zero R] [SMulZeroClass S R]
    (a : S) (z : ℕ → p → R) (i ℓ j : ℕ) :
    hankelMatrixNat (a • z) i ℓ j = a • hankelMatrixNat z i ℓ j := by
  ext r c
  simp

/-- Shifting the starting step `i : ℕ` of `Dynamics.hankelMatrixNat` by `k : ℕ` equals shifting
the signal by `+ k`. -/
theorem hankelMatrixNat_add_index {p R : Type*} [Zero R] (z : ℕ → p → R) (i k ℓ j : ℕ) :
    hankelMatrixNat z (i + k) ℓ j = hankelMatrixNat (fun t ↦ z (t + k)) i ℓ j := by
  ext r c
  simp only [hankelMatrixNat_apply]
  rw [show i + k + (r.1 : ℕ) + (c : ℕ) = i + (r.1 : ℕ) + (c : ℕ) + k by omega]

/-- Single-depth Hankel window `[z_i, z_{i+1}, ..., z_{i+j-1}]` of width `j` associated with a
natural-indexed signal `z : ℕ → p → R` starting at time step `i : ℕ`. -/
def hankelWindowNat {p R : Type*} [Zero R] (z : ℕ → p → R) (i j : ℕ) : Matrix p (Fin j) R :=
  hankelWindow (extendByZeroNat z) (i : ℤ) j

/-- Defining expression for `Dynamics.hankelWindowNat`. -/
theorem hankelWindowNat_def {p R : Type*} [Zero R] (z : ℕ → p → R) (i j : ℕ) :
    hankelWindowNat z i j = hankelWindow (extendByZeroNat z) (i : ℤ) j :=
  rfl

/-- Entrywise evaluation of `Dynamics.hankelWindowNat`:
`hankelWindowNat z i j s c = z (i + (c : ℕ)) s`. -/
@[simp, grind =]
lemma hankelWindowNat_apply {p R : Type*} [Zero R] (z : ℕ → p → R) (i j : ℕ)
    (s : p) (c : Fin j) :
    hankelWindowNat z i j s c = z (i + (c : ℕ)) s := by
  rw [hankelWindowNat, hankelWindow_apply]
  norm_cast

/-- `Dynamics.hankelWindowNat z i j` is the row-submatrix of `Dynamics.hankelMatrixNat z i 1 j`
obtained by restricting `Fin 1 × p` to block row `0`. -/
theorem hankelWindowNat_eq_submatrix_hankelMatrixNat {p R : Type*} [Zero R]
    (z : ℕ → p → R) (i j : ℕ) :
    hankelWindowNat z i j =
      (hankelMatrixNat z i 1 j).submatrix (fun s : p ↦ ((0 : Fin 1), s)) id := by
  ext s c
  simp

/-- The natural-time Hankel window of the zero signal vanishes. -/
@[simp]
lemma hankelWindowNat_zero {p R : Type*} [Zero R] (i j : ℕ) :
    hankelWindowNat (0 : ℕ → p → R) i j = 0 := by
  ext s c
  simp

/-- Pointwise additivity of `Dynamics.hankelWindowNat`. -/
theorem hankelWindowNat_add {p R : Type*} [AddZeroClass R] (z₁ z₂ : ℕ → p → R) (i j : ℕ) :
    hankelWindowNat (z₁ + z₂) i j = hankelWindowNat z₁ i j + hankelWindowNat z₂ i j := by
  ext s c
  simp

/-- Pointwise scalar homogeneity of `Dynamics.hankelWindowNat`. -/
theorem hankelWindowNat_smul {p S R : Type*} [Zero R] [SMulZeroClass S R]
    (a : S) (z : ℕ → p → R) (i j : ℕ) :
    hankelWindowNat (a • z) i j = a • hankelWindowNat z i j := by
  ext s c
  simp

/-- Shifting the starting step `i : ℕ` of `Dynamics.hankelWindowNat` by `k : ℕ` equals shifting
the signal by `+ k`. -/
theorem hankelWindowNat_add_index {p R : Type*} [Zero R] (z : ℕ → p → R) (i k j : ℕ) :
    hankelWindowNat z (i + k) j = hankelWindowNat (fun t ↦ z (t + k)) i j := by
  ext s c
  simp only [hankelWindowNat_apply]
  rw [add_right_comm]

end BlockHankel

/-! ### 2. LTI trajectory Hankel equations and persistence of excitation -/

section TrajectoryAndPE

/-- **LTI trajectory Hankel equation**: if `x (k + 1) = A *ᵥ x k + B *ᵥ u k` for all `k < T`,
then `hankelWindowNat x 1 T = A * hankelWindowNat x 0 T + B * hankelWindowNat u 0 T`. -/
theorem hankelWindowNat_succ_eq {R n m : Type*} [Semiring R] [Fintype n] [Fintype m]
    (A : Matrix n n R) (B : Matrix n m R) (u : ℕ → m → R) (x : ℕ → n → R) (T : ℕ)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k) :
    hankelWindowNat x 1 T = A * hankelWindowNat x 0 T + B * hankelWindowNat u 0 T := by
  ext i c
  simp only [hankelWindowNat_apply, Matrix.add_apply, Matrix.mul_apply, zero_add]
  rw [add_comm 1 (c : ℕ), hx (c : ℕ) c.isLt, Pi.add_apply, Matrix.mulVec, Matrix.mulVec,
    dotProduct, dotProduct]

/-- **Block-factorized LTI trajectory Hankel equation**: if `x (k + 1) = A *ᵥ x k + B *ᵥ u k`
for all `k < T`, then `hankelWindowNat x 1 T` equals
`Matrix.fromCols B A * Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)`. -/
theorem hankelWindowNat_succ_eq_fromCols_mul_fromRows {R n m : Type*} [Semiring R]
    [Fintype n] [Fintype m] (A : Matrix n n R) (B : Matrix n m R) (u : ℕ → m → R)
    (x : ℕ → n → R) (T : ℕ) (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k) :
    hankelWindowNat x 1 T =
      Matrix.fromCols B A * Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T) := by
  rw [Matrix.fromCols_mul_fromRows, add_comm, hankelWindowNat_succ_eq A B u x T hx]

/-- A natural-indexed signal `z : ℕ → p → K` over a field `K` is *persistently exciting of order
`ℓ`* on horizon `T` if `ℓ ≤ T + 1` and its depth-`ℓ` block Hankel matrix
`hankelMatrixNat z 0 ℓ (T + 1 - ℓ)` has full row rank `Fintype.card p * ℓ`. -/
def IsPersistentlyExciting {p K : Type*} [Fintype p] [Field K]
    (z : ℕ → p → K) (T ℓ : ℕ) : Prop :=
  ℓ ≤ T + 1 ∧ (hankelMatrixNat z 0 ℓ (T + 1 - ℓ)).rank = Fintype.card p * ℓ

/-- Definitional unfolding of `Dynamics.IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def {p K : Type*} [Fintype p] [Field K]
    (z : ℕ → p → K) (T ℓ : ℕ) :
    IsPersistentlyExciting z T ℓ =
      (ℓ ≤ T + 1 ∧ (hankelMatrixNat z 0 ℓ (T + 1 - ℓ)).rank = Fintype.card p * ℓ) :=
  rfl

/-- Characterization of `Dynamics.IsPersistentlyExciting`. -/
@[simp, grind =]
lemma isPersistentlyExciting_iff {p K : Type*} [Fintype p] [Field K]
    (z : ℕ → p → K) (T ℓ : ℕ) :
    IsPersistentlyExciting z T ℓ ↔
      ℓ ≤ T + 1 ∧ (hankelMatrixNat z 0 ℓ (T + 1 - ℓ)).rank = Fintype.card p * ℓ :=
  Iff.rfl

/-- Existential column-count characterization of `Dynamics.IsPersistentlyExciting`:
`IsPersistentlyExciting z T ℓ` holds if and only if there exists `j : ℕ` with
`(j : ℤ) = (T : ℤ) - (ℓ : ℤ) + 1` such that
`(hankelMatrixNat z 0 ℓ j).rank = Fintype.card p * ℓ`. -/
theorem isPersistentlyExciting_iff_exists {p K : Type*} [Fintype p] [Field K]
    (z : ℕ → p → K) (T ℓ : ℕ) :
    IsPersistentlyExciting z T ℓ ↔
      ∃ j : ℕ, (j : ℤ) = (T : ℤ) - (ℓ : ℤ) + 1 ∧
        (hankelMatrixNat z 0 ℓ j).rank = Fintype.card p * ℓ := by
  rw [isPersistentlyExciting_iff]
  constructor
  · rintro ⟨hℓ, hr⟩
    exact ⟨T + 1 - ℓ, by omega, hr⟩
  · rintro ⟨j, hj, hr⟩
    have hℓ : ℓ ≤ T + 1 := by omega
    have hj_eq : j = T + 1 - ℓ := by omega
    exact ⟨hℓ, hj_eq ▸ hr⟩

/-- Necessary experiment length for persistence of excitation of order `ℓ`:
`(Fintype.card p + 1) * ℓ - 1 ≤ T`. -/
theorem IsPersistentlyExciting.length_ge {p K : Type*} [Fintype p] [Field K]
    {z : ℕ → p → K} {T ℓ : ℕ} (h : IsPersistentlyExciting z T ℓ) :
    (Fintype.card p + 1) * ℓ - 1 ≤ T := by
  rcases h with ⟨hℓ, hrank⟩
  have hle : (hankelMatrixNat z 0 ℓ (T + 1 - ℓ)).rank ≤ T + 1 - ℓ := by
    simpa only [Fintype.card_fin] using
      (hankelMatrixNat z 0 ℓ (T + 1 - ℓ)).rank_le_card_width
  rw [hrank] at hle
  have hmul : (Fintype.card p + 1) * ℓ = Fintype.card p * ℓ + ℓ := by ring
  omega

/-- Necessary experiment length for persistence of excitation of order `n_dim + 1`:
`(Fintype.card p + 1) * n_dim + Fintype.card p ≤ T`. -/
theorem IsPersistentlyExciting.length_ge_of_succ {p K : Type*} [Fintype p] [Field K]
    {z : ℕ → p → K} {T n_dim : ℕ} (h : IsPersistentlyExciting z T (n_dim + 1)) :
    (Fintype.card p + 1) * n_dim + Fintype.card p ≤ T := by
  have hle := h.length_ge
  have hmul : (Fintype.card p + 1) * (n_dim + 1) =
      (Fintype.card p + 1) * n_dim + Fintype.card p + 1 := by ring
  omega

/-- If `z` is persistently exciting of order `ℓ` on horizon `T`, then right multiplication by
`hankelMatrixNat z 0 ℓ (T + 1 - ℓ)` is injective. -/
theorem IsPersistentlyExciting.vecMul_injective {p K : Type*} [Fintype p] [Field K]
    {z : ℕ → p → K} {T ℓ : ℕ} (h : IsPersistentlyExciting z T ℓ) :
    Function.Injective (hankelMatrixNat z 0 ℓ (T + 1 - ℓ)).vecMul := by
  rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_prod, Fintype.card_fin,
    mul_comm]
  exact h.2

end TrajectoryAndPE

/-! ### 3. Willems' fundamental lemma and behavioral parameterization -/

section WillemsFundamentalLemma

private lemma eq_pow_mulVec_add_sum_of_le {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n R) (B : Matrix n m R) (u : ℕ → m → R) (x : ℕ → n → R)
    (T : ℕ) (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (t c : ℕ) (htc : t + c ≤ T) :
    x (t + c) =
      (A ^ t) *ᵥ x c + ∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B) *ᵥ u (s + c) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htc_lt : t + c < T := by omega
    rw [show t + 1 + c = (t + c) + 1 by omega, hx (t + c) htc_lt,
      ih (Nat.le_of_lt htc_lt), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul,
      add_assoc, show A *ᵥ ∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B) *ᵥ u (s + c) =
        ∑ s ∈ Finset.range t, A *ᵥ ((A ^ (t - 1 - s) * B) *ᵥ u (s + c)) from
          map_sum A.mulVecLin _ _]
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s < t := Finset.mem_range.mp hs
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
      show t - s = t - 1 - s + 1 by omega]

private lemma charpoly_sum_pow_eq_zero {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n K) :
    ∑ t : Fin (Fintype.card n + 1), A.charpoly.coeff (t : ℕ) • A ^ (t : ℕ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A.charpoly.coeff k • A ^ k),
    ← A.charpoly_natDegree_eq_dim, ← Polynomial.aeval_eq_sum_range, Matrix.aeval_self_charpoly]

private lemma eq_zero_of_vecMul_fromRows_hankelWindow_eq_zero {K n m : Type*} [Field K]
    [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n K} {B : Matrix n m K} {u : ℕ → m → K} {x : ℕ → n → K} {T : ℕ}
    (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1))
    {ξ : m → K} {η : n → K}
    (hzero : ξ ᵥ* hankelWindowNat u 0 T + η ᵥ* hankelWindowNat x 0 T = 0) :
    ξ = 0 ∧ η = 0 := by
  classical
  let N : ℕ := Fintype.card n
  let j : ℕ := T + 1 - (N + 1)
  have hNT : N ≤ T := by have := hPE.1; omega
  have hNj : N + j = T := by omega
  have hdot : ∀ k < T, ξ ⬝ᵥ u k + η ⬝ᵥ x k = 0 := fun k hk ↦ by
    have hk0 := congr_fun hzero ⟨k, hk⟩
    simpa only [Pi.add_apply, Pi.zero_apply, Matrix.vecMul, hankelWindowNat_apply,
      zero_add, dotProduct] using hk0
  let α : Fin (N + 1) → K := fun t ↦ A.charpoly.coeff (t : ℕ)
  let tMax : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
  have hα_sum : ∑ t : Fin (N + 1), α t • A ^ (t : ℕ) = 0 := charpoly_sum_pow_eq_zero A
  have hα_top : α tMax = 1 := by
    change A.charpoly.coeff N = 1
    dsimp only [N]
    rw [← A.charpoly_natDegree_eq_dim]
    exact A.charpoly_monic.leadingCoeff
  let ζ : Fin (N + 1) × m → K := fun p ↦
    α p.1 * ξ p.2 +
      ∑ t : Fin (N + 1),
        if (p.1 : ℕ) < (t : ℕ) then α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (p.1 : ℕ)) * B)) p.2
        else 0
  have hζ_mul : ζ ᵥ* hankelMatrixNat u 0 (N + 1) j = 0 := by
    ext c
    simp only [Matrix.vecMul, Pi.zero_apply]
    rw [dotProduct, Fintype.sum_prod_type]
    have hsum1 :
        ∑ r : Fin (N + 1), ∑ a : m,
            ζ (r, a) * hankelMatrixNat u 0 (N + 1) j (r, a) c =
          (∑ r : Fin (N + 1), α r * (ξ ⬝ᵥ u ((r : ℕ) + (c : ℕ)))) +
            ∑ t : Fin (N + 1), α t *
              ∑ s ∈ Finset.range (t : ℕ),
                (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u (s + (c : ℕ)) := by
      simp_rw [hankelMatrixNat_apply, zero_add, ζ, add_mul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, dotProduct]
      · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        have hswap1 : ∀ r : Fin (N + 1),
            (∑ a : m, ∑ t : Fin (N + 1),
              if (r : ℕ) < (t : ℕ) then
                α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                  u ((r : ℕ) + (c : ℕ)) a
              else 0) =
            ∑ t : Fin (N + 1), ∑ a : m,
              if (r : ℕ) < (t : ℕ) then
                α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                  u ((r : ℕ) + (c : ℕ)) a
              else 0 := fun _ ↦ Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hlt_range :
            ∑ r : Fin (N + 1),
              (∑ a : m,
                if (r : ℕ) < (t : ℕ) then
                  α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                    u ((r : ℕ) + (c : ℕ)) a
                else 0) =
            ∑ s ∈ Finset.range (t : ℕ),
              α t * ((η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u (s + (c : ℕ))) := by
          have hite_pull : ∀ r : Fin (N + 1),
              (∑ a : m,
                if (r : ℕ) < (t : ℕ) then
                  α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                    u ((r : ℕ) + (c : ℕ)) a
                else 0) =
              if (r : ℕ) < (t : ℕ) then
                ∑ a : m,
                  α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                    u ((r : ℕ) + (c : ℕ)) a
              else 0 := fun r ↦ by
            split_ifs <;> simp
          simp_rw [hite_pull]
          rw [Fin.sum_univ_eq_sum_range (fun s ↦
            if s < (t : ℕ) then
              ∑ a : m, α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) a * u (s + (c : ℕ)) a
            else 0)]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (N + 1)).filter (· < (t : ℕ)) = Finset.range (t : ℕ) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, dotProduct]
        rw [hlt_range, ← Finset.mul_sum]
    have hstate_zero :
        ∑ t : Fin (N + 1), α t * (η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x (c : ℕ))) = 0 := by
      have hterm : ∀ t : Fin (N + 1),
          α t * (η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x (c : ℕ))) =
            η ⬝ᵥ ((α t • A ^ (t : ℕ)) *ᵥ x (c : ℕ)) := fun t ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp_rw [hterm, ← dotProduct_sum, ← Matrix.sum_mulVec, hα_sum, Matrix.zero_mulVec,
        dotProduct_zero]
    calc (∑ r : Fin (N + 1), ∑ a : m,
            ζ (r, a) * hankelMatrixNat u 0 (N + 1) j (r, a) c)
        = ((∑ r : Fin (N + 1), α r * (ξ ⬝ᵥ u ((r : ℕ) + (c : ℕ)))) +
            ∑ t : Fin (N + 1), α t *
              ∑ s ∈ Finset.range (t : ℕ),
                (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u (s + (c : ℕ))) +
            ∑ t : Fin (N + 1), α t * (η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x (c : ℕ))) := by
          rw [hsum1, hstate_zero, add_zero]
      _ = ∑ t : Fin (N + 1),
            α t * (ξ ⬝ᵥ u ((t : ℕ) + (c : ℕ)) +
              ((∑ s ∈ Finset.range (t : ℕ),
                  (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u (s + (c : ℕ))) +
                η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x (c : ℕ)))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_assoc]
      _ = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have hstep_sum :
              ((∑ s ∈ Finset.range (t : ℕ),
                  (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u (s + (c : ℕ))) +
                η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x (c : ℕ))) =
              η ⬝ᵥ x ((t : ℕ) + (c : ℕ)) := by
            have htc_le : (t : ℕ) + (c : ℕ) ≤ T := by omega
            rw [eq_pow_mulVec_add_sum_of_le A B u x T hx (t : ℕ) (c : ℕ) htc_le,
              dotProduct_add, dotProduct_sum, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Matrix.dotProduct_mulVec]
          rw [hstep_sum, hdot ((t : ℕ) + (c : ℕ)) (by omega), mul_zero]
  have hζ : ζ = 0 := hPE.vecMul_injective (by simpa [Matrix.zero_vecMul] using hζ_mul)
  have hξ : ξ = 0 := by
    ext a
    have htop := congr_fun hζ (tMax, a)
    have hsum0 :
        ∑ t : Fin (N + 1),
          (if (tMax : ℕ) < (t : ℕ) then
            α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (tMax : ℕ)) * B)) a
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ¬ ((tMax : ℕ) < (t : ℕ)) := by change ¬ (N < (t : ℕ)); omega
      simp [hnot]
    simp only [ζ, Pi.zero_apply, hsum0, add_zero, hα_top, one_mul] at htop
    exact htop
  refine ⟨hξ, ?_⟩
  have hreach_pow : ∀ k < N, η ᵥ* (A ^ k * B) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkN
      ext a
      let r₀ : Fin (N + 1) := ⟨N - 1 - k, by omega⟩
      have hr₀_val : (r₀ : ℕ) = N - 1 - k := rfl
      have hr₀ := congr_fun hζ (r₀, a)
      simp only [ζ, hξ, Pi.zero_apply, mul_zero, zero_add] at hr₀
      have hsingle :
          (∑ t : Fin (N + 1),
            if (r₀ : ℕ) < (t : ℕ) then
              α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r₀ : ℕ)) * B)) a
            else 0) =
          (η ᵥ* (A ^ k * B)) a := by
        rw [Finset.sum_eq_single tMax]
        · have hrlt : (r₀ : ℕ) < (tMax : ℕ) := by change N - 1 - k < N; omega
          have hexp : (tMax : ℕ) - 1 - (r₀ : ℕ) = k := by change N - 1 - (N - 1 - k) = k; omega
          simp [hrlt, hexp, hα_top]
        · intro t _ ht
          split_ifs with hlt
          · have ht_lt : (t : ℕ) < N := by
              have hne : (t : ℕ) ≠ N := fun h ↦ ht (Fin.ext h)
              omega
            have hs_lt : (t : ℕ) - 1 - (r₀ : ℕ) < k := by omega
            rw [ih _ hs_lt (by omega), Pi.zero_apply, mul_zero]
          · rfl
        · intro hmem
          exact (hmem (Finset.mem_univ tMax)).elim
      rw [hsingle] at hr₀
      exact hr₀
  have hdot_reach : ∀ y ∈ Matrix.reachableSubmoduleUpTo A B N, η ⬝ᵥ y = 0 := by
    intro y hy
    rw [Matrix.reachableSubmoduleUpTo_def] at hy
    refine Submodule.iSup_induction (motive := fun y ↦ η ⬝ᵥ y = 0)
      (fun k ↦ ⨆ (_ : k ∈ Finset.range N), LinearMap.range ((A ^ k * B).mulVecLin))
      hy (fun k z hz ↦ ?_) (dotProduct_zero η)
      (fun z₁ z₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
    refine Submodule.iSup_induction (motive := fun z ↦ η ⬝ᵥ z = 0)
      (fun (_ : k ∈ Finset.range N) ↦ LinearMap.range ((A ^ k * B).mulVecLin))
      hz (fun hk w hw ↦ ?_) (dotProduct_zero η)
      (fun w₁ w₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
    rcases hw with ⟨v, rfl⟩
    change η ⬝ᵥ ((A ^ k * B) *ᵥ v) = 0
    rw [Matrix.dotProduct_mulVec, hreach_pow k (Finset.mem_range.mp hk), zero_dotProduct]
  have htop_reach : Matrix.reachableSubmoduleUpTo A B N = ⊤ :=
    Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hCtrl
  ext i
  have hi_mem : Pi.single i (1 : K) ∈ Matrix.reachableSubmoduleUpTo A B N := by
    rw [htop_reach]
    exact Submodule.mem_top
  simpa only [dotProduct_single, mul_one, Pi.zero_apply] using
    hdot_reach (Pi.single i (1 : K)) hi_mem

/-- **Willems' Fundamental Lemma (Rank Formulation)**:
For a controllable discrete-time LTI pair `(A, B)` over a field `K` and any trajectory `(u, x)`
satisfying `x (k + 1) = A *ᵥ x k + B *ᵥ u k` for all `k < T`, if the input signal `u` is
persistently exciting of order `Fintype.card n + 1`, then the stacked input–state Hankel window
`Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)` has full row rank
`Fintype.card n + Fintype.card m`. -/
theorem willems_fundamental_lemma_rank {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n K} {B : Matrix n m K} {u : ℕ → m → K}
    {x : ℕ → n → K} {T : ℕ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1)) :
    (Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)).rank =
      Fintype.card n + Fintype.card m := by
  classical
  let W₀ := Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)
  have hinj : Function.Injective W₀.vecMul := by
    intro w₁ w₂ hw
    change w₁ ᵥ* W₀ = w₂ ᵥ* W₀ at hw
    have hdiff : (w₁ - w₂) ᵥ* W₀ = 0 := by
      rw [Matrix.sub_vecMul, hw, sub_self]
    rw [Matrix.vecMul_fromRows] at hdiff
    obtain ⟨h1, h2⟩ := eq_zero_of_vecMul_fromRows_hankelWindow_eq_zero hCtrl hx hPE hdiff
    ext (a | i)
    · exact sub_eq_zero.mp (congr_fun h1 a)
    · exact sub_eq_zero.mp (congr_fun h2 i)
  rw [(Matrix.rank_eq_card_iff_vecMul_injective W₀).mpr hinj, Fintype.card_sum, add_comm]

/-- **Behavioral Trajectory Surjectivity**: under the hypotheses of Willems' fundamental lemma,
every pair `(u_bar, x_bar)` of stacked input–state vectors lies in the column space of
`Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)`. -/
theorem surjective_mulVec_fromRows_hankelWindow {K n m : Type*} [Field K] [Fintype n]
    [DecidableEq n] [Fintype m] {A : Matrix n n K} {B : Matrix n m K}
    {u : ℕ → m → K} {x : ℕ → n → K} {T : ℕ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1)) :
    Function.Surjective
      (Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)).mulVec := by
  let W₀ := Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)
  have hrank : Module.finrank K (LinearMap.range W₀.mulVecLin) =
      Module.finrank K (m ⊕ n → K) := by
    rw [Matrix.finrank_range_mulVecLin, willems_fundamental_lemma_rank hCtrl hx hPE,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, add_comm]
  have htop : LinearMap.range W₀.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq hrank
  exact LinearMap.range_eq_top.mp htop

/-- **Data-Driven Gain Matrix Factorization**: under the hypotheses of Willems' fundamental lemma,
any target block matrix `Matrix.fromRows K_fb M_st` factors through the raw trajectory window
`Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T) * G`. -/
theorem exists_gain_factorization {K n m d : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n K} {B : Matrix n m K} {u : ℕ → m → K}
    {x : ℕ → n → K} {T : ℕ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1))
    (K_fb : Matrix m d K) (M_st : Matrix n d K) :
    ∃ G : Matrix (Fin T) d K,
      Matrix.fromRows K_fb M_st =
        Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T) * G := by
  have hsurj := surjective_mulVec_fromRows_hankelWindow hCtrl hx hPE
  choose g hg using fun j : d ↦ hsurj (fun r ↦ Matrix.fromRows K_fb M_st r j)
  refine ⟨Matrix.of fun t j ↦ g j t, ?_⟩
  ext r j
  rw [Matrix.mul_apply]
  exact (congr_fun (hg j) r).symm

/-- **Data-Driven State-Feedback Factorization**: under the hypotheses of Willems' fundamental
lemma, for any state-feedback gain `K_fb : Matrix m n K`, there exists `G : Matrix (Fin T) n K`
such that `Matrix.fromRows K_fb 1` equals
`Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T) * G`. -/
theorem exists_stateFeedback_factorization {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n K} {B : Matrix n m K} {u : ℕ → m → K}
    {x : ℕ → n → K} {T : ℕ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1))
    (K_fb : Matrix m n K) :
    ∃ G : Matrix (Fin T) n K,
      Matrix.fromRows K_fb (1 : Matrix n n K) =
        Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T) * G :=
  exists_gain_factorization hCtrl hx hPE K_fb 1

/-- **Data-Driven Closed-Loop Matrix Representation**: under the hypotheses of Willems'
fundamental lemma, every state-feedback gain `K_fb` admits a data-parameterization matrix `G`
with `hankelWindowNat u 0 T * G = K_fb`, `hankelWindowNat x 0 T * G = 1`, and
`A + B * K_fb = hankelWindowNat x 1 T * G`. -/
theorem exists_closedLoop_factorization {K n m : Type*} [Field K] [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n K} {B : Matrix n m K} {u : ℕ → m → K}
    {x : ℕ → n → K} {T : ℕ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1))
    (K_fb : Matrix m n K) :
    ∃ G : Matrix (Fin T) n K,
      hankelWindowNat u 0 T * G = K_fb ∧
        hankelWindowNat x 0 T * G = 1 ∧
        A + B * K_fb = hankelWindowNat x 1 T * G := by
  obtain ⟨G, hG⟩ := exists_stateFeedback_factorization hCtrl hx hPE K_fb
  rw [Matrix.fromRows_mul, Matrix.fromRows_ext_iff] at hG
  refine ⟨G, hG.1.symm, hG.2.symm, ?_⟩
  rw [hankelWindowNat_succ_eq A B u x T hx, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    hG.2.symm, hG.1.symm, Matrix.mul_one]

section PinvSysId

open scoped ComplexOrder

/-- **Right-Invertibility of the Data Matrix**: over an `RCLike` field `𝕜` (such as `ℝ` or `ℂ`),
under the hypotheses of Willems' fundamental lemma, the Moore–Penrose pseudoinverse of
`W₀ = Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)` is a right inverse:
`W₀ * W₀.pinv = 1`. -/
theorem fromRows_hankelWindow_mul_pinv {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {u : ℕ → m → 𝕜}
    {x : ℕ → n → 𝕜} {T : ℕ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1)) :
    let W₀ := Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)
    W₀ * W₀.pinv = 1 := by
  intro W₀
  have hsurj := surjective_mulVec_fromRows_hankelWindow hCtrl hx hPE
  ext i j
  obtain ⟨z, hz⟩ := hsurj (Pi.single j (1 : 𝕜))
  have h1 : ((W₀ * W₀.pinv) *ᵥ (W₀ *ᵥ z)) i = (W₀ *ᵥ z) i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  rw [hz, Matrix.mulVec_single_one, Matrix.col_apply] at h1
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h1

/-- **Data-Driven System Identification**: over an `RCLike` field `𝕜` (such as `ℝ` or `ℂ`),
under the hypotheses of Willems' fundamental lemma, the system matrices `[B  A]` are uniquely
recovered from trajectory data via `hankelWindowNat x 1 T * W₀.pinv = Matrix.fromCols B A`,
where `W₀ = Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)`. -/
theorem sysId_hankelWindow_mul_pinv {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {u : ℕ → m → 𝕜}
    {x : ℕ → n → 𝕜} {T : ℕ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : IsPersistentlyExciting u T (Fintype.card n + 1)) :
    hankelWindowNat x 1 T *
        (Matrix.fromRows (hankelWindowNat u 0 T) (hankelWindowNat x 0 T)).pinv =
      Matrix.fromCols B A := by
  classical
  rw [hankelWindowNat_succ_eq_fromCols_mul_fromRows A B u x T hx, Matrix.mul_assoc,
    fromRows_hankelWindow_mul_pinv hCtrl hx hPE, Matrix.mul_one]

end PinvSysId

end WillemsFundamentalLemma

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma rank_hankelMatrixNat_impulse_fin3 {K : Type*} [Field K] :
    (hankelMatrixNat (fun k (_ : Fin 1) ↦ if k = 2 then (1 : K) else 0) 0 3 3).rank = 3 := by
  let u : ℕ → Fin 1 → K := fun k _ ↦ if k = 2 then 1 else 0
  have hinj : Function.Injective (hankelMatrixNat u 0 3 3).mulVec := by
    intro v₁ v₂ hv
    have hdiff : (hankelMatrixNat u 0 3 3) *ᵥ (v₁ - v₂) = 0 := by
      simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr hv
    have hv0 : (v₁ - v₂) 2 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congr_fun hdiff ((0 : Fin 3), (0 : Fin 1))
    have hv1 : (v₁ - v₂) 1 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congr_fun hdiff ((1 : Fin 3), (0 : Fin 1))
    have hv2 : (v₁ - v₂) 0 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congr_fun hdiff ((2 : Fin 3), (0 : Fin 1))
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hv2
    · exact sub_eq_zero.mp hv1
    · exact sub_eq_zero.mp hv0
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj

private lemma rank_hankelMatrixNat_impulse_fin2 {K : Type*} [Field K] :
    (hankelMatrixNat (fun k (_ : Fin 1) ↦ if k = 1 then (1 : K) else 0) 0 2 2).rank = 2 := by
  let u : ℕ → Fin 1 → K := fun k _ ↦ if k = 1 then 1 else 0
  have hinj : Function.Injective (hankelMatrixNat u 0 2 2).mulVec := by
    intro v₁ v₂ hv
    have hdiff : (hankelMatrixNat u 0 2 2) *ᵥ (v₁ - v₂) = 0 := by
      simpa [Matrix.mulVec_sub] using sub_eq_zero.mpr hv
    have hv0 : (v₁ - v₂) 1 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congr_fun hdiff ((0 : Fin 2), (0 : Fin 1))
    have hv1 : (v₁ - v₂) 0 = 0 := by
      simpa [u, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congr_fun hdiff ((1 : Fin 2), (0 : Fin 1))
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hv1
    · exact sub_eq_zero.mp hv0
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj

/-- **Double-integrator minimal-horizon witness**: for `A = Matrix.of ![![1, 1], ![0, 1]]` and
`B = Matrix.of ![![0], ![1]]` on `Fin 2` with scalar input `Fin 1` and minimal horizon `T = 5`,
the impulse control `u k _ = if k = 2 then 1 else 0` is persistently exciting of order `3` and the
stacked data matrix has full row rank `3 = Fintype.card (Fin 2) + Fintype.card (Fin 1)`. -/
theorem willems_doubleIntegrator_witness {K : Type*} [Field K] :
    let A : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![1, 1], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 1) K := Matrix.of ![![0], ![1]]
    let u : ℕ → Fin 1 → K := fun k _ ↦ if k = 2 then 1 else 0
    let x : ℕ → Fin 2 → K := Matrix.controlTrajectory A B 0 u
    Matrix.IsControllable A B ∧
      IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) ∧
      (Matrix.fromRows (hankelWindowNat u 0 5) (hankelWindowNat x 0 5)).rank =
        Fintype.card (Fin 2) + Fintype.card (Fin 1) := by
  intro A B u x
  have hCtrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro y
    have h0 : (A ^ 0 * B) *ᵥ (fun _ : Fin 1 ↦ (1 : K)) ∈ Matrix.reachableSubmodule A B :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 0 _
    have h1 : (A ^ 1 * B) *ᵥ (fun _ : Fin 1 ↦ (1 : K)) ∈ Matrix.reachableSubmodule A B :=
      Matrix.pow_mul_mulVec_mem_reachableSubmodule A B 1 _
    have hsub := Submodule.sub_mem (Matrix.reachableSubmodule A B) h1 h0
    have he0 : ((A ^ 1 * B) *ᵥ (fun _ : Fin 1 ↦ (1 : K)) -
        (A ^ 0 * B) *ᵥ (fun _ : Fin 1 ↦ (1 : K))) = Pi.single 0 (1 : K) := by
      ext i
      fin_cases i <;> simp [A, B, dotProduct]
    have he1 : (A ^ 0 * B) *ᵥ (fun _ : Fin 1 ↦ (1 : K)) = Pi.single 1 (1 : K) := by
      ext i
      fin_cases i <;> simp [A, B, dotProduct]
    rw [he0] at hsub
    rw [he1] at h0
    have hy : y = y 0 • Pi.single (0 : Fin 2) (1 : K) + y 1 • Pi.single (1 : Fin 2) (1 : K) := by
      ext i
      fin_cases i <;> simp
    rw [hy]
    exact Submodule.add_mem _ (Submodule.smul_mem _ (y 0) hsub) (Submodule.smul_mem _ (y 1) h0)
  have hPE : IsPersistentlyExciting u 5 (Fintype.card (Fin 2) + 1) := by
    rw [isPersistentlyExciting_iff]
    refine ⟨by simp, ?_⟩
    exact rank_hankelMatrixNat_impulse_fin3
  have hx : ∀ k < 5, x (k + 1) = A *ᵥ x k + B *ᵥ u k := fun k _ ↦
    Matrix.controlTrajectory_succ A B 0 u k
  exact ⟨hCtrl, hPE, willems_fundamental_lemma_rank hCtrl hx hPE⟩

/-- **Sharpness of controllability**: for the uncontrollable pair `A = 1, B = 0` on `Fin 1` with
persistently exciting input `u k _ = if k = 1 then 1 else 0` on horizon `T = 3` and trajectory
`x = 0`, the stacked Hankel window fails to have full row rank `2`. -/
theorem not_willems_rank_of_not_isControllable {K : Type*} [Field K] :
    let A : Matrix (Fin 1) (Fin 1) K := 1
    let B : Matrix (Fin 1) (Fin 1) K := 0
    let u : ℕ → Fin 1 → K := fun k _ ↦ if k = 1 then 1 else 0
    let x : ℕ → Fin 1 → K := 0
    ¬ Matrix.IsControllable A B ∧
      (∀ k < 3, x (k + 1) = A *ᵥ x k + B *ᵥ u k) ∧
      IsPersistentlyExciting u 3 (Fintype.card (Fin 1) + 1) ∧
      (Matrix.fromRows (hankelWindowNat u 0 3) (hankelWindowNat x 0 3)).rank ≠
        Fintype.card (Fin 1) + Fintype.card (Fin 1) := by
  intro A B u x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hCtrl
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff'] at hCtrl
    have hbot : Matrix.reachableSubmodule A B = ⊥ := by
      rw [Matrix.reachableSubmodule_def, eq_bot_iff]
      refine iSup_le fun k ↦ ?_
      rintro y ⟨v, rfl⟩
      simp [B]
    have hmem := hCtrl (Pi.single (0 : Fin 1) (1 : K))
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congr_fun hmem 0
    simp at h0
  · intro k _
    simp [x, B]
  · rw [isPersistentlyExciting_iff]
    refine ⟨by simp, ?_⟩
    exact rank_hankelMatrixNat_impulse_fin2
  · intro hrank
    let W₀ := Matrix.fromRows (hankelWindowNat u 0 3) (hankelWindowNat x 0 3)
    have hinj : Function.Injective W₀.vecMul := by
      rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum]
      exact hrank
    let w : Fin 1 ⊕ Fin 1 → K := Sum.elim (0 : Fin 1 → K) (fun _ ↦ 1)
    have hw : w ᵥ* W₀ = 0 ᵥ* W₀ := by
      simp [W₀, w, x]
    have h0 := congr_fun (hinj hw) (Sum.inr 0)
    simp [w] at h0

/-- **Sharpness of persistence of excitation**: the identically zero signal on a nonempty channel
type `p` is never persistently exciting of any positive order `ℓ > 0`. -/
theorem not_isPersistentlyExciting_zero_signal {p K : Type*} [Fintype p] [Nonempty p] [Field K]
    (T ℓ : ℕ) (hℓ : 0 < ℓ) :
    ¬ IsPersistentlyExciting (0 : ℕ → p → K) T ℓ := by
  rintro ⟨_, hrank⟩
  rw [hankelMatrixNat_zero, Matrix.rank_zero] at hrank
  have hpos : 0 < Fintype.card p * ℓ := Nat.mul_pos Fintype.card_pos hℓ
  omega

end Witnesses

end Dynamics
