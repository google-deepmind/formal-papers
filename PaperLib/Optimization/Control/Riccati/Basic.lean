module

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Discrete-Time Riccati Operator, Completion of Squares, and Loewner Monotonicity

Core definitions and single-step algebraic foundations for discrete-time linear-quadratic
regulation (LQR) and the discrete-time algebraic Riccati equation (DARE) on canonical `Matrix`
carriers over $\mathbb{R}$, handling empty index types (`IsEmpty n`, `IsEmpty m`, `IsEmpty p`)
without extra hypotheses:

- Observable semidefinite Stein positivity bridge
  (`Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable`).
- The LQR control-Hessian `Matrix.lqrControlHessian`, Kalman–LQR feedback gain `Matrix.lqrGain`,
  discrete-time Riccati operator `Matrix.riccatiStep`, stabilizing DARE predicate
  `Matrix.IsStabilizingDARE`, finite-horizon LQR cost functional `Matrix.lqrFiniteCost`, and
  backward Riccati value iteration `Matrix.riccatiIter`.
- Single-step completion of squares, stabilized Joseph representation, Loewner monotonicity of
  `Matrix.riccatiStep` and zero-initialized `Matrix.riccatiIter`, Stein equation along DARE
  solutions, and finite-horizon telescoping identities.

## Main declarations

- `Matrix.posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable`.
- `Matrix.lqrControlHessian`, `Matrix.lqrGain`, `Matrix.riccatiStep`, `Matrix.IsStabilizingDARE`,
  `Matrix.lqrFiniteCost`, `Matrix.riccatiIter`.
- `Matrix.posDef_lqrControlHessian`, `Matrix.isUnit_lqrControlHessian`,
  `Matrix.posDef_inv_lqrControlHessian`, `Matrix.lqr_step_completion_of_squares`,
  `Matrix.le_lqr_step_cost`, `Matrix.lqr_step_cost_eq_iff`,
  `Matrix.lqr_matrix_joseph_completion_of_squares`, `Matrix.riccatiStep_eq_joseph`,
  `Matrix.posSemidef_riccatiStep`, `Matrix.posSemidef_riccatiIter`,
  `Matrix.posSemidef_riccatiStep_sub_riccatiStep`, `Matrix.posSemidef_riccatiIter_succ_sub`,
  `Matrix.steinLinearMap_of_dare`, `Matrix.sum_stageCost_eq_of_dare`.

## References

* Jalal Arabneydi, Mohammad M. Baharloo, Amir G. Aghdam, *Optimal Distributed Control for
  Leader-Follower Networks: A Scalable Design*, arXiv:2012.00239 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### Private matrix quadratic-form and symmetry helpers -/

section PrivateHelpers
private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma eq_of_isSymm_of_forall_dotProduct_mulVec_eq {n : Type*} [Fintype n]
    {M₁ M₂ : Matrix n n ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm)
    (h : ∀ x : n → ℝ, x ⬝ᵥ (M₁ *ᵥ x) = x ⬝ᵥ (M₂ *ᵥ x)) : M₁ = M₂ :=
  open scoped MatrixOrder in
  le_antisymm
    (posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (h₂.sub h₁) fun x ↦ by
      rw [sub_mulVec, dotProduct_sub, h x, sub_self])
    (posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (h₁.sub h₂) fun x ↦ by
      rw [sub_mulVec, dotProduct_sub, h x, sub_self])

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma isSymm_transpose_mul_mul {n m : Type*} [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (Mᵀ * S * M).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma closedLoop_step_eq {n m : Type*} [Fintype n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (v : n → ℝ) :
    A *ᵥ v + B *ᵥ (-(K *ᵥ v)) = (A - B * K) *ᵥ v := by
  rw [mulVec_neg, sub_mulVec, mulVec_mulVec, sub_eq_add_neg]
end PrivateHelpers

/-! ### Observability bridge for semidefinite Stein inequalities -/

section ObservabilitySteinBridge
variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- **Observable semidefinite Stein positivity criterion**: if `A` is Schur stable, `P ≥ 0`,
`steinLinearMap A P ≥ Cᵀ * C` in the Loewner order, and `(A, C)` is observable, then `P` is
strictly positive definite. -/
theorem posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub_of_isObservable
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {P : Matrix n n ℝ}
    (hA : A.IsSchurStable) (hP : P.PosSemidef)
    (hstein : (steinLinearMap A P - Cᵀ * C).PosSemidef) (hobs : IsObservable A C) : P.PosDef :=
  posDef_of_isSchurStable_of_posSemidef_steinLinearMap_sub hA hP hstein
    (isObservable_iff_forall_eq_zero.mp hobs)

end ObservabilitySteinBridge

/-! ### Discrete-time Riccati operator, optimal gain, and LQR cost functionals -/

section ControlHessian
variable {n m : Type*} [Fintype n]

/-- The **LQR control-Hessian matrix** $S(B, R, P) = R + B^\top P B \in M_m(\mathbb{R})$. -/
def lqrControlHessian (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix m m ℝ :=
  R + Bᵀ * P * B

/-- Definitional formula for `Matrix.lqrControlHessian`. -/
theorem lqrControlHessian_def (B : Matrix n m ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    lqrControlHessian B R P = R + Bᵀ * P * B := rfl

/-- Entrywise evaluation of `Matrix.lqrControlHessian`. -/
@[simp, grind =]
lemma lqrControlHessian_apply (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (i j : m) : lqrControlHessian B R P i j = (R + Bᵀ * P * B) i j := rfl

/-- Symmetry of `Matrix.lqrControlHessian B R P` when `R` and `P` are symmetric. -/
theorem isSymm_lqrControlHessian (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.IsSymm) (hP : P.IsSymm) : (lqrControlHessian B R P).IsSymm :=
  hR.add (isSymm_transpose_mul_mul B hP)

/-- When `R.PosDef` and `P.PosSemidef`, `lqrControlHessian B R P` is positive definite. -/
theorem posDef_lqrControlHessian [Finite m] (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hR : R.PosDef) (hP : P.PosSemidef) :
    (lqrControlHessian B R P).PosDef := by
  rw [lqrControlHessian_def]; exact hR.add_posSemidef (posSemidef_transpose_mul_mul B hP)

end ControlHessian

section Definitions
variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **Kalman–LQR feedback gain** $K^\star(A, B, R, P) = (R + B^\top P B)^{-1} B^\top P A$. -/
noncomputable def lqrGain [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix m n ℝ :=
  (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A)

/-- Definitional formula for `Matrix.lqrGain`. -/
theorem lqrGain_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) : lqrGain A B R P = (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A) := rfl

/-- Entrywise evaluation of `Matrix.lqrGain`. -/
@[simp, grind =]
lemma lqrGain_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i : m) (j : n) :
    lqrGain A B R P i j = ((lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A)) i j := rfl

/-- Left multiplication $S(B, R, P)\,K^\star(A, B, R, P) = B^\top P A$ when $S$ is invertible. -/
theorem lqrControlHessian_mul_lqrGain [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {R : Matrix m m ℝ} {P : Matrix n n ℝ} (hS : IsUnit (lqrControlHessian B R P)) :
    lqrControlHessian B R P * lqrGain A B R P = Bᵀ * P * A := by
  rw [lqrGain_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.one_mul]

/-- Right multiplication $(K^\star)^\top S(B, R, P) = A^\top P B$ when $R, P$ are symmetric and $S$
is invertible. -/
theorem transpose_lqrGain_mul_lqrControlHessian [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.IsSymm) (hP : P.IsSymm) (hS : IsUnit (lqrControlHessian B R P)) :
    (lqrGain A B R P)ᵀ * lqrControlHessian B R P = Aᵀ * P * B := by
  have htr := congrArg Matrix.transpose (lqrControlHessian_mul_lqrGain A B hS)
  rwa [Matrix.transpose_mul, (isSymm_lqrControlHessian B hR hP).eq, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, ← Matrix.mul_assoc] at htr

/-- The **discrete-time Riccati operator**
$\mathcal{T}_{A, B, Q, R}(P) = Q + A^\top P A - A^\top P B (R + B^\top P B)^{-1} B^\top P A$. -/
noncomputable def riccatiStep [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + Aᵀ * P * A - Aᵀ * P * B * (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A)

/-- Definitional formula for `Matrix.riccatiStep`. -/
theorem riccatiStep_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    riccatiStep A B Q R P =
      Q + Aᵀ * P * A - Aᵀ * P * B * (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A) := rfl

/-- Entrywise evaluation of `Matrix.riccatiStep`. -/
@[simp, grind =]
lemma riccatiStep_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i j : n) :
    riccatiStep A B Q R P i j =
      (Q + Aᵀ * P * A - Aᵀ * P * B * (lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A)) i j := rfl

/-- `Matrix.riccatiStep` preserves symmetry whenever `Q`, `R`, and `P` are symmetric. -/
theorem isSymm_riccatiStep [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) : (riccatiStep A B Q R P).IsSymm := by
  rw [riccatiStep_def]
  refine (hQ.add (isSymm_transpose_mul_mul A hP)).sub ?_
  have htr : (Bᵀ * P * A)ᵀ = Aᵀ * P * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
      ← Matrix.mul_assoc]
  rw [← htr]
  exact isSymm_transpose_mul_mul (Bᵀ * P * A) (isSymm_lqrControlHessian B hR hP).inv

/-- A matrix `P : Matrix n n ℝ` is a **stabilizing DARE solution** for `(A, B, Q, R)` if
`P.PosSemidef`, `riccatiStep A B Q R P = P`, and `A - B * lqrGain A B R P` is Schur stable. -/
def IsStabilizingDARE [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Prop :=
  P.PosSemidef ∧ riccatiStep A B Q R P = P ∧ (A - B * lqrGain A B R P).IsSchurStable

/-- Definitional unfolding of `Matrix.IsStabilizingDARE`. -/
theorem isStabilizingDARE_def [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    IsStabilizingDARE A B Q R P =
      (P.PosSemidef ∧ riccatiStep A B Q R P = P ∧ (A - B * lqrGain A B R P).IsSchurStable) := rfl

/-- Characterization of `Matrix.IsStabilizingDARE`: `P` is positive semidefinite, solves
`riccatiStep A B Q R P = P`, and yields a Schur-stable closed-loop matrix
`A - B * lqrGain A B R P`. -/
@[simp, grind =]
lemma isStabilizingDARE_iff [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ} :
    IsStabilizingDARE A B Q R P ↔
      P.PosSemidef ∧ riccatiStep A B Q R P = P ∧ (A - B * lqrGain A B R P).IsSchurStable :=
  Iff.rfl

/-- The **$N$-step finite-horizon LQR cost functional**
$J_N(x_0, u; P_f) = \sum_{k=0}^{N-1} (x_k \cdot Q x_k + u(k) \cdot R u(k)) + x_N \cdot P_f x_N$. -/
def lqrFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ Finset.range N,
      (controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k))) +
    controlTrajectory A B x₀ u N ⬝ᵥ (Pf *ᵥ controlTrajectory A B x₀ u N)

/-- Definitional sum formula for `Matrix.lqrFiniteCost`. -/
theorem lqrFiniteCost_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrFiniteCost A B Q R Pf N x₀ u =
      (∑ k ∈ Finset.range N,
          (controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
            u k ⬝ᵥ (R *ᵥ u k))) +
        controlTrajectory A B x₀ u N ⬝ᵥ (Pf *ᵥ controlTrajectory A B x₀ u N) := rfl

/-- At horizon $0$, `Matrix.lqrFiniteCost` reduces to the terminal cost $x_0 \cdot (P_f x_0)$. -/
@[simp, grind =]
lemma lqrFiniteCost_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrFiniteCost A B Q R Pf 0 x₀ u = x₀ ⬝ᵥ (Pf *ᵥ x₀) := by simp [lqrFiniteCost]

/-- One-step horizon extension formula for `Matrix.lqrFiniteCost` at `N + 1`. -/
theorem lqrFiniteCost_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrFiniteCost A B Q R Pf (N + 1) x₀ u =
      (∑ k ∈ Finset.range N,
          (controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
            u k ⬝ᵥ (R *ᵥ u k))) +
        (controlTrajectory A B x₀ u N ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u N) +
          u N ⬝ᵥ (R *ᵥ u N) +
          controlTrajectory A B x₀ u (N + 1) ⬝ᵥ (Pf *ᵥ controlTrajectory A B x₀ u (N + 1))) := by
  rw [lqrFiniteCost_def, Finset.sum_range_succ, add_assoc]

/-- **Backward Riccati value iteration** initialized at `Pf`:
$P^{(0)} = P_f$ and $P^{(k + 1)} = \mathcal{T}_{A, B, Q, R}(P^{(k)})$. -/
noncomputable def riccatiIter [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) : ℕ → Matrix n n ℝ
  | 0 => Pf
  | k + 1 => riccatiStep A B Q R (riccatiIter A B Q R Pf k)

/-- Structural recursion characterization of `Matrix.riccatiIter`. -/
theorem riccatiIter_def [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) :
    riccatiIter A B Q R Pf = Nat.rec Pf (fun _ Pk ↦ riccatiStep A B Q R Pk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => exact congrArg (riccatiStep A B Q R) ih

/-- At iteration $0$, backward Riccati iteration `Matrix.riccatiIter` equals the terminal matrix
`Pf`. -/
@[simp, grind =]
lemma riccatiIter_zero [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) :
    riccatiIter A B Q R Pf 0 = Pf := rfl

/-- One-step recursion for `Matrix.riccatiIter`:
$P^{(k + 1)} = \mathcal{T}_{A, B, Q, R}(P^{(k)})$. -/
@[simp, grind =]
lemma riccatiIter_succ [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (k : ℕ) :
    riccatiIter A B Q R Pf (k + 1) = riccatiStep A B Q R (riccatiIter A B Q R Pf k) := rfl

end Definitions

/-! ### Single-step completion of squares, Joseph form, and Loewner monotonicity -/

section CompletionOfSquares
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- When `R.PosDef` and `P.PosSemidef`, `lqrControlHessian B R P` is invertible (`IsUnit`). -/
theorem isUnit_lqrControlHessian (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) : IsUnit (lqrControlHessian B R P) :=
  (posDef_lqrControlHessian B hR hP).isUnit

/-- When `R.PosDef` and `P.PosSemidef`, `(lqrControlHessian B R P)⁻¹` is positive definite. -/
theorem posDef_inv_lqrControlHessian (B : Matrix n m ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) : (lqrControlHessian B R P)⁻¹.PosDef :=
  (posDef_lqrControlHessian B hR hP).inv

/-- **Vector single-step LQR completion of squares**: for $R \succ 0$ and $P \succeq 0$,
$x \cdot Q x + u \cdot R u + (A x + B u) \cdot P (A x + B u) = x \cdot \mathcal{T}(P) x +
(u + K^\star x) \cdot S (u + K^\star x)$. -/
theorem lqr_step_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (riccatiStep A B Q R P *ᵥ x) +
        (u + lqrGain A B R P *ᵥ x) ⬝ᵥ
          (lqrControlHessian B R P *ᵥ (u + lqrGain A B R P *ᵥ x)) := by
  let S := lqrControlHessian B R P
  let K := lqrGain A B R P
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hSsymm : S.IsSymm := isSymm_lqrControlHessian B hRsymm hPsymm
  have hSunit : IsUnit S := isUnit_lqrControlHessian B hR hP
  have hKTSK : Kᵀ * S * K = Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A) := by
    rw [transpose_lqrGain_mul_lqrControlHessian A B hRsymm hPsymm hSunit]
    dsimp only [K, S]; rw [lqrGain_def, ← Matrix.mul_assoc]
  have hcross : (A *ᵥ x) ⬝ᵥ (P *ᵥ (B *ᵥ u)) = u ⬝ᵥ (S *ᵥ (K *ᵥ x)) := by
    rw [mulVec_mulVec x S K, lqrControlHessian_mul_lqrGain A B hSunit, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Bᵀ (P *ᵥ (A *ᵥ x)), vecMul_transpose,
      hPsymm.dotProduct_mulVec_comm]
  have hSu : u ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ (R *ᵥ u) + u ⬝ᵥ ((Bᵀ * P * B) *ᵥ u) := by
    dsimp only [S]; rw [lqrControlHessian_def, add_mulVec, dotProduct_add]
  have hricc : x ⬝ᵥ (riccatiStep A B Q R P *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) + x ⬝ᵥ ((Aᵀ * P * A) *ᵥ x) - x ⬝ᵥ ((Kᵀ * S * K) *ᵥ x) := by
    rw [riccatiStep_def]
    change x ⬝ᵥ ((Q + Aᵀ * P * A - Aᵀ * P * B * S⁻¹ * (Bᵀ * P * A)) *ᵥ x) = _
    rw [← hKTSK, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add]
  rw [hPsymm.add_dotProduct_mulVec_add, hSsymm.add_dotProduct_mulVec_add, hricc, hcross,
    ← dotProduct_transpose_mul_mul_mulVec A P x, ← dotProduct_transpose_mul_mul_mulVec B P u,
    ← dotProduct_transpose_mul_mul_mulVec K S x, hSu]
  ring

/-- Pointwise single-step LQR lower bound: for any $u \in \mathbb{R}^m$, the one-step Bellman
objective is bounded below by $x \cdot (\mathcal{T}_{A, B, Q, R}(P) x)$. -/
theorem le_lqr_step_cost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (riccatiStep A B Q R P *ᵥ x) ≤
      x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) := by
  rw [lqr_step_completion_of_squares A B Q hR hP x u]
  exact le_add_of_nonneg_right (posSemidef_quad_nonneg
    (posDef_lqrControlHessian B hR hP).posSemidef (u + lqrGain A B R P *ᵥ x))

/-- Unique pointwise minimization of the one-step LQR Bellman objective at
$u = -K^\star(A, B, R, P) x$. -/
theorem lqr_step_cost_eq_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (riccatiStep A B Q R P *ᵥ x) ↔ u = -(lqrGain A B R P *ᵥ x) := by
  rw [lqr_step_completion_of_squares A B Q hR hP x u, add_eq_left,
    posDef_quad_eq_zero_iff (posDef_lqrControlHessian B hR hP), add_eq_zero_iff_eq_neg]

/-- **Matrix Joseph completion-of-squares identity**: for any candidate gain matrix
`K : Matrix m n ℝ` with `Q.PosSemidef`, `R.PosDef`, and `P.PosSemidef`,
$Q + K^\top R K + (A - B K)^\top P (A - B K) = \mathcal{T}_{A, B, Q, R}(P) +
(K - K^\star)^\top S (K - K^\star)$. -/
theorem lqr_matrix_joseph_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) (K : Matrix m n ℝ) :
    Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) =
      riccatiStep A B Q R P +
        (K - lqrGain A B R P)ᵀ * lqrControlHessian B R P * (K - lqrGain A B R P) := by
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  refine eq_of_isSymm_of_forall_dotProduct_mulVec_eq
    ((hQsymm.add (isSymm_transpose_mul_mul K hRsymm)).add
      (isSymm_transpose_mul_mul (A - B * K) hPsymm))
    ((isSymm_riccatiStep A B hQsymm hRsymm hPsymm).add
      (isSymm_transpose_mul_mul (K - lqrGain A B R P)
        (isSymm_lqrControlHessian B hRsymm hPsymm)))
    fun x ↦ ?_
  have hvec := lqr_step_completion_of_squares A B Q hR hP x (-(K *ᵥ x))
  have hv : -(K *ᵥ x) + lqrGain A B R P *ᵥ x = -((K - lqrGain A B R P) *ᵥ x) := by
    rw [sub_mulVec, neg_sub, sub_eq_neg_add]
  simp only [add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec]
  rw [closedLoop_step_eq, hv] at hvec
  simpa only [neg_dotProduct, mulVec_neg, dotProduct_neg, neg_neg] using hvec

/-- **Symmetric positive-semidefinite Joseph representation** of `Matrix.riccatiStep`:
$\mathcal{T}_{A, B, Q, R}(P) = Q + (K^\star)^\top R K^\star +
(A - B K^\star)^\top P (A - B K^\star)$. -/
theorem riccatiStep_eq_joseph (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    riccatiStep A B Q R P =
      Q + (lqrGain A B R P)ᵀ * R * lqrGain A B R P +
        (A - B * lqrGain A B R P)ᵀ * P * (A - B * lqrGain A B R P) := by
  have hj := lqr_matrix_joseph_completion_of_squares A B hQ hR hP (lqrGain A B R P)
  rw [sub_self, transpose_zero, Matrix.zero_mul, Matrix.zero_mul, add_zero] at hj
  exact hj.symm

/-- When $Q \succeq 0$, $R \succ 0$, and $P \succeq 0$, `riccatiStep A B Q R P` is positive
semidefinite. -/
theorem posSemidef_riccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (riccatiStep A B Q R P).PosSemidef := by
  rw [riccatiStep_eq_joseph A B hQ hR hP]
  exact (hQ.add (posSemidef_transpose_mul_mul (lqrGain A B R P) hR.posSemidef)).add
    (posSemidef_transpose_mul_mul (A - B * lqrGain A B R P) hP)

/-- Every backward Riccati iterate `riccatiIter A B Q R Pf k` is positive semidefinite when
$Q \succeq 0$, $R \succ 0$, and $P_f \succeq 0$. -/
theorem posSemidef_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (k : ℕ) :
    (riccatiIter A B Q R Pf k).PosSemidef := by
  induction k with
  | zero => exact hPf
  | succ k ih => exact posSemidef_riccatiStep A B hQ hR ih

/-- **Loewner monotonicity of the discrete-time Riccati operator**: if $0 \preceq P_1 \preceq P_2$,
then $0 \preceq \mathcal{T}_{A, B, Q, R}(P_1) \preceq \mathcal{T}_{A, B, Q, R}(P_2)$. -/
theorem posSemidef_riccatiStep_sub_riccatiStep (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂₁ : (P₂ - P₁).PosSemidef) :
    (riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁).PosSemidef := by
  have hP₂ : P₂.PosSemidef := (add_sub_cancel P₁ P₂) ▸ hP₁.add hP₂₁
  set K₂ := lqrGain A B R P₂
  set AK₂ := A - B * K₂
  have hj₂ := riccatiStep_eq_joseph A B hQ hR hP₂
  have hj₁ := lqr_matrix_joseph_completion_of_squares A B hQ hR hP₁ K₂
  have hdiff : riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁ =
      AK₂ᵀ * (P₂ - P₁) * AK₂ +
        (K₂ - lqrGain A B R P₁)ᵀ * lqrControlHessian B R P₁ * (K₂ - lqrGain A B R P₁) := by
    rw [Matrix.mul_sub AK₂ᵀ P₂ P₁, Matrix.sub_mul, hj₂, eq_sub_of_add_eq' hj₁.symm]
    dsimp only [AK₂, K₂]; abel
  rw [hdiff]
  exact (posSemidef_transpose_mul_mul AK₂ hP₂₁).add
    (posSemidef_transpose_mul_mul (K₂ - lqrGain A B R P₁)
      (posDef_lqrControlHessian B hR hP₁).posSemidef)

/-- Zero-initialized Riccati value iteration is monotonically increasing in the Loewner order:
$0 = P_0 \preceq P_1 \preceq P_2 \preceq \cdots$. -/
theorem posSemidef_riccatiIter_succ_sub (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (k : ℕ) :
    (riccatiIter A B Q R 0 (k + 1) - riccatiIter A B Q R 0 k).PosSemidef := by
  induction k with
  | zero => simpa using posSemidef_riccatiStep A B hQ hR PosSemidef.zero
  | succ k ih =>
    rw [riccatiIter_succ, riccatiIter_succ]
    exact posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
      (posSemidef_riccatiIter A B hQ hR PosSemidef.zero k) ih

/-- Any symmetric positive-semidefinite DARE solution $P = \mathcal{T}_{A, B, Q, R}(P)$ satisfies
Stein's equation $P - A_\star^\top P A_\star = Q + (K^\star)^\top R K^\star$ for
$A_\star = A - B K^\star$. -/
theorem steinLinearMap_of_dare {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hdare : riccatiStep A B Q R P = P) :
    steinLinearMap (A - B * lqrGain A B R P) P =
      Q + (lqrGain A B R P)ᵀ * R * lqrGain A B R P := by
  have hj := riccatiStep_eq_joseph A B hQ hR hP
  rw [hdare] at hj; rw [steinLinearMap_apply]; exact sub_eq_of_eq_add hj

/-- **Finite-horizon telescoping identity for any DARE solution**: if $P \succeq 0$ and
$\mathcal{T}_{A, B, Q, R}(P) = P$, then for every control sequence $u$ and horizon $N$,
$\sum_{k=0}^{N-1} (x_k \cdot Q x_k + u(k) \cdot R u(k)) = x_0 \cdot P x_0 - x_N \cdot P x_N +
\sum_{k=0}^{N-1} (u(k) + K^\star x_k) \cdot S (u(k) + K^\star x_k)$. -/
theorem sum_stageCost_eq_of_dare {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (hdare : riccatiStep A B Q R P = P)
    (N : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    (∑ k ∈ Finset.range N,
        (controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ controlTrajectory A B x₀ u k) +
          u k ⬝ᵥ (R *ᵥ u k))) =
      x₀ ⬝ᵥ (P *ᵥ x₀) - controlTrajectory A B x₀ u N ⬝ᵥ (P *ᵥ controlTrajectory A B x₀ u N) +
        ∑ k ∈ Finset.range N,
          (u k + lqrGain A B R P *ᵥ controlTrajectory A B x₀ u k) ⬝ᵥ
            (lqrControlHessian B R P *ᵥ
              (u k + lqrGain A B R P *ᵥ controlTrajectory A B x₀ u k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, controlTrajectory_succ]
    have hcomp := lqr_step_completion_of_squares A B Q hR hP
      (controlTrajectory A B x₀ u N) (u N)
    rw [hdare] at hcomp; linarith

end CompletionOfSquares

end Matrix
