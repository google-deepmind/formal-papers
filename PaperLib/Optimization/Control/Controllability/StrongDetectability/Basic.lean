module

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Strong Detectability, Strong Estimators, and Observer-Error Necessity

This module defines discrete-time unknown-input-decoupled strong estimators, intrinsic strong
detectability, Rosenbrock's system matrix, Hautus's rank-matching condition, and the discrete-time
minimum-phase condition over $\mathbb{R}$, proves their kernel and row-space characterizations, and
establishes the necessity direction of Hautus's strong detectability theorem:

1. **Output trajectories, causal linear observers, and strong detectability**:
   `Matrix.linearOutput`, `Matrix.linearObserverEstimate`, `Matrix.IsStrongEstimator`,
   `Matrix.HasStrongEstimator`, `Matrix.IsStronglyDetectable`, `Matrix.rosenbrockSystemMatrix`,
   `Matrix.IsRankMatching`, and `Matrix.IsMinimumPhase`.
2. **Algebraic characterizations of rank matching and minimum phase**:
   `Matrix.isRankMatching_iff_ker_le`, `Matrix.isRankMatching_iff_exists_mul_eq`,
   `Matrix.rank_rosenbrockSystemMatrix_eq_iff`, and
   `Matrix.isMinimumPhase_iff_forall_ker_fst_eq_zero`.
3. **Observer-equation sufficiency and necessity**:
   `Matrix.isStrongEstimator_of_observer_eq`, `Matrix.isStronglyDetectable_of_observer_tendsto`,
   `Matrix.isStronglyDetectable_of_isStrongEstimator`, and
   `Matrix.isMinimumPhase_of_zero_output_tendsto`.

## Main declarations

- `Matrix.linearOutput`, `Matrix.linearOutput_def`, `Matrix.linearObserverEstimate`,
  `Matrix.linearObserverEstimate_def`, `Matrix.IsStrongEstimator`, `Matrix.isStrongEstimator_def`,
  `Matrix.HasStrongEstimator`, `Matrix.hasStrongEstimator_def`, `Matrix.IsStronglyDetectable`,
  `Matrix.isStronglyDetectable_def`, `Matrix.rosenbrockSystemMatrix`,
  `Matrix.rosenbrockSystemMatrix_def`, `Matrix.IsRankMatching`, `Matrix.isRankMatching_def`,
  `Matrix.IsMinimumPhase`, `Matrix.isMinimumPhase_def`.
- `Matrix.isRankMatching_iff_ker_le`, `Matrix.isRankMatching_iff_exists_mul_eq`,
  `Matrix.rank_rosenbrockSystemMatrix_eq_iff`,
  `Matrix.isMinimumPhase_iff_forall_ker_fst_eq_zero`.
- `Matrix.isStrongEstimator_of_observer_eq`, `Matrix.isStronglyDetectable_of_observer_tendsto`,
  `Matrix.isStronglyDetectable_of_isStrongEstimator`,
  `Matrix.isMinimumPhase_of_zero_output_tendsto`.

## References

* He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Biqiang Mu, et al., *Identifiability
  Analysis of Noise Covariances for LTI Stochastic Systems with Unknown Inputs*,
  arXiv:2209.07104 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### 1. Definitions of strong estimators, strong detectability, and Hautus conditions -/

section Definitions

/-- Deterministic discrete-time output sequence $y_k = C x_k + D d_k$ associated with the state
trajectory `controlTrajectory A B x₀ d` and unknown input sequence `d`. -/
def linearOutput {n q p : Type*} [Fintype n] [Fintype q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (k : ℕ) : p → ℝ :=
  C *ᵥ controlTrajectory A B x₀ d k + D *ᵥ d k

/-- Definitional unfolding of `Matrix.linearOutput`. -/
theorem linearOutput_def {n q p : Type*} [Fintype n] [Fintype q] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ)
    (k : ℕ) :
    linearOutput A B C D x₀ d k = C *ᵥ controlTrajectory A B x₀ d k + D *ᵥ d k := rfl

/-- Pointwise evaluation of `Matrix.linearOutput`. -/
@[simp, grind =]
theorem linearOutput_apply {n q p : Type*} [Fintype n] [Fintype q] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ)
    (k : ℕ) :
    linearOutput A B C D x₀ d k = C *ᵥ controlTrajectory A B x₀ d k + D *ᵥ d k := rfl

/-- Causal linear observer state estimate $\hat{x}_k = P z_k + E y_k$ driven by
$z_{k+1} = N z_k + L y_k$ from initial observer state `z₀` and output sequence `y`. -/
def linearObserverEstimate {n p m : Type*} [Fintype p] [Fintype m] (N : Matrix m m ℝ)
    (L : Matrix m p ℝ) (P : Matrix n m ℝ) (E : Matrix n p ℝ) (z₀ : m → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : n → ℝ :=
  P *ᵥ controlTrajectory N L z₀ y k + E *ᵥ y k

/-- Definitional unfolding of `Matrix.linearObserverEstimate`. -/
theorem linearObserverEstimate_def {n p m : Type*} [Fintype p] [Fintype m] (N : Matrix m m ℝ)
    (L : Matrix m p ℝ) (P : Matrix n m ℝ) (E : Matrix n p ℝ) (z₀ : m → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) :
    linearObserverEstimate N L P E z₀ y k = P *ᵥ controlTrajectory N L z₀ y k + E *ᵥ y k := rfl

/-- Pointwise evaluation of `Matrix.linearObserverEstimate`. -/
@[simp, grind =]
theorem linearObserverEstimate_apply {n p m : Type*} [Fintype p] [Fintype m] (N : Matrix m m ℝ)
    (L : Matrix m p ℝ) (P : Matrix n m ℝ) (E : Matrix n p ℝ) (z₀ : m → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) :
    linearObserverEstimate N L P E z₀ y k = P *ᵥ controlTrajectory N L z₀ y k + E *ᵥ y k := rfl

/-- A causal linear observer `(N, L, P, E)` of state space `m` is a **strong estimator** for
`(A, B, C, D)` if `N` is Schur stable and the estimation error $\hat{x}_k - x_k \to 0$ as
$k \to \infty$ for every initial plant state `x₀`, initial observer state `z₀`, and arbitrary
unknown input sequence `d`. -/
def IsStrongEstimator {n q p : Type*} [Fintype n] [Fintype q] [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) {m : Type*} [Fintype m]
    [DecidableEq m] (N : Matrix m m ℝ) (L : Matrix m p ℝ) (P : Matrix n m ℝ)
    (E : Matrix n p ℝ) : Prop :=
  N.IsSchurStable ∧
    ∀ (x₀ : n → ℝ) (z₀ : m → ℝ) (d : ℕ → q → ℝ),
      Tendsto (fun k ↦
        linearObserverEstimate N L P E z₀ (linearOutput A B C D x₀ d) k -
          controlTrajectory A B x₀ d k) atTop (𝓝 0)

/-- Definitional unfolding of `Matrix.IsStrongEstimator`. -/
theorem isStrongEstimator_def {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) {m : Type*}
    [Fintype m] [DecidableEq m] (N : Matrix m m ℝ) (L : Matrix m p ℝ) (P : Matrix n m ℝ)
    (E : Matrix n p ℝ) :
    IsStrongEstimator A B C D N L P E =
      (N.IsSchurStable ∧
        ∀ (x₀ : n → ℝ) (z₀ : m → ℝ) (d : ℕ → q → ℝ),
          Tendsto (fun k ↦
            linearObserverEstimate N L P E z₀ (linearOutput A B C D x₀ d) k -
              controlTrajectory A B x₀ d k) atTop (𝓝 0)) := rfl

/-- Characterization of `Matrix.IsStrongEstimator`. -/
@[simp, grind =]
theorem isStrongEstimator_iff {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} {m : Type*}
    [Fintype m] [DecidableEq m] {N : Matrix m m ℝ} {L : Matrix m p ℝ} {P : Matrix n m ℝ}
    {E : Matrix n p ℝ} :
    IsStrongEstimator A B C D N L P E ↔
      N.IsSchurStable ∧
        ∀ (x₀ : n → ℝ) (z₀ : m → ℝ) (d : ℕ → q → ℝ),
          Tendsto (fun k ↦
            linearObserverEstimate N L P E z₀ (linearOutput A B C D x₀ d) k -
              controlTrajectory A B x₀ d k) atTop (𝓝 0) := Iff.rfl

/-- Existence of a finite-order causal linear strong estimator for `(A, B, C, D)`. -/
def HasStrongEstimator {n q p : Type*} [Fintype n] [Fintype q] [Fintype p] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) p ℝ)
    (P : Matrix n (Fin m) ℝ) (E : Matrix n p ℝ), IsStrongEstimator A B C D N L P E

/-- Definitional unfolding of `Matrix.HasStrongEstimator`. -/
theorem hasStrongEstimator_def {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    HasStrongEstimator A B C D =
      ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) p ℝ)
        (P : Matrix n (Fin m) ℝ) (E : Matrix n p ℝ), IsStrongEstimator A B C D N L P E := rfl

/-- Characterization of `Matrix.HasStrongEstimator`. -/
@[simp, grind =]
theorem hasStrongEstimator_iff {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    HasStrongEstimator A B C D ↔
      ∃ (m : ℕ) (N : Matrix (Fin m) (Fin m) ℝ) (L : Matrix (Fin m) p ℝ)
        (P : Matrix n (Fin m) ℝ) (E : Matrix n p ℝ), IsStrongEstimator A B C D N L P E := Iff.rfl

/-- Intrinsic discrete-time **strong detectability** (strong* detectability in Hautus's sense):
1. No unknown input sequence from zero initial state can produce a nonzero next state $x_1 = B d_0$
   while keeping both $y_0 = 0$ and $y_1 = 0$;
2. Every trajectory `(x_k, d_k)` whose output $y_k = C x_k + D d_k$ vanishes identically satisfies
   $x_k \to 0$ as $k \to \infty$. -/
def IsStronglyDetectable {n q p : Type*} [Fintype n] [Fintype q] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  (∀ (d₀ d₁ : q → ℝ), D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ∧
    (∀ (x₀ : n → ℝ) (d : ℕ → q → ℝ),
      (∀ k : ℕ, linearOutput A B C D x₀ d k = 0) →
        Tendsto (controlTrajectory A B x₀ d) atTop (𝓝 0))

/-- Definitional unfolding of `Matrix.IsStronglyDetectable`. -/
theorem isStronglyDetectable_def {n q p : Type*} [Fintype n] [Fintype q] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsStronglyDetectable A B C D =
      ((∀ (d₀ d₁ : q → ℝ), D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ∧
        (∀ (x₀ : n → ℝ) (d : ℕ → q → ℝ),
          (∀ k : ℕ, linearOutput A B C D x₀ d k = 0) →
            Tendsto (controlTrajectory A B x₀ d) atTop (𝓝 0))) := rfl

/-- Characterization of `Matrix.IsStronglyDetectable`. -/
@[simp, grind =]
theorem isStronglyDetectable_iff {n q p : Type*} [Fintype n] [Fintype q] {A : Matrix n n ℝ}
    {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsStronglyDetectable A B C D ↔
      (∀ (d₀ d₁ : q → ℝ), D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0) ∧
        (∀ (x₀ : n → ℝ) (d : ℕ → q → ℝ),
          (∀ k : ℕ, linearOutput A B C D x₀ d k = 0) →
            Tendsto (controlTrajectory A B x₀ d) atTop (𝓝 0)) := Iff.rfl

/-- Hautus's **rank-matching condition**:
$\mathrm{rank}\begin{bmatrix} C B & D \\ D & 0 \end{bmatrix}
 = \mathrm{rank}(D) + \mathrm{rank}\begin{bmatrix} B \\ D \end{bmatrix}$. -/
def IsRankMatching {n q p : Type*} [Fintype n] [Fintype q] (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) : Prop :=
  (fromBlocks (C * B) D D 0).rank = D.rank + (fromRows B D).rank

/-- Definitional unfolding of `Matrix.IsRankMatching`. -/
theorem isRankMatching_def {n q p : Type*} [Fintype n] [Fintype q] (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsRankMatching B C D =
      ((fromBlocks (C * B) D D 0).rank = D.rank + (fromRows B D).rank) := rfl

/-- Characterization of `Matrix.IsRankMatching`. -/
@[simp, grind =]
theorem isRankMatching_iff {n q p : Type*} [Fintype n] [Fintype q] {B : Matrix n q ℝ}
    {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsRankMatching B C D ↔
      (fromBlocks (C * B) D D 0).rank = D.rank + (fromRows B D).rank := Iff.rfl

/-- The complex Rosenbrock system matrix
$\mathcal{M}(z) = \begin{bmatrix} z I_n - A & -B \\ C & D \end{bmatrix}$ for $z \in \mathbb{C}$. -/
def rosenbrockSystemMatrix {n q p : Type*} [DecidableEq n] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (z : ℂ) : Matrix (n ⊕ p) (n ⊕ q) ℂ :=
  fromBlocks (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) (-(B.map Complex.ofRealHom))
    (C.map Complex.ofRealHom) (D.map Complex.ofRealHom)

/-- Definitional unfolding of `Matrix.rosenbrockSystemMatrix`. -/
theorem rosenbrockSystemMatrix_def {n q p : Type*} [DecidableEq n] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (z : ℂ) :
    rosenbrockSystemMatrix A B C D z =
      fromBlocks (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) (-(B.map Complex.ofRealHom))
        (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) := rfl

/-- Action of `Matrix.rosenbrockSystemMatrix` on a partitioned complex vector `Sum.elim u v`. -/
@[simp, grind =]
theorem rosenbrockSystemMatrix_mulVec {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (z : ℂ)
    (u : n → ℂ) (v : q → ℂ) :
    rosenbrockSystemMatrix A B C D z *ᵥ Sum.elim u v =
      Sum.elim ((z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ u -
          (B.map Complex.ofRealHom) *ᵥ v)
        ((C.map Complex.ofRealHom) *ᵥ u + (D.map Complex.ofRealHom) *ᵥ v) := by
  simp [rosenbrockSystemMatrix, fromBlocks_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]

/-- Hautus's **discrete-time minimum-phase condition**: all invariant zeros lie inside the open
unit disk, i.e., $\mathrm{rank}(\mathcal{M}(z)) = |n| + \mathrm{rank}\begin{bmatrix} B \\ D
\end{bmatrix}$ for every $z \in \mathbb{C}$ with $|z| \ge 1$. -/
def IsMinimumPhase {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q] (A : Matrix n n ℝ)
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) : Prop :=
  ∀ z : ℂ, 1 ≤ ‖z‖ →
    (rosenbrockSystemMatrix A B C D z).rank = Fintype.card n + (fromRows B D).rank

/-- Definitional unfolding of `Matrix.IsMinimumPhase`. -/
theorem isMinimumPhase_def {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    IsMinimumPhase A B C D =
      (∀ z : ℂ, 1 ≤ ‖z‖ →
        (rosenbrockSystemMatrix A B C D z).rank = Fintype.card n + (fromRows B D).rank) := rfl

/-- Characterization of `Matrix.IsMinimumPhase`. -/
@[simp, grind =]
theorem isMinimumPhase_iff {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsMinimumPhase A B C D ↔
      ∀ z : ℂ, 1 ≤ ‖z‖ →
        (rosenbrockSystemMatrix A B C D z).rank = Fintype.card n + (fromRows B D).rank := Iff.rfl

end Definitions

/-! ### 2. Algebraic characterizations of rank matching and minimum phase -/

section AlgebraicCharacterizations

variable {n q p : Type*} [Fintype n] [Fintype q]

omit [Fintype q] in
private lemma rank_augmented_rankMatching [Finite q] (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) :
    (fromRows (fromBlocks (C * B) D D 0) (fromCols B (0 : Matrix n q ℝ))).rank =
      D.rank + (fromRows B D).rank := by
  let := Fintype.ofFinite q
  let W : Matrix (p ⊕ p) (q ⊕ q) ℝ := fromBlocks (C * B) D D 0
  let Atop : Matrix ((p ⊕ p) ⊕ n) (q ⊕ q) ℝ := fromRows W (fromCols B 0)
  let Mtarget : Matrix (p ⊕ (n ⊕ p)) (q ⊕ q) ℝ :=
    fromBlocks D (0 : Matrix p q ℝ) (0 : Matrix (n ⊕ p) q ℝ) (fromRows B D)
  let ψ : ((p ⊕ p) ⊕ n → ℝ) ≃ₗ[ℝ] (p ⊕ (n ⊕ p) → ℝ) :=
    { toFun := fun v ↦ Sum.elim (fun i ↦ v (Sum.inl (Sum.inl i)) - (C *ᵥ (v ∘ Sum.inr)) i)
        (Sum.elim (fun i ↦ v (Sum.inr i)) (fun i ↦ v (Sum.inl (Sum.inr i))))
      invFun := fun w ↦ Sum.elim
        (Sum.elim (fun i ↦ w (Sum.inl i) + (C *ᵥ (w ∘ Sum.inr ∘ Sum.inl)) i)
          (fun i ↦ w (Sum.inr (Sum.inr i))))
        (fun i ↦ w (Sum.inr (Sum.inl i)))
      map_add' := fun v₁ v₂ ↦ by
        ext (i | i | i)
        · change v₁ (Sum.inl (Sum.inl i)) + v₂ (Sum.inl (Sum.inl i)) -
              (C *ᵥ (v₁ ∘ Sum.inr + v₂ ∘ Sum.inr)) i =
            v₁ (Sum.inl (Sum.inl i)) - (C *ᵥ (v₁ ∘ Sum.inr)) i +
              (v₂ (Sum.inl (Sum.inl i)) - (C *ᵥ (v₂ ∘ Sum.inr)) i)
          rw [mulVec_add]; simp only [Pi.add_apply]; ring
        · rfl
        · rfl
      map_smul' := fun c v ↦ by
        ext (i | i | i)
        · change c * v (Sum.inl (Sum.inl i)) - (C *ᵥ (c • (v ∘ Sum.inr))) i =
            c * (v (Sum.inl (Sum.inl i)) - (C *ᵥ (v ∘ Sum.inr)) i)
          rw [mulVec_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        · rfl
        · rfl
      left_inv := fun v ↦ by
        ext ((i | i) | i)
        · change (v (Sum.inl (Sum.inl i)) - (C *ᵥ (v ∘ Sum.inr)) i) +
            (C *ᵥ (v ∘ Sum.inr)) i = v (Sum.inl (Sum.inl i))
          ring
        · rfl
        · rfl
      right_inv := fun w ↦ by
        ext (i | i | i)
        · change (w (Sum.inl i) + (C *ᵥ (w ∘ Sum.inr ∘ Sum.inl)) i) -
            (C *ᵥ (w ∘ Sum.inr ∘ Sum.inl)) i = w (Sum.inl i)
          ring
        · rfl
        · rfl }
  let φ : (q ⊕ q → ℝ) ≃ₗ[ℝ] (q ⊕ q → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sumComm q q)
  have hcomp : ψ.toLinearMap ∘ₗ Atop.mulVecLin ∘ₗ φ.toLinearMap = Mtarget.mulVecLin := by
    ext x (i | i | i)
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, mulVecLin_apply, ψ, φ, Atop, W,
        Mtarget, LinearEquiv.funCongrLeft_apply]
      have h1 : (fromRows (fromBlocks (C * B) D D 0) (fromCols B (0 : Matrix n q ℝ)) *ᵥ
          (x ∘ Equiv.sumComm q q)) (Sum.inl (Sum.inl i)) =
          ((C * B) *ᵥ (x ∘ Sum.inr) + D *ᵥ (x ∘ Sum.inl)) i := by
        simp [fromRows_mulVec, fromBlocks_mulVec]; rfl
      have h2 : (fromRows (fromBlocks (C * B) D D 0) (fromCols B (0 : Matrix n q ℝ)) *ᵥ
          (x ∘ Equiv.sumComm q q)) ∘ Sum.inr = B *ᵥ (x ∘ Sum.inr) := by
        ext j; simp [fromRows_mulVec, fromCols_mulVec]; rfl
      have h3 : (fromBlocks D (0 : Matrix p q ℝ) (0 : Matrix (n ⊕ p) q ℝ) (fromRows B D) *ᵥ x)
          (Sum.inl i) = (D *ᵥ (x ∘ Sum.inl)) i := by
        simp [fromBlocks_mulVec]
      change (fromRows W (fromCols B 0) *ᵥ (x ∘ Equiv.sumComm q q)) (Sum.inl (Sum.inl i)) -
          (C *ᵥ ((fromRows W (fromCols B 0) *ᵥ (x ∘ Equiv.sumComm q q)) ∘ Sum.inr)) i =
        (Mtarget *ᵥ x) (Sum.inl i)
      dsimp only [W, Mtarget]
      rw [h1, h2, h3, mulVec_mulVec]
      simp only [Pi.add_apply]
      ring
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, mulVecLin_apply, ψ, φ, Atop,
        Mtarget, LinearEquiv.funCongrLeft_apply, fromRows_mulVec, fromBlocks_mulVec,
        fromCols_mulVec, zero_mulVec, zero_add, add_zero]
      rfl
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, mulVecLin_apply, ψ, φ, Atop, W,
        Mtarget, LinearEquiv.funCongrLeft_apply, fromRows_mulVec, fromBlocks_mulVec,
        zero_mulVec, zero_add, add_zero]
      rfl
  have hrange : (LinearMap.range Atop.mulVecLin).map ψ.toLinearMap =
      LinearMap.range Mtarget.mulVecLin := by
    rw [← hcomp, LinearMap.range_comp, LinearMap.range_comp, φ.range, Submodule.map_top]
  calc Atop.rank = Module.finrank ℝ (LinearMap.range Atop.mulVecLin) :=
        (Matrix.finrank_range_mulVecLin Atop).symm
    _ = Module.finrank ℝ ((LinearMap.range Atop.mulVecLin).map ψ.toLinearMap) :=
          (ψ.finrank_map_eq _).symm
    _ = Mtarget.rank := by rw [hrange, Matrix.finrank_range_mulVecLin]
    _ = D.rank + (fromRows B D).rank := rank_fromBlocks_zero D (fromRows B D)

/-- **Kernel characterization of rank matching**: `IsRankMatching B C D` holds if and only if
every pair `(d₀, d₁)` annihilated by `fromBlocks (C * B) D D 0` satisfies `B *ᵥ d₀ = 0`. -/
theorem isRankMatching_iff_ker_le {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsRankMatching B C D ↔
      ∀ (d₀ d₁ : q → ℝ), D *ᵥ d₀ = 0 → (C * B) *ᵥ d₀ + D *ᵥ d₁ = 0 → B *ᵥ d₀ = 0 := by
  let W : Matrix (p ⊕ p) (q ⊕ q) ℝ := fromBlocks (C * B) D D 0
  let B0 : Matrix n (q ⊕ q) ℝ := fromCols B 0
  let Atop : Matrix ((p ⊕ p) ⊕ n) (q ⊕ q) ℝ := fromRows W B0
  have hker_eq : LinearMap.ker Atop.mulVecLin =
      LinearMap.ker W.mulVecLin ⊓ LinearMap.ker B0.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_inf, Atop]
    constructor
    · intro h
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
      · simpa using congrFun h (Sum.inl i)
      · simpa using congrFun h (Sum.inr i)
    · rintro ⟨h1, h2⟩
      ext (i | i)
      · simpa using congrFun h1 i
      · simpa using congrFun h2 i
  have haug : Atop.rank = D.rank + (fromRows B D).rank := rank_augmented_rankMatching B C D
  have hW_rk : W.rank + Module.finrank ℝ (LinearMap.ker W.mulVecLin) =
      Module.finrank ℝ (q ⊕ q → ℝ) := by
    simpa only [Matrix.finrank_range_mulVecLin] using W.mulVecLin.finrank_range_add_finrank_ker
  have hA_rk : Atop.rank + Module.finrank ℝ (LinearMap.ker Atop.mulVecLin) =
      Module.finrank ℝ (q ⊕ q → ℝ) := by
    simpa only [Matrix.finrank_range_mulVecLin] using Atop.mulVecLin.finrank_range_add_finrank_ker
  constructor
  · intro hrm d₀ d₁ hD0 hCBD
    have hWA : W.rank = Atop.rank := (isRankMatching_iff.mp hrm).trans haug.symm
    have hfin_ker :
        Module.finrank ℝ (↥(LinearMap.ker W.mulVecLin ⊓ LinearMap.ker B0.mulVecLin)) =
          Module.finrank ℝ (LinearMap.ker W.mulVecLin) := by
      rw [← hker_eq]
      omega
    have hle : LinearMap.ker W.mulVecLin ≤ LinearMap.ker B0.mulVecLin := by
      have heq := Submodule.eq_of_le_of_finrank_eq inf_le_left hfin_ker
      intro x hx
      rw [← heq] at hx
      exact hx.2
    have hxW : Sum.elim d₀ d₁ ∈ LinearMap.ker W.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]
      ext (i | i)
      · simpa [W, fromBlocks_mulVec] using congrFun hCBD i
      · simpa [W, fromBlocks_mulVec] using congrFun hD0 i
    have hxB := hle hxW
    rw [LinearMap.mem_ker, mulVecLin_apply] at hxB
    simpa [B0, fromCols_mulVec] using hxB
  · intro hker
    have hle : LinearMap.ker W.mulVecLin ≤ LinearMap.ker B0.mulVecLin := by
      intro x hx
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      have h1 : (C * B) *ᵥ (x ∘ Sum.inl) + D *ᵥ (x ∘ Sum.inr) = 0 :=
        funext fun i ↦ by simpa [W, fromBlocks_mulVec] using congrFun hx (Sum.inl i)
      have h2 : D *ᵥ (x ∘ Sum.inl) = 0 :=
        funext fun i ↦ by simpa [W, fromBlocks_mulVec] using congrFun hx (Sum.inr i)
      have h3 := hker (x ∘ Sum.inl) (x ∘ Sum.inr) h2 h1
      simpa [B0, fromCols_mulVec] using h3
    have hinf : LinearMap.ker Atop.mulVecLin = LinearMap.ker W.mulVecLin := by
      rw [hker_eq, inf_eq_left.mpr hle]
    rw [hinf] at hA_rk
    have hWA : W.rank = Atop.rank := by omega
    exact isRankMatching_iff.mpr (hWA.trans haug)

/-- **Row-space factorization characterization of rank matching**: `IsRankMatching B C D` holds
if and only if there exist matrices `E, L₁ : Matrix n p ℝ` solving `E * (C * B) + L₁ * D = B`
and `E * D = 0`. -/
theorem isRankMatching_iff_exists_mul_eq [Fintype p] {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} :
    IsRankMatching B C D ↔
      ∃ (E L₁ : Matrix n p ℝ), E * (C * B) + L₁ * D = B ∧ E * D = 0 := by
  let W : Matrix (p ⊕ p) (q ⊕ q) ℝ := fromBlocks (C * B) D D 0
  let B0 : Matrix n (q ⊕ q) ℝ := fromCols B 0
  let Atop : Matrix ((p ⊕ p) ⊕ n) (q ⊕ q) ℝ := fromRows W B0
  constructor
  · intro hrm
    have hrank : W.rank = Atop.rank :=
      (isRankMatching_iff.mp hrm).trans (rank_augmented_rankMatching B C D).symm
    have hrange_le : LinearMap.range Wᵀ.mulVecLin ≤ LinearMap.range Atopᵀ.mulVecLin := by
      rintro y ⟨u, rfl⟩
      refine ⟨Sum.elim u 0, ?_⟩
      ext x
      simp [Atop]
    have hfin : Module.finrank ℝ (LinearMap.range Wᵀ.mulVecLin) =
        Module.finrank ℝ (LinearMap.range Atopᵀ.mulVecLin) := by
      rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, rank_transpose,
        rank_transpose]
      exact hrank
    have hrange_eq : LinearMap.range Wᵀ.mulVecLin = LinearMap.range Atopᵀ.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hrange_le hfin
    have hcol : ∀ i : n, ∃ u : p ⊕ p → ℝ, Wᵀ *ᵥ u = fun j ↦ B0 i j := by
      intro i
      have hmem : (fun j ↦ B0 i j) ∈ LinearMap.range Atopᵀ.mulVecLin := by
        classical
        refine ⟨Pi.single (Sum.inr i) 1, ?_⟩
        ext j
        simp [Atop]
      rw [← hrange_eq] at hmem
      exact hmem
    choose u hu using hcol
    let E : Matrix n p ℝ := Matrix.of fun i j ↦ u i (Sum.inl j)
    let L₁ : Matrix n p ℝ := Matrix.of fun i j ↦ u i (Sum.inr j)
    refine ⟨E, L₁, ?_, ?_⟩
    · ext i j
      have hij := congrFun (hu i) (Sum.inl j)
      simpa [W, B0, E, L₁, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using hij
    · ext i j
      have hij := congrFun (hu i) (Sum.inr j)
      simpa [W, B0, E, L₁, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using hij
  · rintro ⟨E, L₁, hECB, hED⟩
    rw [isRankMatching_iff_ker_le]
    intro d₀ d₁ hD0 hCBD
    have hED1 : E *ᵥ (D *ᵥ d₁) = 0 := by rw [mulVec_mulVec, hED, zero_mulVec]
    calc B *ᵥ d₀ = (E * (C * B) + L₁ * D) *ᵥ d₀ := by rw [hECB]
      _ = E *ᵥ ((C * B) *ᵥ d₀) + L₁ *ᵥ (D *ᵥ d₀) := by rw [add_mulVec, mulVec_mulVec, mulVec_mulVec]
      _ = E *ᵥ ((C * B) *ᵥ d₀) + E *ᵥ (D *ᵥ d₁) := by rw [hD0, mulVec_zero, hED1]
      _ = E *ᵥ ((C * B) *ᵥ d₀ + D *ᵥ d₁) := (mulVec_add E _ _).symm
      _ = 0 := by rw [hCBD, mulVec_zero]

/-- **Kernel characterization of the Rosenbrock rank equation**: for any `z : ℂ`,
`(rosenbrockSystemMatrix A B C D z).rank = Fintype.card n + (fromRows B D).rank` if and only if
every vector `(u, v)` in the kernel of `rosenbrockSystemMatrix A B C D z` has `u = 0`. -/
theorem rank_rosenbrockSystemMatrix_eq_iff [Finite p] [DecidableEq n] {A : Matrix n n ℝ}
    {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} (z : ℂ) :
    (rosenbrockSystemMatrix A B C D z).rank = Fintype.card n + (fromRows B D).rank ↔
      ∀ (u : n → ℂ) (v : q → ℂ),
        (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ u -
            (B.map Complex.ofRealHom) *ᵥ v = 0 →
        (C.map Complex.ofRealHom) *ᵥ u + (D.map Complex.ofRealHom) *ᵥ v = 0 → u = 0 := by
  let Mz : Matrix (n ⊕ p) (n ⊕ q) ℂ := rosenbrockSystemMatrix A B C D z
  let BDℂ : Matrix (n ⊕ p) q ℂ := (fromRows B D).map Complex.ofRealHom
  have hBD_rk : BDℂ.rank = (fromRows B D).rank :=
    Matrix.rank_map (fromRows B D) Complex.ofRealHom
  have hMz_rk : Mz.rank + Module.finrank ℂ (LinearMap.ker Mz.mulVecLin) =
      Fintype.card n + Fintype.card q := by
    have h := Mz.mulVecLin.finrank_range_add_finrank_ker
    rwa [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
  have hBD_null : (fromRows B D).rank + Module.finrank ℂ (LinearMap.ker BDℂ.mulVecLin) =
      Fintype.card q := by
    have h := BDℂ.mulVecLin.finrank_range_add_finrank_ker
    rwa [Matrix.finrank_range_mulVecLin, hBD_rk, Module.finrank_fintype_fun_eq_card] at h
  have hmap_emb : ∀ v : q → ℂ, v ∈ LinearMap.ker BDℂ.mulVecLin →
      Sum.elim (0 : n → ℂ) v ∈ LinearMap.ker Mz.mulVecLin := fun v hv ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
    have hBv : (B.map Complex.ofRealHom) *ᵥ v = 0 := by
      ext i; simpa [BDℂ, mulVec, dotProduct] using congrFun hv (Sum.inl i)
    have hDv : (D.map Complex.ofRealHom) *ᵥ v = 0 := by
      ext i; simpa [BDℂ, mulVec, dotProduct] using congrFun hv (Sum.inr i)
    rw [show Mz = rosenbrockSystemMatrix A B C D z from rfl, rosenbrockSystemMatrix_mulVec,
      mulVec_zero, zero_sub, hBv, neg_zero, mulVec_zero, zero_add, hDv]
    ext (i | i) <;> rfl
  let emb : LinearMap.ker BDℂ.mulVecLin →ₗ[ℂ] LinearMap.ker Mz.mulVecLin :=
    { toFun := fun v ↦ ⟨Sum.elim 0 v.val, hmap_emb v.val v.property⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by ext (i | j) <;> simp)
      map_smul' := fun c v ↦ Subtype.ext (by ext (i | j) <;> simp) }
  have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦
    Subtype.ext (funext fun j ↦ by simpa [emb] using congrFun (congrArg Subtype.val h) (Sum.inr j))
  constructor
  · intro hrank u v htop hbot
    have hfin_eq : Module.finrank ℂ (LinearMap.ker BDℂ.mulVecLin) =
        Module.finrank ℂ (LinearMap.ker Mz.mulVecLin) := by
      change Mz.rank = Fintype.card n + (fromRows B D).rank at hrank
      omega
    have hsurj : Function.Surjective emb := by
      rw [← LinearMap.range_eq_top]
      exact Submodule.eq_top_of_finrank_eq
        ((LinearEquiv.ofInjective emb hemb_inj).finrank_eq.symm.trans hfin_eq)
    have hmem : Sum.elim u v ∈ LinearMap.ker Mz.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, show Mz = rosenbrockSystemMatrix A B C D z from rfl,
        rosenbrockSystemMatrix_mulVec, htop, hbot]
      ext (i | i) <;> rfl
    obtain ⟨w, hw⟩ := hsurj ⟨Sum.elim u v, hmem⟩
    ext i
    simpa [emb] using (congrFun (congrArg Subtype.val hw) (Sum.inl i)).symm
  · intro hker
    have hsurj : Function.Surjective emb := by
      rintro ⟨x, hx⟩
      rw [LinearMap.mem_ker, mulVecLin_apply] at hx
      have hx_eq : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | j) <;> rfl
      rw [hx_eq, show Mz = rosenbrockSystemMatrix A B C D z from rfl,
        rosenbrockSystemMatrix_mulVec] at hx
      have htop : (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ (x ∘ Sum.inl) -
          (B.map Complex.ofRealHom) *ᵥ (x ∘ Sum.inr) = 0 :=
        funext fun i ↦ congrFun hx (Sum.inl i)
      have hbot : (C.map Complex.ofRealHom) *ᵥ (x ∘ Sum.inl) +
          (D.map Complex.ofRealHom) *ᵥ (x ∘ Sum.inr) = 0 :=
        funext fun i ↦ congrFun hx (Sum.inr i)
      have hu0 : x ∘ Sum.inl = 0 := hker (x ∘ Sum.inl) (x ∘ Sum.inr) htop hbot
      have hBv : (B.map Complex.ofRealHom) *ᵥ (x ∘ Sum.inr) = 0 := by simpa [hu0] using htop
      have hDv : (D.map Complex.ofRealHom) *ᵥ (x ∘ Sum.inr) = 0 := by simpa [hu0] using hbot
      have hv_mem : x ∘ Sum.inr ∈ LinearMap.ker BDℂ.mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        ext (i | i)
        · simpa [BDℂ, mulVec, dotProduct] using congrFun hBv i
        · simpa [BDℂ, mulVec, dotProduct] using congrFun hDv i
      refine ⟨⟨x ∘ Sum.inr, hv_mem⟩, Subtype.ext ?_⟩
      ext (i | j)
      · exact (congrFun hu0 i).symm
      · rfl
    have hfin_eq : Module.finrank ℂ (LinearMap.ker BDℂ.mulVecLin) =
        Module.finrank ℂ (LinearMap.ker Mz.mulVecLin) :=
      (LinearEquiv.ofBijective emb ⟨hemb_inj, hsurj⟩).finrank_eq
    change Mz.rank = Fintype.card n + (fromRows B D).rank
    omega

/-- **Kernel characterization of `Matrix.IsMinimumPhase`**: all invariant zeros of `(A, B, C, D)`
lie inside the open unit disk if and only if for every `z : ℂ` with `1 ≤ ‖z‖`, every vector
`(u, v)` in `ker (rosenbrockSystemMatrix A B C D z)` has `u = 0`. -/
theorem isMinimumPhase_iff_forall_ker_fst_eq_zero [Finite p] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ} :
    IsMinimumPhase A B C D ↔
      ∀ (z : ℂ), 1 ≤ ‖z‖ → ∀ (u : n → ℂ) (v : q → ℂ),
        (z • (1 : Matrix n n ℂ) - A.map Complex.ofRealHom) *ᵥ u -
            (B.map Complex.ofRealHom) *ᵥ v = 0 →
        (C.map Complex.ofRealHom) *ᵥ u + (D.map Complex.ofRealHom) *ᵥ v = 0 → u = 0 := by
  simp_rw [isMinimumPhase_iff, rank_rosenbrockSystemMatrix_eq_iff]

end AlgebraicCharacterizations

/-! ### 3. Observer-equation sufficiency and strong-estimator necessity -/

section Necessity

section WithFintypeP

variable {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]

/-- **Luenberger–Hautus observer-equation sufficiency**: if `(N, L, P, E)` and `T` satisfy
`N.IsSchurStable`, `E * D = 0`, `P * T + E * C = 1`, `N * T + L * C = T * A`, and `L * D = T * B`,
then `(N, L, P, E)` is a strong estimator for `(A, B, C, D)`. -/
theorem isStrongEstimator_of_observer_eq [DecidableEq n] {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix m m ℝ} {L : Matrix m p ℝ} {P : Matrix n m ℝ} {E : Matrix n p ℝ}
    (T : Matrix m n ℝ) (hN : N.IsSchurStable) (hED : E * D = 0) (hPT : P * T + E * C = 1)
    (hNT : N * T + L * C = T * A) (hLD : L * D = T * B) :
    IsStrongEstimator A B C D N L P E := by
  refine ⟨hN, fun x₀ z₀ d ↦ ?_⟩
  let y := linearOutput A B C D x₀ d
  let x := controlTrajectory A B x₀ d
  let z := controlTrajectory N L z₀ y
  have heta : ∀ k : ℕ, z k - T *ᵥ x k = (N ^ k) *ᵥ (z₀ - T *ᵥ x₀) := by
    intro k
    induction k with
    | zero => simp [x, z]
    | succ k ih =>
      have hstep : z (k + 1) - T *ᵥ x (k + 1) = N *ᵥ (z k - T *ᵥ x k) := by
        change (N *ᵥ z k + L *ᵥ (C *ᵥ x k + D *ᵥ d k)) -
            T *ᵥ (A *ᵥ x k + B *ᵥ d k) = N *ᵥ (z k - T *ᵥ x k)
        simp only [mulVec_add, mulVec_sub, mulVec_mulVec]
        have h1 : (N * T) *ᵥ x k + (L * C) *ᵥ x k = (T * A) *ᵥ x k := by
          rw [← add_mulVec, hNT]
        have h2 : (L * D) *ᵥ d k = (T * B) *ᵥ d k := by rw [hLD]
        ext i
        have h1i := congrFun h1 i
        have h2i := congrFun h2 i
        simp only [Pi.add_apply, Pi.sub_apply] at h1i h2i ⊢
        linarith
      rw [hstep, ih, mulVec_mulVec, ← pow_succ']
  have herr : ∀ k : ℕ, linearObserverEstimate N L P E z₀ y k - x k =
      P *ᵥ ((N ^ k) *ᵥ (z₀ - T *ᵥ x₀)) := fun k ↦ by
    rw [linearObserverEstimate_apply, ← heta k]
    change P *ᵥ z k + E *ᵥ (C *ᵥ x k + D *ᵥ d k) - x k = P *ᵥ (z k - T *ᵥ x k)
    rw [mulVec_add, mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hED, zero_mulVec,
      add_zero]
    have h1 : (P * T) *ᵥ x k + (E * C) *ᵥ x k = x k := by
      rw [← add_mulVec, hPT, one_mulVec]
    ext i
    have h1i := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply] at h1i ⊢
    linarith
  have hcont : Continuous (fun M : Matrix m m ℝ ↦ P *ᵥ (M *ᵥ (z₀ - T *ᵥ x₀))) := by fun_prop
  have h0 : P *ᵥ ((0 : Matrix m m ℝ) *ᵥ (z₀ - T *ᵥ x₀)) = 0 := by rw [zero_mulVec, mulVec_zero]
  have hlim : Tendsto (fun k : ℕ ↦ P *ᵥ ((N ^ k) *ᵥ (z₀ - T *ᵥ x₀))) atTop (𝓝 0) :=
    h0 ▸ (hcont.tendsto 0).comp (isSchurStable_iff.mp hN)
  exact hlim.congr fun k ↦ (herr k).symm

private lemma mul_D_eq_zero_of_observer_tendsto {m : Type*} [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix m m ℝ} {L : Matrix m p ℝ} {P : Matrix n m ℝ} {E : Matrix n p ℝ}
    (hconv : ∀ (x₀ : n → ℝ) (z₀ : m → ℝ) (d : ℕ → q → ℝ),
      Tendsto (fun k ↦
        linearObserverEstimate N L P E z₀ (linearOutput A B C D x₀ d) k -
          controlTrajectory A B x₀ d k) atTop (𝓝 0)) :
    E * D = 0 := by
  by_contra hne
  have hex : ∃ u : q → ℝ, (E * D) *ᵥ u ≠ 0 := by
    by_contra! hall
    apply hne
    classical
    ext i j
    simpa using congrFun (hall (Pi.single j 1)) i
  obtain ⟨u, hu⟩ := hex
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, ((E * D) *ᵥ u) i₀ ≠ 0 := Function.ne_iff.mp hu
  let v : n → ℝ := (E * D) *ᵥ u
  let coeff (xk : n → ℝ) (zk : m → ℝ) : ℝ :=
    (1 - (P *ᵥ zk + (E * C) *ᵥ xk - xk) i₀) / v i₀
  let statePair : ℕ → (n → ℝ) × (m → ℝ) :=
    Nat.rec (0, 0) fun _ st ↦
      let dk := coeff st.1 st.2 • u
      let yk := C *ᵥ st.1 + D *ᵥ dk
      (A *ᵥ st.1 + B *ᵥ dk, N *ᵥ st.2 + L *ᵥ yk)
  let d : ℕ → q → ℝ := fun k ↦ coeff (statePair k).1 (statePair k).2 • u
  have htraj : ∀ k : ℕ,
      controlTrajectory A B 0 d k = (statePair k).1 ∧
        controlTrajectory N L 0 (linearOutput A B C D 0 d) k = (statePair k).2 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · change A *ᵥ controlTrajectory A B 0 d k + B *ᵥ d k = _
        rw [ih.1]
      · change N *ᵥ controlTrajectory N L 0 (linearOutput A B C D 0 d) k +
            L *ᵥ (C *ᵥ controlTrajectory A B 0 d k + D *ᵥ d k) = _
        rw [ih.1, ih.2]
  have herr_one : ∀ k : ℕ,
      (linearObserverEstimate N L P E 0 (linearOutput A B C D 0 d) k -
        controlTrajectory A B 0 d k) i₀ = 1 := fun k ↦ by
    rw [linearObserverEstimate_apply, linearOutput_apply, (htraj k).1, (htraj k).2, mulVec_add,
      mulVec_mulVec, mulVec_mulVec]
    change (P *ᵥ (statePair k).2 + ((E * C) *ᵥ (statePair k).1 +
        (E * D) *ᵥ (coeff (statePair k).1 (statePair k).2 • u)) - (statePair k).1) i₀ = 1
    rw [mulVec_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hcancel : coeff (statePair k).1 (statePair k).2 * v i₀ =
        1 - (P *ᵥ (statePair k).2 + (E * C) *ᵥ (statePair k).1 - (statePair k).1) i₀ :=
      div_mul_cancel₀ _ hi₀
    simp only [v, Pi.add_apply, Pi.sub_apply] at hcancel
    linarith
  have hlim := tendsto_pi_nhds.mp (hconv 0 0 d) i₀
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hlim.congr fun k ↦ herr_one k
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h10

private lemma decoup_B_of_observer_tendsto {m : Type*} [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix m m ℝ} {L : Matrix m p ℝ} {P : Matrix n m ℝ} {E : Matrix n p ℝ}
    (hconv : ∀ (x₀ : n → ℝ) (z₀ : m → ℝ) (d : ℕ → q → ℝ),
      Tendsto (fun k ↦
        linearObserverEstimate N L P E z₀ (linearOutput A B C D x₀ d) k -
          controlTrajectory A B x₀ d k) atTop (𝓝 0)) :
    E * (C * B) + (P * L) * D = B := by
  by_contra hne
  let M : Matrix n q ℝ := E * (C * B) + (P * L) * D - B
  have hM_ne : M ≠ 0 := sub_ne_zero.mpr hne
  have hex : ∃ u : q → ℝ, M *ᵥ u ≠ 0 := by
    by_contra! hall
    apply hM_ne
    classical
    ext i j
    simpa using congrFun (hall (Pi.single j 1)) i
  obtain ⟨u, hu⟩ := hex
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n, (M *ᵥ u) i₀ ≠ 0 := Function.ne_iff.mp hu
  let v : n → ℝ := M *ᵥ u
  let base (xk : n → ℝ) (zk : m → ℝ) : ℝ :=
    (((P * N) *ᵥ zk) i₀ + (((P * L) * C) *ᵥ xk) i₀ + ((E * C * A) *ᵥ xk) i₀ - (A *ᵥ xk) i₀)
  let coeff (xk : n → ℝ) (zk : m → ℝ) : ℝ := (1 - base xk zk) / v i₀
  let evenState : ℕ → (n → ℝ) × (m → ℝ) :=
    Nat.rec (0, 0) fun _ st ↦
      let d0 := coeff st.1 st.2 • u
      let y0 := C *ᵥ st.1 + D *ᵥ d0
      let x1 := A *ᵥ st.1 + B *ᵥ d0
      let z1 := N *ᵥ st.2 + L *ᵥ y0
      let y1 := C *ᵥ x1
      (A *ᵥ x1, N *ᵥ z1 + L *ᵥ y1)
  let d : ℕ → q → ℝ := fun k ↦
    if k % 2 = 0 then coeff (evenState (k / 2)).1 (evenState (k / 2)).2 • u else 0
  have hd_even : ∀ j : ℕ, d (2 * j) = coeff (evenState j).1 (evenState j).2 • u := fun j ↦ by
    simp [d]
  have hd_odd : ∀ j : ℕ, d (2 * j + 1) = 0 := fun j ↦ by
    simp [d]
  have htraj_even : ∀ j : ℕ,
      controlTrajectory A B 0 d (2 * j) = (evenState j).1 ∧
        controlTrajectory N L 0 (linearOutput A B C D 0 d) (2 * j) = (evenState j).2 := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      have h2j : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [h2j]
      have hx1 : controlTrajectory A B 0 d (2 * j + 1) =
          A *ᵥ (evenState j).1 + B *ᵥ (coeff (evenState j).1 (evenState j).2 • u) := by
        rw [controlTrajectory_succ, ih.1, hd_even]
      have hz1 : controlTrajectory N L 0 (linearOutput A B C D 0 d) (2 * j + 1) =
          N *ᵥ (evenState j).2 +
            L *ᵥ (C *ᵥ (evenState j).1 + D *ᵥ (coeff (evenState j).1 (evenState j).2 • u)) := by
        rw [controlTrajectory_succ, ih.2, linearOutput_apply, ih.1, hd_even]
      refine ⟨?_, ?_⟩
      · rw [controlTrajectory_succ, hx1, hd_odd, mulVec_zero, add_zero]
      · rw [controlTrajectory_succ, hz1, linearOutput_apply, hx1, hd_odd, mulVec_zero, add_zero]
  have herr_odd : ∀ j : ℕ,
      (linearObserverEstimate N L P E 0 (linearOutput A B C D 0 d) (2 * j + 1) -
        controlTrajectory A B 0 d (2 * j + 1)) i₀ = 1 := fun j ↦ by
    let xk := (evenState j).1
    let zk := (evenState j).2
    let c := coeff xk zk
    have hx1 : controlTrajectory A B 0 d (2 * j + 1) = A *ᵥ xk + B *ᵥ (c • u) := by
      rw [controlTrajectory_succ, (htraj_even j).1, hd_even]
    have hz1 : controlTrajectory N L 0 (linearOutput A B C D 0 d) (2 * j + 1) =
        N *ᵥ zk + L *ᵥ (C *ᵥ xk + D *ᵥ (c • u)) := by
      rw [controlTrajectory_succ, (htraj_even j).2, linearOutput_apply, (htraj_even j).1, hd_even]
    have hy1 : linearOutput A B C D 0 d (2 * j + 1) = C *ᵥ (A *ᵥ xk + B *ᵥ (c • u)) := by
      rw [linearOutput_apply, hx1, hd_odd, mulVec_zero, add_zero]
    rw [linearObserverEstimate_apply, hx1, hz1, hy1]
    simp only [mulVec_add, mulVec_mulVec, mulVec_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hv_exp : v i₀ = ((E * (C * B)) *ᵥ u) i₀ + ((P * (L * D)) *ᵥ u) i₀ - (B *ᵥ u) i₀ := by
      simp [v, M, sub_mulVec, add_mulVec, Matrix.mul_assoc]
    have hcancel : c * v i₀ = 1 - base xk zk := div_mul_cancel₀ _ hi₀
    have hb_eq : base xk zk =
        ((P * N) *ᵥ zk) i₀ + ((P * (L * C)) *ᵥ xk) i₀ + ((E * (C * A)) *ᵥ xk) i₀ -
          (A *ᵥ xk) i₀ := by
      simp [base, Matrix.mul_assoc]
    rw [hb_eq, hv_exp] at hcancel
    linarith [hcancel]
  have hlim := (tendsto_pi_nhds.mp (hconv 0 0 d) i₀).comp
    (tendsto_atTop_mono (fun j : ℕ ↦ show j ≤ 2 * j + 1 by omega) tendsto_id)
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hlim.congr fun j ↦ herr_odd j
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim1
  norm_num at h10

/-- Any finite-order causal linear observer whose estimation error converges to `0` for all
initial states and unknown input sequences implies `Matrix.IsStronglyDetectable`. -/
theorem isStronglyDetectable_of_observer_tendsto {m : Type*} [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix m m ℝ} {L : Matrix m p ℝ} {P : Matrix n m ℝ} {E : Matrix n p ℝ}
    (hconv : ∀ (x₀ : n → ℝ) (z₀ : m → ℝ) (d : ℕ → q → ℝ),
      Tendsto (fun k ↦
        linearObserverEstimate N L P E z₀ (linearOutput A B C D x₀ d) k -
          controlTrajectory A B x₀ d k) atTop (𝓝 0)) :
    IsStronglyDetectable A B C D := by
  have hED : E * D = 0 := mul_D_eq_zero_of_observer_tendsto hconv
  have hB : E * (C * B) + (P * L) * D = B := decoup_B_of_observer_tendsto hconv
  have hrm : IsRankMatching B C D := isRankMatching_iff_exists_mul_eq.mpr ⟨E, P * L, hB, hED⟩
  refine ⟨isRankMatching_iff_ker_le.mp hrm, fun x₀ d hy0 ↦ ?_⟩
  have hconv0 := hconv x₀ 0 d
  have hzero_est : ∀ k : ℕ,
      linearObserverEstimate N L P E 0 (linearOutput A B C D x₀ d) k = 0 := fun k ↦ by
    have hy_fun : linearOutput A B C D x₀ d = 0 := funext hy0
    rw [linearObserverEstimate_apply, hy_fun, controlTrajectory_zero_init_zero_control,
      Pi.zero_apply, mulVec_zero, mulVec_zero, add_zero]
  have hneg : Tendsto (fun k ↦ -controlTrajectory A B x₀ d k) atTop (𝓝 0) :=
    hconv0.congr fun k ↦ by rw [hzero_est k, zero_sub]
  simpa using hneg.neg

/-- Any strong estimator of any finite order implies `Matrix.IsStronglyDetectable`. -/
theorem isStronglyDetectable_of_isStrongEstimator {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    {N : Matrix m m ℝ} {L : Matrix m p ℝ} {P : Matrix n m ℝ} {E : Matrix n p ℝ}
    (hest : IsStrongEstimator A B C D N L P E) :
    IsStronglyDetectable A B C D :=
  isStronglyDetectable_of_observer_tendsto hest.2

private lemma mulVec_map_ofReal_apply {ι₁ ι₂ : Type*} [Fintype ι₂]
    {f : ℂ → ℝ} (hf_add : ∀ a b, f (a + b) = f a + f b)
    (hf_smul : ∀ (r : ℝ) (c : ℂ), f ((r : ℂ) * c) = r * f c)
    (M : Matrix ι₁ ι₂ ℝ) (w : ι₂ → ℂ) (i : ι₁) :
    (M *ᵥ fun j ↦ f (w j)) i = f (((M.map Complex.ofRealHom) *ᵥ w) i) := by
  have hf_sum : ∀ (s : Finset ι₂) (g : ι₂ → ℂ),
      f (∑ x ∈ s, g x) = ∑ x ∈ s, f (g x) := fun s g ↦ by
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : f 0 = 0 := by simpa using hf_smul 0 0
      simp [h0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, hf_add, ih, Finset.sum_insert ha]
  change ∑ j, M i j * f (w j) = f (∑ j, ((M i j : ℝ) : ℂ) * w j)
  rw [hf_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (hf_smul (M i j) (w j)).symm

end WithFintypeP

/-- Every trajectory with identically zero output tending to `0` implies `Matrix.IsMinimumPhase`.
-/
theorem isMinimumPhase_of_zero_output_tendsto {n q p : Type*} [Fintype n] [Fintype q] [Finite p]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hzero : ∀ (x₀ : n → ℝ) (d : ℕ → q → ℝ),
      (∀ k : ℕ, linearOutput A B C D x₀ d k = 0) →
        Tendsto (controlTrajectory A B x₀ d) atTop (𝓝 0)) :
    IsMinimumPhase A B C D := by
  rw [isMinimumPhase_iff_forall_ker_fst_eq_zero]
  intro z hz u v htop hbot
  have hAv : (A.map Complex.ofRealHom) *ᵥ u + (B.map Complex.ofRealHom) *ᵥ v = z • u := by
    have h1 := sub_eq_zero.mp htop
    rw [sub_mulVec, smul_mulVec, one_mulVec] at h1
    rw [add_comm]
    exact (sub_eq_iff_eq_add.mp h1).symm
  have hpart : ∀ (f : ℂ → ℝ) (_ : ∀ a b, f (a + b) = f a + f b)
      (_ : ∀ (r : ℝ) (c : ℂ), f ((r : ℂ) * c) = r * f c),
      Tendsto (fun k : ℕ ↦ fun i : n ↦ f (z ^ k * u i)) atTop (𝓝 0) := by
    intro f hf_add hf_smul
    let x₀ : n → ℝ := fun i ↦ f (u i)
    let d : ℕ → q → ℝ := fun k j ↦ f (z ^ k * v j)
    have hx_eq : ∀ k : ℕ, controlTrajectory A B x₀ d k = fun i ↦ f (z ^ k * u i) := by
      intro k
      induction k with
      | zero => ext i; simp [x₀]
      | succ k ih =>
        rw [controlTrajectory_succ, ih]
        ext i
        change (A *ᵥ fun j ↦ f (z ^ k * u j)) i + (B *ᵥ fun j ↦ f (z ^ k * v j)) i =
          f (z ^ (k + 1) * u i)
        rw [mulVec_map_ofReal_apply hf_add hf_smul A (fun j ↦ z ^ k * u j) i,
          mulVec_map_ofReal_apply hf_add hf_smul B (fun j ↦ z ^ k * v j) i, ← hf_add]
        congr 1
        have hstep : ((A.map Complex.ofRealHom) *ᵥ fun j ↦ z ^ k * u j) i +
            ((B.map Complex.ofRealHom) *ᵥ fun j ↦ z ^ k * v j) i =
            z ^ k * (((A.map Complex.ofRealHom) *ᵥ u + (B.map Complex.ofRealHom) *ᵥ v) i) := by
          simp only [Pi.add_apply, mulVec, dotProduct]
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hstep, hAv, Pi.smul_apply, smul_eq_mul, pow_succ]
        ring
    have hy_zero : ∀ k : ℕ, linearOutput A B C D x₀ d k = 0 := fun k ↦ by
      rw [linearOutput_apply, hx_eq k]
      ext i
      change (C *ᵥ fun j ↦ f (z ^ k * u j)) i + (D *ᵥ fun j ↦ f (z ^ k * v j)) i = 0
      rw [mulVec_map_ofReal_apply hf_add hf_smul C (fun j ↦ z ^ k * u j) i,
        mulVec_map_ofReal_apply hf_add hf_smul D (fun j ↦ z ^ k * v j) i, ← hf_add]
      have hstep : ((C.map Complex.ofRealHom) *ᵥ fun j ↦ z ^ k * u j) i +
          ((D.map Complex.ofRealHom) *ᵥ fun j ↦ z ^ k * v j) i =
          z ^ k * (((C.map Complex.ofRealHom) *ᵥ u + (D.map Complex.ofRealHom) *ᵥ v) i) := by
        simp only [Pi.add_apply, mulVec, dotProduct]
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hstep, hbot, Pi.zero_apply, mul_zero]
      exact (by simpa using hf_smul 0 0 : f 0 = 0)
    exact (hzero x₀ d hy_zero).congr fun k ↦ hx_eq k
  have hre := hpart Complex.re Complex.add_re (fun r c ↦ by simp)
  have him := hpart Complex.im Complex.add_im (fun r c ↦ by simp)
  ext i
  have hre_i := tendsto_pi_nhds.mp hre i
  have him_i := tendsto_pi_nhds.mp him i
  have hnorm_i : Tendsto (fun k : ℕ ↦ ‖z ^ k * u i‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k : ℕ ↦
        (z ^ k * u i).re ^ 2 + (z ^ k * u i).im ^ 2) atTop (𝓝 0) := by
      simpa using (hre_i.pow 2).add (him_i.pow 2)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun k ↦ ?_
    change √((z ^ k * u i).re ^ 2 + (z ^ k * u i).im ^ 2) = ‖z ^ k * u i‖
    rw [sq, sq, ← Complex.normSq_apply, ← Complex.norm_def]
  have hge_u : ∀ k : ℕ, ‖u i‖ ≤ ‖z ^ k * u i‖ := fun k ↦ by
    rw [norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hz)
  have hle0 : ‖u i‖ ≤ 0 := ge_of_tendsto' hnorm_i hge_u
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

end Necessity

end Matrix
