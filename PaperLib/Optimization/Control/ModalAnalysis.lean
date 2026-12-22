module

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Modal Decomposition, Participation Factors, and PBH Observability

This module develops finite-dimensional modal analysis, state-mode participation factors, and the
Popov–Belevitch–Hautus (PBH) observability criterion for linear time-invariant systems
$\dot{x}(t) = A x(t)$, $y(t) = C x(t)$ under standard Lean axioms:

1. **Modal decomposition and continuous-time decoupling**: biorthogonal right/left modal matrices
   `Matrix.ModalDecomposition`, construction from a nonsingular right modal matrix
   `Matrix.ModalDecomposition.ofRightModal`, eigenvector unit-rescaling
   `Matrix.ModalDecomposition.rescale`, modal coordinate transforms `Matrix.modalCoord` and
   `Matrix.stateOfModal`, and continuous-time complex exponential modal decoupling
   `Matrix.hasDerivAt_modalCoord`, `Matrix.modalCoord_eq_exp`, and `Matrix.state_eq_sum_modal_exp`.
2. **Participation matrix and participation factors**: the entrywise Hadamard participation matrix
   `Matrix.participationMatrix` and participation factors `Matrix.participationFactor`, column-sum
   and row-sum conservation (`Matrix.sum_participationFactor_col`,
   `Matrix.sum_participationFactor_row`), eigenvector rescaling invariance
   `Matrix.participationFactor_rescale`, zero-entry vanishing, and complement redistribution
   (`Matrix.sum_compl_participationFactor_col`,
   `Matrix.exists_ne_zero_participationFactor_of_subset_zero`).
3. **Modal observability and PBH observability criterion**: the modal observability matrix
   `Matrix.modalObservabilityMatrix`, the PBH observability matrix `Matrix.pbhObsMatrix`, kernel
   characterization `Matrix.pbhObsMatrix_mulVec_eq_zero_iff`, rank-drop equivalence
   `Matrix.exists_eigenvector_unobservable_iff_rank_lt`, and inclusion of unobservable eigenvectors
   in `Matrix.unobservableSubmodule` (`Matrix.pow_mulVec_eq_zero_of_mulVec_eq_smul`,
   `Matrix.mem_unobservableSubmodule_of_mulVec_eq_smul`).
4. **Concrete `Fin 2` and `Fin 3` benchmarks**: a real $2 \times 2$ rotation matrix lacking real
   eigenvectors whose complexification has conjugate modes $\pm i$ and participation factors $1/2$,
   together with a $3 \times 3$ PBH observability rank-separation benchmark.

## Main declarations

- `Matrix.ModalDecomposition`, `Matrix.ModalDecomposition.ofRightModal`,
  `Matrix.ModalDecomposition.rescale`.
- `Matrix.modalCoord`, `Matrix.stateOfModal`, `Matrix.stateOfModal_modalCoord`,
  `Matrix.modalCoord_stateOfModal`, `Matrix.hasDerivAt_modalCoord`, `Matrix.modalCoord_eq_exp`,
  `Matrix.state_eq_sum_modal_exp`.
- `Matrix.participationMatrix`, `Matrix.participationFactor`, `Matrix.sum_participationFactor_col`,
  `Matrix.sum_participationFactor_row`, `Matrix.participationFactor_rescale`,
  `Matrix.sum_compl_participationFactor_col`,
  `Matrix.exists_ne_zero_participationFactor_of_subset_zero`.
- `Matrix.modalObservabilityMatrix`, `Matrix.pbhObsMatrix`,
  `Matrix.pbhObsMatrix_mulVec_eq_zero_iff`, `Matrix.exists_eigenvector_unobservable_iff_rank_lt`,
  `Matrix.pow_mulVec_eq_zero_of_mulVec_eq_smul`,
  `Matrix.mem_unobservableSubmodule_of_mulVec_eq_smul`.

## References

* Rajasekhar Anguluri, Abdullah Al Maruf, *Mode Participation and Inter-Area-Observability
  Blocking Controllers for Power Networks*, arXiv:2504.04023 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Modal decomposition and continuous-time decoupling -/

/-- A biorthogonal modal decomposition $(V, W, \lambda)$ of a square matrix $A \in M_n(\mathbb{K})$,
consisting of right modal matrix $V$ (`rightModal`), left modal matrix $W$ (`leftModal`), and mode
family $\lambda : n \to \mathbb{K}$ (`modes`) satisfying $A V = V \mathrm{diag}(\lambda)$,
$W^{\mathsf{T}} A = \mathrm{diag}(\lambda) W^{\mathsf{T}}$, and $W^{\mathsf{T}} V = I_n$. -/
@[ext]
structure ModalDecomposition {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    (A : Matrix n n 𝕜) where
  /-- Right modal matrix $V$ whose columns are right eigenvectors of $A$. -/
  rightModal : Matrix n n 𝕜
  /-- Left modal matrix $W$ whose columns are left eigenvectors of $A$. -/
  leftModal : Matrix n n 𝕜
  /-- Family of eigenvalues (modes) $\lambda : n \to \mathbb{K}$. -/
  modes : n → 𝕜
  /-- Right eigenvector matrix relation $A V = V \mathrm{diag}(\lambda)$. -/
  mul_rightModal : A * rightModal = rightModal * diagonal modes
  /-- Left eigenvector matrix relation $W^{\mathsf{T}} A = \mathrm{diag}(\lambda) W^{\mathsf{T}}$.
-/
  leftModal_mul : leftModalᵀ * A = diagonal modes * leftModalᵀ
  /-- Biorthogonality relation $W^{\mathsf{T}} V = I_n$. -/
  leftModal_mul_rightModal : leftModalᵀ * rightModal = 1

namespace ModalDecomposition

section Basic
variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜] {A : Matrix n n 𝕜}

/-- Right-inverse biorthogonality identity $V W^{\mathsf{T}} = I_n$ deduced from
$W^{\mathsf{T}} V = I_n$. -/
theorem rightModal_mul_leftModal (M : ModalDecomposition A) :
    M.rightModal * M.leftModalᵀ = 1 :=
  mul_eq_one_comm.mp M.leftModal_mul_rightModal

/-- The right modal matrix $V$ has unit determinant. -/
theorem isUnit_det_rightModal (M : ModalDecomposition A) : IsUnit M.rightModal.det := by
  have h := congrArg Matrix.det M.leftModal_mul_rightModal
  rw [det_mul, det_one] at h
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h)

/-- The left modal matrix $W$ has unit determinant. -/
theorem isUnit_det_leftModal (M : ModalDecomposition A) : IsUnit M.leftModal.det := by
  have h := congrArg Matrix.det M.leftModal_mul_rightModal
  rw [det_mul, det_transpose, det_one] at h
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)

/-- The transpose of the left modal matrix equals the inverse of the right modal matrix:
$W^{\mathsf{T}} = V^{-1}$. -/
theorem leftModal_transpose_eq_inv (M : ModalDecomposition A) :
    M.leftModalᵀ = M.rightModal⁻¹ :=
  (Matrix.inv_eq_left_inv M.leftModal_mul_rightModal).symm

/-- Similarity diagonalization identity $W^{\mathsf{T}} A V = \mathrm{diag}(\lambda)$. -/
theorem leftModal_mul_A_mul_rightModal (M : ModalDecomposition A) :
    M.leftModalᵀ * A * M.rightModal = diagonal M.modes := by
  rw [Matrix.mul_assoc, M.mul_rightModal, ← Matrix.mul_assoc, M.leftModal_mul_rightModal,
    Matrix.one_mul]

/-- Each column $v_i$ of `M.rightModal` is a right eigenvector of $A$ with eigenvalue
`M.modes i`. -/
theorem mulVec_col_rightModal (M : ModalDecomposition A) (i : n) :
    A *ᵥ M.rightModal.col i = M.modes i • M.rightModal.col i := by
  ext j
  have h := congrFun (congrFun M.mul_rightModal j) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, diagonal_apply, mul_comm] using h

/-- Each row of `M.leftModalᵀ` is a left eigenvector of $A$ with eigenvalue `M.modes i`. -/
theorem vecMul_row_leftModal_transpose (M : ModalDecomposition A) (i : n) :
    (M.leftModalᵀ).row i ᵥ* A = M.modes i • (M.leftModalᵀ).row i := by
  ext j
  have h := congrFun (congrFun M.leftModal_mul i) j
  simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply, diagonal_apply] using h

/-- Every column of `M.rightModal` is nonzero by biorthogonality with `M.leftModal`. -/
theorem col_rightModal_ne_zero (M : ModalDecomposition A) (i : n) :
    M.rightModal.col i ≠ 0 := by
  intro hcol
  have h := congrFun (congrFun M.leftModal_mul_rightModal i) i
  have hzero : (M.leftModalᵀ * M.rightModal) i i = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : M.rightModal k i = 0 := congrFun hcol k
    simp [hk]
  rw [hzero, one_apply_eq] at h
  exact zero_ne_one h

/-- Construct a `Matrix.ModalDecomposition` from a nonsingular right modal matrix $V$ satisfying
$A V = V \mathrm{diag}(\lambda)$ by setting $W := (V^{-1})^{\mathsf{T}}$. -/
noncomputable def ofRightModal (V : Matrix n n 𝕜) (modes : n → 𝕜)
    (hAV : A * V = V * diagonal modes) (hV : IsUnit V.det) : ModalDecomposition A where
  rightModal := V
  leftModal := (V⁻¹)ᵀ
  modes := modes
  mul_rightModal := hAV
  leftModal_mul := by
    rw [transpose_transpose]
    calc
      V⁻¹ * A = V⁻¹ * (A * (V * V⁻¹)) := by rw [mul_nonsing_inv V hV, Matrix.mul_one]
      _ = V⁻¹ * ((A * V) * V⁻¹) := by rw [Matrix.mul_assoc]
      _ = V⁻¹ * ((V * diagonal modes) * V⁻¹) := by rw [hAV]
      _ = (V⁻¹ * V) * (diagonal modes * V⁻¹) := by simp only [Matrix.mul_assoc]
      _ = diagonal modes * V⁻¹ := by rw [nonsing_inv_mul V hV, Matrix.one_mul]
  leftModal_mul_rightModal := by
    rw [transpose_transpose, nonsing_inv_mul V hV]

@[simp]
lemma ofRightModal_rightModal (V : Matrix n n 𝕜) (modes : n → 𝕜)
    (hAV : A * V = V * diagonal modes) (hV : IsUnit V.det) :
    (ofRightModal V modes hAV hV).rightModal = V := by rfl

@[simp]
lemma ofRightModal_leftModal (V : Matrix n n 𝕜) (modes : n → 𝕜)
    (hAV : A * V = V * diagonal modes) (hV : IsUnit V.det) :
    (ofRightModal V modes hAV hV).leftModal = (V⁻¹)ᵀ := by rfl

@[simp]
lemma ofRightModal_modes (V : Matrix n n 𝕜) (modes : n → 𝕜)
    (hAV : A * V = V * diagonal modes) (hV : IsUnit V.det) :
    (ofRightModal V modes hAV hV).modes = modes := by rfl

/-- Rescale the right and left eigenvectors of a modal decomposition by a family of units
$\alpha : n \to \mathbb{K}^{\times}$, sending $V \mapsto V \mathrm{diag}(\alpha)$ and
$W \mapsto W \mathrm{diag}(\alpha^{-1})$. -/
def rescale (M : ModalDecomposition A) (α : n → 𝕜ˣ) : ModalDecomposition A where
  rightModal := M.rightModal * diagonal (fun i ↦ (α i : 𝕜))
  leftModal := M.leftModal * diagonal (fun i ↦ ((α i)⁻¹ : 𝕜))
  modes := M.modes
  mul_rightModal := by
    rw [← Matrix.mul_assoc, M.mul_rightModal, Matrix.mul_assoc, Matrix.mul_assoc,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    ext i
    exact mul_comm (M.modes i) (α i : 𝕜)
  leftModal_mul := by
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, M.leftModal_mul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 2
    ext i
    exact mul_comm ((α i : 𝕜)⁻¹) (M.modes i)
  leftModal_mul_rightModal := by
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc M.leftModalᵀ M.rightModal, M.leftModal_mul_rightModal, Matrix.one_mul,
      diagonal_mul_diagonal]
    have hdiag : (fun i ↦ ((α i : 𝕜)⁻¹) * (α i : 𝕜)) = fun _ ↦ (1 : 𝕜) := by
      ext i
      exact inv_mul_cancel₀ (Units.ne_zero (α i))
    rw [hdiag, diagonal_one]

@[simp]
lemma rescale_rightModal (M : ModalDecomposition A) (α : n → 𝕜ˣ) :
    (M.rescale α).rightModal = M.rightModal * diagonal (fun i ↦ (α i : 𝕜)) := by rfl

@[simp]
lemma rescale_leftModal (M : ModalDecomposition A) (α : n → 𝕜ˣ) :
    (M.rescale α).leftModal = M.leftModal * diagonal (fun i ↦ ((α i)⁻¹ : 𝕜)) := by rfl

@[simp]
lemma rescale_modes (M : ModalDecomposition A) (α : n → 𝕜ˣ) :
    (M.rescale α).modes = M.modes := by rfl

end Basic

end ModalDecomposition

section ModalCoordinates
variable {R n : Type*} [Semiring R] [Fintype n]

/-- Modal coordinate transform $z = W^{\mathsf{T}} x$ mapping a state vector $x \in R^n$ to modal
coordinates relative to a left modal matrix $W \in M_n(R)$. -/
def modalCoord (W : Matrix n n R) (x : n → R) : n → R :=
  Wᵀ *ᵥ x

/-- Defining matrix-vector product formula for `Matrix.modalCoord`. -/
theorem modalCoord_def (W : Matrix n n R) (x : n → R) :
    modalCoord W x = Wᵀ *ᵥ x := by rfl

/-- Coordinatewise formula for `Matrix.modalCoord`:
$(W^{\mathsf{T}} x)_i = \sum_{k \in n} W_{ki} x_k$. -/
@[simp, grind =]
lemma modalCoord_apply (W : Matrix n n R) (x : n → R) (i : n) :
    modalCoord W x i = ∑ k : n, W k i * x k := by rfl

/-- Modal state reconstruction $x = V z$ mapping modal coordinates $z \in R^n$ back to state space
relative to a right modal matrix $V \in M_n(R)$. -/
def stateOfModal (V : Matrix n n R) (z : n → R) : n → R :=
  V *ᵥ z

/-- Defining matrix-vector product formula for `Matrix.stateOfModal`. -/
theorem stateOfModal_def (V : Matrix n n R) (z : n → R) :
    stateOfModal V z = V *ᵥ z := by rfl

/-- Coordinatewise formula for `Matrix.stateOfModal`: $(V z)_k = \sum_{i \in n} V_{ki} z_i$. -/
@[simp, grind =]
lemma stateOfModal_apply (V : Matrix n n R) (z : n → R) (k : n) :
    stateOfModal V z k = ∑ i : n, V k i * z i := by rfl

end ModalCoordinates

section ModalCoordinateInverses

/-- Modal reconstruction inverts the modal coordinate transform: $V (W^{\mathsf{T}} x) = x$
whenever $W^{\mathsf{T}} V = I_n$. -/
theorem stateOfModal_modalCoord {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {V W : Matrix n n R} (hWV : Wᵀ * V = 1) (x : n → R) :
    stateOfModal V (modalCoord W x) = x := by
  rw [stateOfModal_def, modalCoord_def, mulVec_mulVec, mul_eq_one_comm.mp hWV, one_mulVec]

/-- The modal coordinate transform inverts modal reconstruction: $W^{\mathsf{T}} (V z) = z$
whenever $W^{\mathsf{T}} V = I_n$. -/
theorem modalCoord_stateOfModal {R n : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    {V W : Matrix n n R} (hWV : Wᵀ * V = 1) (z : n → R) :
    modalCoord W (stateOfModal V z) = z := by
  rw [modalCoord_def, stateOfModal_def, mulVec_mulVec, hWV, one_mulVec]

end ModalCoordinateInverses

section ContinuousDecoupling
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Continuous-time modal ODE decoupling over $\mathbb{C}$: if $\dot{x}(t) = A x(t)$ for all
$t \in \mathbb{R}$ and $W^{\mathsf{T}} A = \mathrm{diag}(\lambda) W^{\mathsf{T}}$, then the
modal coordinates $z(t) = W^{\mathsf{T}} x(t)$ satisfy $\dot{z}_i(t) = \lambda_i z_i(t)$ for all
$t \in \mathbb{R}$ and $i \in n$. -/
theorem hasDerivAt_modalCoord {A W : Matrix n n ℂ} {modes : n → ℂ}
    (hWA : Wᵀ * A = diagonal modes * Wᵀ) {x : ℝ → n → ℂ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t) (t : ℝ) (i : n) :
    HasDerivAt (fun s ↦ modalCoord W (x s) i) (modes i * modalCoord W (x t) i) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : n, W j i * x s j)
      (∑ j : n, W j i * (A *ᵥ x t) j) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hx t j).const_mul (W j i)
  have hval : (∑ j : n, W j i * (A *ᵥ x t) j) = modes i * modalCoord W (x t) i := by
    calc
      (∑ j : n, W j i * (A *ᵥ x t) j) = (Wᵀ *ᵥ (A *ᵥ x t)) i := by
        simp [Matrix.mulVec, dotProduct]
      _ = ((Wᵀ * A) *ᵥ x t) i := by rw [mulVec_mulVec]
      _ = ((diagonal modes * Wᵀ) *ᵥ x t) i := by rw [hWA]
      _ = (diagonal modes *ᵥ (Wᵀ *ᵥ x t)) i := by rw [← mulVec_mulVec]
      _ = modes i * modalCoord W (x t) i := by
        simp [Matrix.mulVec, dotProduct, diagonal_apply]
  simpa only [modalCoord_apply, hval] using hsum

/-- Closed-form exponential evolution of each modal coordinate:
$(W^{\mathsf{T}} x(t))_i = e^{\lambda_i t} (W^{\mathsf{T}} x(0))_i$. -/
theorem modalCoord_eq_exp {A W : Matrix n n ℂ} {modes : n → ℂ}
    (hWA : Wᵀ * A = diagonal modes * Wᵀ) {x : ℝ → n → ℂ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t) (t : ℝ) (i : n) :
    modalCoord W (x t) i = Complex.exp (modes i * t) * modalCoord W (x 0) i := by
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-modes i * (s : ℂ)) * modalCoord W (x s) i
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun r : ℝ ↦ -modes i * (r : ℂ)) (-modes i) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.const_mul (-modes i)
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-modes i * (r : ℂ)))
        (Complex.exp (-modes i * (s : ℂ)) * (-modes i)) s := hlin.cexp
    have hmul := hexp.mul (hasDerivAt_modalCoord hWA hx s i)
    have hzero : Complex.exp (-modes i * (s : ℂ)) * (-modes i) * modalCoord W (x s) i +
        Complex.exp (-modes i * (s : ℂ)) * (modes i * modalCoord W (x s) i) = 0 := by ring
    rwa [hzero] at hmul
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hg0 : g 0 = modalCoord W (x 0) i := by simp [g]
  rw [hg0] at hconst
  calc
    modalCoord W (x t) i =
        (Complex.exp (modes i * (t : ℂ)) * Complex.exp (-modes i * (t : ℂ))) *
          modalCoord W (x t) i := by
      rw [← Complex.exp_add, show modes i * (t : ℂ) + -modes i * (t : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul]
    _ = Complex.exp (modes i * (t : ℂ)) * g t := by simp [g, mul_assoc]
    _ = Complex.exp (modes i * t) * modalCoord W (x 0) i := by rw [hconst]

/-- Closed-form modal superposition formula for the homogeneous state trajectory:
$x_k(t) = \sum_{i \in n} e^{\lambda_i t} (W^{\mathsf{T}} x(0))_i V_{ki}$. -/
theorem state_eq_sum_modal_exp {A V W : Matrix n n ℂ} {modes : n → ℂ}
    (hWA : Wᵀ * A = diagonal modes * Wᵀ) (hWV : Wᵀ * V = 1) {x : ℝ → n → ℂ}
    (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t) (t : ℝ) (k : n) :
    x t k = ∑ i : n, Complex.exp (modes i * t) * modalCoord W (x 0) i * V k i := by
  have hx_rec : x t k = stateOfModal V (modalCoord W (x t)) k := by
    rw [stateOfModal_modalCoord hWV]
  rw [hx_rec, stateOfModal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [modalCoord_eq_exp hWA hx t i]
  ring

/-- Modal coordinate derivative along a `Matrix.ModalDecomposition` over $\mathbb{C}$. -/
theorem ModalDecomposition.hasDerivAt_modalCoord {A : Matrix n n ℂ} (M : ModalDecomposition A)
    {x : ℝ → n → ℂ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t)
    (t : ℝ) (i : n) :
    HasDerivAt (fun s ↦ modalCoord M.leftModal (x s) i)
      (M.modes i * modalCoord M.leftModal (x t) i) t :=
  Matrix.hasDerivAt_modalCoord M.leftModal_mul hx t i

/-- Closed-form modal coordinate solution along a `Matrix.ModalDecomposition` over $\mathbb{C}$. -/
theorem ModalDecomposition.modalCoord_eq_exp {A : Matrix n n ℂ} (M : ModalDecomposition A)
    {x : ℝ → n → ℂ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t)
    (t : ℝ) (i : n) :
    modalCoord M.leftModal (x t) i =
      Complex.exp (M.modes i * t) * modalCoord M.leftModal (x 0) i :=
  Matrix.modalCoord_eq_exp M.leftModal_mul hx t i

/-- Closed-form modal superposition solution along a `Matrix.ModalDecomposition` over $\mathbb{C}$.
-/
theorem ModalDecomposition.state_eq_sum_modal_exp {A : Matrix n n ℂ} (M : ModalDecomposition A)
    {x : ℝ → n → ℂ} (hx : ∀ t i, HasDerivAt (fun s ↦ x s i) ((A *ᵥ x t) i) t)
    (t : ℝ) (k : n) :
    x t k =
      ∑ i : n, Complex.exp (M.modes i * t) * modalCoord M.leftModal (x 0) i * M.rightModal k i :=
  Matrix.state_eq_sum_modal_exp M.leftModal_mul M.leftModal_mul_rightModal hx t k

end ContinuousDecoupling

/-! ### 2. Participation matrix and participation factors -/

section Participation
variable {R n : Type*}

/-- The participation matrix $P(V, W) := V \circ W \in M_n(R)$ formed as the entrywise Hadamard
product of right modal matrix $V$ and left modal matrix $W$ (whose columns are biorthogonal left
eigenvectors satisfying $W^{\mathsf{T}} V = I_n$). -/
def participationMatrix [Mul R] (V W : Matrix n n R) : Matrix n n R :=
  V ⊙ W

/-- Defining Hadamard product expression for `Matrix.participationMatrix`. -/
theorem participationMatrix_def [Mul R] (V W : Matrix n n R) :
    participationMatrix V W = V ⊙ W := by rfl

/-- The participation factor $p_{ki}(V, W) := V_{ki} W_{ki}$ measuring the joint participation of
state $k \in n$ and mode $i \in n$. -/
def participationFactor [Mul R] (V W : Matrix n n R) (k i : n) : R :=
  V k i * W k i

/-- Defining entrywise product formula for `Matrix.participationFactor`. -/
theorem participationFactor_def [Mul R] (V W : Matrix n n R) (k i : n) :
    participationFactor V W k i = V k i * W k i := by rfl

/-- Entrywise evaluation of `Matrix.participationMatrix` in terms of `Matrix.participationFactor`.
-/
@[simp, grind =]
lemma participationMatrix_apply [Mul R] (V W : Matrix n n R) (k i : n) :
    participationMatrix V W k i = participationFactor V W k i := by rfl

/-- Column-sum conservation of participation factors: for every mode $i \in n$,
$\sum_{k \in n} p_{ki}(V, W) = 1$ whenever $W^{\mathsf{T}} V = I_n$. -/
theorem sum_participationFactor_col [CommSemiring R] [Fintype n] [DecidableEq n]
    {V W : Matrix n n R} (hWV : Wᵀ * V = 1) (i : n) :
    ∑ k : n, participationFactor V W k i = 1 := by
  have h := congrFun (congrFun hWV i) i
  simpa [Matrix.mul_apply, participationFactor, mul_comm] using h

/-- Row-sum conservation of participation factors: for every state $k \in n$,
$\sum_{i \in n} p_{ki}(V, W) = 1$ whenever $W^{\mathsf{T}} V = I_n$. -/
theorem sum_participationFactor_row [CommRing R] [Fintype n] [DecidableEq n]
    {V W : Matrix n n R} (hWV : Wᵀ * V = 1) (k : n) :
    ∑ i : n, participationFactor V W k i = 1 := by
  have hVW : V * Wᵀ = 1 := mul_eq_one_comm.mp hWV
  have h := congrFun (congrFun hVW k) k
  simpa [Matrix.mul_apply, participationFactor] using h

/-- Rescaling invariance of participation factors under unit column scaling
$V \mapsto V \mathrm{diag}(\alpha)$ and $W \mapsto W \mathrm{diag}(\alpha^{-1})$. -/
theorem participationFactor_rescale {𝕜 : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]
    (V W : Matrix n n 𝕜) (α : n → 𝕜ˣ) (k i : n) :
    participationFactor (V * diagonal (fun j ↦ (α j : 𝕜)))
      (W * diagonal (fun j ↦ ((α j)⁻¹ : 𝕜))) k i = participationFactor V W k i := by
  simp only [participationFactor, mul_diagonal]
  rw [mul_assoc, ← mul_assoc (α i : 𝕜), mul_comm (α i : 𝕜) (W k i), mul_assoc (W k i),
    mul_inv_cancel₀ (Units.ne_zero (α i)), mul_one]

/-- Rescaling invariance of the participation matrix under unit column scaling:
$P(V \mathrm{diag}(\alpha), W \mathrm{diag}(\alpha^{-1})) = P(V, W)$. -/
theorem participationMatrix_rescale {𝕜 : Type*} [Field 𝕜] [Fintype n] [DecidableEq n]
    (V W : Matrix n n 𝕜) (α : n → 𝕜ˣ) :
    participationMatrix (V * diagonal (fun j ↦ (α j : 𝕜)))
      (W * diagonal (fun j ↦ ((α j)⁻¹ : 𝕜))) = participationMatrix V W := by
  ext k i
  exact participationFactor_rescale V W α k i

/-- Zero-entry vanishing: if the $k$-th entry of the $i$-th right eigenvector vanishes
($V_{ki} = 0$), then the participation factor $p_{ki}(V, W) = 0$. -/
theorem participationFactor_eq_zero_of_right_eq_zero [MulZeroClass R] {V W : Matrix n n R}
    {k i : n} (hV : V k i = 0) :
    participationFactor V W k i = 0 := by
  simp [participationFactor, hV]

/-- Zero-entry vanishing for the left modal factor: if $W_{ki} = 0$, then $p_{ki}(V, W) = 0$. -/
theorem participationFactor_eq_zero_of_left_eq_zero [MulZeroClass R] {V W : Matrix n n R}
    {k i : n} (hW : W k i = 0) :
    participationFactor V W k i = 0 := by
  simp [participationFactor, hW]

/-- Complement redistribution of participation factors: if all states $k \in S$ have zero
participation in mode $i$, then the participation factors over the complement $n \setminus S$ sum
to $1$. -/
theorem sum_compl_participationFactor_col [CommRing R] [Fintype n] [DecidableEq n]
    {V W : Matrix n n R} (hWV : Wᵀ * V = 1) (i : n) (S : Finset n)
    (hS : ∀ k ∈ S, participationFactor V W k i = 0) :
    ∑ k ∈ Finset.univ \ S, participationFactor V W k i = 1 := by
  have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun k ↦ participationFactor V W k i)
  have hzero : ∑ k ∈ S, participationFactor V W k i = 0 := Finset.sum_eq_zero hS
  rw [hzero, add_zero, sum_participationFactor_col hWV i] at hsplit
  exact hsplit

/-- Nonvanishing participation witness in the complement: whenever $S \neq n$ and every $k \in S$
has $p_{ki}(V, W) = 0$, at least one state $k \notin S$ satisfies $p_{ki}(V, W) \neq 0$. -/
theorem exists_ne_zero_participationFactor_of_subset_zero [CommRing R] [Nontrivial R] [Fintype n]
    [DecidableEq n] {V W : Matrix n n R} (hWV : Wᵀ * V = 1) (i : n) (S : Finset n)
    (hS : ∀ k ∈ S, participationFactor V W k i = 0) (hSne : S ≠ Finset.univ) :
    ∃ k ∉ S, participationFactor V W k i ≠ 0 := by
  obtain ⟨k₀, hk₀⟩ := Finset.sdiff_nonempty.mpr (fun h ↦ hSne (Finset.univ_subset_iff.mp h))
  by_contra hnone
  push Not at hnone
  have hsum : ∑ k ∈ Finset.univ \ S, participationFactor V W k i = 0 :=
    Finset.sum_eq_zero fun k hk ↦ hnone k (Finset.mem_sdiff.mp hk).2
  rw [sum_compl_participationFactor_col hWV i S hS] at hsum
  exact one_ne_zero hsum

end Participation

/-! ### 3. Modal observability and Popov–Belevitch–Hautus (PBH) observability criterion -/

section PBHObservability

/-- The modal observability matrix $O(C, V) := C V \in M_{p \times n}(R)$ pairing output matrix
$C \in M_{p \times n}(R)$ with right modal matrix $V \in M_n(R)$. -/
def modalObservabilityMatrix {R n p : Type*} [Semiring R] [Fintype n]
    (C : Matrix p n R) (V : Matrix n n R) : Matrix p n R :=
  C * V

/-- Defining matrix product formula for `Matrix.modalObservabilityMatrix`. -/
theorem modalObservabilityMatrix_def {R n p : Type*} [Semiring R] [Fintype n]
    (C : Matrix p n R) (V : Matrix n n R) :
    modalObservabilityMatrix C V = C * V := by rfl

/-- Entrywise evaluation of `Matrix.modalObservabilityMatrix`:
$(C V)_{ji} = \sum_{k \in n} C_{jk} V_{ki}$. -/
@[simp, grind =]
lemma modalObservabilityMatrix_apply {R n p : Type*} [Semiring R] [Fintype n]
    (C : Matrix p n R) (V : Matrix n n R) (j : p) (i : n) :
    modalObservabilityMatrix C V j i = ∑ k : n, C j k * V k i := by rfl

/-- The $i$-th column of `Matrix.modalObservabilityMatrix C V` equals $C v_i$, where $v_i$ is the
$i$-th column of $V$. -/
theorem modalObservabilityMatrix_col {R n p : Type*} [Semiring R] [Fintype n]
    (C : Matrix p n R) (V : Matrix n n R) (i : n) :
    (modalObservabilityMatrix C V).col i = C *ᵥ V.col i := by
  ext j
  simp [Matrix.mulVec, dotProduct]

/-- The Popov–Belevitch–Hautus (PBH) observability matrix
$\mathcal{O}_{\mathrm{PBH}}(A, C, s) = \begin{bmatrix} A - s I_n \\ C \end{bmatrix} \in
M_{(n \oplus p) \times n}(R)$. -/
def pbhObsMatrix {R n p : Type*} [Ring R] [DecidableEq n]
    (A : Matrix n n R) (C : Matrix p n R) (s : R) : Matrix (n ⊕ p) n R :=
  Matrix.fromRows (A - s • 1) C

/-- Defining block-row expression for `Matrix.pbhObsMatrix`. -/
theorem pbhObsMatrix_def {R n p : Type*} [Ring R] [DecidableEq n]
    (A : Matrix n n R) (C : Matrix p n R) (s : R) :
    pbhObsMatrix A C s = Matrix.fromRows (A - s • 1) C := by rfl

/-- Top-block entry evaluation of `Matrix.pbhObsMatrix`. -/
@[simp, grind =]
lemma pbhObsMatrix_apply_inl {R n p : Type*} [Ring R] [DecidableEq n]
    (A : Matrix n n R) (C : Matrix p n R) (s : R) (i j : n) :
    pbhObsMatrix A C s (Sum.inl i) j = (A - s • 1) i j := by rfl

/-- Bottom-block entry evaluation of `Matrix.pbhObsMatrix`. -/
@[simp, grind =]
lemma pbhObsMatrix_apply_inr {R n p : Type*} [Ring R] [DecidableEq n]
    (A : Matrix n n R) (C : Matrix p n R) (s : R) (i : p) (j : n) :
    pbhObsMatrix A C s (Sum.inr i) j = C i j := by rfl

/-- Kernel characterization of the PBH observability matrix:
$\mathcal{O}_{\mathrm{PBH}}(A, C, s) v = 0$ if and only if $A v = s v$ and $C v = 0$. -/
theorem pbhObsMatrix_mulVec_eq_zero_iff {R n p : Type*} [Ring R] [Fintype n] [DecidableEq n]
    {A : Matrix n n R} {C : Matrix p n R} {s : R} {v : n → R} :
    (pbhObsMatrix A C s) *ᵥ v = 0 ↔ A *ᵥ v = s • v ∧ C *ᵥ v = 0 := by
  rw [funext_iff, Sum.forall]
  have htop : (∀ i : n, ((pbhObsMatrix A C s) *ᵥ v) (Sum.inl i) = 0) ↔ A *ᵥ v = s • v := by
    change (∀ i : n, ((A - s • 1) *ᵥ v) i = (0 : n → R) i) ↔ A *ᵥ v = s • v
    rw [← funext_iff, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  have hbot : (∀ j : p, ((pbhObsMatrix A C s) *ᵥ v) (Sum.inr j) = 0) ↔ C *ᵥ v = 0 :=
    funext_iff.symm
  exact and_congr htop hbot

/-- Popov–Belevitch–Hautus (PBH) rank criterion: over a field $\mathbb{K}$, there exists a
nonzero eigenvector $v \in \mathbb{K}^n \setminus \{0\}$ satisfying $A v = s v$ and $C v = 0$ if
and only if $\mathrm{rank}(\mathcal{O}_{\mathrm{PBH}}(A, C, s)) < |n|$. -/
theorem exists_eigenvector_unobservable_iff_rank_lt {𝕜 n p : Type*} [Field 𝕜] [Fintype n]
    [DecidableEq n] {A : Matrix n n 𝕜} {C : Matrix p n 𝕜} {s : 𝕜} :
    (∃ v : n → 𝕜, v ≠ 0 ∧ A *ᵥ v = s • v ∧ C *ᵥ v = 0) ↔
      (pbhObsMatrix A C s).rank < Fintype.card n := by
  have hle : (pbhObsMatrix A C s).rank ≤ Fintype.card n :=
    (pbhObsMatrix A C s).rank_le_card_width
  have hinj : (pbhObsMatrix A C s).rank = Fintype.card n ↔
      ∀ v : n → 𝕜, (pbhObsMatrix A C s) *ᵥ v = 0 → v = 0 := by
    rw [(pbhObsMatrix A C s).rank_eq_card_iff_mulVec_injective]
    exact injective_iff_map_eq_zero (pbhObsMatrix A C s).mulVecLin
  rw [Nat.lt_iff_le_and_ne, and_iff_right hle, ne_eq, hinj]
  push Not
  refine exists_congr fun v ↦ ?_
  rw [and_comm, pbhObsMatrix_mulVec_eq_zero_iff]

/-- Any vector $v$ satisfying $A v = s v$ and $C v = 0$ satisfies $(C A^k) v = 0$ for all
$k \in \mathbb{N}$. -/
theorem pow_mulVec_eq_zero_of_mulVec_eq_smul {R n p : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {A : Matrix n n R} {C : Matrix p n R} {s : R} {v : n → R}
    (hAv : A *ᵥ v = s • v) (hCv : C *ᵥ v = 0) (k : ℕ) :
    (C * A ^ k) *ᵥ v = 0 := by
  have hpow : ∀ m : ℕ, A ^ m *ᵥ v = (s ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hAv, smul_smul, mul_comm, pow_succ']
  rw [← mulVec_mulVec, hpow k, mulVec_smul, hCv, smul_zero]

/-- Any eigenvector $v$ satisfying $A v = s v$ and $C v = 0$ belongs to the Kalman unobservable
submodule `Matrix.unobservableSubmodule A C`. -/
theorem mem_unobservableSubmodule_of_mulVec_eq_smul {R n p : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] {A : Matrix n n R} {C : Matrix p n R} {s : R} {v : n → R}
    (hAv : A *ᵥ v = s • v) (hCv : C *ᵥ v = 0) :
    v ∈ unobservableSubmodule A C :=
  mem_unobservableSubmodule_iff.mpr (pow_mulVec_eq_zero_of_mulVec_eq_smul hAv hCv)

/-- Along a modal decomposition `M`, the $i$-th column of `M.rightModal` lies in the kernel of
`pbhObsMatrix A C (M.modes i)` if and only if the $i$-th column of `modalObservabilityMatrix C
M.rightModal` vanishes. -/
theorem pbhObsMatrix_mulVec_col_rightModal_eq_zero_iff {n p 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Field 𝕜] {A : Matrix n n 𝕜} (M : ModalDecomposition A) (C : Matrix p n 𝕜) (i : n) :
    pbhObsMatrix A C (M.modes i) *ᵥ M.rightModal.col i = 0 ↔
      (modalObservabilityMatrix C M.rightModal).col i = 0 := by
  rw [pbhObsMatrix_mulVec_eq_zero_iff, modalObservabilityMatrix_col,
    and_iff_right (M.mulVec_col_rightModal i)]

/-- If the $i$-th column of `modalObservabilityMatrix C M.rightModal` vanishes, then the PBH
observability matrix at `M.modes i` drops rank below $|n|$. -/
theorem rank_pbhObsMatrix_lt_of_col_modalObservabilityMatrix_eq_zero {n p 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [Field 𝕜] {A : Matrix n n 𝕜} (M : ModalDecomposition A) (C : Matrix p n 𝕜)
    {i : n} (hi : (modalObservabilityMatrix C M.rightModal).col i = 0) :
    (pbhObsMatrix A C (M.modes i)).rank < Fintype.card n := by
  refine exists_eigenvector_unobservable_iff_rank_lt.mp
    ⟨M.rightModal.col i, M.col_rightModal_ne_zero i, M.mulVec_col_rightModal i, ?_⟩
  rwa [← modalObservabilityMatrix_col]

/-- If the $i$-th column of `modalObservabilityMatrix C M.rightModal` vanishes, then the $i$-th
right eigenvector `M.rightModal.col i` belongs to `Matrix.unobservableSubmodule A C`. -/
theorem col_rightModal_mem_unobservableSubmodule {n p 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [Field 𝕜] {A : Matrix n n 𝕜} (M : ModalDecomposition A) (C : Matrix p n 𝕜) {i : n}
    (hi : (modalObservabilityMatrix C M.rightModal).col i = 0) :
    M.rightModal.col i ∈ unobservableSubmodule A C := by
  refine mem_unobservableSubmodule_of_mulVec_eq_smul (M.mulVec_col_rightModal i) ?_
  rwa [← modalObservabilityMatrix_col]

end PBHObservability

/-! ### 4. Concrete `Fin 2` and `Fin 3` benchmarks over `ℝ` and `ℂ` -/

section ConcreteBenchmarks

/-- Concrete $2 \times 2$ real rotation matrix $\begin{bmatrix} 0 & -1 \\ 1 & 0 \end{bmatrix}$:
it has no real eigenvectors over $\mathbb{R}$, while over $\mathbb{C}$ it admits a modal
decomposition with conjugate modes $\pm i$ and every participation factor equal to $1/2$. -/
theorem exists_real_rotation_complex_modalDecomposition_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (lam : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → A *ᵥ v = lam • v → False) ∧
      ∃ M : ModalDecomposition (A.map (algebraMap ℝ ℂ)),
        M.modes 0 = Complex.I ∧ M.modes 1 = -Complex.I ∧
          ∀ k i : Fin 2, participationFactor M.rightModal M.leftModal k i = (1 / 2 : ℂ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  have hno_real : ∀ (lam : ℝ) (v : Fin 2 → ℝ), v ≠ 0 → A *ᵥ v = lam • v → False := by
    intro lam v hv hAv
    have h0 : -v 1 = lam * v 0 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 0
    have h1 : v 0 = lam * v 1 := by
      simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hAv 1
    have hsq : (lam ^ 2 + 1) * v 1 = 0 := by
      calc
        (lam ^ 2 + 1) * v 1 = lam * (lam * v 1) + v 1 := by ring
        _ = lam * v 0 + v 1 := by rw [← h1]
        _ = -v 1 + v 1 := by rw [← h0]
        _ = 0 := neg_add_cancel (v 1)
    have hpos : lam ^ 2 + 1 ≠ 0 := by positivity
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hsq).resolve_left hpos
    have hv0 : v 0 = 0 := by rw [h1, hv1, mul_zero]
    apply hv
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  let Aℂ : Matrix (Fin 2) (Fin 2) ℂ := A.map (algebraMap ℝ ℂ)
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![-Complex.I, Complex.I]]
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![Complex.I / 2, -Complex.I / 2]]
  let modes : Fin 2 → ℂ := ![Complex.I, -Complex.I]
  have hAV : Aℂ * V = V * diagonal modes := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [Aℂ, A, V, modes, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two]
  have hWA : Wᵀ * Aℂ = diagonal modes * Wᵀ := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [Aℂ, A, W, modes, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two,
        Complex.ext_iff] <;> norm_num
  have hWV : Wᵀ * V = 1 := by
    ext j i
    fin_cases j <;> fin_cases i <;>
      simp [V, W, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  let M : ModalDecomposition Aℂ := ⟨V, W, modes, hAV, hWA, hWV⟩
  refine ⟨A, hno_real, M, rfl, rfl, fun k i ↦ ?_⟩
  fin_cases k <;> fin_cases i <;>
    simp [M, V, W, participationFactor, Complex.ext_iff]
  norm_num

/-- Concrete $3 \times 3$ PBH observability separation benchmark over $\mathbb{R}$: for
$A = \mathrm{diag}(0, 1, 2)$ and $C = [1 \;\; 1 \;\; 0]$, modes $0$ and $1$ have full PBH column
rank $3$ while mode $2$ drops PBH rank below $3$ and produces a nonzero vector in
`Matrix.unobservableSubmodule A C`. -/
theorem exists_pbh_rank_separation_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ),
      (pbhObsMatrix A C 0).rank = 3 ∧
      (pbhObsMatrix A C 1).rank = 3 ∧
      (pbhObsMatrix A C 2).rank < 3 ∧
      ¬ IsObservable A C := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 1, 2]
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![1, 1, 0]]
  have hrank0_card : (pbhObsMatrix A C 0).rank = Fintype.card (Fin 3) := by
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    refine (injective_iff_map_eq_zero (pbhObsMatrix A C 0).mulVecLin).mpr fun v hv ↦ ?_
    rw [mulVecLin_apply, pbhObsMatrix_mulVec_eq_zero_iff] at hv
    have hv1 : v 1 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three] using
        congrFun hv.1 1
    have hv2 : v 2 = 0 := by
      have h := congrFun hv.1 2
      simp [A, Matrix.mulVec, dotProduct, diagonal_apply] at h
      linarith
    have hv0 : v 0 = 0 := by
      simpa [C, hv1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv.2 0
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  have hrank0 : (pbhObsMatrix A C 0).rank = 3 := hrank0_card.trans (Fintype.card_fin 3)
  have hrank1_card : (pbhObsMatrix A C 1).rank = Fintype.card (Fin 3) := by
    rw [Matrix.rank_eq_card_iff_mulVec_injective]
    refine (injective_iff_map_eq_zero (pbhObsMatrix A C 1).mulVecLin).mpr fun v hv ↦ ?_
    rw [mulVecLin_apply, pbhObsMatrix_mulVec_eq_zero_iff] at hv
    have hv0 : v 0 = 0 := by
      simpa [A, Matrix.mulVec, dotProduct, diagonal_apply, Fin.sum_univ_three] using
        (congrFun hv.1 0).symm
    have hv2 : v 2 = 0 := by
      have h := congrFun hv.1 2
      simp [A, Matrix.mulVec, dotProduct, diagonal_apply] at h
      linarith
    have hv1 : v 1 = 0 := by
      simpa [C, hv0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv.2 0
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  have hrank1 : (pbhObsMatrix A C 1).rank = 3 := hrank1_card.trans (Fintype.card_fin 3)
  let v₂ : Fin 3 → ℝ := ![0, 0, 1]
  have hv₂_ne : v₂ ≠ 0 := by
    intro h0
    have h := congrFun h0 2
    simp [v₂] at h
  have hAv₂ : A *ᵥ v₂ = (2 : ℝ) • v₂ := by
    ext i
    fin_cases i <;>
      simp [A, v₂, Matrix.mulVec, dotProduct, diagonal_apply]
  have hCv₂ : C *ᵥ v₂ = 0 := by
    ext i
    fin_cases i
    simp [C, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hrank2 : (pbhObsMatrix A C 2).rank < 3 := by
    simpa using exists_eigenvector_unobservable_iff_rank_lt.mp ⟨v₂, hv₂_ne, hAv₂, hCv₂⟩
  have hnobs : ¬ IsObservable A C := by
    intro hobs
    have hmem : v₂ ∈ unobservableSubmodule A C :=
      mem_unobservableSubmodule_of_mulVec_eq_smul hAv₂ hCv₂
    rw [isObservable_iff.mp hobs, Submodule.mem_bot] at hmem
    exact hv₂_ne hmem
  exact ⟨A, C, hrank0, hrank1, hrank2, hnobs⟩

end ConcreteBenchmarks

end Matrix

end
