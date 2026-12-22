module

public import PaperLib.Optimization.Control.Controllability.Gramian

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Data.Matrix.DotProduct

/-!
# Minimum-Energy Gramian Steering and `Fin 2` Controllability Witnesses

This module develops finite-horizon minimum-energy steering via the controllability Gramian and
provides concrete controllable/uncontrollable and observable/unobservable witnesses on `Fin 2` over
$\mathbb{R}$:

1. **Control energy and Gramian steering law**: the $N$-step quadratic control energy functional
   `Matrix.controlEnergy`, its nonnegativity and zero characterization, and the Gramian steering
   control law `Matrix.gramianSteeringControl`.
2. **Minimum-energy optimality and uniqueness**: forced-response evaluation
   `Matrix.forcedResponseLinearMap_gramianSteeringControl`, multiplier existence on
   `Matrix.reachableSubmoduleUpTo`, exact steering
   `Matrix.controlTrajectory_gramianSteeringControl`, Pythagorean energy decomposition
   `Matrix.controlEnergy_eq_add_sub_gramianSteeringControl`, unique minimum-energy optimality, and
   explicit inverse-Gramian formulas under `Matrix.PosDef`.
3. **Concrete `Fin 2` witnesses**: the shift integrator `(Matrix.shiftMatrixFinTwo,
   Matrix.singleInputFinTwo)` and diagonal non-controllable/non-observable counterexamples
   witnessing non-vacuity of `Matrix.IsControllable` and `Matrix.IsObservable`.

## Main declarations

- `Matrix.controlEnergy`, `Matrix.gramianSteeringControl`,
  `Matrix.forcedResponseLinearMap_gramianSteeringControl`,
  `Matrix.controlTrajectory_gramianSteeringControl`,
  `Matrix.controlEnergy_eq_add_sub_gramianSteeringControl`,
  `Matrix.controlEnergy_gramianSteeringControl_le`,
  `Matrix.controlEnergy_eq_gramianSteeringControl_iff`.
- `Matrix.controlTrajectory_gramianSteeringControl_inv`,
  `Matrix.controlEnergy_gramianSteeringControl_inv`,
  `Matrix.le_controlEnergy_of_posDef_controllabilityGramian`,
  `Matrix.controlEnergy_eq_min_iff_of_posDef_controllabilityGramian`.
- `Matrix.shiftMatrixFinTwo`, `Matrix.singleInputFinTwo`,
  `Matrix.controllabilityGramian_shiftMatrixFinTwo_two`,
  `Matrix.isControllable_shiftMatrixFinTwo`, `Matrix.not_isControllable_one_singleInputFinTwo`,
  `Matrix.exists_isControllable_and_not_fin_two`, `Matrix.exists_isObservable_and_not_fin_two`.

## References

* Daizhan Cheng, Zhengping Ji, *From Dimension-Free Manifolds to Dimension-varying Control
  Systems*, arXiv:2206.04461 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Minimum-energy finite-horizon Gramian steering -/

section ControlEnergy
variable {m : Type*} [Fintype m]

/-- The $N$-step quadratic control energy functional
$\mathcal{E}_N(u) = \sum_{k=0}^{N-1} u(k) \cdot u(k)$ on $\mathbb{N} \to \mathbb{R}^m$. -/
def controlEnergy (N : ℕ) (u : ℕ → m → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, u k ⬝ᵥ u k

/-- Defining sum formula for `Matrix.controlEnergy`. -/
theorem controlEnergy_def (N : ℕ) (u : ℕ → m → ℝ) :
    controlEnergy N u = ∑ k ∈ Finset.range N, u k ⬝ᵥ u k := rfl

/-- At horizon $0$, the quadratic control energy $\mathcal{E}_0(u)$ vanishes. -/
@[simp, grind =]
lemma controlEnergy_zero (u : ℕ → m → ℝ) : controlEnergy 0 u = 0 := by
  simp [controlEnergy]

/-- The identically zero control sequence has zero $N$-step control energy. -/
@[simp]
lemma controlEnergy_zero_control (N : ℕ) : controlEnergy N (0 : ℕ → m → ℝ) = 0 := by
  simp [controlEnergy]

/-- One-step horizon extension formula for `Matrix.controlEnergy`. -/
theorem controlEnergy_succ (N : ℕ) (u : ℕ → m → ℝ) :
    controlEnergy (N + 1) u = controlEnergy N u + u N ⬝ᵥ u N :=
  Finset.sum_range_succ _ N

/-- Locality of `Matrix.controlEnergy`: $\mathcal{E}_N(u)$ depends only on $u(k)$ for $k < N$. -/
theorem controlEnergy_congr {N : ℕ} {u v : ℕ → m → ℝ} (huv : ∀ k < N, u k = v k) :
    controlEnergy N u = controlEnergy N v :=
  Finset.sum_congr rfl fun k hk ↦ by rw [huv k (Finset.mem_range.mp hk)]

/-- Nonnegativity of the $N$-step control energy functional. -/
theorem controlEnergy_nonneg (N : ℕ) (u : ℕ → m → ℝ) : 0 ≤ controlEnergy N u :=
  Finset.sum_nonneg fun k _ ↦ dotProduct_self_nonneg (u k)

/-- The $N$-step control energy vanishes if and only if $u(k) = 0$ for all $k < N$. -/
theorem controlEnergy_eq_zero_iff {N : ℕ} {u : ℕ → m → ℝ} :
    controlEnergy N u = 0 ↔ ∀ k < N, u k = 0 := by
  rw [controlEnergy_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ dotProduct_self_nonneg (u k)]
  exact forall_congr' fun k ↦ by rw [Finset.mem_range, dotProduct_self_eq_zero]

end ControlEnergy

section GramianSteeringControlDef
variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Gramian minimum-energy steering control sequence $u^\star(k) = B^\top (A^\top)^{N - 1 - k} \eta$
for $k < N$ and $0$ for $k \ge N$. -/
def gramianSteeringControl (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (η : n → ℝ)
    (k : ℕ) : m → ℝ :=
  if k < N then Bᵀ *ᵥ ((Aᵀ ^ (N - 1 - k)) *ᵥ η) else 0

/-- Defining piecewise formula for `Matrix.gramianSteeringControl`. -/
theorem gramianSteeringControl_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (η : n → ℝ)
    (k : ℕ) :
    gramianSteeringControl A B N η k =
      if k < N then Bᵀ *ᵥ ((Aᵀ ^ (N - 1 - k)) *ᵥ η) else 0 := rfl

/-- For $k < N$, `Matrix.gramianSteeringControl A B N η k` equals
$B^\top (A^\top)^{N - 1 - k} \eta$. -/
@[simp, grind =]
lemma gramianSteeringControl_of_lt (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (η : n → ℝ)
    {k : ℕ} (hk : k < N) :
    gramianSteeringControl A B N η k = Bᵀ *ᵥ ((Aᵀ ^ (N - 1 - k)) *ᵥ η) := by
  simp [gramianSteeringControl, hk]

/-- For $k \ge N$, `Matrix.gramianSteeringControl A B N η k` vanishes. -/
@[simp, grind =]
lemma gramianSteeringControl_of_le (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (η : n → ℝ)
    {k : ℕ} (hk : N ≤ k) :
    gramianSteeringControl A B N η k = 0 := by
  simp [gramianSteeringControl, not_lt_of_ge hk]

/-- With zero multiplier $\eta = 0$, `Matrix.gramianSteeringControl A B N 0` is identically
zero. -/
@[simp]
lemma gramianSteeringControl_zero_right (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) :
    gramianSteeringControl A B N 0 = 0 := by
  ext k j
  simp [gramianSteeringControl]

/-- Additivity of `Matrix.gramianSteeringControl` in the multiplier $\eta$. -/
theorem gramianSteeringControl_add (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (η₁ η₂ : n → ℝ) :
    gramianSteeringControl A B N (η₁ + η₂) =
      gramianSteeringControl A B N η₁ + gramianSteeringControl A B N η₂ := by
  ext k j
  by_cases hk : k < N <;> simp [gramianSteeringControl, hk, mulVec_add]

/-- Scalar homogeneity of `Matrix.gramianSteeringControl` in the multiplier $\eta$. -/
theorem gramianSteeringControl_smul (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ) (c : ℝ)
    (η : n → ℝ) :
    gramianSteeringControl A B N (c • η) = c • gramianSteeringControl A B N η := by
  ext k j
  by_cases hk : k < N <;> simp [gramianSteeringControl, hk, mulVec_smul]

end GramianSteeringControlDef

section MinimumEnergySteering
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Applying the $N$-step forced response map to `Matrix.gramianSteeringControl A B N η` produces
$W_c(A, B, N) \eta$. -/
theorem forcedResponseLinearMap_gramianSteeringControl (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : ℕ) (η : n → ℝ) :
    forcedResponseLinearMap A B N (gramianSteeringControl A B N η) =
      controllabilityGramian A B N *ᵥ η := by
  rw [forcedResponseLinearMap_eq_sum, controllabilityGramian_def, Matrix.sum_mulVec,
    ← Finset.sum_range_reflect (fun j ↦ ((A ^ j * B) * (A ^ j * B)ᵀ) *ᵥ η) N]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [gramianSteeringControl_of_lt A B N η (Finset.mem_range.mp hk), Matrix.transpose_mul,
    Matrix.transpose_pow, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

private lemma sum_gramianSteeringControl_dotProduct (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (η : n → ℝ) (w : ℕ → m → ℝ) :
    (∑ k ∈ Finset.range N, gramianSteeringControl A B N η k ⬝ᵥ w k) =
      η ⬝ᵥ forcedResponseLinearMap A B N w := by
  rw [forcedResponseLinearMap_eq_sum, dotProduct_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [gramianSteeringControl_of_lt A B N η (Finset.mem_range.mp hk), dotProduct_comm,
    ← dotProduct_transpose_mulVec (A ^ (N - 1 - k) * B), Matrix.transpose_mul,
    Matrix.transpose_pow, mulVec_mulVec]

/-- The $N$-step control energy of `Matrix.gramianSteeringControl A B N η` equals
$\eta \cdot (W_c(A, B, N) \eta)$. -/
theorem controlEnergy_gramianSteeringControl (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (η : n → ℝ) :
    controlEnergy N (gramianSteeringControl A B N η) =
      η ⬝ᵥ (controllabilityGramian A B N *ᵥ η) := by
  rw [controlEnergy_def, sum_gramianSteeringControl_dotProduct,
    forcedResponseLinearMap_gramianSteeringControl]

/-- Existence of a Gramian multiplier $\eta$ whenever the target displacement
$x_f - A^N x_0$ lies in $\mathscr{R}_N(A, B)$. -/
theorem exists_gramian_multiplier_of_mem_reachableSubmoduleUpTo {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {N : ℕ} {x₀ x_f : n → ℝ}
    (hδ : x_f - (A ^ N) *ᵥ x₀ ∈ reachableSubmoduleUpTo A B N) :
    ∃ η : n → ℝ, controllabilityGramian A B N *ᵥ η = x_f - (A ^ N) *ᵥ x₀ := by
  rwa [← range_controllabilityGramian_eq_reachableSubmoduleUpTo, LinearMap.mem_range] at hδ

/-- Whenever $W_c(A, B, N) \eta = x_f - A^N x_0$, `Matrix.gramianSteeringControl A B N η` steers
$x_0$ exactly to $x_f$ at horizon $N$. -/
theorem controlTrajectory_gramianSteeringControl {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ}
    {x₀ x_f η : n → ℝ} (hη : controllabilityGramian A B N *ᵥ η = x_f - (A ^ N) *ᵥ x₀) :
    controlTrajectory A B x₀ (gramianSteeringControl A B N η) N = x_f := by
  rw [controlTrajectory_eq_zero_control_add_zero_init, controlTrajectory_zero_control,
    ← forcedResponseLinearMap_apply, forcedResponseLinearMap_gramianSteeringControl, hη,
    add_sub_cancel]

/-- Beyond horizon $N$, `Matrix.gramianSteeringControl A B N η` evolves freely as
$A^{j - N} x_f$ whenever $W_c(A, B, N) \eta = x_f - A^N x_0$. -/
theorem controlTrajectory_gramianSteeringControl_eq_pow_mulVec_of_le {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {N j : ℕ} {x₀ x_f η : n → ℝ}
    (hη : controllabilityGramian A B N *ᵥ η = x_f - (A ^ N) *ᵥ x₀) (hj : N ≤ j) :
    controlTrajectory A B x₀ (gramianSteeringControl A B N η) j = (A ^ (j - N)) *ᵥ x_f := by
  rw [← Nat.add_sub_of_le hj, controlTrajectory_add_time, Nat.add_sub_cancel_left,
    controlTrajectory_gramianSteeringControl hη,
    show (fun k ↦ gramianSteeringControl A B N η (N + k)) = 0 from
      funext fun k ↦ gramianSteeringControl_of_le A B N η (Nat.le_add_right N k),
    controlTrajectory_zero_control]

/-- Whenever $W_c(A, B, N) \eta = x_f - A^N x_0$, the $N$-step control energy of
`Matrix.gramianSteeringControl A B N η` equals $\eta \cdot (x_f - A^N x_0)$. -/
theorem controlEnergy_gramianSteeringControl_of_mulVec_eq {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : ℕ} {x₀ x_f η : n → ℝ}
    (hη : controllabilityGramian A B N *ᵥ η = x_f - (A ^ N) *ᵥ x₀) :
    controlEnergy N (gramianSteeringControl A B N η) = η ⬝ᵥ (x_f - (A ^ N) *ᵥ x₀) := by
  rw [controlEnergy_gramianSteeringControl, hη]

/-- Pythagorean energy identity: for every control sequence $u$ steering $x_0$ to $x_f$ at step $N$
and any $\eta$ with $W_c(A, B, N) \eta = x_f - A^N x_0$,
$\mathcal{E}_N(u) = \mathcal{E}_N(u^\star) + \mathcal{E}_N(u - u^\star)$. -/
theorem controlEnergy_eq_add_sub_gramianSteeringControl {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : ℕ} {x₀ x_f η : n → ℝ} {u : ℕ → m → ℝ}
    (hη : controllabilityGramian A B N *ᵥ η = x_f - (A ^ N) *ᵥ x₀)
    (hu : controlTrajectory A B x₀ u N = x_f) :
    controlEnergy N u =
      controlEnergy N (gramianSteeringControl A B N η) +
        controlEnergy N (u - gramianSteeringControl A B N η) := by
  let uStar := gramianSteeringControl A B N η
  let w := u - uStar
  have hfw : forcedResponseLinearMap A B N w = 0 := by
    rw [map_sub, forcedResponseLinearMap_apply, forcedResponseLinearMap_gramianSteeringControl, hη]
    rw [controlTrajectory_eq_zero_control_add_zero_init, controlTrajectory_zero_control] at hu
    rw [eq_sub_of_add_eq' hu, sub_self]
  have horth : (∑ k ∈ Finset.range N, uStar k ⬝ᵥ w k) = 0 := by
    rw [sum_gramianSteeringControl_dotProduct, hfw, dotProduct_zero]
  simp only [controlEnergy_def]
  have hexpand : ∀ k, u k ⬝ᵥ u k = uStar k ⬝ᵥ uStar k + w k ⬝ᵥ w k + 2 * (uStar k ⬝ᵥ w k) :=
    fun k ↦ by
      rw [show u k = uStar k + w k by simp [w], add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_comm (w k) (uStar k)]
      ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  rfl

/-- Minimum-energy optimality of `Matrix.gramianSteeringControl`: among all controls steering $x_0$
to $x_f$ in $N$ steps, `Matrix.gramianSteeringControl A B N η` minimizes $\mathcal{E}_N$. -/
theorem controlEnergy_gramianSteeringControl_le {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ}
    {x₀ x_f η : n → ℝ} {u : ℕ → m → ℝ}
    (hη : controllabilityGramian A B N *ᵥ η = x_f - (A ^ N) *ᵥ x₀)
    (hu : controlTrajectory A B x₀ u N = x_f) :
    controlEnergy N (gramianSteeringControl A B N η) ≤ controlEnergy N u := by
  rw [controlEnergy_eq_add_sub_gramianSteeringControl hη hu]
  exact le_add_of_nonneg_right (controlEnergy_nonneg N _)

/-- Uniqueness of minimum-energy steering: a feasible control sequence $u$ attains the minimum
energy $\mathcal{E}_N(u^\star)$ if and only if $u(k) = u^\star(k)$ for all $k < N$. -/
theorem controlEnergy_eq_gramianSteeringControl_iff {A : Matrix n n ℝ} {B : Matrix n m ℝ} {N : ℕ}
    {x₀ x_f η : n → ℝ} {u : ℕ → m → ℝ}
    (hη : controllabilityGramian A B N *ᵥ η = x_f - (A ^ N) *ᵥ x₀)
    (hu : controlTrajectory A B x₀ u N = x_f) :
    controlEnergy N u = controlEnergy N (gramianSteeringControl A B N η) ↔
      ∀ k < N, u k = gramianSteeringControl A B N η k := by
  rw [controlEnergy_eq_add_sub_gramianSteeringControl hη hu, add_eq_left, controlEnergy_eq_zero_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [Pi.sub_apply, sub_eq_zero]

private lemma controllabilityGramian_mulVec_inv_mulVec {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : ℕ} (hW : (controllabilityGramian A B N).PosDef) (δ : n → ℝ) :
    controllabilityGramian A B N *ᵥ ((controllabilityGramian A B N)⁻¹ *ᵥ δ) = δ := by
  rw [mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW.isUnit), one_mulVec]

/-- When $W_c(A, B, N)$ is positive definite, the inverse-Gramian control with multiplier
$\eta = W_c(A, B, N)^{-1}(x_f - A^N x_0)$ steers $x_0$ to $x_f$ at step $N$. -/
theorem controlTrajectory_gramianSteeringControl_inv {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : ℕ} (hW : (controllabilityGramian A B N).PosDef) (x₀ x_f : n → ℝ) :
    controlTrajectory A B x₀
      (gramianSteeringControl A B N
        ((controllabilityGramian A B N)⁻¹ *ᵥ (x_f - (A ^ N) *ᵥ x₀))) N = x_f :=
  controlTrajectory_gramianSteeringControl
    (controllabilityGramian_mulVec_inv_mulVec hW (x_f - (A ^ N) *ᵥ x₀))

/-- When $W_c(A, B, N)$ is positive definite, the $N$-step control energy of the optimal Gramian
steering law equals $(x_f - A^N x_0) \cdot (W_c(A, B, N)^{-1} (x_f - A^N x_0))$. -/
theorem controlEnergy_gramianSteeringControl_inv {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : ℕ} (hW : (controllabilityGramian A B N).PosDef) (x₀ x_f : n → ℝ) :
    controlEnergy N
      (gramianSteeringControl A B N
        ((controllabilityGramian A B N)⁻¹ *ᵥ (x_f - (A ^ N) *ᵥ x₀))) =
      (x_f - (A ^ N) *ᵥ x₀) ⬝ᵥ
        ((controllabilityGramian A B N)⁻¹ *ᵥ (x_f - (A ^ N) *ᵥ x₀)) := by
  rw [controlEnergy_gramianSteeringControl_of_mulVec_eq
    (controllabilityGramian_mulVec_inv_mulVec hW (x_f - (A ^ N) *ᵥ x₀)), dotProduct_comm]

/-- Explicit inverse-Gramian lower bound on the $N$-step control energy of any feasible control
sequence when $W_c(A, B, N)$ is positive definite. -/
theorem le_controlEnergy_of_posDef_controllabilityGramian {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {N : ℕ} {x₀ x_f : n → ℝ} {u : ℕ → m → ℝ} (hW : (controllabilityGramian A B N).PosDef)
    (hu : controlTrajectory A B x₀ u N = x_f) :
    (x_f - (A ^ N) *ᵥ x₀) ⬝ᵥ
        ((controllabilityGramian A B N)⁻¹ *ᵥ (x_f - (A ^ N) *ᵥ x₀)) ≤
      controlEnergy N u := by
  rw [← controlEnergy_gramianSteeringControl_inv hW x₀ x_f]
  exact controlEnergy_gramianSteeringControl_le
    (controllabilityGramian_mulVec_inv_mulVec hW (x_f - (A ^ N) *ᵥ x₀)) hu

/-- Under positive definiteness of $W_c(A, B, N)$, a feasible control sequence $u$ attains the
minimum energy $(x_f - A^N x_0) \cdot (W_c(A, B, N)^{-1}(x_f - A^N x_0))$ if and only if $u$ agrees
with the inverse-Gramian steering law on $0, \dots, N - 1$. -/
theorem controlEnergy_eq_min_iff_of_posDef_controllabilityGramian {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {N : ℕ} {x₀ x_f : n → ℝ} {u : ℕ → m → ℝ}
    (hW : (controllabilityGramian A B N).PosDef) (hu : controlTrajectory A B x₀ u N = x_f) :
    controlEnergy N u =
        (x_f - (A ^ N) *ᵥ x₀) ⬝ᵥ
          ((controllabilityGramian A B N)⁻¹ *ᵥ (x_f - (A ^ N) *ᵥ x₀)) ↔
      ∀ k < N, u k =
        gramianSteeringControl A B N
          ((controllabilityGramian A B N)⁻¹ *ᵥ (x_f - (A ^ N) *ᵥ x₀)) k := by
  rw [← controlEnergy_gramianSteeringControl_inv hW x₀ x_f]
  exact controlEnergy_eq_gramianSteeringControl_iff
    (controllabilityGramian_mulVec_inv_mulVec hW (x_f - (A ^ N) *ᵥ x₀)) hu

end MinimumEnergySteering

/-! ### Concrete `Fin 2` controllability and observability witnesses -/

section FinTwoWitnesses

/-- Two-dimensional shift integrator matrix $A_{\mathrm{shift}} = \begin{pmatrix} 0 & 1 \\ 0 & 0
\end{pmatrix}$ on $\mathbb{R}^2$. -/
def shiftMatrixFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Single-channel input matrix $B_{\mathrm{shift}} = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$ on
$\mathbb{R}^2$. -/
def singleInputFinTwo : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

/-- Definitional entry formula for `Matrix.shiftMatrixFinTwo`. -/
theorem shiftMatrixFinTwo_def :
    shiftMatrixFinTwo = Matrix.of fun (i j : Fin 2) ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `Matrix.shiftMatrixFinTwo`. -/
@[simp, grind =]
lemma shiftMatrixFinTwo_apply (i j : Fin 2) :
    shiftMatrixFinTwo i j = if i = 0 ∧ j = 1 then 1 else 0 := rfl

/-- Definitional entry formula for `Matrix.singleInputFinTwo`. -/
theorem singleInputFinTwo_def :
    singleInputFinTwo =
      Matrix.of fun (i : Fin 2) (j : Fin 1) ↦ if i = 1 ∧ j = 0 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `Matrix.singleInputFinTwo`. -/
@[simp, grind =]
lemma singleInputFinTwo_apply (i : Fin 2) (j : Fin 1) :
    singleInputFinTwo i j = if i = 1 ∧ j = 0 then 1 else 0 := rfl

/-- The $2$-step controllability Gramian of `(shiftMatrixFinTwo, singleInputFinTwo)` equals the
$2 \times 2$ identity matrix. -/
theorem controllabilityGramian_shiftMatrixFinTwo_two :
    controllabilityGramian shiftMatrixFinTwo singleInputFinTwo 2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [controllabilityGramian_def, Finset.sum_range_succ, Matrix.mul_apply, Fin.sum_univ_two]

/-- The two-dimensional shift integrator `(shiftMatrixFinTwo, singleInputFinTwo)` is controllable
over $\mathbb{R}$. -/
theorem isControllable_shiftMatrixFinTwo :
    IsControllable shiftMatrixFinTwo singleInputFinTwo := by
  rw [isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin,
    controllabilityGramian_shiftMatrixFinTwo_two]
  exact PosDef.one

/-- With identity transition matrix $I_2$, the single-channel input `singleInputFinTwo` leaves the
first coordinate unreachable and is therefore not controllable over $\mathbb{R}$. -/
theorem not_isControllable_one_singleInputFinTwo :
    ¬ IsControllable (1 : Matrix (Fin 2) (Fin 2) ℝ) singleInputFinTwo := by
  rw [isControllable_iff_posDef_controllabilityGramian_card, Fintype.card_fin]
  intro hpos
  have hdiag : 0 < controllabilityGramian (1 : Matrix (Fin 2) (Fin 2) ℝ) singleInputFinTwo 2 0 0 :=
    hpos.diag_pos
  simp [controllabilityGramian_def, Matrix.mul_apply] at hdiag

/-- Transpose witness: `(shiftMatrixFinTwoᵀ, singleInputFinTwoᵀ)` is observable over
$\mathbb{R}$. -/
theorem isObservable_transpose_shiftMatrixFinTwo :
    IsObservable shiftMatrixFinTwoᵀ singleInputFinTwoᵀ :=
  isControllable_iff_isObservable_transpose.mp isControllable_shiftMatrixFinTwo

/-- Transpose non-witness: `(1, singleInputFinTwoᵀ)` is not observable over $\mathbb{R}$. -/
theorem not_isObservable_one_transpose_singleInputFinTwo :
    ¬ IsObservable (1 : Matrix (Fin 2) (Fin 2) ℝ) singleInputFinTwoᵀ := by
  rw [← Matrix.transpose_one]
  exact mt isControllable_iff_isObservable_transpose.mpr not_isControllable_one_singleInputFinTwo

/-- Nontrivial positive and negative witnesses for `Matrix.IsControllable` on `Fin 2` over
$\mathbb{R}$. -/
theorem exists_isControllable_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ), IsControllable A B) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ), ¬ IsControllable A B) :=
  ⟨⟨shiftMatrixFinTwo, singleInputFinTwo, isControllable_shiftMatrixFinTwo⟩,
    ⟨1, singleInputFinTwo, not_isControllable_one_singleInputFinTwo⟩⟩

/-- Nontrivial positive and negative witnesses for `Matrix.IsObservable` on `Fin 2` over
$\mathbb{R}$. -/
theorem exists_isObservable_and_not_fin_two :
    (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ), IsObservable A C) ∧
      (∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (C : Matrix (Fin 1) (Fin 2) ℝ), ¬ IsObservable A C) :=
  ⟨⟨shiftMatrixFinTwoᵀ, singleInputFinTwoᵀ, isObservable_transpose_shiftMatrixFinTwo⟩,
    ⟨1, singleInputFinTwoᵀ, not_isObservable_one_transpose_singleInputFinTwo⟩⟩

end FinTwoWitnesses

end Matrix
