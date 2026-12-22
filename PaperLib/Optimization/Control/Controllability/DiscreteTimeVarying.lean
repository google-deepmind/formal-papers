module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Discrete-Time Linear Time-Varying Systems and Reachability

This module develops the discrete-time theory of linear time-varying (LTV) control systems
$x(k + 1) = A(k)\,x(k) + B(k)\,u(k)$ indexed by $k \in \mathbb{Z}$ over finite index sets $n, m$:

1. **One-step update, rollout, and state-transition matrix**:
   `Matrix.discreteTimeVaryingStep`, forward rollout `Matrix.discreteTimeVaryingRollout`, and the
   discrete state-transition matrix `Matrix.discreteTimeVaryingTransition`
   $\Phi_A(k_0 + d, k_0) = A(k_0 + d - 1)\cdots A(k_0)$, together with its right-factor recurrence,
   cocycle semigroup law, superposition, linearity, causality, time-shift semigroup law, and the
   discrete-time variation-of-constants formula
   (`Matrix.discreteTimeVaryingRollout_eq_transition_add_sum`).
2. **Full-line trajectories and reachability**:
   `Matrix.IsDiscreteLinearTrajectory` and its equivalence with forward rollouts from every base
   time (`Matrix.isDiscreteLinearTrajectory_iff_forall_rollout`), finite-horizon state-to-state
   steerability (`Matrix.IsDiscreteLinearSteerableBetween`), uniform finite-horizon reachability
   (`Matrix.IsUniformlyDiscreteLinearReachable`), pointwise reachability
   (`Matrix.IsDiscreteLinearReachable`), and the implication
   `Matrix.IsUniformlyDiscreteLinearReachable.isDiscreteLinearReachable`.
3. **Adjacent-step annihilation criterion and periodic witness**:
   proof that $A(k + 1) B(k) = 0$ for all $k \in \mathbb{Z}$ collapses every zero-initial-state
   rollout of duration $N \ge 1$ to $\mathrm{im}(B(k_0 + N - 1))$
   (`Matrix.discreteTimeVaryingRollout_zero_of_mul_succ_eq_zero`), precluding fixed-horizon
   steerability and uniform reachability whenever $|m| < |n|$
   (`Matrix.not_isDiscreteLinearSteerableBetween_of_mul_succ_eq_zero`,
   `Matrix.not_isUniformlyDiscreteLinearReachable_of_mul_succ_eq_zero`), contrasted with a
   $2$-state, $1$-input, $2$-periodic witness over $\mathbb{R}$ satisfying $A(k) B(k) = 0$
   everywhere yet having full row rank $2$ and $2$-step uniform reachability
   (`Matrix.exists_submersive_reachable_discreteTimeVarying_with_mul_eq_zero`).

## Main declarations

- `Matrix.discreteTimeVaryingStep`, `Matrix.discreteTimeVaryingStep_def`,
  `Matrix.discreteTimeVaryingStep_apply`.
- `Matrix.discreteTimeVaryingRollout`, `Matrix.discreteTimeVaryingRollout_def`,
  `Matrix.discreteTimeVaryingRollout_zero`, `Matrix.discreteTimeVaryingRollout_succ`.
- `Matrix.discreteTimeVaryingTransition`, `Matrix.discreteTimeVaryingTransition_def`,
  `Matrix.discreteTimeVaryingTransition_zero`, `Matrix.discreteTimeVaryingTransition_succ`,
  `Matrix.discreteTimeVaryingTransition_succ_right`, `Matrix.discreteTimeVaryingTransition_add`.
- `Matrix.discreteTimeVaryingRollout_zero_init_zero_control`,
  `Matrix.discreteTimeVaryingRollout_add`, `Matrix.discreteTimeVaryingRollout_smul`,
  `Matrix.discreteTimeVaryingRollout_neg`, `Matrix.discreteTimeVaryingRollout_sub`,
  `Matrix.discreteTimeVaryingRollout_eq_zero_control_add_zero_init`,
  `Matrix.discreteTimeVaryingRollout_congr`, `Matrix.discreteTimeVaryingRollout_add_time`,
  `Matrix.discreteTimeVaryingRollout_zero_control`,
  `Matrix.discreteTimeVaryingRollout_eq_transition_add_sum`.
- `Matrix.IsDiscreteLinearTrajectory`, `Matrix.isDiscreteLinearTrajectory_def`,
  `Matrix.isDiscreteLinearTrajectory_iff`,
  `Matrix.IsDiscreteLinearTrajectory.eq_discreteTimeVaryingRollout`,
  `Matrix.isDiscreteLinearTrajectory_iff_forall_rollout`.
- `Matrix.IsDiscreteLinearSteerableBetween`, `Matrix.isDiscreteLinearSteerableBetween_def`,
  `Matrix.isDiscreteLinearSteerableBetween_iff`,
  `Matrix.IsUniformlyDiscreteLinearReachable`, `Matrix.isUniformlyDiscreteLinearReachable_def`,
  `Matrix.isUniformlyDiscreteLinearReachable_iff`,
  `Matrix.IsDiscreteLinearReachable`, `Matrix.isDiscreteLinearReachable_def`,
  `Matrix.isDiscreteLinearReachable_iff`,
  `Matrix.IsUniformlyDiscreteLinearReachable.isDiscreteLinearReachable`.
- `Matrix.discreteTimeVaryingRollout_zero_of_mul_succ_eq_zero`,
  `Matrix.not_isDiscreteLinearSteerableBetween_of_mul_succ_eq_zero`,
  `Matrix.not_isUniformlyDiscreteLinearReachable_of_mul_succ_eq_zero`,
  `Matrix.exists_submersive_reachable_discreteTimeVarying_with_mul_eq_zero`.

## Formalization Notes

None.

## References

* Bernd Kolar, Johannes Diwold, Conrad Gstöttner, Markus Schöberl, *Discrete-time Flatness and
  Linearization along Trajectories*, arXiv:2210.09247 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Discrete-time LTV rollout and state-transition matrix -/

section RolloutAndTransition

/-- One-step state update $x(k + 1) = A(k)\,x(k) + B(k)\,u(k)$ for a discrete-time linear
time-varying system indexed by $k \in \mathbb{Z}$. -/
def discreteTimeVaryingStep {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k : ℤ) (x : n → R)
    (u : ℤ → m → R) : n → R :=
  A k *ᵥ x + B k *ᵥ u k

/-- Function-level definitional identity for `Matrix.discreteTimeVaryingStep`. -/
theorem discreteTimeVaryingStep_def {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) :
    discreteTimeVaryingStep A B = fun k x u ↦ A k *ᵥ x + B k *ᵥ u k := rfl

/-- Pointwise evaluation of `Matrix.discreteTimeVaryingStep`. -/
@[simp, grind =]
theorem discreteTimeVaryingStep_apply {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k : ℤ) (x : n → R)
    (u : ℤ → m → R) :
    discreteTimeVaryingStep A B k x u = A k *ᵥ x + B k *ᵥ u k := rfl

/-- Forward rollout $x(k_0 + d)$ starting at time $k_0 \in \mathbb{Z}$ from initial state $x_0$
under control sequence $u : \mathbb{Z} \to (m \to R)$. -/
def discreteTimeVaryingRollout {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k₀ : ℤ) (x₀ : n → R)
    (u : ℤ → m → R) : ℕ → n → R
  | 0 => x₀
  | d + 1 =>
      discreteTimeVaryingStep A B (k₀ + d) (discreteTimeVaryingRollout A B k₀ x₀ u d) u

/-- Structural recursion characterization of `Matrix.discreteTimeVaryingRollout`. -/
theorem discreteTimeVaryingRollout_def {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k₀ : ℤ) (x₀ : n → R)
    (u : ℤ → m → R) :
    discreteTimeVaryingRollout A B k₀ x₀ u =
      Nat.rec x₀ (fun d xd ↦ discreteTimeVaryingStep A B (k₀ + d) xd u) := by
  funext d
  induction d with
  | zero => rfl
  | succ d ih => simp only [discreteTimeVaryingRollout, ih]

/-- At step `0`, `Matrix.discreteTimeVaryingRollout` equals the initial state `x₀`. -/
@[simp, grind =]
theorem discreteTimeVaryingRollout_zero {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k₀ : ℤ) (x₀ : n → R)
    (u : ℤ → m → R) :
    discreteTimeVaryingRollout A B k₀ x₀ u 0 = x₀ := rfl

/-- One-step recurrence for `Matrix.discreteTimeVaryingRollout`:
$x(k_0 + d + 1) = A(k_0 + d)\,x(k_0 + d) + B(k_0 + d)\,u(k_0 + d)$. -/
@[simp, grind =]
theorem discreteTimeVaryingRollout_succ {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k₀ : ℤ) (x₀ : n → R)
    (u : ℤ → m → R) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ x₀ u (d + 1) =
      A (k₀ + d) *ᵥ discreteTimeVaryingRollout A B k₀ x₀ u d +
        B (k₀ + d) *ᵥ u (k₀ + d) := rfl

/-- Discrete state-transition matrix $\Phi_A(k_0 + d, k_0) = A(k_0 + d - 1)\cdots A(k_0)$
defined recursively by $\Phi_A(k_0, k_0) = I$ and
$\Phi_A(k_0 + d + 1, k_0) = A(k_0 + d)\,\Phi_A(k_0 + d, k_0)$. -/
def discreteTimeVaryingTransition {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : ℤ → Matrix n n R) (k₀ : ℤ) : ℕ → Matrix n n R
  | 0 => 1
  | d + 1 => A (k₀ + d) * discreteTimeVaryingTransition A k₀ d

/-- Structural recursion characterization of `Matrix.discreteTimeVaryingTransition`. -/
theorem discreteTimeVaryingTransition_def {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : ℤ → Matrix n n R) (k₀ : ℤ) :
    discreteTimeVaryingTransition A k₀ = Nat.rec 1 (fun d Φd ↦ A (k₀ + d) * Φd) := by
  funext d
  induction d with
  | zero => rfl
  | succ d ih => simp only [discreteTimeVaryingTransition, ih]

/-- At duration `0`, `Matrix.discreteTimeVaryingTransition` equals the identity matrix `1`. -/
@[simp, grind =]
theorem discreteTimeVaryingTransition_zero {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : ℤ → Matrix n n R) (k₀ : ℤ) :
    discreteTimeVaryingTransition A k₀ 0 = 1 := rfl

/-- One-step left-multiplication recurrence for `Matrix.discreteTimeVaryingTransition`. -/
@[simp, grind =]
theorem discreteTimeVaryingTransition_succ {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : ℤ → Matrix n n R) (k₀ : ℤ) (d : ℕ) :
    discreteTimeVaryingTransition A k₀ (d + 1) =
      A (k₀ + d) * discreteTimeVaryingTransition A k₀ d := rfl

/-- Right-factor recurrence for `Matrix.discreteTimeVaryingTransition`:
$\Phi_A(k_0 + d + 1, k_0) = \Phi_A(k_0 + d + 1, k_0 + 1)\,A(k_0)$. -/
theorem discreteTimeVaryingTransition_succ_right
    {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : ℤ → Matrix n n R) (k₀ : ℤ) (d : ℕ) :
    discreteTimeVaryingTransition A k₀ (d + 1) =
      discreteTimeVaryingTransition A (k₀ + 1) d * A k₀ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [discreteTimeVaryingTransition_succ, ih, ← Matrix.mul_assoc,
      discreteTimeVaryingTransition_succ,
      show k₀ + ((d + 1 : ℕ) : ℤ) = k₀ + 1 + (d : ℤ) by push_cast; ring]

/-- Cocycle semigroup composition law for `Matrix.discreteTimeVaryingTransition`:
$\Phi_A(k_0 + p + q, k_0 + p)\,\Phi_A(k_0 + p, k_0) = \Phi_A(k_0 + p + q, k_0)$. -/
theorem discreteTimeVaryingTransition_add
    {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : ℤ → Matrix n n R) (k₀ : ℤ) (p q : ℕ) :
    discreteTimeVaryingTransition A (k₀ + p) q * discreteTimeVaryingTransition A k₀ p =
      discreteTimeVaryingTransition A k₀ (p + q) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [discreteTimeVaryingTransition_succ, Matrix.mul_assoc, ih, ← Nat.add_assoc,
      discreteTimeVaryingTransition_succ,
      show (k₀ + (p : ℤ)) + (q : ℤ) = k₀ + ((p + q : ℕ) : ℤ) by push_cast; ring]

/-- From zero initial state and zero control, `Matrix.discreteTimeVaryingRollout` stays zero. -/
theorem discreteTimeVaryingRollout_zero_init_zero_control
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k₀ : ℤ) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ 0 0 d = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [ih]

/-- Joint additivity of `Matrix.discreteTimeVaryingRollout` in initial state and control. -/
theorem discreteTimeVaryingRollout_add
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R)
    (k₀ : ℤ) (x₀ y₀ : n → R) (u v : ℤ → m → R) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ (x₀ + y₀) (u + v) d =
      discreteTimeVaryingRollout A B k₀ x₀ u d + discreteTimeVaryingRollout A B k₀ y₀ v d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [discreteTimeVaryingRollout_succ, ih, Pi.add_apply, Matrix.mulVec_add]
    abel

/-- Joint scalar homogeneity of `Matrix.discreteTimeVaryingRollout` in initial state and
control. -/
theorem discreteTimeVaryingRollout_smul
    {n m R : Type*} [Fintype n] [Fintype m] [CommSemiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R)
    (k₀ : ℤ) (c : R) (x₀ : n → R) (u : ℤ → m → R) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ (c • x₀) (c • u) d =
      c • discreteTimeVaryingRollout A B k₀ x₀ u d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [discreteTimeVaryingRollout_succ, ih, Pi.smul_apply, Matrix.mulVec_smul, smul_add]

/-- Joint negation of `Matrix.discreteTimeVaryingRollout` in initial state and control. -/
theorem discreteTimeVaryingRollout_neg
    {n m R : Type*} [Fintype n] [Fintype m] [CommRing R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R)
    (k₀ : ℤ) (x₀ : n → R) (u : ℤ → m → R) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ (-x₀) (-u) d =
      -discreteTimeVaryingRollout A B k₀ x₀ u d := by
  simpa using discreteTimeVaryingRollout_smul A B k₀ (-1 : R) x₀ u d

/-- Joint subtraction of `Matrix.discreteTimeVaryingRollout` in initial state and control. -/
theorem discreteTimeVaryingRollout_sub
    {n m R : Type*} [Fintype n] [Fintype m] [CommRing R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R)
    (k₀ : ℤ) (x₀ y₀ : n → R) (u v : ℤ → m → R) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ (x₀ - y₀) (u - v) d =
      discreteTimeVaryingRollout A B k₀ x₀ u d - discreteTimeVaryingRollout A B k₀ y₀ v d := by
  rw [sub_eq_add_neg, sub_eq_add_neg, discreteTimeVaryingRollout_add,
    discreteTimeVaryingRollout_neg, ← sub_eq_add_neg]

/-- Superposition decomposition of `Matrix.discreteTimeVaryingRollout` into unforced response
plus zero-initial-state forced response. -/
theorem discreteTimeVaryingRollout_eq_zero_control_add_zero_init
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R)
    (k₀ : ℤ) (x₀ : n → R) (u : ℤ → m → R) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ x₀ u d =
      discreteTimeVaryingRollout A B k₀ x₀ 0 d + discreteTimeVaryingRollout A B k₀ 0 u d := by
  simpa using discreteTimeVaryingRollout_add A B k₀ x₀ 0 0 u d

/-- Causality of `Matrix.discreteTimeVaryingRollout`: step `N` depends only on `u (k₀ + d)`
for `d < N`. -/
theorem discreteTimeVaryingRollout_congr
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R}
    {k₀ : ℤ} {x₀ : n → R} {u v : ℤ → m → R} {N : ℕ}
    (huv : ∀ d < N, u (k₀ + d) = v (k₀ + d)) :
    discreteTimeVaryingRollout A B k₀ x₀ u N = discreteTimeVaryingRollout A B k₀ x₀ v N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [discreteTimeVaryingRollout_succ, discreteTimeVaryingRollout_succ,
      ih (fun d hd ↦ huv d (Nat.lt_succ_of_lt hd)), huv N (Nat.lt_succ_self N)]

/-- Time-shift semigroup law for `Matrix.discreteTimeVaryingRollout`. -/
theorem discreteTimeVaryingRollout_add_time
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R)
    (k₀ : ℤ) (x₀ : n → R) (u : ℤ → m → R) (p q : ℕ) :
    discreteTimeVaryingRollout A B k₀ x₀ u (p + q) =
      discreteTimeVaryingRollout A B (k₀ + p) (discreteTimeVaryingRollout A B k₀ x₀ u p) u q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← Nat.add_assoc, discreteTimeVaryingRollout_succ, discreteTimeVaryingRollout_succ, ih,
      show k₀ + ((p + q : ℕ) : ℤ) = (k₀ + (p : ℤ)) + (q : ℤ) by push_cast; ring]

/-- Unforced rollout equals the state-transition matrix applied to `x₀`. -/
theorem discreteTimeVaryingRollout_zero_control
    {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [CommRing R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k₀ : ℤ) (x₀ : n → R) (d : ℕ) :
    discreteTimeVaryingRollout A B k₀ x₀ 0 d = discreteTimeVaryingTransition A k₀ d *ᵥ x₀ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [discreteTimeVaryingRollout_succ, ih, Pi.zero_apply, Matrix.mulVec_zero, add_zero,
      discreteTimeVaryingTransition_succ, Matrix.mulVec_mulVec]

/-- Discrete-time LTV variation-of-constants formula:
$x(k_0 + N) = \Phi_A(k_0 + N, k_0)\,x_0 + \sum_{d=0}^{N-1} \Phi_A(k_0 + N, k_0 + d + 1)\,
B(k_0 + d)\,u(k_0 + d)$. -/
theorem discreteTimeVaryingRollout_eq_transition_add_sum
    {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [CommRing R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R)
    (k₀ : ℤ) (x₀ : n → R) (u : ℤ → m → R) (N : ℕ) :
    discreteTimeVaryingRollout A B k₀ x₀ u N =
      discreteTimeVaryingTransition A k₀ N *ᵥ x₀ +
        ∑ d ∈ Finset.range N,
          (discreteTimeVaryingTransition A (k₀ + d + 1) (N - 1 - d) * B (k₀ + d)) *ᵥ
            u (k₀ + d) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [discreteTimeVaryingRollout_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      ← discreteTimeVaryingTransition_succ, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, discreteTimeVaryingTransition_zero, Matrix.one_mul, add_assoc,
      show A (k₀ + N) *ᵥ ∑ d ∈ Finset.range N,
        (discreteTimeVaryingTransition A (k₀ + d + 1) (N - 1 - d) * B (k₀ + d)) *ᵥ u (k₀ + d) =
        ∑ d ∈ Finset.range N,
          A (k₀ + N) *ᵥ
            ((discreteTimeVaryingTransition A (k₀ + d + 1) (N - 1 - d) * B (k₀ + d)) *ᵥ
              u (k₀ + d)) from map_sum (A (k₀ + N)).mulVecLin _ _]
    congr 2
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdN : d < N := Finset.mem_range.mp hd
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      show N - d = (N - 1 - d) + 1 by omega, discreteTimeVaryingTransition_succ,
      show k₀ + (d : ℤ) + 1 + ((N - 1 - d : ℕ) : ℤ) = k₀ + (N : ℤ) by omega]

end RolloutAndTransition

/-! ### 2. Full-line trajectories and discrete-time reachability -/

section TrajectoriesAndReachability

/-- Full-line trajectory predicate on $\mathbb{Z}$ for the discrete-time LTV system
$x(k + 1) = A(k)\,x(k) + B(k)\,u(k)$. -/
def IsDiscreteLinearTrajectory {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (x : ℤ → n → R)
    (u : ℤ → m → R) : Prop :=
  ∀ k : ℤ, x (k + 1) = A k *ᵥ x k + B k *ᵥ u k

/-- Definitional identity for `Matrix.IsDiscreteLinearTrajectory`. -/
theorem isDiscreteLinearTrajectory_def {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (x : ℤ → n → R)
    (u : ℤ → m → R) :
    IsDiscreteLinearTrajectory A B x u = (∀ k : ℤ, x (k + 1) = A k *ᵥ x k + B k *ᵥ u k) := rfl

/-- Characterization of `Matrix.IsDiscreteLinearTrajectory`. -/
@[simp, grind =]
theorem isDiscreteLinearTrajectory_iff {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R} {x : ℤ → n → R}
    {u : ℤ → m → R} :
    IsDiscreteLinearTrajectory A B x u ↔ ∀ k : ℤ, x (k + 1) = A k *ᵥ x k + B k *ᵥ u k := Iff.rfl

/-- Every `Matrix.IsDiscreteLinearTrajectory` agrees with `Matrix.discreteTimeVaryingRollout`
at all future times $k_0 + d$ ($d \in \mathbb{N}$). -/
theorem IsDiscreteLinearTrajectory.eq_discreteTimeVaryingRollout
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R} {x : ℤ → n → R}
    {u : ℤ → m → R} (h : IsDiscreteLinearTrajectory A B x u) (k₀ : ℤ) (d : ℕ) :
    x (k₀ + d) = discreteTimeVaryingRollout A B k₀ (x k₀) u d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h (k₀ + d), ih,
      discreteTimeVaryingRollout_succ]

/-- Equivalence between `Matrix.IsDiscreteLinearTrajectory` and forward rollout agreement
from every base time $k_0 \in \mathbb{Z}$. -/
theorem isDiscreteLinearTrajectory_iff_forall_rollout
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R} {x : ℤ → n → R}
    {u : ℤ → m → R} :
    IsDiscreteLinearTrajectory A B x u ↔
      ∀ (k₀ : ℤ) (d : ℕ), x (k₀ + d) = discreteTimeVaryingRollout A B k₀ (x k₀) u d :=
  ⟨fun h ↦ h.eq_discreteTimeVaryingRollout, fun h k ↦ by simpa using h k 1⟩

/-- Exact state-to-state steerability between times $k_i$ and $k_f$ ($k_i \le k_f$) for
`(A, B)`. -/
def IsDiscreteLinearSteerableBetween {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k_i k_f : ℤ) : Prop :=
  k_i ≤ k_f ∧
    ∀ x_i x_f : n → R, ∃ u : ℤ → m → R,
      discreteTimeVaryingRollout A B k_i x_i u (k_f - k_i).toNat = x_f

/-- Definitional identity for `Matrix.IsDiscreteLinearSteerableBetween`. -/
theorem isDiscreteLinearSteerableBetween_def {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) (k_i k_f : ℤ) :
    IsDiscreteLinearSteerableBetween A B k_i k_f =
      (k_i ≤ k_f ∧ ∀ x_i x_f : n → R, ∃ u : ℤ → m → R,
        discreteTimeVaryingRollout A B k_i x_i u (k_f - k_i).toNat = x_f) := rfl

/-- Characterization of `Matrix.IsDiscreteLinearSteerableBetween`. -/
@[simp, grind =]
theorem isDiscreteLinearSteerableBetween_iff {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R} {k_i k_f : ℤ} :
    IsDiscreteLinearSteerableBetween A B k_i k_f ↔
      k_i ≤ k_f ∧ ∀ x_i x_f : n → R, ∃ u : ℤ → m → R,
        discreteTimeVaryingRollout A B k_i x_i u (k_f - k_i).toNat = x_f := Iff.rfl

/-- Uniform finite-horizon reachability: there exists $r \in \mathbb{N}$ such that `(A, B)` is
steerable between any $k_i, k_f \in \mathbb{Z}$ with $k_i + r \le k_f$. -/
def IsUniformlyDiscreteLinearReachable {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) : Prop :=
  ∃ r : ℕ, ∀ k_i k_f : ℤ, k_i + (r : ℤ) ≤ k_f → IsDiscreteLinearSteerableBetween A B k_i k_f

/-- Definitional identity for `Matrix.IsUniformlyDiscreteLinearReachable`. -/
theorem isUniformlyDiscreteLinearReachable_def
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) :
    IsUniformlyDiscreteLinearReachable A B =
      (∃ r : ℕ, ∀ k_i k_f : ℤ, k_i + (r : ℤ) ≤ k_f →
        IsDiscreteLinearSteerableBetween A B k_i k_f) := rfl

/-- Characterization of `Matrix.IsUniformlyDiscreteLinearReachable`. -/
theorem isUniformlyDiscreteLinearReachable_iff
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R} :
    IsUniformlyDiscreteLinearReachable A B ↔
      ∃ r : ℕ, ∀ k_i k_f : ℤ, k_i + (r : ℤ) ≤ k_f →
        IsDiscreteLinearSteerableBetween A B k_i k_f := Iff.rfl

/-- Pointwise reachability from every initial time $k_i \in \mathbb{Z}$ in some finite number
of steps $N \in \mathbb{N}$. -/
def IsDiscreteLinearReachable {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) : Prop :=
  ∀ k_i : ℤ, ∀ x_i x_f : n → R, ∃ N : ℕ, ∃ u : ℤ → m → R,
    discreteTimeVaryingRollout A B k_i x_i u N = x_f

/-- Definitional identity for `Matrix.IsDiscreteLinearReachable`. -/
theorem isDiscreteLinearReachable_def {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    (A : ℤ → Matrix n n R) (B : ℤ → Matrix n m R) :
    IsDiscreteLinearReachable A B =
      (∀ k_i : ℤ, ∀ x_i x_f : n → R, ∃ N : ℕ, ∃ u : ℤ → m → R,
        discreteTimeVaryingRollout A B k_i x_i u N = x_f) := rfl

/-- Characterization of `Matrix.IsDiscreteLinearReachable`. -/
theorem isDiscreteLinearReachable_iff {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R} :
    IsDiscreteLinearReachable A B ↔
      ∀ k_i : ℤ, ∀ x_i x_f : n → R, ∃ N : ℕ, ∃ u : ℤ → m → R,
        discreteTimeVaryingRollout A B k_i x_i u N = x_f := Iff.rfl

/-- Uniform finite-horizon discrete reachability implies pointwise discrete reachability. -/
theorem IsUniformlyDiscreteLinearReachable.isDiscreteLinearReachable
    {n m R : Type*} [Fintype n] [Fintype m] [Semiring R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R}
    (h : IsUniformlyDiscreteLinearReachable A B) : IsDiscreteLinearReachable A B := by
  obtain ⟨r, hr⟩ := h
  intro k_i x_i x_f
  obtain ⟨_, hsteer⟩ := hr k_i (k_i + (r : ℤ)) le_rfl
  obtain ⟨u, hu⟩ := hsteer x_i x_f
  refine ⟨r, u, ?_⟩
  simpa using hu

end TrajectoriesAndReachability

/-! ### 3. Adjacent-step annihilation criterion and 2-periodic witness -/

section AnnihilationAndWitness

/-- Under the adjacent-step annihilation condition $\forall k \in \mathbb{Z},\; A(k + 1) B(k) = 0$,
every zero-initial-state rollout of length $N \ge 1$ collapses to
$B(k_0 + N - 1)\,u(k_0 + N - 1)$. -/
theorem discreteTimeVaryingRollout_zero_of_mul_succ_eq_zero
    {n m R : Type*} [Fintype n] [Fintype m] [CommRing R]
    {A : ℤ → Matrix n n R} {B : ℤ → Matrix n m R}
    (hAB : ∀ k : ℤ, A (k + 1) * B k = 0)
    (k₀ : ℤ) (u : ℤ → m → R) {N : ℕ} (hN : 1 ≤ N) :
    discreteTimeVaryingRollout A B k₀ 0 u N = B (k₀ + (N : ℤ) - 1) *ᵥ u (k₀ + (N : ℤ) - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  clear hN
  induction d with
  | zero => simp
  | succ d ih =>
    rw [discreteTimeVaryingRollout_succ, ih, Matrix.mulVec_mulVec]
    have hzero : A (k₀ + ((d + 1 : ℕ) : ℤ)) * B (k₀ + ((d + 1 : ℕ) : ℤ) - 1) = 0 := by
      simpa [sub_add_cancel] using hAB (k₀ + ((d + 1 : ℕ) : ℤ) - 1)
    rw [hzero, Matrix.zero_mulVec, zero_add,
      show k₀ + ((d + 1 : ℕ) : ℤ) = k₀ + ((d + 1).succ : ℤ) - 1 by push_cast; ring]

/-- Adjacent-step annihilation obstruction: if $|m| < |n|$ and
$\forall k \in \mathbb{Z},\; A(k + 1) B(k) = 0$, then no time pair $(k_i, k_f)$ admits
state-to-state steering. -/
theorem not_isDiscreteLinearSteerableBetween_of_mul_succ_eq_zero
    {n m : Type*} [Fintype n] [Fintype m]
    {A : ℤ → Matrix n n ℝ} {B : ℤ → Matrix n m ℝ}
    (hmn : Fintype.card m < Fintype.card n) (hAB : ∀ k : ℤ, A (k + 1) * B k = 0)
    {k_i k_f : ℤ} :
    ¬ IsDiscreteLinearSteerableBetween A B k_i k_f := by
  rintro ⟨hk, hsteer⟩
  set N : ℕ := (k_f - k_i).toNat
  by_cases hN : N = 0
  · have hn_pos : 0 < Fintype.card n := by omega
    have : Nonempty n := Fintype.card_pos_iff.mp hn_pos
    obtain ⟨u, hu⟩ := hsteer 0 (fun _ ↦ 1)
    rw [hN, discreteTimeVaryingRollout_zero] at hu
    have h0 := congr_fun hu (Classical.arbitrary n)
    simp at h0
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN
    let M : Matrix n m ℝ := B (k_i + (N : ℤ) - 1)
    have hnot_surj : ¬ Function.Surjective M.mulVecLin := by
      intro hsurj
      have hle := M.mulVecLin.finrank_le_finrank_of_surjective hsurj
      simp only [Module.finrank_pi] at hle
      omega
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨x_f, hx_f⟩ := hnot_surj
    obtain ⟨u, hu⟩ := hsteer 0 x_f
    rw [discreteTimeVaryingRollout_zero_of_mul_succ_eq_zero hAB k_i u hN1] at hu
    exact hx_f (u (k_i + (N : ℤ) - 1)) hu

/-- Under $|m| < |n|$ and $\forall k \in \mathbb{Z},\; A(k + 1) B(k) = 0$, `(A, B)` is not
uniformly discretely linearly reachable. -/
theorem not_isUniformlyDiscreteLinearReachable_of_mul_succ_eq_zero
    {n m : Type*} [Fintype n] [Fintype m]
    {A : ℤ → Matrix n n ℝ} {B : ℤ → Matrix n m ℝ}
    (hmn : Fintype.card m < Fintype.card n) (hAB : ∀ k : ℤ, A (k + 1) * B k = 0) :
    ¬ IsUniformlyDiscreteLinearReachable A B := by
  rintro ⟨r, hr⟩
  exact not_isDiscreteLinearSteerableBetween_of_mul_succ_eq_zero hmn hAB (hr 0 r (by simp))

private def periodicAltA (k : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if k % 2 = 0 then
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  else
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

private def periodicAltB (k : ℤ) : Matrix (Fin 2) (Fin 1) ℝ :=
  if k % 2 = 0 then
    Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  else
    Matrix.of fun i _ ↦ if i = 0 then 1 else 0

private lemma periodicAltA_mul_periodicAltB (k : ℤ) :
    periodicAltA k * periodicAltB k = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    by_cases hk : k % 2 = 0 <;> simp [periodicAltA, periodicAltB, hk, Matrix.mul_apply]

private lemma periodicAltStep_even {k : ℤ} (hk : k % 2 = 0) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (periodicAltA k *ᵥ x + periodicAltB k *ᵥ u) 0 = x 0 ∧
      (periodicAltA k *ᵥ x + periodicAltB k *ᵥ u) 1 = u 0 := by
  simp [periodicAltA, periodicAltB, hk, Matrix.mulVec, dotProduct]

private lemma periodicAltStep_odd {k : ℤ} (hk : k % 2 ≠ 0) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) :
    (periodicAltA k *ᵥ x + periodicAltB k *ᵥ u) 0 = u 0 ∧
      (periodicAltA k *ᵥ x + periodicAltB k *ᵥ u) 1 = x 1 := by
  simp [periodicAltA, periodicAltB, hk, Matrix.mulVec, dotProduct]

private lemma periodicAlt_surjective (k : ℤ) :
    Function.Surjective
      (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦ periodicAltA k *ᵥ p.1 + periodicAltB k *ᵥ p.2) := by
  intro y
  by_cases hk : k % 2 = 0
  · refine ⟨(fun i ↦ if i = 0 then y 0 else 0, fun _ ↦ y 1), ?_⟩
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using (periodicAltStep_even hk (fun i ↦ if i = 0 then y 0 else 0) (fun _ ↦ y 1)).1
    · simpa using (periodicAltStep_even hk (fun i ↦ if i = 0 then y 0 else 0) (fun _ ↦ y 1)).2
  · refine ⟨(fun i ↦ if i = 1 then y 1 else 0, fun _ ↦ y 0), ?_⟩
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using (periodicAltStep_odd hk (fun i ↦ if i = 1 then y 1 else 0) (fun _ ↦ y 0)).1
    · simpa using (periodicAltStep_odd hk (fun i ↦ if i = 1 then y 1 else 0) (fun _ ↦ y 0)).2

private lemma periodicAlt_fromCols_rank (k : ℤ) :
    (Matrix.fromCols (periodicAltA k) (periodicAltB k)).rank = 2 := by
  have hsurj :
      Function.Surjective (Matrix.fromCols (periodicAltA k) (periodicAltB k)).mulVecLin := by
    intro y
    obtain ⟨⟨x, u⟩, hxu⟩ := periodicAlt_surjective k y
    refine ⟨Sum.elim x u, ?_⟩
    simpa [Matrix.fromCols_mulVec_sumElim] using hxu
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fin_fun]

private lemma periodicAlt_steerable_two (k_i k_f : ℤ) (hkf : k_i + 2 ≤ k_f) :
    IsDiscreteLinearSteerableBetween periodicAltA periodicAltB k_i k_f := by
  refine ⟨by omega, fun x_i x_f ↦ ?_⟩
  set N : ℕ := (k_f - k_i).toNat
  have hN : 2 ≤ N := by omega
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' hN
  let t : ℤ := k_i + (q : ℤ)
  by_cases ht : t % 2 = 0
  · have ht1 : (t + 1) % 2 ≠ 0 := by omega
    let u : ℤ → Fin 1 → ℝ := fun s _ ↦ if s = t then x_f 1 else x_f 0
    refine ⟨u, ?_⟩
    rw [hq, discreteTimeVaryingRollout_succ, discreteTimeVaryingRollout_succ]
    have htime0 : k_i + (q : ℤ) = t := rfl
    have htime1 : k_i + ((q + 1 : ℕ) : ℤ) = t + 1 := by push_cast; ring
    rw [htime0, htime1]
    set x_q := discreteTimeVaryingRollout periodicAltA periodicAltB k_i x_i u q
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [(periodicAltStep_odd ht1 _ (u (t + 1))).1]
      have hne : t + 1 ≠ t := by omega
      simp [u, hne]
    · rw [(periodicAltStep_odd ht1 _ (u (t + 1))).2, (periodicAltStep_even ht x_q (u t)).2]
      simp [u]
  · have ht1 : (t + 1) % 2 = 0 := by omega
    let u : ℤ → Fin 1 → ℝ := fun s _ ↦ if s = t then x_f 0 else x_f 1
    refine ⟨u, ?_⟩
    rw [hq, discreteTimeVaryingRollout_succ, discreteTimeVaryingRollout_succ]
    have htime0 : k_i + (q : ℤ) = t := rfl
    have htime1 : k_i + ((q + 1 : ℕ) : ℤ) = t + 1 := by push_cast; ring
    rw [htime0, htime1]
    set x_q := discreteTimeVaryingRollout periodicAltA periodicAltB k_i x_i u q
    ext i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [(periodicAltStep_even ht1 _ (u (t + 1))).1, (periodicAltStep_odd ht x_q (u t)).1]
      simp [u]
    · rw [(periodicAltStep_even ht1 _ (u (t + 1))).2]
      have hne : t + 1 ≠ t := by omega
      simp [u, hne]

/-- Separating time-varying witness showing that the same-step annihilation condition
$\forall k \in \mathbb{Z},\; A(k) B(k) = 0$ does not preclude submersivity of rank `2`,
`2`-step state-to-state steerability, or uniform finite-horizon reachability. -/
theorem exists_submersive_reachable_discreteTimeVarying_with_mul_eq_zero :
    ∃ (A : ℤ → Matrix (Fin 2) (Fin 2) ℝ) (B : ℤ → Matrix (Fin 2) (Fin 1) ℝ),
      (∀ k : ℤ, A k * B k = 0) ∧
      (∀ k : ℤ, Function.Surjective (fun p : (Fin 2 → ℝ) × (Fin 1 → ℝ) ↦
        A k *ᵥ p.1 + B k *ᵥ p.2)) ∧
      (∀ k : ℤ, (Matrix.fromCols (A k) (B k)).rank = 2) ∧
      (∀ k_i k_f : ℤ, k_i + 2 ≤ k_f → IsDiscreteLinearSteerableBetween A B k_i k_f) ∧
      IsUniformlyDiscreteLinearReachable A B ∧
      IsDiscreteLinearReachable A B := by
  have hunif : IsUniformlyDiscreteLinearReachable periodicAltA periodicAltB :=
    ⟨2, periodicAlt_steerable_two⟩
  exact ⟨periodicAltA, periodicAltB, periodicAltA_mul_periodicAltB, periodicAlt_surjective,
    periodicAlt_fromCols_rank, periodicAlt_steerable_two, hunif,
    hunif.isDiscreteLinearReachable⟩

end AnnihilationAndWitness

end Matrix
