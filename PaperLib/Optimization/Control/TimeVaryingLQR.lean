module

public import PaperLib.Optimization.Control.Riccati.TimeVarying

import Mathlib.Algebra.Order.Star.Real

/-!
# Finite-Horizon Linear Time-Varying LQR and Trajectory Tracking

Finite-horizon discrete-time linear time-varying (LTV) linear-quadratic regulation (LQR), backward
time-varying Riccati recursion, completion of squares, closed-loop optimal feedback control,
reference trajectory tracking, and one-indexed horizon bridges on canonical `Matrix` carriers over
$\mathbb{R}$, handling empty index types (`IsEmpty n`, `IsEmpty m`) uniformly without extra
hypotheses. Core LTV trajectories, costs, backward Riccati recursions, and dynamic programming are
factored onto the cross-term LTV LQR layer in `PaperLib.Optimization.Control.Riccati.TimeVarying`.

## Main declarations

- `Matrix.ltvTrajectory`, `Matrix.ltvTrajectory_def`, `Matrix.ltvTrajectory_zero`,
  `Matrix.ltvTrajectory_succ`, `Matrix.ltvTrajectory_add`, `Matrix.ltvTrajectory_smul`,
  `Matrix.ltvTrajectory_neg`, `Matrix.ltvTrajectory_sub`, `Matrix.ltvTrajectory_add_time`,
  `Matrix.ltvTrajectory_congr`, `Matrix.ltvTrajectory_const_eq_controlTrajectory`,
  `Matrix.ltvTrajectory_eq_of_rec`.
- `Matrix.ltvLqrCost`, `Matrix.ltvLqrCost_def`, `Matrix.ltvLqrCost_zero`,
  `Matrix.ltvLqrCost_succ`, `Matrix.ltvLqrCost_congr`,
  `Matrix.ltvLqrCost_const_eq_lqrFiniteCost`, `Matrix.ltvLqrCost_nonneg`.
- `Matrix.ltvRiccatiValue`, `Matrix.ltvRiccatiValue_def`, `Matrix.ltvRiccatiValue_self`,
  `Matrix.ltvRiccatiValue_lt`, `Matrix.ltvRiccatiValue_congr`,
  `Matrix.ltvRiccatiValue_const_eq_riccatiIter`, `Matrix.isSymm_ltvRiccatiValue`,
  `Matrix.posSemidef_ltvRiccatiValue`, `Matrix.ltvLqrGain`, `Matrix.ltvLqrGain_def`,
  `Matrix.ltvLqrGain_apply`, `Matrix.ltvLqrGain_const_eq_lqrGain`.
- `Matrix.ltvLqrCost_eq_completion_of_squares`, `Matrix.ltvLqrOptimalTrajectory`,
  `Matrix.ltvLqrOptimalControl`, `Matrix.ltvTrajectory_ltvLqrOptimalControl`,
  `Matrix.ltvLqrCost_ltvLqrOptimalControl`, `Matrix.ltvLqrCost_ltvLqrOptimalControl_le`,
  `Matrix.ltvLqrCost_eq_optimal_iff`.
- `Matrix.ltvLqrTrackingCost`, `Matrix.ltvLqrTrackingCost_eq_ltvLqrCost`,
  `Matrix.ltvLqrTrackingOptimalTrajectory`, `Matrix.ltvLqrTrackingOptimalControl`,
  `Matrix.ltvTrajectory_ltvLqrTrackingOptimalControl`,
  `Matrix.ltvLqrTrackingCost_ltvLqrTrackingOptimalControl`,
  `Matrix.ltvLqrTrackingCost_ltvLqrTrackingOptimalControl_le`,
  `Matrix.ltvLqrTrackingCost_eq_optimal_iff`.
- `Matrix.ltvLqrIcoTrackingCost`,
  `Matrix.ltvLqrTrackingCost_eq_init_add_ltvLqrIcoTrackingCost`,
  `Matrix.ltvLqrIcoTrackingCost_ltvLqrTrackingOptimalControl_le`,
  `Matrix.ltvLqrIcoTrackingCost_eq_optimal_iff`,
  `Matrix.ltvLqrShiftedCost_Ico_eq_ltvLqrCost`.

## References

* Jihoon Hong, Alice Chan, Qiyue Dai, Julian Skifstad, Glen Chou, *Activation Steering of Video
  Generation Models via Reduced-Order Linear Optimal Control*, arXiv:2606.04775 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Matrix

private lemma truncStageBlock_posSemidef {n m : Type*} [Finite n] [Finite m] [DecidableEq m]
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef) (t : ℕ) :
    (stageCostBlock (if t < H then Q t else 0) 0 (if t < H then R t else 1)).PosSemidef := by
  by_cases ht : t < H
  · simpa [ht] using posSemidef_stageCostBlock_zero_cross (hQ t ht) (hR t ht).posSemidef
  · simpa [ht] using posSemidef_stageCostBlock_zero_cross PosSemidef.zero PosDef.one.posSemidef

private lemma truncR_posDef {m : Type*} [DecidableEq m] {R : ℕ → Matrix m m ℝ} {H : ℕ}
    (hR : ∀ k < H, (R k).PosDef) (t : ℕ) :
    (if t < H then R t else (1 : Matrix m m ℝ)).PosDef := by
  by_cases ht : t < H
  · simp only [ht, ↓reduceIte]; exact hR t ht
  · simp only [ht, ↓reduceIte]; exact Matrix.PosDef.one

/-! ### Linear time-varying trajectories -/

section LTVTrajectory
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Discrete-time linear time-varying (LTV) state trajectory $x(k)$ starting at $x_0$ under
time-indexed state matrices $A_k \in M_n(\mathbb{R})$, input matrices $B_k \in
M_{n \times m}(\mathbb{R})$, and control sequence $u : \mathbb{N} \to \mathbb{R}^m$, defined by
$x(0) = x_0$ and $x(k + 1) = A_k x(k) + B_k u(k)$. -/
@[expose] def ltvTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) : ℕ → n → ℝ :=
  ltvControlTrajectory A B 0 x₀ u

/-- At time step $0$, `Matrix.ltvTrajectory A B x₀ u` equals the initial state $x_0$. -/
@[simp, grind =]
lemma ltvTrajectory_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    ltvTrajectory A B x₀ u 0 = x₀ := rfl

/-- One-step state transition equation for `Matrix.ltvTrajectory`:
$x(k + 1) = A_k x(k) + B_k u(k)$. -/
@[simp, grind =]
lemma ltvTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory A B x₀ u (k + 1) = A k *ᵥ ltvTrajectory A B x₀ u k + B k *ᵥ u k :=
  ltvControlTrajectory_succ_of_le A B (Nat.zero_le k) x₀ u

/-- Structural recursion characterization of `Matrix.ltvTrajectory`. -/
theorem ltvTrajectory_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    ltvTrajectory A B x₀ u = Nat.rec x₀ (fun k xk ↦ A k *ᵥ xk + B k *ᵥ u k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [ltvTrajectory_succ, ih]

/-- From zero initial state under zero control, `Matrix.ltvTrajectory` vanishes identically. -/
theorem ltvTrajectory_zero_init_zero_control (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (k : ℕ) :
    ltvTrajectory A B 0 0 k = 0 :=
  ltvControlTrajectory_zero_init_zero_control A B 0 k

/-- Joint additivity of `Matrix.ltvTrajectory` in the initial state and control sequence. -/
theorem ltvTrajectory_add (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ y₀ : n → ℝ)
    (u v : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory A B (x₀ + y₀) (u + v) k =
      ltvTrajectory A B x₀ u k + ltvTrajectory A B y₀ v k :=
  ltvControlTrajectory_add A B 0 x₀ y₀ u v k

/-- Joint scalar homogeneity of `Matrix.ltvTrajectory` in the initial state and control
sequence. -/
theorem ltvTrajectory_smul (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (c : ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory A B (c • x₀) (c • u) k = c • ltvTrajectory A B x₀ u k :=
  ltvControlTrajectory_smul A B 0 c x₀ u k

/-- Joint negation of `Matrix.ltvTrajectory` in the initial state and control sequence. -/
theorem ltvTrajectory_neg (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory A B (-x₀) (-u) k = -ltvTrajectory A B x₀ u k :=
  ltvControlTrajectory_neg A B 0 x₀ u k

/-- Joint subtraction of `Matrix.ltvTrajectory` in the initial state and control sequence. -/
theorem ltvTrajectory_sub (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ y₀ : n → ℝ)
    (u v : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory A B (x₀ - y₀) (u - v) k =
      ltvTrajectory A B x₀ u k - ltvTrajectory A B y₀ v k :=
  ltvControlTrajectory_sub A B 0 x₀ y₀ u v k

/-- Superposition decomposition of `Matrix.ltvTrajectory` into unforced response plus zero-state
forced response. -/
theorem ltvTrajectory_eq_zero_control_add_zero_init (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory A B x₀ u k = ltvTrajectory A B x₀ 0 k + ltvTrajectory A B 0 u k :=
  ltvControlTrajectory_eq_zero_control_add_zero_init A B 0 x₀ u k

/-- Time-shift semigroup law for `Matrix.ltvTrajectory` under shifted system matrices and
controls. -/
theorem ltvTrajectory_add_time (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) (N k : ℕ) :
    ltvTrajectory A B x₀ u (N + k) =
      ltvTrajectory (fun j ↦ A (N + j)) (fun j ↦ B (N + j)) (ltvTrajectory A B x₀ u N)
        (fun j ↦ u (N + j)) k :=
  ltvControlTrajectory_add_time A B x₀ u N k

/-- Locality (causality) of `Matrix.ltvTrajectory`: the state at step $N$ depends only on the
control inputs $u(0), \dots, u(N - 1)$. -/
theorem ltvTrajectory_congr {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {x₀ : n → ℝ}
    {u v : ℕ → m → ℝ} {N : ℕ} (huv : ∀ k < N, u k = v k) :
    ltvTrajectory A B x₀ u N = ltvTrajectory A B x₀ v N :=
  ltvControlTrajectory_congr fun k _ hk ↦ huv k hk

/-- Congruence of `Matrix.ltvTrajectory` under agreement of system matrices and controls on
`0 ≤ k < N`. -/
theorem ltvTrajectory_congr_sys {A₁ A₂ : ℕ → Matrix n n ℝ} {B₁ B₂ : ℕ → Matrix n m ℝ}
    {x₀ : n → ℝ} {u₁ u₂ : ℕ → m → ℝ} {N : ℕ}
    (hA : ∀ k < N, A₁ k = A₂ k) (hB : ∀ k < N, B₁ k = B₂ k) (hu : ∀ k < N, u₁ k = u₂ k) :
    ltvTrajectory A₁ B₁ x₀ u₁ N = ltvTrajectory A₂ B₂ x₀ u₂ N :=
  ltvControlTrajectory_congr_sys (fun k _ hk ↦ hA k hk) (fun k _ hk ↦ hB k hk)
    (fun k _ hk ↦ hu k hk)

/-- Specialization of `Matrix.ltvTrajectory` to time-invariant matrices $(A, B)$ recovers
`Matrix.controlTrajectory`. -/
theorem ltvTrajectory_const_eq_controlTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    ltvTrajectory (fun _ ↦ A) (fun _ ↦ B) x₀ u k = controlTrajectory A B x₀ u k :=
  congrFun (ltvControlTrajectory_const_eq A B x₀ u) k

/-- Any sequence $z$ satisfying the LTV recurrence $z_{k+1} = A_k z_k + B_k u_k$ for all $k < H$
agrees with `Matrix.ltvTrajectory A B (z 0) u k` for all $k \le H$. -/
theorem ltvTrajectory_eq_of_rec {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {u : ℕ → m → ℝ}
    {z : ℕ → n → ℝ} {H : ℕ} (hz : ∀ k < H, z (k + 1) = A k *ᵥ z k + B k *ᵥ u k) :
    ∀ k ≤ H, z k = ltvTrajectory A B (z 0) u k :=
  ltvControlTrajectory_eq_of_rec hz

end LTVTrajectory

/-! ### Finite-horizon LTV LQR cost, backward Riccati recursion, and gain -/

section LTVDefinitions
variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **$H$-step finite-horizon LTV LQR cost functional**
$J_H(x_0, u; Q_f) = \sum_{k=0}^{H-1} (x_k \cdot Q_k x_k + u(k) \cdot R_k u(k)) +
x_H \cdot Q_f x_H$. -/
@[expose] def ltvLqrCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  tvLqrFiniteCost A B Q (fun _ ↦ 0) R Qf 0 H x₀ u

/-- Definitional sum formula for `Matrix.ltvLqrCost`. -/
theorem ltvLqrCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R Qf H x₀ u =
      (∑ k ∈ Finset.range H,
          (ltvTrajectory A B x₀ u k ⬝ᵥ (Q k *ᵥ ltvTrajectory A B x₀ u k) +
            u k ⬝ᵥ (R k *ᵥ u k))) +
        ltvTrajectory A B x₀ u H ⬝ᵥ (Qf *ᵥ ltvTrajectory A B x₀ u H) := by
  simp only [ltvLqrCost, ltvTrajectory, tvLqrFiniteCost_def, Nat.Ico_zero_eq_range,
    stageQuadCost_zero_cross]

/-- At horizon $0$, `Matrix.ltvLqrCost` reduces to the terminal cost $x_0 \cdot (Q_f x_0)$. -/
@[simp, grind =]
lemma ltvLqrCost_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R Qf 0 x₀ u = x₀ ⬝ᵥ (Qf *ᵥ x₀) :=
  tvLqrFiniteCost_of_le A B Q (fun _ ↦ 0) R Qf le_rfl x₀ u

/-- One-step horizon extension formula for `Matrix.ltvLqrCost` at `H + 1`. -/
theorem ltvLqrCost_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R Qf (H + 1) x₀ u =
      (∑ k ∈ Finset.range H,
          (ltvTrajectory A B x₀ u k ⬝ᵥ (Q k *ᵥ ltvTrajectory A B x₀ u k) +
            u k ⬝ᵥ (R k *ᵥ u k))) +
        (ltvTrajectory A B x₀ u H ⬝ᵥ (Q H *ᵥ ltvTrajectory A B x₀ u H) +
          u H ⬝ᵥ (R H *ᵥ u H) +
          ltvTrajectory A B x₀ u (H + 1) ⬝ᵥ (Qf *ᵥ ltvTrajectory A B x₀ u (H + 1))) := by
  rw [ltvLqrCost_def, Finset.sum_range_succ, add_assoc]

/-- Locality of `Matrix.ltvLqrCost`: two controls agreeing on $0 \le k < H$ yield the same
cost. -/
theorem ltvLqrCost_congr {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ} {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ} {x₀ : n → ℝ} {u v : ℕ → m → ℝ}
    (huv : ∀ k < H, u k = v k) :
    ltvLqrCost A B Q R Qf H x₀ u = ltvLqrCost A B Q R Qf H x₀ v :=
  tvLqrFiniteCost_congr fun k _ hk ↦ huv k hk

/-- Specialization of `Matrix.ltvLqrCost` to time-invariant data recovers
`Matrix.lqrFiniteCost`. -/
theorem ltvLqrCost_const_eq_lqrFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    ltvLqrCost (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) Qf H x₀ u =
      lqrFiniteCost A B Q R Qf H x₀ u :=
  tvLqrFiniteCost_const_zero_cross_eq A B Q R Qf H x₀ u

/-- Nonnegativity of `Matrix.ltvLqrCost` when $Q_k \succeq 0$, $R_k \succeq 0$ for all $k < H$,
and $Q_f \succeq 0$. -/
theorem ltvLqrCost_nonneg (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosSemidef) (hQf : Qf.PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    0 ≤ ltvLqrCost A B Q R Qf H x₀ u :=
  tvLqrFiniteCost_nonneg A B
    (fun k _ hk ↦ posSemidef_stageCostBlock_zero_cross (hQ k hk) (hR k hk)) hQf x₀ u

section RiccatiAndGain
variable [DecidableEq m]

/-- **Backward LTV Riccati value recursion** $P_k$ initialized at terminal matrix $P_H = Q_f$,
defined by applying $(H - k)$ backward steps of `Matrix.riccatiStep` from $Q_f$. -/
@[expose] noncomputable def ltvRiccatiValue (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    Matrix n n ℝ :=
  tvRiccatiMatrix A B Q (fun _ ↦ 0) R Qf H k

/-- Terminal boundary value of `Matrix.ltvRiccatiValue`: for $H \le k$, $P_k = Q_f$. -/
@[simp, grind =]
lemma ltvRiccatiValue_self (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) {H k : ℕ}
    (hk : H ≤ k) :
    ltvRiccatiValue A B Q R Qf H k = Qf :=
  tvRiccatiMatrix_of_le A B Q (fun _ ↦ 0) R Qf hk

/-- One-step backward recursion for `Matrix.ltvRiccatiValue`: for $k < H$,
$P_k = \mathcal{T}_{A_k, B_k, Q_k, R_k}(P_{k + 1})$. -/
theorem ltvRiccatiValue_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) {H k : ℕ}
    (hk : k < H) :
    ltvRiccatiValue A B Q R Qf H k =
      riccatiStep (A k) (B k) (Q k) (R k) (ltvRiccatiValue A B Q R Qf H (k + 1)) := by
  rw [ltvRiccatiValue, ltvRiccatiValue, tvRiccatiMatrix_of_lt A B Q (fun _ ↦ 0) R Qf hk,
    tvRiccatiStep_zero_cross]

/-- Structural recursion characterization of `Matrix.ltvRiccatiValue`. -/
theorem ltvRiccatiValue_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    ltvRiccatiValue A B Q R Qf H k =
      Nat.rec Qf
        (fun j Pj ↦
          riccatiStep (A (H - 1 - j)) (B (H - 1 - j)) (Q (H - 1 - j)) (R (H - 1 - j)) Pj)
        (H - k) := by
  suffices ∀ d k, H - k = d → ltvRiccatiValue A B Q R Qf H k =
      Nat.rec Qf
        (fun j Pj ↦
          riccatiStep (A (H - 1 - j)) (B (H - 1 - j)) (Q (H - 1 - j)) (R (H - 1 - j)) Pj) d from
    this (H - k) k rfl
  intro d; induction d with
  | zero =>
    intro k hk; exact ltvRiccatiValue_self A B Q R Qf (Nat.sub_eq_zero_iff_le.mp hk)
  | succ d ih =>
    intro k hk; have hkH : k < H := by omega
    rw [ltvRiccatiValue_lt A B Q R Qf hkH, ih (k + 1) (by omega)]
    change riccatiStep (A k) (B k) (Q k) (R k) _ =
      riccatiStep (A (H - 1 - d)) (B (H - 1 - d)) (Q (H - 1 - d)) (R (H - 1 - d)) _
    rw [show H - 1 - d = k by omega]

/-- Congruence of `Matrix.ltvRiccatiValue` at step $k$: $P_k$ depends only on the system and cost
matrices on $k \le j < H$. -/
theorem ltvRiccatiValue_congr {A₁ A₂ : ℕ → Matrix n n ℝ} {B₁ B₂ : ℕ → Matrix n m ℝ}
    {Q₁ Q₂ : ℕ → Matrix n n ℝ} {R₁ R₂ : ℕ → Matrix m m ℝ} (Qf : Matrix n n ℝ) {H k : ℕ}
    (hA : ∀ j, k ≤ j → j < H → A₁ j = A₂ j) (hB : ∀ j, k ≤ j → j < H → B₁ j = B₂ j)
    (hQ : ∀ j, k ≤ j → j < H → Q₁ j = Q₂ j) (hR : ∀ j, k ≤ j → j < H → R₁ j = R₂ j) :
    ltvRiccatiValue A₁ B₁ Q₁ R₁ Qf H k = ltvRiccatiValue A₂ B₂ Q₂ R₂ Qf H k :=
  tvRiccatiMatrix_congr Qf hA hB hQ (fun _ _ _ ↦ rfl) hR

/-- Specialization of `Matrix.ltvRiccatiValue` to time-invariant data recovers
`Matrix.riccatiIter` at step $H - k$. -/
theorem ltvRiccatiValue_const_eq_riccatiIter (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    ltvRiccatiValue (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) Qf H k =
      riccatiIter A B Q R Qf (H - k) := by
  rw [ltvRiccatiValue_def]
  induction H - k with
  | zero => rfl
  | succ d ih => exact congrArg (riccatiStep A B Q R) ih

/-- Symmetry of every backward LTV Riccati matrix `Matrix.ltvRiccatiValue` when all stage and
terminal weight matrices are symmetric. -/
theorem isSymm_ltvRiccatiValue (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).IsSymm) (hR : ∀ k < H, (R k).IsSymm) (hQf : Qf.IsSymm) (k : ℕ) :
    (ltvRiccatiValue A B Q R Qf H k).IsSymm :=
  isSymm_tvRiccatiMatrix A B (fun _ ↦ 0) hQ hR hQf k

private lemma ltvRiccatiValue_eq_trunc (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    ltvRiccatiValue A B Q R Qf H k =
      tvRiccatiMatrix A B (fun j ↦ if j < H then Q j else 0) (fun _ ↦ 0)
        (fun j ↦ if j < H then R j else 1) Qf H k :=
  tvRiccatiMatrix_congr Qf (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun j _ hj ↦ by simp [hj]) (fun _ _ _ ↦ rfl) (fun j _ hj ↦ by simp [hj])

/-- Positive semidefiniteness of every backward LTV Riccati matrix `Matrix.ltvRiccatiValue` when
$Q_k \succeq 0$ and $R_k \succ 0$ for $k < H$, and $Q_f \succeq 0$. -/
theorem posSemidef_ltvRiccatiValue (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef)
    (k : ℕ) :
    (ltvRiccatiValue A B Q R Qf H k).PosSemidef := by
  rw [ltvRiccatiValue_eq_trunc]
  exact posSemidef_tvRiccatiMatrix A B _ _ _ Qf (truncStageBlock_posSemidef hQ hR)
    (truncR_posDef hR) hQf H k

/-- Time-varying Kalman–LQR feedback gain $K_k = K^\star(A_k, B_k, R_k, P_{k+1})$. -/
@[expose] noncomputable def ltvLqrGain (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    Matrix m n ℝ :=
  -tvLqrGain (A k) (B k) 0 (R k) (ltvRiccatiValue A B Q R Qf H (k + 1))

/-- Definitional formula for `Matrix.ltvLqrGain`. -/
theorem ltvLqrGain_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    ltvLqrGain A B Q R Qf H k =
      lqrGain (A k) (B k) (R k) (ltvRiccatiValue A B Q R Qf H (k + 1)) := by
  rw [ltvLqrGain, tvLqrGain_zero_cross, neg_neg]

/-- Entrywise evaluation of `Matrix.ltvLqrGain`. -/
@[simp, grind =]
lemma ltvLqrGain_apply (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ)
    (i : m) (j : n) :
    ltvLqrGain A B Q R Qf H k i j =
      ((lqrControlHessian (B k) (R k) (ltvRiccatiValue A B Q R Qf H (k + 1)))⁻¹ *
        ((B k)ᵀ * ltvRiccatiValue A B Q R Qf H (k + 1) * A k)) i j := by
  rw [ltvLqrGain_def, lqrGain_def]

/-- Specialization of `Matrix.ltvLqrGain` to time-invariant data recovers `Matrix.lqrGain` at the
shifted backward iterate `riccatiIter A B Q R Qf (H - (k + 1))`. -/
theorem ltvLqrGain_const_eq_lqrGain (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    ltvLqrGain (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ R) Qf H k =
      lqrGain A B R (riccatiIter A B Q R Qf (H - (k + 1))) := by
  rw [ltvLqrGain_def, ltvRiccatiValue_const_eq_riccatiIter]

/-- Positive definiteness of the time-varying control Hessian $S_k = R_k + B_k^\top P_{k+1} B_k$
for $k < H$. -/
theorem posDef_lqrControlHessian_ltvRiccatiValue (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    {Qf : Matrix n n ℝ} {H k : ℕ} (hk : k < H) (hQ : ∀ j < H, (Q j).PosSemidef)
    (hR : ∀ j < H, (R j).PosDef) (hQf : Qf.PosSemidef) :
    (lqrControlHessian (B k) (R k) (ltvRiccatiValue A B Q R Qf H (k + 1))).PosDef :=
  posDef_lqrControlHessian (B k) (hR k hk) (posSemidef_ltvRiccatiValue A B hQ hR hQf (k + 1))

end RiccatiAndGain

end LTVDefinitions

/-! ### Completion of squares, optimal control, global optimality, and uniqueness -/

section LTVDynamicProgramming
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

private lemma tvLqrOptimalControl_eq_trunc (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) :
    tvLqrOptimalControl A B Q (fun _ ↦ 0) R Qf 0 H x₀ =
      tvLqrOptimalControl A B (fun j ↦ if j < H then Q j else 0) (fun _ ↦ 0)
        (fun j ↦ if j < H then R j else 1) Qf 0 H x₀ := by
  let Q' : ℕ → Matrix n n ℝ := fun j ↦ if j < H then Q j else 0
  let R' : ℕ → Matrix m m ℝ := fun j ↦ if j < H then R j else 1
  have hS : ∀ k, tvRiccatiMatrix A B Q (fun _ ↦ 0) R Qf H k =
      tvRiccatiMatrix A B Q' (fun _ ↦ 0) R' Qf H k := fun k ↦
    ltvRiccatiValue_eq_trunc A B Q R Qf H k
  have htraj : ∀ k ≤ H,
      tvLqrOptimalTrajectory A B Q (fun _ ↦ 0) R Qf 0 H x₀ k =
        tvLqrOptimalTrajectory A B Q' (fun _ ↦ 0) R' Qf 0 H x₀ k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      have hkH : k < H := Nat.lt_of_succ_le hk
      rw [tvLqrOptimalTrajectory_succ, tvLqrOptimalTrajectory_succ]
      simp only [Nat.not_lt_zero, ↓reduceIte, hkH, ih hkH.le, hS (k + 1)]
      simp only [R', hkH, ↓reduceIte]
  funext k
  rw [tvLqrOptimalControl_def, tvLqrOptimalControl_def]
  by_cases hk : 0 ≤ k ∧ k < H
  · simp only [hk, and_self, ↓reduceIte, htraj k hk.2.le, hS (k + 1), Q', R']
  · simp only [hk, ↓reduceIte]

private lemma ltvLqrCost_eq_trunc (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R Qf H x₀ u =
      tvLqrFiniteCost A B (fun j ↦ if j < H then Q j else 0) (fun _ ↦ 0)
        (fun j ↦ if j < H then R j else 1) Qf 0 H x₀ u := by
  simp only [ltvLqrCost, tvLqrFiniteCost_def, stageQuadCost_zero_cross]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkH : k < H := (Finset.mem_Ico.mp hk).2
  simp [hkH]

/-- **Finite-horizon LTV LQR completion-of-squares identity**: for any horizon $H$, initial
state $x_0$, and control sequence $u$, $J_H(x_0, u; Q_f)$ equals $x_0 \cdot (P_0 x_0)$ plus the
sum of stage-wise quadratic control-deviation penalties over $0 \le k < H$. -/
theorem ltvLqrCost_eq_completion_of_squares (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R Qf H x₀ u =
      x₀ ⬝ᵥ (ltvRiccatiValue A B Q R Qf H 0 *ᵥ x₀) +
        ∑ k ∈ Finset.range H,
          (u k + ltvLqrGain A B Q R Qf H k *ᵥ ltvTrajectory A B x₀ u k) ⬝ᵥ
            (lqrControlHessian (B k) (R k) (ltvRiccatiValue A B Q R Qf H (k + 1)) *ᵥ
              (u k + ltvLqrGain A B Q R Qf H k *ᵥ ltvTrajectory A B x₀ u k)) := by
  let Q' : ℕ → Matrix n n ℝ := fun j ↦ if j < H then Q j else 0
  let R' : ℕ → Matrix m m ℝ := fun j ↦ if j < H then R j else 1
  rw [ltvLqrCost_eq_trunc, tvLqrFiniteCost_eq_completion_of_squares A B Q' (fun _ ↦ 0) R' Qf
    (truncStageBlock_posSemidef hQ hR) (truncR_posDef hR) hQf (Nat.zero_le H) x₀ u,
    ← ltvRiccatiValue_eq_trunc, Nat.Ico_zero_eq_range]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkH : k < H := Finset.mem_range.mp hk
  have hK : -tvLqrGain (A k) (B k) 0 (R' k) (tvRiccatiMatrix A B Q' (fun _ ↦ 0) R' Qf H (k + 1)) =
      ltvLqrGain A B Q R Qf H k := by
    rw [ltvLqrGain, ← ltvRiccatiValue_eq_trunc]; simp [R', hkH]
  have hH : tvLqrControlHessian (B k) (R' k)
        (tvRiccatiMatrix A B Q' (fun _ ↦ 0) R' Qf H (k + 1)) =
      lqrControlHessian (B k) (R k) (ltvRiccatiValue A B Q R Qf H (k + 1)) := by
    rw [← ltvRiccatiValue_eq_trunc]; simp [tvLqrControlHessian_def, lqrControlHessian_def, R', hkH]
  rw [hH, ← hK, neg_mulVec, sub_eq_add_neg]; rfl

/-- Optimal finite-horizon LTV closed-loop state trajectory $x^\star_k$ for horizon $H$, evolving
under feedback $-K_k x^\star_k$ for $k < H$ and free dynamics $A_k x^\star_k$ for $k \ge H$. -/
@[expose] noncomputable def ltvLqrOptimalTrajectory (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) :
    ℕ → n → ℝ :=
  tvLqrOptimalTrajectory A B Q (fun _ ↦ 0) R Qf 0 H x₀

/-- At time step $0$, `Matrix.ltvLqrOptimalTrajectory` equals the initial state $x_0$. -/
@[simp, grind =]
lemma ltvLqrOptimalTrajectory_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) :
    ltvLqrOptimalTrajectory A B Q R Qf H x₀ 0 = x₀ := rfl

/-- One-step recursion for `Matrix.ltvLqrOptimalTrajectory` at step $k + 1$. -/
@[simp, grind =]
lemma ltvLqrOptimalTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    (k : ℕ) :
    ltvLqrOptimalTrajectory A B Q R Qf H x₀ (k + 1) =
      if k < H then
        A k *ᵥ ltvLqrOptimalTrajectory A B Q R Qf H x₀ k +
          B k *ᵥ (-(ltvLqrGain A B Q R Qf H k *ᵥ
            ltvLqrOptimalTrajectory A B Q R Qf H x₀ k))
      else A k *ᵥ ltvLqrOptimalTrajectory A B Q R Qf H x₀ k := by
  rw [ltvLqrOptimalTrajectory, tvLqrOptimalTrajectory_succ]
  simp only [Nat.not_lt_zero, ↓reduceIte, ltvLqrGain, ltvRiccatiValue]
  by_cases hk : k < H
  · simp [hk, add_mulVec, mulVec_mulVec, mulVec_neg, neg_mulVec]
  · simp [hk]

/-- Structural recursion characterization of `Matrix.ltvLqrOptimalTrajectory`. -/
theorem ltvLqrOptimalTrajectory_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) :
    ltvLqrOptimalTrajectory A B Q R Qf H x₀ =
      Nat.rec x₀ (fun k xk ↦
        if k < H then A k *ᵥ xk + B k *ᵥ (-(ltvLqrGain A B Q R Qf H k *ᵥ xk))
        else A k *ᵥ xk) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => rw [ltvLqrOptimalTrajectory_succ, ih]

/-- Optimal finite-horizon LTV closed-loop control sequence $u^\star(k) = -K_k x^\star_k$ for
$k < H$ and $0$ for $k \ge H$. -/
@[expose] noncomputable def ltvLqrOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    (k : ℕ) : m → ℝ :=
  tvLqrOptimalControl A B Q (fun _ ↦ 0) R Qf 0 H x₀ k

/-- Definitional piecewise formula for `Matrix.ltvLqrOptimalControl`. -/
theorem ltvLqrOptimalControl_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    (k : ℕ) :
    ltvLqrOptimalControl A B Q R Qf H x₀ k =
      if k < H then -(ltvLqrGain A B Q R Qf H k *ᵥ ltvLqrOptimalTrajectory A B Q R Qf H x₀ k)
      else 0 := by
  simp only [ltvLqrOptimalControl, tvLqrOptimalControl_def, Nat.zero_le, true_and, ltvLqrGain,
    ltvRiccatiValue, ltvLqrOptimalTrajectory, neg_mulVec, neg_neg]

/-- For $k < H$, `Matrix.ltvLqrOptimalControl` applies the backward-Riccati feedback gain $-K_k$
to `Matrix.ltvLqrOptimalTrajectory` at step $k$. -/
@[simp, grind =]
lemma ltvLqrOptimalControl_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    {k : ℕ} (hk : k < H) :
    ltvLqrOptimalControl A B Q R Qf H x₀ k =
      -(ltvLqrGain A B Q R Qf H k *ᵥ ltvLqrOptimalTrajectory A B Q R Qf H x₀ k) := by
  simp [ltvLqrOptimalControl_def, hk]

/-- For $k \ge H$, `Matrix.ltvLqrOptimalControl` vanishes. -/
@[simp, grind =]
lemma ltvLqrOptimalControl_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    {k : ℕ} (hk : H ≤ k) :
    ltvLqrOptimalControl A B Q R Qf H x₀ k = 0 := by
  simp [ltvLqrOptimalControl_def, not_lt_of_ge hk]

/-- For every step $k \in \mathbb{N}$, the LTV state trajectory generated by
`Matrix.ltvLqrOptimalControl` equals `Matrix.ltvLqrOptimalTrajectory`. -/
theorem ltvTrajectory_ltvLqrOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ)
    (k : ℕ) :
    ltvTrajectory A B x₀ (ltvLqrOptimalControl A B Q R Qf H x₀) k =
      ltvLqrOptimalTrajectory A B Q R Qf H x₀ k :=
  ltvControlTrajectory_tvLqrOptimalControl A B Q (fun _ ↦ 0) R Qf 0 H x₀ k

private lemma ltvLqrOptimalControl_eq_tv (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ) (x₀ : n → ℝ) :
    ltvLqrOptimalControl A B Q R Qf H x₀ = tvLqrOptimalControl A B Q (fun _ ↦ 0) R Qf 0 H x₀ :=
  rfl

/-- The $H$-step LTV LQR cost of `Matrix.ltvLqrOptimalControl` equals $x_0 \cdot (P_0 x_0)$. -/
theorem ltvLqrCost_ltvLqrOptimalControl (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : n → ℝ) :
    ltvLqrCost A B Q R Qf H x₀ (ltvLqrOptimalControl A B Q R Qf H x₀) =
      x₀ ⬝ᵥ (ltvRiccatiValue A B Q R Qf H 0 *ᵥ x₀) := by
  let Q' : ℕ → Matrix n n ℝ := fun j ↦ if j < H then Q j else 0
  let R' : ℕ → Matrix m m ℝ := fun j ↦ if j < H then R j else 1
  rw [ltvLqrCost_eq_trunc, ltvLqrOptimalControl_eq_tv, tvLqrOptimalControl_eq_trunc,
    tvLqrFiniteCost_lqrOptimalControl A B Q' (fun _ ↦ 0) R' Qf
      (truncStageBlock_posSemidef hQ hR) (truncR_posDef hR) hQf (Nat.zero_le H) x₀,
    ← ltvRiccatiValue_eq_trunc]

/-- **Global optimality of finite-horizon LTV LQR feedback**: for every control sequence $u$,
$J_H(x_0, u^\star; Q_f) \le J_H(x_0, u; Q_f)$. -/
theorem ltvLqrCost_ltvLqrOptimalControl_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R Qf H x₀ (ltvLqrOptimalControl A B Q R Qf H x₀) ≤
      ltvLqrCost A B Q R Qf H x₀ u := by
  let Q' : ℕ → Matrix n n ℝ := fun j ↦ if j < H then Q j else 0
  let R' : ℕ → Matrix m m ℝ := fun j ↦ if j < H then R j else 1
  rw [ltvLqrCost_eq_trunc, ltvLqrCost_eq_trunc, ltvLqrOptimalControl_eq_tv,
    tvLqrOptimalControl_eq_trunc]
  exact tvLqrFiniteCost_lqrOptimalControl_le A B Q' (fun _ ↦ 0) R' Qf
    (truncStageBlock_posSemidef hQ hR) (truncR_posDef hR) hQf (Nat.zero_le H) x₀ u

/-- **Uniqueness of the finite-horizon LTV LQR optimal control**:
$J_H(x_0, u; Q_f) = J_H(x_0, u^\star; Q_f)$ if and only if $u(k) = u^\star(k)$ for all
$0 \le k < H$. -/
theorem ltvLqrCost_eq_optimal_iff (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef)
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrCost A B Q R Qf H x₀ u =
        ltvLqrCost A B Q R Qf H x₀ (ltvLqrOptimalControl A B Q R Qf H x₀) ↔
      ∀ k < H, u k = ltvLqrOptimalControl A B Q R Qf H x₀ k := by
  let Q' : ℕ → Matrix n n ℝ := fun j ↦ if j < H then Q j else 0
  let R' : ℕ → Matrix m m ℝ := fun j ↦ if j < H then R j else 1
  rw [ltvLqrCost_eq_trunc, ltvLqrCost_eq_trunc, ltvLqrOptimalControl_eq_tv,
    tvLqrOptimalControl_eq_trunc, tvLqrFiniteCost_eq_optimal_iff A B Q' (fun _ ↦ 0) R' Qf
      (truncStageBlock_posSemidef hQ hR) (truncR_posDef hR) hQf (Nat.zero_le H) x₀ u]
  simp only [Q', R', Nat.zero_le, forall_true_left, ← tvLqrOptimalControl_eq_trunc]

end LTVDynamicProgramming

/-! ### Reference trajectory tracking and 1-indexed horizon bridges -/

section LTVTrajectoryTracking
variable {n m : Type*} [Fintype n] [Fintype m]

/-- Finite-horizon LTV quadratic **trajectory tracking cost** around reference states
$\bar{z} : \mathbb{N} \to \mathbb{R}^n$ and reference controls
$\bar{u} : \mathbb{N} \to \mathbb{R}^m$:
$J_H^{\mathrm{trk}}(z_0, u; \bar{z}, \bar{u}) = \sum_{k=0}^{H-1}
\bigl((z_k - \bar{z}_k) \cdot Q_k (z_k - \bar{z}_k) +
(u(k) - \bar{u}(k)) \cdot R_k (u(k) - \bar{u}(k))\bigr) +
(z_H - \bar{z}_H) \cdot Q_f (z_H - \bar{z}_H)$. -/
@[expose] def ltvLqrTrackingCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ Finset.range H,
      ((ltvTrajectory A B z₀ u k - zBar k) ⬝ᵥ
          (Q k *ᵥ (ltvTrajectory A B z₀ u k - zBar k)) +
        (u k - uBar k) ⬝ᵥ (R k *ᵥ (u k - uBar k)))) +
    (ltvTrajectory A B z₀ u H - zBar H) ⬝ᵥ
      (Qf *ᵥ (ltvTrajectory A B z₀ u H - zBar H))

/-- Definitional sum formula for `Matrix.ltvLqrTrackingCost`. -/
theorem ltvLqrTrackingCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar u =
      (∑ k ∈ Finset.range H,
          ((ltvTrajectory A B z₀ u k - zBar k) ⬝ᵥ
              (Q k *ᵥ (ltvTrajectory A B z₀ u k - zBar k)) +
            (u k - uBar k) ⬝ᵥ (R k *ᵥ (u k - uBar k)))) +
        (ltvTrajectory A B z₀ u H - zBar H) ⬝ᵥ
          (Qf *ᵥ (ltvTrajectory A B z₀ u H - zBar H)) := rfl

/-- At horizon $0$, `Matrix.ltvLqrTrackingCost` reduces to the terminal tracking penalty. -/
@[simp, grind =]
lemma ltvLqrTrackingCost_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrTrackingCost A B Q R Qf 0 z₀ zBar uBar u =
      (z₀ - zBar 0) ⬝ᵥ (Qf *ᵥ (z₀ - zBar 0)) := by
  simp [ltvLqrTrackingCost]

/-- Zero-reference specialization of `Matrix.ltvLqrTrackingCost` recovers `Matrix.ltvLqrCost`. -/
theorem ltvLqrTrackingCost_zero_ref (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrTrackingCost A B Q R Qf H z₀ 0 0 u = ltvLqrCost A B Q R Qf H z₀ u := by
  simp [ltvLqrTrackingCost_def, ltvLqrCost_def]

/-- **Reference error reduction**: whenever $(\bar{z}, \bar{u})$ satisfies the LTV dynamics
$\bar{z}_{k+1} = A_k \bar{z}_k + B_k \bar{u}_k$ for all $k < H$, the tracking cost equals the
regulation cost `Matrix.ltvLqrCost` evaluated on the initial deviation $z_0 - \bar{z}_0$ and
control deviation $u - \bar{u}$. -/
theorem ltvLqrTrackingCost_eq_ltvLqrCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) {H : ℕ}
    (z₀ : n → ℝ) {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) (u : ℕ → m → ℝ) :
    ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar u =
      ltvLqrCost A B Q R Qf H (z₀ - zBar 0) (fun k ↦ u k - uBar k) := by
  have href : ∀ k ≤ H, zBar k = ltvTrajectory A B (zBar 0) uBar k :=
    ltvTrajectory_eq_of_rec hzBar
  have hdiff : ∀ k ≤ H,
      ltvTrajectory A B z₀ u k - zBar k =
        ltvTrajectory A B (z₀ - zBar 0) (fun j ↦ u j - uBar j) k := fun k hk ↦ by
    rw [href k hk, ← ltvTrajectory_sub]
    rfl
  rw [ltvLqrTrackingCost_def, ltvLqrCost_def, hdiff H le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hdiff k (Finset.mem_range.mp hk).le]

section TrackingDP
variable [DecidableEq m]

/-- Optimal finite-horizon LTV closed-loop tracking state trajectory $z^\star_k$ for reference
$(\bar{z}, \bar{u})$, applying feedback $\bar{u}(k) - K_k (z^\star_k - \bar{z}_k)$ for $k < H$
and reference input $\bar{u}(k)$ for $k \ge H$. -/
@[expose] noncomputable def ltvLqrTrackingOptimalTrajectory (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Qf : Matrix n n ℝ) (H : ℕ) (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) :
    ℕ → n → ℝ
  | 0 => z₀
  | k + 1 =>
      let zk := ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k
      if k < H then
        A k *ᵥ zk + B k *ᵥ (uBar k - ltvLqrGain A B Q R Qf H k *ᵥ (zk - zBar k))
      else A k *ᵥ zk + B k *ᵥ uBar k

/-- Structural recursion characterization of `Matrix.ltvLqrTrackingOptimalTrajectory`. -/
theorem ltvLqrTrackingOptimalTrajectory_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) :
    ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar =
      Nat.rec z₀ (fun k zk ↦
        if k < H then
          A k *ᵥ zk + B k *ᵥ (uBar k - ltvLqrGain A B Q R Qf H k *ᵥ (zk - zBar k))
        else A k *ᵥ zk + B k *ᵥ uBar k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change (if k < H then
        A k *ᵥ ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k +
          B k *ᵥ (uBar k - ltvLqrGain A B Q R Qf H k *ᵥ
            (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k))
      else
        A k *ᵥ ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k +
          B k *ᵥ uBar k) = _
    rw [ih]

/-- At time step $0$, `Matrix.ltvLqrTrackingOptimalTrajectory` equals $z_0$. -/
@[simp, grind =]
lemma ltvLqrTrackingOptimalTrajectory_zero (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) :
    ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar 0 = z₀ := rfl

/-- One-step recursion for `Matrix.ltvLqrTrackingOptimalTrajectory`. -/
@[simp, grind =]
lemma ltvLqrTrackingOptimalTrajectory_succ (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (k : ℕ) :
    ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar (k + 1) =
      if k < H then
        A k *ᵥ ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k +
          B k *ᵥ (uBar k - ltvLqrGain A B Q R Qf H k *ᵥ
            (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k))
      else
        A k *ᵥ ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k +
          B k *ᵥ uBar k := rfl

/-- Optimal finite-horizon LTV closed-loop tracking control sequence
$u^\star_{\mathrm{trk}}(k) = \bar{u}(k) - K_k (z^\star_k - \bar{z}_k)$ for $k < H$ and
$\bar{u}(k)$ for $k \ge H$. -/
@[expose] noncomputable def ltvLqrTrackingOptimalControl (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (k : ℕ) : m → ℝ :=
  if k < H then
    uBar k - ltvLqrGain A B Q R Qf H k *ᵥ
      (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k)
  else uBar k

/-- Definitional piecewise formula for `Matrix.ltvLqrTrackingOptimalControl`. -/
theorem ltvLqrTrackingOptimalControl_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (k : ℕ) :
    ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar k =
      if k < H then
        uBar k - ltvLqrGain A B Q R Qf H k *ᵥ
          (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k)
      else uBar k := rfl

/-- For $k < H$, `Matrix.ltvLqrTrackingOptimalControl` evaluates the affine tracking feedback law
$\bar{u}(k) - K_k (z^\star_k - \bar{z}_k)$. -/
@[simp, grind =]
lemma ltvLqrTrackingOptimalControl_of_lt (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) {k : ℕ} (hk : k < H) :
    ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar k =
      uBar k - ltvLqrGain A B Q R Qf H k *ᵥ
        (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k) := by
  simp [ltvLqrTrackingOptimalControl, hk]

/-- For $k \ge H$, `Matrix.ltvLqrTrackingOptimalControl` equals the reference input $\bar{u}(k)$. -/
@[simp, grind =]
lemma ltvLqrTrackingOptimalControl_of_le (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) {k : ℕ} (hk : H ≤ k) :
    ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar k = uBar k := by
  simp [ltvLqrTrackingOptimalControl, not_lt_of_ge hk]

/-- For every $k \in \mathbb{N}$, the LTV state trajectory generated by
`Matrix.ltvLqrTrackingOptimalControl` equals `Matrix.ltvLqrTrackingOptimalTrajectory`. -/
theorem ltvTrajectory_ltvLqrTrackingOptimalControl (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Qf : Matrix n n ℝ) (H : ℕ) (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    (k : ℕ) :
    ltvTrajectory A B z₀ (ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar) k =
      ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ltvTrajectory_succ, ih, ltvLqrTrackingOptimalTrajectory_succ]
    by_cases hk : k < H <;> simp [hk, not_lt.mp]

/-- Along a feasible reference trajectory $(\bar{z}, \bar{u})$, the tracking deviation
$z^\star_k - \bar{z}_k$ for $k \le H$ equals the regulation optimal trajectory from $z_0 -
\bar{z}_0$. -/
theorem ltvLqrTrackingOptimalTrajectory_sub_ref (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) {H : ℕ}
    (z₀ : n → ℝ) {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) :
    ∀ k ≤ H,
      ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k =
        ltvLqrOptimalTrajectory A B Q R Qf H (z₀ - zBar 0) k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < H := Nat.lt_of_succ_le hk
    have ihk := ih hk_lt.le
    rw [ltvLqrTrackingOptimalTrajectory_succ, ltvLqrOptimalTrajectory_succ, hzBar k hk_lt]
    simp only [hk_lt, ↓reduceIte]
    rw [show A k *ᵥ ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k +
          B k *ᵥ (uBar k - ltvLqrGain A B Q R Qf H k *ᵥ
            (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k)) -
          (A k *ᵥ zBar k + B k *ᵥ uBar k) =
        A k *ᵥ (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k) +
          B k *ᵥ (-(ltvLqrGain A B Q R Qf H k *ᵥ
            (ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar k - zBar k))) by
      simp only [mulVec_sub, mulVec_neg]; abel]
    rw [ihk]

/-- Along a feasible reference trajectory $(\bar{z}, \bar{u})$, the control deviation
$u^\star_{\mathrm{trk}}(k) - \bar{u}(k)$ equals `Matrix.ltvLqrOptimalControl` from
$z_0 - \bar{z}_0$ at every step $k \in \mathbb{N}$. -/
theorem ltvLqrTrackingOptimalControl_sub_ref (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) {H : ℕ}
    (z₀ : n → ℝ) {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) (k : ℕ) :
    ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar k - uBar k =
      ltvLqrOptimalControl A B Q R Qf H (z₀ - zBar 0) k := by
  by_cases hk : k < H
  · rw [ltvLqrTrackingOptimalControl_of_lt A B Q R Qf H z₀ zBar uBar hk,
      ltvLqrOptimalControl_of_lt A B Q R Qf H (z₀ - zBar 0) hk,
      ltvLqrTrackingOptimalTrajectory_sub_ref A B Q R Qf z₀ hzBar k hk.le]
    abel
  · have hle : H ≤ k := Nat.le_of_not_lt hk
    rw [ltvLqrTrackingOptimalControl_of_le A B Q R Qf H z₀ zBar uBar hle,
      ltvLqrOptimalControl_of_le A B Q R Qf H (z₀ - zBar 0) hle, sub_self]

/-- Optimal tracking cost evaluation: along a feasible reference $(\bar{z}, \bar{u})$, the minimum
tracking cost equals $(z_0 - \bar{z}_0) \cdot (P_0 (z_0 - \bar{z}_0))$. -/
theorem ltvLqrTrackingCost_ltvLqrTrackingOptimalControl (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    {Qf : Matrix n n ℝ} {H : ℕ} (hQ : ∀ k < H, (Q k).PosSemidef)
    (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef) (z₀ : n → ℝ)
    {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) :
    ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar
        (ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar) =
      (z₀ - zBar 0) ⬝ᵥ (ltvRiccatiValue A B Q R Qf H 0 *ᵥ (z₀ - zBar 0)) := by
  rw [ltvLqrTrackingCost_eq_ltvLqrCost A B Q R Qf z₀ hzBar]
  simp_rw [ltvLqrTrackingOptimalControl_sub_ref A B Q R Qf z₀ hzBar]
  exact ltvLqrCost_ltvLqrOptimalControl A B hQ hR hQf (z₀ - zBar 0)

/-- **Global optimality of finite-horizon LTV LQR trajectory tracking**: for every control
sequence $u$, the tracking cost of `Matrix.ltvLqrTrackingOptimalControl` is bounded above by the
tracking cost of $u$. -/
theorem ltvLqrTrackingCost_ltvLqrTrackingOptimalControl_le (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    {Qf : Matrix n n ℝ} {H : ℕ} (hQ : ∀ k < H, (Q k).PosSemidef)
    (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef) (z₀ : n → ℝ)
    {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) (u : ℕ → m → ℝ) :
    ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar
        (ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar) ≤
      ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar u := by
  rw [ltvLqrTrackingCost_eq_ltvLqrCost A B Q R Qf z₀ hzBar,
    ltvLqrTrackingCost_eq_ltvLqrCost A B Q R Qf z₀ hzBar]
  simp_rw [ltvLqrTrackingOptimalControl_sub_ref A B Q R Qf z₀ hzBar]
  exact ltvLqrCost_ltvLqrOptimalControl_le A B hQ hR hQf (z₀ - zBar 0) (fun k ↦ u k - uBar k)

/-- **Uniqueness of the finite-horizon LTV LQR tracking control**:
$J_H^{\mathrm{trk}}(z_0, u; \bar{z}, \bar{u}) =
J_H^{\mathrm{trk}}(z_0, u^\star_{\mathrm{trk}}; \bar{z}, \bar{u})$ if and only if
$u(k) = u^\star_{\mathrm{trk}}(k)$ for all $0 \le k < H$. -/
theorem ltvLqrTrackingCost_eq_optimal_iff (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k < H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef)
    (z₀ : n → ℝ) {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) (u : ℕ → m → ℝ) :
    ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar u =
        ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar
          (ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar) ↔
      ∀ k < H, u k = ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar k := by
  rw [ltvLqrTrackingCost_eq_ltvLqrCost A B Q R Qf z₀ hzBar,
    ltvLqrTrackingCost_eq_ltvLqrCost A B Q R Qf z₀ hzBar]
  simp_rw [ltvLqrTrackingOptimalControl_sub_ref A B Q R Qf z₀ hzBar]
  rw [ltvLqrCost_eq_optimal_iff A B hQ hR hQf (z₀ - zBar 0) (fun k ↦ u k - uBar k)]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hsub := h k hk
    rw [← ltvLqrTrackingOptimalControl_sub_ref A B Q R Qf z₀ hzBar k] at hsub
    exact sub_left_inj.mp hsub
  · rw [← ltvLqrTrackingOptimalControl_sub_ref A B Q R Qf z₀ hzBar k, h k hk]

end TrackingDP

section OneIndexedBridges

/-- Interior-state finite-horizon LTV tracking cost summing state penalties strictly over
$k \in \{1, \dots, H - 1\}$ (`Finset.Ico 1 H`), control penalties over $k \in \{0, \dots, H - 1\}$,
and the terminal penalty at $k = H$. -/
@[expose] def ltvLqrIcoTrackingCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  (∑ k ∈ Finset.Ico 1 H,
      (ltvTrajectory A B z₀ u k - zBar k) ⬝ᵥ
        (Q k *ᵥ (ltvTrajectory A B z₀ u k - zBar k))) +
    (∑ k ∈ Finset.range H, (u k - uBar k) ⬝ᵥ (R k *ᵥ (u k - uBar k))) +
    (ltvTrajectory A B z₀ u H - zBar H) ⬝ᵥ
      (Qf *ᵥ (ltvTrajectory A B z₀ u H - zBar H))

/-- Definitional sum formula for `Matrix.ltvLqrIcoTrackingCost`. -/
theorem ltvLqrIcoTrackingCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H : ℕ)
    (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrIcoTrackingCost A B Q R Qf H z₀ zBar uBar u =
      (∑ k ∈ Finset.Ico 1 H,
          (ltvTrajectory A B z₀ u k - zBar k) ⬝ᵥ
            (Q k *ᵥ (ltvTrajectory A B z₀ u k - zBar k))) +
        (∑ k ∈ Finset.range H, (u k - uBar k) ⬝ᵥ (R k *ᵥ (u k - uBar k))) +
        (ltvTrajectory A B z₀ u H - zBar H) ⬝ᵥ
          (Qf *ᵥ (ltvTrajectory A B z₀ u H - zBar H)) := rfl

/-- For any positive horizon $H > 0$, `Matrix.ltvLqrTrackingCost` splits into the initial state
penalty at $k = 0$ plus `Matrix.ltvLqrIcoTrackingCost` over $k \in \{1, \dots, H - 1\}$. -/
theorem ltvLqrTrackingCost_eq_init_add_ltvLqrIcoTrackingCost (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Qf : Matrix n n ℝ) {H : ℕ} (hH : 0 < H) (z₀ : n → ℝ) (zBar : ℕ → n → ℝ)
    (uBar : ℕ → m → ℝ) (u : ℕ → m → ℝ) :
    ltvLqrTrackingCost A B Q R Qf H z₀ zBar uBar u =
      (z₀ - zBar 0) ⬝ᵥ (Q 0 *ᵥ (z₀ - zBar 0)) +
        ltvLqrIcoTrackingCost A B Q R Qf H z₀ zBar uBar u := by
  rw [ltvLqrTrackingCost_def, ltvLqrIcoTrackingCost_def, Finset.sum_add_distrib,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hH, ltvTrajectory_zero]
  ring

/-- `Matrix.ltvLqrIcoTrackingCost` equals `Matrix.ltvLqrTrackingCost` with $Q_0$ replaced by
$0$. -/
theorem ltvLqrIcoTrackingCost_eq_ltvLqrTrackingCost_zeroInit (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Qf : Matrix n n ℝ) (H : ℕ) (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    (u : ℕ → m → ℝ) :
    ltvLqrIcoTrackingCost A B Q R Qf H z₀ zBar uBar u =
      ltvLqrTrackingCost A B (fun k ↦ if k = 0 then 0 else Q k) R Qf H z₀ zBar uBar u := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [ltvLqrIcoTrackingCost_def]
  · rw [ltvLqrTrackingCost_eq_init_add_ltvLqrIcoTrackingCost A B _ R Qf hH]
    have hIco :
        (∑ k ∈ Finset.Ico 1 H,
            (ltvTrajectory A B z₀ u k - zBar k) ⬝ᵥ
              ((if k = 0 then (0 : Matrix n n ℝ) else Q k) *ᵥ
                (ltvTrajectory A B z₀ u k - zBar k))) =
          ∑ k ∈ Finset.Ico 1 H,
            (ltvTrajectory A B z₀ u k - zBar k) ⬝ᵥ
              (Q k *ᵥ (ltvTrajectory A B z₀ u k - zBar k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hk0]
    simp only [ltvLqrIcoTrackingCost_def, ↓reduceIte, zero_mulVec, dotProduct_zero, zero_add]
    rw [hIco]

/-- Zeroing $Q_0$ leaves `Matrix.ltvRiccatiValue` unchanged at every positive index $k + 1$. -/
theorem ltvRiccatiValue_succ_zeroInit [DecidableEq m] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Qf : Matrix n n ℝ) (H k : ℕ) :
    ltvRiccatiValue A B (fun j ↦ if j = 0 then 0 else Q j) R Qf H (k + 1) =
      ltvRiccatiValue A B Q R Qf H (k + 1) := by
  refine ltvRiccatiValue_congr Qf (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun j hj _ ↦ ?_)
    (fun _ _ _ ↦ rfl)
  have hj0 : j ≠ 0 := by omega
  simp [hj0]

/-- Zeroing $Q_0$ leaves `Matrix.ltvLqrGain` unchanged at every step $k \in \mathbb{N}$. -/
theorem ltvLqrGain_zeroInit [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) (H k : ℕ) :
    ltvLqrGain A B (fun j ↦ if j = 0 then 0 else Q j) R Qf H k =
      ltvLqrGain A B Q R Qf H k := by
  rw [ltvLqrGain_def, ltvLqrGain_def, ltvRiccatiValue_succ_zeroInit]

/-- Zeroing $Q_0$ leaves `Matrix.ltvLqrTrackingOptimalTrajectory` and
`Matrix.ltvLqrTrackingOptimalControl` unchanged. -/
theorem ltvLqrTrackingOptimalControl_zeroInit [DecidableEq m] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (Qf : Matrix n n ℝ) (H : ℕ) (z₀ : n → ℝ) (zBar : ℕ → n → ℝ) (uBar : ℕ → m → ℝ)
    (k : ℕ) :
    ltvLqrTrackingOptimalControl A B (fun j ↦ if j = 0 then 0 else Q j) R Qf H z₀ zBar uBar k =
      ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar k := by
  have htraj : ∀ j : ℕ,
      ltvLqrTrackingOptimalTrajectory A B (fun i ↦ if i = 0 then 0 else Q i) R Qf H z₀ zBar
          uBar j =
        ltvLqrTrackingOptimalTrajectory A B Q R Qf H z₀ zBar uBar j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [ltvLqrTrackingOptimalTrajectory_succ, ltvLqrTrackingOptimalTrajectory_succ, ih,
        ltvLqrGain_zeroInit]
  rw [ltvLqrTrackingOptimalControl_def, ltvLqrTrackingOptimalControl_def, htraj k,
    ltvLqrGain_zeroInit]

/-- **Global optimality for the `Finset.Ico 1 H` interior-state tracking cost**:
`Matrix.ltvLqrTrackingOptimalControl` minimizes `Matrix.ltvLqrIcoTrackingCost` globally under
$Q_k \succeq 0$ for $k \in \{1, \dots, H - 1\}$, $R_k \succ 0$ for $k < H$, and $Q_f \succeq 0$. -/
theorem ltvLqrIcoTrackingCost_ltvLqrTrackingOptimalControl_le [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ}
    {R : ℕ → Matrix m m ℝ} {Qf : Matrix n n ℝ} {H : ℕ}
    (hQ : ∀ k ∈ Finset.Ico 1 H, (Q k).PosSemidef) (hR : ∀ k < H, (R k).PosDef)
    (hQf : Qf.PosSemidef) (z₀ : n → ℝ) {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) (u : ℕ → m → ℝ) :
    ltvLqrIcoTrackingCost A B Q R Qf H z₀ zBar uBar
        (ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar) ≤
      ltvLqrIcoTrackingCost A B Q R Qf H z₀ zBar uBar u := by
  have hQ₀ : ∀ k < H, (if k = 0 then (0 : Matrix n n ℝ) else Q k).PosSemidef := fun k hk ↦ by
    by_cases hk0 : k = 0
    · simp [hk0, PosSemidef.zero]
    · simp only [hk0, ↓reduceIte]
      exact hQ k (Finset.mem_Ico.mpr ⟨by omega, hk⟩)
  rw [ltvLqrIcoTrackingCost_eq_ltvLqrTrackingCost_zeroInit,
    ltvLqrIcoTrackingCost_eq_ltvLqrTrackingCost_zeroInit]
  have hopt := ltvLqrTrackingCost_ltvLqrTrackingOptimalControl_le A B hQ₀ hR hQf z₀ hzBar u
  rwa [show ltvLqrTrackingOptimalControl A B (fun k ↦ if k = 0 then 0 else Q k) R Qf H z₀ zBar uBar
      = ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar from
    funext (ltvLqrTrackingOptimalControl_zeroInit A B Q R Qf H z₀ zBar uBar)] at hopt

/-- **Uniqueness for the `Finset.Ico 1 H` interior-state tracking cost**: equality holds if and
only if $u(k) = u^\star_{\mathrm{trk}}(k)$ for all $0 \le k < H$. -/
theorem ltvLqrIcoTrackingCost_eq_optimal_iff [DecidableEq m] (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ} {R : ℕ → Matrix m m ℝ}
    {Qf : Matrix n n ℝ} {H : ℕ} (hQ : ∀ k ∈ Finset.Ico 1 H, (Q k).PosSemidef)
    (hR : ∀ k < H, (R k).PosDef) (hQf : Qf.PosSemidef) (z₀ : n → ℝ)
    {zBar : ℕ → n → ℝ} {uBar : ℕ → m → ℝ}
    (hzBar : ∀ k < H, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) (u : ℕ → m → ℝ) :
    ltvLqrIcoTrackingCost A B Q R Qf H z₀ zBar uBar u =
        ltvLqrIcoTrackingCost A B Q R Qf H z₀ zBar uBar
          (ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar) ↔
      ∀ k < H, u k = ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar k := by
  have hQ₀ : ∀ k < H, (if k = 0 then (0 : Matrix n n ℝ) else Q k).PosSemidef := fun k hk ↦ by
    by_cases hk0 : k = 0
    · simp [hk0, PosSemidef.zero]
    · simp only [hk0, ↓reduceIte]
      exact hQ k (Finset.mem_Ico.mpr ⟨by omega, hk⟩)
  rw [ltvLqrIcoTrackingCost_eq_ltvLqrTrackingCost_zeroInit,
    ltvLqrIcoTrackingCost_eq_ltvLqrTrackingCost_zeroInit]
  have hfun : ltvLqrTrackingOptimalControl A B (fun k ↦ if k = 0 then 0 else Q k) R Qf H z₀ zBar
      uBar = ltvLqrTrackingOptimalControl A B Q R Qf H z₀ zBar uBar :=
    funext (ltvLqrTrackingOptimalControl_zeroInit A B Q R Qf H z₀ zBar uBar)
  rw [← hfun, ltvLqrTrackingCost_eq_optimal_iff A B hQ₀ hR hQf z₀ hzBar u, hfun]

/-- **One-indexed horizon shift bridge (`Finset.Ico 1 H`)**: any 1-indexed trajectory $y$ starting
at $y(1) = x_1$ and evolving by $y(k + 1) = A_k y(k) + B_k u(k)$ for $k \in \{1, \dots, H - 1\}$
matches the shifted 0-indexed `Matrix.ltvTrajectory` over $j < H - 1$, and its stage sum over
`Finset.Ico 1 H` plus terminal cost $y(H) \cdot (Q_f y(H))$ equals `Matrix.ltvLqrCost` on the
shifted sequences over horizon $H - 1$. -/
theorem ltvLqrShiftedCost_Ico_eq_ltvLqrCost {A : ℕ → Matrix n n ℝ} {B : ℕ → Matrix n m ℝ}
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (Qf : Matrix n n ℝ) {H : ℕ}
    (hH : 1 ≤ H) {y : ℕ → n → ℝ} {u : ℕ → m → ℝ}
    (hy : ∀ k ∈ Finset.Ico 1 H, y (k + 1) = A k *ᵥ y k + B k *ᵥ u k) :
    (∑ k ∈ Finset.Ico 1 H, (y k ⬝ᵥ (Q k *ᵥ y k) + u k ⬝ᵥ (R k *ᵥ u k))) +
        y H ⬝ᵥ (Qf *ᵥ y H) =
      ltvLqrCost (fun j ↦ A (1 + j)) (fun j ↦ B (1 + j)) (fun j ↦ Q (1 + j))
        (fun j ↦ R (1 + j)) Qf (H - 1) (y 1) (fun j ↦ u (1 + j)) := by
  let x := ltvTrajectory (fun j ↦ A (1 + j)) (fun j ↦ B (1 + j)) (y 1) (fun j ↦ u (1 + j))
  have hy_eq : ∀ j ≤ H - 1, y (1 + j) = x j := by
    intro j hj
    induction j with
    | zero => simp [x]
    | succ j ih =>
      have hjH : 1 + j ∈ Finset.Ico 1 H := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      rw [show 1 + (j + 1) = (1 + j) + 1 by omega, hy (1 + j) hjH, ih (by omega)]
      rfl
  have hyH : y H = x (H - 1) := by
    have h := hy_eq (H - 1) le_rfl
    rwa [show 1 + (H - 1) = H by omega] at h
  rw [Finset.sum_Ico_eq_sum_range, ltvLqrCost_def, hyH]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [hy_eq j (Finset.mem_range.mp hj).le]

end OneIndexedBridges

end LTVTrajectoryTracking

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` at horizon `H = 2` -/

section FinTwoWitnesses

private def ltvWitnessA : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![2, 0], ![0, 1]]
  | _ => Matrix.of ![![1, 1], ![0, 1]]

private def ltvWitnessB : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, 0], ![0, 0]]
  | _ => Matrix.of ![![0, 1], ![1, 0]]

private def ltvWitnessQ : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.diagonal ![3, 1]
  | _ => Matrix.diagonal ![1, 2]

private def ltvWitnessR : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.diagonal ![2, 1]
  | _ => Matrix.diagonal ![2, 2]

private def ltvWitnessQf : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![2, 2]

private def ltvWitnessZBar : ℕ → Fin 2 → ℝ
  | 0 => ![0, 1]
  | 1 => ![1, 1]
  | _ => ![3, 1]

private def ltvWitnessUBar : ℕ → Fin 2 → ℝ
  | 0 => ![1, 0]
  | _ => ![0, 1]

private lemma ltvWitnessQ_posSemidef : ∀ k < 2, (ltvWitnessQ k).PosSemidef := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    exact posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma ltvWitnessR_posDef : ∀ k < 2, (ltvWitnessR k).PosDef := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
    exact posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma ltvWitnessQf_posSemidef : ltvWitnessQf.PosSemidef :=
  posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma ltvWitness_S1_inv :
    (lqrControlHessian (ltvWitnessB 1) (ltvWitnessR 1) ltvWitnessQf)⁻¹ =
      Matrix.of ![![(1 / 4 : ℝ), 0], ![0, 1 / 4]] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lqrControlHessian_def, ltvWitnessB, ltvWitnessR, ltvWitnessQf,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

private lemma ltvWitness_S0_inv :
    (lqrControlHessian (ltvWitnessB 0) (ltvWitnessR 0) (Matrix.of ![![(2 : ℝ), 1], ![1, 4]]))⁻¹ =
      Matrix.of ![![(1 / 4 : ℝ), 0], ![0, 1]] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lqrControlHessian_def, ltvWitnessB, ltvWitnessR, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

private lemma ltvWitness_P1 :
    ltvRiccatiValue ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 1 =
      Matrix.of ![![2, 1], ![1, 4]] := by
  rw [ltvRiccatiValue_lt _ _ _ _ _ (by omega : 1 < 2),
    ltvRiccatiValue_self _ _ _ _ _ le_rfl, riccatiStep_def, ltvWitness_S1_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ltvWitnessA, ltvWitnessB, ltvWitnessQ, ltvWitnessQf,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

private lemma ltvWitness_K1 :
    ltvLqrGain ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 1 =
      Matrix.of ![![0, (1 / 2 : ℝ)], ![1 / 2, 1 / 2]] := by
  rw [ltvLqrGain_def, lqrGain_def, ltvRiccatiValue_self _ _ _ _ _ le_rfl, ltvWitness_S1_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ltvWitnessA, ltvWitnessB, ltvWitnessQf, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

private lemma ltvWitness_P0 :
    ltvRiccatiValue ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 0 =
      Matrix.of ![![7, 1], ![1, 19 / 4]] := by
  rw [ltvRiccatiValue_lt _ _ _ _ _ (by omega : 0 < 2), ltvWitness_P1, riccatiStep_def,
    ltvWitness_S0_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ltvWitnessA, ltvWitnessB, ltvWitnessQ, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

private lemma ltvWitness_K0 :
    ltvLqrGain ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 0 =
      Matrix.of ![![1, (1 / 4 : ℝ)], ![0, 0]] := by
  rw [ltvLqrGain_def, lqrGain_def, ltvWitness_P1, ltvWitness_S0_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ltvWitnessA, ltvWitnessB, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

private lemma ltvWitnessZBar_feasible :
    ∀ k < 2, ltvWitnessZBar (k + 1) =
      ltvWitnessA k *ᵥ ltvWitnessZBar k + ltvWitnessB k *ᵥ ltvWitnessUBar k := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · ext i; fin_cases i <;> simp [ltvWitnessZBar, ltvWitnessUBar, ltvWitnessA, ltvWitnessB]
  · ext i; fin_cases i <;> simp [ltvWitnessZBar, ltvWitnessUBar, ltvWitnessA, ltvWitnessB]
    norm_num

private lemma ltvWitness_opt_cost :
    ltvLqrCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 ![1, 0]
        (ltvLqrOptimalControl ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf
          2 ![1, 0]) = 7 := by
  rw [ltvLqrCost_ltvLqrOptimalControl ltvWitnessA ltvWitnessB ltvWitnessQ_posSemidef
    ltvWitnessR_posDef ltvWitnessQf_posSemidef ![1, 0], ltvWitness_P0]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma ltvWitness_zero_cost :
    ltvLqrCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 ![1, 0] 0 = 15 := by
  rw [ltvLqrCost_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ltvTrajectory_zero, ltvTrajectory_succ, Pi.zero_apply, mulVec_zero, add_zero,
    zero_dotProduct]
  simp [ltvWitnessA, ltvWitnessQ, ltvWitnessQf, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  norm_num

/-- **Non-vacuity and strict suboptimality witness for finite-horizon LTV LQR** on `Fin 2` at
horizon $H = 2$: the system and stage cost matrices are strictly time-varying
($A_0 \ne A_1$, $B_0 \ne B_1$, $Q_0 \ne Q_1$, $R_0 \ne R_1$) and satisfy the positivity
hypotheses, the Riccati matrices $P_1, P_0$ and gains $K_1, K_0$ match exact closed forms, the
optimal control from $x_0 = (1, 0)^\top$ achieves cost $7$, and zero control incurs cost $15$. -/
private theorem ltvLqr_fin_two_witness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.of ![![2, 0], ![0, 1]]
      | _ => Matrix.of ![![1, 1], ![0, 1]]
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.of ![![1, 0], ![0, 0]]
      | _ => Matrix.of ![![0, 1], ![1, 0]]
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.diagonal ![3, 1]
      | _ => Matrix.diagonal ![1, 2]
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.diagonal ![2, 1]
      | _ => Matrix.diagonal ![2, 2]
    let Qf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    A 0 ≠ A 1 ∧ B 0 ≠ B 1 ∧ Q 0 ≠ Q 1 ∧ R 0 ≠ R 1 ∧
      (∀ k < 2, (Q k).PosSemidef) ∧ (∀ k < 2, (R k).PosDef) ∧ Qf.PosSemidef ∧
      ltvRiccatiValue A B Q R Qf 2 1 = Matrix.of ![![2, 1], ![1, 4]] ∧
      ltvLqrGain A B Q R Qf 2 1 = Matrix.of ![![0, (1 / 2 : ℝ)], ![1 / 2, 1 / 2]] ∧
      ltvRiccatiValue A B Q R Qf 2 0 = Matrix.of ![![7, 1], ![1, 19 / 4]] ∧
      ltvLqrGain A B Q R Qf 2 0 = Matrix.of ![![1, (1 / 4 : ℝ)], ![0, 0]] ∧
      ltvLqrCost A B Q R Qf 2 ![1, 0] (ltvLqrOptimalControl A B Q R Qf 2 ![1, 0]) = 7 ∧
      ltvLqrCost A B Q R Qf 2 ![1, 0] 0 = 15 ∧
      ltvLqrCost A B Q R Qf 2 ![1, 0] (ltvLqrOptimalControl A B Q R Qf 2 ![1, 0]) <
        ltvLqrCost A B Q R Qf 2 ![1, 0] 0 := by
  intro A B Q R Qf
  have hA : ltvWitnessA 0 ≠ ltvWitnessA 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [ltvWitnessA] at h00
  have hB : ltvWitnessB 0 ≠ ltvWitnessB 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [ltvWitnessB] at h00
  have hQ_ne : ltvWitnessQ 0 ≠ ltvWitnessQ 1 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [ltvWitnessQ] at h00
  have hR_ne : ltvWitnessR 0 ≠ ltvWitnessR 1 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    simp [ltvWitnessR] at h11
  refine ⟨hA, hB, hQ_ne, hR_ne, ltvWitnessQ_posSemidef, ltvWitnessR_posDef,
    ltvWitnessQf_posSemidef, ltvWitness_P1, ltvWitness_K1, ltvWitness_P0, ltvWitness_K0,
    ltvWitness_opt_cost, ltvWitness_zero_cost, ?_⟩
  change ltvLqrCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 ![1, 0]
      (ltvLqrOptimalControl ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf
        2 ![1, 0]) <
    ltvLqrCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 ![1, 0] 0
  linarith [ltvWitness_opt_cost, ltvWitness_zero_cost]

/-- **Non-vacuity and sharpness witness for finite-horizon LTV trajectory tracking** on `Fin 2` at
horizon $H = 2$: from $z_0 = (1, 1)^\top$ tracking $(\bar{z}, \bar{u})$, the optimal tracking
controller achieves exact cost $7$, strictly beating both the open-loop reference control $\bar{u}$
(cost $15$) and the zero control $0$ (cost $8$). -/
private theorem ltvLqrTracking_fin_two_witness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.of ![![2, 0], ![0, 1]]
      | _ => Matrix.of ![![1, 1], ![0, 1]]
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.of ![![1, 0], ![0, 0]]
      | _ => Matrix.of ![![0, 1], ![1, 0]]
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.diagonal ![3, 1]
      | _ => Matrix.diagonal ![1, 2]
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ
      | 0 => Matrix.diagonal ![2, 1]
      | _ => Matrix.diagonal ![2, 2]
    let Qf : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
    let zBar : ℕ → Fin 2 → ℝ
      | 0 => ![0, 1]
      | 1 => ![1, 1]
      | _ => ![3, 1]
    let uBar : ℕ → Fin 2 → ℝ
      | 0 => ![1, 0]
      | _ => ![0, 1]
    (∀ k < 2, zBar (k + 1) = A k *ᵥ zBar k + B k *ᵥ uBar k) ∧
      ltvLqrTrackingCost A B Q R Qf 2 ![1, 1] zBar uBar
          (ltvLqrTrackingOptimalControl A B Q R Qf 2 ![1, 1] zBar uBar) = 7 ∧
      ltvLqrTrackingCost A B Q R Qf 2 ![1, 1] zBar uBar uBar = 15 ∧
      ltvLqrTrackingCost A B Q R Qf 2 ![1, 1] zBar uBar 0 = 8 := by
  intro A B Q R Qf zBar uBar
  have hz0 : (![(1 : ℝ), 1] - ltvWitnessZBar 0) = ![1, 0] := by
    ext i
    fin_cases i <;> simp [ltvWitnessZBar]
  have hopt :
      ltvLqrTrackingCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 ![1, 1]
          ltvWitnessZBar ltvWitnessUBar
          (ltvLqrTrackingOptimalControl ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR
            ltvWitnessQf 2 ![1, 1] ltvWitnessZBar ltvWitnessUBar) = 7 := by
    rw [ltvLqrTrackingCost_ltvLqrTrackingOptimalControl ltvWitnessA ltvWitnessB
      ltvWitnessQ_posSemidef ltvWitnessR_posDef ltvWitnessQf_posSemidef ![1, 1]
      ltvWitnessZBar_feasible, hz0, ltvWitness_P0]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have href_cost :
      ltvLqrTrackingCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 ![1, 1]
          ltvWitnessZBar ltvWitnessUBar ltvWitnessUBar = 15 := by
    rw [ltvLqrTrackingCost_eq_ltvLqrCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR
      ltvWitnessQf ![1, 1] ltvWitnessZBar_feasible, hz0,
      show (fun k ↦ ltvWitnessUBar k - ltvWitnessUBar k) = (0 : ℕ → Fin 2 → ℝ) from
        funext fun k ↦ sub_self _]
    exact ltvWitness_zero_cost
  have hzero_cost :
      ltvLqrTrackingCost ltvWitnessA ltvWitnessB ltvWitnessQ ltvWitnessR ltvWitnessQf 2 ![1, 1]
          ltvWitnessZBar ltvWitnessUBar 0 = 8 := by
    rw [ltvLqrTrackingCost_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ltvTrajectory_zero, ltvTrajectory_succ, Pi.zero_apply, mulVec_zero, add_zero,
      zero_sub]
    simp [ltvWitnessA, ltvWitnessQ, ltvWitnessR, ltvWitnessQf, ltvWitnessZBar, ltvWitnessUBar,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨ltvWitnessZBar_feasible, hopt, href_cost, hzero_cost⟩

end FinTwoWitnesses

end Matrix
