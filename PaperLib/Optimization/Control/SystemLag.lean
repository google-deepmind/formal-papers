module

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Optimization.Control.Hankel

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Finite-Horizon LTI Behaviors, Minimal Realization Order, and System Lag

This module develops finite-horizon observability and impulse-response Toeplitz matrices, LTI and
autonomous state-space behaviors, behavioral controllability, minimal realization order via the
Kalman observable quotient, and system lag with state and future-output uniqueness:

1. **Finite-horizon LTI observability, Toeplitz rollout, and behavioral subspaces**:
   `PaperLib.Matrix.observabilityMatrixUpTo`, `PaperLib.Matrix.impulseToeplitz`,
   `PaperLib.Matrix.ltiOutput`, `PaperLib.Matrix.stackTraj_ltiOutput_eq`,
   `PaperLib.Matrix.ltiBehavior`, and `PaperLib.Matrix.autonomousBehavior`.
2. **Behavioral controllability, minimal order, and system lag**:
   `PaperLib.Matrix.IsBehaviorallyControllable`, `PaperLib.Matrix.minimalOrder`,
   `PaperLib.Matrix.systemLag`, `PaperLib.Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff`,
   `PaperLib.Matrix.ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff`, and
   `PaperLib.Matrix.systemLag_le_minimalOrder`.
3. **Kalman observable quotient realization minimality and lag uniqueness**:
   `PaperLib.Matrix.exists_observable_realization_same_ltiBehavior`,
   `PaperLib.Matrix.minimalOrder_le_of_autonomousBehavior_eq`,
   `PaperLib.Matrix.minimalOrder_le_of_ltiBehavior_eq`,
   `PaperLib.Matrix.eq_of_isObservable_of_systemLag_le`,
   `PaperLib.Matrix.existsUnique_initial_state_of_isObservable_of_systemLag_le`,
   `PaperLib.Matrix.existsUnique_terminal_state_of_isObservable_of_systemLag_le`,
   `PaperLib.Matrix.eq_future_output_of_systemLag_le`, and
   `PaperLib.Matrix.eq_future_autonomous_of_systemLag_le`.

## Main declarations

- `PaperLib.Matrix.observabilityMatrixUpTo`, `PaperLib.Matrix.impulseToeplitz`,
  `PaperLib.Matrix.ltiOutput`, `PaperLib.Matrix.stackTraj_ltiOutput_eq`,
  `PaperLib.Matrix.ltiBehavior`, `PaperLib.Matrix.autonomousBehavior`.
- `PaperLib.Matrix.IsBehaviorallyControllable`, `PaperLib.Matrix.minimalOrder`,
  `PaperLib.Matrix.systemLag`, `PaperLib.Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff`,
  `PaperLib.Matrix.ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff`,
  `PaperLib.Matrix.systemLag_le_card`, `PaperLib.Matrix.systemLag_le_minimalOrder`.
- `PaperLib.Matrix.exists_observable_realization_same_ltiBehavior`,
  `PaperLib.Matrix.minimalOrder_le_of_autonomousBehavior_eq`,
  `PaperLib.Matrix.minimalOrder_le_of_ltiBehavior_eq`,
  `PaperLib.Matrix.eq_of_isObservable_of_systemLag_le`,
  `PaperLib.Matrix.existsUnique_initial_state_of_isObservable_of_systemLag_le`,
  `PaperLib.Matrix.existsUnique_terminal_state_of_isObservable_of_systemLag_le`,
  `PaperLib.Matrix.eq_future_output_of_systemLag_le`,
  `PaperLib.Matrix.eq_future_autonomous_of_systemLag_le`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Finite-horizon LTI observability, Toeplitz rollout, and behavior -/

section FiniteHorizonLTI

/-- Finite-horizon observability matrix `[C; C A; …; C A^(l - 1)]` of `(A, C)` up to horizon `l`. -/
def observabilityMatrixUpTo {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) (l : ℕ) :
    _root_.Matrix (Fin l × p) n R :=
  _root_.Matrix.of fun q j ↦ (C * A ^ (q.1 : ℕ)) q.2 j

/-- Definitional unfolding of `PaperLib.Matrix.observabilityMatrixUpTo`. -/
theorem observabilityMatrixUpTo_def {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) (l : ℕ) :
    observabilityMatrixUpTo A C l = _root_.Matrix.of fun q j ↦ (C * A ^ (q.1 : ℕ)) q.2 j := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.observabilityMatrixUpTo`. -/
@[simp, grind =]
theorem observabilityMatrixUpTo_apply {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) (l : ℕ) (q : Fin l × p) (j : n) :
    observabilityMatrixUpTo A C l q j = (C * A ^ (q.1 : ℕ)) q.2 j := by
  rfl

/-- Action of `PaperLib.Matrix.observabilityMatrixUpTo A C l` on a state vector `x`. -/
theorem observabilityMatrixUpTo_mulVec_apply {R n p : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) (l : ℕ) (x : n → R)
    (q : Fin l × p) :
    (observabilityMatrixUpTo A C l *ᵥ x) q = ((C * A ^ (q.1 : ℕ)) *ᵥ x) q.2 := by
  simp [_root_.Matrix.mulVec, dotProduct]

/-- At horizon `Fintype.card n`, `PaperLib.Matrix.observabilityMatrixUpTo` equals
`Matrix.observabilityMatrix`. -/
theorem observabilityMatrixUpTo_card_eq_observabilityMatrix
    {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) :
    observabilityMatrixUpTo A C (Fintype.card n) = observabilityMatrix A C := by
  ext q j; rw [observabilityMatrixUpTo_apply, observabilityMatrix_apply]

/-- Over any commutative ring, `ker (observabilityMatrixUpTo A C l)` equals
`Matrix.unobservableSubmoduleUpTo A C l`. -/
theorem ker_observabilityMatrixUpTo_eq_unobservableSubmoduleUpTo
    {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) (l : ℕ) :
    LinearMap.ker (observabilityMatrixUpTo A C l).mulVecLin = unobservableSubmoduleUpTo A C l := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, mem_unobservableSubmoduleUpTo_iff]
  constructor
  · intro hx k hk; ext i; exact (observabilityMatrixUpTo_mulVec_apply A C l x (⟨k, hk⟩, i)) ▸
      congrFun hx (⟨k, hk⟩, i)
  · intro hx; ext q; rw [observabilityMatrixUpTo_mulVec_apply, hx q.1 q.1.isLt]; rfl

/-- Lower-triangular block-Toeplitz impulse-response matrix of length `L` for `(A, B, C, D)`. -/
def impulseToeplitz {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) : _root_.Matrix (Fin L × p) (Fin L × m) R :=
  _root_.Matrix.of fun q r ↦
    if (r.1 : ℕ) < (q.1 : ℕ) then (C * A ^ ((q.1 : ℕ) - 1 - (r.1 : ℕ)) * B) q.2 r.2
    else if (r.1 : ℕ) = (q.1 : ℕ) then D q.2 r.2
    else 0

/-- Definitional unfolding of `PaperLib.Matrix.impulseToeplitz`. -/
theorem impulseToeplitz_def {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) :
    impulseToeplitz A B C D L = _root_.Matrix.of fun q r ↦
      if (r.1 : ℕ) < (q.1 : ℕ) then (C * A ^ ((q.1 : ℕ) - 1 - (r.1 : ℕ)) * B) q.2 r.2
      else if (r.1 : ℕ) = (q.1 : ℕ) then D q.2 r.2
      else 0 := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.impulseToeplitz` below the block diagonal
(`r.1 < q.1`). -/
@[simp]
theorem impulseToeplitz_apply_lt {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) {q : Fin L × p} {r : Fin L × m}
    (h : (r.1 : ℕ) < (q.1 : ℕ)) :
    impulseToeplitz A B C D L q r = (C * A ^ ((q.1 : ℕ) - 1 - (r.1 : ℕ)) * B) q.2 r.2 := by
  dsimp [impulseToeplitz]; split_ifs; rfl

/-- Entrywise evaluation of `PaperLib.Matrix.impulseToeplitz` on the block diagonal
(`r.1 = q.1`). -/
@[simp]
theorem impulseToeplitz_apply_eq {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) {q : Fin L × p} {r : Fin L × m}
    (h : (r.1 : ℕ) = (q.1 : ℕ)) :
    impulseToeplitz A B C D L q r = D q.2 r.2 := by
  dsimp [impulseToeplitz]; split_ifs <;> first | rfl | omega

/-- Entrywise evaluation of `PaperLib.Matrix.impulseToeplitz` above the block diagonal
(`q.1 < r.1`). -/
@[simp]
theorem impulseToeplitz_apply_gt {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) {q : Fin L × p} {r : Fin L × m}
    (h : (q.1 : ℕ) < (r.1 : ℕ)) :
    impulseToeplitz A B C D L q r = 0 := by
  dsimp [impulseToeplitz]; split_ifs <;> first | rfl | omega

/-- Discrete-time LTI output `y(k) = C x(k) + D u(k)` along `Matrix.controlTrajectory`. -/
def ltiOutput {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) : p → R :=
  C *ᵥ controlTrajectory A B x₀ u k + D *ᵥ u k

/-- Definitional unfolding of `PaperLib.Matrix.ltiOutput`. -/
theorem ltiOutput_def {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (x₀ : n → R) (u : ℕ → m → R) :
    ltiOutput A B C D x₀ u = fun k ↦ C *ᵥ controlTrajectory A B x₀ u k + D *ᵥ u k := by
  rfl

/-- Pointwise evaluation of `PaperLib.Matrix.ltiOutput`. -/
@[simp, grind =]
theorem ltiOutput_apply {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    ltiOutput A B C D x₀ u k = C *ᵥ controlTrajectory A B x₀ u k + D *ᵥ u k := by
  rfl

/-- Time-shift semigroup property of `PaperLib.Matrix.ltiOutput`. -/
theorem ltiOutput_add_time {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (x₀ : n → R) (u : ℕ → m → R) (N k : ℕ) :
    ltiOutput A B C D x₀ u (N + k) =
      ltiOutput A B C D (controlTrajectory A B x₀ u N) (fun j ↦ u (N + j)) k := by
  simp [ltiOutput_apply, controlTrajectory_add_time]

/-- Causality of `PaperLib.Matrix.ltiOutput`: step `k` depends only on inputs `u t` for `t ≤ k`. -/
theorem ltiOutput_congr {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]
    {A : _root_.Matrix n n R} {B : _root_.Matrix n m R} {C : _root_.Matrix p n R}
    {D : _root_.Matrix p m R} {x₀ : n → R} {u₁ u₂ : ℕ → m → R} {k : ℕ}
    (huv : ∀ t ≤ k, u₁ t = u₂ t) :
    ltiOutput A B C D x₀ u₁ k = ltiOutput A B C D x₀ u₂ k := by
  simp only [ltiOutput_apply]
  rw [controlTrajectory_congr (fun t ht ↦ huv t ht.le), huv k le_rfl]

/-- Joint additivity of `PaperLib.Matrix.ltiOutput` in `(x₀, u)`. -/
theorem ltiOutput_add {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (x₀ y₀ : n → R) (u v : ℕ → m → R) (k : ℕ) :
    ltiOutput A B C D (x₀ + y₀) (u + v) k =
      ltiOutput A B C D x₀ u k + ltiOutput A B C D y₀ v k := by
  simp only [ltiOutput_apply, controlTrajectory_add, Pi.add_apply, mulVec_add]; abel

/-- Joint scalar homogeneity of `PaperLib.Matrix.ltiOutput` in `(x₀, u)`. -/
theorem ltiOutput_smul {R n m p : Type*} [CommRing R] [Fintype n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (c : R) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    ltiOutput A B C D (c • x₀) (c • u) k = c • ltiOutput A B C D x₀ u k := by
  simp only [ltiOutput_apply, controlTrajectory_smul, Pi.smul_apply, mulVec_smul, smul_add]

/-- Finite-horizon LTI rollout identity expressing the stacked output over `Fin L` in terms of
`PaperLib.Matrix.observabilityMatrixUpTo` and `PaperLib.Matrix.impulseToeplitz`. -/
theorem stackTraj_ltiOutput_eq {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) (x₀ : n → R) (u : ℕ → m → R) :
    stackTraj (fun k : Fin L ↦ ltiOutput A B C D x₀ u k) =
      observabilityMatrixUpTo A C L *ᵥ x₀ +
        impulseToeplitz A B C D L *ᵥ stackTraj (fun k : Fin L ↦ u k) := by
  ext ⟨q, i⟩
  rw [stackTraj_apply, ltiOutput_apply, controlTrajectory_eq_pow_add_sum, mulVec_add,
    mulVec_mulVec, Pi.add_apply, Pi.add_apply, Pi.add_apply,
    observabilityMatrixUpTo_mulVec_apply]
  have hconv :
      (C *ᵥ ∑ k ∈ Finset.range q, (A ^ ((q : ℕ) - 1 - k) * B) *ᵥ u k) i =
        ∑ k ∈ Finset.range q, ((C * A ^ ((q : ℕ) - 1 - k) * B) *ᵥ u k) i := by
    rw [← mulVecLin_apply, map_sum]
    simp only [Finset.sum_apply, mulVecLin_apply, mulVec_mulVec, _root_.Matrix.mul_assoc]
  let f : ℕ → R := fun k ↦
    if k < (q : ℕ) then ((C * A ^ ((q : ℕ) - 1 - k) * B) *ᵥ u k) i
    else if k = (q : ℕ) then (D *ᵥ u q) i
    else 0
  have htoep :
      (impulseToeplitz A B C D L *ᵥ stackTraj (fun k : Fin L ↦ u k)) (q, i) = ∑ k : Fin L, f k := by
    rw [_root_.Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_trichotomy (k : ℕ) (q : ℕ) with hlt | heq | hgt
    · simp [f, hlt, _root_.Matrix.mulVec, dotProduct]
    · have hkq : k = q := Fin.ext heq; subst hkq; simp [f, _root_.Matrix.mulVec, dotProduct]
    · simp [f, show ¬ (k : ℕ) < (q : ℕ) by omega, show (k : ℕ) ≠ (q : ℕ) by omega, hgt]
  have hL : L = (q : ℕ) + 1 + (L - ((q : ℕ) + 1)) := by have := q.isLt; omega
  have hsplit : ∑ k : Fin L, f k =
      (∑ k ∈ Finset.range q, ((C * A ^ ((q : ℕ) - 1 - k) * B) *ᵥ u k) i) + (D *ᵥ u q) i := by
    rw [Fin.sum_univ_eq_sum_range f L]
    conv_lhs => rw [hL]
    rw [Finset.sum_range_add, Finset.sum_range_succ]
    have h1 : ∑ k ∈ Finset.range q, f k =
        ∑ k ∈ Finset.range q, ((C * A ^ ((q : ℕ) - 1 - k) * B) *ᵥ u k) i :=
      Finset.sum_congr rfl fun k hk ↦ by simp [f, Finset.mem_range.mp hk]
    have h2 : f q = (D *ᵥ u q) i := by simp [f]
    have h3 : ∑ k ∈ Finset.range (L - ((q : ℕ) + 1)), f ((q : ℕ) + 1 + k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [f, show ¬ (q : ℕ) + 1 + k < q by omega, show (q : ℕ) + 1 + k ≠ q by omega]
    rw [h1, h2, h3, add_zero]
  rw [htoep, hsplit, hconv]
  ring

/-- The finite-horizon `L`-step LTI behavior `𝔹_L(A, B, C, D)` as an `R`-submodule of
`((Fin L × m) → R) × ((Fin L × p) → R)`. -/
def ltiBehavior {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) : Submodule R (((Fin L × m) → R) × ((Fin L × p) → R)) :=
  LinearMap.range
    ((LinearMap.snd R (n → R) ((Fin L × m) → R)).prod
      ((observabilityMatrixUpTo A C L).mulVecLin.comp
        (LinearMap.fst R (n → R) ((Fin L × m) → R)) +
        (impulseToeplitz A B C D L).mulVecLin.comp
          (LinearMap.snd R (n → R) ((Fin L × m) → R))))

/-- Definitional characterization of `PaperLib.Matrix.ltiBehavior`. -/
theorem ltiBehavior_def {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) :
    ltiBehavior A B C D L =
      LinearMap.range
        ((LinearMap.snd R (n → R) ((Fin L × m) → R)).prod
          ((observabilityMatrixUpTo A C L).mulVecLin.comp
            (LinearMap.fst R (n → R) ((Fin L × m) → R)) +
            (impulseToeplitz A B C D L).mulVecLin.comp
              (LinearMap.snd R (n → R) ((Fin L × m) → R)))) := by
  rfl

/-- Matrix-equation membership characterization of `PaperLib.Matrix.ltiBehavior`. -/
theorem mem_ltiBehavior_iff {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] {A : _root_.Matrix n n R} {B : _root_.Matrix n m R} {C : _root_.Matrix p n R}
    {D : _root_.Matrix p m R} {L : ℕ} {u_s : (Fin L × m) → R} {y_s : (Fin L × p) → R} :
    (u_s, y_s) ∈ ltiBehavior A B C D L ↔
      ∃ x₀ : n → R,
        y_s = observabilityMatrixUpTo A C L *ᵥ x₀ + impulseToeplitz A B C D L *ᵥ u_s := by
  rw [ltiBehavior_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨x₀, v⟩, hv⟩
    have hv1 : v = u_s := congrArg Prod.fst hv
    subst hv1
    exact ⟨x₀, (congrArg Prod.snd hv).symm⟩
  · rintro ⟨x₀, hy⟩
    exact ⟨(x₀, u_s), Prod.ext rfl hy.symm⟩

/-- Trajectory-rollout membership characterization of `PaperLib.Matrix.ltiBehavior` on stacked
signals. -/
theorem stackTraj_mem_ltiBehavior_iff {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] {A : _root_.Matrix n n R} {B : _root_.Matrix n m R} {C : _root_.Matrix p n R}
    {D : _root_.Matrix p m R} {L : ℕ} {u : Fin L → m → R} {y : Fin L → p → R} :
    (stackTraj u, stackTraj y) ∈ ltiBehavior A B C D L ↔
      ∃ x₀ : n → R, ∀ k : Fin L,
        y k = ltiOutput A B C D x₀ (fun t ↦ if ht : t < L then u ⟨t, ht⟩ else 0) k := by
  rw [mem_ltiBehavior_iff]
  refine exists_congr fun x₀ ↦ ?_
  let u_ext : ℕ → m → R := fun t ↦ if ht : t < L then u ⟨t, ht⟩ else 0
  have hu : (fun k : Fin L ↦ u_ext k) = u := by ext k a; simp [u_ext, k.isLt]
  have hroll :
      observabilityMatrixUpTo A C L *ᵥ x₀ + impulseToeplitz A B C D L *ᵥ stackTraj u =
        stackTraj (fun k : Fin L ↦ ltiOutput A B C D x₀ u_ext k) := by
    rw [← hu, stackTraj_ltiOutput_eq]
  rw [hroll, stackTraj_eq_iff, funext_iff]

/-- Every finite-horizon window of a `PaperLib.Matrix.ltiOutput` trajectory lies in
`PaperLib.Matrix.ltiBehavior`. -/
theorem ltiOutput_mem_ltiBehavior {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) (x₀ : n → R) (u : ℕ → m → R) :
    (stackTraj (fun k : Fin L ↦ u k),
      stackTraj (fun k : Fin L ↦ ltiOutput A B C D x₀ u k)) ∈ ltiBehavior A B C D L :=
  mem_ltiBehavior_iff.mpr ⟨x₀, stackTraj_ltiOutput_eq A B C D L x₀ u⟩

/-- The finite-horizon `L`-step autonomous behavior `LinearMap.range (observabilityMatrixUpTo A C
L).mulVecLin`. -/
def autonomousBehavior {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) (L : ℕ) : Submodule R ((Fin L × p) → R) :=
  LinearMap.range (observabilityMatrixUpTo A C L).mulVecLin

/-- Definitional characterization of `PaperLib.Matrix.autonomousBehavior`. -/
theorem autonomousBehavior_def {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n R) (C : _root_.Matrix p n R) (L : ℕ) :
    autonomousBehavior A C L = LinearMap.range (observabilityMatrixUpTo A C L).mulVecLin := by
  rfl

/-- Membership characterization of `PaperLib.Matrix.autonomousBehavior`. -/
theorem mem_autonomousBehavior_iff {R n p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {A : _root_.Matrix n n R} {C : _root_.Matrix p n R} {L : ℕ} {y_s : (Fin L × p) → R} :
    y_s ∈ autonomousBehavior A C L ↔ ∃ x₀ : n → R, observabilityMatrixUpTo A C L *ᵥ x₀ = y_s := by
  rfl

/-- Zero-input slice of `PaperLib.Matrix.ltiBehavior` agrees with
`PaperLib.Matrix.autonomousBehavior`. -/
theorem zero_pair_mem_ltiBehavior_iff_mem_autonomousBehavior
    {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]
    (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R)
    (D : _root_.Matrix p m R) (L : ℕ) (y_s : (Fin L × p) → R) :
    (0, y_s) ∈ ltiBehavior A B C D L ↔ y_s ∈ autonomousBehavior A C L := by
  simp [mem_ltiBehavior_iff, mem_autonomousBehavior_iff, eq_comm]

end FiniteHorizonLTI

section BehavioralControllability

/-- A triple `(A, B, C)` is behaviorally controllable over `R` if `reachableSubmodule A B ⊔
unobservableSubmodule A C = ⊤`. -/
def IsBehaviorallyControllable {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] (A : _root_.Matrix n n R) (B : _root_.Matrix n m R)
    (C : _root_.Matrix p n R) : Prop :=
  reachableSubmodule A B ⊔ unobservableSubmodule A C = ⊤

/-- Definitional proposition for `PaperLib.Matrix.IsBehaviorallyControllable`. -/
theorem isBehaviorallyControllable_def {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] (A : _root_.Matrix n n R) (B : _root_.Matrix n m R) (C : _root_.Matrix p n R) :
    IsBehaviorallyControllable A B C =
      (reachableSubmodule A B ⊔ unobservableSubmodule A C = ⊤) := by
  rfl

/-- Characterization of `PaperLib.Matrix.IsBehaviorallyControllable`. -/
@[simp, grind =]
theorem isBehaviorallyControllable_iff {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype m] {A : _root_.Matrix n n R} {B : _root_.Matrix n m R} {C : _root_.Matrix p n R} :
    IsBehaviorallyControllable A B C ↔
      reachableSubmodule A B ⊔ unobservableSubmodule A C = ⊤ := by
  rfl

/-- State controllability implies behavioral controllability for any output matrix `C`. -/
theorem IsControllable.isBehaviorallyControllable {R n m p : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype m] {A : _root_.Matrix n n R} {B : _root_.Matrix n m R}
    (C : _root_.Matrix p n R) (h : IsControllable A B) : IsBehaviorallyControllable A B C := by
  rw [isBehaviorallyControllable_iff, isControllable_iff.mp h, top_sup_eq]

/-- For an observable pair `(A, C)`, behavioral controllability equals state controllability. -/
theorem isBehaviorallyControllable_iff_isControllable_of_isObservable
    {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]
    {A : _root_.Matrix n n R} {B : _root_.Matrix n m R} {C : _root_.Matrix p n R}
    (hobs : IsObservable A C) :
    IsBehaviorallyControllable A B C ↔ IsControllable A B := by
  rw [isBehaviorallyControllable_iff, isObservable_iff.mp hobs, sup_bot_eq, isControllable_iff]

end BehavioralControllability

section MinimalOrderAndLag

variable {K n p : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma rank_observabilityMatrixUpTo_eq_card_sub_finrank_ker
    (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) (l : ℕ) :
    (observabilityMatrixUpTo A C l).rank +
        Module.finrank K (unobservableSubmoduleUpTo A C l) = Fintype.card n := by
  rw [← ker_observabilityMatrixUpTo_eq_unobservableSubmoduleUpTo,
    ← _root_.Matrix.finrank_range_mulVecLin]
  simpa [Module.finrank_fintype_fun_eq_card] using
    (observabilityMatrixUpTo A C l).mulVecLin.finrank_range_add_finrank_ker

/-- Rank of `PaperLib.Matrix.observabilityMatrixUpTo A C l` is monotone in the horizon `l`. -/
theorem rank_observabilityMatrixUpTo_mono (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    Monotone fun l ↦ (observabilityMatrixUpTo A C l).rank := by
  intro l₁ l₂ hle
  have hker := Submodule.finrank_mono (unobservableSubmoduleUpTo_anti A C hle)
  have h1 := rank_observabilityMatrixUpTo_eq_card_sub_finrank_ker A C l₁
  have h2 := rank_observabilityMatrixUpTo_eq_card_sub_finrank_ker A C l₂
  dsimp only; omega

variable [Fintype p]

/-- Minimal realization order `𝐧(𝔹)` of `(A, C)` over a field `K`, defined as
`Matrix.observabilityRank A C`. -/
noncomputable def minimalOrder (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) : ℕ :=
  observabilityRank A C

/-- Definitional unfolding of `PaperLib.Matrix.minimalOrder`. -/
theorem minimalOrder_def (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    minimalOrder A C = observabilityRank A C := by
  rfl

/-- Over a field, `PaperLib.Matrix.minimalOrder A C` equals `(observabilityMatrix A C).rank`. -/
theorem minimalOrder_eq_rank (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    minimalOrder A C = (observabilityMatrix A C).rank := by
  exact observabilityRank_eq_rank A C

/-- The minimal order of `(A, C)` is at most the state-space dimension `Fintype.card n`. -/
theorem minimalOrder_le_card (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    minimalOrder A C ≤ Fintype.card n := by
  exact observabilityRank_le A C

/-- The minimal order of `(A, C)` equals `Fintype.card n` iff `(A, C)` is observable. -/
theorem minimalOrder_eq_card_iff_isObservable (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    minimalOrder A C = Fintype.card n ↔ IsObservable A C := by
  exact observabilityRank_eq_card_iff_isObservable A C

/-- Stabilization witness for `PaperLib.Matrix.systemLag` at horizon `Fintype.card n`. -/
theorem exists_rank_observabilityMatrixUpTo_eq_minimalOrder
    (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    ∃ l : ℕ, (observabilityMatrixUpTo A C l).rank = minimalOrder A C :=
  ⟨Fintype.card n, by
    rw [observabilityMatrixUpTo_card_eq_observabilityMatrix, minimalOrder_eq_rank]⟩

/-- The lag `𝐥(𝔹)` of `(A, C)`: smallest horizon `l` attaining rank `minimalOrder A C`. -/
noncomputable def systemLag (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) : ℕ := by
  classical
  exact Nat.find (exists_rank_observabilityMatrixUpTo_eq_minimalOrder A C)

/-- At `l = systemLag A C`, `PaperLib.Matrix.observabilityMatrixUpTo` attains rank
`minimalOrder A C`. -/
theorem rank_observabilityMatrixUpTo_systemLag (A : _root_.Matrix n n K)
    (C : _root_.Matrix p n K) :
    (observabilityMatrixUpTo A C (systemLag A C)).rank = minimalOrder A C := by
  classical
  exact Nat.find_spec (exists_rank_observabilityMatrixUpTo_eq_minimalOrder A C)

/-- Minimality of `PaperLib.Matrix.systemLag`: any horizon attaining `minimalOrder A C` bounds
`systemLag A C` from above. -/
theorem systemLag_le_of_rank_eq {A : _root_.Matrix n n K} {C : _root_.Matrix p n K} {l : ℕ}
    (hl : (observabilityMatrixUpTo A C l).rank = minimalOrder A C) : systemLag A C ≤ l := by
  classical
  exact Nat.find_min' (exists_rank_observabilityMatrixUpTo_eq_minimalOrder A C) hl

/-- For every horizon `l`, `(observabilityMatrixUpTo A C l).rank ≤ minimalOrder A C`. -/
theorem rank_observabilityMatrixUpTo_le_minimalOrder
    (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) (l : ℕ) :
    (observabilityMatrixUpTo A C l).rank ≤ minimalOrder A C := by
  have hker := Submodule.finrank_mono (unobservableSubmodule_le_unobservableSubmoduleUpTo A C l)
  have h1 := rank_observabilityMatrixUpTo_eq_card_sub_finrank_ker A C l
  have h2 := finrank_unobservableSubmodule_add_observabilityRank A C
  rw [minimalOrder_def]; omega

/-- The `l`-step observability matrix attains full observable rank `minimalOrder A C` iff
`systemLag A C ≤ l`. -/
theorem rank_observabilityMatrixUpTo_eq_minimalOrder_iff
    (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) (l : ℕ) :
    (observabilityMatrixUpTo A C l).rank = minimalOrder A C ↔ systemLag A C ≤ l := by
  refine ⟨systemLag_le_of_rank_eq, fun hle ↦ ?_⟩
  refine le_antisymm (rank_observabilityMatrixUpTo_le_minimalOrder A C l) ?_
  rw [← rank_observabilityMatrixUpTo_systemLag A C]
  exact rank_observabilityMatrixUpTo_mono A C hle

/-- The kernel of `PaperLib.Matrix.observabilityMatrixUpTo A C l` equals
`Matrix.unobservableSubmodule A C` iff `systemLag A C ≤ l`. -/
theorem ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff
    (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) (l : ℕ) :
    LinearMap.ker (observabilityMatrixUpTo A C l).mulVecLin = unobservableSubmodule A C ↔
      systemLag A C ≤ l := by
  rw [ker_observabilityMatrixUpTo_eq_unobservableSubmoduleUpTo,
    ← rank_observabilityMatrixUpTo_eq_minimalOrder_iff]
  have hle := unobservableSubmodule_le_unobservableSubmoduleUpTo A C l
  have h1 := rank_observabilityMatrixUpTo_eq_card_sub_finrank_ker A C l
  have h2 := finrank_unobservableSubmodule_add_observabilityRank A C
  rw [minimalOrder_def]
  constructor
  · intro heq; rw [heq] at h1; omega
  · intro hrank; exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- `PaperLib.Matrix.systemLag A C` is at most the state dimension `Fintype.card n`. -/
theorem systemLag_le_card (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    systemLag A C ≤ Fintype.card n :=
  systemLag_le_of_rank_eq <| by
    rw [observabilityMatrixUpTo_card_eq_observabilityMatrix, minimalOrder_eq_rank]

private lemma unobservableSubmoduleUpTo_eq_unobservableSubmodule_of_succ_eq
    {R₀ n₀ p₀ : Type*} [CommRing R₀] [Fintype n₀] [DecidableEq n₀]
    {A : _root_.Matrix n₀ n₀ R₀} {C : _root_.Matrix p₀ n₀ R₀} {k : ℕ}
    (h : unobservableSubmoduleUpTo A C (k + 1) = unobservableSubmoduleUpTo A C k) :
    unobservableSubmoduleUpTo A C k = unobservableSubmodule A C := by
  refine le_antisymm (fun x hx ↦ ?_) (unobservableSubmodule_le_unobservableSubmoduleUpTo A C k)
  have hinv : ∀ y ∈ unobservableSubmoduleUpTo A C k, A *ᵥ y ∈ unobservableSubmoduleUpTo A C k :=
    fun y hy ↦ by
      rw [← h, mem_unobservableSubmoduleUpTo_iff] at hy
      rw [mem_unobservableSubmoduleUpTo_iff]
      intro j hj
      rw [mulVec_mulVec, _root_.Matrix.mul_assoc, ← pow_succ]
      exact hy (j + 1) (Nat.succ_lt_succ hj)
  have hpow : ∀ m : ℕ, (A ^ m) *ᵥ x ∈ unobservableSubmoduleUpTo A C k := fun m ↦ by
    induction m with
    | zero => simpa using hx
    | succ m ihm => rw [pow_succ', ← mulVec_mulVec]; exact hinv _ ihm
  rw [mem_unobservableSubmodule_iff]
  intro m
  have hm := hpow m
  rw [← h, mem_unobservableSubmoduleUpTo_iff] at hm
  simpa [mulVec_mulVec] using hm 0 (Nat.succ_pos k)

/-- `PaperLib.Matrix.systemLag A C` is at most the minimal realization order
`PaperLib.Matrix.minimalOrder A C`. -/
theorem systemLag_le_minimalOrder (A : _root_.Matrix n n K) (C : _root_.Matrix p n K) :
    systemLag A C ≤ minimalOrder A C := by
  have hstrict :
      ∀ k, k < systemLag A C →
        (observabilityMatrixUpTo A C k).rank < (observabilityMatrixUpTo A C (k + 1)).rank := by
    intro k hk
    refine lt_of_le_of_ne (rank_observabilityMatrixUpTo_mono A C (Nat.le_succ k)) fun heq ↦ ?_
    have h1 := rank_observabilityMatrixUpTo_eq_card_sub_finrank_ker A C k
    have h2 := rank_observabilityMatrixUpTo_eq_card_sub_finrank_ker A C (k + 1)
    have hsub : unobservableSubmoduleUpTo A C (k + 1) = unobservableSubmoduleUpTo A C k :=
      Submodule.eq_of_le_of_finrank_eq
        (unobservableSubmoduleUpTo_anti A C (Nat.le_succ k)) (by omega)
    have hker : LinearMap.ker (observabilityMatrixUpTo A C k).mulVecLin =
        unobservableSubmodule A C := by
      rw [ker_observabilityMatrixUpTo_eq_unobservableSubmoduleUpTo,
        unobservableSubmoduleUpTo_eq_unobservableSubmodule_of_succ_eq hsub]
    have hkge := (ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff A C k).mp hker
    omega
  have hind : ∀ k ≤ systemLag A C, k ≤ (observabilityMatrixUpTo A C k).rank := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : k < systemLag A C := by omega
      have hlt := hstrict k hk1
      have hle := ih hk1.le
      omega
  calc
    systemLag A C ≤ (observabilityMatrixUpTo A C (systemLag A C)).rank := hind _ le_rfl
    _ = minimalOrder A C := rank_observabilityMatrixUpTo_systemLag A C

end MinimalOrderAndLag

section RealizationAndMinimality

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype p]

private lemma submatrix_pow_equiv {α β R : Type*} [CommRing R] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : _root_.Matrix α α R) (e : β ≃ α) (k : ℕ) :
    (A.submatrix e e) ^ k = (A ^ k).submatrix e e := by
  induction k with
  | zero => simp [submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv]

private lemma reachableSubmodule_map_of_intertwining {R₀ n₀ r₀ m₀ : Type*} [CommRing R₀]
    [Fintype n₀] [DecidableEq n₀] [Fintype r₀] [DecidableEq r₀] [Fintype m₀]
    {A : _root_.Matrix n₀ n₀ R₀} {B : _root_.Matrix n₀ m₀ R₀} {A_bar : _root_.Matrix r₀ r₀ R₀}
    {P : _root_.Matrix r₀ n₀ R₀} (hPA : P * A = A_bar * P) :
    ∀ y ∈ reachableSubmodule A B, P *ᵥ y ∈ reachableSubmodule A_bar (P * B) := by
  have hPpow : ∀ k : ℕ, P * A ^ k * B = A_bar ^ k * (P * B) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        P * A ^ (k + 1) * B = P * (A * A ^ k) * B := by rw [pow_succ']
        _ = (P * A) * A ^ k * B := by simp only [_root_.Matrix.mul_assoc]
        _ = A_bar * (P * A ^ k * B) := by rw [hPA]; simp only [_root_.Matrix.mul_assoc]
        _ = A_bar ^ (k + 1) * (P * B) := by
          rw [ih, pow_succ']; simp only [_root_.Matrix.mul_assoc]
  intro y hy
  rw [reachableSubmodule_def] at hy
  refine Submodule.iSup_induction (motive := fun y ↦ P *ᵥ y ∈ reachableSubmodule A_bar (P * B))
    _ hy (fun k _ ⟨v, hv⟩ ↦ ?_) (by simp) fun _ _ ha hb ↦ by
      rw [mulVec_add]; exact add_mem ha hb
  rw [← hv, mulVecLin_apply, mulVec_mulVec, ← _root_.Matrix.mul_assoc, hPpow k]
  exact pow_mul_mulVec_mem_reachableSubmodule A_bar (P * B) k v

/-- **Kalman observable realization theorem.** Every finite-dimensional LTI system `(A, B, C, D)`
admits an observable realization `(A_bar, B_bar, C_bar, D)` on `Fin (minimalOrder A C)` via a
surjective projection `P` with `ker P = unobservableSubmodule A C`, `P * A = A_bar * P`,
`B_bar = P * B`, `C = C_bar * P`, identical finite-horizon LTI and autonomous behaviors, identical
minimal order and lag, and state controllability under `IsBehaviorallyControllable A B C`. -/
theorem exists_observable_realization_same_ltiBehavior [Fintype m]
    (A : _root_.Matrix n n K) (B : _root_.Matrix n m K) (C : _root_.Matrix p n K)
    (D : _root_.Matrix p m K) :
    let r := minimalOrder A C
    ∃ (P : _root_.Matrix (Fin r) n K) (A_bar : _root_.Matrix (Fin r) (Fin r) K)
      (B_bar : _root_.Matrix (Fin r) m K) (C_bar : _root_.Matrix p (Fin r) K),
      Function.Surjective P.mulVec ∧
      LinearMap.ker P.mulVecLin = unobservableSubmodule A C ∧
      P * A = A_bar * P ∧
      B_bar = P * B ∧
      C = C_bar * P ∧
      IsObservable A_bar C_bar ∧
      minimalOrder A_bar C_bar = r ∧
      systemLag A_bar C_bar = systemLag A C ∧
      (∀ L : ℕ, ltiBehavior A_bar B_bar C_bar D L = ltiBehavior A B C D L) ∧
      (∀ L : ℕ, autonomousBehavior A_bar C_bar L = autonomousBehavior A C L) ∧
      (IsBehaviorallyControllable A B C → IsControllable A_bar B_bar) := by
  intro r
  let en := Fintype.equivFin n
  let ep := Fintype.equivFin p
  let A₀ := A.submatrix en.symm en.symm
  let C₀ := C.submatrix ep.symm en.symm
  have hobs_sub :
      observabilityMatrix A₀ C₀ =
        (observabilityMatrix A C).submatrix
          (Equiv.prodCongr (finCongr (Fintype.card_fin _)) ep.symm) en.symm := by
    ext ⟨k, i⟩ j
    rw [observabilityMatrix_apply, submatrix_apply, observabilityMatrix_apply]
    simp [A₀, C₀, submatrix_pow_equiv, submatrix_mul_equiv]
  have hrank0 : observabilityRank A₀ C₀ = r := by
    rw [observabilityRank_eq_rank, hobs_sub, _root_.Matrix.rank_submatrix,
      ← observabilityRank_eq_rank, ← minimalOrder_def]
  obtain ⟨P₂, A_bar, C₂, _, hP₂surj, hP₂A, hC₀⟩ := exists_kalman_observable_projection A₀ C₀
  let P : _root_.Matrix (Fin r) n K := P₂.submatrix (finCongr hrank0.symm) en
  let A_bar' : _root_.Matrix (Fin r) (Fin r) K :=
    A_bar.submatrix (finCongr hrank0.symm) (finCongr hrank0.symm)
  let C_bar : _root_.Matrix p (Fin r) K := C₂.submatrix ep (finCongr hrank0.symm)
  let B_bar : _root_.Matrix (Fin r) m K := P * B
  have hsurj : Function.Surjective P.mulVec := fun y ↦ by
    obtain ⟨x, hx⟩ := hP₂surj (fun i ↦ y (finCongr hrank0 i))
    refine ⟨x ∘ en, ?_⟩; ext i
    simpa [P, _root_.Matrix.mulVec, dotProduct, ← Equiv.sum_comp en.symm] using
      congrFun hx (finCongr hrank0.symm i)
  have hPA : P * A = A_bar' * P := by
    ext i j
    have hij := congrFun (congrFun hP₂A (finCongr hrank0.symm i)) (en j)
    have h1 : (P * A) i j = (P₂ * A₀) (finCongr hrank0.symm i) (en j) := by
      simp [P, A₀, _root_.Matrix.mul_apply, ← Equiv.sum_comp en.symm]
    have h2 : (A_bar' * P) i j = (A_bar * P₂) (finCongr hrank0.symm i) (en j) := by
      simp [A_bar', P, _root_.Matrix.mul_apply, ← Equiv.sum_comp (finCongr hrank0.symm)]
    rw [h1, h2, hij]
  have hC : C = C_bar * P := by
    ext i j
    have hij := congrFun (congrFun hC₀ (ep i)) (en j)
    have h2 : (C_bar * P) i j = (C₂ * P₂) (ep i) (en j) := by
      simp [C_bar, P, _root_.Matrix.mul_apply, ← Equiv.sum_comp (finCongr hrank0.symm)]
    rw [show C i j = C₀ (ep i) (en j) by simp [C₀], h2, hij]
  have hpow : ∀ k : ℕ, C * A ^ k = C_bar * A_bar' ^ k * P := fun k ↦ by
    induction k with
    | zero => simpa using hC
    | succ k ih =>
      calc
        C * A ^ (k + 1) = (C * A ^ k) * A := by rw [pow_succ, ← _root_.Matrix.mul_assoc]
        _ = C_bar * A_bar' ^ k * (P * A) := by rw [ih]; simp only [_root_.Matrix.mul_assoc]
        _ = C_bar * (A_bar' ^ k * A_bar') * P := by rw [hPA]; simp only [_root_.Matrix.mul_assoc]
        _ = C_bar * A_bar' ^ (k + 1) * P := by rw [← pow_succ]
  have hker_le : LinearMap.ker P.mulVecLin ≤ unobservableSubmodule A C := by
    intro x hx; rw [LinearMap.mem_ker, mulVecLin_apply] at hx; rw [mem_unobservableSubmodule_iff]
    intro k; rw [hpow k, ← mulVec_mulVec, hx, mulVec_zero]
  have hker_eq : LinearMap.ker P.mulVecLin = unobservableSubmodule A C := by
    have hrange : Module.finrank K (LinearMap.range P.mulVecLin) = r := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin]
    have h1 := P.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, hrange] at h1
    have h2 := finrank_unobservableSubmodule_add_observabilityRank A C
    rw [← minimalOrder_def] at h2
    exact Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
  have hobs : IsObservable A_bar' C_bar := by
    rw [isObservable_iff_forall_eq_zero]; intro z hz; obtain ⟨x, rfl⟩ := hsurj z
    have hx : x ∈ unobservableSubmodule A C := by
      rw [mem_unobservableSubmodule_iff]; intro k; rw [hpow k, ← mulVec_mulVec]; exact hz k
    rwa [← hker_eq, LinearMap.mem_ker, mulVecLin_apply] at hx
  have hord : minimalOrder A_bar' C_bar = r := by
    simpa using (minimalOrder_eq_card_iff_isObservable A_bar' C_bar).mpr hobs
  have htoep : ∀ L : ℕ, impulseToeplitz A_bar' B_bar C_bar D L = impulseToeplitz A B C D L :=
    fun L ↦ by
      ext q r0
      rw [impulseToeplitz_def, _root_.Matrix.of_apply, impulseToeplitz_def, _root_.Matrix.of_apply]
      split_ifs with hlt heq
      · rw [hpow]; simp only [_root_.Matrix.mul_assoc, B_bar]
      · rfl
      · rfl
  have hobs_mat :
      ∀ L : ℕ, observabilityMatrixUpTo A C L = observabilityMatrixUpTo A_bar' C_bar L * P :=
    fun L ↦ by
      ext q j
      calc
        observabilityMatrixUpTo A C L q j = (C * A ^ (q.1 : ℕ)) q.2 j := rfl
        _ = ((C_bar * A_bar' ^ (q.1 : ℕ)) * P) q.2 j := by rw [hpow q.1]
        _ = ∑ k : Fin r, (C_bar * A_bar' ^ (q.1 : ℕ)) q.2 k * P k j := _root_.Matrix.mul_apply
        _ = (observabilityMatrixUpTo A_bar' C_bar L * P) q j := rfl
  have haut : ∀ L : ℕ, autonomousBehavior A_bar' C_bar L = autonomousBehavior A C L := fun L ↦ by
    rw [autonomousBehavior_def, autonomousBehavior_def, hobs_mat L, _root_.Matrix.mulVecLin_mul,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  have hbeh : ∀ L : ℕ, ltiBehavior A_bar' B_bar C_bar D L = ltiBehavior A B C D L := fun L ↦ by
    ext ⟨u_s, y_s⟩; rw [mem_ltiBehavior_iff, mem_ltiBehavior_iff, htoep L]
    constructor
    · rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := hsurj z
      exact ⟨x, by rwa [hobs_mat L, ← mulVec_mulVec]⟩
    · rintro ⟨x, hx⟩; exact ⟨P *ᵥ x, by rwa [mulVec_mulVec, ← hobs_mat L]⟩
  have hrank_eq : ∀ L : ℕ,
      (observabilityMatrixUpTo A_bar' C_bar L).rank = (observabilityMatrixUpTo A C L).rank :=
    fun L ↦ by
      rw [← _root_.Matrix.finrank_range_mulVecLin, ← _root_.Matrix.finrank_range_mulVecLin,
        ← autonomousBehavior_def, ← autonomousBehavior_def, haut L]
  have hlag : systemLag A_bar' C_bar = systemLag A C := by
    have h1 := rank_observabilityMatrixUpTo_systemLag A C
    have h2 := rank_observabilityMatrixUpTo_systemLag A_bar' C_bar
    refine le_antisymm ?_ ?_
    · rw [← rank_observabilityMatrixUpTo_eq_minimalOrder_iff, hrank_eq, h1]; exact hord.symm
    · rw [← rank_observabilityMatrixUpTo_eq_minimalOrder_iff, ← hrank_eq, h2]; exact hord
  have hctrl : IsBehaviorallyControllable A B C → IsControllable A_bar' B_bar := fun hbc ↦ by
    rw [isControllable_iff, Submodule.eq_top_iff']; intro z; obtain ⟨x, rfl⟩ := hsurj z
    have hx : x ∈ reachableSubmodule A B ⊔ unobservableSubmodule A C := by
      rw [isBehaviorallyControllable_iff.mp hbc]; trivial
    obtain ⟨xr, hxr, xu, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    have hxu0 : P *ᵥ xu = 0 := by rwa [← hker_eq, LinearMap.mem_ker, mulVecLin_apply] at hxu
    rw [mulVec_add, hxu0, add_zero]
    exact reachableSubmodule_map_of_intertwining hPA xr hxr
  exact ⟨P, A_bar', B_bar, C_bar, hsurj, hker_eq, hPA, rfl, hC, hobs, hord, hlag, hbeh, haut,
    hctrl⟩

/-- Universal realization minimality (autonomous version): any realization `(A', C')` reproducing
the `|n|`-step autonomous behavior of `(A, C)` has state dimension at least `minimalOrder A C`. -/
theorem minimalOrder_le_of_autonomousBehavior_eq {n' : Type*} [Fintype n'] [DecidableEq n']
    {A : _root_.Matrix n n K} {C : _root_.Matrix p n K} {A' : _root_.Matrix n' n' K}
    {C' : _root_.Matrix p n' K}
    (h : autonomousBehavior A' C' (Fintype.card n) = autonomousBehavior A C (Fintype.card n)) :
    minimalOrder A C ≤ Fintype.card n' := by
  have h1 : Module.finrank K (autonomousBehavior A C (Fintype.card n)) = minimalOrder A C := by
    rw [autonomousBehavior_def, _root_.Matrix.finrank_range_mulVecLin,
      observabilityMatrixUpTo_card_eq_observabilityMatrix, minimalOrder_eq_rank]
  have h2 : Module.finrank K (autonomousBehavior A' C' (Fintype.card n)) ≤ Fintype.card n' := by
    rw [autonomousBehavior_def, _root_.Matrix.finrank_range_mulVecLin]
    exact (observabilityMatrixUpTo A' C' (Fintype.card n)).rank_le_card_width
  rw [h, h1] at h2; exact h2

/-- Universal realization minimality: any realization `(A', B', C', D')` reproducing the
`|n|`-step LTI behavior of `(A, B, C, D)` has state dimension at least `minimalOrder A C`. -/
theorem minimalOrder_le_of_ltiBehavior_eq [Fintype m] {n' : Type*} [Fintype n'] [DecidableEq n']
    {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} {A' : _root_.Matrix n' n' K} {B' : _root_.Matrix n' m K}
    {C' : _root_.Matrix p n' K} {D' : _root_.Matrix p m K}
    (h : ltiBehavior A' B' C' D' (Fintype.card n) = ltiBehavior A B C D (Fintype.card n)) :
    minimalOrder A C ≤ Fintype.card n' := by
  refine minimalOrder_le_of_autonomousBehavior_eq (A := A) (C := C) (A' := A') (C' := C') ?_
  ext y_s
  rw [← zero_pair_mem_ltiBehavior_iff_mem_autonomousBehavior A' B' C' D', h,
    zero_pair_mem_ltiBehavior_iff_mem_autonomousBehavior A B C D]

end RealizationAndMinimality

section LagUniqueness

variable {K n m p : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Initial-state uniqueness for observable systems when `systemLag A C ≤ T_ini`. -/
theorem eq_of_isObservable_of_systemLag_le
    {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} (hobs : IsObservable A C) {T_ini : ℕ}
    (hlag : systemLag A C ≤ T_ini) {x₀ x₀' : n → K} {u : ℕ → m → K}
    (hy : ∀ k : Fin T_ini, ltiOutput A B C D x₀ u k = ltiOutput A B C D x₀' u k) :
    x₀ = x₀' := by
  have hstack := stackTraj_eq_iff.mpr (funext hy)
  rw [stackTraj_ltiOutput_eq, stackTraj_ltiOutput_eq] at hstack
  have hker : x₀ - x₀' ∈ LinearMap.ker (observabilityMatrixUpTo A C T_ini).mulVecLin := by
    change observabilityMatrixUpTo A C T_ini *ᵥ (x₀ - x₀') = 0
    rw [mulVec_sub, sub_eq_zero]; exact add_right_cancel hstack
  rw [(ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff A C T_ini).mpr hlag,
    isObservable_iff.mp hobs, Submodule.mem_bot] at hker
  exact sub_eq_zero.mp hker

/-- Unique initial state reconstructing a feasible `T_ini`-step trajectory of an observable LTI
system when `systemLag A C ≤ T_ini`. -/
theorem existsUnique_initial_state_of_isObservable_of_systemLag_le
    {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} (hobs : IsObservable A C) {T_ini : ℕ}
    (hlag : systemLag A C ≤ T_ini) {u_ini : Fin T_ini → m → K} {y_ini : Fin T_ini → p → K}
    (hmem : (stackTraj u_ini, stackTraj y_ini) ∈ ltiBehavior A B C D T_ini) :
    ∃! x₀ : n → K, ∀ k : Fin T_ini,
      y_ini k = ltiOutput A B C D x₀ (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k := by
  obtain ⟨x₀, hx₀⟩ := stackTraj_mem_ltiBehavior_iff.mp hmem
  exact ⟨x₀, hx₀, fun x₀' hx₀' ↦
    (eq_of_isObservable_of_systemLag_le hobs hlag (fun k ↦ (hx₀ k).symm.trans (hx₀' k))).symm⟩

/-- Unique driven terminal state at time `T_ini` for an observable LTI system on a feasible
`T_ini`-step trajectory with `systemLag A C ≤ T_ini`. -/
theorem existsUnique_terminal_state_of_isObservable_of_systemLag_le
    {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} (hobs : IsObservable A C) {T_ini : ℕ}
    (hlag : systemLag A C ≤ T_ini) {u_ini : Fin T_ini → m → K} {y_ini : Fin T_ini → p → K}
    (hmem : (stackTraj u_ini, stackTraj y_ini) ∈ ltiBehavior A B C D T_ini) :
    ∃! x_T : n → K, ∃ x₀ : n → K,
      (∀ k : Fin T_ini,
        y_ini k =
          ltiOutput A B C D x₀ (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0) k) ∧
      x_T =
        controlTrajectory A B x₀ (fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0)
          T_ini := by
  obtain ⟨x₀, hx₀, huniq⟩ :=
    existsUnique_initial_state_of_isObservable_of_systemLag_le hobs hlag hmem
  let u_ext : ℕ → m → K := fun t ↦ if ht : t < T_ini then u_ini ⟨t, ht⟩ else 0
  refine ⟨controlTrajectory A B x₀ u_ext T_ini, ⟨x₀, hx₀, rfl⟩, ?_⟩
  rintro x_T ⟨x₀', hx₀', rfl⟩
  rw [huniq x₀' hx₀']

/-- **Future-output uniqueness from system lag.** For any LTI system `(A, B, C, D)`, once
`systemLag A C ≤ T_ini`, any two `(T_ini + N)`-step trajectories sharing `(u_ini, y_ini)` and
future input `u` must share the future output `y₁ = y₂`. -/
theorem eq_future_output_of_systemLag_le
    {A : _root_.Matrix n n K} {B : _root_.Matrix n m K} {C : _root_.Matrix p n K}
    {D : _root_.Matrix p m K} {T_ini N : ℕ} (hlag : systemLag A C ≤ T_ini)
    {u_ini : Fin T_ini → m → K} {u : Fin N → m → K}
    {y_ini : Fin T_ini → p → K} {y₁ y₂ : Fin N → p → K}
    (h₁ : (stackTraj (appendTraj u_ini u), stackTraj (appendTraj y_ini y₁)) ∈
      ltiBehavior A B C D (T_ini + N))
    (h₂ : (stackTraj (appendTraj u_ini u), stackTraj (appendTraj y_ini y₂)) ∈
      ltiBehavior A B C D (T_ini + N)) :
    y₁ = y₂ := by
  obtain ⟨x₁, hx₁⟩ := mem_ltiBehavior_iff.mp h₁
  obtain ⟨x₂, hx₂⟩ := mem_ltiBehavior_iff.mp h₂
  have hpast : observabilityMatrixUpTo A C T_ini *ᵥ (x₁ - x₂) = 0 := by
    ext ⟨i, a⟩
    have hi1 := congrFun hx₁ (Fin.castAdd N i, a)
    have hi2 := congrFun hx₂ (Fin.castAdd N i, a)
    have hdiff :
        (observabilityMatrixUpTo A C (T_ini + N) *ᵥ x₁) (Fin.castAdd N i, a) =
          (observabilityMatrixUpTo A C (T_ini + N) *ᵥ x₂) (Fin.castAdd N i, a) := by
      have hy : stackTraj (appendTraj y_ini y₁) (Fin.castAdd N i, a) =
          stackTraj (appendTraj y_ini y₂) (Fin.castAdd N i, a) := by simp
      rw [hi1, hi2] at hy; exact add_right_cancel hy
    rw [observabilityMatrixUpTo_mulVec_apply, observabilityMatrixUpTo_mulVec_apply] at hdiff
    rw [mulVec_sub, Pi.sub_apply, observabilityMatrixUpTo_mulVec_apply,
      observabilityMatrixUpTo_mulVec_apply]
    simpa [sub_eq_zero] using hdiff
  have hker : x₁ - x₂ ∈ LinearMap.ker (observabilityMatrixUpTo A C T_ini).mulVecLin := hpast
  rw [(ker_observabilityMatrixUpTo_eq_unobservableSubmodule_iff A C T_ini).mpr hlag,
    mem_unobservableSubmodule_iff] at hker
  have hobs_all :
      observabilityMatrixUpTo A C (T_ini + N) *ᵥ x₁ =
        observabilityMatrixUpTo A C (T_ini + N) *ᵥ x₂ := by
    ext ⟨k, a⟩; rw [observabilityMatrixUpTo_mulVec_apply, observabilityMatrixUpTo_mulVec_apply]
    simpa [mulVec_sub, sub_eq_zero] using congrFun (hker k) a
  have hfull : stackTraj (appendTraj y_ini y₁) = stackTraj (appendTraj y_ini y₂) := by
    rw [hx₁, hx₂, hobs_all]
  ext j a; simpa [stackTraj_appendTraj_natAdd] using congrFun hfull (Fin.natAdd T_ini j, a)

/-- Future-output uniqueness for autonomous LTI trajectories once `systemLag A C ≤ T_ini`. -/
theorem eq_future_autonomous_of_systemLag_le
    {A : _root_.Matrix n n K} {C : _root_.Matrix p n K}
    {T_ini N : ℕ} (hlag : systemLag A C ≤ T_ini)
    {y_ini : Fin T_ini → p → K} {y₁ y₂ : Fin N → p → K}
    (h₁ : stackTraj (appendTraj y_ini y₁) ∈ autonomousBehavior A C (T_ini + N))
    (h₂ : stackTraj (appendTraj y_ini y₂) ∈ autonomousBehavior A C (T_ini + N)) :
    y₁ = y₂ := by
  have hz : stackTraj (appendTraj (0 : Fin T_ini → Fin 0 → K) (0 : Fin N → Fin 0 → K)) = 0 := by
    ext ⟨k, a⟩; exact Fin.elim0 a
  have hlti1 :
      (stackTraj (appendTraj (0 : Fin T_ini → Fin 0 → K) (0 : Fin N → Fin 0 → K)),
        stackTraj (appendTraj y_ini y₁)) ∈
          ltiBehavior A (0 : _root_.Matrix n (Fin 0) K) C
            (0 : _root_.Matrix p (Fin 0) K) (T_ini + N) := by
    rw [hz]; exact (zero_pair_mem_ltiBehavior_iff_mem_autonomousBehavior _ _ _ _ _ _).mpr h₁
  have hlti2 :
      (stackTraj (appendTraj (0 : Fin T_ini → Fin 0 → K) (0 : Fin N → Fin 0 → K)),
        stackTraj (appendTraj y_ini y₂)) ∈
          ltiBehavior A (0 : _root_.Matrix n (Fin 0) K) C
            (0 : _root_.Matrix p (Fin 0) K) (T_ini + N) := by
    rw [hz]; exact (zero_pair_mem_ltiBehavior_iff_mem_autonomousBehavior _ _ _ _ _ _).mpr h₂
  exact eq_future_output_of_systemLag_le hlag hlti1 hlti2

end LagUniqueness

/-! ### Concrete lag witness over `ℚ` -/

section Witnesses

/-- Concrete observable `Fin 2` shift system over `ℚ` with `minimalOrder = 2` and
`systemLag = 2`. -/
private theorem exists_systemLag_two_fin_two_rat_witness :
    ∃ (A : _root_.Matrix (Fin 2) (Fin 2) ℚ) (C : _root_.Matrix (Fin 1) (Fin 2) ℚ),
      minimalOrder A C = 2 ∧ systemLag A C = 2 := by
  let A : _root_.Matrix (Fin 2) (Fin 2) ℚ :=
    _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let C : _root_.Matrix (Fin 1) (Fin 2) ℚ := _root_.Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  have hobs : IsObservable A C := by
    rw [isObservable_iff_forall_eq_zero]; intro v hv
    have hv0 : v 0 = 0 := by
      simpa [A, C, _root_.Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv 0) 0
    have hv1 : v 1 = 0 := by
      simpa [A, C, _root_.Matrix.mul_apply, _root_.Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] using congrFun (hv 1) 0
    ext i; fin_cases i <;> assumption
  have hord : minimalOrder A C = 2 := by
    simpa using (minimalOrder_eq_card_iff_isObservable A C).mpr hobs
  have hrank1 : (observabilityMatrixUpTo A C 1).rank < 2 := by
    have hle := (observabilityMatrixUpTo A C 1).rank_le_card_height
    simp only [Fintype.card_prod, Fintype.card_fin, mul_one] at hle; omega
  have hlag : systemLag A C = 2 := by
    have hle2 : systemLag A C ≤ 2 := by simpa using systemLag_le_card A C
    have hgt1 : ¬ systemLag A C ≤ 1 := fun h1 ↦ by
      have heq := (rank_observabilityMatrixUpTo_eq_minimalOrder_iff A C 1).mpr h1; omega
    omega
  exact ⟨A, C, hord, hlag⟩

end Witnesses

end PaperLib.Matrix
