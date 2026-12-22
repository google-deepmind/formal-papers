module

public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Discrete-Time Linear Trajectories, Kalman Submodules, and Cayley–Hamilton Truncation

This module develops the algebraic theory of discrete-time linear control systems
$x_{k+1} = A x_k + B u_k$ with linear observation $y_k = C x_k$ over commutative rings, handling
empty index types (`IsEmpty n`, `Fintype.card n = 0`) uniformly without extra nonemptiness
hypotheses:

1. **Discrete-time trajectories, forced-response maps, and Kalman submodules**: recursive state
   evolution `Matrix.controlTrajectory`, linearity and locality in `(x₀, u)`, the $N$-step forced
   response linear map `Matrix.forcedResponseLinearMap`, finite-horizon and infinite-horizon
   reachable submodules `Matrix.reachableSubmoduleUpTo` and `Matrix.reachableSubmodule`,
   controllability `Matrix.IsControllable`, finite-horizon and infinite-horizon unobservable
   submodules `Matrix.unobservableSubmoduleUpTo` and `Matrix.unobservableSubmodule`, and
   observability `Matrix.IsObservable`.
2. **Variation of constants, horizon reachability, and $A$-invariance**: explicit convolution sum
   `Matrix.controlTrajectory_eq_pow_add_sum`, exact image identity
   `Matrix.range_forcedResponseLinearMap`, directed union `Matrix.iSup_reachableSubmoduleUpTo`,
   control-existence characterizations of reachability and controllability, unforced output
   characterizations of unobservability, and $A$-invariance of Kalman submodules.
3. **Cayley–Hamilton finite-horizon truncation**: power-span bound `Matrix.pow_mem_span_range_card`
   via `Matrix.aeval_self_charpoly` and stabilization of `Matrix.reachableSubmoduleUpTo` and
   `Matrix.unobservableSubmoduleUpTo` at horizon `Fintype.card n`.

## Main declarations

- `Matrix.controlTrajectory`, `Matrix.forcedResponseLinearMap`,
  `Matrix.controlTrajectory_eq_pow_add_sum`, `Matrix.range_forcedResponseLinearMap`.
- `Matrix.reachableSubmoduleUpTo`, `Matrix.reachableSubmodule`, `Matrix.IsControllable`,
  `Matrix.unobservableSubmoduleUpTo`, `Matrix.unobservableSubmodule`, `Matrix.IsObservable`.
- `Matrix.pow_mem_span_range_card`, `Matrix.reachableSubmoduleUpTo_card`,
  `Matrix.unobservableSubmoduleUpTo_card`, `Matrix.isControllable_iff_reachableSubmoduleUpTo_card`,
  `Matrix.isObservable_iff_unobservableSubmoduleUpTo_card`.

## References

* Mingwang Zhao, *Analytical Factors for Describing the Control Ability of Linear Discrete-time
  Systems*, arXiv:2004.07982 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Discrete-time linear trajectories and forced-response maps -/

section Trajectory
variable {R n m : Type*} [CommRing R] [Fintype n] [Fintype m]

/-- Discrete-time linear state trajectory $x(k; A, B, x_0, u)$ starting at $x_0 \in R^n$ under
state transition matrix $A \in M_n(R)$, input matrix $B \in M_{n \times m}(R)$, and control
sequence $u : \mathbb{N} \to R^m$, defined recursively by $x(0) = x_0$ and
$x(k + 1) = A x(k) + B u(k)$. -/
def controlTrajectory (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R) (u : ℕ → m → R) :
    ℕ → n → R
  | 0 => x₀
  | k + 1 => A *ᵥ controlTrajectory A B x₀ u k + B *ᵥ u k

/-- Structural recursion characterization of `Matrix.controlTrajectory`. -/
theorem controlTrajectory_def (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) :
    controlTrajectory A B x₀ u = Nat.rec x₀ (fun k xk ↦ A *ᵥ xk + B *ᵥ u k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [controlTrajectory, ih]

/-- At time step $0$, `Matrix.controlTrajectory A B x₀ u` equals the initial state $x_0$. -/
@[simp, grind =]
lemma controlTrajectory_zero (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) :
    controlTrajectory A B x₀ u 0 = x₀ := rfl

/-- One-step state transition equation for `Matrix.controlTrajectory`:
$x(k + 1) = A x(k) + B u(k)$. -/
@[simp, grind =]
lemma controlTrajectory_succ (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (k : ℕ) :
    controlTrajectory A B x₀ u (k + 1) = A *ᵥ controlTrajectory A B x₀ u k + B *ᵥ u k := rfl

/-- From zero initial state under zero control, the state trajectory remains identically zero. -/
theorem controlTrajectory_zero_init_zero_control (A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    controlTrajectory A B 0 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Joint additivity of `Matrix.controlTrajectory` in the initial state and control sequence. -/
theorem controlTrajectory_add (A : Matrix n n R) (B : Matrix n m R) (x₀ y₀ : n → R)
    (u v : ℕ → m → R) (k : ℕ) :
    controlTrajectory A B (x₀ + y₀) (u + v) k =
      controlTrajectory A B x₀ u k + controlTrajectory A B y₀ v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [controlTrajectory_succ, ih, Pi.add_apply, mulVec_add]
    abel

/-- Joint scalar homogeneity of `Matrix.controlTrajectory` in the initial state and control
sequence. -/
theorem controlTrajectory_smul (A : Matrix n n R) (B : Matrix n m R) (c : R) (x₀ : n → R)
    (u : ℕ → m → R) (k : ℕ) :
    controlTrajectory A B (c • x₀) (c • u) k = c • controlTrajectory A B x₀ u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [controlTrajectory_succ, ih, Pi.smul_apply, mulVec_smul, smul_add]

/-- Joint negation of `Matrix.controlTrajectory` in the initial state and control sequence. -/
theorem controlTrajectory_neg (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (k : ℕ) :
    controlTrajectory A B (-x₀) (-u) k = -controlTrajectory A B x₀ u k := by
  simpa using controlTrajectory_smul A B (-1 : R) x₀ u k

/-- Joint subtraction of `Matrix.controlTrajectory` in the initial state and control sequence. -/
theorem controlTrajectory_sub (A : Matrix n n R) (B : Matrix n m R) (x₀ y₀ : n → R)
    (u v : ℕ → m → R) (k : ℕ) :
    controlTrajectory A B (x₀ - y₀) (u - v) k =
      controlTrajectory A B x₀ u k - controlTrajectory A B y₀ v k := by
  rw [sub_eq_add_neg, sub_eq_add_neg, controlTrajectory_add, controlTrajectory_neg,
    ← sub_eq_add_neg]

/-- Superposition decomposition of `Matrix.controlTrajectory` into unforced response plus zero-state
forced response. -/
theorem controlTrajectory_eq_zero_control_add_zero_init (A : Matrix n n R) (B : Matrix n m R)
    (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    controlTrajectory A B x₀ u k =
      controlTrajectory A B x₀ 0 k + controlTrajectory A B 0 u k := by
  simpa using controlTrajectory_add A B x₀ 0 0 u k

/-- Time-shift semigroup property of `Matrix.controlTrajectory`. -/
theorem controlTrajectory_add_time (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (N k : ℕ) :
    controlTrajectory A B x₀ u (N + k) =
      controlTrajectory A B (controlTrajectory A B x₀ u N) (fun j ↦ u (N + j)) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, controlTrajectory_succ, controlTrajectory_succ, ih]

/-- Locality (causality) of `Matrix.controlTrajectory`: the state at step $N$ depends only on the
control inputs $u(0), \dots, u(N - 1)$. -/
theorem controlTrajectory_congr {A : Matrix n n R} {B : Matrix n m R} {x₀ : n → R}
    {u v : ℕ → m → R} {N : ℕ} (huv : ∀ k < N, u k = v k) :
    controlTrajectory A B x₀ u N = controlTrajectory A B x₀ v N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [controlTrajectory_succ, controlTrajectory_succ,
      ih (fun k hk ↦ huv k (Nat.lt_succ_of_lt hk)), huv N (Nat.lt_succ_self N)]

/-- The $N$-step forced response $R$-linear map $\mathcal{R}_N(A, B) : (\mathbb{N} \to R^m)
\toₗ[R] R^n$ mapping a control sequence $u$ to $x(N; A, B, 0, u)$. -/
def forcedResponseLinearMap (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    (ℕ → m → R) →ₗ[R] (n → R) where
  toFun u := controlTrajectory A B 0 u N
  map_add' u v := by simpa using controlTrajectory_add A B 0 0 u v N
  map_smul' c u := by simpa using controlTrajectory_smul A B c 0 u N

/-- Underlying function characterization of `Matrix.forcedResponseLinearMap`. -/
theorem forcedResponseLinearMap_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    (forcedResponseLinearMap A B N : (ℕ → m → R) → (n → R)) =
      fun u ↦ controlTrajectory A B 0 u N := rfl

/-- Pointwise evaluation of `Matrix.forcedResponseLinearMap A B N` on a control sequence `u`. -/
@[simp, grind =]
lemma forcedResponseLinearMap_apply (A : Matrix n n R) (B : Matrix n m R) (N : ℕ)
    (u : ℕ → m → R) :
    forcedResponseLinearMap A B N u = controlTrajectory A B 0 u N := rfl

end Trajectory

/-! ### Kalman reachability and observability submodules and variation of constants -/

section KalmanReachability
variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]

/-- Under identically zero control, the state trajectory at step $k$ equals $A^k x_0$. -/
theorem controlTrajectory_zero_control (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (k : ℕ) :
    controlTrajectory A B x₀ 0 k = (A ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [controlTrajectory_succ, ih, Pi.zero_apply, mulVec_zero, add_zero, pow_succ', mulVec_mulVec]

/-- Discrete-time variation-of-constants formula:
$x(N; A, B, x_0, u) = A^N x_0 + \sum_{k=0}^{N-1} A^{N - 1 - k} B u(k)$. -/
theorem controlTrajectory_eq_pow_add_sum (A : Matrix n n R) (B : Matrix n m R) (x₀ : n → R)
    (u : ℕ → m → R) (N : ℕ) :
    controlTrajectory A B x₀ u N =
      (A ^ N) *ᵥ x₀ + ∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [controlTrajectory_succ, ih, mulVec_add, mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul,
      add_assoc, show A *ᵥ ∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k =
        ∑ k ∈ Finset.range N, A *ᵥ ((A ^ (N - 1 - k) * B) *ᵥ u k) from map_sum A.mulVecLin _ _]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show N - k = N - 1 - k + 1 by omega]

/-- Explicit convolution sum formula for the $N$-step forced response map $\mathcal{R}_N(A, B)$. -/
theorem forcedResponseLinearMap_eq_sum (A : Matrix n n R) (B : Matrix n m R) (u : ℕ → m → R)
    (N : ℕ) :
    forcedResponseLinearMap A B N u =
      ∑ k ∈ Finset.range N, (A ^ (N - 1 - k) * B) *ᵥ u k := by
  simp [forcedResponseLinearMap_apply, controlTrajectory_eq_pow_add_sum]

/-- The $N$-step reachable submodule $\mathscr{R}_N(A, B) = \sum_{k=0}^{N-1} \mathrm{im}(A^k B)$ of
$(A, B)$ in $R^n$. -/
def reachableSubmoduleUpTo (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    Submodule R (n → R) :=
  ⨆ k ∈ Finset.range N, LinearMap.range ((A ^ k * B).mulVecLin)

/-- Defining lattice expression for `Matrix.reachableSubmoduleUpTo`. -/
theorem reachableSubmoduleUpTo_def (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    reachableSubmoduleUpTo A B N =
      ⨆ k ∈ Finset.range N, LinearMap.range ((A ^ k * B).mulVecLin) := rfl

/-- The Kalman reachable submodule $\mathscr{R}(A, B) = \sum_{k \in \mathbb{N}} \mathrm{im}(A^k B)$
of $(A, B)$ in $R^n$. -/
def reachableSubmodule (A : Matrix n n R) (B : Matrix n m R) : Submodule R (n → R) :=
  ⨆ k : ℕ, LinearMap.range ((A ^ k * B).mulVecLin)

/-- Defining lattice expression for `Matrix.reachableSubmodule`. -/
theorem reachableSubmodule_def (A : Matrix n n R) (B : Matrix n m R) :
    reachableSubmodule A B = ⨆ k : ℕ, LinearMap.range ((A ^ k * B).mulVecLin) := rfl

/-- At horizon $0$, the finite-horizon reachable submodule $\mathscr{R}_0(A, B)$ is `⊥`. -/
@[simp, grind =]
lemma reachableSubmoduleUpTo_zero (A : Matrix n n R) (B : Matrix n m R) :
    reachableSubmoduleUpTo A B 0 = ⊥ := by
  simp [reachableSubmoduleUpTo]

/-- One-step horizon extension formula for `Matrix.reachableSubmoduleUpTo`. -/
theorem reachableSubmoduleUpTo_succ (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    reachableSubmoduleUpTo A B (N + 1) =
      reachableSubmoduleUpTo A B N ⊔ LinearMap.range ((A ^ N * B).mulVecLin) := by
  rw [reachableSubmoduleUpTo, Finset.range_add_one, Finset.iSup_insert, sup_comm]
  rfl

/-- Monotonicity of `Matrix.reachableSubmoduleUpTo` with respect to the horizon $N$. -/
theorem reachableSubmoduleUpTo_mono (A : Matrix n n R) (B : Matrix n m R) :
    Monotone (reachableSubmoduleUpTo A B) :=
  fun _ _ hN ↦ biSup_mono (Finset.range_mono hN)

/-- Every finite-horizon reachable submodule is contained in the Kalman reachable submodule. -/
theorem reachableSubmoduleUpTo_le_reachableSubmodule (A : Matrix n n R) (B : Matrix n m R)
    (N : ℕ) :
    reachableSubmoduleUpTo A B N ≤ reachableSubmodule A B :=
  iSup₂_le fun k _ ↦ le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * B).mulVecLin)) k

/-- For $k < N$, the image of $A^k B$ lies in `Matrix.reachableSubmoduleUpTo A B N`. -/
theorem range_pow_mul_le_reachableSubmoduleUpTo {A : Matrix n n R} {B : Matrix n m R} {k N : ℕ}
    (hk : k < N) :
    LinearMap.range ((A ^ k * B).mulVecLin) ≤ reachableSubmoduleUpTo A B N :=
  le_biSup (fun j ↦ LinearMap.range ((A ^ j * B).mulVecLin)) (Finset.mem_range.mpr hk)

/-- Generator membership in `Matrix.reachableSubmoduleUpTo`: $(A^k B) v \in \mathscr{R}_N(A, B)$
whenever $k < N$. -/
theorem pow_mul_mulVec_mem_reachableSubmoduleUpTo {A : Matrix n n R} {B : Matrix n m R} {k N : ℕ}
    (hk : k < N) (v : m → R) :
    (A ^ k * B) *ᵥ v ∈ reachableSubmoduleUpTo A B N :=
  range_pow_mul_le_reachableSubmoduleUpTo hk ⟨v, rfl⟩

/-- For every $k \in \mathbb{N}$, the image of $A^k B$ lies in `Matrix.reachableSubmodule A B`. -/
theorem range_pow_mul_le_reachableSubmodule (A : Matrix n n R) (B : Matrix n m R) (k : ℕ) :
    LinearMap.range ((A ^ k * B).mulVecLin) ≤ reachableSubmodule A B :=
  le_iSup (fun j : ℕ ↦ LinearMap.range ((A ^ j * B).mulVecLin)) k

/-- Generator membership in `Matrix.reachableSubmodule`: $(A^k B) v \in \mathscr{R}(A, B)$ for all
$k \in \mathbb{N}$ and $v \in R^m$. -/
theorem pow_mul_mulVec_mem_reachableSubmodule (A : Matrix n n R) (B : Matrix n m R) (k : ℕ)
    (v : m → R) :
    (A ^ k * B) *ᵥ v ∈ reachableSubmodule A B :=
  range_pow_mul_le_reachableSubmodule A B k ⟨v, rfl⟩

/-- Direct input vectors $B v$ belong to `Matrix.reachableSubmodule A B`. -/
theorem mulVec_mem_reachableSubmodule (A : Matrix n n R) (B : Matrix n m R) (v : m → R) :
    B *ᵥ v ∈ reachableSubmodule A B := by
  simpa using pow_mul_mulVec_mem_reachableSubmodule A B 0 v

/-- The pair $(A, B)$ is controllable (or reachable) over $R$ if its Kalman reachable submodule
equals the entire state module $R^n$. -/
def IsControllable (A : Matrix n n R) (B : Matrix n m R) : Prop :=
  reachableSubmodule A B = ⊤

/-- Defining proposition for `Matrix.IsControllable`. -/
theorem isControllable_def (A : Matrix n n R) (B : Matrix n m R) :
    IsControllable A B = (reachableSubmodule A B = ⊤) := rfl

/-- Characterization of `Matrix.IsControllable A B` as `reachableSubmodule A B = ⊤`. -/
@[simp, grind =]
lemma isControllable_iff {A : Matrix n n R} {B : Matrix n m R} :
    IsControllable A B ↔ reachableSubmodule A B = ⊤ := Iff.rfl

/-- The image of the $N$-step forced response map $\mathcal{R}_N(A, B)$ equals the $N$-step
reachable submodule $\mathscr{R}_N(A, B)$. -/
theorem range_forcedResponseLinearMap (A : Matrix n n R) (B : Matrix n m R) (N : ℕ) :
    LinearMap.range (forcedResponseLinearMap A B N) = reachableSubmoduleUpTo A B N := by
  refine le_antisymm ?_ (iSup₂_le fun j hj ↦ ?_)
  · rintro y ⟨u, rfl⟩
    rw [forcedResponseLinearMap_eq_sum]
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    exact pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) (u k)
  · have hjN : j < N := Finset.mem_range.mp hj
    rintro y ⟨v, rfl⟩
    refine ⟨fun k ↦ if k = N - 1 - j then v else 0, ?_⟩
    rw [forcedResponseLinearMap_eq_sum, Finset.sum_eq_single (N - 1 - j)]
    · simp [show N - 1 - (N - 1 - j) = j by omega, -Matrix.mulVecLin_mul]
    · intro k _ hne; simp [hne]
    · exact fun h ↦ (h (Finset.mem_range.mpr (by omega))).elim

/-- The supremum of all finite-horizon reachable submodules equals `Matrix.reachableSubmodule`. -/
theorem iSup_reachableSubmoduleUpTo (A : Matrix n n R) (B : Matrix n m R) :
    (⨆ N : ℕ, reachableSubmoduleUpTo A B N) = reachableSubmodule A B :=
  le_antisymm (iSup_le (reachableSubmoduleUpTo_le_reachableSubmodule A B))
    (iSup_le fun k ↦
      le_iSup_of_le (k + 1) (range_pow_mul_le_reachableSubmoduleUpTo (Nat.lt_succ_self k)))

/-- A state $x \in R^n$ belongs to $\mathscr{R}_N(A, B)$ if and only if some control sequence
steers $0$ to $x$ in $N$ steps. -/
theorem mem_reachableSubmoduleUpTo_iff_exists_control {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} {x : n → R} :
    x ∈ reachableSubmoduleUpTo A B N ↔ ∃ u : ℕ → m → R, controlTrajectory A B 0 u N = x := by
  rw [← range_forcedResponseLinearMap, LinearMap.mem_range]
  rfl

/-- A state $x \in R^n$ belongs to the Kalman reachable submodule $\mathscr{R}(A, B)$ if and only
if there exist a horizon $N \in \mathbb{N}$ and a control sequence $u : \mathbb{N} \to R^m$
steering $0$ to $x$ at step $N$. -/
theorem mem_reachableSubmodule_iff_exists_control {A : Matrix n n R} {B : Matrix n m R}
    {x : n → R} :
    x ∈ reachableSubmodule A B ↔ ∃ N : ℕ, ∃ u : ℕ → m → R, controlTrajectory A B 0 u N = x := by
  rw [← iSup_reachableSubmoduleUpTo,
    Submodule.mem_iSup_of_directed _ (reachableSubmoduleUpTo_mono A B).directed_le]
  simp_rw [mem_reachableSubmoduleUpTo_iff_exists_control]

/-- Zero-initial-state trajectory characterization of `Matrix.IsControllable`. -/
theorem isControllable_iff_forall_exists_control_zero {A : Matrix n n R} {B : Matrix n m R} :
    IsControllable A B ↔
      ∀ x : n → R, ∃ N : ℕ, ∃ u : ℕ → m → R, controlTrajectory A B 0 u N = x := by
  simp_rw [isControllable_iff, Submodule.eq_top_iff', mem_reachableSubmodule_iff_exists_control]

/-- Full state-to-state steering characterization of `Matrix.IsControllable`: $(A, B)$ is
controllable over $R$ if and only if every initial state $x_0 \in R^n$ can be steered to every
target state $x_f \in R^n$ in finite time. -/
theorem isControllable_iff_forall_exists_control {A : Matrix n n R} {B : Matrix n m R} :
    IsControllable A B ↔
      ∀ x₀ x_f : n → R, ∃ N : ℕ, ∃ u : ℕ → m → R, controlTrajectory A B x₀ u N = x_f := by
  refine ⟨fun h x₀ x_f ↦ ?_, fun h ↦ isControllable_iff_forall_exists_control_zero.mpr (h 0)⟩
  rw [isControllable_iff, ← iSup_reachableSubmoduleUpTo, Submodule.eq_top_iff'] at h
  have hex : ∀ i : n, ∃ N : ℕ, Pi.single i (1 : R) ∈ reachableSubmoduleUpTo A B N := fun i ↦ by
    simpa only [Submodule.mem_iSup_of_directed _ (reachableSubmoduleUpTo_mono A B).directed_le]
      using h (Pi.single i 1)
  choose f hf using hex
  let N : ℕ := Finset.univ.sup f
  have htop : ∀ y : n → R, y ∈ reachableSubmoduleUpTo A B N := fun y ↦ by
    rw [show y = ∑ i : n, y i • Pi.single i (1 : R) by ext j; simp [Pi.single_apply]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (y i)
      (reachableSubmoduleUpTo_mono A B (Finset.le_sup (Finset.mem_univ i)) (hf i))
  obtain ⟨u, hu⟩ := mem_reachableSubmoduleUpTo_iff_exists_control.mp (htop (x_f - (A ^ N) *ᵥ x₀))
  exact ⟨N, u, by rw [controlTrajectory_eq_zero_control_add_zero_init,
    controlTrajectory_zero_control, hu, add_sub_cancel]⟩

/-- The Kalman reachable submodule $\mathscr{R}(A, B)$ is $A$-invariant. -/
theorem map_mulVecLin_reachableSubmodule_le (A : Matrix n n R) (B : Matrix n m R) :
    Submodule.map A.mulVecLin (reachableSubmodule A B) ≤ reachableSubmodule A B := by
  rw [reachableSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun k ↦ ?_
  rintro y ⟨z, ⟨v, rfl⟩, rfl⟩
  change A *ᵥ ((A ^ k * B) *ᵥ v) ∈ reachableSubmodule A B
  rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
  exact pow_mul_mulVec_mem_reachableSubmodule A B (k + 1) v

end KalmanReachability

section KalmanObservability
variable {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The $N$-step unobservable submodule $\mathscr{U}_N(A, C) = \bigcap_{k=0}^{N-1} \ker(C A^k)$ of
$(A, C)$ in $R^n$. -/
def unobservableSubmoduleUpTo (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    Submodule R (n → R) :=
  ⨅ k ∈ Finset.range N, LinearMap.ker ((C * A ^ k).mulVecLin)

/-- Defining lattice expression for `Matrix.unobservableSubmoduleUpTo`. -/
theorem unobservableSubmoduleUpTo_def (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    unobservableSubmoduleUpTo A C N =
      ⨅ k ∈ Finset.range N, LinearMap.ker ((C * A ^ k).mulVecLin) := rfl

/-- The Kalman unobservable submodule $\mathscr{U}(A, C) = \bigcap_{k \in \mathbb{N}} \ker(C A^k)$
of $(A, C)$ in $R^n$. -/
def unobservableSubmodule (A : Matrix n n R) (C : Matrix p n R) : Submodule R (n → R) :=
  ⨅ k : ℕ, LinearMap.ker ((C * A ^ k).mulVecLin)

/-- Defining lattice expression for `Matrix.unobservableSubmodule`. -/
theorem unobservableSubmodule_def (A : Matrix n n R) (C : Matrix p n R) :
    unobservableSubmodule A C = ⨅ k : ℕ, LinearMap.ker ((C * A ^ k).mulVecLin) := rfl

/-- Membership characterization of `Matrix.unobservableSubmoduleUpTo`: $x \in \mathscr{U}_N(A, C)$
if and only if $(C A^k) x = 0$ for all $k < N$. -/
@[simp, grind =]
lemma mem_unobservableSubmoduleUpTo_iff {A : Matrix n n R} {C : Matrix p n R} {N : ℕ}
    {x : n → R} :
    x ∈ unobservableSubmoduleUpTo A C N ↔ ∀ k < N, (C * A ^ k) *ᵥ x = 0 := by
  simp [unobservableSubmoduleUpTo, -Matrix.mulVecLin_mul]

/-- Membership characterization of `Matrix.unobservableSubmodule`: $x \in \mathscr{U}(A, C)$ if
and only if $(C A^k) x = 0$ for all $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma mem_unobservableSubmodule_iff {A : Matrix n n R} {C : Matrix p n R} {x : n → R} :
    x ∈ unobservableSubmodule A C ↔ ∀ k : ℕ, (C * A ^ k) *ᵥ x = 0 := by
  simp [unobservableSubmodule, -Matrix.mulVecLin_mul]

/-- At horizon $0$, the finite-horizon unobservable submodule $\mathscr{U}_0(A, C)$ is `⊤`. -/
@[simp, grind =]
lemma unobservableSubmoduleUpTo_zero (A : Matrix n n R) (C : Matrix p n R) :
    unobservableSubmoduleUpTo A C 0 = ⊤ := by
  simp [unobservableSubmoduleUpTo]

/-- One-step horizon extension formula for `Matrix.unobservableSubmoduleUpTo`. -/
theorem unobservableSubmoduleUpTo_succ (A : Matrix n n R) (C : Matrix p n R) (N : ℕ) :
    unobservableSubmoduleUpTo A C (N + 1) =
      unobservableSubmoduleUpTo A C N ⊓ LinearMap.ker ((C * A ^ N).mulVecLin) := by
  rw [unobservableSubmoduleUpTo, Finset.range_add_one, Finset.iInf_insert, inf_comm]
  rfl

/-- Antitonicity of `Matrix.unobservableSubmoduleUpTo` with respect to the horizon $N$. -/
theorem unobservableSubmoduleUpTo_anti (A : Matrix n n R) (C : Matrix p n R) :
    Antitone (unobservableSubmoduleUpTo A C) :=
  fun _ _ hN _ hx ↦ mem_unobservableSubmoduleUpTo_iff.mpr fun k hk ↦
    mem_unobservableSubmoduleUpTo_iff.mp hx k (lt_of_lt_of_le hk hN)

/-- The Kalman unobservable submodule is contained in every finite-horizon unobservable
submodule. -/
theorem unobservableSubmodule_le_unobservableSubmoduleUpTo (A : Matrix n n R) (C : Matrix p n R)
    (N : ℕ) :
    unobservableSubmodule A C ≤ unobservableSubmoduleUpTo A C N :=
  fun _ hx ↦ mem_unobservableSubmoduleUpTo_iff.mpr fun k _ ↦ mem_unobservableSubmodule_iff.mp hx k

/-- The infimum of all finite-horizon unobservable submodules equals the Kalman unobservable
submodule. -/
theorem iInf_unobservableSubmoduleUpTo (A : Matrix n n R) (C : Matrix p n R) :
    (⨅ N : ℕ, unobservableSubmoduleUpTo A C N) = unobservableSubmodule A C :=
  le_antisymm
    (fun _ hx ↦ mem_unobservableSubmodule_iff.mpr fun k ↦
      mem_unobservableSubmoduleUpTo_iff.mp ((Submodule.mem_iInf _).mp hx (k + 1)) k
        (Nat.lt_succ_self k))
    (le_iInf (unobservableSubmodule_le_unobservableSubmoduleUpTo A C))

/-- The pair $(A, C)$ is observable over $R$ if its Kalman unobservable submodule is $\{0\}$. -/
def IsObservable (A : Matrix n n R) (C : Matrix p n R) : Prop :=
  unobservableSubmodule A C = ⊥

/-- Defining proposition for `Matrix.IsObservable`. -/
theorem isObservable_def (A : Matrix n n R) (C : Matrix p n R) :
    IsObservable A C = (unobservableSubmodule A C = ⊥) := rfl

/-- Characterization of `Matrix.IsObservable A C` as `unobservableSubmodule A C = ⊥`. -/
@[simp, grind =]
lemma isObservable_iff {A : Matrix n n R} {C : Matrix p n R} :
    IsObservable A C ↔ unobservableSubmodule A C = ⊥ := Iff.rfl

/-- Elementwise kernel characterization of `Matrix.IsObservable`. -/
theorem isObservable_iff_forall_eq_zero {A : Matrix n n R} {C : Matrix p n R} :
    IsObservable A C ↔ ∀ x : n → R, (∀ k : ℕ, (C * A ^ k) *ᵥ x = 0) → x = 0 := by
  simp [isObservable_iff, Submodule.eq_bot_iff]

/-- The Kalman unobservable submodule $\mathscr{U}(A, C)$ is $A$-invariant. -/
theorem map_mulVecLin_unobservableSubmodule_le (A : Matrix n n R) (C : Matrix p n R) :
    Submodule.map A.mulVecLin (unobservableSubmodule A C) ≤ unobservableSubmodule A C := by
  rintro y ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, mem_unobservableSubmodule_iff] at hx
  rw [mem_unobservableSubmodule_iff]
  intro k
  change (C * A ^ k) *ᵥ (A *ᵥ x) = 0
  rw [mulVec_mulVec, Matrix.mul_assoc, ← pow_succ]
  exact hx (k + 1)

/-- Output along an unforced state trajectory equals $(C A^k) x_0$. -/
theorem mulVec_controlTrajectory_zero_control [Fintype m] (A : Matrix n n R) (B : Matrix n m R)
    (C : Matrix p n R) (x₀ : n → R) (k : ℕ) :
    C *ᵥ controlTrajectory A B x₀ 0 k = (C * A ^ k) *ᵥ x₀ := by
  rw [controlTrajectory_zero_control, mulVec_mulVec]

/-- Unforced output characterization of `Matrix.unobservableSubmoduleUpTo`: $x_0 \in
\mathscr{U}_N(A, C)$ if and only if $C x(k; A, B, x_0, 0) = 0$ for all $k < N$. -/
theorem mem_unobservableSubmoduleUpTo_iff_controlTrajectory [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (N : ℕ) (x₀ : n → R) :
    x₀ ∈ unobservableSubmoduleUpTo A C N ↔
      ∀ k < N, C *ᵥ controlTrajectory A B x₀ 0 k = 0 := by
  simp_rw [mulVec_controlTrajectory_zero_control, mem_unobservableSubmoduleUpTo_iff]

/-- Unforced output characterization of `Matrix.unobservableSubmodule`: $x_0 \in \mathscr{U}(A, C)$
if and only if $C x(k; A, B, x_0, 0) = 0$ for all $k \in \mathbb{N}$. -/
theorem mem_unobservableSubmodule_iff_controlTrajectory [Fintype m] (A : Matrix n n R)
    (B : Matrix n m R) (C : Matrix p n R) (x₀ : n → R) :
    x₀ ∈ unobservableSubmodule A C ↔ ∀ k : ℕ, C *ᵥ controlTrajectory A B x₀ 0 k = 0 := by
  simp_rw [mulVec_controlTrajectory_zero_control, mem_unobservableSubmodule_iff]

end KalmanObservability

/-! ### Cayley–Hamilton finite-horizon truncation -/

section CayleyHamilton
variable {R n m p : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- By the Cayley–Hamilton theorem, every matrix power $A^k$ ($k \in \mathbb{N}$) lies in the
$R$-linear span of $\{A^j : 0 \le j < |n|\}$ inside $M_n(R)$ (including when $|n| = 0$). -/
theorem pow_mem_span_range_card (A : Matrix n n R) (k : ℕ) :
    A ^ k ∈ Submodule.span R ((fun j ↦ A ^ j) '' ↑(Finset.range (Fintype.card n))) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [Subsingleton.elim (A ^ k) 0]; exact Submodule.zero_mem _
  let d : ℕ := Fintype.card n
  let S : Submodule R (Matrix n n R) :=
    Submodule.span R ((fun j ↦ A ^ j) '' ↑(Finset.range d))
  have hchar : A ^ d = -∑ j ∈ Finset.range d, A.charpoly.coeff j • A ^ j := by
    have heval := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim,
      Finset.sum_range_succ] at heval
    have hlead : A.charpoly.coeff (Fintype.card n) = 1 :=
      A.charpoly_natDegree_eq_dim ▸ A.charpoly_monic.leadingCoeff
    rwa [hlead, one_smul, add_comm, add_eq_zero_iff_eq_neg] at heval
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < d
    · exact Submodule.subset_span ⟨k, Finset.mem_range.mpr hk, rfl⟩
    · rw [show A ^ k = A ^ (k - d) * A ^ d by rw [← pow_add, Nat.sub_add_cancel (by omega)],
        hchar, mul_neg, Finset.mul_sum]
      refine Submodule.neg_mem S (Submodule.sum_mem S fun j hj ↦ ?_)
      have hj' : j < d := Finset.mem_range.mp hj
      rw [mul_smul_comm, ← pow_add]
      exact Submodule.smul_mem S _ (ih (k - d + j) (by omega))

/-- At horizon $|n|$, the reachable submodule $\mathscr{R}_{|n|}(A, B)$ already equals the full
Kalman reachable submodule $\mathscr{R}(A, B)$. -/
theorem reachableSubmoduleUpTo_card [Fintype m] (A : Matrix n n R) (B : Matrix n m R) :
    reachableSubmoduleUpTo A B (Fintype.card n) = reachableSubmodule A B := by
  refine le_antisymm (reachableSubmoduleUpTo_le_reachableSubmodule A B _) (iSup_le fun k ↦ ?_)
  rintro y ⟨v, rfl⟩
  refine Submodule.span_induction
    (p := fun M _ ↦ (M * B) *ᵥ v ∈ reachableSubmoduleUpTo A B (Fintype.card n))
    (fun _ hM ↦ by
      rcases hM with ⟨j, hj, rfl⟩
      exact pow_mul_mulVec_mem_reachableSubmoduleUpTo (Finset.mem_range.mp hj) v)
    (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.add_mul, add_mulVec]; exact add_mem h₁ h₂)
    (fun c _ _ hM ↦ by rw [Matrix.smul_mul, smul_mulVec]; exact Submodule.smul_mem _ c hM)
    (pow_mem_span_range_card A k)

/-- For every horizon $N \ge |n|$, $\mathscr{R}_N(A, B) = \mathscr{R}(A, B)$. -/
theorem reachableSubmoduleUpTo_eq_of_card_le [Fintype m] {A : Matrix n n R} {B : Matrix n m R}
    {N : ℕ} (hN : Fintype.card n ≤ N) :
    reachableSubmoduleUpTo A B N = reachableSubmodule A B :=
  le_antisymm (reachableSubmoduleUpTo_le_reachableSubmodule A B N)
    (reachableSubmoduleUpTo_card A B ▸ reachableSubmoduleUpTo_mono A B hN)

/-- At horizon $|n|$, the unobservable submodule $\mathscr{U}_{|n|}(A, C)$ already equals the full
Kalman unobservable submodule $\mathscr{U}(A, C)$. -/
theorem unobservableSubmoduleUpTo_card (A : Matrix n n R) (C : Matrix p n R) :
    unobservableSubmoduleUpTo A C (Fintype.card n) = unobservableSubmodule A C := by
  refine le_antisymm (fun x hx ↦ ?_) (unobservableSubmodule_le_unobservableSubmoduleUpTo A C _)
  rw [mem_unobservableSubmoduleUpTo_iff] at hx
  rw [mem_unobservableSubmodule_iff]
  intro k
  refine Submodule.span_induction (p := fun M _ ↦ (C * M) *ᵥ x = 0)
    (fun _ hM ↦ by rcases hM with ⟨j, hj, rfl⟩; exact hx j (Finset.mem_range.mp hj)) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.mul_add, add_mulVec, h₁, h₂, add_zero])
    (fun _ _ _ hM ↦ by rw [Matrix.mul_smul, smul_mulVec, hM, smul_zero])
    (pow_mem_span_range_card A k)

/-- For every horizon $N \ge |n|$, $\mathscr{U}_N(A, C) = \mathscr{U}(A, C)$. -/
theorem unobservableSubmoduleUpTo_eq_of_card_le {A : Matrix n n R} {C : Matrix p n R} {N : ℕ}
    (hN : Fintype.card n ≤ N) :
    unobservableSubmoduleUpTo A C N = unobservableSubmodule A C :=
  le_antisymm
    (unobservableSubmoduleUpTo_card A C ▸ unobservableSubmoduleUpTo_anti A C hN)
    (unobservableSubmodule_le_unobservableSubmoduleUpTo A C N)

/-- Kalman finite-horizon controllability criterion: $(A, B)$ is controllable over $R$ if and only
if $\mathscr{R}_{|n|}(A, B) = R^n$. -/
theorem isControllable_iff_reachableSubmoduleUpTo_card [Fintype m] {A : Matrix n n R}
    {B : Matrix n m R} :
    IsControllable A B ↔ reachableSubmoduleUpTo A B (Fintype.card n) = ⊤ := by
  rw [isControllable_iff, reachableSubmoduleUpTo_card]

/-- Kalman finite-horizon observability criterion: $(A, C)$ is observable over $R$ if and only if
$\mathscr{U}_{|n|}(A, C) = \{0\}$. -/
theorem isObservable_iff_unobservableSubmoduleUpTo_card {A : Matrix n n R} {C : Matrix p n R} :
    IsObservable A C ↔ unobservableSubmoduleUpTo A C (Fintype.card n) = ⊥ := by
  rw [isObservable_iff, unobservableSubmoduleUpTo_card]

end CayleyHamilton

end Matrix
