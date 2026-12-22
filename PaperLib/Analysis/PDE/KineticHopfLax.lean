module

public import PaperLib.Analysis.Viscosity.HamiltonJacobi
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import PaperLib.Analysis.PDE.KineticVariational.DoublingComparison
import PaperLib.Analysis.PDE.KineticVariational.ViscosityExistence
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Kinetic Hopf–Lax Formula and Constrained Nonlocal Hamilton–Jacobi Viscosity Solutions

Variational trajectory representation and viscosity solution theory for the constrained nonlocal
kinetic Hamilton–Jacobi system arising in the hyperbolic-parabolic large deviation limit of
kinetic BGK and run-and-tumble equations on a real inner product space $E$:
$$
\begin{cases}
  \max\Bigl(\partial_t u(t, x, v) + \langle v, \nabla_x u(t, x, v) \rangle - 1,\;
    u(t, x, v) - \inf_{w \in E} u(t, x, w) - \tfrac{1}{2}\lVert v \rVert^2\Bigr) = 0, \\
  \partial_t \Bigl(\inf_{w \in E} u(t, x, w)\Bigr) \le 0, \\
  \partial_t \Bigl(\inf_{w \in E} u(t, x, w)\Bigr) = 0
    \quad \text{whenever } \mathrm{argmin}_{w \in E} u(t, x, w) = \{0\}.
\end{cases}
$$

## Main declarations

* **Piecewise-linear velocity-jump trajectories & kinetic Hopf–Lax formula** (`PDE`):
  `KineticVelocityPath`, `KineticVelocityPath.initVel`, `KineticVelocityPath.endVel`,
  `KineticVelocityPath.segDur`, `KineticVelocityPath.endPos`, `KineticVelocityPath.const`,
  `KineticVelocityPath.map`, `kineticAction`, `kineticHopfLax`, `kineticVelocityMin`,
  `kineticRelaxedInit`, `kineticHopfLax_zero`, `kineticHopfLax_equilibrium`,
  `abs_kineticHopfLax_sub_norm_sq_div_two_le`, `kineticHopfLax_comp_linearIsometryEquiv`,
  `realEquivFin1`.
* **Constrained nonlocal kinetic Hamilton–Jacobi viscosity predicates** (`PDE`):
  `IsKineticHJSubsolution`, `IsKineticHJSupersolution`, `IsKineticHJSolution`,
  `IsKineticHJCauchySolution`.
* **Base-case and sharpness theorems** (`PDE`):
  `isKineticHJSolution_equilibrium`, `isKineticHJCauchySolution_equilibrium`,
  `isKineticHJSubsolution_zero`, `not_isKineticHJSupersolution_zero`,
  `equilibriumSubInv`, `isKineticHJSubsolution_equilibriumSubInv`,
  `not_isKineticHJSupersolution_equilibriumSubInv`, `not_isKineticHJSolution_equilibriumSubInv`.
* **Variational existence, comparison uniqueness, and identification** (`PDE`):
  `bouin_calvez_grenier_nadin_hopfLax_viscosity`, `bouin_calvez_grenier_nadin_uniqueness`,
  `eq_kineticHopfLax_of_isKineticHJCauchySolution`.

## References

* Hélène Hivert, Tino Laidin, *Numerical analysis of the large deviation regime of a kinetic
  equation with a nonlocal Hamilton-Jacobi limit*, arXiv:2509.10323 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped BigOperators Gradient

namespace PDE

universe u v

/-! ### Section 1: Piecewise-Linear Velocity-Jump Trajectories and Kinetic Hopf–Lax Formula -/

private lemma fin_sum_sub_castSucc :
    ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
      ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0
  | 0, _ => by simp
  | _ + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [fin_sum_sub_castSucc (fun k ↦ f k.castSucc)]
    simp

/-- A piecewise-linear velocity-jump trajectory on `[0, T]` in phase space `E × E`, given by an
initial position `startPos`, a strictly increasing sequence of `numJumps` jump times in `(0, T]`,
and distinct consecutive velocities on the `numJumps + 1` intervals. -/
structure KineticVelocityPath (E : Type u) (T : ℝ) where
  /-- Initial spatial position at time `0`. -/
  startPos : E
  /-- Number of velocity jumps on `(0, T]`. -/
  numJumps : ℕ
  /-- Partition of jump times `0 = t_0 < t_1 < ⋯ < t_n ≤ T`. -/
  jumpTime : Fin (numJumps + 1) → ℝ
  /-- Piecewise constant velocity on each interval `[t_k, t_{k+1})`. -/
  vel : Fin (numJumps + 1) → E
  /-- The initial partition point is `0`. -/
  jumpTime_zero : jumpTime 0 = 0
  /-- Jump times are strictly increasing. -/
  strictMono_jumpTime : StrictMono jumpTime
  /-- The final jump time does not exceed the horizon `T`. -/
  jumpTime_last_le : jumpTime (Fin.last numJumps) ≤ T
  /-- Consecutive velocities across every jump are distinct. -/
  vel_ne : ∀ k : Fin numJumps, vel k.castSucc ≠ vel k.succ

/-- Extensionality for `KineticVelocityPath`. -/
@[ext (iff := false)]
theorem KineticVelocityPath.ext {E : Type u} {T : ℝ} {γ₁ γ₂ : KineticVelocityPath E T}
    (hpos : γ₁.startPos = γ₂.startPos) (hn : γ₁.numJumps = γ₂.numJumps)
    (ht : ∀ k : Fin (γ₁.numJumps + 1),
      γ₁.jumpTime k = γ₂.jumpTime (Fin.cast (congrArg (· + 1) hn) k))
    (hv : ∀ k : Fin (γ₁.numJumps + 1),
      γ₁.vel k = γ₂.vel (Fin.cast (congrArg (· + 1) hn) k)) :
    γ₁ = γ₂ := by
  cases γ₁
  cases γ₂
  simp only at hpos hn
  subst hpos hn
  congr 1 <;> funext k <;> [exact ht k; exact hv k]

/-- Existence of a `KineticVelocityPath E T` implies `0 ≤ T`. -/
theorem KineticVelocityPath.horizon_nonneg {E : Type u} {T : ℝ}
    (γ : KineticVelocityPath E T) : 0 ≤ T := by
  have h0 : γ.jumpTime 0 ≤ γ.jumpTime (Fin.last γ.numJumps) :=
    γ.strictMono_jumpTime.monotone (Fin.zero_le _)
  linarith [γ.jumpTime_zero, γ.jumpTime_last_le]

/-- At horizon `T ≤ 0`, no velocity jumps can occur (`γ.numJumps = 0`). -/
theorem KineticVelocityPath.numJumps_eq_zero_of_nonpos {E : Type u} {T : ℝ}
    (γ : KineticVelocityPath E T) (hT : T ≤ 0) : γ.numJumps = 0 := by
  by_contra hne
  have hpos : (0 : Fin (γ.numJumps + 1)) < Fin.last γ.numJumps :=
    Fin.pos_iff_ne_zero.mpr (by simp [Fin.ext_iff, hne])
  have hlt : γ.jumpTime 0 < γ.jumpTime (Fin.last γ.numJumps) := γ.strictMono_jumpTime hpos
  linarith [γ.jumpTime_zero, γ.jumpTime_last_le]

/-- Initial velocity `γ.vel 0` of a velocity-jump trajectory. -/
def KineticVelocityPath.initVel {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T) : E :=
  γ.vel 0

/-- Definitional unfolding of `KineticVelocityPath.initVel`. -/
theorem KineticVelocityPath.initVel_def (E : Type u) (T : ℝ) :
    KineticVelocityPath.initVel (E := E) (T := T) = fun γ ↦ γ.vel 0 := by
  rfl

@[simp, grind =]
theorem KineticVelocityPath.initVel_apply {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T) :
    γ.initVel = γ.vel 0 := by
  rfl

/-- Terminal velocity `γ.vel (Fin.last γ.numJumps)` of a velocity-jump trajectory. -/
def KineticVelocityPath.endVel {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T) : E :=
  γ.vel (Fin.last γ.numJumps)

/-- Definitional unfolding of `KineticVelocityPath.endVel`. -/
theorem KineticVelocityPath.endVel_def (E : Type u) (T : ℝ) :
    KineticVelocityPath.endVel (E := E) (T := T) = fun γ ↦ γ.vel (Fin.last γ.numJumps) := by
  rfl

@[simp, grind =]
theorem KineticVelocityPath.endVel_apply {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T) :
    γ.endVel = γ.vel (Fin.last γ.numJumps) := by
  rfl

/-- Duration `t_{k+1} - t_k` of the `k`-th constant-velocity segment of `γ` (with `t_{n+1} = T`). -/
def KineticVelocityPath.segDur {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T)
    (k : Fin (γ.numJumps + 1)) : ℝ :=
  Fin.lastCases T (fun i : Fin γ.numJumps ↦ γ.jumpTime i.succ) k - γ.jumpTime k

/-- Definitional unfolding of `KineticVelocityPath.segDur`. -/
theorem KineticVelocityPath.segDur_def (E : Type u) (T : ℝ) :
    KineticVelocityPath.segDur (E := E) (T := T) = fun γ k ↦
      Fin.lastCases T (fun i : Fin γ.numJumps ↦ γ.jumpTime i.succ) k - γ.jumpTime k := by
  rfl

@[simp, grind =]
theorem KineticVelocityPath.segDur_apply {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T)
    (k : Fin (γ.numJumps + 1)) :
    γ.segDur k =
      Fin.lastCases T (fun i : Fin γ.numJumps ↦ γ.jumpTime i.succ) k - γ.jumpTime k := by
  rfl

/-- Duration of an interior segment `k.castSucc` equals `jumpTime k.succ - jumpTime k.castSucc`. -/
theorem KineticVelocityPath.segDur_castSucc {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T)
    (k : Fin γ.numJumps) :
    γ.segDur k.castSucc = γ.jumpTime k.succ - γ.jumpTime k.castSucc := by
  simp [KineticVelocityPath.segDur_apply]

/-- Duration of the terminal segment `Fin.last γ.numJumps` equals
`T - jumpTime (Fin.last γ.numJumps)`. -/
theorem KineticVelocityPath.segDur_last {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T) :
    γ.segDur (Fin.last γ.numJumps) = T - γ.jumpTime (Fin.last γ.numJumps) := by
  simp [KineticVelocityPath.segDur_apply]

/-- Every segment duration of a `KineticVelocityPath` is nonnegative. -/
theorem KineticVelocityPath.segDur_nonneg {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T)
    (k : Fin (γ.numJumps + 1)) : 0 ≤ γ.segDur k := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [γ.segDur_last]
    exact sub_nonneg.mpr γ.jumpTime_last_le
  · rw [γ.segDur_castSucc]
    exact sub_nonneg.mpr (γ.strictMono_jumpTime.monotone (Fin.castSucc_le_succ i))

/-- The segment durations of a `KineticVelocityPath E T` sum to `T`. -/
theorem KineticVelocityPath.sum_segDur {E : Type u} {T : ℝ} (γ : KineticVelocityPath E T) :
    ∑ k : Fin (γ.numJumps + 1), γ.segDur k = T := by
  rw [Fin.sum_univ_castSucc, γ.segDur_last]
  simp_rw [γ.segDur_castSucc]
  rw [fin_sum_sub_castSucc γ.jumpTime, γ.jumpTime_zero]
  ring

/-- Terminal spatial position `startPos + ∑ k, segDur k • vel k` at time `T`. -/
def KineticVelocityPath.endPos {E : Type u} [AddCommGroup E] [Module ℝ E] {T : ℝ}
    (γ : KineticVelocityPath E T) : E :=
  γ.startPos + ∑ k : Fin (γ.numJumps + 1), γ.segDur k • γ.vel k

/-- Definitional unfolding of `KineticVelocityPath.endPos`. -/
theorem KineticVelocityPath.endPos_def (E : Type u) [AddCommGroup E] [Module ℝ E] (T : ℝ) :
    KineticVelocityPath.endPos (E := E) (T := T) =
      fun γ ↦ γ.startPos + ∑ k : Fin (γ.numJumps + 1), γ.segDur k • γ.vel k := by
  rfl

@[simp, grind =]
theorem KineticVelocityPath.endPos_apply {E : Type u} [AddCommGroup E] [Module ℝ E] {T : ℝ}
    (γ : KineticVelocityPath E T) :
    γ.endPos = γ.startPos + ∑ k : Fin (γ.numJumps + 1), γ.segDur k • γ.vel k := by
  rfl

/-- Zero-jump free-transport trajectory on `[0, T]` starting at `y` with constant velocity `v`. -/
def KineticVelocityPath.const {E : Type u} {T : ℝ} (hT : 0 ≤ T) (y v : E) :
    KineticVelocityPath E T where
  startPos := y
  numJumps := 0
  jumpTime := fun _ ↦ 0
  vel := fun _ ↦ v
  jumpTime_zero := rfl
  strictMono_jumpTime := fun i j hij ↦ by
    exact absurd hij (by rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl _)
  jumpTime_last_le := hT
  vel_ne := fun k ↦ Fin.elim0 k

@[simp]
theorem KineticVelocityPath.const_startPos {E : Type u} {T : ℝ} (hT : 0 ≤ T) (y v : E) :
    (KineticVelocityPath.const hT y v).startPos = y := by
  rfl

@[simp]
theorem KineticVelocityPath.const_numJumps {E : Type u} {T : ℝ} (hT : 0 ≤ T) (y v : E) :
    (KineticVelocityPath.const hT y v).numJumps = 0 := by
  rfl

/-- Initial velocity of `KineticVelocityPath.const hT y v` is `v`. -/
theorem KineticVelocityPath.const_initVel {E : Type u} {T : ℝ} (hT : 0 ≤ T) (y v : E) :
    (KineticVelocityPath.const hT y v).initVel = v := by
  rfl

/-- Terminal velocity of `KineticVelocityPath.const hT y v` is `v`. -/
theorem KineticVelocityPath.const_endVel {E : Type u} {T : ℝ} (hT : 0 ≤ T) (y v : E) :
    (KineticVelocityPath.const hT y v).endVel = v := by
  rfl

/-- Terminal spatial position of `KineticVelocityPath.const hT y v` is `y + T • v`. -/
theorem KineticVelocityPath.const_endPos {E : Type u} [AddCommGroup E] [Module ℝ E] {T : ℝ}
    (hT : 0 ≤ T) (y v : E) :
    (KineticVelocityPath.const hT y v).endPos = y + T • v := by
  rw [KineticVelocityPath.endPos_apply]
  change y + ∑ k : Fin 1, (KineticVelocityPath.const hT y v).segDur k • v = y + T • v
  rw [Fin.sum_univ_one]
  have h0 : (0 : Fin 1) = Fin.last (KineticVelocityPath.const hT y v).numJumps := rfl
  rw [h0, KineticVelocityPath.segDur_last]
  simp [KineticVelocityPath.const]

/-- One-jump trajectory on `[0, T]` (`0 < T`) staying at `0` on `[0, T)` and jumping to `v ≠ 0`
at the final instant `T`. -/
private def oneJumpAtEnd {E : Type u} [Zero E] {T : ℝ} (hT : 0 < T) (x : E) {v : E}
    (hv : v ≠ 0) : KineticVelocityPath E T where
  startPos := x
  numJumps := 1
  jumpTime := ![0, T]
  vel := ![0, v]
  jumpTime_zero := rfl
  strictMono_jumpTime := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  jumpTime_last_le := le_rfl
  vel_ne := fun k ↦ by
    fin_cases k
    exact hv.symm

private lemma oneJumpAtEnd_endPos {E : Type u} [AddCommGroup E] [Module ℝ E] {T : ℝ}
    (hT : 0 < T) (x : E) {v : E} (hv : v ≠ 0) :
    (oneJumpAtEnd hT x hv).endPos = x := by
  rw [KineticVelocityPath.endPos_apply]
  change x + ∑ k : Fin 2, (oneJumpAtEnd hT x hv).segDur k • (![0, v] k) = x
  rw [Fin.sum_univ_two]
  have hlast : (1 : Fin 2) = Fin.last (oneJumpAtEnd hT x hv).numJumps := rfl
  rw [Matrix.cons_val_zero, smul_zero, zero_add, hlast, KineticVelocityPath.segDur_last]
  simp [oneJumpAtEnd, Fin.last]

/-- Image of a `KineticVelocityPath` under an injective map `f : E → F`. -/
def KineticVelocityPath.map {E : Type u} {F : Type v} {T : ℝ} {f : E → F}
    (hf : Function.Injective f) (γ : KineticVelocityPath E T) : KineticVelocityPath F T where
  startPos := f γ.startPos
  numJumps := γ.numJumps
  jumpTime := γ.jumpTime
  vel := fun k ↦ f (γ.vel k)
  jumpTime_zero := γ.jumpTime_zero
  strictMono_jumpTime := γ.strictMono_jumpTime
  jumpTime_last_le := γ.jumpTime_last_le
  vel_ne := fun k h ↦ γ.vel_ne k (hf h)

/-- Continuous kinetic action functional on a piecewise-linear velocity-jump trajectory `γ`:
instantaneous velocity-jump cost `1 / 2 * ∑_{k=1}^n ‖w_k‖ ^ 2` plus free-transport running cost
`∑_{k=0}^n 1_{w_k ≠ 0} (t_{k+1} - t_k)`. -/
def kineticAction {E : Type u} [NormedAddCommGroup E] {T : ℝ}
    (γ : KineticVelocityPath E T) : ℝ :=
  1 / 2 * (∑ k : Fin γ.numJumps, ‖γ.vel k.succ‖ ^ 2) +
    ∑ k : Fin (γ.numJumps + 1), (if ‖γ.vel k‖ ≠ 0 then 1 else 0) * γ.segDur k

/-- Definitional unfolding of `PDE.kineticAction`. -/
theorem kineticAction_def (E : Type u) [NormedAddCommGroup E] (T : ℝ) :
    kineticAction (E := E) (T := T) = fun γ ↦
      1 / 2 * (∑ k : Fin γ.numJumps, ‖γ.vel k.succ‖ ^ 2) +
        ∑ k : Fin (γ.numJumps + 1), (if ‖γ.vel k‖ ≠ 0 then 1 else 0) * γ.segDur k := by
  ext γ
  rw [kineticAction]

theorem kineticAction_apply {E : Type u} [NormedAddCommGroup E] {T : ℝ}
    (γ : KineticVelocityPath E T) :
    kineticAction γ =
      1 / 2 * (∑ k : Fin γ.numJumps, ‖γ.vel k.succ‖ ^ 2) +
        ∑ k : Fin (γ.numJumps + 1), (if ‖γ.vel k‖ ≠ 0 then 1 else 0) * γ.segDur k := by
  rw [kineticAction]

/-- The kinetic action of every velocity-jump trajectory is nonnegative. -/
theorem kineticAction_nonneg {E : Type u} [NormedAddCommGroup E] {T : ℝ}
    (γ : KineticVelocityPath E T) : 0 ≤ kineticAction γ := by
  rw [kineticAction_apply]
  refine add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (γ.segDur_nonneg k))
  split_ifs <;> norm_num

/-- Action of a zero-jump constant-velocity trajectory `KineticVelocityPath.const`. -/
theorem kineticAction_const {E : Type u} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 ≤ T) (y v : E) :
    kineticAction (KineticVelocityPath.const hT y v) = (if ‖v‖ ≠ 0 then 1 else 0) * T := by
  rw [kineticAction_apply]
  have hsum0 : (∑ k : Fin (KineticVelocityPath.const hT y v).numJumps,
      ‖(KineticVelocityPath.const hT y v).vel k.succ‖ ^ 2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Fin.elim0 k
  rw [hsum0, mul_zero, zero_add]
  change ∑ k : Fin 1, (if ‖v‖ ≠ 0 then 1 else 0) *
      (KineticVelocityPath.const hT y v).segDur k = (if ‖v‖ ≠ 0 then 1 else 0) * T
  rw [Fin.sum_univ_one]
  have h0 : (0 : Fin 1) = Fin.last (KineticVelocityPath.const hT y v).numJumps := rfl
  rw [h0, KineticVelocityPath.segDur_last]
  simp [KineticVelocityPath.const]

private lemma kineticAction_oneJumpAtEnd {E : Type u} [NormedAddCommGroup E] {T : ℝ}
    (hT : 0 < T) (x : E) {v : E} (hv : v ≠ 0) :
    kineticAction (oneJumpAtEnd hT x hv) = ‖v‖ ^ 2 / 2 := by
  rw [kineticAction_apply]
  change 1 / 2 * (∑ k : Fin 1, ‖(![0, v] : Fin 2 → E) k.succ‖ ^ 2) +
    ∑ k : Fin 2, (if ‖(![0, v] : Fin 2 → E) k‖ ≠ 0 then 1 else 0) *
      (oneJumpAtEnd hT x hv).segDur k = ‖v‖ ^ 2 / 2
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have hlast : (1 : Fin 2) = Fin.last (oneJumpAtEnd hT x hv).numJumps := rfl
  rw [hlast, KineticVelocityPath.segDur_last]
  have hjt : (oneJumpAtEnd hT x hv).jumpTime (Fin.last (oneJumpAtEnd hT x hv).numJumps) = T := rfl
  rw [hjt, sub_self, mul_zero, add_zero]
  simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, norm_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
  ring

/-- Along every velocity-jump trajectory `γ`, the terminal kinetic energy `‖γ.endVel‖ ^ 2 / 2` is
bounded above by the initial kinetic energy `‖γ.initVel‖ ^ 2 / 2` plus `kineticAction γ`. -/
theorem norm_endVel_sq_div_two_le_initVel_add_kineticAction {E : Type u} [NormedAddCommGroup E]
    {T : ℝ} (γ : KineticVelocityPath E T) :
    ‖γ.endVel‖ ^ 2 / 2 ≤ ‖γ.initVel‖ ^ 2 / 2 + kineticAction γ := by
  rcases Nat.eq_zero_or_pos γ.numJumps with hn | hn
  · have hlast : Fin.last γ.numJumps = 0 := Fin.ext (by simp [hn])
    have heq : γ.endVel = γ.initVel := by
      simp [KineticVelocityPath.endVel_apply, KineticVelocityPath.initVel_apply, hlast]
    rw [heq]
    linarith [kineticAction_nonneg γ]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hmem : (⟨m, hm ▸ Nat.lt_succ_self m⟩ : Fin γ.numJumps) ∈ Finset.univ := Finset.mem_univ _
    have hle_sum : ‖γ.vel (⟨m, hm ▸ Nat.lt_succ_self m⟩ : Fin γ.numJumps).succ‖ ^ 2 ≤
        ∑ k : Fin γ.numJumps, ‖γ.vel k.succ‖ ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖γ.vel k.succ‖) hmem
    have hsucc : (⟨m, hm ▸ Nat.lt_succ_self m⟩ : Fin γ.numJumps).succ = Fin.last γ.numJumps :=
      Fin.ext (by simp [hm])
    rw [hsucc, ← γ.endVel_apply] at hle_sum
    have hrun : 0 ≤ ∑ k : Fin (γ.numJumps + 1), (if ‖γ.vel k‖ ≠ 0 then 1 else 0) * γ.segDur k :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (by split_ifs <;> norm_num) (γ.segDur_nonneg k)
    have hinit : 0 ≤ ‖γ.initVel‖ ^ 2 / 2 := by positivity
    rw [kineticAction_apply]
    linarith

/-- Kinetic Hopf–Lax representation formula at time `T`, spatial position `x`, and velocity `v`,
minimizing `φ_in(startPos, initVel) + kineticAction γ` over all piecewise-linear velocity-jump
trajectories on `[0, T]` ending at `(x, v)` (returning `φ_in x v` for `T < 0`). -/
def kineticHopfLax {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (T : ℝ) (x v : E) : ℝ :=
  if 0 ≤ T then
    sInf { c : ℝ | ∃ γ : KineticVelocityPath E T,
      γ.endPos = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + kineticAction γ }
  else
    φ_in x v

/-- Definitional unfolding of `PDE.kineticHopfLax`. -/
theorem kineticHopfLax_def {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) :
    kineticHopfLax φ_in = fun T x v ↦
      if 0 ≤ T then
        sInf { c : ℝ | ∃ γ : KineticVelocityPath E T,
          γ.endPos = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + kineticAction γ }
      else
        φ_in x v := by
  ext T x v
  rw [kineticHopfLax]

theorem kineticHopfLax_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (T : ℝ) (x v : E) :
    kineticHopfLax φ_in T x v =
      if 0 ≤ T then
        sInf { c : ℝ | ∃ γ : KineticVelocityPath E T,
          γ.endPos = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + kineticAction γ }
      else
        φ_in x v := by
  rw [kineticHopfLax]

/-- At `T = 0`, no velocity jumps can occur on `(0, 0]`, so `kineticHopfLax φ_in 0 x v = φ_in x v`
for every initial datum `φ_in`. -/
theorem kineticHopfLax_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) (x v : E) :
    kineticHopfLax φ_in 0 x v = φ_in x v := by
  rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
  suffices hset :
      { c : ℝ | ∃ γ : KineticVelocityPath E 0,
        γ.endPos = x ∧ γ.endVel = v ∧ c = φ_in γ.startPos γ.initVel + kineticAction γ } =
      {φ_in x v} by
    rw [hset, csInf_singleton]
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨γ, hx, hv, rfl⟩
    have hn : γ.numJumps = 0 := γ.numJumps_eq_zero_of_nonpos le_rfl
    have hlast : Fin.last γ.numJumps = 0 := Fin.ext (by simp [hn])
    have hdur : ∀ k : Fin (γ.numJumps + 1), γ.segDur k = 0 := fun k ↦ by
      have hk : k = Fin.last γ.numJumps := Fin.ext (by have := k.isLt; omega)
      have hj : γ.jumpTime (Fin.last γ.numJumps) = 0 := by rw [hlast, γ.jumpTime_zero]
      rw [hk, γ.segDur_last, hj, sub_self]
    have hpos : γ.startPos = x := by
      rw [← hx, γ.endPos_apply]
      simp_rw [hdur, zero_smul, Finset.sum_const_zero, add_zero]
    have hvel : γ.initVel = v := by
      rw [← hv, γ.endVel_apply, hlast, γ.initVel_apply]
    have hact : kineticAction γ = 0 := by
      rw [kineticAction_apply]
      have hsum1 : (∑ k : Fin γ.numJumps, ‖γ.vel k.succ‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        exact absurd k.isLt (by simp [hn])
      simp_rw [hsum1, hdur, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hpos, hvel, hact, add_zero]
  · rintro rfl
    refine ⟨KineticVelocityPath.const le_rfl x v, ?_, ?_, ?_⟩
    · rw [KineticVelocityPath.const_endPos, zero_smul, add_zero]
    · exact KineticVelocityPath.const_endVel le_rfl x v
    · rw [KineticVelocityPath.const_startPos, KineticVelocityPath.const_initVel,
        kineticAction_const, mul_zero, add_zero]

/-- Exact preservation of the quadratic Maxwellian potential `‖v‖ ^ 2 / 2 + c` under
`kineticHopfLax` for all horizons `T : ℝ`. -/
theorem kineticHopfLax_equilibrium {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c T : ℝ) (x v : E) :
    kineticHopfLax (fun _ w ↦ ‖w‖ ^ 2 / 2 + c) T x v = ‖v‖ ^ 2 / 2 + c := by
  by_cases hT : 0 ≤ T
  · rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
    let S : Set ℝ := { a : ℝ | ∃ γ : KineticVelocityPath E T,
      γ.endPos = x ∧ γ.endVel = v ∧ a = (‖γ.initVel‖ ^ 2 / 2 + c) + kineticAction γ }
    have hlow : ∀ a ∈ S, ‖v‖ ^ 2 / 2 + c ≤ a := by
      rintro a ⟨γ, -, rfl, rfl⟩
      linarith [norm_endVel_sq_div_two_le_initVel_add_kineticAction γ]
    have hmem : ‖v‖ ^ 2 / 2 + c ∈ S := by
      rcases eq_or_lt_of_le hT with rfl | hTpos
      · refine ⟨KineticVelocityPath.const le_rfl x v, ?_,
          KineticVelocityPath.const_endVel le_rfl x v, ?_⟩
        · rw [KineticVelocityPath.const_endPos, zero_smul, add_zero]
        · rw [KineticVelocityPath.const_initVel, kineticAction_const, mul_zero, add_zero]
      · by_cases hv : v = 0
        · subst hv
          refine ⟨KineticVelocityPath.const hT x 0, ?_,
            KineticVelocityPath.const_endVel hT x 0, ?_⟩
          · rw [KineticVelocityPath.const_endPos, smul_zero, add_zero]
          · rw [KineticVelocityPath.const_initVel, kineticAction_const]
            simp
        · refine ⟨oneJumpAtEnd hTpos x hv, oneJumpAtEnd_endPos hTpos x hv, rfl, ?_⟩
          rw [kineticAction_oneJumpAtEnd hTpos x hv]
          have hi : (oneJumpAtEnd hTpos x hv).initVel = 0 := rfl
          rw [hi, norm_zero]
          ring
    exact le_antisymm (csInf_le ⟨‖v‖ ^ 2 / 2 + c, hlow⟩ hmem)
      (le_csInf ⟨‖v‖ ^ 2 / 2 + c, hmem⟩ hlow)
  · rw [kineticHopfLax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hT]

/-- Uniform $L^\infty$ perturbation bound around the quadratic equilibrium `‖v‖ ^ 2 / 2` for
`kineticHopfLax`. -/
theorem abs_kineticHopfLax_sub_norm_sq_div_two_le {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ_in : E → E → ℝ} {M : ℝ}
    (hbdd : ∀ y w : E, |φ_in y w - ‖w‖ ^ 2 / 2| ≤ M) (T : ℝ) (x v : E) :
    |kineticHopfLax φ_in T x v - ‖v‖ ^ 2 / 2| ≤ M := by
  by_cases hT : 0 ≤ T
  · rw [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
    let S : Set ℝ := { a : ℝ | ∃ γ : KineticVelocityPath E T,
      γ.endPos = x ∧ γ.endVel = v ∧ a = φ_in γ.startPos γ.initVel + kineticAction γ }
    have hlow : ∀ a ∈ S, ‖v‖ ^ 2 / 2 - M ≤ a := by
      rintro a ⟨γ, -, rfl, rfl⟩
      have h1 : ‖γ.initVel‖ ^ 2 / 2 - M ≤ φ_in γ.startPos γ.initVel := by
        linarith [(abs_le.mp (hbdd γ.startPos γ.initVel)).1]
      linarith [norm_endVel_sq_div_two_le_initVel_add_kineticAction γ]
    have hne : S.Nonempty := by
      refine ⟨φ_in (x - T • v) v + kineticAction (KineticVelocityPath.const hT (x - T • v) v),
        KineticVelocityPath.const hT (x - T • v) v, ?_,
        KineticVelocityPath.const_endVel hT (x - T • v) v, rfl⟩
      rw [KineticVelocityPath.const_endPos, sub_add_cancel]
    have hge : ‖v‖ ^ 2 / 2 - M ≤ sInf S := le_csInf hne hlow
    have hle : sInf S ≤ ‖v‖ ^ 2 / 2 + M := by
      rcases eq_or_lt_of_le hT with rfl | hTpos
      · refine (csInf_le ⟨‖v‖ ^ 2 / 2 - M, hlow⟩
          ⟨KineticVelocityPath.const le_rfl x v, ?_,
            KineticVelocityPath.const_endVel le_rfl x v, rfl⟩).trans ?_
        · rw [KineticVelocityPath.const_endPos, zero_smul, add_zero]
        · rw [KineticVelocityPath.const_startPos, KineticVelocityPath.const_initVel,
            kineticAction_const, mul_zero, add_zero]
          linarith [(abs_le.mp (hbdd x v)).2]
      · by_cases hv : v = 0
        · subst hv
          refine (csInf_le ⟨‖(0 : E)‖ ^ 2 / 2 - M, hlow⟩
            ⟨KineticVelocityPath.const hT x 0, ?_,
              KineticVelocityPath.const_endVel hT x 0, rfl⟩).trans ?_
          · rw [KineticVelocityPath.const_endPos, smul_zero, add_zero]
          · rw [KineticVelocityPath.const_startPos, KineticVelocityPath.const_initVel,
              kineticAction_const]
            simp only [norm_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
            have h0 := (abs_le.mp (hbdd x 0)).2
            rw [norm_zero] at h0
            linarith
        · refine (csInf_le ⟨‖v‖ ^ 2 / 2 - M, hlow⟩
            ⟨oneJumpAtEnd hTpos x hv, oneJumpAtEnd_endPos hTpos x hv, rfl, rfl⟩).trans ?_
          rw [kineticAction_oneJumpAtEnd hTpos x hv]
          have h0 : φ_in x 0 ≤ M := by
            have h := (abs_le.mp (hbdd x 0)).2
            simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              zero_div, sub_zero] at h
            exact h
          have hi : (oneJumpAtEnd hTpos x hv).initVel = 0 := rfl
          have hs : (oneJumpAtEnd hTpos x hv).startPos = x := rfl
          rw [hs, hi]
          linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rw [kineticHopfLax_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hT]
    exact hbdd x v

/-- Invariance of `kineticAction` under any linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
theorem kineticAction_map_linearIsometryEquiv {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {T : ℝ} (γ : KineticVelocityPath E T) :
    kineticAction (γ.map e.injective) = kineticAction γ := by
  simp_rw [kineticAction_apply, KineticVelocityPath.map, KineticVelocityPath.segDur_apply,
    e.norm_map]
  rfl

/-- Covariance of `kineticHopfLax` under a linear isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
theorem kineticHopfLax_comp_linearIsometryEquiv {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (φ_in : F → F → ℝ) (T : ℝ) (x v : E) :
    kineticHopfLax (fun y w ↦ φ_in (e y) (e w)) T x v = kineticHopfLax φ_in T (e x) (e v) := by
  by_cases hT : 0 ≤ T
  · simp only [kineticHopfLax_apply, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, rfl, rfl, rfl⟩
      refine ⟨γ.map e.injective, ?_, ?_, ?_⟩
      · simp [KineticVelocityPath.endPos_apply, KineticVelocityPath.map, map_add, map_sum,
          map_smul, KineticVelocityPath.segDur_apply]
      · simp [KineticVelocityPath.endVel_apply, KineticVelocityPath.map]
      · rw [kineticAction_map_linearIsometryEquiv]
        simp [KineticVelocityPath.initVel_apply, KineticVelocityPath.map]
    · rintro ⟨γ', hx', hv', rfl⟩
      refine ⟨γ'.map e.symm.injective, ?_, ?_, ?_⟩
      · apply e.injective
        rw [← hx']
        simp [KineticVelocityPath.endPos_apply, KineticVelocityPath.map, map_add, map_sum,
          map_smul, KineticVelocityPath.segDur_apply]
      · apply e.injective
        rw [← hv']
        simp [KineticVelocityPath.endVel_apply, KineticVelocityPath.map]
      · rw [kineticAction_map_linearIsometryEquiv]
        simp [KineticVelocityPath.map, KineticVelocityPath.initVel_apply]
  · simp [kineticHopfLax_apply, hT]

/-- Canonical linear isometric equivalence between `ℝ` and `EuclideanSpace ℝ (Fin 1)`. -/
def realEquivFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun v := v.ofLp 0
  left_inv _ := rfl
  right_inv v := by
    ext i
    rw [Fin.eq_zero i]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  norm_map' x := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

@[simp]
theorem realEquivFin1_apply (x : ℝ) (i : Fin 1) : (realEquivFin1 x).ofLp i = x := by
  rfl

@[simp]
theorem realEquivFin1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) :
    realEquivFin1.symm x = x.ofLp 0 := by
  rfl

/-- Nonlocal velocity infimum `inf_{w ∈ E} u(t, x, w)` at `(t, x)`. -/
def kineticVelocityMin {E : Type u} (u : ℝ → E → E → ℝ) (t : ℝ) (x : E) : ℝ :=
  ⨅ w : E, u t x w

/-- Definitional unfolding of `PDE.kineticVelocityMin`. -/
theorem kineticVelocityMin_def {E : Type u} (u : ℝ → E → E → ℝ) :
    kineticVelocityMin u = fun t x ↦ ⨅ w : E, u t x w := by
  rfl

@[simp, grind =]
theorem kineticVelocityMin_apply {E : Type u} (u : ℝ → E → E → ℝ) (t : ℝ) (x : E) :
    kineticVelocityMin u t x = ⨅ w : E, u t x w := by
  rfl

/-- Relaxed initial trace `min(φ_in(x, v), inf_w φ_in(x, w) + ‖v‖ ^ 2 / 2)` generated by the
instantaneous velocity-jump initial layer as `t → 0⁺`. -/
def kineticRelaxedInit {E : Type u} [NormedAddCommGroup E] (φ_in : E → E → ℝ) (x v : E) : ℝ :=
  min (φ_in x v) ((⨅ w : E, φ_in x w) + ‖v‖ ^ 2 / 2)

/-- Definitional unfolding of `PDE.kineticRelaxedInit`. -/
theorem kineticRelaxedInit_def {E : Type u} [NormedAddCommGroup E] (φ_in : E → E → ℝ) :
    kineticRelaxedInit φ_in = fun x v ↦ min (φ_in x v) ((⨅ w : E, φ_in x w) + ‖v‖ ^ 2 / 2) := by
  rfl

@[simp, grind =]
theorem kineticRelaxedInit_apply {E : Type u} [NormedAddCommGroup E] (φ_in : E → E → ℝ)
    (x v : E) :
    kineticRelaxedInit φ_in x v = min (φ_in x v) ((⨅ w : E, φ_in x w) + ‖v‖ ^ 2 / 2) := by
  rfl

/-- If `φ_in(x, ·)` satisfies the parabolic obstacle inequality
`φ_in x v ≤ φ_in x w + ‖v‖ ^ 2 / 2` for all `w : E`, then
`kineticRelaxedInit φ_in x v = φ_in x v`. -/
theorem kineticRelaxedInit_eq_self_of_obstacle {E : Type u} [NormedAddCommGroup E]
    {φ_in : E → E → ℝ} {x v : E}
    (hobs : ∀ w : E, φ_in x v ≤ φ_in x w + ‖v‖ ^ 2 / 2) :
    kineticRelaxedInit φ_in x v = φ_in x v := by
  rw [kineticRelaxedInit_apply, min_eq_left_iff]
  have hle : φ_in x v - ‖v‖ ^ 2 / 2 ≤ ⨅ w : E, φ_in x w :=
    le_ciInf fun w ↦ by linarith [hobs w]
  linarith

/-- Equilibrium initial data `‖v‖ ^ 2 / 2 + c` is invariant under `kineticRelaxedInit`. -/
theorem kineticRelaxedInit_equilibrium {E : Type u} [NormedAddCommGroup E] (c : ℝ) (x v : E) :
    kineticRelaxedInit (fun _ w ↦ ‖w‖ ^ 2 / 2 + c) x v = ‖v‖ ^ 2 / 2 + c :=
  kineticRelaxedInit_eq_self_of_obstacle fun w ↦ by linarith [sq_nonneg ‖w‖]

private lemma kineticVelocityMin_add_norm_sq_div_two {E : Type u} [NormedAddCommGroup E]
    (c : ℝ) :
    kineticVelocityMin (fun (_ : ℝ) (_ w : E) ↦ ‖w‖ ^ 2 / 2 + c) = fun _ _ ↦ c := by
  ext t x
  rw [kineticVelocityMin_apply]
  refine le_antisymm ?_ (le_ciInf fun w ↦ by linarith [sq_nonneg ‖w‖])
  have hbdd : BddBelow (Set.range (fun w : E ↦ ‖w‖ ^ 2 / 2 + c)) :=
    ⟨c, by rintro _ ⟨w, rfl⟩; linarith [sq_nonneg ‖w‖]⟩
  exact (ciInf_le hbdd (0 : E)).trans (by simp)

/-- Spatially homogeneous decaying perturbation `‖v‖ ^ 2 / 2 - t / (1 + t)` of the quadratic
equilibrium, witnessing the independence of the stationary-minimum condition when
`argmin_w u = {0}`. -/
def equilibriumSubInv {E : Type u} [NormedAddCommGroup E] (t : ℝ) (_x v : E) : ℝ :=
  ‖v‖ ^ 2 / 2 - t / (1 + t)

/-- Definitional unfolding of `PDE.equilibriumSubInv`. -/
theorem equilibriumSubInv_def (E : Type u) [NormedAddCommGroup E] :
    equilibriumSubInv (E := E) = fun t _ v ↦ ‖v‖ ^ 2 / 2 - t / (1 + t) := by
  rfl

@[simp, grind =]
theorem equilibriumSubInv_apply {E : Type u} [NormedAddCommGroup E] (t : ℝ) (x v : E) :
    equilibriumSubInv t x v = ‖v‖ ^ 2 / 2 - t / (1 + t) := by
  rfl

/-- Nonlocal velocity minimum of `equilibriumSubInv` equals `-(t / (1 + t))`. -/
theorem kineticVelocityMin_equilibriumSubInv {E : Type u} [NormedAddCommGroup E]
    (t : ℝ) (x : E) :
    kineticVelocityMin (equilibriumSubInv (E := E)) t x = -(t / (1 + t)) := by
  have heq : (fun w : E ↦ equilibriumSubInv t x w) =
      fun w : E ↦ ‖w‖ ^ 2 / 2 + -(t / (1 + t)) := by
    ext w
    rw [equilibriumSubInv_apply, sub_eq_add_neg]
  rw [kineticVelocityMin_apply, heq]
  exact congr_fun₂ (kineticVelocityMin_add_norm_sq_div_two (E := E) (-(t / (1 + t)))) t x

/-! ### Section 2: Constrained Nonlocal Kinetic Hamilton–Jacobi Viscosity Predicates -/

section ViscosityDefs

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution of the constrained nonlocal kinetic Hamilton–Jacobi system on
`(0, ∞) × E × E`:
1. `w ↦ u t x w` is bounded below for all `t > 0` and `x : E`;
2. pointwise velocity obstacle bound `u t x v - inf_w u t x w - ‖v‖ ^ 2 / 2 ≤ 0`;
3. for each fixed `v : E`, `(t, x) ↦ u t x v` is a viscosity subsolution of
   `∂_t u + ⟪v, ∇_x u⟫ - 1 ≤ 0` on `(0, ∞) × E`;
4. for each fixed `x₀ : E`, `t ↦ inf_w u t x₀ w` satisfies `∂_t (inf_w u) ≤ 0` in the viscosity
   sense on `(0, ∞)`. -/
def IsKineticHJSubsolution (u : ℝ → E → E → ℝ) : Prop :=
  (∀ t > 0, ∀ x : E, BddBelow (Set.range (u t x))) ∧
  (∀ t > 0, ∀ x v : E, u t x v - kineticVelocityMin u t x - ‖v‖ ^ 2 / 2 ≤ 0) ∧
  (∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ (fun t x ↦ u t x v) ψ t₀ x₀ →
    deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1 ≤ 0) ∧
  (∀ (x₀ : E) (t₀ : ℝ) (χ : ℝ → ℝ),
    ContDiffAt ℝ 1 χ t₀ →
    TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0) (fun t ↦ kineticVelocityMin u t x₀) χ t₀ →
    deriv χ t₀ ≤ 0)

/-- Definitional unfolding of `PDE.IsKineticHJSubsolution`. -/
theorem isKineticHJSubsolution_def (u : ℝ → E → E → ℝ) :
    IsKineticHJSubsolution u =
      ((∀ t > 0, ∀ x : E, BddBelow (Set.range (u t x))) ∧
      (∀ t > 0, ∀ x v : E, u t x v - kineticVelocityMin u t x - ‖v‖ ^ 2 / 2 ≤ 0) ∧
      (∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ (fun t x ↦ u t x v) ψ t₀ x₀ →
        deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1 ≤ 0) ∧
      (∀ (x₀ : E) (t₀ : ℝ) (χ : ℝ → ℝ),
        ContDiffAt ℝ 1 χ t₀ →
        TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0) (fun t ↦ kineticVelocityMin u t x₀) χ t₀ →
        deriv χ t₀ ≤ 0)) := by
  rw [IsKineticHJSubsolution]

theorem isKineticHJSubsolution_iff {u : ℝ → E → E → ℝ} :
    IsKineticHJSubsolution u ↔
      (∀ t > 0, ∀ x : E, BddBelow (Set.range (u t x))) ∧
      (∀ t > 0, ∀ x v : E, u t x v - kineticVelocityMin u t x - ‖v‖ ^ 2 / 2 ≤ 0) ∧
      (∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ (fun t x ↦ u t x v) ψ t₀ x₀ →
        deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1 ≤ 0) ∧
      (∀ (x₀ : E) (t₀ : ℝ) (χ : ℝ → ℝ),
        ContDiffAt ℝ 1 χ t₀ →
        TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0) (fun t ↦ kineticVelocityMin u t x₀) χ t₀ →
        deriv χ t₀ ≤ 0) := by
  rw [IsKineticHJSubsolution]

/-- Every `IsKineticHJSubsolution` attains its nonlocal velocity infimum at `v = 0` for all
`t > 0` and `x : E`. -/
theorem IsKineticHJSubsolution.eval_zero_eq_kineticVelocityMin {u : ℝ → E → E → ℝ}
    (hu : IsKineticHJSubsolution u) {t : ℝ} (ht : 0 < t) (x : E) :
    u t x 0 = kineticVelocityMin u t x := by
  rw [isKineticHJSubsolution_iff] at hu
  have hle : u t x 0 ≤ kineticVelocityMin u t x := by
    have hobs := hu.2.1 t ht x 0
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at hobs
    linarith
  exact le_antisymm hle (ciInf_le (hu.1 t ht x) 0)

/-- Viscosity supersolution of the constrained nonlocal kinetic Hamilton–Jacobi system on
`(0, ∞) × E × E`:
1. `w ↦ u t x w` is bounded below for all `t > 0` and `x : E`;
2. for each fixed `v : E`, `(t, x) ↦ u t x v` satisfies the obstacle-transport viscosity
   inequality `0 ≤ max(∂_t ψ + ⟪v, ∇_x ψ⟫ - 1, u - inf_w u - ‖v‖ ^ 2 / 2)` on `(0, ∞) × E`;
3. whenever `0` is the unique velocity minimizer at `(t₀, x₀)`, `t ↦ inf_w u t x₀ w` satisfies
   `0 ≤ ∂_t (inf_w u)` in the viscosity sense at `t₀`. -/
def IsKineticHJSupersolution (u : ℝ → E → E → ℝ) : Prop :=
  (∀ t > 0, ∀ x : E, BddBelow (Set.range (u t x))) ∧
  (∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
    ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ (fun t x ↦ u t x v) ψ t₀ x₀ →
    0 ≤ max (deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1)
      (u t₀ x₀ v - kineticVelocityMin u t₀ x₀ - ‖v‖ ^ 2 / 2)) ∧
  (∀ (x₀ : E) (t₀ : ℝ),
    (∀ w : E, u t₀ x₀ w = kineticVelocityMin u t₀ x₀ ↔ w = 0) →
    ∀ (χ : ℝ → ℝ), ContDiffAt ℝ 1 χ t₀ →
      TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0) (fun t ↦ kineticVelocityMin u t x₀) χ t₀ →
      0 ≤ deriv χ t₀)

/-- Definitional unfolding of `PDE.IsKineticHJSupersolution`. -/
theorem isKineticHJSupersolution_def (u : ℝ → E → E → ℝ) :
    IsKineticHJSupersolution u =
      ((∀ t > 0, ∀ x : E, BddBelow (Set.range (u t x))) ∧
      (∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ (fun t x ↦ u t x v) ψ t₀ x₀ →
        0 ≤ max (deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1)
          (u t₀ x₀ v - kineticVelocityMin u t₀ x₀ - ‖v‖ ^ 2 / 2)) ∧
      (∀ (x₀ : E) (t₀ : ℝ),
        (∀ w : E, u t₀ x₀ w = kineticVelocityMin u t₀ x₀ ↔ w = 0) →
        ∀ (χ : ℝ → ℝ), ContDiffAt ℝ 1 χ t₀ →
          TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0) (fun t ↦ kineticVelocityMin u t x₀) χ t₀ →
          0 ≤ deriv χ t₀)) := by
  rw [IsKineticHJSupersolution]

theorem isKineticHJSupersolution_iff {u : ℝ → E → E → ℝ} :
    IsKineticHJSupersolution u ↔
      (∀ t > 0, ∀ x : E, BddBelow (Set.range (u t x))) ∧
      (∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
        ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ (fun t x ↦ u t x v) ψ t₀ x₀ →
        0 ≤ max (deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1)
          (u t₀ x₀ v - kineticVelocityMin u t₀ x₀ - ‖v‖ ^ 2 / 2)) ∧
      (∀ (x₀ : E) (t₀ : ℝ),
        (∀ w : E, u t₀ x₀ w = kineticVelocityMin u t₀ x₀ ↔ w = 0) →
        ∀ (χ : ℝ → ℝ), ContDiffAt ℝ 1 χ t₀ →
          TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0) (fun t ↦ kineticVelocityMin u t x₀) χ t₀ →
          0 ≤ deriv χ t₀) := by
  rw [IsKineticHJSupersolution]

/-- Viscosity solution of the constrained nonlocal kinetic Hamilton–Jacobi system on
`(0, ∞) × E × E`. -/
def IsKineticHJSolution (u : ℝ → E → E → ℝ) : Prop :=
  IsKineticHJSubsolution u ∧ IsKineticHJSupersolution u

/-- Definitional unfolding of `PDE.IsKineticHJSolution`. -/
theorem isKineticHJSolution_def (u : ℝ → E → E → ℝ) :
    IsKineticHJSolution u = (IsKineticHJSubsolution u ∧ IsKineticHJSupersolution u) := by
  rw [IsKineticHJSolution]

@[simp, grind =]
theorem isKineticHJSolution_iff {u : ℝ → E → E → ℝ} :
    IsKineticHJSolution u ↔ IsKineticHJSubsolution u ∧ IsKineticHJSupersolution u := by
  rw [IsKineticHJSolution]

/-- Viscosity solution of the kinetic Hamilton–Jacobi Cauchy problem with initial datum `φ_in`:
continuous on `(0, ∞) × E × E`, uniformly bounded modulo the quadratic equilibrium `‖v‖ ^ 2 / 2`,
satisfying `IsKineticHJSolution u`, and attaining the relaxed initial trace
`kineticRelaxedInit φ_in` locally uniformly on compact subsets of `E × E` as `t → 0⁺`. -/
def IsKineticHJCauchySolution (φ_in : E → E → ℝ) (u : ℝ → E → E → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × E × E ↦ u p.1 p.2.1 p.2.2) (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) ∧
  (∃ M ≥ 0, ∀ t > 0, ∀ x v : E, |u t x v - ‖v‖ ^ 2 / 2| ≤ M) ∧
  IsKineticHJSolution u ∧
  (∀ K : Set (E × E), IsCompact K → ∀ ε > 0, ∃ δ > 0,
    ∀ t ∈ Set.Ioo 0 δ, ∀ p ∈ K, |u t p.1 p.2 - kineticRelaxedInit φ_in p.1 p.2| < ε)

/-- Definitional unfolding of `PDE.IsKineticHJCauchySolution`. -/
theorem isKineticHJCauchySolution_def (φ_in : E → E → ℝ) (u : ℝ → E → E → ℝ) :
    IsKineticHJCauchySolution φ_in u =
      (ContinuousOn (fun p : ℝ × E × E ↦ u p.1 p.2.1 p.2.2)
        (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) ∧
      (∃ M ≥ 0, ∀ t > 0, ∀ x v : E, |u t x v - ‖v‖ ^ 2 / 2| ≤ M) ∧
      IsKineticHJSolution u ∧
      (∀ K : Set (E × E), IsCompact K → ∀ ε > 0, ∃ δ > 0,
        ∀ t ∈ Set.Ioo 0 δ, ∀ p ∈ K,
          |u t p.1 p.2 - kineticRelaxedInit φ_in p.1 p.2| < ε)) := by
  rw [IsKineticHJCauchySolution]

theorem isKineticHJCauchySolution_iff {φ_in : E → E → ℝ} {u : ℝ → E → E → ℝ} :
    IsKineticHJCauchySolution φ_in u ↔
      ContinuousOn (fun p : ℝ × E × E ↦ u p.1 p.2.1 p.2.2)
        (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) ∧
      (∃ M ≥ 0, ∀ t > 0, ∀ x v : E, |u t x v - ‖v‖ ^ 2 / 2| ≤ M) ∧
      IsKineticHJSolution u ∧
      (∀ K : Set (E × E), IsCompact K → ∀ ε > 0, ∃ δ > 0,
        ∀ t ∈ Set.Ioo 0 δ, ∀ p ∈ K,
          |u t p.1 p.2 - kineticRelaxedInit φ_in p.1 p.2| < ε) := by
  rw [IsKineticHJCauchySolution]

/-! ### Section 3: Base-Case and Sharpness Theorems -/

private lemma deriv_and_gradient_zero_of_touchesEvoFromAbove_const {a t₀ : ℝ} {x₀ : E}
    {ψ : ℝ → E → ℝ}
    (htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ioi 0) Set.univ (fun _ _ ↦ a) ψ t₀ x₀) :
    deriv (fun t ↦ ψ t x₀) t₀ = 0 ∧ gradient (ψ t₀) x₀ = 0 := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch
  rcases htouch with ⟨ht₀, hx₀, heq, hle⟩
  have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
  rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨ht₀, hx₀⟩)] at hle
  have hmin_t : IsLocalMin (fun t ↦ ψ t x₀) t₀ := by
    have hslice : ∀ᶠ t in 𝓝 t₀, a ≤ ψ t x₀ :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with t ht_le
    linarith [heq]
  have hmin_x : IsLocalMin (ψ t₀) x₀ := by
    have hslice : ∀ᶠ x in 𝓝 x₀, a ≤ ψ t₀ x :=
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
    filter_upwards [hslice] with x hx_le
    linarith [heq]
  refine ⟨hmin_t.deriv_eq_zero, ?_⟩
  rw [TauCeti.gradient_eq_zero_iff]
  exact hmin_x.fderiv_eq_zero

private lemma deriv_zero_of_touchesFromAbove_const {a t₀ : ℝ} {χ : ℝ → ℝ}
    (htouch : TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0) (fun _ ↦ a) χ t₀) :
    deriv χ t₀ = 0 := by
  rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
  rcases htouch with ⟨ht₀, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht₀)] at hle
  have hmin : IsLocalMin χ t₀ := by
    filter_upwards [hle] with t ht_le
    linarith [heq]
  exact hmin.deriv_eq_zero

private lemma deriv_zero_of_touchesFromBelow_const {a t₀ : ℝ} {χ : ℝ → ℝ}
    (htouch : TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0) (fun _ ↦ a) χ t₀) :
    deriv χ t₀ = 0 := by
  rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch
  rcases htouch with ⟨ht₀, heq, hle⟩
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht₀)] at hle
  have hmax : IsLocalMax χ t₀ := by
    filter_upwards [hle] with t ht_le
    linarith [heq]
  exact hmax.deriv_eq_zero

/-- Every quadratic Maxwellian equilibrium `u(t, x, v) = ‖v‖ ^ 2 / 2 + c` is a viscosity
subsolution of the constrained nonlocal kinetic Hamilton–Jacobi system. -/
theorem isKineticHJSubsolution_equilibrium (c : ℝ) :
    IsKineticHJSubsolution (fun (_ : ℝ) (_ v : E) ↦ ‖v‖ ^ 2 / 2 + c) := by
  rw [isKineticHJSubsolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _
    exact ⟨c, by rintro _ ⟨w, rfl⟩; linarith [sq_nonneg ‖w‖]⟩
  · intro t _ x v
    rw [congr_fun₂ (kineticVelocityMin_add_norm_sq_div_two (E := E) c) t x]
    linarith
  · intro v t₀ x₀ ψ _ htouch
    obtain ⟨hd, hg⟩ := deriv_and_gradient_zero_of_touchesEvoFromAbove_const htouch
    rw [hd, hg, inner_zero_right]
    norm_num
  · intro x₀ t₀ χ _ htouch
    rw [kineticVelocityMin_add_norm_sq_div_two] at htouch
    rw [deriv_zero_of_touchesFromAbove_const htouch]

/-- Every quadratic Maxwellian equilibrium `u(t, x, v) = ‖v‖ ^ 2 / 2 + c` is a viscosity
supersolution of the constrained nonlocal kinetic Hamilton–Jacobi system. -/
theorem isKineticHJSupersolution_equilibrium (c : ℝ) :
    IsKineticHJSupersolution (fun (_ : ℝ) (_ v : E) ↦ ‖v‖ ^ 2 / 2 + c) := by
  rw [isKineticHJSupersolution_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _
    exact ⟨c, by rintro _ ⟨w, rfl⟩; linarith [sq_nonneg ‖w‖]⟩
  · intro v t₀ x₀ ψ _ _
    refine le_trans ?_ (le_max_right _ _)
    rw [congr_fun₂ (kineticVelocityMin_add_norm_sq_div_two (E := E) c) t₀ x₀]
    linarith
  · intro x₀ t₀ _ χ _ htouch
    rw [kineticVelocityMin_add_norm_sq_div_two] at htouch
    rw [deriv_zero_of_touchesFromBelow_const htouch]

/-- Every quadratic Maxwellian equilibrium `u(t, x, v) = ‖v‖ ^ 2 / 2 + c` is a viscosity solution
of the constrained nonlocal kinetic Hamilton–Jacobi system. -/
theorem isKineticHJSolution_equilibrium (c : ℝ) :
    IsKineticHJSolution (fun (_ : ℝ) (_ v : E) ↦ ‖v‖ ^ 2 / 2 + c) :=
  ⟨isKineticHJSubsolution_equilibrium c, isKineticHJSupersolution_equilibrium c⟩

/-- Every quadratic Maxwellian equilibrium `u(t, x, v) = ‖v‖ ^ 2 / 2 + c` solves the Cauchy
problem `IsKineticHJCauchySolution` for initial datum `φ_in(x, v) = ‖v‖ ^ 2 / 2 + c`
(matching `kineticHopfLax_equilibrium`). -/
theorem isKineticHJCauchySolution_equilibrium (c : ℝ) :
    IsKineticHJCauchySolution (fun (_ : E) (v : E) ↦ ‖v‖ ^ 2 / 2 + c)
      (fun (_ : ℝ) (_ v : E) ↦ ‖v‖ ^ 2 / 2 + c) := by
  rw [isKineticHJCauchySolution_iff]
  refine ⟨?_, ⟨|c|, abs_nonneg c, fun _ _ _ v ↦ by simp⟩, isKineticHJSolution_equilibrium c, ?_⟩
  · exact (((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 2).div_const 2
      |>.add continuous_const).continuousOn
  · intro K _ ε hε
    refine ⟨1, zero_lt_one, fun t _ p _ ↦ ?_⟩
    rw [kineticRelaxedInit_equilibrium, sub_self, abs_zero]
    exact hε

/-- The zero profile `u ≡ 0` is a viscosity subsolution of the kinetic Hamilton–Jacobi system. -/
theorem isKineticHJSubsolution_zero :
    IsKineticHJSubsolution (fun (_ : ℝ) (_ _ : E) ↦ (0 : ℝ)) := by
  rw [isKineticHJSubsolution_iff]
  have hmin : kineticVelocityMin (fun (_ : ℝ) (_ _ : E) ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
    ext t x; simp [kineticVelocityMin_apply]
  refine ⟨fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩, ?_, ?_, ?_⟩
  · intro t _ x v
    rw [congr_fun₂ hmin t x]
    linarith [sq_nonneg ‖v‖]
  · intro v t₀ x₀ ψ _ htouch
    obtain ⟨hd, hg⟩ := deriv_and_gradient_zero_of_touchesEvoFromAbove_const htouch
    rw [hd, hg, inner_zero_right]
    norm_num
  · intro x₀ t₀ χ _ htouch
    rw [hmin] at htouch
    rw [deriv_zero_of_touchesFromAbove_const htouch]

/-- **Sharpness of the obstacle-transport supersolution condition**: when `E` is nontrivial, the
zero profile `u ≡ 0` is *not* a viscosity supersolution of the kinetic Hamilton–Jacobi system. -/
theorem not_isKineticHJSupersolution_zero [Nontrivial E] :
    ¬ IsKineticHJSupersolution (fun (_ : ℝ) (_ _ : E) ↦ (0 : ℝ)) := by
  intro hsup
  rw [isKineticHJSupersolution_iff] at hsup
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ
      (fun (_ : ℝ) (_ : E) ↦ (0 : ℝ)) (fun (_ : ℝ) (_ : E) ↦ (0 : ℝ)) 1 0 :=
    TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
      ⟨zero_lt_one, Set.mem_univ 0, rfl, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩
  have hcd : ContDiffAt ℝ 1 (Function.uncurry (fun (_ : ℝ) (_ : E) ↦ (0 : ℝ))) (1, (0 : E)) :=
    contDiffAt_const
  have hineq := hsup.2.1 v 1 0 (fun (_ : ℝ) (_ : E) ↦ 0) hcd htouch
  have hmin : kineticVelocityMin (fun (_ : ℝ) (_ _ : E) ↦ (0 : ℝ)) 1 0 = 0 := by
    simp [kineticVelocityMin_apply]
  have hg : gradient (fun _ : E ↦ (0 : ℝ)) 0 = 0 := by
    rw [TauCeti.gradient_eq_zero_iff]; simp
  rw [deriv_const, hg, inner_zero_right, hmin] at hineq
  have hvpos : 0 < ‖v‖ ^ 2 / 2 := by
    have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    positivity
  have hmax_neg : max ((0 : ℝ) + 0 - 1) (0 - 0 - ‖v‖ ^ 2 / 2) < 0 :=
    max_lt (by norm_num) (by linarith)
  linarith

private lemma hasDerivAt_neg_div_one_add {t₀ : ℝ} (ht₀ : -1 < t₀) :
    HasDerivAt (fun t : ℝ ↦ -(t / (1 + t))) (-1 / (1 + t₀) ^ 2) t₀ := by
  have hne : 1 + t₀ ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 t₀ := by
    simpa using (hasDerivAt_id t₀).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t)⁻¹ - 1) (-1 / (1 + t₀) ^ 2) t₀ :=
    (h1.inv hne).sub_const 1
  have heq : (fun t : ℝ ↦ (1 + t)⁻¹ - 1) =ᶠ[𝓝 t₀] (fun t : ℝ ↦ -(t / (1 + t))) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
    have hne' : 1 + t ≠ 0 := by
      simp only [Set.mem_Ioi] at ht
      linarith
    field_simp [hne']
    ring
  exact h2.congr_of_eventuallyEq heq.symm

/-- `equilibriumSubInv` satisfies `IsKineticHJSubsolution`. -/
theorem isKineticHJSubsolution_equilibriumSubInv :
    IsKineticHJSubsolution (equilibriumSubInv (E := E)) := by
  rw [isKineticHJSubsolution_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t _ _
    refine ⟨-(t / (1 + t)), ?_⟩
    rintro _ ⟨w, rfl⟩
    rw [equilibriumSubInv_apply]
    linarith [sq_nonneg ‖w‖]
  · intro t _ x v
    rw [kineticVelocityMin_equilibriumSubInv, equilibriumSubInv_apply]
    linarith
  · intro v t₀ x₀ ψ hψ htouch
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at htouch
    rcases htouch with ⟨ht₀, hx₀, heq, hle⟩
    have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
    rw [nhdsWithin_eq_nhds.mpr (hopen.mem_nhds ⟨ht₀, hx₀⟩)] at hle
    have hmin_x : IsLocalMin (ψ t₀) x₀ := by
      have hslice : ∀ᶠ x in 𝓝 x₀, equilibriumSubInv t₀ x v ≤ ψ t₀ x :=
        ((continuous_const.prodMk continuous_id).continuousAt.tendsto).eventually hle
      filter_upwards [hslice] with x hx_le
      simp only [equilibriumSubInv_apply] at heq hx_le
      linarith
    have hg : gradient (ψ t₀) x₀ = 0 :=
      (TauCeti.gradient_eq_zero_iff).mpr hmin_x.fderiv_eq_zero
    have hdiff : DifferentiableAt ℝ (Function.uncurry ψ) (t₀, x₀) :=
      hψ.differentiableAt one_ne_zero
    have hline_t : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
      differentiableAt_id.prodMk (differentiableAt_const x₀)
    have hψt : DifferentiableAt ℝ (fun t ↦ ψ t x₀) t₀ := by
      simpa [Function.comp_def] using hdiff.comp t₀ hline_t
    have hut : HasDerivAt (fun t ↦ equilibriumSubInv t x₀ v) (-1 / (1 + t₀) ^ 2) t₀ := by
      have hbase :=
        (hasDerivAt_neg_div_one_add (t₀ := t₀) (by linarith [Set.mem_Ioi.mp ht₀])).const_add
          (‖v‖ ^ 2 / 2)
      refine hbase.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
      simp [equilibriumSubInv_apply, sub_eq_add_neg]
    have hmax_t : IsLocalMax (fun t ↦ equilibriumSubInv t x₀ v - ψ t x₀) t₀ := by
      have hslice : ∀ᶠ t in 𝓝 t₀, equilibriumSubInv t x₀ v ≤ ψ t x₀ :=
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hle
      filter_upwards [hslice] with t ht_le
      linarith [heq]
    have hd_sub : deriv (fun t ↦ equilibriumSubInv t x₀ v - ψ t x₀) t₀ =
        -1 / (1 + t₀) ^ 2 - deriv (fun t ↦ ψ t x₀) t₀ :=
      (hut.sub hψt.hasDerivAt).deriv
    have hd : deriv (fun t ↦ ψ t x₀) t₀ = -1 / (1 + t₀) ^ 2 := by
      linarith [hmax_t.deriv_eq_zero, hd_sub]
    have hneg : -1 / (1 + t₀) ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    rw [hd, hg, inner_zero_right]
    linarith
  · intro x₀ t₀ χ hχ htouch
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
    rcases htouch with ⟨ht₀, heq, hle⟩
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds ht₀)] at hle
    have hχt : DifferentiableAt ℝ χ t₀ := hχ.differentiableAt one_ne_zero
    have hut := hasDerivAt_neg_div_one_add (t₀ := t₀) (by linarith [Set.mem_Ioi.mp ht₀])
    have hmax : IsLocalMax (fun t ↦ -(t / (1 + t)) - χ t) t₀ := by
      filter_upwards [hle] with t ht_le
      simp only [kineticVelocityMin_equilibriumSubInv] at heq ht_le
      linarith
    have hd_sub : deriv (fun t ↦ -(t / (1 + t)) - χ t) t₀ =
        -1 / (1 + t₀) ^ 2 - deriv χ t₀ := (hut.sub hχt.hasDerivAt).deriv
    have hd : deriv χ t₀ = -1 / (1 + t₀) ^ 2 := by linarith [hmax.deriv_eq_zero, hd_sub]
    rw [hd]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- Auxiliary regularity, bound, initial-trace, and obstacle-transport supersolution properties of
`equilibriumSubInv`, showing that ONLY the `argmin = {0}` stationary-minimum constraint fails. -/
theorem equilibriumSubInv_regularity_and_obstacle :
    ContinuousOn (fun p : ℝ × E × E ↦ equilibriumSubInv p.1 p.2.1 p.2.2)
      (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) ∧
    (∀ t > 0, ∀ x v : E, |equilibriumSubInv t x v - ‖v‖ ^ 2 / 2| ≤ 1) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ, ∀ x v : E,
      |equilibriumSubInv t x v - ‖v‖ ^ 2 / 2| < ε) ∧
    (∀ (v : E) (t₀ : ℝ) (x₀ : E) (ψ : ℝ → E → ℝ),
      ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) →
      TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ioi 0) Set.univ
        (fun t x ↦ equilibriumSubInv t x v) ψ t₀ x₀ →
      0 ≤ max (deriv (fun t ↦ ψ t x₀) t₀ + ⟪v, gradient (ψ t₀) x₀⟫_ℝ - 1)
        (equilibriumSubInv t₀ x₀ v - kineticVelocityMin equilibriumSubInv t₀ x₀ -
          ‖v‖ ^ 2 / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × E × E ↦ ‖p.2.2‖ ^ 2 / 2)
        (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) :=
      (((continuous_norm.comp (continuous_snd.comp continuous_snd)).pow 2).div_const 2).continuousOn
    have h2 : ContinuousOn (fun p : ℝ × E × E ↦ p.1 / (1 + p.1))
        (Set.Ioi 0 ×ˢ Set.univ ×ˢ Set.univ) :=
      continuous_fst.continuousOn.div (continuous_const.add continuous_fst).continuousOn
        fun p hp ↦ by linarith [Set.mem_Ioi.mp hp.1]
    exact h1.sub h2
  · intro t ht x v
    rw [equilibriumSubInv_apply]
    have hpos : 0 < 1 + t := by linarith
    have hfrac : |-(t / (1 + t))| ≤ 1 := by
      rw [abs_neg, abs_of_pos (div_pos ht hpos), div_le_one hpos]
      linarith
    simpa [sub_eq_add_neg] using hfrac
  · intro ε hε
    refine ⟨ε, hε, fun t ht x v ↦ ?_⟩
    rw [equilibriumSubInv_apply]
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hlt : t / (1 + t) < t := by
      rw [div_lt_iff₀ hpos]
      nlinarith [ht.1]
    have habs : |-(t / (1 + t))| < ε := by
      rw [abs_neg, abs_of_pos (div_pos ht.1 hpos)]
      exact hlt.trans ht.2
    simpa [sub_eq_add_neg] using habs
  · intro v t₀ x₀ _ _ _
    refine le_trans ?_ (le_max_right _ _)
    rw [kineticVelocityMin_equilibriumSubInv, equilibriumSubInv_apply]
    linarith

/-- **Sharpness of the `argmin = {0}` stationary-minimum constraint**: `equilibriumSubInv` fails
`IsKineticHJSupersolution` (solely at the third line of $(\mathcal{P}^0)$). -/
theorem not_isKineticHJSupersolution_equilibriumSubInv :
    ¬ IsKineticHJSupersolution (equilibriumSubInv (E := E)) := by
  intro hsup
  rw [isKineticHJSupersolution_iff] at hsup
  have harg : ∀ w : E,
      equilibriumSubInv 1 (0 : E) w = kineticVelocityMin equilibriumSubInv 1 (0 : E) ↔ w = 0 := by
    intro w
    rw [kineticVelocityMin_equilibriumSubInv, equilibriumSubInv_apply]
    constructor
    · intro h
      have hsq : ‖w‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · rintro rfl
      norm_num
  let χ : ℝ → ℝ := fun t ↦ -(t / (1 + t))
  have hcd : ContDiffAt ℝ 1 χ 1 :=
    (contDiffAt_id.div (contDiffAt_const.add contDiffAt_id) (by norm_num)).neg
  have htouch : TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0)
      (fun t ↦ kineticVelocityMin (equilibriumSubInv (E := E)) t 0) χ 1 := by
    rw [TauCeti.PDE.touchesFromBelowOn_iff]
    refine ⟨zero_lt_one, ?_, Filter.Eventually.of_forall fun t ↦ ?_⟩
    · rw [kineticVelocityMin_equilibriumSubInv]
    · rw [kineticVelocityMin_equilibriumSubInv]
  have hineq := hsup.2.2 0 1 harg χ hcd htouch
  have hd : deriv χ 1 = -1 / (1 + (1 : ℝ)) ^ 2 :=
    (hasDerivAt_neg_div_one_add (t₀ := 1) (by norm_num)).deriv
  rw [hd] at hineq
  norm_num at hineq

/-- `equilibriumSubInv` is *not* a viscosity solution of $(\mathcal{P}^0)$, proving that the
stationary-minimum equation when `argmin_w u = {0}` is indispensable for uniqueness. -/
theorem not_isKineticHJSolution_equilibriumSubInv :
    ¬ IsKineticHJSolution (equilibriumSubInv (E := E)) :=
  fun h ↦ not_isKineticHJSupersolution_equilibriumSubInv (isKineticHJSolution_iff.mp h).2

end ViscosityDefs

/-! ### Section 4: Variational Existence and Comparison Uniqueness -/

private lemma kineticHopfLax_eq_seqHopfLax {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ_in : E → E → ℝ) :
    kineticHopfLax φ_in = seqHopfLax φ_in := by
  ext T x v
  rw [kineticHopfLax_apply, seqHopfLax_def]
  dsimp only
  by_cases hT : 0 ≤ T
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hT h, ite_eq_left_iff.mpr fun h ↦ absurd hT h]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨γ, hx, hv, rfl⟩
      exact ⟨γ.startPos, γ.numJumps, γ.jumpTime, γ.vel, γ.jumpTime_zero, γ.strictMono_jumpTime,
        γ.jumpTime_last_le, γ.vel_ne, hx, hv, rfl⟩
    · rintro ⟨y, n, t, w, ht0, hmono, hlast, hw, hx, hv, rfl⟩
      exact ⟨⟨y, n, t, w, ht0, hmono, hlast, hw⟩, hx, hv, rfl⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hT, ite_eq_right_iff.mpr fun h ↦ absurd h hT]

/-- **Kinetic Hopf–Lax viscosity representation** (Bouin–Calvez–Grenier–Nadin, *J. Lond. Math.
Soc.* (2) **108** (2023), 141–189): on any finite-dimensional real inner product space `E`, for
every continuous initial datum `φ_in : E → E → ℝ` such that `φ_in(x, v) - ‖v‖ ^ 2 / 2` is
uniformly bounded on `E × E`, the variational formula `kineticHopfLax φ_in` is a viscosity
solution of the Cauchy problem `IsKineticHJCauchySolution φ_in` for $(\mathcal{P}^0)$ with relaxed
initial trace `kineticRelaxedInit φ_in`. -/
theorem bouin_calvez_grenier_nadin_hopfLax_viscosity
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    (hbdd : ∃ M : ℝ, ∀ x v : E, |φ_in x v - ‖v‖ ^ 2 / 2| ≤ M) :
    IsKineticHJCauchySolution φ_in (kineticHopfLax φ_in) := by
  rcases hbdd with ⟨M₀, hM₀⟩
  let M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M :=
    fun z w ↦ (hM₀ z w).trans (le_max_left M₀ 0)
  have heq : kineticHopfLax φ_in = seqHopfLax φ_in := kineticHopfLax_eq_seqHopfLax φ_in
  rw [isKineticHJCauchySolution_iff]
  refine ⟨?_, ⟨M, hM_nn, fun t _ x v ↦ abs_kineticHopfLax_sub_norm_sq_div_two_le hφ t x v⟩,
    ?_, ?_⟩
  · simpa only [heq] using continuousOn_seqHopfLax hcont hφ
  · rw [isKineticHJSolution_iff, isKineticHJSubsolution_iff, isKineticHJSupersolution_iff]
    have hbdd_u : ∀ t > 0, ∀ x : E, BddBelow (Set.range (kineticHopfLax φ_in t x)) := by
      intro t _ x
      refine ⟨-M, ?_⟩
      rintro _ ⟨w, rfl⟩
      have hb := (abs_le.mp (abs_kineticHopfLax_sub_norm_sq_div_two_le hφ t x w)).1
      linarith [sq_nonneg ‖w‖]
    refine ⟨⟨hbdd_u, ?_, ?_, ?_⟩, ⟨hbdd_u, ?_, ?_⟩⟩
    · intro t ht x v
      rw [kineticVelocityMin_apply, heq, ciInf_seqHopfLax_eq_zero_vel hφ ht x]
      linarith [seqHopfLax_le_add_norm_sq_div_two hφ ht x v 0]
    · intro v t₀ x₀ ψ hψ htouch
      rw [heq] at htouch
      exact seqHopfLax_subsolution_transport hφ v t₀ x₀ ψ hψ htouch
    · intro x₀ t₀ χ hχ htouch
      simp only [kineticVelocityMin_apply, heq] at htouch
      exact seqHopfLax_subsolution_min hφ x₀ t₀ χ hχ htouch
    · intro v t₀ x₀ ψ hψ htouch
      rw [kineticVelocityMin_apply]
      simp only [heq] at htouch ⊢
      exact seqHopfLax_supersolution_transport hcont hφ v t₀ x₀ ψ hψ htouch
    · intro x₀ t₀ huniq χ hχ htouch
      simp only [kineticVelocityMin_apply, heq] at huniq htouch
      exact seqHopfLax_supersolution_min hcont hφ x₀ t₀ huniq χ hχ htouch
  · intro K hK ε hε
    simp only [kineticRelaxedInit_apply, heq]
    exact seqHopfLax_tendsto_relaxedInit_on_compact hcont hφ K hK hε

private lemma le_of_isKineticHJCauchySolution
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    (hbdd : ∃ M : ℝ, ∀ x v : E, |φ_in x v - ‖v‖ ^ 2 / 2| ≤ M)
    {u₁ u₂ : ℝ → E → E → ℝ}
    (hu₁ : IsKineticHJCauchySolution φ_in u₁)
    (hu₂ : IsKineticHJCauchySolution φ_in u₂)
    {t : ℝ} (ht : 0 < t) (x v : E) :
    u₁ t x v ≤ u₂ t x v := by
  rcases hbdd with ⟨M₀, hM₀⟩
  rw [isKineticHJCauchySolution_iff] at hu₁ hu₂
  rcases hu₁ with ⟨hu₁_cont, ⟨M₁, _, hu₁_bdd⟩, hu₁_sol, hu₁_init⟩
  rcases hu₂ with ⟨hu₂_cont, ⟨M₂, _, hu₂_bdd⟩, hu₂_sol, hu₂_init⟩
  have hu₁_sub : IsKineticHJSubsolution u₁ := (isKineticHJSolution_iff.mp hu₁_sol).1
  have hu₂_sub : IsKineticHJSubsolution u₂ := (isKineticHJSolution_iff.mp hu₂_sol).1
  have hu₂_sup : IsKineticHJSupersolution u₂ := (isKineticHJSolution_iff.mp hu₂_sol).2
  have hzero₁ : ∀ s > 0, ∀ z : E, u₁ s z 0 = kineticVelocityMin u₁ s z :=
    fun _ hs z ↦ hu₁_sub.eval_zero_eq_kineticVelocityMin hs z
  have hzero₂ : ∀ s > 0, ∀ z : E, u₂ s z 0 = kineticVelocityMin u₂ s z :=
    fun _ hs z ↦ hu₂_sub.eval_zero_eq_kineticVelocityMin hs z
  rw [isKineticHJSubsolution_iff] at hu₁_sub
  rw [isKineticHJSupersolution_iff] at hu₂_sup
  let M := max 1 (max M₀ (max M₁ M₂))
  have hM : 1 ≤ M := le_max_left _ _
  have hφ : ∀ z w : E, |φ_in z w - ‖w‖ ^ 2 / 2| ≤ M :=
    fun z w ↦ (hM₀ z w).trans ((le_max_left _ _).trans (le_max_right 1 _))
  have hcont_init : Continuous (Function.uncurry (kineticRelaxedInit φ_in)) :=
    continuous_relaxedInit_of_continuous hcont hφ
  refine kinetic_cauchy_le hcont_init hM hu₁_cont hu₂_cont
    (fun s hs z w ↦ (hu₁_bdd s hs z w).trans
      ((le_max_left M₁ M₂).trans ((le_max_right M₀ _).trans (le_max_right 1 _))))
    (fun s hs z w ↦ (hu₂_bdd s hs z w).trans
      ((le_max_right M₁ M₂).trans ((le_max_right M₀ _).trans (le_max_right 1 _))))
    ?_ ?_ hu₁_sub.2.2.1 ?_ ?_ ?_ hu₁_init hu₂_init ht x v
  · intro s hs z w
    rw [hzero₁ s hs z]
    exact ciInf_le (hu₁_sub.1 s hs z) w
  · intro s hs z w
    have hobs := hu₁_sub.2.1 s hs z w
    rw [← hzero₁ s hs z] at hobs
    linarith
  · intro x₀ t₀ χ hχ htouch
    rw [TauCeti.PDE.touchesFromAboveOn_iff] at htouch
    have htouch' : TauCeti.PDE.TouchesFromAboveOn (Set.Ioi 0)
        (fun s ↦ kineticVelocityMin u₁ s x₀) χ t₀ := by
      rw [TauCeti.PDE.touchesFromAboveOn_iff]
      refine ⟨htouch.1, (hzero₁ t₀ htouch.1 x₀).symm.trans htouch.2.1, ?_⟩
      filter_upwards [self_mem_nhdsWithin, htouch.2.2] with s hs hle
      exact (hzero₁ s hs x₀).symm.trans_le hle
    exact hu₁_sub.2.2.2 x₀ t₀ χ hχ htouch'
  · intro w s₀ y₀ ψ hψ htouch
    have hs₀ : 0 < s₀ := (TauCeti.PDE.touchesEvoFromBelowOn_iff.mp htouch).1
    have hm := hu₂_sup.2.1 w s₀ y₀ ψ hψ htouch
    rwa [← hzero₂ s₀ hs₀ y₀] at hm
  · intro y₀ s₀ huniq χ hχ htouch
    have hs₀ : 0 < s₀ := (TauCeti.PDE.touchesFromBelowOn_iff.mp htouch).1
    have huniq' : ∀ w : E, u₂ s₀ y₀ w = kineticVelocityMin u₂ s₀ y₀ ↔ w = 0 := by
      intro w
      rw [← hzero₂ s₀ hs₀ y₀]
      exact huniq w
    have htouch' : TauCeti.PDE.TouchesFromBelowOn (Set.Ioi 0)
        (fun s ↦ kineticVelocityMin u₂ s y₀) χ s₀ := by
      rw [TauCeti.PDE.touchesFromBelowOn_iff] at htouch ⊢
      refine ⟨htouch.1, (hzero₂ s₀ hs₀ y₀).symm.trans htouch.2.1, ?_⟩
      filter_upwards [self_mem_nhdsWithin, htouch.2.2] with s hs hle
      exact hle.trans_eq (hzero₂ s hs y₀)
    exact hu₂_sup.2.2 y₀ s₀ huniq' χ hχ htouch'

/-- **Uniqueness of Cauchy viscosity solutions for $(\mathcal{P}^0)$**
(Bouin–Calvez–Grenier–Nadin, *J. Lond. Math. Soc.* (2) **108** (2023), 141–189): on any
finite-dimensional real inner product space `E`, for every continuous initial datum
`φ_in : E → E → ℝ` with `φ_in(x, v) - ‖v‖ ^ 2 / 2` uniformly bounded, any two Cauchy viscosity
solutions `u₁, u₂` of $(\mathcal{P}^0)$ with initial datum `φ_in` coincide on `(0, ∞) × E × E`. -/
theorem bouin_calvez_grenier_nadin_uniqueness
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    (hbdd : ∃ M : ℝ, ∀ x v : E, |φ_in x v - ‖v‖ ^ 2 / 2| ≤ M)
    {u₁ u₂ : ℝ → E → E → ℝ}
    (hu₁ : IsKineticHJCauchySolution φ_in u₁)
    (hu₂ : IsKineticHJCauchySolution φ_in u₂)
    {t : ℝ} (ht : 0 < t) (x v : E) :
    u₁ t x v = u₂ t x v :=
  le_antisymm
    (le_of_isKineticHJCauchySolution hcont hbdd hu₁ hu₂ ht x v)
    (le_of_isKineticHJCauchySolution hcont hbdd hu₂ hu₁ ht x v)

/-- Every Cauchy viscosity solution `u` of $(\mathcal{P}^0)$ on a finite-dimensional real inner
product space `E` for continuous quadratically-bounded initial data `φ_in` is given for `t > 0`
by `kineticHopfLax φ_in`. -/
theorem eq_kineticHopfLax_of_isKineticHJCauchySolution
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ_in : E → E → ℝ} (hcont : Continuous (Function.uncurry φ_in))
    (hbdd : ∃ M : ℝ, ∀ x v : E, |φ_in x v - ‖v‖ ^ 2 / 2| ≤ M)
    {u : ℝ → E → E → ℝ} (hu : IsKineticHJCauchySolution φ_in u)
    {t : ℝ} (ht : 0 < t) (x v : E) :
    u t x v = kineticHopfLax φ_in t x v :=
  bouin_calvez_grenier_nadin_uniqueness hcont hbdd hu
    (bouin_calvez_grenier_nadin_hopfLax_viscosity hcont hbdd) ht x v

end PDE
