module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Lorenz-96 Periodic Lattice Model, Energy Trapping, Stencil Locality, and RK4 Discretization

This module formalizes Edward N. Lorenz's 1996 periodic one-dimensional atmospheric predictability
model on the cyclic ring `ZMod n → ℝ`, its kinetic-energy balance and sharp trapping sphere, its
unconditional Jacobian and Fréchet derivative theory, its asymmetric four-point spatial coupling
stencil, and its autonomous fourth-order Runge–Kutta (RK4) discretization:

1. **Periodic lattice vector field and symmetries**: quadratic advection
   `PaperLib.Dynamics.lorenz96Advection` ($B(x)_i = (x_{i+1} - x_{i-2}) x_{i-1}$) and
   forced-dissipative field `PaperLib.Dynamics.lorenz96Vec` ($V_F(x)_i = B(x)_i - x_i + F$) for
   arbitrary `n : ℕ`, quadratic scaling, cyclic shift equivariance, and spatially constant
   equilibrium characterization.
2. **Advection skew-orthogonality, kinetic energy balance, and sharp trapping sphere**: for all
   `[NeZero n]`, radial orthogonality $\sum_i x_i B(x)_i = 0$
   (`PaperLib.Dynamics.sum_mul_lorenz96Advection`), kinetic energy
   `PaperLib.Dynamics.lorenz96Energy` and rate `PaperLib.Dynamics.lorenz96EnergyRate`, trajectory
   derivative laws (`PaperLib.Dynamics.hasDerivAt_lorenz96Energy`,
   `PaperLib.Dynamics.hasDerivAt_lorenz96Energy_unforced`), and strict dissipation outside
   $\sum_i x_i^2 \le n F^2$ (`PaperLib.Dynamics.lorenz96EnergyRate_le`,
   `PaperLib.Dynamics.lorenz96EnergyRate_lt_zero_of_trapping`,
   `PaperLib.Dynamics.sum_sq_const_lorenz96`).
3. **Jacobian, Fréchet derivative, smoothness, stencil locality, RK4, and $n = 40$ benchmark**:
   the additive Kronecker-delta Jacobian `PaperLib.Dynamics.lorenz96Jacobian` and Fréchet operator
   `PaperLib.Dynamics.lorenz96FDerivCLM` valid for all `[NeZero n]`, `ContDiff` smoothness,
   `4 ≤ n` stencil entries (`PaperLib.Dynamics.lorenz96Jacobian_stencil_entries`),
   `PaperLib.Dynamics.lorenz96Stencil`, `PaperLib.Dynamics.lorenz96StencilNhd`, autonomous RK4
   rollout (`PaperLib.Dynamics.lorenz96RK4Step`, `PaperLib.Dynamics.lorenz96RK4Traj`) with $4$-step
   per time-step domain of dependence, and the $n = 40, F = 8, \Delta t = 1 / 40$ benchmark proving
   non-stationarity and $3$-step sharpness.

## Main declarations

- `PaperLib.Dynamics.lorenz96Advection`, `PaperLib.Dynamics.lorenz96Vec`,
  `PaperLib.Dynamics.lorenz96Advection_shift`, `PaperLib.Dynamics.lorenz96Vec_shift`,
  `PaperLib.Dynamics.lorenz96Advection_const`, `PaperLib.Dynamics.lorenz96Vec_const`,
  `PaperLib.Dynamics.lorenz96Vec_const_self`, `PaperLib.Dynamics.lorenz96Vec_const_eq_zero_iff`.
- `PaperLib.Dynamics.sum_mul_lorenz96Advection`, `PaperLib.Dynamics.lorenz96Energy`,
  `PaperLib.Dynamics.lorenz96EnergyRate`, `PaperLib.Dynamics.sum_mul_lorenz96Vec`,
  `PaperLib.Dynamics.hasDerivAt_lorenz96Energy`,
  `PaperLib.Dynamics.hasDerivAt_lorenz96Energy_unforced`,
  `PaperLib.Dynamics.lorenz96EnergyRate_le`,
  `PaperLib.Dynamics.lorenz96EnergyRate_lt_zero_of_trapping`,
  `PaperLib.Dynamics.sum_sq_const_lorenz96`.
- `PaperLib.Dynamics.lorenz96Jacobian`, `PaperLib.Dynamics.mulVec_lorenz96Jacobian`,
  `PaperLib.Dynamics.lorenz96Vec_add`, `PaperLib.Dynamics.lorenz96FDerivCLM`,
  `PaperLib.Dynamics.hasFDerivAt_lorenz96Vec`, `PaperLib.Dynamics.differentiable_lorenz96Vec`,
  `PaperLib.Dynamics.contDiff_lorenz96Vec`, `PaperLib.Dynamics.trace_lorenz96Jacobian`,
  `PaperLib.Dynamics.lorenz96Jacobian_stencil_entries`.
- `PaperLib.Dynamics.lorenz96Stencil`, `PaperLib.Dynamics.card_lorenz96Stencil_le_four`,
  `PaperLib.Dynamics.card_lorenz96Stencil_eq_four`,
  `PaperLib.Dynamics.lorenz96Jacobian_eq_zero_of_notMem_stencil`,
  `PaperLib.Dynamics.lorenz96Vec_congr_stencil`, `PaperLib.Dynamics.lorenz96StencilNhd`,
  `PaperLib.Dynamics.lorenz96RK4Step`, `PaperLib.Dynamics.lorenz96RK4Traj`,
  `PaperLib.Dynamics.lorenz96RK4Step_congr_stencilNhd`,
  `PaperLib.Dynamics.lorenz96RK4Traj_congr_stencilNhd`.
- `PaperLib.Dynamics.lorenz96BenchmarkState`, `PaperLib.Dynamics.card_lorenz96Stencil_forty`,
  `PaperLib.Dynamics.lorenz96Vec_benchmarkState_ne_zero`,
  `PaperLib.Dynamics.lorenz96RK4Step_benchmarkState_ne_self`,
  `PaperLib.Dynamics.exists_eq_on_stencilNhd_three_and_rk4Step_ne`.

## References

* Wei Kang, Liang Xu, *Sparsity-Based Kalman Filters for Data Assimilation*, arXiv:1810.04236
  (2018) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### Part A: Lorenz-96 periodic lattice vector field and symmetries -/

section VectorField

variable {n : ℕ}

/-- The Lorenz-96 quadratic advection operator $B(x)_i = (x_{i+1} - x_{i-2}) x_{i-1}$. -/
def lorenz96Advection (x : ZMod n → ℝ) (i : ZMod n) : ℝ := (x (i + 1) - x (i - 2)) * x (i - 1)

lemma lorenz96Advection_def (x : ZMod n → ℝ) :
    lorenz96Advection x = fun i ↦ (x (i + 1) - x (i - 2)) * x (i - 1) := by rfl

@[simp, grind =] lemma lorenz96Advection_apply (x : ZMod n → ℝ) (i : ZMod n) :
    lorenz96Advection x i = (x (i + 1) - x (i - 2)) * x (i - 1) := by rfl

/-- The forced-dissipative Lorenz-96 vector field $V_F(x)_i = B(x)_i - x_i + F$ on `ZMod n → ℝ`. -/
def lorenz96Vec (F : ℝ) (x : ZMod n → ℝ) (i : ZMod n) : ℝ := lorenz96Advection x i - x i + F

lemma lorenz96Vec_def (F : ℝ) (x : ZMod n → ℝ) :
    lorenz96Vec F x = fun i ↦ lorenz96Advection x i - x i + F := by rfl

@[simp, grind =] lemma lorenz96Vec_apply (F : ℝ) (x : ZMod n → ℝ) (i : ZMod n) :
    lorenz96Vec F x i = lorenz96Advection x i - x i + F := by rfl

/-- At the zero profile, `lorenz96Advection` vanishes identically. -/
@[simp, grind =] theorem lorenz96Advection_zero : lorenz96Advection (0 : ZMod n → ℝ) = 0 := by
  ext i; simp

/-- Quadratic homogeneity of `lorenz96Advection`: scaling $x$ by $c$ scales $B(x)_i$ by $c^2$. -/
@[grind =] theorem lorenz96Advection_smul (c : ℝ) (x : ZMod n → ℝ) (i : ZMod n) :
    lorenz96Advection (c • x) i = c ^ 2 * lorenz96Advection x i := by
  simp only [lorenz96Advection_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise cyclic shift equivariance of `lorenz96Advection` along `ZMod n`. -/
theorem lorenz96Advection_shift_apply (x : ZMod n → ℝ) (k i : ZMod n) :
    lorenz96Advection (fun j ↦ x (j + k)) i = lorenz96Advection x (i + k) := by
  simp only [lorenz96Advection_apply]
  rw [show i + 1 + k = i + k + 1 by abel, show i - 2 + k = i + k - 2 by abel,
    show i - 1 + k = i + k - 1 by abel]

/-- Cyclic shift equivariance of `lorenz96Advection` as an operator on `ZMod n → ℝ`. -/
theorem lorenz96Advection_shift (x : ZMod n → ℝ) (k : ZMod n) :
    lorenz96Advection (fun j ↦ x (j + k)) = fun i ↦ lorenz96Advection x (i + k) :=
  funext fun i ↦ lorenz96Advection_shift_apply x k i

/-- Pointwise cyclic shift equivariance of `lorenz96Vec` along `ZMod n`. -/
theorem lorenz96Vec_shift_apply (F : ℝ) (x : ZMod n → ℝ) (k i : ZMod n) :
    lorenz96Vec F (fun j ↦ x (j + k)) i = lorenz96Vec F x (i + k) := by
  rw [lorenz96Vec_apply, lorenz96Vec_apply, lorenz96Advection_shift_apply]

/-- Cyclic shift equivariance of `lorenz96Vec` as an operator on `ZMod n → ℝ`. -/
theorem lorenz96Vec_shift (F : ℝ) (x : ZMod n → ℝ) (k : ZMod n) :
    lorenz96Vec F (fun j ↦ x (j + k)) = fun i ↦ lorenz96Vec F x (i + k) :=
  funext fun i ↦ lorenz96Vec_shift_apply F x k i

/-- On any spatially constant profile `fun _ ↦ c`, the quadratic advection operator vanishes. -/
@[simp] theorem lorenz96Advection_const (c : ℝ) : lorenz96Advection (fun _ : ZMod n ↦ c) = 0 := by
  ext i; simp

/-- On a spatially constant profile `fun _ ↦ c`, `lorenz96Vec F` evaluates to `fun _ ↦ F - c`. -/
theorem lorenz96Vec_const (F c : ℝ) : lorenz96Vec F (fun _ : ZMod n ↦ c) = fun _ ↦ F - c := by
  ext i; simp [sub_eq_neg_add, add_comm]

/-- The spatially uniform forcing profile `fun _ ↦ F` is an equilibrium of `lorenz96Vec F`. -/
@[simp] theorem lorenz96Vec_const_self (F : ℝ) : lorenz96Vec F (fun _ : ZMod n ↦ F) = 0 := by
  rw [lorenz96Vec_const, sub_self]; rfl

/-- A spatially constant profile `fun _ ↦ c` on `ZMod n` is an equilibrium of `lorenz96Vec F` if
and only if $c = F$. -/
theorem lorenz96Vec_const_eq_zero_iff (F c : ℝ) :
    lorenz96Vec F (fun _ : ZMod n ↦ c) = 0 ↔ c = F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lorenz96Vec_const_self _⟩
  have h0 := congr_fun h (0 : ZMod n)
  simp only [lorenz96Vec_apply, lorenz96Advection_apply, sub_self, zero_mul, zero_sub,
    Pi.zero_apply] at h0
  linarith

end VectorField

/-! ### Part B: Advection skew-orthogonality, kinetic energy balance, and sharp trapping sphere -/

section EnergyBalance

variable {n : ℕ} [NeZero n]

/-- Radial skew-orthogonality of the Lorenz-96 quadratic advection term: for every `[NeZero n]` and
profile $x$, $\sum_{i \in \mathbb{Z}/n\mathbb{Z}} x_i B(x)_i = 0$ without any bound $n \ge 4$. -/
theorem sum_mul_lorenz96Advection (x : ZMod n → ℝ) :
    ∑ i : ZMod n, x i * lorenz96Advection x i = 0 := by
  have hsplit : ∀ i : ZMod n, x i * lorenz96Advection x i =
      x i * x (i + 1) * x (i - 1) - x i * x (i - 2) * x (i - 1) := fun i ↦ by
    rw [lorenz96Advection_apply]; ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  suffices hshift : ∑ i : ZMod n, x i * x (i - 2) * x (i - 1) =
      ∑ i : ZMod n, x i * x (i + 1) * x (i - 1) by rw [hshift, sub_self]
  refine (Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
    (fun i ↦ x (i + 1) * x (i + 1 - 2) * x (i + 1 - 1))
    (fun j ↦ x j * x (j - 2) * x (j - 1)) (fun _ ↦ rfl)).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show i + 1 - 2 = i - 1 by ring, show i + 1 - 1 = i by ring]; ring

/-- The Lorenz-96 total kinetic energy $E(x) = \frac{1}{2} \sum_i x_i^2$ on `ZMod n → ℝ`. -/
noncomputable def lorenz96Energy (x : ZMod n → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ i : ZMod n, (x i) ^ 2

lemma lorenz96Energy_def (x : ZMod n → ℝ) :
    lorenz96Energy x = (1 / 2 : ℝ) * ∑ i : ZMod n, (x i) ^ 2 := by rfl

/-- At the zero state, `lorenz96Energy` equals $0$. -/
@[grind =] lemma lorenz96Energy_zero : lorenz96Energy (0 : ZMod n → ℝ) = 0 := by
  simp [lorenz96Energy_def]

/-- Total kinetic energy `lorenz96Energy` is non-negative for every profile $x$. -/
theorem lorenz96Energy_nonneg (x : ZMod n → ℝ) : 0 ≤ lorenz96Energy x := by
  rw [lorenz96Energy_def]; positivity

/-- Total kinetic energy `lorenz96Energy` vanishes if and only if $x = 0$. -/
@[simp, grind =] theorem lorenz96Energy_eq_zero_iff (x : ZMod n → ℝ) :
    lorenz96Energy x = 0 ↔ x = 0 := by
  rw [lorenz96Energy_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  simp [funext_iff]

/-- The instantaneous kinetic-energy rate $\dot{E}_F(x) = \sum_i x_i V_F(x)_i$ along
`lorenz96Vec F`. -/
def lorenz96EnergyRate (F : ℝ) (x : ZMod n → ℝ) : ℝ := ∑ i : ZMod n, x i * lorenz96Vec F x i

lemma lorenz96EnergyRate_def (F : ℝ) (x : ZMod n → ℝ) :
    lorenz96EnergyRate F x = ∑ i : ZMod n, x i * lorenz96Vec F x i := by rfl

/-- Pairing identity for `lorenz96Vec`: advection cancels identically, leaving linear damping
$-\sum_i x_i^2$ plus external forcing power $F \sum_i x_i$. -/
theorem sum_mul_lorenz96Vec (F : ℝ) (x : ZMod n → ℝ) :
    ∑ i : ZMod n, x i * lorenz96Vec F x i =
      -∑ i : ZMod n, (x i) ^ 2 + F * ∑ i : ZMod n, x i := by
  have hterm : ∀ i : ZMod n,
      x i * lorenz96Vec F x i = x i * lorenz96Advection x i - (x i) ^ 2 + F * x i := fun i ↦ by
    rw [lorenz96Vec_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_mul_lorenz96Advection]; ring

/-- Expression of `lorenz96EnergyRate` in terms of `lorenz96Energy` and the spatial sum of $x$. -/
theorem lorenz96EnergyRate_eq (F : ℝ) (x : ZMod n → ℝ) :
    lorenz96EnergyRate F x = -2 * lorenz96Energy x + F * ∑ i : ZMod n, x i := by
  rw [lorenz96EnergyRate_def, sum_mul_lorenz96Vec, lorenz96Energy_def]; ring

/-- Along any curve $\gamma : \mathbb{R} \to (\mathbb{Z}/n\mathbb{Z} \to \mathbb{R})$
differentiable at $t$ with $\gamma'(t) = V_F(\gamma(t))$, the composite kinetic energy
$s \mapsto E(\gamma(s))$ has derivative `lorenz96EnergyRate F (γ t)` at $t$. -/
theorem hasDerivAt_lorenz96Energy_rate {F t : ℝ} {γ : ℝ → ZMod n → ℝ}
    (hγ : HasDerivAt γ (lorenz96Vec F (γ t)) t) :
    HasDerivAt (fun s ↦ lorenz96Energy (γ s)) (lorenz96EnergyRate F (γ t)) t := by
  have hcoord : ∀ i : ZMod n, HasDerivAt (fun s ↦ (γ s i) ^ 2)
      (lorenz96Vec F (γ t) i * γ t i + γ t i * lorenz96Vec F (γ t) i) t := fun i ↦ by
    have hi : HasDerivAt (fun s ↦ γ s i) (lorenz96Vec F (γ t) i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        t hγ
    simpa only [sq] using hi.fun_mul hi
  refine ((HasDerivAt.fun_sum fun i _ ↦ hcoord i).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [lorenz96EnergyRate_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Kinetic-energy balance along a differentiable Lorenz-96 trajectory
$\gamma'(t) = V_F(\gamma(t))$: the time derivative of $E(\gamma(s))$ at $t$ equals
$-2 E(\gamma(t)) + F \sum_i \gamma_i(t)$. -/
theorem hasDerivAt_lorenz96Energy {F t : ℝ} {γ : ℝ → ZMod n → ℝ}
    (hγ : HasDerivAt γ (lorenz96Vec F (γ t)) t) :
    HasDerivAt (fun s ↦ lorenz96Energy (γ s))
      (-2 * lorenz96Energy (γ t) + F * ∑ i : ZMod n, γ t i) t := by
  rw [← lorenz96EnergyRate_eq]; exact hasDerivAt_lorenz96Energy_rate hγ

/-- Unforced kinetic-energy dissipation law ($F = 0$): along any trajectory satisfying
$\gamma'(t) = V_0(\gamma(t))$, total kinetic energy decays at rate $-2 E(\gamma(t))$. -/
theorem hasDerivAt_lorenz96Energy_unforced {t : ℝ} {γ : ℝ → ZMod n → ℝ}
    (hγ : HasDerivAt γ (lorenz96Vec 0 (γ t)) t) :
    HasDerivAt (fun s ↦ lorenz96Energy (γ s)) (-2 * lorenz96Energy (γ t)) t := by
  simpa using hasDerivAt_lorenz96Energy hγ

/-- Exact sitewise square-completion identity for `lorenz96EnergyRate`:
$\dot{E}_F(x) = \frac{1}{2}(n F^2 - \sum_i x_i^2) - \frac{1}{2}\sum_i (x_i - F)^2$. -/
theorem lorenz96EnergyRate_eq_half_sub_sq (F : ℝ) (x : ZMod n → ℝ) :
    lorenz96EnergyRate F x =
      (1 / 2 : ℝ) * ((n : ℝ) * F ^ 2 - ∑ i : ZMod n, (x i) ^ 2) -
        (1 / 2 : ℝ) * ∑ i : ZMod n, (x i - F) ^ 2 := by
  rw [lorenz96EnergyRate_def, sum_mul_lorenz96Vec,
    show (n : ℝ) * F ^ 2 = ∑ _i : ZMod n, F ^ 2 by simp [ZMod.card]]
  have hpoint : ∀ i : ZMod n, (1 / 2 : ℝ) * (F ^ 2 - (x i) ^ 2) - (1 / 2 : ℝ) * (x i - F) ^ 2 =
      -(x i) ^ 2 + F * x i := fun _ ↦ by ring
  rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [← hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]

/-- Global upper bound on `lorenz96EnergyRate`:
$\dot{E}_F(x) \le \frac{1}{2}(n F^2 - \sum_{i \in \mathbb{Z}/n\mathbb{Z}} x_i^2)$. -/
theorem lorenz96EnergyRate_le (F : ℝ) (x : ZMod n → ℝ) :
    lorenz96EnergyRate F x ≤ (1 / 2 : ℝ) * ((n : ℝ) * F ^ 2 - ∑ i : ZMod n, (x i) ^ 2) := by
  rw [lorenz96EnergyRate_eq_half_sub_sq]
  linarith [show 0 ≤ (1 / 2 : ℝ) * ∑ i : ZMod n, (x i - F) ^ 2 by positivity]

/-- Global energy-damping inequality $\dot{E}_F(x) \le -E(x) + \frac{n}{2} F^2$. -/
theorem lorenz96EnergyRate_le_neg_energy_add (F : ℝ) (x : ZMod n → ℝ) :
    lorenz96EnergyRate F x ≤ -lorenz96Energy x + (n : ℝ) / 2 * F ^ 2 := by
  have h := lorenz96EnergyRate_le F x; rw [lorenz96Energy_def]; linarith

/-- Strict trapping-ball dissipation: outside the closed Euclidean sphere of squared radius
$n F^2$, the instantaneous kinetic-energy rate `lorenz96EnergyRate F x` is strictly negative. -/
theorem lorenz96EnergyRate_lt_zero_of_trapping {F : ℝ} {x : ZMod n → ℝ}
    (htrap : (n : ℝ) * F ^ 2 < ∑ i : ZMod n, (x i) ^ 2) :
    lorenz96EnergyRate F x < 0 := by
  linarith [lorenz96EnergyRate_le F x]

/-- The uniform equilibrium `fun _ ↦ F` lies directly on the trapping boundary
$\sum_{i \in \mathbb{Z}/n\mathbb{Z}} x_i^2 = n F^2$. -/
theorem sum_sq_const_lorenz96 (F : ℝ) : (∑ _i : ZMod n, F ^ 2) = (n : ℝ) * F ^ 2 := by
  simp [ZMod.card]

/-- Sharpness of the trapping sphere: at `fun _ ↦ F`, where $\sum_i x_i^2 = n F^2$, the energy
rate vanishes (`lorenz96EnergyRate F (fun _ ↦ F) = 0`). -/
@[simp]
theorem lorenz96EnergyRate_const_self (F : ℝ) : lorenz96EnergyRate F (fun _ : ZMod n ↦ F) = 0 := by
  simp [lorenz96EnergyRate_def]

end EnergyBalance

/-! ### Part C: Jacobian, Fréchet derivative, smoothness, stencil locality, RK4, and benchmark -/

section JacobianAndStencil

/-- The Lorenz-96 Jacobian matrix $J(x) \in \mathrm{M}_{\mathbb{Z}/n\mathbb{Z}}(\mathbb{R})$,
defined additively as the sum of four Kronecker-delta stencil terms so that $v \mapsto J(x) v$
equals the exact directional derivative even when stencil offsets alias for $n \in \{1, 2, 3\}$. -/
def lorenz96Jacobian {n : ℕ} (x : ZMod n → ℝ) : Matrix (ZMod n) (ZMod n) ℝ :=
  Matrix.of fun i j ↦
    (if j = i + 1 then x (i - 1) else 0) + (if j = i - 2 then -x (i - 1) else 0) +
    (if j = i - 1 then x (i + 1) - x (i - 2) else 0) + (if j = i then -1 else 0)

lemma lorenz96Jacobian_def {n : ℕ} (x : ZMod n → ℝ) :
    lorenz96Jacobian x = Matrix.of fun i j ↦
      (if j = i + 1 then x (i - 1) else 0) + (if j = i - 2 then -x (i - 1) else 0) +
      (if j = i - 1 then x (i + 1) - x (i - 2) else 0) + (if j = i then -1 else 0) := by rfl

@[simp, grind =] lemma lorenz96Jacobian_apply {n : ℕ} (x : ZMod n → ℝ) (i j : ZMod n) :
    lorenz96Jacobian x i j =
      (if j = i + 1 then x (i - 1) else 0) + (if j = i - 2 then -x (i - 1) else 0) +
      (if j = i - 1 then x (i + 1) - x (i - 2) else 0) + (if j = i then -1 else 0) := by rfl

section NeZeroJacobian

variable {n : ℕ} [NeZero n]

/-- Coordinatewise action of `lorenz96Jacobian x` on a tangent vector $v$, valid unconditionally
for every `[NeZero n]`. -/
@[simp, grind =] theorem mulVec_lorenz96Jacobian_apply (x v : ZMod n → ℝ) (i : ZMod n) :
    (lorenz96Jacobian x).mulVec v i =
      (v (i + 1) - v (i - 2)) * x (i - 1) + (x (i + 1) - x (i - 2)) * v (i - 1) - v i := by
  simp only [Matrix.mulVec, dotProduct, lorenz96Jacobian_apply, add_mul, ite_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- Function-level action of `lorenz96Jacobian x` on $v$, valid for all `[NeZero n]`. -/
theorem mulVec_lorenz96Jacobian (x v : ZMod n → ℝ) :
    (lorenz96Jacobian x).mulVec v = fun i ↦
      (v (i + 1) - v (i - 2)) * x (i - 1) + (x (i + 1) - x (i - 2)) * v (i - 1) - v i :=
  funext fun i ↦ mulVec_lorenz96Jacobian_apply x v i

/-- Exact second-order polynomial Taylor identity for `lorenz96Vec`:
$V_F(x + v) = V_F(x) + J(x) v + B(v)$ for every $x, v : \mathbb{Z}/n\mathbb{Z} \to \mathbb{R}$. -/
theorem lorenz96Vec_add (F : ℝ) (x v : ZMod n → ℝ) :
    lorenz96Vec F (x + v) =
      lorenz96Vec F x + (lorenz96Jacobian x).mulVec v + lorenz96Advection v := by
  ext i
  simp only [Pi.add_apply, lorenz96Vec_apply, lorenz96Advection_apply,
    mulVec_lorenz96Jacobian_apply]; ring

/-- Quadratic supremum-norm bound $\|B(v)\|_\infty \le 2 \|v\|_\infty^2$ on `lorenz96Advection`. -/
theorem norm_lorenz96Advection_le (v : ZMod n → ℝ) :
    ‖lorenz96Advection v‖ ≤ 2 * ‖v‖ ^ 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, lorenz96Advection_apply, abs_mul]
  have h1 : |v (i + 1) - v (i - 2)| ≤ ‖v‖ + ‖v‖ :=
    (abs_sub _ _).trans (add_le_add (norm_le_pi_norm v (i + 1)) (norm_le_pi_norm v (i - 2)))
  calc |v (i + 1) - v (i - 2)| * |v (i - 1)|
      ≤ (‖v‖ + ‖v‖) * ‖v‖ :=
        mul_le_mul h1 (norm_le_pi_norm v (i - 1)) (abs_nonneg _) (by positivity)
    _ = 2 * ‖v‖ ^ 2 := by ring

/-- Local Lipschitz bound on supremum-norm balls: if $\|x\|_\infty \le R$ and $\|y\|_\infty \le R$,
then $\|V_F(x) - V_F(y)\|_\infty \le (4 R + 1) \|x - y\|_\infty$. -/
theorem norm_lorenz96Vec_sub_le (F : ℝ) {x y : ZMod n → ℝ} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖lorenz96Vec F x - lorenz96Vec F y‖ ≤ (4 * R + 1) * ‖x - y‖ := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hcoord : ∀ (u : ZMod n → ℝ) (j : ZMod n), |u j| ≤ ‖u‖ :=
    fun u j ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
  have hsub : ∀ j : ZMod n, |x j - y j| ≤ ‖x - y‖ :=
    fun j ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hdecomp : lorenz96Vec F x i - lorenz96Vec F y i =
      ((x (i + 1) - y (i + 1)) - (x (i - 2) - y (i - 2))) * x (i - 1) +
        (y (i + 1) - y (i - 2)) * (x (i - 1) - y (i - 1)) - (x i - y i) := by
    simp only [lorenz96Vec_apply, lorenz96Advection_apply]; ring
  rw [Pi.sub_apply, Real.norm_eq_abs, hdecomp]
  have hd1 : |(x (i + 1) - y (i + 1)) - (x (i - 2) - y (i - 2))| ≤ 2 * ‖x - y‖ := by
    linarith [abs_sub (x (i + 1) - y (i + 1)) (x (i - 2) - y (i - 2)), hsub (i + 1), hsub (i - 2)]
  have hy12 : |y (i + 1) - y (i - 2)| ≤ 2 * R := by
    linarith [abs_sub (y (i + 1)) (y (i - 2)), hcoord y (i + 1), hcoord y (i - 2)]
  have hm1 : |((x (i + 1) - y (i + 1)) - (x (i - 2) - y (i - 2))) * x (i - 1)| ≤
      2 * ‖x - y‖ * R := by
    rw [abs_mul]
    exact mul_le_mul hd1 ((hcoord x (i - 1)).trans hx) (abs_nonneg _) (by positivity)
  have hm2 : |(y (i + 1) - y (i - 2)) * (x (i - 1) - y (i - 1))| ≤ 2 * R * ‖x - y‖ := by
    rw [abs_mul]
    exact mul_le_mul hy12 (hsub (i - 1)) (abs_nonneg _) (by positivity)
  linarith [hsub i,
    abs_sub (((x (i + 1) - y (i + 1)) - (x (i - 2) - y (i - 2))) * x (i - 1) +
      (y (i + 1) - y (i - 2)) * (x (i - 1) - y (i - 1))) (x i - y i),
    abs_add_le (((x (i + 1) - y (i + 1)) - (x (i - 2) - y (i - 2))) * x (i - 1))
      ((y (i + 1) - y (i - 2)) * (x (i - 1) - y (i - 1)))]

/-- The continuous linear Fréchet derivative operator on `ZMod n → ℝ` induced by
`lorenz96Jacobian x`. -/
def lorenz96FDerivCLM (x : ZMod n → ℝ) : (ZMod n → ℝ) →L[ℝ] (ZMod n → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : ZMod n, lorenz96Jacobian x i j • ContinuousLinearMap.proj (R := ℝ) j

lemma lorenz96FDerivCLM_def (x : ZMod n → ℝ) :
    lorenz96FDerivCLM x = ContinuousLinearMap.pi fun i ↦
      ∑ j : ZMod n, lorenz96Jacobian x i j • ContinuousLinearMap.proj (R := ℝ) j := by rfl

@[simp, grind =] lemma lorenz96FDerivCLM_apply (x v : ZMod n → ℝ) :
    lorenz96FDerivCLM x v = (lorenz96Jacobian x).mulVec v := by
  ext i; simp [lorenz96FDerivCLM_def, Matrix.mulVec, dotProduct]

/-- Unconditional Fréchet derivative of `lorenz96Vec F` at $x$: for every `[NeZero n]`,
`lorenz96Vec F` has Fréchet derivative `lorenz96FDerivCLM x` at $x$. -/
theorem hasFDerivAt_lorenz96Vec (F : ℝ) (x : ZMod n → ℝ) :
    HasFDerivAt (lorenz96Vec F) (lorenz96FDerivCLM x) x := by
  rw [hasFDerivAt_pi']; intro i
  have hp : ∀ j : ZMod n, HasFDerivAt (fun y : ZMod n → ℝ ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) j) x :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) j).hasFDerivAt
  have hadv : HasFDerivAt (fun y : ZMod n → ℝ ↦ (y (i + 1) - y (i - 2)) * y (i - 1))
      (x (i - 1) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) (i + 1) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) (i - 2)) +
        (x (i + 1) - x (i - 2)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) (i - 1)) x := by
    simpa [add_comm] using ((hp (i + 1)).fun_sub (hp (i - 2))).fun_mul (hp (i - 1))
  refine ((hadv.fun_sub (hp i)).add_const F).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, lorenz96FDerivCLM_apply, mulVec_lorenz96Jacobian_apply,
    smul_eq_mul]; ring

/-- Explicit formula for `fderiv ℝ (lorenz96Vec F) x`. -/
@[simp, grind =] theorem fderiv_lorenz96Vec (F : ℝ) (x : ZMod n → ℝ) :
    fderiv ℝ (lorenz96Vec F) x = lorenz96FDerivCLM x := (hasFDerivAt_lorenz96Vec F x).fderiv

/-- Smoothness of `lorenz96Vec F` of arbitrary order $m \in \mathbb{N} \cup \{\infty, \omega\}$
(`WithTop ℕ∞`) on `ZMod n → ℝ`. -/
theorem contDiff_lorenz96Vec (F : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (lorenz96Vec F : (ZMod n → ℝ) → ZMod n → ℝ) := by
  rw [contDiff_pi]; intro i
  have hp : ∀ j : ZMod n, ContDiff ℝ m (fun y : ZMod n → ℝ ↦ y j) :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ZMod n ↦ ℝ) j).contDiff
  exact (((hp (i + 1)).sub (hp (i - 2))).mul (hp (i - 1))).sub (hp i) |>.add contDiff_const

/-- Global Fréchet differentiability of `lorenz96Vec F` on `ZMod n → ℝ`. -/
theorem differentiable_lorenz96Vec (F : ℝ) :
    Differentiable ℝ (lorenz96Vec F : (ZMod n → ℝ) → ZMod n → ℝ) :=
  fun x ↦ (hasFDerivAt_lorenz96Vec F x).differentiableAt

end NeZeroJacobian

private lemma zmod_natCast_ne_zero_of_lt {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ((k : ℕ) : ZMod n) ≠ 0 := by
  have hne : NeZero n := ⟨by omega⟩
  intro h; have hval := congr_arg ZMod.val h
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at hval; omega

/-- For $n \ge 3$, every diagonal entry of `lorenz96Jacobian x` equals $-1$. -/
theorem lorenz96Jacobian_diag_of_three_le {n : ℕ} (hn : 3 ≤ n) (x : ZMod n → ℝ) (i : ZMod n) :
    lorenz96Jacobian x i i = -1 := by
  have h1 : (1 : ZMod n) ≠ 0 := mod_cast zmod_natCast_ne_zero_of_lt (n := n) (k := 1)
    (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := mod_cast zmod_natCast_ne_zero_of_lt (n := n) (k := 2)
    (by omega) (by omega)
  simp [lorenz96Jacobian_apply, show i ≠ i + 1 from fun h ↦ h1 (by linear_combination -h),
    show i ≠ i - 2 from fun h ↦ h2 (by linear_combination h),
    show i ≠ i - 1 from fun h ↦ h1 (by linear_combination h)]

/-- Constant phase-space volume contraction of the Lorenz-96 system: for $n \ge 3$, the trace of
`lorenz96Jacobian x` (coordinate divergence of `lorenz96Vec F`) is identically $-n$. -/
theorem trace_lorenz96Jacobian {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : ZMod n → ℝ) :
    Matrix.trace (lorenz96Jacobian x) = -(n : ℝ) := by
  rw [Matrix.trace]; simp_rw [Matrix.diag_apply, lorenz96Jacobian_diag_of_three_le hn]
  simp [ZMod.card]

private lemma stencil_pairwise_ne_of_four_le {n : ℕ} (hn : 4 ≤ n) (i : ZMod n) :
    i - 2 ≠ i - 1 ∧ i - 2 ≠ i ∧ i - 2 ≠ i + 1 ∧
      i - 1 ≠ i ∧ i - 1 ≠ i + 1 ∧ i ≠ i + 1 := by
  have h1 : (1 : ZMod n) ≠ 0 := mod_cast zmod_natCast_ne_zero_of_lt (n := n) (k := 1)
    (by omega) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := mod_cast zmod_natCast_ne_zero_of_lt (n := n) (k := 2)
    (by omega) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := mod_cast zmod_natCast_ne_zero_of_lt (n := n) (k := 3)
    (by omega) (by omega)
  exact ⟨fun h ↦ h1 (by linear_combination -h), fun h ↦ h2 (by linear_combination -h),
    fun h ↦ h3 (by linear_combination -h), fun h ↦ h1 (by linear_combination -h),
    fun h ↦ h2 (by linear_combination -h), fun h ↦ h1 (by linear_combination -h)⟩

/-- Entrywise stencil reduction of `lorenz96Jacobian` for $n \ge 4$: the four stencil columns
$i - 2, i - 1, i, i + 1$ are distinct and evaluate to $-x_{i-1}$, $x_{i+1} - x_{i-2}$, $-1$, and
$x_{i-1}$. -/
theorem lorenz96Jacobian_stencil_entries {n : ℕ} (hn : 4 ≤ n) (x : ZMod n → ℝ) (i : ZMod n) :
    lorenz96Jacobian x i (i - 2) = -x (i - 1) ∧
      lorenz96Jacobian x i (i - 1) = x (i + 1) - x (i - 2) ∧
      lorenz96Jacobian x i i = -1 ∧
      lorenz96Jacobian x i (i + 1) = x (i - 1) := by
  obtain ⟨h21, h20, h2p, h10, h1p, h0p⟩ := stencil_pairwise_ne_of_four_le hn i
  exact ⟨by simp [lorenz96Jacobian_apply, h2p, h21, h20],
    by simp [lorenz96Jacobian_apply, h1p, Ne.symm h21, h10],
    by simp [lorenz96Jacobian_apply, h0p, Ne.symm h20, Ne.symm h10],
    by simp [lorenz96Jacobian_apply, Ne.symm h2p, Ne.symm h1p, Ne.symm h0p]⟩

/-! ### Spatial four-point stencil and iterated stencil neighborhoods -/

section Stencil

variable {n : ℕ}

/-- The asymmetric four-point spatial coupling stencil $\mathcal{S}(i) = \{i - 2, i - 1, i, i + 1\}$
at site $i \in \mathbb{Z}/n\mathbb{Z}$. -/
def lorenz96Stencil (i : ZMod n) : Finset (ZMod n) := {i - 2, i - 1, i, i + 1}

lemma lorenz96Stencil_def (i : ZMod n) : lorenz96Stencil i = {i - 2, i - 1, i, i + 1} := by rfl

@[simp, grind =] lemma mem_lorenz96Stencil {i j : ZMod n} :
    j ∈ lorenz96Stencil i ↔ j = i - 2 ∨ j = i - 1 ∨ j = i ∨ j = i + 1 := by
  simp [lorenz96Stencil_def]

/-- Every site $i$ belongs to its own stencil `lorenz96Stencil i`. -/
theorem self_mem_lorenz96Stencil (i : ZMod n) : i ∈ lorenz96Stencil i := by simp

/-- For every $n \in \mathbb{N}$ and site $i$, `lorenz96Stencil i` has at most $4$ elements. -/
theorem card_lorenz96Stencil_le_four (i : ZMod n) : (lorenz96Stencil i).card ≤ 4 := by
  rw [lorenz96Stencil_def]
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))

/-- For $n \ge 4$, `lorenz96Stencil i` has exact cardinality $4$ at every site $i$. -/
theorem card_lorenz96Stencil_eq_four (hn : 4 ≤ n) (i : ZMod n) :
    (lorenz96Stencil i).card = 4 := by
  obtain ⟨h21, h20, h2p, h10, h1p, h0p⟩ := stencil_pairwise_ne_of_four_le hn i
  rw [lorenz96Stencil_def, Finset.card_insert_of_notMem (by simp [h21, h20, h2p]),
    Finset.card_insert_of_notMem (by simp [h10, h1p]),
    Finset.card_insert_of_notMem (by simp [h0p]), Finset.card_singleton]

/-- Jacobian sparsity outside `lorenz96Stencil`: if $j \notin \mathcal{S}(i)$, then
$J(x)_{i, j} = 0$. -/
theorem lorenz96Jacobian_eq_zero_of_notMem_stencil (x : ZMod n → ℝ) {i j : ZMod n}
    (hj : j ∉ lorenz96Stencil i) : lorenz96Jacobian x i j = 0 := by
  rw [mem_lorenz96Stencil] at hj; push Not at hj
  rcases hj with ⟨h1, h2, h3, h4⟩; simp [lorenz96Jacobian_apply, h1, h2, h3, h4]

/-- Stencil locality of `lorenz96Advection`: agreement on `lorenz96Stencil i` gives $B(x)_i =
B(y)_i$. -/
theorem lorenz96Advection_congr_stencil {x y : ZMod n → ℝ} {i : ZMod n}
    (hxy : ∀ j ∈ lorenz96Stencil i, x j = y j) :
    lorenz96Advection x i = lorenz96Advection y i := by
  simp only [lorenz96Advection_apply]
  rw [hxy (i + 1) (by simp), hxy (i - 2) (by simp), hxy (i - 1) (by simp)]

/-- Stencil locality of `lorenz96Vec`: agreement on `lorenz96Stencil i` gives $V_F(x)_i =
V_F(y)_i$. -/
theorem lorenz96Vec_congr_stencil (F : ℝ) {x y : ZMod n → ℝ} {i : ZMod n}
    (hxy : ∀ j ∈ lorenz96Stencil i, x j = y j) :
    lorenz96Vec F x i = lorenz96Vec F y i := by
  rw [lorenz96Vec_apply, lorenz96Vec_apply, lorenz96Advection_congr_stencil hxy,
    hxy i (self_mem_lorenz96Stencil i)]

/-- The $k$-step iterated stencil neighborhood $\mathcal{N}_k(S) \subseteq \mathbb{Z}/n\mathbb{Z}$
of a target set $S$ of grid sites. -/
def lorenz96StencilNhd : ℕ → Set (ZMod n) → Set (ZMod n)
  | 0, S => S
  | k + 1, S => {j : ZMod n | ∃ i ∈ lorenz96StencilNhd k S, j ∈ lorenz96Stencil i}

@[simp, grind =]
lemma lorenz96StencilNhd_zero (S : Set (ZMod n)) : lorenz96StencilNhd 0 S = S := by rfl

@[simp, grind =] lemma lorenz96StencilNhd_succ (k : ℕ) (S : Set (ZMod n)) :
    lorenz96StencilNhd (k + 1) S =
      {j : ZMod n | ∃ i ∈ lorenz96StencilNhd k S, j ∈ lorenz96Stencil i} := by rfl

/-- Extensiveness of `lorenz96StencilNhd`: $S \subseteq \mathcal{N}_k(S)$ for all $k$. -/
theorem subset_lorenz96StencilNhd (k : ℕ) (S : Set (ZMod n)) : S ⊆ lorenz96StencilNhd k S := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact fun j hj ↦ ⟨j, ih hj, self_mem_lorenz96Stencil j⟩

/-- Set monotonicity of `lorenz96StencilNhd`: $S \subseteq T \implies \mathcal{N}_k(S) \subseteq
\mathcal{N}_k(T)$. -/
theorem lorenz96StencilNhd_mono (k : ℕ) {S T : Set (ZMod n)} (hST : S ⊆ T) :
    lorenz96StencilNhd k S ⊆ lorenz96StencilNhd k T := by
  induction k with
  | zero => exact hST
  | succ k ih => rintro j ⟨i, hi, hij⟩; exact ⟨i, ih hi, hij⟩

/-- Semigroup composition law $\mathcal{N}_{k + m}(S) = \mathcal{N}_k(\mathcal{N}_m(S))$. -/
theorem lorenz96StencilNhd_add (k m : ℕ) (S : Set (ZMod n)) :
    lorenz96StencilNhd (k + m) S = lorenz96StencilNhd k (lorenz96StencilNhd m S) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_add, lorenz96StencilNhd_succ, lorenz96StencilNhd_succ, ih]

/-- Step-count monotonicity of `lorenz96StencilNhd`: $k \le m \implies \mathcal{N}_k(S) \subseteq
\mathcal{N}_m(S)$. -/
theorem lorenz96StencilNhd_mono_nat {k m : ℕ} (hkm : k ≤ m) (S : Set (ZMod n)) :
    lorenz96StencilNhd k S ⊆ lorenz96StencilNhd m S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [Nat.add_comm k d, lorenz96StencilNhd_add]
  exact subset_lorenz96StencilNhd d (lorenz96StencilNhd k S)

end Stencil

/-! ### Autonomous RK4 step and trajectory rollout for Lorenz-96 -/

section RK4

variable {n : ℕ}

/-- One step of the autonomous explicit fourth-order Runge–Kutta scheme for `lorenz96Vec F`. -/
noncomputable def lorenz96RK4Step (F dt : ℝ) (x : ZMod n → ℝ) : ZMod n → ℝ :=
  rk4Step (fun _ ↦ lorenz96Vec F) dt 0 x

lemma lorenz96RK4Step_def (F dt : ℝ) :
    lorenz96RK4Step (n := n) F dt = fun x ↦ rk4Step (fun _ ↦ lorenz96Vec F) dt 0 x := by rfl

@[simp, grind =] lemma lorenz96RK4Step_apply (F dt : ℝ) (x : ZMod n → ℝ) :
    lorenz96RK4Step F dt x = rk4Step (fun _ ↦ lorenz96Vec F) dt 0 x := by rfl

/-- Discrete trajectory generated by iterating `lorenz96RK4Step F dt` from initial profile `x0`. -/
noncomputable def lorenz96RK4Traj (F dt : ℝ) (x0 : ZMod n → ℝ) : ℕ → ZMod n → ℝ :=
  rk4Trajectory (fun _ ↦ lorenz96Vec F) dt 0 x0

lemma lorenz96RK4Traj_def (F dt : ℝ) (x0 : ZMod n → ℝ) :
    lorenz96RK4Traj F dt x0 = rk4Trajectory (fun _ ↦ lorenz96Vec F) dt 0 x0 := by rfl

@[simp, grind =] lemma lorenz96RK4Traj_zero (F dt : ℝ) (x0 : ZMod n → ℝ) :
    lorenz96RK4Traj F dt x0 0 = x0 := by rw [lorenz96RK4Traj_def, rk4Trajectory_zero]

@[simp, grind =] lemma lorenz96RK4Traj_succ (F dt : ℝ) (x0 : ZMod n → ℝ) (k : ℕ) :
    lorenz96RK4Traj F dt x0 (k + 1) = lorenz96RK4Step F dt (lorenz96RK4Traj F dt x0 k) := by
  rw [lorenz96RK4Traj_def, rk4Trajectory_succ, lorenz96RK4Step_apply,
    rk4Step_autonomous_eq (lorenz96Vec F) dt (0 + (k : ℝ) * dt) 0]

/-- Zero-step consistency of `lorenz96RK4Step`: at `dt = 0`, the state is unchanged. -/
@[grind =]
theorem lorenz96RK4Step_zero_dt (F : ℝ) (x : ZMod n → ℝ) : lorenz96RK4Step F 0 x = x := by
  rw [lorenz96RK4Step_apply, rk4Step_zero]

/-- Equilibrium preservation of `lorenz96RK4Step` at the uniform forcing state `fun _ ↦ F`. -/
@[grind =] theorem lorenz96RK4Step_const_self (F dt : ℝ) :
    lorenz96RK4Step F dt (fun _ : ZMod n ↦ F) = fun _ ↦ F := by
  rw [lorenz96RK4Step_apply]
  exact rk4Step_eq_self_of_equilibrium (fun _ ↦ lorenz96Vec_const_self F) dt 0

/-- Equilibrium stationarity of `lorenz96RK4Traj` at the uniform forcing state `fun _ ↦ F`. -/
@[grind =] theorem lorenz96RK4Traj_const_self (F dt : ℝ) (k : ℕ) :
    lorenz96RK4Traj F dt (fun _ : ZMod n ↦ F) k = fun _ ↦ F := by
  rw [lorenz96RK4Traj_def]
  exact rk4Trajectory_eq_self_of_equilibrium (fun _ ↦ lorenz96Vec_const_self F) dt 0 k

/-- Smoothness of `lorenz96RK4Step F dt` of arbitrary order `m : WithTop ℕ∞` on `ZMod n → ℝ`. -/
theorem contDiff_lorenz96RK4Step [NeZero n] (F dt : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (lorenz96RK4Step F dt : (ZMod n → ℝ) → ZMod n → ℝ) := by
  have hexp : (lorenz96RK4Step F dt : (ZMod n → ℝ) → ZMod n → ℝ) = fun x ↦
      x + dt • ((1 / 6 : ℝ) •
        (lorenz96Vec F x + (2 : ℝ) • lorenz96Vec F (x + (dt / 2) • lorenz96Vec F x) +
          (2 : ℝ) • lorenz96Vec F
            (x + (dt / 2) • lorenz96Vec F (x + (dt / 2) • lorenz96Vec F x)) +
          lorenz96Vec F (x + dt • lorenz96Vec F
            (x + (dt / 2) • lorenz96Vec F (x + (dt / 2) • lorenz96Vec F x))))) := by
    ext x i
    rw [lorenz96RK4Step_apply, rk4Step_apply, rk4Increment_apply,
      rk4Stage4_apply, rk4Stage3_apply, rk4Stage2_apply, rk4Stage1_apply]
  rw [hexp]
  have hv : ContDiff ℝ m (lorenz96Vec F : (ZMod n → ℝ) → ZMod n → ℝ) := contDiff_lorenz96Vec F
  have hk2 := hv.comp (contDiff_id.add (hv.const_smul (dt / 2)))
  have hk3 := hv.comp (contDiff_id.add (hk2.const_smul (dt / 2)))
  have hk4 := hv.comp (contDiff_id.add (hk3.const_smul dt))
  exact contDiff_id.add
    ((((hv.add (hk2.const_smul (2 : ℝ))).add (hk3.const_smul (2 : ℝ))).add hk4).const_smul
      (1 / 6 : ℝ) |>.const_smul dt)

/-- Global Fréchet differentiability of `lorenz96RK4Step F dt` on `ZMod n → ℝ`. -/
theorem differentiable_lorenz96RK4Step [NeZero n] (F dt : ℝ) :
    Differentiable ℝ (lorenz96RK4Step F dt : (ZMod n → ℝ) → ZMod n → ℝ) :=
  (contDiff_lorenz96RK4Step (m := (⊤ : ℕ∞)) F dt).differentiable (by simp)

private lemma eqOn_lorenz96Vec_of_stencilNhd (F : ℝ) {r : ℕ} {S : Set (ZMod n)}
    {u v : ZMod n → ℝ} (huv : Set.EqOn u v (lorenz96StencilNhd (r + 1) S)) :
    Set.EqOn (lorenz96Vec F u) (lorenz96Vec F v) (lorenz96StencilNhd r S) :=
  fun i hi ↦ lorenz96Vec_congr_stencil F fun _j hj ↦ huv ⟨i, hi, hj⟩

private lemma eqOn_add_smul_of_stencilNhd (c : ℝ) {r : ℕ} (hr : r ≤ 4) {S : Set (ZMod n)}
    {x y u v : ZMod n → ℝ} (hxy : Set.EqOn x y (lorenz96StencilNhd 4 S))
    (huv : Set.EqOn u v (lorenz96StencilNhd r S)) :
    Set.EqOn (x + c • u) (y + c • v) (lorenz96StencilNhd r S) :=
  fun j hj ↦ by simp only [Pi.add_apply, Pi.smul_apply, hxy (lorenz96StencilNhd_mono_nat hr S hj),
    huv hj]

/-- Exact four-step stencil domain of dependence of `lorenz96RK4Step`: if two states $x, y$ agree
on `lorenz96StencilNhd 4 S`, then `lorenz96RK4Step F dt x` and `lorenz96RK4Step F dt y` agree on
$S$. -/
theorem lorenz96RK4Step_congr_stencilNhd (F dt : ℝ) {x y : ZMod n → ℝ} {S : Set (ZMod n)}
    (hxy : Set.EqOn x y (lorenz96StencilNhd 4 S)) :
    Set.EqOn (lorenz96RK4Step F dt x) (lorenz96RK4Step F dt y) S := by
  have hk1 : Set.EqOn (rk4Stage1 (fun _ : ℝ ↦ lorenz96Vec F) 0 x)
      (rk4Stage1 (fun _ : ℝ ↦ lorenz96Vec F) 0 y) (lorenz96StencilNhd 3 S) :=
    eqOn_lorenz96Vec_of_stencilNhd F hxy
  have hk2 : Set.EqOn (rk4Stage2 (fun _ : ℝ ↦ lorenz96Vec F) dt 0 x)
      (rk4Stage2 (fun _ : ℝ ↦ lorenz96Vec F) dt 0 y) (lorenz96StencilNhd 2 S) :=
    eqOn_lorenz96Vec_of_stencilNhd F (eqOn_add_smul_of_stencilNhd (dt / 2) (by omega) hxy hk1)
  have hk3 : Set.EqOn (rk4Stage3 (fun _ : ℝ ↦ lorenz96Vec F) dt 0 x)
      (rk4Stage3 (fun _ : ℝ ↦ lorenz96Vec F) dt 0 y) (lorenz96StencilNhd 1 S) :=
    eqOn_lorenz96Vec_of_stencilNhd F (eqOn_add_smul_of_stencilNhd (dt / 2) (by omega) hxy hk2)
  have hk4 : Set.EqOn (rk4Stage4 (fun _ : ℝ ↦ lorenz96Vec F) dt 0 x)
      (rk4Stage4 (fun _ : ℝ ↦ lorenz96Vec F) dt 0 y) S :=
    eqOn_lorenz96Vec_of_stencilNhd F (eqOn_add_smul_of_stencilNhd dt (by omega) hxy hk3)
  intro i hi
  rw [lorenz96RK4Step_apply, lorenz96RK4Step_apply, rk4Step_apply, rk4Step_apply,
    rk4Increment_apply, rk4Increment_apply]
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [hxy (subset_lorenz96StencilNhd 4 S hi), hk1 (subset_lorenz96StencilNhd 3 S hi),
    hk2 (subset_lorenz96StencilNhd 2 S hi), hk3 (subset_lorenz96StencilNhd 1 S hi), hk4 hi]

/-- Multi-step RK4 domain of dependence for Lorenz-96: if initial profiles $x_0, y_0$ agree on
`lorenz96StencilNhd (4 * k) S`, then after $k$ RK4 steps `lorenz96RK4Traj F dt x0 k` and
`lorenz96RK4Traj F dt y0 k` agree on $S$. -/
theorem lorenz96RK4Traj_congr_stencilNhd (F dt : ℝ) (k : ℕ) {x0 y0 : ZMod n → ℝ}
    {S : Set (ZMod n)} (hxy : Set.EqOn x0 y0 (lorenz96StencilNhd (4 * k) S)) :
    Set.EqOn (lorenz96RK4Traj F dt x0 k) (lorenz96RK4Traj F dt y0 k) S := by
  induction k generalizing S with
  | zero => simpa using hxy
  | succ k ih =>
    rw [lorenz96RK4Traj_succ, lorenz96RK4Traj_succ]
    refine lorenz96RK4Step_congr_stencilNhd F dt (ih ?_)
    rwa [← lorenz96StencilNhd_add, ← Nat.mul_succ]

end RK4

/-! ### Classical $n = 40, F = 8, \Delta t = 1 / 40$ benchmark and stencil-cone sharpness -/

section Benchmark

/-- The classical $n = 40$, $F = 8$ Lorenz-96 single-site perturbed benchmark state
$x^\star : \mathbb{Z}/40\mathbb{Z} \to \mathbb{R}$ ($801 / 100$ at sector $0$, $8$ elsewhere). -/
noncomputable def lorenz96BenchmarkState (i : ZMod 40) : ℝ := if i = 0 then (801 / 100 : ℝ) else 8

lemma lorenz96BenchmarkState_def :
    lorenz96BenchmarkState = fun i : ZMod 40 ↦ if i = 0 then (801 / 100 : ℝ) else 8 := by rfl

@[simp, grind =] lemma lorenz96BenchmarkState_apply (i : ZMod 40) :
    lorenz96BenchmarkState i = if i = 0 then (801 / 100 : ℝ) else 8 := by rfl

/-- On the $40$-sector ring `ZMod 40`, every site has exact stencil cardinality $4$. -/
theorem card_lorenz96Stencil_forty (i : ZMod 40) : (lorenz96Stencil i).card = 4 :=
  card_lorenz96Stencil_eq_four (by decide) i

/-- The $n = 40, F = 8$ benchmark state is not a continuous-time equilibrium. -/
theorem lorenz96Vec_benchmarkState_ne_zero : lorenz96Vec 8 lorenz96BenchmarkState ≠ 0 := by
  intro h; have h0 := congr_fun h (0 : ZMod 40)
  simp only [lorenz96Vec_apply, lorenz96Advection_apply, zero_add, lorenz96BenchmarkState_apply,
    show (1 : ZMod 40) ≠ 0 by decide, show ((0 : ZMod 40) - 2) ≠ 0 by decide,
    show ((0 : ZMod 40) - 1) ≠ 0 by decide, ↓reduceIte, Pi.zero_apply] at h0
  norm_num at h0

private def cone1 : Finset (ZMod 40) := {34, 35, 36, 37}

private def cone2 : Finset (ZMod 40) := {32, 33, 34, 35, 36, 37, 38}

private def cone3 : Finset (ZMod 40) := {30, 31, 32, 33, 34, 35, 36, 37, 38, 39}

private lemma stencil_cone_inclusions :
    (∀ j ∈ ({30, 31, 32, 33, 34, 35, 36, 37, 38} : Finset (ZMod 40)),
      ∀ m ∈ lorenz96Stencil j, m ≠ (0 : ZMod 40)) ∧
    (∀ j ∈ ({32, 33, 34, 35, 36, 37} : Finset (ZMod 40)),
      ∀ m ∈ lorenz96Stencil j, m ∈ ({30, 31, 32, 33, 34, 35, 36, 37, 38} : Finset (ZMod 40))) ∧
    (∀ j ∈ ({34, 35, 36} : Finset (ZMod 40)),
      ∀ m ∈ lorenz96Stencil j, m ∈ ({32, 33, 34, 35, 36, 37} : Finset (ZMod 40))) ∧
    (0 : ZMod 40) ∉ ({30, 31, 32, 33, 34, 35, 36, 37, 38} : Finset (ZMod 40)) ∧
    (0 : ZMod 40) ∉ ({32, 33, 34, 35, 36, 37} : Finset (ZMod 40)) ∧
    (∀ m ∈ lorenz96Stencil (36 : ZMod 40), m ∈ cone1) ∧
    (∀ i ∈ cone1, ∀ m ∈ lorenz96Stencil i, m ∈ cone2) ∧
    (∀ i ∈ cone2, ∀ m ∈ lorenz96Stencil i, m ∈ cone3) ∧ (0 : ZMod 40) ∉ cone3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [cone1, cone2, cone3, lorenz96Stencil_def, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq]
    repeat' apply And.intro
    all_goals decide

private lemma lorenz96Vec_eight_of_upstream_eight {u : ZMod 40 → ℝ} {i : ZMod 40}
    (hm2 : u (i - 2) = 8) (hm1 : u (i - 1) = 8) (h0 : u i = 8) :
    lorenz96Vec 8 u i = 8 * (u (i + 1) - 8) := by
  rw [lorenz96Vec_apply, lorenz96Advection_apply, hm2, hm1, h0]; ring

private lemma add_smul_benchmark_eq_eight {c : ℝ} {v : ZMod 40 → ℝ} {m : ZMod 40}
    (hm0 : m ≠ 0) (hv : v m = 0) :
    (lorenz96BenchmarkState + c • v) m = 8 := by
  simp only [Pi.add_apply, Pi.smul_apply, hv, smul_zero, add_zero, lorenz96BenchmarkState_apply,
    hm0, ↓reduceIte]

private lemma lorenz96Vec_add_smul_benchmark {c : ℝ} {v : ZMod 40 → ℝ} {i : ZMod 40}
    (hm2 : i - 2 ≠ 0) (hm1 : i - 1 ≠ 0) (h0 : i ≠ 0) (hp1 : i + 1 ≠ 0)
    (hv2 : v (i - 2) = 0) (hv1 : v (i - 1) = 0) (hv0 : v i = 0) :
    lorenz96Vec 8 (lorenz96BenchmarkState + c • v) i = 8 * c * v (i + 1) := by
  rw [lorenz96Vec_eight_of_upstream_eight (add_smul_benchmark_eq_eight hm2 hv2)
    (add_smul_benchmark_eq_eight hm1 hv1) (add_smul_benchmark_eq_eight h0 hv0)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lorenz96BenchmarkState_apply, hp1,
    ↓reduceIte]; ring

/-- Exact fourth-order propagation formula at sector $36 \equiv -4 \pmod{40}$ for one RK4 step
from `lorenz96BenchmarkState`:
$\Psi_{8, \Delta t}(x^\star)_{36} = 8 + \frac{128}{75} (\Delta t)^4$. -/
theorem lorenz96RK4Step_benchmarkState_thirtySix (dt : ℝ) :
    lorenz96RK4Step 8 dt lorenz96BenchmarkState (36 : ZMod 40) = 8 + (128 / 75 : ℝ) * dt ^ 4 := by
  obtain ⟨hc1, hc2, hc3, h0_not9, h0_not6, -⟩ := stencil_cone_inclusions
  have hk1_zero : ∀ j ∈ ({30, 31, 32, 33, 34, 35, 36, 37, 38} : Finset (ZMod 40)),
      rk4Stage1 (fun _ : ℝ ↦ lorenz96Vec 8) 0 lorenz96BenchmarkState j = 0 := fun j hj ↦ by
    rw [rk4Stage1_apply, lorenz96Vec_congr_stencil 8 (y := fun _ ↦ 8)
      (fun m hm ↦ by simp only [lorenz96BenchmarkState_apply, hc1 j hj m hm, ↓reduceIte]),
      lorenz96Vec_const_self, Pi.zero_apply]
  have hk1_39 : rk4Stage1 (fun _ : ℝ ↦ lorenz96Vec 8) 0 lorenz96BenchmarkState 39 = 2 / 25 := by
    rw [rk4Stage1_apply, lorenz96Vec_eight_of_upstream_eight
      (by simp [show (39 : ZMod 40) - 2 ≠ 0 by decide])
      (by simp [show (39 : ZMod 40) - 1 ≠ 0 by decide])
      (by simp [show (39 : ZMod 40) ≠ 0 by decide]), show (39 : ZMod 40) + 1 = 0 by decide]
    norm_num [lorenz96BenchmarkState_apply]
  have hk2_zero : ∀ j ∈ ({32, 33, 34, 35, 36, 37} : Finset (ZMod 40)),
      rk4Stage2 (fun _ : ℝ ↦ lorenz96Vec 8) dt 0 lorenz96BenchmarkState j = 0 := fun j hj ↦ by
    rw [rk4Stage2_apply, lorenz96Vec_congr_stencil 8 (y := fun _ ↦ 8) (fun m hm ↦
      add_smul_benchmark_eq_eight (fun h ↦ h0_not9 (h ▸ hc2 j hj m hm))
        (hk1_zero m (hc2 j hj m hm))), lorenz96Vec_const_self, Pi.zero_apply]
  have hk2_38 :
      rk4Stage2 (fun _ : ℝ ↦ lorenz96Vec 8) dt 0 lorenz96BenchmarkState 38 = 8 / 25 * dt := by
    rw [rk4Stage2_apply, lorenz96Vec_add_smul_benchmark (by decide) (by decide) (by decide)
      (by decide) (hk1_zero (38 - 2) (by decide)) (hk1_zero (38 - 1) (by decide))
      (hk1_zero 38 (by decide)), show (38 : ZMod 40) + 1 = 39 by decide, hk1_39]; ring
  have hk3_zero : ∀ j ∈ ({34, 35, 36} : Finset (ZMod 40)),
      rk4Stage3 (fun _ : ℝ ↦ lorenz96Vec 8) dt 0 lorenz96BenchmarkState j = 0 := fun j hj ↦ by
    rw [rk4Stage3_apply, lorenz96Vec_congr_stencil 8 (y := fun _ ↦ 8) (fun m hm ↦
      add_smul_benchmark_eq_eight (fun h ↦ h0_not6 (h ▸ hc3 j hj m hm))
        (hk2_zero m (hc3 j hj m hm))), lorenz96Vec_const_self, Pi.zero_apply]
  have hk3_37 : rk4Stage3 (fun _ : ℝ ↦ lorenz96Vec 8) dt 0 lorenz96BenchmarkState 37 =
      32 / 25 * dt ^ 2 := by
    rw [rk4Stage3_apply, lorenz96Vec_add_smul_benchmark (by decide) (by decide) (by decide)
      (by decide) (hk2_zero (37 - 2) (by decide)) (hk2_zero (37 - 1) (by decide))
      (hk2_zero 37 (by decide)), show (37 : ZMod 40) + 1 = 38 by decide, hk2_38]; ring
  have hk4_36 : rk4Stage4 (fun _ : ℝ ↦ lorenz96Vec 8) dt 0 lorenz96BenchmarkState 36 =
      256 / 25 * dt ^ 3 := by
    rw [rk4Stage4_apply, lorenz96Vec_add_smul_benchmark (by decide) (by decide) (by decide)
      (by decide) (hk3_zero (36 - 2) (by decide)) (hk3_zero (36 - 1) (by decide))
      (hk3_zero 36 (by decide)), show (36 : ZMod 40) + 1 = 37 by decide, hk3_37]; ring
  rw [lorenz96RK4Step_apply, rk4Step_apply, rk4Increment_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lorenz96BenchmarkState_apply,
    show (36 : ZMod 40) ≠ 0 by decide, ↓reduceIte]
  rw [hk1_zero 36 (by decide), hk2_zero 36 (by decide), hk3_zero 36 (by decide), hk4_36]; ring

/-- At the operational time step `dt = 1 / 40`, `lorenz96BenchmarkState` is not a fixed point of
`lorenz96RK4Step 8 (1 / 40)`. -/
theorem lorenz96RK4Step_benchmarkState_ne_self :
    lorenz96RK4Step 8 (1 / 40) lorenz96BenchmarkState ≠ lorenz96BenchmarkState := by
  intro h
  have h36 := congr_fun h (36 : ZMod 40)
  rw [lorenz96RK4Step_benchmarkState_thirtySix,
    show lorenz96BenchmarkState 36 = 8 by simp [show (36 : ZMod 40) ≠ 0 by decide]] at h36
  linarith [show (0 : ℝ) < (128 / 75 : ℝ) * (1 / 40 : ℝ) ^ 4 by positivity]

private lemma zero_notMem_stencilNhd_three_thirtySix :
    (0 : ZMod 40) ∉ lorenz96StencilNhd 3 {(36 : ZMod 40)} := by
  obtain ⟨-, -, -, -, -, hs1, hs2, hs3, h0_not⟩ := stencil_cone_inclusions
  have hsub1 : lorenz96StencilNhd 1 {(36 : ZMod 40)} ⊆ (cone1 : Set (ZMod 40)) := by
    rintro m ⟨i, hi, hm⟩
    rw [lorenz96StencilNhd_zero, Set.mem_singleton_iff] at hi; subst hi; exact hs1 m hm
  have hsub2 : lorenz96StencilNhd 2 {(36 : ZMod 40)} ⊆ (cone2 : Set (ZMod 40)) := by
    rintro m ⟨i, hi, hm⟩; exact hs2 i (hsub1 hi) m hm
  have hsub3 : lorenz96StencilNhd 3 {(36 : ZMod 40)} ⊆ (cone3 : Set (ZMod 40)) := by
    rintro m ⟨i, hi, hm⟩; exact hs3 i (hsub2 hi) m hm
  exact fun h0 ↦ h0_not (hsub3 h0)

/-- Strict sharpness of the $4$-step stencil neighborhood in `lorenz96RK4Step_congr_stencilNhd`:
on `ZMod 40` with $F = 8$ and $\Delta t = 1 / 40$, there exist two profiles $x, y$ and a sector
$i$ that agree on the entire $3$-step stencil neighborhood `lorenz96StencilNhd 3 {i}`, yet
`lorenz96RK4Step 8 (1 / 40) x i ≠ lorenz96RK4Step 8 (1 / 40) y i`. -/
theorem exists_eq_on_stencilNhd_three_and_rk4Step_ne :
    ∃ (x y : ZMod 40 → ℝ) (i : ZMod 40),
      Set.EqOn x y (lorenz96StencilNhd 3 {i}) ∧
        lorenz96RK4Step 8 (1 / 40) x i ≠ lorenz96RK4Step 8 (1 / 40) y i := by
  refine ⟨fun _ ↦ 8, lorenz96BenchmarkState, 36, fun j hj ↦ ?_, ?_⟩
  · simp [show j ≠ 0 from fun h ↦ zero_notMem_stencilNhd_three_thirtySix (h ▸ hj)]
  · rw [lorenz96RK4Step_const_self, lorenz96RK4Step_benchmarkState_thirtySix]
    linarith [show (0 : ℝ) < (128 / 75 : ℝ) * (1 / 40 : ℝ) ^ 4 by positivity]

end Benchmark

end JacobianAndStencil

end PaperLib.Dynamics
