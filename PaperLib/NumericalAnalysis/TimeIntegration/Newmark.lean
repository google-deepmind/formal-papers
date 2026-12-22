module

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralizedAlpha

/-!
# Newmark-$\beta$ Consistency, Discrete Energy Stability, Adjoint Stepping, and Realizations

This module develops polynomial local truncation consistency, unconditional discrete mechanical
energy stability, backward-in-time adjoint stepping and discrete time-reversal duality, and
concrete coupled two-degree-of-freedom oscillator realizations for Newmark-$\beta$ and
Chung–Hulbert generalized-$\alpha$ time integration:
1. **Second-Order Consistency and Unconditional Discrete Energy Stability**:
   cubic test trajectories (`cubicTrajectory`, `cubicVelocity`, `cubicAcceleration`), exact cubic
   local truncation error formulas and quadratic exactness for general Newmark updates, cubic
   velocity exactness and displacement truncation error for constant-average-acceleration Newmark,
   the trapezoidal kinematic identities, discrete mechanical energy (`discreteMechanicalEnergy`),
   and exact one-step energy balance, undamped conservation, and unconditional energy dissipation.
2. **Backward-in-Time Adjoint Newmark Stepping and Time-Reversal Duality**:
   discrete time-reversed trajectories (`timeRevDispl`, `timeRevVel`, `timeRevAccel`), the backward
   scheme (`GeneralizedAlphaScheme.backward`) and backward predictors, correctors, and updates,
   forward and backward step relations (`GeneralizedAlphaScheme.IsForwardNewmarkStep`,
   `GeneralizedAlphaScheme.IsBackwardNewmarkStep`), velocity-sign duality, single-step and $N$-step
   time-reversal equivalences, and adjoint/backward-damped effective linear systems
   (`GeneralizedAlphaScheme.adjointEffectiveMatrix`,
   `GeneralizedAlphaScheme.backwardEffectiveMatrix`).
3. **Concrete Coupled Oscillator Realizations and Examples**:
   explicit examples of satisfied and unsatisfied forward and backward Newmark steps on nontrivial
   vector spaces, and the coupled two-degree-of-freedom oscillator matrices (`coupledMassMatrix`,
   `coupledDampingMatrix`, `coupledStiffnessMatrix`) with symmetry, positive
   definiteness/semidefiniteness, and positive-definite Chung–Hulbert effective operators.

## Main declarations

- `cubicTrajectory`, `cubicVelocity`, `cubicAcceleration`, `discreteMechanicalEnergy`,
  `matrixBilinForm`, `bilinearMechanicalEnergy`, `GeneralizedAlphaScheme.bilinearModifiedEnergy`
- `GeneralizedAlphaScheme.displUpdate_sub_cubicTrajectory`,
  `GeneralizedAlphaScheme.velUpdate_sub_cubicVelocity`,
  `velUpdate_averageAccelerationScheme_cubic_exact`,
  `displUpdate_averageAccelerationScheme_sub_cubicTrajectory`,
  `velUpdate_averageAccelerationScheme_sub`, `displUpdate_averageAccelerationScheme_sub`
- `discreteMechanicalEnergy_averageAccelerationScheme_sub`,
  `discreteMechanicalEnergy_averageAccelerationScheme_eq_of_damping_zero`,
  `discreteMechanicalEnergy_averageAccelerationScheme_le`,
  `discreteMechanicalEnergy_eq_bilinearMechanicalEnergy`,
  `GeneralizedAlphaScheme.bilinearMechanicalEnergy_sub`,
  `GeneralizedAlphaScheme.bilinearModifiedEnergy_sub`,
  `bilinearMechanicalEnergy_averageAccelerationScheme_eq`,
  `GeneralizedAlphaScheme.bilinearModifiedEnergy_le`
- `timeRevDispl`, `timeRevVel`, `timeRevAccel`, `GeneralizedAlphaScheme.backward`,
  `GeneralizedAlphaScheme.backwardDisplPred`, `GeneralizedAlphaScheme.backwardVelPred`,
  `GeneralizedAlphaScheme.backwardDisplCorr`, `GeneralizedAlphaScheme.backwardVelCorr`,
  `GeneralizedAlphaScheme.backwardDisplUpdate`, `GeneralizedAlphaScheme.backwardVelUpdate`
- `GeneralizedAlphaScheme.IsForwardNewmarkStep`, `GeneralizedAlphaScheme.IsBackwardNewmarkStep`,
  `GeneralizedAlphaScheme.isBackwardNewmarkStep_iff_neg`,
  `GeneralizedAlphaScheme.isForwardNewmarkStep_timeRev_iff`,
  `GeneralizedAlphaScheme.adjointEffectiveMatrix`, `GeneralizedAlphaScheme.backwardEffectiveMatrix`
- `GeneralizedAlphaScheme.exists_isForwardNewmarkStep`,
  `GeneralizedAlphaScheme.exists_not_isForwardNewmarkStep`,
  `GeneralizedAlphaScheme.exists_isBackwardNewmarkStep`,
  `GeneralizedAlphaScheme.exists_not_isBackwardNewmarkStep`
- `coupledMassMatrix`, `coupledDampingMatrix`, `coupledStiffnessMatrix`,
  `posDef_effectiveMassMatrix_coupled`, `posDef_accelEffectiveMatrix_coupled`

## References

* Luciano Lopez, Sabrina Francesca Pellegrino, *A space-time discretization of a nonlinear
  peridynamic model on a 2D lamina*, arXiv:2102.06485 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

section ConsistencyAndEnergyStability

/-- Cubic test trajectory $x(t) = x_0 + t v_0 + \frac{t^2}{2} a_0 + \frac{t^3}{6} j_0$ in an
$R$-vector space $E$. -/
@[expose]
def cubicTrajectory {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (x₀ v₀ a₀ j₀ : E) (t : R) : E := x₀ + t • v₀ + (t ^ 2 / 2) • a₀ + (t ^ 3 / 6) • j₀

/-- Function-level unfolding of `cubicTrajectory`. -/
lemma cubicTrajectory_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (x₀ v₀ a₀ j₀ : E) :
    cubicTrajectory (R := R) x₀ v₀ a₀ j₀ = fun t ↦
      x₀ + t • v₀ + (t ^ 2 / 2) • a₀ + (t ^ 3 / 6) • j₀ := rfl

/-- Pointwise evaluation of `cubicTrajectory`. -/
@[grind =] lemma cubicTrajectory_apply {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (x₀ v₀ a₀ j₀ : E) (t : R) : cubicTrajectory x₀ v₀ a₀ j₀ t =
      x₀ + t • v₀ + (t ^ 2 / 2) • a₀ + (t ^ 3 / 6) • j₀ := rfl

/-- At $t = 0$, the cubic test trajectory evaluates to the initial displacement $x_0$. -/
@[simp, grind =] lemma cubicTrajectory_zero {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (x₀ v₀ a₀ j₀ : E) : cubicTrajectory x₀ v₀ a₀ j₀ (0 : R) = x₀ := by simp [cubicTrajectory_apply]

/-- Velocity $\dot{x}(t) = v_0 + t a_0 + \frac{t^2}{2} j_0$ of the cubic test trajectory. -/
@[expose]
def cubicVelocity {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (v₀ a₀ j₀ : E) (t : R) : E := v₀ + t • a₀ + (t ^ 2 / 2) • j₀

/-- Function-level unfolding of `cubicVelocity`. -/
lemma cubicVelocity_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (v₀ a₀ j₀ : E) :
    cubicVelocity (R := R) v₀ a₀ j₀ = fun t ↦ v₀ + t • a₀ + (t ^ 2 / 2) • j₀ := rfl

/-- Pointwise evaluation of `cubicVelocity`. -/
@[grind =] lemma cubicVelocity_apply {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (v₀ a₀ j₀ : E) (t : R) : cubicVelocity v₀ a₀ j₀ t = v₀ + t • a₀ + (t ^ 2 / 2) • j₀ := rfl

/-- At $t = 0$, the velocity of the cubic test trajectory evaluates to $v_0$. -/
@[simp, grind =] lemma cubicVelocity_zero {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (v₀ a₀ j₀ : E) : cubicVelocity v₀ a₀ j₀ (0 : R) = v₀ := by simp [cubicVelocity_apply]

/-- Acceleration $\ddot{x}(t) = a_0 + t j_0$ of the cubic test trajectory. -/
@[expose]
def cubicAcceleration {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (a₀ j₀ : E) (t : R) : E := a₀ + t • j₀

/-- Function-level unfolding of `cubicAcceleration`. -/
lemma cubicAcceleration_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] (a₀ j₀ : E) :
    cubicAcceleration (R := R) a₀ j₀ = fun t ↦ a₀ + t • j₀ := rfl

/-- Pointwise evaluation of `cubicAcceleration`. -/
@[grind =] lemma cubicAcceleration_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (a₀ j₀ : E) (t : R) : cubicAcceleration a₀ j₀ t = a₀ + t • j₀ := rfl

/-- At $t = 0$, the acceleration of the cubic test trajectory evaluates to $a_0$. -/
@[simp, grind =] lemma cubicAcceleration_zero {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (a₀ j₀ : E) : cubicAcceleration a₀ j₀ (0 : R) = a₀ := by simp [cubicAcceleration_apply]

/-- Cubic local truncation error for the Newmark displacement update:
$U_{\mathrm{Newmark}}(x(0), \dot{x}(0), \ddot{x}(0), \ddot{x}(\Delta t)) - x(\Delta t) =
(\beta - \frac{1}{6})\Delta t^3 j_0$. -/
theorem GeneralizedAlphaScheme.displUpdate_sub_cubicTrajectory {R E : Type*} [Field R]
    [NeZero (2 : R)] [NeZero (3 : R)] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (x₀ v₀ a₀ j₀ : E) :
    p.displUpdate (cubicTrajectory x₀ v₀ a₀ j₀ (0 : R)) (cubicVelocity v₀ a₀ j₀ (0 : R))
      (cubicAcceleration a₀ j₀ (0 : R)) (cubicAcceleration a₀ j₀ p.dt) -
      cubicTrajectory x₀ v₀ a₀ j₀ p.dt =
      ((p.beta - 1 / 6) * p.dt ^ 3) • j₀ := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h3 : (3 : R) ≠ 0 := NeZero.ne 3
  have h6 : (6 : R) ≠ 0 := by
    have h23 : (2 : R) * 3 = 6 := by norm_num
    rw [← h23]; exact mul_ne_zero h2 h3
  rw [cubicTrajectory_zero, cubicVelocity_zero, cubicAcceleration_zero,
    GeneralizedAlphaScheme.displUpdate_apply, cubicAcceleration_apply, cubicTrajectory_apply]
  have ha : (p.dt ^ 2 / 2 * (1 - 2 * p.beta)) • a₀ + (p.dt ^ 2 / 2 * (2 * p.beta)) • a₀ =
      (p.dt ^ 2 / 2) • a₀ := by rw [← add_smul]; congr 1; ring
  have hj : (p.dt ^ 2 / 2 * (2 * p.beta * p.dt)) • j₀ - (p.dt ^ 3 / 6) • j₀ =
      ((p.beta - 1 / 6) * p.dt ^ 3) • j₀ := by rw [← sub_smul]; congr 1; field_simp [h2, h6]
  calc
    x₀ + p.dt • v₀ + (p.dt ^ 2 / 2) • ((1 - 2 * p.beta) • a₀ + (2 * p.beta) • (a₀ + p.dt • j₀)) -
        (x₀ + p.dt • v₀ + (p.dt ^ 2 / 2) • a₀ + (p.dt ^ 3 / 6) • j₀) =
        ((p.dt ^ 2 / 2 * (1 - 2 * p.beta)) • a₀ + (p.dt ^ 2 / 2 * (2 * p.beta)) • a₀ -
          (p.dt ^ 2 / 2) • a₀) +
        ((p.dt ^ 2 / 2 * (2 * p.beta * p.dt)) • j₀ - (p.dt ^ 3 / 6) • j₀) := by
      simp only [smul_add, smul_smul]; abel
    _ = ((p.beta - 1 / 6) * p.dt ^ 3) • j₀ := by rw [ha, sub_self, zero_add, hj]

/-- Cubic local truncation error for the Newmark velocity update:
$V_{\mathrm{Newmark}}(\dot{x}(0), \ddot{x}(0), \ddot{x}(\Delta t)) - \dot{x}(\Delta t) =
(\gamma - \frac{1}{2})\Delta t^2 j_0$. -/
theorem GeneralizedAlphaScheme.velUpdate_sub_cubicVelocity {R E : Type*} [Field R]
    [NeZero (2 : R)] [AddCommGroup E] [Module R E] (p : GeneralizedAlphaScheme R) (v₀ a₀ j₀ : E) :
    p.velUpdate (cubicVelocity v₀ a₀ j₀ (0 : R)) (cubicAcceleration a₀ j₀ (0 : R))
      (cubicAcceleration a₀ j₀ p.dt) - cubicVelocity v₀ a₀ j₀ p.dt =
      ((p.gamma - 1 / 2) * p.dt ^ 2) • j₀ := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  rw [cubicVelocity_zero, cubicAcceleration_zero, GeneralizedAlphaScheme.velUpdate_apply,
    cubicAcceleration_apply, cubicVelocity_apply]
  have ha : (p.dt * (1 - p.gamma)) • a₀ + (p.dt * p.gamma) • a₀ = p.dt • a₀ := by
    rw [← add_smul]; congr 1; ring
  have hj : (p.dt * (p.gamma * p.dt)) • j₀ - (p.dt ^ 2 / 2) • j₀ =
      ((p.gamma - 1 / 2) * p.dt ^ 2) • j₀ := by rw [← sub_smul]; congr 1; field_simp [h2]
  calc
    v₀ + p.dt • ((1 - p.gamma) • a₀ + p.gamma • (a₀ + p.dt • j₀)) -
        (v₀ + p.dt • a₀ + (p.dt ^ 2 / 2) • j₀) =
        ((p.dt * (1 - p.gamma)) • a₀ + (p.dt * p.gamma) • a₀ - p.dt • a₀) +
        ((p.dt * (p.gamma * p.dt)) • j₀ - (p.dt ^ 2 / 2) • j₀) := by
      simp only [smul_add, smul_smul]; abel
    _ = ((p.gamma - 1 / 2) * p.dt ^ 2) • j₀ := by rw [ha, sub_self, zero_add, hj]

/-- Exactness of the Newmark displacement update on quadratic trajectories ($j_0 = 0$) for all
parameters $(\beta, \gamma)$. -/
theorem GeneralizedAlphaScheme.displUpdate_quadratic_exact {R E : Type*} [Field R]
    [NeZero (2 : R)] [NeZero (3 : R)] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (x₀ v₀ a₀ : E) :
    p.displUpdate (cubicTrajectory x₀ v₀ a₀ 0 (0 : R)) (cubicVelocity v₀ a₀ 0 (0 : R))
      (cubicAcceleration a₀ 0 (0 : R)) (cubicAcceleration a₀ 0 p.dt) =
      cubicTrajectory x₀ v₀ a₀ 0 p.dt := by
  rw [← sub_eq_zero, p.displUpdate_sub_cubicTrajectory, smul_zero]

/-- Exactness of the Newmark velocity update on quadratic trajectories ($j_0 = 0$) for all
parameters $(\beta, \gamma)$. -/
theorem GeneralizedAlphaScheme.velUpdate_quadratic_exact {R E : Type*} [Field R]
    [NeZero (2 : R)] [AddCommGroup E] [Module R E] (p : GeneralizedAlphaScheme R) (v₀ a₀ : E) :
    p.velUpdate (cubicVelocity v₀ a₀ 0 (0 : R)) (cubicAcceleration a₀ 0 (0 : R))
      (cubicAcceleration a₀ 0 p.dt) = cubicVelocity v₀ a₀ 0 p.dt := by
  rw [← sub_eq_zero, p.velUpdate_sub_cubicVelocity, smul_zero]

/-- Exactness of the constant-average-acceleration Newmark velocity update on all cubic
trajectories. -/
theorem velUpdate_averageAccelerationScheme_cubic_exact {R E : Type*} [Field R]
    [NeZero (2 : R)] [AddCommGroup E] [Module R E] (dt : R) (v₀ a₀ j₀ : E) :
    (averageAccelerationScheme dt).velUpdate (cubicVelocity v₀ a₀ j₀ (0 : R))
      (cubicAcceleration a₀ j₀ (0 : R)) (cubicAcceleration a₀ j₀ dt) =
      cubicVelocity v₀ a₀ j₀ dt := by
  rw [← sub_eq_zero]
  change (averageAccelerationScheme dt).velUpdate (cubicVelocity v₀ a₀ j₀ (0 : R))
      (cubicAcceleration a₀ j₀ (0 : R))
      (cubicAcceleration a₀ j₀ (averageAccelerationScheme dt).dt) -
      cubicVelocity v₀ a₀ j₀ (averageAccelerationScheme dt).dt = 0
  rw [(averageAccelerationScheme dt).velUpdate_sub_cubicVelocity]
  simp [averageAccelerationScheme_gamma]

/-- Displacement local truncation error $\frac{\Delta t^3}{12} j_0$ of
constant-average-acceleration Newmark on cubic trajectories. -/
theorem displUpdate_averageAccelerationScheme_sub_cubicTrajectory {R E : Type*} [Field R]
    [NeZero (2 : R)] [NeZero (3 : R)] [AddCommGroup E] [Module R E] (dt : R) (x₀ v₀ a₀ j₀ : E) :
    (averageAccelerationScheme dt).displUpdate (cubicTrajectory x₀ v₀ a₀ j₀ (0 : R))
      (cubicVelocity v₀ a₀ j₀ (0 : R)) (cubicAcceleration a₀ j₀ (0 : R))
      (cubicAcceleration a₀ j₀ dt) - cubicTrajectory x₀ v₀ a₀ j₀ dt =
      (dt ^ 3 / 12) • j₀ := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h3 : (3 : R) ≠ 0 := NeZero.ne 3
  have h4 : (4 : R) ≠ 0 := by
    have h22 : (2 : R) * 2 = 4 := by norm_num
    rw [← h22]; exact mul_ne_zero h2 h2
  have h6 : (6 : R) ≠ 0 := by
    have h23 : (2 : R) * 3 = 6 := by norm_num
    rw [← h23]; exact mul_ne_zero h2 h3
  have h12 : (12 : R) ≠ 0 := by
    have h26 : (2 : R) * 6 = 12 := by norm_num
    rw [← h26]; exact mul_ne_zero h2 h6
  have hsub := (averageAccelerationScheme dt).displUpdate_sub_cubicTrajectory x₀ v₀ a₀ j₀
  rw [averageAccelerationScheme_dt, averageAccelerationScheme_beta] at hsub
  rw [hsub]
  congr 1
  field_simp [h4, h6, h12]
  ring

/-- Trapezoidal velocity increment identity for constant-average-acceleration Newmark
($\gamma = 1/2$): $V_{n+1} - V_n = \frac{\Delta t}{2}(A_n + A_{n+1})$. -/
theorem velUpdate_averageAccelerationScheme_sub {R E : Type*} [Field R] [NeZero (2 : R)]
    [AddCommGroup E] [Module R E] (dt : R) (v_n a_n a_n1 : E) :
    (averageAccelerationScheme dt).velUpdate v_n a_n a_n1 - v_n =
      (dt / 2) • (a_n + a_n1) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h1 : (1 : R) - (averageAccelerationScheme dt).gamma = 1 / 2 := by
    rw [averageAccelerationScheme_gamma]; field_simp [h2]; ring
  rw [GeneralizedAlphaScheme.velUpdate_apply, add_sub_cancel_left, h1,
    averageAccelerationScheme_gamma, averageAccelerationScheme_dt, ← smul_add, smul_smul,
    mul_one_div]

/-- Trapezoidal displacement-velocity relation for constant-average-acceleration Newmark
($\beta = 1/4, \gamma = 1/2$): $U_{n+1} - U_n = \frac{\Delta t}{2}(V_n + V_{n+1})$. -/
theorem displUpdate_averageAccelerationScheme_sub {R E : Type*} [Field R] [NeZero (2 : R)]
    [AddCommGroup E] [Module R E] (dt : R) (u_n v_n a_n a_n1 : E) :
    (averageAccelerationScheme dt).displUpdate u_n v_n a_n a_n1 - u_n =
      (dt / 2) • (v_n + (averageAccelerationScheme dt).velUpdate v_n a_n a_n1) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h4 : (4 : R) ≠ 0 := by
    have h22 : (2 : R) * 2 = 4 := by norm_num
    rw [← h22]; exact mul_ne_zero h2 h2
  have hc1 : (1 : R) - 2 * (averageAccelerationScheme dt).beta = 1 / 2 := by
    rw [averageAccelerationScheme_beta]; field_simp [h2, h4]; ring
  have hc2 : (2 : R) * (averageAccelerationScheme dt).beta = 1 / 2 := by
    rw [averageAccelerationScheme_beta]; field_simp [h2, h4]; ring
  have hc3 : (1 : R) - (averageAccelerationScheme dt).gamma = 1 / 2 := by
    rw [averageAccelerationScheme_gamma]; field_simp [h2]; ring
  have hc4 : dt ^ 2 / 2 * (1 / 2) = dt / 2 * (dt * (1 / 2)) := by field_simp [h2]
  have hdt : dt / 2 + dt / 2 = dt := by field_simp [h2]; ring
  rw [GeneralizedAlphaScheme.displUpdate_apply, GeneralizedAlphaScheme.velUpdate_apply,
    hc1, hc2, hc3, averageAccelerationScheme_gamma, averageAccelerationScheme_dt]
  simp only [smul_add, smul_smul, hc4]
  rw [← add_assoc ((dt / 2) • v_n), ← add_smul, hdt]
  abel

/-- Discrete mechanical energy
$E_{\mathbf{M}, \mathbf{K}}(U, V) = \frac{1}{2}\,V \cdot (\mathbf{M} V) +
\frac{1}{2}\,U \cdot (\mathbf{K} U)$ of a second-order system with mass matrix $\mathbf{M}$ and
stiffness matrix $\mathbf{K}$. -/
@[expose]
def discreteMechanicalEnergy {ι R : Type*} [Fintype ι] [Field R] (M K : Matrix ι ι R)
    (u v : ι → R) : R :=
  (1 / 2) * (v ⬝ᵥ (M *ᵥ v)) + (1 / 2) * (u ⬝ᵥ (K *ᵥ u))

/-- Function-level unfolding of `discreteMechanicalEnergy`. -/
lemma discreteMechanicalEnergy_def {ι R : Type*} [Fintype ι] [Field R] (M K : Matrix ι ι R) :
    discreteMechanicalEnergy M K = fun u v ↦
      (1 / 2) * (v ⬝ᵥ (M *ᵥ v)) + (1 / 2) * (u ⬝ᵥ (K *ᵥ u)) := rfl

/-- Pointwise evaluation of `discreteMechanicalEnergy`. -/
@[simp, grind =] lemma discreteMechanicalEnergy_apply {ι R : Type*} [Fintype ι] [Field R]
    (M K : Matrix ι ι R) (u v : ι → R) :
    discreteMechanicalEnergy M K u v =
      (1 / 2) * (v ⬝ᵥ (M *ᵥ v)) + (1 / 2) * (u ⬝ᵥ (K *ᵥ u)) := rfl

/-- Nonnegativity of `discreteMechanicalEnergy` over $\mathbb{R}$ when $\mathbf{M}$ and $\mathbf{K}$
are positive semidefinite. -/
theorem discreteMechanicalEnergy_nonneg {ι : Type*} [Fintype ι] {M K : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) (u v : ι → ℝ) :
    0 ≤ discreteMechanicalEnergy M K u v := by
  rw [discreteMechanicalEnergy_apply]
  have h1 : 0 ≤ v ⬝ᵥ (M *ᵥ v) := hM.dotProduct_mulVec_nonneg v
  have h2 : 0 ≤ u ⬝ᵥ (K *ᵥ u) := hK.dotProduct_mulVec_nonneg u
  linarith

/-- Symmetric quadratic-form polarization identity: for a symmetric matrix $A^\top = A$,
$\frac{1}{2} x_1 \cdot (A x_1) - \frac{1}{2} x_0 \cdot (A x_0) =
\frac{1}{2}(x_1 + x_0) \cdot A(x_1 - x_0)$. -/
theorem half_dotProduct_mulVec_sub_of_isSymm {ι R : Type*} [Fintype ι] [Field R]
    {A : Matrix ι ι R} (hA : A.IsSymm) (x₀ x₁ : ι → R) :
    (1 / 2) * (x₁ ⬝ᵥ (A *ᵥ x₁)) - (1 / 2) * (x₀ ⬝ᵥ (A *ᵥ x₀)) =
      (1 / 2) * ((x₁ + x₀) ⬝ᵥ (A *ᵥ (x₁ - x₀))) := by
  simp only [Matrix.mulVec_sub, add_dotProduct, dotProduct_sub, hA.dotProduct_mulVec_comm (x := x₀)]
  ring

/-- **Exact discrete mechanical energy dissipation identity for average-acceleration Newmark**:
for symmetric $\mathbf{M}, \mathbf{K}$ and any damping matrix $\mathbf{C}$, along an
average-acceleration Newmark step satisfying $\mathbf{M} A_k + \mathbf{C} V_k + \mathbf{K} U_k = 0$
for $k \in \{n, n+1\}$, $E_{\mathbf{M}, \mathbf{K}}(U_{n+1}, V_{n+1}) -
E_{\mathbf{M}, \mathbf{K}}(U_n, V_n) = -\frac{\Delta t}{4}(V_{n+1} + V_n) \cdot
\mathbf{C}(V_{n+1} + V_n)$. -/
theorem discreteMechanicalEnergy_averageAccelerationScheme_sub {ι R : Type*} [Fintype ι] [Field R]
    [NeZero (2 : R)] {M C K : Matrix ι ι R} (hM : M.IsSymm) (hK : K.IsSymm) (dt : R)
    {u_n v_n a_n u_n1 v_n1 a_n1 : ι → R}
    (hu : u_n1 = (averageAccelerationScheme dt).displUpdate u_n v_n a_n a_n1)
    (hv : v_n1 = (averageAccelerationScheme dt).velUpdate v_n a_n a_n1)
    (hbal_n : M *ᵥ a_n + C *ᵥ v_n + K *ᵥ u_n = 0)
    (hbal_n1 : M *ᵥ a_n1 + C *ᵥ v_n1 + K *ᵥ u_n1 = 0) :
    discreteMechanicalEnergy M K u_n1 v_n1 - discreteMechanicalEnergy M K u_n v_n =
      -(dt / 4) * ((v_n1 + v_n) ⬝ᵥ (C *ᵥ (v_n1 + v_n))) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h4 : (4 : R) ≠ 0 := by
    have h22 : (2 : R) * 2 = 4 := by norm_num
    rw [← h22]; exact mul_ne_zero h2 h2
  have hdiff : discreteMechanicalEnergy M K u_n1 v_n1 - discreteMechanicalEnergy M K u_n v_n =
      ((1 / 2) * (v_n1 ⬝ᵥ (M *ᵥ v_n1)) - (1 / 2) * (v_n ⬝ᵥ (M *ᵥ v_n))) +
        ((1 / 2) * (u_n1 ⬝ᵥ (K *ᵥ u_n1)) - (1 / 2) * (u_n ⬝ᵥ (K *ᵥ u_n))) := by
    simp only [discreteMechanicalEnergy_apply]; ring
  have hv_sub : v_n1 - v_n = (dt / 2) • (a_n + a_n1) := by
    rw [hv, velUpdate_averageAccelerationScheme_sub]
  have hu_sub : u_n1 - u_n = (dt / 2) • (v_n + v_n1) := by
    rw [hu, hv, displUpdate_averageAccelerationScheme_sub]
  have hK_symm : (u_n1 + u_n) ⬝ᵥ (K *ᵥ (v_n + v_n1)) =
      (v_n1 + v_n) ⬝ᵥ (K *ᵥ (u_n1 + u_n)) := by
    rw [add_comm v_n v_n1, hK.dotProduct_mulVec_comm]
  have hsum_bal : M *ᵥ (a_n + a_n1) + K *ᵥ (u_n1 + u_n) = -(C *ᵥ (v_n1 + v_n)) := by
    have hsum := congr_arg₂ (· + ·) hbal_n1 hbal_n
    simp only [add_zero, Matrix.mulVec_add] at hsum ⊢; rw [eq_neg_iff_add_eq_zero]
    calc
      M *ᵥ a_n + M *ᵥ a_n1 + (K *ᵥ u_n1 + K *ᵥ u_n) + (C *ᵥ v_n1 + C *ᵥ v_n) =
          (M *ᵥ a_n1 + C *ᵥ v_n1 + K *ᵥ u_n1) + (M *ᵥ a_n + C *ᵥ v_n + K *ᵥ u_n) := by abel
      _ = 0 := hsum
  rw [hdiff, half_dotProduct_mulVec_sub_of_isSymm hM, half_dotProduct_mulVec_sub_of_isSymm hK,
    hv_sub, hu_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, hK_symm]
  have hcomb : (1 / 2) * (dt / 2 * ((v_n1 + v_n) ⬝ᵥ (M *ᵥ (a_n + a_n1)))) +
      (1 / 2) * (dt / 2 * ((v_n1 + v_n) ⬝ᵥ (K *ᵥ (u_n1 + u_n)))) =
      (dt / 4) * ((v_n1 + v_n) ⬝ᵥ (M *ᵥ (a_n + a_n1) + K *ᵥ (u_n1 + u_n))) := by
    rw [dotProduct_add]; field_simp [h2, h4]; ring
  rw [hcomb, hsum_bal, dotProduct_neg]
  ring

/-- **Unconditional discrete energy conservation of undamped average-acceleration Newmark**: when
$\mathbf{C} = 0$ and $\mathbf{M}, \mathbf{K}$ are symmetric, the discrete mechanical energy is
conserved for every step size $\Delta t$. -/
theorem discreteMechanicalEnergy_averageAccelerationScheme_eq_of_damping_zero {ι R : Type*}
    [Fintype ι] [Field R] [NeZero (2 : R)] {M K : Matrix ι ι R} (hM : M.IsSymm) (hK : K.IsSymm)
    (dt : R) {u_n v_n a_n u_n1 v_n1 a_n1 : ι → R}
    (hu : u_n1 = (averageAccelerationScheme dt).displUpdate u_n v_n a_n a_n1)
    (hv : v_n1 = (averageAccelerationScheme dt).velUpdate v_n a_n a_n1)
    (hbal_n : M *ᵥ a_n + K *ᵥ u_n = 0) (hbal_n1 : M *ᵥ a_n1 + K *ᵥ u_n1 = 0) :
    discreteMechanicalEnergy M K u_n1 v_n1 = discreteMechanicalEnergy M K u_n v_n := by
  have hsub := discreteMechanicalEnergy_averageAccelerationScheme_sub (C := 0) hM hK dt hu hv
    (by simp [hbal_n]) (by simp [hbal_n1])
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- **Unconditional discrete energy stability of damped average-acceleration Newmark**: when
$\mathbf{M}, \mathbf{K}$ are symmetric, $\mathbf{C}$ is positive semidefinite, and
$\Delta t \ge 0$ over $\mathbb{R}$, the discrete mechanical energy is non-increasing across every
time step. -/
theorem discreteMechanicalEnergy_averageAccelerationScheme_le {ι : Type*} [Fintype ι]
    {M C K : Matrix ι ι ℝ} (hM : M.IsSymm) (hC : C.PosSemidef) (hK : K.IsSymm) {dt : ℝ}
    (hdt : 0 ≤ dt) {u_n v_n a_n u_n1 v_n1 a_n1 : ι → ℝ}
    (hu : u_n1 = (averageAccelerationScheme dt).displUpdate u_n v_n a_n a_n1)
    (hv : v_n1 = (averageAccelerationScheme dt).velUpdate v_n a_n a_n1)
    (hbal_n : M *ᵥ a_n + C *ᵥ v_n + K *ᵥ u_n = 0)
    (hbal_n1 : M *ᵥ a_n1 + C *ᵥ v_n1 + K *ᵥ u_n1 = 0) :
    discreteMechanicalEnergy M K u_n1 v_n1 ≤ discreteMechanicalEnergy M K u_n v_n := by
  have hsub := discreteMechanicalEnergy_averageAccelerationScheme_sub hM hK dt hu hv hbal_n hbal_n1
  have hdiss : 0 ≤ (v_n1 + v_n) ⬝ᵥ (C *ᵥ (v_n1 + v_n)) :=
    hC.dotProduct_mulVec_nonneg (v_n1 + v_n)
  have hprod : 0 ≤ (dt / 4) * ((v_n1 + v_n) ⬝ᵥ (C *ᵥ (v_n1 + v_n))) :=
    mul_nonneg (div_nonneg hdt (by norm_num)) hdiss
  linarith

/-- Bilinear form $(u, w) \mapsto u \cdot (A w)$ induced by a matrix $A \in R^{\iota \times \iota}$
over a commutative ring $R$. -/
@[expose]
def matrixBilinForm {ι R : Type*} [Fintype ι] [CommRing R] (A : Matrix ι ι R) :
    (ι → R) →ₗ[R] (ι → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u w ↦ u ⬝ᵥ (A *ᵥ w))
    (fun _ _ _ ↦ add_dotProduct _ _ _)
    (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add])
    (fun _ _ _ ↦ by simp [Matrix.mulVec_smul, dotProduct_smul])

/-- Function-level unfolding of `matrixBilinForm`. -/
lemma matrixBilinForm_def {ι R : Type*} [Fintype ι] [CommRing R] (A : Matrix ι ι R) :
    matrixBilinForm A = LinearMap.mk₂ R (fun u w ↦ u ⬝ᵥ (A *ᵥ w))
      (fun _ _ _ ↦ add_dotProduct _ _ _)
      (fun _ _ _ ↦ smul_dotProduct _ _ _)
      (fun _ _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add])
      (fun _ _ _ ↦ by simp [Matrix.mulVec_smul, dotProduct_smul]) := rfl

/-- Pointwise evaluation of `matrixBilinForm`. -/
@[simp, grind =] lemma matrixBilinForm_apply {ι R : Type*} [Fintype ι] [CommRing R]
    (A : Matrix ι ι R) (u w : ι → R) : matrixBilinForm A u w = u ⬝ᵥ (A *ᵥ w) := rfl

/-- Symmetry of `matrixBilinForm` when $A^\top = A$. -/
theorem matrixBilinForm_symm {ι R : Type*} [Fintype ι] [CommRing R] {A : Matrix ι ι R}
    (hA : A.IsSymm) (u w : ι → R) : matrixBilinForm A u w = matrixBilinForm A w u :=
  hA.dotProduct_mulVec_comm

/-- Positive semidefiniteness of `matrixBilinForm` over $\mathbb{R}$ when $A \succeq 0$. -/
theorem matrixBilinForm_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u : ι → ℝ) : 0 ≤ matrixBilinForm A u u := hA.dotProduct_mulVec_nonneg u

/-- Bilinear discrete mechanical energy $\frac{1}{2} M(v, v) + \frac{1}{2} K(x, x)$ associated with
bilinear mass and stiffness forms $M, K : E \to_R E \to_R R$. -/
@[expose]
def bilinearMechanicalEnergy {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (M K : E →ₗ[R] E →ₗ[R] R) (x v : E) : R :=
  (1 / 2) * M v v + (1 / 2) * K x x

/-- Function-level unfolding of `bilinearMechanicalEnergy`. -/
lemma bilinearMechanicalEnergy_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (M K : E →ₗ[R] E →ₗ[R] R) :
    bilinearMechanicalEnergy M K = fun x v ↦ (1 / 2) * M v v + (1 / 2) * K x x := rfl

/-- Pointwise evaluation of `bilinearMechanicalEnergy`. -/
@[grind =] lemma bilinearMechanicalEnergy_apply {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (M K : E →ₗ[R] E →ₗ[R] R) (x v : E) :
    bilinearMechanicalEnergy M K x v = (1 / 2) * M v v + (1 / 2) * K x x := rfl

/-- Zero-state evaluation of `bilinearMechanicalEnergy`. -/
@[simp, grind =] lemma bilinearMechanicalEnergy_zero {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (M K : E →ₗ[R] E →ₗ[R] R) : bilinearMechanicalEnergy M K 0 0 = 0 := by
  simp [bilinearMechanicalEnergy_apply]

/-- Sign-flip invariance of `bilinearMechanicalEnergy`. -/
@[simp, grind =] lemma bilinearMechanicalEnergy_neg {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (M K : E →ₗ[R] E →ₗ[R] R) (x v : E) :
    bilinearMechanicalEnergy M K (-x) (-v) = bilinearMechanicalEnergy M K x v := by
  simp [bilinearMechanicalEnergy_apply]

/-- Nonnegativity of `bilinearMechanicalEnergy` over $\mathbb{R}$ when $M, K$ are PSD. -/
theorem bilinearMechanicalEnergy_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hM : ∀ u, 0 ≤ M u u) (hK : ∀ u, 0 ≤ K u u) (x v : E) :
    0 ≤ bilinearMechanicalEnergy M K x v := by
  rw [bilinearMechanicalEnergy_apply]
  linarith [hM v, hK x]

/-- Compatibility between matrix `discreteMechanicalEnergy` and `bilinearMechanicalEnergy`. -/
theorem discreteMechanicalEnergy_eq_bilinearMechanicalEnergy {ι R : Type*} [Fintype ι] [Field R]
    (M K : Matrix ι ι R) (u v : ι → R) :
    discreteMechanicalEnergy M K u v =
      bilinearMechanicalEnergy (matrixBilinForm M) (matrixBilinForm K) u v := rfl

namespace GeneralizedAlphaScheme

/-- Modified (algorithmic) Newmark energy
$\frac{1}{2} M(v, v) + \frac{1}{2} K(x, x) +
\frac{\Delta t^2}{2}\bigl(\beta - \frac{\gamma}{2}\bigr) M(a, a)$ associated with a
`GeneralizedAlphaScheme`. -/
@[expose]
def bilinearModifiedEnergy {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (M K : E →ₗ[R] E →ₗ[R] R) (x v a : E) : R :=
  bilinearMechanicalEnergy M K x v + (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * M a a

/-- Function-level unfolding of `GeneralizedAlphaScheme.bilinearModifiedEnergy`. -/
lemma bilinearModifiedEnergy_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (M K : E →ₗ[R] E →ₗ[R] R) :
    p.bilinearModifiedEnergy M K = fun x v a ↦
      bilinearMechanicalEnergy M K x v + (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * M a a := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.bilinearModifiedEnergy`. -/
@[grind =] lemma bilinearModifiedEnergy_apply {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (p : GeneralizedAlphaScheme R) (M K : E →ₗ[R] E →ₗ[R] R) (x v a : E) :
    p.bilinearModifiedEnergy M K x v a =
      bilinearMechanicalEnergy M K x v + (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * M a a := rfl

/-- Zero-state evaluation of `GeneralizedAlphaScheme.bilinearModifiedEnergy`. -/
@[simp, grind =] lemma bilinearModifiedEnergy_zero {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (p : GeneralizedAlphaScheme R) (M K : E →ₗ[R] E →ₗ[R] R) :
    p.bilinearModifiedEnergy M K 0 0 0 = 0 := by
  simp [bilinearModifiedEnergy_apply]

/-- Sign-flip invariance of `GeneralizedAlphaScheme.bilinearModifiedEnergy`. -/
@[simp, grind =] lemma bilinearModifiedEnergy_neg {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (p : GeneralizedAlphaScheme R) (M K : E →ₗ[R] E →ₗ[R] R) (x v a : E) :
    p.bilinearModifiedEnergy M K (-x) (-v) (-a) = p.bilinearModifiedEnergy M K x v a := by
  simp [bilinearModifiedEnergy_apply]

/-- Along $\beta = \gamma / 2$, `bilinearModifiedEnergy` coincides with `bilinearMechanicalEnergy`.
-/
theorem bilinearModifiedEnergy_eq_of_beta_eq {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    {p : GeneralizedAlphaScheme R} (hβ : p.beta = p.gamma / 2) (M K : E →ₗ[R] E →ₗ[R] R)
    (x v a : E) : p.bilinearModifiedEnergy M K x v a = bilinearMechanicalEnergy M K x v := by
  simp [bilinearModifiedEnergy_apply, hβ]

/-- Nonnegativity of `GeneralizedAlphaScheme.bilinearModifiedEnergy` over $\mathbb{R}$ when
$\gamma / 2 \le \beta$ and $M, K$ are PSD. -/
theorem bilinearModifiedEnergy_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : GeneralizedAlphaScheme ℝ} (hβ : p.gamma / 2 ≤ p.beta) (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hM : ∀ u, 0 ≤ M u u) (hK : ∀ u, 0 ≤ K u u) (x v a : E) :
    0 ≤ p.bilinearModifiedEnergy M K x v a := by
  rw [bilinearModifiedEnergy_apply]
  have h1 := bilinearMechanicalEnergy_nonneg M K hM hK x v
  have h2 : 0 ≤ (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * M a a :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hβ)) (hM a)
  linarith

end GeneralizedAlphaScheme

private lemma bilinear_stiffness_diff_sq_eq {R E : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] (M K : E →ₗ[R] E →ₗ[R] R) (hKsymm : ∀ u w, K u w = K w u)
    (x₀ a₀ x₁ a₁ : E) (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    K x₁ x₁ - K x₀ x₀ = -M (a₀ + a₁) (x₁ - x₀) := by
  have h0 : K x₀ (x₁ - x₀) = -M a₀ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₀ (x₁ - x₀))
  have h1 : K x₁ (x₁ - x₀) = -M a₁ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₁ (x₁ - x₀))
  have hpol : K x₁ x₁ - K x₀ x₀ = K x₀ (x₁ - x₀) + K x₁ (x₁ - x₀) := by
    rw [map_sub, map_sub, hKsymm x₀ x₁]; ring
  rw [hpol, h0, h1, map_add, LinearMap.add_apply]; ring

private lemma bilinear_stiffness_sub_self_eq {R E : Type*} [CommRing R] [AddCommGroup E]
    [Module R E] (M K : E →ₗ[R] E →ₗ[R] R) (x₀ a₀ x₁ a₁ : E)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0) (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    K (x₁ - x₀) (x₁ - x₀) = -M (a₁ - a₀) (x₁ - x₀) := by
  have h0 : K x₀ (x₁ - x₀) = -M a₀ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₀ (x₁ - x₀))
  have h1 : K x₁ (x₁ - x₀) = -M a₁ (x₁ - x₀) := eq_neg_of_add_eq_zero_right (heom₁ (x₁ - x₀))
  have hK : K (x₁ - x₀) = K x₁ - K x₀ := map_sub K x₁ x₀
  have hM : M (a₁ - a₀) = M a₁ - M a₀ := map_sub M a₁ a₀
  rw [hK, hM, LinearMap.sub_apply, LinearMap.sub_apply, h0, h1]; ring

namespace GeneralizedAlphaScheme

/-- **Exact one-step mechanical energy balance** for general Newmark parameters $(\beta, \gamma)$
in `GeneralizedAlphaScheme` along a second-order linear evolution $M(a, \cdot) + K(x, \cdot) = 0$.
-/
theorem bilinearMechanicalEnergy_sub {R E : Type*} [Field R] [NeZero (2 : R)]
    [AddCommGroup E] [Module R E] (p : GeneralizedAlphaScheme R)
    (M K : E →ₗ[R] E →ₗ[R] R) (hMsymm : ∀ u w, M u w = M w u)
    (hKsymm : ∀ u w, K u w = K w u) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = p.velUpdate v₀ a₀ a₁) (hx₁ : x₁ = p.displUpdate x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0) (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    bilinearMechanicalEnergy M K x₁ v₁ - bilinearMechanicalEnergy M K x₀ v₀ =
      -(p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * (M a₁ a₁ - M a₀ a₀) -
        (p.gamma - 1 / 2) *
          (K (x₁ - x₀) (x₁ - x₀) +
            (p.dt ^ 2 * (p.beta - p.gamma / 2)) * M (a₁ - a₀) (a₁ - a₀)) := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have hKdiff := bilinear_stiffness_diff_sq_eq M K hKsymm x₀ a₀ x₁ a₁ heom₀ heom₁
  have hKhalf : (1 / 2 : R) * K x₁ x₁ - (1 / 2 : R) * K x₀ x₀ =
      -(1 / 2 : R) * M (a₀ + a₁) (x₁ - x₀) := by
    rw [← mul_sub, hKdiff]; ring
  have hsplit : bilinearMechanicalEnergy M K x₁ v₁ - bilinearMechanicalEnergy M K x₀ v₀ =
      (1 / 2 : R) * M v₁ v₁ - (1 / 2 : R) * M v₀ v₀ - (1 / 2 : R) * M (a₀ + a₁) (x₁ - x₀) := by
    rw [bilinearMechanicalEnergy_apply, bilinearMechanicalEnergy_apply]
    calc
      (1 / 2 : R) * M v₁ v₁ + (1 / 2 : R) * K x₁ x₁ -
          ((1 / 2 : R) * M v₀ v₀ + (1 / 2 : R) * K x₀ x₀) =
          (1 / 2 : R) * M v₁ v₁ - (1 / 2 : R) * M v₀ v₀ +
            ((1 / 2 : R) * K x₁ x₁ - (1 / 2 : R) * K x₀ x₀) := by ring
      _ = (1 / 2 : R) * M v₁ v₁ - (1 / 2 : R) * M v₀ v₀ -
          (1 / 2 : R) * M (a₀ + a₁) (x₁ - x₀) := by rw [hKhalf]; ring
  have hKsub := bilinear_stiffness_sub_self_eq M K x₀ a₀ x₁ a₁ heom₀ heom₁
  have hdx : x₁ - x₀ =
      p.dt • v₀ + (p.dt ^ 2 / 2) • ((1 - 2 * p.beta) • a₀ + (2 * p.beta) • a₁) := by
    rw [hx₁, displUpdate_apply]; abel
  rw [hsplit, hKsub, hdx, hv₁, velUpdate_apply]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hMsymm a₀ v₀, hMsymm a₁ v₀, hMsymm a₁ a₀]
  field_simp [h2]
  ring

/-- **Exact one-step modified (algorithmic) Newmark energy balance** for general parameters
$(\beta, \gamma)$ along a second-order linear evolution $M(a, \cdot) + K(x, \cdot) = 0$. -/
theorem bilinearModifiedEnergy_sub {R E : Type*} [Field R] [NeZero (2 : R)]
    [AddCommGroup E] [Module R E] (p : GeneralizedAlphaScheme R)
    (M K : E →ₗ[R] E →ₗ[R] R) (hMsymm : ∀ u w, M u w = M w u)
    (hKsymm : ∀ u w, K u w = K w u) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = p.velUpdate v₀ a₀ a₁) (hx₁ : x₁ = p.displUpdate x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0) (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    p.bilinearModifiedEnergy M K x₁ v₁ a₁ - p.bilinearModifiedEnergy M K x₀ v₀ a₀ =
      -(p.gamma - 1 / 2) *
        (K (x₁ - x₀) (x₁ - x₀) + (p.dt ^ 2 * (p.beta - p.gamma / 2)) * M (a₁ - a₀) (a₁ - a₀)) :=
  by
  have hmech := p.bilinearMechanicalEnergy_sub M K hMsymm hKsymm x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁
    heom₀ heom₁
  rw [bilinearModifiedEnergy_apply, bilinearModifiedEnergy_apply]
  calc
    bilinearMechanicalEnergy M K x₁ v₁ + (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * M a₁ a₁ -
        (bilinearMechanicalEnergy M K x₀ v₀ + (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * M a₀ a₀) =
        (bilinearMechanicalEnergy M K x₁ v₁ - bilinearMechanicalEnergy M K x₀ v₀) +
          (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * (M a₁ a₁ - M a₀ a₀) := by ring
    _ = -(p.gamma - 1 / 2) *
          (K (x₁ - x₀) (x₁ - x₀) +
            (p.dt ^ 2 * (p.beta - p.gamma / 2)) * M (a₁ - a₀) (a₁ - a₀)) := by
      rw [hmech]; ring

/-- Exact one-step mechanical energy balance whenever $\beta = \gamma / 2$. -/
theorem bilinearMechanicalEnergy_sub_of_beta_eq {R E : Type*} [Field R] [NeZero (2 : R)]
    [AddCommGroup E] [Module R E] {p : GeneralizedAlphaScheme R} (hβ : p.beta = p.gamma / 2)
    (M K : E →ₗ[R] E →ₗ[R] R) (hMsymm : ∀ u w, M u w = M w u)
    (hKsymm : ∀ u w, K u w = K w u) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = p.velUpdate v₀ a₀ a₁) (hx₁ : x₁ = p.displUpdate x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0) (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    bilinearMechanicalEnergy M K x₁ v₁ - bilinearMechanicalEnergy M K x₀ v₀ =
      -(p.gamma - 1 / 2) * K (x₁ - x₀) (x₁ - x₀) := by
  have hmech := p.bilinearMechanicalEnergy_sub M K hMsymm hKsymm x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁
    heom₀ heom₁
  rw [hβ, sub_self, mul_zero, zero_mul] at hmech
  rw [hmech]; ring

/-- Unconditional monotonicity of `bilinearModifiedEnergy` over $\mathbb{R}$ when
$1/2 \le \gamma$, $\gamma/2 \le \beta$, and $M, K$ are positive semidefinite. -/
theorem bilinearModifiedEnergy_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : GeneralizedAlphaScheme ℝ} (hγ : 1 / 2 ≤ p.gamma) (hβ : p.gamma / 2 ≤ p.beta)
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hMsymm : ∀ u w, M u w = M w u)
    (hKsymm : ∀ u w, K u w = K w u) (hMpos : ∀ u, 0 ≤ M u u) (hKpos : ∀ u, 0 ≤ K u u)
    (x₀ v₀ a₀ x₁ v₁ a₁ : E) (hv₁ : v₁ = p.velUpdate v₀ a₀ a₁)
    (hx₁ : x₁ = p.displUpdate x₀ v₀ a₀ a₁) (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    p.bilinearModifiedEnergy M K x₁ v₁ a₁ ≤ p.bilinearModifiedEnergy M K x₀ v₀ a₀ := by
  have hdiff := p.bilinearModifiedEnergy_sub M K hMsymm hKsymm x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁
    heom₀ heom₁
  have h2 : 0 ≤ p.dt ^ 2 * (p.beta - p.gamma / 2) := mul_nonneg (sq_nonneg p.dt) (sub_nonneg.2 hβ)
  have hquad : 0 ≤ K (x₁ - x₀) (x₁ - x₀) +
      (p.dt ^ 2 * (p.beta - p.gamma / 2)) * M (a₁ - a₀) (a₁ - a₀) :=
    add_nonneg (hKpos (x₁ - x₀)) (mul_nonneg h2 (hMpos (a₁ - a₀)))
  linarith [mul_nonneg (sub_nonneg.2 hγ) hquad]

/-- Unconditional mechanical energy dissipation over $\mathbb{R}$ when $1/2 \le \gamma$,
$\beta = \gamma/2$, and $K$ is positive semidefinite. -/
theorem bilinearMechanicalEnergy_le_of_beta_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : GeneralizedAlphaScheme ℝ} (hγ : 1 / 2 ≤ p.gamma) (hβ : p.beta = p.gamma / 2)
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hMsymm : ∀ u w, M u w = M w u)
    (hKsymm : ∀ u w, K u w = K w u) (hKpos : ∀ u, 0 ≤ K u u) (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = p.velUpdate v₀ a₀ a₁) (hx₁ : x₁ = p.displUpdate x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0) (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    bilinearMechanicalEnergy M K x₁ v₁ ≤ bilinearMechanicalEnergy M K x₀ v₀ := by
  have hdiff := p.bilinearMechanicalEnergy_sub_of_beta_eq hβ M K hMsymm hKsymm x₀ v₀ a₀ x₁ v₁ a₁
    hv₁ hx₁ heom₀ heom₁
  linarith [mul_nonneg (sub_nonneg.2 hγ) (hKpos (x₁ - x₀))]

/-- Mechanical energy at step $1$ is bounded above by the initial modified Newmark energy whenever
$1/2 \le \gamma$, $\gamma/2 \le \beta$, and $M, K$ are positive semidefinite. -/
theorem bilinearMechanicalEnergy_le_initial_modifiedEnergy {E : Type*} [AddCommGroup E]
    [Module ℝ E] {p : GeneralizedAlphaScheme ℝ} (hγ : 1 / 2 ≤ p.gamma)
    (hβ : p.gamma / 2 ≤ p.beta) (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hMsymm : ∀ u w, M u w = M w u)
    (hKsymm : ∀ u w, K u w = K w u) (hMpos : ∀ u, 0 ≤ M u u) (hKpos : ∀ u, 0 ≤ K u u)
    (x₀ v₀ a₀ x₁ v₁ a₁ : E) (hv₁ : v₁ = p.velUpdate v₀ a₀ a₁)
    (hx₁ : x₁ = p.displUpdate x₀ v₀ a₀ a₁) (heom₀ : ∀ w, M a₀ w + K x₀ w = 0)
    (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    bilinearMechanicalEnergy M K x₁ v₁ ≤ p.bilinearModifiedEnergy M K x₀ v₀ a₀ := by
  have hmod := p.bilinearModifiedEnergy_le hγ hβ M K hMsymm hKsymm hMpos hKpos
    x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  have hcorr : 0 ≤ (p.dt ^ 2 / 2) * (p.beta - p.gamma / 2) * M a₁ a₁ :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hβ)) (hMpos a₁)
  rw [bilinearModifiedEnergy_apply] at hmod
  linarith

/-- Multi-step unconditional modified-energy dissipation along any `GeneralizedAlphaScheme` Newmark
trajectory $(x, v, a) : \mathbb{N} \to E$ whenever $1/2 \le \gamma$, $\gamma/2 \le \beta$, and
$M, K$ are PSD. -/
theorem bilinearModifiedEnergy_trajectory_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : GeneralizedAlphaScheme ℝ} (hγ : 1 / 2 ≤ p.gamma) (hβ : p.gamma / 2 ≤ p.beta)
    (M K : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hMsymm : ∀ u w, M u w = M w u)
    (hKsymm : ∀ u w, K u w = K w u) (hMpos : ∀ u, 0 ≤ M u u) (hKpos : ∀ u, 0 ≤ K u u)
    (x v a : ℕ → E) (hv : ∀ n, v (n + 1) = p.velUpdate (v n) (a n) (a (n + 1)))
    (hx : ∀ n, x (n + 1) = p.displUpdate (x n) (v n) (a n) (a (n + 1)))
    (heom : ∀ n w, M (a n) w + K (x n) w = 0) (n : ℕ) :
    p.bilinearModifiedEnergy M K (x n) (v n) (a n) ≤
      p.bilinearModifiedEnergy M K (x 0) (v 0) (a 0) := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
      exact le_trans (p.bilinearModifiedEnergy_le hγ hβ M K hMsymm hKsymm hMpos hKpos
        (x k) (v k) (a k) (x (k + 1)) (v (k + 1)) (a (k + 1))
        (hv k) (hx k) (heom k) (heom (k + 1))) ih

end GeneralizedAlphaScheme

/-- Exact bilinear mechanical energy conservation for `averageAccelerationScheme dt` along a
second-order linear evolution $M(a, \cdot) + K(x, \cdot) = 0$. -/
theorem bilinearMechanicalEnergy_averageAccelerationScheme_eq {R E : Type*} [Field R]
    [NeZero (2 : R)] [AddCommGroup E] [Module R E] (M K : E →ₗ[R] E →ₗ[R] R)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u) (dt : R)
    (x₀ v₀ a₀ x₁ v₁ a₁ : E)
    (hv₁ : v₁ = (averageAccelerationScheme dt).velUpdate v₀ a₀ a₁)
    (hx₁ : x₁ = (averageAccelerationScheme dt).displUpdate x₀ v₀ a₀ a₁)
    (heom₀ : ∀ w, M a₀ w + K x₀ w = 0) (heom₁ : ∀ w, M a₁ w + K x₁ w = 0) :
    bilinearMechanicalEnergy M K x₁ v₁ = bilinearMechanicalEnergy M K x₀ v₀ := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne 2
  have h4 : (4 : R) ≠ 0 := by
    have h22 : (2 : R) * 2 = 4 := by norm_num
    rw [← h22]; exact mul_ne_zero h2 h2
  have hβ : (averageAccelerationScheme dt).beta = (averageAccelerationScheme dt).gamma / 2 := by
    simp only [averageAccelerationScheme_beta, averageAccelerationScheme_gamma]
    field_simp [h2, h4]; ring
  have hdiff := (averageAccelerationScheme dt).bilinearMechanicalEnergy_sub_of_beta_eq hβ M K
    hMsymm hKsymm x₀ v₀ a₀ x₁ v₁ a₁ hv₁ hx₁ heom₀ heom₁
  simp only [averageAccelerationScheme_gamma, sub_self, neg_zero, zero_mul] at hdiff
  exact sub_eq_zero.mp hdiff

/-- Multi-step bilinear mechanical energy conservation along any trajectory $(x, v, a)$ of
`averageAccelerationScheme dt`. -/
theorem bilinearMechanicalEnergy_averageAccelerationScheme_trajectory_eq {R E : Type*} [Field R]
    [NeZero (2 : R)] [AddCommGroup E] [Module R E] (M K : E →ₗ[R] E →ₗ[R] R)
    (hMsymm : ∀ u w, M u w = M w u) (hKsymm : ∀ u w, K u w = K w u) (dt : R) (x v a : ℕ → E)
    (hv : ∀ n, v (n + 1) = (averageAccelerationScheme dt).velUpdate (v n) (a n) (a (n + 1)))
    (hx : ∀ n, x (n + 1) =
      (averageAccelerationScheme dt).displUpdate (x n) (v n) (a n) (a (n + 1)))
    (heom : ∀ n w, M (a n) w + K (x n) w = 0) (n : ℕ) :
    bilinearMechanicalEnergy M K (x n) (v n) = bilinearMechanicalEnergy M K (x 0) (v 0) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [bilinearMechanicalEnergy_averageAccelerationScheme_eq M K hMsymm hKsymm dt
        (x k) (v k) (a k) (x (k + 1)) (v (k + 1)) (a (k + 1)) (hv k) (hx k) (heom k) (heom (k + 1)),
        ih]

end ConsistencyAndEnergyStability

section BackwardAdjointNewmark

/-- Discrete time-reversed displacement sequence $\tilde{P}_k = P_{N-k}$. -/
@[expose]
def timeRevDispl {E : Type*} (N : ℕ) (P : ℕ → E) (k : ℕ) : E := P (N - k)

/-- Function-level unfolding of `timeRevDispl`. -/
lemma timeRevDispl_def {E : Type*} (N : ℕ) (P : ℕ → E) :
    timeRevDispl N P = fun k ↦ P (N - k) := rfl

/-- Pointwise evaluation of `timeRevDispl`. -/
@[simp, grind =] lemma timeRevDispl_apply {E : Type*} (N : ℕ) (P : ℕ → E) (k : ℕ) :
    timeRevDispl N P k = P (N - k) := rfl

/-- Discrete time-reversed velocity sequence $\tilde{V}_k = -V_{N-k}$. -/
@[expose]
def timeRevVel {E : Type*} [Neg E] (N : ℕ) (V : ℕ → E) (k : ℕ) : E := -V (N - k)

/-- Function-level unfolding of `timeRevVel`. -/
lemma timeRevVel_def {E : Type*} [Neg E] (N : ℕ) (V : ℕ → E) :
    timeRevVel N V = fun k ↦ -V (N - k) := rfl

/-- Pointwise evaluation of `timeRevVel`. -/
@[simp, grind =] lemma timeRevVel_apply {E : Type*} [Neg E] (N : ℕ) (V : ℕ → E) (k : ℕ) :
    timeRevVel N V k = -V (N - k) := rfl

/-- Discrete time-reversed acceleration sequence $\tilde{A}_k = A_{N-k}$. -/
@[expose]
def timeRevAccel {E : Type*} (N : ℕ) (A : ℕ → E) (k : ℕ) : E := A (N - k)

/-- Function-level unfolding of `timeRevAccel`. -/
lemma timeRevAccel_def {E : Type*} (N : ℕ) (A : ℕ → E) :
    timeRevAccel N A = fun k ↦ A (N - k) := rfl

/-- Pointwise evaluation of `timeRevAccel`. -/
@[simp, grind =] lemma timeRevAccel_apply {E : Type*} (N : ℕ) (A : ℕ → E) (k : ℕ) :
    timeRevAccel N A k = A (N - k) := rfl

namespace GeneralizedAlphaScheme

/-- Backward-in-time scheme obtained by replacing $\Delta t$ with $-\Delta t$. -/
@[expose]
def backward {R : Type*} [Neg R] (p : GeneralizedAlphaScheme R) : GeneralizedAlphaScheme R :=
  { p with dt := -p.dt }

/-- Definitional unfolding of `GeneralizedAlphaScheme.backward`. -/
lemma backward_def {R : Type*} [Neg R] (p : GeneralizedAlphaScheme R) :
    p.backward = { p with dt := -p.dt } := rfl

/-- The displacement quadrature weight $\beta$ of `GeneralizedAlphaScheme.backward`. -/
@[simp, grind =] lemma backward_beta {R : Type*} [Neg R] (p : GeneralizedAlphaScheme R) :
    p.backward.beta = p.beta := rfl

/-- The velocity quadrature weight $\gamma$ of `GeneralizedAlphaScheme.backward`. -/
@[simp, grind =] lemma backward_gamma {R : Type*} [Neg R] (p : GeneralizedAlphaScheme R) :
    p.backward.gamma = p.gamma := rfl

/-- The inertial averaging weight $\alpha_m$ of `GeneralizedAlphaScheme.backward`. -/
@[simp, grind =] lemma backward_alphaM {R : Type*} [Neg R] (p : GeneralizedAlphaScheme R) :
    p.backward.alphaM = p.alphaM := rfl

/-- The force/state averaging weight $\alpha_f$ of `GeneralizedAlphaScheme.backward`. -/
@[simp, grind =] lemma backward_alphaF {R : Type*} [Neg R] (p : GeneralizedAlphaScheme R) :
    p.backward.alphaF = p.alphaF := rfl

/-- The negated time step size $-\Delta t$ of `GeneralizedAlphaScheme.backward`. -/
@[simp, grind =] lemma backward_dt {R : Type*} [Neg R] (p : GeneralizedAlphaScheme R) :
    p.backward.dt = -p.dt := rfl

/-- Reversing the time step twice recovers the original scheme. -/
@[simp, grind =]
theorem backward_backward {R : Type*} [InvolutiveNeg R] (p : GeneralizedAlphaScheme R) :
    p.backward.backward = p := by ext <;> simp

/-- Backward-in-time Newmark displacement predictor from $t_n$ to $t_{n-1}$:
$P_{\mathrm{pred}} = P_n + (-\Delta t)\dot{P}_n + \frac{\Delta t^2}{2}(1 - 2\beta)\ddot{P}_n$. -/
@[expose]
def backwardDisplPred {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n : E) : E :=
  p.backward.displPred p_n dp_n ddp_n

/-- Function-level unfolding of `GeneralizedAlphaScheme.backwardDisplPred`. -/
lemma backwardDisplPred_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) :
    p.backwardDisplPred (E := E) = p.backward.displPred := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.backwardDisplPred`. -/
@[simp, grind =] lemma backwardDisplPred_apply {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n : E) :
    p.backwardDisplPred p_n dp_n ddp_n =
      p_n + (-p.dt) • dp_n + (p.dt ^ 2 / 2 * (1 - 2 * p.beta)) • ddp_n := by
  simp [backwardDisplPred_def]

/-- Backward-in-time Newmark velocity predictor from $t_n$ to $t_{n-1}$:
$\dot{P}_{\mathrm{pred}} = \dot{P}_n + (-\Delta t)(1 - \gamma)\ddot{P}_n$. -/
@[expose]
def backwardVelPred {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_n ddp_n : E) : E :=
  p.backward.velPred dp_n ddp_n

/-- Function-level unfolding of `GeneralizedAlphaScheme.backwardVelPred`. -/
lemma backwardVelPred_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) :
    p.backwardVelPred (E := E) = p.backward.velPred := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.backwardVelPred`. -/
@[simp, grind =] lemma backwardVelPred_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_n ddp_n : E) :
    p.backwardVelPred dp_n ddp_n = dp_n + (-p.dt * (1 - p.gamma)) • ddp_n := rfl

/-- Backward-in-time Newmark displacement corrector:
$P_{n-1} = P_{\mathrm{pred}} + \beta \Delta t^2 \ddot{P}_{n-1}$. -/
@[expose]
def backwardDisplCorr {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_pred ddp_prev : E) : E :=
  p.backward.displCorr p_pred ddp_prev

/-- Function-level unfolding of `GeneralizedAlphaScheme.backwardDisplCorr`. -/
lemma backwardDisplCorr_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) :
    p.backwardDisplCorr (E := E) = p.backward.displCorr := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.backwardDisplCorr`. -/
@[simp, grind =] lemma backwardDisplCorr_apply {R E : Type*} [Ring R] [AddCommGroup E]
    [Module R E] (p : GeneralizedAlphaScheme R) (p_pred ddp_prev : E) :
    p.backwardDisplCorr p_pred ddp_prev = p_pred + (p.beta * p.dt ^ 2) • ddp_prev := by
  simp [backwardDisplCorr_def]

/-- Backward-in-time Newmark velocity corrector:
$\dot{P}_{n-1} = \dot{P}_{\mathrm{pred}} + \gamma(-\Delta t)\ddot{P}_{n-1}$. -/
@[expose]
def backwardVelCorr {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_pred ddp_prev : E) : E :=
  p.backward.velCorr dp_pred ddp_prev

/-- Function-level unfolding of `GeneralizedAlphaScheme.backwardVelCorr`. -/
lemma backwardVelCorr_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) :
    p.backwardVelCorr (E := E) = p.backward.velCorr := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.backwardVelCorr`. -/
@[simp, grind =] lemma backwardVelCorr_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_pred ddp_prev : E) :
    p.backwardVelCorr dp_pred ddp_prev = dp_pred + (p.gamma * (-p.dt)) • ddp_prev := rfl

/-- Backward-in-time Newmark full displacement update from $t_n$ to $t_{n-1}$. -/
@[expose]
def backwardDisplUpdate {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n ddp_prev : E) : E :=
  p.backward.displUpdate p_n dp_n ddp_n ddp_prev

/-- Function-level unfolding of `GeneralizedAlphaScheme.backwardDisplUpdate`. -/
lemma backwardDisplUpdate_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) :
    p.backwardDisplUpdate (E := E) = p.backward.displUpdate := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.backwardDisplUpdate`. -/
@[simp, grind =] lemma backwardDisplUpdate_apply {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n ddp_prev : E) :
    p.backwardDisplUpdate p_n dp_n ddp_n ddp_prev =
      p_n + (-p.dt) • dp_n +
        (p.dt ^ 2 / 2) • ((1 - 2 * p.beta) • ddp_n + (2 * p.beta) • ddp_prev) := by
  simp [backwardDisplUpdate_def]

/-- Backward-in-time Newmark full velocity update from $t_n$ to $t_{n-1}$. -/
@[expose]
def backwardVelUpdate {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_n ddp_n ddp_prev : E) : E :=
  p.backward.velUpdate dp_n ddp_n ddp_prev

/-- Function-level unfolding of `GeneralizedAlphaScheme.backwardVelUpdate`. -/
lemma backwardVelUpdate_def {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) :
    p.backwardVelUpdate (E := E) = p.backward.velUpdate := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.backwardVelUpdate`. -/
@[simp, grind =] lemma backwardVelUpdate_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_n ddp_n ddp_prev : E) :
    p.backwardVelUpdate dp_n ddp_n ddp_prev =
      dp_n + (-p.dt) • ((1 - p.gamma) • ddp_n + p.gamma • ddp_prev) := rfl

/-- Velocity-sign duality for `backwardDisplPred`:
$P_{\mathrm{pred}}(P_n, \dot{P}_n, \ddot{P}_n) = \tilde{U}_{n+1}(P_n, -\dot{P}_n, \ddot{P}_n)$. -/
theorem backwardDisplPred_eq_displPred_neg {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n : E) :
    p.backwardDisplPred p_n dp_n ddp_n = p.displPred p_n (-dp_n) ddp_n := by
  rw [backwardDisplPred_apply, displPred_apply, neg_smul, smul_neg]

/-- Velocity-sign duality for `backwardVelPred`:
$-\dot{P}_{\mathrm{pred}}(\dot{P}_n, \ddot{P}_n) = \tilde{V}_{n+1}(-\dot{P}_n, \ddot{P}_n)$. -/
theorem neg_backwardVelPred_eq_velPred_neg {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_n ddp_n : E) :
    -p.backwardVelPred dp_n ddp_n = p.velPred (-dp_n) ddp_n := by
  rw [backwardVelPred_apply, velPred_apply, neg_add, neg_mul, neg_smul, neg_neg]

/-- Velocity-sign duality for `backwardDisplCorr`:
$P_{\mathrm{corr}}(P_{\mathrm{pred}}, \ddot{P}_{n-1}) =
U_{\mathrm{corr}}(P_{\mathrm{pred}}, \ddot{P}_{n-1})$. -/
theorem backwardDisplCorr_eq_displCorr {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_pred ddp_prev : E) :
    p.backwardDisplCorr p_pred ddp_prev = p.displCorr p_pred ddp_prev := by
  rw [backwardDisplCorr_apply, displCorr_apply]

/-- Velocity-sign duality for `backwardVelCorr`:
$-\dot{P}_{\mathrm{corr}}(\dot{P}_{\mathrm{pred}}, \ddot{P}_{n-1}) =
V_{\mathrm{corr}}(-\dot{P}_{\mathrm{pred}}, \ddot{P}_{n-1})$. -/
theorem neg_backwardVelCorr_eq_velCorr_neg {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_pred ddp_prev : E) :
    -p.backwardVelCorr dp_pred ddp_prev = p.velCorr (-dp_pred) ddp_prev := by
  rw [backwardVelCorr_apply, velCorr_apply, neg_add, mul_neg, neg_smul, neg_neg]

/-- Velocity-sign duality for `backwardDisplUpdate`. -/
theorem backwardDisplUpdate_eq_displUpdate_neg {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n ddp_prev : E) :
    p.backwardDisplUpdate p_n dp_n ddp_n ddp_prev =
      p.displUpdate p_n (-dp_n) ddp_n ddp_prev := by
  rw [backwardDisplUpdate_apply, displUpdate_apply, neg_smul, smul_neg]

/-- Velocity-sign duality for `backwardVelUpdate`. -/
theorem neg_backwardVelUpdate_eq_velUpdate_neg {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (dp_n ddp_n ddp_prev : E) :
    -p.backwardVelUpdate dp_n ddp_n ddp_prev = p.velUpdate (-dp_n) ddp_n ddp_prev := by
  rw [backwardVelUpdate_apply, velUpdate_apply, neg_smul]
  abel

/-- Forward Newmark kinematic step relation between $(U_n, V_n, A_n)$ and
$(U_{n+1}, V_{n+1}, A_{n+1})$. -/
@[expose]
def IsForwardNewmarkStep {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_n v_n a_n u_n1 v_n1 a_n1 : E) : Prop :=
  u_n1 = p.displUpdate u_n v_n a_n a_n1 ∧ v_n1 = p.velUpdate v_n a_n a_n1

/-- Definitional unfolding of `GeneralizedAlphaScheme.IsForwardNewmarkStep`. -/
lemma isForwardNewmarkStep_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (u_n v_n a_n u_n1 v_n1 a_n1 : E) :
    p.IsForwardNewmarkStep u_n v_n a_n u_n1 v_n1 a_n1 =
      (u_n1 = p.displUpdate u_n v_n a_n a_n1 ∧ v_n1 = p.velUpdate v_n a_n a_n1) := rfl

/-- Unfolding characterization of `GeneralizedAlphaScheme.IsForwardNewmarkStep`. -/
@[grind =] lemma isForwardNewmarkStep_iff {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (p : GeneralizedAlphaScheme R) (u_n v_n a_n u_n1 v_n1 a_n1 : E) :
    p.IsForwardNewmarkStep u_n v_n a_n u_n1 v_n1 a_n1 ↔
      u_n1 = p.displUpdate u_n v_n a_n a_n1 ∧ v_n1 = p.velUpdate v_n a_n a_n1 := Iff.rfl

/-- Backward-in-time Newmark kinematic step relation from $(P_n, \dot{P}_n, \ddot{P}_n)$ to
$(P_{n-1}, \dot{P}_{n-1}, \ddot{P}_{n-1})$. -/
@[expose]
def IsBackwardNewmarkStep {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n p_prev dp_prev ddp_prev : E) : Prop :=
  p_prev = p.backwardDisplUpdate p_n dp_n ddp_n ddp_prev ∧
    dp_prev = p.backwardVelUpdate dp_n ddp_n ddp_prev

/-- Definitional unfolding of `GeneralizedAlphaScheme.IsBackwardNewmarkStep`. -/
lemma isBackwardNewmarkStep_def {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n p_prev dp_prev ddp_prev : E) :
    p.IsBackwardNewmarkStep p_n dp_n ddp_n p_prev dp_prev ddp_prev =
      (p_prev = p.backwardDisplUpdate p_n dp_n ddp_n ddp_prev ∧
        dp_prev = p.backwardVelUpdate dp_n ddp_n ddp_prev) := rfl

/-- Unfolding characterization of `GeneralizedAlphaScheme.IsBackwardNewmarkStep`. -/
@[grind =] lemma isBackwardNewmarkStep_iff {R E : Type*} [Field R] [AddCommGroup E]
    [Module R E] (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n p_prev dp_prev ddp_prev : E) :
    p.IsBackwardNewmarkStep p_n dp_n ddp_n p_prev dp_prev ddp_prev ↔
      p_prev = p.backwardDisplUpdate p_n dp_n ddp_n ddp_prev ∧
        dp_prev = p.backwardVelUpdate dp_n ddp_n ddp_prev := Iff.rfl

/-- **Single-step discrete time-reversal equivalence**:
$(P_n, \dot{P}_n, \ddot{P}_n) \to (P_{n-1}, \dot{P}_{n-1}, \ddot{P}_{n-1})$ is a backward Newmark
step if and only if $(P_n, -\dot{P}_n, \ddot{P}_n) \to (P_{n-1}, -\dot{P}_{n-1}, \ddot{P}_{n-1})$
is a forward Newmark step. -/
theorem isBackwardNewmarkStep_iff_neg {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (p_n dp_n ddp_n p_prev dp_prev ddp_prev : E) :
    p.IsBackwardNewmarkStep p_n dp_n ddp_n p_prev dp_prev ddp_prev ↔
      p.IsForwardNewmarkStep p_n (-dp_n) ddp_n p_prev (-dp_prev) ddp_prev := by
  rw [isBackwardNewmarkStep_iff, isForwardNewmarkStep_iff,
    p.backwardDisplUpdate_eq_displUpdate_neg, ← p.neg_backwardVelUpdate_eq_velUpdate_neg, neg_inj]

/-- **$N$-step trajectory time-reversal equivalence**: for any horizon $N \in \mathbb{N}$ and step
index $k < N$, the time-reversed sequences $(\tilde{P}_k, \tilde{V}_k, \tilde{A}_k) =
(P_{N-k}, -V_{N-k}, A_{N-k})$ satisfy a forward Newmark step from $k$ to $k + 1$ if and only if
$(P, V, A)$ satisfies a backward Newmark step from $N - k$ to $N - 1 - k$. -/
theorem isForwardNewmarkStep_timeRev_iff {R E : Type*} [Field R] [AddCommGroup E] [Module R E]
    (p : GeneralizedAlphaScheme R) (N : ℕ) (P V A : ℕ → E) {k : ℕ} (hk : k < N) :
    p.IsForwardNewmarkStep
      (timeRevDispl N P k) (timeRevVel N V k) (timeRevAccel N A k)
      (timeRevDispl N P (k + 1)) (timeRevVel N V (k + 1)) (timeRevAccel N A (k + 1)) ↔
      p.IsBackwardNewmarkStep
        (P (N - k)) (V (N - k)) (A (N - k))
        (P (N - 1 - k)) (V (N - 1 - k)) (A (N - 1 - k)) := by
  have hsub : N - (k + 1) = N - 1 - k := by omega
  simp only [timeRevDispl_apply, timeRevVel_apply, timeRevAccel_apply, hsub]
  exact (p.isBackwardNewmarkStep_iff_neg
    (P (N - k)) (V (N - k)) (A (N - k)) (P (N - 1 - k)) (V (N - 1 - k)) (A (N - 1 - k))).symm

/-- Adjoint acceleration-form effective matrix
$\mathbf{M}^*_{\mathrm{adj}} = \mathbf{M} + \gamma \Delta t\,\mathbf{C} +
\beta \Delta t^2\,\mathbf{K}$ for the backward-in-time adjoint problem
$\mathbf{M}\ddot{P}_{n-1} - \mathbf{C}\dot{P}_{n-1} + \mathbf{K} P_{n-1} = \mathbf{R}_{n-1}$. -/
@[expose]
def adjointEffectiveMatrix {ι R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R)
    (M C K : Matrix ι ι R) : Matrix ι ι R :=
  M + (p.gamma * p.dt) • C + (p.beta * p.dt ^ 2) • K

/-- Function-level unfolding of `GeneralizedAlphaScheme.adjointEffectiveMatrix`. -/
lemma adjointEffectiveMatrix_def {ι R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R) :
    p.adjointEffectiveMatrix (ι := ι) = fun M C K ↦
      M + (p.gamma * p.dt) • C + (p.beta * p.dt ^ 2) • K := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.adjointEffectiveMatrix`. -/
@[simp, grind =] lemma adjointEffectiveMatrix_apply {ι R : Type*} [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) :
    p.adjointEffectiveMatrix M C K = M + (p.gamma * p.dt) • C + (p.beta * p.dt ^ 2) • K := rfl

/-- Backward-damped effective matrix
$\mathbf{M}^*_{\mathrm{back}} = \mathbf{M} + \gamma(-\Delta t)\,\mathbf{C} +
\beta \Delta t^2\,\mathbf{K}$ obtained by replacing $\Delta t$ with $-\Delta t$ in the classical
Newmark effective operator. -/
@[expose]
def backwardEffectiveMatrix {ι R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R)
    (M C K : Matrix ι ι R) : Matrix ι ι R :=
  M + (p.gamma * (-p.dt)) • C + (p.beta * p.dt ^ 2) • K

/-- Function-level unfolding of `GeneralizedAlphaScheme.backwardEffectiveMatrix`. -/
lemma backwardEffectiveMatrix_def {ι R : Type*} [CommRing R] (p : GeneralizedAlphaScheme R) :
    p.backwardEffectiveMatrix (ι := ι) = fun M C K ↦
      M + (p.gamma * (-p.dt)) • C + (p.beta * p.dt ^ 2) • K := rfl

/-- Pointwise evaluation of `GeneralizedAlphaScheme.backwardEffectiveMatrix`. -/
@[simp, grind =] lemma backwardEffectiveMatrix_apply {ι R : Type*} [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) :
    p.backwardEffectiveMatrix M C K = M + (p.gamma * (-p.dt)) • C + (p.beta * p.dt ^ 2) • K := rfl

/-- **Adjoint backward predictor-corrector decomposition**: substituting the backward correctors
$P_{n-1} = P_{\mathrm{pred}} + \beta \Delta t^2 \ddot{P}_{n-1}$ and
$\dot{P}_{n-1} = \dot{P}_{\mathrm{pred}} - \gamma \Delta t \ddot{P}_{n-1}$ into
$\mathbf{M}\ddot{P}_{n-1} - \mathbf{C}\dot{P}_{n-1} + \mathbf{K} P_{n-1}$ yields
$\mathbf{M}^*_{\mathrm{adj}}\ddot{P}_{n-1} - \mathbf{C}\dot{P}_{\mathrm{pred}} +
\mathbf{K} P_{\mathrm{pred}}$. -/
theorem adjoint_lhs_backwardDisplCorr_backwardVelCorr {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) (p_pred dp_pred ddp_prev : ι → R) :
    M *ᵥ ddp_prev - C *ᵥ p.backwardVelCorr dp_pred ddp_prev +
      K *ᵥ p.backwardDisplCorr p_pred ddp_prev =
      p.adjointEffectiveMatrix M C K *ᵥ ddp_prev - C *ᵥ dp_pred + K *ᵥ p_pred := by
  rw [backwardVelCorr_apply, backwardDisplCorr_apply, adjointEffectiveMatrix_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_neg, mul_neg, neg_smul]
  abel

/-- **Equivalence of the adjoint backward predictor-corrector linear system**:
$\mathbf{M}^*_{\mathrm{adj}}\ddot{P}_{n-1} = \mathbf{R}_{n-1} + \mathbf{C}\dot{P}_{\mathrm{pred}} -
\mathbf{K} P_{\mathrm{pred}}$ holds if and only if
$\mathbf{M}\ddot{P}_{n-1} - \mathbf{C}\dot{P}_{n-1} + \mathbf{K} P_{n-1} = \mathbf{R}_{n-1}$. -/
theorem adjointEffectiveMatrix_mulVec_eq_iff {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) (p_pred dp_pred ddp_prev rhs : ι → R) :
    p.adjointEffectiveMatrix M C K *ᵥ ddp_prev = rhs + C *ᵥ dp_pred - K *ᵥ p_pred ↔
      M *ᵥ ddp_prev - C *ᵥ p.backwardVelCorr dp_pred ddp_prev +
        K *ᵥ p.backwardDisplCorr p_pred ddp_prev = rhs := by
  rw [p.adjoint_lhs_backwardDisplCorr_backwardVelCorr]
  constructor <;> intro h
  · rw [h]; abel
  · rw [← h]; abel

/-- Substituting the backward correctors into the forward-damped expression
$\mathbf{M}\ddot{P}_{n-1} + \mathbf{C}\dot{P}_{n-1} + \mathbf{K} P_{n-1}$ yields
$\mathbf{M}^*_{\mathrm{back}}\ddot{P}_{n-1} + \mathbf{C}\dot{P}_{\mathrm{pred}} +
\mathbf{K} P_{\mathrm{pred}}$. -/
theorem forwardDamped_lhs_backwardCorr {ι R : Type*} [Fintype ι] [CommRing R]
    (p : GeneralizedAlphaScheme R) (M C K : Matrix ι ι R) (p_pred dp_pred ddp_prev : ι → R) :
    M *ᵥ ddp_prev + C *ᵥ p.backwardVelCorr dp_pred ddp_prev +
      K *ᵥ p.backwardDisplCorr p_pred ddp_prev =
      p.backwardEffectiveMatrix M C K *ᵥ ddp_prev + C *ᵥ dp_pred + K *ᵥ p_pred := by
  rw [backwardVelCorr_apply, backwardDisplCorr_apply, backwardEffectiveMatrix_apply]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

end GeneralizedAlphaScheme
end BackwardAdjointNewmark

section ConcreteRealizations

namespace GeneralizedAlphaScheme

/-- There exist distinct states on a nontrivial vector space satisfying
`GeneralizedAlphaScheme.IsForwardNewmarkStep`. -/
theorem exists_isForwardNewmarkStep :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : Nontrivial E)
      (p : GeneralizedAlphaScheme ℚ) (u_n v_n a_n u_n1 v_n1 a_n1 : E),
      u_n ≠ u_n1 ∧ p.IsForwardNewmarkStep u_n v_n a_n u_n1 v_n1 a_n1 := by
  refine ⟨ℚ × ℚ, inferInstance, inferInstance, inferInstance, averageAccelerationScheme 1,
    (0, 0), (1, 0), (0, 0), (1, 0), (1, 0), (0, 0), by decide, ?_⟩
  simp [isForwardNewmarkStep_iff]

/-- There exist distinct states on a nontrivial vector space that do not satisfy
`GeneralizedAlphaScheme.IsForwardNewmarkStep`. -/
theorem exists_not_isForwardNewmarkStep :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : Nontrivial E)
      (p : GeneralizedAlphaScheme ℚ) (u_n v_n a_n u_n1 v_n1 a_n1 : E),
      u_n ≠ u_n1 ∧ ¬ p.IsForwardNewmarkStep u_n v_n a_n u_n1 v_n1 a_n1 := by
  refine ⟨ℚ × ℚ, inferInstance, inferInstance, inferInstance, averageAccelerationScheme 1,
    (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), by decide, ?_⟩
  simp [isForwardNewmarkStep_iff]

/-- There exist distinct states on a nontrivial vector space satisfying
`GeneralizedAlphaScheme.IsBackwardNewmarkStep`. -/
theorem exists_isBackwardNewmarkStep :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : Nontrivial E)
      (p : GeneralizedAlphaScheme ℚ) (p_n dp_n ddp_n p_prev dp_prev ddp_prev : E),
      p_n ≠ p_prev ∧ p.IsBackwardNewmarkStep p_n dp_n ddp_n p_prev dp_prev ddp_prev := by
  refine ⟨ℚ × ℚ, inferInstance, inferInstance, inferInstance, averageAccelerationScheme 1,
    (0, 0), (1, 0), (0, 0), (-1, 0), (1, 0), (0, 0), by decide, ?_⟩
  simp [isBackwardNewmarkStep_iff]

/-- There exist distinct states on a nontrivial vector space that do not satisfy
`GeneralizedAlphaScheme.IsBackwardNewmarkStep`. -/
theorem exists_not_isBackwardNewmarkStep :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E) (_ : Nontrivial E)
      (p : GeneralizedAlphaScheme ℚ) (p_n dp_n ddp_n p_prev dp_prev ddp_prev : E),
      p_n ≠ p_prev ∧ ¬ p.IsBackwardNewmarkStep p_n dp_n ddp_n p_prev dp_prev ddp_prev := by
  refine ⟨ℚ × ℚ, inferInstance, inferInstance, inferInstance, averageAccelerationScheme 1,
    (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), by decide, ?_⟩
  simp [isBackwardNewmarkStep_iff]

end GeneralizedAlphaScheme

/-- Concrete $2 \times 2$ diagonal mass matrix $\mathbf{M}_0 = \mathrm{diag}(2, 1)$. -/
@[expose]
def coupledMassMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

/-- Definitional unfolding of `coupledMassMatrix`. -/
lemma coupledMassMatrix_def :
    coupledMassMatrix = Matrix.of fun | 0, 0 => 2 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- The $(0, 0)$-entry of `coupledMassMatrix` equals $2$. -/
@[simp, grind =] lemma coupledMassMatrix_zero_zero : coupledMassMatrix 0 0 = 2 := rfl

/-- The $(0, 1)$-entry of `coupledMassMatrix` equals $0$. -/
@[simp, grind =] lemma coupledMassMatrix_zero_one : coupledMassMatrix 0 1 = 0 := rfl

/-- The $(1, 0)$-entry of `coupledMassMatrix` equals $0$. -/
@[simp, grind =] lemma coupledMassMatrix_one_zero : coupledMassMatrix 1 0 = 0 := rfl

/-- The $(1, 1)$-entry of `coupledMassMatrix` equals $1$. -/
@[simp, grind =] lemma coupledMassMatrix_one_one : coupledMassMatrix 1 1 = 1 := rfl

/-- Concrete $2 \times 2$ identity viscous damping matrix $\mathbf{C}_0 = I_2$. -/
@[expose]
def coupledDampingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

/-- Definitional unfolding of `coupledDampingMatrix`. -/
lemma coupledDampingMatrix_def :
    coupledDampingMatrix = Matrix.of fun | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1 := rfl

/-- The $(0, 0)$-entry of `coupledDampingMatrix` equals $1$. -/
@[simp, grind =] lemma coupledDampingMatrix_zero_zero : coupledDampingMatrix 0 0 = 1 := rfl

/-- The $(0, 1)$-entry of `coupledDampingMatrix` equals $0$. -/
@[simp, grind =] lemma coupledDampingMatrix_zero_one : coupledDampingMatrix 0 1 = 0 := rfl

/-- The $(1, 0)$-entry of `coupledDampingMatrix` equals $0$. -/
@[simp, grind =] lemma coupledDampingMatrix_one_zero : coupledDampingMatrix 1 0 = 0 := rfl

/-- The $(1, 1)$-entry of `coupledDampingMatrix` equals $1$. -/
@[simp, grind =] lemma coupledDampingMatrix_one_one : coupledDampingMatrix 1 1 = 1 := rfl

/-- Concrete $2 \times 2$ coupled tridiagonal stiffness matrix
$\mathbf{K}_0 = \begin{psmallmatrix} 2 & -1 \\ -1 & 2 \end{psmallmatrix}$. -/
@[expose]
def coupledStiffnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2

/-- Definitional unfolding of `coupledStiffnessMatrix`. -/
lemma coupledStiffnessMatrix_def :
    coupledStiffnessMatrix = Matrix.of fun | 0, 0 => 2 | 0, 1 => -1 | 1, 0 => -1 | 1, 1 => 2 := rfl

/-- The $(0, 0)$-entry of `coupledStiffnessMatrix` equals $2$. -/
@[simp, grind =] lemma coupledStiffnessMatrix_zero_zero : coupledStiffnessMatrix 0 0 = 2 := rfl

/-- The $(0, 1)$-entry of `coupledStiffnessMatrix` equals $-1$. -/
@[simp, grind =] lemma coupledStiffnessMatrix_zero_one : coupledStiffnessMatrix 0 1 = -1 := rfl

/-- The $(1, 0)$-entry of `coupledStiffnessMatrix` equals $-1$. -/
@[simp, grind =] lemma coupledStiffnessMatrix_one_zero : coupledStiffnessMatrix 1 0 = -1 := rfl

/-- The $(1, 1)$-entry of `coupledStiffnessMatrix` equals $2$. -/
@[simp, grind =] lemma coupledStiffnessMatrix_one_one : coupledStiffnessMatrix 1 1 = 2 := rfl

/-- Symmetry of `coupledMassMatrix`. -/
theorem isSymm_coupledMassMatrix : coupledMassMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of `coupledDampingMatrix`. -/
theorem isSymm_coupledDampingMatrix : coupledDampingMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of `coupledStiffnessMatrix`. -/
theorem isSymm_coupledStiffnessMatrix : coupledStiffnessMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Strict positive definiteness of `coupledMassMatrix`. -/
theorem posDef_coupledMassMatrix : coupledMassMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_coupledMassMatrix) fun x hx ↦ ?_
  have hexp : star x ⬝ᵥ (coupledMassMatrix *ᵥ x) = 2 * (x 0) ^ 2 + (x 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    have hsq : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
    nlinarith
  · have hsq : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x 1)]

/-- Positive semidefiniteness of `coupledDampingMatrix`. -/
theorem posSemidef_coupledDampingMatrix : coupledDampingMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_coupledDampingMatrix) fun x ↦ ?_
  have hexp : star x ⬝ᵥ (coupledDampingMatrix *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]
  positivity

/-- Positive semidefiniteness of `coupledStiffnessMatrix`. -/
theorem posSemidef_coupledStiffnessMatrix : coupledStiffnessMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr isSymm_coupledStiffnessMatrix) fun x ↦ ?_
  have hexp : star x ⬝ᵥ (coupledStiffnessMatrix *ᵥ x) =
      (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
  rw [hexp]
  positivity

/-- For the Chung–Hulbert spectral scheme at $\rho_\infty = 1/2$ and $\Delta t = 1$, the
displacement-form effective mass matrix $\overline{\mathbf{M}}$ of the coupled two-degree-of-freedom
oscillator system $(\mathbf{M}_0, \mathbf{C}_0, \mathbf{K}_0)$ is strictly positive definite. -/
theorem posDef_effectiveMassMatrix_coupled :
    ((chungHulbertScheme (1 / 2 : ℝ) 1).effectiveMassMatrix
      coupledMassMatrix coupledDampingMatrix coupledStiffnessMatrix).PosDef :=
  GeneralizedAlphaScheme.posDef_effectiveMassMatrix
    (GeneralizedAlphaScheme.isAdmissible_chungHulbertScheme
      (by norm_num) (by norm_num) (by norm_num))
    posDef_coupledMassMatrix posSemidef_coupledDampingMatrix posSemidef_coupledStiffnessMatrix

/-- For the Chung–Hulbert spectral scheme at $\rho_\infty = 1/2$ and $\Delta t = 1$, the
acceleration-form effective matrix $\mathbf{M}^*$ of the coupled two-degree-of-freedom oscillator
system $(\mathbf{M}_0, \mathbf{C}_0, \mathbf{K}_0)$ is strictly positive definite. -/
theorem posDef_accelEffectiveMatrix_coupled :
    ((chungHulbertScheme (1 / 2 : ℝ) 1).accelEffectiveMatrix
      coupledMassMatrix coupledDampingMatrix coupledStiffnessMatrix).PosDef :=
  GeneralizedAlphaScheme.posDef_accelEffectiveMatrix
    (GeneralizedAlphaScheme.isAdmissible_chungHulbertScheme
      (by norm_num) (by norm_num) (by norm_num))
    posDef_coupledMassMatrix posSemidef_coupledDampingMatrix posSemidef_coupledStiffnessMatrix

end ConcreteRealizations
