module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Semi-Lagrangian Uniform Space-Time Grids, Scaled $\ell^2_{\Delta x}$ Norms, and Stencils

This module develops foundational infrastructure for one-dimensional uniform space-time grids,
dimensionless advection–diffusion parameters, scaled discrete $\ell^2_{\Delta x}$ norms on both
finite periodic grids (`Fin N → ℝ`) and infinite grids (`ℤ → ℝ`), discrete operator stability
and monotonicity predicates, standard centered finite-difference stencils, the two-level
$\theta$-method, and discrete periodic flux conservation.

## Main declarations

- **Uniform grids & dimensionless parameters**: `uniformGridNode`, `uniformTimeNode`,
  `sampleUniformGrid`, `IsAdmissibleTimeStepIndex`, `gridCellIndex`, `gridLocalCoord`,
  `gridLocalCoord_mem_Ico`, `uniformGridNode_add_localCoord`, `gridCellIndex_add_intCast_mul`,
  `gridLocalCoord_add_intCast_mul`, `courantNumber`, `parabolicStabilityParam`, `pecletNumber`,
  `meshPecletNumber`, `abs_courantNumber_div_two_mul_parabolicStabilityParam`,
  `abs_courantNumber_div_four_mul_parabolicStabilityParam`.
- **Scaled discrete $\ell^2_{\Delta x}$ norms**: `periodicGridL2NormSq`, `periodicGridL2Norm`,
  `gridL2NormSq`, `gridL2Norm`, `summable_sq_add`, `summable_sq_smul`, `summable_sq_shift`,
  `gridL2NormSq_shift`, `gridL2Norm_shift`, `periodicGridL2Norm_nonneg`,
  `sq_periodicGridL2Norm`, `periodicGridL2Norm_eq_sqrt_mul`, `periodicGridL2Norm_smul`,
  `periodicGridL2Norm_add_le`, `periodicGridL2Norm_convexComb_le`, `gridL2Norm_nonneg`,
  `sq_gridL2Norm`, `gridL2Norm_eq_sqrt_mul`, `gridL2Norm_smul`, `gridL2Norm_add_le`,
  `gridL2Norm_convexComb_le`.
- **Operator stability & monotonicity**: `IsPeriodicL2NonExpansive`, `IsPeriodicL2Isometry`,
  `IsPeriodicL2QuasiNonExpansive`, `IsMonotoneGridOperator`,
  `isPeriodicL2NonExpansive_convexComb`, `isPeriodicL2QuasiNonExpansive_convexComb`,
  `isMonotoneGridOperator_convexComb`, `isPeriodicL2NonExpansive_iterate`,
  `isPeriodicL2Isometry_iterate`,
  `periodicGridL2Norm_iterate_le_pow_of_isPeriodicL2QuasiNonExpansive`,
  `periodicGridL2Norm_iterate_le_exp_of_isPeriodicL2QuasiNonExpansive`,
  `isMonotoneGridOperator_iterate`, plus `[Nontrivial]` positive and negative witnesses.
- **Finite-difference stencils, $\theta$-method & periodic flux conservation**:
  `centeredAdvectionDiff4`, `centeredDiffusionDiff2`, `thetaMethodResidual`,
  `IsSecondOrderThetaWeight`, `explicitCenterWeight`, `centeredAdvectionDiff4_poly4_exact`,
  `centeredAdvectionDiff4_poly3_exact`, `centeredDiffusionDiff2_cubic_eq`,
  `centeredDiffusionDiff2_quadratic_eq`, `centeredDiffusionDiff2_add_succ`,
  `isSecondOrderThetaWeight_iff_eq_half`, `explicitCenterWeight_nonneg_iff`,
  `sum_periodicFluxDiff_eq_zero`.
-/

@[expose] public section

noncomputable section

namespace NumericalAnalysis

section UniformGridsAndNumbers

/-- Spatial node $x_i = i\,\Delta x$ on a uniform 1D grid of spacing $\Delta x$. -/
def uniformGridNode (dx : ℝ) (i : ℤ) : ℝ := (i : ℝ) * dx

lemma uniformGridNode_def (dx : ℝ) : uniformGridNode dx = fun i : ℤ ↦ (i : ℝ) * dx := rfl

@[simp, grind =] lemma uniformGridNode_apply (dx : ℝ) (i : ℤ) :
    uniformGridNode dx i = (i : ℝ) * dx := rfl

lemma uniformGridNode_add (dx : ℝ) (i k : ℤ) :
    uniformGridNode dx (i + k) = uniformGridNode dx i + (k : ℝ) * dx := by
  simp only [uniformGridNode_apply, Int.cast_add]; ring

lemma uniformGridNode_sub (dx : ℝ) (i k : ℤ) :
    uniformGridNode dx (i - k) = uniformGridNode dx i - (k : ℝ) * dx := by
  simp only [uniformGridNode_apply, Int.cast_sub]; ring

/-- When `dx ≠ 0`, `uniformGridNode dx` is injective. -/
theorem uniformGridNode_injective {dx : ℝ} (hdx : dx ≠ 0) :
    Function.Injective (uniformGridNode dx) := by
  intro i j hij; simp only [uniformGridNode_apply] at hij
  exact Int.cast_injective (mul_right_cancel₀ hdx hij)

/-- Temporal node $t_n = n\,\Delta t$ on a uniform time grid of step size $\Delta t$. -/
def uniformTimeNode (dt : ℝ) (n : ℕ) : ℝ := (n : ℝ) * dt

lemma uniformTimeNode_def (dt : ℝ) : uniformTimeNode dt = fun n : ℕ ↦ (n : ℝ) * dt := rfl

@[simp, grind =] lemma uniformTimeNode_apply (dt : ℝ) (n : ℕ) :
    uniformTimeNode dt n = (n : ℝ) * dt := rfl

lemma uniformTimeNode_succ (dt : ℝ) (n : ℕ) :
    uniformTimeNode dt (n + 1) = uniformTimeNode dt n + dt := by
  simp only [uniformTimeNode_apply, Nat.cast_add, Nat.cast_one]; ring

lemma uniformTimeNode_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ) : 0 ≤ uniformTimeNode dt n :=
  mul_nonneg (Nat.cast_nonneg n) hdt

/-- Nodal sampling of a scalar function `w : ℝ → ℝ` on the uniform spatial grid `x_i = i Δx`. -/
def sampleUniformGrid (dx : ℝ) (w : ℝ → ℝ) : ℤ → ℝ := fun i ↦ w (uniformGridNode dx i)

lemma sampleUniformGrid_def (dx : ℝ) (w : ℝ → ℝ) :
    sampleUniformGrid dx w = fun i ↦ w (uniformGridNode dx i) := rfl

@[simp, grind =] lemma sampleUniformGrid_apply (dx : ℝ) (w : ℝ → ℝ) (i : ℤ) :
    sampleUniformGrid dx w i = w (uniformGridNode dx i) := rfl

/-- Admissibility of time-step index `n` on `[0, T]` with time step `dt`:
`0 < dt`, `0 ≤ T`, and `n * dt ≤ T`. -/
def IsAdmissibleTimeStepIndex (dt T : ℝ) (n : ℕ) : Prop :=
  0 < dt ∧ 0 ≤ T ∧ (n : ℝ) * dt ≤ T

lemma isAdmissibleTimeStepIndex_def (dt T : ℝ) (n : ℕ) :
    IsAdmissibleTimeStepIndex dt T n = (0 < dt ∧ 0 ≤ T ∧ (n : ℝ) * dt ≤ T) := rfl

@[simp, grind =] lemma isAdmissibleTimeStepIndex_iff (dt T : ℝ) (n : ℕ) :
    IsAdmissibleTimeStepIndex dt T n ↔ 0 < dt ∧ 0 ≤ T ∧ (n : ℝ) * dt ≤ T := Iff.rfl

/-- Every admissible time-step index `n` maps to a time node inside `[0, T]`. -/
theorem uniformTimeNode_mem_Icc_of_isAdmissibleTimeStepIndex {dt T : ℝ} {n : ℕ}
    (h : IsAdmissibleTimeStepIndex dt T n) : uniformTimeNode dt n ∈ Set.Icc 0 T :=
  ⟨uniformTimeNode_nonneg h.1.le n, h.2.2⟩

/-- For `0 < dt` and `0 ≤ T`, `IsAdmissibleTimeStepIndex dt T n` holds iff `n ≤ T / dt`. -/
theorem isAdmissibleTimeStepIndex_iff_natCast_le_div {dt T : ℝ} (hdt : 0 < dt) (hT : 0 ≤ T)
    (n : ℕ) : IsAdmissibleTimeStepIndex dt T n ↔ (n : ℝ) ≤ T / dt := by
  simp only [isAdmissibleTimeStepIndex_iff, hdt, hT, true_and, le_div_iff₀ hdt]

/-- Positive witness for `IsAdmissibleTimeStepIndex`. -/
theorem isAdmissibleTimeStepIndex_witness : IsAdmissibleTimeStepIndex (1 / 2) 1 2 :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- Negative witness for `IsAdmissibleTimeStepIndex`. -/
theorem not_isAdmissibleTimeStepIndex_witness : ¬ IsAdmissibleTimeStepIndex (1 / 2) 1 3 := by
  intro h; norm_num [isAdmissibleTimeStepIndex_iff] at h

/-- Cell index `⌊x / dx⌋` locating `x` on the uniform grid of step `dx`. -/
def gridCellIndex (dx x : ℝ) : ℤ := ⌊x / dx⌋

lemma gridCellIndex_def : gridCellIndex = fun dx x ↦ ⌊x / dx⌋ := rfl

@[simp, grind =] lemma gridCellIndex_apply (dx x : ℝ) : gridCellIndex dx x = ⌊x / dx⌋ := rfl

/-- Normalized local coordinate `x / dx - ⌊x / dx⌋` within the grid cell `[x_i, x_{i+1})`. -/
def gridLocalCoord (dx x : ℝ) : ℝ := x / dx - (gridCellIndex dx x : ℝ)

lemma gridLocalCoord_def :
    gridLocalCoord = fun dx x ↦ x / dx - (gridCellIndex dx x : ℝ) := rfl

@[simp, grind =] lemma gridLocalCoord_apply (dx x : ℝ) :
    gridLocalCoord dx x = x / dx - (gridCellIndex dx x : ℝ) := rfl

/-- The normalized local coordinate `gridLocalCoord dx x` always lies in `[0, 1)`. -/
theorem gridLocalCoord_mem_Ico (dx x : ℝ) :
    0 ≤ gridLocalCoord dx x ∧ gridLocalCoord dx x < 1 := by
  simp only [gridLocalCoord_apply, gridCellIndex_apply]
  exact ⟨sub_nonneg.mpr (Int.floor_le (x / dx)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩

/-- Decomposition `x = x_i + θ * Δx` of any point `x : ℝ` when `dx ≠ 0`. -/
theorem uniformGridNode_add_localCoord {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) :
    x = uniformGridNode dx (gridCellIndex dx x) + gridLocalCoord dx x * dx := by
  simp only [uniformGridNode_apply, gridLocalCoord_apply]; field_simp; ring

/-- Shifting `x` by `k * dx` (`dx ≠ 0`) shifts `gridCellIndex dx` by `k`. -/
theorem gridCellIndex_add_intCast_mul {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) (k : ℤ) :
    gridCellIndex dx (x + (k : ℝ) * dx) = gridCellIndex dx x + k := by
  simp only [gridCellIndex_apply]; rw [add_div, mul_div_cancel_right₀ _ hdx, Int.floor_add_intCast]

/-- Shifting `x` by `k * dx` (`dx ≠ 0`) leaves `gridLocalCoord dx` invariant. -/
theorem gridLocalCoord_add_intCast_mul {dx : ℝ} (hdx : dx ≠ 0) (x : ℝ) (k : ℤ) :
    gridLocalCoord dx (x + (k : ℝ) * dx) = gridLocalCoord dx x := by
  simp only [gridLocalCoord_apply, gridCellIndex_add_intCast_mul hdx]
  rw [add_div, mul_div_cancel_right₀ _ hdx, Int.cast_add]; ring

/-- Advective Courant number $C = a\,\Delta t / \Delta x$. -/
def courantNumber (a dt dx : ℝ) : ℝ := a * dt / dx

lemma courantNumber_def : courantNumber = fun a dt dx ↦ a * dt / dx := rfl

@[simp, grind =] lemma courantNumber_apply (a dt dx : ℝ) :
    courantNumber a dt dx = a * dt / dx := rfl

/-- Parabolic stability parameter $\mu = \nu\,\Delta t / (2\,\Delta x^2)$. -/
def parabolicStabilityParam (ν dt dx : ℝ) : ℝ := ν * dt / (2 * dx ^ 2)

lemma parabolicStabilityParam_def :
    parabolicStabilityParam = fun ν dt dx ↦ ν * dt / (2 * dx ^ 2) := rfl

@[simp, grind =] lemma parabolicStabilityParam_apply (ν dt dx : ℝ) :
    parabolicStabilityParam ν dt dx = ν * dt / (2 * dx ^ 2) := rfl

/-- Macroscopic Péclet number $\mathrm{Pe} = |a|\,L / \nu$. -/
def pecletNumber (a L ν : ℝ) : ℝ := |a| * L / ν

lemma pecletNumber_def : pecletNumber = fun a L ν ↦ |a| * L / ν := rfl

@[simp, grind =] lemma pecletNumber_apply (a L ν : ℝ) : pecletNumber a L ν = |a| * L / ν := rfl

/-- Half-cell mesh Péclet number $\mathrm{Pe}_{\Delta x} = |a|\,\Delta x / (2\,\nu)$. -/
def meshPecletNumber (a dx ν : ℝ) : ℝ := |a| * dx / (2 * ν)

lemma meshPecletNumber_def : meshPecletNumber = fun a dx ν ↦ |a| * dx / (2 * ν) := rfl

@[simp, grind =] lemma meshPecletNumber_apply (a dx ν : ℝ) :
    meshPecletNumber a dx ν = |a| * dx / (2 * ν) := rfl

/-- Ratio $|C| / (2\mu)$ expressed via `meshPecletNumber` when `ν > 0`, `dt > 0`, and `dx ≠ 0`:
since $\mu = \nu \Delta t / (2 \Delta x^2)$ and $\mathrm{Pe}_{\Delta x} = |a| \Delta x / (2 \nu)$,
$|C| / (2\mu) = |a|\,|\Delta x| / \nu = 2\,\mathrm{Pe}_{|\Delta x|}$. -/
theorem abs_courantNumber_div_two_mul_parabolicStabilityParam (a : ℝ) {ν dt dx : ℝ}
    (hν : 0 < ν) (hdt : 0 < dt) (hdx : dx ≠ 0) :
    |courantNumber a dt dx| / (2 * parabolicStabilityParam ν dt dx) =
      2 * meshPecletNumber a |dx| ν := by
  simp only [courantNumber_apply, parabolicStabilityParam_apply, meshPecletNumber_apply]
  rw [abs_div, abs_mul, abs_of_pos hdt, ← sq_abs dx]
  have hν_ne := hν.ne'; have hdt_ne := hdt.ne'; have habs_ne := abs_ne_zero.mpr hdx; field_simp

/-- For `ν > 0`, `dt > 0`, and `dx > 0`, `|C| / (4 μ) = meshPecletNumber a dx ν`. -/
theorem abs_courantNumber_div_four_mul_parabolicStabilityParam (a : ℝ) {ν dt dx : ℝ}
    (hν : 0 < ν) (hdt : 0 < dt) (hdx : 0 < dx) :
    |courantNumber a dt dx| / (4 * parabolicStabilityParam ν dt dx) =
      meshPecletNumber a dx ν := by
  simp only [courantNumber_apply, parabolicStabilityParam_apply, meshPecletNumber_apply]
  rw [abs_div, abs_mul, abs_of_pos hdt, abs_of_pos hdx]
  have hν_ne := hν.ne'; have hdt_ne := hdt.ne'; have hdx_ne := hdx.ne'; field_simp; ring

/-- For `ν > 0`, `dt > 0`, and `dx > 0`, `|C| / (2 μ)` equals `pecletNumber a dx ν`. -/
theorem abs_courantNumber_div_two_mul_parabolicStabilityParam_eq_pecletNumber (a : ℝ)
    {ν dt dx : ℝ} (hν : 0 < ν) (hdt : 0 < dt) (hdx : 0 < dx) :
    |courantNumber a dt dx| / (2 * parabolicStabilityParam ν dt dx) = pecletNumber a dx ν := by
  rw [abs_courantNumber_div_two_mul_parabolicStabilityParam a hν hdt hdx.ne', abs_of_pos hdx]
  simp only [meshPecletNumber_apply, pecletNumber_apply]; ring

end UniformGridsAndNumbers

section DiscreteGridL2Norms

private lemma le_mul_of_sq_le_mul_sq {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsq : a ^ 2 ≤ b ^ 2 * c ^ 2) : a ≤ b * c :=
  (abs_le_of_sq_le_sq' (hsq.trans_eq (mul_pow b c 2).symm) (mul_nonneg hb hc)).2

/-- Squared scaled discrete $\ell^2_{\Delta x}$ norm $\Delta x \sum_{j=0}^{N-1} W_j^2$ on
`Fin N → ℝ`. -/
def periodicGridL2NormSq (dx : ℝ) {N : ℕ} (W : Fin N → ℝ) : ℝ := dx * ∑ j : Fin N, (W j) ^ 2

lemma periodicGridL2NormSq_def (dx : ℝ) (N : ℕ) :
    periodicGridL2NormSq dx (N := N) = fun W : Fin N → ℝ ↦ dx * ∑ j : Fin N, (W j) ^ 2 := rfl

@[simp, grind =] lemma periodicGridL2NormSq_apply (dx : ℝ) {N : ℕ} (W : Fin N → ℝ) :
    periodicGridL2NormSq dx W = dx * ∑ j : Fin N, (W j) ^ 2 := rfl

lemma periodicGridL2NormSq_zero (dx : ℝ) (N : ℕ) :
    periodicGridL2NormSq dx (0 : Fin N → ℝ) = 0 := by simp

lemma periodicGridL2NormSq_nonneg {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (W : Fin N → ℝ) :
    0 ≤ periodicGridL2NormSq dx W := mul_nonneg hdx (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma periodicGridL2NormSq_smul (dx c : ℝ) {N : ℕ} (W : Fin N → ℝ) :
    periodicGridL2NormSq dx (c • W) = c ^ 2 * periodicGridL2NormSq dx W := by
  simp only [periodicGridL2NormSq_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  ring

lemma periodicGridL2NormSq_equiv (dx : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) (W : Fin N → ℝ) :
    periodicGridL2NormSq dx (W ∘ σ) = periodicGridL2NormSq dx W := by
  rw [periodicGridL2NormSq_apply, periodicGridL2NormSq_apply]
  congr 1; exact Equiv.sum_comp σ (fun j ↦ (W j) ^ 2)

/-- Scaled discrete $\ell^2_{\Delta x}$ norm on `Fin N → ℝ`. -/
def periodicGridL2Norm (dx : ℝ) {N : ℕ} (W : Fin N → ℝ) : ℝ :=
  Real.sqrt (periodicGridL2NormSq dx W)

lemma periodicGridL2Norm_def (dx : ℝ) (N : ℕ) :
    periodicGridL2Norm dx (N := N) =
      fun W : Fin N → ℝ ↦ Real.sqrt (periodicGridL2NormSq dx W) := rfl

@[simp, grind =] lemma periodicGridL2Norm_apply (dx : ℝ) {N : ℕ} (W : Fin N → ℝ) :
    periodicGridL2Norm dx W = Real.sqrt (periodicGridL2NormSq dx W) := rfl

lemma periodicGridL2Norm_zero (dx : ℝ) (N : ℕ) :
    periodicGridL2Norm dx (0 : Fin N → ℝ) = 0 := by simp

/-- Nonnegativity of `periodicGridL2Norm`. -/
theorem periodicGridL2Norm_nonneg (dx : ℝ) {N : ℕ} (W : Fin N → ℝ) :
    0 ≤ periodicGridL2Norm dx W := Real.sqrt_nonneg _

/-- For `0 ≤ dx`, `(periodicGridL2Norm dx W) ^ 2 = periodicGridL2NormSq dx W`. -/
theorem sq_periodicGridL2Norm {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (W : Fin N → ℝ) :
    periodicGridL2Norm dx W ^ 2 = periodicGridL2NormSq dx W :=
  Real.sq_sqrt (periodicGridL2NormSq_nonneg hdx W)

/-- Scaling relation `‖W‖_{ℓ²_{Δx}} = √Δx · ‖W‖_{ℓ²}` for `0 ≤ dx` on periodic grids. -/
theorem periodicGridL2Norm_eq_sqrt_mul {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (W : Fin N → ℝ) :
    periodicGridL2Norm dx W = Real.sqrt dx * periodicGridL2Norm 1 W := by
  rw [periodicGridL2Norm_apply, periodicGridL2Norm_apply, periodicGridL2NormSq_apply,
    periodicGridL2NormSq_apply, one_mul, Real.sqrt_mul hdx]

/-- Absolute homogeneity of `periodicGridL2Norm` under scalar multiplication. -/
theorem periodicGridL2Norm_smul (dx c : ℝ) {N : ℕ} (W : Fin N → ℝ) :
    periodicGridL2Norm dx (c • W) = |c| * periodicGridL2Norm dx W := by
  rw [periodicGridL2Norm_apply, periodicGridL2NormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, periodicGridL2Norm_apply]

/-- Invariance of `periodicGridL2Norm` under permutations of `Fin N`. -/
theorem periodicGridL2Norm_equiv (dx : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) (W : Fin N → ℝ) :
    periodicGridL2Norm dx (W ∘ σ) = periodicGridL2Norm dx W := by
  rw [periodicGridL2Norm_apply, periodicGridL2NormSq_equiv, periodicGridL2Norm_apply]

/-- Triangle inequality for `periodicGridL2Norm` when `0 ≤ dx`. -/
theorem periodicGridL2Norm_add_le {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (U V : Fin N → ℝ) :
    periodicGridL2Norm dx (U + V) ≤ periodicGridL2Norm dx U + periodicGridL2Norm dx V := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ U V
  have hcross_sq : (dx * ∑ j : Fin N, U j * V j) ^ 2 ≤
      periodicGridL2Norm dx U ^ 2 * periodicGridL2Norm dx V ^ 2 := by
    rw [sq_periodicGridL2Norm hdx, sq_periodicGridL2Norm hdx, periodicGridL2NormSq_apply,
      periodicGridL2NormSq_apply, mul_pow]
    calc
      dx ^ 2 * (∑ j : Fin N, U j * V j) ^ 2
        ≤ dx ^ 2 * ((∑ j : Fin N, (U j) ^ 2) * (∑ j : Fin N, (V j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg dx)
      _ = (dx * ∑ j : Fin N, (U j) ^ 2) * (dx * ∑ j : Fin N, (V j) ^ 2) := by ring
  have hcross := le_mul_of_sq_le_mul_sq
    (periodicGridL2Norm_nonneg dx U) (periodicGridL2Norm_nonneg dx V) hcross_sq
  have hsum : ∑ j : Fin N, ((U + V) j) ^ 2 =
      (∑ j : Fin N, (U j) ^ 2) + 2 * (∑ j : Fin N, U j * V j) + (∑ j : Fin N, (V j) ^ 2) := by
    simp_rw [Pi.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hsq : periodicGridL2NormSq dx (U + V) ≤
      (periodicGridL2Norm dx U + periodicGridL2Norm dx V) ^ 2 := by
    rw [periodicGridL2NormSq_apply, hsum, add_sq, sq_periodicGridL2Norm hdx,
      sq_periodicGridL2Norm hdx, periodicGridL2NormSq_apply, periodicGridL2NormSq_apply]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (periodicGridL2Norm_nonneg dx U) (periodicGridL2Norm_nonneg dx V)))

/-- Linear/convex-combination norm bound `‖a • U + b • V‖₂ ≤ |a| ‖U‖₂ + |b| ‖V‖₂`
for `periodicGridL2Norm` when `0 ≤ dx`. -/
theorem periodicGridL2Norm_convexComb_le {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ} (a b : ℝ)
    (U V : Fin N → ℝ) :
    periodicGridL2Norm dx (a • U + b • V) ≤
      |a| * periodicGridL2Norm dx U + |b| * periodicGridL2Norm dx V :=
  (periodicGridL2Norm_add_le hdx (a • U) (b • V)).trans_eq
    (by rw [periodicGridL2Norm_smul, periodicGridL2Norm_smul])

/-- Squared scaled discrete $\ell^2_{\Delta x}$ norm $\Delta x \sum_{j \in \mathbb{Z}} W_j^2$ on
`ℤ → ℝ`. -/
def gridL2NormSq (dx : ℝ) (W : ℤ → ℝ) : ℝ := dx * ∑' j : ℤ, (W j) ^ 2

lemma gridL2NormSq_def (dx : ℝ) :
    gridL2NormSq dx = fun W : ℤ → ℝ ↦ dx * ∑' j : ℤ, (W j) ^ 2 := rfl

@[simp, grind =] lemma gridL2NormSq_apply (dx : ℝ) (W : ℤ → ℝ) :
    gridL2NormSq dx W = dx * ∑' j : ℤ, (W j) ^ 2 := rfl

lemma gridL2NormSq_zero (dx : ℝ) : gridL2NormSq dx (0 : ℤ → ℝ) = 0 := by simp

lemma gridL2NormSq_nonneg {dx : ℝ} (hdx : 0 ≤ dx) (W : ℤ → ℝ) : 0 ≤ gridL2NormSq dx W :=
  mul_nonneg hdx (tsum_nonneg fun _ ↦ sq_nonneg _)

/-- Scaled discrete $\ell^2_{\Delta x}$ norm on `ℤ → ℝ`. -/
def gridL2Norm (dx : ℝ) (W : ℤ → ℝ) : ℝ := Real.sqrt (gridL2NormSq dx W)

lemma gridL2Norm_def (dx : ℝ) :
    gridL2Norm dx = fun W : ℤ → ℝ ↦ Real.sqrt (gridL2NormSq dx W) := rfl

@[simp, grind =] lemma gridL2Norm_apply (dx : ℝ) (W : ℤ → ℝ) :
    gridL2Norm dx W = Real.sqrt (gridL2NormSq dx W) := rfl

lemma gridL2Norm_zero (dx : ℝ) : gridL2Norm dx (0 : ℤ → ℝ) = 0 := by simp

/-- Closure of square-summability on `ℤ` under addition. -/
theorem summable_sq_add {U V : ℤ → ℝ} (hU : Summable (fun j : ℤ ↦ (U j) ^ 2))
    (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    Summable (fun j : ℤ ↦ ((U + V) j) ^ 2) := by
  refine ((hU.mul_left 2).add (hV.mul_left 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun j ↦ ?_
  simp only [Pi.add_apply]; nlinarith [sq_nonneg (U j - V j)]

/-- Closure of square-summability on `ℤ` under scalar multiplication. -/
theorem summable_sq_smul (c : ℝ) {U : ℤ → ℝ} (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) :
    Summable (fun j : ℤ ↦ ((c • U) j) ^ 2) := by
  have hfun : (fun j : ℤ ↦ ((c • U) j) ^ 2) = fun j : ℤ ↦ c ^ 2 * (U j) ^ 2 := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hfun]; exact hU.mul_left (c ^ 2)

/-- Closure of square-summability on `ℤ` under linear combinations `a • U + b • V`. -/
theorem summable_sq_linearComb (a b : ℝ) {U V : ℤ → ℝ}
    (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    Summable (fun j : ℤ ↦ ((a • U + b • V) j) ^ 2) :=
  summable_sq_add (summable_sq_smul a hU) (summable_sq_smul b hV)

/-- Equivalence of square-summability under integer grid translation `j ↦ j + k`. -/
theorem summable_sq_shift (W : ℤ → ℝ) (k : ℤ) :
    Summable (fun j : ℤ ↦ (W (j + k)) ^ 2) ↔ Summable (fun j : ℤ ↦ (W j) ^ 2) :=
  (Equiv.addRight k).summable_iff (f := fun j : ℤ ↦ (W j) ^ 2)

/-- Shift-invariance of `gridL2NormSq` under integer grid translation `j ↦ j + k`. -/
theorem gridL2NormSq_shift (dx : ℝ) (W : ℤ → ℝ) (k : ℤ) :
    gridL2NormSq dx (fun j ↦ W (j + k)) = gridL2NormSq dx W := by
  simp only [gridL2NormSq_apply]; congr 1; exact (Equiv.addRight k).tsum_eq (fun j ↦ (W j) ^ 2)

/-- Shift-invariance of `gridL2Norm` under integer grid translation `j ↦ j + k`. -/
theorem gridL2Norm_shift (dx : ℝ) (W : ℤ → ℝ) (k : ℤ) :
    gridL2Norm dx (fun j ↦ W (j + k)) = gridL2Norm dx W := by
  rw [gridL2Norm_apply, gridL2NormSq_shift, gridL2Norm_apply]

/-- Nonnegativity of `gridL2Norm`. -/
theorem gridL2Norm_nonneg (dx : ℝ) (W : ℤ → ℝ) : 0 ≤ gridL2Norm dx W := Real.sqrt_nonneg _

/-- For `0 ≤ dx`, `(gridL2Norm dx W) ^ 2 = gridL2NormSq dx W`. -/
theorem sq_gridL2Norm {dx : ℝ} (hdx : 0 ≤ dx) (W : ℤ → ℝ) :
    gridL2Norm dx W ^ 2 = gridL2NormSq dx W := Real.sq_sqrt (gridL2NormSq_nonneg hdx W)

/-- Scaling relation `‖W‖_{ℓ²_{Δx}} = √Δx · ‖W‖_{ℓ²}` for `0 ≤ dx` on infinite grids. -/
theorem gridL2Norm_eq_sqrt_mul {dx : ℝ} (hdx : 0 ≤ dx) (W : ℤ → ℝ) :
    gridL2Norm dx W = Real.sqrt dx * gridL2Norm 1 W := by
  rw [gridL2Norm_apply, gridL2Norm_apply, gridL2NormSq_apply, gridL2NormSq_apply, one_mul,
    Real.sqrt_mul hdx]

lemma gridL2NormSq_smul (dx c : ℝ) (W : ℤ → ℝ) :
    gridL2NormSq dx (c • W) = c ^ 2 * gridL2NormSq dx W := by
  simp only [gridL2NormSq_apply, Pi.smul_apply, smul_eq_mul, mul_pow, tsum_mul_left]; ring

/-- Absolute homogeneity of `gridL2Norm` under scalar multiplication. -/
theorem gridL2Norm_smul (dx c : ℝ) (W : ℤ → ℝ) :
    gridL2Norm dx (c • W) = |c| * gridL2Norm dx W := by
  rw [gridL2Norm_apply, gridL2NormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, gridL2Norm_apply]

private lemma summable_mul_of_summable_sq {U V : ℤ → ℝ}
    (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    Summable (fun j : ℤ ↦ U j * V j) := by
  have hadd := (((summable_sq_add hU hV).sub hU).sub hV).div_const 2
  refine hadd.congr fun j ↦ ?_; simp only [Pi.add_apply]; ring

private lemma tsum_mul_sq_le_tsum_sq_mul_tsum_sq {U V : ℤ → ℝ}
    (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) (hV : Summable (fun j : ℤ ↦ (V j) ^ 2))
    (hUV : Summable (fun j : ℤ ↦ U j * V j)) :
    (∑' j : ℤ, U j * V j) ^ 2 ≤ (∑' j : ℤ, (U j) ^ 2) * (∑' j : ℤ, (V j) ^ 2) := by
  have h1 : Filter.Tendsto (fun s : Finset ℤ ↦ (∑ j ∈ s, U j * V j) ^ 2)
      Filter.atTop (nhds ((∑' j : ℤ, U j * V j) ^ 2)) :=
    ((continuous_pow 2).tendsto _).comp hUV.hasSum
  have h2 : Filter.Tendsto
      (fun s : Finset ℤ ↦ (∑ j ∈ s, (U j) ^ 2) * (∑ j ∈ s, (V j) ^ 2))
      Filter.atTop (nhds ((∑' j : ℤ, (U j) ^ 2) * (∑' j : ℤ, (V j) ^ 2))) :=
    Filter.Tendsto.mul hU.hasSum hV.hasSum
  exact le_of_tendsto_of_tendsto' h1 h2 fun s ↦ Finset.sum_mul_sq_le_sq_mul_sq s U V

/-- Triangle inequality for `gridL2Norm` on `ℤ → ℝ` under `0 ≤ dx` and explicit `Summable`
hypotheses for `(U j)^2` and `(V j)^2`. -/
theorem gridL2Norm_add_le {dx : ℝ} (hdx : 0 ≤ dx) {U V : ℤ → ℝ}
    (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    gridL2Norm dx (U + V) ≤ gridL2Norm dx U + gridL2Norm dx V := by
  have hUV := summable_mul_of_summable_sq hU hV
  have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq hU hV hUV
  have hcross_sq : (dx * ∑' j : ℤ, U j * V j) ^ 2 ≤
      gridL2Norm dx U ^ 2 * gridL2Norm dx V ^ 2 := by
    rw [sq_gridL2Norm hdx, sq_gridL2Norm hdx, gridL2NormSq_apply, gridL2NormSq_apply, mul_pow]
    calc
      dx ^ 2 * (∑' j : ℤ, U j * V j) ^ 2
        ≤ dx ^ 2 * ((∑' j : ℤ, (U j) ^ 2) * (∑' j : ℤ, (V j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg dx)
      _ = (dx * ∑' j : ℤ, (U j) ^ 2) * (dx * ∑' j : ℤ, (V j) ^ 2) := by ring
  have hcross := le_mul_of_sq_le_mul_sq
    (gridL2Norm_nonneg dx U) (gridL2Norm_nonneg dx V) hcross_sq
  have hsum : ∑' j : ℤ, (U j + V j) ^ 2 =
      (∑' j : ℤ, (U j) ^ 2) + 2 * (∑' j : ℤ, U j * V j) + (∑' j : ℤ, (V j) ^ 2) := by
    have h2 : (fun j : ℤ ↦ (U j + V j) ^ 2) =
        fun j : ℤ ↦ (U j) ^ 2 + 2 * (U j * V j) + (V j) ^ 2 := by ext j; ring
    rw [h2, (hU.add (hUV.mul_left 2)).tsum_add hV, hU.tsum_add (hUV.mul_left 2), tsum_mul_left]
  have hsq : gridL2NormSq dx (U + V) ≤ (gridL2Norm dx U + gridL2Norm dx V) ^ 2 := by
    rw [gridL2NormSq_apply]; simp only [Pi.add_apply]; rw [hsum, add_sq, sq_gridL2Norm hdx,
      sq_gridL2Norm hdx, gridL2NormSq_apply, gridL2NormSq_apply]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq
    (Real.sqrt_sq (add_nonneg (gridL2Norm_nonneg dx U) (gridL2Norm_nonneg dx V)))

/-- Linear/convex-combination norm bound `‖a • U + b • V‖₂ ≤ |a| ‖U‖₂ + |b| ‖V‖₂`
for `gridL2Norm` under `0 ≤ dx` and explicit `Summable` hypotheses. -/
theorem gridL2Norm_convexComb_le {dx : ℝ} (hdx : 0 ≤ dx) (a b : ℝ) {U V : ℤ → ℝ}
    (hU : Summable (fun j : ℤ ↦ (U j) ^ 2)) (hV : Summable (fun j : ℤ ↦ (V j) ^ 2)) :
    gridL2Norm dx (a • U + b • V) ≤ |a| * gridL2Norm dx U + |b| * gridL2Norm dx V :=
  (gridL2Norm_add_le hdx (summable_sq_smul a hU) (summable_sq_smul b hV)).trans_eq
    (by rw [gridL2Norm_smul, gridL2Norm_smul])

/-- Positive summability witness on `ℤ → ℝ`: the Kronecker delta at `0` has `gridL2Norm 1 = 1`. -/
theorem gridL2Norm_single_zero :
    Summable (fun j : ℤ ↦ ((if j = 0 then (1 : ℝ) else 0) ^ 2)) ∧
      gridL2Norm 1 (fun j : ℤ ↦ if j = 0 then (1 : ℝ) else 0) = 1 := by
  refine ⟨summable_of_ne_finset_zero (s := {0}) fun j hj ↦ ?_, ?_⟩
  · rw [Finset.mem_singleton] at hj; simp [hj]
  · rw [gridL2Norm_apply, gridL2NormSq_apply, one_mul, tsum_eq_single (0 : ℤ)]
    · norm_num
    · intro j hj; simp [hj]

/-- Negative summability witness on `ℤ → ℝ`: the constant sequence `1` is not square-summable. -/
theorem not_summable_sq_const_one : ¬ Summable (fun _ : ℤ ↦ ((1 : ℝ) ^ 2)) := by
  intro h
  have h1 : Summable (fun _ : ℤ ↦ (1 : ℝ)) := by simpa using h
  have hnat : Summable (fun _ : ℕ ↦ (1 : ℝ)) := h1.comp_injective Int.ofNat_injective
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnat.tendsto_atTop_zero)

end DiscreteGridL2Norms

section OperatorStabilityAndMonotonicity

/-- Non-expansiveness of a periodic grid operator `B` in `periodicGridL2Norm dx`. -/
def IsPeriodicL2NonExpansive (dx : ℝ) {N : ℕ} (B : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) ≤ periodicGridL2Norm dx W

lemma isPeriodicL2NonExpansive_def (dx : ℝ) {N : ℕ} (B : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPeriodicL2NonExpansive dx B =
      (∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) ≤ periodicGridL2Norm dx W) := rfl

@[simp, grind =] lemma isPeriodicL2NonExpansive_iff (dx : ℝ) {N : ℕ}
    (B : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPeriodicL2NonExpansive dx B ↔
      ∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) ≤ periodicGridL2Norm dx W := Iff.rfl

/-- Isometric invariance of a periodic grid operator `B` in `periodicGridL2Norm dx`. -/
def IsPeriodicL2Isometry (dx : ℝ) {N : ℕ} (B : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) = periodicGridL2Norm dx W

lemma isPeriodicL2Isometry_def (dx : ℝ) {N : ℕ} (B : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPeriodicL2Isometry dx B =
      (∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) = periodicGridL2Norm dx W) := rfl

@[simp, grind =] lemma isPeriodicL2Isometry_iff (dx : ℝ) {N : ℕ}
    (B : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPeriodicL2Isometry dx B ↔
      ∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) = periodicGridL2Norm dx W := Iff.rfl

/-- Every periodic $\ell^2_{\Delta x}$ isometry is periodic $\ell^2_{\Delta x}$ non-expansive. -/
theorem IsPeriodicL2Isometry.isPeriodicL2NonExpansive {dx : ℝ} {N : ℕ}
    {B : (Fin N → ℝ) → (Fin N → ℝ)} (hB : IsPeriodicL2Isometry dx B) :
    IsPeriodicL2NonExpansive dx B := fun W ↦ (hB W).le

/-- Quasi-non-expansiveness $\|B(W)\|_{2,\Delta x} \le (1 + C\,\Delta t)\|W\|_{2,\Delta x}$ of a
periodic grid operator `B`. -/
def IsPeriodicL2QuasiNonExpansive (dx C dt : ℝ) {N : ℕ} (B : (Fin N → ℝ) → (Fin N → ℝ)) : Prop :=
  ∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) ≤ (1 + C * dt) * periodicGridL2Norm dx W

lemma isPeriodicL2QuasiNonExpansive_def (dx C dt : ℝ) {N : ℕ}
    (B : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPeriodicL2QuasiNonExpansive dx C dt B =
      (∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) ≤ (1 + C * dt) * periodicGridL2Norm dx W) :=
  rfl

@[simp, grind =] lemma isPeriodicL2QuasiNonExpansive_iff (dx C dt : ℝ) {N : ℕ}
    (B : (Fin N → ℝ) → (Fin N → ℝ)) :
    IsPeriodicL2QuasiNonExpansive dx C dt B ↔
      ∀ W : Fin N → ℝ, periodicGridL2Norm dx (B W) ≤ (1 + C * dt) * periodicGridL2Norm dx W :=
  Iff.rfl

/-- Every non-expansive operator is quasi-non-expansive whenever `0 ≤ C * dt`. -/
theorem IsPeriodicL2NonExpansive.isPeriodicL2QuasiNonExpansive {dx C dt : ℝ} (hCdt : 0 ≤ C * dt)
    {N : ℕ} {B : (Fin N → ℝ) → (Fin N → ℝ)} (hB : IsPeriodicL2NonExpansive dx B) :
    IsPeriodicL2QuasiNonExpansive dx C dt B := fun W ↦
  (hB W).trans (le_mul_of_one_le_left (periodicGridL2Norm_nonneg dx W) (by linarith))

/-- Pointwise order monotonicity of a grid operator `B : (α → ℝ) → (α → ℝ)`. -/
def IsMonotoneGridOperator {α : Type*} (B : (α → ℝ) → (α → ℝ)) : Prop :=
  ∀ ⦃U V : α → ℝ⦄, U ≤ V → B U ≤ B V

lemma isMonotoneGridOperator_def {α : Type*} (B : (α → ℝ) → (α → ℝ)) :
    IsMonotoneGridOperator B = (∀ ⦃U V : α → ℝ⦄, U ≤ V → B U ≤ B V) := rfl

@[simp, grind =] lemma isMonotoneGridOperator_iff {α : Type*} (B : (α → ℝ) → (α → ℝ)) :
    IsMonotoneGridOperator B ↔ ∀ ⦃U V : α → ℝ⦄, U ≤ V → B U ≤ B V := Iff.rfl

/-- Equivalence between `IsMonotoneGridOperator B` and Mathlib's `Monotone B`. -/
theorem isMonotoneGridOperator_iff_monotone {α : Type*} (B : (α → ℝ) → (α → ℝ)) :
    IsMonotoneGridOperator B ↔ Monotone B := Iff.rfl

private lemma midpointOp_eq_convexComb {α : Type*} (BPlus BMinus : (α → ℝ) → (α → ℝ)) :
    (fun V i ↦ (1 / 2 : ℝ) * BPlus V i + (1 / 2) * BMinus V i) =
      (fun V ↦ (1 / 2 : ℝ) • BPlus V + (1 - (1 / 2 : ℝ)) • BMinus V) := by
  ext V i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num

/-- Convex combinations `V ↦ θ • BPlus V + (1 - θ) • BMinus V` (`θ ∈ [0, 1]`) preserve
`IsPeriodicL2NonExpansive` when `0 ≤ dx`. -/
theorem isPeriodicL2NonExpansive_convexComb {dx θ : ℝ} (hdx : 0 ≤ dx) (hθ : θ ∈ Set.Icc 0 1)
    {N : ℕ} {BPlus BMinus : (Fin N → ℝ) → (Fin N → ℝ)}
    (hPlus : IsPeriodicL2NonExpansive dx BPlus)
    (hMinus : IsPeriodicL2NonExpansive dx BMinus) :
    IsPeriodicL2NonExpansive dx (fun V ↦ θ • BPlus V + (1 - θ) • BMinus V) := by
  intro W
  have htri := periodicGridL2Norm_convexComb_le hdx θ (1 - θ) (BPlus W) (BMinus W)
  rw [abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)] at htri
  have h1 := mul_le_mul_of_nonneg_left (hPlus W) hθ.1
  have h2 := mul_le_mul_of_nonneg_left (hMinus W) (sub_nonneg.mpr hθ.2)
  linarith

/-- Midpoint averages `V i ↦ (1 / 2) * BPlus V i + (1 / 2) * BMinus V i` preserve
`IsPeriodicL2NonExpansive` when `0 ≤ dx`. -/
theorem isPeriodicL2NonExpansive_midpoint {dx : ℝ} (hdx : 0 ≤ dx) {N : ℕ}
    {BPlus BMinus : (Fin N → ℝ) → (Fin N → ℝ)}
    (hPlus : IsPeriodicL2NonExpansive dx BPlus)
    (hMinus : IsPeriodicL2NonExpansive dx BMinus) :
    IsPeriodicL2NonExpansive dx (fun V i ↦ (1 / 2 : ℝ) * BPlus V i + (1 / 2) * BMinus V i) := by
  rw [midpointOp_eq_convexComb]
  exact isPeriodicL2NonExpansive_convexComb hdx ⟨by norm_num, by norm_num⟩ hPlus hMinus

/-- Convex combinations `V ↦ θ • BPlus V + (1 - θ) • BMinus V` (`θ ∈ [0, 1]`) preserve
`IsPeriodicL2QuasiNonExpansive` when `0 ≤ dx`. -/
theorem isPeriodicL2QuasiNonExpansive_convexComb {dx C dt θ : ℝ} (hdx : 0 ≤ dx)
    (hθ : θ ∈ Set.Icc 0 1) {N : ℕ} {BPlus BMinus : (Fin N → ℝ) → (Fin N → ℝ)}
    (hPlus : IsPeriodicL2QuasiNonExpansive dx C dt BPlus)
    (hMinus : IsPeriodicL2QuasiNonExpansive dx C dt BMinus) :
    IsPeriodicL2QuasiNonExpansive dx C dt (fun V ↦ θ • BPlus V + (1 - θ) • BMinus V) := by
  intro W
  have htri := periodicGridL2Norm_convexComb_le hdx θ (1 - θ) (BPlus W) (BMinus W)
  rw [abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)] at htri
  have h1 := mul_le_mul_of_nonneg_left (hPlus W) hθ.1
  have h2 := mul_le_mul_of_nonneg_left (hMinus W) (sub_nonneg.mpr hθ.2)
  linarith

/-- Midpoint averages preserve `IsPeriodicL2QuasiNonExpansive` when `0 ≤ dx`. -/
theorem isPeriodicL2QuasiNonExpansive_midpoint {dx C dt : ℝ} (hdx : 0 ≤ dx) {N : ℕ}
    {BPlus BMinus : (Fin N → ℝ) → (Fin N → ℝ)}
    (hPlus : IsPeriodicL2QuasiNonExpansive dx C dt BPlus)
    (hMinus : IsPeriodicL2QuasiNonExpansive dx C dt BMinus) :
    IsPeriodicL2QuasiNonExpansive dx C dt
      (fun V i ↦ (1 / 2 : ℝ) * BPlus V i + (1 / 2) * BMinus V i) := by
  rw [midpointOp_eq_convexComb]
  exact isPeriodicL2QuasiNonExpansive_convexComb hdx ⟨by norm_num, by norm_num⟩ hPlus hMinus

/-- Convex combinations `V ↦ θ • BPlus V + (1 - θ) • BMinus V` (`θ ∈ [0, 1]`) preserve
`IsMonotoneGridOperator`. -/
theorem isMonotoneGridOperator_convexComb {α : Type*} {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    {BPlus BMinus : (α → ℝ) → (α → ℝ)}
    (hPlus : IsMonotoneGridOperator BPlus) (hMinus : IsMonotoneGridOperator BMinus) :
    IsMonotoneGridOperator (fun V ↦ θ • BPlus V + (1 - θ) • BMinus V) := by
  intro U V hUV i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hPlus hUV i) hθ.1)
    (mul_le_mul_of_nonneg_left (hMinus hUV i) (sub_nonneg.mpr hθ.2))

/-- Midpoint averages preserve `IsMonotoneGridOperator`. -/
theorem isMonotoneGridOperator_midpoint {α : Type*} {BPlus BMinus : (α → ℝ) → (α → ℝ)}
    (hPlus : IsMonotoneGridOperator BPlus) (hMinus : IsMonotoneGridOperator BMinus) :
    IsMonotoneGridOperator (fun V i ↦ (1 / 2 : ℝ) * BPlus V i + (1 / 2) * BMinus V i) := by
  rw [midpointOp_eq_convexComb]
  exact isMonotoneGridOperator_convexComb ⟨by norm_num, by norm_num⟩ hPlus hMinus

/-- Convex-combination stability in `gridL2Norm dx` on `ℤ → ℝ` under explicit `Summable`
hypotheses for `BPlus W` and `BMinus W`. -/
theorem gridL2Norm_convexCombOp_le {dx θ α : ℝ} (hdx : 0 ≤ dx) (hθ : θ ∈ Set.Icc 0 1)
    (BPlus BMinus : (ℤ → ℝ) → (ℤ → ℝ)) {W : ℤ → ℝ}
    (hBPlus : Summable (fun j : ℤ ↦ (BPlus W j) ^ 2))
    (hBMinus : Summable (fun j : ℤ ↦ (BMinus W j) ^ 2))
    (hPlus : gridL2Norm dx (BPlus W) ≤ α * gridL2Norm dx W)
    (hMinus : gridL2Norm dx (BMinus W) ≤ α * gridL2Norm dx W) :
    gridL2Norm dx (θ • BPlus W + (1 - θ) • BMinus W) ≤ α * gridL2Norm dx W := by
  have htri := gridL2Norm_convexComb_le hdx θ (1 - θ) hBPlus hBMinus
  rw [abs_of_nonneg hθ.1, abs_of_nonneg (sub_nonneg.mpr hθ.2)] at htri
  have h1 := mul_le_mul_of_nonneg_left hPlus hθ.1
  have h2 := mul_le_mul_of_nonneg_left hMinus (sub_nonneg.mpr hθ.2)
  linarith

/-- Iterated non-expansiveness: `B^[n]` is periodic $\ell^2_{\Delta x}$ non-expansive. -/
theorem isPeriodicL2NonExpansive_iterate {dx : ℝ} {N : ℕ} {B : (Fin N → ℝ) → (Fin N → ℝ)}
    (hB : IsPeriodicL2NonExpansive dx B) (n : ℕ) :
    IsPeriodicL2NonExpansive dx (B^[n]) := by
  intro W; induction n generalizing W with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih (B W)).trans (hB W)

/-- Iterated isometric invariance: `B^[n]` is a periodic $\ell^2_{\Delta x}$ isometry. -/
theorem isPeriodicL2Isometry_iterate {dx : ℝ} {N : ℕ} {B : (Fin N → ℝ) → (Fin N → ℝ)}
    (hB : IsPeriodicL2Isometry dx B) (n : ℕ) :
    IsPeriodicL2Isometry dx (B^[n]) := by
  intro W; induction n generalizing W with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih (B W)).trans (hB W)

/-- Iterated quasi-non-expansive bound `‖B^[n] W‖₂ ≤ (1 + C dt)^n ‖W‖₂` when `0 ≤ 1 + C * dt`. -/
theorem periodicGridL2Norm_iterate_le_pow_of_isPeriodicL2QuasiNonExpansive
    {dx C dt : ℝ} (hfactor : 0 ≤ 1 + C * dt) {N : ℕ} {B : (Fin N → ℝ) → (Fin N → ℝ)}
    (hB : IsPeriodicL2QuasiNonExpansive dx C dt B) (n : ℕ) (W : Fin N → ℝ) :
    periodicGridL2Norm dx (B^[n] W) ≤ (1 + C * dt) ^ n * periodicGridL2Norm dx W := by
  induction n generalizing W with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ']
    calc
      periodicGridL2Norm dx (B^[k] (B W))
        ≤ (1 + C * dt) ^ k * periodicGridL2Norm dx (B W) := ih (B W)
      _ ≤ (1 + C * dt) ^ k * ((1 + C * dt) * periodicGridL2Norm dx W) :=
          mul_le_mul_of_nonneg_left (hB W) (pow_nonneg hfactor k)
      _ = (1 + C * dt) * (1 + C * dt) ^ k * periodicGridL2Norm dx W := by ring

/-- Exponential iterated quasi-non-expansive bound `‖B^[n] W‖₂ ≤ exp (C * T) * ‖W‖₂` when
`0 ≤ C`, `0 ≤ dt`, and `n * dt ≤ T`. -/
theorem periodicGridL2Norm_iterate_le_exp_of_isPeriodicL2QuasiNonExpansive
    {dx C dt T : ℝ} (hC : 0 ≤ C) (hdt : 0 ≤ dt) {n : ℕ} (hnT : (n : ℝ) * dt ≤ T)
    {N : ℕ} {B : (Fin N → ℝ) → (Fin N → ℝ)}
    (hB : IsPeriodicL2QuasiNonExpansive dx C dt B) (W : Fin N → ℝ) :
    periodicGridL2Norm dx (B^[n] W) ≤ Real.exp (C * T) * periodicGridL2Norm dx W := by
  have hCdt : 0 ≤ C * dt := mul_nonneg hC hdt
  have hpow := periodicGridL2Norm_iterate_le_pow_of_isPeriodicL2QuasiNonExpansive
    (by linarith) hB n W
  refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (periodicGridL2Norm_nonneg dx W))
  calc
    (1 + C * dt) ^ n ≤ (Real.exp (C * dt)) ^ n :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (C * dt)]) n
    _ = Real.exp ((n : ℝ) * (C * dt)) := (Real.exp_natCast_mul n (C * dt)).symm
    _ ≤ Real.exp (C * T) := Real.exp_le_exp.mpr (by nlinarith)

/-- Iterated monotonicity: `B^[n]` is a monotone grid operator for every `n : ℕ`. -/
theorem isMonotoneGridOperator_iterate {α : Type*} {B : (α → ℝ) → (α → ℝ)}
    (hB : IsMonotoneGridOperator B) (n : ℕ) : IsMonotoneGridOperator (B^[n]) := by
  intro U V hUV; induction n with
  | zero => exact hUV
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hB ih

/-- Iterated $\ell^2_{\Delta x}$ non-expansiveness on `ℤ → ℝ` under square-summability closure. -/
theorem gridL2Norm_iterate_le_of_nonexpansive {dx : ℝ} (B : (ℤ → ℝ) → (ℤ → ℝ))
    (hsum : ∀ V : ℤ → ℝ, Summable (fun j : ℤ ↦ (V j) ^ 2) →
      Summable (fun j : ℤ ↦ (B V j) ^ 2))
    (hB : ∀ V : ℤ → ℝ, Summable (fun j : ℤ ↦ (V j) ^ 2) → gridL2Norm dx (B V) ≤ gridL2Norm dx V)
    (n : ℕ) {U₀ : ℤ → ℝ} (hU₀ : Summable (fun j : ℤ ↦ (U₀ j) ^ 2)) :
    gridL2Norm dx (B^[n] U₀) ≤ gridL2Norm dx U₀ := by
  induction n generalizing U₀ with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih (hsum U₀ hU₀)).trans (hB U₀ hU₀)

/-- Positive `[Nontrivial]` witness: permutation operators `W ↦ W ∘ σ` on `Fin N → ℝ` are
periodic $\ell^2_{\Delta x}$ isometries. -/
theorem isPeriodicL2Isometry_comp_perm (dx : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    IsPeriodicL2Isometry dx (fun W : Fin N → ℝ ↦ W ∘ σ) :=
  fun W ↦ periodicGridL2Norm_equiv dx σ W

/-- Positive witness for `IsPeriodicL2NonExpansive` on `Fin 2 → ℝ`. -/
theorem isPeriodicL2NonExpansive_swap_finTwo (dx : ℝ) :
    IsPeriodicL2NonExpansive dx (fun W : Fin 2 → ℝ ↦ W ∘ Equiv.swap 0 1) :=
  (isPeriodicL2Isometry_comp_perm dx (Equiv.swap (0 : Fin 2) 1)).isPeriodicL2NonExpansive

private lemma periodicGridL2Norm_const_one_finTwo_pos {dx : ℝ} (hdx : 0 < dx) :
    0 < periodicGridL2Norm dx (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  rw [periodicGridL2Norm_apply, periodicGridL2NormSq_apply]
  exact Real.sqrt_pos.mpr (by norm_num; exact hdx)

/-- Negative witness for `IsPeriodicL2NonExpansive` on `Fin 2 → ℝ` (`0 < dx`). -/
theorem not_isPeriodicL2NonExpansive_two_smul {dx : ℝ} (hdx : 0 < dx) :
    ¬ IsPeriodicL2NonExpansive dx (fun W : Fin 2 → ℝ ↦ (2 : ℝ) • W) := by
  intro h; have hle := h (fun _ ↦ 1)
  rw [periodicGridL2Norm_smul, abs_of_pos zero_lt_two] at hle
  linarith [periodicGridL2Norm_const_one_finTwo_pos hdx]

/-- Negative witness for `IsPeriodicL2Isometry` on `Fin 2 → ℝ` (`0 < dx`). -/
theorem not_isPeriodicL2Isometry_zero {dx : ℝ} (hdx : 0 < dx) :
    ¬ IsPeriodicL2Isometry dx (fun _ : Fin 2 → ℝ ↦ 0) := by
  intro h; have heq := h (fun _ ↦ 1); rw [periodicGridL2Norm_zero] at heq
  linarith [periodicGridL2Norm_const_one_finTwo_pos hdx]

/-- Positive witness for `IsPeriodicL2QuasiNonExpansive` on `Fin 2 → ℝ` when `0 ≤ C * dt`. -/
theorem isPeriodicL2QuasiNonExpansive_swap_finTwo {dx C dt : ℝ} (hCdt : 0 ≤ C * dt) :
    IsPeriodicL2QuasiNonExpansive dx C dt (fun W : Fin 2 → ℝ ↦ W ∘ Equiv.swap 0 1) :=
  (isPeriodicL2NonExpansive_swap_finTwo dx).isPeriodicL2QuasiNonExpansive hCdt

/-- Negative witness for `IsPeriodicL2QuasiNonExpansive` on `Fin 2 → ℝ`
(`0 < dx`, `0 ≤ 1 + C * dt`). -/
theorem not_isPeriodicL2QuasiNonExpansive_finTwo {dx C dt : ℝ} (hdx : 0 < dx)
    (hfactor : 0 ≤ 1 + C * dt) :
    ¬ IsPeriodicL2QuasiNonExpansive dx C dt (fun W : Fin 2 → ℝ ↦ (2 + C * dt) • W) := by
  intro h; have hle := h (fun _ ↦ 1)
  rw [periodicGridL2Norm_smul, abs_of_nonneg (by linarith)] at hle
  nlinarith [periodicGridL2Norm_const_one_finTwo_pos hdx]

/-- Positive witness for `IsMonotoneGridOperator`: integer shift on `ℤ → ℝ`. -/
theorem isMonotoneGridOperator_shift (k : ℤ) :
    IsMonotoneGridOperator (fun W : ℤ → ℝ ↦ fun j ↦ W (j + k)) :=
  fun _ _ hUV j ↦ hUV (j + k)

/-- Negative witness for `IsMonotoneGridOperator` on any nonempty carrier (`Fin 2`, `ℤ`, etc.). -/
theorem not_isMonotoneGridOperator_neg (α : Type*) [Nonempty α] :
    ¬ IsMonotoneGridOperator (fun W : α → ℝ ↦ -W) := by
  intro h; have hle : (fun _ : α ↦ (0 : ℝ)) ≤ (fun _ : α ↦ (1 : ℝ)) := fun _ ↦ zero_le_one
  have := h hle (Classical.arbitrary α); norm_num at this

end OperatorStabilityAndMonotonicity

section FiniteDifferencesAndThetaMethod

/-- Fourth-order centered finite-difference first-derivative stencil on spacing `dx`. -/
def centeredAdvectionDiff4 (dx : ℝ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (-W (x + 2 * dx) + 8 * W (x + dx) - 8 * W (x - dx) + W (x - 2 * dx)) / (12 * dx)

lemma centeredAdvectionDiff4_def (dx : ℝ) (W : ℝ → ℝ) :
    centeredAdvectionDiff4 dx W =
      fun x ↦ (-W (x + 2 * dx) + 8 * W (x + dx) - 8 * W (x - dx) + W (x - 2 * dx)) /
        (12 * dx) := rfl

@[simp, grind =] lemma centeredAdvectionDiff4_apply (dx : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    centeredAdvectionDiff4 dx W x =
      (-W (x + 2 * dx) + 8 * W (x + dx) - 8 * W (x - dx) + W (x - 2 * dx)) / (12 * dx) := rfl

/-- Fourth-order centered advection stencil is exact on all quartic polynomials when `dx ≠ 0`. -/
theorem centeredAdvectionDiff4_poly4_exact {dx : ℝ} (hdx : dx ≠ 0) (c₄ c₃ c₂ c₁ c₀ x : ℝ) :
    centeredAdvectionDiff4 dx (fun y ↦ c₄ * y ^ 4 + c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) x =
      4 * c₄ * x ^ 3 + 3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by
  rw [centeredAdvectionDiff4_apply]; field_simp; ring

/-- Fourth-order centered advection stencil reproduces the exact derivative of any cubic
polynomial when `dx ≠ 0`. -/
theorem centeredAdvectionDiff4_poly3_exact {dx : ℝ} (hdx : dx ≠ 0) (c₃ c₂ c₁ c₀ x : ℝ) :
    centeredAdvectionDiff4 dx (fun y ↦ c₃ * y ^ 3 + c₂ * y ^ 2 + c₁ * y + c₀) x =
      3 * c₃ * x ^ 2 + 2 * c₂ * x + c₁ := by
  simpa using centeredAdvectionDiff4_poly4_exact hdx 0 c₃ c₂ c₁ c₀ x

/-- Second-order conservative centered finite-difference stencil for variable-coefficient
diffusion $(\nu W_x)_x$ on spacing `dx`. -/
def centeredDiffusionDiff2 (dx : ℝ) (ν W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ν (x + dx / 2) * (W (x + dx) - W x) - ν (x - dx / 2) * (W x - W (x - dx))) / dx ^ 2

lemma centeredDiffusionDiff2_def (dx : ℝ) (ν W : ℝ → ℝ) :
    centeredDiffusionDiff2 dx ν W =
      fun x ↦ (ν (x + dx / 2) * (W (x + dx) - W x) -
        ν (x - dx / 2) * (W x - W (x - dx))) / dx ^ 2 := rfl

@[simp, grind =] lemma centeredDiffusionDiff2_apply (dx : ℝ) (ν W : ℝ → ℝ) (x : ℝ) :
    centeredDiffusionDiff2 dx ν W x =
      (ν (x + dx / 2) * (W (x + dx) - W x) - ν (x - dx / 2) * (W x - W (x - dx))) / dx ^ 2 :=
  rfl

/-- For constant diffusivity `ν ≡ ν₀`, `centeredDiffusionDiff2` reduces to the three-point
Laplacian stencil. -/
theorem centeredDiffusionDiff2_const (dx ν₀ : ℝ) (W : ℝ → ℝ) (x : ℝ) :
    centeredDiffusionDiff2 dx (fun _ ↦ ν₀) W x =
      ν₀ * (W (x + dx) - 2 * W x + W (x - dx)) / dx ^ 2 := by
  rw [centeredDiffusionDiff2_apply]; ring

/-- For constant diffusivity `ν₀` and `dx ≠ 0`, `centeredDiffusionDiff2` reproduces
`ν₀ * (6 α x + 2 β)` on every cubic polynomial `α y^3 + β y^2 + γ y + δ`. -/
theorem centeredDiffusionDiff2_cubic_eq {dx : ℝ} (hdx : dx ≠ 0) (ν₀ α β γ δ x : ℝ) :
    centeredDiffusionDiff2 dx (fun _ ↦ ν₀)
      (fun y ↦ α * y ^ 3 + β * y ^ 2 + γ * y + δ) x = ν₀ * (6 * α * x + 2 * β) := by
  rw [centeredDiffusionDiff2_const]; field_simp; ring

/-- For constant diffusivity `ν₀` and `dx ≠ 0`, `centeredDiffusionDiff2` reproduces `2 α ν₀` on
every quadratic polynomial `α y^2 + β y + γ`. -/
theorem centeredDiffusionDiff2_quadratic_eq {dx : ℝ} (hdx : dx ≠ 0) (ν₀ α β γ x : ℝ) :
    centeredDiffusionDiff2 dx (fun _ ↦ ν₀) (fun y ↦ α * y ^ 2 + β * y + γ) x = 2 * α * ν₀ := by
  rw [centeredDiffusionDiff2_const]; field_simp; ring

/-- Adjacent-cell flux telescoping identity for `centeredDiffusionDiff2`. -/
theorem centeredDiffusionDiff2_add_succ (dx : ℝ) (ν W : ℝ → ℝ) (x : ℝ) :
    centeredDiffusionDiff2 dx ν W x + centeredDiffusionDiff2 dx ν W (x + dx) =
      (ν (x + dx + dx / 2) * (W (x + dx + dx) - W (x + dx)) -
        ν (x - dx / 2) * (W x - W (x - dx))) / dx ^ 2 := by
  rw [centeredDiffusionDiff2_apply, centeredDiffusionDiff2_apply,
    show x + dx - dx / 2 = x + dx / 2 by ring, show x + dx - dx = x by ring, ← add_div]
  congr 1; ring

/-- Two-level $\theta$-method temporal residual `(u₁ - u₀) / dt - (θ * rhs₁ + (1 - θ) * rhs₀)`. -/
def thetaMethodResidual (θ dt rhs₀ rhs₁ u₀ u₁ : ℝ) : ℝ :=
  (u₁ - u₀) / dt - (θ * rhs₁ + (1 - θ) * rhs₀)

lemma thetaMethodResidual_def :
    thetaMethodResidual =
      fun θ dt rhs₀ rhs₁ u₀ u₁ ↦ (u₁ - u₀) / dt - (θ * rhs₁ + (1 - θ) * rhs₀) := rfl

@[simp, grind =] lemma thetaMethodResidual_apply (θ dt rhs₀ rhs₁ u₀ u₁ : ℝ) :
    thetaMethodResidual θ dt rhs₀ rhs₁ u₀ u₁ =
      (u₁ - u₀) / dt - (θ * rhs₁ + (1 - θ) * rhs₀) := rfl

/-- Exact residual of the $\theta$-method on a quadratic trajectory `a t^2 + b t + c` with
derivative `2 a t + b`, isolating the $O(\Delta t)$ truncation term `(1 - 2 θ) a dt`. -/
theorem thetaMethodResidual_quadratic_eq {dt : ℝ} (hdt : dt ≠ 0) (θ a b c t : ℝ) :
    thetaMethodResidual θ dt (2 * a * t + b) (2 * a * (t + dt) + b)
      (a * t ^ 2 + b * t + c) (a * (t + dt) ^ 2 + b * (t + dt) + c) = (1 - 2 * θ) * a * dt := by
  rw [thetaMethodResidual_apply]; field_simp; ring

/-- Predicate asserting that the $\theta$-method weight `θ` cancels the first-order $\Delta t$
truncation error on all quadratic trajectories over all nonzero time steps `dt ≠ 0`. -/
def IsSecondOrderThetaWeight (θ : ℝ) : Prop :=
  ∀ a b c t dt : ℝ, dt ≠ 0 →
    thetaMethodResidual θ dt (2 * a * t + b) (2 * a * (t + dt) + b)
      (a * t ^ 2 + b * t + c) (a * (t + dt) ^ 2 + b * (t + dt) + c) = 0

lemma isSecondOrderThetaWeight_def (θ : ℝ) :
    IsSecondOrderThetaWeight θ =
      (∀ a b c t dt : ℝ, dt ≠ 0 →
        thetaMethodResidual θ dt (2 * a * t + b) (2 * a * (t + dt) + b)
          (a * t ^ 2 + b * t + c) (a * (t + dt) ^ 2 + b * (t + dt) + c) = 0) := rfl

@[simp, grind =] lemma isSecondOrderThetaWeight_iff (θ : ℝ) :
    IsSecondOrderThetaWeight θ ↔
      ∀ a b c t dt : ℝ, dt ≠ 0 →
        thetaMethodResidual θ dt (2 * a * t + b) (2 * a * (t + dt) + b)
          (a * t ^ 2 + b * t + c) (a * (t + dt) ^ 2 + b * (t + dt) + c) = 0 := Iff.rfl

/-- Second-order temporal accuracy of the $\theta$-method holds iff `θ = 1 / 2`. -/
theorem isSecondOrderThetaWeight_iff_eq_half (θ : ℝ) :
    IsSecondOrderThetaWeight θ ↔ θ = 1 / 2 := by
  constructor
  · intro h; have h1 := h 1 0 0 0 1 one_ne_zero
    rw [thetaMethodResidual_quadratic_eq one_ne_zero] at h1; linarith
  · rintro rfl a b c t dt hdt; rw [thetaMethodResidual_quadratic_eq hdt]; ring

/-- Second-order temporal accuracy of the $\theta$-method holds iff `θ = 1 - θ`. -/
theorem isSecondOrderThetaWeight_iff_symm (θ : ℝ) : IsSecondOrderThetaWeight θ ↔ θ = 1 - θ := by
  rw [isSecondOrderThetaWeight_iff_eq_half]; constructor <;> intro h <;> linarith

/-- Positive witness for `IsSecondOrderThetaWeight`: Crank–Nicolson `θ = 1 / 2`. -/
theorem isSecondOrderThetaWeight_half : IsSecondOrderThetaWeight (1 / 2) :=
  (isSecondOrderThetaWeight_iff_eq_half (1 / 2)).mpr rfl

/-- Negative witness for `IsSecondOrderThetaWeight`: off-centered `θ = 13 / 25`. -/
theorem not_isSecondOrderThetaWeight_offCentered : ¬ IsSecondOrderThetaWeight (13 / 25) := by
  rw [isSecondOrderThetaWeight_iff_eq_half]; norm_num

/-- Explicit forward-Euler three-point diffusion center stencil weight `1 - 4 μ`. -/
def explicitCenterWeight (μ : ℝ) : ℝ := 1 - 4 * μ

lemma explicitCenterWeight_def : explicitCenterWeight = fun μ ↦ 1 - 4 * μ := rfl

@[simp, grind =] lemma explicitCenterWeight_apply (μ : ℝ) :
    explicitCenterWeight μ = 1 - 4 * μ := rfl

/-- Nonnegativity of `explicitCenterWeight μ = 1 - 4 μ` holds iff `μ ≤ 1 / 4`. -/
theorem explicitCenterWeight_nonneg_iff (μ : ℝ) : 0 ≤ explicitCenterWeight μ ↔ μ ≤ 1 / 4 := by
  rw [explicitCenterWeight_apply, sub_nonneg]; constructor <;> intro h <;> linarith

/-- For `0 < ν` and `dx ≠ 0`, `0 ≤ explicitCenterWeight (parabolicStabilityParam ν dt dx)`
is equivalent to the explicit parabolic CFL restriction `dt ≤ dx ^ 2 / (2 * ν)`. -/
theorem explicitCenterWeight_parabolicStabilityParam_nonneg_iff {ν dx : ℝ}
    (hν : 0 < ν) (hdx : dx ≠ 0) (dt : ℝ) :
    0 ≤ explicitCenterWeight (parabolicStabilityParam ν dt dx) ↔ dt ≤ dx ^ 2 / (2 * ν) := by
  rw [explicitCenterWeight_nonneg_iff, parabolicStabilityParam_apply]
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_ne_zero hdx
  have h2dx2 : 0 < 2 * dx ^ 2 := by positivity
  have h2ν : 0 < 2 * ν := by positivity
  rw [div_le_iff₀ h2dx2, le_div_iff₀ h2ν]; constructor <;> intro h <;> linarith

/-- Exceeding the explicit parabolic CFL threshold makes `explicitCenterWeight` negative. -/
theorem explicitCenterWeight_parabolicStabilityParam_neg_of_lt {ν dx dt : ℝ}
    (hν : 0 < ν) (hdx : dx ≠ 0) (hdt : dx ^ 2 / (2 * ν) < dt) :
    explicitCenterWeight (parabolicStabilityParam ν dt dx) < 0 := by
  by_contra hge; push Not at hge
  exact hdt.not_ge ((explicitCenterWeight_parabolicStabilityParam_nonneg_iff hν hdx dt).mp hge)

/-- Discrete periodic flux conservation: for every permutation `σ` of `Fin N` and flux tuple
`F : Fin N → ℝ`, the sum of flux differences `∑ i, (F (σ i) - F i)` vanishes identically. -/
theorem sum_periodicFluxDiff_eq_zero {N : ℕ} (σ : Equiv.Perm (Fin N)) (F : Fin N → ℝ) :
    ∑ i : Fin N, (F (σ i) - F i) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ F, sub_self]

/-- Scaled discrete periodic flux conservation: `∑ i, (F (σ i) - F i) / dx = 0`. -/
theorem sum_periodicFluxDiff_div_eq_zero (dx : ℝ) {N : ℕ} (σ : Equiv.Perm (Fin N))
    (F : Fin N → ℝ) : ∑ i : Fin N, (F (σ i) - F i) / dx = 0 := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_periodicFluxDiff_eq_zero, zero_mul]

end FiniteDifferencesAndThetaMethod

end NumericalAnalysis
