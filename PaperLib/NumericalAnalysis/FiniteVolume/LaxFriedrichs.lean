module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Uniform Finite-Volume Grids, Lax–Friedrichs Fluxes, and Derivative Selectors

Reusable 1D finite-volume infrastructure directly on canonical `ℝ`, `ℤ`, `ℕ`, and real vector
space carriers (zero proxy structs):

1. **1D uniform cell geometry on $\mathbb{Z}$**:
   cell edges `cellLeftEdge`, `cellRightEdge`, cell centers `cellCenter`, exact cell averages
   `cellAverageInt` on normed real vector spaces, discrete time levels `timePoint`, and cell
   membership predicate `IsCellIndex` with explicit floor selector `cellIndex` and uniqueness.
2. **Conservative finite-volume updates and exact discrete conservation**
: `conservativeUpdate` over arbitrary real modules,
   integer interval telescoping `sum_Icc_sub_pred_int`, exact discrete conservation over finite
   index intervals `sum_Icc_conservativeUpdate`, periodic/matching-boundary mass conservation, and
   constant-state preservation.
3. **Global Lax–Friedrichs numerical flux and CFL stability**
:
   `laxFriedrichsFlux` on arbitrary real modules, consistency `laxFriedrichsFlux_self`,
   constant-state preservation `conservativeUpdate_laxFriedrichsFlux_const`, explicit CFL time step
   `cflTimeStep`, and `SatisfiesCFLCondition` with projections, monotonicity, and positive/negative
   witnesses.
4. **Finite-difference derivative selectors**:
   `forwardDiff`, `backwardDiff`, and `centralDiff` on arbitrary real modules, exactness on
   constant, affine, and quadratic profiles (`centralDiff_quadratic_eq_deriv`), and the
   minimum-magnitude derivative selector `minAbsDerivSelector` (which, unlike `minmod`, retains
   the smaller-magnitude one-sided derivative even across opposite signs).

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `cellLeftEdge`, `cellRightEdge`, `cellCenter`,
  `cellRightEdge_sub_cellLeftEdge`, `cellRightEdge_eq_succ_cellLeftEdge`,
  `cellLeftEdge_lt_cellRightEdge`, `cellCenter_mem_Ico`, `cellAverageInt`,
  `cellAverageInt_const`, `dx_smul_cellAverageInt_add_succ`, `timePoint`, `timePoint_zero`,
  `timePoint_one`, `timePoint_succ`, `IsCellIndex`, `cellIndex`, `isCellIndex_cellIndex`,
  `eq_cellIndex_of_isCellIndex`, `isCellIndex_one_zero`, `not_isCellIndex_rightEdge`,
  `not_isCellIndex_one_one_zero`, `conservativeUpdate`, `sum_Icc_sub_pred_int`,
  `sum_Icc_conservativeUpdate`, `sum_Icc_conservativeUpdate_eq_of_flux_eq`,
  `conservativeUpdate_const`, `laxFriedrichsFlux`, `laxFriedrichsFlux_self`,
  `conservativeUpdate_laxFriedrichsFlux_const`, `cflTimeStep`, `cflTimeStep_pos`,
  `cflTimeStep_mul_eq`, `cflTimeStep_mul_le_dx`, `SatisfiesCFLCondition`,
  `SatisfiesCFLCondition.div_mul_le`, `satisfiesCFLCondition_cflTimeStep`,
  `satisfiesCFLCondition_half_one_one_half`, `not_satisfiesCFLCondition_exceed_bound`,
  `forwardDiff`, `backwardDiff`, `centralDiff`, `backwardDiff_eq_forwardDiff_sub_one`,
  `centralDiff_eq_avg_forward_backward`, `forwardDiff_const`, `backwardDiff_const`,
  `centralDiff_const`, `forwardDiff_affine`, `backwardDiff_affine`, `centralDiff_affine`,
  `centralDiff_quadratic_eq_deriv`, `minAbsDerivSelector`, `abs_minAbsDerivSelector_eq_min`,
  `abs_minAbsDerivSelector_le_left`, `abs_minAbsDerivSelector_le_right`,
  `minAbsDerivSelector_self`, `minAbsDerivSelector_zero_left`, `minAbsDerivSelector_zero_right`,
  `minAbsDerivSelector_forwardDiff_backwardDiff_affine`,
  `minAbsDerivSelector_forwardDiff_backwardDiff_const`.

## References

* Zhaoli Guo, *Well-balanced lattice Boltzmann equation for two-phase flows*, arXiv:2012.11075
  (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1D Uniform Cell Geometry on $\mathbb{Z}$ -/

section UniformGrid

/-- Left cell interface $x_{j - 1/2} = (j - 1/2)\,\Delta x$ of the $j$-th uniform finite-volume
cell with mesh width `dx`. -/
noncomputable def cellLeftEdge (dx : ℝ) (j : ℤ) : ℝ :=
  ((j : ℝ) - 1 / 2) * dx

/-- Right cell interface $x_{j + 1/2} = (j + 1/2)\,\Delta x$ of the $j$-th uniform finite-volume
cell with mesh width `dx`. -/
noncomputable def cellRightEdge (dx : ℝ) (j : ℤ) : ℝ :=
  ((j : ℝ) + 1 / 2) * dx

/-- Cell center $x_j = j\,\Delta x$ of the $j$-th uniform finite-volume cell with mesh width
`dx`. -/
def cellCenter (dx : ℝ) (j : ℤ) : ℝ :=
  (j : ℝ) * dx

theorem cellLeftEdge_def (dx : ℝ) (j : ℤ) :
    cellLeftEdge dx j = ((j : ℝ) - 1 / 2) * dx := rfl

theorem cellRightEdge_def (dx : ℝ) (j : ℤ) :
    cellRightEdge dx j = ((j : ℝ) + 1 / 2) * dx := rfl

theorem cellCenter_def (dx : ℝ) (j : ℤ) :
    cellCenter dx j = (j : ℝ) * dx := rfl

@[simp, grind =]
theorem cellCenter_zero (dx : ℝ) : cellCenter dx 0 = 0 := by simp [cellCenter]

@[simp, grind =]
theorem cellRightEdge_sub_cellLeftEdge (dx : ℝ) (j : ℤ) :
    cellRightEdge dx j - cellLeftEdge dx j = dx := by
  rw [cellRightEdge_def, cellLeftEdge_def]; ring

/-- The right edge of cell $j$ coincides with the left edge of cell $j + 1$. -/
theorem cellRightEdge_eq_succ_cellLeftEdge (dx : ℝ) (j : ℤ) :
    cellRightEdge dx j = cellLeftEdge dx (j + 1) := by
  rw [cellRightEdge_def, cellLeftEdge_def, Int.cast_add, Int.cast_one]; ring

/-- The cell center is the arithmetic midpoint of the left and right cell edges. -/
theorem cellCenter_eq_midpoint (dx : ℝ) (j : ℤ) :
    cellCenter dx j = (cellLeftEdge dx j + cellRightEdge dx j) / 2 := by
  rw [cellCenter_def, cellLeftEdge_def, cellRightEdge_def]; ring

/-- For positive mesh width $\Delta x > 0$, each cell has strictly ordered edges
$x_{j - 1/2} < x_{j + 1/2}$. -/
theorem cellLeftEdge_lt_cellRightEdge {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    cellLeftEdge dx j < cellRightEdge dx j := by
  linarith [cellRightEdge_sub_cellLeftEdge dx j]

/-- For positive mesh width $\Delta x > 0$, the cell center $x_j$ belongs to the half-open cell
$[x_{j - 1/2}, x_{j + 1/2})$. -/
theorem cellCenter_mem_Ico {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    cellCenter dx j ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j) := by
  rw [Set.mem_Ico, cellCenter_def, cellLeftEdge_def, cellRightEdge_def]
  constructor <;> nlinarith

section CellAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact cell average $\frac{1}{\Delta x}\int_{x_{j-1/2}}^{x_{j+1/2}} u(x)\,dx$ of a function
$u : \mathbb{R} \to E$ on the $j$-th uniform finite-volume cell of width `dx`. -/
noncomputable def cellAverageInt (dx : ℝ) (u : ℝ → E) (j : ℤ) : E :=
  dx⁻¹ • ∫ x in cellLeftEdge dx j..cellRightEdge dx j, u x

theorem cellAverageInt_def (dx : ℝ) (u : ℝ → E) (j : ℤ) :
    cellAverageInt dx u j = dx⁻¹ • ∫ x in cellLeftEdge dx j..cellRightEdge dx j, u x := rfl

@[simp, grind =]
theorem cellAverageInt_zero (dx : ℝ) (j : ℤ) :
    cellAverageInt dx (fun _ ↦ (0 : E)) j = 0 := by
  simp [cellAverageInt]

/-- Scaling the cell average by $\Delta x \neq 0$ recovers the cell integral. -/
theorem dx_smul_cellAverageInt {dx : ℝ} (hdx : dx ≠ 0) (u : ℝ → E) (j : ℤ) :
    dx • cellAverageInt dx u j = ∫ x in cellLeftEdge dx j..cellRightEdge dx j, u x := by
  rw [cellAverageInt_def, smul_smul, mul_inv_cancel₀ hdx, one_smul]

/-- For nonzero mesh width $\Delta x \neq 0$ and a complete normed space $E$, the cell average of a
constant function equals that constant. -/
theorem cellAverageInt_const [CompleteSpace E] {dx : ℝ} (hdx : dx ≠ 0) (c : E) (j : ℤ) :
    cellAverageInt dx (fun _ ↦ c) j = c := by
  rw [cellAverageInt_def, intervalIntegral.integral_const, cellRightEdge_sub_cellLeftEdge,
    smul_smul, inv_mul_cancel₀ hdx, one_smul]

/-- Adjacent-cell integral additivity: for $\Delta x \neq 0$ and a function integrable on cells
$j$ and $j + 1$, summing their $\Delta x$-weighted cell averages recovers the integral over the
combined two-cell interval $[x_{j - 1/2}, x_{j + 3/2}]$. -/
theorem dx_smul_cellAverageInt_add_succ {dx : ℝ} (hdx : dx ≠ 0) {u : ℝ → E} {j : ℤ}
    (h1 : IntervalIntegrable u MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j))
    (h2 : IntervalIntegrable u MeasureTheory.volume
      (cellLeftEdge dx (j + 1)) (cellRightEdge dx (j + 1))) :
    dx • (cellAverageInt dx u j + cellAverageInt dx u (j + 1)) =
      ∫ x in cellLeftEdge dx j..cellRightEdge dx (j + 1), u x := by
  rw [smul_add, dx_smul_cellAverageInt hdx, dx_smul_cellAverageInt hdx,
    ← cellRightEdge_eq_succ_cellLeftEdge dx j]
  rw [← cellRightEdge_eq_succ_cellLeftEdge dx j] at h2
  exact intervalIntegral.integral_add_adjacent_intervals h1 h2

end CellAverage

/-- Discrete time level $t_m = m\,\Delta t$ for step size `dt` and time index `m`. -/
def timePoint (dt : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * dt

theorem timePoint_def (dt : ℝ) (m : ℕ) : timePoint dt m = (m : ℝ) * dt := rfl

@[simp, grind =]
theorem timePoint_zero (dt : ℝ) : timePoint dt 0 = 0 := by simp [timePoint]

@[grind =]
theorem timePoint_one (dt : ℝ) : timePoint dt 1 = dt := by simp [timePoint]

@[simp, grind =]
theorem timePoint_succ (dt : ℝ) (m : ℕ) : timePoint dt (m + 1) = timePoint dt m + dt := by
  rw [timePoint_def, timePoint_def, Nat.cast_add, Nat.cast_one]; ring

/-- Predicate asserting that spatial point $x \in \mathbb{R}$ lies in the half-open $j$-th cell
$[x_{j - 1/2}, x_{j + 1/2})$ of uniform mesh width `dx`. -/
def IsCellIndex (dx x : ℝ) (j : ℤ) : Prop :=
  cellLeftEdge dx j ≤ x ∧ x < cellRightEdge dx j

@[simp, grind =]
theorem isCellIndex_iff (dx x : ℝ) (j : ℤ) :
    IsCellIndex dx x j ↔ cellLeftEdge dx j ≤ x ∧ x < cellRightEdge dx j := Iff.rfl

/-- Equivalence between `IsCellIndex` and membership in the half-open cell interval. -/
theorem isCellIndex_iff_mem_Ico (dx x : ℝ) (j : ℤ) :
    IsCellIndex dx x j ↔ x ∈ Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j) := Iff.rfl

/-- Explicit index selector $j(x) = \lfloor x / \Delta x + 1/2 \rfloor$ locating $x \in \mathbb{R}$
in the uniform partition of mesh width `dx`. -/
noncomputable def cellIndex (dx x : ℝ) : ℤ :=
  ⌊x / dx + 1 / 2⌋

theorem cellIndex_def (dx x : ℝ) : cellIndex dx x = ⌊x / dx + 1 / 2⌋ := rfl

/-- For positive mesh width $\Delta x > 0$, `cellIndex dx x` satisfies `IsCellIndex dx x`. -/
theorem isCellIndex_cellIndex {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    IsCellIndex dx x (cellIndex dx x) := by
  rw [isCellIndex_iff, cellLeftEdge_def, cellRightEdge_def, cellIndex_def]
  have hlo : (⌊x / dx + 1 / 2⌋ : ℝ) ≤ x / dx + 1 / 2 := Int.floor_le _
  have hhi : x / dx + 1 / 2 < (⌊x / dx + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have h1 : ((⌊x / dx + 1 / 2⌋ : ℝ) - 1 / 2) * dx ≤ (x / dx) * dx :=
      mul_le_mul_of_nonneg_right (by linarith) hdx.le
    rwa [div_mul_cancel₀ _ hdx.ne'] at h1
  · have h2 : (x / dx) * dx < ((⌊x / dx + 1 / 2⌋ : ℝ) + 1 / 2) * dx :=
      mul_lt_mul_of_pos_right (by linarith) hdx
    rwa [div_mul_cancel₀ _ hdx.ne'] at h2

/-- Uniqueness of the containing cell index for positive mesh width $\Delta x > 0$. -/
theorem eq_cellIndex_of_isCellIndex {dx x : ℝ} (hdx : 0 < dx) {j : ℤ}
    (hj : IsCellIndex dx x j) : j = cellIndex dx x := by
  rw [isCellIndex_iff, cellLeftEdge_def, cellRightEdge_def] at hj
  rw [cellIndex_def]
  symm
  rw [Int.floor_eq_iff]
  have h1 : (j : ℝ) - 1 / 2 ≤ x / dx := (le_div_iff₀ hdx).mpr hj.1
  have h2 : x / dx < (j : ℝ) + 1 / 2 := (div_lt_iff₀ hdx).mpr hj.2
  constructor <;> linarith

/-- Characterization of `IsCellIndex` via equality with `cellIndex` when $\Delta x > 0$. -/
theorem isCellIndex_iff_eq_cellIndex {dx x : ℝ} (hdx : 0 < dx) (j : ℤ) :
    IsCellIndex dx x j ↔ j = cellIndex dx x :=
  ⟨eq_cellIndex_of_isCellIndex hdx, fun h ↦ h ▸ isCellIndex_cellIndex hdx x⟩

/-- Every cell center lies in its own cell for $\Delta x > 0$. -/
theorem isCellIndex_cellCenter {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    IsCellIndex dx (cellCenter dx j) j :=
  cellCenter_mem_Ico hdx j

/-- Evaluating `cellIndex` at the center of cell $j$ returns $j$ for $\Delta x > 0$. -/
theorem cellIndex_cellCenter {dx : ℝ} (hdx : 0 < dx) (j : ℤ) :
    cellIndex dx (cellCenter dx j) = j :=
  (eq_cellIndex_of_isCellIndex hdx (isCellIndex_cellCenter hdx j)).symm

/-- Non-vacuity witness: $x = 0$ lies in cell $0$ for unit mesh width $\Delta x = 1$. -/
theorem isCellIndex_one_zero : IsCellIndex 1 0 0 := by
  simpa [cellCenter] using isCellIndex_cellCenter (dx := 1) one_pos 0

/-- Boundary sharpness witness: the right edge $x_{j + 1/2}$ does not belong to cell $j$. -/
theorem not_isCellIndex_rightEdge (dx : ℝ) (j : ℤ) :
    ¬ IsCellIndex dx (cellRightEdge dx j) j := by
  rw [isCellIndex_iff]
  exact fun h ↦ lt_irrefl _ h.2

/-- Non-tautology witness: $x = 1$ does not lie in cell $0$ for unit mesh width $\Delta x = 1$. -/
theorem not_isCellIndex_one_one_zero : ¬ IsCellIndex 1 1 0 := by
  rw [isCellIndex_iff, cellRightEdge_def]; norm_num

end UniformGrid

/-! ### Conservative Finite-Volume Updates and Exact Discrete Conservation -/

section DiscreteConservation

/-- Discrete telescoping sum over an integer interval $\mathrm{Icc}\; j_- \; j_+$ with
$j_- \le j_+$ in any additive commutative group:
$\sum_{j = j_-}^{j_+} (F_j - F_{j - 1}) = F_{j_+} - F_{j_- - 1}$. -/
theorem sum_Icc_sub_pred_int {E : Type*} [AddCommGroup E] (F : ℤ → E) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, (F j - F (j - 1)) = F jMax - F (jMin - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, jMax = jMin + n := ⟨(jMax - jMin).toNat, by omega⟩
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc jMin (jMin + (n + 1 : ℕ)) =
        insert (jMin + (n + 1 : ℕ)) (Finset.Icc jMin (jMin + n)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : jMin + (n + 1 : ℕ) ∉ Finset.Icc jMin (jMin + n) := by
      simp only [Finset.mem_Icc, not_and, not_le]; omega
    have hpred : jMin + (n + 1 : ℕ) - 1 = jMin + n := by omega
    rw [hIcc, Finset.sum_insert hnotmem, ih, hpred]
    abel

section ConservativeUpdate

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Explicit conservative finite-volume update
$u_j^{n+1} = u_j^n - \frac{\Delta t}{\Delta x}(F_{j + 1/2}^n - F_{j - 1/2}^n)$, where `F j`
denotes the numerical flux across interface $j + 1/2$. -/
noncomputable def conservativeUpdate (dt dx : ℝ) (u F : ℤ → E) (j : ℤ) : E :=
  u j - (dt / dx) • (F j - F (j - 1))

theorem conservativeUpdate_def (dt dx : ℝ) (u F : ℤ → E) (j : ℤ) :
    conservativeUpdate dt dx u F j = u j - (dt / dx) • (F j - F (j - 1)) := rfl

@[simp, grind =]
theorem conservativeUpdate_zero_dt (dx : ℝ) (u F : ℤ → E) (j : ℤ) :
    conservativeUpdate 0 dx u F j = u j := by
  simp [conservativeUpdate]

/-- A constant discrete profile with a constant numerical flux is preserved by
`conservativeUpdate`. -/
@[simp]
theorem conservativeUpdate_const (dt dx : ℝ) (c f0 : E) (j : ℤ) :
    conservativeUpdate dt dx (fun _ ↦ c) (fun _ ↦ f0) j = c := by
  simp [conservativeUpdate]

/-- A spatially constant numerical flux leaves any discrete profile unchanged. -/
theorem conservativeUpdate_const_flux (dt dx : ℝ) (u : ℤ → E) (f0 : E) (j : ℤ) :
    conservativeUpdate dt dx u (fun _ ↦ f0) j = u j := by
  simp [conservativeUpdate]

/-- Exact discrete conservation law over a finite integer cell interval $[j_-, j_+]$:
$\sum_{j = j_-}^{j_+} u_j^{n+1} = \sum_{j = j_-}^{j_+} u_j^n -
\frac{\Delta t}{\Delta x}(F_{j_+} - F_{j_- - 1})$. -/
theorem sum_Icc_conservativeUpdate (dt dx : ℝ) (u F : ℤ → E) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) :
    ∑ j ∈ Finset.Icc jMin jMax, conservativeUpdate dt dx u F j =
      (∑ j ∈ Finset.Icc jMin jMax, u j) - (dt / dx) • (F jMax - F (jMin - 1)) := by
  simp_rw [conservativeUpdate_def]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, sum_Icc_sub_pred_int F h]

/-- Total discrete mass conservation on $[j_-, j_+]$ whenever the outgoing boundary flux $F_{j_+}$
equals the incoming boundary flux $F_{j_- - 1}$. -/
theorem sum_Icc_conservativeUpdate_eq_of_flux_eq (dt dx : ℝ) (u F : ℤ → E) {jMin jMax : ℤ}
    (h : jMin ≤ jMax) (hF : F jMax = F (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, conservativeUpdate dt dx u F j =
      ∑ j ∈ Finset.Icc jMin jMax, u j := by
  rw [sum_Icc_conservativeUpdate dt dx u F h, hF, sub_self, smul_zero, sub_zero]

end ConservativeUpdate

end DiscreteConservation

/-! ### Global Lax–Friedrichs Numerical Flux and CFL Stability Condition -/

section LaxFriedrichsAndCFL

section LaxFriedrichsFlux

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Global Lax–Friedrichs numerical flux
$F_{\mathrm{LF}}(u_L, u_R) = \frac{1}{2}\bigl(f(u_L) + f(u_R) - L\,(u_R - u_L)\bigr)$
for a physical flux $f : E \to E$ and numerical dissipation coefficient $L \in \mathbb{R}$. -/
noncomputable def laxFriedrichsFlux (f : E → E) (L : ℝ) (uL uR : E) : E :=
  (1 / 2 : ℝ) • (f uL + f uR - L • (uR - uL))

theorem laxFriedrichsFlux_def (f : E → E) (L : ℝ) (uL uR : E) :
    laxFriedrichsFlux f L uL uR = (1 / 2 : ℝ) • (f uL + f uR - L • (uR - uL)) := rfl

/-- Consistency of the global Lax–Friedrichs numerical flux: $F_{\mathrm{LF}}(u, u) = f(u)$. -/
@[simp, grind =]
theorem laxFriedrichsFlux_self (f : E → E) (L : ℝ) (u : E) :
    laxFriedrichsFlux f L u u = f u := by
  rw [laxFriedrichsFlux_def, sub_self, smul_zero, sub_zero, smul_add, ← add_smul]
  norm_num

/-- At zero numerical viscosity $L = 0$, the Lax–Friedrichs flux reduces to the centered average
$\frac{1}{2}(f(u_L) + f(u_R))$. -/
@[simp, grind =]
theorem laxFriedrichsFlux_zero_viscosity (f : E → E) (uL uR : E) :
    laxFriedrichsFlux f 0 uL uR = (1 / 2 : ℝ) • (f uL + f uR) := by
  simp [laxFriedrichsFlux]

/-- Constant-state preservation for a conservative finite-volume update with global
Lax–Friedrichs numerical flux. -/
theorem conservativeUpdate_laxFriedrichsFlux_const (dt dx : ℝ) (f : E → E) (L : ℝ) (c : E)
    (j : ℤ) :
    conservativeUpdate dt dx (fun _ ↦ c) (fun _ ↦ laxFriedrichsFlux f L c c) j = c := by
  simp

/-- Constant-state preservation for any discrete profile `u` satisfying `∀ k, u k = c` under the
global Lax–Friedrichs conservative update. -/
theorem conservativeUpdate_laxFriedrichsFlux_of_const (dt dx : ℝ) (f : E → E) (L : ℝ)
    {u : ℤ → E} {c : E} (hu : ∀ k, u k = c) (j : ℤ) :
    conservativeUpdate dt dx u (fun k ↦ laxFriedrichsFlux f L (u k) (u (k + 1))) j = c := by
  simp [conservativeUpdate, hu]

end LaxFriedrichsFlux

/-- Explicit CFL time step $\Delta t = \nu\,\Delta x / L$ for Courant number `ν`, mesh width
`dx`, and maximum wave speed `maxWaveSpeed`. -/
noncomputable def cflTimeStep (ν dx maxWaveSpeed : ℝ) : ℝ :=
  ν * dx / maxWaveSpeed

theorem cflTimeStep_def (ν dx maxWaveSpeed : ℝ) :
    cflTimeStep ν dx maxWaveSpeed = ν * dx / maxWaveSpeed := rfl

/-- Positivity of `cflTimeStep` when $\nu > 0$, $\Delta x > 0$, and $L > 0$. -/
theorem cflTimeStep_pos {ν dx maxWaveSpeed : ℝ} (hν : 0 < ν) (hdx : 0 < dx)
    (hL : 0 < maxWaveSpeed) : 0 < cflTimeStep ν dx maxWaveSpeed :=
  div_pos (mul_pos hν hdx) hL

/-- Exact wave-propagation identity $\Delta t \cdot L = \nu\,\Delta x$ for `cflTimeStep` whenever
$L \neq 0$. -/
theorem cflTimeStep_mul_eq {ν dx maxWaveSpeed : ℝ} (hL : maxWaveSpeed ≠ 0) :
    cflTimeStep ν dx maxWaveSpeed * maxWaveSpeed = ν * dx :=
  div_mul_cancel₀ (ν * dx) hL

/-- Single-cell propagation bound $\Delta t \cdot L \le \Delta x$ for `cflTimeStep` when
$\nu \le 1$, $\Delta x \ge 0$, and $L \neq 0$. -/
theorem cflTimeStep_mul_le_dx {ν dx maxWaveSpeed : ℝ} (hν : ν ≤ 1) (hdx : 0 ≤ dx)
    (hL : maxWaveSpeed ≠ 0) : cflTimeStep ν dx maxWaveSpeed * maxWaveSpeed ≤ dx := by
  rw [cflTimeStep_mul_eq hL]; nlinarith

/-- Standard explicit CFL stability condition: $\Delta t > 0$, $\Delta x > 0$,
$L \ge 0$, $0 < \nu \le 1$, and $\Delta t \cdot L \le \nu\,\Delta x$. -/
def SatisfiesCFLCondition (dt dx maxWaveSpeed ν : ℝ) : Prop :=
  0 < dt ∧ 0 < dx ∧ 0 ≤ maxWaveSpeed ∧ 0 < ν ∧ ν ≤ 1 ∧ dt * maxWaveSpeed ≤ ν * dx

@[simp, grind =]
theorem satisfiesCFLCondition_iff (dt dx maxWaveSpeed ν : ℝ) :
    SatisfiesCFLCondition dt dx maxWaveSpeed ν ↔
      0 < dt ∧ 0 < dx ∧ 0 ≤ maxWaveSpeed ∧ 0 < ν ∧ ν ≤ 1 ∧ dt * maxWaveSpeed ≤ ν * dx := Iff.rfl

namespace SatisfiesCFLCondition

variable {dt dx maxWaveSpeed ν : ℝ}

/-- Strict positivity of the time step $\Delta t$. -/
theorem dt_pos (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) : 0 < dt := h.1

/-- Strict positivity of the spatial mesh width $\Delta x$. -/
theorem dx_pos (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) : 0 < dx := h.2.1

/-- Nonnegativity of the maximum wave speed bound $L$. -/
theorem maxWaveSpeed_nonneg (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) :
    0 ≤ maxWaveSpeed := h.2.2.1

/-- Strict positivity of the Courant number $\nu$. -/
theorem cfl_pos (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) : 0 < ν := h.2.2.2.1

/-- Upper bound $\nu \le 1$ on the Courant number. -/
theorem cfl_le_one (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) : ν ≤ 1 := h.2.2.2.2.1

/-- Multiplicative CFL inequality $\Delta t \cdot L \le \nu\,\Delta x$. -/
theorem mul_le (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) :
    dt * maxWaveSpeed ≤ ν * dx := h.2.2.2.2.2

/-- Ratio form of the CFL inequality: $(\Delta t / \Delta x)\,L \le \nu$. -/
theorem div_mul_le (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) :
    dt / dx * maxWaveSpeed ≤ ν := by
  rw [div_mul_eq_mul_div, div_le_iff₀ h.dx_pos]
  exact h.mul_le

/-- Unit Courant bound $(\Delta t / \Delta x)\,L \le 1$. -/
theorem div_mul_le_one (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) :
    dt / dx * maxWaveSpeed ≤ 1 :=
  h.div_mul_le.trans h.cfl_le_one

/-- Monotonicity of `SatisfiesCFLCondition` under enlarging the Courant number within $(0, 1]$. -/
theorem mono_cfl {ν' : ℝ} (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) (hν : ν ≤ ν')
    (hν' : ν' ≤ 1) : SatisfiesCFLCondition dt dx maxWaveSpeed ν' :=
  ⟨h.dt_pos, h.dx_pos, h.maxWaveSpeed_nonneg, h.cfl_pos.trans_le hν, hν',
    h.mul_le.trans (mul_le_mul_of_nonneg_right hν h.dx_pos.le)⟩

/-- Monotonicity of `SatisfiesCFLCondition` under decreasing the wave speed within $[0, L]$. -/
theorem mono_waveSpeed {L' : ℝ} (h : SatisfiesCFLCondition dt dx maxWaveSpeed ν) (hL0 : 0 ≤ L')
    (hL : L' ≤ maxWaveSpeed) : SatisfiesCFLCondition dt dx L' ν :=
  ⟨h.dt_pos, h.dx_pos, hL0, h.cfl_pos, h.cfl_le_one,
    (mul_le_mul_of_nonneg_left hL h.dt_pos.le).trans h.mul_le⟩

end SatisfiesCFLCondition

/-- The explicit time step `cflTimeStep ν dx maxWaveSpeed` satisfies `SatisfiesCFLCondition`
whenever $0 < \nu \le 1$, $\Delta x > 0$, and $L > 0$. -/
theorem satisfiesCFLCondition_cflTimeStep {ν dx maxWaveSpeed : ℝ} (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hdx : 0 < dx) (hL : 0 < maxWaveSpeed) :
    SatisfiesCFLCondition (cflTimeStep ν dx maxWaveSpeed) dx maxWaveSpeed ν :=
  ⟨cflTimeStep_pos hν hdx hL, hdx, hL.le, hν, hν1, (cflTimeStep_mul_eq hL.ne').le⟩

/-- Non-vacuity witness: $(\Delta t, \Delta x, L, \nu) = (1/2, 1, 1, 1/2)$ satisfies the CFL
condition. -/
theorem satisfiesCFLCondition_half_one_one_half :
    SatisfiesCFLCondition (1 / 2) 1 1 (1 / 2) := by
  rw [satisfiesCFLCondition_iff]; norm_num

/-- Non-tautology witness: $(\Delta t, \Delta x, L, \nu) = (2, 1, 1, 1/2)$ violates the CFL bound
despite positive step sizes and $\nu \in (0, 1]$. -/
theorem not_satisfiesCFLCondition_exceed_bound :
    ¬ SatisfiesCFLCondition 2 1 1 (1 / 2) := by
  rw [satisfiesCFLCondition_iff]; norm_num

end LaxFriedrichsAndCFL

/-! ### Finite-Difference Derivative Selectors -/

section FiniteDifferenceSelectors

section FiniteDifferences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Forward one-sided finite difference $(u_{j + 1} - u_j) / \Delta x$ on a uniform grid of mesh
width `dx`. -/
noncomputable def forwardDiff (dx : ℝ) (u : ℤ → E) (j : ℤ) : E :=
  dx⁻¹ • (u (j + 1) - u j)

/-- Backward one-sided finite difference $(u_j - u_{j - 1}) / \Delta x$ on a uniform grid of mesh
width `dx`. -/
noncomputable def backwardDiff (dx : ℝ) (u : ℤ → E) (j : ℤ) : E :=
  dx⁻¹ • (u j - u (j - 1))

/-- Centered finite difference $(u_{j + 1} - u_{j - 1}) / (2\,\Delta x)$ on a uniform grid of mesh
width `dx`. -/
noncomputable def centralDiff (dx : ℝ) (u : ℤ → E) (j : ℤ) : E :=
  (2 * dx)⁻¹ • (u (j + 1) - u (j - 1))

theorem forwardDiff_def (dx : ℝ) (u : ℤ → E) (j : ℤ) :
    forwardDiff dx u j = dx⁻¹ • (u (j + 1) - u j) := rfl

theorem backwardDiff_def (dx : ℝ) (u : ℤ → E) (j : ℤ) :
    backwardDiff dx u j = dx⁻¹ • (u j - u (j - 1)) := rfl

theorem centralDiff_def (dx : ℝ) (u : ℤ → E) (j : ℤ) :
    centralDiff dx u j = (2 * dx)⁻¹ • (u (j + 1) - u (j - 1)) := rfl

/-- Index-shift identity: the backward difference at $j$ equals the forward difference at $j - 1$.
-/
theorem backwardDiff_eq_forwardDiff_sub_one (dx : ℝ) (u : ℤ → E) (j : ℤ) :
    backwardDiff dx u j = forwardDiff dx u (j - 1) := by
  rw [backwardDiff_def, forwardDiff_def, sub_add_cancel]

/-- The centered difference is the arithmetic average of the forward and backward differences. -/
theorem centralDiff_eq_avg_forward_backward (dx : ℝ) (u : ℤ → E) (j : ℤ) :
    centralDiff dx u j = (1 / 2 : ℝ) • (forwardDiff dx u j + backwardDiff dx u j) := by
  rw [centralDiff_def, forwardDiff_def, backwardDiff_def, ← smul_add, sub_add_sub_cancel,
    smul_smul, mul_inv_rev, mul_comm, one_div]

@[simp]
theorem forwardDiff_const (dx : ℝ) (c : E) (j : ℤ) :
    forwardDiff dx (fun _ ↦ c) j = 0 := by simp [forwardDiff]

@[simp]
theorem backwardDiff_const (dx : ℝ) (c : E) (j : ℤ) :
    backwardDiff dx (fun _ ↦ c) j = 0 := by simp [backwardDiff]

@[simp]
theorem centralDiff_const (dx : ℝ) (c : E) (j : ℤ) :
    centralDiff dx (fun _ ↦ c) j = 0 := by simp [centralDiff]

/-- Exactness of `forwardDiff` on affine profiles $x \mapsto x \cdot m + c$ for $\Delta x \neq 0$.
-/
theorem forwardDiff_affine {dx : ℝ} (hdx : dx ≠ 0) (m c : E) (j : ℤ) :
    forwardDiff dx (fun k ↦ cellCenter dx k • m + c) j = m := by
  rw [forwardDiff_def, add_sub_add_right_eq_sub, ← sub_smul, cellCenter_def, cellCenter_def,
    Int.cast_add, Int.cast_one]
  have h : ((j : ℝ) + 1) * dx - (j : ℝ) * dx = dx := by ring
  rw [h, smul_smul, inv_mul_cancel₀ hdx, one_smul]

/-- Exactness of `backwardDiff` on affine profiles $x \mapsto x \cdot m + c$ for $\Delta x \neq 0$.
-/
theorem backwardDiff_affine {dx : ℝ} (hdx : dx ≠ 0) (m c : E) (j : ℤ) :
    backwardDiff dx (fun k ↦ cellCenter dx k • m + c) j = m := by
  rw [backwardDiff_eq_forwardDiff_sub_one, forwardDiff_affine hdx]

/-- Exactness of `centralDiff` on affine profiles $x \mapsto x \cdot m + c$ for $\Delta x \neq 0$.
-/
theorem centralDiff_affine {dx : ℝ} (hdx : dx ≠ 0) (m c : E) (j : ℤ) :
    centralDiff dx (fun k ↦ cellCenter dx k • m + c) j = m := by
  rw [centralDiff_eq_avg_forward_backward, forwardDiff_affine hdx, backwardDiff_affine hdx,
    smul_add, ← add_smul]
  norm_num

end FiniteDifferences

/-- Second-order exactness of `centralDiff` on quadratic polynomials $a x^2 + b x + c$ for
$\Delta x \neq 0$: the centered difference at $x_j$ equals the exact derivative $2 a x_j + b$. -/
theorem centralDiff_quadratic_eq_deriv {dx : ℝ} (hdx : dx ≠ 0) (a b c : ℝ) (j : ℤ) :
    centralDiff dx (fun k ↦ a * cellCenter dx k ^ 2 + b * cellCenter dx k + c) j =
      2 * a * cellCenter dx j + b := by
  rw [centralDiff_def, smul_eq_mul, cellCenter_def, cellCenter_def, cellCenter_def,
    Int.cast_add, Int.cast_sub, Int.cast_one]
  field_simp [hdx]
  ring

/-- Minimum-magnitude derivative selector choosing `a` when $|a| < |b|$ and `b` otherwise. Unlike
`minmod`, this selector does not zero out opposite-sign arguments. -/
noncomputable def minAbsDerivSelector (a b : ℝ) : ℝ :=
  if |a| < |b| then a else b

theorem minAbsDerivSelector_def (a b : ℝ) :
    minAbsDerivSelector a b = if |a| < |b| then a else b := rfl

/-- Magnitude identity: the absolute value of `minAbsDerivSelector a b` is $\min(|a|, |b|)$. -/
theorem abs_minAbsDerivSelector_eq_min (a b : ℝ) :
    |minAbsDerivSelector a b| = min |a| |b| := by
  rw [minAbsDerivSelector_def]
  split_ifs with h
  · exact (min_eq_left h.le).symm
  · exact (min_eq_right (le_of_not_gt h)).symm

/-- Contraction bound against the left argument: $|\mathrm{sel}(a, b)| \le |a|$. -/
theorem abs_minAbsDerivSelector_le_left (a b : ℝ) :
    |minAbsDerivSelector a b| ≤ |a| := by
  rw [abs_minAbsDerivSelector_eq_min]; exact min_le_left _ _

/-- Contraction bound against the right argument: $|\mathrm{sel}(a, b)| \le |b|$. -/
theorem abs_minAbsDerivSelector_le_right (a b : ℝ) :
    |minAbsDerivSelector a b| ≤ |b| := by
  rw [abs_minAbsDerivSelector_eq_min]; exact min_le_right _ _

@[simp, grind =]
theorem minAbsDerivSelector_self (a : ℝ) : minAbsDerivSelector a a = a := by
  simp [minAbsDerivSelector]

@[simp, grind =]
theorem minAbsDerivSelector_zero_left (b : ℝ) : minAbsDerivSelector 0 b = 0 := by
  rw [minAbsDerivSelector_def]
  split_ifs with h
  · rfl
  · rw [abs_zero, not_lt] at h
    exact abs_nonpos_iff.mp h

@[simp, grind =]
theorem minAbsDerivSelector_zero_right (a : ℝ) : minAbsDerivSelector a 0 = 0 := by
  rw [minAbsDerivSelector_def]
  simp [abs_zero, not_lt.mpr (abs_nonneg a)]

/-- Homogeneity of `minAbsDerivSelector` under arbitrary real scaling. -/
theorem minAbsDerivSelector_const_mul (c a b : ℝ) :
    minAbsDerivSelector (c * a) (c * b) = c * minAbsDerivSelector a b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [minAbsDerivSelector_def, minAbsDerivSelector_def, abs_mul, abs_mul]
    have hiff : |c| * |a| < |c| * |b| ↔ |a| < |b| :=
      mul_lt_mul_iff_right₀ (abs_pos.mpr hc)
    by_cases h : |a| < |b|
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

/-- Oddness of `minAbsDerivSelector`: $\mathrm{sel}(-a, -b) = -\mathrm{sel}(a, b)$. -/
theorem minAbsDerivSelector_neg (a b : ℝ) :
    minAbsDerivSelector (-a) (-b) = -minAbsDerivSelector a b := by
  simpa using minAbsDerivSelector_const_mul (-1) a b

/-- Witness distinguishing `minAbsDerivSelector` from `minmod`: opposite-sign inputs are not
zeroed out. -/
theorem minAbsDerivSelector_one_neg_two : minAbsDerivSelector 1 (-2) = 1 := by
  rw [minAbsDerivSelector_def]; norm_num

/-- Exactness of `minAbsDerivSelector` applied to forward and backward differences of an affine
function $x \mapsto a x + b$ for $\Delta x \neq 0$. -/
theorem minAbsDerivSelector_forwardDiff_backwardDiff_affine {dx : ℝ} (hdx : dx ≠ 0)
    (a b : ℝ) (j : ℤ) :
    minAbsDerivSelector
      (forwardDiff dx (fun k ↦ a * cellCenter dx k + b) j)
      (backwardDiff dx (fun k ↦ a * cellCenter dx k + b) j) = a := by
  have hfun : (fun k ↦ a * cellCenter dx k + b) = fun k ↦ cellCenter dx k • a + b := by
    funext k; simp [mul_comm]
  rw [hfun, forwardDiff_affine hdx, backwardDiff_affine hdx, minAbsDerivSelector_self]

/-- Vanishing of `minAbsDerivSelector` applied to forward and backward differences of a constant
profile. -/
theorem minAbsDerivSelector_forwardDiff_backwardDiff_const (dx c : ℝ) (j : ℤ) :
    minAbsDerivSelector
      (forwardDiff dx (fun _ ↦ c) j)
      (backwardDiff dx (fun _ ↦ c) j) = 0 := by
  simp

end FiniteDifferenceSelectors

end NumericalAnalysis.FiniteVolume
