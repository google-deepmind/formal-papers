/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

/-!
# Two-Dimensional Uniform Cartesian Finite-Volume Grids and Conservation

Reusable 2D Cartesian finite-volume infrastructure built directly on
`PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs`, `ℝ`, `ℤ`, and real vector spaces. All
definitions and theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **2D uniform cell geometry on `ℤ × ℤ`**: cell centers `cellCenter2D`, half-open rectangular
   cells `cellRect2D`, membership predicate `IsCellIndex2D`, explicit floor selector
   `cellIndex2D`, partition existence and uniqueness, and positive, boundary, and negative
   witnesses.
2. **2D exact cell averages over normed real vector spaces**: iterated Bochner interval average
   `cellAverage2DInt`, reduction to iterated 1D `cellAverageInt`, scaling and additivity, constant
   exactness, and centered affine/bilinear exactness (`cellAverage2DInt_bilinear_centered`).
3. **2D conservative flux divergence, update, and exact telescoping**: `conservativeDiv2D` and
   `conservativeUpdate2D` over real modules (`F j k` across `(j + 1/2, k)`, `G j k` across
   `(j, k + 1/2)`), axis-transpose symmetries, 1D reductions (`G = 0` and `F = 0`), nested and
   product `Finset.Icc` telescoping, and matching-boundary discrete mass conservation.
4. **2D split CFL stability condition**: `SatisfiesCFL2D`, projections, directional and total
   Courant bounds, 1D reduction (`bMax = 0`), and positive and negative sharpness witnesses.

## Main definitions

* `NumericalAnalysis.FiniteVolume.cellCenter2D`: 2D uniform cell center $(x_j, y_k)$.
* `NumericalAnalysis.FiniteVolume.cellRect2D`: half-open Cartesian cell
  $[x_{j - 1/2}, x_{j + 1/2}) \times [y_{k - 1/2}, y_{k + 1/2})$.
* `NumericalAnalysis.FiniteVolume.IsCellIndex2D`: predicate testing whether $p \in \mathbb{R}^2$
  lies in cell $(j, k)$.
* `NumericalAnalysis.FiniteVolume.cellIndex2D`: explicit floor-based 2D cell index selector.
* `NumericalAnalysis.FiniteVolume.cellAverage2DInt`: exact iterated Bochner cell average on
  cell $(j, k)$.
* `NumericalAnalysis.FiniteVolume.conservativeDiv2D`: discrete 2D conservative flux divergence.
* `NumericalAnalysis.FiniteVolume.conservativeUpdate2D`: explicit forward-Euler 2D conservative
  finite-volume update.
* `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D`: standard 2D split Courant–Friedrichs–Lewy (CFL)
  stability condition.

## Main results

* **2D grid geometry and partition**:
  `NumericalAnalysis.FiniteVolume.mem_cellRect2D_iff`,
  `NumericalAnalysis.FiniteVolume.cellCenter2D_mem_cellRect2D`,
  `NumericalAnalysis.FiniteVolume.isCellIndex2D_iff_mem_cellRect2D`,
  `NumericalAnalysis.FiniteVolume.isCellIndex2D_cellIndex2D`,
  `NumericalAnalysis.FiniteVolume.eq_cellIndex2D_of_isCellIndex2D`,
  `NumericalAnalysis.FiniteVolume.isCellIndex2D_iff_eq_cellIndex2D`,
  `NumericalAnalysis.FiniteVolume.isCellIndex2D_cellCenter2D`,
  `NumericalAnalysis.FiniteVolume.cellIndex2D_cellCenter2D`,
  `NumericalAnalysis.FiniteVolume.isCellIndex2D_one_one_zero`,
  `NumericalAnalysis.FiniteVolume.not_isCellIndex2D_rightEdge`,
  `NumericalAnalysis.FiniteVolume.not_isCellIndex2D_topEdge`,
  `NumericalAnalysis.FiniteVolume.not_isCellIndex2D_one_one_one_zero`.
* **2D cell-average calculus**:
  `NumericalAnalysis.FiniteVolume.cellAverage2DInt_eq_iterated`,
  `NumericalAnalysis.FiniteVolume.dx_mul_dy_smul_cellAverage2DInt`,
  `NumericalAnalysis.FiniteVolume.cellAverage2DInt_const`,
  `NumericalAnalysis.FiniteVolume.cellAverage2DInt_smul`,
  `NumericalAnalysis.FiniteVolume.cellAverage2DInt_add`,
  `NumericalAnalysis.FiniteVolume.cellAverage2DInt_bilinear_centered`.
* **2D conservative updates and telescoping**:
  `NumericalAnalysis.FiniteVolume.conservativeUpdate2D_eq_sub`,
  `NumericalAnalysis.FiniteVolume.conservativeDiv2D_const`,
  `NumericalAnalysis.FiniteVolume.conservativeUpdate2D_const`,
  `NumericalAnalysis.FiniteVolume.conservativeUpdate2D_const_flux`,
  `NumericalAnalysis.FiniteVolume.conservativeDiv2D_swap`,
  `NumericalAnalysis.FiniteVolume.conservativeUpdate2D_swap`,
  `NumericalAnalysis.FiniteVolume.conservativeDiv2D_zero_right`,
  `NumericalAnalysis.FiniteVolume.conservativeUpdate2D_zero_right`,
  `NumericalAnalysis.FiniteVolume.conservativeUpdate2D_zero_left`,
  `NumericalAnalysis.FiniteVolume.sum_Icc_conservativeDiv2D`,
  `NumericalAnalysis.FiniteVolume.sum_Icc_prod_conservativeDiv2D`,
  `NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate2D`,
  `NumericalAnalysis.FiniteVolume.sum_Icc_prod_conservativeUpdate2D`,
  `NumericalAnalysis.FiniteVolume.sum_Icc_conservativeUpdate2D_eq_of_flux_eq`.
* **2D split CFL bounds and witnesses**:
  `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D.div_mul_le_nu`,
  `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D.div_mul_le_one`,
  `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D.div_mul_left_le_nu`,
  `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D.div_mul_right_le_nu`,
  `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D.swap`,
  `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D.mono_nu`,
  `NumericalAnalysis.FiniteVolume.SatisfiesCFL2D.to_cfl1d`,
  `NumericalAnalysis.FiniteVolume.satisfiesCFL2D_reduction_1d`,
  `NumericalAnalysis.FiniteVolume.satisfiesCFL2D_quarter_one_one`,
  `NumericalAnalysis.FiniteVolume.not_satisfiesCFL2D_exceed_bound`.

## References

* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press, 2002,
  `doi:10.1017/cbo9780511791253`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  Society for Industrial and Applied Mathematics, 2007, `doi:10.1137/1.9780898717839`.
* R. Eymard, T. Gallouët, and R. Herbin, *Finite volume methods*, in *Handbook of Numerical
  Analysis*, Vol. VII, Elsevier, 2000, pp. 713–1018, `doi:10.1016/s1570-8659(00)07005-8`.
* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of Conservation
  Laws*, Springer New York, 1996, `doi:10.1007/978-1-4612-0713-9`.
* Shaoshuai Chu, Alexander Kurganov, Ruixiao Xin, *New Low-Dissipation Central-Upwind Schemes.
  Part II*, arXiv:2405.07620 (2024) (source licensed under CC BY 4.0).

## Tags

finite volume, Cartesian grid, Bochner cell average, conservative scheme, CFL condition
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. 2D Uniform Grid Geometry on $\mathbb{Z} \times \mathbb{Z}$ -/

section UniformGrid2D

/-- Cell center $(x_j, y_k) = (j\,\Delta x, k\,\Delta y)$ of the $(j, k)$-th uniform 2D
Cartesian cell with mesh widths `dx` and `dy`. -/
@[expose] def cellCenter2D (dx dy : ℝ) (j k : ℤ) : ℝ × ℝ :=
  (cellCenter dx j, cellCenter dy k)

/-- Definitional unfolding of `cellCenter2D`. -/
theorem cellCenter2D_def (dx dy : ℝ) (j k : ℤ) :
    cellCenter2D dx dy j k = (cellCenter dx j, cellCenter dy k) := rfl

/-- First coordinate of the 2D cell center `cellCenter2D`. -/
@[simp, grind =]
theorem cellCenter2D_fst (dx dy : ℝ) (j k : ℤ) :
    (cellCenter2D dx dy j k).1 = cellCenter dx j := rfl

/-- Second coordinate of the 2D cell center `cellCenter2D`. -/
@[simp, grind =]
theorem cellCenter2D_snd (dx dy : ℝ) (j k : ℤ) :
    (cellCenter2D dx dy j k).2 = cellCenter dy k := rfl

/-- Origin cell center `(0, 0)` at index `(0, 0)`. -/
@[simp, grind =]
theorem cellCenter2D_zero (dx dy : ℝ) : cellCenter2D dx dy 0 0 = (0, 0) := by
  simp [cellCenter2D_def]

/-- Half-open rectangular cell $[x_{j - 1/2}, x_{j + 1/2}) \times [y_{k - 1/2}, y_{k + 1/2})$
for mesh widths `dx`, `dy` and integer cell indices `(j, k)`. -/
@[expose] noncomputable def cellRect2D (dx dy : ℝ) (j k : ℤ) : Set (ℝ × ℝ) :=
  Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j) ×ˢ
    Set.Ico (cellLeftEdge dy k) (cellRightEdge dy k)

/-- Definitional unfolding of `cellRect2D`. -/
theorem cellRect2D_def (dx dy : ℝ) (j k : ℤ) :
    cellRect2D dx dy j k =
      Set.Ico (cellLeftEdge dx j) (cellRightEdge dx j) ×ˢ
        Set.Ico (cellLeftEdge dy k) (cellRightEdge dy k) := rfl

/-- Membership characterization for the half-open rectangular cell `cellRect2D`. -/
@[simp, grind =]
theorem mem_cellRect2D_iff (dx dy : ℝ) (p : ℝ × ℝ) (j k : ℤ) :
    p ∈ cellRect2D dx dy j k ↔
      (cellLeftEdge dx j ≤ p.1 ∧ p.1 < cellRightEdge dx j) ∧
        (cellLeftEdge dy k ≤ p.2 ∧ p.2 < cellRightEdge dy k) := by
  simp [cellRect2D_def]

/-- For $\Delta x, \Delta y > 0$, cell center $(x_j, y_k)$ belongs to `cellRect2D dx dy j k`. -/
theorem cellCenter2D_mem_cellRect2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (j k : ℤ) :
    cellCenter2D dx dy j k ∈ cellRect2D dx dy j k :=
  ⟨cellCenter_mem_Ico hdx j, cellCenter_mem_Ico hdy k⟩

/-- Predicate asserting that $p = (x, y) \in \mathbb{R}^2$ lies in the half-open $(j, k)$-th
Cartesian cell $[x_{j - 1/2}, x_{j + 1/2}) \times [y_{k - 1/2}, y_{k + 1/2})$. -/
@[expose] def IsCellIndex2D (dx dy : ℝ) (p : ℝ × ℝ) (j k : ℤ) : Prop :=
  IsCellIndex dx p.1 j ∧ IsCellIndex dy p.2 k

/-- Coordinatewise unfolding of `IsCellIndex2D`. -/
theorem isCellIndex2D_def (dx dy : ℝ) (p : ℝ × ℝ) (j k : ℤ) :
    IsCellIndex2D dx dy p j k ↔ IsCellIndex dx p.1 j ∧ IsCellIndex dy p.2 k := Iff.rfl

/-- Interval characterization of `IsCellIndex2D`. -/
@[simp, grind =]
theorem isCellIndex2D_iff (dx dy : ℝ) (p : ℝ × ℝ) (j k : ℤ) :
    IsCellIndex2D dx dy p j k ↔
      (cellLeftEdge dx j ≤ p.1 ∧ p.1 < cellRightEdge dx j) ∧
        (cellLeftEdge dy k ≤ p.2 ∧ p.2 < cellRightEdge dy k) := by
  rw [isCellIndex2D_def, isCellIndex_iff, isCellIndex_iff]

/-- Equivalence between `IsCellIndex2D` and membership in `cellRect2D`. -/
theorem isCellIndex2D_iff_mem_cellRect2D (dx dy : ℝ) (p : ℝ × ℝ) (j k : ℤ) :
    IsCellIndex2D dx dy p j k ↔ p ∈ cellRect2D dx dy j k := by
  rw [isCellIndex2D_iff, mem_cellRect2D_iff]

/-- Explicit 2D cell-index selector $(\lfloor x / \Delta x + 1/2 \rfloor,
\lfloor y / \Delta y + 1/2 \rfloor)$ locating $p \in \mathbb{R}^2$ in the uniform grid. -/
@[expose] noncomputable def cellIndex2D (dx dy : ℝ) (p : ℝ × ℝ) : ℤ × ℤ :=
  (cellIndex dx p.1, cellIndex dy p.2)

/-- Definitional unfolding of `cellIndex2D`. -/
theorem cellIndex2D_def (dx dy : ℝ) (p : ℝ × ℝ) :
    cellIndex2D dx dy p = (cellIndex dx p.1, cellIndex dy p.2) := rfl

/-- First coordinate of the 2D cell-index selector `cellIndex2D`. -/
@[simp, grind =]
theorem cellIndex2D_fst (dx dy : ℝ) (p : ℝ × ℝ) :
    (cellIndex2D dx dy p).1 = cellIndex dx p.1 := rfl

/-- Second coordinate of the 2D cell-index selector `cellIndex2D`. -/
@[simp, grind =]
theorem cellIndex2D_snd (dx dy : ℝ) (p : ℝ × ℝ) :
    (cellIndex2D dx dy p).2 = cellIndex dy p.2 := rfl

/-- For $\Delta x, \Delta y > 0$, `cellIndex2D dx dy p` locates `p`. -/
theorem isCellIndex2D_cellIndex2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (p : ℝ × ℝ) :
    IsCellIndex2D dx dy p (cellIndex2D dx dy p).1 (cellIndex2D dx dy p).2 :=
  ⟨isCellIndex_cellIndex hdx p.1, isCellIndex_cellIndex hdy p.2⟩

/-- Uniqueness of the containing 2D cell index for $\Delta x, \Delta y > 0$. -/
theorem eq_cellIndex2D_of_isCellIndex2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {p : ℝ × ℝ} {j k : ℤ} (hjk : IsCellIndex2D dx dy p j k) :
    (j, k) = cellIndex2D dx dy p := by
  rw [isCellIndex2D_def] at hjk
  rw [cellIndex2D_def, Prod.ext_iff]
  exact ⟨eq_cellIndex_of_isCellIndex hdx hjk.1, eq_cellIndex_of_isCellIndex hdy hjk.2⟩

/-- Characterization of `IsCellIndex2D` via equality with `cellIndex2D` for
$\Delta x, \Delta y > 0$. -/
theorem isCellIndex2D_iff_eq_cellIndex2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (p : ℝ × ℝ) (j k : ℤ) :
    IsCellIndex2D dx dy p j k ↔ (j, k) = cellIndex2D dx dy p :=
  ⟨eq_cellIndex2D_of_isCellIndex2D hdx hdy, fun h ↦ by
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    rw [h1, h2]
    exact isCellIndex2D_cellIndex2D hdx hdy p⟩

/-- Every cell center lies in its own 2D cell for $\Delta x, \Delta y > 0$. -/
theorem isCellIndex2D_cellCenter2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (j k : ℤ) :
    IsCellIndex2D dx dy (cellCenter2D dx dy j k) j k :=
  ⟨isCellIndex_cellCenter hdx j, isCellIndex_cellCenter hdy k⟩

/-- Evaluating `cellIndex2D` at the center of cell $(j, k)$ returns $(j, k)$ for
$\Delta x, \Delta y > 0$. -/
theorem cellIndex2D_cellCenter2D {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (j k : ℤ) :
    cellIndex2D dx dy (cellCenter2D dx dy j k) = (j, k) :=
  (eq_cellIndex2D_of_isCellIndex2D hdx hdy (isCellIndex2D_cellCenter2D hdx hdy j k)).symm

/-- Non-vacuity witness: $(0, 0)$ lies in cell $(0, 0)$ for unit mesh widths
$\Delta x = \Delta y = 1$. -/
theorem isCellIndex2D_one_one_zero : IsCellIndex2D 1 1 (0, 0) 0 0 := by
  simpa using isCellIndex2D_cellCenter2D (dx := 1) (dy := 1) one_pos one_pos 0 0

/-- Right-edge sharpness witness: no point on $x = x_{j + 1/2}$ belongs to cell $(j, k)$. -/
theorem not_isCellIndex2D_rightEdge (dx dy y : ℝ) (j k : ℤ) :
    ¬ IsCellIndex2D dx dy (cellRightEdge dx j, y) j k := fun h ↦
  not_isCellIndex_rightEdge dx j h.1

/-- Top-edge sharpness witness: no point on $y = y_{k + 1/2}$ belongs to cell $(j, k)$. -/
theorem not_isCellIndex2D_topEdge (dx dy x : ℝ) (j k : ℤ) :
    ¬ IsCellIndex2D dx dy (x, cellRightEdge dy k) j k := fun h ↦
  not_isCellIndex_rightEdge dy k h.2

/-- Non-tautology witness: $(1, 0)$ does not lie in cell $(0, 0)$ for $\Delta x = \Delta y = 1$,
even though its second coordinate lies in cell $0$. -/
theorem not_isCellIndex2D_one_one_one_zero : ¬ IsCellIndex2D 1 1 (1, 0) 0 0 := fun h ↦
  not_isCellIndex_one_one_zero h.1

end UniformGrid2D

/-! ### 2. 2D Exact Cell Averages over Normed Real Vector Spaces -/

section CellAverage2D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Centered linear offset $z - x_l$ integrates to zero over $[x_{l - 1/2}, x_{l + 1/2}]$. -/
private lemma intervalIntegral_sub_cellCenter_eq_zero (dz : ℝ) (l : ℤ) :
    ∫ z in cellLeftEdge dz l..cellRightEdge dz l, (z - cellCenter dz l) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t) (cellCenter dz l)]
  have hL : cellLeftEdge dz l - cellCenter dz l = -(dz / 2) := by
    rw [cellLeftEdge_def, cellCenter_def]
    ring
  have hR : cellRightEdge dz l - cellCenter dz l = dz / 2 := by
    rw [cellRightEdge_def, cellCenter_def]
    ring
  rw [hL, hR]
  have hsym : ∫ t in -(dz / 2)..(dz / 2), t = -∫ t in -(dz / 2)..(dz / 2), t := by
    calc
      ∫ t in -(dz / 2)..(dz / 2), t
        = ∫ t in -(dz / 2)..(dz / 2), -(-t) := by simp
      _ = -∫ t in -(dz / 2)..(dz / 2), (-t) := intervalIntegral.integral_neg
      _ = -∫ t in -(dz / 2)..(dz / 2), t := by
        rw [intervalIntegral.integral_comp_neg (fun t : ℝ ↦ t), neg_neg]
  linarith

/-- Interval integral of a centered affine function $a + (z - z_l) \cdot s$ over cell $l$. -/
private lemma intervalIntegral_const_add_centered_smul [CompleteSpace E]
    (dz : ℝ) (l : ℤ) (a s : E) :
    ∫ z in cellLeftEdge dz l..cellRightEdge dz l, (a + (z - cellCenter dz l) • s) = dz • a := by
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ a) MeasureTheory.volume
      (cellLeftEdge dz l) (cellRightEdge dz l) := intervalIntegrable_const
  have hi2 : IntervalIntegrable (fun z : ℝ ↦ (z - cellCenter dz l) • s) MeasureTheory.volume
      (cellLeftEdge dz l) (cellRightEdge dz l) :=
    ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const,
    cellRightEdge_sub_cellLeftEdge, intervalIntegral.integral_smul_const,
    intervalIntegral_sub_cellCenter_eq_zero, zero_smul, add_zero]

/-- Exact 2D cell average
$\frac{1}{\Delta x\,\Delta y}\int_{x_{j - 1/2}}^{x_{j + 1/2}} \int_{y_{k - 1/2}}^{y_{k + 1/2}}
u(x, y)\,dy\,dx$ on the $(j, k)$-th uniform Cartesian cell. -/
@[expose] noncomputable def cellAverage2DInt (dx dy : ℝ) (u : ℝ → ℝ → E) (j k : ℤ) : E :=
  (dx * dy)⁻¹ • ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
    ∫ y in cellLeftEdge dy k..cellRightEdge dy k, u x y

/-- Definitional unfolding of `cellAverage2DInt`. -/
theorem cellAverage2DInt_def (dx dy : ℝ) (u : ℝ → ℝ → E) (j k : ℤ) :
    cellAverage2DInt dx dy u j k =
      (dx * dy)⁻¹ • ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        ∫ y in cellLeftEdge dy k..cellRightEdge dy k, u x y := rfl

/-- Reduction of the 2D exact cell average to iterated 1D `cellAverageInt` averages. -/
theorem cellAverage2DInt_eq_iterated (dx dy : ℝ) (u : ℝ → ℝ → E) (j k : ℤ) :
    cellAverage2DInt dx dy u j k =
      cellAverageInt dx (fun x ↦ cellAverageInt dy (u x) k) j := by
  rw [cellAverage2DInt_def, cellAverageInt_def]
  simp_rw [cellAverageInt_def]
  rw [intervalIntegral.integral_smul, smul_smul, mul_inv]

/-- Exact 2D cell average of the zero function vanishes. -/
@[simp, grind =]
theorem cellAverage2DInt_zero (dx dy : ℝ) (j k : ℤ) :
    cellAverage2DInt dx dy (fun _ _ ↦ (0 : E)) j k = 0 := by
  simp [cellAverage2DInt_def]

/-- Scaling `cellAverage2DInt` by $\Delta x\,\Delta y \neq 0$ recovers the iterated integral. -/
theorem dx_mul_dy_smul_cellAverage2DInt {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (u : ℝ → ℝ → E) (j k : ℤ) :
    (dx * dy) • cellAverage2DInt dx dy u j k =
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        ∫ y in cellLeftEdge dy k..cellRightEdge dy k, u x y := by
  rw [cellAverage2DInt_def, smul_smul, mul_inv_cancel₀ (mul_ne_zero hdx hdy), one_smul]

/-- For $\Delta x, \Delta y \neq 0$ and complete $E$, the 2D cell average of a constant equals
that constant. -/
theorem cellAverage2DInt_const [CompleteSpace E] {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c : E) (j k : ℤ) : cellAverage2DInt dx dy (fun _ _ ↦ c) j k = c := by
  rw [cellAverage2DInt_eq_iterated]
  simp_rw [cellAverageInt_const hdy c k]
  exact cellAverageInt_const hdx c j

/-- Scalar linearity of `cellAverage2DInt`. -/
theorem cellAverage2DInt_smul (dx dy r : ℝ) (u : ℝ → ℝ → E) (j k : ℤ) :
    cellAverage2DInt dx dy (fun x y ↦ r • u x y) j k = r • cellAverage2DInt dx dy u j k := by
  rw [cellAverage2DInt_def, cellAverage2DInt_def]
  simp_rw [intervalIntegral.integral_smul]
  exact smul_comm _ _ _

/-- Additivity of `cellAverage2DInt` under explicit slice and outer integrability hypotheses. -/
theorem cellAverage2DInt_add {dx dy : ℝ} {u v : ℝ → ℝ → E} {j k : ℤ}
    (huY : ∀ x ∈ Set.uIcc (cellLeftEdge dx j) (cellRightEdge dx j),
      IntervalIntegrable (u x) MeasureTheory.volume (cellLeftEdge dy k) (cellRightEdge dy k))
    (hvY : ∀ x ∈ Set.uIcc (cellLeftEdge dx j) (cellRightEdge dx j),
      IntervalIntegrable (v x) MeasureTheory.volume (cellLeftEdge dy k) (cellRightEdge dy k))
    (huX : IntervalIntegrable (fun x ↦ ∫ y in cellLeftEdge dy k..cellRightEdge dy k, u x y)
      MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j))
    (hvX : IntervalIntegrable (fun x ↦ ∫ y in cellLeftEdge dy k..cellRightEdge dy k, v x y)
      MeasureTheory.volume (cellLeftEdge dx j) (cellRightEdge dx j)) :
    cellAverage2DInt dx dy (fun x y ↦ u x y + v x y) j k =
      cellAverage2DInt dx dy u j k + cellAverage2DInt dx dy v j k := by
  rw [cellAverage2DInt_def, cellAverage2DInt_def, cellAverage2DInt_def]
  have hcongr :
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        ∫ y in cellLeftEdge dy k..cellRightEdge dy k, (u x y + v x y) =
      ∫ x in cellLeftEdge dx j..cellRightEdge dx j,
        ((∫ y in cellLeftEdge dy k..cellRightEdge dy k, u x y) +
          ∫ y in cellLeftEdge dy k..cellRightEdge dy k, v x y) :=
    intervalIntegral.integral_congr fun x hx ↦
      intervalIntegral.integral_add (huY x hx) (hvY x hx)
  rw [hcongr, intervalIntegral.integral_add huX hvX, smul_add]

/-- Exactness of `cellAverage2DInt` on centered affine profiles
$c + (x - x_j)\,s_x + (y - y_k)\,s_y$ for $\Delta x, \Delta y \neq 0$ and complete $E$. -/
theorem cellAverage2DInt_bilinear_centered [CompleteSpace E] {dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0) (c sx sy : E) (j k : ℤ) :
    cellAverage2DInt dx dy
      (fun x y ↦ c + (x - cellCenter dx j) • sx + (y - cellCenter dy k) • sy) j k = c := by
  rw [cellAverage2DInt_def]
  have hinner : ∀ x : ℝ,
      ∫ y in cellLeftEdge dy k..cellRightEdge dy k,
        (c + (x - cellCenter dx j) • sx + (y - cellCenter dy k) • sy) =
      dy • (c + (x - cellCenter dx j) • sx) :=
    fun x ↦ intervalIntegral_const_add_centered_smul dy k (c + (x - cellCenter dx j) • sx) sy
  simp_rw [hinner]
  rw [intervalIntegral.integral_smul, intervalIntegral_const_add_centered_smul dx j c sx,
    smul_smul, smul_smul, mul_assoc, mul_comm dy dx, inv_mul_cancel₀ (mul_ne_zero hdx hdy),
    one_smul]

end CellAverage2D

/-! ### 3. 2D Conservative Flux Divergence, Explicit Update, and Telescoping -/

section Conservative2D

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Discrete 2D conservative flux divergence
$-\bigl(\Delta x^{-1}(F_{j, k} - F_{j - 1, k}) + \Delta y^{-1}(G_{j, k} - G_{j, k - 1})\bigr)$,
where `F j k` crosses interface $(j + 1/2, k)$ and `G j k` crosses $(j, k + 1/2)$. -/
@[expose] noncomputable def conservativeDiv2D (dx dy : ℝ) (F G : ℤ → ℤ → E) (j k : ℤ) : E :=
  -(dx⁻¹ • (F j k - F (j - 1) k) + dy⁻¹ • (G j k - G j (k - 1)))

/-- Definitional unfolding of `conservativeDiv2D`. -/
theorem conservativeDiv2D_def (dx dy : ℝ) (F G : ℤ → ℤ → E) (j k : ℤ) :
    conservativeDiv2D dx dy F G j k =
      -(dx⁻¹ • (F j k - F (j - 1) k) + dy⁻¹ • (G j k - G j (k - 1))) := rfl

/-- Explicit 2D conservative finite-volume update $u_{j,k}^{n+1} = u_{j,k}^n +
\Delta t\,\mathrm{div}_{2D}(F, G)_{j,k}$. -/
@[expose] noncomputable def conservativeUpdate2D (dt dx dy : ℝ) (u F G : ℤ → ℤ → E)
    (j k : ℤ) : E :=
  u j k + dt • conservativeDiv2D dx dy F G j k

/-- Definitional unfolding of `conservativeUpdate2D`. -/
theorem conservativeUpdate2D_def (dt dx dy : ℝ) (u F G : ℤ → ℤ → E) (j k : ℤ) :
    conservativeUpdate2D dt dx dy u F G j k =
      u j k + dt • conservativeDiv2D dx dy F G j k := rfl

/-- Difference form of `conservativeUpdate2D` with $\Delta t/\Delta x$ and $\Delta t/\Delta y$
coefficients matching 1D `conservativeUpdate`. -/
theorem conservativeUpdate2D_eq_sub (dt dx dy : ℝ) (u F G : ℤ → ℤ → E) (j k : ℤ) :
    conservativeUpdate2D dt dx dy u F G j k =
      u j k - ((dt / dx) • (F j k - F (j - 1) k) + (dt / dy) • (G j k - G j (k - 1))) := by
  rw [conservativeUpdate2D_def, conservativeDiv2D_def, smul_neg, ← sub_eq_add_neg,
    smul_add, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]

/-- Spatially constant numerical fluxes produce zero 2D conservative flux divergence. -/
@[simp]
theorem conservativeDiv2D_const (dx dy : ℝ) (f0 g0 : E) (j k : ℤ) :
    conservativeDiv2D dx dy (fun _ _ ↦ f0) (fun _ _ ↦ g0) j k = 0 := by
  simp [conservativeDiv2D_def]

/-- Explicit 2D conservative update with zero time step leaves `u` unchanged. -/
@[simp, grind =]
theorem conservativeUpdate2D_zero_dt (dx dy : ℝ) (u F G : ℤ → ℤ → E) (j k : ℤ) :
    conservativeUpdate2D 0 dx dy u F G j k = u j k := by
  simp [conservativeUpdate2D_def]

/-- A constant 2D profile with constant numerical fluxes is preserved by
`conservativeUpdate2D`. -/
@[simp]
theorem conservativeUpdate2D_const (dt dx dy : ℝ) (c f0 g0 : E) (j k : ℤ) :
    conservativeUpdate2D dt dx dy (fun _ _ ↦ c) (fun _ _ ↦ f0) (fun _ _ ↦ g0) j k = c := by
  simp [conservativeUpdate2D_def]

/-- Spatially constant numerical fluxes leave any 2D discrete profile unchanged. -/
theorem conservativeUpdate2D_const_flux (dt dx dy : ℝ) (u : ℤ → ℤ → E) (f0 g0 : E)
    (j k : ℤ) :
    conservativeUpdate2D dt dx dy u (fun _ _ ↦ f0) (fun _ _ ↦ g0) j k = u j k := by
  simp [conservativeUpdate2D_def]

/-- Axis-transpose symmetry of `conservativeDiv2D` under swapping $x \leftrightarrow y$,
$F \leftrightarrow G^{\top}$, and $j \leftrightarrow k$. -/
theorem conservativeDiv2D_swap (dx dy : ℝ) (F G : ℤ → ℤ → E) (j k : ℤ) :
    conservativeDiv2D dy dx (fun k' j' ↦ G j' k') (fun k' j' ↦ F j' k') k j =
      conservativeDiv2D dx dy F G j k := by
  rw [conservativeDiv2D_def, conservativeDiv2D_def, add_comm]

/-- Axis-transpose symmetry of `conservativeUpdate2D` under swapping $x \leftrightarrow y$,
$F \leftrightarrow G^{\top}$, and $j \leftrightarrow k$. -/
theorem conservativeUpdate2D_swap (dt dx dy : ℝ) (u F G : ℤ → ℤ → E) (j k : ℤ) :
    conservativeUpdate2D dt dy dx (fun k' j' ↦ u j' k') (fun k' j' ↦ G j' k')
        (fun k' j' ↦ F j' k') k j =
      conservativeUpdate2D dt dx dy u F G j k := by
  rw [conservativeUpdate2D_def, conservativeUpdate2D_def, conservativeDiv2D_swap]

/-- Exact 1D reduction of `conservativeDiv2D` when the $y$-flux vanishes identically (`G = 0`). -/
theorem conservativeDiv2D_zero_right (dx dy : ℝ) (F : ℤ → ℤ → E) (j k : ℤ) :
    conservativeDiv2D dx dy F 0 j k = -(dx⁻¹ • (F j k - F (j - 1) k)) := by
  simp [conservativeDiv2D_def]

/-- Exact 1D reduction of `conservativeUpdate2D` when `G = 0`, recovering `conservativeUpdate`
along row `k`. -/
theorem conservativeUpdate2D_zero_right (dt dx dy : ℝ) (u F : ℤ → ℤ → E) (j k : ℤ) :
    conservativeUpdate2D dt dx dy u F 0 j k =
      conservativeUpdate dt dx (fun j' ↦ u j' k) (fun j' ↦ F j' k) j := by
  rw [conservativeUpdate2D_eq_sub, conservativeUpdate_def]
  simp

/-- Exact 1D reduction of `conservativeUpdate2D` when `F = 0`, recovering `conservativeUpdate`
along column `j`. -/
theorem conservativeUpdate2D_zero_left (dt dx dy : ℝ) (u G : ℤ → ℤ → E) (j k : ℤ) :
    conservativeUpdate2D dt dx dy u 0 G j k =
      conservativeUpdate dt dy (fun k' ↦ u j k') (fun k' ↦ G j k') k := by
  rw [← conservativeUpdate2D_swap]
  exact conservativeUpdate2D_zero_right dt dy dx (fun k' j' ↦ u j' k') (fun k' j' ↦ G j' k') k j

/-- Exact 2D telescoping of `conservativeDiv2D` over nested integer intervals
$[j_-, j_+] \times [k_-, k_+]$ with $j_- \le j_+$ and $k_- \le k_+$. -/
theorem sum_Icc_conservativeDiv2D (dx dy : ℝ) (F G : ℤ → ℤ → E) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        conservativeDiv2D dx dy F G j k =
      -(dx⁻¹ • ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) +
        dy⁻¹ • ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1))) := by
  simp_rw [conservativeDiv2D_def, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hFx :
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, dx⁻¹ • (F j k - F (j - 1) k) =
        dx⁻¹ • ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ sum_Icc_sub_pred_int (fun j' ↦ F j' k) hj
  have hGy :
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, dy⁻¹ • (G j k - G j (k - 1)) =
        dy⁻¹ • ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1)) := by
    simp_rw [← Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ sum_Icc_sub_pred_int (fun k' ↦ G j k') hk
  rw [hFx, hGy, neg_add]

/-- Exact 2D telescoping of `conservativeDiv2D` over the product finset
`Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax`. -/
theorem sum_Icc_prod_conservativeDiv2D (dx dy : ℝ) (F G : ℤ → ℤ → E) {jMin jMax kMin kMax : ℤ}
    (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ p ∈ Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax, conservativeDiv2D dx dy F G p.1 p.2 =
      -(dx⁻¹ • ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) +
        dy⁻¹ • ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1))) := by
  rw [Finset.sum_product']
  exact sum_Icc_conservativeDiv2D dx dy F G hj hk

/-- Exact discrete 2D conservation law over nested integer intervals
$[j_-, j_+] \times [k_-, k_+]$ with $j_- \le j_+$ and $k_- \le k_+$. -/
theorem sum_Icc_conservativeUpdate2D (dt dx dy : ℝ) (u F G : ℤ → ℤ → E)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        conservativeUpdate2D dt dx dy u F G j k =
      (∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, u j k) -
        ((dt / dx) • ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) +
          (dt / dy) • ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1))) := by
  simp_rw [conservativeUpdate2D_def, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_Icc_conservativeDiv2D dx dy F G hj hk, smul_neg, ← sub_eq_add_neg,
    smul_add, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]

/-- Exact discrete 2D conservation law over `Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax`. -/
theorem sum_Icc_prod_conservativeUpdate2D (dt dx dy : ℝ) (u F G : ℤ → ℤ → E)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax) :
    ∑ p ∈ Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax,
        conservativeUpdate2D dt dx dy u F G p.1 p.2 =
      (∑ p ∈ Finset.Icc jMin jMax ×ˢ Finset.Icc kMin kMax, u p.1 p.2) -
        ((dt / dx) • ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) +
          (dt / dy) • ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1))) := by
  rw [Finset.sum_product', Finset.sum_product']
  exact sum_Icc_conservativeUpdate2D dt dx dy u F G hj hk

/-- Total 2D discrete mass conservation on $[j_-, j_+] \times [k_-, k_+]$ under matching
opposite-face boundary fluxes across both coordinate directions. -/
theorem sum_Icc_conservativeUpdate2D_eq_of_flux_eq (dt dx dy : ℝ) (u F G : ℤ → ℤ → E)
    {jMin jMax kMin kMax : ℤ} (hj : jMin ≤ jMax) (hk : kMin ≤ kMax)
    (hF : ∀ k ∈ Finset.Icc kMin kMax, F jMax k = F (jMin - 1) k)
    (hG : ∀ j ∈ Finset.Icc jMin jMax, G j kMax = G j (kMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax,
        conservativeUpdate2D dt dx dy u F G j k =
      ∑ j ∈ Finset.Icc jMin jMax, ∑ k ∈ Finset.Icc kMin kMax, u j k := by
  rw [sum_Icc_conservativeUpdate2D dt dx dy u F G hj hk]
  have hFx : ∑ k ∈ Finset.Icc kMin kMax, (F jMax k - F (jMin - 1) k) = 0 :=
    Finset.sum_eq_zero fun k hk' ↦ sub_eq_zero.mpr (hF k hk')
  have hGy : ∑ j ∈ Finset.Icc jMin jMax, (G j kMax - G j (kMin - 1)) = 0 :=
    Finset.sum_eq_zero fun j hj' ↦ sub_eq_zero.mpr (hG j hj')
  rw [hFx, hGy, smul_zero, smul_zero, add_zero, sub_zero]

end Conservative2D

/-! ### 4. 2D Split CFL Stability Condition -/

section CFL2D

/-- Standard 2D explicit split Courant–Friedrichs–Lewy (CFL) stability condition:
$\Delta t, \Delta x, \Delta y > 0$, $a_{\max}, b_{\max} \ge 0$, $0 < \nu \le 1$, and
$\Delta t\,(a_{\max}/\Delta x + b_{\max}/\Delta y) \le \nu$. -/
@[expose] def SatisfiesCFL2D (dt dx dy aMax bMax ν : ℝ) : Prop :=
  0 < dt ∧ 0 < dx ∧ 0 < dy ∧ 0 ≤ aMax ∧ 0 ≤ bMax ∧ 0 < ν ∧ ν ≤ 1 ∧
    dt * (aMax / dx + bMax / dy) ≤ ν

/-- Conjunctive unfolding of `SatisfiesCFL2D`. -/
@[simp, grind =]
theorem satisfiesCFL2D_iff (dt dx dy aMax bMax ν : ℝ) :
    SatisfiesCFL2D dt dx dy aMax bMax ν ↔
      0 < dt ∧ 0 < dx ∧ 0 < dy ∧ 0 ≤ aMax ∧ 0 ≤ bMax ∧ 0 < ν ∧ ν ≤ 1 ∧
        dt * (aMax / dx + bMax / dy) ≤ ν := Iff.rfl

namespace SatisfiesCFL2D

variable {dt dx dy aMax bMax ν : ℝ}

/-- Strict positivity of $\Delta t$. -/
theorem dt_pos (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : 0 < dt := h.1

/-- Strict positivity of $\Delta x$. -/
theorem dx_pos (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : 0 < dx := h.2.1

/-- Strict positivity of $\Delta y$. -/
theorem dy_pos (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : 0 < dy := h.2.2.1

/-- Nonnegativity of $a_{\max}$. -/
theorem aMax_nonneg (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : 0 ≤ aMax := h.2.2.2.1

/-- Nonnegativity of $b_{\max}$. -/
theorem bMax_nonneg (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : 0 ≤ bMax := h.2.2.2.2.1

/-- Strict positivity of $\nu$. -/
theorem nu_pos (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : 0 < ν := h.2.2.2.2.2.1

/-- Upper bound $\nu \le 1$. -/
theorem nu_le_one (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : ν ≤ 1 := h.2.2.2.2.2.2.1

/-- Split CFL inequality $\Delta t\,(a_{\max}/\Delta x + b_{\max}/\Delta y) \le \nu$. -/
theorem bound_le (h : SatisfiesCFL2D dt dx dy aMax bMax ν) :
    dt * (aMax / dx + bMax / dy) ≤ ν := h.2.2.2.2.2.2.2

/-- Ratio form $(\Delta t / \Delta x)\,a_{\max} + (\Delta t / \Delta y)\,b_{\max} \le \nu$. -/
theorem div_mul_le_nu (h : SatisfiesCFL2D dt dx dy aMax bMax ν) :
    dt / dx * aMax + dt / dy * bMax ≤ ν := by
  have heq : dt / dx * aMax + dt / dy * bMax = dt * (aMax / dx + bMax / dy) := by ring
  rw [heq]
  exact h.bound_le

/-- Unit Courant bound $(\Delta t / \Delta x)\,a_{\max} + (\Delta t / \Delta y)\,b_{\max} \le 1$. -/
theorem div_mul_le_one (h : SatisfiesCFL2D dt dx dy aMax bMax ν) :
    dt / dx * aMax + dt / dy * bMax ≤ 1 := h.div_mul_le_nu.trans h.nu_le_one

/-- Directional $x$-Courant bound $(\Delta t / \Delta x)\,a_{\max} \le \nu$. -/
theorem div_mul_left_le_nu (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : dt / dx * aMax ≤ ν := by
  have hy : 0 ≤ dt / dy * bMax := mul_nonneg (div_nonneg h.dt_pos.le h.dy_pos.le) h.bMax_nonneg
  linarith [h.div_mul_le_nu]

/-- Directional $y$-Courant bound $(\Delta t / \Delta y)\,b_{\max} \le \nu$. -/
theorem div_mul_right_le_nu (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : dt / dy * bMax ≤ ν := by
  have hx : 0 ≤ dt / dx * aMax := mul_nonneg (div_nonneg h.dt_pos.le h.dx_pos.le) h.aMax_nonneg
  linarith [h.div_mul_le_nu]

/-- Coordinate-swap symmetry of `SatisfiesCFL2D`. -/
theorem swap (h : SatisfiesCFL2D dt dx dy aMax bMax ν) : SatisfiesCFL2D dt dy dx bMax aMax ν :=
  ⟨h.dt_pos, h.dy_pos, h.dx_pos, h.bMax_nonneg, h.aMax_nonneg, h.nu_pos, h.nu_le_one, by
    simpa [add_comm] using h.bound_le⟩

/-- Monotonicity of `SatisfiesCFL2D` under enlarging the Courant number within $(0, 1]$. -/
theorem mono_nu {ν' : ℝ} (h : SatisfiesCFL2D dt dx dy aMax bMax ν) (hν : ν ≤ ν')
    (hν' : ν' ≤ 1) : SatisfiesCFL2D dt dx dy aMax bMax ν' :=
  ⟨h.dt_pos, h.dx_pos, h.dy_pos, h.aMax_nonneg, h.bMax_nonneg, h.nu_pos.trans_le hν, hν',
    h.bound_le.trans hν⟩

/-- Projection to the 1D CFL condition `SatisfiesCFLCondition` when $b_{\max} = 0$. -/
theorem to_cfl1d (h : SatisfiesCFL2D dt dx dy aMax 0 ν) :
    SatisfiesCFLCondition dt dx aMax ν := by
  refine ⟨h.dt_pos, h.dx_pos, h.aMax_nonneg, h.nu_pos, h.nu_le_one, ?_⟩
  have hmul : dt * aMax / dx ≤ ν := by simpa [div_mul_eq_mul_div] using h.div_mul_left_le_nu
  exact (div_le_iff₀ h.dx_pos).mp hmul

end SatisfiesCFL2D

/-- Exact 1D CFL reduction when $b_{\max} = 0$ and $\Delta y > 0$: the 2D split CFL condition
is equivalent to `SatisfiesCFLCondition dt dx aMax ν`. -/
theorem satisfiesCFL2D_reduction_1d {dt dx dy aMax ν : ℝ} (hdy : 0 < dy) :
    SatisfiesCFL2D dt dx dy aMax 0 ν ↔ SatisfiesCFLCondition dt dx aMax ν := by
  refine ⟨SatisfiesCFL2D.to_cfl1d, fun hc ↦ ⟨hc.dt_pos, hc.dx_pos, hdy,
    hc.maxWaveSpeed_nonneg, le_rfl, hc.cfl_pos, hc.cfl_le_one, ?_⟩⟩
  rw [zero_div, add_zero, ← mul_div_assoc]
  exact (div_le_iff₀ hc.dx_pos).mpr hc.mul_le

/-- Non-vacuity witness: $(\Delta t, \Delta x, \Delta y, a_{\max}, b_{\max}, \nu) =
(1/4, 1, 1, 1, 1, 1/2)$ satisfies the 2D split CFL condition. -/
theorem satisfiesCFL2D_quarter_one_one : SatisfiesCFL2D (1 / 4) 1 1 1 1 (1 / 2) := by
  rw [satisfiesCFL2D_iff]
  norm_num

/-- Non-tautology witness: $(\Delta t, \Delta x, \Delta y, a_{\max}, b_{\max}, \nu) =
(1/2, 1, 1, 1, 1, 1/2)$ violates the 2D split CFL condition even though each directional 1D CFL
condition holds individually. -/
theorem not_satisfiesCFL2D_exceed_bound : ¬ SatisfiesCFL2D (1 / 2) 1 1 1 1 (1 / 2) := by
  rw [satisfiesCFL2D_iff]
  norm_num

end CFL2D

end NumericalAnalysis.FiniteVolume
