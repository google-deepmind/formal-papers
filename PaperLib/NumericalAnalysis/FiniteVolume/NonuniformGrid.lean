module

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

import Mathlib.Tactic.Ring

/-!
# Nonuniform Finite-Volume Grids, Moving Cells, and Flux Bounding

Reusable one-dimensional finite-volume infrastructure on canonical integer grids `ℤ`, real edge
sequences `ℤ → ℝ`, Bochner-integrable profiles `ℝ → E`, and real modules
`[AddCommGroup E] [Module ℝ E]` for nonuniform meshes, time-varying or newly created grid cells,
and explicit-implicit flux bounding under standard Lean axioms:

1. **Nonuniform Bochner cell averages** (
 ): `nonuniformCellAverageInt`, width scaling, constant
   preservation, two-cell additivity, and uniform-grid specialization.
2. **Fixed nonuniform updates** (
 ): `nonuniformUpdate`, constant-state and
   uniform-grid (`conservativeUpdate`) reductions, and weighted conservation.
3. **Moving and newly created cells** (
 ): `movingGridUpdate` from `hOld` to `hNew`
   (including newly created cells with `hOld j = 0`), stationary reduction, and conservation.
4. **Single-small-cell grid & flux bounding** (
 ): `singleSmallCellWidth`, interface-indexed
   `fluxBoundedIndexedFlux` and uniform `fluxBoundedInterfaceFlux`, coupled triple updates, global
   conservation over intervals enclosing `[k - 1, k + 1]`, and witnesses.

## Main declarations

- `NumericalAnalysis.FiniteVolume`: `nonuniformCellAverageInt`, `nonuniformUpdate`,
  `movingGridUpdate`, `singleSmallCellWidth`, `fluxBoundedIndexedFlux`,
  `fluxBoundedInterfaceFlux`, `width_smul_nonuniformCellAverageInt_add_succ`,
  `nonuniformCellAverageInt_uniform_eq_cellAverageInt`, `sum_Icc_smul_nonuniformUpdate`,
  `sum_Icc_smul_movingGridUpdate`, `sum_Icc_smul_nonuniformUpdate_fluxBoundedIndexed`,
  `sum_Icc_smul_movingGridUpdate_fluxBoundedIndexed`, `sum_Icc_smul_nonuniformUpdate_fluxBounded`,
  `sum_Icc_smul_movingGridUpdate_fluxBounded`, `movingGridUpdate_createdCell_conservation_witness`,
  `exists_nonconservation_without_fluxBounding`.

## References

* Sandra May, Ferdinand Thein, *Explicit-Implicit Domain Splitting for Two Phase Flows with
  Phase Transition*, arXiv:2211.00705 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Nonuniform Bochner Cell Averages -/

section CellAverages

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact Bochner cell average $(x_{j+1} - x_j)^{-1} \int_{x_j}^{x_{j+1}} u(x)\,dx$ of a profile
`u : ℝ → E` over the $j$-th nonuniform cell $[x_j, x_{j+1}]$ delimited by `xEdge : ℤ → ℝ`. -/
noncomputable def nonuniformCellAverageInt (xEdge : ℤ → ℝ) (u : ℝ → E) (j : ℤ) : E :=
  (xEdge (j + 1) - xEdge j)⁻¹ • ∫ x in xEdge j..xEdge (j + 1), u x

theorem nonuniformCellAverageInt_def (xEdge : ℤ → ℝ) (u : ℝ → E) (j : ℤ) :
    nonuniformCellAverageInt xEdge u j =
      (xEdge (j + 1) - xEdge j)⁻¹ • ∫ x in xEdge j..xEdge (j + 1), u x := by rfl

@[simp, grind =] theorem nonuniformCellAverageInt_zero (xEdge : ℤ → ℝ) (j : ℤ) :
    nonuniformCellAverageInt xEdge (fun _ ↦ (0 : E)) j = 0 := by simp [nonuniformCellAverageInt_def]

/-- Scaling `nonuniformCellAverageInt` by a nonzero cell width `xEdge (j + 1) - xEdge j ≠ 0`
recovers the interval integral over `[xEdge j, xEdge (j + 1)]`. -/
theorem width_smul_nonuniformCellAverageInt {xEdge : ℤ → ℝ} {j : ℤ}
    (hw : xEdge (j + 1) - xEdge j ≠ 0) (u : ℝ → E) :
    (xEdge (j + 1) - xEdge j) • nonuniformCellAverageInt xEdge u j =
      ∫ x in xEdge j..xEdge (j + 1), u x := by
  rw [nonuniformCellAverageInt_def, smul_smul, mul_inv_cancel₀ hw, one_smul]

/-- In a complete normed space `E`, the nonuniform cell average of a constant function over a cell
of nonzero width equals that constant. -/
theorem nonuniformCellAverageInt_const [CompleteSpace E] {xEdge : ℤ → ℝ} {j : ℤ}
    (hw : xEdge (j + 1) - xEdge j ≠ 0) (c : E) :
    nonuniformCellAverageInt xEdge (fun _ ↦ c) j = c := by
  rw [nonuniformCellAverageInt_def, intervalIntegral.integral_const, smul_smul,
    inv_mul_cancel₀ hw, one_smul]

/-- Adjacent-cell integral additivity: summing width-weighted nonuniform cell averages over
`[xEdge j, xEdge (j + 1)]` and `[xEdge (j + 1), xEdge (j + 2)]` recovers the Bochner integral over
`[xEdge j, xEdge (j + 2)]`. -/
theorem width_smul_nonuniformCellAverageInt_add_succ {xEdge : ℤ → ℝ} {u : ℝ → E} {j : ℤ}
    (hw1 : xEdge (j + 1) - xEdge j ≠ 0) (hw2 : xEdge (j + 2) - xEdge (j + 1) ≠ 0)
    (h1 : IntervalIntegrable u MeasureTheory.volume (xEdge j) (xEdge (j + 1)))
    (h2 : IntervalIntegrable u MeasureTheory.volume (xEdge (j + 1)) (xEdge (j + 2))) :
    (xEdge (j + 1) - xEdge j) • nonuniformCellAverageInt xEdge u j +
        (xEdge (j + 2) - xEdge (j + 1)) • nonuniformCellAverageInt xEdge u (j + 1) =
      ∫ x in xEdge j..xEdge (j + 2), u x := by
  have hsucc : j + 1 + 1 = j + 2 := by omega
  have hw2' : xEdge (j + 1 + 1) - xEdge (j + 1) ≠ 0 := by rwa [hsucc]
  rw [width_smul_nonuniformCellAverageInt hw1 u]
  conv_lhs => rhs; rw [← hsucc, width_smul_nonuniformCellAverageInt hw2' u, hsucc]
  exact intervalIntegral.integral_add_adjacent_intervals h1 h2

/-- When interface coordinates are uniform cell left edges `cellLeftEdge dx`,
`nonuniformCellAverageInt` agrees identically with `cellAverageInt`. -/
theorem nonuniformCellAverageInt_uniform_eq_cellAverageInt (dx : ℝ) (u : ℝ → E) (j : ℤ) :
    nonuniformCellAverageInt (cellLeftEdge dx) u j = cellAverageInt dx u j := by
  rw [nonuniformCellAverageInt_def, cellAverageInt_def, ← cellRightEdge_eq_succ_cellLeftEdge dx j,
    cellRightEdge_sub_cellLeftEdge dx j]

end CellAverages

/-! ### 2. Fixed Nonuniform Finite-Volume Updates -/

section NonuniformGrid

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Nonuniform first-order finite-volume update
$u_j^{n+1} = u_j^n - \frac{\Delta t}{h_j}(F_j - F_{j - 1})$ for cell widths `h : ℤ → ℝ` and
interface fluxes `F : ℤ → E` (where `F j` is the flux across face $j + 1/2$). -/
noncomputable def nonuniformUpdate (dt : ℝ) (h : ℤ → ℝ) (u F : ℤ → E) (j : ℤ) : E :=
  u j - (dt / h j) • (F j - F (j - 1))

theorem nonuniformUpdate_def (dt : ℝ) (h : ℤ → ℝ) (u F : ℤ → E) (j : ℤ) :
    nonuniformUpdate dt h u F j = u j - (dt / h j) • (F j - F (j - 1)) := by rfl

@[simp, grind =] theorem nonuniformUpdate_zero_dt (h : ℤ → ℝ) (u F : ℤ → E) (j : ℤ) :
    nonuniformUpdate 0 h u F j = u j := by simp [nonuniformUpdate_def]

/-- Constant states under spatially constant interface fluxes are preserved by
`nonuniformUpdate`. -/
theorem nonuniformUpdate_const (dt : ℝ) (h : ℤ → ℝ) (c f0 : E) (j : ℤ) :
    nonuniformUpdate dt h (fun _ ↦ c) (fun _ ↦ f0) j = c := by simp [nonuniformUpdate_def]

@[simp] theorem nonuniformUpdate_const_flux (dt : ℝ) (h : ℤ → ℝ) (u : ℤ → E) (f0 : E) (j : ℤ) :
    nonuniformUpdate dt h u (fun _ ↦ f0) j = u j := by simp [nonuniformUpdate_def]

/-- On an equidistant mesh `h := fun _ ↦ dx`, `nonuniformUpdate` reduces identically to
`conservativeUpdate`. -/
theorem nonuniformUpdate_const_grid_eq_conservativeUpdate (dt dx : ℝ) (u F : ℤ → E) (j : ℤ) :
    nonuniformUpdate dt (fun _ ↦ dx) u F j = conservativeUpdate dt dx u F j := by
  rw [nonuniformUpdate_def, conservativeUpdate_def]

/-- Cell-wise scaling identity on cell `j`: for `h j ≠ 0`,
`h j • nonuniformUpdate dt h u F j = h j • u j - dt • (F j - F (j - 1))`. -/
theorem smul_nonuniformUpdate (dt : ℝ) {h : ℤ → ℝ} (u F : ℤ → E) {j : ℤ} (hj : h j ≠ 0) :
    h j • nonuniformUpdate dt h u F j = h j • u j - dt • (F j - F (j - 1)) := by
  rw [nonuniformUpdate_def, smul_sub, smul_smul, mul_div_cancel₀ _ hj]

/-- Exact weighted discrete conservation on a nonuniform mesh over `[jMin, jMax]`:
$\sum_{j = j_-}^{j_+} h_j u_j^{n+1} = \sum_{j = j_-}^{j_+} h_j u_j^n -
\Delta t (F_{j_+} - F_{j_- - 1})$. -/
theorem sum_Icc_smul_nonuniformUpdate (dt : ℝ) {h : ℤ → ℝ} (u F : ℤ → E) {jMin jMax : ℤ}
    (hRange : jMin ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, h j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax, h j • nonuniformUpdate dt h u F j =
      (∑ j ∈ Finset.Icc jMin jMax, h j • u j) - dt • (F jMax - F (jMin - 1)) := by
  calc
    ∑ j ∈ Finset.Icc jMin jMax, h j • nonuniformUpdate dt h u F j
        = ∑ j ∈ Finset.Icc jMin jMax, (h j • u j - dt • (F j - F (j - 1))) :=
          Finset.sum_congr rfl fun j hj ↦ smul_nonuniformUpdate dt u F (hh j hj)
    _ = (∑ j ∈ Finset.Icc jMin jMax, h j • u j) -
          dt • ∑ j ∈ Finset.Icc jMin jMax, (F j - F (j - 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    _ = (∑ j ∈ Finset.Icc jMin jMax, h j • u j) - dt • (F jMax - F (jMin - 1)) := by
          rw [sum_Icc_sub_pred_int F hRange]

/-- Exact total mass conservation over `[jMin, jMax]` when outgoing and incoming boundary fluxes
agree (`F jMax = F (jMin - 1)`). -/
theorem sum_Icc_smul_nonuniformUpdate_eq_of_flux_eq (dt : ℝ) {h : ℤ → ℝ} (u F : ℤ → E)
    {jMin jMax : ℤ} (hRange : jMin ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, h j ≠ 0)
    (hF : F jMax = F (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, h j • nonuniformUpdate dt h u F j =
      ∑ j ∈ Finset.Icc jMin jMax, h j • u j := by
  rw [sum_Icc_smul_nonuniformUpdate dt u F hRange hh, hF, sub_self, smul_zero, sub_zero]

end NonuniformGrid

/-! ### 3. Moving and Newly Created Grid Cells -/

section MovingGrid

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Conservative finite-volume update on time-varying cell widths `hOld, hNew : ℤ → ℝ`:
$u_j^{n+1} = \frac{h_j^{\mathrm{old}}}{h_j^{\mathrm{new}}} u_j^n -
\frac{\Delta t}{h_j^{\mathrm{new}}}(F_j - F_{j - 1})$, accommodating moving interfaces and newly
created cells (`hOld j = 0`, `hNew j > 0`). -/
noncomputable def movingGridUpdate (dt : ℝ) (hOld hNew : ℤ → ℝ) (u F : ℤ → E) (j : ℤ) : E :=
  (hOld j / hNew j) • u j - (dt / hNew j) • (F j - F (j - 1))

theorem movingGridUpdate_def (dt : ℝ) (hOld hNew : ℤ → ℝ) (u F : ℤ → E) (j : ℤ) :
    movingGridUpdate dt hOld hNew u F j =
      (hOld j / hNew j) • u j - (dt / hNew j) • (F j - F (j - 1)) := by rfl

@[simp, grind =] theorem movingGridUpdate_zero_dt (hOld hNew : ℤ → ℝ) (u F : ℤ → E) (j : ℤ) :
    movingGridUpdate 0 hOld hNew u F j = (hOld j / hNew j) • u j := by simp [movingGridUpdate_def]

@[simp] theorem movingGridUpdate_const_flux (dt : ℝ) (hOld hNew : ℤ → ℝ) (u : ℤ → E) (f0 : E)
    (j : ℤ) : movingGridUpdate dt hOld hNew u (fun _ ↦ f0) j = (hOld j / hNew j) • u j := by
  simp [movingGridUpdate_def]

/-- When a cell width is unchanged (`hNew j = hOld j ≠ 0`), `movingGridUpdate` reduces to
`nonuniformUpdate`. -/
theorem movingGridUpdate_same_grid_eq_nonuniformUpdate (dt : ℝ) {hOld hNew : ℤ → ℝ} (u F : ℤ → E)
    {j : ℤ} (hEq : hNew j = hOld j) (hne : hNew j ≠ 0) :
    movingGridUpdate dt hOld hNew u F j = nonuniformUpdate dt hNew u F j := by
  rw [movingGridUpdate_def, nonuniformUpdate_def, ← hEq, div_self hne, one_smul]

/-- For a newly created cell (`hOld j = 0`), `movingGridUpdate` depends solely on the new width
`hNew j` and the interface flux difference. -/
theorem movingGridUpdate_created_cell (dt : ℝ) {hOld : ℤ → ℝ} (hNew : ℤ → ℝ) (u F : ℤ → E) {j : ℤ}
    (hZero : hOld j = 0) :
    movingGridUpdate dt hOld hNew u F j = -(dt / hNew j) • (F j - F (j - 1)) := by
  rw [movingGridUpdate_def, hZero, zero_div, zero_smul, zero_sub, neg_smul]

/-- Cell-wise scaling identity on cell `j` for `movingGridUpdate` when `hNew j ≠ 0`:
$h_j^{\mathrm{new}} u_j^{n+1} = h_j^{\mathrm{old}} u_j^n - \Delta t (F_j - F_{j - 1})$. -/
theorem smul_movingGridUpdate (dt : ℝ) (hOld : ℤ → ℝ) {hNew : ℤ → ℝ} (u F : ℤ → E) {j : ℤ}
    (hj : hNew j ≠ 0) :
    hNew j • movingGridUpdate dt hOld hNew u F j = hOld j • u j - dt • (F j - F (j - 1)) := by
  rw [movingGridUpdate_def, smul_sub, smul_smul, mul_div_cancel₀ _ hj, smul_smul,
    mul_div_cancel₀ _ hj]

/-- Exact discrete conservation on a time-varying mesh (including newly created cells with
`hOld j = 0`):
$\sum_{j = j_-}^{j_+} h_j^{\mathrm{new}} u_j^{n+1} =
\sum_{j = j_-}^{j_+} h_j^{\mathrm{old}} u_j^n - \Delta t (F_{j_+} - F_{j_- - 1})$. -/
theorem sum_Icc_smul_movingGridUpdate (dt : ℝ) (hOld : ℤ → ℝ) {hNew : ℤ → ℝ} (u F : ℤ → E)
    {jMin jMax : ℤ} (hRange : jMin ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, hNew j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax, hNew j • movingGridUpdate dt hOld hNew u F j =
      (∑ j ∈ Finset.Icc jMin jMax, hOld j • u j) - dt • (F jMax - F (jMin - 1)) := by
  calc
    ∑ j ∈ Finset.Icc jMin jMax, hNew j • movingGridUpdate dt hOld hNew u F j
        = ∑ j ∈ Finset.Icc jMin jMax, (hOld j • u j - dt • (F j - F (j - 1))) :=
          Finset.sum_congr rfl fun j hj ↦ smul_movingGridUpdate dt hOld u F (hh j hj)
    _ = (∑ j ∈ Finset.Icc jMin jMax, hOld j • u j) -
          dt • ∑ j ∈ Finset.Icc jMin jMax, (F j - F (j - 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    _ = (∑ j ∈ Finset.Icc jMin jMax, hOld j • u j) - dt • (F jMax - F (jMin - 1)) := by
          rw [sum_Icc_sub_pred_int F hRange]

/-- Exact total mass conservation on a moving mesh when outgoing and incoming boundary fluxes
agree (`F jMax = F (jMin - 1)`). -/
theorem sum_Icc_smul_movingGridUpdate_eq_of_flux_eq (dt : ℝ) (hOld : ℤ → ℝ) {hNew : ℤ → ℝ}
    (u F : ℤ → E) {jMin jMax : ℤ} (hRange : jMin ≤ jMax)
    (hh : ∀ j ∈ Finset.Icc jMin jMax, hNew j ≠ 0) (hF : F jMax = F (jMin - 1)) :
    ∑ j ∈ Finset.Icc jMin jMax, hNew j • movingGridUpdate dt hOld hNew u F j =
      ∑ j ∈ Finset.Icc jMin jMax, hOld j • u j := by
  rw [sum_Icc_smul_movingGridUpdate dt hOld u F hRange hh, hF, sub_self, smul_zero, sub_zero]

end MovingGrid

/-! ### 4. Single-Small-Cell Model Grid and Flux-Bounded Explicit-Implicit Coupling -/

section FluxBounding

/-- Model mesh with background cell width `h` and a single small cell `k` of width `α * h`. -/
def singleSmallCellWidth (h α : ℝ) (k j : ℤ) : ℝ :=
  if j = k then α * h else h

theorem singleSmallCellWidth_def (h α : ℝ) (k j : ℤ) :
    singleSmallCellWidth h α k j = if j = k then α * h else h := by rfl

@[simp, grind =] theorem singleSmallCellWidth_self (h α : ℝ) (k : ℤ) :
    singleSmallCellWidth h α k k = α * h := by simp [singleSmallCellWidth_def]

@[simp, grind =] theorem singleSmallCellWidth_ne (h α : ℝ) {k j : ℤ} (hjk : j ≠ k) :
    singleSmallCellWidth h α k j = h := by simp [singleSmallCellWidth_def, hjk]

@[simp, grind =] theorem singleSmallCellWidth_one (h : ℝ) (k j : ℤ) :
    singleSmallCellWidth h 1 k j = h := by by_cases hjk : j = k <;> simp [hjk]

/-- Strict positivity of `singleSmallCellWidth h α k j` whenever `0 < h` and `0 < α`. -/
theorem singleSmallCellWidth_pos {h α : ℝ} (hh : 0 < h) (hα : 0 < α) (k j : ℤ) :
    0 < singleSmallCellWidth h α k j := by
  by_cases hjk : j = k
  · rw [hjk, singleSmallCellWidth_self]; exact mul_pos hα hh
  · rwa [singleSmallCellWidth_ne h α hjk]

section FluxBoundedInterface

variable {E : Type*}

/-- Interface-indexed flux-bounded numerical flux centered at small cell `k`, permitting distinct
interface Riemann solvers `fHat j` across inner faces `j ∈ {k - 1, k}` (evaluated on the implicit
iterate `uImp`) and outer faces `j ∉ {k - 1, k}` (evaluated on the explicit profile `uExp`). -/
def fluxBoundedIndexedFlux (k : ℤ) (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) (j : ℤ) : E :=
  if j = k - 1 ∨ j = k then fHat j (uImp j) (uImp (j + 1)) else fHat j (uExp j) (uExp (j + 1))

theorem fluxBoundedIndexedFlux_def (k : ℤ) (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) (j : ℤ) :
    fluxBoundedIndexedFlux k fHat uExp uImp j =
      if j = k - 1 ∨ j = k then fHat j (uImp j) (uImp (j + 1))
      else fHat j (uExp j) (uExp (j + 1)) := by rfl

@[simp, grind =] theorem fluxBoundedIndexedFlux_inner_left (k : ℤ) (fHat : ℤ → E → E → E)
    (uExp uImp : ℤ → E) :
    fluxBoundedIndexedFlux k fHat uExp uImp (k - 1) = fHat (k - 1) (uImp (k - 1)) (uImp k) := by
  simp [fluxBoundedIndexedFlux_def]

@[simp, grind =] theorem fluxBoundedIndexedFlux_inner_right (k : ℤ) (fHat : ℤ → E → E → E)
    (uExp uImp : ℤ → E) :
    fluxBoundedIndexedFlux k fHat uExp uImp k = fHat k (uImp k) (uImp (k + 1)) := by
  simp [fluxBoundedIndexedFlux_def]

@[simp, grind =] theorem fluxBoundedIndexedFlux_explicit_left (k : ℤ) (fHat : ℤ → E → E → E)
    (uExp uImp : ℤ → E) : fluxBoundedIndexedFlux k fHat uExp uImp (k - 2) =
      fHat (k - 2) (uExp (k - 2)) (uExp (k - 1)) := by
  rw [fluxBoundedIndexedFlux_def, ite_eq_right_iff.mpr fun h ↦ by omega]; ring_nf

@[simp, grind =] theorem fluxBoundedIndexedFlux_explicit_right (k : ℤ) (fHat : ℤ → E → E → E)
    (uExp uImp : ℤ → E) : fluxBoundedIndexedFlux k fHat uExp uImp (k + 1) =
      fHat (k + 1) (uExp (k + 1)) (uExp (k + 2)) := by
  rw [fluxBoundedIndexedFlux_def, ite_eq_right_iff.mpr fun h ↦ by omega]; ring_nf

@[grind =] theorem fluxBoundedIndexedFlux_explicit_far {k j : ℤ} (fHat : ℤ → E → E → E)
    (uExp uImp : ℤ → E) (hj1 : j ≠ k - 1) (hj2 : j ≠ k) :
    fluxBoundedIndexedFlux k fHat uExp uImp j = fHat j (uExp j) (uExp (j + 1)) := by
  rw [fluxBoundedIndexedFlux_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hj1, hj2⟩)]

/-- Flux-bounded numerical flux centered at small cell `k` for a spatially uniform two-point
numerical flux `fHat : E → E → E`: faces `k - 1` and `k` evaluate `fHat` on `uImp`, whereas all
outer faces reuse the explicit fluxes of `uExp`. -/
def fluxBoundedInterfaceFlux (k : ℤ) (fHat : E → E → E) (uExp uImp : ℤ → E) (j : ℤ) : E :=
  fluxBoundedIndexedFlux k (fun _ ↦ fHat) uExp uImp j

theorem fluxBoundedInterfaceFlux_def (k : ℤ) (fHat : E → E → E) (uExp uImp : ℤ → E) (j : ℤ) :
    fluxBoundedInterfaceFlux k fHat uExp uImp j =
      if j = k - 1 ∨ j = k then fHat (uImp j) (uImp (j + 1))
      else fHat (uExp j) (uExp (j + 1)) := by rfl

/-- Specialization of `fluxBoundedIndexedFlux` for a spatially uniform numerical flux `fHat`. -/
@[simp] theorem fluxBoundedIndexedFlux_const (k : ℤ) (fHat : E → E → E) (uExp uImp : ℤ → E)
    (j : ℤ) : fluxBoundedIndexedFlux k (fun _ ↦ fHat) uExp uImp j =
      fluxBoundedInterfaceFlux k fHat uExp uImp j := by rfl

@[simp, grind =] theorem fluxBoundedInterfaceFlux_inner_left (k : ℤ) (fHat : E → E → E)
    (uExp uImp : ℤ → E) :
    fluxBoundedInterfaceFlux k fHat uExp uImp (k - 1) = fHat (uImp (k - 1)) (uImp k) := by
  simp [fluxBoundedInterfaceFlux_def]

@[simp, grind =] theorem fluxBoundedInterfaceFlux_inner_right (k : ℤ) (fHat : E → E → E)
    (uExp uImp : ℤ → E) :
    fluxBoundedInterfaceFlux k fHat uExp uImp k = fHat (uImp k) (uImp (k + 1)) := by
  simp [fluxBoundedInterfaceFlux_def]

@[simp, grind =] theorem fluxBoundedInterfaceFlux_explicit_left (k : ℤ) (fHat : E → E → E)
    (uExp uImp : ℤ → E) :
    fluxBoundedInterfaceFlux k fHat uExp uImp (k - 2) = fHat (uExp (k - 2)) (uExp (k - 1)) := by
  rw [fluxBoundedInterfaceFlux_def, ite_eq_right_iff.mpr fun h ↦ by omega]; ring_nf

@[simp, grind =] theorem fluxBoundedInterfaceFlux_explicit_right (k : ℤ) (fHat : E → E → E)
    (uExp uImp : ℤ → E) :
    fluxBoundedInterfaceFlux k fHat uExp uImp (k + 1) = fHat (uExp (k + 1)) (uExp (k + 2)) := by
  rw [fluxBoundedInterfaceFlux_def, ite_eq_right_iff.mpr fun h ↦ by omega]; ring_nf

@[grind =] theorem fluxBoundedInterfaceFlux_explicit_far {k j : ℤ} (fHat : E → E → E)
    (uExp uImp : ℤ → E) (hj1 : j ≠ k - 1) (hj2 : j ≠ k) :
    fluxBoundedInterfaceFlux k fHat uExp uImp j = fHat (uExp j) (uExp (j + 1)) := by
  rw [fluxBoundedInterfaceFlux_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨hj1, hj2⟩)]

end FluxBoundedInterface

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Interface-indexed flux-bounded nonuniform update formula at the left neighbor `k - 1`. -/
theorem nonuniformUpdate_fluxBoundedIndexed_pred (dt : ℝ) (h : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) :
    nonuniformUpdate dt h uExp (fluxBoundedIndexedFlux k fHat uExp uImp) (k - 1) =
      uExp (k - 1) - (dt / h (k - 1)) •
        (fHat (k - 1) (uImp (k - 1)) (uImp k) - fHat (k - 2) (uExp (k - 2)) (uExp (k - 1))) := by
  rw [nonuniformUpdate_def, fluxBoundedIndexedFlux_inner_left, show k - 1 - 1 = k - 2 by omega,
    fluxBoundedIndexedFlux_explicit_left]

/-- Interface-indexed flux-bounded nonuniform update formula at the small cell `k`. -/
theorem nonuniformUpdate_fluxBoundedIndexed_center (dt : ℝ) (h : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) :
    nonuniformUpdate dt h uExp (fluxBoundedIndexedFlux k fHat uExp uImp) k =
      uExp k - (dt / h k) •
        (fHat k (uImp k) (uImp (k + 1)) - fHat (k - 1) (uImp (k - 1)) (uImp k)) := by
  rw [nonuniformUpdate_def, fluxBoundedIndexedFlux_inner_right, fluxBoundedIndexedFlux_inner_left]

/-- Interface-indexed flux-bounded nonuniform update formula at the right neighbor `k + 1`. -/
theorem nonuniformUpdate_fluxBoundedIndexed_succ (dt : ℝ) (h : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) :
    nonuniformUpdate dt h uExp (fluxBoundedIndexedFlux k fHat uExp uImp) (k + 1) =
      uExp (k + 1) - (dt / h (k + 1)) •
        (fHat (k + 1) (uExp (k + 1)) (uExp (k + 2)) - fHat k (uImp k) (uImp (k + 1))) := by
  rw [nonuniformUpdate_def, fluxBoundedIndexedFlux_explicit_right, add_sub_cancel_right,
    fluxBoundedIndexedFlux_inner_right]

/-- Uniform-flux explicit-implicit flux-bounded update formula at the left neighbor `k - 1`. -/
theorem nonuniformUpdate_fluxBounded_pred (dt : ℝ) (h : ℤ → ℝ) (k : ℤ) (fHat : E → E → E)
    (uExp uImp : ℤ → E) :
    nonuniformUpdate dt h uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) (k - 1) =
      uExp (k - 1) - (dt / h (k - 1)) •
        (fHat (uImp (k - 1)) (uImp k) - fHat (uExp (k - 2)) (uExp (k - 1))) := by
  exact nonuniformUpdate_fluxBoundedIndexed_pred dt h k (fun _ ↦ fHat) uExp uImp

/-- Uniform-flux explicit-implicit flux-bounded update formula at the small cell `k`. -/
theorem nonuniformUpdate_fluxBounded_center (dt : ℝ) (h : ℤ → ℝ) (k : ℤ) (fHat : E → E → E)
    (uExp uImp : ℤ → E) :
    nonuniformUpdate dt h uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) k =
      uExp k - (dt / h k) • (fHat (uImp k) (uImp (k + 1)) - fHat (uImp (k - 1)) (uImp k)) := by
  exact nonuniformUpdate_fluxBoundedIndexed_center dt h k (fun _ ↦ fHat) uExp uImp

/-- Uniform-flux explicit-implicit flux-bounded update formula at the right neighbor `k + 1`. -/
theorem nonuniformUpdate_fluxBounded_succ (dt : ℝ) (h : ℤ → ℝ) (k : ℤ) (fHat : E → E → E)
    (uExp uImp : ℤ → E) :
    nonuniformUpdate dt h uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) (k + 1) =
      uExp (k + 1) - (dt / h (k + 1)) •
        (fHat (uExp (k + 1)) (uExp (k + 2)) - fHat (uImp k) (uImp (k + 1))) := by
  exact nonuniformUpdate_fluxBoundedIndexed_succ dt h k (fun _ ↦ fHat) uExp uImp

/-- Moving-grid interface-indexed flux-bounded update formula at the left neighbor `k - 1`. -/
theorem movingGridUpdate_fluxBoundedIndexed_pred (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) :
    movingGridUpdate dt hOld hNew uExp (fluxBoundedIndexedFlux k fHat uExp uImp) (k - 1) =
      (hOld (k - 1) / hNew (k - 1)) • uExp (k - 1) - (dt / hNew (k - 1)) •
        (fHat (k - 1) (uImp (k - 1)) (uImp k) - fHat (k - 2) (uExp (k - 2)) (uExp (k - 1))) := by
  rw [movingGridUpdate_def, fluxBoundedIndexedFlux_inner_left, show k - 1 - 1 = k - 2 by omega,
    fluxBoundedIndexedFlux_explicit_left]

/-- Moving-grid interface-indexed flux-bounded update formula at the small cell `k`. -/
theorem movingGridUpdate_fluxBoundedIndexed_center (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) :
    movingGridUpdate dt hOld hNew uExp (fluxBoundedIndexedFlux k fHat uExp uImp) k =
      (hOld k / hNew k) • uExp k - (dt / hNew k) •
        (fHat k (uImp k) (uImp (k + 1)) - fHat (k - 1) (uImp (k - 1)) (uImp k)) := by
  rw [movingGridUpdate_def, fluxBoundedIndexedFlux_inner_right, fluxBoundedIndexedFlux_inner_left]

/-- Moving-grid interface-indexed flux-bounded update formula at the right neighbor `k + 1`. -/
theorem movingGridUpdate_fluxBoundedIndexed_succ (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) :
    movingGridUpdate dt hOld hNew uExp (fluxBoundedIndexedFlux k fHat uExp uImp) (k + 1) =
      (hOld (k + 1) / hNew (k + 1)) • uExp (k + 1) - (dt / hNew (k + 1)) •
        (fHat (k + 1) (uExp (k + 1)) (uExp (k + 2)) - fHat k (uImp k) (uImp (k + 1))) := by
  rw [movingGridUpdate_def, fluxBoundedIndexedFlux_explicit_right, add_sub_cancel_right,
    fluxBoundedIndexedFlux_inner_right]

/-- Moving-grid uniform-flux explicit-implicit update formula at the left neighbor `k - 1`. -/
theorem movingGridUpdate_fluxBounded_pred (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : E → E → E) (uExp uImp : ℤ → E) :
    movingGridUpdate dt hOld hNew uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) (k - 1) =
      (hOld (k - 1) / hNew (k - 1)) • uExp (k - 1) - (dt / hNew (k - 1)) •
        (fHat (uImp (k - 1)) (uImp k) - fHat (uExp (k - 2)) (uExp (k - 1))) := by
  exact movingGridUpdate_fluxBoundedIndexed_pred dt hOld hNew k (fun _ ↦ fHat) uExp uImp

/-- Moving-grid uniform-flux explicit-implicit update formula at the small cell `k`. -/
theorem movingGridUpdate_fluxBounded_center (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : E → E → E) (uExp uImp : ℤ → E) :
    movingGridUpdate dt hOld hNew uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) k =
      (hOld k / hNew k) • uExp k - (dt / hNew k) •
        (fHat (uImp k) (uImp (k + 1)) - fHat (uImp (k - 1)) (uImp k)) := by
  exact movingGridUpdate_fluxBoundedIndexed_center dt hOld hNew k (fun _ ↦ fHat) uExp uImp

/-- Moving-grid uniform-flux explicit-implicit update formula at the right neighbor `k + 1`. -/
theorem movingGridUpdate_fluxBounded_succ (dt : ℝ) (hOld hNew : ℤ → ℝ) (k : ℤ)
    (fHat : E → E → E) (uExp uImp : ℤ → E) :
    movingGridUpdate dt hOld hNew uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) (k + 1) =
      (hOld (k + 1) / hNew (k + 1)) • uExp (k + 1) - (dt / hNew (k + 1)) •
        (fHat (uExp (k + 1)) (uExp (k + 2)) - fHat (uImp k) (uImp (k + 1))) := by
  exact movingGridUpdate_fluxBoundedIndexed_succ dt hOld hNew k (fun _ ↦ fHat) uExp uImp

/-- Exact global discrete conservation for interface-indexed flux-bounded updates coupling explicit
outer cells (`j ≤ k - 2` or `j ≥ k + 2`) with implicit cells `{k - 1, k, k + 1}` over any interval
`[jMin, jMax]` enclosing `[k - 1, k + 1]`. -/
theorem sum_Icc_smul_nonuniformUpdate_fluxBoundedIndexed (dt : ℝ) {h : ℤ → ℝ} (k : ℤ)
    (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) {jMin jMax : ℤ} (hRange : jMin ≤ jMax)
    (hLo : jMin ≤ k - 1) (hHi : k + 1 ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, h j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax,
        h j • nonuniformUpdate dt h uExp (fluxBoundedIndexedFlux k fHat uExp uImp) j =
      (∑ j ∈ Finset.Icc jMin jMax, h j • uExp j) -
        dt • (fHat jMax (uExp jMax) (uExp (jMax + 1)) -
          fHat (jMin - 1) (uExp (jMin - 1)) (uExp jMin)) := by
  rw [sum_Icc_smul_nonuniformUpdate dt uExp (fluxBoundedIndexedFlux k fHat uExp uImp) hRange hh]
  rw [fluxBoundedIndexedFlux_explicit_far fHat uExp uImp (by omega) (by omega),
    fluxBoundedIndexedFlux_explicit_far fHat uExp uImp (by omega) (by omega), sub_add_cancel]

/-- Exact global discrete conservation for interface-indexed flux-bounded updates on a moving mesh
(`hOld` to `hNew`, including newly created cells `hOld k = 0`). -/
theorem sum_Icc_smul_movingGridUpdate_fluxBoundedIndexed (dt : ℝ) (hOld : ℤ → ℝ) {hNew : ℤ → ℝ}
    (k : ℤ) (fHat : ℤ → E → E → E) (uExp uImp : ℤ → E) {jMin jMax : ℤ} (hRange : jMin ≤ jMax)
    (hLo : jMin ≤ k - 1) (hHi : k + 1 ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, hNew j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax,
        hNew j • movingGridUpdate dt hOld hNew uExp (fluxBoundedIndexedFlux k fHat uExp uImp) j =
      (∑ j ∈ Finset.Icc jMin jMax, hOld j • uExp j) -
        dt • (fHat jMax (uExp jMax) (uExp (jMax + 1)) -
          fHat (jMin - 1) (uExp (jMin - 1)) (uExp jMin)) := by
  rw [sum_Icc_smul_movingGridUpdate dt hOld uExp
    (fluxBoundedIndexedFlux k fHat uExp uImp) hRange hh]
  rw [fluxBoundedIndexedFlux_explicit_far fHat uExp uImp (by omega) (by omega),
    fluxBoundedIndexedFlux_explicit_far fHat uExp uImp (by omega) (by omega), sub_add_cancel]

/-- Exact global discrete conservation for spatially uniform two-point flux-bounded updates over
any interval `[jMin, jMax]` enclosing `[k - 1, k + 1]`. -/
theorem sum_Icc_smul_nonuniformUpdate_fluxBounded (dt : ℝ) {h : ℤ → ℝ} (k : ℤ)
    (fHat : E → E → E) (uExp uImp : ℤ → E) {jMin jMax : ℤ} (hRange : jMin ≤ jMax)
    (hLo : jMin ≤ k - 1) (hHi : k + 1 ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, h j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax,
        h j • nonuniformUpdate dt h uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) j =
      (∑ j ∈ Finset.Icc jMin jMax, h j • uExp j) -
        dt • (fHat (uExp jMax) (uExp (jMax + 1)) - fHat (uExp (jMin - 1)) (uExp jMin)) := by
  exact sum_Icc_smul_nonuniformUpdate_fluxBoundedIndexed dt k (fun _ ↦ fHat) uExp uImp hRange hLo
    hHi hh

/-- Exact global discrete conservation for spatially uniform two-point flux-bounded updates on a
moving mesh (`hOld` to `hNew`, including newly created cells `hOld k = 0`). -/
theorem sum_Icc_smul_movingGridUpdate_fluxBounded (dt : ℝ) (hOld : ℤ → ℝ) {hNew : ℤ → ℝ} (k : ℤ)
    (fHat : E → E → E) (uExp uImp : ℤ → E) {jMin jMax : ℤ} (hRange : jMin ≤ jMax)
    (hLo : jMin ≤ k - 1) (hHi : k + 1 ≤ jMax) (hh : ∀ j ∈ Finset.Icc jMin jMax, hNew j ≠ 0) :
    ∑ j ∈ Finset.Icc jMin jMax,
        hNew j • movingGridUpdate dt hOld hNew uExp (fluxBoundedInterfaceFlux k fHat uExp uImp) j =
      (∑ j ∈ Finset.Icc jMin jMax, hOld j • uExp j) -
        dt • (fHat (uExp jMax) (uExp (jMax + 1)) - fHat (uExp (jMin - 1)) (uExp jMin)) := by
  exact sum_Icc_smul_movingGridUpdate_fluxBoundedIndexed dt hOld k (fun _ ↦ fHat) uExp uImp hRange
    hLo hHi hh

/-- Positive realization witness: creating a new cell at index `k = 0` (`hOld 0 = 0`,
`hNew 0 = 1/2`) while shrinking its neighbors (`1 ↦ 3/4`) under a moving-grid flux-bounded update
conserves total mass identically (`3/4 * uNew (-1) + 1/2 * uNew 0 + 3/4 * uNew 1 = 2`). -/
theorem movingGridUpdate_createdCell_conservation_witness :
    let hOld : ℤ → ℝ := fun j ↦ if j = 0 then 0 else 1
    let hNew : ℤ → ℝ := fun j ↦ if j = 0 then 1 / 2 else 3 / 4
    let uExp : ℤ → ℝ := fun _ ↦ 1
    let uImp : ℤ → ℝ := fun j ↦ if j = 0 then 1 / 2 else 1
    let fHat : ℝ → ℝ → ℝ := fun a b ↦ a + b
    ∑ j ∈ Finset.Icc (-1 : ℤ) 1,
        hNew j * movingGridUpdate (1 / 4) hOld hNew uExp
          (fluxBoundedInterfaceFlux 0 fHat uExp uImp) j = 2 := by
  intro hOld hNew uExp uImp fHat
  have hh : ∀ j ∈ Finset.Icc (-1 : ℤ) 1, hNew j ≠ 0 := fun j _ ↦ by
    dsimp only [hNew]; split_ifs <;> norm_num
  have hcons := sum_Icc_smul_movingGridUpdate_fluxBounded (E := ℝ) (1 / 4) hOld 0 fHat uExp uImp
    (by decide : (-1 : ℤ) ≤ 1) (by decide) (by decide) hh
  simp only [smul_eq_mul] at hcons
  rw [hcons, show (Finset.Icc (-1 : ℤ) 1) = {-1, 0, 1} by decide]
  norm_num [hOld, uExp, fHat]

/-- Negative separation witness: omitting flux bounding at `k - 3/2` (updating `j ≤ k - 2`
explicitly while updating `k - 1` with the implicit flux `fHat (uImp (k - 2)) (uImp (k - 1))`)
violates discrete mass conservation across `[k - 2, k + 1]`. -/
theorem exists_nonconservation_without_fluxBounding :
    ∃ (dt : ℝ) (h : ℤ → ℝ) (fHat : ℝ → ℝ → ℝ) (uExp uImp : ℤ → ℝ),
      (∀ j, 0 < h j) ∧ 0 < dt ∧
      (∑ j ∈ Finset.Icc (-2 : ℤ) 1,
          h j * if j ≤ -2 ∨ 2 ≤ j then
            nonuniformUpdate dt h uExp (fun m ↦ fHat (uExp m) (uExp (m + 1))) j
          else
            nonuniformUpdate dt h uExp (fun m ↦ fHat (uImp m) (uImp (m + 1))) j) ≠
        (∑ j ∈ Finset.Icc (-2 : ℤ) 1, h j * uExp j) -
          dt * (fHat (uExp 1) (uExp 2) - fHat (uExp (-3)) (uExp (-2))) := by
  refine ⟨1, fun _ ↦ 1, fun _ b ↦ b, fun _ ↦ 1, fun j ↦ if j = -1 then 2 else 1,
    fun _ ↦ one_pos, one_pos, ?_⟩
  rw [show (Finset.Icc (-2 : ℤ) 1) = {-2, -1, 0, 1} by decide]
  norm_num [nonuniformUpdate_def]

end FluxBounding

end NumericalAnalysis.FiniteVolume
