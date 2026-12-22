module

public import PaperLib.NumericalAnalysis.Interpolation.CubicHermiteBasis
public import PaperLib.NumericalAnalysis.SemiLagrangian.Interpolation

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Uniform-Grid One-Dimensional $C^1$ Cubic Hermite Interpolation and Error Bounds

This module re-exports the canonical cubic Hermite basis and two-point normed-space interpolation
API from `PaperLib.NumericalAnalysis.Interpolation.CubicHermiteBasis` and develops the
one-dimensional uniform-grid piecewise cubic Hermite interpolant $H_{\Delta x}[V, D]$ on
$x_i = i \Delta x$ ($\Delta x > 0$). We establish global $C^1(\mathbb{R})$ smoothness, nodal value
and first-derivative interpolation, exact cubic polynomial reproduction, quantitative $C^4$ and
$C^3$ Rolle-theorem error bounds for both function values and first derivatives, and the quartic
midpoint sharpness witness $u(x) = x^2 (x - \Delta x)^2$ attaining the constant $1 / 384$.

## Main declarations

- **Uniform-grid 1D $C^1$ cubic Hermite interpolation**: `cubicHermiteInterp`,
  `cubicHermiteCellPoly`, `cubicHermiteCellPoly_eq_cubicHermite`,
  `cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc`, `cubicHermiteInterp_uniformGridNode`,
  `isNodalGridInterpolator_cubicHermiteInterp`, `cubicHermiteInterp_add`, `cubicHermiteInterp_smul`,
  `cubicHermiteInterp_sub`, `cubicHermiteInterp_zero`, `cubicHermiteInterp_const`,
  `cubicHermiteInterp_shift`, `hasDerivAt_cubicHermiteInterp_uniformGridNode`,
  `differentiable_cubicHermiteInterp`, `contDiff_one_cubicHermiteInterp`,
  `continuous_cubicHermiteInterp`, `deriv_cubicHermiteInterp_uniformGridNode`,
  `cubicHermiteInterp_reproduces_cubic`, `deriv_cubicHermiteInterp_reproduces_cubic`.
- **Quantitative Rolle error bounds and sharpness**: `abs_sub_cubicHermiteInterp_le`,
  `abs_deriv_sub_deriv_cubicHermiteInterp_le`,
  `abs_sub_cubicHermiteInterp_le_of_contDiff_three`,
  `abs_deriv_sub_deriv_cubicHermiteInterp_le_of_contDiff_three`,
  `quarticHermiteWitness`, `contDiff_quarticHermiteWitness`,
  `iteratedDeriv_four_quarticHermiteWitness`,
  `cubicHermiteInterp_quarticHermiteWitness_midpoint`,
  `abs_sub_cubicHermiteInterp_quarticHermiteWitness_midpoint`.

## References

* Radoslaw Pytlak, Damian Suski, *Numerical procedure for optimal control of hybrid systems with
  sliding modes, Part II*, arXiv:2101.07861 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace NumericalAnalysis

section UniformGridCubicHermite

private lemma gridCellIndex_uniformGridNode' {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    gridCellIndex dx (uniformGridNode dx i) = i := by
  rw [gridCellIndex_apply, uniformGridNode_apply, mul_div_cancel_right₀ _ hdx, Int.floor_intCast]

private lemma gridLocalCoord_uniformGridNode' {dx : ℝ} (hdx : dx ≠ 0) (i : ℤ) :
    gridLocalCoord dx (uniformGridNode dx i) = 0 := by
  rw [gridLocalCoord_apply, gridCellIndex_uniformGridNode' hdx, uniformGridNode_apply,
    mul_div_cancel_right₀ _ hdx, sub_self]

private lemma gridCellIndex_eq_of_mem_Ico' {dx : ℝ} (hdx : 0 < dx) {i : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    gridCellIndex dx x = i := by
  rw [gridCellIndex_apply, Int.floor_eq_iff]
  rw [Set.mem_Ico, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one] at hx
  exact ⟨(le_div_iff₀ hdx).mpr hx.1, (div_lt_iff₀ hdx).mpr hx.2⟩

private lemma gridLocalCoord_eq_of_mem_Ico' {dx : ℝ} (hdx : 0 < dx) {i : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ico (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    gridLocalCoord dx x = (x - uniformGridNode dx i) / dx := by
  rw [gridLocalCoord_apply, gridCellIndex_eq_of_mem_Ico' hdx hx, uniformGridNode_apply,
    sub_div, mul_div_cancel_right₀ _ hdx.ne']

/-- Uniform-grid one-dimensional $C^1$ cubic Hermite interpolant $H_{\Delta x}[V, D](x)$ constructed
from nodal values $V : \mathbb{Z} \to \mathbb{R}$ and nodal first derivatives
$D : \mathbb{Z} \to \mathbb{R}$ on spacing `dx`. -/
def cubicHermiteInterp (dx : ℝ) (V D : ℤ → ℝ) (x : ℝ) : ℝ :=
  let i := gridCellIndex dx x
  let s := gridLocalCoord dx x
  hermiteH00 s * V i + hermiteH10 s * (dx * D i) +
    hermiteH01 s * V (i + 1) + hermiteH11 s * (dx * D (i + 1))

lemma cubicHermiteInterp_def (dx : ℝ) (V D : ℤ → ℝ) :
    cubicHermiteInterp dx V D = fun x ↦
      hermiteH00 (gridLocalCoord dx x) * V (gridCellIndex dx x) +
        hermiteH10 (gridLocalCoord dx x) * (dx * D (gridCellIndex dx x)) +
        hermiteH01 (gridLocalCoord dx x) * V (gridCellIndex dx x + 1) +
        hermiteH11 (gridLocalCoord dx x) * (dx * D (gridCellIndex dx x + 1)) := rfl

@[simp, grind =] lemma cubicHermiteInterp_apply (dx : ℝ) (V D : ℤ → ℝ) (x : ℝ) :
    cubicHermiteInterp dx V D x =
      hermiteH00 (gridLocalCoord dx x) * V (gridCellIndex dx x) +
        hermiteH10 (gridLocalCoord dx x) * (dx * D (gridCellIndex dx x)) +
        hermiteH01 (gridLocalCoord dx x) * V (gridCellIndex dx x + 1) +
        hermiteH11 (gridLocalCoord dx x) * (dx * D (gridCellIndex dx x + 1)) := rfl

/-- Smooth cubic polynomial representing `cubicHermiteInterp dx V D` on the $i$-th closed grid
cell $[x_i, x_{i+1}]$. -/
def cubicHermiteCellPoly (dx : ℝ) (V D : ℤ → ℝ) (i : ℤ) (x : ℝ) : ℝ :=
  let s := (x - uniformGridNode dx i) / dx
  hermiteH00 s * V i + hermiteH10 s * (dx * D i) +
    hermiteH01 s * V (i + 1) + hermiteH11 s * (dx * D (i + 1))

lemma cubicHermiteCellPoly_def (dx : ℝ) (V D : ℤ → ℝ) (i : ℤ) :
    cubicHermiteCellPoly dx V D i = fun x ↦
      hermiteH00 ((x - uniformGridNode dx i) / dx) * V i +
        hermiteH10 ((x - uniformGridNode dx i) / dx) * (dx * D i) +
        hermiteH01 ((x - uniformGridNode dx i) / dx) * V (i + 1) +
        hermiteH11 ((x - uniformGridNode dx i) / dx) * (dx * D (i + 1)) := rfl

@[simp, grind =] lemma cubicHermiteCellPoly_apply (dx : ℝ) (V D : ℤ → ℝ) (i : ℤ) (x : ℝ) :
    cubicHermiteCellPoly dx V D i x =
      hermiteH00 ((x - uniformGridNode dx i) / dx) * V i +
        hermiteH10 ((x - uniformGridNode dx i) / dx) * (dx * D i) +
        hermiteH01 ((x - uniformGridNode dx i) / dx) * V (i + 1) +
        hermiteH11 ((x - uniformGridNode dx i) / dx) * (dx * D (i + 1)) := rfl

/-- Exact bridge equating the cell polynomial `cubicHermiteCellPoly dx V D i` with the canonical
two-point interpolant `cubicHermite (uniformGridNode dx i) dx`. -/
theorem cubicHermiteCellPoly_eq_cubicHermite (dx : ℝ) (V D : ℤ → ℝ) (i : ℤ) (x : ℝ) :
    cubicHermiteCellPoly dx V D i x =
      cubicHermite (uniformGridNode dx i) dx (V i) (D i) (V (i + 1)) (D (i + 1)) x := by
  simp only [cubicHermiteCellPoly_apply, cubicHermite_apply, smul_eq_mul]; ring

/-- Value nodality of 1D cubic Hermite interpolation at every grid node `uniformGridNode dx i`
whenever `dx ≠ 0`. -/
theorem cubicHermiteInterp_uniformGridNode {dx : ℝ} (hdx : dx ≠ 0) (V D : ℤ → ℝ) (i : ℤ) :
    cubicHermiteInterp dx V D (uniformGridNode dx i) = V i := by
  rw [cubicHermiteInterp_apply, gridCellIndex_uniformGridNode' hdx,
    gridLocalCoord_uniformGridNode' hdx]
  simp only [hermiteH00_apply, hermiteH10_apply, hermiteH01_apply, hermiteH11_apply]
  ring

/-- For any fixed slope sequence `D : ℤ → ℝ` and `dx ≠ 0`, `fun V ↦ cubicHermiteInterp dx V D`
satisfies `IsNodalGridInterpolator dx`. -/
theorem isNodalGridInterpolator_cubicHermiteInterp {dx : ℝ} (hdx : dx ≠ 0) (D : ℤ → ℝ) :
    IsNodalGridInterpolator dx (fun V ↦ cubicHermiteInterp dx V D) := by
  rw [isNodalGridInterpolator_iff]
  intro V i
  exact cubicHermiteInterp_uniformGridNode hdx V D i

/-- On the entire closed cell `[x_i, x_{i+1}]` (`0 < dx`), `cubicHermiteInterp dx V D` agrees
identically with `cubicHermiteCellPoly dx V D i`. -/
theorem cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc {dx : ℝ} (hdx : 0 < dx)
    (V D : ℤ → ℝ) (i : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    cubicHermiteInterp dx V D x = cubicHermiteCellPoly dx V D i x := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxlt
  · rw [cubicHermiteInterp_uniformGridNode hdx.ne', cubicHermiteCellPoly_apply]
    have hs1 : (uniformGridNode dx (i + 1) - uniformGridNode dx i) / dx = 1 := by
      rw [uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
      have hdx_ne := hdx.ne'; field_simp; ring
    rw [hs1]
    simp only [hermiteH00_apply, hermiteH10_apply, hermiteH01_apply, hermiteH11_apply]
    ring
  · rw [cubicHermiteInterp_apply, cubicHermiteCellPoly_apply,
      gridCellIndex_eq_of_mem_Ico' hdx ⟨hx.1, hxlt⟩,
      gridLocalCoord_eq_of_mem_Ico' hdx ⟨hx.1, hxlt⟩]

/-- Additivity of `cubicHermiteInterp` in the pair `(V, D)`. -/
theorem cubicHermiteInterp_add (dx : ℝ) (V₁ D₁ V₂ D₂ : ℤ → ℝ) (x : ℝ) :
    cubicHermiteInterp dx (V₁ + V₂) (D₁ + D₂) x =
      cubicHermiteInterp dx V₁ D₁ x + cubicHermiteInterp dx V₂ D₂ x := by
  simp only [cubicHermiteInterp_apply, Pi.add_apply]; ring

/-- Scalar homogeneity of `cubicHermiteInterp` in the pair `(V, D)`. -/
theorem cubicHermiteInterp_smul (dx c : ℝ) (V D : ℤ → ℝ) (x : ℝ) :
    cubicHermiteInterp dx (c • V) (c • D) x = c * cubicHermiteInterp dx V D x := by
  simp only [cubicHermiteInterp_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Subtraction compatibility of `cubicHermiteInterp` in the pair `(V, D)`. -/
theorem cubicHermiteInterp_sub (dx : ℝ) (V₁ D₁ V₂ D₂ : ℤ → ℝ) (x : ℝ) :
    cubicHermiteInterp dx (V₁ - V₂) (D₁ - D₂) x =
      cubicHermiteInterp dx V₁ D₁ x - cubicHermiteInterp dx V₂ D₂ x := by
  simp only [cubicHermiteInterp_apply, Pi.sub_apply]; ring

/-- Zero preservation: when values and slopes both vanish, `cubicHermiteInterp` is zero. -/
theorem cubicHermiteInterp_zero (dx x : ℝ) :
    cubicHermiteInterp dx 0 0 x = 0 := by
  simp [cubicHermiteInterp_apply]

/-- Constant preservation: when values equal `c` and slopes vanish, `cubicHermiteInterp` equals `c`
everywhere. -/
theorem cubicHermiteInterp_const (dx c x : ℝ) :
    cubicHermiteInterp dx (fun _ ↦ c) 0 x = c := by
  rw [cubicHermiteInterp_apply]
  simp only [Pi.zero_apply, mul_zero, add_zero, ← add_mul, hermiteH00_add_hermiteH01, one_mul]

/-- Shift invariance of `cubicHermiteInterp` under integer grid translations when `dx ≠ 0`. -/
theorem cubicHermiteInterp_shift {dx : ℝ} (hdx : dx ≠ 0) (V D : ℤ → ℝ) (k : ℤ) (x : ℝ) :
    cubicHermiteInterp dx (fun i ↦ V (i + k)) (fun i ↦ D (i + k)) x =
      cubicHermiteInterp dx V D (x + (k : ℝ) * dx) := by
  rw [cubicHermiteInterp_apply, cubicHermiteInterp_apply, gridCellIndex_add_intCast_mul hdx,
    gridLocalCoord_add_intCast_mul hdx,
    show gridCellIndex dx x + 1 + k = gridCellIndex dx x + k + 1 by ring]

private lemma hasDerivAt_comp_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun y ↦ f (g y)) (f' * g') x :=
  hf.comp x hg

private lemma hasDerivAt_cubicHermiteCellPoly {dx : ℝ} (hdx : dx ≠ 0) (V D : ℤ → ℝ)
    (i : ℤ) (x : ℝ) :
    HasDerivAt (cubicHermiteCellPoly dx V D i)
      ((deriv hermiteH00 ((x - uniformGridNode dx i) / dx) * V i +
        deriv hermiteH10 ((x - uniformGridNode dx i) / dx) * (dx * D i) +
        deriv hermiteH01 ((x - uniformGridNode dx i) / dx) * V (i + 1) +
        deriv hermiteH11 ((x - uniformGridNode dx i) / dx) * (dx * D (i + 1))) / dx) x := by
  have hs : HasDerivAt (fun y ↦ (y - uniformGridNode dx i) / dx) (1 / dx) x := by
    simpa using ((hasDerivAt_id' x).sub_const (uniformGridNode dx i)).div_const dx
  have h00 := (hasDerivAt_comp_fun hs (hasDerivAt_hermiteH00 _)).mul_const (V i)
  have h10 := (hasDerivAt_comp_fun hs (hasDerivAt_hermiteH10 _)).mul_const (dx * D i)
  have h01 := (hasDerivAt_comp_fun hs (hasDerivAt_hermiteH01 _)).mul_const (V (i + 1))
  have h11 := (hasDerivAt_comp_fun hs (hasDerivAt_hermiteH11 _)).mul_const (dx * D (i + 1))
  rw [cubicHermiteCellPoly_def]
  convert ((h00.fun_add h10).fun_add h01).fun_add h11 using 1
  rw [deriv_hermiteH00, deriv_hermiteH10, deriv_hermiteH01, deriv_hermiteH11]
  field_simp

private lemma deriv_cubicHermiteCellPoly_left {dx : ℝ} (hdx : dx ≠ 0) (V D : ℤ → ℝ) (i : ℤ) :
    deriv (cubicHermiteCellPoly dx V D i) (uniformGridNode dx i) = D i := by
  rw [(hasDerivAt_cubicHermiteCellPoly hdx V D i (uniformGridNode dx i)).deriv, sub_self,
    zero_div]
  simp only [deriv_hermiteH00_zero, deriv_hermiteH10_zero, deriv_hermiteH01_zero,
    deriv_hermiteH11_zero]
  field_simp; ring

private lemma deriv_cubicHermiteCellPoly_right {dx : ℝ} (hdx : dx ≠ 0) (V D : ℤ → ℝ) (i : ℤ) :
    deriv (cubicHermiteCellPoly dx V D i) (uniformGridNode dx (i + 1)) = D (i + 1) := by
  rw [(hasDerivAt_cubicHermiteCellPoly hdx V D i (uniformGridNode dx (i + 1))).deriv]
  have hs1 : (uniformGridNode dx (i + 1) - uniformGridNode dx i) / dx = 1 := by
    rw [uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
    field_simp; ring
  rw [hs1]
  simp only [deriv_hermiteH00_one, deriv_hermiteH10_one, deriv_hermiteH01_one,
    deriv_hermiteH11_one]
  field_simp; ring

private lemma left_cell_mem_nhdsWithin_Iic {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    Set.Icc (uniformGridNode dx (i - 1)) (uniformGridNode dx i) ∈
      nhdsWithin (uniformGridNode dx i) (Set.Iic (uniformGridNode dx i)) := by
  rw [mem_nhdsWithin]
  refine ⟨Set.Ioi (uniformGridNode dx (i - 1)), isOpen_Ioi, ?_, fun y hy ↦ ⟨hy.1.le, hy.2⟩⟩
  rw [Set.mem_Ioi, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_one]
  linarith

private lemma right_cell_mem_nhdsWithin_Ici {dx : ℝ} (hdx : 0 < dx) (i : ℤ) :
    Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1)) ∈
      nhdsWithin (uniformGridNode dx i) (Set.Ici (uniformGridNode dx i)) := by
  rw [mem_nhdsWithin]
  refine ⟨Set.Iio (uniformGridNode dx (i + 1)), isOpen_Iio, ?_, fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩
  rw [Set.mem_Iio, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
  linarith

/-- At every grid node `uniformGridNode dx i` (`0 < dx`), `cubicHermiteInterp dx V D` is
differentiable with exact derivative `D i`. -/
theorem hasDerivAt_cubicHermiteInterp_uniformGridNode {dx : ℝ} (hdx : 0 < dx) (V D : ℤ → ℝ)
    (i : ℤ) :
    HasDerivAt (cubicHermiteInterp dx V D) (D i) (uniformGridNode dx i) := by
  have hsub1 : i - 1 + 1 = i := by ring
  have hleft_poly : HasDerivAt (cubicHermiteCellPoly dx V D (i - 1)) (D i)
      (uniformGridNode dx i) := by
    have hd := hasDerivAt_cubicHermiteCellPoly hdx.ne' V D (i - 1) (uniformGridNode dx i)
    have hr := deriv_cubicHermiteCellPoly_right hdx.ne' V D (i - 1)
    rw [hsub1, hd.deriv] at hr; rwa [hr] at hd
  have hright_poly : HasDerivAt (cubicHermiteCellPoly dx V D i) (D i)
      (uniformGridNode dx i) := by
    have hd := hasDerivAt_cubicHermiteCellPoly hdx.ne' V D i (uniformGridNode dx i)
    have hl := deriv_cubicHermiteCellPoly_left hdx.ne' V D i
    rw [hd.deriv] at hl; rwa [hl] at hd
  have hleft : HasDerivWithinAt (cubicHermiteInterp dx V D) (D i)
      (Set.Iic (uniformGridNode dx i)) (uniformGridNode dx i) := by
    refine hleft_poly.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [left_cell_mem_nhdsWithin_Iic hdx i] with y hy
      exact cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdx V D (i - 1)
        (by rwa [hsub1])
    · exact cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdx V D (i - 1)
        (by rw [hsub1, Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub,
              Int.cast_one]; exact ⟨by linarith, le_rfl⟩)
  have hright : HasDerivWithinAt (cubicHermiteInterp dx V D) (D i)
      (Set.Ici (uniformGridNode dx i)) (uniformGridNode dx i) := by
    refine hright_poly.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [right_cell_mem_nhdsWithin_Ici hdx i] with y hy
      exact cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdx V D i hy
    · exact cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdx V D i
        (by rw [Set.mem_Icc, uniformGridNode_apply, uniformGridNode_apply, Int.cast_add,
              Int.cast_one]; exact ⟨le_rfl, by linarith⟩)
  exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici]; exact hleft.union hright)

/-- Derivative nodality of 1D cubic Hermite interpolation at every grid node (`0 < dx`). -/
theorem deriv_cubicHermiteInterp_uniformGridNode {dx : ℝ} (hdx : 0 < dx) (V D : ℤ → ℝ) (i : ℤ) :
    deriv (cubicHermiteInterp dx V D) (uniformGridNode dx i) = D i :=
  (hasDerivAt_cubicHermiteInterp_uniformGridNode hdx V D i).deriv

/-- On every closed cell `[x_i, x_{i+1}]` (`0 < dx`), `cubicHermiteInterp dx V D` has derivative
matching `deriv (cubicHermiteCellPoly dx V D i) x`. -/
theorem hasDerivAt_cubicHermiteInterp_of_mem_Icc {dx : ℝ} (hdx : 0 < dx) (V D : ℤ → ℝ)
    (i : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    HasDerivAt (cubicHermiteInterp dx V D)
      (deriv (cubicHermiteCellPoly dx V D i) x) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hxgt
  · rw [deriv_cubicHermiteCellPoly_left hdx.ne']
    exact hasDerivAt_cubicHermiteInterp_uniformGridNode hdx V D i
  · rcases eq_or_lt_of_le hx.2 with rfl | hxlt
    · rw [deriv_cubicHermiteCellPoly_right hdx.ne']
      exact hasDerivAt_cubicHermiteInterp_uniformGridNode hdx V D (i + 1)
    · have hpoly := hasDerivAt_cubicHermiteCellPoly hdx.ne' V D i x
      rw [hpoly.deriv]
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxgt hxlt] with y hy
      exact cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdx V D i ⟨hy.1.le, hy.2.le⟩

/-- On every closed cell `[x_i, x_{i+1}]` (`0 < dx`), `deriv (cubicHermiteInterp dx V D) x`
coincides with `deriv (cubicHermiteCellPoly dx V D i) x`. -/
theorem deriv_cubicHermiteInterp_of_mem_Icc {dx : ℝ} (hdx : 0 < dx) (V D : ℤ → ℝ)
    (i : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (uniformGridNode dx i) (uniformGridNode dx (i + 1))) :
    deriv (cubicHermiteInterp dx V D) x = deriv (cubicHermiteCellPoly dx V D i) x :=
  (hasDerivAt_cubicHermiteInterp_of_mem_Icc hdx V D i hx).deriv

private lemma mem_Icc_uniformGridNode_gridCellIndex {dx : ℝ} (hdx : 0 < dx) (x : ℝ) :
    x ∈ Set.Icc (uniformGridNode dx (gridCellIndex dx x))
      (uniformGridNode dx (gridCellIndex dx x + 1)) := by
  set i := gridCellIndex dx x
  have hs := gridLocalCoord_mem_Ico dx x
  rw [Set.mem_Icc, uniformGridNode_add_localCoord hdx.ne' x, uniformGridNode_apply,
    uniformGridNode_apply, Int.cast_add, Int.cast_one]
  exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

/-- For `0 < dx`, `cubicHermiteInterp dx V D` is differentiable everywhere on `ℝ`. -/
theorem differentiable_cubicHermiteInterp {dx : ℝ} (hdx : 0 < dx) (V D : ℤ → ℝ) :
    Differentiable ℝ (cubicHermiteInterp dx V D) := fun x ↦
  (hasDerivAt_cubicHermiteInterp_of_mem_Icc hdx V D (gridCellIndex dx x)
    (mem_Icc_uniformGridNode_gridCellIndex hdx x)).differentiableAt

/-- Global $C^1(\mathbb{R})$ smoothness of the uniform-grid cubic Hermite interpolant when
`0 < dx`. -/
theorem contDiff_one_cubicHermiteInterp {dx : ℝ} (hdx : 0 < dx) (V D : ℤ → ℝ) :
    ContDiff ℝ 1 (cubicHermiteInterp dx V D) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨differentiable_cubicHermiteInterp hdx V D, ?_⟩
  rw [continuous_iff_continuousAt]
  intro x₀
  set i := gridCellIndex dx x₀
  have hs := gridLocalCoord_mem_Ico dx x₀
  have hx₀_ge : uniformGridNode dx i ≤ x₀ := by
    rw [uniformGridNode_add_localCoord hdx.ne' x₀]; nlinarith [hs.1]
  have hx₀_lt : x₀ < uniformGridNode dx (i + 1) := by
    rw [uniformGridNode_add_localCoord hdx.ne' x₀, uniformGridNode_apply, uniformGridNode_apply,
      Int.cast_add, Int.cast_one]
    nlinarith [hs.2]
  have hpoly_cont : ∀ k : ℤ, Continuous (deriv (cubicHermiteCellPoly dx V D k)) := by
    intro k
    have hfun : deriv (cubicHermiteCellPoly dx V D k) = fun x ↦
        (deriv hermiteH00 ((x - uniformGridNode dx k) / dx) * V k +
          deriv hermiteH10 ((x - uniformGridNode dx k) / dx) * (dx * D k) +
          deriv hermiteH01 ((x - uniformGridNode dx k) / dx) * V (k + 1) +
          deriv hermiteH11 ((x - uniformGridNode dx k) / dx) * (dx * D (k + 1))) / dx := by
      ext x; exact (hasDerivAt_cubicHermiteCellPoly hdx.ne' V D k x).deriv
    rw [hfun]
    simp only [deriv_hermiteH00, deriv_hermiteH10, deriv_hermiteH01, deriv_hermiteH11]
    fun_prop
  rcases eq_or_lt_of_le hx₀_ge with hx₀_eq | hgt
  · rw [← hx₀_eq]
    have hsub1 : i - 1 + 1 = i := by ring
    have hpt_left : deriv (cubicHermiteInterp dx V D) (uniformGridNode dx i) =
        deriv (cubicHermiteCellPoly dx V D (i - 1)) (uniformGridNode dx i) := by
      rw [deriv_cubicHermiteInterp_uniformGridNode hdx]
      have hr := deriv_cubicHermiteCellPoly_right hdx.ne' V D (i - 1)
      rw [hsub1] at hr; exact hr.symm
    have hpt_right : deriv (cubicHermiteInterp dx V D) (uniformGridNode dx i) =
        deriv (cubicHermiteCellPoly dx V D i) (uniformGridNode dx i) := by
      rw [deriv_cubicHermiteInterp_uniformGridNode hdx, deriv_cubicHermiteCellPoly_left hdx.ne']
    have hleft : ContinuousWithinAt (deriv (cubicHermiteInterp dx V D))
        (Set.Iic (uniformGridNode dx i)) (uniformGridNode dx i) := by
      refine ((hpoly_cont (i - 1)).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
        hpt_left
      filter_upwards [left_cell_mem_nhdsWithin_Iic hdx i] with y hy
      exact deriv_cubicHermiteInterp_of_mem_Icc hdx V D (i - 1) (by rwa [hsub1])
    have hright : ContinuousWithinAt (deriv (cubicHermiteInterp dx V D))
        (Set.Ici (uniformGridNode dx i)) (uniformGridNode dx i) := by
      refine ((hpoly_cont i).continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ hpt_right
      filter_upwards [right_cell_mem_nhdsWithin_Ici hdx i] with y hy
      exact deriv_cubicHermiteInterp_of_mem_Icc hdx V D i hy
    exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  · refine (hpoly_cont i).continuousAt.congr ?_
    filter_upwards [Ioo_mem_nhds hgt hx₀_lt] with y hy
    exact (deriv_cubicHermiteInterp_of_mem_Icc hdx V D i ⟨hy.1.le, hy.2.le⟩).symm

/-- Continuity of `cubicHermiteInterp dx V D` on `ℝ` for `0 < dx`. -/
theorem continuous_cubicHermiteInterp {dx : ℝ} (hdx : 0 < dx) (V D : ℤ → ℝ) :
    Continuous (cubicHermiteInterp dx V D) :=
  (contDiff_one_cubicHermiteInterp hdx V D).continuous

/-- Exact cubic polynomial reproduction of `cubicHermiteInterp` on a uniform grid (`0 < dx`):
for every polynomial $P \in \mathbb{R}[X]$ with `P.degree ≤ 3`, sampling $P$ and $P'$ at the grid
nodes reproduces $P(x)$ identically for all $x \in \mathbb{R}$. -/
theorem cubicHermiteInterp_reproduces_cubic {dx : ℝ} (hdx : 0 < dx) {P : ℝ[X]}
    (hP : P.degree ≤ 3) (x : ℝ) :
    cubicHermiteInterp dx (sampleUniformGrid dx (fun y ↦ P.eval y))
      (sampleUniformGrid dx (deriv (fun y ↦ P.eval y))) x = P.eval x := by
  set i := gridCellIndex dx x
  have hab : uniformGridNode dx i < uniformGridNode dx (i + 1) := by
    rw [uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]; linarith
  have hba : uniformGridNode dx (i + 1) - uniformGridNode dx i = dx := by
    rw [uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  rw [cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdx _ _ i
    (mem_Icc_uniformGridNode_gridCellIndex hdx x), cubicHermiteCellPoly_apply]
  simp only [sampleUniformGrid_apply]
  have hrep := cubicHermiteIntervalInterp_reproduces_cubic hab hP x
  rw [cubicHermiteIntervalInterp_apply, hba] at hrep
  exact hrep

/-- First-derivative exactness of `cubicHermiteInterp` on cubic polynomials (`0 < dx`,
`P.degree ≤ 3`). -/
theorem deriv_cubicHermiteInterp_reproduces_cubic {dx : ℝ} (hdx : 0 < dx) {P : ℝ[X]}
    (hP : P.degree ≤ 3) (x : ℝ) :
    deriv (cubicHermiteInterp dx (sampleUniformGrid dx (fun y ↦ P.eval y))
      (sampleUniformGrid dx (deriv (fun y ↦ P.eval y)))) x =
        deriv (fun y ↦ P.eval y) x := by
  have hfun : cubicHermiteInterp dx (sampleUniformGrid dx (fun y ↦ P.eval y))
      (sampleUniformGrid dx (deriv (fun y ↦ P.eval y))) = fun y ↦ P.eval y := by
    ext y; exact cubicHermiteInterp_reproduces_cubic hdx hP y
  rw [hfun]

end UniformGridCubicHermite

section RolleErrorBoundsAndSharpness

private lemma exists_iteratedDeriv_two_eq_zero_of_three_roots' {f : ℝ → ℝ} {t₀ t₁ t₂ : ℝ}
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (hf : ContDiff ℝ 2 f)
    (h0 : f t₀ = 0) (h1 : f t₁ = 0) (h2 : f t₂ = 0) :
    ∃ ξ ∈ Set.Ioo t₀ t₂, iteratedDeriv 2 f ξ = 0 := by
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_zero h01 hf.continuous.continuousOn (h0.trans h1.symm)
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero h12 hf.continuous.continuousOn (h1.trans h2.symm)
  have hf' : ContDiff ℝ 1 (deriv f) := hf.deriv'
  obtain ⟨ξ, hξ, hdξ⟩ := exists_deriv_eq_zero (hc₁.2.trans hc₂.1) hf'.continuous.continuousOn
    (hdc₁.trans hdc₂.symm)
  exact ⟨ξ, ⟨hc₁.1.trans hξ.1, hξ.2.trans hc₂.2⟩,
    by rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hdξ⟩

private lemma exists_iteratedDeriv_three_eq_zero_of_four_roots {f : ℝ → ℝ} {t₀ t₁ t₂ t₃ : ℝ}
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) (hf : ContDiff ℝ 3 f)
    (h0 : f t₀ = 0) (h1 : f t₁ = 0) (h2 : f t₂ = 0) (h3 : f t₃ = 0) :
    ∃ ξ ∈ Set.Ioo t₀ t₃, iteratedDeriv 3 f ξ = 0 := by
  obtain ⟨c₀, hc₀, hdc₀⟩ := exists_deriv_eq_zero h01 hf.continuous.continuousOn (h0.trans h1.symm)
  obtain ⟨c₁, hc₁, hdc₁⟩ := exists_deriv_eq_zero h12 hf.continuous.continuousOn (h1.trans h2.symm)
  obtain ⟨c₂, hc₂, hdc₂⟩ := exists_deriv_eq_zero h23 hf.continuous.continuousOn (h2.trans h3.symm)
  obtain ⟨ξ, hξ, hdξ⟩ := exists_iteratedDeriv_two_eq_zero_of_three_roots'
    (hc₀.2.trans hc₁.1) (hc₁.2.trans hc₂.1) hf.deriv' hdc₀ hdc₁ hdc₂
  refine ⟨ξ, ⟨hc₀.1.trans hξ.1, hξ.2.trans hc₂.2⟩, ?_⟩
  rw [iteratedDeriv_succ']; exact hdξ

private lemma iteratedDeriv_comp_affine' {n : ℕ} {w : ℝ → ℝ} (hw : ContDiff ℝ n w)
    (x₀ dx s : ℝ) :
    iteratedDeriv n (fun t ↦ w (x₀ + t * dx)) s = dx ^ n * iteratedDeriv n w (x₀ + s * dx) := by
  have h1 : (fun t ↦ w (x₀ + t * dx)) = fun t ↦ (fun u ↦ w (x₀ + u)) (dx * t) := by ext t; ring_nf
  have hshift : ContDiff ℝ n (fun u ↦ w (x₀ + u)) := hw.comp (contDiff_const.add contDiff_id)
  rw [h1, iteratedDeriv_comp_const_mul hshift dx, iteratedDeriv_comp_const_add]; ring_nf

private lemma iteratedDeriv_sub_sub_mul' {n : ℕ} {g P ω : ℝ → ℝ} (hg : ContDiff ℝ n g)
    (hP : ContDiff ℝ n P) (hω : ContDiff ℝ n ω) (γ ξ : ℝ) :
    iteratedDeriv n (fun s ↦ g s - P s - γ * ω s) ξ =
      iteratedDeriv n g ξ - iteratedDeriv n P ξ - γ * iteratedDeriv n ω ξ := by
  rw [iteratedDeriv_fun_sub (hg.sub hP).contDiffAt (contDiff_const.mul hω).contDiffAt,
    iteratedDeriv_fun_sub hg.contDiffAt hP.contDiffAt, iteratedDeriv_const_mul_field]

private lemma iteratedDeriv_three_quadratic (a₂ a₁ a₀ ξ : ℝ) :
    iteratedDeriv 3 (fun t ↦ a₂ * t ^ 2 + a₁ * t + a₀) ξ = 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_pow, iteratedDeriv_fun_id, iteratedDeriv_const]
  norm_num [Nat.descFactorial]

private lemma iteratedDeriv_four_cubic' (a₃ a₂ a₁ a₀ ξ : ℝ) :
    iteratedDeriv 4 (fun t ↦ a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) ξ = 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_pow, iteratedDeriv_pow, iteratedDeriv_fun_id, iteratedDeriv_const]
  norm_num [Nat.descFactorial]

private lemma iteratedDeriv_four_hermite_omega (ξ : ℝ) :
    iteratedDeriv 4 (fun t ↦ t ^ 2 * (t - 1) ^ 2) ξ = 24 := by
  have h' : (fun t : ℝ ↦ t ^ 2 * (t - 1) ^ 2) =
      fun t ↦ t ^ 4 + ((-2 : ℝ) * t ^ 3 + 1 * t ^ 2 + 0 * t + 0) := by ext t; ring
  rw [h', iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_pow,
    iteratedDeriv_four_cubic']
  norm_num [Nat.descFactorial]

private lemma iteratedDeriv_three_monic_cubic (a₂ a₁ a₀ ξ : ℝ) :
    iteratedDeriv 3 (fun t ↦ t ^ 3 + (a₂ * t ^ 2 + a₁ * t + a₀)) ξ = 6 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_pow,
    iteratedDeriv_three_quadratic]
  norm_num [Nat.descFactorial]

/-- Rescaled cell polynomial $t \mapsto P_{\Delta x, i}[V, D](x_i + t \Delta x)$ expressed as an
explicit cubic in $t$. -/
private lemma cubicHermiteCellPoly_comp_affine_eq {dx : ℝ} (hdx : dx ≠ 0) (V D : ℤ → ℝ)
    (i : ℤ) :
    (fun t ↦ cubicHermiteCellPoly dx V D i (uniformGridNode dx i + t * dx)) =
      fun t ↦
        (2 * V i + dx * D i - 2 * V (i + 1) + dx * D (i + 1)) * t ^ 3 +
          (-3 * V i - 2 * (dx * D i) + 3 * V (i + 1) - dx * D (i + 1)) * t ^ 2 +
          (dx * D i) * t + V i := by
  ext t
  rw [cubicHermiteCellPoly_apply, add_sub_cancel_left, mul_div_cancel_right₀ _ hdx,
    hermiteH00_apply, hermiteH10_apply, hermiteH01_apply, hermiteH11_apply]
  ring

private def cellRescaledError (dx : ℝ) (u : ℝ → ℝ) (i : ℤ) (t : ℝ) : ℝ :=
  u (uniformGridNode dx i + t * dx) -
    cubicHermiteCellPoly dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) i
      (uniformGridNode dx i + t * dx)

private lemma contDiff_cellRescaledError {n : ℕ} (dx : ℝ) {u : ℝ → ℝ} (hu : ContDiff ℝ n u)
    (i : ℤ) :
    ContDiff ℝ n (cellRescaledError dx u i) := by
  unfold cellRescaledError
  refine (hu.comp (contDiff_const.add (contDiff_id.mul contDiff_const))).sub ?_
  simp only [cubicHermiteCellPoly_apply, hermiteH00_apply, hermiteH10_apply, hermiteH01_apply,
    hermiteH11_apply]
  fun_prop

private lemma cellRescaledError_zero (dx : ℝ) (u : ℝ → ℝ) (i : ℤ) :
    cellRescaledError dx u i 0 = 0 := by
  simp only [cellRescaledError, cubicHermiteCellPoly_apply, zero_mul, add_zero, sub_self, zero_div,
    sampleUniformGrid_apply, hermiteH00_apply, hermiteH10_apply, hermiteH01_apply,
    hermiteH11_apply]
  ring

private lemma cellRescaledError_one {dx : ℝ} (hdx : dx ≠ 0) (u : ℝ → ℝ) (i : ℤ) :
    cellRescaledError dx u i 1 = 0 := by
  have hx1 : uniformGridNode dx i + 1 * dx = uniformGridNode dx (i + 1) := by
    simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  have hs1 : (uniformGridNode dx (i + 1) - uniformGridNode dx i) / dx = 1 := by
    rw [uniformGridNode_apply, uniformGridNode_apply, Int.cast_add, Int.cast_one]
    field_simp; ring
  simp only [cellRescaledError, cubicHermiteCellPoly_apply, hx1, hs1, sampleUniformGrid_apply,
    hermiteH00_apply, hermiteH10_apply, hermiteH01_apply, hermiteH11_apply]
  ring

private lemma deriv_cellRescaledError {n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) (hn : (n : WithTop ℕ∞) ≠ 0) (i : ℤ) (t : ℝ) :
    deriv (cellRescaledError dx u i) t =
      dx * (deriv u (uniformGridNode dx i + t * dx) -
        deriv (cubicHermiteCellPoly dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) i)
          (uniformGridNode dx i + t * dx)) := by
  have hu_diff : DifferentiableAt ℝ u (uniformGridNode dx i + t * dx) :=
    (hu.differentiable hn) (uniformGridNode dx i + t * dx)
  have hlin : HasDerivAt (fun τ ↦ uniformGridNode dx i + τ * dx) dx t := by
    simpa using ((hasDerivAt_id' t).mul_const dx).const_add (uniformGridNode dx i)
  have hdg : HasDerivAt (fun τ ↦ u (uniformGridNode dx i + τ * dx))
      (dx * deriv u (uniformGridNode dx i + t * dx)) t := by
    convert hasDerivAt_comp_fun hlin hu_diff.hasDerivAt using 1; ring
  have hp_diff := hasDerivAt_cubicHermiteCellPoly hdx (sampleUniformGrid dx u)
    (sampleUniformGrid dx (deriv u)) i (uniformGridNode dx i + t * dx)
  have hdp : HasDerivAt
      (fun τ ↦ cubicHermiteCellPoly dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) i
        (uniformGridNode dx i + τ * dx))
      (dx * deriv (cubicHermiteCellPoly dx (sampleUniformGrid dx u)
        (sampleUniformGrid dx (deriv u)) i) (uniformGridNode dx i + t * dx)) t := by
    rw [hp_diff.deriv]
    convert hasDerivAt_comp_fun hlin hp_diff using 1; ring
  unfold cellRescaledError
  rw [(hdg.fun_sub hdp).deriv]; ring

private lemma deriv_cellRescaledError_zero {n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) (hn : (n : WithTop ℕ∞) ≠ 0) (i : ℤ) :
    deriv (cellRescaledError dx u i) 0 = 0 := by
  rw [deriv_cellRescaledError hdx hu hn i 0, zero_mul, add_zero,
    deriv_cubicHermiteCellPoly_left hdx, sampleUniformGrid_apply, sub_self, mul_zero]

private lemma deriv_cellRescaledError_one {n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) (hn : (n : WithTop ℕ∞) ≠ 0) (i : ℤ) :
    deriv (cellRescaledError dx u i) 1 = 0 := by
  have hx1 : uniformGridNode dx i + 1 * dx = uniformGridNode dx (i + 1) := by
    simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
  rw [deriv_cellRescaledError hdx hu hn i 1, hx1, deriv_cubicHermiteCellPoly_right hdx,
    sampleUniformGrid_apply, sub_self, mul_zero]

private lemma iteratedDeriv_cellRescaledError {n : ℕ} {dx : ℝ} (hdx : dx ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ n u) (i : ℤ) (η : ℝ) :
    iteratedDeriv n (cellRescaledError dx u i) η =
      dx ^ n * iteratedDeriv n u (uniformGridNode dx i + η * dx) -
        iteratedDeriv n (fun t ↦ cubicHermiteCellPoly dx (sampleUniformGrid dx u)
          (sampleUniformGrid dx (deriv u)) i (uniformGridNode dx i + t * dx)) η := by
  have hg_cont : ContDiff ℝ n (fun t ↦ u (uniformGridNode dx i + t * dx)) :=
    hu.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hp_cont : ContDiff ℝ n (fun t ↦ cubicHermiteCellPoly dx (sampleUniformGrid dx u)
      (sampleUniformGrid dx (deriv u)) i (uniformGridNode dx i + t * dx)) := by
    rw [cubicHermiteCellPoly_comp_affine_eq hdx]; fun_prop
  unfold cellRescaledError
  rw [iteratedDeriv_fun_sub hg_cont.contDiffAt hp_cont.contDiffAt,
    iteratedDeriv_comp_affine' hu (uniformGridNode dx i) dx η]

/-- Quantitative $C^4$ Rolle value error bound for 1D uniform-grid cubic Hermite interpolation:
if `0 < dx`, `ContDiff ℝ 4 u`, and `∀ y, ‖iteratedDeriv 4 u y‖ ≤ M₄`, then for every `x : ℝ`,
`|u x - cubicHermiteInterp dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) x| ≤
(M₄ / 384) * dx ^ 4`. -/
theorem abs_sub_cubicHermiteInterp_le {dx M₄ : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hM₄ : ∀ y : ℝ, ‖iteratedDeriv 4 u y‖ ≤ M₄) (x : ℝ) :
    |u x - cubicHermiteInterp dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) x| ≤
      M₄ / 384 * dx ^ 4 := by
  have hM₄_abs : ∀ y : ℝ, |iteratedDeriv 4 u y| ≤ M₄ := fun y ↦ by
    simpa only [Real.norm_eq_abs] using hM₄ y
  have hM0 : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄_abs x)
  let i := gridCellIndex dx x; let s := gridLocalCoord dx x
  have hs : 0 ≤ s ∧ s < 1 := gridLocalCoord_mem_Ico dx x
  have hx : x = uniformGridNode dx i + s * dx := uniformGridNode_add_localCoord hdx.ne' x
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · have hxeq : x = uniformGridNode dx i := by rw [hx, ← hs0]; ring
    rw [hxeq, cubicHermiteInterp_uniformGridNode hdx.ne', sampleUniformGrid_apply, sub_self,
      abs_zero]
    positivity
  · let e := cellRescaledError dx u i
    have he_cont : ContDiff ℝ 4 e := contDiff_cellRescaledError dx hu i
    let ω : ℝ → ℝ := fun t ↦ t ^ 2 * (t - 1) ^ 2
    have hωs_pos : 0 < ω s :=
      mul_pos (sq_pos_of_pos hs_pos) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.2.ne))
    let γ : ℝ := e s / ω s
    have hω_cont : ContDiff ℝ 4 ω := by fun_prop
    let φ : ℝ → ℝ := fun t ↦ e t - γ * ω t
    have hφ_cont : ContDiff ℝ 4 φ := he_cont.sub (contDiff_const.mul hω_cont)
    have hφ0 : φ 0 = 0 := by simp only [φ, e, ω, cellRescaledError_zero]; ring
    have hφs : φ s = 0 := by simp only [φ, γ, div_mul_cancel₀ _ hωs_pos.ne', sub_self]
    have hφ1 : φ 1 = 0 := by simp only [φ, e, ω, cellRescaledError_one hdx.ne']; ring
    have hω_deriv : ∀ t : ℝ, HasDerivAt ω (2 * t * (t - 1) ^ 2 + t ^ 2 * (2 * (t - 1))) t := by
      intro t
      have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun τ : ℝ ↦ (τ - 1) ^ 2) (2 * (t - 1)) t := by
        convert hasDerivAt_comp_fun ((hasDerivAt_id' t).sub_const 1)
          (hasDerivAt_pow 2 (t - 1)) using 1
        norm_num
      exact h1.fun_mul h2
    have hφ'_0 : deriv φ 0 = 0 := by
      have he_d0 : HasDerivAt e (deriv e 0) 0 :=
        ((he_cont.differentiable (by norm_num)) 0).hasDerivAt
      rw [(he_d0.fun_sub ((hω_deriv 0).const_mul γ)).deriv,
        deriv_cellRescaledError_zero hdx.ne' hu (by norm_num)]; ring
    have hφ'_1 : deriv φ 1 = 0 := by
      have he_d1 : HasDerivAt e (deriv e 1) 1 :=
        ((he_cont.differentiable (by norm_num)) 1).hasDerivAt
      rw [(he_d1.fun_sub ((hω_deriv 1).const_mul γ)).deriv,
        deriv_cellRescaledError_one hdx.ne' hu (by norm_num)]; ring
    obtain ⟨α₁, hα₁, hdα₁⟩ := exists_deriv_eq_zero hs_pos hφ_cont.continuous.continuousOn
      (hφ0.trans hφs.symm)
    obtain ⟨α₂, hα₂, hdα₂⟩ := exists_deriv_eq_zero hs.2 hφ_cont.continuous.continuousOn
      (hφs.trans hφ1.symm)
    obtain ⟨ξ, _, hdξ⟩ := exists_iteratedDeriv_three_eq_zero_of_four_roots
      hα₁.1 (hα₁.2.trans hα₂.1) hα₂.2 hφ_cont.deriv' hφ'_0 hdα₁ hdα₂ hφ'_1
    have hφ4_zero : iteratedDeriv 4 φ ξ = 0 := by rw [iteratedDeriv_succ']; exact hdξ
    have hp4 : iteratedDeriv 4
        (fun t ↦ cubicHermiteCellPoly dx (sampleUniformGrid dx u)
          (sampleUniformGrid dx (deriv u)) i (uniformGridNode dx i + t * dx)) ξ = 0 := by
      rw [cubicHermiteCellPoly_comp_affine_eq hdx.ne']
      exact iteratedDeriv_four_cubic' _ _ _ _ ξ
    have hφ4 : iteratedDeriv 4 φ ξ =
        iteratedDeriv 4 (cellRescaledError dx u i) ξ - γ * iteratedDeriv 4 ω ξ := by
      rw [iteratedDeriv_fun_sub he_cont.contDiffAt (contDiff_const.mul hω_cont).contDiffAt,
        iteratedDeriv_const_mul_field]
    rw [hφ4_zero, iteratedDeriv_cellRescaledError hdx.ne' hu i ξ, hp4, sub_zero,
      iteratedDeriv_four_hermite_omega] at hφ4
    have hγ : γ = dx ^ 4 * iteratedDeriv 4 u (uniformGridNode dx i + ξ * dx) / 24 := by linarith
    have herr : u x -
        cubicHermiteInterp dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) x =
        dx ^ 4 * iteratedDeriv 4 u (uniformGridNode dx i + ξ * dx) / 24 * ω s := by
      rw [cubicHermiteInterp_eq_cubicHermiteCellPoly_of_mem_Icc hdx _ _ i
        (mem_Icc_uniformGridNode_gridCellIndex hdx x)]
      have hes : e s = u x - cubicHermiteCellPoly dx (sampleUniformGrid dx u)
          (sampleUniformGrid dx (deriv u)) i x := by
        simp only [e, cellRescaledError, ← hx]
      have h1 : e s = γ * ω s := by simp only [γ, div_mul_cancel₀ _ hωs_pos.ne']
      rw [← hes, h1, hγ]
    have hω_le : ω s ≤ 1 / 16 := by
      have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have h2 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2.le)
      rw [show ω s = (s * (1 - s)) ^ 2 by simp only [ω]; ring]; nlinarith
    rw [herr, abs_mul, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hdx.le 4),
      abs_of_pos (a := (24 : ℝ)) (by norm_num), abs_of_pos hωs_pos]
    calc
      dx ^ 4 * |iteratedDeriv 4 u (uniformGridNode dx i + ξ * dx)| / 24 * ω s
        ≤ dx ^ 4 * M₄ / 24 * (1 / 16) := by
          refine mul_le_mul ?_ hω_le hωs_pos.le (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hM₄_abs _) (pow_nonneg hdx.le 4)) (by norm_num)
      _ = M₄ / 384 * dx ^ 4 := by ring

/-- Quantitative $C^4$ Rolle first-derivative error bound for 1D uniform-grid cubic Hermite
interpolation: if `0 < dx`, `ContDiff ℝ 4 u`, and `∀ y, ‖iteratedDeriv 4 u y‖ ≤ M₄`, then for
every `x : ℝ`, the first-derivative error $|u'(x) - (H_{\Delta x}[u, u'])'(x)|$ is bounded by
`(M₄ / 24) * dx ^ 3`. -/
theorem abs_deriv_sub_deriv_cubicHermiteInterp_le {dx M₄ : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (hM₄ : ∀ y : ℝ, ‖iteratedDeriv 4 u y‖ ≤ M₄) (x : ℝ) :
    |deriv u x - deriv (cubicHermiteInterp dx (sampleUniformGrid dx u)
      (sampleUniformGrid dx (deriv u))) x| ≤ M₄ / 24 * dx ^ 3 := by
  have hM₄_abs : ∀ y : ℝ, |iteratedDeriv 4 u y| ≤ M₄ := fun y ↦ by
    simpa only [Real.norm_eq_abs] using hM₄ y
  have hM0 : 0 ≤ M₄ := (abs_nonneg _).trans (hM₄_abs x)
  let i := gridCellIndex dx x; let s := gridLocalCoord dx x
  have hs : 0 ≤ s ∧ s < 1 := gridLocalCoord_mem_Ico dx x
  have hx : x = uniformGridNode dx i + s * dx := uniformGridNode_add_localCoord hdx.ne' x
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · have hxeq : x = uniformGridNode dx i := by rw [hx, ← hs0]; ring
    rw [hxeq, deriv_cubicHermiteInterp_uniformGridNode hdx, sampleUniformGrid_apply, sub_self,
      abs_zero]
    positivity
  · let e := cellRescaledError dx u i
    have he_cont : ContDiff ℝ 4 e := contDiff_cellRescaledError dx hu i
    obtain ⟨c, hc, he'_c⟩ := exists_deriv_eq_zero zero_lt_one he_cont.continuous.continuousOn
      ((cellRescaledError_zero dx u i).trans (cellRescaledError_one hdx.ne' u i).symm)
    have htarget_eq : deriv u x -
        deriv (cubicHermiteInterp dx (sampleUniformGrid dx u)
          (sampleUniformGrid dx (deriv u))) x = deriv e s / dx := by
      rw [deriv_cubicHermiteInterp_of_mem_Icc hdx _ _ i
        (mem_Icc_uniformGridNode_gridCellIndex hdx x)]
      have hds := deriv_cellRescaledError hdx.ne' hu (by norm_num) i s
      rw [← hx] at hds
      change _ = deriv (cellRescaledError dx u i) s / dx
      rw [hds, mul_div_cancel_left₀ _ hdx.ne']
    rcases eq_or_ne s c with rfl | hsc
    · rw [htarget_eq, he'_c, zero_div, abs_zero]; positivity
    · let πc : ℝ → ℝ := fun t ↦ t * (t - c) * (t - 1)
      have hπs_ne : πc s ≠ 0 :=
        mul_ne_zero (mul_ne_zero hs_pos.ne' (sub_ne_zero.mpr hsc)) (sub_ne_zero.mpr hs.2.ne)
      let κ : ℝ := deriv e s / πc s
      have hπ_cont : ContDiff ℝ 3 πc := by fun_prop
      let ψ : ℝ → ℝ := fun t ↦ deriv e t - κ * πc t
      have hψ_cont : ContDiff ℝ 3 ψ := he_cont.deriv'.sub (contDiff_const.mul hπ_cont)
      have hψ0 : ψ 0 = 0 := by
        simp only [ψ, πc, e, deriv_cellRescaledError_zero hdx.ne' hu (by norm_num)]; ring
      have hψ1 : ψ 1 = 0 := by
        simp only [ψ, πc, e, deriv_cellRescaledError_one hdx.ne' hu (by norm_num)]; ring
      have hψc : ψ c = 0 := by simp only [ψ, πc, he'_c]; ring
      have hψs : ψ s = 0 := by simp only [ψ, κ, div_mul_cancel₀ _ hπs_ne, sub_self]
      obtain ⟨η, _, hdη⟩ : ∃ η ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 3 ψ η = 0 := by
        rcases lt_or_gt_of_ne hsc with hsc_lt | hcs_lt
        · exact exists_iteratedDeriv_three_eq_zero_of_four_roots hs_pos hsc_lt hc.2
            hψ_cont hψ0 hψs hψc hψ1
        · exact exists_iteratedDeriv_three_eq_zero_of_four_roots hc.1 hcs_lt hs.2
            hψ_cont hψ0 hψc hψs hψ1
      have hp4 : iteratedDeriv 4
          (fun t ↦ cubicHermiteCellPoly dx (sampleUniformGrid dx u)
            (sampleUniformGrid dx (deriv u)) i (uniformGridNode dx i + t * dx)) η = 0 := by
        rw [cubicHermiteCellPoly_comp_affine_eq hdx.ne']
        exact iteratedDeriv_four_cubic' _ _ _ _ η
      have he4 : iteratedDeriv 3 (deriv e) η =
          dx ^ 4 * iteratedDeriv 4 u (uniformGridNode dx i + η * dx) := by
        rw [← iteratedDeriv_succ']
        change iteratedDeriv 4 (cellRescaledError dx u i) η = _
        rw [iteratedDeriv_cellRescaledError hdx.ne' hu i η, hp4, sub_zero]
      have hπ3 : iteratedDeriv 3 πc η = 6 := by
        have hπ_eq : πc = fun t ↦ t ^ 3 + (-(c + 1) * t ^ 2 + c * t + 0) := by
          ext t; simp only [πc]; ring
        rw [hπ_eq]; exact iteratedDeriv_three_monic_cubic _ _ _ η
      have hψ3 : iteratedDeriv 3 ψ η =
          iteratedDeriv 3 (deriv e) η - κ * iteratedDeriv 3 πc η := by
        rw [iteratedDeriv_fun_sub he_cont.deriv'.contDiffAt
          (contDiff_const.mul hπ_cont).contDiffAt, iteratedDeriv_const_mul_field]
      rw [hdη, he4, hπ3] at hψ3
      have hκ : κ = dx ^ 4 * iteratedDeriv 4 u (uniformGridNode dx i + η * dx) / 6 := by linarith
      have hdes : deriv e s / dx =
          dx ^ 3 * iteratedDeriv 4 u (uniformGridNode dx i + η * dx) / 6 * πc s := by
        have h1 : deriv e s = κ * πc s := by simp only [κ, div_mul_cancel₀ _ hπs_ne]
        rw [h1, hκ]; have hdx_ne := hdx.ne'; field_simp
      have hπ_abs : |πc s| ≤ 1 / 4 := by
        have hs1s : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2.le)
        have hs1s_le : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
        have hsc_le : |s - c| ≤ 1 :=
          abs_le.mpr ⟨by linarith [hs.1, hc.2], by linarith [hs.2, hc.1]⟩
        rw [show πc s = -(s * (1 - s) * (s - c)) by simp only [πc]; ring, abs_neg, abs_mul,
          abs_of_nonneg hs1s]
        nlinarith [abs_nonneg (s - c)]
      rw [htarget_eq, hdes, abs_mul, abs_div, abs_mul, abs_of_nonneg (pow_nonneg hdx.le 3),
        abs_of_pos (a := (6 : ℝ)) (by norm_num)]
      calc
        dx ^ 3 * |iteratedDeriv 4 u (uniformGridNode dx i + η * dx)| / 6 * |πc s|
          ≤ dx ^ 3 * M₄ / 6 * (1 / 4) := by
            refine mul_le_mul ?_ hπ_abs (abs_nonneg _) (by positivity)
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hM₄_abs _) (pow_nonneg hdx.le 3)) (by norm_num)
        _ = M₄ / 24 * dx ^ 3 := by ring

private lemma quadraticHermite_left_error {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ ξ₀ ∈ Set.Ioo (0 : ℝ) 1,
      g σ - (g 0 + deriv g 0 * σ + (g 1 - g 0 - deriv g 0) * σ ^ 2) =
        iteratedDeriv 3 g ξ₀ / 6 * (σ ^ 2 * (σ - 1)) := by
  let q₀ : ℝ → ℝ := fun t ↦ g 0 + deriv g 0 * t + (g 1 - g 0 - deriv g 0) * t ^ 2
  let ω₀ : ℝ → ℝ := fun t ↦ t ^ 2 * (t - 1)
  have hω₀_ne : ω₀ σ ≠ 0 := mul_ne_zero (sq_pos_of_pos hσ0).ne' (sub_ne_zero.mpr hσ1.ne)
  let γ₀ : ℝ := (g σ - q₀ σ) / ω₀ σ
  have hq₀_cont : ContDiff ℝ 3 q₀ := by fun_prop
  have hω₀_cont : ContDiff ℝ 3 ω₀ := by fun_prop
  let φ₀ : ℝ → ℝ := fun t ↦ g t - q₀ t - γ₀ * ω₀ t
  have hφ₀_cont : ContDiff ℝ 3 φ₀ := (hg.sub hq₀_cont).sub (contDiff_const.mul hω₀_cont)
  have hφ₀_0 : φ₀ 0 = 0 := by simp only [φ₀, q₀, ω₀]; ring
  have hφ₀_σ : φ₀ σ = 0 := by simp only [φ₀, γ₀, div_mul_cancel₀ _ hω₀_ne, sub_self]
  have hφ₀_1 : φ₀ 1 = 0 := by simp only [φ₀, q₀, ω₀]; ring
  have hg_diff0 : HasDerivAt g (deriv g 0) 0 :=
    ((hg.differentiable (by norm_num)) 0).hasDerivAt
  have hq₀_deriv0 : HasDerivAt q₀ (deriv g 0) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (g 0)).fun_add
      ((hasDerivAt_id' 0).const_mul (deriv g 0))).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (g 1 - g 0 - deriv g 0)) using 1
    norm_num
  have hω₀_deriv0 : HasDerivAt ω₀ 0 0 := by
    convert (hasDerivAt_pow 2 (0 : ℝ)).fun_mul ((hasDerivAt_id' 0).sub_const 1) using 1
    norm_num
  have hφ₀'_0 : deriv φ₀ 0 = 0 :=
    (((hg_diff0.fun_sub hq₀_deriv0).fun_sub (hω₀_deriv0.const_mul γ₀)).deriv).trans (by ring)
  obtain ⟨α₁, hα₁, hdα₁⟩ := exists_deriv_eq_zero hσ0 hφ₀_cont.continuous.continuousOn
    (hφ₀_0.trans hφ₀_σ.symm)
  obtain ⟨α₂, hα₂, hdα₂⟩ := exists_deriv_eq_zero hσ1 hφ₀_cont.continuous.continuousOn
    (hφ₀_σ.trans hφ₀_1.symm)
  obtain ⟨ξ₀, hξ₀, hdξ₀⟩ := exists_iteratedDeriv_two_eq_zero_of_three_roots'
    hα₁.1 (hα₁.2.trans hα₂.1) hφ₀_cont.deriv' hφ₀'_0 hdα₁ hdα₂
  have hφ₀_3 : iteratedDeriv 3 φ₀ ξ₀ = 0 := by rw [iteratedDeriv_succ']; exact hdξ₀
  have hq₀_3 : iteratedDeriv 3 q₀ ξ₀ = 0 := by
    have hq_eq : q₀ = fun t ↦ (g 1 - g 0 - deriv g 0) * t ^ 2 + deriv g 0 * t + g 0 := by
      ext t; simp only [q₀]; ring
    rw [hq_eq]; exact iteratedDeriv_three_quadratic _ _ _ ξ₀
  have hω₀_3 : iteratedDeriv 3 ω₀ ξ₀ = 6 := by
    have hω_eq : ω₀ = fun t ↦ t ^ 3 + ((-1 : ℝ) * t ^ 2 + 0 * t + 0) := by
      ext t; simp only [ω₀]; ring
    rw [hω_eq]; exact iteratedDeriv_three_monic_cubic _ _ _ ξ₀
  have h3 := iteratedDeriv_sub_sub_mul' hg hq₀_cont hω₀_cont γ₀ ξ₀
  rw [show (fun t ↦ g t - q₀ t - γ₀ * ω₀ t) = φ₀ from rfl, hφ₀_3, hq₀_3, hω₀_3] at h3
  have hγ₀ : γ₀ = iteratedDeriv 3 g ξ₀ / 6 := by linarith
  refine ⟨ξ₀, ⟨hξ₀.1, hξ₀.2.trans hα₂.2⟩, ?_⟩
  rw [← hγ₀]; simp only [γ₀, q₀, ω₀, div_mul_cancel₀ _ hω₀_ne]

private lemma quadraticHermite_right_error {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ ξ₁ ∈ Set.Ioo (0 : ℝ) 1,
      g σ - (g 1 - deriv g 1 * (1 - σ) + (g 0 - g 1 + deriv g 1) * (1 - σ) ^ 2) =
        iteratedDeriv 3 g ξ₁ / 6 * (σ * (σ - 1) ^ 2) := by
  let gr : ℝ → ℝ := fun t ↦ g (1 - t)
  have hgr_cont : ContDiff ℝ 3 gr := hg.comp (contDiff_const.sub contDiff_id)
  have hgr_deriv : ∀ t : ℝ, deriv gr t = -deriv g (1 - t) := by
    intro t
    have hg_diff := ((hg.differentiable (by norm_num)) (1 - t)).hasDerivAt
    have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)
    exact ((hasDerivAt_comp_fun hsub hg_diff).deriv).trans (by ring)
  have hgr_3 : ∀ t : ℝ, iteratedDeriv 3 gr t = -iteratedDeriv 3 g (1 - t) := by
    intro t
    have hfun : gr = fun τ ↦ g (1 + (-1 : ℝ) * τ) := by ext τ; simp only [gr]; ring_nf
    have hshift : ContDiff ℝ 3 (fun u ↦ g (1 + u)) := hg.comp (contDiff_const.add contDiff_id)
    rw [hfun, show (fun τ ↦ g (1 + (-1 : ℝ) * τ)) = fun τ ↦ (fun u ↦ g (1 + u)) ((-1 : ℝ) * τ)
      from rfl, iteratedDeriv_comp_const_mul hshift (-1), iteratedDeriv_comp_const_add]
    norm_num; ring_nf
  obtain ⟨ξ, hξ, hξ_eq⟩ := quadraticHermite_left_error hgr_cont
    (sub_pos.mpr hσ1) (by linarith : 1 - σ < 1)
  refine ⟨1 - ξ, ⟨by linarith [hξ.2], by linarith [hξ.1]⟩, ?_⟩
  rw [hgr_deriv 0, hgr_3 ξ] at hξ_eq
  simp only [gr, sub_zero, sub_self, sub_sub_cancel] at hξ_eq
  linarith

/-- Third-order $C^3$ value error bound for 1D uniform-grid cubic Hermite interpolation:
if `0 < dx`, `ContDiff ℝ 3 u`, and `∀ y, ‖iteratedDeriv 3 u y‖ ≤ M₃`, then for every `x : ℝ`,
`|u x - cubicHermiteInterp dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) x| ≤
(M₃ / 48) * dx ^ 3`. -/
theorem abs_sub_cubicHermiteInterp_le_of_contDiff_three {dx M₃ : ℝ} (hdx : 0 < dx) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 3 u) (hM₃ : ∀ y : ℝ, ‖iteratedDeriv 3 u y‖ ≤ M₃) (x : ℝ) :
    |u x - cubicHermiteInterp dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) x| ≤
      M₃ / 48 * dx ^ 3 := by
  have hM₃_abs : ∀ y : ℝ, |iteratedDeriv 3 u y| ≤ M₃ := fun y ↦ by
    simpa only [Real.norm_eq_abs] using hM₃ y
  have hM0 : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃_abs x)
  let i := gridCellIndex dx x
  let s := gridLocalCoord dx x
  let x₀ := uniformGridNode dx i
  have hs : 0 ≤ s ∧ s < 1 := gridLocalCoord_mem_Ico dx x
  have hx : x = x₀ + s * dx := uniformGridNode_add_localCoord hdx.ne' x
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · have hxeq : x = x₀ := by rw [hx, ← hs0]; ring
    rw [hxeq, cubicHermiteInterp_uniformGridNode hdx.ne', sampleUniformGrid_apply, sub_self,
      abs_zero]
    positivity
  · let g : ℝ → ℝ := fun t ↦ u (x₀ + t * dx)
    have hg_cont : ContDiff ℝ 3 g :=
      hu.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    have hg_deriv : ∀ t : ℝ, deriv g t = dx * deriv u (x₀ + t * dx) := by
      intro t
      have hu_diff : DifferentiableAt ℝ u (x₀ + t * dx) :=
        (hu.differentiable (by norm_num)) (x₀ + t * dx)
      have hlin : HasDerivAt (fun τ ↦ x₀ + τ * dx) dx t := by
        simpa using ((hasDerivAt_id' t).mul_const dx).const_add x₀
      exact ((hasDerivAt_comp_fun hlin hu_diff.hasDerivAt).deriv).trans (mul_comm _ _)
    obtain ⟨ξ₀, _, hξ₀⟩ := quadraticHermite_left_error hg_cont hs_pos hs.2
    obtain ⟨ξ₁, _, hξ₁⟩ := quadraticHermite_right_error hg_cont hs_pos hs.2
    have hblend : hermiteH00 s * g 0 + hermiteH10 s * deriv g 0 +
        hermiteH01 s * g 1 + hermiteH11 s * deriv g 1 =
        (1 - s) * (g 0 + deriv g 0 * s + (g 1 - g 0 - deriv g 0) * s ^ 2) +
          s * (g 1 - deriv g 1 * (1 - s) + (g 0 - g 1 + deriv g 1) * (1 - s) ^ 2) := by
      simp only [hermiteH00_apply, hermiteH10_apply, hermiteH01_apply, hermiteH11_apply]; ring
    have hgs : g s = u x := by change u (x₀ + s * dx) = u x; rw [← hx]
    have hps : hermiteH00 s * g 0 + hermiteH10 s * deriv g 0 +
        hermiteH01 s * g 1 + hermiteH11 s * deriv g 1 =
        cubicHermiteInterp dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) x := by
      rw [cubicHermiteInterp_apply, hg_deriv 0, hg_deriv 1]
      simp only [sampleUniformGrid_apply]
      have hx1 : x₀ + 1 * dx = uniformGridNode dx (i + 1) := by
        simp only [x₀, uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
      have hx0 : x₀ + 0 * dx = x₀ := by ring
      simp only [g, hx1, hx0, x₀, i, s]
    have herr : u x -
        cubicHermiteInterp dx (sampleUniformGrid dx u) (sampleUniformGrid dx (deriv u)) x =
        s ^ 2 * (1 - s) ^ 2 / 6 * (iteratedDeriv 3 g ξ₁ - iteratedDeriv 3 g ξ₀) := by
      rw [← hgs, ← hps, hblend]
      have hsplit : g s - ((1 - s) * (g 0 + deriv g 0 * s + (g 1 - g 0 - deriv g 0) * s ^ 2) +
          s * (g 1 - deriv g 1 * (1 - s) + (g 0 - g 1 + deriv g 1) * (1 - s) ^ 2)) =
          (1 - s) * (g s - (g 0 + deriv g 0 * s + (g 1 - g 0 - deriv g 0) * s ^ 2)) +
          s * (g s - (g 1 - deriv g 1 * (1 - s) + (g 0 - g 1 + deriv g 1) * (1 - s) ^ 2)) := by
        ring
      rw [hsplit, hξ₀, hξ₁]; ring
    have hg3_bound : ∀ τ : ℝ, |iteratedDeriv 3 g τ| ≤ dx ^ 3 * M₃ := by
      intro τ
      rw [iteratedDeriv_comp_affine' hu x₀ dx τ, abs_mul, abs_of_nonneg (pow_nonneg hdx.le 3)]
      exact mul_le_mul_of_nonneg_left (hM₃_abs _) (pow_nonneg hdx.le 3)
    have hdiff_le : |iteratedDeriv 3 g ξ₁ - iteratedDeriv 3 g ξ₀| ≤ 2 * (dx ^ 3 * M₃) := by
      calc
        |iteratedDeriv 3 g ξ₁ - iteratedDeriv 3 g ξ₀|
          ≤ |iteratedDeriv 3 g ξ₁| + |iteratedDeriv 3 g ξ₀| := abs_sub _ _
        _ ≤ dx ^ 3 * M₃ + dx ^ 3 * M₃ := add_le_add (hg3_bound ξ₁) (hg3_bound ξ₀)
        _ = 2 * (dx ^ 3 * M₃) := by ring
    have hs_sq_le : s ^ 2 * (1 - s) ^ 2 ≤ 1 / 16 := by
      have h1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have h2 : 0 ≤ s * (1 - s) := mul_nonneg hs.1 (sub_nonneg.mpr hs.2.le)
      rw [show s ^ 2 * (1 - s) ^ 2 = (s * (1 - s)) ^ 2 by ring]; nlinarith
    have hs_sq_nn : 0 ≤ s ^ 2 * (1 - s) ^ 2 / 6 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    rw [herr, abs_mul, abs_of_nonneg hs_sq_nn]
    calc
      s ^ 2 * (1 - s) ^ 2 / 6 * |iteratedDeriv 3 g ξ₁ - iteratedDeriv 3 g ξ₀|
        ≤ (1 / 16) / 6 * (2 * (dx ^ 3 * M₃)) := by
          refine mul_le_mul ?_ hdiff_le (abs_nonneg _) (by positivity)
          exact div_le_div_of_nonneg_right hs_sq_le (by norm_num)
      _ = M₃ / 48 * dx ^ 3 := by ring

/-- Second-order $C^3$ first-derivative error bound for 1D uniform-grid cubic Hermite
interpolation: if `0 < dx`, `ContDiff ℝ 3 u`, and `∀ y, ‖iteratedDeriv 3 u y‖ ≤ M₃`, then for
every `x : ℝ`, the first-derivative error $|u'(x) - (H_{\Delta x}[u, u'])'(x)|$ is bounded by
`(M₃ / 4) * dx ^ 2`. -/
theorem abs_deriv_sub_deriv_cubicHermiteInterp_le_of_contDiff_three {dx M₃ : ℝ} (hdx : 0 < dx)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 3 u) (hM₃ : ∀ y : ℝ, ‖iteratedDeriv 3 u y‖ ≤ M₃) (x : ℝ) :
    |deriv u x - deriv (cubicHermiteInterp dx (sampleUniformGrid dx u)
      (sampleUniformGrid dx (deriv u))) x| ≤ M₃ / 4 * dx ^ 2 := by
  have hM₃_abs : ∀ y : ℝ, |iteratedDeriv 3 u y| ≤ M₃ := fun y ↦ by
    simpa only [Real.norm_eq_abs] using hM₃ y
  have hM0 : 0 ≤ M₃ := (abs_nonneg _).trans (hM₃_abs x)
  let V := sampleUniformGrid dx u
  let D := sampleUniformGrid dx (deriv u)
  let i := gridCellIndex dx x
  let s := gridLocalCoord dx x
  have hs : 0 ≤ s ∧ s < 1 := gridLocalCoord_mem_Ico dx x
  have hx : x = uniformGridNode dx i + s * dx := uniformGridNode_add_localCoord hdx.ne' x
  have hx_mem := mem_Icc_uniformGridNode_gridCellIndex hdx x
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · have hxeq : x = uniformGridNode dx i := by rw [hx, ← hs0]; ring
    rw [hxeq, deriv_cubicHermiteInterp_uniformGridNode hdx, sampleUniformGrid_apply, sub_self,
      abs_zero]
    positivity
  · let g : ℝ → ℝ := fun t ↦ u (uniformGridNode dx i + t * dx)
    let e := cellRescaledError dx u i
    have hg_cont : ContDiff ℝ 3 g :=
      hu.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
    have he_cont : ContDiff ℝ 3 e := contDiff_cellRescaledError dx hu i
    have hx1 : uniformGridNode dx i + 1 * dx = uniformGridNode dx (i + 1) := by
      simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring
    have hg_deriv : ∀ t : ℝ, deriv g t = dx * deriv u (uniformGridNode dx i + t * dx) := by
      intro t
      have hu_diff : DifferentiableAt ℝ u (uniformGridNode dx i + t * dx) :=
        (hu.differentiable (by norm_num)) (uniformGridNode dx i + t * dx)
      have hlin : HasDerivAt (fun τ ↦ uniformGridNode dx i + τ * dx) dx t := by
        simpa using ((hasDerivAt_id' t).mul_const dx).const_add (uniformGridNode dx i)
      exact ((hasDerivAt_comp_fun hlin hu_diff.hasDerivAt).deriv).trans (mul_comm _ _)
    have hg3_bound : ∀ τ : ℝ, |iteratedDeriv 3 g τ| ≤ dx ^ 3 * M₃ := by
      intro τ
      rw [iteratedDeriv_comp_affine' hu (uniformGridNode dx i) dx τ, abs_mul,
        abs_of_nonneg (pow_nonneg hdx.le 3)]
      exact mul_le_mul_of_nonneg_left (hM₃_abs _) (pow_nonneg hdx.le 3)
    obtain ⟨ζ₀, _, hζ₀⟩ := quadraticHermite_left_error hg_cont
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨ζ₁, _, hζ₁⟩ := quadraticHermite_right_error hg_cont
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have ha3_eq : 6 * (2 * V i + dx * D i - 2 * V (i + 1) + dx * D (i + 1)) =
        (iteratedDeriv 3 g ζ₀ + iteratedDeriv 3 g ζ₁) / 2 := by
      have hg0 : g 0 = V i := by simp only [g, V, zero_mul, add_zero, sampleUniformGrid_apply]
      have hg1 : g 1 = V (i + 1) := by simp only [g, V, hx1, sampleUniformGrid_apply]
      have hdg0 : deriv g 0 = dx * D i := by
        rw [hg_deriv 0, zero_mul, add_zero]; simp only [D, sampleUniformGrid_apply]
      have hdg1 : deriv g 1 = dx * D (i + 1) := by
        rw [hg_deriv 1, hx1]; simp only [D, sampleUniformGrid_apply]
      rw [hg0, hg1, hdg0] at hζ₀
      rw [hg0, hg1, hdg1] at hζ₁
      linarith
    let ω₂ : ℝ → ℝ := fun t ↦ t * (t - 1)
    have hω₂_ne : ω₂ s ≠ 0 := mul_ne_zero hs_pos.ne' (sub_ne_zero.mpr hs.2.ne)
    let μ : ℝ := deriv e s / ω₂ s
    have hω₂_cont : ContDiff ℝ 2 ω₂ := by fun_prop
    let χ : ℝ → ℝ := fun t ↦ deriv e t - μ * ω₂ t
    have hχ_cont : ContDiff ℝ 2 χ := he_cont.deriv'.sub (contDiff_const.mul hω₂_cont)
    obtain ⟨η, _, hdη⟩ := exists_iteratedDeriv_two_eq_zero_of_three_roots' hs_pos hs.2 hχ_cont
      (by simp only [χ, ω₂, e, deriv_cellRescaledError_zero hdx.ne' hu (by norm_num)]; ring)
      (by simp only [χ, μ, div_mul_cancel₀ _ hω₂_ne, sub_self])
      (by simp only [χ, ω₂, e, deriv_cellRescaledError_one hdx.ne' hu (by norm_num)]; ring)
    have hp3 : iteratedDeriv 3
        (fun t ↦ cubicHermiteCellPoly dx V D i (uniformGridNode dx i + t * dx)) η =
        (iteratedDeriv 3 g ζ₀ + iteratedDeriv 3 g ζ₁) / 2 := by
      have hp_eq : (fun t ↦ cubicHermiteCellPoly dx V D i (uniformGridNode dx i + t * dx)) =
          fun t ↦
            (2 * V i + dx * D i - 2 * V (i + 1) + dx * D (i + 1)) *
              (t ^ 3 + ((0 : ℝ) * t ^ 2 + 0 * t + 0)) +
            ((-3 * V i - 2 * (dx * D i) + 3 * V (i + 1) - dx * D (i + 1)) * t ^ 2 +
              (dx * D i) * t + V i) := by
        rw [cubicHermiteCellPoly_comp_affine_eq hdx.ne']; ext t; ring
      rw [hp_eq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
        iteratedDeriv_const_mul_field, iteratedDeriv_three_monic_cubic,
        iteratedDeriv_three_quadratic]
      linarith [ha3_eq]
    have hω₂_2 : iteratedDeriv 2 ω₂ η = 2 := by
      have hω_eq : ω₂ = fun t ↦ t ^ 2 + ((-1 : ℝ) * t + 0) := by ext t; simp only [ω₂]; ring
      rw [hω_eq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_pow,
        iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_id, iteratedDeriv_const]
      norm_num [Nat.descFactorial]
    have hχ2 : iteratedDeriv 2 χ η =
        (dx ^ 3 * iteratedDeriv 3 u (uniformGridNode dx i + η * dx) - iteratedDeriv 3
          (fun t ↦ cubicHermiteCellPoly dx V D i (uniformGridNode dx i + t * dx)) η) -
        μ * iteratedDeriv 2 ω₂ η := by
      rw [iteratedDeriv_fun_sub he_cont.deriv'.contDiffAt
        (contDiff_const.mul hω₂_cont).contDiffAt, iteratedDeriv_const_mul_field,
        ← iteratedDeriv_succ']
      change iteratedDeriv 3 (cellRescaledError dx u i) η - _ = _
      rw [iteratedDeriv_cellRescaledError hdx.ne' hu i η]
    have hg3_η : dx ^ 3 * iteratedDeriv 3 u (uniformGridNode dx i + η * dx) =
        iteratedDeriv 3 g η := (iteratedDeriv_comp_affine' hu (uniformGridNode dx i) dx η).symm
    rw [hdη, hg3_η, hp3, hω₂_2] at hχ2
    have hμ_abs : |μ| ≤ dx ^ 3 * M₃ := by
      have hμ_eq : μ = (iteratedDeriv 3 g η -
          (iteratedDeriv 3 g ζ₀ + iteratedDeriv 3 g ζ₁) / 2) / 2 := by linarith
      rw [hμ_eq, abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two]
      have hnum : |iteratedDeriv 3 g η -
          (iteratedDeriv 3 g ζ₀ + iteratedDeriv 3 g ζ₁) / 2| ≤ 2 * (dx ^ 3 * M₃) := by
        calc
          |iteratedDeriv 3 g η - (iteratedDeriv 3 g ζ₀ + iteratedDeriv 3 g ζ₁) / 2|
            ≤ |iteratedDeriv 3 g η| + |(iteratedDeriv 3 g ζ₀ + iteratedDeriv 3 g ζ₁) / 2| :=
              abs_sub _ _
          _ ≤ |iteratedDeriv 3 g η| +
              (|iteratedDeriv 3 g ζ₀| + |iteratedDeriv 3 g ζ₁|) / 2 := by
              rw [abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two]
              gcongr; exact abs_add_le _ _
          _ ≤ dx ^ 3 * M₃ + (dx ^ 3 * M₃ + dx ^ 3 * M₃) / 2 := by
              gcongr
              · exact hg3_bound η
              · exact hg3_bound ζ₀
              · exact hg3_bound ζ₁
          _ = 2 * (dx ^ 3 * M₃) := by ring
      linarith
    have htarget_eq : deriv u x - deriv (cubicHermiteInterp dx V D) x = μ * ω₂ s / dx := by
      rw [deriv_cubicHermiteInterp_of_mem_Icc hdx V D i hx_mem]
      have hds := deriv_cellRescaledError hdx.ne' hu (by norm_num) i s
      rw [← hx] at hds
      have h1 : deriv e s = μ * ω₂ s := by simp only [μ, div_mul_cancel₀ _ hω₂_ne]
      change deriv (cellRescaledError dx u i) s = _ at h1
      rw [hds] at h1
      have h2 : dx * (deriv u x - deriv (cubicHermiteCellPoly dx V D i) x) / dx =
          μ * ω₂ s / dx := congrArg (· / dx) h1
      rwa [mul_div_cancel_left₀ _ hdx.ne'] at h2
    have hω₂_abs : |ω₂ s| ≤ 1 / 4 := by
      rw [show ω₂ s = -(s * (1 - s)) by simp only [ω₂]; ring, abs_neg,
        abs_of_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2.le))]
      nlinarith [sq_nonneg (s - 1 / 2)]
    rw [htarget_eq, abs_div, abs_mul, abs_of_pos hdx]
    calc
      |μ| * |ω₂ s| / dx
        ≤ (dx ^ 3 * M₃) * (1 / 4) / dx := by
          refine div_le_div_of_nonneg_right ?_ hdx.le
          exact mul_le_mul hμ_abs hω₂_abs (abs_nonneg _) (by positivity)
      _ = M₃ / 4 * dx ^ 2 := by have hdx_ne := hdx.ne'; field_simp

/-- Quartic sharpness witness polynomial $u_{\Delta x}(x) = x^2 (x - \Delta x)^2$, which vanishes
to second order at the endpoints of $[0, \Delta x]$ and attains the $1 / 384$ cubic Hermite error
constant at the midpoint $\Delta x / 2$. -/
def quarticHermiteWitness (dx x : ℝ) : ℝ := x ^ 2 * (x - dx) ^ 2

lemma quarticHermiteWitness_def (dx : ℝ) :
    quarticHermiteWitness dx = fun x ↦ x ^ 2 * (x - dx) ^ 2 := rfl

@[simp, grind =] lemma quarticHermiteWitness_apply (dx x : ℝ) :
    quarticHermiteWitness dx x = x ^ 2 * (x - dx) ^ 2 := rfl

/-- `quarticHermiteWitness dx` is smooth of order `4` (and in fact $C^\infty$). -/
theorem contDiff_quarticHermiteWitness (dx : ℝ) :
    ContDiff ℝ 4 (quarticHermiteWitness dx) := by
  rw [quarticHermiteWitness_def]; fun_prop

/-- The fourth derivative of `quarticHermiteWitness dx` equals `24` identically on `ℝ`. -/
theorem iteratedDeriv_four_quarticHermiteWitness (dx y : ℝ) :
    iteratedDeriv 4 (quarticHermiteWitness dx) y = 24 := by
  have h : quarticHermiteWitness dx =
      fun t ↦ t ^ 4 + ((-2 * dx) * t ^ 3 + dx ^ 2 * t ^ 2 + 0 * t + 0) := by
    ext t; simp only [quarticHermiteWitness_apply]; ring
  rw [h, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_pow,
    iteratedDeriv_four_cubic']
  norm_num [Nat.descFactorial]

/-- At the midpoint `dx / 2` (`0 < dx`), the 1D cubic Hermite interpolant of
`quarticHermiteWitness dx` vanishes because all four endpoint values and slopes on `[0, dx]` are
zero. -/
theorem cubicHermiteInterp_quarticHermiteWitness_midpoint {dx : ℝ} (hdx : 0 < dx) :
    cubicHermiteInterp dx (sampleUniformGrid dx (quarticHermiteWitness dx))
      (sampleUniformGrid dx (deriv (quarticHermiteWitness dx))) (dx / 2) = 0 := by
  have hcell : gridCellIndex dx (dx / 2) = 0 := by
    rw [gridCellIndex_apply, div_div_cancel_left₀ hdx.ne', Int.floor_eq_iff]; norm_num
  have hderiv : ∀ x : ℝ, deriv (quarticHermiteWitness dx) x =
      2 * x * (x - dx) ^ 2 + x ^ 2 * (2 * (x - dx)) := by
    intro x
    rw [quarticHermiteWitness_def]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - dx) ^ 2) (2 * (x - dx)) x := by
      convert hasDerivAt_comp_fun ((hasDerivAt_id' x).sub_const dx)
        (hasDerivAt_pow 2 (x - dx)) using 1
      norm_num
    exact (h1.fun_mul h2).deriv
  rw [cubicHermiteInterp_apply, hcell]
  simp only [sampleUniformGrid_apply, uniformGridNode_apply, Int.cast_zero, zero_mul, zero_add,
    Int.cast_one, one_mul, quarticHermiteWitness_apply, hderiv]
  ring

/-- Sharpness of `1 / 384` in `abs_sub_cubicHermiteInterp_le`: for `0 < dx` and
`u = quarticHermiteWitness dx` (which has `‖iteratedDeriv 4 u y‖ = 24` everywhere), the midpoint
error at `dx / 2` equals `(24 / 384) * dx ^ 4 = (1 / 16) * dx ^ 4` exactly. -/
theorem abs_sub_cubicHermiteInterp_quarticHermiteWitness_midpoint {dx : ℝ} (hdx : 0 < dx) :
    |quarticHermiteWitness dx (dx / 2) -
      cubicHermiteInterp dx (sampleUniformGrid dx (quarticHermiteWitness dx))
        (sampleUniformGrid dx (deriv (quarticHermiteWitness dx))) (dx / 2)| =
      (24 : ℝ) / 384 * dx ^ 4 := by
  rw [cubicHermiteInterp_quarticHermiteWitness_midpoint hdx, sub_zero,
    quarticHermiteWitness_apply]
  have hval : (dx / 2) ^ 2 * (dx / 2 - dx) ^ 2 = (24 : ℝ) / 384 * dx ^ 4 := by ring
  rw [hval, abs_of_pos (by positivity)]

end RolleErrorBoundsAndSharpness

end NumericalAnalysis
