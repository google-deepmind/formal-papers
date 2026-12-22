module

public import PaperLib.NumericalAnalysis.SemiLagrangian.Interpolation

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Two-Dimensional Rectangular Bilinear Interpolation and Semi-Lagrangian Diagonal Decoupling

This module develops rectangular cell $\mathcal{Q}_1$ bilinear Lagrange weights and interpolators,
uniform two-dimensional Cartesian grid bilinear interpolation on `ℤ × ℤ → ℝ`, exact tensor-product
factorization into one-dimensional linear interpolations, $\mathcal{Q}_1$ bilinear polynomial
reproduction, monotonicity, discrete minimum/maximum principles, $\ell^\infty$ nonexpansivity,
$O(\Delta x^2 + \Delta y^2)$ quadratic interpolation error bounds with sharp constant $1 / 8$,
exact corner-weight-$1$ and strict-$< 1$ characterizations on $[x_0, x_1] \times [y_0, y_1]$, and
algebraic/variational decoupling of semi-Lagrangian self-weight fixed-point equations
$q = \inf_{a \in S} (\gamma(a) q + R(a))$, including exact filtering of degenerate stagnation
controls where $\gamma(a) = 1$ and $R(a) > 0$.

## Main declarations

- **Rectangular cell bilinear weights & interpolators**: `bilinearWeight00`, `bilinearWeight10`,
  `bilinearWeight01`, `bilinearWeight11`, `linearCellInterp`, `bilinearCellInterp`,
  `bilinearWeight00_eq_div`, `bilinearWeight10_eq_div`, `bilinearWeight01_eq_div`,
  `bilinearWeight11_eq_div`, `bilinearWeights_sum_eq_one`, `bilinearCellInterp_const`,
  `bilinearCellInterp_linearComb`, `bilinearCellInterp_sub`, `bilinearWeight00_nonneg`,
  `bilinearWeight10_nonneg`, `bilinearWeight01_nonneg`, `bilinearWeight11_nonneg`,
  `bilinearWeight00_mem_Icc`, `bilinearWeight10_mem_Icc`, `bilinearWeight01_mem_Icc`,
  `bilinearWeight11_mem_Icc`, `bilinearCellInterp_corners`,
  `bilinearCellInterp_eq_linearCellInterp_y_x`, `bilinearCellInterp_eq_linearCellInterp_x_y`,
  `bilinearCellInterp_bilinearPoly`, `bilinearCellInterp_mono`, `bilinearCellInterp_mem_Icc`,
  `min_le_bilinearCellInterp`, `bilinearCellInterp_le_max`, `abs_bilinearCellInterp_sub_le`,
  `abs_bilinearCellInterp_sub_le_max`.
- **Corner-weight-$1$ and strict-$< 1$ characterizations**: `bilinearWeight00_eq_one_iff`,
  `bilinearWeight00_lt_one_iff`, `bilinearWeight10_eq_one_iff`, `bilinearWeight10_lt_one_iff`,
  `bilinearWeight01_eq_one_iff`, `bilinearWeight01_lt_one_iff`, `bilinearWeight11_eq_one_iff`,
  `bilinearWeight11_lt_one_iff`.
- **Uniform 2D Cartesian grid bilinear interpolation & quadratic error bounds**:
  `sampleUniformGrid2D`, `bilinearGridInterp`, `bilinearGridInterp_eq_linearGridInterp_y_x`,
  `bilinearGridInterp_eq_linearGridInterp_x_y`, `bilinearGridInterp_eq_bilinearCellInterp`,
  `bilinearGridInterp_uniformGridNode`, `bilinearGridInterp_const`,
  `bilinearGridInterp_linearComb`, `bilinearGridInterp_shift`, `bilinearGridInterp_bilinearPoly`,
  `bilinearGridInterp_mono`, `bilinearGridInterp_mem_Icc`, `abs_bilinearGridInterp_sub_le`,
  `continuous_bilinearGridInterp`, `abs_sub_linearCellInterp_le`,
  `abs_sub_bilinearCellInterp_le_add`, `abs_sub_bilinearCellInterp_le`,
  `abs_sub_bilinearGridInterp_le_add`, `abs_sub_bilinearGridInterp_le`.
- **Semi-Lagrangian self-weight fixed-point decoupling & corner filtering**:
  `le_selfWeight_iff_le_div`, `selfWeight_le_iff_div_le`, `lt_selfWeight_iff_lt_div`,
  `selfWeight_lt_iff_div_lt`, `eq_selfWeight_iff_eq_div`,
  `bilinearCellInterp_add_eq_selfWeight10`, `le_bilinearCellInterp_add_iff_le_div10`,
  `eq_bilinearCellInterp_add_iff_eq_div10`, `isLeast_selfWeight_iff`,
  `bddBelow_selfWeight_of_le_lt_one`, `eq_sInf_selfWeight_iff_of_le_lt_one`,
  `eq_sInf_selfWeight_iff_of_sSup_lt_one`, `eq_sInf_selfWeight_iff_of_isCompact_lt_one`,
  `one_sub_eq_zero_of_mem_eq_one`, `tendsto_div_one_sub_atTop`,
  `lt_selfWeight_of_eq_one_of_pos`, `ne_selfWeight_of_eq_one_of_pos`,
  `isLeast_selfWeight_iff_filter_lt_one`, `bddBelow_selfWeight_of_collar`,
  `eq_sInf_selfWeight_iff_of_collar`, `eq_sInf_selfWeight_iff_of_le_on_lt_one`,
  `eq_sInf_selfWeight_iff_of_forall_pos`, `eq_sInf_selfWeight_iff_of_isCompact`,
  plus concrete positive and sharpness/counterexample witnesses.

## References

* Mallory E. Gaspard, Alexander Vladimirsky, *Optimal Driving Under Traffic Signal Uncertainty*,
  arXiv:2201.04521 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace NumericalAnalysis

section RectangularBilinearCell

/-- Bottom-left bilinear Lagrange basis weight
`w₀₀(x, y) = (1 - (x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀))` on `[x₀, x₁] × [y₀, y₁]`. -/
def bilinearWeight00 (x₀ x₁ y₀ y₁ x y : ℝ) : ℝ :=
  (1 - (x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀))

lemma bilinearWeight00_def : bilinearWeight00 = fun x₀ x₁ y₀ y₁ x y ↦
    (1 - (x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) := by delta bilinearWeight00; rfl

@[simp, grind =] lemma bilinearWeight00_apply (x₀ x₁ y₀ y₁ x y : ℝ) :
    bilinearWeight00 x₀ x₁ y₀ y₁ x y =
      (1 - (x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) := by rw [bilinearWeight00]

/-- Bottom-right bilinear Lagrange basis weight
`w₁₀(x, y) = ((x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀))` on `[x₀, x₁] × [y₀, y₁]`. -/
def bilinearWeight10 (x₀ x₁ y₀ y₁ x y : ℝ) : ℝ :=
  ((x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀))

lemma bilinearWeight10_def : bilinearWeight10 = fun x₀ x₁ y₀ y₁ x y ↦
    ((x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) := by delta bilinearWeight10; rfl

@[simp, grind =] lemma bilinearWeight10_apply (x₀ x₁ y₀ y₁ x y : ℝ) :
    bilinearWeight10 x₀ x₁ y₀ y₁ x y =
      ((x - x₀) / (x₁ - x₀)) * (1 - (y - y₀) / (y₁ - y₀)) := by rw [bilinearWeight10]

/-- Top-left bilinear Lagrange basis weight
`w₀₁(x, y) = (1 - (x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀))` on `[x₀, x₁] × [y₀, y₁]`. -/
def bilinearWeight01 (x₀ x₁ y₀ y₁ x y : ℝ) : ℝ :=
  (1 - (x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀))

lemma bilinearWeight01_def : bilinearWeight01 = fun x₀ x₁ y₀ y₁ x y ↦
    (1 - (x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) := by delta bilinearWeight01; rfl

@[simp, grind =] lemma bilinearWeight01_apply (x₀ x₁ y₀ y₁ x y : ℝ) :
    bilinearWeight01 x₀ x₁ y₀ y₁ x y =
      (1 - (x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) := by rw [bilinearWeight01]

/-- Top-right bilinear Lagrange basis weight
`w₁₁(x, y) = ((x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀))` on `[x₀, x₁] × [y₀, y₁]`. -/
def bilinearWeight11 (x₀ x₁ y₀ y₁ x y : ℝ) : ℝ :=
  ((x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀))

lemma bilinearWeight11_def : bilinearWeight11 = fun x₀ x₁ y₀ y₁ x y ↦
    ((x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) := by delta bilinearWeight11; rfl

@[simp, grind =] lemma bilinearWeight11_apply (x₀ x₁ y₀ y₁ x y : ℝ) :
    bilinearWeight11 x₀ x₁ y₀ y₁ x y =
      ((x - x₀) / (x₁ - x₀)) * ((y - y₀) / (y₁ - y₀)) := by rw [bilinearWeight11]

/-- One-dimensional linear Lagrange interpolator on `[x₀, x₁]` with endpoint values `v₀, v₁`. -/
def linearCellInterp (x₀ x₁ v₀ v₁ x : ℝ) : ℝ :=
  (1 - (x - x₀) / (x₁ - x₀)) * v₀ + ((x - x₀) / (x₁ - x₀)) * v₁

lemma linearCellInterp_def : linearCellInterp = fun x₀ x₁ v₀ v₁ x ↦
    (1 - (x - x₀) / (x₁ - x₀)) * v₀ + ((x - x₀) / (x₁ - x₀)) * v₁ := by
  delta linearCellInterp; rfl

@[simp, grind =] lemma linearCellInterp_apply (x₀ x₁ v₀ v₁ x : ℝ) :
    linearCellInterp x₀ x₁ v₀ v₁ x =
      (1 - (x - x₀) / (x₁ - x₀)) * v₀ + ((x - x₀) / (x₁ - x₀)) * v₁ := by rw [linearCellInterp]

/-- Rectangular cell $\mathcal{Q}_1$ bilinear Lagrange interpolator on `[x₀, x₁] × [y₀, y₁]` with
corner values `v₀₀` at `(x₀, y₀)`, `v₁₀` at `(x₁, y₀)`, `v₀₁` at `(x₀, y₁)`, and `v₁₁` at
`(x₁, y₁)`. -/
def bilinearCellInterp (x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y : ℝ) : ℝ :=
  bilinearWeight00 x₀ x₁ y₀ y₁ x y * v₀₀ + bilinearWeight10 x₀ x₁ y₀ y₁ x y * v₁₀ +
    bilinearWeight01 x₀ x₁ y₀ y₁ x y * v₀₁ + bilinearWeight11 x₀ x₁ y₀ y₁ x y * v₁₁

lemma bilinearCellInterp_def : bilinearCellInterp = fun x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y ↦
    bilinearWeight00 x₀ x₁ y₀ y₁ x y * v₀₀ + bilinearWeight10 x₀ x₁ y₀ y₁ x y * v₁₀ +
      bilinearWeight01 x₀ x₁ y₀ y₁ x y * v₀₁ + bilinearWeight11 x₀ x₁ y₀ y₁ x y * v₁₁ := by
  delta bilinearCellInterp; rfl

@[simp, grind =] lemma bilinearCellInterp_apply (x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y =
      bilinearWeight00 x₀ x₁ y₀ y₁ x y * v₀₀ + bilinearWeight10 x₀ x₁ y₀ y₁ x y * v₁₀ +
        bilinearWeight01 x₀ x₁ y₀ y₁ x y * v₀₁ + bilinearWeight11 x₀ x₁ y₀ y₁ x y * v₁₁ := by
  rw [bilinearCellInterp]

private lemma one_sub_div_cell_eq {a b z : ℝ} (hab : a < b) :
    1 - (z - a) / (b - a) = (b - z) / (b - a) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  field_simp; ring

private lemma div_cell_mem_Icc {a b z : ℝ} (hab : a < b) (hz : z ∈ Set.Icc a b) :
    (z - a) / (b - a) ∈ Set.Icc 0 1 := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  exact ⟨div_nonneg (sub_nonneg.mpr hz.1) hpos.le,
    (div_le_one hpos).mpr (sub_le_sub_right hz.2 a)⟩

private lemma one_sub_div_cell_mem_Icc {a b z : ℝ} (hab : a < b) (hz : z ∈ Set.Icc a b) :
    1 - (z - a) / (b - a) ∈ Set.Icc 0 1 := by
  have h := div_cell_mem_Icc hab hz
  exact ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩

private lemma mul_mem_Icc_zero_one {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    u * v ∈ Set.Icc 0 1 :=
  ⟨mul_nonneg hu.1 hv.1, (mul_le_of_le_one_right hu.1 hv.2).trans hu.2⟩

/-- Quotient expression `(x₁ - x) * (y₁ - y) / ((x₁ - x₀) * (y₁ - y₀))` for `bilinearWeight00`
when `x₀ < x₁` and `y₀ < y₁`. -/
theorem bilinearWeight00_eq_div {x₀ x₁ y₀ y₁ : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (x y : ℝ) :
    bilinearWeight00 x₀ x₁ y₀ y₁ x y = (x₁ - x) * (y₁ - y) / ((x₁ - x₀) * (y₁ - y₀)) := by
  rw [bilinearWeight00_apply, one_sub_div_cell_eq hx01, one_sub_div_cell_eq hy01, div_mul_div_comm]

/-- Quotient expression `(x - x₀) * (y₁ - y) / ((x₁ - x₀) * (y₁ - y₀))` for `bilinearWeight10`
when `y₀ < y₁`. -/
theorem bilinearWeight10_eq_div {y₀ y₁ : ℝ} (hy01 : y₀ < y₁) (x₀ x₁ x y : ℝ) :
    bilinearWeight10 x₀ x₁ y₀ y₁ x y = (x - x₀) * (y₁ - y) / ((x₁ - x₀) * (y₁ - y₀)) := by
  rw [bilinearWeight10_apply, one_sub_div_cell_eq hy01, div_mul_div_comm]

/-- Quotient expression `(x₁ - x) * (y - y₀) / ((x₁ - x₀) * (y₁ - y₀))` for `bilinearWeight01`
when `x₀ < x₁`. -/
theorem bilinearWeight01_eq_div {x₀ x₁ : ℝ} (hx01 : x₀ < x₁) (y₀ y₁ x y : ℝ) :
    bilinearWeight01 x₀ x₁ y₀ y₁ x y = (x₁ - x) * (y - y₀) / ((x₁ - x₀) * (y₁ - y₀)) := by
  rw [bilinearWeight01_apply, one_sub_div_cell_eq hx01, div_mul_div_comm]

/-- Quotient expression `(x - x₀) * (y - y₀) / ((x₁ - x₀) * (y₁ - y₀))` for `bilinearWeight11`. -/
theorem bilinearWeight11_eq_div (x₀ x₁ y₀ y₁ x y : ℝ) :
    bilinearWeight11 x₀ x₁ y₀ y₁ x y = (x - x₀) * (y - y₀) / ((x₁ - x₀) * (y₁ - y₀)) := by
  rw [bilinearWeight11_apply, div_mul_div_comm]

/-- Partition of unity: the four rectangular bilinear basis weights sum identically to `1`. -/
theorem bilinearWeights_sum_eq_one (x₀ x₁ y₀ y₁ x y : ℝ) :
    bilinearWeight00 x₀ x₁ y₀ y₁ x y + bilinearWeight10 x₀ x₁ y₀ y₁ x y +
      bilinearWeight01 x₀ x₁ y₀ y₁ x y + bilinearWeight11 x₀ x₁ y₀ y₁ x y = 1 := by
  simp only [bilinearWeight00_apply, bilinearWeight10_apply, bilinearWeight01_apply,
    bilinearWeight11_apply]; ring

/-- Constant preservation of `bilinearCellInterp`: identical corner values `c` evaluate to `c`. -/
theorem bilinearCellInterp_const (x₀ x₁ y₀ y₁ c x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ c c c c x y = c := by
  rw [bilinearCellInterp_apply, ← add_mul, ← add_mul, ← add_mul, bilinearWeights_sum_eq_one,
    one_mul]

/-- Linearity of `bilinearCellInterp` with respect to linear combinations of corner data. -/
theorem bilinearCellInterp_linearComb (x₀ x₁ y₀ y₁ a b u₀₀ u₁₀ u₀₁ u₁₁ v₀₀ v₁₀ v₀₁ v₁₁ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ (a * u₀₀ + b * v₀₀) (a * u₁₀ + b * v₁₀)
      (a * u₀₁ + b * v₀₁) (a * u₁₁ + b * v₁₁) x y =
      a * bilinearCellInterp x₀ x₁ y₀ y₁ u₀₀ u₁₀ u₀₁ u₁₁ x y +
        b * bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y := by
  simp only [bilinearCellInterp_apply]; ring

/-- Compatibility of `bilinearCellInterp` with subtraction of corner data. -/
theorem bilinearCellInterp_sub (x₀ x₁ y₀ y₁ u₀₀ u₁₀ u₀₁ u₁₁ v₀₀ v₁₀ v₀₁ v₁₁ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ (u₀₀ - v₀₀) (u₁₀ - v₁₀) (u₀₁ - v₀₁) (u₁₁ - v₁₁) x y =
      bilinearCellInterp x₀ x₁ y₀ y₁ u₀₀ u₁₀ u₀₁ u₁₁ x y -
        bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y := by
  simp only [bilinearCellInterp_apply]; ring

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `bilinearWeight00` lies in `[0, 1]`. -/
theorem bilinearWeight00_mem_Icc {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight00 x₀ x₁ y₀ y₁ x y ∈ Set.Icc 0 1 := by
  rw [bilinearWeight00_apply]
  exact mul_mem_Icc_zero_one (one_sub_div_cell_mem_Icc hx01 hx) (one_sub_div_cell_mem_Icc hy01 hy)

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `bilinearWeight10` lies in `[0, 1]`. -/
theorem bilinearWeight10_mem_Icc {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight10 x₀ x₁ y₀ y₁ x y ∈ Set.Icc 0 1 := by
  rw [bilinearWeight10_apply]
  exact mul_mem_Icc_zero_one (div_cell_mem_Icc hx01 hx) (one_sub_div_cell_mem_Icc hy01 hy)

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `bilinearWeight01` lies in `[0, 1]`. -/
theorem bilinearWeight01_mem_Icc {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight01 x₀ x₁ y₀ y₁ x y ∈ Set.Icc 0 1 := by
  rw [bilinearWeight01_apply]
  exact mul_mem_Icc_zero_one (one_sub_div_cell_mem_Icc hx01 hx) (div_cell_mem_Icc hy01 hy)

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `bilinearWeight11` lies in `[0, 1]`. -/
theorem bilinearWeight11_mem_Icc {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight11 x₀ x₁ y₀ y₁ x y ∈ Set.Icc 0 1 := by
  rw [bilinearWeight11_apply]
  exact mul_mem_Icc_zero_one (div_cell_mem_Icc hx01 hx) (div_cell_mem_Icc hy01 hy)

/-- Nonnegativity of `bilinearWeight00` on `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearWeight00_nonneg {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    0 ≤ bilinearWeight00 x₀ x₁ y₀ y₁ x y := (bilinearWeight00_mem_Icc hx01 hy01 hx hy).1

/-- Nonnegativity of `bilinearWeight10` on `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearWeight10_nonneg {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    0 ≤ bilinearWeight10 x₀ x₁ y₀ y₁ x y := (bilinearWeight10_mem_Icc hx01 hy01 hx hy).1

/-- Nonnegativity of `bilinearWeight01` on `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearWeight01_nonneg {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    0 ≤ bilinearWeight01 x₀ x₁ y₀ y₁ x y := (bilinearWeight01_mem_Icc hx01 hy01 hx hy).1

/-- Nonnegativity of `bilinearWeight11` on `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearWeight11_nonneg {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    0 ≤ bilinearWeight11 x₀ x₁ y₀ y₁ x y := (bilinearWeight11_mem_Icc hx01 hy01 hx hy).1

/-- Exact evaluation of `bilinearCellInterp` at `(x₀, y₀)`. -/
theorem bilinearCellInterp_bottomLeft (x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₀ y₀ = v₀₀ := by
  simp [bilinearCellInterp_apply]

/-- Exact evaluation of `bilinearCellInterp` at `(x₁, y₀)` when `x₀ < x₁`. -/
theorem bilinearCellInterp_bottomRight {x₀ x₁ : ℝ} (hx01 : x₀ < x₁) (y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₁ y₀ = v₁₀ := by
  have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx01.ne'
  simp [bilinearCellInterp_apply, hne]

/-- Exact evaluation of `bilinearCellInterp` at `(x₀, y₁)` when `y₀ < y₁`. -/
theorem bilinearCellInterp_topLeft {y₀ y₁ : ℝ} (hy01 : y₀ < y₁) (x₀ x₁ v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₀ y₁ = v₀₁ := by
  have hne : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy01.ne'
  simp [bilinearCellInterp_apply, hne]

/-- Exact evaluation of `bilinearCellInterp` at `(x₁, y₁)` when `x₀ < x₁` and `y₀ < y₁`. -/
theorem bilinearCellInterp_topRight {x₀ x₁ y₀ y₁ : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₁ y₁ = v₁₁ := by
  have hnx : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx01.ne'
  have hny : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy01.ne'
  simp [bilinearCellInterp_apply, hnx, hny]

/-- Corner exactness of `bilinearCellInterp` across all four vertices of `[x₀, x₁] × [y₀, y₁]`
when `x₀ < x₁` and `y₀ < y₁`. -/
theorem bilinearCellInterp_corners {x₀ x₁ y₀ y₁ : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₀ y₀ = v₀₀ ∧
      bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₁ y₀ = v₁₀ ∧
      bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₀ y₁ = v₀₁ ∧
      bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x₁ y₁ = v₁₁ :=
  ⟨bilinearCellInterp_bottomLeft x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁,
    bilinearCellInterp_bottomRight hx01 y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁,
    bilinearCellInterp_topLeft hy01 x₀ x₁ v₀₀ v₁₀ v₀₁ v₁₁,
    bilinearCellInterp_topRight hx01 hy01 v₀₀ v₁₀ v₀₁ v₁₁⟩

/-- Tensor-product factorization of `bilinearCellInterp`: interpolating linearly along `x` at
`y₀` and `y₁`, then linearly along `y`. -/
theorem bilinearCellInterp_eq_linearCellInterp_y_x (x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y =
      linearCellInterp y₀ y₁
        (linearCellInterp x₀ x₁ v₀₀ v₁₀ x) (linearCellInterp x₀ x₁ v₀₁ v₁₁ x) y := by
  simp only [bilinearCellInterp_apply, bilinearWeight00_apply, bilinearWeight10_apply,
    bilinearWeight01_apply, bilinearWeight11_apply, linearCellInterp_apply]; ring

/-- Tensor-product factorization of `bilinearCellInterp`: interpolating linearly along `y` at
`x₀` and `x₁`, then linearly along `x`. -/
theorem bilinearCellInterp_eq_linearCellInterp_x_y (x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y =
      linearCellInterp x₀ x₁
        (linearCellInterp y₀ y₁ v₀₀ v₀₁ y) (linearCellInterp y₀ y₁ v₁₀ v₁₁ y) x := by
  simp only [bilinearCellInterp_apply, bilinearWeight00_apply, bilinearWeight10_apply,
    bilinearWeight01_apply, bilinearWeight11_apply, linearCellInterp_apply]; ring

/-- Exact reproduction of any $\mathcal{Q}_1$ bilinear polynomial
`P(x, y) = c₀ + c₁ * x + c₂ * y + c₃ * x * y` by `bilinearCellInterp` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearCellInterp_bilinearPoly {x₀ x₁ y₀ y₁ : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (c₀ c₁ c₂ c₃ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁
      (c₀ + c₁ * x₀ + c₂ * y₀ + c₃ * x₀ * y₀) (c₀ + c₁ * x₁ + c₂ * y₀ + c₃ * x₁ * y₀)
      (c₀ + c₁ * x₀ + c₂ * y₁ + c₃ * x₀ * y₁) (c₀ + c₁ * x₁ + c₂ * y₁ + c₃ * x₁ * y₁) x y =
      c₀ + c₁ * x + c₂ * y + c₃ * x * y := by
  have hnx : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx01.ne'
  have hny : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy01.ne'
  simp only [bilinearCellInterp_apply, bilinearWeight00_apply, bilinearWeight10_apply,
    bilinearWeight01_apply, bilinearWeight11_apply]; field_simp; ring

/-- Exact reproduction of the horizontal coordinate `x` by `bilinearCellInterp` when `x₀ < x₁`. -/
theorem bilinearCellInterp_coord_x {x₀ x₁ : ℝ} (hx01 : x₀ < x₁) (y₀ y₁ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ x₀ x₁ x₀ x₁ x y = x := by
  have hnx : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx01.ne'
  simp only [bilinearCellInterp_apply, bilinearWeight00_apply, bilinearWeight10_apply,
    bilinearWeight01_apply, bilinearWeight11_apply]; field_simp; ring

/-- Exact reproduction of the vertical coordinate `y` by `bilinearCellInterp` when `y₀ < y₁`. -/
theorem bilinearCellInterp_coord_y {y₀ y₁ : ℝ} (hy01 : y₀ < y₁) (x₀ x₁ x y : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ y₀ y₀ y₁ y₁ x y = y := by
  have hny : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy01.ne'
  simp only [bilinearCellInterp_apply, bilinearWeight00_apply, bilinearWeight10_apply,
    bilinearWeight01_apply, bilinearWeight11_apply]; field_simp; ring

/-- Monotonicity of `bilinearCellInterp` in the four corner values on `[x₀, x₁] × [y₀, y₁]`
(`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearCellInterp_mono {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) {u₀₀ u₁₀ u₀₁ u₁₁ v₀₀ v₁₀ v₀₁ v₁₁ : ℝ}
    (h00 : u₀₀ ≤ v₀₀) (h10 : u₁₀ ≤ v₁₀) (h01 : u₀₁ ≤ v₀₁) (h11 : u₁₁ ≤ v₁₁) :
    bilinearCellInterp x₀ x₁ y₀ y₁ u₀₀ u₁₀ u₀₁ u₁₁ x y ≤
      bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y := by
  rw [bilinearCellInterp_apply, bilinearCellInterp_apply]
  exact add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h00 (bilinearWeight00_nonneg hx01 hy01 hx hy))
      (mul_le_mul_of_nonneg_left h10 (bilinearWeight10_nonneg hx01 hy01 hx hy)))
    (mul_le_mul_of_nonneg_left h01 (bilinearWeight01_nonneg hx01 hy01 hx hy)))
    (mul_le_mul_of_nonneg_left h11 (bilinearWeight11_nonneg hx01 hy01 hx hy))

/-- Interval preservation `[m, M]` for `bilinearCellInterp` on `[x₀, x₁] × [y₀, y₁]`
(`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearCellInterp_mem_Icc {x₀ x₁ y₀ y₁ x y m M : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) {v₀₀ v₁₀ v₀₁ v₁₁ : ℝ}
    (h00 : v₀₀ ∈ Set.Icc m M) (h10 : v₁₀ ∈ Set.Icc m M)
    (h01 : v₀₁ ∈ Set.Icc m M) (h11 : v₁₁ ∈ Set.Icc m M) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y ∈ Set.Icc m M :=
  ⟨by simpa only [bilinearCellInterp_const] using
      bilinearCellInterp_mono hx01 hy01 hx hy h00.1 h10.1 h01.1 h11.1,
    by simpa only [bilinearCellInterp_const] using
      bilinearCellInterp_mono hx01 hy01 hx hy h00.2 h10.2 h01.2 h11.2⟩

/-- Discrete minimum principle for `bilinearCellInterp` on `[x₀, x₁] × [y₀, y₁]`
(`x₀ < x₁`, `y₀ < y₁`). -/
theorem min_le_bilinearCellInterp {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    min (min v₀₀ v₁₀) (min v₀₁ v₁₁) ≤ bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y := by
  set m := min (min v₀₀ v₁₀) (min v₀₁ v₁₁)
  have h00 : m ≤ v₀₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h10 : m ≤ v₁₀ := (min_le_left _ _).trans (min_le_right _ _)
  have h01 : m ≤ v₀₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h11 : m ≤ v₁₁ := (min_le_right _ _).trans (min_le_right _ _)
  simpa only [bilinearCellInterp_const] using
    bilinearCellInterp_mono hx01 hy01 hx hy h00 h10 h01 h11

/-- Discrete maximum principle for `bilinearCellInterp` on `[x₀, x₁] × [y₀, y₁]`
(`x₀ < x₁`, `y₀ < y₁`). -/
theorem bilinearCellInterp_le_max {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y ≤ max (max v₀₀ v₁₀) (max v₀₁ v₁₁) := by
  set M := max (max v₀₀ v₁₀) (max v₀₁ v₁₁)
  have h00 : v₀₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h10 : v₁₀ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h01 : v₀₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h11 : v₁₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  simpa only [bilinearCellInterp_const] using
    bilinearCellInterp_mono hx01 hy01 hx hy h00 h10 h01 h11

/-- $\ell^\infty$ nonexpansivity of `bilinearCellInterp` on `[x₀, x₁] × [y₀, y₁]`
(`x₀ < x₁`, `y₀ < y₁`). -/
theorem abs_bilinearCellInterp_sub_le {x₀ x₁ y₀ y₁ x y C : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) {u₀₀ u₁₀ u₀₁ u₁₁ v₀₀ v₁₀ v₀₁ v₁₁ : ℝ}
    (h00 : |u₀₀ - v₀₀| ≤ C) (h10 : |u₁₀ - v₁₀| ≤ C)
    (h01 : |u₀₁ - v₀₁| ≤ C) (h11 : |u₁₁ - v₁₁| ≤ C) :
    |bilinearCellInterp x₀ x₁ y₀ y₁ u₀₀ u₁₀ u₀₁ u₁₁ x y -
        bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y| ≤ C := by
  rw [← bilinearCellInterp_sub, abs_le]
  exact bilinearCellInterp_mem_Icc hx01 hy01 hx hy (abs_le.mp h00) (abs_le.mp h10)
    (abs_le.mp h01) (abs_le.mp h11)

/-- Sharp four-corner $\ell^\infty$ nonexpansivity bound for `bilinearCellInterp` on
`[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem abs_bilinearCellInterp_sub_le_max {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (u₀₀ u₁₀ u₀₁ u₁₁ v₀₀ v₁₀ v₀₁ v₁₁ : ℝ) :
    |bilinearCellInterp x₀ x₁ y₀ y₁ u₀₀ u₁₀ u₀₁ u₁₁ x y -
        bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ v₁₀ v₀₁ v₁₁ x y| ≤
      max (max |u₀₀ - v₀₀| |u₁₀ - v₁₀|) (max |u₀₁ - v₀₁| |u₁₁ - v₁₁|) :=
  abs_bilinearCellInterp_sub_le hx01 hy01 hx hy
    (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

private lemma mul_eq_one_iff_of_mem_Icc {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    u * v = 1 ↔ u = 1 ∧ v = 1 := by
  refine ⟨fun huv ↦ ?_, by rintro ⟨rfl, rfl⟩; ring⟩
  have hu1 : u = 1 := by
    by_contra hne
    linarith [lt_of_le_of_ne hu.2 hne, mul_le_of_le_one_right hu.1 hv.2]
  exact ⟨hu1, by rw [hu1, one_mul] at huv; exact huv⟩

private lemma mul_lt_one_iff_of_mem_Icc {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    u * v < 1 ↔ u < 1 ∨ v < 1 := by
  have hle : u * v ≤ 1 := (mul_mem_Icc_zero_one hu hv).2
  rw [lt_iff_le_and_ne, and_iff_right hle, Ne, mul_eq_one_iff_of_mem_Icc hu hv, not_and_or,
    lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right hu.2, and_iff_right hv.2]

private lemma div_cell_eq_one_iff {a b z : ℝ} (hab : a < b) : (z - a) / (b - a) = 1 ↔ z = b := by
  rw [div_eq_one_iff_eq (sub_ne_zero.mpr hab.ne')]; constructor <;> intro h <;> linarith

private lemma one_sub_div_cell_eq_one_iff {a b z : ℝ} (hab : a < b) :
    1 - (z - a) / (b - a) = 1 ↔ z = a := by
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hab.ne'), sub_eq_zero]

private lemma div_cell_lt_one_iff {a b z : ℝ} (hab : a < b) : (z - a) / (b - a) < 1 ↔ z < b := by
  rw [div_lt_one (sub_pos.mpr hab), sub_lt_sub_iff_right]

private lemma one_sub_div_cell_lt_one_iff {a b z : ℝ} (hab : a < b) :
    1 - (z - a) / (b - a) < 1 ↔ a < z := by
  rw [sub_lt_self_iff, div_pos_iff_of_pos_right (sub_pos.mpr hab), sub_pos]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₀₀(x, y) = 1 ↔ x = x₀ ∧ y = y₀`. -/
theorem bilinearWeight00_eq_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight00 x₀ x₁ y₀ y₁ x y = 1 ↔ x = x₀ ∧ y = y₀ := by
  rw [bilinearWeight00_apply,
    mul_eq_one_iff_of_mem_Icc (one_sub_div_cell_mem_Icc hx01 hx) (one_sub_div_cell_mem_Icc hy01 hy),
    one_sub_div_cell_eq_one_iff hx01, one_sub_div_cell_eq_one_iff hy01]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₀₀(x, y) < 1 ↔ x₀ < x ∨ y₀ < y`. -/
theorem bilinearWeight00_lt_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight00 x₀ x₁ y₀ y₁ x y < 1 ↔ x₀ < x ∨ y₀ < y := by
  rw [bilinearWeight00_apply,
    mul_lt_one_iff_of_mem_Icc (one_sub_div_cell_mem_Icc hx01 hx) (one_sub_div_cell_mem_Icc hy01 hy),
    one_sub_div_cell_lt_one_iff hx01, one_sub_div_cell_lt_one_iff hy01]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₁₀(x, y) = 1 ↔ x = x₁ ∧ y = y₀`. -/
theorem bilinearWeight10_eq_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight10 x₀ x₁ y₀ y₁ x y = 1 ↔ x = x₁ ∧ y = y₀ := by
  rw [bilinearWeight10_apply,
    mul_eq_one_iff_of_mem_Icc (div_cell_mem_Icc hx01 hx) (one_sub_div_cell_mem_Icc hy01 hy),
    div_cell_eq_one_iff hx01, one_sub_div_cell_eq_one_iff hy01]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₁₀(x, y) < 1 ↔ x < x₁ ∨ y₀ < y`. -/
theorem bilinearWeight10_lt_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight10 x₀ x₁ y₀ y₁ x y < 1 ↔ x < x₁ ∨ y₀ < y := by
  rw [bilinearWeight10_apply,
    mul_lt_one_iff_of_mem_Icc (div_cell_mem_Icc hx01 hx) (one_sub_div_cell_mem_Icc hy01 hy),
    div_cell_lt_one_iff hx01, one_sub_div_cell_lt_one_iff hy01]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₀₁(x, y) = 1 ↔ x = x₀ ∧ y = y₁`. -/
theorem bilinearWeight01_eq_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight01 x₀ x₁ y₀ y₁ x y = 1 ↔ x = x₀ ∧ y = y₁ := by
  rw [bilinearWeight01_apply,
    mul_eq_one_iff_of_mem_Icc (one_sub_div_cell_mem_Icc hx01 hx) (div_cell_mem_Icc hy01 hy),
    one_sub_div_cell_eq_one_iff hx01, div_cell_eq_one_iff hy01]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₀₁(x, y) < 1 ↔ x₀ < x ∨ y < y₁`. -/
theorem bilinearWeight01_lt_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight01 x₀ x₁ y₀ y₁ x y < 1 ↔ x₀ < x ∨ y < y₁ := by
  rw [bilinearWeight01_apply,
    mul_lt_one_iff_of_mem_Icc (one_sub_div_cell_mem_Icc hx01 hx) (div_cell_mem_Icc hy01 hy),
    one_sub_div_cell_lt_one_iff hx01, div_cell_lt_one_iff hy01]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₁₁(x, y) = 1 ↔ x = x₁ ∧ y = y₁`. -/
theorem bilinearWeight11_eq_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight11 x₀ x₁ y₀ y₁ x y = 1 ↔ x = x₁ ∧ y = y₁ := by
  rw [bilinearWeight11_apply,
    mul_eq_one_iff_of_mem_Icc (div_cell_mem_Icc hx01 hx) (div_cell_mem_Icc hy01 hy),
    div_cell_eq_one_iff hx01, div_cell_eq_one_iff hy01]

/-- On `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`), `w₁₁(x, y) < 1 ↔ x < x₁ ∨ y < y₁`. -/
theorem bilinearWeight11_lt_one_iff {x₀ x₁ y₀ y₁ x y : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) :
    bilinearWeight11 x₀ x₁ y₀ y₁ x y < 1 ↔ x < x₁ ∨ y < y₁ := by
  rw [bilinearWeight11_apply,
    mul_lt_one_iff_of_mem_Icc (div_cell_mem_Icc hx01 hx) (div_cell_mem_Icc hy01 hy),
    div_cell_lt_one_iff hx01, div_cell_lt_one_iff hy01]

end RectangularBilinearCell

section UniformCartesianGridBilinear

/-- Two-dimensional nodal sampling of `w : ℝ → ℝ → ℝ` on `(i * dx, j * dy)` (`(i, j) : ℤ × ℤ`). -/
def sampleUniformGrid2D (dx dy : ℝ) (w : ℝ → ℝ → ℝ) : ℤ × ℤ → ℝ :=
  fun p ↦ w (uniformGridNode dx p.1) (uniformGridNode dy p.2)

lemma sampleUniformGrid2D_def (dx dy : ℝ) (w : ℝ → ℝ → ℝ) :
    sampleUniformGrid2D dx dy w = fun p : ℤ × ℤ ↦
      w (uniformGridNode dx p.1) (uniformGridNode dy p.2) := by delta sampleUniformGrid2D; rfl

@[simp, grind =] lemma sampleUniformGrid2D_apply (dx dy : ℝ) (w : ℝ → ℝ → ℝ) (p : ℤ × ℤ) :
    sampleUniformGrid2D dx dy w p =
      w (uniformGridNode dx p.1) (uniformGridNode dy p.2) := by rw [sampleUniformGrid2D]

/-- Uniform two-dimensional Cartesian grid $\mathcal{Q}_1$ bilinear Lagrange interpolator on
spacings `dx` and `dy`, acting on grid arrays `V : ℤ × ℤ → ℝ`. -/
def bilinearGridInterp (dx dy : ℝ) (V : ℤ × ℤ → ℝ) (x y : ℝ) : ℝ :=
  let i := gridCellIndex dx x
  let j := gridCellIndex dy y
  let sx := gridLocalCoord dx x
  let sy := gridLocalCoord dy y
  (1 - sx) * (1 - sy) * V (i, j) + sx * (1 - sy) * V (i + 1, j) +
    (1 - sx) * sy * V (i, j + 1) + sx * sy * V (i + 1, j + 1)

lemma bilinearGridInterp_def (dx dy : ℝ) (V : ℤ × ℤ → ℝ) :
    bilinearGridInterp dx dy V = fun x y ↦
      (1 - gridLocalCoord dx x) * (1 - gridLocalCoord dy y) *
          V (gridCellIndex dx x, gridCellIndex dy y) +
        gridLocalCoord dx x * (1 - gridLocalCoord dy y) *
          V (gridCellIndex dx x + 1, gridCellIndex dy y) +
        (1 - gridLocalCoord dx x) * gridLocalCoord dy y *
          V (gridCellIndex dx x, gridCellIndex dy y + 1) +
        gridLocalCoord dx x * gridLocalCoord dy y *
          V (gridCellIndex dx x + 1, gridCellIndex dy y + 1) := by delta bilinearGridInterp; rfl

@[simp, grind =] lemma bilinearGridInterp_apply (dx dy : ℝ) (V : ℤ × ℤ → ℝ) (x y : ℝ) :
    bilinearGridInterp dx dy V x y =
      (1 - gridLocalCoord dx x) * (1 - gridLocalCoord dy y) *
          V (gridCellIndex dx x, gridCellIndex dy y) +
        gridLocalCoord dx x * (1 - gridLocalCoord dy y) *
          V (gridCellIndex dx x + 1, gridCellIndex dy y) +
        (1 - gridLocalCoord dx x) * gridLocalCoord dy y *
          V (gridCellIndex dx x, gridCellIndex dy y + 1) +
        gridLocalCoord dx x * gridLocalCoord dy y *
          V (gridCellIndex dx x + 1, gridCellIndex dy y + 1) := by rw [bilinearGridInterp]

/-- Tensor-product factorization of `bilinearGridInterp`: `linearGridInterp dx` along rows, then
`linearGridInterp dy`. -/
theorem bilinearGridInterp_eq_linearGridInterp_y_x (dx dy : ℝ) (V : ℤ × ℤ → ℝ) (x y : ℝ) :
    bilinearGridInterp dx dy V x y =
      linearGridInterp dy (fun j : ℤ ↦ linearGridInterp dx (fun i : ℤ ↦ V (i, j)) x) y := by
  simp only [bilinearGridInterp_apply, linearGridInterp_apply]; ring

/-- Tensor-product factorization of `bilinearGridInterp`: `linearGridInterp dy` along columns, then
`linearGridInterp dx`. -/
theorem bilinearGridInterp_eq_linearGridInterp_x_y (dx dy : ℝ) (V : ℤ × ℤ → ℝ) (x y : ℝ) :
    bilinearGridInterp dx dy V x y =
      linearGridInterp dx (fun i : ℤ ↦ linearGridInterp dy (fun j : ℤ ↦ V (i, j)) y) x := by
  simp only [bilinearGridInterp_apply, linearGridInterp_apply]; ring

/-- Agreement between `bilinearGridInterp dx dy V x y` and `bilinearCellInterp` on the active grid
cell `[x_i, x_{i+1}] × [y_j, y_{j+1}]` whenever `dx ≠ 0` and `dy ≠ 0`. -/
theorem bilinearGridInterp_eq_bilinearCellInterp {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (V : ℤ × ℤ → ℝ) (x y : ℝ) :
    let i := gridCellIndex dx x
    let j := gridCellIndex dy y
    bilinearGridInterp dx dy V x y =
      bilinearCellInterp
        (uniformGridNode dx i) (uniformGridNode dx (i + 1))
        (uniformGridNode dy j) (uniformGridNode dy (j + 1))
        (V (i, j)) (V (i + 1, j)) (V (i, j + 1)) (V (i + 1, j + 1)) x y := by
  have hcoord : ∀ {h : ℝ}, h ≠ 0 → ∀ z : ℝ,
      (z - uniformGridNode h (gridCellIndex h z)) /
        (uniformGridNode h (gridCellIndex h z + 1) - uniformGridNode h (gridCellIndex h z)) =
      gridLocalCoord h z := fun hh z ↦ by
    simp only [uniformGridNode_apply, gridLocalCoord_apply, Int.cast_add, Int.cast_one]
    field_simp; ring
  simp only [bilinearGridInterp_apply, bilinearCellInterp_apply, bilinearWeight00_apply,
    bilinearWeight10_apply, bilinearWeight01_apply, bilinearWeight11_apply,
    hcoord hdx x, hcoord hdy y]

/-- Nodality of `bilinearGridInterp` on `(x_i, y_j)` whenever `dx ≠ 0` and `dy ≠ 0`. -/
theorem bilinearGridInterp_uniformGridNode {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (V : ℤ × ℤ → ℝ) (i j : ℤ) :
    bilinearGridInterp dx dy V (uniformGridNode dx i) (uniformGridNode dy j) = V (i, j) := by
  rw [bilinearGridInterp_eq_linearGridInterp_y_x,
    isNodalGridInterpolator_linearGridInterp hdy _ j,
    isNodalGridInterpolator_linearGridInterp hdx _ i]

/-- Linearity of `bilinearGridInterp` with respect to `a • U + b • V`. -/
theorem bilinearGridInterp_linearComb (dx dy a b : ℝ) (U V : ℤ × ℤ → ℝ) (x y : ℝ) :
    bilinearGridInterp dx dy (a • U + b • V) x y =
      a * bilinearGridInterp dx dy U x y + b * bilinearGridInterp dx dy V x y := by
  simp only [bilinearGridInterp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Constant preservation of `bilinearGridInterp`. -/
theorem bilinearGridInterp_const (dx dy c x y : ℝ) :
    bilinearGridInterp dx dy (fun _ : ℤ × ℤ ↦ c) x y = c := by
  rw [bilinearGridInterp_apply]; ring

/-- Two-dimensional integer shift invariance of `bilinearGridInterp` (`dx ≠ 0`, `dy ≠ 0`). -/
theorem bilinearGridInterp_shift {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (V : ℤ × ℤ → ℝ) (k l : ℤ) (x y : ℝ) :
    bilinearGridInterp dx dy (fun p : ℤ × ℤ ↦ V (p.1 + k, p.2 + l)) x y =
      bilinearGridInterp dx dy V (x + (k : ℝ) * dx) (y + (l : ℝ) * dy) := by
  rw [bilinearGridInterp_eq_linearGridInterp_y_x, bilinearGridInterp_eq_linearGridInterp_y_x,
    ← isShiftInvariantGridInterpolator_linearGridInterp hdy _ l y]
  congr 1; ext j
  exact isShiftInvariantGridInterpolator_linearGridInterp hdx (fun i ↦ V (i, j + l)) k x

/-- Exact reproduction of any $\mathcal{Q}_1$ bilinear polynomial
`P(x, y) = c₀ + c₁ * x + c₂ * y + c₃ * x * y` by `bilinearGridInterp` (`dx ≠ 0`, `dy ≠ 0`). -/
theorem bilinearGridInterp_bilinearPoly {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (c₀ c₁ c₂ c₃ x y : ℝ) :
    bilinearGridInterp dx dy
      (sampleUniformGrid2D dx dy (fun s t ↦ c₀ + c₁ * s + c₂ * t + c₃ * s * t)) x y =
      c₀ + c₁ * x + c₂ * y + c₃ * x * y := by
  rw [bilinearGridInterp_apply]; simp only [sampleUniformGrid2D_apply]
  conv_rhs => rw [uniformGridNode_add_localCoord hdx x, uniformGridNode_add_localCoord hdy y]
  simp only [uniformGridNode_apply, Int.cast_add, Int.cast_one]; ring

/-- Monotonicity of `bilinearGridInterp` with respect to pointwise order on `ℤ × ℤ → ℝ`. -/
theorem bilinearGridInterp_mono (dx dy : ℝ) {U V : ℤ × ℤ → ℝ} (hUV : U ≤ V) (x y : ℝ) :
    bilinearGridInterp dx dy U x y ≤ bilinearGridInterp dx dy V x y := by
  rw [bilinearGridInterp_eq_linearGridInterp_y_x, bilinearGridInterp_eq_linearGridInterp_y_x]
  exact isMonotoneGridInterpolator_linearGridInterp dy
    (fun j ↦ isMonotoneGridInterpolator_linearGridInterp dx (fun i ↦ hUV (i, j)) x) y

/-- Discrete minimum/maximum principle for `bilinearGridInterp` on `ℤ × ℤ → ℝ`. -/
theorem bilinearGridInterp_mem_Icc (dx dy : ℝ) {m M : ℝ} {V : ℤ × ℤ → ℝ}
    (hV : ∀ p : ℤ × ℤ, V p ∈ Set.Icc m M) (x y : ℝ) :
    bilinearGridInterp dx dy V x y ∈ Set.Icc m M :=
  ⟨by simpa only [bilinearGridInterp_const] using
      bilinearGridInterp_mono dx dy (fun p ↦ (hV p).1) x y,
    by simpa only [bilinearGridInterp_const] using
      bilinearGridInterp_mono dx dy (fun p ↦ (hV p).2) x y⟩

/-- Pointwise $\ell^\infty$ nonexpansivity of `bilinearGridInterp` on `ℤ × ℤ → ℝ`. -/
theorem abs_bilinearGridInterp_sub_le (dx dy : ℝ) {C : ℝ} {U V : ℤ × ℤ → ℝ}
    (hUV : ∀ p : ℤ × ℤ, |U p - V p| ≤ C) (x y : ℝ) :
    |bilinearGridInterp dx dy U x y - bilinearGridInterp dx dy V x y| ≤ C := by
  have hsub : bilinearGridInterp dx dy U x y - bilinearGridInterp dx dy V x y =
      bilinearGridInterp dx dy ((1 : ℝ) • U + (-1 : ℝ) • V) x y := by
    rw [bilinearGridInterp_linearComb]; ring
  rw [hsub, abs_le]
  refine bilinearGridInterp_mem_Icc dx dy (fun p ↦ ?_) x y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact abs_le.mp (hUV p)

/-- Joint continuity of `(x, y) ↦ bilinearGridInterp dx dy V x y` on `ℝ × ℝ` when `0 < dx` and
`0 < dy`. -/
theorem continuous_bilinearGridInterp {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (V : ℤ × ℤ → ℝ) : Continuous (fun p : ℝ × ℝ ↦ bilinearGridInterp dx dy V p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  set j₀ := gridCellIndex dy y₀
  have hsy₀ := gridLocalCoord_mem_Ico dy y₀
  have hy_mem : y₀ ∈ Set.Ioo (uniformGridNode dy (j₀ - 1)) (uniformGridNode dy (j₀ + 1)) := by
    have h := uniformGridNode_add_localCoord hdy.ne' y₀
    rw [Set.mem_Ioo, uniformGridNode_apply, uniformGridNode_apply, Int.cast_sub, Int.cast_add,
      Int.cast_one]
    rw [uniformGridNode_apply] at h
    exact ⟨by nlinarith, by nlinarith⟩
  let fx : ℤ → ℝ → ℝ := fun j x ↦ linearGridInterp dx (fun i ↦ V (i, j)) x
  let maj : ℝ × ℝ → ℝ := fun p ↦
    max (max |fx (j₀ - 1) p.1 - fx (j₀ - 1) x₀| |fx j₀ p.1 - fx j₀ x₀|)
      |fx (j₀ + 1) p.1 - fx (j₀ + 1) x₀| +
      |linearGridInterp dy (fun j ↦ fx j x₀) p.2 - linearGridInterp dy (fun j ↦ fx j x₀) y₀|
  have hmaj_cont : Continuous maj := by
    have hfx : ∀ j : ℤ, Continuous (fx j) := fun _ ↦ continuous_linearGridInterp hdx _
    have hfy : Continuous (linearGridInterp dy (fun j ↦ fx j x₀)) :=
      continuous_linearGridInterp hdy _
    fun_prop
  have hmaj0 : maj (x₀, y₀) = 0 := by simp [maj]
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dist_nonneg) ?_
    (hmaj0 ▸ hmaj_cont.continuousAt.tendsto)
  filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hy_mem⟩] with ⟨x, y⟩ ⟨_, hy⟩
  have hj : gridCellIndex dy y = j₀ - 1 ∨ gridCellIndex dy y = j₀ := by
    have hge : j₀ - 1 ≤ gridCellIndex dy y := by
      rw [gridCellIndex_apply, Int.le_floor]
      have h1 := hy.1; rw [uniformGridNode_apply] at h1
      exact (le_div_iff₀ hdy).mpr h1.le
    have hlt : gridCellIndex dy y < j₀ + 1 := by
      rw [gridCellIndex_apply, Int.floor_lt, Int.cast_add, Int.cast_one]
      have h2 := hy.2; rw [uniformGridNode_apply, Int.cast_add, Int.cast_one] at h2
      exact (div_lt_iff₀ hdy).mpr h2
    omega
  have hstep1 : |bilinearGridInterp dx dy V x y - bilinearGridInterp dx dy V x₀ y| ≤
      max (max |fx (j₀ - 1) x - fx (j₀ - 1) x₀| |fx j₀ x - fx j₀ x₀|)
        |fx (j₀ + 1) x - fx (j₀ + 1) x₀| := by
    set B := max (max |fx (j₀ - 1) x - fx (j₀ - 1) x₀| |fx j₀ x - fx j₀ x₀|)
      |fx (j₀ + 1) x - fx (j₀ + 1) x₀|
    have hsy := gridLocalCoord_mem_Ico dy y
    rw [bilinearGridInterp_eq_linearGridInterp_y_x, bilinearGridInterp_eq_linearGridInterp_y_x]
    change |linearGridInterp dy (fun j ↦ fx j x) y - linearGridInterp dy (fun j ↦ fx j x₀) y| ≤ B
    rw [linearGridInterp_apply, linearGridInterp_apply,
      show ((1 - gridLocalCoord dy y) * fx (gridCellIndex dy y) x +
          gridLocalCoord dy y * fx (gridCellIndex dy y + 1) x) -
        ((1 - gridLocalCoord dy y) * fx (gridCellIndex dy y) x₀ +
          gridLocalCoord dy y * fx (gridCellIndex dy y + 1) x₀) =
        (1 - gridLocalCoord dy y) * (fx (gridCellIndex dy y) x - fx (gridCellIndex dy y) x₀) +
          gridLocalCoord dy y *
            (fx (gridCellIndex dy y + 1) x - fx (gridCellIndex dy y + 1) x₀) by ring]
    have hconv : ∀ a b : ℝ, |a| ≤ B → |b| ≤ B →
        |(1 - gridLocalCoord dy y) * a + gridLocalCoord dy y * b| ≤ B := fun a b ha hb ↦ by
      calc
        |(1 - gridLocalCoord dy y) * a + gridLocalCoord dy y * b|
          ≤ (1 - gridLocalCoord dy y) * |a| + gridLocalCoord dy y * |b| := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hsy.2.le)]
            · rw [abs_mul, abs_of_nonneg hsy.1]
        _ ≤ (1 - gridLocalCoord dy y) * B + gridLocalCoord dy y * B :=
            add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hsy.2.le))
              (mul_le_mul_of_nonneg_left hb hsy.1)
        _ = B := by ring
    rcases hj with hj | hj
    · rw [hj, show j₀ - 1 + 1 = j₀ by ring]
      exact hconv _ _ (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
    · rw [hj]
      exact hconv _ _ (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)
  rw [Real.dist_eq]
  refine (abs_sub_le _ (bilinearGridInterp dx dy V x₀ y) _).trans (add_le_add hstep1 ?_)
  rw [bilinearGridInterp_eq_linearGridInterp_y_x, bilinearGridInterp_eq_linearGridInterp_y_x]

private lemma exists_iteratedDeriv_two_eq_zero_cell {f : ℝ → ℝ} {t₀ t₁ t₂ : ℝ}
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

/-- One-dimensional cell linear interpolation Rolle error bound on `[x₀, x₁]` (`x₀ < x₁`):
if `f ∈ C^2(ℝ)` satisfies `|iteratedDeriv 2 f s| ≤ M` on `[x₀, x₁]`, then for all `x ∈ [x₀, x₁]`,
`|f x - linearCellInterp x₀ x₁ (f x₀) (f x₁) x| ≤ (1 / 8) * M * (x₁ - x₀) ^ 2`. -/
theorem abs_sub_linearCellInterp_le {x₀ x₁ M : ℝ} (hx01 : x₀ < x₁) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hM : ∀ s ∈ Set.Icc x₀ x₁, |iteratedDeriv 2 f s| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc x₀ x₁) :
    |f x - linearCellInterp x₀ x₁ (f x₀) (f x₁) x| ≤ (1 / 8 : ℝ) * M * (x₁ - x₀) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ ⟨le_rfl, hx01.le⟩)
  set h := x₁ - x₀; have hh : 0 < h := sub_pos.mpr hx01
  set θ := (x - x₀) / h; have hθ := div_cell_mem_Icc hx01 hx
  rcases eq_or_lt_of_le hθ.1 with hθ0 | hθ_pos
  · have hz : (x - x₀) / h = 0 := hθ0.symm
    have hxeq : x = x₀ := by rwa [div_eq_zero_iff, or_iff_left hh.ne', sub_eq_zero] at hz
    have h0 : f x₀ - linearCellInterp x₀ x₁ (f x₀) (f x₁) x₀ = 0 := by
      rw [linearCellInterp_apply]; simp
    rw [hxeq, h0, abs_zero]; positivity
  · rcases eq_or_lt_of_le hθ.2 with hθ1 | hθ_lt
    · have hxeq : x = x₁ := (div_cell_eq_one_iff hx01).mp hθ1
      have h1 : f x₁ - linearCellInterp x₀ x₁ (f x₀) (f x₁) x₁ = 0 := by
        rw [linearCellInterp_apply, div_self hh.ne']; ring
      rw [hxeq, h1, abs_zero]; positivity
    · let g : ℝ → ℝ := fun s ↦ f (x₀ + s * h)
      have hg_cont : ContDiff ℝ 2 g :=
        hf.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
      let P : ℝ → ℝ := fun s ↦ (g 1 - g 0) * s + g 0
      let ω : ℝ → ℝ := fun s ↦ s * (s - 1)
      have hωθ_ne : ω θ ≠ 0 := mul_ne_zero hθ_pos.ne' (sub_ne_zero.mpr hθ_lt.ne)
      set γ : ℝ := (g θ - P θ) / ω θ
      have hP_cont : ContDiff ℝ 2 P := by fun_prop
      have hω_cont : ContDiff ℝ 2 ω := by fun_prop
      have hφθ : g θ - P θ - γ * ω θ = 0 := by simp only [γ, div_mul_cancel₀ _ hωθ_ne, sub_self]
      obtain ⟨ξ, hξ, hdξ⟩ := exists_iteratedDeriv_two_eq_zero_cell hθ_pos hθ_lt
        ((hg_cont.sub hP_cont).sub (contDiff_const.mul hω_cont))
        (by simp [P, ω]) hφθ (by simp [P, ω])
      have hφ2 : iteratedDeriv 2 (fun s ↦ g s - P s - γ * ω s) ξ =
          iteratedDeriv 2 g ξ - iteratedDeriv 2 P ξ - γ * iteratedDeriv 2 ω ξ := by
        rw [iteratedDeriv_fun_sub (hg_cont.sub hP_cont).contDiffAt
            (contDiff_const.mul hω_cont).contDiffAt,
          iteratedDeriv_fun_sub hg_cont.contDiffAt hP_cont.contDiffAt,
          iteratedDeriv_const_mul_field]
      have hP2 : iteratedDeriv 2 P ξ = 0 := by
        dsimp only [P]
        rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
          iteratedDeriv_fun_id, iteratedDeriv_const]; norm_num
      have hω2 : iteratedDeriv 2 ω ξ = 2 := by
        have hωeq : ω = fun t ↦ t ^ 2 + (-1 : ℝ) * t := by ext t; simp only [ω]; ring
        rw [hωeq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_pow,
          iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]; norm_num [Nat.descFactorial]
      have hg2 : iteratedDeriv 2 g ξ = h ^ 2 * iteratedDeriv 2 f (x₀ + ξ * h) := by
        have h1 : g = fun t ↦ (fun u ↦ f (x₀ + u)) (h * t) := by ext t; simp only [g]; ring_nf
        have hshift : ContDiff ℝ 2 (fun u ↦ f (x₀ + u)) :=
          hf.comp (contDiff_const.add contDiff_id)
        rw [h1, iteratedDeriv_comp_const_mul hshift h, iteratedDeriv_comp_const_add]; ring_nf
      rw [hP2, hω2, hg2] at hφ2
      have hγ : γ = h ^ 2 * iteratedDeriv 2 f (x₀ + ξ * h) / 2 := by linarith
      have hgθ : g θ = f x := by
        change f (x₀ + θ * h) = f x; congr 1; simp only [θ]; rw [div_mul_cancel₀ _ hh.ne']; ring
      have hPθ : P θ = linearCellInterp x₀ x₁ (f x₀) (f x₁) x := by
        rw [linearCellInterp_apply]
        have hx1 : x₀ + 1 * h = x₁ := by simp only [h]; ring
        have hx0 : x₀ + 0 * h = x₀ := by ring
        simp only [P, g, hx1, hx0, θ, h]; ring
      have herr : f x - linearCellInterp x₀ x₁ (f x₀) (f x₁) x =
          h ^ 2 * iteratedDeriv 2 f (x₀ + ξ * h) / 2 * ω θ := by
        rw [← hgθ, ← hPθ, ← hγ]; simp [γ, div_mul_cancel₀ _ hωθ_ne]
      have hξ_mem : x₀ + ξ * h ∈ Set.Icc x₀ x₁ :=
        ⟨by nlinarith [hξ.1], by simp only [h]; nlinarith [hξ.2]⟩
      have hω_abs : |ω θ| ≤ 1 / 4 := by
        rw [show ω θ = -(θ * (1 - θ)) by simp only [ω]; ring, abs_neg,
          abs_of_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2))]
        nlinarith [sq_nonneg (θ - 1 / 2)]
      rw [herr, abs_mul, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h),
        abs_of_pos (a := (2 : ℝ)) zero_lt_two]
      refine (mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hM _ hξ_mem) (sq_nonneg h)) zero_le_two)
        hω_abs (abs_nonneg _) (by positivity)).trans_eq ?_
      simp only [h]; ring

/-- Anisotropic quadratic interpolation error bound for `bilinearCellInterp` on
`[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`) with sharp constant `1 / 8`. -/
theorem abs_sub_bilinearCellInterp_le_add {x₀ x₁ y₀ y₁ Mx My x y : ℝ}
    (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁)
    {w : ℝ → ℝ → ℝ}
    (hwx₀ : ContDiff ℝ 2 (fun s ↦ w s y₀)) (hwx₁ : ContDiff ℝ 2 (fun s ↦ w s y₁))
    (hwy : ContDiff ℝ 2 (fun t ↦ w x t))
    (hMx₀ : ∀ s ∈ Set.Icc x₀ x₁, |iteratedDeriv 2 (fun u ↦ w u y₀) s| ≤ Mx)
    (hMx₁ : ∀ s ∈ Set.Icc x₀ x₁, |iteratedDeriv 2 (fun u ↦ w u y₁) s| ≤ Mx)
    (hMy : ∀ t ∈ Set.Icc y₀ y₁, |iteratedDeriv 2 (fun v ↦ w x v) t| ≤ My) :
    |w x y - bilinearCellInterp x₀ x₁ y₀ y₁ (w x₀ y₀) (w x₁ y₀) (w x₀ y₁) (w x₁ y₁) x y| ≤
      (1 / 8 : ℝ) * Mx * (x₁ - x₀) ^ 2 + (1 / 8 : ℝ) * My * (y₁ - y₀) ^ 2 := by
  rw [bilinearCellInterp_eq_linearCellInterp_y_x]
  set η := (y - y₀) / (y₁ - y₀)
  have hη := div_cell_mem_Icc hy01 hy
  have hdecomp :
      w x y - linearCellInterp y₀ y₁ (linearCellInterp x₀ x₁ (w x₀ y₀) (w x₁ y₀) x)
        (linearCellInterp x₀ x₁ (w x₀ y₁) (w x₁ y₁) x) y =
      (w x y - linearCellInterp y₀ y₁ (w x y₀) (w x y₁) y) +
        ((1 - η) * (w x y₀ - linearCellInterp x₀ x₁ (w x₀ y₀) (w x₁ y₀) x) +
          η * (w x y₁ - linearCellInterp x₀ x₁ (w x₀ y₁) (w x₁ y₁) x)) := by
    simp only [linearCellInterp_apply, η]; ring
  rw [hdecomp]
  have ey := abs_sub_linearCellInterp_le hy01 hwy hMy hy
  have ex₀ := abs_sub_linearCellInterp_le hx01 hwx₀ hMx₀ hx
  have ex₁ := abs_sub_linearCellInterp_le hx01 hwx₁ hMx₁ hx
  calc
    |(w x y - linearCellInterp y₀ y₁ (w x y₀) (w x y₁) y) +
        ((1 - η) * (w x y₀ - linearCellInterp x₀ x₁ (w x₀ y₀) (w x₁ y₀) x) +
          η * (w x y₁ - linearCellInterp x₀ x₁ (w x₀ y₁) (w x₁ y₁) x))|
      ≤ |w x y - linearCellInterp y₀ y₁ (w x y₀) (w x y₁) y| +
          ((1 - η) * |w x y₀ - linearCellInterp x₀ x₁ (w x₀ y₀) (w x₁ y₀) x| +
            η * |w x y₁ - linearCellInterp x₀ x₁ (w x₀ y₁) (w x₁ y₁) x|) := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hη.2)]
        · rw [abs_mul, abs_of_nonneg hη.1]
    _ ≤ (1 / 8 : ℝ) * My * (y₁ - y₀) ^ 2 +
          ((1 - η) * ((1 / 8 : ℝ) * Mx * (x₁ - x₀) ^ 2) +
            η * ((1 / 8 : ℝ) * Mx * (x₁ - x₀) ^ 2)) :=
        add_le_add ey (add_le_add (mul_le_mul_of_nonneg_left ex₀ (sub_nonneg.mpr hη.2))
          (mul_le_mul_of_nonneg_left ex₁ hη.1))
    _ = (1 / 8 : ℝ) * Mx * (x₁ - x₀) ^ 2 + (1 / 8 : ℝ) * My * (y₁ - y₀) ^ 2 := by ring

/-- Isotropic $O(\Delta x^2 + \Delta y^2)$ quadratic interpolation error bound with constant
`1 / 8` for `bilinearCellInterp` on `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`). -/
theorem abs_sub_bilinearCellInterp_le {x₀ x₁ y₀ y₁ M x y : ℝ}
    (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁)
    {w : ℝ → ℝ → ℝ}
    (hwx₀ : ContDiff ℝ 2 (fun s ↦ w s y₀)) (hwx₁ : ContDiff ℝ 2 (fun s ↦ w s y₁))
    (hwy : ContDiff ℝ 2 (fun t ↦ w x t))
    (hMx₀ : ∀ s ∈ Set.Icc x₀ x₁, |iteratedDeriv 2 (fun u ↦ w u y₀) s| ≤ M)
    (hMx₁ : ∀ s ∈ Set.Icc x₀ x₁, |iteratedDeriv 2 (fun u ↦ w u y₁) s| ≤ M)
    (hMy : ∀ t ∈ Set.Icc y₀ y₁, |iteratedDeriv 2 (fun v ↦ w x v) t| ≤ M) :
    |w x y - bilinearCellInterp x₀ x₁ y₀ y₁ (w x₀ y₀) (w x₁ y₀) (w x₀ y₁) (w x₁ y₁) x y| ≤
      (1 / 8 : ℝ) * M * ((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2) :=
  (abs_sub_bilinearCellInterp_le_add hx01 hy01 hx hy hwx₀ hwx₁ hwy hMx₀ hMx₁ hMy).trans_eq (by ring)

/-- Anisotropic $O(\Delta x^2 + \Delta y^2)$ quadratic interpolation error bound with constant
`1 / 8` for `bilinearGridInterp` on `ℤ × ℤ` (`0 < dx`, `0 < dy`). -/
theorem abs_sub_bilinearGridInterp_le_add {dx dy Mx My : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {w : ℝ → ℝ → ℝ}
    (hwx : ∀ t : ℝ, ContDiff ℝ 2 (fun s ↦ w s t))
    (hwy : ∀ s : ℝ, ContDiff ℝ 2 (fun t ↦ w s t))
    (hMx : ∀ s t : ℝ, |iteratedDeriv 2 (fun u ↦ w u t) s| ≤ Mx)
    (hMy : ∀ s t : ℝ, |iteratedDeriv 2 (fun v ↦ w s v) t| ≤ My) (x y : ℝ) :
    |w x y - bilinearGridInterp dx dy (sampleUniformGrid2D dx dy w) x y| ≤
      (1 / 8 : ℝ) * Mx * dx ^ 2 + (1 / 8 : ℝ) * My * dy ^ 2 := by
  rw [bilinearGridInterp_eq_linearGridInterp_y_x]
  let gx : ℤ → ℝ := fun j ↦
    linearGridInterp dx (sampleUniformGrid dx (fun s ↦ w s (uniformGridNode dy j))) x
  have hsample : (fun j : ℤ ↦
      linearGridInterp dx (fun i : ℤ ↦ sampleUniformGrid2D dx dy w (i, j)) x) = gx := rfl
  rw [hsample]
  have ey : |w x y - linearGridInterp dy (sampleUniformGrid dy (fun t ↦ w x t)) y| ≤
      (1 / 8 : ℝ) * My * dy ^ 2 :=
    abs_sub_linearGridInterp_le hdy (hwy x) (fun t ↦ hMy x t) y
  have ex : |linearGridInterp dy (sampleUniformGrid dy (fun t ↦ w x t)) y -
      linearGridInterp dy gx y| ≤ (1 / 8 : ℝ) * Mx * dx ^ 2 := by
    refine abs_linearGridInterp_sub_le dy (fun j ↦ ?_) y
    rw [sampleUniformGrid_apply]
    exact abs_sub_linearGridInterp_le hdx (hwx (uniformGridNode dy j))
      (fun s ↦ hMx s (uniformGridNode dy j)) x
  linarith [abs_sub_le (w x y) (linearGridInterp dy (sampleUniformGrid dy (fun t ↦ w x t)) y)
    (linearGridInterp dy gx y)]

/-- Isotropic $O(\Delta x^2 + \Delta y^2)$ quadratic interpolation error bound with constant
`1 / 8` for `bilinearGridInterp` on `ℤ × ℤ` (`0 < dx`, `0 < dy`). -/
theorem abs_sub_bilinearGridInterp_le {dx dy M : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {w : ℝ → ℝ → ℝ}
    (hwx : ∀ t : ℝ, ContDiff ℝ 2 (fun s ↦ w s t))
    (hwy : ∀ s : ℝ, ContDiff ℝ 2 (fun t ↦ w s t))
    (hMx : ∀ s t : ℝ, |iteratedDeriv 2 (fun u ↦ w u t) s| ≤ M)
    (hMy : ∀ s t : ℝ, |iteratedDeriv 2 (fun v ↦ w s v) t| ≤ M) (x y : ℝ) :
    |w x y - bilinearGridInterp dx dy (sampleUniformGrid2D dx dy w) x y| ≤
      (1 / 8 : ℝ) * M * (dx ^ 2 + dy ^ 2) :=
  (abs_sub_bilinearGridInterp_le_add hdx hdy hwx hwy hMx hMy x y).trans_eq (by ring)

end UniformCartesianGridBilinear

section SemiLagrangianSelfWeightDecoupling

/-- Pointwise upper-bound decoupling when `γ < 1`: `q ≤ γ * q + R ↔ q ≤ R / (1 - γ)`. -/
theorem le_selfWeight_iff_le_div {γ : ℝ} (hγ : γ < 1) (q R : ℝ) :
    q ≤ γ * q + R ↔ q ≤ R / (1 - γ) := by
  rw [le_div_iff₀' (sub_pos.mpr hγ)]; constructor <;> intro h <;> linarith

/-- Pointwise lower-bound decoupling when `γ < 1`: `γ * q + R ≤ q ↔ R / (1 - γ) ≤ q`. -/
theorem selfWeight_le_iff_div_le {γ : ℝ} (hγ : γ < 1) (q R : ℝ) :
    γ * q + R ≤ q ↔ R / (1 - γ) ≤ q := by
  rw [div_le_iff₀' (sub_pos.mpr hγ)]; constructor <;> intro h <;> linarith

/-- Pointwise strict upper-bound decoupling when `γ < 1`: `q < γ * q + R ↔ q < R / (1 - γ)`. -/
theorem lt_selfWeight_iff_lt_div {γ : ℝ} (hγ : γ < 1) (q R : ℝ) :
    q < γ * q + R ↔ q < R / (1 - γ) := by
  rw [lt_div_iff₀' (sub_pos.mpr hγ)]; constructor <;> intro h <;> linarith

/-- Pointwise strict lower-bound decoupling when `γ < 1`: `γ * q + R < q ↔ R / (1 - γ) < q`. -/
theorem selfWeight_lt_iff_div_lt {γ : ℝ} (hγ : γ < 1) (q R : ℝ) :
    γ * q + R < q ↔ R / (1 - γ) < q := by
  rw [div_lt_iff₀' (sub_pos.mpr hγ)]; constructor <;> intro h <;> linarith

/-- Pointwise fixed-point decoupling when `γ < 1`: `q = γ * q + R ↔ q = R / (1 - γ)`. -/
theorem eq_selfWeight_iff_eq_div {γ : ℝ} (hγ : γ < 1) (q R : ℝ) :
    q = γ * q + R ↔ q = R / (1 - γ) := by
  rw [le_antisymm_iff, le_selfWeight_iff_le_div hγ, selfWeight_le_iff_div_le hγ, ← le_antisymm_iff]

/-- Affine self-weight decomposition of `bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ q v₀₁ v₁₁ x y + L`
isolating the bottom-right corner unknown `q` at `(x₁, y₀)`. -/
theorem bilinearCellInterp_add_eq_selfWeight10 (x₀ x₁ y₀ y₁ v₀₀ q v₀₁ v₁₁ x y L : ℝ) :
    bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ q v₀₁ v₁₁ x y + L =
      bilinearWeight10 x₀ x₁ y₀ y₁ x y * q +
        (bilinearWeight00 x₀ x₁ y₀ y₁ x y * v₀₀ + bilinearWeight01 x₀ x₁ y₀ y₁ x y * v₀₁ +
          bilinearWeight11 x₀ x₁ y₀ y₁ x y * v₁₁ + L) := by
  rw [bilinearCellInterp_apply]; ring

/-- Explicit inequality decoupling for `bilinearCellInterp` with unknown `q` at `(x₁, y₀)` on
`[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`) whenever `x < x₁ ∨ y₀ < y`. -/
theorem le_bilinearCellInterp_add_iff_le_div10 {x₀ x₁ y₀ y₁ x y : ℝ}
    (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hstrict : x < x₁ ∨ y₀ < y)
    (v₀₀ q v₀₁ v₁₁ L : ℝ) :
    q ≤ bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ q v₀₁ v₁₁ x y + L ↔
      q ≤ (bilinearWeight00 x₀ x₁ y₀ y₁ x y * v₀₀ + bilinearWeight01 x₀ x₁ y₀ y₁ x y * v₀₁ +
          bilinearWeight11 x₀ x₁ y₀ y₁ x y * v₁₁ + L) /
        (1 - bilinearWeight10 x₀ x₁ y₀ y₁ x y) := by
  rw [bilinearCellInterp_add_eq_selfWeight10,
    le_selfWeight_iff_le_div ((bilinearWeight10_lt_one_iff hx01 hy01 hx hy).mpr hstrict)]

/-- Explicit equality decoupling for `bilinearCellInterp` with unknown `q` at `(x₁, y₀)` on
`[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`, `y₀ < y₁`) whenever `x < x₁ ∨ y₀ < y`. -/
theorem eq_bilinearCellInterp_add_iff_eq_div10 {x₀ x₁ y₀ y₁ x y : ℝ}
    (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (hx : x ∈ Set.Icc x₀ x₁) (hy : y ∈ Set.Icc y₀ y₁) (hstrict : x < x₁ ∨ y₀ < y)
    (v₀₀ q v₀₁ v₁₁ L : ℝ) :
    q = bilinearCellInterp x₀ x₁ y₀ y₁ v₀₀ q v₀₁ v₁₁ x y + L ↔
      q = (bilinearWeight00 x₀ x₁ y₀ y₁ x y * v₀₀ + bilinearWeight01 x₀ x₁ y₀ y₁ x y * v₀₁ +
          bilinearWeight11 x₀ x₁ y₀ y₁ x y * v₁₁ + L) /
        (1 - bilinearWeight10 x₀ x₁ y₀ y₁ x y) := by
  rw [bilinearCellInterp_add_eq_selfWeight10,
    eq_selfWeight_iff_eq_div ((bilinearWeight10_lt_one_iff hx01 hy01 hx hy).mpr hstrict)]

/-- Attained-minimum (`IsLeast`) decoupling when `γ a < 1` for all `a ∈ S`:
`q` is the least element of `{γ a * q + R a | a ∈ S}` iff `q` is the least element of
`{R a / (1 - γ a) | a ∈ S}`. -/
theorem isLeast_selfWeight_iff {α : Type*} {S : Set α} {γ R : α → ℝ}
    (hγ : ∀ a ∈ S, γ a < 1) (q : ℝ) :
    IsLeast ((fun a ↦ γ a * q + R a) '' S) q ↔ IsLeast ((fun a ↦ R a / (1 - γ a)) '' S) q := by
  constructor
  · rintro ⟨⟨a₀, ha₀, heq⟩, hlb⟩
    refine ⟨⟨a₀, ha₀, ((eq_selfWeight_iff_eq_div (hγ a₀ ha₀) q (R a₀)).mp heq.symm).symm⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (le_selfWeight_iff_le_div (hγ a ha) q (R a)).mp (hlb ⟨a, ha, rfl⟩)
  · rintro ⟨⟨a₀, ha₀, heq⟩, hlb⟩
    refine ⟨⟨a₀, ha₀, ((eq_selfWeight_iff_eq_div (hγ a₀ ha₀) q (R a₀)).mpr heq.symm).symm⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact (le_selfWeight_iff_le_div (hγ a ha) q (R a)).mpr (hlb ⟨a, ha, rfl⟩)

/-- Vanishing of `1 - γ a₀ = 0` on the degenerate corner subset `{a ∈ S | γ a = 1}`. -/
theorem one_sub_eq_zero_of_mem_eq_one {α : Type*} {S : Set α} {γ : α → ℝ} {a₀ : α}
    (ha₀ : a₀ ∈ {a ∈ S | γ a = 1}) : 1 - γ a₀ = 0 :=
  sub_eq_zero.mpr ha₀.2.symm

/-- Blow-up `R a / (1 - γ a) → +∞` along any filter `l` where `γ a → 1⁻` and `R a ≥ r₀ > 0`
eventually. -/
theorem tendsto_div_one_sub_atTop {α : Type*} {l : Filter α} {γ R : α → ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hγ : Filter.Tendsto γ l (nhdsWithin 1 (Set.Iio 1)))
    (hR : ∀ᶠ a in l, r₀ ≤ R a) :
    Filter.Tendsto (fun a ↦ R a / (1 - γ a)) l Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro B
  set M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right B 1)
  have hmem : Set.Ioo (1 - r₀ / M) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
    rw [mem_nhdsWithin]
    exact ⟨Set.Ioi (1 - r₀ / M), isOpen_Ioi, by simp [div_pos hr₀ hM], fun _ hy ↦ ⟨hy.1, hy.2⟩⟩
  filter_upwards [hγ hmem, hR] with a ha hRa
  have h1pos : 0 < 1 - γ a := sub_pos.mpr ha.2
  have hM_lt : M < R a / (1 - γ a) := by
    rw [lt_div_iff₀ h1pos]
    have hmul : M * (1 - γ a) < M * (r₀ / M) := mul_lt_mul_of_pos_left (by linarith [ha.1]) hM
    rw [mul_div_cancel₀ r₀ hM.ne'] at hmul; linarith
  exact (le_max_left B 1).trans hM_lt.le

/-- Strict inequality `q < γ * q + R` when `γ = 1` and `0 < R`. -/
theorem lt_selfWeight_of_eq_one_of_pos {γ R : ℝ} (hγ : γ = 1) (hR : 0 < R) (q : ℝ) :
    q < γ * q + R := by rw [hγ, one_mul]; linarith

/-- Non-attainment `q ≠ γ * q + R` when `γ = 1` and `0 < R`. -/
theorem ne_selfWeight_of_eq_one_of_pos {γ R : ℝ} (hγ : γ = 1) (hR : 0 < R) (q : ℝ) :
    q ≠ γ * q + R := (lt_selfWeight_of_eq_one_of_pos hγ hR q).ne

/-- Degenerate corner `IsLeast` filtering theorem: if `γ a ≤ 1` on `S` and `0 < R a` whenever
`γ a = 1` on `S`, then `q` is the least element of `{γ a * q + R a | a ∈ S}` iff `q` is the least
element of `{R a / (1 - γ a) | a ∈ S ∧ γ a < 1}`. -/
theorem isLeast_selfWeight_iff_filter_lt_one {α : Type*} {S : Set α} {γ R : α → ℝ}
    (hγ_le : ∀ a ∈ S, γ a ≤ 1) (hR_pos : ∀ a ∈ S, γ a = 1 → 0 < R a) (q : ℝ) :
    IsLeast ((fun a ↦ γ a * q + R a) '' S) q ↔
      IsLeast ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) q := by
  constructor
  · rintro ⟨⟨a₀, ha₀, heq⟩, hlb⟩
    have hlt1 : γ a₀ < 1 := (lt_or_eq_of_le (hγ_le a₀ ha₀)).resolve_right fun heq1 ↦
      ne_selfWeight_of_eq_one_of_pos heq1 (hR_pos a₀ ha₀ heq1) q heq.symm
    refine ⟨⟨a₀, ⟨ha₀, hlt1⟩, ((eq_selfWeight_iff_eq_div hlt1 q (R a₀)).mp heq.symm).symm⟩, ?_⟩
    rintro _ ⟨a, ⟨ha, ha_lt⟩, rfl⟩
    exact (le_selfWeight_iff_le_div ha_lt q (R a)).mp (hlb ⟨a, ha, rfl⟩)
  · rintro ⟨⟨a₀, ⟨ha₀, hlt1⟩, heq⟩, hlb⟩
    refine ⟨⟨a₀, ha₀, ((eq_selfWeight_iff_eq_div hlt1 q (R a₀)).mpr heq.symm).symm⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    rcases lt_or_eq_of_le (hγ_le a ha) with ha_lt | ha_eq
    · exact (le_selfWeight_iff_le_div ha_lt q (R a)).mpr (hlb ⟨a, ⟨ha, ha_lt⟩, rfl⟩)
    · exact (lt_selfWeight_of_eq_one_of_pos ha_eq (hR_pos a ha ha_eq) q).le

/-- Boundedness below of `{γ a * q + R a | a ∈ S}` under the collar condition
`1 - δ < γ a → r₀ ≤ R a` (`δ > 0`), `γ_min ≤ γ a ≤ 1`, and boundedness below of
`{R a / (1 - γ a) | a ∈ S ∧ γ a < 1}`. -/
theorem bddBelow_selfWeight_of_collar {α : Type*} {S : Set α} {γ R : α → ℝ}
    {γ_min δ r₀ : ℝ} (hlo : ∀ a ∈ S, γ_min ≤ γ a) (hhi : ∀ a ∈ S, γ a ≤ 1)
    (hδ : 0 < δ) (hcollar : ∀ a ∈ S, 1 - δ < γ a → r₀ ≤ R a)
    (hbdd : BddBelow ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1})) (q : ℝ) :
    BddBelow ((fun a ↦ γ a * q + R a) '' S) := by
  obtain ⟨B, hB⟩ := hbdd
  set M := max 1 (1 - γ_min)
  refine ⟨min (q - M * |B - q|) (q + r₀), ?_⟩
  rintro _ ⟨a, ha, rfl⟩; dsimp only
  rcases lt_or_eq_of_le (hhi a ha) with hlt1 | heq1
  · have h1pos : 0 < 1 - γ a := sub_pos.mpr hlt1
    have h1le : 1 - γ a ≤ M := (sub_le_sub_left (hlo a ha) 1).trans (le_max_right 1 _)
    have hBa : B ≤ R a / (1 - γ a) := hB ⟨a, ⟨ha, hlt1⟩, rfl⟩
    have hident : γ a * q + R a - q = (1 - γ a) * (R a / (1 - γ a) - q) := by
      field_simp [h1pos.ne']; ring
    have hge : -|B - q| ≤ R a / (1 - γ a) - q := by linarith [neg_abs_le (B - q)]
    have hmul : -(M * |B - q|) ≤ (1 - γ a) * (R a / (1 - γ a) - q) := by
      calc
        -(M * |B - q|) ≤ -((1 - γ a) * |B - q|) :=
          neg_le_neg (mul_le_mul_of_nonneg_right h1le (abs_nonneg _))
        _ = (1 - γ a) * (-|B - q|) := by ring
        _ ≤ (1 - γ a) * (R a / (1 - γ a) - q) := mul_le_mul_of_nonneg_left hge h1pos.le
    exact (min_le_left _ _).trans (by linarith)
  · have hRa : r₀ ≤ R a := hcollar a ha (by linarith)
    exact (min_le_right _ _).trans (by rw [heq1, one_mul]; linarith)

/-- Degenerate corner `sInf` filtering theorem under a positive running-cost collar near `γ = 1`:
`q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
q = sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1})`. -/
theorem eq_sInf_selfWeight_iff_of_collar {α : Type*} {S : Set α} {γ R : α → ℝ}
    (hS_lt : {a ∈ S | γ a < 1}.Nonempty)
    {γ_min δ r₀ : ℝ} (hlo : ∀ a ∈ S, γ_min ≤ γ a) (hhi : ∀ a ∈ S, γ a ≤ 1)
    (hδ : 0 < δ) (hr₀ : 0 < r₀) (hcollar : ∀ a ∈ S, 1 - δ < γ a → r₀ ≤ R a)
    (hbdd : BddBelow ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1})) (q : ℝ) :
    q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
      q = sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) := by
  let ⟨a_wit, ha_wit, _⟩ := hS_lt
  have hS_ne : S.Nonempty := ⟨a_wit, ha_wit⟩
  have hbdd_q := bddBelow_selfWeight_of_collar hlo hhi hδ hcollar hbdd q
  set M := max 1 (1 - γ_min)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left 1 _)
  constructor
  · intro hq
    refine le_antisymm (le_csInf (hS_lt.image _) ?_) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    · rintro _ ⟨a, ⟨ha, hlt1⟩, rfl⟩
      exact (le_selfWeight_iff_le_div hlt1 q (R a)).mp
        (hq.trans_le (csInf_le hbdd_q ⟨a, ha, rfl⟩))
    · have hdenom_pos : 0 < 2 * (|q| + 1) := by positivity
      set δ₁ := min δ (r₀ / (2 * (|q| + 1)))
      have hδ₁_pos : 0 < δ₁ := lt_min hδ (div_pos hr₀ hdenom_pos)
      set η₀ := min (δ₁ * ε) (r₀ / 2)
      have hη₀_pos : 0 < η₀ := lt_min (mul_pos hδ₁_pos hε) (half_pos hr₀)
      have hlt_inf : sInf ((fun a ↦ γ a * q + R a) '' S) < q + η₀ := by rw [← hq]; linarith
      obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ := (csInf_lt_iff hbdd_q (hS_ne.image _)).mp hlt_inf
      have hγ_le_δ₁ : γ a ≤ 1 - δ₁ := by
        by_contra hgt; push Not at hgt
        have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
        have hRa : r₀ ≤ R a := hcollar a ha (by linarith)
        have h1nonneg : 0 ≤ 1 - γ a := sub_nonneg.mpr (hhi a ha)
        have hq_term : (1 - γ a) * q ≤ r₀ / 2 := by
          have h1 : (1 - γ a) * q ≤ δ₁ * |q| :=
            (mul_le_mul_of_nonneg_left (le_abs_self q) h1nonneg).trans
              (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg q))
          have h2 : δ₁ * |q| ≤ (r₀ / (2 * (|q| + 1))) * (|q| + 1) :=
            mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg q)
              (div_pos hr₀ hdenom_pos).le
          have h3 : (r₀ / (2 * (|q| + 1))) * (|q| + 1) = r₀ / 2 := by
            have hq1_ne : |q| + 1 ≠ 0 := by positivity
            field_simp [hq1_ne]
          linarith
        have hη₀_le : η₀ ≤ r₀ / 2 := min_le_right _ _
        linarith
      have hlt1 : γ a < 1 := by linarith
      have hdiv_lt : R a / (1 - γ a) < q + ε := by
        rw [div_lt_iff₀' (sub_pos.mpr hlt1)]
        have h1 : δ₁ * ε ≤ (1 - γ a) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
        have h2 : η₀ ≤ δ₁ * ε := min_le_left _ _
        linarith
      exact (csInf_le hbdd ⟨a, ⟨ha, hlt1⟩, rfl⟩).trans_lt hdiv_lt
  · intro hq
    refine le_antisymm (le_csInf (hS_ne.image _) ?_) (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    · rintro _ ⟨a, ha, rfl⟩; dsimp only
      rcases lt_or_eq_of_le (hhi a ha) with hlt1 | heq1
      · exact (le_selfWeight_iff_le_div hlt1 q (R a)).mpr
          (hq.trans_le (csInf_le hbdd ⟨a, ⟨ha, hlt1⟩, rfl⟩))
      · have hRa : r₀ ≤ R a := hcollar a ha (by linarith)
        rw [heq1, one_mul]; linarith
    · have hlt_inf : sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) < q + ε / M := by
        rw [← hq]; linarith [div_pos hε hM]
      obtain ⟨_, ⟨a, ⟨ha, hlt1⟩, rfl⟩, ha_lt⟩ := (csInf_lt_iff hbdd (hS_lt.image _)).mp hlt_inf
      have h1pos : 0 < 1 - γ a := sub_pos.mpr hlt1
      have h1le : 1 - γ a ≤ M := (sub_le_sub_left (hlo a ha) 1).trans (le_max_right 1 _)
      have hle_q : 0 ≤ R a / (1 - γ a) - q :=
        sub_nonneg.mpr (hq.trans_le (csInf_le hbdd ⟨a, ⟨ha, hlt1⟩, rfl⟩))
      have hident : γ a * q + R a - q = (1 - γ a) * (R a / (1 - γ a) - q) := by
        field_simp [h1pos.ne']; ring
      have hmul : (1 - γ a) * (R a / (1 - γ a) - q) < ε := by
        calc
          (1 - γ a) * (R a / (1 - γ a) - q) ≤ M * (R a / (1 - γ a) - q) :=
            mul_le_mul_of_nonneg_right h1le hle_q
          _ < M * (ε / M) := mul_lt_mul_of_pos_left (by linarith) hM
          _ = ε := mul_div_cancel₀ ε hM.ne'
      exact (csInf_le hbdd_q ⟨a, ha, rfl⟩).trans_lt (by linarith)

/-- Boundedness below of `{γ a * q + R a | a ∈ S}` when `γ_min ≤ γ a ≤ γ_hi < 1` on `S` and
`{R a / (1 - γ a) | a ∈ S}` is bounded below. -/
theorem bddBelow_selfWeight_of_le_lt_one {α : Type*} {S : Set α} {γ R : α → ℝ}
    {γ_min γ_hi : ℝ} (hlo : ∀ a ∈ S, γ_min ≤ γ a) (hhi : ∀ a ∈ S, γ a ≤ γ_hi)
    (hγ_hi : γ_hi < 1) (hbdd : BddBelow ((fun a ↦ R a / (1 - γ a)) '' S)) (q : ℝ) :
    BddBelow ((fun a ↦ γ a * q + R a) '' S) :=
  bddBelow_selfWeight_of_collar hlo (fun a ha ↦ (hhi a ha).trans hγ_hi.le)
    (sub_pos.mpr hγ_hi) (fun a ha (hgt : 1 - (1 - γ_hi) < γ a) ↦ by linarith [hhi a ha])
    (hbdd.mono (Set.image_mono fun _ h ↦ h.1)) q

/-- Infimum decoupling under a uniform self-weight gap `γ_min ≤ γ a ≤ γ_hi < 1` on nonempty `S`:
`q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔ q = sInf ((fun a ↦ R a / (1 - γ a)) '' S)`. -/
theorem eq_sInf_selfWeight_iff_of_le_lt_one {α : Type*} {S : Set α} (hS : S.Nonempty)
    {γ R : α → ℝ} {γ_min γ_hi : ℝ} (hlo : ∀ a ∈ S, γ_min ≤ γ a)
    (hhi : ∀ a ∈ S, γ a ≤ γ_hi) (hγ_hi : γ_hi < 1)
    (hbdd : BddBelow ((fun a ↦ R a / (1 - γ a)) '' S)) (q : ℝ) :
    q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
      q = sInf ((fun a ↦ R a / (1 - γ a)) '' S) := by
  have hset : {a ∈ S | γ a < 1} = S :=
    Set.ext fun a ↦ ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, (hhi a ha).trans_lt hγ_hi⟩⟩
  have hiff := eq_sInf_selfWeight_iff_of_collar (hset.symm ▸ hS) hlo
    (fun a ha ↦ (hhi a ha).trans hγ_hi.le) (sub_pos.mpr hγ_hi) zero_lt_one
    (fun a ha hgt ↦ by linarith [hhi a ha]) (hset.symm ▸ hbdd) q
  rwa [hset] at hiff

/-- Infimum decoupling expressed via `sSup (γ '' S) < 1` when `γ` is bounded below and above on
nonempty `S`. -/
theorem eq_sInf_selfWeight_iff_of_sSup_lt_one {α : Type*} {S : Set α} (hS : S.Nonempty)
    {γ R : α → ℝ} (hlo : BddBelow (γ '' S)) (hhi : BddAbove (γ '' S))
    (hsup : sSup (γ '' S) < 1) (hbdd : BddBelow ((fun a ↦ R a / (1 - γ a)) '' S)) (q : ℝ) :
    q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
      q = sInf ((fun a ↦ R a / (1 - γ a)) '' S) := by
  obtain ⟨γ_min, hγ_min⟩ := hlo
  exact eq_sInf_selfWeight_iff_of_le_lt_one hS (fun a ha ↦ hγ_min ⟨a, ha, rfl⟩)
    (fun a ha ↦ le_csSup hhi ⟨a, ha, rfl⟩) hsup hbdd q

/-- Compact continuous decoupling when `γ a < 1` on `S`: both minima are attained and
`q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔ q = sInf ((fun a ↦ R a / (1 - γ a)) '' S)`. -/
theorem eq_sInf_selfWeight_iff_of_isCompact_lt_one {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS_ne : S.Nonempty) (hS_comp : IsCompact S) {γ R : α → ℝ}
    (hγ_cont : ContinuousOn γ S) (hR_cont : ContinuousOn R S)
    (hγ_lt : ∀ a ∈ S, γ a < 1) (q : ℝ) :
    q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
      q = sInf ((fun a ↦ R a / (1 - γ a)) '' S) := by
  have hfq_cont : ContinuousOn (fun a ↦ γ a * q + R a) S :=
    (hγ_cont.mul continuousOn_const).add hR_cont
  have hquot_cont : ContinuousOn (fun a ↦ R a / (1 - γ a)) S :=
    hR_cont.div (continuousOn_const.sub hγ_cont) fun a ha ↦ sub_ne_zero.mpr (hγ_lt a ha).ne'
  obtain ⟨v₁, hv₁⟩ := (hS_comp.image_of_continuousOn hfq_cont).exists_isLeast (hS_ne.image _)
  obtain ⟨v₂, hv₂⟩ := (hS_comp.image_of_continuousOn hquot_cont).exists_isLeast (hS_ne.image _)
  constructor
  · intro hq
    have hv₁_eq : v₁ = q := hv₁.csInf_eq.symm.trans hq.symm
    rw [hv₁_eq] at hv₁
    exact ((isLeast_selfWeight_iff hγ_lt q).mp hv₁).csInf_eq.symm
  · intro hq
    have hv₂_eq : v₂ = q := hv₂.csInf_eq.symm.trans hq.symm
    rw [hv₂_eq] at hv₂
    exact ((isLeast_selfWeight_iff hγ_lt q).mpr hv₂).csInf_eq.symm

/-- Degenerate corner `sInf` filtering when `0 ≤ γ a ≤ 1` on `S`, `γ a ≤ γ_hi < 1` on
`{a ∈ S | γ a < 1}`, and `r₀ ≤ R a` (`0 < r₀`) on `{a ∈ S | γ a = 1}`. -/
theorem eq_sInf_selfWeight_iff_of_le_on_lt_one {α : Type*} {S : Set α} {γ R : α → ℝ}
    (hS_lt : {a ∈ S | γ a < 1}.Nonempty)
    {γ_hi r₀ : ℝ} (hγ0 : ∀ a ∈ S, 0 ≤ γ a) (hγ1 : ∀ a ∈ S, γ a ≤ 1)
    (hγ_hi : γ_hi < 1) (hle_lt : ∀ a ∈ S, γ a < 1 → γ a ≤ γ_hi)
    (hr₀ : 0 < r₀) (hR_eq1 : ∀ a ∈ S, γ a = 1 → r₀ ≤ R a)
    (hbdd : BddBelow ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1})) (q : ℝ) :
    q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
      q = sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) := by
  refine eq_sInf_selfWeight_iff_of_collar hS_lt hγ0 hγ1 (sub_pos.mpr hγ_hi) hr₀
    (fun a ha hgt ↦ ?_) hbdd q
  have h1 : γ_hi < γ a := by linarith
  refine hR_eq1 a ha (le_antisymm (hγ1 a ha) ?_)
  by_contra hlt; push Not at hlt; exact h1.not_ge (hle_lt a ha hlt)

/-- Degenerate corner `sInf` filtering when `0 ≤ γ a ≤ 1` and `r₀ ≤ R a` (`0 < r₀`) uniformly on
`S` (requiring no separate `BddBelow` assumption since `0 ≤ R a / (1 - γ a)` on `S_{<1}`). -/
theorem eq_sInf_selfWeight_iff_of_forall_pos {α : Type*} {S : Set α} {γ R : α → ℝ}
    (hS_lt : {a ∈ S | γ a < 1}.Nonempty) {r₀ : ℝ}
    (hγ0 : ∀ a ∈ S, 0 ≤ γ a) (hγ1 : ∀ a ∈ S, γ a ≤ 1)
    (hr₀ : 0 < r₀) (hR : ∀ a ∈ S, r₀ ≤ R a) (q : ℝ) :
    q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
      q = sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) := by
  have hbdd : BddBelow ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) := ⟨0, by
    rintro _ ⟨a, ⟨ha, hlt1⟩, rfl⟩
    exact div_nonneg (hr₀.le.trans (hR a ha)) (sub_pos.mpr hlt1).le⟩
  exact eq_sInf_selfWeight_iff_of_collar hS_lt hγ0 hγ1 zero_lt_one hr₀ (fun a ha _ ↦ hR a ha) hbdd q

private lemma exists_collar_and_bddBelow_of_isCompact {α : Type*} [TopologicalSpace α]
    {S : Set α} (hS_comp : IsCompact S) {γ R : α → ℝ}
    (hγ_cont : ContinuousOn γ S) (hR_cont : ContinuousOn R S)
    (hγ_le : ∀ a ∈ S, γ a ≤ 1) (hR_pos : ∀ a ∈ S, γ a = 1 → 0 < R a) :
    (∃ δ > 0, ∃ r₀ > 0, ∀ a ∈ S, 1 - δ < γ a → r₀ ≤ R a) ∧
      BddBelow ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) := by
  classical
  have hcover : ∀ x : α, ∃ U : Set α, IsOpen U ∧ ∃ δx > 0, ∃ rx > 0, ∃ Bx : ℝ,
      (x ∈ S → x ∈ U ∧
        (∀ a ∈ S ∩ U, 1 - δx < γ a → rx ≤ R a) ∧
        (∀ a ∈ S ∩ U, γ a < 1 → Bx ≤ R a / (1 - γ a))) := by
    intro x
    by_cases hx : x ∈ S
    · rcases lt_or_eq_of_le (hγ_le x hx) with hlt1 | heq1
      · set dx := (1 - γ x) / 2 with hdx_def
        have hdx : 0 < dx := half_pos (sub_pos.mpr hlt1)
        obtain ⟨U₁, hU₁_open, hxU₁, hU₁_sub⟩ :=
          mem_nhdsWithin.mp (hγ_cont x hx (Iio_mem_nhds (by linarith [hdx_def] : γ x < 1 - dx)))
        obtain ⟨U₂, hU₂_open, hxU₂, hU₂_sub⟩ :=
          mem_nhdsWithin.mp (hR_cont x hx (Ioi_mem_nhds (by linarith : R x - 1 < R x)))
        refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, dx, hdx, 1, zero_lt_one,
          -((|R x| + 1) / dx), fun _ ↦ ⟨⟨hxU₁, hxU₂⟩, ?_, ?_⟩⟩
        · rintro a ⟨haS, haU₁, _⟩ hgt
          have hlt_a : γ a < 1 - dx := hU₁_sub ⟨haU₁, haS⟩
          linarith
        · rintro a ⟨haS, haU₁, haU₂⟩ ha_lt1
          have hlt_a : γ a < 1 - dx := hU₁_sub ⟨haU₁, haS⟩
          have hRa_gt : R x - 1 < R a := hU₂_sub ⟨haU₂, haS⟩
          rw [le_div_iff₀ (sub_pos.mpr ha_lt1)]
          have hneg : -(|R x| + 1) ≤ R x - 1 := by linarith [neg_abs_le (R x)]
          have hmul : -((|R x| + 1) / dx) * (1 - γ a) ≤ -((|R x| + 1) / dx) * dx := by
            nlinarith [div_pos (by positivity : 0 < |R x| + 1) hdx]
          have hcanc : -((|R x| + 1) / dx) * dx = -(|R x| + 1) := by field_simp [hdx.ne']
          linarith
      · set rx := R x / 2 with hrx_def
        have hrx : 0 < rx := half_pos (hR_pos x hx heq1)
        obtain ⟨U, hU_open, hxU, hU_sub⟩ := mem_nhdsWithin.mp
          (hR_cont x hx (Ioi_mem_nhds (by linarith [hrx_def, hR_pos x hx heq1] : rx < R x)))
        refine ⟨U, hU_open, 1, zero_lt_one, rx, hrx, 0, fun _ ↦ ⟨hxU, ?_, ?_⟩⟩
        · rintro a ⟨haS, haU⟩ _
          exact (hU_sub ⟨haU, haS⟩).le
        · rintro a ⟨haS, haU⟩ ha_lt1
          exact div_nonneg (hrx.le.trans (hU_sub ⟨haU, haS⟩).le) (sub_pos.mpr ha_lt1).le
    · exact ⟨Set.univ, isOpen_univ, 1, zero_lt_one, 1, zero_lt_one, 0, fun h ↦ False.elim (hx h)⟩
  choose U hU_open δx hδx rx hrx Bx hprop using hcover
  obtain ⟨t, htS, ht_fin, hcov⟩ := hS_comp.elim_finite_subcover_image
    (fun x _ ↦ hU_open x) (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, (hprop x hx).1⟩)
  set tf := ht_fin.toFinset
  by_cases htf : tf.Nonempty
  · refine ⟨⟨tf.inf' htf δx, (Finset.lt_inf'_iff htf).mpr fun x _ ↦ hδx x,
        tf.inf' htf rx, (Finset.lt_inf'_iff htf).mpr fun x _ ↦ hrx x, ?_⟩,
      ⟨tf.inf' htf Bx, ?_⟩⟩
    · intro a ha hgt
      obtain ⟨x, hxt, haUx⟩ := Set.mem_iUnion₂.mp (hcov ha)
      have hxtf : x ∈ tf := ht_fin.mem_toFinset.mpr hxt
      have hδ_le : tf.inf' htf δx ≤ δx x := Finset.inf'_le δx hxtf
      exact (Finset.inf'_le rx hxtf).trans ((hprop x (htS hxt)).2.1 a ⟨ha, haUx⟩ (by linarith))
    · rintro _ ⟨a, ⟨ha, hlt1⟩, rfl⟩
      obtain ⟨x, hxt, haUx⟩ := Set.mem_iUnion₂.mp (hcov ha)
      have hxtf : x ∈ tf := ht_fin.mem_toFinset.mpr hxt
      exact (Finset.inf'_le Bx hxtf).trans ((hprop x (htS hxt)).2.2 a ⟨ha, haUx⟩ hlt1)
  · rw [Finset.not_nonempty_iff_eq_empty] at htf
    have hempty : ∀ a ∈ S, False := fun a ha ↦ by
      obtain ⟨x, hxt, _⟩ := Set.mem_iUnion₂.mp (hcov ha)
      exact Finset.notMem_empty x (htf ▸ ht_fin.mem_toFinset.mpr hxt)
    exact ⟨⟨1, zero_lt_one, 1, zero_lt_one, fun a ha _ ↦ False.elim (hempty a ha)⟩,
      ⟨0, by rintro _ ⟨a, ⟨ha, _⟩, rfl⟩; exact False.elim (hempty a ha)⟩⟩

/-- Compact continuous degenerate-corner filtering theorem: if `S` is compact, `γ, R` are
continuous on `S`, `γ a ≤ 1` on `S`, `0 < R a` whenever `γ a = 1`, and `{a ∈ S | γ a < 1}` is
nonempty, then `{R a / (1 - γ a) | a ∈ S ∧ γ a < 1}` is bounded below, both minima are attained,
and `q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
q = sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1})`. -/
theorem eq_sInf_selfWeight_iff_of_isCompact {α : Type*} [TopologicalSpace α]
    {S : Set α} {γ R : α → ℝ} (hS_lt : {a ∈ S | γ a < 1}.Nonempty) (hS_comp : IsCompact S)
    (hγ_cont : ContinuousOn γ S) (hR_cont : ContinuousOn R S)
    (hγ_le : ∀ a ∈ S, γ a ≤ 1) (hR_pos : ∀ a ∈ S, γ a = 1 → 0 < R a) :
    BddBelow ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) ∧
      (∃ q_star : ℝ,
        IsLeast ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) q_star ∧
          IsLeast ((fun a ↦ γ a * q_star + R a) '' S) q_star) ∧
      ∀ q : ℝ, q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
        q = sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) := by
  let ⟨a_wit, ha_wit, _⟩ := hS_lt
  have hS_ne : S.Nonempty := ⟨a_wit, ha_wit⟩
  obtain ⟨⟨δ, hδ, r₀, hr₀, hcollar⟩, hbdd⟩ :=
    exists_collar_and_bddBelow_of_isCompact hS_comp hγ_cont hR_cont hγ_le hR_pos
  obtain ⟨γ_min, hγ_min⟩ := (hS_comp.image_of_continuousOn hγ_cont).bddBelow
  have hiff : ∀ q : ℝ, q = sInf ((fun a ↦ γ a * q + R a) '' S) ↔
      q = sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) :=
    fun q ↦ eq_sInf_selfWeight_iff_of_collar hS_lt (fun a ha ↦ hγ_min ⟨a, ha, rfl⟩)
      hγ_le hδ hr₀ hcollar hbdd q
  set q_star := sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1})
  have hq_star_inf : q_star = sInf ((fun a ↦ γ a * q_star + R a) '' S) := (hiff q_star).mpr rfl
  have hfq_cont : ContinuousOn (fun a ↦ γ a * q_star + R a) S :=
    (hγ_cont.mul continuousOn_const).add hR_cont
  obtain ⟨v, hv⟩ := (hS_comp.image_of_continuousOn hfq_cont).exists_isLeast (hS_ne.image _)
  have hv_eq : v = q_star := by rw [← hv.csInf_eq, ← hq_star_inf]
  rw [hv_eq] at hv
  exact ⟨hbdd, ⟨q_star, (isLeast_selfWeight_iff_filter_lt_one hγ_le hR_pos q_star).mp hv, hv⟩,
    hiff⟩

end SemiLagrangianSelfWeightDecoupling

section BilinearAndDecouplingWitnesses

/-- Concrete interior benchmark witness for `bilinearCellInterp` on `[0, 1] × [0, 1]`:
at `(1 / 4, 1 / 2)` with corner values `(1, 5, 3, 15)`, the interpolant evaluates to `4`. -/
theorem bilinearCellInterp_witness_unitSquare :
    bilinearCellInterp 0 1 0 1 1 5 3 15 (1 / 4) (1 / 2) = 4 := by
  simp only [bilinearCellInterp_apply, bilinearWeight00_apply, bilinearWeight10_apply,
    bilinearWeight01_apply, bilinearWeight11_apply]; norm_num

/-- Sharpness of the constant `1 / 8` in `abs_sub_bilinearCellInterp_le`: for
`w(x, y) = x ^ 2 + y ^ 2` (`M = 2`), the midpoint error on `[x₀, x₁] × [y₀, y₁]` (`x₀ < x₁`,
`y₀ < y₁`) equals `(1 / 8) * 2 * ((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2)`. -/
theorem abs_sub_bilinearCellInterp_quadratic_midpoint_eq {x₀ x₁ y₀ y₁ : ℝ}
    (hx01 : x₀ < x₁) (hy01 : y₀ < y₁) :
    |((x₀ + x₁) / 2) ^ 2 + ((y₀ + y₁) / 2) ^ 2 -
        bilinearCellInterp x₀ x₁ y₀ y₁
          (x₀ ^ 2 + y₀ ^ 2) (x₁ ^ 2 + y₀ ^ 2) (x₀ ^ 2 + y₁ ^ 2) (x₁ ^ 2 + y₁ ^ 2)
          ((x₀ + x₁) / 2) ((y₀ + y₁) / 2)| =
      (1 / 8 : ℝ) * 2 * ((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2) := by
  have hnx : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx01.ne'
  have hny : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy01.ne'
  have hdiff : ((x₀ + x₁) / 2) ^ 2 + ((y₀ + y₁) / 2) ^ 2 -
      bilinearCellInterp x₀ x₁ y₀ y₁
        (x₀ ^ 2 + y₀ ^ 2) (x₁ ^ 2 + y₀ ^ 2) (x₀ ^ 2 + y₁ ^ 2) (x₁ ^ 2 + y₁ ^ 2)
        ((x₀ + x₁) / 2) ((y₀ + y₁) / 2) =
      -(((x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2) / 4) := by
    simp only [bilinearCellInterp_apply, bilinearWeight00_apply, bilinearWeight10_apply,
      bilinearWeight01_apply, bilinearWeight11_apply]; field_simp; ring
  rw [hdiff, abs_neg, abs_of_pos (by positivity)]; ring

/-- Sharpness witness for cell membership in `bilinearWeight10_eq_one_iff`: outside
`[0, 1] × [0, 1]` at `(2, 1 / 2)`, `w₁₀ = 1` even though `(2, 1 / 2) ≠ (1, 0)`. -/
theorem bilinearWeight10_outside_cell_eq_one_witness :
    bilinearWeight10 0 1 0 1 2 (1 / 2) = 1 ∧ ((2 : ℝ) ≠ 1 ∧ (1 / 2 : ℝ) ≠ 0) := by
  rw [bilinearWeight10_apply]; exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- Negative benchmark witness: `bilinearGridInterp 1 1` does not reproduce `x ^ 2 + y ^ 2` at
`(1 / 2, 1 / 2)`. -/
theorem bilinearGridInterp_not_exact_quadratic_witness :
    bilinearGridInterp 1 1 (sampleUniformGrid2D 1 1 (fun x y ↦ x ^ 2 + y ^ 2))
      (1 / 2) (1 / 2) ≠ (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
  have hc : gridCellIndex 1 (1 / 2 : ℝ) = 0 := by
    rw [gridCellIndex_apply, Int.floor_eq_iff]; norm_num
  have hl : gridLocalCoord 1 (1 / 2 : ℝ) = 1 / 2 := by rw [gridLocalCoord_apply, hc]; norm_num
  rw [bilinearGridInterp_apply, hc, hl]
  simp only [sampleUniformGrid2D_apply, uniformGridNode_apply]; norm_num

/-- Positive concrete witness for compact degenerate-corner filtering on `S = [0, 1]` with
`γ(a) = a` (`S_{=1} = {1}`, `S_{<1} = [0, 1)`) and `R(a) = 1 + a^2 > 0`: `q = 1` solves both
fixed-point and decoupled infimum equations. -/
theorem selfWeight_filter_compact_interval_witness :
    (1 : ℝ) = sInf ((fun a : ℝ ↦ a * 1 + (1 + a ^ 2)) '' Set.Icc 0 1) ∧
      (1 : ℝ) = sInf ((fun a : ℝ ↦ (1 + a ^ 2) / (1 - a)) ''
        {a ∈ Set.Icc (0 : ℝ) 1 | a < 1}) := by
  have hleast : IsLeast ((fun a : ℝ ↦ (1 + a ^ 2) / (1 - a)) ''
      {a ∈ Set.Icc (0 : ℝ) 1 | a < 1}) 1 := by
    refine ⟨⟨0, ⟨⟨le_rfl, zero_le_one⟩, zero_lt_one⟩, by norm_num⟩, ?_⟩
    rintro _ ⟨a, ⟨⟨_, _⟩, ha1⟩, rfl⟩
    rw [le_div_iff₀ (sub_pos.mpr ha1)]; nlinarith [sq_nonneg a]
  have hleast_S : IsLeast ((fun a : ℝ ↦ a * 1 + (1 + a ^ 2)) '' Set.Icc 0 1) 1 :=
    (isLeast_selfWeight_iff_filter_lt_one (S := Set.Icc (0 : ℝ) 1)
      (γ := fun a ↦ a) (R := fun a ↦ 1 + a ^ 2)
      (fun _ ha ↦ ha.2) (fun _ _ _ ↦ by positivity) 1).mpr hleast
  exact ⟨hleast_S.csInf_eq.symm, hleast.csInf_eq.symm⟩

/-- Sharpness counterexample for the uniform gap `sup_{a ∈ S} γ(a) < 1` on non-compact `S`: on
`S = (0, 1)` with `γ(a) = 1 - a ∈ (0, 1)` and `R(a) = 0`, `q = -1` solves
`q = sInf ((fun a ↦ γ(a) * q + R(a)) '' S)` whereas
`sInf ((fun a ↦ R(a) / (1 - γ(a))) '' S) = 0 ≠ -1`. -/
theorem selfWeight_no_uniform_gap_counterexample :
    (∀ a ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ 1 - a ∧ 1 - a < 1) ∧
      (-1 : ℝ) = sInf ((fun a : ℝ ↦ (1 - a) * (-1) + 0) '' Set.Ioo 0 1) ∧
      sInf ((fun a : ℝ ↦ (0 : ℝ) / (1 - (1 - a))) '' Set.Ioo 0 1) = 0 := by
  refine ⟨fun a ha ↦ ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_, ?_⟩
  · have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
    have hbdd : BddBelow ((fun a : ℝ ↦ (1 - a) * (-1) + 0) '' Set.Ioo 0 1) :=
      ⟨-1, by rintro _ ⟨a, ha, rfl⟩; linarith [ha.1]⟩
    refine le_antisymm (le_csInf (hne.image _) (by rintro _ ⟨a, ha, rfl⟩; linarith [ha.1]))
      (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    set a := min (ε / 2) (1 / 2)
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hε) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    have ha_le : a ≤ ε / 2 := min_le_left _ _
    exact (csInf_le hbdd ⟨a, ha_mem, rfl⟩).trans_lt (by linarith)
  · have himg : ((fun a : ℝ ↦ (0 : ℝ) / (1 - (1 - a))) '' Set.Ioo 0 1) = {(0 : ℝ)} := by
      ext y; simp only [Set.mem_image, zero_div, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hy ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hy.symm⟩⟩
    rw [himg, csInf_singleton]

/-- Sharpness counterexample for strict positivity `0 < R(a)` on `{a ∈ S | γ a = 1}`: on
`S = {0, 1} ⊆ ℕ` with `γ 0 = 0, R 0 = 2` and `γ 1 = 1, R 1 = 0`, `q = 0` solves
`q = sInf ((fun a ↦ γ a * q + R a) '' S)` whereas
`sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) = 2 ≠ 0`. -/
theorem selfWeight_zero_cost_on_eq_one_counterexample :
    let S : Set ℕ := {0, 1}
    let γ : ℕ → ℝ := fun a ↦ if a = 0 then 0 else 1
    let R : ℕ → ℝ := fun a ↦ if a = 0 then 2 else 0
    (0 : ℝ) = sInf ((fun a ↦ γ a * 0 + R a) '' S) ∧
      sInf ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) = 2 := by
  intro S γ R
  have hleast1 : IsLeast ((fun a ↦ γ a * 0 + R a) '' S) 0 := by
    refine ⟨⟨1, by simp [S], by simp [γ, R]⟩, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> norm_num [γ, R]
  have hleast2 : IsLeast ((fun a ↦ R a / (1 - γ a)) '' {a ∈ S | γ a < 1}) 2 := by
    refine ⟨⟨0, ⟨by simp [S], by norm_num [γ]⟩, by norm_num [γ, R]⟩, ?_⟩
    rintro _ ⟨a, ⟨ha, hlt⟩, rfl⟩
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · norm_num [γ, R]
    · simp [γ] at hlt
  exact ⟨hleast1.csInf_eq.symm, hleast2.csInf_eq⟩

end BilinearAndDecouplingWitnesses

end NumericalAnalysis
