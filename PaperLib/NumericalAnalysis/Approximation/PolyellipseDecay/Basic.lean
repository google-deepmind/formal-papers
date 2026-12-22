module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.NumericalAnalysis.Approximation.VectorBernsteinEllipse
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Tensor-Product Bernstein Polyellipses and Multivariate Chebyshev Approximation

This module develops multivariate Bernstein polyellipses and tensor-product Chebyshev series
approximation on $[-1, 1]^d$ and arbitrary nondegenerate Cartesian boxes $\prod_i [a_i, b_i]$:

1. **Tensor-product Bernstein polyellipses (`namespace Complex`)**: affine box-to-cube and
   cube-to-box transport maps (`boxMid`, `boxHalfWidth`, `cubeToBox`, `boxToCube`,
   `cubeToBoxReal`, `boxToCubeReal`), `EuclideanSpace` coordinate embeddings (`ofRealVec`), unit
   polyellipses `Complex.unitBernsteinPolyellipse`, and transported box polyellipses
   `Complex.bernsteinPolyellipse` together with openness and box-inclusion results.
2. **Multivariate Chebyshev series and uniform bounds (`namespace Polynomial.Chebyshev`)**:
   recursively defined tensor-product coefficients `mvBernsteinChebyshevCoeff`, cube multi-index
   sets `mvCubeIndices` of cardinality $(n + 1)^d$, partial sums `mvBernsteinChebyshevPartialSum`,
   holomorphicity of partial-integral slices via `TauCeti.analyticOnNhd_circleIntegral`, and
   uniform exponential error bounds $(((\rho + 1)/(\rho - 1))^d - 1) M \rho^{-n}$ on $[-1, 1]^d$
   and $\prod_i [a_i, b_i]$.

## Main declarations

* `Complex.boxMid`, `Complex.boxHalfWidth`, `Complex.cubeToBox`, `Complex.boxToCube`,
  `Complex.cubeToBoxReal`, `Complex.boxToCubeReal`, `Complex.ofRealVec`,
  `Complex.unitBernsteinPolyellipse`, `Complex.bernsteinPolyellipse`,
  `Complex.mem_bernsteinPolyellipse_iff`, `Complex.isOpen_bernsteinPolyellipse`,
  `Complex.box_subset_bernsteinPolyellipse`, `Complex.ofRealVec_mem_bernsteinPolyellipse`.
* `Polynomial.Chebyshev.mvBernsteinChebyshevCoeff`, `Polynomial.Chebyshev.mvCubeIndices`,
  `Polynomial.Chebyshev.card_mvCubeIndices`,
  `Polynomial.Chebyshev.mvBernsteinChebyshevPartialSum`,
  `Polynomial.Chebyshev.differentiableOn_vectorChebyshevCoeff_cons`,
  `Polynomial.Chebyshev.norm_sub_mvBernsteinChebyshevPartialSum_le`,
  `Polynomial.Chebyshev.abs_sub_mvBernsteinChebyshevPartialSum_re_box_le`,
  `Polynomial.Chebyshev.exists_mvChebyshev_box_approx_le`.

## References

* Jiale Linghu, Yangshuai Wang, *Residual-Christoffel Sampling for Random Feature Collocation of
  Linear PDEs*, arXiv:2607.13382 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Polynomial ENNReal Topology

/-! ### 1. Tensor-Product Bernstein Polyellipses -/

namespace Complex

section Polyellipses

/-- Coordinatewise midpoint $(a_i + b_i) / 2$ of the Cartesian box $\prod_i [a_i, b_i]$. -/
noncomputable def boxMid {d : ℕ} (a b : Fin d → ℝ) : Fin d → ℝ := fun i ↦ (a i + b i) / 2

theorem boxMid_def {d : ℕ} (a b : Fin d → ℝ) :
    boxMid a b = fun i ↦ (a i + b i) / 2 := rfl

@[simp, grind =]
theorem boxMid_apply {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    boxMid a b i = (a i + b i) / 2 := rfl

/-- Coordinatewise half-width $(b_i - a_i) / 2$ of the Cartesian box $\prod_i [a_i, b_i]$. -/
noncomputable def boxHalfWidth {d : ℕ} (a b : Fin d → ℝ) : Fin d → ℝ := fun i ↦ (b i - a i) / 2

theorem boxHalfWidth_def {d : ℕ} (a b : Fin d → ℝ) :
    boxHalfWidth a b = fun i ↦ (b i - a i) / 2 := rfl

@[simp, grind =]
theorem boxHalfWidth_apply {d : ℕ} (a b : Fin d → ℝ) (i : Fin d) :
    boxHalfWidth a b i = (b i - a i) / 2 := rfl

/-- Positivity of coordinatewise half-widths on nondegenerate Cartesian boxes. -/
theorem boxHalfWidth_pos {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (i : Fin d) :
    0 < boxHalfWidth a b i := by
  rw [boxHalfWidth_apply]
  linarith [hab i]

/-- Complex affine transport from $[-1, 1]^d$ (and $\mathcal{E}_\rho^d$) onto the box
$\prod_i [a_i, b_i]$: $w_i \mapsto (a_i + b_i)/2 + ((b_i - a_i)/2) w_i$. -/
noncomputable def cubeToBox {d : ℕ} (a b : Fin d → ℝ) (w : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ ((boxMid a b i : ℝ) : ℂ) + ((boxHalfWidth a b i : ℝ) : ℂ) * w i

theorem cubeToBox_def {d : ℕ} (a b : Fin d → ℝ) (w : Fin d → ℂ) :
    cubeToBox a b w = fun i ↦ ((boxMid a b i : ℝ) : ℂ) + ((boxHalfWidth a b i : ℝ) : ℂ) * w i :=
  rfl

@[simp, grind =]
theorem cubeToBox_apply {d : ℕ} (a b : Fin d → ℝ) (w : Fin d → ℂ) (i : Fin d) :
    cubeToBox a b w i = (((a i + b i) / 2 : ℝ) : ℂ) + (((b i - a i) / 2 : ℝ) : ℂ) * w i :=
  rfl

/-- Complex affine inverse transport from the box $\prod_i [a_i, b_i]$ back to $[-1, 1]^d$:
$\xi_i \mapsto (\xi_i - (a_i + b_i)/2) / ((b_i - a_i)/2)$. -/
noncomputable def boxToCube {d : ℕ} (a b : Fin d → ℝ) (ξ : Fin d → ℂ) : Fin d → ℂ :=
  fun i ↦ (ξ i - ((boxMid a b i : ℝ) : ℂ)) / ((boxHalfWidth a b i : ℝ) : ℂ)

theorem boxToCube_def {d : ℕ} (a b : Fin d → ℝ) (ξ : Fin d → ℂ) :
    boxToCube a b ξ =
      fun i ↦ (ξ i - ((boxMid a b i : ℝ) : ℂ)) / ((boxHalfWidth a b i : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem boxToCube_apply {d : ℕ} (a b : Fin d → ℝ) (ξ : Fin d → ℂ) (i : Fin d) :
    boxToCube a b ξ i = (ξ i - (((a i + b i) / 2 : ℝ) : ℂ)) / (((b i - a i) / 2 : ℝ) : ℂ) :=
  rfl

/-- Real affine transport from $[-1, 1]^d$ onto the box $\prod_i [a_i, b_i]$. -/
noncomputable def cubeToBoxReal {d : ℕ} (a b : Fin d → ℝ) (u : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ boxMid a b i + boxHalfWidth a b i * u i

theorem cubeToBoxReal_def {d : ℕ} (a b : Fin d → ℝ) (u : Fin d → ℝ) :
    cubeToBoxReal a b u = fun i ↦ boxMid a b i + boxHalfWidth a b i * u i := rfl

@[simp, grind =]
theorem cubeToBoxReal_apply {d : ℕ} (a b : Fin d → ℝ) (u : Fin d → ℝ) (i : Fin d) :
    cubeToBoxReal a b u i = (a i + b i) / 2 + ((b i - a i) / 2) * u i := rfl

/-- Real affine transport from the box $\prod_i [a_i, b_i]$ back to $[-1, 1]^d$. -/
noncomputable def boxToCubeReal {d : ℕ} (a b : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ (x i - boxMid a b i) / boxHalfWidth a b i

theorem boxToCubeReal_def {d : ℕ} (a b : Fin d → ℝ) (x : Fin d → ℝ) :
    boxToCubeReal a b x = fun i ↦ (x i - boxMid a b i) / boxHalfWidth a b i := rfl

@[simp, grind =]
theorem boxToCubeReal_apply {d : ℕ} (a b : Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) :
    boxToCubeReal a b x i = (x i - (a i + b i) / 2) / ((b i - a i) / 2) := rfl

/-- Canonical embedding of a real Euclidean vector `EuclideanSpace ℝ (Fin d)` into `Fin d → ℂ`. -/
def ofRealVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℂ := fun i ↦ (x i : ℂ)

theorem ofRealVec_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ofRealVec x = fun i ↦ (x i : ℂ) := rfl

@[simp, grind =]
theorem ofRealVec_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ofRealVec x i = (x i : ℂ) := rfl

theorem cubeToBox_ofReal {d : ℕ} (a b : Fin d → ℝ) (u : Fin d → ℝ) :
    cubeToBox a b (fun i ↦ (u i : ℂ)) = fun i ↦ (cubeToBoxReal a b u i : ℂ) := by
  ext i
  simp [cubeToBox_apply, cubeToBoxReal_apply]

theorem boxToCube_ofReal {d : ℕ} (a b : Fin d → ℝ) (x : Fin d → ℝ) :
    boxToCube a b (fun i ↦ (x i : ℂ)) = fun i ↦ (boxToCubeReal a b x i : ℂ) := by
  ext i
  simp [boxToCube_apply, boxToCubeReal_apply]

/-- Left-inverse identity `cubeToBox a b (boxToCube a b ξ) = ξ` on nondegenerate boxes. -/
@[simp, grind =]
theorem cubeToBox_boxToCube {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (ξ : Fin d → ℂ) :
    cubeToBox a b (boxToCube a b ξ) = ξ := by
  ext i
  have hw : (((b i - a i) / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (boxHalfWidth_pos hab i).ne'
  simp only [cubeToBox_apply, boxToCube_apply]
  rw [mul_div_cancel₀ _ hw, add_sub_cancel]

/-- Right-inverse identity `boxToCube a b (cubeToBox a b w) = w` on nondegenerate boxes. -/
@[simp, grind =]
theorem boxToCube_cubeToBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (w : Fin d → ℂ) :
    boxToCube a b (cubeToBox a b w) = w := by
  ext i
  have hw : (((b i - a i) / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (boxHalfWidth_pos hab i).ne'
  simp only [boxToCube_apply, cubeToBox_apply]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hw]

/-- Left-inverse identity `cubeToBoxReal a b (boxToCubeReal a b x) = x` on nondegenerate boxes. -/
@[simp, grind =]
theorem cubeToBoxReal_boxToCubeReal {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (x : Fin d → ℝ) :
    cubeToBoxReal a b (boxToCubeReal a b x) = x := by
  ext i
  have hw : (b i - a i) / 2 ≠ 0 := (boxHalfWidth_pos hab i).ne'
  simp only [cubeToBoxReal_apply, boxToCubeReal_apply]
  rw [mul_div_cancel₀ _ hw, add_sub_cancel]

/-- Right-inverse identity `boxToCubeReal a b (cubeToBoxReal a b u) = u` on nondegenerate boxes. -/
@[simp, grind =]
theorem boxToCubeReal_cubeToBoxReal {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (u : Fin d → ℝ) :
    boxToCubeReal a b (cubeToBoxReal a b u) = u := by
  ext i
  have hw : (b i - a i) / 2 ≠ 0 := (boxHalfWidth_pos hab i).ne'
  simp only [boxToCubeReal_apply, cubeToBoxReal_apply]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hw]

/-- Every point of $\prod_i [a_i, b_i]$ maps into $[-1, 1]^d$ under `Complex.boxToCubeReal`. -/
theorem boxToCubeReal_mem_Icc {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (a i) (b i)) (i : Fin d) :
    boxToCubeReal a b x i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hw : 0 < (b i - a i) / 2 := boxHalfWidth_pos hab i
  rw [boxToCubeReal_apply, Set.mem_Icc, le_div_iff₀ hw, div_le_iff₀ hw]
  have hxi := hx i
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

/-- Every point of $[-1, 1]^d$ maps into $\prod_i [a_i, b_i]$ under `Complex.cubeToBoxReal`. -/
theorem cubeToBoxReal_mem_Icc {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {u : Fin d → ℝ} (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) (i : Fin d) :
    cubeToBoxReal a b u i ∈ Set.Icc (a i) (b i) := by
  have hw : 0 < (b i - a i) / 2 := boxHalfWidth_pos hab i
  rw [cubeToBoxReal_apply, Set.mem_Icc]
  have hui := hu i
  exact ⟨by nlinarith [hui.1], by nlinarith [hui.2]⟩

@[fun_prop]
theorem continuous_cubeToBox {d : ℕ} (a b : Fin d → ℝ) : Continuous (cubeToBox a b) := by
  refine continuous_pi fun i ↦ ?_
  simp only [cubeToBox_apply]
  exact Continuous.add continuous_const (Continuous.mul continuous_const (continuous_apply i))

@[fun_prop]
theorem continuous_boxToCube {d : ℕ} (a b : Fin d → ℝ) : Continuous (boxToCube a b) := by
  refine continuous_pi fun i ↦ ?_
  simp only [boxToCube_apply]
  exact Continuous.div_const (Continuous.sub (continuous_apply i) continuous_const) _

@[fun_prop]
theorem differentiable_cubeToBox {d : ℕ} (a b : Fin d → ℝ) :
    Differentiable ℂ (cubeToBox a b) := by
  refine differentiable_pi.mpr fun i ↦ ?_
  simp only [cubeToBox_apply]
  exact Differentiable.add (differentiable_const _)
    (Differentiable.mul (differentiable_const _) (differentiable_apply i))

@[fun_prop]
theorem continuous_boxToCubeReal {d : ℕ} (a b : Fin d → ℝ) : Continuous (boxToCubeReal a b) := by
  refine continuous_pi fun i ↦ ?_
  simp only [boxToCubeReal_apply]
  exact Continuous.div_const (Continuous.sub (continuous_apply i) continuous_const) _

@[fun_prop]
theorem continuous_ofRealVec {d : ℕ} : Continuous (ofRealVec (d := d)) := by
  refine continuous_pi fun i ↦ ?_
  exact Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

@[fun_prop]
theorem measurable_ofRealVec {d : ℕ} : Measurable (ofRealVec (d := d)) :=
  continuous_ofRealVec.measurable

/-- The unit tensor-product Bernstein polyellipse $\mathcal{E}_\rho^d \subset \mathbb{C}^d$. -/
noncomputable def unitBernsteinPolyellipse (d : ℕ) (ρ : ℝ) : Set (Fin d → ℂ) :=
  {w | ∀ i, w i ∈ bernsteinEllipse ρ}

theorem unitBernsteinPolyellipse_def (d : ℕ) (ρ : ℝ) :
    unitBernsteinPolyellipse d ρ = {w | ∀ i, w i ∈ bernsteinEllipse ρ} := rfl

@[simp, grind =]
theorem mem_unitBernsteinPolyellipse_iff {d : ℕ} {ρ : ℝ} {w : Fin d → ℂ} :
    w ∈ unitBernsteinPolyellipse d ρ ↔ ∀ i, w i ∈ bernsteinEllipse ρ := Iff.rfl

/-- For $\rho > 1$, `Complex.unitBernsteinPolyellipse d ρ` is open in $\mathbb{C}^d$. -/
theorem isOpen_unitBernsteinPolyellipse (d : ℕ) {ρ : ℝ} (hρ : 1 < ρ) :
    IsOpen (unitBernsteinPolyellipse d ρ) := by
  have hpi : unitBernsteinPolyellipse d ρ = Set.univ.pi (fun _ : Fin d ↦ bernsteinEllipse ρ) := by
    ext w
    simp [unitBernsteinPolyellipse_def]
  rw [hpi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_bernsteinEllipse hρ

/-- For $\rho > 1$, the origin belongs to `Complex.unitBernsteinPolyellipse d ρ`. -/
theorem zero_mem_unitBernsteinPolyellipse (d : ℕ) {ρ : ℝ} (hρ : 1 < ρ) :
    (0 : Fin d → ℂ) ∈ unitBernsteinPolyellipse d ρ :=
  fun _ ↦ zero_mem_bernsteinEllipse hρ

/-- For $\rho > 1$, $[-1, 1]^d \subset \mathcal{E}_\rho^d$. -/
theorem ofReal_Icc_mem_unitBernsteinPolyellipse {d : ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {u : Fin d → ℝ} (hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1) :
    (fun i ↦ (u i : ℂ)) ∈ unitBernsteinPolyellipse d ρ :=
  fun i ↦ ofReal_Icc_subset_bernsteinEllipse hρ ⟨u i, hu i, rfl⟩

/-- The transported tensor-product Bernstein polyellipse
$\mathcal{E}_\rho([a, b]) \subset \mathbb{C}^d$ for a Cartesian box
$[a, b] = \prod_i [a_i, b_i]$. -/
noncomputable def bernsteinPolyellipse {d : ℕ} (a b : Fin d → ℝ) (ρ : ℝ) : Set (Fin d → ℂ) :=
  cubeToBox a b '' unitBernsteinPolyellipse d ρ

theorem bernsteinPolyellipse_def {d : ℕ} (a b : Fin d → ℝ) (ρ : ℝ) :
    bernsteinPolyellipse a b ρ = cubeToBox a b '' unitBernsteinPolyellipse d ρ := rfl

/-- Coordinate characterization of `Complex.bernsteinPolyellipse a b ρ` on nondegenerate boxes. -/
theorem mem_bernsteinPolyellipse_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {ρ : ℝ} {ξ : Fin d → ℂ} :
    ξ ∈ bernsteinPolyellipse a b ρ ↔ ∀ i, boxToCube a b ξ i ∈ bernsteinEllipse ρ := by
  rw [bernsteinPolyellipse_def]
  constructor
  · rintro ⟨w, hw, rfl⟩ i
    rw [boxToCube_cubeToBox hab w]
    exact hw i
  · intro hξ
    exact ⟨boxToCube a b ξ, hξ, cubeToBox_boxToCube hab ξ⟩

/-- For $\rho > 1$ and nondegenerate box $[a, b]$, `Complex.bernsteinPolyellipse a b ρ` is open. -/
theorem isOpen_bernsteinPolyellipse {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {ρ : ℝ} (hρ : 1 < ρ) : IsOpen (bernsteinPolyellipse a b ρ) := by
  have hpre : bernsteinPolyellipse a b ρ = (boxToCube a b) ⁻¹' unitBernsteinPolyellipse d ρ := by
    ext ξ
    exact mem_bernsteinPolyellipse_iff hab
  rw [hpre]
  exact (isOpen_unitBernsteinPolyellipse d hρ).preimage (continuous_boxToCube a b)

/-- Every real point in the box $\prod_i [a_i, b_i]$ embeds into
`Complex.bernsteinPolyellipse a b ρ` for $\rho > 1$. -/
theorem box_subset_bernsteinPolyellipse {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {ρ : ℝ} (hρ : 1 < ρ) {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (a i) (b i)) :
    (fun i ↦ (x i : ℂ)) ∈ bernsteinPolyellipse a b ρ := by
  rw [mem_bernsteinPolyellipse_iff hab]
  intro i
  rw [boxToCube_ofReal]
  exact ofReal_Icc_subset_bernsteinEllipse hρ
    ⟨boxToCubeReal a b x i, boxToCubeReal_mem_Icc hab hx i, rfl⟩

/-- Every `EuclideanSpace ℝ (Fin d)` point in $\prod_i [a_i, b_i]$ embeds into
`Complex.bernsteinPolyellipse a b ρ` for $\rho > 1$. -/
theorem ofRealVec_mem_bernsteinPolyellipse {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {ρ : ℝ} (hρ : 1 < ρ) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ∈ Set.Icc (a i) (b i)) :
    ofRealVec x ∈ bernsteinPolyellipse a b ρ :=
  box_subset_bernsteinPolyellipse hab hρ hx

end Polyellipses

end Complex

/-! ### 2. Multivariate Chebyshev Expansion and Uniform Truncation Bound -/

namespace Polynomial.Chebyshev

section MultivariateChebyshev

/-- Iterated multivariate Bernstein–Chebyshev expansion coefficient defined recursively on dimension
`d : ℕ` by slicing along the first coordinate via `vectorChebyshevCoeff`. -/
noncomputable def mvBernsteinChebyshevCoeff :
    ∀ {d : ℕ}, ((Fin d → ℂ) → ℂ) → (Fin d → ℕ) → ℂ
  | 0, F, _ => F Fin.elim0
  | _ + 1, F, α =>
    mvBernsteinChebyshevCoeff
      (fun ξ' ↦ vectorChebyshevCoeff (fun z ↦ F (Fin.cons z ξ')) (α 0))
      (Fin.tail α)

theorem mvBernsteinChebyshevCoeff_def_zero (F : (Fin 0 → ℂ) → ℂ) (α : Fin 0 → ℕ) :
    mvBernsteinChebyshevCoeff F α = F Fin.elim0 := rfl

@[simp, grind =]
theorem mvBernsteinChebyshevCoeff_zero (F : (Fin 0 → ℂ) → ℂ) (α : Fin 0 → ℕ) :
    mvBernsteinChebyshevCoeff F α = F Fin.elim0 := rfl

@[simp, grind =]
theorem mvBernsteinChebyshevCoeff_succ {d : ℕ} (F : (Fin (d + 1) → ℂ) → ℂ) (α : Fin (d + 1) → ℕ) :
    mvBernsteinChebyshevCoeff F α =
      mvBernsteinChebyshevCoeff
        (fun ξ' ↦ vectorChebyshevCoeff (fun z ↦ F (Fin.cons z ξ')) (α 0))
        (Fin.tail α) := rfl

/-- The tensor-product index cube $\{0, \dots, n\}^d$ in `Fin d → ℕ`. -/
def mvCubeIndices (d n : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1)

theorem mvCubeIndices_def (d n : ℕ) :
    mvCubeIndices d n = Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1) := rfl

@[simp, grind =]
theorem mem_mvCubeIndices {d n : ℕ} {α : Fin d → ℕ} :
    α ∈ mvCubeIndices d n ↔ ∀ i, α i ≤ n := by
  simp [mvCubeIndices_def]

/-- Cardinality of the multivariate Chebyshev index cube $\{0, \dots, n\}^d$: $(n + 1)^d$. -/
@[simp, grind =]
theorem card_mvCubeIndices (d n : ℕ) : (mvCubeIndices d n).card = (n + 1) ^ d := by
  simp [mvCubeIndices_def]

/-- Tensor-product Chebyshev partial sum
$\sum_{\alpha \in \{0,\dots,n\}^d} c_\alpha T_\alpha(x)$. -/
noncomputable def mvBernsteinChebyshevPartialSum {d : ℕ} (F : (Fin d → ℂ) → ℂ) (n : ℕ)
    (x : Fin d → ℝ) : ℂ :=
  ∑ α ∈ mvCubeIndices d n,
    mvBernsteinChebyshevCoeff F α * ((MvPolynomial.eval x (mvChebyshev ℝ α) : ℝ) : ℂ)

theorem mvBernsteinChebyshevPartialSum_def {d : ℕ} (F : (Fin d → ℂ) → ℂ) (n : ℕ) (x : Fin d → ℝ) :
    mvBernsteinChebyshevPartialSum F n x =
      ∑ α ∈ mvCubeIndices d n,
        mvBernsteinChebyshevCoeff F α * ((MvPolynomial.eval x (mvChebyshev ℝ α) : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem mvBernsteinChebyshevPartialSum_zero (F : (Fin 0 → ℂ) → ℂ) (n : ℕ) (x : Fin 0 → ℝ) :
    mvBernsteinChebyshevPartialSum F n x = F Fin.elim0 := by
  have hcube : mvCubeIndices 0 n = {Fin.elim0} := by
    ext α
    simp [Subsingleton.elim α Fin.elim0]
  rw [mvBernsteinChebyshevPartialSum_def, hcube, Finset.sum_singleton,
    mvBernsteinChebyshevCoeff_zero, eval_mvChebyshev, Fintype.prod_empty,
    Complex.ofReal_one, mul_one]

private lemma mvBernsteinChebyshevPartialSum_succ {d : ℕ} (F : (Fin (d + 1) → ℂ) → ℂ)
    (n : ℕ) (x : Fin (d + 1) → ℝ) :
    mvBernsteinChebyshevPartialSum F n x =
      ∑ k ∈ Finset.range (n + 1),
        (((T ℝ k).eval (x 0) : ℝ) : ℂ) *
          mvBernsteinChebyshevPartialSum
            (fun ξ' ↦ vectorChebyshevCoeff (fun z ↦ F (Fin.cons z ξ')) k) n (Fin.tail x) := by
  rw [mvBernsteinChebyshevPartialSum_def]
  have hbij :
      ∑ α ∈ mvCubeIndices (d + 1) n,
          mvBernsteinChebyshevCoeff F α * ((MvPolynomial.eval x (mvChebyshev ℝ α) : ℝ) : ℂ) =
        ∑ p ∈ Finset.range (n + 1) ×ˢ mvCubeIndices d n,
          mvBernsteinChebyshevCoeff F (Fin.cons p.1 p.2) *
            ((MvPolynomial.eval x (mvChebyshev ℝ (Fin.cons p.1 p.2)) : ℝ) : ℂ) := by
    refine (Finset.sum_bij (s := Finset.range (n + 1) ×ˢ mvCubeIndices d n)
      (t := mvCubeIndices (d + 1) n) (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff, mem_mvCubeIndices] at hp
      rw [mem_mvCubeIndices]
      exact Fin.forall_fin_succ.mpr ⟨hp.1, hp.2⟩
    · intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := by simpa using congrFun h 0
      have ht : p₁.2 = p₂.2 := by simpa using congrArg Fin.tail h
      exact Prod.ext h0 ht
    · intro α hα
      rw [mem_mvCubeIndices, Fin.forall_fin_succ] at hα
      refine ⟨(α 0, Fin.tail α), ?_, Fin.cons_self_tail α⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hα.1),
        mem_mvCubeIndices.mpr hα.2⟩
    · intro p _
      rfl
  rw [hbij, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mvBernsteinChebyshevPartialSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [mvBernsteinChebyshevCoeff_succ, Fin.cons_zero, Fin.tail_cons, eval_mvChebyshev,
    Fin.prod_univ_succ, eval_mvChebyshev]
  simp only [Fin.cons_zero, Fin.cons_succ]
  push_cast
  change _ = _ * (_ * ∏ i : Fin d, (T ℂ (β i)).eval (x i.succ : ℂ))
  ring

private lemma analyticOnNhd_circleIntegral_laurent_cons {d : ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {F : (Fin (d + 1) → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (Complex.unitBernsteinPolyellipse (d + 1) ρ)) (k : ℕ) :
    AnalyticOnNhd ℂ
      (fun ξ' : Fin d → ℂ ↦
        ∮ ζ in C(0, 1), (ζ - 0) ^ (-(k : ℤ) - 1) • F (Fin.cons (Complex.joukowsky ζ) ξ'))
      (Complex.unitBernsteinPolyellipse d ρ) := by
  let U : Set ((Fin d → ℂ) × ℂ) :=
    Complex.unitBernsteinPolyellipse d ρ ×ˢ {ζ : ℂ | ρ⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < ρ}
  have hU_open : IsOpen U :=
    (Complex.isOpen_unitBernsteinPolyellipse d hρ).prod
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
  let Φ : (Fin d → ℂ) × ℂ → ℂ :=
    fun p ↦ (p.2 - (0 : ℂ)) ^ (-(k : ℤ) - 1) • F (Fin.cons (Complex.joukowsky p.2) p.1)
  have hΦ_diff : DifferentiableOn ℂ Φ U := by
    intro p hp
    have hζ1 : ρ⁻¹ < ‖p.2‖ := hp.2.1
    have hζ2 : ‖p.2‖ < ρ := hp.2.2
    have hζ_pos : 0 < ‖p.2‖ := (inv_pos.mpr (zero_lt_one.trans hρ)).trans hζ1
    have hζ_ne : p.2 ≠ 0 := norm_ne_zero_iff.mp hζ_pos.ne'
    have hpow_z : DifferentiableAt ℂ (fun ζ : ℂ ↦ (ζ - (0 : ℂ)) ^ (-(k : ℤ) - 1)) p.2 :=
      (differentiableAt_id.sub_const (0 : ℂ)).zpow (Or.inl (sub_ne_zero.mpr hζ_ne))
    have hpow : DifferentiableAt ℂ
        (fun q : (Fin d → ℂ) × ℂ ↦ (q.2 - (0 : ℂ)) ^ (-(k : ℤ) - 1)) p :=
      hpow_z.comp p differentiableAt_snd
    have hcons_mem :
        Fin.cons (Complex.joukowsky p.2) p.1 ∈ Complex.unitBernsteinPolyellipse (d + 1) ρ := by
      rw [Complex.mem_unitBernsteinPolyellipse_iff, Fin.forall_fin_succ]
      exact ⟨Complex.joukowsky_mem_bernsteinEllipse hζ1 hζ2,
        fun i ↦ (Complex.mem_unitBernsteinPolyellipse_iff.mp hp.1) i⟩
    have hF_at : DifferentiableAt ℂ F (Fin.cons (Complex.joukowsky p.2) p.1) :=
      (hF _ hcons_mem).differentiableAt
        ((Complex.isOpen_unitBernsteinPolyellipse (d + 1) hρ).mem_nhds hcons_mem)
    have hcons_diff : DifferentiableAt ℂ
        (fun q : (Fin d → ℂ) × ℂ ↦ (Fin.cons (Complex.joukowsky q.2) q.1 : Fin (d + 1) → ℂ))
        p := by
      refine differentiableAt_pi.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · change DifferentiableAt ℂ (fun q : (Fin d → ℂ) × ℂ ↦ Complex.joukowsky q.2) p
        exact (Complex.differentiableAt_joukowsky hζ_ne).comp p (differentiableAt_snd (𝕜 := ℂ))
      · change DifferentiableAt ℂ (fun q : (Fin d → ℂ) × ℂ ↦ q.1 j) p
        exact (differentiableAt_apply j p.1).comp p (differentiableAt_fst (𝕜 := ℂ))
    exact (hpow.smul (hF_at.comp p hcons_diff)).differentiableWithinAt
  have hΦ_an : AnalyticOnNhd ℂ Φ
      (Complex.unitBernsteinPolyellipse d ρ ×ˢ Metric.sphere (0 : ℂ) |(1 : ℝ)|) := by
    refine (hΦ_diff.analyticOnNhd_of_finiteDimensional hU_open).mono ?_
    intro p hp
    refine ⟨hp.1, ?_⟩
    have hp2 : ‖p.2‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hp.2
    change ρ⁻¹ < ‖p.2‖ ∧ ‖p.2‖ < ρ
    rw [hp2]
    exact ⟨inv_lt_one_of_one_lt₀ hρ, hρ⟩
  exact TauCeti.analyticOnNhd_circleIntegral hΦ_an

/-- **Holomorphicity of partial-integral slices**: if `F` is complex differentiable on
`Complex.unitBernsteinPolyellipse (d + 1) ρ` ($\rho > 1$), then for every `k : ℕ`, the slice
Chebyshev coefficient map $\xi' \mapsto c_k(F(\cdot, \xi'))$ is complex differentiable on
`Complex.unitBernsteinPolyellipse d ρ`. -/
theorem differentiableOn_vectorChebyshevCoeff_cons {d : ℕ} {ρ : ℝ} (hρ : 1 < ρ)
    {F : (Fin (d + 1) → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (Complex.unitBernsteinPolyellipse (d + 1) ρ)) (k : ℕ) :
    DifferentiableOn ℂ (fun ξ' ↦ vectorChebyshevCoeff (fun z ↦ F (Fin.cons z ξ')) k)
      (Complex.unitBernsteinPolyellipse d ρ) := by
  have han := analyticOnNhd_circleIntegral_laurent_cons hρ hF k
  have hdiff_int : DifferentiableOn ℂ
      (fun ξ' : Fin d → ℂ ↦
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ ζ in C(0, 1), (ζ - 0) ^ (-(k : ℤ) - 1) • F (Fin.cons (Complex.joukowsky ζ) ξ'))
      (Complex.unitBernsteinPolyellipse d ρ) :=
    (analyticOnNhd_const.mul han).differentiableOn
  rcases eq_or_ne k 0 with rfl | hk0
  · refine hdiff_int.congr fun ξ' _ ↦ ?_
    simp [vectorChebyshevCoeff_zero, TauCeti.circleLaurentCoeff_def]
  · refine (hdiff_int.const_smul (2 : ℂ)).congr fun ξ' _ ↦ ?_
    rw [vectorChebyshevCoeff_def, ite_eq_right hk0, TauCeti.circleLaurentCoeff_def]
    rfl

private lemma sum_Ico_one_inv_pow_le {ρ : ℝ} (hρ : 1 < ρ) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), ρ ^ (-(k : ℤ)) ≤ 1 / (ρ - 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have htel : (ρ - 1) * ∑ k ∈ Finset.Ico 1 (n + 1), ρ ^ (-(k : ℤ)) = 1 - ρ ^ (-(n : ℤ)) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]
      have hterm :
          (ρ - 1) * ρ ^ (-((m + 1 : ℕ) : ℤ)) =
            ρ ^ (-(m : ℤ)) - ρ ^ (-((m + 1 : ℕ) : ℤ)) := by
        rw [sub_mul, one_mul]
        congr 1
        rw [show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega, zpow_sub₀ hρ0.ne', zpow_one,
          mul_div_cancel₀ _ hρ0.ne']
      linarith
  have hpow_nn : 0 ≤ ρ ^ (-(n : ℤ)) := zpow_nonneg hρ0.le _
  rw [le_div_iff₀ hρ1, mul_comm, htel]
  linarith

private lemma tail_sum_vectorChebyshev_le {ρ M : ℝ} (hρ : 1 < ρ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ))
    (hbound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    ‖g (x : ℂ) - ∑ k ∈ Finset.range (n + 1), (T ℂ k).eval (x : ℂ) • vectorChebyshevCoeff g k‖ ≤
      2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have h1inv : 0 < 1 - ρ⁻¹ := sub_pos.mpr hinv_lt
  have hz : (x : ℂ) ∈ Complex.bernsteinEllipse ρ :=
    Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨x, hx, rfl⟩
  have hsum := hasSum_vectorChebyshevCoeff hρ hg hz
  have htail := (hasSum_nat_add_iff' (n + 1)).mpr hsum
  have hsub_eq :
      (∑' m : ℕ, (T ℂ (m + (n + 1) : ℕ)).eval (x : ℂ) •
          vectorChebyshevCoeff g (m + (n + 1))) =
        g (x : ℂ) -
          ∑ k ∈ Finset.range (n + 1), (T ℂ k).eval (x : ℂ) • vectorChebyshevCoeff g k :=
    htail.tsum_eq
  rw [← hsub_eq]
  have hgeom : HasSum (fun m : ℕ ↦ 2 * M * ρ ^ (-((m + (n + 1) : ℕ) : ℤ)))
      (2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1)) := by
    have hg_sum := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left
      (2 * M * (ρ⁻¹) ^ (n + 1))
    have hrhs : 2 * M * (ρ⁻¹) ^ (n + 1) * (1 - ρ⁻¹)⁻¹ = 2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := by
      rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]
      field_simp [hρ0.ne', (sub_ne_zero.mpr hρ.ne'), h1inv.ne']
    rw [hrhs] at hg_sum
    exact hg_sum.congr_fun fun m ↦ by rw [zpow_neg, zpow_natCast, inv_pow, pow_add]; ring
  calc ‖∑' m : ℕ, (T ℂ (m + (n + 1) : ℕ)).eval (x : ℂ) • vectorChebyshevCoeff g (m + (n + 1))‖
      ≤ ∑' m : ℕ, ‖(T ℂ (m + (n + 1) : ℕ)).eval (x : ℂ) • vectorChebyshevCoeff g (m + (n + 1))‖ :=
        norm_tsum_le_tsum_norm htail.summable.norm
    _ ≤ ∑' m : ℕ, 2 * M * ρ ^ (-((m + (n + 1) : ℕ) : ℤ)) := by
        refine htail.summable.norm.tsum_le_tsum (fun m ↦ ?_) hgeom.summable
        have hT_le : ‖(T ℂ (m + (n + 1) : ℕ)).eval (x : ℂ)‖ ≤ 1 := by
          rw [← complex_ofReal_eval_T, Complex.norm_real, Real.norm_eq_abs]
          exact abs_eval_T_real_le_one _ (abs_le.mpr hx)
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right hT_le (norm_nonneg _)).trans <| by
          rw [one_mul]
          exact norm_vectorChebyshevCoeff_le hρ hg hbound (by omega)
    _ = 2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) := hgeom.tsum_eq

/-- **Uniform multivariate Chebyshev truncation error on $[-1, 1]^d$**: if $F$ is complex
differentiable and bounded by $M$ on `Complex.unitBernsteinPolyellipse d ρ` ($\rho > 1$), then for
every $x \in [-1, 1]^d$ and $n \in \mathbb{N}$,
$\|F(x) - P_n(F)(x)\| \le \left(\left(\frac{\rho + 1}{\rho - 1}\right)^d - 1\right) M \rho^{-n}$.
-/
theorem norm_sub_mvBernsteinChebyshevPartialSum_le :
    ∀ {d : ℕ} {ρ M : ℝ}, 1 < ρ →
      ∀ {F : (Fin d → ℂ) → ℂ},
        DifferentiableOn ℂ F (Complex.unitBernsteinPolyellipse d ρ) →
        (∀ ξ ∈ Complex.unitBernsteinPolyellipse d ρ, ‖F ξ‖ ≤ M) →
        ∀ {x : Fin d → ℝ}, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
        ∀ n : ℕ,
          ‖F (fun i ↦ (x i : ℂ)) - mvBernsteinChebyshevPartialSum F n x‖ ≤
            (((ρ + 1) / (ρ - 1)) ^ d - 1) * M * ρ ^ (-(n : ℤ))
  | 0, ρ, M, hρ, F, _, hbound, x, _, n => by
    have hx0 : (fun i : Fin 0 ↦ (x i : ℂ)) = Fin.elim0 := Subsingleton.elim _ _
    rw [mvBernsteinChebyshevPartialSum_zero, hx0, sub_self, norm_zero]
    simp
  | d + 1, ρ, M, hρ, F, hF, hbound, x, hx, n => by
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ
    have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
    have hM : 0 ≤ M := (norm_nonneg _).trans
      (hbound 0 (Complex.zero_mem_unitBernsteinPolyellipse (d + 1) hρ))
    let A : ℝ := (ρ + 1) / (ρ - 1)
    have hA_gt : 1 < A := (one_lt_div hρ1).mpr (by linarith)
    have hAd_nn : 0 ≤ A ^ d - 1 := sub_nonneg.mpr (one_le_pow₀ hA_gt.le)
    have hpow_nn : 0 ≤ ρ ^ (-(n : ℤ)) := zpow_nonneg hρ0.le _
    let x' : Fin d → ℝ := Fin.tail x
    have hx' : ∀ i, x' i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ hx i.succ
    let x'C : Fin d → ℂ := fun i ↦ (x' i : ℂ)
    have hx'C_mem : x'C ∈ Complex.unitBernsteinPolyellipse d ρ :=
      Complex.ofReal_Icc_mem_unitBernsteinPolyellipse hρ hx'
    let g : ℂ → ℂ := fun z ↦ F (Fin.cons z x'C)
    have hg_maps : Set.MapsTo (fun z ↦ Fin.cons z x'C)
        (Complex.bernsteinEllipse ρ) (Complex.unitBernsteinPolyellipse (d + 1) ρ) := by
      intro z hz
      rw [Complex.mem_unitBernsteinPolyellipse_iff, Fin.forall_fin_succ]
      exact ⟨hz, hx'C_mem⟩
    have hg_cons_diff : Differentiable ℂ (fun z : ℂ ↦ (Fin.cons z x'C : Fin (d + 1) → ℂ)) := by
      refine differentiable_pi.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · exact differentiable_id
      · exact differentiable_const (x'C j)
    have hg_diff : DifferentiableOn ℂ g (Complex.bernsteinEllipse ρ) :=
      hF.comp hg_cons_diff.differentiableOn hg_maps
    have hg_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖g z‖ ≤ M :=
      fun z hz ↦ hbound _ (hg_maps hz)
    have hx0C : (fun i : Fin (d + 1) ↦ (x i : ℂ)) = Fin.cons (x 0 : ℂ) x'C := by
      ext i
      refine Fin.cases rfl (fun j ↦ rfl) i
    let c : ℕ → (Fin d → ℂ) → ℂ :=
      fun k ξ' ↦ vectorChebyshevCoeff (fun z ↦ F (Fin.cons z ξ')) k
    have hc_diff : ∀ k : ℕ, DifferentiableOn ℂ (c k) (Complex.unitBernsteinPolyellipse d ρ) :=
      differentiableOn_vectorChebyshevCoeff_cons hρ hF
    have hslice_bound : ∀ (ξ' : Fin d → ℂ), ξ' ∈ Complex.unitBernsteinPolyellipse d ρ →
        (∀ z ∈ Complex.bernsteinEllipse ρ, ‖F (Fin.cons z ξ')‖ ≤ M) ∧
          DifferentiableOn ℂ (fun z ↦ F (Fin.cons z ξ')) (Complex.bernsteinEllipse ρ) := by
      intro ξ' hξ'
      have hmaps : Set.MapsTo (fun z ↦ Fin.cons z ξ')
          (Complex.bernsteinEllipse ρ) (Complex.unitBernsteinPolyellipse (d + 1) ρ) := by
        intro z hz
        rw [Complex.mem_unitBernsteinPolyellipse_iff, Fin.forall_fin_succ]
        exact ⟨hz, hξ'⟩
      have hcons_diff' : Differentiable ℂ (fun z : ℂ ↦ (Fin.cons z ξ' : Fin (d + 1) → ℂ)) := by
        refine differentiable_pi.mpr fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
        · exact differentiable_id
        · exact differentiable_const (ξ' j)
      exact ⟨fun z hz ↦ hbound _ (hmaps hz), hF.comp hcons_diff'.differentiableOn hmaps⟩
    have hc0_bound : ∀ ξ' ∈ Complex.unitBernsteinPolyellipse d ρ, ‖c 0 ξ'‖ ≤ M := fun ξ' hξ' ↦
      norm_vectorChebyshevCoeff_zero_le hρ (hslice_bound ξ' hξ').2 (hslice_bound ξ' hξ').1
    have hck_bound : ∀ k : ℕ, 1 ≤ k → ∀ ξ' ∈ Complex.unitBernsteinPolyellipse d ρ,
        ‖c k ξ'‖ ≤ 2 * M * ρ ^ (-(k : ℤ)) := fun k hk ξ' hξ' ↦
      norm_vectorChebyshevCoeff_le hρ (hslice_bound ξ' hξ').2 (hslice_bound ξ' hξ').1 hk
    have ih0 := norm_sub_mvBernsteinChebyshevPartialSum_le hρ (hc_diff 0) hc0_bound hx' n
    have ihk : ∀ k : ℕ, 1 ≤ k →
        ‖c k x'C - mvBernsteinChebyshevPartialSum (c k) n x'‖ ≤
          (A ^ d - 1) * (2 * M * ρ ^ (-(k : ℤ))) * ρ ^ (-(n : ℤ)) := fun k hk ↦
      norm_sub_mvBernsteinChebyshevPartialSum_le hρ (hc_diff k) (hck_bound k hk) hx' n
    have hterm0 :
        ‖(((T ℝ 0).eval (x 0) : ℝ) : ℂ) *
            (c 0 x'C - mvBernsteinChebyshevPartialSum (c 0) n x')‖ ≤
          (A ^ d - 1) * M * ρ ^ (-(n : ℤ)) := by
      simpa [T_zero, Polynomial.eval_one] using ih0
    have htermk : ∀ k ∈ Finset.Ico 1 (n + 1),
        ‖(((T ℝ k).eval (x 0) : ℝ) : ℂ) *
            (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x')‖ ≤
          ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) * (2 * ρ ^ (-(k : ℤ))) := fun k hk ↦ by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hT_le : ‖(((T ℝ k).eval (x 0) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact abs_eval_T_real_le_one k (abs_le.mpr (hx 0))
      rw [norm_mul]
      calc ‖(((T ℝ k).eval (x 0) : ℝ) : ℂ)‖ *
              ‖c k x'C - mvBernsteinChebyshevPartialSum (c k) n x'‖
          ≤ 1 * ((A ^ d - 1) * (2 * M * ρ ^ (-(k : ℤ))) * ρ ^ (-(n : ℤ))) :=
            mul_le_mul hT_le (ihk k hk1) (norm_nonneg _) zero_le_one
        _ = ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) * (2 * ρ ^ (-(k : ℤ))) := by ring
    have htrunc0 := tail_sum_vectorChebyshev_le hρ hg_diff hg_bound (hx 0) n
    have htail_err :
        ‖∑ k ∈ Finset.range (n + 1),
            (((T ℝ k).eval (x 0) : ℝ) : ℂ) *
              (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x')‖ ≤
          (A ^ (d + 1) - A) * M * ρ ^ (-(n : ℤ)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
      have hsum_k :
          ∑ k ∈ Finset.Ico 1 (n + 1),
              ‖(((T ℝ k).eval (x 0) : ℝ) : ℂ) *
                (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x')‖ ≤
            ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) * (2 / (ρ - 1)) := by
        calc ∑ k ∈ Finset.Ico 1 (n + 1),
                ‖(((T ℝ k).eval (x 0) : ℝ) : ℂ) *
                  (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x')‖
            ≤ ∑ k ∈ Finset.Ico 1 (n + 1),
                ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) * (2 * ρ ^ (-(k : ℤ))) :=
              Finset.sum_le_sum htermk
          _ = ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) *
                (2 * ∑ k ∈ Finset.Ico 1 (n + 1), ρ ^ (-(k : ℤ))) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) * (2 * (1 / (ρ - 1))) := by
              gcongr
              exact sum_Ico_one_inv_pow_le hρ n
          _ = ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) * (2 / (ρ - 1)) := by ring
      have hA_eq : 1 + 2 / (ρ - 1) = A := by
        dsimp only [A]
        field_simp [hρ1.ne']
        ring
      calc ‖(((T ℝ 0).eval (x 0) : ℝ) : ℂ) *
              (c 0 x'C - mvBernsteinChebyshevPartialSum (c 0) n x')‖ +
              ∑ k ∈ Finset.Ico 1 (n + 1),
                ‖(((T ℝ k).eval (x 0) : ℝ) : ℂ) *
                  (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x')‖
          ≤ (A ^ d - 1) * M * ρ ^ (-(n : ℤ)) +
              ((A ^ d - 1) * M * ρ ^ (-(n : ℤ))) * (2 / (ρ - 1)) :=
            add_le_add hterm0 hsum_k
        _ = (A ^ d - 1) * (1 + 2 / (ρ - 1)) * M * ρ ^ (-(n : ℤ)) := by ring
        _ = (A ^ (d + 1) - A) * M * ρ ^ (-(n : ℤ)) := by rw [hA_eq, pow_succ]; ring
    have hsplit :
        F (fun i ↦ (x i : ℂ)) - mvBernsteinChebyshevPartialSum F n x =
          (g (x 0 : ℂ) - ∑ k ∈ Finset.range (n + 1),
              (T ℂ k).eval (x 0 : ℂ) • vectorChebyshevCoeff g k) +
            ∑ k ∈ Finset.range (n + 1),
              (((T ℝ k).eval (x 0) : ℝ) : ℂ) *
                (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x') := by
      rw [hx0C, mvBernsteinChebyshevPartialSum_succ]
      have hsum_eq :
          ∑ k ∈ Finset.range (n + 1), (T ℂ k).eval (x 0 : ℂ) • vectorChebyshevCoeff g k =
            ∑ k ∈ Finset.range (n + 1), (((T ℝ k).eval (x 0) : ℝ) : ℂ) * c k x'C := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← complex_ofReal_eval_T, smul_eq_mul]
      have hsub_sum :
          ∑ k ∈ Finset.range (n + 1),
              (((T ℝ k).eval (x 0) : ℝ) : ℂ) *
                (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x') =
            (∑ k ∈ Finset.range (n + 1), (((T ℝ k).eval (x 0) : ℝ) : ℂ) * c k x'C) -
              ∑ k ∈ Finset.range (n + 1),
                (((T ℝ k).eval (x 0) : ℝ) : ℂ) * mvBernsteinChebyshevPartialSum (c k) n x' := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hsum_eq, hsub_sum]
      change F (Fin.cons (x 0 : ℂ) x'C) - _ =
        (F (Fin.cons (x 0 : ℂ) x'C) - _) + (_ - _)
      ring
    have hA_sub : 2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) = (A - 1) * M * ρ ^ (-(n : ℤ)) := by
      dsimp only [A]
      field_simp [hρ1.ne']
      ring
    rw [hsplit]
    calc ‖(g (x 0 : ℂ) - ∑ k ∈ Finset.range (n + 1),
            (T ℂ k).eval (x 0 : ℂ) • vectorChebyshevCoeff g k) +
          ∑ k ∈ Finset.range (n + 1),
            (((T ℝ k).eval (x 0) : ℝ) : ℂ) *
              (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x')‖
        ≤ ‖g (x 0 : ℂ) - ∑ k ∈ Finset.range (n + 1),
              (T ℂ k).eval (x 0 : ℂ) • vectorChebyshevCoeff g k‖ +
            ‖∑ k ∈ Finset.range (n + 1),
              (((T ℝ k).eval (x 0) : ℝ) : ℂ) *
                (c k x'C - mvBernsteinChebyshevPartialSum (c k) n x')‖ := norm_add_le _ _
      _ ≤ 2 * M * ρ ^ (-(n : ℤ)) / (ρ - 1) + (A ^ (d + 1) - A) * M * ρ ^ (-(n : ℤ)) :=
          add_le_add htrunc0 htail_err
      _ = (A - 1) * M * ρ ^ (-(n : ℤ)) + (A ^ (d + 1) - A) * M * ρ ^ (-(n : ℤ)) := by
          rw [hA_sub]
      _ = (A ^ (d + 1) - 1) * M * ρ ^ (-(n : ℤ)) := by ring

/-- **Real-part affine box Chebyshev truncation bound**: for a function $F$ complex
differentiable and bounded by $M$ on `Complex.bernsteinPolyellipse a b ρ` ($\rho > 1$,
$a_i < b_i$), the real parts of the transported multivariate Chebyshev coefficients approximate
$\mathrm{Re}\,F(x)$ uniformly on $\prod_i [a_i, b_i]$ with error
$(((\rho + 1) / (\rho - 1))^d - 1) M \rho^{-n}$. -/
theorem abs_sub_mvBernsteinChebyshevPartialSum_re_box_le {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) {ρ M : ℝ} (hρ : 1 < ρ) {F : (Fin d → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ))
    (hbound : ∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ M)
    {x : Fin d → ℝ} (hx : ∀ i, x i ∈ Set.Icc (a i) (b i)) (n : ℕ) :
    |(F (fun i ↦ (x i : ℂ))).re -
        ∑ α ∈ mvCubeIndices d n,
          (mvBernsteinChebyshevCoeff (fun w ↦ F (Complex.cubeToBox a b w)) α).re *
            MvPolynomial.eval (Complex.boxToCubeReal a b x) (mvChebyshev ℝ α)| ≤
      (((ρ + 1) / (ρ - 1)) ^ d - 1) * M * ρ ^ (-(n : ℤ)) := by
  let G : (Fin d → ℂ) → ℂ := fun w ↦ F (Complex.cubeToBox a b w)
  have hmaps : Set.MapsTo (Complex.cubeToBox a b)
      (Complex.unitBernsteinPolyellipse d ρ) (Complex.bernsteinPolyellipse a b ρ) :=
    fun w hw ↦ ⟨w, hw, rfl⟩
  have hG_diff : DifferentiableOn ℂ G (Complex.unitBernsteinPolyellipse d ρ) :=
    hF.comp (Complex.differentiable_cubeToBox a b).differentiableOn hmaps
  have hG_bound : ∀ w ∈ Complex.unitBernsteinPolyellipse d ρ, ‖G w‖ ≤ M :=
    fun w hw ↦ hbound _ (hmaps hw)
  let u : Fin d → ℝ := Complex.boxToCubeReal a b x
  have hu : ∀ i, u i ∈ Set.Icc (-1 : ℝ) 1 := Complex.boxToCubeReal_mem_Icc hab hx
  have hGu : G (fun i ↦ (u i : ℂ)) = F (fun i ↦ (x i : ℂ)) := by
    dsimp only [G, u]
    rw [Complex.cubeToBox_ofReal, Complex.cubeToBoxReal_boxToCubeReal hab x]
  have hre :
      (G (fun i ↦ (u i : ℂ)) - mvBernsteinChebyshevPartialSum G n u).re =
        (F (fun i ↦ (x i : ℂ))).re -
          ∑ α ∈ mvCubeIndices d n,
            (mvBernsteinChebyshevCoeff G α).re * MvPolynomial.eval u (mvChebyshev ℝ α) := by
    rw [hGu, mvBernsteinChebyshevPartialSum_def, Complex.sub_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [← hre]
  exact (Complex.abs_re_le_norm _).trans
    (norm_sub_mvBernsteinChebyshevPartialSum_le hρ hG_diff hG_bound hu n)

/-- **Uniform multivariate Chebyshev box approximation**: if $f : \mathbb{R}^d \to \mathbb{R}$
extends to a bounded holomorphic function $F$ on `Complex.bernsteinPolyellipse a b ρ`
($\rho > 1$, $a_i < b_i$) with $\|F\| \le C_k$, then for every $n \in \mathbb{N}$ there exist
real coefficients $(a_\alpha)_{\alpha \in \{0,\dots,n\}^d}$ approximating $f$ uniformly on
$\prod_i [a_i, b_i]$ within $(((\rho + 1) / (\rho - 1))^d - 1) C_k \rho^{-n}$. -/
theorem exists_mvChebyshev_box_approx_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    {ρ C_k : ℝ} (hρ : 1 < ρ) (f : (Fin d → ℝ) → ℝ) {F : (Fin d → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ))
    (hF_ext : ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (a i) (b i)) →
      F (fun i ↦ (x i : ℂ)) = (f x : ℂ))
    (hbound : ∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ C_k) (n : ℕ) :
    ∃ c : (Fin d → ℕ) → ℝ, ∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (a i) (b i)) →
      |f x - ∑ α ∈ mvCubeIndices d n,
          c α * MvPolynomial.eval (Complex.boxToCubeReal a b x) (mvChebyshev ℝ α)| ≤
        (((ρ + 1) / (ρ - 1)) ^ d - 1) * C_k * ρ ^ (-(n : ℤ)) := by
  refine ⟨fun α ↦ (mvBernsteinChebyshevCoeff (fun w ↦ F (Complex.cubeToBox a b w)) α).re,
    fun x hx ↦ ?_⟩
  have h := abs_sub_mvBernsteinChebyshevPartialSum_re_box_le hab hρ hF hbound hx n
  rwa [hF_ext x hx, Complex.ofReal_re] at h

end MultivariateChebyshev

end Polynomial.Chebyshev
